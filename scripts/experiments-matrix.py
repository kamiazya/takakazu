#!/usr/bin/env python3
"""List the experiments that CI checks, validate their ci.json, and print the job matrices.

Usage: experiments-matrix.py [REPO_ROOT]

An experiment is a directory experiments/<name>/ that holds check.sh. Its optional
experiments/<name>/ci.json says how it differs from the defaults (see AGENTS.md):

  {
    "timeout-minutes": 15,                 # integer, 1 to 360
    "lake-dependencies": ["integer-prng"], # other experiments whose .lake/build is cached
                                           # and whose lean-toolchain and
                                           # lake-manifest.json are part of the cache key
    "tools": ["naga-cli"],                 # from TOOLS below; replaces the default list
    "exhaustive-args": ["--exhaustive"]    # on pushes to main and manual runs, check.sh
                                           # runs with these arguments instead of none
    "cache-lake-packages": true            # also cache the experiment's .lake/packages
                                           # (default false)
  }

Every key is optional; an unknown key, a wrong type or a tool outside TOOLS is an error.
The file selects among installs that the workflow defines; it cannot add commands.

Prints one line, `matrix=<json>`, a job matrix `{"include": [...]}` with one entry per
experiment, in the format of $GITHUB_OUTPUT.
Exits with code 1 and one message per problem on stderr if any ci.json is invalid or no
experiment is found.
"""

import json
import re
import sys
from pathlib import Path

# The installs that .github/workflows/experiments.yml knows; their versions are pinned there.
TOOLS = ("naga-cli", "cargo-hack", "rust-toolchain", "mathlib-cache")
DEFAULTS = {
    "timeout-minutes": 15,
    "lake-dependencies": [],
    "tools": ["naga-cli"],
    "exhaustive-args": [],
    "cache-lake-packages": False,
}
MAX_TIMEOUT = 360  # The GitHub-hosted runner limit.
NAME = re.compile(r"^[a-z0-9][a-z0-9-]*$")
ARG = re.compile(r"^--[a-z0-9][a-z0-9-]*$")


def is_string_list(value):
    return isinstance(value, list) and all(isinstance(item, str) for item in value)


def validate(name, config, experiments_dir):
    """Return the list of problems with the ci.json of experiment `name`."""
    if not isinstance(config, dict):
        return ["the top level must be a JSON object"]
    problems = [f"unknown key {key!r}" for key in config if key not in DEFAULTS]

    timeout = config.get("timeout-minutes", DEFAULTS["timeout-minutes"])
    if isinstance(timeout, bool) or not isinstance(timeout, int) or not 1 <= timeout <= MAX_TIMEOUT:
        problems.append(f"timeout-minutes must be an integer from 1 to {MAX_TIMEOUT}")

    deps = config.get("lake-dependencies", [])
    if not is_string_list(deps):
        problems.append("lake-dependencies must be a list of strings")
    else:
        if len(set(deps)) != len(deps):
            problems.append("lake-dependencies has duplicates")
        for dep in deps:
            if not NAME.match(dep) or dep == name:
                problems.append(f"lake-dependencies: invalid experiment name {dep!r}")
            elif not (experiments_dir / dep / "lakefile.toml").is_file():
                problems.append(f"lake-dependencies: experiments/{dep}/lakefile.toml not found")

    tools = config.get("tools", DEFAULTS["tools"])
    if not is_string_list(tools):
        problems.append("tools must be a list of strings")
    else:
        if len(set(tools)) != len(tools):
            problems.append("tools has duplicates")
        problems += [f"tools: {tool!r} is not one of {', '.join(TOOLS)}" for tool in tools if tool not in TOOLS]

    args = config.get("exhaustive-args", [])
    if not is_string_list(args):
        problems.append("exhaustive-args must be a list of strings")
    else:
        problems += [f"exhaustive-args: {arg!r} does not match {ARG.pattern}" for arg in args if not ARG.match(arg)]

    if not isinstance(config.get("cache-lake-packages", False), bool):
        problems.append("cache-lake-packages must be true or false")
    return problems


def entry(name, config):
    deps = config.get("lake-dependencies", [])
    tools = config.get("tools", DEFAULTS["tools"])
    dirs = [f"experiments/{name}"] + [f"experiments/{dep}" for dep in deps]
    packages = [f"experiments/{name}/.lake/packages"] if config.get("cache-lake-packages", False) else []
    result = {
        "experiment": name,
        "timeout-minutes": config.get("timeout-minutes", DEFAULTS["timeout-minutes"]),
        # The directories whose manifests are in the cache key.
        "lake-dirs": " ".join(dirs),
        # What is cached. Build outputs only: the dependencies under .lake/packages (2 GB
        # with mathlib) are fetched again, and Lake replays a build whose inputs have the
        # same hashes. An experiment whose executable links mathlib keeps its packages,
        # which hold the compiled C code of mathlib (cache-lake-packages).
        "lake-paths": "\n".join([f"{d}/.lake/build" for d in dirs] + packages),
        "exhaustive-args": " ".join(config.get("exhaustive-args", [])),
    }
    result.update({tool: tool in tools for tool in TOOLS})
    return result


def main(argv):
    root = Path(argv[1] if len(argv) > 1 else ".")
    experiments_dir = root / "experiments"
    problems, check = [], []
    for script in sorted(experiments_dir.glob("*/check.sh")):
        name = script.parent.name
        if not NAME.match(name):
            problems.append(f"experiments/{name}: the directory name must match {NAME.pattern}")
            continue
        path = script.parent / "ci.json"
        config = {}
        if path.is_file():
            try:
                config = json.loads(path.read_text(encoding="utf-8"))
            except (ValueError, UnicodeDecodeError) as error:
                problems.append(f"experiments/{name}/ci.json: not valid JSON: {error}")
                continue
            found = validate(name, config, experiments_dir)
            if found:
                problems += [f"experiments/{name}/ci.json: {p}" for p in found]
                continue
        check.append(entry(name, config))
    if not check:
        problems.append("no experiments/*/check.sh found")
    if problems:
        for problem in problems:
            print(f"error: {problem}", file=sys.stderr)
        return 1
    print("matrix=" + json.dumps({"include": check}, separators=(",", ":")))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

#!/usr/bin/env python3
"""Pin the claims that a unit issues, and the assumption table of its generator, in a
committed file that must match exactly.

A manifest is generated, and a check that only counts its claims, or only looks at their
form, passes when one piece of evidence is replaced by another, when a record is dropped (in
particular a refuted one), when a status changes, or when an entry of the assumption table is
rewritten. This script identifies every record: it writes one line per claim record to a pin
file, and fails unless the committed pin is exactly what the manifests and the table give. Any
such change then changes a committed file, and is seen in review.

Usage: claims-pin.py verify PIN [--update [--allow-refuted-removal]] [--table FILE] MANIFEST...
       claims-pin.py retired --base BASEPIN --head HEADPIN [--retired FILE]
       claims-pin.py self-test

Manifests. A manifest is a JSON object with a key `claims`, an array of objects. Each claim
has the strings `claim` (its id), `status` (proven, tested, assumed, unknown or refuted),
`evidence` and `scope`, and optionally `subject` (a string), `domain` (any JSON value),
`assumptions` and `premises` (arrays of names), `further_supports` (an array of objects, each
with the strings `status`, one of the five, `evidence` and `scope`, as `Evidentc/Report.lean`
reads them), and any other field (`build_profile`, `target`, `layer`, ...). A key that occurs
twice in one object, a manifest of another shape, an absolute path, a path that is not in its
plain form (`..`, `./`, `//`) and a manifest given twice are rejected. The pin names a manifest
by its path as given on the command line, so a unit calls this script with relative paths such
as `out/manifest.json`, from the same directory every time.

Refuted. A record is refuted when one of its supports is: its own `status`, or the status of
one of its `further_supports`. This is `ManifestClaim.refuted` of `Evidentc/Report.lean`, by
which the repository's report lists a claim as one with a refuted support. The refuted supports
of a record are counted: one for its own status, one for each refuted further support.

The table. `--table FILE` is the assumption table as the generator prints it, one line per
claim id:

  <id><TAB>none                     the claim is confirmed to name no assumption
  <id><TAB>unknown                  its assumptions are not known
  <id><TAB>names<TAB><a>+<b>+...    it names these assumptions (in any order)

An empty name, a name twice in one line, an id twice and any other line are rejected. Every
id of the table must be the id of a claim of a manifest given, and every claim id must have
a line. Without `--table` every record gets `table=absent`: the generator has no table, so
its check reads every claim as naming no assumption. That is recorded as a fact of its own
and is not the same as `none`.

The pin. The first line is `# claims-pin v1`. Then one line per claim record, sorted, each
ending with a newline, with these fields in this order, separated by tabs:

  manifest=<path>       the manifest, as given
  claim=<id>
  subject=<s>           or `-` when the claim has no `subject`
  domain=sha256:<hex>   of the canonical JSON of `domain`, or `-` when it has none
  status=<status>
  evidence=sha256:<hex> of the exact evidence string, as UTF-8
  scope=sha256:<hex>    of the exact scope string
  carried=<a>+<b>       the names of the claim's own `assumptions`, sorted, or `-`
  premises=<a>+<b>      the names of its `premises`, in their order, or `-`
  table=<entry>         absent, none, unknown, or names:<a>+<b> (sorted)
  extra=sha256:<hex>    of the canonical JSON of the object of all remaining fields, or `-`

and, only for a record with a refuted further support, one more field:

  refuted_supports=<n>  the number of its `further_supports` of status refuted, at least 1

The further supports themselves are among the remaining fields, so `extra` covers their
texts; this field makes a refuted one visible to a reader that has the pin only.

Canonical JSON has sorted keys, no spaces, non-ASCII characters as themselves and every
number exactly as the manifest writes it, so the order of the keys of an object does not
matter, and any other spelling of a number does (`1.0` and `1.00`, `0` and `-0`, `1e5` and
`1E5` differ): a number is never converted, so two numerals are equal only as texts. Two
records equal in every field give two equal lines: the pin is a multiset. The lines are
sorted as texts, by code point. An id or a subject with a tab or a line break, a name with
one of those or a `+`, and an empty value or the value `-` for any of them are rejected,
since the line could then be read in two ways. No other character is rejected, as in the
printer of the table (`Evidentc.AssumptionTable.line`).

`verify` fails, with one line per problem on standard error, when an input is rejected (above),
when the manifests hold no claim, when PIN does not exist, when PIN is not in canonical form
(the header, every line with exactly these fields in this order and well-formed values, the
lines sorted, each ending with a newline), or when PIN differs from what the manifests and
the table give. For a difference from a PIN in canonical form it prints first what changed, by
the key (manifest, claim, subject, domain): `record added`, `record removed`, and, for a key
with one record on each side, the fields that changed (`evidence replaced`,
`status tested -> proven`, `table none -> unknown`); a separate line
`!! refuted record removed` for a key that has fewer refuted records now than in the
committed pin, whether the record was dropped or its supports changed; and a separate line
`!! refuted support removed` for a key that has as many refuted records and fewer refuted
supports. Then a unified diff (- committed, + now) and the hint to rerun with --update. For a
PIN that is not in canonical form its records cannot be told, so there is no such summary and
no `!!` line: only the reasons and the diff.

With `--update` it writes PIN instead of comparing (atomically: a temporary file in the same
directory, then a rename), only after every check of the inputs has passed, and prints the
same summary of the changes, `!!` lines included, on standard output. It writes nothing and
exits with code 1, printing that summary on standard error instead, when the summary has a
`!!` line, unless `--allow-refuted-removal` is given; and it writes nothing and exits with
code 2 when PIN exists and is not in canonical form: restore the committed pin first.
When PIN does not exist it is created. A creation has no earlier state to compare with: it
reports no change, and no removal of a refuted record, whatever a deleted pin held. On
success `verify` prints `claims-pin: <n> records, <m> refuted, table <absent|k entries>`.

`retired` compares two pin files and reads nothing else; it runs no code of the head
revision. It fails unless every key of BASEPIN has at least as many refuted records and as
many refuted supports in HEADPIN, or is listed in the `--retired` file, one line per
retirement:

  manifest=<path><TAB>claim=<id><TAB>subject=<..><TAB>domain=<..><TAB>reason=<text>

with a reason that is not empty. An entry that matches no key with a removed refuted record
or support is stale and fails too, as does an entry given twice. Both pins must be in
canonical form. A HEADPIN that does not exist counts as every record removed. This subcommand
is provided for a later CI step that has the pin of the base revision; nothing calls it yet.

`self-test` runs the subcommands on small files held in this script, in a temporary
directory, and fails unless each case is accepted or rejected for the stated reason.

Exit code 0: the checks passed; 1: a check failed; 2: wrong usage, or `--update` of a pin
that is not in canonical form.

What this does not detect:

  * a member of a manifest other than `claims` (for example `assumed_operations`, `cost`,
    `model`): it is not read, so a change of it changes no pin. It is the next thing to pin.
  * a pin deleted and created again with `--update`: the creation compares with nothing (above).
    The deletion and the new file are in the diff of the change.
  * a refuted further support in a pin written before the field `refuted_supports` existed:
    such a line has no count, and `retired` reads it as none. `verify` fails on it, since the
    line differs.
  * in `retired`, a change of the evidence, the scope or another field of a record that stays
    refuted: it compares counts only. `verify` reports such a change.
  * whether a unit pinned with `table=absent` has a table after all: without `--table` nothing
    is read, and nothing checks that the generator prints none.
  * a generator's table of subjects or of input ranges (`subjectOf`, `DomainTable` in
    `Evidentc/Claim.lean`): the manifest does not carry what they answer, and only the
    assumption table is read (`--table`). Changing one of them alone can turn an unmet
    requirement into a met one with every pin unchanged. No unit uses either table yet; a unit
    that does needs them pinned first.
  * whether the table that a generator prints is the one that its check reads. In the unit
    that pins a table, both commands name the same function; that is known by reading its
    source, and no check compares them.
  * the order of the names of a table entry, and of a claim's `assumptions`: both are sorted
    before they are compared.
  * a regression of this script that its self-test would find, in a unit whose check does not
    run the self-test. One unit's check runs it (`experiments/assumed-ops/check.sh`).
  * a generator and its pin changed together in one change. The pin makes the change
    visible in the diff; it does not judge it. Only review does.
  * whether the evidence is true, or whether its text describes accurately what was done.
  * evidence whose text is unchanged while the thing it names changed. The digest is of the
    text; a file, theorem or record that the text names is not read.
  * a unit whose check does not call this script.
  * a table function that answers differently for ids that are not claims: only the lines
    for claim ids are accepted, so nothing is known about the others.
  * the meaning of a free-text scope: only that its text is the same.
  * an `assumptions` or `premises` array that is empty as opposed to missing: both are `-`.
"""
import argparse
import collections
import contextlib
import difflib
import hashlib
import io
import json
import os
import posixpath
import re
import sys
import tempfile

HEADER = "# claims-pin v1"
FIELDS = ("manifest", "claim", "subject", "domain", "status", "evidence", "scope", "carried",
          "premises", "table", "extra")
SUPPORTS = "refuted_supports"  # a field of the line only when its value is not "0"
KEY = 4  # the first four fields identify a record
STATUS = FIELDS.index("status")
DIGESTED = ("evidence", "scope", "extra", "domain")  # a change is reported as "replaced"
STATUSES = ("proven", "tested", "assumed", "unknown", "refuted")
KNOWN = ("claim", "status", "evidence", "scope", "subject", "domain", "assumptions", "premises")
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
COUNT = re.compile(r"[1-9][0-9]{0,8}")
UPDATE_HINT = "Review the change, then rerun with --update."


class Rejected(Exception):
    """An input that is not accepted; the message is the problem."""


class Numeral:
    """A JSON number, as the text that the manifest writes. Not a `str`: a number is no string."""

    def __init__(self, text):
        self.text = text


def digest(text):
    return "sha256:" + hashlib.sha256(text.encode("utf-8", "surrogatepass")).hexdigest()


def canonical_json(value):
    """Sorted keys, no spaces, non-ASCII characters as themselves, numbers as written. For a
    value without a number, and for one whose numbers are integers other than `-0`, this is
    json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False) of the value
    that json.loads gives without hooks: JSON writes such an integer in one way only."""
    if isinstance(value, Numeral):
        return value.text
    if isinstance(value, dict):
        return "{" + ",".join(f"{canonical_json(k)}:{canonical_json(value[k])}" for k in sorted(value)) + "}"
    if isinstance(value, list):
        return "[" + ",".join(canonical_json(v) for v in value) + "]"
    return json.dumps(value, ensure_ascii=False)  # a string, true, false or null


def plain(value, what, where, name=False):
    """`value` if it can stand in a pin line without a second reading."""
    if not isinstance(value, str):
        raise Rejected(f"{where}: {what} must be a string")
    if value in ("", "-"):
        raise Rejected(f"{where}: {what} must not be empty or '-'")
    if any(c in value for c in "\t\n\r"):
        raise Rejected(f"{where}: {what} {value!r} contains a tab or a line break")
    if name and "+" in value:
        raise Rejected(f"{where}: {what} {value!r} contains '+', which separates names")
    try:
        value.encode("utf-8")
    except UnicodeError:
        raise Rejected(f"{where}: {what} {value!r} is not valid Unicode text") from None
    return value


def names_of(value, what, where):
    if not isinstance(value, list):
        raise Rejected(f"{where}: {what} must be an array of names")
    return [plain(v, f"a name of {what}", where, name=True) for v in value]


def read_text(path, what):
    try:
        with open(path, encoding="utf-8", newline="") as handle:
            return handle.read()
    except FileNotFoundError:
        raise Rejected(f"{what} {path} does not exist") from None
    except (OSError, UnicodeError) as error:
        raise Rejected(f"{what} {path} cannot be read: {error}") from None


def no_duplicate_keys(pairs):
    found = {}
    for key, value in pairs:
        if key in found:
            raise ValueError(f"duplicate key {key!r} in an object")
        found[key] = value
    return found


def no_constant(text):
    raise ValueError(f"{text} is not a JSON value")


def claims_of(path):
    """The claim objects of the manifest at `path`."""
    text = read_text(path, "manifest")
    try:
        data = json.loads(text, object_pairs_hook=no_duplicate_keys, parse_constant=no_constant,
                          parse_int=Numeral, parse_float=Numeral)
    except ValueError as error:
        raise Rejected(f"manifest {path}: not accepted as JSON: {error}") from None
    if not isinstance(data, dict) or not isinstance(data.get("claims"), list):
        raise Rejected(f"manifest {path}: not a manifest: expected an object with an array 'claims'")
    for number, claim in enumerate(data["claims"], 1):
        if not isinstance(claim, dict):
            raise Rejected(f"manifest {path}: claim {number} is not an object")
    return data["claims"]


def refuted_further(claim, where):
    """The number of `further_supports` of status refuted, read as Evidentc/Report.lean reads
    them (`parseManifestClaim`): an array of objects with a status, an evidence and a scope."""
    supports = claim.get("further_supports", [])
    if not isinstance(supports, list):
        raise Rejected(f"{where}: 'further_supports' is not an array")
    for support in supports:
        if (not isinstance(support, dict)
                or any(not isinstance(support.get(f), str) for f in ("status", "evidence", "scope"))
                or support["status"] not in STATUSES):
            raise Rejected(f"{where}: a further support is not an object with the strings 'status' "
                           f"(one of {', '.join(STATUSES)}), 'evidence' and 'scope'")
    return sum(support["status"] == "refuted" for support in supports)


def record_of(path, number, claim, table):
    """The pin record of one claim object, as a tuple in the order of FIELDS, then SUPPORTS."""
    where = f"manifest {path}: claim {number}"
    for field in ("claim", "status", "evidence", "scope"):
        if not isinstance(claim.get(field), str):
            raise Rejected(f"{where}: the string '{field}' is missing")
    ident = plain(claim["claim"], "the claim id", where)
    where = f"manifest {path}: claim {ident}"
    if claim["status"] not in STATUSES:
        raise Rejected(f"{where}: status {claim['status']!r} is not one of {', '.join(STATUSES)}")
    subject = plain(claim["subject"], "the subject", where) if "subject" in claim else "-"
    domain = digest(canonical_json(claim["domain"])) if "domain" in claim else "-"
    carried = sorted(names_of(claim.get("assumptions", []), "'assumptions'", where))
    premises = names_of(claim.get("premises", []), "'premises'", where)
    rest = {k: v for k, v in claim.items() if k not in KNOWN}
    if table is None:
        entry = "absent"
    elif ident not in table:
        raise Rejected(f"{where}: has no line in the table")
    else:
        entry = table[ident]
    return (path, ident, subject, domain, claim["status"], digest(claim["evidence"]),
            digest(claim["scope"]), "+".join(carried) or "-", "+".join(premises) or "-", entry,
            digest(canonical_json(rest)) if rest else "-", str(refuted_further(claim, where)))


def read_table(path):
    """The table at `path` as {claim id: entry of the pin}."""
    text = read_text(path, "table")
    table = {}
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()
    for number, line in enumerate(lines, 1):
        where = f"table {path}, line {number}"
        fields = line.split("\t")
        if len(fields) == 2 and fields[1] in ("none", "unknown"):
            entry = fields[1]
        elif len(fields) == 3 and fields[1] == "names":
            names = [plain(n, "a name", where, name=True) for n in fields[2].split("+")]
            if len(set(names)) != len(names):
                raise Rejected(f"{where}: a name is given twice: {line!r}")
            entry = "names:" + "+".join(sorted(names))
        else:
            raise Rejected(f"{where}: malformed: expected <id><TAB>none, <id><TAB>unknown or "
                           f"<id><TAB>names<TAB><a>+<b>: {line!r}")
        ident = plain(fields[0], "the claim id", where)
        if ident in table:
            raise Rejected(f"{where}: the id {ident} has a line already")
        table[ident] = entry
    return table


def check_paths(manifests):
    seen = set()
    for path in manifests:
        if not path or any(c in path for c in "\t\n\r"):
            raise Rejected(f"manifest path {path!r} is empty or contains a tab or a line break")
        if os.path.isabs(path) or posixpath.isabs(path):
            raise Rejected(f"manifest path {path} is absolute: give the path relative to the unit, "
                           "since the pin names the manifest by it")
        if ".." in path.replace("\\", "/").split("/"):
            raise Rejected(f"manifest path {path} contains '..'")
        if posixpath.normpath(path) != path:
            raise Rejected(f"manifest path {path} is not in its plain form {posixpath.normpath(path)}")
        if path in seen:
            raise Rejected(f"manifest {path} is given twice")
        seen.add(path)


def collect(manifests, table_path):
    """The records of the manifests, sorted, and the table (None without one)."""
    check_paths(manifests)
    table = read_table(table_path) if table_path is not None else None
    records, ids = [], set()
    for path in manifests:
        for number, claim in enumerate(claims_of(path), 1):
            records.append(record_of(path, number, claim, table))
            ids.add(records[-1][1])
    if table is not None:
        for ident in sorted(set(table) - ids):
            raise Rejected(f"table {table_path}: the id {ident} names no claim of the manifests given")
    if not records:
        raise Rejected("the manifests hold no claim: there is nothing to pin")
    return records, table


def line_of(record):
    pairs = list(zip(FIELDS + (SUPPORTS,), record))
    return "\t".join(f"{k}={v}" for k, v in (pairs if record[-1] != "0" else pairs[:-1]))


def render(records):
    # Sorted as lines, which is the order that parse_pin requires: as tuples, the id `a` comes
    # before `a\x01`, and as lines after it, since a tab follows the id.
    return HEADER + "\n" + "".join(line + "\n" for line in sorted(map(line_of, records)))


def sorted_names(value, unique):
    names = value.split("+")
    return ("" not in names and "-" not in names and names == sorted(names)
            and (not unique or len(set(names)) == len(names)))


def well_formed(field, value):
    if field in ("manifest", "claim", "subject"):
        return value != "" and (field == "subject" or value != "-")
    if field in ("evidence", "scope"):
        return bool(DIGEST.fullmatch(value))
    if field in ("domain", "extra"):
        return value == "-" or bool(DIGEST.fullmatch(value))
    if field == "status":
        return value in STATUSES
    if field == "carried":
        return value == "-" or sorted_names(value, unique=False)
    if field == "premises":
        return value == "-" or ("" not in value.split("+") and "-" not in value.split("+"))
    if field == SUPPORTS:
        return bool(COUNT.fullmatch(value))
    return value in ("absent", "none", "unknown") or (
        value.startswith("names:") and sorted_names(value[len("names:"):], unique=True))


def parse_pin(text, label):
    """The records of a pin file, and the reasons why it is not in canonical form."""
    problems = []

    def fail(message):
        problems.append(f"pin {label} is not in canonical form: {message}")

    if not text.endswith("\n"):
        fail("the last line does not end with a newline")
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()
    if not lines or lines[0] != HEADER:
        fail(f"the first line is not '{HEADER}'")
    else:
        lines.pop(0)
    records = []
    for number, line in enumerate(lines, 2):
        fields = line.split("\t")
        names = FIELDS + (SUPPORTS,) if len(fields) == len(FIELDS) + 1 else FIELDS
        if len(fields) != len(names) or any(not f.startswith(k + "=") for f, k in zip(fields, names)):
            fail(f"line {number} does not have exactly the fields {', '.join(FIELDS)} in this "
                 f"order, then at most {SUPPORTS}: {line!r}")
            continue
        record = tuple(f[len(k) + 1:] for f, k in zip(fields, names))
        bad = [k for k, v in zip(names, record) if not well_formed(k, v)]
        if bad:
            fail(f"line {number} has a malformed {', '.join(bad)}: {line!r}")
            continue
        records.append(record if len(names) > len(FIELDS) else record + ("0",))
    if not problems and lines != sorted(lines):
        fail("the lines are not sorted")
    return records, problems


def key_text(key):
    return "\t".join(f"{k}={v}" for k, v in zip(FIELDS, key))


def by_key(records):
    found = collections.defaultdict(list)
    for record in records:
        found[record[:KEY]].append(record)
    return found


def refuted_supports(record):
    """The number of refuted supports of a record: its own status, and its further supports."""
    return (record[STATUS] == "refuted") + int(record[-1])


def refuted_count(records):
    """The number of refuted records (`ManifestClaim.refuted` of Evidentc/Report.lean: some
    support is refuted)."""
    return sum(refuted_supports(r) > 0 for r in records)


def refuted_removed(old, new):
    """The keys with fewer refuted records in `new` than in `old`, and the keys with as many
    refuted records and fewer refuted supports; each sorted."""
    before, after = by_key(old), by_key(new)
    records, supports = [], []
    for key in sorted(before):
        o, n = before[key], after.get(key, [])
        if refuted_count(n) < refuted_count(o):
            records.append(key)
        elif sum(map(refuted_supports, n)) < sum(map(refuted_supports, o)):
            supports.append(key)
    return records, supports


def changes(old, new):
    """What differs between two lists of records, one line per change, refuted first."""
    records, supports = refuted_removed(old, new)
    lines = ([f"!! refuted record removed: {key_text(key)}" for key in records]
             + [f"!! refuted support removed: {key_text(key)}" for key in supports])
    before, after = by_key(old), by_key(new)
    for key in sorted(set(before) | set(after)):
        o, n = before.get(key, []), after.get(key, [])
        if len(o) == 1 and len(n) == 1:
            parts = [f"{f} replaced" if f in DIGESTED else f"{f} {a} -> {b}"
                     for f, a, b in zip(FIELDS + (SUPPORTS,), o[0], n[0]) if a != b]
            if parts:
                lines.append(f"record changed: {key_text(key)}: {', '.join(parts)}")
            continue
        co, cn = collections.Counter(o), collections.Counter(n)
        for record in sorted((co - cn).elements()):
            lines.append(f"record removed: {key_text(key)} (status {record[STATUS]})")
        for record in sorted((cn - co).elements()):
            lines.append(f"record added: {key_text(key)} (status {record[STATUS]})")
    return lines


def write_atomically(path, text):
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path) or ".",
                               prefix=f".{os.path.basename(path)}.", suffix=".tmp")
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as handle:
            handle.write(text)
        # mkstemp makes the file private; give it the mode of any file this process creates.
        mask = os.umask(0)
        os.umask(mask)
        os.chmod(tmp, 0o666 & ~mask)
        os.replace(tmp, path)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(tmp)
        raise


def verify(pin, manifests, table_path, update, allow_refuted_removal=False):
    """Returns the exit code, the problems (to standard error) and the lines for standard
    output."""
    problems, lines, usage = verify_lines(pin, manifests, table_path, update, allow_refuted_removal)
    return (2 if usage else 1 if problems else 0), problems, lines


def verify_lines(pin, manifests, table_path, update, allow_refuted_removal):
    """The problems, the lines for standard output, and whether the call is a wrong usage."""
    try:
        records, table = collect(manifests, table_path)
    except Rejected as problem:
        return [str(problem)], [], False
    text = render(records)
    done = (f"claims-pin: {len(records)} records, {refuted_count(records)} refuted, "
            f"table {'absent' if table is None else f'{len(table)} entries'}")
    committed = None
    with contextlib.suppress(Rejected):
        committed = read_text(pin, "pin")
    if committed is None and os.path.lexists(pin):
        return [f"pin {pin} cannot be read as a text file"], [], False
    if update:
        if committed is None:
            out = [f"claims-pin: {pin} created"]
        else:
            old, problems = parse_pin(committed, pin)
            if problems:
                return problems + [
                    f"pin {pin} is not updated: --update reports what changes against the pin, and "
                    "the records of this one cannot be told. Restore the committed pin first."], [], True
            out = changes(old, records)
            if any(refuted_removed(old, records)) and not allow_refuted_removal:
                return out + [
                    f"pin {pin} is not updated: the update would remove a refuted record or support "
                    "(!! above). If that is intended, rerun with --update --allow-refuted-removal."], [], False
        if committed != text:
            write_atomically(pin, text)
        return [], out + [done], False
    return verify_only(pin, committed, text, records, done) + (False,)


def verify_only(pin, committed, text, records, done):
    if committed is None:
        return [f"pin {pin} does not exist. Run with --update to create it, and commit it."], []
    old, problems = parse_pin(committed, pin)
    if committed != text:
        if not problems:
            problems += changes(old, records)
        diff = "".join(difflib.unified_diff(committed.splitlines(keepends=True),
                                            text.splitlines(keepends=True),
                                            f"{pin} (committed)", f"{pin} (now)"))
        problems.append(diff.rstrip("\n"))
        problems.append(f"pin {pin} differs from the claims of the manifests (above, - committed, "
                        f"+ now). {UPDATE_HINT}")
    return problems, [] if problems else [done]


def read_retired(path):
    """The retirement entries at `path`, as {key: reason}."""
    text = read_text(path, "retirement file")
    lines = text.split("\n")
    if lines[-1] == "":
        lines.pop()
    wanted = FIELDS[:KEY] + ("reason",)
    entries = {}
    for number, line in enumerate(lines, 1):
        where = f"retirement file {path}, line {number}"
        fields = line.split("\t")
        if len(fields) != len(wanted) or any(not f.startswith(k + "=") for f, k in zip(fields, wanted)):
            raise Rejected(f"{where}: malformed: expected the fields {', '.join(wanted)}, separated "
                           f"by tabs: {line!r}")
        values = tuple(f[len(k) + 1:] for f, k in zip(fields, wanted))
        if not values[-1].strip():
            raise Rejected(f"{where}: the reason is empty")
        if values[:KEY] in entries:
            raise Rejected(f"{where}: this record has an entry already")
        entries[values[:KEY]] = values[-1]
    return entries


def retired(base, head, retired_path):
    """Returns the problems and the lines for standard output."""
    problems = []
    try:
        old, bad = parse_pin(read_text(base, "pin"), base)
        problems += bad
        if os.path.lexists(head):
            new, bad = parse_pin(read_text(head, "pin"), head)
            problems += bad
        else:
            new = []
            note = f"pin {head} does not exist: every record of {base} counts as removed"
        entries = read_retired(retired_path) if retired_path is not None else {}
    except Rejected as problem:
        return problems + [str(problem)], []
    if problems:
        return problems, []
    records, supports = refuted_removed(old, new)
    removed = records + supports
    for what, keys in (("record", records), ("support", supports)):
        for key in keys:
            if key not in entries:
                problems.append(f"!! refuted {what} removed without a retirement entry: {key_text(key)}")
    for key in sorted(set(entries) - set(removed)):
        problems.append(f"stale retirement entry in {retired_path}: no refuted record or support of "
                        f"{base} with this key is removed in {head}: {key_text(key)}")
    if problems:
        if not os.path.lexists(head):
            problems.insert(0, note)
        problems.append("A refuted record or support stays in the pin, or is retired with a reason: "
                        f"one line {key_text(('<..>',) * KEY)}\treason=<text> "
                        "in the retirement file.")
        return problems, []
    refuted = refuted_count(old)
    return [], [f"claims-pin retired: {refuted} refuted records in {base}, {len(removed)} "
                f"retired with a reason, none removed without one"]


# ---- self-test ----------------------------------------------------------------------------

C1 = {"claim": "sum_exact", "status": "proven", "evidence": "theorem Sum.exact", "scope": "all inputs"}
C2 = {"claim": "matches_ref", "status": "tested", "evidence": "1000 inputs, 0 mismatches",
      "scope": "x86_64 Linux"}
C3 = {"claim": "fast_path", "status": "refuted", "evidence": "counterexample 0x7f", "scope": "binary32"}
C4 = {"claim": "rel_release", "status": "assumed", "build_profile": "release",
      "evidence": "the compiler contracts fma", "scope": "release builds", "assumptions": ["ieee", "fma"],
      "premises": ["p2", "p1"]}
M = ["out/a.json", "out/b.json"]
TABLE = "sum_exact\tnone\nmatches_ref\tnone\nfast_path\tnone\nrel_release\tnames\tieee+fma\n"
NONE = "sum_exact\tnone\nmatches_ref\tnone\nfast_path\tnone\nrel_release\tnone\n"
KEY3 = "manifest=out/a.json\tclaim=fast_path\tsubject=-\tdomain=-"
FS_R = {"status": "refuted", "evidence": "counterexample 0x80", "scope": "binary32"}
FS_T = {"status": "tested", "evidence": "1000 inputs", "scope": "binary32"}


def number_manifest(domain, tol):
    """A manifest of one claim whose domain and an extra field hold the given numerals."""
    return ('{"claims": [{"claim": "n", "status": "proven", "evidence": "e", "scope": "s", '
            f'"domain": {{"hi": [{domain}]}}, "tol": {tol}}}]}}\n')


def manifest(*claims):
    return json.dumps({"experiment": "demo", "claims": list(claims)}, ensure_ascii=False) + "\n"


def write(a=(C1, C2, C3), b=(C4,), **more):
    """A step that writes the two manifests, and the files of `more` (table, retired)."""
    files = {"out/a.json": manifest(*a), "out/b.json": manifest(*b)}
    files.update({name + ".txt": text for name, text in more.items()})
    return ("write", files)


def run(argv, code, *present, absent=()):
    return ("run", argv, code, present, absent)


def edit(path, change):
    return ("edit", path, change)


def with_(base, /, **fields):
    return {**base, **fields}


PIN = ["verify", "pin.txt"]
UPDATE = run(PIN + ["--update"] + M, 0, "4 records, 1 refuted, table absent", "pin.txt created")
CHECK = PIN + M
T = ["--table", "table.txt"]
TUPDATE = run(PIN + ["--update"] + T + M, 0, "4 records, 1 refuted, table 4 entries")
TCHECK = PIN + T + M
DIFFERS = "Review the change, then rerun with --update."
NONCANON = "is not in canonical form"


def swap_lines(text):
    lines = text.split("\n")
    lines[1], lines[2] = lines[2], lines[1]
    return "\n".join(lines)


def pins(head_a):
    """Steps that write base.pin from the full manifests and head.pin with `head_a` as a.json."""
    return [write(), run(["verify", "base.pin", "--update"] + M, 0),
            write(a=head_a), run(["verify", "head.pin", "--update"] + M, 0)]


RET = ["retired", "--base", "base.pin", "--head", "head.pin"]
ENTRY = KEY3 + "\treason=the fast path was removed from the generator\n"

# Each case: a name and its steps, run in order in a directory of its own. A `write` step
# writes files, an `edit` step rewrites one, and a `run` step runs this script with the given
# arguments and states the exit code, texts that the output must hold and texts it must not.
CASES = [
    ("round trip: update, then verify; update again changes nothing",
     [write(), UPDATE, run(CHECK, 0, "claims-pin: 4 records, 1 refuted, table absent"),
      run(PIN + ["--update"] + M, 0, absent=["record changed", "record added", "record removed", "created"])]),
    ("verify without a pin", [write(), run(CHECK, 1, "pin.txt does not exist")]),
    ("evidence replaced, the number of records the same",
     [write(), UPDATE, write(a=(C1, with_(C2, evidence="2000 inputs, 0 mismatches"), C3)),
      run(CHECK, 1, "claim=matches_ref", "evidence replaced", DIFFERS, absent=["refuted record removed"])]),
    ("scope replaced", [write(), UPDATE, write(a=(C1, with_(C2, scope="any host"), C3)),
                        run(CHECK, 1, "scope replaced", absent=["evidence replaced"])]),
    ("a status raised", [write(), UPDATE, write(a=(C1, with_(C2, status="proven"), C3)),
                         run(CHECK, 1, "status tested -> proven", absent=["refuted record removed"])]),
    ("a record dropped", [write(), UPDATE, write(a=(C2, C3)),
                          run(CHECK, 1, "record removed: manifest=out/a.json\tclaim=sum_exact", DIFFERS,
                              absent=["refuted record removed"])]),
    ("a record added", [write(), UPDATE, write(b=(C4, with_(C1, claim="new_claim"))),
                        run(CHECK, 1, "record added: manifest=out/b.json\tclaim=new_claim")]),
    ("a refuted record dropped",
     [write(), UPDATE, write(a=(C1, C2)), run(CHECK, 1, "!! refuted record removed: " + KEY3, DIFFERS)]),
    ("a refuted record replaced by another claim, the number of records the same",
     [write(), UPDATE, write(a=(C1, C2, with_(C1, claim="other"))),
      run(CHECK, 1, "!! refuted record removed: " + KEY3, "record added")]),
    ("refuted changed to tested",
     [write(), UPDATE, write(a=(C1, C2, with_(C3, status="tested"))),
      run(CHECK, 1, "!! refuted record removed: " + KEY3, "status refuted -> tested")]),
    ("one of two refuted records with the same key dropped",
     [write(a=(C1, C2, C3, with_(C3, evidence="counterexample 0x80"))),
      run(PIN + ["--update"] + M, 0, "5 records, 2 refuted"), write(),
      run(CHECK, 1, "!! refuted record removed: " + KEY3, "record removed")]),
    ("--update reports the change and writes the pin",
     [write(), UPDATE, write(a=(C1, with_(C2, evidence="2000 inputs"), C3)),
      run(PIN + ["--update"] + M, 0, "claim=matches_ref", "evidence replaced", "4 records, 1 refuted",
          absent=["!!"]),
      run(CHECK, 0)]),
    ("--update that removes a refuted record writes nothing, unless allowed",
     [write(), UPDATE, write(a=(C1, C2)),
      run(PIN + ["--update"] + M, 1, "!! refuted record removed: " + KEY3, "is not updated",
          "--allow-refuted-removal", absent=["3 records"]),
      write(), run(CHECK, 0), write(a=(C1, C2)),
      run(PIN + ["--update", "--allow-refuted-removal"] + M, 0, "!! refuted record removed: " + KEY3,
          "3 records, 0 refuted"),
      run(CHECK, 0)]),
    ("--update of a pin that is not in canonical form writes nothing",
     [write(), UPDATE, edit("pin.txt", swap_lines), write(a=(C1, C2)),
      run(PIN + ["--update", "--allow-refuted-removal"] + M, 2, "the lines are not sorted",
          "Restore the committed pin first", absent=["records,"]),
      write(), run(CHECK, 1, "the lines are not sorted")]),
    ("--update creates an absent pin, comparing with nothing",
     [write(a=(C1, C2)), run(PIN + ["--update"] + M, 0, "pin.txt created", "3 records, 0 refuted",
                             absent=["!!", "record added", "record removed"]), run(CHECK, 0)]),
    ("usage: --allow-refuted-removal without --update", [write(), run(PIN + ["--allow-refuted-removal"] + M, 2)]),
    ("--update with a rejected input leaves the pin as it was",
     [write(), UPDATE, write(a=(C1, C2, with_(C3, status="disproven"))),
      run(PIN + ["--update"] + M, 1, "status 'disproven' is not one of"), write(), run(CHECK, 0)]),
    ("round trip with a table", [write(table=TABLE), TUPDATE, run(TCHECK, 0, "table 4 entries")]),
    ("a table entry none changed to unknown",
     [write(table=TABLE), TUPDATE, write(table=TABLE.replace("sum_exact\tnone", "sum_exact\tunknown")),
      run(TCHECK, 1, "claim=sum_exact", "table none -> unknown", DIFFERS)]),
    ("a table entry none changed to names",
     [write(table=TABLE), TUPDATE, write(table=TABLE.replace("sum_exact\tnone", "sum_exact\tnames\tfma")),
      run(TCHECK, 1, "table none -> names:fma")]),
    ("a table entry with one name fewer",
     [write(table=TABLE), TUPDATE, write(table=TABLE.replace("ieee+fma", "ieee")),
      run(TCHECK, 1, "table names:fma+ieee -> names:ieee")]),
    ("the names of a table entry in another order, and no final newline",
     [write(table=TABLE), TUPDATE, write(table=TABLE.replace("ieee+fma", "fma+ieee").rstrip("\n")),
      run(TCHECK, 0)]),
    ("the lines of the table in another order",
     [write(table=TABLE), TUPDATE, write(table="".join(reversed(TABLE.splitlines(keepends=True)))),
      run(TCHECK, 0)]),
    ("a table with an id that is no claim",
     [write(table=TABLE + "ghost\tnone\n"), run(PIN + ["--update"] + T + M, 1, "the id ghost names no claim"),
      run(TCHECK, 1, "the id ghost names no claim")]),
    ("a claim missing from the table",
     [write(table=TABLE.replace("matches_ref\tnone\n", "")),
      run(PIN + ["--update"] + T + M, 1, "claim matches_ref: has no line in the table")]),
    ("no table is not a table of none",
     [write(table=NONE), UPDATE, run(TCHECK, 1, "table absent -> none", DIFFERS),
      run(PIN + ["--update"] + T + M, 0, "table absent -> none"), run(TCHECK, 0),
      run(CHECK, 1, "table none -> absent")]),
    ("a table that is missing", [write(), run(TCHECK, 1, "table table.txt does not exist")]),
    ("a table with a malformed line", [write(table=TABLE + "sum_exact none\n"), run(TCHECK, 1, "malformed")]),
    ("a table with an unknown kind", [write(table=TABLE.replace("\tunknown", "\tnone").replace(
        "sum_exact\tnone", "sum_exact\tmaybe")), run(TCHECK, 1, "malformed")]),
    ("a table with none and names", [write(table=TABLE.replace("sum_exact\tnone", "sum_exact\tnone\tfma")),
                                     run(TCHECK, 1, "malformed")]),
    ("a table with an empty line", [write(table=TABLE + "\n"), run(TCHECK, 1, "malformed")]),
    ("a table with an id twice", [write(table=TABLE + "sum_exact\tunknown\n"),
                                  run(TCHECK, 1, "the id sum_exact has a line already")]),
    ("a table with an empty name", [write(table=TABLE.replace("ieee+fma", "ieee++fma")),
                                    run(TCHECK, 1, "a name must not be empty")]),
    ("a table with names and no name", [write(table=TABLE.replace("ieee+fma", "")),
                                        run(TCHECK, 1, "a name must not be empty")]),
    ("a table with a name twice", [write(table=TABLE.replace("ieee+fma", "ieee+fma+ieee")),
                                   run(TCHECK, 1, "a name is given twice")]),
    ("two identical records, then one",
     [write(a=(C1, C1, C2, C3)), run(PIN + ["--update"] + M, 0, "5 records, 1 refuted"), run(CHECK, 0), write(),
      run(CHECK, 1, "record removed: manifest=out/a.json\tclaim=sum_exact", DIFFERS)]),
    ("one record, then two identical ones",
     [write(), UPDATE, write(a=(C1, C1, C2, C3)),
      run(CHECK, 1, "record added: manifest=out/a.json\tclaim=sum_exact")]),
    ("the manifests and their claims in another order",
     [write(), UPDATE, write(a=(C3, C1, C2)), run(PIN + ["out/b.json", "out/a.json"], 0)]),
    ("a claim moved to the other manifest",
     [write(), UPDATE, write(a=(C2, C3), b=(C4, C1)),
      run(CHECK, 1, "record removed: manifest=out/a.json\tclaim=sum_exact",
          "record added: manifest=out/b.json\tclaim=sum_exact")]),
    ("a pin that is not sorted", [write(), UPDATE, edit("pin.txt", swap_lines),
                                  run(CHECK, 1, NONCANON, "the lines are not sorted")]),
    ("a pin without its header", [write(), UPDATE, edit("pin.txt", lambda t: t.split("\n", 1)[1]),
                                  run(CHECK, 1, NONCANON, "the first line is not")]),
    ("a pin with a line that is no record", [write(), UPDATE, edit("pin.txt", lambda t: t + "reviewed\n"),
                                             run(CHECK, 1, NONCANON, "line 6 does not have exactly")]),
    ("a pin with one more field in a line",
     [write(), UPDATE, edit("pin.txt", lambda t: t.replace("\n", "\tnote=x\n")),
      run(CHECK, 1, NONCANON, "does not have exactly")]),
    ("a pin with a shortened digest",
     [write(), UPDATE, edit("pin.txt", lambda t: re.sub(r"evidence=sha256:[0-9a-f]{8}", "evidence=sha256:", t)),
      run(CHECK, 1, NONCANON, "malformed evidence")]),
    ("a pin without its last newline", [write(), UPDATE, edit("pin.txt", lambda t: t.rstrip("\n")),
                                        run(CHECK, 1, NONCANON, "does not end with a newline")]),
    ("a key twice in a claim object",
     [("write", {"out/a.json": '{"claims": [{"claim": "c", "status": "refuted", "status": "proven", '
                               '"evidence": "e", "scope": "s"}]}\n'}),
      run(PIN + ["--update", "out/a.json"], 1, "duplicate key 'status'")]),
    ("a manifest that is an array", [("write", {"out/a.json": "[]\n"}),
                                     run(PIN + ["--update", "out/a.json"], 1, "not a manifest")]),
    ("a manifest whose claims are not objects", [("write", {"out/a.json": '{"claims": ["c"]}\n'}),
                                                 run(PIN + ["--update", "out/a.json"], 1, "is not an object")]),
    ("a manifest that is not JSON", [("write", {"out/a.json": '{"claims": [\n'}),
                                     run(PIN + ["--update", "out/a.json"], 1, "not accepted as JSON")]),
    ("a manifest without claims", [write(a=(), b=()), run(PIN + ["--update"] + M, 1, "hold no claim")]),
    ("a manifest that is missing", [write(), run(PIN + ["--update", "out/c.json"], 1, "does not exist")]),
    ("a claim without evidence", [write(a=({"claim": "c", "status": "proven", "scope": "s"},)),
                                  run(PIN + ["--update"] + M, 1, "the string 'evidence' is missing")]),
    ("a status that is none of the five", [write(a=(with_(C1, status="verified"),)),
                                           run(PIN + ["--update"] + M, 1, "status 'verified' is not one of")]),
    ("a claim id with a tab", [write(a=(with_(C1, claim="a\tb"),)),
                               run(PIN + ["--update"] + M, 1, "contains a tab or a line break")]),
    ("an assumption name with a plus", [write(a=(with_(C1, assumptions=["a+b"]),)),
                                        run(PIN + ["--update"] + M, 1, "contains '+'")]),
    ("a subject that is a dash", [write(a=(with_(C1, subject="-"),)),
                                  run(PIN + ["--update"] + M, 1, "the subject must not be empty or '-'")]),
    ("an absolute manifest path", [write(), run(PIN + [os.path.abspath(os.sep + "tmp/a.json")], 1, "is absolute")]),
    ("a manifest path with ..", [write(), run(PIN + ["out/../out/a.json"], 1, "contains '..'")]),
    ("a manifest path that is not plain", [write(), run(PIN + ["./out/a.json"], 1, "not in its plain form")]),
    ("a manifest given twice", [write(), run(PIN + ["out/a.json", "out/a.json"], 1, "is given twice")]),
    ("a subject added to a claim",
     [write(), UPDATE, write(a=(with_(C1, subject="f32"), C2, C3)),
      run(CHECK, 1, "record removed: manifest=out/a.json\tclaim=sum_exact\tsubject=-",
          "record added: manifest=out/a.json\tclaim=sum_exact\tsubject=f32")]),
    ("a domain added to a claim",
     [write(), UPDATE, write(a=(with_(C1, domain={"bits": 32}), C2, C3)),
      run(CHECK, 1, "record removed: manifest=out/a.json\tclaim=sum_exact\tsubject=-\tdomain=- ",
          "record added: manifest=out/a.json\tclaim=sum_exact\tsubject=-\tdomain=sha256:")]),
    ("one claim id for two subjects, the evidence of one replaced",
     [write(a=(with_(C1, subject="f32"), with_(C1, subject="f64"), C3)),
      run(PIN + ["--update"] + M, 0, "4 records"),
      write(a=(with_(C1, subject="f32"), with_(C1, subject="f64", evidence="theorem Other"), C3)),
      run(CHECK, 1, "subject=f64\tdomain=-: evidence replaced", absent=["subject=f32\tdomain=-:"])]),
    ("the keys of a domain in another order",
     [write(a=(with_(C1, domain={"bits": 32, "range": [0, 1], "mode": {"a": 1, "b": None}}), C2, C3)),
      run(PIN + ["--update"] + M, 0),
      write(a=(with_(C1, domain={"mode": {"b": None, "a": 1}, "range": [0, 1], "bits": 32}), C2, C3)),
      run(CHECK, 0)]),
    ("the elements of a domain array in another order",
     [write(a=(with_(C1, domain={"range": [0, 1]}), C2, C3)), run(PIN + ["--update"] + M, 0),
      write(a=(with_(C1, domain={"range": [1, 0]}), C2, C3)), run(CHECK, 1, "record removed", "record added")]),
    ("a build profile changed", [write(), UPDATE, write(b=(with_(C4, build_profile="debug"),)),
                                 run(CHECK, 1, "claim=rel_release", "extra replaced")]),
    ("a further support added",
     [write(), UPDATE,
      write(a=(C1, with_(C2, further_supports=[{"status": "refuted", "evidence": "e", "scope": "s"}]), C3)),
      run(CHECK, 1, "claim=matches_ref", "extra replaced")]),
    ("a refuted further support gives the field refuted_supports",
     [write(a=(C1, with_(C2, further_supports=[FS_R, FS_T]), C3)),
      run(PIN + ["--update"] + M, 0, "4 records, 2 refuted"),
      run(CHECK, 0), edit("pin.txt", lambda t: t.replace("\trefuted_supports=1\n", "\n")),
      run(CHECK, 1, "claim=matches_ref", "refuted_supports 0 -> 1", DIFFERS)]),
    ("a refuted further support removed from a record that stays refuted",
     [write(a=(C1, C2, with_(C3, further_supports=[FS_R]))), run(PIN + ["--update"] + M, 0, "4 records, 1 refuted"),
      write(), run(CHECK, 1, "!! refuted support removed: " + KEY3, "refuted_supports 1 -> 0",
                    absent=["!! refuted record removed"]),
      run(PIN + ["--update"] + M, 1, "!! refuted support removed: " + KEY3, "is not updated"),
      run(PIN + ["--update", "--allow-refuted-removal"] + M, 0, "!! refuted support removed"), run(CHECK, 0)]),
    ("a refuted further support turned tested, the record's own status refuted",
     [write(a=(C1, C2, with_(C3, further_supports=[FS_R]))), run(PIN + ["--update"] + M, 0),
      write(a=(C1, C2, with_(C3, further_supports=[FS_T]))), run(CHECK, 1, "!! refuted support removed: " + KEY3)]),
    ("the only refuted support of a record is a further one, and it is removed",
     [write(a=(C1, with_(C2, further_supports=[FS_R]), C3)), run(PIN + ["--update"] + M, 0, "2 refuted"),
      write(), run(CHECK, 1, "!! refuted record removed: manifest=out/a.json\tclaim=matches_ref")]),
    ("a further support that is not an object with a status, an evidence and a scope",
     [write(a=(with_(C1, further_supports=[{"status": "refuted", "evidence": "e"}]),)),
      run(PIN + ["--update"] + M, 1, "a further support is not an object"),
      write(a=(with_(C1, further_supports=[with_(FS_R, status="disproven")]),)),
      run(PIN + ["--update"] + M, 1, "a further support is not an object"),
      write(a=(with_(C1, further_supports=FS_R),)), run(PIN + ["--update"] + M, 1, "is not an array")]),
    ("retired: a refuted further support removed from a record that stays refuted",
     [write(a=(C1, C2, with_(C3, further_supports=[FS_R]))), run(["verify", "base.pin", "--update"] + M, 0),
      write(), run(["verify", "head.pin", "--update"] + M, 0),
      run(RET, 1, "!! refuted support removed without a retirement entry: " + KEY3),
      ("write", {"retired.txt": ENTRY}), run(RET + ["--retired", "retired.txt"], 0, "1 retired with a reason")]),
    *[(f"a number written {a} then {b}",
       [("write", {"out/a.json": number_manifest(a, a)}), run(PIN + ["--update", "out/a.json"], 0),
        run(PIN + ["out/a.json"], 0), ("write", {"out/a.json": number_manifest(b, a)}),
        run(PIN + ["out/a.json"], 1, "record added: manifest=out/a.json\tclaim=n\tsubject=-\tdomain=sha256:"),
        ("write", {"out/a.json": number_manifest(a, b)}), run(PIN + ["out/a.json"], 1, "extra replaced")])
      for a, b in (("9007199254740992.0", "9007199254740993.0"), ("1e400", "1e999"), ("-0", "0"),
                   ("1.5e300", "1.5000000000000001e300"), ("1.0", "1.00"), ("1e5", "1E5"),
                   ("10", "1e1"), ("0.1", "0.10000000000000002"))],
    ("ids a and a\\u0001, which sort apart as tuples and as lines",
     [write(a=(C1, with_(C1, claim="a"), with_(C1, claim="a\u0001"), with_(C1, claim="a\u0001b"))),
      run(PIN + ["--update"] + M, 0, "5 records"), run(CHECK, 0)]),
    ("a carried assumption dropped", [write(), UPDATE, write(b=(with_(C4, assumptions=["ieee"]),)),
                                      run(CHECK, 1, "carried fma+ieee -> ieee")]),
    ("the carried assumptions in another order", [write(), UPDATE, write(b=(with_(C4, assumptions=["fma", "ieee"]),)),
                                                  run(CHECK, 0)]),
    ("the premises in another order", [write(), UPDATE, write(b=(with_(C4, premises=["p1", "p2"]),)),
                                       run(CHECK, 1, "premises p2+p1 -> p1+p2")]),
    ("retired: nothing removed", pins((C1, C2, C3)) + [run(RET, 0, "1 refuted records in base.pin, 0 retired")]),
    ("retired: a record that is not refuted removed", pins((C2, C3)) + [run(RET, 0)]),
    ("retired: a refuted record removed without an entry",
     pins((C1, C2)) + [run(RET, 1, "!! refuted record removed without a retirement entry: " + KEY3)]),
    ("retired: a refuted record changed to tested without an entry",
     pins((C1, C2, with_(C3, status="tested"))) + [run(RET, 1, "!! refuted record removed without")]),
    ("retired: a refuted record removed with an entry",
     pins((C1, C2)) + [("write", {"retired.txt": ENTRY}),
                       run(RET + ["--retired", "retired.txt"], 0, "1 retired with a reason")]),
    ("retired: a stale entry",
     pins((C1, C2, C3)) + [("write", {"retired.txt": ENTRY}),
                           run(RET + ["--retired", "retired.txt"], 1, "stale retirement entry")]),
    ("retired: an entry for a record that was never refuted",
     pins((C2, C3)) + [("write", {"retired.txt": ENTRY.replace("fast_path", "sum_exact")}),
                       run(RET + ["--retired", "retired.txt"], 1, "stale retirement entry")]),
    ("retired: an entry without a reason",
     pins((C1, C2)) + [("write", {"retired.txt": KEY3 + "\treason= \n"}),
                       run(RET + ["--retired", "retired.txt"], 1, "the reason is empty")]),
    ("retired: a malformed entry",
     pins((C1, C2)) + [("write", {"retired.txt": "fast_path was removed\n"}),
                       run(RET + ["--retired", "retired.txt"], 1, "malformed")]),
    ("retired: an entry twice",
     pins((C1, C2)) + [("write", {"retired.txt": ENTRY + ENTRY}),
                       run(RET + ["--retired", "retired.txt"], 1, "has an entry already")]),
    ("retired: a retirement file that is missing",
     pins((C1, C2)) + [run(RET + ["--retired", "retired.txt"], 1, "retired.txt does not exist")]),
    ("retired: a head pin that is missing",
     pins((C1, C2, C3)) + [run(RET[:3] + ["--head", "none.pin"], 1, "none.pin does not exist",
                               "!! refuted record removed without")]),
    ("retired: a head pin that is missing, with an entry",
     pins((C1, C2, C3)) + [("write", {"retired.txt": ENTRY}),
                           run(RET[:3] + ["--head", "none.pin", "--retired", "retired.txt"], 0)]),
    ("retired: a base pin that is missing",
     pins((C1, C2, C3)) + [run(["retired", "--base", "none.pin", "--head", "head.pin"], 1, "does not exist")]),
    ("retired: a refuted line of the base made a comment",
     pins((C1, C2)) + [edit("base.pin", lambda t: t.replace("manifest=out/a.json\tclaim=fast_path",
                                                             "# manifest=out/a.json\tclaim=fast_path")),
                       run(RET, 1, NONCANON)]),
    ("retired: a head pin with a refuted line that is no record",
     pins((C1, C2)) + [edit("head.pin", lambda t: t + KEY3 + "\tstatus=refuted\n"), run(RET, 1, NONCANON)]),
    ("usage: no subcommand", [run([], 2)]),
    ("usage: an unknown subcommand", [run(["pin"], 2)]),
    ("usage: verify without a manifest", [run(["verify", "pin.txt"], 2)]),
    ("usage: verify with an unknown option", [write(), run(PIN + ["--force"] + M, 2)]),
    ("usage: retired without --base", [run(["retired", "--head", "head.pin"], 2)]),
    ("usage: self-test with an argument", [run(["self-test", "x"], 2)]),
]


def call(argv):
    """The exit code and the output of this script run with `argv`."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
        try:
            code = main(["claims-pin.py"] + argv)
        except SystemExit as stop:
            code = stop.code
    return code, out.getvalue()


def self_test():
    failed = 0
    start = os.getcwd()
    with tempfile.TemporaryDirectory() as tmp:
        try:
            for index, (what, steps) in enumerate(CASES):
                base = os.path.join(tmp, str(index))
                os.makedirs(os.path.join(base, "out"))
                os.chdir(base)
                wrong = None
                for step in steps:
                    if step[0] == "write":
                        for name, text in step[1].items():
                            with open(name, "w", encoding="utf-8", newline="") as handle:
                                handle.write(text)
                    elif step[0] == "edit":
                        with open(step[1], encoding="utf-8", newline="") as handle:
                            before = handle.read()
                        after = step[2](before)
                        if after == before:  # the text that the edit expects is not there
                            wrong = f"the edit of {step[1]} changes nothing: {before.strip()[:400]}"
                            break
                        with open(step[1], "w", encoding="utf-8", newline="") as handle:
                            handle.write(after)
                    else:
                        _, argv, code, present, absent = step
                        got, text = call(argv)
                        missing = [p for p in present if p not in text]
                        extra = [a for a in absent if a in text]
                        if got != code or missing or extra:
                            wrong = (f"{' '.join(argv)}: exit {got}, expected {code}; missing {missing}; "
                                     f"unexpected {extra}; output: {text.strip()[:400]}")
                            break
                print(f"{'FAIL' if wrong else 'ok'}: {what}" + (f": {wrong}" if wrong else ""))
                failed += bool(wrong)
        finally:
            os.chdir(start)
    if failed:
        print(f"self-test: {failed} case(s) failed", file=sys.stderr)
        return 1
    print(f"self-test: {len(CASES)} cases passed")
    return 0


def main(argv):
    if argv[1:] == ["self-test"]:
        return self_test()
    parser = argparse.ArgumentParser(prog="claims-pin.py",
                                     description="See the docstring of scripts/claims-pin.py.")
    commands = parser.add_subparsers(dest="command", required=True)
    p = commands.add_parser("verify")
    p.add_argument("pin", metavar="PIN")
    p.add_argument("--update", action="store_true")
    p.add_argument("--allow-refuted-removal", action="store_true")
    p.add_argument("--table", metavar="FILE")
    p.add_argument("manifests", metavar="MANIFEST", nargs="+")
    p = commands.add_parser("retired")
    p.add_argument("--base", required=True, metavar="BASEPIN")
    p.add_argument("--head", required=True, metavar="HEADPIN")
    p.add_argument("--retired", metavar="FILE")
    commands.add_parser("self-test")
    args = parser.parse_args(argv[1:])
    if args.command == "self-test":  # reached only with further arguments, which argparse rejects
        return self_test()
    if args.command == "verify":
        if args.allow_refuted_removal and not args.update:
            parser.error("--allow-refuted-removal is an option of --update")
        code, problems, lines = verify(args.pin, args.manifests, args.table, args.update,
                                       args.allow_refuted_removal)
    else:
        problems, lines = retired(args.base, args.head, args.retired)
        code = 1 if problems else 0
    for line in lines:
        print(line)
    for line in problems:
        print(line, file=sys.stderr)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv))

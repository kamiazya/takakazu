"""Builds out/gpu.html from gpu.html.in and the generated out/xorshift32.wesl."""
step = open("out/xorshift32.wesl").read()
open("out/gpu.html", "w").write(open("gpu.html.in").read().replace("@@STEP@@", step))

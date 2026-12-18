/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

/-!
# Running an oracle on a large input

`IO.Process.output cfg (some input)` on Lean v4.36.0 writes all of `input`
before it starts reading the child's output, so an oracle whose output
fills the pipe blocks, and so does the harness.  `outputWithInput` writes
the input from a separate task while reading the output.
-/

namespace HardwareFloatTest

/-- Run `cmd` with `input` on its standard input, to completion; its exit
code, standard output and standard error. -/
def outputWithInput (cmd : String) (input : String) : IO IO.Process.Output := do
  let child ← IO.Process.spawn { cmd, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  -- the task holds the only reference to `stdin`, which closes when it finishes
  let writer ← IO.asTask (prio := .dedicated) do
    stdin.putStr input
    stdin.flush
  let stderr ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let stdout ← child.stdout.readToEnd
  let exitCode ← child.wait
  let stderr ← IO.ofExcept stderr.get
  -- a write error (the child exited without reading everything) is reported
  -- through the exit code and standard error
  if let .error e := writer.get then
    if exitCode == 0 then throw e
  return { exitCode, stdout, stderr }

end HardwareFloatTest

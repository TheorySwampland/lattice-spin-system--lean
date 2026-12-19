# Repository Guide

Repository for AI research.

## Exploration Task

Each **exploration task** works in one **research unit** `research/<unit>/`.

* Its entry is `ENTRY.md`, and its architecture follows the needs of the exploration, for example `input/`, `work/` and `output/`.

* Exploration tasks must not modify this `AGENTS.md`.

## Other Task

For other tasks, read `AGENTS2.md`; exploration tasks and their subagents should not read it.

## Convention

* LaTeX
    * Prefer `latexmk` for its default configuration.

* Python
    * Use `uv` for dependencies and `uv run <command>` for execution.

* Wolfram
    * Prefer file-based execution with `WolframKernel -script <file.wl>`.

* Lean
    * Manage toolchains with `elan`.
    * Share large local dependencies via `lake` overrides to save space.

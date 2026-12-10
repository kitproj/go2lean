---
name: scope-stdlib-models-only
description: Agents work on stdlib models in go2lean, plus the shared-memory steps of #62 that Alex asked for; no other language, tool or external-module work unless Alex asks
metadata:
  type: project
---

Agents work on standard library models (Lean models of stdlib functions, with proved specs, run-diff coverage and docs). Do not start work on other Go language features (closures, variadic, init), tool changes, or external modules (logrus, k8s, cron) unless Alex asks for that item.

Exception: Alex asked for #62 (shared memory) on 2026-12-09 and agreed its design (PR #83, `docs/design/shared-memory.md`) and plan order. Its steps #84–#90 are in scope, in order: #84 first, level 1 (#85–#88), then the heap spike #89, then #90 only if the spike says go. Heap types are marked by hand with `//lean:heap` (Alex's choice). #91 (function value in a struct) is not in scope until Alex asks.

**Why:** Alex, 2026-12-09: "We should only be doing stdlib." Later the same day Alex asked to work on #62.

**How to apply:** pick work from stdlib-model issues (#59, #60, #70 and the stdlib leftovers of #40, #45) and the #62 steps above. Leave other language and tool issues (#61, #66–#69, #91) open and unassigned. Issues about external modules were closed as not planned (#71, #72). If a stdlib model needs a language feature, say so and ask; do not build the feature.

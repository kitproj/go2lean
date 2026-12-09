---
name: scope-stdlib-models-only
description: Agents work only on standard library models in go2lean; no language features, tool work or external modules unless Alex asks
metadata:
  type: project
---

Agents work only on standard library models (Lean models of stdlib functions, with proved specs, run-diff coverage and docs). Do not start work on Go language features (closures, variadic, init, aliasing design), tool changes, or external modules (logrus, k8s, cron) unless Alex asks for that item.

**Why:** Alex, 2026-12-09: "We should only be doing stdlib." Asked to choose, Alex picked "Stdlib models only" over "stdlib + the language features it needs".

**How to apply:** pick work from stdlib-model issues (#59, #60, #70 and the stdlib leftovers of #40, #45). Leave language and tool issues (#61, #62, #66–#69) open and unassigned. Issues about external modules were closed as not planned (#71, #72). If a stdlib model needs a language feature, say so and ask; do not build the feature.

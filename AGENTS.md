# Notes for agents working on go2lean

- Build and test with `make test`. [CONTRIBUTING.md](CONTRIBUTING.md) describes the layout.
- `lake build` alone is not enough, because it passes when a proof has `sorry`. The axiom check in `make test` catches that.
- An unsound translation is a bug of the highest priority. File an issue for it and fix it before other work.
- **Keep the README progress table up to date.** The README section "What it supports, and what is left" has a progress bar, the supported features and the open issues for each area. Update it in the same PR when you:
  - add support for something;
  - close or open an issue that the table links to;
  - find that a percentage no longer matches the code.

  Also review the whole table at each release. The percentages are rough estimates of how much everyday Go code in that area go2lean handles. Keep them honest, and don't round up.
- [docs/agents.md](docs/agents.md) is for agents that *use* go2lean to verify other code, not for work on go2lean itself.

# C149 selected formal claims

The proof library uses Lean 4.35.0-rc4 and the locked Mathlib revision
`1f414401f69059aa7eead47b53ee40bd38455eeb`. The configurations share one proof library.

Build the library with `lake build C149Proofs`. To compare the leading
prescribed-spectrum theorem, run `lake comparator --config comparator.json`.
The qubit, envelope, allocation with rounding, and Appendix D groups use
`comparator-qubit.json`, `comparator-envelope.json`, `comparator-allocation.json`,
and `comparator-appendix-d.json` respectively. Appendix D combines the
optimizer and nested dual with the algebraic graph and value results for
the same leading profile. Each Challenge imports Mathlib only and spells
out the relevant definitions.

The matched article and printed locators are recorded in [SCOPE.md](SCOPE.md).

The companion is the [v0.6 article](paper/c149_manuscript_v0_6_finaldraft.pdf).
The root metadata describes the prescribed-spectrum configuration. Each other
configuration has its own metadata file under `metadata/`.

| Comparator configuration | Metadata |
| --- | --- |
| `comparator.json` | [Prescribed-spectrum](formalization.yaml) |
| `comparator-qubit.json` | [Qubit](metadata/qubit/formalization.yaml) |
| `comparator-envelope.json` | [Envelope](metadata/envelope/formalization.yaml) |
| `comparator-allocation.json` | [Allocation and rounding](metadata/allocation/formalization.yaml) |
| `comparator-appendix-d.json` | [Appendix D optimizer and algebraic profile](metadata/appendix-d/formalization.yaml) |

## License and maintainer

The [Apache-2.0 license](LICENSE) covers both the Lean code and the included
C149 v0.6 manuscript PDF. Mark Gladden is the responsible maintainer.

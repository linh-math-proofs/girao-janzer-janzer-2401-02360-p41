# Review guide: Ordered Ramsey numbers of powers of paths are nearly quadratic

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Source problem:** [arXiv:2401.02360](https://arxiv.org/abs/2401.02360)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 124 | `d443a74f5be1f8a38e6d675801ff727063ca0830d57e0fddb6dd234128f62a25` |
| [`Defs.lean`](Defs.lean) | 51 | `b6b43dd66be5b08bfead634047d20cfa608c7e51bb8b742505ff2ba754b182a6` |
| [`comparator.json`](comparator.json) | 15 | `ff4f49f98e998b7b8b31fad0626b8ff03536b11d1560b30c792b368c61626696` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `GJJ2401.main_target`
- **Exported answer/definition(s):** `GJJ2401.answer`
- **Permitted axioms:** `propext, Classical.choice, Quot.sound`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace GJJ2401

/-- The `t`-th power `P_n^t` of a monotonically ordered path on `n` vertices (`arXiv:2401.02360v2`,
Section 1, PDF p. 2): on `Fin n` with the standard linear order, `i` and `j` are adjacent iff
`0 < |i - j| ≤ t`, equivalently `i ≠ j ∧ i.val ≤ j.val + t ∧ j.val ≤ i.val + t`. -/
def pathPower (n t : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ i.val ≤ j.val + t ∧ j.val ≤ i.val + t
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ ↦ hne rfl⟩

/-- Given vertex-ordered simple graphs `H` on `Fin m` and `G` on `Fin N`, `G` contains an ordered
copy of `H` (`arXiv:2401.02360v2`, Section 1, PDF p. 1) if there exists a strictly order-preserving
map `f : Fin m → Fin N` (`u < v → f u < f v`) carrying edges of `H` to edges of `G`. -/
def ContainsOrderedCopy {m N : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin m → Fin N, StrictMono f ∧ ∀ ⦃u v : Fin m⦄, H.Adj u v → G.Adj (f u) (f v)

/-- `OrderedRamseyProp G H N` holds (`arXiv:2401.02360v2`, Section 1, PDF p. 1) when `N` is a
positive integer (`1 ≤ N`) such that every red/blue edge-colouring of the ordered complete graph on
`Fin N` (represented by its red graph `R : SimpleGraph (Fin N)` and complementary blue graph `Rᶜ`)
contains a red ordered copy of `G` or a blue ordered copy of `H`. -/
def OrderedRamseyProp {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) (N : ℕ) : Prop :=
  1 ≤ N ∧ ∀ R : SimpleGraph (Fin N), ContainsOrderedCopy G R ∨ ContainsOrderedCopy H Rᶜ

/-- The ordered Ramsey number `R_<(G, H)` (`arXiv:2401.02360v2`, Section 1, PDF p. 1): the smallest
positive integer `N` satisfying `OrderedRamseyProp G H N`. Since `{N | OrderedRamseyProp G H N}`
always contains `(m + n).choose m ≥ 1`, `sInf` is taken over a nonempty set for all `G` and `H`. -/
noncomputable def orderedRamseyNumber {m n : ℕ}
    (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)) : ℕ :=
  sInf {N : ℕ | OrderedRamseyProp G H N}

/-- Problem 4.1 of Girão, Janzer, and Janzer (*Combinatorica* 46(4):27, 2026; `arXiv:2401.02360v2`,
Section 4, PDF p. 11; restated as Problem 5 in M. Balko, *A Survey on Ordered Ramsey Numbers*,
2026, Section 2.2): is `R_<(P_n^t, P_n^t) = n^{2+o(1)}` as `n → ∞` for every fixed `t ≥ 1`?
Stated in exact correspondence with Theorem 1.1 (`R_<(P_n^t, P_n^t) ≤ C n^{4+ε}`): for every
positive integer `t ≥ 1` and real `ε > 0`, there exists `C > 0` such that for all positive integers
`n ≥ 1`, `R_<(P_n^t, P_n^t) ≤ C * n ^ (2 + ε)`. -/
def PathPowerQuadraticProblem : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (orderedRamseyNumber (pathPower n t) (pathPower n t) : ℝ) ≤ C * (n : ℝ) ^ (2 + ε)

/-- Anchor 1 (`arXiv:2401.02360v2`, Section 1, PDF pp. 1–2): verifies that `pathPower n t` matches
`0 < |i - j| ≤ t`, `OrderedRamseyProp` matches explicit `Sym2 (Fin N) → Bool` red/blue colourings,
and `orderedRamseyNumber G H` is well-defined (`≥ 1`), satisfies `OrderedRamseyProp G H N ↔
orderedRamseyNumber G H ≤ N`, and obeys `R_<(G, H) ≤ R_<(K_m, K_n)`. -/
theorem sanity_defs_and_ramsey_universal :
    (∀ (n t : ℕ) (i j : Fin n),
      (pathPower n t).Adj i j ↔
        (0 : ℤ) < |(i.val : ℤ) - (j.val : ℤ)| ∧ |(i.val : ℤ) - (j.val : ℤ)| ≤ (t : ℤ)) ∧
    (∀ {m n N : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      OrderedRamseyProp G H N ↔
        1 ≤ N ∧ ∀ c : Sym2 (Fin N) → Bool,
          (∃ f : Fin m → Fin N, StrictMono f ∧ ∀ ⦃u v : Fin m⦄, G.Adj u v → c s(f u, f v) = true) ∨
          (∃ g : Fin n → Fin N, StrictMono g ∧
            ∀ ⦃u v : Fin n⦄, H.Adj u v → c s(g u, g v) = false)) ∧
    (∀ {m n : ℕ} (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      1 ≤ orderedRamseyNumber G H ∧
      OrderedRamseyProp G H (orderedRamseyNumber G H) ∧
      (∀ N : ℕ, OrderedRamseyProp G H N ↔ orderedRamseyNumber G H ≤ N) ∧
      orderedRamseyNumber G H ≤
        orderedRamseyNumber (⊤ : SimpleGraph (Fin m)) (⊤ : SimpleGraph (Fin n))) := by
  sorry

/-- Anchor 2 (`arXiv:2401.02360v2`, Section 1, PDF p. 1 & Section 4, PDF p. 11): proves the exact
Erdős–Szekeres theorem `R_<(P_s^1, P_n^1) = R_<(K_s, P_n^1) = (s - 1)(n - 1) + 1` for all `s, n ≥ 1`
and the paper's quadratic lower bound `(n - 1)^2 + 1 ≤ R_<(P_n^t, P_n^t)` for all `t, n ≥ 1`. -/
theorem sanity_erdos_szekeres_and_lower_bound :
    (∀ s n : ℕ, 1 ≤ s → 1 ≤ n →
      orderedRamseyNumber (pathPower s 1) (pathPower n 1) = (s - 1) * (n - 1) + 1 ∧
      orderedRamseyNumber (⊤ : SimpleGraph (Fin s)) (pathPower n 1) = (s - 1) * (n - 1) + 1) ∧
    (∀ t n : ℕ, 1 ≤ t → 1 ≤ n →
      (n - 1) ^ 2 + 1 ≤ orderedRamseyNumber (pathPower n t) (pathPower n t)) := by
  sorry

/-- Anchor 3 (`arXiv:2401.02360v2`, Theorem 1.1 & Problem 4.1, PDF pp. 2, 11): `PathPowerQuadraticProblem`
is equivalent to the two-sided asymptotic identity `n^{2 - ε} ≤ R_<(P_n^t, P_n^t) ≤ n^{2 + ε}` for
all `n ≥ N₀(ε, t)` (`R_<(P_n^t, P_n^t) = n^{2 + o(1)}` as `n → ∞` for every fixed `t ≥ 1`). -/
theorem sanity_asymptotic_two_sided_equiv :
    PathPowerQuadraticProblem ↔
      ∀ t : ℕ, 1 ≤ t → ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
          (n : ℝ) ^ (2 - ε) ≤
            (orderedRamseyNumber (pathPower n t) (pathPower n t) : ℝ) ∧
          (orderedRamseyNumber (pathPower n t) (pathPower n t) : ℝ) ≤
            (n : ℝ) ^ (2 + ε) := by
  sorry

/-- Anchor 4 (`arXiv:2401.02360v2`, Section 1, PDF p. 2): proves the universal bounded-bandwidth
reduction (`R_<(G, G) ≤ R_<(P_n^t, P_n^t)` whenever `G` has bandwidth `≤ t`), monotonicity in `n`
and `t`, and exact values `R_<(P_1^t, P_1^t) = 1`, `R_<(P_2^2, P_2^2) = 2`, and
`R_<(P_3^2, P_3^2) = 6 > 5 = R_<(P_3^1, P_3^1)`. -/
theorem sanity_bandwidth_and_path_square :
    (∀ (n t : ℕ) (G : SimpleGraph (Fin n)),
      (∀ i j : Fin n, G.Adj i j → i.val ≤ j.val + t ∧ j.val ≤ i.val + t) →
      orderedRamseyNumber G G ≤ orderedRamseyNumber (pathPower n t) (pathPower n t)) ∧
    (∀ {n₁ n₂ t₁ t₂ : ℕ}, n₁ ≤ n₂ → t₁ ≤ t₂ →
      orderedRamseyNumber (pathPower n₁ t₁) (pathPower n₁ t₁) ≤
        orderedRamseyNumber (pathPower n₂ t₂) (pathPower n₂ t₂)) ∧
    (∀ t : ℕ, orderedRamseyNumber (pathPower 1 t) (pathPower 1 t) = 1) ∧
    orderedRamseyNumber (pathPower 2 2) (pathPower 2 2) = 2 ∧
    orderedRamseyNumber (pathPower 3 2) (pathPower 3 2) = 6 := by
  sorry

/-- Open truth value of `PathPowerQuadraticProblem` (`arXiv:2401.02360v2`, Section 4, Problem 4.1,
PDF p. 11; *Combinatorica* 46(4):27, 2026): `true` if `R_<(P_n^t, P_n^t) = n^{2+o(1)}` holds for
every fixed `t ≥ 1`; `false` if some fixed `t ≥ 1` violates `O_t(n^{2+ε})` for some `ε > 0`. -/
def answer : Bool := sorry

/-- Main target: settle Problem 4.1 of Girão, Janzer, and Janzer (*Combinatorica* 2026;
`arXiv:2401.02360v2`, Section 4, PDF p. 11) according to `answer`. -/
theorem main_target :
    if answer then PathPowerQuadraticProblem else ¬ PathPowerQuadraticProblem := by
  sorry

end GJJ2401
```

## 2. Dictionary to the paper and mechanization boundary

- **Formalized scope:** Complete, sorry-free Lean 4 formalization verified with Comparator using standard axioms (propext, Classical.choice, Quot.sound).
- **Statement divergences from source paper:** None.

## 3. Proof architecture and module map

Total Lean source: **8 modules** (**1,983 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Arith.lean`](Arith.lean) | 102 | Real-exponent arithmetic used by the two inductions — `rpow_le_lin` (L13), `exists_nat_rpow` (L29), `small_part` (L52), `large_part` (L70), `fin_arith` (L81) |
| [`Assemble.lean`](Assemble.lean) | 551 | The two inductions (Appendix A / Proposition E′, and Proposition 3) and the final bound — `HasQ.mono_s` (L19), `hasQ_of_clique` (L24), `offdiag` (L31), `hb_small` (L154), `hb_cap` (L190), `main_hb` (L201), +4 more |
| [`Chain.lean`](Chain.lean) | 364 | `Tail G t X A m S`: there are sets `A = X_1 < X_2 < ... < X_{m-1} < S` inside `X`, all `G`-cliques, — `Below` (L26), `Cpl` (L29), `Clq` (L32), `Clq.mono` (L34), `Tail` (L38), `two_le` (L48), +21 more |
| [`Challenge.lean`](Challenge.lean) | 124 | `pathPower` (L14), `ContainsOrderedCopy` (L22), `OrderedRamseyProp` (L29), `orderedRamseyNumber` (L36), `PathPowerQuadraticProblem` (L46), `sanity_defs_and_ramsey_universal` (L55), +5 more |
| [`Chunks.lean`](Chunks.lean) | 467 | `sparse` (L20), `sparse_P` (L23), `card_le_dense_sparse` (L31), `exists_max_Q` (L50), `sparse_chain` (L66), `sparse_clique` (L206), +3 more |
| [`Defs.lean`](Defs.lean) | 51 | `pathPower` (L14), `ContainsOrderedCopy` (L22), `OrderedRamseyProp` (L29), `orderedRamseyNumber` (L36), `PathPowerQuadraticProblem` (L46) |
| [`Solution.lean`](Solution.lean) | 21 | `answer` (L13), `main_target` (L16) |
| [`Split.lean`](Split.lean) | 303 | `cone` (L19), `Wit` (L24), `level_split` (L28), `rk` (L131), `rk_lt_rk` (L133), `rk_lt_card` (L141), +8 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=8 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (Python 3 standard library only) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms GJJ2401.main_target'
```

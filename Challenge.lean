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

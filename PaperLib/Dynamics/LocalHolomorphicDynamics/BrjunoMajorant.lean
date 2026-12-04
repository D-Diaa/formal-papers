module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Combinatorial Schröder–Catalan and Brjuno Tree Majorants

This module develops the combinatorial and small-divisor majorant machinery underlying the
Siegel–Brjuno analytic linearization theorem:

1. **Numerical Schröder majorant (`Dynamics.schroederMajorant`)**: `σ_0 = 0`, `σ_1 = 1`, and
   `σ_n = ∑_{k=2}^n [X^n] (∑_{m=1}^{n-1} σ_m X^m)^k` for `n ≥ 2`, satisfying the binary
   convolution bound `σ_n ≤ 2 ∑_{j=1}^{n-1} σ_j σ_{n-j}`, Catalan comparison
   `σ_n ≤ 2^{n-1} C_{n-1}`, and exponential bound `σ_n ≤ 8^{n-1}`.
2. **Rooted multi-way Brjuno trees (`Dynamics.BrjunoTree`) and bad-scale counting**: ordered trees
   whose internal nodes have at least `2` children, equipped with `leafWeight`, `internalNodeCount`,
   `badCount`, and `invDivisorProd`. Under absence of bad weights in `[2, L + 1]` and resonance
   separation at scale `L`, every valid tree of leaf-weight `n` satisfies `badCount = 0` for
   `n ≤ L + 1` and `badCount + 1 ≤ 2 n / (L + 1)` for `n ≥ L + 2`.
3. **Subadditive small-divisor sequences (`Dynamics.IsSubadditiveDivisorSeq`) and exponential
   recurrence majorant**: when `∑_j 2^{-j} log(2 / seqMinScale d (2^{j+1}))` converges, every valid
   tree satisfies `invDivisorProd d ≤ exp(B * leafWeight)` uniformly, and every nonnegative
   sequence obeying the nonlinear Schröder recurrence satisfies `c n ≤ M ^ n` for some `M ≥ 1`.

## Main declarations

- `Dynamics.schroederMajorant`, `Dynamics.coeff_mk_schroederMajorant_of_two_le`,
  `Dynamics.schroederMajorant_pos`, `Dynamics.schroederMajorant_le_two_mul_sum`,
  `Dynamics.schroederMajorant_le_two_pow_mul_catalan`, `Dynamics.schroederMajorant_le_eight_pow`.
- `Dynamics.BrjunoTree`, `Dynamics.BrjunoTree.IsValid`, `Dynamics.BrjunoTree.leafWeight`,
  `Dynamics.BrjunoTree.internalNodeCount`, `Dynamics.BrjunoTree.badCount`,
  `Dynamics.BrjunoTree.invDivisorProd`, `Dynamics.BrjunoTree.IsValid.badCount_eq_zero_of_le`,
  `Dynamics.BrjunoTree.IsValid.badCount_add_one_le`, `Dynamics.BrjunoTree.IsValid.badCount_le`.
- `Dynamics.IsSubadditiveDivisorSeq`, `Dynamics.isSubadditiveDivisorSeq_norm_pow_sub_one`,
  `Dynamics.seqMinScale`, `Dynamics.exists_exp_bound_invDivisorProd_of_summable`,
  `Dynamics.exists_brjunoTree_bound_of_recurrence`,
  `Dynamics.exists_pow_bound_of_brjuno_recurrence`.
- `Dynamics.isSubadditiveDivisorSeq_const_one`,
  `Dynamics.not_isSubadditiveDivisorSeq_const_three`,
  `Dynamics.not_isSubadditiveDivisorSeq_const_zero`,
  `Dynamics.exists_and_exists_not_isSubadditiveDivisorSeq`,
  `Dynamics.exists_and_exists_not_brjunoTree_isValid`.
-/

@[expose] public section

namespace Dynamics

/-! ### Numerical Schröder majorant and Catalan comparison -/

/-- The numerical Schröder majorant sequence `σ_n`, defined by `σ_0 = 0`, `σ_1 = 1`, and
`σ_n = ∑_{k=2}^n [X^n] (∑_{m=1}^{n-1} σ_m X^m)^k` for `n ≥ 2`. -/
noncomputable def schroederMajorant : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    ∑ k ∈ Finset.Icc 2 (n + 2),
      PowerSeries.coeff (n + 2)
        ((PowerSeries.mk fun m ↦ if m < n + 2 then schroederMajorant m else 0) ^ k)

/-- Definitional equation unfolding `Dynamics.schroederMajorant n`. -/
theorem schroederMajorant_def (n : ℕ) :
    schroederMajorant n = match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
        ∑ k ∈ Finset.Icc 2 (m + 2),
          PowerSeries.coeff (m + 2)
            ((PowerSeries.mk fun j ↦ if j < m + 2 then schroederMajorant j else 0) ^ k) := by
  rcases n with _ | _ | m <;> rw [schroederMajorant]

/-- Base value `schroederMajorant 0 = 0`. -/
@[simp, grind =]
theorem schroederMajorant_zero : schroederMajorant 0 = 0 := by rw [schroederMajorant]

/-- Base value `schroederMajorant 1 = 1`. -/
@[simp, grind =]
theorem schroederMajorant_one : schroederMajorant 1 = 1 := by rw [schroederMajorant]

/-- Recursive step formula for `Dynamics.schroederMajorant (n + 2)`. -/
theorem schroederMajorant_add_two (n : ℕ) :
    schroederMajorant (n + 2) =
      ∑ k ∈ Finset.Icc 2 (n + 2),
        PowerSeries.coeff (n + 2)
          ((PowerSeries.mk fun m ↦ if m < n + 2 then schroederMajorant m else 0) ^ k) := by
  rw [schroederMajorant]

private lemma pos_comp_coord_lt {n k : ℕ} {l : ℕ →₀ ℕ} (hk : 2 ≤ k)
    (hl : l ∈ Finset.finsuppAntidiag (Finset.range k) n)
    (hpos : ∀ i ∈ Finset.range k, 1 ≤ l i) {i : ℕ} (hi : i ∈ Finset.range k) :
    l i < n := by
  have hsum : ∑ j ∈ Finset.range k, l j = n := (Finset.mem_finsuppAntidiag.mp hl).1
  have hmem0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hmem1 : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  by_cases hi0 : i = 0
  · subst hi0
    have hle : l 0 + l 1 ≤ ∑ j ∈ Finset.range k, l j := by
      simpa using Finset.add_le_sum (fun j _ ↦ Nat.zero_le (l j)) hmem0 hmem1 (by decide)
    have h1 := hpos 1 hmem1; omega
  · have hle : l i + l 0 ≤ ∑ j ∈ Finset.range k, l j := by
      simpa using Finset.add_le_sum (fun j _ ↦ Nat.zero_le (l j)) hi hmem0 hi0
    have h0 := hpos 0 hmem0; omega

private lemma coeff_pow_congr_lt {R : Type*} [CommSemiring R] {φ ψ : PowerSeries R}
    (h0φ : PowerSeries.coeff 0 φ = 0) (h0ψ : PowerSeries.coeff 0 ψ = 0)
    {n k : ℕ} (hk : 2 ≤ k) (h_lt : ∀ m < n, PowerSeries.coeff m φ = PowerSeries.coeff m ψ) :
    PowerSeries.coeff n (φ ^ k) = PowerSeries.coeff n (ψ ^ k) := by
  rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  by_cases hpos : ∀ i ∈ Finset.range k, 1 ≤ l i
  · exact Finset.prod_congr rfl fun i hi ↦ h_lt (l i) (pos_comp_coord_lt hk hl hpos hi)
  · push Not at hpos
    obtain ⟨i, hi, hli⟩ := hpos
    have hli0 : l i = 0 := by omega
    rw [Finset.prod_eq_zero hi (by simp [hli0, h0φ]), Finset.prod_eq_zero hi (by simp [hli0, h0ψ])]

private lemma coeff_pow_eq_zero_of_lt {φ : PowerSeries ℕ}
    (h0φ : PowerSeries.coeff 0 φ = 0) {n k : ℕ} (hnk : n < k) :
    PowerSeries.coeff n (φ ^ k) = 0 := by
  rw [PowerSeries.coeff_pow]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  by_cases hpos : ∀ i ∈ Finset.range k, 1 ≤ l i
  · have hsum : ∑ j ∈ Finset.range k, l j = n := (Finset.mem_finsuppAntidiag.mp hl).1
    have hge : k ≤ ∑ j ∈ Finset.range k, l j := by simpa using Finset.sum_le_sum hpos
    omega
  · push Not at hpos
    obtain ⟨i, hi, hli⟩ := hpos
    exact Finset.prod_eq_zero hi (by simp [show l i = 0 by omega, h0φ])

/-- For `n ≥ 2`, `schroederMajorant n` equals
`∑_{k=2}^n [X^n] ((PowerSeries.mk schroederMajorant) ^ k)`. -/
theorem coeff_mk_schroederMajorant_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    schroederMajorant n =
      ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n ((PowerSeries.mk schroederMajorant) ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [schroederMajorant_add_two]
  exact Finset.sum_congr rfl fun k hk ↦
    coeff_pow_congr_lt (by simp) (by simp) (Finset.mem_Icc.mp hk).1 fun j hj ↦ by simp [hj]

private lemma coeff_sq_eq_sum_Icc {φ : PowerSeries ℕ} (h0 : PowerSeries.coeff 0 φ = 0)
    {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.coeff n (φ ^ 2) =
      ∑ j ∈ Finset.Icc 1 (n - 1), PowerSeries.coeff j φ * PowerSeries.coeff (n - j) φ := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i φ * PowerSeries.coeff j φ) n,
    Finset.sum_range_succ, Nat.sub_self, h0, mul_zero, add_zero,
    Finset.sum_range_eq_add_Ico _ (by omega), h0, zero_mul, zero_add]
  have hIco : Finset.Ico 1 n = Finset.Icc 1 (n - 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hIco]

/-- Every term `schroederMajorant n` for `n ≥ 1` is strictly positive. -/
theorem schroederMajorant_pos {n : ℕ} (hn : 1 ≤ n) : 0 < schroederMajorant n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · rw [coeff_mk_schroederMajorant_of_two_le hn2]
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩))
      rw [coeff_sq_eq_sum_Icc (by simp) hn2]
      refine lt_of_lt_of_le ?_
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
      simpa using ih (n - 1) (by omega) (by omega)

/-- Binary convolution upper bound `σ_n ≤ 2 ∑_{j=1}^{n-1} σ_j σ_{n-j}` for `n ≥ 2`. -/
theorem schroederMajorant_le_two_mul_sum {n : ℕ} (hn : 2 ≤ n) :
    schroederMajorant n ≤
      2 * ∑ j ∈ Finset.Icc 1 (n - 1), schroederMajorant j * schroederMajorant (n - j) := by
  let S : PowerSeries ℕ := PowerSeries.mk schroederMajorant
  have hS0 : PowerSeries.coeff 0 S = 0 := by simp [S]
  rw [coeff_mk_schroederMajorant_of_two_le hn]
  by_cases hn2 : n = 2
  · subst hn2
    simp only [Finset.Icc_self, Finset.sum_singleton]
    rw [coeff_sq_eq_sum_Icc hS0 (by decide)]; simp [S]
  · have hsplit : Finset.Icc 2 n = insert 2 (Finset.Icc 3 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h2 : PowerSeries.coeff n (S ^ 2) =
        ∑ j ∈ Finset.Icc 1 (n - 1), schroederMajorant j * schroederMajorant (n - j) := by
      simpa [S] using coeff_sq_eq_sum_Icc hS0 hn
    have htail_eq : ∑ k ∈ Finset.Icc 3 n, PowerSeries.coeff n (S ^ k) =
        ∑ j ∈ Finset.Icc 1 (n - 2), schroederMajorant j * schroederMajorant (n - j) := by
      calc
        ∑ k ∈ Finset.Icc 3 n, PowerSeries.coeff n (S ^ k)
          = ∑ m ∈ Finset.Icc 2 (n - 1), PowerSeries.coeff n (S * S ^ m) := by
              refine Finset.sum_bij (fun k _ ↦ k - 1)
                (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
                (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
                (fun m hm ↦ ⟨m + 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩)
                fun k hk ↦ ?_
              have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        _ = ∑ m ∈ Finset.Icc 2 (n - 1),
              ∑ j ∈ Finset.Icc 1 (n - 2),
                schroederMajorant j * PowerSeries.coeff (n - j) (S ^ m) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
              obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              rw [PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j ↦ PowerSeries.coeff i S * PowerSeries.coeff j (S ^ m)) (n' + 1),
                Finset.sum_range_succ, Nat.sub_self, coeff_pow_eq_zero_of_lt hS0 (by omega),
                mul_zero, add_zero, Finset.sum_range_succ, show n' + 1 - n' = 1 by omega,
                coeff_pow_eq_zero_of_lt hS0 (by omega), mul_zero, add_zero,
                Finset.sum_range_eq_add_Ico _ (by omega), hS0, zero_mul, zero_add]
              have hIco : Finset.Ico 1 n' = Finset.Icc 1 (n' + 1 - 2) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
              rw [hIco]; exact Finset.sum_congr rfl fun j _ ↦ by simp [S]
        _ = ∑ j ∈ Finset.Icc 1 (n - 2),
              schroederMajorant j *
                ∑ m ∈ Finset.Icc 2 (n - 1), PowerSeries.coeff (n - j) (S ^ m) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j ∈ Finset.Icc 1 (n - 2), schroederMajorant j * schroederMajorant (n - j) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_mem := Finset.mem_Icc.mp hj
              congr 1; rw [coeff_mk_schroederMajorant_of_two_le (by omega)]; symm
              refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot ↦ ?_
              simp only [Finset.mem_Icc, not_and_or, not_le] at hm hnot
              exact coeff_pow_eq_zero_of_lt hS0 (by omega)
    rw [h2, htail_eq, two_mul]
    exact Nat.add_le_add_left
      (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))) _

/-- Comparison of `schroederMajorant n` against `2 ^ (n - 1) * catalan (n - 1)` for `n ≥ 1`. -/
theorem schroederMajorant_le_two_pow_mul_catalan {n : ℕ} (hn : 1 ≤ n) :
    schroederMajorant n ≤ 2 ^ (n - 1) * catalan (n - 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      calc
        schroederMajorant (m + 2)
          ≤ 2 * ∑ j ∈ Finset.Icc 1 (m + 1),
              schroederMajorant j * schroederMajorant (m + 2 - j) :=
            schroederMajorant_le_two_mul_sum (by omega)
        _ ≤ 2 * ∑ j ∈ Finset.Icc 1 (m + 1),
              (2 ^ (j - 1) * catalan (j - 1)) * (2 ^ (m + 1 - j) * catalan (m + 1 - j)) := by
            refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun j hj ↦ ?_)
            have hj_mem := Finset.mem_Icc.mp hj
            refine Nat.mul_le_mul (ih j (by omega) hj_mem.1) ?_
            simpa [show m + 2 - j - 1 = m + 1 - j by omega] using
              ih (m + 2 - j) (by omega) (by omega)
        _ = 2 ^ (m + 1) * ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) := by
            have hsum_eq :
                ∑ j ∈ Finset.Icc 1 (m + 1),
                  (2 ^ (j - 1) * catalan (j - 1)) * (2 ^ (m + 1 - j) * catalan (m + 1 - j)) =
                ∑ i ∈ Finset.range (m + 1), 2 ^ m * (catalan i * catalan (m - i)) := by
              refine Finset.sum_bij (fun j _ ↦ j - 1)
                (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
                (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
                (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega,
                  by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
                fun j hj ↦ ?_
              have hj_mem := Finset.mem_Icc.mp hj
              rw [show m + 1 - j = m - (j - 1) by omega]
              calc
                (2 ^ (j - 1) * catalan (j - 1)) * (2 ^ (m - (j - 1)) * catalan (m - (j - 1)))
                  = (2 ^ (j - 1) * 2 ^ (m - (j - 1))) *
                      (catalan (j - 1) * catalan (m - (j - 1))) := by ring
                _ = 2 ^ m * (catalan (j - 1) * catalan (m - (j - 1))) := by
                      rw [← pow_add, show j - 1 + (m - (j - 1)) = m by omega]
            rw [hsum_eq, ← Finset.mul_sum, ← mul_assoc, ← pow_succ']
        _ = 2 ^ (m + 2 - 1) * catalan (m + 2 - 1) := by
            rw [show m + 2 - 1 = m + 1 by omega, catalan_succ, ← Fin.sum_univ_eq_sum_range]

/-- Exponential upper bound `schroederMajorant n ≤ 8 ^ (n - 1)` for all `n ≥ 1`. -/
theorem schroederMajorant_le_eight_pow {n : ℕ} (hn : 1 ≤ n) :
    schroederMajorant n ≤ 8 ^ (n - 1) := by
  have hcat : catalan (n - 1) ≤ 4 ^ (n - 1) := by
    rw [catalan_eq_centralBinom_div]
    exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow (n - 1))
  calc
    schroederMajorant n ≤ 2 ^ (n - 1) * catalan (n - 1) :=
      schroederMajorant_le_two_pow_mul_catalan hn
    _ ≤ 2 ^ (n - 1) * 4 ^ (n - 1) := Nat.mul_le_mul_left _ hcat
    _ = 8 ^ (n - 1) := by rw [← Nat.mul_pow]

/-! ### Rooted multi-way Brjuno trees and bad-scale counting -/

/-- Rooted ordered multi-way trees indexing nonlinear Schröder small-divisor products. -/
inductive BrjunoTree : Type
  | leaf : BrjunoTree
  | node : List BrjunoTree → BrjunoTree

/-- Structural validity of a `BrjunoTree`: every internal node has at least `2` children and all
children are valid. -/
inductive BrjunoTree.IsValid : BrjunoTree → Prop
  | leaf : BrjunoTree.IsValid .leaf
  | node {cs : List BrjunoTree} (hlen : 2 ≤ cs.length) (hcs : ∀ t ∈ cs, t.IsValid) :
      BrjunoTree.IsValid (.node cs)

/-- A single leaf is a structurally valid `BrjunoTree`. -/
@[simp]
theorem BrjunoTree.isValid_leaf : BrjunoTree.leaf.IsValid := .leaf

/-- An internal node `.node cs` is valid if and only if `cs` has at least `2` children and each
child is valid. -/
@[simp, grind =]
theorem BrjunoTree.isValid_node {cs : List BrjunoTree} :
    (BrjunoTree.node cs).IsValid ↔ 2 ≤ cs.length ∧ ∀ t ∈ cs, t.IsValid :=
  ⟨fun h ↦ by cases h with | node hlen hcs => exact ⟨hlen, hcs⟩, fun ⟨hlen, hcs⟩ ↦ .node hlen hcs⟩

/-- Number of leaves in a `BrjunoTree`. -/
def BrjunoTree.leafWeight : BrjunoTree → ℕ
  | .leaf => 1
  | .node cs => (cs.map leafWeight).sum

/-- Definitional equation unfolding `Dynamics.BrjunoTree.leafWeight t`. -/
theorem BrjunoTree.leafWeight_def (t : BrjunoTree) :
    t.leafWeight = match t with | .leaf => 1 | .node cs => (cs.map leafWeight).sum := by
  cases t <;> rw [leafWeight]

/-- A single leaf has leaf-weight `1`. -/
@[simp, grind =]
theorem BrjunoTree.leafWeight_leaf : BrjunoTree.leaf.leafWeight = 1 := by rw [leafWeight]

/-- The leaf-weight of an internal node is the sum of the leaf-weights of its children. -/
@[simp, grind =]
theorem BrjunoTree.leafWeight_node (cs : List BrjunoTree) :
    (BrjunoTree.node cs).leafWeight = (cs.map leafWeight).sum := by rw [leafWeight]

/-- Number of internal nodes in a `BrjunoTree`. -/
def BrjunoTree.internalNodeCount : BrjunoTree → ℕ
  | .leaf => 0
  | .node cs => 1 + (cs.map internalNodeCount).sum

/-- Definitional equation unfolding `Dynamics.BrjunoTree.internalNodeCount t`. -/
theorem BrjunoTree.internalNodeCount_def (t : BrjunoTree) :
    t.internalNodeCount =
      match t with | .leaf => 0 | .node cs => 1 + (cs.map internalNodeCount).sum := by
  cases t <;> rw [internalNodeCount]

/-- A single leaf has `0` internal nodes. -/
@[simp, grind =]
theorem BrjunoTree.internalNodeCount_leaf : BrjunoTree.leaf.internalNodeCount = 0 := by
  rw [internalNodeCount]

/-- The internal-node count of `.node cs` is `1` plus the sum over its children. -/
@[simp, grind =]
theorem BrjunoTree.internalNodeCount_node (cs : List BrjunoTree) :
    (BrjunoTree.node cs).internalNodeCount = 1 + (cs.map internalNodeCount).sum := by
  rw [internalNodeCount]

/-- Count of internal nodes `v` of `t` whose leaf-weight satisfies `bad v.leafWeight`. -/
noncomputable def BrjunoTree.badCount (bad : ℕ → Prop) : BrjunoTree → ℕ
  | .leaf => 0
  | .node cs => by
      classical
      exact (if bad (BrjunoTree.node cs).leafWeight then 1 else 0) + (cs.map (badCount bad)).sum

/-- Definitional equation unfolding `Dynamics.BrjunoTree.badCount bad t`. -/
theorem BrjunoTree.badCount_def (bad : ℕ → Prop) [DecidablePred bad] (t : BrjunoTree) :
    t.badCount bad = match t with
      | .leaf => 0
      | .node cs =>
          (if bad (BrjunoTree.node cs).leafWeight then 1 else 0) + (cs.map (badCount bad)).sum := by
  cases t with
  | leaf => rw [badCount]
  | node cs =>
    rw [badCount]; congr 1
    by_cases h : bad (BrjunoTree.node cs).leafWeight
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]

/-- A single leaf has `badCount` equal to `0`. -/
@[simp, grind =]
theorem BrjunoTree.badCount_leaf (bad : ℕ → Prop) : BrjunoTree.leaf.badCount bad = 0 := by
  rw [badCount]

/-- Evaluation formula for `Dynamics.BrjunoTree.badCount` on an internal node `.node cs`. -/
@[simp, grind =]
theorem BrjunoTree.badCount_node (bad : ℕ → Prop) [DecidablePred bad] (cs : List BrjunoTree) :
    (BrjunoTree.node cs).badCount bad =
      (if bad (BrjunoTree.node cs).leafWeight then 1 else 0) + (cs.map (badCount bad)).sum :=
  badCount_def bad (.node cs)

/-- Product over all internal nodes `v` of `t` of `(d (v.leafWeight - 1))⁻¹`. -/
noncomputable def BrjunoTree.invDivisorProd (d : ℕ → ℝ) : BrjunoTree → ℝ
  | .leaf => 1
  | .node cs => (d ((BrjunoTree.node cs).leafWeight - 1))⁻¹ * (cs.map (invDivisorProd d)).prod

/-- Definitional equation unfolding `Dynamics.BrjunoTree.invDivisorProd d t`. -/
theorem BrjunoTree.invDivisorProd_def (d : ℕ → ℝ) (t : BrjunoTree) :
    t.invDivisorProd d = match t with
      | .leaf => 1
      | .node cs =>
          (d ((BrjunoTree.node cs).leafWeight - 1))⁻¹ * (cs.map (invDivisorProd d)).prod := by
  cases t <;> rw [invDivisorProd]

/-- The inverse-divisor product of a single leaf is `1`. -/
@[simp, grind =]
theorem BrjunoTree.invDivisorProd_leaf (d : ℕ → ℝ) : BrjunoTree.leaf.invDivisorProd d = 1 := by
  rw [invDivisorProd]

/-- Recursive product formula for `Dynamics.BrjunoTree.invDivisorProd` on an internal node. -/
@[simp, grind =]
theorem BrjunoTree.invDivisorProd_node (d : ℕ → ℝ) (cs : List BrjunoTree) :
    (BrjunoTree.node cs).invDivisorProd d =
      (d ((BrjunoTree.node cs).leafWeight - 1))⁻¹ * (cs.map (invDivisorProd d)).prod := by
  rw [invDivisorProd]

private lemma list_length_le_sum_map_of_one_le {α : Type*} {f : α → ℕ} {l : List α}
    (h : ∀ x ∈ l, 1 ≤ f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := h a List.mem_cons_self
    have htl := ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    omega

/-- Every valid `BrjunoTree` has leaf-weight at least `1`. -/
theorem BrjunoTree.IsValid.one_le_leafWeight {t : BrjunoTree} (ht : t.IsValid) :
    1 ≤ t.leafWeight := by
  induction ht with
  | leaf => simp
  | @node cs hlen _ ih =>
    rw [leafWeight_node]
    exact (by omega : 1 ≤ cs.length).trans (list_length_le_sum_map_of_one_le ih)

/-- Every valid internal `BrjunoTree.node cs` has leaf-weight at least `2`. -/
theorem BrjunoTree.IsValid.two_le_leafWeight_node {cs : List BrjunoTree}
    (ht : (BrjunoTree.node cs).IsValid) : 2 ≤ (BrjunoTree.node cs).leafWeight := by
  obtain ⟨hlen, hcs⟩ := isValid_node.mp ht
  rw [leafWeight_node]
  exact hlen.trans (list_length_le_sum_map_of_one_le fun t hmem ↦ (hcs t hmem).one_le_leafWeight)

private lemma list_sum_add_length_le {α : Type*} {f g : α → ℕ} {l : List α}
    (hle : ∀ x ∈ l, f x + 1 ≤ g x) : (l.map f).sum + l.length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := hle a List.mem_cons_self
    have htl := ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx)
    omega

/-- A valid `BrjunoTree` of leaf-weight `n` has at most `n - 1` internal nodes. -/
theorem BrjunoTree.IsValid.internalNodeCount_le_leafWeight_sub_one {t : BrjunoTree}
    (ht : t.IsValid) : t.internalNodeCount ≤ t.leafWeight - 1 := by
  suffices h : t.internalNodeCount + 1 ≤ t.leafWeight by omega
  induction ht with
  | leaf => simp
  | @node cs hlen _ ih =>
    rw [internalNodeCount_node, leafWeight_node]; have := list_sum_add_length_le ih; omega

private lemma list_sum_map_eq_zero {α : Type*} {f : α → ℕ} {l : List α}
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, zero_add]
    exact ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)

private lemma mem_leafWeight_lt_node {cs : List BrjunoTree} (hlen : 2 ≤ cs.length)
    (hcs : ∀ t ∈ cs, t.IsValid) {u : BrjunoTree} (hu : u ∈ cs) :
    u.leafWeight < (BrjunoTree.node cs).leafWeight := by
  rw [BrjunoTree.leafWeight_node]
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  simp only [List.length_append, List.length_cons] at hlen
  have h1 := list_length_le_sum_map_of_one_le (l := l₁)
    fun x hx ↦ (hcs x (by simp [hx])).one_le_leafWeight
  have h2 := list_length_le_sum_map_of_one_le (l := l₂)
    fun x hx ↦ (hcs x (by simp [hx])).one_le_leafWeight
  omega

/-- Every internal node in a valid `BrjunoTree` `t` has leaf-weight at most `t.leafWeight`, so if
no weight in `[2, L + 1]` is `bad` and `t.leafWeight ≤ L + 1`, then `t.badCount bad = 0`. -/
theorem BrjunoTree.IsValid.badCount_eq_zero_of_le {t : BrjunoTree} (ht : t.IsValid)
    {L : ℕ} {bad : ℕ → Prop} (hsmall : ∀ m : ℕ, 2 ≤ m → m ≤ L + 1 → ¬ bad m)
    (hle : t.leafWeight ≤ L + 1) : t.badCount bad = 0 := by
  classical
  induction ht with
  | leaf => simp
  | @node cs hlen hcs ih =>
    have hnot := hsmall _ (BrjunoTree.IsValid.two_le_leafWeight_node (.node hlen hcs)) hle
    rw [BrjunoTree.badCount_node, ite_eq_right hnot, zero_add]
    refine list_sum_map_eq_zero fun u hu ↦ ih u hu ?_
    exact (mem_leafWeight_lt_node hlen hcs hu).le.trans hle

private lemma list_sum_nat_le_mul_sum {α : Type*} {f g : α → ℕ} {a b : ℕ}
    {l : List α} (hle : ∀ x ∈ l, a * f x ≤ b * g x) : a * (l.map f).sum ≤ b * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (hle x List.mem_cons_self)
      (ih fun y hy ↦ hle y (List.mem_cons_of_mem x hy))

private lemma list_sum_nat_add_offset_le_of_mem {α : Type*} {f g : α → ℕ} {a b δ : ℕ}
    {l : List α} {u₀ : α} (hu₀ : u₀ ∈ l)
    (hle : ∀ x ∈ l, a * f x ≤ b * g x) (hstrict : a * f u₀ + δ ≤ b * g u₀) :
    a * (l.map f).sum + δ ≤ b * (l.map g).sum := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu₀
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, Nat.mul_add]
  have h1 := list_sum_nat_le_mul_sum (l := l₁) fun x hx ↦ hle x (by simp [hx])
  have h2 := list_sum_nat_le_mul_sum (l := l₂) fun x hx ↦ hle x (by simp [hx])
  omega

private lemma bad_root_descent {L M : ℕ} {bad : ℕ → Prop} (hML : L + 2 ≤ M)
    (hsmall : ∀ m : ℕ, 2 ≤ m → m ≤ L + 1 → ¬ bad m)
    (hnotop : ∀ m : ℕ, 2 ≤ m → M ≤ m + L → m < M → ¬ bad m)
    (hbig : ∀ v : BrjunoTree, v.IsValid → v.leafWeight < M → L + 2 ≤ v.leafWeight →
      (v.badCount bad + 1) * (L + 1) ≤ 2 * v.leafWeight) :
    ∀ S : ℕ, ∀ (cs rest : List BrjunoTree),
      2 ≤ cs.length → (∀ t ∈ cs, t.IsValid) → (∀ t ∈ rest, t.IsValid) →
      (cs.map BrjunoTree.leafWeight).sum = S →
      S + (rest.map BrjunoTree.leafWeight).sum = M → M ≤ S + L →
      ((cs.map (BrjunoTree.badCount bad)).sum +
        (rest.map (BrjunoTree.badCount bad)).sum + 2) * (L + 1) ≤ 2 * M := by
  classical
  have hzero_rest : ∀ rs : List BrjunoTree, (∀ t ∈ rs, t.IsValid) →
      (rs.map BrjunoTree.leafWeight).sum ≤ L → (rs.map (BrjunoTree.badCount bad)).sum = 0 := by
    intro rs hrs hsum_le
    refine list_sum_map_eq_zero fun w hw ↦ (hrs w hw).badCount_eq_zero_of_le hsmall ?_
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hw
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum_le; omega
  have hweak : ∀ w : BrjunoTree, w.IsValid → w.leafWeight < M →
      (L + 1) * w.badCount bad ≤ 2 * w.leafWeight := fun w hw hwM ↦ by
    by_cases hwL : w.leafWeight ≤ L + 1
    · rw [hw.badCount_eq_zero_of_le hsmall hwL, mul_zero]; exact Nat.zero_le _
    · have hstep := hbig w hw hwM (by omega); nlinarith
  intro S
  induction S using Nat.strong_induction_on with
  | ind S ih =>
    intro cs rest hlen hcs hrest hS hM hMS
    subst hS; set S := (cs.map BrjunoTree.leafWeight).sum
    have hrest_zero := hzero_rest rest hrest (by omega)
    by_cases hex : ∃ v ∈ cs, M ≤ v.leafWeight + L
    · obtain ⟨v, hv, hv_ge⟩ := hex
      have hv_lt_S : v.leafWeight < S := by
        simpa [S, BrjunoTree.leafWeight_node] using mem_leafWeight_lt_node hlen hcs hv
      obtain ⟨l₁, l₂, hcs_eq⟩ := List.append_of_mem hv
      cases hv_valid : hcs v hv with
      | leaf => simp only [BrjunoTree.leafWeight_leaf] at hv_ge; omega
      | @node vcs hv_len hv_cs =>
        have hnot_v := hnotop _ (BrjunoTree.IsValid.two_le_leafWeight_node (.node hv_len hv_cs))
          hv_ge (by omega)
        have hv_bad : (BrjunoTree.node vcs).badCount bad =
            (vcs.map (BrjunoTree.badCount bad)).sum := by
          rw [BrjunoTree.badCount_node, ite_eq_right hnot_v, zero_add]
        have hrest_new : ∀ t ∈ (l₁ ++ l₂) ++ rest, t.IsValid := fun t ht ↦ by
          rcases List.mem_append.mp ht with ht | ht
          · exact hcs t (by rw [hcs_eq]; simp at ht ⊢; tauto)
          · exact hrest t ht
        have hS_split : S = (BrjunoTree.node vcs).leafWeight +
            ((l₁ ++ l₂).map BrjunoTree.leafWeight).sum := by
          change (cs.map BrjunoTree.leafWeight).sum = _
          rw [hcs_eq]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          omega
        have hM_new : (BrjunoTree.node vcs).leafWeight +
            (((l₁ ++ l₂) ++ rest).map BrjunoTree.leafWeight).sum = M := by
          simp only [List.map_append, List.sum_append] at hS_split ⊢; omega
        have hih := ih (BrjunoTree.node vcs).leafWeight hv_lt_S vcs ((l₁ ++ l₂) ++ rest)
          hv_len hv_cs hrest_new (BrjunoTree.leafWeight_node vcs).symm hM_new hv_ge
        have hb_eq : (cs.map (BrjunoTree.badCount bad)).sum +
            (rest.map (BrjunoTree.badCount bad)).sum =
            (vcs.map (BrjunoTree.badCount bad)).sum +
              (((l₁ ++ l₂) ++ rest).map (BrjunoTree.badCount bad)).sum := by
          rw [hcs_eq]
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hv_bad]
          omega
        rwa [hb_eq]
    · push Not at hex; rw [hrest_zero, add_zero]
      by_cases hbig_child : ∃ v ∈ cs, L + 2 ≤ v.leafWeight
      · obtain ⟨v, hv, hvL2⟩ := hbig_child
        have hv_lt_S : v.leafWeight < S := by
          simpa [S, BrjunoTree.leafWeight_node] using mem_leafWeight_lt_node hlen hcs hv
        obtain ⟨l₁, l₂, hcs_eq⟩ := List.append_of_mem hv
        have hv_step := hbig v (hcs v hv) (by omega) hvL2
        by_cases hbig_other : ∃ w ∈ l₁ ++ l₂, L + 2 ≤ w.leafWeight
        · obtain ⟨w, hw, hwL2⟩ := hbig_other
          have hw_mem : w ∈ cs := by rw [hcs_eq]; simp at hw ⊢; tauto
          have hw_lt_S : w.leafWeight < S := by
            simpa [S, BrjunoTree.leafWeight_node] using mem_leafWeight_lt_node hlen hcs hw_mem
          have hw_step := hbig w (hcs w hw_mem) (by omega) hwL2
          have hother_sum := list_sum_nat_add_offset_le_of_mem hw
            (fun x hx ↦ by
              have hx_mem : x ∈ cs := by rw [hcs_eq]; simp at hx ⊢; tauto
              have hx_lt_S : x.leafWeight < S := by
                simpa [S, BrjunoTree.leafWeight_node] using mem_leafWeight_lt_node hlen hcs hx_mem
              exact hweak x (hcs x hx_mem) (by omega))
            (by nlinarith : (L + 1) * w.badCount bad + (L + 1) ≤ 2 * w.leafWeight)
          have hb_eq : (cs.map (BrjunoTree.badCount bad)).sum =
              v.badCount bad + ((l₁ ++ l₂).map (BrjunoTree.badCount bad)).sum := by
            rw [hcs_eq]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            omega
          have hw_eq : S = v.leafWeight + ((l₁ ++ l₂).map BrjunoTree.leafWeight).sum := by
            change (cs.map BrjunoTree.leafWeight).sum = _
            rw [hcs_eq]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            omega
          have hSM_le : S ≤ M := by omega
          nlinarith
        · push Not at hbig_other
          have hother_zero : ((l₁ ++ l₂).map (BrjunoTree.badCount bad)).sum = 0 :=
            list_sum_map_eq_zero fun w hw ↦
              (hcs w (by rw [hcs_eq]; simp at hw ⊢; tauto)).badCount_eq_zero_of_le hsmall
                (by have := hbig_other w hw; omega)
          have hb_eq : (cs.map (BrjunoTree.badCount bad)).sum = v.badCount bad := by
            rw [hcs_eq]
            simp only [List.map_append, List.map_cons, List.sum_append,
              List.sum_cons] at hother_zero ⊢; omega
          have hv_gap : v.leafWeight + L + 1 ≤ M := by have := hex v hv; omega
          rw [hb_eq]; nlinarith
      · push Not at hbig_child
        have hcs_zero : (cs.map (BrjunoTree.badCount bad)).sum = 0 :=
          list_sum_map_eq_zero fun v hv ↦
            (hcs v hv).badCount_eq_zero_of_le hsmall (by have := hbig_child v hv; omega)
        rw [hcs_zero, zero_add]; nlinarith

/-- Brjuno's bad-scale counting bound (sharp form for `t.leafWeight ≥ L + 2`): under absence of
small bad weights in `[2, L + 1]` and resonance separation at scale `L`, every valid `BrjunoTree`
`t` with `L + 2 ≤ t.leafWeight` satisfies
`(t.badCount bad : ℝ) + 1 ≤ 2 * t.leafWeight / (L + 1)`. -/
theorem BrjunoTree.IsValid.badCount_add_one_le {t : BrjunoTree} (ht : t.IsValid)
    {L : ℕ} {bad : ℕ → Prop}
    (hsmall : ∀ m : ℕ, 2 ≤ m → m ≤ L + 1 → ¬ bad m)
    (hsep : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ ≤ m₁ + L → ¬ (bad m₁ ∧ bad m₂))
    (hge : L + 2 ≤ t.leafWeight) :
    ((t.badCount bad : ℝ) + 1) ≤ 2 * (t.leafWeight : ℝ) / ((L : ℝ) + 1) := by
  classical
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  suffices hnat : ∀ M : ℕ, ∀ u : BrjunoTree, u.IsValid → u.leafWeight = M → L + 2 ≤ M →
      (u.badCount bad + 1) * (L + 1) ≤ 2 * M by
    rw [le_div_iff₀ hLpos]; exact_mod_cast hnat t.leafWeight t ht rfl hge
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro u hu hMu hML; subst hMu
    cases hu with
    | leaf => simp only [BrjunoTree.leafWeight_leaf] at hML; omega
    | @node cs hlen hcs =>
      set M := (BrjunoTree.node cs).leafWeight
      have hM_sum : (cs.map BrjunoTree.leafWeight).sum = M :=
        (BrjunoTree.leafWeight_node cs).symm
      rw [BrjunoTree.badCount_node]
      by_cases hbadM : bad M
      · rw [ite_eq_left hbadM]
        have hdesc := bad_root_descent hML hsmall
          (fun m hm2 hm_ge hm_lt hbadm ↦ hsep m M hm2 hm_lt hm_ge ⟨hbadm, hbadM⟩)
          (fun v hv hvM hvL2 ↦ ih v.leafWeight hvM v hv rfl hvL2)
          M cs [] hlen hcs (by simp) hM_sum (by simp) (by omega)
        simp only [List.map_nil, List.sum_nil, add_zero] at hdesc; nlinarith
      · rw [ite_eq_right hbadM, zero_add]
        have hweak : ∀ w : BrjunoTree, w.IsValid → w.leafWeight < M →
            (L + 1) * w.badCount bad ≤ 2 * w.leafWeight := fun w hw hwM ↦ by
          by_cases hwL : w.leafWeight ≤ L + 1
          · rw [hw.badCount_eq_zero_of_le hsmall hwL, mul_zero]; exact Nat.zero_le _
          · have hstep := ih w.leafWeight hwM w hw rfl (by omega); nlinarith
        by_cases hbig_child : ∃ v ∈ cs, L + 2 ≤ v.leafWeight
        · obtain ⟨v, hv, hvL2⟩ := hbig_child
          have hv_step := ih v.leafWeight (mem_leafWeight_lt_node hlen hcs hv) v (hcs v hv) rfl hvL2
          have hsum := list_sum_nat_add_offset_le_of_mem hv
            (fun x hx ↦ hweak x (hcs x hx) (mem_leafWeight_lt_node hlen hcs hx))
            (by nlinarith : (L + 1) * v.badCount bad + (L + 1) ≤ 2 * v.leafWeight)
          rw [hM_sum] at hsum; nlinarith
        · push Not at hbig_child
          have hzero : (cs.map (BrjunoTree.badCount bad)).sum = 0 :=
            list_sum_map_eq_zero fun v hv ↦
              (hcs v hv).badCount_eq_zero_of_le hsmall (by have := hbig_child v hv; omega)
          rw [hzero, zero_add, one_mul]; omega

/-- Unconditional Brjuno bad-scale counting bound: for any `L : ℕ` and `bad : ℕ → Prop` with no
bad weights in `[2, L + 1]` and resonance separation at scale `L`, every valid `BrjunoTree` `t`
satisfies `(t.badCount bad : ℝ) ≤ 2 * t.leafWeight / (L + 1)`. -/
theorem BrjunoTree.IsValid.badCount_le {t : BrjunoTree} (ht : t.IsValid)
    {L : ℕ} {bad : ℕ → Prop}
    (hsmall : ∀ m : ℕ, 2 ≤ m → m ≤ L + 1 → ¬ bad m)
    (hsep : ∀ m₁ m₂ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ ≤ m₁ + L → ¬ (bad m₁ ∧ bad m₂)) :
    (t.badCount bad : ℝ) ≤ 2 * (t.leafWeight : ℝ) / ((L : ℝ) + 1) := by
  by_cases hle : t.leafWeight ≤ L + 1
  · rw [ht.badCount_eq_zero_of_le hsmall hle, Nat.cast_zero]; positivity
  · linarith [ht.badCount_add_one_le hsmall hsep (by omega)]

/-! ### Subadditive small-divisor sequences and exponential majorant -/

/-- A sequence `d : ℕ → ℝ` is a subadditive small-divisor sequence if `0 < d r ≤ 2` for every
`r ≥ 1` and `d b ≤ d (a + b) + d a` for all `a, b ≥ 1`. -/
def IsSubadditiveDivisorSeq (d : ℕ → ℝ) : Prop :=
  (∀ r : ℕ, 1 ≤ r → 0 < d r ∧ d r ≤ 2) ∧
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → d b ≤ d (a + b) + d a

/-- Definitional equality expanding `Dynamics.IsSubadditiveDivisorSeq d`. -/
theorem isSubadditiveDivisorSeq_def (d : ℕ → ℝ) :
    IsSubadditiveDivisorSeq d =
      ((∀ r : ℕ, 1 ≤ r → 0 < d r ∧ d r ≤ 2) ∧
        ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → d b ≤ d (a + b) + d a) := rfl

/-- Simp characterization of `Dynamics.IsSubadditiveDivisorSeq d`. -/
@[simp, grind =]
theorem isSubadditiveDivisorSeq_iff {d : ℕ → ℝ} :
    IsSubadditiveDivisorSeq d ↔
      (∀ r : ℕ, 1 ≤ r → 0 < d r ∧ d r ≤ 2) ∧
        ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → d b ≤ d (a + b) + d a := Iff.rfl

/-- Every term `d r` (`r ≥ 1`) of a subadditive small-divisor sequence is positive. -/
theorem IsSubadditiveDivisorSeq.pos {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {r : ℕ} (hr : 1 ≤ r) : 0 < d r := (hd.1 r hr).1

/-- Every term `d r` (`r ≥ 1`) of a subadditive small-divisor sequence satisfies `d r ≤ 2`. -/
theorem IsSubadditiveDivisorSeq.le_two {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {r : ℕ} (hr : 1 ≤ r) : d r ≤ 2 := (hd.1 r hr).2

/-- Subadditive triangle inequality `d b ≤ d (a + b) + d a` for `a, b ≥ 1`. -/
theorem IsSubadditiveDivisorSeq.le_add {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : d b ≤ d (a + b) + d a := hd.2 a b ha hb

/-- For any unimodular complex multiplier `μ` that is not a root of unity, the sequence
`r ↦ ‖μ ^ r - 1‖` is a subadditive small-divisor sequence. -/
theorem isSubadditiveDivisorSeq_norm_pow_sub_one {μ : ℂ} (h1 : ‖μ‖ = 1)
    (hroot : ∀ k : ℕ, 1 ≤ k → μ ^ k ≠ 1) :
    IsSubadditiveDivisorSeq (fun r ↦ ‖μ ^ r - 1‖) := by
  refine ⟨fun r hr ↦ ⟨norm_sub_pos_iff.mpr (hroot r hr), ?_⟩, fun a b _ _ ↦ ?_⟩
  · calc
      ‖μ ^ r - 1‖ ≤ ‖μ ^ r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, h1, one_pow, norm_one]; norm_num
  · calc
      ‖μ ^ b - 1‖ = ‖μ ^ a * (μ ^ b - 1)‖ := by rw [norm_mul, norm_pow, h1, one_pow, one_mul]
      _ = ‖(μ ^ (a + b) - 1) - (μ ^ a - 1)‖ := by congr 1; rw [pow_add]; ring
      _ ≤ ‖μ ^ (a + b) - 1‖ + ‖μ ^ a - 1‖ := norm_sub_le _ _

/-- Minimal small-divisor scale `min_{1 ≤ k ≤ m} d k` for `m ≥ 1`, and `0` at `m = 0`. -/
noncomputable def seqMinScale (d : ℕ → ℝ) (m : ℕ) : ℝ :=
  if hm : 1 ≤ m then (Finset.Icc 1 m).inf' (Finset.nonempty_Icc.mpr hm) d else 0

/-- Definitional equality expanding `Dynamics.seqMinScale d m`. -/
theorem seqMinScale_def (d : ℕ → ℝ) (m : ℕ) :
    seqMinScale d m =
      if hm : 1 ≤ m then (Finset.Icc 1 m).inf' (Finset.nonempty_Icc.mpr hm) d else 0 := rfl

/-- Boundary value `seqMinScale d 0 = 0`. -/
@[simp, grind =]
theorem seqMinScale_zero (d : ℕ → ℝ) : seqMinScale d 0 = 0 := by simp [seqMinScale]

/-- Base value `seqMinScale d 1 = d 1`. -/
@[simp, grind =]
theorem seqMinScale_one (d : ℕ → ℝ) : seqMinScale d 1 = d 1 := by simp [seqMinScale]

/-- Evaluation of `Dynamics.seqMinScale d m` as `Finset.inf'` on `Finset.Icc 1 m` when `m ≥ 1`. -/
theorem seqMinScale_eq_inf' {d : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    seqMinScale d m = (Finset.Icc 1 m).inf' (Finset.nonempty_Icc.mpr hm) d := by
  simp [seqMinScale, hm]

/-- Upper bound `seqMinScale d m ≤ d k` for every `1 ≤ k ≤ m`. -/
theorem seqMinScale_le {d : ℕ → ℝ} {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    seqMinScale d m ≤ d k := by
  rw [seqMinScale_eq_inf' (hk.trans hkm)]
  exact Finset.inf'_le d (Finset.mem_Icc.mpr ⟨hk, hkm⟩)

/-- Lower-bound characterization of `Dynamics.seqMinScale d m` (`m ≥ 1`). -/
theorem le_seqMinScale_iff {d : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) {c : ℝ} :
    c ≤ seqMinScale d m ↔ ∀ k : ℕ, 1 ≤ k → k ≤ m → c ≤ d k := by
  rw [seqMinScale_eq_inf' hm, Finset.le_inf'_iff]; simp only [Finset.mem_Icc, and_imp]

/-- `Dynamics.seqMinScale d` is antitone on `{m | 1 ≤ m}`. -/
theorem seqMinScale_anti {d : ℕ → ℝ} {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    seqMinScale d m₂ ≤ seqMinScale d m₁ :=
  (le_seqMinScale_iff hm₁).mpr fun _ hk1 hkm1 ↦ seqMinScale_le hk1 (hkm1.trans hle)

/-- For a subadditive small-divisor sequence `d`, `seqMinScale d m` is positive for `m ≥ 1`. -/
theorem IsSubadditiveDivisorSeq.seqMinScale_pos {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {m : ℕ} (hm : 1 ≤ m) : 0 < seqMinScale d m := by
  rw [seqMinScale_eq_inf' hm, Finset.lt_inf'_iff]
  exact fun _ hk ↦ hd.pos (Finset.mem_Icc.mp hk).1

/-- For a subadditive small-divisor sequence `d`, `seqMinScale d m ≤ 2` for `m ≥ 1`. -/
theorem IsSubadditiveDivisorSeq.seqMinScale_le_two {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {m : ℕ} (hm : 1 ≤ m) : seqMinScale d m ≤ 2 :=
  (seqMinScale_le le_rfl hm).trans (hd.le_two le_rfl)

/-- For a subadditive small-divisor sequence `d`, `log (2 / seqMinScale d m) ≥ 0` for `m ≥ 1`. -/
theorem IsSubadditiveDivisorSeq.log_two_div_seqMinScale_nonneg {d : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ Real.log (2 / seqMinScale d m) :=
  Real.log_nonneg ((one_le_div (hd.seqMinScale_pos hm)).mpr (hd.seqMinScale_le_two hm))

/-- No weight in `[2, L + 1]` satisfies the scale-`L` badness condition
`d (m - 1) < (1 / 2) * seqMinScale d L`. -/
theorem IsSubadditiveDivisorSeq.not_lt_half_seqMinScale_of_le {d : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d) {L m : ℕ} (hm2 : 2 ≤ m) (hmL : m ≤ L + 1) :
    ¬ d (m - 1) < (1 / 2 : ℝ) * seqMinScale d L := by
  linarith [hd.seqMinScale_pos (m := L) (by omega),
    seqMinScale_le (d := d) (k := m - 1) (m := L) (by omega) (by omega)]

/-- Resonance separation at scale `L`: two weights `2 ≤ m₁ < m₂ ≤ m₁ + L` cannot both satisfy
`d (m - 1) < (1 / 2) * seqMinScale d L`. -/
theorem IsSubadditiveDivisorSeq.not_both_lt_half_seqMinScale {d : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d) {L m₁ m₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hlt : m₁ < m₂) (hle : m₂ ≤ m₁ + L) :
    ¬ (d (m₁ - 1) < (1 / 2 : ℝ) * seqMinScale d L ∧
        d (m₂ - 1) < (1 / 2 : ℝ) * seqMinScale d L) := by
  rintro ⟨h1, h2⟩
  have hsubadd : d (m₂ - m₁) ≤ d (m₂ - 1) + d (m₁ - 1) := by
    simpa [show (m₁ - 1) + (m₂ - m₁) = m₂ - 1 by omega] using
      hd.le_add (a := m₁ - 1) (b := m₂ - m₁) (by omega) (by omega)
  linarith [seqMinScale_le (d := d) (k := m₂ - m₁) (m := L) (by omega) (by omega)]

private lemma list_prod_pos {l : List ℝ} (h : ∀ x ∈ l, 0 < x) : 0 < l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    exact mul_pos (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

/-- Every valid `BrjunoTree` has positive `invDivisorProd d` when `d` is a subadditive
small-divisor sequence. -/
theorem BrjunoTree.IsValid.invDivisorProd_pos {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {t : BrjunoTree} (ht : t.IsValid) : 0 < t.invDivisorProd d := by
  induction ht with
  | leaf => simp
  | @node cs hlen hcs ih =>
    rw [BrjunoTree.invDivisorProd_node]
    have htwo := BrjunoTree.IsValid.two_le_leafWeight_node (.node hlen hcs)
    refine mul_pos (inv_pos.mpr (hd.pos (by omega))) (list_prod_pos fun x hx ↦ ?_)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact ih u hu

private lemma single_divisor_log_le {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {r J : ℕ} (hr : 1 ≤ r) (hrJ : (1 / 2 : ℝ) * seqMinScale d (2 ^ J) ≤ d r) :
    Real.log ((d r)⁻¹) ≤
      Real.log (2 / seqMinScale d 1) +
        ∑ j ∈ Finset.range J,
          (if d r < (1 / 2 : ℝ) * seqMinScale d (2 ^ j) then (1 : ℝ) else 0) *
            Real.log (2 / seqMinScale d (2 ^ (j + 1))) := by
  classical
  have hdr_pos : 0 < d r := hd.pos hr
  have hex : ∃ K : ℕ, (1 / 2 : ℝ) * seqMinScale d (2 ^ K) ≤ d r := ⟨J, hrJ⟩
  let K := Nat.find hex
  have hK_ge : (1 / 2 : ℝ) * seqMinScale d (2 ^ K) ≤ d r := Nat.find_spec hex
  have hK_le : K ≤ J := Nat.find_min' hex hrJ
  have hnonneg_sum : ∀ j ∈ Finset.range J,
      0 ≤ (if d r < (1 / 2 : ℝ) * seqMinScale d (2 ^ j) then (1 : ℝ) else 0) *
        Real.log (2 / seqMinScale d (2 ^ (j + 1))) := fun j _ ↦
    mul_nonneg (by split_ifs <;> norm_num)
      (hd.log_two_div_seqMinScale_nonneg (Nat.one_le_pow _ _ (by decide)))
  have hlog_le_of_scale : ∀ m : ℕ, 1 ≤ m → (1 / 2 : ℝ) * seqMinScale d m ≤ d r →
      Real.log ((d r)⁻¹) ≤ Real.log (2 / seqMinScale d m) := fun m hm hscale ↦
    Real.log_le_log (inv_pos.mpr hdr_pos) <| by
      rw [inv_eq_one_div, div_le_div_iff₀ hdr_pos (hd.seqMinScale_pos hm)]; linarith
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · linarith [hlog_le_of_scale 1 le_rfl (by simpa [hK0] using hK_ge),
      Finset.sum_nonneg hnonneg_sum]
  · have hKm1_bad : d r < (1 / 2 : ℝ) * seqMinScale d (2 ^ (K - 1)) := by
      linarith [Nat.find_min hex (by omega : K - 1 < K)]
    have hterm := Finset.single_le_sum hnonneg_sum (Finset.mem_range.mpr (by omega : K - 1 < J))
    rw [ite_eq_left hKm1_bad, one_mul, show K - 1 + 1 = K by omega] at hterm
    linarith [hlog_le_of_scale (2 ^ K) (Nat.one_le_pow _ _ (by decide)) hK_ge,
      hd.log_two_div_seqMinScale_nonneg le_rfl]

private lemma log_list_prod_invDivisorProd {d : ℕ → ℝ} (hd : IsSubadditiveDivisorSeq d)
    {cs : List BrjunoTree} (hcs : ∀ t ∈ cs, t.IsValid) :
    0 < (cs.map (BrjunoTree.invDivisorProd d)).prod ∧
      Real.log ((cs.map (BrjunoTree.invDivisorProd d)).prod) =
        (cs.map (fun t ↦ Real.log (t.invDivisorProd d))).sum := by
  induction cs with
  | nil => simp
  | cons u tl ih =>
    have hu_pos := (hcs u List.mem_cons_self).invDivisorProd_pos hd
    obtain ⟨htl_pos, htl_eq⟩ := ih fun v hv ↦ hcs v (List.mem_cons_of_mem u hv)
    refine ⟨by simpa using mul_pos hu_pos htl_pos, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Real.log_mul hu_pos.ne' htl_pos.ne', htl_eq]

private lemma BrjunoTree.IsValid.log_invDivisorProd_le_aux {d : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d) {t : BrjunoTree} (ht : t.IsValid) {J : ℕ}
    (hJ : ∀ m : ℕ, 2 ≤ m → m ≤ t.leafWeight →
      (1 / 2 : ℝ) * seqMinScale d (2 ^ J) ≤ d (m - 1)) :
    Real.log (t.invDivisorProd d) ≤
      (t.internalNodeCount : ℝ) * Real.log (2 / seqMinScale d 1) +
        ∑ j ∈ Finset.range J,
          (t.badCount (fun m ↦ d (m - 1) < (1 / 2 : ℝ) * seqMinScale d (2 ^ j)) : ℝ) *
            Real.log (2 / seqMinScale d (2 ^ (j + 1))) := by
  classical
  let badAt (j : ℕ) : ℕ → Prop := fun m ↦ d (m - 1) < (1 / 2 : ℝ) * seqMinScale d (2 ^ j)
  let logAt (j : ℕ) : ℝ := Real.log (2 / seqMinScale d (2 ^ (j + 1)))
  induction ht with
  | leaf => simp
  | @node cs hlen hcs ih =>
    set M := (BrjunoTree.node cs).leafWeight
    have htwo : 2 ≤ M := BrjunoTree.IsValid.two_le_leafWeight_node (.node hlen hcs)
    have hdM_pos : 0 < d (M - 1) := hd.pos (by omega)
    obtain ⟨hprod_pos, hprod_log⟩ := log_list_prod_invDivisorProd hd hcs
    rw [BrjunoTree.invDivisorProd_node, Real.log_mul (inv_ne_zero hdM_pos.ne') hprod_pos.ne',
      hprod_log, BrjunoTree.internalNodeCount_node, Nat.cast_add, Nat.cast_one]
    have hroot : Real.log ((d (M - 1))⁻¹) ≤
        Real.log (2 / seqMinScale d 1) +
          ∑ j ∈ Finset.range J, (if badAt j M then (1 : ℝ) else 0) * logAt j :=
      single_divisor_log_le hd (by omega) (hJ M htwo le_rfl)
    have hchildren :
        (cs.map (fun u ↦ Real.log (u.invDivisorProd d))).sum ≤
          ((cs.map BrjunoTree.internalNodeCount).sum : ℝ) * Real.log (2 / seqMinScale d 1) +
            ∑ j ∈ Finset.range J, ((cs.map (BrjunoTree.badCount (badAt j))).sum : ℝ) * logAt j := by
      have h_ih_mem : ∀ u ∈ cs, Real.log (u.invDivisorProd d) ≤
          (u.internalNodeCount : ℝ) * Real.log (2 / seqMinScale d 1) +
            ∑ j ∈ Finset.range J, (u.badCount (badAt j) : ℝ) * logAt j := fun u hu ↦
        ih u hu fun m hm2 hmu ↦ hJ m hm2 (hmu.trans (mem_leafWeight_lt_node hlen hcs hu).le)
      clear ih hroot hprod_pos hprod_log hdM_pos htwo hlen hcs hJ M
      induction cs with
      | nil => simp
      | cons u tl ih_l =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add]
        have hu_le := h_ih_mem u List.mem_cons_self
        have htl_le := ih_l fun v hv ↦ h_ih_mem v (List.mem_cons_of_mem u hv)
        have hsplit : ∑ j ∈ Finset.range J,
            (((u.badCount (badAt j) : ℝ) + ((tl.map (BrjunoTree.badCount (badAt j))).sum : ℝ)) *
              logAt j) =
            (∑ j ∈ Finset.range J, (u.badCount (badAt j) : ℝ) * logAt j) +
              ∑ j ∈ Finset.range J,
                ((tl.map (BrjunoTree.badCount (badAt j))).sum : ℝ) * logAt j := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ add_mul _ _ _
        rw [hsplit]; linarith
    have hbad_combine :
        (∑ j ∈ Finset.range J, (if badAt j M then (1 : ℝ) else 0) * logAt j) +
          (∑ j ∈ Finset.range J, ((cs.map (BrjunoTree.badCount (badAt j))).sum : ℝ) * logAt j) =
        ∑ j ∈ Finset.range J,
          ((BrjunoTree.node cs).badCount (badAt j) : ℝ) * logAt j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [BrjunoTree.badCount_node]
      change (if badAt j M then (1 : ℝ) else 0) * logAt j + _ =
        (((if badAt j M then 1 else 0) +
          (cs.map (BrjunoTree.badCount (badAt j))).sum : ℕ) : ℝ) * logAt j
      push_cast; split_ifs <;> ring
    linarith

/-- Uniform exponential bound on `BrjunoTree.invDivisorProd d` across all valid trees when `d` is
a subadditive small-divisor sequence satisfying the dyadic Brjuno summability condition. -/
theorem exists_exp_bound_invDivisorProd_of_summable {d : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d)
    (hsum : Summable (fun j : ℕ ↦
      (1 / 2 : ℝ) ^ j * Real.log (2 / seqMinScale d (2 ^ (j + 1))))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : BrjunoTree, t.IsValid →
      t.invDivisorProd d ≤ Real.exp (B * (t.leafWeight : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) ^ j * Real.log (2 / seqMinScale d (2 ^ (j + 1)))
  have hf_nonneg : ∀ j : ℕ, 0 ≤ f j := fun j ↦
    mul_nonneg (by positivity) (hd.log_two_div_seqMinScale_nonneg (Nat.one_le_pow _ _ (by decide)))
  let B : ℝ := Real.log (2 / seqMinScale d 1) + 2 * ∑' j : ℕ, f j
  refine ⟨B, add_nonneg (hd.log_two_div_seqMinScale_nonneg le_rfl)
    (mul_nonneg (by norm_num) (tsum_nonneg hf_nonneg)), fun t ht ↦ ?_⟩
  rw [← Real.log_le_iff_le_exp (ht.invDivisorProd_pos hd)]
  let J := t.leafWeight
  have hJ : ∀ m : ℕ, 2 ≤ m → m ≤ t.leafWeight →
      (1 / 2 : ℝ) * seqMinScale d (2 ^ J) ≤ d (m - 1) := fun m hm2 hmt ↦ by
    have hmin := seqMinScale_le (d := d) (k := m - 1) (m := 2 ^ J) (by omega)
      ((by omega : m - 1 ≤ J).trans Nat.lt_two_pow_self.le)
    linarith [hd.seqMinScale_pos (Nat.one_le_pow J 2 (by decide))]
  have haux := ht.log_invDivisorProd_le_aux hd hJ
  have hint_le : (t.internalNodeCount : ℝ) * Real.log (2 / seqMinScale d 1) ≤
      (t.leafWeight : ℝ) * Real.log (2 / seqMinScale d 1) := by
    refine mul_le_mul_of_nonneg_right ?_ (hd.log_two_div_seqMinScale_nonneg le_rfl)
    have h1 := ht.internalNodeCount_le_leafWeight_sub_one
    exact_mod_cast (by omega : t.internalNodeCount ≤ t.leafWeight)
  have hsum_le :
      ∑ j ∈ Finset.range J,
        (t.badCount (fun m ↦ d (m - 1) < (1 / 2 : ℝ) * seqMinScale d (2 ^ j)) : ℝ) *
          Real.log (2 / seqMinScale d (2 ^ (j + 1))) ≤
        (t.leafWeight : ℝ) * (2 * ∑' j : ℕ, f j) := by
    calc
      ∑ j ∈ Finset.range J,
          (t.badCount (fun m ↦ d (m - 1) < (1 / 2 : ℝ) * seqMinScale d (2 ^ j)) : ℝ) *
            Real.log (2 / seqMinScale d (2 ^ (j + 1)))
        ≤ ∑ j ∈ Finset.range J,
            (2 * (t.leafWeight : ℝ) * (1 / 2 : ℝ) ^ j) *
              Real.log (2 / seqMinScale d (2 ^ (j + 1))) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_
            (hd.log_two_div_seqMinScale_nonneg (Nat.one_le_pow _ _ (by decide)))
          have hbad := ht.badCount_le
            (fun m hm2 hmL ↦ hd.not_lt_half_seqMinScale_of_le hm2 hmL)
            (fun m₁ m₂ hm₁ hlt hle ↦ hd.not_both_lt_half_seqMinScale hm₁ hlt hle) (L := 2 ^ j)
          have hdiv_le : 2 * (t.leafWeight : ℝ) / (((2 ^ j : ℕ) : ℝ) + 1) ≤
              2 * (t.leafWeight : ℝ) / ((2 : ℝ) ^ j) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have heq : 2 * (t.leafWeight : ℝ) / ((2 : ℝ) ^ j) =
              2 * (t.leafWeight : ℝ) * (1 / 2 : ℝ) ^ j := by
            rw [div_eq_mul_inv, one_div, inv_pow]
          linarith
      _ = (2 * (t.leafWeight : ℝ)) * ∑ j ∈ Finset.range J, f j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [f, mul_assoc]
      _ ≤ (2 * (t.leafWeight : ℝ)) * ∑' j : ℕ, f j :=
          mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Finset.range J) fun j _ ↦ hf_nonneg j)
            (by positivity)
      _ = (t.leafWeight : ℝ) * (2 * ∑' j : ℕ, f j) := by ring
  calc
    Real.log (t.invDivisorProd d)
      ≤ (t.leafWeight : ℝ) * Real.log (2 / seqMinScale d 1) +
          (t.leafWeight : ℝ) * (2 * ∑' j : ℕ, f j) := by linarith
    _ = B * (t.leafWeight : ℝ) := by simp [B]; ring

private lemma list_range_sum_eq_finset {α : Type*} [AddCommMonoid α] (f : ℕ → α) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma list_range_prod_eq_finset {α : Type*} [CommMonoid α] (f : ℕ → α) (k : ℕ) :
    ((List.range k).map f).prod = ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

/-- Tree-majorant step: for any nonnegative sequence `c` satisfying the nonlinear Schröder
recurrence bound with small-divisor sequence `d`, each `c n` (`n ≥ 1`) is bounded by
`schroederMajorant n * T.invDivisorProd d` for some valid `BrjunoTree` `T` of leaf-weight `n`. -/
theorem exists_brjunoTree_bound_of_recurrence {d c : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d)
    (hc0 : c 0 = 0) (hcnonneg : ∀ n : ℕ, 0 ≤ c n) (hc1 : c 1 ≤ 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      c n ≤ (d (n - 1))⁻¹ * ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n ((PowerSeries.mk c) ^ k)) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ t : BrjunoTree, t.IsValid ∧ t.leafWeight = n ∧
        c n ≤ (schroederMajorant n : ℝ) * t.invDivisorProd d := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · exact ⟨.leaf, .leaf, BrjunoTree.leafWeight_leaf, by simpa using hc1⟩
    · have h_lt_wit : ∀ m : ℕ, 1 ≤ m → m < n →
          ∃ t : BrjunoTree, t.IsValid ∧ t.leafWeight = m ∧
            c m ≤ (schroederMajorant m : ℝ) * t.invDivisorProd d :=
        fun m hm1 hmn ↦ ih m hmn hm1
      let treeOf (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n) : BrjunoTree :=
        Classical.choose (h_lt_wit m hm1 hmn)
      have htree_spec : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m < n),
          (treeOf m hm1 hmn).IsValid ∧ (treeOf m hm1 hmn).leafWeight = m ∧
            c m ≤ (schroederMajorant m : ℝ) * (treeOf m hm1 hmn).invDivisorProd d :=
        fun m hm1 hmn ↦ Classical.choose_spec (h_lt_wit m hm1 hmn)
      let treeAt (m : ℕ) : BrjunoTree :=
        if hm : 1 ≤ m ∧ m < n then treeOf m hm.1 hm.2 else .leaf
      have htreeAt_eq : ∀ {m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n),
          treeAt m = treeOf m hm1 hmn := fun hm1 hmn ↦ dite_eq_left ⟨hm1, hmn⟩
      let posComps : Finset (ℕ × (ℕ →₀ ℕ)) :=
        (Finset.Icc 2 n).biUnion fun k ↦
          ((Finset.finsuppAntidiag (Finset.range k) n).filter
            fun l ↦ ∀ i ∈ Finset.range k, 1 ≤ l i).map
            ⟨fun l ↦ (k, l), fun _ _ h ↦ (Prod.mk.inj h).2⟩
      have hpos_nonempty : posComps.Nonempty := by
        let l₀ : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 (n - 1)
        have hl₀_antidiag : l₀ ∈ Finset.finsuppAntidiag (Finset.range 2) n := by
          rw [Finset.mem_finsuppAntidiag]
          refine ⟨?_, fun x hx ↦ ?_⟩
          · rw [Finset.sum_range_succ, Finset.sum_range_one]
            simp only [l₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (by decide : (0 : ℕ) ≠ 1),
              Finsupp.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0)]; omega
          · rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx0 | hx1
            · by_cases h : x = 0
              · subst h; simp
              · exact absurd (Finsupp.single_eq_of_ne h) (Finsupp.mem_support_iff.mp hx0)
            · by_cases h : x = 1
              · subst h; simp
              · exact absurd (Finsupp.single_eq_of_ne h) (Finsupp.mem_support_iff.mp hx1)
        have hl₀_pos : ∀ i ∈ Finset.range 2, 1 ≤ l₀ i := fun i hi ↦ by
          rcases (by have := Finset.mem_range.mp hi; omega : i = 0 ∨ i = 1) with rfl | rfl
          · simp [l₀]
          · simp only [l₀, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]; omega
        exact ⟨(2, l₀), Finset.mem_biUnion.mpr ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hn2⟩,
          Finset.mem_map.mpr ⟨l₀, Finset.mem_filter.mpr ⟨hl₀_antidiag, hl₀_pos⟩, rfl⟩⟩⟩
      let prodVal : ℕ × (ℕ →₀ ℕ) → ℝ :=
        fun kl ↦ ∏ i ∈ Finset.range kl.1, (treeAt (kl.2 i)).invDivisorProd d
      obtain ⟨⟨k_max, l_max⟩, hkl_mem, hkl_max⟩ :=
        Finset.exists_max_image posComps prodVal hpos_nonempty
      obtain ⟨k_star, hk_mem, hmap_mem⟩ := Finset.mem_biUnion.mp hkl_mem
      obtain ⟨l_star, hl_filt, hkl_eq⟩ := Finset.mem_map.mp hmap_mem
      change (k_star, l_star) = (k_max, l_max) at hkl_eq
      rcases Prod.mk.inj hkl_eq with ⟨rfl, rfl⟩
      obtain ⟨hl_anti, hl_pos⟩ := Finset.mem_filter.mp hl_filt
      have hk_ge2 : 2 ≤ k_star := (Finset.mem_Icc.mp hk_mem).1
      let cs_star : List BrjunoTree := (List.range k_star).map fun i ↦ treeAt (l_star i)
      let T_star : BrjunoTree := .node cs_star
      have hT_valid : T_star.IsValid := by
        refine .node (by simp [cs_star, hk_ge2]) fun u hu ↦ ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
        have hi_fin := Finset.mem_range.mpr (List.mem_range.mp hi)
        have h1 := hl_pos i hi_fin
        have h2 := pos_comp_coord_lt hk_ge2 hl_anti hl_pos hi_fin
        rw [htreeAt_eq h1 h2]; exact (htree_spec (l_star i) h1 h2).1
      have hT_wt : T_star.leafWeight = n := by
        rw [BrjunoTree.leafWeight_node]
        simp only [cs_star, List.map_map, Function.comp_def, list_range_sum_eq_finset]
        have hcongr : ∑ i ∈ Finset.range k_star, (treeAt (l_star i)).leafWeight =
            ∑ i ∈ Finset.range k_star, l_star i := Finset.sum_congr rfl fun i hi ↦ by
          have h1 := hl_pos i hi; have h2 := pos_comp_coord_lt hk_ge2 hl_anti hl_pos hi
          rw [htreeAt_eq h1 h2, (htree_spec (l_star i) h1 h2).2.1]
        rw [hcongr, (Finset.mem_finsuppAntidiag.mp hl_anti).1]
      have hT_prod : T_star.invDivisorProd d = (d (n - 1))⁻¹ * prodVal (k_star, l_star) := by
        rw [BrjunoTree.invDivisorProd_node, hT_wt]
        simp only [cs_star, List.map_map, Function.comp_def, prodVal, list_range_prod_eq_finset]
      refine ⟨T_star, hT_valid, hT_wt, ?_⟩
      have hsum_bound : ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n ((PowerSeries.mk c) ^ k) ≤
          (schroederMajorant n : ℝ) * prodVal (k_star, l_star) := by
        rw [coeff_mk_schroederMajorant_of_two_le hn2, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [PowerSeries.coeff_pow, PowerSeries.coeff_pow, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        by_cases hpos : ∀ i ∈ Finset.range k, 1 ≤ l i
        · have hmem_pos : (k, l) ∈ posComps :=
            Finset.mem_biUnion.mpr ⟨k, hk,
              Finset.mem_map.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, hpos⟩, rfl⟩⟩
          calc
            (∏ i ∈ Finset.range k, PowerSeries.coeff (l i) (PowerSeries.mk c))
              ≤ ∏ i ∈ Finset.range k,
                  ((schroederMajorant (l i) : ℝ) * (treeAt (l i)).invDivisorProd d) := by
                refine Finset.prod_le_prod₀ (fun i _ ↦ by simpa using hcnonneg (l i)) fun i hi ↦ ?_
                simp only [PowerSeries.coeff_mk]
                have h1 := hpos i hi; have h2 := pos_comp_coord_lt hk2 hl hpos hi
                rw [htreeAt_eq h1 h2]; exact (htree_spec (l i) h1 h2).2.2
            _ = ((∏ i ∈ Finset.range k,
                  PowerSeries.coeff (l i) (PowerSeries.mk schroederMajorant) : ℕ) : ℝ) *
                  prodVal (k, l) := by simp [Finset.prod_mul_distrib, prodVal]
            _ ≤ ((∏ i ∈ Finset.range k,
                  PowerSeries.coeff (l i) (PowerSeries.mk schroederMajorant) : ℕ) : ℝ) *
                  prodVal (k_star, l_star) :=
                mul_le_mul_of_nonneg_left (hkl_max (k, l) hmem_pos) (Nat.cast_nonneg _)
        · push Not at hpos
          obtain ⟨i, hi, hli⟩ := hpos
          have hli0 : l i = 0 := by omega
          rw [Finset.prod_eq_zero hi (by simp [hli0, hc0]),
            Finset.prod_eq_zero hi (by simp [hli0]), Nat.cast_zero, zero_mul]
      calc
        c n ≤ (d (n - 1))⁻¹ * ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n ((PowerSeries.mk c) ^ k) :=
          hrec n hn2
        _ ≤ (d (n - 1))⁻¹ * ((schroederMajorant n : ℝ) * prodVal (k_star, l_star)) :=
          mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr (hd.pos (by omega)).le)
        _ = (schroederMajorant n : ℝ) * T_star.invDivisorProd d := by rw [hT_prod]; ring

/-- Master Brjuno Majorant Theorem: if `d : ℕ → ℝ` is a subadditive small-divisor sequence
satisfying the dyadic Brjuno summability condition and `c : ℕ → ℝ` is a nonnegative sequence with
`c 0 = 0`, `c 1 ≤ 1`, and `c n ≤ (d (n - 1))⁻¹ * ∑_{k=2}^n [X^n] ((PowerSeries.mk c)^k)` for all
`n ≥ 2`, then `c n` grows at most exponentially (`c n ≤ M ^ n` for some `M ≥ 1` and all `n ≥ 1`). -/
theorem exists_pow_bound_of_brjuno_recurrence {d c : ℕ → ℝ}
    (hd : IsSubadditiveDivisorSeq d)
    (hsum : Summable (fun j : ℕ ↦
      (1 / 2 : ℝ) ^ j * Real.log (2 / seqMinScale d (2 ^ (j + 1)))))
    (hc0 : c 0 = 0) (hcnonneg : ∀ n : ℕ, 0 ≤ c n) (hc1 : c 1 ≤ 1)
    (hrec : ∀ n : ℕ, 2 ≤ n →
      c n ≤ (d (n - 1))⁻¹ * ∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n ((PowerSeries.mk c) ^ k)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → c n ≤ M ^ n := by
  obtain ⟨B, hB_nonneg, hB_bound⟩ := exists_exp_bound_invDivisorProd_of_summable hd hsum
  let M : ℝ := 8 * Real.exp B
  have hM_ge : 1 ≤ M := by
    have hexp : 1 ≤ Real.exp B := Real.one_le_exp hB_nonneg
    dsimp only [M]; linarith
  refine ⟨M, hM_ge, fun n hn ↦ ?_⟩
  obtain ⟨t, ht_valid, ht_wt, hcn_le⟩ :=
    exists_brjunoTree_bound_of_recurrence hd hc0 hcnonneg hc1 hrec n hn
  have hsch_cast : (schroederMajorant n : ℝ) ≤ (8 : ℝ) ^ n :=
    (by exact_mod_cast schroederMajorant_le_eight_pow hn :
      (schroederMajorant n : ℝ) ≤ (8 : ℝ) ^ (n - 1)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1))
  have hprod_le : t.invDivisorProd d ≤ (Real.exp B) ^ n := by
    have hexp := hB_bound t ht_valid
    rwa [ht_wt, mul_comm, Real.exp_nat_mul] at hexp
  calc
    c n ≤ (schroederMajorant n : ℝ) * t.invDivisorProd d := hcn_le
    _ ≤ (8 : ℝ) ^ n * (Real.exp B) ^ n :=
      mul_le_mul hsch_cast hprod_le (ht_valid.invDivisorProd_pos hd).le (by positivity)
    _ = M ^ n := by simp [M, mul_pow]

/-! ### Domain-authentic non-vacuity and non-tautology witnesses -/

/-- The constant sequence `fun _ ↦ (1 : ℝ)` is a subadditive small-divisor sequence. -/
theorem isSubadditiveDivisorSeq_const_one : IsSubadditiveDivisorSeq (fun _ ↦ (1 : ℝ)) := by
  rw [isSubadditiveDivisorSeq_iff]
  exact ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ _ _ ↦ by norm_num⟩

/-- The constant sequence `fun _ ↦ (3 : ℝ)` fails the upper bound `≤ 2` of
`IsSubadditiveDivisorSeq`. -/
theorem not_isSubadditiveDivisorSeq_const_three :
    ¬ IsSubadditiveDivisorSeq (fun _ ↦ (3 : ℝ)) := by
  rw [isSubadditiveDivisorSeq_iff]; rintro ⟨h, -⟩; linarith [(h 1 le_rfl).2]

/-- The constant zero sequence `fun _ ↦ (0 : ℝ)` fails the positivity requirement of
`IsSubadditiveDivisorSeq`. -/
theorem not_isSubadditiveDivisorSeq_const_zero :
    ¬ IsSubadditiveDivisorSeq (fun _ ↦ (0 : ℝ)) := by
  rw [isSubadditiveDivisorSeq_iff]; rintro ⟨h, -⟩; linarith [(h 1 le_rfl).1]

/-- Positive and negative witnesses for `IsSubadditiveDivisorSeq` on `ℕ → ℝ`. -/
theorem exists_and_exists_not_isSubadditiveDivisorSeq :
    (∃ d : ℕ → ℝ, IsSubadditiveDivisorSeq d) ∧ ∃ d : ℕ → ℝ, ¬ IsSubadditiveDivisorSeq d :=
  ⟨⟨fun _ ↦ 1, isSubadditiveDivisorSeq_const_one⟩,
    ⟨fun _ ↦ 3, not_isSubadditiveDivisorSeq_const_three⟩⟩

/-- Positive and negative witnesses for `BrjunoTree.IsValid` on `BrjunoTree`: a binary node of two
leaves is valid with leaf-weight `2`, whereas a unary internal node `[leaf]` is invalid. -/
theorem exists_and_exists_not_brjunoTree_isValid :
    (∃ t : BrjunoTree, t.IsValid ∧ 2 ≤ t.leafWeight) ∧ ∃ t : BrjunoTree, ¬ t.IsValid :=
  ⟨⟨.node [.leaf, .leaf], by simp, by simp⟩, ⟨.node [.leaf], by simp⟩⟩

end Dynamics

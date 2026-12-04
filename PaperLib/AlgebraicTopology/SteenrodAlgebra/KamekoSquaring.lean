module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.WoodHitTheorem

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Dyadic Exponent Matrices and Kameko's Squaring Isomorphism

This module develops Kameko's dyadic bit-matrix and row-weight (`τ`-sequence) calculus on
multivariate polynomial algebras `MvPolynomial σ (ZMod 2)`, proves the squarefree Steenrod square
expansion and Wood-assisted hitness of `x_S * (Sq^t Q)^2` at `|S| ≤ β(|S| + 2e)`, and constructs
Kameko's up-shift `ϕ` and down-shift squaring operator `Sq⁰_*` together with Kameko's squaring
isomorphism theorem when `steenrodBeta n = Fintype.card σ`.

## Main declarations

- `AlgebraicTopology.monomialBit`, `AlgebraicTopology.monomialTau`,
  `AlgebraicTopology.monomialSigma`, `AlgebraicTopology.natSeqLexLT`: dyadic bit entries, row
  weights, exponent profiles, and sequence lexicographic strict order.
- `AlgebraicTopology.mvSteenrodSq_prod_X_mem_span`,
  `AlgebraicTopology.sqfree_mul_sq_mvSteenrodSq_mem_mvHitSubmodule`: action of Steenrod squares on
  squarefree monomials and Wood-assisted hitness of `x_S * (Sq^t Q)^2` at `|S| ≤ β(|S| + 2e)`.
- `AlgebraicTopology.kamekoPhi`, `AlgebraicTopology.kamekoSqZeroBar`,
  `AlgebraicTopology.kamekoSqZeroStar`, `AlgebraicTopology.kamekoPhiIndecomposables`,
  `AlgebraicTopology.kamekoSqZeroStarEquiv`: Kameko's squaring operators and graded vector-space
  isomorphism at `steenrodBeta n = Fintype.card σ`.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Dyadic Bit Matrices, Row-Weight `τ`-Sequences, and Squarefree Steenrod Products -/

section DyadicSequencesAndSquarefree

private lemma finsupp_degree_eq_sum_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    d.degree = ∑ j : σ, d j := by
  rw [DFunLike.congr_fun Finsupp.degree_eq_weight_one d, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp

/-- The `(i, j)`-th dyadic bit entry `ε_{i,j}(d) ∈ {0, 1}` of an exponent tuple `d : σ →₀ ℕ`
(`0`-indexed in `i`, so `i` corresponds to `2 ^ i`). -/
def monomialBit {σ : Type*} (d : σ →₀ ℕ) (i : ℕ) (j : σ) : ℕ :=
  if (d j).testBit i then 1 else 0

/-- Definitional unfolding of `AlgebraicTopology.monomialBit`. -/
lemma monomialBit_def {σ : Type*} (d : σ →₀ ℕ) (i : ℕ) (j : σ) :
    monomialBit d i j = if (d j).testBit i then 1 else 0 := rfl

/-- The `i`-th row weight `τ_i(d) = ∑ j : σ, ε_{i,j}(d)` of a monomial `d : σ →₀ ℕ`. -/
def monomialTau {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (i : ℕ) : ℕ :=
  ∑ j : σ, monomialBit d i j

/-- Definitional unfolding of `AlgebraicTopology.monomialTau`. -/
lemma monomialTau_def {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (i : ℕ) :
    monomialTau d i = ∑ j : σ, monomialBit d i j := rfl

/-- The exponent profile `σ(d) : σ → ℕ` associated with `d : σ →₀ ℕ`. -/
def monomialSigma {σ : Type*} (d : σ →₀ ℕ) (j : σ) : ℕ := d j

/-- Definitional unfolding of `AlgebraicTopology.monomialSigma`. -/
lemma monomialSigma_def {σ : Type*} (d : σ →₀ ℕ) (j : σ) :
    monomialSigma d j = d j := rfl

/-- Strict lexicographic order on sequences `ℕ → ℕ`. -/
def natSeqLexLT (α β : ℕ → ℕ) : Prop :=
  ∃ i : ℕ, (∀ r < i, α r = β r) ∧ α i < β i

/-- Definitional unfolding of `AlgebraicTopology.natSeqLexLT`. -/
lemma natSeqLexLT_def (α β : ℕ → ℕ) :
    natSeqLexLT α β = (∃ i : ℕ, (∀ r < i, α r = β r) ∧ α i < β i) := rfl

/-- Zeroth dyadic bit entry equals `d j % 2`. -/
@[simp, grind =]
theorem monomialBit_zero_eq_mod_two {σ : Type*} (d : σ →₀ ℕ) (j : σ) :
    monomialBit d 0 j = d j % 2 := by
  rw [monomialBit_def, Nat.testBit_zero]
  rcases (by omega : d j % 2 = 0 ∨ d j % 2 = 1) with h | h <;> simp [h]

/-- Zeroth row weight `monomialTau d 0` coincides with `monomialOddWeight d`. -/
@[simp, grind =]
theorem monomialTau_zero_eq_oddWeight {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    monomialTau d 0 = monomialOddWeight d := by
  rw [monomialTau_def, monomialOddWeight_def, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun j _ ↦ monomialBit_zero_eq_mod_two d j

/-- Shifting the bit row index by `1` halves all exponents. -/
theorem monomialBit_succ {σ : Type*} (d : σ →₀ ℕ) (i : ℕ) (j : σ) :
    monomialBit d (i + 1) j = monomialBit (d.mapRange (· / 2) (by simp)) i j := by
  simp only [monomialBit_def, Finsupp.mapRange_apply, Nat.testBit_succ]
  rfl

/-- Shifting `monomialTau` by `1` equals `monomialTau` of the halved exponent tuple. -/
theorem monomialTau_succ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (i : ℕ) :
    monomialTau d (i + 1) = monomialTau (d.mapRange (· / 2) (by simp)) i := by
  simp only [monomialTau_def, monomialBit_succ]

/-- `monomialTau d i = 0` whenever every exponent `d j` is strictly less than `2 ^ i`. -/
theorem monomialTau_eq_zero_of_lt_two_pow {σ : Type*} [Fintype σ] {d : σ →₀ ℕ} {i : ℕ}
    (h : ∀ j : σ, d j < 2 ^ i) : monomialTau d i = 0 := by
  rw [monomialTau_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [monomialBit_def, Nat.testBit_lt_two_pow (h j)]
  simp

private lemma sum_two_pow_mul_testBit_ite :
    ∀ (S m : ℕ), m < 2 ^ S →
      (∑ i ∈ Finset.range S, 2 ^ i * (if m.testBit i then 1 else 0)) = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp
  | S + 1, m, hm => by
    rw [Finset.sum_range_succ']
    have h0 : 2 ^ 0 * (if m.testBit 0 then 1 else 0) = m % 2 := by
      rw [pow_zero, one_mul, Nat.testBit_zero]
      rcases (by omega : m % 2 = 0 ∨ m % 2 = 1) with h | h <;> simp [h]
    have htail : (∑ k ∈ Finset.range S, 2 ^ (k + 1) * (if m.testBit (k + 1) then 1 else 0)) =
        2 * (m / 2) := by
      calc
        (∑ k ∈ Finset.range S, 2 ^ (k + 1) * (if m.testBit (k + 1) then 1 else 0))
          = ∑ k ∈ Finset.range S, 2 * (2 ^ k * (if (m / 2).testBit k then 1 else 0)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Nat.testBit_succ]
            ring
        _ = 2 * ∑ k ∈ Finset.range S, 2 ^ k * (if (m / 2).testBit k then 1 else 0) := by
            rw [Finset.mul_sum]
        _ = 2 * (m / 2) := by
            rw [sum_two_pow_mul_testBit_ite S (m / 2) (by rw [pow_succ'] at hm; omega)]
    rw [h0, htail]
    omega

/-- Dyadic degree recovery: if `d j < 2 ^ S` for all `j : σ`, then
`∑ i ∈ range S, 2 ^ i * monomialTau d i = d.degree`. -/
theorem sum_two_pow_mul_monomialTau {σ : Type*} [Fintype σ] {d : σ →₀ ℕ} {S : ℕ}
    (hd : ∀ j : σ, d j < 2 ^ S) :
    ∑ i ∈ Finset.range S, 2 ^ i * monomialTau d i = d.degree := by
  calc
    (∑ i ∈ Finset.range S, 2 ^ i * monomialTau d i)
      = ∑ i ∈ Finset.range S, ∑ j : σ, 2 ^ i * monomialBit d i j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [monomialTau_def, Finset.mul_sum]
    _ = ∑ j : σ, ∑ i ∈ Finset.range S, 2 ^ i * (if (d j).testBit i then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j : σ, d j := Finset.sum_congr rfl fun j _ ↦ sum_two_pow_mul_testBit_ite S (d j) (hd j)
    _ = d.degree := (finsupp_degree_eq_sum_univ d).symm

/-- Irreflexivity of `natSeqLexLT`. -/
theorem natSeqLexLT_irrefl (α : ℕ → ℕ) : ¬ natSeqLexLT α α := by
  rintro ⟨i, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- Asymmetry of `natSeqLexLT`. -/
theorem natSeqLexLT_asymm {α β : ℕ → ℕ} (h1 : natSeqLexLT α β) (h2 : natSeqLexLT β α) : False := by
  rcases h1 with ⟨i, hi, hlti⟩
  rcases h2 with ⟨j, hj, hltj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have := hj i hij; omega
  · omega
  · have := hi j hji; omega

/-- Transitivity of `natSeqLexLT`. -/
theorem natSeqLexLT_trans {α β γ : ℕ → ℕ} (h1 : natSeqLexLT α β) (h2 : natSeqLexLT β γ) :
    natSeqLexLT α γ := by
  rcases h1 with ⟨i, hi, hlti⟩
  rcases h2 with ⟨j, hj, hltj⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, fun r hr ↦ (hi r hr).trans (hj r (Nat.lt_trans hr hij)), ?_⟩
    have := hj i hij
    omega
  · exact ⟨i, fun r hr ↦ (hi r hr).trans (hj r hr), Nat.lt_trans hlti hltj⟩
  · refine ⟨j, fun r hr ↦ (hi r (Nat.lt_trans hr hji)).trans (hj r hr), ?_⟩
    have := hi j hji
    omega

/-- Unfolding `natSeqLexLT` at index `0` vs shifted tail `i ↦ i + 1`. -/
theorem natSeqLexLT_zero_succ_iff {α β : ℕ → ℕ} :
    natSeqLexLT α β ↔
      α 0 < β 0 ∨ (α 0 = β 0 ∧ natSeqLexLT (fun i ↦ α (i + 1)) (fun i ↦ β (i + 1))) := by
  constructor
  · rintro ⟨i, hi, hlt⟩
    rcases i with _ | k
    · exact Or.inl hlt
    · refine Or.inr ⟨hi 0 (Nat.zero_lt_succ k), k, fun r hr ↦ hi (r + 1) (by omega), hlt⟩
  · rintro (h0 | ⟨h0, k, hk, hlt⟩)
    · exact ⟨0, fun r hr ↦ (Nat.not_lt_zero r hr).elim, h0⟩
    · refine ⟨k + 1, fun r hr ↦ ?_, hlt⟩
      rcases r with _ | r'
      · exact h0
      · exact hk r' (by omega)

/-- Trichotomy of `natSeqLexLT` on sequences vanishing from index `S` onward. -/
theorem natSeqLexLT_trichotomy_of_eventually_zero {α β : ℕ → ℕ} {S : ℕ}
    (hα : ∀ i ≥ S, α i = 0) (hβ : ∀ i ≥ S, β i = 0) :
    natSeqLexLT α β ∨ α = β ∨ natSeqLexLT β α := by
  induction S generalizing α β with
  | zero =>
    refine Or.inr (Or.inl (funext fun i ↦ ?_))
    rw [hα i (Nat.zero_le i), hβ i (Nat.zero_le i)]
  | succ S ih =>
    rcases lt_trichotomy (α 0) (β 0) with hlt | heq | hgt
    · exact Or.inl (natSeqLexLT_zero_succ_iff.mpr (Or.inl hlt))
    · rcases ih (α := fun i ↦ α (i + 1)) (β := fun i ↦ β (i + 1))
          (fun i hi ↦ hα (i + 1) (by omega)) (fun i hi ↦ hβ (i + 1) (by omega)) with
        h1 | hmid | h2
      · exact Or.inl (natSeqLexLT_zero_succ_iff.mpr (Or.inr ⟨heq, h1⟩))
      · refine Or.inr (Or.inl (funext fun i ↦ ?_))
        rcases i with _ | k
        · exact heq
        · exact congrFun hmid k
      · exact Or.inr (Or.inr (natSeqLexLT_zero_succ_iff.mpr (Or.inr ⟨heq.symm, h2⟩)))
    · exact Or.inr (Or.inr (natSeqLexLT_zero_succ_iff.mpr (Or.inl hgt)))

/-- Action of `mvSteenrodSq m` on a squarefree product `∏ j ∈ S, X j`: lands in the `(ZMod 2)`-span
of `(∏ j ∈ S \ B, X j) * (∏ j ∈ B, X j) ^ 2` over subsets `B ⊆ S` of cardinality `m`. -/
theorem mvSteenrodSq_prod_X_mem_span {σ : Type*} [DecidableEq σ] (S : Finset σ) (m : ℕ) :
    mvSteenrodSq m (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial σ (ZMod 2))) ∈
      Submodule.span (ZMod 2)
        {P : MvPolynomial σ (ZMod 2) | ∃ B : Finset σ, B ⊆ S ∧ B.card = m ∧
          P = (∏ j ∈ S \ B, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) ^ 2} := by
  induction S using Finset.induction_on generalizing m with
  | empty =>
    rw [Finset.prod_empty, mvSteenrodSq_one]
    rcases m with _ | m'
    · rw [ite_eq_left rfl]
      exact Submodule.subset_span ⟨∅, Finset.Subset.rfl, Finset.card_empty, by simp⟩
    · rw [ite_eq_right (Nat.succ_ne_zero m')]
      exact Submodule.zero_mem _
  | @insert j₀ S' hj₀ ih =>
    rw [Finset.prod_insert hj₀, mvSteenrodSq_mul]
    refine Submodule.sum_mem _ fun q hq ↦ ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [mvSteenrodSq_X]
    by_cases hq0 : q = 0
    · subst hq0
      rw [ite_eq_left rfl, Nat.sub_zero]
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) (ih m)
      rintro _ ⟨B, hBS', hBcard, rfl⟩
      have hj₀B : j₀ ∉ B := fun h ↦ hj₀ (hBS' h)
      have hsdiff : insert j₀ S' \ B = insert j₀ (S' \ B) :=
        Finset.insert_sdiff_of_notMem S' hj₀B
      refine Submodule.subset_span ⟨B, Finset.Subset.trans hBS' (Finset.subset_insert j₀ S'),
        hBcard, ?_⟩
      rw [hsdiff, Finset.prod_insert (fun h ↦ hj₀ (Finset.sdiff_subset h)), mul_assoc]
    · rw [ite_eq_right hq0]
      by_cases hq1 : q = 1
      · subst hq1
        rw [ite_eq_left rfl]
        have hm1 : 1 ≤ m := hqm
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx) (ih (m - 1))
        rintro _ ⟨B, hBS', hBcard, rfl⟩
        have hj₀B : j₀ ∉ B := fun h ↦ hj₀ (hBS' h)
        have hsdiff : insert j₀ S' \ insert j₀ B = S' \ B := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxS', hxB⟩
            · exact (hxB (Or.inl rfl)).elim
            · exact ⟨hxS', fun h ↦ hxB (Or.inr h)⟩
          · rintro ⟨hxS', hxB⟩
            refine ⟨Or.inr hxS', ?_⟩
            rintro (rfl | h)
            · exact hj₀ hxS'
            · exact hxB h
        refine Submodule.subset_span ⟨insert j₀ B, Finset.insert_subset_insert j₀ hBS',
          by rw [Finset.card_insert_of_notMem hj₀B, hBcard]; omega, ?_⟩
        rw [hsdiff, Finset.prod_insert hj₀B, mul_pow]
        ring
      · rw [ite_eq_right hq1, zero_mul]
        exact Submodule.zero_mem _

private lemma prod_X_mem_homogeneousSubmodule {σ : Type*} (S : Finset σ) :
    (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial σ (ZMod 2))) ∈
      MvPolynomial.homogeneousSubmodule σ (ZMod 2) S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty]
    exact (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one σ _)
  | @insert j₀ S' hj₀ ih =>
    rw [Finset.prod_insert hj₀, Finset.card_insert_of_notMem hj₀,
      MvPolynomial.mem_homogeneousSubmodule]
    have hX := MvPolynomial.isHomogeneous_X (ZMod 2) j₀
    have hS' := (MvPolynomial.mem_homogeneousSubmodule S'.card _).mp ih
    simpa only [Nat.add_comm 1 S'.card] using hX.mul hS'

/-- If `S : Finset σ` satisfies `S.card ≤ steenrodBeta (S.card + 2 * e)`, `1 ≤ t ≤ e`, and
`Q ∈ homogeneousSubmodule σ (ZMod 2) (e - t)`, then `(∏ j ∈ S, X j) * (mvSteenrodSq t Q) ^ 2`
belongs to `mvHitSubmodule σ`. -/
theorem sqfree_mul_sq_mvSteenrodSq_mem_mvHitSubmodule {σ : Type*} (S : Finset σ) {e t : ℕ}
    (hbeta : S.card ≤ steenrodBeta (S.card + 2 * e)) (ht1 : 1 ≤ t) (hte : t ≤ e)
    {Q : MvPolynomial σ (ZMod 2)}
    (hQ : Q ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) (e - t)) :
    (∏ j ∈ S, MvPolynomial.X j) * (mvSteenrodSq t Q) ^ 2 ∈ mvHitSubmodule σ := by
  classical
  have hHitTotal : mvSteenrodSq (2 * t) ((∏ j ∈ S, MvPolynomial.X j) * Q ^ 2) ∈
      mvHitSubmodule σ := mvSteenrodSq_mem_mvHitSubmodule (by omega) _
  rw [mvSteenrodSq_mul, Finset.sum_range_succ', Nat.sub_zero, mvSteenrodSq_zero_apply,
    mvSteenrodSq_two_mul_sq] at hHitTotal
  have hTailHit : (∑ k ∈ Finset.range (2 * t),
      mvSteenrodSq (k + 1) (∏ j ∈ S, MvPolynomial.X j) *
        mvSteenrodSq (2 * t - (k + 1)) (Q ^ 2)) ∈ mvHitSubmodule σ := by
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hk_lt : k < 2 * t := Finset.mem_range.mp hk
    by_cases hodd : (k + 1) % 2 = 0
    · obtain ⟨a, ha⟩ : ∃ a, k + 1 = 2 * a := ⟨(k + 1) / 2, by omega⟩
      have ha1 : 1 ≤ a := by omega
      have hat : a ≤ t := by omega
      have hsub : 2 * t - 2 * a = 2 * (t - a) := by omega
      rw [ha, hsub, mvSteenrodSq_two_mul_sq]
      let W := mvSteenrodSq (t - a) Q
      have hWhom : W ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) (e - a) := by
        simpa only [(by omega : e - t + (t - a) = e - a)] using
          mvSteenrodSq_mem_homogeneousSubmodule (t - a) hQ
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
        (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx)
        (mvSteenrodSq_prod_X_mem_span S (2 * a))
      rintro _ ⟨B, hBS, hBcard, rfl⟩
      have hrew : ((∏ j ∈ S \ B, MvPolynomial.X j) * (∏ j ∈ B, MvPolynomial.X j) ^ 2) * W ^ 2 =
          (∏ j ∈ S \ B, MvPolynomial.X j) * ((∏ j ∈ B, MvPolynomial.X j) * W) ^ 2 := by ring
      rw [hrew]
      have hBS_le : 2 * a ≤ S.card := hBcard ▸ Finset.card_le_card hBS
      have hUcard : (S \ B).card = S.card - 2 * a := by
        rw [Finset.card_sdiff_of_subset hBS, hBcard]
      have hUhom : (∏ j ∈ S \ B, (MvPolynomial.X j : MvPolynomial σ (ZMod 2))) ∈
          MvPolynomial.homogeneousSubmodule σ (ZMod 2) (S.card - 2 * a) :=
        hUcard ▸ prod_X_mem_homogeneousSubmodule (S \ B)
      have hVhom : (∏ j ∈ B, MvPolynomial.X j) * W ∈
          MvPolynomial.homogeneousSubmodule σ (ZMod 2) (e + a) := by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hBhom := (MvPolynomial.mem_homogeneousSubmodule (2 * a) _).mp
          (hBcard ▸ prod_X_mem_homogeneousSubmodule B)
        have hW' := (MvPolynomial.mem_homogeneousSubmodule (e - a) _).mp hWhom
        simpa only [(by omega : 2 * a + (e - a) = e + a)] using hBhom.mul hW'
      have hlt_beta : S.card - 2 * a < steenrodBeta (S.card + 2 * e) := by omega
      rw [lt_steenrodBeta_iff] at hlt_beta
      have h2 : S.card + 2 * e + (S.card - 2 * a) = 2 * ((S.card - 2 * a) + (e + a)) := by
        omega
      rw [h2, Nat.popcount_two_mul] at hlt_beta
      exact wood_mul_sq_mem_mvHitSubmodule hUhom hVhom hlt_beta
    · rw [mvSteenrodSq_sq, ite_eq_right (by omega), mul_zero]
      exact Submodule.zero_mem _
  have hDiff := Submodule.sub_mem _ hHitTotal hTailHit
  rwa [add_comm, add_sub_cancel_right] at hDiff

end DyadicSequencesAndSquarefree

/-! ### Part 2: Kameko's Squaring Operators `ϕ`, `Sq⁰_*`, and Isomorphism Theorem -/

section KamekoSquaringIsomorphism

/-- Kameko's `(ZMod 2)`-linear up-shift operator `ϕ(P) = (∏ j : σ, X j) * P ^ 2`. -/
noncomputable def kamekoPhi (σ : Type*) [Fintype σ] :
    MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2) where
  toFun P := (∏ j : σ, MvPolynomial.X j) * P ^ 2
  map_add' P Q := by rw [CharTwo.add_sq, mul_add]
  map_smul' r P := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) r with rfl | rfl <;> simp

/-- Definitional unfolding of `AlgebraicTopology.kamekoPhi` on polynomials. -/
lemma kamekoPhi_def (σ : Type*) [Fintype σ] (P : MvPolynomial σ (ZMod 2)) :
    kamekoPhi σ P = (∏ j : σ, MvPolynomial.X j) * P ^ 2 := rfl

/-- Kameko's `(ZMod 2)`-linear lifted squaring operator `Sq⁰_*` on `MvPolynomial σ (ZMod 2)`,
sending `monomial d 1 ↦ monomial ⌊d / 2⌋ 1` if every `d j` is odd and `0` otherwise. -/
noncomputable def kamekoSqZeroBar (σ : Type*) [Fintype σ] :
    MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2) :=
  mvLiftMonomial fun d ↦
    if ∀ j : σ, d j % 2 = 1 then
      MvPolynomial.monomial (d.mapRange (· / 2) (by simp)) 1
    else 0

/-- Definitional unfolding of `AlgebraicTopology.kamekoSqZeroBar`. -/
lemma kamekoSqZeroBar_def (σ : Type*) [Fintype σ] :
    kamekoSqZeroBar σ =
      mvLiftMonomial fun d ↦
        if ∀ j : σ, d j % 2 = 1 then
          MvPolynomial.monomial (d.mapRange (· / 2) (by simp)) 1
        else 0 := rfl

/-- Action of `kamekoPhi σ` on a monomial `monomial d c`. -/
theorem kamekoPhi_monomial {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) (c : ZMod 2) :
    kamekoPhi σ (MvPolynomial.monomial d c) =
      MvPolynomial.monomial ((∑ j : σ, Finsupp.single j 1) + (d + d)) c := by
  classical
  have hprod : (∏ j : σ, (MvPolynomial.X j : MvPolynomial σ (ZMod 2))) =
      MvPolynomial.monomial (∑ j : σ, Finsupp.single j 1) 1 := by
    refine Finset.induction_on Finset.univ (by simp) fun j s hj ih ↦ ?_
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hc : c * c = c := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c with rfl | rfl <;> rfl
  rw [kamekoPhi_def, hprod, sq, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, hc]

/-- `kamekoSqZeroBar σ` is a left inverse to `kamekoPhi σ`. -/
@[simp, grind =]
theorem kamekoSqZeroBar_kamekoPhi {σ : Type*} [Fintype σ] (P : MvPolynomial σ (ZMod 2)) :
    kamekoSqZeroBar σ (kamekoPhi σ P) = P := by
  classical
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let e : σ →₀ ℕ := (∑ j : σ, Finsupp.single j 1) + (d + d)
  have he : ∀ j : σ, e j = 2 * d j + 1 := fun j ↦ by
    simp only [e, Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    omega
  have hodd : ∀ j : σ, e j % 2 = 1 := fun j ↦ by rw [he j]; omega
  have hhalf : e.mapRange (· / 2) (by simp) = d := by
    ext j
    simp only [Finsupp.mapRange_apply, he j]
    omega
  rw [kamekoPhi_monomial, show (∑ j : σ, Finsupp.single j 1) + (d + d) = e from rfl,
    kamekoSqZeroBar_def, mvLiftMonomial_monomial, ite_eq_left hodd, hhalf,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma choose_even_odd_zmod_two (b c : ℕ) :
    ((2 * b).choose (2 * c + 1) : ZMod 2) = 0 := by
  by_cases hlt : 2 * b < 2 * c + 1
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  · have hnot_odd : ¬ Odd ((2 * b).choose (2 * c + 1)) := by
      intro hodd
      have hsplit : 2 * b = (2 * b - (2 * c + 1)) + (2 * c + 1) := by omega
      have hsymm : (2 * b).choose (2 * c + 1) =
          ((2 * b - (2 * c + 1)) + (2 * c + 1)).choose (2 * b - (2 * c + 1)) := by
        conv_lhs => rw [hsplit, ← Nat.choose_symm_add]
      rw [hsymm, Nat.odd_choose_add_iff_land_eq_zero] at hodd
      have htb := congrArg (fun x : ℕ ↦ x.testBit 0) hodd
      rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero] at htb
      have hrem1 : (2 * b - (2 * c + 1)) % 2 = 1 := by omega
      have hrem2 : (2 * c + 1) % 2 = 1 := by omega
      simp [hrem1, hrem2] at htb
    rw [Nat.not_odd_iff_even] at hnot_odd
    obtain ⟨k, hk⟩ := hnot_odd
    rw [hk, Nat.cast_add]
    exact CharTwo.add_self_eq_zero _

private lemma choose_odd_even_zmod_two (b c : ℕ) :
    ((2 * b + 1).choose (2 * c) : ZMod 2) = (b.choose c : ZMod 2) := by
  by_cases hlt : b < c
  · rw [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : 2 * b + 1 < 2 * c)]
  · have hiff : Odd ((2 * b + 1).choose (2 * c)) ↔ Odd (b.choose c) := by
      have hs1 : (2 * b + 1).choose (2 * c) =
          ((2 * (b - c) + 1) + 2 * c).choose (2 * (b - c) + 1) := by
        have hEq : 2 * b + 1 = (2 * (b - c) + 1) + 2 * c := by omega
        conv_lhs => rw [hEq, ← Nat.choose_symm_add]
      have hs2 : b.choose c = ((b - c) + c).choose (b - c) := by
        have hEq : b = (b - c) + c := by omega
        conv_lhs => rw [hEq, ← Nat.choose_symm_add]
      rw [hs1, hs2, Nat.odd_choose_add_iff_land_eq_zero, Nat.odd_choose_add_iff_land_eq_zero,
        Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq]
      constructor
      · intro h i
        have hi := h (i + 1)
        rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_succ, Nat.testBit_succ,
          show (2 * (b - c) + 1) / 2 = b - c by omega,
          show (2 * c) / 2 = c by omega] at hi
        rw [Nat.testBit_and, Nat.zero_testBit]
        exact hi
      · intro h i
        rw [Nat.testBit_and, Nat.zero_testBit]
        rcases i with _ | i'
        · simp [Nat.testBit_zero]
        · have hi' := h i'
          rw [Nat.testBit_and, Nat.zero_testBit] at hi'
          simpa only [Nat.testBit_succ, show (2 * (b - c) + 1) / 2 = b - c by omega,
            show (2 * c) / 2 = c by omega] using hi'
    have hzmod : ∀ n : ℕ, (n : ZMod 2) = if Odd n then 1 else 0 := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [ite_eq_right (Nat.not_odd_iff_even.mpr ⟨k, rfl⟩), Nat.cast_add,
          CharTwo.add_self_eq_zero]
      · rw [ite_eq_left ⟨k, rfl⟩, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2,
          zero_mul, zero_add, Nat.cast_one]
    rw [hzmod, hzmod]
    by_cases ho : Odd (b.choose c)
    · rw [ite_eq_left (hiff.mpr ho), ite_eq_left ho]
    · rw [ite_eq_right (mt hiff.mp ho), ite_eq_right ho]

private lemma sum_range_two_mul_add_one_even {M : Type*} [AddCommMonoid M]
    (t : ℕ) (g : ℕ → M) (hodd : ∀ c < t, g (2 * c + 1) = 0) :
    (∑ q ∈ Finset.range (2 * t + 1), g q) = ∑ c ∈ Finset.range (t + 1), g (2 * c) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hlen : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by omega
    rw [hlen, Finset.sum_range_succ _ (2 * t + 1 + 1), Finset.sum_range_succ _ (2 * t + 1),
      ih (fun c hc ↦ hodd c (by omega)), hodd t (by omega), add_zero,
      Finset.sum_range_succ _ (t + 1), show 2 * t + 1 + 1 = 2 * (t + 1) by omega]

private noncomputable def kamekoBarOn {σ : Type*} (s : Finset σ) :
    MvPolynomial σ (ZMod 2) →ₗ[ZMod 2] MvPolynomial σ (ZMod 2) :=
  mvLiftMonomial fun e ↦
    @ite _ ((∀ i ∈ s, e i % 2 = 1) ∧ (∀ i ∉ s, e i = 0)) (Classical.propDecidable _)
      (MvPolynomial.monomial (e.mapRange (· / 2) (by simp)) 1) 0

private lemma kamekoBarOn_insert_X_pow_mul {σ : Type*} [DecidableEq σ] {j₀ : σ} {s' : Finset σ}
    (hj₀ : j₀ ∉ s') (r : ℕ) {Q : MvPolynomial σ (ZMod 2)}
    (hQsupp : ∀ e ∈ Q.support, ∀ i ∉ s', e i = 0) :
    kamekoBarOn (insert j₀ s') ((MvPolynomial.X j₀ : MvPolynomial σ (ZMod 2)) ^ r * Q) =
      if r % 2 = 1 then MvPolynomial.X j₀ ^ (r / 2) * kamekoBarOn s' Q else 0 := by
  conv_lhs => enter [2, 2]; rw [← MvPolynomial.support_sum_monomial_coeff Q]
  conv_rhs => enter [2, 2, 2]; rw [← MvPolynomial.support_sum_monomial_coeff Q]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  by_cases hr : r % 2 = 1
  · rw [ite_eq_left hr]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hej₀ : e j₀ = 0 := hQsupp e he j₀ hj₀
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, kamekoBarOn, kamekoBarOn,
      mvLiftMonomial_monomial, mvLiftMonomial_monomial]
    have hcond_iff : ((∀ i ∈ insert j₀ s', (Finsupp.single j₀ r + e) i % 2 = 1) ∧
        (∀ i ∉ insert j₀ s', (Finsupp.single j₀ r + e) i = 0)) ↔
        ((∀ i ∈ s', e i % 2 = 1) ∧ (∀ i ∉ s', e i = 0)) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · have hij : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hi)
          have := h1 i (Finset.mem_insert_of_mem hi)
          simpa [Finsupp.single_apply, hij.symm] using this
        · by_cases hij : i = j₀
          · exact hij ▸ hej₀
          · have := h2 i (by simp [Finset.mem_insert, hij, hi])
            simpa [Finsupp.single_apply, Ne.symm hij] using this
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hi'
          · simpa [hej₀] using hr
          · have hij : i ≠ j₀ := fun h ↦ hj₀ (h ▸ hi')
            simpa [Finsupp.single_apply, hij.symm] using h1 i hi'
        · rw [Finset.mem_insert, not_or] at hi
          simpa [Finsupp.single_apply, Ne.symm hi.1] using h2 i hi.2
    by_cases hc : (∀ i ∈ s', e i % 2 = 1) ∧ (∀ i ∉ s', e i = 0)
    · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, MvPolynomial.smul_monomial,
        MvPolynomial.smul_monomial, MvPolynomial.monomial_mul_monomial, smul_eq_mul, mul_one,
        one_mul]
      have hmap : (Finsupp.single j₀ r + e).mapRange (· / 2) (by simp) =
          Finsupp.single j₀ (r / 2) + e.mapRange (· / 2) (by simp) := by
        ext i
        simp only [Finsupp.mapRange_apply, Finsupp.add_apply, Finsupp.single_apply]
        by_cases hij : i = j₀
        · subst hij; simp [hej₀]
        · simp [Ne.symm hij]
      rw [hmap]
    · rw [ite_eq_right (mt hcond_iff.mp hc), ite_eq_right hc, smul_zero, mul_zero]
  · rw [ite_eq_right hr]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have hej₀ : e j₀ = 0 := hQsupp e he j₀ hj₀
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      kamekoBarOn, mvLiftMonomial_monomial, ite_eq_right, smul_zero]
    rintro ⟨h1, _⟩
    have h1j := h1 j₀ (Finset.mem_insert_self j₀ s')
    rw [Finsupp.add_apply, Finsupp.single_eq_same, hej₀, add_zero] at h1j
    exact hr h1j

private lemma mvSteenrodSq_supp_subset {σ : Type*} (s : Finset σ) (d : σ →₀ ℕ) :
    ∀ a : ℕ, ∀ e ∈
      (mvSteenrodSq a (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i)).support,
      ∀ k ∉ s, e k = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a e he k _
    rw [Finset.prod_empty, mvSteenrodSq_one] at he
    split_ifs at he with ha0
    · rw [MvPolynomial.mem_support_iff] at he
      by_cases he0 : e = 0
      · subst he0; rfl
      · exfalso; exact he (by rw [MvPolynomial.coeff_one, ite_eq_right (Ne.symm he0)])
    · simp at he
  | @insert j₀ s' hj₀ ih =>
    intro a e he k hk
    rw [Finset.mem_insert, not_or] at hk
    rw [Finset.prod_insert hj₀, mvSteenrodSq_mul] at he
    obtain ⟨q, _, heq⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum he)
    rw [mvSteenrodSq_X_pow, smul_mul_assoc] at heq
    let R := mvSteenrodSq (a - q) (∏ i ∈ s', MvPolynomial.X i ^ d i)
    change e ∈ (((d j₀).choose q : ZMod 2) • (MvPolynomial.X j₀ ^ (d j₀ + q) * R)).support at heq
    have heq' : e ∈ (MvPolynomial.X j₀ ^ (d j₀ + q) * R).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul] at heq
      rw [MvPolynomial.mem_support_iff]
      exact fun h0 ↦ heq (by rw [h0, smul_zero])
    rw [← MvPolynomial.support_sum_monomial_coeff R, Finset.mul_sum] at heq'
    obtain ⟨e', he', hee'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum heq')
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul] at hee'
    have he_eq : e = Finsupp.single j₀ (d j₀ + q) + e' := by
      by_contra hne
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
        at hee'
      exact hee' rfl
    rw [he_eq, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hk.1), zero_add]
    exact ih (a - q) e' he' k hk.2

private lemma kamekoBarOn_mvSteenrodSq_prod {σ : Type*} (s : Finset σ)
    (d : σ →₀ ℕ) :
    (∀ t : ℕ,
      kamekoBarOn s
        (mvSteenrodSq (2 * t + 1)
          (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i)) = 0) ∧
    (∀ t : ℕ,
      kamekoBarOn s
        (mvSteenrodSq (2 * t)
          (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i)) =
        mvSteenrodSq t
          (kamekoBarOn s (∏ i ∈ s, MvPolynomial.X i ^ d i))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbar1 : kamekoBarOn (∅ : Finset σ) (1 : MvPolynomial σ (ZMod 2)) = 1 := by
      have h1 : MvPolynomial.monomial (0 : σ →₀ ℕ) (1 : ZMod 2) = 1 :=
        (congr_fun MvPolynomial.monomial_zero' (1 : ZMod 2)).trans (map_one MvPolynomial.C)
      have h0 : (0 : σ →₀ ℕ).mapRange (· / 2) (by simp) = 0 := by ext; simp
      rw [← h1, kamekoBarOn, mvLiftMonomial_monomial, ite_eq_left (by simp),
        MvPolynomial.smul_monomial, smul_eq_mul, mul_one, h0]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Finset.prod_empty, mvSteenrodSq_one, ite_eq_right (by omega), map_zero]
    · rw [Finset.prod_empty, hbar1, mvSteenrodSq_one, mvSteenrodSq_one]
      rcases t with _ | t'
      · simp [hbar1]
      · simp
  | @insert j₀ s' hj₀ ih =>
    rcases ih with ⟨ihOdd, ihEven⟩
    let P' : MvPolynomial σ (ZMod 2) := ∏ i ∈ s', MvPolynomial.X i ^ d i
    have hP'supp : ∀ e ∈ P'.support, ∀ k ∉ s', e k = 0 := by
      simpa only [mvSteenrodSq_zero_apply] using mvSteenrodSq_supp_subset s' d 0
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · rw [Finset.prod_insert hj₀, mvSteenrodSq_mul, map_sum]
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hqt : q ≤ 2 * t + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [mvSteenrodSq_X_pow, smul_mul_assoc, map_smul,
        kamekoBarOn_insert_X_pow_mul hj₀ (d j₀ + q)
          (mvSteenrodSq_supp_subset s' d (2 * t + 1 - q))]
      by_cases hpar : (d j₀ + q) % 2 = 1
      · rw [ite_eq_left hpar]
        rcases Nat.even_or_odd (d j₀) with ⟨b, hb⟩ | ⟨b, hb⟩
        · obtain ⟨c, rfl⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
          have hb2 : d j₀ = 2 * b := by omega
          rw [hb2, choose_even_odd_zmod_two, zero_smul]
        · obtain ⟨c, rfl⟩ : ∃ c, q = 2 * c := ⟨q / 2, by omega⟩
          have hsub : 2 * t + 1 - 2 * c = 2 * (t - c) + 1 := by omega
          rw [hsub, ihOdd (t - c), mul_zero, smul_zero]
      · rw [ite_eq_right hpar, smul_zero]
    · rw [Finset.prod_insert hj₀, kamekoBarOn_insert_X_pow_mul hj₀ (d j₀) hP'supp,
        mvSteenrodSq_mul, map_sum]
      by_cases hdj : d j₀ % 2 = 1
      · rw [ite_eq_left hdj]
        obtain ⟨b, hb⟩ : ∃ b, d j₀ = 2 * b + 1 := ⟨d j₀ / 2, by omega⟩
        have hbdiv : d j₀ / 2 = b := by omega
        rw [hbdiv, mvSteenrodSq_mul]
        rw [sum_range_two_mul_add_one_even t _ (fun c _ ↦ by
          rw [mvSteenrodSq_X_pow, smul_mul_assoc, map_smul,
            kamekoBarOn_insert_X_pow_mul hj₀ (d j₀ + (2 * c + 1))
              (mvSteenrodSq_supp_subset s' d (2 * t - (2 * c + 1))),
            ite_eq_right (by omega), smul_zero])]
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hct : c ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        rw [mvSteenrodSq_X_pow, mvSteenrodSq_X_pow, smul_mul_assoc, smul_mul_assoc, map_smul,
          kamekoBarOn_insert_X_pow_mul hj₀ (d j₀ + 2 * c)
            (mvSteenrodSq_supp_subset s' d (2 * t - 2 * c)),
          ite_eq_left (by omega), hb, choose_odd_even_zmod_two,
          show (2 * b + 1 + 2 * c) / 2 = b + c by omega,
          show 2 * t - 2 * c = 2 * (t - c) by omega, ihEven (t - c)]
      · rw [ite_eq_right hdj, map_zero]
        obtain ⟨b, hb⟩ : ∃ b, d j₀ = 2 * b := ⟨d j₀ / 2, by omega⟩
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        rw [mvSteenrodSq_X_pow, smul_mul_assoc, map_smul,
          kamekoBarOn_insert_X_pow_mul hj₀ (d j₀ + q)
            (mvSteenrodSq_supp_subset s' d (2 * t - q))]
        by_cases hpar : (d j₀ + q) % 2 = 1
        · obtain ⟨c, rfl⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
          rw [ite_eq_left hpar, hb, choose_even_odd_zmod_two, zero_smul]
        · rw [ite_eq_right hpar, smul_zero]

private lemma kamekoBarOn_univ_eq {σ : Type*} [Fintype σ] :
    kamekoBarOn (Finset.univ : Finset σ) = kamekoSqZeroBar σ := by
  refine LinearMap.ext fun P ↦ ?_
  rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp [kamekoBarOn, kamekoSqZeroBar_def]

private lemma monomial_one_eq_prod_univ {σ : Type*} [Fintype σ] (d : σ →₀ ℕ) :
    MvPolynomial.monomial d (1 : ZMod 2) =
      ∏ i : σ, (MvPolynomial.X i : MvPolynomial σ (ZMod 2)) ^ d i := by
  classical
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- `kamekoSqZeroBar σ` annihilates every odd Steenrod square `mvSteenrodSq (2 * t + 1) P`. -/
@[simp, grind =]
theorem kamekoSqZeroBar_mvSteenrodSq_odd {σ : Type*} [Fintype σ] (t : ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    kamekoSqZeroBar σ (mvSteenrodSq (2 * t + 1) P) = 0 := by
  classical
  rw [← kamekoBarOn_univ_eq, ← MvPolynomial.support_sum_monomial_coeff P, map_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hsmul : MvPolynomial.monomial d (P.coeff d) =
      P.coeff d • MvPolynomial.monomial d (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul, monomial_one_eq_prod_univ,
    (kamekoBarOn_mvSteenrodSq_prod Finset.univ d).1 t, smul_zero]

/-- `kamekoSqZeroBar σ` commutes with the halving of even Steenrod squares:
`kamekoSqZeroBar σ (mvSteenrodSq (2 * t) P) = mvSteenrodSq t (kamekoSqZeroBar σ P)`. -/
@[simp, grind =]
theorem kamekoSqZeroBar_mvSteenrodSq_even {σ : Type*} [Fintype σ] (t : ℕ)
    (P : MvPolynomial σ (ZMod 2)) :
    kamekoSqZeroBar σ (mvSteenrodSq (2 * t) P) = mvSteenrodSq t (kamekoSqZeroBar σ P) := by
  classical
  rw [← kamekoBarOn_univ_eq]
  conv_lhs => enter [2, 2]; rw [← MvPolynomial.support_sum_monomial_coeff P]
  conv_rhs => enter [2, 2]; rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hsmul : MvPolynomial.monomial d (P.coeff d) =
      P.coeff d • MvPolynomial.monomial d (1 : ZMod 2) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul, map_smul, map_smul, map_smul, monomial_one_eq_prod_univ,
    (kamekoBarOn_mvSteenrodSq_prod Finset.univ d).2 t]

/-- `kamekoSqZeroBar σ` maps `mvHitSubmodule σ` into itself. -/
theorem kamekoSqZeroBar_mem_mvHitSubmodule {σ : Type*} [Fintype σ]
    {P : MvPolynomial σ (ZMod 2)} (hP : P ∈ mvHitSubmodule σ) :
    kamekoSqZeroBar σ P ∈ mvHitSubmodule σ := by
  have hle : mvHitSubmodule σ ≤ (mvHitSubmodule σ).comap (kamekoSqZeroBar σ) := by
    rw [mvHitSubmodule_def, iSup_le_iff]
    rintro ⟨a, ha⟩ _ ⟨Q, rfl⟩
    change kamekoSqZeroBar σ (mvSteenrodSq a Q) ∈ mvHitSubmodule σ
    rcases Nat.even_or_odd a with ⟨t, ht⟩ | ⟨t, rfl⟩
    · have ha2 : a = 2 * t := by omega
      rw [ha2, kamekoSqZeroBar_mvSteenrodSq_even]
      exact mvSteenrodSq_mem_mvHitSubmodule (by omega) _
    · rw [kamekoSqZeroBar_mvSteenrodSq_odd]
      exact Submodule.zero_mem _
  exact hle hP

/-- When `Fintype.card σ ≤ n` and `Even (n - Fintype.card σ)`, `kamekoSqZeroBar σ` maps
degree-`n` homogeneous polynomials into degree-`((n - Fintype.card σ) / 2)` homogeneous
polynomials. -/
theorem kamekoSqZeroBar_mem_homogeneousSubmodule {σ : Type*} [Fintype σ] {n : ℕ}
    (hcard : Fintype.card σ ≤ n) (heven : Even (n - Fintype.card σ))
    {P : MvPolynomial σ (ZMod 2)} (hP : P ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) n) :
    kamekoSqZeroBar σ P ∈
      MvPolynomial.homogeneousSubmodule σ (ZMod 2) ((n - Fintype.card σ) / 2) := by
  have hPhom := (MvPolynomial.mem_homogeneousSubmodule n P).mp hP
  rw [← MvPolynomial.support_sum_monomial_coeff P, map_sum]
  refine Submodule.sum_mem _ fun d hd ↦ ?_
  have hd_deg : d.degree = n :=
    (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans
      (hPhom (MvPolynomial.mem_support_iff.mp hd))
  rw [kamekoSqZeroBar_def, mvLiftMonomial_monomial]
  split_ifs with hodd
  · refine Submodule.smul_mem _ (P.coeff d)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_monomial _ ?_))
    rw [finsupp_degree_eq_sum_univ]
    have hsum : ∑ j : σ, d j = 2 * (∑ j : σ, d j / 2) + Fintype.card σ := by
      calc
        ∑ j : σ, d j = ∑ j : σ, (2 * (d j / 2) + 1) :=
          Finset.sum_congr rfl fun j _ ↦ by have := hodd j; omega
        _ = 2 * (∑ j : σ, d j / 2) + Fintype.card σ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
    rw [finsupp_degree_eq_sum_univ] at hd_deg
    obtain ⟨m, hm⟩ := heven
    have hhalf_sum : (∑ j : σ, (d.mapRange (· / 2) (by simp)) j) = ∑ j : σ, d j / 2 :=
      Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hhalf_sum]
    omega
  · rw [smul_zero]
    exact Submodule.zero_mem _

/-- `kamekoPhi σ` maps degree-`m` homogeneous polynomials into degree-`(Fintype.card σ + 2 * m)`
homogeneous polynomials. -/
theorem kamekoPhi_mem_homogeneousSubmodule {σ : Type*} [Fintype σ] {m : ℕ}
    {P : MvPolynomial σ (ZMod 2)} (hP : P ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) m) :
    kamekoPhi σ P ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) (Fintype.card σ + 2 * m) := by
  rw [kamekoPhi_def, MvPolynomial.mem_homogeneousSubmodule]
  have hU := (MvPolynomial.mem_homogeneousSubmodule (Fintype.card σ) _).mp
    (by simpa using prod_X_mem_homogeneousSubmodule (Finset.univ : Finset σ))
  have hPsq := ((MvPolynomial.mem_homogeneousSubmodule m P).mp hP).pow 2
  simpa only [mul_comm m 2] using hU.mul hPsq

/-- When `Fintype.card σ ≤ steenrodBeta (Fintype.card σ + 2 * e)`, `kamekoPhi σ` maps homogeneous
hit polynomials of degree `e` into `mvHitSubmodule σ`. -/
theorem kamekoPhi_mem_mvHitSubmodule_of_card_le_steenrodBeta {σ : Type*} [Fintype σ] {e : ℕ}
    (hbeta : Fintype.card σ ≤ steenrodBeta (Fintype.card σ + 2 * e))
    {P : MvPolynomial σ (ZMod 2)} (hPhom : P ∈ MvPolynomial.homogeneousSubmodule σ (ZMod 2) e)
    (hPhit : P ∈ mvHitSubmodule σ) :
    kamekoPhi σ P ∈ mvHitSubmodule σ := by
  obtain ⟨Z, hZhom, rfl⟩ := (mem_mvHitSubmodule_homogeneous_iff_sum_Icc hPhom).mp hPhit
  rw [map_sum]
  refine Submodule.sum_mem _ fun t ht ↦ ?_
  obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
  rw [kamekoPhi_def]
  exact sqfree_mul_sq_mvSteenrodSq_mem_mvHitSubmodule Finset.univ
    (by simpa using hbeta) ht1 (by omega) (hZhom t ht)

/-- Kameko's graded squaring map `Sq⁰_* : Q^{\mathrm{hit}}_{σ,n} → Q^{\mathrm{hit}}_{σ,(n-k)/2}`
defined whenever `Fintype.card σ ≤ n` and `Even (n - Fintype.card σ)`. -/
noncomputable def kamekoSqZeroStar (σ : Type*) [Fintype σ] (n : ℕ)
    (hcard : Fintype.card σ ≤ n) (heven : Even (n - Fintype.card σ)) :
    MvHitIndecomposables σ n →ₗ[ZMod 2]
      MvHitIndecomposables σ ((n - Fintype.card σ) / 2) :=
  Submodule.mapQ (mvHomogeneousHitSubmodule σ n)
    (mvHomogeneousHitSubmodule σ ((n - Fintype.card σ) / 2))
    (((kamekoSqZeroBar σ).comp
      (MvPolynomial.homogeneousSubmodule σ (ZMod 2) n).subtype).codRestrict
      (MvPolynomial.homogeneousSubmodule σ (ZMod 2) ((n - Fintype.card σ) / 2))
      (fun x ↦ kamekoSqZeroBar_mem_homogeneousSubmodule hcard heven x.2))
    (fun _ hx ↦ kamekoSqZeroBar_mem_mvHitSubmodule hx)

/-- Evaluation of `kamekoSqZeroStar` on a homogeneous quotient class. -/
@[simp, grind =]
theorem kamekoSqZeroStar_mk {σ : Type*} [Fintype σ] {n : ℕ}
    (hcard : Fintype.card σ ≤ n) (heven : Even (n - Fintype.card σ))
    (P : MvPolynomial.homogeneousSubmodule σ (ZMod 2) n) :
    kamekoSqZeroStar σ n hcard heven (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk ⟨kamekoSqZeroBar σ P.1,
        kamekoSqZeroBar_mem_homogeneousSubmodule hcard heven P.2⟩ := rfl

/-- Induced up-shift map `[ϕ] : Q^{\mathrm{hit}}_{σ,(n-k)/2} → Q^{\mathrm{hit}}_{σ,n}` defined
whenever `Fintype.card σ ≤ n`, `Even (n - Fintype.card σ)`, and
`Fintype.card σ ≤ steenrodBeta n`. -/
noncomputable def kamekoPhiIndecomposables (σ : Type*) [Fintype σ] (n : ℕ)
    (hcard : Fintype.card σ ≤ n) (heven : Even (n - Fintype.card σ))
    (hbeta : Fintype.card σ ≤ steenrodBeta n) :
    MvHitIndecomposables σ ((n - Fintype.card σ) / 2) →ₗ[ZMod 2] MvHitIndecomposables σ n :=
  Submodule.mapQ (mvHomogeneousHitSubmodule σ ((n - Fintype.card σ) / 2))
    (mvHomogeneousHitSubmodule σ n)
    (((kamekoPhi σ).comp
      (MvPolynomial.homogeneousSubmodule σ (ZMod 2)
        ((n - Fintype.card σ) / 2)).subtype).codRestrict
      (MvPolynomial.homogeneousSubmodule σ (ZMod 2) n)
      (fun x ↦ by
        obtain ⟨m, hm⟩ := heven
        have hn : Fintype.card σ + 2 * ((n - Fintype.card σ) / 2) = n := by omega
        refine (MvPolynomial.mem_homogeneousSubmodule n _).mpr fun d hd ↦ ?_
        rw [← hn]
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
          (kamekoPhi_mem_homogeneousSubmodule x.2) hd))
    (fun x hx ↦ by
      obtain ⟨m, hm⟩ := heven
      have hn : Fintype.card σ + 2 * ((n - Fintype.card σ) / 2) = n := by omega
      exact kamekoPhi_mem_mvHitSubmodule_of_card_le_steenrodBeta (hn.symm ▸ hbeta) x.2 hx)

/-- Evaluation of `kamekoPhiIndecomposables` on a homogeneous quotient class. -/
@[simp, grind =]
theorem kamekoPhiIndecomposables_mk {σ : Type*} [Fintype σ] {n : ℕ}
    (hcard : Fintype.card σ ≤ n) (heven : Even (n - Fintype.card σ))
    (hbeta : Fintype.card σ ≤ steenrodBeta n)
    (P : MvPolynomial.homogeneousSubmodule σ (ZMod 2) ((n - Fintype.card σ) / 2)) :
    kamekoPhiIndecomposables σ n hcard heven hbeta (Submodule.Quotient.mk P) =
      Submodule.Quotient.mk ⟨kamekoPhi σ P.1, by
        obtain ⟨m, hm⟩ := heven
        have hn : Fintype.card σ + 2 * ((n - Fintype.card σ) / 2) = n := by omega
        refine (MvPolynomial.mem_homogeneousSubmodule n _).mpr fun d hd ↦ ?_
        rw [← hn]
        exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
          (kamekoPhi_mem_homogeneousSubmodule P.2) hd⟩ := rfl

/-- **Kameko's Squaring Isomorphism Theorem**: when `steenrodBeta n = Fintype.card σ`,
`kamekoSqZeroStar` is a `(ZMod 2)`-linear isomorphism
`MvHitIndecomposables σ n ≃ₗ[ZMod 2] MvHitIndecomposables σ ((n - Fintype.card σ) / 2)`
whose inverse is `kamekoPhiIndecomposables`. -/
noncomputable def kamekoSqZeroStarEquiv (σ : Type*) [Fintype σ] (n : ℕ)
    (hbeta : steenrodBeta n = Fintype.card σ) :
    MvHitIndecomposables σ n ≃ₗ[ZMod 2]
      MvHitIndecomposables σ ((n - Fintype.card σ) / 2) :=
  let hcard : Fintype.card σ ≤ n := hbeta ▸ steenrodBeta_le_self n
  let heven : Even (n - Fintype.card σ) := by
    by_cases hk0 : Fintype.card σ = 0
    · have hn0 : n = 0 := steenrodBeta_eq_zero_iff.mp (hbeta.trans hk0)
      subst hn0; simp
    · obtain ⟨m, hm⟩ := even_add_steenrodBeta (n := n) (by omega)
      exact ⟨m - Fintype.card σ, by omega⟩
  { kamekoSqZeroStar σ n hcard heven with
    invFun := kamekoPhiIndecomposables σ n hcard heven (le_of_eq hbeta.symm)
    left_inv := fun x ↦ by
      classical
      obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change kamekoPhiIndecomposables σ n hcard heven (le_of_eq hbeta.symm)
        (kamekoSqZeroStar σ n hcard heven (Submodule.Quotient.mk P)) = Submodule.Quotient.mk P
      rw [kamekoSqZeroStar_mk, kamekoPhiIndecomposables_mk]
      apply (Submodule.Quotient.eq _).mpr
      change kamekoPhi σ (kamekoSqZeroBar σ P.1) - P.1 ∈ mvHitSubmodule σ
      have hPhom := (MvPolynomial.mem_homogeneousSubmodule n P.1).mp P.2
      let Q := P.1
      change kamekoPhi σ (kamekoSqZeroBar σ Q) - Q ∈ mvHitSubmodule σ
      rw [← MvPolynomial.support_sum_monomial_coeff Q, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Submodule.sum_mem _ fun d hd ↦ ?_
      have hd_deg : d.degree = n :=
        (DFunLike.congr_fun Finsupp.degree_eq_weight_one d).trans
          (hPhom (MvPolynomial.mem_support_iff.mp hd))
      rw [kamekoSqZeroBar_def, mvLiftMonomial_monomial]
      by_cases hodd : ∀ j : σ, d j % 2 = 1
      · rw [ite_eq_left hodd, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
          kamekoPhi_monomial]
        have hd_eq : (∑ j : σ, Finsupp.single j 1) +
            (d.mapRange (· / 2) (by simp) + d.mapRange (· / 2) (by simp)) = d := by
          ext j
          simp only [Finsupp.add_apply, Finset.sum_apply', Finsupp.single_apply,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finsupp.mapRange_apply]
          have := hodd j
          omega
        rw [hd_eq, sub_self]
        exact Submodule.zero_mem _
      · rw [ite_eq_right hodd, smul_zero, map_zero, zero_sub]
        push Not at hodd
        obtain ⟨j₀, hj₀⟩ := hodd
        have hlt_card : monomialOddWeight d < Fintype.card σ := by
          rw [ ← monomialTau_zero_eq_oddWeight, monomialTau_def]
          have hle_j₀ : monomialBit d 0 j₀ = 0 := by
            rw [monomialBit_zero_eq_mod_two]
            omega
          calc
            ∑ j : σ, monomialBit d 0 j
              = ∑ j ∈ Finset.univ.erase j₀, monomialBit d 0 j := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hle_j₀, zero_add]
            _ ≤ ∑ _j ∈ Finset.univ.erase j₀, 1 := Finset.sum_le_sum fun j _ ↦ by
                rw [monomialBit_zero_eq_mod_two]
                exact Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
            _ = (Finset.univ.erase j₀).card := by simp
            _ < Fintype.card σ := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ]
                have : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨j₀⟩
                omega
        exact neg_mem (wood_monomial_mem_mvHitSubmodule hd_deg (hbeta ▸ hlt_card) _)
    right_inv := fun y ↦ by
      obtain ⟨Q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      change kamekoSqZeroStar σ n hcard heven
        (kamekoPhiIndecomposables σ n hcard heven (le_of_eq hbeta.symm)
          (Submodule.Quotient.mk Q)) = Submodule.Quotient.mk Q
      rw [kamekoPhiIndecomposables_mk, kamekoSqZeroStar_mk]
      apply (Submodule.Quotient.eq _).mpr
      change kamekoSqZeroBar σ (kamekoPhi σ Q.1) - Q.1 ∈ mvHitSubmodule σ
      rw [kamekoSqZeroBar_kamekoPhi, sub_self]
      exact Submodule.zero_mem _ }

end KamekoSquaringIsomorphism

end AlgebraicTopology

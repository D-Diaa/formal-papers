module

public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.NumericalAnalysis.LinearAlgebra.InfiniteBanded

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Polynomial Weight Modification, Orthonormal Gram–Schmidt Systems, and Raising Matrices

Reusable measure-theoretic and orthogonal-polynomial infrastructure extending
`PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux` and
`PaperLib.NumericalAnalysis.LinearAlgebra.InfiniteBanded`:

1. **Polynomial-positive-definite measures and canonical orthonormal OPs**:
   `MeasureTheory.IsPolyPosDefMeasure`, constructive Gram–Schmidt orthogonalization
   `MeasureTheory.monicOrthogonalPolySeq` and orthonormalization
   `MeasureTheory.orthonormalPolySeq`, degree/leading-coefficient uniqueness, parity symmetry for
   even measures (`MeasureTheory.IsEvenMeasure`), and explicit positivity criteria for
   `MeasureTheory.weightedIntervalMeasure` (including the uniform Legendre measure on `(-1, 1)`).
2. **Three-term recurrence and infinite Jacobi matrix**:
   `MeasureTheory.jacobiRecAlpha`, `MeasureTheory.jacobiRecBeta`,
   `MeasureTheory.infJacobiMatrix` (`J(w)`), `(1, 1)`-bandedness, symmetry, positivity of `β_n`,
   the three-term recurrence `X * p_n = β_{n-1} p_{n-1} + α_n p_n + β_n p_{n+1}`, and exact
   polynomial matrix calculus `⟨q * p_n, p_k⟩ = (q(J))_{k, n}`.
3. **Polynomial weight modification and raising matrices**:
   `MeasureTheory.modifyMeasureByPoly` (`φ w`), moment/positivity preservation when `φ ≥ 0` a.e.
   and `φ ≠ 0`, the upper-banded raising matrix `MeasureTheory.raisingMatrix` (`R`) with
   bandwidths `(0, deg φ)` relating `P(w) = P(φ w) R`, the Cholesky Gram identity `Rᵀ R = Φ`, and
   the similarity relation `J(φ w) R = R J(w)` (hence `J(φ w) = R J(w) R⁻¹`).

## Main declarations

* `MeasureTheory.IsPolyPosDefMeasure`, `MeasureTheory.IsEvenMeasure`,
  `MeasureTheory.legendreMeasure`,
  `MeasureTheory.isPolyPosDefMeasure_weightedIntervalMeasure_of_pos`,
  `MeasureTheory.isPolyPosDefMeasure_chebyshevMeasureT`.
* `MeasureTheory.monicOrthogonalPolySeq`, `MeasureTheory.orthonormalPolySeq`,
  `MeasureTheory.isOrthonormalPolySystem_orthonormalPolySeq`,
  `MeasureTheory.eq_of_isOrthonormalPolySystem_of_leadingCoeff_pos`,
  `MeasureTheory.orthonormalPolySeq_comp_neg_X`.
* `MeasureTheory.jacobiRecAlpha`, `MeasureTheory.jacobiRecBeta`,
  `MeasureTheory.infJacobiMatrix`, `MeasureTheory.isSymm_infJacobiMatrix`,
  `MeasureTheory.isBanded_infJacobiMatrix`, `MeasureTheory.X_mul_eq_three_term`,
  `MeasureTheory.polyInner_mul_eq_evalPoly_infJacobiMatrix`.
* `MeasureTheory.modifyMeasureByPoly`,
  `MeasureTheory.isPolyPosDefMeasure_modifyMeasureByPoly`, `MeasureTheory.raisingMatrix`,
  `MeasureTheory.isBanded_raisingMatrix`, `MeasureTheory.poly_eq_sum_raisingMatrix`,
  `MeasureTheory.modifiedGramMatrix`, `MeasureTheory.transpose_raisingMatrix_mul_self`,
  `MeasureTheory.infJacobiMatrix_mul_raisingMatrix`,
  `MeasureTheory.infJacobiMatrix_modifyMeasureByPoly_eq`.
-/

@[expose] public section
noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal

namespace MeasureTheory

/-! ### 1. Polynomial-positive-definite measures and interval witnesses -/

/-- A Borel measure `μ` on `ℝ` is *polynomial-positive-definite* if it has finite polynomial
moments of all orders and `0 < ⟨q, q⟩_μ` for every nonzero polynomial `q : ℝ[X]`. -/
def IsPolyPosDefMeasure (μ : Measure ℝ) : Prop :=
  HasFiniteMoments μ ∧ ∀ q : ℝ[X], q ≠ 0 → 0 < polyInner μ q q

theorem isPolyPosDefMeasure_def (μ : Measure ℝ) :
    IsPolyPosDefMeasure μ ↔
      HasFiniteMoments μ ∧ ∀ q : ℝ[X], q ≠ 0 → 0 < polyInner μ q q := Iff.rfl

@[simp, grind =]
theorem isPolyPosDefMeasure_iff {μ : Measure ℝ} :
    IsPolyPosDefMeasure μ ↔
      HasFiniteMoments μ ∧ ∀ q : ℝ[X], q ≠ 0 → 0 < polyInner μ q q := Iff.rfl

section PolyPosDef

variable {μ : Measure ℝ}

lemma IsPolyPosDefMeasure.hasFiniteMoments (hμ : IsPolyPosDefMeasure μ) :
    HasFiniteMoments μ := hμ.1

lemma IsPolyPosDefMeasure.polyInner_pos (hμ : IsPolyPosDefMeasure μ) {q : ℝ[X]}
    (hq : q ≠ 0) : 0 < polyInner μ q q := hμ.2 q hq

lemma IsPolyPosDefMeasure.polyInner_eq_zero_iff (hμ : IsPolyPosDefMeasure μ) {q : ℝ[X]} :
    polyInner μ q q = 0 ↔ q = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hq ↦ by rw [hq, polyInner_zero_left]⟩
  by_contra hne
  exact (hμ.polyInner_pos hne).ne' h0

lemma IsPolyPosDefMeasure.ne_zero (hμ : IsPolyPosDefMeasure μ) : μ ≠ 0 := by
  intro h0
  have h1 := hμ.polyInner_pos (one_ne_zero : (1 : ℝ[X]) ≠ 0)
  rw [h0, polyInner_def] at h1
  simp at h1

/-- Any finite-moment measure admitting an orthonormal polynomial system `{P_n}` with
`(P_n).natDegree = n` for all `n` is polynomial-positive-definite. -/
theorem isPolyPosDefMeasure_of_isOrthonormalPolySystem (hfin : HasFiniteMoments μ)
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P)
    (hdeg : ∀ n : ℕ, (P n).natDegree = n) : IsPolyPosDefMeasure μ := by
  refine ⟨hfin, fun q hq ↦ ?_⟩
  have hP_ne : ∀ n, P n ≠ 0 := hP.ne_zero
  have hspan_deg : ∀ m : ℕ, ∀ f : ℝ[X], f.natDegree = m → f ∈ polySpan P := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hm
      by_cases hf0 : f = 0
      · subst hf0; exact Submodule.zero_mem _
      · let c : ℝ := f.leadingCoeff / (P m).leadingCoeff
        have hPm_ne : (P m).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (hP_ne m)
        let g : ℝ[X] := f - C c * P m
        have hlt : g = 0 ∨ g.natDegree < m := by
          by_cases hg0 : g = 0
          · exact Or.inl hg0
          · refine Or.inr ?_
            have hg_le : g.natDegree ≤ m :=
              (natDegree_sub_le_of_le hm.le
                ((natDegree_C_mul_le c (P m)).trans (hdeg m).le)).trans (max_self m).le
            refine lt_of_le_of_ne hg_le fun heq ↦ ?_
            have hc_m : g.coeff m = 0 := by
              simp only [g, coeff_sub, coeff_C_mul]
              have hf_lc : f.coeff m = f.leadingCoeff := by rw [leadingCoeff, hm]
              have hP_lc : (P m).coeff m = (P m).leadingCoeff := by rw [leadingCoeff, hdeg m]
              rw [hf_lc, hP_lc]
              simp only [c]
              field_simp [hPm_ne]
              ring
            have hlc_g : g.leadingCoeff = 0 := by rw [leadingCoeff, heq, hc_m]
            exact leadingCoeff_ne_zero.mpr hg0 hlc_g
        have hg_mem : g ∈ polySpan P := by
          rcases hlt with hg0 | hdeg_g
          · rw [hg0]; exact Submodule.zero_mem _
          · exact ih g.natDegree hdeg_g g rfl
        have hf_eq : f = g + c • P m := by simp [g, smul_eq_C_mul]
        rw [hf_eq]
        exact Submodule.add_mem _ hg_mem (Submodule.smul_mem _ c (mem_polySpan_of_index P m))
  have hq_mem : q ∈ polySpan P := hspan_deg q.natDegree q rfl
  rw [polySpan_def, Finsupp.mem_span_range_iff_exists_finsupp] at hq_mem
  rcases hq_mem with ⟨c, hqc⟩
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, Finsupp.sum_zero_index] at hqc
    exact hq hqc.symm
  have hsum_q : q = ∑ i ∈ c.support, C (c i) * P i := by
    rw [← hqc, Finsupp.sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_C_mul]
  have hinn : polyInner μ q q = ∑ i ∈ c.support, (c i) ^ 2 := by
    conv_lhs => rw [hsum_q]
    rw [polyInner_sum_left hfin]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [polyInner_C_mul_left, polyInner_comm, ← hsum_q]
    conv_lhs => rw [hsum_q]
    rw [polyInner_sum_left hfin]
    simp_rw [polyInner_C_mul_left, hP.polyInner_eq]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hni ↦ (hni hi).elim)]
    simp [sq]
  rw [hinn]
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  have hi₀_pos : 0 < c i₀ ^ 2 := sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi₀)
  exact lt_of_lt_of_le hi₀_pos (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c i)) hi₀)

end PolyPosDef

/-- Positive witness: Chebyshev measure `Polynomial.Chebyshev.measureT` is
polynomial-positive-definite. -/
theorem isPolyPosDefMeasure_chebyshevMeasureT :
    IsPolyPosDefMeasure Polynomial.Chebyshev.measureT :=
  isPolyPosDefMeasure_of_isOrthonormalPolySystem hasFiniteMoments_chebyshevMeasureT
    isOrthonormalPolySystem_normalizedChebyshevT fun n ↦ by
      have hc : (Real.sqrt (if n = 0 then Real.pi else Real.pi / 2))⁻¹ ≠ 0 := by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; positivity
        · simp only [hn, ↓reduceIte]; positivity
      rw [natDegree_C_mul hc, Polynomial.Chebyshev.natDegree_T]
      omega

/-- Any weighted interval measure `weightedIntervalMeasure W a b` with `a < b`, integrable
density `W`, and `W > 0` almost everywhere on `(a, b]` is polynomial-positive-definite. -/
theorem isPolyPosDefMeasure_weightedIntervalMeasure_of_pos {W : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hWm : AEMeasurable W (volume.restrict (Set.Ioc a b)))
    (hWpos : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 < W x)
    (hWint : IntegrableOn W (Set.Ioc a b) volume) :
    IsPolyPosDefMeasure (weightedIntervalMeasure W a b) := by
  have : IsFiniteMeasure (weightedIntervalMeasure W a b) :=
    isFiniteMeasure_weightedIntervalMeasure hWint
  have hmom : HasFiniteMoments (weightedIntervalMeasure W a b) := by
    refine hasFiniteMoments_of_ae_abs_le (R := max |a| |b|) ?_
    filter_upwards [ae_iff.mpr (weightedIntervalMeasure_compl_Icc_eq_zero W a b)] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1, neg_le_abs a, le_max_left |a| |b|],
      le_trans hx.2 (le_trans (le_abs_self b) (le_max_right |a| |b|))⟩
  refine ⟨hmom, fun q hq ↦ ?_⟩
  have hnonneg : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ W x := hWpos.mono fun _ hx ↦ hx.le
  rw [polyInner_def]
  by_contra hle
  push Not at hle
  have hzero : ∫ x, q.eval x * q.eval x ∂weightedIntervalMeasure W a b = 0 :=
    le_antisymm hle (integral_nonneg fun x ↦ mul_self_nonneg (q.eval x))
  rw [integral_weightedIntervalMeasure_eq_intervalIntegral hab.le hWm hnonneg,
    intervalIntegral.integral_of_le hab.le] at hzero
  have hint_vol : Integrable (fun x ↦ W x * (q.eval x * q.eval x))
      (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      ((q.continuous.mul q.continuous).continuousOn)
    refine (hWint.bdd_mul (c := M) (q.continuous.mul q.continuous).aestronglyMeasurable ?_).congr
      (Eventually.of_forall fun x ↦ mul_comm _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs]
    simpa [Real.norm_eq_abs] using hM x (Set.Ioc_subset_Icc_self hx)
  have hnonneg_vol : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), 0 ≤ W x * (q.eval x * q.eval x) := by
    filter_upwards [hWpos] with x hx
    exact mul_nonneg hx.le (mul_self_nonneg _)
  have hae_vol := (integral_eq_zero_iff_of_nonneg_ae hnonneg_vol hint_vol).mp hzero
  have hroots : ∀ᵐ x ∂volume.restrict (Set.Ioc a b), x ∈ (q.roots.toFinset : Set ℝ) := by
    filter_upwards [hWpos, hae_vol] with x hWx hmul
    have hq0 : q.eval x = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hWx.ne'
      · exact mul_self_eq_zero.mp h
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hq0))
  have hvol_le : volume (Set.Ioc a b) ≤ volume (q.roots.toFinset : Set ℝ) := by
    have hnull : (volume.restrict (Set.Ioc a b)) (q.roots.toFinset : Set ℝ)ᶜ = 0 :=
      ae_iff.mp hroots
    rw [Measure.restrict_apply (Finset.measurableSet _).compl] at hnull
    have hsub : Set.Ioc a b ⊆ (q.roots.toFinset : Set ℝ) ∪
        ((q.roots.toFinset : Set ℝ)ᶜ ∩ Set.Ioc a b) := by
      intro x hx
      by_cases hxr : x ∈ (q.roots.toFinset : Set ℝ)
      · exact Or.inl hxr
      · exact Or.inr ⟨hxr, hx⟩
    calc volume (Set.Ioc a b)
        ≤ volume ((q.roots.toFinset : Set ℝ) ∪ ((q.roots.toFinset : Set ℝ)ᶜ ∩ Set.Ioc a b)) :=
          measure_mono hsub
      _ ≤ volume (q.roots.toFinset : Set ℝ) + volume ((q.roots.toFinset : Set ℝ)ᶜ ∩ Set.Ioc a b) :=
          measure_union_le _ _
      _ = volume (q.roots.toFinset : Set ℝ) := by rw [hnull, add_zero]
  have hvol_roots : (volume : Measure ℝ) (q.roots.toFinset : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioc a b) := by simp [hab]
  rw [hvol_roots] at hvol_le
  exact (not_lt_of_ge hvol_le) hvol_pos

/-- Uniform Lebesgue (Legendre) measure on `(-1, 1]`. -/
def legendreMeasure : Measure ℝ := weightedIntervalMeasure (fun _ ↦ 1) (-1) 1

lemma legendreMeasure_def : legendreMeasure = weightedIntervalMeasure (fun _ ↦ 1) (-1) 1 := rfl

/-- `legendreMeasure` is polynomial-positive-definite. -/
theorem isPolyPosDefMeasure_legendreMeasure : IsPolyPosDefMeasure legendreMeasure :=
  isPolyPosDefMeasure_weightedIntervalMeasure_of_pos (by norm_num)
    aemeasurable_const (Eventually.of_forall fun _ ↦ zero_lt_one)
    ((integrableOn_const_iff).mpr (Or.inr (by simp)))

/-- Negative witness: no Dirac point mass is polynomial-positive-definite. -/
theorem not_isPolyPosDefMeasure_dirac (a : ℝ) : ¬ IsPolyPosDefMeasure (Measure.dirac a) := by
  intro h
  have hpos := h.polyInner_pos (X_sub_C_ne_zero a)
  simp [polyInner_def] at hpos

/-! ### 2. Constructive Gram–Schmidt orthonormal polynomials and parity symmetry -/

/-- Monic orthogonal polynomial sequence `{Q_n}` for `μ` constructed recursively by Gram–Schmidt
orthogonalization of `{X ^ n}`. -/
def monicOrthogonalPolySeq (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ j ∈ (Finset.range n).attach,
    C (polyInner μ (X ^ n) (monicOrthogonalPolySeq μ j.1) /
      polyInner μ (monicOrthogonalPolySeq μ j.1) (monicOrthogonalPolySeq μ j.1)) *
    monicOrthogonalPolySeq μ j.1
termination_by n
decreasing_by exact Finset.mem_range.mp j.2

/-- Equation unfolding `monicOrthogonalPolySeq μ n`. -/
theorem monicOrthogonalPolySeq_eq (μ : Measure ℝ) (n : ℕ) :
    monicOrthogonalPolySeq μ n =
      X ^ n - ∑ j ∈ Finset.range n,
        C (polyInner μ (X ^ n) (monicOrthogonalPolySeq μ j) /
          polyInner μ (monicOrthogonalPolySeq μ j) (monicOrthogonalPolySeq μ j)) *
        monicOrthogonalPolySeq μ j := by
  conv_lhs => rw [monicOrthogonalPolySeq]
  congr 1
  exact Finset.sum_attach (Finset.range n) fun j ↦
    C (polyInner μ (X ^ n) (monicOrthogonalPolySeq μ j) /
      polyInner μ (monicOrthogonalPolySeq μ j) (monicOrthogonalPolySeq μ j)) *
    monicOrthogonalPolySeq μ j

@[simp, grind =]
theorem monicOrthogonalPolySeq_zero (μ : Measure ℝ) : monicOrthogonalPolySeq μ 0 = 1 := by
  rw [monicOrthogonalPolySeq_eq]; simp

private lemma monic_and_natDegree_monicOrthogonalPolySeq (μ : Measure ℝ) (n : ℕ) :
    (monicOrthogonalPolySeq μ n).Monic ∧ (monicOrthogonalPolySeq μ n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [monicOrthogonalPolySeq_eq]
    set S : ℝ[X] := ∑ j ∈ Finset.range n,
      C (polyInner μ (X ^ n) (monicOrthogonalPolySeq μ j) /
        polyInner μ (monicOrthogonalPolySeq μ j) (monicOrthogonalPolySeq μ j)) *
      monicOrthogonalPolySeq μ j
    have hdeg_lt : S.degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) ?_
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      refine ((degree_mul_le _ _).trans (add_le_of_nonpos_left degree_C_le)).trans_lt ?_
      rw [degree_eq_natDegree (ih j hjn).1.ne_zero, (ih j hjn).2, degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hjn
    refine ⟨(monic_X_pow n).sub_of_left hdeg_lt, ?_⟩
    cases n with
    | zero =>
      have hS0 : S = 0 := by simp [S]
      rw [hS0, sub_zero, pow_zero, natDegree_one]
    | succ m =>
      have hnat_lt : S.natDegree < m + 1 := by
        by_cases hS : S = 0
        · rw [hS, natDegree_zero]; exact Nat.succ_pos m
        · refine (natDegree_lt_iff_degree_lt hS).mpr ?_
          simpa [degree_X_pow] using hdeg_lt
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]), natDegree_X_pow]

/-- Every `monicOrthogonalPolySeq μ n` is monic. -/
theorem monic_monicOrthogonalPolySeq (μ : Measure ℝ) (n : ℕ) :
    (monicOrthogonalPolySeq μ n).Monic :=
  (monic_and_natDegree_monicOrthogonalPolySeq μ n).1

/-- Every `monicOrthogonalPolySeq μ n` has `natDegree = n`. -/
@[simp, grind =]
theorem natDegree_monicOrthogonalPolySeq (μ : Measure ℝ) (n : ℕ) :
    (monicOrthogonalPolySeq μ n).natDegree = n :=
  (monic_and_natDegree_monicOrthogonalPolySeq μ n).2

/-- Every `monicOrthogonalPolySeq μ n` is nonzero. -/
theorem monicOrthogonalPolySeq_ne_zero (μ : Measure ℝ) (n : ℕ) :
    monicOrthogonalPolySeq μ n ≠ 0 :=
  (monic_monicOrthogonalPolySeq μ n).ne_zero

/-- Pairwise orthogonality of `monicOrthogonalPolySeq μ` for any polynomial-positive-definite
measure `μ`. -/
theorem polyInner_monicOrthogonalPolySeq_ne {μ : Measure ℝ} (hμ : IsPolyPosDefMeasure μ)
    {m n : ℕ} (hmn : m ≠ n) :
    polyInner μ (monicOrthogonalPolySeq μ m) (monicOrthogonalPolySeq μ n) = 0 := by
  have hlt : ∀ a b : ℕ, a < b →
      polyInner μ (monicOrthogonalPolySeq μ a) (monicOrthogonalPolySeq μ b) = 0 := by
    intro a b hab
    induction b using Nat.strong_induction_on generalizing a with
    | _ b ih =>
      rw [monicOrthogonalPolySeq_eq μ b, polyInner_sub_right hμ.hasFiniteMoments,
        polyInner_sum_right hμ.hasFiniteMoments,
        Finset.sum_eq_single a (fun r hr hra ↦ by
          have hrb : r < b := Finset.mem_range.mp hr
          rw [polyInner_C_mul_right]
          rcases lt_or_gt_of_ne hra.symm with har | hra'
          · rw [ih r hrb a har, mul_zero]
          · rw [polyInner_comm μ (monicOrthogonalPolySeq μ a) (monicOrthogonalPolySeq μ r),
              ih a hab r hra', mul_zero])
          (fun hna ↦ absurd (Finset.mem_range.mpr hab) hna),
        polyInner_C_mul_right, polyInner_comm μ (monicOrthogonalPolySeq μ a) (X ^ b),
        div_mul_cancel₀ _ (hμ.polyInner_pos (monicOrthogonalPolySeq_ne_zero μ a)).ne',
        sub_self]
  rcases lt_or_gt_of_ne hmn with hlt' | hgt'
  · exact hlt m n hlt'
  · rw [polyInner_comm]; exact hlt n m hgt'

/-- Orthonormal polynomial sequence `{p_n(μ)}` associated with a measure `μ`, obtained by
normalizing `monicOrthogonalPolySeq μ n` with positive leading coefficient. -/
def orthonormalPolySeq (μ : Measure ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.sqrt (polyInner μ (monicOrthogonalPolySeq μ n) (monicOrthogonalPolySeq μ n)))⁻¹ *
    monicOrthogonalPolySeq μ n

theorem orthonormalPolySeq_def (μ : Measure ℝ) (n : ℕ) :
    orthonormalPolySeq μ n =
      C (Real.sqrt (polyInner μ (monicOrthogonalPolySeq μ n) (monicOrthogonalPolySeq μ n)))⁻¹ *
        monicOrthogonalPolySeq μ n := rfl

section OrthonormalSeq

variable {μ : Measure ℝ}

/-- Normalization coefficient `(√⟨Q_n, Q_n⟩_μ)⁻¹` is strictly positive for a
polynomial-positive-definite measure `μ`. -/
theorem leadingCoeff_pos_orthonormalPolySeq (hμ : IsPolyPosDefMeasure μ) (n : ℕ) :
    0 < (orthonormalPolySeq μ n).leadingCoeff := by
  have hpos := hμ.polyInner_pos (monicOrthogonalPolySeq_ne_zero μ n)
  have hsqrt : 0 < Real.sqrt (polyInner μ (monicOrthogonalPolySeq μ n)
      (monicOrthogonalPolySeq μ n)) := Real.sqrt_pos.mpr hpos
  rw [orthonormalPolySeq_def, leadingCoeff_mul, leadingCoeff_C,
    (monic_monicOrthogonalPolySeq μ n).leadingCoeff, mul_one]
  exact inv_pos.mpr hsqrt

/-- Every `orthonormalPolySeq μ n` has `natDegree = n` for a polynomial-positive-definite
measure `μ`. -/
theorem natDegree_orthonormalPolySeq (hμ : IsPolyPosDefMeasure μ) (n : ℕ) :
    (orthonormalPolySeq μ n).natDegree = n := by
  have hpos : (Real.sqrt (polyInner μ (monicOrthogonalPolySeq μ n)
      (monicOrthogonalPolySeq μ n)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (hμ.polyInner_pos (monicOrthogonalPolySeq_ne_zero μ n))).ne'
  rw [orthonormalPolySeq_def, natDegree_C_mul hpos, natDegree_monicOrthogonalPolySeq]

/-- `orthonormalPolySeq μ` forms an orthonormal polynomial system with respect to `μ`. -/
theorem isOrthonormalPolySystem_orthonormalPolySeq (hμ : IsPolyPosDefMeasure μ) :
    IsOrthonormalPolySystem μ (orthonormalPolySeq μ) := by
  rw [isOrthonormalPolySystem_iff]
  refine ⟨fun n ↦ memLp_two_eval_of_hasFiniteMoments hμ.hasFiniteMoments _, fun m n ↦ ?_⟩
  simp only [orthonormalPolySeq_def, polyInner_C_mul_left, polyInner_C_mul_right]
  by_cases hmn : m = n
  · subst hmn
    have hpos := hμ.polyInner_pos (monicOrthogonalPolySeq_ne_zero μ m)
    have hsq : Real.sqrt (polyInner μ (monicOrthogonalPolySeq μ m)
        (monicOrthogonalPolySeq μ m)) ^ 2 =
        polyInner μ (monicOrthogonalPolySeq μ m) (monicOrthogonalPolySeq μ m) :=
      Real.sq_sqrt hpos.le
    rw [ite_eq_left rfl]
    field_simp [Real.sqrt_ne_zero'.mpr hpos]
    exact hsq.symm
  · rw [ite_eq_right hmn, polyInner_monicOrthogonalPolySeq_ne hμ hmn, mul_zero, mul_zero]

/-- Degree-bounded expansion: every polynomial `f` of degree at most `N` expands uniquely in any
orthonormal OP system `{P_n}` with `natDegree (P n) = n`. -/
theorem poly_eq_sum_of_isOrthonormalPolySystem {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n : ℕ, (P n).natDegree = n)
    {f : ℝ[X]} {N : ℕ} (hf : f.natDegree ≤ N) :
    f = ∑ k ∈ Finset.range (N + 1), C (polyInner μ f (P k)) * P k := by
  have hex : ∃ c : ℕ → ℝ, f = ∑ k ∈ Finset.range (N + 1), C (c k) * P k := by
    induction N generalizing f with
    | zero =>
      have hf0 : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hf)
      have hP0_c : P 0 = C ((P 0).coeff 0) := eq_C_of_natDegree_eq_zero (hdeg 0)
      have hP0_ne : (P 0).coeff 0 ≠ 0 := by
        intro hc0; apply hP.ne_zero 0; rw [hP0_c, hc0, map_zero]
      refine ⟨fun _ ↦ f.coeff 0 / (P 0).coeff 0, ?_⟩
      rw [Finset.sum_range_one]
      nth_rw 2 [hP0_c]
      rw [← C_mul, div_mul_cancel₀ _ hP0_ne, ← hf0]
    | succ N ih =>
      let a : ℝ := f.coeff (N + 1) / (P (N + 1)).coeff (N + 1)
      have hP_ne : (P (N + 1)).coeff (N + 1) ≠ 0 := by
        have hlc := leadingCoeff_ne_zero.mpr (hP.ne_zero (N + 1))
        rwa [leadingCoeff, hdeg (N + 1)] at hlc
      let g : ℝ[X] := f - C a * P (N + 1)
      have hg : g.natDegree ≤ N := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        simp only [g, coeff_sub, coeff_C_mul]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
        · simp only [a]; field_simp [hP_ne]; ring
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf hlt),
            coeff_eq_zero_of_natDegree_lt (by rw [hdeg (N + 1)]; exact hlt),
            mul_zero, sub_zero]
      obtain ⟨c, hc⟩ := ih hg
      refine ⟨fun k ↦ if k = N + 1 then a else c k, ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      rw [ite_eq_left rfl]
      have hsum : ∑ k ∈ Finset.range (N + 1), C (if k = N + 1 then a else c k) * P k = g := by
        rw [hc]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]
      rw [hsum]
      simp [g]
  obtain ⟨c, hc⟩ := hex
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  congr 1
  symm
  conv_lhs => rw [hc]
  simpa [hk] using polyInner_sum_eq_coeff hP (Finset.range (N + 1)) c k

/-- Any polynomial of degree strictly less than `n` is orthogonal to `P n`. -/
theorem polyInner_eq_zero_of_natDegree_lt {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ k : ℕ, (P k).natDegree = k)
    {f : ℝ[X]} {n : ℕ} (hf : f.natDegree < n) :
    polyInner μ f (P n) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [poly_eq_sum_of_isOrthonormalPolySystem hP hdeg (Nat.lt_succ_iff.mp hf)]
    simpa [Nat.lt_succ_self m] using
      polyInner_sum_eq_coeff hP (Finset.range (m + 1)) (fun k ↦ polyInner μ f (P k)) (m + 1)

/-- Uniqueness of orthonormal OP systems with positive leading coefficients and
`natDegree n = n`. -/
theorem eq_of_isOrthonormalPolySystem_of_leadingCoeff_pos
    {P Q : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P) (hQ : IsOrthonormalPolySystem μ Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n)
    (hlcP : ∀ n, 0 < (P n).leadingCoeff) (hlcQ : ∀ n, 0 < (Q n).leadingCoeff) :
    P = Q := by
  funext n
  have hQ_exp :=
    poly_eq_sum_of_isOrthonormalPolySystem hP hdegP (f := Q n) (le_of_eq (hdegQ n))
  have hlow : ∀ k ∈ Finset.range n, polyInner μ (Q n) (P k) = 0 := fun k hk ↦ by
    rw [polyInner_comm]
    exact polyInner_eq_zero_of_natDegree_lt hQ hdegQ
      (by rw [hdegP k]; exact Finset.mem_range.mp hk)
  rw [Finset.sum_range_succ] at hQ_exp
  have hsum0 : ∑ k ∈ Finset.range n, C (polyInner μ (Q n) (P k)) * P k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hlow k hk, map_zero, zero_mul]
  rw [hsum0, zero_add] at hQ_exp
  set c : ℝ := polyInner μ (Q n) (P n)
  have hc_sq : c ^ 2 = 1 := by
    have h1 := hQ.polyInner_self n
    conv_lhs at h1 => rw [hQ_exp]
    rw [polyInner_C_mul_left, polyInner_C_mul_right, hP.polyInner_self n] at h1
    linarith [sq c]
  have hQ_lc : (Q n).leadingCoeff = c * (P n).leadingCoeff := by
    conv_lhs => rw [hQ_exp]
    rw [leadingCoeff_mul, leadingCoeff_C]
  have hc_pos : 0 < c := by
    have hq := hlcQ n
    rw [hQ_lc] at hq
    exact (mul_pos_iff_of_pos_right (hlcP n)).mp hq
  have hc_eq : c = 1 := by nlinarith
  rw [hQ_exp, hc_eq, map_one, one_mul]

/-- A Borel measure `μ` on `ℝ` is *even* if it is invariant under negation `x ↦ -x`. -/
def IsEvenMeasure (μ : Measure ℝ) : Prop := Measure.map Neg.neg μ = μ

theorem isEvenMeasure_def (μ : Measure ℝ) : IsEvenMeasure μ ↔ Measure.map Neg.neg μ = μ := Iff.rfl

/-- Negating the variable preserves the polynomial inner product under an even finite-moment
measure. -/
theorem polyInner_comp_neg_X (hμ : HasFiniteMoments μ) (heven : IsEvenMeasure μ)
    (f g : ℝ[X]) :
    polyInner μ (f.comp (-X)) (g.comp (-X)) = polyInner μ f g := by
  simp only [polyInner_def, eval_comp, eval_neg, eval_X]
  have hint := integrable_mul_eval_of_hasFiniteMoments hμ f g
  have hmap : Measure.map Neg.neg μ = μ := heven
  have himap := integral_map (φ := Neg.neg) (μ := μ) measurable_neg.aemeasurable
    (by rw [hmap]; exact hint.aestronglyMeasurable)
  rw [hmap] at himap
  exact himap.symm

/-- Weighted interval measure `weightedIntervalMeasure W (-a) a` of an even weight `W` is an even
measure. -/
theorem isEvenMeasure_weightedIntervalMeasure {W : ℝ → ℝ} {a : ℝ}
    (hW_even : ∀ x : ℝ, W (-x) = W x) :
    IsEvenMeasure (weightedIntervalMeasure W (-a) a) := by
  rw [isEvenMeasure_def, weightedIntervalMeasure_def]
  have hmap := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ)
    (volume.restrict (Set.Ioc (-a) a)) (fun x ↦ ENNReal.ofReal (W x))
  have hvol_neg : Measure.map (⇑(MeasurableEquiv.neg ℝ)) (volume.restrict (Set.Ioc (-a) a)) =
      volume.restrict (Set.Ioc (-a) a) := by
    ext s hs
    rw [Measure.map_apply (MeasurableEquiv.neg ℝ).measurable hs,
      Measure.restrict_apply ((MeasurableEquiv.neg ℝ).measurable hs), Measure.restrict_apply hs]
    have hpre : (⇑(MeasurableEquiv.neg ℝ)) ⁻¹' s ∩ Set.Ioc (-a) a =
        (Neg.neg : ℝ → ℝ) ⁻¹' (s ∩ Set.Ico (-a) a) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico,
        MeasurableEquiv.neg_apply]
      constructor <;> intro h <;>
        exact ⟨h.1, by linarith [h.2.1, h.2.2], by linarith [h.2.1, h.2.2]⟩
    rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Ico),
      Measure.map_neg_eq_self]
    refine measure_congr ?_
    filter_upwards [Ico_ae_eq_Ioc (a := -a) (b := a) (μ := volume)] with x hx
    exact and_congr_right fun _ ↦ hx
  have hcoe_map : Measure.map Neg.neg
      ((volume.restrict (Set.Ioc (-a) a)).withDensity fun x ↦ ENNReal.ofReal (W x)) =
      Measure.map (⇑(MeasurableEquiv.neg ℝ))
        ((volume.restrict (Set.Ioc (-a) a)).withDensity fun x ↦ ENNReal.ofReal (W x)) := rfl
  rw [hcoe_map, hmap, hvol_neg]
  congr 1
  funext y
  simp [hW_even y]

/-- `legendreMeasure` is an even measure. -/
theorem isEvenMeasure_legendreMeasure : IsEvenMeasure legendreMeasure :=
  isEvenMeasure_weightedIntervalMeasure fun _ ↦ rfl

private lemma natDegree_comp_neg_X (p : ℝ[X]) : (p.comp (-X)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]

private lemma leadingCoeff_comp_neg_X (p : ℝ[X]) :
    (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1) ^ p.natDegree := by
  rw [leadingCoeff_comp (by simp : (-X : ℝ[X]).natDegree ≠ 0), leadingCoeff_neg, leadingCoeff_X]

/-- Polynomial parity of `monicOrthogonalPolySeq μ n` when `μ` is an even
polynomial-positive-definite measure. -/
theorem monicOrthogonalPolySeq_comp_neg_X (hμ : IsPolyPosDefMeasure μ) (heven : IsEvenMeasure μ)
    (n : ℕ) :
    (monicOrthogonalPolySeq μ n).comp (-X) = (-1 : ℝ) ^ n • monicOrthogonalPolySeq μ n := by
  have hcomp_orth : ∀ k : ℕ, k < n →
      polyInner μ ((-1 : ℝ) ^ n • (monicOrthogonalPolySeq μ n).comp (-X))
        (monicOrthogonalPolySeq μ k) = 0 := fun k hk ↦ by
    rw [polyInner_smul_left]
    have hdeg_k : (monicOrthogonalPolySeq μ k).natDegree < n := by
      rw [natDegree_monicOrthogonalPolySeq]; exact hk
    rw [← polyInner_comp_neg_X hμ.hasFiniteMoments heven,
      comp_assoc, show (-X : ℝ[X]).comp (-X) = X by simp]
    simp only [comp_X]
    have hk_comp_deg : ((monicOrthogonalPolySeq μ k).comp (-X)).natDegree < n := by
      rw [natDegree_comp_neg_X]; exact hdeg_k
    have hmon_lt : ∀ m : ℕ, m < n →
        polyInner μ (monicOrthogonalPolySeq μ n) (X ^ m) = 0 := fun m hm ↦ by
      have hm_eq : X ^ m = monicOrthogonalPolySeq μ m + ∑ j ∈ Finset.range m,
          C (polyInner μ (X ^ m) (monicOrthogonalPolySeq μ j) /
            polyInner μ (monicOrthogonalPolySeq μ j) (monicOrthogonalPolySeq μ j)) *
          monicOrthogonalPolySeq μ j := by
        rw [monicOrthogonalPolySeq_eq μ m]; abel
      rw [hm_eq, polyInner_add_right hμ.hasFiniteMoments, polyInner_sum_right hμ.hasFiniteMoments,
        polyInner_monicOrthogonalPolySeq_ne hμ hm.ne', zero_add]
      exact Finset.sum_eq_zero fun j hj ↦ by
        have hjn : j < n := (Finset.mem_range.mp hj).trans hm
        rw [polyInner_C_mul_right, polyInner_monicOrthogonalPolySeq_ne hμ hjn.ne', mul_zero]
    rw [((monicOrthogonalPolySeq μ k).comp (-X)).as_sum_range,
      polyInner_sum_right hμ.hasFiniteMoments]
    have hsum0 : ∑ i ∈ Finset.range (((monicOrthogonalPolySeq μ k).comp (-X)).natDegree + 1),
        polyInner μ (monicOrthogonalPolySeq μ n)
          (C (((monicOrthogonalPolySeq μ k).comp (-X)).coeff i) * X ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hk_comp_deg
      rw [polyInner_C_mul_right, hmon_lt i hin, mul_zero]
    simp only [C_mul_X_pow_eq_monomial.symm, hsum0, mul_zero]
  set R : ℝ[X] := (-1 : ℝ) ^ n • (monicOrthogonalPolySeq μ n).comp (-X)
  have hR_monic : R.Monic := by
    rw [Monic]
    dsimp only [R]
    rw [smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp_neg_X,
      natDegree_monicOrthogonalPolySeq, (monic_monicOrthogonalPolySeq μ n).leadingCoeff,
      one_mul, ← mul_pow]
    simp
  have hR_deg : R.natDegree = n := by
    have hneg1 : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    rw [show R = C ((-1 : ℝ) ^ n) * (monicOrthogonalPolySeq μ n).comp (-X) by
        simp [R, smul_eq_C_mul],
      natDegree_C_mul hneg1, natDegree_comp_neg_X, natDegree_monicOrthogonalPolySeq]
  have hdiff_deg : (R - monicOrthogonalPolySeq μ n) = 0 ∨
      (R - monicOrthogonalPolySeq μ n).natDegree < n := by
    by_cases h0 : R - monicOrthogonalPolySeq μ n = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      by_contra hle
      push Not at hle
      have hle_mon : (R - monicOrthogonalPolySeq μ n).natDegree ≤ n :=
        (natDegree_sub_le_of_le hR_deg.le (natDegree_monicOrthogonalPolySeq μ n).le).trans
          (max_self n).le
      have heq_n : (R - monicOrthogonalPolySeq μ n).natDegree = n := le_antisymm hle_mon hle
      have hlc0 : (R - monicOrthogonalPolySeq μ n).leadingCoeff = 0 := by
        rw [leadingCoeff, heq_n, coeff_sub]
        have hR1 : R.coeff n = 1 := by rw [← hR_deg]; exact hR_monic.coeff_natDegree
        have hQ1 : (monicOrthogonalPolySeq μ n).coeff n = 1 := by
          nth_rw 2 [← natDegree_monicOrthogonalPolySeq μ n]
          exact (monic_monicOrthogonalPolySeq μ n).coeff_natDegree
        rw [hR1, hQ1, sub_self]
      exact leadingCoeff_ne_zero.mpr h0 hlc0
  have hdiff_norm : polyInner μ (R - monicOrthogonalPolySeq μ n)
      (R - monicOrthogonalPolySeq μ n) = 0 := by
    rcases hdiff_deg with h0 | hdeg_lt
    · rw [h0, polyInner_zero_left]
    · have hmon_orth : ∀ k : ℕ, k < n →
          polyInner μ (monicOrthogonalPolySeq μ n) (monicOrthogonalPolySeq μ k) = 0 :=
        fun k hk ↦ polyInner_monicOrthogonalPolySeq_ne hμ hk.ne'
      have hspan_diff : ∀ q : ℝ[X], q.natDegree < n →
          (∀ k < n, polyInner μ q (monicOrthogonalPolySeq μ k) = 0) →
          polyInner μ q q = 0 := by
        intro q hq hq_orth
        have hq_pred : q.natDegree ≤ n - 1 := Nat.le_sub_one_of_lt hq
        have hq_exp := poly_eq_sum_of_isOrthonormalPolySystem
          (isOrthonormalPolySystem_orthonormalPolySeq hμ)
          (natDegree_orthonormalPolySeq hμ) hq_pred
        have h0 : q = 0 := by
          rw [hq_exp]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkn : k < n := by have := Finset.mem_range.mp hk; omega
          rw [orthonormalPolySeq_def, polyInner_C_mul_right, hq_orth k hkn, mul_zero,
            map_zero, zero_mul]
        rw [h0, polyInner_zero_left]
      exact hspan_diff _ hdeg_lt fun k hk ↦ by
        rw [polyInner_sub_left hμ.hasFiniteMoments, hcomp_orth k hk, hmon_orth k hk, sub_self]
  have hdiff0 : R = monicOrthogonalPolySeq μ n :=
    sub_eq_zero.mp (hμ.polyInner_eq_zero_iff.mp hdiff_norm)
  calc (monicOrthogonalPolySeq μ n).comp (-X)
      = (-1 : ℝ) ^ n • ((-1 : ℝ) ^ n • (monicOrthogonalPolySeq μ n).comp (-X)) := by
          rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    _ = (-1 : ℝ) ^ n • R := rfl
    _ = (-1 : ℝ) ^ n • monicOrthogonalPolySeq μ n := by rw [hdiff0]

/-- Polynomial parity of `orthonormalPolySeq μ n` under an even
polynomial-positive-definite measure `μ`: `(p_n(μ))(-x) = (-1)^n p_n(μ)(x)`. -/
theorem orthonormalPolySeq_comp_neg_X (hμ : IsPolyPosDefMeasure μ) (heven : IsEvenMeasure μ)
    (n : ℕ) :
    (orthonormalPolySeq μ n).comp (-X) = (-1 : ℝ) ^ n • orthonormalPolySeq μ n := by
  rw [orthonormalPolySeq_def, mul_comp, C_comp, monicOrthogonalPolySeq_comp_neg_X hμ heven n,
    smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]

end OrthonormalSeq

/-! ### 3. Three-term recurrence and infinite Jacobi matrix -/

/-- Diagonal three-term recurrence coefficient `α_n = ⟨x p_n, p_n⟩_μ`. -/
def jacobiRecAlpha (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  polyInner μ (X * P n) (P n)

theorem jacobiRecAlpha_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    jacobiRecAlpha μ P n = polyInner μ (X * P n) (P n) := rfl

/-- Off-diagonal three-term recurrence coefficient `β_n = ⟨x p_n, p_{n+1}⟩_μ`. -/
def jacobiRecBeta (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  polyInner μ (X * P n) (P (n + 1))

theorem jacobiRecBeta_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    jacobiRecBeta μ P n = polyInner μ (X * P n) (P (n + 1)) := rfl

/-- Infinite Jacobi matrix `J(μ)` associated with an orthonormal polynomial system `P`, whose
`(k, n)` entry is `⟨x P_n, P_k⟩_μ`. -/
def infJacobiMatrix (μ : Measure ℝ) (P : ℕ → ℝ[X]) (k n : ℕ) : ℝ :=
  polyInner μ (X * P n) (P k)

theorem infJacobiMatrix_def (μ : Measure ℝ) (P : ℕ → ℝ[X]) (k n : ℕ) :
    infJacobiMatrix μ P k n = polyInner μ (X * P n) (P k) := rfl

@[simp, grind =]
theorem infJacobiMatrix_diag (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    infJacobiMatrix μ P n n = jacobiRecAlpha μ P n := rfl

@[simp, grind =]
theorem infJacobiMatrix_sub_diag (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    infJacobiMatrix μ P (n + 1) n = jacobiRecBeta μ P n := rfl

/-- Symmetry of the infinite Jacobi matrix `J(μ)`. -/
theorem isSymm_infJacobiMatrix (μ : Measure ℝ) (P : ℕ → ℝ[X]) :
    InfiniteMatrix.IsSymm (infJacobiMatrix μ P) := fun k n ↦ by
  rw [infJacobiMatrix_def, infJacobiMatrix_def, polyInner_mul_left_comm, polyInner_comm]

@[simp, grind =]
theorem infJacobiMatrix_super_diag (μ : Measure ℝ) (P : ℕ → ℝ[X]) (n : ℕ) :
    infJacobiMatrix μ P n (n + 1) = jacobiRecBeta μ P n := by
  rw [isSymm_infJacobiMatrix μ P n (n + 1), infJacobiMatrix_sub_diag]

section JacobiTheory

variable {μ : Measure ℝ}

/-- For an orthonormal polynomial system `{P_n}` with `natDegree (P n) = n`, the infinite
Jacobi matrix `J(μ)` is symmetric and `(1, 1)`-banded (tridiagonal). -/
theorem isBanded_infJacobiMatrix {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n) :
    InfiniteMatrix.IsBanded (infJacobiMatrix μ P) 1 1 := by
  intro k n hkn
  rw [infJacobiMatrix_def]
  rcases hkn with hki | hnj
  · refine polyInner_eq_zero_of_natDegree_lt hP hdeg ?_
    have hXP_le : (X * P n).natDegree ≤ n + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X, hdeg n]; omega)
    omega
  · rw [polyInner_mul_left_comm, polyInner_comm]
    refine polyInner_eq_zero_of_natDegree_lt hP hdeg ?_
    have hXP_le : (X * P k).natDegree ≤ k + 1 :=
      natDegree_mul_le.trans (by rw [natDegree_X, hdeg k]; omega)
    omega

/-- Strict positivity of the off-diagonal Jacobi coefficients `β_n > 0` when all `P_n` have
positive leading coefficients. -/
theorem jacobiRecBeta_pos {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n)
    (hlc : ∀ n, 0 < (P n).leadingCoeff) (n : ℕ) :
    0 < jacobiRecBeta μ P n := by
  rw [jacobiRecBeta_def]
  have hXP_deg : (X * P n).natDegree = n + 1 := by
    rw [natDegree_X_mul (hP.ne_zero n), hdeg n]
  have hXP_exp := poly_eq_sum_of_isOrthonormalPolySystem hP hdeg (f := X * P n) hXP_deg.le
  have hcoeff := congrArg (fun f : ℝ[X] ↦ f.coeff (n + 1)) hXP_exp
  rw [finsetSum_coeff, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by rw [hdeg k]; exact Finset.mem_range.mp hk),
        mul_zero],
    zero_add, coeff_C_mul] at hcoeff
  have h1 : (X * P n).coeff (n + 1) = (P n).leadingCoeff := by
    rw [coeff_X_mul, leadingCoeff, hdeg n]
  have h2 : (P (n + 1)).coeff (n + 1) = (P (n + 1)).leadingCoeff := by
    rw [leadingCoeff, hdeg (n + 1)]
  rw [h1, h2] at hcoeff
  have hpos_prod : 0 < polyInner μ (X * P n) (P (n + 1)) * (P (n + 1)).leadingCoeff := by
    rw [← hcoeff]; exact hlc n
  exact (mul_pos_iff_of_pos_right (hlc (n + 1))).mp hpos_prod

/-- Three-term recurrence `X * P n = (if n = 0 then 0 else β(n - 1)) P(n - 1) + α(n) P(n) +
β(n) P(n + 1)` for any orthonormal polynomial system `{P_n}` with `natDegree (P n) = n`. -/
theorem X_mul_eq_three_term {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n) (n : ℕ) :
    X * P n = C (if n = 0 then 0 else jacobiRecBeta μ P (n - 1)) * P (n - 1) +
      C (jacobiRecAlpha μ P n) * P n + C (jacobiRecBeta μ P n) * P (n + 1) := by
  have hXP_deg : (X * P n).natDegree = n + 1 := by
    rw [natDegree_X_mul (hP.ne_zero n), hdeg n]
  have hexp := poly_eq_sum_of_isOrthonormalPolySystem hP hdeg (f := X * P n) hXP_deg.le
  have hband := isBanded_infJacobiMatrix hP hdeg
  cases n with
  | zero =>
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_one]
    simp [jacobiRecAlpha_def, jacobiRecBeta_def]
  | succ m =>
    rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hlow : ∑ k ∈ Finset.range m, C (polyInner μ (X * P (m + 1)) (P k)) * P k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      have hz := hband k (m + 1) (Or.inr (by omega))
      rw [infJacobiMatrix_def] at hz
      rw [hz, map_zero, zero_mul]
    rw [hlow, zero_add]
    have hsym : polyInner μ (X * P (m + 1)) (P m) = jacobiRecBeta μ P m := by
      rw [← infJacobiMatrix_def, infJacobiMatrix_super_diag]
    simp [jacobiRecAlpha_def, jacobiRecBeta_def, hsym, add_assoc]

private lemma polyInner_X_pow_mul_eq_pow_infJacobiMatrix (hfin : HasFiniteMoments μ)
    {P : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n)
    (k m n : ℕ) :
    polyInner μ (X ^ m * P n) (P k) = InfiniteMatrix.pow (infJacobiMatrix μ P) m k n := by
  have hband := isBanded_infJacobiMatrix hP hdeg
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, InfiniteMatrix.pow_zero, InfiniteMatrix.id_apply,
      hP.polyInner_eq]
    by_cases hkn : k = n
    · simp [hkn]
    · simp [hkn, Ne.symm hkn]
  | succ m ih =>
    rw [InfiniteMatrix.pow_succ, InfiniteMatrix.mul_apply, pow_succ, mul_assoc]
    have hrec : X * P n = ∑ r ∈ Finset.Icc (n - 1) (n + 1),
        C (infJacobiMatrix μ P r n) * P r := by
      rw [poly_eq_sum_of_isOrthonormalPolySystem hP hdeg (f := X * P n)
        (natDegree_mul_le.trans (by rw [natDegree_X, hdeg n, add_comm]))]
      symm
      refine Finset.sum_subset (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega) fun r hr hnot ↦ ?_
      rw [Finset.mem_range] at hr; rw [Finset.mem_Icc] at hnot
      have hz := hband r n (by omega)
      rw [hz, map_zero, zero_mul]
    rw [hrec, Finset.mul_sum, polyInner_sum_left hfin]
    have hsum_eq : ∑ r ∈ Finset.Icc (n - 1) (n + 1),
        polyInner μ (X ^ m * (C (infJacobiMatrix μ P r n) * P r)) (P k) =
        ∑ r ∈ Finset.Icc (n - 1) (n + 1),
          InfiniteMatrix.pow (infJacobiMatrix μ P) m k r * infJacobiMatrix μ P r n := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_left_comm, polyInner_C_mul_left, ih r, mul_comm]
    rw [hsum_eq]
    symm
    refine InfiniteMatrix.mul_eq_sum_of_support_subset _ _ fun r hr ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    exact hr (by simp [hband r n (by omega)])

/-- Matrix entry identity `⟨q * P n, P k⟩_μ = (q(J(μ)))_{k, n}`. -/
theorem polyInner_mul_eq_evalPoly_infJacobiMatrix (hfin : HasFiniteMoments μ) {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n)
    (q : ℝ[X]) (k n : ℕ) :
    polyInner μ (q * P n) (P k) = InfiniteMatrix.evalPoly q (infJacobiMatrix μ P) k n := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [add_mul, polyInner_add_left hfin, ih₁, ih₂, InfiniteMatrix.evalPoly_add]; rfl
  | monomial m a =>
    have hpow_eval : InfiniteMatrix.evalPoly (Polynomial.monomial m a) (infJacobiMatrix μ P) k n =
        a * InfiniteMatrix.pow (infJacobiMatrix μ P) m k n := by
      rw [InfiniteMatrix.evalPoly_eq_sum_of_le (Polynomial.monomial m a) _
          (natDegree_monomial_le _),
        Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single m]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    rw [hpow_eval, ← C_mul_X_pow_eq_monomial, mul_assoc, polyInner_C_mul_left,
      polyInner_X_pow_mul_eq_pow_infJacobiMatrix hfin hP hdeg k m n]

/-- Action of multiplying `P n` by a polynomial `q : ℝ[X]` in the orthonormal basis `{P_k}`:
`q * P n = ∑ᶠ k, q(J(μ))_{k, n} P_k`. -/
theorem poly_mul_eq_finsum_evalPoly_infJacobiMatrix (hfin : HasFiniteMoments μ) {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n)
    (q : ℝ[X]) (n : ℕ) :
    q * P n = ∑ᶠ k : ℕ, C (InfiniteMatrix.evalPoly q (infJacobiMatrix μ P) k n) * P k := by
  have hdeg_le : (q * P n).natDegree ≤ q.natDegree + n :=
    natDegree_mul_le.trans (by rw [hdeg n])
  rw [poly_eq_sum_of_isOrthonormalPolySystem hP hdeg (f := q * P n) hdeg_le]
  simp_rw [polyInner_mul_eq_evalPoly_infJacobiMatrix hfin hP hdeg q _ n]
  symm
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  have hlt : q.natDegree + n < k := by omega
  have hz := polyInner_eq_zero_of_natDegree_lt hP hdeg (lt_of_le_of_lt hdeg_le hlt)
  rw [polyInner_mul_eq_evalPoly_infJacobiMatrix hfin hP hdeg q k n] at hz
  exact hk (by simp [hz])

end JacobiTheory

/-! ### 4. Polynomial weight modification, raising matrix, and Jacobi relation -/

/-- Borel measure modified by a polynomial weight `φ : ℝ[X]`, defined by
`d(φ μ)(x) = φ⁺(x) dμ(x)`. -/
def modifyMeasureByPoly (μ : Measure ℝ) (φ : ℝ[X]) : Measure ℝ :=
  μ.withDensity fun x ↦ ENNReal.ofReal (φ.eval x)

theorem modifyMeasureByPoly_def (μ : Measure ℝ) (φ : ℝ[X]) :
    modifyMeasureByPoly μ φ = μ.withDensity fun x ↦ ENNReal.ofReal (φ.eval x) := rfl

section WeightModification

variable {μ : Measure ℝ}

/-- Polynomial weight modification preserves finite moments when `μ` has finite moments. -/
theorem hasFiniteMoments_modifyMeasureByPoly (hμ : HasFiniteMoments μ) (φ : ℝ[X]) :
    HasFiniteMoments (modifyMeasureByPoly μ φ) := by
  rw [hasFiniteMoments_iff]
  intro n
  rw [modifyMeasureByPoly_def, integrable_withDensity_iff
    φ.continuous.measurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_eval_of_hasFiniteMoments hμ (X ^ n * φ)).mono
    ((continuous_pow n).measurable.mul
      φ.continuous.measurable.ennreal_ofReal.ennreal_toReal).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, eval_mul, eval_pow, eval_X, abs_mul, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_total 0 (φ.eval x) with h | h
  · rw [ENNReal.toReal_ofReal h]; exact le_abs_self _
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero]; exact abs_nonneg _

/-- Inner product identity for polynomial weight modification when `φ ≥ 0` almost everywhere:
`⟨f, g⟩_{φ μ} = ⟨φ * f, g⟩_μ`. -/
theorem polyInner_modifyMeasureByPoly {φ : ℝ[X]} (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) (f g : ℝ[X]) :
    polyInner (modifyMeasureByPoly μ φ) f g = polyInner μ (φ * f) g := by
  rw [polyInner_def, modifyMeasureByPoly_def,
    integral_withDensity_eq_integral_toReal_smul φ.continuous.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    polyInner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal hx, eval_mul]; ring

/-- Modifying a polynomial-positive-definite measure by a nonzero polynomial `φ` that is
nonnegative `μ`-a.e. yields a polynomial-positive-definite measure. -/
theorem isPolyPosDefMeasure_modifyMeasureByPoly (hμ : IsPolyPosDefMeasure μ) {φ : ℝ[X]}
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) (hφ_ne : φ ≠ 0) :
    IsPolyPosDefMeasure (modifyMeasureByPoly μ φ) := by
  refine ⟨hasFiniteMoments_modifyMeasureByPoly hμ.hasFiniteMoments φ, fun q hq ↦ ?_⟩
  rw [polyInner_modifyMeasureByPoly hφ]
  have hpos_ae : ∀ᵐ x ∂μ, 0 ≤ (φ * q).eval x * q.eval x :=
    hφ.mono fun x hx ↦ by rw [eval_mul, mul_assoc]; exact mul_nonneg hx (mul_self_nonneg _)
  have hnonneg : 0 ≤ polyInner μ (φ * q) q := by
    rw [polyInner_def]
    exact MeasureTheory.integral_nonneg_of_ae hpos_ae
  refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
  rw [polyInner_def] at heq
  have hae0 : (fun x ↦ (φ * q).eval x * q.eval x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hpos_ae
      (integrable_mul_eval_of_hasFiniteMoments hμ.hasFiniteMoments (φ * q) q)).mp heq.symm
  have hae_sq : (fun x ↦ (φ * q).eval x * (φ * q).eval x) =ᵐ[μ] 0 :=
    hae0.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [eval_mul] at hx ⊢
      calc φ.eval x * q.eval x * (φ.eval x * q.eval x)
          = φ.eval x * (φ.eval x * q.eval x * q.eval x) := by ring
        _ = 0 := by rw [hx, mul_zero]
  have hzero : polyInner μ (φ * q) (φ * q) = 0 := by
    rw [polyInner_def, integral_congr_ae hae_sq]
    simp
  exact (hμ.polyInner_pos (mul_ne_zero hφ_ne hq)).ne' hzero

/-- Weight modification by an even polynomial preserves measure evenness. -/
theorem isEvenMeasure_modifyMeasureByPoly (heven : IsEvenMeasure μ) {φ : ℝ[X]}
    (hφ : φ.comp (-X) = φ) :
    IsEvenMeasure (modifyMeasureByPoly μ φ) := by
  rw [IsEvenMeasure, modifyMeasureByPoly_def]
  have hmap := MeasurableEquiv.map_withDensity (MeasurableEquiv.neg ℝ) μ
    (fun x ↦ ENNReal.ofReal (φ.eval x))
  have hcoe : (Neg.neg : ℝ → ℝ) = ⇑(MeasurableEquiv.neg ℝ) := rfl
  rw [hcoe, hmap, ← hcoe, heven]
  congr 1
  funext y
  have hev : φ.eval (-y) = φ.eval y := by
    simpa [eval_comp] using congrArg (fun p : ℝ[X] ↦ p.eval y) hφ
  simp [hev]

end WeightModification

/-- Raising matrix `R` relating an orthonormal system `P` for `μ` to an orthonormal system `Q`
for `modifyMeasureByPoly μ φ`: `R_{k, n} = ⟨P n, Q k⟩_{φ μ}` so that `P = Q R`. -/
def raisingMatrix (μ : Measure ℝ) (φ : ℝ[X]) (P Q : ℕ → ℝ[X]) (k n : ℕ) : ℝ :=
  polyInner (modifyMeasureByPoly μ φ) (P n) (Q k)

theorem raisingMatrix_def (μ : Measure ℝ) (φ : ℝ[X]) (P Q : ℕ → ℝ[X]) (k n : ℕ) :
    raisingMatrix μ φ P Q k n = polyInner (modifyMeasureByPoly μ φ) (P n) (Q k) := rfl

/-- Modified Gram matrix `Φ` with entries `Φ_{k, n} = ⟨P k, P n⟩_{φ μ}`. -/
def modifiedGramMatrix (μ : Measure ℝ) (φ : ℝ[X]) (P : ℕ → ℝ[X]) (k n : ℕ) : ℝ :=
  polyInner (modifyMeasureByPoly μ φ) (P k) (P n)

theorem modifiedGramMatrix_def (μ : Measure ℝ) (φ : ℝ[X]) (P : ℕ → ℝ[X]) (k n : ℕ) :
    modifiedGramMatrix μ φ P k n = polyInner (modifyMeasureByPoly μ φ) (P k) (P n) := rfl

section RaisingMatrix

variable {μ : Measure ℝ}

/-- Integral identity `R_{k, n} = ⟨P n, φ * Q k⟩_μ` whenever `φ ≥ 0` almost everywhere. -/
theorem raisingMatrix_eq_polyInner_mul {φ : ℝ[X]} (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x)
    (P Q : ℕ → ℝ[X]) (k n : ℕ) :
    raisingMatrix μ φ P Q k n = polyInner μ (P n) (φ * Q k) := by
  rw [raisingMatrix_def, polyInner_modifyMeasureByPoly hφ, polyInner_mul_left_comm]

/-- `raisingMatrix` is upper triangular (`R_{k, n} = 0` whenever `n < k`). -/
theorem raisingMatrix_eq_zero_of_lt {φ : ℝ[X]}
    {P Q : ℕ → ℝ[X]} (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n)
    {k n : ℕ} (hnk : n < k) :
    raisingMatrix μ φ P Q k n = 0 := by
  rw [raisingMatrix_def]
  exact polyInner_eq_zero_of_natDegree_lt hQ hdegQ (by rw [hdegP n]; exact hnk)

/-- Bandedness of the raising matrix `R` with bandwidths `(0, deg φ)`. -/
theorem isBanded_raisingMatrix {φ : ℝ[X]}
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) :
    InfiniteMatrix.IsBanded (raisingMatrix μ φ P Q) 0 φ.natDegree := by
  intro k n hkn
  rcases hkn with hnk | hdeg_lt
  · exact raisingMatrix_eq_zero_of_lt hQ hdegP hdegQ (by omega)
  · rw [raisingMatrix_eq_polyInner_mul hφ, polyInner_comm]
    refine polyInner_eq_zero_of_natDegree_lt hP hdegP ?_
    exact natDegree_mul_le.trans_lt (by rw [hdegQ k]; omega)

/-- Expansion `P n = ∑_{k=0}^{n} R_{k, n} Q k`. -/
theorem poly_eq_sum_range_raisingMatrix (φ : ℝ[X])
    {P Q : ℕ → ℝ[X]} (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) (n : ℕ) :
    P n = ∑ k ∈ Finset.range (n + 1), C (raisingMatrix μ φ P Q k n) * Q k :=
  poly_eq_sum_of_isOrthonormalPolySystem hQ hdegQ (hdegP n).le

/-- Banded expansion `P n = ∑_{k = n - deg φ}^{n} R_{k, n} Q k`. -/
theorem poly_eq_sum_raisingMatrix {φ : ℝ[X]}
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) (n : ℕ) :
    P n = ∑ k ∈ Finset.Icc (n - φ.natDegree) n, C (raisingMatrix μ φ P Q k n) * Q k := by
  rw [poly_eq_sum_range_raisingMatrix φ hQ hdegP hdegQ n]
  symm
  refine Finset.sum_subset (fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
  rw [(isBanded_raisingMatrix hφ hP hQ hdegP hdegQ) k n (by omega), map_zero, zero_mul]

/-- Positivity of the diagonal entries `R_{n, n} > 0` when `P` and `Q` have positive leading
coefficients. -/
theorem raisingMatrix_diag_pos (φ : ℝ[X])
    {P Q : ℕ → ℝ[X]} (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n)
    (hlcP : ∀ n, 0 < (P n).leadingCoeff) (hlcQ : ∀ n, 0 < (Q n).leadingCoeff) (n : ℕ) :
    0 < raisingMatrix μ φ P Q n n := by
  have hexp := congrArg (fun f : ℝ[X] ↦ f.coeff n)
    (poly_eq_sum_range_raisingMatrix φ hQ hdegP hdegQ n)
  rw [finsetSum_coeff, Finset.sum_range_succ,
    Finset.sum_eq_zero fun k hk ↦ by
      rw [coeff_C_mul,
        coeff_eq_zero_of_natDegree_lt (by rw [hdegQ k]; exact Finset.mem_range.mp hk), mul_zero],
    zero_add, coeff_C_mul] at hexp
  have h1 : (P n).coeff n = (P n).leadingCoeff := by rw [leadingCoeff, hdegP n]
  have h2 : (Q n).coeff n = (Q n).leadingCoeff := by rw [leadingCoeff, hdegQ n]
  rw [h1, h2] at hexp
  have hprod : 0 < raisingMatrix μ φ P Q n n * (Q n).leadingCoeff := by
    rw [← hexp]; exact hlcP n
  exact (mul_pos_iff_of_pos_right (hlcQ n)).mp hprod

/-- Lowering expansion `φ * Q n = ∑_{k = n}^{n + deg φ} R_{n, k} P k` (`φ Q = P Rᵀ`). -/
theorem phi_mul_eq_sum_raisingMatrix_transpose {φ : ℝ[X]}
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {P Q : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) (n : ℕ) :
    φ * Q n = ∑ k ∈ Finset.Icc n (n + φ.natDegree), C (raisingMatrix μ φ P Q n k) * P k := by
  have hdeg_le : (φ * Q n).natDegree ≤ n + φ.natDegree :=
    natDegree_mul_le.trans (by rw [hdegQ n]; omega)
  rw [poly_eq_sum_of_isOrthonormalPolySystem hP hdegP hdeg_le]
  have hterm : ∀ k : ℕ, polyInner μ (φ * Q n) (P k) = raisingMatrix μ φ P Q n k := fun k ↦ by
    rw [raisingMatrix_eq_polyInner_mul hφ, polyInner_comm]
  simp_rw [hterm]
  symm
  refine Finset.sum_subset (fun k hk ↦ by
    rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega) fun k hk hnot ↦ ?_
  rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnot
  rw [(isBanded_raisingMatrix hφ hP hQ hdegP hdegQ) n k (by omega), map_zero, zero_mul]

/-- Symmetry of the modified Gram matrix `Φ`. -/
theorem isSymm_modifiedGramMatrix (μ : Measure ℝ) (φ : ℝ[X]) (P : ℕ → ℝ[X]) :
    InfiniteMatrix.IsSymm (modifiedGramMatrix μ φ P) := fun k n ↦ by
  rw [modifiedGramMatrix_def, modifiedGramMatrix_def, polyInner_comm]

/-- Polynomial-Jacobi identity `Φ = φ(J(μ))` when `φ ≥ 0` almost everywhere. -/
theorem modifiedGramMatrix_eq_evalPoly_infJacobiMatrix (hfin : HasFiniteMoments μ) {φ : ℝ[X]}
    (hφ : ∀ᵐ x ∂μ, 0 ≤ φ.eval x) {P : ℕ → ℝ[X]}
    (hP : IsOrthonormalPolySystem μ P) (hdeg : ∀ n, (P n).natDegree = n) :
    modifiedGramMatrix μ φ P = InfiniteMatrix.evalPoly φ (infJacobiMatrix μ P) := by
  funext k n
  rw [modifiedGramMatrix_def, polyInner_modifyMeasureByPoly hφ,
    polyInner_mul_eq_evalPoly_infJacobiMatrix hfin hP hdeg]
  exact InfiniteMatrix.isSymm_evalPoly (isSymm_infJacobiMatrix μ P)
    (isBanded_infJacobiMatrix hP hdeg).hasFiniteRowSupport φ n k

/-- Cholesky Gram factorization `Rᵀ R = Φ` relating the raising matrix `R` and the modified Gram
matrix `Φ = ⟨P, P⟩_{φ μ}`. -/
theorem transpose_raisingMatrix_mul_self (hfin : HasFiniteMoments μ) (φ : ℝ[X])
    {P Q : ℕ → ℝ[X]} (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) :
    InfiniteMatrix.mul (InfiniteMatrix.transpose (raisingMatrix μ φ P Q))
        (raisingMatrix μ φ P Q) = modifiedGramMatrix μ φ P := by
  funext k n
  have hfin_mod := hasFiniteMoments_modifyMeasureByPoly hfin φ
  have hk_exp := poly_eq_sum_range_raisingMatrix φ hQ hdegP hdegQ k
  have hn_exp := poly_eq_sum_range_raisingMatrix φ hQ hdegP hdegQ n
  rw [InfiniteMatrix.mul_eq_sum_of_support_subset _ _ (s := Finset.range (n + 1)) fun r hr ↦ by
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hnot
    rw [not_lt] at hnot
    exact hr (by simp [raisingMatrix_eq_zero_of_lt hQ hdegP hdegQ hnot])]
  rw [modifiedGramMatrix_def]
  conv_rhs => rw [hn_exp, polyInner_sum_right hfin_mod]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [InfiniteMatrix.transpose_apply, polyInner_C_mul_right, mul_comm, hk_exp,
    polyInner_sum_eq_coeff hQ]
  by_cases hrk : r < k + 1
  · simp [Finset.mem_range.mpr hrk]
  · have hkr : k < r := by omega
    simp [hrk, raisingMatrix_eq_zero_of_lt hQ hdegP hdegQ hkr]

/-- Exact intertwining relation `J(φ μ) * R = R * J(μ)` between the modified and original
Jacobi matrices. -/
theorem infJacobiMatrix_mul_raisingMatrix (hfin : HasFiniteMoments μ) (φ : ℝ[X])
    {P Q : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P)
    (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n) :
    InfiniteMatrix.mul (infJacobiMatrix (modifyMeasureByPoly μ φ) Q) (raisingMatrix μ φ P Q) =
      InfiniteMatrix.mul (raisingMatrix μ φ P Q) (infJacobiMatrix μ P) := by
  funext k n
  have hfin_mod := hasFiniteMoments_modifyMeasureByPoly hfin φ
  have hn_exp := poly_eq_sum_range_raisingMatrix φ hQ hdegP hdegQ n
  have hXP_deg : (X * P n).natDegree ≤ n + 1 :=
    natDegree_mul_le.trans (by rw [natDegree_X, hdegP n]; omega)
  have hXP_exp := poly_eq_sum_of_isOrthonormalPolySystem hP hdegP hXP_deg
  have hLHS : InfiniteMatrix.mul (infJacobiMatrix (modifyMeasureByPoly μ φ) Q)
      (raisingMatrix μ φ P Q) k n =
      polyInner (modifyMeasureByPoly μ φ) (X * P n) (Q k) := by
    rw [InfiniteMatrix.mul_eq_sum_of_support_subset _ _ (s := Finset.range (n + 1)) fun r hr ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      rw [not_lt] at hnot
      exact hr (by simp [raisingMatrix_eq_zero_of_lt hQ hdegP hdegQ hnot])]
    conv_rhs => rw [polyInner_mul_left_comm, polyInner_comm, hn_exp, polyInner_sum_right hfin_mod]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [isSymm_infJacobiMatrix (modifyMeasureByPoly μ φ) Q k r, infJacobiMatrix_def,
      polyInner_C_mul_right, polyInner_comm]; ring
  have hRHS : InfiniteMatrix.mul (raisingMatrix μ φ P Q) (infJacobiMatrix μ P) k n =
      polyInner (modifyMeasureByPoly μ φ) (X * P n) (Q k) := by
    rw [InfiniteMatrix.mul_eq_sum_of_support_subset _ _ (s := Finset.range (n + 2)) fun r hr ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      rw [not_lt] at hnot
      exact hr (by simp [isBanded_infJacobiMatrix hP hdegP r n (by omega)])]
    conv_rhs => rw [hXP_exp, polyInner_sum_left hfin_mod]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [raisingMatrix_def, polyInner_C_mul_left, infJacobiMatrix_def, mul_comm]
  rw [hLHS, hRHS]

/-- Similarity relation `J(φ μ) = R * J(μ) * R⁻¹` using `InfiniteMatrix.upperTriInv R` whenever
`P` and `Q` have positive leading coefficients. -/
theorem infJacobiMatrix_modifyMeasureByPoly_eq (hfin : HasFiniteMoments μ) (φ : ℝ[X])
    {P Q : ℕ → ℝ[X]} (hP : IsOrthonormalPolySystem μ P)
    (hQ : IsOrthonormalPolySystem (modifyMeasureByPoly μ φ) Q)
    (hdegP : ∀ n, (P n).natDegree = n) (hdegQ : ∀ n, (Q n).natDegree = n)
    (hlcP : ∀ n, 0 < (P n).leadingCoeff) (hlcQ : ∀ n, 0 < (Q n).leadingCoeff) :
    infJacobiMatrix (modifyMeasureByPoly μ φ) Q =
      InfiniteMatrix.mul (InfiniteMatrix.mul (raisingMatrix μ φ P Q) (infJacobiMatrix μ P))
        (InfiniteMatrix.upperTriInv (raisingMatrix μ φ P Q)) := by
  have htri : ∀ i j : ℕ, j < i → raisingMatrix μ φ P Q i j = 0 := fun i j hij ↦
    raisingMatrix_eq_zero_of_lt hQ hdegP hdegQ hij
  have hdiag : ∀ k : ℕ, raisingMatrix μ φ P Q k k ≠ 0 := fun k ↦
    (raisingMatrix_diag_pos φ hQ hdegP hdegQ hlcP hlcQ k).ne'
  have hrowJ := (isBanded_infJacobiMatrix hQ hdegQ).hasFiniteRowSupport
  have hcolV := InfiniteMatrix.hasFiniteColSupport_upperTriInv (raisingMatrix μ φ P Q)
  calc infJacobiMatrix (modifyMeasureByPoly μ φ) Q
      = InfiniteMatrix.mul (infJacobiMatrix (modifyMeasureByPoly μ φ) Q) InfiniteMatrix.id :=
          (InfiniteMatrix.mul_id _).symm
    _ = InfiniteMatrix.mul (infJacobiMatrix (modifyMeasureByPoly μ φ) Q)
          (InfiniteMatrix.mul (raisingMatrix μ φ P Q)
            (InfiniteMatrix.upperTriInv (raisingMatrix μ φ P Q))) := by
          rw [InfiniteMatrix.mul_upperTriInv htri hdiag]
    _ = InfiniteMatrix.mul
          (InfiniteMatrix.mul (infJacobiMatrix (modifyMeasureByPoly μ φ) Q)
            (raisingMatrix μ φ P Q))
          (InfiniteMatrix.upperTriInv (raisingMatrix μ φ P Q)) := by
          rw [InfiniteMatrix.mul_assoc_of_row_col hrowJ hcolV]
    _ = InfiniteMatrix.mul (InfiniteMatrix.mul (raisingMatrix μ φ P Q) (infJacobiMatrix μ P))
          (InfiniteMatrix.upperTriInv (raisingMatrix μ φ P Q)) := by
          rw [infJacobiMatrix_mul_raisingMatrix hfin φ hP hQ hdegP hdegQ]

end RaisingMatrix

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Positive witness: modifying `legendreMeasure` by `X + 2` preserves polynomial positive
definiteness. -/
theorem isPolyPosDefMeasure_legendreMeasure_add_two :
    IsPolyPosDefMeasure (modifyMeasureByPoly legendreMeasure (X + C 2)) := by
  have hnonneg : ∀ᵐ x ∂legendreMeasure, 0 ≤ (X + C (2 : ℝ)).eval x := by
    filter_upwards [ae_iff.mpr (weightedIntervalMeasure_compl_Icc_eq_zero (fun _ ↦ 1) (-1) 1)]
      with x hx
    simp only [eval_add, eval_X, eval_C]
    linarith [hx.1]
  have hne : (X + C (2 : ℝ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 1) h0
    simp at hc
  exact isPolyPosDefMeasure_modifyMeasureByPoly isPolyPosDefMeasure_legendreMeasure hnonneg hne

/-- Positive witness: modifying `legendreMeasure` by `X ^ 2 + 1` preserves both polynomial
positive definiteness and evenness. -/
theorem isPolyPosDef_and_even_legendreMeasure_sq_add_one :
    IsPolyPosDefMeasure (modifyMeasureByPoly legendreMeasure (X ^ 2 + C 1)) ∧
      IsEvenMeasure (modifyMeasureByPoly legendreMeasure (X ^ 2 + C 1)) := by
  have hnonneg : ∀ᵐ x ∂legendreMeasure, 0 ≤ (X ^ 2 + C (1 : ℝ)).eval x :=
    Eventually.of_forall fun x ↦ by
      simp only [eval_add, eval_pow, eval_X, eval_C]
      positivity
  have hne : (X ^ 2 + C (1 : ℝ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0
    simp at hc
  have heven_poly : (X ^ 2 + C (1 : ℝ)).comp (-X) = X ^ 2 + C 1 := by
    simp [add_comp, pow_comp]
  exact ⟨isPolyPosDefMeasure_modifyMeasureByPoly isPolyPosDefMeasure_legendreMeasure hnonneg hne,
    isEvenMeasure_modifyMeasureByPoly isEvenMeasure_legendreMeasure heven_poly⟩

/-- Negative witness: modifying any measure by the zero polynomial destroys polynomial positive
definiteness. -/
theorem not_isPolyPosDefMeasure_modifyMeasureByPoly_zero (μ : Measure ℝ) :
    ¬ IsPolyPosDefMeasure (modifyMeasureByPoly μ 0) := by
  intro h
  have hpos := h.polyInner_pos (one_ne_zero : (1 : ℝ[X]) ≠ 0)
  rw [modifyMeasureByPoly_def] at hpos
  simp [polyInner_def] at hpos

/-- Negative witness: modifying `legendreMeasure` by `-1` yields the zero measure, hence fails
polynomial positive definiteness. -/
theorem not_isPolyPosDefMeasure_modifyMeasureByPoly_neg_one :
    ¬ IsPolyPosDefMeasure (modifyMeasureByPoly legendreMeasure (-1)) := by
  intro h
  have hpos := h.polyInner_pos (one_ne_zero : (1 : ℝ[X]) ≠ 0)
  rw [modifyMeasureByPoly_def] at hpos
  have hzero : (fun x : ℝ ↦ ENNReal.ofReal ((-1 : ℝ[X]).eval x)) = 0 := funext fun x ↦ by
    simp [ENNReal.ofReal_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  rw [hzero, withDensity_zero] at hpos
  simp [polyInner_def] at hpos

end Witnesses

end MeasureTheory

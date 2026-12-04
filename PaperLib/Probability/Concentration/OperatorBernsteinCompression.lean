module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import PaperLib.Analysis.OperatorIdeal.OperatorPowers

/-!
# Spectral Clamping and Finite-Dimensional Compression for Operator Bernstein Inequalities

Hilbert-space spectral clamping, moment-to-Laplace bounds, finite-dimensional Hilbert-basis
compression, spectral exponential compression error estimates, and Lindelöf support reduction
used to lift finite-dimensional Matrix Bernstein concentration to arbitrary real Hilbert spaces
using only standard Lean axioms:

1. `ProbabilityTheory.clampOp`: spectral clamping of self-adjoint bounded operators via the
   continuous functional calculus, with measurability, norm, even-moment, and truncation error
   bounds.
2. `ProbabilityTheory.integral_exp_smul_le_of_even_moments`: operator moment-to-Laplace inequality
   from even-moment domination.
3. `ProbabilityTheory.compF`: finite-dimensional Hilbert-basis compression into `Matrix F F ℝ`,
   with trace, order, and spectral exponential error bounds (`sum_sgn_quad_exp_compF_sub_le`).
4. `ProbabilityTheory.ae_support_and_tail_bound` and
   `ProbabilityTheory.tendsto_norm_compF_of_sum_ae`: Lindelöf support reduction and almost-sure
   convergence of compressed empirical norms.
-/

public section

noncomputable section

open Finset MeasureTheory NormedSpace ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace MatrixOrder Matrix.Norms.L2Operator Topology

namespace ProbabilityTheory

/-! ### Section 1: Spectral clamping and operator moment-to-Laplace bounds -/

section SpectralClamp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private def clampFun (M t : ℝ) : ℝ := max (-M) (min M t)

private lemma abs_clampFun_le {M : ℝ} (hM : 0 ≤ M) (t : ℝ) : |clampFun M t| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampFun_eq_self {M t : ℝ} (ht : |t| ≤ M) : clampFun M t = t := by
  have h := abs_le.mp ht; simp [clampFun, min_eq_right h.2, max_eq_right h.1]

private lemma clampFun_pow_two_mul_le {M : ℝ} (hM : 0 ≤ M) (m : ℕ) (t : ℝ) :
    (clampFun M t) ^ (2 * m) ≤ t ^ (2 * m) := by
  have habs : |clampFun M t| ≤ |t| := by
    rw [clampFun, abs_le]; rcases le_total t M with h1 | h1
    · rcases le_total (-M) t with h2 | h2
      · rw [min_eq_right h1, max_eq_right h2]; exact ⟨neg_abs_le t, le_abs_self t⟩
      · rw [min_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith)]
        constructor <;> linarith
    · rw [min_eq_left h1, max_eq_right (by linarith : -M ≤ M), abs_of_nonneg (by linarith)]
      constructor <;> linarith
  calc (clampFun M t) ^ (2 * m) = (|clampFun M t| ^ 2) ^ m := by rw [pow_mul, sq_abs]
    _ ≤ (|t| ^ 2) ^ m :=
      pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) habs 2) m
    _ = t ^ (2 * m) := by rw [sq_abs, ← pow_mul]

private lemma abs_clampFun_sub_le {M : ℝ} (hM : 0 < M) (t : ℝ) :
    |clampFun M t - t| ≤ M⁻¹ * t ^ 2 := by
  by_cases ht : |t| ≤ M
  · rw [clampFun_eq_self ht, sub_self, abs_zero]; positivity
  · push Not at ht
    have hsub : |clampFun M t - t| ≤ |t| := by
      rw [clampFun]; rcases le_total 0 t with h0 | h0
      · have hMt : M < t := by rwa [abs_of_nonneg h0] at ht
        rw [min_eq_left hMt.le, max_eq_right (by linarith : -M ≤ M),
          abs_of_nonpos (by linarith), abs_of_nonneg h0]
        linarith
      · have hMt : t < -M := by rw [abs_of_nonpos h0] at ht; linarith
        rw [min_eq_right (by linarith : t ≤ M), max_eq_left hMt.le,
          abs_of_nonneg (by linarith), abs_of_nonpos h0]
        linarith
    have h1 : 1 ≤ M⁻¹ * |t| := by rw [inv_mul_eq_div, one_le_div hM]; exact ht.le
    exact hsub.trans (by rw [← sq_abs, sq, ← mul_assoc]; nlinarith [abs_nonneg t])

/-- Spectral clamping of a bounded operator on a real Hilbert space: applies the scalar truncation
`t ↦ max (-M) (min M t)` via the continuous functional calculus when `A` is self-adjoint, and
returns `0` otherwise. -/
def clampOp (M : ℝ) (A : V →L[ℝ] V) : V →L[ℝ] V := by
  classical exact if IsSelfAdjoint A then cfc (clampFun M) A else 0

/-- Characterization of `clampOp` on a self-adjoint operator via continuous functional calculus. -/
theorem clampOp_of_isSelfAdjoint (M : ℝ) {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) :
    clampOp M A = cfc (fun t : ℝ ↦ max (-M) (min M t)) A := by
  classical simp [clampOp, hA]; rfl

/-- `clampOp` vanishes on non-self-adjoint operators. -/
theorem clampOp_of_not_isSelfAdjoint (M : ℝ) {A : V →L[ℝ] V} (hA : ¬ IsSelfAdjoint A) :
    clampOp M A = 0 := by
  classical simp [clampOp, hA]

private lemma clampOp_of_sa (M : ℝ) {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) :
    clampOp M A = cfc (clampFun M) A := by
  classical simp [clampOp, hA]

/-- The spectrally clamped operator `clampOp M A` is always self-adjoint. -/
theorem isSelfAdjoint_clampOp (M : ℝ) (A : V →L[ℝ] V) : IsSelfAdjoint (clampOp M A) := by
  classical
  unfold clampOp; split_ifs with h
  · exact cfc_predicate (clampFun M) A
  · exact IsSelfAdjoint.zero _

/-- The operator norm of `clampOp M A` is bounded by `M` whenever `0 ≤ M`. -/
theorem norm_clampOp_le {M : ℝ} (hM : 0 ≤ M) (A : V →L[ℝ] V) : ‖clampOp M A‖ ≤ M := by
  classical
  unfold clampOp; split_ifs with h
  · exact norm_cfc_le hM fun x _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_clampFun_le hM x
  · simpa using hM

private lemma spectrum_subset_Icc_norm {A : V →L[ℝ] V} :
    spectrum ℝ A ⊆ Set.Icc (-‖A‖) ‖A‖ := fun x hx ↦ by
  by_cases hnt : Nontrivial V
  · exact abs_le.mp (by simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem hx)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton (V →L[ℝ] V) := inferInstance
    simp [spectrum.of_subsingleton] at hx

/-- Spectral clamping leaves any self-adjoint operator with `‖A‖ ≤ M` unchanged. -/
theorem clampOp_eq_self_of_norm_le {M : ℝ} {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) (hAM : ‖A‖ ≤ M) : clampOp M A = A := by
  rw [clampOp_of_sa M hA]
  exact (cfc_congr fun x hx ↦ clampFun_eq_self <| abs_le.mpr
    ⟨by linarith [(spectrum_subset_Icc_norm hx).1],
     by linarith [(spectrum_subset_Icc_norm hx).2]⟩).trans (cfc_id ℝ A)

private lemma continuousOn_cfc_clampFun (M : ℝ) :
    ContinuousOn (cfc (clampFun M) : (V →L[ℝ] V) → (V →L[ℝ] V)) {A | IsSelfAdjoint A} := by
  have hc : Continuous (clampFun M) := continuous_const.max (continuous_const.min continuous_id)
  intro A₀ hA₀; let K : ℝ := ‖A₀‖ + 1
  have hB : ContinuousOn (cfc (clampFun M) : (V →L[ℝ] V) → (V →L[ℝ] V))
      {A | IsSelfAdjoint A ∧ ‖A‖ ≤ K} :=
    ContinuousOn.cfc' (isCompact_Icc (a := -K) (b := K)) (clampFun M) continuousOn_id
      (fun A hA ↦ spectrum_subset_Icc_norm.trans (Set.Icc_subset_Icc (neg_le_neg hA.2) hA.2))
      (fun A hA ↦ hA.1) hc.continuousOn
  refine (hB A₀ ⟨hA₀, by linarith⟩).mono_of_mem_nhdsWithin (Metric.mem_nhdsWithin_iff.mpr
    ⟨1, zero_lt_one, fun A hA ↦ ⟨hA.2, ?_⟩⟩)
  have hd : ‖A - A₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hA.1
  linarith [norm_sub_norm_le A A₀]

/-- `clampOp M` is Borel measurable on `V →L[ℝ] V`. -/
theorem measurable_clampOp [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)] (M : ℝ) :
    Measurable (clampOp M : (V →L[ℝ] V) → (V →L[ℝ] V)) := by
  classical
  let S : Set (V →L[ℝ] V) := {A | IsSelfAdjoint A}
  have hS : IsClosed S := isClosed_eq continuous_star continuous_id
  refine measurable_of_isClosed fun C hC ↦ ?_
  have hpre : (clampOp M : (V →L[ℝ] V) → (V →L[ℝ] V)) ⁻¹' C =
      (S ∩ (cfc (clampFun M)) ⁻¹' C) ∪ (Sᶜ ∩ if (0 : V →L[ℝ] V) ∈ C then Set.univ else ∅) := by
    ext A; by_cases hA : IsSelfAdjoint A
    · simp [clampOp, S, hA]
    · by_cases h0 : (0 : V →L[ℝ] V) ∈ C <;> simp [clampOp, S, hA, h0]
  rw [hpre]
  exact ((continuousOn_cfc_clampFun M).preimage_isClosed_of_isClosed hS hC).measurableSet.union
    (hS.measurableSet.compl.inter (by split_ifs <;> simp))

/-- Composing an almost-surely self-adjoint strongly measurable random operator with `clampOp M`
preserves almost-everywhere strong measurability. -/
theorem aestronglyMeasurable_clampOp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [MeasurableSpace (V →L[ℝ] V)] [BorelSpace (V →L[ℝ] V)]
    {X : Ω → (V →L[ℝ] V)} (hX : AEStronglyMeasurable X μ)
    (hXs : ∀ᵐ ω ∂μ, IsSelfAdjoint (X ω)) (M : ℝ) :
    AEStronglyMeasurable (fun ω ↦ clampOp M (X ω)) μ := by
  rw [aestronglyMeasurable_iff_aemeasurable_separable]
  refine ⟨(measurable_clampOp M).comp_aemeasurable hX.aemeasurable, ?_⟩
  obtain ⟨t, ht_sep, hXt⟩ := hX.isSeparable_ae_range
  let S : Set (V →L[ℝ] V) := {A | IsSelfAdjoint A}
  have hS : IsClosed S := isClosed_eq continuous_star continuous_id
  have : TopologicalSpace.SeparableSpace ↥(t ∩ S) :=
    (ht_sep.mono Set.inter_subset_left).separableSpace
  obtain ⟨d, hd_cnt, hd_dense⟩ := TopologicalSpace.exists_countable_dense ↥(t ∩ S)
  let c : Set (V →L[ℝ] V) := Subtype.val '' d
  have hc_sub : c ⊆ S := by rintro _ ⟨x, -, rfl⟩; exact x.2.2
  refine ⟨closure (cfc (clampFun M) '' c),
    ⟨cfc (clampFun M) '' c, (hd_cnt.image _).image _, subset_rfl⟩, ?_⟩
  filter_upwards [hXt, hXs] with ω hωt hωs
  rw [clampOp_of_sa M hωs]
  exact ((continuousOn_cfc_clampFun M).mono (closure_minimal hc_sub hS)).image_closure
    ⟨X ω, image_closure_subset_closure_image continuous_subtype_val
      (Set.mem_image_of_mem _ (hd_dense ⟨X ω, ⟨hωt, hωs⟩⟩)), rfl⟩

/-- Even powers of `clampOp M A` are dominated by the corresponding even powers of `A` in the
Loewner order. -/
theorem clampOp_pow_two_mul_le {M : ℝ} (hM : 0 ≤ M) (m : ℕ) {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) : (clampOp M A) ^ (2 * m) ≤ A ^ (2 * m) := by
  have hc : Continuous (clampFun M) := continuous_const.max (continuous_const.min continuous_id)
  rw [clampOp_of_sa M hA, ← cfc_pow (clampFun M) (2 * m) A hc.continuousOn hA,
    ← cfc_pow_id (R := ℝ) A (2 * m) hA]
  exact cfc_mono (fun x _ ↦ clampFun_pow_two_mul_le hM m x)
    (hc.pow (2 * m)).continuousOn (continuous_pow (2 * m)).continuousOn

/-- Two-sided Loewner error bound `-(M⁻¹ • A ^ 2) ≤ clampOp M A - A ≤ M⁻¹ • A ^ 2` for spectral
clamping of a self-adjoint operator. -/
theorem clampOp_sub_bounds {M : ℝ} (hM : 0 < M) {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) :
    -(M⁻¹ • A ^ 2) ≤ clampOp M A - A ∧ clampOp M A - A ≤ M⁻¹ • A ^ 2 := by
  have hc : Continuous (clampFun M) := continuous_const.max (continuous_const.min continuous_id)
  have hsub : clampOp M A - A = cfc (fun t ↦ clampFun M t - t) A := by
    rw [clampOp_of_sa M hA, cfc_sub (f := clampFun M) (g := fun t ↦ t) A
      hc.continuousOn continuousOn_id, cfc_id' ℝ A]
  have hsq : M⁻¹ • A ^ 2 = cfc (fun t ↦ M⁻¹ * t ^ 2) A := by
    rw [cfc_const_mul M⁻¹ (fun t : ℝ ↦ t ^ 2) A (continuous_pow 2).continuousOn,
      cfc_pow_id (R := ℝ) A 2]
  rw [hsub, hsq]
  refine ⟨?_, cfc_mono (fun x _ ↦ (le_abs_self _).trans (abs_clampFun_sub_le hM x))
    (hc.sub continuous_id).continuousOn (continuous_const.mul (continuous_pow 2)).continuousOn⟩
  rw [← cfc_neg (fun t : ℝ ↦ M⁻¹ * t ^ 2) A]
  exact cfc_mono (fun x _ ↦ neg_le.mp ((neg_le_abs _).trans (abs_clampFun_sub_le hM x)))
    (continuous_const.mul (continuous_pow 2)).neg.continuousOn (hc.sub continuous_id).continuousOn

private lemma isSelfAdjoint_pow_local {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (n : ℕ) :
    IsSelfAdjoint (A ^ n) := by
  simpa [IsSelfAdjoint, star_pow] using congrArg (· ^ n) hA

private lemma inner_pow_add_eq {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (p q : ℕ) (x : V) :
    ⟪(A ^ (p + q)) x, x⟫_ℝ = ⟪(A ^ q) x, (A ^ p) x⟫_ℝ := by
  rw [pow_add, mul_apply_eq_comp]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_pow_local hA p) _ _

/-- For a self-adjoint operator `A`, `‖A x‖ ^ 2 = ⟪x, (A ^ 2) x⟫_ℝ`. -/
theorem norm_sq_eq_inner_sq {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (x : V) :
    ‖A x‖ ^ 2 = ⟪x, (A ^ 2) x⟫_ℝ := by
  rw [real_inner_comm]
  simpa [pow_one] using ((inner_pow_add_eq hA 1 1 x).trans (real_inner_self_eq_norm_sq _)).symm

private lemma pow_two_mul_add_one_le {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) {t : ℝ} (ht : 0 < t)
    (m : ℕ) : A ^ (2 * m + 1) ≤ (t / 2) • A ^ (2 * m) + (1 / (2 * t)) • A ^ (2 * m + 2) := by
  set B := (t / 2) • A ^ (2 * m) + (1 / (2 * t)) • A ^ (2 * m + 2) - A ^ (2 * m + 1)
  suffices hB : B.IsPositive from sub_nonneg.mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hB)
  have hsa : IsSelfAdjoint B := IsSelfAdjoint.sub (IsSelfAdjoint.add
    (IsSelfAdjoint.smul (star_trivial _) (isSelfAdjoint_pow_local hA _))
    (IsSelfAdjoint.smul (star_trivial _) (isSelfAdjoint_pow_local hA _)))
    (isSelfAdjoint_pow_local hA _)
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  simp only [B, sub_apply, add_apply, smul_apply, inner_sub_left, inner_add_left, inner_smul_left,
    RCLike.conj_to_real]
  rw [show ⟪(A ^ (2 * m)) x, x⟫_ℝ = ‖(A ^ m) x‖ ^ 2 by
      rw [two_mul, inner_pow_add_eq hA m m x, real_inner_self_eq_norm_sq],
    show ⟪(A ^ (2 * m + 2)) x, x⟫_ℝ = ‖(A ^ (m + 1)) x‖ ^ 2 by
      rw [show 2 * m + 2 = (m + 1) + (m + 1) by omega,
        inner_pow_add_eq hA (m + 1) (m + 1) x, real_inner_self_eq_norm_sq],
    show ⟪(A ^ (2 * m + 1)) x, x⟫_ℝ = ⟪(A ^ (m + 1)) x, (A ^ m) x⟫_ℝ by
      rw [show 2 * m + 1 = m + (m + 1) by omega, inner_pow_add_eq hA m (m + 1) x]]
  have hcs := real_inner_le_norm ((A ^ (m + 1)) x) ((A ^ m) x)
  have hsq : 0 ≤ (t * ‖(A ^ m) x‖ - ‖(A ^ (m + 1)) x‖) ^ 2 / (2 * t) := by positivity
  have hid : (t * ‖(A ^ m) x‖ - ‖(A ^ (m + 1)) x‖) ^ 2 / (2 * t) =
      t / 2 * ‖(A ^ m) x‖ ^ 2 + 1 / (2 * t) * ‖(A ^ (m + 1)) x‖ ^ 2 -
        ‖(A ^ (m + 1)) x‖ * ‖(A ^ m) x‖ := by field_simp [ht.ne']; ring
  linarith

private lemma tsum_le_tsum_clm {f g : ℕ → (V →L[ℝ] V)} (hf : Summable f) (hg : Summable g)
    (hle : ∀ n, f n ≤ g n) : ∑' n, f n ≤ ∑' n, g n := by
  have hcl : IsClosed {A : V →L[ℝ] V | (0 : V →L[ℝ] V) ≤ A} := by
    have heq : {A : V →L[ℝ] V | (0 : V →L[ℝ] V) ≤ A} =
        {A : V →L[ℝ] V | IsSelfAdjoint A} ∩ ⋂ x : V, {A : V →L[ℝ] V | 0 ≤ ⟪A x, x⟫_ℝ} := by
      ext A; simp only [Set.mem_ofPred_eq, ContinuousLinearMap.nonneg_iff_isPositive,
        Set.mem_inter_iff, Set.mem_iInter, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      exact ⟨fun h ↦ ⟨h.1, fun x ↦ by
          simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using h.2 x⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x ↦ by
          simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using h2 x⟩⟩
    rw [heq]
    exact (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun x ↦
      isClosed_le continuous_const
        ((ContinuousLinearMap.apply ℝ V x).continuous.inner continuous_const))
  rw [← sub_nonneg]
  exact hcl.mem_of_tendsto (hg.hasSum.sub hf.hasSum).tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun n _ ↦ sub_nonneg.mpr (hle n))

omit [CompleteSpace V] in
/-- Power-norm bound `‖A ^ k‖ ≤ M ^ k` for all `k : ℕ` (including `k = 0`) when `‖A‖ ≤ M`. -/
theorem norm_pow_clm_le_exact {A : V →L[ℝ] V} {M : ℝ} (hAM : ‖A‖ ≤ M) (k : ℕ) :
    ‖A ^ k‖ ≤ M ^ k := by
  rcases k with _ | k
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact (norm_pow_le' A (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg _) hAM _)

/-- Operator moment-to-Laplace bound: if a bounded self-adjoint random operator `Y` has mean
dominated by `a • V_op` and even moments dominated by `(((2 * m)! * R ^ (2 * m - 2)) / 2) • V_op`,
then for `0 ≤ θ₀` with `θ₀ * R < 1`,
`∫ ω, exp (θ₀ • Y ω) ∂μ ≤ 1 + (θ₀ * a + (3 / 2) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) • V_op`. -/
theorem integral_exp_smul_le_of_even_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → (V →L[ℝ] V)}
    (hY_asm : AEStronglyMeasurable Y μ) (hYs : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y ω))
    {M : ℝ} (hYb : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ M) {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive)
    {a R : ℝ} (hR : 0 < R) (hmean : ∫ ω, Y ω ∂μ ≤ a • V_op)
    (hmom : ∀ (m : ℕ), 1 ≤ m →
      ∫ ω, (Y ω) ^ (2 * m) ∂μ ≤ (((Nat.factorial (2 * m) : ℝ) * R ^ (2 * m - 2)) / 2) • V_op)
    {θ₀ : ℝ} (hθ₀ : 0 ≤ θ₀) (hθR : θ₀ * R < 1) :
    ∫ ω, exp (θ₀ • Y ω) ∂μ ≤
      1 + (θ₀ * a + (3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) • V_op := by
  have hYpow_int (n : ℕ) : Integrable (fun ω ↦ (Y ω) ^ n) μ :=
    Integrable.of_bound ((continuous_pow n).comp_aestronglyMeasurable hY_asm) (max 1 M ^ n)
      (by
        filter_upwards [hYb] with ω hω
        exact norm_pow_clm_le_exact (hω.trans (le_max_right 1 M)) n)
  let F : ℕ → Ω → (V →L[ℝ] V) := fun n ω ↦ ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) • (Y ω) ^ n
  have hF_int (n : ℕ) : Integrable (F n) μ :=
    Integrable.smul ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) (hYpow_int n)
  have hF_sum : Summable (fun n ↦ ∫ ω, ‖F n ω‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ by
      refine (integral_mono_ae (hF_int n).norm
        (integrable_const ((n.factorial : ℝ)⁻¹ * (θ₀ * max 1 M) ^ n)) ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
      filter_upwards [hYb] with ω hω
      rw [show F n ω = ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) • (Y ω) ^ n from rfl, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_pow_clm_le_exact (hω.trans (le_max_right 1 M)) n) (by positivity)) (by positivity))
      (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (θ₀ * max 1 M))
  have hint_eq : ∫ ω, exp (θ₀ • Y ω) ∂μ = ∑' n : ℕ, ∫ ω, F n ω ∂μ := by
    simp_rw [NormedSpace.exp_eq_tsum ℝ, smul_pow, smul_smul]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hsum_int : Summable (fun n : ℕ ↦ ∫ ω, F n ω ∂μ) :=
    Summable.of_norm_bounded (g := fun n ↦ ∫ ω, ‖F n ω‖ ∂μ) hF_sum
      (fun n ↦ norm_integral_le_integral_norm _)
  have hsplit : ∑' n : ℕ, ∫ ω, F n ω ∂μ =
      (∫ ω, F 0 ω ∂μ) + (∫ ω, F 1 ω ∂μ) + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ := by
    rw [hsum_int.tsum_eq_zero_add]
    have h1 := (hsum_int.comp_injective (add_left_injective 1)).tsum_eq_zero_add
    change ∑' b : ℕ, ∫ ω, F (b + 1) ω ∂μ = (∫ ω, F 1 ω ∂μ) + ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ at h1
    rw [h1, add_assoc]
  have h1 : ∫ ω, F 1 ω ∂μ ≤ (θ₀ * a) • V_op := by
    rw [show ∫ ω, F 1 ω ∂μ = θ₀ • ∫ ω, Y ω ∂μ by simp [F, integral_smul], mul_smul]
    exact smul_le_smul_of_nonneg_left hmean hθ₀
  have hV_nn : (0 : V →L[ℝ] V) ≤ V_op := ContinuousLinearMap.nonneg_iff_isPositive.mpr hV_pos
  have htail_term (k : ℕ) :
      ∫ ω, F (k + 2) ω ∂μ ≤ (((3 / 2 : ℝ) * θ₀ ^ 2 / 2) * (θ₀ * R) ^ k) • V_op := by
    rw [show ∫ ω, F (k + 2) ω ∂μ =
        (((k + 2).factorial : ℝ)⁻¹ * θ₀ ^ (k + 2)) • ∫ ω, (Y ω) ^ (k + 2) ∂μ by
      simp [F, integral_smul]]
    have hpow_bd : ∫ ω, (Y ω) ^ (k + 2) ∂μ ≤
        ((3 / 2 : ℝ) * (((k + 2).factorial : ℝ) * R ^ k / 2)) • V_op := by
      rcases Nat.even_or_odd (k + 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm1 : 1 ≤ m := by omega
        rw [show k + 2 = 2 * m by omega, show k = 2 * m - 2 by omega]
        refine (hmom m hm1).trans ?_; rw [← sub_nonneg, ← sub_smul]
        exact smul_nonneg (by linarith [show (0 : ℝ) ≤ (Nat.factorial (2 * m) : ℝ) *
          R ^ (2 * m - 2) / 2 by positivity]) hV_nn
      · have hm1 : 1 ≤ m := by omega
        set t : ℝ := ((2 * m + 1 : ℕ) : ℝ) * R; have ht : 0 < t := by positivity
        have hi1 : Integrable (fun ω ↦ (t / 2) • (Y ω) ^ (2 * m)) μ :=
          Integrable.smul (t / 2) (hYpow_int (2 * m))
        have hi2 : Integrable (fun ω ↦ (1 / (2 * t)) • (Y ω) ^ (2 * m + 2)) μ :=
          Integrable.smul (1 / (2 * t)) (hYpow_int (2 * m + 2))
        have hint_le := ContinuousLinearMap.integral_le_integral_of_ae_le (hYpow_int (2 * m + 1))
          (hi1.add hi2) (by filter_upwards [hYs] with ω hω; exact pow_two_mul_add_one_le hω ht m)
        simp only [Pi.add_apply] at hint_le
        rw [integral_add hi1 hi2, integral_smul, integral_smul] at hint_le
        rw [show k + 2 = 2 * m + 1 by omega]
        refine (hint_le.trans (add_le_add
          (smul_le_smul_of_nonneg_left (hmom m hm1) (by positivity))
          (smul_le_smul_of_nonneg_left (show ∫ ω, (Y ω) ^ (2 * m + 2) ∂μ ≤
            (((Nat.factorial (2 * (m + 1)) : ℝ) * R ^ (2 * (m + 1) - 2)) / 2) • V_op by
              simpa [Nat.mul_add] using hmom (m + 1) (by omega)) (by positivity)))).trans ?_
        rw [smul_smul, smul_smul, ← add_smul, ← sub_nonneg, ← sub_smul]
        refine smul_nonneg ?_ hV_nn
        have hfac1 : ((2 * m + 1).factorial : ℝ) =
            ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hfac2 : ((2 * (m + 1)).factorial : ℝ) =
            ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have hR1 : R * R ^ (2 * m - 2) = R ^ k := by
          rw [← pow_succ', show 2 * m - 2 + 1 = k by omega]
        have hR2 : R ^ (2 * (m + 1) - 2) = R * R ^ k := by
          rw [← pow_succ', show k + 1 = 2 * (m + 1) - 2 by omega]
        have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
        have hterm1 : (t / 2) * (((2 * m).factorial : ℝ) * R ^ (2 * m - 2) / 2) =
            ((2 * m + 1).factorial : ℝ) * R ^ k / 4 := by
          simp only [t]; rw [hfac1, ← hR1]; ring
        have hterm2 : (1 / (2 * t)) * (((2 * (m + 1)).factorial : ℝ) *
            R ^ (2 * (m + 1) - 2) / 2) ≤ ((2 * m + 1).factorial : ℝ) * R ^ k / 2 := by
          simp only [t]; rw [hfac2, hR2]
          have hfac_nn : (0 : ℝ) ≤ ((2 * m + 1).factorial : ℝ) * R ^ k := by positivity
          rw [show (1 / (2 * (((2 * m + 1 : ℕ) : ℝ) * R))) *
              ((((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ)) * (R * R ^ k) / 2) =
              (((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) *
                (((2 * m + 1).factorial : ℝ) * R ^ k / 4) by
            field_simp [hR.ne', h2m1_pos.ne']; ring]
          have hdiv : ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ≤ 2 :=
            (div_le_iff₀ h2m1_pos).mpr (by push_cast; linarith)
          nlinarith
        linarith
    refine (smul_le_smul_of_nonneg_left hpow_bd (by positivity)).trans_eq ?_
    rw [smul_smul]; congr 1
    have hfac_pos : ((k + 2).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [pow_add, mul_pow]; field_simp [hfac_pos]
  have hgeom : HasSum (fun k : ℕ ↦ ((3 / 2 : ℝ) * θ₀ ^ 2 / 2) * (θ₀ * R) ^ k)
      ((3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) := by
    have h := (hasSum_geometric_of_lt_one (by positivity) hθR).mul_left ((3 / 2 : ℝ) * θ₀ ^ 2 / 2)
    convert h using 1; field_simp [sub_ne_zero.mpr hθR.ne']
  have htail_sum :
      ∑' k : ℕ, ∫ ω, F (k + 2) ω ∂μ ≤ ((3 / 2 : ℝ) * θ₀ ^ 2 / (2 * (1 - θ₀ * R))) • V_op := by
    have hRHS := hgeom.smul_const V_op; rw [← hRHS.tsum_eq]
    exact tsum_le_tsum_clm (hsum_int.comp_injective (add_left_injective 2)) hRHS.summable htail_term
  rw [hint_eq, hsplit, show ∫ ω, F 0 ω ∂μ = 1 by simp [F], add_smul, add_assoc]
  exact add_le_add le_rfl (add_le_add h1 htail_sum)

end SpectralClamp

/-! ### Section 2: Finite-dimensional compression and spectral exponential error -/

section Compression

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private lemma basis_inner_self (b : HilbertBasis ι ℝ V) (i : ι) : ⟪b i, b i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]

omit [CompleteSpace V] in
private lemma inner_sum_basis (b : HilbertBasis ι ℝ V) (F : Finset ι) (u v : F → ℝ) :
    ⟪∑ j : F, u j • b j.1, ∑ j : F, v j • b j.1⟫_ℝ = ∑ j : F, u j * v j := by
  rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, basis_inner_self, mul_one]
  · intro j _ hji; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      b.orthonormal.2 (Subtype.coe_ne_coe.mpr hji.symm), mul_zero, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

omit [CompleteSpace V] in
private lemma norm_sum_basis_eq (b : HilbertBasis ι ℝ V) (F : Finset ι) (v : EuclideanSpace ℝ F) :
    ‖∑ j : F, v j • b j.1‖ = ‖v‖ := by
  have hsq : ‖∑ j : F, v j • b j.1‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_basis, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  nlinarith [norm_nonneg (∑ j : F, v j • b j.1), norm_nonneg v]

private def projF (b : HilbertBasis ι ℝ V) (F : Finset ι) : V →L[ℝ] V :=
  ∑ j : F, InnerProductSpace.rankOne ℝ (b j.1) (b j.1)

omit [CompleteSpace V] in
private lemma projF_apply (b : HilbertBasis ι ℝ V) (F : Finset ι) (x : V) :
    projF b F x = ∑ j : F, ⟪b j.1, x⟫_ℝ • b j.1 := by
  simp [projF, InnerProductSpace.rankOne_apply]

private lemma isSelfAdjoint_projF (b : HilbertBasis ι ℝ V) (F : Finset ι) :
    IsSelfAdjoint (projF b F) := by
  simp only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, projF, map_sum,
    ContinuousLinearMap.adjoint_rankOne_real]

omit [CompleteSpace V] in
private lemma projF_apply_basis_mem (b : HilbertBasis ι ℝ V) (F : Finset ι) {i : ι} (hi : i ∈ F) :
    projF b F (b i) = b i := by
  rw [projF_apply, Finset.sum_eq_single ⟨i, hi⟩]
  · rw [basis_inner_self, one_smul]
  · intro j _ hji; rw [b.orthonormal.2 (fun h ↦ hji (Subtype.ext h)), zero_smul]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [CompleteSpace V] in
private lemma projF_apply_basis_notMem (b : HilbertBasis ι ℝ V) (F : Finset ι) {i : ι}
    (hi : i ∉ F) : projF b F (b i) = 0 :=
  (projF_apply b F (b i)).trans <| Finset.sum_eq_zero fun j _ ↦ by
    rw [b.orthonormal.2 (fun h ↦ by subst h; exact hi j.2), zero_smul]

omit [CompleteSpace V] in
private lemma projF_mul_projF (b : HilbertBasis ι ℝ V) (F : Finset ι) :
    projF b F * projF b F = projF b F := by
  ext x; rw [mul_apply_eq_comp]; conv_lhs => rw [projF_apply b F x]
  rw [map_sum, projF_apply b F x]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, projF_apply_basis_mem b F j.2]

private lemma norm_projF_le_one (b : HilbertBasis ι ℝ V) (F : Finset ι) : ‖projF b F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
  let P := projF b F
  have hP2 : P (P x) = P x := by
    simpa [mul_apply_eq_comp] using ContinuousLinearMap.ext_iff.mp (projF_mul_projF b F) x
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ * ‖P x‖ := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      show P.adjoint = P from isSelfAdjoint_projF b F, hP2]
    exact real_inner_le_norm x (P x)
  nlinarith [norm_nonneg x, norm_nonneg (P x)]

private def compFLin (b : HilbertBasis ι ℝ V) (F : Finset ι) : (V →L[ℝ] V) →ₗ[ℝ] Matrix F F ℝ where
  toFun A i j := ⟪b i.1, A (b j.1)⟫_ℝ
  map_add' _ _ := by ext i j; exact inner_add_right _ _ _
  map_smul' _ _ := by ext i j; exact inner_smul_right _ _ _

omit [CompleteSpace V] in
private lemma telescoping_projF (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) (n : ℕ) :
    let P := projF b F; let Q := (1 : V →L[ℝ] V) - P
    P * A ^ (n + 2) * P - (P * A * P) ^ (n + 2) =
      ∑ r ∈ Finset.range (n + 1), (P * A ^ (n + 1 - r) * Q) * (Q * A * P * (P * A * P) ^ r) := by
  intro P Q; have hP2 : P * P = P := projF_mul_projF b F
  have hQ2 : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, hP2]; abel
  induction n with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
      mul_one, pow_one, pow_two]
    have h1 : P * (A * A) * P - P * A * P * (P * A * P) = P * A * (1 - P) * A * P := by
      calc P * (A * A) * P - P * A * P * (P * A * P)
          = P * A * A * P - P * A * (P * P) * A * P := by simp only [mul_assoc]
        _ = P * A * A * P - P * A * P * A * P := by rw [hP2]
        _ = P * A * (1 - P) * A * P := by simp only [mul_sub, sub_mul, mul_one, mul_assoc]
    rw [h1, show P * A * (1 - P) * A * P = P * A * (Q * Q) * A * P by rw [hQ2]]
    simp only [mul_assoc]
  | succ n ih =>
    have hstep : P * A ^ (n + 3) * P - (P * A * P) ^ (n + 3) =
        (P * A ^ (n + 2) * P - (P * A * P) ^ (n + 2)) * (P * A * P) +
          (P * A ^ (n + 2) * Q) * (Q * A * P) := by
      have hAP : P * A ^ (n + 2) * P * (P * A * P) = P * A ^ (n + 2) * P * A * P :=
        (by simp only [mul_assoc] : _ = P * A ^ (n + 2) * (P * P) * A * P).trans (by rw [hP2])
      have hAQ : (P * A ^ (n + 2) * Q) * (Q * A * P) = P * A ^ (n + 2) * (1 - P) * A * P :=
        (by simp only [mul_assoc] : _ = P * A ^ (n + 2) * (Q * Q) * A * P).trans (by rw [hQ2])
      rw [sub_mul, hAP, hAQ, pow_succ A (n + 2), pow_succ (P * A * P) (n + 2)]
      simp only [mul_sub, sub_mul, mul_one, mul_assoc]; abel
    rw [hstep, ih, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [mul_assoc, pow_succ, Nat.add_sub_add_right]

private lemma sum_norm_adjoint_le_tail (b : HilbertBasis ι ℝ V) (F : Finset ι)
    {u : F → V} (hu : Orthonormal ℝ u) {T : V →L[ℝ] V}
    (hT0 : ∀ l ∈ F, T (b l) = 0) {g : ι → ℝ} (hg : Summable g)
    (hTle : ∀ l ∉ F, ‖T (b l)‖ ^ 2 ≤ g l) :
    ∑ k : F, ‖T.adjoint (u k)‖ ^ 2 ≤ ∑' l : {l : ι // l ∉ F}, g l.1 := by
  classical
  have hterm (k : F) : ‖T.adjoint (u k)‖ ^ 2 =
      ∑' l : {l : ι // l ∉ F}, ⟪u k, T (b l.1)⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have hp : HasSum (fun l : ι ↦ ⟪u k, T (b l)⟫_ℝ ^ 2) ⟪T.adjoint (u k), T.adjoint (u k)⟫_ℝ :=
      (b.hasSum_inner_mul_inner (T.adjoint (u k)) (T.adjoint (u k))).congr_fun fun l ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
          real_inner_comm (T (b l)), sq]
    rw [← hp.tsum_eq, ← hp.summable.tsum_subtype_add_tsum_subtype_compl (F : Set ι)]
    have hz : (∑' l : (F : Set ι), ⟪u k, T (b l.1)⟫_ℝ ^ 2) = 0 := by
      simp [fun l : (F : Set ι) ↦ hT0 l.1 l.2]
    rw [hz, zero_add]; rfl
  simp_rw [hterm]
  have hsum (k : F) : Summable (fun l : {l : ι // l ∉ F} ↦ ⟪u k, T (b l.1)⟫_ℝ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun l ↦ by
      calc ⟪u k, T (b l.1)⟫_ℝ ^ 2 ≤ (‖u k‖ * ‖T (b l.1)‖) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖T (b l.1)‖ ^ 2 := by rw [hu.1 k, one_mul]
        _ ≤ g l.1 := hTle l.1 l.2) (hg.subtype _)
  rw [← Summable.tsum_finsetSum (fun k _ ↦ hsum k)]
  refine Summable.tsum_le_tsum (fun l ↦ ?_) (summable_sum fun k _ ↦ hsum k) (hg.subtype _)
  have hbessel : ∑ k : F, ⟪u k, T (b l.1)⟫_ℝ ^ 2 ≤ ‖T (b l.1)‖ ^ 2 := by
    set w := T (b l.1)
    have hnn : 0 ≤ ‖w - ∑ k : F, ⟪u k, w⟫_ℝ • u k‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, inner_sum, sum_inner] at hnn
    have hcross : ∑ k : F, ⟪w, ⟪u k, w⟫_ℝ • u k⟫_ℝ = ∑ k : F, ⟪u k, w⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right, real_inner_comm w, sq]
    have hcross2 : ∑ k : F, ⟪⟪u k, w⟫_ℝ • u k, w⟫_ℝ = ∑ k : F, ⟪u k, w⟫_ℝ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, RCLike.conj_to_real, sq]
    have hdiag : ∑ k : F, ⟪⟪u k, w⟫_ℝ • u k, ∑ j : F, ⟪u j, w⟫_ℝ • u j⟫_ℝ =
        ∑ k : F, ⟪u k, w⟫_ℝ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hu.1 k, one_pow, mul_one, sq]
      · intro j _ hjk; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          hu.2 hjk.symm, mul_zero, mul_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hcross, hcross2, sum_inner, hdiag] at hnn; linarith
  exact hbessel.trans (hTle l.1 l.2)

variable [DecidableEq ι]

private lemma norm_compFLin_eq_norm_proj (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) :
    ‖compFLin b F A‖ = ‖projF b F * A * projF b F‖ := by
  let L : EuclideanSpace ℝ F →L[ℝ] EuclideanSpace ℝ F :=
    (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (compFLin b F A)
  have hLv (v : EuclideanSpace ℝ F) : ‖L v‖ = ‖projF b F (A (∑ j : F, v j • b j.1))‖ := by
    have hvec : L v = WithLp.toLp 2 (fun i : F ↦ ⟪b i.1, A (∑ j : F, v j • b j.1)⟫_ℝ) := by
      ext i; change (Matrix.toLpLin 2 2 (compFLin b F A) v) i = _
      rw [Matrix.toLpLin_apply]
      simp only [Matrix.mulVec, dotProduct, map_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change ⟪b i.1, A (b j.1)⟫_ℝ * v j = ⟪b i.1, A (v j • b j.1)⟫_ℝ
        rw [map_smul, inner_smul_right, mul_comm]
    rw [← norm_sum_basis_eq b F (L v), hvec, projF_apply]
  rw [Matrix.l2_opNorm_def]; apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg _) fun v ↦ ?_
    have hP : projF b F (∑ j : F, v j • b j.1) = ∑ j : F, v j • b j.1 := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, projF_apply_basis_mem b F j.2]
    rw [hLv v, ← norm_sum_basis_eq b F v]
    have hle := ContinuousLinearMap.le_opNorm (projF b F * A * projF b F) (∑ j : F, v j • b j.1)
    simpa only [mul_apply_eq_comp, hP] using hle
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun x ↦ ?_
    let v : EuclideanSpace ℝ F := WithLp.toLp 2 fun j : F ↦ ⟪b j.1, x⟫_ℝ
    have hv_sum : ∑ j : F, v j • b j.1 = projF b F x := (projF_apply b F x).symm
    have hv_norm : ‖v‖ ≤ ‖x‖ := by
      rw [← norm_sum_basis_eq b F v, hv_sum]
      exact (ContinuousLinearMap.le_opNorm (projF b F) x).trans
        ((mul_le_mul_of_nonneg_right (norm_projF_le_one b F) (norm_nonneg x)).trans_eq (one_mul _))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← hv_sum, ← hLv v]
    exact (ContinuousLinearMap.le_opNorm L v).trans
      (mul_le_mul_of_nonneg_left hv_norm (norm_nonneg L))

private lemma norm_compFLin_le (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) :
    ‖compFLin b F A‖ ≤ ‖A‖ := by
  rw [norm_compFLin_eq_norm_proj]
  exact ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (norm_projF_le_one b F)
    (norm_nonneg _) (by positivity))).trans <| (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (norm_projF_le_one b F) (norm_nonneg A)) zero_le_one).trans_eq
    (by ring)

/-- Finite-dimensional compression of a bounded operator on `V` to the span of the finite
subfamily `F` of a Hilbert basis `b`, viewed as a continuous linear map into `Matrix F F ℝ` with
the `ℓ²` operator norm. -/
def compF (b : HilbertBasis ι ℝ V) (F : Finset ι) : (V →L[ℝ] V) →L[ℝ] Matrix F F ℝ :=
  LinearMap.mkContinuous (compFLin b F) 1 fun A ↦ by rw [one_mul]; exact norm_compFLin_le b F A

/-- Matrix entries of the finite-dimensional compression `compF b F A`. -/
@[simp]
theorem compF_apply (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) (i j : F) :
    compF b F A i j = ⟪b i.1, A (b j.1)⟫_ℝ := by rfl

/-- `compF b F` is a contraction in the operator norm. -/
theorem norm_compF_le (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) :
    ‖compF b F A‖ ≤ ‖A‖ :=
  norm_compFLin_le b F A

/-- Compressing the identity operator yields the identity matrix. -/
theorem compF_one (b : HilbertBasis ι ℝ V) (F : Finset ι) : compF b F 1 = 1 := by
  ext i j; rw [compF_apply, one_apply_eq_self, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp only [ite_true, basis_inner_self]
  · simp [h, b.orthonormal.2 (Subtype.coe_ne_coe.mpr h)]

/-- Compression preserves self-adjointness. -/
theorem isSymm_compF (b : HilbertBasis ι ℝ V) (F : Finset ι) {A : V →L[ℝ] V}
    (hA : IsSelfAdjoint A) : (compF b F A).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, compF_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, show A.adjoint = A from hA, real_inner_comm]

private lemma compF_quadForm (b : HilbertBasis ι ℝ V) (F : Finset ι) (T : V →L[ℝ] V) (x : F → ℝ) :
    dotProduct (star x) ((compF b F T).mulVec x) =
      ⟪∑ i : F, x i • b i.1, T (∑ j : F, x j • b j.1)⟫_ℝ := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, map_sum, map_smul, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real, Finset.mul_sum, compF_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Compression maps positive operators to positive semidefinite matrices. -/
theorem posSemidef_compF (b : HilbertBasis ι ℝ V) (F : Finset ι) {A : V →L[ℝ] V}
    (hA : A.IsPositive) : (compF b F A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_compF b F (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hA.1))) fun x ↦ ?_
  rw [compF_quadForm]; simpa [real_inner_comm] using hA.inner_nonneg_left (∑ j : F, x j • b j.1)

/-- Compression is monotone for the Loewner order. -/
theorem compF_mono (b : HilbertBasis ι ℝ V) (F : Finset ι) {A B : V →L[ℝ] V} (hAB : A ≤ B) :
    compF b F A ≤ compF b F B := by
  rw [Matrix.le_iff, ← map_sub]
  exact posSemidef_compF b F (ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hAB))

private lemma compF_proj_sand (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) :
    compF b F (projF b F * A * projF b F) = compF b F A := by
  ext i j; simp only [compF_apply]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, projF_apply_basis_mem b F j.2,
    ← ContinuousLinearMap.adjoint_inner_left,
    show (projF b F).adjoint = projF b F from isSelfAdjoint_projF b F,
    projF_apply_basis_mem b F i.2]

private lemma compF_pow_projF (b : HilbertBasis ι ℝ V) (F : Finset ι) (A : V →L[ℝ] V) (n : ℕ) :
    (compF b F A) ^ (n + 1) = compF b F ((projF b F * A * projF b F) ^ (n + 1)) := by
  let P := projF b F; have hP2 : P * P = P := projF_mul_projF b F
  have hmul (X Y : V →L[ℝ] V) : compF b F (X * P * Y) = compF b F X * compF b F Y := by
    ext i j; simp only [compF_apply, Matrix.mul_apply]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, projF_apply, map_sum, inner_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  induction n with
  | zero => rw [pow_one, pow_one, compF_proj_sand]
  | succ n ih =>
    rw [pow_succ, ih, ← hmul, ← compF_proj_sand b F ((P * A * P) ^ (n + 1) * P * A)]
    congr 1
    have hL : P * (P * A * P) ^ (n + 1) = (P * A * P) ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, hP2]
    calc P * ((P * A * P) ^ (n + 1) * P * A) * P
        = (P * (P * A * P) ^ (n + 1)) * P * A * P := by simp only [mul_assoc]
      _ = (P * A * P) ^ (n + 1) * (P * A * P) := by rw [hL]; simp only [mul_assoc]
      _ = (P * A * P) ^ (n + 2) := (pow_succ _ _).symm

/-- The matrix trace of a compressed positive trace-class operator is bounded above by its
operator trace. -/
theorem compF_trace_le_operatorTrace (b : HilbertBasis ι ℝ V) (F : Finset ι)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤) :
    (compF b F V_op).trace ≤ V_op.operatorTrace := by
  have hmem := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hV_tr)
  have hsum := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem b).of_norm
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem b]
  change (∑ j : F, ⟪b j.1, V_op (b j.1)⟫_ℝ) ≤ _
  rw [Finset.sum_coe_sort F (fun j ↦ ⟪b j, V_op (b j)⟫_ℝ)]
  exact hsum.sum_le_tsum F fun j _ ↦ by
    simpa [real_inner_comm] using hV_pos.inner_nonneg_left (b j)

private lemma hasSum_exp_banach {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (x : 𝔸) : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • x ^ n) (exp x) := by
  rw [NormedSpace.exp_eq_tsum ℝ]
  refine (Summable.of_norm_bounded
    (g := fun n : ℕ ↦ max 1 ‖(1 : 𝔸)‖ * (max 1 ‖x‖ ^ n / (n.factorial : ℝ)))
    ((Real.summable_pow_div_factorial (max 1 ‖x‖)).mul_left _) fun n ↦ ?_).hasSum
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases n with _ | n
  · simp
  · calc ‖x ^ (n + 1)‖ ≤ ‖x‖ ^ (n + 1) := norm_pow_le' x (Nat.succ_pos n)
      _ ≤ max 1 ‖x‖ ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg x) (le_max_right _ _) _
      _ ≤ max 1 ‖(1 : 𝔸)‖ * max 1 ‖x‖ ^ (n + 1) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)

/-- Spectral exponential compression error bound: controls the signed quadratic form of
`exp (θ₀ • compF b F A) - compF b F (exp (θ₀ • A))` across any orthonormal frame `v` by
`θ₀ ^ 2 * Real.exp (θ₀ * M)` times the Hilbert-basis tail of `A ^ 2`. -/
theorem sum_sgn_quad_exp_compF_sub_le (b : HilbertBasis ι ℝ V) (F : Finset ι)
    {M θ₀ : ℝ} (hM : 0 < M) (hθ₀ : 0 ≤ θ₀) {v : F → EuclideanSpace ℝ F} (hv : Orthonormal ℝ v)
    {s : F → ℝ} (hs : ∀ k, |s k| ≤ 1) {A : V →L[ℝ] V} (hA : IsSelfAdjoint A) (hAM : ‖A‖ ≤ M)
    (hAsum : Summable (fun l : ι ↦ ⟪b l, (A ^ 2) (b l)⟫_ℝ)) :
    ∑ k : F, s k * dotProduct (star (v k).ofLp)
        (((exp (θ₀ • compF b F A) - compF b F (exp (θ₀ • A))).mulVec (v k).ofLp)) ≤
      θ₀ ^ 2 * Real.exp (θ₀ * M) * ∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ := by
  let P := projF b F; let Q := (1 : V →L[ℝ] V) - P; have hP1 : ‖P‖ ≤ 1 := norm_projF_le_one b F
  have hQadj : Q.adjoint = Q := by
    simp only [Q, map_sub, ContinuousLinearMap.adjoint_one]
    exact congrArg (1 - ·) (isSelfAdjoint_projF b F)
  have hPAP : ‖P * A * P‖ ≤ M := ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hP1 hAM (norm_nonneg _) zero_le_one)) hP1 (norm_nonneg _) (by positivity))).trans_eq
    (by ring)
  let u : F → V := fun k ↦ ∑ j : F, v k j • b j.1
  have hu_orth : Orthonormal ℝ u := by
    refine ⟨fun k ↦ by rw [norm_sum_basis_eq, hv.1 k], fun i j hij ↦ ?_⟩
    dsimp only [u]; rw [inner_sum_basis]
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hv.2 hij
  let linL : Matrix F F ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun D ↦ ∑ k : F, s k * dotProduct (star (v k).ofLp) (D.mulVec (v k).ofLp)
      map_add' := fun _ _ ↦ by
        simp only [Matrix.add_mulVec, dotProduct_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hsum1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) • (compF b F A) ^ n)
      (exp (θ₀ • compF b F A)) := by
    simpa [smul_pow, smul_smul] using hasSum_exp_banach (θ₀ • compF b F A)
  have hsum2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) • compF b F (A ^ n))
      (compF b F (exp (θ₀ • A))) :=
    ((hasSum_exp_banach (θ₀ • A)).map (compF b F) (compF b F).continuous).congr_fun fun n ↦ by
      simp [smul_pow, smul_smul]
  have hdiff : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * θ₀ ^ n) • ((compF b F A) ^ n - compF b F (A ^ n)))
      (exp (θ₀ • compF b F A) - compF b F (exp (θ₀ • A))) := by
    simpa [smul_sub] using hsum1.sub hsum2
  rw [← hasSum_nat_add_iff' 2] at hdiff
  have hdiff0 : ∑ i ∈ Finset.range 2,
      ((i.factorial : ℝ)⁻¹ * θ₀ ^ i) • ((compF b F A) ^ i - compF b F (A ^ i)) = 0 := by
    simp [Finset.sum_range_succ, compF_one]
  rw [hdiff0, sub_zero] at hdiff
  have hshift : HasSum (fun n : ℕ ↦ (((n + 2).factorial : ℝ)⁻¹ * θ₀ ^ (n + 2)) *
      linL ((compF b F A) ^ (n + 2) - compF b F (A ^ (n + 2))))
      (linL (exp (θ₀ • compF b F A) - compF b F (exp (θ₀ • A)))) :=
    (hdiff.map linL linL.continuous).congr_fun fun n ↦ by
      simp only [Function.comp_apply, map_smul, smul_eq_mul]
  set tail : ℝ := ∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ
  have htail_nn : 0 ≤ tail := tsum_nonneg fun l ↦ by
    rw [← norm_sq_eq_inner_sq hA (b l.1)]; positivity
  have hterm_le (n : ℕ) : linL ((compF b F A) ^ (n + 2) - compF b F (A ^ (n + 2))) ≤
      ((n + 1 : ℕ) : ℝ) * M ^ n * tail := by
    have hD : (compF b F A) ^ (n + 2) - compF b F (A ^ (n + 2)) =
        -compF b F (P * A ^ (n + 2) * P - (P * A * P) ^ (n + 2)) := by
      rw [compF_pow_projF b F A (n + 1), map_sub, neg_sub, compF_proj_sand]
    change ∑ k : F, s k * dotProduct (star (v k).ofLp) _ ≤ _
    rw [hD, telescoping_projF b F A n, map_sum, ← Finset.sum_neg_distrib]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ r ∈ Finset.range (n + 1), _ ≤ ∑ _r ∈ Finset.range (n + 1), M ^ n * tail := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          let T₁ : V →L[ℝ] V := M⁻¹ ^ (n - r) • (P * A ^ (n + 1 - r) * Q)
          let T₂ : V →L[ℝ] V := M⁻¹ ^ r • (((P * A * P) ^ r).adjoint * P * A * Q)
          have hT₁_tr : ∑ k : F, ‖T₁.adjoint (u k)‖ ^ 2 ≤ tail := by
            refine sum_norm_adjoint_le_tail b F hu_orth
              (fun l hl ↦ by
                simp [T₁, Q, P, mul_apply_eq_comp, projF_apply_basis_mem b F hl]) hAsum
              fun l hl ↦ ?_
            have h1 : T₁ (b l) = M⁻¹ ^ (n - r) • (P ((A ^ (n - r)) (A (b l)))) := by
              dsimp only [T₁]
              rw [smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
                show Q (b l) = b l by simp [Q, P, projF_apply_basis_notMem b F hl],
                show n + 1 - r = (n - r) + 1 by omega, pow_succ, mul_apply_eq_comp]
            rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), ← norm_sq_eq_inner_sq hA (b l)]
            exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm P _).trans (mul_le_mul hP1
                ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
                  (norm_pow_clm_le_exact hAM (n - r)) (norm_nonneg _)))
                (norm_nonneg _) zero_le_one))
              (by positivity)).trans_eq (by
                rw [one_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hM.ne', one_pow, one_mul])) 2
          have hT₂_tr : ∑ k : F, ‖T₂.adjoint (u k)‖ ^ 2 ≤ tail := by
            refine sum_norm_adjoint_le_tail b F hu_orth
              (fun l hl ↦ by
                simp [T₂, Q, P, mul_apply_eq_comp, projF_apply_basis_mem b F hl]) hAsum
              fun l hl ↦ ?_
            dsimp only [T₂]
            rw [smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
              show Q (b l) = b l by simp [Q, P, projF_apply_basis_notMem b F hl],
              norm_smul, Real.norm_of_nonneg (by positivity), ← norm_sq_eq_inner_sq hA (b l)]
            have hPr : ‖((P * A * P) ^ r).adjoint‖ ≤ M ^ r := by
              rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_pow_clm_le_exact hPAP r
            exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hPr
                ((ContinuousLinearMap.le_opNorm P _).trans (mul_le_mul_of_nonneg_right hP1
                  (norm_nonneg _))) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq (by
                rw [one_mul, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hM.ne', one_pow, one_mul])) 2
          have hT₂_adj : T₂.adjoint = M⁻¹ ^ r • (Q * A * P * (P * A * P) ^ r) := by
            dsimp only [T₂]; rw [map_smul]; congr 1
            simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hQadj,
              show P.adjoint = P from isSelfAdjoint_projF b F, show A.adjoint = A from hA,
              ContinuousLinearMap.adjoint_adjoint]; rfl
          have hprod : (P * A ^ (n + 1 - r) * Q) * (Q * A * P * (P * A * P) ^ r) =
              M ^ n • (T₁ * T₂.adjoint) := by
            rw [hT₂_adj]; simp only [T₁, smul_mul_assoc, mul_smul_comm, smul_smul]
            rw [show M ^ n * (M⁻¹ ^ r * M⁻¹ ^ (n - r)) = 1 by
              rw [mul_comm (M⁻¹ ^ r), ← pow_add, Nat.sub_add_cancel hr_le, ← mul_pow,
                mul_inv_cancel₀ hM.ne', one_pow], one_smul]
          have hpw (k : F) : s k * dotProduct (star (v k).ofLp)
              ((-compF b F ((P * A ^ (n + 1 - r) * Q) * (Q * A * P * (P * A * P) ^ r))).mulVec
                (v k).ofLp) ≤
              (M ^ n / 2) * (‖T₁.adjoint (u k)‖ ^ 2 + ‖T₂.adjoint (u k)‖ ^ 2) := by
            rw [hprod, map_smul, Matrix.neg_mulVec, dotProduct_neg, Matrix.smul_mulVec,
              dotProduct_smul, compF_quadForm, smul_eq_mul, mul_apply_eq_comp]
            change s k * -(M ^ n * ⟪u k, T₁ (T₂.adjoint (u k))⟫_ℝ) ≤ _
            rw [← ContinuousLinearMap.adjoint_inner_left]
            have h1 : |s k * -(M ^ n * ⟪T₁.adjoint (u k), T₂.adjoint (u k)⟫_ℝ)| ≤
                M ^ n * (‖T₁.adjoint (u k)‖ * ‖T₂.adjoint (u k)‖) := by
              rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ M ^ n)]
              calc |s k| * (M ^ n * |⟪T₁.adjoint (u k), T₂.adjoint (u k)⟫_ℝ|)
                  ≤ 1 * (M ^ n * (‖T₁.adjoint (u k)‖ * ‖T₂.adjoint (u k)‖)) :=
                    mul_le_mul (hs k) (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
                      (by positivity)) (by positivity) zero_le_one
                _ = _ := one_mul _
            have h2 := (le_abs_self _).trans h1
            nlinarith [sq_nonneg (‖T₁.adjoint (u k)‖ - ‖T₂.adjoint (u k)‖),
              show (0 : ℝ) ≤ M ^ n by positivity]
          calc ∑ k : F, _
              ≤ ∑ k : F, (M ^ n / 2) * (‖T₁.adjoint (u k)‖ ^ 2 + ‖T₂.adjoint (u k)‖ ^ 2) :=
                Finset.sum_le_sum fun k _ ↦ hpw k
            _ = (M ^ n / 2) *
                  (∑ k : F, ‖T₁.adjoint (u k)‖ ^ 2 + ∑ k : F, ‖T₂.adjoint (u k)‖ ^ 2) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
            _ ≤ (M ^ n / 2) * (tail + tail) :=
                mul_le_mul_of_nonneg_left (add_le_add hT₁_tr hT₂_tr) (by positivity)
            _ = M ^ n * tail := by ring
      _ = ((n + 1 : ℕ) : ℝ) * M ^ n * tail := by simp [mul_assoc]
  have hexp : HasSum (fun n : ℕ ↦ (θ₀ * M) ^ n / (n.factorial : ℝ)) (Real.exp (θ₀ * M)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (θ₀ * M)
  have hge := hexp.mul_left (θ₀ ^ 2 * tail)
  change linL (exp (θ₀ • compF b F A) - compF b F (exp (θ₀ • A))) ≤ _
  rw [← hshift.tsum_eq,
    show θ₀ ^ 2 * Real.exp (θ₀ * M) * tail = θ₀ ^ 2 * tail * Real.exp (θ₀ * M) by ring,
    ← hge.tsum_eq]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift.summable hge.summable
  have hfac : ((n + 2).factorial : ℝ) =
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; ring
  have hdiv : ((n + 1 : ℕ) : ℝ) / ((n + 2).factorial : ℝ) ≤ 1 / (n.factorial : ℝ) := by
    rw [hfac, div_le_div_iff₀ (by positivity) (by positivity)]
    have hge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) by positivity]
  calc (((n + 2).factorial : ℝ)⁻¹ * θ₀ ^ (n + 2)) *
        linL ((compF b F A) ^ (n + 2) - compF b F (A ^ (n + 2)))
      ≤ (((n + 2).factorial : ℝ)⁻¹ * θ₀ ^ (n + 2)) * (((n + 1 : ℕ) : ℝ) * M ^ n * tail) :=
        mul_le_mul_of_nonneg_left (hterm_le n) (by positivity)
    _ = (θ₀ ^ 2 * (θ₀ * M) ^ n * tail) * (((n + 1 : ℕ) : ℝ) / ((n + 2).factorial : ℝ)) := by
        rw [pow_add, mul_pow]; ring
    _ ≤ (θ₀ ^ 2 * (θ₀ * M) ^ n * tail) * (1 / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = θ₀ ^ 2 * tail * ((θ₀ * M) ^ n / (n.factorial : ℝ)) := by ring

end Compression

/-! ### Section 3: Lindelöf support reduction and finite-dimensional compression limit -/

section CompressionLimit

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Passage of upper-tail probability bounds along an almost-sure pointwise limit. -/
theorem measureReal_gt_le_of_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (htend : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω)))
    {t L : ℝ} {c : ℕ → ℝ} (hbd : ∀ k, μ.real {ω | t < f k ω} ≤ c k)
    (hc : Tendsto c atTop (𝓝 L)) : μ.real {ω | t < g ω} ≤ L := by
  let B : ℕ → Set Ω := fun K ↦ ⋂ k ≥ K, {ω | t < f k ω}
  have hB_mono : Monotone B := fun _ _ hK _ hω ↦
    Set.mem_iInter₂.mpr fun k hk ↦ Set.mem_iInter₂.mp hω k (hK.trans hk)
  have hB_le (K : ℕ) : μ.real (B K) ≤ L :=
    ge_of_tendsto hc (Filter.eventually_atTop.mpr ⟨K, fun k hk ↦
      (measureReal_mono (fun _ hω ↦ Set.mem_iInter₂.mp hω k hk) (measure_ne_top μ _)).trans
        (hbd k)⟩)
  have hsub : {ω | t < g ω} ⊆ (⋃ K : ℕ, B K) ∪
      {ω | ¬ Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))} := fun ω hω ↦ by
    by_cases ht : Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))
    · obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.eventually (Ioi_mem_nhds hω))
      exact Or.inl (Set.mem_iUnion.mpr ⟨K, Set.mem_iInter₂.mpr hK⟩)
    · exact Or.inr ht
  have hnull : μ.real {ω | ¬ Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))} = 0 := by
    simp [Measure.real, ae_iff.mp htend]
  have hlim : Tendsto (fun K ↦ μ.real (B K)) atTop (𝓝 (μ.real (⋃ K : ℕ, B K))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (MeasureTheory.tendsto_measure_iUnion_atTop hB_mono)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    (by linarith [le_of_tendsto hlim (Filter.Eventually.of_forall hB_le)]))

/-- Every countable set admits a monotone exhausting sequence of finite subsets. -/
theorem exists_exhausting_finset_of_countable {S : Set ι} (hS : S.Countable) :
    ∃ F : ℕ → Finset ι, Monotone F ∧ (⋃ k, (F k : Set ι)) = S := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.empty_subset _, by simp⟩
  · obtain ⟨e, rfl⟩ := hS.exists_eq_range hne
    refine ⟨fun k ↦ (Finset.range k).image e,
      fun _ _ hk ↦ Finset.image_subset_image (Finset.range_mono hk), ?_⟩
    ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_image, Finset.mem_range,
      Set.mem_range]
    exact ⟨fun ⟨_, n, _, h⟩ ↦ ⟨n, h⟩, fun ⟨n, h⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩

/-- Tail sums of a nonnegative summable family converge to `0` along any monotone finite exhaustion
covering its support. -/
theorem tendsto_tail_tsum_zero {g : ι → ℝ} (hg : Summable g) (hgnn : ∀ l, 0 ≤ g l)
    {S : Set ι} (hS_sup : Function.support g ⊆ S)
    {F : ℕ → Finset ι} (hF_mono : Monotone F) (hF_union : (⋃ k, (F k : Set ι)) = S) :
    Tendsto (fun k ↦ ∑' l : {l : ι // l ∉ F k}, g l.1) atTop (𝓝 0) := by
  classical
  have hsub (k : ℕ) : ∑' l : {l : ι // l ∉ F k}, g l.1 = (∑' l, g l) - ∑ l ∈ F k, g l := by
    have h := hg.tsum_subtype_add_tsum_subtype_compl (F k : Set ι)
    have hfin : ∑' l : (F k : Set ι), g l.1 = ∑ l ∈ F k, g l := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (F k) (fun _ ↦ Finset.mem_coe) g).symm
    change (∑' l : (F k : Set ι), g l.1) + ∑' l : {l : ι // l ∉ F k}, g l.1 = ∑' l, g l at h
    linarith
  simp_rw [hsub]
  suffices h : Tendsto (fun k ↦ ∑ l ∈ F k, g l) atTop (𝓝 (∑' l, g l)) by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' l, g l)).sub h
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨G, hG⟩ := Metric.tendsto_atTop.mp hg.hasSum ε hε
  let Gs := G.filter (fun l ↦ g l ≠ 0)
  have hGS : ∀ j ∈ Gs, ∃ k, j ∈ F k := fun j hj ↦ by
    have : j ∈ S := hS_sup (Finset.mem_filter.mp hj).2
    rw [← hF_union, Set.mem_iUnion] at this; exact this
  choose k_of hk_of using hGS
  refine ⟨Gs.attach.sup (fun j ↦ k_of j.1 j.2), fun k hk ↦ ?_⟩
  have hGs_sub : Gs ⊆ F k := fun j hj ↦ hF_mono
    ((Finset.le_sup (f := fun x : Gs ↦ k_of x.1 x.2) (Finset.mem_attach _ ⟨j, hj⟩)).trans hk)
    (hk_of j hj)
  have hsumG : ∑ l ∈ G, g l = ∑ l ∈ Gs, g l := by
    rw [← Finset.sum_filter_add_sum_filter_not G (fun l ↦ g l ≠ 0)]
    linarith [Finset.sum_eq_zero (s := G.filter (fun l ↦ ¬ g l ≠ 0)) (f := g)
      fun l hl ↦ by simpa using (Finset.mem_filter.mp hl).2]
  have hle1 : ∑ l ∈ G, g l ≤ ∑ l ∈ F k, g l := by
    rw [hsumG]; exact Finset.sum_le_sum_of_subset_of_nonneg hGs_sub fun _ _ _ ↦ hgnn _
  have hle2 : ∑ l ∈ F k, g l ≤ ∑' l, g l := hg.sum_le_tsum (F k) fun _ _ ↦ hgnn _
  have hGdist : dist (∑ l ∈ G, g l) (∑' l, g l) < ε := hG G Finset.Subset.rfl
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hg.sum_le_tsum G fun _ _ ↦ hgnn _))] at hGdist
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle2)]; linarith

private lemma ae_support_zero_of_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (b : HilbertBasis ι ℝ V) {V_op : V →L[ℝ] V}
    {Y : Ω → (V →L[ℝ] V)} (hY_asm : AEStronglyMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y ω)) (hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    {C : ℝ} (hYsq_le : ∫ ω, (Y ω) ^ 2 ∂μ ≤ C • V_op) :
    let S := Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ)
    (∀ j : ι, ∫ ω, ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ ∂μ ≤ C * ⟪b j, V_op (b j)⟫_ℝ) ∧
    (∀ᵐ ω ∂μ, ∀ j ∉ S, Y ω (b j) = 0) := by
  intro S
  let eval (j : ι) : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ V (b j))
  have hinner_int (j : ι) : ∫ ω, ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ ∂μ ≤ C * ⟪b j, V_op (b j)⟫_ℝ := by
    change ∫ ω, eval j ((Y ω) ^ 2) ∂μ ≤ _; rw [(eval j).integral_comp_comm hYsq_int]
    have hsub := ContinuousLinearMap.nonneg_iff_isPositive.mp (sub_nonneg.mpr hYsq_le)
    have hnn : 0 ≤ ⟪(C • V_op - ∫ ω, (Y ω) ^ 2 ∂μ) (b j), b j⟫_ℝ := by
      simpa [ContinuousLinearMap.reApplyInnerSelf_apply] using hsub.2 (b j)
    rw [sub_apply, smul_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (b j) (V_op (b j)),
      real_inner_comm (b j) ((∫ ω, (Y ω) ^ 2 ∂μ) (b j))] at hnn
    change ⟪b j, (∫ ω, (Y ω) ^ 2 ∂μ) (b j)⟫_ℝ ≤ _; linarith
  have hzero_j (j : ι) (hj : j ∉ S) : ∀ᵐ ω ∂μ, Y ω (b j) = 0 := by
    have hVj : ⟪b j, V_op (b j)⟫_ℝ = 0 := by simpa [S, Function.mem_support] using hj
    have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ := by
      filter_upwards [hYs] with ω hω; rw [← norm_sq_eq_inner_sq hω (b j)]; positivity
    have hEq0 : (fun ω ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf_nn ((eval j).integrable_comp hYsq_int)).mp
        (le_antisymm (by simpa [hVj] using hinner_int j) (integral_nonneg_of_ae hf_nn))
    filter_upwards [hYs, hEq0] with ω hω h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((norm_sq_eq_inner_sq hω (b j)).trans h0))
  refine ⟨hinner_int, ?_⟩
  obtain ⟨t, ht_sep, hYt⟩ := hY_asm.isSeparable_ae_range
  have : SecondCountableTopology ↥t := ht_sep.secondCountableTopology
  let U : {j : ι // j ∉ S} → Set ↥t := fun j ↦ {A : ↥t | A.1 (b j.1) ≠ 0}
  obtain ⟨T, hT_cnt, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable U fun j ↦
    isOpen_ne.preimage ((ContinuousLinearMap.apply ℝ V (b j.1)).continuous.comp
      continuous_subtype_val)
  filter_upwards [hYt, (ae_ball_iff hT_cnt).mpr fun j _ ↦ hzero_j j.1 j.2] with ω hωt hωT j hj
  by_contra hne
  have hmem : (⟨Y ω, hωt⟩ : ↥t) ∈ ⋃ i : {j : ι // j ∉ S}, U i :=
    Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hne⟩
  rw [← hT_eq, Set.mem_iUnion₂] at hmem; obtain ⟨i, hiT, hi⟩ := hmem; exact hi (hωT i hiT)

private lemma lintegral_tail_inner_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (b : HilbertBasis ι ℝ V) {V_op : V →L[ℝ] V}
    (hV_pos : V_op.IsPositive) (hV_sum : Summable (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ))
    {Y : Ω → (V →L[ℝ] V)}
    (hYs : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y ω)) (hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C)
    (hinner_int : ∀ j : ι, ∫ ω, ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ ∂μ ≤ C * ⟪b j, V_op (b j)⟫_ℝ)
    (F : Finset ι) :
    let S := Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ)
    ∫⁻ ω, ∑' j : {j : S // j.1 ∉ F}, ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ ∂μ ≤
      ENNReal.ofReal (C * ∑' j : {j : ι // j ∉ F}, ⟪b j.1, V_op (b j.1)⟫_ℝ) := by
  intro S
  have hV_nn (j : ι) : 0 ≤ ⟪b j, V_op (b j)⟫_ℝ := by
    simpa [real_inner_comm] using hV_pos.inner_nonneg_left (b j)
  let eval (j : ι) : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ V (b j))
  have : Countable ↥S := hV_sum.countable_support.to_subtype
  have hmeas (j : {j : S // j.1 ∉ F}) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((eval j.1.1).continuous.measurable.comp_aemeasurable hYsq_int.aemeasurable)
  rw [lintegral_tsum hmeas]
  have hinj : Function.Injective (fun j : {j : S // j.1 ∉ F} ↦ j.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  calc ∑' j : {j : S // j.1 ∉ F}, ∫⁻ ω, ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ ∂μ
      ≤ ∑' j : {j : S // j.1 ∉ F}, ENNReal.ofReal (C * ⟪b j.1.1, V_op (b j.1.1)⟫_ℝ) :=
        tsum_le_tsum fun j ↦ by
          have hf_nn : 0 ≤ᵐ[μ] fun ω ↦ ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ := by
            filter_upwards [hYs] with ω hω; rw [← norm_sq_eq_inner_sq hω (b j.1.1)]; positivity
          have hint_j : Integrable (fun ω ↦ ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ) μ :=
            (eval j.1.1).integrable_comp hYsq_int
          rw [← ofReal_integral_eq_lintegral_ofReal hint_j hf_nn]
          exact ENNReal.ofReal_le_ofReal (hinner_int j.1.1)
    _ ≤ ENNReal.ofReal (C * ∑' j : {j : ι // j ∉ F}, ⟪b j.1, V_op (b j.1)⟫_ℝ) := by
        have hCsum : Summable (fun j : {j : S // j.1 ∉ F} ↦ C * ⟪b j.1.1, V_op (b j.1.1)⟫_ℝ) :=
          (hV_sum.mul_left C).comp_injective hinj
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun j : {j : S // j.1 ∉ F} ↦ mul_nonneg hC (hV_nn j.1.1)) hCsum, tsum_mul_left]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
        exact Summable.tsum_le_tsum_of_inj
          (fun j : {j : S // j.1 ∉ F} ↦ (⟨j.1.1, j.2⟩ : {j : ι // j ∉ F}))
          (fun _ _ h ↦ by have h1 := congrArg Subtype.val h; exact Subtype.ext (Subtype.ext h1))
          (fun _ _ ↦ hV_nn _) (fun _ ↦ le_rfl) (hV_sum.comp_injective hinj) (hV_sum.subtype _)

/-- Lindelöf support reduction and tail integrability: if a self-adjoint strongly measurable random
operator `Y` has `∫ ω, (Y ω) ^ 2 ∂μ ≤ C • V_op` against a positive trace-class `V_op`, then
almost surely `Y ω` vanishes outside the countable diagonal support of `V_op`, its diagonal square
entries are summable, and every tail sum is integrable with expectation bounded by `C` times the
tail of `V_op`. -/
theorem ae_support_and_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (b : HilbertBasis ι ℝ V) {V_op : V →L[ℝ] V}
    (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {Y : Ω → (V →L[ℝ] V)} (hY_asm : AEStronglyMeasurable Y μ)
    (hYs : ∀ᵐ ω ∂μ, IsSelfAdjoint (Y ω)) (hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C) (hYsq_le : ∫ ω, (Y ω) ^ 2 ∂μ ≤ C • V_op) :
    let S := Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ)
    (∀ᵐ ω ∂μ, ∀ j ∉ S, Y ω (b j) = 0) ∧
    (∀ᵐ ω ∂μ, Summable (fun j : ι ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ)) ∧
    ∀ F : Finset ι,
      Integrable (fun ω ↦ ∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) μ ∧
      ∫ ω, (∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) ∂μ ≤
        C * ∑' j : {j : ι // j ∉ F}, ⟪b j.1, V_op (b j.1)⟫_ℝ := by
  intro S
  have hV_mem := TauCeti.mem_nuclearOperators_iff_mem_traceClass.mp
    (TauCeti.mem_nuclearOperators_iff_nuclearENorm_lt_top.mpr hV_tr)
  have hV_sum := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hV_mem b).of_norm
  have hV_nn (j : ι) : 0 ≤ ⟪b j, V_op (b j)⟫_ℝ := by
    simpa [real_inner_comm] using hV_pos.inner_nonneg_left (b j)
  let eval (j : ι) : (V →L[ℝ] V) →L[ℝ] ℝ :=
    (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ V (b j))
  have ⟨hinner_int, hsupp_ae⟩ := ae_support_zero_of_sq_le b hY_asm hYs hYsq_int hYsq_le
  have : Countable ↥S := hV_sum.countable_support.to_subtype
  have hlint (F : Finset ι) :=
    lintegral_tail_inner_sq_le b hV_pos hV_sum hYs hYsq_int hC hinner_int F
  have hsum_ae : ∀ᵐ ω ∂μ, Summable (fun j : ι ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ) := by
    have hm_tsum : AEMeasurable (fun ω ↦ ∑' j : {j : S // j.1 ∉ (∅ : Finset ι)},
        ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ) μ :=
      AEMeasurable.tsum fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        ((eval j.1.1).continuous.measurable.comp_aemeasurable hYsq_int.aemeasurable)
    filter_upwards [hYs, hsupp_ae, ae_lt_top' hm_tsum
      ((hlint ∅).trans_lt ENNReal.ofReal_lt_top).ne] with ω hωs hω0 hωfin
    have hnn (j : ι) : 0 ≤ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ := by
      rw [← norm_sq_eq_inner_sq hωs (b j)]; positivity
    have hsum_S : Summable (fun j : S ↦ ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) :=
      (Equiv.subtypeUnivEquiv (fun j : S ↦ Finset.notMem_empty j.1)).summable_iff.mp
        ((ENNReal.summable_toReal hωfin.ne).congr fun j ↦ ENNReal.toReal_ofReal (hnn j.1.1))
    have hind : (S.indicator fun j : ι ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ) =
        fun j : ι ↦ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ := funext fun j ↦ by
      by_cases hj : j ∈ S
      · exact Set.indicator_of_mem hj _
      · rw [Set.indicator_of_notMem hj, ← norm_sq_eq_inner_sq hωs (b j), hω0 j hj, norm_zero,
          zero_pow two_ne_zero]
    rw [← hind, ← summable_subtype_iff_indicator]; exact hsum_S
  refine ⟨hsupp_ae, hsum_ae, fun F ↦ ?_⟩
  have hinj : Function.Injective (fun j : {j : S // j.1 ∉ F} ↦ j.1.1) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have hreal_eq : ∀ᵐ ω ∂μ,
      ENNReal.ofReal (∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) =
        ∑' j : {j : S // j.1 ∉ F}, ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ := by
    filter_upwards [hYs, hsupp_ae, hsum_ae] with ω hωs hω0 hωsum
    have hnn (j : ι) : 0 ≤ ⟪b j, ((Y ω) ^ 2) (b j)⟫_ℝ := by
      rw [← norm_sq_eq_inner_sq hωs (b j)]; positivity
    have htsum_eq : ∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ =
        ∑' j : {j : S // j.1 ∉ F}, ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ := by
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun j ↦ (⟨j.1.1.1, j.1.2⟩ : {l : ι // l ∉ F}))
        (fun _ _ h ↦ by
          have h1 := congrArg Subtype.val h
          exact Subtype.ext (Subtype.ext (Subtype.ext h1)))
        (fun j hj ↦ ?_) (fun _ ↦ rfl)
      have hjS : j.1 ∈ S := by
        by_contra hnot
        exact hj (by
          dsimp only
          rw [← norm_sq_eq_inner_sq hωs (b j.1), hω0 j.1 hnot, norm_zero, zero_pow two_ne_zero])
      exact ⟨⟨⟨⟨j.1, hjS⟩, j.2⟩, hj⟩, rfl⟩
    have hωsum' : Summable (fun j : {j : S // j.1 ∉ F} ↦ ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ) :=
      hωsum.comp_injective hinj
    rw [htsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun j : {j : S // j.1 ∉ F} ↦ hnn j.1.1) hωsum']
  have hfn_nn : ∀ᵐ ω ∂μ, 0 ≤ ∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ := by
    filter_upwards [hYs] with ω hωs
    exact tsum_nonneg fun j ↦ by rw [← norm_sq_eq_inner_sq hωs (b j.1)]; positivity
  have hm_S : AEMeasurable (fun ω ↦ ∑' j : {j : S // j.1 ∉ F},
      ENNReal.ofReal ⟪b j.1.1, ((Y ω) ^ 2) (b j.1.1)⟫_ℝ) μ :=
    AEMeasurable.tsum fun j ↦ ENNReal.measurable_ofReal.comp_aemeasurable
      ((eval j.1.1).continuous.measurable.comp_aemeasurable hYsq_int.aemeasurable)
  have hfn_aem : AEMeasurable
      (fun ω ↦ ∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) μ :=
    (ENNReal.measurable_toReal.comp_aemeasurable hm_S).congr (by
      filter_upwards [hreal_eq, hfn_nn] with ω hEq hnn
      simp only [Function.comp_apply, ← hEq, ENNReal.toReal_ofReal hnn])
  have hlint_fn := (lintegral_congr_ae hreal_eq).trans_le (hlint F)
  have hint_fn : Integrable (fun ω ↦ ∑' j : {j : ι // j ∉ F}, ⟪b j.1, ((Y ω) ^ 2) (b j.1)⟫_ℝ) μ :=
    ⟨hfn_aem.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hfn_nn).mpr (hlint_fn.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint_fn, ?_⟩
  have hR_nn : 0 ≤ C * ∑' j : {j : ι // j ∉ F}, ⟪b j.1, V_op (b j.1)⟫_ℝ :=
    mul_nonneg hC (tsum_nonneg fun j ↦ hV_nn j.1)
  rw [← ENNReal.ofReal_le_ofReal_iff hR_nn, ofReal_integral_eq_lintegral_ofReal hint_fn hfn_nn]
  exact hlint_fn

private lemma norm_sub_proj_le_of_tail (b : HilbertBasis ι ℝ V) (F : Finset ι)
    {A : V →L[ℝ] V} (hA : IsSelfAdjoint A)
    (hAsum : Summable (fun l : ι ↦ ⟪b l, (A ^ 2) (b l)⟫_ℝ)) :
    ‖A - projF b F * A * projF b F‖ ≤
      2 * Real.sqrt (∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ) := by
  let P := projF b F; let Q := (1 : V →L[ℝ] V) - P
  have hQadj : Q.adjoint = Q := by
    simp only [Q, map_sub, ContinuousLinearMap.adjoint_one]
    exact congrArg (1 - ·) (isSelfAdjoint_projF b F)
  have hQ_norm : ‖Q * A‖ ≤ Real.sqrt (∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    have hparse : HasSum (fun l : ι ↦ ⟪b l, Q (A x)⟫_ℝ ^ 2) ⟪Q (A x), Q (A x)⟫_ℝ :=
      (b.hasSum_inner_mul_inner (Q (A x)) (Q (A x))).congr_fun fun l ↦ by
        rw [real_inner_comm (b l), sq]
    have hQmem (l : ι) (hl : l ∈ F) : ⟪b l, Q (A x)⟫_ℝ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQadj,
        show Q (b l) = 0 by simp [Q, P, projF_apply_basis_mem b F hl], inner_zero_left]
    have hQnot (l : ι) (hl : l ∉ F) : ⟪b l, Q (A x)⟫_ℝ = ⟪A (b l), x⟫_ℝ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQadj,
        show Q (b l) = b l by simp [Q, P, projF_apply_basis_notMem b F hl],
        ← ContinuousLinearMap.adjoint_inner_left, show A.adjoint = A from hA]
    have hsq_eq : ‖Q (A x)‖ ^ 2 = ∑' l : {l : ι // l ∉ F}, ⟪A (b l.1), x⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hparse.tsum_eq,
        ← hparse.summable.tsum_subtype_add_tsum_subtype_compl (F : Set ι)]
      have hzero : (∑' l : (F : Set ι), ⟪b l.1, Q (A x)⟫_ℝ ^ 2) = 0 := by
        simp [fun l : (F : Set ι) ↦ hQmem l.1 l.2]
      rw [hzero, zero_add]; exact tsum_congr fun l ↦ by rw [hQnot l.1 l.2]
    have htail_le : ∑' l : {l : ι // l ∉ F}, ⟪A (b l.1), x⟫_ℝ ^ 2 ≤
        (∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ) * ‖x‖ ^ 2 := by
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun l ↦ ?_) ((hparse.summable.subtype _).congr fun l ↦ by
        dsimp only [Function.comp_apply]; rw [hQnot l.1 l.2]) ((hAsum.subtype _).mul_right _)
      rw [← norm_sq_eq_inner_sq hA (b l.1), ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    have htail_nn : 0 ≤ ∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ :=
      tsum_nonneg fun l ↦ by rw [← norm_sq_eq_inner_sq hA (b l.1)]; positivity
    have hsq_le : ‖(Q * A) x‖ ^ 2 ≤
        (Real.sqrt (∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ) * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt htail_nn, mul_apply_eq_comp, hsq_eq]; exact htail_le
    nlinarith [norm_nonneg ((Q * A) x),
      mul_nonneg (Real.sqrt_nonneg (∑' l : {l : ι // l ∉ F}, ⟪b l.1, (A ^ 2) (b l.1)⟫_ℝ))
        (norm_nonneg x)]
  have hAQ : ‖A * Q‖ = ‖Q * A‖ := by
    rw [← ContinuousLinearMap.adjoint.norm_map (A * Q)]
    have : (A * Q).adjoint = Q * A := by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hQadj,
        show A.adjoint = A from hA]
    rw [this]
  rw [show A - P * A * P = Q * A + P * (A * Q) by
    simp only [Q, P, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel]
  calc ‖Q * A + P * (A * Q)‖ ≤ ‖Q * A‖ + ‖P * (A * Q)‖ := norm_add_le _ _
    _ ≤ ‖Q * A‖ + 1 * ‖Q * A‖ := add_le_add le_rfl ((norm_mul_le _ _).trans (by
        rw [hAQ]; exact mul_le_mul_of_nonneg_right (norm_projF_le_one b F) (norm_nonneg _)))
    _ = 2 * ‖Q * A‖ := by ring
    _ ≤ 2 * Real.sqrt _ := by linarith

/-- Almost-sure convergence of the compressed operator norms of an empirical average along any
monotone finite exhaustion of the diagonal support of `V_op`. -/
theorem tendsto_norm_compF_of_sum_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [DecidableEq ι] (b : HilbertBasis ι ℝ V)
    {V_op : V →L[ℝ] V} (hV_pos : V_op.IsPositive) (hV_tr : V_op.nuclearENorm < ⊤)
    {F : ℕ → Finset ι} (hF_mono : Monotone F)
    (hF_union : (⋃ k, (F k : Set ι)) = Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ))
    {N : ℕ} {Y : Fin N → Ω → (V →L[ℝ] V)} {D : Fin N → (V →L[ℝ] V)}
    (hY_asm : ∀ i, AEStronglyMeasurable (Y i) μ) (hYs : ∀ i, ∀ᵐ ω ∂μ, IsSelfAdjoint (Y i ω))
    (hYsq_int : ∀ i, Integrable (fun ω ↦ (Y i ω) ^ 2) μ)
    {C : ℝ} (hC : 0 ≤ C) (hYsq_le : ∀ i, ∫ ω, (Y i ω) ^ 2 ∂μ ≤ C • V_op)
    (hD_sa : ∀ i, IsSelfAdjoint (D i))
    (hD_zero : ∀ i, ∀ j ∉ Function.support (fun l : ι ↦ ⟪b l, V_op (b l)⟫_ℝ), D i (b j) = 0)
    (hD_sum : ∀ i, Summable (fun j : ι ↦ ⟪b j, ((D i) ^ 2) (b j)⟫_ℝ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k ↦ ‖compF b (F k) ((N : ℝ)⁻¹ • ∑ i : Fin N, (Y i ω - D i))‖)
      atTop (𝓝 ‖(N : ℝ)⁻¹ • ∑ i : Fin N, (Y i ω - D i)‖) := by
  let S := Function.support (fun j : ι ↦ ⟪b j, V_op (b j)⟫_ℝ)
  have h1 (i : Fin N) := ae_support_and_tail_bound b hV_pos hV_tr (hY_asm i) (hYs i)
    (hYsq_int i) hC (hYsq_le i)
  filter_upwards
    [(ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr fun i _ ↦ (h1 i).1,
     (ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr fun i _ ↦ (h1 i).2.1,
     (ae_ball_iff (Finset.univ : Finset (Fin N)).countable_toSet).mpr fun i _ ↦ hYs i]
    with ω hω0 hωsum hωsa
  have h_conv (A : V →L[ℝ] V) (hA : IsSelfAdjoint A) (hA0 : ∀ j ∉ S, A (b j) = 0)
      (hAsum : Summable (fun l : ι ↦ ⟪b l, (A ^ 2) (b l)⟫_ℝ)) :
      Tendsto (fun k ↦ ‖A - projF b (F k) * A * projF b (F k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ norm_sub_proj_le_of_tail b (F k) hA hAsum) ?_
    have hsup : Function.support (fun l : ι ↦ ⟪b l, (A ^ 2) (b l)⟫_ℝ) ⊆ S := fun l hl ↦ by
      by_contra hnot
      exact hl (by
        dsimp only
        rw [← norm_sq_eq_inner_sq hA (b l), hA0 l hnot, norm_zero, zero_pow two_ne_zero])
    simpa using ((Real.continuous_sqrt.tendsto 0).comp (tendsto_tail_tsum_zero hAsum
      (fun l ↦ by rw [← norm_sq_eq_inner_sq hA (b l)]; positivity)
      hsup hF_mono hF_union)).const_mul 2
  have h_each (i : Fin N) (hi : i ∈ Finset.univ) :
      Tendsto (fun k ↦ ‖(Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k)‖)
        atTop (𝓝 0) := by
    have hle (k : ℕ) :
        ‖(Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k)‖ ≤
          ‖Y i ω - projF b (F k) * Y i ω * projF b (F k)‖ +
            ‖D i - projF b (F k) * D i * projF b (F k)‖ := by
      rw [show (Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k) =
          (Y i ω - projF b (F k) * Y i ω * projF b (F k)) -
            (D i - projF b (F k) * D i * projF b (F k)) by simp only [mul_sub, sub_mul]; abel]
      exact norm_sub_le _ _
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle (by
      simpa using (h_conv (Y i ω) (hωsa i hi) (hω0 i hi) (hωsum i hi)).add
        (h_conv (D i) (hD_sa i) (hD_zero i) (hD_sum i)))
  have h_sum_lim : Tendsto
      (fun k ↦ ∑ i : Fin N, ‖(Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k)‖)
      atTop (𝓝 0) := by
    have hgen : ∀ s : Finset (Fin N), Tendsto
        (fun k ↦ ∑ i ∈ s, ‖(Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k)‖)
        atTop (𝓝 0) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert a s' ha ih =>
        simp_rw [Finset.sum_insert ha]
        simpa using (h_each a (Finset.mem_univ a)).add ih
    exact hgen Finset.univ
  set A₀ : V →L[ℝ] V := (N : ℝ)⁻¹ • ∑ i : Fin N, (Y i ω - D i)
  have hdiff_lim : Tendsto (fun k ↦ ‖A₀ - projF b (F k) * A₀ * projF b (F k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using h_sum_lim.const_mul (N : ℝ)⁻¹)
    rw [show A₀ - projF b (F k) * A₀ * projF b (F k) =
        (N : ℝ)⁻¹ • ∑ i : Fin N, ((Y i ω - D i) - projF b (F k) * (Y i ω - D i) * projF b (F k)) by
      simp only [A₀, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
        ← smul_sub, ← Finset.sum_sub_distrib], norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdiff_lim ε hε
  exact ⟨K, fun k hk ↦ by
    have h := hK k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
    rw [Real.dist_eq]; change |‖compFLin b (F k) A₀‖ - ‖A₀‖| < ε
    rw [norm_compFLin_eq_norm_proj, abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans_lt h⟩

end CompressionLimit

end ProbabilityTheory

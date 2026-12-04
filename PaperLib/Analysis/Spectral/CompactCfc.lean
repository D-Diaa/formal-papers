/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import PaperLib.Analysis.InnerProductSpace.SpectralScale
import Mathlib.Topology.TietzeExtension
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Order.Northcott.Enumeration

/-!
# Continuous Functional Calculus, Singular Values, and Heinz–Kato Range Inclusion

Infinite-dimensional real Hilbert-space continuous functional calculus for compact operators,
monotone functional rescaling of approximation/singular values, canonical `ℕ`-indexed singular value
decompositions of infinite-rank compact operators, and the Heinz–Kato range-inclusion equality under
two-sided norm equivalence.

Mathlib's `ContinuousLinearMap.ker_adjoint_comp_self` is re-exported via
`Mathlib.Analysis.InnerProductSpace.Adjoint` for `(A.adjoint ∘L A).ker = A.ker`. The
infinite-dimensional eigenvector action lemma
`ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuousOn` assumes continuity on
`spectrum ℝ T` (avoiding collision with `TauCeti`'s finite-dimensional
`ContinuousLinearMap.cfc_apply_of_apply_eq_smul`).

## Main declarations

* `ContinuousLinearMap.cfc_apply_of_apply_eq_smul_of_continuousOn`: on any complete real Hilbert
  space, `cfc f T x = f μ • x` whenever `T` is self-adjoint, `T x = μ • x`, and `f` is continuous
  on `spectrum ℝ T`.
* `ContinuousLinearMap.isCompactOperator_cfc`: `cfc f T` is compact when `T` is compact
  self-adjoint, `f` is continuous on `spectrum ℝ T`, and `f 0 = 0`.
* `ContinuousLinearMap.isSelfAdjoint_cfc`, `ContinuousLinearMap.nonneg_cfc_of_nonneg`:
  self-adjointness and Loewner positivity of `cfc f T` on real Hilbert spaces.
* `ContinuousLinearMap.spectrum_adjoint_comp_self_subset`,
  `ContinuousLinearMap.ker_cfc_adjoint_comp_self_of_pos`,
  `ContinuousLinearMap.modulus_eq_cfc_sqrt`: spectral interval `[0, ‖A‖ ^ 2]`, kernel invariance
  for positive continuous multipliers of `A.adjoint ∘L A`, and
  `A.modulus = cfc Real.sqrt (A† ∘L A)`.
* `MeasureTheory.decreasingRearrangement_comp_of_monotoneOn`,
  `ContinuousLinearMap.singularValue_cfc_adjoint_comp_self`: commutation of
  `decreasingRearrangement` with continuous monotone maps fixing `0`, and
  `aₙ(cfc f (A† ∘L A)) = f (aₙ(A) ^ 2)`.
* `ContinuousLinearMap.infinite_rank_iff_forall_singularValue_pos`,
  `ContinuousLinearMap.exists_svd_nat_of_infinite_rank`,
  `ContinuousLinearMap.exists_svd_hilbertBasis_nat_of_injective`: canonical `ℕ`-indexed SVD for
  infinite-rank (and injective) compact operators.
* `ContinuousLinearMap.range_rpow_adjoint_comp_self_eq_of_norm_equiv`: infinite-dimensional
  Heinz–Kato range equality `range ((A† ∘L A)^(p/(2a))) = range (B^(p/a))` under two-sided norm
  equivalence `m ‖B x‖ ≤ ‖A x‖ ≤ M ‖B x‖`.
* `ContinuousLinearMap.harmonicDiagL2`, `ContinuousLinearMap.witness_compactCfc_harmonicDiag_l2`,
  `ContinuousLinearMap.witness_range_rpow_harmonicDiag_l2`,
  `ContinuousLinearMap.witness_not_isCompactOperator_cfc_of_apply_zero_ne_zero_l2`: positive and
  sharpness witnesses on `ℓ²(ℕ, ℝ)`.
-/

@[expose] public section

open Filter Topology InnerProductSpace
open scoped ENNReal InnerProductSpace NNReal Polynomial lp

namespace ContinuousLinearMap

/-! ### 1. Continuous Functional Calculus on Eigenvectors and Compact Operators -/

section CfcRealHilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma aeval_apply_of_apply_eq_smul (T : X →L[ℝ] X) {x : X} {μ : ℝ}
    (hx : T x = μ • x) (p : ℝ[X]) : Polynomial.aeval T p x = p.eval μ • x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : (T ^ n) x = μ ^ n • x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_def, comp_apply, ih, map_smul, hx, smul_smul, pow_succ', mul_comm μ]
    rw [mul_def, comp_apply, hpow, smul_apply, one_apply_eq_self, smul_smul]

private lemma exists_continuousMap_eqOn_spectrum (T : X →L[ℝ] X)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) :
    ∃ g : C(ℝ, ℝ), Set.EqOn g f (spectrum ℝ T) := by
  have hclosed : IsClosed (spectrum ℝ T) :=
    (ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) T).isClosed
  let f₀ : C(spectrum ℝ T, ℝ) := ⟨fun t ↦ f t, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g, hg⟩ := f₀.exists_restrict_eq hclosed
  refine ⟨g, fun t ht ↦ ?_⟩
  exact congrArg (fun h : C(spectrum ℝ T, ℝ) ↦ h ⟨t, ht⟩) hg

private lemma spectrum_subset_Icc_norm {T : X →L[ℝ] X} (hT : IsSelfAdjoint T) :
    spectrum ℝ T ⊆ Set.Icc (-‖T‖) ‖T‖ := by
  intro t ht
  rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
  exact IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ) T ht hT

private lemma mem_spectrum_of_apply_eq_smul {T : X →L[ℝ] X} {x : X} {μ : ℝ}
    (hx0 : x ≠ 0) (hx : T x = μ • x) : μ ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff]
  intro hunit
  have h0 : (algebraMap ℝ (X →L[ℝ] X) μ - T) x = 0 := by
    simp [ContinuousLinearMap.algebraMap_apply, hx]
  have hinj : Function.Injective (algebraMap ℝ (X →L[ℝ] X) μ - T) :=
    (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  exact hx0 (hinj (h0.trans (map_zero _).symm))

/-- **Eigenvector action of the continuous functional calculus** on any complete real Hilbert space
for functions continuous on the spectrum of `T`. -/
theorem cfc_apply_of_apply_eq_smul_of_continuousOn {T : X →L[ℝ] X} (hT : IsSelfAdjoint T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) {x : X} {μ : ℝ} (hx : T x = μ • x) :
    cfc f T x = f μ • x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hμ : μ ∈ spectrum ℝ T := mem_spectrum_of_apply_eq_smul hx0 hx
  obtain ⟨g, hg⟩ := exists_continuousMap_eqOn_spectrum T hf
  have hcfc_eq : cfc f T = cfc g T := cfc_congr (fun t ht ↦ (hg ht).symm)
  rw [hcfc_eq, ← hg hμ]
  have hnorm : ∀ ε : ℝ, 0 < ε → ‖cfc g T x - g μ • x‖ ≤ (ε + ε) * ‖x‖ := by
    intro ε hε
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖T‖) ‖T‖ g
      g.continuous.continuousOn ε hε
    have hsub : cfc g T - cfc p.eval T = cfc (fun t ↦ g t - p.eval t) T :=
      (cfc_sub (fun t ↦ g t) p.eval T g.continuous.continuousOn
        p.continuous.continuousOn).symm
    have hnorm_sub : ‖cfc g T - cfc p.eval T‖ ≤ ε := by
      rw [hsub]
      refine norm_cfc_le hε.le fun t ht ↦ ?_
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact (hp t (spectrum_subset_Icc_norm hT ht)).le
    have hp_act : cfc p.eval T x = p.eval μ • x := by
      rw [cfc_polynomial p T hT]
      exact aeval_apply_of_apply_eq_smul T hx p
    calc
      ‖cfc g T x - g μ • x‖
          = ‖(cfc g T - cfc p.eval T) x + (p.eval μ - g μ) • x‖ := by
            congr 1
            rw [sub_apply, hp_act, sub_smul]
            abel
      _ ≤ ‖(cfc g T - cfc p.eval T) x‖ + ‖(p.eval μ - g μ) • x‖ := norm_add_le _ _
      _ ≤ ‖cfc g T - cfc p.eval T‖ * ‖x‖ + |p.eval μ - g μ| * ‖x‖ := by
            gcongr
            · exact (cfc g T - cfc p.eval T).le_opNorm x
            · rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ε * ‖x‖ + ε * ‖x‖ := by
            gcongr
            exact (hp μ (spectrum_subset_Icc_norm hT hμ)).le
      _ = (ε + ε) * ‖x‖ := by ring
  have hzero : ‖cfc g T x - g μ • x‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hε : 0 < δ / (2 * (‖x‖ + 1)) := by positivity
    refine (hnorm _ hε).trans ?_
    have hx_pos : 0 < ‖x‖ + 1 := by positivity
    calc
      (δ / (2 * (‖x‖ + 1)) + δ / (2 * (‖x‖ + 1))) * ‖x‖
          = δ * (‖x‖ / (‖x‖ + 1)) := by field_simp [hx_pos.ne']; norm_num
      _ ≤ δ * 1 := by
            gcongr
            exact (div_le_one hx_pos).mpr (by linarith)
      _ = 0 + δ := by ring
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- **Compactness under continuous functional calculus.** If `T` is compact and self-adjoint,
`f` is continuous on `spectrum ℝ T`, and `f 0 = 0`, then `cfc f T` is a compact operator. -/
theorem isCompactOperator_cfc {T : X →L[ℝ] X} (hTc : IsCompactOperator T) (hT : IsSelfAdjoint T)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) (hf0 : f 0 = 0) :
    IsCompactOperator (cfc f T : X →L[ℝ] X) := by
  by_cases h0 : (0 : ℝ) ∈ spectrum ℝ T
  · obtain ⟨g, hg⟩ := exists_continuousMap_eqOn_spectrum T hf
    have hg0 : g 0 = 0 := by rw [hg h0, hf0]
    have hcfc_eq : cfc f T = cfc g T := cfc_congr (fun t ht ↦ (hg ht).symm)
    rw [hcfc_eq]
    have hex : ∀ n : ℕ, ∃ q : ℝ[X],
        q.eval 0 = 0 ∧ ‖cfc g T - cfc q.eval T‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-‖T‖) ‖T‖ g
        g.continuous.continuousOn ((1 / ((n : ℝ) + 1)) / 2) (half_pos hε)
      refine ⟨p - Polynomial.C (p.eval 0), by simp, ?_⟩
      have hsub : cfc g T - cfc (p - Polynomial.C (p.eval 0)).eval T =
          cfc (fun t ↦ g t - (p - Polynomial.C (p.eval 0)).eval t) T :=
        (cfc_sub (fun t ↦ g t) (p - Polynomial.C (p.eval 0)).eval T g.continuous.continuousOn
          (p - Polynomial.C (p.eval 0)).continuous.continuousOn).symm
      rw [hsub]
      refine norm_cfc_le hε.le fun t ht ↦ ?_
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-‖T‖) ‖T‖ :=
        ⟨neg_nonpos.mpr (norm_nonneg T), norm_nonneg T⟩
      have hp0 : |p.eval 0| < (1 / ((n : ℝ) + 1)) / 2 := by
        simpa [hg0] using hp 0 h0_mem
      have hpt : |p.eval t - g t| < (1 / ((n : ℝ) + 1)) / 2 :=
        hp t (spectrum_subset_Icc_norm hT ht)
      rw [Real.norm_eq_abs, Polynomial.eval_sub, Polynomial.eval_C]
      calc
        |g t - (p.eval t - p.eval 0)| = |(g t - p.eval t) + p.eval 0| := by ring_nf
        _ ≤ |g t - p.eval t| + |p.eval 0| := abs_add_le _ _
        _ = |p.eval t - g t| + |p.eval 0| := by rw [abs_sub_comm]
        _ ≤ (1 / ((n : ℝ) + 1)) / 2 + (1 / ((n : ℝ) + 1)) / 2 := add_le_add hpt.le hp0.le
        _ = 1 / ((n : ℝ) + 1) := add_halves _
    choose q hq0 hq_bound using hex
    have hcompact_q : ∀ n : ℕ, IsCompactOperator (cfc (q n).eval T : X →L[ℝ] X) := by
      intro n
      have hdvd : Polynomial.X ∣ q n := by
        simpa using Polynomial.dvd_iff_isRoot.mpr (hq0 n)
      obtain ⟨r, hr⟩ := hdvd
      rw [cfc_polynomial (q n) T hT, hr, map_mul, Polynomial.aeval_X, mul_def]
      exact hTc.comp_clm (Polynomial.aeval T r)
    have htend : Tendsto (fun n ↦ cfc (q n).eval T) atTop (𝓝 (cfc g T)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [norm_sub_rev]
      exact hq_bound n
    exact isCompactOperator_of_tendsto htend (Eventually.of_forall hcompact_q)
  · have hunit : IsUnit T := (spectrum.zero_notMem_iff ℝ).mp h0
    have hid_clm : IsCompactOperator (ContinuousLinearMap.id ℝ X) := by
      have hcomp : Ring.inverse T ∘L T = ContinuousLinearMap.id ℝ X := by
        rw [← mul_def, Ring.inverse_mul_cancel T hunit, one_def]
      rw [← hcomp]
      exact hTc.clm_comp (Ring.inverse T)
    have hid : IsCompactOperator (_root_.id : X → X) := by simpa using hid_clm
    have : FiniteDimensional ℝ X := FiniteDimensional.of_isCompactOperator_id hid
    exact LinearMap.HasFiniteRange.isCompactOperator
      (Module.Finite.iff_fg.mp inferInstance)

/-- Every continuous functional calculus image `cfc f T` on a complete real Hilbert space is
self-adjoint. -/
theorem isSelfAdjoint_cfc (f : ℝ → ℝ) (T : X →L[ℝ] X) : IsSelfAdjoint (cfc f T) :=
  IsSelfAdjoint.cfc

/-- If `f` is nonnegative on `spectrum ℝ T`, then `cfc f T` is nonnegative in the Loewner order. -/
theorem nonneg_cfc_of_nonneg {T : X →L[ℝ] X} {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ T, 0 ≤ f μ) :
    0 ≤ cfc f T :=
  cfc_nonneg hf

end CfcRealHilbert

section AdjointCompSelf

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The real spectrum of `A.adjoint ∘L A` is contained in `[0, ‖A‖ ^ 2]`. -/
theorem spectrum_adjoint_comp_self_subset (A : X →L[ℝ] Y) :
    spectrum ℝ (A.adjoint ∘L A) ⊆ Set.Icc 0 (‖A‖ ^ 2) := by
  intro t ht
  have hpos : 0 ≤ A.adjoint ∘L A := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hpos ht
  have ht_norm : t ≤ ‖A‖ ^ 2 := by
    have hle := IsometricContinuousFunctionalCalculus.norm_spectrum_le (𝕜 := ℝ)
      (A.adjoint ∘L A) ht hpos.isSelfAdjoint
    rw [Real.norm_eq_abs, abs_of_nonneg ht0, norm_adjoint_comp_self, ← sq] at hle
    exact hle
  exact ⟨ht0, ht_norm⟩

/-- For a compact operator `A : X →L[ℝ] Y` and a continuous function `f : ℝ → ℝ` on `[0, ∞)`
with `f 0 = 0` and `f t > 0` for `t > 0`, the kernel of `cfc f (A.adjoint ∘L A)` equals the kernel
of `A`. -/
theorem ker_cfc_adjoint_comp_self_of_pos {A : X →L[ℝ] Y} (hAc : IsCompactOperator A)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) (hf0 : f 0 = 0)
    (hf_pos : ∀ t > 0, 0 < f t) :
    LinearMap.ker ((cfc f (A.adjoint ∘L A) : X →L[ℝ] X) : X →ₗ[ℝ] X) =
      LinearMap.ker (A : X →ₗ[ℝ] Y) := by
  set T : X →L[ℝ] X := A.adjoint ∘L A
  have hTc : IsCompactOperator T := hAc.clm_comp A.adjoint
  have hT_pos := isPositive_adjoint_comp_self A
  have hT_sa : IsSelfAdjoint T := hT_pos.isSelfAdjoint
  have hf_spec : ContinuousOn f (spectrum ℝ T) :=
    hf_cont.mono ((spectrum_adjoint_comp_self_subset A).trans Set.Icc_subset_Ici_self)
  obtain ⟨s, b, ν, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  have hTb (i : s) : T (b i) = ν i • b i := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have hν0 (i : s) : 0 ≤ ν i := by
    have hmem : ν i ∈ spectrum ℝ T :=
      mem_spectrum_of_apply_eq_smul (b.orthonormal.ne_zero i) (hTb i)
    exact (spectrum_adjoint_comp_self_subset A hmem).1
  have hcfc_b (i : s) : cfc f T (b i) = f (ν i) • b i :=
    cfc_apply_of_apply_eq_smul_of_continuousOn hT_sa hf_spec (hTb i)
  have hcfc_sa : IsSelfAdjoint (cfc f T) := isSelfAdjoint_cfc f T
  have hrepr_cfc (x : X) (i : s) : b.repr (cfc f T x) i = f (ν i) * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    calc
      ⟪b i, cfc f T x⟫_ℝ = ⟪b i, (cfc f T).adjoint x⟫_ℝ := by rw [hcfc_sa.adjoint_eq]
      _ = ⟪cfc f T (b i), x⟫_ℝ := adjoint_inner_right (cfc f T) (b i) x
      _ = f (ν i) * ⟪b i, x⟫_ℝ := by rw [hcfc_b i, inner_smul_left, RCLike.conj_to_real]
  have hrepr_T (x : X) (i : s) : b.repr (T x) i = ν i * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    calc
      ⟪b i, T x⟫_ℝ = ⟪b i, T.adjoint x⟫_ℝ := by rw [hT_sa.adjoint_eq]
      _ = ⟪T (b i), x⟫_ℝ := adjoint_inner_right T (b i) x
      _ = ν i * ⟪b i, x⟫_ℝ := by rw [hTb i, inner_smul_left, RCLike.conj_to_real]
  rw [← ker_adjoint_comp_self A]
  ext x
  simp only [LinearMap.mem_ker, coe_coe]
  have hzero_iff (y : X) : y = 0 ↔ ∀ i : s, b.repr y i = 0 :=
    ⟨fun hy i ↦ by simp [hy], fun hy ↦ b.repr.injective (lp.ext (funext fun i ↦ by simp [hy i]))⟩
  rw [hzero_iff (cfc f T x), hzero_iff (T x)]
  refine forall_congr' fun i ↦ ?_
  simp_rw [hrepr_cfc, hrepr_T, mul_eq_zero]
  rcases eq_or_lt_of_le (hν0 i) with h0 | hpos
  · simp [← h0, hf0]
  · simp [hpos.ne', (hf_pos (ν i) hpos).ne']

/-- The operator modulus `A.modulus` equals `cfc Real.sqrt (A.adjoint ∘L A)`. -/
theorem modulus_eq_cfc_sqrt (A : X →L[ℝ] Y) :
    A.modulus = cfc Real.sqrt (A.adjoint ∘L A) := by
  rw [A.modulus_eq_sqrt,
    CFC.sqrt_eq_real_sqrt _ (nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)),
    cfcₙ_eq_cfc]

end AdjointCompSelf

end ContinuousLinearMap

/-! ### 2. Monotone Functional Rescaling of Singular Values -/

namespace MeasureTheory

open TauCeti in
/-- **Monotone rescaling of decreasing rearrangements.** If `r : ι → ℝ` is nonnegative and tends to
`0` cofinitely, and `f : ℝ → ℝ` is continuous and monotone on `[0, ∞)` with `f 0 = 0`, then
applying `f` commutes with taking the `n`-th decreasing rearrangement. -/
theorem decreasingRearrangement_comp_of_monotoneOn {ι : Type*} {r : ι → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hf_cont : ContinuousOn f (Set.Ici 0)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun i ↦ f (r i)) n =
      f (TauCeti.decreasingRearrangement r n) := by
  classical
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
  have hrbdd : BddAbove (Set.range r) := hr.bddAbove_range_of_cofinite
  have hfr : Tendsto (fun i ↦ f (r i)) cofinite (𝓝 0) := by
    have hwithin : Tendsto r cofinite (𝓝[Set.Ici 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall hr0⟩
    rw [← hf0]
    exact (hf_cont 0 h0_mem).tendsto.comp hwithin
  have hfbdd : BddAbove (Set.range fun i ↦ f (r i)) := hfr.bddAbove_range_of_cofinite
  set x := TauCeti.decreasingRearrangement r n
  have hx0 : 0 ≤ x := decreasingRearrangement_nonneg n
  refine le_antisymm ?_ ?_
  · have hfin := finite_setOf_decreasingRearrangement_lt hrbdd n
    have hs_card : hfin.toFinset.card ≤ n :=
      card_le_of_forall_decreasingRearrangement_lt hrbdd fun i hi ↦ by
        simpa [Set.Finite.mem_toFinset] using hi
    have hfx0 : 0 ≤ f x := hf0 ▸ hf_mono h0_mem hx0 hx0
    refine decreasingRearrangement_le_of_card_le hfx0 hs_card fun i hi ↦ ?_
    have hrix : r i ≤ x := not_lt.mp fun hlt ↦ hi (hfin.mem_toFinset.mpr hlt)
    exact hf_mono (hr0 i) hx0 hrix
  · rcases eq_or_lt_of_le hx0 with hx_eq | hx_pos
    · rw [← hx_eq, hf0]
      exact decreasingRearrangement_nonneg n
    · let y : ℕ → ℝ := fun k ↦ (k : ℝ) / ((k : ℝ) + 1) * x
      have hy_nonneg (k : ℕ) : 0 ≤ y k := by positivity
      have hy_lt (k : ℕ) : y k < x := by
        have hlt1 : (k : ℝ) / ((k : ℝ) + 1) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        simpa [y] using mul_lt_of_lt_one_left hx_pos hlt1
      have hbound (k : ℕ) :
          f (y k) ≤ TauCeti.decreasingRearrangement (fun i ↦ f (r i)) n := by
        obtain ⟨s, hs_card, hs_lt⟩ := (lt_decreasingRearrangement_iff hrbdd (hy_nonneg k) n).mp
          (hy_lt k)
        exact le_decreasingRearrangement hfbdd hs_card fun i hi ↦
          hf_mono (hy_nonneg k) (hr0 i) (hs_lt i hi).le
      have hy_tend_ratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at h1
        refine h1.congr fun k ↦ ?_
        have hk : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk]
        ring
      have hy_tend : Tendsto y atTop (𝓝[Set.Ici 0] x) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hy_nonneg⟩
        simpa [y] using hy_tend_ratio.mul_const x
      exact le_of_tendsto ((hf_cont x hx0).tendsto.comp hy_tend) (Eventually.of_forall hbound)

end MeasureTheory

namespace ContinuousLinearMap

section SingularValueCfc

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Monotone rescaling of singular values.** For a compact operator `A : X →L[ℝ] Y` and a
continuous monotone function `f : ℝ → ℝ` on `[0, ∞)` with `f 0 = 0`,
`(cfc f (A.adjoint ∘L A)).singularValue n = f (A.singularValue n ^ 2)`. -/
theorem singularValue_cfc_adjoint_comp_self {A : X →L[ℝ] Y} (hAc : IsCompactOperator A)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_mono : MonotoneOn f (Set.Ici 0))
    (hf0 : f 0 = 0) (n : ℕ) :
    ((cfc f (A.adjoint ∘L A)).singularValue n : ℝ) = f ((A.singularValue n : ℝ) ^ 2) := by
  set T : X →L[ℝ] X := A.adjoint ∘L A
  have hTc : IsCompactOperator T := hAc.clm_comp A.adjoint
  have hT_pos := isPositive_adjoint_comp_self A
  have hT_sa : IsSelfAdjoint T := hT_pos.isSelfAdjoint
  have hf_spec : ContinuousOn f (spectrum ℝ T) :=
    hf_cont.mono ((spectrum_adjoint_comp_self_subset A).trans Set.Icc_subset_Ici_self)
  obtain ⟨s, b, ν, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  have hTb (i : s) : T (b i) = ν i • b i := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have hν0 (i : s) : 0 ≤ ν i := by
    have hmem : ν i ∈ spectrum ℝ T :=
      mem_spectrum_of_apply_eq_smul (b.orthonormal.ne_zero i) (hTb i)
    exact (spectrum_adjoint_comp_self_subset A hmem).1
  have hA_orth : Pairwise fun i j : s ↦ ⟪A (b i), A (b j)⟫_ℝ = 0 := by
    intro i j hij
    calc
      ⟪A (b i), A (b j)⟫_ℝ = ⟪b i, T (b j)⟫_ℝ := (adjoint_inner_right A (b i) (A (b j))).symm
      _ = ν j * ⟪b i, b j⟫_ℝ := by rw [hTb j, inner_smul_right]
      _ = 0 := by rw [b.orthonormal.inner_eq_zero hij, mul_zero]
  have hA_norm_sq (i : s) : ‖A (b i)‖ ^ 2 = ν i := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪A (b i), A (b i)⟫_ℝ = ⟪b i, T (b i)⟫_ℝ := (adjoint_inner_right A (b i) (A (b i))).symm
      _ = ν i * ⟪b i, b i⟫_ℝ := by rw [hTb i, inner_smul_right]
      _ = ν i := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  have hcfc_b (i : s) : cfc f T (b i) = f (ν i) • b i :=
    cfc_apply_of_apply_eq_smul_of_continuousOn hT_sa hf_spec (hTb i)
  have hcfc_orth : Pairwise fun i j : s ↦ ⟪cfc f T (b i), cfc f T (b j)⟫_ℝ = 0 := by
    intro i j hij
    rw [hcfc_b i, hcfc_b j, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij]
    ring
  have hf_nn (i : s) : 0 ≤ f (ν i) :=
    hf0 ▸ hf_mono (Set.mem_Ici.mpr le_rfl) (hν0 i) (hν0 i)
  have hcfc_norm (i : s) : ‖cfc f T (b i)‖ = f (ν i) := by
    rw [hcfc_b i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_of_nonneg (hf_nn i)]
  have hν_tend : Tendsto ν cofinite (𝓝 0) := by
    simpa [hA_norm_sq] using (b.orthonormal.tendsto_norm_apply_cofinite hAc).pow 2
  have hA_sq_rearr :
      (A.singularValue n : ℝ) ^ 2 = TauCeti.decreasingRearrangement ν n := by
    rw [b.singularValue_eq_decreasingRearrangement hA_orth n]
    have hsq := MeasureTheory.decreasingRearrangement_comp_of_monotoneOn
      (f := fun t : ℝ ↦ t ^ 2) (fun i ↦ norm_nonneg (A (b i)))
      (b.orthonormal.tendsto_norm_apply_cofinite hAc) (by norm_num : (0 : ℝ) ^ 2 = 0)
      (fun x hx y hy hxy ↦ by
        dsimp only
        rw [sq, sq]
        exact mul_le_mul hxy hxy (Set.mem_Ici.mp hx) (Set.mem_Ici.mp hy))
      (continuous_id.pow 2).continuousOn n
    simpa [hA_norm_sq] using hsq.symm
  rw [b.singularValue_eq_decreasingRearrangement hcfc_orth n]
  simp_rw [hcfc_norm]
  rw [MeasureTheory.decreasingRearrangement_comp_of_monotoneOn hν0 hν_tend hf0 hf_mono hf_cont n,
    hA_sq_rearr]

end SingularValueCfc

/-! ### 3. Canonical `ℕ`-Indexed SVD for Infinite-Rank Compact Operators -/

section InfiniteRankRank

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded linear map has all approximation/singular values strictly positive if and only if
its range is infinite-dimensional. -/
theorem infinite_rank_iff_forall_singularValue_pos (A : E →L[𝕜] F) :
    (∀ n : ℕ, 0 < A.singularValue n) ↔
      ¬ FiniteDimensional 𝕜 (LinearMap.range (A : E →ₗ[𝕜] F)) := by
  have hpos_iff (n : ℕ) : 0 < A.singularValue n ↔ ¬ A.rank ≤ n := by
    rw [pos_iff_ne_zero, not_iff_not]
    exact A.singularValue_eq_zero_iff_rank_le
  simp_rw [hpos_iff, not_le]
  constructor
  · intro h hfin
    have hrank : Module.rank 𝕜 (LinearMap.range (A : E →ₗ[𝕜] F)) < Cardinal.aleph0 :=
      Module.rank_lt_aleph0_iff.mpr hfin
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hrank
    have hlt := h m
    change (m : Cardinal) < Module.rank 𝕜 (LinearMap.range (A : E →ₗ[𝕜] F)) at hlt
    rw [hm] at hlt
    exact lt_irrefl _ hlt
  · intro hinf n
    by_contra! hle
    have hlt : Module.rank 𝕜 (LinearMap.range (A : E →ₗ[𝕜] F)) < Cardinal.aleph0 :=
      hle.trans_lt (Cardinal.natCast_lt_aleph0)
    exact hinf (Module.rank_lt_aleph0_iff.mp hlt)

end InfiniteRankRank

section SvdNat

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma decreasingRearrangement_equiv_comp {ι κ : Type*} (e : κ ≃ ι) (r : ι → ℝ)
    (hr : BddAbove (Set.range r)) (n : ℕ) :
    TauCeti.decreasingRearrangement (fun k ↦ r (e k)) n =
      TauCeti.decreasingRearrangement r n := by
  classical
  have hr' : BddAbove (Set.range fun k ↦ r (e k)) :=
    hr.mono (Set.range_comp_subset_range e r)
  have hkey (a : ℝ) (ha : 0 ≤ a) :
      a < TauCeti.decreasingRearrangement (fun k ↦ r (e k)) n ↔
        a < TauCeti.decreasingRearrangement r n := by
    rw [TauCeti.lt_decreasingRearrangement_iff hr' ha, TauCeti.lt_decreasingRearrangement_iff hr ha]
    constructor
    · rintro ⟨s, hcard, hs⟩
      refine ⟨s.map e.toEmbedding, by simp [hcard], fun i hi ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      exact hs k hk
    · rintro ⟨s, hcard, hs⟩
      refine ⟨s.map e.symm.toEmbedding, by simp [hcard], fun k hk ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
      simpa using hs i hi
  have h0' := TauCeti.decreasingRearrangement_nonneg (r := fun k ↦ r (e k)) n
  have h0 := TauCeti.decreasingRearrangement_nonneg (r := r) n
  rcases lt_trichotomy (TauCeti.decreasingRearrangement (fun k ↦ r (e k)) n)
      (TauCeti.decreasingRearrangement r n) with h | h | h
  · exact absurd ((hkey _ h0').mpr h) (lt_irrefl _)
  · exact h
  · exact absurd ((hkey _ h0).mp h) (lt_irrefl _)

private lemma decreasingRearrangement_nat_of_antitone {σ : ℕ → ℝ} (hσ0 : ∀ k, 0 ≤ σ k)
    (hσ : Antitone σ) (k : ℕ) :
    TauCeti.decreasingRearrangement σ k = σ k := by
  have hbdd : BddAbove (Set.range σ) := ⟨σ 0, by rintro _ ⟨m, rfl⟩; exact hσ m.zero_le⟩
  refine le_antisymm ?_ ?_
  · refine TauCeti.decreasingRearrangement_le_of_card_le (hσ0 k)
      (s := Finset.range k) (by simp) fun m hm ↦ ?_
    exact hσ (not_lt.mp (by simpa using hm))
  · refine TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (k + 1)) (by simp)
      fun m hm ↦ ?_
    exact hσ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- **Canonical `ℕ`-indexed SVD for infinite-rank compact operators.** If `A : X →L[ℝ] Y` is compact
and has `0 < A.singularValue n` for all `n : ℕ` (equivalently, infinite-dimensional range), then
there exist orthonormal sequences `(u_k)` in `X` and `(v_k)` in `Y` realizing `A u_k = σ_k v_k`,
`A† v_k = σ_k u_k`, spanning `(ker A)ᗮ`, and expanding `A = ∑' k, σ_k rankOne ℝ (v_k) (u_k)` in
operator norm. -/
theorem exists_svd_nat_of_infinite_rank {A : X →L[ℝ] Y} (hAc : IsCompactOperator A)
    (hσ : ∀ n : ℕ, 0 < A.singularValue n) :
    ∃ (u : ℕ → X) (v : ℕ → Y),
      Orthonormal ℝ u ∧
      Orthonormal ℝ v ∧
      (∀ k, A (u k) = (A.singularValue k : ℝ) • v k) ∧
      (∀ k, A.adjoint (v k) = (A.singularValue k : ℝ) • u k) ∧
      (∀ k, u k ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) ∧
      Submodule.topologicalClosure (Submodule.span ℝ (Set.range u)) =
        (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ ∧
      HasSum (fun k ↦ (A.singularValue k : ℝ) • rankOne ℝ (v k) (u k)) A ∧
      (∀ x : X, HasSum (fun k ↦ ((A.singularValue k : ℝ) * ⟪u k, x⟫_ℝ) • v k) (A x)) := by
  classical
  set T : X →L[ℝ] X := A.adjoint ∘L A
  have hTc : IsCompactOperator T := hAc.clm_comp A.adjoint
  have hT_pos := isPositive_adjoint_comp_self A
  obtain ⟨s, b, ν, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  have hTb (i : s) : T (b i) = ν i • b i := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have hA_orth : Pairwise fun i j : s ↦ ⟪A (b i), A (b j)⟫_ℝ = 0 := by
    intro i j hij
    calc
      ⟪A (b i), A (b j)⟫_ℝ = ⟪b i, T (b j)⟫_ℝ := (adjoint_inner_right A (b i) (A (b j))).symm
      _ = ν j * ⟪b i, b j⟫_ℝ := by rw [hTb j, inner_smul_right]
      _ = 0 := by rw [b.orthonormal.inner_eq_zero hij, mul_zero]
  have hA_norm_sq (i : s) : ‖A (b i)‖ ^ 2 = ν i := by
    rw [← real_inner_self_eq_norm_sq]
    calc
      ⟪A (b i), A (b i)⟫_ℝ = ⟪b i, T (b i)⟫_ℝ := (adjoint_inner_right A (b i) (A (b i))).symm
      _ = ν i * ⟪b i, b i⟫_ℝ := by rw [hTb i, inner_smul_right]
      _ = ν i := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  set J : Set s := {i : s | 0 < ‖A (b i)‖}
  have hJ_fin (R : ℝ) : {i : J | (‖A (b i)‖)⁻¹ ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact Set.finite_empty.subset fun i (hi : (‖A (b i)‖)⁻¹ ≤ R) ↦ by
        have hpos : 0 < (‖A (b i)‖)⁻¹ := inv_pos.mpr i.2
        linarith
    · have hfin_s : {i : s | R⁻¹ ≤ ‖A (b i)‖}.Finite :=
        b.orthonormal.finite_setOf_le_norm_apply hAc (inv_pos.mpr hR)
      refine (hfin_s.preimage Subtype.val_injective.injOn).subset fun i hi ↦ ?_
      rw [Set.mem_preimage, Set.mem_ofPred_eq]
      exact (inv_le_comm₀ i.2 hR).mp hi
  have : Infinite J := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have : Fintype J := Fintype.ofFinite J
    have hle : A.singularValue (Fintype.card J) ≤ 0 := by
      refine b.singularValue_le_of_pairwise_inner_eq_zero hA_orth
        (s := (Finset.univ : Finset J).image Subtype.val)
        (Finset.card_image_le.trans (by simp)) (c := 0) fun i hi ↦ ?_
      have hiJ : i ∉ J := fun hii ↦ hi (Finset.mem_image.mpr ⟨⟨i, hii⟩, Finset.mem_univ _, rfl⟩)
      have h0 : ‖A (b i)‖ ≤ 0 := not_lt.mp hiJ
      simpa using h0
    exact (hσ (Fintype.card J)).not_ge hle
  obtain ⟨e, he⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le
    (fun i : J ↦ (‖A (b i)‖)⁻¹) hJ_fin
  let u : ℕ → X := fun k ↦ b (e k)
  have hu_inj : Function.Injective (fun k : ℕ ↦ (e k : s)) :=
    Subtype.val_injective.comp e.injective
  have hu_ortho : Orthonormal ℝ u := b.orthonormal.comp _ hu_inj
  have hσ_antitone : Antitone fun k : ℕ ↦ ‖A (u k)‖ := fun k l hkl ↦ by
    have hpos_k : 0 < ‖A (u k)‖ := (e k).2
    have hpos_l : 0 < ‖A (u l)‖ := (e l).2
    have hmono : (‖A (u k)‖)⁻¹ ≤ (‖A (u l)‖)⁻¹ := he hkl
    exact (inv_le_inv₀ hpos_k hpos_l).mp hmono
  have hnull := b.orthonormal.tendsto_norm_apply_cofinite hAc
  have hbdd_s : BddAbove (Set.range fun i : s ↦ ‖A (b i)‖) := hnull.bddAbove_range_of_cofinite
  have hbdd_J : BddAbove (Set.range fun i : J ↦ ‖A (b i)‖) :=
    hbdd_s.mono (Set.range_comp_subset_range (Subtype.val : J → s) fun i ↦ ‖A (b i)‖)
  have hσ_eq (k : ℕ) : ‖A (u k)‖ = (A.singularValue k : ℝ) := by
    rw [b.singularValue_eq_decreasingRearrangement hA_orth k,
      ← TauCeti.decreasingRearrangement_comp_subtypeVal (S := J) (fun i hi ↦ hi) k,
      ← decreasingRearrangement_equiv_comp e (fun i : J ↦ ‖A (b i)‖) hbdd_J k,
      decreasingRearrangement_nat_of_antitone (fun _ ↦ norm_nonneg _) hσ_antitone k]
  let v : ℕ → Y := fun k ↦ (A.singularValue k : ℝ)⁻¹ • A (u k)
  have hv_ortho : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.mpr fun k l ↦ ?_
    by_cases hkl : k = l
    · subst hkl
      have hpos : (0 : ℝ) < A.singularValue k := hσ k
      simp only [v, ↓reduceIte, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hσ_eq k]
      field_simp [hpos.ne']
    · have hne : (e k : s) ≠ (e l : s) := hu_inj.ne hkl
      have horth_kl : ⟪A (u k), A (u l)⟫_ℝ = 0 := hA_orth hne
      simp only [v, hkl, ↓reduceIte, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [horth_kl, mul_zero, mul_zero]
  have hAu (k : ℕ) : A (u k) = (A.singularValue k : ℝ) • v k := by
    have hne : (A.singularValue k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hσ k)).ne'
    simp [v, smul_smul, mul_inv_cancel₀ hne]
  have hAv (k : ℕ) : A.adjoint (v k) = (A.singularValue k : ℝ) • u k := by
    have hne : (A.singularValue k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hσ k)).ne'
    have hνk : ν (e k) = (A.singularValue k : ℝ) ^ 2 := by
      rw [← hA_norm_sq (e k), hσ_eq k]
    calc
      A.adjoint (v k) = (A.singularValue k : ℝ)⁻¹ • T (b (e k)) := by
        simp [v, T, u, map_smul]
      _ = ((A.singularValue k : ℝ)⁻¹ * (A.singularValue k : ℝ) ^ 2) • u k := by
        rw [hTb (e k), hνk, smul_smul]
      _ = (A.singularValue k : ℝ) • u k := by
        congr 1
        field_simp [hne]
  have hu_orth_ker (k : ℕ) : u k ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hne : (A.singularValue k : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hσ k)).ne'
    have hzA : A z = 0 := hz
    calc
      ⟪z, u k⟫_ℝ = (A.singularValue k : ℝ)⁻¹ * ⟪z, (A.singularValue k : ℝ) • u k⟫_ℝ := by
        rw [inner_smul_right, inv_mul_cancel_left₀ hne]
      _ = (A.singularValue k : ℝ)⁻¹ * ⟪z, A.adjoint (v k)⟫_ℝ := by rw [hAv k]
      _ = (A.singularValue k : ℝ)⁻¹ * ⟪A z, v k⟫_ℝ := by rw [adjoint_inner_right]
      _ = 0 := by simp [hzA]
  have hclosure : Submodule.topologicalClosure (Submodule.span ℝ (Set.range u)) =
      (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ := by
    refine le_antisymm ?_ ?_
    · refine Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hu_orth_ker k))
        (Submodule.isClosed_orthogonal _)
    · set M := Submodule.topologicalClosure (Submodule.span ℝ (Set.range u))
      have hM_ker : Mᗮ ≤ LinearMap.ker (A : X →ₗ[ℝ] Y) := by
        intro x hx
        have hsum := b.hasSum_norm_sq_inner_mul_norm_sq_apply hA_orth x
        have hterm0 : ∀ i : s, ‖⟪b i, x⟫_ℝ‖ ^ 2 * ‖A (b i)‖ ^ 2 = 0 := by
          intro i
          by_cases hi : i ∈ J
          · obtain ⟨k, hk⟩ := e.surjective ⟨i, hi⟩
            have hbi : b i = u k := by simp [u, hk]
            have huM : u k ∈ M := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
            have hinner0 : ⟪u k, x⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact (Submodule.mem_orthogonal' M x).mp hx _ huM
            rw [hbi, hinner0]
            simp
          · have hA0 : A (b i) = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hi) (norm_nonneg _))
            simp [hA0]
        simp_rw [hterm0] at hsum
        have hnorm0 : ‖A x‖ ^ 2 = 0 := hsum.unique hasSum_zero
        exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm0)
      calc
        (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ ≤ Mᗮᗮ := Submodule.orthogonal_le hM_ker
        _ = M := M.orthogonal_orthogonal
  have hsum_op : HasSum (fun k ↦ (A.singularValue k : ℝ) • rankOne ℝ (v k) (u k)) A := by
    have hsupp : Function.support (fun i : s ↦ rankOne ℝ (A (b i)) (b i)) ⊆ J := by
      intro i hi
      by_contra h0
      apply hi
      have hA0 : A (b i) = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _))
      simp [hA0]
    have hJsum : HasSum (fun i : J ↦ rankOne ℝ (A (b i)) (b i)) A :=
      (hasSum_subtype_iff_of_support_subset hsupp).mpr (b.hasSum_rankOne hAc hA_orth)
    have hesum : HasSum (fun k : ℕ ↦ rankOne ℝ (A (u k)) (u k)) A := e.hasSum_iff.mpr hJsum
    refine hesum.congr_fun fun k ↦ ?_
    ext x
    simp [hAu k, smul_smul]
  have hsum_pt (x : X) :
      HasSum (fun k ↦ ((A.singularValue k : ℝ) * ⟪u k, x⟫_ℝ) • v k) (A x) := by
    have hev_sum := (ContinuousLinearMap.apply ℝ Y x).hasSum hsum_op
    refine hev_sum.congr_fun fun k ↦ ?_
    simp [smul_smul]
  exact ⟨u, v, hu_ortho, hv_ortho, hAu, hAv, hu_orth_ker, hclosure, hsum_op, hsum_pt⟩

/-- **Canonical `ℕ`-indexed SVD for injective infinite-rank compact operators**, packaging the right
singular vectors directly as an `ℕ`-indexed Hilbert basis `u : HilbertBasis ℕ ℝ X`. -/
theorem exists_svd_hilbertBasis_nat_of_injective {A : X →L[ℝ] Y} (hAc : IsCompactOperator A)
    (hσ : ∀ n : ℕ, 0 < A.singularValue n) (hinj : Function.Injective A) :
    ∃ (u : HilbertBasis ℕ ℝ X) (v : ℕ → Y),
      Orthonormal ℝ v ∧
      (∀ k, A (u k) = (A.singularValue k : ℝ) • v k) ∧
      (∀ k, A.adjoint (v k) = (A.singularValue k : ℝ) • u k) ∧
      HasSum (fun k ↦ (A.singularValue k : ℝ) • rankOne ℝ (v k) (u k)) A ∧
      (∀ x : X, HasSum (fun k ↦ ((A.singularValue k : ℝ) * ⟪u k, x⟫_ℝ) • v k) (A x)) := by
  obtain ⟨u₀, v, hu_ortho, hv_ortho, hAu, hAv, _, hclosure, hsum_op, hsum_pt⟩ :=
    exists_svd_nat_of_infinite_rank hAc hσ
  have hker : LinearMap.ker (A : X →ₗ[ℝ] Y) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hspan_top : (Submodule.span ℝ (Set.range u₀)).topologicalClosure = ⊤ := by
    simpa [hker] using hclosure
  let u : HilbertBasis ℕ ℝ X := HilbertBasis.mk hu_ortho hspan_top.ge
  refine ⟨u, v, hv_ortho, ?_, ?_, ?_, ?_⟩ <;> simpa [u, HilbertBasis.coe_mk]

end SvdNat

/-! ### 4. Infinite-Dimensional Heinz–Kato Range-Inclusion Theorem -/

section HeinzKatoRange

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma spectralNorm_eq_norm_cfc_of_eigenbasis {ι : Type*}
    {S : X →L[ℝ] X} (hS : IsSelfAdjoint S)
    (b : HilbertBasis ι ℝ X) {ev ev' : ι → ℝ}
    (hSb : ∀ i, S (b i) = ev i • b i)
    {g : ℝ → ℝ} (hg : ContinuousOn g (spectrum ℝ S))
    (r : ℝ) (hr : ∀ i, (ev' i) ^ r = (g (ev i)) ^ 2) (x : X) :
    b.InSpectralSpace ev' r x ∧ b.spectralNorm ev' r x = ‖cfc g S x‖ := by
  set P := cfc g S
  have hP_sa : IsSelfAdjoint P := isSelfAdjoint_cfc g S
  have hPb (i : ι) : P (b i) = g (ev i) • b i :=
    cfc_apply_of_apply_eq_smul_of_continuousOn hS hg (hSb i)
  have hcoord (i : ι) : b.repr (P x) i = g (ev i) * b.repr x i := by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    calc
      ⟪b i, P x⟫_ℝ = ⟪b i, P.adjoint x⟫_ℝ := by rw [hP_sa.adjoint_eq]
      _ = ⟪P (b i), x⟫_ℝ := adjoint_inner_right P (b i) x
      _ = g (ev i) * ⟪b i, x⟫_ℝ := by rw [hPb i, inner_smul_left, RCLike.conj_to_real]
  have hsq_term (i : ι) : (ev' i) ^ r * (b.repr x i) ^ 2 = ‖⟪b i, P x⟫_ℝ‖ ^ 2 := by
    rw [← b.repr_apply_apply, hcoord i, Real.norm_eq_abs, sq_abs, mul_pow, hr i]
  have hsumm : b.InSpectralSpace ev' r x := by
    rw [HilbertBasis.inSpectralSpace_iff]
    refine (b.summable_norm_sq_inner (P x)).congr fun i ↦ (hsq_term i).symm
  have hsq : b.spectralNormSq ev' r x = ‖P x‖ ^ 2 := by
    rw [HilbertBasis.spectralNormSq_def, ← b.tsum_norm_sq_inner (P x)]
    exact tsum_congr hsq_term
  exact ⟨hsumm, by rw [HilbertBasis.spectralNorm_def, hsq, Real.sqrt_sq (norm_nonneg _)]⟩

private lemma heinzKato_norm_rpow_pair
    {B : X →L[ℝ] X} (hBc : IsCompactOperator B) (hBinj : Function.Injective B) (hB0 : 0 ≤ B)
    {A : X →L[ℝ] Y} (hAc : IsCompactOperator A) (hAinj : Function.Injective A)
    {M C_rev : ℝ} (hM : 0 ≤ M) (hC_rev : 0 ≤ C_rev)
    (hAB : ∀ x : X, ‖A x‖ ≤ M * ‖B x‖) (hBA : ∀ x : X, ‖B x‖ ≤ C_rev * ‖A x‖)
    {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a) (x : X) :
    ‖cfc (fun t : ℝ ↦ t ^ (p / (2 * a))) (A.adjoint ∘L A) x‖ ≤
        M ^ (p / a) * ‖cfc (fun t : ℝ ↦ t ^ (p / a)) B x‖ ∧
      ‖cfc (fun t : ℝ ↦ t ^ (p / a)) B x‖ ≤
        C_rev ^ (p / a) * ‖cfc (fun t : ℝ ↦ t ^ (p / (2 * a))) (A.adjoint ∘L A) x‖ := by
  have ha : 0 < a := hp.trans_le hpa
  set θ : ℝ := p / a
  have hθ0 : 0 ≤ θ := (div_pos hp ha).le
  have hθ1 : θ ≤ 1 := (div_le_one ha).mpr hpa
  set G : X →L[ℝ] X := A.adjoint ∘L A
  have hGc : IsCompactOperator G := hAc.clm_comp A.adjoint
  have hG0 : 0 ≤ G := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  have hB_sa : IsSelfAdjoint B := (nonneg_iff_isPositive.mp hB0).isSelfAdjoint
  have hG_sa : IsSelfAdjoint G := (nonneg_iff_isPositive.mp hG0).isSelfAdjoint
  have hBker : LinearMap.ker (B : X →ₗ[ℝ] X) = ⊥ := LinearMap.ker_eq_bot.mpr hBinj
  have hGker : LinearMap.ker (G : X →ₗ[ℝ] X) = ⊥ := by
    rw [ker_adjoint_comp_self]
    exact LinearMap.ker_eq_bot.mpr hAinj
  obtain ⟨sB, bB, evB, hbB, hevB_ne, hevB⟩ :=
    exists_hilbertBasis_forall_hasEigenvector_ne_zero hBc
      (nonneg_iff_isPositive.mp hB0).isSymmetric hBker
  obtain ⟨sG, bG, evG, hbG, hevG_ne, hevG⟩ :=
    exists_hilbertBasis_forall_hasEigenvector_ne_zero hGc
      (nonneg_iff_isPositive.mp hG0).isSymmetric hGker
  have hBb (i : sB) : B (bB i) = evB i • bB i := by
    rw [hbB]
    exact Module.End.mem_eigenspace_iff.mp (hevB i).1
  have hGb (k : sG) : G (bG k) = evG k • bG k := by
    rw [hbG]
    exact Module.End.mem_eigenspace_iff.mp (hevG k).1
  have hevB_pos (i : sB) : 0 < evB i := by
    have hmem := mem_spectrum_of_apply_eq_smul (bB.orthonormal.ne_zero i) (hBb i)
    exact lt_of_le_of_ne (spectrum_nonneg_of_nonneg hB0 hmem) (hevB_ne i).symm
  have hevG_pos (k : sG) : 0 < evG k := by
    have hmem := mem_spectrum_of_apply_eq_smul (bG.orthonormal.ne_zero k) (hGb k)
    exact lt_of_le_of_ne (spectrum_nonneg_of_nonneg hG0 hmem) (hevG_ne k).symm
  set ev₂ : sG → ℝ := fun k ↦ Real.sqrt (evG k)
  have hev₂_pos (k : sG) : 0 < ev₂ k := Real.sqrt_pos.mpr (hevG_pos k)
  have hB_norm (u : X) :
      bB.InSpectralSpace evB 2 u ∧ bB.spectralNorm evB 2 u = ‖B u‖ := by
    have h := spectralNorm_eq_norm_cfc_of_eigenbasis hB_sa bB (ev' := evB) hBb
      continuous_id.continuousOn 2 (fun i ↦ by simp) u
    rw [cfc_id ℝ B hB_sa] at h
    exact h
  have hA_norm (u : X) :
      bG.InSpectralSpace ev₂ 2 u ∧ bG.spectralNorm ev₂ 2 u = ‖A u‖ := by
    have h := spectralNorm_eq_norm_cfc_of_eigenbasis hG_sa bG hGb
      Real.continuous_sqrt.continuousOn 2
      (fun k ↦ by rw [Real.rpow_two, Real.sq_sqrt (hevG_pos k).le]) u
    rw [← modulus_eq_cfc_sqrt A, A.norm_modulus_apply] at h
    exact h
  have hcont_θ : Continuous (fun t : ℝ ↦ t ^ θ) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (div_pos hp ha).le
  have hcont_half : Continuous (fun t : ℝ ↦ t ^ (p / (2 * a))) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (div_pos hp (mul_pos two_pos ha)).le
  have hPB_norm (u : X) :
      bB.InSpectralSpace evB (2 * θ) u ∧
        bB.spectralNorm evB (2 * θ) u = ‖cfc (fun t : ℝ ↦ t ^ θ) B u‖ :=
    spectralNorm_eq_norm_cfc_of_eigenbasis hB_sa bB hBb
      hcont_θ.continuousOn (2 * θ) (fun i ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hevB_pos i).le, Nat.cast_ofNat, mul_comm θ 2]) u
  have hPA_norm (u : X) :
      bG.InSpectralSpace ev₂ (2 * θ) u ∧
        bG.spectralNorm ev₂ (2 * θ) u = ‖cfc (fun t : ℝ ↦ t ^ (p / (2 * a))) G u‖ :=
    spectralNorm_eq_norm_cfc_of_eigenbasis hG_sa bG hGb
      hcont_half.continuousOn (2 * θ) (fun k ↦ by
        rw [show ev₂ k = (evG k) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
          ← Real.rpow_mul (hevG_pos k).le, ← Real.rpow_natCast,
          ← Real.rpow_mul (hevG_pos k).le]
        congr 1
        simp only [θ, Nat.cast_ofNat]
        ring) u
  have hhk1 := HilbertBasis.spectralNorm_heinzKato bB bG hevB_pos hev₂_pos
    (ContinuousLinearMap.id ℝ X) zero_le_one hM (fun u ↦ by simp)
    (fun u _ ↦ ⟨(hA_norm u).1, by
      simp only [id_apply]
      rw [(hA_norm u).2, (hB_norm u).2]
      exact hAB u⟩)
    hθ0 hθ1 (x := x) (hPB_norm x).1
  have hhk2 := HilbertBasis.spectralNorm_heinzKato bG bB hev₂_pos hevB_pos
    (ContinuousLinearMap.id ℝ X) zero_le_one hC_rev (fun u ↦ by simp)
    (fun u _ ↦ ⟨(hB_norm u).1, by
      simp only [id_apply]
      rw [(hB_norm u).2, (hA_norm u).2]
      exact hBA u⟩)
    hθ0 hθ1 (x := x) (hPA_norm x).1
  refine ⟨?_, ?_⟩
  · simpa only [id_apply, Real.one_rpow, one_mul, (hPA_norm x).2, (hPB_norm x).2] using hhk1.2
  · simpa only [id_apply, Real.one_rpow, one_mul, (hPB_norm x).2, (hPA_norm x).2] using hhk2.2

/-- **Infinite-dimensional Heinz–Kato range-inclusion theorem.** Given a compact injective positive
operator `B : X →L[ℝ] X` and a compact operator `A : X →L[ℝ] Y` satisfying the two-sided norm
equivalence `m * ‖B x‖ ≤ ‖A x‖ ≤ M * ‖B x‖` (`m, M > 0`), for all `0 < p ≤ a` the fractional
powers `(A.adjoint ∘L A) ^ (p / (2 * a))` and `B ^ (p / a)` have the same algebraic range. -/
theorem range_rpow_adjoint_comp_self_eq_of_norm_equiv
    {B : X →L[ℝ] X} (hBc : IsCompactOperator B) (hBinj : Function.Injective B) (hB0 : 0 ≤ B)
    {A : X →L[ℝ] Y} (hAc : IsCompactOperator A)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hequiv : ∀ x : X, m * ‖B x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ M * ‖B x‖)
    {p a : ℝ} (hp : 0 < p) (hpa : p ≤ a) :
    LinearMap.range ((cfc (fun t : ℝ ↦ t ^ (p / (2 * a))) (A.adjoint ∘L A) : X →L[ℝ] X) :
      X →ₗ[ℝ] X) =
    LinearMap.range ((cfc (fun t : ℝ ↦ t ^ (p / a)) B : X →L[ℝ] X) : X →ₗ[ℝ] X) := by
  have hAinj : Function.Injective A := fun x₁ x₂ h ↦ by
    have hdiff : A (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
    have hle := (hequiv (x₁ - x₂)).1
    rw [hdiff, norm_zero] at hle
    have hB0x : ‖B (x₁ - x₂)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hm) (norm_nonneg _)
    have hBx : B (x₁ - x₂) = 0 := norm_eq_zero.mp hB0x
    rw [map_sub, sub_eq_zero] at hBx
    exact hBinj hBx
  set PA := cfc (fun t : ℝ ↦ t ^ (p / (2 * a))) (A.adjoint ∘L A)
  set PB := cfc (fun t : ℝ ↦ t ^ (p / a)) B
  have hPA_adj : PA.adjoint = PA := (isSelfAdjoint_cfc _ _).adjoint_eq
  have hPB_adj : PB.adjoint = PB := (isSelfAdjoint_cfc _ _).adjoint_eq
  have hpair (z : X) := heinzKato_norm_rpow_pair hBc hBinj hB0 hAc hAinj hM.le
    (inv_pos.mpr hm).le (fun x ↦ (hequiv x).2)
    (fun x ↦ (le_inv_mul_iff₀ hm).mpr (hequiv x).1) hp hpa z
  have hle1 : PA.range ≤ PB.range := by
    rw [range_le_iff_exists_adjoint_norm_le]
    refine ⟨M ^ (p / a), Real.rpow_nonneg hM.le _, fun z ↦ ?_⟩
    rw [hPA_adj, hPB_adj]
    exact (hpair z).1
  have hle2 : PB.range ≤ PA.range := by
    rw [range_le_iff_exists_adjoint_norm_le]
    refine ⟨(m⁻¹) ^ (p / a), Real.rpow_nonneg (inv_pos.mpr hm).le _, fun z ↦ ?_⟩
    rw [hPA_adj, hPB_adj]
    exact (hpair z).2
  exact le_antisymm hle1 hle2

end HeinzKatoRange

/-! ### 5. Concrete Positive and Sharpness Witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

private theorem antitone_inv_succ_nnreal : Antitone (fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) :=
  fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- The compact positive injective harmonic diagonal operator `x ↦ (x_k / (k + 1))` on
`ℓ²(ℕ, ℝ)`. -/
noncomputable def harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) :=
  lp.diagonalCLM (p := 2) (lp.ofAntitone ℝ (c := fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹))
    fun _ _ hmn ↦ inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))

theorem harmonicDiagL2_def :
    harmonicDiagL2 = lp.diagonalCLM (p := 2)
      (lp.ofAntitone ℝ (c := fun n : ℕ ↦ ((n + 1 : ℝ≥0)⁻¹)) fun _ _ hmn ↦
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)) :=
  rfl

@[simp, grind =]
theorem harmonicDiagL2_apply (x : ℓ^2(ℕ, ℝ)) (k : ℕ) :
    harmonicDiagL2 x k = ((k : ℝ) + 1)⁻¹ * x k := by
  rw [harmonicDiagL2_def, lp.diagonalCLM_apply]
  congr 1
  exact (lp.ofAntitone_apply ℝ _ k).trans (by simp)

@[simp, grind =]
theorem harmonicDiagL2_single (k : ℕ) (a : ℝ) :
    harmonicDiagL2 (lp.single 2 k a) = lp.single 2 k (((k : ℝ) + 1)⁻¹ * a) := by
  rw [harmonicDiagL2_def, lp.diagonalCLM_single]
  congr 2
  exact (lp.ofAntitone_apply ℝ _ k).trans (by simp)

private lemma not_finiteDimensional_l2_nat_real :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hcard : Cardinal.aleph0 ≤ Module.rank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    simpa [Cardinal.mk_nat] using b.orthonormal.linearIndependent.cardinal_le_rank
  exact (not_lt_of_ge hcard) (Module.rank_lt_aleph0 ℝ (lp (fun _ : ℕ ↦ ℝ) 2))

/-- **Positive witness on `ℓ²(ℕ, ℝ)`:** `harmonicDiagL2` (`diag(1 / (k + 1))`) is compact,
self-adjoint, nonnegative, and injective with exact singular values `1 / (k + 1)`; moreover
`cfc Real.sqrt harmonicDiagL2` is compact, acts diagonally on `lp.single 2 k 1` by
`Real.sqrt (1 / (k + 1))`, and satisfies
`(cfc Real.sqrt (harmonicDiagL2.adjoint ∘L harmonicDiagL2)).singularValue k = 1 / (k + 1)`. -/
theorem witness_compactCfc_harmonicDiag_l2 :
    IsCompactOperator (harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) ∧
      IsSelfAdjoint harmonicDiagL2 ∧ 0 ≤ harmonicDiagL2 ∧ Function.Injective harmonicDiagL2 ∧
      (∀ k : ℕ, (harmonicDiagL2.singularValue k : ℝ) = 1 / ((k : ℝ) + 1)) ∧
      IsCompactOperator (cfc Real.sqrt harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) ∧
      (∀ k : ℕ, cfc Real.sqrt harmonicDiagL2 (lp.single 2 k 1) =
        Real.sqrt (1 / ((k : ℝ) + 1)) • lp.single 2 k 1) ∧
      (∀ k : ℕ, ((cfc Real.sqrt (harmonicDiagL2.adjoint ∘L harmonicDiagL2)).singularValue k : ℝ) =
        1 / ((k : ℝ) + 1)) := by
  have hpos : harmonicDiagL2.IsPositive := by
    rw [harmonicDiagL2_def]
    exact lp.isPositive_diagonalCLM_ofAntitone (𝕜 := ℝ) antitone_inv_succ_nnreal
  have hT_nn : 0 ≤ harmonicDiagL2 := nonneg_iff_isPositive.mpr hpos
  have hT_sa : IsSelfAdjoint harmonicDiagL2 := hpos.isSelfAdjoint
  have hd_tend : Tendsto (fun i : ℕ ↦ ‖lp.ofAntitone ℝ antitone_inv_succ_nnreal i‖)
      cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    simp only [lp.norm_ofAntitone_apply, ← one_div]
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hTc : IsCompactOperator (harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := by
    rw [harmonicDiagL2_def]
    exact lp.isCompactOperator_diagonalCLM (lp.ofAntitone ℝ antitone_inv_succ_nnreal) hd_tend
  have hTinj : Function.Injective harmonicDiagL2 := fun x y hxy ↦ by
    ext k
    have hk := congr_arg (fun z : ℓ^2(ℕ, ℝ) ↦ z k) hxy
    simp only [harmonicDiagL2_apply] at hk
    have hne : ((k : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    exact mul_left_cancel₀ hne hk
  let b : HilbertBasis ℕ ℝ (ℓ^2(ℕ, ℝ)) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hb_eq (k : ℕ) : b k = lp.single 2 k (1 : ℝ) := by
    apply b.repr.injective
    rw [b.repr_self]
    rfl
  have hT_b (k : ℕ) : harmonicDiagL2 (b k) = (1 / ((k : ℝ) + 1)) • b k := by
    rw [hb_eq k]
    apply lp.ext
    ext j
    by_cases hjk : j = k
    · subst hjk
      simp [lp.single_apply, one_div]
    · simp [lp.single_apply, hjk]
  have hT_orth : Pairwise fun i j : ℕ ↦ ⟪harmonicDiagL2 (b i), harmonicDiagL2 (b j)⟫_ℝ = 0 := by
    intro i j hij
    rw [hT_b i, hT_b j, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hij]
    ring
  have hT_norm (k : ℕ) : ‖harmonicDiagL2 (b k)‖ = 1 / ((k : ℝ) + 1) := by
    rw [hT_b k, norm_smul, b.orthonormal.1 k, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have hσ (k : ℕ) : (harmonicDiagL2.singularValue k : ℝ) = 1 / ((k : ℝ) + 1) := by
    rw [b.singularValue_eq_decreasingRearrangement hT_orth k]
    simp_rw [hT_norm]
    exact decreasingRearrangement_nat_of_antitone (fun _ ↦ by positivity)
      (fun m n hmn ↦ one_div_le_one_div_of_le (by positivity)
        (by linarith [show (m : ℝ) ≤ n from by exact_mod_cast hmn])) k
  have hsqrt_comp : IsCompactOperator (cfc Real.sqrt harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) :=
    isCompactOperator_cfc hTc hT_sa Real.continuous_sqrt.continuousOn Real.sqrt_zero
  have hsqrt_single (k : ℕ) :
      cfc Real.sqrt harmonicDiagL2 (lp.single 2 k 1) =
        Real.sqrt (1 / ((k : ℝ) + 1)) • lp.single 2 k 1 := by
    rw [← hb_eq k]
    exact cfc_apply_of_apply_eq_smul_of_continuousOn hT_sa Real.continuous_sqrt.continuousOn
      (hT_b k)
  have hsqrt_sv (k : ℕ) :
      ((cfc Real.sqrt (harmonicDiagL2.adjoint ∘L harmonicDiagL2)).singularValue k : ℝ) =
        1 / ((k : ℝ) + 1) := by
    rw [singularValue_cfc_adjoint_comp_self hTc Real.continuous_sqrt.continuousOn
      (fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h) Real.sqrt_zero k, hσ k,
      Real.sqrt_sq (by positivity)]
  exact ⟨hTc, hT_sa, hT_nn, hTinj, hσ, hsqrt_comp, hsqrt_single, hsqrt_sv⟩

/-- **Heinz–Kato range-inclusion witness on `ℓ²(ℕ, ℝ)`:** for `B = harmonicDiagL2` and
`A = (2 : ℝ) • harmonicDiagL2`, the two-sided norm equivalence holds and
`LinearMap.range (cfc (· ^ (1 / 4 : ℝ)) (A.adjoint ∘L A)) = LinearMap.range (cfc (· ^ (1 / 2)) B)`.
-/
theorem witness_range_rpow_harmonicDiag_l2 :
    let A : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ) := (2 : ℝ) • harmonicDiagL2
    LinearMap.range ((cfc (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 * 2))) (A.adjoint ∘L A) :
      ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) =
    LinearMap.range ((cfc (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) harmonicDiagL2 :
      ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) : ℓ^2(ℕ, ℝ) →ₗ[ℝ] ℓ^2(ℕ, ℝ)) := by
  intro A
  obtain ⟨hTc, _, hTnn, hTinj, _⟩ := witness_compactCfc_harmonicDiag_l2
  have hAc : IsCompactOperator (A : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := by
    simpa [A] using hTc.smul (2 : ℝ)
  have hequiv (x : ℓ^2(ℕ, ℝ)) :
      2 * ‖harmonicDiagL2 x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ 2 * ‖harmonicDiagL2 x‖ := by
    have hnorm : ‖A x‖ = 2 * ‖harmonicDiagL2 x‖ := by
      simp [A, norm_smul]
    exact ⟨hnorm.ge, hnorm.le⟩
  exact range_rpow_adjoint_comp_self_eq_of_norm_equiv hTc hTinj hTnn hAc
    zero_lt_two zero_lt_two hequiv zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)

/-- **Sharpness witness on `ℓ²(ℕ, ℝ)`:** the condition `f 0 = 0` in `isCompactOperator_cfc` is
essential. For the compact self-adjoint operator `harmonicDiagL2` on `ℓ²(ℕ, ℝ)` and the constant
function `f ≡ 1` (continuous everywhere with `f 0 = 1 ≠ 0`), `cfc f harmonicDiagL2` is the identity
operator, which is not compact. -/
theorem witness_not_isCompactOperator_cfc_of_apply_zero_ne_zero_l2 :
    let f : ℝ → ℝ := fun _ ↦ 1
    IsCompactOperator (harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) ∧
      IsSelfAdjoint harmonicDiagL2 ∧ ContinuousOn f (spectrum ℝ harmonicDiagL2) ∧
      f 0 ≠ 0 ∧ ¬ IsCompactOperator (cfc f harmonicDiagL2 : ℓ^2(ℕ, ℝ) →L[ℝ] ℓ^2(ℕ, ℝ)) := by
  intro f
  obtain ⟨hTc, hT_sa, _⟩ := witness_compactCfc_harmonicDiag_l2
  refine ⟨hTc, hT_sa, continuousOn_const, one_ne_zero, fun hcomp ↦ ?_⟩
  have h1 : cfc f harmonicDiagL2 = ContinuousLinearMap.id ℝ (ℓ^2(ℕ, ℝ)) := by
    rw [cfc_const_one ℝ harmonicDiagL2 hT_sa, one_def]
  have hid : IsCompactOperator (_root_.id : ℓ^2(ℕ, ℝ) → ℓ^2(ℕ, ℝ)) := by
    simpa [h1] using hcomp
  exact not_finiteDimensional_l2_nat_real (FiniteDimensional.of_isCompactOperator_id hid)

end Witnesses

end ContinuousLinearMap

module

public import PaperLib.Analysis.Sobolev.Anisotropic.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Sobolev.Poincare.Slab
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Embeddings, Directional Poincaré Inequalities, and Compactness for Anisotropic Sobolev Spaces

This module develops the fundamental embedding and compactness theory for the anisotropic
first-order Sobolev spaces `AnisotropicSobolev.W1pAniso` and `AnisotropicSobolev.W1p0Aniso`
under standard Lean axioms.

## Main declarations

* Directional Poincaré inequalities:
  - `AnisotropicSobolev.eLpNorm_le_eLpNorm_partialDeriv_of_support_subset_slab`,
    `AnisotropicSobolev.eLpNorm_testFunction_le_partialDeriv_of_subset_slab`,
    `AnisotropicSobolev.eLpNorm_testFunction_le_partialDeriv_of_subset_closedBall`:
    directional Poincaré estimates for `C¹` and compactly supported test functions.
  - `AnisotropicSobolev.W1p0Aniso.eLpNorm_value_le_of_subset_slab`,
    `AnisotropicSobolev.W1p0Aniso.eLpNorm_value_le_of_subset_closedBall`,
    `AnisotropicSobolev.W1p0Aniso.memLp_value_of_isBounded`,
    `AnisotropicSobolev.W1p0Aniso.valueLp`,
    `AnisotropicSobolev.W1p0Aniso.norm_valueLp_le_mul_norm_partialDerivLp`,
    `AnisotropicSobolev.W1p0Aniso.exists_norm_valueLp_le_mul_norm_partialDerivLp`,
    `AnisotropicSobolev.W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp`,
    `AnisotropicSobolev.W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp`:
    directional Poincaré inequalities in `L^{p_j}(Ω)` and `L¹(Ω)` and equivalent gradient
    norm bounds on bounded domains.
* Exponent monotonicity embeddings (`q_j ≤ p_j` on finite-measure domains):
  - `AnisotropicSobolev.W1pAniso.ofExponentLE`,
    `AnisotropicSobolev.W1pAniso.ofExponentLEL`,
    `AnisotropicSobolev.W1p0Aniso.ofExponentLEL`.
* Isotropic Sobolev bridges:
  - `AnisotropicSobolev.W1p0Aniso.toW1p0`: continuous embedding `W_0^{1,p}(Ω) →L[ℝ] W_0^{1,r}(Ω)`
    when `1 ≤ r ≤ p_j` on a bounded open set `Ω`.
  - `AnisotropicSobolev.W1pAniso.ofW1p`, `AnisotropicSobolev.W1p0Aniso.ofW1p0`: continuous
    embeddings `W^{1,s}(Ω) →L[ℝ] W^{1,p}(Ω)` and `W_0^{1,s}(Ω) →L[ℝ] W_0^{1,p}(Ω)` when
    `p_j ≤ s` on a finite-measure open set `Ω`.
* Rellich–Kondrachov compactness:
  - `AnisotropicSobolev.W1p0Aniso.valueL`,
    `AnisotropicSobolev.W1p0Aniso.isCompactOperator_valueL`,
    `AnisotropicSobolev.W1p0Aniso.isCompactOperator_valueLp_of_le`,
    `AnisotropicSobolev.W1p0Aniso.exists_subseq_tendsto_value_Lp_and_ae`:
    compactness of `W_0^{1,p}(Ω) → L¹(Ω)` (and `L^r(Ω)` for `1 ≤ r ≤ min_j p_j`) on bounded
    domains and strong `L¹` plus almost-everywhere convergent subsequence extraction.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace AnisotropicSobolev

open TauCeti

/-! ### Measure-theoretic helpers -/

section Helpers

private lemma isFiniteMeasure_restrict_of_ne_top {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hOmega.lt_top⟩

private lemma toReal_eLpNorm_le_mul_of_exponent_le
    {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : α → E} {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hf : MemLp f (ENNReal.ofReal b) μ) :
    (eLpNorm f (ENNReal.ofReal a) μ).toReal ≤
      ((μ Set.univ) ^ (1 / a - 1 / b)).toReal * (eLpNorm f (ENNReal.ofReal b) μ).toReal := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hb0 : 0 < b := ha0.trans_le hab
  have hle : ENNReal.ofReal a ≤ ENNReal.ofReal b := ENNReal.ofReal_le_ofReal hab
  have hsub : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ ha0 hab
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hf.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal hb0.le] at h1
  have hmul := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hsub (measure_ne_top μ Set.univ))) h1
  rw [ENNReal.toReal_mul, mul_comm] at hmul
  exact hmul

private lemma norm_partialDerivLp_le_of_W1p0Aniso {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (u : W1p0Aniso Omega p) (j : Fin N) :
    ‖W1p0Aniso.partialDerivLp u j‖ ≤ ‖u‖ := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  rw [W1p0Aniso.partialDerivLp_def]
  exact W1pAniso.norm_partialDerivLp_le u.toW1pAniso j

private lemma continuous_partialDerivLp {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (j : Fin N) :
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    Continuous (fun u : W1p0Aniso Omega p ↦ W1p0Aniso.partialDerivLp u j) := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨ε, hε, fun v hv ↦ ?_⟩
  rw [dist_eq_norm, ← W1p0Aniso.partialDerivLp_sub]
  exact (norm_partialDerivLp_le_of_W1p0Aniso (v - u) j).trans_lt
    (by simpa only [dist_eq_norm] using hv)

private lemma support_partialDeriv_testFunction_subset {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (phi : 𝓓(Omega, ℝ)) (j : Fin N) :
    Function.support (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) ⊆
      (Omega : Set (EuclideanSpace ℝ (Fin N))) := by
  intro x hx
  apply phi.tsupport_subset
  by_contra hx0
  have hzero : (phi : EuclideanSpace ℝ (Fin N) → ℝ) =ᶠ[𝓝 x] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp hx0
  have hfd : fderiv ℝ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by
    rw [hzero.fderiv_eq]; simp
  have hgrad : ∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      (by rw [toDual_gradient, hfd, map_zero])
  apply hx
  dsimp only [Function.mem_support, ne_eq, not_not]
  rw [hgrad]
  simp

private lemma euclideanSpace_eq_sum_single {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v = ∑ j : Fin N, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

end Helpers

/-! ### Directional Poincaré inequalities -/

section DirectionalPoincare

private def anisoSlabChart {n : ℕ} (j : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (j.insertNth z.1 z.2)

private lemma anisoSlabChart_apply_same {n : ℕ} (j : Fin (n + 1)) (z : ℝ × (Fin n → ℝ)) :
    anisoSlabChart j z j = z.1 := by
  simp [anisoSlabChart]

private lemma anisoSlabChart_eq_add_smul_single {n : ℕ} (j : Fin (n + 1))
    (y : Fin n → ℝ) (t : ℝ) :
    anisoSlabChart j (t, y) =
      WithLp.toLp 2 (j.insertNth (0 : ℝ) y) + t • EuclideanSpace.single j (1 : ℝ) := by
  have hpi : j.insertNth t y = j.insertNth (0 : ℝ) y + t • Pi.single j (1 : ℝ) := by
    funext i
    refine Fin.succAboveCases j ?_ ?_ i <;> simp
  simp [anisoSlabChart, hpi]

private lemma measurePreserving_anisoSlabChart {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (anisoSlabChart j) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) j).symm
  exact (PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1

private lemma lintegral_eq_lintegral_anisoSlabChart {n : ℕ} (j : Fin (n + 1))
    {w : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ x, w x = ∫⁻ y, ∫⁻ t, w (anisoSlabChart j (t, y)) := by
  rw [← (measurePreserving_anisoSlabChart j).lintegral_comp hw]
  exact lintegral_prod_symm (fun z ↦ w (anisoSlabChart j z))
    (hw.comp (measurePreserving_anisoSlabChart j).measurable).aemeasurable

private lemma fderiv_apply_single_eq_gradient_apply {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ)) = (∇ u x) j := by
  have h := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) ↦
    L (EuclideanSpace.single j (1 : ℝ))) (toDual_gradient (f := u) (x := x))
  rw [← h, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
  simp

private lemma hasDerivAt_comp_anisoSlabChart {n : ℕ} {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (j : Fin (n + 1)) (y : Fin n → ℝ) {t : ℝ}
    (hu : DifferentiableAt ℝ u (anisoSlabChart j (t, y))) :
    HasDerivAt (fun s ↦ u (anisoSlabChart j (s, y)))
      ((∇ u (anisoSlabChart j (t, y))) j) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ anisoSlabChart j (s, y))
      (EuclideanSpace.single j (1 : ℝ)) t := by
    simp only [anisoSlabChart_eq_add_smul_single]
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    simpa using _root_.HasDerivAt.const_add (WithLp.toLp 2 (j.insertNth (0 : ℝ) y))
      (_root_.HasDerivAt.smul_const hid (EuclideanSpace.single j (1 : ℝ)))
  rw [← fderiv_apply_single_eq_gradient_apply]
  exact hu.hasFDerivAt.comp_hasDerivAt t hl

/-- **Directional Poincaré inequality on a slab for `C¹` functions.** If `u` is `C¹` on
`EuclideanSpace ℝ (Fin N)` and vanishes outside the slab `{x | x j ∈ Set.Icc a b}`, then for every
real exponent `1 ≤ r`, `‖u‖_{L^r} ≤ (b - a) ‖∂_j u‖_{L^r}`. -/
theorem eLpNorm_le_eLpNorm_partialDeriv_of_support_subset_slab
    {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : ContDiff ℝ 1 u)
    {j : Fin N} {a b r : ℝ} (hr : 1 ≤ r)
    (hsupp : ∀ x ∈ Function.support u, x j ∈ Set.Icc a b) :
    eLpNorm u (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (b - a) *
        eLpNorm (fun x ↦ (∇ u x) j) (ENNReal.ofReal r) volume := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ n =>
    rcases lt_or_ge b a with hba | hab
    · have hu0 : u = 0 := by
        apply Function.support_eq_empty_iff.mp
        exact eq_empty_iff_forall_notMem.mpr fun x hx ↦
          hba.not_ge ((hsupp x hx).1.trans (hsupp x hx).2)
      simp [hu0]
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hgc : Continuous (fun x ↦ (∇ u x) j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (n + 1)) j).continuous.comp
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
          (hu.continuous_fderiv one_ne_zero))
    refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (sub_nonneg.2 hab)
      ENNReal.ofReal_ne_top hu.continuous.aestronglyMeasurable ?_
    rw [ENNReal.toReal_ofReal hr0]
    have hmu : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖u x‖ₑ ^ r) :=
      (ENNReal.continuous_rpow_const.comp hu.continuous.eNorm).measurable
    have hmg : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ‖(∇ u x) j‖ₑ ^ r) :=
      (ENNReal.continuous_rpow_const.comp hgc.eNorm).measurable
    have hline : ∀ y : Fin n → ℝ,
        ∫⁻ t, ‖u (anisoSlabChart j (t, y))‖ₑ ^ r ≤
          ENNReal.ofReal ((b - a) ^ r) * ∫⁻ t, ‖(∇ u (anisoSlabChart j (t, y))) j‖ₑ ^ r :=
      fun y ↦
        lintegral_enorm_rpow_le_of_support_subset_Icc
          (fun _ ↦ hasDerivAt_comp_anisoSlabChart j y
            (hu.differentiable one_ne_zero).differentiableAt)
          (hgc.comp (by simp only [anisoSlabChart_eq_add_smul_single]; fun_prop))
          (fun t ht ↦ by
            simpa [anisoSlabChart_apply_same] using hsupp _ (Function.mem_support.2 ht))
          hr
    calc ∫⁻ x, ‖u x‖ₑ ^ r
        = ∫⁻ y, ∫⁻ t, ‖u (anisoSlabChart j (t, y))‖ₑ ^ r :=
          lintegral_eq_lintegral_anisoSlabChart j hmu
      _ ≤ ∫⁻ y, ENNReal.ofReal ((b - a) ^ r) *
            ∫⁻ t, ‖(∇ u (anisoSlabChart j (t, y))) j‖ₑ ^ r :=
          lintegral_mono hline
      _ = ENNReal.ofReal ((b - a) ^ r) *
            ∫⁻ y, ∫⁻ t, ‖(∇ u (anisoSlabChart j (t, y))) j‖ₑ ^ r :=
          lintegral_const_mul' _ _ (by finiteness)
      _ = ENNReal.ofReal ((b - a) ^ r) * ∫⁻ x, ‖(∇ u x) j‖ₑ ^ r := by
          rw [lintegral_eq_lintegral_anisoSlabChart j hmg]

/-- Directional Poincaré inequality on a slab for compactly supported test functions
`φ : 𝓓(Omega, ℝ)`. -/
theorem eLpNorm_testFunction_le_partialDeriv_of_subset_slab
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {j : Fin N} {a b r : ℝ}
    (hr : 1 ≤ r)
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N))), x j ∈ Set.Icc a b)
    (phi : 𝓓(Omega, ℝ)) :
    eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal r)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (b - a) *
        eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
          (ENNReal.ofReal r)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hcd : ContDiff ℝ 1 (phi : EuclideanSpace ℝ (Fin N) → ℝ) :=
    phi.contDiff.of_le (by simp)
  have hgc : Continuous (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).continuous.comp
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
        (hcd.continuous_fderiv one_ne_zero))
  rw [eLpNorm_restrict_eq_of_support_subset phi.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans phi.tsupport_subset),
      eLpNorm_restrict_eq_of_support_subset hgc.aestronglyMeasurable
        (support_partialDeriv_testFunction_subset phi j)]
  exact eLpNorm_le_eLpNorm_partialDeriv_of_support_subset_slab hcd hr
    (fun x hx ↦ hOmega x (phi.tsupport_subset (subset_tsupport _ hx)))

/-- Directional Poincaré inequality for compactly supported test functions on an open set
contained in `Metric.closedBall c R`. -/
theorem eLpNorm_testFunction_le_partialDeriv_of_subset_closedBall
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {c : EuclideanSpace ℝ (Fin N)}
    {R r : ℝ} (hr : 1 ≤ r)
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall c R)
    (j : Fin N) (phi : 𝓓(Omega, ℝ)) :
    eLpNorm (phi : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal r)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (2 * R) *
        eLpNorm (fun x ↦ (∇ (phi : EuclideanSpace ℝ (Fin N) → ℝ) x) j)
          (ENNReal.ofReal r)
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N))),
      x j ∈ Set.Icc (c j - R) (c j + R) := fun x hx ↦ by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
    exact (PiLp.dist_apply_le x c j).trans (Metric.mem_closedBall.mp (hOmega hx))
  have hwidth : (c j + R) - (c j - R) = 2 * R := by ring
  simpa only [hwidth] using eLpNorm_testFunction_le_partialDeriv_of_subset_slab hr hslab phi

/-- Lower semicontinuity / closedness of directional Poincaré bounds on `W1p0Aniso Omega p`. -/
theorem W1p0Aniso.isClosed_setOf_eLpNorm_value_le
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] (j : Fin N) (C : ℝ≥0∞) (hC : C ≠ ∞) :
    IsClosed {u : W1p0Aniso Omega p |
      eLpNorm (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal (p j))
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
        C * ‖W1p0Aniso.partialDerivLp u j‖ₑ} := by
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  refine IsSeqClosed.isClosed fun v u hv hvu ↦ ?_
  have hval_cont : Continuous (fun w : W1p0Aniso Omega p ↦ W1p0Aniso.value w) := by
    have hcomp : Continuous ((W1p0.valueL (mu := volume) (Omega := Omega) (p := 1)).comp
        (W1p0Aniso.toW1p0One (Omega := Omega) (p := p))) :=
      ContinuousLinearMap.continuous _
    simpa only [ContinuousLinearMap.coe_comp, Function.comp_def, W1p0Aniso.toW1p0One_apply,
      W1p0.valueL_apply, W1p0Aniso.coe_toW1p01, ← W1pAniso.value_def,
      ← W1p0Aniso.value_def] using hcomp
  have hvalue : Tendsto (fun k ↦ W1p0Aniso.value (v k)) atTop (𝓝 (W1p0Aniso.value u)) :=
    (hval_cont.tendsto u).comp hvu
  have hderiv : Tendsto (fun k ↦ W1p0Aniso.partialDerivLp (v k) j) atTop
      (𝓝 (W1p0Aniso.partialDerivLp u j)) :=
    ((continuous_partialDerivLp j).tendsto u).comp hvu
  have hbound : Tendsto (fun k ↦ C * ‖W1p0Aniso.partialDerivLp (v k) j‖ₑ) atTop
      (𝓝 (C * ‖W1p0Aniso.partialDerivLp u j‖ₑ)) :=
    ENNReal.Tendsto.const_mul ((continuous_eNorm.tendsto _).comp hderiv) (Or.inr hC)
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hvalue).exists_seq_tendsto_ae
  calc eLpNorm (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ)
          (ENNReal.ofReal (p j))
          (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))
      ≤ atTop.liminf fun i ↦
          eLpNorm (W1p0Aniso.value (v (ns i)) : EuclideanSpace ℝ (Fin N) → ℝ)
            (ENNReal.ofReal (p j))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun _ ↦ Lp.aestronglyMeasurable _) _
          (Lp.aestronglyMeasurable _) hae
    _ ≤ atTop.liminf fun i ↦ C * ‖W1p0Aniso.partialDerivLp (v (ns i)) j‖ₑ :=
        liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ hv (ns i))
    _ = C * ‖W1p0Aniso.partialDerivLp u j‖ₑ := (hbound.comp hns.tendsto_atTop).liminf_eq

/-- Directional Poincaré inequality on a slab for `W1p0Aniso Omega p`. -/
theorem W1p0Aniso.eLpNorm_value_le_of_subset_slab
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] {j : Fin N} {a b : ℝ}
    (hOmega : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N))), x j ∈ Set.Icc a b)
    (u : W1p0Aniso Omega p) :
    eLpNorm (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (b - a) * ‖W1p0Aniso.partialDerivLp u j‖ₑ := by
  have hcl := W1p0Aniso.isClosed_setOf_eLpNorm_value_le (Omega := Omega) (p := p) j
    (ENNReal.ofReal (b - a)) ENNReal.ofReal_ne_top
  have hsub : Set.range (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p)) ⊆
      {w : W1p0Aniso Omega p |
        eLpNorm (W1p0Aniso.value w : EuclideanSpace ℝ (Fin N) → ℝ)
            (ENNReal.ofReal (p j))
            (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
          ENNReal.ofReal (b - a) * ‖W1p0Aniso.partialDerivLp w j‖ₑ} := by
    rintro _ ⟨phi, rfl⟩
    change eLpNorm (W1p0Aniso.value (W1p0Aniso.ofTestFunction (p := p) phi) :
        EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (b - a) * ‖W1p0Aniso.partialDerivLp (W1p0Aniso.ofTestFunction (p := p) phi) j‖ₑ
    rw [eLpNorm_congr_ae (W1p0Aniso.value_ofTestFunction_ae (p := p) phi), Lp.eNorm_def,
      eLpNorm_congr_ae (W1p0Aniso.partialDerivLp_ofTestFunction_ae (p := p) phi j)]
    exact eLpNorm_testFunction_le_partialDeriv_of_subset_slab
      (Fact.out (p := ∀ i, 1 ≤ p i) j) hOmega phi
  have hclosure : closure (Set.range (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p))) ⊆ _ :=
    hcl.closure_subset_iff.mpr hsub
  exact hclosure (W1p0Aniso.denseRange_ofTestFunction (Omega := Omega) (p := p) u)

/-- Directional Poincaré inequality on a closed ball for `W1p0Aniso Omega p`. -/
theorem W1p0Aniso.eLpNorm_value_le_of_subset_closedBall
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] {c : EuclideanSpace ℝ (Fin N)} {R : ℝ}
    (hOmega : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall c R)
    (j : Fin N) (u : W1p0Aniso Omega p) :
    eLpNorm (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ)
        (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) ≤
      ENNReal.ofReal (2 * R) * ‖W1p0Aniso.partialDerivLp u j‖ₑ := by
  have hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin N))),
      x j ∈ Set.Icc (c j - R) (c j + R) := fun x hx ↦ by
    rw [← Real.closedBall_eq_Icc, Metric.mem_closedBall]
    exact (PiLp.dist_apply_le x c j).trans (Metric.mem_closedBall.mp (hOmega hx))
  have hwidth : (c j + R) - (c j - R) = 2 * R := by ring
  simpa only [hwidth] using W1p0Aniso.eLpNorm_value_le_of_subset_slab hslab u

/-- Every element of `W1p0Aniso Omega p` on a bounded open set `Omega` belongs to `L^{p j}(Omega)`
for every coordinate `j : Fin N`. -/
theorem W1p0Aniso.memLp_value_of_isBounded
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (u : W1p0Aniso Omega p) (j : Fin N) :
    MemLp (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ)
      (ENNReal.ofReal (p j))
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N))).mp hOmega
  refine lt_of_le_of_lt (W1p0Aniso.eLpNorm_value_le_of_subset_closedBall hR j u) ?_
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_lt_top _)

/-- Continuous linear map embedding `W1p0Aniso Omega p` into `L^{p j}(Omega)` on a bounded open
set `Omega`. -/
def W1p0Aniso.valueLp {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (j : Fin N) [Fact (1 ≤ ENNReal.ofReal (p j))] :
    W1p0Aniso Omega p →L[ℝ]
      Lp ℝ (ENNReal.ofReal (p j))
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  let R := max 0 (Classical.choose ((Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N))).mp hOmega))
  have hR0 : 0 ≤ R := le_max_left 0 _
  have hRsub : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall 0 R :=
    (Classical.choose_spec ((Metric.isBounded_iff_subset_closedBall
      (0 : EuclideanSpace ℝ (Fin N))).mp hOmega)).trans
      (Metric.closedBall_subset_closedBall (le_max_right 0 _))
  LinearMap.mkContinuous
    { toFun := fun u ↦ (W1p0Aniso.memLp_value_of_isBounded hOmega u j).toLp _
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        rw [W1p0Aniso.value_add]
        exact Lp.coeFn_add (W1p0Aniso.value u) (W1p0Aniso.value v)
      map_smul' := fun c u ↦ by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        rw [W1p0Aniso.value_smul]
        exact Lp.coeFn_smul c (W1p0Aniso.value u) }
    (2 * R) fun u ↦ by
      change ‖(W1p0Aniso.memLp_value_of_isBounded hOmega u j).toLp _‖ ≤ (2 * R) * ‖u‖
      rw [Lp.norm_toLp]
      have h1 := W1p0Aniso.eLpNorm_value_le_of_subset_closedBall hRsub j u
      have h2 := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_ne_top _))
        h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), toReal_eNorm] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (norm_partialDerivLp_le_of_W1p0Aniso u j)
        (by linarith))

/-- Almost everywhere agreement of `W1p0Aniso.valueLp hOmega j u` with `W1p0Aniso.value u`. -/
@[simp]
theorem W1p0Aniso.coeFn_valueLp_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (j : Fin N) [Fact (1 ≤ ENNReal.ofReal (p j))] (u : W1p0Aniso Omega p) :
    (W1p0Aniso.valueLp hOmega j u : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) :=
  (W1p0Aniso.memLp_value_of_isBounded hOmega u j).coeFn_toLp

/-- Almost everywhere agreement of `W1p0Aniso.valueLp` on a test function with `phi`. -/
theorem W1p0Aniso.valueLp_ofTestFunction_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (j : Fin N) [Fact (1 ≤ ENNReal.ofReal (p j))] (phi : 𝓓(Omega, ℝ)) :
    (W1p0Aniso.valueLp hOmega j (W1p0Aniso.ofTestFunction (p := p) phi) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] phi :=
  (W1p0Aniso.coeFn_valueLp_ae hOmega j _).trans (W1p0Aniso.value_ofTestFunction_ae (p := p) phi)

/-- Explicit directional Poincaré inequality in `L^{p j}(Omega)` on an open set inside
`Metric.closedBall c R`. -/
theorem W1p0Aniso.norm_valueLp_le_mul_norm_partialDerivLp
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {c : EuclideanSpace ℝ (Fin N)} {R : ℝ} (hR : 0 ≤ R)
    (hball : (Omega : Set (EuclideanSpace ℝ (Fin N))) ⊆ Metric.closedBall c R)
    (j : Fin N) [Fact (1 ≤ ENNReal.ofReal (p j))] (u : W1p0Aniso Omega p) :
    ‖W1p0Aniso.valueLp hOmega j u‖ ≤ 2 * R * ‖W1p0Aniso.partialDerivLp u j‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.coeFn_valueLp_ae hOmega j u)]
  have h1 := W1p0Aniso.eLpNorm_value_le_of_subset_closedBall hball j u
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [Lp.eNorm_def]; exact Lp.eLpNorm_ne_top _)) h1
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), toReal_eNorm] at h2

/-- Uniform directional Poincaré inequality in `L^{p j}(Omega)` on a bounded open set `Omega`. -/
theorem W1p0Aniso.exists_norm_valueLp_le_mul_norm_partialDerivLp
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C > 0, ∀ (j : Fin N) [Fact (1 ≤ ENNReal.ofReal (p j))] (u : W1p0Aniso Omega p),
      ‖W1p0Aniso.valueLp hOmega j u‖ ≤ C * ‖W1p0Aniso.partialDerivLp u j‖ := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N))).mp hOmega
  refine ⟨2 * max 1 R, by positivity, fun j _ u ↦ ?_⟩
  exact W1p0Aniso.norm_valueLp_le_mul_norm_partialDerivLp hOmega (by positivity)
    (hR.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R))) j u

/-- Directional Poincaré inequality in `L¹(Omega)` controlled by a single directional
`L^{p j}(Omega)` partial derivative on a bounded open set `Omega`. -/
theorem W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp
    {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (j : Fin N) :
    ∃ C > 0, ∀ u : W1p0Aniso Omega p,
      ‖W1p0Aniso.value u‖ ≤ C * ‖W1p0Aniso.partialDerivLp u j‖ := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega.measure_lt_top.ne
  have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
  obtain ⟨C₀, hC₀, hP⟩ := W1p0Aniso.exists_norm_valueLp_le_mul_norm_partialDerivLp (p := p) hOmega
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let M : ℝ := ((μ Set.univ) ^ (1 / (1 : ℝ) - 1 / p j)).toReal
  refine ⟨M * C₀ + 1, by positivity, fun u ↦ ?_⟩
  have h1 : ‖W1p0Aniso.value u‖ =
      (eLpNorm (W1p0Aniso.value u : _ → ℝ) (ENNReal.ofReal 1) μ).toReal := by
    rw [ENNReal.ofReal_one, ← Lp.norm_def]
  have h2 := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) le_rfl
    (Fact.out (p := ∀ i, 1 ≤ p i) j) (W1p0Aniso.memLp_value_of_isBounded hOmega u j)
  have h3 : (eLpNorm (W1p0Aniso.value u : _ → ℝ) (ENNReal.ofReal (p j)) μ).toReal =
      ‖W1p0Aniso.valueLp hOmega j u‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.coeFn_valueLp_ae hOmega j u)]
  calc ‖W1p0Aniso.value u‖
      ≤ M * ‖W1p0Aniso.valueLp hOmega j u‖ := by rw [h1, ← h3]; exact h2
    _ ≤ M * (C₀ * ‖W1p0Aniso.partialDerivLp u j‖) :=
        mul_le_mul_of_nonneg_left (hP j u) ENNReal.toReal_nonneg
    _ ≤ (M * C₀ + 1) * ‖W1p0Aniso.partialDerivLp u j‖ := by
        have hnn : 0 ≤ ‖W1p0Aniso.partialDerivLp u j‖ := norm_nonneg _
        nlinarith

/-- **Equivalent anisotropic gradient norm bound on bounded domains.** When `0 < N` and `Omega`
is bounded, the full `W_0^{1, p}(Omega)` norm is controlled by the sum of the directional
`L^{p j}(Omega)` derivative norms. -/
theorem W1p0Aniso.exists_norm_le_mul_sum_norm_partialDerivLp
    {N : ℕ} (hN : 0 < N) {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    ∃ C > 0, ∀ u : W1p0Aniso Omega p,
      ‖u‖ ≤ C * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega.measure_lt_top.ne
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨C₁, hC₁, hval⟩ :=
    W1p0Aniso.exists_norm_value_le_mul_norm_partialDerivLp (p := p) hOmega j₀
  let M : Fin N → ℝ := fun j ↦ ((μ Set.univ) ^ (1 / (1 : ℝ) - 1 / p j)).toReal
  let C₂ : ℝ := 1 + ∑ j : Fin N, M j
  have hC₂_ge : ∀ j : Fin N, M j ≤ C₂ := fun j ↦ by
    have h1 := Finset.single_le_sum (f := M) (fun i _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ j)
    linarith
  refine ⟨C₁ + C₂ + 1, by
    have hsum : 0 ≤ ∑ j : Fin N, M j := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith, fun u ↦ ?_⟩
  have hval_sum : ‖W1p0Aniso.value u‖ ≤ C₁ * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := by
    refine (hval u).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    exact Finset.single_le_sum (f := fun j ↦ ‖W1p0Aniso.partialDerivLp u j‖)
      (fun j _ ↦ by
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        exact norm_nonneg _)
      (Finset.mem_univ j₀)
  have hgrad_le : ‖W1p.gradient u.toW1pAniso.toW1p1‖ ≤
      C₂ * ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := by
    have heLp : eLpNorm (W1p.gradient u.toW1pAniso.toW1p1 : _ → EuclideanSpace ℝ (Fin N)) 1 μ ≤
        ∑ j : Fin N, eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) 1 μ := by
      have hrhs : ∑ j : Fin N, eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) 1 μ =
          ∑ j : Fin N, ∫⁻ x, ‖anisoPartialDerivFun u.toW1pAniso.toW1p1 j x‖ₑ ∂μ :=
        Finset.sum_congr rfl fun j _ ↦
          eLpNorm_one_eq_lintegral_eNorm
            (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j)
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), hrhs]
      rw [← lintegral_finsetSum' _ fun j _ ↦
        (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j).eNorm]
      refine lintegral_mono fun x ↦ ?_
      have hdecomp : W1p.gradient u.toW1pAniso.toW1p1 x =
          ∑ j : Fin N, anisoPartialDerivFun u.toW1pAniso.toW1p1 j x •
            EuclideanSpace.single j (1 : ℝ) := by
        simpa [anisoPartialDerivFun_def] using
          euclideanSpace_eq_sum_single (W1p.gradient u.toW1pAniso.toW1p1 x)
      calc ‖W1p.gradient u.toW1pAniso.toW1p1 x‖ₑ
          = ‖∑ j : Fin N, anisoPartialDerivFun u.toW1pAniso.toW1p1 j x •
              EuclideanSpace.single j (1 : ℝ)‖ₑ := by rw [hdecomp]
        _ ≤ ∑ j : Fin N, ‖anisoPartialDerivFun u.toW1pAniso.toW1p1 j x •
              EuclideanSpace.single j (1 : ℝ)‖ₑ := eNorm_sum_le _ _
        _ = ∑ j : Fin N, ‖anisoPartialDerivFun u.toW1pAniso.toW1p1 j x‖ₑ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← ofReal_norm, ← ofReal_norm]
            simp [norm_smul]
    have hfin : ∀ j ∈ (Finset.univ : Finset (Fin N)),
        eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) 1 μ ≠ ∞ := fun j _ ↦
      ((u.toW1pAniso.memLp_partialDeriv j).mono_exponent
        (ENNReal.one_le_ofReal.mpr (Fact.out (p := ∀ i, 1 ≤ p i) j))).eLpNorm_ne_top
    have htoReal : ‖W1p.gradient u.toW1pAniso.toW1p1‖ ≤
        ∑ j : Fin N, (eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) 1 μ).toReal := by
      rw [Lp.norm_def, ← ENNReal.toReal_sum hfin]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) heLp
    refine htoReal.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
    have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) le_rfl
      (Fact.out (p := ∀ i, 1 ≤ p i) j) (u.toW1pAniso.memLp_partialDeriv j)
    rw [ENNReal.ofReal_one] at hstep
    have hnormj : (eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j)
        (ENNReal.ofReal (p j)) μ).toReal = ‖W1p0Aniso.partialDerivLp u j‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.coeFn_partialDerivLp_ae u j)]
    rw [hnormj] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_right (hC₂_ge j) (norm_nonneg _))
  have hw11 : ‖u.toW1pAniso.toW1p1‖ ≤
      ‖W1p0Aniso.value u‖ + ‖W1p.gradient u.toW1pAniso.toW1p1‖ := by
    rw [W1p0Aniso.value_def, W1pAniso.value_def]
    exact W1p.norm_le_norm_value_add_norm_gradient u.toW1pAniso.toW1p1
  rw [W1p0Aniso.norm_eq]
  have hsum_eq : (∑ j : Fin N,
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      ‖W1p0Aniso.partialDerivLp u j‖) = ∑ j : Fin N, ‖W1p0Aniso.partialDerivLp u j‖ := rfl
  rw [hsum_eq]
  linarith

end DirectionalPoincare

/-! ### Continuous exponent monotonicity embeddings -/

section ExponentMonotonicity

/-- Lowering each directional exponent `q j ≤ p j` maps `W1pAniso Omega p` into `W1pAniso Omega q`
on any open set `Omega` of finite Lebesgue measure. -/
def W1pAniso.ofExponentLE {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) : W1pAniso Omega q :=
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  ⟨u.toW1p1, fun j ↦ (u.memLp_partialDeriv j).mono_exponent (ENNReal.ofReal_le_ofReal (hqp j))⟩

@[simp]
theorem W1pAniso.ofExponentLE_toW1p1 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) :
    (W1pAniso.ofExponentLE hqp hOmega u).toW1p1 = u.toW1p1 := by rfl

@[simp]
theorem W1pAniso.ofExponentLE_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) :
    W1pAniso.value (W1pAniso.ofExponentLE hqp hOmega u) = W1pAniso.value u := by
  rw [W1pAniso.value_def, W1pAniso.value_def, W1pAniso.ofExponentLE_toW1p1]

@[simp]
theorem W1pAniso.ofExponentLE_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] [Fact (∀ j, 1 ≤ q j)] (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (phi : 𝓓(Omega, ℝ)) :
    W1pAniso.ofExponentLE hqp hOmega (W1pAniso.ofTestFunction (p := p) phi) =
      W1pAniso.ofTestFunction (p := q) phi :=
  W1pAniso.ext (by
    rw [W1pAniso.ofExponentLE_toW1p1, W1pAniso.ofTestFunction_toW1p1,
      W1pAniso.ofTestFunction_toW1p1])

/-- Exponent lowering preserves weak partial derivatives almost everywhere. -/
theorem W1pAniso.partialDerivLp_ofExponentLE_ae {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p q : Fin N → ℝ}
    (hp : ∀ j, 1 ≤ p j) (hq : ∀ j, 1 ≤ q j) (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) (j : Fin N) :
    (W1pAniso.partialDerivLp hq (W1pAniso.ofExponentLE hqp hOmega u) j :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1pAniso.partialDerivLp hp u j : EuclideanSpace ℝ (Fin N) → ℝ) :=
  (W1pAniso.coeFn_partialDerivLp_ae hq (W1pAniso.ofExponentLE hqp hOmega u) j).trans
    (W1pAniso.coeFn_partialDerivLp_ae hp u j).symm

/-- Continuous linear inclusion `W1pAniso Omega p →L[ℝ] W1pAniso Omega q` for `q j ≤ p j` on a
finite-measure open set `Omega`. -/
def W1pAniso.ofExponentLEL {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    W1pAniso Omega p →L[ℝ] W1pAniso Omega q :=
  let _ := isFiniteMeasure_restrict_of_ne_top hOmega
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let M : Fin N → ℝ := fun j ↦ ((μ Set.univ) ^ (1 / q j - 1 / p j)).toReal
  let C : ℝ := 1 + ∑ j : Fin N, M j
  LinearMap.mkContinuous
    { toFun := W1pAniso.ofExponentLE hqp hOmega
      map_add' := fun _ _ ↦ W1pAniso.ext rfl
      map_smul' := fun _ _ ↦ W1pAniso.ext rfl }
    C fun u ↦ by
      have hC_ge_one : 1 ≤ C := by
        have hnn : 0 ≤ ∑ j : Fin N, M j := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
        linarith
      have hC_ge : ∀ j : Fin N, M j ≤ C := fun j ↦ by
        have h1 := Finset.single_le_sum (f := M) (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_univ j)
        linarith
      change ‖W1pAniso.ofExponentLE hqp hOmega u‖ ≤ C * ‖u‖
      rw [W1pAniso.norm_eq, W1pAniso.norm_eq, W1pAniso.ofExponentLE_toW1p1, mul_add,
        Finset.mul_sum]
      refine add_le_add (le_mul_of_one_le_left (norm_nonneg _) hC_ge_one)
        (Finset.sum_le_sum fun j _ ↦ ?_)
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ q i) j)
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
      have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ)
        (Fact.out (p := ∀ i, 1 ≤ q i) j) (hqp j) (u.memLp_partialDeriv j)
      have hqnorm : ‖W1pAniso.partialDerivLp Fact.out (W1pAniso.ofExponentLE hqp hOmega u) j‖ =
          (eLpNorm (anisoPartialDerivFun u.toW1p1 j) (ENNReal.ofReal (q j)) μ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae
          (W1pAniso.coeFn_partialDerivLp_ae Fact.out (W1pAniso.ofExponentLE hqp hOmega u) j)]
        rfl
      have hpnorm : ‖W1pAniso.partialDerivLp Fact.out u j‖ =
          (eLpNorm (anisoPartialDerivFun u.toW1p1 j) (ENNReal.ofReal (p j)) μ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae (W1pAniso.coeFn_partialDerivLp_ae Fact.out u j)]
      rw [hqnorm, hpnorm]
      exact hstep.trans (mul_le_mul_of_nonneg_right (hC_ge j) ENNReal.toReal_nonneg)

/-- Definitional unfolding of `W1pAniso.ofExponentLEL`. -/
theorem W1pAniso.ofExponentLEL_def {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) :
    W1pAniso.ofExponentLEL hqp hOmega u = W1pAniso.ofExponentLE hqp hOmega u := by rfl

@[simp]
theorem W1pAniso.ofExponentLEL_toW1p1 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) :
    (W1pAniso.ofExponentLEL hqp hOmega u).toW1p1 = u.toW1p1 := by rfl

@[simp]
theorem W1pAniso.ofExponentLEL_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1pAniso Omega p) :
    W1pAniso.value (W1pAniso.ofExponentLEL hqp hOmega u) = W1pAniso.value u := by
  rw [W1pAniso.value_def, W1pAniso.value_def, W1pAniso.ofExponentLEL_toW1p1]

@[simp]
theorem W1pAniso.ofExponentLEL_ofTestFunction {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p q : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)] (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (phi : 𝓓(Omega, ℝ)) :
    W1pAniso.ofExponentLEL hqp hOmega (W1pAniso.ofTestFunction (p := p) phi) =
      W1pAniso.ofTestFunction (p := q) phi :=
  W1pAniso.ext (by
    rw [W1pAniso.ofExponentLEL_toW1p1, W1pAniso.ofTestFunction_toW1p1,
      W1pAniso.ofTestFunction_toW1p1])

/-- Continuous linear inclusion `W1p0Aniso Omega p →L[ℝ] W1p0Aniso Omega q` for `q j ≤ p j` on a
finite-measure open set `Omega`. -/
def W1p0Aniso.ofExponentLEL {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞) :
    W1p0Aniso Omega p →L[ℝ] W1p0Aniso Omega q :=
  let L := W1pAniso.ofExponentLEL (Omega := Omega) (p := p) (q := q) hqp hOmega
  have hmem : ∀ u : W1p0Aniso Omega p, L u.toW1pAniso ∈ w1p0AnisoSubmodule Omega q := fun u ↦ by
    have him : L '' Set.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p)) ⊆
        (w1p0AnisoSubmodule Omega q : Set (W1pAniso Omega q)) := by
      rintro _ ⟨_, ⟨phi, rfl⟩, rfl⟩
      rw [show L (W1pAniso.ofTestFunction (p := p) phi) = W1pAniso.ofTestFunction (p := q) phi
        from W1pAniso.ofExponentLEL_ofTestFunction hqp hOmega phi, w1p0AnisoSubmodule_def]
      exact Submodule.le_topologicalClosure _ ⟨phi, rfl⟩
    have hcl := (isClosed_w1p0AnisoSubmodule Omega q).closure_subset_iff.mpr him
    have him2 := image_closure_subset_closure_image L.continuous
      (s := Set.range (W1pAniso.ofTestFunction (Omega := Omega) (p := p)))
    exact hcl (him2 ⟨u.toW1pAniso, (mem_w1p0AnisoSubmodule_iff _).mp u.mem_w1p0AnisoSubmodule, rfl⟩)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L u.toW1pAniso, hmem u⟩
      map_add' := fun u v ↦ W1p0Aniso.ext (L.map_add u.toW1pAniso v.toW1pAniso)
      map_smul' := fun c u ↦ W1p0Aniso.ext (L.map_smul c u.toW1pAniso) }
    ‖L‖ fun u ↦ by
      change ‖L u.toW1pAniso‖ ≤ ‖L‖ * ‖u.toW1pAniso‖
      exact L.le_opNorm u.toW1pAniso

@[simp]
theorem W1p0Aniso.ofExponentLEL_toW1pAniso {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1p0Aniso Omega p) :
    (W1p0Aniso.ofExponentLEL hqp hOmega u).toW1pAniso =
      W1pAniso.ofExponentLE hqp hOmega u.toW1pAniso := by rfl

@[simp]
theorem W1p0Aniso.ofExponentLEL_value {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p q : Fin N → ℝ} [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)]
    (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1p0Aniso Omega p) :
    W1p0Aniso.value (W1p0Aniso.ofExponentLEL hqp hOmega u) = W1p0Aniso.value u := by
  rw [W1p0Aniso.value_def, W1p0Aniso.value_def, W1p0Aniso.ofExponentLEL_toW1pAniso,
    W1pAniso.ofExponentLE_value]

@[simp]
theorem W1p0Aniso.ofExponentLEL_ofTestFunction {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p q : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)] (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (phi : 𝓓(Omega, ℝ)) :
    W1p0Aniso.ofExponentLEL hqp hOmega (W1p0Aniso.ofTestFunction (p := p) phi) =
      W1p0Aniso.ofTestFunction (p := q) phi :=
  W1p0Aniso.ext (W1pAniso.ext (by
    simp only [W1p0Aniso.ofExponentLEL_toW1pAniso, W1pAniso.ofExponentLE_toW1p1,
      W1p0Aniso.ofTestFunction_toW1pAniso, W1pAniso.ofTestFunction_toW1p1]))

/-- Exponent lowering on `W1p0Aniso` preserves weak partial derivatives almost everywhere. -/
theorem W1p0Aniso.ofExponentLEL_partialDerivLp_ae {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p q : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ q j)] [Fact (∀ j, 1 ≤ p j)] (hqp : ∀ j, q j ≤ p j)
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.ofExponentLEL hqp hOmega u) j :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p0Aniso.partialDerivLp u j : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.ofExponentLEL_toW1pAniso]
  exact (W1pAniso.partialDerivLp_ofExponentLE_ae Fact.out Fact.out hqp hOmega u.toW1pAniso j).trans
    (by rw [W1p0Aniso.partialDerivLp_def])

end ExponentMonotonicity

/-! ### Isotropic Sobolev bridges -/

section IsotropicBridges

private lemma eLpNorm_finZero_eq {Omega : Opens (EuclideanSpace ℝ (Fin 0))}
    {f : EuclideanSpace ℝ (Fin 0) → ℝ} {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm f (ENNReal.ofReal r)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 0)))) =
      eLpNorm f 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 0)))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hof0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr0).ne'
  rcases Set.eq_empty_or_nonempty (Omega : Set (EuclideanSpace ℝ (Fin 0))) with hempty | ⟨x₀, hx₀⟩
  · simp [hempty]
  have huniv : (Omega : Set (EuclideanSpace ℝ (Fin 0))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀ ▸ hx₀
  have hmeas : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h1
    rw [← h1, volume_pi, Measure.pi_univ]
    simp
  have hvol_ne : (volume : Measure (EuclideanSpace ℝ (Fin 0))) ≠ 0 := fun h ↦ by
    simp [h] at hmeas
  have hconst : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (Subsingleton.elim x x₀)
  rw [huniv, Measure.restrict_univ, hconst,
    eLpNorm_const (f x₀) hof0 hvol_ne,
    eLpNorm_const (f x₀) one_ne_zero hvol_ne, hmeas]
  simp

private lemma memLp_value_of_le_of_isBounded {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {r : ℝ} (hr : 1 ≤ r) (hrp : ∀ j, r ≤ p j) (u : W1p0Aniso Omega p) :
    MemLp (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) (ENNReal.ofReal r)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega.measure_lt_top.ne
  cases N with
  | zero =>
    rw [MemLp, eLpNorm_finZero_eq hr]
    exact Lp.eLpNorm_lt_top (W1p0Aniso.value u)
  | succ n =>
    exact (W1p0Aniso.memLp_value_of_isBounded hOmega u 0).mono_exponent
      (ENNReal.ofReal_le_ofReal (hrp 0))

private lemma memLp_gradient_of_le_of_ne_top {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    {r : ℝ} (hrp : ∀ j, r ≤ p j) (u : W1pAniso Omega p) :
    MemLp (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal r) (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  have hsum : (W1p.gradient u.toW1p1 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) =
      fun x ↦ ∑ j : Fin N, anisoPartialDerivFun u.toW1p1 j x • EuclideanSpace.single j (1 : ℝ) :=
    funext fun x ↦ by
      simpa [anisoPartialDerivFun_def] using euclideanSpace_eq_sum_single (W1p.gradient u.toW1p1 x)
  rw [hsum]
  refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
  have hj : MemLp (anisoPartialDerivFun u.toW1p1 j) (ENNReal.ofReal r)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
    (u.memLp_partialDeriv j).mono_exponent (ENNReal.ofReal_le_ofReal (hrp j))
  exact (ContinuousLinearMap.toSpanSingleton ℝ
    (EuclideanSpace.single j (1 : ℝ))).comp_memLp' hj

private def toW1pFun {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j)
    (u : W1p0Aniso Omega p) : W1p volume Omega (ENNReal.ofReal r) :=
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mp Fact.out
  let hu := memLp_value_of_le_of_isBounded hOmega hr hrp u
  let hg := memLp_gradient_of_le_of_ne_top hOmega.measure_lt_top.ne hrp u.toW1pAniso
  have hval_eq : (W1p.value u.toW1pAniso.toW1p1 : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (hu.toLp _ : EuclideanSpace ℝ (Fin N) → ℝ) := by
    have hv : W1p.value u.toW1pAniso.toW1p1 = W1p0Aniso.value u := by
      rw [W1p0Aniso.value_def, W1pAniso.value_def]
    rw [hv]
    exact hu.coeFn_toLp.symm
  W1p.mk (hu.toLp _) (hg.toLp _) <|
    ((W1p.hasWeakFDerivOn u.toW1pAniso.toW1p1).congr_ae hval_eq).congr_ae_deriv <| by
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]

private lemma toW1pFun_value_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j)
    (u : W1p0Aniso Omega p) :
    (W1p.value (toW1pFun hOmega r hrp u) : EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  unfold toW1pFun
  rw [W1p.value_mk]
  exact (memLp_value_of_le_of_isBounded hOmega (ENNReal.one_le_ofReal.mp Fact.out) hrp u).coeFn_toLp

private lemma toW1pFun_gradient_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j)
    (u : W1p0Aniso Omega p) :
    (W1p.gradient (toW1pFun hOmega r hrp u) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p.gradient u.toW1pAniso.toW1p1 :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
  unfold toW1pFun
  rw [W1p.gradient_mk]
  exact (memLp_gradient_of_le_of_ne_top hOmega.measure_lt_top.ne hrp u.toW1pAniso).coeFn_toLp

private lemma toW1pFun_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j)
    (phi : 𝓓(Omega, ℝ)) :
    toW1pFun hOmega r hrp (W1p0Aniso.ofTestFunction (p := p) phi) =
      W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal r) phi := by
  refine W1p.ext_value (Lp.ext ?_)
  refine (toW1pFun_value_ae hOmega r hrp _).trans ?_
  refine (W1p0Aniso.value_ofTestFunction_ae (p := p) phi).trans ?_
  exact (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega)
    (p := ENNReal.ofReal r) phi).symm

private lemma exists_norm_toW1pFun_le {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) :
    ∃ C : ℝ, ∀ u : W1p0Aniso Omega p, ‖toW1pFun hOmega r hrp u‖ ≤ C * ‖u‖ := by
  have hr : 1 ≤ r := ENNReal.one_le_ofReal.mp Fact.out
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega.measure_lt_top.ne
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have hval_bdd : ∃ C₁ : ℝ, ∀ u : W1p0Aniso Omega p,
      ‖W1p.value (toW1pFun hOmega r hrp u)‖ ≤ C₁ * ‖u‖ := by
    cases N with
    | zero =>
      refine ⟨1, fun u ↦ ?_⟩
      rw [one_mul, Lp.norm_def, eLpNorm_congr_ae (toW1pFun_value_ae hOmega r hrp u),
        eLpNorm_finZero_eq hr, ← Lp.norm_def, W1p0Aniso.value_def, W1pAniso.value_def]
      exact (W1p.norm_value_le u.toW1pAniso.toW1p1).trans
        (W1pAniso.norm_toW1p1_le u.toW1pAniso)
    | succ n =>
      have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) (0 : Fin (n + 1)))
      obtain ⟨C₀, hC₀, hP⟩ :=
        W1p0Aniso.exists_norm_valueLp_le_mul_norm_partialDerivLp (p := p) hOmega
      let M₀ : ℝ := ((μ Set.univ) ^ (1 / r - 1 / p 0)).toReal
      refine ⟨M₀ * C₀, fun u ↦ ?_⟩
      rw [Lp.norm_def, eLpNorm_congr_ae (toW1pFun_value_ae hOmega r hrp u)]
      have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) hr (hrp 0)
        (W1p0Aniso.memLp_value_of_isBounded hOmega u 0)
      have hnorm0 : (eLpNorm (W1p0Aniso.value u : _ → ℝ) (ENNReal.ofReal (p 0)) μ).toReal =
          ‖W1p0Aniso.valueLp hOmega 0 u‖ := by
        rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.coeFn_valueLp_ae hOmega 0 u)]
      rw [hnorm0] at hstep
      calc (eLpNorm (W1p0Aniso.value u : _ → ℝ) (ENNReal.ofReal r) μ).toReal
          ≤ M₀ * ‖W1p0Aniso.valueLp hOmega 0 u‖ := hstep
        _ ≤ M₀ * (C₀ * ‖W1p0Aniso.partialDerivLp u 0‖) :=
            mul_le_mul_of_nonneg_left (hP 0 u) ENNReal.toReal_nonneg
        _ = (M₀ * C₀) * ‖W1p0Aniso.partialDerivLp u 0‖ := by ring
        _ ≤ (M₀ * C₀) * ‖u‖ :=
            mul_le_mul_of_nonneg_left (norm_partialDerivLp_le_of_W1p0Aniso u 0) (by positivity)
  obtain ⟨C₁, hC₁⟩ := hval_bdd
  let M : Fin N → ℝ := fun j ↦ ((μ Set.univ) ^ (1 / r - 1 / p j)).toReal
  refine ⟨C₁ + ∑ j : Fin N, M j, fun u ↦ ?_⟩
  have hgrad : ‖W1p.gradient (toW1pFun hOmega r hrp u)‖ ≤ (∑ j : Fin N, M j) * ‖u‖ := by
    let hmj : ∀ j : Fin N, MemLp (fun x ↦ anisoPartialDerivFun u.toW1pAniso.toW1p1 j x •
        EuclideanSpace.single j (1 : ℝ)) (ENNReal.ofReal r) μ := fun j ↦
      (ContinuousLinearMap.toSpanSingleton ℝ
        (EuclideanSpace.single j (1 : ℝ))).comp_memLp'
        ((u.toW1pAniso.memLp_partialDeriv j).mono_exponent (ENNReal.ofReal_le_ofReal (hrp j)))
    have hcomp : W1p.gradient (toW1pFun hOmega r hrp u) =
        ∑ j : Fin N, (hmj j).toLp _ := by
      refine Lp.ext ?_
      filter_upwards [toW1pFun_gradient_ae hOmega r hrp u,
        Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin N ↦ (hmj j).toLp _),
        ae_all_iff.mpr fun j : Fin N ↦ (hmj j).coeFn_toLp] with x hx hsum hj
      rw [hx, hsum]
      simp_rw [hj]
      simpa [anisoPartialDerivFun_def] using
        euclideanSpace_eq_sum_single (W1p.gradient u.toW1pAniso.toW1p1 x)
    rw [hcomp, Finset.sum_mul]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Lp.norm_toLp]
    have hsm : eLpNorm (fun x ↦ anisoPartialDerivFun u.toW1pAniso.toW1p1 j x •
        EuclideanSpace.single j (1 : ℝ)) (ENNReal.ofReal r) μ =
        eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j) (ENNReal.ofReal r) μ := by
      refine eLpNorm_congr_eNorm_ae (hmj j).aestronglyMeasurable
        (anisoPartialDerivFun_aestronglyMeasurable u.toW1pAniso.toW1p1 j)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [← ofReal_norm, ← ofReal_norm]
      simp [norm_smul]
    rw [hsm]
    have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) hr (hrp j)
      (u.toW1pAniso.memLp_partialDeriv j)
    have hnormj : (eLpNorm (anisoPartialDerivFun u.toW1pAniso.toW1p1 j)
        (ENNReal.ofReal (p j)) μ).toReal = ‖W1p0Aniso.partialDerivLp u j‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (W1p0Aniso.coeFn_partialDerivLp_ae u j)]
    rw [hnormj] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (norm_partialDerivLp_le_of_W1p0Aniso u j)
      ENNReal.toReal_nonneg)
  have h1 := W1p.norm_le_norm_value_add_norm_gradient (toW1pFun hOmega r hrp u)
  linarith [hC₁ u]

/-- Continuous linear isotropic embedding `W1p0Aniso Omega p →L[ℝ] W1p0 volume Omega r` when
`1 ≤ r ≤ p j` for all `j` on a bounded open set `Omega`. -/
def W1p0Aniso.toW1p0 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) :
    W1p0Aniso Omega p →L[ℝ] W1p0 volume Omega (ENNReal.ofReal r) :=
  let C := Classical.choose (exists_norm_toW1pFun_le hOmega r hrp)
  have hC := Classical.choose_spec (exists_norm_toW1pFun_le hOmega r hrp)
  let F : W1p0Aniso Omega p →L[ℝ] W1p volume Omega (ENNReal.ofReal r) :=
    LinearMap.mkContinuous
      { toFun := toW1pFun hOmega r hrp
        map_add' := fun u v ↦ W1p.ext_value (Lp.ext (by
          filter_upwards [toW1pFun_value_ae hOmega r hrp (u + v),
            toW1pFun_value_ae hOmega r hrp u, toW1pFun_value_ae hOmega r hrp v,
            Lp.coeFn_add (W1p0Aniso.value u) (W1p0Aniso.value v),
            W1p.value_add_ae (toW1pFun hOmega r hrp u) (toW1pFun hOmega r hrp v)]
            with x huv hu hv hadd hadd'
          rw [huv, W1p0Aniso.value_add, hadd, hadd']
          dsimp only [Pi.add_apply]
          rw [hu, hv]))
        map_smul' := fun c u ↦ W1p.ext_value (Lp.ext (by
          filter_upwards [toW1pFun_value_ae hOmega r hrp (c • u),
            toW1pFun_value_ae hOmega r hrp u,
            Lp.coeFn_smul c (W1p0Aniso.value u),
            W1p.value_smul_ae c (toW1pFun hOmega r hrp u)] with x hcu hu hsm hsm'
          rw [hcu, W1p0Aniso.value_smul, hsm, RingHom.id_apply, hsm']
          dsimp only [Pi.smul_apply, smul_eq_mul]
          rw [hu])) }
      C hC
  have hmem : ∀ u : W1p0Aniso Omega p,
      F u ∈ w1p0Submodule volume Omega (ENNReal.ofReal r) := fun u ↦ by
    have hcl : IsClosed (F ⁻¹' (w1p0Submodule volume Omega (ENNReal.ofReal r) :
        Set (W1p volume Omega (ENNReal.ofReal r)))) :=
      (w1p0Submodule volume Omega (ENNReal.ofReal r)).isClosed.preimage F.continuous
    have hsub : Set.range (W1p0Aniso.ofTestFunction (Omega := Omega) (p := p)) ⊆
        F ⁻¹' (w1p0Submodule volume Omega (ENNReal.ofReal r) :
          Set (W1p volume Omega (ENNReal.ofReal r))) := by
      rintro _ ⟨phi, rfl⟩
      change toW1pFun hOmega r hrp (W1p0Aniso.ofTestFunction (p := p) phi) ∈
        w1p0Submodule volume Omega (ENNReal.ofReal r)
      rw [toW1pFun_ofTestFunction]
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := ENNReal.ofReal r) phi
    exact hcl.closure_subset_iff.mpr hsub
      (W1p0Aniso.denseRange_ofTestFunction (Omega := Omega) (p := p) u)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨F u, hmem u⟩
      map_add' := fun u v ↦ Subtype.ext (F.map_add u v)
      map_smul' := fun c u ↦ Subtype.ext (F.map_smul c u) }
    ‖F‖ fun u ↦ by
      change ‖F u‖ ≤ ‖F‖ * ‖u‖
      exact F.le_opNorm u

/-- `W1p0Aniso.toW1p0` preserves values almost everywhere. -/
theorem W1p0Aniso.toW1p0_value_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) (u : W1p0Aniso Omega p) :
    (W1p.value ((W1p0Aniso.toW1p0 hOmega r hrp u :
        W1p0 volume Omega (ENNReal.ofReal r)) : W1p volume Omega (ENNReal.ofReal r)) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p0Aniso.value u : EuclideanSpace ℝ (Fin N) → ℝ) :=
  toW1pFun_value_ae hOmega r hrp u

/-- `W1p0Aniso.toW1p0` preserves the full weak gradient almost everywhere. -/
theorem W1p0Aniso.toW1p0_gradient_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) (u : W1p0Aniso Omega p) :
    (W1p.gradient ((W1p0Aniso.toW1p0 hOmega r hrp u :
        W1p0 volume Omega (ENNReal.ofReal r)) : W1p volume Omega (ENNReal.ofReal r)) :
        EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p.gradient u.toW1pAniso.toW1p1 :
          EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :=
  toW1pFun_gradient_ae hOmega r hrp u

/-- `W1p0Aniso.toW1p0` preserves each weak partial derivative coordinate almost everywhere. -/
theorem W1p0Aniso.toW1p0_partialDeriv_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j)
    (u : W1p0Aniso Omega p) (j : Fin N) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
      (W1p.gradient ((W1p0Aniso.toW1p0 hOmega r hrp u :
          W1p0 volume Omega (ENNReal.ofReal r)) : W1p volume Omega (ENNReal.ofReal r)) x) j =
        W1p0Aniso.partialDerivLp u j x := by
  filter_upwards [W1p0Aniso.toW1p0_gradient_ae hOmega r hrp u,
    W1p0Aniso.coeFn_partialDerivLp_ae u j] with x hg hpj
  rw [hg, hpj, anisoPartialDerivFun_def]

/-- `W1p0Aniso.toW1p0` maps smooth test functions compatibly to `W1p.ofTestFunctionₗ`. -/
@[simp]
theorem W1p0Aniso.toW1p0_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) (phi : 𝓓(Omega, ℝ)) :
    ((W1p0Aniso.toW1p0 hOmega r hrp (W1p0Aniso.ofTestFunction (p := p) phi) :
        W1p0 volume Omega (ENNReal.ofReal r)) : W1p volume Omega (ENNReal.ofReal r)) =
      W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal r) phi :=
  toW1pFun_ofTestFunction hOmega r hrp phi

private def ofW1pFun {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p volume Omega (ENNReal.ofReal s)) : W1pAniso Omega p :=
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  let u1 : W1p volume Omega 1 :=
    W1p.ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s) u
  ⟨u1, fun j ↦ by
    have hgrad_ae : anisoPartialDerivFun u1 j =ᵐ[volume.restrict (Omega : Set _)]
        fun x ↦ (W1p.gradient u x) j := by
      filter_upwards [(W1p.coeFn_gradient_ofExponentLE
        (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s) u).eventuallyEq] with x hx
      rw [anisoPartialDerivFun_def]
      dsimp only [u1]
      rw [hx]
    have hproj : MemLp (fun x ↦ (W1p.gradient u x) j) (ENNReal.ofReal s)
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).comp_memLp (W1p.gradient u)
    exact (hproj.mono_exponent (ENNReal.ofReal_le_ofReal (hps j))).ae_eq hgrad_ae.symm⟩

/-- Continuous linear isotropic inclusion `W1p volume Omega s →L[ℝ] W1pAniso Omega p` when
`p j ≤ s` for all `j` on a finite-measure open set `Omega`. -/
def W1pAniso.ofW1p {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s) :
    W1p volume Omega (ENNReal.ofReal s) →L[ℝ] W1pAniso Omega p :=
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  have hs : 1 ≤ s := ENNReal.one_le_ofReal.mp Fact.out
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  let M₁ : ℝ := ((μ Set.univ) ^ (1 / (1 : ℝ) - 1 / s)).toReal
  let M : Fin N → ℝ := fun j ↦ ((μ Set.univ) ^ (1 / p j - 1 / s)).toReal
  let C : ℝ := 2 * M₁ + ∑ j : Fin N, M j
  LinearMap.mkContinuous
    { toFun := ofW1pFun hOmega s hps
      map_add' := fun u v ↦ W1pAniso.ext (W1p.ofExponentLE_add _ u v)
      map_smul' := fun c u ↦ W1pAniso.ext (W1p.ofExponentLE_smul _ c u) }
    C fun u ↦ by
      change ‖ofW1pFun hOmega s hps u‖ ≤ C * ‖u‖
      rw [W1pAniso.norm_eq]
      let u1 : W1p volume Omega 1 := (ofW1pFun hOmega s hps u).toW1p1
      have hval1 : ‖W1p.value u1‖ ≤ M₁ * ‖u‖ := by
        dsimp only [u1, ofW1pFun]
        rw [Lp.norm_def, eLpNorm_congr_ae (W1p.coeFn_value_ofExponentLE _ u).eventuallyEq,
          ← ENNReal.ofReal_one]
        have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) le_rfl hs
          (Lp.memLp (W1p.value u))
        rw [← Lp.norm_def] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (W1p.norm_value_le u) ENNReal.toReal_nonneg)
      have hgrad1 : ‖W1p.gradient u1‖ ≤ M₁ * ‖u‖ := by
        dsimp only [u1, ofW1pFun]
        rw [Lp.norm_def, eLpNorm_congr_ae (W1p.coeFn_gradient_ofExponentLE _ u).eventuallyEq,
          ← ENNReal.ofReal_one]
        have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ) le_rfl hs
          (Lp.memLp (W1p.gradient u))
        rw [← Lp.norm_def] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le u) ENNReal.toReal_nonneg)
      have hu1 : ‖u1‖ ≤ 2 * M₁ * ‖u‖ := by
        have h := W1p.norm_le_norm_value_add_norm_gradient u1
        linarith
      have hsum : (∑ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          ‖W1pAniso.partialDerivLp Fact.out (ofW1pFun hOmega s hps u) j‖) ≤
          (∑ j : Fin N, M j) * ‖u‖ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
        have hproj : MemLp (fun x ↦ (W1p.gradient u x) j) (ENNReal.ofReal s) μ :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).comp_memLp (W1p.gradient u)
        have hae : (W1pAniso.partialDerivLp Fact.out (ofW1pFun hOmega s hps u) j : _ → ℝ)
            =ᵐ[μ] fun x ↦ (W1p.gradient u x) j := by
          filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out (ofW1pFun hOmega s hps u) j,
            (W1p.coeFn_gradient_ofExponentLE
              (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s) u).eventuallyEq]
            with x h1 h2
          rw [h1, anisoPartialDerivFun_def]
          dsimp only [ofW1pFun]
          rw [h2]
        rw [Lp.norm_def, eLpNorm_congr_ae hae]
        have hstep := toReal_eLpNorm_le_mul_of_exponent_le (μ := μ)
          (Fact.out (p := ∀ i, 1 ≤ p i) j) (hps j) hproj
        have hcoord : (eLpNorm (fun x ↦ (W1p.gradient u x) j) (ENNReal.ofReal s) μ).toReal ≤
            ‖W1p.gradient u‖ := by
          rw [Lp.norm_def]
          refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
          refine eLpNorm_mono_eNorm hproj.aestronglyMeasurable fun x ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (W1p.gradient u x) j)
        exact hstep.trans (mul_le_mul_of_nonneg_left
          (hcoord.trans (W1p.norm_gradient_le u)) ENNReal.toReal_nonneg)
      change ‖u1‖ + (∑ j : Fin N,
          have _ := aniso_fact_one_le (Fact.out (p := ∀ i, 1 ≤ p i) j)
          ‖W1pAniso.partialDerivLp Fact.out (ofW1pFun hOmega s hps u) j‖) ≤
        (2 * M₁ + ∑ j : Fin N, M j) * ‖u‖
      linarith

/-- `W1pAniso.ofW1p` preserves values almost everywhere. -/
theorem W1pAniso.ofW1p_value_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p volume Omega (ENNReal.ofReal s)) :
    (W1pAniso.value (W1pAniso.ofW1p (p := p) hOmega s hps u) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p.value u : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  rw [W1pAniso.value_def]
  exact (W1p.coeFn_value_ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s) u).eventuallyEq

/-- `W1pAniso.ofW1p` preserves weak partial derivatives almost everywhere. -/
theorem W1pAniso.ofW1p_partialDerivLp_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p volume Omega (ENNReal.ofReal s)) (j : Fin N) :
    (W1pAniso.partialDerivLp Fact.out (W1pAniso.ofW1p (p := p) hOmega s hps u) j :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ (W1p.gradient u x) j := by
  have _ := isFiniteMeasure_restrict_of_ne_top hOmega
  filter_upwards [W1pAniso.coeFn_partialDerivLp_ae Fact.out
      (W1pAniso.ofW1p (p := p) hOmega s hps u) j,
    (W1p.coeFn_gradient_ofExponentLE (Fact.out : (1 : ℝ≥0∞) ≤ ENNReal.ofReal s) u).eventuallyEq]
    with x h1 h2
  rw [h1, anisoPartialDerivFun_def]
  exact congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v j) h2

/-- `W1pAniso.ofW1p` sends isotropic test functions to anisotropic test functions. -/
@[simp]
theorem W1pAniso.ofW1p_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s) (phi : 𝓓(Omega, ℝ)) :
    W1pAniso.ofW1p (p := p) hOmega s hps
        (W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal s) phi) =
      W1pAniso.ofTestFunction (p := p) phi := by
  refine W1pAniso.ext_value (Lp.ext ?_)
  refine (W1pAniso.ofW1p_value_ae hOmega s hps _).trans ?_
  refine (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Omega)
    (p := ENNReal.ofReal s) phi).trans ?_
  have hval : (W1pAniso.ofTestFunction (p := p) phi).value =
      (W1p0Aniso.ofTestFunction (p := p) phi).value := by
    rw [W1p0Aniso.value_def, W1p0Aniso.ofTestFunction_toW1pAniso]
  rw [hval]
  exact (W1p0Aniso.value_ofTestFunction_ae (p := p) phi).symm

/-- Continuous linear isotropic inclusion `W1p0 volume Omega s →L[ℝ] W1p0Aniso Omega p` when
`p j ≤ s` for all `j` on a finite-measure open set `Omega`. -/
def W1p0Aniso.ofW1p0 {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s) :
    W1p0 volume Omega (ENNReal.ofReal s) →L[ℝ] W1p0Aniso Omega p :=
  let L := W1pAniso.ofW1p (Omega := Omega) (p := p) hOmega s hps
  have hmem : ∀ u : W1p0 volume Omega (ENNReal.ofReal s),
      L (u : W1p volume Omega (ENNReal.ofReal s)) ∈ w1p0AnisoSubmodule Omega p := fun u ↦ by
    have hcl : IsClosed (L ⁻¹' (w1p0AnisoSubmodule Omega p : Set (W1pAniso Omega p))) :=
      (isClosed_w1p0AnisoSubmodule Omega p).preimage L.continuous
    refine w1p0Submodule_subset_of_isClosed hcl (fun phi ↦ ?_)
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2)
    change L (W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal s) phi) ∈
      w1p0AnisoSubmodule Omega p
    rw [show L (W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal s) phi) =
      W1pAniso.ofTestFunction (p := p) phi from W1pAniso.ofW1p_ofTestFunction hOmega s hps phi,
      w1p0AnisoSubmodule_def]
    exact Submodule.le_topologicalClosure _ ⟨phi, rfl⟩
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨L (u : W1p volume Omega (ENNReal.ofReal s)), hmem u⟩
      map_add' := fun u v ↦ W1p0Aniso.ext (L.map_add _ _)
      map_smul' := fun c u ↦ W1p0Aniso.ext (L.map_smul c _) }
    ‖L‖ fun u ↦ by
      change ‖L (u : W1p volume Omega (ENNReal.ofReal s))‖ ≤
        ‖L‖ * ‖(u : W1p volume Omega (ENNReal.ofReal s))‖
      exact L.le_opNorm _

@[simp]
theorem W1p0Aniso.ofW1p0_toW1pAniso {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p0 volume Omega (ENNReal.ofReal s)) :
    (W1p0Aniso.ofW1p0 (p := p) hOmega s hps u).toW1pAniso =
      W1pAniso.ofW1p (p := p) hOmega s hps (u : W1p volume Omega (ENNReal.ofReal s)) := by rfl

/-- `W1p0Aniso.ofW1p0` preserves values almost everywhere. -/
theorem W1p0Aniso.ofW1p0_value_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p0 volume Omega (ENNReal.ofReal s)) :
    (W1p0Aniso.value (W1p0Aniso.ofW1p0 (p := p) hOmega s hps u) :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        (W1p.value (u : W1p volume Omega (ENNReal.ofReal s)) :
          EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [W1p0Aniso.value_def, W1p0Aniso.ofW1p0_toW1pAniso]
  exact W1pAniso.ofW1p_value_ae hOmega s hps (u : W1p volume Omega (ENNReal.ofReal s))

/-- `W1p0Aniso.ofW1p0` preserves weak partial derivatives almost everywhere. -/
theorem W1p0Aniso.ofW1p0_partialDerivLp_ae {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s)
    (u : W1p0 volume Omega (ENNReal.ofReal s)) (j : Fin N) :
    (W1p0Aniso.partialDerivLp (W1p0Aniso.ofW1p0 (p := p) hOmega s hps u) j :
        EuclideanSpace ℝ (Fin N) → ℝ)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))]
        fun x ↦ (W1p.gradient (u : W1p volume Omega (ENNReal.ofReal s)) x) j := by
  rw [W1p0Aniso.partialDerivLp_def, W1p0Aniso.ofW1p0_toW1pAniso]
  exact W1pAniso.ofW1p_partialDerivLp_ae hOmega s hps (u : W1p volume Omega (ENNReal.ofReal s)) j

/-- `W1p0Aniso.ofW1p0` sends isotropic test functions in `W_0^{1,s}(Omega)` to
`W1p0Aniso.ofTestFunction`. -/
@[simp]
theorem W1p0Aniso.ofW1p0_ofTestFunction {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : volume (Omega : Set (EuclideanSpace ℝ (Fin N))) ≠ ∞)
    (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] (hps : ∀ j, p j ≤ s) (phi : 𝓓(Omega, ℝ)) :
    W1p0Aniso.ofW1p0 (p := p) hOmega s hps
        ⟨W1p.ofTestFunctionₗ volume Omega (ENNReal.ofReal s) phi,
          W1p.ofTestFunctionₗ_mem_w1p0Submodule (mu := volume) (p := ENNReal.ofReal s) phi⟩ =
      W1p0Aniso.ofTestFunction (p := p) phi :=
  W1p0Aniso.ext (by
    rw [W1p0Aniso.ofW1p0_toW1pAniso, W1p0Aniso.ofTestFunction_toW1pAniso]
    exact W1pAniso.ofW1p_ofTestFunction hOmega s hps phi)

end IsotropicBridges

/-! ### Rellich–Kondrachov compactness -/

section RellichKondrachov

/-- Continuous linear value map `W1p0Aniso Omega p →L[ℝ] L¹(Omega)`. -/
def W1p0Aniso.valueL {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ}
    [Fact (∀ j, 1 ≤ p j)] :
    W1p0Aniso Omega p →L[ℝ]
      Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))) :=
  (W1p0.valueL (mu := volume) (Omega := Omega) (p := 1)).comp W1p0Aniso.toW1p0One

@[simp]
theorem W1p0Aniso.valueL_apply {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)] (u : W1p0Aniso Omega p) :
    W1p0Aniso.valueL u = W1p0Aniso.value u := by
  rw [W1p0Aniso.valueL, ContinuousLinearMap.comp_apply, W1p0Aniso.toW1p0One_apply,
    W1p0.valueL_apply, W1p0Aniso.coe_toW1p01, ← W1pAniso.value_def, ← W1p0Aniso.value_def]

/-- **Rellich–Kondrachov compactness in `L¹(Omega)` for `W1p0Aniso Omega p`.** On any bounded
open set `Omega`, the canonical value map `W_0^{1, p}(Omega) →L[ℝ] L¹(Omega)` is compact. -/
theorem W1p0Aniso.isCompactOperator_valueL {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N)))) :
    IsCompactOperator (W1p0Aniso.valueL (Omega := Omega) (p := p)) :=
  (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Omega) (p := 1)
    (by simp) hOmega).comp_clm W1p0Aniso.toW1p0One

/-- **Rellich–Kondrachov compactness in `L^r(Omega)` for `1 ≤ r ≤ min_j p_j`.** On any bounded
open set `Omega`, the induced value map `W_0^{1, p}(Omega) →L[ℝ] L^r(Omega)` is compact. -/
theorem W1p0Aniso.isCompactOperator_valueLp_of_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] (hrp : ∀ j, r ≤ p j) :
    IsCompactOperator ((W1p0.valueL (mu := volume) (Omega := Omega)
      (p := ENNReal.ofReal r)).comp (W1p0Aniso.toW1p0 hOmega r hrp)) :=
  (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Omega) (p := ENNReal.ofReal r)
    ENNReal.ofReal_ne_top hOmega).comp_clm (W1p0Aniso.toW1p0 hOmega r hrp)

/-- **Sequential compactness in `L¹(Omega)` and pointwise a.e. convergence.** Every norm-bounded
sequence in `W1p0Aniso Omega p` on a bounded open set `Omega` admits a subsequence whose values
converge strongly in `L¹(Omega)` and pointwise almost everywhere on `Omega`. -/
theorem W1p0Aniso.exists_subseq_tendsto_value_Lp_and_ae {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} {p : Fin N → ℝ} [Fact (∀ j, 1 ≤ p j)]
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {u : ℕ → W1p0Aniso Omega p} {M : ℝ} (hM : ∀ n, ‖u n‖ ≤ M) :
    ∃ (v : Lp ℝ 1 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
      (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ W1p0Aniso.value (u (φ n))) atTop (𝓝 v) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))),
        Tendsto (fun n ↦ W1p0Aniso.value (u (φ n)) x) atTop (𝓝 (v x)) := by
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have hcomp : IsCompact (closure ((W1p0Aniso.valueL (Omega := Omega) (p := p)) ''
      Metric.ball 0 R)) :=
    (isCompactOperator_iff_isCompact_closure_image_ball
      (W1p0Aniso.valueL (Omega := Omega) (p := p)).toLinearMap hR).mp
      (W1p0Aniso.isCompactOperator_valueL hOmega)
  have hmem : ∀ n, W1p0Aniso.value (u n) ∈
      closure ((W1p0Aniso.valueL (Omega := Omega) (p := p)) '' Metric.ball 0 R) := fun n ↦ by
    apply subset_closure
    refine ⟨u n, ?_, W1p0Aniso.valueL_apply (u n)⟩
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖u n‖ ≤ max M 0 := (hM n).trans (le_max_left M 0)
    linarith
  obtain ⟨v, _, ψ, hψ, hψ_tendsto⟩ := hcomp.tendsto_subseq hmem
  obtain ⟨η, hη, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hψ_tendsto).exists_seq_tendsto_ae
  exact ⟨v, ψ ∘ η, hψ.comp hη, hψ_tendsto.comp hη.tendsto_atTop, hae⟩

end RellichKondrachov

end AnisotropicSobolev

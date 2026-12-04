/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Bases

/-!
# Nullity of Polynomial Zero Sets and Preimages under $C^1$ Maps

This module establishes two classical measure-theoretic null-set theorems in finite-dimensional
real vector spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero sets of nonzero real multivariate polynomials**: every nonzero polynomial
   `p : MvPolynomial (Fin d) ℝ` vanishes on a set of Lebesgue measure zero. The proof proceeds by
   induction on dimension using `MvPolynomial.finSuccEquiv` and Tonelli's theorem, then transfers
   to any finite index type `ι` and to any finite-dimensional real normed space equipped with a
   basis and an additive Haar measure.
2. **Ponomarev's preimage-null theorem**: if `f : E → E` is `C¹` on a finite-dimensional real
   normed space `E` with additive Haar measure `μ` and its Fréchet derivative `fderiv ℝ f x` is
   invertible (equivalently, `LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0`) for `μ`-almost every
   `x : E`, then `μ (f ⁻¹' s) = 0` for every `μ`-null set `s : Set E` (without requiring `s` to be
   measurable). Consequently, `f` is quasi-measure-preserving with respect to `μ`, and the
   countable union of iterated preimages `⋃ n : ℕ, (f^[n]) ⁻¹' s` is also `μ`-null.

## Main results

- `PaperLib.MeasureTheory.volume_mvPolynomial_zeroSet_fin_eq_zero`: the zero set of any nonzero
  polynomial in `MvPolynomial (Fin d) ℝ` has Lebesgue measure zero.
- `PaperLib.MeasureTheory.volume_mvPolynomial_zeroSet_eq_zero`: version for any finite index
  type `ι`.
- `PaperLib.MeasureTheory.addHaar_mvPolynomial_zeroSet_eq_zero`: version for any finite-dimensional
  real normed space `E` with a basis `b : Module.Basis ι ℝ E` and additive Haar measure `μ`.
- `PaperLib.MeasureTheory.addHaar_preimage_eq_zero_of_ae_isUnit_fderiv`: Ponomarev's preimage-null
  theorem for a `C¹` map whose Fréchet derivative is a unit `μ`-almost everywhere.
- `PaperLib.MeasureTheory.addHaar_preimage_eq_zero_of_ae_det_fderiv_ne_zero`: determinant
  formulation of Ponomarev's preimage-null theorem.
- `PaperLib.MeasureTheory.quasiMeasurePreserving_of_ae_isUnit_fderiv` and
  `PaperLib.MeasureTheory.quasiMeasurePreserving_of_ae_det_fderiv_ne_zero`:
  quasi-measure-preservation corollaries.
- `PaperLib.MeasureTheory.addHaar_iterate_preimage_eq_zero_of_ae_isUnit_fderiv`,
  `PaperLib.MeasureTheory.addHaar_iterate_preimage_eq_zero_of_ae_det_fderiv_ne_zero`,
  `PaperLib.MeasureTheory.addHaar_iUnion_iterate_preimage_eq_zero_of_ae_isUnit_fderiv`, and
  `PaperLib.MeasureTheory.addHaar_iUnion_iterate_preimage_eq_zero_of_ae_det_fderiv_ne_zero`: single
  and countable-union iterated preimage nullity.

## References

- V. I. Bogachev, *Measure Theory*, Vols. I–II, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, ISBN `978-3-540-34513-8`.
- R. Caron and T. Traynor, "The Zero Set of a Polynomial", 2005,
  `doi:10.13140/rg.2.1.4432.8169`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, `doi:10.1201/b18333`.
- H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1969 (reprint 1996),
  `doi:10.1007/978-3-642-62010-2`.
- S. P. Ponomarev, "Submersions and preimages of sets of measure zero", *Siberian Math. J.*
  **28**(1) (1987), 153–163, `doi:10.1007/bf00970225`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace PaperLib.MeasureTheory

/-! ### Part 1: Zero Sets of Real Multivariate Polynomials -/

section PolynomialZeroSet

/-- The zero set of a nonzero real multivariate polynomial in `d` variables has Lebesgue
measure zero. -/
theorem volume_mvPolynomial_zeroSet_fin_eq_zero :
    ∀ {d : ℕ} {p : MvPolynomial (Fin d) ℝ}, p ≠ 0 →
      (volume : Measure (Fin d → ℝ)) {x | MvPolynomial.eval x p = 0} = 0
  | 0, p, hp => by
    have hp_const : p = MvPolynomial.C (p.coeff 0) := by
      simpa using ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply p).symm
    have hcoeff_ne : p.coeff 0 ≠ 0 := by
      intro hzero
      apply hp
      rw [hp_const, hzero, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x p = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [hp_const, MvPolynomial.eval_C]
      exact hcoeff_ne
    rw [hempty, measure_empty]
  | d + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d p
    have hq_ne : q ≠ 0 := by
      intro hzero
      exact hp ((MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [q] using hzero))
    have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    have hnull_lc :
        (volume : Measure (Fin d → ℝ)) {y | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
      volume_mvPolynomial_zeroSet_fin_eq_zero hlc_ne
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let S : Set (Fin (d + 1) → ℝ) := {x | MvPolynomial.eval x p = 0}
    let T : Set (ℝ × (Fin d → ℝ)) := e.symm ⁻¹' S
    have hS_meas : MeasurableSet S :=
      (isClosed_eq (MvPolynomial.continuous_eval (p := p)) continuous_const).measurableSet
    have hT_meas : MeasurableSet T := hS_meas.preimage e.symm.measurable
    have hvol : volume S = (volume.prod volume) T := by
      have hpre : e ⁻¹' T = S := by
        ext x
        simp [T]
      rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet]
    rw [hvol, Measure.prod_apply_symm hT_meas]
    have hslice_zero :
        ∀ᵐ y : Fin d → ℝ ∂volume, volume ((fun t : ℝ ↦ (t, y)) ⁻¹' T) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hnull_lc] with y hy
      have hy_ne : MvPolynomial.eval y q.leadingCoeff ≠ 0 := hy
      let py : Polynomial ℝ := q.map (MvPolynomial.eval y)
      have hpy_ne : py ≠ 0 := by
        intro hzero
        have hcoeff := congrArg (fun f : Polynomial ℝ ↦ f.coeff q.natDegree) hzero
        simp only [py, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coeff_natDegree]
          at hcoeff
        exact hy_ne hcoeff
      have hsub : ((fun t : ℝ ↦ (t, y)) ⁻¹' T) ⊆ {t : ℝ | py.eval t = 0} := by
        intro t ht
        change MvPolynomial.eval (e.symm (t, y)) p = 0 at ht
        have heval : MvPolynomial.eval (e.symm (t, y)) p = py.eval t := by
          have hcons : e.symm (t, y) = Fin.cons t y := by
            ext i
            simp [e, MeasurableEquiv.piFinSuccAbove]
          rw [hcons, MvPolynomial.eval_eq_eval_mv_eval']
        exact heval.symm.trans ht
      exact measure_mono_null hsub ((Polynomial.finite_setOfPred_isRoot hpy_ne).measure_zero volume)
    rw [lintegral_congr_ae hslice_zero, lintegral_zero]

/-- The zero set of a nonzero real multivariate polynomial indexed by any finite type `ι` has
Lebesgue measure zero. -/
theorem volume_mvPolynomial_zeroSet_eq_zero {ι : Type*} [Fintype ι] {p : MvPolynomial ι ℝ}
    (hp : p ≠ 0) :
    (volume : Measure (ι → ℝ)) {x | MvPolynomial.eval x p = 0} = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.rename e p
  have hq_ne : q ≠ 0 := by
    intro hzero
    exact hp ((MvPolynomial.renameEquiv ℝ e).injective (by simpa [q] using hzero))
  let Φ : (ι → ℝ) ≃ᵐ (Fin (Fintype.card ι) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  have hmp : MeasurePreserving Φ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) ↦ ℝ) e
  let T : Set (Fin (Fintype.card ι) → ℝ) := {y | MvPolynomial.eval y q = 0}
  have hT_meas : MeasurableSet T :=
    (isClosed_eq (MvPolynomial.continuous_eval (p := q)) continuous_const).measurableSet
  have hpre : Φ ⁻¹' T = {x : ι → ℝ | MvPolynomial.eval x p = 0} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, T, q, MvPolynomial.eval_rename]
    have hcomp : (Φ x) ∘ e = x := by
      funext i
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card ι) ↦ ℝ) e x i
    rw [hcomp]
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet]
  exact volume_mvPolynomial_zeroSet_fin_eq_zero hq_ne

/-- The zero set of a nonzero real multivariate polynomial in coordinates with respect to a basis
of a finite-dimensional real normed space has additive Haar measure zero. -/
theorem addHaar_mvPolynomial_zeroSet_eq_zero
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ E) {p : MvPolynomial ι ℝ} (hp : p ≠ 0) :
    μ {x : E | MvPolynomial.eval (b.repr x) p = 0} = 0 := by
  have hfin : Finite ι := Module.Finite.finite_basis b
  have : Fintype ι := Fintype.ofFinite ι
  let e : E ≃L[ℝ] (ι → ℝ) := b.equivFunL
  have hmap_haar : (Measure.map e μ).IsAddHaarMeasure :=
    (e : E ≃+ (ι → ℝ)).isAddHaarMeasure_map μ e.continuous e.symm.continuous
  have hac : Measure.map e μ ≪ (volume : Measure (ι → ℝ)) :=
    Measure.absolutelyContinuous_isAddHaarMeasure (Measure.map e μ) volume
  have hvol_zero : (volume : Measure (ι → ℝ)) {y | MvPolynomial.eval y p = 0} = 0 :=
    volume_mvPolynomial_zeroSet_eq_zero hp
  have hmap_zero : (Measure.map e μ) {y : ι → ℝ | MvPolynomial.eval y p = 0} = 0 :=
    hac hvol_zero
  have hS_meas : MeasurableSet {y : ι → ℝ | MvPolynomial.eval y p = 0} :=
    (isClosed_eq (MvPolynomial.continuous_eval (p := p)) continuous_const).measurableSet
  have hpre : e ⁻¹' {y : ι → ℝ | MvPolynomial.eval y p = 0} =
      {x : E | MvPolynomial.eval (b.repr x) p = 0} := by
    ext x
    rfl
  rw [← hpre, ← Measure.map_apply e.continuous.measurable hS_meas]
  exact hmap_zero

end PolynomialZeroSet

/-! ### Part 2: Ponomarev's Preimage-Null Theorem -/

section PonomarevPreimageNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Bridge between invertibility as a continuous linear endomorphism and nonvanishing determinant
on a finite-dimensional real normed space. -/
private lemma isUnit_continuousLinearMap_iff_det_ne_zero (A : E →L[ℝ] E) :
    IsUnit A ↔ LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, LinearMap.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

variable [MeasurableSpace E]

private lemma ae_isUnit_fderiv_of_ae_det_ne_zero (μ : Measure E) {f : E → E}
    (hdet : ∀ᵐ x ∂μ, LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0) :
    ∀ᵐ x ∂μ, IsUnit (fderiv ℝ f x) := by
  filter_upwards [hdet] with x hx
  exact (isUnit_continuousLinearMap_iff_det_ne_zero (fderiv ℝ f x)).mpr hx

variable [BorelSpace E]

/-- Near any point where a $C^1$ self-map has invertible Fréchet derivative, the map admits an open
neighborhood pulling back every additive Haar null set to a null set. -/
private lemma exists_open_nhds_addHaar_preimage_inter_eq_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E}
    (hf : ContDiff ℝ 1 f) {x : E} (hx : IsUnit (fderiv ℝ f x)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ ∀ s : Set E, μ s = 0 → μ (f ⁻¹' s ∩ V) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases hx with ⟨u, hu⟩
  let f' : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit u
  have hf'_coe : (f' : E →L[ℝ] E) = fderiv ℝ f x := by
    change (u : E →L[ℝ] E) = fderiv ℝ f x
    exact hu
  have hf_at : ContDiffAt ℝ 1 f x := hf.contDiffAt
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have hf' : HasFDerivAt f (f' : E →L[ℝ] E) x := by
    rw [hf'_coe]
    exact hf_diff.hasFDerivAt
  let φ : OpenPartialHomeomorph E E := hf_at.toOpenPartialHomeomorph f hf' one_ne_zero
  have hx_src : x ∈ φ.source := hf_at.mem_toOpenPartialHomeomorph_source hf' one_ne_zero
  have hinv_contDiff : ContDiffAt ℝ 1 φ.symm (f x) :=
    hf_at.to_localInverse hf' one_ne_zero
  rcases hinv_contDiff.contDiffOn (m := 1) le_rfl (by simp) with ⟨U, hU_nhds, hU_cd⟩
  rcases mem_nhds_iff.mp hU_nhds with ⟨W, hWU, hW_open, hfx_W⟩
  have hW_diff : DifferentiableOn ℝ φ.symm W :=
    (hU_cd.mono hWU).differentiableOn one_ne_zero
  refine ⟨φ.source ∩ f ⁻¹' W, φ.open_source.inter (hW_open.preimage hf.continuous),
    ⟨hx_src, hfx_W⟩, fun s hs ↦ ?_⟩
  have hsub : f ⁻¹' s ∩ (φ.source ∩ f ⁻¹' W) ⊆ φ.symm '' (s ∩ W) := by
    rintro y ⟨hys, hy_src, hyW⟩
    refine ⟨f y, ⟨hys, hyW⟩, ?_⟩
    have hφy : φ y = f y := rfl
    rw [← hφy]
    exact φ.left_inv hy_src
  have hsW_zero : μ (s ∩ W) = 0 := measure_mono_null inter_subset_left hs
  have himg_zero : μ (φ.symm '' (s ∩ W)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (hW_diff.mono inter_subset_right) hsW_zero
  exact measure_mono_null hsub himg_zero

/-- **Ponomarev's preimage-null theorem**: if `f : E → E` is $C^1$ on a finite-dimensional real
normed space and its Fréchet derivative is invertible $\mu$-almost everywhere, then the preimage
of any $\mu$-null set has $\mu$-measure zero. -/
theorem addHaar_preimage_eq_zero_of_ae_isUnit_fderiv
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f) (hunit : ∀ᵐ x ∂μ, IsUnit (fderiv ℝ f x))
    (hs : μ s = 0) :
    μ (f ⁻¹' s) = 0 := by
  let U : Set E := {x : E | IsUnit (fderiv ℝ f x)}
  have hUc_zero : μ Uᶜ = 0 := ae_iff.mp hunit
  choose V hV_open hx_mem hV_null using fun x : U ↦
    exists_open_nhds_addHaar_preimage_inter_eq_zero μ hf x.2
  obtain ⟨T, hT_count, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U ↦ V x) hV_open
  have hU_sub : U ⊆ ⋃ x ∈ T, V x := by
    rw [hT_eq]
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hx_mem ⟨x, hx⟩⟩
  have hpre_U_sub : f ⁻¹' s ∩ U ⊆ ⋃ x ∈ T, (f ⁻¹' s ∩ V x) := by
    intro y ⟨hys, hyU⟩
    rcases mem_iUnion₂.mp (hU_sub hyU) with ⟨x, hxT, hyV⟩
    exact mem_iUnion₂.mpr ⟨x, hxT, hys, hyV⟩
  have hpre_U_zero : μ (f ⁻¹' s ∩ U) = 0 :=
    measure_mono_null hpre_U_sub
      ((measure_biUnion_null_iff hT_count).mpr fun x _ ↦ hV_null x s hs)
  have hcover : f ⁻¹' s ⊆ (f ⁻¹' s ∩ U) ∪ Uᶜ := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl ⟨hy, hyU⟩
    · exact Or.inr hyU
  exact measure_mono_null hcover (measure_union_null hpre_U_zero hUc_zero)

/-- Determinant formulation of Ponomarev's preimage-null theorem: if `f : E → E` is $C^1$ and
`LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0` holds $\mu$-almost everywhere, then the preimage
of any $\mu$-null set has $\mu$-measure zero. -/
theorem addHaar_preimage_eq_zero_of_ae_det_fderiv_ne_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f)
    (hdet : ∀ᵐ x ∂μ, LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0)
    (hs : μ s = 0) :
    μ (f ⁻¹' s) = 0 :=
  addHaar_preimage_eq_zero_of_ae_isUnit_fderiv μ hf
    (ae_isUnit_fderiv_of_ae_det_ne_zero μ hdet) hs

/-- A $C^1$ self-map on a finite-dimensional real normed space whose Fréchet derivative is
invertible $\mu$-almost everywhere is quasi-measure-preserving with respect to $\mu$. -/
theorem quasiMeasurePreserving_of_ae_isUnit_fderiv
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E}
    (hf : ContDiff ℝ 1 f) (hunit : ∀ᵐ x ∂μ, IsUnit (fderiv ℝ f x)) :
    QuasiMeasurePreserving f μ μ := by
  refine ⟨hf.continuous.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs_meas hs_zero ↦ ?_⟩
  rw [Measure.map_apply hf.continuous.measurable hs_meas]
  exact addHaar_preimage_eq_zero_of_ae_isUnit_fderiv μ hf hunit hs_zero

/-- Determinant formulation of
`PaperLib.MeasureTheory.quasiMeasurePreserving_of_ae_isUnit_fderiv`. -/
theorem quasiMeasurePreserving_of_ae_det_fderiv_ne_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E}
    (hf : ContDiff ℝ 1 f)
    (hdet : ∀ᵐ x ∂μ, LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0) :
    QuasiMeasurePreserving f μ μ :=
  quasiMeasurePreserving_of_ae_isUnit_fderiv μ hf
    (ae_isUnit_fderiv_of_ae_det_ne_zero μ hdet)

/-- Under the hypotheses of Ponomarev's theorem, every finite iterate `f^[n]` pulls back $\mu$-null
sets to $\mu$-null sets. -/
theorem addHaar_iterate_preimage_eq_zero_of_ae_isUnit_fderiv
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f) (hunit : ∀ᵐ x ∂μ, IsUnit (fderiv ℝ f x))
    (hs : μ s = 0) (n : ℕ) :
    μ ((f^[n]) ⁻¹' s) = 0 := by
  induction n with
  | zero =>
    simpa using hs
  | succ n ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact addHaar_preimage_eq_zero_of_ae_isUnit_fderiv μ hf hunit ih

/-- Determinant formulation of
`PaperLib.MeasureTheory.addHaar_iterate_preimage_eq_zero_of_ae_isUnit_fderiv`. -/
theorem addHaar_iterate_preimage_eq_zero_of_ae_det_fderiv_ne_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f)
    (hdet : ∀ᵐ x ∂μ, LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0)
    (hs : μ s = 0) (n : ℕ) :
    μ ((f^[n]) ⁻¹' s) = 0 :=
  addHaar_iterate_preimage_eq_zero_of_ae_isUnit_fderiv μ hf
    (ae_isUnit_fderiv_of_ae_det_ne_zero μ hdet) hs n

/-- Under the hypotheses of Ponomarev's theorem, the countable union of all iterated preimages of
a $\mu$-null set is $\mu$-null. -/
theorem addHaar_iUnion_iterate_preimage_eq_zero_of_ae_isUnit_fderiv
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f) (hunit : ∀ᵐ x ∂μ, IsUnit (fderiv ℝ f x))
    (hs : μ s = 0) :
    μ (⋃ n : ℕ, (f^[n]) ⁻¹' s) = 0 :=
  measure_iUnion_null fun n ↦
    addHaar_iterate_preimage_eq_zero_of_ae_isUnit_fderiv μ hf hunit hs n

/-- Determinant formulation of
`PaperLib.MeasureTheory.addHaar_iUnion_iterate_preimage_eq_zero_of_ae_isUnit_fderiv`. -/
theorem addHaar_iUnion_iterate_preimage_eq_zero_of_ae_det_fderiv_ne_zero
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E} {s : Set E}
    (hf : ContDiff ℝ 1 f)
    (hdet : ∀ᵐ x ∂μ, LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E) ≠ 0)
    (hs : μ s = 0) :
    μ (⋃ n : ℕ, (f^[n]) ⁻¹' s) = 0 :=
  measure_iUnion_null fun n ↦
    addHaar_iterate_preimage_eq_zero_of_ae_det_fderiv_ne_zero μ hf hdet hs n

end PonomarevPreimageNull

end PaperLib.MeasureTheory

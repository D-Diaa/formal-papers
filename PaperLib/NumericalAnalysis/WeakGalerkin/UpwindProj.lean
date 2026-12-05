module

public import PaperLib.NumericalAnalysis.WeakGalerkin.LocalPoly

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Upwind / Radau Face-Moment Projection $P_h^+$ and Non-Convex Sharpness

Single-cell upwind / Radau face-moment projection theory on bounded open cells `K ⊂ ℝ^d` with an
inward-supporting hyperplane face `e ⊆ {x | ⟪x, ν⟫ = c}` (`K ⊆ {x | ⟪x, ν⟫ < c}`):

1. **Supporting-face geometry and unisolvence**: `IsInwardSupportingFace` and existence/uniqueness
   of `p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k` matching interior moments against
   `polyFunSubmodulePred` and face moments against `Module.polyFunSubmodule`
   (`existsUnique_upwindCellProj`, `upwindCellProj`, and moment/reproduction APIs).
2. **Uniform $L^2(K)$ stability**: `exists_upwindCellProj_stability_const`, bounding
   `‖P_h^+(w, w_e)‖_{L^2(K)} ≤ C_stab * (‖w‖_{L^2(K)} + h_K ^ (1 / 2) * ‖w_e‖_{L^2(e)})` via
   tangential lifting from the inscribed `(d - 1)`-ball on `e` and signed-distance coercivity on
   `B(z₀, ρ₀ * h_K / 4)`.
3. **Sharpness on non-convex / straddling cells and benchmarks**: general mean-zero signed-distance
   kernel witness (`exists_nonzero_ker_upwind_of_integral_signedDist_eq_zero`), unit-cube
   supporting-face benchmark (`isInwardSupportingFace_unitCube`), and explicit 2D straddling-box
   non-uniqueness witness (`exists_straddling_box_ker_upwind_witness`).

## Main declarations

* `WeakGalerkin.IsInwardSupportingFace`
* `WeakGalerkin.existsUnique_upwindCellProj`, `WeakGalerkin.upwindCellProj`
* `WeakGalerkin.upwindCellProj_spec_cell`, `WeakGalerkin.upwindCellProj_spec_face`,
  `WeakGalerkin.eq_upwindCellProj`, `WeakGalerkin.upwindCellProj_polyToCellLp_polyToFaceLp`
* `WeakGalerkin.exists_upwindCellProj_stability_const`
* `WeakGalerkin.exists_nonzero_ker_upwind_of_integral_signedDist_eq_zero`
* `WeakGalerkin.isInwardSupportingFace_unitCube`,
  `WeakGalerkin.exists_straddling_box_ker_upwind_witness`

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace WeakGalerkin

section PolyCalcHelpers

private def homothetyAffineEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {h : ℝ} (hh : h ≠ 0) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero (K := ℝ) (M := E) h hh).toAffineEquiv.trans
    (AffineEquiv.vaddConst ℝ x₀)

private lemma homothetyAffineEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ : E) {h : ℝ} (hh : h ≠ 0) (u : E) :
    homothetyAffineEquiv x₀ hh u = x₀ + h • u := by
  simp [homothetyAffineEquiv, vadd_eq_add, add_comm]

private lemma analyticOnNhd_of_mem_polyFunSubmodule {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) : AnalyticOnNhd ℝ f Set.univ := by
  let e := (Module.finBasis ℝ E).equivFun
  obtain ⟨p, _, hfp⟩ := (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf
  have heq : f = fun x ↦ MvPolynomial.eval (e x) p := funext hfp
  rw [heq]
  exact AnalyticOnNhd.eval_linearMap e.toLinearMap p

private lemma differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {f : E → ℝ}
    (hf : f ∈ Module.polyFunSubmodule E k) :
    Differentiable ℝ f ∧ Continuous (fun x ↦ fderiv ℝ f x) := by
  have han : AnalyticOnNhd ℝ f Set.univ := analyticOnNhd_of_mem_polyFunSubmodule hf
  have hcd : ContDiff ℝ (1 : ℕ∞) f := han.contDiff
  exact ⟨hcd.differentiable (by decide), hcd.continuous_fderiv (by decide)⟩

private lemma polyFunSubmodule_eq_zero_of_eqOn_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} {K : Set E}
    (hK : (interior K).Nonempty) {f : E → ℝ} (hf : f ∈ Module.polyFunSubmodule E k)
    (hzero : ∀ x ∈ K, f x = 0) : f = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  have hmem : K ∈ nhds x₀ := mem_interior_iff_mem_nhds.mp hx₀
  have hev : f =ᶠ[nhds x₀] (0 : E → ℝ) :=
    Filter.eventually_of_mem hmem fun x hx ↦ hzero x hx
  exact (analyticOnNhd_of_mem_polyFunSubmodule hf).eq_of_eventuallyEq
    analyticOnNhd_const hev

private def polyFunRestrictLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) (K : Set E) :
    Module.polyFunSubmodule E k →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x ↦ p.1 x.1,
    (Differentiable.continuous
      (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule p.2).1).comp
      continuous_subtype_val⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

end PolyCalcHelpers

section UpwindFaceProj

variable {d : ℕ}

private lemma signedDist_mem_polyFunSubmodule (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ c - ⟪x, ν⟫_ℝ) ∈
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  rw [Module.mem_polyFunSubmodule_iff_of_linearEquiv e]
  refine ⟨MvPolynomial.C c - ∑ i : Fin d, MvPolynomial.C (ν i) * MvPolynomial.X i, ?_, fun x ↦ ?_⟩
  · rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_sub _ _).trans <| max_le (by simp) <|
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
        (MvPolynomial.totalDegree_mul _ _).trans <| by simp [MvPolynomial.totalDegree_X]
  · simp only [map_sub, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, e,
      WithLp.linearEquiv_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]

/-- Geometric predicate for an inward-supporting `(d - 1)`-dimensional face `e ⊆ {x | ⟪x, ν⟫ = c}`
of positive Hausdorff measure bounding `K ⊂ {x | ⟪x, ν⟫ < c}`. -/
def IsInwardSupportingFace (K e : Set (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d))
    (c : ℝ) : Prop :=
  IsOpen K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧ ‖ν‖ = 1 ∧
    e ⊆ {x | ⟪x, ν⟫_ℝ = c} ∧ IsClosed e ∧ Bornology.IsBounded e ∧ Convex ℝ e ∧
    0 < μHE[d - 1] e ∧ ∀ x ∈ K, ⟪x, ν⟫_ℝ < c

theorem isInwardSupportingFace_def (K e : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    IsInwardSupportingFace K e ν c =
      (IsOpen K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧ ‖ν‖ = 1 ∧
        e ⊆ {x | ⟪x, ν⟫_ℝ = c} ∧ IsClosed e ∧ Bornology.IsBounded e ∧ Convex ℝ e ∧
        0 < μHE[d - 1] e ∧ ∀ x ∈ K, ⟪x, ν⟫_ℝ < c) := rfl

@[simp, grind =] theorem isInwardSupportingFace_iff {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} :
    IsInwardSupportingFace K e ν c ↔
      IsOpen K ∧ K.Nonempty ∧ Bornology.IsBounded K ∧ ‖ν‖ = 1 ∧
        e ⊆ {x | ⟪x, ν⟫_ℝ = c} ∧ IsClosed e ∧ Bornology.IsBounded e ∧ Convex ℝ e ∧
        0 < μHE[d - 1] e ∧ ∀ x ∈ K, ⟪x, ν⟫_ℝ < c := Iff.rfl

namespace IsInwardSupportingFace
variable {K e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ}
theorem isOpen (h : IsInwardSupportingFace K e ν c) : IsOpen K := h.1

theorem nonempty (h : IsInwardSupportingFace K e ν c) : K.Nonempty := h.2.1

theorem isBounded_cell (h : IsInwardSupportingFace K e ν c) : Bornology.IsBounded K := h.2.2.1

theorem norm_unit (h : IsInwardSupportingFace K e ν c) : ‖ν‖ = 1 := h.2.2.2.1

theorem subset_hyperplane (h : IsInwardSupportingFace K e ν c) : e ⊆ {x | ⟪x, ν⟫_ℝ = c} :=
  h.2.2.2.2.1

theorem isClosed_face (h : IsInwardSupportingFace K e ν c) : IsClosed e := h.2.2.2.2.2.1

theorem isBounded_face (h : IsInwardSupportingFace K e ν c) : Bornology.IsBounded e :=
  h.2.2.2.2.2.2.1

theorem convex_face (h : IsInwardSupportingFace K e ν c) : Convex ℝ e := h.2.2.2.2.2.2.2.1

theorem hausdorffMeasure_pos (h : IsInwardSupportingFace K e ν c) : 0 < μHE[d - 1] e :=
  h.2.2.2.2.2.2.2.2.1

theorem inner_lt (h : IsInwardSupportingFace K e ν c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ K) : ⟪x, ν⟫_ℝ < c := h.2.2.2.2.2.2.2.2.2 x hx

theorem measurableSet_face (h : IsInwardSupportingFace K e ν c) : MeasurableSet e :=
  h.isClosed_face.measurableSet

theorem hausdorffMeasure_ne_top (h : IsInwardSupportingFace K e ν c) : μHE[d - 1] e ≠ ⊤ :=
  hyperplane_hausdorffMeasure_ne_top_of_isBounded h.norm_unit h.subset_hyperplane h.isBounded_face

/-- The open cell `K` bundled as an element of `TopologicalSpace.Opens`. -/
abbrev opens (h : IsInwardSupportingFace K e ν c) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨K, h.isOpen⟩

theorem dim_pos (h : IsInwardSupportingFace K e ν c) : 0 < d := dim_pos_of_unit h.norm_unit
end IsInwardSupportingFace

private def mulSignedDistLM (ν : EuclideanSpace ℝ (Fin d)) (c : ℝ) (k : ℕ) :
    polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ]
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k where
  toFun q := ⟨fun x ↦ (c - ⟪x, ν⟫_ℝ) * q.1 x,
    mul_mem_polyFunSubmodule_of_mem_one_of_mem_pred (signedDist_mem_polyFunSubmodule ν c) q.2⟩
  map_add' q₁ q₂ := Subtype.ext (funext fun x ↦ by simp [mul_add])
  map_smul' r q := Subtype.ext (funext fun x ↦ by simp [smul_eq_mul]; ring)

private def upwindPredToCell {K e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ) :
    polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ] Lp ℝ 2 (volume.restrict K) :=
  (polyToCellLp hface.opens hface.isBounded_cell k).comp
    (Submodule.inclusion (polyFunSubmodulePred_le k))

private def upwindSystemMap {K e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ) :
    Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k →ₗ[ℝ]
      (Module.Dual ℝ (polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k) ×
        facePolySubmodule e hface.measurableSet_face hface.isBounded_face
          hface.hausdorffMeasure_ne_top k) where
  toFun p :=
    ({ toFun := fun v ↦ ⟪polyToCellLp hface.opens hface.isBounded_cell k p,
         upwindPredToCell hface k v⟫_ℝ
       map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
       map_smul' := fun r v ↦ by rw [map_smul, real_inner_smul_right]; rfl },
     ⟨polyToFaceLp e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k p, ⟨p, rfl⟩⟩)
  map_add' p₁ p₂ := by ext v <;> simp [map_add, inner_add_left]
  map_smul' r p := by ext v <;> simp [map_smul, real_inner_smul_left]

private def upwindRhsMap {K e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)}
    {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ) :
    (Lp ℝ 2 (volume.restrict K) × Lp ℝ 2 (μHE[d - 1].restrict e)) →ₗ[ℝ]
      (Module.Dual ℝ (polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k) ×
        facePolySubmodule e hface.measurableSet_face hface.isBounded_face
          hface.hausdorffMeasure_ne_top k) where
  toFun pair :=
    ({ toFun := fun v ↦ ⟪pair.1, upwindPredToCell hface k v⟫_ℝ
       map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
       map_smul' := fun r v ↦ by rw [map_smul, real_inner_smul_right]; rfl },
     ⟨projFace e hface.measurableSet_face hface.isBounded_face hface.hausdorffMeasure_ne_top k
        pair.2,
      projFace_mem e hface.measurableSet_face hface.isBounded_face hface.hausdorffMeasure_ne_top k
        pair.2⟩)
  map_add' _ _ := by ext v <;> simp [inner_add_left, map_add]
  map_smul' _ _ := by ext v <;> simp [real_inner_smul_left, map_smul]

private lemma upwindSystemMap_bijective {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ) :
    Function.Bijective (upwindSystemMap hface k) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P := Module.polyFunSubmodule E k; let Ppred := polyFunSubmodulePred E k
  let faceMap := polyToFaceLp e hface.measurableSet_face hface.isBounded_face
    hface.hausdorffMeasure_ne_top k
  have hmul_inj : Function.Injective (mulSignedDistLM ν c k) := fun q₁ q₂ h ↦ by
    have hdiff : ∀ x ∈ K, (q₁.1 - q₂.1) x = 0 := fun x hx ↦ by
      have hx_eq : (c - ⟪x, ν⟫_ℝ) * (q₁.1 x - q₂.1 x) = 0 := by
        have := congrFun (congrArg Subtype.val h) x; dsimp [mulSignedDistLM] at this; linarith
      exact (mul_eq_zero.mp hx_eq).resolve_left (sub_ne_zero.mpr (hface.inner_lt hx).ne')
    exact Subtype.ext <| sub_eq_zero.mp <| polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [hface.isOpen.interior_eq]; exact hface.nonempty)
      (polyFunSubmodulePred_le k (q₁ - q₂).2) hdiff
  have hker_eq : LinearMap.ker faceMap = LinearMap.range (mulSignedDistLM ν c k) := by
    ext p
    rw [LinearMap.mem_ker, polyToFaceLp_eq_zero_iff_eq_zero_on_hyperplane hface.norm_unit
      hface.subset_hyperplane hface.measurableSet_face hface.isBounded_face hface.convex_face
      hface.hausdorffMeasure_pos hface.hausdorffMeasure_ne_top p,
      eq_zero_on_hyperplane_iff_exists_mul_signedDist hface.norm_unit c k p.2, LinearMap.mem_range]
    exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨⟨q, hq⟩, Subtype.ext (funext fun x ↦ (hp x).symm)⟩,
      fun ⟨q, hq⟩ ↦ ⟨q.1, q.2, fun x ↦ by rw [← hq]; rfl⟩⟩
  have hdim_eq : Module.finrank ℝ P = Module.finrank ℝ (Module.Dual ℝ Ppred ×
      facePolySubmodule e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k) := by
    have h1 := faceMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ (facePolySubmodule e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k) + Module.finrank ℝ faceMap.ker = Module.finrank ℝ P at h1
    rw [hker_eq, LinearMap.finrank_range_of_inj hmul_inj] at h1
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, add_comm, h1]
  have hinj : Function.Injective (upwindSystemMap hface k) := by
    rw [injective_iff_map_eq_zero]; intro p hp
    have hp_ker : p ∈ LinearMap.range (mulSignedDistLM ν c k) := by
      rw [← hker_eq, LinearMap.mem_ker]; exact congrArg Subtype.val (Prod.ext_iff.mp hp).2
    obtain ⟨q, rfl⟩ := hp_ker
    have hq_int : ∫ x in K, (c - ⟪x, ν⟫_ℝ) * (q.1 x) ^ 2 = 0 := by
      have h0 := congrArg (fun f : Module.Dual ℝ Ppred ↦ f q) (Prod.ext_iff.mp hp).1
      dsimp [upwindSystemMap, upwindPredToCell] at h0
      let qSub : P := ⟨q.1, polyFunSubmodulePred_le k q.2⟩
      have hint := l2_inner_eq_setIntegral_mul (polyToCellLp hface.opens hface.isBounded_cell k
        (mulSignedDistLM ν c k q)) (polyToCellLp hface.opens hface.isBounded_cell k qSub)
        (coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k qSub)
      have hcon : (fun x ↦ (polyToCellLp hface.opens hface.isBounded_cell k
          (mulSignedDistLM ν c k q) : E → ℝ) x * q.1 x) =ᵐ[volume.restrict K]
          fun x ↦ (c - ⟪x, ν⟫_ℝ) * (q.1 x) ^ 2 := by
        filter_upwards [coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k
          (mulSignedDistLM ν c k q)] with x hx
        dsimp [mulSignedDistLM] at hx ⊢; rw [hx]; ring
      rw [← integral_congr_ae hcon]; exact hint.symm.trans h0
    have hcont_prod : Continuous (fun x ↦ (c - ⟪x, ν⟫_ℝ) * (q.1 x) ^ 2) :=
      (continuous_const.sub (continuous_id.inner continuous_const)).mul
        ((contDiff_of_mem_polyFunSubmodule (polyFunSubmodulePred_le k q.2)).continuous.pow 2)
    have hint_prod : IntegrableOn (fun x ↦ (c - ⟪x, ν⟫_ℝ) * (q.1 x) ^ 2) K volume :=
      (hcont_prod.continuousOn.integrableOn_compact (μ := volume)
        hface.isBounded_cell.isCompact_closure).mono_set subset_closure
    have hq_zero : ∀ x ∈ K, q.1 x = 0 := fun x hx ↦ sq_eq_zero_iff.mp <|
      (mul_eq_zero.mp (continuous_eq_zero_on_open_of_nonneg_integral_eq_zero hface.isOpen
        hcont_prod.continuousOn
        (fun y hy ↦ mul_nonneg (sub_nonneg.mpr (hface.inner_lt hy).le) (sq_nonneg _))
        hint_prod hq_int x hx)).resolve_left (sub_ne_zero.mpr (hface.inner_lt hx).ne')
    have hq0 : q = 0 := Subtype.ext <| polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rw [hface.isOpen.interior_eq]; exact hface.nonempty)
      (polyFunSubmodulePred_le k q.2) hq_zero
    rw [hq0, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj⟩

private lemma upwindSystemMap_eq_upwindRhsMap_iff {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict K)) (u_e : Lp ℝ 2 (μHE[d - 1].restrict e))
    (p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ((∀ v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k,
        ∫ x in K, (u x - p.1 x) * v x = 0) ∧
      (∀ w ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        ∫ y in e, (u_e y - p.1 y) * w y ∂μHE[d - 1] = 0)) ↔
      upwindSystemMap hface k p = upwindRhsMap hface k (u, u_e) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hint_cell : ∀ (v : polyFunSubmodulePred E k),
      (∫ x in K, (u x - p.1 x) * v.1 x = 0) ↔
        ⟪polyToCellLp hface.opens hface.isBounded_cell k p, upwindPredToCell hface k v⟫_ℝ =
          ⟪u, upwindPredToCell hface k v⟫_ℝ := fun v ↦ by
    let vSub : Module.polyFunSubmodule E k := ⟨v.1, polyFunSubmodulePred_le k v.2⟩
    let hvL := polyToCellLp hface.opens hface.isBounded_cell k vSub
    let hpL := polyToCellLp hface.opens hface.isBounded_cell k p
    have hae_v := coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k vSub
    have hae_p := coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k p
    have hint_u : IntegrableOn (fun x ↦ u x * v.1 x) K volume :=
      integrableOn_mul_of_memLp u hvL hae_v
    have hint_p : IntegrableOn (fun x ↦ p.1 x * v.1 x) K volume :=
      (integrableOn_mul_of_memLp hpL hvL hae_v).congr
        (hae_p.mono fun x hx ↦ by change (hpL : E → ℝ) x * v.1 x = _; rw [hx])
    have hp_inn : ⟪hpL, hvL⟫_ℝ = ∫ x in K, p.1 x * v.1 x := by
      rw [l2_inner_eq_setIntegral_mul hpL hvL hae_v]
      exact integral_congr_ae (hae_p.mono fun x hx ↦ by
        change (hpL : E → ℝ) x * v.1 x = _; rw [hx])
    have hu_inn : ⟪u, hvL⟫_ℝ = ∫ x in K, u x * v.1 x := l2_inner_eq_setIntegral_mul u hvL hae_v
    change (∫ x in K, (u x - p.1 x) * v.1 x = 0) ↔ ⟪hpL, hvL⟫_ℝ = ⟪u, hvL⟫_ℝ
    simp_rw [sub_mul]; rw [integral_sub hint_u hint_p, sub_eq_zero, hp_inn, hu_inn, eq_comm]
  constructor
  · rintro ⟨hK, hE⟩; dsimp only [upwindSystemMap, upwindRhsMap]
    refine Prod.ext (LinearMap.ext fun v ↦ (hint_cell v).mp (hK v.1 v.2)) (Subtype.ext ?_)
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K := facePolySubmodule e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k)
      (v := polyToFaceLp e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k p) ⟨p, rfl⟩ ?_).symm
    intro z hz; obtain ⟨w, rfl⟩ := hz; rw [inner_polyToFaceLp_eq_setIntegral]
    refine (integral_congr_ae ?_).trans (hE w.1 w.2)
    filter_upwards [Lp.coeFn_sub u_e (polyToFaceLp e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k p), coeFn_polyToFaceLp_ae e hface.measurableSet_face
      hface.isBounded_face hface.hausdorffMeasure_ne_top k p] with y hy1 hy2
    rw [hy1, Pi.sub_apply, hy2]
  · intro heq; constructor
    · intro v hv
      exact (hint_cell ⟨v, hv⟩).mpr (congrArg (fun f : Module.Dual ℝ _ ↦ f ⟨v, hv⟩)
        (Prod.ext_iff.mp heq).1)
    · intro w hw
      have hproj : polyToFaceLp e hface.measurableSet_face hface.isBounded_face
          hface.hausdorffMeasure_ne_top k p =
          projFace e hface.measurableSet_face hface.isBounded_face
            hface.hausdorffMeasure_ne_top k u_e := congrArg Subtype.val (Prod.ext_iff.mp heq).2
      refine (integral_congr_ae ?_).trans (setIntegral_sub_projFace_mul_eq_zero e
        hface.measurableSet_face hface.isBounded_face hface.hausdorffMeasure_ne_top k u_e ⟨w, hw⟩)
      filter_upwards [coeFn_polyToFaceLp_ae e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k p] with y hy; rw [← hy, hproj]

/-- **Existence and uniqueness of the upwind / Radau face-moment projection $P_h^+$**. -/
theorem existsUnique_upwindCellProj {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict K)) (u_e : Lp ℝ 2 (μHE[d - 1].restrict e)) :
    ∃! p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      (∀ v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k,
        ∫ x in K, (u x - p.1 x) * v x = 0) ∧
      (∀ w ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
        ∫ y in e, (u_e y - p.1 y) * w y ∂μHE[d - 1] = 0) := by
  let equivSys :=
    LinearEquiv.ofBijective (upwindSystemMap hface k) (upwindSystemMap_bijective hface k)
  refine ⟨equivSys.symm (upwindRhsMap hface k (u, u_e)),
    (upwindSystemMap_eq_upwindRhsMap_iff hface k u u_e _).mpr
      (equivSys.apply_symm_apply _), fun p hp ↦ equivSys.injective ?_⟩
  exact (equivSys.apply_symm_apply _).symm ▸
    (upwindSystemMap_eq_upwindRhsMap_iff hface k u u_e p).mp hp

/-- The bundled linear **upwind / Radau face-moment projection** $P_h^+$. -/
noncomputable def upwindCellProj {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ) :
    (Lp ℝ 2 (volume.restrict K) × Lp ℝ 2 (μHE[d - 1].restrict e)) →ₗ[ℝ]
      Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k where
  toFun pair := (existsUnique_upwindCellProj hface k pair.1 pair.2).choose
  map_add' pair₁ pair₂ := by
    let p₁ := (existsUnique_upwindCellProj hface k pair₁.1 pair₁.2).choose
    let p₂ := (existsUnique_upwindCellProj hface k pair₂.1 pair₂.2).choose
    have h₁ := (existsUnique_upwindCellProj hface k pair₁.1 pair₁.2).choose_spec.1
    have h₂ := (existsUnique_upwindCellProj hface k pair₂.1 pair₂.2).choose_spec.1
    refine ((existsUnique_upwindCellProj hface k (pair₁.1 + pair₂.1)
      (pair₁.2 + pair₂.2)).choose_spec.2 (p₁ + p₂) ((upwindSystemMap_eq_upwindRhsMap_iff hface k
      (pair₁.1 + pair₂.1) (pair₁.2 + pair₂.2) (p₁ + p₂)).mpr ?_)).symm
    rw [map_add, (upwindSystemMap_eq_upwindRhsMap_iff hface k pair₁.1 pair₁.2 p₁).mp h₁,
      (upwindSystemMap_eq_upwindRhsMap_iff hface k pair₂.1 pair₂.2 p₂).mp h₂, ← map_add]; rfl
  map_smul' r pair := by
    let p₁ := (existsUnique_upwindCellProj hface k pair.1 pair.2).choose
    have h₁ := (existsUnique_upwindCellProj hface k pair.1 pair.2).choose_spec.1
    refine ((existsUnique_upwindCellProj hface k (r • pair.1) (r • pair.2)).choose_spec.2 (r • p₁)
      ((upwindSystemMap_eq_upwindRhsMap_iff hface k
        (r • pair.1) (r • pair.2) (r • p₁)).mpr ?_)).symm
    rw [map_smul, (upwindSystemMap_eq_upwindRhsMap_iff hface k pair.1 pair.2 p₁).mp h₁]
    exact (map_smul (upwindRhsMap hface k) r pair).symm

theorem upwindCellProj_spec_cell {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict K)) (u_e : Lp ℝ 2 (μHE[d - 1].restrict e))
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k) :
    ∫ x in K, (u x - (upwindCellProj hface k (u, u_e)).1 x) * v x = 0 :=
  (existsUnique_upwindCellProj hface k u u_e).choose_spec.1.1 v hv

theorem upwindCellProj_spec_face {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    (u : Lp ℝ 2 (volume.restrict K)) (u_e : Lp ℝ 2 (μHE[d - 1].restrict e))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : w ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    ∫ y in e, (u_e y - (upwindCellProj hface k (u, u_e)).1 y) * w y ∂μHE[d - 1] = 0 :=
  (existsUnique_upwindCellProj hface k u u_e).choose_spec.1.2 w hw

theorem eq_upwindCellProj {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    {u : Lp ℝ 2 (volume.restrict K)} {u_e : Lp ℝ 2 (μHE[d - 1].restrict e)}
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k}
    (hK : ∀ v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k,
      ∫ x in K, (u x - p.1 x) * v x = 0)
    (hE : ∀ w ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k,
      ∫ y in e, (u_e y - p.1 y) * w y ∂μHE[d - 1] = 0) : p = upwindCellProj hface k (u, u_e) :=
  (existsUnique_upwindCellProj hface k u u_e).choose_spec.2 p ⟨hK, hE⟩

/-- Polynomial reproduction of `upwindCellProj`: any ambient polynomial of degree at most `k` is
recovered identically from its cell and face `L^2` restrictions. -/
theorem upwindCellProj_polyToCellLp_polyToFaceLp {K e : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hface : IsInwardSupportingFace K e ν c) (k : ℕ)
    (q : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k) :
    upwindCellProj hface k (polyToCellLp hface.opens hface.isBounded_cell k q,
      polyToFaceLp e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k q) = q := by
  symm; refine eq_upwindCellProj hface k (fun v _ ↦ ?_) (fun w _ ↦ ?_)
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k q] with x hx
    change ((polyToCellLp hface.opens hface.isBounded_cell k q :
      EuclideanSpace ℝ (Fin d) → ℝ) x - q.1 x) * v x = 0
    rw [hx, sub_self, zero_mul]
  · refine integral_eq_zero_of_ae ?_
    filter_upwards [coeFn_polyToFaceLp_ae e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k q] with y hy
    change ((polyToFaceLp e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k q : EuclideanSpace ℝ (Fin d) → ℝ) y - q.1 y) * w y = 0
    rw [hy, sub_self, zero_mul]

private lemma setIntegral_volume_unitBasis (z₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ} (hhK : 0 < h_K)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (fun u ↦ z₀ + h_K • b.repr.symm u) '' s, g x =
      h_K ^ d * ∫ u in s, g (z₀ + h_K • b.repr.symm u) := by
  let s' := b.repr.symm '' s
  have hs' : MeasurableSet s' :=
    b.repr.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hs
  have hF_img : (fun u ↦ z₀ + h_K • b.repr.symm u) '' s = (fun z ↦ z₀ + h_K • z) '' s' := by
    ext x; simp [s', Set.image_image]
  have hrestr : (volume.restrict s).map b.repr.symm = volume.restrict s' := by
    ext t ht
    rw [Measure.map_apply b.repr.symm.continuous.measurable ht,
      Measure.restrict_apply (ht.preimage b.repr.symm.continuous.measurable),
      Measure.restrict_apply ht]
    have hinter : b.repr.symm ⁻¹' t ∩ s = b.repr.symm ⁻¹' (t ∩ s') := by
      ext u; simp [s', b.repr.symm.injective.mem_set_image]
    rw [hinter]
    exact b.measurePreserving_repr_symm.measure_preimage (ht.inter hs').nullMeasurableSet
  rw [hF_img, setIntegral_homothety z₀ hhK hs']; congr 1
  have hm := b.repr.symm.toHomeomorph.measurableEmbedding.integral_map (μ := volume.restrict s)
    (fun y ↦ g (z₀ + h_K • y))
  have hrestr' : (volume.restrict s).map b.repr.symm.toHomeomorph = volume.restrict s' := hrestr
  rw [hrestr'] at hm
  have hB : ∀ x, b.repr.symm.toHomeomorph x = b.repr.symm x := fun _ ↦ rfl
  have hm' : ∫ y in s', g (z₀ + h_K • y) = ∫ x in s, g (z₀ + h_K • b.repr.symm x) := by
    simpa [hB] using hm
  exact hm'

private lemma setIntegral_hausdorff_similarity (z₀ : EuclideanSpace ℝ (Fin d)) {h_K : ℝ}
    (hhK : 0 < h_K) (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d)))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ y in (fun u ↦ z₀ + h_K • U.symm u) '' s, g y ∂μHE[d - 1] =
      h_K ^ (d - 1) * ∫ u in s, g (z₀ + h_K • U.symm u) ∂μHE[d - 1] := by
  open scoped Pointwise in
  let Fh : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    U.symm.toIsometryEquiv.toHomeomorph.trans
      ((Homeomorph.smul (Units.mk0 h_K hhK.ne')).trans (IsometryEquiv.vaddConst z₀).toHomeomorph)
  have hFh : ∀ u, Fh u = z₀ + h_K • U.symm u := fun u ↦ by
    simp [Fh, IsometryEquiv.vaddConst_apply, vadd_eq_add, add_comm]
  have hF_pre : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      Fh ⁻¹' A = U '' (h_K⁻¹ • (IsometryEquiv.vaddConst (-z₀) '' A)) := fun A ↦ by
    ext u; simp only [Set.mem_preimage, hFh, Set.mem_image, Set.mem_smul_set,
      IsometryEquiv.vaddConst_apply, vadd_eq_add]
    constructor
    · intro hu; refine ⟨h_K⁻¹ • (-z₀ + (z₀ + h_K • U.symm u)),
        ⟨-z₀ + (z₀ + h_K • U.symm u), ⟨_, hu, by abel⟩, rfl⟩, ?_⟩
      simp [smul_smul, inv_mul_cancel₀ hhK.ne']
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩; simpa [smul_smul, mul_inv_cancel₀ hhK.ne'] using ha
  have hF_meas : ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      μHE[d - 1] (Fh ⁻¹' A) = ENNReal.ofReal (h_K⁻¹ ^ (d - 1)) * μHE[d - 1] A := fun A ↦ by
    rw [hF_pre A, U.isometry.euclideanHausdorffMeasure_image,
      Measure.euclideanHausdorffMeasure_smul₀ (d - 1) (inv_ne_zero hhK.ne'),
      (IsometryEquiv.vaddConst (-z₀)).isometry.euclideanHausdorffMeasure_image,
      ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
    congr 2; simp [Real.nnNorm_of_nonneg (inv_nonneg.mpr hhK.le)]
  have hmap_restr : (μHE[d - 1].restrict s).map Fh =
      ENNReal.ofReal (h_K⁻¹ ^ (d - 1)) • (μHE[d - 1].restrict (Fh '' s)) := by
    ext t ht
    rw [Measure.map_apply Fh.continuous.measurable ht,
      Measure.restrict_apply (ht.preimage Fh.continuous.measurable), smul_apply, smul_eq_mul,
      Measure.restrict_apply ht]
    have hinter : Fh ⁻¹' t ∩ s = Fh ⁻¹' (t ∩ Fh '' s) := by ext u; simp
    rw [hinter, hF_meas (t ∩ Fh '' s)]
  have hint_map : ∫ u in s, g (Fh u) ∂μHE[d - 1] =
      (h_K⁻¹) ^ (d - 1) * ∫ y in Fh '' s, g y ∂μHE[d - 1] := by
    rw [← Fh.measurableEmbedding.integral_map g, hmap_restr, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hhK.le) _)]
  have hF_eq : (fun u ↦ z₀ + h_K • U.symm u) = Fh := funext fun u ↦ (hFh u).symm
  rw [hF_eq]
  calc ∫ y in Fh '' s, g y ∂μHE[d - 1]
      = h_K ^ (d - 1) * ((h_K⁻¹) ^ (d - 1) * ∫ y in Fh '' s, g y ∂μHE[d - 1]) := by
          rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hhK.ne', one_pow, one_mul]
    _ = h_K ^ (d - 1) * ∫ u in s, g (Fh u) ∂μHE[d - 1] := by rw [hint_map]
    _ = h_K ^ (d - 1) * ∫ u in s, g (z₀ + h_K • U.symm u) ∂μHE[d - 1] := by simp_rw [hFh]

private lemma refTanProj_coe {d : ℕ} (hd : 0 < d) (u : EuclideanSpace ℝ (Fin d)) :
    ((ℝ ∙ EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))ᗮ.orthogonalProjectionOnto u :
        EuclideanSpace ℝ (Fin d)) =
      u - ⟪u, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ •
        EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) := by
  let ν_ref : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hν_ref : ‖ν_ref‖ = 1 := norm_single_one ⟨0, hd⟩
  have hzW : u - ⟪u, ν_ref⟫_ℝ • ν_ref ∈ (ℝ ∙ ν_ref)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν_ref]; ring
  have hperp : u - (u - ⟪u, ν_ref⟫_ℝ • ν_ref) ∈ (ℝ ∙ ν_ref)ᗮᗮ := fun y hy ↦ by
    rw [sub_sub_cancel, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hy,
      mul_zero]
  rw [Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal hzW hperp

private lemma upwind_tan_ref_le {d k : ℕ} (hd : 0 < d) (ρ_f : ℝ)
    {C_W : ℝ} (hCW_pos : 0 < C_W) (hCW : ∀ r : Module.polyFunSubmodule
        (ℝ ∙ EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))ᗮ k,
      ‖polyFunRestrictLM k
          (Metric.closedBall (0 : (ℝ ∙ EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ))ᗮ) 2) r‖ ≤
        C_W * ‖polyToLpLM volume (Metric.ball 0 ρ_f) Metric.isOpen_ball.measurableSet
          Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top.ne k r‖)
    {Khat ehat : Set (EuclideanSpace ℝ (Fin d))} {chat : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
    {h_K : ℝ} (hhK : 0 < h_K) (hKhat_open : IsOpen Khat) (hKhat_sub : Khat ⊆ Metric.closedBall 0 1)
    (hehat_meas : MeasurableSet ehat) (hehat_bdd : Bornology.IsBounded ehat)
    (hehat_fin : μHE[d - 1] ehat ≠ ⊤) (hu₀_norm : ‖u₀‖ ≤ 1)
    (hu₀_hyper : ⟪u₀, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ = chat)
    (hBface_sub : Metric.ball u₀ ρ_f ∩
      {u | ⟪u, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ = chat} ⊆ ehat)
    {phat : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphat_mem : phat ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    {w_e_norm : ℝ} (hw_e_nn : 0 ≤ w_e_norm)
    (hehat_sq_le : h_K ^ (d - 1) * ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] ≤ w_e_norm ^ 2) :
    let ν_ref : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let p_tan : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun u ↦ phat (chat • ν_ref + ((ℝ ∙ ν_ref)ᗮ.orthogonalProjectionOnto u : _))
    p_tan ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k ∧
      Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) ≤
        (C_W * Real.sqrt (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))) *
          (h_K ^ ((1 : ℝ) / 2) * w_e_norm) := by
  let E := EuclideanSpace ℝ (Fin d); let ν_ref : E := EuclideanSpace.single ⟨0, hd⟩ 1
  have hν_ref : ‖ν_ref‖ = 1 := norm_single_one ⟨0, hd⟩
  let W := (ℝ ∙ ν_ref)ᗮ; let π := W.orthogonalProjectionOnto; let ŷ₀ : W := π u₀
  have hŷ₀_norm : ‖ŷ₀‖ ≤ 1 := (Submodule.norm_starProjection_apply_le _ u₀).trans hu₀_norm
  have hu₀_eq : u₀ = chat • ν_ref + (ŷ₀ : E) := by rw [refTanProj_coe hd u₀, hu₀_hyper]; abel
  let r₀ : W → ℝ := fun z ↦ phat (chat • ν_ref + (ŷ₀ : E) + (z : E))
  let A_W : W →ᵃ[ℝ] E := ⟨fun z ↦ chat • ν_ref + (ŷ₀ : E) + (z : E), W.subtype,
    fun a b ↦ by simp only [vadd_eq_add, Submodule.coe_subtype, Submodule.coe_add]; abel⟩
  have hr₀_mem : r₀ ∈ Module.polyFunSubmodule W k :=
    comp_affineMap_mem_polyFunSubmodule hphat_mem A_W
  let p_tan : E → ℝ := fun u ↦ phat (chat • ν_ref + (π u : E))
  have hptan_eq : ∀ u : E, p_tan u = r₀ (π u - ŷ₀) := fun u ↦ by simp [p_tan, r₀, add_assoc]
  have hptan_mem : p_tan ∈ Module.polyFunSubmodule E k := by
    rw [show p_tan = fun u ↦ r₀ (π u - ŷ₀) from funext hptan_eq]
    exact comp_affineMap_mem_polyFunSubmodule hr₀_mem
      ⟨fun u ↦ π u - ŷ₀, π.toLinearMap, fun a b ↦ by simp [vadd_eq_add]; abel⟩
  refine ⟨hptan_mem, ?_⟩
  let T_face := polyToLpLM (volume : Measure W) (Metric.ball 0 ρ_f) Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top.ne k
  let T_sup := polyFunRestrictLM (E := W) k (Metric.closedBall (0 : W) 2)
  have _ : CompactSpace (Metric.closedBall (0 : W) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  have hr₀_ball_le : ∫ z in Metric.ball (0 : W) ρ_f, (r₀ z) ^ 2 ≤
      ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] := by
    have htr : ∫ z in Metric.ball (0 : W) ρ_f, (r₀ z) ^ 2 =
        ∫ y in Metric.ball ŷ₀ ρ_f, (phat (chat • ν_ref + (y : E))) ^ 2 := by
      have heq : (fun z : W ↦ (Metric.ball (0 : W) ρ_f).indicator (fun t ↦ (r₀ t) ^ 2) z) =
          fun z ↦ (Metric.ball ŷ₀ ρ_f).indicator
            (fun y ↦ (phat (chat • ν_ref + (y : E))) ^ 2) (ŷ₀ + z) := by
        ext z; by_cases hz : z ∈ Metric.ball (0 : W) ρ_f
        · have hz' : ŷ₀ + z ∈ Metric.ball ŷ₀ ρ_f := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz
          simp [hz, hz', r₀, add_assoc]
        · have hz' : ŷ₀ + z ∉ Metric.ball ŷ₀ ρ_f := by
            simpa [Metric.mem_ball, dist_eq_norm] using hz
          simp [hz, hz']
      rw [← integral_indicator Metric.isOpen_ball.measurableSet, heq,
        integral_add_left_eq_self _ ŷ₀, integral_indicator Metric.isOpen_ball.measurableSet]
    let S := Metric.ball u₀ ρ_f ∩ {u : E | ⟪u, ν_ref⟫_ℝ = chat}
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const).measurableSet
    have hind_eq : (fun y : W ↦ S.indicator (fun u ↦ (phat u) ^ 2) (chat • ν_ref + (y : E))) =
        (Metric.ball ŷ₀ ρ_f).indicator (fun y ↦ (phat (chat • ν_ref + (y : E))) ^ 2) := by
      ext y
      have hy_hyper : ⟪chat • ν_ref + (y : E), ν_ref⟫_ℝ = chat := by
        simp [inner_add_left, real_inner_smul_left, hν_ref,
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2]
      have hy_ball : chat • ν_ref + (y : E) ∈ Metric.ball u₀ ρ_f ↔ y ∈ Metric.ball ŷ₀ ρ_f := by
        rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, hu₀_eq]
        simp [add_sub_add_left_eq_sub]
      by_cases hy : y ∈ Metric.ball ŷ₀ ρ_f
      · have hyS : chat • ν_ref + (y : E) ∈ S := ⟨hy_ball.mpr hy, hy_hyper⟩
        rw [Set.indicator_of_mem hyS, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (mt (fun (h : _ ∈ S) ↦ hy_ball.mp h.1) hy),
          Set.indicator_of_notMem hy]
    have hhyper : ∫ y in Metric.ball ŷ₀ ρ_f, (phat (chat • ν_ref + (y : E))) ^ 2 =
        ∫ u in S, (phat u) ^ 2 ∂μHE[d - 1] := by
      rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← hind_eq,
        ← TauCeti.setIntegral_setOf_inner_eq hν_ref chat, finrank_euclideanSpace_fin,
        setIntegral_indicator hS_meas, Set.inter_eq_right.mpr Set.inter_subset_right]
    rw [htr, hhyper]
    exact setIntegral_mono_set
      (memLp_of_mem_polyFunSubmodule hehat_meas hehat_bdd hehat_fin hphat_mem).integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hBface_sub, measure_empty]))
  have hpt_tan : ∀ u ∈ Khat, (p_tan u) ^ 2 ≤ (C_W * ‖T_face ⟨r₀, hr₀_mem⟩‖) ^ 2 := fun u hu ↦ by
    have hmem : π u - ŷ₀ ∈ Metric.closedBall (0 : W) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hKhat_sub hu
      calc ‖π u - ŷ₀‖ ≤ ‖π u‖ + ‖ŷ₀‖ := norm_sub_le _ _
        _ ≤ ‖u‖ + 1 := add_le_add (Submodule.norm_starProjection_apply_le _ u) hŷ₀_norm
        _ ≤ 2 := by linarith
    have hle : |p_tan u| ≤ C_W * ‖T_face ⟨r₀, hr₀_mem⟩‖ := by
      rw [hptan_eq u]; exact (ContinuousMap.norm_coe_le_norm (T_sup ⟨r₀, hr₀_mem⟩)
        ⟨π u - ŷ₀, hmem⟩).trans (hCW ⟨r₀, hr₀_mem⟩)
    exact sq_le_sq.mpr (hle.trans (le_abs_self _))
  have hKhat_bdd : Bornology.IsBounded Khat := Metric.isBounded_closedBall.subset hKhat_sub
  have hint_ptan := (memLp_of_mem_polyFunSubmodule (μ := volume) hKhat_open.measurableSet hKhat_bdd
    (hKhat_bdd.measure_lt_top (μ := volume)).ne hptan_mem).integrable_sq
  have hKhat_le_V1 : volume.real Khat ≤ volume.real (Metric.closedBall (0 : E) 1) :=
    measureReal_mono hKhat_sub (isCompact_closedBall 0 1).measure_lt_top.ne
  have hTface_sq : ‖T_face ⟨r₀, hr₀_mem⟩‖ ^ 2 = ∫ z in Metric.ball (0 : W) ρ_f, (r₀ z) ^ 2 :=
    l2_norm_sq_eq_setIntegral_sq _ (coeFn_polyToLpLM_ae _ _ _ _ _ _ _)
  have hKhat_tan : ∫ u in Khat, (p_tan u) ^ 2 ≤
      volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2 *
        ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] := by
    calc ∫ u in Khat, (p_tan u) ^ 2
        ≤ ∫ _ in Khat, (C_W * ‖T_face ⟨r₀, hr₀_mem⟩‖) ^ 2 :=
          setIntegral_mono_on hint_ptan
            (integrableOn_const (hKhat_bdd.measure_lt_top (μ := volume)).ne)
            hKhat_open.measurableSet hpt_tan
      _ = volume.real Khat * (C_W * ‖T_face ⟨r₀, hr₀_mem⟩‖) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real (Metric.closedBall (0 : E) 1) * (C_W * ‖T_face ⟨r₀, hr₀_mem⟩‖) ^ 2 :=
          mul_le_mul_of_nonneg_right hKhat_le_V1 (sq_nonneg _)
      _ = volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2 *
            ∫ z in Metric.ball (0 : W) ρ_f, (r₀ z) ^ 2 := by rw [mul_pow, hTface_sq]; ring
      _ ≤ volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2 *
            ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_left hr₀_ball_le (by positivity)
  have hpow_d : h_K ^ d = h_K * h_K ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
  have hmul_tan : h_K ^ d * ∫ u in Khat, (p_tan u) ^ 2 ≤
      (C_W * Real.sqrt (volume.real (Metric.closedBall (0 : E) 1)) *
        (h_K ^ ((1 : ℝ) / 2) * w_e_norm)) ^ 2 := by
    calc h_K ^ d * ∫ u in Khat, (p_tan u) ^ 2
        ≤ h_K ^ d * (volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2 *
            ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hKhat_tan (pow_nonneg hhK.le d)
      _ = (volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2) * h_K *
            (h_K ^ (d - 1) * ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1]) := by rw [hpow_d]; ring
      _ ≤ (volume.real (Metric.closedBall (0 : E) 1) * C_W ^ 2) * h_K * w_e_norm ^ 2 :=
          mul_le_mul_of_nonneg_left hehat_sq_le (by positivity)
      _ = (C_W * Real.sqrt (volume.real (Metric.closedBall (0 : E) 1)) *
            (h_K ^ ((1 : ℝ) / 2) * w_e_norm)) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt measureReal_nonneg, ← Real.sqrt_eq_rpow,
            Real.sq_sqrt hhK.le]; ring
  rw [← Real.sqrt_mul (pow_nonneg hhK.le d)]
  exact (Real.sqrt_le_sqrt hmul_tan).trans_eq (Real.sqrt_sq (by positivity))

private lemma upwind_norm_ref_le {d k : ℕ} (hd : 0 < d) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀)
    {C_q : ℝ} (hCq_pos : 0 < C_q)
    (hCq : ∀ q : polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k,
      ‖polyToCellLp ⟨Metric.ball 0 2, Metric.isOpen_ball⟩ Metric.isBounded_ball k
          ⟨q.1, polyFunSubmodulePred_le k q.2⟩‖ ≤
        C_q * ‖polyToCellLp ⟨Metric.ball 0 (ρ₀ / 4), Metric.isOpen_ball⟩ Metric.isBounded_ball k
          ⟨q.1, polyFunSubmodulePred_le k q.2⟩‖)
    {Khat : Set (EuclideanSpace ℝ (Fin d))} {chat h_K : ℝ} (hhK : 0 < h_K)
    (hKhat_open : IsOpen Khat) (hBnorm_Khat : Metric.ball 0 (ρ₀ / 4) ⊆ Khat)
    (hKhat_sub : Khat ⊆ Metric.closedBall 0 1) (hchat_lo : ρ₀ / 2 ≤ chat) (hchat_le : chat ≤ 1)
    (hKhat_lt : ∀ u ∈ Khat, ⟪u, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ < chat)
    {phat p_tan p_norm : EuclideanSpace ℝ (Fin d) → ℝ}
    (hphat_mem : phat ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    (hptan_mem : p_tan ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) k)
    (hpnorm_eq : ∀ u, p_norm u = phat u - p_tan u) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq_mem : q ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) k)
    (hq_eq : ∀ u, p_norm u = (chat - ⟪u, EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)⟫_ℝ) * q u)
    {w_norm tan_bound : ℝ} (hw_nn : 0 ≤ w_norm) (htan_nn : 0 ≤ tan_bound)
    (htan_L2 : Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) ≤ tan_bound)
    (hcell_q : h_K ^ d * ∫ u in Khat, phat u * q u ≤
      w_norm * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2))) :
    Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_norm u) ^ 2) ≤
      (8 * C_q ^ 2 / ρ₀) * (w_norm + tan_bound) := by
  let E := EuclideanSpace ℝ (Fin d); let ν_ref : E := EuclideanSpace.single ⟨0, hd⟩ 1
  have hν_ref : ‖ν_ref‖ = 1 := norm_single_one ⟨0, hd⟩
  let Bnorm : Opens E := ⟨Metric.ball 0 (ρ₀ / 4), Metric.isOpen_ball⟩
  let Bbig : Opens E := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  have hKhat_bdd : Bornology.IsBounded Khat := Metric.isBounded_closedBall.subset hKhat_sub
  have hKhat_Bbig : Khat ⊆ (Bbig : Set E) := hKhat_sub.trans fun u hu ↦ by
    dsimp [Bbig]; rw [Metric.mem_closedBall, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hint_Khat_q : IntegrableOn (fun u ↦ (q u) ^ 2) Khat volume :=
    (memLp_of_mem_polyFunSubmodule (μ := volume) hKhat_open.measurableSet hKhat_bdd
      (hKhat_bdd.measure_lt_top (μ := volume)).ne (polyFunSubmodulePred_le k hq_mem)).integrable_sq
  have hq_Khat_le : ∫ u in Khat, (q u) ^ 2 ≤ C_q ^ 2 * ∫ u in Bnorm, (q u) ^ 2 := by
    let qSub : Module.polyFunSubmodule E k := ⟨q, polyFunSubmodulePred_le k hq_mem⟩
    have hsq : ‖polyToCellLp Bbig Metric.isBounded_ball k qSub‖ ^ 2 ≤
        (C_q * ‖polyToCellLp Bnorm Metric.isBounded_ball k qSub‖) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (norm_nonneg _) (hCq ⟨q, hq_mem⟩)
    calc ∫ u in Khat, (q u) ^ 2
        ≤ ∫ u in Bbig, (q u) ^ 2 := setIntegral_mono_set
          ((memLp_of_mem_polyFunSubmodule Bbig.isOpen.measurableSet Metric.isBounded_ball
            Metric.isBounded_ball.measure_lt_top.ne qSub.2).integrable_sq)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hKhat_Bbig, measure_empty]))
      _ = ‖polyToCellLp Bbig Metric.isBounded_ball k qSub‖ ^ 2 :=
          (norm_sq_polyToCellLp Bbig Metric.isBounded_ball k qSub).symm
      _ ≤ (C_q * ‖polyToCellLp Bnorm Metric.isBounded_ball k qSub‖) ^ 2 := hsq
      _ = C_q ^ 2 * ∫ u in Bnorm, (q u) ^ 2 := by
          rw [mul_pow, norm_sq_polyToCellLp Bnorm Metric.isBounded_ball k qSub]
  have hq_coer : (ρ₀ / 4) * ∫ u in Bnorm, (q u) ^ 2 ≤
      ∫ u in Khat, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 := by
    have hcont : Continuous (fun u ↦ (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2) :=
      (continuous_const.sub (continuous_id.inner continuous_const)).mul
        ((contDiff_of_mem_polyFunSubmodule (polyFunSubmodulePred_le k hq_mem)).continuous.pow 2)
    have hint_prod := (hcont.continuousOn.integrableOn_compact (μ := volume)
      hKhat_bdd.isCompact_closure).mono_set subset_closure
    have h1 : (ρ₀ / 4) * ∫ u in Bnorm, (q u) ^ 2 ≤
        ∫ u in Bnorm, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on ((hint_Khat_q.mono_set hBnorm_Khat).const_mul _)
        (hint_prod.mono_set hBnorm_Khat) Bnorm.isOpen.measurableSet fun u hu ↦ ?_
      have hu' : ‖u‖ < ρ₀ / 4 := by simpa [Bnorm, Metric.mem_ball, dist_zero_right] using hu
      have hle : ⟪u, ν_ref⟫_ℝ ≤ ρ₀ / 4 :=
        (real_inner_le_norm u ν_ref).trans (by rw [hν_ref, mul_one]; exact hu'.le)
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    exact h1.trans (setIntegral_mono_set hint_prod ((ae_restrict_iff' hKhat_open.measurableSet).mpr
      (Filter.Eventually.of_forall fun u hu ↦ mul_nonneg (sub_nonneg.mpr (hKhat_lt u hu).le)
        (sq_nonneg _)))
      (ae_subset.mpr (by dsimp [Bnorm]; rw [Set.sdiff_eq_empty.mpr hBnorm_Khat, measure_empty])))
  have htan_cs : |∫ u in Khat, p_tan u * q u| ≤
      Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) * Real.sqrt (∫ u in Khat, (q u) ^ 2) := by
    have hcs := abs_real_inner_le_norm
      (polyToCellLp ⟨Khat, hKhat_open⟩ hKhat_bdd k ⟨p_tan, hptan_mem⟩)
      (polyToCellLp ⟨Khat, hKhat_open⟩ hKhat_bdd k ⟨q, polyFunSubmodulePred_le k hq_mem⟩)
    rw [inner_polyToCellLp_eq_setIntegral, norm_polyToCellLp, norm_polyToCellLp] at hcs
    refine le_trans (le_of_eq ?_) hcs
    congr 1; refine integral_congr_ae ?_
    filter_upwards [coeFn_polyToCellLp_ae ⟨Khat, hKhat_open⟩ hKhat_bdd k ⟨p_tan, hptan_mem⟩]
      with u hu; rw [hu]
  have hsplit_q : ∫ u in Khat, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 =
      (∫ u in Khat, phat u * q u) - (∫ u in Khat, p_tan u * q u) := by
    have hint1 : Integrable (fun u ↦ phat u * q u) (volume.restrict Khat) :=
      (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet hKhat_bdd
        (hKhat_bdd.measure_lt_top (μ := volume)).ne hphat_mem).integrable_mul
        (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet hKhat_bdd
          (hKhat_bdd.measure_lt_top (μ := volume)).ne (polyFunSubmodulePred_le k hq_mem))
    have hint2 : Integrable (fun u ↦ p_tan u * q u) (volume.restrict Khat) :=
      (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet hKhat_bdd
        (hKhat_bdd.measure_lt_top (μ := volume)).ne hptan_mem).integrable_mul
        (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet hKhat_bdd
          (hKhat_bdd.measure_lt_top (μ := volume)).ne (polyFunSubmodulePred_le k hq_mem))
    rw [← integral_sub hint1 hint2]; congr 1; ext u
    have hq_u := hq_eq u; rw [hpnorm_eq u] at hq_u
    calc (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 = ((chat - ⟪u, ν_ref⟫_ℝ) * q u) * q u := by ring
      _ = (phat u - p_tan u) * q u := by rw [← hq_u]
      _ = phat u * q u - p_tan u * q u := by ring
  have hq_L2_K : Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2) ≤
      (4 * C_q ^ 2 / ρ₀) * (w_norm + tan_bound) := by
    have hhd : h_K ^ d = Real.sqrt (h_K ^ d) * Real.sqrt (h_K ^ d) :=
      (Real.mul_self_sqrt (pow_nonneg hhK.le d)).symm
    have hc1 : (ρ₀ / (4 * C_q ^ 2)) * ∫ u in Khat, (q u) ^ 2 ≤
        ∫ u in Khat, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 := by
      calc (ρ₀ / (4 * C_q ^ 2)) * ∫ u in Khat, (q u) ^ 2
          ≤ (ρ₀ / (4 * C_q ^ 2)) * (C_q ^ 2 * ∫ u in Bnorm, (q u) ^ 2) :=
            mul_le_mul_of_nonneg_left hq_Khat_le (by positivity)
        _ = (ρ₀ / 4) * ∫ u in Bnorm, (q u) ^ 2 := by field_simp [hCq_pos.ne']
        _ ≤ ∫ u in Khat, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 := hq_coer
    have htan_mul : h_K ^ d * |∫ u in Khat, p_tan u * q u| ≤
        tan_bound * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
      calc h_K ^ d * |∫ u in Khat, p_tan u * q u|
          ≤ h_K ^ d * (Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) *
              Real.sqrt (∫ u in Khat, (q u) ^ 2)) :=
            mul_le_mul_of_nonneg_left htan_cs (pow_nonneg hhK.le d)
        _ = (Real.sqrt (h_K ^ d) * Real.sqrt (h_K ^ d)) *
              (Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
            rw [← hhd]
        _ = (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_tan u) ^ 2)) *
              (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by ring
        _ ≤ tan_bound * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) :=
            mul_le_mul_of_nonneg_right htan_L2 (by positivity)
    have hmain : (ρ₀ / (4 * C_q ^ 2)) * (h_K ^ d * ∫ u in Khat, (q u) ^ 2) ≤
        (w_norm + tan_bound) * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
      calc (ρ₀ / (4 * C_q ^ 2)) * (h_K ^ d * ∫ u in Khat, (q u) ^ 2)
          = h_K ^ d * ((ρ₀ / (4 * C_q ^ 2)) * ∫ u in Khat, (q u) ^ 2) := by ring
        _ ≤ h_K ^ d * ∫ u in Khat, (chat - ⟪u, ν_ref⟫_ℝ) * (q u) ^ 2 :=
            mul_le_mul_of_nonneg_left hc1 (pow_nonneg hhK.le d)
        _ = h_K ^ d * (∫ u in Khat, phat u * q u) - h_K ^ d * (∫ u in Khat, p_tan u * q u) := by
            rw [hsplit_q, mul_sub]
        _ ≤ w_norm * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) +
              h_K ^ d * |∫ u in Khat, p_tan u * q u| := by
            have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (∫ u in Khat, p_tan u * q u))
              (pow_nonneg hhK.le d)
            linarith [hcell_q, hneg]
        _ ≤ w_norm * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) +
              tan_bound * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) :=
            add_le_add le_rfl htan_mul
        _ = (w_norm + tan_bound) * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
            ring
    set S := Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)
    have hS_nn : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rcases hS_nn.eq_or_lt with hS0 | hSpos
    · rw [← hS0]; positivity
    · have hS2 : h_K ^ d * ∫ u in Khat, (q u) ^ 2 = S ^ 2 := by
        simp only [S, mul_pow, Real.sq_sqrt (pow_nonneg hhK.le d),
          Real.sq_sqrt (setIntegral_nonneg hKhat_open.measurableSet fun _ _ ↦ sq_nonneg _)]
      rw [hS2] at hmain
      have hdiv : (ρ₀ / (4 * C_q ^ 2)) * S ≤ w_norm + tan_bound :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmain) hSpos
      have hmul : S * ρ₀ ≤ 4 * C_q ^ 2 * (w_norm + tan_bound) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hdiv; linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ₀]; exact hmul
  have hpnorm_mem : p_norm ∈ Module.polyFunSubmodule E k := by
    rw [show p_norm = phat - p_tan from funext hpnorm_eq]
    exact Submodule.sub_mem _ hphat_mem hptan_mem
  have hpt_norm : ∀ u ∈ Khat, (p_norm u) ^ 2 ≤ 4 * (q u) ^ 2 := fun u hu ↦ by
    rw [hq_eq u, mul_pow]
    have hu_norm : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hKhat_sub hu
    have hinner_abs : |⟪u, ν_ref⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm u ν_ref).trans (by rw [hν_ref, mul_one]; exact hu_norm)
    have hdist_bnd : |chat - ⟪u, ν_ref⟫_ℝ| ≤ 2 := abs_le.mpr
      ⟨by linarith [(hKhat_lt u hu).le], by linarith [(abs_le.mp hinner_abs).1, hchat_le]⟩
    have hsq4 : (chat - ⟪u, ν_ref⟫_ℝ) ^ 2 ≤ 4 := by
      have h2 := sq_le_sq.mpr (hdist_bnd.trans_eq (by norm_num : (2 : ℝ) = |(2 : ℝ)|))
      linarith [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
  have hint_pnorm := (memLp_of_mem_polyFunSubmodule hKhat_open.measurableSet hKhat_bdd
    (hKhat_bdd.measure_lt_top (μ := volume)).ne hpnorm_mem).integrable_sq
  have hle : ∫ u in Khat, (p_norm u) ^ 2 ≤ 4 * ∫ u in Khat, (q u) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_pnorm (hint_Khat_q.const_mul 4) hKhat_open.measurableSet hpt_norm
  calc Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_norm u) ^ 2)
      ≤ Real.sqrt (h_K ^ d) * Real.sqrt (4 * ∫ u in Khat, (q u) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)
    _ = 2 * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]; ring
    _ ≤ 2 * ((4 * C_q ^ 2 / ρ₀) * (w_norm + tan_bound)) :=
        mul_le_mul_of_nonneg_left hq_L2_K zero_le_two
    _ = (8 * C_q ^ 2 / ρ₀) * (w_norm + tan_bound) := by ring

/-- **Uniform $L^2$-stability of $P_h^+$**. -/
theorem exists_upwindCellProj_stability_const (d k : ℕ) (hd : 0 < d) (ρ₀ ρ_f : ℝ)
    (hρ₀ : 0 < ρ₀) (hρf : 0 < ρ_f) :
    ∃ C_stab > 0, ∀ (K e : Set (EuclideanSpace ℝ (Fin d))) (ν : EuclideanSpace ℝ (Fin d))
      (c : ℝ) (hface : IsInwardSupportingFace K e ν c) (z₀ y₀ : EuclideanSpace ℝ (Fin d))
      {h_K : ℝ}, 0 < h_K → Metric.ball z₀ (ρ₀ * h_K) ⊆ K → K ⊆ Metric.closedBall z₀ h_K →
      y₀ ∈ e → y₀ ∈ Metric.closedBall z₀ h_K →
      Metric.ball y₀ (ρ_f * h_K) ∩ {x | ⟪x, ν⟫_ℝ = c} ⊆ e →
      ∀ (w : Lp ℝ 2 (volume.restrict K)) (w_e : Lp ℝ 2 (μHE[d - 1].restrict e)),
        ‖polyToCellLp hface.opens hface.isBounded_cell k (upwindCellProj hface k (w, w_e))‖ ≤
          C_stab * (‖w‖ + h_K ^ ((1 : ℝ) / 2) * ‖w_e‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν_ref : E := EuclideanSpace.single ⟨0, hd⟩ 1; let W := (ℝ ∙ ν_ref)ᗮ
  let T_face := polyToLpLM (volume : Measure W) (Metric.ball 0 ρ_f) Metric.isOpen_ball.measurableSet
    Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top.ne k
  have hT_face_inj := polyToLpLM_injective_of_isOpen (μ := (volume : Measure W)) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hρf⟩ Metric.isBounded_ball Metric.isBounded_ball.measure_lt_top.ne k
  have _ : CompactSpace (Metric.closedBall (0 : W) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  let T_sup := polyFunRestrictLM (E := W) k (Metric.closedBall (0 : W) 2)
  obtain ⟨C_W, hCW_pos, hCW⟩ := exists_norm_le_mul_norm_of_injective T_face hT_face_inj T_sup
  have hV₁_pos : 0 < volume.real (Metric.closedBall (0 : E) 1) := ENNReal.toReal_pos
    (lt_of_lt_of_le (Metric.measure_ball_pos volume 0 zero_lt_one)
      (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  let Bnorm : Opens E := ⟨Metric.ball 0 (ρ₀ / 4), Metric.isOpen_ball⟩
  let Bbig : Opens E := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  let T_small := (polyToCellLp Bnorm Metric.isBounded_ball k).comp
    (Submodule.inclusion (polyFunSubmodulePred_le (E := E) k))
  let T_big := (polyToCellLp Bbig Metric.isBounded_ball k).comp
    (Submodule.inclusion (polyFunSubmodulePred_le (E := E) k))
  have hT_small_inj : Function.Injective T_small :=
    (polyToCellLp_injective Bnorm Metric.isBounded_ball k
      ⟨0, Metric.mem_ball_self (by positivity)⟩).comp (Submodule.inclusion_injective _)
  obtain ⟨C_q, hCq_pos, hCq⟩ := exists_norm_le_mul_norm_of_injective T_small hT_small_inj T_big
  let C_norm : ℝ := 8 * C_q ^ 2 / ρ₀
  let C_tan : ℝ := C_W * Real.sqrt (volume.real (Metric.closedBall (0 : E) 1))
  let C_stab : ℝ := max C_norm (C_tan * (1 + C_norm))
  refine ⟨C_stab, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun K e ν c hface z₀ y₀ h_K hhK hball_sub hsub_closed hy₀_e hy₀_closed hface_ball w w_e ↦ ?_⟩
  let b := unitVectorOrthonormalBasis hface.norm_unit; let U := b.repr
  have hU_unit : U ν = ν_ref := unitVectorBasis_repr_unit hface.norm_unit
  let F : E ≃ᵃ[ℝ] E :=
    U.symm.toAffineIsometryEquiv.toAffineEquiv.trans (homothetyAffineEquiv z₀ hhK.ne')
  have hF_apply : ∀ u : E, F u = z₀ + h_K • U.symm u := fun u ↦ by
    simp [F, homothetyAffineEquiv_apply]
  have hF_symm : ∀ x : E, F.symm x = U (h_K⁻¹ • (x - z₀)) := fun x ↦ by
    rw [AffineEquiv.symm_apply_eq, hF_apply]; simp [smul_smul, mul_inv_cancel₀ hhK.ne']
  let Khat : Set E := F ⁻¹' K; let ehat : Set E := F ⁻¹' e
  let chat : ℝ := h_K⁻¹ * (c - ⟪z₀, ν⟫_ℝ); let u₀ : E := F.symm y₀
  have hKhat_open : IsOpen Khat := hface.isOpen.preimage F.toContinuousAffineEquiv.continuous
  have hehat_meas : MeasurableSet ehat :=
    hface.measurableSet_face.preimage F.toContinuousAffineEquiv.continuous.measurable
  have hB_Khat : Metric.ball (0 : E) ρ₀ ⊆ Khat := fun u hu ↦ hball_sub <| by
    rw [Metric.mem_ball, dist_zero_right] at hu
    rw [Metric.mem_ball, dist_eq_norm, hF_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hhK.le, LinearIsometryEquiv.norm_map, mul_comm]
    exact mul_lt_mul_of_pos_right hu hhK
  have hBnorm_Khat : Metric.ball (0 : E) (ρ₀ / 4) ⊆ Khat := fun u hu ↦ hB_Khat <| by
    rw [Metric.mem_ball, dist_zero_right] at hu ⊢; linarith
  have hKhat_sub : Khat ⊆ Metric.closedBall (0 : E) 1 := fun u hu ↦ by
    have hmem : F u ∈ Metric.closedBall z₀ h_K := hsub_closed hu
    rw [Metric.mem_closedBall, dist_eq_norm, hF_apply, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hhK.le, LinearIsometryEquiv.norm_map, mul_comm] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_mul_le_mul_right (by simpa using hmem) hhK
  have hKhat_bdd : Bornology.IsBounded Khat := Metric.isBounded_closedBall.subset hKhat_sub
  have hinner_F : ∀ u : E, ⟪F u, ν⟫_ℝ = ⟪z₀, ν⟫_ℝ + h_K * ⟪u, ν_ref⟫_ℝ := fun u ↦ by
    rw [hF_apply, inner_add_left, real_inner_smul_left, ← hU_unit, ← U.inner_map_map (U.symm u) ν,
      U.apply_symm_apply]
  have hKhat_lt : ∀ u ∈ Khat, ⟪u, ν_ref⟫_ℝ < chat := fun u hu ↦ by
    have hlt := hface.inner_lt hu; rw [hinner_F] at hlt
    calc ⟪u, ν_ref⟫_ℝ = h_K⁻¹ * (h_K * ⟪u, ν_ref⟫_ℝ) := by field_simp [hhK.ne']
      _ < h_K⁻¹ * (c - ⟪z₀, ν⟫_ℝ) := mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hhK)
  have hehat_sub : ehat ⊆ {u : E | ⟪u, ν_ref⟫_ℝ = chat} := fun u hu ↦ by
    have heq := (hface.subset_hyperplane hu).out; rw [hinner_F] at heq
    have h1 : h_K * ⟪u, ν_ref⟫_ℝ = c - ⟪z₀, ν⟫_ℝ := by linarith
    calc ⟪u, ν_ref⟫_ℝ = h_K⁻¹ * (h_K * ⟪u, ν_ref⟫_ℝ) := by field_simp [hhK.ne']
      _ = chat := by rw [h1]
  have hu₀_norm : ‖u₀‖ ≤ 1 := by
    have hmem := hy₀_closed; rw [Metric.mem_closedBall, dist_eq_norm] at hmem
    dsimp only [u₀]; rw [hF_symm, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hhK.le)]
    calc h_K⁻¹ * ‖y₀ - z₀‖ ≤ h_K⁻¹ * h_K := mul_le_mul_of_nonneg_left hmem (inv_nonneg.mpr hhK.le)
      _ = 1 := inv_mul_cancel₀ hhK.ne'
  have hu₀_hyper : ⟪u₀, ν_ref⟫_ℝ = chat := hehat_sub (by simpa [ehat, u₀] using hy₀_e)
  have hchat_lo : ρ₀ / 2 ≤ chat := by
    have hmem : (ρ₀ / 2) • ν_ref ∈ Metric.ball (0 : E) ρ₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_single_one ⟨0, hd⟩, mul_one]; linarith
    have hlt := hKhat_lt _ (hB_Khat hmem)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_single_one ⟨0, hd⟩] at hlt; linarith
  have hchat_le : chat ≤ 1 := by
    rw [← hu₀_hyper]
    exact (real_inner_le_norm u₀ ν_ref).trans
      (by rw [norm_single_one ⟨0, hd⟩, mul_one]; exact hu₀_norm)
  have hBface_sub : Metric.ball u₀ ρ_f ∩ {u : E | ⟪u, ν_ref⟫_ℝ = chat} ⊆ ehat :=
    fun u ⟨hu1, hu2⟩ ↦ hface_ball ⟨by
      rw [Metric.mem_ball, dist_eq_norm, ← F.apply_symm_apply y₀, ← show u₀ = F.symm y₀ from rfl,
        hF_apply, hF_apply, show z₀ + h_K • U.symm u - (z₀ + h_K • U.symm u₀) =
          h_K • U.symm (u - u₀) by simp [smul_sub],
        norm_smul, Real.norm_of_nonneg hhK.le, LinearIsometryEquiv.norm_map, mul_comm]
      exact mul_lt_mul_of_pos_right (by simpa [Metric.mem_ball, dist_eq_norm] using hu1) hhK,
      (hinner_F u).trans (by
        have hkc : h_K * chat = c - ⟪z₀, ν⟫_ℝ := by dsimp only [chat]; field_simp [hhK.ne']
        rw [hu2, hkc]; ring)⟩
  let p := upwindCellProj hface k (w, w_e); let phat : E → ℝ := fun u ↦ p.1 (F u)
  have hphat_mem : phat ∈ Module.polyFunSubmodule E k :=
    comp_affineMap_mem_polyFunSubmodule p.2 F.toAffineMap
  have hehat_bdd : Bornology.IsBounded ehat := by
    obtain ⟨R, hR⟩ := hface.isBounded_face.subset_closedBall z₀
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨h_K⁻¹ * R, fun u hu ↦ ?_⟩
    have hmem := hR hu; rw [Metric.mem_closedBall, dist_eq_norm, hF_apply, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hhK.le, LinearIsometryEquiv.norm_map, mul_comm] at hmem
    rw [Metric.mem_closedBall, dist_zero_right]; exact (le_inv_mul_iff₀' hhK).mpr hmem
  have hehat_fin : μHE[d - 1] ehat ≠ ⊤ :=
    hyperplane_hausdorffMeasure_ne_top_of_isBounded (norm_single_one ⟨0, hd⟩) hehat_sub hehat_bdd
  have hface_p_le : ‖polyToFaceLp e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k p‖ ≤ ‖w_e‖ := by
    let pFace := polyToFaceLp e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k p
    have hinner : ⟪pFace, pFace⟫_ℝ = ⟪w_e, pFace⟫_ℝ := by
      rw [inner_polyToFaceLp_eq_setIntegral, inner_polyToFaceLp_eq_setIntegral]
      have h0 := upwindCellProj_spec_face hface k w w_e p.2
      have hpL := coeFn_polyToFaceLp_ae e hface.measurableSet_face hface.isBounded_face
        hface.hausdorffMeasure_ne_top k p
      have hint_w := integrableOn_mul_of_memLp w_e pFace hpL
      have hint_p := (integrableOn_mul_of_memLp pFace pFace hpL).congr
        (hpL.mono fun y hy ↦ by change (pFace : E → ℝ) y * p.1 y = _; rw [hy])
      simp_rw [sub_mul] at h0; rw [integral_sub hint_w hint_p, sub_eq_zero] at h0
      have h1 : ∫ y in e, (pFace : E → ℝ) y * p.1 y ∂μHE[d - 1] =
          ∫ y in e, p.1 y * p.1 y ∂μHE[d - 1] :=
        integral_congr_ae (hpL.mono fun y hy ↦ by change (pFace : E → ℝ) y * p.1 y = _; rw [hy])
      rw [h1, ← h0]
    rw [real_inner_self_eq_norm_sq] at hinner
    have hcs := hinner.le.trans (real_inner_le_norm w_e pFace)
    rcases (norm_nonneg pFace).eq_or_lt with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_right (by simpa [sq] using hcs) hpos
  have hehat_sq_le : h_K ^ (d - 1) * ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] ≤ ‖w_e‖ ^ 2 := by
    have hsim := setIntegral_hausdorff_similarity z₀ hhK U ehat (fun y ↦ (p.1 y) ^ 2)
    have hFe : (fun u ↦ z₀ + h_K • U.symm u) '' ehat = e := by
      have heq : (fun u ↦ z₀ + h_K • U.symm u) = F := funext fun u ↦ (hF_apply u).symm
      rw [heq]; exact F.image_preimage e
    rw [hFe] at hsim
    have hsim' : ∫ y in e, (p.1 y) ^ 2 ∂μHE[d - 1] =
        h_K ^ (d - 1) * ∫ u in ehat, (phat u) ^ 2 ∂μHE[d - 1] := by
      rw [hsim]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [phat]; rw [hF_apply]
    rw [← hsim', ← norm_sq_polyToFaceLp e hface.measurableSet_face hface.isBounded_face
      hface.hausdorffMeasure_ne_top k p, sq, sq]
    exact mul_self_le_mul_self (norm_nonneg _) hface_p_le
  obtain ⟨hptan_mem, hptan_L2⟩ := upwind_tan_ref_le hd ρ_f hCW_pos hCW hhK hKhat_open
    hKhat_sub hehat_meas hehat_bdd hehat_fin hu₀_norm hu₀_hyper hBface_sub hphat_mem
    (norm_nonneg w_e) hehat_sq_le
  let π := W.orthogonalProjectionOnto
  let p_tan : E → ℝ := fun u ↦ phat (chat • ν_ref + (π u : E))
  let p_norm : E → ℝ := fun u ↦ phat u - p_tan u
  have hpnorm_mem : p_norm ∈ Module.polyFunSubmodule E k :=
    Submodule.sub_mem _ hphat_mem hptan_mem
  have hpnorm_vanish : ∀ u ∈ {u : E | ⟪u, ν_ref⟫_ℝ = chat}, p_norm u = 0 := fun u hu ↦ by
    have hcu : chat • ν_ref + (π u : E) = u := by rw [refTanProj_coe hd u, hu.out]; abel
    dsimp only [p_norm, p_tan]; rw [hcu, sub_self]
  obtain ⟨q, hq_mem, hq_eq⟩ :=
    (eq_zero_on_hyperplane_iff_exists_mul_signedDist (norm_single_one ⟨0, hd⟩) chat k
      hpnorm_mem).mp hpnorm_vanish
  let v : E → ℝ := fun x ↦ q (F.symm x)
  have hv_mem : v ∈ polyFunSubmodulePred E k :=
    comp_affineMap_mem_polyFunSubmodulePred hq_mem F.symm.toAffineMap
  have hv_eq : ∀ u : E, v (F u) = q u := fun u ↦ by dsimp [v]; rw [F.symm_apply_apply]
  have hFK : (fun u ↦ z₀ + h_K • U.symm u) '' Khat = K := by
    have heq : (fun u ↦ z₀ + h_K • U.symm u) = F := funext fun u ↦ (hF_apply u).symm
    rw [heq]; exact F.image_preimage K
  have hcell_q : h_K ^ d * ∫ u in Khat, phat u * q u ≤
      ‖w‖ * (Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (q u) ^ 2)) := by
    have h0 := upwindCellProj_spec_cell hface k w w_e hv_mem
    have hsim := setIntegral_volume_unitBasis z₀ hhK b hKhat_open.measurableSet
      (fun x ↦ p.1 x * v x)
    have hFK' : (fun u ↦ z₀ + h_K • b.repr.symm u) '' Khat = K := hFK
    rw [hFK'] at hsim
    have hsim' : h_K ^ d * ∫ u in Khat, phat u * q u = ∫ x in K, p.1 x * v x := by
      rw [hsim]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only [phat]; rw [← hF_apply u, hv_eq u]
    let vSub : Module.polyFunSubmodule E k := ⟨v, polyFunSubmodulePred_le k hv_mem⟩
    let hvL := polyToCellLp hface.opens hface.isBounded_cell k vSub
    let hpL := polyToCellLp hface.opens hface.isBounded_cell k p
    have hae_v := coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k vSub
    have hae_p := coeFn_polyToCellLp_ae hface.opens hface.isBounded_cell k p
    have hint_w := integrableOn_mul_of_memLp w hvL hae_v
    have hint_p := (integrableOn_mul_of_memLp hpL hvL hae_v).congr
      (hae_p.mono fun x hx ↦ by change (hpL : E → ℝ) x * v x = _; rw [hx])
    simp_rw [sub_mul] at h0; rw [integral_sub hint_w hint_p, sub_eq_zero] at h0
    rw [hsim', ← h0]; change ∫ x in ↑hface.opens, w x * vSub.1 x ≤ _
    rw [← inner_polyToCellLp_eq_setIntegral hface.opens hface.isBounded_cell k w vSub]
    have hsimV := setIntegral_volume_unitBasis z₀ hhK b hKhat_open.measurableSet (fun x ↦ (v x) ^ 2)
    rw [hFK'] at hsimV
    have hsimV' : ∫ x in K, (v x) ^ 2 = h_K ^ d * ∫ u in Khat, (q u) ^ 2 := by
      rw [hsimV]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change v (z₀ + h_K • U.symm u) ^ 2 = q u ^ 2; rw [← hF_apply u, hv_eq u]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_polyToCellLp]; change ‖w‖ * Real.sqrt (∫ x in K, (v x) ^ 2) = _
    rw [hsimV', Real.sqrt_mul (pow_nonneg hhK.le d)]
  have hpnorm_L2 := upwind_norm_ref_le hd ρ₀ hρ₀ hCq_pos hCq hhK hKhat_open hBnorm_Khat hKhat_sub
    hchat_lo hchat_le hKhat_lt hphat_mem hptan_mem (fun _ ↦ rfl) hq_mem hq_eq
    (norm_nonneg w) (by positivity) hptan_L2 hcell_q
  have hphat_tri : Real.sqrt (∫ u in Khat, (phat u) ^ 2) ≤
      Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) + Real.sqrt (∫ u in Khat, (p_norm u) ^ 2) := by
    let Kh : Opens E := ⟨Khat, hKhat_open⟩
    have hadd : polyToCellLp Kh hKhat_bdd k ⟨phat, hphat_mem⟩ =
        polyToCellLp Kh hKhat_bdd k ⟨p_tan, hptan_mem⟩ +
          polyToCellLp Kh hKhat_bdd k ⟨p_norm, hpnorm_mem⟩ := by
      rw [← map_add]; congr 1; apply Subtype.ext; ext u; simp [p_norm]
    have htri := norm_add_le (polyToCellLp Kh hKhat_bdd k ⟨p_tan, hptan_mem⟩)
      (polyToCellLp Kh hKhat_bdd k ⟨p_norm, hpnorm_mem⟩)
    rwa [← hadd, norm_polyToCellLp, norm_polyToCellLp, norm_polyToCellLp] at htri
  have hV_p : ‖polyToCellLp hface.opens hface.isBounded_cell k p‖ =
      Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (phat u) ^ 2) := by
    have hsim := setIntegral_volume_unitBasis z₀ hhK b hKhat_open.measurableSet
      (fun x ↦ (p.1 x) ^ 2)
    have hFK' : (fun u ↦ z₀ + h_K • b.repr.symm u) '' Khat = K := hFK
    rw [hFK'] at hsim
    have hsim' : ∫ x in K, (p.1 x) ^ 2 = h_K ^ d * ∫ u in Khat, (phat u) ^ 2 := by
      rw [hsim]; congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      change p.1 (z₀ + h_K • U.symm u) ^ 2 = phat u ^ 2; dsimp only [phat]; rw [← hF_apply u]
    rw [norm_polyToCellLp]; change Real.sqrt (∫ x in K, (p.1 x) ^ 2) = _
    rw [hsim', Real.sqrt_mul (pow_nonneg hhK.le d)]
  calc ‖polyToCellLp hface.opens hface.isBounded_cell k p‖
      = Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (phat u) ^ 2) := hV_p
    _ ≤ Real.sqrt (h_K ^ d) *
          (Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) + Real.sqrt (∫ u in Khat, (p_norm u) ^ 2)) :=
        mul_le_mul_of_nonneg_left hphat_tri (Real.sqrt_nonneg _)
    _ = Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_tan u) ^ 2) +
          Real.sqrt (h_K ^ d) * Real.sqrt (∫ u in Khat, (p_norm u) ^ 2) := by ring
    _ ≤ C_tan * (h_K ^ ((1 : ℝ) / 2) * ‖w_e‖) +
          C_norm * (‖w‖ + C_tan * (h_K ^ ((1 : ℝ) / 2) * ‖w_e‖)) :=
        add_le_add hptan_L2 hpnorm_L2
    _ = C_norm * ‖w‖ + (C_tan * (1 + C_norm)) * (h_K ^ ((1 : ℝ) / 2) * ‖w_e‖) := by ring
    _ ≤ C_stab * ‖w‖ + C_stab * (h_K ^ ((1 : ℝ) / 2) * ‖w_e‖) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    _ = C_stab * (‖w‖ + h_K ^ ((1 : ℝ) / 2) * ‖w_e‖) := by ring

/-- **Non-convex upwind kernel witness**. -/
theorem exists_nonzero_ker_upwind_of_integral_signedDist_eq_zero {d : ℕ}
    {K e : Set (EuclideanSpace ℝ (Fin d))} {ν : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hKopen : IsOpen K) (hKne : K.Nonempty) (hKbdd : Bornology.IsBounded K) (hν : ‖ν‖ = 1)
    (he : e ⊆ {x | ⟪x, ν⟫_ℝ = c}) (hmean : ∫ x in K, (c - ⟪x, ν⟫_ℝ) = 0) :
    let p : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c - ⟪x, ν⟫_ℝ
    p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin d)) 1 ∧ 0 < ∫ x in K, (p x) ^ 2 ∧
      (∀ v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin d)) 1, ∫ x in K, p x * v x = 0) ∧
      (∀ y ∈ e, p y = 0) := by
  intro p; have hp_mem := signedDist_mem_polyFunSubmodule ν c
  have hp_pos : 0 < ∫ x in K, (p x) ^ 2 := by
    have hnn : 0 ≤ ∫ x in K, (p x) ^ 2 :=
      setIntegral_nonneg hKopen.measurableSet fun _ _ ↦ sq_nonneg _
    refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
    have hcont : Continuous (fun x ↦ (p x) ^ 2) :=
      ((contDiff_of_mem_polyFunSubmodule hp_mem).continuous).pow 2
    have hint := (memLp_of_mem_polyFunSubmodule (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      hKopen.measurableSet hKbdd hKbdd.measure_lt_top.ne hp_mem).integrable_sq
    have hp0 := polyFunSubmodule_eq_zero_of_eqOn_zero
      (by rwa [hKopen.interior_eq]) hp_mem fun x hx ↦ sq_eq_zero_iff.mp
        (continuous_eq_zero_on_open_of_nonneg_integral_eq_zero
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
          hKopen hcont.continuousOn (fun _ _ ↦ sq_nonneg _) hint h0 x hx)
    have hval := congrFun hp0 ((c + 1) • ν); simp only [Pi.zero_apply] at hval
    have hval' : c - ⟪(c + 1) • ν, ν⟫_ℝ = 0 := hval
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at hval'; linarith
  refine ⟨hp_mem, hp_pos, fun v hv ↦ ?_, fun y hy ↦ by simp [p, (he hy).out]⟩
  rw [polyFunSubmodulePred_succ, mem_polyFunSubmodule_zero_iff] at hv
  obtain ⟨a, rfl⟩ := hv; rw [integral_mul_const, hmean, zero_mul]

/-- **Intended-domain benchmark**: the unit cube `(0, 1)^d` satisfies `IsInwardSupportingFace`. -/
theorem isInwardSupportingFace_unitCube {d : ℕ} (hd : 0 < d) :
    let i₀ : Fin d := ⟨0, hd⟩
    IsInwardSupportingFace {x : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < x i ∧ x i < 1}
      {x : EuclideanSpace ℝ (Fin d) | x i₀ = 1 ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1}
      (EuclideanSpace.single i₀ (1 : ℝ)) 1 := by
  intro i₀
  let K : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, 0 < x i ∧ x i < 1}
  let e : Set (EuclideanSpace ℝ (Fin d)) := {x | x i₀ = 1 ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1}
  let ν : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have hν : ‖ν‖ = 1 := norm_single_one i₀
  have hKopen : IsOpen K := by
    have heq : K = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Ioo 0 1 := by
      ext x; simp [K, mem_Ioo]
    rw [heq]; exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hKne : K.Nonempty := ⟨WithLp.toLp 2 (fun _ ↦ 1 / 2), fun _ ↦ by simp; norm_num⟩
  have hKbdd : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt d, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ d := by
        calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hxi := hx i; rw [Real.norm_of_nonneg hxi.1.le]; nlinarith [hxi.1, hxi.2]
          _ = d := by simp
      exact Real.sqrt_le_sqrt hsum⟩
  have he_sub : e ⊆ {x | ⟪x, ν⟫_ℝ = 1} := fun x hx ↦ by
    simpa [ν, EuclideanSpace.inner_single_right] using hx.1
  have he_closed : IsClosed e := by
    have heq : e = {x : EuclideanSpace ℝ (Fin d) | x i₀ = 1} ∩
        ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc 0 1 := by
      ext x; simp [e, mem_Icc]
    rw [heq]; exact (isClosed_eq (EuclideanSpace.proj i₀).continuous continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous)
  have he_bdd : Bornology.IsBounded e := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨Real.sqrt d, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ d := by
        calc ∑ i : Fin d, ‖x i‖ ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
              have hxi := hx.2 i; rw [Real.norm_of_nonneg hxi.1]; nlinarith [hxi.1, hxi.2]
          _ = d := by simp
      exact Real.sqrt_le_sqrt hsum⟩
  have he_conv : Convex ℝ e := fun x hx y hy a b ha hb hab ↦ ⟨by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.1, hy.1, mul_one]; exact hab,
    fun i ↦ ⟨add_nonneg (mul_nonneg ha (hx.2 i).1) (mul_nonneg hb (hy.2 i).1), by
      have h1 : a * x i + b * y i ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 i).2 ha)
          (mul_le_mul_of_nonneg_left (hy.2 i).2 hb)
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hab] using h1.trans_eq (by linarith)⟩⟩
  have he_pos : 0 < μHE[d - 1] e := by
    let W := (ℝ ∙ ν)ᗮ; let φ : W → EuclideanSpace ℝ (Fin d) := hyperplaneParam ν 1
    let z₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ if i = i₀ then 1 else 1 / 2)
    have hzW : z₀ - ν ∈ W := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]; simp [z₀, ν]
    let y₀ : W := ⟨z₀ - ν, hzW⟩
    have hball_sub : Metric.ball y₀ (1 / 2) ⊆ φ ⁻¹' e := fun y hy ↦ by
      have hy_dist : ‖(y : EuclideanSpace ℝ (Fin d)) - (z₀ - ν)‖ < 1 / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm, y₀] using hy
      have hyi : (y : EuclideanSpace ℝ (Fin d)) i₀ = 0 := by
        simpa [ν, EuclideanSpace.inner_single_right] using
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      refine ⟨by simp [φ, ν, hyi], fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi; simp [φ, ν, hyi]
      · have hci : (z₀ - ν) i = 1 / 2 := by simp [z₀, ν, hi]
        have hdiff : |(y : EuclideanSpace ℝ (Fin d)) i - 1 / 2| < 1 / 2 := by
          nth_rw 1 [← hci]
          simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le ((y : EuclideanSpace ℝ (Fin d)) - (z₀ - ν)) i).trans_lt hy_dist
        have h1 := abs_lt.mp hdiff
        simp only [φ, hyperplaneParam_apply, one_smul, PiLp.add_apply, ν,
          PiLp.single_apply, hi, ↓reduceIte, zero_add]
        exact ⟨by linarith, by linarith⟩
    have hmap := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν 1
    rw [finrank_euclideanSpace_fin] at hmap
    have he_eq : μHE[d - 1] e = volume (φ ⁻¹' e) := by
      have h1 : μHE[d - 1] e = (μHE[d - 1].restrict {x | ⟪x, ν⟫_ℝ = 1}) e := by
        rw [Measure.restrict_apply he_closed.measurableSet, Set.inter_eq_left.mpr he_sub]
      rw [h1, hmap, Measure.map_apply (TauCeti.isometry_smul_add_coe 1).continuous.measurable
        he_closed.measurableSet]; rfl
    rw [he_eq]; exact lt_of_lt_of_le (Metric.measure_ball_pos volume y₀ (by norm_num))
      (measure_mono hball_sub)
  exact ⟨hKopen, hKne, hKbdd, hν, he_sub, he_closed, he_bdd, he_conv, he_pos, fun x hx ↦ by
    simpa [ν, EuclideanSpace.inner_single_right] using (hx i₀).2⟩

/-- **Straddling-box non-uniqueness benchmark** on `(-1, 1) × (0, 1) ⊂ ℝ²`. -/
theorem exists_straddling_box_ker_upwind_witness :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := {x | -1 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}
    let e : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 0 - ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ
    p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 1 ∧ 0 < ∫ x in K, (p x) ^ 2 ∧
      (∀ v ∈ polyFunSubmodulePred (EuclideanSpace ℝ (Fin 2)) 1, ∫ x in K, p x * v x = 0) ∧
      (∀ y ∈ e, p y = 0) := by
  intro K e p
  have hKopen : IsOpen K := (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter <|
    (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).inter <|
    (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
      (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hKne : K.Nonempty := ⟨WithLp.toLp 2 ![0, 1 / 2], by simp [K]; norm_num⟩
  have hKbdd : Bornology.IsBounded K := (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨2, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have h0 : x 0 ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
      have h1 : x 1 ^ 2 ≤ 1 := by nlinarith [hx.2.2.1, hx.2.2.2]
      simp only [Real.norm_eq_abs, sq_abs]; linarith⟩
  have hν : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := norm_single_one 0
  have hmean : ∫ x in K, (0 - ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) = 0 := by
    let vR : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![-EuclideanSpace.single 0 (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    have hvR : Orthonormal ℝ vR := orthonormal_iff_ite.mpr fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [vR, EuclideanSpace.inner_single_left]
    let bR : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := OrthonormalBasis.mk hvR (by
      rw [top_le_iff]; refine Submodule.eq_top_iff'.mpr fun x ↦ ?_
      have hx : x = (-x 0) • vR 0 + x 1 • vR 1 := by ext j; fin_cases j <;> simp [vR]
      rw [hx]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    have hR0 : ∀ x : EuclideanSpace ℝ (Fin 2), bR.repr x 0 = -x 0 := fun x ↦ by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
      simp [vR, EuclideanSpace.inner_single_left]
    have hR1 : ∀ x : EuclideanSpace ℝ (Fin 2), bR.repr x 1 = x 1 := fun x ↦ by
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
      simp [vR, EuclideanSpace.inner_single_left]
    have hpre : bR.repr ⁻¹' K = K := by
      ext x; simp only [mem_preimage, K, mem_ofPred_eq, hR0, hR1]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by linarith, by linarith, h3, h4⟩
    have hI : ∫ x in K, (0 - ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) =
        ∫ x in K, -(0 - ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) := by
      have heq := bR.measurePreserving_repr.setIntegral_preimage_emb
        bR.repr.toHomeomorph.measurableEmbedding
        (fun x ↦ 0 - ⟪x, EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ) K
      change ∫ x in bR.repr ⁻¹' K, _ = _ at heq
      rw [hpre] at heq; rw [← heq]; congr 1; ext x; simp [EuclideanSpace.inner_single_right, hR0]
    rw [integral_neg] at hI; linarith
  exact exists_nonzero_ker_upwind_of_integral_signedDist_eq_zero hKopen hKne hKbdd hν
    (fun y hy ↦ by simpa [EuclideanSpace.inner_single_right] using hy.1) hmean

end UpwindFaceProj

end WeakGalerkin
end

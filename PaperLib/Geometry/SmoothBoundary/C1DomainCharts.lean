module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# `C¹` Bounded Defining Domains, Graph Charts, and Outward Normals

This module develops `C¹` bounded defining domains `Ω ⊆ ℝⁿ` (`n ≥ 2`), local `C¹`
boundary graph charts, the chart-independent outward unit normal, and finiteness/positivity
of the `(n - 1)`-dimensional surface measure `TauCeti.PDE.surfaceMeasure Ω`:

1. **`C¹` bounded defining domains (`SmoothBoundary.IsC1DefiningDomain`)**: open bounded sets in
   `EuclideanSpace ℝ (Fin n)` locally cut out by `{φ < 0}` with `φ ∈ C¹`, `φ x₀ = 0`, and
   `∇φ x₀ ≠ 0` along `frontier Ω`.
2. **Local `C¹` graph charts (`SmoothBoundary.exists_c1GraphChart_of_definingFunction`)** and
   tangent curves (`SmoothBoundary.exists_c1_frontier_curve`).
3. **Chart-independent outward unit normal (`SmoothBoundary.c1DefiningOutwardNormal`)**:
   uniqueness across overlapping defining functions, unit norm and continuity on `frontier Ω`, and
   finiteness/positivity of `TauCeti.PDE.surfaceMeasure Ω`.

## Main declarations

* `SmoothBoundary.IsC1DefiningDomain`, `SmoothBoundary.isC1DefiningDomain_def`,
  `SmoothBoundary.isC1DefiningDomain_iff`
* `SmoothBoundary.exists_c1GraphChart_of_definingFunction`,
  `SmoothBoundary.exists_c1_frontier_curve`
* `SmoothBoundary.c1DefiningOutwardNormal`,
  `SmoothBoundary.c1DefiningOutwardNormal_eq_of_defining`,
  `SmoothBoundary.norm_c1DefiningOutwardNormal`,
  `SmoothBoundary.continuousOn_c1DefiningOutwardNormal`
* `SmoothBoundary.surfaceMeasure_c1DefiningDomain_lt_top`,
  `SmoothBoundary.surfaceMeasure_c1DefiningDomain_ball_pos`
* `SmoothBoundary.isC1DefiningDomain_ball`, `SmoothBoundary.not_isC1DefiningDomain_empty`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace SmoothBoundary

open TauCeti TauCeti.PDE

/-! ### `C¹` Bounded Defining Domains -/

section C1DefiningDomain

variable {n : ℕ}

/-- A subset `Ω ⊆ ℝⁿ` is a **`C¹` bounded defining domain** if it is open, bounded, and
every boundary point `x₀ ∈ frontier Ω` admits an open neighborhood `V` and a `C¹` defining
function `φ : ℝⁿ → ℝ` with `φ x₀ = 0`, `∇φ x₀ ≠ 0`, and
`V ∩ Ω = V ∩ {x | φ x < 0}`. -/
def IsC1DefiningDomain (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x₀ ∈ frontier Ω,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
          gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}

/-- Definitional unfolding of `SmoothBoundary.IsC1DefiningDomain`. -/
theorem isC1DefiningDomain_def (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsC1DefiningDomain n Ω =
      (IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0}) := by
  rw [IsC1DefiningDomain]

/-- Equivalence characterization of `SmoothBoundary.IsC1DefiningDomain`. -/
@[grind =]
theorem isC1DefiningDomain_iff (n : ℕ) {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsC1DefiningDomain n Ω ↔
      IsOpen Ω ∧ Bornology.IsBounded Ω ∧
        ∀ x₀ ∈ frontier Ω,
          ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
            IsOpen V ∧ x₀ ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x₀ = 0 ∧
              gradient φ x₀ ≠ 0 ∧ V ∩ Ω = V ∩ {x | φ x < 0} := by
  rw [isC1DefiningDomain_def]

theorem IsC1DefiningDomain.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) : IsOpen Ω := hΩ.1

theorem IsC1DefiningDomain.isBounded {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) : Bornology.IsBounded Ω := hΩ.2.1

theorem IsC1DefiningDomain.isCompact_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure

theorem IsC1DefiningDomain.isCompact_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- Every smooth bounded domain is a `C¹` bounded defining domain. -/
theorem IsC1DefiningDomain.of_isSmoothBoundedDomain {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothBoundedDomain Ω) : IsC1DefiningDomain n Ω := by
  refine ⟨hΩ.isOpen, hΩ.isBounded, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ :=
    (isSmoothBoundedDomain_iff.mp hΩ).2.2 x₀ hx₀
  exact ⟨V, φ, hV, hx₀V, hφ.of_le (by simp), hφ0, hgrad, hchart⟩

/-- Positive witness: every open ball of positive radius is a `C¹` bounded defining domain. -/
theorem isC1DefiningDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsC1DefiningDomain n (Metric.ball x₀ R) :=
  IsC1DefiningDomain.of_isSmoothBoundedDomain (isSmoothBoundedDomain_ball x₀ hR)

/-- Negative witness: `univ` is unbounded and thus not a `C¹` bounded defining domain
(`n ≥ 1`). -/
theorem not_isC1DefiningDomain_univ (hn : 1 ≤ n) :
    ¬ IsC1DefiningDomain n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall 0
  let v : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hv : ‖v‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_univ v)
  have hnorm : ‖v‖ = max R 0 + 1 := by
    simp [v, norm_smul, PiLp.norm_single,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ max R 0 + 1)]
  linarith [le_max_left R 0]

/-- Empty set is vacuously a `C¹` bounded defining domain. -/
@[simp]
theorem isC1DefiningDomain_empty :
    IsC1DefiningDomain n (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨isOpen_empty, isBounded_empty, by simp⟩

end C1DefiningDomain

/-! ### Local `C¹` Graph Charts -/

section C1GraphCharts

variable {n : ℕ}

private theorem affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) : e x = e.linearIsometryEquiv x + e 0 := by
  have h := e.toAffineEquiv.toAffineMap.map_vadd (0 : P) x
  simp only [vadd_eq_add, add_zero] at h
  exact h

private theorem affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact (e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).add_const
    (e 0)

private theorem affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ ∞ e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private theorem normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    TauCeti.normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

private theorem continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (TauCeti.normalGraphEmbedding g) := by
  have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

private theorem norm_inv_smul_gradient_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : E} (hv : v ≠ 0) : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

/-- Local `C¹` boundary graph chart extracted from a local `C¹` defining function `(V, φ)`. -/
theorem exists_c1GraphChart_of_definingFunction (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hφ : ContDiff ℝ 1 φ) (hφ0 : φ x₀ = 0)
    (hgrad : gradient φ x₀ ≠ 0) (hchart : V ∩ Ω = V ∩ {x | φ x < 0}) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))
      (g : EuclideanSpace ℝ (Fin (n - 1)) → ℝ) (a b : ℝ),
      e x₀ = 0 ∧
      e.linear (-(‖gradient φ x₀‖⁻¹ • gradient φ x₀)) = WithLp.toLp 2 (1, 0) ∧
      0 < a ∧ 0 < b ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      e.symm '' normalCylinder a b ⊆ V ∧
      (∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2) ∧
      (∀ z ∈ normalCylinder a b,
        (e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)) ∧
      (∀ z ∈ normalCylinder a b,
        (e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)) ∧
      (∀ z ∈ normalCylinder a b,
        (e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1)) := by
  set E := EuclideanSpace ℝ (Fin (n - 1))
  set ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x₀‖⁻¹ • gradient φ x₀)
  have hν₀ : ‖ν₀‖ = 1 := norm_inv_smul_gradient_eq_one hgrad
  obtain ⟨e, hex₀, heν₀⟩ := exists_unitNormal_affineIsometryEquiv hn x₀ ν₀ hν₀
  have he0 : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
  let ψ : WithLp 2 (ℝ × E) → ℝ := fun z ↦ -φ (e.symm z)
  let F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    WithLp.toLp 2 (ψ z, (WithLp.ofLp z).2)
  have hψ_cd : ContDiff ℝ 1 ψ :=
    (hφ.comp ((affineIsometryEquiv_contDiff e.symm).of_le (by simp))).neg
  have hF_cd : ContDiff ℝ 1 F :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      (hψ_cd.prodMk ((WithLp.sndL 2 ℝ ℝ E).contDiff))
  have hψ0 : ψ 0 = 0 := by simp [ψ, he0, hφ0]
  have hF0 : F 0 = 0 := WithLp.ofLp_injective 2 (Prod.ext (by simp [F, hψ0]) rfl)
  set c : ℝ := ‖gradient φ x₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hgrad
  have hψ_deriv : HasFDerivAt ψ (c • WithLp.fstL 2 ℝ ℝ E) 0 := by
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀)) x₀ :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ.differentiable (by simp) x₀).hasGradientAt
    have hcomp := ((he0 ▸ hφ_at).comp 0 (affineIsometryEquiv_hasFDerivAt e.symm 0)).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      smul_apply, WithLp.fstL_apply, InnerProductSpace.toDual_apply_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_eq_mul]
    have hgrad_eq : gradient φ x₀ = (-c) • ν₀ := by
      rw [show ν₀ = -(c⁻¹ • gradient φ x₀) from rfl, smul_neg, neg_smul, neg_neg,
        smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hsymm_lin : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [he0, hgrad_eq, real_inner_smul_left, ← e.linearIsometryEquiv.inner_map_map, hsymm_lin,
      e.linearIsometryEquiv.apply_symm_apply]
    have heν' : e.linearIsometryEquiv ν₀ = WithLp.toLp 2 (1, (0 : E)) := heν₀
    rw [heν']
    have hinner : inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : E))) v = (WithLp.ofLp v).1 := by
      rw [WithLp.prod_inner_apply]; simp
    rw [hinner]
    change -((-c) * (WithLp.ofLp v).1) = c * (WithLp.ofLp v).1
    ring
  let L : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).trans <|
      (ContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne'))
        (ContinuousLinearEquiv.refl ℝ E)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm
  have hF_deriv : HasFDerivAt F (L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 := by
    have hpair := hψ_deriv.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp 0
      hpair).congr_fderiv ?_
    ext v
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · simp [L]
    · simp [L]
  have hF_strict : HasStrictFDerivAt F (L : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 :=
    hF_cd.contDiffAt.hasStrictFDerivAt hF_deriv (by simp)
  let ph := hF_strict.toOpenPartialHomeomorph F
  have h0src : (0 : WithLp 2 (ℝ × E)) ∈ ph.source :=
    hF_strict.mem_toOpenPartialHomeomorph_source
  have h0tgt : (0 : WithLp 2 (ℝ × E)) ∈ ph.target := by
    simpa [hF0] using hF_strict.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : ph.symm 0 = 0 := by
    have h := hF_strict.localInverse_apply_image
    simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using h
  let inc : E → WithLp 2 (ℝ × E) := fun y ↦ WithLp.toLp 2 ((0 : ℝ), y)
  have hinc_cd : ContDiff ℝ 1 inc :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  let g₀ : E → ℝ := fun y ↦ (WithLp.ofLp (ph.symm (inc y))).1
  have hg₀0 : g₀ 0 = 0 := by
    change (WithLp.ofLp (ph.symm 0)).1 = 0
    rw [hsymm0]; rfl
  have hg₀_fderiv0 : fderiv ℝ g₀ 0 = 0 := by
    have hsymm_deriv :
        HasFDerivAt ph.symm (L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) 0 := by
      have h := hF_strict.to_localInverse.hasFDerivAt
      simpa [hF0, HasStrictFDerivAt.localInverse_def, ph] using h
    have hinc_deriv : HasFDerivAt inc
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ E)) 0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
    have h0inc : inc 0 = 0 := rfl
    have hcomp1 : HasFDerivAt (ph.symm ∘ inc)
        ((L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ ℝ E))) 0 :=
      (h0inc ▸ hsymm_deriv).comp 0 hinc_deriv
    have htot : HasFDerivAt g₀
        ((WithLp.fstL 2 ℝ ℝ E).comp
          ((L.symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)).comp
            ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
              (ContinuousLinearMap.inr ℝ ℝ E)))) 0 :=
      (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp 0 hcomp1
    rw [htot.fderiv]
    ext v
    simp [L]
  have hds_pos : 0 < fderiv ℝ ψ 0 (WithLp.toLp 2 (1, (0 : E))) := by
    rw [hψ_deriv.fderiv]; simp [hc_pos]
  have hds_cont : Continuous (fun z : WithLp 2 (ℝ × E) ↦
      fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))) :=
    (hψ_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hopen_good : IsOpen (ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))}) :=
    (ph.open_source.inter (hV.preimage e.symm.continuous)).inter
      (isOpen_lt continuous_const hds_cont)
  have h0_good : (0 : WithLp 2 (ℝ × E)) ∈ ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : E)))} :=
    ⟨⟨h0src, by simpa [he0] using hx₀V⟩, hds_pos⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  have hsymm_cd_of : ∀ w ∈ ph.target, ph.symm w ∈ ball (0 : WithLp 2 (ℝ × E)) r₁ →
      ContDiffAt ℝ 1 ph.symm w := by
    intro w hw hball
    set z := ph.symm w
    have hd_pos : 0 < fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E))) := (hr₁_sub hball).2
    set d : ℝ := fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
    let Dψ : WithLp 2 (ℝ × E) →L[ℝ] ℝ := fderiv ℝ ψ z
    let Dψy : E →L[ℝ] ℝ :=
      Dψ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℝ E))
    have hDψ_eq : ∀ v : WithLp 2 (ℝ × E),
        Dψ v = d * (WithLp.ofLp v).1 + Dψy (WithLp.ofLp v).2 := by
      intro v
      have hv : v = (WithLp.ofLp v).1 • WithLp.toLp 2 ((1 : ℝ), (0 : E)) +
          WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp v).2) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      conv_lhs => rw [hv]
      rw [map_add, map_smul, smul_eq_mul, mul_comm]
      rfl
    let DF_fwd : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (Dψ.prod (WithLp.sndL 2 ℝ ℝ E))
    let DF_inv : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        ((d⁻¹ • (WithLp.fstL 2 ℝ ℝ E - Dψy.comp (WithLp.sndL 2 ℝ ℝ E))).prod
          (WithLp.sndL 2 ℝ ℝ E))
    let DF_equiv : WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
      ContinuousLinearEquiv.equivOfInverse DF_fwd DF_inv
        (fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change d⁻¹ * (Dψ v - Dψy (WithLp.ofLp v).2) = (WithLp.ofLp v).1
          rw [hDψ_eq v]; field_simp [hd_pos.ne']; ring) (by simp [DF_fwd, DF_inv])))
        (fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change Dψ (WithLp.toLp 2 (d⁻¹ * ((WithLp.ofLp v).1 - Dψy (WithLp.ofLp v).2),
            (WithLp.ofLp v).2)) = (WithLp.ofLp v).1
          rw [hDψ_eq]; field_simp [hd_pos.ne']; ring) (by simp [DF_fwd, DF_inv])))
    have hF_at :
        HasFDerivAt F (DF_equiv : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E)) z := by
      have hpair :=
        (hψ_cd.differentiable (by simp) z).hasFDerivAt.prodMk (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp z hpair
    exact ph.contDiffAt_symm hw hF_at hF_cd.contDiffAt
  have h0inc : inc 0 = 0 := rfl
  have hsymm_cont0 : ContinuousAt (ph.symm ∘ inc) 0 :=
    (h0inc ▸ ph.symm.continuousAt h0tgt).comp hinc_cd.continuous.continuousAt
  have htgt_ev : ∀ᶠ y in 𝓝 (0 : E), inc y ∈ ph.target :=
    (ph.open_target.preimage hinc_cd.continuous).mem_nhds h0tgt
  have hsrc_ball_ev :
      ∀ᶠ y in 𝓝 (0 : E), ph.symm (inc y) ∈ ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    have h0val : (ph.symm ∘ inc) 0 = 0 := by change ph.symm 0 = 0; exact hsymm0
    exact hsymm_cont0.eventually (h0val ▸ Metric.ball_mem_nhds (0 : WithLp 2 (ℝ × E)) hr₁)
  have hcd_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ 1 g₀ y := by
    filter_upwards [htgt_ev, hsrc_ball_ev] with y hy_tgt hy_ball
    exact ((WithLp.fstL 2 ℝ ℝ E).contDiff).contDiffAt.comp _
      ((hsymm_cd_of (inc y) hy_tgt hy_ball).comp y hinc_cd.contDiffAt)
  have hg₀_cont0 : ContinuousAt g₀ 0 :=
    (WithLp.fstL 2 ℝ ℝ E).continuous.continuousAt.comp hsymm_cont0
  have hball_ev : ∀ᶠ y in 𝓝 (0 : E), |g₀ y| < r₁ / 4 :=
    hg₀_cont0.abs.eventually (gt_mem_nhds (by dsimp only; rw [hg₀0, abs_zero]; linarith))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ :=
    Metric.eventually_nhds_iff.mp (hcd_ev.and (htgt_ev.and hball_ev))
  set a : ℝ := r₁ / 2
  set b : ℝ := min (r₁ / 2) (r₂ / 2)
  have ha : 0 < a := by positivity
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbr₂ : b < 3 * r₂ / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let bump : ContDiffBump (0 : E) := ⟨b, 3 * r₂ / 4, hb, hbr₂⟩
  let g : E → ℝ := fun y ↦ bump y * g₀ y
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball (0 : E) r₂
    · exact (bump.contDiff (n := 1)).contDiffAt.mul
        (hr₂_sub (by simpa [dist_zero_right] using hy)).1
    · have hnot : y ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        intro hmem
        exact hy (closedBall_subset_ball (by change (3 * r₂ / 4 : ℝ) < r₂; linarith) hmem)
      have hev : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [isClosed_tsupport bump |>.isOpen_compl.mem_nhds hnot] with w hw
        simp [g, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_cpt : HasCompactSupport g := bump.hasCompactSupport.mul_right
  have hg_eq : ∀ y ∈ ball (0 : E) b, g y = g₀ y := fun y hy ↦ by
    simp [g, bump.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hg_ev0 : g =ᶠ[𝓝 (0 : E)] g₀ :=
    Filter.eventually_of_mem (ball_mem_nhds 0 hb) hg_eq
  have hg0 : g 0 = 0 := by rw [hg_eq 0 (mem_ball_self hb), hg₀0]
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by rw [hg_ev0.fderiv_eq, hg₀_fderiv0]
  have hcyl_ball : normalCylinder a b ⊆ ball (0 : WithLp 2 (ℝ × E)) r₁ := by
    intro z hz
    rw [mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₁.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < a := abs_lt.mpr ⟨hz.1, hz.2.1⟩
    have h2 : ‖z.snd‖ < r₁ / 2 := hz.2.2.trans_le (min_le_left _ _)
    have h1sq : ‖z.fst‖ ^ 2 < (r₁ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₁ / 2) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    nlinarith
  have hcyl_V : e.symm '' normalCylinder a b ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hr₁_sub (hcyl_ball hz)).1.2
  have hg_bound : ∀ z ∈ normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2 := by
    intro z hz
    have hyb : (WithLp.ofLp z).2 ∈ ball (0 : E) b := by
      simpa [Metric.mem_ball, dist_zero_right] using (mem_normalCylinder.mp hz).2.2
    have hyr₂ : dist (WithLp.ofLp z).2 0 < r₂ := by
      rw [dist_zero_right]
      exact (mem_normalCylinder.mp hz).2.2.trans_le ((min_le_right _ _).trans (by linarith))
    rw [hg_eq _ hyb]
    have hlt := (hr₂_sub hyr₂).2.2
    change |g₀ (WithLp.ofLp z).2| < r₁ / 2 / 2
    linarith
  have hψ_zero : ∀ y ∈ ball (0 : E) b, ψ (WithLp.toLp 2 (g y, y)) = 0 := by
    intro y hy
    have hyr₂ : dist y 0 < r₂ := by
      have hlt : ‖y‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rw [dist_zero_right]
      exact hlt.trans_le ((min_le_right _ _).trans (by linarith))
    have htgt : inc y ∈ ph.target := (hr₂_sub hyr₂).2.1
    have hrt : F (ph.symm (inc y)) = inc y := ph.right_inv htgt
    have hsnd : (WithLp.ofLp (ph.symm (inc y))).2 = y := by
      have := congrArg (fun w : WithLp 2 (ℝ × E) ↦ (WithLp.ofLp w).2) hrt
      simpa [F, inc] using this
    have hfst : ψ (ph.symm (inc y)) = 0 := by
      have := congrArg (fun w : WithLp 2 (ℝ × E) ↦ (WithLp.ofLp w).1) hrt
      simpa [F, inc] using this
    have hpt : ph.symm (inc y) = WithLp.toLp 2 (g y, y) := by
      refine WithLp.ofLp_injective 2 (Prod.ext ?_ hsnd)
      simp [hg_eq y hy, g₀]
    rwa [hpt] at hfst
  have hψ_strictMono : ∀ y ∈ ball (0 : E) b,
      StrictMonoOn (fun s : ℝ ↦ ψ (WithLp.toLp 2 (s, y))) (Ioo (-a) a) := by
    intro y hy
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-a) a) ?_ ?_
    · exact (hψ_cd.continuous.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_id.prodMk continuous_const))).continuousOn
    · intro s hs
      rw [interior_Ioo] at hs
      have hz : WithLp.toLp 2 (s, y) ∈ normalCylinder a b := by
        rw [mem_normalCylinder]
        exact ⟨hs.1, hs.2, by simpa [Metric.mem_ball, dist_zero_right] using hy⟩
      have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (t, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : E))) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t, y)) ((1 : ℝ), (0 : E)) s :=
          HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s y)
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivAt s h1
      have hcomp := (hψ_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
      change deriv (ψ ∘ fun t : ℝ ↦ WithLp.toLp 2 (t, y)) s > 0
      rw [hcomp.deriv]
      exact (hr₁_sub (hcyl_ball hz)).2
  have hψ_sign : ∀ z ∈ normalCylinder a b,
      (0 < ψ z ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
      (ψ z = 0 ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
      (0 ≤ ψ z ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1) := by
    intro z hz
    set s : ℝ := (WithLp.ofLp z).1
    set y : E := (WithLp.ofLp z).2
    have hz_eq : z = WithLp.toLp 2 (s, y) := WithLp.ofLp_injective 2 rfl
    have hyb : y ∈ ball (0 : E) b := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (mem_normalCylinder.mp hz).2.2
    have hsIoo : s ∈ Ioo (-a) a :=
      ⟨(mem_normalCylinder.mp hz).1, (mem_normalCylinder.mp hz).2.1⟩
    have hgy_abs : |g y| < a / 2 := hg_bound z hz
    have hgyIoo : g y ∈ Ioo (-a) a :=
      ⟨by linarith [(abs_lt.mp hgy_abs).1], by linarith [(abs_lt.mp hgy_abs).2]⟩
    have hmono := hψ_strictMono y hyb
    have h0 := hψ_zero y hyb
    rw [hz_eq]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hpos
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [h] at hpos; linarith [h0]
        · linarith [hmono hsIoo hgyIoo hlt, h0]
      · intro hlt; rw [← h0]; exact hmono hgyIoo hsIoo hlt
    · constructor
      · intro heq
        rcases lt_trichotomy s (g y) with hlt | h | hgt
        · linarith [hmono hsIoo hgyIoo hlt, h0]
        · exact h
        · linarith [hmono hgyIoo hsIoo hgt, h0]
      · intro heq; rw [heq, h0]
    · constructor
      · intro hnn; by_contra hlt; push Not at hlt; linarith [hmono hsIoo hgyIoo hlt, h0]
      · intro hle
        rcases eq_or_lt_of_le hle with h | hlt
        · rw [← h, h0]
        · rw [← h0]; exact (hmono hgyIoo hsIoo hlt).le
  have hmem_Ω : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1 := by
    intro z hz
    have hzV : e.symm z ∈ V := hcyl_V ⟨z, hz, rfl⟩
    have h1 : e.symm z ∈ Ω ↔ φ (e.symm z) < 0 :=
      ⟨fun h ↦ ((hchart ▸ ⟨hzV, h⟩ : e.symm z ∈ V ∩ {x | φ x < 0})).2,
       fun h ↦ ((hchart.symm ▸ ⟨hzV, h⟩ : e.symm z ∈ V ∩ Ω)).2⟩
    rw [h1, show (φ (e.symm z) < 0 ↔ 0 < ψ z) by simp [ψ]]
    exact (hψ_sign z hz).1
  have hmem_cl : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1 := by
    intro z hz
    constructor
    · intro hcl
      rw [← (hψ_sign z hz).2.2]
      by_contra hneg; push Not at hneg
      have hopen : IsOpen (e.symm '' (normalCylinder a b ∩ {w | ψ w < 0})) :=
        e.symm.toHomeomorph.isOpenMap _ ((isOpen_normalCylinder a b).inter
          (isOpen_lt hψ_cd.continuous continuous_const))
      have hmem : e.symm z ∈ e.symm '' (normalCylinder a b ∩ {w | ψ w < 0}) :=
        ⟨z, ⟨hz, hneg⟩, rfl⟩
      obtain ⟨w, ⟨w', ⟨hw'cyl, hw'neg⟩, rfl⟩, hwΩ⟩ :=
        mem_closure_iff.mp hcl _ hopen hmem
      have hgt : g (WithLp.ofLp w').2 < (WithLp.ofLp w').1 := (hmem_Ω w' hw'cyl).mp hwΩ
      change ψ w' < 0 at hw'neg
      linarith [(hψ_sign w' hw'cyl).1.mpr hgt]
    · intro hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [Metric.mem_closure_iff]
        intro ε hε
        rcases z with ⟨⟨s, y⟩⟩
        have hs_gt : -a < s := (mem_normalCylinder.mp hz).1
        have hs_lt : s < a := (mem_normalCylinder.mp hz).2.1
        set δ : ℝ := min (ε / 2) ((a - s) / 2)
        have hδ : 0 < δ := lt_min (by positivity) (by linarith)
        let w : WithLp 2 (ℝ × E) := WithLp.toLp 2 (s + δ, y)
        have hw_cyl : w ∈ normalCylinder a b := by
          rw [mem_normalCylinder]
          refine ⟨by change -a < s + δ; linarith,
            by change s + δ < a; linarith [min_le_right (ε / 2) ((a - s) / 2)],
            (mem_normalCylinder.mp hz).2.2⟩
        have hwΩ : e.symm w ∈ Ω :=
          (hmem_Ω w hw_cyl).mpr (by change g y < s + δ; linarith [heq])
        refine ⟨e.symm w, hwΩ, ?_⟩
        rw [e.symm.dist_map]
        have hdist : dist (WithLp.toLp 2 (s, y)) w = δ := by
          rw [dist_eq_norm]
          have hsub : WithLp.toLp 2 (s, y) - w = WithLp.toLp 2 (-δ, (0 : E)) :=
            WithLp.ofLp_injective 2 (Prod.ext (by simp [w]) (by simp [w]))
          rw [hsub, ← Real.sqrt_sq hδ.le, ← Real.sqrt_sq (norm_nonneg _),
            WithLp.prod_norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
        rw [hdist]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · exact subset_closure ((hmem_Ω z hz).mpr hlt)
  have hmem_fr : ∀ z ∈ normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := by
    intro z hz
    rw [frontier, Set.mem_sdiff, hΩopen.interior_eq, hmem_cl z hz, hmem_Ω z hz]
    exact ⟨fun ⟨hle, hnot⟩ ↦ by linarith, fun heq ↦ ⟨heq.ge, by linarith⟩⟩
  exact ⟨e, g, a, b, hex₀, heν₀, ha, hb, hg_cd, hg_cpt, hg0, hg_fderiv0, hcyl_V,
    hg_bound, hmem_Ω, hmem_fr, hmem_cl⟩

end C1GraphCharts

/-! ### Canonical Outward Normal, Surface Measure, and Gauss–Green -/

section C1GaussGreen

variable {n : ℕ}

private theorem eq_or_eq_neg_of_unit_orth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (horth : ∀ τ : E, ⟪τ, v⟫_ℝ = 0 → ⟪u, τ⟫_ℝ = 0) :
    u = v ∨ u = -v := by
  have hτu : ⟪u, u - ⟪u, v⟫_ℝ • v⟫_ℝ = 0 := horth _ (by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]; ring)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu] at hτu
  rcases mul_eq_zero.mp
      (by nlinarith : (⟪u, v⟫_ℝ - 1) * (⟪u, v⟫_ℝ + 1) = 0) with h1 | hm1
  · left; exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_sub_sq_real, hu, hv]; linarith
  · right; exact eq_neg_of_add_eq_zero_left <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [norm_add_sq_real, hu, hv]; linarith

/-- Local `C¹` curve inside `frontier Ω` with prescribed tangent velocity orthogonal to
`∇φ x₀`. -/
private theorem exists_c1_frontier_curve_of_defining (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω)
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hφ : ContDiff ℝ 1 φ) (hφ0 : φ x₀ = 0)
    (hgrad : gradient φ x₀ ≠ 0) (hchart : V ∩ Ω = V ∩ {x | φ x < 0})
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪τ, gradient φ x₀⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) := by
  obtain ⟨e, g, a, b, hex₀, heν₀, ha, hb, hg_cd, -, hg0, hdg0, -, -, -, hmem_fr, -⟩ :=
    exists_c1GraphChart_of_definingFunction hn hΩopen hV hx₀V hφ hφ0 hgrad hchart
  let E := EuclideanSpace ℝ (Fin (n - 1))
  let ν₀ : EuclideanSpace ℝ (Fin n) := -(‖gradient φ x₀‖⁻¹ • gradient φ x₀)
  have hrot_fst : (e.linear τ).fst = 0 := by
    have h1 : (e.linear τ).fst = ⟪WithLp.toLp 2 ((1 : ℝ), (0 : E)), e.linear τ⟫_ℝ := by
      rw [WithLp.prod_inner_apply]; simp
    rw [h1, ← heν₀]
    change ⟪e.linearIsometryEquiv _, e.linearIsometryEquiv τ⟫_ℝ = 0
    rw [e.linearIsometryEquiv.inner_map_map]
    change ⟪-(‖gradient φ x₀‖⁻¹ • gradient φ x₀), τ⟫_ℝ = 0
    rw [inner_neg_left, real_inner_smul_left, real_inner_comm, hτ, mul_zero, neg_zero]
  let τ' : E := (e.linear τ).snd
  let γ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun t ↦ e.symm (TauCeti.normalGraphEmbedding g (t • τ'))
  refine ⟨γ, ?_, ?_, ?_⟩
  · have hng0 : TauCeti.normalGraphEmbedding g (0 : E) = 0 :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
    simp [γ, hng0, ← hex₀, e.symm_apply_apply]
  · have hlin : HasDerivAt (fun t : ℝ ↦ t • τ') τ' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ'
    have hng_fd : HasFDerivAt (TauCeti.normalGraphEmbedding g)
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
          ((fderiv ℝ g 0).prod (ContinuousLinearMap.id ℝ E))) 0 := by
      have heq : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
        funext (normalGraphEmbedding_eq g)
      rw [heq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp 0
        ((hg_cd.differentiable (by simp) 0).hasFDerivAt.prodMk (hasFDerivAt_id 0))
    have h1 : HasDerivAt (fun t : ℝ ↦ TauCeti.normalGraphEmbedding g (t • τ'))
        (WithLp.toLp 2 (0, τ')) 0 := by
      have h0s : (0 : ℝ) • τ' = 0 := by simp
      have hcomp := (h0s ▸ hng_fd).comp_hasDerivAt 0 hlin
      refine hcomp.congr_deriv ?_
      simp [hdg0]
    have h2 := (affineIsometryEquiv_hasFDerivAt e.symm _).comp_hasDerivAt 0 h1
    have heq_τ : e.symm.linearIsometryEquiv (WithLp.toLp 2 (0, τ')) = τ := by
      have hsplit : e.linear τ = WithLp.toLp 2 (0, τ') :=
        WithLp.ofLp_injective 2 (Prod.ext hrot_fst rfl)
      rw [← hsplit]
      exact e.linearIsometryEquiv.symm_apply_apply τ
    change HasDerivAt γ (e.symm.linearIsometryEquiv (WithLp.toLp 2 (0, τ'))) 0 at h2
    rwa [heq_τ] at h2
  · have hng_cont : Continuous (fun t : ℝ ↦ TauCeti.normalGraphEmbedding g (t • τ')) :=
      (continuous_normalGraphEmbedding hg_cd.continuous).comp (continuous_id.smul continuous_const)
    have h0_mem : TauCeti.normalGraphEmbedding g ((0 : ℝ) • τ') ∈ normalCylinder a b := by
      have hng0 : TauCeti.normalGraphEmbedding g (0 : E) = 0 :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
      simpa only [zero_smul, hng0] using zero_mem_normalCylinder ha hb
    filter_upwards [(isOpen_normalCylinder a b).preimage hng_cont |>.mem_nhds h0_mem] with t ht
    exact (hmem_fr _ ht).mpr (by simp)

/-- Two local `C¹` defining functions at `x₀ ∈ frontier Ω` give the same outward
unit normal. -/
theorem normalized_gradient_eq_of_definingFunctions (hn : 2 ≤ n)
    {Ω V₁ V₂ : Set (EuclideanSpace ℝ (Fin n))}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hx₀fr : x₀ ∈ frontier Ω)
    (hV₁ : IsOpen V₁) (hx₀₁ : x₀ ∈ V₁) (hφ₁ : ContDiff ℝ 1 φ₁)
    (hgrad₁ : gradient φ₁ x₀ ≠ 0) (hchart₁ : V₁ ∩ Ω = V₁ ∩ {x | φ₁ x < 0})
    (hV₂ : IsOpen V₂) (hx₀₂ : x₀ ∈ V₂) (hφ₂ : ContDiff ℝ 1 φ₂)
    (hgrad₂ : gradient φ₂ x₀ ≠ 0) (hchart₂ : V₂ ∩ Ω = V₂ ∩ {x | φ₂ x < 0}) :
    ‖gradient φ₁ x₀‖⁻¹ • gradient φ₁ x₀ =
      ‖gradient φ₂ x₀‖⁻¹ • gradient φ₂ x₀ := by
  have hzero_of : ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
      (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen V → x₀ ∈ V → ContDiff ℝ 1 φ →
        (V ∩ Ω = V ∩ {x | φ x < 0}) → φ x₀ = 0 := by
    intro V φ hV hxV hφ hch
    have hnot : ¬ φ x₀ < 0 := fun hlt ↦
      hx₀fr.2 (hΩopen.interior_eq.symm ▸ (hch.symm ▸ ⟨hxV, hlt⟩ : x₀ ∈ V ∩ Ω).2)
    have hle : φ x₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ :=
        mem_closure_iff.mp hx₀fr.1 _ (hV.inter (isOpen_lt continuous_const hφ.continuous))
          ⟨hxV, hpos⟩
      have hylt : φ y < 0 := (hch ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
      change 0 < φ y at hypos
      linarith
    linarith
  have hφ₁0 : φ₁ x₀ = 0 := hzero_of V₁ φ₁ hV₁ hx₀₁ hφ₁ hchart₁
  have hφ₂0 : φ₂ x₀ = 0 := hzero_of V₂ φ₂ hV₂ hx₀₂ hφ₂ hchart₂
  have horth : ∀ τ : EuclideanSpace ℝ (Fin n),
      ⟪τ, ‖gradient φ₁ x₀‖⁻¹ • gradient φ₁ x₀⟫_ℝ = 0 →
      ⟪‖gradient φ₂ x₀‖⁻¹ • gradient φ₂ x₀, τ⟫_ℝ = 0 := by
    intro τ hτ
    rw [inner_smul_right, mul_eq_zero] at hτ
    have hτ1 : ⟪τ, gradient φ₁ x₀⟫_ℝ = 0 :=
      hτ.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hgrad₁))
    obtain ⟨γ, hγ0, hγd, hγfr⟩ := exists_c1_frontier_curve_of_defining
      hn hΩopen hV₁ hx₀₁ hφ₁ hφ₁0 hgrad₁ hchart₁ hτ1
    have hγV₂ : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ V₂ :=
      hγd.continuousAt.eventually (hV₂.mem_nhds (by rwa [hγ0]))
    have hφ₂γ : (fun t ↦ φ₂ (γ t)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards [hγfr, hγV₂] with t htfr htV
      have hnot : ¬ φ₂ (γ t) < 0 := fun hlt ↦
        htfr.2 (hΩopen.interior_eq.symm ▸
          (hchart₂.symm ▸ ⟨htV, hlt⟩ : γ t ∈ V₂ ∩ Ω).2)
      have hle : φ₂ (γ t) ≤ 0 := by
        by_contra hpos; push Not at hpos
        obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ :=
          mem_closure_iff.mp htfr.1 _ (hV₂.inter (isOpen_lt continuous_const hφ₂.continuous))
            ⟨htV, hpos⟩
        have hylt : φ₂ y < 0 :=
          (hchart₂ ▸ ⟨hyV, hyΩ⟩ : y ∈ V₂ ∩ {z | φ₂ z < 0}).2
        change 0 < φ₂ y at hypos
        linarith
      exact le_antisymm hle (not_lt.mp hnot)
    have hd0 : deriv (fun t ↦ φ₂ (γ t)) 0 = 0 := by rw [hφ₂γ.deriv_eq]; simp
    have hφ₂_at := hasGradientAt_iff_hasFDerivAt.mp
      (hφ₂.differentiable (by simp) x₀).hasGradientAt
    have hcomp := (hγ0 ▸ hφ₂_at).comp_hasDerivAt (0 : ℝ) hγd
    rw [hγ0] at hcomp
    have hval : deriv (fun t ↦ φ₂ (γ t)) 0 = ⟪gradient φ₂ x₀, τ⟫_ℝ := by
      change deriv (φ₂ ∘ γ) 0 = _
      rw [hcomp.deriv, InnerProductSpace.toDual_apply_apply]
    rw [real_inner_smul_left, show ⟪gradient φ₂ x₀, τ⟫_ℝ = 0 by linarith, mul_zero]
  set u₁ := ‖gradient φ₁ x₀‖⁻¹ • gradient φ₁ x₀
  set u₂ := ‖gradient φ₂ x₀‖⁻¹ • gradient φ₂ x₀
  have hu₁ : ‖u₁‖ = 1 := by
    have := norm_inv_smul_gradient_eq_one hgrad₁
    simpa [u₁] using this
  have hu₂ : ‖u₂‖ = 1 := by
    have := norm_inv_smul_gradient_eq_one hgrad₂
    simpa [u₂] using this
  rcases eq_or_eq_neg_of_unit_orth hu₂ hu₁ horth with heq | hneg
  · exact heq.symm
  · exfalso
    have hsign_out : ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)),
        IsOpen V → x₀ ∈ V → ContDiff ℝ 1 φ → φ x₀ = 0 → gradient φ x₀ ≠ 0 →
        (V ∩ Ω = V ∩ {x | φ x < 0}) →
        u = ‖gradient φ x₀‖⁻¹ • gradient φ x₀ →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), x₀ + r • u ∉ Ω := by
      intro V φ u hV hxV hφ hφ0 hgrad hch hu
      have hVev : ∀ᶠ r in 𝓝 (0 : ℝ), x₀ + r • u ∈ V :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hV.mem_nhds hxV)
      have hderiv : HasDerivAt (fun r : ℝ ↦ φ (x₀ + r • u)) ‖gradient φ x₀‖ 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x₀ + r • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₀
        have hφ_at := hasGradientAt_iff_hasFDerivAt.mp
          (hφ.differentiable (by simp) x₀).hasGradientAt
        have h0 : x₀ + (0 : ℝ) • u = x₀ := by simp
        have hcomp := (h0 ▸ hφ_at).comp_hasDerivAt 0 hlin
        rw [h0] at hcomp
        refine hcomp.congr_deriv ?_
        simp only [InnerProductSpace.toDual_apply_apply, hu, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hn0 : ‖gradient φ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
        field_simp [hn0]
      have hpos_slope : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (φ (x₀ + r • u) - 0) / r := by
        have hlim := hderiv.tendsto_slope_zero_right.eventually
          (Ioi_mem_nhds (norm_pos_iff.mpr hgrad))
        simpa [slope, hφ0, div_eq_inv_mul] using hlim
      filter_upwards [nhdsWithin_le_nhds hVev, hpos_slope,
        self_mem_nhdsWithin] with r hrV hrsl hrpos
      rw [mem_Ioi] at hrpos
      have hφpos : 0 < φ (x₀ + r • u) := by
        have := mul_pos hrsl hrpos
        rwa [div_mul_cancel₀ _ hrpos.ne', sub_zero] at this
      intro hmem
      have hlt : φ (x₀ + r • u) < 0 := (hch ▸ ⟨hrV, hmem⟩ : _ ∈ V ∩ {z | φ z < 0}).2
      linarith
    have hsign_in : ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n)),
        IsOpen V → x₀ ∈ V → ContDiff ℝ 1 φ → φ x₀ = 0 → gradient φ x₀ ≠ 0 →
        (V ∩ Ω = V ∩ {x | φ x < 0}) →
        u = ‖gradient φ x₀‖⁻¹ • gradient φ x₀ →
        ∀ᶠ r in 𝓝[>] (0 : ℝ), x₀ + r • (-u) ∈ Ω := by
      intro V φ u hV hxV hφ hφ0 hgrad hch hu
      have hVev : ∀ᶠ r in 𝓝 (0 : ℝ), x₀ + r • (-u) ∈ V :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
          (by simpa using hV.mem_nhds hxV)
      have hderiv :
          HasDerivAt (fun r : ℝ ↦ φ (x₀ + r • (-u))) (-‖gradient φ x₀‖) 0 := by
        have hlin : HasDerivAt (fun r : ℝ ↦ x₀ + r • (-u)) (-u) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add x₀
        have hφ_at := hasGradientAt_iff_hasFDerivAt.mp
          (hφ.differentiable (by simp) x₀).hasGradientAt
        have h0 : x₀ + (0 : ℝ) • (-u) = x₀ := by simp
        have hcomp := (h0 ▸ hφ_at).comp_hasDerivAt 0 hlin
        rw [h0] at hcomp
        refine hcomp.congr_deriv ?_
        simp only [InnerProductSpace.toDual_apply_apply, hu, inner_neg_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        have hn0 : ‖gradient φ x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
        field_simp [hn0]
      have hneg_slope : ∀ᶠ r in 𝓝[>] (0 : ℝ), (φ (x₀ + r • (-u)) - 0) / r < 0 := by
        have hlim := hderiv.tendsto_slope_zero_right.eventually
          (Iio_mem_nhds (neg_neg_of_pos (norm_pos_iff.mpr hgrad)))
        simpa [slope, hφ0, div_eq_inv_mul] using hlim
      filter_upwards [nhdsWithin_le_nhds hVev, hneg_slope,
        self_mem_nhdsWithin] with r hrV hrsl hrpos
      rw [mem_Ioi] at hrpos
      have hφneg : φ (x₀ + r • (-u)) < 0 := by
        have := mul_neg_of_neg_of_pos hrsl hrpos
        rwa [div_mul_cancel₀ _ hrpos.ne', sub_zero] at this
      exact (hch.symm ▸ ⟨hrV, hφneg⟩ : _ ∈ V ∩ Ω).2
    have h1 := hsign_out V₁ φ₁ u₁ hV₁ hx₀₁ hφ₁ hφ₁0 hgrad₁ hchart₁ rfl
    have h2 := hsign_in V₂ φ₂ u₂ hV₂ hx₀₂ hφ₂ hφ₂0 hgrad₂ hchart₂ rfl
    rw [hneg, neg_neg] at h2
    obtain ⟨r, hrnot, hrin⟩ := (h1.and h2).exists
    exact hrnot hrin

/-- Canonical outward unit normal of a `C¹` bounded defining domain `Ω` (supported on
`frontier Ω`, and `0` elsewhere). -/
def c1DefiningOutwardNormal (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  by
    classical
    exact if h : x ∈ frontier Ω ∧
        ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
          IsOpen V ∧ x ∈ V ∧ ContDiff ℝ 1 φ ∧ φ x = 0 ∧
            gradient φ x ≠ 0 ∧ V ∩ Ω = V ∩ {y | φ y < 0} then
      let φ := h.2.choose_spec.choose
      ‖gradient φ x‖⁻¹ • gradient φ x
    else 0

theorem c1DefiningOutwardNormal_of_notMem_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ frontier Ω) :
    c1DefiningOutwardNormal Ω x = 0 := by
  classical
  simp [c1DefiningOutwardNormal, hx]

/-- Formula for `c1DefiningOutwardNormal` in terms of any local `C¹` defining function
`(V, φ)`. -/
theorem c1DefiningOutwardNormal_eq_of_defining (hn : 2 ≤ n)
    {Ω V : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΩopen : IsOpen Ω) (hxfr : x ∈ frontier Ω)
    (hV : IsOpen V) (hxV : x ∈ V) (hφ : ContDiff ℝ 1 φ) (hφ0 : φ x = 0)
    (hgrad : gradient φ x ≠ 0) (hchart : V ∩ Ω = V ∩ {y | φ y < 0}) :
    c1DefiningOutwardNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  classical
  have hex : x ∈ frontier Ω ∧
      ∃ (V' : Set (EuclideanSpace ℝ (Fin n))) (φ' : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V' ∧ x ∈ V' ∧ ContDiff ℝ 1 φ' ∧ φ' x = 0 ∧
          gradient φ' x ≠ 0 ∧ V' ∩ Ω = V' ∩ {y | φ' y < 0} :=
    ⟨hxfr, V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩
  simp only [c1DefiningOutwardNormal, hex]
  obtain ⟨hV', hxV', hφ', _, hgrad', hchart'⟩ := hex.2.choose_spec.choose_spec
  exact normalized_gradient_eq_of_definingFunctions hn hΩopen hxfr
    hV' hxV' hφ' hgrad' hchart' hV hxV hφ hgrad hchart

/-- `c1DefiningOutwardNormal Ω x` has unit norm at every boundary point `x ∈ frontier Ω`. -/
@[simp]
theorem norm_c1DefiningOutwardNormal (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    ‖c1DefiningOutwardNormal Ω x‖ = 1 := by
  obtain ⟨V, φ, hV, hxV, hφ, hφ0, hgrad, hchart⟩ := hΩ.2.2 x hx
  rw [c1DefiningOutwardNormal_eq_of_defining hn hΩ.isOpen hx hV hxV hφ hφ0 hgrad hchart]
  have := norm_inv_smul_gradient_eq_one hgrad
  simpa using this

/-- `c1DefiningOutwardNormal Ω` is continuous along `frontier Ω`. -/
theorem continuousOn_c1DefiningOutwardNormal (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) :
    ContinuousOn (c1DefiningOutwardNormal Ω) (frontier Ω) := by
  intro x₀ hx₀
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hΩ.2.2 x₀ hx₀
  have hgrad_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
      (hφ.continuous_fderiv (by simp))
  have hnorm_cont : ContinuousAt (fun x ↦ ‖gradient φ x‖⁻¹ • gradient φ x) x₀ :=
    ((hgrad_cont.continuousAt.norm).inv₀ (norm_ne_zero_iff.mpr hgrad)).smul
      hgrad_cont.continuousAt
  refine hnorm_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have hopen_nbhd : IsOpen (V ∩ {x | gradient φ x ≠ 0}) :=
      hV.inter (isOpen_ne_fun hgrad_cont continuous_const)
    filter_upwards [nhdsWithin_le_nhds (hopen_nbhd.mem_nhds ⟨hx₀V, hgrad⟩),
      self_mem_nhdsWithin] with x ⟨hxV, hxgrad⟩ hxfr
    have hxφ0 : φ x = 0 := by
      have hnot : ¬ φ x < 0 := fun hlt ↦
        hxfr.2 (hΩ.isOpen.interior_eq.symm ▸ (hchart.symm ▸ ⟨hxV, hlt⟩ : x ∈ V ∩ Ω).2)
      have hle : φ x ≤ 0 := by
        by_contra hpos; push Not at hpos
        obtain ⟨y, ⟨hyV, hypos⟩, hyΩ⟩ :=
          mem_closure_iff.mp hxfr.1 _ (hV.inter (isOpen_lt continuous_const hφ.continuous))
            ⟨hxV, hpos⟩
        have hylt : φ y < 0 := (hchart ▸ ⟨hyV, hyΩ⟩ : y ∈ V ∩ {z | φ z < 0}).2
        change 0 < φ y at hypos; linarith
      linarith
    exact c1DefiningOutwardNormal_eq_of_defining hn hΩ.isOpen hxfr hV hxV hφ hxφ0 hxgrad hchart
  · exact c1DefiningOutwardNormal_eq_of_defining
      hn hΩ.isOpen hx₀ hV hx₀V hφ hφ0 hgrad hchart

/-- Surface measure on a `C¹` bounded defining domain in `ℝⁿ` (`n ≥ 2`) is finite. -/
theorem surfaceMeasure_c1DefiningDomain_lt_top (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1DefiningDomain n Ω) : surfaceMeasure Ω univ < ⊤ := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ E = n - 1 := finrank_euclideanSpace_fin
  have hfr_cpt : IsCompact (frontier Ω) := hΩ.isCompact_frontier
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x₀ ∈ U ∧ μHE[n - 1] (frontier Ω ∩ U) < ⊤ := by
    intro x₀ hx₀
    obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hΩ.2.2 x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, hg_cs, -, -, -, -, -, hmem_fr, -⟩ :=
      exists_c1GraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
    let U : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' normalCylinder a b
    refine ⟨U, e.symm.toHomeomorph.isOpenMap _ (isOpen_normalCylinder a b),
      ⟨0, zero_mem_normalCylinder ha hb, by rw [← hex, e.symm_apply_apply]⟩, ?_⟩
    have hsub : frontier Ω ∩ U ⊆
        (fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) '' Metric.ball (0 : E) b := by
      rintro x ⟨hxfr, z, hz, rfl⟩
      have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hz).mp hxfr
      have hsnd : (WithLp.ofLp z).2 ∈ Metric.ball (0 : E) b := by
        rw [Metric.mem_ball, dist_zero_right]; exact (mem_normalCylinder.mp hz).2.2
      refine ⟨(WithLp.ofLp z).2, hsnd, ?_⟩
      dsimp only; congr 1; rw [normalGraphEmbedding_eq]
      exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
    obtain ⟨K, hK⟩ :=
      (hg_cs.fderiv ℝ).exists_bound_of_continuous (hg_cd.continuous_fderiv (by simp))
    have hK_nn : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hglip : LipschitzWith ⟨K, hK_nn⟩ g :=
      lipschitzWith_of_nnNorm_fderiv_le (hg_cd.differentiable (by simp)) fun y ↦ by
        exact_mod_cast hK y
    have hle : μHE[n - 1] (frontier Ω ∩ U) ≤
        μHE[n - 1] ((fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) ''
          Metric.ball (0 : E) b) :=
      measure_mono hsub
    rw [← image_image, e.symm.isometry.euclideanHausdorffMeasure_image] at hle
    refine hle.trans_lt ?_
    have hlt_fin : μHE[Module.finrank ℝ E]
        (TauCeti.normalGraphEmbedding g '' Metric.ball (0 : E) b) < ⊤ :=
      (hglip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le
        (Metric.ball (0 : E) b)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
          Metric.isBounded_ball.measure_lt_top)
    simpa only [hfin] using hlt_fin
  choose U hU_open hxU hU_fin using hloc
  obtain ⟨t, ht⟩ := hfr_cpt.elim_finite_subcover (fun x : frontier Ω ↦ U x.1 x.2)
    (fun x ↦ hU_open x.1 x.2) fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  have hsub : frontier Ω ⊆ ⋃ x ∈ t, (frontier Ω ∩ U x.1 x.2) := fun x hx ↦ by
    obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨y, hyt, hx, hxy⟩
  rw [surfaceMeasure_def, Measure.restrict_apply_univ]
  exact (measure_mono hsub).trans_lt <| (measure_biUnion_finset_le t _).trans_lt <|
    ENNReal.sum_lt_top.mpr fun y _ ↦ hU_fin y.1 y.2

theorem isFiniteMeasure_surfaceMeasure_c1DefiningDomain (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1DefiningDomain n Ω) :
    IsFiniteMeasure (surfaceMeasure Ω) :=
  ⟨surfaceMeasure_c1DefiningDomain_lt_top hn hΩ⟩

/-- Every open ball centered at a boundary point of a `C¹` bounded defining domain (`n ≥ 2`) has
strictly positive surface measure. -/
theorem surfaceMeasure_c1DefiningDomain_ball_pos (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1DefiningDomain n Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    {r : ℝ} (hr : 0 < r) : 0 < surfaceMeasure Ω (Metric.ball x₀ r) := by
  let E := EuclideanSpace ℝ (Fin (n - 1))
  have hfin : Module.finrank ℝ E = n - 1 := finrank_euclideanSpace_fin
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hΩ.2.2 x₀ hx₀
  obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, -, -, -, -, hmem_fr, -⟩ :=
    exists_c1GraphChart_of_definingFunction hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart
  have he0 : e.symm 0 = x₀ := by rw [← hex, e.symm_apply_apply]
  have hng_cont : Continuous (TauCeti.normalGraphEmbedding g) :=
    continuous_normalGraphEmbedding hg_cd.continuous
  have hcont : Continuous (fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) :=
    e.symm.continuous.comp hng_cont
  have hng0 : TauCeti.normalGraphEmbedding g (0 : E) = 0 :=
    WithLp.ofLp_injective 2 (Prod.ext (by simp [hg0]) (by simp))
  have h0_eq : e.symm (TauCeti.normalGraphEmbedding g 0) = x₀ := by rw [hng0, he0]
  have h0_cyl : TauCeti.normalGraphEmbedding g (0 : E) ∈ normalCylinder a b := by
    rw [hng0]; exact zero_mem_normalCylinder ha hb
  have hU_open : IsOpen
      ((fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) ⁻¹' Metric.ball x₀ r ∩
        TauCeti.normalGraphEmbedding g ⁻¹' normalCylinder a b) :=
    (Metric.isOpen_ball.preimage hcont).inter ((isOpen_normalCylinder a b).preimage hng_cont)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open 0
    ⟨by simp [Metric.mem_ball, h0_eq, hr], h0_cyl⟩
  have hsub : (fun y : E ↦
        e.symm (TauCeti.normalGraphEmbedding g y)) '' Metric.ball (0 : E) δ ⊆
      Metric.ball x₀ r ∩ frontier Ω := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem := hδ_sub hy
    exact ⟨hmem.1, (hmem_fr _ hmem.2).mpr (by simp)⟩
  rw [surfaceMeasure_def, Measure.restrict_apply Metric.isOpen_ball.measurableSet]
  have hpos_vol : 0 < volume (Metric.ball (0 : E) δ) := Metric.measure_ball_pos volume 0 hδ
  refine hpos_vol.trans_le ?_
  have hgraph_le : volume (Metric.ball (0 : E) δ) ≤
      μHE[n - 1] (TauCeti.normalGraphEmbedding g '' Metric.ball (0 : E) δ) := by
    have h := TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image g
      (Metric.ball (0 : E) δ)
    rwa [hfin] at h
  have hisom_eq : μHE[n - 1] (TauCeti.normalGraphEmbedding g '' Metric.ball (0 : E) δ) =
      μHE[n - 1] ((fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) ''
        Metric.ball (0 : E) δ) := by
    have hcomp_img :
        (fun y : E ↦ e.symm (TauCeti.normalGraphEmbedding g y)) '' Metric.ball (0 : E) δ =
          e.symm '' (TauCeti.normalGraphEmbedding g '' Metric.ball (0 : E) δ) := by
      rw [image_image]
    rw [hcomp_img, e.symm.isometry.euclideanHausdorffMeasure_image]
  exact hgraph_le.trans (hisom_eq.le.trans (measure_mono hsub))


/-- Local `C¹` curve inside `frontier Ω` with prescribed tangent velocity orthogonal to the
outward unit normal at `x₀ ∈ frontier Ω`. -/
theorem exists_c1_frontier_curve (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1DefiningDomain n Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω)
    {τ : EuclideanSpace ℝ (Fin n)} (hτ : ⟪τ, c1DefiningOutwardNormal Ω x₀⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n),
      γ 0 = x₀ ∧ HasDerivAt γ τ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ frontier Ω) := by
  obtain ⟨V, φ, hV, hx₀V, hφ, hφ0, hgrad, hchart⟩ := hΩ.2.2 x₀ hx₀
  have hout :=
    c1DefiningOutwardNormal_eq_of_defining hn hΩ.isOpen hx₀ hV hx₀V hφ hφ0 hgrad hchart
  rw [hout, inner_smul_right, mul_eq_zero] at hτ
  have hτφ : ⟪τ, gradient φ x₀⟫_ℝ = 0 :=
    hτ.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hgrad))
  exact exists_c1_frontier_curve_of_defining hn hΩ.isOpen hV hx₀V hφ hφ0 hgrad hchart hτφ

end C1GaussGreen

end SmoothBoundary

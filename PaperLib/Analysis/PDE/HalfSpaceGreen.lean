module

public import PaperLib.Analysis.PDE.PolyharmonicGreen

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Polyharmonic Green Identities and Variational Minimality on the Upper Half-Space

Develops first-, second-, and higher-order polyharmonic Green identities, Dirichlet orthogonality,
and variational minimality on the Euclidean vertical upper half-space
`verticalUpperHalfSpace n = {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z (Fin.last n)}` under
global integrability and vertical decay at infinity (without compact-support restrictions).

## Main declarations

- `TauCeti.PDE.verticalUpperHalfSpace`, `TauCeti.PDE.verticalUpperHalfSpace_def`,
  `TauCeti.PDE.mem_verticalUpperHalfSpace_iff`, `TauCeti.PDE.isOpen_verticalUpperHalfSpace`,
  `TauCeti.PDE.measurableSet_verticalUpperHalfSpace`.
- `TauCeti.PDE.halfSpaceSlice`, `TauCeti.PDE.halfSpaceSlice_last`,
  `TauCeti.PDE.halfSpaceSlice_castSucc`.
- `TauCeti.PDE.HalfSpaceGreenFirst`, `TauCeti.PDE.halfSpaceGreenFirst_iff`,
  `TauCeti.PDE.HalfSpaceGreenPair`, `TauCeti.PDE.halfSpaceGreenPair_iff`.
- `TauCeti.PDE.green_first_identity_upperHalfSpace`,
  `TauCeti.PDE.green_second_identity_upperHalfSpace`.
- `TauCeti.PDE.integral_upperHalfSpace_polyharmonicGradInner`,
  `TauCeti.PDE.integral_upperHalfSpace_polyharmonicGradInner_eq_zero`,
  `TauCeti.PDE.integral_upperHalfSpace_polyharmonicGradSq_ge`.
- `TauCeti.PDE.halfSpaceGreenPair_gaussianExp`,
  `TauCeti.PDE.not_halfSpaceGreenFirst_verticalCoord`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

private lemma withTop_add_le (a b c : ℕ) (h : a + b ≤ c) :
    (a : WithTop ℕ∞) + (b : WithTop ℕ∞) ≤ (c : WithTop ℕ∞) := by
  rw [show (a : WithTop ℕ∞) + (b : WithTop ℕ∞) = ((a + b : ℕ) : WithTop ℕ∞) by push_cast; rfl]
  exact_mod_cast h

/-! ### 1. Upper Half-Space Geometry and Slice Decomposition -/

section UpperHalfSpaceGeometry

/-- The open vertical upper half-space
`{z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z (Fin.last n)}`. -/
def verticalUpperHalfSpace (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {z | 0 < z (Fin.last n)}

theorem verticalUpperHalfSpace_def (n : ℕ) :
    verticalUpperHalfSpace n = {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 < z (Fin.last n)} := rfl

@[simp, grind =]
theorem mem_verticalUpperHalfSpace_iff {n : ℕ} {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ verticalUpperHalfSpace n ↔ 0 < z (Fin.last n) := Iff.rfl

theorem isOpen_verticalUpperHalfSpace (n : ℕ) : IsOpen (verticalUpperHalfSpace n) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous

theorem measurableSet_verticalUpperHalfSpace (n : ℕ) : MeasurableSet (verticalUpperHalfSpace n) :=
  (isOpen_verticalUpperHalfSpace n).measurableSet

/-- Slice embedding `(x, y) ↦ (x₀, …, x_{n-1}, y)` from `EuclideanSpace ℝ (Fin n)` at height `y`
into `EuclideanSpace ℝ (Fin (n + 1))`. -/
def halfSpaceSlice (n : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    ((Fin.last n).insertNth (α := fun _ ↦ ℝ) y (EuclideanSpace.equiv (Fin n) ℝ x))

theorem halfSpaceSlice_def (n : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceSlice n y x = (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      ((Fin.last n).insertNth (α := fun _ ↦ ℝ) y (EuclideanSpace.equiv (Fin n) ℝ x)) := rfl

@[simp, grind =]
theorem halfSpaceSlice_last (n : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceSlice n y x (Fin.last n) = y :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) (Fin.last n) y _

@[simp, grind =]
theorem halfSpaceSlice_castSucc (n : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    halfSpaceSlice n y x i.castSucc = x i := by
  rw [← congrFun Fin.succAbove_last i]
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) (Fin.last n) y _ i

private def halfSpaceTangCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := halfSpaceSlice n 0
      map_add' := fun a b ↦ by
        ext j; by_cases hj : j = Fin.last n
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp
      map_smul' := fun c a ↦ by
        ext j; by_cases hj : j = Fin.last n
        · subst hj; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp }

private lemma halfSpaceTangCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceTangCLM n x = halfSpaceSlice n 0 x := rfl

private lemma halfSpaceSlice_eq_add_tangCLM (n : ℕ) (y : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    halfSpaceSlice n y x = halfSpaceSlice n y 0 + halfSpaceTangCLM n x := by
  ext j; by_cases hj : j = Fin.last n
  · subst hj; simp [halfSpaceTangCLM_apply]
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; simp [halfSpaceTangCLM_apply]

private def halfSpaceProdEquiv (n : ℕ) :
    ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
  ((MeasurableEquiv.refl ℝ).prodCongr
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm.trans
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toHomeomorph.toMeasurableEquiv)

private lemma volume_preserving_halfSpaceProdEquiv (n : ℕ) :
    MeasurePreserving (halfSpaceProdEquiv n) volume volume :=
  ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm).comp
    ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n)))

private lemma preimage_halfSpaceProdEquiv (n : ℕ) :
    (halfSpaceProdEquiv n) ⁻¹' verticalUpperHalfSpace n = Ioi (0 : ℝ) ×ˢ Set.univ := by
  ext ⟨y, x⟩; change 0 < halfSpaceSlice n y x (Fin.last n) ↔ _; simp

private lemma setIntegral_upperHalfSpace_eq_prod {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ z in verticalUpperHalfSpace n, f z =
      ∫ p : ℝ × EuclideanSpace ℝ (Fin n), f (halfSpaceSlice n p.1 p.2)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [← (volume_preserving_halfSpaceProdEquiv n).setIntegral_preimage_emb
    (halfSpaceProdEquiv n).measurableEmbedding f (verticalUpperHalfSpace n),
    preimage_halfSpaceProdEquiv,
    show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).restrict (Ioi (0 : ℝ) ×ˢ Set.univ) =
      (volume.restrict (Ioi (0 : ℝ))).prod volume by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
  rfl

private lemma integrableOn_upperHalfSpace_iff_prod {n : ℕ}
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    IntegrableOn f (verticalUpperHalfSpace n) volume ↔
      Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f (halfSpaceSlice n p.1 p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have h1 := (volume_preserving_halfSpaceProdEquiv n).integrableOn_comp_preimage
    (halfSpaceProdEquiv n).measurableEmbedding (f := f) (s := verticalUpperHalfSpace n)
  rw [preimage_halfSpaceProdEquiv] at h1
  rw [← h1, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

private lemma hasDerivAt_halfSpaceSlice_normal {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (halfSpaceSlice n y x)) :
    HasDerivAt (fun t ↦ f (halfSpaceSlice n t x))
      (partialDeriv (Fin.last n) f (halfSpaceSlice n y x)) y := by
  have hfun : (fun t ↦ halfSpaceSlice n t x) =
      fun t ↦ halfSpaceSlice n 0 x + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    funext t; ext j; by_cases hj : j = Fin.last n
    · subst hj; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      simp only [halfSpaceSlice_castSucc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change x i = x i + t * Pi.single (M := fun _ ↦ ℝ) (Fin.last n) (1 : ℝ) i.castSucc
      simp [Fin.castSucc_ne_last]
  exact hf.hasFDerivAt.comp_hasDerivAt y (hfun ▸ by
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id y).smul_const (EuclideanSpace.single (Fin.last n) (1 : ℝ))).const_add _)

private lemma hasFDerivAt_halfSpaceSlice_tangent {n : ℕ} {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {y : ℝ} {x : EuclideanSpace ℝ (Fin n)} (i : Fin n)
    (hf : DifferentiableAt ℝ f (halfSpaceSlice n y x)) :
    fderiv ℝ (fun z ↦ f (halfSpaceSlice n y z)) x (EuclideanSpace.single i 1) =
      partialDeriv i.castSucc f (halfSpaceSlice n y x) := by
  have haff : HasFDerivAt (fun z ↦ halfSpaceSlice n y z) (halfSpaceTangCLM n) x := by
    rw [show (fun z ↦ halfSpaceSlice n y z) = fun z ↦ halfSpaceSlice n y 0 + halfSpaceTangCLM n z
      from funext (halfSpaceSlice_eq_add_tangCLM n y)]
    exact (halfSpaceTangCLM n).hasFDerivAt.const_add _
  have hcomp : HasFDerivAt (fun z ↦ f (halfSpaceSlice n y z))
      ((fderiv ℝ f (halfSpaceSlice n y x)).comp (halfSpaceTangCLM n)) x :=
    hf.hasFDerivAt.comp x haff
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, partialDeriv_apply]
  congr 1; ext j; rw [halfSpaceTangCLM_apply]
  by_cases hj : j = Fin.last n
  · subst hj; rw [halfSpaceSlice_last]
    change (0 : ℝ) = Pi.single (M := fun _ ↦ ℝ) i.castSucc (1 : ℝ) (Fin.last n)
    simp [(Fin.castSucc_ne_last i).symm]
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj; rw [halfSpaceSlice_castSucc]
    change Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ) k =
      Pi.single (M := fun _ ↦ ℝ) i.castSucc (1 : ℝ) k.castSucc
    simp [Pi.single_apply, Fin.castSucc_inj]

end UpperHalfSpaceGeometry

/-! ### 2. Green's First and Second Identities on the Upper Half-Space -/

section UpperHalfSpaceGreen

/-- Integrability and vertical decay conditions ensuring Green's first identity for `(v, u)` on
the upper half-space `ℝ^{n+1}_+` without compact support. -/
def HalfSpaceGreenFirst {n : ℕ} (v u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  (∀ i : Fin n,
    IntegrableOn (fun z ↦ v z * partialDeriv i.castSucc u z) (verticalUpperHalfSpace n) volume) ∧
  (∀ i : Fin (n + 1),
    IntegrableOn (fun z ↦ partialDeriv i v z * partialDeriv i u z)
      (verticalUpperHalfSpace n) volume) ∧
  (∀ i : Fin (n + 1),
    IntegrableOn (fun z ↦ v z * partialDeriv i (partialDeriv i u) z)
      (verticalUpperHalfSpace n) volume) ∧
  (∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
    Tendsto (fun y : ℝ ↦ v (halfSpaceSlice n y x) *
      partialDeriv (Fin.last n) u (halfSpaceSlice n y x)) atTop (𝓝 0))

theorem halfSpaceGreenFirst_iff {n : ℕ} (v u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    HalfSpaceGreenFirst v u ↔
      (∀ i : Fin n,
        IntegrableOn (fun z ↦ v z * partialDeriv i.castSucc u z)
          (verticalUpperHalfSpace n) volume) ∧
      (∀ i : Fin (n + 1),
        IntegrableOn (fun z ↦ partialDeriv i v z * partialDeriv i u z)
          (verticalUpperHalfSpace n) volume) ∧
      (∀ i : Fin (n + 1),
        IntegrableOn (fun z ↦ v z * partialDeriv i (partialDeriv i u) z)
          (verticalUpperHalfSpace n) volume) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume,
        Tendsto (fun y : ℝ ↦ v (halfSpaceSlice n y x) *
          partialDeriv (Fin.last n) u (halfSpaceSlice n y x)) atTop (𝓝 0)) := Iff.rfl

/-- Symmetric integrability, boundary integrability, and vertical decay conditions ensuring Green's
second identity for `(w, u)` on `ℝ^{n+1}_+` without compact support. -/
def HalfSpaceGreenPair {n : ℕ} (w u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) : Prop :=
  HalfSpaceGreenFirst w u ∧ HalfSpaceGreenFirst u w ∧
  Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
    w (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x)) ∧
  Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
    u (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) w (halfSpaceSlice n 0 x))

theorem halfSpaceGreenPair_iff {n : ℕ} (w u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    HalfSpaceGreenPair w u ↔
      HalfSpaceGreenFirst w u ∧ HalfSpaceGreenFirst u w ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        w (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x)) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        u (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) w (halfSpaceSlice n 0 x)) := Iff.rfl

private lemma integrableOn_upperHalfSpace_mul_laplacian {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {v u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u U)
    (hdec : HalfSpaceGreenFirst v u) :
    IntegrableOn (fun z ↦ v z * Δ u z) (verticalUpperHalfSpace n) volume :=
  IntegrableOn.congr_fun (integrable_finsetSum Finset.univ fun i _ ↦ hdec.2.2.1 i)
    (fun z hz ↦ by
      rw [laplacian_eq_sum_partialDeriv_of_contDiffAt
        (hu.contDiffAt (hU.mem_nhds (hsub (le_of_lt (mem_verticalUpperHalfSpace_iff.mp hz))))),
        Finset.mul_sum]) (measurableSet_verticalUpperHalfSpace n)

/-- **Green's first identity on the open upper half-space `ℝ^{n+1}_+`** under integrability and
vertical decay at infinity (without compact support). -/
theorem green_first_identity_upperHalfSpace {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U) (hdec : HalfSpaceGreenFirst v u) :
    ∫ z in verticalUpperHalfSpace n, ⟪∇ v z, ∇ u z⟫_ℝ =
      -(∫ z in verticalUpperHalfSpace n, v z * Δ u z) -
        ∫ x : EuclideanSpace ℝ (Fin n),
          v (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x) := by
  obtain ⟨hint_prod, hint_grad, hint_lap, hdecay⟩ := hdec
  have hinner : ∀ z ∈ verticalUpperHalfSpace n,
      ⟪∇ v z, ∇ u z⟫_ℝ = ∑ i : Fin (n + 1), partialDeriv i v z * partialDeriv i u z := fun z _ ↦ by
    rw [← spatialGrad_eq_gradient, ← spatialGrad_eq_gradient,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, spatialGrad_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hlap : ∀ z ∈ verticalUpperHalfSpace n,
      v z * Δ u z = ∑ i : Fin (n + 1), v z * partialDeriv i (partialDeriv i u) z := fun z hz ↦ by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt
      (hu.contDiffAt (hU.mem_nhds (hsub (le_of_lt (mem_verticalUpperHalfSpace_iff.mp hz))))),
      Finset.mul_sum]
  rw [setIntegral_congr_fun (measurableSet_verticalUpperHalfSpace n) hinner,
    setIntegral_congr_fun (measurableSet_verticalUpperHalfSpace n) hlap,
    integral_finsetSum _ fun i _ ↦ hint_grad i, integral_finsetSum _ fun i _ ↦ hint_lap i,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have htang : ∀ i : Fin n,
      ∫ z in verticalUpperHalfSpace n, partialDeriv i.castSucc v z * partialDeriv i.castSucc u z =
        -(∫ z in verticalUpperHalfSpace n,
            v z * partialDeriv i.castSucc (partialDeriv i.castSucc u) z) := fun i ↦ by
    have hprod_p := (integrableOn_upperHalfSpace_iff_prod _).mp (hint_prod i)
    have hgrad_p := (integrableOn_upperHalfSpace_iff_prod _).mp (hint_grad i.castSucc)
    have hlap_p := (integrableOn_upperHalfSpace_iff_prod _).mp (hint_lap i.castSucc)
    rw [setIntegral_upperHalfSpace_eq_prod, setIntegral_upperHalfSpace_eq_prod,
      integral_prod _ hgrad_p, integral_prod _ hlap_p, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod_p.prod_right_ae,
      hgrad_p.prod_right_ae, hlap_p.prod_right_ae] with y hy hpy hgy hly
    have hmem : ∀ x, halfSpaceSlice n y x ∈ U := fun x ↦ hsub (by simp [(mem_Ioi.mp hy).le])
    have haff : ∀ x, DifferentiableAt ℝ (fun z ↦ halfSpaceSlice n y z) x := fun x ↦ by
      rw [show (fun z ↦ halfSpaceSlice n y z) = fun z ↦ halfSpaceSlice n y 0 + halfSpaceTangCLM n z
        from funext (halfSpaceSlice_eq_add_tangCLM n y)]
      exact ((halfSpaceTangCLM n).hasFDerivAt.const_add _).differentiableAt
    have hdv : ∀ x, fderiv ℝ (fun z ↦ v (halfSpaceSlice n y z)) x (EuclideanSpace.single i 1) =
        partialDeriv i.castSucc v (halfSpaceSlice n y x) := fun x ↦
      hasFDerivAt_halfSpaceSlice_tangent i
        ((hv.contDiffAt (hU.mem_nhds (hmem x))).differentiableAt one_ne_zero)
    have hdu : ∀ x, fderiv ℝ (fun z ↦ partialDeriv i.castSucc u (halfSpaceSlice n y z)) x
        (EuclideanSpace.single i 1) =
        partialDeriv i.castSucc (partialDeriv i.castSucc u) (halfSpaceSlice n y x) := fun x ↦
      hasFDerivAt_halfSpaceSlice_tangent i
        ((ContDiffAt.partialDeriv (hu.contDiffAt (hU.mem_nhds (hmem x))) (m := 1)
          (by norm_num) i.castSucc).differentiableAt one_ne_zero)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (f := fun z ↦ v (halfSpaceSlice n y z))
      (g := fun z ↦ partialDeriv i.castSucc u (halfSpaceSlice n y z))
      (v := EuclideanSpace.single i 1)
      (by simpa only [hdv] using hgy) (by simpa only [hdu] using hly) hpy
      (fun x _ ↦ ((hv.contDiffAt (hU.mem_nhds (hmem x))).differentiableAt one_ne_zero).comp _
        (haff x))
      (fun x _ ↦ ((ContDiffAt.partialDeriv (hu.contDiffAt (hU.mem_nhds (hmem x))) (m := 1)
        (by norm_num) i.castSucc).differentiableAt one_ne_zero).comp _ (haff x))
    simp only [hdv, hdu] at hibp; linarith
  have hnorm : ∫ z in verticalUpperHalfSpace n,
        partialDeriv (Fin.last n) v z * partialDeriv (Fin.last n) u z =
      -(∫ z in verticalUpperHalfSpace n,
          v z * partialDeriv (Fin.last n) (partialDeriv (Fin.last n) u) z) -
      ∫ x : EuclideanSpace ℝ (Fin n),
        v (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x) := by
    have hgrad_p := (integrableOn_upperHalfSpace_iff_prod _).mp (hint_grad (Fin.last n))
    have hlap_p := (integrableOn_upperHalfSpace_iff_prod _).mp (hint_lap (Fin.last n))
    have hsum_p : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        partialDeriv (Fin.last n) v (halfSpaceSlice n p.1 p.2) *
          partialDeriv (Fin.last n) u (halfSpaceSlice n p.1 p.2) +
        v (halfSpaceSlice n p.1 p.2) *
          partialDeriv (Fin.last n) (partialDeriv (Fin.last n) u) (halfSpaceSlice n p.1 p.2))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := hgrad_p.add hlap_p
    rw [setIntegral_upperHalfSpace_eq_prod, setIntegral_upperHalfSpace_eq_prod]
    have hsum_int : (∫ p : ℝ × EuclideanSpace ℝ (Fin n),
          (partialDeriv (Fin.last n) v (halfSpaceSlice n p.1 p.2) *
              partialDeriv (Fin.last n) u (halfSpaceSlice n p.1 p.2) +
            v (halfSpaceSlice n p.1 p.2) *
              partialDeriv (Fin.last n) (partialDeriv (Fin.last n) u) (halfSpaceSlice n p.1 p.2))
          ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) =
        -(∫ x : EuclideanSpace ℝ (Fin n),
          v (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x)) := by
      rw [integral_prod_symm _ hsum_p, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hsum_p.prod_left_ae, hdecay] with x hx_int hx_dec
      have hderiv : ∀ y ∈ Ici (0 : ℝ),
          HasDerivAt (fun t ↦ v (halfSpaceSlice n t x) *
              partialDeriv (Fin.last n) u (halfSpaceSlice n t x))
            (partialDeriv (Fin.last n) v (halfSpaceSlice n y x) *
                partialDeriv (Fin.last n) u (halfSpaceSlice n y x) +
              v (halfSpaceSlice n y x) *
                partialDeriv (Fin.last n) (partialDeriv (Fin.last n) u)
                  (halfSpaceSlice n y x)) y := fun y hy ↦
        (hasDerivAt_halfSpaceSlice_normal ((hv.contDiffAt (hU.mem_nhds (hsub
          (by simp [mem_Ici.mp hy])))).differentiableAt one_ne_zero)).mul
          (hasDerivAt_halfSpaceSlice_normal ((ContDiffAt.partialDeriv
            (hu.contDiffAt (hU.mem_nhds (hsub (by simp [mem_Ici.mp hy]))))
            (m := 1) (by norm_num) (Fin.last n)).differentiableAt one_ne_zero))
      simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hx_int hx_dec
    rw [integral_add hgrad_p hlap_p] at hsum_int; linarith
  have htsum : (∑ i : Fin n, ∫ z in verticalUpperHalfSpace n,
        partialDeriv i.castSucc v z * partialDeriv i.castSucc u z) =
      -(∑ i : Fin n, ∫ z in verticalUpperHalfSpace n,
        v z * partialDeriv i.castSucc (partialDeriv i.castSucc u) z) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ htang i
  rw [htsum, hnorm]; ring

/-- **Green's second identity on the open upper half-space `ℝ^{n+1}_+`** under integrability and
vertical decay at infinity (without compact support). -/
theorem green_second_identity_upperHalfSpace {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) (hpair : HalfSpaceGreenPair u v) :
    ∫ z in verticalUpperHalfSpace n, (u z * Δ v z - Δ u z * v z) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x) * v (halfSpaceSlice n 0 x) -
          u (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) v (halfSpaceSlice n 0 x)) := by
  obtain ⟨h1d, h2d, hb1, hb2⟩ := hpair
  have h1 := green_first_identity_upperHalfSpace hU hsub hv (hu.of_le (by norm_num)) h1d
  have h2 := green_first_identity_upperHalfSpace hU hsub hu (hv.of_le (by norm_num)) h2d
  have hsymm : ∫ z in verticalUpperHalfSpace n, ⟪∇ u z, ∇ v z⟫_ℝ =
      ∫ z in verticalUpperHalfSpace n, ⟪∇ v z, ∇ u z⟫_ℝ :=
    setIntegral_congr_fun (measurableSet_verticalUpperHalfSpace n) fun _ _ ↦ real_inner_comm _ _
  have hint_Δuv : IntegrableOn (fun z ↦ Δ u z * v z) (verticalUpperHalfSpace n) volume :=
    IntegrableOn.congr_fun (integrableOn_upperHalfSpace_mul_laplacian hU hsub hu h2d)
      (fun _ _ ↦ mul_comm _ _) (measurableSet_verticalUpperHalfSpace n)
  have hlhs : ∫ z in verticalUpperHalfSpace n, (u z * Δ v z - Δ u z * v z) =
      (∫ z in verticalUpperHalfSpace n, u z * Δ v z) -
        ∫ z in verticalUpperHalfSpace n, v z * Δ u z := by
    rw [integral_sub (integrableOn_upperHalfSpace_mul_laplacian hU hsub hv h1d) hint_Δuv]
    congr 1
    exact setIntegral_congr_fun (measurableSet_verticalUpperHalfSpace n) fun _ _ ↦ mul_comm _ _
  have hrhs : (∫ x : EuclideanSpace ℝ (Fin n),
        (partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x) * v (halfSpaceSlice n 0 x) -
          u (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) v (halfSpaceSlice n 0 x))) =
      (∫ x : EuclideanSpace ℝ (Fin n),
        v (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) u (halfSpaceSlice n 0 x)) -
      ∫ x : EuclideanSpace ℝ (Fin n),
        u (halfSpaceSlice n 0 x) * partialDeriv (Fin.last n) v (halfSpaceSlice n 0 x) := by
    rw [integral_sub (hb2.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)) hb1]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [hlhs, hrhs]; linarith

end UpperHalfSpaceGreen

/-! ### 3. Iterated Polyharmonic Green Identity and Variational Minimality on the Half-Space -/

section UpperHalfSpacePolyharmonic

private lemma integral_upperHalfSpace_iteratedLaplacian_shift {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {w u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (q r : ℕ)
    (hw : ContDiffOn ℝ (2 * q : ℕ) w U) (hu : ContDiffOn ℝ (2 * (r + q) : ℕ) u U)
    (hpairs : ∀ j < q,
      HalfSpaceGreenPair (iteratedLaplacian j w) (iteratedLaplacian (r + q - 1 - j) u)) :
    ∫ z in verticalUpperHalfSpace n, iteratedLaplacian q w z * iteratedLaplacian r u z =
      (∫ z in verticalUpperHalfSpace n, w z * iteratedLaplacian (r + q) u z) +
        ∑ j ∈ Finset.range q,
          ∫ x : EuclideanSpace ℝ (Fin n),
            (iteratedLaplacian j w (halfSpaceSlice n 0 x) *
                partialDeriv (Fin.last n) (iteratedLaplacian (r + q - 1 - j) u)
                  (halfSpaceSlice n 0 x) -
              partialDeriv (Fin.last n) (iteratedLaplacian j w) (halfSpaceSlice n 0 x) *
                iteratedLaplacian (r + q - 1 - j) u (halfSpaceSlice n 0 x)) := by
  induction q generalizing r with
  | zero => simp
  | succ q ih =>
    have hwq : ContDiffOn ℝ 2 (iteratedLaplacian q w) U :=
      hw.iteratedLaplacian hU (withTop_add_le 2 (2 * q) (2 * (q + 1)) (by omega))
    have hur : ContDiffOn ℝ 2 (iteratedLaplacian r u) U :=
      hu.iteratedLaplacian hU (withTop_add_le 2 (2 * r) (2 * (r + (q + 1))) (by omega))
    have hpt := hpairs q (Nat.lt_succ_self q)
    rw [show r + (q + 1) - 1 - q = r by omega] at hpt
    have hG2 := green_second_identity_upperHalfSpace hU hsub hwq hur hpt
    have hint1 := integrableOn_upperHalfSpace_mul_laplacian hU hsub hur hpt.1
    have hint2 : IntegrableOn (fun z ↦ Δ (iteratedLaplacian q w) z * iteratedLaplacian r u z)
        (verticalUpperHalfSpace n) volume :=
      IntegrableOn.congr_fun (integrableOn_upperHalfSpace_mul_laplacian hU hsub hwq hpt.2.1)
        (fun _ _ ↦ mul_comm _ _) (measurableSet_verticalUpperHalfSpace n)
    rw [integral_sub hint1 hint2] at hG2
    have hneg : (∫ x : EuclideanSpace ℝ (Fin n),
          (iteratedLaplacian q w (halfSpaceSlice n 0 x) *
              partialDeriv (Fin.last n) (iteratedLaplacian r u) (halfSpaceSlice n 0 x) -
            partialDeriv (Fin.last n) (iteratedLaplacian q w) (halfSpaceSlice n 0 x) *
              iteratedLaplacian r u (halfSpaceSlice n 0 x))) =
        -(∫ x : EuclideanSpace ℝ (Fin n),
          (partialDeriv (Fin.last n) (iteratedLaplacian q w) (halfSpaceSlice n 0 x) *
              iteratedLaplacian r u (halfSpaceSlice n 0 x) -
            iteratedLaplacian q w (halfSpaceSlice n 0 x) *
              partialDeriv (Fin.last n) (iteratedLaplacian r u) (halfSpaceSlice n 0 x))) := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have hstep : ∫ z in verticalUpperHalfSpace n,
          iteratedLaplacian (q + 1) w z * iteratedLaplacian r u z =
        (∫ z in verticalUpperHalfSpace n, iteratedLaplacian q w z * iteratedLaplacian (r + 1) u z) +
        ∫ x : EuclideanSpace ℝ (Fin n),
          (iteratedLaplacian q w (halfSpaceSlice n 0 x) *
              partialDeriv (Fin.last n) (iteratedLaplacian r u) (halfSpaceSlice n 0 x) -
            partialDeriv (Fin.last n) (iteratedLaplacian q w) (halfSpaceSlice n 0 x) *
              iteratedLaplacian r u (halfSpaceSlice n 0 x)) := by
      simp only [iteratedLaplacian_succ] at *; linarith
    have hih := ih (r + 1) (hw.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * (q + 1))))
      ((by omega : 2 * (r + 1 + q) = 2 * (r + (q + 1))) ▸ hu) fun j hj ↦ by
        rw [show r + 1 + q - 1 - j = r + (q + 1) - 1 - j by omega]
        exact hpairs j (Nat.lt_succ_of_lt hj)
    rw [hstep, hih, Finset.sum_range_succ, add_assoc,
      show r + 1 + q = r + (q + 1) by omega, show r + (q + 1) - 1 - q = r by omega]

/-- **Higher-order polyharmonic Green identity on the upper half-space `ℝ^{n+1}_+`** under
integrability and vertical decay at infinity (without compact support). -/
theorem integral_upperHalfSpace_polyharmonicGradInner {n : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {w u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hw : ContDiffOn ℝ (m + 1 : ℕ) w U) (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U)
    (hmid_even : Even m →
      HalfSpaceGreenFirst (iteratedLaplacian (m / 2) w) (iteratedLaplacian (m / 2) u))
    (hpairs : ∀ j < (m + 1) / 2,
      HalfSpaceGreenPair (iteratedLaplacian j w) (iteratedLaplacian (m - j) u)) :
    ∫ z in verticalUpperHalfSpace n, polyharmonicGradInner (m + 1) w u z =
      (-1 : ℝ) ^ (m + 1) *
        (∫ z in verticalUpperHalfSpace n, w z * iteratedLaplacian (m + 1) u z) -
      (if Even m then
        ∫ x : EuclideanSpace ℝ (Fin n),
          iteratedLaplacian (m / 2) w (halfSpaceSlice n 0 x) *
            partialDeriv (Fin.last n) (iteratedLaplacian (m / 2) u) (halfSpaceSlice n 0 x)
      else 0) +
      (-1 : ℝ) ^ (m + 1) *
        ∑ j ∈ Finset.range ((m + 1) / 2),
          ∫ x : EuclideanSpace ℝ (Fin n),
            (iteratedLaplacian j w (halfSpaceSlice n 0 x) *
                partialDeriv (Fin.last n) (iteratedLaplacian (m - j) u) (halfSpaceSlice n 0 x) -
              partialDeriv (Fin.last n) (iteratedLaplacian j w) (halfSpaceSlice n 0 x) *
                iteratedLaplacian (m - j) u (halfSpaceSlice n 0 x)) := by
  rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
  · have hsign : (-1 : ℝ) ^ (2 * q + 1) = -1 := Odd.neg_one_pow (odd_two_mul_add_one q)
    simp only [polyharmonicGradInner_two_mul_add_one, even_two_mul, ite_true,
      show 2 * q / 2 = q by omega, show (2 * q + 1) / 2 = q by omega, hsign]
    have hmid := hmid_even (even_two_mul q)
    rw [show 2 * q / 2 = q by omega] at hmid
    rw [green_first_identity_upperHalfSpace hU hsub
        (hu.iteratedLaplacian hU (withTop_add_le 2 (2 * q) (2 * (2 * q) + 2) (by omega)))
        (hw.iteratedLaplacian hU (withTop_add_le 1 (2 * q) (2 * q + 1) (by omega))) hmid,
      ← iteratedLaplacian_succ q u,
      integral_upperHalfSpace_iteratedLaplacian_shift hU hsub q (q + 1)
        (hw.of_le (by exact_mod_cast (by omega : 2 * q ≤ 2 * q + 1)))
        ((by omega : 2 * (q + 1 + q) = 2 * (2 * q) + 2) ▸ hu)
        (fun j hj ↦ by rw [show q + 1 + q - 1 - j = 2 * q - j by omega]; exact hpairs j (by omega)),
      show q + 1 + q = 2 * q + 1 by omega]
    simp only [Nat.add_sub_cancel]; ring
  · have hodd : ¬ Even (2 * q + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one q
    have hsign : (-1 : ℝ) ^ (2 * q + 1 + 1) = 1 := Even.neg_one_pow ⟨q + 1, by omega⟩
    have hm1 : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
    simp only [hodd, ite_false, show (2 * q + 1 + 1) / 2 = q + 1 by omega, hsign, sub_zero, one_mul]
    rw [hm1, show polyharmonicGradInner (2 * (q + 1)) w u =
        fun z ↦ iteratedLaplacian (q + 1) w z * iteratedLaplacian (q + 1) u z from
          funext fun z ↦ polyharmonicGradInner_two_mul (q + 1) w u z,
      integral_upperHalfSpace_iteratedLaplacian_shift hU hsub (q + 1) (q + 1)
        (hm1.symm ▸ hw) ((by omega : 2 * (q + 1 + (q + 1)) = 2 * (2 * q + 1) + 2) ▸ hu)
        (fun j hj ↦ by
          rw [show q + 1 + (q + 1) - 1 - j = 2 * q + 1 - j by omega]; exact hpairs j (by omega)),
      show q + 1 + (q + 1) = 2 * (q + 1) by omega]
    simp only [show 2 * (q + 1) - 1 = 2 * q + 1 by omega]

/-- **Polyharmonic Dirichlet orthogonality on the upper half-space `ℝ^{n+1}_+`.** -/
theorem integral_upperHalfSpace_polyharmonicGradInner_eq_zero {n : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ z ∈ verticalUpperHalfSpace n, iteratedLaplacian (m + 1) u z = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      iteratedLaplacian k v (halfSpaceSlice n 0 x) =
        iteratedLaplacian k u (halfSpaceSlice n 0 x))
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      partialDeriv (Fin.last n) (iteratedLaplacian k v) (halfSpaceSlice n 0 x) =
        partialDeriv (Fin.last n) (iteratedLaplacian k u) (halfSpaceSlice n 0 x))
    (hmid_even : Even m →
      HalfSpaceGreenFirst (iteratedLaplacian (m / 2) (v - u)) (iteratedLaplacian (m / 2) u))
    (hpairs : ∀ j < (m + 1) / 2,
      HalfSpaceGreenPair (iteratedLaplacian j (v - u)) (iteratedLaplacian (m - j) u)) :
    ∫ z in verticalUpperHalfSpace n, polyharmonicGradInner (m + 1) (v - u) u z = 0 := by
  have hu1 : ContDiffOn ℝ (m + 1 : ℕ) u U :=
    hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))
  have hG := integral_upperHalfSpace_polyharmonicGradInner m hU hsub (w := v - u)
    (hv.sub hu1) hu hmid_even hpairs
  have hzero : ∫ z in verticalUpperHalfSpace n, (v - u) z * iteratedLaplacian (m + 1) u z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hpoly z hz, mul_zero]
  have hwD : ∀ k, 2 * k ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      iteratedLaplacian k (v - u) (halfSpaceSlice n 0 x) = 0 := fun k hk x ↦
    iteratedLaplacian_sub_eq_zero_of_eq hU hu1 hv (hsub (by simp)) hk (hD k hk x)
  have hwN : ∀ k, 2 * k + 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      partialDeriv (Fin.last n) (iteratedLaplacian k (v - u)) (halfSpaceSlice n 0 x) = 0 :=
    fun k hk x ↦ by
      have hxU := hU.mem_nhds (hsub (by simp : halfSpaceSlice n 0 x ∈ _))
      have hle : ((2 * k : ℕ) : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : 2 * k ≤ m + 1)
      have h1 := withTop_add_le 1 (2 * k) (m + 1) (by omega)
      rw [partialDeriv_congr_nhds (Fin.last n)
        (iteratedLaplacian_sub_nhds (m := k) ((hv.contDiffAt hxU).of_le hle)
          ((hu1.contDiffAt hxU).of_le hle))]
      change partialDeriv (Fin.last n)
        (fun y ↦ iteratedLaplacian k v y - iteratedLaplacian k u y) (halfSpaceSlice n 0 x) = 0
      rw [partialDeriv_sub (Fin.last n)
        (((hv.contDiffAt hxU).iteratedLaplacian h1).differentiableAt one_ne_zero)
        (((hu1.contDiffAt hxU).iteratedLaplacian h1).differentiableAt one_ne_zero),
        hN k hk x, sub_self]
  have hmid : (if Even m then ∫ x : EuclideanSpace ℝ (Fin n),
      iteratedLaplacian (m / 2) (v - u) (halfSpaceSlice n 0 x) *
        partialDeriv (Fin.last n) (iteratedLaplacian (m / 2) u) (halfSpaceSlice n 0 x)
      else 0) = 0 := by
    split_ifs with hm
    · exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
        change iteratedLaplacian (m / 2) (v - u) (halfSpaceSlice n 0 x) * _ = 0
        rw [hwD (m / 2) (by omega) x, zero_mul])
    · rfl
  have hsum : ∑ j ∈ Finset.range ((m + 1) / 2), ∫ x : EuclideanSpace ℝ (Fin n),
      (iteratedLaplacian j (v - u) (halfSpaceSlice n 0 x) *
          partialDeriv (Fin.last n) (iteratedLaplacian (m - j) u) (halfSpaceSlice n 0 x) -
        partialDeriv (Fin.last n) (iteratedLaplacian j (v - u)) (halfSpaceSlice n 0 x) *
          iteratedLaplacian (m - j) u (halfSpaceSlice n 0 x)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ by
      change iteratedLaplacian j (v - u) (halfSpaceSlice n 0 x) * _ -
        partialDeriv (Fin.last n) (iteratedLaplacian j (v - u)) (halfSpaceSlice n 0 x) * _ = 0
      rw [hwD j (by omega) x, hwN j (by omega) x, zero_mul, zero_mul, sub_self])
  rw [hG, hzero, hmid, hsum]; ring

/-- **Variational minimality on the upper half-space `ℝ^{n+1}_+`** for integrable polyharmonic
extensions: `∫_{ℝ^{n+1}_+} |∇^{m + 1} u|^2 ≤ ∫_{ℝ^{n+1}_+} |∇^{m + 1} v|^2`. -/
theorem integral_upperHalfSpace_polyharmonicGradSq_ge {n : ℕ} (m : ℕ)
    {U : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hU : IsOpen U)
    (hsub : {z : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ z (Fin.last n)} ⊆ U)
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu : ContDiffOn ℝ (2 * m + 2 : ℕ) u U) (hv : ContDiffOn ℝ (m + 1 : ℕ) v U)
    (hpoly : ∀ z ∈ verticalUpperHalfSpace n, iteratedLaplacian (m + 1) u z = 0)
    (hD : ∀ k, 2 * k ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      iteratedLaplacian k v (halfSpaceSlice n 0 x) =
        iteratedLaplacian k u (halfSpaceSlice n 0 x))
    (hN : ∀ k, 2 * k + 1 ≤ m → ∀ x : EuclideanSpace ℝ (Fin n),
      partialDeriv (Fin.last n) (iteratedLaplacian k v) (halfSpaceSlice n 0 x) =
        partialDeriv (Fin.last n) (iteratedLaplacian k u) (halfSpaceSlice n 0 x))
    (hint_u : IntegrableOn (polyharmonicGradSq (m + 1) u) (verticalUpperHalfSpace n) volume)
    (hint_vu : IntegrableOn (polyharmonicGradSq (m + 1) (v - u)) (verticalUpperHalfSpace n) volume)
    (hint_in : IntegrableOn (polyharmonicGradInner (m + 1) (v - u) u)
      (verticalUpperHalfSpace n) volume)
    (hmid_even : Even m →
      HalfSpaceGreenFirst (iteratedLaplacian (m / 2) (v - u)) (iteratedLaplacian (m / 2) u))
    (hpairs : ∀ j < (m + 1) / 2,
      HalfSpaceGreenPair (iteratedLaplacian j (v - u)) (iteratedLaplacian (m - j) u)) :
    ∫ z in verticalUpperHalfSpace n, polyharmonicGradSq (m + 1) u z ≤
      ∫ z in verticalUpperHalfSpace n, polyharmonicGradSq (m + 1) v z := by
  have hu1 : ContDiffOn ℝ (m + 1 : ℕ) u U :=
    hu.of_le (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 2))
  have hpt : ∀ z ∈ verticalUpperHalfSpace n,
      polyharmonicGradSq (m + 1) v z =
        (polyharmonicGradSq (m + 1) u z + polyharmonicGradSq (m + 1) (v - u) z) +
          2 * polyharmonicGradInner (m + 1) (v - u) u z := fun z hz ↦
    polyharmonicGradSq_polarization (m + 1)
      (hu1.contDiffAt (hU.mem_nhds (hsub (le_of_lt (mem_verticalUpperHalfSpace_iff.mp hz)))))
      (hv.contDiffAt (hU.mem_nhds (hsub (le_of_lt (mem_verticalUpperHalfSpace_iff.mp hz)))))
  have hint_sum : IntegrableOn
      (fun z ↦ polyharmonicGradSq (m + 1) u z + polyharmonicGradSq (m + 1) (v - u) z)
      (verticalUpperHalfSpace n) volume := hint_u.add hint_vu
  have hint_two : IntegrableOn
      (fun z ↦ 2 * polyharmonicGradInner (m + 1) (v - u) u z) (verticalUpperHalfSpace n) volume :=
    hint_in.const_mul 2
  rw [setIntegral_congr_fun (measurableSet_verticalUpperHalfSpace n) hpt,
    integral_add hint_sum hint_two, integral_add hint_u hint_vu, integral_const_mul,
    integral_upperHalfSpace_polyharmonicGradInner_eq_zero m hU hsub hu hv hpoly hD hN
      hmid_even hpairs, mul_zero, add_zero]
  have hnn : 0 ≤ ∫ z in verticalUpperHalfSpace n, polyharmonicGradSq (m + 1) (v - u) z :=
    setIntegral_nonneg (measurableSet_verticalUpperHalfSpace n) fun z _ ↦
      polyharmonicGradSq_nonneg (m + 1) (v - u) z
  linarith

end UpperHalfSpacePolyharmonic

/-! ### 4. Non-Vacuity Witnesses on the Upper Half-Space -/

section Witnesses

private lemma integrable_finOne_of_real {g : ℝ → ℝ} (hg : Integrable g volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ g (x 0)) volume := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.toMeasurableEquiv.trans
      (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  exact hmp.integrable_comp_emb e.measurableEmbedding |>.mpr hg

private lemma integrableOn_upperHalfSpace_one_sep {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : Integrable g volume) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 1) * g (z 0))
      (verticalUpperHalfSpace 1) volume := by
  rw [integrableOn_upperHalfSpace_iff_prod]
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ f p.1 * g (p.2 0))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    hf.mul_prod (integrable_finOne_of_real hg)
  refine hprod.congr (Eventually.of_forall fun p ↦ ?_)
  dsimp only
  have h1 : halfSpaceSlice 1 p.1 p.2 1 = p.1 := halfSpaceSlice_last 1 p.1 p.2
  have h0 : halfSpaceSlice 1 p.1 p.2 0 = p.2 0 := halfSpaceSlice_castSucc 1 p.1 p.2 0
  rw [h1, h0]

/-- Positive non-vacuity witness on `verticalUpperHalfSpace 1 ⊆ ℝ^2`: the smooth
Gaussian–exponential profile `u(x, y) = exp(-x^2) * exp(-y)` satisfies `HalfSpaceGreenPair u u`
without compact support, demonstrating non-vacuity of both tangential and vertical half-space Green
identities. -/
theorem halfSpaceGreenPair_gaussianExp :
    HalfSpaceGreenPair (n := 1)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(z 0) ^ 2) * Real.exp (-z 1))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(z 0) ^ 2) * Real.exp (-z 1)) := by
  let a : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-(z 0) ^ 2)
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.exp (-z 1)
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ a z * b z
  have ha_fd : ∀ z, HasFDerivAt a
      ((a z * (-2 * z 0)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) z := fun z ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2)))
        (Real.exp (-(z 0) ^ 2) * (-2 * z 0)) (z 0) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-2 * z 0) (z 0) := by
        simpa [mul_comm] using (hasDerivAt_pow 2 (z 0)).fun_neg
      simpa [mul_comm] using h1.exp
    exact hsq.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hb_fd : ∀ z, HasFDerivAt b
      ((b z * (-1)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := fun z ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-z 1) * (-1)) (z 1) :=
      (Real.hasDerivAt_exp (-z 1)).comp (z 1) (hasDerivAt_id' (z 1)).neg
    exact hexp.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hu_diff : ∀ z, DifferentiableAt ℝ u z := fun z ↦
    (ha_fd z).differentiableAt.mul (hb_fd z).differentiableAt
  have hp0 : ∀ z, partialDeriv 0 u z = -2 * z 0 * u z := fun z ↦ by
    rw [show u = fun y ↦ a y * b y from rfl,
      partialDeriv_fun_mul 0 (ha_fd z).differentiableAt (hb_fd z).differentiableAt,
      partialDeriv_apply, partialDeriv_apply, (ha_fd z).fderiv, (hb_fd z).fderiv]
    simp; ring
  have hp1 : ∀ z, partialDeriv 1 u z = -u z := fun z ↦ by
    rw [show u = fun y ↦ a y * b y from rfl,
      partialDeriv_fun_mul 1 (ha_fd z).differentiableAt (hb_fd z).differentiableAt,
      partialDeriv_apply, partialDeriv_apply, (ha_fd z).fderiv, (hb_fd z).fderiv]
    simp
  have hp00 : ∀ z, partialDeriv 0 (partialDeriv 0 u) z = (4 * (z 0) ^ 2 - 2) * u z := fun z ↦ by
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    rw [show partialDeriv 0 u = fun y ↦ L y * u y from funext fun y ↦ by simp [L, hp0],
      partialDeriv_fun_mul 0 L.differentiableAt (hu_diff z), partialDeriv_clm L, hp0 z]
    simp [L]; ring
  have hp11 : ∀ z, partialDeriv 1 (partialDeriv 1 u) z = u z := fun z ↦ by
    rw [show partialDeriv 1 u = fun y ↦ -u y from funext hp1, partialDeriv_neg, hp1, neg_neg]
  have hexp_y : IntegrableOn (fun y : ℝ ↦ Real.exp (-2 * y)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0
  have hg0 : Integrable (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hg1 : Integrable (fun t : ℝ ↦ t * Real.exp (-2 * t ^ 2)) volume :=
    integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
  have hg2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-2 * t ^ 2)) volume := by
    simpa [Real.rpow_two] using
      integrable_rpow_mul_exp_neg_mul_sq (b := 2) (s := 2) (by norm_num) (by norm_num)
  have hu2 : ∀ z, u z * u z = Real.exp (-2 * z 1) * Real.exp (-2 * (z 0) ^ 2) := fun z ↦ by
    simp only [u, a, b]
    calc Real.exp (-(z 0) ^ 2) * Real.exp (-z 1) * (Real.exp (-(z 0) ^ 2) * Real.exp (-z 1))
        = (Real.exp (-z 1) * Real.exp (-z 1)) *
            (Real.exp (-(z 0) ^ 2) * Real.exp (-(z 0) ^ 2)) := by ring
      _ = Real.exp (-2 * z 1) * Real.exp (-2 * (z 0) ^ 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  have hs1 : ∀ y x, halfSpaceSlice 1 y x 1 = y := halfSpaceSlice_last 1
  have hs0 : ∀ y x, halfSpaceSlice 1 y x 0 = x 0 := fun y x ↦ halfSpaceSlice_castSucc 1 y x 0
  have hfirst : HalfSpaceGreenFirst u u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z * partialDeriv 0 u z) _ _
      rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z * partialDeriv 0 u z) =
          fun z ↦ Real.exp (-2 * z 1) * (-2 * (z 0 * Real.exp (-2 * (z 0) ^ 2))) from
          funext fun z ↦ by
            rw [hp0 z, show u z * (-2 * z 0 * u z) = -2 * z 0 * (u z * u z) by ring, hu2 z]; ring]
      exact integrableOn_upperHalfSpace_one_sep hexp_y (hg1.const_mul (-2))
    · intro i; fin_cases i
      · change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
            partialDeriv 0 u z * partialDeriv 0 u z) _ _
        rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ partialDeriv 0 u z * partialDeriv 0 u z) =
            fun z ↦ Real.exp (-2 * z 1) * (4 * ((z 0) ^ 2 * Real.exp (-2 * (z 0) ^ 2))) from
            funext fun z ↦ by
              rw [hp0 z, show -2 * z 0 * u z * (-2 * z 0 * u z) = 4 * (z 0) ^ 2 * (u z * u z)
                by ring, hu2 z]; ring]
        exact integrableOn_upperHalfSpace_one_sep hexp_y (hg2.const_mul 4)
      · change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
            partialDeriv 1 u z * partialDeriv 1 u z) _ _
        rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ partialDeriv 1 u z * partialDeriv 1 u z) =
            fun z ↦ Real.exp (-2 * z 1) * Real.exp (-2 * (z 0) ^ 2) from
            funext fun z ↦ by rw [hp1 z, neg_mul_neg, hu2 z]]
        exact integrableOn_upperHalfSpace_one_sep hexp_y hg0
    · intro i; fin_cases i
      · change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
            u z * partialDeriv 0 (partialDeriv 0 u) z) _ _
        have hg02 : Integrable (fun t : ℝ ↦ 4 * (t ^ 2 * Real.exp (-2 * t ^ 2)) -
            2 * Real.exp (-2 * t ^ 2)) volume := (hg2.const_mul 4).sub (hg0.const_mul 2)
        rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z * partialDeriv 0 (partialDeriv 0 u) z) =
            fun z ↦ Real.exp (-2 * z 1) * (4 * ((z 0) ^ 2 * Real.exp (-2 * (z 0) ^ 2)) -
              2 * Real.exp (-2 * (z 0) ^ 2)) from funext fun z ↦ by
              rw [hp00 z, show u z * ((4 * (z 0) ^ 2 - 2) * u z) = (4 * (z 0) ^ 2 - 2) * (u z * u z)
                by ring, hu2 z]; ring]
        exact integrableOn_upperHalfSpace_one_sep hexp_y hg02
      · change IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦
            u z * partialDeriv 1 (partialDeriv 1 u) z) _ _
        rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ u z * partialDeriv 1 (partialDeriv 1 u) z) =
            fun z ↦ Real.exp (-2 * z 1) * Real.exp (-2 * (z 0) ^ 2) from
            funext fun z ↦ by rw [hp11 z, hu2 z]]
        exact integrableOn_upperHalfSpace_one_sep hexp_y hg0
    · refine Eventually.of_forall fun x ↦ ?_
      have hfun : (fun y : ℝ ↦ u (halfSpaceSlice 1 y x) *
            partialDeriv (Fin.last 1) u (halfSpaceSlice 1 y x)) =
          fun y ↦ -(Real.exp (-2 * (x 0) ^ 2)) * Real.exp (-2 * y) := by
        funext y
        change u (halfSpaceSlice 1 y x) * partialDeriv 1 u (halfSpaceSlice 1 y x) = _
        rw [hp1, mul_neg, hu2, hs1, hs0]; ring
      rw [hfun]
      have ht : Tendsto (fun y : ℝ ↦ Real.exp (-2 * y)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
      simpa only [mul_zero] using ht.const_mul (-(Real.exp (-2 * (x 0) ^ 2)))
  have hbdy : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      u (halfSpaceSlice 1 0 x) * partialDeriv (Fin.last 1) u (halfSpaceSlice 1 0 x)) volume := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 1) ↦
          u (halfSpaceSlice 1 0 x) * partialDeriv (Fin.last 1) u (halfSpaceSlice 1 0 x)) =
        fun x ↦ -(Real.exp (-2 * (x 0) ^ 2)) := by
      funext x
      change u (halfSpaceSlice 1 0 x) * partialDeriv 1 u (halfSpaceSlice 1 0 x) = _
      rw [hp1, mul_neg, hu2, hs1, hs0]; simp
    rw [hfun]
    exact (integrable_finOne_of_real hg0).neg
  exact ⟨hfirst, hfirst, hbdy, hbdy⟩

/-- Negative sharpness witness on `verticalUpperHalfSpace 1 ⊆ ℝ^2`: the linear vertical coordinate
`v(z) = z 1` does not satisfy `HalfSpaceGreenFirst v v` because `v(x, y) ∂_y v(x, y) = y` diverges
as `y → ∞`. -/
theorem not_halfSpaceGreenFirst_verticalCoord :
    ¬ HalfSpaceGreenFirst (n := 1)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := by
  intro h
  obtain ⟨x, hx⟩ := h.2.2.2.exists
  have h1 : ∀ z : EuclideanSpace ℝ (Fin 2),
      partialDeriv (Fin.last 1) (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) z = 1 := fun z ↦ by
    change partialDeriv 1 (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z = 1
    rw [partialDeriv_clm]
    simp
  have hfun : (fun y : ℝ ↦ halfSpaceSlice 1 y x 1 *
        partialDeriv (Fin.last 1) (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (halfSpaceSlice 1 y x)) = id := by
    funext y
    rw [h1, mul_one, show halfSpaceSlice 1 y x 1 = y from halfSpaceSlice_last 1 y x, id_eq]
  rw [hfun] at hx
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_id 0 hx

end Witnesses

end TauCeti.PDE

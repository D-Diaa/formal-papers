/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.PositiveScalarCurvature.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import PaperLib.Geometry.Riemannian.TorusDirac.HomotopyObstruction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Descent
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# Nonexistence of Positive Scalar Curvature on the Torus

This module develops the differential-geometric obstructions to positive scalar curvature on the
`n`-dimensional unit torus `UnitAddTorus (Fin n)` modelled on
`ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)`, proved unconditionally under standard Lean axioms:

* In dimension `n = 2`: the Gauss–Bonnet total scalar curvature identity
  (`UnitAddTorus.integral_scalarCurvature_two_eq_zero`), proved directly via a global smooth
  Gram–Schmidt orthonormal frame on `UnitAddTorus (Fin 2)` and the Riemannian divergence theorem,
  its diffeomorphism-transfer form for closed surfaces diffeomorphic to `UnitAddTorus (Fin 2)`
  (`UnitAddTorus.integral_scalarCurvature_eq_zero_of_diffeomorph_unitAddTorusTwo`), and nonexistence
  of metrics of strictly positive scalar curvature on `UnitAddTorus (Fin n)` for `n ≤ 1` and
  `n = 2`.
* In general dimension `n : ℕ`: the **Gromov–Lawson theorem**
  (`UnitAddTorus.not_hasPositiveScalarCurvature`, Gromov and Lawson 1980,
  *Ann. of Math.* (2) 111, no. 2, 209–230, Corollary A), proved via product stabilization with a
  flat torus to dimension `4k` and the twisted Dirac / Zak–Hermite Fredholm homotopy obstruction
  (`PaperLib.TorusDirac.not_hasPositiveScalarCurvature_of_even_half`), together with consequences
  for nonpositivity of the scalar curvature, the Yamabe / conformal Laplacian inequality for
  `n ≥ 3`, and diffeomorphism invariance.
* Sharpness witnesses showing that weak nonnegativity (`0 ≤ Sc`) is realized by a canonical flat
  metric on `UnitAddTorus (Fin n)` and that the torus topology is essential via the round sphere
  `Sⁿ` (`n ≥ 2`).
-/

public section

noncomputable section

open Bundle CovariantDerivative MeasureTheory TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold

namespace UnitAddTorus

/-! ### Private covering-map and flat-metric helpers on `UnitAddTorus (Fin n)` -/

section TorusCoverHelpers

private def ofEuclidean (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i ↦ (x.ofLp i : UnitAddCircle)

private lemma ofEuclidean_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n (x + y) = ofEuclidean n x + ofEuclidean n y := by
  ext i; simp [ofEuclidean, QuotientAddGroup.mk_add]

private lemma ofEuclidean_sub {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ofEuclidean n (x - y) = ofEuclidean n x - ofEuclidean n y := by
  ext i; simp [ofEuclidean, QuotientAddGroup.mk_sub]

private lemma surjective_ofEuclidean (n : ℕ) : Function.Surjective (ofEuclidean n) := fun z ↦
  ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose,
    funext fun i ↦ (QuotientAddGroup.mk_surjective (z i)).choose_spec⟩

private lemma continuous_ofEuclidean (n : ℕ) : Continuous (ofEuclidean n) :=
  continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp
    ((continuous_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).continuous)

private lemma contMDiff_ofEuclidean {n : ℕ} (k : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k
      (ofEuclidean n) :=
  contMDiff_pi_iff.2 fun i ↦ (AddCircle.contMDiff_coe 1 k).comp
    (((ContinuousLinearMap.proj (R := ℝ) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap).contMDiff)

private lemma hasMFDerivAt_ofEuclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) x (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap :=
  ((AddCircle.hasMFDerivAt_coe_pi 1 ((EuclideanSpace.equiv (Fin n) ℝ) x)).comp x
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.id_comp _)

private lemma mfderiv_ofEuclidean_apply {n : ℕ} (x v : EuclideanSpace ℝ (Fin n)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (ofEuclidean n) x v = v.ofLp := by
  rw [(hasMFDerivAt_ofEuclidean x).mfderiv]; rfl

private lemma isLocalDiffeomorph_ofEuclidean {n : ℕ} (k : ℕ∞ω) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) k (ofEuclidean n) := by
  have hge1 : ∀ {m : ℕ∞ω}, (1 : ℕ∞ω) ≤ m →
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) m (ofEuclidean n) := fun hm ↦
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq (contMDiff_ofEuclidean _) hm fun y ↦
      ⟨EuclideanSpace.equiv (Fin n) ℝ, (hasMFDerivAt_ofEuclidean y).mfderiv.symm⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · intro x
    obtain ⟨t, ht_nhds, hinj_t⟩ := (hge1 (m := 1) le_rfl x).exists_mem_nhds_injOn
    obtain ⟨U, hUt, hUo, hxU⟩ := mem_nhds_iff.1 ht_nhds
    let Φ₁ := ((hge1 (m := 1) le_rfl).isLocalDiffeomorphOn U).partialDiffeomorphOfInjOn
      hUo (hinj_t.mono hUt)
    exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ₁.ofLE (by simp))
      (by simpa [Φ₁] using hxU) (fun y _ ↦ by simp [Φ₁])
  · refine hge1 ?_
    cases k with
    | top => simp
    | coe m =>
      cases m with
      | top => simp
      | coe a => exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hk0)

private lemma injOn_add_ofEuclidean_ball {n : ℕ} (x₀ : UnitAddTorus (Fin n)) {r : ℝ}
    (hr : r < 1 / 2) :
    Set.InjOn (fun v : EuclideanSpace ℝ (Fin n) ↦ x₀ + ofEuclidean n v) (Metric.ball 0 r) := by
  intro v hv w hw hvw
  have hsub : ofEuclidean n (v - w) = 0 := by
    rw [ofEuclidean_sub, sub_eq_zero]; exact add_left_cancel hvw
  apply (EuclideanSpace.equiv (Fin n) ℝ).injective
  ext i
  have hi : ((v - w).ofLp i : AddCircle (1 : ℝ)) = 0 := congrFun hsub i
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 hi)
  have hnorm_le : ‖v - w‖ < 2 * r := calc
    ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le v w
    _ < r + r := add_lt_add (by simpa [Metric.mem_ball, dist_zero_right] using hv)
        (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    _ = 2 * r := by ring
  have h1 : |(v - w).ofLp i| ≤ ‖v - w‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - w) i
  have hk_abs : |(k : ℝ)| < 1 := by
    simpa [← hk, zsmul_eq_mul] using (by linarith : |(v - w).ofLp i| < 1)
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hk_abs)
  have hdiff0 : v.ofLp i - w.ofLp i = 0 := by
    simpa using (show (v - w).ofLp i = 0 by rw [← hk, hk0, zero_zsmul])
  change v.ofLp i = w.ofLp i; linarith

private lemma euclidMetric_compat {n : ℕ} (x x' : EuclideanSpace ℝ (Fin n))
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)
    (v' w' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x') :
    ofEuclidean n x = ofEuclidean n x' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x' v' →
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x w =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclidean n) x' w' →
    ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner x v w =
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).inner
        x' v' w' := by
  intro _ hv hw
  have hv' : (v : EuclideanSpace ℝ (Fin n)) = (v' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean_apply x v).symm.trans (hv.trans (mfderiv_ofEuclidean_apply x' v'))
  have hw' : (w : EuclideanSpace ℝ (Fin n)) = (w' : EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.equiv (Fin n) ℝ).injective <|
      (mfderiv_ofEuclidean_apply x w).symm.trans (hw.trans (mfderiv_ofEuclidean_apply x' w'))
  simp only [Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  change inner ℝ (v : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n)) =
    inner ℝ (v' : EuclideanSpace ℝ (Fin n)) (w' : EuclideanSpace ℝ (Fin n))
  exact congrArg₂ (inner ℝ) hv' hw'

private def torusFlatMetric (n : ℕ) :
    Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞ (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) :=
  ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top).descend
    (isLocalDiffeomorph_ofEuclidean (∞ + 1)) (surjective_ofEuclidean n) euclidMetric_compat

private lemma scalarCurvature_torusFlatMetric {n : ℕ} (x : UnitAddTorus (Fin n)) :
    (torusFlatMetric n).scalarCurvature x = 0 := by
  obtain ⟨y, rfl⟩ := surjective_ofEuclidean n x
  rw [torusFlatMetric, Bundle.ContMDiffRiemannianMetric.scalarCurvature_descend,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_eq_scalarCurvature_leviCivitaConnection
      ((riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin n))).ofLE (m := ∞) le_top)
      (by rw [Bundle.ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]; rfl),
    TauCeti.Manifold.scalarCurvature_leviCivitaConnection_model_space]

end TorusCoverHelpers

/-! ### Moving-frame scalar curvature identity on parallelizable 2-manifolds -/

section MovingFrameCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private lemma inner_leviCivita_add_eq_zero_of_const
    {σ τ : (x : M) → TangentSpace I x} (hσ : ContMDiff I I.tangent ∞ (T% σ))
    (hτ : ContMDiff I I.tangent ∞ (T% τ)) {c : ℝ}
    (hc : ∀ y, inner ℝ (σ y) (τ y) = c) (X : (x : M) → TangentSpace I x) (x : M) :
    inner ℝ (leviCivitaConnection I M σ x (X x)) (τ x) +
      inner ℝ (σ x) (leviCivitaConnection I M τ x (X x)) = 0 := by
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq X
    (hσ.mdifferentiable (by simp) x) (hτ.mdifferentiable (by simp) x)
  rw [show (fun y : M ↦ inner ℝ (σ y) (τ y)) = fun _ ↦ c from funext hc, mvfderiv_const] at hmc
  simp only [zero_apply] at hmc
  exact hmc.symm

private lemma scalarCurvature_eq_neg_two_mul_divergence_of_orthonormalFrame
    (hdim : Module.finrank ℝ E = 2)
    {e₁ e₂ : (x : M) → TangentSpace I x}
    (he₁ : ContMDiff I I.tangent ∞ (T% e₁)) (he₂ : ContMDiff I I.tangent ∞ (T% e₂))
    (h11 : ∀ x, inner ℝ (e₁ x) (e₁ x) = 1) (h22 : ∀ x, inner ℝ (e₂ x) (e₂ x) = 1)
    (h12 : ∀ x, inner ℝ (e₁ x) (e₂ x) = 0) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (T% W) ∧
      ∀ x : M, (leviCivitaConnection I M).scalarCurvature x = -2 * divergence I W x := by
  let cov := leviCivitaConnection I M
  have h21 : ∀ x, inner ℝ (e₂ x) (e₁ x) = 0 := fun x ↦ by rw [real_inner_comm, h12]
  have horth : ∀ x, Orthonormal ℝ (![e₁ x, e₂ x] : Fin 2 → TangentSpace I x) := fun x ↦ by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · change inner ℝ (e₁ x) (e₁ x) = 1; exact h11 x
    · change inner ℝ (e₁ x) (e₂ x) = 0; exact h12 x
    · change inner ℝ (e₂ x) (e₁ x) = 0; exact h21 x
    · change inner ℝ (e₂ x) (e₂ x) = 1; exact h22 x
  have hcard : ∀ x : M, Fintype.card (Fin 2) = Module.finrank ℝ (TangentSpace I x) := fun _ ↦
    hdim.symm
  let b : (x : M) → OrthonormalBasis (Fin 2) ℝ (TangentSpace I x) := fun x ↦
    (basisOfOrthonormalOfCardEqFinrank (horth x) (hcard x)).toOrthonormalBasis
      (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth x)
  have hb0 : ∀ x, b x 0 = e₁ x := fun x ↦ by simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  have hb1 : ∀ x, b x 1 = e₂ x := fun x ↦ by simp [b, coe_basisOfOrthonormalOfCardEqFinrank]
  have hexpand : ∀ (x : M) (v : TangentSpace I x),
      v = inner ℝ v (e₁ x) • e₁ x + inner ℝ v (e₂ x) • e₂ x := fun x v ↦ by
    have h := ((b x).sum_repr' v).symm
    rw [Fin.sum_univ_two, hb0, hb1, real_inner_comm v (e₁ x), real_inner_comm v (e₂ x)] at h
    exact h
  let ω₁ : M → ℝ := fun x ↦ inner ℝ (cov e₁ x (e₁ x)) (e₂ x)
  let ω₂ : M → ℝ := fun x ↦ inner ℝ (cov e₁ x (e₂ x)) (e₂ x)
  let W : (x : M) → TangentSpace I x := fun x ↦ ω₂ x • e₁ x - ω₁ x • e₂ x
  have hω₁ : ContMDiff I 𝓘(ℝ) ∞ ω₁ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      (cov.contMDiff_apply he₁ he₁) he₂
  have hω₂ : ContMDiff I 𝓘(ℝ) ∞ ω₂ :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id)
      (cov.contMDiff_apply he₂ he₁) he₂
  have hW : ContMDiff I I.tangent ∞ (T% W) :=
    (hω₂.smul_section he₁).sub_section (hω₁.smul_section he₂)
  have hcov_e1_e1_self : ∀ (X : (x : M) → TangentSpace I x) (x : M),
      inner ℝ (cov e₁ x (X x)) (e₁ x) = 0 := fun X x ↦ by
    have h := inner_leviCivita_add_eq_zero_of_const he₁ he₁ h11 X x
    rw [← real_inner_comm (e₁ x)] at h; dsimp only [cov]; linarith
  have hcov_e2_e2_self : ∀ (X : (x : M) → TangentSpace I x) (x : M),
      inner ℝ (cov e₂ x (X x)) (e₂ x) = 0 := fun X x ↦ by
    have h := inner_leviCivita_add_eq_zero_of_const he₂ he₂ h22 X x
    rw [← real_inner_comm (e₂ x)] at h; dsimp only [cov]; linarith
  have hcov_e2_e1 : ∀ (X : (x : M) → TangentSpace I x) (x : M),
      inner ℝ (cov e₂ x (X x)) (e₁ x) = -inner ℝ (cov e₁ x (X x)) (e₂ x) := fun X x ↦ by
    have h := inner_leviCivita_add_eq_zero_of_const he₁ he₂ h12 X x
    rw [← real_inner_comm (e₁ x)] at h; dsimp only [cov]; linarith
  have h1_1 : ∀ x, cov e₁ x (e₁ x) = ω₁ x • e₂ x := fun x ↦ by
    rw [hexpand x (cov e₁ x (e₁ x)), hcov_e1_e1_self e₁ x, zero_smul, zero_add]
  have h1_2 : ∀ x, cov e₁ x (e₂ x) = ω₂ x • e₂ x := fun x ↦ by
    rw [hexpand x (cov e₁ x (e₂ x)), hcov_e1_e1_self e₂ x, zero_smul, zero_add]
  have h2_1 : ∀ x, cov e₂ x (e₁ x) = (-ω₁ x) • e₁ x := fun x ↦ by
    rw [hexpand x (cov e₂ x (e₁ x)), hcov_e2_e2_self e₁ x, zero_smul, add_zero, hcov_e2_e1 e₁ x]
  have h2_2 : ∀ x, cov e₂ x (e₂ x) = (-ω₂ x) • e₁ x := fun x ↦ by
    rw [hexpand x (cov e₂ x (e₂ x)), hcov_e2_e2_self e₂ x, zero_smul, add_zero, hcov_e2_e1 e₂ x]
  have hbr : ∀ x, mlieBracket I e₁ e₂ x = (-ω₁ x) • e₁ x - ω₂ x • e₂ x := fun x ↦ by
    have ht := (torsion_eq_zero_iff (cov := cov)).1 (torsion_leviCivitaConnection_eq_zero I)
      (he₁.mdifferentiable (by simp) x) (he₂.mdifferentiable (by simp) x)
    rw [← ht, h2_1, h1_2]
  refine ⟨W, hW, fun x ↦ ?_⟩
  have hdiv : divergence I W x =
      mvfderiv I ω₂ x (e₁ x) - mvfderiv I ω₁ x (e₂ x) + ω₁ x ^ 2 + ω₂ x ^ 2 := by
    have hW_sub : ∀ v : TangentSpace I x,
        cov W x v = (ω₂ x • cov e₁ x v + mvfderiv I ω₂ x v • e₁ x) -
          (ω₁ x • cov e₂ x v + mvfderiv I ω₁ x v • e₂ x) := fun v ↦ by
      have hsub := cov.isCovariantDerivativeOn.sub
        ((hω₂.smul_section he₁).mdifferentiable (by simp) x)
        ((hω₁.smul_section he₂).mdifferentiable (by simp) x) (Set.mem_univ x)
      change cov (ω₂ • e₁ - ω₁ • e₂) x v = _
      rw [hsub, sub_apply,
        cov.covariantDerivative_smul_section_apply (hω₂.mdifferentiable (by simp) x)
          (he₁.mdifferentiable (by simp) x),
        cov.covariantDerivative_smul_section_apply (hω₁.mdifferentiable (by simp) x)
          (he₂.mdifferentiable (by simp) x)]
    rw [divergence_eq_sum_inner I W x (b x), Fin.sum_univ_two, hb0, hb1,
      hW_sub (e₁ x), hW_sub (e₂ x)]
    simp only [h1_1, h1_2, h2_1, h2_2, inner_sub_left, inner_add_left, inner_smul_left,
      conj_trivial, h11, h22, h12, h21]
    ring
  have hR12 : inner ℝ (e₁ x) (cov.curvatureTensor x (e₁ x) (e₂ x) (e₂ x)) =
      -(mvfderiv I ω₂ x (e₁ x) - mvfderiv I ω₁ x (e₂ x) + ω₁ x ^ 2 + ω₂ x ^ 2) := by
    rw [cov.curvatureTensor_apply x he₁ he₂ he₂, cov.curvatureOperator_apply]
    have hd_neg₁ : mvfderiv I (fun y ↦ -ω₁ y) x (e₂ x) = -mvfderiv I ω₁ x (e₂ x) := by
      change mvfderiv I (-ω₁) x (e₂ x) = _; rw [mvfderiv_neg]; rfl
    have hd_neg₂ : mvfderiv I (fun y ↦ -ω₂ y) x (e₁ x) = -mvfderiv I ω₂ x (e₁ x) := by
      change mvfderiv I (-ω₂) x (e₁ x) = _; rw [mvfderiv_neg]; rfl
    rw [show (fun y ↦ cov e₂ y (e₂ y)) = (fun y ↦ -ω₂ y) • e₁ from funext h2_2,
      show (fun y ↦ cov e₂ y (e₁ y)) = (fun y ↦ -ω₁ y) • e₁ from funext h2_1,
      cov.covariantDerivative_smul_section_apply (hω₂.neg.mdifferentiable (by simp) x)
        (he₁.mdifferentiable (by simp) x),
      cov.covariantDerivative_smul_section_apply (hω₁.neg.mdifferentiable (by simp) x)
        (he₁.mdifferentiable (by simp) x),
      hbr, map_sub, map_smul, map_smul, hd_neg₁, hd_neg₂]
    simp only [h1_1, h1_2, h2_1, h2_2, inner_sub_right, inner_add_right, inner_smul_right, h11, h12]
    ring
  have hR21 : inner ℝ (e₂ x) (cov.curvatureTensor x (e₂ x) (e₁ x) (e₁ x)) =
      -(mvfderiv I ω₂ x (e₁ x) - mvfderiv I ω₁ x (e₂ x) + ω₁ x ^ 2 + ω₂ x ^ 2) := by
    rw [cov.curvatureTensor_antisymm x (e₂ x) (e₁ x), LinearMap.neg_apply, inner_neg_right,
      cov.curvatureTensor_apply x he₁ he₂ he₁, cov.curvatureOperator_apply,
      show (fun y ↦ cov e₁ y (e₂ y)) = ω₂ • e₂ from funext h1_2,
      show (fun y ↦ cov e₁ y (e₁ y)) = ω₁ • e₂ from funext h1_1,
      cov.covariantDerivative_smul_section_apply (hω₂.mdifferentiable (by simp) x)
        (he₂.mdifferentiable (by simp) x),
      cov.covariantDerivative_smul_section_apply (hω₁.mdifferentiable (by simp) x)
        (he₂.mdifferentiable (by simp) x),
      hbr, map_sub, map_smul, map_smul]
    simp only [h1_1, h1_2, h2_1, h2_2, inner_sub_right, inner_add_right, inner_smul_right, h22, h21]
    ring
  rw [cov.scalarCurvature_eq_sum_inner_curvatureTensor x (b x), Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, hb0, hb1]
  simp only [curvatureTensor_self, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero]
  rw [hR21, hR12, hdiv]
  ring

end MovingFrameCurvature

/-! ### Global smooth Gram–Schmidt orthonormal frame on `UnitAddTorus (Fin 2)` -/

section TorusTwoFrame

private lemma contMDiff_const_vectorField_two (v : Fin 2 → ℝ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).tangent ∞
      (fun x : UnitAddTorus (Fin 2) ↦
        (TotalSpace.mk' (Fin 2 → ℝ)
          (E := TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) x v :
          TangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 2)))) := by
  rw [← (isLocalDiffeomorph_ofEuclidean (n := 2) ∞).contMDiff_comp_iff
    (surjective_ofEuclidean 2) le_rfl]
  let w : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm v
  let W : (y : EuclideanSpace ℝ (Fin 2)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y :=
    fun _ ↦ w
  have hcomp :
      ((fun x : UnitAddTorus (Fin 2) ↦
          (TotalSpace.mk' (Fin 2 → ℝ)
            (E := TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) x v :
            TangentBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 2)))) ∘
          ofEuclidean 2) =
        tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
            (ofEuclidean 2) ∘ (T% W) := by
    funext y
    change TotalSpace.mk' (Fin 2 → ℝ)
        (E := TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) (ofEuclidean 2 y) v =
      TotalSpace.mk' (Fin 2 → ℝ)
        (E := TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))) (ofEuclidean 2 y)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (ofEuclidean 2) y w)
    rw [mfderiv_ofEuclidean_apply]; rfl
  rw [hcomp]
  refine ((contMDiff_ofEuclidean (n := 2) (∞ + 1)).contMDiff_tangentMap le_rfl).comp fun y ↦ ?_
  rw [Bundle.contMDiffAt_section_iff (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (F := EuclideanSpace ℝ (Fin 2)) (E := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) y]
  simpa [W] using (contMDiffAt_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞) (x := y) (c := w))

private lemma exists_smooth_orthonormalFrame_two
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) ∞
      (Fin 2 → ℝ) (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x)) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 2) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) := ⟨g.toRiemannianMetric⟩
    ∃ e₁ e₂ : (x : UnitAddTorus (Fin 2)) →
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x,
      ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).tangent ∞ (T% e₁) ∧
      ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).tangent ∞ (T% e₂) ∧
      (∀ x, inner ℝ (e₁ x) (e₁ x) = 1) ∧ (∀ x, inner ℝ (e₂ x) (e₂ x) = 1) ∧
      (∀ x, inner ℝ (e₁ x) (e₂ x) = 0) := by
  intro _
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have _ : IsContMDiffRiemannianBundle I₂ ∞ (Fin 2 → ℝ)
      (fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) := Bundle.instIsContMDiffRiemannianBundle g
  have hinv_sqrt : ∀ {f : UnitAddTorus (Fin 2) → ℝ}, ContMDiff I₂ 𝓘(ℝ) ∞ f → (∀ x, 0 < f x) →
      ContMDiff I₂ 𝓘(ℝ) ∞ (fun x ↦ (Real.sqrt (f x))⁻¹) := fun hf hpos x ↦
    (contDiffAt_inv ℝ (Real.sqrt_pos.2 (hpos x)).ne').contMDiffAt.comp x
      ((Real.contDiffAt_sqrt (hpos x).ne').contMDiffAt.comp x (hf x))
  let E₀ : (x : UnitAddTorus (Fin 2)) → TangentSpace I₂ x := fun _ ↦ ![1, 0]
  let E₁ : (x : UnitAddTorus (Fin 2)) → TangentSpace I₂ x := fun _ ↦ ![0, 1]
  have hE₀ : ContMDiff I₂ I₂.tangent ∞ (T% E₀) := contMDiff_const_vectorField_two ![1, 0]
  have hE₁ : ContMDiff I₂ I₂.tangent ∞ (T% E₁) := contMDiff_const_vectorField_two ![0, 1]
  have hE₀_pos : ∀ x, 0 < inner ℝ (E₀ x) (E₀ x) := fun x ↦ real_inner_self_pos.2 fun h ↦ by
    have h0 := congrFun h 0; change (1 : ℝ) = 0 at h0; exact one_ne_zero h0
  let e₁ : (x : UnitAddTorus (Fin 2)) → TangentSpace I₂ x :=
    fun x ↦ (Real.sqrt (inner ℝ (E₀ x) (E₀ x)))⁻¹ • E₀ x
  have he₁ : ContMDiff I₂ I₂.tangent ∞ (T% e₁) :=
    (hinv_sqrt (ContMDiff.inner_bundle (IB := I₂) (F := Fin 2 → ℝ)
      (E := fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) (b := id) hE₀ hE₀)
      hE₀_pos).smul_section hE₀
  have h11 : ∀ x, inner ℝ (e₁ x) (e₁ x) = 1 := fun x ↦ by
    have hpos := hE₀_pos x
    simp only [e₁, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [(Real.sqrt_pos.2 hpos).ne']; exact (Real.sq_sqrt hpos.le).symm
  let v₂ : (x : UnitAddTorus (Fin 2)) → TangentSpace I₂ x :=
    fun x ↦ E₁ x - inner ℝ (E₁ x) (e₁ x) • e₁ x
  have hv₂ : ContMDiff I₂ I₂.tangent ∞ (T% v₂) :=
    hE₁.sub_section ((ContMDiff.inner_bundle (IB := I₂) (F := Fin 2 → ℝ)
      (E := fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) (b := id) hE₁ he₁).smul_section he₁)
  have hv₂_orth : ∀ x, inner ℝ (v₂ x) (e₁ x) = 0 := fun x ↦ by
    simp only [v₂, inner_sub_left, inner_smul_left, conj_trivial, h11, mul_one, sub_self]
  have hv₂_pos : ∀ x, 0 < inner ℝ (v₂ x) (v₂ x) := fun x ↦ real_inner_self_pos.2 fun h ↦ by
    have h1 := congrFun h 1
    change (1 : ℝ) - inner ℝ (E₁ x) (e₁ x) *
      ((Real.sqrt (inner ℝ (E₀ x) (E₀ x)))⁻¹ * 0) = 0 at h1
    norm_num at h1
  let e₂ : (x : UnitAddTorus (Fin 2)) → TangentSpace I₂ x :=
    fun x ↦ (Real.sqrt (inner ℝ (v₂ x) (v₂ x)))⁻¹ • v₂ x
  have he₂ : ContMDiff I₂ I₂.tangent ∞ (T% e₂) :=
    (hinv_sqrt (ContMDiff.inner_bundle (IB := I₂) (F := Fin 2 → ℝ)
      (E := fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) (b := id) hv₂ hv₂)
      hv₂_pos).smul_section hv₂
  have h22 : ∀ x, inner ℝ (e₂ x) (e₂ x) = 1 := fun x ↦ by
    have hpos := hv₂_pos x
    simp only [e₂, inner_smul_left, inner_smul_right, conj_trivial]
    field_simp [(Real.sqrt_pos.2 hpos).ne']; exact (Real.sq_sqrt hpos.le).symm
  have h12 : ∀ x, inner ℝ (e₁ x) (e₂ x) = 0 := fun x ↦ by
    rw [real_inner_comm]; simp only [e₂, inner_smul_left, conj_trivial, hv₂_orth, mul_zero]
  exact ⟨e₁, e₂, he₁, he₂, h11, h22, h12⟩

end TorusTwoFrame

/-! ### Unmarked 0-axiom Gauss–Bonnet and low-dimensional obstructions -/

section LowDimZeroAxioms

/-- **Gauss–Bonnet theorem on the `2`-torus**: for every smooth Riemannian metric on
`UnitAddTorus (Fin 2)`, the integral of the scalar curvature over the torus equals `0`. -/
theorem integral_scalarCurvature_two_eq_zero
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) ∞
      (Fin 2 → ℝ) (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x)) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 2) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle (Fin 2 → ℝ) (fun x : UnitAddTorus (Fin 2) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    ∫ x : UnitAddTorus (Fin 2), g.scalarCurvature x ∂TauCeti.riemannianVolume
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (UnitAddTorus (Fin 2)) = 0 := by
  intro _ _
  have _ : IsContMDiffRiemannianBundle (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) ∞
      (Fin 2 → ℝ) (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  obtain ⟨e₁, e₂, he₁, he₂, h11, h22, h12⟩ := exists_smooth_orthonormalFrame_two g
  obtain ⟨W, hW, hsc_div⟩ :=
    scalarCurvature_eq_neg_two_mul_divergence_of_orthonormalFrame (by simp) he₁ he₂ h11 h22 h12
  simp_rw [fun x ↦ (g.scalarCurvature_def x).trans (hsc_div x)]
  rw [integral_const_mul,
    TauCeti.Manifold.integral_divergence_eq_zero (hW.of_le (by simp))
      (HasCompactSupport.of_compactSpace _), mul_zero]

/-- For every closed smooth manifold `(M, I)` diffeomorphic to `UnitAddTorus (Fin 2)` and every
smooth Riemannian metric `g` on `M`, the total scalar curvature `∫ x, g.scalarCurvature x dV` is
zero. -/
theorem integral_scalarCurvature_eq_zero_of_diffeomorph_unitAddTorusTwo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    (Φ : M ≃ₘ^∞⟮I, ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)⟯ UnitAddTorus (Fin 2))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
    ∫ x : M, g.scalarCurvature x ∂TauCeti.riemannianVolume I M = 0 := by
  intro _ _
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  have hΦ : ContMDiff I₂ I (∞ + 1) Φ.symm := by simpa using Φ.symm.contMDiff
  have hinj : ∀ y, Function.Injective (mfderiv I₂ I Φ.symm y) := fun y ↦
    (Φ.symm.isInvertible_mfderiv (x := y) (by simp)).injective
  let g' := g.pullback Φ.symm hΦ hinj
  let _ : RiemannianBundle (fun y : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ y) :=
    ⟨g'.toRiemannianMetric⟩
  have _ : IsContinuousRiemannianBundle (Fin 2 → ℝ)
      (fun y : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ y) :=
    Bundle.instIsContinuousRiemannianBundle g'.toContinuousRiemannianMetric
  have hmp : MeasurePreserving Φ.symm
      (TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2))) (TauCeti.riemannianVolume I M) := by
    refine ⟨Φ.symm.continuous.measurable, ?_⟩
    have hloc_ofE : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I₂ 1 (ofEuclidean 2) :=
      isLocalDiffeomorph_ofEuclidean 1
    let Φ₁ : UnitAddTorus (Fin 2) ≃ₘ^1⟮I₂, I⟯ M :=
      { toEquiv := Φ.symm.toEquiv
        contMDiff_toFun := Φ.symm.contMDiff.of_le (by simp)
        contMDiff_invFun := Φ.contMDiff.of_le (by simp) }
    have hloc_comp : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 1
        (Φ.symm ∘ ofEuclidean 2) :=
      fun x ↦ (hloc_ofE x).comp (K := I) (P := M) (Φ₁.isLocalDiffeomorph (ofEuclidean 2 x))
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hcov : ∀ x₀ : M, ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen U ∧ Set.InjOn (ofEuclidean 2) U ∧ x₀ ∈ (Φ.symm ∘ ofEuclidean 2) '' U := fun x₀ ↦ by
      obtain ⟨v₀, hv₀⟩ := surjective_ofEuclidean 2 (Φ x₀)
      refine ⟨Metric.ball v₀ (1 / 4), Metric.isOpen_ball, ?_,
        ⟨v₀, Metric.mem_ball_self (by norm_num), by simp [hv₀]⟩⟩
      intro v hv w hw hvw
      have hinjB := injOn_add_ofEuclidean_ball (ofEuclidean 2 v₀) (r := 1 / 4) (by norm_num)
      have hv' : v - v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hw' : w - v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw
      have heq : ofEuclidean 2 v₀ + ofEuclidean 2 (v - v₀) =
          ofEuclidean 2 v₀ + ofEuclidean 2 (w - v₀) := by
        rw [← ofEuclidean_add, ← ofEuclidean_add, add_sub_cancel, add_sub_cancel]; exact hvw
      exact sub_left_inj.1 (hinjB hv' hw' heq)
    let U (x₀ : M) := (hcov x₀).choose
    have hU_open (x₀ : M) : IsOpen (U x₀) := (hcov x₀).choose_spec.1
    have hU_inj (x₀ : M) : Set.InjOn (ofEuclidean 2) (U x₀) := (hcov x₀).choose_spec.2.1
    let V (x₀ : M) : Set M := (Φ.symm ∘ ofEuclidean 2) '' U x₀
    have hV_open (x₀ : M) : IsOpen (V x₀) := hloc_comp.isOpenMap (U x₀) (hU_open x₀)
    obtain ⟨t, ht, hcover⟩ := LindelofSpace.elim_nhds_subcover V
      fun x₀ ↦ (hV_open x₀).mem_nhds (hcov x₀).choose_spec.2.2
    refine Measure.ext_of_biUnion_eq_univ ht hcover fun x₀ _ ↦ ?_
    let ψ₁ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
      (hloc_ofE.isLocalDiffeomorphOn (U x₀)) (hU_open x₀) (hU_inj x₀)
    let ψ₂ := IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn
      (hloc_comp.isLocalDiffeomorphOn (U x₀)) (hU_open x₀)
      (Φ.symm.injective.injOn.comp (hU_inj x₀) (Set.mapsTo_image _ _))
    have hψ₁_coe : (⇑ψ₁ : EuclideanSpace ℝ (Fin 2) → UnitAddTorus (Fin 2)) = ofEuclidean 2 :=
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
    have hψ₂_coe : (⇑ψ₂ : EuclideanSpace ℝ (Fin 2) → M) = Φ.symm ∘ ofEuclidean 2 :=
      IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _
    have hJ : ∀ v, TauCeti.riemannianJacobian (I := I) b ψ₂ v =
        TauCeti.riemannianJacobian (I := I₂) b ψ₁ v := fun v ↦ by
      rw [hψ₁_coe, hψ₂_coe, TauCeti.riemannianJacobian_eq_sqrt_det_gram,
        TauCeti.riemannianJacobian_eq_sqrt_det_gram]
      congr 2; ext i j; simp only [Matrix.gram_apply]
      rw [mfderiv_comp v (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        ((contMDiff_ofEuclidean 1).mdifferentiable (by simp) _)]
      exact (g.pullback_inner Φ.symm hΦ hinj (ofEuclidean 2 v) _ _).symm
    have h1 := ψ₁.map_withDensity_riemannianJacobian one_ne_zero b
    have h2 := ψ₂.map_withDensity_riemannianJacobian one_ne_zero b
    have hwd : (b.addHaar.restrict ψ₂.source).withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I) b ψ₂ x)) =
        (b.addHaar.restrict ψ₁.source).withDensity
          (fun x ↦ ENNReal.ofReal (TauCeti.riemannianJacobian (I := I₂) b ψ₁ x)) := by
      simp only [ψ₁, ψ₂, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source]
      congr 1; funext v; rw [hJ v]
    rw [hwd] at h2
    have hT_eq : Φ.symm ⁻¹' V x₀ = ψ₁.target := by
      simp only [V, ψ₁, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target, Set.image_comp]
      exact Set.preimage_image_eq _ Φ.symm.injective
    have hψ₁_meas : Measurable (⇑ψ₁) := hψ₁_coe ▸ (continuous_ofEuclidean 2).measurable
    rw [Measure.restrict_map Φ.symm.continuous.measurable (hV_open x₀).measurableSet, hT_eq, ← h1,
      Measure.map_map Φ.symm.continuous.measurable hψ₁_meas,
      show (Φ.symm ∘ ⇑ψ₁ : EuclideanSpace ℝ (Fin 2) → M) = ⇑ψ₂ by rw [hψ₁_coe, hψ₂_coe], h2]
    exact congrArg _ (IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _)
  rw [← hmp.integral_comp' (f := Φ.symm.toHomeomorph.toMeasurableEquiv) g.scalarCurvature,
    show (fun y ↦ g.scalarCurvature (Φ.symm.toHomeomorph.toMeasurableEquiv y)) =
      g'.scalarCurvature from funext fun y ↦ (g.scalarCurvature_pullback Φ.symm hΦ hinj y).symm]
  exact integral_scalarCurvature_two_eq_zero g'

/-- In dimension `n ≤ 1`, no smooth Riemannian metric on `UnitAddTorus (Fin n)` has strictly
positive scalar curvature. -/
theorem not_hasPositiveScalarCurvature_of_le_one {n : ℕ} (hn : n ≤ 1)
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (Fin n → ℝ) (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x)) :
    ¬ g.HasPositiveScalarCurvature := by
  intro hg
  let Iₙ := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  have hpos : 0 < g.scalarCurvature 0 := (g.hasPositiveScalarCurvature_iff.1 hg) 0
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦ TangentSpace Iₙ x) :=
    ⟨g.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle Iₙ ∞ (Fin n → ℝ)
      (fun x : UnitAddTorus (Fin n) ↦ TangentSpace Iₙ x) := Bundle.instIsContMDiffRiemannianBundle g
  have hzero : g.scalarCurvature 0 = 0 := by
    rw [g.scalarCurvature_def]
    refine CovariantDerivative.scalarCurvature_eq_zero_of_curvatureTensor_eq_zero _ 0
      (CovariantDerivative.curvatureTensor_eq_zero_of_finrank_le_one _ 0 ?_)
    change Module.finrank ℝ (Fin n → ℝ) ≤ 1; simpa using hn
  linarith

/-- In dimension `n = 2`, no smooth Riemannian metric on `UnitAddTorus (Fin 2)` has strictly
positive scalar curvature (proved via Gauss–Bonnet under standard Lean axioms). -/
theorem not_hasPositiveScalarCurvature_two
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) ∞
      (Fin 2 → ℝ) (fun x : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x)) :
    ¬ g.HasPositiveScalarCurvature := by
  intro hg
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  let _ : RiemannianBundle (fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) :=
    ⟨g.toRiemannianMetric⟩
  have _ : IsContMDiffRiemannianBundle I₂ ∞ (Fin 2 → ℝ)
      (fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) := Bundle.instIsContMDiffRiemannianBundle g
  have _ : IsContinuousRiemannianBundle (Fin 2 → ℝ)
      (fun x : UnitAddTorus (Fin 2) ↦ TangentSpace I₂ x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  obtain ⟨ε, hε_pos, hε_le⟩ := hg.exists_pos_le
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume I₂ (UnitAddTorus (Fin 2)) :=
    TauCeti.riemannianTotalVolume_pos
  have hint_le : ε * TauCeti.riemannianTotalVolume I₂ (UnitAddTorus (Fin 2)) ≤
      ∫ x : UnitAddTorus (Fin 2), g.scalarCurvature x
        ∂TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2)) := by
    have hconst : ∫ _ : UnitAddTorus (Fin 2),
      ε ∂TauCeti.riemannianVolume I₂ (UnitAddTorus (Fin 2)) =
        ε * TauCeti.riemannianTotalVolume I₂ (UnitAddTorus (Fin 2)) := by
      rw [integral_const, smul_eq_mul, mul_comm, TauCeti.riemannianTotalVolume_def]
    rw [← hconst]
    exact integral_mono (integrable_const ε)
      (g.continuous_scalarCurvature.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) hε_le
  have hzero := integral_scalarCurvature_two_eq_zero g
  nlinarith

end LowDimZeroAxioms

/-! ### Gromov–Lawson nonexistence of positive scalar curvature on `Tⁿ` and corollaries -/

section GromovLawson

/-- **Gromov–Lawson nonexistence of positive scalar curvature on the `n`-torus**: no smooth
Riemannian metric on `UnitAddTorus (Fin n)` has strictly positive scalar curvature everywhere
(Gromov and Lawson 1980, *Ann. of Math.* (2) 111, no. 2, 209–230, Corollary A). -/
theorem not_hasPositiveScalarCurvature (n : ℕ)
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (Fin n → ℝ) (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x)) :
    ¬ g.HasPositiveScalarCurvature := by
  intro hg
  let r : ℕ := 4 - n % 4
  let m : ℕ := 2 * (n / 4 + 1)
  have hdim : 2 * m = n + r := by omega
  let In := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  let Ir := ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ)
  let Im := ModelWithCorners.pi fun _ : Fin (2 * m) ↦ 𝓘(ℝ)
  let gProd := g.prodTangentSpace (torusFlatMetric r)
  have hgProd : gProd.HasPositiveScalarCurvature :=
    hg.prodTangentSpace_of_nonneg (fun y ↦ by rw [scalarCurvature_torusFlatMetric])
  let Φ₁ : UnitAddTorus (Fin (2 * m)) → UnitAddTorus (Fin n) :=
    fun x i ↦ x ⟨i.1, by omega⟩
  let Φ₂ : UnitAddTorus (Fin (2 * m)) → UnitAddTorus (Fin r) :=
    fun x j ↦ x ⟨n + j.1, by omega⟩
  let Φ : UnitAddTorus (Fin (2 * m)) → UnitAddTorus (Fin n) × UnitAddTorus (Fin r) :=
    fun x ↦ (Φ₁ x, Φ₂ x)
  have hΦ₁ : ContMDiff Im In ∞ Φ₁ :=
    contMDiff_pi_iff.2 fun i ↦ _root_.contMDiff_apply (i := (⟨i.1, by omega⟩ : Fin (2 * m)))
  have hΦ₂ : ContMDiff Im Ir ∞ Φ₂ :=
    contMDiff_pi_iff.2 fun j ↦ _root_.contMDiff_apply (i := (⟨n + j.1, by omega⟩ : Fin (2 * m)))
  let Φinv : UnitAddTorus (Fin n) × UnitAddTorus (Fin r) → UnitAddTorus (Fin (2 * m)) :=
    fun p k ↦ if hk : k.1 < n then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n, by omega⟩
  have hΦinv : ContMDiff (In.prod Ir) Im ∞ Φinv :=
    contMDiff_pi_iff.2 fun k ↦ by
      by_cases hk : k.1 < n
      · have h1 : ContMDiff In 𝓘(ℝ) ∞ (fun y : UnitAddTorus (Fin n) ↦ y ⟨k.1, hk⟩) :=
          _root_.contMDiff_apply (i := (⟨k.1, hk⟩ : Fin n))
        simp only [Φinv, hk, ↓reduceDIte]
        exact h1.comp (contMDiff_fst (I := In) (J := Ir))
      · have h2 : ContMDiff Ir 𝓘(ℝ) ∞ (fun y : UnitAddTorus (Fin r) ↦ y ⟨k.1 - n, by omega⟩) :=
          _root_.contMDiff_apply (i := (⟨k.1 - n, by omega⟩ : Fin r))
        simp only [Φinv, hk, ↓reduceDIte]
        exact h2.comp (contMDiff_snd (I := In) (J := Ir))
  let Ψ : UnitAddTorus (Fin (2 * m)) ≃ₘ^∞⟮Im, In.prod Ir⟯
      UnitAddTorus (Fin n) × UnitAddTorus (Fin r) :=
    { toFun := Φ
      invFun := Φinv
      left_inv := fun x ↦ funext fun k ↦ by
        by_cases hk : k.1 < n
        · simp [Φ, Φ₁, Φinv, hk]
        · simp only [Φ, Φ₂, Φinv, hk, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp; omega)
      right_inv := fun ⟨x, y⟩ ↦ Prod.ext
        (funext fun i ↦ by simp [Φ, Φ₁, Φinv, i.2])
        (funext fun j ↦ by
          have hnot : ¬ (n + j.1 < n) := by omega
          simp only [Φ, Φ₂, Φinv, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp))
      contMDiff_toFun := hΦ₁.prodMk hΦ₂
      contMDiff_invFun := hΦinv }
  have hΨ : ContMDiff Im (In.prod Ir) (∞ + 1) Ψ := by simpa using Ψ.contMDiff
  have hinj : ∀ x, Function.Injective (mfderiv Im (In.prod Ir) Ψ x) := fun x ↦
    (Ψ.isInvertible_mfderiv (x := x) (by simp)).injective
  exact PaperLib.TorusDirac.not_hasPositiveScalarCurvature_of_even_half (m := m)
    ⟨n / 4 + 1, by omega⟩ (gProd.pullback Ψ hΨ hinj) (hgProd.pullback Ψ hΨ hinj)

/-- Every smooth Riemannian metric on `UnitAddTorus (Fin n)` has at least one point of nonpositive
scalar curvature. -/
theorem exists_scalarCurvature_nonpos (n : ℕ)
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (Fin n → ℝ) (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x)) :
    ∃ x : UnitAddTorus (Fin n), g.scalarCurvature x ≤ 0 := by
  by_contra! hpos
  exact not_hasPositiveScalarCurvature n g (g.hasPositiveScalarCurvature_iff.2 hpos)

/-- **Diffeomorphism invariance of Gromov–Lawson's obstruction**: any smooth manifold diffeomorphic
to `UnitAddTorus (Fin n)` admits no smooth Riemannian metric of strictly positive scalar curvature.
-/
theorem not_hasPositiveScalarCurvature_of_diffeomorph_unitAddTorus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ}
    (Φ : M ≃ₘ^∞⟮I, ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)⟯ UnitAddTorus (Fin n))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ¬ g.HasPositiveScalarCurvature := by
  intro hg
  have hΦ : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) I (∞ + 1) Φ.symm := by
    simpa using Φ.symm.contMDiff
  have hinj : ∀ y, Function.Injective
      (mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) I Φ.symm y) := fun y ↦
    (Φ.symm.isInvertible_mfderiv (x := y) (by simp)).injective
  exact not_hasPositiveScalarCurvature n (g.pullback Φ.symm hΦ hinj) (hg.pullback Φ.symm hΦ hinj)

/-- Every smooth Riemannian metric on a manifold diffeomorphic to `UnitAddTorus (Fin n)` has a
point of nonpositive scalar curvature. -/
theorem exists_scalarCurvature_nonpos_of_diffeomorph_unitAddTorus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ}
    (Φ : M ≃ₘ^∞⟮I, ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)⟯ UnitAddTorus (Fin n))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    ∃ x : M, g.scalarCurvature x ≤ 0 := by
  by_contra! hpos
  exact not_hasPositiveScalarCurvature_of_diffeomorph_unitAddTorus Φ g
    (g.hasPositiveScalarCurvature_iff.2 hpos)

private theorem scalarCurvature_conformal_pow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (hn : 3 ≤ n) (hdim : Module.finrank ℝ E = n)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) (x : M) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    let φ : M → ℝ := fun y ↦ (2 / ((n : ℝ) - 2)) * Real.log (u y)
    let f : M → ℝ := fun y ↦ Real.exp (2 * φ y)
    have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := contMDiff_const.mul (hu.log fun y ↦ (hu_pos y).ne')
    have hf : ContMDiff I 𝓘(ℝ) ∞ f := Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hφ)
    (g.rescale f hf (fun _ ↦ Real.exp_pos _)).scalarCurvature x =
      (f x * u x)⁻¹ * (g.scalarCurvature x * u x -
        4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) * TauCeti.Manifold.laplaceBeltrami I u x) := by
  intro _ φ f hφ hf
  have _ : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hsc := g.scalarCurvature_rescale (φ := φ) hf (fun y ↦ Real.exp_pos (2 * φ y)) (fun _ ↦ rfl) x
  have hlog_c2 : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ Real.log (u y)) :=
    (hu.log fun y ↦ (hu_pos y).ne').of_le (by simp)
  have hu_c2 : ContMDiff I 𝓘(ℝ) 2 u := hu.of_le (by simp)
  have hlap_smul : TauCeti.Manifold.laplaceBeltrami I φ x =
      (2 / ((n : ℝ) - 2)) * TauCeti.Manifold.laplaceBeltrami I (fun y ↦ Real.log (u y)) x :=
    TauCeti.Manifold.laplaceBeltrami_smul I (2 / ((n : ℝ) - 2)) hlog_c2 x
  have hlap_log : TauCeti.Manifold.laplaceBeltrami I (fun y ↦ Real.log (u y)) x =
      TauCeti.Manifold.laplaceBeltrami I u x / u x -
        ‖TauCeti.Manifold.mgradient I u x‖ ^ 2 / u x ^ 2 :=
    TauCeti.Manifold.laplaceBeltrami_log I hu_c2 (fun y ↦ (hu_pos y).ne') x
  have hgrad : TauCeti.Manifold.mgradient I φ x =
      ((2 / ((n : ℝ) - 2)) * (u x)⁻¹) • TauCeti.Manifold.mgradient I u x := by
    change TauCeti.Manifold.mgradient I ((2 / ((n : ℝ) - 2)) • fun y ↦ Real.log (u y)) x = _
    rw [TauCeti.Manifold.mgradient_smul, Pi.smul_apply,
      TauCeti.Manifold.mgradient_log (hu.mdifferentiable (by simp) x), smul_smul]
  have hnorm_grad : ‖TauCeti.Manifold.mgradient I φ x‖ ^ 2 =
      (2 / ((n : ℝ) - 2)) ^ 2 * (‖TauCeti.Manifold.mgradient I u x‖ ^ 2 / u x ^ 2) := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hux : u x ≠ 0 := (hu_pos x).ne'
  rw [hsc, hdim, hlap_smul, hlap_log, hnorm_grad]; field_simp [hn2, hux]; ring

/-- **Diffeomorphism-transferred conformal Laplacian obstruction (`n ≥ 3`)**: for any smooth
manifold `(M, I)` diffeomorphic to `UnitAddTorus (Fin n)` (`n ≥ 3`), any smooth metric `g` on `M`,
and any strictly positive smooth function `u : M → ℝ`, there exists `x : M` where
`Sc_g(x) u(x) - 4(n-1)/(n-2) Δ_g u(x) ≤ 0`. -/
theorem exists_scalarCurvature_sub_conformalLaplacian_nonpos_of_diffeomorph_unitAddTorus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (hn : 3 ≤ n)
    (Φ : M ≃ₘ^∞⟮I, ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)⟯ UnitAddTorus (Fin n))
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hu_pos : ∀ x, 0 < u x) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    ∃ x : M,
      g.scalarCurvature x * u x -
        4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) * TauCeti.Manifold.laplaceBeltrami I u x ≤ 0 := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hdim : Module.finrank ℝ E = n := by
    obtain ⟨A, -⟩ := Φ.isInvertible_mfderiv (x := Φ.symm 0) (by simp)
    have hfr := A.toLinearEquiv.finrank_eq
    change Module.finrank ℝ E = Module.finrank ℝ (Fin n → ℝ) at hfr; simpa using hfr
  let φ : M → ℝ := fun y ↦ (2 / ((n : ℝ) - 2)) * Real.log (u y)
  let f : M → ℝ := fun y ↦ Real.exp (2 * φ y)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    Real.contDiff_exp.comp_contMDiff
      (contMDiff_const.mul (contMDiff_const.mul (hu.log fun y ↦ (hu_pos y).ne')))
  have hf_pos : ∀ y, 0 < f y := fun y ↦ Real.exp_pos _
  obtain ⟨x, hx⟩ :=
    exists_scalarCurvature_nonpos_of_diffeomorph_unitAddTorus Φ (g.rescale f hf hf_pos)
  refine ⟨x, ?_⟩
  have hid := scalarCurvature_conformal_pow hn hdim g hu hu_pos x
  dsimp only [φ, f] at hid; rw [hid] at hx
  exact nonpos_of_mul_nonpos_right hx (inv_pos.mpr (mul_pos (hf_pos x) (hu_pos x)))

/-- **Conformal Laplacian / Yamabe sign obstruction on `UnitAddTorus (Fin n)` (`n ≥ 3`)**: for
every smooth Riemannian metric `g` and every strictly positive smooth function `u` on
`UnitAddTorus (Fin n)` (`n ≥ 3`), the conformal Laplacian operator `Sc_g u - 4(n-1)/(n-2) Δ_g u`
cannot be everywhere strictly positive. -/
theorem exists_scalarCurvature_sub_conformalLaplacian_nonpos
    {n : ℕ} (hn : 3 ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (Fin n → ℝ) (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x))
    {u : UnitAddTorus (Fin n) → ℝ}
    (hu : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ u)
    (hu_pos : ∀ x, 0 < u x) :
    let _ : RiemannianBundle (fun x : UnitAddTorus (Fin n) ↦
      TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x) := ⟨g.toRiemannianMetric⟩
    ∃ x : UnitAddTorus (Fin n),
      g.scalarCurvature x * u x -
        4 * ((n : ℝ) - 1) / ((n : ℝ) - 2) *
          TauCeti.Manifold.laplaceBeltrami
            (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) u x ≤ 0 :=
  exists_scalarCurvature_sub_conformalLaplacian_nonpos_of_diffeomorph_unitAddTorus hn
    (Diffeomorph.refl (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (UnitAddTorus (Fin n)) ∞)
    g hu hu_pos

end GromovLawson

/-! ### Unmarked 0-axiom sharpness witnesses -/

section SharpnessWitnesses

/-- **Curvature-inequality sharpness witness (under standard Lean axioms)**: `UnitAddTorus (Fin n)`
admits a smooth flat Riemannian metric whose scalar curvature is everywhere nonnegative
(`0 ≤ Sc`), showing that strict positivity `0 < Sc` cannot be relaxed to `0 ≤ Sc`. -/
theorem flatMetric_nonneg_scalarCurvature_witness (n : ℕ) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) ∞
      (Fin n → ℝ) (fun x : UnitAddTorus (Fin n) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) x),
      ∀ x : UnitAddTorus (Fin n), 0 ≤ g.scalarCurvature x :=
  ⟨torusFlatMetric n, fun x ↦ by rw [scalarCurvature_torusFlatMetric]⟩

/-- **Topology-sharpness witness (under standard Lean axioms)**: for every `n ≥ 2`, the round
metric on the unit sphere `Sⁿ ⊂ ℝⁿ⁺¹` has strictly positive scalar curvature, showing that the
torus topology hypothesis in Gromov–Lawson's theorem is essential. -/
theorem sphere_hasPositiveScalarCurvature_witness {n : ℕ} (hn : 2 ≤ n) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin (n + 1)))
      (n := n)).ofLE le_top).HasPositiveScalarCurvature := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [Bundle.ContMDiffRiemannianMetric.hasPositiveScalarCurvature_iff]
  intro p
  rw [TauCeti.scalarCurvature_sphereRoundMetric_ofLE]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

end SharpnessWitnesses

end UnitAddTorus

end

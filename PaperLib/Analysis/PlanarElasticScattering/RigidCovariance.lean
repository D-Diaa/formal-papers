module

public import PaperLib.Analysis.PlanarElasticScattering.BettiKupradze
public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Rigid-Motion Equivariance, Weak Navier–Lamé Equations, and Reflection Diagonalization

Layer 3 infrastructure for distributional planar elastodynamics and Euclidean rigid-motion
covariance on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`:
- Weak Navier–Lamé equations: `testVec`, `singleTestVec`, `IsWeakNavierEqOn`,
  `IsWeakConstNavierEqOn`, `IsWeakKupradzeOn`, `isWeakNavierEqOn_iff_single`,
  `IsWeakConstNavierEqOn.shift_coeff`, `isWeakConstNavierEqOn_add_of_coupled`,
  `integral_planarBilinDot_lameNavierOp_testVec`, `isWeakNavierEqOn_of_contDiffOn`,
  `ae_eq_of_isWeakNavierEqOn_of_contDiffOn`, `eq_of_isWeakNavierEqOn_of_contDiffOn`.
- Rigid-motion equivariance: `orthogMatrix`, `complexifyOrthog`, `rigidPreimage`, `rigidPullback`,
  `rigidPushforwardScalarTest`, `rigidPushforwardTest`, `measurePreserving_rigidMap`,
  `dispJacobian_rigidPullback`, `planarDiv_rigidPullback`, `cauchyStress_rigidPullback`,
  `conormalTraction_rigidPullback`, `lameNavierOp_rigidPullback`,
  `kupradzeNavierOp_rigidPullback`, `isWeakNavierEqOn_rigidPullback_iff`.
- Reflection diagonalization & witnesses: `reflectionSymbolMatrix`, `reflectionSymbolMatrix_sq`,
  `kelvinChristoffelSymbol_eq_reflection_mul_diag`, `isWeakKupradzeOn_longitudinalPlaneWave`,
  `not_isWeakKupradzeOn_const`.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Topology

/-! ### Test Vector Fields -/
section TestVectorFields
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
section
variable (ψ : Fin 2 → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin 2))
/-- Assemble a `ℂ²`-valued test vector field from `ψ : Fin 2 → 𝓓(Ω, ℝ)`. -/
noncomputable def testVec : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk ((ψ 0 x : ℝ) : ℂ) ((ψ 1 x : ℝ) : ℂ)

lemma testVec_def : testVec ψ x = planarVecMk ((ψ 0 x : ℝ) : ℂ) ((ψ 1 x : ℝ) : ℂ) := rfl

@[simp, grind =] lemma testVec_apply (i : Fin 2) : testVec ψ x i = ((ψ i x : ℝ) : ℂ) := by
  fin_cases i <;> rfl

@[simp, grind =] lemma testVec_zero : testVec (0 : Fin 2 → 𝓓(Ω, ℝ)) x = 0 :=
  euclideanFinTwo_ext (by simp) (by simp)
end
@[simp, grind =] lemma testVec_add (ψ₁ ψ₂ : Fin 2 → 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) :
    testVec (ψ₁ + ψ₂) x = testVec ψ₁ x + testVec ψ₂ x := euclideanFinTwo_ext (by simp) (by simp)

/-- Place a scalar test function `φ : 𝓓(Ω, ℝ)` in coordinate slot `k : Fin 2` and `0` elsewhere. -/
noncomputable def singleTestVec (k : Fin 2) (φ : 𝓓(Ω, ℝ)) : Fin 2 → 𝓓(Ω, ℝ) :=
  fun i ↦ if i = k then φ else 0

lemma singleTestVec_def (k : Fin 2) (φ : 𝓓(Ω, ℝ)) :
    singleTestVec k φ = fun i ↦ if i = k then φ else 0 := rfl

@[simp, grind =] lemma singleTestVec_apply (k : Fin 2) (φ : 𝓓(Ω, ℝ)) (i : Fin 2) :
    singleTestVec k φ i = if i = k then φ else 0 := rfl

lemma singleTestVec_self (k : Fin 2) (φ : 𝓓(Ω, ℝ)) : singleTestVec k φ k = φ := by simp

/-- Decomposition of `ψ : Fin 2 → 𝓓(Ω, ℝ)` into its two single-slot components. -/
lemma eq_add_singleTestVec (ψ : Fin 2 → 𝓓(Ω, ℝ)) :
    ψ = singleTestVec 0 (ψ 0) + singleTestVec 1 (ψ 1) := by
  funext i; fin_cases i <;> simp [singleTestVec_apply]

/-- Smoothness (`C^∞`, i.e., `ContDiff ℝ (⊤ : ℕ∞)`) of `testVec ψ`. -/
theorem contDiff_testVec (ψ : Fin 2 → 𝓓(Ω, ℝ)) : ContDiff ℝ (⊤ : ℕ∞) (testVec ψ) := by
  rw [show testVec ψ = fun x ↦ ((ψ 0 x : ℝ) : ℂ) • planarVecMk 1 0 +
      ((ψ 1 x : ℝ) : ℂ) • planarVecMk 0 1 by funext x; apply euclideanFinTwo_ext <;> simp]
  exact ((Complex.ofRealCLM.contDiff.comp (ψ 0).contDiff).smul contDiff_const).add
    ((Complex.ofRealCLM.contDiff.comp (ψ 1).contDiff).smul contDiff_const)

private lemma tsupport_testVec_subset_union (ψ : Fin 2 → 𝓓(Ω, ℝ)) :
    tsupport (testVec ψ) ⊆ tsupport (ψ 0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∪
      tsupport (ψ 1 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  closure_minimal (fun _ hx ↦ by
    by_contra h; simp only [mem_union, not_or] at h
    exact hx (euclideanFinTwo_ext (by simp [image_eq_zero_of_notMem_tsupport h.1])
      (by simp [image_eq_zero_of_notMem_tsupport h.2])))
    ((isClosed_tsupport _).union (isClosed_tsupport _))

/-- Every `testVec ψ` has compact support. -/
theorem hasCompactSupport_testVec (ψ : Fin 2 → 𝓓(Ω, ℝ)) : HasCompactSupport (testVec ψ) :=
  ((ψ 0).hasCompactSupport.union (ψ 1).hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_testVec_subset_union ψ)

/-- The topological support of `testVec ψ` lies inside `Ω`. -/
theorem tsupport_testVec_subset (ψ : Fin 2 → 𝓓(Ω, ℝ)) :
    tsupport (testVec ψ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  (tsupport_testVec_subset_union ψ).trans (union_subset (ψ 0).tsupport_subset (ψ 1).tsupport_subset)
end TestVectorFields

/-! ### Private Regularity, Support, and Integrability Helpers -/
section Helpers
variable {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {u v w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
private noncomputable def cProj (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℂ) i

private lemma contDiffOn_planarPartial {n : ℕ∞ω} (m : ℕ∞ω) {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : IsOpen s) {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : ContDiffOn ℝ n f s) (hmn : m + 1 ≤ n)
    (j : Fin 2) : ContDiffOn ℝ m (planarPartial j f) s :=
  ((ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp_contDiffOn
    (hf.fderivWithin hs.uniqueDiffOn hmn)).congr fun x hx ↦ by
      simp [planarPartial_def, fderivWithin_of_isOpen hs hx]

private lemma contDiffAt_cauchyStress (lam mu : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    ContDiffAt ℝ 1 (fun y ↦ cauchyStress lam mu u y i j) x := by
  have hp := fun a b ↦ (ContinuousLinearMap.apply ℝ ℂ (planarBasis b)).contDiff.contDiffAt.comp x
    ((hu.coord a).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))
  exact (((contDiffAt_const (c := (lam : ℂ)).mul ((hp 0 0).add (hp 1 1))).mul
      (contDiffAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ) i j))).add
    ((contDiffAt_const (c := (mu : ℂ))).mul ((hp i j).add (hp j i)))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp only; rw [cauchyStress_apply, planarDiv_def]; rfl)

private lemma planarPartial_eq_zero_of_open_zero {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (h0 : ∀ z ∈ U, v z = 0) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ U)
    (i j : Fin 2) : planarPartial j (fun z ↦ v z i) y = 0 := by
  have hev : (fun z ↦ v z i) =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℂ) :=
    eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ by simp [h0 z hz]
  rw [planarPartial_congr_nhds j hev, planarPartial_zero]

/-- The Lamé–Navier operator maps `C^2` fields on an open set `Ω` to continuous fields on `Ω`. -/
theorem continuousOn_lameNavierOp (lam mu : ℝ) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (lameNavierOp lam mu u) Ω := by
  have h1 : ∀ i j, ContDiffOn ℝ 1 (planarPartial j (fun y ↦ u y i)) Ω := fun i j ↦
    contDiffOn_planarPartial 1 Ω.isOpen ((cProj i).contDiff.comp_contDiffOn hu) (by norm_num) j
  have hdiv : ContDiffOn ℝ 1 (planarDiv u) Ω :=
    ((h1 0 0).add (h1 1 1)).congr fun x _ ↦ (planarDiv_def u x).symm
  have hc : ∀ i, ContinuousOn (fun x ↦ lameNavierOp lam mu u x i) Ω := fun i ↦ by
    have h2 := fun j ↦ (contDiffOn_planarPartial 0 Ω.isOpen (h1 i j) (by norm_num) j).continuousOn
    exact (((continuousOn_const (c := (mu : ℂ))).mul ((h2 0).add (h2 1))).add
      ((continuousOn_const (c := ((lam + mu : ℝ) : ℂ))).mul
        (contDiffOn_planarPartial 0 Ω.isOpen hdiv (by norm_num) i).continuousOn)).congr
      fun x _ ↦ by simp [lameNavierOp_apply, planarScalarLaplacian_def]
  exact (((hc 0).smul (continuousOn_const (c := planarVecMk 1 0))).add
    ((hc 1).smul (continuousOn_const (c := planarVecMk 0 1)))).congr fun x _ ↦
      euclideanFinTwo_ext (by simp) (by simp)

/-- The Lamé–Navier operator vanishes outside the topological support of `v`. -/
theorem lameNavierOp_eq_zero_of_notMem_tsupport (lam mu : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ tsupport v) : lameNavierOp lam mu v x = 0 := by
  obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hx)
  have hp : ∀ i j y, y ∈ U → planarPartial j (fun z ↦ v z i) y = 0 := fun i j y hy ↦
    planarPartial_eq_zero_of_open_zero hUopen (fun z hz ↦ hUsub hz) hy i j
  have hdiv : planarDiv v =ᶠ[𝓝 x] 0 := eventuallyEq_of_mem (hUopen.mem_nhds hxU) fun y hy ↦ by
    rw [planarDiv_def, hp 0 0 y hy, hp 1 1 y hy, add_zero]; rfl
  have hlap : ∀ i, planarScalarLaplacian (fun y ↦ v y i) x = 0 := fun i ↦ by
    have hq : ∀ j, planarPartial j (fun y ↦ v y i) =ᶠ[𝓝 x] 0 := fun j ↦
      eventuallyEq_of_mem (hUopen.mem_nhds hxU) fun y hy ↦ hp i j y hy
    rw [planarScalarLaplacian_def, planarPartial_congr_nhds 0 (hq 0),
      planarPartial_congr_nhds 1 (hq 1), planarPartial_zero, planarPartial_zero, add_zero]
  exact euclideanFinTwo_ext (by simp [lameNavierOp_apply, hlap, planarPartial_congr_nhds _ hdiv])
    (by simp [lameNavierOp_apply, hlap, planarPartial_congr_nhds _ hdiv])

/-- The Lamé–Navier operator does not enlarge topological support. -/
theorem tsupport_lameNavierOp_subset (lam mu : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    tsupport (lameNavierOp lam mu v) ⊆ tsupport v :=
  closure_minimal (fun _ hx ↦ by
    by_contra h; exact hx (lameNavierOp_eq_zero_of_notMem_tsupport lam mu h)) (isClosed_tsupport v)

/-- Pairing a locally integrable field on `U` with a continuous compactly supported field whose
topological support lies in `U` is globally integrable. -/
theorem integrable_planarBilinDot_of_loc {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hu : LocallyIntegrableOn u U volume) (hwc : Continuous w) (hws : HasCompactSupport w)
    (hwsub : tsupport w ⊆ U) : Integrable (fun x ↦ planarBilinDot (u x) (w x)) volume := by
  have hc : ∀ i : Fin 2, Integrable (fun x ↦ u x i * w x i) volume := fun i ↦ by
    have hui := (cProj i).integrable_comp (hu.integrableOn_compact_subset hwsub hws)
    have hwi : Continuous (fun x ↦ w x i) := (cProj i).continuous.comp hwc
    obtain ⟨C, hC⟩ :=
      hwi.bounded_above_of_compact_support (hws.comp_left (g := cProj i) (map_zero _))
    exact (integrableOn_iff_integrable_of_support_subset fun x hx ↦ by
      by_contra hnx; exact hx (by simp [image_eq_zero_of_notMem_tsupport hnx])).mp
      ((hui.bdd_mul hwi.aestronglyMeasurable (ae_of_all _ hC)).congr
        (ae_of_all _ fun _ ↦ mul_comm _ _))
  exact ((hc 0).add (hc 1)).congr (ae_of_all _ fun x ↦ (planarBilinDot_def (u x) (w x)).symm)

/-- Pairing a locally integrable field on `Ω` with `testVec ψ` is globally integrable. -/
theorem integrable_planarBilinDot_testVec (hu : LocallyIntegrableOn u Ω volume)
    (ψ : Fin 2 → 𝓓(Ω, ℝ)) : Integrable (fun x ↦ planarBilinDot (u x) (testVec ψ x)) volume :=
  integrable_planarBilinDot_of_loc hu (contDiff_testVec ψ).continuous
    (hasCompactSupport_testVec ψ) (tsupport_testVec_subset ψ)

/-- Pairing a locally integrable field on `Ω` with `lameNavierOp lam mu (testVec ψ)` is globally
integrable. -/
theorem integrable_planarBilinDot_lameNavierOp_testVec (lam mu : ℝ)
    (hu : LocallyIntegrableOn u Ω volume) (ψ : Fin 2 → 𝓓(Ω, ℝ)) :
    Integrable (fun x ↦ planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x)) volume :=
  integrable_planarBilinDot_of_loc hu (continuousOn_univ.mp (continuousOn_lameNavierOp lam mu
      (Ω := ⊤) ((contDiff_testVec ψ).of_le (by simp)).contDiffOn))
    ((hasCompactSupport_testVec ψ).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_lameNavierOp_subset lam mu (testVec ψ)))
    ((tsupport_lameNavierOp_subset lam mu (testVec ψ)).trans (tsupport_testVec_subset ψ))

private lemma integrable_mass_testVec {rho : EuclideanSpace ℝ (Fin 2) → ℝ} {omega : ℝ}
    (hrhou : LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume)
    (ψ : Fin 2 → 𝓓(Ω, ℝ)) : Integrable (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) *
      planarBilinDot (u x) (testVec ψ x)) volume := by
  simpa only [planarBilinDot_smul_left] using integrable_planarBilinDot_testVec hrhou ψ

private lemma integrable_weakLhs (lam mu : ℝ) {rho : EuclideanSpace ℝ (Fin 2) → ℝ} {omega : ℝ}
    (hu : LocallyIntegrableOn u Ω volume)
    (hru : LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume)
    (ψ : Fin 2 → 𝓓(Ω, ℝ)) : Integrable (fun x ↦ planarBilinDot (u x)
      (lameNavierOp lam mu (testVec ψ) x) + ((rho x * omega ^ 2 : ℝ) : ℂ) *
      planarBilinDot (u x) (testVec ψ x)) volume :=
  (integrable_planarBilinDot_lameNavierOp_testVec lam mu hu ψ).add (integrable_mass_testVec hru ψ)

private lemma lameNavierOp_add_of_contDiff (lam mu : ℝ) (h₁ : ContDiff ℝ (2 : ℕ∞ω) u)
    (h₂ : ContDiff ℝ (2 : ℕ∞ω) v) (x : EuclideanSpace ℝ (Fin 2)) :
    lameNavierOp lam mu (u + v) x = lameNavierOp lam mu u x + lameNavierOp lam mu v x := by
  have hd : ∀ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)), ContDiff ℝ (2 : ℕ∞ω) g →
      ∀ i j, Differentiable ℝ (planarPartial j (fun y ↦ g y i)) := fun g hg i j ↦
    ((ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp
      (((cProj i).contDiff.comp hg).fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2))).differentiable
      one_ne_zero
  have hddiv : ∀ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)), ContDiff ℝ (2 : ℕ∞ω) g →
      DifferentiableAt ℝ (planarDiv g) x := fun g hg ↦ ((hd g hg 0 0 x).add
        (hd g hg 1 1 x)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ planarDiv_def g y)
  have hp : ∀ i j, planarPartial j (fun y ↦ (u + v) y i) = fun y ↦
      planarPartial j (fun z ↦ u z i) y + planarPartial j (fun z ↦ v z i) y := fun i j ↦
    funext fun y ↦ planarPartial_add j ((h₁.differentiable (by norm_num) y).coord i)
      ((h₂.differentiable (by norm_num) y).coord i)
  have hdiv : planarDiv (u + v) = fun y ↦ planarDiv u y + planarDiv v y := by
    funext y; rw [planarDiv_def, planarDiv_def, planarDiv_def, hp 0 0, hp 1 1]; ring
  apply euclideanFinTwo_ext <;>
    (simp only [PiLp.add_apply, lameNavierOp_apply, planarScalarLaplacian_def, hp, hdiv];
     rw [planarPartial_add 0 (hd u h₁ _ 0 x) (hd v h₂ _ 0 x),
       planarPartial_add 1 (hd u h₁ _ 1 x) (hd v h₂ _ 1 x),
       planarPartial_add _ (hddiv u h₁) (hddiv v h₂)]; ring)

private lemma lameNavierOp_const (lam mu : ℝ) (c : EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : lameNavierOp lam mu (fun _ ↦ c) x = 0 := by
  have hp : ∀ i j, planarPartial j (fun _ ↦ c i) = fun _ ↦ (0 : ℂ) := fun i j ↦
    funext fun y ↦ planarPartial_const j (c i) y
  have hdiv : planarDiv (fun _ ↦ c) = fun _ ↦ (0 : ℂ) := by funext y; simp [planarDiv_def]
  apply euclideanFinTwo_ext <;> simp [lameNavierOp_apply, planarScalarLaplacian_def, hp, hdiv]
end Helpers

/-! ### Weak / Distributional Navier–Lamé Equations -/
section WeakNavierEquations
section WeakDefs
variable (lam mu : ℝ) (rho : EuclideanSpace ℝ (Fin 2) → ℝ) (omega : ℝ) (c : ℝ)
  (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
  (u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
/-- Distributional (weak) time-harmonic Navier–Lamé equation on an open set `Ω ⊆ ℝ²`:
`L_{λ,μ} u + ρ ω² u = f` in `𝓓'(Ω)`, with explicit `LocallyIntegrableOn` guards. -/
def IsWeakNavierEqOn : Prop := LocallyIntegrableOn u Ω volume ∧
  LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume ∧
  LocallyIntegrableOn f Ω volume ∧ ∀ ψ : Fin 2 → 𝓓(Ω, ℝ),
    ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
      ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) =
      ∫ x, planarBilinDot (f x) (testVec ψ x)

lemma isWeakNavierEqOn_iff : IsWeakNavierEqOn lam mu rho omega Ω u f ↔
    LocallyIntegrableOn u Ω volume ∧
      LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume ∧
      LocallyIntegrableOn f Ω volume ∧ ∀ ψ : Fin 2 → 𝓓(Ω, ℝ),
        ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
          ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) =
          ∫ x, planarBilinDot (f x) (testVec ψ x) := Iff.rfl

/-- Constant-coefficient weak Navier–Lamé equation `L_{λ,μ} u + c u = f` on `Ω`. -/
def IsWeakConstNavierEqOn : Prop := IsWeakNavierEqOn lam mu (fun _ ↦ c) 1 Ω u f

lemma isWeakConstNavierEqOn_def :
    IsWeakConstNavierEqOn lam mu c Ω u f = IsWeakNavierEqOn lam mu (fun _ ↦ c) 1 Ω u f := rfl

/-- Characterization of `IsWeakConstNavierEqOn`, discharging the automatic scalar-multiple guard. -/
lemma isWeakConstNavierEqOn_iff : IsWeakConstNavierEqOn lam mu c Ω u f ↔
    LocallyIntegrableOn u Ω volume ∧ LocallyIntegrableOn f Ω volume ∧ ∀ ψ : Fin 2 → 𝓓(Ω, ℝ),
      ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
        (c : ℂ) * planarBilinDot (u x) (testVec ψ x)) =
        ∫ x, planarBilinDot (f x) (testVec ψ x) := by
  rw [isWeakConstNavierEqOn_def, isWeakNavierEqOn_iff]
  exact ⟨fun ⟨hu, _, hf, hint⟩ ↦ ⟨hu, hf, fun ψ ↦ by simpa using hint ψ⟩,
    fun ⟨hu, hf, hint⟩ ↦ ⟨hu, by
      rw [show (fun x ↦ ((c * 1 ^ 2 : ℝ) : ℂ) • u x) = (c : ℂ) • u by funext x; simp]
      exact hu.smul (c : ℂ), hf, fun ψ ↦ by simpa using hint ψ⟩⟩

/-- Homogeneous weak Kupradze–Navier equation `L_{λ,μ} u + ρ ω² u = 0` on `Ω`. -/
def IsWeakKupradzeOn : Prop := IsWeakNavierEqOn lam mu rho omega Ω u 0

lemma isWeakKupradzeOn_def :
    IsWeakKupradzeOn lam mu rho omega Ω u = IsWeakNavierEqOn lam mu rho omega Ω u 0 := rfl

/-- Characterization of `IsWeakKupradzeOn`. -/
lemma isWeakKupradzeOn_iff : IsWeakKupradzeOn lam mu rho omega Ω u ↔
    LocallyIntegrableOn u Ω volume ∧
      LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume ∧
      ∀ ψ : Fin 2 → 𝓓(Ω, ℝ), ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
        ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) = 0 := by
  rw [isWeakKupradzeOn_def, isWeakNavierEqOn_iff]
  exact ⟨fun ⟨hu, hru, _, hint⟩ ↦ ⟨hu, hru, fun ψ ↦ by simpa using hint ψ⟩,
    fun ⟨hu, hru, hint⟩ ↦ ⟨hu, hru, locallyIntegrableOn_zero, fun ψ ↦ by simpa using hint ψ⟩⟩

/-- Componentwise characterization: `IsWeakNavierEqOn` holds iff it holds against all single-slot
test vector fields `singleTestVec k φ` (`k : Fin 2`, `φ : 𝓓(Ω, ℝ)`). -/
theorem isWeakNavierEqOn_iff_single : IsWeakNavierEqOn lam mu rho omega Ω u f ↔
    LocallyIntegrableOn u Ω volume ∧
      LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume ∧
      LocallyIntegrableOn f Ω volume ∧ ∀ (k : Fin 2) (φ : 𝓓(Ω, ℝ)),
        ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec (singleTestVec k φ)) x) +
          ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec (singleTestVec k φ) x)) =
          ∫ x, planarBilinDot (f x) (testVec (singleTestVec k φ) x) := by
  rw [isWeakNavierEqOn_iff]
  refine ⟨fun ⟨hu, hru, hf, h⟩ ↦ ⟨hu, hru, hf, fun k φ ↦ h (singleTestVec k φ)⟩,
    fun ⟨hu, hru, hf, h⟩ ↦ ⟨hu, hru, hf, fun ψ ↦ ?_⟩⟩
  let ψ₀ := singleTestVec 0 (ψ 0); let ψ₁ := singleTestVec 1 (ψ 1)
  have htv : testVec ψ = testVec ψ₀ + testVec ψ₁ := by
    funext x; rw [eq_add_singleTestVec ψ, testVec_add]; rfl
  have hL : ∀ x, lameNavierOp lam mu (testVec ψ) x =
      lameNavierOp lam mu (testVec ψ₀) x + lameNavierOp lam mu (testVec ψ₁) x := fun x ↦ by
    rw [htv]; exact lameNavierOp_add_of_contDiff lam mu ((contDiff_testVec ψ₀).of_le (by simp))
      ((contDiff_testVec ψ₁).of_le (by simp)) x
  have h01 := congrArg₂ (· + ·) (h 0 (ψ 0)) (h 1 (ψ 1))
  rw [← integral_add (integrable_weakLhs lam mu hu hru ψ₀) (integrable_weakLhs lam mu hu hru ψ₁),
    ← integral_add (integrable_planarBilinDot_testVec hf ψ₀)
      (integrable_planarBilinDot_testVec hf ψ₁)] at h01
  refine Eq.trans ?_ (h01.trans ?_)
  · congr 1; funext x
    rw [hL x, htv, Pi.add_apply, planarBilinDot_add_right, planarBilinDot_add_right]; ring
  · congr 1; funext x; rw [htv, Pi.add_apply, planarBilinDot_add_right]
end WeakDefs

section Algebra
variable {lam mu omega c₂ : ℝ} {rho rho' : EuclideanSpace ℝ (Fin 2) → ℝ}
  {Ω Ω' : Opens (EuclideanSpace ℝ (Fin 2))}
  {u u' u₁ u₂ f f' f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
/-- The zero field satisfies the homogeneous weak Navier–Lamé equation. -/
@[simp] theorem isWeakNavierEqOn_zero (lam mu : ℝ) (rho : EuclideanSpace ℝ (Fin 2) → ℝ)
    (omega : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : IsWeakNavierEqOn lam mu rho omega Ω 0 0 :=
  ⟨locallyIntegrableOn_zero, by simpa using locallyIntegrableOn_zero, locallyIntegrableOn_zero,
    fun _ ↦ by simp⟩

/-- Additivity of `IsWeakNavierEqOn`. -/
theorem IsWeakNavierEqOn.add (h₁ : IsWeakNavierEqOn lam mu rho omega Ω u₁ f₁)
    (h₂ : IsWeakNavierEqOn lam mu rho omega Ω u₂ f₂) :
    IsWeakNavierEqOn lam mu rho omega Ω (u₁ + u₂) (f₁ + f₂) := by
  rcases h₁ with ⟨hu₁, hru₁, hf₁, hi₁⟩; rcases h₂ with ⟨hu₂, hru₂, hf₂, hi₂⟩
  refine ⟨hu₁.add hu₂, ?_, hf₁.add hf₂, fun ψ ↦ ?_⟩
  · rw [show (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • (u₁ + u₂) x) =
        (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u₁ x) +
          (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u₂ x) by funext x; exact smul_add _ _ _]
    exact hru₁.add hru₂
  · have h := congrArg₂ (· + ·) (hi₁ ψ) (hi₂ ψ)
    rw [← integral_add (integrable_weakLhs lam mu hu₁ hru₁ ψ)
        (integrable_weakLhs lam mu hu₂ hru₂ ψ),
      ← integral_add (integrable_planarBilinDot_testVec hf₁ ψ)
        (integrable_planarBilinDot_testVec hf₂ ψ)] at h
    refine Eq.trans ?_ (h.trans ?_)
    · congr 1; funext x; simp only [Pi.add_apply, planarBilinDot_add_left]; ring
    · congr 1; funext x; simp only [Pi.add_apply, planarBilinDot_add_left]

/-- Complex scalar homogeneity of `IsWeakNavierEqOn`. -/
theorem IsWeakNavierEqOn.smul (c : ℂ) (h : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    IsWeakNavierEqOn lam mu rho omega Ω (c • u) (c • f) := by
  rcases h with ⟨hu, hru, hf, hi⟩
  refine ⟨hu.smul c, ?_, hf.smul c, fun ψ ↦ ?_⟩
  · rw [show (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • (c • u) x) =
        c • (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) by funext x; exact smul_comm _ c _]
    exact hru.smul c
  · have hm := congrArg (c * ·) (hi ψ); rw [← integral_const_mul, ← integral_const_mul] at hm
    refine Eq.trans ?_ (hm.trans ?_)
    · congr 1; funext x; simp only [Pi.smul_apply, planarBilinDot_smul_left]; ring
    · congr 1; funext x; simp only [Pi.smul_apply, planarBilinDot_smul_left]

/-- Negation of `IsWeakNavierEqOn`. -/
theorem IsWeakNavierEqOn.neg (h : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    IsWeakNavierEqOn lam mu rho omega Ω (-u) (-f) := by simpa only [neg_one_smul] using h.smul (-1)

/-- Subtraction of `IsWeakNavierEqOn`. -/
theorem IsWeakNavierEqOn.sub (h₁ : IsWeakNavierEqOn lam mu rho omega Ω u₁ f₁)
    (h₂ : IsWeakNavierEqOn lam mu rho omega Ω u₂ f₂) :
    IsWeakNavierEqOn lam mu rho omega Ω (u₁ - u₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Localization of `IsWeakNavierEqOn` to any smaller open subset `Ω' ≤ Ω`. -/
theorem IsWeakNavierEqOn.mono (hΩ : Ω' ≤ Ω) (h : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    IsWeakNavierEqOn lam mu rho omega Ω' u f :=
  ⟨h.1.mono_set hΩ, h.2.1.mono_set hΩ, h.2.2.1.mono_set hΩ, fun ψ ↦ h.2.2.2 fun i ↦
    ⟨(ψ i : EuclideanSpace ℝ (Fin 2) → ℝ), (ψ i).contDiff, (ψ i).hasCompactSupport,
      (ψ i).tsupport_subset.trans hΩ⟩⟩

/-- Almost-everywhere congruence on `Ω` for `IsWeakNavierEqOn`. -/
theorem IsWeakNavierEqOn.congr_ae (h : IsWeakNavierEqOn lam mu rho omega Ω u f)
    (hu : u =ᵐ[volume.restrict Ω] u') (hrho : rho =ᵐ[volume.restrict Ω] rho')
    (hf : f =ᵐ[volume.restrict Ω] f') : IsWeakNavierEqOn lam mu rho' omega Ω u' f' := by
  have hru_ae : (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) =ᵐ[volume.restrict Ω]
      (fun x ↦ ((rho' x * omega ^ 2 : ℝ) : ℂ) • u' x) := by
    filter_upwards [hu, hrho] with x hxu hxr using by rw [hxu, hxr]
  refine ⟨h.1.congr hu, h.2.1.congr hru_ae, h.2.2.1.congr hf, fun ψ ↦
    (integral_congr_ae ?_).symm.trans ((h.2.2.2 ψ).trans (integral_congr_ae ?_))⟩
  · filter_upwards [ae_imp_of_ae_restrict hu, ae_imp_of_ae_restrict hrho] with x hxu hxr
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [hxu hxΩ, hxr hxΩ]
    · have hm : x ∉ tsupport (testVec ψ) := fun hm ↦ hxΩ (tsupport_testVec_subset ψ hm)
      simp [image_eq_zero_of_notMem_tsupport hm, lameNavierOp_eq_zero_of_notMem_tsupport lam mu hm]
  · filter_upwards [ae_imp_of_ae_restrict hf] with x hxf
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [hxf hxΩ]
    · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (tsupport_testVec_subset ψ hm)]

/-- Shift the constant zero-order coefficient from `c₂` to `c₁` in `IsWeakConstNavierEqOn`. -/
theorem IsWeakConstNavierEqOn.shift_coeff (c₁ : ℝ) (h : IsWeakConstNavierEqOn lam mu c₂ Ω u f) :
    IsWeakConstNavierEqOn lam mu c₁ Ω u (fun x ↦ f x - ((c₂ - c₁ : ℝ) : ℂ) • u x) := by
  rw [isWeakConstNavierEqOn_iff] at h ⊢; rcases h with ⟨hu, hf, hi⟩
  refine ⟨hu, by
    change LocallyIntegrableOn (f - ((c₂ - c₁ : ℝ) : ℂ) • u) Ω volume; exact hf.sub (hu.smul _),
    fun ψ ↦ ?_⟩
  have h2 : Integrable (fun x ↦ ((c₂ - c₁ : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) volume :=
    (integrable_planarBilinDot_testVec hu ψ).const_mul _
  have h1 : Integrable (fun x ↦ planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
      (c₂ : ℂ) * planarBilinDot (u x) (testVec ψ x)) volume :=
    (integrable_planarBilinDot_lameNavierOp_testVec lam mu hu ψ).add
      ((integrable_planarBilinDot_testVec hu ψ).const_mul _)
  have hsub := congrArg (· - ∫ x, ((c₂ - c₁ : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) (hi ψ)
  rw [← integral_sub h1 h2, ← integral_sub (integrable_planarBilinDot_testVec hf ψ) h2] at hsub
  refine Eq.trans ?_ (hsub.trans ?_)
  · congr 1; funext x; push_cast; ring
  · congr 1; funext x; simp only [planarBilinDot_sub_left, planarBilinDot_smul_left]
end Algebra

/-- Coupled-system shift identity: if `L w + q₁ ω² w = ω² (q₂ - q₁) u₀` and
`L u₀ + q₂ ω² u₀ = 0` weakly on `Ω`, then `w + u₀` satisfies `L (w + u₀) + q₁ ω² (w + u₀) = 0`. -/
theorem isWeakConstNavierEqOn_add_of_coupled (lam mu q₁ q₂ omega : ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    {w u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hw : IsWeakConstNavierEqOn lam mu (q₁ * omega ^ 2) Ω w
      (fun x ↦ ((omega ^ 2 * (q₂ - q₁) : ℝ) : ℂ) • u₀ x))
    (hu₀ : IsWeakConstNavierEqOn lam mu (q₂ * omega ^ 2) Ω u₀ 0) :
    IsWeakConstNavierEqOn lam mu (q₁ * omega ^ 2) Ω (w + u₀) 0 := by
  have hsum := IsWeakNavierEqOn.add hw (hu₀.shift_coeff (q₁ * omega ^ 2))
  rwa [show ((fun x ↦ ((omega ^ 2 * (q₂ - q₁) : ℝ) : ℂ) • u₀ x) +
      fun x ↦ (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) x -
        ((q₂ * omega ^ 2 - q₁ * omega ^ 2 : ℝ) : ℂ) • u₀ x) = 0 by
    funext x; apply euclideanFinTwo_ext <;> (simp; ring)] at hsum

/-! ### Classical–Weak Equivalence Bridges via Betti Integration by Parts -/
section Bridges
variable {lam mu omega : ℝ} {rho : EuclideanSpace ℝ (Fin 2) → ℝ}
  {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
  {u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
private lemma integrable_planarPartial_compact {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (j : Fin 2) :
    Integrable (planarPartial j g) volume := by
  have hc : Continuous (planarPartial j g) :=
    ((ContinuousLinearMap.apply ℝ ℂ (planarBasis j)).contDiff.comp
      (hg.fderiv_right (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1))).continuous
  exact hc.integrable_of_hasCompactSupport (hgs.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun _ hx ↦ by
      by_contra hnx; exact hx (by
        rw [planarPartial_congr_nhds j (notMem_tsupport_iff_eventuallyEq.mp hnx),
          planarPartial_zero])) (isClosed_tsupport g)))

private lemma integral_planarPartial_eq_zero {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgs : HasCompactSupport g) (j : Fin 2) :
    ∫ x, planarPartial j g x = 0 := by
  simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (v := planarBasis j) (f := fun _ ↦ (1 : ℝ)) (f' := fun _ ↦ (0 : ℝ))
    (g := g) (g' := planarPartial j g) (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (by simp) (by simpa using integrable_planarPartial_compact hg hgs j)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hgs)
    (fun x _ ↦ by simpa using (hasFDerivAt_const (1 : ℝ) x).hasLineDerivAt (planarBasis j))
    (fun x _ ↦ (hg.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (planarBasis j))

/-- Symmetry (integration by parts) of `lameNavierOp` against any test vector field `testVec ψ`
for `u` that is `C^2` on `Ω`: `∫ u • L(testVec ψ) = ∫ (L u) • testVec ψ`. -/
theorem integral_planarBilinDot_lameNavierOp_testVec (lam mu : ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (ψ : Fin 2 → 𝓓(Ω, ℝ)) : ∫ x, planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) =
      ∫ x, planarBilinDot (lameNavierOp lam mu u x) (testVec ψ x) := by
  set v := testVec ψ; set B := bettiCurrentBilin lam mu u v
  have hv : ContDiff ℝ 2 v := (contDiff_testVec ψ).of_le (by simp)
  have hcz : ∀ {x}, x ∉ tsupport v → ∀ j, (fun y ↦ B y j) =ᶠ[𝓝 x] 0 := fun {x} hx j ↦ by
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp hx)
    refine eventuallyEq_of_mem (hUopen.mem_nhds hxU) fun y hy ↦ ?_
    have hv0 : v y = 0 := hUsub hy
    have hp := fun a b ↦ planarPartial_eq_zero_of_open_zero hUopen (fun z hz ↦ hUsub hz) hy a b
    simp [B, bettiCurrentBilin_apply, cauchyStress_apply, planarDiv_def, hv0, hp]
  have hcd : ∀ j, ContDiff ℝ 1 (fun y ↦ B y j) := fun j ↦ contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · have hux := hu.contDiffAt (Ω.isOpen.mem_nhds hxΩ)
      exact (ContDiffAt.sum (s := Finset.univ) fun i _ ↦
        ((contDiffAt_cauchyStress lam mu hux i j).mul
          ((hv.contDiffAt.coord i).of_le (by norm_num))).sub (((hux.coord i).of_le
          (by norm_num)).mul (contDiffAt_cauchyStress lam mu hv.contDiffAt i j)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          dsimp only; exact bettiCurrentBilin_apply lam mu u v y j)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hcz (fun hm ↦ hxΩ (tsupport_testVec_subset ψ hm)) j)
  have hsp : ∀ j, HasCompactSupport (fun y ↦ B y j) := fun j ↦
    (hasCompactSupport_testVec ψ).of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun _ hx ↦ by by_contra hnx; exact hx (hcz hnx j).eq_of_nhds) (isClosed_tsupport v))
  have hdiv0 : ∫ x, planarDiv B x = 0 := by
    rw [show planarDiv B = fun x ↦ planarPartial 0 (fun y ↦ B y 0) x +
          planarPartial 1 (fun y ↦ B y 1) x from funext (planarDiv_def B),
      integral_add (integrable_planarPartial_compact (hcd 0) (hsp 0) 0)
        (integrable_planarPartial_compact (hcd 1) (hsp 1) 1),
      integral_planarPartial_eq_zero (hcd 0) (hsp 0) 0,
      integral_planarPartial_eq_zero (hcd 1) (hsp 1) 1, add_zero]
  have hpt : ∀ x, planarDiv B x =
      planarBilinDot (lameNavierOp lam mu u x) (v x) -
        planarBilinDot (u x) (lameNavierOp lam mu v x) := fun x ↦ by
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    · exact planarDiv_bettiCurrentBilin lam mu (hu.contDiffAt (Ω.isOpen.mem_nhds hxΩ)) hv.contDiffAt
    · have hnx : x ∉ tsupport v := fun hm ↦ hxΩ (tsupport_testVec_subset ψ hm)
      rw [planarDiv_def, planarPartial_congr_nhds 0 (hcz hnx 0),
        planarPartial_congr_nhds 1 (hcz hnx 1), planarPartial_zero, planarPartial_zero,
        image_eq_zero_of_notMem_tsupport hnx, lameNavierOp_eq_zero_of_notMem_tsupport lam mu hnx]
      simp
  simp_rw [hpt] at hdiv0
  rw [integral_sub
    (integrable_planarBilinDot_testVec ((continuousOn_lameNavierOp lam mu hu).locallyIntegrableOn
      (μ := volume) Ω.isOpen.measurableSet) ψ)
    (integrable_planarBilinDot_lameNavierOp_testVec lam mu (hu.continuousOn.locallyIntegrableOn
      (μ := volume) Ω.isOpen.measurableSet) ψ), sub_eq_zero] at hdiv0
  exact hdiv0.symm

private lemma integral_weak_ibp (hu : ContDiffOn ℝ 2 u Ω)
    (hru : LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume)
    (ψ : Fin 2 → 𝓓(Ω, ℝ)) :
    ∫ x, (planarBilinDot (u x) (lameNavierOp lam mu (testVec ψ) x) +
        ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec ψ x)) =
      ∫ x, planarBilinDot (lameNavierOp lam mu u x + ((rho x * omega ^ 2 : ℝ) : ℂ) • u x)
        (testVec ψ x) := by
  have huL : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hLu : LocallyIntegrableOn (lameNavierOp lam mu u) Ω volume :=
    (continuousOn_lameNavierOp lam mu hu).locallyIntegrableOn Ω.isOpen.measurableSet
  rw [integral_add (integrable_planarBilinDot_lameNavierOp_testVec lam mu huL ψ)
      (integrable_mass_testVec hru ψ),
    integral_planarBilinDot_lameNavierOp_testVec lam mu hu ψ,
    ← integral_add (integrable_planarBilinDot_testVec hLu ψ) (integrable_mass_testVec hru ψ)]
  congr 1; funext x; rw [planarBilinDot_add_left, planarBilinDot_smul_left]

/-- **Classical-to-weak bridge**: a `C^2` classical solution of `L_{λ,μ} u + ρ ω² u = f` on `Ω`
with locally integrable mass term `(ρ ω²) • u` is a weak solution `IsWeakNavierEqOn`. -/
theorem isWeakNavierEqOn_of_contDiffOn (hu : ContDiffOn ℝ 2 u Ω)
    (hrhou : LocallyIntegrableOn (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) Ω volume)
    (heq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      lameNavierOp lam mu u x + ((rho x * omega ^ 2 : ℝ) : ℂ) • u x = f x) :
    IsWeakNavierEqOn lam mu rho omega Ω u f := by
  have huL : LocallyIntegrableOn u Ω volume :=
    hu.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hLu : LocallyIntegrableOn (lameNavierOp lam mu u) Ω volume :=
    (continuousOn_lameNavierOp lam mu hu).locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨huL, hrhou, (hLu.add hrhou).congr
    ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr (ae_of_all _ fun x hx ↦ heq x hx)), fun ψ ↦ ?_⟩
  rw [integral_weak_ibp hu hrhou ψ]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  · rw [heq x hxΩ]
  · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxΩ (tsupport_testVec_subset ψ hm)]

/-- Almost-everywhere **weak-to-classical bridge**: a `C^2` weak solution of `IsWeakNavierEqOn`
satisfies the classical PDE `L_{λ,μ} u + ρ ω² u = f` almost everywhere on `Ω`. -/
theorem ae_eq_of_isWeakNavierEqOn_of_contDiffOn (hu : ContDiffOn ℝ 2 u Ω)
    (hw : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    ∀ᵐ x ∂volume, x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      lameNavierOp lam mu u x + ((rho x * omega ^ 2 : ℝ) : ℂ) • u x = f x := by
  let r x := lameNavierOp lam mu u x + ((rho x * omega ^ 2 : ℝ) : ℂ) • u x - f x
  have hLu : LocallyIntegrableOn (lameNavierOp lam mu u) Ω volume :=
    (continuousOn_lameNavierOp lam mu hu).locallyIntegrableOn Ω.isOpen.measurableSet
  have hcoord : ∀ k : Fin 2, ∀ᵐ x ∂volume,
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) → r x k = 0 := fun k ↦ by
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((cProj k).locallyIntegrableOn_comp ((hLu.add hw.2.1).sub hw.2.2.1))
      fun g hg hgs hgsub ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgs, hgsub⟩
    have hsub := sub_eq_zero.mpr
      ((integral_weak_ibp hu hw.2.1 (singleTestVec k φ)).symm.trans (hw.2.2.2 (singleTestVec k φ)))
    rw [← integral_sub (integrable_planarBilinDot_testVec (u := fun x ↦ lameNavierOp lam mu u x +
        ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) (hLu.add hw.2.1) (singleTestVec k φ))
      (integrable_planarBilinDot_testVec hw.2.2.1 (singleTestVec k φ))] at hsub
    convert hsub using 1; congr 1; funext x
    fin_cases k <;> simp [r, φ, planarBilinDot_def, singleTestVec_apply, Complex.real_smul] <;> ring
  filter_upwards [hcoord 0, hcoord 1] with x h0 h1 hxΩ
  exact sub_eq_zero.mp (euclideanFinTwo_ext (h0 hxΩ) (h1 hxΩ))

/-- **Weak-to-classical bridge**: a `C^2` weak solution of `IsWeakNavierEqOn` with continuous
density `ρ` and source `f` on `Ω` satisfies `L_{λ,μ} u(x) + ρ(x) ω² u(x) = f(x)` on `Ω`. -/
theorem eq_of_isWeakNavierEqOn_of_contDiffOn (hu : ContDiffOn ℝ 2 u Ω)
    (hrho : ContinuousOn rho Ω) (hf : ContinuousOn f Ω)
    (hw : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))),
      lameNavierOp lam mu u x + ((rho x * omega ^ 2 : ℝ) : ℂ) • u x = f x :=
  Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' Ω.isOpen.measurableSet).mpr
      (ae_eq_of_isWeakNavierEqOn_of_contDiffOn hu hw)) Ω.isOpen
    ((continuousOn_lameNavierOp lam mu hu).add ((Complex.continuous_ofReal.comp_continuousOn
      (hrho.mul continuousOn_const)).smul hu.continuousOn)) hf
end Bridges
end WeakNavierEquations

/-! ### Rigid-Motion Pullback and Equivariance -/
section RigidCovariance
variable (p : EuclideanSpace ℝ (Fin 2))
  (V : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
/-- Real `2 × 2` orthogonal matrix `M_{ij} = (V e_j)_i` of a linear isometry equivalence `V`. -/
noncomputable def orthogMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ V (planarBasis j) i

lemma orthogMatrix_def : orthogMatrix V = Matrix.of fun i j ↦ V (planarBasis j) i := rfl

@[simp, grind =] lemma orthogMatrix_apply (i j : Fin 2) :
    orthogMatrix V i j = V (planarBasis j) i := rfl

private lemma real_eq_sum_planarBasis (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • planarBasis 0 + x 1 • planarBasis 1 := euclideanRealFinTwo_ext (by simp) (by simp)

/-- Action of `V` in coordinates: `(V x) i = ∑ j, V (planarBasis j) i * x j`. -/
lemma linearIsometryEquiv_apply_eq_sum (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    V x i = ∑ j : Fin 2, V (planarBasis j) i * x j := by
  conv_lhs => rw [real_eq_sum_planarBasis x]
  simp [Fin.sum_univ_two, mul_comm]

@[simp, grind =] lemma linearIsometryEquiv_symm_basis_apply (i j : Fin 2) :
    V.symm (planarBasis j) i = V (planarBasis i) j := by
  have h1 : ⟪V.symm (planarBasis j), planarBasis i⟫_ℝ = V.symm (planarBasis j) i := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> simp
  have h2 : ⟪planarBasis j, V (planarBasis i)⟫_ℝ = V (planarBasis i) j := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp
  have h3 := V.inner_map_map (V.symm (planarBasis j)) (planarBasis i)
  rw [V.apply_symm_apply] at h3; rw [← h1, ← h3, h2]

@[simp, grind =] lemma orthogMatrix_symm : orthogMatrix V.symm = (orthogMatrix V).transpose := by
  ext i j; simp

@[simp, grind =] lemma transpose_mul_orthogMatrix :
    (orthogMatrix V).transpose * orthogMatrix V = 1 := by
  ext i j; have h := V.inner_map_map (planarBasis i) (planarBasis j)
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hr : ⟪planarBasis i, planarBasis j⟫_ℝ = if i = j then 1 else 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  rw [hr, PiLp.inner_apply] at h; simpa [Matrix.transpose_apply, mul_comm] using h

@[simp, grind =] lemma orthogMatrix_mul_transpose :
    orthogMatrix V * (orthogMatrix V).transpose = 1 := by
  simpa using transpose_mul_orthogMatrix V.symm

private lemma map_ofReal_mul_one {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : A * B = 1) :
    A.map Complex.ofReal * B.map Complex.ofReal = 1 := by
  ext i j; have hij := congr_arg Complex.ofReal (congr_fun (congr_fun h i) j)
  rw [Matrix.mul_apply, Matrix.one_apply] at hij ⊢
  simpa [Fin.sum_univ_two, apply_ite Complex.ofReal] using hij

private lemma sum_orthog_row_mul (i k : Fin 2) :
    ∑ j : Fin 2, (V (planarBasis j) i : ℂ) * (V (planarBasis j) k : ℂ) =
      if i = k then 1 else 0 := by
  have h := congr_fun (congr_fun (map_ofReal_mul_one (orthogMatrix_mul_transpose V)) i) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h; simpa using h

/-- Complexification of `V ∈ O(2)` to `EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def complexifyOrthog :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun z := planarVecMk (∑ j : Fin 2, (V (planarBasis j) 0 : ℂ) * z j)
    (∑ j : Fin 2, (V (planarBasis j) 1 : ℂ) * z j)
  map_add' _ _ := by apply euclideanFinTwo_ext <;> simp [Fin.sum_univ_two, mul_add] <;> ring
  map_smul' _ _ := by apply euclideanFinTwo_ext <;> simp [Fin.sum_univ_two] <;> ring

@[simp, grind =] lemma complexifyOrthog_apply (z : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    complexifyOrthog V z i = ∑ j : Fin 2, (V (planarBasis j) i : ℂ) * z j := by fin_cases i <;> rfl

@[simp, grind =] lemma complexifyOrthog_symm (z : EuclideanSpace ℂ (Fin 2)) :
    complexifyOrthog V (complexifyOrthog V.symm z) = z := by
  have h0 := sum_orthog_row_mul V 0 0; have h01 := sum_orthog_row_mul V 0 1
  have h10 := sum_orthog_row_mul V 1 0; have h1 := sum_orthog_row_mul V 1 1
  simp only [Fin.sum_univ_two, ↓reduceIte,
    (by decide : ¬((0 : Fin 2) = 1)), (by decide : ¬((1 : Fin 2) = 0))] at h0 h01 h10 h1
  apply euclideanFinTwo_ext <;>
    simp only [complexifyOrthog_apply, linearIsometryEquiv_symm_basis_apply, Fin.sum_univ_two]
  · linear_combination z 0 * h0 + z 1 * h01
  · linear_combination z 0 * h10 + z 1 * h1

@[simp, grind =] lemma complexifyOrthog_symm_apply (z : EuclideanSpace ℂ (Fin 2)) :
    complexifyOrthog V.symm (complexifyOrthog V z) = z := by
  simpa using complexifyOrthog_symm V.symm z

@[simp, grind =] lemma complexifyOrthog_realToComplexVec (x : EuclideanSpace ℝ (Fin 2)) :
    complexifyOrthog V (realToComplexVec x) = realToComplexVec (V x) := by
  apply euclideanFinTwo_ext <;>
    (rw [complexifyOrthog_apply, realToComplexVec_apply, linearIsometryEquiv_apply_eq_sum];
     simp [Fin.sum_univ_two])

/-- Adjoint identity for `planarBilinDot` under `complexifyOrthog`. -/
lemma planarBilinDot_complexifyOrthog_left (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot (complexifyOrthog V w) z = planarBilinDot w (complexifyOrthog V.symm z) := by
  simp only [planarBilinDot_def, complexifyOrthog_apply, linearIsometryEquiv_symm_basis_apply,
    Fin.sum_univ_two]; ring

/-- `complexifyOrthog V` preserves the complex-bilinear dot pairing `planarBilinDot`. -/
@[simp, grind =] theorem planarBilinDot_complexifyOrthog (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot (complexifyOrthog V w) (complexifyOrthog V z) = planarBilinDot w z := by
  rw [planarBilinDot_complexifyOrthog_left, complexifyOrthog_symm_apply]

private noncomputable def complexifyOrthogCLM :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  ((complexifyOrthog V).restrictScalars ℝ).toContinuousLinearMap

/-- Open-set preimage under the rigid motion `y ↦ p + V y`. -/
def rigidPreimage (Ω : Opens (EuclideanSpace ℝ (Fin 2))) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(fun y ↦ p + V y) ⁻¹' (Ω : Set (EuclideanSpace ℝ (Fin 2))),
    Ω.isOpen.preimage (continuous_const.add V.continuous)⟩

@[simp, grind =] lemma mem_rigidPreimage (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) : y ∈ rigidPreimage p V Ω ↔ p + V y ∈ Ω := Iff.rfl

@[simp, grind =] lemma rigidPreimage_symm (Ω : Opens (EuclideanSpace ℝ (Fin 2))) :
    rigidPreimage (-V.symm p) V.symm (rigidPreimage p V Ω) = Ω := by ext x; simp [map_add, map_neg]

section PullbackOps
variable (u u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
/-- Rigid-motion pullback `(p, V)^* u (y) = V⁻¹ (u (p + V y))` of a complex displacement field. -/
noncomputable def rigidPullback (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  complexifyOrthog V.symm (u (p + V y))

lemma rigidPullback_def (y : EuclideanSpace ℝ (Fin 2)) :
    rigidPullback p V u y = complexifyOrthog V.symm (u (p + V y)) := rfl

@[simp, grind =] lemma rigidPullback_zero : rigidPullback p V 0 = 0 := by
  funext y; simp [rigidPullback_def]

@[simp, grind =] lemma rigidPullback_add :
    rigidPullback p V (u₁ + u₂) = rigidPullback p V u₁ + rigidPullback p V u₂ := by
  funext y; simp [rigidPullback_def]

@[simp, grind =] lemma rigidPullback_sub :
    rigidPullback p V (u₁ - u₂) = rigidPullback p V u₁ - rigidPullback p V u₂ := by
  funext y; simp [rigidPullback_def]

@[simp, grind =] lemma rigidPullback_neg : rigidPullback p V (-u) = -rigidPullback p V u := by
  funext y; simp [rigidPullback_def]

/-- Inverse pullback cancellation `rigidPullback (-V.symm p) V.symm (rigidPullback p V u) = u`. -/
@[simp, grind =] theorem rigidPullback_symm :
    rigidPullback (-V.symm p) V.symm (rigidPullback p V u) = u := by
  funext x; simp only [rigidPullback_def, map_add, map_neg, LinearIsometryEquiv.apply_symm_apply,
    add_neg_cancel_left, LinearIsometryEquiv.symm_symm, complexifyOrthog_symm]
end PullbackOps
@[simp, grind =] lemma rigidPullback_smul (c : ℂ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    rigidPullback p V (c • u) = c • rigidPullback p V u := by funext y; simp [rigidPullback_def]

/-- Rigid motions preserve Lebesgue measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_rigidMap : MeasurePreserving (fun y ↦ p + V y) volume volume :=
  (measurePreserving_add_left volume p).comp V.measurePreserving

section RegularityAndOps
variable {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
  {s : Set (EuclideanSpace ℝ (Fin 2))} {y : EuclideanSpace ℝ (Fin 2)}
/-- Preservation of `ContDiffAt` under `rigidPullback`. -/
theorem _root_.ContDiffAt.rigidPullback {n : ℕ∞ω} (hu : ContDiffAt ℝ n u (p + V y)) :
    ContDiffAt ℝ n (rigidPullback p V u) y :=
  (complexifyOrthogCLM V.symm).contDiff.contDiffAt.comp y
    (hu.comp y (contDiffAt_const.add V.toContinuousLinearMap.contDiff.contDiffAt))

/-- Preservation of `ContDiffOn` under `rigidPullback`. -/
theorem _root_.ContDiffOn.rigidPullback {n : ℕ∞ω} (hu : ContDiffOn ℝ n u s) :
    ContDiffOn ℝ n (rigidPullback p V u) ((fun y ↦ p + V y) ⁻¹' s) :=
  (complexifyOrthogCLM V.symm).contDiff.comp_contDiffOn
    (hu.comp (contDiff_const.add V.toContinuousLinearMap.contDiff).contDiffOn fun _ hy ↦ hy)

/-- Preservation of `AnalyticAt` under `rigidPullback`. -/
theorem _root_.AnalyticAt.rigidPullback (hu : AnalyticAt ℝ u (p + V y)) :
    AnalyticAt ℝ (rigidPullback p V u) y :=
  AnalyticAt.comp (g := complexifyOrthogCLM V.symm) (f := fun z ↦ u (p + V z))
    ((complexifyOrthogCLM V.symm).analyticAt (u (p + V y)))
    (AnalyticAt.comp (g := u) (f := fun z ↦ p + V z) hu
      (analyticAt_const.add (V.toContinuousLinearMap.analyticAt y)))

/-- Preservation of `AnalyticOnNhd` under `rigidPullback`. -/
theorem _root_.AnalyticOnNhd.rigidPullback (hu : AnalyticOnNhd ℝ u s) :
    AnalyticOnNhd ℝ (rigidPullback p V u) ((fun y ↦ p + V y) ⁻¹' s) :=
  fun y hy ↦ (hu (p + V y) hy).rigidPullback p V

/-- Preservation of `ContinuousOn` under `rigidPullback`. -/
theorem _root_.ContinuousOn.rigidPullback (hu : ContinuousOn u s) :
    ContinuousOn (rigidPullback p V u) ((fun y ↦ p + V y) ⁻¹' s) :=
  (complexifyOrthogCLM V.symm).continuous.comp_continuousOn
    (hu.comp (continuous_const.add V.continuous).continuousOn fun _ hy ↦ hy)

/-- Preservation of `LocallyIntegrableOn` under `rigidPullback`. -/
theorem _root_.MeasureTheory.LocallyIntegrableOn.rigidPullback
    (hu : LocallyIntegrableOn u s volume) :
    LocallyIntegrableOn (rigidPullback p V u) ((fun y ↦ p + V y) ⁻¹' s) volume := by
  let e := V.toHomeomorph.trans (Homeomorph.addLeft p)
  have hcomp : LocallyIntegrableOn (u ∘ e) (e ⁻¹' s) volume := fun y hy ↦ by
    obtain ⟨t, ht, hut⟩ := hu (e y) hy
    exact ⟨e ⁻¹' t, e.continuous.continuousWithinAt.preimage_mem_nhdsWithin'
      (by simpa [MapsTo] using ht), ((measurePreserving_rigidMap p V).integrableOn_comp_preimage
        e.toMeasurableEquiv.measurableEmbedding).mpr hut⟩
  exact (complexifyOrthogCLM V.symm).locallyIntegrableOn_comp hcomp

/-- `rigidPullback` preserves and reflects `LocallyIntegrableOn`. -/
theorem locallyIntegrableOn_rigidPullback_iff :
    LocallyIntegrableOn (rigidPullback p V u) ((fun y ↦ p + V y) ⁻¹' s) volume ↔
      LocallyIntegrableOn u s volume := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rigidPullback p V⟩
  have h' := h.rigidPullback (-V.symm p) V.symm
  rwa [rigidPullback_symm, show (fun x ↦ -V.symm p + V.symm x) ⁻¹' ((fun y ↦ p + V y) ⁻¹' s) = s by
    ext x; simp [map_add, map_neg]] at h'

/-! ### Equivariance of Differential Operators under Rigid Motions -/
private lemma planarPartial_comp_rigid {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : DifferentiableAt ℝ g (p + V y)) (j : Fin 2) :
    planarPartial j (fun z ↦ g (p + V z)) y =
      ∑ l : Fin 2, (V (planarBasis j) l : ℂ) * planarPartial l g (p + V y) := by
  have hcomp := hg.hasFDerivAt.comp y (V.toContinuousLinearMap.hasFDerivAt.const_add p)
  change planarPartial j (g ∘ fun x ↦ p + V.toContinuousLinearMap x) y = _
  rw [hcomp.planarPartial j, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ g (p + V y)) (V (planarBasis j)) = _
  conv_lhs => rw [real_eq_sum_planarBasis (V (planarBasis j))]
  simp only [map_add, map_smul, Complex.real_smul, Fin.sum_univ_two, planarPartial_def]

/-- Displacement Jacobian equivariance: `D((p, V)^* u)(y) = M(V)ᵀ * Du(p + V y) * M(V)`. -/
theorem dispJacobian_rigidPullback (hu : DifferentiableAt ℝ u (p + V y)) :
    dispJacobian (rigidPullback p V u) y =
      ((orthogMatrix V).map Complex.ofReal).transpose * dispJacobian u (p + V y) *
        (orthogMatrix V).map Complex.ofReal := by
  have hud : ∀ b, DifferentiableAt ℝ (fun z ↦ u (p + V z) b) y := fun b ↦
    (hu.coord b).comp y ((differentiableAt_const p).add V.toContinuousLinearMap.differentiableAt)
  ext a k; rw [dispJacobian_apply, show (fun z ↦ rigidPullback p V u z a) = fun z ↦
      ∑ b : Fin 2, (V (planarBasis a) b : ℂ) * u (p + V z) b by
    funext z; simp [rigidPullback_def, complexifyOrthog_apply],
    planarPartial_sum Finset.univ k (fun b _ ↦ (hud b).const_mul _)]
  simp only [planarPartial_const_mul, planarPartial_comp_rigid p V (hu.coord _) k,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, orthogMatrix_apply,
    dispJacobian_apply, Fin.sum_univ_two]; ring

/-- Planar divergence is invariant under rigid motions: `div ((p, V)^* u)(y) = div u (p + V y)`. -/
theorem planarDiv_rigidPullback (hu : DifferentiableAt ℝ u (p + V y)) :
    planarDiv (rigidPullback p V u) y = planarDiv u (p + V y) := by
  rw [← planarDiv_eq_trace_dispJacobian, ← planarDiv_eq_trace_dispJacobian,
    dispJacobian_rigidPullback p V hu, Matrix.trace_mul_cycle,
    show (orthogMatrix V).map Complex.ofReal * ((orthogMatrix V).map Complex.ofReal).transpose = 1
      from map_ofReal_mul_one (orthogMatrix_mul_transpose V), Matrix.one_mul]

/-- Cauchy stress equivariance: `σ_{λ,μ}((p, V)^* u)(y) = M(V)ᵀ * σ_{λ,μ}(u)(p + V y) * M(V)`. -/
theorem cauchyStress_rigidPullback (lam mu : ℝ) (hu : DifferentiableAt ℝ u (p + V y)) :
    cauchyStress lam mu (rigidPullback p V u) y =
      ((orthogMatrix V).map Complex.ofReal).transpose * cauchyStress lam mu u (p + V y) *
        (orthogMatrix V).map Complex.ofReal := by
  set M := (orthogMatrix V).map Complex.ofReal
  have hMM : M.transpose * M = 1 := map_ofReal_mul_one (transpose_mul_orthogMatrix V)
  have hsym : symPart (M.transpose * dispJacobian u (p + V y) * M) =
      M.transpose * symPart (dispJacobian u (p + V y)) * M := by
    rw [symPart_def, symPart_def, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [cauchyStress_eq_div_add_strain, cauchyStress_eq_div_add_strain,
    planarDiv_rigidPullback p V hu, strainTensor_def, strainTensor_def,
    dispJacobian_rigidPullback p V hu, hsym]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hMM]

/-- Conormal traction equivariance: `T_{λ,μ}((p, V)^* u, ν)(y) = V⁻¹ (T_{λ,μ}(u, V ν)(p + V y))`. -/
theorem conormalTraction_rigidPullback (lam mu : ℝ) (nu : EuclideanSpace ℝ (Fin 2))
    (hu : DifferentiableAt ℝ u (p + V y)) :
    conormalTraction lam mu (rigidPullback p V u) nu y =
      complexifyOrthog V.symm (conormalTraction lam mu u (V nu) (p + V y)) := by
  have hv0 := linearIsometryEquiv_apply_eq_sum V nu 0
  have hv1 := linearIsometryEquiv_apply_eq_sum V nu 1
  apply euclideanFinTwo_ext <;>
    (simp only [conormalTraction_apply, cauchyStress_rigidPullback p V lam mu hu,
      complexifyOrthog_apply, linearIsometryEquiv_symm_basis_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.map_apply, orthogMatrix_apply, Fin.sum_univ_two, hv0, hv1,
      Complex.ofReal_add, Complex.ofReal_mul]; ring)

/-- Lamé–Navier operator equivariance under rigid motions:
`L_{λ,μ} ((p, V)^* u) (y) = (p, V)^* (L_{λ,μ} u) (y)` when `u` is `C^2` at `p + V y`. -/
theorem lameNavierOp_rigidPullback (lam mu : ℝ) (hu : ContDiffAt ℝ 2 u (p + V y)) :
    lameNavierOp lam mu (rigidPullback p V u) y = rigidPullback p V (lameNavierOp lam mu u) y := by
  have h1_ev : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (p + V z) :=
    ((continuous_const.add V.continuous).continuousAt.eventually
      (hu.eventually (by simp : (2 : ℕ∞ω) ≠ ∞))).mono fun _ hz ↦
        (hz.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hsd := fun a b ↦ (contDiffAt_cauchyStress lam mu hu a b).differentiableAt one_ne_zero
  have hcoord : ∀ i : Fin 2, lameNavierOp lam mu (rigidPullback p V u) y i =
      rigidPullback p V (lameNavierOp lam mu u) y i := fun i ↦ by
    rw [← sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu (hu.rigidPullback p V) i]
    set S := fun l a b ↦ planarPartial l (fun w ↦ cauchyStress lam mu u w a b) (p + V y)
    have hterm : ∀ j, planarPartial j (fun z ↦ cauchyStress lam mu (rigidPullback p V u) z i j) y =
        ∑ a : Fin 2, ∑ b : Fin 2, (V (planarBasis i) a : ℂ) * (V (planarBasis j) b : ℂ) *
          ∑ l : Fin 2, (V (planarBasis j) l : ℂ) * S l a b := fun j ↦ by
      have hev : (fun z ↦ cauchyStress lam mu (rigidPullback p V u) z i j) =ᶠ[𝓝 y]
          fun z ↦ ∑ a : Fin 2, ∑ b : Fin 2, ((V (planarBasis i) a : ℂ) *
            (V (planarBasis j) b : ℂ)) * cauchyStress lam mu u (p + V z) a b :=
        h1_ev.mono fun z hz ↦ by
          dsimp only; rw [cauchyStress_rigidPullback p V lam mu hz]
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, orthogMatrix_apply,
            Fin.sum_univ_two]; ring
      have hds : ∀ a b, DifferentiableAt ℝ (fun z ↦ cauchyStress lam mu u (p + V z) a b) y :=
        fun a b ↦ (hsd a b).comp y
          ((differentiableAt_const p).add V.toContinuousLinearMap.differentiableAt)
      rw [planarPartial_congr_nhds j hev, planarPartial_sum Finset.univ j fun a _ ↦
        DifferentiableAt.fun_sum fun b _ ↦ (hds a b).const_mul _]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [planarPartial_sum Finset.univ j fun b _ ↦ (hds a b).const_mul _]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [planarPartial_const_mul, planarPartial_comp_rigid p V (hsd a b) j]
    simp_rw [hterm]
    calc ∑ j : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, (V (planarBasis i) a : ℂ) *
            (V (planarBasis j) b : ℂ) * ∑ l : Fin 2, (V (planarBasis j) l : ℂ) * S l a b
        = ∑ a : Fin 2, (V (planarBasis i) a : ℂ) * ∑ b : Fin 2, ∑ l : Fin 2,
            (∑ j : Fin 2, (V (planarBasis j) l : ℂ) * (V (planarBasis j) b : ℂ)) * S l a b := by
          simp only [Fin.sum_univ_two]; ring
      _ = ∑ a : Fin 2, (V (planarBasis i) a : ℂ) * ∑ b : Fin 2, S b a b :=
          Finset.sum_congr rfl fun a _ ↦ congrArg _ (Finset.sum_congr rfl fun b _ ↦ by
            simp_rw [sum_orthog_row_mul V]; simp)
      _ = rigidPullback p V (lameNavierOp lam mu u) y i := by
          rw [rigidPullback_def, complexifyOrthog_apply]; exact Finset.sum_congr rfl fun a _ ↦ by
            rw [linearIsometryEquiv_symm_basis_apply,
              sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu hu a]
  exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)

/-- Time-harmonic Kupradze–Navier operator equivariance under rigid motions. -/
theorem kupradzeNavierOp_rigidPullback (lam mu rho omega : ℝ) (hu : ContDiffAt ℝ 2 u (p + V y)) :
    kupradzeNavierOp lam mu rho omega (rigidPullback p V u) y =
      rigidPullback p V (kupradzeNavierOp lam mu rho omega u) y := by
  rw [kupradzeNavierOp_def, lameNavierOp_rigidPullback p V lam mu hu, rigidPullback_def,
    rigidPullback_def, rigidPullback_def, kupradzeNavierOp_def, map_add, map_smul]
end RegularityAndOps

/-- Pushforward of a real scalar test function `φ : 𝓓(rigidPreimage p V Ω, ℝ)` along `(p, V)`. -/
noncomputable def rigidPushforwardScalarTest {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (φ : 𝓓(rigidPreimage p V Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  let h := (V.toHomeomorph.trans (Homeomorph.addLeft p)).symm
  ⟨fun x ↦ φ (h x),
    φ.contDiff.comp (V.symm.toContinuousLinearMap.contDiff.comp (contDiff_const.add contDiff_id)),
    φ.hasCompactSupport.comp_homeomorph h, fun x hx ↦ by
      have hx' : h x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        change x ∈ tsupport ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) ∘ h) at hx
        rwa [tsupport_comp_eq_preimage (φ : EuclideanSpace ℝ (Fin 2) → ℝ) h] at hx
      have hmem : p + V (h x) ∈ Ω := φ.tsupport_subset hx'
      rwa [show p + V (h x) = x by change p + V (V.symm (-p + x)) = x; simp] at hmem⟩

/-- Pushforward of a real test function pair along `(p, V)` to `Fin 2 → 𝓓(Ω, ℝ)`. -/
noncomputable def rigidPushforwardTest {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ : Fin 2 → 𝓓(rigidPreimage p V Ω, ℝ)) : Fin 2 → 𝓓(Ω, ℝ) := fun i ↦
  V (planarBasis 0) i • rigidPushforwardScalarTest p V (ψ 0) +
    V (planarBasis 1) i • rigidPushforwardScalarTest p V (ψ 1)

private lemma rigidPullback_testVec_push {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ψ : Fin 2 → 𝓓(rigidPreimage p V Ω, ℝ)) :
    rigidPullback p V (testVec (rigidPushforwardTest p V ψ)) = testVec ψ := by
  funext y; rw [rigidPullback_def]
  have hinv : V.symm ((Homeomorph.addLeft p).symm (p + V y)) = y := by
    change V.symm (-p + (p + V y)) = y; simp
  have hval : testVec (rigidPushforwardTest p V ψ) (p + V y) =
      complexifyOrthog V (testVec ψ y) := by
    apply euclideanFinTwo_ext <;> simp [rigidPushforwardTest, rigidPushforwardScalarTest, hinv,
      complexifyOrthog_apply, Fin.sum_univ_two]
  rw [hval, complexifyOrthog_symm_apply]

private lemma isWeakNavierEqOn_rigidPullback_of {lam mu omega : ℝ}
    {rho : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (h : IsWeakNavierEqOn lam mu rho omega Ω u f) :
    IsWeakNavierEqOn lam mu (fun y ↦ rho (p + V y)) omega (rigidPreimage p V Ω)
      (rigidPullback p V u) (rigidPullback p V f) := by
  refine ⟨h.1.rigidPullback p V, ?_, h.2.2.1.rigidPullback p V, fun ψ ↦ ?_⟩
  · rw [show (fun y ↦ ((rho (p + V y) * omega ^ 2 : ℝ) : ℂ) • rigidPullback p V u y) =
        rigidPullback p V (fun x ↦ ((rho x * omega ^ 2 : ℝ) : ℂ) • u x) by
      funext y; simp [rigidPullback_def]]; exact h.2.1.rigidPullback p V
  · let χ := rigidPushforwardTest p V ψ
    have htv : ∀ y, testVec ψ y = complexifyOrthog V.symm (testVec χ (p + V y)) := fun y ↦ by
      rw [← rigidPullback_testVec_push p V ψ]; rfl
    have hL : ∀ y, lameNavierOp lam mu (testVec ψ) y =
        complexifyOrthog V.symm (lameNavierOp lam mu (testVec χ) (p + V y)) := fun y ↦ by
      rw [← rigidPullback_testVec_push p V ψ]
      exact lameNavierOp_rigidPullback p V lam mu ((contDiff_testVec χ).of_le (by simp)).contDiffAt
    let gL x := planarBilinDot (u x) (lameNavierOp lam mu (testVec χ) x) +
      ((rho x * omega ^ 2 : ℝ) : ℂ) * planarBilinDot (u x) (testVec χ x)
    let gR x := planarBilinDot (f x) (testVec χ x)
    let e := (V.toHomeomorph.trans (Homeomorph.addLeft p)).toMeasurableEquiv
    have hmp : MeasurePreserving e volume volume := measurePreserving_rigidMap p V
    have hχ : ∫ y, gL (e y) = ∫ y, gR (e y) := by
      rw [hmp.integral_comp', hmp.integral_comp']; exact h.2.2.2 χ
    refine Eq.trans ?_ (hχ.trans ?_)
    · congr 1; funext y; change _ = gL (p + V y)
      simp only [gL, hL y, htv y, rigidPullback_def, planarBilinDot_complexifyOrthog]
    · congr 1; funext y; change gR (p + V y) = _
      simp only [gR, htv y, rigidPullback_def, planarBilinDot_complexifyOrthog]

/-- Full Euclidean rigid-motion equivariance of `IsWeakNavierEqOn`. -/
theorem isWeakNavierEqOn_rigidPullback_iff (lam mu : ℝ) (rho : EuclideanSpace ℝ (Fin 2) → ℝ)
    (omega : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsWeakNavierEqOn lam mu (fun y ↦ rho (p + V y)) omega (rigidPreimage p V Ω)
      (rigidPullback p V u) (rigidPullback p V f) ↔ IsWeakNavierEqOn lam mu rho omega Ω u f := by
  refine ⟨fun h ↦ ?_, isWeakNavierEqOn_rigidPullback_of p V⟩
  have h' := isWeakNavierEqOn_rigidPullback_of (-V.symm p) V.symm h
  rwa [rigidPreimage_symm, rigidPullback_symm, rigidPullback_symm,
    show (fun y ↦ rho (p + V (-V.symm p + V.symm y))) = rho by
      funext y; simp [map_add, map_neg]] at h'
end RigidCovariance

/-! ### Reflection Symbol Diagonalization -/
section ReflectionDiagonalization
variable (xi : EuclideanSpace ℝ (Fin 2))
/-- Symmetric `2 × 2` reflection matrix `R(ξ) = [[-ξ₁, ξ₀], [ξ₀, ξ₁]]` satisfying
`R(ξ)² = ‖ξ‖² • 1` and diagonalizing `kelvinChristoffelSymbol`. -/
def reflectionSymbolMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -xi 1 | 0, 1 => xi 0 | 1, 0 => xi 0 | 1, 1 => xi 1

lemma reflectionSymbolMatrix_def : reflectionSymbolMatrix xi = Matrix.of fun i j ↦
    match i, j with | 0, 0 => -xi 1 | 0, 1 => xi 0 | 1, 0 => xi 0 | 1, 1 => xi 1 := rfl

@[simp, grind =] lemma reflectionSymbolMatrix_zero_zero :
    reflectionSymbolMatrix xi 0 0 = -xi 1 := rfl

@[simp, grind =] lemma reflectionSymbolMatrix_zero_one : reflectionSymbolMatrix xi 0 1 = xi 0 := rfl

@[simp, grind =] lemma reflectionSymbolMatrix_one_zero : reflectionSymbolMatrix xi 1 0 = xi 0 := rfl

@[simp, grind =] lemma reflectionSymbolMatrix_one_one : reflectionSymbolMatrix xi 1 1 = xi 1 := rfl

@[simp] lemma isSymm_reflectionSymbolMatrix : (reflectionSymbolMatrix xi).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma norm_sq_finTwo : ‖xi‖ ^ 2 = xi 0 ^ 2 + xi 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Scaled involution identity `R(ξ) * R(ξ) = ‖ξ‖² • 1`. -/
theorem reflectionSymbolMatrix_sq : reflectionSymbolMatrix xi * reflectionSymbolMatrix xi =
    (‖xi‖ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [norm_sq_finTwo] <;> ring
end ReflectionDiagonalization
/-- Exact diagonalization of `kelvinChristoffelSymbol` by `reflectionSymbolMatrix`:
`A_{λ,μ}(ξ) = R(ξ) * diag(μ, λ + 2 μ) * R(ξ)`. -/
theorem kelvinChristoffelSymbol_eq_reflection_mul_diag (lam mu : ℝ)
    (xi : EuclideanSpace ℝ (Fin 2)) :
    kelvinChristoffelSymbol lam mu xi =
      reflectionSymbolMatrix xi * Matrix.diagonal ![mu, lam + 2 * mu] *
        reflectionSymbolMatrix xi := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, kelvinChristoffelSymbol_apply, norm_sq_finTwo] <;>
    ring

/-! ### Non-Vacuity Witnesses -/
section NonVacuityWitnesses
/-- Positive non-vacuity witness: unit-direction monochromatic longitudinal plane waves solve
`IsWeakKupradzeOn lam mu (fun _ ↦ 1) omega ⊤` when `0 < λ + 2 μ`. -/
theorem isWeakKupradzeOn_longitudinalPlaneWave {lam mu : ℝ} (omega : ℝ)
    {d : EuclideanSpace ℝ (Fin 2)} (hp : 0 < lam + 2 * mu) (hd : ‖d‖ = 1) :
    IsWeakKupradzeOn lam mu (fun _ ↦ 1) omega ⊤ (longitudinalPlaneWave lam mu 1 omega d) := by
  rw [isWeakKupradzeOn_def]
  have hcd : ContDiff ℝ 2 (longitudinalPlaneWave lam mu 1 omega d) :=
    (contDiff_longitudinalPlaneWave lam mu 1 omega d).of_le (by simp)
  refine isWeakNavierEqOn_of_contDiffOn hcd.contDiffOn
    ((hcd.continuous.locallyIntegrable.locallyIntegrableOn _).smul
      (((1 : ℝ) * omega ^ 2 : ℝ) : ℂ)) fun x _ ↦ by
      simpa [kupradzeNavierOp_def] using
        kupradzeNavierOp_longitudinalPlaneWave omega (by norm_num : (0 : ℝ) ≤ 1) hp hd x

/-- Negative non-vacuity witness: a nonzero constant displacement field fails
`IsWeakKupradzeOn lam mu (fun _ ↦ 1) omega Ω` whenever `ω ≠ 0` and `Ω` is nonempty. -/
theorem not_isWeakKupradzeOn_const {lam mu omega : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℂ (Fin 2)}
    (homega : omega ≠ 0) (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (hv : v ≠ 0) :
    ¬ IsWeakKupradzeOn lam mu (fun _ ↦ 1) omega Ω (fun _ ↦ v) := by
  intro hw; obtain ⟨x, hx⟩ := hΩ
  have hcl := eq_of_isWeakNavierEqOn_of_contDiffOn contDiff_const.contDiffOn continuousOn_const
    continuousOn_const hw x hx
  rw [lameNavierOp_const, zero_add] at hcl
  exact hv ((smul_eq_zero.mp hcl).resolve_left
    (Complex.ofReal_ne_zero.mpr (by simpa using pow_ne_zero 2 homega)))
end NonVacuityWitnesses

end Elasticity

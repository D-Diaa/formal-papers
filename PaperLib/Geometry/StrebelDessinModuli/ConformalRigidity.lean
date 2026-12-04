module

public import PaperLib.Geometry.StrebelDessinModuli.SphereCriticalGraph

import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Geometry.Manifold.Complex.Analytic

/-!
# Conformal Rigidity of Critical Metric Ribbon Graphs

Establishes two rigidity theorems for Strebel quadratic differentials and their critical metric
ribbon graphs:

1. **Sphere automorphism classification (`biholomorph_onePoint_is_mobius`)**: every biholomorphism
   `e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ` is a Möbius transformation
   `mobiusDiffeomorph g` for some `g : GL (Fin 2) ℂ`.
2. **General conformal gluing rigidity (`isoToDiffeomorph`, `pullback_isoToDiffeomorph`)**: on any
   two compact connected Hausdorff Riemann surfaces `X₁, X₂` with Strebel differentials `q₁, q₂`
   (`≥ 3` poles) and critical atlases `A₁, A₂` on marked finite vertex sets `V₁, V₂`, every metric
   ribbon graph isomorphism `φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph` induces a unique
   biholomorphism `e : X₁ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂` satisfying `q₂.pullback e = q₁` and
   respecting the vertex, pole, and dart-trajectory correspondences.
3. **Conjunct (C2) (`sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv`)**: two Strebel
   differentials on `OnePoint ℂ` (`≥ 3` poles) have metric-isomorphic critical ribbon graphs if
   and only if they are Möbius-equivalent.

## Main declarations

* `TauCeti.RiemannSurface.biholomorph_onePoint_is_mobius`.
* `TauCeti.RiemannSurface.CriticalAtlas.isoToDiffeomorph`,
  `TauCeti.RiemannSurface.CriticalAtlas.pullback_isoToDiffeomorph`,
  `TauCeti.RiemannSurface.CriticalAtlas.exists_biholomorph_of_metricIso`.
* `TauCeti.RiemannSurface.sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv`.
-/

public noncomputable section

open Filter IsManifold OnePoint Set Topology Metric
open scoped Manifold MatrixGroups

namespace TauCeti.RiemannSurface

universe u

/-! ### 1. Biholomorphisms of `OnePoint ℂ` Are Möbius Transformations -/

section SphereAutomorphisms

private theorem biholomorph_onePoint_is_mobius_of_map_infty
    (e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (hinf : e ∞ = ∞) :
    ∃ g : GL (Fin 2) ℂ, e = mobiusDiffeomorph g := by
  let f : ℂ → ℂ := fun z ↦ OnePoint.affineChart (e (z : OnePoint ℂ))
  have he_coe : ∀ z : ℂ, e (z : OnePoint ℂ) = ((f z : ℂ) : OnePoint ℂ) := fun z ↦ by
    have hne : e (z : OnePoint ℂ) ≠ ∞ := fun h0 ↦
      OnePoint.coe_ne_infty z (e.injective (h0.trans hinf.symm))
    cases h : e (z : OnePoint ℂ) using OnePoint.rec with
    | infty => exact (hne h).elim
    | coe w =>
      dsimp only [f]
      rw [h, OnePoint.affineChart_coe]
  have hf_diff : Differentiable ℂ f := fun z ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart.symm z :=
      mdifferentiableAt_symm_of_mem_maximalAtlas affineChart_mem_maxAtlas (by simp)
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (OnePoint.affineChart.symm z) :=
      e.contMDiff.mdifferentiable (by simp) _
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) OnePoint.affineChart (e (z : OnePoint ℂ)) :=
      mdifferentiableAt_of_mem_maximalAtlas affineChart_mem_maxAtlas
        (by rw [he_coe z]; simp)
    have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        ((OnePoint.affineChart ∘ e) ∘ OnePoint.affineChart.symm) z := by
      have h23 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (OnePoint.affineChart ∘ e)
          (OnePoint.affineChart.symm z) := by
        rw [OnePoint.affineChart_symm_apply] at h2 ⊢
        exact h3.comp _ h2
      exact h23.comp z h1
    have hfun : ((OnePoint.affineChart ∘ e) ∘ OnePoint.affineChart.symm) = f := by
      funext w; simp [f]
    rw [hfun] at hcomp
    exact hcomp.differentiableAt
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ by
    have he : e (z₁ : OnePoint ℂ) = e (z₂ : OnePoint ℂ) := by rw [he_coe z₁, he_coe z₂, h]
    exact OnePoint.coe_injective (e.injective he)
  obtain ⟨a, b, ha, hab⟩ := hf_diff.exists_eq_mul_add_of_injective hf_inj
  refine ⟨mkGL2 a b 0 1 (by simp [ha]), Diffeomorph.ext fun x ↦ ?_⟩
  induction x using OnePoint.rec with
  | infty =>
    rw [hinf, mobiusDiffeomorph_apply, OnePoint.smul_infty_eq_ite]
    simp
  | coe z =>
    rw [he_coe z, hab z, mobiusDiffeomorph_apply, OnePoint.smul_some_eq_ite]
    simp

/-- Every biholomorphism of `OnePoint ℂ` is a Möbius transformation `mobiusDiffeomorph g`. -/
theorem biholomorph_onePoint_is_mobius
    (e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    ∃ g : GL (Fin 2) ℂ, e = mobiusDiffeomorph g := by
  cases h : e ∞ using OnePoint.rec with
  | infty => exact biholomorph_onePoint_is_mobius_of_map_infty e h
  | coe c =>
    let hM : GL (Fin 2) ℂ := mkGL2 0 1 1 (-c) (by norm_num)
    let e' := e.trans (mobiusDiffeomorph hM)
    have he'_inf : e' ∞ = ∞ := by
      change hM • e ∞ = ∞
      rw [h, OnePoint.smul_some_eq_ite]
      simp [hM]
    obtain ⟨g', hg'⟩ := biholomorph_onePoint_is_mobius_of_map_infty e' he'_inf
    refine ⟨hM⁻¹ * g', Diffeomorph.ext fun x ↦ ?_⟩
    have hx := congrArg (fun d : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ ↦
      (mobiusDiffeomorph hM).symm (d x)) hg'
    simpa [e', mobiusDiffeomorph_mul] using hx

end SphereAutomorphisms

/-! ### 2. Metric-Isomorphism Gluing for General Compact Riemann Surfaces -/

section GeneralGluing

private theorem rootOfUnity_finRotate' {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    Complex.exp (Complex.I * ((2 * Real.pi * ((finRotate k j : Fin k) : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Complex.exp_add]
  by_cases hlt : j.1 + 1 < k
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hval : (finRotate (k' + 1) j).1 = j.1 + 1 :=
      congrArg Fin.val (finRotate_of_lt (n := k') (by omega))
    rw [hval]
    congr 1; push_cast; field_simp [hkC]; ring
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hj' : j = Fin.last k' := Fin.ext (by simp [Fin.val_last]; omega)
    have hval : (finRotate (k' + 1) j).1 = 0 := by rw [hj', finRotate_last]; rfl
    rw [hval, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have harg : Complex.I * ((2 * Real.pi / ((k' + 1 : ℕ) : ℝ) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.pi * (j : ℝ) / ((k' + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      have hjC : (j : ℂ) + 1 = ((k' + 1 : ℕ) : ℂ) := by
        exact_mod_cast (by omega : j.1 + 1 = k' + 1)
      push_cast at hkC ⊢
      field_simp [hkC]
      push_cast at hjC
      rw [← hjC]; ring
    rw [harg, Complex.exp_two_pi_mul_I]

private theorem isMetricIso_symm {G₁ G₂ : PaperLib.RibbonGraph} {w₁ : G₁.Edge → ℝ} {w₂ : G₂.Edge →
  ℝ}
    {φ : G₁.Iso G₂} (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ w₁ w₂) :
    PaperLib.RibbonGraph.Iso.IsMetricIso φ.symm w₂ w₁ := by
  rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff] at hφ ⊢
  intro ed
  rw [PaperLib.RibbonGraph.Iso.edgeEquiv_symm]
  have h1 := hφ (φ.edgeEquiv.symm ed)
  rw [Equiv.apply_symm_apply] at h1
  exact h1.symm

namespace CriticalAtlas

variable {X₁ X₂ : Type u}
  [TopologicalSpace X₁] [T2Space X₁] [CompactSpace X₁] [PreconnectedSpace X₁]
  [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
  [TopologicalSpace X₂] [T2Space X₂] [CompactSpace X₂] [PreconnectedSpace X₂]
  [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]
  {q₁ : QuadraticDifferential X₁} {P₁ : Finset X₁} {L₁ : X₁ → ℝ}
  {hq₁ : q₁.IsStrebelOn P₁ L₁} {hP₁ : 3 ≤ P₁.card} {W₁ : StrebelWitness q₁ P₁ L₁}
  {V₁ : Finset X₁}
  {q₂ : QuadraticDifferential X₂} {P₂ : Finset X₂} {L₂ : X₂ → ℝ}
  {hq₂ : q₂.IsStrebelOn P₂ L₂} {hP₂ : 3 ≤ P₂.card} {W₂ : StrebelWitness q₂ P₂ L₂}
  {V₂ : Finset X₂}

private def isoDart (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁) (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂)
    (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph) (d : A₁.Dart) : A₂.Dart :=
  A₂.ofD (φ.dart (A₁.toD d))

private def isoPole (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁) (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂)
    (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph) (p : P₁) : P₂ :=
  A₂.faceEquiv (φ.faceEquiv (A₁.faceEquiv.symm p))

private def isoVert (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁) (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂)
    (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph) (z : V₁) : V₂ :=
  A₂.vertexEquiv (φ.vertexEquiv (A₁.vertexEquiv.symm z))

private theorem isoDart_rotPerm (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    isoDart A₁ A₂ φ (A₁.rotPerm d) = A₂.rotPerm (isoDart A₁ A₂ φ d) :=
  φ.map_rot (A₁.toD d)

private theorem isoDart_rotPerm_symm (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    isoDart A₁ A₂ φ (A₁.rotPerm⁻¹ d) = A₂.rotPerm⁻¹ (isoDart A₁ A₂ φ d) := by
  apply A₂.rotPerm.injective
  rw [← isoDart_rotPerm A₁ A₂ φ, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
    ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem isoDart_dartRev (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    isoDart A₁ A₂ φ (A₁.dartRev d) = A₂.dartRev (isoDart A₁ A₂ φ d) :=
  φ.map_edgeRev (A₁.toD d)

private theorem isoDart_faceStep (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    isoDart A₁ A₂ φ (A₁.faceStep d) = A₂.faceStep (isoDart A₁ A₂ φ d) := by
  rw [A₁.faceStep_def, A₂.faceStep_def, isoDart_rotPerm_symm, isoDart_dartRev]

private theorem isoDart_fst (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    (isoDart A₁ A₂ φ d).1 = isoVert A₁ A₂ φ d.1 := by
  dsimp only [isoVert]
  have h1 : A₁.vertexEquiv.symm d.1 = A₁.toRibbonGraph.vertexOf (A₁.toD d) :=
    A₁.vertexEquiv.injective (by simp)
  rw [h1, φ.vertexEquiv_vertexOf]
  exact (A₂.vertexEquiv_vertexOf (isoDart A₁ A₂ φ d)).symm

private theorem isoDart_pSec (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    A₂.pSec (isoDart A₁ A₂ φ d) = isoPole A₁ A₂ φ (A₁.pSec d) := by
  dsimp only [isoPole]
  have h1 : A₁.faceEquiv.symm (A₁.pSec d) = A₁.toRibbonGraph.faceOf (A₁.toD d) :=
    A₁.faceEquiv.injective (by simp)
  rw [h1, φ.faceEquiv_faceOf]
  exact (A₂.faceEquiv_faceOf (isoDart A₁ A₂ φ d)).symm

private theorem dartLen_isoDart (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (d : A₁.Dart) :
    A₂.dartLen (isoDart A₁ A₂ φ d) = A₁.dartLen d := by
  have h1 := (PaperLib.RibbonGraph.Iso.isMetricIso_iff φ A₁.edgeLen A₂.edgeLen).mp hφ
    (A₁.toRibbonGraph.edgeOf (A₁.toD d))
  rw [φ.edgeEquiv_edgeOf, A₁.edgeLen_edgeOf] at h1
  exact (A₂.edgeLen_edgeOf (isoDart A₁ A₂ φ d)).symm.trans h1

private theorem L_isoPole (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (p : P₁) :
    L₂ (isoPole A₁ A₂ φ p).1 = L₁ p.1 := by
  dsimp only [isoPole]
  rw [← A₂.facePerimeter_eq_L_faceEquiv, hφ.facePerimeterLinearMap_eq,
    A₁.facePerimeter_eq_L_faceEquiv, Equiv.apply_symm_apply]

private theorem deg_isoVert (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) :
    A₂.deg (isoVert A₁ A₂ φ z) = A₁.deg z := by
  dsimp only [isoVert]
  rw [← A₂.vertexDegree_eq, φ.vertexDegree_eq, A₁.vertexDegree_eq, Equiv.apply_symm_apply]

private theorem CSec_ne_zero' {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X} {P : Finset X}
    {L : X → ℝ} {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card} {W : StrebelWitness q P L}
    {V : Finset X} (A : CriticalAtlas hq hP W V) (d : A.Dart) : A.CSec d ≠ 0 := by
  intro h0
  have h := A.norm_CSec d
  rw [h0, norm_zero] at h
  norm_num at h

private theorem isoPhaseRatio_faceStep (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (d : A₁.Dart) :
    A₂.CSec (isoDart A₁ A₂ φ (A₁.faceStep d)) / A₁.CSec (A₁.faceStep d) =
      A₂.CSec (isoDart A₁ A₂ φ d) / A₁.CSec d := by
  rw [isoDart_faceStep, A₂.CSec_faceStep, A₁.CSec_faceStep, isoDart_pSec,
    L_isoPole A₁ A₂ φ hφ, dartLen_isoDart A₁ A₂ φ hφ]
  exact mul_div_mul_right _ _ (Complex.exp_ne_zero _)

private theorem isoPhaseRatio_eq_of_pSec_eq (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) {d₁ d₂ : A₁.Dart}
    (hp : A₁.pSec d₁ = A₁.pSec d₂) :
    A₂.CSec (isoDart A₁ A₂ φ d₁) / A₁.CSec d₁ =
      A₂.CSec (isoDart A₁ A₂ φ d₂) / A₁.CSec d₂ := by
  have hf : A₁.toRibbonGraph.faceOf (A₁.toD d₁) = A₁.toRibbonGraph.faceOf (A₁.toD d₂) :=
    A₁.faceEquiv.injective hp
  obtain ⟨n, hn⟩ := A₁.toRibbonGraph.faceOf_eq_faceOf_iff.mp hf
  have hpow : ∀ (k : ℤ) (d : A₁.Dart),
      A₂.CSec (isoDart A₁ A₂ φ ((A₁.facePermDart ^ k) d)) /
        A₁.CSec ((A₁.facePermDart ^ k) d) =
      A₂.CSec (isoDart A₁ A₂ φ d) / A₁.CSec d := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro d
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih, A₁.facePermDart_apply,
        isoPhaseRatio_faceStep A₁ A₂ φ hφ]
    | pred m ih =>
      intro d
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      have hstep := isoPhaseRatio_faceStep A₁ A₂ φ hφ (A₁.facePermDart⁻¹ d)
      rw [← A₁.facePermDart_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel,
        Equiv.Perm.one_apply] at hstep
      exact hstep.symm
  have hn' : (A₁.facePermDart ^ n) d₁ = d₂ := hn
  rw [← hn', hpow]

private theorem exists_dart_pSec (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁) (p : P₁) :
    ∃ d : A₁.Dart, A₁.pSec d = p := by
  obtain ⟨d, hd⟩ := A₁.toRibbonGraph.faceOf_surjective (A₁.faceEquiv.symm p)
  refine ⟨A₁.ofD d, ?_⟩
  have h1 := A₁.faceEquiv_faceOf (A₁.ofD d)
  change A₁.faceEquiv (A₁.toRibbonGraph.faceOf d) = A₁.pSec (A₁.ofD d) at h1
  rw [hd, Equiv.apply_symm_apply] at h1
  exact h1.symm

private def isoPhaseRatio (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (p : P₁) : ℂ :=
  let d := (A₁.exists_dart_pSec p).choose
  A₂.CSec (isoDart A₁ A₂ φ d) / A₁.CSec d

private theorem isoPhaseRatio_eq_div (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (d : A₁.Dart) :
    isoPhaseRatio A₁ A₂ φ (A₁.pSec d) = A₂.CSec (isoDart A₁ A₂ φ d) / A₁.CSec d :=
  isoPhaseRatio_eq_of_pSec_eq A₁ A₂ φ hφ (A₁.exists_dart_pSec (A₁.pSec d)).choose_spec

private theorem isoPhaseRatio_mul_CSec (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (d : A₁.Dart) :
    isoPhaseRatio A₁ A₂ φ (A₁.pSec d) * A₁.CSec d = A₂.CSec (isoDart A₁ A₂ φ d) := by
  rw [isoPhaseRatio_eq_div A₁ A₂ φ hφ d, div_mul_cancel₀ _ (CSec_ne_zero' A₁ d)]

private theorem norm_isoPhaseRatio (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (p : P₁) :
    ‖isoPhaseRatio A₁ A₂ φ p‖ = 1 := by
  dsimp only [isoPhaseRatio]
  rw [norm_div, A₂.norm_CSec, A₁.norm_CSec, div_one]

private theorem isoPhaseRatio_ne_zero (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (p : P₁) :
    isoPhaseRatio A₁ A₂ φ p ≠ 0 := by
  intro h0
  have h := norm_isoPhaseRatio A₁ A₂ φ p
  rw [h0, norm_zero] at h
  norm_num at h

private theorem isoDart_symm (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (d : A₁.Dart) :
    isoDart A₂ A₁ φ.symm (isoDart A₁ A₂ φ d) = d := by
  dsimp only [isoDart]
  change A₁.ofD (φ.symm.dart (φ.dart (A₁.toD d))) = d
  rw [φ.symm_dart_apply, Equiv.symm_apply_apply]
  rfl

private theorem iso_symm_symm {G₁ G₂ : PaperLib.RibbonGraph.{u}} (φ : G₁.Iso G₂) : φ.symm.symm = φ
  := by
  have hext : ∀ a b : G₁.Iso G₂, a.dart = b.dart → a = b := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    cases h; rfl
  refine hext _ _ (Equiv.ext fun d ↦ ?_)
  apply φ.symm.dart.injective
  rw [φ.symm.symm_dart_apply, Equiv.apply_symm_apply, φ.symm_dart_apply, Equiv.symm_apply_apply]

private theorem faceEquiv_symm_eq {G₁ G₂ : PaperLib.RibbonGraph.{u}} (φ : G₁.Iso G₂) :
    φ.symm.faceEquiv = φ.faceEquiv.symm := by
  ext f; obtain ⟨d, rfl⟩ := G₂.faceOf_surjective f
  rw [φ.symm.faceEquiv_faceOf, φ.faceEquiv_symm_faceOf, φ.symm_dart_apply]

private theorem vertexEquiv_symm_eq {G₁ G₂ : PaperLib.RibbonGraph.{u}} (φ : G₁.Iso G₂) :
    φ.symm.vertexEquiv = φ.vertexEquiv.symm := by
  ext v; obtain ⟨d, rfl⟩ := G₂.vertexOf_surjective v
  rw [φ.symm.vertexEquiv_vertexOf, φ.vertexEquiv_symm_vertexOf, φ.symm_dart_apply]

private theorem isoPhaseRatio_symm (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (p : P₁) :
    isoPhaseRatio A₂ A₁ φ.symm (isoPole A₁ A₂ φ p) = (isoPhaseRatio A₁ A₂ φ p)⁻¹ := by
  obtain ⟨d, rfl⟩ := A₁.exists_dart_pSec p
  rw [← isoDart_pSec A₁ A₂ φ d, isoPhaseRatio_eq_div A₂ A₁ φ.symm (isMetricIso_symm hφ),
    isoPhaseRatio_eq_div A₁ A₂ φ hφ d, inv_div, isoDart_symm A₁ A₂ φ d]

private def isoFun (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (x : X₁) : X₂ := by
  classical
  exact if hU : ∃ p : P₁, x ∈ W₁.U p then
    W₂.φ (isoPole A₁ A₂ φ hU.choose)
      (isoPhaseRatio A₁ A₂ φ hU.choose * W₁.ψ hU.choose x)
  else if hV : x ∈ V₁ then
    (isoVert A₁ A₂ φ ⟨x, hV⟩).1
  else
    have hx_crit : x ∈ W₁.criticalSet := (W₁.mem_criticalSet_iff).mpr fun p hp ↦ hU ⟨p, hp⟩
    let hex := A₁.exists_dartTraj_of_mem_criticalSet hx_crit hV
    A₂.dartTraj (isoDart A₁ A₂ φ hex.choose) hex.choose_spec.choose

private theorem isoFun_mem_U (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    {p : P₁} {x : X₁} (hx : x ∈ W₁.U p) :
    isoFun A₁ A₂ φ x = W₂.φ (isoPole A₁ A₂ φ p) (isoPhaseRatio A₁ A₂ φ p * W₁.ψ p x) := by
  classical
  have hU : ∃ p' : P₁, x ∈ W₁.U p' := ⟨p, hx⟩
  dsimp only [isoFun]
  simp only [hU, ↓reduceDIte]
  have hp_eq : hU.choose = p := by
    by_contra hne
    exact Set.disjoint_left.mp (W₁.pairwise_disjoint hne) hU.choose_spec hx
  rw [hp_eq]

private theorem isoFun_mem_V (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) :
    isoFun A₁ A₂ φ z.1 = (isoVert A₁ A₂ φ z).1 := by
  classical
  have hnotU : ¬ ∃ p : P₁, z.1 ∈ W₁.U p := by
    rintro ⟨p, hp⟩
    exact (W₁.mem_criticalSet_iff.mp (A₁.hV_crit z.2) p) hp
  dsimp only [isoFun]
  simp only [hnotU, z.2, ↓reduceDIte]

private theorem isoFun_dartTraj (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen)
    (d : A₁.Dart) {t : ℝ} (ht : t ∈ Set.Ioo 0 (A₁.dartLen d)) :
    isoFun A₁ A₂ φ (A₁.dartTraj d t) = A₂.dartTraj (isoDart A₁ A₂ φ d) t := by
  classical
  have hreg := A₁.dartTraj_isRegularTraj d t ht
  have hnotU : ¬ ∃ p : P₁, A₁.dartTraj d t ∈ W₁.U p := by
    rintro ⟨p, hp⟩
    exact (W₁.mem_criticalSet_iff.mp hreg.1 p) hp
  dsimp only [isoFun]
  simp only [hnotU, hreg.2.1, ↓reduceDIte]
  let hex := A₁.exists_dartTraj_of_mem_criticalSet
    ((W₁.mem_criticalSet_iff).mpr fun p hp ↦ hnotU ⟨p, hp⟩) hreg.2.1
  let d' := hex.choose
  let t' := hex.choose_spec.choose
  have ht' : t' ∈ Set.Ioo 0 (A₁.dartLen d') := hex.choose_spec.choose_spec.1
  have heq : A₁.dartTraj d' t' = A₁.dartTraj d t := hex.choose_spec.choose_spec.2
  change A₂.dartTraj (isoDart A₁ A₂ φ d') t' = A₂.dartTraj (isoDart A₁ A₂ φ d) t
  rcases (A₁.dartTraj_eq_iff ht' ht).mp heq with ⟨hd, ht_eq⟩ | ⟨hd, ht_eq⟩
  · exact congrArg₂ (fun x y ↦ A₂.dartTraj (isoDart A₁ A₂ φ x) y) hd.symm ht_eq.symm
  · have hcongr : A₂.dartTraj (isoDart A₁ A₂ φ d) t =
        A₂.dartTraj (isoDart A₁ A₂ φ (A₁.dartRev d')) (A₁.dartLen d' - t') :=
      congrArg₂ (fun x y ↦ A₂.dartTraj (isoDart A₁ A₂ φ x) y) hd ht_eq
    rw [hcongr, isoDart_dartRev, A₂.dartTraj_dartRev _ (by
      rw [dartLen_isoDart A₁ A₂ φ hφ]; exact ⟨sub_pos.mpr ht'.2, by linarith [ht'.1]⟩),
      dartLen_isoDart A₁ A₂ φ hφ, sub_sub_cancel]

private theorem isoFun_pole (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (p : P₁) :
    isoFun A₁ A₂ φ p.1 = (isoPole A₁ A₂ φ p).1 := by
  rw [isoFun_mem_U A₁ A₂ φ (W₁.mem_U p), W₁.ψ_pole p, mul_zero, W₂.φ_zero]

private theorem isoFun_leftInv (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (x : X₁) :
    isoFun A₂ A₁ φ.symm (isoFun A₁ A₂ φ x) = x := by
  by_cases hU : ∃ p : P₁, x ∈ W₁.U p
  · obtain ⟨p, hp⟩ := hU
    rw [isoFun_mem_U A₁ A₂ φ hp]
    have hball : isoPhaseRatio A₁ A₂ φ p * W₁.ψ p x ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_isoPhaseRatio A₁ A₂ φ p, one_mul]
      exact mem_ball_zero_iff.mp (W₁.mapsTo_ψ p hp)
    rw [isoFun_mem_U A₂ A₁ φ.symm (W₂.mapsTo_φ _ hball), W₂.leftInvOn _ hball,
      isoPhaseRatio_symm A₁ A₂ φ hφ p, ← mul_assoc,
      inv_mul_cancel₀ (isoPhaseRatio_ne_zero A₁ A₂ φ p), one_mul]
    have hp_symm : isoPole A₂ A₁ φ.symm (isoPole A₁ A₂ φ p) = p := by
      dsimp only [isoPole]
      rw [faceEquiv_symm_eq]
      simp
    rw [hp_symm, W₁.rightInvOn p hp]
  · have hx_crit : x ∈ W₁.criticalSet := W₁.mem_criticalSet_iff.mpr fun p hp ↦ hU ⟨p, hp⟩
    by_cases hV : x ∈ V₁
    · let z : V₁ := ⟨x, hV⟩
      rw [isoFun_mem_V A₁ A₂ φ z, isoFun_mem_V A₂ A₁ φ.symm (isoVert A₁ A₂ φ z)]
      have hz_symm : isoVert A₂ A₁ φ.symm (isoVert A₁ A₂ φ z) = z := by
        dsimp only [isoVert]
        rw [vertexEquiv_symm_eq]
        simp
      rw [hz_symm]
    · obtain ⟨d, t, ht, rfl⟩ := A₁.exists_dartTraj_of_mem_criticalSet hx_crit hV
      rw [isoFun_dartTraj A₁ A₂ φ hφ d ht,
        isoFun_dartTraj A₂ A₁ φ.symm (isMetricIso_symm hφ) (isoDart A₁ A₂ φ d)
          (by rw [dartLen_isoDart A₁ A₂ φ hφ]; exact ht),
        isoDart_symm A₁ A₂ φ d]

private theorem mdifferentiableAt_isoFun_of_mem_U (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    {p : P₁} {x : X₁} (hx : x ∈ W₁.U p) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (isoFun A₁ A₂ φ) x := by
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W₁.ψ p) x :=
    (W₁.mdiff_ψ p x hx).mdifferentiableAt ((W₁.isOpen_U p).mem_nhds hx)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ isoPhaseRatio A₁ A₂ φ p * w) (W₁.ψ p x) :=
    ((differentiableAt_id.const_mul (isoPhaseRatio A₁ A₂ φ p))).mdifferentiableAt
  have hball : isoPhaseRatio A₁ A₂ φ p * W₁.ψ p x ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_isoPhaseRatio A₁ A₂ φ p, one_mul]
    exact mem_ball_zero_iff.mp (W₁.mapsTo_ψ p hx)
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W₂.φ (isoPole A₁ A₂ φ p))
      (isoPhaseRatio A₁ A₂ φ p * W₁.ψ p x) :=
    (W₂.mdiff_φ _ _ hball).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hball)
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y ↦ W₂.φ (isoPole A₁ A₂ φ p) (isoPhaseRatio A₁ A₂ φ p * W₁.ψ p y)) x :=
    h3.comp x (h2.comp x h1)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(W₁.isOpen_U p).mem_nhds hx] with y hy
  exact isoFun_mem_U A₁ A₂ φ hy

private theorem mdifferentiableAt_isoFun_of_dartTraj (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen)
    (d : A₁.Dart) {t : ℝ} (ht : t ∈ Set.Ioo 0 (A₁.dartLen d)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (isoFun A₁ A₂ φ) (A₁.dartTraj d t) := by
  let d₂ := isoDart A₁ A₂ φ d
  have hlen : A₂.dartLen d₂ = A₁.dartLen d := dartLen_isoDart A₁ A₂ φ hφ d
  have ht₂ : t ∈ Set.Ioo 0 (A₂.dartLen d₂) := hlen.symm ▸ ht
  obtain ⟨_, _, r₁, e₁, hr₁, hmax₁, hsrc₁, he₁0, htgt₁, hpol₁, hc₁, hloc₁⟩ :=
    A₁.dartTraj_isRegularTraj d t ht
  obtain ⟨_, _, r₂, e₂, hr₂, hmax₂, hsrc₂, he₂0, htgt₂, hpol₂, hc₂, hloc₂⟩ :=
    A₂.dartTraj_isRegularTraj d₂ t ht₂
  have hside₁ := A₁.dartTraj_side_data d t ht hr₁ hmax₁ hsrc₁ he₁0 htgt₁ hpol₁ hc₁ hloc₁
  have hside₂ := A₂.dartTraj_side_data d₂ t ht₂ hr₂ hmax₂ hsrc₂ he₂0 htgt₂ hpol₂ hc₂ hloc₂
  let ρ : ℝ := min (min r₁ r₂) (min t (A₁.dartLen d - t))
  have hρ_pos : 0 < ρ := lt_min (lt_min hr₁ hr₂) (lt_min ht.1 (sub_pos.mpr ht.2))
  have hball_eq : ∀ w ∈ Metric.ball (0 : ℂ) ρ, isoFun A₁ A₂ φ (e₁.symm w) = e₂.symm w := by
    intro w hw
    have hw_n : ‖w‖ < ρ := mem_ball_zero_iff.mp hw
    have hw₁ : w ∈ Metric.ball (0 : ℂ) r₁ :=
      mem_ball_zero_iff.mpr (lt_of_lt_of_le hw_n (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hw₂ : w ∈ Metric.ball (0 : ℂ) r₂ :=
      mem_ball_zero_iff.mpr (lt_of_lt_of_le hw_n (le_trans (min_le_left _ _) (min_le_right _ _)))
    rcases lt_trichotomy 0 w.im with him_pos | him_zero | him_neg
    · have hs₁ := hside₁.1 w hw₁ him_pos
      have hs₂ := hside₂.1 w hw₂ him_pos
      rw [isoFun_mem_U A₁ A₂ φ hs₁.1, hs₁.2, ← mul_assoc,
        isoPhaseRatio_mul_CSec A₁ A₂ φ hφ d, ← isoDart_pSec A₁ A₂ φ d,
        ← L_isoPole A₁ A₂ φ hφ (A₁.pSec d), ← isoDart_pSec A₁ A₂ φ d]
      change W₂.φ (A₂.pSec d₂) (A₂.CSec d₂ *
        Complex.exp (Complex.I * ((2 * Real.pi / L₂ (A₂.pSec d₂).1 : ℝ) : ℂ) * ((t : ℂ) + w))) =
        e₂.symm w
      rw [← hs₂.2, W₂.rightInvOn _ hs₂.1]
    · have hw_re : w = (w.re : ℂ) := Complex.ext rfl (by simp [him_zero.symm])
      have habs : |w.re| < ρ := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hw_re]; exact hw_n
      have hs1 : |w.re| < r₁ := lt_of_lt_of_le habs (le_trans (min_le_left _ _) (min_le_left _ _))
      have hs2 : |w.re| < r₂ := lt_of_lt_of_le habs (le_trans (min_le_left _ _) (min_le_right _ _))
      have hts : t + w.re ∈ Set.Ioo 0 (A₁.dartLen d) :=
        ⟨by linarith [(abs_lt.mp (lt_of_lt_of_le habs
            (le_trans (min_le_right _ _) (min_le_left _ _)))).1],
         by linarith [(abs_lt.mp (lt_of_lt_of_le habs
            (le_trans (min_le_right _ _) (min_le_right _ _)))).2]⟩
      rw [hw_re, ← hloc₁ w.re hs1 hts, ← hloc₂ w.re hs2 (hlen.symm ▸ hts)]
      exact isoFun_dartTraj A₁ A₂ φ hφ d hts
    · have hs₁ := hside₁.2 w hw₁ him_neg
      have hs₂ := hside₂.2 w hw₂ him_neg
      rw [isoFun_mem_U A₁ A₂ φ hs₁.1, hs₁.2, ← mul_assoc,
        isoPhaseRatio_mul_CSec A₁ A₂ φ hφ (A₁.rotPerm⁻¹ d),
        ← isoDart_pSec A₁ A₂ φ (A₁.rotPerm⁻¹ d),
        ← L_isoPole A₁ A₂ φ hφ (A₁.pSec (A₁.rotPerm⁻¹ d)),
        ← isoDart_pSec A₁ A₂ φ (A₁.rotPerm⁻¹ d),
        isoDart_rotPerm_symm A₁ A₂ φ d]
      change W₂.φ (A₂.pSec (A₂.rotPerm⁻¹ d₂)) (A₂.CSec (A₂.rotPerm⁻¹ d₂) *
        Complex.exp (-Complex.I * ((2 * Real.pi / L₂ (A₂.pSec (A₂.rotPerm⁻¹ d₂)).1 : ℝ) : ℂ) *
          ((t : ℂ) + w))) = e₂.symm w
      rw [← hs₂.2, W₂.rightInvOn _ hs₂.1]
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e₂.symm ∘ e₁) (A₁.dartTraj d t) :=
    (mdifferentiableAt_symm_of_mem_maximalAtlas hmax₂
      (by rw [he₁0, htgt₂]; exact Metric.mem_ball_self hr₂)).comp _
      (mdifferentiableAt_of_mem_maximalAtlas hmax₁ hsrc₁)
  refine hcomp.congr_of_eventuallyEq ?_
  have hU_open : IsOpen (e₁.source ∩ e₁ ⁻¹' Metric.ball (0 : ℂ) ρ) :=
    e₁.continuousOn.isOpen_inter_preimage e₁.open_source Metric.isOpen_ball
  have hx_mem : A₁.dartTraj d t ∈ e₁.source ∩ e₁ ⁻¹' Metric.ball (0 : ℂ) ρ :=
    ⟨hsrc₁, by rw [mem_preimage, he₁0]; exact Metric.mem_ball_self hρ_pos⟩
  filter_upwards [hU_open.mem_nhds hx_mem] with y hy
  have h1 := hball_eq (e₁ y) hy.2
  rw [e₁.left_inv hy.1] at h1
  exact h1

private def isoDartFin (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) (j : Fin (A₁.deg z)) : Fin (A₂.deg (isoVert A₁ A₂ φ z)) :=
  cast (congrArg (fun v : V₂ ↦ Fin (A₂.deg v)) (isoDart_fst A₁ A₂ φ ⟨z, j⟩))
    (isoDart A₁ A₂ φ ⟨z, j⟩).2

private theorem isoDart_eq_mk_isoDartFin (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) (j : Fin (A₁.deg z)) :
    isoDart A₁ A₂ φ ⟨z, j⟩ = ⟨isoVert A₁ A₂ φ z, isoDartFin A₁ A₂ φ z j⟩ := by
  refine Sigma.ext (isoDart_fst A₁ A₂ φ ⟨z, j⟩) ?_
  dsimp only [isoDartFin]
  exact (cast_heq _ _).symm

private theorem isoDartFin_finRotate (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) (j : Fin (A₁.deg z)) :
    isoDartFin A₁ A₂ φ z (finRotate (A₁.deg z) j) =
      finRotate (A₂.deg (isoVert A₁ A₂ φ z)) (isoDartFin A₁ A₂ φ z j) := by
  have hrot := isoDart_rotPerm A₁ A₂ φ ⟨z, j⟩
  have h1 : A₁.rotPerm ⟨z, j⟩ = ⟨z, finRotate (A₁.deg z) j⟩ := rfl
  rw [h1, isoDart_eq_mk_isoDartFin A₁ A₂ φ z (finRotate (A₁.deg z) j),
    isoDart_eq_mk_isoDartFin A₁ A₂ φ z j] at hrot
  exact eq_of_heq (Sigma.mk.inj_iff.mp hrot).2

private theorem rootOfUnity_isoDartFin (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (z : V₁) (j : Fin (A₁.deg z)) :
    Complex.exp (Complex.I * ((2 * Real.pi *
        ((isoDartFin A₁ A₂ φ z ⟨0, A₁.deg_pos z⟩ : Fin (A₂.deg (isoVert A₁ A₂ φ z))) : ℝ) /
        (A₂.deg (isoVert A₁ A₂ φ z) : ℝ) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (A₁.deg z : ℝ) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((2 * Real.pi *
      ((isoDartFin A₁ A₂ φ z j : Fin (A₂.deg (isoVert A₁ A₂ φ z))) : ℝ) /
      (A₂.deg (isoVert A₁ A₂ φ z) : ℝ) : ℝ) : ℂ)) := by
  have hdeg : A₂.deg (isoVert A₁ A₂ φ z) = A₁.deg z := deg_isoVert A₁ A₂ φ z
  have hk2 : 2 ≤ A₁.deg z := A₁.two_le_deg z
  have hk2' : 2 ≤ A₂.deg (isoVert A₁ A₂ φ z) := A₂.two_le_deg _
  rcases j with ⟨n, hn⟩
  induction n with
  | zero => simp
  | succ m ih =>
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (A₁.deg_ne_zero z)
    have hstep : (⟨m + 1, hn⟩ : Fin (A₁.deg z)) = finRotate (A₁.deg z) ⟨m, by omega⟩ := by
      have hm_lt : m < k' := by omega
      have hr : (finRotate (A₁.deg z) ⟨m, by omega⟩).1 = m + 1 := by
        have h1 : finRotate (k' + 1) ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := finRotate_of_lt hm_lt
        have h2 : ∀ (a b : ℕ) (h : a = b) (i : Fin a),
            (finRotate a i).1 = (finRotate b (finCongr h i)).1 := by
          intro a b h i; subst h; rfl
        rw [h2 (A₁.deg z) (k' + 1) hk' ⟨m, by omega⟩]
        exact congrArg Fin.val h1
      exact Fin.ext hr.symm
    rw [hstep, isoDartFin_finRotate, rootOfUnity_finRotate' hk2, rootOfUnity_finRotate' hk2',
      mul_left_comm, ih (by omega)]
    congr 1
    exact congrArg (fun n : ℕ ↦ Complex.exp (Complex.I * ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ)))
      hdeg.symm

private theorem mdifferentiableAt_isoFun_of_mem_V (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (z₁ : V₁) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (isoFun A₁ A₂ φ) z₁.1 := by
  let z₂ := isoVert A₁ A₂ φ z₁
  have hdeg : A₂.deg z₂ = A₁.deg z₁ := deg_isoVert A₁ A₂ φ z₁
  have hkpos : (0 : ℝ) < (A₁.deg z₁ : ℝ) := by exact_mod_cast A₁.deg_pos z₁
  let j₀ : Fin (A₂.deg z₂) := isoDartFin A₁ A₂ φ z₁ ⟨0, A₁.deg_pos z₁⟩
  let ζ₀ : ℂ := Complex.exp (Complex.I *
    ((2 * Real.pi * (j₀ : ℝ) / (A₂.deg z₂ : ℝ) : ℝ) : ℂ))
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp only [ζ₀]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  let r : ℝ := min (A₁.rOf z₁) (A₂.rOf z₂)
  have hr_pos : 0 < r := lt_min (A₁.hr_pos z₁) (A₂.hr_pos z₂)
  have hball_eq : ∀ w ∈ Metric.ball (0 : ℂ) r,
      isoFun A₁ A₂ φ ((A₁.eOf z₁).symm w) = (A₂.eOf z₂).symm (ζ₀ * w) := by
    intro w hw
    rcases mem_ball_iff_mem_criticalRay_or_sector hr_pos (A₁.two_le_deg z₁) hw with
        ⟨j, t, ht, rfl⟩ | ⟨j, ζ, hζ, rfl⟩
    · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp only [Complex.ofReal_zero, zero_mul, mul_zero]
        have h1 : (A₁.eOf z₁).symm 0 = z₁.1 := by
          rw [← A₁.he_zero z₁, (A₁.eOf z₁).left_inv (A₁.hz_src z₁)]
        have h2 : (A₂.eOf z₂).symm 0 = z₂.1 := by
          rw [← A₂.he_zero z₂, (A₂.eOf z₂).left_inv (A₂.hz_src z₂)]
        rw [h1, h2]
        exact isoFun_mem_V A₁ A₂ φ z₁
      · let u : ℝ := t ^ ((A₁.deg z₁ : ℝ) / 2)
        have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
        have hu_r1 : u < A₁.rad z₁ := by
          rw [A₁.rad_def]
          exact Real.rpow_lt_rpow ht_pos.le (lt_of_lt_of_le ht.2 (min_le_left _ _))
            (by positivity)
        have hu_r2 : u < A₂.rad z₂ := by
          rw [A₂.rad_def, hdeg]
          exact Real.rpow_lt_rpow ht_pos.le (lt_of_lt_of_le ht.2 (min_le_right _ _))
            (by positivity)
        have hu_rpow : u ^ ((2 : ℝ) / (A₁.deg z₁ : ℝ)) = t := by
          dsimp only [u]
          rw [← Real.rpow_mul ht_pos.le,
            show ((A₁.deg z₁ : ℝ) / 2) * (2 / (A₁.deg z₁ : ℝ)) = 1 by field_simp [hkpos.ne'],
            Real.rpow_one]
        have hu_rpow2 : u ^ ((2 : ℝ) / (A₂.deg z₂ : ℝ)) = t := by
          rw [hdeg]; exact hu_rpow
        have hw1 : (t : ℂ) * Complex.exp (Complex.I *
            ((2 * Real.pi * (j : ℝ) / (A₁.deg z₁ : ℝ) : ℝ) : ℂ)) =
            sectorCoord (A₁.deg z₁) j (u : ℂ) := by
          rw [sectorCoord_ofReal_pos j hu_pos, hu_rpow]
        have hw2 : ζ₀ * ((t : ℂ) * Complex.exp (Complex.I *
            ((2 * Real.pi * (j : ℝ) / (A₁.deg z₁ : ℝ) : ℝ) : ℂ))) =
            sectorCoord (A₂.deg z₂) (isoDartFin A₁ A₂ φ z₁ j) (u : ℂ) := by
          rw [sectorCoord_ofReal_pos _ hu_pos, hu_rpow2, mul_left_comm,
            rootOfUnity_isoDartFin A₁ A₂ φ z₁ j]
        rw [hw2, hw1]
        change isoFun A₁ A₂ φ (A₁.rayMap ⟨z₁, j⟩ u) = A₂.rayMap ⟨z₂, isoDartFin A₁ A₂ φ z₁ j⟩ u
        rw [← A₁.dartTraj_eqOn_rayMap ⟨z₁, j⟩ ⟨hu_pos, hu_r1⟩,
          isoFun_dartTraj A₁ A₂ φ hφ ⟨z₁, j⟩
            ⟨hu_pos, lt_of_lt_of_le hu_r1 (A₁.rad_le_dartLen ⟨z₁, j⟩)⟩,
          isoDart_eq_mk_isoDartFin A₁ A₂ φ z₁ j,
          A₂.dartTraj_eqOn_rayMap ⟨z₂, isoDartFin A₁ A₂ φ z₁ j⟩ ⟨hu_pos, hu_r2⟩]
    · have hζ1 : ζ ∈ upperHalfDisk (A₁.rad z₁) :=
        ⟨lt_of_lt_of_le hζ.1 (Real.rpow_le_rpow hr_pos.le (min_le_left _ _) (by positivity)), hζ.2⟩
      have hζ2 : ζ ∈ upperHalfDisk (A₂.rad z₂) := by
        refine ⟨?_, hζ.2⟩
        rw [A₂.rad_def, hdeg]
        exact lt_of_lt_of_le hζ.1 (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) (by positivity))
      have hsec_eq : ζ₀ * sectorCoord (A₁.deg z₁) j ζ =
          sectorCoord (A₂.deg z₂) (isoDartFin A₁ A₂ φ z₁ j) ζ := by
        rw [sectorCoord_def, sectorCoord_def, ← mul_assoc,
          rootOfUnity_isoDartFin A₁ A₂ φ z₁ j]
        congr 1
        exact congrArg (fun n : ℕ ↦ Complex.exp (2 / (n : ℂ) * Complex.log ζ)) hdeg.symm
      have hs1 := A₁.sectorData_spec ⟨z₁, j⟩ hζ1
      have hs2 := A₂.sectorData_spec ⟨z₂, isoDartFin A₁ A₂ φ z₁ j⟩ hζ2
      rw [hsec_eq, isoFun_mem_U A₁ A₂ φ hs1.1, hs1.2, ← mul_assoc,
        isoPhaseRatio_mul_CSec A₁ A₂ φ hφ ⟨z₁, j⟩, ← isoDart_pSec A₁ A₂ φ ⟨z₁, j⟩,
        ← L_isoPole A₁ A₂ φ hφ (A₁.pSec ⟨z₁, j⟩), ← isoDart_pSec A₁ A₂ φ ⟨z₁, j⟩,
        isoDart_eq_mk_isoDartFin A₁ A₂ φ z₁ j, ← hs2.2, W₂.rightInvOn _ hs2.1]
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (A₁.eOf z₁) z₁.1 :=
    mdifferentiableAt_of_mem_maximalAtlas (A₁.he_max z₁) (A₁.hz_src z₁)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ ζ₀ * w) (A₁.eOf z₁ z₁.1) :=
    (differentiableAt_id.const_mul ζ₀).mdifferentiableAt
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (A₂.eOf z₂).symm (ζ₀ * A₁.eOf z₁ z₁.1) :=
    mdifferentiableAt_symm_of_mem_maximalAtlas (A₂.he_max z₂)
      (by rw [A₁.he_zero z₁, mul_zero, A₂.he_tgt z₂]; exact Metric.mem_ball_self (A₂.hr_pos z₂))
  have hcomp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y ↦ (A₂.eOf z₂).symm (ζ₀ * A₁.eOf z₁ y)) z₁.1 :=
    h3.comp z₁.1 (h2.comp z₁.1 h1)
  refine hcomp.congr_of_eventuallyEq ?_
  have hU_open : IsOpen ((A₁.eOf z₁).source ∩ (A₁.eOf z₁) ⁻¹' Metric.ball (0 : ℂ) r) :=
    (A₁.eOf z₁).continuousOn.isOpen_inter_preimage (A₁.eOf z₁).open_source Metric.isOpen_ball
  have hx_mem : z₁.1 ∈ (A₁.eOf z₁).source ∩ (A₁.eOf z₁) ⁻¹' Metric.ball (0 : ℂ) r :=
    ⟨A₁.hz_src z₁, by rw [mem_preimage, A₁.he_zero z₁]; exact Metric.mem_ball_self hr_pos⟩
  filter_upwards [hU_open.mem_nhds hx_mem] with y hy
  have h1 := hball_eq (A₁.eOf z₁ y) hy.2
  rw [(A₁.eOf z₁).left_inv hy.1] at h1
  exact h1

private theorem mdifferentiable_isoFun (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (isoFun A₁ A₂ φ) := fun x ↦ by
  by_cases hU : ∃ p : P₁, x ∈ W₁.U p
  · obtain ⟨p, hp⟩ := hU
    exact mdifferentiableAt_isoFun_of_mem_U A₁ A₂ φ hp
  · have hx_crit : x ∈ W₁.criticalSet := W₁.mem_criticalSet_iff.mpr fun p hp ↦ hU ⟨p, hp⟩
    by_cases hV : x ∈ V₁
    · exact mdifferentiableAt_isoFun_of_mem_V A₁ A₂ φ hφ ⟨x, hV⟩
    · obtain ⟨d, t, ht, rfl⟩ := A₁.exists_dartTraj_of_mem_criticalSet hx_crit hV
      exact mdifferentiableAt_isoFun_of_dartTraj A₁ A₂ φ hφ d ht

/-- The biholomorphism `X₁ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂` canonically glued from a metric ribbon
graph isomorphism `φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph`. -/
def isoToDiffeomorph (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) :
    X₁ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂ where
  toFun := isoFun A₁ A₂ φ
  invFun := isoFun A₂ A₁ φ.symm
  left_inv := isoFun_leftInv A₁ A₂ φ hφ
  right_inv := fun y ↦ by
    have h := isoFun_leftInv A₂ A₁ φ.symm (isMetricIso_symm hφ) y
    rwa [iso_symm_symm φ] at h
  contMDiff_toFun := (mdifferentiable_isoFun A₁ A₂ φ hφ).contMDiff
  contMDiff_invFun := (mdifferentiable_isoFun A₂ A₁ φ.symm (isMetricIso_symm hφ)).contMDiff

@[simp] theorem isoToDiffeomorph_mem_V (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (z : V₁) :
    isoToDiffeomorph A₁ A₂ φ hφ z.1 =
      (A₂.vertexEquiv (φ.vertexEquiv (A₁.vertexEquiv.symm z))).1 :=
  isoFun_mem_V A₁ A₂ φ z

@[simp] theorem isoToDiffeomorph_pole (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) (p : P₁) :
    isoToDiffeomorph A₁ A₂ φ hφ p.1 =
      (A₂.faceEquiv (φ.faceEquiv (A₁.faceEquiv.symm p))).1 :=
  isoFun_pole A₁ A₂ φ p

@[simp] theorem isoToDiffeomorph_dartTraj (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen)
    (d : A₁.Dart) {t : ℝ} (ht : t ∈ Set.Ioo 0 (A₁.dartLen d)) :
    isoToDiffeomorph A₁ A₂ φ hφ (A₁.dartTraj d t) =
      A₂.dartTraj (A₂.ofD (φ.dart (A₁.toD d))) t :=
  isoFun_dartTraj A₁ A₂ φ hφ d ht

private theorem coeff_witness_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    (W : StrebelWitness q P L) (p : P) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {0}) :
    q.coeff (W.chart p) z = -(((L p.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by
  have hcm := W.chart_mem_maximalAtlas p
  have hcoeff := W.coeff_pullback_φ p z hz
  have hpb := q.coeff_pullback refl_mem_maximalAtlas_one hcm (mem_univ z)
    (W.mapsTo_φ p hz.1)
    ((W.mdiff_φ p _ hz.1).mdifferentiableAt (Metric.isOpen_ball.mem_nhds hz.1))
  have hcomp : ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz.1] with u hu
    exact W.leftInvOn p hu
  have hderiv : deriv ((W.chart p ∘ W.φ p) ∘ (OpenPartialHomeomorph.refl ℂ).symm) z = 1 := by
    rw [hcomp.deriv_eq, deriv_id z]
  have h0 : (OpenPartialHomeomorph.refl ℂ) z = z := rfl
  have h1 : W.chart p (W.φ p z) = z := W.leftInvOn p hz.1
  rw [h0, h1, hderiv, one_pow, mul_one] at hpb
  rw [← hpb, hcoeff]

private theorem tendsto_sectorCoord_I_zero' {k : ℕ} (hk : 0 < k) (j : Fin k) :
    Tendsto (fun t : ℝ ↦ sectorCoord k j (Complex.I * (t : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hnorm : Tendsto (fun t : ℝ ↦ ‖sectorCoord k j (Complex.I * (t : ℂ))‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hev : (fun t : ℝ ↦ ‖sectorCoord k j (Complex.I * (t : ℂ))‖) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t : ℝ ↦ t ^ ((2 : ℝ) / (k : ℝ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [sectorCoord_def, norm_mul, mul_comm Complex.I,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp, Complex.mul_re,
        Complex.log_re, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht),
        show (2 : ℂ) / (k : ℂ) = (((2 : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Real.rpow_def_of_pos ht, mul_comm (Real.log t)]
    have hcont : Tendsto (fun t : ℝ ↦ t ^ ((2 : ℝ) / (k : ℝ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 := (Real.continuousAt_rpow_const (0 : ℝ) ((2 : ℝ) / (k : ℝ))
        (Or.inr (by positivity : (0 : ℝ) ≤ 2 / (k : ℝ)))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      rwa [Real.zero_rpow (by positivity : (2 : ℝ) / (k : ℝ) ≠ 0)] at h0
    exact hcont.congr' hev.symm
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

private theorem dense_union_ringDomains_sdiff_poles (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁) :
    Dense (⋃ p : P₁, W₁.U p \ {p.1}) := by
  rw [dense_iff_inter_open]
  intro S hS ⟨x, hxS⟩
  by_cases hU : ∃ p : P₁, x ∈ W₁.U p
  · obtain ⟨p, hxp⟩ := hU
    by_cases hxp_eq : x = p.1
    · subst hxp_eq
      have hφ0 : ContinuousAt (W₁.φ p) ((0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_zero]
        exact (W₁.mdiff_φ p 0 (Metric.mem_ball_self zero_lt_one)).continuousWithinAt.continuousAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hcont : ContinuousAt (fun t : ℝ ↦ W₁.φ p (t : ℂ)) 0 :=
        hφ0.comp Complex.continuous_ofReal.continuousAt
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), W₁.φ p (t : ℂ) ∈ S :=
        (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (by rw [Complex.ofReal_zero, W₁.φ_zero]; exact hS.mem_nhds hxS)
      obtain ⟨t, htS, htI⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      have ht_b : (t : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg htI.1.le]; exact htI.2
      refine ⟨W₁.φ p (t : ℂ), htS, mem_iUnion.mpr ⟨p, W₁.mapsTo_φ p ht_b, fun h0 ↦ ?_⟩⟩
      have h1 := congrArg (W₁.ψ p) h0
      rw [W₁.leftInvOn p ht_b, W₁.ψ_pole p] at h1
      exact htI.1.ne' (Complex.ofReal_eq_zero.mp h1)
    · exact ⟨x, hxS, mem_iUnion.mpr ⟨p, hxp, hxp_eq⟩⟩
  · have hx_crit : x ∈ W₁.criticalSet := W₁.mem_criticalSet_iff.mpr fun p hp ↦ hU ⟨p, hp⟩
    by_cases hV : x ∈ V₁
    · let z : V₁ := ⟨x, hV⟩
      let d₀ : A₁.Dart := ⟨z, ⟨0, A₁.deg_pos z⟩⟩
      have hsym0 : ContinuousAt (A₁.eOf z).symm 0 :=
        (A₁.eOf z).continuousAt_symm ((A₁.he_tgt z).symm ▸ Metric.mem_ball_self (A₁.hr_pos z))
      have hlim : Tendsto (fun t : ℝ ↦ (A₁.eOf z).symm (sectorCoord (A₁.deg z) d₀.2
          (Complex.I * (t : ℂ)))) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have he0 : (A₁.eOf z).symm 0 = x := by
          rw [← A₁.he_zero z, (A₁.eOf z).left_inv (A₁.hz_src z)]
        exact he0 ▸ hsym0.tendsto.comp (tendsto_sectorCoord_I_zero' (A₁.deg_pos z) d₀.2)
      obtain ⟨t, htS, htI⟩ :=
        ((hlim.eventually (hS.mem_nhds hxS)).and (Ioo_mem_nhdsGT (A₁.rad_pos z))).exists
      have hζ : Complex.I * (t : ℂ) ∈ upperHalfDisk (A₁.rad z) := by
        refine ⟨?_, by simp [htI.1]⟩
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg htI.1.le]
        exact htI.2
      have hspec := A₁.sectorData_spec d₀ hζ
      have hmem_src : (A₁.eOf z).symm (sectorCoord (A₁.deg z) d₀.2 (Complex.I * (t : ℂ))) ∈
          (A₁.eOf z).source :=
        (A₁.eOf z).map_target ((A₁.he_tgt z).symm ▸
          (sectorCoord_mem_ball_sdiff_zero (A₁.deg_ne_zero z) d₀.2 (A₁.hr_pos z) hζ).1)
      refine ⟨_, htS, mem_iUnion.mpr ⟨A₁.pSec d₀, hspec.1, fun h0 ↦ ?_⟩⟩
      exact A₁.he_poles z hmem_src (h0.symm ▸ (A₁.pSec d₀).2)
    · obtain ⟨d, t, ht, rfl⟩ := A₁.exists_dartTraj_of_mem_criticalSet hx_crit hV
      obtain ⟨_, _, r, e, hr, hmax, hsrc, he0, htgt, hpol, hc, hloc⟩ :=
        A₁.dartTraj_isRegularTraj d t ht
      have hside := (A₁.dartTraj_side_data d t ht hr hmax hsrc he0 htgt hpol hc hloc).1
      have hlim_I : Tendsto (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h : ContinuousAt (fun ε : ℝ ↦ Complex.I * (ε : ℂ)) 0 :=
          continuousAt_const.mul Complex.continuous_ofReal.continuousAt
        simpa using h.tendsto.mono_left nhdsWithin_le_nhds
      have hlim : Tendsto (fun ε : ℝ ↦ e.symm (Complex.I * (ε : ℂ)))
          (𝓝[>] (0 : ℝ)) (𝓝 (A₁.dartTraj d t)) := by
        have h0 : e.symm 0 = A₁.dartTraj d t := by rw [← he0, e.left_inv hsrc]
        exact h0 ▸ (e.continuousAt_symm (htgt.symm ▸ Metric.mem_ball_self hr)).tendsto.comp hlim_I
      obtain ⟨ε, hεS, hεI⟩ :=
        ((hlim.eventually (hS.mem_nhds hxS)).and (Ioo_mem_nhdsGT hr)).exists
      have hε_b : Complex.I * (ε : ℂ) ∈ Metric.ball (0 : ℂ) r := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hεI.1.le]
        exact hεI.2
      have hs := hside _ hε_b (by simp [hεI.1])
      refine ⟨_, hεS, mem_iUnion.mpr ⟨A₁.pSec d, hs.1, fun h0 ↦ ?_⟩⟩
      exact hpol (e.map_target (htgt.symm ▸ hε_b)) (h0.symm ▸ (A₁.pSec d).2)

/-- The glued biholomorphism `isoToDiffeomorph A₁ A₂ φ hφ` pulls back `q₂` identically to `q₁`. -/
theorem pullback_isoToDiffeomorph (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) :
    q₂.pullback (isoToDiffeomorph A₁ A₂ φ hφ) = q₁ := by
  let e := isoToDiffeomorph A₁ A₂ φ hφ
  have hU_eq : ∀ (p : P₁) (y : X₁), y ∈ W₁.U p \ {p.1} → (q₂.pullback e) y = q₁ y := by
    intro p y ⟨hyU, hyne⟩
    have hw_b : W₁.ψ p y ∈ Metric.ball (0 : ℂ) 1 := W₁.mapsTo_ψ p hyU
    have hw0 : W₁.ψ p y ≠ 0 := fun h0 ↦ hyne ((W₁.ψ_eq_zero_iff hyU).mp h0)
    have hph_ne : isoPhaseRatio A₁ A₂ φ p ≠ 0 := isoPhaseRatio_ne_zero A₁ A₂ φ p
    have hphw_b : isoPhaseRatio A₁ A₂ φ p * W₁.ψ p y ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_isoPhaseRatio A₁ A₂ φ p, one_mul]
      exact mem_ball_zero_iff.mp hw_b
    have he_y : e y = W₂.φ (isoPole A₁ A₂ φ p) (isoPhaseRatio A₁ A₂ φ p * W₁.ψ p y) :=
      isoFun_mem_U A₁ A₂ φ hyU
    have hpb := q₂.coeff_pullback (W₁.chart_mem_maximalAtlas p)
      (W₂.chart_mem_maximalAtlas (isoPole A₁ A₂ φ p)) hyU (by rw [he_y]; exact W₂.mapsTo_φ _ hphw_b)
      (e.contMDiff.mdifferentiable (by simp) y)
    have hcomp : ((W₂.chart (isoPole A₁ A₂ φ p) ∘ e) ∘ (W₁.chart p).symm) =ᶠ[𝓝 (W₁.ψ p y)]
        fun w ↦ isoPhaseRatio A₁ A₂ φ p * w := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hw_b] with w hw
      have hphw : isoPhaseRatio A₁ A₂ φ p * w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_isoPhaseRatio A₁ A₂ φ p, one_mul]
        exact mem_ball_zero_iff.mp hw
      change W₂.ψ (isoPole A₁ A₂ φ p) (isoFun A₁ A₂ φ (W₁.φ p w)) = isoPhaseRatio A₁ A₂ φ p * w
      rw [isoFun_mem_U A₁ A₂ φ (W₁.mapsTo_φ p hw), W₁.leftInvOn p hw, W₂.leftInvOn _ hphw]
    have hderiv : deriv ((W₂.chart (isoPole A₁ A₂ φ p) ∘ e) ∘ (W₁.chart p).symm) (W₁.ψ p y) =
        isoPhaseRatio A₁ A₂ φ p := by
      rw [hcomp.deriv_eq]
      exact ((hasDerivAt_id (W₁.ψ p y)).const_mul (isoPhaseRatio A₁ A₂ φ p)).congr_deriv
        (mul_one _) |>.deriv
    have hcoeff_eq : (q₂.pullback e).coeff (W₁.chart p) (W₁.ψ p y) =
        q₁.coeff (W₁.chart p) (W₁.ψ p y) := by
      have hchart2 : W₂.chart (isoPole A₁ A₂ φ p) (e y) = isoPhaseRatio A₁ A₂ φ p * W₁.ψ p y := by
        rw [he_y]; exact W₂.leftInvOn _ hphw_b
      rw [StrebelWitness.chart_apply, hchart2, hderiv] at hpb
      rw [hpb, coeff_witness_chart W₂ (isoPole A₁ A₂ φ p) ⟨hphw_b, mul_ne_zero hph_ne hw0⟩,
        coeff_witness_chart W₁ p ⟨hw_b, hw0⟩, L_isoPole A₁ A₂ φ hφ p]
      field_simp [hph_ne, hw0]
    have hc1 := (q₂.pullback e).coeff_smul_mvfderiv_sq (W₁.chart_mem_maximalAtlas p)
      (z := W₁.ψ p y) hw_b
    have hc2 := q₁.coeff_smul_mvfderiv_sq (W₁.chart_mem_maximalAtlas p)
      (z := W₁.ψ p y) hw_b
    have hsym : (W₁.chart p).symm (W₁.ψ p y) = y := W₁.rightInvOn p hyU
    rw [hsym] at hc1 hc2
    rw [← hc1, ← hc2, hcoeff_eq]
  funext x
  by_cases hxP : x ∈ P₁
  · have hexP : e x ∈ P₂ := by
      rw [isoToDiffeomorph_pole A₁ A₂ φ hφ ⟨x, hxP⟩]
      exact (A₂.faceEquiv (φ.faceEquiv (A₁.faceEquiv.symm ⟨x, hxP⟩))).2
    rw [hq₁.apply_eq_zero hxP]
    exact ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by
      simp only [QuadraticDifferential.pullback_apply]
      rw [hq₂.apply_eq_zero hexP]; rfl
  · have hex_notP : e x ∉ P₂ := fun hexP ↦ by
      let p₂ : P₂ := ⟨e x, hexP⟩
      let p₁ : P₁ := A₁.faceEquiv (φ.faceEquiv.symm (A₂.faceEquiv.symm p₂))
      have he_p₁ : e p₁.1 = e x := by
        rw [isoToDiffeomorph_pole A₁ A₂ φ hφ p₁]
        simp [p₁, p₂]
      exact hxP (e.injective he_p₁ ▸ p₁.2)
    let c := chartAt ℂ x
    have hc_cont : ContinuousAt c x := c.continuousAt (mem_chart_source ℂ x)
    have hcont₁ : ContinuousAt (fun y ↦ q₁.coeff c (c y)) x := by
      have ha₁ : AnalyticAt ℂ (q₁.coeff c) (c x) :=
        (QuadraticDifferential.holomorphicAt_def q₁ x).1 (hq₁.holomorphicAt_of_notMem hxP)
      exact ha₁.continuousAt.comp hc_cont
    have hcont₂ : ContinuousAt (fun y ↦ (q₂.pullback e).coeff c (c y)) x := by
      have hev := q₂.coeff_pullback_eventuallyEq (φ := e) (x := x)
        (Filter.Eventually.of_forall fun y ↦ e.contMDiff.mdifferentiable (by simp) y)
      let g : ℂ → ℂ := (chartAt ℂ (e x) ∘ e) ∘ c.symm
      let U : Set ℂ := c.target ∩ c.symm ⁻¹' (e ⁻¹' (chartAt ℂ (e x)).source)
      have hU_open : IsOpen U :=
        c.continuousOn_symm.isOpen_inter_preimage c.open_target
          ((chartAt ℂ (e x)).open_source.preimage e.continuous)
      have hcx_U : c x ∈ U :=
        ⟨c.map_source (mem_chart_source ℂ x), by
          rw [mem_preimage, mem_preimage, c.left_inv (mem_chart_source ℂ x)]
          exact mem_chart_source ℂ (e x)⟩
      have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦ by
        have hm1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm z :=
          mdifferentiableAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz.1
        have hm2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (c.symm z) :=
          e.contMDiff.mdifferentiable (by simp) _
        have hm3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (e x)) (e (c.symm z)) :=
          mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (e x)) hz.2
        exact ((hm3.comp _ hm2).comp z hm1).differentiableAt.differentiableWithinAt
      have hg_an : AnalyticAt ℂ g (c x) := hg_diff.analyticAt (hU_open.mem_nhds hcx_U)
      have ha₂ : AnalyticAt ℂ (q₂.coeff (chartAt ℂ (e x))) (g (c x)) := by
        have hgx : g (c x) = chartAt ℂ (e x) (e x) := by
          dsimp only [g, Function.comp_apply]; rw [c.left_inv (mem_chart_source ℂ x)]
        rw [hgx]
        exact (QuadraticDifferential.holomorphicAt_def q₂ (e x)).1
          (hq₂.holomorphicAt_of_notMem hex_notP)
      have hprod_cont : ContinuousAt ((q₂.coeff (chartAt ℂ (e x)) ∘ g) * (deriv g) ^ 2) (c x) :=
        (ha₂.continuousAt.comp hg_an.continuousAt).mul (hg_an.deriv.continuousAt.pow 2)
      have hpb_cont : ContinuousAt ((q₂.pullback e).coeff c) (c x) :=
        hprod_cont.congr hev.symm
      exact hpb_cont.comp hc_cont
    have hcoeff_x : (q₂.pullback e).coeff c (c x) = q₁.coeff c (c x) := by
      by_contra hne
      obtain ⟨U₂, U₁, hU₂, hU₁, hx₂, hx₁, hdisj⟩ := t2_separation hne
      have hnhd : ((fun y ↦ (q₂.pullback e).coeff c (c y)) ⁻¹' U₂ ∩
          (fun y ↦ q₁.coeff c (c y)) ⁻¹' U₁) ∩ c.source ∈ 𝓝 x :=
        Filter.inter_mem
          (Filter.inter_mem (hcont₂.preimage_mem_nhds (hU₂.mem_nhds hx₂))
            (hcont₁.preimage_mem_nhds (hU₁.mem_nhds hx₁)))
          (c.open_source.mem_nhds (mem_chart_source ℂ x))
      obtain ⟨V, hV_sub, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hnhd
      obtain ⟨y, hyV, hyU⟩ :=
        dense_iff_inter_open.mp A₁.dense_union_ringDomains_sdiff_poles V hV_open ⟨x, hxV⟩
      obtain ⟨p, hyp⟩ := mem_iUnion.mp hyU
      have hy_eq : (q₂.pullback e) y = q₁ y := hU_eq p y hyp
      have hy_c : y ∈ c.source := (hV_sub hyV).2
      have hy_eq' : (q₂.pullback e) (c.symm (c y)) = q₁ (c.symm (c y)) := by
        rw [c.left_inv hy_c]; exact hy_eq
      have hcy : (q₂.pullback e).coeff c (c y) = q₁.coeff c (c y) := by
        rw [QuadraticDifferential.coeff_def, QuadraticDifferential.coeff_def, hy_eq']
      have h1 : (q₂.pullback e).coeff c (c y) ∈ U₂ := (hV_sub hyV).1.1
      have h2 : q₁.coeff c (c y) ∈ U₁ := (hV_sub hyV).1.2
      rw [← hcy] at h2
      exact Set.disjoint_left.mp hdisj h1 h2
    have hc1 := (q₂.pullback e).coeff_smul_mvfderiv_sq (chart_mem_maximalAtlas x)
      (z := c x) (c.map_source (mem_chart_source ℂ x))
    have hc2 := q₁.coeff_smul_mvfderiv_sq (chart_mem_maximalAtlas x)
      (z := c x) (c.map_source (mem_chart_source ℂ x))
    rw [c.left_inv (mem_chart_source ℂ x)] at hc1 hc2
    rw [← hc1, ← hc2, hcoeff_x]

/-- General conformal rigidity: a metric ribbon graph isomorphism between two critical atlases
induces a biholomorphism pulling back `q₂` to `q₁` and matching vertices and poles. -/
theorem exists_biholomorph_of_metricIso (A₁ : CriticalAtlas hq₁ hP₁ W₁ V₁)
    (A₂ : CriticalAtlas hq₂ hP₂ W₂ V₂) (φ : A₁.toRibbonGraph.Iso A₂.toRibbonGraph)
    (hφ : PaperLib.RibbonGraph.Iso.IsMetricIso φ A₁.edgeLen A₂.edgeLen) :
    ∃ e : X₁ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ X₂,
      q₂.pullback e = q₁ ∧
      (∀ z : V₁, e z.1 = (A₂.vertexEquiv (φ.vertexEquiv (A₁.vertexEquiv.symm z))).1) ∧
      (∀ p : P₁, e p.1 = (A₂.faceEquiv (φ.faceEquiv (A₁.faceEquiv.symm p))).1) :=
  ⟨isoToDiffeomorph A₁ A₂ φ hφ, pullback_isoToDiffeomorph A₁ A₂ φ hφ,
    isoToDiffeomorph_mem_V A₁ A₂ φ hφ, isoToDiffeomorph_pole A₁ A₂ φ hφ⟩

end CriticalAtlas

end GeneralGluing

/-! ### 3. Möbius Equivalence iff Metric Ribbon Isomorphism on `OnePoint ℂ` (C2) -/

section SphereRigidity

private theorem zeroFinset_pullback_diffeomorph
    {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    (hq : q.IsStrebelOn P L)
    (e : OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :
    (q.pullback e).zeroFinset = q.zeroFinset.map e.symm.toEquiv.toEmbedding := by
  classical
  have hq' := hq.pullback_diffeomorph e
  ext y
  rw [QuadraticDifferential.mem_zeroFinset_iff hq'.meromorphicAt hq'.order_ne_top,
    order_pullback_diffeomorph e (hq.meromorphicAt (e y)),
    Finset.mem_map]
  constructor
  · intro hy
    refine ⟨e y, (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hy,
      ?_⟩
    exact e.symm_apply_apply y
  · rintro ⟨x, hx, rfl⟩
    have h1 := (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hx
    simpa [e.apply_symm_apply] using h1

private theorem areMetricIso_of_V_eq {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    {q : QuadraticDifferential X} {P : Finset X} {L : X → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card} {W : StrebelWitness q P L}
    {V₁ V₂ : Finset X} (hV : V₁ = V₂)
    (A₁ : CriticalAtlas hq hP W V₁) (A₂ : CriticalAtlas hq hP W V₂) :
    PaperLib.RibbonGraph.AreMetricIso A₁.toRibbonGraph A₁.edgeLen
      A₂.toRibbonGraph A₂.edgeLen := by
  subst hV
  exact A₁.areMetricIso_of_criticalAtlas A₂

/-- **Conjunct (C2)** of `IsSphereStrebelRibbonCorrespondence`: two Strebel quadratic
differentials on `OnePoint ℂ` with at least `3` poles have metric-isomorphic critical ribbon
graphs if and only if they are Möbius-equivalent. -/
theorem sphereCriticalGraph_areMetricIso_iff_isMobiusEquiv
    (q₁ q₂ : QuadraticDifferential (OnePoint ℂ)) (P₁ P₂ : Finset (OnePoint ℂ))
    (L₁ L₂ : OnePoint ℂ → ℝ)
    (hP₁ : 3 ≤ P₁.card) (hq₁ : q₁.IsStrebelOn P₁ L₁)
    (hP₂ : 3 ≤ P₂.card) (hq₂ : q₂.IsStrebelOn P₂ L₂) :
    PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q₁) (sphereCriticalLength q₁)
        (sphereCriticalGraph q₂) (sphereCriticalLength q₂) ↔
      q₁.IsMobiusEquiv q₂ := by
  let W₁ : StrebelWitness q₁ P₁ L₁ := hq₁.nonempty_witness.some
  have hcrit₁ : (q₁.zeroFinset : Set (OnePoint ℂ)) ⊆ W₁.criticalSet := fun _ hz ↦
    W₁.zero_mem_criticalSet hq₁
      ((QuadraticDifferential.mem_zeroFinset_iff hq₁.meromorphicAt hq₁.order_ne_top).mp hz)
  let A₁ : CriticalAtlas hq₁ hP₁ W₁ q₁.zeroFinset :=
    (CriticalAtlas.nonempty hq₁ hP₁ W₁ (Finset.Subset.refl _) hcrit₁).some
  let W₂ : StrebelWitness q₂ P₂ L₂ := hq₂.nonempty_witness.some
  have hcrit₂ : (q₂.zeroFinset : Set (OnePoint ℂ)) ⊆ W₂.criticalSet := fun _ hz ↦
    W₂.zero_mem_criticalSet hq₂
      ((QuadraticDifferential.mem_zeroFinset_iff hq₂.meromorphicAt hq₂.order_ne_top).mp hz)
  let A₂ : CriticalAtlas hq₂ hP₂ W₂ q₂.zeroFinset :=
    (CriticalAtlas.nonempty hq₂ hP₂ W₂ (Finset.Subset.refl _) hcrit₂).some
  constructor
  · intro hiso
    have hA : PaperLib.RibbonGraph.AreMetricIso
        A₁.toRibbonGraph A₁.edgeLen A₂.toRibbonGraph A₂.edgeLen :=
      (sphereCriticalGraph_areMetricIso_atlas A₁).symm.trans
        (hiso.trans (sphereCriticalGraph_areMetricIso_atlas A₂))
    obtain ⟨φ, hφ⟩ := (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp hA
    let e := CriticalAtlas.isoToDiffeomorph A₂ A₁ φ.symm (isMetricIso_symm hφ)
    have hpb : q₁.pullback e = q₂ :=
      CriticalAtlas.pullback_isoToDiffeomorph A₂ A₁ φ.symm (isMetricIso_symm hφ)
    obtain ⟨g, hg⟩ := biholomorph_onePoint_is_mobius e
    exact ⟨g, by rw [← hpb, hg]⟩
  · rintro ⟨g, rfl⟩
    let e := mobiusDiffeomorph g
    have hZeq : (q₁.pullback e).zeroFinset = q₁.zeroFinset.map e.symm.toEquiv.toEmbedding :=
      zeroFinset_pullback_diffeomorph hq₁ e
    have hcrit' : ((q₁.zeroFinset.map e.symm.toEquiv.toEmbedding : Finset (OnePoint ℂ)) :
        Set (OnePoint ℂ)) ⊆ W₂.criticalSet := hZeq ▸ hcrit₂
    have hsub' : (q₁.pullback e).zeroFinset ⊆ q₁.zeroFinset.map e.symm.toEquiv.toEmbedding :=
      hZeq.le
    let A₂' : CriticalAtlas hq₂ hP₂ W₂ (q₁.zeroFinset.map e.symm.toEquiv.toEmbedding) :=
      (CriticalAtlas.nonempty hq₂ hP₂ W₂ hsub' hcrit').some
    have h1 : PaperLib.RibbonGraph.AreMetricIso A₂'.toRibbonGraph A₂'.edgeLen
        A₁.toRibbonGraph A₁.edgeLen :=
      A₁.areMetricIso_pullback e A₂'
    have h2 : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph (q₁.pullback e))
        (sphereCriticalLength (q₁.pullback e)) A₂'.toRibbonGraph A₂'.edgeLen :=
      (sphereCriticalGraph_areMetricIso_atlas A₂).trans (areMetricIso_of_V_eq hZeq A₂ A₂')
    exact (sphereCriticalGraph_areMetricIso_atlas A₁).trans (h1.symm.trans h2.symm)

end SphereRigidity

end TauCeti.RiemannSurface

module

public import PaperLib.Geometry.Contact.Submanifold
public import TauCeti.Geometry.Contact.Gray
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.ODE.Straightening
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Contact.Symplectization.Linear
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Symplectic.Darboux.Basic
import TauCeti.Geometry.Symplectic.Darboux.EuclideanBasis

/-!
# Contact Darboux Coordinates, Reeb Straightening, and Gray Stability

This module develops strict and conformal manifold Contact Darboux coordinate charts with
simultaneous Reeb vector field straightening, two-endpoint global Gray stability diffeotopies on
compact manifolds, and strict-contactomorphism invariance of contact action, Reeb integral curves,
and periodic Reeb orbits under standard Lean axioms:

1. **Strict and conformal manifold Contact Darboux charts and Reeb straightening**: around any
   interior point (and every point of a boundaryless manifold) of a smooth $(2n + 1)$-dimensional
   contact manifold $(Y, \alpha)$, existence of centered smooth partial diffeomorphisms into
   $\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}$ pulling the standard contact form
   $dz - \langle p, dq \rangle$ back strictly to $\alpha$, straightening the Reeb vector field
   $R_\alpha$ to $(0, 0, 1)$, and identifying the contact hyperplane distribution $\ker \alpha$
   with the standard contact distribution.
2. **Global Gray stability diffeotopies and two-endpoint stability**: packaging Gray's stability
   flow on a compact boundaryless Hausdorff finite-dimensional smooth manifold $Y$ into a smooth
   `Diffeotopy I ∞ Y`, together with smooth-transition reparametrization for families on $[0, 1]$
   and straight-line convex-combination stability fixing points where
   $\ker \alpha_1 = \ker \alpha_0$.
3. **Strict contactomorphism invariance of Reeb dynamics**: preservation of path integrals
   $\int_a^b \gamma^* \alpha$, global Reeb integral curves, $T$-periodic Reeb orbits, and the
   prescribed-period Reeb orbit existence predicate along strict contactomorphisms.

## Main declarations

- `PaperLib.Geometry.SymplecticContact.IsContactForm` Darboux charts:
  `exists_strictDarbouxChart_of_isInteriorPoint`, `exists_strictDarbouxChart`,
  `exists_conformalDarbouxChart_of_isInteriorPoint`, `exists_conformalDarbouxChart`.
- `Contact.grayDiffeotopy`,
  `Contact.preservesCoorientation_grayDiffeotopy_timeSlice`,
  `Contact.preservesCoorientation_grayDiffeotopy_final`,
  `Contact.grayDiffeotopy_timeSlice_eq_self`,
  `Contact.exists_diffeotopy_preservesCoorientation_of_family`,
  `Contact.exists_diffeotopy_preservesCoorientation_of_segment`.
- `Diffeomorph.IsStrictContactomorphism.pathIntegral_comp`,
  `Diffeomorph.IsStrictContactomorphism.isMIntegralCurve_reebVectorField_comp`,
  `Diffeomorph.IsStrictContactomorphism.isMIntegralCurve_reebVectorField_comp_iff`,
  `Diffeomorph.IsStrictContactomorphism.isMIntegralCurve_and_periodic_comp_iff`,
  `Diffeomorph.IsStrictContactomorphism.exists_periodic_reebIntegralCurve_iff`.

## References

* G. Darboux, *Sur le problème de Pfaff*, Bull. Sci. Math. (2) **6** (1882), 14–36, 49–68.
* J. W. Gray, *Some global properties of contact structures*, Ann. of Math. (2) **69** (1959),
  421–450.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics
  **109**, Cambridge University Press, 2008.
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold

/-! ### 1. Manifold Contact Darboux Charts and Two-Endpoint Gray Stability -/

namespace PaperLib.Geometry.SymplecticContact

open TauCeti.SmoothForm

section ContactDarboux

private lemma partialDiffeomorph_fderiv_inv {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (ψ : PartialDiffeomorph 𝓘(ℝ, G₁) 𝓘(ℝ, G₂) G₁ G₂ ∞) :
    (∀ p ∈ ψ.source,
      (fderiv ℝ ψ.toPartialEquiv.symm (ψ p)).comp (fderiv ℝ ψ p) = .id ℝ G₁) ∧
    ∀ q ∈ ψ.target,
      (fderiv ℝ ψ (ψ.toPartialEquiv.symm q)).comp (fderiv ℝ ψ.toPartialEquiv.symm q) =
        .id ℝ G₂ := by
  let g : G₂ → G₁ := ψ.toPartialEquiv.symm
  have hg : ContDiffOn ℝ ∞ g ψ.target := contMDiffOn_iff_contDiffOn.1 ψ.contMDiffOn_invFun
  have hψ : ContDiffOn ℝ ∞ ψ ψ.source := contMDiffOn_iff_contDiffOn.1 ψ.contMDiffOn_toFun
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · have hd_ψ := (hψ.contDiffAt (ψ.open_source.mem_nhds hp)).differentiableAt (by simp)
    have hd_g := (hg.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source hp))).differentiableAt
      (by simp)
    have hev : (g ∘ ψ) =ᶠ[𝓝 p] id := by
      filter_upwards [ψ.open_source.mem_nhds hp] with z hz using ψ.left_inv hz
    exact (fderiv_comp p hd_g hd_ψ).symm.trans (hev.fderiv_eq.trans fderiv_id)
  · have hd_g := (hg.contDiffAt (ψ.open_target.mem_nhds hq)).differentiableAt (by simp)
    have hd_ψ := (hψ.contDiffAt (ψ.open_source.mem_nhds (ψ.map_target hq))).differentiableAt
      (by simp)
    have hev : (ψ ∘ g) =ᶠ[𝓝 q] id := by
      filter_upwards [ψ.open_target.mem_nhds hq] with z hz using ψ.right_inv hz
    exact (fderiv_comp q hd_ψ hd_g).symm.trans (hev.fderiv_eq.trans fderiv_id)

private lemma extDeriv_comp_pullback_open {G₁ G₂ : Type*}
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    {α : G₂ → G₂ [⋀^Fin 1]→L[ℝ] ℝ} {g : G₁ → G₂} {S : Set G₁} {T : Set G₂}
    (hS : IsOpen S) (hT : IsOpen T) (hα : ContDiffOn ℝ ∞ α T) (hg : ContDiffOn ℝ ∞ g S)
    (hm : MapsTo g S T) {q : G₁} (hq : q ∈ S) :
    extDeriv (fun y ↦ (α (g y)).compContinuousLinearMap (fderiv ℝ g y)) q =
      (extDeriv α (g q)).compContinuousLinearMap (fderiv ℝ g q) := by
  have hpull := extDerivWithin_pullback_of_preimage_mem_nhdsWithin (𝕜 := ℝ) (r := ∞)
    (s := S) (t := T) (x := q)
    (((hα.contDiffAt (hT.mem_nhds (hm hq))).differentiableAt (by simp)).differentiableWithinAt)
    (hg q hq) (by simp) hS.uniqueDiffOn (subset_closure (hS.interior_eq.symm ▸ hq)) hq
    (nhdsWithin_le_nhds ((hg.continuousOn.continuousAt (hS.mem_nhds hq)).preimage_mem_nhds
      (hT.mem_nhds (hm hq))))
  have heq : (fun y ↦ (α (g y)).compContinuousLinearMap (fderivWithin ℝ g S y)) =ᶠ[𝓝[S] q]
      fun y ↦ (α (g y)).compContinuousLinearMap (fderiv ℝ g y) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [hS.mem_nhds hq] with y hy
    simp only [fderivWithin_of_isOpen hS hy]
  rw [← extDerivWithin_of_isOpen hS hq,
    ← heq.extDerivWithin_eq (by simp only [fderivWithin_of_isOpen hS hq]), hpull,
    extDerivWithin_of_isOpen hT (hm hq), fderivWithin_of_isOpen hS hq]

private lemma exists_cle_prod_real_apply_eq_snd_one {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {u : B × ℝ} (hu : u ≠ 0) :
    ∃ L : (B × ℝ) ≃L[ℝ] B × ℝ, L u = (0, 1) := by
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu
  have hker_dim : finrank ℝ (LinearMap.ker ℓ.toLinearMap) = finrank ℝ B := by
    have h1 : finrank ℝ (LinearMap.ker ℓ.toLinearMap) + 1 = finrank ℝ (B × ℝ) :=
      Module.Dual.finrank_ker_add_one_of_ne_zero fun h0 ↦ by
        have h01 : (0 : ℝ) = 1 := (congrArg (fun f : (B × ℝ) →ₗ[ℝ] ℝ ↦ f u) h0).symm.trans hℓ
        norm_num at h01
    rw [Module.finrank_prod, Module.finrank_self] at h1; omega
  let eK : LinearMap.ker ℓ.toLinearMap ≃L[ℝ] B :=
    (LinearEquiv.ofFinrankEq (LinearMap.ker ℓ.toLinearMap) B hker_dim).toContinuousLinearEquiv
  have hproj (x : B × ℝ) : x - ℓ x • u ∈ LinearMap.ker ℓ.toLinearMap := by
    simp [LinearMap.mem_ker, hℓ]
  let fLin : (B × ℝ) →ₗ[ℝ] B × ℝ :=
    { toFun x := (eK ⟨x - ℓ x • u, hproj x⟩, ℓ x)
      map_add' x y := Prod.ext (by
        have hs : (⟨x + y - ℓ (x + y) • u, hproj (x + y)⟩ : LinearMap.ker ℓ.toLinearMap) =
            ⟨x - ℓ x • u, hproj x⟩ + ⟨y - ℓ y • u, hproj y⟩ := by
          ext1; simp [map_add, add_smul]; abel
        exact (congrArg eK hs).trans (map_add eK _ _)) (map_add ℓ x y)
      map_smul' c x := Prod.ext (by
        have hs : (⟨c • x - ℓ (c • x) • u, hproj (c • x)⟩ : LinearMap.ker ℓ.toLinearMap) =
            c • ⟨x - ℓ x • u, hproj x⟩ := by ext1; simp [smul_sub, mul_smul]
        exact (congrArg eK hs).trans (map_smul eK c _)) (map_smul ℓ c x) }
  let gLin : (B × ℝ) →ₗ[ℝ] B × ℝ :=
    { toFun p := (eK.symm p.1 : B × ℝ) + p.2 • u
      map_add' p q := by simp [add_smul]; abel
      map_smul' c p := by simp [smul_add, mul_smul] }
  have hleft : LeftInverse gLin fLin := fun x ↦ by dsimp [fLin, gLin]; simp
  have hright : RightInverse gLin fLin := fun ⟨b, c⟩ ↦ by
    have hk : ℓ (eK.symm b : B × ℝ) = 0 := (eK.symm b).2
    have hℓ_g : ℓ ((eK.symm b : B × ℝ) + c • u) = c := by simp [hk, hℓ]
    refine Prod.ext ?_ hℓ_g
    dsimp [fLin, gLin]
    have hs : (⟨((eK.symm b : B × ℝ) + c • u) - ℓ ((eK.symm b : B × ℝ) + c • u) • u,
        hproj _⟩ : LinearMap.ker ℓ.toLinearMap) = eK.symm b := by ext1; simp [hℓ_g]
    rw [hs, eK.apply_symm_apply]
  refine ⟨(LinearEquiv.mk fLin gLin hleft hright).toContinuousLinearEquiv, Prod.ext ?_ hℓ⟩
  change eK ⟨u - ℓ u • u, hproj u⟩ = 0
  have hz : (⟨u - ℓ u • u, hproj u⟩ : LinearMap.ker ℓ.toLinearMap) = 0 := by ext1; simp [hℓ]
  rw [hz, map_zero]

private lemma exists_flat_reeb_field {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {α₀ : G → G [⋀^Fin 1]→L[ℝ] ℝ} {W : Set G}
    (hW : IsOpen W) (h0W : (0 : G) ∈ W) (hα₀ : ContDiffOn ℝ ∞ α₀ W)
    (hc : IsContactFormAt (I := 𝓘(ℝ, G)) α₀ 0) :
    ∃ (W₁ : Set G) (R₀ : G → G), IsOpen W₁ ∧ (0 : G) ∈ W₁ ∧ W₁ ⊆ W ∧
      ContDiffOn ℝ ∞ R₀ W₁ ∧ (∀ z ∈ W₁, α₀ z ![R₀ z] = 1) ∧
      ∀ z ∈ W₁, ∀ w : G, extDeriv α₀ z ![R₀ z, w] = 0 := by
  let _ : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  let B : G → (ℝ × G) →L[ℝ] (ℝ × G) →L[ℝ] ℝ :=
    fun z ↦ (α₀ z).symplectizationFormCLM (extDeriv α₀ z)
  have hB : ContDiffOn ℝ ∞ B W :=
    ContDiffOn.symplectizationFormCLM hα₀ (contDiffOn_extDeriv hα₀ hW (by simp))
  let U : Set G := {z ∈ W | (B z).IsInvertible}
  have hUW : U ⊆ W := fun _ hz ↦ hz.1
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz ↦ Filter.inter_mem (hW.mem_nhds hz.1)
    ((hB.continuousOn.continuousAt (hW.mem_nhds hz.1))
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hz.2))
  have h0U : (0 : G) ∈ U := ⟨h0W, hc.isInvertible_symplectizationFormCLM⟩
  let X : G → ℝ × G := fun z ↦ (B z).inverse (-ContinuousLinearMap.fst ℝ ℝ G)
  have hinv : ContDiffOn ℝ ∞ (fun z ↦ (B z).inverse) U := fun z hz ↦
    hz.2.contDiffAt_map_inverse.comp_contDiffWithinAt z ((hB.mono hUW) z hz)
  have hX : ContDiffOn ℝ ∞ X U := hinv.clm_apply contDiffOn_const
  have hXeq (z : G) (hz : z ∈ U) (p : ℝ × G) : B z (X z) p = -p.1 :=
    congrArg (fun L : (ℝ × G) →L[ℝ] ℝ ↦ L p) (hz.2.inverse_apply_eq.mp rfl).symm
  let R₀ : G → G := fun z ↦ (X z).2
  have h1 (z : G) (hz : z ∈ U) : α₀ z ![R₀ z] = 1 := by
    have heq := hXeq z hz (1, 0)
    simp only [B, ContinuousAlternatingMap.symplectizationFormCLM_apply] at heq
    have h0a : α₀ z ![(0 : G)] = 0 := (α₀ z).map_coord_zero 0 rfl
    have h0d : extDeriv α₀ z ![R₀ z, 0] = 0 := (extDeriv α₀ z).map_coord_zero 1 rfl
    dsimp [R₀] at h0d ⊢; rw [h0a, h0d] at heq; linarith
  refine ⟨U, R₀, hU, h0U, hUW, contDiff_snd.comp_contDiffOn hX, h1, fun z hz w ↦ ?_⟩
  have hσ : (X z).1 = 0 := by
    have heq := hXeq z hz (0, R₀ z)
    simp only [B, ContinuousAlternatingMap.symplectizationFormCLM_apply] at heq
    have hself : extDeriv α₀ z ![R₀ z, R₀ z] = 0 :=
      (extDeriv α₀ z).map_eq_zero_of_eq ![R₀ z, R₀ z] (by simp) Fin.zero_ne_one
    have h1z := h1 z hz
    dsimp [R₀] at heq h1z hself; rw [h1z, hself] at heq; linarith
  have heq := hXeq z hz (0, w)
  simp only [B, ContinuousAlternatingMap.symplectizationFormCLM_apply] at heq
  dsimp [R₀]; rw [hσ] at heq; linarith

private lemma exists_straightened_reeb_slice {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] {α₀ : (B × ℝ) → (B × ℝ) [⋀^Fin 1]→L[ℝ] ℝ}
    {W : Set (B × ℝ)} (hW : IsOpen W) (h0W : (0 : B × ℝ) ∈ W)
    (hα₀ : ContDiffOn ℝ ∞ α₀ W) (hc : IsContactFormAt (I := 𝓘(ℝ, B × ℝ)) α₀ 0) :
    ∃ (ψ₁ : PartialDiffeomorph 𝓘(ℝ, B × ℝ) 𝓘(ℝ, B × ℝ) (B × ℝ) (B × ℝ) ∞) (ε : ℝ)
      (β : B → B [⋀^Fin 1]→L[ℝ] ℝ) (R₀ : (B × ℝ) → B × ℝ),
      0 < ε ∧ (0 : B × ℝ) ∈ ψ₁.source ∧ ψ₁ 0 = 0 ∧ ψ₁.source ⊆ W ∧
      ball (0 : B) ε ×ˢ ball (0 : ℝ) ε ⊆ ψ₁.target ∧
      ContDiffOn ℝ ∞ β (ball 0 ε) ∧
      (∀ u : B, (∀ v : B, extDeriv β 0 ![u, v] = 0) → u = 0) ∧
      (∀ p ∈ ψ₁.source, α₀ p ![R₀ p] = 1 ∧ (∀ w, extDeriv α₀ p ![R₀ p, w] = 0) ∧
        fderiv ℝ ψ₁ p (R₀ p) = (0, 1)) ∧
      ∀ p ∈ ψ₁.source, ψ₁ p ∈ ball (0 : B) ε ×ˢ ball (0 : ℝ) ε →
        ∀ w : B × ℝ, α₀ p ![w] =
          β (ψ₁ p).1 ![(fderiv ℝ ψ₁ p w).1] + (fderiv ℝ ψ₁ p w).2 := by
  obtain ⟨W₁, R₀, hW₁, h0W₁, hW₁W, hR₀, hR₀1, hR₀d⟩ :=
    exists_flat_reeb_field hW h0W hα₀ hc
  have hR₀_ne : R₀ 0 ≠ 0 := fun h0 ↦ by
    have h1 := hR₀1 0 h0W₁; rw [h0, (α₀ 0).map_coord_zero 0 rfl] at h1; norm_num at h1
  obtain ⟨φ_raw, h0φ, hφ_diff, hφ_symm_diff, hφ_reeb⟩ :=
    exists_openPartialHomeomorph_fderiv_eq_const (n := ⊤) le_top hR₀ (hW₁.mem_nhds h0W₁) hR₀_ne
  obtain ⟨L₁, hL₁⟩ := exists_cle_prod_real_apply_eq_snd_one hR₀_ne
  let φ_pd₀ : PartialDiffeomorph 𝓘(ℝ, B × ℝ) 𝓘(ℝ, B × ℝ) (B × ℝ) (B × ℝ) ∞ :=
    { toPartialEquiv := φ_raw.toPartialEquiv
      open_source := φ_raw.open_source
      open_target := φ_raw.open_target
      contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 fun y hy ↦ (hφ_diff y hy).contDiffWithinAt
      contMDiffOn_invFun :=
        contMDiffOn_iff_contDiffOn.2 fun z hz ↦ (hφ_symm_diff z hz).contDiffWithinAt }
  let S₁ : Set (B × ℝ) := φ_pd₀.source ∩ W₁
  let d_shift : (B × ℝ) ≃ₘ⟮𝓘(ℝ, B × ℝ), 𝓘(ℝ, B × ℝ)⟯ B × ℝ :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-φ_raw 0) one_ne_zero).trans L₁.toDiffeomorph
  let ψ₁ : PartialDiffeomorph 𝓘(ℝ, B × ℝ) 𝓘(ℝ, B × ℝ) (B × ℝ) (B × ℝ) ∞ :=
    (φ_pd₀.restrOpen S₁ (φ_pd₀.open_source.inter hW₁)).trans d_shift.toPartialDiffeomorph
  have hψ₁_src : ψ₁.source = S₁ := by simp [ψ₁, S₁]
  have h0ψ₁ : (0 : B × ℝ) ∈ ψ₁.source := hψ₁_src ▸ ⟨h0φ, h0W₁⟩
  have hψ₁_coe (p : B × ℝ) : ψ₁ p = L₁ (φ_raw p - φ_raw 0) := by
    simp [ψ₁, φ_pd₀, d_shift, sub_eq_add_neg]
  have hψ₁_zero : ψ₁ 0 = 0 := by rw [hψ₁_coe, sub_self, map_zero]
  have h0_tgt : (0 : B × ℝ) ∈ ψ₁.target := hψ₁_zero ▸ ψ₁.map_source h0ψ₁
  have hψ₁_reeb (p : B × ℝ) (hp : p ∈ ψ₁.source) : fderiv ℝ ψ₁ p (R₀ p) = (0, 1) := by
    have hpφ : p ∈ φ_raw.source := (hψ₁_src ▸ hp).1
    have hd_raw : DifferentiableAt ℝ φ_raw p := (hφ_diff p hpφ).differentiableAt (by simp)
    have hfun : (ψ₁ : B × ℝ → B × ℝ) = fun x ↦ L₁ (φ_raw x - φ_raw 0) := funext hψ₁_coe
    have hf : fderiv ℝ ψ₁ p = L₁.toContinuousLinearMap.comp (fderiv ℝ φ_raw p) := by
      rw [hfun]; exact (L₁.hasFDerivAt.comp p (hd_raw.hasFDerivAt.sub_const (φ_raw 0))).fderiv
    rw [hf, ContinuousLinearMap.comp_apply, hφ_reeb p hpφ]
    exact hL₁
  let g₁ : B × ℝ → B × ℝ := ψ₁.toPartialEquiv.symm
  have hg₁_diff : ContDiffOn ℝ ∞ g₁ ψ₁.target :=
    contMDiffOn_iff_contDiffOn.1 ψ₁.contMDiffOn_invFun
  obtain ⟨hinv_left, hinv_right⟩ := partialDiffeomorph_fderiv_inv ψ₁
  have hg₁_reeb (q : B × ℝ) (hq : q ∈ ψ₁.target) : fderiv ℝ g₁ q (0, 1) = R₀ (g₁ q) := by
    have hq_src : g₁ q ∈ ψ₁.source := ψ₁.map_target hq
    have hleft := hinv_left (g₁ q) hq_src
    rw [ψ₁.right_inv hq] at hleft
    have h1 := congrArg (fderiv ℝ g₁ q) (hψ₁_reeb (g₁ q) hq_src)
    have h2 := congrArg (fun L : (B × ℝ) →L[ℝ] B × ℝ ↦ L (R₀ (g₁ q))) hleft
    exact h1.symm.trans h2
  let α₁ : (B × ℝ) → (B × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun q ↦ (α₀ (g₁ q)).compContinuousLinearMap (fderiv ℝ g₁ q)
  have hg₁_maps_W : MapsTo g₁ ψ₁.target W := fun q hq ↦ hW₁W ((hψ₁_src ▸ ψ₁.map_target hq).2)
  have hα₁_smooth : ContDiffOn ℝ ∞ α₁ ψ₁.target :=
    (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin 1) (G := ℝ) ∞).comp_contDiffOn
      ((hg₁_diff.fderivWithin ψ₁.open_target.uniqueDiffOn (by simp)).congr fun q hq ↦
        (fderivWithin_of_isOpen ψ₁.open_target hq).symm)).clm_apply
      (hα₀.comp hg₁_diff hg₁_maps_W))
  have hα₁_one (q : B × ℝ) (hq : q ∈ ψ₁.target) : α₁ q ![(0, 1)] = 1 := by
    simp only [α₁, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hm : (fderiv ℝ g₁ q ∘ ![(0, (1 : ℝ))]) = ![R₀ (g₁ q)] := by
      funext i; fin_cases i; exact hg₁_reeb q hq
    rw [hm]; exact hR₀1 (g₁ q) (hψ₁_src ▸ ψ₁.map_target hq).2
  have hα₁_extDeriv (q : B × ℝ) (hq : q ∈ ψ₁.target) :
      extDeriv α₁ q = (extDeriv α₀ (g₁ q)).compContinuousLinearMap (fderiv ℝ g₁ q) :=
    extDeriv_comp_pullback_open ψ₁.open_target hW hα₀ hg₁_diff hg₁_maps_W hq
  have hα₁_reeb_d (q : B × ℝ) (hq : q ∈ ψ₁.target) (v : B × ℝ) :
      extDeriv α₁ q ![(0, 1), v] = 0 := by
    rw [hα₁_extDeriv q hq, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hm : (fderiv ℝ g₁ q ∘ ![(0, (1 : ℝ)), v]) = ![R₀ (g₁ q), fderiv ℝ g₁ q v] := by
      funext i; fin_cases i
      · exact hg₁_reeb q hq
      · rfl
    rw [hm]; exact hR₀d (g₁ q) (hψ₁_src ▸ ψ₁.map_target hq).2 (fderiv ℝ g₁ q v)
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp ψ₁.open_target (0 : B × ℝ) h0_tgt
  have hprod_sub : ball (0 : B) ε ×ˢ ball (0 : ℝ) ε ⊆ ψ₁.target := fun p hp ↦
    hball_sub (by rwa [Metric.mem_ball, Prod.dist_eq, max_lt_iff])
  let β : B → B [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x ↦ (α₁ (x, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ B ℝ)
  have hβ_smooth : ContDiffOn ℝ ∞ β (ball 0 ε) :=
    (((ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 1) (F := ℝ)
      (ContinuousLinearMap.inl ℝ B ℝ)).contDiff.comp_contDiffOn <|
      hα₁_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun x hx ↦
        hprod_sub ⟨hx, mem_ball_self hε⟩)).congr fun _ _ ↦ rfl
  have hconst_s (x : B) (hx : x ∈ ball 0 ε) (s : ℝ) (hs : s ∈ ball 0 ε) (u : B) :
      α₁ (x, s) ![(u, 0)] = β x ![u] := by
    let φs : ℝ → ℝ := fun t ↦ α₁ (x, t) ![(u, 0)]
    have hderiv0 : ∀ t ∈ ball (0 : ℝ) ε, HasDerivAt φs 0 t := fun t ht ↦ by
      have hqt : (x, t) ∈ ψ₁.target := hprod_sub ⟨hx, ht⟩
      have hdα₁ : DifferentiableAt ℝ α₁ (x, t) :=
        (hα₁_smooth.contDiffAt (ψ₁.open_target.mem_nhds hqt)).differentiableAt (by simp)
      have hpair := extDeriv_apply_pair_of_differentiableAt hdα₁ (0, 1) (u, 0)
      rw [hα₁_reeb_d (x, t) hqt (u, 0)] at hpair
      have hconst1 : (fun y ↦ α₁ y (fun _ ↦ (0, 1))) =ᶠ[𝓝 (x, t)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ψ₁.open_target.mem_nhds hqt] with y hy
        have hy' : (fun _ : Fin 1 ↦ ((0 : B), (1 : ℝ))) = ![(0, 1)] := by
          funext i; fin_cases i; rfl
        rw [hy', hα₁_one y hy]
      have hf1 : fderiv ℝ (fun y ↦ α₁ y (fun _ ↦ (0, 1))) (x, t) (u, 0) = 0 := by
        rw [hconst1.fderiv_eq, fderiv_const_apply, zero_apply]
      have hf2 : fderiv ℝ (fun y ↦ α₁ y (fun _ : Fin 1 ↦ (u, 0))) (x, t) (0, 1) = 0 := by linarith
      have hd_ev : DifferentiableAt ℝ (fun y ↦ α₁ y (fun _ : Fin 1 ↦ (u, 0))) (x, t) :=
        (ContinuousAlternatingMap.apply ℝ (B × ℝ) ℝ
          (fun _ : Fin 1 ↦ (u, 0))).differentiableAt.comp (x, t) hdα₁
      have hc := hd_ev.hasFDerivAt.comp_hasDerivAt t
        (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
      rw [hf2] at hc
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
      dsimp [φs]; congr 1; funext i; fin_cases i; rfl
    have heq := Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℝ) ε)
      (fun t ht ↦ (hderiv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (fderivWithin_of_isOpen isOpen_ball ht).trans
        ((hderiv0 t ht).hasFDerivAt.fderiv.trans (by ext; simp)))
      hs (mem_ball_self hε)
    refine heq.trans ?_
    simp only [φs, β, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i; rfl
  have hα₁_decomp (x : B) (hx : x ∈ ball 0 ε) (s : ℝ) (hs : s ∈ ball 0 ε) (w : B × ℝ) :
      α₁ (x, s) ![w] = β x ![w.1] + w.2 := by
    have hsplit : w = (w.1, 0) + w.2 • ((0 : B), (1 : ℝ)) := by ext <;> simp
    have hlin : α₁ (x, s) ![w] = α₁ (x, s) ![(w.1, 0)] + w.2 * α₁ (x, s) ![(0, 1)] := by
      have hcL (v : B × ℝ) : α₁ (x, s) ![v] = ((α₁ (x, s)).curryLeft v) ![] :=
        ((α₁ (x, s)).curryLeft_apply_apply v ![]).symm
      rw [hcL w, hcL (w.1, 0), hcL (0, 1)]
      conv_lhs => rw [hsplit]
      rw [map_add, map_smul]; rfl
    rw [hlin, hconst_s x hx s hs w.1, hα₁_one (x, s) (hprod_sub ⟨hx, hs⟩), mul_one]
  have hβ_nd : ∀ u : B, (∀ v : B, extDeriv β 0 ![u, v] = 0) → u = 0 := fun u hu ↦ by
    have h0_g₁ : g₁ 0 = 0 := by simpa [g₁, hψ₁_zero] using ψ₁.left_inv h0ψ₁
    have hd_α₁0 : DifferentiableAt ℝ α₁ 0 :=
      (hα₁_smooth.contDiffAt (ψ₁.open_target.mem_nhds h0_tgt)).differentiableAt (by simp)
    have hdβ0 : extDeriv β 0 =
        (extDeriv α₁ 0).compContinuousLinearMap (ContinuousLinearMap.inl ℝ B ℝ) :=
      ContinuousLinearMap.extDeriv_pullback (ContinuousLinearMap.inl ℝ B ℝ) hd_α₁0
    let w₀ : B × ℝ := (u, -β 0 ![u])
    have hw₀_ker : α₁ 0 ![w₀] = 0 := by
      change α₁ (0, 0) ![w₀] = 0
      rw [hα₁_decomp 0 (mem_ball_self hε) 0 (mem_ball_self hε) w₀]; simp [w₀]
    let D₀ : LinearMap.BilinForm ℝ (B × ℝ) :=
      MultilinearMap.toBilinMap (extDeriv α₁ 0).toMultilinearMap
    have hD₀_apply (a b : B × ℝ) : D₀ a b = extDeriv α₁ 0 ![a, b] :=
      MultilinearMap.toBilinMap_apply _ a b
    have hD₀_reeb_l (z : B × ℝ) : D₀ (0, 1) z = 0 :=
      (hD₀_apply (0, 1) z).trans (hα₁_reeb_d 0 h0_tgt z)
    have hD₀_reeb_r (z : B × ℝ) : D₀ z (0, 1) = 0 := by
      rw [hD₀_apply]
      have hsw : ![(0, (1 : ℝ)), z] ∘ Equiv.swap (0 : Fin 2) 1 = ![z, (0, (1 : ℝ))] := by
        funext i; fin_cases i <;> rfl
      have hm := (extDeriv α₁ 0).map_swap ![(0, (1 : ℝ)), z] Fin.zero_ne_one
      rw [hsw] at hm
      exact hm.trans (neg_eq_zero.mpr (hα₁_reeb_d 0 h0_tgt z))
    have hw₀_d (z : B × ℝ) : extDeriv α₁ 0 ![w₀, z] = 0 := by
      rw [← hD₀_apply]
      have hw : w₀ = (u, 0) + (-β 0 ![u]) • ((0 : B), (1 : ℝ)) := by ext <;> simp [w₀]
      have hz : z = (z.1, 0) + z.2 • ((0 : B), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hw, hz]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hD₀_reeb_l, hD₀_reeb_r, mul_zero, add_zero]
      rw [hD₀_apply]
      have hinl : ![(u, (0 : ℝ)), (z.1, 0)] = ContinuousLinearMap.inl ℝ B ℝ ∘ ![u, z.1] := by
        funext i; fin_cases i <;> rfl
      rw [hinl, ← ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hdβ0]
      exact hu z.1
    let v₀ : B × ℝ := fderiv ℝ g₁ 0 w₀
    have hv₀_ker : α₀ 0 ![v₀] = 0 := by
      have h := hw₀_ker
      simp only [α₁, h0_g₁, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
      have hm : (fderiv ℝ g₁ 0 ∘ ![w₀]) = ![v₀] := by funext i; fin_cases i; rfl
      rwa [hm] at h
    have hv₀_zero : v₀ = 0 := by
      refine hc.nondegenerate v₀ (RoughForm.mem_ker.mpr hv₀_ker) fun z' _ ↦ ?_
      let z'' : B × ℝ := z'
      let u' : B × ℝ := fderiv ℝ ψ₁ 0 z''
      have hu' : fderiv ℝ g₁ 0 u' = z' := by
        have hl := congrArg (fun L : (B × ℝ) →L[ℝ] B × ℝ ↦ L z'') (hinv_left 0 h0ψ₁)
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hψ₁_zero] at hl
        exact hl
      have hd0 := hw₀_d u'
      rw [hα₁_extDeriv 0 h0_tgt, h0_g₁,
        ContinuousAlternatingMap.compContinuousLinearMap_apply] at hd0
      have hm : (fderiv ℝ g₁ 0 ∘ ![w₀, u']) = ![v₀, z'] := by
        funext i; fin_cases i
        · rfl
        · exact hu'
      rw [hm] at hd0
      exact (congrArg (fun A ↦ A ![v₀, z']) (mextDeriv_eq_extDeriv α₀ 0)).trans hd0
    have hw₀_zero : w₀ = 0 := by
      have hid := congrArg (fun L : (B × ℝ) →L[ℝ] B × ℝ ↦ L w₀) (hinv_right 0 h0_tgt)
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hid
      change fderiv ℝ ψ₁ (g₁ 0) v₀ = w₀ at hid
      rw [hv₀_zero, map_zero] at hid
      exact hid.symm
    exact congrArg Prod.fst hw₀_zero
  refine ⟨ψ₁, ε, β, R₀, hε, h0ψ₁, hψ₁_zero, hψ₁_src ▸ fun p hp ↦ hW₁W hp.2, hprod_sub,
    hβ_smooth, hβ_nd,
    fun p hp ↦ ⟨hR₀1 p (hψ₁_src ▸ hp).2, hR₀d p (hψ₁_src ▸ hp).2, hψ₁_reeb p hp⟩,
    fun p hp hp_ball w ↦ ?_⟩
  have hfg : fderiv ℝ g₁ (ψ₁ p) (fderiv ℝ ψ₁ p w) = w :=
    congrArg (fun L : (B × ℝ) →L[ℝ] B × ℝ ↦ L w) (hinv_left p hp)
  have hval := hα₁_decomp (ψ₁ p).1 hp_ball.1 (ψ₁ p).2 hp_ball.2 (fderiv ℝ ψ₁ p w)
  have hp_g₁ : g₁ (ψ₁ p) = p := ψ₁.left_inv hp
  simp only [α₁, hp_g₁, ContinuousAlternatingMap.compContinuousLinearMap_apply] at hval
  have hm : (fderiv ℝ g₁ (ψ₁ p) ∘ ![fderiv ℝ ψ₁ p w]) = ![w] := by
    funext i; fin_cases i; exact hfg
  rwa [hm] at hval

private lemma exists_slice_primitive {n : ℕ}
    {β : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ}
    {ε : ℝ} (hε : 0 < ε) (hβ : ContDiffOn ℝ ∞ β (ball 0 ε))
    (hβ_nd : ∀ u, (∀ v, extDeriv β 0 ![u, v] = 0) → u = 0) :
    ∃ (ΦB : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₘ⟮
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
      (r : ℝ) (f : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ),
      0 < r ∧ ΦB 0 = 0 ∧
      (∀ x, ΦB x ∈ ball 0 r → x ∈ ball 0 ε) ∧
      ContDiffOn ℝ ∞ f (ball 0 r) ∧ f 0 = 0 ∧
      ∀ x, ΦB x ∈ ball 0 r → ∀ u,
        fderiv ℝ f (ΦB x) (fderiv ℝ ΦB x u) =
          β x ![u] + ⟪(ΦB x).2, (fderiv ℝ ΦB x u).1⟫_ℝ := by
  let B := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let _ : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  let ωB : B → B [⋀^Fin 2]→L[ℝ] ℝ := extDeriv β
  have hωB_smooth : ContDiffOn ℝ ∞ ωB (ball 0 ε) := contDiffOn_extDeriv hβ isOpen_ball (by simp)
  have hωB_closed : ∀ x ∈ ball (0 : B) ε, extDeriv ωB x = 0 := fun x hx ↦
    extDeriv_extDeriv_apply (hβ.contDiffAt (isOpen_ball.mem_nhds hx)) (by simp)
  obtain ⟨Φ₀, V₀, hΦ₀_zero, hV₀_open, h0V₀, hV₀_sub, hΦ₀_pull⟩ :=
    exists_diffeomorph_centered_forall_mem_eq_compContinuousLinearMap_fderiv (r := (⊤ : ℕ∞))
      le_top isOpen_ball (mem_ball_self hε) hωB_smooth hωB_closed hβ_nd
  let b₀ : LinearMap.BilinForm ℝ B := MultilinearMap.toBilinMap (ωB 0).toMultilinearMap
  let ω₀_symp : SymplecticForm B :=
    { toBilinForm := b₀
      isAlt := AlternatingMap.isAlt_toBilinMap (ωB 0).toAlternatingMap
      nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
        (LinearMap.separatingLeft_iff_linear_nontrivial.mpr fun u hu ↦
          hβ_nd u fun v ↦ (MultilinearMap.toBilinMap_apply _ u v).symm.trans
            (LinearMap.congr_fun hu v)) }
  have hfinB : finrank ℝ B = 2 * n := by
    change finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = 2 * n
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]; ring
  obtain ⟨LB, hLB⟩ := ω₀_symp.exists_continuousLinearEquiv_stdSymplecticForm_of_finrank_eq hfinB
  let ΦB : B ≃ₘ⟮𝓘(ℝ, B), 𝓘(ℝ, B)⟯ B := Φ₀.trans LB.toDiffeomorph
  have hΦB_zero : ΦB 0 = 0 := by change LB (Φ₀ 0) = 0; rw [hΦ₀_zero, map_zero]
  have hΦB_symm_zero : ΦB.symm 0 = 0 := ΦB.symm_apply_eq.2 hΦB_zero.symm
  have hΦB_fderiv (x : B) : fderiv ℝ ΦB x = LB.toContinuousLinearMap.comp (fderiv ℝ Φ₀ x) :=
    (LB.hasFDerivAt.comp x (Φ₀.differentiable (by simp) x).hasFDerivAt).fderiv
  have hΦB_pull (x : B) (hx : x ∈ V₀) (u v : B) :
      ωB x ![u, v] = stdSymplecticForm (fderiv ℝ ΦB x u) (fderiv ℝ ΦB x v) := by
    rw [hΦ₀_pull x hx, ContinuousAlternatingMap.compContinuousLinearMap_apply, hΦB_fderiv x]
    have h1 := hLB.apply (fderiv ℝ Φ₀ x u) (fderiv ℝ Φ₀ x v)
    have hm : (fderiv ℝ Φ₀ x ∘ ![u, v]) = ![fderiv ℝ Φ₀ x u, fderiv ℝ Φ₀ x v] := by
      funext i; fin_cases i <;> rfl
    have hb : (ωB 0) ![fderiv ℝ Φ₀ x u, fderiv ℝ Φ₀ x v] =
        b₀ (fderiv ℝ Φ₀ x u) (fderiv ℝ Φ₀ x v) :=
      (MultilinearMap.toBilinMap_apply (ωB 0).toMultilinearMap _ _).symm
    rw [hm, hb]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    exact h1.symm
  have hU_open : IsOpen (ΦB.symm ⁻¹' V₀) := hV₀_open.preimage ΦB.symm.continuous
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 (by simp [hΦB_symm_zero, h0V₀])
  let ΨB : B → B := ΦB.symm
  have hΨB_smooth : ContDiff ℝ ∞ ΨB := contMDiff_iff_contDiff.1 ΦB.symm.contMDiff
  let β₂ : B → B [⋀^Fin 1]→L[ℝ] ℝ := fun X ↦ (β (ΨB X)).compContinuousLinearMap (fderiv ℝ ΨB X)
  have hΨB_maps_ball : MapsTo ΨB (ball 0 r) (ball 0 ε) := fun X hX ↦ hV₀_sub (hr_sub hX)
  have hβ₂_smooth : ContDiffOn ℝ ∞ β₂ (ball 0 r) :=
    (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin 1) (G := ℝ) ∞).comp_contDiffOn
      (hΨB_smooth.fderiv_right (by simp)).contDiffOn).clm_apply
      (hβ.comp hΨB_smooth.contDiffOn hΨB_maps_ball))
  let η : B → B [⋀^Fin 1]→L[ℝ] ℝ := fun X ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ B ℝ (0 : Fin 1)
      ((innerSL ℝ X.2).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n))))
  have hη_smooth : ContDiff ℝ ∞ η :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B) (F := ℝ)
      (0 : Fin 1)).contDiff.comp <|
      ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _).contDiff.comp contDiff_snd).clm_comp
        contDiff_const
  have hη_extDeriv (X U V : B) : extDeriv η X ![U, V] = -stdSymplecticForm U V := by
    rw [extDeriv_apply_pair_of_differentiableAt (hη_smooth.differentiable (by simp) X)]
    have hd (W : B) : HasFDerivAt (fun Y : B ↦ η Y (fun _ ↦ W))
        ((innerSL ℝ W.1).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n)))) X := by
      have hfn : (fun Y : B ↦ η Y (fun _ ↦ W)) = fun Y : B ↦
          ((innerSL ℝ W.1).comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin n)))) Y := by
        funext Y
        dsimp only [B, η]
        simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', innerSL_apply_apply]
        exact real_inner_comm W.1 Y.2
      rw [hfn]; exact ContinuousLinearMap.hasFDerivAt _
    rw [(hd V).fderiv, (hd U).fderiv]
    dsimp only [B]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      stdSymplecticForm_apply]
    rw [real_inner_comm V.1 U.2]; ring
  have hclosed_sum : ∀ X ∈ ball (0 : B) r, extDerivWithin (β₂ + η) (ball 0 r) X = 0 :=
      fun X hX ↦ by
    rw [extDerivWithin_of_isOpen isOpen_ball hX,
      extDeriv_add ((hβ₂_smooth.contDiffAt (isOpen_ball.mem_nhds hX)).differentiableAt (by simp))
        (hη_smooth.differentiable (by simp) X)]
    have hdβ₂_eq : extDeriv β₂ X = (ωB (ΨB X)).compContinuousLinearMap (fderiv ℝ ΨB X) :=
      extDeriv_comp_pullback_open isOpen_ball isOpen_ball hβ hΨB_smooth.contDiffOn
        hΨB_maps_ball hX
    ext m
    have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
    rw [hm, ContinuousAlternatingMap.add_apply, hdβ₂_eq,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hη_extDeriv]
    have hm' : (fderiv ℝ ΨB X ∘ ![m 0, m 1]) = ![fderiv ℝ ΨB X (m 0), fderiv ℝ ΨB X (m 1)] := by
      funext i; fin_cases i <;> rfl
    rw [hm', hΦB_pull (ΨB X) (hr_sub hX),
      ΦB.fderiv_apply_fderiv_symm_apply (by simp) X (m 0),
      ΦB.fderiv_apply_fderiv_symm_apply (by simp) X (m 1)]
    simp
  obtain ⟨h0form, hh0_smooth, hh0_zero, hh0_deriv⟩ :=
    (convex_ball (0 : B) r).exists_contDiffOn_forall_extDerivWithin_eq isOpen_ball.uniqueDiffOn
      (mem_ball_self hr) le_top (hβ₂_smooth.add hη_smooth.contDiffOn) hclosed_sum
  let f : B → ℝ := fun X ↦ h0form X ![]
  have hf_smooth : ContDiffOn ℝ ∞ f (ball 0 r) :=
    (ContinuousAlternatingMap.apply ℝ B ℝ ![]).contDiff.comp_contDiffOn hh0_smooth
  have hf_fderiv (X : B) (hX : X ∈ ball 0 r) (U : B) :
      fderiv ℝ f X U = β₂ X ![U] + ⟪X.2, U.1⟫_ℝ := by
    have hd_h : DifferentiableAt ℝ h0form X :=
      (hh0_smooth.contDiffAt (isOpen_ball.mem_nhds hX)).differentiableAt (by simp)
    have hdf : fderiv ℝ f X U = (fderiv ℝ h0form X U) ![] :=
      congrArg (fun L : B →L[ℝ] ℝ ↦ L U)
        ((ContinuousAlternatingMap.apply ℝ B ℝ ![]).hasFDerivAt.comp X hd_h.hasFDerivAt).fderiv
    rw [hdf, ← extDeriv_apply_fin_one, ← extDerivWithin_of_isOpen isOpen_ball hX, hh0_deriv X hX]
    dsimp only [B, η]
    simp
  refine ⟨ΦB, r, f, hr, hΦB_zero,
    fun x hx ↦ hV₀_sub (by simpa only [Set.mem_preimage, ΦB.symm_apply_apply] using hr_sub hx),
    hf_smooth, show h0form 0 ![] = 0 by rw [hh0_zero]; rfl,
    fun x hx u ↦ ?_⟩
  rw [hf_fderiv (ΦB x) hx (fderiv ℝ ΦB x u)]
  have hβ₂_apply : β₂ (ΦB x) ![fderiv ℝ ΦB x u] = β x ![u] := by
    simp only [β₂, ΨB, ΦB.symm_apply_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i
    exact ΦB.symm.fderiv_apply_fderiv_symm_apply (by simp) x u
  rw [hβ₂_apply]

private lemma exists_slice_gauge_chart_of_primitive
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {β : (V × V) → (V × V) [⋀^Fin 1]→L[ℝ] ℝ} {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r)
    {ΦB : (V × V) ≃ₘ⟮𝓘(ℝ, V × V), 𝓘(ℝ, V × V)⟯ (V × V)} (hΦB_zero : ΦB 0 = 0)
    (hΦB_sub : ∀ x, ΦB x ∈ ball 0 r → x ∈ ball 0 ε)
    {f : V × V → ℝ} (hf_smooth : ContDiffOn ℝ ∞ f (ball 0 r)) (hf_zero : f 0 = 0)
    (hf_pull : ∀ x, ΦB x ∈ ball 0 r → ∀ u,
      fderiv ℝ f (ΦB x) (fderiv ℝ ΦB x u) = β x ![u] + ⟪(ΦB x).2, (fderiv ℝ ΦB x u).1⟫_ℝ) :
    ∃ Θ : PartialDiffeomorph 𝓘(ℝ, (V × V) × ℝ) 𝓘(ℝ, V × V × ℝ) ((V × V) × ℝ) (V × V × ℝ) ∞,
      (0 : (V × V) × ℝ) ∈ Θ.source ∧ Θ 0 = 0 ∧
      Θ.source ⊆ ball (0 : V × V) ε ×ˢ ball (0 : ℝ) ε ∧
      (∀ p ∈ Θ.source, fderiv ℝ Θ p (0, 1) = (0, 0, 1)) ∧
      ∀ p ∈ Θ.source, ∀ w : (V × V) × ℝ,
        (innerProductContactForm V).1 (Θ p) ![fderiv ℝ Θ p w] = β p.1 ![w.1] + w.2 := by
  have hΨB_smooth : ContDiff ℝ ∞ ΦB.symm := contMDiff_iff_contDiff.1 ΦB.symm.contMDiff
  let srcΘ : Set ((V × V) × ℝ) := (ΦB ⁻¹' ball 0 r) ×ˢ ball (0 : ℝ) ε
  let tgtΘ : Set (V × V × ℝ) :=
    {q | (q.1, q.2.1) ∈ ball (0 : V × V) r ∧ q.2.2 - f (q.1, q.2.1) ∈ ball 0 ε}
  let toFunΘ : (V × V) × ℝ → V × V × ℝ := fun p ↦ ((ΦB p.1).1, (ΦB p.1).2, p.2 + f (ΦB p.1))
  let invFunΘ : V × V × ℝ → (V × V) × ℝ := fun q ↦ (ΦB.symm (q.1, q.2.1), q.2.2 - f (q.1, q.2.1))
  have hc1 : Continuous (fun q : V × V × ℝ ↦ (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have htgtΘ_open : IsOpen tgtΘ :=
    ((continuous_snd.comp continuous_snd).continuousOn.sub
      (hf_smooth.continuousOn.comp hc1.continuousOn fun _ hq ↦ hq)).isOpen_inter_preimage
      (isOpen_ball.preimage hc1) isOpen_ball
  let Θ : PartialDiffeomorph 𝓘(ℝ, (V × V) × ℝ) 𝓘(ℝ, V × V × ℝ) ((V × V) × ℝ) (V × V × ℝ) ∞ :=
    { toFun := toFunΘ
      invFun := invFunΘ
      source := srcΘ
      target := tgtΘ
      map_source' := fun p hp ↦ ⟨hp.1, by dsimp [toFunΘ]; simpa using hp.2⟩
      map_target' := fun q hq ↦
        ⟨show ΦB (ΦB.symm (q.1, q.2.1)) ∈ ball 0 r from
          (ΦB.apply_symm_apply (q.1, q.2.1)).symm ▸ hq.1, hq.2⟩
      left_inv' := fun ⟨x, s⟩ _ ↦ by dsimp [toFunΘ, invFunΘ]; ext <;> simp
      right_inv' := fun ⟨q1, q2, z⟩ _ ↦ by
        dsimp [toFunΘ, invFunΘ]
        have happ : ΦB (ΦB.symm (q1, q2)) = (q1, q2) := ΦB.apply_symm_apply (q1, q2)
        rw [happ]; ext <;> simp
      open_source := (isOpen_ball.preimage ΦB.continuous).prod isOpen_ball
      open_target := htgtΘ_open
      contMDiffOn_toFun := by
        rw [contMDiffOn_iff_contDiffOn]
        have hΦ_on : ContDiffOn ℝ ∞ (fun p : (V × V) × ℝ ↦ ΦB p.1) srcΘ :=
          ((contMDiff_iff_contDiff.1 ΦB.contMDiff).comp contDiff_fst).contDiffOn
        exact (contDiff_fst.comp_contDiffOn hΦ_on).prodMk
          ((contDiff_snd.comp_contDiffOn hΦ_on).prodMk
            (contDiffOn_snd.add (hf_smooth.comp hΦ_on fun _ hp ↦ hp.1)))
      contMDiffOn_invFun := by
        rw [contMDiffOn_iff_contDiffOn]
        have hproj : ContDiff ℝ ∞ (fun q : V × V × ℝ ↦ (q.1, q.2.1)) :=
          contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
        exact (hΨB_smooth.comp hproj).contDiffOn.prodMk
          ((contDiff_snd.comp contDiff_snd).contDiffOn.sub
            (hf_smooth.comp hproj.contDiffOn fun _ hq ↦ hq.1)) }
  have hfderiv_Θ (x : V × V) (hx_ball : ΦB x ∈ ball (0 : V × V) r) (s : ℝ) :
      HasFDerivAt Θ
        (((ContinuousLinearMap.fst ℝ V V).comp ((fderiv ℝ ΦB x).comp
            (ContinuousLinearMap.fst ℝ (V × V) ℝ))).prod
          (((ContinuousLinearMap.snd ℝ V V).comp ((fderiv ℝ ΦB x).comp
              (ContinuousLinearMap.fst ℝ (V × V) ℝ))).prod
            (ContinuousLinearMap.snd ℝ (V × V) ℝ +
              (fderiv ℝ f (ΦB x)).comp ((fderiv ℝ ΦB x).comp
                (ContinuousLinearMap.fst ℝ (V × V) ℝ))))) (x, s) := by
    have hd_ΦB : HasFDerivAt (fun p : (V × V) × ℝ ↦ ΦB p.1)
        ((fderiv ℝ ΦB x).comp (ContinuousLinearMap.fst ℝ (V × V) ℝ)) (x, s) :=
      (ΦB.differentiable (by simp) x).hasFDerivAt.comp (x, s) hasFDerivAt_fst
    have hd_f : DifferentiableAt ℝ f (ΦB x) :=
      (hf_smooth.contDiffAt (isOpen_ball.mem_nhds hx_ball)).differentiableAt (by simp)
    have hd_fΦ : HasFDerivAt (fun p : (V × V) × ℝ ↦ f (ΦB p.1))
        ((fderiv ℝ f (ΦB x)).comp ((fderiv ℝ ΦB x).comp (ContinuousLinearMap.fst ℝ (V × V) ℝ)))
        (x, s) :=
      HasFDerivAt.comp (f := fun p : (V × V) × ℝ ↦ ΦB p.1) (x, s) hd_f.hasFDerivAt hd_ΦB
    exact (hasFDerivAt_fst.comp (x, s) hd_ΦB).prodMk
      ((hasFDerivAt_snd.comp (x, s) hd_ΦB).prodMk (hasFDerivAt_snd.add hd_fΦ))
  have hΘ_apply (p : (V × V) × ℝ) : Θ p = toFunΘ p := rfl
  refine ⟨Θ, ⟨by simp [hΦB_zero, hr], mem_ball_self hε⟩,
    by
      rw [hΘ_apply]
      dsimp only [toFunΘ]
      rw [Prod.fst_zero, hΦB_zero, hf_zero]
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.mk_zero_zero],
    fun p hp ↦ ⟨hΦB_sub p.1 hp.1, hp.2⟩,
    fun ⟨x, s⟩ hp ↦ by
      rw [(hfderiv_Θ x hp.1 s).fderiv]
      simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', map_zero, add_zero],
    fun ⟨x, s⟩ hp ⟨u, c⟩ ↦ ?_⟩
  let vΘ : TangentSpace 𝓘(ℝ, V × V × ℝ) (Θ (x, s)) := fderiv ℝ Θ (x, s) (u, c)
  refine (innerProductContactForm_apply V (Θ (x, s)) vΘ).trans ?_
  change (fderiv ℝ Θ (x, s) (u, c)).2.2 - ⟪(Θ (x, s)).2.1, (fderiv ℝ Θ (x, s) (u, c)).1⟫_ℝ =
    β x ![u] + c
  rw [hΘ_apply, (hfderiv_Θ x hp.1 s).fderiv]
  dsimp only [toFunΘ]
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hf_pull x hp.1 u]
  ring

private lemma exists_slice_gauge_chart {n : ℕ}
    {β : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin 1]→L[ℝ] ℝ}
    {ε : ℝ} (hε : 0 < ε) (hβ : ContDiffOn ℝ ∞ β (ball 0 ε))
    (hβ_nd : ∀ u, (∀ v, extDeriv β 0 ![u, v] = 0) → u = 0) :
    let B := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
    let F := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
    ∃ Θ : PartialDiffeomorph 𝓘(ℝ, B × ℝ) 𝓘(ℝ, F) (B × ℝ) F ∞,
      (0 : B × ℝ) ∈ Θ.source ∧ Θ 0 = 0 ∧
      Θ.source ⊆ ball (0 : B) ε ×ˢ ball (0 : ℝ) ε ∧
      (∀ p ∈ Θ.source, fderiv ℝ Θ p (0, 1) = (0, 0, 1)) ∧
      ∀ p ∈ Θ.source, ∀ w : B × ℝ,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 (Θ p) ![fderiv ℝ Θ p w] =
          β p.1 ![w.1] + w.2 := by
  obtain ⟨ΦB, r, f, hr, hΦB_zero, hΦB_sub, hf_smooth, hf_zero, hf_pull⟩ :=
    exists_slice_primitive hε hβ hβ_nd
  exact exists_slice_gauge_chart_of_primitive hε hr hΦB_zero hΦB_sub hf_smooth hf_zero hf_pull

/-- **Strict Contact Darboux Theorem (interior point).** Around any interior point `y₀` of a
smooth `(2n + 1)`-dimensional manifold `Y` equipped with a contact form `α`, there exists a
centered smooth partial diffeomorphism `chart` into
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ` pulling the standard contact form
`dz - ⟪p, dq⟫` back strictly to `α` on `chart.source` and straightening `α.reebVectorField` to
`(0, 0, 1)`. -/
theorem IsContactForm.exists_strictDarbouxChart_of_isInteriorPoint
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n + 1) {y₀ : Y} (hy₀ : I.IsInteriorPoint y₀) :
    ∃ chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) Y
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      y₀ ∈ chart.source ∧ chart y₀ = 0 ∧
      (∀ y ∈ chart.source,
        TauCeti.mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 y = α.1 y) ∧
      ∀ y ∈ chart.source, mvfderiv I chart y (α.reebVectorField y) = (0, 0, 1) := by
  have : IsManifold I 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 Y := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) Y := IsManifold.of_le (n := ∞) (by simp)
  let B := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let F := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
  have hfinBR : finrank ℝ (B × ℝ) = finrank ℝ E := by
    change finrank ℝ ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) = finrank ℝ E
    rw [Module.finrank_prod, Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
      hn]
    ring
  let L₀ : E ≃L[ℝ] B × ℝ :=
    (LinearEquiv.ofFinrankEq E (B × ℝ) hfinBR.symm).toContinuousLinearEquiv
  let a₀ : E := extChartAt I y₀ y₀
  have ha₀_int : a₀ ∈ interior (extChartAt I y₀).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp hy₀
  let d₀ : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, B × ℝ)⟯ B × ℝ :=
    (Diffeomorph.smulAdd ∞ (1 : ℝ) (-a₀) one_ne_zero).trans L₀.toDiffeomorph
  let chart₀ : PartialDiffeomorph I 𝓘(ℝ, B × ℝ) Y (B × ℝ) ∞ :=
    (extChartPartialDiffeomorph I ∞ y₀).trans d₀.toPartialDiffeomorph
  have hy₀_chart₀ : y₀ ∈ chart₀.source := by simp [chart₀, hy₀]
  have hchart₀_coe (y : Y) : chart₀ y = L₀ (extChartAt I y₀ y - a₀) := by
    simp [chart₀, d₀, sub_eq_add_neg]
  have hchart₀_y₀ : chart₀ y₀ = 0 := by rw [hchart₀_coe, sub_self, map_zero]
  let W₀ : Set (B × ℝ) := d₀.symm ⁻¹' interior (extChartAt I y₀).target
  have hW₀_open : IsOpen W₀ := isOpen_interior.preimage d₀.symm.continuous
  have hd₀_symm_coe (p : B × ℝ) : d₀.symm p = L₀.symm p + a₀ :=
    d₀.injective ((d₀.apply_symm_apply p).trans (by simp [d₀]))
  have h0W₀ : (0 : B × ℝ) ∈ W₀ := by
    change d₀.symm 0 ∈ interior (extChartAt I y₀).target; simpa [hd₀_symm_coe] using ha₀_int
  let α_chart : E → E [⋀^Fin 1]→L[ℝ] ℝ := RoughForm.inChartAt α.1 y₀
  have hα_chart_smooth : ContDiffOn ℝ ∞ α_chart (interior (extChartAt I y₀).target) :=
    α.isSmoothForm.contDiffOn_inChartAt_interior_target y₀
  let α₀ : (B × ℝ) → (B × ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p ↦ (α_chart (d₀.symm p)).compContinuousLinearMap L₀.symm.toContinuousLinearMap
  have hα₀_smooth : ContDiffOn ℝ ∞ α₀ W₀ :=
    (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := ℝ) (ι := Fin 1) (G := ℝ) ∞).comp_contDiffOn contDiffOn_const).clm_apply
      (hα_chart_smooth.comp (contMDiff_iff_contDiff.1 d₀.symm.contMDiff).contDiffOn
        fun _ hp ↦ hp)).congr fun _ _ ↦ rfl
  have hα₀_extDeriv (p : B × ℝ) (hp : p ∈ W₀) :
      extDeriv α₀ p = (extDeriv α_chart (d₀.symm p)).compContinuousLinearMap
        L₀.symm.toContinuousLinearMap := by
    have hp_int : L₀.symm p + a₀ ∈ interior (extChartAt I y₀).target := hd₀_symm_coe p ▸ hp
    have hd_c : DifferentiableAt ℝ α_chart (L₀.symm p + a₀) :=
      (hα_chart_smooth.contDiffAt (isOpen_interior.mem_nhds hp_int)).differentiableAt (by simp)
    have hd_sh : DifferentiableAt ℝ (fun q : E ↦ α_chart (q + a₀)) (L₀.symm p) :=
      hd_c.comp (L₀.symm p) (differentiableAt_id.add_const a₀)
    have hpull := ContinuousLinearMap.extDeriv_pullback L₀.symm.toContinuousLinearMap hd_sh
    have hshift : extDeriv (fun q : E ↦ α_chart (q + a₀)) (L₀.symm p) =
        extDeriv α_chart (L₀.symm p + a₀) := by
      ext m
      have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
      rw [hm, extDeriv_apply_pair_of_differentiableAt hd_sh,
        extDeriv_apply_pair_of_differentiableAt hd_c]
      have hf (v : E) :
          fderiv ℝ (fun q : E ↦ α_chart (q + a₀) (fun _ : Fin 1 ↦ v)) (L₀.symm p) =
            fderiv ℝ (fun z : E ↦ α_chart z (fun _ : Fin 1 ↦ v)) (L₀.symm p + a₀) := by
        have hd_v : DifferentiableAt ℝ (fun z : E ↦ α_chart z (fun _ : Fin 1 ↦ v))
            (L₀.symm p + a₀) :=
          (ContinuousAlternatingMap.apply ℝ E ℝ (fun _ : Fin 1 ↦ v)).differentiableAt.comp
            (L₀.symm p + a₀) hd_c
        have hcomp_v := (hd_v.hasFDerivAt.comp (L₀.symm p)
          ((hasFDerivAt_id (L₀.symm p)).add_const a₀)).fderiv
        simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hcomp_v
      rw [hf (m 1), hf (m 0)]
    have hα₀_eq : α₀ = fun q ↦
        (α_chart (L₀.symm.toContinuousLinearMap q + a₀)).compContinuousLinearMap
          L₀.symm.toContinuousLinearMap := by
      funext q; simp [α₀, hd₀_symm_coe]
    rw [hα₀_eq, hpull, ContinuousLinearEquiv.coe_coe, hshift, hd₀_symm_coe]
  have hd_inChart (z : E) (hz : z ∈ interior (extChartAt I y₀).target) :
      extDeriv α_chart z = RoughForm.inChartAt (mextDeriv α.1) y₀ z :=
    ((α.isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv y₀ hz).symm
  have hc₀ : IsContactFormAt (I := 𝓘(ℝ, B × ℝ)) α₀ 0 := by
    have hα_eval (v : E) : α_chart a₀ ![v] = α.1 y₀ ![v] :=
      congrArg (fun A : E [⋀^Fin 1]→L[ℝ] ℝ ↦ A ![v]) (RoughForm.inChartAt_extChartAt_self α.1 y₀)
    have hdα_eval (v w : E) : extDeriv α_chart a₀ ![v, w] = mextDeriv α.1 y₀ ![v, w] :=
      congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v, w])
        ((hd_inChart a₀ ha₀_int).trans (RoughForm.inChartAt_extChartAt_self (mextDeriv α.1) y₀))
    have hα₀_eval (u : B × ℝ) : α₀ 0 ![u] = α.1 y₀ ![L₀.symm u] := by
      simp only [α₀, hd₀_symm_coe, map_zero, zero_add,
        ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hm : (L₀.symm.toContinuousLinearMap ∘ ![u]) = ![L₀.symm u] := by
        funext i; fin_cases i; rfl
      rw [hm, hα_eval]
    obtain ⟨⟨v₀, hv₀⟩, hnd₀⟩ := isContactForm_iff.mp hα y₀
    refine ⟨fun h0 ↦ hv₀ ?_, fun u hu huv ↦ ?_⟩
    · let v₀' : E := v₀
      have hval : α₀ 0 ![L₀ v₀'] = 0 := by rw [h0]; rfl
      rw [hα₀_eval, L₀.symm_apply_apply] at hval
      exact hval
    · let u' : B × ℝ := u
      have hu_ker : α.1 y₀ ![L₀.symm u'] = 0 :=
        (hα₀_eval u').symm.trans (RoughForm.mem_ker.mp hu)
      have hsymm_zero : (L₀.symm u' : TangentSpace I y₀) = 0 := by
        refine hnd₀ (L₀.symm u') hu_ker fun w hw ↦ ?_
        let w' : E := w
        let wB : TangentSpace 𝓘(ℝ, B × ℝ) (0 : B × ℝ) := L₀ w'
        have hw_ker : wB ∈ RoughForm.ker (I := 𝓘(ℝ, B × ℝ)) α₀ (0 : B × ℝ) :=
          RoughForm.mem_ker.mpr ((hα₀_eval (L₀ w')).trans
            ((congrArg (fun z ↦ α.1 y₀ ![z]) (L₀.symm_apply_apply w')).trans hw))
        have hd : extDeriv α₀ 0 ![u', L₀ w'] = 0 :=
          (congrArg (fun A ↦ A ![u, wB]) (mextDeriv_eq_extDeriv α₀ (0 : B × ℝ))).symm.trans
            (huv wB hw_ker)
        rw [hα₀_extDeriv 0 h0W₀, hd₀_symm_coe, map_zero, zero_add,
          ContinuousAlternatingMap.compContinuousLinearMap_apply] at hd
        have hm : (L₀.symm.toContinuousLinearMap ∘ ![u', L₀ w']) = ![L₀.symm u', w'] := by
          funext i; fin_cases i <;> simp
        rw [hm, hdα_eval] at hd
        exact hd
      exact L₀.symm.injective (hsymm_zero.trans (map_zero L₀.symm).symm)
  obtain ⟨ψ₁, ε, β, R₀, hε, h0ψ₁, hψ₁_zero, hψ₁W₀, _, hβ_smooth, hβ_nd, hR₀_spec, hψ₁_pull⟩ :=
    exists_straightened_reeb_slice hW₀_open h0W₀ hα₀_smooth hc₀
  obtain ⟨Θ, h0Θ, hΘ_zero, hΘ_ball, hΘ_reeb, hΘ_pull⟩ :=
    exists_slice_gauge_chart hε hβ_smooth hβ_nd
  let chart : PartialDiffeomorph I 𝓘(ℝ, F) Y F ∞ := chart₀.trans (ψ₁.trans Θ)
  have hchart₀_src : chart₀.source =
      (extChartAt I y₀).source ∩ (extChartAt I y₀) ⁻¹' interior (extChartAt I y₀).target := by
    simp [chart₀, extChartPartialDiffeomorph_source]
  have hchart_src (y : Y) : y ∈ chart.source ↔
      y ∈ chart₀.source ∧ chart₀ y ∈ ψ₁.source ∧ ψ₁ (chart₀ y) ∈ Θ.source := by
    simp [chart]
  have hy₀_src : y₀ ∈ chart.source :=
    (hchart_src y₀).mpr ⟨hy₀_chart₀, hchart₀_y₀ ▸ h0ψ₁, by rw [hchart₀_y₀, hψ₁_zero]; exact h0Θ⟩
  have hchart_zero : chart y₀ = 0 := by
    change Θ (ψ₁ (chart₀ y₀)) = 0; rw [hchart₀_y₀, hψ₁_zero, hΘ_zero]
  have hmvf_chart (y : Y) (hy : y ∈ chart.source) (v : TangentSpace I y) :
      mvfderiv I chart y v =
        fderiv ℝ Θ (ψ₁ (chart₀ y)) (fderiv ℝ ψ₁ (chart₀ y) (mvfderiv I chart₀ y v)) := by
    obtain ⟨hy₀_c, hy_ψ₁, hy_Θ⟩ := (hchart_src y).mp hy
    have hmd_c₀ : MDifferentiableAt I 𝓘(ℝ, B × ℝ) chart₀ y :=
      (chart₀.contMDiffOn_toFun.contMDiffAt
        (chart₀.open_source.mem_nhds hy₀_c)).mdifferentiableAt (by simp)
    have hd_ψ₁ : DifferentiableAt ℝ ψ₁ (chart₀ y) :=
      ((contMDiffOn_iff_contDiffOn.1 ψ₁.contMDiffOn_toFun).contDiffAt
        (ψ₁.open_source.mem_nhds hy_ψ₁)).differentiableAt (by simp)
    have hd_Θ : DifferentiableAt ℝ Θ ((⇑ψ₁ ∘ ⇑chart₀) y) :=
      ((contMDiffOn_iff_contDiffOn.1 Θ.contMDiffOn_toFun).contDiffAt
        (Θ.open_source.mem_nhds hy_Θ)).differentiableAt (by simp)
    have hmd_ψc₀ : MDifferentiableAt I 𝓘(ℝ, B × ℝ) (⇑ψ₁ ∘ ⇑chart₀) y :=
      hd_ψ₁.mdifferentiableAt.comp y hmd_c₀
    have hcomp : ⇑chart = ⇑Θ ∘ (⇑ψ₁ ∘ ⇑chart₀) := rfl
    rw [hcomp, mvfderiv_comp_apply_of_differentiableAt hd_Θ hmd_ψc₀,
      mvfderiv_comp_apply_of_differentiableAt hd_ψ₁ hmd_c₀]
    rfl
  have hmvf_c₀ (y : Y) (hy₀_c : y ∈ chart₀.source) (v : TangentSpace I y) :
      mvfderiv I chart₀ y v = L₀ (mvfderiv I (extChartAt I y₀) y v) := by
    have hy_ext : y ∈ (extChartAt I y₀).source := (hchart₀_src ▸ hy₀_c).1
    have hy_chartAt : y ∈ (chartAt H y₀).source := by simpa only [extChartAt_source] using hy_ext
    have hfn : ⇑chart₀ = (fun z : E ↦ L₀ (z - a₀)) ∘ ⇑(extChartAt I y₀) := funext hchart₀_coe
    have hd_aff : HasFDerivAt (fun z : E ↦ L₀ (z - a₀)) L₀.toContinuousLinearMap
        (extChartAt I y₀ y) :=
      L₀.hasFDerivAt.comp (extChartAt I y₀ y) ((hasFDerivAt_id _).sub_const a₀)
    rw [hfn, mvfderiv_comp_apply_of_differentiableAt hd_aff.differentiableAt
      (mdifferentiableAt_extChartAt hy_chartAt), hd_aff.fderiv]
    rfl
  have hd₀_chart₀ (y : Y) : d₀.symm (chart₀ y) = extChartAt I y₀ y := by
    rw [hd₀_symm_coe, hchart₀_coe, L₀.symm_apply_apply, sub_add_cancel]
  have hpull_strict : ∀ y ∈ chart.source,
      TauCeti.mpullback I 𝓘(ℝ, F) chart
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 y = α.1 y := fun y hy ↦ by
    obtain ⟨hy₀_c, hy_ψ₁, hy_Θ⟩ := (hchart_src y).mp hy
    ext m
    have hm : m = ![m 0] := by funext i; fin_cases i; rfl
    rw [hm, TauCeti.mpullback_apply]
    have hm_lhs : (fun i : Fin 1 ↦ mfderiv I 𝓘(ℝ, F) chart y (![m 0] i)) =
        ![fderiv ℝ Θ (ψ₁ (chart₀ y))
          (fderiv ℝ ψ₁ (chart₀ y) (mvfderiv I chart₀ y (m 0)))] := by
      funext i; fin_cases i
      change mfderiv I 𝓘(ℝ, F) chart y (m 0) =
        fderiv ℝ Θ (ψ₁ (chart₀ y)) (fderiv ℝ ψ₁ (chart₀ y) (mvfderiv I chart₀ y (m 0)))
      rw [← mvfderiv_apply_eq_mfderiv_apply, hmvf_chart y hy (m 0)]
    rw [hm_lhs]
    change (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 (Θ (ψ₁ (chart₀ y)))
      ![fderiv ℝ Θ (ψ₁ (chart₀ y))
        (fderiv ℝ ψ₁ (chart₀ y) (mvfderiv I chart₀ y (m 0)))] = α.1 y ![m 0]
    rw [hΘ_pull (ψ₁ (chart₀ y)) hy_Θ, ← hψ₁_pull (chart₀ y) hy_ψ₁ (hΘ_ball hy_Θ)]
    have hy_ext : y ∈ (extChartAt I y₀).source := (hchart₀_src ▸ hy₀_c).1
    rw [RoughForm.apply_eq_inChartAt_mvfderiv α.1 hy_ext]
    simp only [α₀, hd₀_chart₀, hmvf_c₀ y hy₀_c,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1; funext i; fin_cases i
    simp only [Fin.zero_eta, Matrix.cons_val_zero, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    exact L₀.symm_apply_apply _
  refine ⟨chart, hy₀_src, hchart_zero, hpull_strict, fun y hy ↦ ?_⟩
  obtain ⟨hy₀_c, hy_ψ₁, hy_Θ⟩ := (hchart_src y).mp hy
  rw [hmvf_chart y hy]
  have hy_ext : y ∈ (extChartAt I y₀).source := (hchart₀_src ▸ hy₀_c).1
  have hz_int : extChartAt I y₀ y ∈ interior (extChartAt I y₀).target := (hchart₀_src ▸ hy₀_c).2
  obtain ⟨hR₀_1, hR₀_d, hR₀_ψ₁⟩ := hR₀_spec (chart₀ y) hy_ψ₁
  have hreeb_c₀ : mvfderiv I chart₀ y (α.reebVectorField y) = R₀ (chart₀ y) := by
    let e_ext := extChartPartialDiffeomorph I ∞ y₀
    have hz_e : extChartAt I y₀ y ∈ e_ext.target :=
      (extChartPartialDiffeomorph_target I ∞ y₀).symm ▸ hz_int
    let g_e : E → Y := e_ext.toPartialEquiv.symm
    have hmd_e : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I y₀) y :=
      mdifferentiableAt_extChartAt (by simpa only [extChartAt_source] using hy_ext)
    have hmd_ge : MDifferentiableAt 𝓘(ℝ, E) I g_e (extChartAt I y₀ y) :=
      (e_ext.contMDiffOn_invFun.contMDiffAt
        (e_ext.open_target.mem_nhds hz_e)).mdifferentiableAt (by simp)
    have heg_id : (mfderiv I 𝓘(ℝ, E) (extChartAt I y₀) y).comp
        (mfderiv 𝓘(ℝ, E) I g_e (extChartAt I y₀ y)) = ContinuousLinearMap.id ℝ _ := by
      have hge_y : g_e (extChartAt I y₀ y) = y :=
        (extChartPartialDiffeomorph_symm_apply I ∞ y₀ _).trans ((extChartAt I y₀).left_inv hy_ext)
      have hev : (extChartAt I y₀ ∘ g_e) =ᶠ[𝓝 (extChartAt I y₀ y)] id := by
        filter_upwards [e_ext.open_target.mem_nhds hz_e] with z hz
        dsimp only [Function.comp_apply, id_eq, g_e, e_ext]
        rw [extChartPartialDiffeomorph_symm_apply]
        exact (extChartAt I y₀).right_inv
          (interior_subset (extChartPartialDiffeomorph_target I ∞ y₀ ▸ hz))
      have hc := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E)) (extChartAt I y₀ y)
        (hge_y.symm ▸ hmd_e) hmd_ge
      rw [hge_y] at hc
      exact hc.symm.trans (hev.mfderiv_eq.trans mfderiv_id)
    let v_cand : TangentSpace I y :=
      mfderiv 𝓘(ℝ, E) I g_e (extChartAt I y₀ y) (L₀.symm (R₀ (chart₀ y)))
    have hmvf_cand : mvfderiv I (extChartAt I y₀) y v_cand = L₀.symm (R₀ (chart₀ y)) := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact congrArg (fun L ↦ L (L₀.symm (R₀ (chart₀ y)))) heg_id
    have hv_eq : v_cand = α.reebVectorField y := by
      refine hα.eq_reebVectorField_iff.2 ⟨?_, fun w ↦ ?_⟩
      · rw [RoughForm.apply_eq_inChartAt_mvfderiv α.1 hy_ext]
        have hm : (fun i : Fin 1 ↦ mvfderiv I (extChartAt I y₀) y (![v_cand] i)) =
            L₀.symm.toContinuousLinearMap ∘ ![R₀ (chart₀ y)] := by
          funext i; fin_cases i; exact hmvf_cand
        rw [hm, ← ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hd₀_chart₀ y]
        exact hR₀_1
      · rw [RoughForm.apply_eq_inChartAt_mvfderiv (mextDeriv α.1) hy_ext,
          ← hd_inChart (extChartAt I y₀ y) hz_int]
        have hm : (fun i : Fin 2 ↦ mvfderiv I (extChartAt I y₀) y (![v_cand, w] i)) =
            L₀.symm.toContinuousLinearMap ∘
              ![R₀ (chart₀ y), L₀ (mvfderiv I (extChartAt I y₀) y w)] := by
          funext i; fin_cases i
          · exact hmvf_cand
          · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
              Function.comp_apply, ContinuousLinearEquiv.coe_coe]
            exact (L₀.symm_apply_apply _).symm
        rw [hm, ← ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hd₀_chart₀ y,
          ← hα₀_extDeriv (chart₀ y) (hψ₁W₀ hy_ψ₁)]
        exact hR₀_d _
    rw [← hv_eq, hmvf_c₀ y hy₀_c, hmvf_cand, L₀.apply_symm_apply]
  rw [hreeb_c₀, hR₀_ψ₁, hΘ_reeb (ψ₁ (chart₀ y)) hy_Θ]

/-- **Strict Contact Darboux Theorem (boundaryless manifold).** Around every point `y₀` of a
boundaryless smooth `(2n + 1)`-dimensional contact manifold `(Y, α)`, there exists a centered
smooth partial diffeomorphism into `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ`
pulling `dz - ⟪p, dq⟫` back strictly to `α` and straightening `α.reebVectorField` to
`(0, 0, 1)`. -/
theorem IsContactForm.exists_strictDarbouxChart
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n + 1) (y₀ : Y) :
    ∃ chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) Y
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞,
      y₀ ∈ chart.source ∧ chart y₀ = 0 ∧
      (∀ y ∈ chart.source,
        TauCeti.mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 y = α.1 y) ∧
      ∀ y ∈ chart.source, mvfderiv I chart y (α.reebVectorField y) = (0, 0, 1) :=
  IsContactForm.exists_strictDarbouxChart_of_isInteriorPoint hα hn
    BoundarylessManifold.isInteriorPoint

/-- **Conformal Contact Darboux Theorem (interior point).** Around any interior point `y₀` of a
smooth `(2n + 1)`-dimensional contact manifold `(Y, α)`, there exist a centered smooth partial
diffeomorphism `chart` into `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ` and a smooth
positive function `g` on `chart.source` pulling `dz - ⟪p, dq⟫` back to `g • α` and mapping
`α.kerDistribution y` onto `(innerProductContactForm _).kerDistribution (chart y)`. -/
theorem IsContactForm.exists_conformalDarbouxChart_of_isInteriorPoint
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n + 1) {y₀ : Y} (hy₀ : I.IsInteriorPoint y₀) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) Y
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞)
      (g : Y → ℝ),
      y₀ ∈ chart.source ∧ chart y₀ = 0 ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g chart.source ∧
      (∀ y ∈ chart.source, 0 < g y) ∧
      (∀ y ∈ chart.source,
        TauCeti.mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 y = g y • α.1 y) ∧
      ∀ y ∈ chart.source,
        Submodule.map (mfderiv I
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart y).toLinearMap
          (α.kerDistribution y) =
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart y) := by
  obtain ⟨chart, hy₀_src, h0, hpull, -⟩ :=
    IsContactForm.exists_strictDarbouxChart_of_isInteriorPoint hα hn hy₀
  refine ⟨chart, fun _ ↦ 1, hy₀_src, h0, contMDiffOn_const, fun _ _ ↦ one_pos,
    fun y hy ↦ by rw [one_smul]; exact hpull y hy, fun y hy ↦ ?_⟩
  let F := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ
  have hcy_tgt : chart y ∈ chart.target := chart.map_source hy
  let g_inv : F → Y := chart.toPartialEquiv.symm
  have hmd_c : MDifferentiableAt I 𝓘(ℝ, F) chart y :=
    (chart.contMDiffOn_toFun.contMDiffAt
      (chart.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hmd_g : MDifferentiableAt 𝓘(ℝ, F) I g_inv (chart y) :=
    (chart.contMDiffOn_invFun.contMDiffAt
      (chart.open_target.mem_nhds hcy_tgt)).mdifferentiableAt (by simp)
  have hsurj : Surjective (mfderiv I 𝓘(ℝ, F) chart y) := fun w ↦ by
    refine ⟨mfderiv 𝓘(ℝ, F) I g_inv (chart y) w, ?_⟩
    have hgy : g_inv (chart y) = y := chart.left_inv hy
    have hev : (chart ∘ g_inv) =ᶠ[𝓝 (chart y)] id := by
      filter_upwards [chart.open_target.mem_nhds hcy_tgt] with q hq using chart.right_inv hq
    have hc := mfderiv_comp (I := 𝓘(ℝ, F)) (I' := I) (I'' := 𝓘(ℝ, F)) (chart y)
      (hgy.symm ▸ hmd_c) hmd_g
    rw [hgy] at hc
    exact congrArg (fun L ↦ L w) (hc.symm.trans (hev.mfderiv_eq.trans mfderiv_id))
  have hp_eval (v : TangentSpace I y) :
      (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 (chart y)
        ![mfderiv I 𝓘(ℝ, F) chart y v] = α.1 y ![v] := by
    have hp := congrArg (fun A ↦ A ![v]) (hpull y hy)
    rw [TauCeti.mpullback_apply] at hp
    have hm : (fun i : Fin 1 ↦ mfderiv I 𝓘(ℝ, F) chart y (![v] i)) =
        ![mfderiv I 𝓘(ℝ, F) chart y v] := by funext i; fin_cases i; rfl
    rwa [hm] at hp
  ext w; constructor
  · rintro ⟨v, hv, rfl⟩
    rw [SetLike.mem_coe, mem_kerDistribution] at hv
    rw [mem_kerDistribution]
    exact (hp_eval v).trans hv
  · intro hw
    obtain ⟨v, rfl⟩ := hsurj w
    refine ⟨v, ?_, rfl⟩
    rw [SetLike.mem_coe, mem_kerDistribution]
    rw [mem_kerDistribution] at hw
    exact (hp_eval v).symm.trans hw

/-- **Conformal Contact Darboux Theorem (boundaryless manifold).** -/
theorem IsContactForm.exists_conformalDarbouxChart
    {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y]
    {α : SmoothForm I Y ℝ 1} (hα : α.IsContactForm) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n + 1) (y₀ : Y) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) Y
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞)
      (g : Y → ℝ),
      y₀ ∈ chart.source ∧ chart y₀ = 0 ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g chart.source ∧
      (∀ y ∈ chart.source, 0 < g y) ∧
      (∀ y ∈ chart.source,
        TauCeti.mpullback I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).1 y = g y • α.1 y) ∧
      ∀ y ∈ chart.source,
        Submodule.map (mfderiv I
          𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart y).toLinearMap
          (α.kerDistribution y) =
          (innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart y) :=
  IsContactForm.exists_conformalDarbouxChart_of_isInteriorPoint hα hn
    BoundarylessManifold.isInteriorPoint

end ContactDarboux

end PaperLib.Geometry.SymplecticContact

namespace Contact

section GrayDiffeotopy

open TauCeti.SmoothForm

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y] [IsManifold I ∞ Y]

/-- **Gray's stability diffeotopy.** On a compact boundaryless Hausdorff finite-dimensional smooth
manifold `Y`, a smooth global family of contact forms `α` on `ℝ × Y` integrates via its Gray
vector field to a smooth `Diffeotopy I ∞ Y` starting at `id` and carrying `ker α_0` to `ker α_t`
for every `t ∈ [0, 1]` while preserving coorientations. -/
def grayDiffeotopy {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    Diffeotopy I ∞ Y where
  toDiffeomorph :=
    { toFun p := (p.1, grayDiffeomorph hc 0 (p.1 : ℝ) p.2)
      invFun p := (p.1, grayDiffeomorph hc (p.1 : ℝ) 0 p.2)
      left_inv p := Prod.ext rfl ((grayDiffeomorph_grayDiffeomorph hc 0 (p.1 : ℝ) 0 p.2).trans
        (grayDiffeomorph_self hc 0 p.2))
      right_inv p := Prod.ext rfl
        ((grayDiffeomorph_grayDiffeomorph hc (p.1 : ℝ) 0 (p.1 : ℝ) p.2).trans
          (grayDiffeomorph_self hc (p.1 : ℝ) p.2))
      contMDiff_toFun := contMDiff_fst.prodMk <|
        (contMDiff_grayDiffeomorph hc).comp
          ((contMDiff_const.prodMk ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp
            contMDiff_fst)).prodMk contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk <|
        (contMDiff_grayDiffeomorph hc).comp
          ((((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).prodMk
            contMDiff_const).prodMk contMDiff_snd) }
  fst_apply _ := rfl
  snd_apply_zero' y := grayDiffeomorph_self hc 0 y

/-- Pointwise evaluation of `Contact.grayDiffeotopy` on `[0, 1] × Y`. -/
@[simp, grind =]
theorem grayDiffeotopy_apply {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (p : unitInterval × Y) :
    grayDiffeotopy hc p = grayDiffeomorph hc 0 (p.1 : ℝ) p.2 := by
  rw [Diffeotopy.coe_apply]; rfl

/-- The time-`t` slice of `Contact.grayDiffeotopy` equals `grayDiffeomorph hc 0 t`. -/
@[simp, grind =]
theorem grayDiffeotopy_timeSlice {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (t : unitInterval) :
    (grayDiffeotopy hc).timeSlice t = grayDiffeomorph hc 0 (t : ℝ) := by
  ext y; rw [Diffeotopy.timeSlice_apply, grayDiffeotopy_apply]

/-- The endpoint diffeomorphism of `Contact.grayDiffeotopy` equals `grayDiffeomorph hc 0 1`. -/
@[simp, grind =]
theorem grayDiffeotopy_final {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    (grayDiffeotopy hc).final = grayDiffeomorph hc 0 1 := by
  ext y; rw [Diffeotopy.final_apply, grayDiffeotopy_apply]; rfl

/-- Every time slice of `Contact.grayDiffeotopy` is a coorientation-preserving contactomorphism from
`α_0` to `α_t`. -/
theorem preservesCoorientation_grayDiffeotopy_timeSlice
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    (t : unitInterval) :
    ((grayDiffeotopy hc).timeSlice t).PreservesCoorientation
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α)
      (mpullback (Prod.mk (t : ℝ)) (contMDiff_const.prodMk contMDiff_id) α) := by
  rw [grayDiffeotopy_timeSlice]
  exact preservesCoorientation_grayDiffeomorph hc 0 (t : ℝ)

/-- The endpoint of `Contact.grayDiffeotopy` is a coorientation-preserving contactomorphism from
`α_0` to `α_1`. -/
theorem preservesCoorientation_grayDiffeotopy_final
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    (grayDiffeotopy hc).final.PreservesCoorientation
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α)
      (mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α) := by
  rw [grayDiffeotopy_final]
  exact preservesCoorientation_grayDiffeomorph hc 0 1

/-- Every time slice of `Contact.grayDiffeotopy` fixes points `y` where `ker α_u(y) = ker α_0(y)`
for all `u : ℝ`. -/
theorem grayDiffeotopy_timeSlice_eq_self {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t, (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm)
    {y : Y}
    (hy : ∀ u, (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution y =
      (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution y)
    (t : unitInterval) :
    (grayDiffeotopy hc).timeSlice t y = y := by
  rw [grayDiffeotopy_timeSlice]
  exact grayDiffeomorph_apply_eq_self hc hy 0 (t : ℝ)

/-- **Two-Endpoint Gray Stability for Smooth Families on `[0, 1]`.** Given a smooth one-form `α`
on `ℝ × Y` whose slices `α_t = ι_t^* α` are contact forms for every `t ∈ [0, 1]`, reparametrizing
time by `Real.smoothTransition` produces a smooth `Diffeotopy I ∞ Y` whose endpoint `Φ.final` is a
coorientation-preserving contactomorphism from `α_0` to `α_1` and whose slices fix every point `y`
where `ker α_t(y)` is constant on `[0, 1]`. -/
theorem exists_diffeotopy_preservesCoorientation_of_family
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).IsContactForm) :
    ∃ Φ : Diffeotopy I ∞ Y,
      Φ.final.PreservesCoorientation
        (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α)
        (mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α) ∧
      ∀ y, (∀ t ∈ Icc (0 : ℝ) 1,
          (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution y =
            (mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).kerDistribution y) →
        ∀ t : unitInterval, Φ.timeSlice t y = y := by
  let τ : ℝ × Y → ℝ × Y := fun p ↦ (Real.smoothTransition p.1, p.2)
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ τ :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let α' : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1 := mpullback τ hτ α
  have hslice (u : ℝ) :
      mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α' =
        mpullback (Prod.mk (Real.smoothTransition u)) (contMDiff_const.prodMk contMDiff_id) α :=
    mpullback_mpullback (Prod.mk u) τ (contMDiff_const.prodMk contMDiff_id) hτ α
  have hmem (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hc' : ∀ u,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α').IsContactForm :=
    fun u ↦ hslice u ▸ hc (Real.smoothTransition u) (hmem u)
  refine ⟨grayDiffeotopy hc', ?_, fun y hy t ↦ ?_⟩
  · have h0 : mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) α' =
        mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α := by
      rw [hslice, Real.smoothTransition.zero_of_nonpos le_rfl]
    have h1 : mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) α' =
        mpullback (Prod.mk 1) (contMDiff_const.prodMk contMDiff_id) α := by
      rw [hslice, Real.smoothTransition.one_of_one_le le_rfl]
    simpa only [h0, h1] using preservesCoorientation_grayDiffeotopy_final hc'
  · refine grayDiffeotopy_timeSlice_eq_self hc' (fun u ↦ ?_) t
    rw [hslice u, hslice 0, Real.smoothTransition.zero_of_nonpos le_rfl]
    exact hy (Real.smoothTransition u) (hmem u)

/-- **Two-Endpoint Straight-Line Gray Stability.** On a compact boundaryless Hausdorff
finite-dimensional smooth manifold `Y`, if two smooth one-forms `α₀, α₁` satisfy that every convex
combination `(1 - t) • α₀ + t • α₁` (`t ∈ [0, 1]`) is a contact form, then there exists a smooth
`Diffeotopy I ∞ Y` whose endpoint `Φ.final` is a coorientation-preserving contactomorphism from
`α₀` to `α₁` and whose slices fix every point `y` where
`α₁.kerDistribution y = α₀.kerDistribution y`. -/
theorem exists_diffeotopy_preservesCoorientation_of_segment
    {α₀ α₁ : SmoothForm I Y ℝ 1}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • α₀ + t • α₁).IsContactForm) :
    ∃ Φ : Diffeotopy I ∞ Y,
      Φ.final.PreservesCoorientation α₀ α₁ ∧
      ∀ y, α₁.kerDistribution y = α₀.kerDistribution y →
        ∀ t : unitInterval, Φ.timeSlice t y = y := by
  let tFun : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × Y; ℝ⟯ := ⟨Prod.fst, contMDiff_fst⟩
  let α_fam : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × Y) ℝ 1 :=
    mpullback Prod.snd contMDiff_snd α₀ +
      funSMulₗ tFun (mpullback Prod.snd contMDiff_snd (α₁ - α₀))
  have hpull_snd (t : ℝ) (β : SmoothForm I Y ℝ 1) :
      mpullback (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (mpullback (I := 𝓘(ℝ, ℝ).prod I) (I' := I) Prod.snd contMDiff_snd β) = β :=
    (mpullback_mpullback (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (I'' := I) (Prod.mk t) Prod.snd
      (contMDiff_const.prodMk contMDiff_id) contMDiff_snd β).trans
      (LinearMap.congr_fun mpullback_id β)
  have hslice (t : ℝ) :
      mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α_fam =
        (1 - t) • α₀ + t • α₁ := by
    apply SmoothBundleForm.ext; intro y m
    have h1 := congrArg (fun η : SmoothForm I Y ℝ 1 ↦ η.1 y m) (hpull_snd t α₀)
    have h2 := congrArg (fun η : SmoothForm I Y ℝ 1 ↦ η.1 y m) (hpull_snd t (α₁ - α₀))
    rw [coe_mpullback] at h1 h2
    have hcoe_fam : α_fam.1 = (mpullback Prod.snd contMDiff_snd α₀).1 +
        fun p ↦ tFun p • (mpullback Prod.snd contMDiff_snd (α₁ - α₀)).1 p := by
      dsimp only [α_fam]
      rw [add_toRoughForm, coe_funSMulₗ]
    rw [coe_mpullback, hcoe_fam, TauCeti.mpullback_add, TauCeti.mpullback_fun_smul]
    change (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mpullback Prod.snd contMDiff_snd α₀).1 y) m +
      t * (TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mpullback Prod.snd contMDiff_snd (α₁ - α₀)).1 y) m =
      (1 - t) * α₀.1 y m + t * α₁.1 y m
    rw [h1, h2]
    change α₀.1 y m + t * (α₁.1 y m - α₀.1 y m) = (1 - t) * α₀.1 y m + t * α₁.1 y m
    ring
  have hc_fam : ∀ t ∈ Icc (0 : ℝ) 1,
      (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α_fam).IsContactForm :=
    fun t ht ↦ hslice t ▸ hc t ht
  obtain ⟨Φ, hpres, hfix⟩ := exists_diffeotopy_preservesCoorientation_of_family hc_fam
  have h0 : mpullback (Prod.mk (0 : ℝ)) (contMDiff_const.prodMk contMDiff_id) α_fam = α₀ := by
    rw [hslice]; ext y m; simp
  have h1 : mpullback (Prod.mk (1 : ℝ)) (contMDiff_const.prodMk contMDiff_id) α_fam = α₁ := by
    rw [hslice]; ext y m; simp
  refine ⟨Φ, by simpa only [h0, h1] using hpres, fun y hy t ↦ hfix y (fun u hu ↦ ?_) t⟩
  rw [hslice u, h0]
  have hα₀ : α₀.IsContactForm := by simpa using hc 0 (left_mem_Icc.mpr zero_le_one)
  have hαu : ((1 - u) • α₀ + u • α₁).IsContactForm := hc u hu
  have hle : α₀.kerDistribution y ≤ ((1 - u) • α₀ + u • α₁).kerDistribution y := fun v hv ↦ by
    have hv1 : v ∈ α₁.kerDistribution y := hy.symm ▸ hv
    rw [mem_kerDistribution] at hv hv1 ⊢; simp [hv, hv1]
  have hdim (β : SmoothForm I Y ℝ 1) (hβ : β.IsContactForm) :
      finrank ℝ (β.kerDistribution y) + 1 = finrank ℝ (TangentSpace I y) := by
    rw [kerDistribution_def]
    refine Module.Dual.finrank_ker_add_one_of_ne_zero fun hzero ↦ ?_
    obtain ⟨v, hv⟩ := (isContactForm_iff.mp hβ y).1
    exact hv ((degreeOneEquiv_coe_apply β y v).symm.trans
      (congrArg (fun f : TangentSpace I y →ₗ[ℝ] ℝ ↦ f v) hzero))
  exact (Submodule.eq_of_le_of_finrank_eq hle (Nat.add_right_cancel
    ((hdim α₀ hα₀).trans (hdim _ hαu).symm))).symm

end GrayDiffeotopy

end Contact

/-! ### 2. Strict Contactomorphisms, Reeb Integral Curves, and Periodic Reeb Orbits -/

namespace Diffeomorph

section StrictContactomorphismReeb

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- A strict contactomorphism `e : M ≃ₘ⟮I, J⟯ N` from `α` to `β` (`e^* β = α`) preserves the
contact action `∫_a^b γ^* α` along every `C^1` curve `γ : ℝ → M`. -/
theorem IsStrictContactomorphism.pathIntegral_comp {e : M ≃ₘ⟮I, J⟯ N}
    {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1} (he : e.IsStrictContactomorphism α β)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) (a b : ℝ) :
    pathIntegral β.1 (e ∘ γ) a b = pathIntegral α.1 γ a b := by
  have hpull : TauCeti.mpullback I J e β.1 = α.1 := by
    rw [← SmoothForm.coe_mpullback _ e.contMDiff, isStrictContactomorphism_def.mp he]
  rw [← pathIntegral_mpullback β.1 (fun t _ ↦ e.mdifferentiable (by simp) (γ t))
    (fun t _ ↦ (hγ t).mdifferentiableAt one_ne_zero), hpull]

/-- Pushing forward a global integral curve `γ` of `α.reebVectorField` along a strict
contactomorphism `e : M ≃ₘ⟮I, J⟯ N` from `α` to a contact form `β` yields a global integral curve
`e ∘ γ` of `β.reebVectorField`. -/
theorem IsStrictContactomorphism.isMIntegralCurve_reebVectorField_comp [FiniteDimensional ℝ E]
    {e : M ≃ₘ⟮I, J⟯ N} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (he : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm)
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField) :
    IsMIntegralCurve (e ∘ γ) β.reebVectorField := fun t ↦ by
  have hcomp := (e.mdifferentiable (by simp) (γ t)).hasMFDerivAt.comp t (hγ t)
  have hlin : (mfderiv I J e (γ t)).comp
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (α.reebVectorField (γ t))) =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (β.reebVectorField ((e ∘ γ) t)) := by
    ext
    simp [Function.comp_apply, he.mfderiv_reebVectorField hβ (γ t)]
  exact hlin ▸ hcomp

/-- A strict contactomorphism `e : M ≃ₘ⟮I, J⟯ N` between finite-dimensional contact manifolds
`(M, α)` and `(N, β)` preserves and reflects global Reeb integral curves. -/
theorem IsStrictContactomorphism.isMIntegralCurve_reebVectorField_comp_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : M ≃ₘ⟮I, J⟯ N} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (he : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm) {γ : ℝ → M} :
    IsMIntegralCurve (e ∘ γ) β.reebVectorField ↔ IsMIntegralCurve γ α.reebVectorField := by
  have hα : α.IsContactForm := he.isContactomorphism.isContactForm_iff.mpr hβ
  refine ⟨fun h ↦ ?_, he.isMIntegralCurve_reebVectorField_comp hβ⟩
  have hsymm := he.symm.isMIntegralCurve_reebVectorField_comp hα h
  have heq : e.symm ∘ (e ∘ γ) = γ := funext fun t ↦ e.symm_apply_apply (γ t)
  rwa [heq] at hsymm

/-- A strict contactomorphism `e : M ≃ₘ⟮I, J⟯ N` between finite-dimensional contact manifolds
`(M, α)` and `(N, β)` preserves and reflects `T`-periodic Reeb orbits. -/
theorem IsStrictContactomorphism.isMIntegralCurve_and_periodic_comp_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : M ≃ₘ⟮I, J⟯ N} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (he : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm) {γ : ℝ → M} {T : ℝ} :
    (IsMIntegralCurve (e ∘ γ) β.reebVectorField ∧ Function.Periodic (e ∘ γ) T) ↔
      IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T :=
  and_congr (he.isMIntegralCurve_reebVectorField_comp_iff hβ)
    ⟨fun h t ↦ e.injective (h t), fun h t ↦ congrArg e (h t)⟩

/-- Strict contactomorphisms preserve the existence of periodic Reeb orbits of every prescribed
period `T` (and hence preserve the full Reeb period spectrum). -/
theorem IsStrictContactomorphism.exists_periodic_reebIntegralCurve_iff
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {e : M ≃ₘ⟮I, J⟯ N} {α : SmoothForm I M ℝ 1} {β : SmoothForm J N ℝ 1}
    (he : e.IsStrictContactomorphism α β) (hβ : β.IsContactForm) (T : ℝ) :
    (∃ γ : ℝ → N, IsMIntegralCurve γ β.reebVectorField ∧ Function.Periodic γ T) ↔
      ∃ γ : ℝ → M, IsMIntegralCurve γ α.reebVectorField ∧ Function.Periodic γ T := by
  have hα : α.IsContactForm := he.isContactomorphism.isContactForm_iff.mpr hβ
  exact ⟨fun ⟨γ, hγ, hper⟩ ↦ ⟨e.symm ∘ γ,
      he.symm.isMIntegralCurve_reebVectorField_comp hα hγ, fun t ↦ congrArg e.symm (hper t)⟩,
    fun ⟨γ, hγ, hper⟩ ↦ ⟨e ∘ γ,
      he.isMIntegralCurve_reebVectorField_comp hβ hγ, fun t ↦ congrArg e (hper t)⟩⟩

end StrictContactomorphismReeb

end Diffeomorph

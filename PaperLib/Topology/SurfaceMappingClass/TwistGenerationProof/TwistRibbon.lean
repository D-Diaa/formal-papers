module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.DehnTwist
public import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic

import PaperLib.Topology.SurfaceMappingClass.CrossCoords
import PaperLib.Topology.SurfaceMappingClass.GeodesicIsotopy
import PaperLib.Topology.SurfaceMappingClass.GeodesicTaming
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicPrimitive
import PaperLib.Topology.SurfaceMappingClass.RibbonOneMap
import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistRibbonPlumbing
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Once-Intersecting Geodesic Ribbon Plumbing, Dehn Twist Swap, and Orientation Reversal

Under standard Lean axioms, geometric ribbon calculus for two essential simple closed geodesics
meeting in a single
transverse intersection point on `TopologicalSpace.HyperbolicSurface g hg` (`2 ≤ g`):

1. **Plumbed collar pair on `OneCrossRibbon`**: explicit periodic lifts `liftA`, `liftB` inducing
   open-embedding collar strips around `geodesicSet hg α` and `geodesicSet hg β` inside any open
   neighborhood `Kᶜ`, agreeing pointwise on the crossing square and yielding two admissible
   `IsAnnularCollar ∅` collars `ι_α, ι_β` disjoint from `K`.
2. **Universal-cover deck homomorphism of basepoint-fixing homeomorphisms**: lifts `T_α` and
   `T_β⁻¹` fixing a crossing-square basepoint `z₀` induce the exact non-abelian `Aut(Γ_g)` formulas
   `γA ↦ gB⁻¹` and `(T_α * T_β⁻¹)³ : γA ↦ gB * γA⁻¹ * gB⁻¹`.
3. **Main theorems**:
   - `TopologicalSpace.exists_dehnTwist_swap_of_inter_eq_one`: swaps `α` to `β` via
     `T_α ^ ε₁ * T_β ^ ε₂` while fixing `K` pointwise.
   - `TopologicalSpace.exists_dehnTwist_reverse_orientation_of_inter_eq_one`:
     `(T_α ^ ε₁ * T_β ^ ε₂) ^ 3` fixes `K` pointwise, fixes `α` as a curve class, and reverses the
     circle orientation of `geodesicSet hg α` (`circleOrientationHom = -1`) under every ambient
     isotopy returning it to `geodesicSet hg α`.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TopologicalSpace

/-! ### Section 1: Geodesic Straightening by Deck Element and Basepoint-Fixing Universal Lifts -/

section LiftAndStraightening

/-- Any injective loop `f : C(Circle, HyperbolicSurface g hg)` admitting a `γ`-equivariant lift
`c : C(ℝ, ℍ)` with `γ ≠ 1` has range ambiently isotopic to `closedGeodesicSet hg γ`. -/
private lemma isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift {g : ℕ} (hg : 2 ≤ g)
    {f : C(Circle, HyperbolicSurface g hg)} (hf_inj : Function.Injective f)
    {c : C(ℝ, ℍ)} {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    (hproj : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c t) = f (Circle.exp (2 * Real.pi * t)))
    (hper : ∀ t : ℝ, c (t + 1) = γ • c t) :
    IsAmbientlyIsotopicSet (Set.range f) (closedGeodesicSet hg (γ : PSL(2, ℝ)) γ.2 hne) := by
  obtain ⟨Φ₁, c₁, hc₁_proj, hc₁_per, htrans₁, hfin₁⟩ :=
    exists_ambientlyIsotopic_transverse_to_closedGeodesic hg hf_inj hne hproj hper
  let f₁ : C(Circle, HyperbolicSurface g hg) := Φ₁.final.comp f
  have hf₁_eq : ∀ u : Circle, f₁ u = Φ₁.finalHomeomorph (f u) := fun u ↦ by
    simp [f₁, AmbientIsotopy.finalHomeomorph_apply]
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦
    hf_inj (Φ₁.finalHomeomorph.injective (by rwa [← hf₁_eq, ← hf₁_eq]))
  have hrg₁ : Set.range f₁ = Φ₁.finalHomeomorph '' Set.range f := by
    ext x; simp only [Set.mem_range, Set.mem_image, hf₁_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₁_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₁ t) =
      f₁ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₁_proj t).trans (hf₁_eq _).symm
  obtain ⟨Φ₂, c₂, _, hc₂_proj, hc₂_per, hdisj₂⟩ :=
    exists_ambientIsotopy_disjoint_closedGeodesic_fixing hg hf₁_inj hne hc₁_proj' hc₁_per htrans₁
      (hrg₁ ▸ hfin₁) isClosed_empty (fun _ h ↦ False.elim h) (Set.empty_disjoint _)
      (Set.empty_disjoint _)
  let f₂ : C(Circle, HyperbolicSurface g hg) := Φ₂.final.comp f₁
  have hf₂_eq : ∀ u : Circle, f₂ u = Φ₂.finalHomeomorph (f₁ u) := fun u ↦ by
    simp [f₂, AmbientIsotopy.finalHomeomorph_apply]
  have hf₂_inj : Function.Injective f₂ := fun a b hab ↦
    hf₁_inj (Φ₂.finalHomeomorph.injective (by rwa [← hf₂_eq, ← hf₂_eq]))
  have hrg₂ : Set.range f₂ = Φ₂.finalHomeomorph '' Set.range f₁ := by
    ext x; simp only [Set.mem_range, Set.mem_image, hf₂_eq]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨f₁ u, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ ↦ ⟨u, hu⟩⟩
  have hc₂_proj' : ∀ t : ℝ, hyperbolicSurfaceProj g hg (c₂ t) =
      f₂ (Circle.exp (2 * Real.pi * t)) := fun t ↦ (hc₂_proj t).trans (hf₂_eq _).symm
  have hiso₃ := isAmbientlyIsotopicSet_closedGeodesicSet_of_disjoint hg hf₂_inj hne hc₂_proj'
    hc₂_per (hrg₂ ▸ hdisj₂)
  have hiso₁₂ : IsAmbientlyIsotopicSet (Set.range f) (Set.range f₂) :=
    ⟨Φ₁.trans Φ₂, by
      rw [hrg₂, hrg₁, AmbientIsotopy.finalHomeomorph_trans]
      exact Set.image_comp Φ₂.finalHomeomorph Φ₁.finalHomeomorph (Set.range f)⟩
  exact hiso₁₂.trans hiso₃

/-- No nontrivial element of `hyperbolicSurfaceGroup g hg` is conjugate to its own inverse. -/
private lemma not_conj_inv_hyperbolicSurfaceGroup {g : ℕ} (hg : 2 ≤ g)
    {γ : hyperbolicSurfaceGroup g hg} (hne : (γ : PSL(2, ℝ)) ≠ 1)
    {δ : hyperbolicSurfaceGroup g hg}
    (hconj : δ * γ * δ⁻¹ = γ⁻¹) : False := by
  have hconj' : (δ : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) * (δ : PSL(2, ℝ))⁻¹ = (γ : PSL(2, ℝ))⁻¹ := by
    exact_mod_cast congrArg Subtype.val hconj
  have hγinv_mem : (γ : PSL(2, ℝ))⁻¹ ∈ hyperbolicSurfaceGroup g hg := Subgroup.inv_mem _ γ.2
  have hγinv_ne : (γ : PSL(2, ℝ))⁻¹ ≠ 1 := inv_ne_one.mpr hne
  have hax_inv : hyperbolicAxis g hg (γ : PSL(2, ℝ))⁻¹ hγinv_mem hγinv_ne =
      hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
    have h2 := hyperbolicAxis_zpow hg γ.2 hne (by norm_num : (-1 : ℤ) ≠ 0)
    simpa [zpow_neg_one] using h2
  have hsmul_ax : (δ : PSL(2, ℝ)) • hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne =
      hyperbolicAxis g hg (γ : PSL(2, ℝ)) γ.2 hne := by
    rw [smul_hyperbolicAxis_eq_conj hg γ.2 hne δ.2]
    have hEq : hyperbolicAxis g hg ((δ : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) * (δ : PSL(2, ℝ))⁻¹)
        (by exact_mod_cast (δ * γ * δ⁻¹).2) (by rw [hconj']; exact hγinv_ne) =
        hyperbolicAxis g hg (γ : PSL(2, ℝ))⁻¹ hγinv_mem hγinv_ne := by
      congr 1
    exact hEq.trans hax_inv
  obtain ⟨γ₀, hγ₀prim, hγ₀gen, _⟩ := exists_primitive_generator_axisStabilizer hg γ.2 hne
  have hδ_stab : (δ : PSL(2, ℝ)) ∈ Subgroup.zpowers γ₀ :=
    hγ₀gen ▸ ⟨δ.2, hsmul_ax⟩
  have hγ_stab : (γ : PSL(2, ℝ)) ∈ Subgroup.zpowers γ₀ :=
    hγ₀gen ▸ ⟨γ.2, smul_hyperbolicAxis_self g hg (γ : PSL(2, ℝ)) γ.2 hne⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hδ_stab
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hγ_stab
  have hcomm : (δ : PSL(2, ℝ)) * (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ)) * (δ : PSL(2, ℝ)) := by
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  have hinv_eq : (γ : PSL(2, ℝ)) = (γ : PSL(2, ℝ))⁻¹ := by
    rw [← hconj', hcomm, mul_inv_cancel_right]
  have hsq : (γ : PSL(2, ℝ)) ^ (2 : ℤ) = 1 := by
    rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add, zpow_one]
    nth_rw 2 [hinv_eq]; exact mul_inv_cancel _
  have hsq_pos : 0 < hyperbolicTranslationLength g hg (γ : PSL(2, ℝ)) γ.2 hne :=
    hyperbolicTranslationLength_pos g hg (γ : PSL(2, ℝ)) γ.2 hne
  have hshift := geodesicCoordS_zpow_smul hg γ.2 hne 2
    (geodesicLine (hyperbolicAxisFrame g hg (γ : PSL(2, ℝ)) γ.2 hne) 0)
  rw [hsq, one_smul] at hshift
  push_cast at hshift; linarith

/-- Unique universal-cover homeomorphism lift `F : ℍ ≃ₜ ℍ` fixing `z₀` of any homeomorphism
`f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg` fixing `hyperbolicSurfaceProj g hg z₀`,
together with its induced deck automorphism `φ : Γ_g →* Γ_g`. -/
private lemma exists_homeomorph_lift_fixing {g : ℕ} (hg : 2 ≤ g)
    (f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg) (z₀ : ℍ)
    (hfix : f (hyperbolicSurfaceProj g hg z₀) = hyperbolicSurfaceProj g hg z₀) :
    ∃ (F : ℍ ≃ₜ ℍ) (φ : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg),
      F z₀ = z₀ ∧
      (∀ z : ℍ, hyperbolicSurfaceProj g hg (F z) = f (hyperbolicSurfaceProj g hg z)) ∧
      (∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), F (γ • z) = φ γ • F z) := by
  have hcov := isCoveringMap_hyperbolicSurfaceProj g hg
  let fp : C(ℍ, HyperbolicSurface g hg) :=
    ⟨f ∘ hyperbolicSurfaceProj g hg, f.continuous.comp hcov.continuous⟩
  have hfix' : f.symm (hyperbolicSurfaceProj g hg z₀) = hyperbolicSurfaceProj g hg z₀ := by
    apply f.injective; rw [f.apply_symm_apply, hfix]
  let fip : C(ℍ, HyperbolicSurface g hg) :=
    ⟨f.symm ∘ hyperbolicSurfaceProj g hg, f.symm.continuous.comp hcov.continuous⟩
  obtain ⟨F₀, ⟨hF₀_0, hF₀_cov⟩, -⟩ := hcov.existsUnique_continuousMap_lifts fp z₀ z₀ hfix.symm
  obtain ⟨G₀, ⟨hG₀_0, hG₀_cov⟩, -⟩ := hcov.existsUnique_continuousMap_lifts fip z₀ z₀ hfix'.symm
  have hFcov : ∀ z, hyperbolicSurfaceProj g hg (F₀ z) = f (hyperbolicSurfaceProj g hg z) :=
    congrFun hF₀_cov
  have hGcov : ∀ z, hyperbolicSurfaceProj g hg (G₀ z) = f.symm (hyperbolicSurfaceProj g hg z) :=
    congrFun hG₀_cov
  have hGF : ∀ z, G₀ (F₀ z) = z := congrFun (hcov.eq_of_comp_eq (G₀.continuous.comp F₀.continuous)
    continuous_id (funext fun z ↦ by
      change hyperbolicSurfaceProj g hg (G₀ (F₀ z)) = hyperbolicSurfaceProj g hg z
      rw [hGcov, hFcov, f.symm_apply_apply]) z₀ (by rw [hF₀_0, hG₀_0]))
  have hFG : ∀ z, F₀ (G₀ z) = z := congrFun (hcov.eq_of_comp_eq (F₀.continuous.comp G₀.continuous)
    continuous_id (funext fun z ↦ by
      change hyperbolicSurfaceProj g hg (F₀ (G₀ z)) = hyperbolicSurfaceProj g hg z
      rw [hFcov, hGcov, f.apply_symm_apply]) z₀ (by rw [hG₀_0, hF₀_0]))
  let F : ℍ ≃ₜ ℍ :=
    { toFun := F₀
      invFun := G₀
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := F₀.continuous
      continuous_invFun := G₀.continuous }
  have hF_apply : ∀ z : ℍ, F z = F₀ z := fun _ ↦ rfl
  have hex : ∀ γ : hyperbolicSurfaceGroup g hg,
      ∃ η : hyperbolicSurfaceGroup g hg, F (γ • z₀) = η • z₀ := by
    intro γ
    have hp : hyperbolicSurfaceProj g hg (F (γ • z₀)) = hyperbolicSurfaceProj g hg z₀ := by
      rw [hF_apply, hFcov, hyperbolicSurfaceProj_smul, hfix]
    obtain ⟨η, hη⟩ := (hyperbolicSurfaceProj_eq_iff g hg (F (γ • z₀)) z₀).mp hp
    exact ⟨η, hη.symm⟩
  choose φ_fun hφ_fun using hex
  have hF_eqv : ∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), F (γ • z) = φ_fun γ • F z := by
    intro γ
    exact congrFun (hcov.eq_of_comp_eq
      (F.continuous.comp (continuous_const_smul (γ : PSL(2, ℝ))))
      ((continuous_const_smul (φ_fun γ : PSL(2, ℝ))).comp F.continuous)
      (funext fun z ↦ by
        change hyperbolicSurfaceProj g hg (F₀ (γ • z)) =
          hyperbolicSurfaceProj g hg (φ_fun γ • F₀ z)
        rw [hFcov, hyperbolicSurfaceProj_smul, hyperbolicSurfaceProj_smul, hFcov])
      z₀ (by rw [hφ_fun, hF_apply, hF₀_0]))
  have hinj_smul : ∀ (η₁ η₂ : hyperbolicSurfaceGroup g hg), η₁ • z₀ = η₂ • z₀ → η₁ = η₂ := by
    intro η₁ η₂ h
    have h1 : (η₂⁻¹ * η₁) • z₀ = z₀ := by rw [mul_smul, h, inv_smul_smul]
    by_contra hne
    have hne' : ((η₂⁻¹ * η₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ≠ 1 := by
      intro h0
      exact hne (inv_mul_eq_one.mp (Subtype.ext h0)).symm
    have hpos := hyperbolicTranslationLength_pos g hg _ (η₂⁻¹ * η₁).2 hne'
    have hsh := geodesicCoordS_zpow_smul hg (η₂⁻¹ * η₁).2 hne' 1 z₀
    rw [zpow_one, Int.cast_one, one_mul] at hsh
    have h1' : ((η₂⁻¹ * η₁ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₀ = z₀ := h1
    rw [h1'] at hsh; linarith
  let φ : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg :=
    { toFun := φ_fun
      map_one' := hinj_smul (φ_fun 1) 1 (by
        have h1 : F ((1 : hyperbolicSurfaceGroup g hg) • z₀) = φ_fun 1 • z₀ := hφ_fun 1
        have h2 : (1 : hyperbolicSurfaceGroup g hg) • z₀ = z₀ := one_smul _ z₀
        rw [h2, hF_apply, hF₀_0] at h1
        exact h1.symm.trans h2.symm)
      map_mul' := fun γ₁ γ₂ ↦ hinj_smul _ _ (by
        rw [← hφ_fun (γ₁ * γ₂), mul_smul, hF_eqv, hF_eqv, hF_apply, hF₀_0, mul_smul]) }
  exact ⟨F, φ, hF₀_0, hFcov, hF_eqv⟩

/-- Evaluating the deck homomorphism `φ` induced by a lift `F` along an explicit lifted path
`c : I → ℍ` from `z₀` to `γ • z₀`. -/
private lemma lift_deckHom_apply_of_path {g : ℕ} (hg : 2 ≤ g)
    {f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg} {z₀ : ℍ}
    {F : ℍ ≃ₜ ℍ} {φ : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg}
    (hF0 : F z₀ = z₀)
    (hFcov : ∀ z, hyperbolicSurfaceProj g hg (F z) = f (hyperbolicSurfaceProj g hg z))
    (hFeqv : ∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), F (γ • z) = φ γ • F z)
    {γ η : hyperbolicSurfaceGroup g hg}
    {c c' : C(I, ℍ)} (hc0 : c 0 = z₀) (hc1 : c 1 = γ • z₀)
    (hc'0 : c' 0 = z₀) (hc'1 : c' 1 = η • z₀)
    (hproj : ∀ t : I, hyperbolicSurfaceProj g hg (c' t) = f (hyperbolicSurfaceProj g hg (c t))) :
    φ γ = η := by
  have heq : ∀ t : I, F (c t) = c' t := congrFun
    ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
      (F.continuous.comp c.continuous) c'.continuous
      (funext fun t ↦ by
        change hyperbolicSurfaceProj g hg (F (c t)) = hyperbolicSurfaceProj g hg (c' t)
        rw [hFcov, hproj])
      0 (by rw [hc0, hc'0, hF0]))
  have h1 := heq 1
  rw [hc1, hFeqv, hF0, hc'1] at h1
  by_contra hne
  have hne' : ((η⁻¹ * φ γ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ≠ 1 :=
    fun h0 ↦ hne (inv_mul_eq_one.mp (Subtype.ext h0)).symm
  have hpos := hyperbolicTranslationLength_pos g hg _ (η⁻¹ * φ γ).2 hne'
  have hfix : ((η⁻¹ * φ γ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) • z₀ = z₀ := by
    change (η⁻¹ * φ γ) • z₀ = z₀; rw [mul_smul, h1, inv_smul_smul]
  have hsh := geodesicCoordS_zpow_smul hg (η⁻¹ * φ γ).2 hne' 1 z₀
  rw [zpow_one, Int.cast_one, one_mul, hfix] at hsh; linarith

end LiftAndStraightening


section RibbonDeckAction

variable {g : ℕ} {hg : 2 ≤ g} {γA γB : PSL(2, ℝ)}
  {hγA : γA ∈ hyperbolicSurfaceGroup g hg} {hneA : γA ≠ 1}
  {hγB : γB ∈ hyperbolicSurfaceGroup g hg} {hneB : γB ≠ 1}
  {U_avoid : Set (HyperbolicSurface g hg)} {δ₀ : PSL(2, ℝ)}
  {hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ≠
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))}
  {hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg γA hγA hneA)) ∩
    Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg γB hγB hneB))).Nonempty}

namespace OneCrossRibbon

/-- Auxiliary computation of `φB gA = gA * gB⁻¹` along a 3-piece lifted path of `T_β⁻¹ ∘ cA`. -/
private lemma deckAction_collarB_on_A
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {FB : ℍ ≃ₜ ℍ} {φB : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg}
    (hFB0 : FB (ctx.liftA (3 / 16) (3 / 16)) = ctx.liftA (3 / 16) (3 / 16))
    (hFBcov : ∀ z : ℍ, hyperbolicSurfaceProj g hg (FB z) =
      ctx.isAnnularCollar_collarB.twistHomeomorph (-1) (hyperbolicSurfaceProj g hg z))
    (hFBeqv : ∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), FB (γ • z) = φB γ • FB z) :
    let gA : hyperbolicSurfaceGroup g hg := ⟨γA, hγA⟩
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    φB gA = gA * gB⁻¹ := by
  intro gA gB
  let hB := ctx.isAnnularCollar_collarB
  let z₀ : ℍ := ctx.liftA (3 / 16) (3 / 16)
  have hz₀_eq : z₀ = ctx.liftB (3 / 16) (3 / 16) :=
    ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num)
  let cA : C(I, ℍ) := ⟨fun t ↦ ctx.liftA (3 / 16 + t.1) (3 / 16),
    ctx.continuous_liftA.comp
      ((continuous_const.add continuous_subtype_val).prodMk continuous_const)⟩
  have hcA0 : cA 0 = z₀ := by change ctx.liftA (3 / 16 + 0) (3 / 16) = z₀; simp [z₀]
  have hcA1 : cA 1 = gA • z₀ := by
    change ctx.liftA (3 / 16 + 1) (3 / 16) = gA • z₀
    have h1 := ctx.liftA_add_int (3 / 16) (3 / 16) 1
    simpa only [Int.cast_one, zpow_one] using h1
  obtain ⟨gA_psl, hgA_psl⟩ : ∃ x : PSL(2, ℝ), x = (gA : PSL(2, ℝ)) := ⟨_, rfl⟩
  obtain ⟨gB_psl, hgB_psl⟩ : ∃ x : PSL(2, ℝ), x = (gB : PSL(2, ℝ)) := ⟨_, rfl⟩
  obtain ⟨gABinv_psl, hgABinv_psl⟩ : ∃ x : PSL(2, ℝ),
      x = ((gA * gB⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) := ⟨_, rfl⟩
  have hgABinv_mul : gA_psl * gB_psl⁻¹ = gABinv_psl := by
    rw [hgA_psl, hgB_psl, hgABinv_psl]; rfl
  let cBA_fun : I → ℍ := fun t ↦
    if t.1 ≤ 11 / 16 then ctx.liftA (3 / 16 + t.1) (3 / 16)
    else if t.1 ≤ 15 / 16 then gA_psl • ctx.liftB (t.1 - 13 / 16) (47 / 16 - 4 * t.1)
    else gABinv_psl • ctx.liftB (t.1 - 13 / 16) (3 / 16)
  have hcBA_cont : Continuous cBA_fun := by
    have h1 : Continuous (fun t : I ↦ ctx.liftA (3 / 16 + t.1) (3 / 16)) :=
      ctx.continuous_liftA.comp
        ((continuous_const.add continuous_subtype_val).prodMk continuous_const)
    have h2 : Continuous (fun t : I ↦ gA_psl • ctx.liftB (t.1 - 13 / 16) (47 / 16 - 4 * t.1)) :=
      Continuous.const_smul (ctx.continuous_liftB.comp
        ((continuous_subtype_val.sub continuous_const).prodMk
          (continuous_const.sub (continuous_const.mul continuous_subtype_val)))) gA_psl
    have h3 : Continuous (fun t : I ↦ gABinv_psl • ctx.liftB (t.1 - 13 / 16) (3 / 16)) :=
      Continuous.const_smul (ctx.continuous_liftB.comp
        ((continuous_subtype_val.sub continuous_const).prodMk continuous_const)) gABinv_psl
    have h23 : Continuous (fun t : I ↦ if t.1 ≤ 15 / 16 then
        gA_psl • ctx.liftB (t.1 - 13 / 16) (47 / 16 - 4 * t.1)
        else gABinv_psl • ctx.liftB (t.1 - 13 / 16) (3 / 16)) := by
      refine continuous_if_le continuous_subtype_val continuous_const h2.continuousOn
        h3.continuousOn (fun t ht ↦ ?_)
      have ht' : t.1 = 15 / 16 := ht
      have harg : (47 / 16 - 4 * t.1 : ℝ) = 3 / 16 + (-1 : ℤ) := by rw [ht']; push_cast; norm_num
      have h_inv_eq :
          (((⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹ :
            hyperbolicSurfaceGroup g hg)⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) =
          gB_psl⁻¹ := by
        rw [hgB_psl]; rfl
      rw [harg, ctx.liftB_add_int, zpow_neg_one, Subgroup.smul_def, h_inv_eq]
      change gA_psl • (gB_psl⁻¹ • ctx.liftB (t.1 - 13 / 16) (3 / 16)) =
        gABinv_psl • ctx.liftB (t.1 - 13 / 16) (3 / 16)
      rw [← mul_smul, hgABinv_mul]
    refine continuous_if_le continuous_subtype_val continuous_const h1.continuousOn h23.continuousOn
      (fun t ht ↦ ?_)
    have ht' : t.1 = 11 / 16 := ht
    have harg1 : (3 / 16 + t.1 : ℝ) = -(1 / 8 : ℝ) + (1 : ℤ) := by rw [ht']; push_cast; norm_num
    have harg2 : (t.1 - 13 / 16 : ℝ) = -(1 / 8) := by rw [ht']; norm_num
    have harg3 : (47 / 16 - 4 * t.1 : ℝ) = 3 / 16 := by rw [ht']; norm_num
    rw [harg1, ctx.liftA_add_int, zpow_one, ite_eq_left (by rw [ht']; norm_num),
      harg2, harg3, ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num), Subgroup.smul_def,
      ← hgA_psl]
  let cBA : C(I, ℍ) := ⟨cBA_fun, hcBA_cont⟩
  have hcBA0 : cBA 0 = z₀ := by
    change cBA_fun 0 = z₀; dsimp only [cBA_fun]; rw [ite_eq_left (by norm_num)]; simp [z₀]
  have hcBA1 : cBA 1 = (gA * gB⁻¹) • z₀ := by
    change cBA_fun 1 = (gA * gB⁻¹) • z₀
    dsimp only [cBA_fun]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [show (((1 : I) : ℝ) - 13 / 16 : ℝ) = 3 / 16 by norm_num, ← hz₀_eq,
      Subgroup.smul_def, hgABinv_psl]
  have hBA_proj : ∀ t : I,
      hyperbolicSurfaceProj g hg (cBA t) =
        hB.twistHomeomorph (-1) (hyperbolicSurfaceProj g hg (cA t)) := by
    intro t
    change hyperbolicSurfaceProj g hg (cBA_fun t) =
      hB.twistHomeomorph (-1) (ctx.stripA (((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ)), 3 / 16))
    dsimp only [cBA_fun]
    by_cases h1 : t.1 ≤ 11 / 16
    · rw [ite_eq_left h1]
      symm
      by_cases h1lt : t.1 < 11 / 16
      · refine hB.twistHomeomorph_apply_of_notMem_range (-1) fun hmem ↦ ?_
        obtain ⟨n, hn⟩ := ctx.stripA_mem_range_collarB_imp (by norm_num) hmem
        have hlo : (n : ℝ) < 1 := by linarith [(abs_le.mp hn).1, t.2.1]
        have hhi : (0 : ℝ) < n := by linarith [(abs_le.mp hn).2, t.2.1]
        have hlo' : n < 1 := by exact_mod_cast hlo
        have hhi' : 0 < n := by exact_mod_cast hhi
        omega
      · have ht : t.1 = 11 / 16 := le_antisymm h1 (not_lt.mp h1lt)
        have hcol : ctx.stripA (((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ)), 3 / 16) =
            ctx.collarB (((3 / 16 : ℝ) : AddCircle (1 : ℝ)), ⟨0, le_rfl, zero_le_one⟩) := by
          rw [ht, ctx.stripA_apply_coe,
            show (3 / 16 + 11 / 16 : ℝ) = (-(1 / 8 : ℝ)) + (1 : ℤ) by push_cast; norm_num,
            ctx.liftA_add_int, hyperbolicSurfaceProj_smul,
            ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num)]
          change _ = hyperbolicSurfaceProj g hg (ctx.liftB ((2 * (0 : ℝ) - 1) / 8) (3 / 16))
          norm_num
        rw [hcol, hB.twistHomeomorph_apply_collar, annulusTwistHomeo_apply]
        simp only [Int.cast_neg, Int.cast_one, mul_zero, QuotientAddGroup.mk_zero, add_zero]
        rw [← hcol, ctx.stripA_apply_coe]
    · push Not at h1
      by_cases h2 : t.1 ≤ 15 / 16
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, hgA_psl]
        change hyperbolicSurfaceProj g hg (gA • ctx.liftB (t.1 - 13 / 16) (47 / 16 - 4 * t.1)) =
          _
        rw [hyperbolicSurfaceProj_smul]
        let s_val : ℝ := 4 * t.1 - 11 / 4
        have hs0 : 0 ≤ s_val := by dsimp [s_val]; linarith
        have hs1 : s_val ≤ 1 := by dsimp [s_val]; linarith
        have hcol : ctx.stripA (((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ)), 3 / 16) =
            ctx.collarB (((3 / 16 : ℝ) : AddCircle (1 : ℝ)), ⟨s_val, hs0, hs1⟩) := by
          rw [ctx.stripA_apply_coe,
            show (3 / 16 + t.1 : ℝ) = (t.1 - 13 / 16) + (1 : ℤ) by push_cast; ring,
            ctx.liftA_add_int, hyperbolicSurfaceProj_smul,
            ctx.liftA_eq_liftB_on_square (abs_le.mpr ⟨by linarith, by linarith⟩) (by norm_num)]
          change _ = hyperbolicSurfaceProj g hg (ctx.liftB ((2 * s_val - 1) / 8) (3 / 16))
          rw [show (2 * s_val - 1) / 8 = t.1 - 13 / 16 by dsimp [s_val]; ring]
        rw [hcol, hB.twistHomeomorph_apply_collar, annulusTwistHomeo_apply]
        change hyperbolicSurfaceProj g hg (ctx.liftB (t.1 - 13 / 16) (47 / 16 - 4 * t.1)) =
          ctx.stripB ((2 * s_val - 1) / 8,
            (((3 / 16 : ℝ) : AddCircle (1 : ℝ)) + (((-1 : ℤ) : ℝ) * s_val : ℝ)))
        rw [show (2 * s_val - 1) / 8 = t.1 - 13 / 16 by dsimp [s_val]; ring,
          ← QuotientAddGroup.mk_add, ctx.stripB_apply_coe]
        congr 2; dsimp [s_val]; push_cast; ring
      · push Not at h2
        rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), hgABinv_psl]
        change hyperbolicSurfaceProj g hg
            ((gA * gB⁻¹ : hyperbolicSurfaceGroup g hg) • ctx.liftB (t.1 - 13 / 16) (3 / 16)) =
          _
        rw [hyperbolicSurfaceProj_smul]
        symm
        have hnotB : ctx.stripA (((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ)), 3 / 16) ∉
            Set.range ctx.collarB := fun hmem ↦ by
          obtain ⟨n, hn⟩ := ctx.stripA_mem_range_collarB_imp (by norm_num) hmem
          have hlo : (1 : ℝ) < n := by linarith [(abs_le.mp hn).2, t.2.2]
          have hhi : (n : ℝ) < 2 := by linarith [(abs_le.mp hn).1, t.2.2]
          have hlo' : 1 < n := by exact_mod_cast hlo
          have hhi' : n < 2 := by exact_mod_cast hhi
          omega
        rw [hB.twistHomeomorph_apply_of_notMem_range (-1) hnotB, ctx.stripA_apply_coe,
          show (3 / 16 + t.1 : ℝ) = (t.1 - 13 / 16) + (1 : ℤ) by push_cast; ring,
          ctx.liftA_add_int, hyperbolicSurfaceProj_smul,
          ctx.liftA_eq_liftB_on_square (abs_le.mpr ⟨by linarith, by linarith [t.2.2]⟩)
            (by norm_num)]
  exact lift_deckHom_apply_of_path hg hFB0 hFBcov hFBeqv hcA0 hcA1 hcBA0 hcBA1 hBA_proj

/-- Auxiliary computation of `φA gB = gB * gA` along a 3-piece lifted path of `T_α ∘ cB`. -/
private lemma deckAction_collarA_on_B
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀)
    {FA : ℍ ≃ₜ ℍ} {φA : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg}
    (hFA0 : FA (ctx.liftA (3 / 16) (3 / 16)) = ctx.liftA (3 / 16) (3 / 16))
    (hFAcov : ∀ z : ℍ, hyperbolicSurfaceProj g hg (FA z) =
      ctx.isAnnularCollar_collarA.twistHomeomorph 1 (hyperbolicSurfaceProj g hg z))
    (hFAeqv : ∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), FA (γ • z) = φA γ • FA z) :
    let gA : hyperbolicSurfaceGroup g hg := ⟨γA, hγA⟩
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    φA gB = gB * gA := by
  intro gA gB
  let hA := ctx.isAnnularCollar_collarA
  let z₀ : ℍ := ctx.liftA (3 / 16) (3 / 16)
  have hz₀_eq : z₀ = ctx.liftB (3 / 16) (3 / 16) :=
    ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num)
  let cB : C(I, ℍ) := ⟨fun t ↦ ctx.liftB (3 / 16) (3 / 16 + t.1),
    ctx.continuous_liftB.comp
      (continuous_const.prodMk (continuous_const.add continuous_subtype_val))⟩
  have hcB0 : cB 0 = z₀ := by change ctx.liftB (3 / 16) (3 / 16 + 0) = z₀; simp [hz₀_eq]
  have hcB1 : cB 1 = gB • z₀ := by
    change ctx.liftB (3 / 16) (3 / 16 + 1) = gB • z₀
    rw [hz₀_eq]
    have h1 := ctx.liftB_add_int (3 / 16) (3 / 16) 1
    simpa only [Int.cast_one, zpow_one] using h1
  obtain ⟨gA_psl, hgA_psl⟩ : ∃ x : PSL(2, ℝ), x = (gA : PSL(2, ℝ)) := ⟨_, rfl⟩
  obtain ⟨gB_psl, hgB_psl⟩ : ∃ x : PSL(2, ℝ), x = (gB : PSL(2, ℝ)) := ⟨_, rfl⟩
  obtain ⟨gBA_psl, hgBA_psl⟩ : ∃ x : PSL(2, ℝ),
      x = ((gB * gA : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) := ⟨_, rfl⟩
  have hgBA_mul : gB_psl * gA_psl = gBA_psl := by
    rw [hgA_psl, hgB_psl, hgBA_psl]; rfl
  let cAB_fun : I → ℍ := fun t ↦
    if t.1 ≤ 11 / 16 then ctx.liftB (3 / 16) (3 / 16 + t.1)
    else if t.1 ≤ 15 / 16 then gB_psl • ctx.liftA (4 * t.1 - 41 / 16) (t.1 - 13 / 16)
    else gBA_psl • ctx.liftA (3 / 16) (t.1 - 13 / 16)
  have hcAB_cont : Continuous cAB_fun := by
    have h1 : Continuous (fun t : I ↦ ctx.liftB (3 / 16) (3 / 16 + t.1)) :=
      ctx.continuous_liftB.comp
        (continuous_const.prodMk (continuous_const.add continuous_subtype_val))
    have h2 : Continuous (fun t : I ↦ gB_psl • ctx.liftA (4 * t.1 - 41 / 16) (t.1 - 13 / 16)) :=
      Continuous.const_smul (ctx.continuous_liftA.comp
        (((continuous_const.mul continuous_subtype_val).sub continuous_const).prodMk
          (continuous_subtype_val.sub continuous_const))) gB_psl
    have h3 : Continuous (fun t : I ↦ gBA_psl • ctx.liftA (3 / 16) (t.1 - 13 / 16)) :=
      Continuous.const_smul (ctx.continuous_liftA.comp
        (continuous_const.prodMk (continuous_subtype_val.sub continuous_const))) gBA_psl
    have h23 : Continuous (fun t : I ↦ if t.1 ≤ 15 / 16 then
        gB_psl • ctx.liftA (4 * t.1 - 41 / 16) (t.1 - 13 / 16)
        else gBA_psl • ctx.liftA (3 / 16) (t.1 - 13 / 16)) := by
      refine continuous_if_le continuous_subtype_val continuous_const h2.continuousOn
        h3.continuousOn (fun t ht ↦ ?_)
      have ht' : t.1 = 15 / 16 := ht
      have harg : (4 * t.1 - 41 / 16 : ℝ) = 3 / 16 + (1 : ℤ) := by rw [ht']; push_cast; norm_num
      rw [harg, ctx.liftA_add_int, zpow_one, Subgroup.smul_def, ← hgA_psl]
      change gB_psl • (gA_psl • ctx.liftA (3 / 16) (t.1 - 13 / 16)) =
        gBA_psl • ctx.liftA (3 / 16) (t.1 - 13 / 16)
      rw [← mul_smul, hgBA_mul]
    refine continuous_if_le continuous_subtype_val continuous_const h1.continuousOn h23.continuousOn
      (fun t ht ↦ ?_)
    have ht' : t.1 = 11 / 16 := ht
    have harg1 : (3 / 16 + t.1 : ℝ) = -(1 / 8 : ℝ) + (1 : ℤ) := by rw [ht']; push_cast; norm_num
    have harg2 : (t.1 - 13 / 16 : ℝ) = -(1 / 8) := by rw [ht']; norm_num
    have harg3 : (4 * t.1 - 41 / 16 : ℝ) = 3 / 16 := by rw [ht']; norm_num
    rw [harg1, ctx.liftB_add_int, zpow_one, ite_eq_left (by rw [ht']; norm_num),
      harg2, harg3, ← ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num), Subgroup.smul_def,
      ← hgB_psl]
  let cAB : C(I, ℍ) := ⟨cAB_fun, hcAB_cont⟩
  have hcAB0 : cAB 0 = z₀ := by
    change cAB_fun 0 = z₀; dsimp only [cAB_fun]; rw [ite_eq_left (by norm_num)]; simp [hz₀_eq]
  have hcAB1 : cAB 1 = (gB * gA) • z₀ := by
    change cAB_fun 1 = (gB * gA) • z₀
    dsimp only [cAB_fun]; rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
    rw [show (((1 : I) : ℝ) - 13 / 16 : ℝ) = 3 / 16 by norm_num,
      Subgroup.smul_def, hgBA_psl]
  have hAB_proj : ∀ t : I,
      hyperbolicSurfaceProj g hg (cAB t) =
        hA.twistHomeomorph 1 (hyperbolicSurfaceProj g hg (cB t)) := by
    intro t
    change hyperbolicSurfaceProj g hg (cAB_fun t) =
      hA.twistHomeomorph 1 (ctx.stripB (3 / 16, ((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ))))
    dsimp only [cAB_fun]
    by_cases h1 : t.1 ≤ 11 / 16
    · rw [ite_eq_left h1]
      symm
      by_cases h1lt : t.1 < 11 / 16
      · refine hA.twistHomeomorph_apply_of_notMem_range 1 fun hmem ↦ ?_
        obtain ⟨n, hn⟩ := ctx.stripB_mem_range_collarA_imp (by norm_num) hmem
        have hlo : (n : ℝ) < 1 := by linarith [(abs_le.mp hn).1, t.2.1]
        have hhi : (0 : ℝ) < n := by linarith [(abs_le.mp hn).2, t.2.1]
        have hlo' : n < 1 := by exact_mod_cast hlo
        have hhi' : 0 < n := by exact_mod_cast hhi
        omega
      · have ht : t.1 = 11 / 16 := le_antisymm h1 (not_lt.mp h1lt)
        have hcol : ctx.stripB (3 / 16, ((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ))) =
            ctx.collarA (((3 / 16 : ℝ) : AddCircle (1 : ℝ)), ⟨0, le_rfl, zero_le_one⟩) := by
          rw [ht, ctx.stripB_apply_coe,
            show (3 / 16 + 11 / 16 : ℝ) = (-(1 / 8 : ℝ)) + (1 : ℤ) by push_cast; norm_num,
            ctx.liftB_add_int, hyperbolicSurfaceProj_smul,
            ← ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num)]
          change _ = hyperbolicSurfaceProj g hg (ctx.liftA (3 / 16) ((2 * (0 : ℝ) - 1) / 8))
          norm_num
        rw [hcol, hA.twistHomeomorph_apply_collar, annulusTwistHomeo_apply]
        simp only [Int.cast_one, mul_zero, QuotientAddGroup.mk_zero, add_zero]
        rw [← hcol, ctx.stripB_apply_coe]
    · push Not at h1
      by_cases h2 : t.1 ≤ 15 / 16
      · rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, hgB_psl]
        change hyperbolicSurfaceProj g hg (gB • ctx.liftA (4 * t.1 - 41 / 16) (t.1 - 13 / 16)) =
          _
        rw [hyperbolicSurfaceProj_smul]
        let s_val : ℝ := 4 * t.1 - 11 / 4
        have hs0 : 0 ≤ s_val := by dsimp [s_val]; linarith
        have hs1 : s_val ≤ 1 := by dsimp [s_val]; linarith
        have hcol : ctx.stripB (3 / 16, ((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ))) =
            ctx.collarA (((3 / 16 : ℝ) : AddCircle (1 : ℝ)), ⟨s_val, hs0, hs1⟩) := by
          rw [ctx.stripB_apply_coe,
            show (3 / 16 + t.1 : ℝ) = (t.1 - 13 / 16) + (1 : ℤ) by push_cast; ring,
            ctx.liftB_add_int, hyperbolicSurfaceProj_smul,
            ← ctx.liftA_eq_liftB_on_square (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)]
          change _ = hyperbolicSurfaceProj g hg (ctx.liftA (3 / 16) ((2 * s_val - 1) / 8))
          rw [show (2 * s_val - 1) / 8 = t.1 - 13 / 16 by dsimp [s_val]; ring]
        rw [hcol, hA.twistHomeomorph_apply_collar, annulusTwistHomeo_apply]
        change hyperbolicSurfaceProj g hg (ctx.liftA (4 * t.1 - 41 / 16) (t.1 - 13 / 16)) =
          ctx.stripA ((((3 / 16 : ℝ) : AddCircle (1 : ℝ)) + (((1 : ℤ) : ℝ) * s_val : ℝ)),
            (2 * s_val - 1) / 8)
        rw [show (2 * s_val - 1) / 8 = t.1 - 13 / 16 by dsimp [s_val]; ring,
          ← QuotientAddGroup.mk_add, ctx.stripA_apply_coe]
        congr 2; dsimp [s_val]; push_cast; ring
      · push Not at h2
        rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), hgBA_psl]
        change hyperbolicSurfaceProj g hg
            ((gB * gA : hyperbolicSurfaceGroup g hg) • ctx.liftA (3 / 16) (t.1 - 13 / 16)) =
          _
        rw [hyperbolicSurfaceProj_smul]
        symm
        have hnotA : ctx.stripB (3 / 16, ((3 / 16 + t.1 : ℝ) : AddCircle (1 : ℝ))) ∉
            Set.range ctx.collarA := fun hmem ↦ by
          obtain ⟨n, hn⟩ := ctx.stripB_mem_range_collarA_imp (by norm_num) hmem
          have hlo : (1 : ℝ) < n := by linarith [(abs_le.mp hn).2, t.2.2]
          have hhi : (n : ℝ) < 2 := by linarith [(abs_le.mp hn).1, t.2.2]
          have hlo' : 1 < n := by exact_mod_cast hlo
          have hhi' : n < 2 := by exact_mod_cast hhi
          omega
        rw [hA.twistHomeomorph_apply_of_notMem_range 1 hnotA, ctx.stripB_apply_coe,
          show (3 / 16 + t.1 : ℝ) = (t.1 - 13 / 16) + (1 : ℤ) by push_cast; ring,
          ctx.liftB_add_int, hyperbolicSurfaceProj_smul,
          ← ctx.liftA_eq_liftB_on_square (by norm_num)
            (abs_le.mpr ⟨by linarith, by linarith [t.2.2]⟩)]
  exact lift_deckHom_apply_of_path hg hFA0 hFAcov hFAeqv hcB0 hcB1 hcAB0 hcAB1 hAB_proj

/-- Computing the deck-group action of `T_α = collarA.twistHomeomorph 1` and
`T_β⁻¹ = collarB.twistHomeomorph (-1)` at the basepoint `z₀ = liftA (3/16) (3/16)`. -/
private lemma deckAction_collarTwists
    (ctx : OneCrossRibbon hg hγA hneA hγB hneB U_avoid δ₀ hne₀ hint₀) :
    let hA := ctx.isAnnularCollar_collarA
    let hB := ctx.isAnnularCollar_collarB
    let f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
      hA.twistHomeomorph 1 * hB.twistHomeomorph (-1)
    let gA : hyperbolicSurfaceGroup g hg := ⟨γA, hγA⟩
    let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨γB, hγB⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
    ∃ (F : ℍ ≃ₜ ℍ) (φ : hyperbolicSurfaceGroup g hg →* hyperbolicSurfaceGroup g hg),
      (∀ z : ℍ, hyperbolicSurfaceProj g hg (F z) = f (hyperbolicSurfaceProj g hg z)) ∧
      (∀ (γ : hyperbolicSurfaceGroup g hg) (z : ℍ), F (γ • z) = φ γ • F z) ∧
      φ gA = gB⁻¹ ∧ φ gB = gB * gA := by
  intro hA hB f gA gB
  let z₀ : ℍ := ctx.liftA (3 / 16) (3 / 16)
  have hz₀_eq : z₀ = ctx.liftB (3 / 16) (3 / 16) :=
    ctx.liftA_eq_liftB_on_square (by norm_num) (by norm_num)
  have hnotA_316 : ∀ x : ℝ,
      ctx.stripA ((x : AddCircle (1 : ℝ)), (3 / 16 : ℝ)) ∉ Set.range ctx.collarA := by
    intro x ⟨⟨u, s⟩, h⟩
    have hmem₁ : (u, (2 * s.1 - 1) / 8) ∈ Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) :=
      ⟨trivial, by linarith [s.2.1], by linarith [s.2.2]⟩
    have hmem₂ : ((x : AddCircle (1 : ℝ)), (3 / 16 : ℝ)) ∈
        Set.univ ×ˢ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) := ⟨trivial, by norm_num, by norm_num⟩
    have h2 := congrArg Prod.snd (ctx.injOn_stripA hmem₁ hmem₂ h)
    dsimp only at h2; linarith [s.2.2]
  have hnotB_316 : ∀ y : ℝ,
      ctx.stripB ((3 / 16 : ℝ), (y : AddCircle (1 : ℝ))) ∉ Set.range ctx.collarB := by
    intro y ⟨⟨v, s⟩, h⟩
    have hmem₁ : ((2 * s.1 - 1) / 8, v) ∈ Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ :=
      ⟨⟨by linarith [s.2.1], by linarith [s.2.2]⟩, trivial⟩
    have hmem₂ : ((3 / 16 : ℝ), (y : AddCircle (1 : ℝ))) ∈
        Set.Ioo (-(1 / 4 : ℝ)) (1 / 4) ×ˢ Set.univ := ⟨⟨by norm_num, by norm_num⟩, trivial⟩
    have h1 := congrArg Prod.fst (ctx.injOn_stripB hmem₁ hmem₂ h)
    dsimp only at h1; linarith [s.2.2]
  have hfixA :
      hA.twistHomeomorph 1 (hyperbolicSurfaceProj g hg z₀) = hyperbolicSurfaceProj g hg z₀ :=
    hA.twistHomeomorph_apply_of_notMem_range 1 (hnotA_316 (3 / 16))
  have hfixB :
      hB.twistHomeomorph (-1) (hyperbolicSurfaceProj g hg z₀) = hyperbolicSurfaceProj g hg z₀ :=
    hB.twistHomeomorph_apply_of_notMem_range (-1) (hz₀_eq ▸ hnotB_316 (3 / 16))
  obtain ⟨FA, φA, hFA0, hFAcov, hFAeqv⟩ :=
    exists_homeomorph_lift_fixing hg (hA.twistHomeomorph 1) z₀ hfixA
  obtain ⟨FB, φB, hFB0, hFBcov, hFBeqv⟩ :=
    exists_homeomorph_lift_fixing hg (hB.twistHomeomorph (-1)) z₀ hfixB
  let cA : C(I, ℍ) := ⟨fun t ↦ ctx.liftA (3 / 16 + t.1) (3 / 16),
    ctx.continuous_liftA.comp
      ((continuous_const.add continuous_subtype_val).prodMk continuous_const)⟩
  let cB : C(I, ℍ) := ⟨fun t ↦ ctx.liftB (3 / 16) (3 / 16 + t.1),
    ctx.continuous_liftB.comp
      (continuous_const.prodMk (continuous_const.add continuous_subtype_val))⟩
  have hcA0 : cA 0 = z₀ := by change ctx.liftA (3 / 16 + 0) (3 / 16) = z₀; simp [z₀]
  have hcA1 : cA 1 = gA • z₀ := by
    change ctx.liftA (3 / 16 + 1) (3 / 16) = gA • z₀
    have h1 := ctx.liftA_add_int (3 / 16) (3 / 16) 1
    simpa only [Int.cast_one, zpow_one] using h1
  have hcB0 : cB 0 = z₀ := by change ctx.liftB (3 / 16) (3 / 16 + 0) = z₀; simp [hz₀_eq]
  have hcB1 : cB 1 = gB • z₀ := by
    change ctx.liftB (3 / 16) (3 / 16 + 1) = gB • z₀
    rw [hz₀_eq]
    have h1 := ctx.liftB_add_int (3 / 16) (3 / 16) 1
    simpa only [Int.cast_one, zpow_one] using h1
  have hφA_A : φA gA = gA := lift_deckHom_apply_of_path hg hFA0 hFAcov hFAeqv
    hcA0 hcA1 hcA0 hcA1 (fun t ↦ (hA.twistHomeomorph_apply_of_notMem_range 1 (hnotA_316 _)).symm)
  have hφB_B : φB gB = gB := lift_deckHom_apply_of_path hg hFB0 hFBcov hFBeqv
    hcB0 hcB1 hcB0 hcB1 (fun t ↦ (hB.twistHomeomorph_apply_of_notMem_range (-1) (hnotB_316 _)).symm)
  have hφB_A : φB gA = gA * gB⁻¹ := deckAction_collarB_on_A ctx hFB0 hFBcov hFBeqv
  have hφA_B : φA gB = gB * gA := deckAction_collarA_on_B ctx hFA0 hFAcov hFAeqv
  refine ⟨FA * FB, φA.comp φB, fun z ↦ ?_, fun γ z ↦ ?_, ?_, ?_⟩
  · change hyperbolicSurfaceProj g hg (FA (FB z)) = hA.twistHomeomorph 1 (hB.twistHomeomorph (-1) _)
    rw [hFAcov, hFBcov]
  · change FA (FB (γ • z)) = φA (φB γ) • FA (FB z)
    rw [hFBeqv, hFAeqv]
  · change φA (φB gA) = gB⁻¹
    have h1 : φA (φB gA) = φA (gA * gB⁻¹) := congrArg φA hφB_A
    have h2 : φA (gA * gB⁻¹) = φA gA * (φA gB)⁻¹ := by rw [map_mul, map_inv]
    rw [h1, h2, hφA_A, hφA_B]
    group
  · change φA (φB gB) = gB * gA
    exact (congrArg φA hφB_B).trans hφA_B

end OneCrossRibbon

/-- Construct a `OneCrossRibbon` context avoiding any closed set `K` disjoint from
`geodesicSet hg α ∪ geodesicSet hg β`. -/
private lemma exists_oneCrossRibbon_disjoint {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1)
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α ∪ geodesicSet hg β) K) :
    let rA := geodesicRep hg α
    let rB := geodesicRep hg β
    ∃ (δ₀ : PSL(2, ℝ))
      (hne₀ : Set.range (geodesicLine (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)) ≠
        Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one)))
      (hint₀ : (Set.range (geodesicLine (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)) ∩
        Set.range (geodesicLine (δ₀ * hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one))).Nonempty),
      Nonempty (OneCrossRibbon hg rA.mem rA.ne_one rB.mem rB.ne_one Kᶜ δ₀ hne₀ hint₀) := by
  intro rA rB
  have hAB_ne : geodesicSet hg α ≠ geodesicSet hg β := by
    intro hAB
    rw [hAB, Set.inter_self] at hcard
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard
    exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg β)
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ :=
    exists_crossing_lift_of_inter_eq_one hg rA.mem rA.ne_one rB.mem rB.ne_one hAB_ne hcard
  have hℓA := hyperbolicTranslationLength_pos g hg rA.γ rA.mem rA.ne_one
  have hℓB := hyperbolicTranslationLength_pos g hg rB.γ rB.mem rB.ne_one
  have hcov : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ∩
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one ⊆
      ⋃ _ : Unit, Set.singleton (hyperbolicSurfaceProj g hg
        (crossCoordsHomeo (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)
          (δ₀ * hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one) hne₀ hint₀ (0, 0))) := by
    rw [Set.iUnion_const]
    exact hcover
  have hAB_sub : closedGeodesicSet hg rA.γ rA.mem rA.ne_one ∪
      closedGeodesicSet hg rB.γ rB.mem rB.ne_one ⊆ Kᶜ := by
    rw [← geodesicSet_def hg α, ← geodesicSet_def hg β]
    exact Set.subset_compl_iff_disjoint_right.mpr hdisj
  obtain ⟨ε, hε, δ, hδ, hembA, hembB, hUA, hUB, hosc, hinter⟩ :=
    exists_collar_crossing_boxes hg rA.mem rA.ne_one rA.prim rA.axis_disj
      rB.mem rB.ne_one rB.prim rB.axis_disj
      (fun _ : Unit ↦ δ₀) (fun _ ↦ hδ₀) (fun _ ↦ hne₀) (fun _ ↦ hint₀)
      hcov hK.isOpen_compl hAB_sub
      (div_pos hℓA (by norm_num : (0 : ℝ) < 4))
      (div_pos hℓB (by norm_num : (0 : ℝ) < 4))
  classical
  refine ⟨δ₀, hne₀, hint₀, ⟨{
    hδ₀ := hδ₀
    posSign := decide (crossingSign (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)
      (δ₀ * hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one))
    hsign := by
      by_cases hc : crossingSign (hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one)
        (δ₀ * hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one)
      · simp [hc]
      · simp [hc]
    ε := ε
    δ := δ
    hε := hε
    hδ := hδ
    hembA := hembA
    hembB := hembB
    hUA := hUA
    hUB := hUB
    hosc := fun p hp1 hp2 ↦ hosc () p hp1 hp2
    hinter := by simpa only [Set.iUnion_const] using hinter }⟩⟩

/-- Canonical equivariant lift `cA : C(ℝ, ℍ)` of `closedGeodesicMap` for `geodesicRep hg α`. -/
private def geodesicAxisLift {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) : C(ℝ, ℍ) :=
  ⟨fun t ↦ geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one)
    (t * hyperbolicTranslationLength g hg (geodesicRep hg α).γ (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one), by
    have hcont : Continuous (geodesicLine (hyperbolicAxisFrame g hg (geodesicRep hg α).γ
        (geodesicRep hg α).mem (geodesicRep hg α).ne_one)) := by
      rw [show geodesicLine _ = fun s ↦ geodesicCoordInv _ (s, 0) from
        funext fun s ↦ (geodesicCoordInv_zero _ s).symm]
      exact (geodesicCoordsHomeo _).symm.continuous.comp (continuous_id.prodMk continuous_const)
    exact hcont.comp (continuous_id.mul continuous_const)⟩

private lemma geodesicAxisLift_proj {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) (t : ℝ) :
    hyperbolicSurfaceProj g hg (geodesicAxisLift hg α t) =
      closedGeodesicMap hg (geodesicRep hg α).γ (geodesicRep hg α).mem (geodesicRep hg α).ne_one
        (Circle.exp (2 * Real.pi * t)) := by
  change hyperbolicSurfaceProj g hg (geodesicLine _ _) = _
  rw [closedGeodesicMap_apply_exp]

private lemma geodesicAxisLift_per {g : ℕ} (hg : 2 ≤ g)
    (α : EssentialCurveClass (HyperbolicSurface g hg)) (t : ℝ) :
    geodesicAxisLift hg α (t + 1) =
      (⟨(geodesicRep hg α).γ, (geodesicRep hg α).mem⟩ : hyperbolicSurfaceGroup g hg) •
        geodesicAxisLift hg α t := by
  change geodesicLine _ ((t + 1) * _) =
    (⟨(geodesicRep hg α).γ, (geodesicRep hg α).mem⟩ : hyperbolicSurfaceGroup g hg) •
      geodesicLine _ (t * _)
  rw [add_mul, one_mul, Subgroup.smul_def]
  simpa only [zpow_one, Int.cast_one, one_mul] using
    (zpow_smul_geodesicLine_hyperbolicAxisFrame hg (geodesicRep hg α).mem
      (geodesicRep hg α).ne_one 1 _).symm

end RibbonDeckAction

/-! ### Section 3: Main 1-Intersection Dehn Twist Swap and Orientation Reversal Theorems -/

section MainSwapAndReversal

/-- **1-Intersection Dehn Twist Swap**: given two essential curve classes `α, β` on
`HyperbolicSurface g hg` whose canonical geodesics meet in a single point, and a closed set `K`
disjoint from `geodesicSet hg α ∪ geodesicSet hg β`, there exist two admissible annular collars
`ι_α, ι_β` disjoint from `K` with core circles `geodesicSet hg α` and `geodesicSet hg β`, and
signs `ε₁, ε₂ ∈ {1, -1}`, such that `(T_α ^ ε₁ * T_β ^ ε₂) • α = β` and
`hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂` fixes `K` pointwise. -/
theorem exists_dehnTwist_swap_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1)
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α ∪ geodesicSet hg β) K) :
    ∃ (ι_α ι_β : C(CompactAnnulus, HyperbolicSurface g hg))
      (hι_α : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_α)
      (hι_β : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_β)
      (ε₁ ε₂ : ℤ),
      Disjoint (Set.range ι_α) K ∧
      Disjoint (Set.range ι_β) K ∧
      ι_α '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg α ∧
      ι_β '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg β ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      ((Homeomorph.MappingClassGroup.mk (hι_α.twistHomeomorph 1)) ^ ε₁ *
        (Homeomorph.MappingClassGroup.mk (hι_β.twistHomeomorph 1)) ^ ε₂) • α = β ∧
      ∀ x ∈ K, (hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) x = x := by
  obtain ⟨δ₀, hne₀, hint₀, ⟨ctx⟩⟩ := exists_oneCrossRibbon_disjoint hg hcard hK hdisj
  let hι_α := ctx.isAnnularCollar_collarA
  let hι_β := ctx.isAnnularCollar_collarB
  have hdisj_α : Disjoint (Set.range ctx.collarA) K :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ ctx.range_collarA_subset_U hx hmem
  have hdisj_β : Disjoint (Set.range ctx.collarB) K :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ ctx.range_collarB_subset_U hx hmem
  obtain ⟨F, φ, hFcov, hFeqv, hφ_A, _⟩ := ctx.deckAction_collarTwists
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  let f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
    hι_α.twistHomeomorph 1 * hι_β.twistHomeomorph (-1)
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨rB.γ, rB.mem⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  have hgB_inv_ne : ((gB⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ≠ 1 := by
    have h1 : ((gB : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) = δ₀ * rB.γ * δ₀⁻¹ := rfl
    change ((gB : PSL(2, ℝ)))⁻¹ ≠ 1
    rw [inv_ne_one, h1]
    intro hc
    have : rB.γ = 1 := by
      have h2 := congrArg (fun x ↦ δ₀⁻¹ * x * δ₀) hc
      simp only [mul_assoc, mul_one, inv_mul_cancel] at h2
      simpa using h2
    exact rB.ne_one this
  let loop : C(Circle, HyperbolicSurface g hg) :=
    (f : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp
      (closedGeodesicMap hg rA.γ rA.mem rA.ne_one)
  have hloop_inj : Function.Injective loop :=
    f.injective.comp
      (closedGeodesicMap_injective_of_axis_disjoint hg rA.mem rA.ne_one rA.prim rA.axis_disj)
  have hloop_rng : Set.range loop = f '' geodesicSet hg α := by
    change Set.range (f ∘ closedGeodesicMap hg rA.γ rA.mem rA.ne_one) = _
    rw [Set.range_comp, ← closedGeodesicSet_eq_range, ← geodesicSet_def]
  let c' : C(ℝ, ℍ) := (F : C(ℍ, ℍ)).comp (geodesicAxisLift hg α)
  have hc'_proj : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c' t) = loop (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ (hFcov _).trans (congrArg f (geodesicAxisLift_proj hg α t))
  have hc'_per : ∀ t : ℝ, c' (t + 1) = gB⁻¹ • c' t := fun t ↦ by
    change F (geodesicAxisLift hg α (t + 1)) = gB⁻¹ • F (geodesicAxisLift hg α t)
    rw [geodesicAxisLift_per, hFeqv, hφ_A]
  have hiso := isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift hg hloop_inj
    hgB_inv_ne hc'_proj hc'_per
  have hG_eq : closedGeodesicSet hg ((gB⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
      gB⁻¹.2 hgB_inv_ne = geodesicSet hg β := by
    have hgB_ne : (gB : PSL(2, ℝ)) ≠ 1 := by
      intro h; exact hgB_inv_ne (by change (gB : PSL(2, ℝ))⁻¹ = 1; rw [h, inv_one])
    have hconj_eq : closedGeodesicSet hg ((gB⁻¹ : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ))
        gB⁻¹.2 hgB_inv_ne = closedGeodesicSet hg (gB : PSL(2, ℝ)) gB.2 hgB_ne :=
      closedGeodesicSet_inv hg gB.2 hgB_ne gB⁻¹.2 hgB_inv_ne
    have hconj_B : closedGeodesicSet hg (gB : PSL(2, ℝ)) gB.2 hgB_ne =
        closedGeodesicSet hg rB.γ rB.mem rB.ne_one :=
      closedGeodesicSet_conj hg rB.mem rB.ne_one ctx.hδ₀ gB.2 hgB_ne
    exact hconj_eq.trans (hconj_B.trans (geodesicSet_def hg β).symm)
  rw [hloop_rng, hG_eq] at hiso
  refine ⟨ctx.collarA, ctx.collarB, hι_α, hι_β, 1, -1, hdisj_α, hdisj_β,
    ctx.core_collarA_eq, ctx.core_collarB_eq, Or.inl rfl, Or.inr rfl, ?_, ?_⟩
  · have hpow : (Homeomorph.MappingClassGroup.mk (hι_α.twistHomeomorph 1)) ^ (1 : ℤ) *
        (Homeomorph.MappingClassGroup.mk (hι_β.twistHomeomorph 1)) ^ (-1 : ℤ) =
        Homeomorph.MappingClassGroup.mk f := by
      rw [zpow_one, zpow_neg_one, ← map_inv, ← hι_β.twistHomeomorph_neg, ← map_mul]
    rw [hpow]
    conv_lhs => rw [← mk_geodesicSet hg α]
    rw [EssentialCurveClass.smul_mk, ← mk_geodesicSet hg β, EssentialCurveClass.mk_eq_mk_iff]
    exact hiso
  · intro x hx
    change hι_α.twistHomeomorph 1 (hι_β.twistHomeomorph (-1) x) = x
    rw [hι_β.twistHomeomorph_apply_of_notMem_range (-1) (Set.disjoint_right.mp hdisj_β hx),
      hι_α.twistHomeomorph_apply_of_notMem_range 1 (Set.disjoint_right.mp hdisj_α hx)]

/-- **1-Intersection Orientation Reversal**: given two essential curve classes `α, β` on
`HyperbolicSurface g hg` whose canonical geodesics meet in a single point, and a closed set `K`
disjoint from `geodesicSet hg α ∪ geodesicSet hg β`, there exist collars `ι_α, ι_β` disjoint from
`K` centered on `geodesicSet hg α` and `geodesicSet hg β`, and signs `ε₁, ε₂ ∈ {1, -1}`, such that
`h := (hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) ^ 3`:
1. fixes `K` pointwise;
2. fixes `α` as an essential curve class (`mk h • α = α`);
3. for every ambient isotopy `Φ` with `(h.trans Φ.finalHomeomorph) '' geodesicSet hg α =
   geodesicSet hg α` (which exists) and every parametrization `e : Circle ≃ₜ geodesicSet hg α`,
   the induced circle homeomorphism has `Homeomorph.circleOrientationHom = -1`. -/
theorem exists_dehnTwist_reverse_orientation_of_inter_eq_one {g : ℕ} (hg : 2 ≤ g)
    {α β : EssentialCurveClass (HyperbolicSurface g hg)}
    (hcard : (geodesicSet hg α ∩ geodesicSet hg β).ncard = 1)
    {K : Set (HyperbolicSurface g hg)} (hK : IsClosed K)
    (hdisj : Disjoint (geodesicSet hg α ∪ geodesicSet hg β) K) :
    ∃ (ι_α ι_β : C(CompactAnnulus, HyperbolicSurface g hg))
      (hι_α : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_α)
      (hι_β : IsAnnularCollar (∅ : Set (HyperbolicSurface g hg)) ι_β)
      (ε₁ ε₂ : ℤ),
      let h : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
        (hι_α.twistHomeomorph ε₁ * hι_β.twistHomeomorph ε₂) ^ 3
      Disjoint (Set.range ι_α) K ∧
      Disjoint (Set.range ι_β) K ∧
      ι_α '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg α ∧
      ι_β '' (Set.univ ×ˢ {⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩}) = geodesicSet hg β ∧
      (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
      (∀ x ∈ K, h x = x) ∧
      Homeomorph.MappingClassGroup.mk h • α = α ∧
      (∀ (Φ : AmbientIsotopy (HyperbolicSurface g hg))
        (himg : (h.trans Φ.finalHomeomorph) '' geodesicSet hg α = geodesicSet hg α)
        (e : Circle ≃ₜ geodesicSet hg α),
        Homeomorph.circleOrientationHom
          ((e.trans (((h.trans Φ.finalHomeomorph).image (geodesicSet hg α)).trans
            (Homeomorph.setCongr himg))).trans e.symm) = -1) := by
  obtain ⟨δ₀, hne₀, hint₀, ⟨ctx⟩⟩ := exists_oneCrossRibbon_disjoint hg hcard hK hdisj
  let hι_α := ctx.isAnnularCollar_collarA
  let hι_β := ctx.isAnnularCollar_collarB
  have hdisj_α : Disjoint (Set.range ctx.collarA) K :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ ctx.range_collarA_subset_U hx hmem
  have hdisj_β : Disjoint (Set.range ctx.collarB) K :=
    Set.disjoint_left.mpr fun _ hx hmem ↦ ctx.range_collarB_subset_U hx hmem
  obtain ⟨F, φ, hFcov, hFeqv, hφ_A, hφ_B⟩ := ctx.deckAction_collarTwists
  set rA := geodesicRep hg α
  set rB := geodesicRep hg β
  let f : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg :=
    hι_α.twistHomeomorph 1 * hι_β.twistHomeomorph (-1)
  let h : HyperbolicSurface g hg ≃ₜ HyperbolicSurface g hg := f ^ 3
  let gA : hyperbolicSurfaceGroup g hg := ⟨rA.γ, rA.mem⟩
  let gB : hyperbolicSurfaceGroup g hg := ⟨δ₀, ctx.hδ₀⟩ * ⟨rB.γ, rB.mem⟩ * ⟨δ₀, ctx.hδ₀⟩⁻¹
  let F3 : ℍ ≃ₜ ℍ := F ^ 3
  have hF3cov : ∀ z : ℍ, hyperbolicSurfaceProj g hg (F3 z) = h (hyperbolicSurfaceProj g hg z) := by
    intro z
    change hyperbolicSurfaceProj g hg (F (F (F z))) = f (f (f (hyperbolicSurfaceProj g hg z)))
    rw [hFcov, hFcov, hFcov]
  have hF3eqv : ∀ z : ℍ, F3 (gA • z) = (gB * gA⁻¹ * gB⁻¹) • F3 z := by
    intro z
    change F (F (F (gA • z))) = (gB * gA⁻¹ * gB⁻¹) • F (F (F z))
    rw [hFeqv, hφ_A, hFeqv, map_inv, hφ_B, hFeqv, map_inv, map_mul, hφ_A, hφ_B]
    congr 1; dsimp only [gA, gB, rA, rB]; group
  let γ3 : hyperbolicSurfaceGroup g hg := gB * gA⁻¹ * gB⁻¹
  have hγ3_ne : (γ3 : PSL(2, ℝ)) ≠ 1 := by
    intro hc
    have h1 : (gB : PSL(2, ℝ)) * (rA.γ)⁻¹ * (gB : PSL(2, ℝ))⁻¹ = 1 := hc
    have h2 : rA.γ⁻¹ = 1 := by
      have := congrArg (fun x ↦ (gB : PSL(2, ℝ))⁻¹ * x * (gB : PSL(2, ℝ))) h1
      simp only [mul_assoc, mul_one, inv_mul_cancel] at this
      simpa using this
    exact rA.ne_one (inv_eq_one.mp h2)
  let loop : C(Circle, HyperbolicSurface g hg) :=
    (h : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp
      (closedGeodesicMap hg rA.γ rA.mem rA.ne_one)
  have hloop_inj : Function.Injective loop :=
    h.injective.comp
      (closedGeodesicMap_injective_of_axis_disjoint hg rA.mem rA.ne_one rA.prim rA.axis_disj)
  have hloop_rng : Set.range loop = h '' geodesicSet hg α := by
    change Set.range (h ∘ closedGeodesicMap hg rA.γ rA.mem rA.ne_one) = _
    rw [Set.range_comp, ← closedGeodesicSet_eq_range, ← geodesicSet_def]
  let c' : C(ℝ, ℍ) := (F3 : C(ℍ, ℍ)).comp (geodesicAxisLift hg α)
  have hc'_proj : ∀ t : ℝ,
      hyperbolicSurfaceProj g hg (c' t) = loop (Circle.exp (2 * Real.pi * t)) :=
    fun t ↦ (hF3cov _).trans (congrArg h (geodesicAxisLift_proj hg α t))
  have hc'_per : ∀ t : ℝ, c' (t + 1) = γ3 • c' t := fun t ↦ by
    change F3 (geodesicAxisLift hg α (t + 1)) = γ3 • F3 (geodesicAxisLift hg α t)
    rw [geodesicAxisLift_per, hF3eqv]
  have hiso := isAmbientlyIsotopicSet_closedGeodesicSet_of_equivariant_lift hg hloop_inj
    hγ3_ne hc'_proj hc'_per
  have hG_eq : closedGeodesicSet hg (γ3 : PSL(2, ℝ)) γ3.2 hγ3_ne = geodesicSet hg α := by
    have hinv_mem : rA.γ⁻¹ ∈ hyperbolicSurfaceGroup g hg := Subgroup.inv_mem _ rA.mem
    have hinv_ne : rA.γ⁻¹ ≠ 1 := inv_ne_one.mpr rA.ne_one
    have h1 : closedGeodesicSet hg ((gB : PSL(2, ℝ)) * rA.γ⁻¹ * (gB : PSL(2, ℝ))⁻¹)
        γ3.2 hγ3_ne = closedGeodesicSet hg rA.γ⁻¹ hinv_mem hinv_ne :=
      closedGeodesicSet_conj hg hinv_mem hinv_ne gB.2 γ3.2 hγ3_ne
    exact h1.trans ((closedGeodesicSet_inv hg rA.mem rA.ne_one hinv_mem hinv_ne).trans
      (geodesicSet_def hg α).symm)
  rw [hloop_rng, hG_eq] at hiso
  refine ⟨ctx.collarA, ctx.collarB, hι_α, hι_β, 1, -1, hdisj_α, hdisj_β,
    ctx.core_collarA_eq, ctx.core_collarB_eq, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · intro x hx
    have hfx : f x = x := by
      change hι_α.twistHomeomorph 1 (hι_β.twistHomeomorph (-1) x) = x
      rw [hι_β.twistHomeomorph_apply_of_notMem_range (-1) (Set.disjoint_right.mp hdisj_β hx),
        hι_α.twistHomeomorph_apply_of_notMem_range 1 (Set.disjoint_right.mp hdisj_α hx)]
    change f (f (f x)) = x; rw [hfx, hfx, hfx]
  · have hα_smul : Homeomorph.MappingClassGroup.mk h • α =
        EssentialCurveClass.mk (h '' geodesicSet hg α)
          ((geodesicSet_isEssential hg α).image h) := by
      have h0 := congrArg (Homeomorph.MappingClassGroup.mk h • ·) (mk_geodesicSet hg α).symm
      rw [EssentialCurveClass.smul_mk] at h0
      exact h0
    exact hα_smul.trans ((EssentialCurveClass.mk_eq_mk_iff.mpr hiso).trans (mk_geodesicSet hg α))
  · intro Φ himg e
    -- Let `τ` be the induced circle homeomorphism. Show `circleOrientationHom τ ≠ 1`, hence `-1`.
    let τ : Circle ≃ₜ Circle :=
      (e.trans (((h.trans Φ.finalHomeomorph).image (geodesicSet hg α)).trans
        (Homeomorph.setCongr himg))).trans e.symm
    rcases Int.units_eq_one_or (Homeomorph.circleOrientationHom τ) with h1 | hm1
    · exfalso
      -- Conjugate `τ` to the canonical geodesic parametrization `e₀ : Circle ≃ₜ geodesicSet hg α`.
      have he₀_inj :=
        closedGeodesicMap_injective_of_axis_disjoint hg rA.mem rA.ne_one rA.prim rA.axis_disj
      have he₀_rng : Set.range (closedGeodesicMap hg rA.γ rA.mem rA.ne_one) = geodesicSet hg α := by
        rw [← closedGeodesicSet_eq_range, ← geodesicSet_def]
      let e₀_emb :=
        (closedGeodesicMap hg rA.γ rA.mem rA.ne_one).continuous.isClosedEmbedding he₀_inj
      let e₀ : Circle ≃ₜ geodesicSet hg α :=
        e₀_emb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr he₀_rng)
      let τ₀ : Circle ≃ₜ Circle :=
        (e₀.trans (((h.trans Φ.finalHomeomorph).image (geodesicSet hg α)).trans
          (Homeomorph.setCongr himg))).trans e₀.symm
      have hτ₀_eq : τ₀ = (e₀.trans e.symm).trans (τ.trans (e.trans e₀.symm)) := by
        ext u; simp [τ₀, τ]
      have hτ₀_one : Homeomorph.circleOrientationHom τ₀ = 1 := by
        rw [hτ₀_eq, Homeomorph.circleOrientationHom_trans, Homeomorph.circleOrientationHom_trans,
          h1, mul_one, ← Homeomorph.circleOrientationHom_trans]
        have hid : (e₀.trans e.symm).trans (e.trans e₀.symm) = Homeomorph.refl Circle := by
          ext u; simp
        rw [hid, Homeomorph.circleOrientationHom_refl]
      -- Since `circleOrientationHom τ₀ = 1`, `τ₀` is homotopic to `id` on `Circle`.
      have hτ₀_hom : (τ₀ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) :=
        Homeomorph.homotopic_iff_circleOrientationHom_eq.mpr
          (hτ₀_one.trans Homeomorph.circleOrientationHom_refl.symm)
      have hcomp_eq : (Φ.final : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp loop =
          (closedGeodesicMap hg rA.γ rA.mem rA.ne_one).comp (τ₀ : C(Circle, Circle)) := by
        ext u
        change Φ.final (h (closedGeodesicMap hg rA.γ rA.mem rA.ne_one u)) =
          closedGeodesicMap hg rA.γ rA.mem rA.ne_one (τ₀ u)
        rw [← AmbientIsotopy.finalHomeomorph_apply]
        have he₀_coe : ∀ v : Circle,
            (e₀ v : HyperbolicSurface g hg) = closedGeodesicMap hg rA.γ rA.mem rA.ne_one v :=
          fun _ ↦ rfl
        rw [← he₀_coe u, ← he₀_coe (τ₀ u)]
        dsimp only [τ₀, Homeomorph.trans_apply]
        rw [e₀.apply_symm_apply]
        rfl
      have hhom₁ :
          loop.Homotopic
            ((Φ.final : C(HyperbolicSurface g hg, HyperbolicSurface g hg)).comp loop) :=
        ⟨{ toFun := fun p ↦ Φ.toContinuousMap (p.1, loop p.2)
           continuous_toFun :=
             Φ.continuous.comp (continuous_fst.prodMk (loop.continuous.comp continuous_snd))
           map_zero_left := fun u ↦ Φ.map_zero_left (loop u)
           map_one_left := fun u ↦ (Φ.final_apply (loop u)).symm }⟩
      have hhom₂ :
          ((closedGeodesicMap hg rA.γ rA.mem rA.ne_one).comp (τ₀ : C(Circle, Circle))).Homotopic
          (closedGeodesicMap hg rA.γ rA.mem rA.ne_one) := by
        obtain ⟨H⟩ := hτ₀_hom
        exact ⟨{ toFun := fun p ↦ closedGeodesicMap hg rA.γ rA.mem rA.ne_one (H p)
                 continuous_toFun :=
                   (closedGeodesicMap hg rA.γ rA.mem rA.ne_one).continuous.comp H.continuous
                 map_zero_left := fun u ↦ by simp
                 map_one_left := fun u ↦ by simp }⟩
      have hhom : loop.Homotopic (closedGeodesicMap hg rA.γ rA.mem rA.ne_one) :=
        hhom₁.trans (hcomp_eq ▸ hhom₂)
      -- Lift the free homotopy `H` to `ℍ` to conclude `γ3` is conjugate to `gA` in `Γ_g`!
      obtain ⟨H⟩ := hhom
      have hz₀_H : hyperbolicSurfaceProj g hg (c' 0) = H.toContinuousMap (0, 1) := by
        rw [hc'_proj 0, mul_zero, Circle.exp_zero]
        exact (H.map_zero_left 1).symm
      obtain ⟨HR, -, hHR0, hHRcov, -⟩ :=
        exists_equivariant_lift_homotopy hg H.toContinuousMap hz₀_H
      -- At `s = 0`, `HR (0, t) = c' t` for all `t`.
      have hHR_s0 : ∀ t : ℝ, HR (0, t) = c' t := congrFun
        ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
          (HR.continuous.comp (continuous_const.prodMk continuous_id)) c'.continuous
          (funext fun t ↦ by
            change hyperbolicSurfaceProj g hg (HR (0, t)) = hyperbolicSurfaceProj g hg (c' t)
            rw [hHRcov, hc'_proj]
            exact H.map_zero_left (Circle.exp (2 * Real.pi * t))) 0 hHR0)
      -- Periodicity: `HR (s, t + 1) = γ3 • HR (s, t)` for all `(s, t)`.
      have hHR_per : ∀ p : I × ℝ, HR (p.1, p.2 + 1) = γ3 • HR p := congrFun
        ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
          (HR.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
          ((continuous_const_smul (γ3 : PSL(2, ℝ))).comp HR.continuous)
          (funext fun ⟨s, t⟩ ↦ by
            change hyperbolicSurfaceProj g hg (HR (s, t + 1)) =
              hyperbolicSurfaceProj g hg (γ3 • HR (s, t))
            rw [hHRcov, hyperbolicSurfaceProj_smul, hHRcov,
              show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
              Circle.exp_add_two_pi])
          (0, 0) (by
            change HR (0, 0 + 1) = γ3 • HR (0, 0)
            rw [hHR_s0, hHR_s0, hc'_per]))
      -- At `s = 1`, `HR (1, t)` covers `closedGeodesicMap α (exp(2πt))`, so `HR (1, t) = δ • cA t`
      -- for some `δ ∈ Γ_g`!
      have hp1 : hyperbolicSurfaceProj g hg (HR (1, 0)) =
          hyperbolicSurfaceProj g hg (geodesicAxisLift hg α 0) := by
        rw [hHRcov, geodesicAxisLift_proj]
        exact H.map_one_left (Circle.exp (2 * Real.pi * 0))
      obtain ⟨δ, hδ⟩ := (hyperbolicSurfaceProj_eq_iff g hg _ _).mp hp1
      have hHR_s1 : ∀ t : ℝ, HR (1, t) = δ • geodesicAxisLift hg α t := congrFun
        ((isCoveringMap_hyperbolicSurfaceProj g hg).eq_of_comp_eq
          (HR.continuous.comp (continuous_const.prodMk continuous_id))
          ((continuous_const_smul (δ : PSL(2, ℝ))).comp (geodesicAxisLift hg α).continuous)
          (funext fun t ↦ by
            change hyperbolicSurfaceProj g hg (HR (1, t)) =
              hyperbolicSurfaceProj g hg (δ • geodesicAxisLift hg α t)
            rw [hHRcov, hyperbolicSurfaceProj_smul, geodesicAxisLift_proj]
            exact H.map_one_left (Circle.exp (2 * Real.pi * t)))
          0 hδ.symm)
      -- Evaluate `HR (1, 1)` two ways: `γ3 • δ • cA 0 = δ • gA • cA 0`!
      have h11 : γ3 • (δ • geodesicAxisLift hg α 0) = (δ * gA) • geodesicAxisLift hg α 0 := by
        have hA := hHR_per (1, 0); rw [zero_add, hHR_s1, hHR_s1] at hA
        rw [show (1 : ℝ) = 0 + 1 by norm_num, geodesicAxisLift_per] at hA
        rw [← hA, mul_smul]
      have hconj : (δ⁻¹ * gB) * gA * (δ⁻¹ * gB)⁻¹ = gA⁻¹ := by
        -- From `γ3 * δ = δ * gA` (by freeness of `Γ_g`), `gB * gA⁻¹ * gB⁻¹ = δ * gA * δ⁻¹`.
        have hγ3_eq : γ3 * δ = δ * gA := by
          by_contra hne
          have hne' : (((δ * gA)⁻¹ * (γ3 * δ) : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) ≠ 1 :=
            fun h0 ↦ hne (inv_mul_eq_one.mp (Subtype.ext h0)).symm
          have hpos := hyperbolicTranslationLength_pos g hg _ ((δ * gA)⁻¹ * (γ3 * δ)).2 hne'
          have hfix : (((δ * gA)⁻¹ * (γ3 * δ) : hyperbolicSurfaceGroup g hg) : PSL(2, ℝ)) •
              geodesicAxisLift hg α 0 = geodesicAxisLift hg α 0 := by
            change ((δ * gA)⁻¹ * (γ3 * δ)) • geodesicAxisLift hg α 0 = geodesicAxisLift hg α 0
            rw [mul_smul, mul_smul, h11, inv_smul_smul]
          have hsh := geodesicCoordS_zpow_smul hg ((δ * gA)⁻¹ * (γ3 * δ)).2 hne' 1
            (geodesicAxisLift hg α 0)
          rw [zpow_one, Int.cast_one, one_mul, hfix] at hsh; linarith
        have h1' : gB * gA⁻¹ * gB⁻¹ = δ * gA * δ⁻¹ := eq_mul_inv_of_mul_eq hγ3_eq
        have h2' : (δ⁻¹ * gB) * gA⁻¹ * (δ⁻¹ * gB)⁻¹ = gA := by
          calc (δ⁻¹ * gB) * gA⁻¹ * (δ⁻¹ * gB)⁻¹
              = δ⁻¹ * (gB * gA⁻¹ * gB⁻¹) * δ := by group
            _ = δ⁻¹ * (δ * gA * δ⁻¹) * δ := by rw [h1']
            _ = gA := by group
        have h3' := congrArg Inv.inv h2'
        simpa [mul_inv_rev, mul_assoc] using h3'
      exact not_conj_inv_hyperbolicSurfaceGroup hg rA.ne_one hconj
    · exact hm1

end MainSwapAndReversal

end TopologicalSpace

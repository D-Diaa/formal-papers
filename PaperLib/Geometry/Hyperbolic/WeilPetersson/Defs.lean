module
public import PaperLib.Geometry.Hyperbolic.WeilPetersson.Core
public import PaperLib.GroupTheory.Pushout.Amalgamated
public import TauCeti.GroupTheory.HNNExtension.DehnTwist
import TauCeti.Analysis.Complex.UpperHalfPlane.Displacement
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.Translation
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.MeasureTheory.Group.DirichletDomain.Compact
/-! # Teichmüller and Moduli Spaces of Hyperbolic Surfaces and Canonical Weil–Petersson Measure -/
public section
noncomputable section
open Bundle Filter Function MeasureTheory Metric MulAction Set TopologicalSpace Topology
  UpperHalfPlane Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane
open TauCeti (dirichletDomain freeLocus mem_dirichletDomain mem_freeLocus pslS pslS_inv)
open scoped ContDiff ENNReal InnerProductSpace Manifold MatrixGroups Pointwise
namespace WeilPetersson
private abbrev i₀ : ℍ := UpperHalfPlane.I
private lemma conj_smul_eq (Γ : Subgroup PSL(2, ℝ)) (σ : PSL(2, ℝ)) (γ : Γ) (b : ℍ) :
    (conjSubgroupMulEquiv Γ σ γ) • (σ • b) = σ • (γ • b) := by
  change (σ * γ.1 * σ⁻¹) • (σ • b) = σ • (γ.1 • b); rw [mul_smul, mul_smul, inv_smul_smul]
/-- Pointwise `PSL(2, ℝ)`-conjugacy setoid on `Orientable g n → PSL(2, ℝ)` (Fricke topology). -/
@[expose] def frickeSetoid (g n : ℕ) : Setoid (Orientable g n → PSL(2, ℝ)) := ⟨fun ρ₁ ρ₂ ↦ ∃ σ :
  PSL(2, ℝ), ∀ x, ρ₂ x = σ * ρ₁ x * σ⁻¹, ⟨fun _ ↦ ⟨1, fun _ ↦ (by simp)⟩, fun ⟨σ, h⟩ ↦ ⟨σ⁻¹, fun x ↦
  (by rw [h x]; group)⟩, fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ ↦ ⟨σ₂ * σ₁, fun x ↦ (by rw [h₂ x, h₁ x]; group)⟩⟩⟩
/-- Orientation-preserving marking `φ : Orientable g 0 ≃* Γ` realized by `f : ℍ ≃ₜ ℍ`. -/
@[expose] def IsOrientationPreservingMarking (g : ℕ) (Γ : Subgroup PSL(2, ℝ))
    (φ : Orientable g 0 ≃* Γ) : Prop
  := ∃ hg : 2 ≤ g, ∃ f : ℍ ≃ₜ ℍ, IsOrientationPreservingHomeomorph f ∧ ∀ (γ₀ :
  hyperbolicSurfaceGroup hg) (z : ℍ), f ((γ₀ : PSL(2, ℝ)) • z) = (φ (hyperbolicSurfaceGroupMulEquiv
  hg γ₀) : PSL(2, ℝ)) • f z
/-- A marked closed hyperbolic surface of genus `g`. -/
structure MarkedClosedSurface (g : ℕ) : Type where
  /-- Underlying Fuchsian surface subgroup. -/ group : Subgroup PSL(2, ℝ)
  isClosed : IsClosedFuchsianGroup g group
  /-- Group isomorphism marking from `Orientable g 0`. -/ marking : Orientable g 0 ≃* group
  orient : IsOrientationPreservingMarking g group marking
private lemma conjMarked_iseqv {G α : Type*} [Group G] (grp : α → Subgroup PSL(2, ℝ)) (mk : ∀ a : α,
  G ≃* grp a) : Equivalence fun a b : α ↦ ∃ σ : PSL(2, ℝ), grp b = (grp a).map (MulAut.conj
  σ).toMonoidHom ∧ ∀ x : G, (mk b x : PSL(2, ℝ)) = σ * (mk a x : PSL(2, ℝ)) * σ⁻¹ := ⟨fun _ ↦ ⟨1,
  (by ext a; simp), fun _ ↦ (by simp)⟩, fun ⟨σ, hg, hm⟩ ↦ ⟨σ⁻¹, hg ▸ (subgroup_map_conj_inv_self _
  σ).symm, fun x ↦ (by rw [hm x]; group)⟩, fun ⟨σ₁, hg₁, hm₁⟩ ⟨σ₂, hg₂, hm₂⟩ ↦ ⟨σ₂ * σ₁,
  (by rw [hg₂, hg₁, Subgroup.map_map]; congr 1; ext a; simp [mul_assoc]), fun x ↦
  (by rw [hm₂ x, hm₁ x]; group)⟩⟩
/-- `PSL(2, ℝ)`-conjugation setoid on `MarkedClosedSurface g`. -/
@[expose] def teichmullerSetoid (g : ℕ) : Setoid (MarkedClosedSurface g) := ⟨fun S₁ S₂ ↦ ∃ σ :
  PSL(2, ℝ), S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom ∧ ∀ x : Orientable g 0, (S₂.marking
  x : PSL(2, ℝ)) = σ * (S₁.marking x : PSL(2, ℝ)) * σ⁻¹,
  (by exact conjMarked_iseqv MarkedClosedSurface.group MarkedClosedSurface.marking)⟩
/-- Teichmüller space `𝒯_g` of marked closed hyperbolic surfaces of genus `g`. -/
@[expose] def TeichmullerSpace (g : ℕ) : Type := Quotient (teichmullerSetoid g)
/-- Quotient projection `MarkedClosedSurface g → TeichmullerSpace g`. -/
@[expose] def mkTeichmuller {g : ℕ} (S : MarkedClosedSurface g) : TeichmullerSpace g := Quotient.mk
  _ S
instance instTopologicalSpaceTeichmullerSpace (g : ℕ) : TopologicalSpace (TeichmullerSpace g) :=
  TopologicalSpace.induced (Quotient.lift (fun S ↦ Quotient.mk (frickeSetoid g 0) fun x ↦ (S.marking
  x).1) fun _ _ ⟨σ, _, hm⟩ ↦ Quotient.sound ⟨σ, hm⟩) inferInstance
instance instMeasurableSpaceTeichmullerSpace (g : ℕ) : MeasurableSpace (TeichmullerSpace g) := borel
  _
instance instBorelSpaceTeichmullerSpace (g : ℕ) : BorelSpace (TeichmullerSpace g) := ⟨rfl⟩
/-- Subgroup of orientation-preserving automorphisms of `Orientable g 0`. -/
@[expose] def orientableAutSubgroup (g : ℕ) : Subgroup (MulAut (Orientable g 0)) where
  carrier := {ψ | (∃ hg : 2 ≤ g, ∃ h : ℍ ≃ₜ ℍ, IsOrientationPreservingHomeomorph h ∧ ∀ (γ₀ :
    hyperbolicSurfaceGroup hg) (z : ℍ), h (γ₀.1 • z) = ((hyperbolicSurfaceGroupMulEquiv hg).symm (ψ
    (hyperbolicSurfaceGroupMulEquiv hg γ₀))).1 • h z) ∨ (g < 2 ∧ ψ = 1)}
  one_mem' := (le_or_gt 2 g).elim (fun hg ↦ Or.inl ⟨hg, Homeomorph.refl ℍ,
    isOrientationPreservingHomeomorph_refl, fun _ _ ↦ (by simp)⟩) (fun hg ↦ Or.inr ⟨hg, rfl⟩)
  mul_mem' {ψ₁ ψ₂} h₁ h₂ := by
    rcases h₁ with ⟨hg, f₁, hf₁, he₁⟩ | ⟨hg, rfl⟩; swap; · simpa using h₂
    rcases h₂ with ⟨_, f₂, hf₂, he₂⟩ | ⟨_, _⟩; swap; · omega
    exact Or.inl ⟨hg, f₂.trans f₁, hf₂.trans hf₁, fun γ₀ z ↦ by
      simp only [Homeomorph.trans_apply, he₂ γ₀ z, he₁, MulEquiv.apply_symm_apply,
        MulAut.mul_apply]⟩
  inv_mem' {ψ} h := by
    rcases h with ⟨hg, f, hf, he⟩ | ⟨hg, rfl⟩; swap; · exact Or.inr ⟨hg, inv_one⟩
    refine Or.inl ⟨hg, f.symm, hf.symm, fun γ₀ z ↦ ?_⟩; set e₀ := hyperbolicSurfaceGroupMulEquiv hg
    set δ₀ := e₀.symm (ψ⁻¹ (e₀ γ₀)); have ha := he δ₀ (f.symm z)
    have hc : ψ (ψ⁻¹ (e₀ γ₀)) = e₀ γ₀ := ψ.apply_symm_apply _
    simp only [δ₀, MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply, hc,
      Homeomorph.apply_symm_apply] at ha; exact f.injective <| (f.apply_symm_apply _).trans ha.symm
/-- Normal subgroup of inner automorphisms inside `orientableAutSubgroup g`. -/
@[expose] def innerAutSubgroup (g : ℕ) : Subgroup (orientableAutSubgroup g) := ((MulAut.conj :
  Orientable g 0 →* MulAut (Orientable g 0)).range).comap (orientableAutSubgroup g).subtype
private lemma normal_comap_conj {G : Type*} [Group G] (H : Subgroup (MulAut G)) : (((MulAut.conj : G
  →* MulAut G).range).comap H.subtype).Normal :=
  let _ : (MulAut.conj : G →* MulAut G).range.Normal :=
    ⟨fun _ ⟨x, hx⟩ α ↦ ⟨α x, by subst hx; ext y; simp [MulAut.conj_apply]⟩⟩
  Subgroup.normal_comap H.subtype
instance instNormalInnerAutSubgroup (g : ℕ) : (innerAutSubgroup g).Normal :=
  by exact normal_comap_conj (orientableAutSubgroup g)
/-- The mapping class group `Mod_g = Out⁺(π₁(Σ_g))` of a closed orientable surface of genus `g`. -/
abbrev MappingClassGroup (g : ℕ) : Type := orientableAutSubgroup g ⧸ innerAutSubgroup g
/-- Change of marking on `MarkedClosedSurface g` by `ψ : orientableAutSubgroup g`. -/
@[expose] def actOrientableAutMarked {g : ℕ} (ψ : orientableAutSubgroup g) (S : MarkedClosedSurface
  g) : MarkedClosedSurface g where
  group := S.group; isClosed := S.isClosed; marking := ψ.1.symm.trans S.marking; orient := by
    obtain ⟨hg, f, hf, he⟩ := S.orient; rcases ψ.2 with ⟨_, h, hh, hhe⟩ | ⟨_, _⟩; swap; · omega
    refine ⟨hg, h.symm.trans f, hh.symm.trans hf, fun γ₀ z ↦ ?_⟩; set e₀ :=
      hyperbolicSurfaceGroupMulEquiv hg; set δ₀ := e₀.symm (ψ.1.symm (e₀ γ₀)); have hs : h.symm
      (γ₀.1 • z) = δ₀.1 • h.symm z := h.injective
      (by rw [Homeomorph.apply_symm_apply, hhe δ₀ (h.symm z)]; simp [δ₀, e₀]); simp only
      [Homeomorph.trans_apply, hs, he δ₀ (h.symm z), MulEquiv.trans_apply]; simp [δ₀, e₀]
lemma outerAut_smul_sound {G α : Type*} [Group G] (H : Subgroup (MulAut G)) (N : Subgroup H)
  (hN : ∀ {ψ : H}, ψ ∈ N → ∃ x₀ : G, ψ.1 = MulAut.conj x₀) (s : Setoid α) (grp : α →
  Subgroup PSL(2, ℝ)) (mk : ∀ a : α, G ≃* grp a) (hs : ∀ a b : α, s a b ↔ ∃ σ : PSL(2, ℝ), grp b =
  (grp a).map (MulAut.conj σ).toMonoidHom ∧ ∀ x : G, (mk b x : PSL(2, ℝ)) = σ * (mk a x : PSL(2, ℝ))
  * σ⁻¹) (act : H → α → α) (hgrp : ∀ ψ a, grp (act ψ a) = grp a) (hmk : ∀ ψ a x, (mk (act ψ a) x :
  PSL(2, ℝ)) = (mk a (ψ.1.symm x) : PSL(2, ℝ))) {ψ₁ ψ₂ : H} {S₁ S₂ : α} (hψ : (QuotientGroup.leftRel
  N) ψ₁ ψ₂) (hS : s S₁ S₂) : Quotient.mk s (act ψ₁ S₁) = Quotient.mk s (act ψ₂ S₂) := by
  obtain ⟨x₀, hx₀⟩ := hN (QuotientGroup.leftRel_apply.mp hψ); obtain ⟨σ, hgr, hmr⟩ := (hs S₁ S₂).mp
    hS; set γ₀ : grp S₁ := (mk S₁ x₀)⁻¹; refine Quotient.sound ((hs _ _).mpr ⟨σ * γ₀.1, ?_, fun y ↦
    ?_⟩)
  · rw [hgrp, hgrp, hgr]; ext a; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    exact ⟨fun ⟨b, hb, hab⟩ ↦ ⟨γ₀⁻¹.1 * b * γ₀.1, (grp S₁).mul_mem
      ((grp S₁).mul_mem ((grp S₁).inv_mem γ₀.2) hb) γ₀.2, by rw [← hab]; simp [mul_assoc]⟩,
      fun ⟨b, hb, hab⟩ ↦ ⟨γ₀.1 * b * γ₀⁻¹.1, (grp S₁).mul_mem ((grp S₁).mul_mem γ₀.2 hb)
        ((grp S₁).inv_mem γ₀.2), by rw [← hab]; simp [mul_assoc]⟩⟩
  · have h2 := MulEquiv.congr_fun hx₀ (ψ₂.1.symm y); simp only [Subgroup.coe_mul,
      InvMemClass.coe_inv, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply,
      MulAut.conj_apply] at h2; have hsym : ψ₂.1.symm y = x₀⁻¹ * ψ₁.1.symm y * x₀ :=
      (by simpa [mul_assoc] using (congrArg (fun z ↦ x₀⁻¹ * z * x₀) h2).symm); rw [hmk, hmk, hsym,
      map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hmr x₀, hmr
      (ψ₁.1.symm y)]; simp only [γ₀, Subgroup.coe_inv]; group
private lemma conj_one_map_self (Γ : Subgroup PSL(2, ℝ)) :
    Γ = Γ.map (MulAut.conj 1).toMonoidHom := by ext a; simp
private lemma symm_mul_apply_eq {G : Type*} [Group G] {H : Subgroup (MulAut G)} (ψ₁ ψ₂ : H) (x : G)
  : (ψ₁ * ψ₂).1.symm x = ψ₂.1.symm (ψ₁.1.symm x) := by
  change ((ψ₁ * ψ₂)⁻¹).1 x = _; rw [mul_inv_rev]; rfl
instance instMulActionMappingClassGroupTeichmuller (g : ℕ) : MulAction (MappingClassGroup g)
  (TeichmullerSpace g) where
  smul q T := Quotient.liftOn₂' q T (fun ψ S ↦ mkTeichmuller (actOrientableAutMarked ψ S)) fun _ _ _
    _ ↦ outerAut_smul_sound (orientableAutSubgroup g) (innerAutSubgroup g) (fun {ψ'} ⟨x₀, hx⟩ ↦ ⟨x₀,
    hx.symm⟩) (teichmullerSetoid g) MarkedClosedSurface.group MarkedClosedSurface.marking (fun _ _ ↦
    Iff.rfl) actOrientableAutMarked (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  one_smul T := by exact Quotient.inductionOn T fun S ↦ Quotient.sound (s := teichmullerSetoid g)
                    ⟨1, conj_one_map_self S.group, fun x ↦
                    (by change (S.marking x).1 = _ * (S.marking _).1 * _; simp)⟩
  mul_smul q₁ q₂ T := by
    exact Quotient.inductionOn₃' q₁ q₂ T fun ψ₁ ψ₂ S ↦ Quotient.sound (s := teichmullerSetoid g) ⟨1,
      conj_one_map_self S.group, fun x ↦ by
      change (S.marking (ψ₂.1.symm (ψ₁.1.symm x))).1 = 1 * (S.marking ((ψ₁ * ψ₂).1.symm x)).1 * 1⁻¹
      rw [symm_mul_apply_eq]; simp⟩
/-- Moduli space `ℳ_g = 𝒯_g / Mod_g` of unmarked closed hyperbolic surfaces of genus `g`. -/
@[expose] def ModuliSpace (g : ℕ) : Type := orbitRel.Quotient (MappingClassGroup g)
  (TeichmullerSpace g)
instance instTopologicalSpaceModuliSpace (g : ℕ) : TopologicalSpace (ModuliSpace g) :=
  inferInstanceAs (TopologicalSpace (orbitRel.Quotient _ _))
instance instMeasurableSpaceModuliSpace (g : ℕ) : MeasurableSpace (ModuliSpace g) := borel _
instance instBorelSpaceModuliSpace (g : ℕ) : BorelSpace (ModuliSpace g) := ⟨rfl⟩
/-- Quotient projection `MarkedClosedSurface g → ModuliSpace g`. -/
@[expose] def mkModuli {g : ℕ} (S : MarkedClosedSurface g) : ModuliSpace g := Quotient.mk _
  (mkTeichmuller S)
/-- Two marked closed surfaces agree in `ModuliSpace g` iff their groups are conjugate. -/
theorem mkModuli_eq_mkModuli_iff {g : ℕ} (S₁ S₂ : MarkedClosedSurface g) : mkModuli S₁ = mkModuli S₂
  ↔ ∃ σ : PSL(2, ℝ), S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hgrp⟩ ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Quotient.exact h
    induction q using QuotientGroup.induction_on with | H ψ =>
    obtain ⟨σ, hg, -⟩ := Quotient.exact (s := teichmullerSetoid g) hq
    exact ⟨σ⁻¹, by rw [show S₁.group = S₂.group.map (MulAut.conj σ).toMonoidHom from hg,
      subgroup_map_conj_inv_self]⟩
  · let S₁' : MarkedClosedSurface g := ⟨S₁.group.map (MulAut.conj σ).toMonoidHom,
      isClosedFuchsianGroup_conj S₁.isClosed σ, S₁.marking.trans (conjSubgroupMulEquiv S₁.group σ),
      let ⟨hg, f, hf, he⟩ := S₁.orient; ⟨hg, f.trans (Homeomorph.smul σ), hf.trans
        (isOrientationPreservingHomeomorph_smul σ), fun γ₀ z ↦ (by
          change Homeomorph.smul σ (f (γ₀.1 • z)) =
            (conjSubgroupMulEquiv S₁.group σ
              (S₁.marking (hyperbolicSurfaceGroupMulEquiv hg γ₀))).1 •
              Homeomorph.smul σ (f z)
          rw [Homeomorph.smul_apply, Homeomorph.smul_apply, he γ₀ z]
          exact (conj_smul_eq S₁.group σ _ (f z)).symm)⟩⟩
    have hT : mkTeichmuller S₁' = mkTeichmuller S₁ := Quotient.sound (s := teichmullerSetoid g)
      ⟨σ⁻¹, (subgroup_map_conj_inv_self S₁.group σ).symm, fun x ↦ by
        change (S₁.marking x).1 = σ⁻¹ * (σ * (S₁.marking x).1 * σ⁻¹) * (σ⁻¹)⁻¹; group⟩
    have hg : 2 ≤ g := isClosedFuchsianGroup_two_le S₁.isClosed; obtain ⟨_, f₁, hf₁, he₁⟩ :=
      S₁'.orient; obtain ⟨_, f₂, hf₂, he₂⟩ := S₂.orient; let eG : S₁'.group ≃* S₂.group :=
      MulEquiv.subgroupCongr hgrp.symm; let ψr : MulAut (Orientable g 0) := (S₁'.marking.trans
      eG).trans S₂.marking.symm
    have hψm : ψr ∈ orientableAutSubgroup g := by
      refine Or.inl ⟨hg, f₁.trans f₂.symm, hf₁.trans hf₂.symm, fun γ₀ z ↦ ?_⟩; set e₀ :=
        hyperbolicSurfaceGroupMulEquiv hg; set δ₀ := e₀.symm (ψr (e₀ γ₀)); have hm : (S₁'.marking
        (e₀ γ₀)).1 = (S₂.marking (e₀ δ₀)).1 :=
        (by simp only [δ₀, ψr, MulEquiv.apply_symm_apply, MulEquiv.trans_apply, eG]; rfl); simp only
        [Homeomorph.trans_apply, he₁ γ₀ z, hm]
      exact f₂.injective (by
        rw [Homeomorph.apply_symm_apply, he₂ δ₀ (f₂.symm (f₁ z)), Homeomorph.apply_symm_apply])
    let ψ : orientableAutSubgroup g := ⟨ψr, hψm⟩
    have ho : (QuotientGroup.mk ψ : MappingClassGroup g) • mkTeichmuller S₁' = mkTeichmuller S₂ :=
      Quotient.sound (s := teichmullerSetoid g) ⟨1, hgrp.trans (conj_one_map_self S₁'.group), fun x
      ↦ (by
          change (S₂.marking x).1 = 1 * ((ψr.symm.trans S₁'.marking) x).1 * 1⁻¹; have hv :
            (ψr.symm.trans S₁'.marking) x = eG.symm (S₂.marking x) := (by simp [ψr])
          rw [one_mul, inv_one, mul_one, hv]; rfl)⟩
    rw [hT] at ho; exact Quotient.sound ⟨(QuotientGroup.mk ψ : MappingClassGroup g)⁻¹,
      by change _ • _ = _; rw [inv_smul_eq_iff, ho]⟩
/-- Standard basepoint in `TeichmullerSpace g` for `2 ≤ g`. -/
def standardTeichmullerPoint {g : ℕ} (hg : 2 ≤ g) : TeichmullerSpace g :=
  mkTeichmuller ⟨hyperbolicSurfaceGroup hg, isClosedFuchsianGroup_hyperbolicSurfaceGroup hg,
    (hyperbolicSurfaceGroupMulEquiv hg).symm,
    ⟨hg, Homeomorph.refl ℍ, isOrientationPreservingHomeomorph_refl, fun _ _ ↦ by simp⟩⟩
/-- Standard basepoint in `ModuliSpace g` for `2 ≤ g`. -/
def standardModuliPoint {g : ℕ} (hg : 2 ≤ g) : ModuliSpace g := Quotient.mk _
  (standardTeichmullerPoint hg)
@[simp, grind =] theorem nonempty_moduliSpace_iff {g : ℕ} : Nonempty (ModuliSpace g) ↔ 2 ≤ g := ⟨fun
  ⟨X⟩ ↦ Quotient.inductionOn X fun T ↦ Quotient.inductionOn T fun S ↦ isClosedFuchsianGroup_two_le
  S.isClosed, fun hg ↦ ⟨standardModuliPoint hg⟩⟩
/-- Canonical marked representative selected for `X : ModuliSpace g`. -/
@[expose] def moduliMarkedRep {g : ℕ} (X : ModuliSpace g) : MarkedClosedSurface g := (Quotient.out
  X).out
/-- Canonical Fuchsian surface group representative for `X : ModuliSpace g`. -/
@[expose] def moduliGroup {g : ℕ} (X : ModuliSpace g) : Subgroup PSL(2, ℝ) := (moduliMarkedRep
  X).group
/-- Closed Fuchsian surface group witness for `moduliGroup X`. -/
theorem moduliIsClosed {g : ℕ} (X : ModuliSpace g) : IsClosedFuchsianGroup g (moduliGroup X) :=
  (moduliMarkedRep X).isClosed
@[simp] theorem mkModuli_moduliMarkedRep {g : ℕ} (X : ModuliSpace g) : mkModuli (moduliMarkedRep X)
  = X := by have h1 : mkTeichmuller (moduliMarkedRep X) = Quotient.out X := Quotient.out_eq (s :=
             teichmullerSetoid g) (Quotient.out X); change Quotient.mk (orbitRel (MappingClassGroup
             g) (TeichmullerSpace g)) (mkTeichmuller (moduliMarkedRep X)) = X; rw [h1]; exact
             Quotient.out_eq (s := orbitRel _ _) X
/-- Lift a `PSL(2, ℝ)`-conjugacy-invariant map from `MarkedClosedSurface g` to `ModuliSpace g`. -/
@[expose] def liftModuliInvariant {g : ℕ} {α : Type*} (F : MarkedClosedSurface g → α) (hconj : ∀ (S₁
  S₂ : MarkedClosedSurface g) (σ : PSL(2, ℝ)), S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom →
  F S₁ = F S₂) : ModuliSpace g → α :=
  Quotient.lift (Quotient.lift F fun S₁ S₂ ⟨σ, hg, _⟩ ↦ hconj S₁ S₂ σ hg) fun T₁ T₂ ⟨q, hq⟩ ↦ by
    induction q using QuotientGroup.induction_on with | H ψ =>
    induction T₁ using Quotient.inductionOn with | h S₁ =>
    induction T₂ using Quotient.inductionOn with | h S₂ =>
    obtain ⟨σ, hg, _⟩ := Quotient.exact (s := teichmullerSetoid g) hq; exact (hconj S₂ S₁ σ hg).symm
/-- The `k`-th variational Laplace–Beltrami eigenvalue `λ_k(X)` on `X : ModuliSpace g`. -/
def laplaceEigenvalue {g : ℕ} (X : ModuliSpace g) (k : ℕ) : ℝ :=
  liftModuliInvariant (fun S ↦ TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ, ℂ) (RiemannianQuotientSurface
    S.isClosed) k) (fun S₁ S₂ σ hgrp ↦ by
      cases S₁ with | mk Γ₁ h₁ φ₁ o₁ => cases S₂ with | mk Γ₂ h₂ φ₂ o₂ =>
      dsimp only at hgrp ⊢; subst hgrp; have hsub : h₂ = isClosedFuchsianGroup_conj h₁ σ :=
        Subsingleton.elim _ _; subst hsub
      exact TauCeti.Manifold.laplaceEigenvalue_eq_of_isometry
        (riemannianQuotientConjIsometry h₁ σ) k) X
/-- The first nontrivial Laplace–Beltrami eigenvalue `λ₁(X) := λ_1(X)` on `X : ModuliSpace g`. -/
@[expose] def firstEigenvalue {g : ℕ} (X : ModuliSpace g) : ℝ := laplaceEigenvalue X 1
@[simp, grind =] theorem laplaceEigenvalue_zero {g : ℕ} (X : ModuliSpace g) : laplaceEigenvalue X 0
  = 0 := by rw [← mkModuli_moduliMarkedRep X]; exact TauCeti.Manifold.laplaceEigenvalue_zero
theorem laplaceEigenvalue_nonneg {g : ℕ} (X : ModuliSpace g) (k : ℕ) : 0 ≤ laplaceEigenvalue X k :=
  by rw [← mkModuli_moduliMarkedRep X]; exact TauCeti.Manifold.laplaceEigenvalue_nonneg k
theorem laplaceEigenvalue_mono {g : ℕ} (X : ModuliSpace g) {j k : ℕ} (hjk : j ≤ k) :
  laplaceEigenvalue X j ≤ laplaceEigenvalue X k := by
  rw [← mkModuli_moduliMarkedRep X]; exact TauCeti.Manifold.laplaceEigenvalue_mono hjk
    (courantFischerSet_nonempty_riemannianQuotientSurface (moduliIsClosed X) k)
theorem firstEigenvalue_nonneg {g : ℕ} (X : ModuliSpace g) : 0 ≤ firstEigenvalue X :=
  laplaceEigenvalue_nonneg X 1
/-- Selberg spectral parameter `r_k(X)` solving `1/4 + r_k(X)² = λ_k(X)`. -/
@[expose] def spectralParam {g : ℕ} (X : ModuliSpace g) (k : ℕ) : ℂ := if 1 / 4 < laplaceEigenvalue
  X k then ↑(Real.sqrt (laplaceEigenvalue X k - 1 / 4)) else .I * ↑(Real.sqrt (1 / 4 -
  laplaceEigenvalue X k))
@[simp, grind =] theorem spectralParam_zero {g : ℕ} (X : ModuliSpace g) : spectralParam X 0 =
  Complex.I / 2 := by
  rw [spectralParam, laplaceEigenvalue_zero, ite_eq_right (by norm_num), sub_zero,
    show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; push_cast; ring
/-- Fourier–Selberg transform `φ̂(z) = ∫_ℝ φ(x) e^{-i x z} dx` of a real test function `φ`. -/
@[expose] def selbergTransform (φ : ℝ → ℝ) (z : ℂ) : ℂ := ∫ x : ℝ, ↑(φ x) * Complex.exp (-.I * ↑x *
  z)
/-- Multiplicity count `N_{< σ(1-σ)}(X)` of positive indices `k ≥ 1` with `λ_k(X) < σ (1 - σ)`. -/
@[expose] def smallEigenvalueCount {g : ℕ} (σ : ℝ) (X : ModuliSpace g) : ℕ := ncard {k | 1 ≤ k ∧
  laplaceEigenvalue X k < σ * (1 - σ)}
/-- Intrinsic Riemannian diameter `diam(X)` on `X : ModuliSpace g`. -/
def surfaceDiam {g : ℕ} (X : ModuliSpace g) : ℝ := liftModuliInvariant (fun S ↦ @diam
    (QuotientSurface S.group) (@MetricSpace.toPseudoMetricSpace _ (@instMetricSpaceQuotientSurface
    S.group S.isClosed.discrete)) Set.univ) (fun S₁ S₂ σ hgrp ↦ by
      cases S₁ with | mk Γ₁ h₁ φ₁ o₁ => cases S₂ with | mk Γ₂ h₂ φ₂ o₂ =>
      dsimp only at hgrp ⊢; subst hgrp; have := h₁.discrete; have := discreteTopology_map_conj Γ₁ σ;
        have hsub : h₂.discrete = discreteTopology_map_conj Γ₁ σ := Subsingleton.elim _ _; rw [hsub,
        ← (quotientConjIsometryEquiv Γ₁ σ).surjective.range_eq]
      exact (quotientConjIsometryEquiv Γ₁ σ).isometry.diam_range.symm) X
private lemma surfaceDiam_eq_rep {g : ℕ} (X : ModuliSpace g) : surfaceDiam X = @diam
  (QuotientSurface (moduliGroup X)) (@MetricSpace.toPseudoMetricSpace _
  (@instMetricSpaceQuotientSurface _ (moduliIsClosed X).discrete)) Set.univ := congrArg surfaceDiam
  (mkModuli_moduliMarkedRep X).symm
theorem surfaceDiam_nonneg {g : ℕ} (X : ModuliSpace g) : 0 ≤ surfaceDiam X := by
  rw [surfaceDiam_eq_rep]; have := (moduliIsClosed X).discrete; exact diam_nonneg
/-- Logarithmic Gauss–Bonnet diameter lower bound `log (2g - 1) ≤ surfaceDiam X`. -/
theorem log_two_mul_sub_one_le_surfaceDiam {g : ℕ} (X : ModuliSpace g) : Real.log (2 * (g : ℝ) - 1)
  ≤ surfaceDiam X := by
  rw [surfaceDiam_eq_rep]; set Γ := moduliGroup X; have hΓ := moduliIsClosed X; have := hΓ.discrete;
    have := hΓ.cancelSMul; have hcomp : IsCompact (Set.univ : Set (QuotientSurface Γ)) :=
    @isCompact_univ _ _ hΓ.compactQuotient; have hfree : i₀ ∈ freeLocus Γ ℍ := (mem_freeLocus Γ ℍ (x
    := i₀)).mpr ((isCancelSMul_iff_stabilizer_eq_bot.mp hΓ.cancelSMul) i₀); have hF :=
    Subgroup.isFundamentalDomain_dirichletDomain Γ hfree
  have hsub : dirichletDomain Γ i₀ ⊆ closedBall i₀ (diam (Set.univ : Set (QuotientSurface Γ))) :=
    fun z hz ↦ mem_closedBall.mpr <| (show dist z i₀ ≤ dist (QuotientSurface.mk Γ i₀)
    (QuotientSurface.mk Γ z) by
        change dist z i₀ ≤ PaperLib.MulAction.orbitDist Γ (Quotient.mk _ i₀) (Quotient.mk _ z)
        rw [PaperLib.MulAction.orbitDist_mk]
        exact le_ciInf fun γ ↦ by simpa [dist_comm] using mem_dirichletDomain.mp hz γ).trans
      (dist_le_diam_of_mem hcomp.isBounded (mem_univ _) (mem_univ _))
  exact (Subgroup.log_le_diam_of_covolume_eq Γ (isClosedFuchsianGroup_two_le hΓ) hΓ.covolume_eq hF
    diam_nonneg hsub).1
/-- Compactness attainment of `surfaceDiam X` on `QuotientSurface (moduliGroup X)`. -/
theorem exists_dist_eq_surfaceDiam {g : ℕ} (X : ModuliSpace g) :
    let _ : DiscreteTopology (moduliGroup X) := (moduliIsClosed X).discrete
    ∃ x y : QuotientSurface (moduliGroup X), dist x y = surfaceDiam X := by
  have := (moduliIsClosed X).discrete; have hcomp : IsCompact (Set.univ : Set (QuotientSurface
    (moduliGroup X))) := @isCompact_univ _ _ (moduliIsClosed X).compactQuotient; obtain ⟨⟨x, y⟩, -,
    hmax⟩ := (hcomp.prod hcomp).exists_isMaxOn (univ_nonempty.prod univ_nonempty)
    (continuous_fst.dist continuous_snd).continuousOn; refine ⟨x, y, ?_⟩; rw [surfaceDiam_eq_rep];
    exact le_antisymm (dist_le_diam_of_mem hcomp.isBounded (mem_univ x) (mem_univ y))
    (diam_le_of_forall_dist_le dist_nonneg fun a _ b _ ↦ isMaxOn_iff.mp hmax (a, b) ⟨mem_univ a,
    mem_univ b⟩)
/-- Nontrivial elements of a closed Fuchsian group have uniform positive displacement `δ > 0`. -/
theorem exists_pos_le_dist_smul_of_isClosedFuchsianGroup {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) :
    ∃ δ > 0, ∀ γ : Γ, γ ≠ 1 → ∀ z : ℍ, δ ≤ dist ((γ : PSL(2, ℝ)) • z) z :=
  hΓ.exists_pos_le_dist_smul
/-- Nontrivial elements of a closed Fuchsian group are hyperbolic (`σ * dilation s * σ⁻¹`). -/
theorem exists_eq_conj_dilation_of_isClosedFuchsianGroup {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (σ : PSL(2, ℝ)) (s : ℝ), 0 < s ∧ (γ : PSL(2, ℝ)) = σ * ↑(dilation s) * σ⁻¹ :=
  hΓ.exists_eq_conj_dilation hγ
/-- Every closed Fuchsian surface group contains a nontrivial element. -/
theorem nonempty_ne_one_of_isClosedFuchsianGroup {g : ℕ} {Γ : Subgroup PSL(2, ℝ)}
    (hΓ : IsClosedFuchsianGroup g Γ) : Nonempty {γ : Γ // γ ≠ 1} :=
  hΓ.nonempty_ne_one
/-- Intrinsic systole `sys(X) = ⨅ γ ≠ 1, ℓ(γ)` on `X : ModuliSpace g`. -/
def systole {g : ℕ} (X : ModuliSpace g) : ℝ := liftModuliInvariant (fun S ↦ ⨅ γ : {γ : S.group // γ
    ≠ 1}, pslTranslationLength γ.1.1) (fun S₁ S₂ σ hgrp ↦ by
      cases S₁ with | mk Γ₁ h₁ φ₁ o₁ => cases S₂ with | mk Γ₂ h₂ φ₂ o₂ =>
      dsimp only at hgrp ⊢; subst hgrp; let ec := conjSubgroupMulEquiv Γ₁ σ; let e : {γ : Γ₁ // γ ≠
        1} ≃ {γ : Γ₁.map (MulAut.conj σ).toMonoidHom // γ ≠ 1} := ⟨fun γ ↦ ⟨ec γ.1, fun h1 ↦ γ.2
        (ec.injective (h1.trans (map_one _).symm))⟩, fun γ ↦ ⟨ec.symm γ.1, fun h1 ↦ γ.2
        (ec.symm.injective (h1.trans (map_one _).symm))⟩, fun γ ↦ Subtype.ext (ec.symm_apply_apply
        γ.1), fun γ ↦ Subtype.ext (ec.apply_symm_apply γ.1)⟩
      rw [← e.iInf_comp]; congr 1; ext γ; exact (pslTranslationLength_conj σ γ.1.1).symm) X
/-- Representative group infimum expression for `systole X`. -/
theorem systole_eq_rep {g : ℕ} (X : ModuliSpace g) : systole X = ⨅ γ : {γ : moduliGroup X // γ
  ≠ 1}, pslTranslationLength γ.1.1 := congrArg systole (mkModuli_moduliMarkedRep X).symm
theorem systole_pos {g : ℕ} (X : ModuliSpace g) : 0 < systole X := by
  rw [systole_eq_rep]; obtain ⟨δ, hδ, hd⟩ := exists_pos_le_dist_smul_of_isClosedFuchsianGroup
    (moduliIsClosed X); have := nonempty_ne_one_of_isClosedFuchsianGroup (moduliIsClosed X); exact
    hδ.trans_le (le_ciInf fun γ ↦ le_ciInf fun z ↦ hd γ.1 γ.2 z)
theorem systole_le_pslTranslationLength {g : ℕ} (X : ModuliSpace g) {γ : moduliGroup X} (hγ : γ ≠ 1)
  : systole X ≤ pslTranslationLength (γ : PSL(2, ℝ)) := systole_eq_rep X ▸ ciInf_le (f := fun α : {α
  : moduliGroup X // α ≠ 1} ↦ pslTranslationLength α.1.1)
  ⟨0, by rintro _ ⟨_, rfl⟩; exact pslTranslationLength_nonneg _⟩ ⟨γ, hγ⟩
private lemma injOn_ball_conj {Γ : Subgroup PSL(2, ℝ)} (σ : PSL(2, ℝ)) {r : ℝ}
    (h : ∀ z : ℍ, InjOn (Quotient.mk (orbitRel (Γ.map (MulAut.conj σ).toMonoidHom) ℍ)) (ball z r))
    (z : ℍ) : InjOn (Quotient.mk (orbitRel Γ ℍ)) (ball z r) := fun _ ha b hb hab ↦
  let ⟨γ, he⟩ := Quotient.exact hab
  MulAction.injective σ <| h (σ • z) (by simpa [mem_ball, dist_smul] using ha)
    (by simpa [mem_ball, dist_smul] using hb) <|
    Quotient.sound ⟨conjSubgroupMulEquiv Γ σ γ, (conj_smul_eq Γ σ γ b).trans (congrArg (σ • ·) he)⟩
/-- Intrinsic injectivity radius `injRad(X)` on `X : ModuliSpace g`. -/
def injRad {g : ℕ} (X : ModuliSpace g) : ℝ := liftModuliInvariant (fun S ↦ sSup {r : ℝ | 0 ≤ r ∧ ∀ z
    : ℍ, InjOn (Quotient.mk (orbitRel S.group ℍ)) (ball z r)}) (fun S₁ S₂ σ hgrp ↦ by
      congr 1; ext r; refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ injOn_ball_conj σ (hgrp ▸
        h)⟩
      exact injOn_ball_conj σ⁻¹ (by rwa [hgrp, subgroup_map_conj_inv_self])) X
/-- On every closed hyperbolic surface `X : ModuliSpace g`, `injRad X = systole X / 2`. -/
theorem injRad_eq_half_systole {g : ℕ} (X : ModuliSpace g) : injRad X = systole X / 2 := by
  have hsp : 0 < systole X := systole_pos X; conv_lhs => rw [← mkModuli_moduliMarkedRep X]
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∀ z : ℍ, InjOn (Quotient.mk (orbitRel (moduliGroup X) ℍ)) (ball
    z r)}; change sSup S = systole X / 2
  have hm : systole X / 2 ∈ S := ⟨by linarith, fun z a ha b hb hab ↦ by
    obtain ⟨γ, hγ⟩ := Quotient.exact hab; by_contra hne; have hγ1 : γ ≠ 1 := fun h1 ↦ hne
      (by simpa [h1] using hγ.symm); have hle := (systole_le_pslTranslationLength X hγ1).trans
      (pslTranslationLength_le_dist _ b); rw [show γ.1 • b = a from hγ] at hle
    linarith [mem_ball.mp ha, mem_ball.mp hb, dist_triangle_right a b z]⟩
  have hub : ∀ r ∈ S, r ≤ systole X / 2 := fun r ⟨_, hr⟩ ↦ by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), systole_eq_rep]; have :=
      nonempty_ne_one_of_isClosedFuchsianGroup (moduliIsClosed X); refine le_ciInf fun ⟨γ, hγ⟩ ↦ ?_;
      obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X)
      hγ; rw [heq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs];
      by_contra hlt; push Not at hlt
    have hp₁ : γ.1 • geodesicLine σ 0 = geodesicLine σ s := by
      rw [heq, mul_smul, mul_smul, show σ⁻¹ • geodesicLine σ 0 = i₀ by simp [geodesicLine_zero],
        pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I, smul_geodesicLine, mul_one]
    have hd0 := congrArg (dist · (geodesicLine σ 0)) <| hr (geodesicLine σ (s / 2))
      (by rw [mem_ball, dist_geodesicLine, show s - s / 2 = s / 2 by ring,
            abs_of_pos (by linarith)]; linarith)
      (by rw [mem_ball, dist_geodesicLine, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith)
      (Quotient.sound ⟨γ, hp₁⟩)
    rw [dist_self, dist_geodesicLine, sub_zero, abs_of_pos hs] at hd0; linarith
  exact le_antisymm (csSup_le ⟨systole X / 2, hm⟩ hub) (le_csSup ⟨systole X / 2, hub⟩ hm)
theorem injRad_pos {g : ℕ} (X : ModuliSpace g) : 0 < injRad X := by
  rw [injRad_eq_half_systole]; linarith [systole_pos X]
/-- The `1`-thick part `ℳ_g^{≥ 1} = {X : ModuliSpace g | 1 ≤ systole X}`. -/
@[expose] def ThickModuliSpace (g : ℕ) : Set (ModuliSpace g) := {X | 1 ≤ systole X}
/-- The `1`-thin part `ℳ_g^{< 1} = {X : ModuliSpace g | systole X < 1}`. -/
@[expose] def ThinModuliSpace (g : ℕ) : Set (ModuliSpace g) := {X | systole X < 1}
theorem thickModuliSpace_union_thinModuliSpace (g : ℕ) :
    ThickModuliSpace g ∪ ThinModuliSpace g = Set.univ :=
  Set.eq_univ_of_forall fun X ↦ le_or_gt 1 (systole X)
theorem disjoint_thickModuliSpace_thinModuliSpace (g : ℕ) :
    Disjoint (ThickModuliSpace g) (ThinModuliSpace g) :=
  disjoint_left.mpr fun _ (h1 : 1 ≤ _) (h2 : _ < 1) ↦ h2.not_ge h1
/-- Primitivity of `γ` inside a group `G`: `γ ≠ 1` and `γ ≠ δ ^ k` for all `δ : G`, `2 ≤ k`. -/
@[expose] def IsPrimitiveIn {G : Type*} [Group G] (γ : G) : Prop :=
  γ ≠ 1 ∧ ∀ δ (k : ℕ), 2 ≤ k → γ ≠ δ ^ k
/-- Conjugacy setoid on a group `G`. -/
@[expose] def conjSetoid (G : Type*) [Group G] : Setoid G := ⟨fun a b ↦ ∃ h : G, b = h * a * h⁻¹,
  ⟨fun _ ↦ ⟨1, by simp⟩, fun ⟨h, hh⟩ ↦ ⟨h⁻¹, by rw [hh]; group⟩,
    fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, by rw [hh₂, hh₁]; group⟩⟩⟩
/-- Oriented primitive closed geodesics on `X : ModuliSpace g`. -/
@[expose] def PrimitiveGeodesic {g : ℕ} (X : ModuliSpace g) : Type :=
  Quotient (Setoid.comap Subtype.val (conjSetoid (moduliGroup X)))
    (α := {γ : moduliGroup X // IsPrimitiveIn γ})
/-- Hyperbolic length `ℓ_X(γ)` of an oriented primitive closed geodesic. -/
@[expose] def geodesicLength {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : ℝ :=
  Quotient.liftOn γ (fun a ↦ pslTranslationLength a.1.1) fun _ _ ⟨_, hh⟩ ↦
    by simp [congrArg Subtype.val hh]
theorem systole_le_geodesicLength {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
    systole X ≤ geodesicLength γ := Quotient.inductionOn γ fun a ↦
  systole_le_pslTranslationLength X a.2.1
theorem geodesicLength_pos {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
    0 < geodesicLength γ := (systole_pos X).trans_le (systole_le_geodesicLength γ)
private lemma isPrimitiveIn_inv {G : Type*} [Group G] {γ : G} (hγ : IsPrimitiveIn γ) : IsPrimitiveIn
  γ⁻¹ := ⟨inv_ne_one.mpr hγ.1, fun δ k hk heq ↦ hγ.2 δ⁻¹ k hk (by rw [inv_pow, ← inv_inv γ, heq])⟩
private lemma isPrimitiveIn_conj {G : Type*} [Group G] {γ : G} (hγ : IsPrimitiveIn γ) (h : G) :
  IsPrimitiveIn (h * γ * h⁻¹) :=
  ⟨fun h1 ↦ hγ.1 (by simpa [mul_assoc] using congrArg (fun u ↦ h⁻¹ * u * h) h1), fun δ k hk hp ↦
    hγ.2 (h⁻¹ * δ * h) k hk (by
     rw [show (h⁻¹ * δ * h) ^ k = h⁻¹ * δ ^ k * h by
       simpa [MulAut.conj_apply] using (map_pow (MulAut.conj h⁻¹) δ k).symm, ← hp]; group)⟩
/-- Orientation reversal `γ ↦ γ⁻¹` on `PrimitiveGeodesic X`. -/
def PrimitiveGeodesic.rev {g : ℕ} {X : ModuliSpace g} : PrimitiveGeodesic X ≃ PrimitiveGeodesic X :=
  let f : PrimitiveGeodesic X → PrimitiveGeodesic X :=
    Quotient.lift (fun a ↦ Quotient.mk _ ⟨a.1⁻¹, isPrimitiveIn_inv a.2⟩)
      fun a b ⟨h, hh⟩ ↦ Quotient.sound ⟨h, by change b.1⁻¹ = h * a.1⁻¹ * h⁻¹; rw [hh]; group⟩
  ⟨f, f, fun γ ↦ Quotient.inductionOn γ fun _ ↦ Quotient.sound ⟨1, by simp⟩,
    fun γ ↦ Quotient.inductionOn γ fun _ ↦ Quotient.sound ⟨1, by simp⟩⟩
theorem PrimitiveGeodesic.rev_mk {g : ℕ} {X : ModuliSpace g}
    (a : {γ : moduliGroup X // IsPrimitiveIn γ}) (ha : IsPrimitiveIn a.1⁻¹) :
    PrimitiveGeodesic.rev (Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) a) =
      Quotient.mk (Setoid.comap Subtype.val (conjSetoid (moduliGroup X))) ⟨a.1⁻¹, ha⟩ := by rfl
@[simp] theorem geodesicLength_rev {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
  geodesicLength γ.rev = geodesicLength γ := Quotient.inductionOn γ fun a ↦ pslTranslationLength_inv
  a.1.1
@[simp] theorem PrimitiveGeodesic.rev_rev {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
  γ.rev.rev = γ := PrimitiveGeodesic.rev.left_inv γ
/-- Orientation reversal has no fixed points on a closed hyperbolic surface (`γ.rev ≠ γ`). -/
theorem PrimitiveGeodesic.rev_ne_self {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : γ.rev
  ≠ γ := by
  induction γ using Quotient.inductionOn with | h a =>
  intro heq; obtain ⟨h, hh⟩ := Quotient.exact heq; obtain ⟨σ, s, hs, hσ⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a.2.1
  set k : PSL(2, ℝ) := σ⁻¹ * h.1 * σ; have hi : h.1 * a.1.1 * h.1⁻¹ = a.1.1⁻¹ := by
    have h1 := congrArg Inv.inv (show a.1.1 = _ by simpa using congrArg Subtype.val hh)
    simp only [mul_inv_rev, inv_inv] at h1; simpa [mul_assoc] using h1.symm
  have hc : k * ↑(dilation s) * k⁻¹ = (↑(dilation s) : PSL(2, ℝ))⁻¹ := by
    rw [show k * ↑(dilation s) * k⁻¹ = σ⁻¹ * (h.1 * (σ * ↑(dilation s) * σ⁻¹) * h.1⁻¹) * σ by
      simp only [k]; group, ← hσ, hi, hσ]; group
  rcases exists_eq_dilation_or_antidiag_of_conj_dilation hs.ne' (Or.inr hc) with
    ⟨t, ht⟩ | ⟨A, hA, h00, h11⟩
  · rw [ht, show (↑(dilation t) : PSL(2, ℝ)) * ↑(dilation s) * (↑(dilation t) : PSL(2, ℝ))⁻¹ =
      ↑(dilation s) by rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
        dilation_inv, ← dilation_add, ← dilation_add]; congr 2; ring] at hc
    have hl := congrArg pslTranslationLength (show (↑(dilation (2 * s)) : PSL(2, ℝ)) = 1 by
      simpa [← QuotientGroup.mk_mul, ← dilation_add, two_mul] using mul_eq_one_iff_eq_inv.mpr hc)
    rw [pslTranslationLength_dilation, pslTranslationLength_one, abs_eq_zero] at hl; linarith
  · let gA : GL (Fin 2) ℝ := mapGL ℝ A; have hell : gA.IsElliptic :=
      (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).2
        (by simp [Matrix.trace, Fin.sum_univ_two, h00, h11])
    let w : ℍ := fixedPt gA hell; have hkw : k • w = w :=
      hA ▸ pslMk_smul A w ▸ (gl_smul_eq_self_iff_eq_fixedPt (by simp [gA]) hell).2 rfl
    have hs' : h ∈ stabilizer (moduliGroup X) (σ • w) := mem_stabilizer_iff.mpr (by
      rw [Subgroup.smul_def, show h.1 = σ * k * σ⁻¹ by simp only [k]; group, mul_smul, mul_smul,
        inv_smul_smul, hkw])
    rw [isCancelSMul_iff_stabilizer_eq_bot.mp (moduliIsClosed X).cancelSMul (σ • w),
      Subgroup.mem_bot] at hs'; rw [show k = 1 by simp [k, hs']] at hA
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp
      ((QuotientGroup.eq_one_iff A).mp hA) with rfl | rfl <;> simp at h00
private lemma smul_axis_disjoint_imp {Γ : Subgroup PSL(2, ℝ)} (h₁ h₂ : Γ) {A B : Set ℍ} (hAB : ∀ δ :
  Γ, δ.1 • A = B ∨ Disjoint (δ.1 • A) B) (δ : Γ) : δ.1 • (h₁.1 • A) = h₂.1 • B ∨ Disjoint (δ.1 •
  (h₁.1 • A)) (h₂.1 • B) := (hAB (h₂⁻¹ * δ * h₁)).imp (fun heq ↦
  (by simpa [smul_smul, mul_assoc] using congrArg (h₂.1 • ·) heq)) fun hd ↦ disjoint_left.mpr fun
    x ⟨_, ⟨u, hu, rfl⟩, hyx⟩ hx₂ ↦ disjoint_left.mp hd (mem_smul_set.mpr ⟨u, hu, (by
        simpa [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] using congrArg (h₂.1⁻¹ • ·) hyx)⟩)
        (mem_smul_set_iff_inv_smul_mem.mp hx₂)
private lemma smul_axis_disjoint_conj {Γ : Subgroup PSL(2, ℝ)} (h₁ h₂ : Γ) (A B : Set ℍ) : (∀ δ : Γ,
  δ.1 • A = B ∨ Disjoint (δ.1 • A) B) ↔ ∀ δ : Γ, δ.1 • (h₁.1 • A) = h₂.1 • B ∨ Disjoint (δ.1 • (h₁.1
  • A)) (h₂.1 • B) := ⟨smul_axis_disjoint_imp h₁ h₂, fun h δ ↦
  (by simpa [inv_smul_smul] using smul_axis_disjoint_imp h₁⁻¹ h₂⁻¹ h δ)⟩
/-- Closed geodesic image `Γ \ axis(γ)` in `QuotientSurface (moduliGroup X)`. -/
@[expose] def geodesicImage {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : Set
  (QuotientSurface (moduliGroup X)) :=
  Quotient.liftOn γ (fun a ↦ QuotientSurface.mk (moduliGroup X) '' pslAxis a.1.1) fun a b ⟨h, hh⟩ ↦
    by rw [show b.1.1 = h.1 * a.1.1 * h.1⁻¹ by simpa using congrArg Subtype.val hh, pslAxis_conj]
       ext q; exact ⟨fun ⟨z, hz, hzq⟩ ↦ ⟨h.1 • z, smul_mem_smul_set hz, (Quotient.sound (s :=
         orbitRel _ ℍ) ⟨h, rfl⟩).trans hzq⟩, fun ⟨_, ⟨z, hz, rfl⟩, hzq⟩ ↦ ⟨z, hz, (Quotient.sound (s
         := orbitRel _ ℍ) ⟨h⁻¹, by simp [Subgroup.smul_def]⟩).trans hzq⟩⟩
/-- Simplicity of `γ : PrimitiveGeodesic X`: `Γ`-translates of its axis coincide or are disjoint. -/
@[expose] def IsSimple {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : Prop :=
  Quotient.liftOn γ (fun a ↦ ∀ δ : moduliGroup X, δ.1 • pslAxis a.1.1 = pslAxis a.1.1 ∨ Disjoint
    (δ.1 • pslAxis a.1.1) (pslAxis a.1.1)) fun a b ⟨h, hh⟩ ↦ propext <| by
      rw [show b.1.1 = h.1 * a.1.1 * h.1⁻¹ by simpa using congrArg Subtype.val hh, pslAxis_conj]
      exact smul_axis_disjoint_conj h h _ _
/-- Separating simple closed geodesic: simple with disconnected complement. -/
@[expose] def IsSeparatingSimple {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : Prop :=
  IsSimple γ ∧ ¬ IsPreconnected ((Set.univ : Set (QuotientSurface (moduliGroup X))) \ geodesicImage
  γ)
/-- Non-separating simple closed geodesic: simple with connected complement. -/
@[expose] def IsNonseparatingSimple {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : Prop :=
  IsSimple γ ∧ IsPreconnected ((Set.univ : Set (QuotientSurface (moduliGroup X))) \ geodesicImage γ)
/-- Non-simple (self-intersecting) closed geodesic. -/
@[expose] def IsNonsimple {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : Prop := ¬
  IsSimple γ
theorem primitiveGeodesic_partition {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
  IsSeparatingSimple γ ∨ IsNonseparatingSimple γ ∨ IsNonsimple γ := (em (IsSimple γ)).elim (fun hs ↦
  (em _).elim (fun hc ↦ Or.inr (Or.inl ⟨hs, hc⟩)) (fun hc ↦ Or.inl ⟨hs, hc⟩)) (fun hns ↦ Or.inr
  (Or.inr hns))
@[simp] theorem geodesicImage_rev {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) :
  geodesicImage γ.rev = geodesicImage γ :=
  Quotient.inductionOn γ fun a ↦ by change QuotientSurface.mk _ '' pslAxis a.1.1⁻¹ =
                                     QuotientSurface.mk _ '' pslAxis a.1.1; rw [pslAxis_inv]
@[simp] theorem isSimple_rev {g : ℕ} {X : ModuliSpace g} (γ : PrimitiveGeodesic X) : IsSimple γ.rev
  ↔ IsSimple γ := Quotient.inductionOn γ fun a ↦ by
    change (∀ δ : moduliGroup X, δ.1 • pslAxis a.1.1⁻¹ = pslAxis a.1.1⁻¹ ∨ Disjoint (δ.1 • pslAxis
      a.1.1⁻¹) (pslAxis a.1.1⁻¹)) ↔ ∀ δ : moduliGroup X, δ.1 • pslAxis a.1.1 = pslAxis a.1.1 ∨
      Disjoint (δ.1 • pslAxis a.1.1) (pslAxis a.1.1); rw [pslAxis_inv]
/-- Unoriented primitive closed geodesics setoid on `PrimitiveGeodesic X` modulo `{γ, γ.rev}`. -/
@[expose] def unorientedPrimitiveSetoid {g : ℕ} (X : ModuliSpace g) : Setoid (PrimitiveGeodesic X)
  := ⟨fun γ₁ γ₂ ↦ γ₁ = γ₂ ∨ γ₁ = γ₂.rev, ⟨fun _ ↦ Or.inl rfl, fun h ↦ h.elim (fun e ↦ Or.inl e.symm)
  (fun e ↦ Or.inr (by rw [e, PrimitiveGeodesic.rev_rev])), fun h₁ h₂ ↦
  (by rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> simp)⟩⟩
/-- Unoriented primitive closed geodesics on `X : ModuliSpace g`. -/
@[expose] def UnorientedPrimitiveGeodesic {g : ℕ} (X : ModuliSpace g) : Type := Quotient
  (unorientedPrimitiveSetoid X)
/-- Hyperbolic length of an unoriented primitive closed geodesic. -/
@[expose] def unorientedPrimitiveLength {g : ℕ} {X : ModuliSpace g} (γ :
  UnorientedPrimitiveGeodesic X) : ℝ := Quotient.liftOn γ geodesicLength fun _ _ h ↦ h.elim
  (congrArg geodesicLength) (fun e ↦ (by rw [e, geodesicLength_rev]))
theorem unorientedPrimitiveLength_pos {g : ℕ} {X : ModuliSpace g} (γ : UnorientedPrimitiveGeodesic
  X) : 0 < unorientedPrimitiveLength γ := Quotient.inductionOn γ geodesicLength_pos
/-- Image of an unoriented primitive closed geodesic in `QuotientSurface (moduliGroup X)`. -/
@[expose] def unorientedGeodesicImage {g : ℕ} {X : ModuliSpace g} (γ : UnorientedPrimitiveGeodesic
  X) : Set (QuotientSurface (moduliGroup X)) := Quotient.liftOn γ geodesicImage fun _ _ h ↦ h.elim
  (congrArg geodesicImage) (fun e ↦ (by rw [e, geodesicImage_rev]))
/-- Simplicity of an unoriented primitive closed geodesic. -/
@[expose] def IsSimpleUnoriented {g : ℕ} {X : ModuliSpace g} (γ : UnorientedPrimitiveGeodesic X) :
  Prop := Quotient.liftOn γ IsSimple fun _ _ h ↦ propext <| h.elim (fun e ↦ (by rw [e])) (fun e ↦
  (by rw [e, isSimple_rev]))
/-- Unoriented closed geodesics (primitive geodesic together with multiplicity `k ≥ 1`). -/
structure UnorientedClosedGeodesic {g : ℕ} (X : ModuliSpace g) : Type where
  /-- Underlying primitive closed geodesic. -/ primitive : UnorientedPrimitiveGeodesic X
  /-- Positive iterate multiplicity `k ≥ 1`. -/ multiplicity : ℕ
  one_le_multiplicity : 1 ≤ multiplicity
/-- Length `k * ℓ(γ₀)` of an unoriented closed geodesic `(γ₀, k)`. -/
@[expose] def UnorientedClosedGeodesic.length {g : ℕ} {X : ModuliSpace g} (c :
  UnorientedClosedGeodesic X) : ℝ := (c.multiplicity : ℝ) * unorientedPrimitiveLength c.primitive
/-- Only finitely many unoriented closed geodesics on `X` have length at most `L`. -/
theorem finite_unorientedClosedGeodesic_length_le {g : ℕ} (X : ModuliSpace g) (L : ℝ) : {c :
  UnorientedClosedGeodesic X | c.length ≤ L}.Finite := by
  have hsys : 0 < systole X := systole_pos X
  have hpfin : {γ : UnorientedPrimitiveGeodesic X | unorientedPrimitiveLength γ ≤ L}.Finite := by
    obtain ⟨F, hF, hc⟩ := exists_finite_conj_length_le (moduliIsClosed X) L; refine ((hF.preimage
      Subtype.val_injective.injOn).image (fun a ↦ Quotient.mk (unorientedPrimitiveSetoid X)
      (Quotient.mk _ a))).subset fun γ hγ ↦ ?_; obtain ⟨p, rfl⟩ := Quotient.mk_surjective γ
    induction p using Quotient.inductionOn with | h a =>
    obtain ⟨β, hβ⟩ := hc a.1 a.2.1 hγ; exact ⟨⟨β * a.1 * β⁻¹, isPrimitiveIn_conj a.2 β⟩, hβ,
      Quotient.sound (Or.inl (Quotient.sound
      ⟨β⁻¹, by change a.1 = β⁻¹ * (β * a.1 * β⁻¹) * (β⁻¹)⁻¹; group⟩))⟩
  have hφ : Injective (fun c : UnorientedClosedGeodesic X ↦ (c.primitive, c.multiplicity)) :=
    fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  refine ((hpfin.prod (Finset.finite_toSet (Finset.Icc 1 (Nat.floor (max L 0 / systole X))))
    ).preimage hφ.injOn).subset fun c hc ↦ ⟨(le_mul_of_one_le_left (unorientedPrimitiveLength_pos
    c.primitive).le (Nat.one_le_cast.mpr c.one_le_multiplicity)).trans hc, Finset.mem_Icc.mpr
    ⟨c.one_le_multiplicity, Nat.le_floor ((le_div_iff₀ hsys).mpr <| ((mul_le_mul_of_nonneg_left
    (Quotient.inductionOn c.primitive (motive := fun q ↦ systole X ≤ unorientedPrimitiveLength q)
    systole_le_geodesicLength) (Nat.cast_nonneg _)).trans hc).trans (le_max_left L 0))⟩⟩
/-- Total count `#(X, L)` of unoriented closed geodesics on `X` of length at most `L`. -/
@[expose] def geodesicCount {g : ℕ} (X : ModuliSpace g) (L : ℝ) : ℕ := ncard {c :
  UnorientedClosedGeodesic X | c.length ≤ L}
/-- Count `#_0(X, L)` of closed geodesics of length `≤ L` with primitive length `> 2 arsinh 1`. -/
@[expose] def nonShortIterateCount {g : ℕ} (X : ModuliSpace g) (L : ℝ) : ℕ := ncard {c :
  UnorientedClosedGeodesic X | c.length ≤ L ∧ 2 * Real.arsinh 1 < unorientedPrimitiveLength
  c.primitive}
/-- Count of closed geodesics of length `≤ L` with primitive length `≤ 2 arsinh 1`. -/
@[expose] def shortIterateCount {g : ℕ} (X : ModuliSpace g) (L : ℝ) : ℕ := ncard {c :
  UnorientedClosedGeodesic X | c.length ≤ L ∧ unorientedPrimitiveLength c.primitive ≤ 2 *
  Real.arsinh 1}
/-- Exact partition identity `#(X, L) = #_0(X, L) + shortIterateCount X L`. -/
theorem geodesicCount_eq_add {g : ℕ} (X : ModuliSpace g) (L : ℝ) : geodesicCount X L =
  nonShortIterateCount X L + shortIterateCount X L := by
  have hfin := finite_unorientedClosedGeodesic_length_le X L; set A := {c : UnorientedClosedGeodesic
    X | c.length ≤ L ∧ 2 * Real.arsinh 1 < unorientedPrimitiveLength c.primitive}; set B := {c :
    UnorientedClosedGeodesic X | c.length ≤ L ∧ unorientedPrimitiveLength c.primitive ≤ 2 *
    Real.arsinh 1}
  rw [geodesicCount, nonShortIterateCount, shortIterateCount, show {c : UnorientedClosedGeodesic X |
    c.length ≤ L} = A ∪ B by ext c; exact ⟨fun hc ↦ (lt_or_ge (2 * Real.arsinh 1) _).imp
      (⟨hc, ·⟩) (⟨hc, ·⟩), (·.elim And.left And.left)⟩]
  exact ncard_union_eq (disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.not_gt h₁.2) (hfin.subset fun _ h ↦
    h.1) (hfin.subset fun _ h ↦ h.1)
/-- Peripheral elements of `Orientable g n`: conjugates of integer powers of `peripheral g n i`. -/
@[expose] def IsPeripheralElement {g n : ℕ} (x : Orientable g n) : Prop := ∃ (i : Fin n) (k : ℤ) (h
  : Orientable g n), x = h * (Orientable.peripheral g n i) ^ k * h⁻¹
/-- Essential elements of `Orientable g n`: nontrivial and non-peripheral. -/
@[expose] def IsEssentialElement {g n : ℕ} (x : Orientable g n) : Prop := x ≠ 1 ∧ ¬
  IsPeripheralElement x
/-- Unoriented conjugacy setoid on essential elements of `Orientable g n`. -/
@[expose] def unorientedConjSetoid (g n : ℕ) : Setoid {x : Orientable g n // IsEssentialElement x}
  := ⟨fun x y ↦ ∃ h : Orientable g n, y.1 = h * x.1 * h⁻¹ ∨ y.1 = h * x.1⁻¹ * h⁻¹, ⟨fun _ ↦ ⟨1,
  Or.inl (by simp)⟩, fun ⟨h, hh⟩ ↦ ⟨h⁻¹, hh.imp (fun e ↦ (by rw [e]; group)) (fun e ↦
    (by rw [e]; group))⟩, fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ ⟨h₂ * h₁, (by
        rcases hh₁ with e₁ | e₁ <;> rcases hh₂ with e₂ | e₂ <;> [left; right; right; left] <;>
          (rw [e₂, e₁]; group))⟩⟩⟩
/-- Essential unoriented free homotopy classes of closed curves on `Σ_{g, n}`. -/
@[expose] def EssentialCurve (g n : ℕ) : Type := Quotient (unorientedConjSetoid g n)
/-- Translation length of `η : EssentialCurve g n` under `φ : Orientable g n →* Γ`. -/
@[expose] def essentialLengthOfHom {g n : ℕ} {Γ : Subgroup PSL(2, ℝ)} (φ : Orientable g n →* Γ) (η :
  EssentialCurve g n) : ℝ := Quotient.liftOn η (fun x ↦ pslTranslationLength (φ x.1).1) fun _ _ ⟨_,
  hh⟩ ↦ (by rcases hh with e | e <;> simp [e])
/-- Hyperbolic Gauss–Bonnet area `2π (2g - 2 + n)` of a surface of signature `(g, n)`. -/
@[expose] def borderedArea (g n : ℕ) : ℝ := 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))
/-- Total boundary length `∑ i, L i` of a bordered surface with boundary lengths `L : Fin n → ℝ`. -/
@[expose] def totalBoundaryLength {n : ℕ} (L : Fin n → ℝ) : ℝ := ∑ i : Fin n, L i
/-- Marked bordered/cusped hyperbolic surface of type `(g, n)` and boundary lengths `L`,
equipped with its geodesically convex Nielsen core and pairwise disjoint simple boundary axes. -/
structure MarkedBorderedSurface (g n : ℕ) (L : Fin n → ℝ) : Type where
  /-- Underlying Fuchsian subgroup. -/ group : Subgroup PSL(2, ℝ)
  (discrete : DiscreteTopology group) (cancelSMul : IsCancelSMul group ℍ)
  /-- Group isomorphism marking from `Orientable g n`. -/ marking : Orientable g n ≃* group
  (euler_pos : 1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ)) (length_nonneg : ∀ i : Fin n, 0 ≤ L i)
  peripheral_type : ∀ i : Fin n, (0 < L i ∧ pslTranslationLength (marking (.peripheral g n i) :
    PSL(2, ℝ)) = L i ∧ IsPrimitiveIn (marking (.peripheral g n i))) ∨ (L i = 0 ∧ IsParabolic
    (marking (.peripheral g n i) : PSL(2, ℝ)) ∧ IsPrimitiveIn (marking (.peripheral g n i)))
  peripheral_nonconj : ∀ (i j : Fin n), i ≠ j → ∀ (k : ℤ) (h : Orientable g n), k ≠ 0 →
    Orientable.peripheral g n i ≠ h * (Orientable.peripheral g n j) ^ k * h⁻¹
  essential_hyperbolic : ∀ x : Orientable g n, IsEssentialElement x → 0 < pslTranslationLength
    (marking x : PSL(2, ℝ))
  /-- Closed geodesically convex `group`-invariant Nielsen core lift in `ℍ`. -/ core : Set ℍ
  (core_closed : IsClosed core) (core_nonempty : core.Nonempty)
  core_convex : ∀ (σ : PSL(2, ℝ)) {t₁ t₂ t : ℝ}, t₁ ≤ t ∧ t ≤ t₂ →
    geodesicLine σ t₁ ∈ core → geodesicLine σ t₂ ∈ core → geodesicLine σ t ∈ core
  core_invariant : ∀ γ : group, (γ : PSL(2, ℝ)) • core = core
  frontier_core_eq : frontier core = ⋃ (i : Fin n) (_ : 0 < L i) (γ : group),
    (γ : PSL(2, ℝ)) • pslAxis (marking (.peripheral g n i) : PSL(2, ℝ))
  peripheral_axes_simple : ∀ (i : Fin n), 0 < L i → ∀ γ : group,
    (γ : PSL(2, ℝ)) • pslAxis (marking (.peripheral g n i) : PSL(2, ℝ)) =
      pslAxis (marking (.peripheral g n i) : PSL(2, ℝ)) ∨
    Disjoint ((γ : PSL(2, ℝ)) • pslAxis (marking (.peripheral g n i) : PSL(2, ℝ)))
      (pslAxis (marking (.peripheral g n i) : PSL(2, ℝ)))
  peripheral_axes_disjoint : ∀ (i j : Fin n), i ≠ j → 0 < L i → 0 < L j → ∀ γ : group,
    Disjoint ((γ : PSL(2, ℝ)) • pslAxis (marking (.peripheral g n i) : PSL(2, ℝ)))
      (pslAxis (marking (.peripheral g n j) : PSL(2, ℝ)))
  core_covolume_eq : ∃ F : Set ℍ, IsFundamentalDomain group F ∧ volume (F ∩ core) = ENNReal.ofReal
    (borderedArea g n)
  finite_essential_length_le : ∀ L_bound : ℝ, {η : EssentialCurve g n | essentialLengthOfHom
    marking.toMonoidHom η ≤ L_bound}.Finite
/-- Canonical embedding `MarkedClosedSurface g → MarkedBorderedSurface g 0 0`. -/
@[expose] def closedToBorderedMarked {g : ℕ} (S : MarkedClosedSurface g) :
    MarkedBorderedSurface g 0 0 :=
  ⟨S.group, S.isClosed.discrete, S.isClosed.cancelSMul, S.marking,
    (by have := isClosedFuchsianGroup_two_le S.isClosed; omega), fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0,
    (fun x hx ↦ by
     obtain ⟨σ, s, hs, heq⟩ := exists_eq_conj_dilation_of_isClosedFuchsianGroup S.isClosed (fun h1 ↦
       hx.1 (S.marking.injective (h1.trans (map_one _).symm)))
     rw [heq, pslTranslationLength_conj, pslTranslationLength_dilation, abs_of_pos hs]; exact hs),
   Set.univ, isClosed_univ, univ_nonempty, fun _ _ _ _ _ _ _ ↦ trivial,
   fun _ ↦ (by ext z; simp), (by simp [frontier_univ]), fun i ↦ i.elim0, fun i ↦ i.elim0,
   (by
     have := S.isClosed.discrete; obtain ⟨p, hp⟩ :=
       Subgroup.exists_isFundamentalDomain_dirichletDomain S.group; refine ⟨dirichletDomain S.group
       p, hp, ?_⟩; rw [inter_univ, ← hp.covolume_eq_volume, S.isClosed.covolume_eq, borderedArea]
     congr 1; push_cast; ring), fun Lb ↦ by
    obtain ⟨F, hF, hc⟩ := exists_finite_conj_length_le S.isClosed Lb; refine ((hF.preimage
      (S.marking.injective.comp Subtype.val_injective).injOn).image (Quotient.mk
      (unorientedConjSetoid g 0))).subset fun η hη ↦ ?_
    induction η using Quotient.inductionOn with | h x =>
    obtain ⟨β, hβ⟩ := hc (S.marking x.1) (fun h1 ↦ x.2.1 (S.marking.injective (h1.trans (map_one
      _).symm))) hη; set h := S.marking.symm β
    exact ⟨⟨h * x.1 * h⁻¹, ⟨fun h1 ↦ x.2.1 (by
        simpa [mul_assoc] using congrArg (fun u ↦ h⁻¹ * u * h) h1), fun ⟨i, _⟩ ↦ Fin.elim0 i⟩⟩,
      by simpa [h] using hβ, Quotient.sound ⟨h⁻¹, Or.inl (by group)⟩⟩⟩
/-- `PSL(2, ℝ)`-conjugation setoid on `MarkedBorderedSurface g n L`. -/
@[expose] def borderedTeichmullerSetoid (g n : ℕ) (L : Fin n → ℝ) : Setoid (MarkedBorderedSurface g
  n L) := ⟨fun S₁ S₂ ↦ ∃ σ : PSL(2, ℝ), S₂.group = S₁.group.map (MulAut.conj σ).toMonoidHom ∧ ∀ x :
  Orientable g n, (S₂.marking x : PSL(2, ℝ)) = σ * (S₁.marking x : PSL(2, ℝ)) * σ⁻¹,
  (by exact conjMarked_iseqv MarkedBorderedSurface.group MarkedBorderedSurface.marking)⟩
/-- Bordered Teichmüller space `𝒯_{g, n}(L)`. -/
@[expose] def BorderedTeichmullerSpace (g n : ℕ) (L : Fin n → ℝ) : Type := Quotient
  (borderedTeichmullerSetoid g n L)
instance instTopologicalSpaceBorderedTeichmullerSpace (g n : ℕ) (L : Fin n → ℝ) : TopologicalSpace
  (BorderedTeichmullerSpace g n L) := TopologicalSpace.induced (Quotient.lift (fun S ↦ Quotient.mk
  (frickeSetoid g n) fun x ↦ (S.marking x).1) fun _ _ ⟨σ, _, hm⟩ ↦ Quotient.sound ⟨σ, hm⟩)
  inferInstance
instance instMeasurableSpaceBorderedTeichmullerSpace (g n : ℕ) (L : Fin n → ℝ) : MeasurableSpace
  (BorderedTeichmullerSpace g n L) := borel _
instance instBorelSpaceBorderedTeichmullerSpace (g n : ℕ) (L : Fin n → ℝ) : BorelSpace
  (BorderedTeichmullerSpace g n L) := ⟨rfl⟩
/-- Subgroup of `MulAut (Orientable g n)` preserving peripherals up to simultaneous sign. -/
def pureBorderedAutSubgroup (g n : ℕ) : Subgroup (MulAut (Orientable g n)) where
  carrier := {ψ | ∃ s : Bool, ∀ i : Fin n, ∃ h : Orientable g n,
    ψ (.peripheral g n i) = h * (if s then .peripheral g n i else (.peripheral g n i)⁻¹) * h⁻¹}
  one_mem' := ⟨true, fun _ ↦ ⟨1, by simp⟩⟩
  mul_mem' {ψ₁ ψ₂} := fun ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ ↦ ⟨!(xor s₁ s₂), fun i ↦
    let ⟨a, ha⟩ := h₁ i; let ⟨b, hb⟩ := h₂ i; ⟨ψ₁ b * a, by
      cases s₁ <;> cases s₂ <;> simp only [Bool.xor_self, Bool.xor_true, Bool.xor_false,
        Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, MulAut.mul_apply, hb,
        map_mul, map_inv, ha] <;> group⟩⟩
  inv_mem' {ψ} := fun ⟨s, h⟩ ↦ ⟨s, fun i ↦ let ⟨a, ha⟩ := h i; ⟨ψ.symm a⁻¹, by
    cases s <;> [have h1 := congrArg (fun u ↦ (ψ.symm a)⁻¹ * (ψ.symm u)⁻¹ * ψ.symm a) ha;
      have h1 := congrArg (fun u ↦ (ψ.symm a)⁻¹ * ψ.symm u * ψ.symm a) ha] <;>
      simpa [map_mul, map_inv, mul_assoc] using h1.symm⟩⟩
/-- Membership characterization for `pureBorderedAutSubgroup g n`. -/
theorem mem_pureBorderedAutSubgroup_iff {g n : ℕ} {ψ : MulAut (Orientable g n)} :
    ψ ∈ pureBorderedAutSubgroup g n ↔
      ∃ s : Bool, ∀ i : Fin n, ∃ h : Orientable g n,
        ψ (.peripheral g n i) =
          h * (if s then .peripheral g n i else (.peripheral g n i)⁻¹) * h⁻¹ :=
  Iff.rfl
/-- Normal subgroup of inner automorphisms inside `pureBorderedAutSubgroup g n`. -/
@[expose] def borderedInnerAutSubgroup (g n : ℕ) : Subgroup (pureBorderedAutSubgroup g n) :=
  ((MulAut.conj : Orientable g n →* MulAut _).range).comap (pureBorderedAutSubgroup g n).subtype
instance instNormalBorderedInnerAutSubgroup (g n : ℕ) : (borderedInnerAutSubgroup g n).Normal :=
  by exact normal_comap_conj (pureBorderedAutSubgroup g n)
/-- Pure mapping class group `Mod_{g, n}` acting on `BorderedTeichmullerSpace g n L`. -/
abbrev BorderedMappingClassGroup (g n : ℕ) : Type :=
  pureBorderedAutSubgroup g n ⧸ borderedInnerAutSubgroup g n
private lemma isPeripheralElement_apply_pureAut {g n : ℕ} (ψ : pureBorderedAutSubgroup g n)
    {x : Orientable g n} : IsPeripheralElement x → IsPeripheralElement (ψ.1 x) :=
  fun ⟨i, k, h, hh⟩ ↦ let ⟨s, hs⟩ := ψ.2; let ⟨a, ha⟩ := hs i
    ⟨i, if s then k else -k, ψ.1 h * a, by
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte] at ha ⊢
        have hz := (map_zpow (MulAut.conj a) (.peripheral g n i)⁻¹ k).symm; dsimp at hz
        rw [hh, map_mul, map_mul, map_zpow, map_inv, ha, hz, inv_zpow']; group
      · simp only [↓reduceIte] at ha ⊢
        have hz := (map_zpow (MulAut.conj a) (.peripheral g n i) k).symm; dsimp at hz
        rw [hh, map_mul, map_mul, map_zpow, map_inv, ha, hz]; group⟩
private lemma isEssentialElement_apply_pureAut {g n : ℕ} (ψ : pureBorderedAutSubgroup g n) {x :
  Orientable g n} (hx : IsEssentialElement x) : IsEssentialElement (ψ.1 x) := ⟨fun h1 ↦ hx.1
  (ψ.1.injective (h1.trans (map_one _).symm)), fun hp ↦ hx.2
  (by simpa using isPeripheralElement_apply_pureAut ψ⁻¹ hp)⟩
private lemma pslAxis_symm_pureAut {g n : ℕ} {L : Fin n → ℝ} (ψ : pureBorderedAutSubgroup g n)
    (S : MarkedBorderedSurface g n L) (i : Fin n) :
    ∃ g_i : S.group, pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1 =
      g_i.1 • pslAxis (S.marking (.peripheral g n i)).1 := by
  obtain ⟨s, hs₀⟩ := (pureBorderedAutSubgroup g n).inv_mem ψ.2; obtain ⟨a, hs⟩ := hs₀ i
  change ψ.1.symm (.peripheral g n i) = _ at hs
  refine ⟨S.marking a, ?_⟩; rw [hs]; cases s <;> simp
/-- Change of marking on `MarkedBorderedSurface g n L` by `ψ : pureBorderedAutSubgroup g n`. -/
@[expose] def actPureBorderedAut {g n : ℕ} {L : Fin n → ℝ} (ψ : pureBorderedAutSubgroup g n) (S :
    MarkedBorderedSurface g n L) : MarkedBorderedSurface g n L where
  group := S.group; discrete := S.discrete; cancelSMul := S.cancelSMul
  marking := ψ.1.symm.trans S.marking; euler_pos := S.euler_pos; length_nonneg := S.length_nonneg
  peripheral_type := fun i ↦ by
    obtain ⟨s, hs₀⟩ := (pureBorderedAutSubgroup g n).inv_mem ψ.2; obtain ⟨a, hs⟩ := hs₀ i
    change ψ.1.symm (.peripheral g n i) = _ at hs; let p := S.marking (.peripheral g n i)
    let u := if s then p else p⁻¹; have hmu : S.marking (ψ.1.symm (.peripheral g n i)) =
      S.marking a * u * (S.marking a)⁻¹ := by rw [hs]; cases s <;> simp [u, p]
    have hc : (S.marking (ψ.1.symm (.peripheral g n i))).1 =
      (S.marking a).1 * u.1 * (S.marking a).1⁻¹ := congrArg Subtype.val hmu
    rcases S.peripheral_type i with ⟨hp, hl, hpr⟩ | ⟨h0, hpar, hpr⟩
    · refine Or.inl ⟨hp, ?_, hmu ▸ isPrimitiveIn_conj
        (by cases s <;> [exact isPrimitiveIn_inv hpr; exact hpr]) (S.marking a)⟩
      change pslTranslationLength (S.marking (ψ.1.symm _)).1 = L i; rw [hc]
      cases s <;> simp [u, p, hl]
    · obtain ⟨τ, x, hx, hτ⟩ := isParabolic_iff_exists_conj_upperRightHom.mp hpar
      refine Or.inr ⟨h0, isParabolic_iff_exists_conj_upperRightHom.mpr ⟨(S.marking a).1 * τ,
        if s then x else -x, by cases s <;> simp [hx], ?_⟩, hmu ▸ isPrimitiveIn_conj
        (by cases s <;> [exact isPrimitiveIn_inv hpr; exact hpr]) (S.marking a)⟩
      change (S.marking (ψ.1.symm _)).1 = _; rw [hc]
      cases s <;> simp [u, p, hτ, AddChar.map_neg_eq_inv] <;> group
  peripheral_nonconj := S.peripheral_nonconj
  essential_hyperbolic x hx := by
    exact S.essential_hyperbolic _ (isEssentialElement_apply_pureAut ψ⁻¹ hx)
  core := S.core; core_closed := S.core_closed; core_nonempty := S.core_nonempty
  core_convex := S.core_convex; core_invariant := S.core_invariant
  frontier_core_eq := by
    rw [S.frontier_core_eq]
    refine iUnion_congr fun i ↦ iUnion_congr fun _ ↦ ?_
    obtain ⟨g_i, hg_i⟩ := pslAxis_symm_pureAut ψ S i
    change _ = ⋃ γ : S.group, γ.1 • pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1
    ext z; simp only [mem_iUnion, hg_i]
    exact ⟨fun ⟨γ, hz⟩ ↦ ⟨γ * g_i⁻¹, by simpa [Subgroup.coe_mul, mul_smul] using hz⟩,
      fun ⟨γ, hz⟩ ↦ ⟨γ * g_i, by simpa [Subgroup.coe_mul, mul_smul] using hz⟩⟩
  peripheral_axes_simple i hLi γ := by
    obtain ⟨g_i, hg_i⟩ := pslAxis_symm_pureAut ψ S i
    change γ.1 • pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1 =
        pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1 ∨
      Disjoint (γ.1 • pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1)
        (pslAxis (S.marking (ψ.1.symm (.peripheral g n i))).1)
    rw [hg_i]
    exact (smul_axis_disjoint_conj g_i g_i _ _).mp (S.peripheral_axes_simple i hLi) γ
  peripheral_axes_disjoint i j hij hLi hLj γ := by
    obtain ⟨g_i, hg_i⟩ := pslAxis_symm_pureAut ψ S i
    obtain ⟨g_j, hg_j⟩ := pslAxis_symm_pureAut ψ S j
    change Disjoint (γ.1 • pslAxis (S.marking (ψ.1.symm _)).1)
      (pslAxis (S.marking (ψ.1.symm _)).1)
    rw [hg_i, hg_j]
    refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    have hz₁' : g_j.1⁻¹ • z ∈ ((g_j⁻¹ * γ * g_i : S.group).1) •
        pslAxis (S.marking (.peripheral g n i)).1 := by
      rcases mem_smul_set.mp hz₁ with ⟨w, hw, rfl⟩
      rcases mem_smul_set.mp hw with ⟨u, hu, rfl⟩
      exact ⟨u, hu, by simp [Subgroup.coe_mul, mul_smul]⟩
    exact disjoint_left.mp (S.peripheral_axes_disjoint i j hij hLi hLj (g_j⁻¹ * γ * g_i))
      hz₁' (mem_smul_set_iff_inv_smul_mem.mp hz₂)
  core_covolume_eq := S.core_covolume_eq
  finite_essential_length_le := fun Lb ↦ by
    let f : EssentialCurve g n → EssentialCurve g n := Quotient.lift (fun x ↦ Quotient.mk _ ⟨ψ.1
      x.1, isEssentialElement_apply_pureAut ψ x.2⟩) fun _ _ ⟨h, hh⟩ ↦ Quotient.sound
      ⟨ψ.1 h, by rcases hh with e | e <;> simp [e]⟩
    refine ((S.finite_essential_length_le Lb).image f).subset fun η hη ↦ ?_
    induction η using Quotient.inductionOn with | h x => exact
      ⟨Quotient.mk _ ⟨ψ.1.symm x.1, isEssentialElement_apply_pureAut ψ⁻¹ x.2⟩, hη,
        Quotient.sound ⟨1, Or.inl (by simp)⟩⟩
instance instMulActionBorderedMCGTeichmuller (g n : ℕ) (L : Fin n → ℝ) : MulAction
  (BorderedMappingClassGroup g n) (BorderedTeichmullerSpace g n L) where
  smul q T := Quotient.liftOn₂' q T (fun ψ S ↦ Quotient.mk (borderedTeichmullerSetoid g n L)
    (actPureBorderedAut ψ S)) fun _ _ _ _ ↦ outerAut_smul_sound (pureBorderedAutSubgroup g n)
    (borderedInnerAutSubgroup g n) (fun {ψ'} ⟨x₀, hx⟩ ↦ ⟨x₀, hx.symm⟩) (borderedTeichmullerSetoid g
    n L) MarkedBorderedSurface.group MarkedBorderedSurface.marking (fun _ _ ↦ Iff.rfl)
    actPureBorderedAut (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  one_smul T := by
    exact Quotient.inductionOn T fun S ↦ Quotient.sound (s := borderedTeichmullerSetoid g n L) ⟨1,
      conj_one_map_self S.group, fun x ↦ by change (S.marking x).1 = _ * (S.marking _).1 * _; simp⟩
  mul_smul q₁ q₂ T := by
    exact Quotient.inductionOn₃' q₁ q₂ T fun ψ₁ ψ₂ S ↦ Quotient.sound (s :=
      borderedTeichmullerSetoid g n L) ⟨1, conj_one_map_self S.group, fun x ↦ by
      change (S.marking (ψ₂.1.symm (ψ₁.1.symm x))).1 = 1 * (S.marking ((ψ₁ * ψ₂).1.symm x)).1 * 1⁻¹
      rw [symm_mul_apply_eq]; simp⟩
/-- Bordered moduli space `ℳ_{g, n}(L) = 𝒯_{g, n}(L) / Mod_{g, n}`. -/
@[expose] def BorderedModuliSpace (g n : ℕ) (L : Fin n → ℝ) : Type := orbitRel.Quotient
  (BorderedMappingClassGroup g n) (BorderedTeichmullerSpace g n L)
instance instTopologicalSpaceBorderedModuliSpace (g n : ℕ) (L : Fin n → ℝ) : TopologicalSpace
  (BorderedModuliSpace g n L) := inferInstanceAs (TopologicalSpace (orbitRel.Quotient _ _))
instance instMeasurableSpaceBorderedModuliSpace (g n : ℕ) (L : Fin n → ℝ) : MeasurableSpace
  (BorderedModuliSpace g n L) := borel _
instance instBorelSpaceBorderedModuliSpace (g n : ℕ) (L : Fin n → ℝ) : BorelSpace
  (BorderedModuliSpace g n L) := ⟨rfl⟩
/-- Canonical map `ModuliSpace g → BorderedModuliSpace g 0 0`. -/
@[expose] def closedToBorderedModuli {g : ℕ} (X : ModuliSpace g) : BorderedModuliSpace g 0 0 :=
  Quotient.mk _ (Quotient.mk _ (closedToBorderedMarked (moduliMarkedRep X)))
/-- Geodesic length `ℓ_Y(η)` of `η : EssentialCurve g n` on `Y : BorderedTeichmullerSpace g n L`. -/
@[expose] def curveLength {g n : ℕ} {L : Fin n → ℝ} (Y : BorderedTeichmullerSpace g n L) (η :
  EssentialCurve g n) : ℝ :=
  Quotient.liftOn Y (fun S ↦ essentialLengthOfHom S.marking.toMonoidHom η) fun S₁ S₂ ⟨σ, _, hm⟩ ↦ by
    induction η using Quotient.inductionOn with | h x =>
    change pslTranslationLength (S₁.marking x.1).1 = pslTranslationLength (S₂.marking x.1).1; rw [hm
      x.1, pslTranslationLength_conj]
theorem curveLength_pos {g n : ℕ} {L : Fin n → ℝ} (Y : BorderedTeichmullerSpace g n L) (η :
  EssentialCurve g n) : 0 < curveLength Y η := Quotient.inductionOn₂ Y η fun S x ↦
  S.essential_hyperbolic x.1 x.2
theorem finite_essentialCurve_curveLength_le {g n : ℕ} {L : Fin n → ℝ} (Y : BorderedTeichmullerSpace
  g n L) (T : ℝ) : {η : EssentialCurve g n | curveLength Y η ≤ T}.Finite := Quotient.inductionOn Y
  fun S ↦ S.finite_essential_length_le T
private lemma pslAxis_marking_of_unorientedConj {g n : ℕ} {L : Fin n → ℝ} (S : MarkedBorderedSurface
  g n L) {x y : {z : Orientable g n // IsEssentialElement z}} {h : Orientable g n} (hh : y.1 = h *
  x.1 * h⁻¹ ∨ y.1 = h * x.1⁻¹ * h⁻¹) : pslAxis (S.marking y.1).1 = (S.marking h).1 • pslAxis
  (S.marking x.1).1 := by exact hh.elim (fun e ↦ by simp [e]) fun e ↦ by simp [e]
/-- Essential curve `η` is simple if its axis translates are equal or disjoint in some marking. -/
@[expose] def IsSimpleEssentialCurve (g n : ℕ) (η : EssentialCurve g n) : Prop :=
  ∃ (L : Fin n → ℝ) (S : MarkedBorderedSurface g n L), Quotient.liftOn η (fun x ↦ ∀ δ : S.group, δ.1
    • pslAxis (S.marking x.1).1 = pslAxis (S.marking x.1).1 ∨ Disjoint (δ.1 • pslAxis (S.marking
    x.1).1) (pslAxis (S.marking x.1).1)) fun _ _ ⟨h, hh⟩ ↦ propext (by
        rw [pslAxis_marking_of_unorientedConj S hh]
        exact smul_axis_disjoint_conj (S.marking h) (S.marking h) _ _)
/-- An essential curve `η` is primitive if its representative in `Orientable g n` is not a proper
power `z ^ m` (`2 ≤ m`). -/
@[expose] def IsPrimitiveEssentialCurve (g n : ℕ) (η : EssentialCurve g n) : Prop :=
  Quotient.liftOn η (fun x ↦ ∀ (z : Orientable g n) (m : ℕ), 2 ≤ m → x.1 ≠ z ^ m)
    fun _ _ ⟨h, hh⟩ ↦ propext <| by
      rcases hh with e | e
      · constructor
        · intro hx z m hm hy; apply hx (h⁻¹ * z * h) m hm
          have hp := (map_pow (MulAut.conj h⁻¹) z m).symm
          simp only [MulAut.conj_apply, inv_inv] at hp
          rw [hp, ← hy, e]; group
        · intro hy z m hm hx; apply hy (h * z * h⁻¹) m hm
          have hp := (map_pow (MulAut.conj h) z m).symm
          simp only [MulAut.conj_apply] at hp
          rw [hp, ← hx, e]
      · constructor
        · intro hx z m hm hy; apply hx (h⁻¹ * z⁻¹ * h) m hm
          have hp := (map_pow (MulAut.conj h⁻¹) z⁻¹ m).symm
          simp only [MulAut.conj_apply, inv_inv, inv_pow] at hp
          rw [hp, ← hy, e]; group
        · intro hy z m hm hx; apply hy (h * z⁻¹ * h⁻¹) m hm
          have hp := (map_pow (MulAut.conj h) z⁻¹ m).symm
          simp only [MulAut.conj_apply, inv_pow] at hp
          rw [hp, ← hx, e]
/-- Two essential curves are topologically disjoint when their geodesic axes are disjoint on every
marked bordered surface `S : MarkedBorderedSurface g n L`. -/
@[expose] def AreDisjointEssentialCurves (g n : ℕ) (η₁ η₂ : EssentialCurve g n) : Prop :=
  ∀ (L : Fin n → ℝ) (S : MarkedBorderedSurface g n L),
    Quotient.liftOn₂ η₁ η₂ (fun x y ↦ ∀ δ : S.group,
      Disjoint (δ.1 • pslAxis (S.marking x.1).1) (pslAxis (S.marking y.1).1))
      fun _ _ _ _ ⟨hx, hhx⟩ ⟨hy, hhy⟩ ↦ propext <| by
        rw [pslAxis_marking_of_unorientedConj S hhx, pslAxis_marking_of_unorientedConj S hhy]
        constructor
        · intro h δ
          refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
          rcases mem_smul_set.mp hz₁ with ⟨w, hw, rfl⟩
          rcases mem_smul_set.mp hw with ⟨u, hu, rfl⟩
          exact disjoint_left.mp (h ((S.marking hy)⁻¹ * δ * S.marking hx))
            ⟨u, hu, by simp [Subgroup.coe_mul, mul_smul]⟩ (mem_smul_set_iff_inv_smul_mem.mp hz₂)
        · intro h δ
          refine disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
          rcases mem_smul_set.mp hz₁ with ⟨w, hw, rfl⟩
          exact disjoint_left.mp (h (S.marking hy * δ * (S.marking hx)⁻¹))
            ⟨(S.marking hx).1 • w, mem_smul_set.mpr ⟨w, hw, rfl⟩,
              by simp [Subgroup.coe_mul, mul_smul]⟩
            (mem_smul_set.mpr ⟨δ.1 • w, hz₂, rfl⟩)
private lemma quotientMk_image_smul {Γ : Subgroup PSL(2, ℝ)} (h : Γ) (A : Set ℍ) :
    QuotientSurface.mk Γ '' (h.1 • A) = QuotientSurface.mk Γ '' A := by
  ext q
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzq⟩ ↦ ⟨z, hz,
      (Quotient.sound (s := orbitRel _ ℍ) ⟨h⁻¹, by simp [Subgroup.smul_def]⟩).trans hzq⟩,
    fun ⟨z, hz, hzq⟩ ↦ ⟨h.1 • z, smul_mem_smul_set hz,
      (Quotient.sound (s := orbitRel _ ℍ) ⟨h, rfl⟩).trans hzq⟩⟩
/-- Geometric intersection count `i(η₁, η₂) = k` on `Y : BorderedTeichmullerSpace g n L`: the
intersection of the closed geodesic images of `η₁` and `η₂` is finite of cardinality `k`. -/
@[expose] def HasGeometricIntersectionCount {g n : ℕ} {L : Fin n → ℝ}
    (Y : BorderedTeichmullerSpace g n L) (η₁ η₂ : EssentialCurve g n) (k : ℕ) : Prop :=
  Quotient.liftOn Y (fun S ↦
    Quotient.liftOn₂ η₁ η₂ (fun x₁ x₂ ↦
      let A := (QuotientSurface.mk S.group '' pslAxis (S.marking x₁.1).1) ∩
        (QuotientSurface.mk S.group '' pslAxis (S.marking x₂.1).1)
      A.Finite ∧ ncard A = k)
      fun _ _ _ _ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ by
        simp only [pslAxis_marking_of_unorientedConj S hh₁,
          pslAxis_marking_of_unorientedConj S hh₂, quotientMk_image_smul])
    fun S₁ S₂ ⟨σ, hg, hm⟩ ↦ propext <| by
      induction η₁ using Quotient.inductionOn with | h x₁ =>
      induction η₂ using Quotient.inductionOn with | h x₂ =>
      exact quotient_pslAxis_inter_conj_iff σ hg (hm x₁.1) (hm x₂.1) k
/-- An essential curve `η` fills `Σ_{g, n}` when its translates meet every simple curve axis. -/
@[expose] def IsFillingCurve (g n : ℕ) (η : EssentialCurve g n) : Prop :=
  ∀ (L : Fin n → ℝ) (S : MarkedBorderedSurface g n L) (ξ : EssentialCurve g n),
    IsSimpleEssentialCurve g n ξ → Quotient.liftOn₂ η ξ (fun x y ↦ ¬ ∀ δ : S.group, δ.1 • pslAxis
    (S.marking x.1).1 = pslAxis (S.marking y.1).1 ∨ Disjoint (δ.1 • pslAxis (S.marking x.1).1)
    (pslAxis (S.marking y.1).1)) fun _ _ _ _ ⟨hx, hhx⟩ ⟨hy, hhy⟩ ↦ propext (by
        rw [pslAxis_marking_of_unorientedConj S hhx, pslAxis_marking_of_unorientedConj S hhy]
        exact not_congr (smul_axis_disjoint_conj (S.marking hx) (S.marking hy) _ _))
/-- Count `#_f(Y, T)` of filling geodesics of length `≤ T` on `BorderedTeichmullerSpace`. -/
@[expose] def fillingGeodesicCount {g n : ℕ} {L : Fin n → ℝ} (Y : BorderedTeichmullerSpace g n L)
  (T : ℝ) : ℕ := ncard {η : EssentialCurve g n | IsFillingCurve g n η ∧ curveLength Y η ≤ T}
/-- Count `#_f(Y, T)` of filling geodesics of length `≤ T` on `BorderedModuliSpace`. -/
@[expose] def borderedModuliFillingGeodesicCount {g n : ℕ} {L : Fin n → ℝ} (Y : BorderedModuliSpace
  g n L) (T : ℝ) : ℕ := fillingGeodesicCount (Quotient.out Y) T
/-- Deck-equivariant isometric embedding of the open Nielsen core `interior S.core` of a marked
bordered hyperbolic surface `S : MarkedBorderedSurface g₀ k L` onto an open subsurface
`U ⊆ QuotientSurface (moduliGroup X)` via `σ : PSL(2, ℝ)`. The induced quotient map
`[z]_{S.group} ↦ [σ • z]_{moduliGroup X}` is a bijective local hyperbolic isometry onto `U`,
uniquely fixing `(S.group, S.core)` up to `moduliGroup X`-conjugation and pinning exact
boundary-length multiplicities `L`. -/
@[expose] def IsIsometricCoreEmbedding {g g₀ k : ℕ} {L : Fin k → ℝ} (X : ModuliSpace g)
    (U : Set (QuotientSurface (moduliGroup X))) (S : MarkedBorderedSurface g₀ k L)
    (σ : PSL(2, ℝ)) : Prop :=
  (∀ i : Fin k, 0 < L i) ∧
  S.group.map (MulAut.conj σ).toMonoidHom ≤ moduliGroup X ∧
  IsPreconnected (interior S.core) ∧
  closure (interior S.core) = S.core ∧
  QuotientSurface.mk (moduliGroup X) '' (σ • interior S.core) = U ∧
  (∀ γ : moduliGroup X, ∀ z ∈ interior S.core,
    γ.1 • (σ • z) ∈ σ • interior S.core → γ.1 ∈ S.group.map (MulAut.conj σ).toMonoidHom) ∧
  Disjoint (QuotientSurface.mk (moduliGroup X) '' (σ • frontier S.core)) U
/-- `IsIsometricCoreEmbedding` is invariant under pure bordered mapping class changes. -/
theorem isIsometricCoreEmbedding_actPureBorderedAut {g g₀ k : ℕ} {L : Fin k → ℝ}
    {X : ModuliSpace g} {U : Set (QuotientSurface (moduliGroup X))}
    {S : MarkedBorderedSurface g₀ k L} {σ : PSL(2, ℝ)} (ψ : pureBorderedAutSubgroup g₀ k) :
    IsIsometricCoreEmbedding X U (actPureBorderedAut ψ S) σ ↔
      IsIsometricCoreEmbedding X U S σ := Iff.rfl
/-- Predicate characterizing open connected subsurfaces `U ⊆ X` bounded by simple geodesics
whose hyperbolic metric is realized by an isometric embedding of a bordered Nielsen core. -/
@[expose] def IsGeodesicSubsurface {g : ℕ} (X : ModuliSpace g)
    (U : Set (QuotientSurface (moduliGroup X))) : Prop :=
  let _ := (moduliIsClosed X).discrete; IsOpen U ∧ U.Nonempty ∧ IsPreconnected U ∧
  ∃ (B : Finset (UnorientedPrimitiveGeodesic X)) (g₀ k : ℕ) (L : Fin k → ℝ)
      (S : MarkedBorderedSurface g₀ k L) (σ : PSL(2, ℝ)),
    IsIsometricCoreEmbedding X U S σ ∧ Monotone L ∧ (∀ γ ∈ B, IsSimpleUnoriented γ) ∧
    (∀ γ₁ ∈ B, ∀ γ₂ ∈ B, γ₁ ≠ γ₂ → Disjoint (unorientedGeodesicImage γ₁)
      (unorientedGeodesicImage γ₂)) ∧ Disjoint U (⋃ γ ∈ B, unorientedGeodesicImage γ) ∧
    frontier U = (⋃ γ ∈ B, unorientedGeodesicImage γ) ∧
    (∀ i : Fin k, ∃ γ ∈ B, QuotientSurface.mk (moduliGroup X) ''
      (σ • pslAxis (S.marking (.peripheral g₀ k i)).1) = unorientedGeodesicImage γ ∧
      L i = unorientedPrimitiveLength γ) ∧
    (∀ γ ∈ B, ∃ i : Fin k, QuotientSurface.mk (moduliGroup X) ''
      (σ • pslAxis (S.marking (.peripheral g₀ k i)).1) = unorientedGeodesicImage γ ∧
      L i = unorientedPrimitiveLength γ) ∧
    (1 ≤ 2 * (g₀ : ℤ) - 2 + (k : ℤ)) ∧
    volume (dirichletDomain (moduliGroup X) UpperHalfPlane.I ∩
      QuotientSurface.mk (moduliGroup X) ⁻¹' U) = ENNReal.ofReal (borderedArea g₀ k) ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.ncard (Set.univ : Set (ConnectedComponents
      {x : QuotientSurface (moduliGroup X) // x ∈ U ∧ ∃ y ∈ frontier U, dist x y < ε})) = k) ∧
    (∀ γ ∈ B, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.ncard (Set.univ : Set (ConnectedComponents
      {x : QuotientSurface (moduliGroup X) //
        x ∈ U ∧ ∃ y ∈ unorientedGeodesicImage γ, dist x y < ε})) =
      Nat.card {i : Fin k // QuotientSurface.mk (moduliGroup X) ''
        (σ • pslAxis (S.marking (.peripheral g₀ k i)).1) = unorientedGeodesicImage γ})
/-- Open connected geodesic subsurface `Y ⊆ X`, uniquely determined by its open subset `carrier`. -/
@[ext] structure GeodesicSubsurface {g : ℕ} (X : ModuliSpace g) : Type where
  /-- Open subset in `X`. -/ carrier : Set (QuotientSurface (moduliGroup X))
  isSubsurface : IsGeodesicSubsurface X carrier
/-- Number `k` of geodesic boundary components of `Y` (choice-free collar limit). -/
@[expose] def GeodesicSubsurface.numBoundary {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    ℕ := let _ := (moduliIsClosed X).discrete; Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
  Set.ncard (Set.univ : Set (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
    x ∈ Y.carrier ∧ ∃ y ∈ frontier Y.carrier, dist x y < ε}))
/-- Topological genus `g₀` of `Y` (choice-free Gauss–Bonnet area formula). -/
@[expose] def GeodesicSubsurface.subGenus {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) : ℕ :=
  (Nat.floor ((volume (dirichletDomain (moduliGroup X) UpperHalfPlane.I ∩
    QuotientSurface.mk (moduliGroup X) ⁻¹' Y.carrier)).toReal / (2 * Real.pi)) + 2 -
    Y.numBoundary) / 2
/-- Collar-component multiplicity of `γ` along `∂Y` (`1` interface, `2` self-glued). -/
@[expose] def GeodesicSubsurface.boundaryMultiplicity {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) (γ : UnorientedPrimitiveGeodesic X) : ℕ :=
  let _ := (moduliIsClosed X).discrete; Filter.limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    Set.ncard (Set.univ : Set (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
      x ∈ Y.carrier ∧ ∃ y ∈ unorientedGeodesicImage γ, dist x y < ε}))
private lemma eq_of_unorientedGeodesicImage_subset {g} {X : ModuliSpace g}
    {γ₁ γ₂ : UnorientedPrimitiveGeodesic X}
    (h : unorientedGeodesicImage γ₁ ⊆ unorientedGeodesicImage γ₂) : γ₁ = γ₂ := by
  induction γ₁ using Quotient.inductionOn with | h p₁ =>
  induction p₁ using Quotient.inductionOn with | h a₁ =>
  induction γ₂ using Quotient.inductionOn with | h p₂ =>
  induction p₂ using Quotient.inductionOn with | h a₂ =>
  obtain ⟨σ₁, s₁, hs₁, h₁⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a₁.2.1
  obtain ⟨σ₂, s₂, hs₂, h₂⟩ :=
    exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a₂.2.1
  obtain ⟨δ, hδ | hδ⟩ := (moduliIsClosed X).conj_or_conj_inv_of_quotient_pslAxis_subset
    a₁.2.1 a₁.2.2 a₂.2.1 a₂.2.2 hs₁ hs₂ h₁ h₂ h
  · exact Quotient.sound (Or.inl (Quotient.sound ⟨δ, hδ⟩))
  · exact Quotient.sound (Or.inr (Quotient.sound ⟨δ, by
      change a₂.1⁻¹ = δ * a₁.1 * δ⁻¹; rw [hδ]; group⟩))
private lemma mem_finset_iff_image_subset_biUnion {g} {X : ModuliSpace g}
    (B : Finset (UnorientedPrimitiveGeodesic X))
    (hdisj : ∀ γ₁ ∈ B, ∀ γ₂ ∈ B, γ₁ ≠ γ₂ →
      Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂))
    (γ : UnorientedPrimitiveGeodesic X) :
    γ ∈ B ↔ unorientedGeodesicImage γ ⊆ ⋃ β ∈ B, unorientedGeodesicImage β := by
  refine ⟨fun hγ ↦ Set.subset_biUnion_of_mem hγ, fun hsub ↦ ?_⟩
  have hcomp (β : UnorientedPrimitiveGeodesic X) : IsCompact (unorientedGeodesicImage β) ∧
      IsPreconnected (unorientedGeodesicImage β) ∧ (unorientedGeodesicImage β).Nonempty := by
    induction β using Quotient.inductionOn with | h p =>
    induction p using Quotient.inductionOn with | h a =>
    obtain ⟨σ, s, hs, hσ⟩ :=
      exists_eq_conj_dilation_of_isClosedFuchsianGroup (moduliIsClosed X) a.2.1
    exact ⟨isCompact_quotient_pslAxis hs hσ, isPreconnected_and_nonempty_quotient_pslAxis _ hs hσ⟩
  have := (moduliIsClosed X).discrete; have := (moduliIsClosed X).cancelSMul
  have : T2Space (QuotientSurface (moduliGroup X)) :=
    (TauCeti.WithMetric.homeomorph (quotientPoincareMetric (moduliIsClosed X))).t2Space
  obtain ⟨β, hβB, hle⟩ := exists_mem_subset_of_isPreconnected_subset_biUnion
    (hcomp γ).2.1 (hcomp γ).2.2 (fun δ _ ↦ (hcomp δ).1) hdisj hsub
  exact eq_of_unorientedGeodesicImage_subset hle ▸ hβB
/-- Finiteness of the set of primitive closed geodesics lying inside `frontier Y.carrier`. -/
theorem GeodesicSubsurface.finite_boundaryMulticurve {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    {γ : UnorientedPrimitiveGeodesic X |
      unorientedGeodesicImage γ ⊆ frontier Y.carrier}.Finite := by
  obtain ⟨B, -, -, -, -, -, -, -, -, hdisj, -, hfr, -⟩ := Y.isSubsurface.2.2.2
  rw [show {γ | unorientedGeodesicImage γ ⊆ frontier Y.carrier} = (B : Set _) by
    ext γ; simp only [Set.mem_ofPred_eq, hfr, Finset.mem_coe]
    exact (mem_finset_iff_image_subset_biUnion B hdisj γ).symm]
  exact B.finite_toSet
/-- Simple closed geodesic multicurve bounding `Y` in `X` (choice-free). -/
@[expose] def GeodesicSubsurface.boundaryMulticurve {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) : Finset (UnorientedPrimitiveGeodesic X) :=
  Y.finite_boundaryMulticurve.toFinset
private lemma GeodesicSubsurface.exists_core_witness {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    ∃ (L : Fin Y.numBoundary → ℝ)
      (S : MarkedBorderedSurface Y.subGenus Y.numBoundary L) (σ : PSL(2, ℝ)),
      IsIsometricCoreEmbedding X Y.carrier S σ ∧ Monotone L ∧
      (∀ γ ∈ Y.boundaryMulticurve, IsSimpleUnoriented γ) ∧
      (∀ γ₁ ∈ Y.boundaryMulticurve, ∀ γ₂ ∈ Y.boundaryMulticurve, γ₁ ≠ γ₂ →
        Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂)) ∧
      Disjoint Y.carrier (⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ) ∧
      frontier Y.carrier = (⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ) ∧
      (∀ i : Fin Y.numBoundary, ∃ γ ∈ Y.boundaryMulticurve, QuotientSurface.mk (moduliGroup X) ''
        (σ • pslAxis (S.marking (.peripheral Y.subGenus Y.numBoundary i)).1) =
          unorientedGeodesicImage γ ∧ L i = unorientedPrimitiveLength γ) ∧
      (∀ γ ∈ Y.boundaryMulticurve, ∃ i : Fin Y.numBoundary, QuotientSurface.mk (moduliGroup X) ''
        (σ • pslAxis (S.marking (.peripheral Y.subGenus Y.numBoundary i)).1) =
          unorientedGeodesicImage γ ∧ L i = unorientedPrimitiveLength γ) ∧
      (1 ≤ 2 * (Y.subGenus : ℤ) - 2 + (Y.numBoundary : ℤ)) ∧
      volume (dirichletDomain (moduliGroup X) UpperHalfPlane.I ∩
        QuotientSurface.mk (moduliGroup X) ⁻¹' Y.carrier) =
        ENNReal.ofReal (borderedArea Y.subGenus Y.numBoundary) ∧
      (let _ := (moduliIsClosed X).discrete; ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.ncard (Set.univ :
        Set (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
          x ∈ Y.carrier ∧ ∃ y ∈ frontier Y.carrier, dist x y < ε})) = Y.numBoundary) ∧
      (∀ γ ∈ Y.boundaryMulticurve, let _ := (moduliIsClosed X).discrete; ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        Set.ncard (Set.univ : Set (ConnectedComponents {x : QuotientSurface (moduliGroup X) //
          x ∈ Y.carrier ∧ ∃ y ∈ unorientedGeodesicImage γ, dist x y < ε})) =
          Nat.card {i : Fin Y.numBoundary // QuotientSurface.mk (moduliGroup X) ''
            (σ • pslAxis (S.marking (.peripheral Y.subGenus Y.numBoundary i)).1) =
              unorientedGeodesicImage γ}) := by
  obtain ⟨B, g₀, k, L, S, σ, h⟩ := Y.isSubsurface.2.2.2
  have hk : k = Y.numBoundary := by
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    exact ((tendsto_const_nhds.congr'
      (h.2.2.2.2.2.2.2.2.2.2.1.mono fun _ e ↦ e.symm)).limUnder_eq).symm
  have hg₀ : g₀ = Y.subGenus := by
    have heul := h.2.2.2.2.2.2.2.2.1; have hvol := h.2.2.2.2.2.2.2.2.2.1
    rw [GeodesicSubsurface.subGenus, hvol, ← hk, borderedArea, ENNReal.toReal_ofReal (by
      have : (1 : ℝ) ≤ 2 * (g₀ : ℝ) - 2 + (k : ℝ) := by exact_mod_cast heul
      nlinarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      show 2 * (g₀ : ℝ) - 2 + (k : ℝ) = ((2 * g₀ + k - 2 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring, Nat.floor_natCast]; omega
  have hB : B = Y.boundaryMulticurve := by
    ext γ; rw [GeodesicSubsurface.boundaryMulticurve, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      h.2.2.2.2.2.1, mem_finset_iff_image_subset_biUnion B h.2.2.2.1]
  subst hk; subst hg₀; subst hB; exact ⟨L, S, σ, h⟩
/-- Vector of geodesic boundary lengths `Fin k → ℝ` of `Y`. -/
def GeodesicSubsurface.boundaryLengths {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) : Fin Y.numBoundary → ℝ := Y.exists_core_witness.choose
/-- Marked bordered hyperbolic surface realizing the isometric geodesic completion of `Y`. -/
def GeodesicSubsurface.markedCompletion {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    MarkedBorderedSurface Y.subGenus Y.numBoundary Y.boundaryLengths :=
  Y.exists_core_witness.choose_spec.choose
/-- Hyperbolic isometry `σ : PSL(2, ℝ)` embedding `Y.markedCompletion.core` onto `Y.carrier`. -/
def GeodesicSubsurface.embeddingShift {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) : PSL(2, ℝ) := Y.exists_core_witness.choose_spec.choose_spec.choose
/-- Bordered moduli class of the geodesic completion of `Y`. -/
@[expose] def GeodesicSubsurface.completion {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    BorderedModuliSpace Y.subGenus Y.numBoundary Y.boundaryLengths :=
  Quotient.mk _ (Quotient.mk _ Y.markedCompletion)
theorem GeodesicSubsurface.isIsometricCoreEmbedding_markedCompletion {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    IsIsometricCoreEmbedding X Y.carrier Y.markedCompletion Y.embeddingShift :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.1
theorem GeodesicSubsurface.monotone_boundaryLengths {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) : Monotone Y.boundaryLengths :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.1
theorem GeodesicSubsurface.isSimple_boundary {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) {γ : UnorientedPrimitiveGeodesic X}
    (hγ : γ ∈ Y.boundaryMulticurve) : IsSimpleUnoriented γ :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.1 γ hγ
theorem GeodesicSubsurface.disjoint_boundary {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) {γ₁ γ₂ : UnorientedPrimitiveGeodesic X}
    (h₁ : γ₁ ∈ Y.boundaryMulticurve) (h₂ : γ₂ ∈ Y.boundaryMulticurve) (hne : γ₁ ≠ γ₂) :
    Disjoint (unorientedGeodesicImage γ₁) (unorientedGeodesicImage γ₂) :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.1 γ₁ h₁ γ₂ h₂ hne
theorem GeodesicSubsurface.disjoint_carrier_boundary {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    Disjoint Y.carrier (⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ) :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.1
theorem GeodesicSubsurface.frontier_carrier_eq {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    frontier Y.carrier = ⋃ γ ∈ Y.boundaryMulticurve, unorientedGeodesicImage γ :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
theorem GeodesicSubsurface.exists_boundary_eq_length {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) (i : Fin Y.numBoundary) :
    ∃ γ ∈ Y.boundaryMulticurve, Y.boundaryLengths i = unorientedPrimitiveLength γ := by
  obtain ⟨γ, hγ, -, hL⟩ :=
    Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1 i
  exact ⟨γ, hγ, hL⟩
theorem GeodesicSubsurface.exists_index_of_mem_boundary {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) {γ : UnorientedPrimitiveGeodesic X}
    (hγ : γ ∈ Y.boundaryMulticurve) :
    ∃ i : Fin Y.numBoundary, Y.boundaryLengths i = unorientedPrimitiveLength γ := by
  obtain ⟨i, -, hL⟩ :=
    Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 γ hγ
  exact ⟨i, hL⟩
theorem GeodesicSubsurface.boundaryLengths_pos {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) (i : Fin Y.numBoundary) : 0 < Y.boundaryLengths i :=
  Y.isIsometricCoreEmbedding_markedCompletion.1 i
theorem GeodesicSubsurface.euler_pos {g : ℕ} {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    1 ≤ 2 * (Y.subGenus : ℤ) - 2 + (Y.numBoundary : ℤ) :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.1
theorem GeodesicSubsurface.volume_carrier_eq {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    volume (dirichletDomain (moduliGroup X) UpperHalfPlane.I ∩
      QuotientSurface.mk (moduliGroup X) ⁻¹' Y.carrier) =
      ENNReal.ofReal (borderedArea Y.subGenus Y.numBoundary) :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.1
theorem GeodesicSubsurface.eventually_ncard_collar_components {g : ℕ} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    let _ := (moduliIsClosed X).discrete
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.ncard (Set.univ : Set (ConnectedComponents
      {x : QuotientSurface (moduliGroup X) // x ∈ Y.carrier ∧ ∃ y ∈ frontier Y.carrier,
        dist x y < ε})) = Y.numBoundary :=
  Y.exists_core_witness.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.1
/-- The canonical Teichmüller representative `Quotient.out Y.completion` admits a marked
representative `S₀` that embeds isometrically onto `Y.carrier` via `Y.embeddingShift`. -/
theorem GeodesicSubsurface.exists_isIsometricCoreEmbedding_out_completion {g : ℕ}
    {X : ModuliSpace g} (Y : GeodesicSubsurface X) :
    ∃ S₀ : MarkedBorderedSurface Y.subGenus Y.numBoundary Y.boundaryLengths,
      Quotient.mk (borderedTeichmullerSetoid _ _ _) S₀ = Quotient.out Y.completion ∧
      IsIsometricCoreEmbedding X Y.carrier S₀ Y.embeddingShift := by
  let T₀ : BorderedTeichmullerSpace Y.subGenus Y.numBoundary Y.boundaryLengths :=
    Quotient.mk (borderedTeichmullerSetoid _ _ _) Y.markedCompletion
  obtain ⟨q, hq⟩ := Quotient.exact (Quotient.out_eq Y.completion :
    Quotient.mk (orbitRel (BorderedMappingClassGroup _ _) _) (Quotient.out Y.completion) =
      Quotient.mk (orbitRel (BorderedMappingClassGroup _ _) _) T₀)
  induction q using QuotientGroup.induction_on with | H ψ =>
  exact ⟨actPureBorderedAut ψ Y.markedCompletion, hq,
    (isIsometricCoreEmbedding_actPureBorderedAut ψ).mpr Y.isIsometricCoreEmbedding_markedCompletion⟩
/-- Hyperbolic area `2π (2 g₀ - 2 + k)` of a geodesic subsurface `Y : GeodesicSubsurface X`. -/
@[expose] def subsurfaceArea {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) : ℝ :=
  borderedArea Y.subGenus Y.numBoundary
/-- Total boundary length `∑ γ ∈ ∂Y, mult_Y(γ) * ℓ_X(γ)` of `Y` (choice-free). -/
@[expose] def subsurfaceBoundaryLength {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) : ℝ :=
  ∑ γ ∈ Y.boundaryMulticurve, (Y.boundaryMultiplicity γ : ℝ) * unorientedPrimitiveLength γ
/-- Agreement between `subsurfaceBoundaryLength Y` and `totalBoundaryLength Y.boundaryLengths`. -/
theorem subsurfaceBoundaryLength_eq_totalBoundaryLength {g} {X : ModuliSpace g}
    (Y : GeodesicSubsurface X) :
    subsurfaceBoundaryLength Y = totalBoundaryLength Y.boundaryLengths := by
  classical
  have hspec := Y.exists_core_witness.choose_spec.choose_spec.choose_spec
  let f : Fin Y.numBoundary → UnorientedPrimitiveGeodesic X :=
    fun i ↦ (hspec.2.2.2.2.2.2.1 i).choose
  have hf : ∀ i, f i ∈ Y.boundaryMulticurve ∧ QuotientSurface.mk (moduliGroup X) ''
      (Y.embeddingShift • pslAxis (Y.markedCompletion.marking (.peripheral _ _ i)).1) =
      unorientedGeodesicImage (f i) ∧ Y.boundaryLengths i = unorientedPrimitiveLength (f i) :=
    fun i ↦ (hspec.2.2.2.2.2.2.1 i).choose_spec
  rw [totalBoundaryLength,
    ← Finset.sum_fiberwise_of_maps_to (g := f) (fun i _ ↦ (hf i).1)]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsum : (∑ i ∈ Finset.univ.filter (fun i ↦ f i = γ), Y.boundaryLengths i) =
      ((Finset.univ.filter (fun i ↦ f i = γ)).card : ℝ) * unorientedPrimitiveLength γ := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(hf i).2.2, (Finset.mem_filter.mp hi).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum]; congr 2
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  dsimp only [GeodesicSubsurface.boundaryMultiplicity]
  rw [(tendsto_const_nhds.congr'
    ((hspec.2.2.2.2.2.2.2.2.2.2.2 γ hγ).mono fun _ e ↦ e.symm)).limUnder_eq,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun him ↦ eq_of_unorientedGeodesicImage_subset ((hf i).2.1.symm.trans him).subset,
    fun hfi ↦ hfi ▸ (hf i).2.1⟩
/-- Negative Euler characteristic `|χ(Y)| = 2 g₀ + k - 2` of `Y : GeodesicSubsurface X`. -/
@[expose] def eulerMag {g} {X : ModuliSpace g} (Y : GeodesicSubsurface X) : ℕ :=
  2 * Y.subGenus + Y.numBoundary - 2
/-- Family `Sub_T(X)` of geodesic subsurfaces of `X` with `ℓ(∂Y) ≤ 2 T` and `Area(Y) ≤ 4 T`. -/
@[expose] def SubT {g} (X : ModuliSpace g) (T : ℝ) : Set (GeodesicSubsurface X) :=
  {Y | subsurfaceBoundaryLength Y ≤ 2 * T ∧ subsurfaceArea Y ≤ 4 * T}
/-- Complex dimension `3g - 3 + n` of `𝒯_{g, n}(L)` (`0` when `3g + n ≤ 3`). -/
@[expose] def fnDim (g n : ℕ) : ℕ := 3 * g + n - 3
/-- Fenchel–Nielsen coordinate space `(ℝ^{3g-3+n} × ℝ^{3g-3+n})` of lengths and twists. -/
abbrev FNCoord (g n : ℕ) : Type := (Fin (fnDim g n) → ℝ) × (Fin (fnDim g n) → ℝ)
/-- Positive length octant `{(ℓ, τ) | ∀ i, 0 < ℓ i}` in `FNCoord g n`. -/
@[expose] def fnPositiveOctant (g n : ℕ) : Set (FNCoord g n) := {p | ∀ i, 0 < p.1 i}
/-- Canonical embedding `TeichmullerSpace g → BorderedTeichmullerSpace g 0 0`. -/
@[expose] def closedToBorderedTeichmuller {g : ℕ} (Y : TeichmullerSpace g) :
    BorderedTeichmullerSpace g 0 0 := Quotient.liftOn Y (fun S ↦
  Quotient.mk _ (closedToBorderedMarked S)) fun _ _ ⟨σ, hg, hm⟩ ↦ Quotient.sound ⟨σ, hg, hm⟩
/-- Measurable orbit transversal predicate for a group action `G` on `α`. -/
@[expose] def IsMeasurableOrbitTransversal {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] (D : Set α) : Prop :=
  MeasurableSet D ∧ ∀ x : α, ∃! y : α, y ∈ D ∧ orbitRel G α y x
/-- Ordered maximal system of `3g - 3 + n` pairwise disjoint primitive simple curves on
`Σ_{g, n}`. -/
@[expose] def IsPantsDecomposition (g n : ℕ) (γ : Fin (fnDim g n) → EssentialCurve g n) : Prop :=
  1 ≤ 2 * (g : ℤ) - 2 + (n : ℤ) ∧ Injective γ ∧
    (∀ i, IsSimpleEssentialCurve g n (γ i)) ∧
    (∀ i, IsPrimitiveEssentialCurve g n (γ i)) ∧
    ∀ i j : Fin (fnDim g n), i ≠ j → AreDisjointEssentialCurves g n (γ i) (γ j)
/-- Unit-period Dehn-twist shift `(ℓ, τ) ↦ (ℓ, update τ i (τ i + ℓ i))` on `fnPositiveOctant`. -/
@[expose] def fnCoordShiftTwist {g n : ℕ} (p : fnPositiveOctant g n) (i : Fin (fnDim g n)) :
    fnPositiveOctant g n := ⟨(p.1.1, Function.update p.1.2 i (p.1.2 i + p.1.1 i)), p.2⟩
/-- Definitional unfolding of `fnCoordShiftTwist`. -/
theorem fnCoordShiftTwist_def {g n : ℕ} (p : fnPositiveOctant g n) (i : Fin (fnDim g n)) :
    fnCoordShiftTwist p i = ⟨(p.1.1, Function.update p.1.2 i (p.1.2 i + p.1.1 i)), p.2⟩ := rfl
/-- Automorphism `ψ` is a primitive separating Dehn twist (`ε = ±1`) around `η` realized via an
amalgamated free-product pushout square `G₁ *_ℤ G₂ ≃ Orientable g n` with nontrivial factors. -/
@[expose] def IsSeparatingDehnTwistAut {g n : ℕ} (η : EssentialCurve g n)
    (ψ : MulAut (Orientable g n)) : Prop :=
  IsPrimitiveEssentialCurve g n η ∧
    ∃ (x : {z : Orientable g n // IsEssentialElement z})
      (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂)
      (i₁ : Multiplicative ℤ →* G₁) (i₂ : Multiplicative ℤ →* G₂)
      (j₁ : G₁ →* Orientable g n) (j₂ : G₂ →* Orientable g n)
      (hsq : Group.IsPushoutSquare.{0} i₁ i₂ j₁ j₂) (ε : ℤ),
      Quotient.mk (unorientedConjSetoid g n) x = η ∧ (ε = 1 ∨ ε = -1) ∧
        Function.Injective i₁ ∧ Function.Injective i₂ ∧
        Set.range i₁ ≠ Set.univ ∧ Set.range i₂ ≠ Set.univ ∧
        j₂ (i₂ (Multiplicative.ofAdd 1)) = x.1 ∧
        ψ = hsq.dehnTwist ⟨i₂ (Multiplicative.ofAdd ε),
          Subgroup.mem_centralizer_iff.mpr fun _ ⟨u, hu⟩ ↦ hu ▸ (by
            rw [← map_mul, ← map_mul, mul_comm])⟩
/-- Automorphism `ψ` is a primitive non-separating Dehn twist (`ε = ±1`) around `η` realized via
an HNN extension splitting `HNN(G, ⟨x₁⟩, ⟨x₂⟩) ≃* Orientable g n`. -/
@[expose] def IsNonseparatingDehnTwistAut {g n : ℕ} (η : EssentialCurve g n)
    (ψ : MulAut (Orientable g n)) : Prop :=
  IsPrimitiveEssentialCurve g n η ∧
    ∃ (x : {z : Orientable g n // IsEssentialElement z})
      (G : Type) (_ : Group G) (x₁ x₂ : G)
      (φ : Subgroup.zpowers x₁ ≃* Subgroup.zpowers x₂)
      (e : HNNExtension G (Subgroup.zpowers x₁) (Subgroup.zpowers x₂) φ ≃* Orientable g n)
      (ε : ℤ),
      Quotient.mk (unorientedConjSetoid g n) x = η ∧ (ε = 1 ∨ ε = -1) ∧
        e (HNNExtension.of x₁) = x.1 ∧
        ψ = (e.symm.trans (HNNExtension.dehnTwist φ ⟨x₁ ^ ε,
          Subgroup.mem_centralizer_iff.mpr fun _ ⟨k, hk⟩ ↦ by
            rw [← hk, ← zpow_add, ← zpow_add, add_comm]⟩)).trans e
/-- Automorphism `ψ` is a primitive Dehn twist (`ε = ±1`) around `η`. -/
@[expose] def IsPrimitiveDehnTwistAut {g n : ℕ} (η : EssentialCurve g n)
    (ψ : MulAut (Orientable g n)) : Prop :=
  IsSeparatingDehnTwistAut η ψ ∨ IsNonseparatingDehnTwistAut η ψ
/-- Orbifold-weighted pushforward of a measure on `α` restricted to `D`, weighting each orbit
`q = G · y` by `1 / |Stab_G(y)|`. -/
@[expose] def orbifoldOrbitPushforward {G α : Type*} [Group G] [MulAction G α]
    [MeasurableSpace α] [MeasurableSpace (orbitRel.Quotient G α)]
    (μ : Measure α) (D : Set α) : Measure (orbitRel.Quotient G α) :=
  ((μ.restrict D).map (Quotient.mk (orbitRel G α))).withDensity fun q ↦
    (Nat.card (MulAction.stabilizer G (Quotient.out q)) : ℝ≥0∞)⁻¹
/-- Fenchel–Nielsen global length-twist chart on `BorderedTeichmullerSpace g n L` (Wolpert 1982),
normalized by primitive unit-period Dehn twists `ψ_i` along each pants curve `γ i` and the
Kerckhoff–Buser hyperbolic cosine law along a primitive simple transverse curve `β_i` disjoint from
`γ j` (`j ≠ i`) with frequency `c_i = 1` (`i(β_i, γ_i) = 2`) when `ψ_i` is separating and
`c_i = 1 / 2` (`i = 1`) or `c_i = 1` (`i = 2`) when `ψ_i` is non-separating. -/
@[expose] def IsFenchelNielsenChart (g n : ℕ) (L : Fin n → ℝ)
    (γ : Fin (fnDim g n) → EssentialCurve g n)
    (e : fnPositiveOctant g n → BorderedTeichmullerSpace g n L) : Prop :=
  IsPantsDecomposition g n γ ∧ (∀ k, 0 ≤ L k) ∧ IsOpenEmbedding e ∧
    (∀ p i, curveLength (e p) (γ i) = p.1.1 i) ∧
    ∀ i, ∃ (δ_i : BorderedMappingClassGroup g n) (ψ_i : pureBorderedAutSubgroup g n),
      QuotientGroup.mk ψ_i = δ_i ∧ (∀ p, δ_i • e p = e (fnCoordShiftTwist p i)) ∧
      ∃ (β_i : EssentialCurve g n) (c_i : ℝ) (A_i B_i t0_i : (Fin (fnDim g n) → ℝ) → ℝ),
        IsSimpleEssentialCurve g n β_i ∧ IsPrimitiveEssentialCurve g n β_i ∧
        (∀ j, j ≠ i → AreDisjointEssentialCurves g n β_i (γ j)) ∧
        ((IsSeparatingDehnTwistAut (γ i) ψ_i.1 ∧ c_i = 1 ∧
            ∀ p, HasGeometricIntersectionCount (e p) β_i (γ i) 2) ∨
          (IsNonseparatingDehnTwistAut (γ i) ψ_i.1 ∧
            ((c_i = 1 / 2 ∧ ∀ p, HasGeometricIntersectionCount (e p) β_i (γ i) 1) ∨
              (c_i = 1 ∧ ∀ p, HasGeometricIntersectionCount (e p) β_i (γ i) 2)))) ∧
        (∀ ℓ, (∀ j, 0 < ℓ j) → 0 < A_i ℓ) ∧ ∀ p : fnPositiveOctant g n,
          Real.cosh (curveLength (e p) β_i / 2) =
            A_i p.1.1 * Real.cosh (c_i * (p.1.2 i - t0_i p.1.1)) + B_i p.1.1
/-- Orbifold pushforward of `∏ dℓ_i dτ_i` along chart `e` and `Mod_{g, n}`-transversal `D`. -/
@[expose] def fnModuliPushforward {g n : ℕ} {L : Fin n → ℝ}
    (e : fnPositiveOctant g n → BorderedTeichmullerSpace g n L)
    (D : Set (BorderedTeichmullerSpace g n L)) : Measure (BorderedModuliSpace g n L) :=
  @orbifoldOrbitPushforward (BorderedMappingClassGroup g n) (BorderedTeichmullerSpace g n L)
    _ _ _ (instMeasurableSpaceBorderedModuliSpace g n L)
    ((Measure.comap (Subtype.val : fnPositiveOctant g n → FNCoord g n) volume).map e) D
/-- Wolpert's canonical chart- and transversal-independent WP measure on `ℳ_{g, n}(L)`. -/
@[expose] def IsWolpertModuliMeasure (g n : ℕ) (L : Fin n → ℝ)
    (ν : Measure (BorderedModuliSpace g n L)) : Prop :=
  (∃ γ e D, IsFenchelNielsenChart g n L γ e ∧ D ⊆ range e ∧
    IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g n) D) ∧
    ∀ γ e D, IsFenchelNielsenChart g n L γ e → D ⊆ range e →
      IsMeasurableOrbitTransversal (G := BorderedMappingClassGroup g n) D →
      fnModuliPushforward e D = ν
/-- Canonical choice-free Weil–Petersson measure on `BorderedModuliSpace g n L`. -/
@[expose] def wpModuliMeasure (g n : ℕ) (L : Fin n → ℝ) : Measure (BorderedModuliSpace g n L) :=
  sSup {ν | IsWolpertModuliMeasure g n L ν}
/-- Fenchel–Nielsen global length-twist chart on closed `TeichmullerSpace g` (Wolpert 1982),
normalized by primitive unit-period Dehn twists `ψ_i` along each pants curve `γ i` and the
Kerckhoff–Buser hyperbolic cosine law along a primitive simple transverse curve `β_i` disjoint from
`γ j` (`j ≠ i`) with frequency `c_i = 1` (`i(β_i, γ_i) = 2`) when `ψ_i` is separating and
`c_i = 1 / 2` (`i = 1`) or `c_i = 1` (`i = 2`) when `ψ_i` is non-separating. -/
@[expose] def IsClosedFenchelNielsenChart (g : ℕ) (γ : Fin (fnDim g 0) → EssentialCurve g 0)
    (e : fnPositiveOctant g 0 ≃ₜ TeichmullerSpace g) : Prop :=
  2 ≤ g ∧ IsPantsDecomposition g 0 γ ∧
    (∀ p i, curveLength (closedToBorderedTeichmuller (e p)) (γ i) = p.1.1 i) ∧
    ∀ i, ∃ (δ_i : MappingClassGroup g) (ψ_i : orientableAutSubgroup g),
      QuotientGroup.mk ψ_i = δ_i ∧ (∀ p, δ_i • e p = e (fnCoordShiftTwist p i)) ∧
      ∃ (β_i : EssentialCurve g 0) (c_i : ℝ) (A_i B_i t0_i : (Fin (fnDim g 0) → ℝ) → ℝ),
        IsSimpleEssentialCurve g 0 β_i ∧ IsPrimitiveEssentialCurve g 0 β_i ∧
        (∀ j, j ≠ i → AreDisjointEssentialCurves g 0 β_i (γ j)) ∧
        ((IsSeparatingDehnTwistAut (γ i) ψ_i.1 ∧ c_i = 1 ∧
            ∀ p, HasGeometricIntersectionCount (closedToBorderedTeichmuller (e p)) β_i (γ i) 2) ∨
          (IsNonseparatingDehnTwistAut (γ i) ψ_i.1 ∧
            ((c_i = 1 / 2 ∧
                ∀ p, HasGeometricIntersectionCount
                  (closedToBorderedTeichmuller (e p)) β_i (γ i) 1) ∨
              (c_i = 1 ∧
                ∀ p, HasGeometricIntersectionCount
                  (closedToBorderedTeichmuller (e p)) β_i (γ i) 2)))) ∧
        (∀ ℓ, (∀ j, 0 < ℓ j) → 0 < A_i ℓ) ∧ ∀ p : fnPositiveOctant g 0,
          Real.cosh (curveLength (closedToBorderedTeichmuller (e p)) β_i / 2) =
            A_i p.1.1 * Real.cosh (c_i * (p.1.2 i - t0_i p.1.1)) + B_i p.1.1
/-- Orbifold pushforward of `∏ dℓ_i dτ_i` along closed chart `e` and `Mod_g`-transversal `D`. -/
@[expose] def fnClosedPushforward {g : ℕ} (e : fnPositiveOctant g 0 ≃ₜ TeichmullerSpace g)
    (D : Set (TeichmullerSpace g)) : Measure (ModuliSpace g) :=
  @orbifoldOrbitPushforward (MappingClassGroup g) (TeichmullerSpace g)
    _ _ _ (instMeasurableSpaceModuliSpace g)
    ((Measure.comap (Subtype.val : fnPositiveOctant g 0 → FNCoord g 0) volume).map e) D
/-- Wolpert's canonical chart- and transversal-independent WP measure on `ModuliSpace g`. -/
@[expose] def IsWolpertClosedMeasure (g : ℕ) (ν : Measure (ModuliSpace g)) : Prop :=
  (∃ γ, ∃ e, ∃ D : Set (TeichmullerSpace g), IsClosedFenchelNielsenChart g γ e ∧
    IsMeasurableOrbitTransversal (G := MappingClassGroup g) D) ∧
    ∀ γ e (D : Set (TeichmullerSpace g)), IsClosedFenchelNielsenChart g γ e →
      IsMeasurableOrbitTransversal (G := MappingClassGroup g) D → fnClosedPushforward e D = ν
/-- Canonical choice-free Weil–Petersson measure on `ModuliSpace g`. -/
@[expose] def wpMeasure (g : ℕ) : Measure (ModuliSpace g) := sSup {ν | IsWolpertClosedMeasure g ν}
/-- Weil–Petersson volume `V_{g, n}(L) = (wpModuliMeasure g n L Set.univ).toReal`. -/
@[expose] def wpVolume (g n : ℕ) (L : Fin n → ℝ) : ℝ := (wpModuliMeasure g n L Set.univ).toReal
/-- Cusped Weil–Petersson volume `V_{g, n} = V_{g, n}(0, ..., 0)`. -/
@[expose] def wpCuspVolume (g n : ℕ) : ℝ := wpVolume g n 0
/-- Closed Weil–Petersson volume `V_g = (wpMeasure g Set.univ).toReal`. -/
@[expose] def wpClosedVolume (g : ℕ) : ℝ := (wpMeasure g Set.univ).toReal
/-- Weil–Petersson probability `Prob_WP^g(A) = (wpMeasure g A).toReal / V_g`. -/
@[expose] def wpProb (g : ℕ) (A : Set (ModuliSpace g)) : ℝ :=
  (wpMeasure g A).toReal / wpClosedVolume g
theorem wpVolume_nonneg (g n : ℕ) (L : Fin n → ℝ) : 0 ≤ wpVolume g n L := ENNReal.toReal_nonneg
theorem wpClosedVolume_nonneg (g : ℕ) : 0 ≤ wpClosedVolume g := ENNReal.toReal_nonneg
theorem wpProb_nonneg (g : ℕ) (A : Set (ModuliSpace g)) : 0 ≤ wpProb g A :=
  div_nonneg ENNReal.toReal_nonneg (wpClosedVolume_nonneg g)
theorem wpProb_le_one (g : ℕ) (A : Set (ModuliSpace g)) (hfin : wpMeasure g Set.univ ≠ ⊤) :
    wpProb g A ≤ 1 := by
  by_cases h0 : wpClosedVolume g = 0; · simp [wpProb, h0]
  rw [wpProb, div_le_one (lt_of_le_of_ne (wpClosedVolume_nonneg g) (Ne.symm h0))]
  exact ENNReal.toReal_mono hfin (measure_mono (subset_univ A))
theorem wpVolume_eq_zero_of_unstable {g n : ℕ} (L : Fin n → ℝ) (h : 2 * (g : ℤ) - 2 + (n : ℤ) ≤ 0) :
    wpVolume g n L = 0 := by
  have he : {ν : Measure (BorderedModuliSpace g n L) | IsWolpertModuliMeasure g n L ν} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨_, _, _, ⟨⟨heul, _⟩, _⟩, _⟩, _⟩ ↦ by omega
  rw [wpVolume, wpModuliMeasure, he, sSup_empty]
  exact ENNReal.toReal_zero
/-- Concrete non-vacuity witness on the genus-`2` regular octagon surface `standardModuliPoint`. -/
theorem witness_standardModuliPoint_genus_two : let X := standardModuliPoint (g := 2) (by decide)
    0 < systole X ∧ 0 < injRad X ∧ injRad X = systole X / 2 ∧ Real.log 3 ≤ surfaceDiam X ∧
      laplaceEigenvalue X 0 = 0 ∧ spectralParam X 0 = Complex.I / 2 :=
  let X := standardModuliPoint (g := 2) (by decide)
  ⟨systole_pos X, injRad_pos X, injRad_eq_half_systole X,
    by have h := log_two_mul_sub_one_le_surfaceDiam X; norm_num at h; exact h,
    laplaceEigenvalue_zero X, spectralParam_zero X⟩
/-- Equivalence between `WeilPetersson.IsPrimitiveIn` on `Γ` and
`TauCeti.Fuchsian.IsPrimitiveElement Γ`. -/
theorem isPrimitiveIn_iff_isPrimitiveElement {Γ : Subgroup PSL(2, ℝ)} (γ : Γ) :
    IsPrimitiveIn γ ↔ TauCeti.Fuchsian.IsPrimitiveElement Γ γ :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ ne_comm

/-- Canonical carrier equivalence between `WeilPetersson.PrimitiveGeodesic X` and
`TauCeti.Fuchsian.PrimitiveGeodesic (moduliGroup X)`. -/
def primitiveGeodesicEquivFuchsian {g : ℕ} (X : ModuliSpace g) :
    PrimitiveGeodesic X ≃ TauCeti.Fuchsian.PrimitiveGeodesic (moduliGroup X) where
  toFun := Quotient.lift
    (fun a ↦ TauCeti.Fuchsian.PrimitiveGeodesic.mkOfElement
      ((isPrimitiveIn_iff_isPrimitiveElement a.1).mp a.2))
    fun a b ⟨h, hh⟩ ↦ Subtype.ext <| ConjClasses.mk_eq_mk_iff_isConj.mpr
      ⟨⟨h, h⁻¹, mul_inv_cancel h, inv_mul_cancel h⟩, by
        change h * a.1 = b.1 * h
        rw [hh, mul_assoc, inv_mul_cancel, mul_one]⟩
  invFun P := Quotient.mk _ ⟨P.exists_rep.choose,
    (isPrimitiveIn_iff_isPrimitiveElement _).mpr P.exists_rep.choose_spec.choose⟩
  left_inv γ := Quotient.inductionOn γ fun a ↦ by
    set P := TauCeti.Fuchsian.PrimitiveGeodesic.mkOfElement
      ((isPrimitiveIn_iff_isPrimitiveElement a.1).mp a.2)
    have hEq : P.1 = ConjClasses.mk P.exists_rep.choose :=
      congrArg Subtype.val P.exists_rep.choose_spec.choose_spec
    obtain ⟨u, hu⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp hEq
    refine Quotient.sound ⟨(u : moduliGroup X)⁻¹, ?_⟩
    have hu' : (u : moduliGroup X) * a.1 = P.exists_rep.choose * (u : moduliGroup X) := hu.eq
    change a.1 = (u : moduliGroup X)⁻¹ * P.exists_rep.choose * (u : moduliGroup X)⁻¹⁻¹
    rw [inv_inv, mul_assoc, ← hu', inv_mul_cancel_left]
  right_inv P := P.exists_rep.choose_spec.choose_spec.symm

/-- `primitiveGeodesicEquivFuchsian` preserves hyperbolic geodesic length identically. -/
@[simp] theorem length_primitiveGeodesicEquivFuchsian {g : ℕ} (X : ModuliSpace g)
    (γ : PrimitiveGeodesic X) :
    (primitiveGeodesicEquivFuchsian X γ).length = geodesicLength γ :=
  Quotient.inductionOn γ fun a ↦ (pslTranslationLength_eq_translationLength a.1.1).symm

/-- Uniqueness of `IsWolpertModuliMeasure g n L` (independent of chart and transversal). -/
theorem isWolpertModuliMeasure_unique {g n : ℕ} {L : Fin n → ℝ}
    {ν₁ ν₂ : Measure (BorderedModuliSpace g n L)}
    (h₁ : IsWolpertModuliMeasure g n L ν₁) (h₂ : IsWolpertModuliMeasure g n L ν₂) : ν₁ = ν₂ := by
  obtain ⟨γ, e, D, he, hD, htr⟩ := h₁.1
  exact (h₁.2 γ e D he hD htr).symm.trans (h₂.2 γ e D he hD htr)

/-- Whenever `IsWolpertModuliMeasure g n L ν` holds, `wpModuliMeasure g n L = ν` without choice. -/
theorem wpModuliMeasure_eq_of_isWolpertModuliMeasure {g n : ℕ} {L : Fin n → ℝ}
    {ν : Measure (BorderedModuliSpace g n L)} (hν : IsWolpertModuliMeasure g n L ν) :
    wpModuliMeasure g n L = ν := by
  have hset : {μ | IsWolpertModuliMeasure g n L μ} = {ν} :=
    Set.ext fun μ ↦ ⟨fun hμ ↦ isWolpertModuliMeasure_unique hμ hν, fun h ↦ h ▸ hν⟩
  rw [wpModuliMeasure, hset, sSup_singleton]

/-- Canonical uniqueness of `IsWolpertClosedMeasure g` (independent of chart and transversal). -/
theorem isWolpertClosedMeasure_unique {g : ℕ} {ν₁ ν₂ : Measure (ModuliSpace g)}
    (h₁ : IsWolpertClosedMeasure g ν₁) (h₂ : IsWolpertClosedMeasure g ν₂) : ν₁ = ν₂ := by
  obtain ⟨γ, e, D, he, htr⟩ := h₁.1
  exact (h₁.2 γ e D he htr).symm.trans (h₂.2 γ e D he htr)

/-- Whenever `IsWolpertClosedMeasure g ν` holds, `wpMeasure g = ν` without choice. -/
theorem wpMeasure_eq_of_isWolpertClosedMeasure {g : ℕ} {ν : Measure (ModuliSpace g)}
    (hν : IsWolpertClosedMeasure g ν) : wpMeasure g = ν := by
  have hset : {μ | IsWolpertClosedMeasure g μ} = {ν} :=
    Set.ext fun μ ↦ ⟨fun hμ ↦ isWolpertClosedMeasure_unique hμ hν, fun h ↦ h ▸ hν⟩
  rw [wpMeasure, hset, sSup_singleton]


/-- Evaluation of `systole` on a marked representative `mkModuli S`. -/
theorem systole_mkModuli {g : ℕ} (S : MarkedClosedSurface g) :
    systole (mkModuli S) = ⨅ γ : {γ : S.group // γ ≠ 1}, pslTranslationLength γ.1.1 := by rfl

/-- Evaluation of `surfaceDiam` on a marked representative `mkModuli S`. -/
theorem surfaceDiam_mkModuli {g : ℕ} (S : MarkedClosedSurface g) :
    surfaceDiam (mkModuli S) = @diam (QuotientSurface S.group)
      (@MetricSpace.toPseudoMetricSpace _
        (@instMetricSpaceQuotientSurface S.group S.isClosed.discrete)) Set.univ := by rfl

/-- Evaluation of `laplaceEigenvalue` on a marked representative `mkModuli S`. -/
theorem laplaceEigenvalue_mkModuli {g : ℕ} (S : MarkedClosedSurface g) (k : ℕ) :
    laplaceEigenvalue (mkModuli S) k =
      TauCeti.Manifold.laplaceEigenvalue 𝓘(ℝ, ℂ) (RiemannianQuotientSurface S.isClosed) k := by rfl
end WeilPetersson

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Cohomology.SectionsQuotient.Linear
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle

/-!
# Multi-Point Evaluation Kernel on a Regular Proper Curve

For an invertible sheaf `M` on a regular proper curve `C` over a field `k` and pairwise distinct
`k`-rational points `R : Fin f → (Spec k ⟶ C)`, this module defines the iteratively twisted
invertible sheaf `M(-∑ R_i)` (`twistNegPoints`) and the `k`-linear multi-point evaluation map
`multiPointEvalLinear : H⁰(C, M) →ₗ[k] ∀ i, Γ(R_i^* M, ⊤)`, proving that its kernel is
`k`-linearly equivalent to `H⁰(C, M(-∑ R_i))`.

## Main declarations

- `twistNegPoint`, `eulerDegree_twistNegPoint`: single-point ideal-sheaf twist `M(-Q)` and its
  Euler degree `deg(M) - 1`.
- `twistNegPoints`, `twistNegPoints_zero`, `twistNegPoints_succ`, `eulerDegree_twistNegPoints`:
  iterated multi-point twist `M(-∑ R_i)` and its Euler degree `deg(M) - f`.
- `multiPointEvalLinear`, `multiPointEvalLinear_apply`: `k`-linear multi-point evaluation map on
  global sections of `M`.
- `nonempty_linearEquiv_ker_multiPointEval`: kernel identification with `H⁰(C, M(-∑ R_i))` for
  pairwise distinct `k`-points.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherModuli
open AlgebraicGeometry.BrillNoetherModuli.CurvePowerBundle
open scoped PaperLib.AlgebraicGeometry.Curves

universe u

namespace AlgebraicGeometry.BrillNoetherModuli.CurveEvalKernel

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Twisting an invertible sheaf `M` on `C` by the ideal sheaf `𝒪_C(-Q)` of a `k`-point `Q`. -/
def twistNegPoint (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    (Q : Spec (.of k) ⟶ C.toScheme)
    (hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    InvertibleSheaf C.toScheme :=
  have := smoothOfRelativeDimension_regularProperCurve C
  have _ : IsClosedImmersion Q := Scheme.Hom.isClosedImmersion_of_comp_eq_id Q hQ
  let hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension Q
    hQ).isEffectiveCartier
  M.tensorProduct hI.toInvertibleSheaf

/-- Twisting an invertible sheaf `M` on `C` by the ideal sheaf of a `k`-point `Q` decreases its
Euler degree by `1`. -/
lemma eulerDegree_twistNegPoint (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    (Q : Spec (.of k) ⟶ C.toScheme)
    (hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    (twistNegPoint C M Q hQ).eulerDegree k = M.eulerDegree k - 1 := by
  have := smoothOfRelativeDimension_regularProperCurve C
  have _ : IsClosedImmersion Q := Scheme.Hom.isClosedImmersion_of_comp_eq_id Q hQ
  rw [← LineBundleClass.eulerDegree_mk, twistNegPoint, LineBundleClass.mk_tensorProduct,
    LineBundleClass.eulerDegree_mul_of_smooth, LineBundleClass.eulerDegree_mk,
    LineBundleClass.eulerDegree_mk, Scheme.Hom.eulerDegree_ker_of_smooth Q hQ]
  omega

/-- Iteratively twisting `M` by `-R_0 - ⋯ - R_{f-1}` for `f` rational points on `C`. -/
def twistNegPoints (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme) :
    {f : ℕ} → (R : Fin f → (Spec (.of k) ⟶ C.toScheme)) →
    (∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) →
    InvertibleSheaf C.toScheme
  | 0, _, _ => M
  | _ + 1, R, hR =>
      twistNegPoint C
        (twistNegPoints C M (fun i ↦ R i.castSucc) (fun i ↦ hR i.castSucc))
        (R (Fin.last _)) (hR (Fin.last _))

/-- Iteratively twisting by an empty family of points leaves an invertible sheaf unchanged. -/
@[simp]
lemma twistNegPoints_zero (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    (R : Fin 0 → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    twistNegPoints C M R hR = M := by
  rw [twistNegPoints]

/-- Inductive step for `twistNegPoints`: twisting by `f + 1` points twists the first `f`-point
sheaf by the last point `R (Fin.last f)`. -/
@[simp]
lemma twistNegPoints_succ (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    {f : ℕ} (R : Fin (f + 1) → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    twistNegPoints C M R hR =
      twistNegPoint C (twistNegPoints C M (fun i ↦ R i.castSucc) (fun i ↦ hR i.castSucc))
        (R (Fin.last f)) (hR (Fin.last f)) := by
  rw [twistNegPoints]

/-- Twisting an invertible sheaf `M` on `C` by `f` rational points decreases its Euler degree
by `f`. -/
lemma eulerDegree_twistNegPoints (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme) :
    ∀ {f : ℕ} (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
      (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))),
      (twistNegPoints C M R hR).eulerDegree k = M.eulerDegree k - (f : ℤ)
  | 0, _, _ => by simp
  | f + 1, R, hR => by
      rw [twistNegPoints_succ, eulerDegree_twistNegPoint, eulerDegree_twistNegPoints]
      omega

omit [IsAlgClosed k] in
/-- A `k`-point `Q : Spec k ⟶ C` has closed singleton image `{Q (closedPoint k)}`. -/
private lemma isClosed_singleton_kPoint (C : RegularProperCurveCat k)
    (Q : Spec (.of k) ⟶ C.toScheme) [IsClosedImmersion Q] :
    IsClosed ({Q (IsLocalRing.closedPoint k)} : Set C.toScheme) := by
  have hrange : Set.range Q.base = {Q (IsLocalRing.closedPoint k)} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      exact congrArg Q.base (Subsingleton.elim z (IsLocalRing.closedPoint k))
    · rintro rfl
      exact ⟨IsLocalRing.closedPoint k, rfl⟩
  rw [← hrange]
  exact Q.isClosedEmbedding.isClosed_range

omit [IsAlgClosed k] in
/-- On the complement `U₁ = {x_Q}ᶜ`, the preimage along `Q.ker.subschemeι` is empty (`⊥`). -/
private lemma subschemeι_preimage_compl_eq_bot (C : RegularProperCurveCat k)
    (Q : Spec (.of k) ⟶ C.toScheme) [IsClosedImmersion Q] :
    let U₁ : C.toScheme.Opens :=
      ⟨({Q (IsLocalRing.closedPoint k)} : Set C.toScheme)ᶜ,
        (isClosed_singleton_kPoint C Q).isOpen_compl⟩
    Q.ker.subschemeι ⁻¹ᵁ U₁ = ⊥ := by
  intro U₁
  apply TopologicalSpace.Opens.ext
  ext z
  simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hz
  have hfac : Q.toImage ≫ Q.ker.subschemeι = Q := Q.toImage_imageι
  have hsurj : Function.Surjective Q.toImage.base := fun y ↦
    ⟨(asIso Q.toImage).inv y, by
      change ((asIso Q.toImage).inv ≫ (asIso Q.toImage).hom) y = y
      rw [Iso.inv_hom_id]
      rfl⟩
  obtain ⟨w, rfl⟩ := hsurj z
  have hw : w = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  subst hw
  have heq : Q.ker.subschemeι (Q.toImage (IsLocalRing.closedPoint k)) =
      Q (IsLocalRing.closedPoint k) := by
    change (Q.toImage ≫ Q.ker.subschemeι) (IsLocalRing.closedPoint k) = _
    rw [hfac]
  exact hz heq

omit [IsAlgClosed k] in
/-- Pulling back a sheaf of modules `N` to `U₁` where `Q.ker.subschemeι ⁻¹ᵁ U₁ = ⊥` kills
`N ⊗ (Q.ker.subschemeι)_* 𝒪`. -/
private lemma isZero_pullback_tensor_pushforward_subscheme (C : RegularProperCurveCat k)
    (Q : Spec (.of k) ⟶ C.toScheme) [IsClosedImmersion Q]
    (M : C.toScheme.Modules) :
    let U₁ : C.toScheme.Opens :=
      ⟨({Q (IsLocalRing.closedPoint k)} : Set C.toScheme)ᶜ,
        (isClosed_singleton_kPoint C Q).isOpen_compl⟩
    IsZero ((Scheme.Modules.pullback U₁.ι).obj
      (M ⊗ (Scheme.Modules.pushforward Q.ker.subschemeι).obj
        (𝟙_ Q.ker.subscheme.Modules))) := by
  intro U₁
  let Z := (Scheme.Modules.pushforward Q.ker.subschemeι).obj (𝟙_ Q.ker.subscheme.Modules)
  have hbot : Q.ker.subschemeι ⁻¹ᵁ U₁ = ⊥ := subschemeι_preimage_compl_eq_bot C Q
  have hZres : IsZero (Z.restrict U₁.ι) := by
    rw [IsZero.iff_id_eq_zero]
    refine Scheme.Modules.hom_ext _ _ fun W ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    have hle : Q.ker.subschemeι ⁻¹ᵁ (U₁.ι ''ᵁ W) ≤ ⊥ := by
      rw [← hbot]
      intro z hz
      exact U₁.opensRange_ι ▸ U₁.ι.image_le_opensRange W hz
    have heq : Q.ker.subschemeι ⁻¹ᵁ (U₁.ι ''ᵁ W) = ⊥ := le_bot_iff.mp hle
    have hsub : Subsingleton Γ(Z.restrict U₁.ι, W) := by
      have e1 : Γ(Z.restrict U₁.ι, W) ≅ Γ(Z, U₁.ι ''ᵁ W) := Z.restrictAppIso U₁.ι W
      have e2 : Γ(Z, U₁.ι ''ᵁ W) ≅ Γ(𝟙_ Q.ker.subscheme.Modules, ⊥) :=
        (𝟙_ Q.ker.subscheme.Modules).presheaf.mapIso (eqToIso heq.symm).op
      have hsubBot : Subsingleton Γ(𝟙_ Q.ker.subscheme.Modules, ⊥) :=
        ⟨fun a b ↦ by
          have h10 : (1 : Γ(Q.ker.subscheme, ⊥)) = 0 := Subsingleton.elim 1 0
          calc
            a = (1 : Γ(Q.ker.subscheme, ⊥)) • a := (one_smul _ a).symm
            _ = (0 : Γ(Q.ker.subscheme, ⊥)) • a := by rw [h10]
            _ = 0 := zero_smul _ a
            _ = (0 : Γ(Q.ker.subscheme, ⊥)) • b := (zero_smul _ b).symm
            _ = (1 : Γ(Q.ker.subscheme, ⊥)) • b := by rw [h10]
            _ = b := one_smul _ b⟩
      exact (e1 ≪≫ e2).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hsubBot
    exact Subsingleton.elim _ _
  have hZpb : IsZero ((Scheme.Modules.pullback U₁.ι).obj Z) :=
    hZres.of_iso ((Scheme.Modules.restrictFunctorIsoPullback U₁.ι).app Z).symm
  have hten : IsZero ((Scheme.Modules.pullback U₁.ι).obj M ⊗
      (Scheme.Modules.pullback U₁.ι).obj Z) := by
    let _ : MonoidalPreadditive U₁.toScheme.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive U₁.toScheme.sheaf
    rw [IsZero.iff_id_eq_zero]
    calc
      𝟙 ((Scheme.Modules.pullback U₁.ι).obj M ⊗ (Scheme.Modules.pullback U₁.ι).obj Z)
        = (Scheme.Modules.pullback U₁.ι).obj M ◁ 𝟙 ((Scheme.Modules.pullback U₁.ι).obj Z) :=
            (whiskerLeft_id _ _).symm
      _ = (Scheme.Modules.pullback U₁.ι).obj M ◁ 0 := by rw [hZpb.eq_of_src (𝟙 _) 0]
      _ = 0 := @MonoidalPreadditive.whiskerLeft_zero _ _ _ _
            (TauCeti.SheafOfModules.monoidalPreadditive U₁.toScheme.sheaf) _ _ _
  exact hten.of_iso (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₁.ι) M Z))

omit [IsAlgClosed k] in
/-- On a trivializing open `U₂ ∋ x_Q` of `M`, the quotient morphism
`q_Q : M ⟶ M ⊗ (Q.ker.subschemeι)_* 𝒪` vanishes on a section `s` over `⊤` iff `Q^* s = 0`. -/
private lemma singlePoint_quot_eq_zero_iff (C : RegularProperCurveCat k)
    (M : InvertibleSheaf C.toScheme)
    (Q : Spec (.of k) ⟶ C.toScheme) [IsClosedImmersion Q] (s : Γ(M.obj, ⊤)) :
    let qQ : M.obj ⟶ M.obj ⊗ (Scheme.Modules.pushforward Q.ker.subschemeι).obj
        (𝟙_ Q.ker.subscheme.Modules) :=
      (ρ_ M.obj).inv ≫
        (M.obj ◁ SheafOfModules.unitToPushforwardObjUnit Q.ker.subschemeι.toRingCatSheafHom)
    qQ.app ⊤ s = 0 ↔ Q.pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top Q).ge s = 0 := by
  intro qQ
  let xQ : C.toScheme := Q (IsLocalRing.closedPoint k)
  let U₁ : C.toScheme.Opens :=
    ⟨({xQ} : Set C.toScheme)ᶜ, (isClosed_singleton_kPoint C Q).isOpen_compl⟩
  obtain ⟨U₂, t₂, hx₂⟩ := Scheme.Modules.exists_mem_trivialization M.obj xQ
  have hcov : U₁ ⊔ U₂ = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext x
    simp only [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top, Set.mem_union,
      Set.mem_univ, iff_true]
    by_cases h : x = xQ
    · exact Or.inr (h ▸ hx₂)
    · exact Or.inl h
  let P := M.obj ⊗ (Scheme.Modules.pushforward Q.ker.subschemeι).obj (𝟙_ Q.ker.subscheme.Modules)
  have hZero1 : IsZero ((Scheme.Modules.pullback U₁.ι).obj P) :=
    isZero_pullback_tensor_pushforward_subscheme C Q M.obj
  have hSub1 : Subsingleton Γ(P, U₁) := by
    have hbij := Scheme.Modules.bijective_pullbackSectionsLE_ι P U₁ ⊤ rfl
    have hSubTop : Subsingleton Γ((Scheme.Modules.pullback U₁.ι).obj P, ⊤) :=
      ⟨fun a b ↦ by
        have h0 := congrArg (fun η : (Scheme.Modules.pullback U₁.ι).obj P ⟶ _ ↦ η.app ⊤ a)
          (hZero1.eq_of_src (𝟙 _) 0)
        have h1 := congrArg (fun η : (Scheme.Modules.pullback U₁.ι).obj P ⟶ _ ↦ η.app ⊤ b)
          (hZero1.eq_of_src (𝟙 _) 0)
        simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app,
          ConcreteCategory.id_apply] at h0 h1
        exact h0.trans h1.symm⟩
    exact ⟨fun a b ↦ hbij.1 (Subsingleton.elim _ _)⟩
  -- Reduce vanishing on `⊤` to vanishing on `U₂`.
  have hstep1 : qQ.app ⊤ s = 0 ↔ qQ.app U₂ (M.obj.presheaf.map U₂.leTop.op s) = 0 := by
    constructor
    · intro h
      have hnat := qQ.mapPresheaf.naturality_apply U₂.leTop.op s
      simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
      rw [hnat, h, map_zero]
    · intro h2
      apply mayerVietorisSectionsRestrictionLinear_injective P U₁ U₂ hcov
      rw [map_zero, mayerVietorisSectionsRestrictionLinear_apply]
      ext
      · exact Subsingleton.elim _ _
      · have hnat := qQ.mapPresheaf.naturality_apply U₂.leTop.op s
        simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
        exact hnat.symm.trans h2
  -- Trivialize `M` on `U₂`: `e₂ : U₂^* M ≅ 𝒪_{U₂}`.
  let e₂ : (Scheme.Modules.pullback U₂.ι).obj M.obj ≅ 𝟙_ U₂.toScheme.Modules :=
    ((Scheme.Modules.restrictFunctorIsoPullback U₂.ι).app M.obj).symm ≪≫
      Scheme.Modules.restrictIsoFreeOfOverIsoFree M.obj U₂ t₂.symm ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit U₂.toScheme.ringCatSheaf
  let s₂ : Γ(M.obj, U₂) := M.obj.presheaf.map U₂.leTop.op s
  let u : 𝟙_ C.toScheme.Modules ⟶
      (Scheme.Modules.pushforward Q.ker.subschemeι).obj (𝟙_ Q.ker.subscheme.Modules) :=
    SheafOfModules.unitToPushforwardObjUnit Q.ker.subschemeι.toRingCatSheafHom
  -- Compare `qQ` restricted to `U₂` with `u` restricted to `U₂` via `e₂`.
  have hbijP2 := Scheme.Modules.bijective_pullbackSectionsLE_ι P U₂ ⊤ rfl
  have hbijO2 := Scheme.Modules.bijective_pullbackSectionsLE_ι (𝟙_ C.toScheme.Modules) U₂ ⊤ rfl
  have hbijZ2 := Scheme.Modules.bijective_pullbackSectionsLE_ι
    ((Scheme.Modules.pushforward Q.ker.subschemeι).obj (𝟙_ Q.ker.subscheme.Modules)) U₂ ⊤ rfl
  let tTop : Γ((Scheme.Modules.pullback U₂.ι).obj M.obj, ⊤) :=
    U₂.ι.pullbackSectionsLE M.obj U₂ ⊤ (by simp) s₂
  let rTop : Γ(𝟙_ U₂.toScheme.Modules, ⊤) := e₂.hom.app ⊤ tTop
  obtain ⟨rU2, hrU2⟩ := hbijO2.2 ((Scheme.Modules.pullbackObjUnitIso U₂.ι).inv.app ⊤ rTop)
  let rU2' : Γ(C.toScheme, U₂) := rU2
  let rTop' : Γ(U₂.toScheme, ⊤) := rTop
  -- Key commutative square on `U₂`: `(pullback U₂.ι).map qQ` corresponds under `e₂` to
  -- `(pullback U₂.ι).map u`.
  let Z := (Scheme.Modules.pushforward Q.ker.subschemeι).obj (𝟙_ Q.ker.subscheme.Modules)
  let isoTarget : (Scheme.Modules.pullback U₂.ι).obj P ≅
      (Scheme.Modules.pullback U₂.ι).obj Z :=
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₂.ι) M.obj Z) ≪≫
      (e₂ ⊗ᵢ Iso.refl _) ≪≫ λ_ _
  have hcommU2 : ((Scheme.Modules.pullback U₂.ι).map qQ) ≫ isoTarget.hom =
      e₂.hom ≫ (Scheme.Modules.pullbackObjUnitIso U₂.ι).inv ≫
        (Scheme.Modules.pullback U₂.ι).map u := by
    have hnatδ := Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback U₂.ι) (𝟙 M.obj) u
    have hρ := Functor.OplaxMonoidal.right_unitality (Scheme.Modules.pullback U₂.ι) M.obj
    rw [Scheme.Modules.pullback_η] at hρ
    have hρ' : (Scheme.Modules.pullback U₂.ι).map (ρ_ M.obj).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₂.ι) M.obj (𝟙_ C.toScheme.Modules) ≫
        ((Scheme.Modules.pullback U₂.ι).obj M.obj ◁ (Scheme.Modules.pullbackObjUnitIso U₂.ι).hom) =
        (ρ_ ((Scheme.Modules.pullback U₂.ι).obj M.obj)).inv := hρ.symm
    dsimp only [qQ, isoTarget]
    simp only [Functor.map_comp, Iso.trans_hom, asIso_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, Category.assoc]
    have hnatδ' : (Scheme.Modules.pullback U₂.ι).map (M.obj ◁ u) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₂.ι) M.obj Z =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₂.ι) M.obj (𝟙_ C.toScheme.Modules) ≫
          ((Scheme.Modules.pullback U₂.ι).obj M.obj ◁ (Scheme.Modules.pullback U₂.ι).map u) := by
      simpa only [id_tensorHom, CategoryTheory.Functor.map_id] using hnatδ.symm
    rw [← Category.assoc ((Scheme.Modules.pullback U₂.ι).map (M.obj ◁ u)), hnatδ']
    simp only [Category.assoc]
    have hstepA : (Scheme.Modules.pullback U₂.ι).map (ρ_ M.obj).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback U₂.ι) M.obj (𝟙_ C.toScheme.Modules) =
        (ρ_ _).inv ≫ ((Scheme.Modules.pullback U₂.ι).obj M.obj ◁
          (Scheme.Modules.pullbackObjUnitIso U₂.ι).inv) := by
      rw [← cancel_mono ((Scheme.Modules.pullback U₂.ι).obj M.obj ◁
        (Scheme.Modules.pullbackObjUnitIso U₂.ι).hom), Category.assoc, Category.assoc,
        ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.comp_id]
      exact hρ'
    rw [← Category.assoc ((Scheme.Modules.pullback U₂.ι).map (ρ_ M.obj).inv), hstepA]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc]
    have hnatE : ((Scheme.Modules.pullback U₂.ι).obj M.obj ◁
          ((Scheme.Modules.pullbackObjUnitIso U₂.ι).inv ≫ (Scheme.Modules.pullback U₂.ι).map u)) ≫
        (e₂.hom ▷ (Scheme.Modules.pullback U₂.ι).obj Z) =
        (e₂.hom ▷ 𝟙_ U₂.toScheme.Modules) ≫
          (𝟙_ U₂.toScheme.Modules ◁
            ((Scheme.Modules.pullbackObjUnitIso U₂.ι).inv ≫
              (Scheme.Modules.pullback U₂.ι).map u)) := by
      rw [whisker_exchange]
    rw [← Category.assoc _ (e₂.hom ▷ _), hnatE, Category.assoc,
      leftUnitor_naturality, ← Category.assoc (ρ_ _).inv, ← rightUnitor_inv_naturality,
      Category.assoc, unitors_equal, Iso.inv_hom_id_assoc]
  -- Now compare vanishing of `qQ.app U₂ s₂` with `Q.app U₂ rU2' = 0`.
  have hstep2 : qQ.app U₂ s₂ = 0 ↔ Q.app U₂ rU2' = 0 := by
    have h1 : qQ.app U₂ s₂ = 0 ↔ ((Scheme.Modules.pullback U₂.ι).map qQ).app ⊤ tTop = 0 := by
      rw [Scheme.Hom.pullbackSectionsLE_naturality]
      exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ hbijP2.1 (by rw [h, map_zero])⟩
    have h2 : ((Scheme.Modules.pullback U₂.ι).map qQ).app ⊤ tTop = 0 ↔
        (isoTarget.hom.app ⊤) (((Scheme.Modules.pullback U₂.ι).map qQ).app ⊤ tTop) = 0 := by
      have hinj := (ConcreteCategory.bijective_of_isIso (isoTarget.hom.app ⊤)).1
      exact (map_eq_zero_iff _ hinj).symm
    have h3 : (isoTarget.hom.app ⊤) (((Scheme.Modules.pullback U₂.ι).map qQ).app ⊤ tTop) =
        U₂.ι.pullbackSectionsLE Z U₂ ⊤ (by simp) (u.app U₂ rU2) := by
      have hc := congrArg (fun η : (Scheme.Modules.pullback U₂.ι).obj M.obj ⟶ _ ↦ η.app ⊤ tTop)
        hcommU2
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hc
      rw [hc]
      change ((Scheme.Modules.pullback U₂.ι).map u).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso U₂.ι).inv.app ⊤ rTop) = _
      rw [← hrU2, Scheme.Hom.pullbackSectionsLE_naturality]
    have h4 : U₂.ι.pullbackSectionsLE Z U₂ ⊤ (by simp) (u.app U₂ rU2) = 0 ↔ u.app U₂ rU2 = 0 :=
      ⟨fun h ↦ hbijZ2.1 (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
    have h5 : u.app U₂ rU2 = 0 ↔ Q.app U₂ rU2' = 0 :=
      (Q.ker.subschemeι_app_eq_zero_iff (U := U₂) (s := rU2')).trans
        (Scheme.Hom.mem_ker_sections_iff Q (U := U₂) (s := rU2'))
    exact h1.trans (h2.trans (by rw [h3]; exact h4.trans h5))
  -- Finally compare `Q.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) s = 0` with `Q.app U₂ rU2' = 0`.
  have hQsub : Set.range Q.base ⊆ Set.range U₂.ι.base := by
    rw [show Set.range U₂.ι.base = U₂.carrier from
      congrArg TopologicalSpace.Opens.carrier U₂.opensRange_ι]
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst hz
    exact hx₂
  let Q₂ : Spec (.of k) ⟶ U₂.toScheme := IsOpenImmersion.lift U₂.ι Q hQsub
  have hQ₂ : Q₂ ≫ U₂.ι = Q := IsOpenImmersion.lift_fac U₂.ι Q hQsub
  have hQpre : Q ⁻¹ᵁ U₂ = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext z
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    have hmem : Q z ∈ Set.range U₂.ι.base := hQsub ⟨z, rfl⟩
    rwa [show Set.range U₂.ι.base = U₂.carrier from
      congrArg TopologicalSpace.Opens.carrier U₂.opensRange_ι] at hmem
  have hstep3 : Q.pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top Q).ge s = 0 ↔
      Q.app U₂ rU2' = 0 := by
    have h0 : Q.pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top Q).ge s =
        Q.pullbackSectionsLE M.obj U₂ ⊤ (le_of_eq hQpre.symm) s₂ :=
      (Q.pullbackSectionsLE_map M.obj ⊤ ⊤ (Scheme.Hom.preimage_top Q).ge U₂.leTop
        (le_of_eq hQpre.symm) s).symm
    have h1 : Q.pullbackSectionsLE M.obj U₂ ⊤ (le_of_eq hQpre.symm) s₂ = 0 ↔
        Q₂.pullbackSectionsLE ((Scheme.Modules.pullback U₂.ι).obj M.obj) ⊤ ⊤
          (Scheme.Hom.preimage_top Q₂).ge tTop = 0 := by
      have hc := Scheme.Hom.pullbackSectionsLE_comp U₂.ι M.obj U₂ Q₂ ⊤ U₂.ι_preimage_self.ge
        (W := ⊤) (Scheme.Hom.preimage_top Q₂).ge s₂
      have hcg := Scheme.Hom.pullbackSectionsLE_congr (g := Q₂ ≫ U₂.ι) (g' := Q) M.obj U₂ ⊤
        (by rw [hQ₂]; exact le_of_eq hQpre.symm) hQ₂ s₂
      have hinj1 := (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackCongr hQ₂).hom.app M.obj).app ⊤)).1
      have hinj2 := (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullbackComp Q₂ U₂.ι).inv.app M.obj).app ⊤)).1
      rw [← hcg, map_eq_zero_iff _ hinj1, ← map_eq_zero_iff _ hinj2, hc]
    have h2 : Q₂.pullbackSectionsLE ((Scheme.Modules.pullback U₂.ι).obj M.obj) ⊤ ⊤
          (Scheme.Hom.preimage_top Q₂).ge tTop = 0 ↔
        Q₂.pullbackSectionsLE (𝟙_ U₂.toScheme.Modules) ⊤ ⊤
          (Scheme.Hom.preimage_top Q₂).ge rTop = 0 := by
      have hnat := Q₂.pullbackSectionsLE_naturality ((Scheme.Modules.pullback U₂.ι).obj M.obj)
        ⊤ ⊤ (Scheme.Hom.preimage_top Q₂).ge e₂.hom tTop
      have hinj := (ConcreteCategory.bijective_of_isIso
        (((Scheme.Modules.pullback Q₂).map e₂.hom).app ⊤)).1
      rw [← map_eq_zero_iff _ hinj, hnat]
    have h3 : Q₂.pullbackSectionsLE (𝟙_ U₂.toScheme.Modules) ⊤ ⊤
          (Scheme.Hom.preimage_top Q₂).ge rTop = 0 ↔
        Q₂.appLE ⊤ ⊤ (Scheme.Hom.preimage_top Q₂).ge rTop' = 0 := by
      have hε := Q₂.pullbackObjUnitIso_hom_app_pullbackSections_ε ⊤ rTop'
      simp only [Scheme.Modules.sectionsFunctor_ε] at hε
      have hnat := ((Scheme.Modules.pullbackObjUnitIso Q₂).hom).mapPresheaf.naturality_apply
        (homOfLE (Scheme.Hom.preimage_top Q₂).ge).op
        (Q₂.pullbackSections (𝟙_ U₂.toScheme.Modules) ⊤ rTop)
      simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
      have hval : ((Scheme.Modules.pullbackObjUnitIso Q₂).hom.app ⊤)
            (Q₂.pullbackSectionsLE (𝟙_ U₂.toScheme.Modules) ⊤ ⊤
              (Scheme.Hom.preimage_top Q₂).ge rTop) =
          Q₂.appLE ⊤ ⊤ (Scheme.Hom.preimage_top Q₂).ge rTop' := by
        rw [Scheme.Hom.pullbackSectionsLE_apply, hnat]
        exact congrArg ((Spec (.of k)).presheaf.map
          (homOfLE (Scheme.Hom.preimage_top Q₂).ge).op) hε
      have hinj := (ConcreteCategory.bijective_of_isIso
        ((Scheme.Modules.pullbackObjUnitIso Q₂).hom.app ⊤)).1
      rw [← map_eq_zero_iff _ hinj]
      exact (congrArg (· = 0) hval).to_iff
    have h4 : Q₂.appLE ⊤ ⊤ (Scheme.Hom.preimage_top Q₂).ge rTop' = 0 ↔ Q.app U₂ rU2' = 0 := by
      have hεU := U₂.ι.pullbackObjUnitIso_hom_app_pullbackSections_ε U₂ rU2'
      simp only [Scheme.Modules.sectionsFunctor_ε] at hεU
      have hrTopEq : rTop' = U₂.ι.appLE U₂ ⊤ U₂.ι_preimage_self.ge rU2' := by
        have hinv := congrArg ((Scheme.Modules.pullbackObjUnitIso U₂.ι).hom.app ⊤) hrU2
        have hcancel : ((Scheme.Modules.pullbackObjUnitIso U₂.ι).hom.app ⊤)
            (((Scheme.Modules.pullbackObjUnitIso U₂.ι).inv.app ⊤) rTop) = rTop := by
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
        rw [hcancel] at hinv
        have hnat := ((Scheme.Modules.pullbackObjUnitIso U₂.ι).hom).mapPresheaf.naturality_apply
          (homOfLE U₂.ι_preimage_self.ge).op
          (U₂.ι.pullbackSections (𝟙_ C.toScheme.Modules) U₂ rU2)
        simp only [Scheme.Modules.mapPresheaf_app, unop_op] at hnat
        change rTop = _
        rw [← hinv, Scheme.Hom.pullbackSectionsLE_apply, hnat]
        exact congrArg ((U₂.toScheme).presheaf.map (homOfLE U₂.ι_preimage_self.ge).op) hεU
      rw [hrTopEq, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have hcompQ : ∀ (f : Spec (.of k) ⟶ C.toScheme) (_ : f = Q) (h : ⊤ ≤ f ⁻¹ᵁ U₂),
          f.appLE U₂ ⊤ h = Q.appLE U₂ ⊤ (le_of_eq hQpre.symm) := by
        rintro _ rfl _
        rfl
      rw [hcompQ (Q₂ ≫ U₂.ι) hQ₂]
      change (Spec (.of k)).presheaf.map (homOfLE (le_of_eq hQpre.symm)).op (Q.app U₂ rU2') = 0 ↔ _
      have heq : homOfLE (le_of_eq hQpre.symm) = eqToHom hQpre.symm := Subsingleton.elim _ _
      rw [heq]
      have hinj := (ConcreteCategory.bijective_of_isIso
        ((Spec (.of k)).presheaf.map (eqToHom hQpre.symm).op)).1
      exact map_eq_zero_iff _ hinj
    rw [h0]
    exact h1.trans (h2.trans (h3.trans h4))
  exact hstep1.trans (hstep2.trans hstep3.symm)

/-- Single-point kernel morphism `ι : M(-Q) ⟶ M` on `C` with exact section kernel and
bijectivity on fibers away from `Q`. -/
private lemma exists_singlePoint_kernel_hom (C : RegularProperCurveCat k)
    (M : InvertibleSheaf C.toScheme)
    (Q : Spec (.of k) ⟶ C.toScheme)
    (hQ : Q ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    ∃ ι : (twistNegPoint C M Q hQ).obj ⟶ M.obj,
      Function.Injective (ι.app ⊤) ∧
      (∀ s : Γ(M.obj, ⊤),
        (∃ t, ι.app ⊤ t = s) ↔
          Q.pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top Q).ge s = 0) ∧
      (∀ (P : Spec (.of k) ⟶ C.toScheme),
        P (IsLocalRing.closedPoint k) ≠ Q (IsLocalRing.closedPoint k) →
        Function.Injective (((Scheme.Modules.pullback P).map ι).app ⊤)) := by
  have := smoothOfRelativeDimension_regularProperCurve C
  have _ : IsClosedImmersion Q := Scheme.Hom.isClosedImmersion_of_comp_eq_id Q hQ
  let hI := (Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension Q
    hQ).isEffectiveCartier
  let Mf : FiniteLocallyFreeSheaf C.toScheme := (InvertibleSheaf.toFiniteLocallyFree _).obj M
  have _ : M.obj.IsLocallyFree := Mf.property.1
  have _ : M.obj.IsFinitePresentation := Mf.property.2
  have _ : M.obj.IsFiniteType := SheafOfModules.instIsFiniteTypeOfIsFinitePresentation M.obj
  let S₀ := (ShortComplex.mk _ _ Q.ker.sheafι_toPushforwardSubscheme).map (tensorLeft M.obj)
  have hS₀ : S₀.ShortExact := Q.ker.shortExact_tensor_toPushforwardSubscheme M.obj
  let e1 : (twistNegPoint C M Q hQ).obj ≅ S₀.X₁ :=
    InvertibleSheaf.tensorProductObjIso M hI.toInvertibleSheaf ≪≫
      (Iso.refl M.obj ⊗ᵢ eqToIso hI.toInvertibleSheaf_obj)
  let e2 : S₀.X₂ ≅ M.obj := ρ_ M.obj
  let ι : (twistNegPoint C M Q hQ).obj ⟶ M.obj := e1.hom ≫ S₀.f ≫ e2.hom
  have _ : Mono S₀.f := hS₀.mono_f
  have _ : Mono ι := mono_comp _ _
  refine ⟨ι, sections_injective ι, ?_, ?_⟩
  · intro s
    let qQ : M.obj ⟶ S₀.X₃ := e2.inv ≫ S₀.g
    have hex := exact_sections hS₀ (e2.inv.app ⊤ s)
    have hiff1 : (∃ t, ι.app ⊤ t = s) ↔ qQ.app ⊤ s = 0 := by
      constructor
      · rintro ⟨t, rfl⟩
        have he2 : e2.inv.app ⊤ (ι.app ⊤ t) = S₀.f.app ⊤ (e1.hom.app ⊤ t) := by
          change e2.inv.app ⊤ (e2.hom.app ⊤ (S₀.f.app ⊤ (e1.hom.app ⊤ t))) = _
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
        change S₀.g.app ⊤ (e2.inv.app ⊤ (ι.app ⊤ t)) = 0
        exact hex.mpr ⟨e1.hom.app ⊤ t, he2.symm⟩
      · intro hq
        obtain ⟨u, hu⟩ := hex.mp hq
        refine ⟨e1.inv.app ⊤ u, ?_⟩
        have he1 : e1.hom.app ⊤ (e1.inv.app ⊤ u) = u := by
          rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
            Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
        change e2.hom.app ⊤ (S₀.f.app ⊤ (e1.hom.app ⊤ (e1.inv.app ⊤ u))) = s
        rw [he1, hu, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    exact hiff1.trans (singlePoint_quot_eq_zero_iff C M Q s)
  · intro P hPQ
    let U₁ : C.toScheme.Opens :=
      ⟨({Q (IsLocalRing.closedPoint k)} : Set C.toScheme)ᶜ,
        (isClosed_singleton_kPoint C Q).isOpen_compl⟩
    have hPsub : Set.range P.base ⊆ Set.range U₁.ι.base := by
      rw [show Set.range U₁.ι.base = U₁.carrier from
        congrArg TopologicalSpace.Opens.carrier U₁.opensRange_ι]
      rintro _ ⟨z, rfl⟩
      have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
      subst hz
      exact hPQ
    let P₁ : Spec (.of k) ⟶ U₁.toScheme := IsOpenImmersion.lift U₁.ι P hPsub
    have hP₁ : P₁ ≫ U₁.ι = P := IsOpenImmersion.lift_fac U₁.ι P hPsub
    have _ : S₀.X₁.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent C.toScheme.ringCatSheaf).prop_of_iso e1
        (show (twistNegPoint C M Q hQ).obj.IsQuasicoherent from inferInstance)
    have _ : S₀.X₂.IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent C.toScheme.ringCatSheaf).prop_of_iso e2.symm
        (show M.obj.IsQuasicoherent from inferInstance)
    have hSE1 : (S₀.map (Scheme.Modules.pullback U₁.ι)).ShortExact :=
      U₁.ι.shortExact_map_pullback_of_flat S₀ hS₀
    have hZero3 : IsZero ((S₀.map (Scheme.Modules.pullback U₁.ι)).X₃) :=
      isZero_pullback_tensor_pushforward_subscheme C Q M.obj
    have hg0 : (S₀.map (Scheme.Modules.pullback U₁.ι)).g = 0 := hZero3.eq_of_tgt _ _
    have hisoF : IsIso ((Scheme.Modules.pullback U₁.ι).map S₀.f) := by
      have hker := hSE1.fIsKernel
      have hzeroId : 𝟙 (S₀.map (Scheme.Modules.pullback U₁.ι)).X₂ ≫
          (S₀.map (Scheme.Modules.pullback U₁.ι)).g = 0 := by
        rw [hg0, comp_zero]
      let l : (S₀.map (Scheme.Modules.pullback U₁.ι)).X₂ ⟶
          (S₀.map (Scheme.Modules.pullback U₁.ι)).X₁ :=
        (KernelFork.IsLimit.lift' hker (𝟙 _) hzeroId).1
      have hlf : l ≫ (Scheme.Modules.pullback U₁.ι).map S₀.f = 𝟙 _ :=
        (KernelFork.IsLimit.lift' hker (𝟙 _) hzeroId).2
      have hfl : (Scheme.Modules.pullback U₁.ι).map S₀.f ≫ l = 𝟙 _ := by
        have _ : Mono ((Scheme.Modules.pullback U₁.ι).map S₀.f) := hSE1.mono_f
        rw [← cancel_mono ((Scheme.Modules.pullback U₁.ι).map S₀.f), Category.assoc, hlf]
        simp
      exact ⟨⟨l, hfl, hlf⟩⟩
    have hisoU₁ : IsIso ((Scheme.Modules.pullback U₁.ι).map ι) := by
      dsimp only [ι]
      simp only [Functor.map_comp]
      infer_instance
    have hisoP : IsIso ((Scheme.Modules.pullback P).map ι) := by
      have hnat := ((Scheme.Modules.pullbackCongr hP₁).symm ≪≫
        (Scheme.Modules.pullbackComp P₁ U₁.ι).symm).hom.naturality ι
      have hcomp : (Scheme.Modules.pullback P).map ι =
          ((Scheme.Modules.pullbackCongr hP₁).inv.app _) ≫
            ((Scheme.Modules.pullbackComp P₁ U₁.ι).inv.app _) ≫
            (Scheme.Modules.pullback P₁).map ((Scheme.Modules.pullback U₁.ι).map ι) ≫
            ((Scheme.Modules.pullbackComp P₁ U₁.ι).hom.app _) ≫
            ((Scheme.Modules.pullbackCongr hP₁).hom.app _) := by
        simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_map,
          Category.assoc] at hnat
        calc
          (Scheme.Modules.pullback P).map ι
            = (Scheme.Modules.pullback P).map ι ≫
                ((Scheme.Modules.pullbackCongr hP₁).inv.app M.obj ≫
                  (Scheme.Modules.pullbackComp P₁ U₁.ι).inv.app M.obj) ≫
                ((Scheme.Modules.pullbackComp P₁ U₁.ι).hom.app M.obj ≫
                  (Scheme.Modules.pullbackCongr hP₁).hom.app M.obj) := by
                simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
                  Category.comp_id]
          _ = ((Scheme.Modules.pullback P).map ι ≫
                (Scheme.Modules.pullbackCongr hP₁).inv.app M.obj ≫
                (Scheme.Modules.pullbackComp P₁ U₁.ι).inv.app M.obj) ≫
                ((Scheme.Modules.pullbackComp P₁ U₁.ι).hom.app M.obj ≫
                  (Scheme.Modules.pullbackCongr hP₁).hom.app M.obj) := by
                simp only [Category.assoc]
          _ = _ := by rw [hnat]; simp only [Category.assoc]
      rw [hcomp]
      infer_instance
    exact (ConcreteCategory.bijective_of_isIso (((Scheme.Modules.pullback P).map ι).app ⊤)).1

/-- Multi-point kernel morphism `j : M(-∑ R_i) ⟶ M` for pairwise distinct `k`-points `R`. -/
private lemma exists_multiPoint_kernel_hom (C : RegularProperCurveCat k)
    (M : InvertibleSheaf C.toScheme) :
    ∀ {f : ℕ} (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
      (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
      (_ : Function.Injective (fun i : Fin f ↦ R i (IsLocalRing.closedPoint k))),
      ∃ j : (twistNegPoints C M R hR).obj ⟶ M.obj,
        Function.Injective (j.app ⊤) ∧
        (∀ s : Γ(M.obj, ⊤), (∃ t, j.app ⊤ t = s) ↔
          ∀ i : Fin f,
            (R i).pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top (R i)).ge s = 0) ∧
        (∀ (P : Spec (.of k) ⟶ C.toScheme),
          (∀ i : Fin f, P (IsLocalRing.closedPoint k) ≠ R i (IsLocalRing.closedPoint k)) →
          Function.Injective (((Scheme.Modules.pullback P).map j).app ⊤))
  | 0, R, hR, _ => by
      rw [twistNegPoints_zero]
      exact ⟨𝟙 M.obj, Function.injective_id, fun s ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ ⟨s, rfl⟩⟩,
        fun P _ ↦ by rw [CategoryTheory.Functor.map_id]; exact Function.injective_id⟩
  | f + 1, R, hR, hInj => by
      rw [twistNegPoints_succ]
      let R' : Fin f → (Spec (.of k) ⟶ C.toScheme) := fun i ↦ R i.castSucc
      have hR' : ∀ i, R' i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) :=
        fun i ↦ hR i.castSucc
      have hInj' : Function.Injective (fun i : Fin f ↦ R' i (IsLocalRing.closedPoint k)) :=
        fun a b hab ↦ Fin.castSucc_injective f (hInj hab)
      obtain ⟨j', hj'inj, hj'ker, hj'fib⟩ := exists_multiPoint_kernel_hom C M R' hR' hInj'
      let M' := twistNegPoints C M R' hR'
      obtain ⟨ι, hιinj, hιker, hιfib⟩ :=
        exists_singlePoint_kernel_hom C M' (R (Fin.last f)) (hR (Fin.last f))
      refine ⟨ι ≫ j', ?_, ?_, ?_⟩
      · rw [Scheme.Modules.Hom.comp_app]
        exact hj'inj.comp hιinj
      · intro s
        have hlastNe : ∀ i : Fin f,
            R (Fin.last f) (IsLocalRing.closedPoint k) ≠ R' i (IsLocalRing.closedPoint k) :=
          fun i h ↦ Fin.castSucc_ne_last i (hInj h.symm)
        have hfibLast := hj'fib (R (Fin.last f)) hlastNe
        constructor
        · rintro ⟨t, rfl⟩ i
          refine Fin.lastCases ?_ ?_ i
          · rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
              ← (R (Fin.last f)).pullbackSectionsLE_naturality M'.obj ⊤ ⊤
                (Scheme.Hom.preimage_top (R (Fin.last f))).ge j' (ι.app ⊤ t)]
            have h0 : (R (Fin.last f)).pullbackSectionsLE M'.obj ⊤ ⊤
                (Scheme.Hom.preimage_top (R (Fin.last f))).ge (ι.app ⊤ t) = 0 :=
              (hιker (ι.app ⊤ t)).mp ⟨t, rfl⟩
            rw [h0, map_zero]
          · intro a
            exact (hj'ker (j'.app ⊤ (ι.app ⊤ t))).mp ⟨ι.app ⊤ t, rfl⟩ a
        · intro hs
          obtain ⟨t', ht'⟩ := (hj'ker s).mpr (fun a ↦ hs a.castSucc)
          have hlast0 : (R (Fin.last f)).pullbackSectionsLE M'.obj ⊤ ⊤
              (Scheme.Hom.preimage_top (R (Fin.last f))).ge t' = 0 := by
            apply hfibLast
            rw [map_zero, (R (Fin.last f)).pullbackSectionsLE_naturality, ht']
            exact hs (Fin.last f)
          obtain ⟨t, ht⟩ := (hιker t').mpr hlast0
          exact ⟨t, by rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ht, ht']⟩
      · intro P hP
        rw [Functor.map_comp, Scheme.Modules.Hom.comp_app]
        exact (hj'fib P (fun i ↦ hP i.castSucc)).comp (hιfib P (hP (Fin.last f)))

omit [IsAlgClosed k] in
/-- The `k`-linear multi-point evaluation map
`H⁰(C, M) →ₗ[k] ∀ i : Fin f, Γ(R_i^* M, ⊤)` on a regular proper curve `C`. -/
def multiPointEvalLinear (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    {f : ℕ} (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    Cohomology M.obj 0 →ₗ[k]
      (∀ i : Fin f, Γ((Scheme.Modules.pullback (R i)).obj M.obj, ⊤)) where
  toFun x i :=
    (R i).pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top (R i)).ge
      (cohomologyZeroBaseLinearEquiv k C.toScheme M.obj x)
  map_add' x y := by
    ext i
    simp only [map_add, Pi.add_apply]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply]
    let s := cohomologyZeroBaseLinearEquiv k C.toScheme M.obj x
    have hlin : cohomologyZeroBaseLinearEquiv k C.toScheme M.obj (c • x) =
        baseRingToGlobalSections k C.toScheme c • s := by
      rw [LinearEquiv.map_smul]
      exact base_smul_globalSections k C.toScheme M.obj c s
    rw [hlin, map_smulₛₗ]
    have hc : (R i).appLE ⊤ ⊤ (Scheme.Hom.preimage_top (R i)).ge
          (baseRingToGlobalSections k C.toScheme c) =
        baseRingToGlobalSections k (Spec (.of k)) c := by
      have hspec : (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
        rw [specOverSpec_over, Algebra.algebraMap_self]
        exact Spec.map_id _
      have hL : baseRingToGlobalSections k C.toScheme c =
          (C.toScheme ↘ Spec (.of k)).appLE ⊤ ⊤
            (Scheme.Hom.preimage_top (C.toScheme ↘ Spec (.of k))).ge
            ((Scheme.ΓSpecIso (.of k)).inv c) := by
        have h := ConcreteCategory.congr_hom
          ((Scheme.baseRingToStructurePresheaf_app_top k C.toScheme).symm.trans
            (Scheme.baseRingToStructurePresheaf_app_eq_appLE k C.toScheme ⊤)) c
        simpa using h
      have hR' : baseRingToGlobalSections k (Spec (.of k)) c =
          (Spec (.of k) ↘ Spec (.of k)).appLE ⊤ ⊤
            (Scheme.Hom.preimage_top (Spec (.of k) ↘ Spec (.of k))).ge
            ((Scheme.ΓSpecIso (.of k)).inv c) := by
        have h := ConcreteCategory.congr_hom
          ((Scheme.baseRingToStructurePresheaf_app_top k (Spec (.of k))).symm.trans
            (Scheme.baseRingToStructurePresheaf_app_eq_appLE k (Spec (.of k)) ⊤)) c
        simpa using h
      rw [hL, hR', ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
      have hcomp : ∀ (f : Spec (.of k) ⟶ Spec (.of k)) (_ : f = Spec (.of k) ↘ Spec (.of k))
          (h : ⊤ ≤ f ⁻¹ᵁ ⊤),
          f.appLE ⊤ ⊤ h =
            (Spec (.of k) ↘ Spec (.of k)).appLE ⊤ ⊤
              (Scheme.Hom.preimage_top (Spec (.of k) ↘ Spec (.of k))).ge := by
        rintro _ rfl _
        rfl
      rw [hcomp _ ((hR i).trans hspec.symm)]
    rw [hc]
    exact (base_smul_globalSections k (Spec (.of k))
      ((Scheme.Modules.pullback (R i)).obj M.obj) c _).symm

omit [IsAlgClosed k] in
/-- Applying `multiPointEvalLinear` to `x : H⁰(C, M)` at index `i` pulls back the corresponding
global section of `M` along `R i`. -/
lemma multiPointEvalLinear_apply (C : RegularProperCurveCat k) (M : InvertibleSheaf C.toScheme)
    {f : ℕ} (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (x : Cohomology M.obj 0) (i : Fin f) :
    multiPointEvalLinear C M R hR x i =
      (R i).pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top (R i)).ge
        (cohomologyZeroBaseLinearEquiv k C.toScheme M.obj x) := by rfl

/-- For pairwise distinct `k`-points `R`, the kernel of `multiPointEvalLinear` is `k`-linearly
equivalent to `H⁰(C, M(-∑ R_i))`. -/
theorem nonempty_linearEquiv_ker_multiPointEval (C : RegularProperCurveCat k)
    (M : InvertibleSheaf C.toScheme) {f : ℕ} (R : Fin f → (Spec (.of k) ⟶ C.toScheme))
    (hR : ∀ i, R i ≫ (C.toScheme ↘ Spec (.of k)) = 𝟙 (Spec (.of k)))
    (hInj : Function.Injective (fun i : Fin f ↦ R i (IsLocalRing.closedPoint k))) :
    Nonempty (LinearMap.ker (multiPointEvalLinear C M R hR) ≃ₗ[k]
      Cohomology (twistNegPoints C M R hR).obj 0) := by
  obtain ⟨j, hjInj, hjKer, -⟩ := exists_multiPoint_kernel_hom C M R hR hInj
  let φ : Cohomology (twistNegPoints C M R hR).obj 0 →ₗ[k]
      LinearMap.ker (multiPointEvalLinear C M R hR) :=
    { toFun := fun x ↦ ⟨cohomologyMapBaseLinear k C.toScheme j 0 x, by
        rw [LinearMap.mem_ker]
        ext i
        dsimp only [multiPointEvalLinear, LinearMap.coe_mk, AddHom.coe_mk]
        rw [cohomologyZeroBaseLinearEquiv_naturality]
        exact (hjKer _).mp ⟨_, rfl⟩ i⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x y)
      map_smul' := fun c x ↦ Subtype.ext (_root_.map_smul _ c x) }
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have h1 := congrArg (fun z ↦ cohomologyZeroBaseLinearEquiv k C.toScheme M.obj z.1) hxy
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at h1
      rw [cohomologyZeroBaseLinearEquiv_naturality, cohomologyZeroBaseLinearEquiv_naturality] at h1
      exact (cohomologyZeroBaseLinearEquiv k C.toScheme _).injective (hjInj h1)
    · rintro ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hx
      have hs : ∀ i : Fin f,
          (R i).pullbackSectionsLE M.obj ⊤ ⊤ (Scheme.Hom.preimage_top (R i)).ge
            (cohomologyZeroBaseLinearEquiv k C.toScheme M.obj x) = 0 :=
        fun i ↦ congrFun hx i
      obtain ⟨t, ht⟩ := (hjKer (cohomologyZeroBaseLinearEquiv k C.toScheme M.obj x)).mpr hs
      refine ⟨(cohomologyZeroBaseLinearEquiv k C.toScheme _).symm t, Subtype.ext ?_⟩
      apply (cohomologyZeroBaseLinearEquiv k C.toScheme M.obj).injective
      dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [cohomologyZeroBaseLinearEquiv_naturality, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(LinearEquiv.ofBijective φ hbij).symm⟩

end AlgebraicGeometry.BrillNoetherModuli.CurveEvalKernel

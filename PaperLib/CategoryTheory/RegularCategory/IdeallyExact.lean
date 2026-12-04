module

public import PaperLib.CategoryTheory.RegularCategory.EffectiveDescent
public import PaperLib.CategoryTheory.RegularCategory.SemiLocalization

/-!
# Gran--Lack Effective Descent and Ideally Exact Categories

This module establishes the Gran--Lack Effective Descent Theorem for semi-localizations of
Barr-exact, Bourn-protomodular categories and develops Janelidze's ideally exact categories together
with their semi-abelian and semi-localization properties:

1. Inheritance of Borceux--Bourn homologicality (`CategoryTheory.IsHomological`) by any
   semi-localization `i : D ⥤ C` of a homological category `C`
   (`CategoryTheory.IsSemiLocalization.isHomological`).
2. The Gran--Lack Effective Descent Theorem
   (`CategoryTheory.IsSemiLocalization.isEffectiveDescent_iff_isRegularEpi`), showing via
   Bourn-protomodular reflection of kernel pairs along slice pullbacks and functorial preservation
   of internal equivalence relations that in any semi-localization of a Barr-exact,
   Bourn-protomodular category, effective descent morphisms coincide with regular epimorphisms.
3. Janelidze's ideally exact categories (`CategoryTheory.IsIdeallyExact`) — Barr-exact,
   Bourn-protomodular categories with finite coproducts in which every morphism from an initial
   object to a terminal object is a regular epimorphism — along with their characterization over
   regular categories with finite coproducts (`CategoryTheory.isIdeallyExact_iff_of_limits`) and
   effective descent consequences.
4. Characterization of semi-abelian categories as pointed ideally exact categories
   (`CategoryTheory.IsSemiAbelian.isIdeallyExact`,
   `CategoryTheory.isSemiAbelian_iff_isIdeallyExact_and_hasZeroObject`), inheritance of regular
   epimorphy and effective descent for initial-to-terminal morphisms by semi-localizations of
   ideally exact categories, and `[Nontrivial]` positive and negative witnesses (`GrpCat.{0}`,
   `Type u`, and `Discrete Bool`).

## Main declarations
- `CategoryTheory.IsSemiLocalization.isHomological`: homologicality of any semi-localization of a
  homological category.
- `CategoryTheory.IsSemiLocalization.isEffectiveDescent_of_isRegularEpi`,
  `CategoryTheory.IsSemiLocalization.isEffectiveDescent_iff_isRegularEpi`: the Gran--Lack Effective
  Descent Theorem.
- `CategoryTheory.IsIdeallyExact`, `CategoryTheory.isIdeallyExact_iff`,
  `CategoryTheory.isIdeallyExact_iff_of_limits`: ideally exact categories and their characterization
  when regularity and finite coproducts are present.
- `CategoryTheory.IsIdeallyExact.isBarrExact`,
  `CategoryTheory.IsIdeallyExact.hasFiniteCoproducts`, `CategoryTheory.IsIdeallyExact.regular`,
  `CategoryTheory.IsIdeallyExact.hasFiniteLimits`,
  `CategoryTheory.IsIdeallyExact.isBournProtomodular`,
  `CategoryTheory.IsIdeallyExact.isRegularEpi_initial_to_terminal`,
  `CategoryTheory.IsIdeallyExact.isEffectiveDescent_of_isRegularEpi`,
  `CategoryTheory.IsIdeallyExact.isEffectiveDescent_iff_isRegularEpi`,
  `CategoryTheory.IsIdeallyExact.isEffectiveDescent_initial_to_terminal`: structural and descent
  properties of ideally exact categories.
- `CategoryTheory.IsSemiAbelian.isIdeallyExact`,
  `CategoryTheory.isSemiAbelian_iff_isIdeallyExact_and_hasZeroObject`,
  `CategoryTheory.exists_nontrivial_isIdeallyExact`, `CategoryTheory.not_isIdeallyExact_type`,
  `CategoryTheory.not_isIdeallyExact_discrete_bool`: semi-abelian comparison and positive/negative
  witnesses.
- `CategoryTheory.IsSemiLocalization.isRegularEpi_initial_to_terminal`,
  `CategoryTheory.IsSemiLocalization.isEffectiveDescent_initial_to_terminal`,
  `CategoryTheory.IsSemiLocalization.isRegularEpi_terminal_from_initial`,
  `CategoryTheory.IsSemiLocalization.isEffectiveDescent_terminal_from_initial`: regular epimorphy
  and effective descent of initial-to-terminal morphisms in semi-localizations of ideally exact
  categories.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

section SemiLocalizationHomological
universe v₁ v₂ u₁ u₂
variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

/-- Any semi-localization `D` of a homological category `C` is a homological category. -/
theorem IsSemiLocalization.isHomological {i : D ⥤ C} [Reflective i]
    (hSL : IsSemiLocalization i) (hC : IsHomological C) : IsHomological D := by
  have := hC.hasZeroObject
  have := hC.regular
  have : HasZeroObject D := Reflective.hasZeroObject i
  have : Regular D := hSL.regular
  exact IsHomological.mk' (Reflective.isBournProtomodular i hC.isBournProtomodular)

end SemiLocalizationHomological

section GranLackPullbackHelpers
universe v₁ u₁

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

private noncomputable abbrev pullbackRelFst {D : Type u₁} [Category.{v₁} D] [HasPullbacks D]
    {R X E B : D} (r₁ : R ⟶ X) (α : X ⟶ B) (p : E ⟶ B) :
    Limits.pullback (r₁ ≫ α) p ⟶ Limits.pullback α p :=
  Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₁)
    (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, Limits.pullback.condition])

private noncomputable abbrev pullbackRelSnd {D : Type u₁} [Category.{v₁} D] [HasPullbacks D]
    {R X E B : D} {r₁ r₂ : R ⟶ X} {α : X ⟶ B} (hr_α : r₁ ≫ α = r₂ ≫ α) (p : E ⟶ B) :
    Limits.pullback (r₁ ≫ α) p ⟶ Limits.pullback α p :=
  Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₂)
    (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, ← hr_α, Limits.pullback.condition])

private lemma isKernelPair_of_pullback_isKernelPair_of_isBournProtomodular
    {D : Type u₁} [Category.{v₁} D] [HasPullbacks D] (hB : IsBournProtomodular D)
    {R X Z₀ E B : D} {r₁ r₂ : R ⟶ X} {δ : X ⟶ R} (hδ₁ : δ ≫ r₁ = 𝟙 X) (hδ₂ : δ ≫ r₂ = 𝟙 X)
    {π_D : X ⟶ Z₀} (hw_D : r₁ ≫ π_D = r₂ ≫ π_D)
    {z_hom : Z₀ ⟶ B} {α : X ⟶ B} (hz : π_D ≫ z_hom = α) (p : E ⟶ B)
    (hkp_E : IsKernelPair
      (Limits.pullback.lift (Limits.pullback.fst α p ≫ π_D) (Limits.pullback.snd α p)
        (by rw [assoc, hz, Limits.pullback.condition]) :
        Limits.pullback α p ⟶ Limits.pullback z_hom p)
      (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₁)
        (Limits.pullback.snd (r₁ ≫ α) p)
        (by rw [assoc, Limits.pullback.condition]))
      (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₂)
        (Limits.pullback.snd (r₁ ≫ α) p)
        (by rw [assoc, ← hz, ← assoc r₂, ← hw_D, assoc, hz, Limits.pullback.condition]))) :
    IsKernelPair π_D r₁ r₂ := by
  let K_D := Limits.pullback π_D π_D
  let k₁ : K_D ⟶ X := Limits.pullback.fst π_D π_D
  let k₂ : K_D ⟶ X := Limits.pullback.snd π_D π_D
  let Δ_K : X ⟶ K_D := Limits.pullback.lift (𝟙 X) (𝟙 X) (by simp)
  let φ : R ⟶ K_D := Limits.pullback.lift r₁ r₂ hw_D
  let P₁ : PtCat X := ⟨R, r₁, δ, hδ₁⟩
  let P₂ : PtCat X := ⟨K_D, k₁, Δ_K, by simp [k₁, Δ_K]⟩
  let φ_Pt : P₁ ⟶ P₂ := ⟨φ, by simp [P₁, P₂, φ, k₁],
    Limits.pullback.hom_ext (by simp [P₁, P₂, φ, Δ_K, hδ₁]) (by simp [P₁, P₂, φ, Δ_K, hδ₂])⟩
  let π_X : Limits.pullback α p ⟶ X := Limits.pullback.fst α p
  let σ_X : Limits.pullback α p ⟶ E := Limits.pullback.snd α p
  let π_D_E : Limits.pullback α p ⟶ Limits.pullback z_hom p :=
    Limits.pullback.lift (π_X ≫ π_D) σ_X (by rw [assoc, hz, Limits.pullback.condition])
  have hr_α : r₁ ≫ α = r₂ ≫ α := by rw [← hz, ← assoc r₂, ← hw_D, assoc]
  let u₁ := pullbackRelFst r₁ α p
  let u₂ := pullbackRelSnd hr_α p
  let e₁ : Limits.pullback (r₁ ≫ α) p ≅ Limits.pullback r₁ π_X :=
    { hom := Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p) u₁ (by simp [u₁, π_X])
      inv := Limits.pullback.lift (Limits.pullback.fst r₁ π_X)
        (Limits.pullback.snd r₁ π_X ≫ σ_X)
        (by rw [← assoc, Limits.pullback.condition, assoc, Limits.pullback.condition, assoc])
      hom_inv_id := Limits.pullback.hom_ext (by simp) (by simp [u₁, σ_X])
      inv_hom_id := Limits.pullback.hom_ext (by simp)
        (Limits.pullback.hom_ext (by simp [u₁, π_X, Limits.pullback.condition])
          (by simp [u₁, σ_X])) }
  have hv₂_cond : (Limits.pullback.fst k₁ π_X ≫ k₂) ≫ α =
      (Limits.pullback.snd k₁ π_X ≫ σ_X) ≫ p := calc
    (Limits.pullback.fst k₁ π_X ≫ k₂) ≫ α
      = Limits.pullback.fst k₁ π_X ≫ (k₂ ≫ π_D) ≫ z_hom := by rw [assoc, assoc, hz]
    _ = Limits.pullback.fst k₁ π_X ≫ (k₁ ≫ π_D) ≫ z_hom := by
        rw [Limits.pullback.condition (f := π_D) (g := π_D)]
    _ = (Limits.pullback.fst k₁ π_X ≫ k₁) ≫ α := by rw [assoc, hz, assoc]
    _ = (Limits.pullback.snd k₁ π_X ≫ π_X) ≫ α := by
        rw [Limits.pullback.condition (f := k₁) (g := π_X)]
    _ = (Limits.pullback.snd k₁ π_X ≫ σ_X) ≫ p := by
        rw [assoc, Limits.pullback.condition (f := α) (g := p), assoc]
  let v₂ : Limits.pullback k₁ π_X ⟶ Limits.pullback α p :=
    Limits.pullback.lift (Limits.pullback.fst k₁ π_X ≫ k₂)
      (Limits.pullback.snd k₁ π_X ≫ σ_X) hv₂_cond
  have hkp_K : IsKernelPair π_D_E (Limits.pullback.snd k₁ π_X) v₂ := by
    refine ⟨⟨Limits.pullback.hom_ext
      (calc (Limits.pullback.snd k₁ π_X ≫ π_D_E) ≫ Limits.pullback.fst z_hom p
          = (Limits.pullback.snd k₁ π_X ≫ π_X) ≫ π_D := by simp [π_D_E]
        _ = (Limits.pullback.fst k₁ π_X ≫ k₁) ≫ π_D := by
            rw [Limits.pullback.condition (f := k₁) (g := π_X)]
        _ = Limits.pullback.fst k₁ π_X ≫ k₂ ≫ π_D := by
            rw [assoc, Limits.pullback.condition (f := π_D) (g := π_D)]
        _ = (v₂ ≫ π_D_E) ≫ Limits.pullback.fst z_hom p := by simp [v₂, π_D_E, π_X])
      (by simp [π_D_E, v₂, σ_X])⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s ↦ Limits.pullback.lift
          (Limits.pullback.lift (s.fst ≫ π_X) (s.snd ≫ π_X) (by
            have h := s.condition =≫ Limits.pullback.fst z_hom p
            simpa [π_D_E] using h))
          s.fst (by simp [k₁]))
        (fun _ ↦ by simp)
        (fun s ↦ Limits.pullback.hom_ext (by simp [v₂, k₂, π_X]) (by
          have h := s.condition =≫ Limits.pullback.snd z_hom p
          simpa [π_D_E, v₂, σ_X] using h))
        (fun _ _ hm₁ hm₂ ↦ Limits.pullback.hom_ext
          (Limits.pullback.hom_ext
            (by
              have h := hm₁ =≫ π_X
              rw [assoc, ← Limits.pullback.condition (f := k₁) (g := π_X), ← assoc] at h
              exact h.trans (by simp))
            (by
              have h := hm₂ =≫ π_X
              simpa [v₂, k₂, π_X] using h))
          (by simpa using hm₁))⟩⟩
  have hkp_E' : IsKernelPair π_D_E u₁ u₂ := hkp_E
  let e_tot : Limits.pullback (r₁ ≫ α) p ≅ Limits.pullback k₁ π_X :=
    { hom := hkp_K.lift u₁ u₂ hkp_E'.w
      inv := hkp_E'.lift (Limits.pullback.snd k₁ π_X) v₂ hkp_K.w
      hom_inv_id := hkp_E'.hom_ext (by simp) (by simp)
      inv_hom_id := hkp_K.hom_ext (by simp) (by simp) }
  let e_map : Limits.pullback r₁ π_X ≅ Limits.pullback k₁ π_X := e₁.symm ≪≫ e_tot
  let φPbHom : Limits.pullback r₁ π_X ⟶ Limits.pullback k₁ π_X :=
    ((PtCat.pullback π_X).map φ_Pt).hom
  have hmap_eq : φPbHom = e_map.hom := by
    dsimp [e_map]
    rw [Iso.eq_inv_comp]
    refine hkp_K.hom_ext ?_ ?_
    · dsimp [φPbHom, e₁, e_tot, φ_Pt, P₁, P₂]
      simp
    · dsimp [φPbHom, e₁, e_tot, φ_Pt, P₁, P₂, v₂, φ, u₂, k₂]
      exact Limits.pullback.hom_ext (by simp [π_X]) (by simp [σ_X, u₁])
  have : IsIso ((PtCat.pullback π_X).map φ_Pt).hom := by
    change IsIso φPbHom
    rw [hmap_eq]
    infer_instance
  have : IsIso ((PtCat.pullback π_X).map φ_Pt) := PtCat.isIso_of_isIso_hom _
  have : (PtCat.pullback π_X).ReflectsIsomorphisms := (isBournProtomodular_iff.mp hB) π_X
  have hφPt : IsIso φ_Pt := isIso_of_reflects_iso φ_Pt (PtCat.pullback π_X)
  have : IsIso φ := (PtCat.isIso_iff_isIso_hom φ_Pt).mp hφPt
  exact IsPullback.of_iso (IsKernelPair.of_hasPullback π_D) (asIso φ).symm
    (Iso.refl X) (Iso.refl X) (Iso.refl Z₀)
    (by simp [φ]) (by simp [φ]) (by simp) (by simp)

end GranLackPullbackHelpers

section GranLackMapHelpers
universe v₁ v₂ u₁ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

private lemma IsInternalEqRel.map_preserves
    {D₁ : Type*} [Category* D₁] {D₂ : Type*} [Category* D₂]
    [HasBinaryProducts D₁] [HasPullbacks D₁]
    (G : D₁ ⥤ D₂) [PreservesLimitsOfShape (Discrete WalkingPair) G]
    [PreservesLimitsOfShape WalkingCospan G]
    {R X : D₁} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂) :
    IsInternalEqRel (G.map r₁) (G.map r₂) := by
  obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
  obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
  refine (isInternalEqRel_iff (G.map r₁) (G.map r₂)).mpr ⟨?_,
    ⟨G.map δ, by rw [← G.map_comp, hδ₁, G.map_id], by rw [← G.map_comp, hδ₂, G.map_id]⟩,
    ⟨G.map σ, by rw [← G.map_comp, hσ₁], by rw [← G.map_comp, hσ₂]⟩, ?_⟩
  · have hmono : Mono (Limits.prod.lift r₁ r₂) :=
      ⟨fun u v huv ↦ hr.hom_ext
        (by
          have h := huv =≫ Limits.prod.fst
          rwa [assoc, assoc, Limits.prod.lift_fst] at h)
        (by
          have h := huv =≫ Limits.prod.snd
          rwa [assoc, assoc, Limits.prod.lift_snd] at h)⟩
    have : Mono (G.map (Limits.prod.lift r₁ r₂)) := G.map_mono _
    intro V u v hu hv
    let hc := isLimitOfPreserves G (Limits.prodIsProd X X)
    have huv : u ≫ G.map (Limits.prod.lift r₁ r₂) = v ≫ G.map (Limits.prod.lift r₁ r₂) :=
      hc.hom_ext (by
        rintro ⟨_ | _⟩
        · change (u ≫ G.map (Limits.prod.lift r₁ r₂)) ≫ G.map Limits.prod.fst =
            (v ≫ G.map (Limits.prod.lift r₁ r₂)) ≫ G.map Limits.prod.fst
          rw [assoc, assoc, ← G.map_comp, Limits.prod.lift_fst, hu]
        · change (u ≫ G.map (Limits.prod.lift r₁ r₂)) ≫ G.map Limits.prod.snd =
            (v ≫ G.map (Limits.prod.lift r₁ r₂)) ≫ G.map Limits.prod.snd
          rw [assoc, assoc, ← G.map_comp, Limits.prod.lift_snd, hv])
    exact (cancel_mono (G.map (Limits.prod.lift r₁ r₂))).mp huv
  · obtain ⟨m, hm₁, hm₂⟩ := hr.trans (Limits.pullback.fst r₂ r₁) (Limits.pullback.snd r₂ r₁)
      Limits.pullback.condition
    have sqG : IsPullback (G.map (Limits.pullback.fst r₂ r₁))
        (G.map (Limits.pullback.snd r₂ r₁)) (G.map r₂) (G.map r₁) :=
      (IsPullback.of_hasPullback r₂ r₁).map G
    intro V a b hab
    exact ⟨sqG.lift a b hab ≫ G.map m,
      by rw [assoc, ← G.map_comp, hm₁, G.map_comp, sqG.lift_fst_assoc],
      by rw [assoc, ← G.map_comp, hm₂, G.map_comp, sqG.lift_snd_assoc]⟩

private lemma isPullback_pullback_lift_map
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    [HasPullbacks D] [HasPullbacks C] (i : D ⥤ C) [PreservesLimitsOfShape WalkingCospan i]
    {X E B : D} {α : X ⟶ B} (p : E ⟶ B) {W : C} {q_X : i.obj X ⟶ W} {β : W ⟶ i.obj B}
    (hβ : q_X ≫ β = i.map α) :
    IsPullback (i.map (Limits.pullback.fst α p))
      (Limits.pullback.lift (i.map (Limits.pullback.fst α p) ≫ q_X)
        (i.map (Limits.pullback.snd α p))
        (by rw [assoc, hβ, ← i.map_comp, Limits.pullback.condition, i.map_comp]))
      q_X (Limits.pullback.fst β (i.map p)) := by
  have sqX_C : IsPullback (i.map (Limits.pullback.fst α p))
      (i.map (Limits.pullback.snd α p)) (i.map α) (i.map p) :=
    (IsPullback.of_hasPullback α p).map i
  exact ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ sqX_C.lift s.fst (s.snd ≫ Limits.pullback.snd β (i.map p)) (by
      rw [← hβ, ← assoc, s.condition, assoc, Limits.pullback.condition, assoc]))
    (fun _ ↦ sqX_C.lift_fst _ _ _)
    (fun s ↦ Limits.pullback.hom_ext
      (by rw [assoc, Limits.pullback.lift_fst, sqX_C.lift_fst_assoc, s.condition])
      (by rw [assoc, Limits.pullback.lift_snd, sqX_C.lift_snd]))
    (fun _ _ hm₁ hm₂ ↦ sqX_C.hom_ext
      (hm₁.trans (sqX_C.lift_fst _ _ _).symm)
      (by
        have h := hm₂ =≫ Limits.pullback.snd β (i.map p)
        rw [assoc, Limits.pullback.lift_snd] at h
        exact h.trans (sqX_C.lift_snd _ _ _).symm))⟩⟩

private lemma isKernelPair_pullback_lift_map
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    [HasPullbacks D] [HasPullbacks C] (i : D ⥤ C) [PreservesLimitsOfShape WalkingCospan i]
    {R X E B : D} {r₁ r₂ : R ⟶ X} {α : X ⟶ B} (hr_α : r₁ ≫ α = r₂ ≫ α) (p : E ⟶ B)
    {W : C} {q_X : i.obj X ⟶ W} {β : W ⟶ i.obj B} (hβ : q_X ≫ β = i.map α)
    (hkpW : IsKernelPair q_X (i.map r₁) (i.map r₂)) :
    IsKernelPair
      (Limits.pullback.lift (i.map (Limits.pullback.fst α p) ≫ q_X)
        (i.map (Limits.pullback.snd α p))
        (by rw [assoc, hβ, ← i.map_comp, Limits.pullback.condition, i.map_comp]))
      (i.map (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₁)
        (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, Limits.pullback.condition])))
      (i.map (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₂)
        (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, ← hr_α, Limits.pullback.condition]))) := by
  let q_E' : i.obj (Limits.pullback α p) ⟶ Limits.pullback β (i.map p) :=
    Limits.pullback.lift (i.map (Limits.pullback.fst α p) ≫ q_X)
      (i.map (Limits.pullback.snd α p))
      (by rw [assoc, hβ, ← i.map_comp, Limits.pullback.condition, i.map_comp])
  let u₁ := pullbackRelFst r₁ α p
  let u₂ := pullbackRelSnd hr_α p
  change IsKernelPair q_E' (i.map u₁) (i.map u₂)
  have sqR_C : IsPullback (i.map (Limits.pullback.fst (r₁ ≫ α) p))
      (i.map (Limits.pullback.snd (r₁ ≫ α) p)) (i.map (r₁ ≫ α)) (i.map p) :=
    (IsPullback.of_hasPullback (r₁ ≫ α) p).map i
  have sqX_C : IsPullback (i.map (Limits.pullback.fst α p))
      (i.map (Limits.pullback.snd α p)) (i.map α) (i.map p) :=
    (IsPullback.of_hasPullback α p).map i
  have hu₁_fst : i.map u₁ ≫ i.map (Limits.pullback.fst α p) =
      i.map (Limits.pullback.fst (r₁ ≫ α) p) ≫ i.map r₁ := by
    rw [← i.map_comp, ← i.map_comp, Limits.pullback.lift_fst]
  have hu₂_fst : i.map u₂ ≫ i.map (Limits.pullback.fst α p) =
      i.map (Limits.pullback.fst (r₁ ≫ α) p) ≫ i.map r₂ := by
    rw [← i.map_comp, ← i.map_comp, Limits.pullback.lift_fst]
  have hu₁_snd : i.map u₁ ≫ i.map (Limits.pullback.snd α p) =
      i.map (Limits.pullback.snd (r₁ ≫ α) p) := by
    rw [← i.map_comp, Limits.pullback.lift_snd]
  have hu₂_snd : i.map u₂ ≫ i.map (Limits.pullback.snd α p) =
      i.map (Limits.pullback.snd (r₁ ≫ α) p) := by
    rw [← i.map_comp, Limits.pullback.lift_snd]
  exact ⟨⟨Limits.pullback.hom_ext
    (by rw [assoc, assoc, Limits.pullback.lift_fst, ← assoc, hu₁_fst, ← assoc, hu₂_fst,
          assoc, assoc, hkpW.w])
    (by rw [assoc, assoc, Limits.pullback.lift_snd, hu₁_snd, hu₂_snd])⟩,
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦
        have hs_q : (s.fst ≫ i.map (Limits.pullback.fst α p)) ≫ q_X =
            (s.snd ≫ i.map (Limits.pullback.fst α p)) ≫ q_X := by
          have h := s.condition =≫ Limits.pullback.fst β (i.map p)
          simpa [q_E'] using h
        sqR_C.lift
          (hkpW.lift (s.fst ≫ i.map (Limits.pullback.fst α p))
            (s.snd ≫ i.map (Limits.pullback.fst α p)) hs_q)
          (s.fst ≫ i.map (Limits.pullback.snd α p))
          (by rw [i.map_comp r₁ α, ← assoc, hkpW.lift_fst, assoc, sqX_C.w, assoc]))
      (fun _ ↦ sqX_C.hom_ext
        (by rw [assoc, hu₁_fst, sqR_C.lift_fst_assoc, hkpW.lift_fst])
        (by rw [assoc, hu₁_snd, sqR_C.lift_snd]))
      (fun s ↦ sqX_C.hom_ext
        (by rw [assoc, hu₂_fst, sqR_C.lift_fst_assoc, hkpW.lift_snd])
        (by
          have h := s.condition =≫ Limits.pullback.snd β (i.map p)
          rw [assoc, hu₂_snd, sqR_C.lift_snd]
          simpa [q_E'] using h))
      (fun _ _ hm₁ hm₂ ↦ sqR_C.hom_ext
        (hkpW.hom_ext
          (by
            have h := hm₁ =≫ i.map (Limits.pullback.fst α p)
            rw [assoc, hu₁_fst, ← assoc] at h
            exact h.trans (by rw [sqR_C.lift_fst, hkpW.lift_fst]))
          (by
            have h := hm₂ =≫ i.map (Limits.pullback.fst α p)
            rw [assoc, hu₂_fst, ← assoc] at h
            exact h.trans (by rw [sqR_C.lift_fst, hkpW.lift_snd])))
        (by
          have h := hm₁ =≫ i.map (Limits.pullback.snd α p)
          rw [assoc, hu₁_snd] at h
          exact h.trans (sqR_C.lift_snd _ _ _).symm))⟩⟩

end GranLackMapHelpers

section GranLackEffectiveDescent
universe v₁ v₂ u₁ u₂

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

private lemma effective_eqRel_of_pullback_effective_of_semiLocalization
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    [Regular C] [HasPullbacks D] [HasBinaryProducts D]
    (hExactC : IsBarrExact C) (hBournD : IsBournProtomodular D)
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i)
    {R X E B A₀ : D} {r₁ r₂ : R ⟶ X} (hr : IsInternalEqRel r₁ r₂)
    {α : X ⟶ B} (hr_α : r₁ ≫ α = r₂ ≫ α) (p : E ⟶ B)
    {π_E : Limits.pullback α p ⟶ A₀}
    (hkp_A : IsKernelPair π_E
      (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₁)
        (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, Limits.pullback.condition]))
      (Limits.pullback.lift (Limits.pullback.fst (r₁ ≫ α) p ≫ r₂)
        (Limits.pullback.snd (r₁ ≫ α) p) (by rw [assoc, ← hr_α, Limits.pullback.condition]))) :
    ∃ (Z₀ : D) (z_hom : Z₀ ⟶ B) (π_D : X ⟶ Z₀),
      π_D ≫ z_hom = α ∧ IsKernelPair π_D r₁ r₂ := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesLimitsOfShape WalkingCospan i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesColimitsOfShape WalkingParallelPair (reflector i) :=
    (reflectorAdjunction i).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let ε := (reflectorAdjunction i).counit
  have hε {A₁ A₂ : D} (f : A₁ ⟶ A₂) : (reflector i).map (i.map f) ≫ ε.app A₂ = ε.app A₁ ≫ f :=
    ε.naturality f
  obtain ⟨W₀, q₀, hkp₀⟩ := hExactC.exists_isKernelPair (hr.map_preserves i)
  have : HasCoequalizer (i.map r₁) (i.map r₂) := Regular.hasCoequalizer_of_isKernelPair hkp₀
  let W := coequalizer (i.map r₁) (i.map r₂)
  let q_X : i.obj X ⟶ W := coequalizer.π (i.map r₁) (i.map r₂)
  have hkpW : IsKernelPair q_X (i.map r₁) (i.map r₂) := by
    have hfac : q_X ≫ coequalizer.desc q₀ hkp₀.w = q₀ := coequalizer.π_desc _ _
    rw [← hfac] at hkp₀
    exact hkp₀.cancel_right (coequalizer.condition _ _)
  let β : W ⟶ i.obj B := coequalizer.desc (i.map α) (by rw [← i.map_comp, ← i.map_comp, hr_α])
  have hβ : q_X ≫ β = i.map α := coequalizer.π_desc _ _
  let Z₀ : D := (reflector i).obj W
  let z_hom : Z₀ ⟶ B := (reflector i).map β ≫ ε.app B
  let π_D : X ⟶ Z₀ := inv (ε.app X) ≫ (reflector i).map q_X
  have hz : π_D ≫ z_hom = α := by
    dsimp [π_D, z_hom]
    rw [assoc, ← assoc ((reflector i).map q_X), ← (reflector i).map_comp, hβ, hε α,
      IsIso.inv_hom_id_assoc]
  have hw_D : r₁ ≫ π_D = r₂ ≫ π_D := by
    dsimp [π_D]
    have h1 : r₁ ≫ inv (ε.app X) = inv (ε.app R) ≫ (reflector i).map (i.map r₁) := by
      rw [IsIso.comp_inv_eq, assoc, hε r₁, IsIso.inv_hom_id_assoc]
    have h2 : r₂ ≫ inv (ε.app X) = inv (ε.app R) ≫ (reflector i).map (i.map r₂) := by
      rw [IsIso.comp_inv_eq, assoc, hε r₂, IsIso.inv_hom_id_assoc]
    rw [← assoc, h1, assoc, ← (reflector i).map_comp, coequalizer.condition,
      (reflector i).map_comp, ← assoc, ← h2, assoc]
  let q_E' : i.obj (Limits.pullback α p) ⟶ Limits.pullback β (i.map p) :=
    Limits.pullback.lift (i.map (Limits.pullback.fst α p) ≫ q_X)
      (i.map (Limits.pullback.snd α p))
      (by rw [assoc, hβ, ← i.map_comp, Limits.pullback.condition, i.map_comp])
  have hreg_qE' : IsRegularEpi q_E' := by
    rw [← MorphismProperty.regularEpi_iff]
    exact Regular.regularEpiIsStableUnderBaseChange.of_isPullback
      (isPullback_pullback_lift_map i p hβ)
      ((MorphismProperty.regularEpi_iff (f := q_X)).mpr inferInstance)
  let u₁ := pullbackRelFst r₁ α p
  let u₂ := pullbackRelSnd hr_α p
  have hkp_qE' : IsKernelPair q_E' (i.map u₁) (i.map u₂) :=
    isKernelPair_pullback_lift_map i hr_α p hβ hkpW
  let hc_qE'_C : IsColimit (Cofork.ofπ q_E' hkp_qE'.w) :=
    (effectiveEpiStructOfRegularEpi hreg_qE'.regularEpi.some).isColimitCoforkOfIsPullback hkp_qE'
  have hsqL : IsPullback
      ((reflector i).map (Limits.pullback.fst β (i.map p)))
      ((reflector i).map (Limits.pullback.snd β (i.map p)))
      ((reflector i).map β) ((reflector i).map (i.map p)) :=
    hSL.preservesPullback_of_essImage_target (IsPullback.of_hasPullback β (i.map p))
      (i.obj_mem_essImage B)
  let sqZ := IsPullback.of_hasPullback z_hom p
  have hsqL' : IsPullback
      ((reflector i).map (Limits.pullback.fst β (i.map p)))
      ((reflector i).map (Limits.pullback.snd β (i.map p)) ≫ ε.app E)
      z_hom p :=
    IsPullback.of_iso hsqL (Iso.refl _) (Iso.refl _) (asIso (ε.app E)) (asIso (ε.app B))
      (by simp) (by simp) (by simp [z_hom]) (by simpa using ε.naturality p)
  let eW : (reflector i).obj (Limits.pullback β (i.map p)) ≅ Limits.pullback z_hom p :=
    { hom := sqZ.lift _ _ hsqL'.w
      inv := hsqL'.lift _ _ sqZ.w
      hom_inv_id := hsqL'.hom_ext (by simp) (by simp)
      inv_hom_id := sqZ.hom_ext (by simp) (by simp) }
  let π_D_E : Limits.pullback α p ⟶ Limits.pullback z_hom p :=
    Limits.pullback.lift (Limits.pullback.fst α p ≫ π_D) (Limits.pullback.snd α p)
      (by rw [assoc, hz, Limits.pullback.condition])
  have hπ_eq : (inv (ε.app (Limits.pullback α p)) ≫ (reflector i).map q_E') ≫ eW.hom = π_D_E := by
    refine Limits.pullback.hom_ext ?_ ?_
    · have h2 : inv (ε.app (Limits.pullback α p)) ≫
          (reflector i).map (i.map (Limits.pullback.fst α p)) =
          Limits.pullback.fst α p ≫ inv (ε.app X) := by
        rw [IsIso.inv_comp_eq, ← assoc, IsIso.eq_comp_inv]
        exact ε.naturality (Limits.pullback.fst α p)
      dsimp [eW, π_D_E, π_D]
      rw [assoc, assoc, sqZ.lift_fst, ← (reflector i).map_comp, Limits.pullback.lift_fst,
        (reflector i).map_comp, ← assoc, h2, assoc]
      simp
    · dsimp [eW, π_D_E]
      rw [assoc, assoc, sqZ.lift_snd, ← assoc ((reflector i).map q_E'), ← (reflector i).map_comp,
        Limits.pullback.lift_snd, hε (Limits.pullback.snd α p), IsIso.inv_hom_id_assoc]
      simp
  let hc_LqE : IsColimit (Cofork.ofπ ((reflector i).map q_E')
      (f := (reflector i).map (i.map u₁)) (g := (reflector i).map (i.map u₂))
      (by simp only [← (reflector i).map_comp, hkp_qE'.w])) :=
    isColimitCoforkMapOfIsColimit (reflector i) hkp_qE'.w hc_qE'_C
  have hcond_πE : (reflector i).map (i.map u₁) ≫ (ε.app (Limits.pullback α p) ≫ π_E) =
      (reflector i).map (i.map u₂) ≫ (ε.app (Limits.pullback α p) ≫ π_E) := by
    rw [← assoc, hε u₁, assoc, hkp_A.w, ← assoc, ← hε u₂, assoc]
  let d₀ : (reflector i).obj (Limits.pullback β (i.map p)) ⟶ A₀ :=
    hc_LqE.desc (Cofork.ofπ (ε.app (Limits.pullback α p) ≫ π_E) hcond_πE)
  have hd₀ : (reflector i).map q_E' ≫ d₀ = ε.app (Limits.pullback α p) ≫ π_E :=
    hc_LqE.fac (Cofork.ofπ (ε.app (Limits.pullback α p) ≫ π_E) hcond_πE) WalkingParallelPair.one
  have hfac_A : π_D_E ≫ (eW.inv ≫ d₀) = π_E := by
    rw [← hπ_eq, assoc, Iso.hom_inv_id_assoc, assoc, hd₀, IsIso.inv_hom_id_assoc]
  have hw_πDE : u₁ ≫ π_D_E = u₂ ≫ π_D_E :=
    Limits.pullback.hom_ext (by simp [u₁, u₂, π_D_E, hw_D]) (by simp [u₁, u₂, π_D_E])
  have hkp_πDE : IsKernelPair π_D_E u₁ u₂ := by
    rw [← hfac_A] at hkp_A
    exact hkp_A.cancel_right hw_πDE
  obtain ⟨δ, hδ₁, hδ₂⟩ := hr.refl
  exact ⟨Z₀, z_hom, π_D, hz,
    isKernelPair_of_pullback_isKernelPair_of_isBournProtomodular
      hBournD hδ₁ hδ₂ hw_D hz p hkp_πDE⟩

private lemma over_effective_eqRel_of_pullback_effective
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]
    [Regular C] [HasPullbacks D] [HasBinaryProducts D]
    (hExactC : IsBarrExact C) (hBournD : IsBournProtomodular D)
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i)
    {E B : D} (p : E ⟶ B) {R_B X_B : Over B} {r₁ r₂ : R_B ⟶ X_B}
    (hr : IsInternalEqRel r₁ r₂)
    (heff_E : ∃ (A_E : Over E) (π_E : (Over.pullback p).obj X_B ⟶ A_E),
      IsKernelPair π_E ((Over.pullback p).map r₁) ((Over.pullback p).map r₂)) :
    ∃ (Z_B : Over B) (π_B : X_B ⟶ Z_B), IsKernelPair π_B r₁ r₂ := by
  have hr_α : r₁.left ≫ X_B.hom = r₂.left ≫ X_B.hom := by rw [Over.w r₁, Over.w r₂]
  obtain ⟨A_E, π_E, hkp_O⟩ := heff_E
  have hkp_left : IsKernelPair π_E.left
      ((Over.pullback p).map r₁).left ((Over.pullback p).map r₂).left :=
    hkp_O.map (Over.forget E)
  let eR : Limits.pullback (r₁.left ≫ X_B.hom) p ≅ ((Over.pullback p).obj R_B).left :=
    { hom := Limits.pullback.lift (Limits.pullback.fst (r₁.left ≫ X_B.hom) p)
        (Limits.pullback.snd (r₁.left ≫ X_B.hom) p)
        (by rw [← Over.w r₁]; exact Limits.pullback.condition)
      inv := Limits.pullback.lift (Limits.pullback.fst R_B.hom p)
        (Limits.pullback.snd R_B.hom p)
        (by rw [Over.w r₁]; exact Limits.pullback.condition)
      hom_inv_id := Limits.pullback.hom_ext (by simp) (by simp)
      inv_hom_id := Limits.pullback.hom_ext (by simp) (by simp) }
  have hkp_A : IsKernelPair π_E.left
      (Limits.pullback.lift (Limits.pullback.fst (r₁.left ≫ X_B.hom) p ≫ r₁.left)
        (Limits.pullback.snd (r₁.left ≫ X_B.hom) p)
        (by rw [assoc, Limits.pullback.condition]))
      (Limits.pullback.lift (Limits.pullback.fst (r₁.left ≫ X_B.hom) p ≫ r₂.left)
        (Limits.pullback.snd (r₁.left ≫ X_B.hom) p)
        (by rw [assoc, ← hr_α, Limits.pullback.condition])) :=
    IsPullback.of_iso hkp_left eR.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (Limits.pullback.hom_ext (by simp [eR, Over.pullback_map_left])
        (by simp [eR, Over.pullback_map_left]))
      (Limits.pullback.hom_ext (by simp [eR, Over.pullback_map_left])
        (by simp [eR, Over.pullback_map_left]))
      (by simp) (by simp)
  obtain ⟨Z₀, z_hom, π_D, hz, hkp_D⟩ :=
    effective_eqRel_of_pullback_effective_of_semiLocalization
      hExactC hBournD hSL hr.left_of_over hr_α p hkp_A
  exact ⟨Over.mk z_hom, Over.homMk π_D hz, Over.isKernelPair_homMk hz hkp_D⟩

private lemma IsInternalEqRel.isKernelPair_of_isSplitCoequalizer
    {C₀ : Type*} [Category* C₀] {R X Z : C₀} {r₁ r₂ : R ⟶ X} {π : X ⟶ Z}
    (hr : IsInternalEqRel r₁ r₂) (hsc : IsSplitCoequalizer r₁ r₂ π) :
    IsKernelPair π r₁ r₂ := by
  obtain ⟨σ, hσ₁, hσ₂⟩ := hr.symm
  refine ⟨⟨hsc.condition⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ (hr.trans (s.fst ≫ hsc.leftSection ≫ σ) (s.snd ≫ hsc.leftSection) (by
      rw [assoc, assoc, hσ₂, hsc.leftSection_top, assoc, hsc.leftSection_top, ← assoc s.fst,
        s.condition, assoc])).choose)
    (fun _ ↦ by
      generalize_proofs hex
      exact hex.choose_spec.1.trans (by
        rw [assoc, assoc, hσ₁, hsc.leftSection_bottom, comp_id]))
    (fun _ ↦ by
      generalize_proofs hex
      exact hex.choose_spec.2.trans (by
        rw [assoc, hsc.leftSection_bottom, comp_id]))
    (fun _ _ hm₁ hm₂ ↦ by
      generalize_proofs hex
      refine hr.hom_ext (hm₁.trans ?_) (hm₂.trans ?_)
      · symm
        exact hex.choose_spec.1.trans (by
          rw [assoc, assoc, hσ₁, hsc.leftSection_bottom, comp_id])
      · symm
        exact hex.choose_spec.2.trans (by
          rw [assoc, hsc.leftSection_bottom, comp_id]))⟩⟩

private noncomputable def overAlgebraPullbackIsSplitCoequalizer
    {D : Type u₁} [Category.{v₁} D] [HasPullbacks D] {E B : D} (p : E ⟶ B)
    (A : (Over.mapPullbackAdj p).toMonad.Algebra) :
    IsSplitCoequalizer
      ((Over.pullback p).map ((Over.map p).map A.a))
      ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)))
      A.a where
  rightSection := (Over.mapPullbackAdj p).unit.app A.A
  leftSection := (Over.mapPullbackAdj p).unit.app ((Over.mapPullbackAdj p).toMonad.obj A.A)
  condition := A.assoc.symm
  rightSection_π := A.unit
  leftSection_bottom := (Over.mapPullbackAdj p).right_triangle_components _
  leftSection_top := ((Over.mapPullbackAdj p).unit.naturality A.a).symm

/-- **Gran--Lack Effective Descent Theorem (sufficiency)**: in any semi-localization `D` of a
Barr-exact Bourn-protomodular category `C`, every regular epimorphism `p : E ⟶ B` in `D` (with
pullbacks along `p`) is an effective descent morphism. -/
theorem IsSemiLocalization.isEffectiveDescent_of_isRegularEpi
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] [HasPullbacks C]
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i)
    (hExact : IsBarrExact C) (hProt : IsBournProtomodular C)
    {E B : D} (p : E ⟶ B) [HasPullbacksAlong p] [IsRegularEpi p] :
    IsEffectiveDescent p := by
  have : Regular C := hExact.regular
  have : Regular D := hSL.regular
  have hBournD : IsBournProtomodular D := Reflective.isBournProtomodular i hProt
  refine isEffectiveDescent_of_isRegularEpi_of_forall_algebra_isKernelPair p fun A ↦ ?_
  have hr : IsInternalEqRel ((Over.map p).map A.a)
      ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A)) :=
    over_algebra_main_pair_isInternalEqRel p A
  have : HasFiniteLimits (Over B) := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have : PreservesLimitsOfShape (Discrete WalkingPair) (Over.pullback p) :=
    (Over.mapPullbackAdj p).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have : PreservesLimitsOfShape WalkingCospan (Over.pullback p) :=
    (Over.mapPullbackAdj p).rightAdjoint_preservesLimits.preservesLimitsOfShape
  have hkp_E : IsKernelPair A.a
      ((Over.pullback p).map ((Over.map p).map A.a))
      ((Over.pullback p).map ((Over.mapPullbackAdj p).counit.app ((Over.map p).obj A.A))) :=
    (hr.map_preserves (Over.pullback p)).isKernelPair_of_isSplitCoequalizer
      (overAlgebraPullbackIsSplitCoequalizer p A)
  exact over_effective_eqRel_of_pullback_effective hExact hBournD hSL p hr ⟨A.A, A.a, hkp_E⟩

/-- **Gran--Lack Effective Descent Theorem**: in any semi-localization `D` of a Barr-exact
Bourn-protomodular category `C`, a morphism `p : E ⟶ B` in `D` with pullbacks along `p` is an
effective descent morphism if and only if it is a regular epimorphism. -/
theorem IsSemiLocalization.isEffectiveDescent_iff_isRegularEpi
    {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C] [HasPullbacks C]
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i)
    (hExact : IsBarrExact C) (hProt : IsBournProtomodular C)
    {E B : D} (p : E ⟶ B) [HasPullbacksAlong p] :
    IsEffectiveDescent p ↔ IsRegularEpi p := by
  have : Regular C := hExact.regular
  have : Regular D := hSL.regular
  exact ⟨fun hp ↦ hp.isRegularEpi,
    fun _ ↦ hSL.isEffectiveDescent_of_isRegularEpi hExact hProt p⟩

end GranLackEffectiveDescent

section IdeallyExactCategories
universe v u
variable {C : Type u} [Category.{v} C]

variable (C) in
/-- A category `C` is an **ideally exact category** (in the sense of Janelidze) if it is
Barr-exact, has finite coproducts, admits pullbacks making `C` Bourn-protomodular, and every
morphism from an initial object to a terminal object in `C` is a regular epimorphism. -/
def IsIdeallyExact : Prop :=
  IsBarrExact C ∧ HasFiniteCoproducts C ∧ (∃ hp : HasPullbacks C, @IsBournProtomodular C _ hp) ∧
    ∀ ⦃I T : C⦄, IsInitial I → IsTerminal T → ∀ (p : I ⟶ T), IsRegularEpi p

/-- Definitional characterization of `CategoryTheory.IsIdeallyExact` via Barr exactness, finite
coproducts, Bourn protomodularity, and regular epimorphy of initial-to-terminal morphisms. -/
@[grind =]
lemma isIdeallyExact_iff :
    IsIdeallyExact C ↔
      IsBarrExact C ∧ HasFiniteCoproducts C ∧
        (∃ hp : HasPullbacks C, @IsBournProtomodular C _ hp) ∧
        ∀ ⦃I T : C⦄, IsInitial I → IsTerminal T → ∀ (p : I ⟶ T), IsRegularEpi p :=
  Iff.rfl

/-- Every ideally exact category is Barr-exact. -/
lemma IsIdeallyExact.isBarrExact (hC : IsIdeallyExact C) : IsBarrExact C :=
  hC.1

/-- Every ideally exact category has finite coproducts. -/
lemma IsIdeallyExact.hasFiniteCoproducts (hC : IsIdeallyExact C) : HasFiniteCoproducts C :=
  hC.2.1

/-- Every ideally exact category is a regular category. -/
lemma IsIdeallyExact.regular (hC : IsIdeallyExact C) : Regular C :=
  hC.isBarrExact.regular

/-- Every ideally exact category has finite limits. -/
lemma IsIdeallyExact.hasFiniteLimits (hC : IsIdeallyExact C) : HasFiniteLimits C :=
  hC.regular.toHasFiniteLimits

/-- Every ideally exact category (with a given `HasPullbacks C` instance) is Bourn-protomodular. -/
lemma IsIdeallyExact.isBournProtomodular [HasPullbacks C] (hC : IsIdeallyExact C) :
    IsBournProtomodular C :=
  hC.2.2.1.choose_spec

/-- In an ideally exact category, every morphism from an initial object to a terminal object is a
regular epimorphism. -/
lemma IsIdeallyExact.isRegularEpi_initial_to_terminal (hC : IsIdeallyExact C) {I T : C}
    (hI : IsInitial I) (hT : IsTerminal T) (p : I ⟶ T) : IsRegularEpi p :=
  hC.2.2.2 hI hT p

/-- In a regular category `C` with finite coproducts, `IsIdeallyExact C` holds if and only if `C`
is Barr-exact, is Bourn-protomodular, and the canonical morphism
`terminal.from (⊥_ C) : ⊥_ C ⟶ ⊤_ C` is a regular epimorphism. -/
lemma isIdeallyExact_iff_of_limits [Regular C] [HasFiniteCoproducts C] :
    IsIdeallyExact C ↔
      IsBarrExact C ∧ IsBournProtomodular C ∧ IsRegularEpi (terminal.from (⊥_ C)) := by
  refine ⟨fun hC ↦ ⟨hC.isBarrExact, hC.isBournProtomodular,
    hC.isRegularEpi_initial_to_terminal initialIsInitial terminalIsTerminal _⟩,
    fun ⟨hEx, hBP, hReg⟩ ↦ ⟨hEx, inferInstance, ⟨inferInstance, hBP⟩, fun I T hI hT p ↦ ?_⟩⟩
  let eI : ⊥_ C ≅ I := initialIsInitial.uniqueUpToIso hI
  let eT : ⊤_ C ≅ T := terminalIsTerminal.uniqueUpToIso hT
  have hp_eq : eI.hom ≫ p = terminal.from (⊥_ C) ≫ eT.hom := hT.hom_ext _ _
  exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eI eT hp_eq) hReg.regularEpi.some⟩⟩

/-- In an ideally exact category `C`, every regular epimorphism `p` with pullbacks along `p` is an
effective descent morphism. -/
theorem IsIdeallyExact.isEffectiveDescent_of_isRegularEpi (hC : IsIdeallyExact C) {E B : C}
    (p : E ⟶ B) [HasPullbacksAlong p] [IsRegularEpi p] : IsEffectiveDescent p :=
  hC.isBarrExact.isEffectiveDescent_of_isRegularEpi p

/-- In an ideally exact category `C`, a morphism `p` with pullbacks along `p` is an effective
descent morphism if and only if it is a regular epimorphism. -/
theorem IsIdeallyExact.isEffectiveDescent_iff_isRegularEpi (hC : IsIdeallyExact C) {E B : C}
    (p : E ⟶ B) [HasPullbacksAlong p] : IsEffectiveDescent p ↔ IsRegularEpi p :=
  hC.isBarrExact.isEffectiveDescent_iff_isRegularEpi p

/-- In an ideally exact category `C`, every morphism `p` from an initial object to a terminal
object (with pullbacks along `p`) is an effective descent morphism. -/
theorem IsIdeallyExact.isEffectiveDescent_initial_to_terminal (hC : IsIdeallyExact C) {I T : C}
    (hI : IsInitial I) (hT : IsTerminal T) (p : I ⟶ T) [HasPullbacksAlong p] :
    IsEffectiveDescent p := by
  have : IsRegularEpi p := hC.isRegularEpi_initial_to_terminal hI hT p
  exact hC.isBarrExact.isEffectiveDescent_of_isRegularEpi p

/-- Every semi-abelian category (with zero morphisms) is ideally exact, since its initial and
terminal objects coincide as a zero object and the unique morphism between them is an
isomorphism. -/
theorem IsSemiAbelian.isIdeallyExact [HasZeroMorphisms C] (hC : IsSemiAbelian C) :
    IsIdeallyExact C := by
  have := hC.hasZeroObject
  have := hC.regular
  have : HasBinaryCoproducts C := hC.hasBinaryCoproducts
  have : HasInitial C := HasZeroObject.hasInitial
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_has_binary_and_initial
  rw [isIdeallyExact_iff_of_limits]
  refine ⟨hC.isBarrExact, hC.isProtomodular.isBournProtomodular, ?_⟩
  let e : ⊥_ C ≅ ⊤_ C :=
    (initialIsInitial.uniqueUpToIso (HasZeroObject.zeroIsInitial (C := C))) ≪≫
      (HasZeroObject.zeroIsTerminal (C := C)).uniqueUpToIso terminalIsTerminal
  have he : terminal.from (⊥_ C) = e.hom := Subsingleton.elim _ _
  rw [he]
  exact ⟨⟨RegularEpi.ofIso e⟩⟩

/-- A category `C` with zero morphisms, finite coproducts, and cokernels is semi-abelian if and
only if it is ideally exact and has a zero object. -/
theorem isSemiAbelian_iff_isIdeallyExact_and_hasZeroObject
    [HasZeroMorphisms C] [HasFiniteCoproducts C] [HasCokernels C] :
    IsSemiAbelian C ↔ IsIdeallyExact C ∧ HasZeroObject C := by
  refine ⟨fun hC ↦ ⟨hC.isIdeallyExact, hC.hasZeroObject⟩, fun ⟨hIE, hZ⟩ ↦ ?_⟩
  have := hZ
  have := hIE.regular
  exact isSemiAbelian_iff.mpr
    ⟨⟨hZ⟩, hIE.isBournProtomodular.isProtomodular, hIE.isBarrExact, inferInstance, inferInstance⟩

end IdeallyExactCategories

section SemiLocalizationIdeallyExact
universe v₁ v₂ u₁ u₂
variable {D : Type u₁} [Category.{v₁} D] {C : Type u₂} [Category.{v₂} C]

/-- In any semi-localization `i : D ⥤ C` of an ideally exact category `C`, every morphism
`p : I ⟶ T` from an initial object `I` to a terminal object `T` in `D` is a regular
epimorphism. -/
theorem IsSemiLocalization.isRegularEpi_initial_to_terminal
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i) (hC : IsIdeallyExact C)
    {I T : D} (hI : IsInitial I) (hT : IsTerminal T) (p : I ⟶ T) :
    IsRegularEpi p := by
  have : Regular C := hC.regular
  have : Regular D := hSL.regular
  have : HasFiniteCoproducts C := hC.hasFiniteCoproducts
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (reflector i) :=
    (reflectorAdjunction i).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : PreservesLimitsOfShape (Discrete PEmpty.{1}) i :=
    (reflectorAdjunction i).rightAdjoint_preservesLimits.preservesLimitsOfShape
  let hI_L : IsInitial ((reflector i).obj (⊥_ C)) :=
    IsInitial.isInitialObj (reflector i) _ initialIsInitial
  let hT_i : IsTerminal (i.obj T) := IsTerminal.isTerminalObj i T hT
  have hRegC : IsRegularEpi (hT_i.from (⊥_ C)) :=
    hC.isRegularEpi_initial_to_terminal initialIsInitial hT_i _
  have hRegL : IsRegularEpi ((reflector i).map (hT_i.from (⊥_ C))) :=
    Reflective.isRegularEpi_reflector_map i _
  let ε := (reflectorAdjunction i).counit
  let eI : (reflector i).obj (⊥_ C) ≅ I := hI_L.uniqueUpToIso hI
  let eT : (reflector i).obj (i.obj T) ≅ T := asIso (ε.app T)
  have hcomm : eI.hom ≫ p = (reflector i).map (hT_i.from (⊥_ C)) ≫ eT.hom := hT.hom_ext _ _
  exact ⟨⟨RegularEpi.ofArrowIso (Arrow.isoMk eI eT hcomm) hRegL.regularEpi.some⟩⟩

/-- In any semi-localization `i : D ⥤ C` of an ideally exact category `C`, every morphism
`p : I ⟶ T` from an initial object `I` to a terminal object `T` in `D` (with pullbacks along `p`)
is an effective descent morphism. -/
theorem IsSemiLocalization.isEffectiveDescent_initial_to_terminal
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i) (hC : IsIdeallyExact C)
    {I T : D} (hI : IsInitial I) (hT : IsTerminal T) (p : I ⟶ T) [HasPullbacksAlong p] :
    IsEffectiveDescent p := by
  have : Regular C := hC.regular
  have : IsRegularEpi p := hSL.isRegularEpi_initial_to_terminal hC hI hT p
  exact hSL.isEffectiveDescent_of_isRegularEpi hC.isBarrExact hC.isBournProtomodular p

/-- In any semi-localization `i : D ⥤ C` of an ideally exact category `C`, when `D` has chosen
initial and terminal objects, the canonical morphism `terminal.from (⊥_ D) : ⊥_ D ⟶ ⊤_ D` is a
regular epimorphism. -/
theorem IsSemiLocalization.isRegularEpi_terminal_from_initial [HasInitial D] [HasTerminal D]
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i) (hC : IsIdeallyExact C) :
    IsRegularEpi (terminal.from (⊥_ D)) :=
  hSL.isRegularEpi_initial_to_terminal hC initialIsInitial terminalIsTerminal _

/-- In any semi-localization `i : D ⥤ C` of an ideally exact category `C`, when `D` has chosen
initial and terminal objects with pullbacks along `terminal.from (⊥_ D)`, the canonical morphism
`terminal.from (⊥_ D) : ⊥_ D ⟶ ⊤_ D` is an effective descent morphism. -/
theorem IsSemiLocalization.isEffectiveDescent_terminal_from_initial [HasInitial D] [HasTerminal D]
    [HasPullbacksAlong (terminal.from (⊥_ D))]
    {i : D ⥤ C} [Reflective i] (hSL : IsSemiLocalization i) (hC : IsIdeallyExact C) :
    IsEffectiveDescent (terminal.from (⊥_ D)) :=
  hSL.isEffectiveDescent_initial_to_terminal hC initialIsInitial terminalIsTerminal _

end SemiLocalizationIdeallyExact

section IdeallyExactWitnesses
universe u

/-- Positive non-vacuity witness: `GrpCat.{0}` is a nontrivial ideally exact category. -/
lemma exists_nontrivial_isIdeallyExact :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : Nontrivial C), IsIdeallyExact C :=
  ⟨GrpCat.{0}, inferInstance, inferInstance, GrpCat.isSemiAbelian.isIdeallyExact⟩

/-- Negative non-tautology witness: the category `Type u` of sets is not ideally exact, because
`PEmpty ⟶ PUnit` is not an epimorphism (and hence not a regular epimorphism). -/
lemma not_isIdeallyExact_type : ¬ IsIdeallyExact (Type u) := by
  intro h
  let hI : IsInitial PEmpty.{u + 1} :=
    IsInitial.ofUniqueHom (fun _ ↦ TypeCat.ofHom PEmpty.elim)
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.elim)
  let hT : IsTerminal PUnit.{u + 1} :=
    IsTerminal.ofUniqueHom (fun _ ↦ TypeCat.ofHom fun _ ↦ PUnit.unit)
      (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  let p : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom PEmpty.elim
  have hp : IsRegularEpi p := h.isRegularEpi_initial_to_terminal hI hT p
  have : Epi p := hp.regularEpi.some.epi
  let f₁ : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up false
  let f₂ : PUnit.{u + 1} ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
  have hf : f₁ = f₂ :=
    (cancel_epi p).mp (ConcreteCategory.hom_ext _ _ fun x ↦ x.elim)
  exact Bool.false_ne_true (congr_arg ULift.down (ConcreteCategory.congr_hom hf PUnit.unit))

/-- Negative non-tautology witness: the discrete category `Discrete Bool` is not ideally exact. -/
lemma not_isIdeallyExact_discrete_bool : ¬ IsIdeallyExact (Discrete Bool) :=
  fun h ↦ not_isBarrExact_discrete_bool h.isBarrExact

end IdeallyExactWitnesses

end CategoryTheory

module

public import PaperLib.CategoryTheory.InfinityCategory.Cocartesian

/-!
# Relative Slice Fibrations, Outer Horn Cartesianness, and Equivalences in Inner Fibrations

This module develops Joyal's relative slice and coslice fibration theorem for inner fibrations of
simplicial sets, characterizes cartesian and cocartesian edges along arbitrary simplicial maps by
lifting against special initial and final outer horns, and proves that equivalences in the total
space of an inner fibration over a quasicategory are both cartesian and cocartesian (and coincide
with cartesian and cocartesian edges over base equivalences).

## Main declarations

- `SSet.coslice.rlp_restrictionMap_horn_ι`,
  `SSet.coslice.hasLiftingProperty_restrictionMap_horn_ι`,
  `SSet.slice.rightFibration_restrictionMap`, `SSet.slice.rightFibration_pullbackLift_π`,
  `SSet.coslice.leftFibration_restrictionMap`, `SSet.coslice.leftFibration_pullbackLift_π`:
  Joyal's relative coslice trivial-fibration lemma and relative slice/coslice right and left
  fibrations for inner fibrations.
- `SSet.Edge.isCocartesian_iff_hornFilling_zero`, `SSet.Edge.isCartesian_iff_hornFilling_last`:
  special initial and final outer horn characterizations of cocartesian and cartesian edges along
  arbitrary morphisms of simplicial sets.
- `SSet.InnerFibration.hornFilling_zero_of_isEquivalence`,
  `SSet.InnerFibration.hornFilling_last_of_isEquivalence`,
  `SSet.Edge.IsEquivalence.isCocartesian`, `SSet.Edge.IsEquivalence.isCartesian`,
  `SSet.Edge.isEquivalence_tfae_of_isEquivalence_map`: equivalences in inner fibrations over
  quasicategories are both cartesian and cocartesian, and coincide with cartesian and cocartesian
  edges over equivalences in the base.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite Simplicial

universe u

namespace SSet

private noncomputable def pullbackMapIso {C : Type*} [Category* C]
    {X₁ X₂ Z X₁' X₂' Z' : C} {f₁ : X₁ ⟶ Z} {f₂ : X₂ ⟶ Z} {g₁ : X₁' ⟶ Z'} {g₂ : X₂' ⟶ Z'}
    [HasPullback f₁ f₂] [HasPullback g₁ g₂]
    (e₁ : X₁ ≅ X₁') (e₂ : X₂ ≅ X₂') (e₃ : Z ≅ Z')
    (hw₁ : f₁ ≫ e₃.hom = e₁.hom ≫ g₁) (hw₂ : f₂ ≫ e₃.hom = e₂.hom ≫ g₂) :
    Limits.pullback f₁ f₂ ≅ Limits.pullback g₁ g₂ where
  hom := Limits.pullback.map f₁ f₂ g₁ g₂ e₁.hom e₂.hom e₃.hom hw₁ hw₂
  inv := Limits.pullback.map g₁ g₂ f₁ f₂ e₁.inv e₂.inv e₃.inv
    (by rw [← cancel_epi e₁.hom, ← Category.assoc, ← hw₁, Category.assoc, e₃.hom_inv_id,
      e₁.hom_inv_id_assoc, Category.comp_id])
    (by rw [← cancel_epi e₂.hom, ← Category.assoc, ← hw₂, Category.assoc, e₃.hom_inv_id,
      e₂.hom_inv_id_assoc, Category.comp_id])
  hom_inv_id := by apply Limits.pullback.hom_ext <;> simp
  inv_hom_id := by apply Limits.pullback.hom_ext <;> simp

private lemma coslice.sq_restrictionMap_unpack {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    {a : A ⟶ coslice σ}
    {b : B ⟶ Limits.pullback
      (coslice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp))
      (coslice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp))}
    (sq : CommSq a j (coslice.restrictionMap i p σ) b) :
    join.map (𝟙 L) j ≫ (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 =
        join.map i (𝟙 A) ≫ (coslice.homEquiv a).1 ∧
      (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 ≫ p =
        join.map i (𝟙 B) ≫ (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 ∧
      (coslice.homEquiv a).1 ≫ p =
        join.map (𝟙 K) j ≫ (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun F ↦ (coslice.homEquiv F).1)
      ((Category.assoc _ _ _).symm.trans (sq.w =≫ Limits.pullback.fst _ _)).symm
    rwa [Category.assoc, coslice.restrictionMap_fst, coslice.homEquiv_comp_map_coe,
      coslice.homEquiv_comp_coe, Category.comp_id] at h
  · have hcond : (b ≫ Limits.pullback.fst _ _) ≫
        coslice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
        (b ≫ Limits.pullback.snd _ _) ≫
          coslice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp) := by
      simpa using (b ≫= Limits.pullback.condition)
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) hcond
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
      join.map_id, Category.id_comp] at h
    exact h.trans (join.map i (𝟙 B) ≫= Category.comp_id _)
  · have h := congrArg (fun F ↦ (coslice.homEquiv F).1)
      ((sq.w =≫ Limits.pullback.snd _ _).trans (Category.assoc _ _ _))
    rwa [Category.assoc, coslice.restrictionMap_snd, coslice.homEquiv_comp_map_coe,
      coslice.homEquiv_comp_coe, join.map_id, Category.id_comp] at h

private lemma coslice.commSq_restrictionMap_mk {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    (a : A ⟶ coslice σ) (b₁ : B ⟶ coslice (i ≫ σ)) (b₂ : B ⟶ coslice (σ ≫ p))
    (hb : (coslice.homEquiv b₁).1 ≫ p = join.map i (𝟙 B) ≫ (coslice.homEquiv b₂).1)
    (h₁ : join.map i (𝟙 A) ≫ (coslice.homEquiv a).1 = join.map (𝟙 L) j ≫ (coslice.homEquiv b₁).1)
    (h₂ : (coslice.homEquiv a).1 ≫ p = join.map (𝟙 K) j ≫ (coslice.homEquiv b₂).1) :
    ∃ hb₁₂ : b₁ ≫ coslice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
        b₂ ≫ coslice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp),
      CommSq a j (coslice.restrictionMap i p σ) (Limits.pullback.lift b₁ b₂ hb₁₂) := by
  have hb₁₂ : b₁ ≫ coslice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
      b₂ ≫ coslice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp) := coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_map_coe,
      join.map_id, Category.id_comp, Category.comp_id, hb])
  refine ⟨hb₁₂, ⟨Limits.pullback.hom_ext (coslice.hom_ext ?_) (coslice.hom_ext ?_)⟩⟩
  · have hf₁ : (a ≫ coslice.restrictionMap i p σ) ≫ Limits.pullback.fst _ _ =
        a ≫ coslice.map (p := σ) (q := i ≫ σ) i (𝟙 X) (by simp) :=
      (Category.assoc _ _ _).trans (coslice.restrictionMap_fst i p σ ▸ rfl)
    have hf₂ : (j ≫ Limits.pullback.lift b₁ b₂ hb₁₂) ≫ Limits.pullback.fst _ _ = j ≫ b₁ :=
      (Category.assoc _ _ _).trans (j ≫= Limits.pullback.lift_fst b₁ b₂ hb₁₂)
    rw [hf₁, hf₂, coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Category.comp_id, h₁]
  · have hs₁ : (a ≫ coslice.restrictionMap i p σ) ≫ Limits.pullback.snd _ _ =
        a ≫ coslice.map (p := σ) (q := σ ≫ p) (𝟙 K) p (by simp) :=
      (Category.assoc _ _ _).trans (coslice.restrictionMap_snd i p σ ▸ rfl)
    have hs₂ : (j ≫ Limits.pullback.lift b₁ b₂ hb₁₂) ≫ Limits.pullback.snd _ _ = j ≫ b₂ :=
      (Category.assoc _ _ _).trans (j ≫= Limits.pullback.lift_snd b₁ b₂ hb₁₂)
    rw [hs₁, hs₂, coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe,
      join.map_id, Category.id_comp, h₂]

private noncomputable def cosliceLiftStructOfJoin {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    {a : A ⟶ coslice σ}
    {b : B ⟶ Limits.pullback
      (coslice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp))
      (coslice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp))}
    (sq : CommSq a j (coslice.restrictionMap i p σ) b)
    (l : join K B ⟶ X) (hl₀ : join.inl K B ≫ l = σ)
    (hl₁ : join.map i (𝟙 B) ≫ l = (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1)
    (hl₂ : join.map (𝟙 K) j ≫ l = (coslice.homEquiv a).1)
    (hl₃ : l ≫ p = (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1) :
    sq.LiftStruct where
  l := coslice.homEquiv.symm ⟨l, hl₀⟩
  fac_left := coslice.hom_ext (by rw [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply, hl₂])
  fac_right := Limits.pullback.hom_ext
    (coslice.hom_ext (by
      rw [Category.assoc, coslice.restrictionMap_fst, coslice.homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, Category.comp_id, hl₁]))
    (coslice.hom_ext (by
      rw [Category.assoc, coslice.restrictionMap_snd, coslice.homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, join.map_id, Category.id_comp, hl₃]))

private lemma slice.sq_restrictionMap_unpack {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    {a : A ⟶ slice σ}
    {b : B ⟶ Limits.pullback
      (slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp))
      (slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp))}
    (sq : CommSq a j (slice.restrictionMap i p σ) b) :
    join.map j (𝟙 L) ≫ (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 =
        join.map (𝟙 A) i ≫ (slice.homEquiv a).1 ∧
      (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 ≫ p =
        join.map (𝟙 B) i ≫ (slice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 ∧
      (slice.homEquiv a).1 ≫ p =
        join.map j (𝟙 K) ≫ (slice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun F ↦ (slice.homEquiv F).1)
      ((Category.assoc _ _ _).symm.trans (sq.w =≫ Limits.pullback.fst _ _)).symm
    rwa [Category.assoc, slice.restrictionMap_fst, slice.homEquiv_comp_map_coe,
      slice.homEquiv_comp_coe, Category.comp_id] at h
  · have hcond : (b ≫ Limits.pullback.fst _ _) ≫
        slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
        (b ≫ Limits.pullback.snd _ _) ≫
          slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp) := by
      simpa using (b ≫= Limits.pullback.condition)
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) hcond
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe,
      join.map_id, Category.id_comp] at h
    exact h.trans (join.map (𝟙 B) i ≫= Category.comp_id _)
  · have h := congrArg (fun F ↦ (slice.homEquiv F).1)
      ((sq.w =≫ Limits.pullback.snd _ _).trans (Category.assoc _ _ _))
    rwa [Category.assoc, slice.restrictionMap_snd, slice.homEquiv_comp_map_coe,
      slice.homEquiv_comp_coe, join.map_id, Category.id_comp] at h

private lemma slice.commSq_restrictionMap_mk {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    (a : A ⟶ slice σ) (b₁ : B ⟶ slice (i ≫ σ)) (b₂ : B ⟶ slice (σ ≫ p))
    (hb : (slice.homEquiv b₁).1 ≫ p = join.map (𝟙 B) i ≫ (slice.homEquiv b₂).1)
    (h₁ : join.map (𝟙 A) i ≫ (slice.homEquiv a).1 = join.map j (𝟙 L) ≫ (slice.homEquiv b₁).1)
    (h₂ : (slice.homEquiv a).1 ≫ p = join.map j (𝟙 K) ≫ (slice.homEquiv b₂).1) :
    ∃ hb₁₂ : b₁ ≫ slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
        b₂ ≫ slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp),
      CommSq a j (slice.restrictionMap i p σ) (Limits.pullback.lift b₁ b₂ hb₁₂) := by
  have hb₁₂ : b₁ ≫ slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp) =
      b₂ ≫ slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp) := slice.hom_ext (by
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_map_coe,
      join.map_id, Category.id_comp, Category.comp_id, hb])
  refine ⟨hb₁₂, ⟨Limits.pullback.hom_ext (slice.hom_ext ?_) (slice.hom_ext ?_)⟩⟩
  · have hf₁ : (a ≫ slice.restrictionMap i p σ) ≫ Limits.pullback.fst _ _ =
        a ≫ slice.map (p := σ) (q := i ≫ σ) i (𝟙 X) (by simp) :=
      (Category.assoc _ _ _).trans (slice.restrictionMap_fst i p σ ▸ rfl)
    have hf₂ : (j ≫ Limits.pullback.lift b₁ b₂ hb₁₂) ≫ Limits.pullback.fst _ _ = j ≫ b₁ :=
      (Category.assoc _ _ _).trans (j ≫= Limits.pullback.lift_fst b₁ b₂ hb₁₂)
    rw [hf₁, hf₂, slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Category.comp_id, h₁]
  · have hs₁ : (a ≫ slice.restrictionMap i p σ) ≫ Limits.pullback.snd _ _ =
        a ≫ slice.map (p := σ) (q := σ ≫ p) (𝟙 K) p (by simp) :=
      (Category.assoc _ _ _).trans (slice.restrictionMap_snd i p σ ▸ rfl)
    have hs₂ : (j ≫ Limits.pullback.lift b₁ b₂ hb₁₂) ≫ Limits.pullback.snd _ _ = j ≫ b₂ :=
      (Category.assoc _ _ _).trans (j ≫= Limits.pullback.lift_snd b₁ b₂ hb₁₂)
    rw [hs₁, hs₂, slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe,
      join.map_id, Category.id_comp, h₂]

private noncomputable def sliceLiftStructOfJoin {K L X S A B : SSet.{u}}
    {i : L ⟶ K} {p : X ⟶ S} {σ : K ⟶ X} {j : A ⟶ B}
    {a : A ⟶ slice σ}
    {b : B ⟶ Limits.pullback
      (slice.map (p := i ≫ σ) (q := i ≫ σ ≫ p) (𝟙 L) p (by simp))
      (slice.map (p := σ ≫ p) (q := i ≫ σ ≫ p) i (𝟙 S) (by simp))}
    (sq : CommSq a j (slice.restrictionMap i p σ) b)
    (l : join B K ⟶ X) (hl₀ : join.inr B K ≫ l = σ)
    (hl₁ : join.map (𝟙 B) i ≫ l = (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).1)
    (hl₂ : join.map j (𝟙 K) ≫ l = (slice.homEquiv a).1)
    (hl₃ : l ≫ p = (slice.homEquiv (b ≫ Limits.pullback.snd _ _)).1) :
    sq.LiftStruct where
  l := slice.homEquiv.symm ⟨l, hl₀⟩
  fac_left := slice.hom_ext (by rw [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, hl₂])
  fac_right := Limits.pullback.hom_ext
    (slice.hom_ext (by
      rw [Category.assoc, slice.restrictionMap_fst, slice.homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, Category.comp_id, hl₁]))
    (slice.hom_ext (by
      rw [Category.assoc, slice.restrictionMap_snd, slice.homEquiv_comp_map_coe,
        Equiv.apply_symm_apply, join.map_id, Category.id_comp, hl₃]))

/-! ### Relative Joyal slice and coslice fibrations -/

section RelativeSliceCoslice

variable {X S K L : SSet.{u}}

/-- For an inner fibration `p : X ⟶ S`, a simplex `σ : Δ[m] ⟶ X`, and `0 < i`, the relative
coslice restriction morphism `coslice.restrictionMap Λ[m, i].ι p σ` is a trivial fibration (has the
right lifting property against all monomorphisms). -/
theorem coslice.rlp_restrictionMap_horn_ι (p : X ⟶ S) [InnerFibration p]
    {m : ℕ} {i : Fin (m + 1)} (hi : 0 < i) (σ : Δ[m] ⟶ X) :
    (monomorphisms SSet.{u}).rlp (coslice.restrictionMap Λ[m, i].ι p σ) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨hw, hcond, hsnd⟩ := coslice.sq_restrictionMap_unpack sq
  have hpush := Subcomplex.unionJoin.isPushout Λ[m, i] ∂Δ[n]
  let u := hpush.desc (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1
    (coslice.homEquiv a).1 hw
  have := join.innerAnodyneExtensions_unionJoin_horn_boundary n hi p (mem_innerFibrations p)
  have sq' : CommSq u (Λ[m, i].unionJoin ∂Δ[n]).ι p
      (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 :=
    ⟨hpush.hom_ext (by rw [IsPushout.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc, hcond])
      (by rw [IsPushout.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc, hsnd])⟩
  have h₁ : join.map Λ[m, i].ι (𝟙 Δ[n]) ≫ sq'.lift =
      (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 := by
    rw [← Subcomplex.unionJoin.ι₁_ι, Category.assoc, sq'.fac_left, IsPushout.inl_desc]
  have h₂ : join.map (𝟙 Δ[m]) ∂Δ[n].ι ≫ sq'.lift = (coslice.homEquiv a).1 := by
    rw [← Subcomplex.unionJoin.ι₂_ι, Category.assoc, sq'.fac_left, IsPushout.inr_desc]
  refine ⟨⟨cosliceLiftStructOfJoin sq sq'.lift ?_ h₁ h₂ sq'.fac_right⟩⟩
  calc join.inl _ _ ≫ sq'.lift
      = join.inl _ _ ≫ join.map (𝟙 Δ[m]) ∂Δ[n].ι ≫ sq'.lift := by
          rw [join.inl_map_assoc, Category.id_comp]
    _ = σ := by rw [h₂, (coslice.homEquiv a).2]

/-- For an inner fibration `p : X ⟶ S`, a simplex `σ : Δ[m] ⟶ X`, `0 < i`, and any monomorphism
`j : A ⟶ B`, `coslice.restrictionMap Λ[m, i].ι p σ` has the right lifting property against `j`. -/
theorem coslice.hasLiftingProperty_restrictionMap_horn_ι (p : X ⟶ S) [InnerFibration p]
    {m : ℕ} {i : Fin (m + 1)} (hi : 0 < i) (σ : Δ[m] ⟶ X)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    HasLiftingProperty j (coslice.restrictionMap Λ[m, i].ι p σ) :=
  coslice.rlp_restrictionMap_horn_ι p hi σ j (monomorphisms.infer_property j)

/-- Dually, for an inner fibration `p : X ⟶ S`, a simplex `σ : Δ[m] ⟶ X`, and `i < Fin.last m`, the
relative slice restriction morphism `slice.restrictionMap Λ[m, i].ι p σ` is a trivial fibration. -/
theorem slice.rlp_restrictionMap_horn_ι (p : X ⟶ S) [InnerFibration p]
    {m : ℕ} {i : Fin (m + 1)} (hi : i < Fin.last m) (σ : Δ[m] ⟶ X) :
    (monomorphisms SSet.{u}).rlp (slice.restrictionMap Λ[m, i].ι p σ) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨hw, hcond, hsnd⟩ := slice.sq_restrictionMap_unpack sq
  have hpush := Subcomplex.unionJoin.isPushout ∂Δ[n] Λ[m, i]
  let u := hpush.desc (slice.homEquiv a).1
    (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 hw.symm
  have := join.innerAnodyneExtensions_unionJoin_boundary_horn n hi p (mem_innerFibrations p)
  have sq' : CommSq u ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).unionJoin Λ[m, i]).ι p
      (slice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 :=
    ⟨hpush.hom_ext (by rw [IsPushout.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc, hsnd])
      (by rw [IsPushout.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc, hcond])⟩
  have h₁ : join.map ∂Δ[n].ι (𝟙 _) ≫ sq'.lift = (slice.homEquiv a).1 := by
    rw [← Subcomplex.unionJoin.ι₁_ι, Category.assoc, sq'.fac_left, IsPushout.inl_desc]
  have h₂ : join.map (𝟙 _) Λ[m, i].ι ≫ sq'.lift =
      (slice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 := by
    rw [← Subcomplex.unionJoin.ι₂_ι, Category.assoc, sq'.fac_left, IsPushout.inr_desc]
  refine ⟨⟨sliceLiftStructOfJoin sq sq'.lift ?_ h₂ h₁ sq'.fac_right⟩⟩
  calc join.inr _ _ ≫ sq'.lift
      = join.inr _ _ ≫ join.map ∂Δ[n].ι (𝟙 _) ≫ sq'.lift := by
          rw [join.inr_map_assoc, Category.id_comp]
    _ = σ := by rw [h₁, (slice.homEquiv a).2]

/-- For an inner fibration `p : X ⟶ S`, a simplex `σ : Δ[m] ⟶ X`, `i < Fin.last m`, and any
monomorphism `j : A ⟶ B`, `slice.restrictionMap Λ[m, i].ι p σ` has the right lifting property
against `j`. -/
theorem slice.hasLiftingProperty_restrictionMap_horn_ι (p : X ⟶ S) [InnerFibration p]
    {m : ℕ} {i : Fin (m + 1)} (hi : i < Fin.last m) (σ : Δ[m] ⟶ X)
    {A B : SSet.{u}} (j : A ⟶ B) [Mono j] :
    HasLiftingProperty j (slice.restrictionMap Λ[m, i].ι p σ) :=
  slice.rlp_restrictionMap_horn_ι p hi σ j (monomorphisms.infer_property j)

/-- For an inner fibration `p : X ⟶ S`, a diagram `q : K ⟶ X`, a monomorphism `j : L ⟶ K`, and
`0 < i`, the relative slice restriction `slice.restrictionMap j p q` lifts `Λ[m, i].ι`. -/
theorem slice.hasLiftingProperty_horn_ι_restrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] {m : ℕ} {i : Fin (m + 1)} (hi : 0 < i) :
    HasLiftingProperty Λ[m, i].ι (slice.restrictionMap j p q) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨hw, hcond, hsnd⟩ := slice.sq_restrictionMap_unpack sq
  let b₁ := b ≫ Limits.pullback.fst _ _
  let b₂ := b ≫ Limits.pullback.snd _ _
  let σ : Δ[m] ⟶ X := join.inl Δ[m] L ≫ (slice.homEquiv b₁).1
  have ha : join.inl _ K ≫ (slice.homEquiv a).1 = Λ[m, i].ι ≫ σ := by
    calc join.inl _ K ≫ (slice.homEquiv a).1
        = join.inl _ L ≫ join.map (𝟙 _) j ≫ (slice.homEquiv a).1 := by
            rw [join.inl_map_assoc, Category.id_comp]
      _ = Λ[m, i].ι ≫ σ := by rw [← hw, join.inl_map_assoc]
  have hb₂ : join.inl Δ[m] K ≫ (slice.homEquiv b₂).1 = σ ≫ p := by
    calc join.inl Δ[m] K ≫ (slice.homEquiv b₂).1
        = join.inl Δ[m] L ≫ join.map (𝟙 Δ[m]) j ≫ (slice.homEquiv b₂).1 := by
            rw [join.inl_map_assoc, Category.id_comp]
      _ = σ ≫ p := by dsimp [b₁, b₂, σ]; rw [← hcond]; exact (Category.assoc _ _ _).symm
  let c₁ : K ⟶ coslice (Λ[m, i].ι ≫ σ) := coslice.homEquiv.symm ⟨(slice.homEquiv a).1, ha⟩
  let c₂ : K ⟶ coslice (σ ≫ p) := coslice.homEquiv.symm ⟨(slice.homEquiv b₂).1, hb₂⟩
  let top_c : L ⟶ coslice σ := coslice.homEquiv.symm ⟨(slice.homEquiv b₁).1, rfl⟩
  obtain ⟨hc, sq'⟩ := coslice.commSq_restrictionMap_mk (j := j) top_c c₁ c₂
    (by dsimp [c₁, c₂]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hsnd)
    (by dsimp [top_c, c₁]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hw)
    (by dsimp [top_c, c₂]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hcond)
  have := coslice.hasLiftingProperty_restrictionMap_horn_ι p hi σ j
  have hl := coslice.sq_restrictionMap_unpack
    (⟨sq'.fac_right.trans (Category.id_comp _).symm⟩ :
      CommSq sq'.lift (𝟙 K) (coslice.restrictionMap Λ[m, i].ι p σ)
        (Limits.pullback.lift c₁ c₂ hc))
  have h₁ : join.map Λ[m, i].ι (𝟙 K) ≫ (coslice.homEquiv sq'.lift).1 = (slice.homEquiv a).1 := by
    simpa [c₁] using hl.1.symm
  have h₂ : join.map (𝟙 Δ[m]) j ≫ (coslice.homEquiv sq'.lift).1 = (slice.homEquiv b₁).1 := by
    have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq'.fac_left
    rwa [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have h₃ : (coslice.homEquiv sq'.lift).1 ≫ p = (slice.homEquiv b₂).1 := by
    simpa [c₂] using hl.2.2
  refine ⟨⟨sliceLiftStructOfJoin sq (coslice.homEquiv sq'.lift).1 ?_ h₂ h₁ h₃⟩⟩
  calc join.inr _ _ ≫ (coslice.homEquiv sq'.lift).1
      = join.inr _ _ ≫ join.map Λ[m, i].ι (𝟙 K) ≫ (coslice.homEquiv sq'.lift).1 := by
          rw [join.inr_map_assoc, Category.id_comp]
    _ = q := by rw [h₁, (slice.homEquiv a).2]

/-- **Joyal's Relative Slice Fibration Theorem**: for an inner fibration `p : X ⟶ S`, a diagram
`q : K ⟶ X`, and a monomorphism `j : L ⟶ K`, the relative slice restriction morphism
`slice.restrictionMap j p q` is a right fibration. -/
theorem slice.rightFibration_restrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] :
    RightFibration (slice.restrictionMap j p q) :=
  (rightFibration_iff_hasLiftingProperty _).2 fun _ _ h0 ↦
    slice.hasLiftingProperty_horn_ι_restrictionMap p q j h0

namespace slice

/-- Instance form of Joyal's relative slice fibration theorem (`RightFibration` on
`slice.restrictionMap j p q`). -/
instance instRightFibrationRestrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] :
    RightFibration (slice.restrictionMap j p q) :=
  slice.rightFibration_restrictionMap p q j

end slice

/-- Empty-subdiagram (`L = ⊥`) specialization of Joyal's relative slice fibration theorem: for an
inner fibration `p : X ⟶ S` and a diagram `q : K ⟶ X`, the canonical morphism
`slice q ⟶ Limits.pullback p (slice.π (q ≫ p))` is a right fibration. -/
theorem slice.rightFibration_pullbackLift_π (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : slice.π q ≫ p = slice.map (𝟙 K) p (by simp) ≫ slice.π (q ≫ p) := by rw [slice.map_π]) :
    RightFibration
      (Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h :
        slice q ⟶ Limits.pullback p (slice.π (q ≫ p))) := by
  let j : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  have hbot : ¬ ((⊥ : K.Subcomplex) : SSet.{u}).Nonempty := fun ⟨x⟩ ↦ x.2
  have := slice.isIso_π (j ≫ q) hbot
  have := slice.isIso_π (j ≫ q ≫ p) hbot
  have hw₁ : slice.map (p := j ≫ q) (q := j ≫ q ≫ p) (𝟙 _) p (by simp) ≫
      slice.π (j ≫ q ≫ p) = slice.π (j ≫ q) ≫ p := slice.map_π _ _ _
  have hw₂ : slice.map (p := q ≫ p) (q := j ≫ q ≫ p) j (𝟙 S) (by simp) ≫
      slice.π (j ≫ q ≫ p) = (Iso.refl (slice (q ≫ p))).hom ≫ slice.π (q ≫ p) := by
    rw [Iso.refl_hom, Category.id_comp, slice.map_π, Category.comp_id]
  let e := pullbackMapIso (asIso (slice.π (j ≫ q))) (Iso.refl (slice (q ≫ p)))
    (asIso (slice.π (j ≫ q ≫ p))) hw₁ hw₂
  have hfac : slice.restrictionMap j p q ≫ e.hom =
      Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h := by
    apply Limits.pullback.hom_ext
    · dsimp [e, pullbackMapIso]
      rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        slice.restrictionMap_fst_assoc, slice.map_π, Category.comp_id]
    · dsimp [e, pullbackMapIso]
      rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        slice.restrictionMap_snd_assoc, Category.comp_id]
  rw [← hfac]
  infer_instance

namespace slice

/-- Instance form of the `L = ⊥` specialization `slice q ⟶ Limits.pullback p (slice.π (q ≫ p))`. -/
instance instRightFibrationPullbackLiftπ (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : slice.π q ≫ p = slice.map (𝟙 K) p (by simp) ≫ slice.π (q ≫ p) := by rw [slice.map_π]) :
    RightFibration
      (Limits.pullback.lift (slice.π q) (slice.map (𝟙 K) p (by simp)) h :
        slice q ⟶ Limits.pullback p (slice.π (q ≫ p))) :=
  slice.rightFibration_pullbackLift_π p q h

end slice

/-- For an inner fibration `p : X ⟶ S`, a diagram `q : K ⟶ X`, a monomorphism `j : L ⟶ K`, and
`i < Fin.last m`, the relative coslice restriction `coslice.restrictionMap j p q` lifts
`Λ[m, i].ι`. -/
theorem coslice.hasLiftingProperty_horn_ι_restrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] {m : ℕ} {i : Fin (m + 1)} (hi : i < Fin.last m) :
    HasLiftingProperty Λ[m, i].ι (coslice.restrictionMap j p q) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨hw, hcond, hsnd⟩ := coslice.sq_restrictionMap_unpack sq
  let b₁ := b ≫ Limits.pullback.fst _ _
  let b₂ := b ≫ Limits.pullback.snd _ _
  let σ : Δ[m] ⟶ X := join.inr L Δ[m] ≫ (coslice.homEquiv b₁).1
  have ha : join.inr K _ ≫ (coslice.homEquiv a).1 = Λ[m, i].ι ≫ σ := by
    calc join.inr K _ ≫ (coslice.homEquiv a).1
        = join.inr L _ ≫ join.map j (𝟙 _) ≫ (coslice.homEquiv a).1 := by
            rw [join.inr_map_assoc, Category.id_comp]
      _ = Λ[m, i].ι ≫ σ := by rw [← hw, join.inr_map_assoc]
  have hb₂ : join.inr K Δ[m] ≫ (coslice.homEquiv b₂).1 = σ ≫ p := by
    calc join.inr K Δ[m] ≫ (coslice.homEquiv b₂).1
        = join.inr L Δ[m] ≫ join.map j (𝟙 Δ[m]) ≫ (coslice.homEquiv b₂).1 := by
            rw [join.inr_map_assoc, Category.id_comp]
      _ = σ ≫ p := by dsimp [b₁, b₂, σ]; rw [← hcond]; exact (Category.assoc _ _ _).symm
  let c₁ : K ⟶ slice (Λ[m, i].ι ≫ σ) := slice.homEquiv.symm ⟨(coslice.homEquiv a).1, ha⟩
  let c₂ : K ⟶ slice (σ ≫ p) := slice.homEquiv.symm ⟨(coslice.homEquiv b₂).1, hb₂⟩
  let top_s : L ⟶ slice σ := slice.homEquiv.symm ⟨(coslice.homEquiv b₁).1, rfl⟩
  obtain ⟨hc, sq'⟩ := slice.commSq_restrictionMap_mk (j := j) top_s c₁ c₂
    (by dsimp [c₁, c₂]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hsnd)
    (by dsimp [top_s, c₁]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hw)
    (by dsimp [top_s, c₂]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hcond)
  have := slice.hasLiftingProperty_restrictionMap_horn_ι p hi σ j
  have hl := slice.sq_restrictionMap_unpack
    (⟨sq'.fac_right.trans (Category.id_comp _).symm⟩ :
      CommSq sq'.lift (𝟙 K) (slice.restrictionMap Λ[m, i].ι p σ)
        (Limits.pullback.lift c₁ c₂ hc))
  have h₁ : join.map (𝟙 K) Λ[m, i].ι ≫ (slice.homEquiv sq'.lift).1 = (coslice.homEquiv a).1 := by
    simpa [c₁] using hl.1.symm
  have h₂ : join.map j (𝟙 Δ[m]) ≫ (slice.homEquiv sq'.lift).1 = (coslice.homEquiv b₁).1 := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq'.fac_left
    rwa [slice.homEquiv_comp_coe, Equiv.apply_symm_apply] at h
  have h₃ : (slice.homEquiv sq'.lift).1 ≫ p = (coslice.homEquiv b₂).1 := by
    simpa [c₂] using hl.2.2
  refine ⟨⟨cosliceLiftStructOfJoin sq (slice.homEquiv sq'.lift).1 ?_ h₂ h₁ h₃⟩⟩
  calc join.inl _ _ ≫ (slice.homEquiv sq'.lift).1
      = join.inl _ _ ≫ join.map (𝟙 K) Λ[m, i].ι ≫ (slice.homEquiv sq'.lift).1 := by
          rw [join.inl_map_assoc, Category.id_comp]
    _ = q := by rw [h₁, (coslice.homEquiv a).2]

/-- **Joyal's Relative Coslice Fibration Theorem**: for an inner fibration `p : X ⟶ S`, a diagram
`q : K ⟶ X`, and a monomorphism `j : L ⟶ K`, the relative coslice restriction morphism
`coslice.restrictionMap j p q` is a left fibration. -/
theorem coslice.leftFibration_restrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] :
    LeftFibration (coslice.restrictionMap j p q) :=
  (leftFibration_iff_hasLiftingProperty _).2 fun _ _ hn ↦
    coslice.hasLiftingProperty_horn_ι_restrictionMap p q j hn

namespace coslice

/-- Instance form of Joyal's relative coslice fibration theorem (`LeftFibration` on
`coslice.restrictionMap j p q`). -/
instance instLeftFibrationRestrictionMap (p : X ⟶ S) [InnerFibration p]
    (q : K ⟶ X) (j : L ⟶ K) [Mono j] :
    LeftFibration (coslice.restrictionMap j p q) :=
  coslice.leftFibration_restrictionMap p q j

end coslice

/-- Empty-subdiagram (`L = ⊥`) specialization of Joyal's relative coslice fibration theorem: for an
inner fibration `p : X ⟶ S` and a diagram `q : K ⟶ X`, the canonical morphism
`coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))` is a left fibration. -/
theorem coslice.leftFibration_pullbackLift_π (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : coslice.π q ≫ p = coslice.map (𝟙 K) p (by simp) ≫ coslice.π (q ≫ p) :=
      by rw [coslice.map_π]) :
    LeftFibration
      (Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h :
        coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))) := by
  let j : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K := (⊥ : K.Subcomplex).ι
  have hbot : ¬ ((⊥ : K.Subcomplex) : SSet.{u}).Nonempty := fun ⟨x⟩ ↦ x.2
  have := coslice.isIso_π (j ≫ q) hbot
  have := coslice.isIso_π (j ≫ q ≫ p) hbot
  have hw₁ : coslice.map (p := j ≫ q) (q := j ≫ q ≫ p) (𝟙 _) p (by simp) ≫
      coslice.π (j ≫ q ≫ p) = coslice.π (j ≫ q) ≫ p := coslice.map_π _ _ _
  have hw₂ : coslice.map (p := q ≫ p) (q := j ≫ q ≫ p) j (𝟙 S) (by simp) ≫
      coslice.π (j ≫ q ≫ p) = (Iso.refl (coslice (q ≫ p))).hom ≫ coslice.π (q ≫ p) := by
    rw [Iso.refl_hom, Category.id_comp, coslice.map_π, Category.comp_id]
  let e := pullbackMapIso (asIso (coslice.π (j ≫ q))) (Iso.refl (coslice (q ≫ p)))
    (asIso (coslice.π (j ≫ q ≫ p))) hw₁ hw₂
  have hfac : coslice.restrictionMap j p q ≫ e.hom =
      Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h := by
    apply Limits.pullback.hom_ext
    · dsimp [e, pullbackMapIso]
      rw [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_fst,
        coslice.restrictionMap_fst_assoc, coslice.map_π, Category.comp_id]
    · dsimp [e, pullbackMapIso]
      rw [Category.assoc, Limits.pullback.lift_snd, Limits.pullback.lift_snd,
        coslice.restrictionMap_snd_assoc, Category.comp_id]
  rw [← hfac]
  infer_instance

namespace coslice

/-- Instance form of the `L = ⊥` specialization `coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))`.
-/
instance instLeftFibrationPullbackLiftπ (p : X ⟶ S) [InnerFibration p] (q : K ⟶ X)
    (h : coslice.π q ≫ p = coslice.map (𝟙 K) p (by simp) ≫ coslice.π (q ≫ p) :=
      by rw [coslice.map_π]) :
    LeftFibration
      (Limits.pullback.lift (coslice.π q) (coslice.map (𝟙 K) p (by simp)) h :
        coslice q ⟶ Limits.pullback p (coslice.π (q ≫ p))) :=
  coslice.leftFibration_pullbackLift_π p q h

end coslice

end RelativeSliceCoslice

/-! ### Special outer horn characterization of cartesian and cocartesian edges -/

section SpecialOuterHorn

private noncomputable def horn₁₀Iso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) where
  hom := horn.ι 0 1 (by decide)
  inv := stdSimplex.isTerminalObj₀.from _
  hom_inv_id := stdSimplex.ext₀
  inv_hom_id := horn.hom_ext' fun j hj ↦ by
    obtain rfl : j = 1 := by fin_cases j <;> simp_all
    rw [← Category.assoc, stdSimplex.ext₀ (f := horn.ι 0 1 (by decide) ≫ _) (g := 𝟙 Δ[0]),
      Category.id_comp, Category.comp_id]

private lemma rlp_restrictionMap_δ_one_iff_horn₁₀ {X S : SSet.{u}} (p : X ⟶ S) (σ : Δ[1] ⟶ X) :
    (monomorphisms SSet.{u}).rlp (coslice.restrictionMap (stdSimplex.δ 1) p σ) ↔
      (monomorphisms SSet.{u}).rlp (coslice.restrictionMap Λ[1, 0].ι p σ) := by
  let e : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) := horn₁₀Iso
  have hei : e.hom ≫ Λ[1, 0].ι = stdSimplex.δ 1 := horn.ι_ι 0 1 (by decide)
  have heinv : e.inv ≫ stdSimplex.δ 1 = Λ[1, 0].ι := by rw [← hei, e.inv_hom_id_assoc]
  let mkIso {Y : SSet.{u}} (τ : Δ[1] ⟶ Y) :
      coslice (stdSimplex.δ 1 ≫ τ) ≅ coslice (Λ[1, 0].ι ≫ τ) :=
    { hom := coslice.map e.inv (𝟙 Y) (by rw [Category.comp_id, ← Category.assoc, heinv])
      inv := coslice.map e.hom (𝟙 Y) (by rw [Category.comp_id, ← Category.assoc, hei])
      hom_inv_id := coslice.hom_ext (by
        rw [coslice.map_comp, ← Category.id_comp (coslice.map _ _ _),
          coslice.homEquiv_comp_map_coe]; simp)
      inv_hom_id := coslice.hom_ext (by
        rw [coslice.map_comp, ← Category.id_comp (coslice.map _ _ _),
          coslice.homEquiv_comp_map_coe]; simp) }
  have hw₁ : coslice.map (p := stdSimplex.δ 1 ≫ σ) (q := stdSimplex.δ 1 ≫ σ ≫ p)
      (𝟙 Δ[0]) p (by simp) ≫ (mkIso (σ ≫ p)).hom =
      (mkIso σ).hom ≫ coslice.map (p := Λ[1, 0].ι ≫ σ) (q := Λ[1, 0].ι ≫ σ ≫ p)
        (𝟙 _) p (by simp) := by
    dsimp [mkIso]; rw [coslice.map_comp, coslice.map_comp]; congr 1
  have hw₂ : coslice.map (p := σ ≫ p) (q := stdSimplex.δ 1 ≫ σ ≫ p)
      (stdSimplex.δ 1) (𝟙 S) (by simp) ≫ (mkIso (σ ≫ p)).hom =
      (Iso.refl _).hom ≫ coslice.map (p := σ ≫ p) (q := Λ[1, 0].ι ≫ σ ≫ p)
        Λ[1, 0].ι (𝟙 S) (by simp) := by
    dsimp [mkIso]; rw [Category.id_comp, coslice.map_comp]; congr 1
  let eb := pullbackMapIso (mkIso σ) (Iso.refl _) (mkIso (σ ≫ p)) hw₁ hw₂
  refine (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (Arrow.isoMk (Iso.refl _) eb ?_)
  dsimp [eb, pullbackMapIso, mkIso]
  apply Limits.pullback.hom_ext
  · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_fst,
      coslice.restrictionMap_fst_assoc, coslice.restrictionMap_fst, coslice.map_comp]
    congr 1; exact heinv.symm
  · rw [Category.id_comp, Category.assoc, Limits.pullback.lift_snd,
      coslice.restrictionMap_snd_assoc, coslice.restrictionMap_snd, Category.comp_id]

private lemma hasLiftingProperty_boundary_restrictionMap_horn₁₀_iff
    {X S : SSet.{u}} {x y : X _⦋0⦌} (f : X.Edge x y) (p : X ⟶ S) (N n : ℕ)
    (hNn : 1 + n + 1 = N) (H : Finset.card {(0 : Fin (N + 1)), 0, 1} ≤ N) :
    HasLiftingProperty ∂Δ[n].ι (coslice.restrictionMap Λ[1, 0].ι p (yonedaEquiv.symm f.edge)) ↔
      ∀ (σ₀ : (Λ[N, 0] : SSet.{u}) ⟶ X) (τ : Δ[N] ⟶ S),
        σ₀ ≫ p = Λ[N, 0].ι ≫ τ →
        σ₀.app _ (horn.edge N 0 0 1 (Fin.zero_le _) H) = f.edge →
        ∃ σ : Δ[N] ⟶ X, Λ[N, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  subst hNn
  let σf : Δ[1] ⟶ X := yonedaEquiv.symm f.edge
  let E := join.stdSimplexIso.{u} 1 n
  let U := Subcomplex.unionJoin (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]
  have hU : U.preimage E.inv = Λ[1 + n + 1, 0] := by
    rw [join.preimage_unionJoin_horn_boundary n one_ne_zero 0, Fin.castLE_zero]
  let I := Subcomplex.isoOfPreimageEq E hU
  have hpush := Subcomplex.unionJoin.isPushout (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]
  have hedge : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom) =
      horn.edge (1 + n + 1) 0 0 1 (Fin.zero_le _) H :=
    injective_of_mono (Subcomplex.ι.{u} Λ[1 + n + 1, 0] |>.app _) (by
      rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι E hU,
        Subcomplex.unionJoin.ι₂_ι_assoc, join.inl_map_assoc, Category.id_comp]
      exact join.yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge n)
  constructor
  · intro hlift σ₀ τ hcomm hf₀
    let b₁' : join (Λ[1, 0] : SSet.{u}) Δ[n] ⟶ X :=
      Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫ σ₀
    let a' : join Δ[1] (∂Δ[n] : SSet.{u}) ⟶ X :=
      Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫ σ₀
    let b₂' : join Δ[1] Δ[n] ⟶ S := E.hom ≫ τ
    have ha' : join.inl Δ[1] _ ≫ a' = σf := yonedaEquiv.injective (by
      dsimp [a', σf]
      rw [Equiv.apply_symm_apply,
        show join.inl Δ[1] (∂Δ[n] : SSet.{u}) ≫
            Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫ σ₀ =
          (join.inl Δ[1] _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom) ≫ σ₀
          by simp only [Category.assoc],
        yonedaEquiv_comp, hedge, hf₀])
    have hb₁' : join.inl _ Δ[n] ≫ b₁' = Λ[1, 0].ι ≫ σf := by
      calc join.inl _ Δ[n] ≫ b₁'
          = join.inl _ (∂Δ[n] : SSet.{u}) ≫ join.map (𝟙 _) ∂Δ[n].ι ≫ b₁' := by
              rw [join.inl_map_assoc, Category.id_comp]
        _ = join.inl _ _ ≫ join.map Λ[1, 0].ι (𝟙 _) ≫ a' := by rw [hpush.w_assoc]
        _ = Λ[1, 0].ι ≫ σf := by rw [join.inl_map_assoc, ha']
    have hb₂' : join.inl Δ[1] Δ[n] ≫ b₂' = σf ≫ p := by
      calc join.inl Δ[1] Δ[n] ≫ E.hom ≫ τ
          = join.inl Δ[1] (∂Δ[n] : SSet.{u}) ≫ join.map (𝟙 _) ∂Δ[n].ι ≫ E.hom ≫ τ := by
              rw [join.inl_map_assoc, Category.id_comp]
        _ = join.inl Δ[1] _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ E.hom ≫ τ := by
              rw [Subcomplex.unionJoin.ι₂_ι_assoc]
        _ = join.inl Δ[1] _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫
              Λ[1 + n + 1, 0].ι ≫ τ := by
              rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU]
        _ = σf ≫ p := by dsimp [a'] at ha'; rw [← hcomm, ← ha']; simp only [Category.assoc]
    let a : (∂Δ[n] : SSet.{u}) ⟶ coslice σf := coslice.homEquiv.symm ⟨a', ha'⟩
    let b₁ : Δ[n] ⟶ coslice (Λ[1, 0].ι ≫ σf) := coslice.homEquiv.symm ⟨b₁', hb₁'⟩
    let b₂ : Δ[n] ⟶ coslice (σf ≫ p) := coslice.homEquiv.symm ⟨b₂', hb₂'⟩
    obtain ⟨hb₁₂, sq⟩ := coslice.commSq_restrictionMap_mk (j := ∂Δ[n].ι) a b₁ b₂
      (by
        dsimp [b₁, b₂, b₁', b₂']
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, hcomm,
          Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU, Subcomplex.unionJoin.ι₁_ι_assoc])
      (by
        dsimp [a, b₁]
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (hpush.w_assoc _).symm)
      (by
        dsimp [a, b₂, a', b₂']
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, hcomm,
          Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU, Subcomplex.unionJoin.ι₂_ι_assoc])
    let l' := (coslice.homEquiv sq.lift).1
    have hl := coslice.sq_restrictionMap_unpack
      (⟨sq.fac_right.trans (Category.id_comp _).symm⟩ :
        CommSq sq.lift (𝟙 Δ[n]) (coslice.restrictionMap Λ[1, 0].ι p σf)
          (Limits.pullback.lift b₁ b₂ hb₁₂))
    have hl₁ : Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ l' = b₁' := by
      rw [Subcomplex.unionJoin.ι₁_ι_assoc]; simpa [b₁, l'] using hl.1.symm
    have hl₂ : Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ l' = a' := by
      have h := congrArg (fun F ↦ (coslice.homEquiv F).1) sq.fac_left
      rwa [coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
        ← Subcomplex.unionJoin.ι₂_ι_assoc] at h
    have hUl : U.ι ≫ l' = I.hom ≫ σ₀ := hpush.hom_ext hl₁ hl₂
    have hlp : l' ≫ p = E.hom ≫ τ := by simpa [b₂, b₂', l'] using hl.2.2
    exact ⟨E.inv ≫ l',
      by rw [← Subcomplex.isoOfPreimageEq_inv_ι_assoc E hU, hUl, I.inv_hom_id_assoc],
      by rw [Category.assoc, hlp, E.inv_hom_id_assoc]⟩
  · intro Hfill
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨hw, hcond, hsnd⟩ := coslice.sq_restrictionMap_unpack sq
    let u := hpush.desc (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1
      (coslice.homEquiv a).1 hw
    let σ₀ : (Λ[1 + n + 1, 0] : SSet.{u}) ⟶ X := I.inv ≫ u
    let τ : Δ[1 + n + 1] ⟶ S := E.inv ≫ (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1
    have hup : u ≫ p = U.ι ≫ (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 :=
      hpush.hom_ext (by rw [IsPushout.inl_desc_assoc, Subcomplex.unionJoin.ι₁_ι_assoc, hcond])
        (by rw [IsPushout.inr_desc_assoc, Subcomplex.unionJoin.ι₂_ι_assoc, hsnd])
    have hcomm : σ₀ ≫ p = Λ[1 + n + 1, 0].ι ≫ τ := by
      dsimp [σ₀, τ]; rw [Category.assoc, hup, ← Subcomplex.isoOfPreimageEq_inv_ι_assoc E hU]
    have hf₀ : σ₀.app _ (horn.edge (1 + n + 1) 0 0 1 (Fin.zero_le _) H) = f.edge := by
      rw [← hedge, ← yonedaEquiv_comp]
      dsimp [σ₀, u]
      have hsimp : (join.inl Δ[1] (∂Δ[n] : SSet.{u}) ≫
            Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom) ≫
            I.inv ≫ hpush.desc _ (coslice.homEquiv a).1 hw =
          join.inl Δ[1] _ ≫ (coslice.homEquiv a).1 := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, IsPushout.inr_desc]
      rw [hsimp, (coslice.homEquiv a).2, Equiv.apply_symm_apply]
    obtain ⟨σ, hσ₁, hσ₂⟩ := Hfill σ₀ τ hcomm hf₀
    let l' : join Δ[1] Δ[n] ⟶ X := E.hom ≫ σ
    have hUl : U.ι ≫ l' = u := by
      dsimp [l', σ₀] at hσ₁ ⊢
      rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU, hσ₁, I.hom_inv_id_assoc]
    have h₁ : join.map Λ[1, 0].ι (𝟙 Δ[n]) ≫ l' =
        (coslice.homEquiv (b ≫ Limits.pullback.fst _ _)).1 := by
      rw [← Subcomplex.unionJoin.ι₁_ι_assoc, hUl, IsPushout.inl_desc]
    have h₂ : join.map (𝟙 Δ[1]) ∂Δ[n].ι ≫ l' = (coslice.homEquiv a).1 := by
      rw [← Subcomplex.unionJoin.ι₂_ι_assoc, hUl, IsPushout.inr_desc]
    have h₃ : l' ≫ p = (coslice.homEquiv (b ≫ Limits.pullback.snd _ _)).1 := by
      dsimp [l', τ] at hσ₂ ⊢; rw [Category.assoc, hσ₂, E.hom_inv_id_assoc]
    refine ⟨⟨cosliceLiftStructOfJoin sq l' ?_ h₁ h₂ h₃⟩⟩
    calc join.inl _ _ ≫ l'
        = join.inl _ _ ≫ join.map (𝟙 Δ[1]) ∂Δ[n].ι ≫ l' := by
            rw [join.inl_map_assoc, Category.id_comp]
      _ = σf := by rw [h₂, (coslice.homEquiv a).2]

/-- **Special Initial Outer Horn Characterization of Cocartesian Edges**: for any morphism
`p : X ⟶ S` of simplicial sets (with no fibrancy assumptions on `p`, `X`, or `S`) and any edge
`f : X.Edge x y`, `f` is `p`-cocartesian if and only if every commutative square from
`Λ[n + 2, 0].ι` to `p` whose initial `(0, 1)`-edge equals `f.edge` admits a diagonal filler. -/
theorem Edge.isCocartesian_iff_hornFilling_zero {X S : SSet.{u}} {x y : X _⦋0⦌}
    (f : X.Edge x y) (p : X ⟶ S) :
    f.IsCocartesian p ↔
      ∀ (n : ℕ) (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
        σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ →
        σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) = f.edge →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  rw [f.isCocartesian_iff p, rlp_restrictionMap_δ_one_iff_horn₁₀, rlp_monomorphisms]
  refine ⟨fun h n ↦ (hasLiftingProperty_boundary_restrictionMap_horn₁₀_iff f p (n + 2) n
    (by omega) (by simp)).1 (h _ ⟨n⟩), ?_⟩
  rintro h _ _ _ ⟨n⟩
  exact (hasLiftingProperty_boundary_restrictionMap_horn₁₀_iff f p (n + 2) n
    (by omega) (by simp)).2 (h n)

/-- **Special Final Outer Horn Characterization of Cartesian Edges**: for any morphism `p : X ⟶ S`
of simplicial sets and any edge `f : X.Edge x y`, `f` is `p`-cartesian if and only if every
commutative square from `Λ[n + 2, Fin.last (n + 2)].ι` to `p` whose final `(n + 1, n + 2)`-edge
equals `f.edge` admits a diagonal filler. -/
theorem Edge.isCartesian_iff_hornFilling_last {X S : SSet.{u}} {x y : X _⦋0⦌}
    (f : X.Edge x y) (p : X ⟶ S) :
    f.IsCartesian p ↔
      ∀ (n : ℕ) (σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
        σ₀ ≫ p = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ →
        σ₀.app _ (horn.edge (n + 2) (Fin.last (n + 2))
          (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
          (Fin.le_last _) (by simp)) = f.edge →
        ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, Fin.last (n + 2)].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  rw [← Edge.isCocartesian_opEquiv_iff f p, Edge.isCocartesian_iff_hornFilling_zero]
  have hedge_op (n : ℕ) (σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X) :
      ((horn.opIsoLast (n + 2)).inv ≫ opFunctor.map σ₀).app (op ⦋1⦌)
        (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)) =
        X.opObjEquiv.symm (σ₀.app (op ⦋1⦌) (horn.edge (n + 2) (Fin.last (n + 2))
          (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp))) := by
    rw [NatTrans.comp_app_apply, horn.opIsoLast_inv_app_edge (n + 2) 0 1 (Fin.zero_le _) (by simp)
        (by
          have h0 : (0 : Fin (n + 3)).rev = Fin.last (n + 2) := rfl
          have h1 : (1 : Fin (n + 3)).rev = (Fin.last (n + 1)).castSucc := rfl
          rw [h0, h1]; simp),
      opFunctor_map, Equiv.apply_symm_apply]
    rfl
  constructor
  · intro H n σ₀ τ hcomm hf₀
    let σ₀' : (Λ[n + 2, 0] : SSet.{u}) ⟶ X.op := (horn.opIsoLast (n + 2)).inv ≫ opFunctor.map σ₀
    let τ' : Δ[n + 2] ⟶ S.op := (stdSimplex.opIso ⦋n + 2⦌).inv ≫ opFunctor.map τ
    obtain ⟨σ', hσ'₁, hσ'₂⟩ := H n σ₀' τ'
      (by dsimp [σ₀', τ']; rw [Category.assoc, ← opFunctor.map_comp, hcomm, opFunctor.map_comp,
        horn.opIsoLast_inv_opFunctor_map_ι_assoc])
      (by rw [hedge_op, hf₀, Edge.opEquiv_edge])
    refine ⟨opFunctor.preimage ((stdSimplex.opIso ⦋n + 2⦌).hom ≫ σ'),
      opFunctor.map_injective ?_, opFunctor.map_injective ?_⟩
    · rw [opFunctor.map_comp, Functor.map_preimage, ← Category.assoc,
        ← horn.opIsoLast_hom_ι, Category.assoc, hσ'₁]; simp [σ₀']
    · rw [opFunctor.map_comp, Functor.map_preimage, Category.assoc, hσ'₂]; simp [τ']
  · intro H n σ₀' τ' hcomm' hf₀'
    let σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X :=
      opFunctor.preimage ((horn.opIsoLast (n + 2)).hom ≫ σ₀')
    let τ : Δ[n + 2] ⟶ S := opFunctor.preimage ((stdSimplex.opIso ⦋n + 2⦌).hom ≫ τ')
    have hσ₀' : (horn.opIsoLast (n + 2)).inv ≫ opFunctor.map σ₀ = σ₀' := by simp [σ₀]
    obtain ⟨σ, hσ₁, hσ₂⟩ := H n σ₀ τ
      (opFunctor.map_injective (by
        dsimp [σ₀, τ]
        rw [opFunctor.map_comp, opFunctor.map_comp, Functor.map_preimage, Functor.map_preimage,
          Category.assoc, hcomm', horn.opIsoLast_hom_ι_assoc]))
      (X.opObjEquiv.symm.injective (by rw [← hedge_op, hσ₀', hf₀', Edge.opEquiv_edge]))
    exact ⟨(stdSimplex.opIso ⦋n + 2⦌).inv ≫ opFunctor.map σ,
      by rw [← horn.opIsoLast_inv_opFunctor_map_ι_assoc, ← opFunctor.map_comp, hσ₁, hσ₀'],
      by rw [Category.assoc, ← opFunctor.map_comp, hσ₂]; simp [τ]⟩

end SpecialOuterHorn

/-! ### Equivalences in inner fibrations over quasicategories -/

section EquivalencesInnerFibration

private lemma hornFilling_zero_of_isEquivalence_aux {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] [Quasicategory S] (N : ℕ) (hN : 2 ≤ N)
    {σ₀ : (Λ[N, 0] : SSet.{u}) ⟶ X} {τ : Δ[N] ⟶ S}
    (hcomm : σ₀ ≫ p = Λ[N, 0].ι ≫ τ) (H : Finset.card {(0 : Fin (N + 1)), 0, 1} ≤ N)
    (h : (Edge.mk' (σ₀.app _ (horn.edge N 0 0 1 (Fin.zero_le _) H))).IsEquivalence) :
    ∃ σ : Δ[N] ⟶ X, Λ[N, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 + n + 1 := ⟨N - 2, by omega⟩
  let E := join.stdSimplexIso.{u} 1 n
  let U := Subcomplex.unionJoin (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]
  have hU : U.preimage E.inv = Λ[1 + n + 1, 0] := by
    rw [join.preimage_unionJoin_horn_boundary n one_ne_zero 0, Fin.castLE_zero]
  let I := Subcomplex.isoOfPreimageEq E hU
  have hpush := Subcomplex.unionJoin.isPushout (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex) ∂Δ[n]
  let a := Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫ σ₀
  let b := Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫ σ₀
  let q := join.inr _ _ ≫ a
  let c := E.hom ≫ τ
  have hw : join.map (𝟙 _) ∂Δ[n].ι ≫ a = join.map Λ[1, 0].ι (𝟙 _) ≫ b := hpush.w_assoc _
  have hb : join.inr _ _ ≫ b = ∂Δ[n].ι ≫ q := by
    calc join.inr _ _ ≫ b
        = join.inr _ _ ≫ join.map Λ[1, 0].ι (𝟙 _) ≫ b := by
            rw [join.inr_map_assoc, Category.id_comp]
      _ = ∂Δ[n].ι ≫ q := by rw [← hw, join.inr_map_assoc]
  have hc : join.inr _ _ ≫ c = q ≫ p := by
    calc join.inr Δ[1] Δ[n] ≫ E.hom ≫ τ
        = join.inr (Λ[1, 0] : SSet.{u}) Δ[n] ≫ join.map Λ[1, 0].ι (𝟙 Δ[n]) ≫ E.hom ≫ τ := by
            rw [join.inr_map_assoc, Category.id_comp]
      _ = join.inr _ Δ[n] ≫ Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ E.hom ≫ τ := by
            rw [Subcomplex.unionJoin.ι₁_ι_assoc]
      _ = join.inr _ Δ[n] ≫ Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ I.hom ≫
            Λ[1 + n + 1, 0].ι ≫ τ := by
            rw [← Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU]
      _ = q ≫ p := by dsimp [q, a]; rw [← hcomm]; simp only [Category.assoc]
  let A : (Λ[1, 0] : SSet.{u}) ⟶ slice q := slice.homEquiv.symm ⟨a, rfl⟩
  let B₁ : Δ[1] ⟶ slice (∂Δ[n].ι ≫ q) := slice.homEquiv.symm ⟨b, hb⟩
  let B₂ : Δ[1] ⟶ slice (q ≫ p) := slice.homEquiv.symm ⟨c, hc⟩
  obtain ⟨hB₁₂, sq⟩ := slice.commSq_restrictionMap_mk (j := Λ[1, 0].ι) A B₁ B₂
    (by
      dsimp [B₁, B₂, b, c]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, hcomm,
        Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU, Subcomplex.unionJoin.ι₂_ι_assoc])
    (by dsimp [A, B₁]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hw])
    (by
      dsimp [A, B₂, a, c]
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, Category.assoc, hcomm,
        Subcomplex.isoOfPreimageEq_hom_ι_assoc E hU, Subcomplex.unionJoin.ι₁_ι_assoc])
  have hedge : yonedaEquiv (join.inl _ _ ≫ Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ I.hom) =
      horn.edge (1 + n + 1) 0 0 1 (Fin.zero_le _) H :=
    injective_of_mono (Subcomplex.ι.{u} Λ[1 + n + 1, 0] |>.app _) (by
      rw [← yonedaEquiv_comp, Category.assoc, Category.assoc, Subcomplex.isoOfPreimageEq_hom_ι E hU,
        Subcomplex.unionJoin.ι₂_ι_assoc, join.inl_map_assoc, Category.id_comp]
      exact join.yonedaEquiv_inl_comp_stdSimplexIso_hom_eq_edge n)
  have : RightFibration
      (Limits.pullback.fst
        (slice.map (p := ∂Δ[n].ι ≫ q) (q := ∂Δ[n].ι ≫ q ≫ p) (𝟙 _) p (by simp))
        (slice.map (p := q ≫ p) (q := ∂Δ[n].ι ≫ q ≫ p) ∂Δ[n].ι (𝟙 S) (by simp))) := by
    have : RightFibration
        (slice.map (p := q ≫ p) (q := ∂Δ[n].ι ≫ q ≫ p) ∂Δ[n].ι (𝟙 S) (by simp)) :=
      inferInstanceAs (RightFibration (slice.map ∂Δ[n].ι (𝟙 S) (by simp) :
        slice (q ≫ p) ⟶ slice (∂Δ[n].ι ≫ (q ≫ p))))
    exact RightFibration.of_isPullback (IsPullback.of_hasPullback _ _).flip
  let πP := Limits.pullback.fst
      (slice.map (p := ∂Δ[n].ι ≫ q) (q := ∂Δ[n].ι ≫ q ≫ p) (𝟙 _) p (by simp))
      (slice.map (p := q ≫ p) (q := ∂Δ[n].ι ≫ q ≫ p) ∂Δ[n].ι (𝟙 S) (by simp)) ≫
    slice.π (∂Δ[n].ι ≫ q)
  have : Quasicategory (Limits.pullback
      (slice.map (p := ∂Δ[n].ι ≫ q) (q := ∂Δ[n].ι ≫ q ≫ p) (𝟙 _) p (by simp))
      (slice.map (p := q ≫ p) (q := ∂Δ[n].ι ≫ q ≫ p) ∂Δ[n].ι (𝟙 S) (by simp))) :=
    quasicategory_of_innerFibration πP
  have hB : (Edge.mk' (yonedaEquiv (Limits.pullback.lift B₁ B₂ hB₁₂))).IsEquivalence := by
    refine (Edge.isEquivalence_map_iff_of_rightFibration πP _).1
      ((Edge.isEquivalence_iff_of_edge_eq ?_).1 h)
    rw [Edge.mk'_edge, Edge.map_edge, Edge.mk'_edge, ← yonedaEquiv_comp]
    dsimp [B₁, πP]
    rw [Limits.pullback.lift_fst_assoc, slice.comp_π, Equiv.apply_symm_apply, ← hedge,
      ← yonedaEquiv_comp]
    simp only [b, Category.assoc]
  have := RightFibration.hasLift_of_isEquivalence (slice.restrictionMap ∂Δ[n].ι p q) sq hB
  let l' := (slice.homEquiv sq.lift).1
  have hl := slice.sq_restrictionMap_unpack
    (⟨sq.fac_right.trans (Category.id_comp _).symm⟩ :
      CommSq sq.lift (𝟙 Δ[1]) (slice.restrictionMap ∂Δ[n].ι p q)
        (Limits.pullback.lift B₁ B₂ hB₁₂))
  have hl₁ : Subcomplex.unionJoin.ι₁ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ l' = a := by
    have h := congrArg (fun F ↦ (slice.homEquiv F).1) sq.fac_left
    rwa [slice.homEquiv_comp_coe, Equiv.apply_symm_apply, ← Subcomplex.unionJoin.ι₁_ι_assoc] at h
  have hl₂ : Subcomplex.unionJoin.ι₂ Λ[1, 0] ∂Δ[n] ≫ U.ι ≫ l' = b := by
    rw [Subcomplex.unionJoin.ι₂_ι_assoc]; simpa [B₁, l'] using hl.1.symm
  have hUl : U.ι ≫ l' = I.hom ≫ σ₀ := hpush.hom_ext hl₁ hl₂
  have hlp : l' ≫ p = E.hom ≫ τ := by simpa [B₂, c, l'] using hl.2.2
  exact ⟨E.inv ≫ l',
    by rw [← Subcomplex.isoOfPreimageEq_inv_ι_assoc E hU, hUl, I.inv_hom_id_assoc],
    by rw [Category.assoc, hlp, E.inv_hom_id_assoc]⟩

/-- **Relative Special Initial Outer Horn Lifting**: an inner fibration `p : X ⟶ S` over a
quasicategory `S` lifts every commutative square from `Λ[n + 2, 0].ι` to `p` whose `(0, 1)`-edge is
an equivalence in `X`. -/
theorem InnerFibration.hornFilling_zero_of_isEquivalence {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] [Quasicategory S] {n : ℕ}
    {σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X} {τ : Δ[n + 2] ⟶ S}
    (hcomm : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ)
    (h : (Edge.mk' (σ₀.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by simp)))).IsEquivalence) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ :=
  hornFilling_zero_of_isEquivalence_aux p (n + 2) (by omega) hcomm _ h

/-- In the total space of an inner fibration `p : X ⟶ S` over a quasicategory `S`, every
equivalence `f` in `X` is `p`-cocartesian. -/
theorem Edge.IsEquivalence.isCocartesian {X S : SSet.{u}} [Quasicategory S]
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : f.IsEquivalence) (p : X ⟶ S) [InnerFibration p] :
    f.IsCocartesian p :=
  (Edge.isCocartesian_iff_hornFilling_zero f p).2 fun _ _ _ hcomm hf₀ ↦
    InnerFibration.hornFilling_zero_of_isEquivalence p hcomm
      ((Edge.isEquivalence_iff_of_edge_eq (e := Edge.mk' _) (e' := f)
        (by rw [Edge.mk'_edge, hf₀])).2 hf)

/-- In the total space of an inner fibration `p : X ⟶ S` over a quasicategory `S`, every
equivalence `f` in `X` is `p`-cartesian. -/
theorem Edge.IsEquivalence.isCartesian {X S : SSet.{u}} [Quasicategory S]
    {x y : X _⦋0⦌} {f : X.Edge x y} (hf : f.IsEquivalence) (p : X ⟶ S) [InnerFibration p] :
    f.IsCartesian p :=
  (Edge.isCocartesian_opEquiv_iff f p).1
    (((Edge.isEquivalence_opEquiv_iff f).2 hf).isCocartesian (opFunctor.map p))

/-- **Relative Special Final Outer Horn Lifting**: an inner fibration `p : X ⟶ S` over a
quasicategory `S` lifts every commutative square from `Λ[n + 2, Fin.last (n + 2)].ι` to `p` whose
final `(n + 1, n + 2)`-edge is an equivalence in `X`. -/
theorem InnerFibration.hornFilling_last_of_isEquivalence {X S : SSet.{u}} (p : X ⟶ S)
    [InnerFibration p] [Quasicategory S] {n : ℕ}
    {σ₀ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X} {τ : Δ[n + 2] ⟶ S}
    (hcomm : σ₀ ≫ p = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ)
    (h : (Edge.mk' (σ₀.app _ (horn.edge (n + 2) (Fin.last (n + 2))
      (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2))
      (Fin.le_last _) (by simp)))).IsEquivalence) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, Fin.last (n + 2)].ι ≫ σ = σ₀ ∧ σ ≫ p = τ :=
  (Edge.isCartesian_iff_hornFilling_last
    (Edge.mk' (σ₀.app _ (horn.edge (n + 2) (Fin.last (n + 2))
      (Fin.castSucc (Fin.last (n + 1))) (Fin.last (n + 2)) (Fin.le_last _) (by simp)))) p).1
    (h.isCartesian p) n σ₀ τ hcomm rfl

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-cartesian if and only if `f` is an equivalence in
`X`. -/
theorem Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCartesian p ↔ f.IsEquivalence := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact ⟨fun hf ↦ hf.isEquivalence_of_isEquivalence_map he, fun hf ↦ hf.isCartesian p⟩

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-cocartesian if and only if `f` is an equivalence in
`X`. -/
theorem Edge.isCocartesian_iff_isEquivalence_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCocartesian p ↔ f.IsEquivalence := by
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact ⟨fun hf ↦ hf.isEquivalence_of_isEquivalence_map he, fun hf ↦ hf.isCocartesian p⟩

/-- For an inner fibration `p : X ⟶ S` over a quasicategory `S` and an edge `f` of `X` whose image
`f.map p` is an equivalence in `S`, `f` is `p`-cartesian if and only if `f` is `p`-cocartesian. -/
theorem Edge.isCartesian_iff_isCocartesian_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) : f.IsCartesian p ↔ f.IsCocartesian p :=
  (Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map p he).trans
    (Edge.isCocartesian_iff_isEquivalence_of_isEquivalence_map p he).symm

/-- **Three-Way Equivalence for Edges over Base Equivalences**: for an inner fibration `p : X ⟶ S`
over a quasicategory `S` and an edge `f` of `X` whose image `f.map p` is an equivalence in `S`,
being an equivalence in `X`, being `p`-cartesian, and being `p`-cocartesian are equivalent. -/
theorem Edge.isEquivalence_tfae_of_isEquivalence_map {X S : SSet.{u}}
    (p : X ⟶ S) [InnerFibration p] [Quasicategory S] {x y : X _⦋0⦌} {f : X.Edge x y}
    (he : (f.map p).IsEquivalence) :
    List.TFAE [f.IsEquivalence, f.IsCartesian p, f.IsCocartesian p] := by
  tfae_have 2 ↔ 1 := Edge.isCartesian_iff_isEquivalence_of_isEquivalence_map p he
  tfae_have 3 ↔ 1 := Edge.isCocartesian_iff_isEquivalence_of_isEquivalence_map p he
  tfae_finish

end EquivalencesInnerFibration

end SSet

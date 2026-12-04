module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.Recollement
public import PaperLib.CategoryTheory.Triangulated.IdealCotorsionPair

/-!
# Toda Brackets of Morphism Ideals and Recollement Ideal Calculus

This module develops the Breaz–Modoi Toda bracket `todaBracket I J` of two-sided morphism ideals in
a pretriangulated category, proves the Breaz–Modoi completeness theorem for Toda brackets of
precovering ideals and complete ideal cotorsion pairs in triangulated categories, establishes
adjoint transport of phantom orthogonals and complete ideal cotorsion pairs along shift-commuting
additive adjunctions, and derives the morphism-ideal calculus (round-trip, cross-functor vanishing,
vanishing-product, orthogonal-transport, and gluing identities) for triangulated recollements.

## Main declarations

- `CategoryTheory.Triangulated.todaBracket`, `mem_todaBracket_hom_iff`: bundled two-sided morphism
  ideal `⟨I, J⟩` in a pretriangulated category, with monotonicity (`todaBracket_mono`), join lower
  bounds (`le_todaBracket_left`, `le_todaBracket_right`, `sup_le_todaBracket`), boundary identities
  (`todaBracket_bot_left`, `todaBracket_bot_right`, `todaBracket_top_left`,
  `todaBracket_top_right`), and triangulated functor transport (`todaBracket_comap_le`,
  `mapIdeal_todaBracket_le`).
- `CategoryTheory.Triangulated.mul_rightOrthogonal_le_rightOrthogonal_todaBracket`,
  `todaBracket_le_leftOrthogonal_mul`, `IsPrecovering.todaBracket`,
  `IsSpecialPrecovering.todaBracket`, `rightOrthogonal_todaBracket_eq_mul`,
  `IsCompleteIdealCotorsionPair.todaBracket`, `todaBracket_assoc_of_isPrecovering`,
  `IsCompleteIdealCotorsionPair.todaBracket_self_eq_iff`: the Breaz–Modoi Toda bracket completeness
  theorem, associativity on precovering ideals, and idempotence criterion.
- `CategoryTheory.Triangulated.rightOrthogonal_mapIdeal_of_adjunction`,
  `leftOrthogonal_mapIdeal_of_adjunction`,
  `IsCompleteIdealCotorsionPair.mapIdeal_of_adjunction`: transport of phantom orthogonals and
  complete ideal cotorsion pairs along shift-commuting additive adjunctions.
- `CategoryTheory.Triangulated.Recollement.iLowerStarCompIStarIso`,
  `iLowerStarCompIShriekIso`, `jShriekCompJStarIso`, `jLowerStarCompJStarIso`,
  `hom_jShriek_iLowerStar_eq_zero`, `hom_iLowerStar_jLowerStar_eq_zero`,
  `mapIdeal_iStar_mapIdeal_iLowerStar`, `mapIdeal_iShriek_mapIdeal_iLowerStar`,
  `mapIdeal_jStar_mapIdeal_jShriek`, `mapIdeal_jStar_mapIdeal_jLowerStar`,
  `comap_iLowerStar_mapIdeal_iLowerStar`, `comap_jShriek_mapIdeal_jShriek`,
  `comap_jLowerStar_mapIdeal_jLowerStar`, `mapIdeal_jStar_mapIdeal_iLowerStar`,
  `mapIdeal_iStar_mapIdeal_jShriek`, `mapIdeal_iShriek_mapIdeal_jLowerStar`,
  `mul_mapIdeal_iLowerStar_jShriek`, `mul_mapIdeal_jLowerStar_iLowerStar`,
  `isCompleteIdealCotorsionPair_todaBracket_iLowerStar_jShriek`,
  `isCompleteIdealCotorsionPair_todaBracket_jShriek_iLowerStar`: morphism-ideal calculus and glued
  complete ideal cotorsion pairs for triangulated recollements.
- `CategoryTheory.Triangulated.todaBracket_bot_ne_todaBracket_top_derivedRat`,
  `CategoryTheory.Triangulated.Recollement.mapIdeal_iLowerStar_top_ne_bot_prod_derivedRat`,
  `CategoryTheory.Triangulated.Recollement.mapIdeal_jShriek_top_ne_bot_prod_derivedRat`,
  `Recollement.mul_mapIdeal_iLowerStar_jShriek_top_prod_derivedRat`,
  `Recollement.isCompleteIdealCotorsionPair_todaBracket_prod_derivedRat`:
  concrete nontrivial witnesses on `DerivedCategory (ModuleCat.{0} ℚ)` and its product recollement.
-/

@[expose] public section

universe v u v₁ u₁ v₂ u₂ v₃ u₃

namespace CategoryTheory.Triangulated

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TauCeti
open TauCeti.MorphismIdeal
open scoped ZeroObject

/-! ### Toda bracket of two-sided morphism ideals -/

section TodaBracket

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- The **Toda bracket** `todaBracket I J` of two two-sided morphism ideals `I` and `J` in a
pretriangulated category `T`: the two-sided morphism ideal of morphisms `ξ : F ⟶ K` admitting a
factorization `ξ = ξ₁ ≫ ξ₂` through the middle vertex `C₀` of a distinguished triangle
`A ──a──▶ C₀ ──b──▶ B ──c──▶ A⟦1⟧` such that `a ≫ ξ₂ ∈ I` and `ξ₁ ≫ b ∈ J`. -/
def todaBracket (I J : MorphismIdeal T) : MorphismIdeal T where
  hom F K :=
    { carrier := {ξ : F ⟶ K |
        ∃ (A C₀ B : T) (a : A ⟶ C₀) (b : C₀ ⟶ B) (c : B ⟶ A⟦(1 : ℤ)⟧)
          (ξ₁ : F ⟶ C₀) (ξ₂ : C₀ ⟶ K),
          Triangle.mk a b c ∈ distTriang T ∧ a ≫ ξ₂ ∈ I.hom A K ∧
          ξ₁ ≫ b ∈ J.hom F B ∧ ξ = ξ₁ ≫ ξ₂}
      zero_mem' := ⟨0, 0, 0, 𝟙 (0 : T), 0, 0, 0, 0, contractible_distinguished (0 : T),
        by simp, by simp, by simp⟩
      add_mem' := by
        rintro _ _ ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩
          ⟨A', C₀', B', a', b', c', ξ₁', ξ₂', hT', ha', hb', rfl⟩
        let fam : Bool → Triangle T := fun x ↦ if x then Triangle.mk a b c else Triangle.mk a' b' c'
        have hfam : ∀ x : Bool, fam x ∈ distTriang T := fun x ↦ by cases x <;> assumption
        have hP : Triangle.mk (Limits.Pi.map fun x ↦ (fam x).mor₁)
            (Limits.Pi.map fun x ↦ (fam x).mor₂)
            (productTriangle fam).mor₃ ∈ distTriang T :=
          productTriangle_distinguished fam hfam
        let ξ₁P : F ⟶ ∏ᶜ (fun x ↦ (fam x).obj₂) :=
          Pi.lift fun x ↦ match x with | true => ξ₁ | false => ξ₁'
        let ξ₂P : (∏ᶜ fun x ↦ (fam x).obj₂) ⟶ K :=
          Pi.π (fun x ↦ (fam x).obj₂) true ≫ ξ₂ + Pi.π (fun x ↦ (fam x).obj₂) false ≫ ξ₂'
        let ι₁ : B ⟶ ∏ᶜ (fun x ↦ (fam x).obj₃) :=
          Pi.lift fun x ↦ match x with | true => 𝟙 B | false => 0
        let ι₂ : B' ⟶ ∏ᶜ (fun x ↦ (fam x).obj₃) :=
          Pi.lift fun x ↦ match x with | true => 0 | false => 𝟙 B'
        refine ⟨∏ᶜ (fun x ↦ (fam x).obj₁), ∏ᶜ (fun x ↦ (fam x).obj₂), ∏ᶜ (fun x ↦ (fam x).obj₃),
          Limits.Pi.map (fun x ↦ (fam x).mor₁), Limits.Pi.map (fun x ↦ (fam x).mor₂),
          (productTriangle fam).mor₃, ξ₁P, ξ₂P, hP, ?_, ?_, ?_⟩
        · have h1 : Limits.Pi.map (fun x ↦ (fam x).mor₁) ≫ ξ₂P =
              Pi.π (fun x ↦ (fam x).obj₁) true ≫ (a ≫ ξ₂) +
                Pi.π (fun x ↦ (fam x).obj₁) false ≫ (a' ≫ ξ₂') := by
            simp [ξ₂P, fam]
          rw [h1]
          exact add_mem (I.comp_mem_left _ ha) (I.comp_mem_left _ ha')
        · have h2 : ξ₁P ≫ Limits.Pi.map (fun x ↦ (fam x).mor₂) =
              (ξ₁ ≫ b) ≫ ι₁ + (ξ₁' ≫ b') ≫ ι₂ := by
            apply Limits.Pi.hom_ext
            rintro (_ | _) <;> simp [ξ₁P, ι₁, ι₂, fam]
          rw [h2]
          exact add_mem (J.comp_mem_right ι₁ hb) (J.comp_mem_right ι₂ hb')
        · simp [ξ₁P, ξ₂P, fam]
      neg_mem' := by
        rintro _ ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩
        exact ⟨A, C₀, B, a, b, c, -ξ₁, ξ₂, hT, ha,
          by rw [Preadditive.neg_comp]; exact neg_mem hb, by simp⟩ }
  comp_mem_left {F' F K} f {ξ} h := by
    obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := h
    exact ⟨A, C₀, B, a, b, c, f ≫ ξ₁, ξ₂, hT, ha,
      by rw [Category.assoc]; exact J.comp_mem_left f hb, by rw [Category.assoc]⟩
  comp_mem_right {F K K'} {ξ} g h := by
    obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := h
    exact ⟨A, C₀, B, a, b, c, ξ₁, ξ₂ ≫ g, hT,
      by rw [← Category.assoc]; exact I.comp_mem_right g ha, hb, by rw [Category.assoc]⟩

/-- Membership criterion for the Toda bracket `todaBracket I J`. -/
@[simp, grind =]
theorem mem_todaBracket_hom_iff (I J : MorphismIdeal T) {F K : T} (ξ : F ⟶ K) :
    ξ ∈ (todaBracket I J).hom F K ↔
      ∃ (A C₀ B : T) (a : A ⟶ C₀) (b : C₀ ⟶ B) (c : B ⟶ A⟦(1 : ℤ)⟧)
        (ξ₁ : F ⟶ C₀) (ξ₂ : C₀ ⟶ K),
        Triangle.mk a b c ∈ distTriang T ∧ a ≫ ξ₂ ∈ I.hom A K ∧
        ξ₁ ≫ b ∈ J.hom F B ∧ ξ = ξ₁ ≫ ξ₂ := Iff.rfl

/-- The Toda bracket is monotone in both morphism-ideal arguments. -/
theorem todaBracket_mono {I₁ I₂ J₁ J₂ : MorphismIdeal T} (hI : I₁ ≤ I₂) (hJ : J₁ ≤ J₂) :
    todaBracket I₁ J₁ ≤ todaBracket I₂ J₂ := by
  intro F K ξ hξ
  obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
  exact ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, le_def.mp hI _ ha, le_def.mp hJ _ hb, rfl⟩

/-- The left ideal `I` is contained in the Toda bracket `todaBracket I J`. -/
theorem le_todaBracket_left (I J : MorphismIdeal T) : I ≤ todaBracket I J := by
  intro F K ξ hξ
  exact ⟨F, F, 0, 𝟙 F, 0, 0, 𝟙 F, ξ, contractible_distinguished F,
    by simpa using hξ, by simp, by simp⟩

/-- The right ideal `J` is contained in the Toda bracket `todaBracket I J`. -/
theorem le_todaBracket_right (I J : MorphismIdeal T) : J ≤ todaBracket I J := by
  intro F K ξ hξ
  exact ⟨0, K, K, 0, 𝟙 K, 0, ξ, 𝟙 K, contractible_distinguished₁ K,
    by simp, by simpa using hξ, by simp⟩

/-- The binary join `I ⊔ J` is contained in the Toda bracket `todaBracket I J`. -/
theorem sup_le_todaBracket (I J : MorphismIdeal T) : I ⊔ J ≤ todaBracket I J :=
  sup_le (le_todaBracket_left I J) (le_todaBracket_right I J)

/-- The zero ideal `⊥` is a left identity for the Toda bracket. -/
@[simp]
theorem todaBracket_bot_left (J : MorphismIdeal T) : todaBracket ⊥ J = J := by
  refine le_antisymm ?_ (le_todaBracket_right ⊥ J)
  intro F K ξ hξ
  obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
  obtain ⟨τ, hτ⟩ := Triangle.yoneda_exact₂ _ hT ξ₂ (mem_bot.mp ha)
  dsimp only [Triangle.mk_mor₂] at hτ
  rw [hτ, ← Category.assoc]
  exact J.comp_mem_right τ hb

/-- The zero ideal `⊥` is a right identity for the Toda bracket. -/
@[simp]
theorem todaBracket_bot_right (I : MorphismIdeal T) : todaBracket I ⊥ = I := by
  refine le_antisymm ?_ (le_todaBracket_left I ⊥)
  intro F K ξ hξ
  obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
  obtain ⟨τ, hτ⟩ := Triangle.coyoneda_exact₂ _ hT ξ₁ (mem_bot.mp hb)
  dsimp only [Triangle.mk_mor₁] at hτ
  rw [hτ, Category.assoc]
  exact I.comp_mem_left τ ha

/-- The top ideal `⊤` is left-absorbing for the Toda bracket. -/
@[simp]
theorem todaBracket_top_left (J : MorphismIdeal T) : todaBracket ⊤ J = ⊤ :=
  top_unique (le_todaBracket_left ⊤ J)

/-- The top ideal `⊤` is right-absorbing for the Toda bracket. -/
@[simp]
theorem todaBracket_top_right (I : MorphismIdeal T) : todaBracket I ⊤ = ⊤ :=
  top_unique (le_todaBracket_right I ⊤)

end TodaBracket

/-! ### Functorial transport of Toda brackets along triangulated functors -/

section Functoriality

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Pullback along a triangulated functor `F : C ⥤ D` satisfies
`todaBracket (I'.comap F) (J'.comap F) ≤ (todaBracket I' J').comap F`. -/
theorem todaBracket_comap_le (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (I' J' : MorphismIdeal D) :
    todaBracket (I'.comap F) (J'.comap F) ≤ (todaBracket I' J').comap F := by
  intro X Y ξ hξ
  obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
  rw [mem_comap_hom] at ha hb ⊢
  refine ⟨F.obj A, F.obj C₀, F.obj B, F.map a, F.map b,
    F.map c ≫ (F.commShiftIso (1 : ℤ)).hom.app A, F.map ξ₁, F.map ξ₂,
    F.map_distinguished (Triangle.mk a b c) hT, ?_, ?_, F.map_comp ξ₁ ξ₂⟩
  · rw [← F.map_comp]; exact ha
  · rw [← F.map_comp]; exact hb

/-- Pushforward along a triangulated functor `F : C ⥤ D` satisfies
`(todaBracket I J).mapIdeal F ≤ todaBracket (I.mapIdeal F) (J.mapIdeal F)`. -/
theorem mapIdeal_todaBracket_le (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (I J : MorphismIdeal C) :
    (todaBracket I J).mapIdeal F ≤ todaBracket (I.mapIdeal F) (J.mapIdeal F) := by
  rw [mapIdeal_le_iff]
  exact (todaBracket_mono (le_comap_mapIdeal I F) (le_comap_mapIdeal J F)).trans
    (todaBracket_comap_le F (I.mapIdeal F) (J.mapIdeal F))

end Functoriality

/-! ### Breaz–Modoi Toda bracket completeness theorem -/

section BreazModoi

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- In any pretriangulated category `T`, the product `I₂^⊥ * I₁^⊥` of phantom right orthogonals is
contained in the phantom right orthogonal of the Toda bracket `todaBracket I₁ I₂`. -/
theorem mul_rightOrthogonal_le_rightOrthogonal_todaBracket (I₁ I₂ : MorphismIdeal T) :
    rightOrthogonal (AlmostExactStructure.allTriangles T) I₂ *
      rightOrthogonal (AlmostExactStructure.allTriangles T) I₁ ≤
    rightOrthogonal (AlmostExactStructure.allTriangles T) (todaBracket I₁ I₂) := by
  rw [mul_le_iff]
  intro X Z Y g f hg hf W U ξ hξ φ _
  obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
  simp only [Functor.id_obj, Functor.id_map, Functor.map_comp]
  have hzero₁ : a ≫ (ξ₂ ≫ φ ≫ g⟦(1 : ℤ)⟧') = 0 := by
    rw [← Category.assoc]
    simpa only [Functor.id_obj, Functor.id_map] using
      (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles T) I₁ g).mp hg
        (a ≫ ξ₂) ha φ trivial
  obtain ⟨δ, hδ⟩ := Triangle.yoneda_exact₂ _ hT (ξ₂ ≫ φ ≫ g⟦(1 : ℤ)⟧') hzero₁
  dsimp only [Triangle.mk_mor₂] at hδ
  have hzero₂ : (ξ₁ ≫ b) ≫ δ ≫ f⟦(1 : ℤ)⟧' = 0 := by
    simpa only [Functor.id_obj, Functor.id_map] using
      (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles T) I₂ f).mp hf
        (ξ₁ ≫ b) hb δ trivial
  calc
    (ξ₁ ≫ ξ₂) ≫ φ ≫ g⟦(1 : ℤ)⟧' ≫ f⟦(1 : ℤ)⟧'
      = ξ₁ ≫ (ξ₂ ≫ φ ≫ g⟦(1 : ℤ)⟧') ≫ f⟦(1 : ℤ)⟧' := by simp only [Category.assoc]
    _ = ξ₁ ≫ (b ≫ δ) ≫ f⟦(1 : ℤ)⟧' := by rw [hδ]
    _ = (ξ₁ ≫ b) ≫ δ ≫ f⟦(1 : ℤ)⟧' := by simp only [Category.assoc]
    _ = 0 := hzero₂

/-- Adjunction form of `mul_rightOrthogonal_le_rightOrthogonal_todaBracket`: the Toda bracket
`todaBracket I₁ I₂` lies in the left orthogonal of `I₂^⊥ * I₁^⊥`. -/
theorem todaBracket_le_leftOrthogonal_mul (I₁ I₂ : MorphismIdeal T) :
    todaBracket I₁ I₂ ≤
      leftOrthogonal (AlmostExactStructure.allTriangles T)
        (rightOrthogonal (AlmostExactStructure.allTriangles T) I₂ *
          rightOrthogonal (AlmostExactStructure.allTriangles T) I₁) :=
  (le_leftOrthogonal_iff_le_rightOrthogonal (AlmostExactStructure.allTriangles T)).mpr
    (mul_rightOrthogonal_le_rightOrthogonal_todaBracket I₁ I₂)

private lemma preimage_shift_mem_rightOrthogonal_of_isPrecover {I : MorphismIdeal T}
    {X E K : T} {u : K ⟶ E} {i : E ⟶ X⟦(1 : ℤ)⟧} {w : X⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧}
    (hi : I.IsPrecover i) (hT : Triangle.mk u i w ∈ distTriang T) :
    (shiftFunctor T (1 : ℤ)).preimage w ∈
      (rightOrthogonal (AlmostExactStructure.allTriangles T) I).hom X K := by
  intro W Z α hα φ _
  simp only [Functor.id_obj, Functor.id_map, Functor.map_preimage]
  obtain ⟨τ, hτ⟩ := hi.exists_factor (I.comp_mem_right φ hα)
  have hzero : i ≫ w = 0 := comp_distTriang_mor_zero₂₃ _ hT
  rw [← Category.assoc, ← hτ, Category.assoc, hzero, comp_zero]

private lemma isPrecover_todaBracket_of_triangles [_root_.CategoryTheory.IsTriangulated T]
    {I₁ I₂ : MorphismIdeal T} {K E₁ K₁ E₂ K₂ C : T}
    {u₁ : K₁ ⟶ E₁} {i₁ : E₁ ⟶ K} {w₁ : K ⟶ K₁⟦(1 : ℤ)⟧}
    {u₂ : K₂ ⟶ E₂} {i₂ : E₂ ⟶ K₁⟦(1 : ℤ)⟧} {w₂ : K₁⟦(1 : ℤ)⟧ ⟶ K₂⟦(1 : ℤ)⟧}
    {p : C ⟶ K} {w₁₃ : K₂⟦(1 : ℤ)⟧ ⟶ C⟦(1 : ℤ)⟧}
    (hi₁ : I₁.IsPrecover i₁) (hT₁ : Triangle.mk u₁ i₁ w₁ ∈ distTriang T)
    (hi₂ : I₂.IsPrecover i₂) (hT₂ : Triangle.mk u₂ i₂ w₂ ∈ distTriang T)
    (h₁₃ : Triangle.mk p (w₁ ≫ w₂) w₁₃ ∈ distTriang T) :
    (todaBracket I₁ I₂).IsPrecover p := by
  have h₁₂ : Triangle.mk i₁ w₁ (-u₁⟦(1 : ℤ)⟧') ∈ distTriang T := rot_of_distTriang _ hT₁
  have h₂₃ : Triangle.mk i₂ w₂ (-u₂⟦(1 : ℤ)⟧') ∈ distTriang T := rot_of_distTriang _ hT₂
  let oct := someOctahedron' rfl h₁₂ h₂₃ h₁₃
  refine ⟨⟨E₁, K, K₁⟦(1 : ℤ)⟧, i₁, w₁, -u₁⟦(1 : ℤ)⟧', p, 𝟙 K, h₁₂,
      by simpa using hi₁.mem, ?_, by simp⟩, fun F ξ hξ ↦ ?_⟩
  · rw [← oct.comm₄]
    exact I₂.comp_mem_left oct.m₃ hi₂.mem
  · obtain ⟨A, C₀, B, a, b, c, ξ₁, ξ₂, hT, ha, hb, rfl⟩ := hξ
    obtain ⟨s, hs⟩ := hi₁.exists_factor ha
    have hzw₁ : i₁ ≫ w₁ = 0 := comp_distTriang_mor_zero₂₃ _ hT₁
    have hzero₁ : a ≫ (ξ₂ ≫ w₁) = 0 := by
      rw [← Category.assoc, ← hs, Category.assoc, hzw₁, comp_zero]
    obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ hT (ξ₂ ≫ w₁) hzero₁
    dsimp only [Triangle.mk_mor₂] at ht
    have hξw₁ : (ξ₁ ≫ ξ₂) ≫ w₁ ∈ I₂.hom F (K₁⟦(1 : ℤ)⟧) := by
      rw [Category.assoc, ht, ← Category.assoc]
      exact I₂.comp_mem_right t hb
    obtain ⟨τ, hτ⟩ := hi₂.exists_factor hξw₁
    have hzw₂ : i₂ ≫ w₂ = 0 := comp_distTriang_mor_zero₂₃ _ hT₂
    have hzero₂ : (ξ₁ ≫ ξ₂) ≫ (w₁ ≫ w₂) = 0 := by
      rw [← Category.assoc, ← hτ, Category.assoc, hzw₂, comp_zero]
    obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₂ _ h₁₃ (ξ₁ ≫ ξ₂) hzero₂
    dsimp only [Triangle.mk_mor₁] at hσ
    exact ⟨σ, hσ.symm⟩

/-- **Breaz–Modoi precovering closure**: in a triangulated category `T`, the Toda bracket
`todaBracket I₁ I₂` of two precovering morphism ideals is precovering. -/
theorem IsPrecovering.todaBracket [_root_.CategoryTheory.IsTriangulated T]
    {I₁ I₂ : MorphismIdeal T} (h₁ : I₁.IsPrecovering) (h₂ : I₂.IsPrecovering) :
    (Triangulated.todaBracket I₁ I₂).IsPrecovering := fun K ↦ by
  obtain ⟨E₁, i₁, hi₁⟩ := h₁ K
  obtain ⟨K₁, u₁, w₁, hT₁⟩ := distinguished_cocone_triangle₁ i₁
  obtain ⟨E₂, i₂, hi₂⟩ := h₂ (K₁⟦(1 : ℤ)⟧)
  obtain ⟨K₂, u₂, w₂, hT₂⟩ := distinguished_cocone_triangle₁ i₂
  obtain ⟨C, p, w₁₃, h₁₃⟩ := distinguished_cocone_triangle₁ (w₁ ≫ w₂)
  exact ⟨C, p, isPrecover_todaBracket_of_triangles hi₁ hT₁ hi₂ hT₂ h₁₃⟩

/-- In a triangulated category `T`, the Toda bracket of two special precovering ideals with respect
to `AlmostExactStructure.allTriangles T` is special precovering. -/
theorem IsSpecialPrecovering.todaBracket [_root_.CategoryTheory.IsTriangulated T]
    {I₁ I₂ : MorphismIdeal T}
    (h₁ : IsSpecialPrecovering (AlmostExactStructure.allTriangles T) I₁)
    (h₂ : IsSpecialPrecovering (AlmostExactStructure.allTriangles T) I₂) :
    IsSpecialPrecovering (AlmostExactStructure.allTriangles T)
      (Triangulated.todaBracket I₁ I₂) :=
  (isSpecialPrecovering_allTriangles_iff _).mpr
    (IsPrecovering.todaBracket ((isSpecialPrecovering_allTriangles_iff _).mp h₁)
      ((isSpecialPrecovering_allTriangles_iff _).mp h₂))

/-- **Breaz–Modoi orthogonal product formula**: for precovering morphism ideals `I₁, I₂` in a
triangulated category `T`, `(todaBracket I₁ I₂)^⊥ = I₂^⊥ * I₁^⊥`. -/
theorem rightOrthogonal_todaBracket_eq_mul [_root_.CategoryTheory.IsTriangulated T]
    {I₁ I₂ : MorphismIdeal T} (h₁ : I₁.IsPrecovering) (h₂ : I₂.IsPrecovering) :
    rightOrthogonal (AlmostExactStructure.allTriangles T) (todaBracket I₁ I₂) =
      rightOrthogonal (AlmostExactStructure.allTriangles T) I₂ *
        rightOrthogonal (AlmostExactStructure.allTriangles T) I₁ := by
  refine le_antisymm ?_ (mul_rightOrthogonal_le_rightOrthogonal_todaBracket I₁ I₂)
  intro X Y β hβ
  obtain ⟨E₁, i₁, hi₁⟩ := h₁ (X⟦(1 : ℤ)⟧)
  obtain ⟨K₁, u₁, w₁, hT₁⟩ := distinguished_cocone_triangle₁ i₁
  obtain ⟨E₂, i₂, hi₂⟩ := h₂ (K₁⟦(1 : ℤ)⟧)
  obtain ⟨K₂, u₂, w₂, hT₂⟩ := distinguished_cocone_triangle₁ i₂
  obtain ⟨C, p, w₁₃, h₁₃⟩ := distinguished_cocone_triangle₁ (w₁ ≫ w₂)
  have hp : p ∈ (todaBracket I₁ I₂).hom C (X⟦(1 : ℤ)⟧) :=
    (isPrecover_todaBracket_of_triangles hi₁ hT₁ hi₂ hT₂ h₁₃).mem
  have hpβ : p ≫ β⟦(1 : ℤ)⟧' = 0 := by
    simpa only [Functor.id_obj, Functor.id_map, Category.id_comp] using
      (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles T)
        (todaBracket I₁ I₂) β).mp hβ p hp (𝟙 (X⟦(1 : ℤ)⟧)) trivial
  obtain ⟨δ, hδ⟩ := Triangle.yoneda_exact₂ _ h₁₃ (β⟦(1 : ℤ)⟧') hpβ
  dsimp only [Triangle.mk_mor₂] at hδ
  let g : X ⟶ K₁ := (shiftFunctor T (1 : ℤ)).preimage w₁
  let q : K₁ ⟶ K₂ := (shiftFunctor T (1 : ℤ)).preimage w₂
  let r : K₂ ⟶ Y := (shiftFunctor T (1 : ℤ)).preimage δ
  have hg : g ∈ (rightOrthogonal (AlmostExactStructure.allTriangles T) I₁).hom X K₁ :=
    preimage_shift_mem_rightOrthogonal_of_isPrecover hi₁ hT₁
  have hq : q ∈ (rightOrthogonal (AlmostExactStructure.allTriangles T) I₂).hom K₁ K₂ :=
    preimage_shift_mem_rightOrthogonal_of_isPrecover hi₂ hT₂
  have hfac : g ≫ (q ≫ r) = β := (shiftFunctor T (1 : ℤ)).map_injective (by
    simp only [Functor.map_comp, g, q, r, Functor.map_preimage, ← Category.assoc, hδ])
  rw [← hfac]
  exact comp_mem_mul hg ((rightOrthogonal (AlmostExactStructure.allTriangles T) I₂).comp_mem_right
    r hq)

/-- **Breaz–Modoi Toda bracket completeness theorem**: in a triangulated category `T`, if `(I₁, J₁)`
and `(I₂, J₂)` are complete ideal cotorsion pairs with respect to
`AlmostExactStructure.allTriangles T`, then `(todaBracket I₁ I₂, J₂ * J₁)` is a complete ideal
cotorsion pair. -/
theorem IsCompleteIdealCotorsionPair.todaBracket [_root_.CategoryTheory.IsTriangulated T]
    {I₁ J₁ I₂ J₂ : MorphismIdeal T}
    (h₁ : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) I₁ J₁)
    (h₂ : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) I₂ J₂) :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T)
      (Triangulated.todaBracket I₁ I₂) (J₂ * J₁) := by
  have hsp : IsSpecialPrecovering (AlmostExactStructure.allTriangles T)
      (Triangulated.todaBracket I₁ I₂) := h₁.2.todaBracket h₂.2
  have hJ : rightOrthogonal (AlmostExactStructure.allTriangles T)
      (Triangulated.todaBracket I₁ I₂) = J₂ * J₁ := by
    rw [rightOrthogonal_todaBracket_eq_mul h₁.2.isPrecovering h₂.2.isPrecovering,
      ← h₁.1.2, ← h₂.1.2]
  simpa [hJ] using hsp.isCompleteIdealCotorsionPair

/-- Associativity of the Toda bracket on precovering ideals in a triangulated category `T`. -/
theorem todaBracket_assoc_of_isPrecovering [_root_.CategoryTheory.IsTriangulated T]
    {I₁ I₂ I₃ : MorphismIdeal T}
    (h₁ : I₁.IsPrecovering) (h₂ : I₂.IsPrecovering) (h₃ : I₃.IsPrecovering) :
    todaBracket (todaBracket I₁ I₂) I₃ = todaBracket I₁ (todaBracket I₂ I₃) := by
  have h12 : (todaBracket I₁ I₂).IsPrecovering := IsPrecovering.todaBracket h₁ h₂
  have h23 : (todaBracket I₂ I₃).IsPrecovering := IsPrecovering.todaBracket h₂ h₃
  have hL : IsSpecialPrecovering (AlmostExactStructure.allTriangles T)
      (todaBracket (todaBracket I₁ I₂) I₃) :=
    (isSpecialPrecovering_allTriangles_iff _).mpr (IsPrecovering.todaBracket h12 h₃)
  have hR : IsSpecialPrecovering (AlmostExactStructure.allTriangles T)
      (todaBracket I₁ (todaBracket I₂ I₃)) :=
    (isSpecialPrecovering_allTriangles_iff _).mpr (IsPrecovering.todaBracket h₁ h23)
  rw [← hL.leftOrthogonal_rightOrthogonal_eq, ← hR.leftOrthogonal_rightOrthogonal_eq,
    rightOrthogonal_todaBracket_eq_mul h12 h₃, rightOrthogonal_todaBracket_eq_mul h₁ h₂,
    rightOrthogonal_todaBracket_eq_mul h₁ h23, rightOrthogonal_todaBracket_eq_mul h₂ h₃,
    mul_assoc]

/-- For a complete ideal cotorsion pair `(I, J)` in a triangulated category `T`, `I` is closed
under self-Toda-brackets (`todaBracket I I = I`) iff `J` is idempotent (`J * J = J`). -/
theorem IsCompleteIdealCotorsionPair.todaBracket_self_eq_iff
    [_root_.CategoryTheory.IsTriangulated T] {I J : MorphismIdeal T}
    (h : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) I J) :
    Triangulated.todaBracket I I = I ↔ J * J = J := by
  have ht := h.todaBracket h
  exact ⟨fun hI ↦ by rw [ht.1.2, hI, ← h.1.2], fun hJ ↦ by rw [ht.1.1, hJ, ← h.1.1]⟩

end BreazModoi

/-! ### Adjoint transport of phantom orthogonals and complete ideal cotorsion pairs -/

section AdjointOrthogonal

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Along an additive adjunction `adj : F ⊣ G` where `G` commutes with `ℤ`-shifts, the phantom
right orthogonal of the pushforward `I.mapIdeal F` is the pullback along `G` of the phantom right
orthogonal of `I`. -/
theorem rightOrthogonal_mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [G.Additive] [G.CommShift ℤ] (I : MorphismIdeal C) :
    rightOrthogonal (AlmostExactStructure.allTriangles D) (I.mapIdeal F) =
      (rightOrthogonal (AlmostExactStructure.allTriangles C) I).comap G := by
  refine le_antisymm ?_ ?_
  · intro X Y β hβ
    rw [mem_comap_hom]
    intro W Z α hα φ _
    simp only [Functor.id_obj, Functor.id_map]
    let φ₁ : Z ⟶ G.obj (X⟦(1 : ℤ)⟧) := φ ≫ (G.commShiftIso (1 : ℤ)).inv.app X
    let ψ : F.obj Z ⟶ X⟦(1 : ℤ)⟧ := (adj.homEquiv Z (X⟦(1 : ℤ)⟧)).symm φ₁
    have hzero : F.map α ≫ ψ ≫ β⟦(1 : ℤ)⟧' = 0 := by
      simpa only [Functor.id_obj, Functor.id_map] using
        (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles D) (I.mapIdeal F) β).mp hβ
          (F.map α) (map_mem_mapIdeal F hα) ψ trivial
    have hzeroG : α ≫ φ₁ ≫ G.map (β⟦(1 : ℤ)⟧') = 0 := by
      have h1 := congrArg (adj.homEquiv W (Y⟦(1 : ℤ)⟧)) hzero
      rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h1
      have h0 : adj.homEquiv W (Y⟦(1 : ℤ)⟧) 0 = 0 := by
        rw [Adjunction.homEquiv_unit, G.map_zero, comp_zero]
      rw [h0] at h1
      simpa [ψ] using h1
    have hcomm : (G.commShiftIso (1 : ℤ)).inv.app X ≫ G.map (β⟦(1 : ℤ)⟧') ≫
        (G.commShiftIso (1 : ℤ)).hom.app Y = (G.map β)⟦(1 : ℤ)⟧' := by
      have hnat := (G.commShiftIso (1 : ℤ)).hom.naturality β
      dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
      rw [hnat, Iso.inv_hom_id_app_assoc]
    calc
      α ≫ φ ≫ (G.map β)⟦(1 : ℤ)⟧'
        = (α ≫ φ₁ ≫ G.map (β⟦(1 : ℤ)⟧')) ≫ (G.commShiftIso (1 : ℤ)).hom.app Y := by
          simp only [φ₁, Category.assoc, hcomm]
      _ = 0 := by rw [hzeroG, zero_comp]
  · rw [← le_leftOrthogonal_iff_le_rightOrthogonal, mapIdeal_le_iff]
    intro W Z α hα
    rw [mem_comap_hom]
    intro X Y β hβ ψ _
    rw [mem_comap_hom] at hβ
    simp only [Functor.id_obj, Functor.id_map]
    apply (adj.homEquiv W (Y⟦(1 : ℤ)⟧)).injective
    have h0 : adj.homEquiv W (Y⟦(1 : ℤ)⟧) 0 = 0 := by
      rw [Adjunction.homEquiv_unit, G.map_zero, comp_zero]
    rw [h0, Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    have hnat : G.map (β⟦(1 : ℤ)⟧') =
        (G.commShiftIso (1 : ℤ)).hom.app X ≫ (G.map β)⟦(1 : ℤ)⟧' ≫
          (G.commShiftIso (1 : ℤ)).inv.app Y := by
      have h1 := (G.commShiftIso (1 : ℤ)).inv.naturality β
      dsimp only [Functor.comp_obj, Functor.comp_map] at h1
      rw [h1, Iso.hom_inv_id_app_assoc]
    have hzero : α ≫ (adj.homEquiv Z (X⟦(1 : ℤ)⟧) ψ ≫ (G.commShiftIso (1 : ℤ)).hom.app X) ≫
        (G.map β)⟦(1 : ℤ)⟧' = 0 := by
      simpa only [Functor.id_obj, Functor.id_map] using
        (mem_rightOrthogonal_hom_iff (AlmostExactStructure.allTriangles C) I (G.map β)).mp hβ
          α hα (adj.homEquiv Z (X⟦(1 : ℤ)⟧) ψ ≫ (G.commShiftIso (1 : ℤ)).hom.app X) trivial
    calc
      α ≫ adj.homEquiv Z (X⟦(1 : ℤ)⟧) ψ ≫ G.map (β⟦(1 : ℤ)⟧')
        = (α ≫ (adj.homEquiv Z (X⟦(1 : ℤ)⟧) ψ ≫ (G.commShiftIso (1 : ℤ)).hom.app X) ≫
            (G.map β)⟦(1 : ℤ)⟧') ≫ (G.commShiftIso (1 : ℤ)).inv.app Y := by
          rw [hnat]; simp only [Category.assoc]
      _ = 0 := by rw [hzero, zero_comp]

omit [HasZeroObject C] [Pretriangulated C] [HasZeroObject D] [Pretriangulated D] in
private lemma adjunction_shift_orth_iff {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [G.Additive] [F.CommShift ℤ]
    {W Z : C} (α : W ⟶ Z) {X Y : D} (β : X ⟶ Y) :
    (∀ ψ : F.obj Z ⟶ X⟦(1 : ℤ)⟧, F.map α ≫ ψ ≫ β⟦(1 : ℤ)⟧' = 0) ↔
      (∀ φ : Z ⟶ (G.obj X)⟦(1 : ℤ)⟧, α ≫ φ ≫ (G.map β)⟦(1 : ℤ)⟧' = 0) := by
  let eF := F.commShiftIso (-1 : ℤ)
  let sD := shiftFunctorCompIsoId D (1 : ℤ) (-1 : ℤ) (by lia)
  let tC := shiftFunctorCompIsoId C (-1 : ℤ) (1 : ℤ) (by lia)
  have hnatF : eF.hom.app W ≫ (F.map α)⟦(-1 : ℤ)⟧' = F.map (α⟦(-1 : ℤ)⟧') ≫ eF.hom.app Z := by
    simp [eF]
  have hnatS : (β⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ sD.hom.app Y = sD.hom.app X ≫ β := by
    simpa [sD] using sD.hom.naturality β
  have hnatT : tC.inv.app W ≫ (α⟦(-1 : ℤ)⟧')⟦(1 : ℤ)⟧' = α ≫ tC.inv.app Z := by
    simpa [tC] using (tC.inv.naturality α).symm
  have hbridge : ∀ (θ : F.obj (Z⟦(-1 : ℤ)⟧) ⟶ X),
      F.map (α⟦(-1 : ℤ)⟧') ≫ θ ≫ β = 0 ↔
        α ≫ (tC.inv.app Z ≫ (adj.homEquiv (Z⟦(-1 : ℤ)⟧) X θ)⟦(1 : ℤ)⟧') ≫
          (G.map β)⟦(1 : ℤ)⟧' = 0 := by
    intro θ
    have h1 : F.map (α⟦(-1 : ℤ)⟧') ≫ θ ≫ β = 0 ↔
        α⟦(-1 : ℤ)⟧' ≫ adj.homEquiv (Z⟦(-1 : ℤ)⟧) X θ ≫ G.map β = 0 := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have h' := congrArg (adj.homEquiv (W⟦(-1 : ℤ)⟧) Y) h
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right] at h'
        simpa [Adjunction.homEquiv_unit] using h'
      · have h' := congrArg (adj.homEquiv (W⟦(-1 : ℤ)⟧) Y).symm h
        rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
          Equiv.symm_apply_apply] at h'
        simpa [Adjunction.homEquiv_counit] using h'
    rw [h1]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hs := congrArg (fun f ↦ tC.inv.app W ≫ f⟦(1 : ℤ)⟧') h
      simp only [Functor.map_zero, comp_zero, Functor.map_comp, ← Category.assoc] at hs
      rw [hnatT] at hs
      simpa only [Category.assoc] using hs
    · apply (shiftFunctor C (1 : ℤ)).map_injective
      rw [Functor.map_zero, ← cancel_epi (tC.inv.app W), comp_zero, Functor.map_comp,
        Functor.map_comp, ← Category.assoc, ← Category.assoc, hnatT]
      simpa only [Category.assoc] using h
  refine ⟨fun hψ φ ↦ ?_, fun hφ ψ ↦ ?_⟩
  · let θ' : Z⟦(-1 : ℤ)⟧ ⟶ G.obj X := (shiftFunctor C (1 : ℤ)).preimage (tC.hom.app Z ≫ φ)
    let θ : F.obj (Z⟦(-1 : ℤ)⟧) ⟶ X := (adj.homEquiv (Z⟦(-1 : ℤ)⟧) X).symm θ'
    let ψ : F.obj Z ⟶ X⟦(1 : ℤ)⟧ :=
      (shiftFunctor D (-1 : ℤ)).preimage (eF.inv.app Z ≫ θ ≫ sD.inv.app X)
    have hFzero : F.map (α⟦(-1 : ℤ)⟧') ≫ θ ≫ β = 0 := by
      have hz := congrArg (fun f ↦ eF.hom.app W ≫ f⟦(-1 : ℤ)⟧' ≫ sD.hom.app Y) (hψ ψ)
      simp only [Functor.map_zero, zero_comp, comp_zero, Functor.map_comp] at hz
      have hψ_eq : eF.hom.app Z ≫ ψ⟦(-1 : ℤ)⟧' ≫ sD.hom.app X = θ := by simp [ψ]
      calc
        F.map (α⟦(-1 : ℤ)⟧') ≫ θ ≫ β
          = (F.map (α⟦(-1 : ℤ)⟧') ≫ eF.hom.app Z) ≫ ψ⟦(-1 : ℤ)⟧' ≫ (sD.hom.app X ≫ β) := by
              rw [← hψ_eq]; simp only [Category.assoc]
        _ = (eF.hom.app W ≫ (F.map α)⟦(-1 : ℤ)⟧') ≫ ψ⟦(-1 : ℤ)⟧' ≫
              ((β⟦(1 : ℤ)⟧')⟦(-1 : ℤ)⟧' ≫ sD.hom.app Y) := by rw [← hnatF, ← hnatS]
        _ = 0 := by simpa only [Category.assoc] using hz
    have hθ' : tC.inv.app Z ≫ θ'⟦(1 : ℤ)⟧' = φ := by simp [θ']
    simpa [θ, hθ'] using (hbridge θ).mp hFzero
  · let θ : F.obj (Z⟦(-1 : ℤ)⟧) ⟶ X := eF.hom.app Z ≫ ψ⟦(-1 : ℤ)⟧' ≫ sD.hom.app X
    have hFzero : F.map (α⟦(-1 : ℤ)⟧') ≫ θ ≫ β = 0 := (hbridge θ).mpr (hφ _)
    apply (shiftFunctor D (-1 : ℤ)).map_injective
    rw [Functor.map_zero, ← cancel_epi (eF.hom.app W), comp_zero, ← cancel_mono (sD.hom.app Y),
      zero_comp, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, hnatS, reassoc_of% hnatF]
    simpa only [θ, Category.assoc] using hFzero

/-- Dual adjoint orthogonal transport: along an additive adjunction `adj : F ⊣ G` where `F` commutes
with `ℤ`-shifts, the phantom left orthogonal of `J.mapIdeal G` is `(leftOrthogonal J).comap F`. -/
theorem leftOrthogonal_mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [G.Additive] [F.CommShift ℤ] (J : MorphismIdeal D) :
    leftOrthogonal (AlmostExactStructure.allTriangles C) (J.mapIdeal G) =
      (leftOrthogonal (AlmostExactStructure.allTriangles D) J).comap F := by
  refine le_antisymm ?_ ?_
  · intro W Z α hα
    rw [mem_comap_hom]
    intro X Y β hβ ψ _
    simp only [Functor.id_obj, Functor.id_map]
    refine (adjunction_shift_orth_iff adj α β).mpr (fun φ ↦ ?_) ψ
    simpa only [Functor.id_obj, Functor.id_map] using
      (mem_leftOrthogonal_hom_iff (AlmostExactStructure.allTriangles C) (J.mapIdeal G) α).mp hα
        (G.map β) (map_mem_mapIdeal G hβ) φ trivial
  · rw [le_leftOrthogonal_iff_le_rightOrthogonal, mapIdeal_le_iff]
    intro X Y β hβ
    rw [mem_comap_hom]
    intro W Z α hα φ _
    rw [mem_comap_hom] at hα
    simp only [Functor.id_obj, Functor.id_map]
    refine (adjunction_shift_orth_iff adj α β).mp (fun ψ ↦ ?_) φ
    simpa only [Functor.id_obj, Functor.id_map] using
      (mem_leftOrthogonal_hom_iff (AlmostExactStructure.allTriangles D) J (F.map α)).mp hα
        β hβ ψ trivial

/-- Transport of complete ideal cotorsion pairs along an additive adjunction `adj : F ⊣ G` where
`G` commutes with `ℤ`-shifts: pushing a complete ideal cotorsion pair `(I, J)` forward along `F`
produces the complete ideal cotorsion pair `(I.mapIdeal F, J.comap G)`. -/
theorem IsCompleteIdealCotorsionPair.mapIdeal_of_adjunction {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [F.Additive] [G.Additive] [G.CommShift ℤ] {I J : MorphismIdeal C}
    (h : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles C) I J) :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles D)
      (I.mapIdeal F) (J.comap G) := by
  have hsp : IsSpecialPrecovering (AlmostExactStructure.allTriangles D) (I.mapIdeal F) :=
    (isSpecialPrecovering_allTriangles_iff _).mpr
      (h.2.isPrecovering.mapIdeal_of_adjunction adj)
  have hJ : rightOrthogonal (AlmostExactStructure.allTriangles D) (I.mapIdeal F) = J.comap G := by
    rw [rightOrthogonal_mapIdeal_of_adjunction adj I, ← h.1.2]
  simpa [hJ] using hsp.isCompleteIdealCotorsionPair

end AdjointOrthogonal

/-! ### Recollement morphism-ideal calculus -/

namespace Recollement

section IdealCalculus

variable {T' : Type u₁} [Category.{v₁} T'] [Preadditive T'] [HasZeroObject T']
  [HasShift T' ℤ] [∀ n : ℤ, (shiftFunctor T' n).Additive] [Pretriangulated T']
variable {T : Type u₂} [Category.{v₂} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
variable {T'' : Type u₃} [Category.{v₃} T''] [Preadditive T''] [HasZeroObject T'']
  [HasShift T'' ℤ] [∀ n : ℤ, (shiftFunctor T'' n).Additive] [Pretriangulated T'']
variable (R : Recollement T' T T'')

/-- Natural isomorphism `R.iLowerStar ⋙ R.iStar ≅ 𝟭 T'` induced by full faithfulness of `i_*`. -/
noncomputable def iLowerStarCompIStarIso : R.iLowerStar ⋙ R.iStar ≅ 𝟭 T' :=
  asIso R.adjIStarILowerStar.counit

/-- Natural isomorphism `R.iLowerStar ⋙ R.iShriek ≅ 𝟭 T'` induced by full faithfulness of `i_*`.
-/
noncomputable def iLowerStarCompIShriekIso : R.iLowerStar ⋙ R.iShriek ≅ 𝟭 T' :=
  (asIso R.adjILowerStarIShriek.unit).symm

/-- Natural isomorphism `R.jShriek ⋙ R.jStar ≅ 𝟭 T''` induced by full faithfulness of `j_!`. -/
noncomputable def jShriekCompJStarIso : R.jShriek ⋙ R.jStar ≅ 𝟭 T'' :=
  (asIso R.adjJShriekJStar.unit).symm

/-- Natural isomorphism `R.jLowerStar ⋙ R.jStar ≅ 𝟭 T''` induced by full faithfulness of `j_*`. -/
noncomputable def jLowerStarCompJStarIso : R.jLowerStar ⋙ R.jStar ≅ 𝟭 T'' :=
  asIso R.adjJStarJLowerStar.counit

/-- Cross-functor Hom vanishing: every morphism `j_! X ⟶ i_* Y` in a recollement is zero. -/
theorem hom_jShriek_iLowerStar_eq_zero (X : T'') (Y : T')
    (f : R.jShriek.obj X ⟶ R.iLowerStar.obj Y) : f = 0 := by
  apply (R.adjJShriekJStar.homEquiv X (R.iLowerStar.obj Y)).injective
  exact (R.isZero_jStar_iLowerStar Y).eq_of_tgt _ _

/-- Cross-functor Hom vanishing: every morphism `i_* X ⟶ j_* Y` in a recollement is zero. -/
theorem hom_iLowerStar_jLowerStar_eq_zero (X : T') (Y : T'')
    (f : R.iLowerStar.obj X ⟶ R.jLowerStar.obj Y) : f = 0 := by
  apply (R.adjJStarJLowerStar.homEquiv (R.iLowerStar.obj X) Y).symm.injective
  exact (R.isZero_jStar_iLowerStar X).eq_of_src _ _

/-- Round-trip ideal identity along `i_*` followed by `i^*`. -/
@[simp]
theorem mapIdeal_iStar_mapIdeal_iLowerStar (I' : MorphismIdeal T') :
    (I'.mapIdeal R.iLowerStar).mapIdeal R.iStar = I' :=
  mapIdeal_mapIdeal_of_comp_iso_id I' R.iLowerStarCompIStarIso

/-- Round-trip ideal identity along `i_*` followed by `i^!`. -/
@[simp]
theorem mapIdeal_iShriek_mapIdeal_iLowerStar (I' : MorphismIdeal T') :
    (I'.mapIdeal R.iLowerStar).mapIdeal R.iShriek = I' :=
  mapIdeal_mapIdeal_of_comp_iso_id I' R.iLowerStarCompIShriekIso

/-- Round-trip ideal identity along `j_!` followed by `j^*`. -/
@[simp]
theorem mapIdeal_jStar_mapIdeal_jShriek (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jShriek).mapIdeal R.jStar = I'' :=
  mapIdeal_mapIdeal_of_comp_iso_id I'' R.jShriekCompJStarIso

/-- Round-trip ideal identity along `j_*` followed by `j^*`. -/
@[simp]
theorem mapIdeal_jStar_mapIdeal_jLowerStar (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jLowerStar).mapIdeal R.jStar = I'' :=
  mapIdeal_mapIdeal_of_comp_iso_id I'' R.jLowerStarCompJStarIso

/-- Pullback of pushforward along `i_*` recovers the original morphism ideal. -/
@[simp]
theorem comap_iLowerStar_mapIdeal_iLowerStar (I' : MorphismIdeal T') :
    (I'.mapIdeal R.iLowerStar).comap R.iLowerStar = I' :=
  comap_mapIdeal_of_comp_iso_id I' R.iLowerStarCompIStarIso

/-- Pullback of pushforward along `j_!` recovers the original morphism ideal. -/
@[simp]
theorem comap_jShriek_mapIdeal_jShriek (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jShriek).comap R.jShriek = I'' :=
  comap_mapIdeal_of_comp_iso_id I'' R.jShriekCompJStarIso

/-- Pullback of pushforward along `j_*` recovers the original morphism ideal. -/
@[simp]
theorem comap_jLowerStar_mapIdeal_jLowerStar (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jLowerStar).comap R.jLowerStar = I'' :=
  comap_mapIdeal_of_comp_iso_id I'' R.jLowerStarCompJStarIso

/-- Cross-functor ideal vanishing: pushing forward along `i_*` and then `j^*` yields `⊥`. -/
@[simp]
theorem mapIdeal_jStar_mapIdeal_iLowerStar (I' : MorphismIdeal T') :
    (I'.mapIdeal R.iLowerStar).mapIdeal R.jStar = ⊥ :=
  mapIdeal_mapIdeal_eq_bot_of_isZero I' R.isZero_jStar_iLowerStar

/-- Cross-functor ideal vanishing: pushing forward along `j_!` and then `i^*` yields `⊥`. -/
@[simp]
theorem mapIdeal_iStar_mapIdeal_jShriek (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jShriek).mapIdeal R.iStar = ⊥ :=
  mapIdeal_mapIdeal_eq_bot_of_isZero I'' R.isZero_iStar_jShriek

/-- Cross-functor ideal vanishing: pushing forward along `j_*` and then `i^!` yields `⊥`. -/
@[simp]
theorem mapIdeal_iShriek_mapIdeal_jLowerStar (I'' : MorphismIdeal T'') :
    (I''.mapIdeal R.jLowerStar).mapIdeal R.iShriek = ⊥ :=
  mapIdeal_mapIdeal_eq_bot_of_isZero I'' R.isZero_iShriek_jLowerStar

private lemma mul_mapIdeal_eq_bot_of_hom_eq_zero
    {C₁ : Type*} [Category* C₁] [Preadditive C₁] [HasZeroObject C₁] [HasBinaryBiproducts C₁]
    {C₂ : Type*} [Category* C₂] [Preadditive C₂] [HasZeroObject C₂] [HasBinaryBiproducts C₂]
    {D : Type*} [Category* D] [Preadditive D]
    (F : C₁ ⥤ D) (G : C₂ ⥤ D) [F.Additive] [G.Additive]
    (hzero : ∀ (X : C₁) (Y : C₂) (f : F.obj X ⟶ G.obj Y), f = 0)
    (I : MorphismIdeal C₁) (J : MorphismIdeal C₂) :
    J.mapIdeal G * I.mapIdeal F = ⊥ := by
  rw [← le_bot_iff, mul_le_iff]
  intro X Z Y g f hg hf
  obtain ⟨A₁, B₁, α₁, u₁, v₁, _, rfl⟩ := (mem_mapIdeal_hom_iff I F).mp hg
  obtain ⟨A₂, B₂, α₂, u₂, v₂, _, rfl⟩ := (mem_mapIdeal_hom_iff J G).mp hf
  rw [mem_bot]
  have hmid : v₁ ≫ u₂ = 0 := hzero B₁ A₂ (v₁ ≫ u₂)
  simp [Category.assoc, reassoc_of% hmid]

/-- Vanishing ideal product: `(I'.mapIdeal R.iLowerStar) * (I''.mapIdeal R.jShriek) = ⊥`. -/
@[simp]
theorem mul_mapIdeal_iLowerStar_jShriek (I' : MorphismIdeal T') (I'' : MorphismIdeal T'') :
    I'.mapIdeal R.iLowerStar * I''.mapIdeal R.jShriek = ⊥ :=
  mul_mapIdeal_eq_bot_of_hom_eq_zero R.jShriek R.iLowerStar R.hom_jShriek_iLowerStar_eq_zero I'' I'

/-- Vanishing ideal product: `(I''.mapIdeal R.jLowerStar) * (I'.mapIdeal R.iLowerStar) = ⊥`. -/
@[simp]
theorem mul_mapIdeal_jLowerStar_iLowerStar (I'' : MorphismIdeal T'') (I' : MorphismIdeal T') :
    I''.mapIdeal R.jLowerStar * I'.mapIdeal R.iLowerStar = ⊥ :=
  mul_mapIdeal_eq_bot_of_hom_eq_zero R.iLowerStar R.jLowerStar R.hom_iLowerStar_jLowerStar_eq_zero
    I' I''

/-- Phantom right orthogonal of `I'.mapIdeal R.iLowerStar` equals `(I'^⊥).comap R.iShriek`. -/
theorem rightOrthogonal_mapIdeal_iLowerStar (I' : MorphismIdeal T') :
    rightOrthogonal (AlmostExactStructure.allTriangles T) (I'.mapIdeal R.iLowerStar) =
      (rightOrthogonal (AlmostExactStructure.allTriangles T') I').comap R.iShriek :=
  rightOrthogonal_mapIdeal_of_adjunction R.adjILowerStarIShriek I'

/-- Phantom right orthogonal of `I''.mapIdeal R.jShriek` equals `(I''^⊥).comap R.jStar`. -/
theorem rightOrthogonal_mapIdeal_jShriek (I'' : MorphismIdeal T'') :
    rightOrthogonal (AlmostExactStructure.allTriangles T) (I''.mapIdeal R.jShriek) =
      (rightOrthogonal (AlmostExactStructure.allTriangles T'') I'').comap R.jStar :=
  rightOrthogonal_mapIdeal_of_adjunction R.adjJShriekJStar I''

/-- Phantom right orthogonal of `I.mapIdeal R.iStar` equals `(I^⊥).comap R.iLowerStar`. -/
theorem rightOrthogonal_mapIdeal_iStar (I : MorphismIdeal T) :
    rightOrthogonal (AlmostExactStructure.allTriangles T') (I.mapIdeal R.iStar) =
      (rightOrthogonal (AlmostExactStructure.allTriangles T) I).comap R.iLowerStar :=
  rightOrthogonal_mapIdeal_of_adjunction R.adjIStarILowerStar I

/-- Phantom right orthogonal of `I.mapIdeal R.jStar` equals `(I^⊥).comap R.jLowerStar`. -/
theorem rightOrthogonal_mapIdeal_jStar (I : MorphismIdeal T) :
    rightOrthogonal (AlmostExactStructure.allTriangles T'') (I.mapIdeal R.jStar) =
      (rightOrthogonal (AlmostExactStructure.allTriangles T) I).comap R.jLowerStar :=
  rightOrthogonal_mapIdeal_of_adjunction R.adjJStarJLowerStar I

/-- Pushing a complete ideal cotorsion pair `(I', J')` on `T'` forward along `i_*` yields the
complete ideal cotorsion pair `(I'.mapIdeal R.iLowerStar, J'.comap R.iShriek)` on `T`. -/
theorem isCompleteIdealCotorsionPair_mapIdeal_iLowerStar {I' J' : MorphismIdeal T'}
    (h' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T') I' J') :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T)
      (I'.mapIdeal R.iLowerStar) (J'.comap R.iShriek) :=
  h'.mapIdeal_of_adjunction R.adjILowerStarIShriek

/-- Pushing a complete ideal cotorsion pair `(I'', J'')` on `T''` forward along `j_!` yields the
complete ideal cotorsion pair `(I''.mapIdeal R.jShriek, J''.comap R.jStar)` on `T`. -/
theorem isCompleteIdealCotorsionPair_mapIdeal_jShriek {I'' J'' : MorphismIdeal T''}
    (h'' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T'') I'' J'') :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T)
      (I''.mapIdeal R.jShriek) (J''.comap R.jStar) :=
  h''.mapIdeal_of_adjunction R.adjJShriekJStar

/-- Pushing a complete ideal cotorsion pair `(I, J)` on `T` forward along `i^*` yields the
complete ideal cotorsion pair `(I.mapIdeal R.iStar, J.comap R.iLowerStar)` on `T'`. -/
theorem isCompleteIdealCotorsionPair_mapIdeal_iStar {I J : MorphismIdeal T}
    (h : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) I J) :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T')
      (I.mapIdeal R.iStar) (J.comap R.iLowerStar) :=
  h.mapIdeal_of_adjunction R.adjIStarILowerStar

/-- Pushing a complete ideal cotorsion pair `(I, J)` on `T` forward along `j^*` yields the
complete ideal cotorsion pair `(I.mapIdeal R.jStar, J.comap R.jLowerStar)` on `T''`. -/
theorem isCompleteIdealCotorsionPair_mapIdeal_jStar {I J : MorphismIdeal T}
    (h : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T) I J) :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T'')
      (I.mapIdeal R.jStar) (J.comap R.jLowerStar) :=
  h.mapIdeal_of_adjunction R.adjJStarJLowerStar

/-- Gluing complete ideal cotorsion pairs across a triangulated recollement (order `i_*` then
`j_!`): given complete pairs `(I', J')` on `T'` and `(I'', J'')` on `T''`, the Toda bracket
`⟨I'.mapIdeal i_*, I''.mapIdeal j_!⟩` forms a complete ideal cotorsion pair with
`J''.comap j^* * J'.comap i^!`. -/
theorem isCompleteIdealCotorsionPair_todaBracket_iLowerStar_jShriek
    [_root_.CategoryTheory.IsTriangulated T]
    {I' J' : MorphismIdeal T'} {I'' J'' : MorphismIdeal T''}
    (h' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T') I' J')
    (h'' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T'') I'' J'') :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T)
      (todaBracket (I'.mapIdeal R.iLowerStar) (I''.mapIdeal R.jShriek))
      (J''.comap R.jStar * J'.comap R.iShriek) :=
  (R.isCompleteIdealCotorsionPair_mapIdeal_iLowerStar h').todaBracket
    (R.isCompleteIdealCotorsionPair_mapIdeal_jShriek h'')

/-- Gluing complete ideal cotorsion pairs across a triangulated recollement (order `j_!` then
`i_*`): given complete pairs `(I', J')` on `T'` and `(I'', J'')` on `T''`, the Toda bracket
`⟨I''.mapIdeal j_!, I'.mapIdeal i_*⟩` forms a complete ideal cotorsion pair with
`J'.comap i^! * J''.comap j^*`. -/
theorem isCompleteIdealCotorsionPair_todaBracket_jShriek_iLowerStar
    [_root_.CategoryTheory.IsTriangulated T]
    {I' J' : MorphismIdeal T'} {I'' J'' : MorphismIdeal T''}
    (h' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T') I' J')
    (h'' : IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T'') I'' J'') :
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles T)
      (todaBracket (I''.mapIdeal R.jShriek) (I'.mapIdeal R.iLowerStar))
      (J'.comap R.iShriek * J''.comap R.jStar) :=
  (R.isCompleteIdealCotorsionPair_mapIdeal_jShriek h'').todaBracket
    (R.isCompleteIdealCotorsionPair_mapIdeal_iLowerStar h')

end IdealCalculus

end Recollement

/-! ### Concrete `[Nontrivial]` witnesses on `DerivedCategory (ModuleCat ℚ)` -/

section Witnesses

/-- Non-degeneracy witness: on `D(Mod_ℚ)`, `todaBracket ⊥ ⊥ ≠ todaBracket ⊤ ⊤`. -/
theorem todaBracket_bot_ne_todaBracket_top_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    todaBracket (⊥ : MorphismIdeal D) ⊥ ≠ todaBracket ⊤ ⊤ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  simpa only [todaBracket_bot_left, todaBracket_top_left] using bot_ne_top_morphismIdeal_derivedRat

namespace Recollement

/-- Non-vanishing witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`):
`(⊤ : MorphismIdeal D).mapIdeal R.iLowerStar ≠ ⊥`. -/
theorem mapIdeal_iLowerStar_top_ne_bot_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    (⊤ : MorphismIdeal D).mapIdeal R.iLowerStar ≠ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  intro h
  have h1 := congrArg (fun I : MorphismIdeal _ ↦ I.mapIdeal (Recollement.prod _ _).iStar) h
  rw [Recollement.mapIdeal_iStar_mapIdeal_iLowerStar, mapIdeal_bot] at h1
  exact bot_ne_top_morphismIdeal_derivedRat h1.symm

/-- Non-vanishing witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`):
`(⊤ : MorphismIdeal D).mapIdeal R.jShriek ≠ ⊥`. -/
theorem mapIdeal_jShriek_top_ne_bot_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    (⊤ : MorphismIdeal D).mapIdeal R.jShriek ≠ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  intro h
  have h1 := congrArg (fun I : MorphismIdeal _ ↦ I.mapIdeal (Recollement.prod _ _).jStar) h
  rw [Recollement.mapIdeal_jStar_mapIdeal_jShriek, mapIdeal_bot] at h1
  exact bot_ne_top_morphismIdeal_derivedRat h1.symm

/-- Vanishing-product witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`): the product of the two
nonzero ideals `⊤.mapIdeal R.iLowerStar` and `⊤.mapIdeal R.jShriek` is `⊥`. -/
theorem mul_mapIdeal_iLowerStar_jShriek_top_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    (⊤ : MorphismIdeal D).mapIdeal R.iLowerStar *
      (⊤ : MorphismIdeal D).mapIdeal R.jShriek = ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact (Recollement.prod _ _).mul_mapIdeal_iLowerStar_jShriek ⊤ ⊤

/-- Non-vanishing witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`):
`(⊤ : MorphismIdeal D).mapIdeal R.jLowerStar ≠ ⊥`. -/
theorem mapIdeal_jLowerStar_top_ne_bot_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    (⊤ : MorphismIdeal D).mapIdeal R.jLowerStar ≠ ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  dsimp only
  intro h
  have h1 := congrArg (fun I : MorphismIdeal _ ↦ I.mapIdeal (Recollement.prod _ _).jStar) h
  rw [Recollement.mapIdeal_jStar_mapIdeal_jLowerStar, mapIdeal_bot] at h1
  exact bot_ne_top_morphismIdeal_derivedRat h1.symm

/-- Vanishing-product witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`): the product of the two
nonzero ideals `⊤.mapIdeal R.jLowerStar` and `⊤.mapIdeal R.iLowerStar` is `⊥`. -/
theorem mul_mapIdeal_jLowerStar_iLowerStar_top_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    (⊤ : MorphismIdeal D).mapIdeal R.jLowerStar *
      (⊤ : MorphismIdeal D).mapIdeal R.iLowerStar = ⊥ := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact (Recollement.prod _ _).mul_mapIdeal_jLowerStar_iLowerStar ⊤ ⊤

/-- Concrete Breaz–Modoi gluing witness on `Recollement.prod D D` (`D = D(Mod_ℚ)`): gluing `(⊤, ⊥)`
and `(⊥, ⊤)` produces a complete ideal cotorsion pair on `D × D`. -/
theorem isCompleteIdealCotorsionPair_todaBracket_prod_derivedRat :
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    let D := DerivedCategory (ModuleCat.{0} ℚ)
    let R := Recollement.prod D D
    IsCompleteIdealCotorsionPair (AlmostExactStructure.allTriangles (D × D))
      (todaBracket ((⊤ : MorphismIdeal D).mapIdeal R.iLowerStar)
        ((⊥ : MorphismIdeal D).mapIdeal R.jShriek))
      ((⊤ : MorphismIdeal D).comap R.jStar * (⊥ : MorphismIdeal D).comap R.iShriek) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  exact (Recollement.prod _ _).isCompleteIdealCotorsionPair_todaBracket_iLowerStar_jShriek
    isCompleteIdealCotorsionPair_derivedRat_top_bot
    isCompleteIdealCotorsionPair_derivedRat_bot_top

end Recollement

end Witnesses

end CategoryTheory.Triangulated

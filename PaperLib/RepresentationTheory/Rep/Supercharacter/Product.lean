module

public import PaperLib.RepresentationTheory.Rep.Supercharacter.Automorphism
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import TauCeti.RepresentationTheory.CharacterTable.External.Basic

/-!
# Direct Products of Supercharacter Theories and Kronecker Factorizations

Let `G₁` and `G₂` be finite groups. By the classification of irreducible representations of a
direct product (`Representation.existsUnique_nonempty_equiv_externalTensor`), the external tensor
product `(χ₁, χ₂) ↦ χ₁ ⊠ χ₂` induces a canonical bijection `prodIrrEquiv G₁ G₂` between
`Fin (Nat.card (ConjClasses G₁)) × Fin (Nat.card (ConjClasses G₂))` and
`Fin (Nat.card (ConjClasses (G₁ × G₂)))`, satisfying
`χ_{prodIrrEquiv (i₁, i₂)}(g₁, g₂) = χ_{i₁}(g₁) * χ_{i₂}(g₂)` and
`deg(prodIrrEquiv (i₁, i₂)) = deg(i₁) * deg(i₂)`.

Given supercharacter theories `𝒯₁ : SupercharacterTheory G₁` and `𝒯₂ : SupercharacterTheory G₂`,
taking the product supercharacter blocks `prodIrrEquiv '' (X₁ ×ˢ X₂)` (`X₁ ∈ 𝒯₁.supercharBlocks`,
`X₂ ∈ 𝒯₂.supercharBlocks`) and product superclasses `K₁ ×ˢ K₂` (`K₁ ∈ 𝒯₁.superclasses`,
`K₂ ∈ 𝒯₂.superclasses`) defines the **product supercharacter theory**
`𝒯₁.prod 𝒯₂ : SupercharacterTheory (G₁ × G₂)`. On each product block, the supercharacter and its
squared $L^2$-norm factor multiplicatively (`supercharacter_prod_block`,
`supercharNormSq_prod_block`). Under the canonical bijections
`SupercharacterTheory.prodSupercharBlocksEquiv` and `SupercharacterTheory.prodSuperclassesEquiv`,
both the supercharacter table and the unitary supercharacter table of `𝒯₁.prod 𝒯₂` are the
Kronecker products `𝒯₁.table ⊗ₖ 𝒯₂.table` and `𝒯₁.unitaryTable ⊗ₖ 𝒯₂.unitaryTable`
(`SupercharacterTheory.table_prod_reindexed`,
`SupercharacterTheory.unitaryTable_prod_reindexed`).

Finally, for automorphism subgroups `H₁ : Subgroup (MulAut G₁)` and `H₂ : Subgroup (MulAut G₂)`,
embedding `H₁ × H₂` into `MulAut (G₁ × G₂)` via `mulAutProdHom` produces the subgroup
`subgroupAutProd H₁ H₂`, whose automorphism supercharacter theory coincides with
`(ofSubgroupAut H₁).prod (ofSubgroupAut H₂)` (`SupercharacterTheory.ofSubgroupAut_prod`). Under
the canonical reindexing, the superclass structure constants multiply (`autSuperclassConst_prod`),
and the superclass multiplication matrices `M_I`, the intertwining eigenmatrix `W`, and the
eigenvalue matrices `D_I` all factor as Kronecker products (`autSuperclassMatrix_prod_reindexed`,
`autEigenMatrix_prod_reindexed`, `autDiagMatrix_prod_reindexed`).

## Main declarations

All declarations below reside in `PaperLib.RepresentationTheory.Rep.Supercharacter`:

* `prodIrrEquiv`: canonical bijection between pairs of irreducible character indices of `G₁`, `G₂`
  and irreducible character indices of `G₁ × G₂`, with `irreducibleCharacter_prodIrrEquiv` and
  `characterDegree_prodIrrEquiv`.
* `supercharacter_prod_block`, `supercharNormSq_prod_block`: multiplicativity of supercharacters
  and squared $L^2$-norms on product blocks.
* `SupercharacterTheory.prod`: the direct product of two supercharacter theories, together with
  `SupercharacterTheory.prodSupercharBlocksEquiv` and
  `SupercharacterTheory.prodSuperclassesEquiv`.
* `SupercharacterTheory.table_prod_reindexed`,
  `SupercharacterTheory.unitaryTable_prod_reindexed`: Kronecker-product factorizations of the
  supercharacter table and unitary supercharacter table.
* `mulAutProdHom`, `subgroupAutProd`, `SupercharacterTheory.ofSubgroupAut_prod`: compatibility of
  direct products with automorphism-group supercharacter theories.
* `autSuperclassConst_prod`, `autSuperclassMatrix_prod_reindexed`,
  `autEigenMatrix_prod_reindexed`, `autDiagMatrix_prod_reindexed`: Kronecker factorizations of
  superclass structure constants, multiplication matrices, eigenmatrices, and eigenvalue matrices.

## References

* P. Diaconis and I. M. Isaacs, *Supercharacters and superclasses for algebra groups*, Trans. Amer.
  Math. Soc. **360** (2008), 2359--2392.
* A. O. F. Hendrickson, *Supercharacter theory constructions corresponding to Schur ring products*,
  Comm. Algebra **40** (2012), 4420--4438.
* I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976.
-/

public section

open TauCeti

namespace PaperLib.RepresentationTheory.Rep.Supercharacter

open scoped Matrix Kronecker

section ProdIrrEquiv

variable (G₁ G₂ : Type*) [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]

private noncomputable def prodIrrFun
    (p : Fin (Nat.card (ConjClasses G₁)) × Fin (Nat.card (ConjClasses G₂))) :
    Fin (Nat.card (ConjClasses (G₁ × G₂))) :=
  let ρ := (irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2)
  have _ : ρ.IsIrreducible :=
    Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
  (finEquivIrreducibleCharacters ℂ (G₁ × G₂)).symm
    ⟨ρ.character, character_mem_irreducibleCharacters ρ⟩

private lemma irreducibleCharacter_prodIrrFun
    (p : Fin (Nat.card (ConjClasses G₁)) × Fin (Nat.card (ConjClasses G₂)))
    (g₁ : G₁) (g₂ : G₂) :
    irreducibleCharacter ℂ (prodIrrFun G₁ G₂ p) (g₁, g₂) =
      irreducibleCharacter ℂ p.1 g₁ * irreducibleCharacter ℂ p.2 g₂ := by
  let ρ := (irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2)
  have _ : ρ.IsIrreducible :=
    Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
  have hkey := congrFun (congrArg Subtype.val
    ((finEquivIrreducibleCharacters ℂ (G₁ × G₂)).apply_symm_apply
      ⟨ρ.character, character_mem_irreducibleCharacters ρ⟩)) (g₁, g₂)
  rw [coe_finEquivIrreducibleCharacters_apply] at hkey
  refine hkey.trans ?_
  change ρ.character (g₁, g₂) = _
  rw [Representation.char_externalTensor, character_irreducibleRepresentation,
    character_irreducibleRepresentation]

/-- The canonical bijection between pairs of irreducible complex character indices of `G₁` and
`G₂` and irreducible complex character indices of `G₁ × G₂`, induced by the external tensor
product of irreducible representations. -/
noncomputable def prodIrrEquiv :
    Fin (Nat.card (ConjClasses G₁)) × Fin (Nat.card (ConjClasses G₂)) ≃
      Fin (Nat.card (ConjClasses (G₁ × G₂))) :=
  Equiv.ofBijective (prodIrrFun G₁ G₂) <| by
    constructor
    · intro p q hpq
      have hchar : ∀ (g₁ : G₁) (g₂ : G₂),
          irreducibleCharacter ℂ p.1 g₁ * irreducibleCharacter ℂ p.2 g₂ =
            irreducibleCharacter ℂ q.1 g₁ * irreducibleCharacter ℂ q.2 g₂ := fun g₁ g₂ ↦ by
        rw [← irreducibleCharacter_prodIrrFun G₁ G₂ p, ← irreducibleCharacter_prodIrrFun G₁ G₂ q,
          hpq]
      let ρp := (irreducibleRepresentation ℂ p.1).externalTensor (irreducibleRepresentation ℂ p.2)
      let ρq := (irreducibleRepresentation ℂ q.1).externalTensor (irreducibleRepresentation ℂ q.2)
      have _ : ρp.IsIrreducible :=
        Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
      have _ : ρq.IsIrreducible :=
        Representation.isIrreducible_externalTensor _ _ inferInstance inferInstance
      have hch : ρp.character = ρq.character := funext fun ⟨g₁, g₂⟩ ↦ by
        rw [Representation.char_externalTensor, Representation.char_externalTensor,
          character_irreducibleRepresentation, character_irreducibleRepresentation,
          character_irreducibleRepresentation, character_irreducibleRepresentation]
        exact hchar g₁ g₂
      obtain ⟨e⟩ := Representation.nonempty_equiv_of_character_eq_of_isIrreducible ρp ρq hch
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := (Representation.nonempty_equiv_externalTensor_iff _ _ _ _).mp ⟨e⟩
      have h1 : irreducibleCharacter ℂ p.1 = irreducibleCharacter ℂ q.1 := by
        rw [← character_irreducibleRepresentation ℂ p.1,
          ← character_irreducibleRepresentation ℂ q.1]
        exact (Representation.char_iso e₁).symm
      have h2 : irreducibleCharacter ℂ p.2 = irreducibleCharacter ℂ q.2 := by
        rw [← character_irreducibleRepresentation ℂ p.2,
          ← character_irreducibleRepresentation ℂ q.2]
        exact (Representation.char_iso e₂).symm
      exact Prod.ext (irreducibleCharacter_injective ℂ h1) (irreducibleCharacter_injective ℂ h2)
    · intro k
      obtain ⟨p, ⟨e⟩, -⟩ :=
        Representation.existsUnique_nonempty_equiv_externalTensor (irreducibleRepresentation ℂ k)
      refine ⟨p, irreducibleCharacter_injective ℂ <| funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
      rw [irreducibleCharacter_prodIrrFun, ← character_irreducibleRepresentation ℂ k,
        Representation.char_iso e, Representation.char_externalTensor,
        character_irreducibleRepresentation, character_irreducibleRepresentation]

/-- Evaluating the irreducible character `prodIrrEquiv G₁ G₂ (i₁, i₂)` at `(g₁, g₂)` yields the
product `χ_{i₁}(g₁) * χ_{i₂}(g₂)`. -/
@[simp]
theorem irreducibleCharacter_prodIrrEquiv
    (i₁ : Fin (Nat.card (ConjClasses G₁))) (i₂ : Fin (Nat.card (ConjClasses G₂)))
    (g₁ : G₁) (g₂ : G₂) :
    irreducibleCharacter ℂ (prodIrrEquiv G₁ G₂ (i₁, i₂)) (g₁, g₂) =
      irreducibleCharacter ℂ i₁ g₁ * irreducibleCharacter ℂ i₂ g₂ :=
  irreducibleCharacter_prodIrrFun G₁ G₂ (i₁, i₂) g₁ g₂

/-- The degree of `prodIrrEquiv G₁ G₂ (i₁, i₂)` is the product of the degrees of `i₁` and `i₂`. -/
@[simp]
theorem characterDegree_prodIrrEquiv
    (i₁ : Fin (Nat.card (ConjClasses G₁))) (i₂ : Fin (Nat.card (ConjClasses G₂))) :
    characterDegree ℂ (prodIrrEquiv G₁ G₂ (i₁, i₂)) =
      characterDegree ℂ i₁ * characterDegree ℂ i₂ := by
  have h1 : (characterDegree ℂ (prodIrrEquiv G₁ G₂ (i₁, i₂)) : ℂ) =
      ((characterDegree ℂ i₁ * characterDegree ℂ i₂ : ℕ) : ℂ) := by
    rw [← irreducibleCharacter_one ℂ (prodIrrEquiv G₁ G₂ (i₁, i₂)),
      show (1 : G₁ × G₂) = (1, 1) from rfl, irreducibleCharacter_prodIrrEquiv,
      irreducibleCharacter_one, irreducibleCharacter_one, Nat.cast_mul]
  exact Nat.cast_injective h1

variable {G₁ G₂}

/-- **Multiplicativity of block supercharacters on external products**:
`σ_{X₁ ⊠ X₂}(g₁, g₂) = σ_{X₁}(g₁) * σ_{X₂}(g₂)`. -/
theorem supercharacter_prod_block
    (X₁ : Set (Fin (Nat.card (ConjClasses G₁)))) (X₂ : Set (Fin (Nat.card (ConjClasses G₂))))
    (g₁ : G₁) (g₂ : G₂) :
    supercharacter (prodIrrEquiv G₁ G₂ '' (X₁ ×ˢ X₂)) (g₁, g₂) =
      supercharacter X₁ g₁ * supercharacter X₂ g₂ := by
  classical
  rw [supercharacter_def, supercharacter_def, supercharacter_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ ↦ prodIrrEquiv G₁ G₂ p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Set.mem_toFinset] at hp
    exact Set.mem_toFinset.mpr ⟨p, hp, rfl⟩
  · intro p _ q _ h
    exact (prodIrrEquiv G₁ G₂).injective h
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := Set.mem_toFinset.mp hk
    exact ⟨p, Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr hp.1, Set.mem_toFinset.mpr hp.2⟩, rfl⟩
  · intro p _
    rw [characterDegree_prodIrrEquiv, irreducibleCharacter_prodIrrEquiv, Nat.cast_mul]
    ring

/-- **Multiplicativity of squared $L^2$-norms on external products**:
`‖X₁ ⊠ X₂‖₂² = ‖X₁‖₂² * ‖X₂‖₂²`. -/
theorem supercharNormSq_prod_block
    (X₁ : Set (Fin (Nat.card (ConjClasses G₁)))) (X₂ : Set (Fin (Nat.card (ConjClasses G₂)))) :
    supercharNormSq (prodIrrEquiv G₁ G₂ '' (X₁ ×ˢ X₂)) =
      supercharNormSq X₁ * supercharNormSq X₂ := by
  have h1 := supercharacter_prod_block X₁ X₂ (1 : G₁) (1 : G₂)
  rw [show ((1 : G₁), (1 : G₂)) = (1 : G₁ × G₂) from rfl, supercharacter_one, supercharacter_one,
    supercharacter_one, ← Complex.ofReal_mul] at h1
  exact Complex.ofReal_injective h1

end ProdIrrEquiv

section ProductSupercharacterTheory

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]

private theorem isPartition_prod_blocks
    {α₁ α₂ : Type*} {P₁ : Set (Set α₁)} {P₂ : Set (Set α₂)}
    (hP₁ : Setoid.IsPartition P₁) (hP₂ : Setoid.IsPartition P₂) :
    Setoid.IsPartition ((fun p : Set α₁ × Set α₂ ↦ p.1 ×ˢ p.2) '' (P₁ ×ˢ P₂)) := by
  refine ⟨?_, fun ⟨a₁, a₂⟩ ↦ ?_⟩
  · rintro ⟨⟨X₁, X₂⟩, ⟨hX₁, hX₂⟩, hempty⟩
    obtain ⟨x₁, hx₁⟩ := Setoid.nonempty_of_mem_partition hP₁ hX₁
    obtain ⟨x₂, hx₂⟩ := Setoid.nonempty_of_mem_partition hP₂ hX₂
    have hmem : (x₁, x₂) ∈ (∅ : Set (α₁ × α₂)) := hempty ▸ ⟨hx₁, hx₂⟩
    exact hmem
  · obtain ⟨X₁, ⟨hX₁, ha₁⟩, huniq₁⟩ := hP₁.2 a₁
    obtain ⟨X₂, ⟨hX₂, ha₂⟩, huniq₂⟩ := hP₂.2 a₂
    refine ⟨X₁ ×ˢ X₂, ⟨⟨(X₁, X₂), ⟨hX₁, hX₂⟩, rfl⟩, ⟨ha₁, ha₂⟩⟩, ?_⟩
    rintro _ ⟨⟨⟨Y₁, Y₂⟩, ⟨hY₁, hY₂⟩, rfl⟩, ⟨haY₁, haY₂⟩⟩
    rw [huniq₁ Y₁ ⟨hY₁, haY₁⟩, huniq₂ Y₂ ⟨hY₂, haY₂⟩]

private theorem isPartition_image_equiv
    {α β : Type*} (e : α ≃ β) {P : Set (Set α)} (hP : Setoid.IsPartition P) :
    Setoid.IsPartition ((fun S : Set α ↦ e '' S) '' P) := by
  refine ⟨?_, fun b ↦ ?_⟩
  · rintro ⟨S, hS, hempty⟩
    obtain ⟨a, ha⟩ := Setoid.nonempty_of_mem_partition hP hS
    have hmem : e a ∈ (∅ : Set β) := hempty ▸ ⟨a, ha, rfl⟩
    exact hmem
  · obtain ⟨S, ⟨hS, hb⟩, huniq⟩ := hP.2 (e.symm b)
    refine ⟨e '' S, ⟨⟨S, hS, rfl⟩, ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩, ?_⟩
    rintro _ ⟨⟨T, hT, rfl⟩, ⟨a, ha, hab⟩⟩
    have ha_eq : a = e.symm b := by rw [← hab, e.symm_apply_apply]
    rw [huniq T ⟨hT, ha_eq ▸ ha⟩]

private theorem injOn_prod_nonempty {α₁ α₂ : Type*} {P₁ : Set (Set α₁)} {P₂ : Set (Set α₂)}
    (h1 : ∀ S ∈ P₁, S.Nonempty) (h2 : ∀ T ∈ P₂, T.Nonempty) :
    Set.InjOn (fun p : Set α₁ × Set α₂ ↦ p.1 ×ˢ p.2) (P₁ ×ˢ P₂) := by
  rintro ⟨S₁, T₁⟩ ⟨hS₁, hT₁⟩ ⟨S₂, T₂⟩ ⟨_, _⟩ heq
  dsimp only at heq
  obtain ⟨s₁, hs₁⟩ := h1 S₁ hS₁
  obtain ⟨t₁, ht₁⟩ := h2 T₁ hT₁
  refine Prod.ext (Set.ext fun x ↦ ?_) (Set.ext fun y ↦ ?_)
  · constructor
    · intro hx
      exact (show (x, t₁) ∈ S₂ ×ˢ T₂ from heq ▸ ⟨hx, ht₁⟩).1
    · intro hx
      have ht₂ : t₁ ∈ T₂ := (show (s₁, t₁) ∈ S₂ ×ˢ T₂ from heq ▸ ⟨hs₁, ht₁⟩).2
      exact (show (x, t₁) ∈ S₁ ×ˢ T₁ from heq.symm ▸ ⟨hx, ht₂⟩).1
  · constructor
    · intro hy
      exact (show (s₁, y) ∈ S₂ ×ˢ T₂ from heq ▸ ⟨hs₁, hy⟩).2
    · intro hy
      have hs₂ : s₁ ∈ S₂ := (show (s₁, t₁) ∈ S₂ ×ˢ T₂ from heq ▸ ⟨hs₁, ht₁⟩).1
      exact (show (s₁, y) ∈ S₁ ×ˢ T₁ from heq.symm ▸ ⟨hs₂, hy⟩).2

namespace SupercharacterTheory

/-- **The direct product of two supercharacter theories** `𝒯₁ : SupercharacterTheory G₁` and
`𝒯₂ : SupercharacterTheory G₂`: its supercharacter blocks are `prodIrrEquiv '' (X₁ ×ˢ X₂)` and its
superclasses are `K₁ ×ˢ K₂`. -/
noncomputable def prod (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    SupercharacterTheory (G₁ × G₂) where
  supercharBlocks :=
    (fun S ↦ prodIrrEquiv G₁ G₂ '' S) ''
      ((fun p : Set (Fin (Nat.card (ConjClasses G₁))) × Set (Fin (Nat.card (ConjClasses G₂))) ↦
          p.1 ×ˢ p.2) '' (𝒯₁.supercharBlocks ×ˢ 𝒯₂.supercharBlocks))
  superclasses :=
    (fun p : Set G₁ × Set G₂ ↦ p.1 ×ˢ p.2) '' (𝒯₁.superclasses ×ˢ 𝒯₂.superclasses)
  isPartition_supercharBlocks :=
    isPartition_image_equiv (prodIrrEquiv G₁ G₂)
      (isPartition_prod_blocks 𝒯₁.isPartition_supercharBlocks 𝒯₂.isPartition_supercharBlocks)
  isPartition_superclasses :=
    isPartition_prod_blocks 𝒯₁.isPartition_superclasses 𝒯₂.isPartition_superclasses
  singleton_one_mem_superclasses := by
    refine ⟨({1}, {1}), ⟨𝒯₁.singleton_one_mem_superclasses, 𝒯₂.singleton_one_mem_superclasses⟩, ?_⟩
    ext ⟨g₁, g₂⟩
    simp [Prod.ext_iff]
  card_supercharBlocks_eq_card_superclasses := by
    have hinj_e : Function.Injective (fun S : Set _ ↦ prodIrrEquiv G₁ G₂ '' S) :=
      Set.image_injective.mpr (prodIrrEquiv G₁ G₂).injective
    have hinj_X := injOn_prod_nonempty
      (fun X hX ↦ 𝒯₁.nonempty_of_mem_supercharBlocks hX)
      (fun Y hY ↦ 𝒯₂.nonempty_of_mem_supercharBlocks hY)
    have hinj_K := injOn_prod_nonempty
      (fun K hK ↦ 𝒯₁.nonempty_of_mem_superclasses hK)
      (fun L hL ↦ 𝒯₂.nonempty_of_mem_superclasses hL)
    rw [Nat.card_image_of_injective hinj_e, Nat.card_image_of_injOn hinj_X,
      Nat.card_image_of_injOn hinj_K, Nat.card_congr (Equiv.Set.prod _ _),
      Nat.card_congr (Equiv.Set.prod _ _), Nat.card_prod, Nat.card_prod,
      𝒯₁.card_supercharBlocks_eq_card_superclasses, 𝒯₂.card_supercharBlocks_eq_card_superclasses]
  constant_on_superclasses := by
    rintro _ ⟨_, ⟨⟨X₁, X₂⟩, ⟨hX₁, hX₂⟩, rfl⟩, rfl⟩ _ ⟨⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩
      ⟨g₁, g₂⟩ ⟨hg₁, hg₂⟩ ⟨h₁, h₂⟩ ⟨hh₁, hh₂⟩
    rw [supercharacter_prod_block, supercharacter_prod_block,
      𝒯₁.constant_on_superclasses X₁ hX₁ K₁ hK₁ g₁ hg₁ h₁ hh₁,
      𝒯₂.constant_on_superclasses X₂ hX₂ K₂ hK₂ g₂ hg₂ h₂ hh₂]

/-- Membership characterization for the supercharacter blocks of `𝒯₁.prod 𝒯₂`. -/
theorem mem_prod_supercharBlocks_iff (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂)
    {X : Set (Fin (Nat.card (ConjClasses (G₁ × G₂))))} :
    X ∈ (𝒯₁.prod 𝒯₂).supercharBlocks ↔
      ∃ X₁ ∈ 𝒯₁.supercharBlocks, ∃ X₂ ∈ 𝒯₂.supercharBlocks,
        X = prodIrrEquiv G₁ G₂ '' (X₁ ×ˢ X₂) := by
  change X ∈ (fun S ↦ prodIrrEquiv G₁ G₂ '' S) ''
    ((fun p : Set _ × Set _ ↦ p.1 ×ˢ p.2) '' (𝒯₁.supercharBlocks ×ˢ 𝒯₂.supercharBlocks)) ↔ _
  constructor
  · rintro ⟨_, ⟨⟨X₁, X₂⟩, ⟨hX₁, hX₂⟩, rfl⟩, rfl⟩
    exact ⟨X₁, hX₁, X₂, hX₂, rfl⟩
  · rintro ⟨X₁, hX₁, X₂, hX₂, rfl⟩
    exact ⟨X₁ ×ˢ X₂, ⟨(X₁, X₂), ⟨hX₁, hX₂⟩, rfl⟩, rfl⟩

/-- Membership characterization for the superclasses of `𝒯₁.prod 𝒯₂`. -/
theorem mem_prod_superclasses_iff (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂)
    {K : Set (G₁ × G₂)} :
    K ∈ (𝒯₁.prod 𝒯₂).superclasses ↔
      ∃ K₁ ∈ 𝒯₁.superclasses, ∃ K₂ ∈ 𝒯₂.superclasses, K = K₁ ×ˢ K₂ := by
  change K ∈ (fun p : Set G₁ × Set G₂ ↦ p.1 ×ˢ p.2) '' (𝒯₁.superclasses ×ˢ 𝒯₂.superclasses) ↔ _
  constructor
  · rintro ⟨⟨K₁, K₂⟩, ⟨hK₁, hK₂⟩, rfl⟩
    exact ⟨K₁, hK₁, K₂, hK₂, rfl⟩
  · rintro ⟨K₁, hK₁, K₂, hK₂, rfl⟩
    exact ⟨(K₁, K₂), ⟨hK₁, hK₂⟩, rfl⟩

/-- The canonical bijection `𝒯₁.supercharBlocks × 𝒯₂.supercharBlocks ≃ (𝒯₁.prod 𝒯₂).supercharBlocks`
sending `(X₁, X₂)` to `prodIrrEquiv G₁ G₂ '' (X₁ ×ˢ X₂)`. -/
noncomputable def prodSupercharBlocksEquiv
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    𝒯₁.supercharBlocks × 𝒯₂.supercharBlocks ≃ (𝒯₁.prod 𝒯₂).supercharBlocks :=
  Equiv.ofBijective
    (fun p ↦ ⟨prodIrrEquiv G₁ G₂ '' (p.1.1 ×ˢ p.2.1),
      (mem_prod_supercharBlocks_iff 𝒯₁ 𝒯₂).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩) <| by
    constructor
    · rintro ⟨⟨X₁, hX₁⟩, ⟨X₂, hX₂⟩⟩ ⟨⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ h
      have hval := Set.image_injective.mpr (prodIrrEquiv G₁ G₂).injective (congrArg Subtype.val h)
      have hp := injOn_prod_nonempty
        (fun X hX ↦ 𝒯₁.nonempty_of_mem_supercharBlocks hX)
        (fun Y hY ↦ 𝒯₂.nonempty_of_mem_supercharBlocks hY)
        (⟨hX₁, hX₂⟩ : (X₁, X₂) ∈ 𝒯₁.supercharBlocks ×ˢ 𝒯₂.supercharBlocks)
        (⟨hY₁, hY₂⟩ : (Y₁, Y₂) ∈ 𝒯₁.supercharBlocks ×ˢ 𝒯₂.supercharBlocks) hval
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
    · rintro ⟨X, hX⟩
      obtain ⟨X₁, hX₁, X₂, hX₂, rfl⟩ := (mem_prod_supercharBlocks_iff 𝒯₁ 𝒯₂).mp hX
      exact ⟨(⟨X₁, hX₁⟩, ⟨X₂, hX₂⟩), rfl⟩

/-- Underlying set of `prodSupercharBlocksEquiv 𝒯₁ 𝒯₂ (X₁, X₂)`. -/
@[simp]
theorem prodSupercharBlocksEquiv_apply
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂)
    (X₁ : 𝒯₁.supercharBlocks) (X₂ : 𝒯₂.supercharBlocks) :
    (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂ (X₁, X₂) : Set (Fin (Nat.card (ConjClasses (G₁ × G₂))))) =
      prodIrrEquiv G₁ G₂ '' (X₁.1 ×ˢ X₂.1) :=
  (rfl)

/-- The canonical bijection `𝒯₁.superclasses × 𝒯₂.superclasses ≃ (𝒯₁.prod 𝒯₂).superclasses`
sending `(K₁, K₂)` to `K₁ ×ˢ K₂`. -/
noncomputable def prodSuperclassesEquiv
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    𝒯₁.superclasses × 𝒯₂.superclasses ≃ (𝒯₁.prod 𝒯₂).superclasses :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1 ×ˢ p.2.1,
      (mem_prod_superclasses_iff 𝒯₁ 𝒯₂).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩) <| by
    constructor
    · rintro ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩ ⟨⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩ h
      have hp := injOn_prod_nonempty
        (fun K hK ↦ 𝒯₁.nonempty_of_mem_superclasses hK)
        (fun L hL ↦ 𝒯₂.nonempty_of_mem_superclasses hL)
        (⟨hK₁, hK₂⟩ : (K₁, K₂) ∈ 𝒯₁.superclasses ×ˢ 𝒯₂.superclasses)
        (⟨hL₁, hL₂⟩ : (L₁, L₂) ∈ 𝒯₁.superclasses ×ˢ 𝒯₂.superclasses) (congrArg Subtype.val h)
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
    · rintro ⟨K, hK⟩
      obtain ⟨K₁, hK₁, K₂, hK₂, rfl⟩ := (mem_prod_superclasses_iff 𝒯₁ 𝒯₂).mp hK
      exact ⟨(⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩), rfl⟩

/-- Underlying set of `prodSuperclassesEquiv 𝒯₁ 𝒯₂ (K₁, K₂)`. -/
@[simp]
theorem prodSuperclassesEquiv_apply
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂)
    (K₁ : 𝒯₁.superclasses) (K₂ : 𝒯₂.superclasses) :
    (prodSuperclassesEquiv 𝒯₁ 𝒯₂ (K₁, K₂) : Set (G₁ × G₂)) = K₁.1 ×ˢ K₂.1 :=
  (rfl)

/-- Supercharacter evaluation on a product supercharacter theory factors multiplicatively. -/
theorem evalSupercharacter_prod
    (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂)
    (X₁ : 𝒯₁.supercharBlocks) (X₂ : 𝒯₂.supercharBlocks)
    (K₁ : 𝒯₁.superclasses) (K₂ : 𝒯₂.superclasses) :
    (𝒯₁.prod 𝒯₂).evalSupercharacter
        (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂ (X₁, X₂))
        (prodSuperclassesEquiv 𝒯₁ 𝒯₂ (K₁, K₂)) =
      𝒯₁.evalSupercharacter X₁ K₁ * 𝒯₂.evalSupercharacter X₂ K₂ := by
  obtain ⟨g₁, hg₁⟩ := 𝒯₁.nonempty_of_mem_superclasses K₁.2
  obtain ⟨g₂, hg₂⟩ := 𝒯₂.nonempty_of_mem_superclasses K₂.2
  rw [(𝒯₁.prod 𝒯₂).evalSupercharacter_eq_of_mem _ _ (show (g₁, g₂) ∈ K₁.1 ×ˢ K₂.1 from ⟨hg₁, hg₂⟩),
    prodSupercharBlocksEquiv_apply, supercharacter_prod_block,
    𝒯₁.evalSupercharacter_eq_of_mem X₁ K₁ hg₁, 𝒯₂.evalSupercharacter_eq_of_mem X₂ K₂ hg₂]

/-- **Kronecker product identification of the supercharacter table**: reindexing
`(𝒯₁.prod 𝒯₂).table` along `(prodSupercharBlocksEquiv, prodSuperclassesEquiv)` equals
`Matrix.kronecker 𝒯₁.table 𝒯₂.table`. -/
theorem table_prod_reindexed (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    (𝒯₁.prod 𝒯₂).table.submatrix
        (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂) (prodSuperclassesEquiv 𝒯₁ 𝒯₂) =
      Matrix.kronecker 𝒯₁.table 𝒯₂.table := by
  ext ⟨X₁, X₂⟩ ⟨K₁, K₂⟩
  change (𝒯₁.prod 𝒯₂).table (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂ (X₁, X₂))
      (prodSuperclassesEquiv 𝒯₁ 𝒯₂ (K₁, K₂)) =
    𝒯₁.table X₁ K₁ * 𝒯₂.table X₂ K₂
  simp only [table_apply]
  exact evalSupercharacter_prod 𝒯₁ 𝒯₂ X₁ X₂ K₁ K₂

/-- **Kronecker product identification of the unitary supercharacter table**: reindexing
`(𝒯₁.prod 𝒯₂).unitaryTable` along `(prodSupercharBlocksEquiv, prodSuperclassesEquiv)` equals
`Matrix.kronecker 𝒯₁.unitaryTable 𝒯₂.unitaryTable`. -/
theorem unitaryTable_prod_reindexed (𝒯₁ : SupercharacterTheory G₁) (𝒯₂ : SupercharacterTheory G₂) :
    (𝒯₁.prod 𝒯₂).unitaryTable.submatrix
        (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂) (prodSuperclassesEquiv 𝒯₁ 𝒯₂) =
      Matrix.kronecker 𝒯₁.unitaryTable 𝒯₂.unitaryTable := by
  ext ⟨X₁, X₂⟩ ⟨K₁, K₂⟩
  change (𝒯₁.prod 𝒯₂).unitaryTable (prodSupercharBlocksEquiv 𝒯₁ 𝒯₂ (X₁, X₂))
      (prodSuperclassesEquiv 𝒯₁ 𝒯₂ (K₁, K₂)) =
    𝒯₁.unitaryTable X₁ K₁ * 𝒯₂.unitaryTable X₂ K₂
  simp only [unitaryTable_apply, prodSupercharBlocksEquiv_apply, prodSuperclassesEquiv_apply]
  rw [evalSupercharacter_prod, supercharNormSq_prod_block,
    Nat.card_prod, Nat.card_congr (Equiv.Set.prod K₁.1 K₂.1), Nat.card_prod]
  have hG : Real.sqrt ((Nat.card G₁ * Nat.card G₂ : ℕ) : ℝ) =
      Real.sqrt (Nat.card G₁ : ℝ) * Real.sqrt (Nat.card G₂ : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hK : Real.sqrt ((Nat.card K₁.1 * Nat.card K₂.1 : ℕ) : ℝ) =
      Real.sqrt (Nat.card K₁.1 : ℝ) * Real.sqrt (Nat.card K₂.1 : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  have hX : Real.sqrt (supercharNormSq X₁.1 * supercharNormSq X₂.1) =
      Real.sqrt (supercharNormSq X₁.1) * Real.sqrt (supercharNormSq X₂.1) :=
    Real.sqrt_mul (𝒯₁.supercharNormSq_pos_of_mem X₁.2).le _
  rw [hG, hK, hX]
  push_cast
  rw [mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
  ring

end SupercharacterTheory

end ProductSupercharacterTheory

section AutomorphismProductCompatibility

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- The group homomorphism `MulAut G₁ × MulAut G₂ →* MulAut (G₁ × G₂)` acting componentwise on
`G₁ × G₂`. -/
def mulAutProdHom : MulAut G₁ × MulAut G₂ →* MulAut (G₁ × G₂) where
  toFun p := MulEquiv.prodCongr p.1 p.2
  map_one' := by
    ext ⟨g₁, g₂⟩ <;> rfl
  map_mul' p q := by
    ext ⟨g₁, g₂⟩ <;> rfl

/-- Componentwise evaluation of `mulAutProdHom`. -/
@[simp]
theorem mulAutProdHom_apply (φ₁ : MulAut G₁) (φ₂ : MulAut G₂) (g₁ : G₁) (g₂ : G₂) :
    mulAutProdHom (φ₁, φ₂) (g₁, g₂) = (φ₁ g₁, φ₂ g₂) :=
  (rfl)

/-- Componentwise evaluation of `(mulAutProdHom (φ₁, φ₂))⁻¹`. -/
theorem mulAutProdHom_inv_apply (φ₁ : MulAut G₁) (φ₂ : MulAut G₂) (g₁ : G₁) (g₂ : G₂) :
    (mulAutProdHom (φ₁, φ₂))⁻¹ (g₁, g₂) = (φ₁⁻¹ g₁, φ₂⁻¹ g₂) :=
  (rfl)

/-- The direct product `H₁ × H₂` of automorphism subgroups embedded into `MulAut (G₁ × G₂)` via
`mulAutProdHom`. -/
def subgroupAutProd (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    Subgroup (MulAut (G₁ × G₂)) :=
  (H₁.prod H₂).map mulAutProdHom

/-- Membership characterization for `subgroupAutProd H₁ H₂`. -/
theorem mem_subgroupAutProd_iff (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    {φ : MulAut (G₁ × G₂)} :
    φ ∈ subgroupAutProd H₁ H₂ ↔ ∃ φ₁ ∈ H₁, ∃ φ₂ ∈ H₂, mulAutProdHom (φ₁, φ₂) = φ := by
  simp only [subgroupAutProd, Subgroup.mem_map, Subgroup.mem_prod, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

variable [Finite G₁] [Finite G₂]

/-- Equivariance of `prodIrrEquiv` under `mulAutProdHom`. -/
theorem mulAutIrrPerm_mulAutProdHom (φ₁ : MulAut G₁) (φ₂ : MulAut G₂)
    (i₁ : Fin (Nat.card (ConjClasses G₁))) (i₂ : Fin (Nat.card (ConjClasses G₂))) :
    mulAutIrrPerm (mulAutProdHom (φ₁, φ₂)) (prodIrrEquiv G₁ G₂ (i₁, i₂)) =
      prodIrrEquiv G₁ G₂ (mulAutIrrPerm φ₁ i₁, mulAutIrrPerm φ₂ i₂) := by
  apply irreducibleCharacter_injective ℂ
  ext ⟨g₁, g₂⟩
  rw [mulAutIrrPerm_apply, irreducibleCharacter_mulAutIrrEquiv, mulAutProdHom_inv_apply,
    irreducibleCharacter_prodIrrEquiv, irreducibleCharacter_prodIrrEquiv, mulAutIrrPerm_apply,
    mulAutIrrPerm_apply, irreducibleCharacter_mulAutIrrEquiv, irreducibleCharacter_mulAutIrrEquiv]

/-- **Compatibility of direct products with automorphism supercharacter theories**:
`ofSubgroupAut (subgroupAutProd H₁ H₂) = (ofSubgroupAut H₁).prod (ofSubgroupAut H₂)`. -/
theorem SupercharacterTheory.ofSubgroupAut_prod
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    SupercharacterTheory.ofSubgroupAut (subgroupAutProd H₁ H₂) =
      (SupercharacterTheory.ofSubgroupAut H₁).prod (SupercharacterTheory.ofSubgroupAut H₂) := by
  apply SupercharacterTheory.ext
  · ext X
    rw [SupercharacterTheory.ofSubgroupAut_supercharBlocks, mem_autSupercharBlocks_iff,
      SupercharacterTheory.mem_prod_supercharBlocks_iff]
    simp_rw [SupercharacterTheory.ofSubgroupAut_supercharBlocks, mem_autSupercharBlocks_iff]
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (prodIrrEquiv G₁ G₂).surjective k
      refine ⟨{j₁ | ∃ φ₁ ∈ H₁, mulAutIrrPerm φ₁ i₁ = j₁}, ⟨i₁, rfl⟩,
        {j₂ | ∃ φ₂ ∈ H₂, mulAutIrrPerm φ₂ i₂ = j₂}, ⟨i₂, rfl⟩, ?_⟩
      ext l
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (prodIrrEquiv G₁ G₂).surjective l
      simp only [Set.mem_ofPred_eq, mem_subgroupAutProd_iff, Set.mem_image, Set.mem_prod,
        Prod.exists]
      constructor
      · rintro ⟨φ, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, h⟩
        rw [mulAutIrrPerm_mulAutProdHom] at h
        have hp := (prodIrrEquiv G₁ G₂).injective h
        exact ⟨j₁, j₂, ⟨⟨φ₁, hφ₁, congrArg Prod.fst hp⟩, ⟨φ₂, hφ₂, congrArg Prod.snd hp⟩⟩, rfl⟩
      · rintro ⟨a₁, a₂, ⟨⟨φ₁, hφ₁, rfl⟩, ⟨φ₂, hφ₂, rfl⟩⟩, h⟩
        refine ⟨mulAutProdHom (φ₁, φ₂), ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, ?_⟩
        rw [mulAutIrrPerm_mulAutProdHom, h]
    · rintro ⟨_, ⟨i₁, rfl⟩, _, ⟨i₂, rfl⟩, rfl⟩
      refine ⟨prodIrrEquiv G₁ G₂ (i₁, i₂), ?_⟩
      ext l
      obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (prodIrrEquiv G₁ G₂).surjective l
      simp only [Set.mem_ofPred_eq, mem_subgroupAutProd_iff, Set.mem_image, Set.mem_prod,
        Prod.exists]
      constructor
      · rintro ⟨a₁, a₂, ⟨⟨φ₁, hφ₁, rfl⟩, ⟨φ₂, hφ₂, rfl⟩⟩, h⟩
        refine ⟨mulAutProdHom (φ₁, φ₂), ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, ?_⟩
        rw [mulAutIrrPerm_mulAutProdHom, h]
      · rintro ⟨φ, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, h⟩
        rw [mulAutIrrPerm_mulAutProdHom] at h
        have hp := (prodIrrEquiv G₁ G₂).injective h
        exact ⟨j₁, j₂, ⟨⟨φ₁, hφ₁, congrArg Prod.fst hp⟩, ⟨φ₂, hφ₂, congrArg Prod.snd hp⟩⟩, rfl⟩
  · ext K
    rw [SupercharacterTheory.ofSubgroupAut_superclasses, mem_autSuperclasses_iff,
      SupercharacterTheory.mem_prod_superclasses_iff]
    simp_rw [SupercharacterTheory.ofSubgroupAut_superclasses, mem_autSuperclasses_iff]
    constructor
    · rintro ⟨⟨g₁, g₂⟩, rfl⟩
      refine ⟨{h₁ | ∃ φ₁ ∈ H₁, IsConj (φ₁ g₁) h₁}, ⟨g₁, rfl⟩,
        {h₂ | ∃ φ₂ ∈ H₂, IsConj (φ₂ g₂) h₂}, ⟨g₂, rfl⟩, ?_⟩
      ext ⟨h₁, h₂⟩
      simp only [Set.mem_ofPred_eq, mem_subgroupAutProd_iff, Set.mem_prod]
      constructor
      · rintro ⟨φ, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, hconj⟩
        rw [mulAutProdHom_apply, Prod.isConj_iff] at hconj
        exact ⟨⟨φ₁, hφ₁, hconj.1⟩, ⟨φ₂, hφ₂, hconj.2⟩⟩
      · rintro ⟨⟨φ₁, hφ₁, hc₁⟩, ⟨φ₂, hφ₂, hc₂⟩⟩
        exact ⟨mulAutProdHom (φ₁, φ₂), ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩,
          (Prod.isConj_iff _ _).mpr ⟨hc₁, hc₂⟩⟩
    · rintro ⟨_, ⟨g₁, rfl⟩, _, ⟨g₂, rfl⟩, rfl⟩
      refine ⟨(g₁, g₂), ?_⟩
      ext ⟨h₁, h₂⟩
      simp only [Set.mem_ofPred_eq, mem_subgroupAutProd_iff, Set.mem_prod]
      constructor
      · rintro ⟨⟨φ₁, hφ₁, hc₁⟩, ⟨φ₂, hφ₂, hc₂⟩⟩
        exact ⟨mulAutProdHom (φ₁, φ₂), ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩,
          (Prod.isConj_iff _ _).mpr ⟨hc₁, hc₂⟩⟩
      · rintro ⟨φ, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, hconj⟩
        rw [mulAutProdHom_apply, Prod.isConj_iff] at hconj
        exact ⟨⟨φ₁, hφ₁, hconj.1⟩, ⟨φ₂, hφ₂, hconj.2⟩⟩

/-- Canonical bijection on supercharacter blocks between `(ofSubgroupAut H₁) × (ofSubgroupAut H₂)`
and `ofSubgroupAut (subgroupAutProd H₁ H₂)`. -/
noncomputable def autProdSupercharBlocksEquiv
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    (SupercharacterTheory.ofSubgroupAut H₁).supercharBlocks ×
        (SupercharacterTheory.ofSubgroupAut H₂).supercharBlocks ≃
      (SupercharacterTheory.ofSubgroupAut (subgroupAutProd H₁ H₂)).supercharBlocks :=
  (SupercharacterTheory.prodSupercharBlocksEquiv
    (SupercharacterTheory.ofSubgroupAut H₁) (SupercharacterTheory.ofSubgroupAut H₂)).trans
    (Equiv.subtypeEquivRight fun X ↦ by rw [SupercharacterTheory.ofSubgroupAut_prod])

/-- Underlying set of `autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂)`. -/
@[simp]
theorem autProdSupercharBlocksEquiv_val
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    (X₁ : (SupercharacterTheory.ofSubgroupAut H₁).supercharBlocks)
    (X₂ : (SupercharacterTheory.ofSubgroupAut H₂).supercharBlocks) :
    (autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂) :
        Set (Fin (Nat.card (ConjClasses (G₁ × G₂))))) =
      prodIrrEquiv G₁ G₂ '' (X₁.1 ×ˢ X₂.1) :=
  (rfl)

/-- Canonical bijection on superclasses between `(ofSubgroupAut H₁) × (ofSubgroupAut H₂)` and
`ofSubgroupAut (subgroupAutProd H₁ H₂)`. -/
noncomputable def autProdSuperclassesEquiv
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    (SupercharacterTheory.ofSubgroupAut H₁).superclasses ×
        (SupercharacterTheory.ofSubgroupAut H₂).superclasses ≃
      (SupercharacterTheory.ofSubgroupAut (subgroupAutProd H₁ H₂)).superclasses :=
  (SupercharacterTheory.prodSuperclassesEquiv
    (SupercharacterTheory.ofSubgroupAut H₁) (SupercharacterTheory.ofSubgroupAut H₂)).trans
    (Equiv.subtypeEquivRight fun K ↦ by rw [SupercharacterTheory.ofSubgroupAut_prod])

/-- Underlying set of `autProdSuperclassesEquiv H₁ H₂ (K₁, K₂)`. -/
@[simp]
theorem autProdSuperclassesEquiv_val
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    (K₁ : (SupercharacterTheory.ofSubgroupAut H₁).superclasses)
    (K₂ : (SupercharacterTheory.ofSubgroupAut H₂).superclasses) :
    (autProdSuperclassesEquiv H₁ H₂ (K₁, K₂) : Set (G₁ × G₂)) = K₁.1 ×ˢ K₂.1 :=
  (rfl)

/-- **Multiplicativity of superclass factorization counts on direct products**:
`a(I₁ × I₂, J₁ × J₂; (z₁, z₂)) = a(I₁, J₁; z₁) * a(I₂, J₂; z₂)`. -/
theorem superclassFactorCount_prod (I₁ J₁ : Set G₁) (I₂ J₂ : Set G₂) (z₁ : G₁) (z₂ : G₂) :
    superclassFactorCount (I₁ ×ˢ I₂) (J₁ ×ˢ J₂) (z₁, z₂) =
      superclassFactorCount I₁ J₁ z₁ * superclassFactorCount I₂ J₂ z₂ := by
  classical
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype J₁ := Fintype.ofFinite J₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  let _ : Fintype J₂ := Fintype.ofFinite J₂
  let _ : Fintype (I₁ ×ˢ I₂ : Set (G₁ × G₂)) := Fintype.ofFinite _
  let _ : Fintype (J₁ ×ˢ J₂ : Set (G₁ × G₂)) := Fintype.ofFinite _
  rw [superclassFactorCount_def, superclassFactorCount_def, superclassFactorCount_def,
    ← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ?_ ?_ ?_
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_prod,
      Prod.mk_mul_mk, Prod.mk.injEq] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩, ⟨⟨hp.1.1.2, hp.1.2.2⟩, hp.2.2⟩⟩
  · rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ _ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ hq
    simp only [Finset.mem_product, Finset.mem_filter, Set.mem_toFinset] at hq
    refine ⟨((x₁, x₂), (y₁, y₂)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Set.mem_toFinset, Set.mem_prod,
      Prod.mk_mul_mk, Prod.mk.injEq]
    exact ⟨⟨⟨hq.1.1.1, hq.2.1.1⟩, ⟨hq.1.1.2, hq.2.1.2⟩⟩, ⟨hq.1.2, hq.2.2⟩⟩

/-- **Multiplicativity of automorphism superclass structure constants on direct products**:
`a_{I₁ × I₂, J₁ × J₂, K₁ × K₂} = a_{I₁, J₁, K₁} * a_{I₂, J₂, K₂}`. -/
theorem autSuperclassConst_prod
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    (I₁ J₁ K₁ : (SupercharacterTheory.ofSubgroupAut H₁).superclasses)
    (I₂ J₂ K₂ : (SupercharacterTheory.ofSubgroupAut H₂).superclasses) :
    autSuperclassConst (subgroupAutProd H₁ H₂)
        (autProdSuperclassesEquiv H₁ H₂ (I₁, I₂))
        (autProdSuperclassesEquiv H₁ H₂ (J₁, J₂))
        (autProdSuperclassesEquiv H₁ H₂ (K₁, K₂)) =
      autSuperclassConst H₁ I₁ J₁ K₁ * autSuperclassConst H₂ I₂ J₂ K₂ := by
  obtain ⟨z₁, hz₁⟩ := (SupercharacterTheory.ofSubgroupAut H₁).nonempty_of_mem_superclasses K₁.2
  obtain ⟨z₂, hz₂⟩ := (SupercharacterTheory.ofSubgroupAut H₂).nonempty_of_mem_superclasses K₂.2
  have hz : (z₁, z₂) ∈ (autProdSuperclassesEquiv H₁ H₂ (K₁, K₂)).1 := by
    rw [autProdSuperclassesEquiv_val]
    exact ⟨hz₁, hz₂⟩
  rw [autSuperclassConst_eq_of_mem (subgroupAutProd H₁ H₂) _ _ _ hz,
    autSuperclassConst_eq_of_mem H₁ I₁ J₁ K₁ hz₁,
    autSuperclassConst_eq_of_mem H₂ I₂ J₂ K₂ hz₂,
    autProdSuperclassesEquiv_val, autProdSuperclassesEquiv_val,
    superclassFactorCount_prod]

/-- **Kronecker factorization of superclass multiplication matrices**:
reindexing `M_{I₁ × I₂}` along `autProdSuperclassesEquiv` gives `M_{I₁} ⊗ₖ M_{I₂}`. -/
theorem autSuperclassMatrix_prod_reindexed
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    (I₁ : (SupercharacterTheory.ofSubgroupAut H₁).superclasses)
    (I₂ : (SupercharacterTheory.ofSubgroupAut H₂).superclasses) :
    (autSuperclassMatrix (subgroupAutProd H₁ H₂)
        (autProdSuperclassesEquiv H₁ H₂ (I₁, I₂))).submatrix
        (autProdSuperclassesEquiv H₁ H₂) (autProdSuperclassesEquiv H₁ H₂) =
      Matrix.kronecker (autSuperclassMatrix H₁ I₁) (autSuperclassMatrix H₂ I₂) := by
  ext ⟨J₁, J₂⟩ ⟨K₁, K₂⟩
  change autSuperclassMatrix (subgroupAutProd H₁ H₂)
      (autProdSuperclassesEquiv H₁ H₂ (I₁, I₂))
      (autProdSuperclassesEquiv H₁ H₂ (J₁, J₂))
      (autProdSuperclassesEquiv H₁ H₂ (K₁, K₂)) =
    autSuperclassMatrix H₁ I₁ J₁ K₁ * autSuperclassMatrix H₂ I₂ J₂ K₂
  simp only [autSuperclassMatrix_apply, autSuperclassConst_prod, Nat.cast_mul]

/-- **Kronecker factorization of the intertwining eigenmatrix**:
reindexing `W` of `subgroupAutProd H₁ H₂` along
`(autProdSuperclassesEquiv, autProdSupercharBlocksEquiv)` gives `W₁ ⊗ₖ W₂`. -/
theorem autEigenMatrix_prod_reindexed
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂)) :
    (autEigenMatrix (subgroupAutProd H₁ H₂)).submatrix
        (autProdSuperclassesEquiv H₁ H₂) (autProdSupercharBlocksEquiv H₁ H₂) =
      Matrix.kronecker (autEigenMatrix H₁) (autEigenMatrix H₂) := by
  ext ⟨J₁, J₂⟩ ⟨X₁, X₂⟩
  change autEigenMatrix (subgroupAutProd H₁ H₂)
      (autProdSuperclassesEquiv H₁ H₂ (J₁, J₂))
      (autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂)) =
    autEigenMatrix H₁ J₁ X₁ * autEigenMatrix H₂ J₂ X₂
  simp only [autEigenMatrix_apply, autProdSuperclassesEquiv_val, autProdSupercharBlocksEquiv_val]
  obtain ⟨g₁, hg₁⟩ := (SupercharacterTheory.ofSubgroupAut H₁).nonempty_of_mem_superclasses J₁.2
  obtain ⟨g₂, hg₂⟩ := (SupercharacterTheory.ofSubgroupAut H₂).nonempty_of_mem_superclasses J₂.2
  have hg : (g₁, g₂) ∈ (autProdSuperclassesEquiv H₁ H₂ (J₁, J₂)).1 := by
    rw [autProdSuperclassesEquiv_val]
    exact ⟨hg₁, hg₂⟩
  rw [(SupercharacterTheory.ofSubgroupAut (subgroupAutProd H₁ H₂)).evalSupercharacter_eq_of_mem
        _ _ hg,
    autProdSupercharBlocksEquiv_val, supercharacter_prod_block, supercharNormSq_prod_block,
    (SupercharacterTheory.ofSubgroupAut H₁).evalSupercharacter_eq_of_mem X₁ J₁ hg₁,
    (SupercharacterTheory.ofSubgroupAut H₂).evalSupercharacter_eq_of_mem X₂ J₂ hg₂,
    Nat.card_congr (Equiv.Set.prod J₁.1 J₂.1), Nat.card_prod]
  push_cast
  ring

/-- **Kronecker factorization of the diagonal eigenvalue matrices**:
reindexing `D_{I₁ × I₂}` along `autProdSupercharBlocksEquiv` gives `D_{I₁} ⊗ₖ D_{I₂}`. -/
theorem autDiagMatrix_prod_reindexed
    (H₁ : Subgroup (MulAut G₁)) (H₂ : Subgroup (MulAut G₂))
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H₁).supercharBlocks]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut H₂).supercharBlocks]
    [DecidableEq (SupercharacterTheory.ofSubgroupAut (subgroupAutProd H₁ H₂)).supercharBlocks]
    (I₁ : (SupercharacterTheory.ofSubgroupAut H₁).superclasses)
    (I₂ : (SupercharacterTheory.ofSubgroupAut H₂).superclasses) :
    (autDiagMatrix (subgroupAutProd H₁ H₂)
        (autProdSuperclassesEquiv H₁ H₂ (I₁, I₂))).submatrix
        (autProdSupercharBlocksEquiv H₁ H₂) (autProdSupercharBlocksEquiv H₁ H₂) =
      Matrix.kronecker (autDiagMatrix H₁ I₁) (autDiagMatrix H₂ I₂) := by
  ext ⟨X₁, X₂⟩ ⟨Y₁, Y₂⟩
  change autDiagMatrix (subgroupAutProd H₁ H₂)
      (autProdSuperclassesEquiv H₁ H₂ (I₁, I₂))
      (autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂))
      (autProdSupercharBlocksEquiv H₁ H₂ (Y₁, Y₂)) =
    autDiagMatrix H₁ I₁ X₁ Y₁ * autDiagMatrix H₂ I₂ X₂ Y₂
  simp only [autDiagMatrix_def, Matrix.diagonal_apply]
  have heq_iff : autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂) =
      autProdSupercharBlocksEquiv H₁ H₂ (Y₁, Y₂) ↔ X₁ = Y₁ ∧ X₂ = Y₂ := by
    rw [(autProdSupercharBlocksEquiv H₁ H₂).injective.eq_iff, Prod.mk.injEq]
  by_cases h1 : X₁ = Y₁
  · subst h1
    by_cases h2 : X₂ = Y₂
    · subst h2
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
      have hW := congrFun (congrFun (autEigenMatrix_prod_reindexed H₁ H₂) (I₁, I₂)) (X₁, X₂)
      exact hW
    · have hne : autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂) ≠
          autProdSupercharBlocksEquiv H₁ H₂ (X₁, Y₂) := fun h ↦ h2 (heq_iff.mp h).2
      rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right h2, mul_zero]
  · have hne : autProdSupercharBlocksEquiv H₁ H₂ (X₁, X₂) ≠
        autProdSupercharBlocksEquiv H₁ H₂ (Y₁, Y₂) := fun h ↦ h1 (heq_iff.mp h).1
    rw [ite_eq_right hne, ite_eq_right h1, zero_mul]

end AutomorphismProductCompatibility

end PaperLib.RepresentationTheory.Rep.Supercharacter

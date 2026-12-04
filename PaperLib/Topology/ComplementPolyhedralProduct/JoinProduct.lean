module

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic

/-!
# Join, Cojoin, and Cone Product Decompositions

Under a disjoint-sum index decomposition $\alpha \oplus \beta$, combinatorial joins
`LowerSet.sumJoin` on polyhedral products and combinatorial cojoins `LowerSet.sumCojoin` on
complement polyhedral products decompose into Cartesian products, while their dual counterparts
decompose into unions of coordinate cylinder blocks and cones (`sumJoin` with $\top$) factor off
full ambient product factors simultaneously for both $\mathcal{Z}$ and $\mathcal{U}$.

Working at full dependent generality for an arbitrary family
$X : \alpha \oplus \beta \to \mathrm{Type}^*$ and subsets
$A : \forall k : \alpha \oplus \beta,\, \mathrm{Set}(X_k)$ via `Equiv.sumPiEquivProdPi` and
`Homeomorph.sumPiEquivProdPi`, this module establishes support pullback compatibility, set-image
and preimage decompositions, explicit join/cojoin/simplicial-join/cone homeomorphisms with
`@[simp, grind =]` coordinate evaluations, and concrete `Nontrivial` witnesses on
$\mathrm{Fin}\,2 \oplus \mathrm{Fin}\,1 \to \mathbb{R}$.

## Main declarations

- `TopologicalSpace.preimage_inl_polyhedralSupport`,
  `TopologicalSpace.preimage_inr_polyhedralSupport`: outside-$A$ support pullbacks along `Sum.inl`
  and `Sum.inr`.
- `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_sumJoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_complementPolyhedralProduct_sumJoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_complementPolyhedralProduct_sumCojoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_sumCojoin`: set-theoretic product and
  cylinder-union decompositions under `Equiv.sumPiEquivProdPi`.
- `TopologicalSpace.polyhedralProductSumJoinHomeomorph`,
  `TopologicalSpace.polyhedralProductSimplicialJoinHomeomorph`,
  `TopologicalSpace.polyhedralProductAbstractJoinHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductSumCojoinHomeomorph`: explicit join and cojoin
  product homeomorphisms.
- `TopologicalSpace.polyhedralProductConeRightHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductConeRightHomeomorph`,
  `TopologicalSpace.polyhedralProductConeLeftHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductConeLeftHomeomorph`: simultaneous cone product
  homeomorphisms for $\mathcal{Z}$ and $\mathcal{U}$.

## Source correspondence

- `\label{sec:complement_polyhedral_product}`:
  `TopologicalSpace.polyhedralProductSumJoinHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductSumCojoinHomeomorph`,
  `TopologicalSpace.polyhedralProductConeRightHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductConeRightHomeomorph`
- `\label{subsec:join_product_decomposition}`:
  `TopologicalSpace.preimage_inl_polyhedralSupport`,
  `TopologicalSpace.preimage_inr_polyhedralSupport`,
  `TopologicalSpace.mem_polyhedralProduct_sumJoin_iff`,
  `TopologicalSpace.mem_complementPolyhedralProduct_sumJoin_iff`,
  `TopologicalSpace.mem_polyhedralProduct_sumCojoin_iff`,
  `TopologicalSpace.mem_complementPolyhedralProduct_sumCojoin_iff`
- `\label{thm:join_cojoin_decomposition}`:
  `TopologicalSpace.preimage_sumPiEquivProdPi_symm_polyhedralProduct_sumJoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_sumJoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_complementPolyhedralProduct_sumJoin`,
  `TopologicalSpace.preimage_sumPiEquivProdPi_symm_complementPolyhedralProduct_sumCojoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_complementPolyhedralProduct_sumCojoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_sumCojoin`,
  `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_join`,
  `TopologicalSpace.image_sumPiEquivProdPi_polyhedralProduct_abstractJoin`,
  `TopologicalSpace.polyhedralProductSumJoinHomeomorph`,
  `TopologicalSpace.polyhedralProductSimplicialJoinHomeomorph`,
  `TopologicalSpace.polyhedralProductAbstractJoinHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductSumCojoinHomeomorph`,
  `TopologicalSpace.polyhedralProductConeRightHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductConeRightHomeomorph`,
  `TopologicalSpace.polyhedralProductConeLeftHomeomorph`,
  `TopologicalSpace.complementPolyhedralProductConeLeftHomeomorph`
-/

@[expose] public section

namespace TopologicalSpace

/-! ### Support compatibility and set-theoretic join/cojoin decompositions -/

section SetTheory

variable {α β : Type*} {X : α ⊕ β → Type*}

/-- Pulling back `polyhedralSupport A x` along `Sum.inl` yields the outside-$A$ support of the left
coordinate tuple `fun i ↦ x (.inl i)`. -/
@[simp, grind =]
theorem preimage_inl_polyhedralSupport (A : ∀ k : α ⊕ β, Set (X k)) (x : ∀ k, X k) :
    Sum.inl ⁻¹' polyhedralSupport A x =
      polyhedralSupport (fun i ↦ A (.inl i)) (fun i ↦ x (.inl i)) := by
  ext i; simp

/-- Pulling back `polyhedralSupport A x` along `Sum.inr` yields the outside-$A$ support of the right
coordinate tuple `fun j ↦ x (.inr j)`. -/
@[simp, grind =]
theorem preimage_inr_polyhedralSupport (A : ∀ k : α ⊕ β, Set (X k)) (x : ∀ k, X k) :
    Sum.inr ⁻¹' polyhedralSupport A x =
      polyhedralSupport (fun j ↦ A (.inr j)) (fun j ↦ x (.inr j)) := by
  ext j; simp

/-- A tuple $x \in \prod_{k \in \alpha \oplus \beta} X_k$ lies in
`polyhedralProduct A (F.sumJoin G)` iff its left and right projections lie in the factor polyhedral
products. -/
theorem mem_polyhedralProduct_sumJoin_iff {A : ∀ k : α ⊕ β, Set (X k)}
    {F : LowerSet (Set α)} {G : LowerSet (Set β)} {x : ∀ k, X k} :
    x ∈ polyhedralProduct A (F.sumJoin G) ↔
      (fun i ↦ x (.inl i)) ∈ polyhedralProduct (fun i ↦ A (.inl i)) F ∧
        (fun j ↦ x (.inr j)) ∈ polyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [mem_polyhedralProduct_iff, LowerSet.mem_sumJoin_iff, preimage_inl_polyhedralSupport,
    preimage_inr_polyhedralSupport, mem_polyhedralProduct_iff, mem_polyhedralProduct_iff]

/-- A tuple $x \in \prod_{k \in \alpha \oplus \beta} X_k$ lies in
`complementPolyhedralProduct A (F.sumJoin G)` iff its left or right projection lies in the factor
complement polyhedral product. -/
theorem mem_complementPolyhedralProduct_sumJoin_iff {A : ∀ k : α ⊕ β, Set (X k)}
    {F : LowerSet (Set α)} {G : LowerSet (Set β)} {x : ∀ k, X k} :
    x ∈ complementPolyhedralProduct A (F.sumJoin G) ↔
      (fun i ↦ x (.inl i)) ∈ complementPolyhedralProduct (fun i ↦ A (.inl i)) F ∨
        (fun j ↦ x (.inr j)) ∈ complementPolyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [← compl_polyhedralProduct, Set.mem_compl_iff, mem_polyhedralProduct_sumJoin_iff, not_and_or,
    ← Set.mem_compl_iff, ← Set.mem_compl_iff, compl_polyhedralProduct, compl_polyhedralProduct]

/-- A tuple $x \in \prod_{k \in \alpha \oplus \beta} X_k$ lies in
`polyhedralProduct A (F.sumCojoin G)` iff its left or right projection lies in the factor
polyhedral product. -/
theorem mem_polyhedralProduct_sumCojoin_iff {A : ∀ k : α ⊕ β, Set (X k)}
    {F : LowerSet (Set α)} {G : LowerSet (Set β)} {x : ∀ k, X k} :
    x ∈ polyhedralProduct A (F.sumCojoin G) ↔
      (fun i ↦ x (.inl i)) ∈ polyhedralProduct (fun i ↦ A (.inl i)) F ∨
        (fun j ↦ x (.inr j)) ∈ polyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [mem_polyhedralProduct_iff, LowerSet.mem_sumCojoin_iff, preimage_inl_polyhedralSupport,
    preimage_inr_polyhedralSupport, mem_polyhedralProduct_iff, mem_polyhedralProduct_iff]

/-- A tuple $x \in \prod_{k \in \alpha \oplus \beta} X_k$ lies in
`complementPolyhedralProduct A (F.sumCojoin G)` iff both projections lie in the factor complement
polyhedral products. -/
theorem mem_complementPolyhedralProduct_sumCojoin_iff {A : ∀ k : α ⊕ β, Set (X k)}
    {F : LowerSet (Set α)} {G : LowerSet (Set β)} {x : ∀ k, X k} :
    x ∈ complementPolyhedralProduct A (F.sumCojoin G) ↔
      (fun i ↦ x (.inl i)) ∈ complementPolyhedralProduct (fun i ↦ A (.inl i)) F ∧
        (fun j ↦ x (.inr j)) ∈ complementPolyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [← compl_polyhedralProduct, Set.mem_compl_iff, mem_polyhedralProduct_sumCojoin_iff, not_or,
    ← Set.mem_compl_iff, ← Set.mem_compl_iff, compl_polyhedralProduct, compl_polyhedralProduct]

/-- Preimage under `(Equiv.sumPiEquivProdPi X).symm` identifies `polyhedralProduct A (F.sumJoin G)`
with the Cartesian product of the factor polyhedral products. -/
theorem preimage_sumPiEquivProdPi_symm_polyhedralProduct_sumJoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (Equiv.sumPiEquivProdPi X).symm ⁻¹' polyhedralProduct A (F.sumJoin G) =
      polyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ polyhedralProduct (fun j ↦ A (.inr j)) G := by
  ext ⟨y, z⟩
  rw [Set.mem_preimage, mem_polyhedralProduct_sumJoin_iff, Set.mem_prod]
  rfl

/-- Under `Equiv.sumPiEquivProdPi X`, the polyhedral product over `F.sumJoin G` maps to the
Cartesian product of the factor polyhedral products. -/
theorem image_sumPiEquivProdPi_polyhedralProduct_sumJoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    Equiv.sumPiEquivProdPi X '' polyhedralProduct A (F.sumJoin G) =
      polyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ polyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [Equiv.image_eq_preimage_symm, preimage_sumPiEquivProdPi_symm_polyhedralProduct_sumJoin]

/-- Under `Equiv.sumPiEquivProdPi X`, the complement polyhedral product over `F.sumJoin G`
decomposes into the union of the two complement cylinder blocks. -/
theorem image_sumPiEquivProdPi_complementPolyhedralProduct_sumJoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    Equiv.sumPiEquivProdPi X '' complementPolyhedralProduct A (F.sumJoin G) =
      (complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ Set.univ) ∪
        (Set.univ ×ˢ complementPolyhedralProduct (fun j ↦ A (.inr j)) G) := by
  rw [Equiv.image_eq_preimage_symm]
  ext ⟨y, z⟩
  rw [Set.mem_preimage, mem_complementPolyhedralProduct_sumJoin_iff]
  simp

/-- Preimage under `(Equiv.sumPiEquivProdPi X).symm` identifies
`complementPolyhedralProduct A (F.sumCojoin G)` with the Cartesian product of the factor complement
polyhedral products. -/
theorem preimage_sumPiEquivProdPi_symm_complementPolyhedralProduct_sumCojoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    (Equiv.sumPiEquivProdPi X).symm ⁻¹' complementPolyhedralProduct A (F.sumCojoin G) =
      complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ
        complementPolyhedralProduct (fun j ↦ A (.inr j)) G := by
  ext ⟨y, z⟩
  rw [Set.mem_preimage, mem_complementPolyhedralProduct_sumCojoin_iff, Set.mem_prod]
  rfl

/-- Under `Equiv.sumPiEquivProdPi X`, the complement polyhedral product over `F.sumCojoin G` maps
to the Cartesian product of the factor complement polyhedral products. -/
theorem image_sumPiEquivProdPi_complementPolyhedralProduct_sumCojoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    Equiv.sumPiEquivProdPi X '' complementPolyhedralProduct A (F.sumCojoin G) =
      complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ
        complementPolyhedralProduct (fun j ↦ A (.inr j)) G := by
  rw [Equiv.image_eq_preimage_symm,
    preimage_sumPiEquivProdPi_symm_complementPolyhedralProduct_sumCojoin]

/-- Under `Equiv.sumPiEquivProdPi X`, the polyhedral product over `F.sumCojoin G` decomposes into
the union of the two polyhedral cylinder blocks. -/
theorem image_sumPiEquivProdPi_polyhedralProduct_sumCojoin
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    Equiv.sumPiEquivProdPi X '' polyhedralProduct A (F.sumCojoin G) =
      (polyhedralProduct (fun i ↦ A (.inl i)) F ×ˢ Set.univ) ∪
        (Set.univ ×ˢ polyhedralProduct (fun j ↦ A (.inr j)) G) := by
  rw [Equiv.image_eq_preimage_symm]
  ext ⟨y, z⟩
  rw [Set.mem_preimage, mem_polyhedralProduct_sumCojoin_iff]
  simp

/-- Under `Equiv.sumPiEquivProdPi X`, the polyhedral product over a pre-abstract simplicial join
`K.join L` factors as the Cartesian product of the factor polyhedral products. -/
theorem image_sumPiEquivProdPi_polyhedralProduct_join
    (A : ∀ k : α ⊕ β, Set (X k)) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) :
    Equiv.sumPiEquivProdPi X '' polyhedralProduct A (K.join L).faceIdeal =
      polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×ˢ
        polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal := by
  rw [K.faceIdeal_join L, image_sumPiEquivProdPi_polyhedralProduct_sumJoin]

/-- Under `Equiv.sumPiEquivProdPi X`, the polyhedral product over an abstract simplicial join
`K.join L` factors as the Cartesian product of the factor polyhedral products. -/
theorem image_sumPiEquivProdPi_polyhedralProduct_abstractJoin
    (A : ∀ k : α ⊕ β, Set (X k)) (K : AbstractSimplicialComplex α)
    (L : AbstractSimplicialComplex β) :
    Equiv.sumPiEquivProdPi X '' polyhedralProduct A (K.join L).faceIdeal =
      polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×ˢ
        polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal := by
  rw [K.faceIdeal_join L, image_sumPiEquivProdPi_polyhedralProduct_sumJoin]

end SetTheory

/-! ### Topological join, cojoin, simplicial join, and cone homeomorphisms -/

section Homeomorphisms

variable {α β : Type*} {X : α ⊕ β → Type*} [∀ k, TopologicalSpace (X k)]

/-- Canonical homeomorphism splitting `polyhedralProduct A (F.sumJoin G)` into the product of
`polyhedralProduct (fun i ↦ A (.inl i)) F` and `polyhedralProduct (fun j ↦ A (.inr j)) G`. -/
def polyhedralProductSumJoinHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    polyhedralProduct A (F.sumJoin G) ≃ₜ
      polyhedralProduct (fun i ↦ A (.inl i)) F ×
        polyhedralProduct (fun j ↦ A (.inr j)) G where
  toFun x :=
    (⟨fun i ↦ x.1 (.inl i), (mem_polyhedralProduct_sumJoin_iff.mp x.2).1⟩,
     ⟨fun j ↦ x.1 (.inr j), (mem_polyhedralProduct_sumJoin_iff.mp x.2).2⟩)
  invFun p :=
    ⟨(Equiv.sumPiEquivProdPi X).symm (p.1.1, p.2.1),
     mem_polyhedralProduct_sumJoin_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext ((Equiv.sumPiEquivProdPi X).left_inv x.1)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun :=
    (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
        continuous_subtype_val).fst.subtype_mk _).prodMk
      (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
        continuous_subtype_val).snd.subtype_mk _)
  continuous_invFun :=
    ((Homeomorph.sumPiEquivProdPi α β X).continuous_invFun.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma polyhedralProductSumJoinHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    polyhedralProductSumJoinHomeomorph A F G =
      { toFun := fun x ↦
          (⟨fun i ↦ x.1 (.inl i), (mem_polyhedralProduct_sumJoin_iff.mp x.2).1⟩,
           ⟨fun j ↦ x.1 (.inr j), (mem_polyhedralProduct_sumJoin_iff.mp x.2).2⟩)
        invFun := fun p ↦
          ⟨(Equiv.sumPiEquivProdPi X).symm (p.1.1, p.2.1),
           mem_polyhedralProduct_sumJoin_iff.mpr ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun x ↦ Subtype.ext ((Equiv.sumPiEquivProdPi X).left_inv x.1)
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        continuous_toFun :=
          (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
              continuous_subtype_val).fst.subtype_mk _).prodMk
            (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
              continuous_subtype_val).snd.subtype_mk _)
        continuous_invFun :=
          ((Homeomorph.sumPiEquivProdPi α β X).continuous_invFun.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _ } := rfl

@[simp, grind =] lemma fst_polyhedralProductSumJoinHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (x : polyhedralProduct A (F.sumJoin G)) (i : α) :
    ((polyhedralProductSumJoinHomeomorph A F G x).1 : ∀ i, X (.inl i)) i = x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_polyhedralProductSumJoinHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (x : polyhedralProduct A (F.sumJoin G)) (j : β) :
    ((polyhedralProductSumJoinHomeomorph A F G x).2 : ∀ j, X (.inr j)) j = x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_polyhedralProductSumJoinHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (p : polyhedralProduct (fun i ↦ A (.inl i)) F × polyhedralProduct (fun j ↦ A (.inr j)) G)
    (i : α) :
    ((polyhedralProductSumJoinHomeomorph A F G).symm p : ∀ k, X k) (.inl i) = p.1.1 i := rfl

@[simp, grind =] lemma coe_polyhedralProductSumJoinHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (p : polyhedralProduct (fun i ↦ A (.inl i)) F × polyhedralProduct (fun j ↦ A (.inr j)) G)
    (j : β) :
    ((polyhedralProductSumJoinHomeomorph A F G).symm p : ∀ k, X k) (.inr j) = p.2.1 j := rfl

/-- Canonical homeomorphism splitting `polyhedralProduct A (K.join L).faceIdeal` for pre-abstract
simplicial complexes `K` and `L` into the product of their factor polyhedral products. -/
def polyhedralProductSimplicialJoinHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    polyhedralProduct A (K.join L).faceIdeal ≃ₜ
      polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
        polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal :=
  (Homeomorph.setCongr (congrArg (polyhedralProduct A) (K.faceIdeal_join L))).trans
    (polyhedralProductSumJoinHomeomorph A K.faceIdeal L.faceIdeal)

lemma polyhedralProductSimplicialJoinHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (K : PreAbstractSimplicialComplex α) (L : PreAbstractSimplicialComplex β) :
    polyhedralProductSimplicialJoinHomeomorph A K L =
      (Homeomorph.setCongr (congrArg (polyhedralProduct A) (K.faceIdeal_join L))).trans
        (polyhedralProductSumJoinHomeomorph A K.faceIdeal L.faceIdeal) := rfl

@[simp, grind =] lemma fst_polyhedralProductSimplicialJoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (x : polyhedralProduct A (K.join L).faceIdeal) (i : α) :
    ((polyhedralProductSimplicialJoinHomeomorph A K L x).1 : ∀ i, X (.inl i)) i = x.1 (.inl i) :=
  rfl

@[simp, grind =] lemma snd_polyhedralProductSimplicialJoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) (x : polyhedralProduct A (K.join L).faceIdeal) (j : β) :
    ((polyhedralProductSimplicialJoinHomeomorph A K L x).2 : ∀ j, X (.inr j)) j = x.1 (.inr j) :=
  rfl

@[simp, grind =] lemma coe_polyhedralProductSimplicialJoinHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β)
    (p : polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
      polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal) (i : α) :
    ((polyhedralProductSimplicialJoinHomeomorph A K L).symm p : ∀ k, X k) (.inl i) = p.1.1 i := rfl

@[simp, grind =] lemma coe_polyhedralProductSimplicialJoinHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β)
    (p : polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
      polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal) (j : β) :
    ((polyhedralProductSimplicialJoinHomeomorph A K L).symm p : ∀ k, X k) (.inr j) = p.2.1 j := rfl

/-- Canonical homeomorphism splitting `polyhedralProduct A (K.join L).faceIdeal` for abstract
simplicial complexes `K` and `L` into the product of their factor polyhedral products. -/
def polyhedralProductAbstractJoinHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    polyhedralProduct A (K.join L).faceIdeal ≃ₜ
      polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
        polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal :=
  (Homeomorph.setCongr (congrArg (polyhedralProduct A) (K.faceIdeal_join L))).trans
    (polyhedralProductSumJoinHomeomorph A K.faceIdeal L.faceIdeal)

lemma polyhedralProductAbstractJoinHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β) :
    polyhedralProductAbstractJoinHomeomorph A K L =
      (Homeomorph.setCongr (congrArg (polyhedralProduct A) (K.faceIdeal_join L))).trans
        (polyhedralProductSumJoinHomeomorph A K.faceIdeal L.faceIdeal) := rfl

@[simp, grind =] lemma fst_polyhedralProductAbstractJoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (x : polyhedralProduct A (K.join L).faceIdeal) (i : α) :
    ((polyhedralProductAbstractJoinHomeomorph A K L x).1 : ∀ i, X (.inl i)) i = x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_polyhedralProductAbstractJoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (x : polyhedralProduct A (K.join L).faceIdeal) (j : β) :
    ((polyhedralProductAbstractJoinHomeomorph A K L x).2 : ∀ j, X (.inr j)) j = x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_polyhedralProductAbstractJoinHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (p : polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
      polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal) (i : α) :
    ((polyhedralProductAbstractJoinHomeomorph A K L).symm p : ∀ k, X k) (.inl i) = p.1.1 i := rfl

@[simp, grind =] lemma coe_polyhedralProductAbstractJoinHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
    (p : polyhedralProduct (fun i ↦ A (.inl i)) K.faceIdeal ×
      polyhedralProduct (fun j ↦ A (.inr j)) L.faceIdeal) (j : β) :
    ((polyhedralProductAbstractJoinHomeomorph A K L).symm p : ∀ k, X k) (.inr j) = p.2.1 j := rfl

/-- Canonical homeomorphism splitting `complementPolyhedralProduct A (F.sumCojoin G)` into the
product of `complementPolyhedralProduct (fun i ↦ A (.inl i)) F` and
`complementPolyhedralProduct (fun j ↦ A (.inr j)) G`. -/
def complementPolyhedralProductSumCojoinHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    complementPolyhedralProduct A (F.sumCojoin G) ≃ₜ
      complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×
        complementPolyhedralProduct (fun j ↦ A (.inr j)) G where
  toFun x :=
    (⟨fun i ↦ x.1 (.inl i), (mem_complementPolyhedralProduct_sumCojoin_iff.mp x.2).1⟩,
     ⟨fun j ↦ x.1 (.inr j), (mem_complementPolyhedralProduct_sumCojoin_iff.mp x.2).2⟩)
  invFun p :=
    ⟨(Equiv.sumPiEquivProdPi X).symm (p.1.1, p.2.1),
     mem_complementPolyhedralProduct_sumCojoin_iff.mpr ⟨p.1.2, p.2.2⟩⟩
  left_inv x := Subtype.ext ((Equiv.sumPiEquivProdPi X).left_inv x.1)
  right_inv _ := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  continuous_toFun :=
    (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
        continuous_subtype_val).fst.subtype_mk _).prodMk
      (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
        continuous_subtype_val).snd.subtype_mk _)
  continuous_invFun :=
    ((Homeomorph.sumPiEquivProdPi α β X).continuous_invFun.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _

lemma complementPolyhedralProductSumCojoinHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (G : LowerSet (Set β)) :
    complementPolyhedralProductSumCojoinHomeomorph A F G =
      { toFun := fun x ↦
          (⟨fun i ↦ x.1 (.inl i), (mem_complementPolyhedralProduct_sumCojoin_iff.mp x.2).1⟩,
           ⟨fun j ↦ x.1 (.inr j), (mem_complementPolyhedralProduct_sumCojoin_iff.mp x.2).2⟩)
        invFun := fun p ↦
          ⟨(Equiv.sumPiEquivProdPi X).symm (p.1.1, p.2.1),
           mem_complementPolyhedralProduct_sumCojoin_iff.mpr ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun x ↦ Subtype.ext ((Equiv.sumPiEquivProdPi X).left_inv x.1)
        right_inv := fun _ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        continuous_toFun :=
          (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
              continuous_subtype_val).fst.subtype_mk _).prodMk
            (((Homeomorph.sumPiEquivProdPi α β X).continuous_toFun.comp
              continuous_subtype_val).snd.subtype_mk _)
        continuous_invFun :=
          ((Homeomorph.sumPiEquivProdPi α β X).continuous_invFun.comp
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _ } := rfl

@[simp, grind =] lemma fst_complementPolyhedralProductSumCojoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (x : complementPolyhedralProduct A (F.sumCojoin G)) (i : α) :
    ((complementPolyhedralProductSumCojoinHomeomorph A F G x).1 : ∀ i, X (.inl i)) i =
      x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_complementPolyhedralProductSumCojoinHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (x : complementPolyhedralProduct A (F.sumCojoin G)) (j : β) :
    ((complementPolyhedralProductSumCojoinHomeomorph A F G x).2 : ∀ j, X (.inr j)) j =
      x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductSumCojoinHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (p : complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×
      complementPolyhedralProduct (fun j ↦ A (.inr j)) G) (i : α) :
    ((complementPolyhedralProductSumCojoinHomeomorph A F G).symm p : ∀ k, X k) (.inl i) =
      p.1.1 i := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductSumCojoinHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) (G : LowerSet (Set β))
    (p : complementPolyhedralProduct (fun i ↦ A (.inl i)) F ×
      complementPolyhedralProduct (fun j ↦ A (.inr j)) G) (j : β) :
    ((complementPolyhedralProductSumCojoinHomeomorph A F G).symm p : ∀ k, X k) (.inr j) =
      p.2.1 j := rfl

/-- Right-cone homeomorphism factoring off the full right ambient product `∀ j : β, X (.inr j)`
from `polyhedralProduct A (F.sumJoin ⊤)`. -/
def polyhedralProductConeRightHomeomorph (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α)) :
    polyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β))) ≃ₜ
      polyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j)) :=
  (polyhedralProductSumJoinHomeomorph A F ⊤).trans
    ((Homeomorph.refl _).prodCongr
      ((Homeomorph.setCongr (polyhedralProduct_top _)).trans (Homeomorph.Set.univ _)))

lemma polyhedralProductConeRightHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) :
    polyhedralProductConeRightHomeomorph A F =
      (polyhedralProductSumJoinHomeomorph A F ⊤).trans
        ((Homeomorph.refl _).prodCongr
          ((Homeomorph.setCongr (polyhedralProduct_top _)).trans (Homeomorph.Set.univ _))) := rfl

@[simp, grind =] lemma fst_polyhedralProductConeRightHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (x : polyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β)))) (i : α) :
    ((polyhedralProductConeRightHomeomorph A F x).1 : ∀ i, X (.inl i)) i = x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_polyhedralProductConeRightHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) (x : polyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β)))) (j : β) :
    (polyhedralProductConeRightHomeomorph A F x).2 j = x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_polyhedralProductConeRightHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (p : polyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j))) (i : α) :
    ((polyhedralProductConeRightHomeomorph A F).symm p : ∀ k, X k) (.inl i) = p.1.1 i := rfl

@[simp, grind =] lemma coe_polyhedralProductConeRightHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (p : polyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j))) (j : β) :
    ((polyhedralProductConeRightHomeomorph A F).symm p : ∀ k, X k) (.inr j) = p.2 j := rfl

/-- Right-cone homeomorphism factoring off the full right ambient product `∀ j : β, X (.inr j)`
from `complementPolyhedralProduct A (F.sumJoin ⊤)`. -/
def complementPolyhedralProductConeRightHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) :
    complementPolyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β))) ≃ₜ
      complementPolyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j)) :=
  (Homeomorph.setCongr
      (congrArg (complementPolyhedralProduct A) (LowerSet.sumCojoin_bot_right F).symm)).trans
    ((complementPolyhedralProductSumCojoinHomeomorph A F ⊥).trans
      ((Homeomorph.refl _).prodCongr
        ((Homeomorph.setCongr (complementPolyhedralProduct_bot _)).trans (Homeomorph.Set.univ _))))

lemma complementPolyhedralProductConeRightHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (F : LowerSet (Set α)) :
    complementPolyhedralProductConeRightHomeomorph A F =
      (Homeomorph.setCongr
          (congrArg (complementPolyhedralProduct A) (LowerSet.sumCojoin_bot_right F).symm)).trans
        ((complementPolyhedralProductSumCojoinHomeomorph A F ⊥).trans
          ((Homeomorph.refl _).prodCongr
            ((Homeomorph.setCongr (complementPolyhedralProduct_bot _)).trans
              (Homeomorph.Set.univ _)))) := rfl

@[simp, grind =] lemma fst_complementPolyhedralProductConeRightHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (x : complementPolyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β)))) (i : α) :
    ((complementPolyhedralProductConeRightHomeomorph A F x).1 : ∀ i, X (.inl i)) i =
      x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_complementPolyhedralProductConeRightHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (x : complementPolyhedralProduct A (F.sumJoin (⊤ : LowerSet (Set β)))) (j : β) :
    (complementPolyhedralProductConeRightHomeomorph A F x).2 j = x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductConeRightHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (p : complementPolyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j))) (i : α) :
    ((complementPolyhedralProductConeRightHomeomorph A F).symm p : ∀ k, X k) (.inl i) =
      p.1.1 i := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductConeRightHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (F : LowerSet (Set α))
    (p : complementPolyhedralProduct (fun i ↦ A (.inl i)) F × (∀ j : β, X (.inr j))) (j : β) :
    ((complementPolyhedralProductConeRightHomeomorph A F).symm p : ∀ k, X k) (.inr j) = p.2 j :=
  rfl

/-- Left-cone homeomorphism factoring off the full left ambient product `∀ i : α, X (.inl i)`
from `polyhedralProduct A (⊤.sumJoin G)`. -/
def polyhedralProductConeLeftHomeomorph (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β)) :
    polyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G) ≃ₜ
      (∀ i : α, X (.inl i)) × polyhedralProduct (fun j ↦ A (.inr j)) G :=
  (polyhedralProductSumJoinHomeomorph A ⊤ G).trans
    (((Homeomorph.setCongr (polyhedralProduct_top _)).trans (Homeomorph.Set.univ _)).prodCongr
      (Homeomorph.refl _))

lemma polyhedralProductConeLeftHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (G : LowerSet (Set β)) :
    polyhedralProductConeLeftHomeomorph A G =
      (polyhedralProductSumJoinHomeomorph A ⊤ G).trans
        (((Homeomorph.setCongr (polyhedralProduct_top _)).trans (Homeomorph.Set.univ _)).prodCongr
          (Homeomorph.refl _)) := rfl

@[simp, grind =] lemma fst_polyhedralProductConeLeftHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (G : LowerSet (Set β)) (x : polyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G)) (i : α) :
    (polyhedralProductConeLeftHomeomorph A G x).1 i = x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_polyhedralProductConeLeftHomeomorph_apply (A : ∀ k : α ⊕ β, Set (X k))
    (G : LowerSet (Set β)) (x : polyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G)) (j : β) :
    ((polyhedralProductConeLeftHomeomorph A G x).2 : ∀ j, X (.inr j)) j = x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_polyhedralProductConeLeftHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (p : (∀ i : α, X (.inl i)) × polyhedralProduct (fun j ↦ A (.inr j)) G) (i : α) :
    ((polyhedralProductConeLeftHomeomorph A G).symm p : ∀ k, X k) (.inl i) = p.1 i := rfl

@[simp, grind =] lemma coe_polyhedralProductConeLeftHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (p : (∀ i : α, X (.inl i)) × polyhedralProduct (fun j ↦ A (.inr j)) G) (j : β) :
    ((polyhedralProductConeLeftHomeomorph A G).symm p : ∀ k, X k) (.inr j) = p.2.1 j := rfl

/-- Left-cone homeomorphism factoring off the full left ambient product `∀ i : α, X (.inl i)`
from `complementPolyhedralProduct A (⊤.sumJoin G)`. -/
def complementPolyhedralProductConeLeftHomeomorph (A : ∀ k : α ⊕ β, Set (X k))
    (G : LowerSet (Set β)) :
    complementPolyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G) ≃ₜ
      (∀ i : α, X (.inl i)) × complementPolyhedralProduct (fun j ↦ A (.inr j)) G :=
  (Homeomorph.setCongr
      (congrArg (complementPolyhedralProduct A) (LowerSet.sumCojoin_bot_left G).symm)).trans
    ((complementPolyhedralProductSumCojoinHomeomorph A ⊥ G).trans
      (((Homeomorph.setCongr (complementPolyhedralProduct_bot _)).trans
          (Homeomorph.Set.univ _)).prodCongr
        (Homeomorph.refl _)))

lemma complementPolyhedralProductConeLeftHomeomorph_def (A : ∀ k : α ⊕ β, Set (X k))
    (G : LowerSet (Set β)) :
    complementPolyhedralProductConeLeftHomeomorph A G =
      (Homeomorph.setCongr
          (congrArg (complementPolyhedralProduct A) (LowerSet.sumCojoin_bot_left G).symm)).trans
        ((complementPolyhedralProductSumCojoinHomeomorph A ⊥ G).trans
          (((Homeomorph.setCongr (complementPolyhedralProduct_bot _)).trans
              (Homeomorph.Set.univ _)).prodCongr
            (Homeomorph.refl _))) := rfl

@[simp, grind =] lemma fst_complementPolyhedralProductConeLeftHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (x : complementPolyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G)) (i : α) :
    (complementPolyhedralProductConeLeftHomeomorph A G x).1 i = x.1 (.inl i) := rfl

@[simp, grind =] lemma snd_complementPolyhedralProductConeLeftHomeomorph_apply
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (x : complementPolyhedralProduct A ((⊤ : LowerSet (Set α)).sumJoin G)) (j : β) :
    ((complementPolyhedralProductConeLeftHomeomorph A G x).2 : ∀ j, X (.inr j)) j =
      x.1 (.inr j) := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductConeLeftHomeomorph_symm_apply_inl
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (p : (∀ i : α, X (.inl i)) × complementPolyhedralProduct (fun j ↦ A (.inr j)) G) (i : α) :
    ((complementPolyhedralProductConeLeftHomeomorph A G).symm p : ∀ k, X k) (.inl i) = p.1 i := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductConeLeftHomeomorph_symm_apply_inr
    (A : ∀ k : α ⊕ β, Set (X k)) (G : LowerSet (Set β))
    (p : (∀ i : α, X (.inl i)) × complementPolyhedralProduct (fun j ↦ A (.inr j)) G) (j : β) :
    ((complementPolyhedralProductConeLeftHomeomorph A G).symm p : ∀ k, X k) (.inr j) =
      p.2.1 j := rfl

end Homeomorphisms

/-! ### Concrete nontrivial witnesses on `Fin 2 ⊕ Fin 1 → ℝ` -/

section ConcreteWitnesses

/-- On `Fin 2 ⊕ Fin 1 → ℝ` with `A = {0}`, the right cone over `simplexOneBoundary` has a
nontrivial polyhedral product. -/
theorem nontrivial_polyhedralProduct_simplexOneBoundary_coneRight :
    Nontrivial
      (polyhedralProduct (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
        (simplexOneBoundary.sumJoin (⊤ : LowerSet (Set (Fin 1))))) := by
  let e := polyhedralProductConeRightHomeomorph (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
    simplexOneBoundary
  let u₀ : polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨_, mem_polyhedralProduct_zeroSingleton_simplexOneBoundary⟩
  refine ⟨e.symm (u₀, fun _ ↦ 0), e.symm (u₀, fun _ ↦ 1), fun h ↦ ?_⟩
  exact zero_ne_one (congrFun (congrArg Prod.snd (e.symm.injective h)) 0)

/-- On `Fin 2 ⊕ Fin 1 → ℝ` with `A = {0}`, the right cone over `simplexOneBoundary` simultaneously
has a nontrivial complement polyhedral product. -/
theorem nontrivial_complementPolyhedralProduct_simplexOneBoundary_coneRight :
    Nontrivial
      (complementPolyhedralProduct (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
        (simplexOneBoundary.sumJoin (⊤ : LowerSet (Set (Fin 1))))) := by
  let e := complementPolyhedralProductConeRightHomeomorph
    (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ)) simplexOneBoundary
  let v₀ : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨_, mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary⟩
  refine ⟨e.symm (v₀, fun _ ↦ 0), e.symm (v₀, fun _ ↦ 1), fun h ↦ ?_⟩
  exact zero_ne_one (congrFun (congrArg Prod.snd (e.symm.injective h)) 0)

/-- On `Fin 2 ⊕ Fin 1 → ℝ` with `A = {0}`, joining `simplexOneBoundary` with `LowerSet.Iic ∅`
produces a nontrivial polyhedral product. -/
theorem nontrivial_polyhedralProduct_simplexOneBoundary_sumJoin :
    Nontrivial
      (polyhedralProduct (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
        (simplexOneBoundary.sumJoin (LowerSet.Iic (∅ : Set (Fin 1))))) := by
  let e := polyhedralProductSumJoinHomeomorph (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
    simplexOneBoundary (LowerSet.Iic (∅ : Set (Fin 1)))
  have hz : (fun _ : Fin 1 ↦ (0 : ℝ)) ∈
      polyhedralProduct (fun _ : Fin 1 ↦ ({0} : Set ℝ)) (LowerSet.Iic (∅ : Set (Fin 1))) := by
    rw [polyhedralProduct_iic_empty]; exact fun _ _ ↦ rfl
  have hx₀ : (fun _ : Fin 2 ↦ (0 : ℝ)) ∈
      polyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary := by
    rw [polyhedralProduct_zeroSingleton_simplexOneBoundary_eq]; exact Or.inl rfl
  let w₀ : polyhedralProduct (fun _ : Fin 1 ↦ ({0} : Set ℝ)) (LowerSet.Iic (∅ : Set (Fin 1))) :=
    ⟨_, hz⟩
  refine ⟨e.symm (⟨_, hx₀⟩, w₀),
    e.symm (⟨_, mem_polyhedralProduct_zeroSingleton_simplexOneBoundary⟩, w₀), fun h ↦ ?_⟩
  exact zero_ne_one (congrFun (congrArg Subtype.val (congrArg Prod.fst (e.symm.injective h))) 0)

/-- On `Fin 2 ⊕ Fin 1 → ℝ` with `A = {0}`, cojoining `simplexOneBoundary` with `LowerSet.Iic ∅`
produces a nontrivial complement polyhedral product. -/
theorem nontrivial_complementPolyhedralProduct_simplexOneBoundary_sumCojoin :
    Nontrivial
      (complementPolyhedralProduct (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
        (simplexOneBoundary.sumCojoin (LowerSet.Iic (∅ : Set (Fin 1))))) := by
  let e := complementPolyhedralProductSumCojoinHomeomorph (fun _ : Fin 2 ⊕ Fin 1 ↦ ({0} : Set ℝ))
    simplexOneBoundary (LowerSet.Iic (∅ : Set (Fin 1)))
  let v₀ : complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary :=
    ⟨_, mem_complementPolyhedralProduct_zeroSingleton_simplexOneBoundary⟩
  have hw₁ : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
      complementPolyhedralProduct (fun _ : Fin 1 ↦ ({0} : Set ℝ))
        (LowerSet.Iic (∅ : Set (Fin 1))) := by
    rw [complementPolyhedralProduct_iic_empty, Set.mem_compl_iff, Set.mem_pi]
    exact fun h ↦ one_ne_zero (h 0 trivial)
  have hw₂ : (fun _ : Fin 1 ↦ (2 : ℝ)) ∈
      complementPolyhedralProduct (fun _ : Fin 1 ↦ ({0} : Set ℝ))
        (LowerSet.Iic (∅ : Set (Fin 1))) := by
    rw [complementPolyhedralProduct_iic_empty, Set.mem_compl_iff, Set.mem_pi]
    exact fun h ↦ two_ne_zero (h 0 trivial)
  refine ⟨e.symm (v₀, ⟨_, hw₁⟩), e.symm (v₀, ⟨_, hw₂⟩), fun h ↦ ?_⟩
  have h12 : (1 : ℝ) = 2 :=
    congrFun (congrArg Subtype.val (congrArg Prod.snd (e.symm.injective h))) 0
  norm_num at h12

end ConcreteWitnesses

end TopologicalSpace

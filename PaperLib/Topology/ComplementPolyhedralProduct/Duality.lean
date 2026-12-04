module

public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import PaperLib.Topology.ComplementPolyhedralProduct.Basic

/-!
# Complement--Alexander Duality and Coordinate Subspace Complements

Given an index type $\iota$, pairs $(X_i, A_i)$ with $A_i \subseteq X_i$, and a lower set
$F \in \mathrm{LowerSet}(\mathcal{P}(\iota))$, this module establishes Complement--Alexander
Duality, simplicial specializations, missing-face presentations, and coordinate subspace arrangement
complements:

It defines simplicial polyhedral and complement polyhedral products via `faceIdeal`, proves
Complement--Alexander Duality ($\mathcal{U}_F(\underline{X}, \underline{A}) =
\mathcal{Z}_{F^\vee}(\underline{X}, \underline{X} \setminus \underline{A})$) with canonical subspace
homeomorphisms and missing-face presentations, identifies coordinate subspace arrangement
complements in $\prod_{i \in \iota} E_i$ with punctured polyhedral products, and establishes
concrete dual witnesses on $\mathrm{Fin}\,2$.

## Main declarations

- `PreAbstractSimplicialComplex.polyhedralProduct`, `AbstractSimplicialComplex.polyhedralProduct`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct`,
  `AbstractSimplicialComplex.complementPolyhedralProduct`: simplicial polyhedral products.
- `TopologicalSpace.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual`,
  `TopologicalSpace.polyhedralProduct_eq_complementPolyhedralProduct_alexanderDual`,
  `TopologicalSpace.complementPolyhedralProductDualHomeomorph`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual`:
  Complement--Alexander Duality and canonical subspace homeomorphisms.
- `TopologicalSpace.complementPolyhedralProduct_eq_biUnion_notMem`,
  `TopologicalSpace.polyhedralProduct_eq_biInter_notMem`: missing-face presentations over
  $T \notin F$.
- `TopologicalSpace.coordSubspace`, `TopologicalSpace.vanishingCoordSubspace`,
  `TopologicalSpace.compl_biUnion_coordSubspace_eq_polyhedralProduct_alexanderDual`,
  `TopologicalSpace.compl_biUnion_vanishingCoordSubspace_notMem_eq_punctured`: coordinate subspace
  arrangements and punctured polyhedral product complements.
- `TopologicalSpace.simplexOneBoundary_eq_faceIdeal_simplexBoundary`,
  `TopologicalSpace.alexanderDual_simplexOneBoundary`,
  `TopologicalSpace.complement_realMomentAngleSquare_eq_dual`: dual witnesses on $\mathrm{Fin}\,2$.

## Source correspondence

- `\label{subsec:complement_duality}`: module overview of Complement--Alexander Duality and
  coordinate subspace arrangement complements.
- `\label{def:cpp-duality-simplicial-products}`:
  `PreAbstractSimplicialComplex.polyhedralProduct`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct`,
  `PreAbstractSimplicialComplex.polyhedralProduct_bot`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_bot`,
  `PreAbstractSimplicialComplex.polyhedralProduct_top`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_top`,
  `PreAbstractSimplicialComplex.polyhedralProduct_mono`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_anti`,
  `PreAbstractSimplicialComplex.polyhedralProduct_inf`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_inf`,
  `AbstractSimplicialComplex.polyhedralProduct`,
  `AbstractSimplicialComplex.complementPolyhedralProduct`.
- `\label{thm:complement_polyhedral_alexander_duality}`:
  `TopologicalSpace.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual`,
  `TopologicalSpace.polyhedralProduct_eq_complementPolyhedralProduct_alexanderDual`,
  `TopologicalSpace.complementPolyhedralProductDualHomeomorph`,
  `TopologicalSpace.polyhedralProductDualHomeomorph`,
  `TopologicalSpace.complementPolyhedralProduct_eq_biUnion_notMem`,
  `TopologicalSpace.polyhedralProduct_eq_biInter_notMem`,
  `PreAbstractSimplicialComplex.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual`,
  `PreAbstractSimplicialComplex.complementPolyhedralProductDualHomeomorph`.
- `\label{cor:coordinate_subspace_complement}`: `TopologicalSpace.coordSubspace`,
  `TopologicalSpace.mem_coordSubspace_iff`, `TopologicalSpace.vanishingCoordSubspace`,
  `TopologicalSpace.mem_vanishingCoordSubspace_iff`,
  `TopologicalSpace.vanishingCoordSubspace_eq_coordSubspace_compl`,
  `TopologicalSpace.biUnion_coordSubspace_eq_polyhedralProduct`,
  `TopologicalSpace.compl_biUnion_coordSubspace_eq_complementPolyhedralProduct`,
  `TopologicalSpace.compl_biUnion_coordSubspace_eq_polyhedralProduct_alexanderDual`,
  `TopologicalSpace.biUnion_vanishingCoordSubspace_notMem_eq`,
  `TopologicalSpace.compl_biUnion_vanishingCoordSubspace_notMem_eq_complement`,
  `TopologicalSpace.compl_biUnion_vanishingCoordSubspace_notMem_eq_punctured`.
- `\label{prop:cpp-duality-witnesses}`: `TopologicalSpace.alexanderDual_simplexOneBoundary`,
  `TopologicalSpace.simplexOneBoundary_eq_faceIdeal_simplexBoundary`,
  `TopologicalSpace.complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq_dual`,
  `TopologicalSpace.complement_realMomentAngleSquare_eq_dual`,
  `TopologicalSpace.mem_coordSubspace_fin_two_zero`,
  `TopologicalSpace.notMem_coordSubspace_fin_two_zero`,
  `TopologicalSpace.mem_vanishingCoordSubspace_fin_two_one`,
  `TopologicalSpace.notMem_vanishingCoordSubspace_fin_two_one`,
  `TopologicalSpace.simplexBoundary_complementPolyhedralProduct_zeroSingleton_fin_two`.
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

section General

variable {ι : Type*} {X : ι → Type*}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The *polyhedral product* $\mathcal{Z}_K(\underline{X}, \underline{A})$ over a precomplex `K`,
defined transparently via `TopologicalSpace.polyhedralProduct` and `K.faceIdeal`. -/
abbrev polyhedralProduct (A : ∀ i, Set (X i)) (K : PreAbstractSimplicialComplex ι) :
    Set (∀ i, X i) :=
  TopologicalSpace.polyhedralProduct A K.faceIdeal

lemma polyhedralProduct_def (A : ∀ i, Set (X i)) (K : PreAbstractSimplicialComplex ι) :
    K.polyhedralProduct A = TopologicalSpace.polyhedralProduct A K.faceIdeal := rfl

lemma mem_polyhedralProduct_iff {A : ∀ i, Set (X i)}
    {K : PreAbstractSimplicialComplex ι} {x : ∀ i, X i} :
    x ∈ K.polyhedralProduct A ↔ TopologicalSpace.polyhedralSupport A x ∈ K.faceIdeal :=
  TopologicalSpace.mem_polyhedralProduct_iff

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The *complement polyhedral product* $\mathcal{U}_K(\underline{X}, \underline{A})$ over a
precomplex `K`, defined transparently via `TopologicalSpace.complementPolyhedralProduct` and
`K.faceIdeal`. -/
abbrev complementPolyhedralProduct (A : ∀ i, Set (X i)) (K : PreAbstractSimplicialComplex ι) :
    Set (∀ i, X i) :=
  TopologicalSpace.complementPolyhedralProduct A K.faceIdeal

lemma complementPolyhedralProduct_def (A : ∀ i, Set (X i)) (K : PreAbstractSimplicialComplex ι) :
    K.complementPolyhedralProduct A =
      TopologicalSpace.complementPolyhedralProduct A K.faceIdeal := rfl

lemma mem_complementPolyhedralProduct_iff {A : ∀ i, Set (X i)}
    {K : PreAbstractSimplicialComplex ι} {x : ∀ i, X i} :
    x ∈ K.complementPolyhedralProduct A ↔ TopologicalSpace.polyhedralSupport A x ∉ K.faceIdeal :=
  TopologicalSpace.mem_complementPolyhedralProduct_iff

/-- The ambient complement of `K.polyhedralProduct A` is `K.complementPolyhedralProduct A`. -/
theorem compl_polyhedralProduct (A : ∀ i, Set (X i)) (K : PreAbstractSimplicialComplex ι) :
    (K.polyhedralProduct A)ᶜ = K.complementPolyhedralProduct A :=
  TopologicalSpace.compl_polyhedralProduct A K.faceIdeal

/-- The ambient complement of `K.complementPolyhedralProduct A` is `K.polyhedralProduct A`. -/
theorem compl_complementPolyhedralProduct (A : ∀ i, Set (X i))
    (K : PreAbstractSimplicialComplex ι) :
    (K.complementPolyhedralProduct A)ᶜ = K.polyhedralProduct A :=
  TopologicalSpace.compl_complementPolyhedralProduct A K.faceIdeal

/-- Over the void precomplex `⊥`, the polyhedral product is $\prod_{i \in \iota} A_i$. -/
theorem polyhedralProduct_bot (A : ∀ i, Set (X i)) :
    (⊥ : PreAbstractSimplicialComplex ι).polyhedralProduct A = Set.pi Set.univ A := by
  rw [polyhedralProduct_def, faceIdeal_bot, TopologicalSpace.polyhedralProduct_iic_empty]

/-- Over the void precomplex `⊥`, the complement polyhedral product is
$(\prod_{i \in \iota} A_i)^c$. -/
theorem complementPolyhedralProduct_bot (A : ∀ i, Set (X i)) :
    (⊥ : PreAbstractSimplicialComplex ι).complementPolyhedralProduct A = (Set.pi Set.univ A)ᶜ := by
  rw [complementPolyhedralProduct_def, faceIdeal_bot,
    TopologicalSpace.complementPolyhedralProduct_iic_empty]

/-- Over the full precomplex `⊤`, the polyhedral product is `Set.univ`. -/
theorem polyhedralProduct_top (A : ∀ i, Set (X i)) :
    (⊤ : PreAbstractSimplicialComplex ι).polyhedralProduct A = Set.univ := by
  rw [polyhedralProduct_def, faceIdeal_top, TopologicalSpace.polyhedralProduct_top]

/-- Over the full precomplex `⊤`, the complement polyhedral product is `∅`. -/
theorem complementPolyhedralProduct_top (A : ∀ i, Set (X i)) :
    (⊤ : PreAbstractSimplicialComplex ι).complementPolyhedralProduct A = ∅ := by
  rw [complementPolyhedralProduct_def, faceIdeal_top,
    TopologicalSpace.complementPolyhedralProduct_top]

/-- Subcomplex inclusion `K ≤ L` induces inclusion of polyhedral products. -/
theorem polyhedralProduct_mono {A : ∀ i, Set (X i)} {K L : PreAbstractSimplicialComplex ι}
    (hKL : K ≤ L) : K.polyhedralProduct A ⊆ L.polyhedralProduct A :=
  TopologicalSpace.polyhedralProduct_mono_ideal (faceIdeal_mono hKL)

/-- Subcomplex inclusion `K ≤ L` reverses inclusion of complement polyhedral products. -/
theorem complementPolyhedralProduct_anti {A : ∀ i, Set (X i)}
    {K L : PreAbstractSimplicialComplex ι} (hKL : K ≤ L) :
    L.complementPolyhedralProduct A ⊆ K.complementPolyhedralProduct A :=
  TopologicalSpace.complementPolyhedralProduct_anti_ideal (faceIdeal_mono hKL)

/-- Simplicial polyhedral products preserve binary intersections (`⊓`) of precomplexes. -/
theorem polyhedralProduct_inf (A : ∀ i, Set (X i)) (K L : PreAbstractSimplicialComplex ι) :
    (K ⊓ L).polyhedralProduct A = K.polyhedralProduct A ∩ L.polyhedralProduct A := by
  rw [polyhedralProduct_def, faceIdeal_inf, TopologicalSpace.polyhedralProduct_inf,
    ← polyhedralProduct_def, ← polyhedralProduct_def]

/-- Simplicial complement polyhedral products convert binary intersections (`⊓`) into unions. -/
theorem complementPolyhedralProduct_inf (A : ∀ i, Set (X i))
    (K L : PreAbstractSimplicialComplex ι) :
    (K ⊓ L).complementPolyhedralProduct A =
      K.complementPolyhedralProduct A ∪ L.complementPolyhedralProduct A := by
  rw [complementPolyhedralProduct_def, faceIdeal_inf,
    TopologicalSpace.complementPolyhedralProduct_inf, ← complementPolyhedralProduct_def,
    ← complementPolyhedralProduct_def]

end General

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

section General

variable {ι : Type*} {X : ι → Type*}

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The *polyhedral product* $\mathcal{Z}_K(\underline{X}, \underline{A})$ over an abstract
simplicial complex `K`, defined transparently via `TopologicalSpace.polyhedralProduct` and
`K.faceIdeal`. -/
abbrev polyhedralProduct (A : ∀ i, Set (X i)) (K : AbstractSimplicialComplex ι) : Set (∀ i, X i) :=
  TopologicalSpace.polyhedralProduct A K.faceIdeal

lemma polyhedralProduct_def (A : ∀ i, Set (X i)) (K : AbstractSimplicialComplex ι) :
    K.polyhedralProduct A = TopologicalSpace.polyhedralProduct A K.faceIdeal := rfl

lemma mem_polyhedralProduct_iff {A : ∀ i, Set (X i)}
    {K : AbstractSimplicialComplex ι} {x : ∀ i, X i} :
    x ∈ K.polyhedralProduct A ↔ TopologicalSpace.polyhedralSupport A x ∈ K.faceIdeal :=
  TopologicalSpace.mem_polyhedralProduct_iff

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- The *complement polyhedral product* $\mathcal{U}_K(\underline{X}, \underline{A})$ over an
abstract simplicial complex `K`, defined transparently via
`TopologicalSpace.complementPolyhedralProduct` and `K.faceIdeal`. -/
abbrev complementPolyhedralProduct (A : ∀ i, Set (X i)) (K : AbstractSimplicialComplex ι) :
    Set (∀ i, X i) :=
  TopologicalSpace.complementPolyhedralProduct A K.faceIdeal

lemma complementPolyhedralProduct_def (A : ∀ i, Set (X i)) (K : AbstractSimplicialComplex ι) :
    K.complementPolyhedralProduct A =
      TopologicalSpace.complementPolyhedralProduct A K.faceIdeal := rfl

lemma mem_complementPolyhedralProduct_iff {A : ∀ i, Set (X i)}
    {K : AbstractSimplicialComplex ι} {x : ∀ i, X i} :
    x ∈ K.complementPolyhedralProduct A ↔ TopologicalSpace.polyhedralSupport A x ∉ K.faceIdeal :=
  TopologicalSpace.mem_complementPolyhedralProduct_iff

/-- The ambient complement of `K.polyhedralProduct A` is `K.complementPolyhedralProduct A`. -/
theorem compl_polyhedralProduct (A : ∀ i, Set (X i)) (K : AbstractSimplicialComplex ι) :
    (K.polyhedralProduct A)ᶜ = K.complementPolyhedralProduct A :=
  TopologicalSpace.compl_polyhedralProduct A K.faceIdeal

/-- The ambient complement of `K.complementPolyhedralProduct A` is `K.polyhedralProduct A`. -/
theorem compl_complementPolyhedralProduct (A : ∀ i, Set (X i))
    (K : AbstractSimplicialComplex ι) :
    (K.complementPolyhedralProduct A)ᶜ = K.polyhedralProduct A :=
  TopologicalSpace.compl_complementPolyhedralProduct A K.faceIdeal

end General

end AbstractSimplicialComplex

namespace TopologicalSpace

section SetDuality

variable {ι : Type*} {X : ι → Type*}

/-- *Fundamental Complement--Alexander Duality*: the complement polyhedral product of $(X_i, A_i)$
over $F$ equals the polyhedral product of $(X_i, X_i \setminus A_i)$ over $F^\vee$. -/
theorem complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProduct A F = polyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual := by
  ext x
  rw [mem_complementPolyhedralProduct_iff, mem_polyhedralProduct_iff, polyhedralSupport_compl,
    LowerSet.mem_alexanderDual_iff, compl_compl]

/-- Dual form of Complement--Alexander Duality: the polyhedral product of $(X_i, A_i)$ over $F$
equals the complement polyhedral product of $(X_i, X_i \setminus A_i)$ over $F^\vee$. -/
theorem polyhedralProduct_eq_complementPolyhedralProduct_alexanderDual
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProduct A F = complementPolyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual := by
  rw [← compl_complementPolyhedralProduct,
    complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual, compl_polyhedralProduct]

/-- Missing-face union presentation of `complementPolyhedralProduct A F` over all $T \notin F$. -/
theorem complementPolyhedralProduct_eq_biUnion_notMem
    (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProduct A F = ⋃ T ∉ F, {x : ∀ i, X i | ∀ i ∈ T, x i ∉ A i} := by
  ext x
  simp only [mem_complementPolyhedralProduct_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  exact ⟨fun hx ↦ ⟨polyhedralSupport A x, hx, fun _ hi ↦ mem_polyhedralSupport_iff.mp hi⟩,
    fun ⟨T, hTF, hxT⟩ hxF ↦
      hTF (F.lower (fun _ hi ↦ mem_polyhedralSupport_iff.mpr (hxT _ hi)) hxF)⟩

/-- Missing-face intersection presentation of `polyhedralProduct A F` over all $T \notin F$. -/
theorem polyhedralProduct_eq_biInter_notMem (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProduct A F = ⋂ T ∉ F, {x : ∀ i, X i | ∃ i ∈ T, x i ∈ A i} := by
  rw [← compl_complementPolyhedralProduct, complementPolyhedralProduct_eq_biUnion_notMem]
  ext x; simp

end SetDuality

section DualHomeomorph

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- Canonical identity-coordinate homeomorphism between `complementPolyhedralProduct A F` and
`polyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual`. -/
def complementPolyhedralProductDualHomeomorph (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProduct A F ≃ₜ polyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual :=
  Homeomorph.setCongr (complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual A F)

lemma complementPolyhedralProductDualHomeomorph_def (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    complementPolyhedralProductDualHomeomorph A F =
      Homeomorph.setCongr (complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual A F) :=
  rfl

@[simp, grind =] lemma coe_complementPolyhedralProductDualHomeomorph_apply {A : ∀ i, Set (X i)}
    {F : LowerSet (Set ι)} (x : complementPolyhedralProduct A F) :
    (complementPolyhedralProductDualHomeomorph A F x : ∀ i, X i) = (x : ∀ i, X i) := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductDualHomeomorph_symm_apply
    {A : ∀ i, Set (X i)} {F : LowerSet (Set ι)}
    (x : polyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual) :
    ((complementPolyhedralProductDualHomeomorph A F).symm x : ∀ i, X i) = (x : ∀ i, X i) := rfl

/-- Canonical identity-coordinate homeomorphism between `polyhedralProduct A F` and
`complementPolyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual`. -/
def polyhedralProductDualHomeomorph (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProduct A F ≃ₜ complementPolyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual :=
  Homeomorph.setCongr (polyhedralProduct_eq_complementPolyhedralProduct_alexanderDual A F)

lemma polyhedralProductDualHomeomorph_def (A : ∀ i, Set (X i)) (F : LowerSet (Set ι)) :
    polyhedralProductDualHomeomorph A F =
      Homeomorph.setCongr (polyhedralProduct_eq_complementPolyhedralProduct_alexanderDual A F) :=
  rfl

@[simp, grind =] lemma coe_polyhedralProductDualHomeomorph_apply {A : ∀ i, Set (X i)}
    {F : LowerSet (Set ι)} (x : polyhedralProduct A F) :
    (polyhedralProductDualHomeomorph A F x : ∀ i, X i) = (x : ∀ i, X i) := rfl

@[simp, grind =] lemma coe_polyhedralProductDualHomeomorph_symm_apply {A : ∀ i, Set (X i)}
    {F : LowerSet (Set ι)} (x : complementPolyhedralProduct (fun i ↦ (A i)ᶜ) F.alexanderDual) :
    ((polyhedralProductDualHomeomorph A F).symm x : ∀ i, X i) = (x : ∀ i, X i) := rfl

end DualHomeomorph

end TopologicalSpace

namespace PreAbstractSimplicialComplex

section FintypeDuality

variable {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*}

/-- Over a nonempty finite vertex type with `Finset.univ ∉ K`, `K.complementPolyhedralProduct A`
equals `K.alexanderDual.polyhedralProduct (fun i ↦ (A i)ᶜ)`. -/
theorem complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual
    (A : ∀ i, Set (X i)) {K : PreAbstractSimplicialComplex ι}
    (hK : (Finset.univ : Finset ι) ∉ K) :
    K.complementPolyhedralProduct A = K.alexanderDual.polyhedralProduct (fun i ↦ (A i)ᶜ) := by
  rw [complementPolyhedralProduct_def,
    TopologicalSpace.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual,
    ← faceIdeal_alexanderDual hK, ← polyhedralProduct_def]

end FintypeDuality

section FintypeHomeomorph

variable {ι : Type*} [Fintype ι] [Nonempty ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- Canonical identity-coordinate homeomorphism between `K.complementPolyhedralProduct A` and
`K.alexanderDual.polyhedralProduct (fun i ↦ (A i)ᶜ)` when `ι` is finite and nonempty and
`Finset.univ ∉ K`. -/
def complementPolyhedralProductDualHomeomorph (A : ∀ i, Set (X i))
    {K : PreAbstractSimplicialComplex ι} (hK : (Finset.univ : Finset ι) ∉ K) :
    K.complementPolyhedralProduct A ≃ₜ K.alexanderDual.polyhedralProduct (fun i ↦ (A i)ᶜ) :=
  Homeomorph.setCongr (complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual A hK)

lemma complementPolyhedralProductDualHomeomorph_def (A : ∀ i, Set (X i))
    {K : PreAbstractSimplicialComplex ι} (hK : (Finset.univ : Finset ι) ∉ K) :
    K.complementPolyhedralProductDualHomeomorph A hK =
      Homeomorph.setCongr (complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual A hK) :=
  rfl

@[simp, grind =] lemma coe_complementPolyhedralProductDualHomeomorph_apply {A : ∀ i, Set (X i)}
    {K : PreAbstractSimplicialComplex ι} (hK : (Finset.univ : Finset ι) ∉ K)
    (x : K.complementPolyhedralProduct A) :
    (K.complementPolyhedralProductDualHomeomorph A hK x : ∀ i, X i) = (x : ∀ i, X i) := rfl

@[simp, grind =] lemma coe_complementPolyhedralProductDualHomeomorph_symm_apply {A : ∀ i, Set (X i)}
    {K : PreAbstractSimplicialComplex ι} (hK : (Finset.univ : Finset ι) ∉ K)
    (x : K.alexanderDual.polyhedralProduct (fun i ↦ (A i)ᶜ)) :
    ((K.complementPolyhedralProductDualHomeomorph A hK).symm x : ∀ i, X i) = (x : ∀ i, X i) := rfl

end FintypeHomeomorph

end PreAbstractSimplicialComplex

namespace TopologicalSpace

section CoordinateSubspace

variable {ι : Type*}

/-- The *coordinate subspace* $L_S = \{x \in \prod_{i \in \iota} E_i \mid \forall i \notin S,\,
x_i = 0\} = (\underline{E}, \{\underline{0}\})^S$ supported on $S \subseteq \iota$. -/
def coordSubspace (E : ι → Type*) [∀ i, Zero (E i)] (S : Set ι) : Set (∀ i, E i) :=
  polyhedralFace (fun i ↦ ({0} : Set (E i))) S

lemma coordSubspace_def (E : ι → Type*) [∀ i, Zero (E i)] (S : Set ι) :
    coordSubspace E S = polyhedralFace (fun i ↦ ({0} : Set (E i))) S := rfl

@[simp, grind =] lemma mem_coordSubspace_iff {E : ι → Type*} [∀ i, Zero (E i)] {S : Set ι}
    {x : ∀ i, E i} :
    x ∈ coordSubspace E S ↔ ∀ i, i ∉ S → x i = 0 := by
  rw [coordSubspace_def, mem_polyhedralFace_iff]; simp

/-- The *vanishing coordinate subspace* $H_T = \{x \in \prod_{i \in \iota} E_i \mid
\forall i \in T,\, x_i = 0\}$ along $T \subseteq \iota$. -/
def vanishingCoordSubspace (E : ι → Type*) [∀ i, Zero (E i)] (T : Set ι) : Set (∀ i, E i) :=
  {x : ∀ i, E i | ∀ i ∈ T, x i = 0}

lemma vanishingCoordSubspace_def (E : ι → Type*) [∀ i, Zero (E i)] (T : Set ι) :
    vanishingCoordSubspace E T = {x : ∀ i, E i | ∀ i ∈ T, x i = 0} := rfl

@[simp, grind =] lemma mem_vanishingCoordSubspace_iff {E : ι → Type*} [∀ i, Zero (E i)] {T : Set ι}
    {x : ∀ i, E i} :
    x ∈ vanishingCoordSubspace E T ↔ ∀ i ∈ T, x i = 0 := Iff.rfl

/-- Duality between coordinate subspaces: $H_T = L_{T^c}$. -/
theorem vanishingCoordSubspace_eq_coordSubspace_compl (E : ι → Type*) [∀ i, Zero (E i)]
    (T : Set ι) : vanishingCoordSubspace E T = coordSubspace E Tᶜ := by ext x; simp

/-- The union $\bigcup_{S \in F} L_S$ equals the polyhedral product of $(E_i, \{0\})$ over $F$. -/
theorem biUnion_coordSubspace_eq_polyhedralProduct (E : ι → Type*) [∀ i, Zero (E i)]
    (F : LowerSet (Set ι)) :
    (⋃ S ∈ F, coordSubspace E S) = polyhedralProduct (fun i ↦ ({0} : Set (E i))) F := by
  simp_rw [coordSubspace_def, ← polyhedralProduct_def]

/-- The complement of $\bigcup_{S \in F} L_S$ is `complementPolyhedralProduct` of $(E_i, \{0\})$. -/
theorem compl_biUnion_coordSubspace_eq_complementPolyhedralProduct
    (E : ι → Type*) [∀ i, Zero (E i)] (F : LowerSet (Set ι)) :
    (⋃ S ∈ F, coordSubspace E S)ᶜ = complementPolyhedralProduct (fun i ↦ ({0} : Set (E i))) F := by
  rw [biUnion_coordSubspace_eq_polyhedralProduct, compl_polyhedralProduct]

/-- The complement of $\bigcup_{S \in F} L_S$ equals the punctured polyhedral product over
$F^\vee$. -/
theorem compl_biUnion_coordSubspace_eq_polyhedralProduct_alexanderDual
    (E : ι → Type*) [∀ i, Zero (E i)] (F : LowerSet (Set ι)) :
    (⋃ S ∈ F, coordSubspace E S)ᶜ =
      polyhedralProduct (fun i ↦ ({0}ᶜ : Set (E i))) F.alexanderDual := by
  rw [compl_biUnion_coordSubspace_eq_complementPolyhedralProduct,
    complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual]

/-- The missing-face arrangement $\bigcup_{T \notin F} H_T$ equals the polyhedral product of
$(E_i, \{0\})$ over $F^\vee$. -/
theorem biUnion_vanishingCoordSubspace_notMem_eq (E : ι → Type*) [∀ i, Zero (E i)]
    (F : LowerSet (Set ι)) :
    (⋃ T ∉ F, vanishingCoordSubspace E T) =
      polyhedralProduct (fun i ↦ ({0} : Set (E i))) F.alexanderDual := by
  ext x
  simp only [Set.mem_iUnion, mem_vanishingCoordSubspace_iff, exists_prop, mem_polyhedralProduct_iff,
    LowerSet.mem_alexanderDual_iff]
  refine ⟨fun ⟨T, hTF, hxT⟩ hmem ↦ hTF (F.lower ?_ hmem), fun hnot ↦ ?_⟩
  · exact fun i hi ↦ notMem_polyhedralSupport_iff.mpr (Set.mem_singleton_iff.mpr (hxT i hi))
  · refine ⟨(polyhedralSupport (fun i ↦ ({0} : Set (E i))) x)ᶜ, hnot, fun i hi ↦ ?_⟩
    exact Set.mem_singleton_iff.mp (notMem_polyhedralSupport_iff.mp hi)

/-- The Buchstaber--Panov complement $(\bigcup_{T \notin F} H_T)^c$ equals the complement
polyhedral product of $(E_i, \{0\})$ over $F^\vee$. -/
theorem compl_biUnion_vanishingCoordSubspace_notMem_eq_complement
    (E : ι → Type*) [∀ i, Zero (E i)] (F : LowerSet (Set ι)) :
    (⋃ T ∉ F, vanishingCoordSubspace E T)ᶜ =
      complementPolyhedralProduct (fun i ↦ ({0} : Set (E i))) F.alexanderDual := by
  rw [biUnion_vanishingCoordSubspace_notMem_eq, compl_polyhedralProduct]

/-- The Buchstaber--Panov complement $(\bigcup_{T \notin F} H_T)^c$ equals the punctured polyhedral
product $\mathcal{Z}_F(\underline{E}, \underline{E}^\times)$ over $F$. -/
theorem compl_biUnion_vanishingCoordSubspace_notMem_eq_punctured
    (E : ι → Type*) [∀ i, Zero (E i)] (F : LowerSet (Set ι)) :
    (⋃ T ∉ F, vanishingCoordSubspace E T)ᶜ =
      polyhedralProduct (fun i ↦ ({0}ᶜ : Set (E i))) F := by
  rw [compl_biUnion_vanishingCoordSubspace_notMem_eq_complement,
    complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual,
    LowerSet.alexanderDual_alexanderDual]

end CoordinateSubspace

section ConcreteWitnesses

/-- The combinatorial Alexander dual of `simplexOneBoundary` on `Fin 2` is `LowerSet.Iic ∅`. -/
@[simp] theorem alexanderDual_simplexOneBoundary :
    simplexOneBoundary.alexanderDual = LowerSet.Iic ∅ := by
  refine SetLike.ext fun S ↦ ?_
  rw [LowerSet.mem_alexanderDual_iff, mem_simplexOneBoundary_iff, LowerSet.mem_Iic_iff,
    Set.subset_empty_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_, fun hS hc ↦ ?_⟩
  · match i with
    | ⟨0, _⟩ =>
      refine h (Or.inr fun j hj ↦ ?_)
      match j with | ⟨0, _⟩ => exact (hj hi).elim | ⟨1, _⟩ => rfl
    | ⟨1, _⟩ =>
      refine h (Or.inl fun j hj ↦ ?_)
      match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj hi).elim
  · subst hS
    rcases hc with h0 | h1
    · exact absurd (Set.mem_singleton_iff.mp (h0 (Set.notMem_empty (1 : Fin 2)))) (by decide)
    · exact absurd (Set.mem_singleton_iff.mp (h1 (Set.notMem_empty (0 : Fin 2)))) (by decide)

/-- `simplexOneBoundary` coincides with the face ideal of `simplexBoundary Finset.univ` on
`Fin 2`. -/
theorem simplexOneBoundary_eq_faceIdeal_simplexBoundary :
    simplexOneBoundary =
      (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 2))).faceIdeal := by
  rw [← LowerSet.alexanderDual_inj, alexanderDual_simplexOneBoundary,
    PreAbstractSimplicialComplex.faceIdeal_simplexBoundary_univ_alexanderDual]

/-- Complement--Alexander Duality witness on `Fin 2 → ℝ` for $(\mathbb{R}, \{0\})$ over
`simplexOneBoundary`. -/
theorem complementPolyhedralProduct_zeroSingleton_simplexOneBoundary_eq_dual :
    complementPolyhedralProduct (fun _ : Fin 2 ↦ ({0} : Set ℝ)) simplexOneBoundary =
      polyhedralProduct (fun _ : Fin 2 ↦ ({0}ᶜ : Set ℝ)) (LowerSet.Iic ∅) := by
  rw [complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual,
    alexanderDual_simplexOneBoundary]

/-- Complement--Alexander Duality witness for `realMomentAngleSquare` inside $[-1, 1]^2$. -/
theorem complement_realMomentAngleSquare_eq_dual :
    (realMomentAngleSquare)ᶜ =
      polyhedralProduct (fun _ : Fin 2 ↦ unitIntervalBoundaryᶜ) (LowerSet.Iic ∅) := by
  rw [realMomentAngleSquare_def, compl_polyhedralProduct,
    complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual,
    alexanderDual_simplexOneBoundary]

/-- Positive witness on `Fin 2 → ℝ`: $(1, 0) \in \mathrm{coordSubspace}\,(\mathrm{fun}\,\_ \mapsto
\mathbb{R})\,\{0\}$. -/
theorem mem_coordSubspace_fin_two_zero :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈ coordSubspace (fun _ : Fin 2 ↦ ℝ) {0} := by
  rw [mem_coordSubspace_iff]; intro i hi; simpa using hi

/-- Negative witness on `Fin 2 → ℝ`: $(1, 1) \notin \mathrm{coordSubspace}\,(\mathrm{fun}\,\_
\mapsto \mathbb{R})\,\{0\}$. -/
theorem notMem_coordSubspace_fin_two_zero :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ coordSubspace (fun _ : Fin 2 ↦ ℝ) {0} := by
  rw [mem_coordSubspace_iff]; exact fun h ↦ one_ne_zero (h 1 (by decide))

/-- Positive witness on `Fin 2 → ℝ`: $(1, 0) \in
\mathrm{vanishingCoordSubspace}\,(\mathrm{fun}\,\_ \mapsto \mathbb{R})\,\{1\}$. -/
theorem mem_vanishingCoordSubspace_fin_two_one :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) ∈
      vanishingCoordSubspace (fun _ : Fin 2 ↦ ℝ) {1} := by
  rw [mem_vanishingCoordSubspace_iff]; rintro i rfl; rfl

/-- Negative witness on `Fin 2 → ℝ`: $(1, 1) \notin
\mathrm{vanishingCoordSubspace}\,(\mathrm{fun}\,\_ \mapsto \mathbb{R})\,\{1\}$. -/
theorem notMem_vanishingCoordSubspace_fin_two_one :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∉ vanishingCoordSubspace (fun _ : Fin 2 ↦ ℝ) {1} := by
  rw [mem_vanishingCoordSubspace_iff]; exact fun h ↦ one_ne_zero (h 1 (Set.mem_singleton 1))

/-- Active simplicial duality witness on `Fin 2`: applying simplicial Complement--Alexander Duality
to `simplexBoundary Finset.univ` identifies its complement polyhedral product with `⊥`. -/
theorem simplexBoundary_complementPolyhedralProduct_zeroSingleton_fin_two :
    (PreAbstractSimplicialComplex.simplexBoundary
        (Finset.univ : Finset (Fin 2))).complementPolyhedralProduct
        (fun _ : Fin 2 ↦ ({0} : Set ℝ)) =
      (⊥ : PreAbstractSimplicialComplex (Fin 2)).polyhedralProduct
        (fun _ : Fin 2 ↦ ({0}ᶜ : Set ℝ)) := by
  rw [PreAbstractSimplicialComplex.complementPolyhedralProduct_eq_polyhedralProduct_alexanderDual
      (fun _ : Fin 2 ↦ ({0} : Set ℝ)) PreAbstractSimplicialComplex.self_notMem_simplexBoundary,
    PreAbstractSimplicialComplex.alexanderDual_simplexBoundary_univ]

end ConcreteWitnesses

end TopologicalSpace

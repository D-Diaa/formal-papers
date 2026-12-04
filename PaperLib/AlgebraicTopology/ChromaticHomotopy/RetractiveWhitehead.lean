/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.Determinant.Basic
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Topology.Category.TopCat.Basic

/-!
# Retractive Spaces, Algebraic Whitehead Groups, and Borel Rational $K(\mathbb{Z})$ Ranks

Under standard Lean axioms, this module develops the foundational categorical and algebraic
invariants underlying Waldhausen's $A$-theory and manifold pseudoisotopy:

1. **Pointed category of retractive spaces $\mathcal{R}(X)$** (`RetractiveSpace`,
   `RetractiveSpaceHom`): topological spaces $Y$ equipped with a section $i \colon X \to Y$ and
   retraction $r \colon Y \to X$ satisfying $r \circ i = \mathrm{id}_X$, proving that $i$ is a
   topological embedding, $(X, \mathrm{id}_X, \mathrm{id}_X)$ is a categorical zero object, and
   closed embeddings and weak homotopy equivalences are closed under identities, composition, and
   isomorphisms.
2. **Algebraic Whitehead group $\mathrm{Wh}(G)$ and Taylor–Milnor invariance** (`conjRingHom`,
   `AlgebraicWhiteheadGroup`, `AlgebraicWhiteheadGroup.map`): the quotient
   $\mathrm{Wh}(G) = K_1(\mathbb{Z}[G]) / \langle \pm G \rangle$ over
   `TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G)`, covariant functoriality along group homomorphisms,
   and constructive proofs that inner conjugation acts trivially on $K_1(R)$ and on
   $\mathrm{Wh}(G)$.
3. **Borel rational $K(\mathbb{Z})$ rank formula** (`borelRationalKRank`): an arithmetic indicator
   function `ℕ → ℕ` recording the numerical values of Borel's theorem for
   $\dim_{\mathbb{Q}}(K_m(\mathbb{Z}) \otimes \mathbb{Q})$ at $m = 0$, $1 \le m \le 4$, and
   $m = 4k + 5$ (standalone arithmetic formula, not yet linked to a formal definition of
   $K_m(\mathbb{Z})$).

## Main definitions

* `PaperLib.AlgebraicTopology.ChromaticHomotopy.RetractiveSpace`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.RetractiveSpace.zero`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.RetractiveSpaceHom`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsClosedRetractiveCofibration`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsRetractiveWeakEquivalence`: pointed category of
  retractive spaces $\mathcal{R}(X)$ with closed embeddings (a necessary condition for topological
  cofibrations, without the homotopy extension property) and weak homotopy equivalences.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.conjRingHom`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.groupRingUnit`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.groupRingUnitHom`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.whiteheadTrivialSubgroup`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AlgebraicWhiteheadGroup`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AlgebraicWhiteheadGroup.mk`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AlgebraicWhiteheadGroup.map`: algebraic Whitehead
  group $\mathrm{Wh}(G) = K_1(\mathbb{Z}[G]) / \langle \pm G \rangle$ and its functoriality.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.borelRationalKRank`: arithmetic indicator function
  recording the numerical values of Borel's rational $K(\mathbb{Z})$ ranks.

## Main results

* `PaperLib.AlgebraicTopology.ChromaticHomotopy.RetractiveSpace.isEmbedding_incl`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.RetractiveSpace.isZero_zero`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.isClosedRetractiveCofibration_id`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsClosedRetractiveCofibration.comp`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.isRetractiveWeakEquivalence_id`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.IsRetractiveWeakEquivalence.comp`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.isRetractiveWeakEquivalence_of_isIso`: structural
  properties of $\mathcal{R}(X)$.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.algebraicK1_map_conjRingHom`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.AlgebraicWhiteheadGroup.map_conj_eq_id`:
  Taylor–Milnor inner-automorphism invariance on $K_1(R)$ and $\mathrm{Wh}(G)$.
* `PaperLib.AlgebraicTopology.ChromaticHomotopy.borelRationalKRank_zero`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.borelRationalKRank_four_mul_add_five`,
  `PaperLib.AlgebraicTopology.ChromaticHomotopy.borelRationalKRank_of_one_le_le_four`: arithmetic
  evaluations of `borelRationalKRank` at $m = 0$, $1 \le m \le 4$, and $m = 4k + 5$.

## References

* J. Milnor, *Whitehead torsion*, Bull. Amer. Math. Soc. **72** (1966), 358–426,
  doi:10.1090/s0002-9904-1966-11484-2.
* L. R. Taylor, *Surgery groups and inner automorphisms*, in *Algebraic K-Theory, III*,
  Lecture Notes in Math. **343**, Springer, 1973, pp. 471–477.
* A. Borel, *Stable real cohomology of arithmetic groups*, Ann. Sci. École Norm. Sup. (4) **7**
  (1974), 235–272, doi:10.24033/asens.1269.
* F. Waldhausen, *Algebraic K-theory of spaces*, in *Algebraic and Geometric Topology*,
  Lecture Notes in Math. **1126**, Springer, 1985, pp. 318–419, doi:10.1007/bfb0074449.
-/

public section
noncomputable section

open CategoryTheory Limits

universe u

namespace PaperLib.AlgebraicTopology.ChromaticHomotopy

/-! ### 1. Pointed Category of Retractive Spaces $\mathcal{R}(X)$ -/

/-- A retractive topological space $(Y, i, r)$ over a base space $X \in \mathsf{Top}$: a total space
$Y$ equipped with continuous section $i \colon X \to Y$ and retraction $r \colon Y \to X$ satisfying
$i \gg r = \mathrm{id}_X$. -/
structure RetractiveSpace (X : TopCat.{u}) : Type (u + 1) where
  /-- Underlying total space $Y \in \mathsf{Top}$. -/
  total : TopCat.{u}
  /-- Canonical inclusion section $i \colon X \to Y$. -/
  incl : X ⟶ total
  /-- Canonical retraction $r \colon Y \to X$. -/
  retr : total ⟶ X
  /-- Retraction identity $r \circ i = \mathrm{id}_X$. -/
  incl_retr : incl ≫ retr = 𝟙 X

namespace RetractiveSpace

/-- Trivial retractive space $(X, \mathrm{id}_X, \mathrm{id}_X)$ over $X$. -/
@[expose] def zero (X : TopCat.{u}) : RetractiveSpace X where
  total := X
  incl := 𝟙 X
  retr := 𝟙 X
  incl_retr := Category.id_comp (𝟙 X)

instance instInhabited (X : TopCat.{u}) : Inhabited (RetractiveSpace X) := ⟨zero X⟩

/-- Every structural section $i \colon X \to Y$ of a retractive space is a topological embedding. -/
theorem isEmbedding_incl {X : TopCat.{u}} (Y : RetractiveSpace X) :
    Topology.IsEmbedding Y.incl.hom := by
  have hcomp : Y.retr.hom ∘ Y.incl.hom = id := by
    funext x
    exact congr($(Y.incl_retr) x)
  have hind : Topology.IsInducing (Y.retr.hom ∘ Y.incl.hom) := by
    rw [hcomp]
    exact Topology.IsInducing.id
  exact ⟨Topology.IsInducing.of_comp Y.incl.hom.continuous Y.retr.hom.continuous hind,
    Function.LeftInverse.injective fun x ↦ congrFun hcomp x⟩

end RetractiveSpace

/-- Morphism of retractive spaces over $X$, commuting with both `incl` and `retr`. -/
@[ext] structure RetractiveSpaceHom {X : TopCat.{u}} (Y₁ Y₂ : RetractiveSpace X) : Type u where
  /-- Underlying continuous map $Y_1 \to Y_2$ in `TopCat.{u}`. -/
  hom : Y₁.total ⟶ Y₂.total
  /-- Compatibility with base inclusions $i_2 = f \circ i_1$. -/
  incl_comm : Y₁.incl ≫ hom = Y₂.incl
  /-- Compatibility with base retractions $r_1 = r_2 \circ f$. -/
  retr_comm : hom ≫ Y₂.retr = Y₁.retr

instance instCategoryRetractiveSpace (X : TopCat.{u}) :
    Category.{u, u + 1} (RetractiveSpace X) where
  Hom Y₁ Y₂ := RetractiveSpaceHom Y₁ Y₂
  id Y := ⟨𝟙 Y.total, Category.comp_id _, Category.id_comp _⟩
  comp f g :=
    { hom := f.hom ≫ g.hom
      incl_comm := by rw [← Category.assoc, f.incl_comm, g.incl_comm]
      retr_comm := by rw [Category.assoc, g.retr_comm, f.retr_comm] }
  id_comp _ := RetractiveSpaceHom.ext (Category.id_comp _)
  comp_id _ := RetractiveSpaceHom.ext (Category.comp_id _)
  assoc _ _ _ := RetractiveSpaceHom.ext (Category.assoc _ _ _)

/-- The underlying morphism of the identity on a retractive space is the identity. -/
@[simp, grind =] theorem RetractiveSpaceHom.id_hom {X : TopCat.{u}} (Y : RetractiveSpace X) :
    (𝟙 Y : Y ⟶ Y).hom = 𝟙 Y.total := rfl

/-- The underlying morphism of a composite of retractive-space morphisms is the composite. -/
@[simp, grind =] theorem RetractiveSpaceHom.comp_hom {X : TopCat.{u}}
    {Y₁ Y₂ Y₃ : RetractiveSpace X} (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- `RetractiveSpace.zero X` is a categorical zero object in `RetractiveSpace X`. -/
theorem RetractiveSpace.isZero_zero (X : TopCat.{u}) :
    Limits.IsZero (RetractiveSpace.zero X) where
  unique_to Y :=
    ⟨{ default := ⟨Y.incl, Category.id_comp _, Y.incl_retr⟩
       uniq f := RetractiveSpaceHom.ext <| (Category.id_comp f.hom).symm.trans f.incl_comm }⟩
  unique_from Y :=
    ⟨{ default := ⟨Y.retr, Y.incl_retr, Category.comp_id _⟩
       uniq f := RetractiveSpaceHom.ext <| (Category.comp_id f.hom).symm.trans f.retr_comm }⟩

instance instHasZeroObjectRetractiveSpace (X : TopCat.{u}) :
    Limits.HasZeroObject (RetractiveSpace X) :=
  ⟨RetractiveSpace.zero X, RetractiveSpace.isZero_zero X⟩

/-- Closed-embedding predicate on morphisms in `RetractiveSpace X`. Note that this encodes only
`Topology.IsClosedEmbedding` on the underlying continuous map and does not assert the homotopy
extension property of a topological cofibration. -/
@[expose] def IsClosedRetractiveCofibration {X : TopCat.{u}} {Y₁ Y₂ : RetractiveSpace X}
    (f : Y₁ ⟶ Y₂) : Prop :=
  Topology.IsClosedEmbedding f.hom.hom

/-- Every identity morphism in `RetractiveSpace X` satisfies `IsClosedRetractiveCofibration`. -/
theorem isClosedRetractiveCofibration_id {X : TopCat.{u}} (Y : RetractiveSpace X) :
    IsClosedRetractiveCofibration (𝟙 Y) :=
  Topology.IsClosedEmbedding.id

/-- Morphisms satisfying `IsClosedRetractiveCofibration` are closed under composition. -/
theorem IsClosedRetractiveCofibration.comp {X : TopCat.{u}} {Y₁ Y₂ Y₃ : RetractiveSpace X}
    {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃}
    (hf : IsClosedRetractiveCofibration f) (hg : IsClosedRetractiveCofibration g) :
    IsClosedRetractiveCofibration (f ≫ g) := by
  change Topology.IsClosedEmbedding (g.hom.hom ∘ f.hom.hom)
  exact Topology.IsClosedEmbedding.comp hg hf

/-- Weak homotopy equivalence predicate on morphisms in `RetractiveSpace X`. -/
@[expose] def IsRetractiveWeakEquivalence {X : TopCat.{u}} {Y₁ Y₂ : RetractiveSpace X}
    (f : Y₁ ⟶ Y₂) : Prop :=
  f.hom.hom.IsWeakHomotopyEquivalence

/-- Every identity morphism in `RetractiveSpace X` is a retractive weak equivalence. -/
theorem isRetractiveWeakEquivalence_id {X : TopCat.{u}} (Y : RetractiveSpace X) :
    IsRetractiveWeakEquivalence (𝟙 Y) :=
  (ContinuousMap.HomotopyEquiv.refl Y.total).isWeakHomotopyEquivalence

/-- Retractive weak equivalences are closed under composition. -/
theorem IsRetractiveWeakEquivalence.comp {X : TopCat.{u}} {Y₁ Y₂ Y₃ : RetractiveSpace X}
    {f : Y₁ ⟶ Y₂} {g : Y₂ ⟶ Y₃}
    (hf : IsRetractiveWeakEquivalence f) (hg : IsRetractiveWeakEquivalence g) :
    IsRetractiveWeakEquivalence (f ≫ g) :=
  ContinuousMap.IsWeakHomotopyEquivalence.comp hg hf

/-- Every categorical isomorphism in `RetractiveSpace X` is a retractive weak equivalence. -/
theorem isRetractiveWeakEquivalence_of_isIso {X : TopCat.{u}} {Y₁ Y₂ : RetractiveSpace X}
    (f : Y₁ ⟶ Y₂) [IsIso f] : IsRetractiveWeakEquivalence f := by
  let e : Y₁ ≅ Y₂ := asIso f
  let heq : ContinuousMap.HomotopyEquiv Y₁.total Y₂.total :=
    { toFun := e.hom.hom.hom
      invFun := e.inv.hom.hom
      left_inv := by
        have h : e.inv.hom.hom.comp e.hom.hom.hom = ContinuousMap.id Y₁.total := by
          ext x
          exact congr($(congrArg RetractiveSpaceHom.hom e.hom_inv_id) x)
        exact h ▸ ContinuousMap.Homotopic.refl _
      right_inv := by
        have h : e.hom.hom.hom.comp e.inv.hom.hom = ContinuousMap.id Y₂.total := by
          ext y
          exact congr($(congrArg RetractiveSpaceHom.hom e.inv_hom_id) y)
        exact h ▸ ContinuousMap.Homotopic.refl _ }
  exact heq.isWeakHomotopyEquivalence

/-! ### 2. Algebraic Whitehead Group $\mathrm{Wh}(G)$ and Inner-Automorphism Invariance -/

/-- Inner conjugation ring endomorphism $r \mapsto u r u^{-1}$ of a unit $u \in R^\times$. -/
@[expose] def conjRingHom {R : Type u} [Ring R] (u : Rˣ) : R →+* R where
  toFun r := (u : R) * r * (↑u⁻¹ : R)
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]

private def scalarDiagGL {R : Type u} [Ring R] (n : ℕ) (u : Rˣ) :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.diagonal fun _ ↦ (u : R)
  inv := Matrix.diagonal fun _ ↦ (↑u⁻¹ : R)
  val_inv := by simp [Matrix.diagonal_mul_diagonal]
  inv_val := by simp [Matrix.diagonal_mul_diagonal]

/-- **Taylor–Milnor Inner-Automorphism Invariance on $K_1(R)$**: for every associative unital ring
$R$ and unit $u \in R^\times$, inner conjugation `conjRingHom u` induces the identity on
`TauCeti.AlgebraicK1 R`. -/
@[simp, grind =] theorem algebraicK1_map_conjRingHom {R : Type u} [Ring R] (u : Rˣ) :
    TauCeti.AlgebraicK1.map (conjRingHom u) = MonoidHom.id (TauCeti.AlgebraicK1 R) := by
  refine TauCeti.AlgebraicK1.hom_ext fun n ↦ MonoidHom.ext fun M ↦ ?_
  simp only [MonoidHom.comp_apply, TauCeti.AlgebraicK1.map_mk, MonoidHom.id_apply]
  have hconj : Units.map ((conjRingHom u).mapMatrix (m := Fin n)).toMonoidHom M =
      scalarDiagGL n u * M * (scalarDiagGL n u)⁻¹ := by
    refine Units.ext ?_
    ext i j
    have hd1 : (scalarDiagGL n u).val = Matrix.diagonal fun _ : Fin n ↦ (u : R) := rfl
    have hd2 : (scalarDiagGL n u)⁻¹.val = Matrix.diagonal fun _ : Fin n ↦ (↑u⁻¹ : R) := rfl
    change (u : R) * M.1 i j * (↑u⁻¹ : R) =
      (((scalarDiagGL n u).val * M.1) * (scalarDiagGL n u)⁻¹.val) i j
    rw [hd1, hd2, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hconj, map_mul, map_mul, map_inv,
    mul_right_comm (TauCeti.AlgebraicK1.mk R n (scalarDiagGL n u)),
    mul_inv_cancel, one_mul]

/-- Canonical unit in $(\mathbb{Z}[G])^\times$ attached to a group element $g \in G$. -/
@[expose] def groupRingUnit {G : Type u} [Group G] (g : G) : (MonoidAlgebra ℤ G)ˣ where
  val := MonoidAlgebra.of ℤ G g
  inv := MonoidAlgebra.of ℤ G g⁻¹
  val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
  inv_val := by rw [← map_mul, inv_mul_cancel, map_one]

/-- Group homomorphism $G \to (\mathbb{Z}[G])^\times$ embedding group elements as monomial units. -/
@[expose] def groupRingUnitHom (G : Type u) [Group G] : G →* (MonoidAlgebra ℤ G)ˣ where
  toFun := groupRingUnit
  map_one' := Units.ext (map_one (MonoidAlgebra.of ℤ G))
  map_mul' g₁ g₂ := Units.ext (map_mul (MonoidAlgebra.of ℤ G) g₁ g₂)

/-- Subgroup of `TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G)` generated by $[-1]$ and the monomial
group units $[g]$ ($g \in G$). -/
@[expose] def whiteheadTrivialSubgroup (G : Type u) [Group G] :
    Subgroup (TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G)) :=
  Subgroup.closure
    ({TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (-1)} ∪
      Set.range fun g : G ↦ TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (groupRingUnit g))

/-- **Algebraic Whitehead Group** $\mathrm{Wh}(G) = K_1(\mathbb{Z}[G]) / \langle \pm G \rangle$ of a
group $G$. -/
@[expose] def AlgebraicWhiteheadGroup (G : Type u) [Group G] : Type u :=
  TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G) ⧸ whiteheadTrivialSubgroup G

instance instCommGroupAlgebraicWhiteheadGroup (G : Type u) [Group G] :
    CommGroup (AlgebraicWhiteheadGroup G) :=
  QuotientGroup.Quotient.commGroup (whiteheadTrivialSubgroup G)

namespace AlgebraicWhiteheadGroup

/-- Canonical quotient homomorphism $K_1(\mathbb{Z}[G]) \to \mathrm{Wh}(G)$. -/
@[expose] def mk (G : Type u) [Group G] :
    TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G) →* AlgebraicWhiteheadGroup G :=
  QuotientGroup.mk' (whiteheadTrivialSubgroup G)

/-- The image of $[-1] \in K_1(\mathbb{Z}[G])$ in $\mathrm{Wh}(G)$ is trivial. -/
@[simp, grind =] theorem mk_ofUnits_neg_one (G : Type u) [Group G] :
    mk G (TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (-1)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr <|
    Subgroup.subset_closure (Or.inl (Set.mem_singleton _))

/-- The image of every monomial group unit $[g] \in K_1(\mathbb{Z}[G])$ in $\mathrm{Wh}(G)$ is
trivial. -/
@[simp, grind =] theorem mk_ofUnits_groupRingUnit {G : Type u} [Group G] (g : G) :
    mk G (TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (groupRingUnit g)) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr <|
    Subgroup.subset_closure (Or.inr ⟨g, rfl⟩)

/-- Every group homomorphism $\varphi \colon G \to H$ maps `whiteheadTrivialSubgroup G` into
`whiteheadTrivialSubgroup H`. -/
theorem whiteheadTrivialSubgroup_le_comap {G H : Type u} [Group G] [Group H]
    (φ : G →* H) :
    whiteheadTrivialSubgroup G ≤
      (whiteheadTrivialSubgroup H).comap
        (TauCeti.AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ)) := by
  rw [whiteheadTrivialSubgroup, Subgroup.closure_le]
  rintro x (hx | ⟨g, rfl⟩)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    change TauCeti.AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ)
        (TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (-1)) ∈
      whiteheadTrivialSubgroup H
    rw [TauCeti.AlgebraicK1.map_ofUnits]
    have hneg :
        Units.map
            (MonoidAlgebra.mapDomainRingHom ℤ φ : MonoidAlgebra ℤ G →* MonoidAlgebra ℤ H)
            (-1) =
          (-1 : (MonoidAlgebra ℤ H)ˣ) := by
      ext
      simp
    rw [hneg]
    exact Subgroup.subset_closure (Or.inl (Set.mem_singleton _))
  · change TauCeti.AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ)
        (TauCeti.AlgebraicK1.ofUnits (MonoidAlgebra ℤ G) (groupRingUnit g)) ∈
      whiteheadTrivialSubgroup H
    rw [TauCeti.AlgebraicK1.map_ofUnits]
    have hg :
        Units.map
            (MonoidAlgebra.mapDomainRingHom ℤ φ : MonoidAlgebra ℤ G →* MonoidAlgebra ℤ H)
            (groupRingUnit g) =
          groupRingUnit (φ g) := by
      ext
      simp [groupRingUnit]
    rw [hg]
    exact Subgroup.subset_closure (Or.inr ⟨φ g, rfl⟩)

/-- Covariant functorial pushforward $\varphi_* \colon \mathrm{Wh}(G) \to \mathrm{Wh}(H)$ along a
group homomorphism $\varphi \colon G \to H$. -/
@[expose] def map {G H : Type u} [Group G] [Group H] (φ : G →* H) :
    AlgebraicWhiteheadGroup G →* AlgebraicWhiteheadGroup H :=
  QuotientGroup.map (whiteheadTrivialSubgroup G) (whiteheadTrivialSubgroup H)
    (TauCeti.AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ))
    (whiteheadTrivialSubgroup_le_comap φ)

/-- `AlgebraicWhiteheadGroup.map` commutes with the quotient projection `mk`. -/
@[simp, grind =] theorem map_mk {G H : Type u} [Group G] [Group H] (φ : G →* H)
    (x : TauCeti.AlgebraicK1 (MonoidAlgebra ℤ G)) :
    map φ (mk G x) = mk H (TauCeti.AlgebraicK1.map (MonoidAlgebra.mapDomainRingHom ℤ φ) x) :=
  rfl

/-- Functoriality on identities for `AlgebraicWhiteheadGroup.map`. -/
@[simp, grind =] theorem map_id (G : Type u) [Group G] :
    map (MonoidHom.id G) = MonoidHom.id (AlgebraicWhiteheadGroup G) := by
  refine QuotientGroup.monoidHom_ext (whiteheadTrivialSubgroup G) (MonoidHom.ext fun x ↦ ?_)
  change map (MonoidHom.id G) (mk G x) = mk G x
  have hid : MonoidAlgebra.mapDomainRingHom ℤ (MonoidHom.id G) =
      RingHom.id (MonoidAlgebra ℤ G) :=
    congrArg AlgHom.toRingHom (MonoidAlgebra.mapDomainAlgHom_id (R := ℤ) (A := ℤ) (M := G))
  rw [map_mk, hid, TauCeti.AlgebraicK1.map_id, MonoidHom.id_apply]

/-- Functoriality on composition for `AlgebraicWhiteheadGroup.map`. -/
@[simp, grind =] theorem map_comp {G H K : Type u} [Group G] [Group H] [Group K]
    (ψ : H →* K) (φ : G →* H) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  refine QuotientGroup.monoidHom_ext (whiteheadTrivialSubgroup G) (MonoidHom.ext fun x ↦ ?_)
  change map (ψ.comp φ) (mk G x) = map ψ (map φ (mk G x))
  have hcomp : MonoidAlgebra.mapDomainRingHom ℤ (ψ.comp φ) =
      (MonoidAlgebra.mapDomainRingHom ℤ ψ).comp (MonoidAlgebra.mapDomainRingHom ℤ φ) :=
    congrArg AlgHom.toRingHom (MonoidAlgebra.mapDomainAlgHom_comp (R := ℤ) (A := ℤ) φ ψ)
  rw [map_mk, map_mk, map_mk, hcomp, TauCeti.AlgebraicK1.map_comp, MonoidHom.comp_apply]

/-- **Taylor–Milnor Theorem on Whitehead Groups**: every inner automorphism
`MulAut.conj h` of $G$ acts trivially on $\mathrm{Wh}(G)$. -/
@[simp, grind =] theorem map_conj_eq_id {G : Type u} [Group G] (h : G) :
    map (MulAut.conj h : G →* G) = MonoidHom.id (AlgebraicWhiteheadGroup G) := by
  refine QuotientGroup.monoidHom_ext (whiteheadTrivialSubgroup G) (MonoidHom.ext fun x ↦ ?_)
  change map (MulAut.conj h : G →* G) (mk G x) = mk G x
  have hring : MonoidAlgebra.mapDomainRingHom ℤ (MulAut.conj h : G →* G) =
      conjRingHom (groupRingUnit h) := by
    have hval : (groupRingUnit h : MonoidAlgebra ℤ G) = MonoidAlgebra.single h 1 := rfl
    have hinv : (↑(groupRingUnit h)⁻¹ : MonoidAlgebra ℤ G) = MonoidAlgebra.single h⁻¹ 1 := rfl
    refine MonoidAlgebra.ringHom_ext (fun r ↦ ?_) (fun g ↦ ?_)
    · simp [conjRingHom, hval, hinv, MonoidAlgebra.single_mul_single]
    · simp [conjRingHom, hval, hinv, MonoidAlgebra.single_mul_single]
  rw [map_mk, hring, algebraicK1_map_conjRingHom, MonoidHom.id_apply]

end AlgebraicWhiteheadGroup

/-! ### 3. Arithmetic Formula for Borel's Rational $K(\mathbb{Z})$ Ranks -/

/-- Arithmetic indicator function `ℕ → ℕ` recording the numerical values of Borel's theorem on
$\dim_{\mathbb{Q}}(K_m(\mathbb{Z}) \otimes \mathbb{Q}) =
\dim_{\mathbb{Q}}(\pi_m A(\mathrm{pt}) \otimes \mathbb{Q})$ (Borel 1974): equal to $1$ for $m = 0$
and for $m \ge 5$ with $m \equiv 1 \pmod{4}$, and $0$ otherwise. This is a standalone arithmetic
formula, not yet connected to a formal definition of higher algebraic $K$-theory $K_m(\mathbb{Z})$.
-/
@[expose] def borelRationalKRank (m : ℕ) : ℕ :=
  if m = 0 then 1 else if 5 ≤ m ∧ m % 4 = 1 then 1 else 0

/-- Evaluation of the arithmetic indicator `borelRationalKRank` at `0`. -/
@[simp, grind =] theorem borelRationalKRank_zero : borelRationalKRank 0 = 1 := rfl

/-- Evaluation of the arithmetic indicator `borelRationalKRank` at `4 * k + 5`. -/
@[simp, grind =] theorem borelRationalKRank_four_mul_add_five (k : ℕ) :
    borelRationalKRank (4 * k + 5) = 1 := by
  have h5 : 5 ≤ 4 * k + 5 ∧ (4 * k + 5) % 4 = 1 := by omega
  simp [borelRationalKRank, h5]

/-- Evaluation of the arithmetic indicator `borelRationalKRank` for `1 ≤ m ≤ 4`. -/
theorem borelRationalKRank_of_one_le_le_four {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    borelRationalKRank m = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hnot5 : ¬ (5 ≤ m ∧ m % 4 = 1) := by omega
  simp [borelRationalKRank, hm0, hnot5]

example :
    let _ : TopologicalSpace Bool := ⊥
    Limits.IsZero (RetractiveSpace.zero (TopCat.of Bool)) :=
  RetractiveSpace.isZero_zero _

example (n : ℤ) :
    AlgebraicWhiteheadGroup.map (MulAut.conj (Multiplicative.ofAdd n) :
        Multiplicative ℤ →* Multiplicative ℤ) =
      MonoidHom.id (AlgebraicWhiteheadGroup (Multiplicative ℤ)) :=
  AlgebraicWhiteheadGroup.map_conj_eq_id _

example : borelRationalKRank 2 = 0 ∧ borelRationalKRank 5 = 1 :=
  ⟨borelRationalKRank_of_one_le_le_four (by decide) (by decide),
    borelRationalKRank_four_mul_add_five 0⟩

end PaperLib.AlgebraicTopology.ChromaticHomotopy

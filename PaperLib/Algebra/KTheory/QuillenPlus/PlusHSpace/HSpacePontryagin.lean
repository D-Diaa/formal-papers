/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Homotopy.HSpaces
public import PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.InnerAutomorphism
public import TauCeti.AlgebraicTopology.Singular.CrossProduct
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product

import TauCeti.AlgebraicTopology.Singular.Shuffle

/-!
# Stabilized Block-Sum Homotopy, H-Space Power Maps, and H-Space Pontryagin Products

Building on `PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.InnerAutomorphism`, this module proves
stabilized homotopy-commutativity and homotopy-associativity of block direct sums on Milnor
classifying spaces, refines Mathlib's `HSpace` with homotopy-commutativity and
homotopy-associativity predicates, proves that H-space power maps `[k]` act as `a ↦ a ^ k`
(`k • a` additively on `π_{n+2}`), and constructs the graded-commutative, associative, unital
H-space Pontryagin product `hSpacePontryaginMul`:

* **Stabilized Block-Sum Homotopy**: Deduces homotopy-commutativity and homotopy-associativity of
  `stabilizedBlockDiagHom` on Milnor classifying spaces from Whitehead conjugation and the
  inner-automorphism homotopy lemma.
* **Homotopy-Commutative H-Spaces and Power Maps**: Refines Mathlib's `HSpace` with
  `IsHomotopyCommHSpace` and `IsHomotopyAssocHSpace`, proves `μ_*(a × b) = a * b` and
  Eckmann–Hilton commutativity on `π_N(X, e)`, and shows H-space power maps `[k]` act as
  `a ↦ a ^ k` (`k • a` additively on `π_{n+2}`).
* **H-Space Pontryagin Product**: Proves the left and right unit laws of the singular homology
  cross product and establishes unitality, graded commutativity, and associativity of
  `hSpacePontryaginMul`.

## Main definitions

* `IsHomotopyCommHSpace`, `IsHomotopyAssocHSpace`, `hSpacePowerMap`, `hSpacePontryaginProduct`,
  `hSpacePontryaginMul`

## Main results

* `stabilizedBlockDiagHom_classifyingSpaceMap_homotopic_comm`,
  `stabilizedBlockDiagHom_self_classifyingSpaceMap_homotopic_comm`,
  `stabilizedBlockDiagHom_classifyingSpaceMap_homotopic_assoc`
* `hSpace_map_mul_prod`, `hSpace_mul_comm_homotopyGroup`, `hSpace_map_powerMap`,
  `hSpace_map_powerMap_additive`, `singularHomologyCross_zero_left`,
  `singularHomologyCross_zero_right`, `hSpacePontryaginMul_one_left`,
  `hSpacePontryaginMul_one_right`, `hSpacePontryaginMul_comm`, `hSpacePontryaginMul_assoc`

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Sections 3.B, 3.C.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013, Ch. IV.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicTopology Topology
open TauCeti
open scoped Topology.Homotopy unitInterval TensorProduct Simplicial

namespace PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

section StabilizedHomotopyAndHSpace

universe u

/-- **Stabilized Homotopy-Commutativity of `blockDiagHom`** on classifying spaces. -/
theorem stabilizedBlockDiagHom_classifyingSpaceMap_homotopic_comm (N M : ℕ) (R : Type u)
    [Ring R] :
    (stabilizedBlockDiagHom N M R).classifyingSpaceMap.Homotopic
      (((elementaryStabilize R (Nat.le_add_right (N + M) (N + M))).comp
        (((reindexElementaryEquiv R (finCongr (Nat.add_comm M N))).toMonoidHom.comp
          (blockDiagHom M N R)).comp MulEquiv.prodComm.toMonoidHom)).classifyingSpaceMap) :=
  (classifyingSpaceMap_homotopic_of_conj (stabilizedBlockDiagHom N M R) _
    (whiteheadConjElem R (blockSwapGL N M R)) (whitehead_conj_blockDiagHom_swap N M R)).symm

/-- Equal-rank homotopy-commutativity of `B(stabilizedBlockDiagHom N N R)`. -/
theorem stabilizedBlockDiagHom_self_classifyingSpaceMap_homotopic_comm (N : ℕ) (R : Type u)
    [Ring R] :
    (stabilizedBlockDiagHom N N R).classifyingSpaceMap.Homotopic
      (((stabilizedBlockDiagHom N N R).classifyingSpaceMap).comp
        (MulEquiv.prodComm (M := TauCeti.elementarySubgroup (Fin N) R)
          (N := TauCeti.elementarySubgroup (Fin N) R)).toMonoidHom.classifyingSpaceMap) := by
  rw [← MonoidHom.classifyingSpaceMap_comp]
  exact (classifyingSpaceMap_homotopic_of_conj (stabilizedBlockDiagHom N N R) _
    (whiteheadConjElem R (blockSwapGL N N R)) (whitehead_conj_blockDiagHom_swap_self N R)).symm

/-- **Homotopy-Associativity of `blockDiagHom`** after stabilization to `2(N + M + K)`. -/
theorem stabilizedBlockDiagHom_classifyingSpaceMap_homotopic_assoc (N M K : ℕ) (R : Type u)
    [Ring R] :
    let lhs := (elementaryStabilize R (Nat.le_add_right (N + (M + K)) (N + (M + K)))).comp
      ((reindexElementaryEquiv R (finCongr (Nat.add_assoc N M K))).toMonoidHom.comp
        ((blockDiagHom (N + M) K R).comp ((blockDiagHom N M R).prodMap (MonoidHom.id _))))
    let rhs := (elementaryStabilize R (Nat.le_add_right (N + (M + K)) (N + (M + K)))).comp
      (((blockDiagHom N (M + K) R).comp ((MonoidHom.id _).prodMap (blockDiagHom M K R))).comp
        MulEquiv.prodAssoc.toMonoidHom)
    lhs.classifyingSpaceMap.Homotopic rhs.classifyingSpaceMap := by
  intro lhs rhs
  have heq : lhs = rhs := by
    ext ⟨⟨a, b⟩, c⟩ : 1
    exact congrArg (elementaryStabilize R (Nat.le_add_right _ _)) (blockDiagHom_assoc N M K R a b c)
  rw [heq]

/-- Homotopy-commutativity predicate on a Mathlib `HSpace`. -/
class IsHomotopyCommHSpace (X : Type u) [TopologicalSpace X] [HSpace X] : Prop where
  /-- `μ ∘ swap ≃ μ`. -/
  homotopy_comm :
    (HSpace.hmul.comp (ContinuousMap.snd.prodMk ContinuousMap.fst) : C(X × X, X)).Homotopic
      HSpace.hmul

/-- Homotopy-associativity predicate on a Mathlib `HSpace`. -/
class IsHomotopyAssocHSpace (X : Type u) [TopologicalSpace X] [HSpace X] : Prop where
  /-- `μ ∘ (μ × id) ≃ μ ∘ (id × μ) ∘ assoc`. -/
  homotopy_assoc :
    (HSpace.hmul.comp ((HSpace.hmul.comp ContinuousMap.fst).prodMk ContinuousMap.snd) :
      C((X × X) × X, X)).Homotopic
      (HSpace.hmul.comp ((ContinuousMap.fst.comp ContinuousMap.fst).prodMk
        (HSpace.hmul.comp ((ContinuousMap.snd.comp ContinuousMap.fst).prodMk ContinuousMap.snd))))

/-- Every commutative topological group is a homotopy-commutative H-space. -/
theorem isHomotopyCommHSpace_of_commGroup (G : Type u) [TopologicalSpace G] [CommGroup G]
    [IsTopologicalGroup G] : IsHomotopyCommHSpace G :=
  ⟨by rw [show (HSpace.hmul.comp (ContinuousMap.snd.prodMk ContinuousMap.fst) : C(G × G, G)) =
        HSpace.hmul from by ext ⟨x, y⟩; exact mul_comm y x]⟩

/-- Every commutative topological additive group is a homotopy-commutative H-space. -/
theorem isHomotopyCommHSpace_of_addCommGroup (G : Type u) [TopologicalSpace G] [AddCommGroup G]
    [IsTopologicalAddGroup G] : IsHomotopyCommHSpace G :=
  ⟨by rw [show (HSpace.hmul.comp (ContinuousMap.snd.prodMk ContinuousMap.fst) : C(G × G, G)) =
        HSpace.hmul from by ext ⟨x, y⟩; exact add_comm y x]⟩

/-- Every topological group is a homotopy-associative H-space. -/
theorem isHomotopyAssocHSpace_of_group (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : IsHomotopyAssocHSpace G :=
  ⟨by rw [show (HSpace.hmul.comp ((HSpace.hmul.comp ContinuousMap.fst).prodMk ContinuousMap.snd) :
        C((G × G) × G, G)) = HSpace.hmul.comp ((ContinuousMap.fst.comp ContinuousMap.fst).prodMk
        (HSpace.hmul.comp ((ContinuousMap.snd.comp ContinuousMap.fst).prodMk ContinuousMap.snd)))
      from by ext ⟨⟨x, y⟩, z⟩; exact mul_assoc x y z]⟩

/-- Every topological additive group is a homotopy-associative H-space. -/
theorem isHomotopyAssocHSpace_of_addGroup (G : Type u) [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] : IsHomotopyAssocHSpace G :=
  ⟨by rw [show (HSpace.hmul.comp ((HSpace.hmul.comp ContinuousMap.fst).prodMk ContinuousMap.snd) :
        C((G × G) × G, G)) = HSpace.hmul.comp ((ContinuousMap.fst.comp ContinuousMap.fst).prodMk
        (HSpace.hmul.comp ((ContinuousMap.snd.comp ContinuousMap.fst).prodMk ContinuousMap.snd)))
      from by ext ⟨⟨x, y⟩, z⟩; exact add_assoc x y z]⟩

/-- **H-space multiplication acts as group multiplication on `π_N(X, e)`**: `μ_*(a × b) = a * b`.
-/
theorem hSpace_map_mul_prod {X : Type u} [TopologicalSpace X] [HSpace X]
    {N : Type*} [DecidableEq N] [Nonempty N] (a b : HomotopyGroup N X HSpace.e) :
    HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a b) = a * b := by
  have hright : HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a 1) = a := by
    have hpt : ((ContinuousMap.id X).prodMk (ContinuousMap.const X (HSpace.e : X))) HSpace.e =
        (HSpace.e, HSpace.e) := rfl
    have hp : HomotopyGroup.prod a (1 : HomotopyGroup N X HSpace.e) =
        HomotopyGroup.map ((ContinuousMap.id X).prodMk (ContinuousMap.const X HSpace.e)) hpt a := by
      induction a using Quotient.inductionOn with
      | h p =>
        rw [← HomotopyGroup.mk_const_eq_one, HomotopyGroup.prod_mk, HomotopyGroup.map_mk]
        exact congrArg _ (_root_.GenLoop.ext _ _ fun t ↦ by simp)
    rw [hp, HomotopyGroup.map_comp_apply HSpace.hmul HSpace.hmul_e_e _ hpt]
    exact (congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := N)
      (f := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X HSpace.e)))
      (g := ContinuousMap.id X) (by simp [HSpace.hmul_e_e]) (Set.mem_singleton HSpace.e)
      ⟨HSpace.hmulE⟩) a).trans (HomotopyGroup.map_id_apply a)
  have hleft : HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod 1 b) = b := by
    have hpt : ((ContinuousMap.const X (HSpace.e : X)).prodMk (ContinuousMap.id X)) HSpace.e =
        (HSpace.e, HSpace.e) := rfl
    have hp : HomotopyGroup.prod (1 : HomotopyGroup N X HSpace.e) b =
        HomotopyGroup.map ((ContinuousMap.const X HSpace.e).prodMk (ContinuousMap.id X)) hpt b := by
      induction b using Quotient.inductionOn with
      | h q =>
        rw [← HomotopyGroup.mk_const_eq_one, HomotopyGroup.prod_mk, HomotopyGroup.map_mk]
        exact congrArg _ (_root_.GenLoop.ext _ _ fun t ↦ by simp)
    rw [hp, HomotopyGroup.map_comp_apply HSpace.hmul HSpace.hmul_e_e _ hpt]
    exact (congrFun (HomotopyGroup.map_eq_of_homotopicRel (N := N)
      (f := HSpace.hmul.comp ((ContinuousMap.const X HSpace.e).prodMk (ContinuousMap.id X)))
      (g := ContinuousMap.id X) (by simp [HSpace.hmul_e_e]) (Set.mem_singleton HSpace.e)
      ⟨HSpace.eHmul⟩) b).trans (HomotopyGroup.map_id_apply b)
  calc HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a b)
      = HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod (a * 1) (1 * b)) := by
          rw [mul_one, one_mul]
    _ = HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a 1) *
          HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod 1 b) := by
          rw [HomotopyGroup.prod_mul, HomotopyGroup.map_mul]
    _ = a * b := by rw [hright, hleft]

/-- **Eckmann–Hilton commutativity on `π_N(X, e)`** for every H-space `X`. -/
theorem hSpace_mul_comm_homotopyGroup {X : Type u} [TopologicalSpace X] [HSpace X]
    {N : Type*} [DecidableEq N] [Nonempty N] (a b : HomotopyGroup N X HSpace.e) :
    a * b = b * a := by
  have h1 := hSpace_map_mul_prod a b
  have h2 : HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a b) = b * a := by
    calc HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a b)
        = HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod (1 * a) (b * 1)) := by
            rw [one_mul, mul_one]
      _ = HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod 1 b) *
            HomotopyGroup.map HSpace.hmul HSpace.hmul_e_e (HomotopyGroup.prod a 1) := by
            rw [HomotopyGroup.prod_mul, HomotopyGroup.map_mul]
      _ = b * a := by rw [hSpace_map_mul_prod 1 b, hSpace_map_mul_prod a 1, one_mul, mul_one]
  exact h1.symm.trans h2

/-- The `k`-th **H-space power map** `[k] : X → X`: `[0] = const e`, `[k+1](x) = [k](x) ⋀ x`. -/
def hSpacePowerMap (X : Type u) [TopologicalSpace X] [HSpace X] (k : ℕ) : C(X, X) :=
  match k with
  | 0 => ContinuousMap.const X HSpace.e
  | k + 1 => HSpace.hmul.comp ((hSpacePowerMap X k).prodMk (ContinuousMap.id X))

/-- Every power map `[k]` preserves `HSpace.e`. -/
@[simp]
theorem hSpacePowerMap_basepoint (X : Type u) [TopologicalSpace X] [HSpace X] (k : ℕ) :
    hSpacePowerMap X k HSpace.e = HSpace.e := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change HSpace.hmul (hSpacePowerMap X k HSpace.e, HSpace.e) = HSpace.e
      rw [ih, HSpace.hmul_e_e]

/-- **Power maps act as `a ↦ a ^ k` on `π_N(X, e)`** for every H-space `X` and nonempty `N`. -/
theorem hSpace_map_powerMap {X : Type u} [TopologicalSpace X] [HSpace X]
    {N : Type*} [DecidableEq N] [Nonempty N] (k : ℕ) (a : HomotopyGroup N X HSpace.e) :
    HomotopyGroup.map (hSpacePowerMap X k) (hSpacePowerMap_basepoint X k) a = a ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact HomotopyGroup.map_continuousMap_const_apply_eq_one HSpace.e rfl a
  | succ k ih =>
      have hpt : ((hSpacePowerMap X k).prodMk (ContinuousMap.id X)) HSpace.e =
          (HSpace.e, HSpace.e) := Prod.ext (hSpacePowerMap_basepoint X k) rfl
      have hp : HomotopyGroup.map ((hSpacePowerMap X k).prodMk (ContinuousMap.id X)) hpt a =
          HomotopyGroup.prod
            (HomotopyGroup.map (hSpacePowerMap X k) (hSpacePowerMap_basepoint X k) a) a := by
        induction a using Quotient.inductionOn with
        | h q =>
          rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, HomotopyGroup.prod_mk]
          exact congrArg _ (_root_.GenLoop.ext _ _ fun t ↦ by simp)
      change HomotopyGroup.map (HSpace.hmul.comp ((hSpacePowerMap X k).prodMk (ContinuousMap.id X)))
          _ a = a ^ (k + 1)
      rw [← HomotopyGroup.map_comp_apply HSpace.hmul HSpace.hmul_e_e _ hpt, hp,
        hSpace_map_mul_prod, ih, pow_succ]

/-- **Additive form on `π_{n+2}(X, e)`**: `[k]` acts as `a ↦ k • a` on
`Additive (π_{n+2}(X, e))`. -/
theorem hSpace_map_powerMap_additive {X : Type u} [TopologicalSpace X] [HSpace X]
    (n k : ℕ) (a : Additive (π_ (n + 2) X HSpace.e)) :
    (HomotopyGroup.mapHom (N := Fin (n + 2)) (hSpacePowerMap X k)
      (hSpacePowerMap_basepoint X k)).toAdditive a = k • a := by
  change Additive.ofMul
      (HomotopyGroup.map (hSpacePowerMap X k) (hSpacePowerMap_basepoint X k) a.toMul) = k • a
  rw [hSpace_map_powerMap k a.toMul]; rfl

/-- Left-unit law of the singular homology cross product: `[x₀] × a = (y ↦ (x₀, y))_* a`. -/
theorem singularHomologyCross_zero_left {X Y : TopCat.{u}} (x₀ : X)
    (k : Type u) [CommRing k] (q : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj Y) :
    ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)
      (TopCat.singularHomologyCross X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
        0 q q (zero_add q)
        (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) x₀ (1 : k) ⊗ₜ a)) =
    ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
      (lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const Y x₀)) (𝟙 Y)) a := by
  let U : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)
  let P : TopCat.{u} := TopCat.of PUnit.{u + 1}
  let p₀ : (TopCat.toSSet.obj P) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm PUnit.unit
  let incl : Y ⟶ P ⊗ Y :=
    lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const Y PUnit.unit)) (𝟙 Y)
  let cx : P ⟶ X := ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const PUnit x₀)
  have hP : ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y)
      (TopCat.singularHomologyCross P Y U U 0 q q (zero_add q)
        (TauCeti.singularHomology₀Section U PUnit.unit (1 : k) ⊗ₜ a)) =
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map incl a := by
    have hiso : incl ≫ snd P Y = 𝟙 Y ∧ snd P Y ≫ incl = 𝟙 (P ⊗ Y) :=
      ⟨lift_snd _ _, CartesianMonoidalCategory.hom_ext _ _
        (by ext ⟨⟨⟩, y⟩) (by simp [incl])⟩
    apply Function.LeftInverse.injective (g := ((singularHomologyFunctor (ModuleCat.{u} k) q).obj
      U).map incl) (fun z ↦ by
        rw [← CategoryTheory.comp_apply, ← Functor.map_comp, hiso.2,
          CategoryTheory.Functor.map_id, CategoryTheory.id_apply])
    conv_rhs => rw [← CategoryTheory.comp_apply, ← Functor.map_comp, hiso.1,
      CategoryTheory.Functor.map_id, CategoryTheory.id_apply]
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi (((TopCat.toSSet.obj Y).chainComplex U).homologyπ q)) a
    let z₀ : ((TopCat.toSSet.obj P).chainComplex U).cycles 0 :=
      (((TopCat.toSSet.obj P).chainComplex U).liftCycles
        ((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀) 0 (by simp) (by simp)) (1 : k)
    have hz₀_i : ((TopCat.toSSet.obj P).chainComplex U).iCycles 0 z₀ =
        ((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀) (1 : k) := by
      change ((((TopCat.toSSet.obj P).chainComplex U).liftCycles
        ((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀) 0 (by simp) (by simp)) ≫
        ((TopCat.toSSet.obj P).chainComplex U).iCycles 0) (1 : k) = _
      rw [HomologicalComplex.liftCycles_i]
    have hz₀_pi : ((TopCat.toSSet.obj P).chainComplex U).homologyπ 0 z₀ =
        TauCeti.singularHomology₀Section U PUnit.unit (1 : k) := by
      rw [TauCeti.singularHomology₀Section_def, SSet.ιHomology₀_def]; rfl
    have hchain :
        (((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀ ⊗ₘ
            𝟙 (((TopCat.toSSet.obj Y).chainComplex U).X q)) ≫
          HomologicalComplex.ιTensorObj _ _ 0 q q (zero_add q) ≫ (TopCat.shuffle P Y U U).f q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y)) (U ⊗ U : ModuleCat.{u} k)).f q ≫
          (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ U).hom).app
            (TopCat.toSSet.obj Y)).f q) = (λ_ _).hom := by
      apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro r c
      let L : ((TopCat.toSSet.obj Y).chainComplex U).X q ⟶
          ((TopCat.toSSet.obj Y).chainComplex U).X q :=
        (λ_ _).inv ≫ (ModuleCat.ofHom (LinearMap.toSpanSingleton k _ r) ⊗ₘ 𝟙 _) ≫
          ((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀ ⊗ₘ 𝟙 _) ≫
          HomologicalComplex.ιTensorObj _ _ 0 q q (zero_add q) ≫ (TopCat.shuffle P Y U U).f q ≫
          (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y)) (U ⊗ U : ModuleCat.{u} k)).f q ≫
          (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ U).hom).app
            (TopCat.toSSet.obj Y)).f q
      have h1r : LinearMap.toSpanSingleton k (↑U) r (1 : k) = r := by
        change (1 : k) • r = r; exact one_smul k r
      have hLR : L = r • 𝟙 _ := SSet.chainComplex_hom_ext fun y ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro u
        have hLHS : ((TopCat.toSSet.obj Y).ιChainComplex (R := U) y ≫ L) u =
            (((TopCat.toSSet.obj P).ιChainComplex (R := U) p₀ ⊗ₘ
                (TopCat.toSSet.obj Y).ιChainComplex (R := U) y) ≫
              HomologicalComplex.ιTensorObj _ _ 0 q q (zero_add q) ≫
              (TopCat.shuffle P Y U U).f q ≫
              (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y))
                (U ⊗ U : ModuleCat.{u} k)).f q ≫
              (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ U).hom).app
                (TopCat.toSSet.obj Y)).f q) (r ⊗ₜ u) := by
          simp only [L, CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
            ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.id_apply,
            ModuleCat.hom_ofHom, h1r]
        rw [hLHS,
          reassoc_of% (TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_snd U U p₀ y),
          SSet.ιChainComplex_chainComplexFunctor_map_app_f]
        change (TopCat.toSSet.obj Y).ιChainComplex (R := U) y (r • u) =
          r • (TopCat.toSSet.obj Y).ιChainComplex (R := U) y u
        exact map_smul _ r u
      have hc := congrArg (fun φ ↦ φ c) hLR
      simp only [L, CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, CategoryTheory.id_apply,
        ModuleCat.hom_ofHom, h1r, ModuleCat.hom_smul, LinearMap.smul_apply] at hc
      have hlam : (λ_ (((TopCat.toSSet.obj Y).chainComplex U).X q)).hom (r ⊗ₜ c) = r • c :=
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply r c
      exact (by simpa only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
        CategoryTheory.id_apply] using hc : _ = r • c).trans hlam.symm
    have hcyc : (HomologicalComplex.cyclesCross _ _ 0 q q (zero_add q) ≫
        HomologicalComplex.cyclesMap (TopCat.shuffle P Y U U) q ≫
        HomologicalComplex.cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y))
          (U ⊗ U : ModuleCat.{u} k)) q ≫
        HomologicalComplex.cyclesMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
          (λ_ U).hom).app (TopCat.toSSet.obj Y)) q) (z₀ ⊗ₜ z) = z := by
      apply (ModuleCat.mono_iff_injective (((TopCat.toSSet.obj Y).chainComplex U).iCycles q)).1
        inferInstance
      have hcc := HomologicalComplex.cyclesCross_iCycles ((TopCat.toSSet.obj P).chainComplex U)
        ((TopCat.toSSet.obj Y).chainComplex U) 0 q q (zero_add q)
      rw [← CategoryTheory.comp_apply, Category.assoc, Category.assoc, Category.assoc,
        HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc,
        HomologicalComplex.cyclesMap_i_assoc]
      have hmid : HomologicalComplex.cyclesCross ((TopCat.toSSet.obj P).chainComplex U)
            ((TopCat.toSSet.obj Y).chainComplex U) 0 q q (zero_add q) ≫
          HomologicalComplex.iCycles ((TopCat.toSSet.obj P).chainComplex U ⊗
            (TopCat.toSSet.obj Y).chainComplex U) q =
          (((TopCat.toSSet.obj P).chainComplex U).iCycles 0 ⊗ₘ
              ((TopCat.toSSet.obj Y).chainComplex U).iCycles q) ≫
            HomologicalComplex.ιTensorObj _ _ 0 q q (zero_add q) := hcc
      rw [reassoc_of% hmid]
      have happ := congrArg (fun φ ↦ φ ((1 : k) ⊗ₜ
        (((TopCat.toSSet.obj Y).chainComplex U).iCycles q z))) hchain
      simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
        CategoryTheory.id_apply, hz₀_i] at happ ⊢
      simpa [U] using happ
    have hpi :
        (((TopCat.toSSet.obj (P ⊗ Y)).chainComplex (U ⊗ U : ModuleCat.{u} k)).homologyπ q ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y) ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map (snd P Y)) =
        (HomologicalComplex.cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y))
            (U ⊗ U : ModuleCat.{u} k)) q ≫
          HomologicalComplex.cyclesMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
            (λ_ U).hom).app (TopCat.toSSet.obj Y)) q) ≫
          ((TopCat.toSSet.obj Y).chainComplex U).homologyπ q := by
      have hnat : ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y) ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map (snd P Y) =
          ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (U ⊗ U : ModuleCat.{u} k)).map
            (snd P Y) ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app Y :=
        (((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).naturality (snd P Y)).symm
      refine (congrArg ((((TopCat.toSSet.obj (P ⊗ Y)).chainComplex
        (U ⊗ U : ModuleCat.{u} k)).homologyπ q) ≫ ·) hnat).trans ?_
      change (((TopCat.toSSet.obj (P ⊗ Y)).chainComplex
          (U ⊗ U : ModuleCat.{u} k)).homologyπ q ≫
        HomologicalComplex.homologyMap
          (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y)) (U ⊗ U : ModuleCat.{u} k)) q ≫
        HomologicalComplex.homologyMap
          (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (λ_ U).hom).app
            (TopCat.toSSet.obj Y)) q) = _
      rw [HomologicalComplex.homologyπ_naturality_assoc, HomologicalComplex.homologyπ_naturality,
        Category.assoc]
    have hstep := congrArg (fun φ ↦
      (((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map (snd P Y)) (φ (z₀ ⊗ₜ z)))
      (TopCat.homologyπ_tensorHom_singularHomologyCross P Y U U 0 q q (zero_add q))
    have hcomp :
        (HomologicalComplex.cyclesCross ((TopCat.toSSet.obj P).chainComplex U)
            ((TopCat.toSSet.obj Y).chainComplex U) 0 q q (zero_add q) ≫
          HomologicalComplex.cyclesMap (TopCat.shuffle P Y U U) q ≫
          ((TopCat.toSSet.obj (P ⊗ Y)).chainComplex (U ⊗ U : ModuleCat.{u} k)).homologyπ q) ≫
          (((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y) ≫
            ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map (snd P Y)) =
        (HomologicalComplex.cyclesCross ((TopCat.toSSet.obj P).chainComplex U)
            ((TopCat.toSSet.obj Y).chainComplex U) 0 q q (zero_add q) ≫
          HomologicalComplex.cyclesMap (TopCat.shuffle P Y U U) q ≫
          HomologicalComplex.cyclesMap (SSet.chainComplexMap (TopCat.toSSet.map (snd P Y))
            (U ⊗ U : ModuleCat.{u} k)) q ≫
          HomologicalComplex.cyclesMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map
            (λ_ U).hom).app (TopCat.toSSet.obj Y)) q) ≫
          ((TopCat.toSSet.obj Y).chainComplex U).homologyπ q := by
      simp only [Category.assoc, hpi]; rfl
    rw [← hz₀_pi]
    exact hstep.trans ((congrArg (fun φ ↦ φ (z₀ ⊗ₜ z)) hcomp).trans
      (congrArg (((TopCat.toSSet.obj Y).chainComplex U).homologyπ q) hcyc))
  have hnat_sec : ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj U).map cx
      (TauCeti.singularHomology₀Section U PUnit.unit (1 : k)) =
      TauCeti.singularHomology₀Section U x₀ (1 : k) := by
    rw [← CategoryTheory.comp_apply, TauCeti.singularHomology₀Section_naturality]; rfl
  have hcomp_incl : incl ≫ (cx ⊗ₘ 𝟙 Y) =
      lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const Y x₀)) (𝟙 Y) := by
    rw [lift_map, Category.comp_id]; congr 1
  have hnat_l :
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (U ⊗ U : ModuleCat.{u} k)).map
          (cx ⊗ₘ 𝟙 Y) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (X ⊗ Y) =
      ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).app (P ⊗ Y) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U).map (cx ⊗ₘ 𝟙 Y) :=
    ((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ U).hom).naturality (cx ⊗ₘ 𝟙 Y)
  rw [← hnat_sec, ← CategoryTheory.id_apply a, ← CategoryTheory.Functor.map_id
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj U) Y,
    ← ModuleCat.MonoidalCategory.tensorHom_tmul, ← CategoryTheory.comp_apply,
    ← CategoryTheory.comp_apply, TopCat.singularHomologyCross_naturality_assoc, hnat_l,
    CategoryTheory.comp_apply, CategoryTheory.comp_apply, hP,
    ← CategoryTheory.comp_apply, ← Functor.map_comp, hcomp_incl,
    CategoryTheory.Functor.map_id, CategoryTheory.id_apply]

/-- Right-unit law of the singular homology cross product: `a × [y₀] = (x ↦ (x, y₀))_* a`. -/
theorem singularHomologyCross_zero_right {X Y : TopCat.{u}} (y₀ : Y)
    (k : Type u) [CommRing k] (p : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj X) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).map (λ_ (𝟙_ _)).hom).app (X ⊗ Y)
      (TopCat.singularHomologyCross X Y (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
        p 0 p (add_zero p)
        (a ⊗ₜ TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) y₀ (1 : k))) =
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
      (lift (𝟙 X) (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X y₀))) a := by
  have hb := congrArg (fun φ ↦ φ (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
      y₀ (1 : k) ⊗ₜ a))
    (TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding
      (C := ModuleCat.{u} k) Y X 0 p p (zero_add p))
  simp only [zero_mul, pow_zero, one_zsmul, CategoryTheory.comp_apply,
    ModuleCat.MonoidalCategory.braiding_hom_apply] at hb
  have hcomp : lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X y₀)) (𝟙 X) ≫
      (β_ Y X).hom =
      lift (𝟙 X) (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X y₀)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← hb, singularHomologyCross_zero_left y₀ k p a, ← CategoryTheory.comp_apply,
    ← Functor.map_comp, hcomp]

private def hSpaceMulTop (X : Type u) [TopologicalSpace X] [HSpace X] :
    TopCat.of X ⊗ TopCat.of X ⟶ TopCat.of X :=
  ConcreteCategory.ofHom (C := TopCat) HSpace.hmul

/-- **H-space Pontryagin product** `H_p(X; k) ⊗ H_q(X; k) ⟶ H_n(X; k)` for any `[HSpace X]`. -/
def hSpacePontryaginProduct (X : Type u) [TopologicalSpace X] [HSpace X]
    (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj (TopCat.of X) ⊗
        ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj (TopCat.of X) ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj (TopCat.of X) :=
  TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X)
      (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) p q n h ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app
      (TopCat.of X ⊗ TopCat.of X) ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (hSpaceMulTop X)

private lemma hSpacePontryaginProduct_def (X : Type u) [TopologicalSpace X] [HSpace X]
    (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    hSpacePontryaginProduct X k p q n h =
      TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X)
          (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) p q n h ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ (𝟙_ _)).hom).app
          (TopCat.of X ⊗ TopCat.of X) ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (hSpaceMulTop X) :=
  rfl

/-- Bilinear H-space Pontryagin multiplication `H_p(X; k) →ₗ H_q(X; k) →ₗ H_n(X; k)`. -/
def hSpacePontryaginMul (X : Type u) [TopologicalSpace X] [HSpace X]
    (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n) :
    ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj (TopCat.of X) →ₗ[k]
      ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj (TopCat.of X) →ₗ[k]
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).obj (TopCat.of X) :=
  TensorProduct.curry (hSpacePontryaginProduct X k p q n h).hom

/-- Left unit law of `hSpacePontryaginMul`: `[e] · a = a`. -/
theorem hSpacePontryaginMul_one_left {X : Type u} [TopologicalSpace X] [HSpace X]
    (k : Type u) [CommRing k] (q : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj (TopCat.of X)) :
    hSpacePontryaginMul X k 0 q q (zero_add q)
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (HSpace.e : X) (1 : k)) a =
      a := by
  change ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map (hSpaceMulTop X)
      (((singularHomologyFunctor (ModuleCat.{u} k) q).map (λ_ (𝟙_ _)).hom).app
        (TopCat.of X ⊗ TopCat.of X)
        (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X)
          (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) 0 q q (zero_add q)
          (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
            (HSpace.e : X) (1 : k) ⊗ₜ a))) = a
  rw [singularHomologyCross_zero_left (X := TopCat.of X) (Y := TopCat.of X) HSpace.e k q a,
    ← CategoryTheory.comp_apply, ← Functor.map_comp]
  have h := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X HSpace.e))
        (𝟙 (TopCat.of X)) ≫ hSpaceMulTop X)
    (g := 𝟙 (TopCat.of X))
    { toFun := HSpace.eHmul.toHomotopy
      continuous_toFun := HSpace.eHmul.continuous
      map_zero_left := fun x ↦ (HSpace.eHmul.apply_zero x).trans rfl
      map_one_left := fun x ↦ HSpace.eHmul.apply_one x } (𝟙_ (ModuleCat.{u} k)) q
  simp only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at h
  exact congrArg (fun φ ↦ φ a)
    (show ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).map
      (lift (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X HSpace.e))
        (𝟙 (TopCat.of X)) ≫ hSpaceMulTop X) = 𝟙 _ from h)

/-- Right unit law of `hSpacePontryaginMul`: `a · [e] = a`. -/
theorem hSpacePontryaginMul_one_right {X : Type u} [TopologicalSpace X] [HSpace X]
    (k : Type u) [CommRing k] (p : ℕ)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj (TopCat.of X)) :
    hSpacePontryaginMul X k p 0 p (add_zero p) a
      (TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k)) (HSpace.e : X) (1 : k)) =
      a := by
  change ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map (hSpaceMulTop X)
      (((singularHomologyFunctor (ModuleCat.{u} k) p).map (λ_ (𝟙_ _)).hom).app
        (TopCat.of X ⊗ TopCat.of X)
        (TopCat.singularHomologyCross (TopCat.of X) (TopCat.of X)
          (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) p 0 p (add_zero p)
          (a ⊗ₜ TauCeti.singularHomology₀Section (𝟙_ (ModuleCat.{u} k))
            (HSpace.e : X) (1 : k)))) = a
  rw [singularHomologyCross_zero_right (X := TopCat.of X) (Y := TopCat.of X) HSpace.e k p a,
    ← CategoryTheory.comp_apply, ← Functor.map_comp]
  have h := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := lift (𝟙 (TopCat.of X))
        (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X HSpace.e)) ≫
          hSpaceMulTop X)
    (g := 𝟙 (TopCat.of X))
    { toFun := HSpace.hmulE.toHomotopy
      continuous_toFun := HSpace.hmulE.continuous
      map_zero_left := fun x ↦ (HSpace.hmulE.apply_zero x).trans rfl
      map_one_left := fun x ↦ HSpace.hmulE.apply_one x } (𝟙_ (ModuleCat.{u} k)) p
  simp only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at h
  exact congrArg (fun φ ↦ φ a)
    (show ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).map
      (lift (𝟙 (TopCat.of X))
        (ConcreteCategory.ofHom (C := TopCat) (ContinuousMap.const X HSpace.e)) ≫
          hSpaceMulTop X) = 𝟙 _ from h)

/-- **Graded commutativity of `hSpacePontryaginMul`**: `a · b = (-1)^(p * q) • (b · a)`. -/
theorem hSpacePontryaginMul_comm {X : Type u} [TopologicalSpace X] [HSpace X]
    [IsHomotopyCommHSpace X] (k : Type u) [CommRing k] (p q n : ℕ) (h : p + q = n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj (TopCat.of X)) :
    hSpacePontryaginMul X k p q n h a b =
      ((-1 : ℤ) ^ (p * q)) • hSpacePontryaginMul X k q p n (by omega) b a := by
  have hswap :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (hSpaceMulTop X) =
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map
          (β_ (TopCat.of X) (TopCat.of X)).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ _)).map (hSpaceMulTop X) := by
    rw [← Functor.map_comp]
    let Hc := (IsHomotopyCommHSpace.homotopy_comm (X := X)).some
    exact (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := (β_ (TopCat.of X) (TopCat.of X)).hom ≫ hSpaceMulTop X) (g := hSpaceMulTop X)
      { toFun := Hc
        continuous_toFun := Hc.continuous
        map_zero_left := fun p ↦ (Hc.apply_zero p).trans rfl
        map_one_left := fun p ↦ (Hc.apply_one p).trans rfl }
      (𝟙_ (ModuleCat.{u} k)) n).symm
  have hprod : hSpacePontryaginProduct X k p q n h =
      ((-1 : ℤ) ^ (p * q)) •
        ((β_ _ _).hom ≫ hSpacePontryaginProduct X k q p n (by omega)) := by
    rw [hSpacePontryaginProduct_def, hSpacePontryaginProduct_def]
    conv_lhs => rw [hswap]
    rw [TopCat.singularHomologyCross_comp_map_leftUnitor_comp_map_braiding_assoc
        (TopCat.of X) (TopCat.of X) p q n h,
      Preadditive.zsmul_comp, Category.assoc, Category.assoc]
  simpa [hSpacePontryaginMul] using congrArg (fun φ ↦ φ (a ⊗ₜ b)) hprod

/-- **Associativity of `hSpacePontryaginMul`**: `(a · b) · c = a · (b · c)`. -/
theorem hSpacePontryaginMul_assoc {X : Type u} [TopologicalSpace X] [HSpace X]
    [IsHomotopyAssocHSpace X] (k : Type u) [CommRing k]
    (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr) (hn : pq + r = n) (hn' : p + qr = n)
    (a : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj (𝟙_ _)).obj (TopCat.of X))
    (b : ((singularHomologyFunctor (ModuleCat.{u} k) q).obj (𝟙_ _)).obj (TopCat.of X))
    (c : ((singularHomologyFunctor (ModuleCat.{u} k) r).obj (𝟙_ _)).obj (TopCat.of X)) :
    hSpacePontryaginMul X k pq r n hn (hSpacePontryaginMul X k p q pq hpq a b) c =
      hSpacePontryaginMul X k p qr n hn' a (hSpacePontryaginMul X k q r qr hqr b c) := by
  let Y := TopCat.of X
  let μY : Y ⊗ Y ⟶ Y := hSpaceMulTop X
  let U : ModuleCat.{u} k := 𝟙_ (ModuleCat.{u} k)
  let μU : (U ⊗ U : ModuleCat.{u} k) ⟶ U := (λ_ U).hom
  have hU_assoc : (μU ▷ U) ≫ μU = (α_ U U U).hom ≫ (U ◁ μU) ≫ μU := by
    dsimp only [μU, U]
    rw [← Category.assoc, MonoidalCategory.triangle, ← MonoidalCategory.unitors_equal]
  have hY_assoc :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj U).map ((μY ▷ Y) ≫ μY) =
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj U).map
          ((α_ Y Y Y).hom ≫ (Y ◁ μY) ≫ μY) := by
    let Ha := (IsHomotopyAssocHSpace.homotopy_assoc (X := X)).some
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := (μY ▷ Y) ≫ μY) (g := (α_ Y Y Y).hom ≫ (Y ◁ μY) ≫ μY)
      { toFun := Ha
        continuous_toFun := Ha.continuous
        map_zero_left := fun p ↦ (Ha.apply_zero p).trans rfl
        map_one_left := fun p ↦ (Ha.apply_one p).trans rfl } U n
  have hL : hSpacePontryaginProduct X k p q pq hpq ▷
        ((singularHomologyFunctor (ModuleCat.{u} k) r).obj U).obj Y ≫
      TopCat.singularHomologyCross Y Y U U pq r n hn =
      TopCat.singularHomologyCross Y Y U U p q pq hpq ▷
          ((singularHomologyFunctor (ModuleCat.{u} k) r).obj U).obj Y ≫
        TopCat.singularHomologyCross (Y ⊗ Y) Y (U ⊗ U : ModuleCat.{u} k) U pq r n hn ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).map (μU ▷ U)).app ((Y ⊗ Y) ⊗ Y) ≫
            ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (U ⊗ U : ModuleCat.{u} k)).map
              (μY ▷ Y) := by
    have h1 := TopCat.singularHomologyCross_coefficient_naturality
      (Y ⊗ Y) Y μU (𝟙 U) pq r n hn
    have h2 := TopCat.singularHomologyCross_naturality μY (𝟙 Y) U U pq r n hn
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, tensorHom_id] at h1 h2
    rw [hSpacePontryaginProduct_def, comp_whiskerRight, comp_whiskerRight, Category.assoc,
      Category.assoc, h2, reassoc_of% h1]
  have hR : ((singularHomologyFunctor (ModuleCat.{u} k) p).obj U).obj Y ◁
        hSpacePontryaginProduct X k q r qr hqr ≫
      TopCat.singularHomologyCross Y Y U U p qr n hn' =
      ((singularHomologyFunctor (ModuleCat.{u} k) p).obj U).obj Y ◁
          TopCat.singularHomologyCross Y Y U U q r qr hqr ≫
        TopCat.singularHomologyCross Y (Y ⊗ Y) U (U ⊗ U : ModuleCat.{u} k) p qr n hn' ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).map (U ◁ μU)).app (Y ⊗ (Y ⊗ Y)) ≫
            ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (U ⊗ U : ModuleCat.{u} k)).map
              (Y ◁ μY) := by
    have h1 := TopCat.singularHomologyCross_coefficient_naturality
      Y (Y ⊗ Y) (𝟙 U) μU p qr n hn'
    have h2 := TopCat.singularHomologyCross_naturality (𝟙 Y) μY U U p qr n hn'
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom] at h1 h2
    rw [hSpacePontryaginProduct_def, whiskerLeft_comp, whiskerLeft_comp, Category.assoc,
      Category.assoc, h2, reassoc_of% h1]
  have hmul : ∀ {S : ModuleCat.{u} k} {Z : TopCat.{u}} (φ : S ⟶ (U ⊗ U : ModuleCat.{u} k))
      (f : Z ⟶ Y ⊗ Y),
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map φ).app Z ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (U ⊗ U : ModuleCat.{u} k)).map f ≫
            ((singularHomologyFunctor (ModuleCat.{u} k) n).map μU).app (Y ⊗ Y) ≫
              ((singularHomologyFunctor (ModuleCat.{u} k) n).obj U).map μY =
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (φ ≫ μU)).app Z ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).obj U).map (f ≫ μY) := fun φ f ↦ by
    rw [NatTrans.naturality_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
      ← Functor.map_comp]
  have hassoc : hSpacePontryaginProduct X k p q pq hpq ▷
      ((singularHomologyFunctor (ModuleCat.{u} k) r).obj U).obj Y ≫
      hSpacePontryaginProduct X k pq r n hn =
    (α_ _ _ _).hom ≫ ((singularHomologyFunctor (ModuleCat.{u} k) p).obj U).obj Y ◁
      hSpacePontryaginProduct X k q r qr hqr ≫ hSpacePontryaginProduct X k p qr n hn' := by
    rw [hSpacePontryaginProduct_def X k pq r n hn, hSpacePontryaginProduct_def X k p qr n hn',
      reassoc_of% hL, reassoc_of% hR, hmul, hmul, hU_assoc, hY_assoc,
      (singularHomologyFunctor (ModuleCat.{u} k) n).map_comp (α_ U U U).hom, NatTrans.comp_app,
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj U).map_comp (α_ Y Y Y).hom,
      Category.assoc, ← NatTrans.naturality_assoc, TopCat.singularHomologyCross_assoc_assoc]
  have hpt := congrArg (fun f ↦ f ((a ⊗ₜ b) ⊗ₜ c)) hassoc
  simp only [CategoryTheory.comp_apply, ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.associator_hom_apply] at hpt
  exact hpt

end StabilizedHomotopyAndHSpace

end PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

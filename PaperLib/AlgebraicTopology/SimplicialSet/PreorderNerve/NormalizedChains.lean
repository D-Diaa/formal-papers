/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Order.Antisymmetrization
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Preorder Nerves, Normalized Chains, and Simplicial Künneth Sequences

This module develops homological infrastructure for nerves of arbitrary preorders and normalized
simplicial chain complexes over commutative rings and principal ideal domains:

1. Nondegenerate simplices in `nerve P` for an arbitrary preorder `P`, with an explicit
   `[Nontrivial]` witness on the indiscrete preorder on `Fin 2`.
2. Canonical natural product isomorphism `nerve (P × Q) ≅ nerve P ⊗ nerve Q` for preorders.
3. Normalized Eilenberg–Zilber chain homotopy equivalence `N(X; R) ⊗ N(Y; R) ≃ N(X × Y; R)` with
   strictly natural normalized shuffle and Alexander–Whitney maps.
4. Natural split simplicial Künneth short exact sequence over a principal ideal domain `R` in
   every degree `k : ℕ` (including `k = 0`, without `ℕ` subtraction).
5. Relative normalized chain complex of a simplicial pair `P : SSetPair`, its short exact sequence,
   and its natural quasi-isomorphism with `P.chainComplex`.
6. Categorical equivalence `P ≌ Antisymmetrization P (· ≤ ·)`, induced simplicial weak homotopy
   equivalence on nerves, and induced isomorphisms on normalized homology.

## Main declarations

- `PaperLib.Preorder.mem_range_nerve_σ_iff`, `PaperLib.Preorder.mem_nerve_degenerate_iff`,
  `PaperLib.Preorder.mem_nerve_nonDegenerate_iff`, `PaperLib.Preorder.Indiscrete`,
  `PaperLib.Preorder.indiscreteFinTwoSimplex`,
  `PaperLib.Preorder.indiscreteFinTwoSimplex_mem_nonDegenerate`,
  `PaperLib.Preorder.not_injective_indiscreteFinTwoSimplex_obj`.
- `PaperLib.CategoryTheory.nerve.prodIso`, `PaperLib.CategoryTheory.nerve.prodIso_hom_fst`,
  `PaperLib.CategoryTheory.nerve.prodIso_hom_snd`,
  `PaperLib.CategoryTheory.nerve.prodIso_hom_app_fst_obj`,
  `PaperLib.CategoryTheory.nerve.prodIso_hom_app_snd_obj`,
  `PaperLib.CategoryTheory.nerve.prodIso_inv_app_obj`,
  `PaperLib.CategoryTheory.nerve.prodIso_naturality`.
- `PaperLib.SSet.normalizedShuffle`, `PaperLib.SSet.normalizedAlexanderWhitney`,
  `PaperLib.SSet.normalizedEilenbergZilberHomotopyEquiv`,
  `PaperLib.SSet.normalizedShuffle_naturality`,
  `PaperLib.SSet.normalizedAlexanderWhitney_naturality`.
- `PaperLib.SSet.projective_normalizedChainComplex_X`, `PaperLib.SSet.normalizedKunnethToTor`,
  `PaperLib.SSet.normalizedKunnethShortComplex`,
  `PaperLib.SSet.normalizedKunnethShortComplex_shortExact`,
  `PaperLib.SSet.normalizedKunnethShortComplexMap`,
  `PaperLib.SSet.normalizedKunnethShortComplexSplitting`.
- `PaperLib.SSet.mono_normalizedChainComplexMap`, `PaperLib.SSetPair.normalizedChainComplex`,
  `PaperLib.SSetPair.normalizedChainComplexπ`, `PaperLib.SSetPair.normalizedChainComplexMap`,
  `PaperLib.SSetPair.normalizedChainComplexShortComplex`,
  `PaperLib.SSetPair.shortExact_normalizedChainComplexShortComplex`,
  `PaperLib.SSetPair.toNormalizedChainComplex`,
  `PaperLib.SSetPair.quasiIso_toNormalizedChainComplex`,
  `PaperLib.SSetPair.homologyIsoNormalizedHomology`,
  `PaperLib.SSetPair.homologyIsoNormalizedHomology_naturality`.
- `PaperLib.Preorder.antisymmetrizationEquivalence`,
  `PaperLib.Preorder.isWeakHomotopyEquivalence_nerve_antisymmetrization`,
  `PaperLib.Preorder.quasiIso_nerve_antisymmetrization_normalizedChainComplexMap`,
  `PaperLib.Preorder.nerveAntisymmetrizationNormalizedHomologyIso`.

## References

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994
  (`doi:10.1017/cbo9781139644136`).
- P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009
  (`doi:10.1007/978-3-0346-0189-4`, `ISBN 978-3-0346-0188-7`).
- D. G. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics, 1973
  (`doi:10.1007/bfb0067053`).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open scoped Simplicial

universe u

/-! ### 1. Nondegenerate Simplices of the Nerve of a Preorder -/

namespace PaperLib.Preorder

section Nondegenerate

variable {P : Type u} [Preorder P]

/-- An `(n + 1)`-simplex `s` in `nerve P` lies in `Set.range ((nerve P).σ i)` if and only if its
`i`-th and `(i + 1)`-st vertices coincide. -/
lemma mem_range_nerve_σ_iff {n : ℕ} (s : (nerve P) _⦋n + 1⦌) (i : Fin (n + 1)) :
    s ∈ Set.range ((nerve P).σ i) ↔ s.obj i.castSucc = s.obj i.succ := by
  constructor
  · rintro ⟨t, rfl⟩
    exact (nerve.σ_obj i t i.castSucc).trans <|
      (congrArg t.obj (by simp)).trans (nerve.σ_obj i t i.succ).symm
  · intro h
    refine ⟨(nerve P).δ i.castSucc s, ?_⟩
    apply nerve.ext_of_isThin
    funext j
    refine (nerve.σ_obj i ((nerve P).δ i.castSucc s) j).trans
      ((nerve.δ_obj i.castSucc s (i.predAbove j)).trans ?_)
    by_cases h₁ : i.castSucc < j
    · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h₁)
      rw [Fin.predAbove_of_castSucc_lt _ _ h₁, Fin.pred_succ,
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 h₁)]
    · simp only [not_lt] at h₁
      rcases h₁.lt_or_eq with hlt | rfl
      · rw [Fin.predAbove_of_le_castSucc _ _ hlt.le,
          Fin.succAbove_of_castSucc_lt _ _ (by simpa using hlt)]
        simp [Fin.castSucc_castPred]
      · rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self]; exact h.symm

/-- An `n`-simplex `s` in `nerve P` is degenerate if and only if two consecutive vertices agree. -/
lemma mem_nerve_degenerate_iff {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (nerve P).degenerate n ↔ ∃ i : Fin n, s.obj i.castSucc = s.obj i.succ := by
  obtain _ | n := n
  · simp
  · simp only [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion, mem_range_nerve_σ_iff]

/-- An `n`-simplex `s` in `nerve P` is nondegenerate if and only if consecutive vertices differ. -/
lemma mem_nerve_nonDegenerate_iff {n : ℕ} (s : (nerve P) _⦋n⦌) :
    s ∈ (nerve P).nonDegenerate n ↔ ∀ i : Fin n, s.obj i.castSucc ≠ s.obj i.succ := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, mem_nerve_degenerate_iff]
  push Not
  rfl

end Nondegenerate

section IndiscreteWitness

/-- Type wrapper equipping `α` with the indiscrete preorder in which `x ≤ y` for all `x, y`. -/
structure Indiscrete (α : Type u) : Type u where
  /-- The underlying element of `α`. -/
  val : α
deriving DecidableEq

instance instPreorderIndiscrete {α : Type u} : Preorder (Indiscrete α) where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance instNontrivialIndiscrete {α : Type u} [Nontrivial α] : Nontrivial (Indiscrete α) :=
  let ⟨a, b, h⟩ := exists_pair_ne α
  ⟨⟨⟨a⟩, ⟨b⟩, fun heq ↦ h (congrArg Indiscrete.val heq)⟩⟩

/-- The `2`-simplex `(0, 1, 0)` in the nerve of the indiscrete preorder on `Fin 2`. -/
def indiscreteFinTwoSimplex : (nerve (Indiscrete (Fin 2))) _⦋2⦌ :=
  Monotone.functor
    (f := fun i : Fin 3 ↦ Indiscrete.mk (if i = 1 then (1 : Fin 2) else 0))
    (fun _ _ _ ↦ trivial)

/-- The `2`-simplex `(0, 1, 0)` in the indiscrete preorder on `Fin 2` is nondegenerate. -/
theorem indiscreteFinTwoSimplex_mem_nonDegenerate :
    indiscreteFinTwoSimplex ∈ (nerve (Indiscrete (Fin 2))).nonDegenerate 2 := by
  rw [mem_nerve_nonDegenerate_iff]; intro i; fin_cases i <;> decide

/-- The `2`-simplex `(0, 1, 0)` has non-injective vertex map, showing that nondegeneracy in a
preorder nerve is strictly weaker than injectivity. -/
theorem not_injective_indiscreteFinTwoSimplex_obj :
    ¬ Function.Injective indiscreteFinTwoSimplex.obj := by
  intro hinj
  exact absurd (hinj (by decide : indiscreteFinTwoSimplex.obj 0 = indiscreteFinTwoSimplex.obj 2))
    (by decide)

end IndiscreteWitness

end PaperLib.Preorder

/-! ### 2. Product Isomorphism for Nerves of Preorders -/

namespace PaperLib.CategoryTheory.nerve

section ProdIso

variable (P Q : Type u) [Preorder P] [Preorder Q]

/-- Canonical isomorphism `nerve (P × Q) ≅ nerve P ⊗ nerve Q` for preorders `P` and `Q`. -/
def prodIso : nerve (P × Q) ≅ nerve P ⊗ nerve Q where
  hom := CartesianMonoidalCategory.lift
    (nerveMap (CategoryTheory.Prod.fst P Q)) (nerveMap (CategoryTheory.Prod.snd P Q))
  inv := { app := fun _ ↦ ↾fun s ↦ s.1.prod' s.2, naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    ext Δ s
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Prod.ext
      ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]; ext Δ s; rfl
    · rw [Category.assoc, lift_snd, Category.id_comp]; ext Δ s; rfl

@[reassoc (attr := simp)]
lemma prodIso_hom_fst :
    (prodIso P Q).hom ≫ fst (nerve P) (nerve Q) = nerveMap (CategoryTheory.Prod.fst P Q) := by
  dsimp [prodIso]; exact lift_fst _ _

@[reassoc (attr := simp)]
lemma prodIso_hom_snd :
    (prodIso P Q).hom ≫ snd (nerve P) (nerve Q) = nerveMap (CategoryTheory.Prod.snd P Q) := by
  dsimp [prodIso]; exact lift_snd _ _

lemma prodIso_hom_app_fst_obj {n : ℕ} (s : (nerve (P × Q)) _⦋n⦌) (i : Fin (n + 1)) :
    (((prodIso P Q).hom.app (op ⦋n⦌) s).1).obj i = (s.obj i).1 := by rfl

lemma prodIso_hom_app_snd_obj {n : ℕ} (s : (nerve (P × Q)) _⦋n⦌) (i : Fin (n + 1)) :
    (((prodIso P Q).hom.app (op ⦋n⦌) s).2).obj i = (s.obj i).2 := by rfl

lemma prodIso_inv_app_obj {n : ℕ} (st : (nerve P ⊗ nerve Q) _⦋n⦌) (i : Fin (n + 1)) :
    ((prodIso P Q).inv.app (op ⦋n⦌) st).obj i = (st.1.obj i, st.2.obj i) := by rfl

end ProdIso

/-- Naturality of `PaperLib.CategoryTheory.nerve.prodIso` in monotone maps `f : P →o P'` and
`g : Q →o Q'`. -/
@[reassoc]
lemma prodIso_naturality {P P' Q Q' : Type u} [Preorder P] [Preorder P'] [Preorder Q] [Preorder Q']
    (f : P →o P') (g : Q →o Q') :
    nerveMap (f.monotone.functor.prod g.monotone.functor) ≫ (prodIso P' Q').hom =
      (prodIso P Q).hom ≫ (nerveMap f.monotone.functor ⊗ₘ nerveMap g.monotone.functor) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, prodIso_hom_fst, Category.assoc, tensorHom_fst, prodIso_hom_fst_assoc]
    ext Δ s; rfl
  · rw [Category.assoc, prodIso_hom_snd, Category.assoc, tensorHom_snd, prodIso_hom_snd_assoc]
    ext Δ s; rfl

end PaperLib.CategoryTheory.nerve

/-! ### 3. Normalized Eilenberg–Zilber Theorem -/

namespace PaperLib.SSet

open _root_.SSet

noncomputable section NormalizedEilenbergZilber

@[reassoc]
private lemma fromNormalizedChainComplex_PInfty {R : Type u} [CommRing R] (X : SSet.{u})
    (M : ModuleCat.{u} R) :
    X.fromNormalizedChainComplex M ≫ AlgebraicTopology.DoldKan.PInfty =
      X.fromNormalizedChainComplex M := by
  rw [← X.toNormalizedChainComplex_fromNormalizedChainComplex M,
    X.fromNormalizedChainComplex_toNormalizedChainComplex_assoc M]

@[reassoc]
private lemma normalizedChainComplexMap_fromNormalizedChainComplex {R : Type u} [CommRing R]
    {X Y : SSet.{u}} (f : X ⟶ Y) (M : ModuleCat.{u} R) :
    normalizedChainComplexMap f M ≫ Y.fromNormalizedChainComplex M =
      X.fromNormalizedChainComplex M ≫ chainComplexMap f M := by
  rw [normalizedChainComplexMap, Category.assoc, Category.assoc,
    Y.toNormalizedChainComplex_fromNormalizedChainComplex M,
    chainComplexMap_PInfty, fromNormalizedChainComplex_PInfty_assoc]

private def chainComplexLeftUnitorIso (X : SSet.{u}) (R : Type u) [CommRing R] :
    X.chainComplex (ModuleCat.of R R ⊗ ModuleCat.of R R) ≅ X.chainComplex (ModuleCat.of R R) :=
  ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).mapIso (λ_ (ModuleCat.of R R))).app X

@[reassoc]
private lemma chainComplexLeftUnitorIso_hom_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (R : Type u)
    [CommRing R] :
    chainComplexMap f (ModuleCat.of R R ⊗ ModuleCat.of R R) ≫
        (chainComplexLeftUnitorIso Y R).hom =
      (chainComplexLeftUnitorIso X R).hom ≫ chainComplexMap f (ModuleCat.of R R) :=
  ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).map (λ_ (ModuleCat.of R R)).hom).naturality f

@[reassoc]
private lemma chainComplexLeftUnitorIso_inv_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (R : Type u)
    [CommRing R] :
    chainComplexMap f (ModuleCat.of R R) ≫ (chainComplexLeftUnitorIso Y R).inv =
      (chainComplexLeftUnitorIso X R).inv ≫
        chainComplexMap f (ModuleCat.of R R ⊗ ModuleCat.of R R) :=
  ((SSet.chainComplexFunctor.{u} (ModuleCat.{u} R)).map (λ_ (ModuleCat.of R R)).inv).naturality f

/-- The normalized shuffle map `N(X; R) ⊗ N(Y; R) ⟶ N(X × Y; R)`. -/
def normalizedShuffle (X Y : SSet.{u}) (R : Type u) [CommRing R] :
    X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R) ⟶
      (X ⊗ Y).normalizedChainComplex (ModuleCat.of R R) :=
  (X.fromNormalizedChainComplex (ModuleCat.of R R) ⊗ₘ
      Y.fromNormalizedChainComplex (ModuleCat.of R R)) ≫
    SSet.shuffle X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
    (chainComplexLeftUnitorIso (X ⊗ Y) R).hom ≫
    (X ⊗ Y).toNormalizedChainComplex (ModuleCat.of R R)

/-- The normalized Alexander–Whitney map `N(X × Y; R) ⟶ N(X; R) ⊗ N(Y; R)`. -/
def normalizedAlexanderWhitney (X Y : SSet.{u}) (R : Type u) [CommRing R] :
    (X ⊗ Y).normalizedChainComplex (ModuleCat.of R R) ⟶
      X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R) :=
  (X ⊗ Y).fromNormalizedChainComplex (ModuleCat.of R R) ≫
    (chainComplexLeftUnitorIso (X ⊗ Y) R).inv ≫
    SSet.alexanderWhitney X Y (ModuleCat.of R R) (ModuleCat.of R R) ≫
    (X.toNormalizedChainComplex (ModuleCat.of R R) ⊗ₘ
      Y.toNormalizedChainComplex (ModuleCat.of R R))

/-- **Normalized Eilenberg–Zilber theorem.** The normalized shuffle and Alexander–Whitney maps form
a chain homotopy equivalence `N(X; R) ⊗ N(Y; R) ≃ N(X × Y; R)`. -/
def normalizedEilenbergZilberHomotopyEquiv (X Y : SSet.{u}) (R : Type u) [CommRing R] :
    HomotopyEquiv
      (X.normalizedChainComplex (ModuleCat.of R R) ⊗ Y.normalizedChainComplex (ModuleCat.of R R))
      ((X ⊗ Y).normalizedChainComplex (ModuleCat.of R R)) :=
  let eTensor := HomotopyEquiv.mapBifunctor (curriedTensor (ModuleCat.{u} R))
    (ComplexShape.down ℕ)
    (X.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).symm
    (Y.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).symm
  let e := ((eTensor.trans
      (SSet.eilenbergZilberHomotopyEquiv X Y (ModuleCat.of R R) (ModuleCat.of R R)).symm).trans
      (HomotopyEquiv.ofIso (chainComplexLeftUnitorIso (X ⊗ Y) R))).trans
      ((X ⊗ Y).homotopyEquivNormalizedChainComplex (ModuleCat.of R R))
  have hhom : normalizedShuffle X Y R = e.hom := by
    simp only [e, eTensor, HomotopyEquiv.trans_hom, HomotopyEquiv.mapBifunctor_hom,
      HomotopyEquiv.symm_hom, homotopyEquivNormalizedChainComplex_hom,
      homotopyEquivNormalizedChainComplex_inv, eilenbergZilberHomotopyEquiv_inv, normalizedShuffle,
      HomologicalComplex.tensorHom_eq_mapBifunctorMap, Category.assoc]
    rfl
  have hinv : normalizedAlexanderWhitney X Y R = e.inv := by
    simp only [e, eTensor, HomotopyEquiv.trans_inv, HomotopyEquiv.mapBifunctor_inv,
      HomotopyEquiv.symm_inv, homotopyEquivNormalizedChainComplex_hom,
      homotopyEquivNormalizedChainComplex_inv, eilenbergZilberHomotopyEquiv_hom,
      normalizedAlexanderWhitney, HomologicalComplex.tensorHom_eq_mapBifunctorMap]
    rfl
  { hom := normalizedShuffle X Y R
    inv := normalizedAlexanderWhitney X Y R
    homotopyHomInvId := (Homotopy.ofEq (by rw [hhom, hinv])).trans e.homotopyHomInvId
    homotopyInvHomId := (Homotopy.ofEq (by rw [hhom, hinv])).trans e.homotopyInvHomId }

@[simp]
lemma normalizedEilenbergZilberHomotopyEquiv_hom (X Y : SSet.{u}) (R : Type u) [CommRing R] :
    (normalizedEilenbergZilberHomotopyEquiv X Y R).hom = normalizedShuffle X Y R := by rfl

@[simp]
lemma normalizedEilenbergZilberHomotopyEquiv_inv (X Y : SSet.{u}) (R : Type u) [CommRing R] :
    (normalizedEilenbergZilberHomotopyEquiv X Y R).inv = normalizedAlexanderWhitney X Y R := by rfl

/-- Naturality of the normalized shuffle map in both simplicial sets. -/
@[reassoc]
theorem normalizedShuffle_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (R : Type u) [CommRing R] :
    (normalizedChainComplexMap f (ModuleCat.of R R) ⊗ₘ
        normalizedChainComplexMap g (ModuleCat.of R R)) ≫
      normalizedShuffle X' Y' R =
    normalizedShuffle X Y R ≫ normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R) := by
  simp only [normalizedShuffle]
  rw [tensorHom_comp_tensorHom_assoc, normalizedChainComplexMap_fromNormalizedChainComplex,
    normalizedChainComplexMap_fromNormalizedChainComplex, ← tensorHom_comp_tensorHom_assoc,
    SSet.shuffle_naturality_assoc, chainComplexLeftUnitorIso_hom_naturality_assoc,
    ← toNormalizedChainComplex_normalizedChainComplexMap]
  simp only [Category.assoc]

/-- Naturality of the normalized Alexander–Whitney map in both simplicial sets. -/
@[reassoc]
theorem normalizedAlexanderWhitney_naturality {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (R : Type u) [CommRing R] :
    normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R) ≫ normalizedAlexanderWhitney X' Y' R =
      normalizedAlexanderWhitney X Y R ≫
        (normalizedChainComplexMap f (ModuleCat.of R R) ⊗ₘ
          normalizedChainComplexMap g (ModuleCat.of R R)) := by
  simp only [normalizedAlexanderWhitney]
  rw [normalizedChainComplexMap_fromNormalizedChainComplex_assoc,
    chainComplexLeftUnitorIso_inv_naturality_assoc, SSet.alexanderWhitney_naturality_assoc,
    tensorHom_comp_tensorHom, ← toNormalizedChainComplex_normalizedChainComplexMap,
    ← toNormalizedChainComplex_normalizedChainComplexMap, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]

end NormalizedEilenbergZilber

/-! ### 4. Simplicial Künneth Short Exact Sequence over a PID -/

noncomputable section NormalizedKunneth

/-- Each degree `(X.normalizedChainComplex (ModuleCat.of R R)).X n` is projective, being a
coproduct of copies of `ModuleCat.of R R`. -/
scoped instance projective_normalizedChainComplex_X (X : SSet.{u}) (R : Type u) [CommRing R]
    (n : ℕ) :
    Projective ((X.normalizedChainComplex (ModuleCat.of R R)).X n) :=
  Projective.of_isColimit_cofan (c := X.cofanNormalizedChainComplex (ModuleCat.of R R) n)
    (X.isColimitCofanNormalizedChainComplex (ModuleCat.of R R) n)

section KunnethHelpers

variable {R : Type u} [CommRing R]

private lemma epi_homologyKunneth_zero (K L : ChainComplex (ModuleCat.{u} R) ℕ) :
    Epi (HomologicalComplex.homologyKunneth K L 0) := by
  have hι : Epi (ιTensorObj K L 0 0 0 rfl) :=
    ⟨fun _ _ hg ↦ HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ by
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by simp at hpq; omega
      exact hg⟩
  have hcyc : Epi (HomologicalComplex.cyclesCross K L 0 0 0 rfl) := by
    have : Epi (HomologicalComplex.cyclesCross K L 0 0 0 rfl ≫
        (HomologicalComplex.tensorObj K L).iCycles 0) := by
      rw [HomologicalComplex.cyclesCross_iCycles]; exact epi_comp _ _
    have hcomp : Epi ((HomologicalComplex.cyclesCross K L 0 0 0 rfl ≫
        (HomologicalComplex.tensorObj K L).iCycles 0) ≫
          inv ((HomologicalComplex.tensorObj K L).iCycles 0)) := epi_comp _ _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at hcomp
    exact hcomp
  have hcross : Epi (HomologicalComplex.homologyCross K L 0 0 0 rfl) := by
    have : Epi (HomologicalComplex.cyclesCross K L 0 0 0 rfl ≫
        (HomologicalComplex.tensorObj K L).homologyπ 0) := epi_comp _ _
    exact epi_of_epi_fac (HomologicalComplex.homologyπ_tensorHom_homologyCross K L 0 0 0 rfl)
  exact epi_of_epi_fac (HomologicalComplex.ι_homologyKunneth K L 0 0 0 rfl)

private lemma isZero_torShifted_zero (HK HL : GradedObject ℕ (ModuleCat.{u} R)) :
    IsZero (GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
      (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1) HK HL 0) := by
  rw [IsZero.iff_id_eq_zero]
  refine GradedObject.mapBifunctorMapObj_ext _ _ fun p q h ↦ ?_; omega

private def torShiftedSuccIso (HK HL : GradedObject ℕ (ModuleCat.{u} R)) (m : ℕ) :
    GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
        (fun x : ℕ × ℕ ↦ x.1 + x.2) HK HL m ≅
      GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
        (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1) HK HL (m + 1) where
  hom := GradedObject.mapBifunctorMapObjDesc fun p q h ↦
    GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
      (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1) HK HL p q (m + 1) (by omega)
  inv := GradedObject.mapBifunctorMapObjDesc fun p q h ↦
    GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
      (fun x : ℕ × ℕ ↦ x.1 + x.2) HK HL p q m (by omega)
  hom_inv_id := GradedObject.mapBifunctorMapObj_ext _ _ fun p q h ↦ by simp
  inv_hom_id := GradedObject.mapBifunctorMapObj_ext _ _ fun p q h ↦ by simp

@[reassoc]
private lemma torShiftedSuccIso_hom_naturality
    {HK HK' HL HL' : GradedObject ℕ (ModuleCat.{u} R)} (φ : HK ⟶ HK') (ψ : HL ⟶ HL') (m : ℕ) :
    GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{u} R) 1)
        (fun x : ℕ × ℕ ↦ x.1 + x.2) φ ψ m ≫ (torShiftedSuccIso HK' HL' m).hom =
      (torShiftedSuccIso HK HL m).hom ≫
        GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{u} R) 1)
          (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1) φ ψ (m + 1) :=
  GradedObject.mapBifunctorMapObj_ext _ _ fun p q h ↦ by simp [torShiftedSuccIso]

end KunnethHelpers

section KunnethPID

variable (X Y : SSet.{u}) (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The projection map `H_k(N(X × Y; R)) ⟶ ⨁_{p + q + 1 = k} Tor₁(H_p(N(X; R)), H_q(N(Y; R)))`
in the simplicial Künneth short exact sequence over a PID. -/
def normalizedKunnethToTor (k : ℕ) :
    ((X ⊗ Y).normalizedChainComplex (ModuleCat.of R R)).homology k ⟶
      GradedObject.mapBifunctorMapObj (Tor (ModuleCat.{u} R) 1)
        (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1)
        (fun p ↦ (X.normalizedChainComplex (ModuleCat.of R R)).homology p)
        (fun q ↦ (Y.normalizedChainComplex (ModuleCat.of R R)).homology q) k :=
  match k with
  | 0 => 0
  | m + 1 =>
    HomologicalComplex.homologyMap (normalizedAlexanderWhitney X Y R) (m + 1) ≫
      HomologicalComplex.homologyToTor
        (X.normalizedChainComplex (ModuleCat.of R R))
        (Y.normalizedChainComplex (ModuleCat.of R R)) m ≫
      (torShiftedSuccIso
        (fun p ↦ (X.normalizedChainComplex (ModuleCat.of R R)).homology p)
        (fun q ↦ (Y.normalizedChainComplex (ModuleCat.of R R)).homology q) m).hom

@[reassoc]
lemma normalizedKunneth_comp_toTor (k : ℕ) :
    (HomologicalComplex.homologyKunneth
        (X.normalizedChainComplex (ModuleCat.of R R))
        (Y.normalizedChainComplex (ModuleCat.of R R)) k ≫
      HomologicalComplex.homologyMap (normalizedShuffle X Y R) k) ≫
      normalizedKunnethToTor X Y R k = 0 := by
  cases k with
  | zero => simp [normalizedKunnethToTor]
  | succ m =>
    simp only [normalizedKunnethToTor, Category.assoc]
    have hinv : HomologicalComplex.homologyMap (normalizedShuffle X Y R) (m + 1) ≫
        HomologicalComplex.homologyMap (normalizedAlexanderWhitney X Y R) (m + 1) = 𝟙 _ :=
      ((normalizedEilenbergZilberHomotopyEquiv X Y R).toHomologyIso (m + 1)).hom_inv_id
    rw [reassoc_of% hinv, HomologicalComplex.homologyKunneth_comp_homologyToTor_assoc, zero_comp]

/-- The simplicial Künneth short complex
`0 ⟶ ⨁_{p + q = k} H_p(N(X)) ⊗ H_q(N(Y)) ⟶ H_k(N(X × Y)) ⟶ ⨁_{p + q + 1 = k} Tor₁(H_p, H_q) ⟶ 0`
in `ModuleCat.{u} R` for every `k : ℕ`, with vanishing `Tor₁` term at `k = 0`. -/
abbrev normalizedKunnethShortComplex (k : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk
    (HomologicalComplex.homologyKunneth
        (X.normalizedChainComplex (ModuleCat.of R R))
        (Y.normalizedChainComplex (ModuleCat.of R R)) k ≫
      HomologicalComplex.homologyMap (normalizedShuffle X Y R) k)
    (normalizedKunnethToTor X Y R k)
    (normalizedKunneth_comp_toTor X Y R k)

private lemma isIso_normalizedKunnethShortComplex_f_zero :
    IsIso (normalizedKunnethShortComplex X Y R 0).f := by
  have : Mono (HomologicalComplex.homologyKunneth
      (X.normalizedChainComplex (ModuleCat.of R R))
      (Y.normalizedChainComplex (ModuleCat.of R R)) 0) :=
    HomologicalComplex.mono_homologyKunneth _ _ 0
  have : Epi (HomologicalComplex.homologyKunneth
      (X.normalizedChainComplex (ModuleCat.of R R))
      (Y.normalizedChainComplex (ModuleCat.of R R)) 0) :=
    epi_homologyKunneth_zero _ _
  have : IsIso (HomologicalComplex.homologyKunneth
      (X.normalizedChainComplex (ModuleCat.of R R))
      (Y.normalizedChainComplex (ModuleCat.of R R)) 0) := isIso_of_mono_of_epi _
  have : IsIso (HomologicalComplex.homologyMap (normalizedShuffle X Y R) 0) :=
    ((normalizedEilenbergZilberHomotopyEquiv X Y R).toHomologyIso 0).isIso_hom
  exact IsIso.comp_isIso

private def normalizedKunnethShortComplexSuccIso (m : ℕ) :
    HomologicalComplex.homologyKunnethShortComplex
        (X.normalizedChainComplex (ModuleCat.of R R))
        (Y.normalizedChainComplex (ModuleCat.of R R)) m ≅
      normalizedKunnethShortComplex X Y R (m + 1) :=
  ShortComplex.isoMk
    (Iso.refl _)
    ((normalizedEilenbergZilberHomotopyEquiv X Y R).toHomologyIso (m + 1))
    (torShiftedSuccIso
      (fun p ↦ (X.normalizedChainComplex (ModuleCat.of R R)).homology p)
      (fun q ↦ (Y.normalizedChainComplex (ModuleCat.of R R)).homology q) m)
    (by
      dsimp [normalizedKunnethShortComplex, HomotopyEquiv.toHomologyIso]
      rw [Category.id_comp, normalizedEilenbergZilberHomotopyEquiv_hom])
    (by
      dsimp [normalizedKunnethShortComplex, normalizedKunnethToTor, HomotopyEquiv.toHomologyIso]
      rw [normalizedEilenbergZilberHomotopyEquiv_hom]
      have hinv : HomologicalComplex.homologyMap (normalizedShuffle X Y R) (m + 1) ≫
          HomologicalComplex.homologyMap (normalizedAlexanderWhitney X Y R) (m + 1) = 𝟙 _ :=
        ((normalizedEilenbergZilberHomotopyEquiv X Y R).toHomologyIso (m + 1)).hom_inv_id
      rw [reassoc_of% hinv])

/-- Non-canonical splitting of the simplicial Künneth short exact sequence over a PID in every
degree `k : ℕ`. -/
def normalizedKunnethShortComplexSplitting (k : ℕ) :
    (normalizedKunnethShortComplex X Y R k).Splitting :=
  match k with
  | 0 =>
    let ef := @asIso _ _ _ _ (normalizedKunnethShortComplex X Y R 0).f
      (isIso_normalizedKunnethShortComplex_f_zero X Y R)
    { r := ef.inv
      s := 0
      f_r := ef.hom_inv_id
      s_g := (isZero_torShifted_zero _ _).eq_of_src _ _
      id := by
        change ef.inv ≫ ef.hom + (normalizedKunnethShortComplex X Y R 0).g ≫ 0 = 𝟙 _
        rw [ef.inv_hom_id, comp_zero, add_zero] }
  | m + 1 =>
    let sp := HomologicalComplex.homologyKunnethShortComplexSplitting
      (X.normalizedChainComplex (ModuleCat.of R R))
      (Y.normalizedChainComplex (ModuleCat.of R R)) m
    let e := normalizedKunnethShortComplexSuccIso X Y R m
    { r := e.inv.τ₂ ≫ sp.r ≫ e.hom.τ₁
      s := e.inv.τ₃ ≫ sp.s ≫ e.hom.τ₂
      f_r := by
        rw [← ShortComplex.Hom.comm₁₂_assoc e.inv, sp.f_r_assoc]
        exact congrArg ShortComplex.Hom.τ₁ e.inv_hom_id
      s_g := by
        rw [Category.assoc, Category.assoc, e.hom.comm₂₃, sp.s_g_assoc]
        exact congrArg ShortComplex.Hom.τ₃ e.inv_hom_id
      id := by
        calc
          e.inv.τ₂ ≫ sp.r ≫ e.hom.τ₁ ≫ (normalizedKunnethShortComplex X Y R (m + 1)).f +
              (normalizedKunnethShortComplex X Y R (m + 1)).g ≫ e.inv.τ₃ ≫ sp.s ≫ e.hom.τ₂
            = e.inv.τ₂ ≫ sp.r ≫
                (HomologicalComplex.homologyKunnethShortComplex _ _ m).f ≫ e.hom.τ₂ +
              e.inv.τ₂ ≫
                (HomologicalComplex.homologyKunnethShortComplex _ _ m).g ≫ sp.s ≫ e.hom.τ₂ := by
              rw [← e.hom.comm₁₂, ← e.inv.comm₂₃_assoc]
          _ = e.inv.τ₂ ≫
                (sp.r ≫ (HomologicalComplex.homologyKunnethShortComplex _ _ m).f +
                  (HomologicalComplex.homologyKunnethShortComplex _ _ m).g ≫ sp.s) ≫ e.hom.τ₂ := by
              simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
          _ = 𝟙 _ := by
              rw [sp.id, Category.id_comp]; exact congrArg ShortComplex.Hom.τ₂ e.inv_hom_id }

/-- **Simplicial Künneth short exact sequence over a PID.** For any simplicial sets `X, Y`,
principal ideal domain `R`, and degree `k : ℕ`,
`PaperLib.SSet.normalizedKunnethShortComplex X Y R k` is short exact. -/
theorem normalizedKunnethShortComplex_shortExact (k : ℕ) :
    (normalizedKunnethShortComplex X Y R k).ShortExact :=
  (normalizedKunnethShortComplexSplitting X Y R k).shortExact

end KunnethPID

section KunnethMap

variable {X X' Y Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
  (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Naturality morphism between normalized Künneth short complexes induced by `f : X ⟶ X'` and
`g : Y ⟶ Y'`. -/
def normalizedKunnethShortComplexMap (k : ℕ) :
    normalizedKunnethShortComplex X Y R k ⟶ normalizedKunnethShortComplex X' Y' R k where
  τ₁ := GradedObject.Monoidal.tensorHom
    (fun p ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) p)
    (fun q ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) q) k
  τ₂ := HomologicalComplex.homologyMap (normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R)) k
  τ₃ := GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{u} R) 1)
    (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1)
    (fun p ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) p)
    (fun q ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) q) k
  comm₁₂ := by
    dsimp only [normalizedKunnethShortComplex]
    rw [HomologicalComplex.homologyKunneth_naturality_assoc, Category.assoc,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 2
    exact normalizedShuffle_naturality f g R
  comm₂₃ := by
    cases k with
    | zero => exact (isZero_torShifted_zero _ _).eq_of_tgt _ _
    | succ m =>
      dsimp only [normalizedKunnethShortComplex, normalizedKunnethToTor]
      rw [← HomologicalComplex.homologyMap_comp_assoc, normalizedAlexanderWhitney_naturality,
        HomologicalComplex.homologyMap_comp_assoc]
      have htor := HomologicalComplex.homologyToTor_naturality
        (normalizedChainComplexMap f (ModuleCat.of R R))
        (normalizedChainComplexMap g (ModuleCat.of R R)) m
      change HomologicalComplex.homologyMap (normalizedAlexanderWhitney X Y R) (m + 1) ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex.tensorHom (normalizedChainComplexMap f (ModuleCat.of R R))
              (normalizedChainComplexMap g (ModuleCat.of R R))) (m + 1) ≫ _ = _
      rw [reassoc_of% htor, torShiftedSuccIso_hom_naturality]
      simp only [Category.assoc]

@[simp]
lemma normalizedKunnethShortComplexMap_τ₁ (k : ℕ) :
    (normalizedKunnethShortComplexMap f g R k).τ₁ =
      GradedObject.Monoidal.tensorHom
        (fun p ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) p)
        (fun q ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) q)
        k := by rfl

@[simp]
lemma normalizedKunnethShortComplexMap_τ₂ (k : ℕ) :
    (normalizedKunnethShortComplexMap f g R k).τ₂ =
      HomologicalComplex.homologyMap (normalizedChainComplexMap (f ⊗ₘ g) (ModuleCat.of R R)) k := by
  rfl

@[simp]
lemma normalizedKunnethShortComplexMap_τ₃ (k : ℕ) :
    (normalizedKunnethShortComplexMap f g R k).τ₃ =
      GradedObject.mapBifunctorMapMap (Tor (ModuleCat.{u} R) 1)
        (fun x : ℕ × ℕ ↦ x.1 + x.2 + 1)
        (fun p ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap f (ModuleCat.of R R)) p)
        (fun q ↦ HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) q)
        k := by rfl

end KunnethMap

end NormalizedKunneth

/-! ### 5. Relative Normalized Chain Complex and Comparison with `SSetPair` -/

noncomputable section MonoNormalized

/-- For any monomorphism `i : A ⟶ X` of simplicial sets, `(normalizedChainComplexMap i M).f n` is
a split monomorphism, hence a monomorphism. -/
scoped instance mono_normalizedChainComplexMap_f {C : Type*} [Category* C] [Preadditive C]
    [HasCoproducts.{u} C] {A X : SSet.{u}} (i : A ⟶ X) [Mono i] (M : C) (n : ℕ) :
    Mono ((normalizedChainComplexMap i M).f n) := by
  classical
  have hinj : Function.Injective (i.app (op ⦋n⦌)) :=
    (mono_iff_injective (i.app (op ⦋n⦌))).mp inferInstance
  let f : X.nonDegenerate n → (M ⟶ (A.normalizedChainComplex M).X n) := fun y ↦
    if h : ∃ x : A _⦋n⦌, i.app (op ⦋n⦌) x = y.1 then A.ιNormalizedChainComplex h.choose else 0
  let r : (X.normalizedChainComplex M).X n ⟶ (A.normalizedChainComplex M).X n :=
    Cofan.IsColimit.desc (X.isColimitCofanNormalizedChainComplex M n) f
  have hret : (normalizedChainComplexMap i M).f n ≫ r = 𝟙 _ := by
    ext x hx
    rw [ι_normalizedChainComplexMap_f_assoc, Category.comp_id]
    have hix : i.app (op ⦋n⦌) x ∈ X.nonDegenerate n := (nonDegenerate_iff_of_mono i x).2 hx
    have hfac : X.ιNormalizedChainComplex (i.app (op ⦋n⦌) x) ≫ r = f ⟨i.app (op ⦋n⦌) x, hix⟩ :=
      Cofan.IsColimit.fac (X.isColimitCofanNormalizedChainComplex M n) f ⟨i.app (op ⦋n⦌) x, hix⟩
    rw [hfac]
    dsimp only [f]
    split_ifs with h
    · exact congrArg _ (hinj h.choose_spec)
    · exact (h ⟨x, rfl⟩).elim
  exact mono_of_mono_fac hret

/-- A monomorphism `i : A ⟶ X` of simplicial sets induces a monomorphism on normalized chain
complexes. -/
scoped instance mono_normalizedChainComplexMap {C : Type*} [Category* C] [Preadditive C]
    [HasCoproducts.{u} C] {A X : SSet.{u}} (i : A ⟶ X) [Mono i] (M : C) :
    Mono (normalizedChainComplexMap i M) :=
  HomologicalComplex.mono_of_mono_f _ inferInstance

end MonoNormalized

end PaperLib.SSet

namespace PaperLib.SSetPair

noncomputable section RelativeNormalized

section Obj

variable (P : SSetPair.{u}) (R : Type u) [CommRing R]

/-- The relative normalized chain complex of `P : SSetPair.{u}` with coefficients in `R`, defined
as the cokernel of `SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R)`. -/
def normalizedChainComplex : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R))

/-- The canonical projection `N(P.right; R) ⟶ N(P; R)`. -/
def normalizedChainComplexπ :
    P.right.normalizedChainComplex (ModuleCat.of R R) ⟶ normalizedChainComplex P R :=
  cokernel.π (SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R))

instance epi_normalizedChainComplexπ : Epi (normalizedChainComplexπ P R) := coequalizer.π_epi

@[reassoc (attr := simp)]
lemma normalizedChainComplex_condition :
    SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R) ≫ normalizedChainComplexπ P R = 0 :=
  cokernel.condition _

/-- The short complex `N(A; R) ⟶ N(X; R) ⟶ N(X, A; R)` associated to `P = (A ↪ X)`. -/
abbrev normalizedChainComplexShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk
    (SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R))
    (normalizedChainComplexπ P R)
    (normalizedChainComplex_condition P R)

/-- Exactness of `0 ⟶ N(A; R) ⟶ N(X; R) ⟶ N(X, A; R) ⟶ 0`. -/
theorem shortExact_normalizedChainComplexShortComplex :
    (normalizedChainComplexShortComplex P R).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
  mono_f := PaperLib.SSet.mono_normalizedChainComplexMap P.hom (ModuleCat.of R R)
  epi_g := inferInstance

/-- The canonical comparison map
`P.chainComplex (ModuleCat.of R R) ⟶ normalizedChainComplex P R`. -/
def toNormalizedChainComplex :
    P.chainComplex (ModuleCat.of R R) ⟶ normalizedChainComplex P R :=
  Cofork.IsColimit.desc (P.isColimitCokernelCoforkChainComplex (ModuleCat.of R R))
    (P.right.toNormalizedChainComplex (ModuleCat.of R R) ≫ normalizedChainComplexπ P R)
    (by
      rw [zero_comp]
      have hcomm := SSet.toNormalizedChainComplex_normalizedChainComplexMap P.hom (ModuleCat.of R R)
      dsimp only [Functor.id_obj] at hcomm
      rw [← Category.assoc]
      change (SSet.chainComplexMap P.hom (ModuleCat.of R R) ≫
        P.right.toNormalizedChainComplex (ModuleCat.of R R)) ≫ normalizedChainComplexπ P R = 0
      rw [← hcomm, Category.assoc, normalizedChainComplex_condition, comp_zero])

@[reassoc (attr := simp)]
lemma chainComplexπ_toNormalizedChainComplex :
    P.chainComplexπ (ModuleCat.of R R) ≫ toNormalizedChainComplex P R =
      P.right.toNormalizedChainComplex (ModuleCat.of R R) ≫ normalizedChainComplexπ P R :=
  Cofork.IsColimit.π_desc' (P.isColimitCokernelCoforkChainComplex (ModuleCat.of R R)) _ _

/-- The morphism of short exact sequences comparing `P.chainComplexShortComplex` and
`normalizedChainComplexShortComplex`. -/
abbrev toNormalizedChainComplexShortComplexHom :
    P.chainComplexShortComplex (ModuleCat.of R R) ⟶ normalizedChainComplexShortComplex P R where
  τ₁ := P.left.toNormalizedChainComplex (ModuleCat.of R R)
  τ₂ := P.right.toNormalizedChainComplex (ModuleCat.of R R)
  τ₃ := toNormalizedChainComplex P R
  comm₁₂ := SSet.toNormalizedChainComplex_normalizedChainComplexMap P.hom (ModuleCat.of R R)
  comm₂₃ := (chainComplexπ_toNormalizedChainComplex P R).symm

/-- The comparison map `P.chainComplex (ModuleCat.of R R) ⟶ normalizedChainComplex P R` is a
quasi-isomorphism. -/
instance quasiIso_toNormalizedChainComplex : QuasiIso (toNormalizedChainComplex P R) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃
    (toNormalizedChainComplexShortComplexHom P R)
    (P.shortExact_chainComplexShortComplex (ModuleCat.of R R))
    (shortExact_normalizedChainComplexShortComplex P R)
    inferInstance inferInstance

/-- Natural homology isomorphism
`P.homology (ModuleCat.of R R) k ≅ (normalizedChainComplex P R).homology k`. -/
def homologyIsoNormalizedHomology (k : ℕ) :
    P.homology (ModuleCat.of R R) k ≅ (normalizedChainComplex P R).homology k :=
  asIso (HomologicalComplex.homologyMap (toNormalizedChainComplex P R) k)

@[simp]
lemma homologyIsoNormalizedHomology_hom (k : ℕ) :
    (homologyIsoNormalizedHomology P R k).hom =
      HomologicalComplex.homologyMap (toNormalizedChainComplex P R) k := by rfl

end Obj

section Map

variable {P Q : SSetPair.{u}} (f : P ⟶ Q) (R : Type u) [CommRing R]

/-- The morphism of relative normalized chain complexes induced by `f : P ⟶ Q`. -/
def normalizedChainComplexMap :
    normalizedChainComplex P R ⟶ normalizedChainComplex Q R :=
  cokernel.map (SSet.normalizedChainComplexMap P.hom (ModuleCat.of R R))
    (SSet.normalizedChainComplexMap Q.hom (ModuleCat.of R R))
    (SSet.normalizedChainComplexMap f.left (ModuleCat.of R R))
    (SSet.normalizedChainComplexMap f.right (ModuleCat.of R R))
    (by
      let F := SSet.normalizedChainComplexFunctorObj.{u} (ModuleCat.of R R)
      change F.map P.hom ≫ F.map f.right = F.map f.left ≫ F.map Q.hom
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map f.w.symm)

@[reassoc (attr := simp)]
lemma normalizedChainComplexπ_normalizedChainComplexMap :
    normalizedChainComplexπ P R ≫ normalizedChainComplexMap f R =
      SSet.normalizedChainComplexMap f.right (ModuleCat.of R R) ≫ normalizedChainComplexπ Q R :=
  cokernel.π_desc _ _ _

/-- Naturality of `PaperLib.SSetPair.toNormalizedChainComplex` in morphisms of simplicial
pairs. -/
@[reassoc]
lemma toNormalizedChainComplex_naturality :
    SSetPair.chainComplexMap f (ModuleCat.of R R) ≫ toNormalizedChainComplex Q R =
      toNormalizedChainComplex P R ≫ normalizedChainComplexMap f R := by
  refine Cofork.IsColimit.hom_ext (P.isColimitCokernelCoforkChainComplex (ModuleCat.of R R)) ?_
  change P.chainComplexπ (ModuleCat.of R R) ≫
      SSetPair.chainComplexMap f (ModuleCat.of R R) ≫ toNormalizedChainComplex Q R =
    P.chainComplexπ (ModuleCat.of R R) ≫
      toNormalizedChainComplex P R ≫ normalizedChainComplexMap f R
  have hπ : P.chainComplexπ (ModuleCat.of R R) ≫ SSetPair.chainComplexMap f (ModuleCat.of R R) =
      SSet.chainComplexMap f.right (ModuleCat.of R R) ≫ Q.chainComplexπ (ModuleCat.of R R) :=
    (((SSetPair.chainComplexFunctorπ.{u} (ModuleCat.{u} R)).app
      (ModuleCat.of R R)).naturality f).symm
  rw [reassoc_of% hπ, chainComplexπ_toNormalizedChainComplex,
    chainComplexπ_toNormalizedChainComplex_assoc,
    normalizedChainComplexπ_normalizedChainComplexMap,
    SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc]

/-- Naturality of `PaperLib.SSetPair.homologyIsoNormalizedHomology` in morphisms of simplicial
pairs. -/
@[reassoc]
lemma homologyIsoNormalizedHomology_naturality (k : ℕ) :
    SSetPair.homologyMap f (ModuleCat.of R R) k ≫ (homologyIsoNormalizedHomology Q R k).hom =
      (homologyIsoNormalizedHomology P R k).hom ≫
        HomologicalComplex.homologyMap (normalizedChainComplexMap f R) k := by
  simp only [homologyIsoNormalizedHomology_hom, SSetPair.homologyMap,
    ← HomologicalComplex.homologyMap_comp, toNormalizedChainComplex_naturality]

end Map

end RelativeNormalized

end PaperLib.SSetPair

/-! ### 6. Antisymmetrization of Preorders on Nerves -/

namespace PaperLib.Preorder

noncomputable section Antisymmetrization

variable (P : Type u) [Preorder P]

/-- Categorical equivalence between a preorder `P` and its antisymmetrization
`Antisymmetrization P (· ≤ ·)`. -/
def antisymmetrizationEquivalence : P ≌ Antisymmetrization P (· ≤ ·) where
  functor := (toAntisymmetrization_mono (α := P)).functor
  inverse :=
    Monotone.functor (f := ofAntisymmetrization (α := P) (· ≤ ·))
      (fun _ _ h ↦ ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr h)
  unitIso :=
    NatIso.ofComponents
      (fun a ↦
        have h : AntisymmRel (· ≤ ·) a
            (ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) a)) :=
          (toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mp
            (toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·)) _).symm
        { hom := homOfLE h.1, inv := homOfLE h.2 })
      (fun _ ↦ Subsingleton.elim _ _)
  counitIso :=
    NatIso.ofComponents
      (fun q ↦ eqToIso (toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·)) q))
      (fun _ ↦ Subsingleton.elim _ _)

private def antisymmetrizationHomotopyLeft :
    SSet.Homotopy
      (nerveMap (antisymmetrizationEquivalence P).functor ≫
        nerveMap (antisymmetrizationEquivalence P).inverse)
      (𝟙 (nerve P)) := by
  refine SSet.Homotopy.mk'
    { app := fun Δ ↦ ↾fun st ↦
        Monotone.functor
          (f := fun j : Fin (Δ.unop.len + 1) ↦
            if SSet.stdSimplex.asOrderHom st.2 j = 0 then
              ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) (st.1.obj j))
            else st.1.obj j)
          (fun i j hij ↦ by
            have hτ : SSet.stdSimplex.asOrderHom st.2 i ≤ SSet.stdSimplex.asOrderHom st.2 j :=
              (SSet.stdSimplex.asOrderHom st.2).monotone hij
            have hσ : st.1.obj i ≤ st.1.obj j := st.1.monotone hij
            have hle (a : P) :
                ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) a) ≤ a :=
              ((toAntisymmetrization_eq (r := (· ≤ ·)) _ _).mp
                (toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·)) _)).1
            dsimp only
            split_ifs with hi hj hj
            · exact ofAntisymmetrization_le_ofAntisymmetrization_iff.mpr
                (toAntisymmetrization_mono hσ)
            · exact le_trans (hle _) hσ
            · simp only [Fin.le_def, Fin.ext_iff, Fin.val_zero] at hi hj hτ; omega
            · exact hσ)
      naturality := fun _ _ _ ↦ by ext st; rfl } ?_ ?_
  · ext Δ s j
    change (if (0 : Fin 2) = 0 then
        ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) (s.obj j))
      else s.obj j) = _
    simp only [↓reduceIte]
    rfl
  · ext Δ s j
    change (if (1 : Fin 2) = 0 then
        ofAntisymmetrization (· ≤ ·) (toAntisymmetrization (· ≤ ·) (s.obj j))
      else s.obj j) = s.obj j
    simp

private lemma antisymmetrization_inverse_comp_functor :
    nerveMap (antisymmetrizationEquivalence P).inverse ≫
      nerveMap (antisymmetrizationEquivalence P).functor =
      𝟙 (nerve (Antisymmetrization P (· ≤ ·))) := by
  ext Δ s j
  exact toAntisymmetrization_ofAntisymmetrization (r := (· ≤ ·)) (s.obj j)

private def antisymmetrizationHomotopyRight :
    SSet.Homotopy
      (nerveMap (antisymmetrizationEquivalence P).inverse ≫
        nerveMap (antisymmetrizationEquivalence P).functor)
      (𝟙 (nerve (Antisymmetrization P (· ≤ ·)))) :=
  SSet.Homotopy.mk' (fst _ _)
    (by rw [SSet.ι₀_fst, antisymmetrization_inverse_comp_functor])
    (by rw [SSet.ι₁_fst])

/-- The projection from a preorder `P` to its antisymmetrization induces a simplicial weak homotopy
equivalence on nerves. -/
theorem isWeakHomotopyEquivalence_nerve_antisymmetrization :
    SSet.IsWeakHomotopyEquivalence
      (nerveFunctor.map
        (Cat.Hom.ofFunctor (C := Cat.of P) (D := Cat.of (Antisymmetrization P (· ≤ ·)))
          (antisymmetrizationEquivalence P).functor)) :=
  SSet.IsWeakHomotopyEquivalence.of_homotopy
    (nerveMap (antisymmetrizationEquivalence P).functor)
    (antisymmetrizationHomotopyLeft P) (antisymmetrizationHomotopyRight P)

/-- The projection `P → Antisymmetrization P (· ≤ ·)` induces a quasi-isomorphism on normalized
chain complexes. -/
instance quasiIso_nerve_antisymmetrization_normalizedChainComplexMap
    (R : Type u) [CommRing R] :
    QuasiIso (SSet.normalizedChainComplexMap
      (nerveFunctor.map
        (Cat.Hom.ofFunctor (C := Cat.of P) (D := Cat.of (Antisymmetrization P (· ≤ ·)))
          (antisymmetrizationEquivalence P).functor))
      (ModuleCat.of R R)) := by
  let f : nerve P ⟶ nerve (Antisymmetrization P (· ≤ ·)) :=
    nerveMap (antisymmetrizationEquivalence P).functor
  let g : nerve (Antisymmetrization P (· ≤ ·)) ⟶ nerve P :=
    nerveMap (antisymmetrizationEquivalence P).inverse
  let M := ModuleCat.of R R
  change QuasiIso (SSet.normalizedChainComplexMap f M)
  have hf_qi : QuasiIso (SSet.chainComplexMap f M) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap]
    refine ⟨SSet.homologyMap g M k, ?_, ?_⟩
    · change SSet.homologyMap f M k ≫ SSet.homologyMap g M k = _
      rw [← SSet.homologyMap_comp, (antisymmetrizationHomotopyLeft P).congr_homologyMap M k,
        SSet.homologyMap_id]
    · change SSet.homologyMap g M k ≫ SSet.homologyMap f M k = _
      rw [← SSet.homologyMap_comp, antisymmetrization_inverse_comp_functor, SSet.homologyMap_id]
  have hcomp : QuasiIso ((nerve P).toNormalizedChainComplex M ≫
      SSet.normalizedChainComplexMap f M) := by
    rw [SSet.toNormalizedChainComplex_normalizedChainComplexMap]
    infer_instance
  exact quasiIso_of_comp_left ((nerve P).toNormalizedChainComplex M)
    (SSet.normalizedChainComplexMap f M)

/-- The projection `P → Antisymmetrization P (· ≤ ·)` induces an isomorphism on normalized
simplicial homology in every degree `k : ℕ`. -/
def nerveAntisymmetrizationNormalizedHomologyIso (R : Type u) [CommRing R] (k : ℕ) :
    ((nerve P).normalizedChainComplex (ModuleCat.of R R)).homology k ≅
      ((nerve (Antisymmetrization P (· ≤ ·))).normalizedChainComplex (ModuleCat.of R R)).homology
        k :=
  @asIso _ _ _ _
    (HomologicalComplex.homologyMap
      (SSet.normalizedChainComplexMap
        (nerveFunctor.map
          (Cat.Hom.ofFunctor (C := Cat.of P) (D := Cat.of (Antisymmetrization P (· ≤ ·)))
            (antisymmetrizationEquivalence P).functor))
        (ModuleCat.of R R)) k)
    ((quasiIsoAt_iff_isIso_homologyMap _ k).mp
      ((quasiIso_iff _).mp (quasiIso_nerve_antisymmetrization_normalizedChainComplexMap P R) k))

@[simp]
lemma nerveAntisymmetrizationNormalizedHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ) :
    (nerveAntisymmetrizationNormalizedHomologyIso P R k).hom =
      HomologicalComplex.homologyMap
        (SSet.normalizedChainComplexMap
          (nerveFunctor.map
            (Cat.Hom.ofFunctor (C := Cat.of P) (D := Cat.of (Antisymmetrization P (· ≤ ·)))
              (antisymmetrizationEquivalence P).functor))
          (ModuleCat.of R R)) k := by rfl

end Antisymmetrization

end PaperLib.Preorder

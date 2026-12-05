/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.PlanarBinaryTree.OverUnder
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.MvPolynomial.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.HopfAlgebra.Basic

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Noncommutative and Abelianized Pruning Hopf Algebras of Planar Binary Trees

This module constructs the noncommutative and commutative (abelianized) pruning Hopf algebras of
planar binary trees over an arbitrary commutative (semi)ring `R`:

* `BinaryTree.UnderPruningHopf R`: the free associative `R`-algebra on `NonLeafTree` with
  under-pruning coproduct `Δ(t) = ∑_{u \ v = t} u ⊗ v` and counit `ε(t) = δ_{t, nil}`.
* `BinaryTree.OverPruningHopf R`: the dual-side noncommutative pruning Hopf algebra with
  over-pruning coproduct `Δ(t) = ∑_{u / v = t} u ⊗ v`.
* `BinaryTree.CommUnderPruningHopf R` and `BinaryTree.CommOverPruningHopf R`: the abelianized
  (commutative polynomial) pruning Hopf algebras on `NonLeafTree`, together with canonical
  surjective bialgebra/Hopf algebra homomorphisms `UnderPruningHopf.abelianize` and
  `OverPruningHopf.abelianize`.
* Recursive coproduct formulas on `l △ r`, unital infinitesimal cocycle laws on generators,
  non-commutativity and non-cocommutativity witnesses on `[Nontrivial R]`, and character
  convolution-group evaluation and abelianization isomorphism lemmas via `WithConv (H →ₐ[R] A)`.

## Main declarations

* `BinaryTree.UnderPruningHopf`, `BinaryTree.OverPruningHopf`,
  `BinaryTree.CommUnderPruningHopf`, `BinaryTree.CommOverPruningHopf`
* `BinaryTree.UnderPruningHopf.abelianize`, `BinaryTree.OverPruningHopf.abelianize`
* `BinaryTree.UnderPruningHopf.characterEquivComm`, `BinaryTree.OverPruningHopf.characterEquivComm`
-/

public section

noncomputable section

open scoped BinaryTree TensorProduct

namespace BinaryTree

/-! ### Private generic bialgebra, antipode, and character machinery -/

private structure DecompSpec where
  decomp : BinaryTree Unit → List (BinaryTree Unit × BinaryTree Unit)
  decomp_nil : decomp .nil = [(.nil, .nil)]
  mem_nil_self : ∀ t, (.nil, t) ∈ decomp t
  mem_self_nil : ∀ t, (t, .nil) ∈ decomp t
  nodup : ∀ t, (decomp t).Nodup
  eq_of_fst_nil : ∀ {t p}, p ∈ decomp t → p.1 = .nil → p = (.nil, t)
  eq_of_snd_nil : ∀ {t p}, p ∈ decomp t → p.2 = .nil → p = (t, .nil)
  coassoc : ∀ t,
    ((decomp t).flatMap fun p ↦ (decomp p.1).map fun q ↦ (q.1, q.2, p.2)).Perm
      ((decomp t).flatMap fun p ↦ (decomp p.2).map fun q ↦ (p.1, q.1, q.2))
  erase_fst_lt : ∀ {t p}, p ∈ (decomp t).erase (t, .nil) → p.1.numNodes < t.numNodes

private def underSpec : DecompSpec where
  decomp := underDecomp; decomp_nil := underDecomp_nil
  mem_nil_self := nil_self_mem_underDecomp; mem_self_nil := self_nil_mem_underDecomp
  nodup := nodup_underDecomp; coassoc := underDecomp_coassoc_perm
  erase_fst_lt := underDecomp_erase_self_nil_fst_numNodes_lt
  eq_of_fst_nil := fun hp h1 ↦ Prod.ext h1 (by simpa [h1] using mem_underDecomp_iff.mp hp)
  eq_of_snd_nil := fun hp h2 ↦ Prod.ext (by simpa [h2] using mem_underDecomp_iff.mp hp) h2

private def overSpec : DecompSpec where
  decomp := overDecomp; decomp_nil := overDecomp_nil
  mem_nil_self := nil_self_mem_overDecomp; mem_self_nil := self_nil_mem_overDecomp
  nodup := nodup_overDecomp; coassoc := overDecomp_coassoc_perm
  erase_fst_lt := overDecomp_erase_self_nil_fst_numNodes_lt
  eq_of_fst_nil := fun hp h1 ↦ Prod.ext h1 (by simpa [h1] using mem_overDecomp_iff.mp hp)
  eq_of_snd_nil := fun hp h2 ↦ Prod.ext (by simpa [h2] using mem_overDecomp_iff.mp hp) h2

private lemma list_sum_eq_single_of_perm {M : Type*} [AddCommMonoid M] {α : Type*} [DecidableEq α]
    {l : List α} {a : α} (ha : a ∈ l) (f : α → M) (hf : ∀ x ∈ l.erase a, f x = 0) :
    (l.map f).sum = f a := by
  rw [((List.perm_cons_erase ha).map f).sum_eq, List.map_cons, List.sum_cons,
    List.sum_eq_zero fun y hy ↦ by rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact hf x hx,
    add_zero]

private lemma list_map_sum_flatMap {M : Type*} [AddCommMonoid M] {α β : Type*}
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [List.map_append, List.sum_append, ih]

private lemma map_list_sum {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N] (φ : F) (l : List M) :
    φ l.sum = (l.map φ).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma list_sum_tmul {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (l : List M) (n : N) :
    l.sum ⊗ₜ[R] n = (l.map fun m ↦ m ⊗ₜ[R] n).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [TensorProduct.add_tmul, ih]

private lemma tmul_list_sum {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (m : M) (l : List N) :
    m ⊗ₜ[R] l.sum = (l.map fun n ↦ m ⊗ₜ[R] n).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [TensorProduct.tmul_add, ih]

private lemma list_attach_map_eq {α β : Type*} (l : List α) (f : α → β) :
    (l.attach.map fun x ↦ f x.1) = l.map f := by
  induction l with | nil => rfl | cons _ _ _ => simp [List.attach_cons]

private lemma comulMap_gen_of_spec {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1)
    (comul : A →ₐ[R] A ⊗[R] A)
    (hcomul_ne : ∀ {t : BinaryTree Unit}, t ≠ .nil →
      comul (gen t) = ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (t : BinaryTree Unit) :
    comul (gen t) = ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum := by
  by_cases ht : t = .nil
  · subst ht; simp [S.decomp_nil, hgen_nil, Algebra.TensorProduct.one_def]
  · exact hcomul_ne ht

private lemma counitMap_gen_of_spec {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1) (counit : A →ₐ[R] R)
    (hcounit_ne : ∀ {t : BinaryTree Unit}, t ≠ .nil → counit (gen t) = 0) (t : BinaryTree Unit) :
    counit (gen t) = if t = .nil then 1 else 0 := by
  by_cases ht : t = .nil
  · subst ht; simp [hgen_nil]
  · simp [ht, hcounit_ne ht]

private lemma coassoc_of_spec {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (comul : A →ₐ[R] A ⊗[R] A)
    (hcomul : ∀ t, comul (gen t) = ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (hext : ∀ {f g : A →ₐ[R] A ⊗[R] (A ⊗[R] A)},
      (∀ t : NonLeafTree, f (gen t.1) = g (gen t.1)) → f = g) :
    (Algebra.TensorProduct.assoc R R R A A A).toAlgHom.comp
        ((Algebra.TensorProduct.map comul (.id R A)).comp comul) =
      (Algebra.TensorProduct.map (.id R A) comul).comp comul := by
  apply hext; intro t
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hcomul, map_list_sum, List.map_map,
    Function.comp_def, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  have hL :
      (((S.decomp t.1).map fun p ↦ (Algebra.TensorProduct.assoc R R R A A A)
          (((S.decomp p.1).map fun q ↦ gen q.1 ⊗ₜ[R] gen q.2).sum ⊗ₜ[R] gen p.2)).sum) =
        (((S.decomp t.1).flatMap fun p ↦ (S.decomp p.1).map fun q ↦ (q.1, q.2, p.2)).map
          fun r ↦ gen r.1 ⊗ₜ[R] (gen r.2.1 ⊗ₜ[R] gen r.2.2)).sum := by
    rw [list_map_sum_flatMap]; congr 1; apply List.map_congr_left; intro p _
    rw [list_sum_tmul, map_list_sum, List.map_map, List.map_map, List.map_map]; rfl
  have hR :
      (((S.decomp t.1).map fun p ↦
          gen p.1 ⊗ₜ[R] ((S.decomp p.2).map fun q ↦ gen q.1 ⊗ₜ[R] gen q.2).sum).sum) =
        (((S.decomp t.1).flatMap fun p ↦ (S.decomp p.2).map fun q ↦ (p.1, q.1, q.2)).map
          fun r ↦ gen r.1 ⊗ₜ[R] (gen r.2.1 ⊗ₜ[R] gen r.2.2)).sum := by
    rw [list_map_sum_flatMap]; congr 1; apply List.map_congr_left; intro p _
    rw [tmul_list_sum, List.map_map, List.map_map]; rfl
  rw [hL, hR]; exact ((S.coassoc t.1).map _).sum_eq

private lemma rTensor_counit_of_spec {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (comul : A →ₐ[R] A ⊗[R] A)
    (hcomul : ∀ t, comul (gen t) = ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (counit : A →ₐ[R] R) (hcounit : ∀ t, counit (gen t) = if t = .nil then 1 else 0)
    (hext : ∀ {f g : A →ₐ[R] R ⊗[R] A},
      (∀ t : NonLeafTree, f (gen t.1) = g (gen t.1)) → f = g) :
    (Algebra.TensorProduct.map counit (.id R A)).comp comul =
      (Algebra.TensorProduct.lid R A).symm := by
  apply hext; intro t
  simp only [AlgHom.comp_apply, hcomul, map_list_sum, List.map_map, Function.comp_def,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcounit]
  rw [list_sum_eq_single_of_perm (S.mem_nil_self t.1)]
  · simp
  · intro p hp; obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff (S.nodup t.1)).mp hp
    simp [show p.1 ≠ .nil from fun h ↦ hne (S.eq_of_fst_nil hmem h)]

private lemma lTensor_counit_of_spec {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (comul : A →ₐ[R] A ⊗[R] A)
    (hcomul : ∀ t, comul (gen t) = ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (counit : A →ₐ[R] R) (hcounit : ∀ t, counit (gen t) = if t = .nil then 1 else 0)
    (hext : ∀ {f g : A →ₐ[R] A ⊗[R] R},
      (∀ t : NonLeafTree, f (gen t.1) = g (gen t.1)) → f = g) :
    (Algebra.TensorProduct.map (.id R A) counit).comp comul =
      (Algebra.TensorProduct.rid R R A).symm := by
  apply hext; intro t
  simp only [AlgHom.comp_apply, hcomul, map_list_sum, List.map_map, Function.comp_def,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcounit]
  rw [list_sum_eq_single_of_perm (S.mem_self_nil t.1)]
  · simp
  · intro p hp; obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff (S.nodup t.1)).mp hp
    simp [show p.2 ≠ .nil from fun h ↦ hne (S.eq_of_snd_nil hmem h)]

private def antipodeGenAux {A : Type*} [Ring A] (S : DecompSpec)
    (gen : BinaryTree Unit → A) (t : BinaryTree Unit) : A :=
  if _ : t = .nil then 1
  else
    -(((S.decomp t).erase (t, .nil)).attach.map fun p ↦
        antipodeGenAux S gen p.1.1 * gen p.1.2).sum
termination_by t.numNodes
decreasing_by exact S.erase_fst_lt p.2

private lemma antipodeGenAux_nil {A : Type*} [Ring A] (S : DecompSpec)
    (gen : BinaryTree Unit → A) : antipodeGenAux S gen .nil = 1 := by
  rw [antipodeGenAux]; simp

private lemma antipodeGenAux_of_ne_nil {A : Type*} [Ring A] (S : DecompSpec)
    (gen : BinaryTree Unit → A) {t : BinaryTree Unit} (ht : t ≠ .nil) :
    antipodeGenAux S gen t =
      -(((S.decomp t).erase (t, .nil)).map fun p ↦ antipodeGenAux S gen p.1 * gen p.2).sum := by
  rw [antipodeGenAux]; simp only [ht, ↓reduceDIte]; congr 2
  exact list_attach_map_eq ((S.decomp t).erase (t, .nil)) fun p ↦ antipodeGenAux S gen p.1 * gen p.2

private lemma sum_antipodeGenAux_mul {A : Type*} [Ring A] (S : DecompSpec)
    (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1) (t : BinaryTree Unit) :
    ((S.decomp t).map fun p ↦ antipodeGenAux S gen p.1 * gen p.2).sum =
      if t = .nil then 1 else 0 := by
  by_cases ht : t = .nil
  · subst ht; simp [S.decomp_nil, antipodeGenAux_nil, hgen_nil]
  · simp only [ht, ↓reduceIte]
    rw [((List.perm_cons_erase (S.mem_self_nil t)).map
      fun p ↦ antipodeGenAux S gen p.1 * gen p.2).sum_eq, List.map_cons, List.sum_cons,
      hgen_nil, mul_one, antipodeGenAux_of_ne_nil S gen ht, neg_add_cancel]

private lemma sum_mul_antipodeGenAux {A : Type*} [Ring A] (S : DecompSpec)
    (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1) (t : BinaryTree Unit) :
    ((S.decomp t).map fun p ↦ gen p.1 * antipodeGenAux S gen p.2).sum =
      if t = .nil then 1 else 0 := by
  induction hn : t.numNodes using Nat.strong_induction_on generalizing t with
  | ind k ih =>
    by_cases ht : t = .nil
    · subst ht; simp [S.decomp_nil, antipodeGenAux_nil, hgen_nil]
    · simp only [ht, ↓reduceIte]
      have hT := ((S.coassoc t).map
        fun r ↦ gen r.1 * antipodeGenAux S gen r.2.1 * gen r.2.2).sum_eq
      have hR :
          (((S.decomp t).flatMap fun p ↦ (S.decomp p.2).map fun q ↦ (p.1, q.1, q.2)).map
              fun r ↦ gen r.1 * antipodeGenAux S gen r.2.1 * gen r.2.2).sum = gen t := by
        rw [list_map_sum_flatMap]
        have hinner :
            ((S.decomp t).map fun p ↦ (((S.decomp p.2).map fun q ↦ (p.1, q.1, q.2)).map
                fun r ↦ gen r.1 * antipodeGenAux S gen r.2.1 * gen r.2.2).sum) =
              ((S.decomp t).map fun p ↦ gen p.1 * (if p.2 = .nil then (1 : A) else 0)) := by
          apply List.map_congr_left; intro p _
          rw [← sum_antipodeGenAux_mul S gen hgen_nil p.2]
          change _ = AddMonoidHom.mulLeft (gen p.1) _
          rw [map_list_sum, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro q _; simp [mul_assoc]
        rw [hinner, list_sum_eq_single_of_perm (S.mem_self_nil t)]
        · simp
        · intro p hp; obtain ⟨hne, hmem⟩ := (List.Nodup.mem_erase_iff (S.nodup t)).mp hp
          simp [show p.2 ≠ .nil from fun h ↦ hne (S.eq_of_snd_nil hmem h)]
      have hL :
          (((S.decomp t).flatMap fun p ↦ (S.decomp p.1).map fun q ↦ (q.1, q.2, p.2)).map
              fun r ↦ gen r.1 * antipodeGenAux S gen r.2.1 * gen r.2.2).sum =
            ((S.decomp t).map fun p ↦ gen p.1 * antipodeGenAux S gen p.2).sum + gen t := by
        rw [list_map_sum_flatMap]
        have hinner :
            ((S.decomp t).map fun p ↦ (((S.decomp p.1).map fun q ↦ (q.1, q.2, p.2)).map
                fun r ↦ gen r.1 * antipodeGenAux S gen r.2.1 * gen r.2.2).sum) =
              ((S.decomp t).map fun p ↦
                ((S.decomp p.1).map fun q ↦ gen q.1 * antipodeGenAux S gen q.2).sum * gen p.2) := by
          apply List.map_congr_left; intro p _
          change _ = AddMonoidHom.mulRight (gen p.2) _
          rw [map_list_sum, List.map_map, List.map_map]; rfl
        rw [hinner, ((List.perm_cons_erase (S.mem_self_nil t)).map fun p ↦
          ((S.decomp p.1).map fun q ↦ gen q.1 * antipodeGenAux S gen q.2).sum * gen p.2).sum_eq,
          List.map_cons, List.sum_cons, hgen_nil, mul_one]
        congr 1
        have hmem_nil : (.nil, t) ∈ (S.decomp t).erase (t, .nil) :=
          (List.Nodup.mem_erase_iff (S.nodup t)).mpr
            ⟨fun h ↦ ht (Prod.mk.inj h).1.symm, S.mem_nil_self t⟩
        have hrest :
            (((S.decomp t).erase (t, .nil)).map fun p ↦
                ((S.decomp p.1).map fun q ↦ gen q.1 * antipodeGenAux S gen q.2).sum * gen p.2) =
              (((S.decomp t).erase (t, .nil)).map fun p ↦
                (if p.1 = .nil then (1 : A) else 0) * gen p.2) :=
          List.map_congr_left fun p hp ↦ by
            rw [ih p.1.numNodes (hn ▸ S.erase_fst_lt hp) p.1 rfl]
        rw [hrest, list_sum_eq_single_of_perm hmem_nil]
        · simp
        · intro p hp
          obtain ⟨hne, hmem'⟩ := (List.Nodup.mem_erase_iff ((S.nodup t).erase _)).mp hp
          simp [show p.1 ≠ .nil from fun h ↦ hne (S.eq_of_fst_nil (List.mem_of_mem_erase hmem') h)]
      rw [hL, hR] at hT; exact add_right_cancel (hT.trans (zero_add (gen t)).symm)

private lemma unop_Smap_gen {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (S : DecompSpec) (ι : NonLeafTree → A) (gen : BinaryTree Unit → A)
    (hgen_nil : gen .nil = 1) (hgen_coe : ∀ t : NonLeafTree, gen t.1 = ι t)
    (Smap : A →ₐ[R] Aᵐᵒᵖ)
    (hSmap : ∀ t : NonLeafTree, Smap (ι t) = MulOpposite.op (antipodeGenAux S gen t.1))
    (t : BinaryTree Unit) : MulOpposite.unop (Smap (gen t)) = antipodeGenAux S gen t := by
  by_cases ht : t = .nil
  · subst ht; simp [hgen_nil, antipodeGenAux_nil]
  · rw [show t = (⟨t, ht⟩ : NonLeafTree).1 from rfl, hgen_coe, hSmap]; rfl

private lemma antipode_rTensor_of_spec {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]
    (S : DecompSpec) (ι : NonLeafTree → A) (gen : BinaryTree Unit → A)
    (hgen_nil : gen .nil = 1) (hgen_coe : ∀ t : NonLeafTree, gen t.1 = ι t)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (hcounit : ∀ t : NonLeafTree, Coalgebra.counit (R := R) (ι t) = 0)
    (Smap : A →ₐ[R] Aᵐᵒᵖ)
    (hSmap : ∀ t : NonLeafTree, Smap (ι t) = MulOpposite.op (antipodeGenAux S gen t.1)) :
    ∀ x ∈ Set.range ι,
      LinearMap.mul' R A ((LinearEquiv.toLinearMap (MulOpposite.opLinearEquiv R).symm ∘ₗ
        Smap.toLinearMap).rTensor A (Coalgebra.comul (R := R) x)) =
        algebraMap R A (Coalgebra.counit (R := R) x) := by
  rintro _ ⟨t, rfl⟩
  rw [← hgen_coe t, hcomul t.1, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have hsum :
      ((S.decomp t.1).map ((⇑(LinearMap.mul' R A) ∘ ⇑(LinearMap.rTensor A
          ((LinearEquiv.toLinearMap (MulOpposite.opLinearEquiv R).symm) ∘ₗ
            Smap.toLinearMap))) ∘ fun p ↦ gen p.1 ⊗ₜ[R] gen p.2)).sum =
        ((S.decomp t.1).map fun p ↦ antipodeGenAux S gen p.1 * gen p.2).sum := by
    congr 1; apply List.map_congr_left; intro p _
    change MulOpposite.unop (Smap (gen p.1)) * gen p.2 = _
    rw [unop_Smap_gen S ι gen hgen_nil hgen_coe Smap hSmap]
  rw [hsum, sum_antipodeGenAux_mul S gen hgen_nil t.1, hgen_coe, hcounit, map_zero]; simp [t.2]

private lemma antipode_lTensor_of_spec {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]
    (S : DecompSpec) (ι : NonLeafTree → A) (gen : BinaryTree Unit → A)
    (hgen_nil : gen .nil = 1) (hgen_coe : ∀ t : NonLeafTree, gen t.1 = ι t)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (hcounit : ∀ t : NonLeafTree, Coalgebra.counit (R := R) (ι t) = 0)
    (Smap : A →ₐ[R] Aᵐᵒᵖ)
    (hSmap : ∀ t : NonLeafTree, Smap (ι t) = MulOpposite.op (antipodeGenAux S gen t.1)) :
    ∀ x ∈ Set.range ι,
      LinearMap.mul' R A ((LinearEquiv.toLinearMap (MulOpposite.opLinearEquiv R).symm ∘ₗ
        Smap.toLinearMap).lTensor A (Coalgebra.comul (R := R) x)) =
        algebraMap R A (Coalgebra.counit (R := R) x) := by
  rintro _ ⟨t, rfl⟩
  rw [← hgen_coe t, hcomul t.1, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have hsum :
      ((S.decomp t.1).map ((⇑(LinearMap.mul' R A) ∘ ⇑(LinearMap.lTensor A
          ((LinearEquiv.toLinearMap (MulOpposite.opLinearEquiv R).symm) ∘ₗ
            Smap.toLinearMap))) ∘ fun p ↦ gen p.1 ⊗ₜ[R] gen p.2)).sum =
        ((S.decomp t.1).map fun p ↦ gen p.1 * antipodeGenAux S gen p.2).sum := by
    congr 1; apply List.map_congr_left; intro p _
    change gen p.1 * MulOpposite.unop (Smap (gen p.2)) = _
    rw [unop_Smap_gen S ι gen hgen_nil hgen_coe Smap hSmap]
  rw [hsum, sum_mul_antipodeGenAux S gen hgen_nil t.1, hgen_coe, hcounit, map_zero]; simp [t.2]

private lemma antipode_eq_neg_sum_left {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (hcounit : ∀ t, Coalgebra.counit (R := R) (gen t) = if t = .nil then 1 else 0)
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen t) =
      -(((S.decomp t).erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen p.1) * gen p.2).sum := by
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := R) (gen t)
  rw [hcomul, hcounit, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
  simp only [ht, ↓reduceIte, map_zero] at h
  have h' : ((S.decomp t).map fun p ↦ HopfAlgebra.antipode R (gen p.1) * gen p.2).sum = 0 := by
    simpa [Function.comp_def] using h
  rw [((List.perm_cons_erase (S.mem_self_nil t)).map fun p ↦
    HopfAlgebra.antipode R (gen p.1) * gen p.2).sum_eq, List.map_cons, List.sum_cons,
    hgen_nil, mul_one] at h'
  exact eq_neg_of_add_eq_zero_left h'

private lemma antipode_eq_neg_sum_right {R A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]
    (S : DecompSpec) (gen : BinaryTree Unit → A) (hgen_nil : gen .nil = 1)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (hcounit : ∀ t, Coalgebra.counit (R := R) (gen t) = if t = .nil then 1 else 0)
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen t) =
      -(((S.decomp t).erase (.nil, t)).map fun p ↦
        gen p.1 * HopfAlgebra.antipode R (gen p.2)).sum := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := R) (gen t)
  rw [hcomul, hcounit, map_list_sum, map_list_sum, List.map_map, List.map_map] at h
  simp only [ht, ↓reduceIte, map_zero] at h
  have h' : ((S.decomp t).map fun p ↦ gen p.1 * HopfAlgebra.antipode R (gen p.2)).sum = 0 := by
    simpa [Function.comp_def] using h
  rw [((List.perm_cons_erase (S.mem_nil_self t)).map fun p ↦
    gen p.1 * HopfAlgebra.antipode R (gen p.2)).sum_eq, List.map_cons, List.sum_cons,
    hgen_nil, one_mul] at h'
  exact eq_neg_of_add_eq_zero_left h'

private lemma freeAlgebra_not_comm {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ x y : FreeAlgebra R NonLeafTree, x * y ≠ y * x := by
  let t₁ : NonLeafTree := ⟨corolla, corolla_ne_nil⟩
  let t₂ : NonLeafTree := ⟨corolla △ .nil, by simp⟩
  have hne : t₁ ≠ t₂ := by simp [t₁, t₂, corolla_def]
  refine ⟨FreeAlgebra.ι R t₁, FreeAlgebra.ι R t₂, fun h ↦ ?_⟩
  let emb : FreeAlgebra R NonLeafTree →ₐ[R] MonoidAlgebra R (FreeMonoid NonLeafTree) :=
    FreeAlgebra.lift R fun x ↦ MonoidAlgebra.single (FreeMonoid.of x) (1 : R)
  have h' := congrArg emb h
  simp only [map_mul, emb, FreeAlgebra.lift_ι_apply, MonoidAlgebra.single_mul_single, one_mul] at h'
  have hlist := congrArg FreeMonoid.toList
    ((MonoidAlgebra.single_left_inj (one_ne_zero (α := R))).mp h')
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append,
    List.cons.injEq] at hlist
  exact hne hlist.1

private lemma not_cocomm_of_under {R H : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring H] [Bialgebra R H] (gen : BinaryTree Unit → H) (hgen_nil : gen .nil = 1)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      (t.underDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (liftR : (NonLeafTree → R) → (H →ₐ[R] R))
    (hlift : ∀ f {t : BinaryTree Unit} (ht : t ≠ .nil), liftR f (gen t) = f ⟨t, ht⟩) :
    ∃ x : H,
      TensorProduct.comm R H H (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x := by
  refine ⟨gen (corolla △ corolla), fun h ↦ ?_⟩
  let f : H →ₐ[R] R := liftR fun s ↦ if s.1 = corolla △ .nil then 1 else 0
  let g : H →ₐ[R] R := liftR fun s ↦ if s.1 = corolla then 1 else 0
  have h' := congrArg (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) h
  simp only [hcomul, underDecomp_node, underDecomp_corolla, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, map_add, TensorProduct.comm_tmul,
    Algebra.TensorProduct.lift_tmul, hgen_nil, map_one, f, g, hlift _ corolla_ne_nil,
    hlift _ (show corolla △ .nil ≠ .nil by simp),
    hlift _ (show corolla △ corolla ≠ .nil by simp)] at h'
  simp [corolla_def] at h'

private lemma not_cocomm_of_over {R H : Type*} [CommSemiring R] [Nontrivial R]
    [Semiring H] [Bialgebra R H] (gen : BinaryTree Unit → H) (hgen_nil : gen .nil = 1)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      (t.overDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (liftR : (NonLeafTree → R) → (H →ₐ[R] R))
    (hlift : ∀ f {t : BinaryTree Unit} (ht : t ≠ .nil), liftR f (gen t) = f ⟨t, ht⟩) :
    ∃ x : H,
      TensorProduct.comm R H H (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x := by
  refine ⟨gen (corolla △ corolla), fun h ↦ ?_⟩
  let f : H →ₐ[R] R := liftR fun s ↦ if s.1 = corolla then 1 else 0
  let g : H →ₐ[R] R := liftR fun s ↦ if s.1 = .nil △ corolla then 1 else 0
  have h' := congrArg (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) h
  simp only [hcomul, overDecomp_node, overDecomp_corolla, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero, map_add,
    TensorProduct.comm_tmul, Algebra.TensorProduct.lift_tmul, hgen_nil, map_one, f, g,
    hlift _ corolla_ne_nil, hlift _ (show .nil △ corolla ≠ .nil by simp),
    hlift _ (show corolla △ corolla ≠ .nil by simp)] at h'
  simp [corolla_def] at h'

private def mkAbelianize {R H C : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
    [Semiring C] [Bialgebra R C] (S : DecompSpec)
    (ιH : NonLeafTree → H) (genH : BinaryTree Unit → H)
    (hgenH_nil : genH .nil = 1) (hgenH_coe : ∀ t : NonLeafTree, genH t.1 = ιH t)
    (hcomulH : ∀ t, Coalgebra.comul (R := R) (genH t) =
      ((S.decomp t).map fun p ↦ genH p.1 ⊗ₜ[R] genH p.2).sum)
    (hcounitH : ∀ t : NonLeafTree, Coalgebra.counit (R := R) (ιH t) = 0)
    (ιC : NonLeafTree → C) (genC : BinaryTree Unit → C)
    (hgenC_nil : genC .nil = 1) (hgenC_coe : ∀ t : NonLeafTree, genC t.1 = ιC t)
    (hcomulC : ∀ t, Coalgebra.comul (R := R) (genC t) =
      ((S.decomp t).map fun p ↦ genC p.1 ⊗ₜ[R] genC p.2).sum)
    (hcounitC : ∀ t : NonLeafTree, Coalgebra.counit (R := R) (ιC t) = 0)
    (φ : H →ₐ[R] C) (hφ : ∀ t : NonLeafTree, φ (ιH t) = ιC t)
    (hextR : ∀ {f g : H →ₐ[R] R}, (∀ t : NonLeafTree, f (ιH t) = g (ιH t)) → f = g)
    (hextCC : ∀ {f g : H →ₐ[R] C ⊗[R] C}, (∀ t : NonLeafTree, f (ιH t) = g (ιH t)) → f = g) :
    H →ₐc[R] C :=
  have hgen : ∀ t : BinaryTree Unit, φ (genH t) = genC t := fun t ↦ by
    by_cases ht : t = .nil
    · subst ht; simp [hgenH_nil, hgenC_nil]
    · rw [show t = (⟨t, ht⟩ : NonLeafTree).1 from rfl, hgenH_coe, hgenC_coe, hφ]
  { toLinearMap := φ.toLinearMap, map_one' := φ.map_one, map_mul' := φ.map_mul
    counit_comp := congrArg AlgHom.toLinearMap
      (hextR fun t ↦ by simp [hφ, hcounitH, hcounitC] :
        (Bialgebra.counitAlgHom R C).comp φ = Bialgebra.counitAlgHom R H)
    map_comp_comul := congrArg AlgHom.toLinearMap
      (hextCC fun t ↦ by
        simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, ← hgenH_coe, hcomulH,
          map_list_sum, List.map_map, Function.comp_def, Algebra.TensorProduct.map_tmul, hgen,
          hcomulC] :
        (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom R H) =
          (Bialgebra.comulAlgHom R C).comp φ) }

private lemma surjective_of_adjoin_ι {R H C : Type*} [CommSemiring R] [Semiring H] [Algebra R H]
    [Semiring C] [Algebra R C] (f : H →ₐ[R] C) (ιH : NonLeafTree → H) (ιC : NonLeafTree → C)
    (hf : ∀ t, f (ιH t) = ιC t) (hadj : Algebra.adjoin R (Set.range ιC) = ⊤) :
    Function.Surjective f := fun y ↦
  have htop : f.range = ⊤ := by
    rw [eq_top_iff, ← hadj, Algebra.adjoin_le_iff]
    rintro _ ⟨t, rfl⟩; exact ⟨ιH t, hf t⟩
  (htop ▸ trivial : y ∈ f.range)

/-! ### Noncommutative electron pruning Hopf algebra (`UnderPruningHopf`) -/

/-- The noncommutative electron pruning Hopf algebra over `R`: the free unital associative
`R`-algebra on non-leaf planar binary trees with under-pruning coproduct
`Δ(t) = ∑_{u \ v = t} u ⊗ v`. -/
def UnderPruningHopf (R : Type*) [CommSemiring R] : Type _ := FreeAlgebra R NonLeafTree

namespace UnderPruningHopf

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Semiring structure on `UnderPruningHopf R` inherited from `FreeAlgebra R NonLeafTree`. -/
instance : Semiring (UnderPruningHopf R) := inferInstanceAs (Semiring (FreeAlgebra R NonLeafTree))

/-- `R`-algebra structure on `UnderPruningHopf R`. -/
instance : Algebra R (UnderPruningHopf R) := inferInstanceAs (Algebra R (FreeAlgebra R NonLeafTree))

/-- Nontriviality of `UnderPruningHopf R` over a nontrivial base `R`. -/
instance [Nontrivial R] : Nontrivial (UnderPruningHopf R) :=
  inferInstanceAs (Nontrivial (FreeAlgebra R NonLeafTree))

/-- Canonical inclusion of non-leaf planar binary trees as algebra generators. -/
def ι (t : NonLeafTree) : UnderPruningHopf R := FreeAlgebra.ι R t

/-- Generator map on all planar binary trees, sending `.nil` to `1` and non-leaf `t` to `ι t`. -/
def gen (t : BinaryTree Unit) : UnderPruningHopf R := if ht : t = .nil then 1 else ι ⟨t, ht⟩

@[simp] theorem gen_nil : gen (R := R) .nil = 1 := by simp [gen]

@[simp] theorem gen_coe (t : NonLeafTree) : gen (R := R) t.1 = ι t := by simp [gen, t.2]

theorem gen_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) : gen (R := R) t = ι ⟨t, ht⟩ := by
  simp [gen, ht]

end Semiring

/-- Universal property of `UnderPruningHopf R` for `R`-algebra homomorphisms. -/
def liftEquiv (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] :
    (NonLeafTree → A) ≃ (UnderPruningHopf R →ₐ[R] A) := FreeAlgebra.lift R

section Semiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem liftEquiv_ι {A : Type*} [Semiring A] [Algebra R A] (f : NonLeafTree → A)
    (t : NonLeafTree) : liftEquiv R f (ι t) = f t := FreeAlgebra.lift_ι_apply f t

@[simp] theorem liftEquiv_symm_apply {A : Type*} [Semiring A] [Algebra R A]
    (F : UnderPruningHopf R →ₐ[R] A) (t : NonLeafTree) :
    (liftEquiv R).symm F t = F (ι t) := congrFun (FreeAlgebra.lift_symm_apply R F) t

/-- Algebra homomorphisms out of `UnderPruningHopf R` are determined by their values on `ι t`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : UnderPruningHopf R →ₐ[R] A} (h : ∀ t : NonLeafTree, f (ι t) = g (ι t)) : f = g :=
  FreeAlgebra.hom_ext (funext h)

private lemma adjoin_range_ι : Algebra.adjoin R (Set.range (ι (R := R))) = ⊤ :=
  FreeAlgebra.adjoin_range_ι R NonLeafTree

/-- Under-pruning comultiplication algebra map on `UnderPruningHopf R`. -/
def comulMap : UnderPruningHopf R →ₐ[R] UnderPruningHopf R ⊗[R] UnderPruningHopf R :=
  liftEquiv R fun t ↦ (t.1.underDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum

/-- Counit algebra map on `UnderPruningHopf R`. -/
def counitMap : UnderPruningHopf R →ₐ[R] R := liftEquiv R fun _ ↦ 0

private lemma comulMap_gen (t : BinaryTree Unit) :
    comulMap (R := R) (gen t) = (t.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum :=
  comulMap_gen_of_spec underSpec gen gen_nil comulMap
    (fun ht ↦ by simp [comulMap, gen_of_ne_nil ht, underSpec]) t

private lemma counitMap_gen (t : BinaryTree Unit) :
    counitMap (R := R) (gen t) = if t = .nil then 1 else 0 :=
  counitMap_gen_of_spec gen gen_nil counitMap (fun ht ↦ by simp [counitMap, gen_of_ne_nil ht]) t

/-- Bialgebra structure on `UnderPruningHopf R` with under-pruning coproduct. -/
instance instBialgebra : Bialgebra R (UnderPruningHopf R) :=
  Bialgebra.ofAlgHom comulMap counitMap
    (by
      exact coassoc_of_spec underSpec gen comulMap comulMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact rTensor_counit_of_spec underSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact lTensor_counit_of_spec underSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))

@[simp] theorem comul_gen (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) t) =
      (t.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum := comulMap_gen t

@[simp] theorem counit_gen (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (gen (R := R) t) = if t = .nil then 1 else 0 := counitMap_gen t

@[simp] theorem counit_ι (t : NonLeafTree) : Coalgebra.counit (R := R) (ι (R := R) t) = 0 := by
  rw [← gen_coe, counit_gen]; simp [t.2]

/-- Explicit pruning coproduct recursion on `l △ r`. -/
theorem comul_gen_node (l r : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (l △ r)) =
      1 ⊗ₜ[R] gen (R := R) (l △ r) +
        (r.underDecomp.map fun p ↦ gen (R := R) (l △ p.1) ⊗ₜ[R] gen p.2).sum := by
  simp [comul_gen, List.map_map, Function.comp_def]

/-- Unital infinitesimal cocycle identity for `UnderPruningHopf` on `u.under v`. -/
theorem comul_gen_under_add (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.under v)) + gen (R := R) u ⊗ₜ[R] gen v =
      (u.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ gen (R := R) (u.under p.1) ⊗ₜ[R] gen p.2).sum := by
  simpa only [comul_gen] using
    sum_underDecomp_under_add (fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2) u v

/-- Non-commutativity witness for `UnderPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_comm_of_nontrivial [Nontrivial R] : ∃ x y : UnderPruningHopf R, x * y ≠ y * x :=
  freeAlgebra_not_comm

/-- Non-cocommutativity witness for `UnderPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] :
    ∃ x : UnderPruningHopf R,
      TensorProduct.comm R _ _ (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x :=
  not_cocomm_of_under gen gen_nil comul_gen (liftEquiv R)
    (fun f _ ht ↦ by rw [gen_of_ne_nil ht, liftEquiv_ι])

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Ring structure on `UnderPruningHopf R`. -/
instance : Ring (UnderPruningHopf R) := inferInstanceAs (Ring (FreeAlgebra R NonLeafTree))

/-- Candidate antipode anti-homomorphism on `UnderPruningHopf R`. -/
def antipodeMapOp : UnderPruningHopf R →ₐ[R] (UnderPruningHopf R)ᵐᵒᵖ :=
  liftEquiv R fun t ↦ MulOpposite.op (antipodeGenAux underSpec gen t.1)

/-- Hopf algebra structure on `UnderPruningHopf R` over any commutative ring `R`. -/
instance instHopfAlgebra : HopfAlgebra R (UnderPruningHopf R) :=
  HopfAlgebra.ofAntipodeOfAdjoin (X := Set.range (ι (R := R))) antipodeMapOp
    (by exact adjoin_range_ι)
    (by
      exact antipode_rTensor_of_spec underSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))
    (by
      exact antipode_lTensor_of_spec underSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))

theorem comul_gen_under_eq_sub (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.under v)) =
      (u.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ gen (R := R) (u.under p.1) ⊗ₜ[R] gen p.2).sum -
        gen (R := R) u ⊗ₜ[R] gen v := eq_sub_of_add_eq (comul_gen_under_add u v)

/-- Recursive left antipode formula on non-leaf generators. -/
theorem antipode_gen_eq_neg_sum {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.underDecomp.erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen (R := R) p.1) * gen p.2).sum :=
  antipode_eq_neg_sum_left underSpec gen gen_nil comul_gen counit_gen ht

/-- Recursive right antipode formula on non-leaf generators. -/
theorem antipode_gen_eq_neg_sum_right {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.underDecomp.erase (.nil, t)).map fun p ↦
        gen (R := R) p.1 * HopfAlgebra.antipode R (gen (R := R) p.2)).sum :=
  antipode_eq_neg_sum_right underSpec gen gen_nil comul_gen counit_gen ht

@[simp] theorem antipode_gen_corolla :
    HopfAlgebra.antipode R (gen (R := R) corolla) = -gen corolla := by
  rw [antipode_gen_eq_neg_sum corolla_ne_nil]; simp [corolla_def]

end Ring

end UnderPruningHopf

/-! ### Noncommutative photon pruning Hopf algebra (`OverPruningHopf`) -/

/-- The noncommutative photon pruning Hopf algebra over `R`: the free unital associative
`R`-algebra on non-leaf planar binary trees with over-pruning coproduct
`Δ(t) = ∑_{u / v = t} u ⊗ v`. -/
def OverPruningHopf (R : Type*) [CommSemiring R] : Type _ := FreeAlgebra R NonLeafTree

namespace OverPruningHopf

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Semiring structure on `OverPruningHopf R` inherited from `FreeAlgebra R NonLeafTree`. -/
instance : Semiring (OverPruningHopf R) := inferInstanceAs (Semiring (FreeAlgebra R NonLeafTree))

/-- `R`-algebra structure on `OverPruningHopf R`. -/
instance : Algebra R (OverPruningHopf R) := inferInstanceAs (Algebra R (FreeAlgebra R NonLeafTree))

/-- Nontriviality of `OverPruningHopf R` over a nontrivial base `R`. -/
instance [Nontrivial R] : Nontrivial (OverPruningHopf R) :=
  inferInstanceAs (Nontrivial (FreeAlgebra R NonLeafTree))

/-- Canonical inclusion of non-leaf planar binary trees as algebra generators. -/
def ι (t : NonLeafTree) : OverPruningHopf R := FreeAlgebra.ι R t

/-- Generator map on all planar binary trees, sending `.nil` to `1` and non-leaf `t` to `ι t`. -/
def gen (t : BinaryTree Unit) : OverPruningHopf R := if ht : t = .nil then 1 else ι ⟨t, ht⟩

@[simp] theorem gen_nil : gen (R := R) .nil = 1 := by simp [gen]

@[simp] theorem gen_coe (t : NonLeafTree) : gen (R := R) t.1 = ι t := by simp [gen, t.2]

theorem gen_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) : gen (R := R) t = ι ⟨t, ht⟩ := by
  simp [gen, ht]

end Semiring

/-- Universal property of `OverPruningHopf R` for `R`-algebra homomorphisms. -/
def liftEquiv (R : Type*) [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] :
    (NonLeafTree → A) ≃ (OverPruningHopf R →ₐ[R] A) := FreeAlgebra.lift R

section Semiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem liftEquiv_ι {A : Type*} [Semiring A] [Algebra R A] (f : NonLeafTree → A)
    (t : NonLeafTree) : liftEquiv R f (ι t) = f t := FreeAlgebra.lift_ι_apply f t

@[simp] theorem liftEquiv_symm_apply {A : Type*} [Semiring A] [Algebra R A]
    (F : OverPruningHopf R →ₐ[R] A) (t : NonLeafTree) :
    (liftEquiv R).symm F t = F (ι t) := congrFun (FreeAlgebra.lift_symm_apply R F) t

/-- Algebra homomorphisms out of `OverPruningHopf R` are determined by their values on `ι t`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : OverPruningHopf R →ₐ[R] A} (h : ∀ t : NonLeafTree, f (ι t) = g (ι t)) : f = g :=
  FreeAlgebra.hom_ext (funext h)

private lemma adjoin_range_ι : Algebra.adjoin R (Set.range (ι (R := R))) = ⊤ :=
  FreeAlgebra.adjoin_range_ι R NonLeafTree

/-- Over-pruning comultiplication algebra map on `OverPruningHopf R`. -/
def comulMap : OverPruningHopf R →ₐ[R] OverPruningHopf R ⊗[R] OverPruningHopf R :=
  liftEquiv R fun t ↦ (t.1.overDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum

/-- Counit algebra map on `OverPruningHopf R`. -/
def counitMap : OverPruningHopf R →ₐ[R] R := liftEquiv R fun _ ↦ 0

private lemma comulMap_gen (t : BinaryTree Unit) :
    comulMap (R := R) (gen t) = (t.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum :=
  comulMap_gen_of_spec overSpec gen gen_nil comulMap
    (fun ht ↦ by simp [comulMap, gen_of_ne_nil ht, overSpec]) t

private lemma counitMap_gen (t : BinaryTree Unit) :
    counitMap (R := R) (gen t) = if t = .nil then 1 else 0 :=
  counitMap_gen_of_spec gen gen_nil counitMap (fun ht ↦ by simp [counitMap, gen_of_ne_nil ht]) t

/-- Bialgebra structure on `OverPruningHopf R` with over-pruning coproduct. -/
instance instBialgebra : Bialgebra R (OverPruningHopf R) :=
  Bialgebra.ofAlgHom comulMap counitMap
    (by
      exact coassoc_of_spec overSpec gen comulMap comulMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact rTensor_counit_of_spec overSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact lTensor_counit_of_spec overSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))

@[simp] theorem comul_gen (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) t) =
      (t.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum := comulMap_gen t

@[simp] theorem counit_gen (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (gen (R := R) t) = if t = .nil then 1 else 0 := counitMap_gen t

@[simp] theorem counit_ι (t : NonLeafTree) : Coalgebra.counit (R := R) (ι (R := R) t) = 0 := by
  rw [← gen_coe, counit_gen]; simp [t.2]

/-- Explicit pruning coproduct recursion on `l △ r`. -/
theorem comul_gen_node (l r : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (l △ r)) =
      (l.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2 △ r)).sum +
        gen (R := R) (l △ r) ⊗ₜ[R] 1 := by
  simp [comul_gen, List.map_map, Function.comp_def]

/-- Unital infinitesimal cocycle identity for `OverPruningHopf` on `u.over v`. -/
theorem comul_gen_over_add (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.over v)) + gen (R := R) u ⊗ₜ[R] gen v =
      (u.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ gen (R := R) (u.over p.1) ⊗ₜ[R] gen p.2).sum := by
  simpa only [comul_gen] using
    sum_overDecomp_over_add (fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2) u v

/-- Non-commutativity witness for `OverPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_comm_of_nontrivial [Nontrivial R] : ∃ x y : OverPruningHopf R, x * y ≠ y * x :=
  freeAlgebra_not_comm

/-- Non-cocommutativity witness for `OverPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] :
    ∃ x : OverPruningHopf R,
      TensorProduct.comm R _ _ (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x :=
  not_cocomm_of_over gen gen_nil comul_gen (liftEquiv R)
    (fun f _ ht ↦ by rw [gen_of_ne_nil ht, liftEquiv_ι])

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Ring structure on `OverPruningHopf R`. -/
instance : Ring (OverPruningHopf R) := inferInstanceAs (Ring (FreeAlgebra R NonLeafTree))

/-- Candidate antipode anti-homomorphism on `OverPruningHopf R`. -/
def antipodeMapOp : OverPruningHopf R →ₐ[R] (OverPruningHopf R)ᵐᵒᵖ :=
  liftEquiv R fun t ↦ MulOpposite.op (antipodeGenAux overSpec gen t.1)

/-- Hopf algebra structure on `OverPruningHopf R` over any commutative ring `R`. -/
instance instHopfAlgebra : HopfAlgebra R (OverPruningHopf R) :=
  HopfAlgebra.ofAntipodeOfAdjoin (X := Set.range (ι (R := R))) antipodeMapOp
    (by exact adjoin_range_ι)
    (by
      exact antipode_rTensor_of_spec overSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))
    (by
      exact antipode_lTensor_of_spec overSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))

theorem comul_gen_over_eq_sub (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.over v)) =
      (u.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ gen (R := R) (u.over p.1) ⊗ₜ[R] gen p.2).sum -
        gen (R := R) u ⊗ₜ[R] gen v := eq_sub_of_add_eq (comul_gen_over_add u v)

/-- Recursive left antipode formula on non-leaf generators. -/
theorem antipode_gen_eq_neg_sum {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.overDecomp.erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen (R := R) p.1) * gen p.2).sum :=
  antipode_eq_neg_sum_left overSpec gen gen_nil comul_gen counit_gen ht

/-- Recursive right antipode formula on non-leaf generators. -/
theorem antipode_gen_eq_neg_sum_right {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.overDecomp.erase (.nil, t)).map fun p ↦
        gen (R := R) p.1 * HopfAlgebra.antipode R (gen (R := R) p.2)).sum :=
  antipode_eq_neg_sum_right overSpec gen gen_nil comul_gen counit_gen ht

@[simp] theorem antipode_gen_corolla :
    HopfAlgebra.antipode R (gen (R := R) corolla) = -gen corolla := by
  rw [antipode_gen_eq_neg_sum corolla_ne_nil]; simp [corolla_def]

end Ring

end OverPruningHopf

/-! ### Abelianized electron pruning Hopf algebra (`CommUnderPruningHopf`) -/

/-- The abelianized (commutative) electron pruning Hopf algebra over `R`: the polynomial algebra
`R[NonLeafTree]` with under-pruning coproduct `Δ(t) = ∑_{u \ v = t} u ⊗ v`. -/
def CommUnderPruningHopf (R : Type*) [CommSemiring R] : Type _ := MvPolynomial NonLeafTree R

namespace CommUnderPruningHopf

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Commutative semiring structure on `CommUnderPruningHopf R`. -/
instance : CommSemiring (CommUnderPruningHopf R) :=
  inferInstanceAs (CommSemiring (MvPolynomial NonLeafTree R))

/-- `R`-algebra structure on `CommUnderPruningHopf R`. -/
instance : Algebra R (CommUnderPruningHopf R) :=
  inferInstanceAs (Algebra R (MvPolynomial NonLeafTree R))

/-- Nontriviality of `CommUnderPruningHopf R` over a nontrivial base `R`. -/
instance [Nontrivial R] : Nontrivial (CommUnderPruningHopf R) :=
  inferInstanceAs (Nontrivial (MvPolynomial NonLeafTree R))

/-- Canonical inclusion of non-leaf planar binary trees as polynomial indeterminates. -/
def ι (t : NonLeafTree) : CommUnderPruningHopf R := MvPolynomial.X t

/-- Generator map on all planar binary trees, sending `.nil` to `1` and non-leaf `t` to `ι t`. -/
def gen (t : BinaryTree Unit) : CommUnderPruningHopf R := if ht : t = .nil then 1 else ι ⟨t, ht⟩

@[simp] theorem gen_nil : gen (R := R) .nil = 1 := by simp [gen]

@[simp] theorem gen_coe (t : NonLeafTree) : gen (R := R) t.1 = ι t := by simp [gen, t.2]

theorem gen_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) : gen (R := R) t = ι ⟨t, ht⟩ := by
  simp [gen, ht]

end Semiring

/-- Universal property of `CommUnderPruningHopf R` for homomorphisms into commutative algebras. -/
def liftEquiv (R : Type*) [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A] :
    (NonLeafTree → A) ≃ (CommUnderPruningHopf R →ₐ[R] A) where
  toFun f := MvPolynomial.aeval f
  invFun F t := F (ι t)
  left_inv f := funext fun t ↦ MvPolynomial.aeval_X f t
  right_inv F := MvPolynomial.algHom_ext fun t ↦ MvPolynomial.aeval_X (fun s ↦ F (ι s)) t

section Semiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem liftEquiv_ι {A : Type*} [CommSemiring A] [Algebra R A] (f : NonLeafTree → A)
    (t : NonLeafTree) : liftEquiv R f (ι t) = f t := MvPolynomial.aeval_X f t

@[simp] theorem liftEquiv_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (F : CommUnderPruningHopf R →ₐ[R] A) (t : NonLeafTree) :
    (liftEquiv R).symm F t = F (ι t) := by rfl

/-- Algebra homomorphisms out of `CommUnderPruningHopf R` are determined on `ι t`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : CommUnderPruningHopf R →ₐ[R] A} (h : ∀ t : NonLeafTree, f (ι t) = g (ι t)) : f = g :=
  MvPolynomial.algHom_ext h

private lemma adjoin_range_ι : Algebra.adjoin R (Set.range (ι (R := R))) = ⊤ :=
  MvPolynomial.adjoin_range_X

/-- Under-pruning comultiplication algebra map on `CommUnderPruningHopf R`. -/
def comulMap : CommUnderPruningHopf R →ₐ[R] CommUnderPruningHopf R ⊗[R] CommUnderPruningHopf R :=
  liftEquiv R fun t ↦ (t.1.underDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum

/-- Counit algebra map on `CommUnderPruningHopf R`. -/
def counitMap : CommUnderPruningHopf R →ₐ[R] R := liftEquiv R fun _ ↦ 0

private lemma comulMap_gen (t : BinaryTree Unit) :
    comulMap (R := R) (gen t) = (t.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum :=
  comulMap_gen_of_spec underSpec gen gen_nil comulMap
    (fun ht ↦ by simp [comulMap, gen_of_ne_nil ht, underSpec]) t

private lemma counitMap_gen (t : BinaryTree Unit) :
    counitMap (R := R) (gen t) = if t = .nil then 1 else 0 :=
  counitMap_gen_of_spec gen gen_nil counitMap (fun ht ↦ by simp [counitMap, gen_of_ne_nil ht]) t

/-- Bialgebra structure on `CommUnderPruningHopf R`. -/
instance instBialgebra : Bialgebra R (CommUnderPruningHopf R) :=
  Bialgebra.ofAlgHom comulMap counitMap
    (by
      exact coassoc_of_spec underSpec gen comulMap comulMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact rTensor_counit_of_spec underSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact lTensor_counit_of_spec underSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))

@[simp] theorem comul_gen (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) t) =
      (t.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum := comulMap_gen t

@[simp] theorem counit_gen (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (gen (R := R) t) = if t = .nil then 1 else 0 := counitMap_gen t

@[simp] theorem counit_ι (t : NonLeafTree) : Coalgebra.counit (R := R) (ι (R := R) t) = 0 := by
  rw [← gen_coe, counit_gen]; simp [t.2]

/-- Explicit pruning coproduct recursion on `l △ r` in `CommUnderPruningHopf R`. -/
theorem comul_gen_node (l r : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (l △ r)) =
      1 ⊗ₜ[R] gen (R := R) (l △ r) +
        (r.underDecomp.map fun p ↦ gen (R := R) (l △ p.1) ⊗ₜ[R] gen p.2).sum := by
  simp [comul_gen, List.map_map, Function.comp_def]

/-- Unital infinitesimal cocycle identity for `CommUnderPruningHopf` on `u.under v`. -/
theorem comul_gen_under_add (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.under v)) + gen (R := R) u ⊗ₜ[R] gen v =
      (u.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ gen (R := R) (u.under p.1) ⊗ₜ[R] gen p.2).sum := by
  simpa only [comul_gen] using
    sum_underDecomp_under_add (fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2) u v

/-- Non-cocommutativity witness for `CommUnderPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] :
    ∃ x : CommUnderPruningHopf R,
      TensorProduct.comm R _ _ (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x :=
  not_cocomm_of_under gen gen_nil comul_gen (liftEquiv R)
    (fun f _ ht ↦ by rw [gen_of_ne_nil ht, liftEquiv_ι])

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `CommUnderPruningHopf R`. -/
instance : CommRing (CommUnderPruningHopf R) :=
  inferInstanceAs (CommRing (MvPolynomial NonLeafTree R))

/-- Candidate antipode anti-homomorphism on `CommUnderPruningHopf R`. -/
def antipodeMapOp : CommUnderPruningHopf R →ₐ[R] (CommUnderPruningHopf R)ᵐᵒᵖ :=
  liftEquiv R fun t ↦ MulOpposite.op (antipodeGenAux underSpec gen t.1)

/-- Hopf algebra structure on `CommUnderPruningHopf R` over any commutative ring `R`. -/
instance instHopfAlgebra : HopfAlgebra R (CommUnderPruningHopf R) :=
  HopfAlgebra.ofAntipodeOfAdjoin (X := Set.range (ι (R := R))) antipodeMapOp
    (by exact adjoin_range_ι)
    (by
      exact antipode_rTensor_of_spec underSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))
    (by
      exact antipode_lTensor_of_spec underSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))

theorem comul_gen_under_eq_sub (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.under v)) =
      (u.underDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.under v)).sum +
        (v.underDecomp.map fun p ↦ gen (R := R) (u.under p.1) ⊗ₜ[R] gen p.2).sum -
        gen (R := R) u ⊗ₜ[R] gen v := eq_sub_of_add_eq (comul_gen_under_add u v)

/-- Recursive left antipode formula on non-leaf generators in `CommUnderPruningHopf R`. -/
theorem antipode_gen_eq_neg_sum {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.underDecomp.erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen (R := R) p.1) * gen p.2).sum :=
  antipode_eq_neg_sum_left underSpec gen gen_nil comul_gen counit_gen ht

/-- Recursive right antipode formula on non-leaf generators in `CommUnderPruningHopf R`. -/
theorem antipode_gen_eq_neg_sum_right {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.underDecomp.erase (.nil, t)).map fun p ↦
        gen (R := R) p.1 * HopfAlgebra.antipode R (gen (R := R) p.2)).sum :=
  antipode_eq_neg_sum_right underSpec gen gen_nil comul_gen counit_gen ht

@[simp] theorem antipode_gen_corolla :
    HopfAlgebra.antipode R (gen (R := R) corolla) = -gen corolla := by
  rw [antipode_gen_eq_neg_sum corolla_ne_nil]; simp [corolla_def]

end Ring

end CommUnderPruningHopf

/-- Canonical abelianization bialgebra homomorphism
`UnderPruningHopf R →ₐc[R] CommUnderPruningHopf R`. -/
def UnderPruningHopf.abelianize {R : Type*} [CommSemiring R] :
    UnderPruningHopf R →ₐc[R] CommUnderPruningHopf R :=
  mkAbelianize underSpec UnderPruningHopf.ι UnderPruningHopf.gen UnderPruningHopf.gen_nil
    UnderPruningHopf.gen_coe UnderPruningHopf.comul_gen UnderPruningHopf.counit_ι
    CommUnderPruningHopf.ι CommUnderPruningHopf.gen CommUnderPruningHopf.gen_nil
    CommUnderPruningHopf.gen_coe CommUnderPruningHopf.comul_gen CommUnderPruningHopf.counit_ι
    (UnderPruningHopf.liftEquiv R CommUnderPruningHopf.ι)
    (UnderPruningHopf.liftEquiv_ι CommUnderPruningHopf.ι)
    UnderPruningHopf.hom_ext UnderPruningHopf.hom_ext

@[simp] theorem UnderPruningHopf.abelianize_ι {R : Type*} [CommSemiring R] (t : NonLeafTree) :
    UnderPruningHopf.abelianize (R := R) (UnderPruningHopf.ι t) = CommUnderPruningHopf.ι t :=
  UnderPruningHopf.liftEquiv_ι CommUnderPruningHopf.ι t

@[simp] theorem UnderPruningHopf.abelianize_gen {R : Type*} [CommSemiring R] (t : BinaryTree Unit) :
    UnderPruningHopf.abelianize (R := R) (UnderPruningHopf.gen t) = CommUnderPruningHopf.gen t := by
  by_cases ht : t = .nil
  · subst ht; simp
  · simp [UnderPruningHopf.gen_of_ne_nil ht, CommUnderPruningHopf.gen_of_ne_nil ht]

/-- `UnderPruningHopf.abelianize` is surjective onto `CommUnderPruningHopf R`. -/
theorem UnderPruningHopf.abelianize_surjective {R : Type*} [CommSemiring R] :
    Function.Surjective (UnderPruningHopf.abelianize (R := R)) :=
  surjective_of_adjoin_ι (UnderPruningHopf.abelianize (R := R)).toAlgHom UnderPruningHopf.ι
    CommUnderPruningHopf.ι UnderPruningHopf.abelianize_ι CommUnderPruningHopf.adjoin_range_ι

/-! ### Abelianized photon pruning Hopf algebra (`CommOverPruningHopf`) -/

/-- The abelianized (commutative) photon pruning Hopf algebra over `R`: the polynomial algebra
`R[NonLeafTree]` with over-pruning coproduct `Δ(t) = ∑_{u / v = t} u ⊗ v`. -/
def CommOverPruningHopf (R : Type*) [CommSemiring R] : Type _ := MvPolynomial NonLeafTree R

namespace CommOverPruningHopf

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Commutative semiring structure on `CommOverPruningHopf R`. -/
instance : CommSemiring (CommOverPruningHopf R) :=
  inferInstanceAs (CommSemiring (MvPolynomial NonLeafTree R))

/-- `R`-algebra structure on `CommOverPruningHopf R`. -/
instance : Algebra R (CommOverPruningHopf R) :=
  inferInstanceAs (Algebra R (MvPolynomial NonLeafTree R))

/-- Nontriviality of `CommOverPruningHopf R` over a nontrivial base `R`. -/
instance [Nontrivial R] : Nontrivial (CommOverPruningHopf R) :=
  inferInstanceAs (Nontrivial (MvPolynomial NonLeafTree R))

/-- Canonical inclusion of non-leaf planar binary trees as polynomial indeterminates. -/
def ι (t : NonLeafTree) : CommOverPruningHopf R := MvPolynomial.X t

/-- Generator map on all planar binary trees, sending `.nil` to `1` and non-leaf `t` to `ι t`. -/
def gen (t : BinaryTree Unit) : CommOverPruningHopf R := if ht : t = .nil then 1 else ι ⟨t, ht⟩

@[simp] theorem gen_nil : gen (R := R) .nil = 1 := by simp [gen]

@[simp] theorem gen_coe (t : NonLeafTree) : gen (R := R) t.1 = ι t := by simp [gen, t.2]

theorem gen_of_ne_nil {t : BinaryTree Unit} (ht : t ≠ .nil) : gen (R := R) t = ι ⟨t, ht⟩ := by
  simp [gen, ht]

end Semiring

/-- Universal property of `CommOverPruningHopf R` for homomorphisms into commutative algebras. -/
def liftEquiv (R : Type*) [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A] :
    (NonLeafTree → A) ≃ (CommOverPruningHopf R →ₐ[R] A) where
  toFun f := MvPolynomial.aeval f
  invFun F t := F (ι t)
  left_inv f := funext fun t ↦ MvPolynomial.aeval_X f t
  right_inv F := MvPolynomial.algHom_ext fun t ↦ MvPolynomial.aeval_X (fun s ↦ F (ι s)) t

section Semiring

variable {R : Type*} [CommSemiring R]

@[simp] theorem liftEquiv_ι {A : Type*} [CommSemiring A] [Algebra R A] (f : NonLeafTree → A)
    (t : NonLeafTree) : liftEquiv R f (ι t) = f t := MvPolynomial.aeval_X f t

@[simp] theorem liftEquiv_symm_apply {A : Type*} [CommSemiring A] [Algebra R A]
    (F : CommOverPruningHopf R →ₐ[R] A) (t : NonLeafTree) :
    (liftEquiv R).symm F t = F (ι t) := by rfl

/-- Algebra homomorphisms out of `CommOverPruningHopf R` are determined on `ι t`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra R A]
    {f g : CommOverPruningHopf R →ₐ[R] A} (h : ∀ t : NonLeafTree, f (ι t) = g (ι t)) : f = g :=
  MvPolynomial.algHom_ext h

private lemma adjoin_range_ι : Algebra.adjoin R (Set.range (ι (R := R))) = ⊤ :=
  MvPolynomial.adjoin_range_X

/-- Over-pruning comultiplication algebra map on `CommOverPruningHopf R`. -/
def comulMap : CommOverPruningHopf R →ₐ[R] CommOverPruningHopf R ⊗[R] CommOverPruningHopf R :=
  liftEquiv R fun t ↦ (t.1.overDecomp.map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum

/-- Counit algebra map on `CommOverPruningHopf R`. -/
def counitMap : CommOverPruningHopf R →ₐ[R] R := liftEquiv R fun _ ↦ 0

private lemma comulMap_gen (t : BinaryTree Unit) :
    comulMap (R := R) (gen t) = (t.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum :=
  comulMap_gen_of_spec overSpec gen gen_nil comulMap
    (fun ht ↦ by simp [comulMap, gen_of_ne_nil ht, overSpec]) t

private lemma counitMap_gen (t : BinaryTree Unit) :
    counitMap (R := R) (gen t) = if t = .nil then 1 else 0 :=
  counitMap_gen_of_spec gen gen_nil counitMap (fun ht ↦ by simp [counitMap, gen_of_ne_nil ht]) t

/-- Bialgebra structure on `CommOverPruningHopf R`. -/
instance instBialgebra : Bialgebra R (CommOverPruningHopf R) :=
  Bialgebra.ofAlgHom comulMap counitMap
    (by
      exact coassoc_of_spec overSpec gen comulMap comulMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact rTensor_counit_of_spec overSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))
    (by
      exact lTensor_counit_of_spec overSpec gen comulMap comulMap_gen counitMap counitMap_gen
        (fun h ↦ hom_ext fun t ↦ by simpa using h t))

@[simp] theorem comul_gen (t : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) t) =
      (t.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2).sum := comulMap_gen t

@[simp] theorem counit_gen (t : BinaryTree Unit) :
    Coalgebra.counit (R := R) (gen (R := R) t) = if t = .nil then 1 else 0 := counitMap_gen t

@[simp] theorem counit_ι (t : NonLeafTree) : Coalgebra.counit (R := R) (ι (R := R) t) = 0 := by
  rw [← gen_coe, counit_gen]; simp [t.2]

/-- Explicit pruning coproduct recursion on `l △ r` in `CommOverPruningHopf R`. -/
theorem comul_gen_node (l r : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (l △ r)) =
      (l.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2 △ r)).sum +
        gen (R := R) (l △ r) ⊗ₜ[R] 1 := by
  simp [comul_gen, List.map_map, Function.comp_def]

/-- Unital infinitesimal cocycle identity for `CommOverPruningHopf` on `u.over v`. -/
theorem comul_gen_over_add (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.over v)) + gen (R := R) u ⊗ₜ[R] gen v =
      (u.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ gen (R := R) (u.over p.1) ⊗ₜ[R] gen p.2).sum := by
  simpa only [comul_gen] using
    sum_overDecomp_over_add (fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen p.2) u v

/-- Non-cocommutativity witness for `CommOverPruningHopf R` over any nontrivial semiring `R`. -/
theorem not_cocomm_of_nontrivial [Nontrivial R] :
    ∃ x : CommOverPruningHopf R,
      TensorProduct.comm R _ _ (Coalgebra.comul (R := R) x) ≠ Coalgebra.comul (R := R) x :=
  not_cocomm_of_over gen gen_nil comul_gen (liftEquiv R)
    (fun f _ ht ↦ by rw [gen_of_ne_nil ht, liftEquiv_ι])

end Semiring

section Ring

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on `CommOverPruningHopf R`. -/
instance : CommRing (CommOverPruningHopf R) :=
  inferInstanceAs (CommRing (MvPolynomial NonLeafTree R))

/-- Candidate antipode anti-homomorphism on `CommOverPruningHopf R`. -/
def antipodeMapOp : CommOverPruningHopf R →ₐ[R] (CommOverPruningHopf R)ᵐᵒᵖ :=
  liftEquiv R fun t ↦ MulOpposite.op (antipodeGenAux overSpec gen t.1)

/-- Hopf algebra structure on `CommOverPruningHopf R` over any commutative ring `R`. -/
instance instHopfAlgebra : HopfAlgebra R (CommOverPruningHopf R) :=
  HopfAlgebra.ofAntipodeOfAdjoin (X := Set.range (ι (R := R))) antipodeMapOp
    (by exact adjoin_range_ι)
    (by
      exact antipode_rTensor_of_spec overSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))
    (by
      exact antipode_lTensor_of_spec overSpec ι gen gen_nil gen_coe comul_gen counit_ι
        antipodeMapOp (fun t ↦ liftEquiv_ι _ t))

theorem comul_gen_over_eq_sub (u v : BinaryTree Unit) :
    Coalgebra.comul (R := R) (gen (R := R) (u.over v)) =
      (u.overDecomp.map fun p ↦ gen (R := R) p.1 ⊗ₜ[R] gen (p.2.over v)).sum +
        (v.overDecomp.map fun p ↦ gen (R := R) (u.over p.1) ⊗ₜ[R] gen p.2).sum -
        gen (R := R) u ⊗ₜ[R] gen v := eq_sub_of_add_eq (comul_gen_over_add u v)

/-- Recursive left antipode formula on non-leaf generators in `CommOverPruningHopf R`. -/
theorem antipode_gen_eq_neg_sum {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.overDecomp.erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen (R := R) p.1) * gen p.2).sum :=
  antipode_eq_neg_sum_left overSpec gen gen_nil comul_gen counit_gen ht

/-- Recursive right antipode formula on non-leaf generators in `CommOverPruningHopf R`. -/
theorem antipode_gen_eq_neg_sum_right {t : BinaryTree Unit} (ht : t ≠ .nil) :
    HopfAlgebra.antipode R (gen (R := R) t) =
      -((t.overDecomp.erase (.nil, t)).map fun p ↦
        gen (R := R) p.1 * HopfAlgebra.antipode R (gen (R := R) p.2)).sum :=
  antipode_eq_neg_sum_right overSpec gen gen_nil comul_gen counit_gen ht

@[simp] theorem antipode_gen_corolla :
    HopfAlgebra.antipode R (gen (R := R) corolla) = -gen corolla := by
  rw [antipode_gen_eq_neg_sum corolla_ne_nil]; simp [corolla_def]

end Ring

end CommOverPruningHopf

/-- Canonical abelianization bialgebra homomorphism
`OverPruningHopf R →ₐc[R] CommOverPruningHopf R`. -/
def OverPruningHopf.abelianize {R : Type*} [CommSemiring R] :
    OverPruningHopf R →ₐc[R] CommOverPruningHopf R :=
  mkAbelianize overSpec OverPruningHopf.ι OverPruningHopf.gen OverPruningHopf.gen_nil
    OverPruningHopf.gen_coe OverPruningHopf.comul_gen OverPruningHopf.counit_ι
    CommOverPruningHopf.ι CommOverPruningHopf.gen CommOverPruningHopf.gen_nil
    CommOverPruningHopf.gen_coe CommOverPruningHopf.comul_gen CommOverPruningHopf.counit_ι
    (OverPruningHopf.liftEquiv R CommOverPruningHopf.ι)
    (OverPruningHopf.liftEquiv_ι CommOverPruningHopf.ι)
    OverPruningHopf.hom_ext OverPruningHopf.hom_ext

@[simp] theorem OverPruningHopf.abelianize_ι {R : Type*} [CommSemiring R] (t : NonLeafTree) :
    OverPruningHopf.abelianize (R := R) (OverPruningHopf.ι t) = CommOverPruningHopf.ι t :=
  OverPruningHopf.liftEquiv_ι CommOverPruningHopf.ι t

@[simp] theorem OverPruningHopf.abelianize_gen {R : Type*} [CommSemiring R] (t : BinaryTree Unit) :
    OverPruningHopf.abelianize (R := R) (OverPruningHopf.gen t) = CommOverPruningHopf.gen t := by
  by_cases ht : t = .nil
  · subst ht; simp
  · simp [OverPruningHopf.gen_of_ne_nil ht, CommOverPruningHopf.gen_of_ne_nil ht]

/-- `OverPruningHopf.abelianize` is surjective onto `CommOverPruningHopf R`. -/
theorem OverPruningHopf.abelianize_surjective {R : Type*} [CommSemiring R] :
    Function.Surjective (OverPruningHopf.abelianize (R := R)) :=
  surjective_of_adjoin_ι (OverPruningHopf.abelianize (R := R)).toAlgHom OverPruningHopf.ι
    CommOverPruningHopf.ι OverPruningHopf.abelianize_ι CommOverPruningHopf.adjoin_range_ι

/-! ### Character evaluation and convolution-group isomorphism with abelianizations -/

section Characters

variable {R A : Type*}

section Semiring

variable [CommSemiring R] [CommSemiring A] [Algebra R A]

private lemma convMul_gen_of_spec {H : Type*} [Semiring H] [Bialgebra R H]
    (S : DecompSpec) (gen : BinaryTree Unit → H)
    (hcomul : ∀ t, Coalgebra.comul (R := R) (gen t) =
      ((S.decomp t).map fun p ↦ gen p.1 ⊗ₜ[R] gen p.2).sum)
    (φ ψ : WithConv (H →ₐ[R] A)) (t : BinaryTree Unit) :
    (φ * ψ) (gen t) = ((S.decomp t).map fun p ↦ φ (gen p.1) * ψ (gen p.2)).sum := by
  rw [AlgHom.convMul_apply, hcomul, map_list_sum, List.map_map]; rfl

private lemma convOne_gen_of_counit {H : Type*} [Semiring H] [Bialgebra R H]
    (gen : BinaryTree Unit → H)
    (hcounit : ∀ t, Coalgebra.counit (R := R) (gen t) = if t = .nil then 1 else 0)
    (t : BinaryTree Unit) :
    (1 : WithConv (H →ₐ[R] A)) (gen t) = if t = .nil then 1 else 0 := by
  rw [AlgHom.convOne_apply, hcounit]; split_ifs <;> simp

private def mkCharacterEquivComm {H C : Type*} [Semiring H] [Bialgebra R H]
    [CommSemiring C] [Bialgebra R C] (S : DecompSpec)
    (ιH : NonLeafTree → H) (genH : BinaryTree Unit → H)
    (hgenH_nil : genH .nil = 1) (hgenH_coe : ∀ t : NonLeafTree, genH t.1 = ιH t)
    (hconvH : ∀ (φ ψ : WithConv (H →ₐ[R] A)) (t : BinaryTree Unit),
      (φ * ψ) (genH t) = ((S.decomp t).map fun p ↦ φ (genH p.1) * ψ (genH p.2)).sum)
    (hextH : ∀ {f g : H →ₐ[R] A}, (∀ t : NonLeafTree, f (ιH t) = g (ιH t)) → f = g)
    (ιC : NonLeafTree → C) (genC : BinaryTree Unit → C)
    (hgenC_nil : genC .nil = 1) (hgenC_coe : ∀ t : NonLeafTree, genC t.1 = ιC t)
    (hconvC : ∀ (φ ψ : WithConv (C →ₐ[R] A)) (t : BinaryTree Unit),
      (φ * ψ) (genC t) = ((S.decomp t).map fun p ↦ φ (genC p.1) * ψ (genC p.2)).sum)
    (liftC : (NonLeafTree → A) → (C →ₐ[R] A))
    (hliftC : ∀ f t, liftC f (ιC t) = f t)
    (hextC : ∀ {f g : C →ₐ[R] A}, (∀ t : NonLeafTree, f (ιC t) = g (ιC t)) → f = g)
    (ab : H →ₐc[R] C) (hab : ∀ t : NonLeafTree, ab (ιH t) = ιC t) :
    WithConv (H →ₐ[R] A) ≃* WithConv (C →ₐ[R] A) where
  toFun φ := WithConv.toConv (liftC fun t ↦ φ (ιH t))
  invFun ψ := WithConv.toConv (ψ.ofConv.comp ab.toAlgHom)
  left_inv φ := WithConv.ofConv_injective <| hextH fun t ↦ by simp [hab, hliftC]
  right_inv ψ := WithConv.ofConv_injective <| hextC fun t ↦ by simp [hab, hliftC]
  map_mul' φ₁ φ₂ := WithConv.ofConv_injective <| hextC fun t ↦ by
    let ψ₁ : WithConv (C →ₐ[R] A) := WithConv.toConv (liftC fun s ↦ φ₁ (ιH s))
    let ψ₂ : WithConv (C →ₐ[R] A) := WithConv.toConv (liftC fun s ↦ φ₂ (ιH s))
    have hval : ∀ (φ : WithConv (H →ₐ[R] A)) (u : BinaryTree Unit),
        (WithConv.toConv (liftC fun s ↦ φ (ιH s))) (genC u) = φ (genH u) := fun φ u ↦ by
      by_cases hu : u = .nil
      · subst hu; simp [hgenH_nil, hgenC_nil]
      · rw [show u = (⟨u, hu⟩ : NonLeafTree).1 from rfl, hgenC_coe, hgenH_coe]; exact hliftC _ _
    change liftC (fun s ↦ (φ₁ * φ₂) (ιH s)) (ιC t) = (ψ₁ * ψ₂) (ιC t)
    rw [hliftC, ← hgenH_coe, ← hgenC_coe, hconvH, hconvC]
    congr 1; apply List.map_congr_left; intro p _; rw [hval φ₁ p.1, hval φ₂ p.2]

/-- Convolution product of characters on `UnderPruningHopf R` evaluated on a tree generator. -/
theorem UnderPruningHopf.convMul_gen (φ ψ : WithConv (UnderPruningHopf R →ₐ[R] A))
    (t : BinaryTree Unit) :
    (φ * ψ) (UnderPruningHopf.gen t) =
      (t.underDecomp.map fun p ↦ φ (UnderPruningHopf.gen p.1) * ψ (UnderPruningHopf.gen p.2)).sum :=
  convMul_gen_of_spec underSpec UnderPruningHopf.gen UnderPruningHopf.comul_gen φ ψ t

theorem UnderPruningHopf.convOne_gen (t : BinaryTree Unit) :
    (1 : WithConv (UnderPruningHopf R →ₐ[R] A)) (UnderPruningHopf.gen t) =
      if t = .nil then 1 else 0 :=
  convOne_gen_of_counit UnderPruningHopf.gen UnderPruningHopf.counit_gen t

/-- Convolution product of characters on `OverPruningHopf R` evaluated on a tree generator. -/
theorem OverPruningHopf.convMul_gen (φ ψ : WithConv (OverPruningHopf R →ₐ[R] A))
    (t : BinaryTree Unit) :
    (φ * ψ) (OverPruningHopf.gen t) =
      (t.overDecomp.map fun p ↦ φ (OverPruningHopf.gen p.1) * ψ (OverPruningHopf.gen p.2)).sum :=
  convMul_gen_of_spec overSpec OverPruningHopf.gen OverPruningHopf.comul_gen φ ψ t

theorem OverPruningHopf.convOne_gen (t : BinaryTree Unit) :
    (1 : WithConv (OverPruningHopf R →ₐ[R] A)) (OverPruningHopf.gen t) =
      if t = .nil then 1 else 0 :=
  convOne_gen_of_counit OverPruningHopf.gen OverPruningHopf.counit_gen t

/-- Convolution product of characters on `CommUnderPruningHopf R` evaluated on a tree generator. -/
theorem CommUnderPruningHopf.convMul_gen (φ ψ : WithConv (CommUnderPruningHopf R →ₐ[R] A))
    (t : BinaryTree Unit) :
    (φ * ψ) (CommUnderPruningHopf.gen t) =
      (t.underDecomp.map fun p ↦
        φ (CommUnderPruningHopf.gen p.1) * ψ (CommUnderPruningHopf.gen p.2)).sum :=
  convMul_gen_of_spec underSpec CommUnderPruningHopf.gen CommUnderPruningHopf.comul_gen φ ψ t

theorem CommUnderPruningHopf.convOne_gen (t : BinaryTree Unit) :
    (1 : WithConv (CommUnderPruningHopf R →ₐ[R] A)) (CommUnderPruningHopf.gen t) =
      if t = .nil then 1 else 0 :=
  convOne_gen_of_counit CommUnderPruningHopf.gen CommUnderPruningHopf.counit_gen t

/-- Convolution product of characters on `CommOverPruningHopf R` evaluated on a tree generator. -/
theorem CommOverPruningHopf.convMul_gen (φ ψ : WithConv (CommOverPruningHopf R →ₐ[R] A))
    (t : BinaryTree Unit) :
    (φ * ψ) (CommOverPruningHopf.gen t) =
      (t.overDecomp.map fun p ↦
        φ (CommOverPruningHopf.gen p.1) * ψ (CommOverPruningHopf.gen p.2)).sum :=
  convMul_gen_of_spec overSpec CommOverPruningHopf.gen CommOverPruningHopf.comul_gen φ ψ t

theorem CommOverPruningHopf.convOne_gen (t : BinaryTree Unit) :
    (1 : WithConv (CommOverPruningHopf R →ₐ[R] A)) (CommOverPruningHopf.gen t) =
      if t = .nil then 1 else 0 :=
  convOne_gen_of_counit CommOverPruningHopf.gen CommOverPruningHopf.counit_gen t

/-- Canonical convolution monoid isomorphism identifying `A`-valued characters of
`UnderPruningHopf R` with those of its abelianization `CommUnderPruningHopf R`. -/
def UnderPruningHopf.characterEquivComm :
    WithConv (UnderPruningHopf R →ₐ[R] A) ≃* WithConv (CommUnderPruningHopf R →ₐ[R] A) :=
  mkCharacterEquivComm underSpec UnderPruningHopf.ι UnderPruningHopf.gen UnderPruningHopf.gen_nil
    UnderPruningHopf.gen_coe UnderPruningHopf.convMul_gen UnderPruningHopf.hom_ext
    CommUnderPruningHopf.ι CommUnderPruningHopf.gen CommUnderPruningHopf.gen_nil
    CommUnderPruningHopf.gen_coe CommUnderPruningHopf.convMul_gen
    (CommUnderPruningHopf.liftEquiv R) CommUnderPruningHopf.liftEquiv_ι
    CommUnderPruningHopf.hom_ext UnderPruningHopf.abelianize UnderPruningHopf.abelianize_ι

@[simp] theorem UnderPruningHopf.characterEquivComm_apply_gen
    (φ : WithConv (UnderPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    UnderPruningHopf.characterEquivComm φ (CommUnderPruningHopf.gen t) =
      φ (UnderPruningHopf.gen t) := by
  by_cases ht : t = .nil
  · subst ht; simp
  · simp [characterEquivComm, mkCharacterEquivComm, UnderPruningHopf.gen_of_ne_nil ht,
      CommUnderPruningHopf.gen_of_ne_nil ht]

@[simp] theorem UnderPruningHopf.characterEquivComm_symm_apply_gen
    (ψ : WithConv (CommUnderPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    UnderPruningHopf.characterEquivComm.symm ψ (UnderPruningHopf.gen t) =
      ψ (CommUnderPruningHopf.gen t) := by simp [characterEquivComm, mkCharacterEquivComm]

/-- Canonical convolution monoid isomorphism identifying `A`-valued characters of
`OverPruningHopf R` with those of its abelianization `CommOverPruningHopf R`. -/
def OverPruningHopf.characterEquivComm :
    WithConv (OverPruningHopf R →ₐ[R] A) ≃* WithConv (CommOverPruningHopf R →ₐ[R] A) :=
  mkCharacterEquivComm overSpec OverPruningHopf.ι OverPruningHopf.gen OverPruningHopf.gen_nil
    OverPruningHopf.gen_coe OverPruningHopf.convMul_gen OverPruningHopf.hom_ext
    CommOverPruningHopf.ι CommOverPruningHopf.gen CommOverPruningHopf.gen_nil
    CommOverPruningHopf.gen_coe CommOverPruningHopf.convMul_gen
    (CommOverPruningHopf.liftEquiv R) CommOverPruningHopf.liftEquiv_ι
    CommOverPruningHopf.hom_ext OverPruningHopf.abelianize OverPruningHopf.abelianize_ι

@[simp] theorem OverPruningHopf.characterEquivComm_apply_gen
    (φ : WithConv (OverPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    OverPruningHopf.characterEquivComm φ (CommOverPruningHopf.gen t) =
      φ (OverPruningHopf.gen t) := by
  by_cases ht : t = .nil
  · subst ht; simp
  · simp [characterEquivComm, mkCharacterEquivComm, OverPruningHopf.gen_of_ne_nil ht,
      CommOverPruningHopf.gen_of_ne_nil ht]

@[simp] theorem OverPruningHopf.characterEquivComm_symm_apply_gen
    (ψ : WithConv (CommOverPruningHopf R →ₐ[R] A)) (t : BinaryTree Unit) :
    OverPruningHopf.characterEquivComm.symm ψ (OverPruningHopf.gen t) =
      ψ (CommOverPruningHopf.gen t) := by simp [characterEquivComm, mkCharacterEquivComm]

end Semiring

section Ring

variable [CommRing R] [CommRing A] [Algebra R A]

private lemma convInv_gen_of_spec {H : Type*} [Ring H] [HopfAlgebra R H]
    (S : DecompSpec) (gen : BinaryTree Unit → H)
    (hant : ∀ {t : BinaryTree Unit}, t ≠ .nil → HopfAlgebra.antipode R (gen t) =
      -(((S.decomp t).erase (t, .nil)).map fun p ↦
        HopfAlgebra.antipode R (gen p.1) * gen p.2).sum)
    (φ : WithConv (H →ₐ[R] A)) {t : BinaryTree Unit} (ht : t ≠ .nil) :
    φ⁻¹ (gen t) =
      -(((S.decomp t).erase (t, .nil)).map fun p ↦ φ⁻¹ (gen p.1) * φ (gen p.2)).sum := by
  rw [WithConv.algHom_inv_apply, hant ht, map_neg, map_list_sum, List.map_map]
  congr 2; apply List.map_congr_left; intro p _; simp [map_mul, WithConv.algHom_inv_apply]

/-- Recursive formula for the convolution inverse of a character on `UnderPruningHopf R`. -/
theorem UnderPruningHopf.convInv_gen_eq_neg_sum (φ : WithConv (UnderPruningHopf R →ₐ[R] A))
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    φ⁻¹ (UnderPruningHopf.gen t) =
      -((t.underDecomp.erase (t, .nil)).map fun p ↦
        φ⁻¹ (UnderPruningHopf.gen p.1) * φ (UnderPruningHopf.gen p.2)).sum :=
  convInv_gen_of_spec underSpec UnderPruningHopf.gen UnderPruningHopf.antipode_gen_eq_neg_sum φ ht

/-- Recursive formula for the convolution inverse of a character on `OverPruningHopf R`. -/
theorem OverPruningHopf.convInv_gen_eq_neg_sum (φ : WithConv (OverPruningHopf R →ₐ[R] A))
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    φ⁻¹ (OverPruningHopf.gen t) =
      -((t.overDecomp.erase (t, .nil)).map fun p ↦
        φ⁻¹ (OverPruningHopf.gen p.1) * φ (OverPruningHopf.gen p.2)).sum :=
  convInv_gen_of_spec overSpec OverPruningHopf.gen OverPruningHopf.antipode_gen_eq_neg_sum φ ht

/-- Recursive formula for the convolution inverse of a character on `CommUnderPruningHopf R`. -/
theorem CommUnderPruningHopf.convInv_gen_eq_neg_sum (φ : WithConv (CommUnderPruningHopf R →ₐ[R] A))
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    φ⁻¹ (CommUnderPruningHopf.gen t) =
      -((t.underDecomp.erase (t, .nil)).map fun p ↦
        φ⁻¹ (CommUnderPruningHopf.gen p.1) * φ (CommUnderPruningHopf.gen p.2)).sum :=
  convInv_gen_of_spec underSpec CommUnderPruningHopf.gen
    CommUnderPruningHopf.antipode_gen_eq_neg_sum φ ht

/-- Recursive formula for the convolution inverse of a character on `CommOverPruningHopf R`. -/
theorem CommOverPruningHopf.convInv_gen_eq_neg_sum (φ : WithConv (CommOverPruningHopf R →ₐ[R] A))
    {t : BinaryTree Unit} (ht : t ≠ .nil) :
    φ⁻¹ (CommOverPruningHopf.gen t) =
      -((t.overDecomp.erase (t, .nil)).map fun p ↦
        φ⁻¹ (CommOverPruningHopf.gen p.1) * φ (CommOverPruningHopf.gen p.2)).sum :=
  convInv_gen_of_spec overSpec CommOverPruningHopf.gen
    CommOverPruningHopf.antipode_gen_eq_neg_sum φ ht

end Ring

end Characters

end BinaryTree

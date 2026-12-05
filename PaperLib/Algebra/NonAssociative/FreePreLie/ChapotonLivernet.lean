/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.NonAssociative.FreePreLie.Universal
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The Chapoton–Livernet Structure Theorem for Free Pre-Lie Algebras

Under standard Lean axioms, this module establishes the Chapoton–Livernet theorem identifying the
free left pre-Lie `R`-algebra on any free `R`-module `V` with the tensor product `U(g^c) ⊗[R] V`
over an arbitrary commutative ring `R`, without characteristic or finite-rank restrictions:

1. **Root-degree filtration and strict unitriangularity (`PaperLib.TreeAlg.rootDegFiltration`)**:
   Left multiplication on `TreeAlg R I` increases `rootDegree` by at most `1`, so iterated
   enveloping actions `envAct (B.pbwBasis α) (single R (leaf i) 1)` equal the single tree
   `single R (node i α.toMultiset) 1` modulo `rootDegFiltration R I (α.degree - 1)`.
2. **Chapoton–Livernet linear and `U(g^c)`-module isomorphism**:
   `PaperLib.TreeAlg.chapotonLivernetEquiv` and `PaperLib.FreePreLie.chapotonLivernetEquiv` give
   canonical `R`-linear and left `U(g^c)`-equivariant isomorphisms `U(g^c) ⊗[R] V ≃ₗ[R] g`.
3. **Induced pre-Lie structure on `U(g^c) ⊗[R] V` (`PaperLib.FreePreLie.ChapotonTensor`)**:
   Equipping `U(g^c) ⊗[R] V` with `(u ⊗ₜ a) * (v ⊗ₜ b) = (ι(u ⋆ ι_V(a)) * v) ⊗ₜ b` yields a
   left pre-Lie `R`-algebra isomorphic to `FreePreLie R V` as a non-unital `R`-algebra and left
   `U(g^c)`-module (`ChapotonTensor.toFreePreLieHom` and `FreePreLie.toChapotonTensorHom`).
4. **Concrete evaluations**:
   Explicit evaluations of `chapotonLivernetEquiv` on `FreePreLie ℚ ℚ` and `TreeAlg ℚ Unit`.

## Main definitions

Inside `namespace PaperLib`:

* `TreeAlg.rootDegFiltration`: the `d`-th step of the root-degree filtration on `TreeAlg R I`.
* `TreeAlg.envTensorAction`, `TreeAlg.chapotonLivernetEquiv`: the `U((TreeAlg R I)^c)`-equivariant
  `R`-linear action and isomorphism `(U((TreeAlg R I)^c) ⊗[R] V) ≃ₗ[R] TreeAlg R I`.
* `FreePreLie.toTreeAlgLieEquiv`, `FreePreLie.chapotonLivernetEquiv`: Lie equivalence to
  `TreeAlg` and induced Chapoton–Livernet isomorphism `(U((FreePreLie R V)^c) ⊗[R] V) ≃ₗ[R]
  FreePreLie R V`.
* `FreePreLie.ChapotonTensor`, `FreePreLie.ChapotonTensor.toFreePreLieHom`,
  `FreePreLie.toChapotonTensorHom`: induced left pre-Lie `R`-algebra structure on
  `U((FreePreLie R V)^c) ⊗[R] V` and mutually inverse non-unital `R`-algebra homomorphisms.

## Main results

Inside `namespace PaperLib`:

* `TreeAlg.mul_mem_rootDegFiltration`, `TreeAlg.guinOudom_leaf_mem_rootDegFiltration`,
  `TreeAlg.envAct_list_leaf_sub_guinOudom`, `TreeAlg.envAct_pbwBasis_leaf_sub_node`:
  filtration bounds and strict unitriangularity of ordered PBW monomials on leaves.
* `TreeAlg.envTensorAction_bijective`: bijectivity of `TreeAlg.envTensorAction b`.
* `FreePreLie.ChapotonTensor.toFreePreLieHom_bijective`,
  `FreePreLie.toChapotonTensorHom_bijective`: non-unital `R`-algebra equivalence between
  `ChapotonTensor R V` and `FreePreLie R V`.
* `FreePreLie.chapotonLivernetEquiv_one_tmul_rat`,
  `FreePreLie.chapotonLivernetEquiv_sq_tmul_rat_ne`,
  `TreeAlg.chapotonLivernetEquiv_sq_tmul_unit`: rational evaluation witnesses.

## References

* F. Chapoton and M. Livernet, *Pre-Lie algebras and the rooted trees operad*, Int. Math. Res.
  Not. **2001** (2001), no. 8, 395–408, `doi:10.1155/s1073792801000198`.
* J.-M. Oudom and D. Guin, *On the Lie enveloping algebra of a pre-Lie algebra*, J. K-Theory
  **2** (2008), 147–167, `doi:10.1017/is008001011jkt037`.
* J.-L. Loday and B. Vallette, *Algebraic Operads*, Grundlehren der mathematischen Wissenschaften,
  vol. 346, Springer, Berlin, 2012, `doi:10.1007/978-3-642-30362-3`.
* N. Bourbaki, *Algebra I. Chapters 1–3*, Springer-Verlag, Berlin, 1998.

## Tags

pre-Lie algebra, free pre-Lie algebra, Chapoton–Livernet theorem, rooted trees, PBW basis
-/

public section

open scoped TensorProduct

universe u v

/-! ### 1. Root-Degree Filtration and Strict Unitriangularity on `TreeAlg R I` -/

namespace PaperLib.TreeAlg

open _root_.TreeAlg

section RootDegFiltration

variable {R : Type v} {I : Type u} [CommRing R]

variable (R I) in
/-- The `d`-th step of the root-degree filtration on `TreeAlg R I`, consisting of finite linear
combinations of decorated trees `t` with `t.rootDegree ≤ d`. -/
@[expose] def rootDegFiltration (d : ℕ) : Submodule R (TreeAlg R I) where
  carrier := {x | ∀ t ∈ x.toFinsupp.support, t.rootDegree ≤ d}
  zero_mem' := by simp
  add_mem' {x y} hx hy t ht := by
    classical
    rw [toFinsupp_add] at ht
    rcases Finset.mem_union.mp (Finsupp.support_add ht) with hxt | hyt
    · exact hx t hxt
    · exact hy t hyt
  smul_mem' r {x} hx t ht := by
    rw [toFinsupp_smul] at ht
    exact hx t (Finsupp.support_smul ht)

/-- Membership in `PaperLib.TreeAlg.rootDegFiltration R I d`. -/
@[grind =]
theorem mem_rootDegFiltration_iff {d : ℕ} {x : TreeAlg R I} :
    x ∈ rootDegFiltration R I d ↔ ∀ t ∈ x.toFinsupp.support, t.rootDegree ≤ d :=
  Iff.rfl

/-- The root-degree filtration is monotone in `d`. -/
@[gcongr]
theorem rootDegFiltration_mono : Monotone (rootDegFiltration R I) := by
  intro d₁ d₂ hd x hx t ht
  exact (hx t ht).trans hd

/-- Every singleton `single R t r` with `t.rootDegree ≤ d` lies in `rootDegFiltration R I d`. -/
theorem single_mem_rootDegFiltration {d : ℕ} {t : DecoratedTree I} (ht : t.rootDegree ≤ d)
    (r : R) : single R t r ∈ rootDegFiltration R I d := by
  intro w hw
  rw [toFinsupp_single] at hw
  have hwt := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rwa [hwt]

/-- Left multiplication on `TreeAlg R I` raises root degree by at most `1`:
if `y ∈ rootDegFiltration R I d`, then `x * y ∈ rootDegFiltration R I (d + 1)`. -/
theorem mul_mem_rootDegFiltration {d : ℕ} {y : TreeAlg R I} (x : TreeAlg R I)
    (hy : y ∈ rootDegFiltration R I d) : x * y ∈ rootDegFiltration R I (d + 1) := by
  rw [mul_def, Finsupp.sum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  rw [Finsupp.sum]
  refine Submodule.sum_mem _ fun t ht ↦ Submodule.smul_mem _ _ ?_
  have htdeg : t.rootDegree ≤ d := hy t ht
  rw [← single_mul_single_one, ← DecoratedTree.node_rootLabel_children t]
  intro w hw
  rcases rootDegree_mem_support_mul s t.rootLabel t.children hw with ⟨_, hdeg⟩ | hdeg
  · rw [hdeg]
    exact Nat.succ_le_succ (by simpa [DecoratedTree.rootDegree_def] using htdeg)
  · rw [hdeg]
    exact Nat.le_succ_of_le (by simpa [DecoratedTree.rootDegree_def] using htdeg)

/-- An iterated Guin–Oudom product of `k` elements on a leaf `single R (DecoratedTree.leaf i) 1`
lies in `rootDegFiltration R I k`. -/
theorem guinOudom_leaf_mem_rootDegFiltration (k : ℕ) (a : Fin k → TreeAlg R I) (i : I) :
    LeftPreLieAlgebra.guinOudom k a (single R (DecoratedTree.leaf i) 1) ∈
      rootDegFiltration R I k := by
  induction k with
  | zero =>
    rw [LeftPreLieAlgebra.guinOudom_zero]
    exact single_mem_rootDegFiltration (by simp) _
  | succ k ih =>
    rw [LeftPreLieAlgebra.guinOudom_succ]
    refine Submodule.sub_mem _ (mul_mem_rootDegFiltration (a 0) (ih (Fin.tail a))) ?_
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    exact rootDegFiltration_mono (Nat.le_succ k) (ih _)

/-- Empty-word enveloping action on a leaf fixes `single R (DecoratedTree.leaf i) 1`. -/
theorem envAct_nil_leaf (i : I) :
    LeftPreLieAlgebra.envAct (1 : UniversalEnvelopingAlgebra R (TreeAlg R I))
      (single R (DecoratedTree.leaf i) 1) = single R (DecoratedTree.leaf i) 1 :=
  LeftPreLieAlgebra.envAct_one _

/-- For any nonempty word `x :: xs` in `TreeAlg R I`, the universal enveloping action on a leaf
agrees with the Guin–Oudom multi-product modulo `rootDegFiltration R I xs.length`. -/
theorem envAct_list_leaf_sub_guinOudom (x : TreeAlg R I) (xs : List (TreeAlg R I)) (i : I) :
    LeftPreLieAlgebra.envAct (((x :: xs).map (UniversalEnvelopingAlgebra.ι R)).prod)
        (single R (DecoratedTree.leaf i) 1) -
      LeftPreLieAlgebra.guinOudom (x :: xs).length (fun r ↦ (x :: xs)[r.1]'r.2)
        (single R (DecoratedTree.leaf i) 1) ∈
      rootDegFiltration R I xs.length := by
  induction xs generalizing x with
  | nil =>
    simp [LeftPreLieAlgebra.guinOudom_one]
  | cons y ys ih =>
    have hprod : (((x :: y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod) =
        UniversalEnvelopingAlgebra.ι R x *
          (((y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod) := by
      simp
    have hact :
        LeftPreLieAlgebra.envAct (((x :: y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod)
            (single R (DecoratedTree.leaf i) 1) =
          x * LeftPreLieAlgebra.envAct (((y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod)
            (single R (DecoratedTree.leaf i) 1) := by
      rw [hprod, LeftPreLieAlgebra.envAct_mul, LeftPreLieAlgebra.envAct_ι]
    let g := LeftPreLieAlgebra.guinOudom (y :: ys).length (fun r ↦ (y :: ys)[r.1]'r.2)
      (single R (DecoratedTree.leaf i) 1)
    let err :=
      LeftPreLieAlgebra.envAct (((y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod)
        (single R (DecoratedTree.leaf i) 1) - g
    have herr : err ∈ rootDegFiltration R I ys.length := ih y
    have hmul_err : x * err ∈ rootDegFiltration R I (y :: ys).length :=
      mul_mem_rootDegFiltration x herr
    have heq_act :
        LeftPreLieAlgebra.envAct (((y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod)
          (single R (DecoratedTree.leaf i) 1) = g + err := by
      dsimp only [err]
      abel
    have hsucc :
        LeftPreLieAlgebra.guinOudom (x :: y :: ys).length (fun r ↦ (x :: y :: ys)[r.1]'r.2)
            (single R (DecoratedTree.leaf i) 1) =
          x * g - ∑ j : Fin (y :: ys).length,
            LeftPreLieAlgebra.guinOudom (y :: ys).length
              (Function.update (fun r ↦ (y :: ys)[r.1]'r.2) j (x * (y :: ys)[j.1]'j.2))
              (single R (DecoratedTree.leaf i) 1) := by
      change LeftPreLieAlgebra.guinOudom ((y :: ys).length + 1)
          (fun r ↦ (x :: y :: ys)[r.1]'r.2) (single R (DecoratedTree.leaf i) 1) = _
      rw [LeftPreLieAlgebra.guinOudom_succ]
      simp only [Fin.tail_def, Fin.val_zero, Fin.val_succ, List.getElem_cons_zero,
        List.getElem_cons_succ]
      rfl
    have hdiff :
        LeftPreLieAlgebra.envAct (((x :: y :: ys).map (UniversalEnvelopingAlgebra.ι R)).prod)
            (single R (DecoratedTree.leaf i) 1) -
          LeftPreLieAlgebra.guinOudom (x :: y :: ys).length (fun r ↦ (x :: y :: ys)[r.1]'r.2)
            (single R (DecoratedTree.leaf i) 1) =
          x * err + ∑ j : Fin (y :: ys).length,
            LeftPreLieAlgebra.guinOudom (y :: ys).length
              (Function.update (fun r ↦ (y :: ys)[r.1]'r.2) j (x * (y :: ys)[j.1]'j.2))
              (single R (DecoratedTree.leaf i) 1) := by
      rw [hact, heq_act, mul_add, hsucc]
      abel
    rw [hdiff]
    refine Submodule.add_mem _ hmul_err (Submodule.sum_mem _ fun j _ ↦ ?_)
    exact guinOudom_leaf_mem_rootDegFiltration (y :: ys).length _ i

private lemma guinOudom_congr_len {A : Type*} [LeftPreLieRing A] {m n : ℕ} (h : m = n)
    (a : Fin m → A) (c : Fin n → A) (hac : ∀ k : Fin m, c (Fin.cast h k) = a k) (b : A) :
    LeftPreLieAlgebra.guinOudom m a b = LeftPreLieAlgebra.guinOudom n c b := by
  subst h
  have : a = c := funext fun k ↦ (hac k).symm
  rw [this]

private lemma guinOudom_list_single_eq_node (word : List (DecoratedTree I)) (i : I) :
    LeftPreLieAlgebra.guinOudom (word.map fun t ↦ single R t 1).length
        (fun r ↦ (word.map fun t ↦ single R t 1)[r.1]'r.2)
        (single R (DecoratedTree.leaf i) 1) =
      single R (DecoratedTree.node i (word : Multiset (DecoratedTree I))) 1 := by
  let c : Fin word.length → DecoratedTree I := fun r ↦ word[r.1]'r.2
  have hcongr := guinOudom_congr_len (List.length_map (fun t : DecoratedTree I ↦ single R t 1))
    (fun r ↦ (word.map fun t ↦ single R t 1)[r.1]'r.2) (fun r ↦ single R (c r) 1)
    (fun k ↦ by simp [c]) (single R (DecoratedTree.leaf i) 1)
  rw [hcongr, guinOudom_single_leaf, List.ofFn_getElem]

section PBWUnitriangular
variable [LinearOrder (DecoratedTree I)]

/-- On the trivial PBW monomial `pbwBasis 0 = 1`, `envAct` sends `single R (DecoratedTree.leaf i) 1`
to `single R (DecoratedTree.node i 0) 1`. -/
theorem envAct_pbwBasis_zero_leaf (i : I) :
    LeftPreLieAlgebra.envAct ((basis R I).pbwBasis 0) (single R (DecoratedTree.leaf i) 1) =
      single R (DecoratedTree.node i 0) 1 := by
  rw [(basis R I).pbwBasis_zero, LeftPreLieAlgebra.envAct_one, DecoratedTree.leaf_def]

/-- Strict unitriangularity of `envAct` in root-degree filtration on ordered PBW monomials:
for `α ≠ 0`, `envAct (B.pbwBasis α) (leaf i) - single R (node i α.toMultiset) 1` lies in
`rootDegFiltration R I (α.degree - 1)`. -/
theorem envAct_pbwBasis_leaf_sub_node {α : DecoratedTree I →₀ ℕ} (hα : α ≠ 0) (i : I) :
    LeftPreLieAlgebra.envAct ((basis R I).pbwBasis α) (single R (DecoratedTree.leaf i) 1) -
        single R (DecoratedTree.node i α.toMultiset) 1 ∈
      rootDegFiltration R I (α.degree - 1) := by
  let word := α.toMultiset.sort (· ≤ ·)
  have hlen : word.length = α.degree := by
    rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree]
  have hdeg_pos : 0 < α.degree := by
    obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hα
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht))
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht)
  have hne : word ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hlen]
    exact hdeg_pos
  obtain ⟨t₀, ts, hword⟩ := List.exists_cons_of_ne_nil hne
  have hts_len : ts.length = α.degree - 1 := by
    have : (t₀ :: ts).length = α.degree := hword ▸ hlen
    simp only [List.length_cons] at this
    omega
  have hmap : word.map (basis R I) = word.map fun t ↦ single R t 1 :=
    List.map_congr_left fun t _ ↦ basis_apply t
  have hpbw : (basis R I).pbwBasis α =
      (((single R t₀ 1 :: ts.map fun t ↦ single R t 1)).map
        (UniversalEnvelopingAlgebra.ι R)).prod := by
    rw [(basis R I).pbwBasis_apply α, TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_def]
    change (((word.map (basis R I)).map (UniversalEnvelopingAlgebra.ι R)).prod) = _
    rw [hmap, hword, List.map_cons]
  have hnode : DecoratedTree.node i α.toMultiset =
      DecoratedTree.node i ((t₀ :: ts : List (DecoratedTree I)) : Multiset (DecoratedTree I)) := by
    rw [← hword, Multiset.sort_eq]
  rw [hpbw, hnode, ← guinOudom_list_single_eq_node (t₀ :: ts) i]
  have hsub := envAct_list_leaf_sub_guinOudom (single R t₀ 1) (ts.map fun t ↦ single R t 1) i
  rw [List.length_map, hts_len] at hsub
  have hge :
      LeftPreLieAlgebra.guinOudom ((t₀ :: ts).map fun t ↦ single R t 1).length
          (fun r ↦ ((t₀ :: ts).map fun t ↦ single R t 1)[r.1]'r.2)
          (single R (DecoratedTree.leaf i) 1) =
        LeftPreLieAlgebra.guinOudom (single R t₀ 1 :: ts.map fun t ↦ single R t 1).length
          (fun r ↦ (single R t₀ 1 :: ts.map fun t ↦ single R t 1)[r.1]'r.2)
          (single R (DecoratedTree.leaf i) 1) :=
    guinOudom_congr_len rfl _ _ (fun _ ↦ rfl) _
  rw [hge]
  exact hsub

end PBWUnitriangular

end RootDegFiltration

/-! ### 2. Chapoton–Livernet Linear & `U(g^c)`-Module Isomorphism on `TreeAlg` -/

section ChapotonLivernetTree

variable {R : Type v} {I : Type u} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Canonical `R`-linear map `(U((TreeAlg R I)^c) ⊗[R] V) →ₗ[R] TreeAlg R I` given by
`u ⊗ₜ v ↦ LeftPreLieAlgebra.envAct u (TreeAlg.embed b v)`. -/
@[expose] noncomputable def envTensorAction (b : Module.Basis I R V) :
    (UniversalEnvelopingAlgebra R (TreeAlg R I) ⊗[R] V) →ₗ[R] TreeAlg R I :=
  TensorProduct.lift
    { toFun := fun u ↦
        { toFun := fun v ↦ LeftPreLieAlgebra.envAct u (embed b v)
          map_add' := fun v₁ v₂ ↦ by simp
          map_smul' := fun r v ↦ by simp }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ by simp }

/-- Evaluation of `envTensorAction b` on pure tensors `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem envTensorAction_tmul (b : Module.Basis I R V)
    (u : UniversalEnvelopingAlgebra R (TreeAlg R I)) (v : V) :
    envTensorAction b (u ⊗ₜ[R] v) = LeftPreLieAlgebra.envAct u (embed b v) :=
  rfl

/-- Multiplication in `U((TreeAlg R I)^c)` acts on `envTensorAction b` via `envAct`. -/
theorem envTensorAction_mul_tmul (b : Module.Basis I R V)
    (u₁ u₂ : UniversalEnvelopingAlgebra R (TreeAlg R I)) (v : V) :
    envTensorAction b ((u₁ * u₂) ⊗ₜ[R] v) =
      LeftPreLieAlgebra.envAct u₁ (envTensorAction b (u₂ ⊗ₜ[R] v)) := by
  simp [LeftPreLieAlgebra.envAct_mul]

/-- Left `U((TreeAlg R I)^c)`-equivariance of `envTensorAction b`. -/
theorem envTensorAction_smul (b : Module.Basis I R V)
    (u : UniversalEnvelopingAlgebra R (TreeAlg R I))
    (z : UniversalEnvelopingAlgebra R (TreeAlg R I) ⊗[R] V) :
    envTensorAction b (u • z) = LeftPreLieAlgebra.envAct u (envTensorAction b z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u₂ v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, envTensorAction_tmul, envTensorAction_tmul,
      LeftPreLieAlgebra.envAct_mul]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]

private lemma finset_sum_toFinsupp_apply {γ : Type*}
    (s : Finset γ) (f : γ → TreeAlg R I) (t : DecoratedTree I) :
    (∑ p ∈ s, f p).toFinsupp t = ∑ p ∈ s, (f p).toFinsupp t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add, Finsupp.add_apply, ih]

private lemma envTensorAction_pbw_sub_node_rootDegree_lt
    [LinearOrder (DecoratedTree I)] (b : Module.Basis I R V)
    (α : DecoratedTree I →₀ ℕ) (i : I) {w : DecoratedTree I}
    (hw : w ∈ (envTensorAction b (((basis R I).pbwBasis.tensorProduct b) (α, i)) -
      single R (DecoratedTree.node i α.toMultiset) 1).toFinsupp.support) :
    w.rootDegree < α.degree := by
  have hE : envTensorAction b (((basis R I).pbwBasis.tensorProduct b) (α, i)) =
      LeftPreLieAlgebra.envAct ((basis R I).pbwBasis α) (single R (DecoratedTree.leaf i) 1) := by
    simp
  rw [hE] at hw
  by_cases hα : α = 0
  · subst hα
    rw [envAct_pbwBasis_zero_leaf, Finsupp.toMultiset_zero, sub_self, toFinsupp_zero,
      Finsupp.support_zero] at hw
    exact False.elim (Finset.notMem_empty w hw)
  · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hα
    have hpos : 0 < α.degree :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ht))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht)
    have hfil := envAct_pbwBasis_leaf_sub_node hα i w hw
    omega

private lemma envTensorAction_injective
    [LinearOrder (DecoratedTree I)] (b : Module.Basis I R V) :
    Function.Injective (envTensorAction b) := by
  classical
  let E := (basis R I).pbwBasis.tensorProduct b
  intro z₁ z₂ hz
  suffices z₁ - z₂ = 0 from sub_eq_zero.mp this
  set z := z₁ - z₂
  have hz0 : envTensorAction b z = 0 := by simp [z, hz]
  by_contra hzne
  -- Step 1: Select a basis term (α₀, i₀) in the support of z maximizing α₀.degree
  have hS : (E.repr z).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finsupp.support_eq_empty]
    exact fun h ↦ hzne (E.repr.injective (by simp [h]))
  obtain ⟨⟨α₀, i₀⟩, hp₀, hmax⟩ :=
    Finset.exists_max_image _ (fun p : (DecoratedTree I →₀ ℕ) × I ↦ p.1.degree) hS
  set t₀ := DecoratedTree.node i₀ α₀.toMultiset
  -- Step 2: Expand the coefficient of t₀ in envTensorAction b z along the PBW-tensor basis E
  have hcoeff0 : (envTensorAction b z).toFinsupp t₀ = 0 := by simp [hz0]
  have hsum : (envTensorAction b z).toFinsupp t₀ =
      ∑ p ∈ (E.repr z).support, (E.repr z) p * (envTensorAction b (E p)).toFinsupp t₀ := by
    conv_lhs =>
      rw [← E.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [finset_sum_toFinsupp_apply]
    simp only [map_smul, toFinsupp_smul, Finsupp.smul_apply, smul_eq_mul]
  -- Step 3: Strict unitriangularity isolates the unique leading term (α₀, i₀) at t₀
  have hterm : ∀ p ∈ (E.repr z).support,
      (envTensorAction b (E p)).toFinsupp t₀ = if p = (α₀, i₀) then 1 else 0 := by
    rintro ⟨α, i⟩ hp
    have hα_le : α.degree ≤ α₀.degree := hmax (α, i) hp
    have herr0 : (envTensorAction b (E (α, i)) -
        single R (DecoratedTree.node i α.toMultiset) 1).toFinsupp t₀ = 0 := by
      by_contra hne
      have hlt :=
        envTensorAction_pbw_sub_node_rootDegree_lt b α i (Finsupp.mem_support_iff.mpr hne)
      have ht0_deg : t₀.rootDegree = α₀.degree := by
        rw [DecoratedTree.rootDegree_node, Finsupp.card_toMultiset_eq_degree]
      omega
    have heq_t0 : (envTensorAction b (E (α, i))).toFinsupp t₀ =
        (single R (DecoratedTree.node i α.toMultiset) (1 : R)).toFinsupp t₀ := by
      have := congrArg (· + (single R (DecoratedTree.node i α.toMultiset) (1 : R)).toFinsupp t₀)
        herr0
      simpa [sub_add_cancel] using this
    rw [heq_t0, toFinsupp_single, Finsupp.single_apply]
    have hiff : DecoratedTree.node i α.toMultiset = t₀ ↔ (α, i) = (α₀, i₀) := by
      simp only [t₀, DecoratedTree.node_inj, Prod.mk.injEq]
      exact ⟨fun ⟨hi, hα⟩ ↦ ⟨by simpa using congrArg Multiset.toFinsupp hα, hi⟩,
        fun ⟨hα, hi⟩ ↦ ⟨hi, congrArg Finsupp.toMultiset hα⟩⟩
    simp only [hiff, eq_comm]
  have hsum' : ∑ p ∈ (E.repr z).support, (E.repr z) p * (envTensorAction b (E p)).toFinsupp t₀ =
      (E.repr z) (α₀, i₀) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [hterm p hp]]
    simp [hp₀]
  rw [hsum, hsum'] at hcoeff0
  exact (Finsupp.mem_support_iff.mp hp₀) hcoeff0

private lemma envTensorAction_surjective
    [LinearOrder (DecoratedTree I)] (b : Module.Basis I R V) :
    Function.Surjective (envTensorAction b) := by
  classical
  let E := (basis R I).pbwBasis.tensorProduct b
  intro y
  suffices ∀ t : DecoratedTree I, single R t (1 : R) ∈ LinearMap.range (envTensorAction b) by
    have hmem : y ∈ LinearMap.range (envTensorAction b) := by
      induction y using TreeAlg.induction_linear with
      | zero => exact Submodule.zero_mem _
      | add y₁ y₂ hy₁ hy₂ => exact Submodule.add_mem _ hy₁ hy₂
      | single t r =>
        rw [← smul_single_one (R := R) r t]
        exact Submodule.smul_mem _ r (this t)
    exact hmem
  intro t
  induction hd : t.rootDegree using Nat.strong_induction_on generalizing t with
  | ind d ih =>
    let i := t.rootLabel
    let α := t.children.toFinsupp
    have hnode : DecoratedTree.node i α.toMultiset = t := by
      dsimp only [i, α]
      rw [Multiset.toFinsupp_toMultiset, DecoratedTree.node_rootLabel_children]
    let err := single R t (1 : R) - envTensorAction b (E (α, i))
    have herr_mem : err ∈ LinearMap.range (envTensorAction b) := by
      have hsum : err = ∑ w ∈ err.toFinsupp.support, err.toFinsupp w • single R w 1 := by
        conv_lhs => rw [← sum_toFinsupp_single err, Finsupp.sum]
        exact Finset.sum_congr rfl fun w _ ↦ (smul_single_one (err.toFinsupp w) w).symm
      rw [hsum]
      refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ ?_
      have hlt : w.rootDegree < d := by
        have hw' : w ∈ (envTensorAction b (E (α, i)) -
            single R (DecoratedTree.node i α.toMultiset) 1).toFinsupp.support := by
          rw [hnode, ← neg_sub (single R t 1) (envTensorAction b (E (α, i))), toFinsupp_neg,
            Finsupp.support_neg]
          exact hw
        have hαd : α.degree = d := by
          rw [← Finsupp.card_toMultiset_eq_degree, Multiset.toFinsupp_toMultiset, ← hd]
          rfl
        rw [← hαd]
        exact envTensorAction_pbw_sub_node_rootDegree_lt b α i hw'
      exact ih w.rootDegree hlt w rfl
    have hsum_eq : single R t (1 : R) = err + envTensorAction b (E (α, i)) :=
      (sub_add_cancel _ _).symm
    rw [hsum_eq]
    exact Submodule.add_mem _ herr_mem ⟨E (α, i), rfl⟩

/-- **Chapoton–Livernet Bijectivity on `TreeAlg R I`**: `envTensorAction b` is bijective over any
commutative ring `R` and any free `R`-module `V` with basis `b`. -/
theorem envTensorAction_bijective (b : Module.Basis I R V) :
    Function.Bijective (envTensorAction b) := by
  classical
  let _ : LinearOrder (DecoratedTree I) := linearOrderOfSTO WellOrderingRel
  exact ⟨envTensorAction_injective b, envTensorAction_surjective b⟩

/-- **Chapoton–Livernet Linear Isomorphism on `TreeAlg R I`**:
`(U((TreeAlg R I)^c) ⊗[R] V) ≃ₗ[R] TreeAlg R I`. -/
@[expose] noncomputable def chapotonLivernetEquiv (b : Module.Basis I R V) :
    (UniversalEnvelopingAlgebra R (TreeAlg R I) ⊗[R] V) ≃ₗ[R] TreeAlg R I :=
  LinearEquiv.ofBijective (envTensorAction b) (envTensorAction_bijective b)

/-- Evaluation of `chapotonLivernetEquiv b` on pure tensors `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem chapotonLivernetEquiv_tmul (b : Module.Basis I R V)
    (u : UniversalEnvelopingAlgebra R (TreeAlg R I)) (v : V) :
    chapotonLivernetEquiv b (u ⊗ₜ[R] v) = LeftPreLieAlgebra.envAct u (embed b v) :=
  rfl

/-- Evaluating `PaperLib.TreeAlg.chapotonLivernetEquiv b` on `1 ⊗ₜ v` gives
`TreeAlg.embed b v`. -/
@[grind =]
theorem chapotonLivernetEquiv_one_tmul (b : Module.Basis I R V) (v : V) :
    chapotonLivernetEquiv b (1 ⊗ₜ[R] v) = embed b v := by
  simp

/-- Left `U((TreeAlg R I)^c)`-equivariance of `PaperLib.TreeAlg.chapotonLivernetEquiv b`. -/
theorem chapotonLivernetEquiv_envAct (b : Module.Basis I R V)
    (u : UniversalEnvelopingAlgebra R (TreeAlg R I))
    (z : UniversalEnvelopingAlgebra R (TreeAlg R I) ⊗[R] V) :
    chapotonLivernetEquiv b (u • z) =
      LeftPreLieAlgebra.envAct u (chapotonLivernetEquiv b z) :=
  envTensorAction_smul b u z

end ChapotonLivernetTree
end PaperLib.TreeAlg

/-! ### 3. Chapoton–Livernet Isomorphism & Induced Pre-Lie Structure on `FreePreLie R V` -/

namespace PaperLib.FreePreLie

open _root_.FreePreLie

noncomputable section

section Equivalence
variable {R : Type v} {V : Type u} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

variable (R V) in
/-- Canonical Lie algebra isomorphism
`FreePreLie R V ≃ₗ⁅R⁆ TreeAlg R (Module.Free.ChooseBasisIndex R V)`. -/
@[expose] def toTreeAlgLieEquiv :
    FreePreLie R V ≃ₗ⁅R⁆ TreeAlg R (Module.Free.ChooseBasisIndex R V) :=
  { toTreeAlgLinearEquiv R V with
    map_lie' := fun {x y} ↦ by simp [Ring.lie_def] }

/-- **Chapoton–Livernet Linear Isomorphism on `FreePreLie R V`**:
`(U((FreePreLie R V)^c) ⊗[R] V) ≃ₗ[R] FreePreLie R V`. -/
@[expose] def chapotonLivernetEquiv :
    (UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V) ≃ₗ[R] FreePreLie R V :=
  let eU : UniversalEnvelopingAlgebra R (FreePreLie R V) ≃ₐ[R]
      UniversalEnvelopingAlgebra R (TreeAlg R (Module.Free.ChooseBasisIndex R V)) :=
    TauCeti.UniversalEnvelopingAlgebra.mapEquiv R (toTreeAlgLieEquiv R V)
  (TensorProduct.congr eU.toLinearEquiv (LinearEquiv.refl R V)).trans
    ((PaperLib.TreeAlg.chapotonLivernetEquiv (Module.Free.chooseBasis R V)).trans
      (toTreeAlgLinearEquiv R V).symm)

/-- Evaluation of `PaperLib.FreePreLie.chapotonLivernetEquiv` on pure tensors `u ⊗ₜ[R] v`. -/
@[simp, grind =]
theorem chapotonLivernetEquiv_tmul (u : UniversalEnvelopingAlgebra R (FreePreLie R V)) (v : V) :
    chapotonLivernetEquiv (R := R) (V := V) (u ⊗ₜ[R] v) =
      LeftPreLieAlgebra.envAct u (ι R V v) := by
  have he : (toTreeAlgLieEquiv R V).toLieHom = (toTreeAlgHom R V).toLieHom := rfl
  have hmap := LeftPreLieAlgebra.map_envAct (toTreeAlgHom R V) u (ι R V v)
  simp only [toTreeAlgHom_apply, toTreeAlg_ι] at hmap
  apply toTreeAlg_injective
  have hstep :
      (chapotonLivernetEquiv (R := R) (V := V) (u ⊗ₜ[R] v)).toTreeAlg =
        (PaperLib.TreeAlg.chapotonLivernetEquiv (Module.Free.chooseBasis R V))
          ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv R (toTreeAlgLieEquiv R V) u) ⊗ₜ[R] v) :=
    rfl
  rw [hstep, ← AlgEquiv.toAlgHom_apply, TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom, he,
    PaperLib.TreeAlg.chapotonLivernetEquiv_tmul, ← hmap]

/-- Evaluating `PaperLib.FreePreLie.chapotonLivernetEquiv` on `1 ⊗ₜ v` gives
`FreePreLie.ι R V v`. -/
@[grind =]
theorem chapotonLivernetEquiv_one_tmul (v : V) :
    chapotonLivernetEquiv (R := R) (V := V) (1 ⊗ₜ[R] v) = ι R V v := by
  simp

/-- Left `U((FreePreLie R V)^c)`-equivariance of `PaperLib.FreePreLie.chapotonLivernetEquiv`. -/
theorem chapotonLivernetEquiv_envAct (u : UniversalEnvelopingAlgebra R (FreePreLie R V))
    (z : UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V) :
    chapotonLivernetEquiv (R := R) (V := V) (u • z) =
      LeftPreLieAlgebra.envAct u (chapotonLivernetEquiv (R := R) (V := V) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul u₂ v =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, chapotonLivernetEquiv_tmul,
      chapotonLivernetEquiv_tmul, LeftPreLieAlgebra.envAct_mul]
  | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]

end Equivalence

section ChapotonTensorSection

/-- Carrier for the Chapoton–Livernet pre-Lie algebra structure on `U((FreePreLie R V)^c) ⊗[R] V`,
with multiplication `(u ⊗ₜ a) * (v ⊗ₜ b) = (ι(envAct u (ι_V a)) * v) ⊗ₜ b`. -/
@[ext]
structure ChapotonTensor (R : Type v) (V : Type u)
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] where
  /-- Construct an element of `ChapotonTensor R V` from
  `UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V`. -/
  ofTensor ::
  /-- Underlying tensor in `UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V`. -/
  toTensor : UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V

namespace ChapotonTensor
variable {R : Type v} {V : Type u} [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V]

/-- Extracting the underlying tensor from `ofTensor z` returns `z`. -/
@[simp] theorem toTensor_ofTensor (z : UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V) :
    (ofTensor z).toTensor = z := rfl

/-- Reconstructing `ofTensor x.toTensor` recovers `x`. -/
@[simp] theorem ofTensor_toTensor (x : ChapotonTensor R V) : ofTensor x.toTensor = x := rfl

/-- `ChapotonTensor.toTensor` is injective. -/
theorem toTensor_injective :
    Function.Injective
      (toTensor : ChapotonTensor R V → UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V) :=
  fun _ _ h ↦ ChapotonTensor.ext h

/-- `ChapotonTensor.ofTensor` is injective. -/
theorem ofTensor_injective :
    Function.Injective
      (ofTensor : UniversalEnvelopingAlgebra R (FreePreLie R V) ⊗[R] V → ChapotonTensor R V) :=
  fun _ _ h ↦ congrArg toTensor h

/-- Inhabited instance on `ChapotonTensor R V`. -/
instance instInhabited : Inhabited (ChapotonTensor R V) := ⟨⟨0⟩⟩

/-- Zero element of `ChapotonTensor R V`. -/
instance instZero : Zero (ChapotonTensor R V) := ⟨⟨0⟩⟩

/-- Addition on `ChapotonTensor R V`. -/
instance instAdd : Add (ChapotonTensor R V) := ⟨fun x y ↦ ⟨x.toTensor + y.toTensor⟩⟩

/-- Negation on `ChapotonTensor R V`. -/
instance instNeg : Neg (ChapotonTensor R V) := ⟨fun x ↦ ⟨-x.toTensor⟩⟩

/-- Subtraction on `ChapotonTensor R V`. -/
instance instSub : Sub (ChapotonTensor R V) := ⟨fun x y ↦ ⟨x.toTensor - y.toTensor⟩⟩

/-- Scalar action of `ℕ` on `ChapotonTensor R V`. -/
instance instSMulNat : SMul ℕ (ChapotonTensor R V) := ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩

/-- Scalar action of `ℤ` on `ChapotonTensor R V`. -/
instance instSMulInt : SMul ℤ (ChapotonTensor R V) := ⟨fun n x ↦ ⟨n • x.toTensor⟩⟩

/-- `R`-scalar multiplication on `ChapotonTensor R V`. -/
instance instSMulR : SMul R (ChapotonTensor R V) := ⟨fun r x ↦ ⟨r • x.toTensor⟩⟩

/-- Left `U((FreePreLie R V)^c)`-scalar action on `ChapotonTensor R V`. -/
instance instSMulU :
    SMul (UniversalEnvelopingAlgebra R (FreePreLie R V)) (ChapotonTensor R V) :=
  ⟨fun u x ↦ ⟨u • x.toTensor⟩⟩

/-- Chapoton–Livernet multiplication on `ChapotonTensor R V`:
`(ofTensor x) * (ofTensor y) = ofTensor (ι(chapotonLivernetEquiv x) • y)`. -/
instance instMul : Mul (ChapotonTensor R V) :=
  ⟨fun x y ↦
    ⟨(UniversalEnvelopingAlgebra.ι R
      (chapotonLivernetEquiv (R := R) (V := V) x.toTensor)) • y.toTensor⟩⟩

/-- The underlying tensor of `0 : ChapotonTensor R V` is `0`. -/
@[simp, grind =] theorem toTensor_zero : (0 : ChapotonTensor R V).toTensor = 0 := rfl

/-- `toTensor` preserves addition. -/
@[simp, grind =] theorem toTensor_add (x y : ChapotonTensor R V) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

/-- `toTensor` preserves negation. -/
@[simp, grind =] theorem toTensor_neg (x : ChapotonTensor R V) : (-x).toTensor = -x.toTensor := rfl

/-- `toTensor` preserves subtraction. -/
@[simp, grind =] theorem toTensor_sub (x y : ChapotonTensor R V) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

/-- `toTensor` preserves `R`-scalar multiplication. -/
@[simp, grind =] theorem toTensor_smul (r : R) (x : ChapotonTensor R V) :
    (r • x).toTensor = r • x.toTensor := rfl

/-- `toTensor` preserves the left `U((FreePreLie R V)^c)`-scalar action. -/
@[simp, grind =] theorem toTensor_smul_env (u : UniversalEnvelopingAlgebra R (FreePreLie R V))
    (x : ChapotonTensor R V) : (u • x).toTensor = u • x.toTensor := rfl

/-- Underlying tensor of a product `x * y` in `ChapotonTensor R V`. -/
@[simp, grind =]
theorem toTensor_mul (x y : ChapotonTensor R V) :
    (x * y).toTensor =
      (UniversalEnvelopingAlgebra.ι R
        (chapotonLivernetEquiv (R := R) (V := V) x.toTensor)) • y.toTensor :=
  rfl

/-- Pure-tensor formula for Chapoton–Livernet multiplication:
`(ofTensor (u ⊗ₜ a)) * (ofTensor (v ⊗ₜ b)) =
  ofTensor ((ι (chapotonLivernetEquiv (u ⊗ₜ a)) * v) ⊗ₜ b)`. -/
theorem ofTensor_tmul_mul (u v : UniversalEnvelopingAlgebra R (FreePreLie R V)) (a b : V) :
    ofTensor (u ⊗ₜ[R] a) * ofTensor (v ⊗ₜ[R] b) =
      ofTensor ((UniversalEnvelopingAlgebra.ι R
        (chapotonLivernetEquiv (R := R) (V := V) (u ⊗ₜ[R] a)) * v) ⊗ₜ[R] b) := by
  ext
  simp [TensorProduct.smul_tmul', smul_eq_mul]

/-- Additive commutative group structure on `ChapotonTensor R V`. -/
instance instAddCommGroup : AddCommGroup (ChapotonTensor R V) :=
  toTensor_injective.addCommGroup toTensor rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `R`-module structure on `ChapotonTensor R V`. -/
instance instModule : Module R (ChapotonTensor R V) :=
  toTensor_injective.module R
    { toFun := toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Left `U((FreePreLie R V)^c)`-module structure on `ChapotonTensor R V`. -/
instance instModuleEnveloping :
    Module (UniversalEnvelopingAlgebra R (FreePreLie R V)) (ChapotonTensor R V) :=
  toTensor_injective.module (UniversalEnvelopingAlgebra R (FreePreLie R V))
    { toFun := toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

/-- Non-unital non-associative ring structure on `ChapotonTensor R V`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (ChapotonTensor R V) :=
  { instAddCommGroup with
    zero_mul := fun x ↦ toTensor_injective (by simp)
    mul_zero := fun x ↦ toTensor_injective (by simp)
    left_distrib := fun x y z ↦ toTensor_injective (by simp [smul_add])
    right_distrib := fun x y z ↦ toTensor_injective (by simp [add_smul]) }

/-- Left scalar associativity on `ChapotonTensor R V`. -/
instance instIsScalarTower : IsScalarTower R (ChapotonTensor R V) (ChapotonTensor R V) where
  smul_assoc r x y := toTensor_injective (by
    change (UniversalEnvelopingAlgebra.ι R
        (chapotonLivernetEquiv (R := R) (V := V) (r • x.toTensor))) • y.toTensor =
      r • ((UniversalEnvelopingAlgebra.ι R
        (chapotonLivernetEquiv (R := R) (V := V) x.toTensor)) • y.toTensor)
    rw [map_smul, map_smul, smul_assoc])

/-- Right scalar commutativity on `ChapotonTensor R V`. -/
instance instSMulCommClass : SMulCommClass R (ChapotonTensor R V) (ChapotonTensor R V) where
  smul_comm r x y := toTensor_injective (smul_comm r
    (UniversalEnvelopingAlgebra.ι R (chapotonLivernetEquiv (R := R) (V := V) x.toTensor))
    y.toTensor)

/-- Canonical `R`-linear isomorphism `ChapotonTensor R V →ₙₐ[R] FreePreLie R V` induced by
`chapotonLivernetEquiv`. -/
@[expose] def toFreePreLieHom : ChapotonTensor R V →ₙₐ[R] FreePreLie R V where
  toFun x := chapotonLivernetEquiv (R := R) (V := V) x.toTensor
  map_zero' := by simp
  map_add' x y := by simp
  map_smul' r x := by simp
  map_mul' x y := by
    simp only [toTensor_mul, chapotonLivernetEquiv_envAct, LeftPreLieAlgebra.envAct_ι]

/-- Pointwise evaluation of `ChapotonTensor.toFreePreLieHom`. -/
@[simp, grind =]
theorem toFreePreLieHom_apply (x : ChapotonTensor R V) :
    toFreePreLieHom x = chapotonLivernetEquiv (R := R) (V := V) x.toTensor :=
  rfl

/-- `ChapotonTensor.toFreePreLieHom` intertwines the left `U((FreePreLie R V)^c)`-module actions. -/
theorem toFreePreLieHom_smul_env (u : UniversalEnvelopingAlgebra R (FreePreLie R V))
    (x : ChapotonTensor R V) :
    toFreePreLieHom (u • x) = LeftPreLieAlgebra.envAct u (toFreePreLieHom x) :=
  chapotonLivernetEquiv_envAct u x.toTensor

/-- `ChapotonTensor.toFreePreLieHom` is bijective. -/
theorem toFreePreLieHom_bijective :
    Function.Bijective (toFreePreLieHom (R := R) (V := V)) :=
  ⟨fun _ _ h ↦ toTensor_injective ((chapotonLivernetEquiv (R := R) (V := V)).injective h),
    fun y ↦ ⟨ofTensor ((chapotonLivernetEquiv (R := R) (V := V)).symm y), by simp⟩⟩

/-- `ChapotonTensor R V` is a left pre-Lie ring. -/
instance instLeftPreLieRing : LeftPreLieRing (ChapotonTensor R V) where
  __ := instNonUnitalNonAssocRing
  assoc_symm' x y z := by
    apply toTensor_injective
    apply (chapotonLivernetEquiv (R := R) (V := V)).injective
    change toFreePreLieHom (associator x y z) = toFreePreLieHom (associator y x z)
    simp only [associator_apply, map_sub, map_mul]
    exact LeftPreLieRing.assoc_symm (toFreePreLieHom x) (toFreePreLieHom y) (toFreePreLieHom z)

/-- `ChapotonTensor R V` is a left pre-Lie `R`-algebra. -/
instance instLeftPreLieAlgebra : LeftPreLieAlgebra R (ChapotonTensor R V) where
  __ := instModule; __ := instIsScalarTower; __ := instSMulCommClass

end ChapotonTensor

/-- Inverse Chapoton–Livernet isomorphism `FreePreLie R V →ₙₐ[R] ChapotonTensor R V`. -/
@[expose] def toChapotonTensorHom {R : Type v} {V : Type u}
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] :
    FreePreLie R V →ₙₐ[R] ChapotonTensor R V where
  toFun x := ChapotonTensor.ofTensor ((chapotonLivernetEquiv (R := R) (V := V)).symm x)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp
  map_mul' x y := by
    apply ChapotonTensor.toFreePreLieHom_bijective.injective
    simp only [map_mul, ChapotonTensor.toFreePreLieHom_apply, LinearEquiv.apply_symm_apply]

/-- Pointwise evaluation of `PaperLib.FreePreLie.toChapotonTensorHom`. -/
@[simp, grind =]
theorem toChapotonTensorHom_apply {R : Type v} {V : Type u}
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] (x : FreePreLie R V) :
    toChapotonTensorHom x =
      ChapotonTensor.ofTensor ((chapotonLivernetEquiv (R := R) (V := V)).symm x) :=
  rfl

/-- `ChapotonTensor.toFreePreLieHom` composed with `toChapotonTensorHom` is the identity. -/
@[simp]
theorem toFreePreLieHom_comp_toChapotonTensorHom {R : Type v} {V : Type u}
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] :
    (ChapotonTensor.toFreePreLieHom (R := R) (V := V)).comp toChapotonTensorHom =
      NonUnitalAlgHom.id R (FreePreLie R V) :=
  NonUnitalAlgHom.ext fun _ ↦ by simp

/-- `toChapotonTensorHom` composed with `ChapotonTensor.toFreePreLieHom` is the identity. -/
@[simp]
theorem toChapotonTensorHom_comp_toFreePreLieHom {R : Type v} {V : Type u}
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] :
    (toChapotonTensorHom (R := R) (V := V)).comp ChapotonTensor.toFreePreLieHom =
      NonUnitalAlgHom.id R (ChapotonTensor R V) :=
  NonUnitalAlgHom.ext fun _ ↦ by simp

/-- `PaperLib.FreePreLie.toChapotonTensorHom` is bijective. -/
theorem toChapotonTensorHom_bijective {R : Type v} {V : Type u}
    [CommRing R] [AddCommGroup V] [Module R V] [Module.Free R V] :
    Function.Bijective (toChapotonTensorHom (R := R) (V := V)) :=
  ⟨fun x y h ↦ by
    have h' := congrArg ChapotonTensor.toFreePreLieHom h
    simpa using h',
   fun y ↦ ⟨ChapotonTensor.toFreePreLieHom y, by simp⟩⟩

end ChapotonTensorSection

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- On `FreePreLie ℚ ℚ`, `chapotonLivernetEquiv` maps `1 ⊗ₜ 1` to the nonzero generator
`ι ℚ ℚ 1`. -/
theorem chapotonLivernetEquiv_one_tmul_rat :
    chapotonLivernetEquiv (R := ℚ) (V := ℚ) (1 ⊗ₜ[ℚ] (1 : ℚ)) = ι ℚ ℚ (1 : ℚ) ∧
      chapotonLivernetEquiv (R := ℚ) (V := ℚ) (1 ⊗ₜ[ℚ] (1 : ℚ)) ≠ 0 := by
  refine ⟨chapotonLivernetEquiv_one_tmul 1, ?_⟩
  rw [chapotonLivernetEquiv_one_tmul]
  exact ι_one_ne_zero

/-- On `FreePreLie ℚ ℚ`, `chapotonLivernetEquiv` maps `(ι(ι 1) * ι(ι 1)) ⊗ₜ 1` to
`(ι ℚ ℚ 1) * ((ι ℚ ℚ 1) * (ι ℚ ℚ 1))`, distinct from `((ι ℚ ℚ 1) * (ι ℚ ℚ 1)) * (ι ℚ ℚ 1)`. -/
theorem chapotonLivernetEquiv_sq_tmul_rat_ne :
    chapotonLivernetEquiv (R := ℚ) (V := ℚ)
        ((UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ)) *
          UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ))) ⊗ₜ[ℚ] (1 : ℚ)) =
      (ι ℚ ℚ (1 : ℚ)) * ((ι ℚ ℚ (1 : ℚ)) * (ι ℚ ℚ (1 : ℚ))) ∧
    chapotonLivernetEquiv (R := ℚ) (V := ℚ)
        ((UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ)) *
          UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ))) ⊗ₜ[ℚ] (1 : ℚ)) ≠
      ((ι ℚ ℚ (1 : ℚ)) * (ι ℚ ℚ (1 : ℚ))) * (ι ℚ ℚ (1 : ℚ)) := by
  have heq :
      chapotonLivernetEquiv (R := ℚ) (V := ℚ)
          ((UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ)) *
            UniversalEnvelopingAlgebra.ι ℚ (ι ℚ ℚ (1 : ℚ))) ⊗ₜ[ℚ] (1 : ℚ)) =
        (ι ℚ ℚ (1 : ℚ)) * ((ι ℚ ℚ (1 : ℚ)) * (ι ℚ ℚ (1 : ℚ))) := by
    rw [chapotonLivernetEquiv_tmul, LeftPreLieAlgebra.envAct_mul, LeftPreLieAlgebra.envAct_ι,
      LeftPreLieAlgebra.envAct_ι]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact ι_one_mul_sq_ne_sq_mul

end Witnesses

end
end PaperLib.FreePreLie

namespace PaperLib.TreeAlg

open _root_.TreeAlg

/-- Exact decorated-tree expansion of `PaperLib.TreeAlg.chapotonLivernetEquiv` on
`(ι(e₀) * ι(e₀)) ⊗ₜ 1` in `TreeAlg ℚ Unit`. -/
theorem chapotonLivernetEquiv_sq_tmul_unit :
    let b : Module.Basis Unit ℚ ℚ := Module.Basis.singleton Unit ℚ
    let e₀ : TreeAlg ℚ Unit := TreeAlg.single ℚ (DecoratedTree.leaf ()) 1
    chapotonLivernetEquiv b
        ((UniversalEnvelopingAlgebra.ι ℚ e₀ * UniversalEnvelopingAlgebra.ι ℚ e₀) ⊗ₜ[ℚ] (1 : ℚ)) =
      TreeAlg.single ℚ (DecoratedTree.node () {DecoratedTree.leaf (), DecoratedTree.leaf ()}) 1 +
      TreeAlg.single ℚ
        (DecoratedTree.node () {DecoratedTree.node () {DecoratedTree.leaf ()}}) 1 := by
  classical
  intro b e₀
  have hemb : TreeAlg.embed b (1 : ℚ) = e₀ := by
    rw [show (1 : ℚ) = b () by simp [b], TreeAlg.embed_basis]
  rw [chapotonLivernetEquiv_tmul, LeftPreLieAlgebra.envAct_mul,
    LeftPreLieAlgebra.envAct_ι, LeftPreLieAlgebra.envAct_ι, hemb]
  have hee : e₀ * e₀ = TreeAlg.single ℚ (DecoratedTree.node () {DecoratedTree.leaf ()}) 1 := by
    simp [e₀]
  rw [hee]
  change TreeAlg.single ℚ (DecoratedTree.leaf ()) 1 *
      TreeAlg.single ℚ (DecoratedTree.node () {DecoratedTree.leaf ()}) 1 = _
  rw [TreeAlg.single_mul_single_node]
  simp

end PaperLib.TreeAlg

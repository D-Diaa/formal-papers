/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.MixedIdentity.Defs
public import PaperLib.Topology.Algebra.IntrinsicTopology.Zariski
public import Mathlib.Data.ZMod.Basic

import Mathlib.GroupTheory.CoprodI
import Mathlib.Topology.Irreducible
import Mathlib.Topology.Separation.Hausdorff

/-!
# Irreducibility of the Group Zariski Topology for Mixed-Identity-Free Groups

This module establishes the topological bridge between mixed-identity-freeness and irreducibility
of the group Zariski topology under standard Lean axioms:

1. **Polynomial-to-mixed-word embedding**: `PaperLib.GroupPolynomial.toMixedWord` maps every
   group polynomial `p : GroupPolynomial G` to a word in $G ∗ \mathbb{Z}$
   (`G ∗ Multiplicative ℤ`) whose evaluation `PaperLib.Group.mixedIdentityEval p.toMixedWord x`
   agrees identically with `p.eval x` (`PaperLib.GroupPolynomial.eval_toMixedWord`).
2. **Simultaneous non-roots via iterated commutator conjugation**: in any nontrivial group $G$,
   two nontrivial words $u, v \in G ∗ \mathbb{Z}$ admit a conjugate commutator
   `⁅u, c * v * c⁻¹⁆ ≠ 1` (`PaperLib.Group.exists_commutator_conj_ne_one`). Inducting over finite
   lists yields a single dominating nontrivial word (`PaperLib.Group.exists_dominating_mixedWord`),
   so when $G$ is mixed-identity-free, every finite collection of nontrivial words—and hence every
   finite collection of non-vanishing group polynomials—admits a common non-root
   (`PaperLib.Group.IsMixedIdentityFree.exists_forall_mixedIdentityEval_ne_one`,
   `PaperLib.Group.IsMixedIdentityFree.exists_forall_groupPolynomial_eval_ne_one`).
3. **Zariski irreducibility**: for every mixed-identity-free group $G$, `groupZariskiTopology G`
   is preirreducible and irreducible
   (`PaperLib.Group.IsMixedIdentityFree.preirreducibleSpace_groupZariski`,
   `PaperLib.Group.IsMixedIdentityFree.irreducibleSpace_groupZariski`), every nonempty Zariski-open
   subset is dense (`PaperLib.Group.IsMixedIdentityFree.isOpen_dense_groupZariski`), and
   `groupZariskiTopology G` is not Hausdorff
   (`PaperLib.Group.IsMixedIdentityFree.not_t2Space_groupZariski`).
4. **Examples and separation**:
   - `FreeGroup (Fin 2)` has an irreducible, non-Hausdorff group Zariski topology
     (`PaperLib.Group.irreducibleSpace_groupZariski_freeGroup_fin_two`,
     `PaperLib.Group.not_t2Space_groupZariski_freeGroup_fin_two`).
   - Nontrivial finite groups—and in particular `Multiplicative (ZMod 2)`—fail Zariski
     preirreducibility (`PaperLib.Group.not_preirreducibleSpace_groupZariski_of_finite`,
     `PaperLib.Group.not_preirreducibleSpace_groupZariski_zmod_two`).
   - `Multiplicative ℤ` has an irreducible group Zariski topology
     (`PaperLib.Group.irreducibleSpace_groupZariski_int`) despite failing
     `PaperLib.Group.IsMixedIdentityFree` (`PaperLib.Group.not_isMixedIdentityFree_int`),
     separating the converse.

## Main definitions

* `PaperLib.GroupPolynomial.toMixedWord`: embedding of group polynomials into $G ∗ \mathbb{Z}$.

## Main results

* `PaperLib.GroupPolynomial.eval_toMixedWord`,
  `PaperLib.GroupPolynomial.toMixedWord_ne_one_of_eval_ne_one`: evaluation compatibility and
  nontriviality of embedded polynomials.
* `PaperLib.Group.exists_commutator_conj_ne_one`,
  `PaperLib.Group.exists_dominating_mixedWord`: commutator combination of nontrivial mixed words
  in any nontrivial group.
* `PaperLib.Group.IsMixedIdentityFree.exists_forall_mixedIdentityEval_ne_one`,
  `PaperLib.Group.IsMixedIdentityFree.exists_forall_groupPolynomial_eval_ne_one`: simultaneous
  non-roots in mixed-identity-free groups.
* `PaperLib.Group.IsMixedIdentityFree.preirreducibleSpace_groupZariski`,
  `PaperLib.Group.IsMixedIdentityFree.irreducibleSpace_groupZariski`,
  `PaperLib.Group.IsMixedIdentityFree.isOpen_dense_groupZariski`,
  `PaperLib.Group.IsMixedIdentityFree.not_t2Space_groupZariski`: Zariski irreducibility for
  mixed-identity-free groups.
* `PaperLib.Group.not_preirreducibleSpace_groupZariski_of_finite`,
  `PaperLib.Group.irreducibleSpace_groupZariski_freeGroup_fin_two`,
  `PaperLib.Group.not_t2Space_groupZariski_freeGroup_fin_two`,
  `PaperLib.Group.not_preirreducibleSpace_groupZariski_zmod_two`,
  `PaperLib.Group.irreducibleSpace_groupZariski_int`: positive and negative examples.

## References

* M. Hull and D. Osin, *Transitivity degrees of countable groups and acylindrical hyperbolicity*,
  Israel J. Math. **216** (2016), no. 1, 307–353, doi:10.1007/s11856-016-1411-9.
* D. Dikranjan and D. Toller, *Zariski topology and Markov topology on groups*, Topology Appl.
  **241** (2018), 115–144, doi:10.1016/j.topol.2018.03.025.
* A. V. Arhangel'skii and M. Tkachenko, *Topological Groups and Related Structures*, Atlantis
  Studies in Mathematics, Atlantis Press, 2008, doi:10.2991/978-94-91216-35-0.

## Tags

group Zariski topology, mixed-identity-free group, irreducible space, free product
-/

open scoped commutatorElement Monoid.Coprod

public section

namespace PaperLib

namespace GroupPolynomial

section MixedWord

variable {G : Type*} [Group G]

/-- Embed a group polynomial `p : GroupPolynomial G` into the mixed-word group
`G ∗ Multiplicative ℤ` by mapping each factor `(a, true)` to `inl a * mixedIdentityGen`, each
`(a, false)` to `inl a * mixedIdentityGen⁻¹`, and trailing with `inl p.last`. -/
def toMixedWord (p : GroupPolynomial G) : G ∗ Multiplicative ℤ :=
  (p.factors.map fun ab ↦
    Monoid.Coprod.inl ab.1 *
      (if ab.2 then PaperLib.Group.mixedIdentityGen else PaperLib.Group.mixedIdentityGen⁻¹)).prod *
    Monoid.Coprod.inl p.last

/-- Unfolding lemma for `PaperLib.GroupPolynomial.toMixedWord`. -/
theorem toMixedWord_def (p : GroupPolynomial G) :
    toMixedWord p =
      (p.factors.map fun ab ↦
        Monoid.Coprod.inl ab.1 *
          (if ab.2 then PaperLib.Group.mixedIdentityGen else
            PaperLib.Group.mixedIdentityGen⁻¹)).prod *
        Monoid.Coprod.inl p.last := by
  rw [toMixedWord]

/-- Evaluating `PaperLib.GroupPolynomial.toMixedWord` via `PaperLib.Group.mixedIdentityEval`
recovers `GroupPolynomial.eval`. -/
@[simp, grind =]
theorem eval_toMixedWord (p : GroupPolynomial G) (x : G) :
    PaperLib.Group.mixedIdentityEval (toMixedWord p) x = p.eval x := by
  rw [toMixedWord_def, PaperLib.Group.mixedIdentityEval_mul,
    PaperLib.Group.mixedIdentityEval_inl, _root_.GroupPolynomial.eval_def]
  congr 1
  have hfac : ∀ l : List (G × Bool),
      PaperLib.Group.mixedIdentityEval
        (l.map fun ab ↦
          Monoid.Coprod.inl ab.1 *
            (if ab.2 then PaperLib.Group.mixedIdentityGen else
              PaperLib.Group.mixedIdentityGen⁻¹)).prod x =
        _root_.GroupPolynomial.evalFactors x l := by
    intro l
    induction l with
    | nil => simp
    | cons ab rest ih =>
      rcases ab with ⟨a, b⟩
      rw [List.map_cons, List.prod_cons, PaperLib.Group.mixedIdentityEval_mul, ih]
      cases b <;> simp [mul_assoc]
  exact hfac p.factors

/-- If a group polynomial evaluates to a nonidentity element at some point, then its image
`PaperLib.GroupPolynomial.toMixedWord` is nontrivial in `G ∗ Multiplicative ℤ`. -/
theorem toMixedWord_ne_one_of_eval_ne_one {p : GroupPolynomial G} {x : G} (hx : p.eval x ≠ 1) :
    toMixedWord p ≠ 1 := by
  intro h1
  apply hx
  rw [← eval_toMixedWord, h1, PaperLib.Group.mixedIdentityEval_one]

end MixedWord

end GroupPolynomial

namespace Group

section CommutatorConjugation

universe u

private abbrev HullFactor (G : Type u) (b : Bool) : Type u :=
  bif b then G else ULift.{u} (Multiplicative ℤ)

private instance (priority := 10) instGroupHullFactor (G : Type u) [_root_.Group G] :
    ∀ b : Bool, _root_.Group (HullFactor G b)
  | true => ‹_root_.Group G›
  | false => (inferInstance : _root_.Group (ULift.{u} (Multiplicative ℤ)))

private def coprodEquivCoprodI (G : Type u) [_root_.Group G] :
    G ∗ Multiplicative ℤ ≃* Monoid.CoprodI (HullFactor G) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := HullFactor G) (i := true))
      ((Monoid.CoprodI.of (M := HullFactor G) (i := false)).comp
        (MulEquiv.ulift (α := Multiplicative ℤ)).symm.toMonoidHom))
    (Monoid.CoprodI.lift fun b ↦ match b with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr.comp (MulEquiv.ulift (α := Multiplicative ℤ)).toMonoidHom)
    (Monoid.Coprod.hom_ext
      (by ext a; simp)
      (by ext; simp [MulEquiv.ulift]))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by
      cases b <;> ext x <;> simp [MulEquiv.ulift])

private def zgen (k : ℤ) : ULift.{u} (Multiplicative ℤ) :=
  ⟨Multiplicative.ofAdd k⟩

private lemma zgen_eq_one_iff {k : ℤ} : zgen.{u} k = 1 ↔ k = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun z : ULift.{u} (Multiplicative ℤ) ↦ z.down.toAdd) h
    simpa [zgen, toAdd_one] using h1
  · rintro rfl
    ext
    simp [zgen]

private lemma zgen_inj {k₁ k₂ : ℤ} (h : zgen.{u} k₁ = zgen.{u} k₂) : k₁ = k₂ := by
  have h1 := congrArg (fun z : ULift.{u} (Multiplicative ℤ) ↦ z.down.toAdd) h
  simpa [zgen] using h1

private lemma zgen_ne_one {k : ℤ} (hk : k ≠ 0) : zgen.{u} k ≠ 1 :=
  mt zgen_eq_one_iff.mp hk

private lemma zgen_mul (k₁ k₂ : ℤ) : zgen.{u} k₁ * zgen.{u} k₂ = zgen.{u} (k₁ + k₂) := by
  ext
  change Multiplicative.ofAdd k₁ * Multiplicative.ofAdd k₂ = Multiplicative.ofAdd (k₁ + k₂)
  rw [← ofAdd_add]

private lemma zgen_inv (k : ℤ) : (zgen.{u} k)⁻¹ = zgen.{u} (-k) := by
  ext
  change (Multiplicative.ofAdd k)⁻¹ = Multiplicative.ofAdd (-k)
  rw [← ofAdd_neg]

private lemma eq_zgen_toAdd (h : ULift.{u} (Multiplicative ℤ)) :
    h = zgen.{u} h.down.toAdd := by
  ext
  simp [zgen]

private lemma exists_neWord_of_ne_one {G : Type u} [_root_.Group G]
    {w : Monoid.CoprodI (HullFactor G)} (hw : w ≠ 1) :
    ∃ (i j : Bool) (W : Monoid.CoprodI.NeWord (HullFactor G) i j), W.prod = w := by
  classical
  have hne : Monoid.CoprodI.Word.equiv w ≠ Monoid.CoprodI.Word.empty := by
    intro h
    apply hw
    calc
      w = (Monoid.CoprodI.Word.equiv).symm (Monoid.CoprodI.Word.equiv w) :=
        ((Monoid.CoprodI.Word.equiv).symm_apply_apply w).symm
      _ = Monoid.CoprodI.Word.empty.prod := by rw [h]; rfl
      _ = 1 := Monoid.CoprodI.Word.prod_empty
  obtain ⟨i, j, W, hW⟩ := Monoid.CoprodI.NeWord.of_word _ hne
  refine ⟨i, j, W, ?_⟩
  change W.toWord.prod = w
  rw [hW]
  exact (Monoid.CoprodI.Word.equiv).left_inv w

private lemma neWord_prod_ne_of_head?_ne {ι : Type*} {M : ι → Type*} [∀ i, _root_.Group (M i)]
    {i₁ j₁ i₂ j₂ : ι} (W₁ : Monoid.CoprodI.NeWord M i₁ j₁)
    (W₂ : Monoid.CoprodI.NeWord M i₂ j₂) (h : W₁.toList.head? ≠ W₂.toList.head?) :
    W₁.prod ≠ W₂.prod := by
  classical
  intro heq
  apply h
  have hword : W₁.toWord = W₂.toWord := by
    calc
      W₁.toWord = Monoid.CoprodI.Word.equiv W₁.prod :=
        ((Monoid.CoprodI.Word.equiv).apply_symm_apply W₁.toWord).symm
      _ = Monoid.CoprodI.Word.equiv W₂.prod := by rw [heq]
      _ = W₂.toWord := (Monoid.CoprodI.Word.equiv).apply_symm_apply W₂.toWord
  exact congrArg (fun u ↦ u.toList.head?) hword

private lemma neWord_inv_mulHead_inv_head_ne {ι : Type*} {M : ι → Type*}
    [∀ i, _root_.Group (M i)] {i j : ι} (W : Monoid.CoprodI.NeWord M i j) (x : M j)
    (hx : x * W.inv.head ≠ 1) (hij : i = j) (hhead : W.head ≠ hij ▸ x⁻¹) :
    (W.inv.mulHead x hx).inv.head ≠ hij ▸ x⁻¹ := by
  cases W with
  | singleton a ha =>
    simp only [Monoid.CoprodI.NeWord.inv, Monoid.CoprodI.NeWord.mulHead,
      Monoid.CoprodI.NeWord.replaceHead, Monoid.CoprodI.NeWord.singleton_head, mul_inv_rev,
      inv_inv]
    intro h
    apply ha
    have hax : a * x⁻¹ = x⁻¹ := h
    calc
      a = (a * x⁻¹) * x := by group
      _ = x⁻¹ * x := by rw [hax]
      _ = 1 := inv_mul_cancel x
  | append w₁ hne w₂ =>
    simpa [Monoid.CoprodI.NeWord.inv, Monoid.CoprodI.NeWord.mulHead,
      Monoid.CoprodI.NeWord.replaceHead] using hhead

private lemma exists_zgen_mul_ne_one (h : ULift.{u} (Multiplicative ℤ)) :
    ∃ y : ULift.{u} (Multiplicative ℤ), y ≠ 1 ∧ y * h ≠ 1 := by
  by_cases h1 : 1 + h.down.toAdd = 0
  · refine ⟨zgen.{u} 2, zgen_ne_one (by decide), ?_⟩
    rw [eq_zgen_toAdd h, zgen_mul]
    exact zgen_ne_one (by omega)
  · refine ⟨zgen.{u} 1, zgen_ne_one (by decide), ?_⟩
    rw [eq_zgen_toAdd h, zgen_mul]
    exact zgen_ne_one h1

private lemma exists_conj_neWord_false_false {G : Type u} [_root_.Group G]
    {i j : Bool} (V : Monoid.CoprodI.NeWord (HullFactor G) i j) :
    ∃ (t : Monoid.CoprodI (HullFactor G))
      (V' : Monoid.CoprodI.NeWord (HullFactor G) false false), V'.prod = t * V.prod * t⁻¹ := by
  classical
  cases i <;> cases j
  · exact ⟨1, V, by simp⟩
  · obtain ⟨y, hy, hyV⟩ := exists_zgen_mul_ne_one V.head
    refine ⟨Monoid.CoprodI.of (M := HullFactor G) (i := false) y,
      (V.mulHead y hyV).append (by decide)
        (Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false) y⁻¹
          (inv_ne_one.mpr hy)),
      ?_⟩
    simp [mul_assoc]
  · obtain ⟨y, hy, hyV⟩ := exists_zgen_mul_ne_one V.inv.head
    refine ⟨Monoid.CoprodI.of (M := HullFactor G) (i := false) y,
      (Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false) y hy).append
        (by decide) (V.inv.mulHead y hyV).inv,
      ?_⟩
    simp [mul_assoc]
  · have h1 : (zgen.{u} 1 : HullFactor G false) ≠ 1 := zgen_ne_one (by decide)
    refine ⟨Monoid.CoprodI.of (M := HullFactor G) (i := false) (zgen.{u} 1),
      ((Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false)
          (zgen.{u} 1) h1).append (by decide) V).append (by decide)
        (Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false)
          (zgen.{u} 1)⁻¹ (inv_ne_one.mpr h1)),
      ?_⟩
    simp [mul_assoc]

private def headZ {G : Type u} [_root_.Group G] :
    ∀ {i j : Bool}, Monoid.CoprodI.NeWord (HullFactor G) i j → ℤ
  | false, _, W => (W.head : ULift.{u} (Multiplicative ℤ)).down.toAdd
  | true, _, _ => 0

private def lastZ {G : Type u} [_root_.Group G] :
    ∀ {i j : Bool}, Monoid.CoprodI.NeWord (HullFactor G) i j → ℤ
  | _, false, W => (W.last : ULift.{u} (Multiplicative ℤ)).down.toAdd
  | _, true, _ => 0

private lemma zgen_inv_mul_head_ne_one {G : Type u} [_root_.Group G] {j : Bool}
    (W : Monoid.CoprodI.NeWord (HullFactor G) false j) {m : ℤ}
    (hm : ((headZ W).natAbs : ℤ) < m) :
    ((zgen.{u} m)⁻¹ : HullFactor G false) * W.head ≠ 1 := by
  rw [eq_zgen_toAdd W.head]
  change (zgen.{u} m)⁻¹ * zgen.{u} (headZ W) ≠ 1
  rw [zgen_inv, zgen_mul]
  exact zgen_ne_one (by omega)

private lemma head_ne_zgen {G : Type u} [_root_.Group G] {j : Bool}
    (W : Monoid.CoprodI.NeWord (HullFactor G) false j) {m : ℤ}
    (hm : ((headZ W).natAbs : ℤ) < m) :
    W.head ≠ (zgen.{u} m : HullFactor G false) := by
  intro heq
  have hp : headZ W = m := zgen_inj ((eq_zgen_toAdd W.head).symm.trans heq)
  omega

private lemma zgen_inv_mul_inv_head_ne_one {G : Type u} [_root_.Group G] {i : Bool}
    (W : Monoid.CoprodI.NeWord (HullFactor G) i false) {m : ℤ}
    (hm : ((lastZ W).natAbs : ℤ) < m) :
    ((zgen.{u} m)⁻¹ : HullFactor G false) * W.inv.head ≠ 1 := by
  rw [Monoid.CoprodI.NeWord.inv_head, eq_zgen_toAdd W.last]
  change (zgen.{u} m)⁻¹ * (zgen.{u} (lastZ W))⁻¹ ≠ 1
  rw [zgen_inv, zgen_inv, zgen_mul]
  exact zgen_ne_one (by omega)

private lemma exists_commutator_conj_ne_one_false_false {G : Type u} [_root_.Group G]
    [Nontrivial G] {iᵤ jᵤ : Bool} (Wᵤ : Monoid.CoprodI.NeWord (HullFactor G) iᵤ jᵤ)
    (V' : Monoid.CoprodI.NeWord (HullFactor G) false false) :
    ∃ d : Monoid.CoprodI (HullFactor G), ⁅Wᵤ.prod, d * V'.prod * d⁻¹⁆ ≠ 1 := by
  classical
  -- Step 1: Choose `a₀ ≠ 1` in `G` and `m` strictly exceeding the boundary `ℤ`-exponents of `Wᵤ`.
  obtain ⟨a₀, ha₀⟩ := exists_ne (1 : G)
  have ha₀' : (a₀ : HullFactor G true) ≠ 1 := ha₀
  have ha₀_inv : (a₀ : HullFactor G true)⁻¹ ≠ 1 := inv_ne_one.mpr ha₀'
  let sa₀ := Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := true) a₀ ha₀'
  let sa₀_inv := Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := true) a₀⁻¹ ha₀_inv
  let m : ℤ := 1 + (headZ Wᵤ).natAbs + (lastZ Wᵤ).natAbs
  have hm_ne : m ≠ 0 := by omega
  have hm_head : ((headZ Wᵤ).natAbs : ℤ) < m := by dsimp [m]; omega
  have hm_last : ((lastZ Wᵤ).natAbs : ℤ) < m := by dsimp [m]; omega
  -- Step 2: Buffer `V'` on both sides by `x^m * a₀` to obtain `W = d * V' * d⁻¹`.
  set xm : HullFactor G false := zgen.{u} m
  have hxm : xm ≠ 1 := zgen_ne_one hm_ne
  have hxm_inv : xm⁻¹ ≠ 1 := inv_ne_one.mpr hxm
  let sxm := Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false) xm hxm
  let sxm_inv := Monoid.CoprodI.NeWord.singleton (M := HullFactor G) (i := false) xm⁻¹ hxm_inv
  let W : Monoid.CoprodI.NeWord (HullFactor G) false false :=
    ((sxm.append (by decide) sa₀).append (by decide) V').append (by decide)
      (sa₀_inv.append (by decide) sxm_inv)
  let Winit : Monoid.CoprodI.NeWord (HullFactor G) false true :=
    ((sxm.append (by decide) sa₀).append (by decide) V').append (by decide) sa₀_inv
  let Wtail : Monoid.CoprodI.NeWord (HullFactor G) true false :=
    (sa₀.append (by decide) V').append (by decide) (sa₀_inv.append (by decide) sxm_inv)
  let d : Monoid.CoprodI (HullFactor G) :=
    Monoid.CoprodI.of (M := HullFactor G) (i := false) xm *
      Monoid.CoprodI.of (M := HullFactor G) (i := true) a₀
  have hd : W.prod = d * V'.prod * d⁻¹ := by
    simp [W, sxm, sa₀, sa₀_inv, sxm_inv, d, mul_assoc]
  have hinit : W.prod = Winit.prod * Monoid.CoprodI.of (M := HullFactor G) (i := false) xm⁻¹ := by
    simp [W, Winit, sxm, sa₀, sa₀_inv, sxm_inv, mul_assoc]
  have htail : W.prod = Monoid.CoprodI.of (M := HullFactor G) (i := false) xm * Wtail.prod := by
    simp [W, Wtail, sxm, sa₀, sa₀_inv, sxm_inv, mul_assoc]
  -- Step 3: Compare normal-form leading syllables of `Wᵤ * W` and `W * Wᵤ`.
  refine ⟨d, ?_⟩
  rw [← hd]
  intro h1
  have hmul : Wᵤ.prod * W.prod = W.prod * Wᵤ.prod := by
    rw [commutatorElement_def] at h1
    have h2 : (Wᵤ.prod * W.prod) * (W.prod * Wᵤ.prod)⁻¹ = 1 := by
      calc
        (Wᵤ.prod * W.prod) * (W.prod * Wᵤ.prod)⁻¹ = Wᵤ.prod * W.prod * Wᵤ.prod⁻¹ * W.prod⁻¹ := by
          group
        _ = 1 := h1
    exact mul_inv_eq_one.mp h2
  cases iᵤ <;> cases jᵤ
  · have hxm_Wᵤ : xm⁻¹ * Wᵤ.head ≠ 1 := zgen_inv_mul_head_ne_one Wᵤ hm_head
    have hxm_inv_Wᵤ : xm⁻¹ * Wᵤ.inv.head ≠ 1 := zgen_inv_mul_inv_head_ne_one Wᵤ hm_last
    have hxm_ne_head : Wᵤ.head ≠ xm := head_ne_zgen Wᵤ hm_head
    let L := Winit.append (by decide : true ≠ false) (Wᵤ.mulHead xm⁻¹ hxm_Wᵤ)
    let R := (Wᵤ.inv.mulHead xm⁻¹ hxm_inv_Wᵤ).inv.append (by decide : false ≠ true) Wtail
    have hL : L.prod = W.prod * Wᵤ.prod := by
      rw [Monoid.CoprodI.NeWord.append_prod, Monoid.CoprodI.NeWord.mulHead_prod, ← mul_assoc,
        ← hinit]
    have hR : R.prod = Wᵤ.prod * W.prod := by
      rw [Monoid.CoprodI.NeWord.append_prod, Monoid.CoprodI.NeWord.inv_prod,
        Monoid.CoprodI.NeWord.mulHead_prod, Monoid.CoprodI.NeWord.inv_prod, map_inv, mul_inv_rev,
        inv_inv, inv_inv, mul_assoc, ← htail]
    apply neWord_prod_ne_of_head?_ne R L ?_ (hR.trans (hmul.trans hL.symm))
    simp only [L, R, Monoid.CoprodI.NeWord.toList_head?, Monoid.CoprodI.NeWord.append_head,
      Winit, sxm, Monoid.CoprodI.NeWord.singleton_head, ne_eq, Option.some.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and]
    have hhead : Wᵤ.head ≠ (rfl : false = false) ▸ (xm⁻¹)⁻¹ := by
      simpa only [inv_inv] using hxm_ne_head
    simpa only [inv_inv] using neWord_inv_mulHead_inv_head_ne Wᵤ xm⁻¹ hxm_inv_Wᵤ rfl hhead
  · have hxm_Wᵤ : xm⁻¹ * Wᵤ.head ≠ 1 := zgen_inv_mul_head_ne_one Wᵤ hm_head
    have hxm_ne_head : Wᵤ.head ≠ xm := head_ne_zgen Wᵤ hm_head
    let L := Winit.append (by decide : true ≠ false) (Wᵤ.mulHead xm⁻¹ hxm_Wᵤ)
    let R := Wᵤ.append (by decide : true ≠ false) W
    have hL : L.prod = W.prod * Wᵤ.prod := by
      rw [Monoid.CoprodI.NeWord.append_prod, Monoid.CoprodI.NeWord.mulHead_prod, ← mul_assoc,
        ← hinit]
    have hR : R.prod = Wᵤ.prod * W.prod := Monoid.CoprodI.NeWord.append_prod
    apply neWord_prod_ne_of_head?_ne R L ?_ (hR.trans (hmul.trans hL.symm))
    simp only [L, R, Monoid.CoprodI.NeWord.toList_head?, Monoid.CoprodI.NeWord.append_head,
      Winit, sxm, Monoid.CoprodI.NeWord.singleton_head, ne_eq, Option.some.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and]
    exact hxm_ne_head
  · have hxm_inv_Wᵤ : xm⁻¹ * Wᵤ.inv.head ≠ 1 := zgen_inv_mul_inv_head_ne_one Wᵤ hm_last
    let L := W.append (by decide : false ≠ true) Wᵤ
    let R := (Wᵤ.inv.mulHead xm⁻¹ hxm_inv_Wᵤ).inv.append (by decide : false ≠ true) Wtail
    have hL : L.prod = W.prod * Wᵤ.prod := Monoid.CoprodI.NeWord.append_prod
    have hR : R.prod = Wᵤ.prod * W.prod := by
      rw [Monoid.CoprodI.NeWord.append_prod, Monoid.CoprodI.NeWord.inv_prod,
        Monoid.CoprodI.NeWord.mulHead_prod, Monoid.CoprodI.NeWord.inv_prod, map_inv, mul_inv_rev,
        inv_inv, inv_inv, mul_assoc, ← htail]
    apply neWord_prod_ne_of_head?_ne R L (by simp) (hR.trans (hmul.trans hL.symm))
  · let L := W.append (by decide : false ≠ true) Wᵤ
    let R := Wᵤ.append (by decide : true ≠ false) W
    have hL : L.prod = W.prod * Wᵤ.prod := Monoid.CoprodI.NeWord.append_prod
    have hR : R.prod = Wᵤ.prod * W.prod := Monoid.CoprodI.NeWord.append_prod
    apply neWord_prod_ne_of_head?_ne R L (by simp) (hR.trans (hmul.trans hL.symm))

/-- In any nontrivial group $G$, two nontrivial mixed words $u, v \in G ∗ \mathbb{Z}$ admit a
conjugate commutator `⁅u, c * v * c⁻¹⁆` that remains nontrivial in $G ∗ \mathbb{Z}$. -/
theorem exists_commutator_conj_ne_one {G : Type u} [_root_.Group G] [Nontrivial G]
    {u v : G ∗ Multiplicative ℤ} (hu : u ≠ 1) (hv : v ≠ 1) :
    ∃ c : G ∗ Multiplicative ℤ, ⁅u, c * v * c⁻¹⁆ ≠ 1 := by
  classical
  let φ : G ∗ Multiplicative ℤ ≃* Monoid.CoprodI (HullFactor G) := coprodEquivCoprodI G
  have hu' : φ u ≠ 1 := fun h ↦ hu (φ.injective (h.trans (map_one φ).symm))
  have hv' : φ v ≠ 1 := fun h ↦ hv (φ.injective (h.trans (map_one φ).symm))
  obtain ⟨iᵤ, jᵤ, Wᵤ, hWᵤ⟩ := exists_neWord_of_ne_one hu'
  obtain ⟨iᵥ, jᵥ, V, hV⟩ := exists_neWord_of_ne_one hv'
  obtain ⟨t, V', hV'⟩ := exists_conj_neWord_false_false V
  obtain ⟨d, hd⟩ := exists_commutator_conj_ne_one_false_false Wᵤ V'
  refine ⟨φ.symm (d * t), ?_⟩
  intro h1
  apply hd
  have hmap : φ ⁅u, φ.symm (d * t) * v * (φ.symm (d * t))⁻¹⁆ = 1 := by
    rw [h1, map_one]
  have hconj : d * t * V.prod * (d * t)⁻¹ = d * V'.prod * d⁻¹ := by
    rw [hV']
    group
  have hcomm : φ ⁅u, φ.symm (d * t) * v * (φ.symm (d * t))⁻¹⁆ = ⁅Wᵤ.prod, d * V'.prod * d⁻¹⁆ := by
    simp only [commutatorElement_def, map_mul, map_inv, MulEquiv.apply_symm_apply]
    rw [← hWᵤ, ← hV, hconj]
  exact hcomm ▸ hmap

/-- In any nontrivial group $G$, every nonempty finite list of nontrivial words in
$G ∗ \mathbb{Z}$ is dominated by a single nontrivial word `w₀ ≠ 1` whose nonvanishing under
`PaperLib.Group.mixedIdentityEval` implies nonvanishing for every word in the list. -/
theorem exists_dominating_mixedWord {G : Type u} [_root_.Group G] [Nontrivial G]
    (l : List (G ∗ Multiplicative ℤ)) (hl_ne : l ≠ []) (hl : ∀ w ∈ l, w ≠ 1) :
    ∃ w₀ : G ∗ Multiplicative ℤ,
      w₀ ≠ 1 ∧ ∀ g : G, mixedIdentityEval w₀ g ≠ 1 → ∀ w ∈ l, mixedIdentityEval w g ≠ 1 := by
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons u rest ih =>
    have hu : u ≠ 1 := hl u List.mem_cons_self
    cases rest with
    | nil =>
      refine ⟨u, hu, fun g hg w hw ↦ ?_⟩
      rw [List.mem_singleton.mp hw]
      exact hg
    | cons v tail =>
      have hrest_ne : v :: tail ≠ [] := List.cons_ne_nil v tail
      have hrest : ∀ w ∈ v :: tail, w ≠ 1 := fun w hw ↦ hl w (List.mem_cons_of_mem u hw)
      obtain ⟨w₁, hw₁_ne, hw₁⟩ := ih hrest_ne hrest
      obtain ⟨c, hc⟩ := exists_commutator_conj_ne_one hu hw₁_ne
      refine ⟨⁅u, c * w₁ * c⁻¹⁆, hc, fun g hg w hw ↦ ?_⟩
      have hu_g : mixedIdentityEval u g ≠ 1 := by
        intro h1
        apply hg
        simp [h1]
      have hw₁_g : mixedIdentityEval w₁ g ≠ 1 := by
        intro h1
        apply hg
        simp [h1]
      rcases List.mem_cons.mp hw with rfl | hw_rest
      · exact hu_g
      · exact hw₁ g hw₁_g w hw_rest

end CommutatorConjugation

section MixedIdentityFreeIrreducibility

universe u

/-- Every finite list of nontrivial mixed words in a mixed-identity-free group admits a
simultaneous non-root. -/
theorem IsMixedIdentityFree.exists_forall_mixedIdentityEval_ne_one
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G]
    (l : List (G ∗ Multiplicative ℤ)) (hl : ∀ w ∈ l, w ≠ 1) :
    ∃ g : G, ∀ w ∈ l, mixedIdentityEval w g ≠ 1 := by
  by_cases hl_ne : l = []
  · subst hl_ne
    exact ⟨1, by simp⟩
  · have : Nontrivial G := IsMixedIdentityFree.nontrivial
    obtain ⟨w₀, hw₀_ne, hw₀⟩ := exists_dominating_mixedWord l hl_ne hl
    obtain ⟨g, hg⟩ := IsMixedIdentityFree.exists_eval_ne_one hw₀_ne
    exact ⟨g, hw₀ g hg⟩

/-- Every finite list of non-vanishing group polynomials over a mixed-identity-free group admits a
simultaneous non-root. -/
theorem IsMixedIdentityFree.exists_forall_groupPolynomial_eval_ne_one
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G]
    (ps : List (GroupPolynomial G)) (hps : ∀ p ∈ ps, ∃ x : G, p.eval x ≠ 1) :
    ∃ g : G, ∀ p ∈ ps, p.eval g ≠ 1 := by
  let l : List (G ∗ Multiplicative ℤ) := ps.map PaperLib.GroupPolynomial.toMixedWord
  have hl : ∀ w ∈ l, w ≠ 1 := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    obtain ⟨x, hx⟩ := hps p hp
    exact PaperLib.GroupPolynomial.toMixedWord_ne_one_of_eval_ne_one hx
  obtain ⟨g, hg⟩ := IsMixedIdentityFree.exists_forall_mixedIdentityEval_ne_one l hl
  refine ⟨g, fun p hp ↦ ?_⟩
  rw [← PaperLib.GroupPolynomial.eval_toMixedWord]
  exact hg (PaperLib.GroupPolynomial.toMixedWord p) (List.mem_map.mpr ⟨p, hp, rfl⟩)

private lemma exists_groupPolynomials_of_isOpen_groupZariski {G : Type*} [_root_.Group G] :
    ∀ U : Set G, TopologicalSpace.GenerateOpen (groupZariskiSubbasis G) U →
      ∀ x₀ ∈ U, ∃ ps : List (GroupPolynomial G),
        (∀ p ∈ ps, p.eval x₀ ≠ 1) ∧ ∀ x : G, (∀ p ∈ ps, p.eval x ≠ 1) → x ∈ U := by
  intro U hU
  induction hU with
  | basic V hV =>
    intro x₀ hx₀
    rcases hV with ⟨p, rfl⟩
    refine ⟨[p], fun q hq ↦ ?_, fun x hx ↦ ?_⟩
    · rw [List.mem_singleton.mp hq]
      exact hx₀
    · exact hx p List.mem_cons_self
  | univ =>
    intro _ _
    exact ⟨[], by simp, fun _ _ ↦ Set.mem_univ _⟩
  | inter A B _ _ ihA ihB =>
    rintro x₀ ⟨hx₀A, hx₀B⟩
    obtain ⟨psA, hpsA₀, hpsA⟩ := ihA x₀ hx₀A
    obtain ⟨psB, hpsB₀, hpsB⟩ := ihB x₀ hx₀B
    refine ⟨psA ++ psB, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · rcases List.mem_append.mp hp with hpA | hpB
      · exact hpsA₀ p hpA
      · exact hpsB₀ p hpB
    · exact ⟨hpsA x fun p hp ↦ hx p (List.mem_append_left _ hp),
        hpsB x fun p hp ↦ hx p (List.mem_append_right _ hp)⟩
  | sUnion S _ ih =>
    rintro x₀ ⟨V, hVS, hx₀V⟩
    obtain ⟨ps, hps₀, hps⟩ := ih V hVS x₀ hx₀V
    exact ⟨ps, hps₀, fun x hx ↦ ⟨V, hVS, hps x hx⟩⟩

/-- For every mixed-identity-free group $G$, `groupZariskiTopology G` is preirreducible. -/
theorem IsMixedIdentityFree.preirreducibleSpace_groupZariski
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G] :
    @PreirreducibleSpace G (groupZariskiTopology G) := by
  let : TopologicalSpace G := groupZariskiTopology G
  refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ ↦ ?_
  rw [groupZariskiTopology_def] at hU hV
  obtain ⟨ps₁, hps₁₀, hps₁⟩ := exists_groupPolynomials_of_isOpen_groupZariski U hU x₀ hx₀
  obtain ⟨ps₂, hps₂₀, hps₂⟩ := exists_groupPolynomials_of_isOpen_groupZariski V hV y₀ hy₀
  have hps : ∀ p ∈ ps₁ ++ ps₂, ∃ z : G, p.eval z ≠ 1 := by
    intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact ⟨x₀, hps₁₀ p hp₁⟩
    · exact ⟨y₀, hps₂₀ p hp₂⟩
  obtain ⟨g, hg⟩ := IsMixedIdentityFree.exists_forall_groupPolynomial_eval_ne_one (ps₁ ++ ps₂) hps
  refine ⟨g, hps₁ g fun p hp ↦ hg p (List.mem_append_left _ hp),
    hps₂ g fun p hp ↦ hg p (List.mem_append_right _ hp)⟩

/-- For every mixed-identity-free group $G$, `groupZariskiTopology G` is an irreducible
topological space. -/
theorem IsMixedIdentityFree.irreducibleSpace_groupZariski
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G] :
    @IrreducibleSpace G (groupZariskiTopology G) :=
  @IrreducibleSpace.mk G (groupZariskiTopology G)
    IsMixedIdentityFree.preirreducibleSpace_groupZariski ⟨1⟩

/-- Every nonempty Zariski-open subset of a mixed-identity-free group is Zariski-dense. -/
theorem IsMixedIdentityFree.isOpen_dense_groupZariski
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G] {U : Set G}
    (hU : @IsOpen G (groupZariskiTopology G) U) (hne : U.Nonempty) :
    @Dense G (groupZariskiTopology G) U :=
  @IsOpen.dense G (groupZariskiTopology G) U
    IsMixedIdentityFree.preirreducibleSpace_groupZariski hU hne

/-- The group Zariski topology on any mixed-identity-free group is never Hausdorff. -/
theorem IsMixedIdentityFree.not_t2Space_groupZariski
    {G : Type u} [_root_.Group G] [IsMixedIdentityFree G] :
    ¬ @T2Space G (groupZariskiTopology G) := by
  intro ht2
  let : TopologicalSpace G := groupZariskiTopology G
  have : PreirreducibleSpace G := IsMixedIdentityFree.preirreducibleSpace_groupZariski
  have : Nontrivial G := IsMixedIdentityFree.nontrivial
  exact not_preirreducible_nontrivial_t2 G

end MixedIdentityFreeIrreducibility

section Examples

/-- Every nontrivial finite group fails preirreducibility in its group Zariski topology (since
`groupZariskiTopology G` is $T_1$, hence discrete on a finite space, hence Hausdorff). -/
theorem not_preirreducibleSpace_groupZariski_of_finite {G : Type*} [_root_.Group G] [Finite G]
    [Nontrivial G] : ¬ @PreirreducibleSpace G (groupZariskiTopology G) := by
  intro hpre
  let : TopologicalSpace G := groupZariskiTopology G
  have : T1Space G := t1Space_groupZariski
  have : DiscreteTopology G := Finite.instDiscreteTopology
  exact not_preirreducible_nontrivial_t2 G

/-- The free group of rank $2$ has an irreducible group Zariski topology. -/
theorem irreducibleSpace_groupZariski_freeGroup_fin_two :
    @IrreducibleSpace (FreeGroup (Fin 2)) (groupZariskiTopology (FreeGroup (Fin 2))) :=
  IsMixedIdentityFree.irreducibleSpace_groupZariski

/-- The group Zariski topology on the free group of rank $2$ is not Hausdorff. -/
theorem not_t2Space_groupZariski_freeGroup_fin_two :
    ¬ @T2Space (FreeGroup (Fin 2)) (groupZariskiTopology (FreeGroup (Fin 2))) :=
  IsMixedIdentityFree.not_t2Space_groupZariski

/-- The finite group `Multiplicative (ZMod 2)` fails Zariski preirreducibility. -/
theorem not_preirreducibleSpace_groupZariski_zmod_two :
    ¬ @PreirreducibleSpace (Multiplicative (ZMod 2))
      (groupZariskiTopology (Multiplicative (ZMod 2))) :=
  not_preirreducibleSpace_groupZariski_of_finite

/-- `Multiplicative ℤ` has an irreducible group Zariski topology (every Zariski-open subset is
empty or cofinite), separating the converse of
`PaperLib.Group.IsMixedIdentityFree.irreducibleSpace_groupZariski` since
`¬ PaperLib.Group.IsMixedIdentityFree (Multiplicative ℤ)`. -/
theorem irreducibleSpace_groupZariski_int :
    @IrreducibleSpace (Multiplicative ℤ) (groupZariskiTopology (Multiplicative ℤ)) := by
  have hpre :
      @PreirreducibleSpace (Multiplicative ℤ) (groupZariskiTopology (Multiplicative ℤ)) := by
    let : TopologicalSpace (Multiplicative ℤ) := groupZariskiTopology (Multiplicative ℤ)
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩ ↦ ?_
    rw [groupZariskiTopology_def] at hU hV
    obtain ⟨ps₁, hps₁₀, hps₁⟩ := exists_groupPolynomials_of_isOpen_groupZariski U hU x₀ hx₀
    obtain ⟨ps₂, hps₂₀, hps₂⟩ := exists_groupPolynomials_of_isOpen_groupZariski V hV y₀ hy₀
    have hfin : (⋃ p ∈ ps₁ ++ ps₂, {x : Multiplicative ℤ | p.eval x = 1}).Finite := by
      refine (ps₁ ++ ps₂).finite_toSet.biUnion fun p hp ↦ ?_
      obtain ⟨a, k, _, hnorm⟩ := p.exists_commGroup_normalForm
      by_cases hk : k = 0
      · have ha : a ≠ 1 := by
          rcases List.mem_append.mp hp with hp₁ | hp₂
          · simpa [hnorm x₀, hk] using hps₁₀ p hp₁
          · simpa [hnorm y₀, hk] using hps₂₀ p hp₂
        have hemp : {x : Multiplicative ℤ | p.eval x = 1} = ∅ := by
          ext x
          simp [hnorm x, hk, ha]
        rw [hemp]
        exact Set.finite_empty
      · have hsub : {x : Multiplicative ℤ | p.eval x = 1}.Subsingleton := by
          intro x hx y hy
          simp only [Set.mem_ofPred_eq, hnorm] at hx hy
          have hpow : x ^ k = y ^ k := mul_left_cancel (hx.trans hy.symm)
          have hadd : k * Multiplicative.toAdd x = k * Multiplicative.toAdd y := by
            have := congrArg Multiplicative.toAdd hpow
            simpa [toAdd_zpow, smul_eq_mul] using this
          exact Multiplicative.toAdd.injective (mul_left_cancel₀ hk hadd)
        exact hsub.finite
    obtain ⟨g, hg⟩ := hfin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and,
      Set.mem_ofPred_eq] at hg
    refine ⟨g, hps₁ g fun p hp ↦ hg p (List.mem_append_left _ hp),
      hps₂ g fun p hp ↦ hg p (List.mem_append_right _ hp)⟩
  exact @IrreducibleSpace.mk (Multiplicative ℤ) (groupZariskiTopology (Multiplicative ℤ))
    hpre ⟨1⟩

end Examples

end Group

end PaperLib

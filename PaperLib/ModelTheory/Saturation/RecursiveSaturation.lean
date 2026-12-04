/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.Arithmetic.NonstandardModel
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Saturation.KappaOneStep

import Mathlib.ModelTheory.Skolem
import PaperLib.ModelTheory.Saturation.KappaSaturatedExtension

/-!
# Recursive Partial Types and Recursively Saturated Structures

This module develops recursive partial types (`FirstOrder.Language.IsRecursiveType`) and
recursively saturated first-order structures (`FirstOrder.Language.IsRecursivelySaturated`) over
effective first-order languages (`FirstOrder.Language.ComputableLanguage`), unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Recursive partial types $p \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n)$
  and closure under finiteness, empty sets, unions, intersections, and finite insertions.
- Preservation and reflection of finite satisfiability along elementary embeddings for arbitrary
  finite variable tuples
  (`FirstOrder.Language.ElementaryEmbedding.isFinitelySatisfiableOver_comp_iff`), isomorphism
  invariance of recursive saturation (`FirstOrder.Language.Equiv.isRecursivelySaturated_iff`), full
  finite-tuple type realization in $\aleph_0$-saturated structures
  (`FirstOrder.Language.IsLambdaSaturated.exists_realize_fin_of_isFinitelySatisfiableOver`), and
  the implications from $\aleph_0$-saturation, saturation, and finiteness to recursive saturation.
- Barwise–Schlipf existence of countable recursively saturated elementary extensions for every
  countable structure over a computable language
  (`FirstOrder.Language.exists_countable_recursivelySaturated_extension`).
- Non-recursive-saturation of the standard model $\mathbb{N}$ in `FirstOrder.Language.arithmetic`
  (`FirstOrder.Arithmetic.not_isRecursivelySaturated_nat`), automatic nonstandardness of every
  recursively saturated model of $\mathsf{PA}^-$
  (`FirstOrder.Arithmetic.not_surjective_standardEmbedding_of_isRecursivelySaturated`), and
  existence of countable nonstandard recursively saturated models of `trueArithmetic` and
  `peanoTheory` (`FirstOrder.Arithmetic.exists_countable_recursivelySaturated_model_peanoTheory`).

## Main definitions

* `FirstOrder.Language.IsRecursiveType`: recursive partial type predicate via computability of the
  set of Gödel codes under `FirstOrder.Language.encodeFormula`.
* `FirstOrder.Language.IsRecursivelySaturated`: recursive saturation predicate requiring realization
  of all finitely satisfiable recursive partial types over finite parameter tuples.

## Main results

* `FirstOrder.Language.isRecursiveType_def`, `FirstOrder.Language.isRecursiveType_iff`,
  `FirstOrder.Language.isRecursiveType_empty`, `FirstOrder.Language.IsRecursiveType.of_finite`,
  `FirstOrder.Language.IsRecursiveType.union`, `FirstOrder.Language.IsRecursiveType.inter`,
  `FirstOrder.Language.IsRecursiveType.insert`: definitional unfolding and Boolean/finite closure
  properties of recursive partial types.
* `FirstOrder.Language.isRecursivelySaturated_def`,
  `FirstOrder.Language.isRecursivelySaturated_iff`,
  `FirstOrder.Language.IsRecursivelySaturated.realize_fin`,
  `FirstOrder.Language.IsRecursivelySaturated.realize_fin_of_singleton`: characterization and
  tuple-realization projections for recursively saturated structures.
* `FirstOrder.Language.ElementaryEmbedding.isFinitelySatisfiableOver_comp_iff`,
  `FirstOrder.Language.Equiv.isRecursivelySaturated_iff`,
  `FirstOrder.Language.IsLambdaSaturated.exists_realize_fin_of_isFinitelySatisfiableOver`,
  `FirstOrder.Language.IsLambdaSaturated.isRecursivelySaturated`,
  `FirstOrder.Language.IsSaturated.isRecursivelySaturated`,
  `FirstOrder.Language.IsRecursivelySaturated.of_finite`: elementary transfer, isomorphism
  invariance, and implications from $\aleph_0$-saturation, saturation, and finiteness.
* `FirstOrder.Language.exists_countable_recursivelySaturated_extension`: Barwise–Schlipf existence
  of countable recursively saturated elementary extensions.
* `FirstOrder.Arithmetic.not_isRecursivelySaturated_nat`,
  `FirstOrder.Arithmetic.not_surjective_standardEmbedding_of_isRecursivelySaturated`,
  `FirstOrder.Arithmetic.exists_countable_recursivelySaturated_model_peanoTheory`: failure of
  recursive saturation for $\mathbb{N}$ and countable recursively saturated nonstandard models of
  arithmetic.

## References

* J. Barwise and J. Schlipf, *An introduction to recursively saturated and resplendent models*,
  J. Symbolic Logic **41** (1976), 531–536, `doi:10.1017/s0022481200051604`.
* R. Kaye, *Models of Peano Arithmetic*, Oxford University Press, 1991,
  `doi:10.1093/oso/9780198532132.001.0001`.
* W. Hodges, *Model Theory*, Cambridge University Press, 1993,
  `doi:10.1017/cbo9780511551574`, ISBN `978-0-521-30442-9`.
* C. C. Chang and H. J. Keisler, *Model Theory*, North-Holland, 1966.

## Tags

model theory, recursive saturation, recursive types, Barwise-Schlipf, Peano arithmetic
-/

public section

open Cardinal FirstOrder FirstOrder.Language Set

namespace FirstOrder.Language

/-! ### 1. Recursive Partial Types and Closure Properties -/

section RecursiveTypes

/-- A partial type $p \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n)$ over a
computable first-order language $L$ is *recursive* (`FirstOrder.Language.IsRecursiveType`) if its
set of Gödel codes
$\{c \in \mathbb{N} \mid \exists \varphi \in p,\, \ulcorner\varphi\urcorner = c\}$ under
`FirstOrder.Language.encodeFormula` is a computable predicate on $\mathbb{N}$. -/
@[expose] def IsRecursiveType (L : Language.{0, 0}) [ComputableLanguage L] {m n : ℕ}
    (p : Set (L.Formula (Fin m ⊕ Fin n))) : Prop :=
  ComputablePred fun c : ℕ ↦ ∃ φ ∈ p, encodeFormula φ = c

/-- Definitional equation unfolding `FirstOrder.Language.IsRecursiveType`. -/
theorem isRecursiveType_def (L : Language.{0, 0}) [ComputableLanguage L] {m n : ℕ}
    (p : Set (L.Formula (Fin m ⊕ Fin n))) :
    L.IsRecursiveType p = ComputablePred (fun c : ℕ ↦ ∃ φ ∈ p, encodeFormula φ = c) := by
  rfl

/-- Characterization of `FirstOrder.Language.IsRecursiveType` via Gödel-code computability. -/
@[simp, grind =]
theorem isRecursiveType_iff {L : Language.{0, 0}} [ComputableLanguage L] {m n : ℕ}
    {p : Set (L.Formula (Fin m ⊕ Fin n))} :
    L.IsRecursiveType p ↔ ComputablePred fun c : ℕ ↦ ∃ φ ∈ p, encodeFormula φ = c := by
  rfl

private lemma computablePred_mem_list (l : List ℕ) :
    ComputablePred fun c : ℕ ↦ c ∈ l := by
  have hmem : Primrec fun c : ℕ ↦ l.foldr (fun q acc ↦ decide (c = q) || acc) false :=
    Primrec.list_foldr (Primrec.const l) (Primrec.const false)
      (Primrec.or.comp (Primrec.eq.decide.comp Primrec.fst
        (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  have hiff : ∀ (l' : List ℕ) (c : ℕ),
      (l'.foldr (fun q acc ↦ decide (c = q) || acc) false = true) ↔ c ∈ l' := by
    intro l' c
    induction l' with
    | nil => simp
    | cons _ _ ih => simp [ih]
  exact (Computable.computablePred (p := fun c : ℕ ↦
      (l.foldr (fun q acc ↦ decide (c = q) || acc) false) = true)
    (hmem.to_comp.of_eq fun _ ↦ by simp)).of_eq (hiff l)

private lemma computablePred_or {p q : ℕ → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun c ↦ p c ∨ q c := by
  classical
  exact Computable.computablePred <|
    (Primrec.or.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

private lemma computablePred_and {p q : ℕ → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun c ↦ p c ∧ q c := by
  classical
  exact Computable.computablePred <|
    (Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun _ ↦ by simp

/-- Every finite set of formulas $s \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus
\mathrm{Fin}\,n)$ over a computable language $L$ is a recursive partial type. -/
theorem IsRecursiveType.of_finite {L : Language.{0, 0}} [ComputableLanguage L] {m n : ℕ}
    {s : Set (L.Formula (Fin m ⊕ Fin n))} (hs : s.Finite) :
    L.IsRecursiveType s := by
  classical
  rw [isRecursiveType_iff]
  refine (computablePred_mem_list (hs.toFinset.toList.map encodeFormula)).of_eq fun c ↦ ?_
  simp only [List.mem_map, Finset.mem_toList, Set.Finite.mem_toFinset]

/-- The empty partial type $\emptyset \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus
\mathrm{Fin}\,n)$ is recursive. -/
theorem isRecursiveType_empty (L : Language.{0, 0}) [ComputableLanguage L] {m n : ℕ} :
    L.IsRecursiveType (∅ : Set (L.Formula (Fin m ⊕ Fin n))) :=
  IsRecursiveType.of_finite Set.finite_empty

/-- The binary union of two recursive partial types is recursive. -/
theorem IsRecursiveType.union {L : Language.{0, 0}} [ComputableLanguage L] {m n : ℕ}
    {p q : Set (L.Formula (Fin m ⊕ Fin n))}
    (hp : L.IsRecursiveType p) (hq : L.IsRecursiveType q) :
    L.IsRecursiveType (p ∪ q) := by
  rw [isRecursiveType_iff] at hp hq ⊢
  refine (computablePred_or hp hq).of_eq fun c ↦ ?_
  simp only [Set.mem_union, or_and_right, exists_or]

/-- The binary intersection of two recursive partial types is recursive. -/
theorem IsRecursiveType.inter {L : Language.{0, 0}} [ComputableLanguage L] {m n : ℕ}
    {p q : Set (L.Formula (Fin m ⊕ Fin n))}
    (hp : L.IsRecursiveType p) (hq : L.IsRecursiveType q) :
    L.IsRecursiveType (p ∩ q) := by
  rw [isRecursiveType_iff] at hp hq ⊢
  refine (computablePred_and hp hq).of_eq fun c ↦ ?_
  refine ⟨fun ⟨⟨φ₁, h₁, he₁⟩, ⟨φ₂, h₂, he₂⟩⟩ ↦ ?_,
    fun ⟨φ, ⟨h₁, h₂⟩, he⟩ ↦ ⟨⟨φ, h₁, he⟩, ⟨φ, h₂, he⟩⟩⟩
  obtain rfl : φ₁ = φ₂ := encodeFormula_injective (he₁.trans he₂.symm)
  exact ⟨φ₁, ⟨h₁, h₂⟩, he₁⟩

/-- Inserting a single formula into a recursive partial type preserves recursiveness. -/
theorem IsRecursiveType.insert {L : Language.{0, 0}} [ComputableLanguage L] {m n : ℕ}
    {p : Set (L.Formula (Fin m ⊕ Fin n))} (hp : L.IsRecursiveType p)
    (φ : L.Formula (Fin m ⊕ Fin n)) :
    L.IsRecursiveType (insert φ p) := by
  rw [Set.insert_eq]
  exact (IsRecursiveType.of_finite (Set.finite_singleton φ)).union hp

end RecursiveTypes

/-! ### 2. Recursive Saturation, Elementary Transfer, and $\aleph_0$-Saturation -/

section RecursiveSaturationBasic

universe u v w w'

private lemma realize_foldr_inf_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type*} (l : List (L.Formula α)) (v : α → M) :
    (l.foldr (· ⊓ ·) ⊤).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp
  | cons ψ tl ih => simp [Formula.realize_inf, ih]

private lemma exists_realize_finset_iff_iExs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {I J : Type*} [Finite J] (b : I → M) (s : Finset (L.Formula (I ⊕ J))) :
    (∃ x : J → M, ∀ φ ∈ s, φ.Realize (Sum.elim b x)) ↔
      ((s.toList.foldr (· ⊓ ·) ⊤).iExs J).Realize b := by
  rw [Formula.realize_iExs]
  refine exists_congr fun x ↦ ?_
  rw [realize_foldr_inf_iff]
  exact forall_congr' fun φ ↦ imp_congr_left Finset.mem_toList.symm

/-- Along any elementary embedding $e : M \hookrightarrow_e N$, a partial type
$p \subseteq L.\mathrm{Formula}\,(I \oplus J)$ in a `Finite` variable index type $J$ is finitely
satisfiable over $e \circ a$ in $N$ if and only if $p$ is finitely satisfiable over $a$ in $M$. -/
theorem ElementaryEmbedding.isFinitelySatisfiableOver_comp_iff {L : Language.{u, v}}
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    {I J : Type*} [Finite J] (a : I → M) (p : Set (L.Formula (I ⊕ J))) :
    L.IsFinitelySatisfiableOver (e ∘ a) p ↔ L.IsFinitelySatisfiableOver a p := by
  simp only [isFinitelySatisfiableOver_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [exists_realize_finset_iff_iExs (e ∘ a) s, exists_realize_finset_iff_iExs a s]
  exact e.map_formula ((s.toList.foldr (· ⊓ ·) ⊤).iExs J) a

/-- An $L$-structure $M$ over a computable language $L$ is *recursively saturated*
(`FirstOrder.Language.IsRecursivelySaturated`) if every finitely satisfiable recursive partial type
$p \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n)$ over any finite parameter
tuple $a : \mathrm{Fin}\,m \to M$ ($m, n \in \mathbb{N}$) is realized in $M$. -/
@[expose] def IsRecursivelySaturated (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] : Prop :=
  ∀ (m n : ℕ) (a : Fin m → M) (p : Set (L.Formula (Fin m ⊕ Fin n))),
    L.IsRecursiveType p → L.IsFinitelySatisfiableOver a p →
      ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x)

/-- Definitional equation unfolding `FirstOrder.Language.IsRecursivelySaturated`. -/
theorem isRecursivelySaturated_def (L : Language.{0, 0}) [ComputableLanguage L]
    (M : Type w) [L.Structure M] :
    L.IsRecursivelySaturated M =
      (∀ (m n : ℕ) (a : Fin m → M) (p : Set (L.Formula (Fin m ⊕ Fin n))),
        L.IsRecursiveType p → L.IsFinitelySatisfiableOver a p →
          ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x)) := by
  rfl

/-- Characterization of `FirstOrder.Language.IsRecursivelySaturated` via finite-tuple
realization. -/
@[grind =]
theorem isRecursivelySaturated_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] :
    L.IsRecursivelySaturated M ↔
      ∀ (m n : ℕ) (a : Fin m → M) (p : Set (L.Formula (Fin m ⊕ Fin n))),
        L.IsRecursiveType p → L.IsFinitelySatisfiableOver a p →
          ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x) := by
  rfl

/-- Realization of a finitely satisfiable recursive $n$-type over a finite parameter tuple
$a : \mathrm{Fin}\,m \to M$ in a recursively saturated structure $M$. -/
theorem IsRecursivelySaturated.realize_fin {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] (hsat : L.IsRecursivelySaturated M) {m n : ℕ}
    (a : Fin m → M) (p : Set (L.Formula (Fin m ⊕ Fin n)))
    (hrec : L.IsRecursiveType p) (hfin : L.IsFinitelySatisfiableOver a p) :
    ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x) :=
  hsat m n a p hrec hfin

/-- Single-parameter specialization of `FirstOrder.Language.IsRecursivelySaturated`: any recursive
$n$-type $p \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,1 \oplus \mathrm{Fin}\,n)$ finitely
satisfiable over `![a]` is realized over `![a]` in a recursively saturated structure $M$. -/
theorem IsRecursivelySaturated.realize_fin_of_singleton {L : Language.{0, 0}}
    [ComputableLanguage L] {M : Type w} [L.Structure M] (hsat : L.IsRecursivelySaturated M)
    {n : ℕ} (a : M) (p : Set (L.Formula (Fin 1 ⊕ Fin n)))
    (hrec : L.IsRecursiveType p) (hfin : L.IsFinitelySatisfiableOver ![a] p) :
    ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim ![a] x) :=
  hsat 1 n ![a] p hrec hfin

private lemma isRecursivelySaturated_of_equiv {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (f : M ≃[L] N)
    (hM : L.IsRecursivelySaturated M) : L.IsRecursivelySaturated N := by
  intro m n b p hrec hfin
  have hb : (f.toElementaryEmbedding ∘ (f.symm ∘ b)) = b := funext fun i ↦ f.apply_symm_apply _
  rw [← hb] at hfin
  have hfinM : L.IsFinitelySatisfiableOver (f.symm ∘ b) p :=
    (f.toElementaryEmbedding.isFinitelySatisfiableOver_comp_iff (f.symm ∘ b) p).mp hfin
  obtain ⟨x, hx⟩ := hM m n (f.symm ∘ b) p hrec hfinM
  refine ⟨f ∘ x, fun φ hφ ↦ ?_⟩
  have hsum : Sum.elim b (f ∘ x) = f.toElementaryEmbedding ∘ Sum.elim (f.symm ∘ b) x := by
    ext (i | j) <;> simp
  rw [hsum]
  exact (f.toElementaryEmbedding.map_formula φ (Sum.elim (f.symm ∘ b) x)).mpr (hx φ hφ)

/-- Isomorphism invariance of `FirstOrder.Language.IsRecursivelySaturated`: if $M \simeq_L N$, then
$M$ is recursively saturated if and only if $N$ is recursively saturated. -/
theorem Equiv.isRecursivelySaturated_iff {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    L.IsRecursivelySaturated M ↔ L.IsRecursivelySaturated N :=
  ⟨isRecursivelySaturated_of_equiv e, isRecursivelySaturated_of_equiv e.symm⟩

private def finSuccEquivUnit (n : ℕ) : Fin (n + 1) ≃ Fin n ⊕ Unit where
  toFun := Fin.lastCases (Sum.inr ()) Sum.inl
  invFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  left_inv j := Fin.lastCases (by simp) (fun i ↦ by simp) j
  right_inv x := by rcases x with i | ⟨⟩ <;> simp

private lemma exists_realize_unit_of_fin {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hsat : L.IsLambdaSaturated M ℵ₀) {k : ℕ} (a : Fin k → M)
    (p : Set (L.Formula (Fin k ⊕ Unit))) (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  let eI : Fin k ≃ ULift.{w} (Fin k) := _root_.Equiv.ulift.symm
  have hI : #(ULift.{w} (Fin k)) < (ℵ₀ : Cardinal.{w}) := Cardinal.lt_aleph0_of_finite _
  have hp' := hp.image_relabel eI (_root_.Equiv.refl Unit)
  obtain ⟨c, hc⟩ :=
    (isLambdaSaturated_iff_forall_isFinitelySatisfiableOver.mp hsat) hI (a ∘ eI.symm) _ hp'
  refine ⟨c, fun φ hφ ↦ ?_⟩
  have hreal := hc (φ.relabel (Sum.map eI (_root_.Equiv.refl Unit))) ⟨φ, hφ, rfl⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map] at hreal
  have ha : (a ∘ eI.symm) ∘ eI = a := funext fun _ ↦ rfl
  simpa [ha] using hreal

/-- In an $\aleph_0$-saturated structure $M$, every finitely satisfiable partial $n$-type
$p \subseteq L.\mathrm{Formula}\,(\mathrm{Fin}\,m \oplus \mathrm{Fin}\,n)$ over a finite tuple
$a : \mathrm{Fin}\,m \to M$ is realized in $M$. -/
theorem IsLambdaSaturated.exists_realize_fin_of_isFinitelySatisfiableOver {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (hsat : L.IsLambdaSaturated M ℵ₀) {m n : ℕ}
    (a : Fin m → M) (p : Set (L.Formula (Fin m ⊕ Fin n)))
    (hp : L.IsFinitelySatisfiableOver a p) :
    ∃ x : Fin n → M, ∀ φ ∈ p, φ.Realize (Sum.elim a x) := by
  induction n generalizing m with
  | zero =>
    refine ⟨Fin.elim0, fun φ hφ ↦ ?_⟩
    obtain ⟨y, hy⟩ := hp {φ} (Finset.coe_singleton φ ▸ Set.singleton_subset_iff.mpr hφ)
    have hy0 : y = Fin.elim0 := funext fun j ↦ j.elim0
    exact hy0 ▸ hy φ (Finset.mem_singleton_self φ)
  | succ n ih =>
    classical
    -- Step 1: Split off the last variable and project `conjClosure p` via `∃ w`.
    let eTotal : Fin m ⊕ Fin (n + 1) ≃ (Fin m ⊕ Fin n) ⊕ Unit :=
      ((_root_.Equiv.refl (Fin m)).sumCongr (finSuccEquivUnit n)).trans
        (_root_.Equiv.sumAssoc (Fin m) (Fin n) Unit).symm
    have hcomp : ∀ (x₀ : Fin n → M) (c : M),
        Sum.elim (Sum.elim a x₀) (fun _ : Unit ↦ c) ∘ eTotal = Sum.elim a (Fin.snoc x₀ c) := by
      intro x₀ c
      ext (i | j)
      · rfl
      · refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [eTotal, finSuccEquivUnit]
    let q : Set (L.Formula ((Fin m ⊕ Fin n) ⊕ Unit)) := Formula.relabel eTotal '' conjClosure p
    let q₀ : Set (L.Formula (Fin m ⊕ Fin n)) :=
      (fun ψ : L.Formula ((Fin m ⊕ Fin n) ⊕ Unit) ↦ ψ.iExs Unit) '' q
    have hp_conj : L.IsFinitelySatisfiableOver a (conjClosure p) :=
      isFinitelySatisfiableOver_conjClosure_iff.mpr hp
    have hq₀_fin : L.IsFinitelySatisfiableOver a q₀ := by
      intro s hs
      have hpre : ∀ θ : s, ∃ χ ∈ conjClosure p,
          ((Formula.relabel eTotal χ).iExs Unit) = θ.1 := fun θ ↦ by
        rcases hs θ.2 with ⟨_, ⟨χ, hχ, rfl⟩, hEq⟩
        exact ⟨χ, hχ, hEq⟩
      let T : Finset (L.Formula (Fin m ⊕ Fin (n + 1))) :=
        s.attach.image fun θ ↦ Classical.choose (hpre θ)
      have hT : (↑T : Set (L.Formula (Fin m ⊕ Fin (n + 1)))) ⊆ conjClosure p := by
        intro χ hχ
        rcases Finset.mem_image.mp hχ with ⟨θ, -, rfl⟩
        exact (Classical.choose_spec (hpre θ)).1
      obtain ⟨x, hx⟩ := hp_conj T hT
      let x₀ : Fin n → M := fun j ↦ x j.castSucc
      let c : M := x (Fin.last n)
      have hsnoc : Fin.snoc x₀ c = x := Fin.snoc_init_self x
      refine ⟨x₀, fun θ hθ ↦ ?_⟩
      let θ' : s := ⟨θ, hθ⟩
      have hmem : Classical.choose (hpre θ') ∈ T :=
        Finset.mem_image.mpr ⟨θ', Finset.mem_attach _ _, rfl⟩
      have hθ_eq : ((Formula.relabel eTotal (Classical.choose (hpre θ'))).iExs Unit) = θ :=
        (Classical.choose_spec (hpre θ')).2
      rw [← hθ_eq, Formula.realize_iExs]
      refine ⟨fun _ : Unit ↦ c, ?_⟩
      rw [Formula.realize_relabel, hcomp x₀ c, hsnoc]
      exact hx _ hmem
    -- Step 2: Realize the projected `n`-type `q₀` by the induction hypothesis.
    obtain ⟨x₀, hx₀⟩ := ih a q₀ hq₀_fin
    -- Step 3: Extend `x₀` to `Fin (n + 1) → M` via directedness and `ℵ₀`-saturation.
    have hq_dir : L.IsDirectedOneType (Sum.elim a x₀) q := by
      refine ⟨⟨⊤, top_mem_conjClosure p, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨χ₁, h₁, rfl⟩ _ ⟨χ₂, h₂, rfl⟩
        exact ⟨χ₁ ⊓ χ₂, inf_mem_conjClosure h₁ h₂, rfl⟩
      · rintro ψ hψ
        have hex : (ψ.iExs Unit).Realize (Sum.elim a x₀) := hx₀ (ψ.iExs Unit) ⟨ψ, hψ, rfl⟩
        obtain ⟨u, hu⟩ := Formula.realize_iExs.mp hex
        exact ⟨u (), by simpa [funext fun x : Unit ↦ (rfl : u x = u ())] using hu⟩
    let eParam : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
    have hq'_fin : L.IsFinitelySatisfiableOver (Sum.elim a x₀ ∘ eParam.symm)
        (Formula.relabel (Sum.map eParam (_root_.Equiv.refl Unit)) '' q) :=
      hq_dir.isFinitelySatisfiableOver.image_relabel eParam (_root_.Equiv.refl Unit)
    obtain ⟨c, hc⟩ := exists_realize_unit_of_fin hsat (Sum.elim a x₀ ∘ eParam.symm) _ hq'_fin
    refine ⟨Fin.snoc x₀ c, fun φ hφ ↦ ?_⟩
    have hmem_q : Formula.relabel eTotal φ ∈ q := ⟨φ, subset_conjClosure p hφ, rfl⟩
    have hreal := hc ((Formula.relabel eTotal φ).relabel (Sum.map eParam (_root_.Equiv.refl Unit)))
      ⟨Formula.relabel eTotal φ, hmem_q, rfl⟩
    rw [Formula.realize_relabel, Sum.elim_comp_map] at hreal
    have hparam : (Sum.elim a x₀ ∘ eParam.symm) ∘ eParam = Sum.elim a x₀ :=
      funext fun x ↦ congrArg (Sum.elim a x₀) (eParam.symm_apply_apply x)
    rw [hparam, show (fun _ : Unit ↦ c) ∘ ⇑(_root_.Equiv.refl Unit) = fun _ : Unit ↦ c from rfl,
      Formula.realize_relabel, hcomp x₀ c] at hreal
    exact hreal

/-- Every $\aleph_0$-saturated structure over a computable language is recursively saturated. -/
theorem IsLambdaSaturated.isRecursivelySaturated {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] (hsat : L.IsLambdaSaturated M ℵ₀) :
    L.IsRecursivelySaturated M :=
  fun _ _ a p _ hfin ↦ hsat.exists_realize_fin_of_isFinitelySatisfiableOver a p hfin

/-- Every saturated structure over a computable language is recursively saturated. -/
theorem IsSaturated.isRecursivelySaturated {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] (hsat : L.IsSaturated M) :
    L.IsRecursivelySaturated M :=
  hsat.isLambdaSaturated_aleph0.isRecursivelySaturated

/-- Every finite structure over a computable language is recursively saturated. -/
theorem IsRecursivelySaturated.of_finite {L : Language.{0, 0}} [ComputableLanguage L]
    {M : Type w} [L.Structure M] [Finite M] :
    L.IsRecursivelySaturated M :=
  (IsLambdaSaturated.of_finite (L := L) (M := M) ℵ₀).isRecursivelySaturated

end RecursiveSaturationBasic

/-! ### 3. Countable Recursively Saturated Elementary Extensions -/

section CountableExtensions

private lemma countable_symbols_of_computableLanguage (L : Language.{0, 0})
    [ComputableLanguage L] : Countable L.Symbols := by
  have hF : ∀ n : ℕ, Countable (L.Functions n) := fun n ↦
    Function.Injective.countable (@ComputableLanguage.encodeFunc_injective L _ n)
  have hR : ∀ n : ℕ, Countable (L.Relations n) := fun n ↦
    Function.Injective.countable (@ComputableLanguage.encodeRel_injective L _ n)
  dsimp only [Language.Symbols]
  infer_instance

private lemma card_le_aleph0_of_computableLanguage (L : Language.{0, 0}) [ComputableLanguage L] :
    L.card ≤ (ℵ₀ : Cardinal.{0}) := by
  have _ : Countable L.Symbols := countable_symbols_of_computableLanguage L
  exact Cardinal.mk_le_aleph0

private lemma countable_isRecursiveType (L : Language.{0, 0}) [ComputableLanguage L] (m n : ℕ) :
    Countable { p : Set (L.Formula (Fin m ⊕ Fin n)) // L.IsRecursiveType p } := by
  classical
  let toCompFun : { p : Set (L.Formula (Fin m ⊕ Fin n)) // L.IsRecursiveType p } →
      { f : ℕ → ℕ // Computable f } := fun ⟨p, hp⟩ ↦
    ⟨fun c ↦ Encodable.encode (decide (∃ φ ∈ p, encodeFormula φ = c)),
      Primrec.encode.to_comp.comp hp.decide⟩
  refine Function.Injective.countable (f := toCompFun) fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq ↦ ?_
  apply Subtype.ext
  ext φ
  have hpt := congrFun (Subtype.mk.inj hEq) (encodeFormula φ)
  have hbool : decide (∃ ψ ∈ p₁, encodeFormula ψ = encodeFormula φ) =
      decide (∃ ψ ∈ p₂, encodeFormula ψ = encodeFormula φ) :=
    Encodable.encode_injective hpt
  simpa only [decide_eq_decide, encodeFormula_inj, exists_eq_right] using hbool

private structure CountableInfRecStep (L : Language.{0, 0}) where
  carrier : Type
  struc : L.Structure carrier
  cnt : Countable carrier
  inf : Infinite carrier

private lemma exists_countable_infinite_recStep (L : Language.{0, 0}) [ComputableLanguage L]
    (A : Type) [L.Structure A] [Countable A] [Infinite A] :
    ∃ (B : CountableInfRecStep L) (e : @ElementaryEmbedding L A B.carrier _ B.struc),
      ∀ (m n : ℕ) (a : Fin m → A) (p : Set (L.Formula (Fin m ⊕ Fin n))),
        L.IsRecursiveType p → L.IsFinitelySatisfiableOver a p →
          ∃ x : Fin n → B.carrier, ∀ φ ∈ p,
            @Formula.Realize L B.carrier B.struc _ φ (Sum.elim (e ∘ a) x) := by
  classical
  -- Step 1: Embed `A` into an `ℵ₀`-saturated extension `K` realizing all recursive types over `A`.
  let K : Type := L.KappaSaturatedExtension (ℵ₀ : Cardinal.{0}) A
  let emb : A ↪ₑ[L] K := L.kappaSaturatedEmbedding (ℵ₀ : Cardinal.{0}) A
  have hsatK : L.IsRecursivelySaturated K :=
    (L.isLambdaSaturated_kappaSaturatedExtension (ℵ₀ : Cardinal.{0}) A).isRecursivelySaturated
  have _ : Infinite K := Infinite.of_injective emb emb.injective
  let Idx : Type :=
    Σ (m : ℕ) (n : ℕ) (a : Fin m → A),
      { p : { p : Set (L.Formula (Fin m ⊕ Fin n)) // L.IsRecursiveType p } //
        L.IsFinitelySatisfiableOver a p.1 }
  have _ : ∀ m n : ℕ, Countable { p : Set (L.Formula (Fin m ⊕ Fin n)) // L.IsRecursiveType p } :=
    countable_isRecursiveType L
  have _ : Countable Idx := inferInstance
  have hrealK : ∀ q : Idx, ∃ x : Fin q.2.1 → K,
      ∀ φ ∈ q.2.2.2.1.1, φ.Realize (Sum.elim (emb ∘ q.2.2.1) x) :=
    fun ⟨m, n, a, ⟨⟨p, hrec⟩, hfin⟩⟩ ↦
      hsatK m n (emb ∘ a) p hrec ((emb.isFinitelySatisfiableOver_comp_iff a p).mpr hfin)
  let wit : ∀ q : Idx, Fin q.2.1 → K := fun q ↦ Classical.choose (hrealK q)
  have hwit : ∀ (q : Idx), ∀ φ ∈ q.2.2.2.1.1, φ.Realize (Sum.elim (emb ∘ q.2.2.1) (wit q)) :=
    fun q ↦ Classical.choose_spec (hrealK q)
  -- Step 2: Take a countable elementary substructure `E ⪯ K` containing `emb(A)` and all witnesses.
  let S : Set K := Set.range emb ∪ ⋃ (q : Idx) (j : Fin q.2.1), {wit q j}
  have hS_cnt : S.Countable :=
    (Set.countable_range emb).union
      (Set.countable_iUnion fun q ↦ Set.countable_iUnion fun j ↦ Set.countable_singleton _)
  have hS_card : #S ≤ (ℵ₀ : Cardinal.{0}) := by
    have _ : Countable S := hS_cnt.to_subtype
    exact Cardinal.mk_le_aleph0
  obtain ⟨E, hSE, hE_card⟩ := exists_elementarySubstructure_card_eq L S (ℵ₀ : Cardinal.{0})
    le_rfl (by simpa using hS_card) (by simpa using card_le_aleph0_of_computableLanguage L)
    (by simp)
  have hE_card' : #E = (ℵ₀ : Cardinal.{0}) := by simpa using hE_card
  have hE_cnt : Countable E := Cardinal.mk_le_aleph0_iff.mp hE_card'.le
  have hE_inf : Infinite E := Cardinal.aleph0_le_mk_iff.mp hE_card'.ge
  -- Step 3: Factor `emb` through `E` and transfer witness realizations to `E`.
  let e : A ↪ₑ[L] E :=
    { toFun := fun a ↦ ⟨emb a, hSE (Set.mem_union_left _ ⟨a, rfl⟩)⟩
      map_formula' := fun _ φ x ↦
        (E.subtype.map_formula φ _).symm.trans (emb.map_formula φ x) }
  refine ⟨⟨E, inferInstance, hE_cnt, hE_inf⟩, e, fun m n a p hrec hfin ↦ ?_⟩
  let q : Idx := ⟨m, n, a, ⟨⟨p, hrec⟩, hfin⟩⟩
  let xE : Fin n → E := fun j ↦
    ⟨wit q j, hSE (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨q, j, Set.mem_singleton _⟩))⟩
  refine ⟨xE, fun φ hφ ↦ ?_⟩
  have hsum : (E.subtype : E → K) ∘ Sum.elim (e ∘ a) xE = Sum.elim (emb ∘ a) (wit q) := by
    ext (i | j) <;> rfl
  exact (E.subtype.map_formula φ (Sum.elim (e ∘ a) xE)).mp (hsum ▸ hwit q φ hφ)

private noncomputable def recSatChainStage (L : Language.{0, 0}) [ComputableLanguage L]
    (M₀ : Type) [L.Structure M₀] [Countable M₀] [Infinite M₀] : ℕ → CountableInfRecStep L
  | 0 => ⟨M₀, inferInstance, inferInstance, inferInstance⟩
  | k + 1 =>
    let prev := recSatChainStage L M₀ k
    @Classical.choose _ _ (by
      let _ := prev.struc; have _ := prev.cnt; have _ := prev.inf
      exact exists_countable_infinite_recStep L prev.carrier)

private noncomputable def recSatChainStepEmb (L : Language.{0, 0}) [ComputableLanguage L]
    (M₀ : Type) [L.Structure M₀] [Countable M₀] [Infinite M₀] (k : ℕ) :
    @ElementaryEmbedding L (recSatChainStage L M₀ k).carrier
      (recSatChainStage L M₀ (k + 1)).carrier
      (recSatChainStage L M₀ k).struc (recSatChainStage L M₀ (k + 1)).struc := by
  let prev := recSatChainStage L M₀ k
  let _ := prev.struc; have _ := prev.cnt; have _ := prev.inf
  exact Classical.choose (Classical.choose_spec (exists_countable_infinite_recStep L prev.carrier))

private lemma recSatChainStepEmb_realizes (L : Language.{0, 0}) [ComputableLanguage L]
    (M₀ : Type) [L.Structure M₀] [Countable M₀] [Infinite M₀] (k : ℕ) :
    let s₀ := recSatChainStage L M₀ k
    let s₁ := recSatChainStage L M₀ (k + 1)
    let _ := s₀.struc; let _ := s₁.struc
    ∀ (m n : ℕ) (a : Fin m → s₀.carrier) (p : Set (L.Formula (Fin m ⊕ Fin n))),
      L.IsRecursiveType p → @IsFinitelySatisfiableOver L s₀.carrier s₀.struc _ _ a p →
        ∃ x : Fin n → s₁.carrier, ∀ φ ∈ p,
          @Formula.Realize L s₁.carrier s₁.struc _ φ
            (Sum.elim (recSatChainStepEmb L M₀ k ∘ a) x) := by
  intro s₀ s₁ _ _
  have _ := s₀.cnt; have _ := s₀.inf
  exact Classical.choose_spec
    (Classical.choose_spec (exists_countable_infinite_recStep L s₀.carrier))

private lemma exists_countable_recursivelySaturated_extension_type0 (L : Language.{0, 0})
    [ComputableLanguage L] (M₀ : Type) [L.Structure M₀] [Countable M₀] :
    ∃ (N : Type) (_ : L.Structure N) (_ : Countable N) (_ : M₀ ↪ₑ[L] N),
      L.IsRecursivelySaturated N := by
  rcases finite_or_infinite M₀ with hfin | hinf
  · exact ⟨M₀, inferInstance, inferInstance, ElementaryEmbedding.refl L M₀,
      IsRecursivelySaturated.of_finite⟩
  · -- Step 1: Build the `ℕ`-indexed elementary chain and its countable direct limit `Lim`.
    let G : ℕ → Type := fun k ↦ (recSatChainStage L M₀ k).carrier
    let _ : ∀ k : ℕ, L.Structure (G k) := fun k ↦ (recSatChainStage L M₀ k).struc
    have _ : ∀ k : ℕ, Countable (G k) := fun k ↦ (recSatChainStage L M₀ k).cnt
    let step : ∀ k : ℕ, G k ↪ₑ[L] G (k + 1) := recSatChainStepEmb L M₀
    let f : ∀ i j : ℕ, i ≤ j → G i ↪ₑ[L] G j := natElementaryChain step
    let Lim : Type := Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding)
    have hcntLim : Countable Lim := by
      dsimp only [Lim, Language.DirectLimit]
      infer_instance
    let emb₀ : M₀ ↪ₑ[L] Lim := DirectLimit.ofElementary L ℕ G f 0
    refine ⟨Lim, inferInstance, hcntLim, emb₀, fun m n a p hrec hfin_p ↦ ?_⟩
    -- Step 2: Pull back finite parameter tuple `a` to some stage `k` and realize at `k + 1`.
    obtain ⟨k, a₀, rfl⟩ := DirectLimit.exists_tuple_ofElementary G f a
    let ι_k : G k ↪ₑ[L] Lim := DirectLimit.ofElementary L ℕ G f k
    let ι_succ : G (k + 1) ↪ₑ[L] Lim := DirectLimit.ofElementary L ℕ G f (k + 1)
    have hfin_k : L.IsFinitelySatisfiableOver a₀ p :=
      (ι_k.isFinitelySatisfiableOver_comp_iff a₀ p).mp hfin_p
    obtain ⟨x₁, hx₁⟩ := recSatChainStepEmb_realizes L M₀ k m n a₀ p hrec hfin_k
    refine ⟨ι_succ ∘ x₁, fun φ hφ ↦ ?_⟩
    have hf_succ : f k (k + 1) (Nat.le_succ k) = step k := by
      dsimp only [f]
      rw [natElementaryChain_succ step le_rfl, natElementaryChain_self]
      ext z
      rfl
    have hsum : Sum.elim (ι_k ∘ a₀) (ι_succ ∘ x₁) = ι_succ ∘ Sum.elim (step k ∘ a₀) x₁ := by
      ext (i | j)
      · simp only [Function.comp_apply, Sum.elim_inl]
        rw [← hf_succ]
        exact (DirectLimit.ofElementary_f G f (Nat.le_succ k) (a₀ i)).symm
      · rfl
    rw [hsum]
    exact (ι_succ.map_formula φ (Sum.elim (step k ∘ a₀) x₁)).mpr (hx₁ φ hφ)

/-- **Barwise–Schlipf Existence Theorem**: Every countable structure $M$ over a computable
first-order language $L$ admits an elementary embedding into a countable recursively saturated
$L$-structure $N : \mathrm{Type}$. -/
theorem exists_countable_recursivelySaturated_extension (L : Language.{0, 0})
    [ComputableLanguage L] (M : Type*) [L.Structure M] [Countable M] :
    ∃ (N : Type) (_ : L.Structure N) (_ : Countable N) (_ : M ↪ₑ[L] N),
      L.IsRecursivelySaturated N := by
  have _ : Small.{0} M := Countable.toSmall M
  let e : M ≃ Shrink.{0} M := equivShrink M
  let _ : L.Structure (Shrink.{0} M) := e.inducedStructure
  let iso : M ≃[L] Shrink.{0} M := e.inducedStructureEquiv
  have _ : Countable (Shrink.{0} M) := Function.Injective.countable e.symm.injective
  obtain ⟨N, instN, hcntN, embN, hsatN⟩ :=
    exists_countable_recursivelySaturated_extension_type0 L (Shrink.{0} M)
  exact ⟨N, instN, hcntN, embN.comp iso.toElementaryEmbedding, hsatN⟩

end CountableExtensions

end FirstOrder.Language

/-! ### 4. Standard vs. Nonstandard Recursively Saturated Models of Arithmetic -/

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language

private abbrev arithOneVarScope : Type := (Fin 0 ⊕ Fin 1) ⊕ Fin 0

private def natOmittedFormula (n : ℕ) : Language.arithmetic.Formula (Fin 0 ⊕ Fin 1) :=
  ((Term.var (Sum.inl (Sum.inr 0)) : Language.arithmetic.Term arithOneVarScope).bdEqual
    (n : Language.arithmetic.Term arithOneVarScope)).not

private lemma realize_natOmittedFormula (n : ℕ) (a : Fin 0 → ℕ) (x : Fin 1 → ℕ) :
    (natOmittedFormula n).Realize (Sum.elim a x) ↔ x 0 ≠ n := by
  simp [natOmittedFormula, Formula.Realize]

private lemma encodeTerm_natCast_succ (n : ℕ) :
    encodeTerm ((n + 1 : ℕ) : Language.arithmetic.Term arithOneVarScope) =
      funcCode 2 (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc)
        (Encodable.encode [encodeTerm (n : Language.arithmetic.Term arithOneVarScope),
          encodeTerm (1 : Language.arithmetic.Term arithOneVarScope)]) := by
  rw [natCast_succ, add_def, Functions.apply₂, encodeTerm_func]
  rfl

private lemma primrec_encodeFormula_natOmittedFormula :
    Primrec fun n : ℕ ↦ encodeFormula (natOmittedFormula n) := by
  let kAdd : ℕ := ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc
  let cZero : ℕ := encodeTerm (0 : Language.arithmetic.Term arithOneVarScope)
  let cOne : ℕ := encodeTerm (1 : Language.arithmetic.Term arithOneVarScope)
  let cVar : ℕ :=
    encodeTerm (Term.var (Sum.inl (Sum.inr 0)) : Language.arithmetic.Term arithOneVarScope)
  let step : ℕ → ℕ := fun c ↦ funcCode 2 kAdd (Encodable.encode [c, cOne])
  have hstep : Primrec step :=
    primrec_funcCode.comp ((Primrec.const (2, kAdd)).pair
      (Primrec.encode.comp (Primrec.list_cons.comp Primrec.id (Primrec.const [cOne]))))
  have hterm : Primrec fun n : ℕ ↦
      encodeTerm (n : Language.arithmetic.Term arithOneVarScope) := by
    refine (Primrec.nat_iterate Primrec.id (Primrec.const cZero)
      (hstep.comp Primrec.snd).to₂).of_eq fun n ↦ ?_
    dsimp only [id_eq]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, encodeTerm_natCast_succ]
  exact (primrec_negCode.comp
    (primrec₂_equalCode.comp (Primrec.const cVar) hterm)).of_eq fun _ ↦ rfl

private lemma le_encodeFormula_natOmittedFormula (n : ℕ) :
    n ≤ encodeFormula (natOmittedFormula n) := by
  have hterm : ∀ k : ℕ, k ≤ encodeTerm (k : Language.arithmetic.Term arithOneVarScope) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [encodeTerm_natCast_succ]
      let ck := encodeTerm (k : Language.arithmetic.Term arithOneVarScope)
      let c1 := encodeTerm (1 : Language.arithmetic.Term arithOneVarScope)
      have hlt : ck < funcCode 2
          (ComputableLanguage.encodeFunc (L := Language.arithmetic) addFunc)
          (Encodable.encode [ck, c1]) :=
        lt_funcCode_of_mem List.mem_cons_self
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
  have h1 := hterm n
  have h2 := lt_equalCode_right
    (encodeTerm (Term.var (Sum.inl (Sum.inr 0)) : Language.arithmetic.Term arithOneVarScope))
    (encodeTerm (n : Language.arithmetic.Term arithOneVarScope))
  have h3 := lt_impCode_left
    (equalCode
      (encodeTerm (Term.var (Sum.inl (Sum.inr 0)) : Language.arithmetic.Term arithOneVarScope))
      (encodeTerm (n : Language.arithmetic.Term arithOneVarScope)))
    falsumCode
  change n ≤ impCode (equalCode _ _) falsumCode
  omega

private lemma isRecursiveType_range_natOmittedFormula :
    Language.arithmetic.IsRecursiveType (Set.range natOmittedFormula) := by
  rw [isRecursiveType_iff]
  let f : ℕ → ℕ := fun n ↦ encodeFormula (natOmittedFormula n)
  have hf : Primrec f := primrec_encodeFormula_natOmittedFormula
  have hcheck : Primrec fun c : ℕ ↦
      (List.range (c + 1)).foldr (fun n acc ↦ decide (f n = c) || acc) false :=
    Primrec.list_foldr (Primrec.list_range.comp Primrec.succ) (Primrec.const false)
      (Primrec.or.comp
        (Primrec.eq.decide.comp (hf.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
        (Primrec.snd.comp Primrec.snd)).to₂
  have hfold_iff : ∀ (l : List ℕ) (c : ℕ),
      ((l.foldr (fun n acc ↦ decide (f n = c) || acc) false) = true) ↔ ∃ n ∈ l, f n = c := by
    intro l c
    induction l with
    | nil => simp
    | cons a tl ih => simp [ih]
  refine (Computable.computablePred (p := fun c : ℕ ↦
      ((List.range (c + 1)).foldr (fun n acc ↦ decide (f n = c) || acc) false) = true)
    (hcheck.to_comp.of_eq fun _ ↦ by simp)).of_eq fun c ↦ ?_
  rw [hfold_iff]
  simp only [List.mem_range, Nat.lt_succ_iff, Set.mem_range, exists_exists_eq_and]
  exact ⟨fun ⟨n, _, hn⟩ ↦ ⟨n, hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n, hn ▸ le_encodeFormula_natOmittedFormula n, hn⟩⟩

/-- The standard natural numbers $\mathbb{N}$ are *not* recursively saturated over
`FirstOrder.Language.arithmetic`, witnessed by the finitely satisfiable recursive $1$-type
$\{\neg(v_0 = \underline{n}) \mid n \in \mathbb{N}\}$. -/
theorem not_isRecursivelySaturated_nat :
    ¬ Language.arithmetic.IsRecursivelySaturated ℕ := by
  intro hsat
  let p : Set (Language.arithmetic.Formula (Fin 0 ⊕ Fin 1)) := Set.range natOmittedFormula
  have hfin : Language.arithmetic.IsFinitelySatisfiableOver (Fin.elim0 : Fin 0 → ℕ) p := by
    classical
    intro s hs
    have hpre : ∀ φ : s, ∃ n : ℕ, natOmittedFormula n = φ.1 := fun φ ↦ hs φ.2
    let m : ℕ := (s.attach.sup fun φ ↦ Classical.choose (hpre φ)) + 1
    refine ⟨![m], fun φ hφ ↦ ?_⟩
    let φ' : s := ⟨φ, hφ⟩
    have hle : Classical.choose (hpre φ') ≤ s.attach.sup fun ψ ↦ Classical.choose (hpre ψ) :=
      Finset.le_sup (f := fun ψ : s ↦ Classical.choose (hpre ψ)) (Finset.mem_attach s φ')
    have hφ_eq : natOmittedFormula (Classical.choose (hpre φ')) = φ :=
      (Classical.choose_spec (hpre φ'))
    rw [← hφ_eq, realize_natOmittedFormula]
    simp only [Matrix.cons_val_zero]
    omega
  obtain ⟨x, hx⟩ := hsat.realize_fin Fin.elim0 p isRecursiveType_range_natOmittedFormula hfin
  exact (realize_natOmittedFormula (x 0) Fin.elim0 x).mp (hx _ ⟨x 0, rfl⟩) rfl

/-- Every recursively saturated model $M \models \mathsf{PA}^-$ (`paMinusTheory`) is nonstandard:
its canonical numeral embedding `FirstOrder.Arithmetic.standardEmbedding` is not surjective. -/
theorem not_surjective_standardEmbedding_of_isRecursivelySaturated {M : Type*}
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]
    (hsat : Language.arithmetic.IsRecursivelySaturated M) :
    ¬ Function.Surjective (standardEmbedding M) := by
  intro hsurj
  obtain ⟨e⟩ := (nonempty_equiv_nat_iff_surjective_standardEmbedding M).mpr hsurj
  exact not_isRecursivelySaturated_nat (e.isRecursivelySaturated_iff.mpr hsat)

/-- **Existence of Countable Recursively Saturated Nonstandard Models of Peano Arithmetic**: there
exists a countable `FirstOrder.Language.arithmetic`-structure $N : \mathrm{Type}$ that models
`peanoTheory` and `trueArithmetic`, is recursively saturated over `Language.arithmetic`, and is
nonstandard (`¬ Function.Surjective (standardEmbedding N)`). -/
theorem exists_countable_recursivelySaturated_model_peanoTheory :
    ∃ (N : Type) (_ : Language.arithmetic.Structure N) (_ : N ⊨ peanoTheory),
      N ⊨ trueArithmetic ∧ Countable N ∧ Language.arithmetic.IsRecursivelySaturated N ∧
        ¬ Function.Surjective (standardEmbedding N) := by
  obtain ⟨N, instN, hcnt, emb, hsat⟩ :=
    Language.arithmetic.exists_countable_recursivelySaturated_extension ℕ
  have htrue : N ⊨ trueArithmetic :=
    (emb.theory_model_iff trueArithmetic).mp inferInstance
  have hpeano : N ⊨ peanoTheory := inferInstance
  exact ⟨N, instN, hpeano, htrue, hcnt, hsat,
    not_surjective_standardEmbedding_of_isRecursivelySaturated hsat⟩

end FirstOrder.Arithmetic

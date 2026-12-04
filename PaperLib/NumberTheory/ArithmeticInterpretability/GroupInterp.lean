/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitar
public import PaperLib.NumberTheory.ArithmeticInterpretability.BaumslagSolitarInterpretation
public import PaperLib.NumberTheory.ArithmeticInterpretability.InjectiveInterpretation
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# General Group/Ring Interpretability Helpers and Finite-Index Nilpotent Subgroups

This module provides (under standard Lean axioms) first-order interpretability helpers and the first
reduction step
for finitely generated virtually nilpotent groups:

1. General interpretability lemmas (`interpretable_subgroup_of_definable`,
   `interpretable_quotient_of_definable`, `interpretable_ring_quotient_of_annihilator`).
2. Cyclic normal series for finitely generated nilpotent groups
   (`hasCyclicNormalSeries_of_fg_nilpotent`), implying that every subgroup of a finitely generated
   nilpotent group is finitely generated (`subgroup_fg_of_fg_nilpotent`).
3. Definability of a finite-index normal nilpotent subgroup `N₀ ⊴ G` as a finite union of cosets
   of products of `m`-th powers (`exists_definable_normal_nilpotent_finiteIndex`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language
open scoped commutatorElement

namespace Group

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing TauCeti.Group.structureOfGroup

/-! ### Section 1: General First-Order Interpretation Helpers -/

/-- Constant term in `Language.group[[A]]` naming a parameter `a : A`. -/
noncomputable def groupConstTerm {G : Type*} {A : Set G} (a : A) (α : Type*) :
    Language.group[[A]].Term α :=
  (Language.group.con a).term

@[simp]
lemma realize_groupConstTerm {G : Type*} [Group G] {A : Set G} (a : A) {α : Type*}
    (v : α → G) : (groupConstTerm a α).realize v = (a : G) := by
  simp [groupConstTerm]

/-- Substitute a term `t` into a 1-variable group formula `φ` via `∃ z, φ(z) ∧ z = t`. -/
noncomputable def substGroupFormula1 {A α : Type*}
    (φ : Language.group[[A]].Formula (Fin 1)) (t : Language.group[[A]].Term α) :
    Language.group[[A]].Formula α :=
  ((φ.relabel (fun _ : Fin 1 ↦ (Sum.inr () : α ⊕ Unit))) ⊓
    Term.equal (Term.var (Sum.inr ())) (t.relabel Sum.inl)).iExs Unit

@[simp]
theorem realize_substGroupFormula1_iff {G : Type*} [Group G] {A : Set G} {α : Type*}
    (φ : Language.group[[A]].Formula (Fin 1)) (t : Language.group[[A]].Term α) (v : α → G) :
    (substGroupFormula1 φ t).Realize v ↔ φ.Realize (fun _ ↦ t.realize v) := by
  simp only [substGroupFormula1, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, Formula.realize_equal, Term.realize_var, Term.realize_relabel,
    Sum.elim_inr]
  constructor
  · rintro ⟨z, hφ, hzeq⟩
    have htv : t.realize (Sum.elim v z ∘ Sum.inl) = t.realize v := rfl
    rw [htv] at hzeq
    have hfun : (Sum.elim v z ∘ fun _ : Fin 1 ↦ Sum.inr ()) = fun _ ↦ t.realize v := by
      funext _; exact hzeq
    rwa [hfun] at hφ
  · intro hφ
    refine ⟨fun _ ↦ t.realize v, ?_, rfl⟩
    exact hφ

/-- Product of a list of terms in `Language.group[[A]]`. -/
def listProdGroupTerm {A α : Type*} :
    List (Language.group[[A]].Term α) → Language.group[[A]].Term α
  | [] => 1
  | t :: ts => t * listProdGroupTerm ts

lemma realize_listProdGroupTerm {G : Type*} [Group G] {A : Set G} {α : Type*}
    (v : α → G) (ts : List (Language.group[[A]].Term α)) :
    (listProdGroupTerm ts).realize v = (ts.map (Term.realize v)).prod := by
  induction ts with
  | nil => simp [listProdGroupTerm]
  | cons t ts ih =>
    simp only [listProdGroupTerm, TauCeti.Group.realize_coeff_mul, ih, List.map_cons,
      List.prod_cons]

/-- Any subgroup `H ≤ G` definable by a 1-variable group formula over `A ⊆ G` is interpretable
in `G` in `Language.group`. -/
theorem interpretable_subgroup_of_definable {G : Type*} [Group G] (H : Subgroup G)
    (A : Set G) (φ : Language.group[[A]].Formula (Fin 1))
    (hφ : ∀ v : Fin 1 → G, φ.Realize v ↔ v 0 ∈ H) :
    Interpretable Language.group H Language.group G := by
  let eqF : Language.group[[A]].Formula (Fin 1 ⊕ Fin 1) :=
    Term.equal (Term.var (Sum.inl (0 : Fin 1))) (Term.var (Sum.inr (0 : Fin 1)))
  let coord : {v : Fin 1 → G // φ.Realize v} → H :=
    fun x ↦ ⟨x.1 0, (hφ x.1).mp x.2⟩
  have hsurj : Function.Surjective coord := fun h ↦
    ⟨⟨fun _ ↦ (h : G), (hφ _).mpr h.2⟩, Subtype.ext rfl⟩
  have heq : ∀ x y : {v : Fin 1 → G // φ.Realize v},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    simp only [eqF, coord, Formula.realize_equal, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Subtype.ext_iff]
  let funF : ∀ {l : ℕ}, Language.group.Functions l →
      Language.group[[A]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
    | _, .one => Term.equal 1 (Term.var (Sum.inr 0))
    | _, .inv => Term.equal (Term.var (Sum.inl (0, 0)))⁻¹ (Term.var (Sum.inr 0))
    | _, .mul =>
      Term.equal (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))) (Term.var (Sum.inr 0))
  have hfun : ∀ {l : ℕ} (f : Language.group.Functions l)
      (x : Fin l → {v : Fin 1 → G // φ.Realize v})
      (y : {v : Fin 1 → G // φ.Realize v}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | one =>
      simp only [funF, Formula.realize_equal, TauCeti.Group.realize_coeff_one, Term.realize_var,
        Sum.elim_inr, TauCeti.Group.funMap_one, coord]
      rw [Subtype.ext_iff]; rfl
    | inv =>
      simp only [funF, Formula.realize_equal, TauCeti.Group.realize_coeff_inv, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, TauCeti.Group.funMap_inv, coord]
      rw [Subtype.ext_iff]; rfl
    | mul =>
      simp only [funF, Formula.realize_equal, TauCeti.Group.realize_coeff_mul, Term.realize_var,
        Sum.elim_inl, Sum.elim_inr, TauCeti.Group.funMap_mul, coord]
      rw [Subtype.ext_iff]; rfl
  exact ⟨A, ⟨Interpretation.ofAtomic 1 φ eqF coord hsurj heq funF hfun
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)⟩⟩

/-- Any quotient `G ⧸ N` by a definable normal subgroup `N ⊴ G` is interpretable in `G` in
`Language.group`. -/
theorem interpretable_quotient_of_definable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (A : Set G) (φ : Language.group[[A]].Formula (Fin 1))
    (hφ : ∀ v : Fin 1 → G, φ.Realize v ↔ v 0 ∈ N) :
    Interpretable Language.group (G ⧸ N) Language.group G := by
  let domF : Language.group[[A]].Formula (Fin 1) := ⊤
  let eqF : Language.group[[A]].Formula (Fin 1 ⊕ Fin 1) :=
    substGroupFormula1 φ ((Term.var (Sum.inl (0 : Fin 1)))⁻¹ * Term.var (Sum.inr (0 : Fin 1)))
  let coord : {v : Fin 1 → G // domF.Realize v} → G ⧸ N :=
    fun x ↦ QuotientGroup.mk (x.1 0)
  have hsurj : Function.Surjective coord := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨⟨fun _ ↦ g, Formula.realize_top.mpr trivial⟩, rfl⟩
  have heq : ∀ x y : {v : Fin 1 → G // domF.Realize v},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    simp only [eqF, realize_substGroupFormula1_iff, hφ, TauCeti.Group.realize_coeff_mul,
      TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inl, Sum.elim_inr, coord]
    rw [QuotientGroup.eq]
  let funF : ∀ {l : ℕ}, Language.group.Functions l →
      Language.group[[A]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
    | _, .one => substGroupFormula1 φ (Term.var (Sum.inr 0))
    | _, .inv =>
      substGroupFormula1 φ (((Term.var (Sum.inl (0, 0)))⁻¹)⁻¹ * Term.var (Sum.inr 0))
    | _, .mul =>
      substGroupFormula1 φ
        ((Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0)))⁻¹ * Term.var (Sum.inr 0))
  have hfun : ∀ {l : ℕ} (f : Language.group.Functions l)
      (x : Fin l → {v : Fin 1 → G // domF.Realize v})
      (y : {v : Fin 1 → G // domF.Realize v}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | one =>
      simp only [funF, realize_substGroupFormula1_iff, hφ, Term.realize_var, Sum.elim_inr,
        TauCeti.Group.funMap_one, coord]
      rw [show (1 : G ⧸ N) = QuotientGroup.mk (1 : G) from rfl, QuotientGroup.eq, inv_one,
        one_mul]
    | inv =>
      simp only [funF, realize_substGroupFormula1_iff, hφ, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        TauCeti.Group.funMap_inv, coord]
      rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
    | mul =>
      simp only [funF, realize_substGroupFormula1_iff, hφ, TauCeti.Group.realize_coeff_mul,
        TauCeti.Group.realize_coeff_inv, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        TauCeti.Group.funMap_mul, coord]
      rw [← QuotientGroup.mk_mul, QuotientGroup.eq]
  exact ⟨A, ⟨Interpretation.ofAtomic 1 domF eqF coord hsurj heq funF hfun
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)⟩⟩

/-- The annihilator ideal `{x : R | x * a = 0}` of an element `a` in a commutative ring `R`. -/
def ringAnnIdeal {R : Type*} [CommRing R] (a : R) : Ideal R where
  carrier := {x : R | x * a = 0}
  add_mem' {x y} hx hy := by
    change (x + y) * a = 0
    rw [add_mul, hx, hy, add_zero]
  zero_mem' := zero_mul a
  smul_mem' c {x} hx := by
    change (c * x) * a = 0
    rw [mul_assoc, hx, mul_zero]

@[simp]
lemma mem_ringAnnIdeal {R : Type*} [CommRing R] (a x : R) :
    x ∈ ringAnnIdeal a ↔ x * a = 0 := Iff.rfl

/-- Constant term in `Language.ring[[{a}]]` naming `a : R`. -/
noncomputable def ringSingletonTerm {R : Type*} (a : R) (α : Type*) :
    Language.ring[[({a} : Set R)]].Term α :=
  (Language.ring.con (⟨a, Set.mem_singleton a⟩ : ({a} : Set R))).term

@[simp]
lemma realize_ringSingletonTerm {R : Type*} [CommRing R] (a : R) {α : Type*} (v : α → R) :
    (ringSingletonTerm a α).realize v = a := by
  simp [ringSingletonTerm]

/-- The quotient ring `R ⧸ ringAnnIdeal a` is interpretable in `R` with 1 parameter `{a}`. -/
theorem interpretable_ring_quotient_of_annihilator {R : Type*} [CommRing R] (a : R) :
    Interpretable Language.ring (R ⧸ ringAnnIdeal a) Language.ring R := by
  let A : Set R := {a}
  let liftR {α : Type} (t : Language.ring.Term α) : Language.ring[[A]].Term α :=
    (Language.lhomWithConstants Language.ring A).onTerm t
  let mulA {α : Type} (t : Language.ring.Term α) : Language.ring[[A]].Term α :=
    Functions.apply₂ (Sum.inl (.mul : Language.ring.Functions 2)) (liftR t)
      (ringSingletonTerm a α)
  have hrealize_mulA {α : Type} (t : Language.ring.Term α) (v : α → R) :
      (mulA t).realize v = t.realize v * a := by
    change Structure.funMap (L := Language.ring) (.mul : Language.ring.Functions 2)
      (fun i ↦ (![liftR t, ringSingletonTerm a α] i).realize v) = t.realize v * a
    rw [FirstOrder.Ring.CompatibleRing.funMap_mul]
    simp [liftR]
  let domF : Language.ring[[A]].Formula (Fin 1) := ⊤
  let eqF : Language.ring[[A]].Formula (Fin 1 ⊕ Fin 1) :=
    Term.equal (mulA (Term.var (Sum.inl (0 : Fin 1)))) (mulA (Term.var (Sum.inr (0 : Fin 1))))
  let coord : {v : Fin 1 → R // domF.Realize v} → R ⧸ ringAnnIdeal a :=
    fun x ↦ Ideal.Quotient.mk (ringAnnIdeal a) (x.1 0)
  have hsurj : Function.Surjective coord := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨⟨fun _ ↦ r, Formula.realize_top.mpr trivial⟩, rfl⟩
  have hmk_eq (r s : R) :
      r * a = s * a ↔
        Ideal.Quotient.mk (ringAnnIdeal a) r = Ideal.Quotient.mk (ringAnnIdeal a) s := by
    rw [Ideal.Quotient.eq, mem_ringAnnIdeal, sub_mul, sub_eq_zero]
  have heq : ∀ x y : {v : Fin 1 → R // domF.Realize v},
      eqF.Realize (Sum.elim x.1 y.1) ↔ coord x = coord y := fun x y ↦ by
    simp only [eqF, Formula.realize_equal, hrealize_mulA, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, coord]
    exact hmk_eq (x.1 0) (y.1 0)
  let funF : ∀ {l : ℕ}, Language.ring.Functions l →
      Language.ring[[A]].Formula ((Fin l × Fin 1) ⊕ Fin 1)
    | _, .add =>
      Term.equal (mulA (Term.var (Sum.inl (0, 0)) + Term.var (Sum.inl (1, 0))))
        (mulA (Term.var (Sum.inr 0)))
    | _, .mul =>
      Term.equal (mulA (Term.var (Sum.inl (0, 0)) * Term.var (Sum.inl (1, 0))))
        (mulA (Term.var (Sum.inr 0)))
    | _, .neg =>
      Term.equal (mulA (-Term.var (Sum.inl (0, 0)))) (mulA (Term.var (Sum.inr 0)))
    | _, .zero =>
      Term.equal (mulA 0) (mulA (Term.var (Sum.inr 0)))
    | _, .one =>
      Term.equal (mulA 1) (mulA (Term.var (Sum.inr 0)))
  have hfun : ∀ {l : ℕ} (f : Language.ring.Functions l)
      (x : Fin l → {v : Fin 1 → R // domF.Realize v})
      (y : {v : Fin 1 → R // domF.Realize v}),
      (funF f).Realize (Sum.elim (fun p : Fin l × Fin 1 ↦ (x p.1).1 p.2) y.1) ↔
        Structure.funMap f (fun i ↦ coord (x i)) = coord y := by
    intro l f x y
    cases f with
    | add =>
      simp only [funF, Formula.realize_equal, hrealize_mulA, FirstOrder.Ring.realize_add,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        FirstOrder.Ring.CompatibleRing.funMap_add, coord]
      rw [← map_add]
      exact hmk_eq _ _
    | mul =>
      simp only [funF, Formula.realize_equal, hrealize_mulA, FirstOrder.Ring.realize_mul,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        FirstOrder.Ring.CompatibleRing.funMap_mul, coord]
      rw [← map_mul]
      exact hmk_eq _ _
    | neg =>
      simp only [funF, Formula.realize_equal, hrealize_mulA, FirstOrder.Ring.realize_neg,
        Term.realize_var, Sum.elim_inl, Sum.elim_inr,
        FirstOrder.Ring.CompatibleRing.funMap_neg, coord]
      rw [← map_neg]
      exact hmk_eq _ _
    | zero =>
      simp only [funF, Formula.realize_equal, hrealize_mulA, FirstOrder.Ring.realize_zero,
        Term.realize_var, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_zero, coord]
      rw [← map_zero (Ideal.Quotient.mk (ringAnnIdeal a))]
      exact hmk_eq _ _
    | one =>
      simp only [funF, Formula.realize_equal, hrealize_mulA, FirstOrder.Ring.realize_one,
        Term.realize_var, Sum.elim_inr, FirstOrder.Ring.CompatibleRing.funMap_one, coord]
      rw [← map_one (Ideal.Quotient.mk (ringAnnIdeal a))]
      exact hmk_eq _ _
  exact ⟨A, ⟨Interpretation.ofAtomic 1 domF eqF coord hsurj heq funF hfun
    (fun r ↦ Empty.elim r) (fun r ↦ Empty.elim r)⟩⟩

/-! ### Section 2: Cyclic Normal Series for Finitely Generated Nilpotent Groups -/

/-- A subgroup `H ≤ G` has a cyclic subnormal series if there is a finite chain
`⊥ = C 0 ⊴ C 1 ⊴ ... ⊴ C d = H` with cyclic quotients `C (i+1) = ⟨a i, C i⟩`. -/
def HasCyclicNormalSeries {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ (d : ℕ) (C : Fin (d + 1) → Subgroup G) (a : Fin d → G),
    C 0 = ⊥ ∧ C (Fin.last d) = H ∧
    ∀ i : Fin d, C i.castSucc ≤ C i.succ ∧
      (∀ x ∈ C i.castSucc, ∀ y ∈ C i.succ, y * x * y⁻¹ ∈ C i.castSucc) ∧
      C i.succ = Subgroup.closure (insert (a i) (C i.castSucc : Set G))

/-- If `K ≤ L` with `K` normal in `L` and `L = closure (insert a K)`, every element of `L` has
the form `a ^ t * c` for some `t : ℤ` and `c ∈ K`. -/
lemma exists_zpow_mul_of_closure_insert {G : Type*} [Group G] {K : Subgroup G} {a : G}
    (hnorm : ∀ x ∈ K, a * x * a⁻¹ ∈ K) (hnorm_inv : ∀ x ∈ K, a⁻¹ * x * a ∈ K)
    {x : G} (hx : x ∈ Subgroup.closure (insert a (K : Set G))) :
    ∃ (t : ℤ) (c : G), c ∈ K ∧ x = a ^ t * c := by
  have hconj : ∀ (k : ℤ) {y : G}, y ∈ K → a ^ k * y * (a ^ k)⁻¹ ∈ K := by
    intro k
    induction k using Int.induction_on with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      have h1 : a ^ ((n : ℤ) + 1) * y * (a ^ ((n : ℤ) + 1))⁻¹ =
          a * (a ^ (n : ℤ) * y * (a ^ (n : ℤ))⁻¹) * a⁻¹ := by
        rw [zpow_add_one, mul_inv_rev]; group
      rw [h1]
      exact hnorm _ (ih hy)
    | pred n ih =>
      intro y hy
      have h1 : a ^ (-(n : ℤ) - 1) * y * (a ^ (-(n : ℤ) - 1))⁻¹ =
          a⁻¹ * (a ^ (-(n : ℤ)) * y * (a ^ (-(n : ℤ)))⁻¹) * a := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_inv_rev, inv_inv]; group
      rw [h1]
      exact hnorm_inv _ (ih hy)
  let S : Subgroup G :=
    { carrier := {g : G | ∃ (t : ℤ) (c : G), c ∈ K ∧ g = a ^ t * c}
      mul_mem' := by
        rintro _ _ ⟨t₁, c₁, hc₁, rfl⟩ ⟨t₂, c₂, hc₂, rfl⟩
        refine ⟨t₁ + t₂, (a ^ (-t₂) * c₁ * (a ^ (-t₂))⁻¹) * c₂,
          K.mul_mem (hconj (-t₂) hc₁) hc₂, ?_⟩
        rw [zpow_add, zpow_neg, inv_inv]; group
      one_mem' := ⟨0, 1, K.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨t, c, hc, rfl⟩
        refine ⟨-t, a ^ t * c⁻¹ * (a ^ t)⁻¹, hconj t (K.inv_mem hc), ?_⟩
        rw [mul_inv_rev, zpow_neg]; group }
  have hsub : Subgroup.closure (insert a (K : Set G)) ≤ S := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | hg
    · exact ⟨1, 1, K.one_mem, by simp⟩
    · exact ⟨0, g, hg, by simp⟩
  exact hsub hx

/-- In any group `H`, `(⊤ : Subgroup H).lowerCentralSeries (k + 1) ≤ lowerCentralSeries k`. -/
lemma lowerCentralSeries_succ_le {H : Type*} [Group H] (k : ℕ) :
    (⊤ : Subgroup H).lowerCentralSeries (k + 1) ≤ (⊤ : Subgroup H).lowerCentralSeries k := by
  rw [Subgroup.lowerCentralSeries_succ]
  refine Subgroup.commutator_le.mpr fun a ha b _ ↦ ?_
  rw [commutatorElement_def]
  have h1 : a * b * a⁻¹ * b⁻¹ = a * (b * a * b⁻¹)⁻¹ := by group
  rw [h1]
  have hnorm : ((⊤ : Subgroup H).lowerCentralSeries k).Normal := inferInstance
  exact Subgroup.mul_mem _ ha (Subgroup.inv_mem _ (hnorm.conj_mem _ ha b))

/-- In any finitely generated group `H`, each successive lower central quotient `L_k / L_{k+1}`
is generated by a finite subset of `L_k`. -/
lemma lowerCentralSeries_fg_mod_succ {H : Type*} [Group H] [Group.FG H] :
    ∀ k : ℕ, ∃ T : Finset H,
      (T : Set H) ⊆ (⊤ : Subgroup H).lowerCentralSeries k ∧
      (⊤ : Subgroup H).lowerCentralSeries k ≤
        Subgroup.closure (T : Set H) ⊔ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
  classical
  obtain ⟨Sset, hS_cl, hS_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let S : Finset H := hS_fin.toFinset
  have hS : Subgroup.closure (S : Set H) = ⊤ := by
    simpa only [S, Set.Finite.coe_toFinset] using hS_cl
  intro k
  induction k with
  | zero =>
    refine ⟨S, fun _ _ ↦ trivial, ?_⟩
    rw [Subgroup.lowerCentralSeries_zero, hS]
    exact le_sup_left
  | succ k ih =>
    obtain ⟨T, hT_sub, hT_le⟩ := ih
    let T' : Finset H := (T ×ˢ S).image fun p ↦ ⁅p.1, p.2⁆
    have hT'_sub : (T' : Set H) ⊆ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨t, s⟩, hts, rfl⟩ := hx
      rw [Finset.mem_product] at hts
      rw [Subgroup.lowerCentralSeries_succ]
      exact Subgroup.commutator_mem_commutator (hT_sub hts.1) trivial
    refine ⟨T', hT'_sub, ?_⟩
    let M : Subgroup H :=
      Subgroup.closure (T' : Set H) ⊔ (⊤ : Subgroup H).lowerCentralSeries (k + 2)
    have hM_le : M ≤ (⊤ : Subgroup H).lowerCentralSeries (k + 1) :=
      sup_le ((Subgroup.closure_le _).mpr hT'_sub) (lowerCentralSeries_succ_le (k + 1))
    have hM_norm : M.Normal := by
      constructor
      intro m hm h
      have hcomm : ⁅h, m⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 2) := by
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
        exact Subgroup.commutator_mem_commutator trivial (hM_le hm)
      have heq : h * m * h⁻¹ = ⁅h, m⁆ * m := by
        rw [commutatorElement_def]; group
      rw [heq]
      exact M.mul_mem ((le_sup_right : _ ≤ M) hcomm) hm
    let π : H →* H ⧸ M := QuotientGroup.mk' M
    have hLk_center : (⊤ : Subgroup H).lowerCentralSeries k ≤
        (Subgroup.center (H ⧸ M)).comap π := by
      refine hT_le.trans (sup_le ?_ ?_)
      · rw [Subgroup.closure_le]
        intro t ht
        change π t ∈ Subgroup.center (H ⧸ M)
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hmem_top : h ∈ Subgroup.closure (S : Set H) := by rw [hS]; trivial
        refine Subgroup.closure_induction
          (p := fun x _ ↦ π x * π t = π t * π x) ?_ ?_ ?_ ?_ hmem_top
        · intro s hs
          have hts : ⁅t, s⁆ ∈ M := (le_sup_left : _ ≤ M) (Subgroup.subset_closure (by
            rw [Finset.mem_coe, Finset.mem_image]
            exact ⟨(t, s), Finset.mem_product.mpr ⟨ht, hs⟩, rfl⟩))
          have h1 : π ⁅t, s⁆ = 1 := (QuotientGroup.eq_one_iff ⁅t, s⁆).mpr hts
          rw [map_commutatorElement, commutatorElement_def] at h1
          have h2 : π t * π s = π s * π t := by
            calc
              π t * π s = (π t * π s * (π t)⁻¹ * (π s)⁻¹) * (π s * π t) := by group
              _ = 1 * (π s * π t) := by rw [h1]
              _ = π s * π t := one_mul _
          exact h2.symm
        · simp
        · intro x y _ _ hx hy
          rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
        · intro x _ hx
          rw [map_inv]
          calc
            (π x)⁻¹ * π t = (π x)⁻¹ * (π t * π x) * (π x)⁻¹ := by group
            _ = (π x)⁻¹ * (π x * π t) * (π x)⁻¹ := by rw [← hx]
            _ = π t * (π x)⁻¹ := by group
      · intro y hy
        rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
        intro q
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective M q
        have hcomm : ⁅y, h⁆ ∈ M := (le_sup_right : _ ≤ M) (by
          rw [Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator hy trivial)
        have h1 : π ⁅y, h⁆ = 1 := (QuotientGroup.eq_one_iff ⁅y, h⁆).mpr hcomm
        rw [map_commutatorElement, commutatorElement_def] at h1
        calc
          π h * π y = (π y * π h * (π y)⁻¹ * (π h)⁻¹)⁻¹ * (π y * π h) := by group
          _ = 1⁻¹ * (π y * π h) := by rw [h1]
          _ = π y * π h := by simp
    rw [Subgroup.lowerCentralSeries_succ]
    refine Subgroup.commutator_le.mpr fun a ha b _ ↦ ?_
    have hcomm_eq : π b * π a = π a * π b :=
      Subgroup.mem_center_iff.mp (hLk_center ha) (π b)
    rw [← QuotientGroup.eq_one_iff (N := M)]
    change π ⁅a, b⁆ = 1
    rw [map_commutatorElement, commutatorElement_def, ← hcomm_eq]
    group

/-- Appending one cyclic normal step preserves `HasCyclicNormalSeries`. -/
lemma hasCyclicNormalSeries_append {G : Type*} [Group G] {K L : Subgroup G} {a : G}
    (hK : HasCyclicNormalSeries K) (hKL : K ≤ L)
    (hnorm : ∀ x ∈ K, ∀ y ∈ L, y * x * y⁻¹ ∈ K)
    (hL : L = Subgroup.closure (insert a (K : Set G))) :
    HasCyclicNormalSeries L := by
  obtain ⟨d, C, g, hC0, hCd, hstep⟩ := hK
  let C' : Fin (d + 2) → Subgroup G := Fin.snoc (α := fun _ ↦ Subgroup G) C L
  let g' : Fin (d + 1) → G := Fin.snoc (α := fun _ ↦ G) g a
  refine ⟨d + 1, C', g', ?_, ?_, ?_⟩
  · change Fin.snoc (α := fun _ ↦ Subgroup G) C L (0 : Fin (d + 2)) = ⊥
    rw [show (0 : Fin (d + 2)) = (0 : Fin (d + 1)).castSucc from rfl, Fin.snoc_castSucc, hC0]
  · change Fin.snoc (α := fun _ ↦ Subgroup G) C L (Fin.last (d + 1)) = L
    rw [Fin.snoc_last]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · have h1 : C' (Fin.last d).castSucc = K := by
        dsimp only [C']; rw [Fin.snoc_castSucc, hCd]
      have h2 : C' (Fin.last d).succ = L := by
        dsimp only [C']
        rw [show (Fin.last d).succ = Fin.last (d + 1) from rfl, Fin.snoc_last]
      have h3 : g' (Fin.last d) = a := by
        dsimp only [g']; rw [Fin.snoc_last]
      rw [h1, h2, h3]
      exact ⟨hKL, hnorm, hL⟩
    · intro j
      have h1 : C' j.castSucc.castSucc = C j.castSucc := by
        dsimp only [C']; rw [Fin.snoc_castSucc]
      have h2 : C' j.castSucc.succ = C j.succ := by
        dsimp only [C']
        rw [show j.castSucc.succ = j.succ.castSucc from rfl, Fin.snoc_castSucc]
      have h3 : g' j.castSucc = g j := by
        dsimp only [g']; rw [Fin.snoc_castSucc]
      rw [h1, h2, h3]
      exact hstep j

/-- Every finitely generated nilpotent group admits a cyclic normal series. -/
theorem hasCyclicNormalSeries_of_fg_nilpotent {H : Type*} [Group H] [Group.FG H]
    [Group.IsNilpotent H] : HasCyclicNormalSeries (⊤ : Subgroup H) := by
  classical
  obtain ⟨c, hc⟩ :=
    Subgroup.nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent H)
  have hdown : ∀ m ≤ c, HasCyclicNormalSeries ((⊤ : Subgroup H).lowerCentralSeries (c - m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.sub_zero, hc]
      exact ⟨0, fun _ ↦ ⊥, Fin.elim0, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      have hprev : HasCyclicNormalSeries ((⊤ : Subgroup H).lowerCentralSeries (c - m)) :=
        ih (Nat.le_of_succ_le hm)
      set k := c - (m + 1) with hk_def
      have hk1 : k + 1 = c - m := by omega
      rw [← hk1] at hprev
      obtain ⟨T, hT_sub, hT_le⟩ := lowerCentralSeries_fg_mod_succ (H := H) k
      have hstep_T : ∀ s : Finset H, (s : Set H) ⊆ (⊤ : Subgroup H).lowerCentralSeries k →
          HasCyclicNormalSeries
            (Subgroup.closure (s : Set H) ⊔ (⊤ : Subgroup H).lowerCentralSeries (k + 1)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simpa only [Finset.coe_empty, Subgroup.closure_empty, bot_sup_eq] using hprev
        | insert x s hx ihs =>
          intro hxs
          have hs_sub : (s : Set H) ⊆ (⊤ : Subgroup H).lowerCentralSeries k :=
            (Finset.coe_subset.mpr (Finset.subset_insert x s)).trans hxs
          let K := Subgroup.closure (s : Set H) ⊔ (⊤ : Subgroup H).lowerCentralSeries (k + 1)
          let L := Subgroup.closure (insert x (s : Set H)) ⊔
            (⊤ : Subgroup H).lowerCentralSeries (k + 1)
          have hK_le_Lk : K ≤ (⊤ : Subgroup H).lowerCentralSeries k :=
            sup_le ((Subgroup.closure_le _).mpr hs_sub) (lowerCentralSeries_succ_le k)
          have hKL : K ≤ L :=
            sup_le_sup_right (Subgroup.closure_mono (Set.subset_insert x (s : Set H))) _
          have hnorm : ∀ u ∈ K, ∀ y ∈ L, y * u * y⁻¹ ∈ K := by
            intro u hu y _
            have hcomm : ⁅y, u⁆ ∈ (⊤ : Subgroup H).lowerCentralSeries (k + 1) := by
              rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
              exact Subgroup.commutator_mem_commutator trivial (hK_le_Lk hu)
            have heq : y * u * y⁻¹ = ⁅y, u⁆ * u := by rw [commutatorElement_def]; group
            rw [heq]
            exact K.mul_mem ((le_sup_right : _ ≤ K) hcomm) hu
          have hL_eq : L = Subgroup.closure (insert x (K : Set H)) := by
            apply le_antisymm
            · refine sup_le ?_ ?_
              · rw [Subgroup.closure_le]
                intro g hg
                rcases hg with rfl | hg
                · exact Subgroup.subset_closure (Set.mem_insert _ _)
                · exact Subgroup.subset_closure
                    (Set.mem_insert_of_mem x
                      ((le_sup_left : _ ≤ K) (Subgroup.subset_closure hg)))
              · exact fun g hg ↦
                  Subgroup.subset_closure
                    (Set.mem_insert_of_mem x ((le_sup_right : _ ≤ K) hg))
            · rw [Subgroup.closure_le]
              intro g hg
              rcases hg with rfl | hg
              · exact (le_sup_left : _ ≤ L) (Subgroup.subset_closure (Set.mem_insert _ _))
              · exact hKL hg
          have hcoe : ((insert x s : Finset H) : Set H) = insert x (s : Set H) := by
            simp only [Finset.coe_insert]
          rw [hcoe]
          exact hasCyclicNormalSeries_append (ihs hs_sub) hKL hnorm hL_eq
      have hEq : (⊤ : Subgroup H).lowerCentralSeries k =
          Subgroup.closure (T : Set H) ⊔ (⊤ : Subgroup H).lowerCentralSeries (k + 1) :=
        le_antisymm hT_le
          (sup_le ((Subgroup.closure_le _).mpr hT_sub) (lowerCentralSeries_succ_le k))
      rw [hEq]
      exact hstep_T T hT_sub
  simpa only [Nat.sub_self, Subgroup.lowerCentralSeries_zero] using hdown c le_rfl

/-- Every subgroup of a subgroup with a cyclic subnormal series is finitely generated. -/
theorem subgroup_fg_of_hasCyclicNormalSeries {G : Type*} [Group G] {H : Subgroup G}
    (hH : HasCyclicNormalSeries H) : ∀ K ≤ H, K.FG := by
  classical
  obtain ⟨d, C, a, hC0, hCd, hstep⟩ := hH
  suffices h : ∀ (j : ℕ) (hj : j ≤ d), ∀ K ≤ C ⟨j, Nat.lt_succ_of_le hj⟩, K.FG by
    intro K hKH
    rw [← hCd] at hKH
    exact h d le_rfl K hKH
  intro j
  induction j with
  | zero =>
    intro _ K hK
    have hKbot : K = ⊥ := le_bot_iff.mp (hK.trans (by
      rw [show (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 from rfl, hC0]))
    rw [hKbot]
    exact (Subgroup.fg_iff ⊥).mpr ⟨∅, by simp, Set.finite_empty⟩
  | succ j ih =>
    intro hj K hK
    let i : Fin d := ⟨j, hj⟩
    have hi_le : C i.castSucc ≤ C i.succ := (hstep i).1
    have hi_norm : ∀ x ∈ C i.castSucc, ∀ y ∈ C i.succ, y * x * y⁻¹ ∈ C i.castSucc :=
      (hstep i).2.1
    have hi_cl : C i.succ = Subgroup.closure (insert (a i) (C i.castSucc : Set G)) :=
      (hstep i).2.2
    have hK_inter_fg : (K ⊓ C i.castSucc).FG :=
      ih (Nat.le_of_succ_le hj) (K ⊓ C i.castSucc) inf_le_right
    by_cases hle : K ≤ C i.castSucc
    · rw [show K = K ⊓ C i.castSucc from (inf_eq_left.mpr hle).symm]
      exact hK_inter_fg
    · obtain ⟨Sset, hS, hS_fin⟩ := (Subgroup.fg_iff _).mp hK_inter_fg
      have ha_mem : a i ∈ C i.succ := by
        rw [hi_cl]; exact Subgroup.subset_closure (Set.mem_insert _ _)
      have hnorm_a : ∀ x ∈ C i.castSucc, a i * x * (a i)⁻¹ ∈ C i.castSucc :=
        fun x hx ↦ hi_norm x hx (a i) ha_mem
      have hnorm_ainv : ∀ x ∈ C i.castSucc, (a i)⁻¹ * x * a i ∈ C i.castSucc := by
        intro x hx
        simpa only [inv_inv] using hi_norm x hx (a i)⁻¹ ((C i.succ).inv_mem ha_mem)
      have hdecomp : ∀ x ∈ C i.succ,
          ∃ (t : ℤ) (c : G), c ∈ C i.castSucc ∧ x = (a i) ^ t * c := by
        intro x hx
        rw [hi_cl] at hx
        exact exists_zpow_mul_of_closure_insert hnorm_a hnorm_ainv hx
      let P : ℕ → Prop := fun n ↦ 0 < n ∧ ∃ c ∈ C i.castSucc, (a i) ^ n * c ∈ K
      have hP_ne : ∃ n : ℕ, P n := by
        have hnot : ∃ x ∈ K, x ∉ C i.castSucc := by
          by_contra hall
          push Not at hall
          exact hle hall
        obtain ⟨x, hxK, hxnot⟩ := hnot
        obtain ⟨t, c, hc, rfl⟩ := hdecomp x (hK hxK)
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [zpow_zero, one_mul] at hxnot
          exact hxnot hc
        by_cases ht_pos : 0 < t
        · refine ⟨t.toNat, by omega, c, hc, ?_⟩
          rwa [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt ht_pos)]
        · have ht_neg : 0 < -t := by omega
          have hinv_mem : ((a i) ^ t * c)⁻¹ ∈ K := K.inv_mem hxK
          have hinv_eq : ((a i) ^ t * c)⁻¹ =
              (a i) ^ (-t) * ((a i) ^ t * c⁻¹ * ((a i) ^ t)⁻¹) := by
            rw [mul_inv_rev, zpow_neg]; group
          have hconj_c : (a i) ^ t * c⁻¹ * ((a i) ^ t)⁻¹ ∈ C i.castSucc :=
            hi_norm c⁻¹ ((C i.castSucc).inv_mem hc) ((a i) ^ t)
              ((C i.succ).zpow_mem ha_mem t)
          refine ⟨(-t).toNat, by omega, (a i) ^ t * c⁻¹ * ((a i) ^ t)⁻¹, hconj_c, ?_⟩
          rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt ht_neg), ← hinv_eq]
          exact hinv_mem
      let n₀ := Nat.find hP_ne
      have hn₀_spec : P n₀ := Nat.find_spec hP_ne
      have hn₀_pos : 0 < n₀ := hn₀_spec.1
      obtain ⟨c₀, hc₀, hk₀_mem⟩ := hn₀_spec.2
      let k₀ : G := (a i) ^ n₀ * c₀
      have hk₀_zpow : ∀ q : ℤ, ∃ c₁ ∈ C i.castSucc, k₀ ^ q = (a i) ^ ((n₀ : ℤ) * q) * c₁ := by
        intro q
        induction q using Int.induction_on with
        | zero => exact ⟨1, (C i.castSucc).one_mem, by simp⟩
        | succ m ihm =>
          obtain ⟨c₁, hc₁, hq⟩ := ihm
          have hconj : (a i) ^ (-(n₀ : ℤ)) * c₁ * ((a i) ^ (-(n₀ : ℤ)))⁻¹ ∈ C i.castSucc :=
            hi_norm c₁ hc₁ _ ((C i.succ).zpow_mem ha_mem _)
          refine ⟨((a i) ^ (-(n₀ : ℤ)) * c₁ * ((a i) ^ (-(n₀ : ℤ)))⁻¹) * c₀,
            (C i.castSucc).mul_mem hconj hc₀, ?_⟩
          rw [zpow_add_one, hq, mul_add, mul_one, zpow_add, zpow_neg, inv_inv]
          dsimp only [k₀]
          rw [← zpow_natCast]
          group
        | pred m ihm =>
          obtain ⟨c₁, hc₁, hq⟩ := ihm
          have hk₀_inv : k₀⁻¹ = (a i) ^ (-(n₀ : ℤ)) *
              ((a i) ^ n₀ * c₀⁻¹ * ((a i) ^ n₀)⁻¹) := by
            dsimp only [k₀]; rw [mul_inv_rev, zpow_neg, zpow_natCast]; group
          have hc0' : (a i) ^ n₀ * c₀⁻¹ * ((a i) ^ n₀)⁻¹ ∈ C i.castSucc :=
            hi_norm c₀⁻¹ ((C i.castSucc).inv_mem hc₀) _ ((C i.succ).pow_mem ha_mem _)
          have hconj : (a i) ^ (n₀ : ℤ) * c₁ * ((a i) ^ (n₀ : ℤ))⁻¹ ∈ C i.castSucc :=
            hi_norm c₁ hc₁ _ ((C i.succ).zpow_mem ha_mem _)
          refine ⟨((a i) ^ (n₀ : ℤ) * c₁ * ((a i) ^ (n₀ : ℤ))⁻¹) *
              ((a i) ^ n₀ * c₀⁻¹ * ((a i) ^ n₀)⁻¹),
            (C i.castSucc).mul_mem hconj hc0', ?_⟩
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, hq, hk₀_inv, mul_add, mul_neg_one,
            zpow_add]
          group
      refine (Subgroup.fg_iff K).mpr ⟨insert k₀ Sset, le_antisymm ?_ ?_, hS_fin.insert k₀⟩
      · rw [Subgroup.closure_le]
        intro g hg
        rcases hg with rfl | hg
        · exact hk₀_mem
        · exact ((Subgroup.closure_le _).mp (le_of_eq hS) hg).1
      · intro x hxK
        obtain ⟨t, c, hc, rfl⟩ := hdecomp x (hK hxK)
        let q : ℤ := t / (n₀ : ℤ)
        let r : ℤ := t % (n₀ : ℤ)
        have hr_nn : 0 ≤ r := Int.emod_nonneg t (by omega)
        have hr_lt : r < (n₀ : ℤ) := Int.emod_lt_of_pos t (by omega)
        have hdiv : (n₀ : ℤ) * q + r = t := by
          have := Int.emod_add_mul_ediv t (n₀ : ℤ); linarith
        obtain ⟨c₁, hc₁, hkq⟩ := hk₀_zpow (-q)
        let y : G := k₀ ^ (-q) * ((a i) ^ t * c)
        have hyK : y ∈ K := K.mul_mem (K.zpow_mem hk₀_mem (-q)) hxK
        have hy_eq : y = (a i) ^ r * (((a i) ^ (-t) * c₁ * ((a i) ^ (-t))⁻¹) * c) := by
          dsimp only [y]
          rw [hkq]
          have hpow : (a i) ^ ((n₀ : ℤ) * -q) * (a i) ^ t = (a i) ^ r := by
            rw [← zpow_add]; congr 1; linarith
          calc
            (a i) ^ ((n₀ : ℤ) * -q) * c₁ * ((a i) ^ t * c)
                = ((a i) ^ ((n₀ : ℤ) * -q) * (a i) ^ t) *
                    (((a i) ^ (-t) * c₁ * ((a i) ^ (-t))⁻¹) * c) := by
                  rw [zpow_neg, inv_inv]; group
            _ = (a i) ^ r * (((a i) ^ (-t) * c₁ * ((a i) ^ (-t))⁻¹) * c) := by rw [hpow]
        have hc₂ : ((a i) ^ (-t) * c₁ * ((a i) ^ (-t))⁻¹) * c ∈ C i.castSucc :=
          (C i.castSucc).mul_mem (hi_norm c₁ hc₁ _ ((C i.succ).zpow_mem ha_mem _)) hc
        have hr0 : r = 0 := by
          by_contra hrne
          have hr_pos : 0 < r.toNat := by omega
          have hr_lt_n0 : r.toNat < n₀ := by omega
          have hPr : P r.toNat := by
            refine ⟨hr_pos, _, hc₂, ?_⟩
            rw [← zpow_natCast, Int.toNat_of_nonneg hr_nn, ← hy_eq]
            exact hyK
          exact Nat.find_min hP_ne hr_lt_n0 hPr
        have hy_in_inter : y ∈ K ⊓ C i.castSucc := by
          refine ⟨hyK, ?_⟩
          rw [hy_eq, hr0, zpow_zero, one_mul]
          exact hc₂
        have hy_cl : y ∈ Subgroup.closure (insert k₀ Sset) := by
          rw [← hS] at hy_in_inter
          exact Subgroup.closure_mono (Set.subset_insert k₀ Sset) hy_in_inter
        have hx_eq : (a i) ^ t * c = k₀ ^ q * y := by
          dsimp only [y]; rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
        rw [hx_eq]
        exact Subgroup.mul_mem _
          (Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_insert k₀ Sset)) q) hy_cl

/-- Every subgroup of a finitely generated nilpotent group is finitely generated. -/
theorem subgroup_fg_of_fg_nilpotent {H : Type*} [Group H] [Group.FG H] [Group.IsNilpotent H]
    (K : Subgroup H) : Group.FG K :=
  (Group.fg_iff_subgroup_fg K).mpr
    (subgroup_fg_of_hasCyclicNormalSeries hasCyclicNormalSeries_of_fg_nilpotent K le_top)

/-! ### Section 3: Definable Finite-Index Normal Nilpotent Subgroup -/

/-- For a finitely generated group `H`, a finite-index subgroup `K ≤ H`, and an automorphism
`φ : H ≃* H`, some positive power `φ ^ n` (`n > 0`) preserves `K`. -/
lemma exists_pow_aut_preserves_subgroup {H : Type*} [Group H] [Group.FG H]
    (K : Subgroup H) [K.FiniteIndex] (φ : H ≃* H) :
    ∃ n : ℕ, 0 < n ∧ K.map ((φ ^ n : MulAut H) : H →* H) = K := by
  classical
  let q : ℕ := K.index
  have hq_pos : 0 < q := Nat.pos_of_ne_zero K.index_ne_zero
  obtain ⟨Fset, hF_cl, hF_fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let F : Finset H := hF_fin.toFinset
  have hF : Subgroup.closure (F : Set H) = ⊤ := by
    simpa only [F, Set.Finite.coe_toFinset] using hF_cl
  let U_seq : ℕ → Subgroup H := fun r ↦ K.map ((φ ^ r : MulAut H) : H →* H)
  have hU_idx (r : ℕ) : (U_seq r).index = q := by
    dsimp only [U_seq, q]
    exact Subgroup.index_map_of_bijective (φ ^ r : MulAut H).bijective K
  have hfin_sub : Finite {U : Subgroup H // U.index = q} := by
    have hbij (U : {U : Subgroup H // U.index = q}) :
        ∃ e : (H ⧸ U.1) ≃ Fin q, e (QuotientGroup.mk 1) = ⟨0, hq_pos⟩ := by
      have hcard : Nat.card (H ⧸ U.1) = q := U.2
      have hfin : Finite (H ⧸ U.1) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hq_pos.ne')
      let e0 : (H ⧸ U.1) ≃ Fin q := Finite.equivFinOfCardEq hcard
      let τ : Equiv.Perm (Fin q) := Equiv.swap (e0 (QuotientGroup.mk 1)) ⟨0, hq_pos⟩
      refine ⟨e0.trans τ, ?_⟩
      simp [τ]
    let eOf (U : {U : Subgroup H // U.index = q}) : (H ⧸ U.1) ≃ Fin q :=
      Classical.choose (hbij U)
    have heOf (U : {U : Subgroup H // U.index = q}) :
        eOf U (QuotientGroup.mk 1) = ⟨0, hq_pos⟩ :=
      Classical.choose_spec (hbij U)
    let actHom (U : {U : Subgroup H // U.index = q}) : H →* Equiv.Perm (Fin q) :=
      { toFun := fun h ↦
          (eOf U).symm.trans ((MulAction.toPerm (β := H ⧸ U.1) h).trans (eOf U))
        map_one' := by ext i; simp [MulAction.toPerm]
        map_mul' := fun h₁ h₂ ↦ by
          ext i
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.trans_apply,
            MulAction.toPerm_apply, Equiv.symm_apply_apply, mul_smul] }
    have hact_mem (U : {U : Subgroup H // U.index = q}) (h : H) :
        h ∈ U.1 ↔ actHom U h ⟨0, hq_pos⟩ = ⟨0, hq_pos⟩ := by
      dsimp only [actHom]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Equiv.trans_apply, MulAction.toPerm_apply]
      have hsymm : (eOf U).symm ⟨0, hq_pos⟩ = (QuotientGroup.mk 1 : H ⧸ U.1) := by
        apply (eOf U).injective
        rw [Equiv.apply_symm_apply, heOf U]
      rw [hsymm, ← heOf U, (eOf U).injective.eq_iff]
      change h ∈ U.1 ↔ (QuotientGroup.mk (h * 1) : H ⧸ U.1) = (QuotientGroup.mk 1 : H ⧸ U.1)
      rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
    let code : {U : Subgroup H // U.index = q} → (↥F → Equiv.Perm (Fin q)) :=
      fun U s ↦ actHom U s.1
    have hcode_inj : Function.Injective code := by
      intro U₁ U₂ hEq
      have hhom_eq : actHom U₁ = actHom U₂ := by
        have hle : Subgroup.closure (F : Set H) ≤ (actHom U₁).eqLocus (actHom U₂) := by
          rw [Subgroup.closure_le]
          intro s hs
          exact congrFun hEq ⟨s, hs⟩
        rw [hF] at hle
        exact MonoidHom.ext fun h ↦ hle (Subgroup.mem_top h)
      apply Subtype.ext
      ext h
      rw [hact_mem U₁ h, hact_mem U₂ h, hhom_eq]
    exact Finite.of_injective code hcode_inj
  have hnot_inj : ¬ Function.Injective (fun r : ℕ ↦ (⟨U_seq r, hU_idx r⟩ :
      {U : Subgroup H // U.index = q})) := fun hinj ↦
    (Infinite.not_finite (α := ℕ)) (Finite.of_injective _ hinj)
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨r₁, r₂, heq, hne⟩ := hnot_inj
  have heq_sub : U_seq r₁ = U_seq r₂ := congrArg Subtype.val heq
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this r₂ r₁ heq.symm hne.symm heq_sub.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  refine ⟨r₂ - r₁, Nat.sub_pos_of_lt hlt, ?_⟩
  have hadd : r₁ + (r₂ - r₁) = r₂ := Nat.add_sub_cancel' (le_of_lt hlt)
  have hpow : (φ ^ r₂ : MulAut H) = (φ ^ r₁ : MulAut H) * (φ ^ (r₂ - r₁) : MulAut H) := by
    rw [← pow_add, hadd]
  have hmap : (K.map ((φ ^ (r₂ - r₁) : MulAut H) : H →* H)).map
      ((φ ^ r₁ : MulAut H) : H →* H) = K.map ((φ ^ r₁ : MulAut H) : H →* H) := by
    rw [Subgroup.map_map]
    change K.map (((φ ^ r₁ : MulAut H) * (φ ^ (r₂ - r₁) : MulAut H) : MulAut H) : H →* H) =
      U_seq r₁
    rw [← hpow]
    exact heq_sub.symm
  exact Subgroup.map_injective (φ ^ r₁ : MulAut H).injective hmap

/-- Inductive construction of a finite-index subgroup `K ≤ H` whose elements are products of `d`
`m`-th powers of elements of `G`, for any subgroup `H ≤ G` with a length-`d` cyclic normal
series. -/
lemma exists_finiteIndex_prod_pow_of_hasCyclicNormalSeries {G : Type*} [Group G]
    {d : ℕ} {C : Fin (d + 1) → Subgroup G} {a : Fin d → G}
    (hC0 : C 0 = ⊥)
    (hstep : ∀ i : Fin d, C i.castSucc ≤ C i.succ ∧
      (∀ x ∈ C i.castSucc, ∀ y ∈ C i.succ, y * x * y⁻¹ ∈ C i.castSucc) ∧
      C i.succ = Subgroup.closure (insert (a i) (C i.castSucc : Set G)))
    {m : ℕ} (hm : 0 < m) :
    ∀ (j : ℕ) (hj : j ≤ d), ∃ K : Subgroup G, K ≤ C ⟨j, Nat.lt_succ_of_le hj⟩ ∧
      (K.subgroupOf (C ⟨j, Nat.lt_succ_of_le hj⟩)).FiniteIndex ∧
      ∀ x ∈ K, ∃ u : Fin j → G, x = (List.ofFn fun k : Fin j ↦ (u k) ^ m).prod := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨⊥, bot_le, ?_, fun x hx ↦ ?_⟩
    · have hbot : C ⟨0, Nat.zero_lt_succ d⟩ = ⊥ := hC0
      have hfin : Finite (C ⟨0, Nat.zero_lt_succ d⟩) := by
        refine Finite.of_injective (fun _ : C ⟨0, Nat.zero_lt_succ d⟩ ↦ ()) fun x y _ ↦ ?_
        apply Subtype.ext
        have hx : (x : G) ∈ (⊥ : Subgroup G) := hbot ▸ x.2
        have hy : (y : G) ∈ (⊥ : Subgroup G) := hbot ▸ y.2
        rw [Subgroup.mem_bot] at hx hy
        rw [hx, hy]
      exact Subgroup.finiteIndex_of_finite_quotient
    · rw [Subgroup.mem_bot] at hx
      exact ⟨Fin.elim0, by simp [hx]⟩
  | succ j ih =>
    intro hj
    let i : Fin d := ⟨j, hj⟩
    obtain ⟨K, hK_le, hK_fi, hK_prod⟩ := ih (Nat.le_of_succ_le hj)
    have hi_le : C i.castSucc ≤ C i.succ := (hstep i).1
    have hi_norm : ∀ x ∈ C i.castSucc, ∀ y ∈ C i.succ, y * x * y⁻¹ ∈ C i.castSucc :=
      (hstep i).2.1
    have hi_cl : C i.succ = Subgroup.closure (insert (a i) (C i.castSucc : Set G)) :=
      (hstep i).2.2
    have ha_mem : a i ∈ C i.succ := by
      rw [hi_cl]; exact Subgroup.subset_closure (Set.mem_insert _ _)
    have hCi_fg : Group.FG (C i.castSucc) := by
      have hser : HasCyclicNormalSeries (C i.castSucc) :=
        ⟨j, fun k ↦ C ⟨k.1, by omega⟩, fun k ↦ a ⟨k.1, by omega⟩, hC0, rfl,
          fun k ↦ hstep ⟨k.1, by omega⟩⟩
      exact (Group.fg_iff_subgroup_fg _).mpr
        (subgroup_fg_of_hasCyclicNormalSeries hser _ le_rfl)
    let φ : MulAut (C i.castSucc) :=
      { toFun := fun x ↦ ⟨a i * x.1 * (a i)⁻¹, hi_norm x.1 x.2 (a i) ha_mem⟩
        invFun := fun x ↦ ⟨(a i)⁻¹ * x.1 * a i, by
          simpa only [inv_inv] using hi_norm x.1 x.2 (a i)⁻¹ ((C i.succ).inv_mem ha_mem)⟩
        left_inv := fun x ↦ Subtype.ext (by group)
        right_inv := fun x ↦ Subtype.ext (by group)
        map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hφ_pow : ∀ (r : ℕ) (x : C i.castSucc),
        (((φ ^ r : MulAut (C i.castSucc)) x : C i.castSucc) : G) =
          (a i) ^ r * x.1 * ((a i) ^ r)⁻¹ := by
      intro r
      induction r with
      | zero => intro x; simp
      | succ r ihr =>
        intro x
        rw [pow_succ']
        change a i * (((φ ^ r : MulAut (C i.castSucc)) x : C i.castSucc) : G) * (a i)⁻¹ = _
        rw [ihr x, pow_succ', mul_inv_rev]
        group
    obtain ⟨n, hn_pos, hn_pres⟩ :=
      @exists_pow_aut_preserves_subgroup (C i.castSucc) _ hCi_fg
        (K.subgroupOf (C i.castSucc)) hK_fi φ
    let mi : ℕ := m * n
    have hmi_pos : 0 < mi := Nat.mul_pos hm hn_pos
    have hmi_pres :
        (K.subgroupOf (C i.castSucc)).map ((φ ^ mi : MulAut (C i.castSucc)) : _ →* _) =
          K.subgroupOf (C i.castSucc) := by
      have hiter : ∀ t : ℕ,
          (K.subgroupOf (C i.castSucc)).map ((φ ^ (n * t) : MulAut (C i.castSucc)) : _ →* _) =
            K.subgroupOf (C i.castSucc) := by
        intro t
        induction t with
        | zero =>
          rw [Nat.mul_zero, pow_zero]
          ext x
          simp
        | succ t iht =>
          rw [Nat.mul_succ, pow_add]
          change (K.subgroupOf (C i.castSucc)).map
            (((φ ^ (n * t) : MulAut (C i.castSucc)) : C i.castSucc →* C i.castSucc).comp
              ((φ ^ n : MulAut (C i.castSucc)) : C i.castSucc →* C i.castSucc)) = _
          rw [← Subgroup.map_map, hn_pres, iht]
      simpa only [mi, Nat.mul_comm] using hiter m
    let g_pow : G := (a i) ^ mi
    have hg_norm : ∀ y ∈ K, g_pow * y * g_pow⁻¹ ∈ K := by
      intro y hy
      have hy_sub : (⟨y, hK_le hy⟩ : C i.castSucc) ∈ K.subgroupOf (C i.castSucc) := hy
      have hmem : (φ ^ mi : MulAut (C i.castSucc)) ⟨y, hK_le hy⟩ ∈
          (K.subgroupOf (C i.castSucc)).map ((φ ^ mi : MulAut (C i.castSucc)) : _ →* _) :=
        Subgroup.mem_map_of_mem _ hy_sub
      rw [hmi_pres] at hmem
      have hval := hφ_pow mi ⟨y, hK_le hy⟩
      change (((φ ^ mi : MulAut (C i.castSucc)) ⟨y, hK_le hy⟩ : C i.castSucc) : G) ∈ K at hmem
      rwa [hval] at hmem
    have hg_norm_inv : ∀ y ∈ K, g_pow⁻¹ * y * g_pow ∈ K := by
      intro y hy
      have hmem : (⟨y, hK_le hy⟩ : C i.castSucc) ∈
          (K.subgroupOf (C i.castSucc)).map ((φ ^ mi : MulAut (C i.castSucc)) : _ →* _) := by
        rw [hmi_pres]; exact hy
      obtain ⟨z, hzK, hz_eq⟩ := hmem
      have hval : g_pow * z.1 * g_pow⁻¹ = y := by
        have h1 : (((φ ^ mi : MulAut (C i.castSucc)) z : C i.castSucc) : G) = y :=
          congrArg Subtype.val hz_eq
        rwa [hφ_pow mi z] at h1
      have hzeq : g_pow⁻¹ * y * g_pow = z.1 := by rw [← hval]; group
      rw [hzeq]
      exact hzK
    let K' : Subgroup G := Subgroup.closure (insert g_pow (K : Set G))
    have hK'_le : K' ≤ C i.succ := by
      rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | hg
      · exact (C i.succ).pow_mem ha_mem mi
      · exact hi_le (hK_le hg)
    refine ⟨K', hK'_le, ?_, ?_⟩
    · have hfin_q : Finite (C i.castSucc ⧸ K.subgroupOf (C i.castSucc)) :=
        @Subgroup.finite_quotient_of_finiteIndex _ _ _ hK_fi
      let repLift : (C i.castSucc ⧸ K.subgroupOf (C i.castSucc)) → C i.castSucc :=
        fun q ↦ Classical.choose (QuotientGroup.mk_surjective q)
      have hrepLift (q : C i.castSucc ⧸ K.subgroupOf (C i.castSucc)) :
          QuotientGroup.mk (repLift q) = q :=
        Classical.choose_spec (QuotientGroup.mk_surjective q)
      let f : Fin mi × (C i.castSucc ⧸ K.subgroupOf (C i.castSucc)) →
          C i.succ ⧸ K'.subgroupOf (C i.succ) := fun p ↦
        QuotientGroup.mk ⟨(a i) ^ (p.1 : ℕ) * (repLift p.2).1,
          (C i.succ).mul_mem ((C i.succ).pow_mem ha_mem _) (hi_le (repLift p.2).2)⟩
      have hf_surj : Function.Surjective f := by
        intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        have hx_cl : x.1 ∈ Subgroup.closure (insert (a i) (C i.castSucc : Set G)) := by
          rw [← hi_cl]; exact x.2
        have hna : ∀ z ∈ C i.castSucc, a i * z * (a i)⁻¹ ∈ C i.castSucc :=
          fun z hz ↦ hi_norm z hz (a i) ha_mem
        have hnai : ∀ z ∈ C i.castSucc, (a i)⁻¹ * z * a i ∈ C i.castSucc := fun z hz ↦ by
          simpa only [inv_inv] using hi_norm z hz (a i)⁻¹ ((C i.succ).inv_mem ha_mem)
        obtain ⟨t, c, hc, hxeq⟩ := exists_zpow_mul_of_closure_insert hna hnai hx_cl
        let qt : ℤ := t / (mi : ℤ)
        let st : ℤ := t % (mi : ℤ)
        have hst_nn : 0 ≤ st := Int.emod_nonneg t (by omega)
        have hst_lt : st.toNat < mi := by
          have := Int.emod_lt_of_pos t (by omega : (0 : ℤ) < mi); omega
        have ht_split : st + (mi : ℤ) * qt = t := Int.emod_add_mul_ediv t (mi : ℤ)
        let c' : C i.castSucc :=
          ⟨(a i) ^ ((mi : ℤ) * qt) * c * ((a i) ^ ((mi : ℤ) * qt))⁻¹,
            hi_norm c hc _ ((C i.succ).zpow_mem ha_mem _)⟩
        let q0 : C i.castSucc ⧸ K.subgroupOf (C i.castSucc) := QuotientGroup.mk c'
        have hy_mem : (repLift q0)⁻¹ * c' ∈ K.subgroupOf (C i.castSucc) := by
          rw [← QuotientGroup.eq, hrepLift q0]
        refine ⟨(⟨st.toNat, hst_lt⟩, q0), ?_⟩
        dsimp only [f]
        rw [QuotientGroup.eq]
        change (((a i) ^ st.toNat * (repLift q0).1)⁻¹ * x.1) ∈ K'
        have hst_cast : (a i) ^ st.toNat = (a i) ^ st := by
          rw [← zpow_natCast, Int.toNat_of_nonneg hst_nn]
        have hkey : ((a i) ^ st.toNat * (repLift q0).1)⁻¹ * x.1 =
            ((repLift q0).1⁻¹ * c'.1) * g_pow ^ qt := by
          rw [hxeq, hst_cast]
          dsimp only [c', g_pow]
          rw [← zpow_natCast, ← zpow_mul, mul_inv_rev, ← ht_split, zpow_add]
          group
        rw [hkey]
        exact K'.mul_mem
          (Subgroup.subset_closure (Set.mem_insert_of_mem g_pow hy_mem))
          (K'.zpow_mem (Subgroup.subset_closure (Set.mem_insert g_pow _)) qt)
      have hfin_quot : Finite (C i.succ ⧸ K'.subgroupOf (C i.succ)) :=
        Finite.of_surjective f hf_surj
      exact @Subgroup.finiteIndex_of_finite_quotient _ _ _ hfin_quot
    · intro x hxK'
      obtain ⟨t, y, hyK, rfl⟩ := exists_zpow_mul_of_closure_insert hg_norm hg_norm_inv hxK'
      obtain ⟨u, hu⟩ := hK_prod y hyK
      let u' : Fin (j + 1) → G := Fin.cons ((a i) ^ ((n : ℤ) * t)) u
      refine ⟨u', ?_⟩
      dsimp only [u']
      rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [← hu]
      congr 1
      dsimp only [g_pow, mi]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
      congr 1
      push_cast
      ring

/-- **Step 1**: Every finitely generated virtually nilpotent group `G` has a definable finite-index
normal nilpotent subgroup `N₀ ⊴ G`, which is itself finitely generated and interpretable in `G`. -/
theorem exists_definable_normal_nilpotent_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (hvn : Group.IsVirtuallyNilpotent G) :
    ∃ N₀ : Subgroup G, N₀.Normal ∧ Group.IsNilpotent N₀ ∧ N₀.FiniteIndex ∧ Group.FG N₀ ∧
      Interpretable Language.group N₀ Language.group G := by
  classical
  obtain ⟨N, hN_nilp, hN_fi⟩ := hvn
  let N₀ : Subgroup G := N.normalCore
  have hN₀_norm : N₀.Normal := N.normalCore_normal
  have hN₀_fi : N₀.FiniteIndex := @Subgroup.finiteIndex_normalCore G _ N hN_fi
  have hN₀_le : N₀ ≤ N := N.normalCore_le
  have hN₀_nilp : Group.IsNilpotent N₀ := by
    obtain ⟨c, hc⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).mp hN_nilp
    have hmono : ∀ k : ℕ, N₀.lowerCentralSeries k ≤ N.lowerCentralSeries k := by
      intro k
      induction k with
      | zero => exact hN₀_le
      | succ k ih =>
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mono ih hN₀_le
    exact Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot
      (le_bot_iff.mp ((hmono c).trans (le_of_eq hc)))
  have hN₀_fg : Group.FG N₀ := @Subgroup.fg_of_index_ne_zero G _ N₀ _ hN₀_fi
  obtain ⟨d, C_sub, a_sub, hC0_sub, hCd_sub, hstep_sub⟩ :=
    @hasCyclicNormalSeries_of_fg_nilpotent N₀ _ hN₀_fg hN₀_nilp
  let C : Fin (d + 1) → Subgroup G := fun k ↦ (C_sub k).map N₀.subtype
  let a : Fin d → G := fun i ↦ (a_sub i : G)
  have hC0 : C 0 = ⊥ := by dsimp only [C]; rw [hC0_sub, Subgroup.map_bot]
  have hCd : C (Fin.last d) = N₀ := by
    dsimp only [C]
    rw [hCd_sub, Subgroup.map_top, Subgroup.range_subtype]
  have hstep : ∀ i : Fin d, C i.castSucc ≤ C i.succ ∧
      (∀ x ∈ C i.castSucc, ∀ y ∈ C i.succ, y * x * y⁻¹ ∈ C i.castSucc) ∧
      C i.succ = Subgroup.closure (insert (a i) (C i.castSucc : Set G)) := by
    intro i
    refine ⟨Subgroup.map_mono (hstep_sub i).1, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact ⟨y * x * y⁻¹, (hstep_sub i).2.1 x hx y hy, rfl⟩
    · dsimp only [C, a]
      rw [(hstep_sub i).2.2, MonoidHom.map_closure, Set.image_insert_eq]
      rfl
  let m : ℕ := N₀.index
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (@Subgroup.index_ne_zero G _ N₀ hN₀_fi)
  have hpow_mem : ∀ g : G, g ^ m ∈ N₀ := fun g ↦ by
    have hcard : Nat.card (G ⧸ N₀) = m := rfl
    have h1 : (QuotientGroup.mk g : G ⧸ N₀) ^ m = 1 := by
      rw [← hcard]; exact pow_card_eq_one'
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1
  obtain ⟨K, hK_le_Cd, hK_fi, hK_prod⟩ :=
    exists_finiteIndex_prod_pow_of_hasCyclicNormalSeries hC0 hstep hm_pos d le_rfl
  have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
  rw [hlast, hCd] at hK_le_Cd hK_fi
  have hfin_cosets : Finite (N₀ ⧸ K.subgroupOf N₀) :=
    @Subgroup.finite_quotient_of_finiteIndex _ _ _ hK_fi
  let r : ℕ := Nat.card (N₀ ⧸ K.subgroupOf N₀)
  let e_coset : Fin r ≃ (N₀ ⧸ K.subgroupOf N₀) :=
    (Finite.equivFin (N₀ ⧸ K.subgroupOf N₀)).symm
  let t0 : Fin r → N₀ := fun j ↦ Classical.choose (QuotientGroup.mk_surjective (e_coset j))
  let t : Fin r → G := fun j ↦ (t0 j : G)
  have ht_mem (j : Fin r) : t j ∈ N₀ := (t0 j).2
  have ht_spec (j : Fin r) :
      QuotientGroup.mk (⟨t j, ht_mem j⟩ : N₀) = e_coset j :=
    Classical.choose_spec (QuotientGroup.mk_surjective (e_coset j))
  let A : Set G := Set.range t
  let prodPowTerm : Language.group[[A]].Term (Fin 1 ⊕ Fin d) :=
    listProdGroupTerm (List.ofFn fun k : Fin d ↦
      BaumslagSolitarOne.powGroupTerm (Term.var (Sum.inr k)) m)
  let branch (j : Fin r) : Language.group[[A]].Formula (Fin 1) :=
    (Term.equal (Term.var (Sum.inl 0))
      (groupConstTerm (⟨t j, j, rfl⟩ : A) (Fin 1 ⊕ Fin d) * prodPowTerm)).iExs (Fin d)
  let φ : Language.group[[A]].Formula (Fin 1) := Formula.iSup branch
  have hφ : ∀ v : Fin 1 → G, φ.Realize v ↔ v 0 ∈ N₀ := by
    intro v
    simp only [φ, Formula.realize_iSup, branch, Formula.realize_iExs, Formula.realize_equal,
      TauCeti.Group.realize_coeff_mul, Term.realize_var, Sum.elim_inl, realize_groupConstTerm,
      prodPowTerm, realize_listProdGroupTerm, List.map_ofFn, Function.comp_def,
      BaumslagSolitarOne.realize_powGroupTerm, Sum.elim_inr]
    constructor
    · rintro ⟨j, u, hEq⟩
      rw [hEq]
      refine N₀.mul_mem (ht_mem j) ?_
      have hlist : ∀ l : List G, (∀ z ∈ l, z ∈ N₀) → l.prod ∈ N₀ := by
        intro l
        induction l with
        | nil => intro _; exact N₀.one_mem
        | cons z zs ih =>
          intro hmem
          rw [List.prod_cons]
          exact N₀.mul_mem (hmem z (List.mem_cons_self ..))
            (ih fun w hw ↦ hmem w (List.mem_cons_of_mem z hw))
      refine hlist _ fun z hz ↦ ?_
      rw [List.mem_ofFn] at hz
      obtain ⟨k, rfl⟩ := hz
      exact hpow_mem (u k)
    · intro hvN₀
      let q : N₀ ⧸ K.subgroupOf N₀ := QuotientGroup.mk ⟨v 0, hvN₀⟩
      let j : Fin r := e_coset.symm q
      have hcoset :
          (QuotientGroup.mk (⟨t j, ht_mem j⟩ : N₀) : N₀ ⧸ K.subgroupOf N₀) =
            QuotientGroup.mk ⟨v 0, hvN₀⟩ := by
        rw [ht_spec j, Equiv.apply_symm_apply]
      have hK_mem : (t j)⁻¹ * v 0 ∈ K := by
        have h1 : (⟨t j, ht_mem j⟩ : N₀)⁻¹ * ⟨v 0, hvN₀⟩ ∈ K.subgroupOf N₀ :=
          (QuotientGroup.eq).mp hcoset
        exact h1
      obtain ⟨u, hu⟩ := hK_prod ((t j)⁻¹ * v 0) hK_mem
      refine ⟨j, u, ?_⟩
      rw [← hu, mul_inv_cancel_left]
  exact ⟨N₀, hN₀_norm, hN₀_nilp, hN₀_fi, hN₀_fg,
    interpretable_subgroup_of_definable N₀ A φ hφ⟩

end Group

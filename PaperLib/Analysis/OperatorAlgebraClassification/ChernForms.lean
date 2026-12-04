module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Exterior Forms, Pfaffian Contraction, and Moyal Transport

Develops the finite-dimensional exterior algebra `ExtForm n := Finset (Fin n) → ℂ` with shuffle
signs `extSign` and exterior product `extWedge`, the interior contraction operators `formContr`
and `extContr`, the bivector contraction operator `extContrOp θ`, the exact Pfaffian identity
relating `(extContrOp θ)^[m]` to `Matrix.IsAlternating.pfaffian`, the contraction exponential
`extExpL θ`, its exact degree-0 Pfaffian formula `extExpL_neg_empty`, and the global Moyal
transport equation `chernChar_moyal_transport`.

## Main declarations
- `CStarAlgebra.ExtForm`, `CStarAlgebra.extSign`, `CStarAlgebra.extWedge`
- `CStarAlgebra.formContr`, `CStarAlgebra.extContr`, `CStarAlgebra.extContrOp`
- `CStarAlgebra.extContrOp_iter_single_empty`
- `CStarAlgebra.extExpL`, `CStarAlgebra.extExpL_comp`, `CStarAlgebra.extExpL_neg_empty`
- `CStarAlgebra.hasDerivAt_extExpL`, `CStarAlgebra.chernChar_moyal_transport`
-/

@[expose] public section

namespace CStarAlgebra

/-! ### Section 1: Exterior Algebra `ExtForm n`, Contraction, and Pfaffian Identity -/

section ExteriorAlgebra

/-- Exterior forms on `Fin n` with complex coefficients, indexed by subsets of `Fin n`. -/
abbrev ExtForm (n : ℕ) : Type := Finset (Fin n) → ℂ

/-- Shuffle sign `(-1) ^ #{(a, b) ∈ s × t | b < a}` for multiplying exterior basis elements
`e_s ∧ e_t`. -/
def extSign {n : ℕ} (s t : Finset (Fin n)) : ℂ :=
  (-1 : ℂ) ^ ((s ×ˢ t).filter fun p ↦ p.2 < p.1).card

/-- Definitional expansion of the exterior shuffle sign `extSign s t`. -/
lemma extSign_def {n : ℕ} (s t : Finset (Fin n)) :
    extSign s t = (-1 : ℂ) ^ ((s ×ˢ t).filter fun p ↦ p.2 < p.1).card := rfl

/-- The shuffle sign with an empty left subset equals `1`. -/
@[simp] lemma extSign_empty_left {n : ℕ} (t : Finset (Fin n)) : extSign ∅ t = 1 := by
  simp [extSign]

/-- The shuffle sign with an empty right subset equals `1`. -/
@[simp] lemma extSign_empty_right {n : ℕ} (s : Finset (Fin n)) : extSign s ∅ = 1 := by
  simp [extSign]

/-- Every exterior shuffle sign squares to `1`. -/
lemma extSign_mul_self {n : ℕ} (s t : Finset (Fin n)) : extSign s t * extSign s t = 1 := by
  simp only [extSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Multiplicativity of `extSign` over disjoint unions in the left argument. -/
lemma extSign_union_left {n : ℕ} {s₁ s₂ : Finset (Fin n)} (h : Disjoint s₁ s₂)
    (t : Finset (Fin n)) :
    extSign (s₁ ∪ s₂) t = extSign s₁ t * extSign s₂ t := by
  simp only [extSign, ← pow_add]
  congr 1
  have hprod : (s₁ ∪ s₂) ×ˢ t = s₁ ×ˢ t ∪ s₂ ×ˢ t := Finset.union_product
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  have h1 : p.1 ∈ s₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
  have h2 : p.1 ∈ s₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).1
  exact Finset.disjoint_left.mp h h1 h2

/-- Multiplicativity of `extSign` over disjoint unions in the right argument. -/
lemma extSign_union_right {n : ℕ} (s : Finset (Fin n)) {t₁ t₂ : Finset (Fin n)}
    (h : Disjoint t₁ t₂) :
    extSign s (t₁ ∪ t₂) = extSign s t₁ * extSign s t₂ := by
  simp only [extSign, ← pow_add]
  congr 1
  have hprod : s ×ˢ (t₁ ∪ t₂) = s ×ˢ t₁ ∪ s ×ˢ t₂ := Finset.product_union
  rw [hprod, Finset.filter_union, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
  have h1 : p.2 ∈ t₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
  have h2 : p.2 ∈ t₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
  exact Finset.disjoint_left.mp h h1 h2

/-- Associativity cocycle identity for `extSign` on pairwise disjoint subsets. -/
lemma extSign_assoc {n : ℕ} {s t u : Finset (Fin n)} (hst : Disjoint s t)
    (_hsu : Disjoint s u) (htu : Disjoint t u) :
    extSign s t * extSign (s ∪ t) u = extSign s (t ∪ u) * extSign t u := by
  rw [extSign_union_left hst, extSign_union_right s htu]
  ring

/-- Graded-commutativity sign relation for `extSign` on disjoint subsets. -/
lemma extSign_comm {n : ℕ} {s t : Finset (Fin n)} (h : Disjoint s t) :
    extSign t s = (-1 : ℂ) ^ (s.card * t.card) * extSign s t := by
  have hcard : ((s ×ˢ t).filter fun p ↦ p.2 < p.1).card +
      ((t ×ˢ s).filter fun p ↦ p.2 < p.1).card = s.card * t.card := by
    have hbij : ((t ×ˢ s).filter fun p ↦ p.2 < p.1).card =
        ((s ×ˢ t).filter fun p ↦ p.1 < p.2).card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
        (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨(q.2, q.1), by simp [hq.1.1, hq.1.2, hq.2], rfl⟩
    rw [hbij, ← Finset.card_union_of_disjoint]
    · have hunion : ((s ×ˢ t).filter fun p ↦ p.2 < p.1) ∪
          ((s ×ˢ t).filter fun p ↦ p.1 < p.2) = s ×ˢ t := by
        ext ⟨a, b⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        refine ⟨fun hr ↦ hr.elim And.left And.left, fun hab ↦ ?_⟩
        have hne : a ≠ b := fun heq ↦ Finset.disjoint_left.mp h hab.1 (heq ▸ hab.2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hab, hlt⟩
        · exact Or.inl ⟨hab, hgt⟩
      rw [hunion, Finset.card_product]
    · refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  have hmul : extSign s t * extSign t s = (-1 : ℂ) ^ (s.card * t.card) := by
    simp only [extSign, ← pow_add, hcard]
  calc extSign t s = (extSign s t * extSign s t) * extSign t s := by rw [extSign_mul_self, one_mul]
    _ = (extSign s t * extSign t s) * extSign s t := by ring
    _ = (-1 : ℂ) ^ (s.card * t.card) * extSign s t := by rw [hmul]

/-- Shuffle sign of a singleton `{a}` against a subset `t`. -/
lemma extSign_singleton_left {n : ℕ} (a : Fin n) (t : Finset (Fin n)) :
    extSign {a} t = (-1 : ℂ) ^ (t.filter (· < a)).card := by
  simp only [extSign]
  congr 1
  refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext (hp₁.1.1.trans hp₂.1.1.symm) heq
  · simp only [Finset.mem_filter] at hb
    exact ⟨(a, b), by simp [hb.1, hb.2], rfl⟩

/-- Shuffle sign of a subset `s` against a singleton `{a}`. -/
lemma extSign_singleton_right {n : ℕ} (s : Finset (Fin n)) (a : Fin n) :
    extSign s {a} = (-1 : ℂ) ^ (s.filter (a < ·)).card := by
  simp only [extSign]
  congr 1
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp ⊢
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
    exact Prod.ext heq (hp₁.1.2.trans hp₂.1.2.symm)
  · simp only [Finset.mem_filter] at hb
    exact ⟨(b, a), by simp [hb.1, hb.2], rfl⟩

/-- Insertion formula for `extSign` when inserting a fresh element on the left. -/
lemma extSign_insert_left {n : ℕ} {a : Fin n} {s : Finset (Fin n)} (ha : a ∉ s)
    (t : Finset (Fin n)) :
    extSign (insert a s) t = (-1 : ℂ) ^ (t.filter (· < a)).card * extSign s t := by
  rw [show insert a s = {a} ∪ s by simp, extSign_union_left (by simp [ha]),
    extSign_singleton_left]

/-- Insertion formula for `extSign` when inserting a fresh element on the right. -/
lemma extSign_insert_right {n : ℕ} (s : Finset (Fin n)) {a : Fin n} {t : Finset (Fin n)}
    (ha : a ∉ t) :
    extSign s (insert a t) = (-1 : ℂ) ^ (s.filter (a < ·)).card * extSign s t := by
  rw [show insert a t = {a} ∪ t by simp, extSign_union_right s (by simp [ha]),
    extSign_singleton_right]

/-- Exterior (wedge) product on `ExtForm n`. -/
def extWedge {n : ℕ} (α β : ExtForm n) : ExtForm n :=
  fun u ↦ ∑ s ∈ u.powerset, extSign s (u \ s) * α s * β (u \ s)

/-- Coefficient evaluation of the exterior product `extWedge α β` at subset `u`. -/
lemma extWedge_apply {n : ℕ} (α β : ExtForm n) (u : Finset (Fin n)) :
    extWedge α β u = ∑ s ∈ u.powerset, extSign s (u \ s) * α s * β (u \ s) := rfl

/-- Left absorption of zero for the exterior product `extWedge`. -/
lemma extWedge_zero_left {n : ℕ} (β : ExtForm n) : extWedge 0 β = 0 := by
  ext u; simp [extWedge]

/-- Right absorption of zero for the exterior product `extWedge`. -/
lemma extWedge_zero_right {n : ℕ} (α : ExtForm n) : extWedge α 0 = 0 := by
  ext u; simp [extWedge]

/-- Left additivity of the exterior product `extWedge`. -/
lemma extWedge_add_left {n : ℕ} (α₁ α₂ β : ExtForm n) :
    extWedge (α₁ + α₂) β = extWedge α₁ β + extWedge α₂ β := by
  ext u
  simp only [extWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Right additivity of the exterior product `extWedge`. -/
lemma extWedge_add_right {n : ℕ} (α β₁ β₂ : ExtForm n) :
    extWedge α (β₁ + β₂) = extWedge α β₁ + extWedge α β₂ := by
  ext u
  simp only [extWedge, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Left scalar homogeneity of the exterior product `extWedge`. -/
lemma extWedge_smul_left {n : ℕ} (c : ℂ) (α β : ExtForm n) :
    extWedge (c • α) β = c • extWedge α β := by
  ext u
  simp only [extWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Right scalar homogeneity of the exterior product `extWedge`. -/
lemma extWedge_smul_right {n : ℕ} (c : ℂ) (α β : ExtForm n) :
    extWedge α (c • β) = c • extWedge α β := by
  ext u
  simp only [extWedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ by ring

/-- Finite-sum linearity of `extWedge` in its left argument. -/
lemma extWedge_sum_left {n : ℕ} {ι : Type*} (I : Finset ι) (f : ι → ExtForm n) (β : ExtForm n) :
    extWedge (∑ i ∈ I, f i) β = ∑ i ∈ I, extWedge (f i) β := by
  induction I using Finset.cons_induction with
  | empty => simp [extWedge_zero_left]
  | cons a s ha ih => rw [Finset.sum_cons, extWedge_add_left, ih, Finset.sum_cons]

/-- Finite-sum linearity of `extWedge` in its right argument. -/
lemma extWedge_sum_right {n : ℕ} {ι : Type*} (I : Finset ι) (α : ExtForm n) (f : ι → ExtForm n) :
    extWedge α (∑ i ∈ I, f i) = ∑ i ∈ I, extWedge α (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [extWedge_zero_right]
  | cons a s ha ih => rw [Finset.sum_cons, extWedge_add_right, ih, Finset.sum_cons]

/-- Exterior product of two basis forms `Pi.single s a` and `Pi.single t b`. -/
lemma extWedge_single {n : ℕ} (s t : Finset (Fin n)) (a b : ℂ) :
    extWedge (Pi.single s a) (Pi.single t b) =
      if Disjoint s t then (extSign s t * a * b) • Pi.single (s ∪ t) 1 else 0 := by
  ext u
  simp only [extWedge]
  split_ifs with hdisj
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hu : u = s ∪ t
    · subst hu
      rw [Finset.sum_eq_single s]
      · have hsdiff : (s ∪ t) \ s = t := Finset.union_sdiff_cancel_left hdisj
        simp [hsdiff]
      · intro r _ hrs
        simp [hrs]
      · intro hs_not
        exact absurd (Finset.mem_powerset.mpr Finset.subset_union_left) hs_not
    · simp only [hu, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      by_cases hrs : r = s
      · subst hrs
        have hne : u \ r ≠ t := by
          intro heq
          apply hu
          rw [← heq, Finset.union_sdiff_of_subset (Finset.mem_powerset.mp hr)]
        simp [hne]
      · simp [hrs]
  · simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    by_cases hrs : r = s
    · subst hrs
      have hne : u \ r ≠ t := by
        intro heq
        exact hdisj (heq ▸ Finset.disjoint_sdiff)
      simp [hne]
    · simp [hrs]

/-- Interior contraction $\iota_a$ on `V`-valued exterior forms `Finset (Fin n) → V`. -/
def formContr {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n)
    (ω : Finset (Fin n) → V) : Finset (Fin n) → V :=
  fun t ↦ if a ∈ t then 0 else ((-1 : ℂ) ^ (t.filter (· < a)).card) • ω (insert a t)

/-- Coefficient evaluation of the interior contraction `formContr a ω` at subset `t`. -/
lemma formContr_apply {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n)
    (ω : Finset (Fin n) → V) (t : Finset (Fin n)) :
    formContr a ω t = if a ∈ t then 0 else ((-1 : ℂ) ^ (t.filter (· < a)).card) • ω (insert a t) :=
  rfl

/-- Interior contraction $\iota_a$ on scalar exterior forms `ExtForm n`. -/
abbrev extContr {n : ℕ} (a : Fin n) (ω : ExtForm n) : ExtForm n :=
  formContr a ω

/-- Interior contraction `formContr a` maps the zero form to zero. -/
lemma formContr_zero {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n) :
    formContr a (0 : Finset (Fin n) → V) = 0 := by
  ext t; simp [formContr]

/-- Additivity of interior contraction `formContr a`. -/
lemma formContr_add {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n)
    (ω₁ ω₂ : Finset (Fin n) → V) :
    formContr a (ω₁ + ω₂) = formContr a ω₁ + formContr a ω₂ := by
  ext t
  simp only [formContr, Pi.add_apply]
  split_ifs <;> simp [smul_add]

/-- Subtraction preservation of interior contraction `formContr a`. -/
lemma formContr_sub {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n)
    (ω₁ ω₂ : Finset (Fin n) → V) :
    formContr a (ω₁ - ω₂) = formContr a ω₁ - formContr a ω₂ := by
  ext t
  simp only [formContr, Pi.sub_apply]
  split_ifs <;> simp [smul_sub]

/-- Complex-scalar homogeneity of interior contraction `formContr a`. -/
lemma formContr_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] (a : Fin n)
    (c : ℂ) (ω : Finset (Fin n) → V) :
    formContr a (c • ω) = c • formContr a ω := by
  ext t
  simp only [formContr, Pi.smul_apply]
  split_ifs
  · simp
  · exact smul_comm _ _ _

/-- Finite-sum linearity of interior contraction `formContr a`. -/
lemma formContr_sum {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    (a : Fin n) (I : Finset ι) (f : ι → Finset (Fin n) → V) :
    formContr a (∑ i ∈ I, f i) = ∑ i ∈ I, formContr a (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [formContr_zero]
  | cons i s hi ih => rw [Finset.sum_cons, formContr_add, ih, Finset.sum_cons]

/-- Naturality of `formContr a` under `ℂ`-linear maps applied coefficientwise. -/
lemma formContr_map {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (a : Fin n) (ω : Finset (Fin n) → V) :
    formContr a (fun t ↦ f (ω t)) = fun t ↦ f (formContr a ω t) := by
  ext t
  simp only [formContr]
  split_ifs <;> simp

/-- Nilpotency of interior contraction: applying `formContr a` twice yields zero. -/
lemma formContr_self {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : Fin n) (ω : Finset (Fin n) → V) :
    formContr a (formContr a ω) = 0 := by
  ext t
  simp only [formContr, Pi.zero_apply]
  by_cases ht : a ∈ t
  · simp [ht]
  · simp [ht]

/-- Anticommutativity of interior contractions `formContr a` and `formContr b`. -/
lemma formContr_anticomm {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a b : Fin n) (ω : Finset (Fin n) → V) :
    formContr a (formContr b ω) = -formContr b (formContr a ω) := by
  by_cases hab : a = b
  · subst hab; simp [formContr_self]
  ext t
  simp only [formContr, Pi.neg_apply]
  by_cases ha : a ∈ t
  · by_cases hb : b ∈ t
    · simp [ha, hb]
    · simp [ha, hb, Finset.mem_insert_of_mem ha]
  · by_cases hb : b ∈ t
    · simp [ha, hb, Finset.mem_insert_of_mem hb]
    · have ha_ins : a ∉ insert b t := by simp [hab, ha]
      have hb_ins : b ∉ insert a t := by simp [Ne.symm hab, hb]
      simp only [ha, hb, ha_ins, hb_ins, ↓reduceIte, smul_smul, Finset.insert_comm a b t]
      rw [← neg_smul]
      congr 1
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hf1 : (insert a t).filter (· < b) = insert a (t.filter (· < b)) := by
          simp [Finset.filter_insert, hlt]
        have hf2 : (insert b t).filter (· < a) = t.filter (· < a) := by
          simp [Finset.filter_insert, not_lt.mpr hlt.le]
        rw [hf1, hf2, Finset.card_insert_of_notMem (by simp [ha]), pow_succ]
        ring
      · have hf1 : (insert a t).filter (· < b) = t.filter (· < b) := by
          simp [Finset.filter_insert, not_lt.mpr hgt.le]
        have hf2 : (insert b t).filter (· < a) = insert b (t.filter (· < a)) := by
          simp [Finset.filter_insert, hgt]
        rw [hf1, hf2, Finset.card_insert_of_notMem (by simp [hb]), pow_succ]
        ring

/-- Action of scalar interior contraction `extContr a` on a basis form `Pi.single S c`. -/
lemma extContr_single {n : ℕ} (a : Fin n) (S : Finset (Fin n)) (c : ℂ) :
    extContr a (Pi.single S c) =
      if a ∈ S then ((-1 : ℂ) ^ ((S.erase a).filter (· < a)).card * c) •
        Pi.single (S.erase a) 1 else 0 := by
  ext t
  simp only [extContr, formContr]
  by_cases hS : a ∈ S <;> by_cases ht : a ∈ t
  · simp only [hS, ht, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    have hne : t ≠ S.erase a := fun heq ↦ Finset.notMem_erase a S (heq ▸ ht)
    simp [hne]
  · simp only [hS, ht, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hteq : t = S.erase a
    · subst hteq
      rw [Finset.insert_erase hS]
      simp
    · have hne : insert a t ≠ S := fun heq ↦ by
        apply hteq
        rw [← heq, Finset.erase_insert ht]
      simp [hne, hteq]
  · simp [hS, ht]
  · simp only [hS, ht, ↓reduceIte, Pi.zero_apply, smul_eq_mul, Pi.single_apply]
    have hne : insert a t ≠ S := fun heq ↦ hS (heq ▸ Finset.mem_insert_self a t)
    simp [hne]

/-- Bivector contraction operator
$L_\theta(\omega) = \frac{1}{2} \sum_{a, b} \theta_{ab} \iota_b \iota_a \omega$ on `ExtForm n`. -/
noncomputable def extContrOp {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω : ExtForm n) : ExtForm n :=
  ((1 / 2 : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • extContr b (extContr a ω)

/-- Definitional expansion of the bivector contraction operator `extContrOp θ`. -/
lemma extContrOp_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω : ExtForm n) :
    extContrOp θ ω =
      ((1 / 2 : ℂ)) • ∑ a : Fin n, ∑ b : Fin n, (θ a b : ℂ) • extContr b (extContr a ω) := rfl

/-- The bivector contraction operator vanishes for the zero matrix. -/
@[simp] lemma extContrOp_zero_matrix {n : ℕ} (ω : ExtForm n) :
    extContrOp (0 : Matrix (Fin n) (Fin n) ℝ) ω = 0 := by
  simp [extContrOp]

/-- The bivector contraction operator maps the zero form to zero. -/
lemma extContrOp_zero {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) : extContrOp θ 0 = 0 := by
  simp [extContrOp, formContr_zero]

/-- Additivity of the bivector contraction operator `extContrOp θ`. -/
lemma extContrOp_add {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω₁ ω₂ : ExtForm n) :
    extContrOp θ (ω₁ + ω₂) = extContrOp θ ω₁ + extContrOp θ ω₂ := by
  simp only [extContrOp, formContr_add, smul_add, Finset.sum_add_distrib]

/-- Subtraction preservation of the bivector contraction operator `extContrOp θ`. -/
lemma extContrOp_sub {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω₁ ω₂ : ExtForm n) :
    extContrOp θ (ω₁ - ω₂) = extContrOp θ ω₁ - extContrOp θ ω₂ := by
  simp only [extContrOp, formContr_sub, smul_sub, Finset.sum_sub_distrib]

/-- Complex-scalar homogeneity of the bivector contraction operator `extContrOp θ`. -/
lemma extContrOp_smul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (ω : ExtForm n) :
    extContrOp θ (c • ω) = c • extContrOp θ ω := by
  simp only [extContrOp, extContr, formContr_smul]
  have h1 : ∀ a b : Fin n, (θ a b : ℂ) • (c • formContr b (formContr a ω)) =
      c • ((θ a b : ℂ) • formContr b (formContr a ω)) := fun a b ↦ smul_comm _ _ _
  simp_rw [h1, ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- Finite-sum linearity of the bivector contraction operator `extContrOp θ`. -/
lemma extContrOp_sum {n : ℕ} {ι : Type*} (θ : Matrix (Fin n) (Fin n) ℝ)
    (I : Finset ι) (f : ι → ExtForm n) :
    extContrOp θ (∑ i ∈ I, f i) = ∑ i ∈ I, extContrOp θ (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [extContrOp_zero]
  | cons i s hi ih => rw [Finset.sum_cons, extContrOp_add, ih, Finset.sum_cons]

/-- Every iterate of `extContrOp θ` maps the zero form to zero. -/
lemma extContrOp_iter_zero {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (extContrOp θ)^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, extContrOp_zero]

/-- Additivity of the `k`-th iterate `(extContrOp θ)^[k]`. -/
lemma extContrOp_iter_add {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (ω₁ ω₂ : ExtForm n) :
    (extContrOp θ)^[k] (ω₁ + ω₂) = (extContrOp θ)^[k] ω₁ + (extContrOp θ)^[k] ω₂ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, extContrOp_add]

/-- Complex-scalar homogeneity of the `k`-th iterate `(extContrOp θ)^[k]`. -/
lemma extContrOp_iter_smul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (c : ℂ)
    (ω : ExtForm n) :
    (extContrOp θ)^[k] (c • ω) = c • (extContrOp θ)^[k] ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      extContrOp_smul]

/-- Finite-sum linearity of the `k`-th iterate `(extContrOp θ)^[k]`. -/
lemma extContrOp_iter_sum {n : ℕ} {ι : Type*} (θ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (I : Finset ι) (f : ι → ExtForm n) :
    (extContrOp θ)^[k] (∑ i ∈ I, f i) = ∑ i ∈ I, (extContrOp θ)^[k] (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [extContrOp_iter_zero]
  | cons i s hi ih => rw [Finset.sum_cons, extContrOp_iter_add, ih, Finset.sum_cons]

/-- Applying `extContrOp θ` drops the homogeneous degree of a form by `2`. -/
lemma extContrOp_degree_drop {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) {ω : ExtForm n} {d : ℕ}
    (hω : ∀ s, ω s ≠ 0 → s.card = d) (t : Finset (Fin n)) (ht : extContrOp θ ω t ≠ 0) :
    t.card + 2 = d := by
  by_contra hne
  apply ht
  simp only [extContrOp, Pi.smul_apply, Finset.sum_apply]
  suffices h0 : ∀ a b : Fin n, extContr b (extContr a ω) t = 0 by simp [h0]
  intro a b
  simp only [extContr, formContr]
  split_ifs with hb ha
  · rfl
  · simp
  · have hcard : (insert a (insert b t)).card = t.card + 2 := by
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb]
    have hzero : ω (insert a (insert b t)) = 0 := by
      by_contra hw; exact hne (hcard ▸ hω _ hw)
    simp [hzero]

/-- Applying `(extContrOp θ)^[k]` drops the homogeneous degree of a form by `2 * k`. -/
lemma extContrOp_iter_degree_drop {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) {ω : ExtForm n}
    {d : ℕ} (hω : ∀ s, ω s ≠ 0 → s.card = d) : ∀ (k : ℕ) (t : Finset (Fin n)),
    (extContrOp θ)^[k] ω t ≠ 0 → t.card + 2 * k = d
  | 0, t, ht => by simpa using hω t ht
  | k + 1, t, ht => by
    rw [Function.iterate_succ_apply'] at ht
    have hdrop := extContrOp_degree_drop θ
      (d := d - 2 * k)
      (fun s hs ↦ by
        have := extContrOp_iter_degree_drop θ hω k s hs
        omega) t ht
    have hle : 2 * k ≤ d := by
      by_contra hlt
      push Not at hlt
      have hz : (extContrOp θ)^[k] ω = 0 := by
        ext s; by_contra hs
        have := extContrOp_iter_degree_drop θ hω k s hs
        omega
      rw [hz, extContrOp_zero] at ht
      exact ht rfl
    omega

/-- The `k`-th iterate `(extContrOp θ)^[k]` vanishes identically whenever `n < 2 * k`. -/
lemma extContrOp_iter_eq_zero_of_two_mul_gt {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hk : n < 2 * k) (ω : ExtForm n) :
    (extContrOp θ)^[k] ω = 0 := by
  have hdecomp : ω = ∑ S : Finset (Fin n), ω S • Pi.single S (1 : ℂ) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  rw [hdecomp, extContrOp_iter_sum]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [extContrOp_iter_smul]
  suffices h0 : (extContrOp θ)^[k] (Pi.single S (1 : ℂ)) = 0 by simp [h0]
  ext t
  by_contra ht
  have hdrop := extContrOp_iter_degree_drop θ (d := S.card)
    (fun s hs ↦ by
      by_contra hne
      have hne' : s ≠ S := fun h ↦ hne (h ▸ rfl)
      exact hs (by simp [hne'])) k t ht
  have hle : S.card ≤ n := by simpa using S.card_le_univ
  omega

/-- The `(n + 1)`-st iterate `(extContrOp θ)^[n + 1]` vanishes on all exterior forms. -/
lemma extContrOp_iter_succ_n {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω : ExtForm n) :
    (extContrOp θ)^[n + 1] ω = 0 :=
  extContrOp_iter_eq_zero_of_two_mul_gt θ (n + 1) (by omega) ω

private lemma iter_add_of_sq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L₀ L' : V →ₗ[ℂ] V) (hsq : ∀ x, L₀ (L₀ x) = 0) (hcomm : ∀ x, L₀ (L' x) = L' (L₀ x)) :
    ∀ (m : ℕ) (x : V),
      (L₀ + L')^[m + 1] x = ((m + 1 : ℕ) : ℂ) • (L'^[m] (L₀ x)) + L'^[m + 1] x
  | 0, x => by simp
  | m + 1, x => by
    rw [Function.iterate_succ_apply', iter_add_of_sq_zero L₀ L' hsq hcomm m x]
    have hL₀L' : ∀ k y, L₀ (L'^[k] y) = L'^[k] (L₀ y) := fun k ↦ by
      induction k with
      | zero => intro y; rfl
      | succ k ih =>
        intro y
        rw [Function.iterate_succ_apply' (f := L'), hcomm, ih,
          ← Function.iterate_succ_apply' (f := L')]
    simp only [LinearMap.add_apply, map_add, map_smul, hL₀L', hsq]
    have h0 : L'^[m] (0 : V) = 0 := by
      clear * -; induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [h0, zero_add]
    have hsc : ((m + 1 : ℕ) : ℂ) • L' (L'^[m] (L₀ x)) + L' (L'^[m] (L₀ x)) =
        (((m + 1) + 1 : ℕ) : ℂ) • L' (L'^[m] (L₀ x)) := by
      conv_lhs => rhs; rw [← one_smul ℂ (L' (L'^[m] (L₀ x)))]
      rw [← add_smul]; congr 1; push_cast; ring
    rw [← Function.iterate_succ_apply' (f := L') m (L₀ x)] at hsc
    rw [← Function.iterate_succ_apply' (f := L') (m + 1) x,
      ← Function.iterate_succ_apply' (f := L') m (L₀ x)]
    rw [← add_assoc, hsc]

private lemma orderEmbOfFin_erase_two {n m : ℕ} {S : Finset (Fin n)} (hS : S.card = 2 * (m + 1))
    (k : Fin (2 * m + 1)) :
    let e := S.orderEmbOfFin hS
    let s₀ := e 0
    let b := e (Fin.cast (by omega) k.succ)
    let T := (S.erase s₀).erase b
    have hT : T.card = 2 * m := by
      have hs₀ : s₀ ∈ S := Finset.orderEmbOfFin_mem S hS 0
      have hb_mem : b ∈ S := Finset.orderEmbOfFin_mem S hS _
      have hb_ne : b ≠ s₀ := (e.strictMono (by simp [Fin.lt_def])).ne'
      have hb_in : b ∈ S.erase s₀ := Finset.mem_erase.mpr ⟨hb_ne, hb_mem⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem hs₀, hS]
      omega
    ∀ j : Fin (2 * m),
      T.orderEmbOfFin hT j = e (Fin.cast (by omega) (k.succAbove j).succ) := by
  intro e s₀ b T hT
  let f : Fin (2 * m) ↪o Fin n :=
    OrderEmbedding.ofStrictMono
      (fun j ↦ e (Fin.cast (by omega) (k.succAbove j).succ))
      (fun j₁ j₂ hj ↦ e.strictMono (show
        ((Fin.cast (by omega) (k.succAbove j₁).succ : Fin (2 * (m + 1))) : ℕ) <
          ((Fin.cast (by omega) (k.succAbove j₂).succ : Fin (2 * (m + 1))) : ℕ) from
        Nat.succ_lt_succ (Fin.strictMono_succAbove k hj)))
  have hrange : Set.range f = (T : Set (Fin n)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe, T, Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨?_, ?_, Finset.orderEmbOfFin_mem S hS _⟩
      · intro heq
        have hidx := e.injective heq
        have hval : ((k.succAbove j).succ : ℕ) = (k.succ : ℕ) := congrArg Fin.val hidx
        exact Fin.succAbove_ne k j (Fin.ext (Nat.succ.inj hval))
      · exact (e.strictMono (by simp [Fin.lt_def])).ne'
    · rintro ⟨hxb, hxs₀, hxS⟩
      have hx_range : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hxS
      obtain ⟨i, rfl⟩ := hx_range
      have hi0 : i ≠ 0 := fun h0 ↦ hxs₀ (by rw [h0])
      let i₁ : Fin ((2 * m + 1) + 1) := Fin.cast (by omega) i
      have hi₁ : i₁ ≠ 0 := fun h0 ↦ hi0 (Fin.ext (congrArg Fin.val h0))
      let i' : Fin (2 * m + 1) := i₁.pred hi₁
      have hi_eq : i = Fin.cast (by omega) i'.succ := by
        ext
        have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h0 ↦ hi0 (Fin.ext h0))
        change (i : ℕ) = (i : ℕ) - 1 + 1
        omega
      have hik : i' ≠ k := fun heq ↦ hxb (by rw [hi_eq, heq])
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hik
      exact ⟨j, by change e (Fin.cast _ (k.succAbove j).succ) = e i; rw [hj, ← hi_eq]⟩
  have heq_emb : T.orderEmbOfFin hT = f := by
    apply OrderEmbedding.eq_of_range_eq
    rw [Finset.range_orderEmbOfFin, hrange]
  intro j
  exact congrFun (congrArg DFunLike.coe heq_emb) j

/-- **Exact Pfaffian Contraction Identity**: for any alternating matrix `θ` and any subset `S`
of cardinality `2m`, applying `extContrOp θ` `m` times to the basis form `e_S` yields
`m! * Pf(θ_S)` in degree `0`. -/
theorem extContrOp_iter_single_empty {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) : ∀ {m : ℕ} (S : Finset (Fin n)) (hS : S.card = 2 * m),
    ((extContrOp θ)^[m] (Pi.single S (1 : ℂ))) ∅ =
      (m.factorial : ℂ) *
        (((hθ.submatrix (fun i : Fin (2 * m) ↦ S.orderEmbOfFin hS i)).pfaffian : ℝ) : ℂ)
  | 0, S, hS => by
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp
  | m + 1, S, hS => by
    let e := S.orderEmbOfFin hS
    let s₀ : Fin n := e 0
    have hs₀ : s₀ ∈ S := Finset.orderEmbOfFin_mem S hS 0
    let L₀ : ExtForm n →ₗ[ℂ] ExtForm n :=
      { toFun := fun ω ↦ ∑ b ∈ Finset.univ.erase s₀,
          (θ s₀ b : ℂ) • extContr b (extContr s₀ ω)
        map_add' := fun ω₁ ω₂ ↦ by
          simp only [formContr_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c ω ↦ by
          simp only [RingHom.id_apply, extContr, formContr_smul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ smul_comm _ _ _ }
    let L' : ExtForm n →ₗ[ℂ] ExtForm n :=
      { toFun := fun ω ↦ (1 / 2 : ℂ) • ∑ a ∈ Finset.univ.erase s₀,
          ∑ b ∈ Finset.univ.erase s₀, (θ a b : ℂ) • extContr b (extContr a ω)
        map_add' := fun ω₁ ω₂ ↦ by
          simp only [formContr_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun c ω ↦ by
          simp only [RingHom.id_apply, extContr, formContr_smul]
          have h1 : ∀ a b : Fin n, (θ a b : ℂ) • (c • formContr b (formContr a ω)) =
              c • ((θ a b : ℂ) • formContr b (formContr a ω)) := fun a b ↦ smul_comm _ _ _
          simp_rw [h1, ← Finset.smul_sum]
          exact smul_comm _ _ _ }
    have hsplit : ∀ ω, extContrOp θ ω = (L₀ + L') ω := fun ω ↦ by
      simp only [extContrOp, LinearMap.add_apply, L₀, L', LinearMap.coe_mk, AddHom.coe_mk,
        extContr]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
      have hdiag : (θ s₀ s₀ : ℂ) • formContr s₀ (formContr s₀ ω) = 0 := by
        simp [hθ.diag_eq_zero]
      rw [hdiag, zero_add]
      have hinner : ∑ a ∈ Finset.univ.erase s₀,
          ∑ b : Fin n, (θ a b : ℂ) • formContr b (formContr a ω) =
          (∑ a ∈ Finset.univ.erase s₀, (θ s₀ a : ℂ) • formContr a (formContr s₀ ω)) +
          ∑ a ∈ Finset.univ.erase s₀,
            ∑ b ∈ Finset.univ.erase s₀, (θ a b : ℂ) • formContr b (formContr a ω) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀)]
        congr 1
        rw [hθ.apply_symm s₀ a, formContr_anticomm s₀ a]
        simp
      rw [hinner, ← add_assoc, ← two_smul ℂ (∑ a ∈ Finset.univ.erase s₀, _), smul_add, smul_smul]
      norm_num
    have hL₀_sq : ∀ ω, L₀ (L₀ ω) = 0 := fun ω ↦ by
      simp only [L₀, LinearMap.coe_mk, AddHom.coe_mk, extContr]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [formContr_sum, formContr_sum]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ ↦ ?_)
      rw [formContr_smul, formContr_smul, formContr_anticomm s₀ c,
        formContr_self, formContr_zero, neg_zero, formContr_zero, smul_zero]
    have hL₀L'_comm : ∀ ω, L₀ (L' ω) = L' (L₀ ω) := fun ω ↦ by
      simp only [L₀, L', LinearMap.coe_mk, AddHom.coe_mk, extContr]
      have hlhs : ∀ b ∈ Finset.univ.erase s₀,
          (θ s₀ b : ℂ) • formContr b (formContr s₀ ((1 / 2 : ℂ) •
            ∑ a ∈ Finset.univ.erase s₀, ∑ c ∈ Finset.univ.erase s₀,
              (θ a c : ℂ) • formContr c (formContr a ω))) =
          (1 / 2 : ℂ) • ∑ a ∈ Finset.univ.erase s₀, ∑ c ∈ Finset.univ.erase s₀,
            (θ a c : ℂ) • ((θ s₀ b : ℂ) •
              formContr c (formContr a (formContr b (formContr s₀ ω)))) := fun b _ ↦ by
        rw [formContr_smul, formContr_smul, smul_comm (θ s₀ b : ℂ) (1 / 2 : ℂ)]
        congr 1
        rw [formContr_sum, formContr_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [formContr_sum, formContr_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [formContr_smul, formContr_smul, smul_comm (θ s₀ b : ℂ) (θ a c : ℂ)]
        congr 2
        have hneg : ∀ (x : Fin n) (η : ExtForm n), formContr x (-η) = -formContr x η := by
          intro x η; rw [← neg_one_smul ℂ, formContr_smul, neg_one_smul]
        rw [formContr_anticomm s₀ c, hneg, formContr_anticomm b c, neg_neg,
          formContr_anticomm s₀ a, hneg, hneg, formContr_anticomm b a, hneg, neg_neg]
      rw [Finset.sum_congr rfl hlhs, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [formContr_sum, formContr_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [formContr_smul, formContr_smul]
    have hiter_eq : (extContrOp θ)^[m + 1] (Pi.single S (1 : ℂ)) =
        (L₀ + L')^[m + 1] (Pi.single S (1 : ℂ)) := by
      have hfn : extContrOp θ = ⇑(L₀ + L') := funext hsplit
      rw [hfn]
    rw [hiter_eq, iter_add_of_sq_zero L₀ L' hL₀_sq hL₀L'_comm m (Pi.single S (1 : ℂ))]
    have hL'_vanish : ∀ (k : ℕ) (t : Finset (Fin n)), s₀ ∉ t →
        (L'^[k] (Pi.single S (1 : ℂ))) t = 0 := fun k ↦ by
      induction k with
      | zero =>
        intro t ht
        have hne : t ≠ S := fun heq ↦ ht (heq ▸ hs₀)
        simp [hne]
      | succ k ih =>
        intro t ht
        rw [Function.iterate_succ_apply']
        let η : ExtForm n := L'^[k] (Pi.single S (1 : ℂ))
        change L' η t = 0
        simp only [L', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul]
        suffices h0 : ∀ a ∈ Finset.univ.erase s₀, ∀ b ∈ Finset.univ.erase s₀,
            extContr b (extContr a η) t = 0 by
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha ↦
            Finset.sum_eq_zero fun b hb ↦ by rw [h0 a ha b hb, mul_zero])
        intro a ha b hb
        have ha' : a ≠ s₀ := Finset.ne_of_mem_erase ha
        have hb' : b ≠ s₀ := Finset.ne_of_mem_erase hb
        simp only [extContr, formContr]
        split_ifs with hbt hab
        · rfl
        · simp
        · have hs₀_not : s₀ ∉ insert a (insert b t) := by
            simp [Ne.symm ha', Ne.symm hb', ht]
          have hη0 : η (insert a (insert b t)) = 0 := ih _ hs₀_not
          rw [hη0, smul_zero, smul_zero]
    have hL'_eq_L : ∀ (k : ℕ) (ω : ExtForm n), (∀ t, s₀ ∈ t → ω t = 0) →
        L'^[k] ω = (extContrOp θ)^[k] ω := fun k ↦ by
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro ω hω
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        have hL₀ω : L₀ ω = 0 := by
          simp only [L₀, LinearMap.coe_mk, AddHom.coe_mk, extContr]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          suffices hc : formContr s₀ ω = 0 by rw [hc, formContr_zero, smul_zero]
          ext t; simp only [formContr, Pi.zero_apply]
          split_ifs with ht
          · rfl
          · rw [hω _ (Finset.mem_insert_self s₀ t), smul_zero]
        have hstep : L' ω = extContrOp θ ω := by
          rw [hsplit ω, LinearMap.add_apply, hL₀ω, zero_add]
        rw [hstep]
        refine ih (extContrOp θ ω) fun t ht ↦ ?_
        rw [← hstep]
        simp only [L', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul]
        suffices h0 : ∀ a ∈ Finset.univ.erase s₀, ∀ b ∈ Finset.univ.erase s₀,
            extContr b (extContr a ω) t = 0 by
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a ha ↦
            Finset.sum_eq_zero fun b hb ↦ by rw [h0 a ha b hb, mul_zero])
        intro a _ b _
        simp only [extContr, formContr]
        split_ifs with hbt hab
        · rfl
        · simp
        · rw [hω _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)), smul_zero, smul_zero]
    have hL₀_eval : L₀ (Pi.single S (1 : ℂ)) =
        ∑ k : Fin (2 * m + 1),
          (((-1 : ℂ) ^ (k : ℕ) * (θ s₀ (e (Fin.cast (by omega) k.succ)) : ℂ)) •
            Pi.single ((S.erase s₀).erase (e (Fin.cast (by omega) k.succ))) (1 : ℂ)) := by
      simp only [L₀, LinearMap.coe_mk, AddHom.coe_mk]
      have hs₀_min : ((S.erase s₀).filter (· < s₀)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx
        have hxS : x ∈ (S : Set (Fin n)) := Finset.mem_of_mem_erase hx
        rw [← Finset.range_orderEmbOfFin S hS] at hxS
        obtain ⟨i, rfl⟩ := hxS
        exact not_lt.mpr (e.monotone (Fin.zero_le i))
      simp only [extContr_single s₀ S 1, hs₀, ↓reduceIte, hs₀_min, pow_zero, mul_one, one_smul]
      have hterm : ∀ b ∈ Finset.univ.erase s₀,
          (θ s₀ b : ℂ) • extContr b (Pi.single (S.erase s₀) (1 : ℂ)) =
            if b ∈ S.erase s₀ then
              (((-1 : ℂ) ^ (((S.erase s₀).erase b).filter (· < b)).card * (θ s₀ b : ℂ)) •
                Pi.single ((S.erase s₀).erase b) (1 : ℂ)) else 0 := fun b _ ↦ by
        rw [extContr_single b (S.erase s₀) 1]
        split_ifs <;> simp [smul_smul, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      have hfilt : (Finset.univ.erase s₀).filter (· ∈ S.erase s₀) = S.erase s₀ := by
        ext b; simp [Finset.mem_erase]
      rw [hfilt]
      refine (Finset.sum_bij
        (fun (k : Fin (2 * m + 1)) _ ↦ e (Fin.cast (by omega) k.succ))
        (fun k _ ↦ Finset.mem_erase.mpr
          ⟨(e.strictMono (by simp [Fin.lt_def])).ne', Finset.orderEmbOfFin_mem S hS _⟩)
        (fun k₁ _ k₂ _ heq ↦ by
          have := congrArg Fin.val (e.injective heq)
          exact Fin.ext (Nat.succ.inj this))
        (fun b hb ↦ by
          obtain ⟨hbs₀, hbS⟩ := Finset.mem_erase.mp hb
          have hbS' : b ∈ (S : Set (Fin n)) := hbS
          rw [← Finset.range_orderEmbOfFin S hS] at hbS'
          obtain ⟨i, rfl⟩ := hbS'
          have hi0 : i ≠ 0 := fun h0 ↦ hbs₀ (by rw [h0])
          let i₁ : Fin ((2 * m + 1) + 1) := Fin.cast (by omega) i
          have hi₁ : i₁ ≠ 0 := fun h0 ↦ hi0 (Fin.ext (congrArg Fin.val h0))
          refine ⟨i₁.pred hi₁, Finset.mem_univ _, ?_⟩
          congr 1; ext
          have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (fun h0 ↦ hi0 (Fin.ext h0))
          change (i : ℕ) - 1 + 1 = (i : ℕ)
          omega)
        (fun k _ ↦ ?_)).symm
      congr 2
      have hlt_card : (((S.erase s₀).erase (e (Fin.cast (by omega) k.succ))).filter
          (· < e (Fin.cast (by omega) k.succ))).card = (k : ℕ) := by
        have hbij : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j < k).card = (k : ℕ) := by
          have : (Finset.univ.filter fun j : Fin (2 * m + 1) ↦ j < k) = Finset.Iio k := by
            ext j; simp
          rw [this, Fin.card_Iio]
        rw [← hbij]
        refine Finset.card_bij
          (fun x hx ↦
            let hxS : x ∈ S := Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
            let i₁ : Fin ((2 * m + 1) + 1) :=
              Fin.cast (by omega) ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩)
            i₁.pred (by
              intro h0
              have hx_s₀ : x = s₀ := by
                have hidx : (S.orderIsoOfFin hS).symm ⟨x, hxS⟩ = 0 :=
                  Fin.ext (congrArg Fin.val h0)
                have h2 := congrArg (fun idx ↦ (S.orderIsoOfFin hS idx).1) hidx
                have h3 := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hxS⟩)
                exact h3.symm.trans h2
              exact (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_filter.mp hx).1).2).1 hx_s₀))
          (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hxf := Finset.mem_filter.mp hx
          have he1 := Finset.mem_erase.mp hxf.1
          have he2 := Finset.mem_erase.mp he1.2
          have hxS : x ∈ S := he2.2
          have hxlt : x < e (Fin.cast (by omega) k.succ) := hxf.2
          have hx_eq : e ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩) = x :=
            congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hxS⟩)
          have hlt_idx : (S.orderIsoOfFin hS).symm ⟨x, hxS⟩ < Fin.cast (by omega) k.succ :=
            e.strictMono.lt_iff_lt.mp (by rw [hx_eq]; exact hxlt)
          have hlt_nat : ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩ : ℕ) < (k : ℕ) + 1 := hlt_idx
          have hne0 : ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩ : ℕ) ≠ 0 := fun h0 ↦ by
            have hidx : (S.orderIsoOfFin hS).symm ⟨x, hxS⟩ = 0 := Fin.ext h0
            have h2 := congrArg (fun idx ↦ (S.orderIsoOfFin hS idx).1) hidx
            have h3 := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x, hxS⟩)
            exact he2.1 (h3.symm.trans h2)
          change ((S.orderIsoOfFin hS).symm ⟨x, hxS⟩ : ℕ) - 1 < (k : ℕ)
          omega
        · have hx₁S : x₁ ∈ S :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx₁).1)
          have hx₂S : x₂ ∈ S :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx₂).1)
          have hval : ((S.orderIsoOfFin hS).symm ⟨x₁, hx₁S⟩ : ℕ) - 1 =
              ((S.orderIsoOfFin hS).symm ⟨x₂, hx₂S⟩ : ℕ) - 1 := congrArg Fin.val heq
          have hne₁ : ((S.orderIsoOfFin hS).symm ⟨x₁, hx₁S⟩ : ℕ) ≠ 0 := fun h0 ↦ by
            have hidx : (S.orderIsoOfFin hS).symm ⟨x₁, hx₁S⟩ = 0 := Fin.ext h0
            have h2 := congrArg (fun idx ↦ (S.orderIsoOfFin hS idx).1) hidx
            have h3 := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x₁, hx₁S⟩)
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_filter.mp hx₁).1).2).1 (h3.symm.trans h2)
          have hne₂ : ((S.orderIsoOfFin hS).symm ⟨x₂, hx₂S⟩ : ℕ) ≠ 0 := fun h0 ↦ by
            have hidx : (S.orderIsoOfFin hS).symm ⟨x₂, hx₂S⟩ = 0 := Fin.ext h0
            have h2 := congrArg (fun idx ↦ (S.orderIsoOfFin hS idx).1) hidx
            have h3 := congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨x₂, hx₂S⟩)
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_filter.mp hx₂).1).2).1 (h3.symm.trans h2)
          have hidx : (S.orderIsoOfFin hS).symm ⟨x₁, hx₁S⟩ =
              (S.orderIsoOfFin hS).symm ⟨x₂, hx₂S⟩ := Fin.ext (by omega)
          exact congrArg Subtype.val ((S.orderIsoOfFin hS).symm.injective hidx)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjk_lt : (Fin.cast (by omega) j.succ : Fin (2 * (m + 1))) <
              Fin.cast (by omega) k.succ := by
            change (j : ℕ) + 1 < (k : ℕ) + 1
            have : (j : ℕ) < (k : ℕ) := hj
            omega
          refine ⟨e (Fin.cast (by omega) j.succ), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_erase]
            refine ⟨⟨(e.strictMono hjk_lt).ne,
              (e.strictMono (by simp [Fin.lt_def])).ne',
              Finset.orderEmbOfFin_mem S hS _⟩,
              e.strictMono hjk_lt⟩
          · ext
            have hs : (S.orderIsoOfFin hS).symm
                ⟨e (Fin.cast (by omega) j.succ), Finset.orderEmbOfFin_mem S hS _⟩ =
                Fin.cast (by omega) j.succ :=
              (S.orderIsoOfFin hS).symm_apply_apply _
            change (((S.orderIsoOfFin hS).symm
              ⟨e (Fin.cast (by omega) j.succ), Finset.orderEmbOfFin_mem S hS _⟩ : Fin _) : ℕ) - 1 =
              (j : ℕ)
            rw [hs]
            change (j : ℕ) + 1 - 1 = (j : ℕ)
            omega
      rw [hlt_card]
    have hL₀_no_s₀ : ∀ t, s₀ ∈ t → L₀ (Pi.single S (1 : ℂ)) t = 0 := fun t ht ↦ by
      rw [hL₀_eval, Finset.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have hne : t ≠ (S.erase s₀).erase (e (Fin.cast (by omega) k.succ)) := fun heq ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (heq ▸ ht)).2).1 rfl
      simp only [hne, ↓reduceIte, mul_zero]
    rw [Pi.add_apply, hL'_vanish (m + 1) ∅ (Finset.notMem_empty s₀), add_zero,
      hL'_eq_L m _ hL₀_no_s₀, hL₀_eval, extContrOp_iter_sum, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Matrix.IsAlternating.pfaffian_succ, Complex.ofReal_sum,
      Nat.factorial_succ, Nat.cast_mul, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extContrOp_iter_smul, Pi.smul_apply, smul_eq_mul]
    let T := (S.erase s₀).erase (e (Fin.cast (by omega) k.succ))
    have hT : T.card = 2 * m := by
      have hb_ne : e (Fin.cast (by omega) k.succ) ≠ s₀ :=
        (e.strictMono (by simp [Fin.lt_def])).ne'
      have hb_in : e (Fin.cast (by omega) k.succ) ∈ S.erase s₀ :=
        Finset.mem_erase.mpr ⟨hb_ne, Finset.orderEmbOfFin_mem S hS _⟩
      rw [Finset.card_erase_of_mem hb_in, Finset.card_erase_of_mem hs₀, hS]
      omega
    rw [extContrOp_iter_single_empty hθ T hT]
    have hpf_eq :
        (hθ.submatrix (fun j : Fin (2 * m) ↦ T.orderEmbOfFin hT j)).pfaffian =
        ((hθ.submatrix (fun i : Fin (2 * (m + 1)) ↦ S.orderEmbOfFin hS i)).submatrix
          (fun j : Fin (2 * m) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ by
        simp only [Matrix.submatrix_apply]
        rw [orderEmbOfFin_erase_two hS k a, orderEmbOfFin_erase_two hS k b]
        simp only [Fin.cast_refl, id_eq]
    rw [hpf_eq]
    simp only [Matrix.submatrix_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
    change (((m + 1 : ℕ) : ℂ) * _) = _
    ring

/-- Exponential of the contraction operator:
$\exp(t L_\theta)(\omega) = \sum_{m=0}^n \frac{t^m}{m!} L_\theta^m(\omega)$. -/
noncomputable def extExpL {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (ω : ExtForm n) :
    ExtForm n :=
  ∑ m ∈ Finset.range (n + 1), (((t : ℂ) ^ m / (m.factorial : ℂ)) • (extContrOp θ)^[m] ω)

/-- Evaluating `extExpL θ` at parameter `t = 0` yields the identity operator. -/
lemma extExpL_zero {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (ω : ExtForm n) :
    extExpL θ 0 ω = ω := by
  rw [extExpL, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm; simp [zero_pow hm]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0

/-- Additivity of the contraction exponential `extExpL θ t`. -/
lemma extExpL_add {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (ω₁ ω₂ : ExtForm n) :
    extExpL θ t (ω₁ + ω₂) = extExpL θ t ω₁ + extExpL θ t ω₂ := by
  simp only [extExpL, extContrOp_iter_add, smul_add, Finset.sum_add_distrib]

/-- Complex-scalar homogeneity of the contraction exponential `extExpL θ t`. -/
lemma extExpL_smul {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (c : ℂ) (ω : ExtForm n) :
    extExpL θ t (c • ω) = c • extExpL θ t ω := by
  simp only [extExpL, extContrOp_iter_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _

/-- Finite-sum linearity of the contraction exponential `extExpL θ t`. -/
lemma extExpL_sum {n : ℕ} {ι : Type*} (θ : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (I : Finset ι) (f : ι → ExtForm n) :
    extExpL θ t (∑ i ∈ I, f i) = ∑ i ∈ I, extExpL θ t (f i) := by
  induction I using Finset.cons_induction with
  | empty => simp [extExpL, extContrOp_iter_zero]
  | cons i s hi ih => rw [Finset.sum_cons, extExpL_add, ih, Finset.sum_cons]

/-- One-parameter group law `extExpL θ s (extExpL θ t ω) = extExpL θ (s + t) ω`. -/
lemma extExpL_comp {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (ω : ExtForm n) :
    extExpL θ s (extExpL θ t ω) = extExpL θ (s + t) ω := by
  simp only [extExpL, extContrOp_iter_sum, extContrOp_iter_smul, Finset.smul_sum]
  have hiter : ∀ j k : ℕ, (extContrOp θ)^[j] ((extContrOp θ)^[k] ω) =
      (extContrOp θ)^[j + k] ω := fun j k ↦ (Function.iterate_add_apply (extContrOp θ) j k ω).symm
  simp_rw [hiter, smul_smul]
  have hvanish : ∀ r : ℕ, n + 1 ≤ r → (extContrOp θ)^[r] ω = 0 := fun r hr ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [add_comm, Function.iterate_add_apply, extContrOp_iter_succ_n, extContrOp_iter_zero]
  ext u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrhs : ∑ m ∈ Finset.range (n + 1),
      ((s + t : ℝ) : ℂ) ^ m / (m.factorial : ℂ) * ((extContrOp θ)^[m] ω u) =
      ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (((s : ℂ) ^ j / (j.factorial : ℂ)) * ((t : ℂ) ^ (m - j) / ((m - j).factorial : ℂ))) *
          ((extContrOp θ)^[m] ω u) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_mul, Complex.ofReal_add, add_pow]
    congr 1
    simp only [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (m.choose j : ℂ) * ((j.factorial : ℂ) * ((m - j).factorial : ℂ)) =
        (m.factorial : ℂ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
    have hfac_m : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_j : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfac_mj : ((m - j).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
    field_simp [hfac_m, hfac_j, hfac_mj]
    rw [← hch]; ring
  rw [hrhs]
  let g : ℕ × ℕ → ℂ := fun p ↦
    ((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) *
      ((extContrOp θ)^[p.1 + p.2] ω u)
  have h1 : ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), g (j, k) =
      ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)), g p := (Finset.sum_product _ _ _).symm
  have h2 : ∑ m ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
      (((s : ℂ) ^ j / (j.factorial : ℂ)) * ((t : ℂ) ^ (m - j) / ((m - j).factorial : ℂ))) *
        ((extContrOp θ)^[m] ω u) =
      ∑ p ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 + p.2 ≤ n),
        g p := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun q _ ↦ (q.2, q.1 - q.2))
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega)
      (fun q₁ hq₁ q₂ hq₂ heq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
        have h1' : q₁.2 = q₂.2 := congrArg Prod.fst heq
        have h2' : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
        exact Sigma.ext (by omega) (heq_of_eq h1'))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, by ext <;> simp⟩
        simp only [Finset.mem_sigma, Finset.mem_range]; omega)
      (fun q hq ↦ by
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        simp only [g, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hq.2)])
  rw [show (∑ x ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1),
      ((s : ℂ) ^ x / (x.factorial : ℂ)) * ((t : ℂ) ^ i / (i.factorial : ℂ)) *
        (extContrOp θ)^[x + i] ω u) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), g (j, k) from rfl, h1, h2]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hp_not ↦ ?_).symm
  have hgt : n + 1 ≤ p.1 + p.2 := by
    simp only [Finset.mem_filter, not_and, not_le] at hp_not
    have := hp_not hp
    omega
  simp [g, hvanish _ hgt]

/-- Degree-0 component of `extExpL θ (-1)` on a basis form `Pi.single S 1` via sub-Pfaffians. -/
lemma extExpL_neg_empty_single {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (S : Finset (Fin n)) :
    extExpL θ (-1) (Pi.single S (1 : ℂ)) ∅ =
      if h : Even S.card then
        (-1 : ℂ) ^ (S.card / 2) *
          (((hθ.submatrix (fun i : Fin (2 * (S.card / 2)) ↦
            S.orderEmbOfFin (by obtain ⟨m, hm⟩ := h; omega) i)).pfaffian : ℝ) : ℂ)
      else 0 := by
  simp only [extExpL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have hcard : S.card = 2 * m := by omega
    have hm_lt : m < n + 1 := by
      have hle : S.card ≤ n := by simpa using S.card_le_univ
      omega
    rw [Finset.sum_eq_single m]
    · rw [extContrOp_iter_single_empty hθ S hcard]
      have hdiv : S.card / 2 = m := by omega
      have hcard2 : S.card = 2 * (S.card / 2) := by omega
      have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpf : (hθ.submatrix (fun i : Fin (2 * m) ↦ S.orderEmbOfFin hcard i)).pfaffian =
          (hθ.submatrix (fun i : Fin (2 * (S.card / 2)) ↦
            S.orderEmbOfFin hcard2 i)).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ hdiv.symm fun a b ↦ by
          simp only [Matrix.submatrix_apply]
          have hcast : ∀ (i : Fin (2 * m)),
              S.orderEmbOfFin hcard i =
                S.orderEmbOfFin hcard2 (Fin.cast (by omega) i) := fun i ↦ by
            have hemb : (S.orderEmbOfFin hcard : Fin (2 * m) ↪o Fin n) =
                (Fin.castOrderIso (by omega : 2 * m = 2 * (S.card / 2))).toOrderEmbedding.trans
                  (S.orderEmbOfFin hcard2) := by
              apply OrderEmbedding.eq_of_range_eq
              rw [Finset.range_orderEmbOfFin]
              ext x
              simp only [RelEmbedding.coe_trans, Set.mem_range, Function.comp_apply,
                OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Finset.mem_coe]
              constructor
              · intro hx
                have hx' : x ∈ Set.range (S.orderEmbOfFin hcard2) := by
                  rw [Finset.range_orderEmbOfFin]; exact hx
                obtain ⟨j, rfl⟩ := hx'
                exact ⟨Fin.cast (by omega) j, by simp⟩
              · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem S hcard2 _
            exact congrFun (congrArg DFunLike.coe hemb) i
          rw [hcast a, hcast b]
      have hpow_eq : (-1 : ℂ) ^ (S.card / 2) = (-1 : ℂ) ^ m := by rw [hdiv]
      rw [hpow_eq, ← hpf]
      simp only [Complex.ofReal_neg, Complex.ofReal_one]
      field_simp [hfac]
    · intro k _ hkm
      suffices hz : (extContrOp θ)^[k] (Pi.single S (1 : ℂ)) ∅ = 0 by simp [hz]
      by_contra hne
      have hdrop := extContrOp_iter_degree_drop θ (d := S.card)
        (fun s hs ↦ by
          by_contra hne'
          have hns : s ≠ S := fun h' ↦ hne' (h' ▸ rfl)
          exact hs (by simp [hns])) k ∅ hne
      simp only [Finset.card_empty, zero_add] at hdrop
      omega
    · intro hnot; exact absurd (Finset.mem_range.mpr hm_lt) hnot
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    suffices hz : (extContrOp θ)^[k] (Pi.single S (1 : ℂ)) ∅ = 0 by simp [hz]
    by_contra hne
    have hdrop := extContrOp_iter_degree_drop θ (d := S.card)
      (fun s hs ↦ by
        by_contra hne'
        have hns : s ≠ S := fun h' ↦ hne' (h' ▸ rfl)
        exact hs (by simp [hns])) k ∅ hne
    simp only [Finset.card_empty, zero_add] at hdrop
    exact h ⟨k, by omega⟩

/-- Exact Pfaffian formula for the degree-0 component of `extExpL θ (-1) ω`. -/
theorem extExpL_neg_empty {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (ω : ExtForm n) :
    extExpL θ (-1) ω ∅ =
      ∑ s : {s : Finset (Fin n) // Even s.card},
        ω s.1 * (-1 : ℂ) ^ (s.1.card / 2) *
          (((hθ.submatrix (fun i : Fin (2 * (s.1.card / 2)) ↦
            s.1.orderEmbOfFin (by obtain ⟨m, hm⟩ := s.2; omega) i)).pfaffian : ℝ) : ℂ) := by
  have hdecomp : ω = ∑ S : Finset (Fin n), ω S • Pi.single S (1 : ℂ) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp, extExpL_sum]
  simp only [Finset.sum_apply, extExpL_smul, Pi.smul_apply, smul_eq_mul,
    extExpL_neg_empty_single hθ]
  have hrhs : (∑ s : {s : Finset (Fin n) // Even s.card},
      ω s.1 * (-1 : ℂ) ^ (s.1.card / 2) *
        (((hθ.submatrix (fun i : Fin (2 * (s.1.card / 2)) ↦
          s.1.orderEmbOfFin (by obtain ⟨m, hm⟩ := s.2; omega) i)).pfaffian : ℝ) : ℂ)) =
      ∑ S : Finset (Fin n), if h : Even S.card then
        ω S * (-1 : ℂ) ^ (S.card / 2) *
          (((hθ.submatrix (fun i : Fin (2 * (S.card / 2)) ↦
            S.orderEmbOfFin (by obtain ⟨m, hm⟩ := h; omega) i)).pfaffian : ℝ) : ℂ) else 0 := by
    have hfilt : (∑ S : Finset (Fin n), if h : Even S.card then
        ω S * (-1 : ℂ) ^ (S.card / 2) *
          (((hθ.submatrix (fun i : Fin (2 * (S.card / 2)) ↦
            S.orderEmbOfFin (by obtain ⟨m, hm⟩ := h; omega) i)).pfaffian : ℝ) : ℂ) else 0) =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ Even S.card),
          if h : Even S.card then
            ω S * (-1 : ℂ) ^ (S.card / 2) *
              (((hθ.submatrix (fun i : Fin (2 * (S.card / 2)) ↦
                S.orderEmbOfFin (by obtain ⟨m, hm⟩ := h; omega) i)).pfaffian : ℝ) : ℂ) else 0 := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun S _ hS ↦ ?_).symm
      have hn : ¬Even S.card := by simpa using hS
      simp [hn]
    rw [hfilt]
    refine Finset.sum_bij (fun s _ ↦ s.1)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩)
      (fun s₁ _ s₂ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _, rfl⟩)
      (fun s _ ↦ by simp [s.2])
  rw [hrhs]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with h
  · ring
  · simp

/-- Differentiating `t ↦ extContr a (ω t) s` commutes with interior contraction. -/
lemma hasDerivAt_extContr {n : ℕ} (a : Fin n) {ω : ℝ → ExtForm n} {ω' : ExtForm n} {t₀ : ℝ}
    (h : ∀ s, HasDerivAt (fun t ↦ ω t s) (ω' s) t₀) (s : Finset (Fin n)) :
    HasDerivAt (fun t ↦ extContr a (ω t) s) (extContr a ω' s) t₀ := by
  simp only [extContr, formContr]
  split_ifs with ha
  · exact hasDerivAt_const t₀ 0
  · simpa only [smul_eq_mul] using (h (insert a s)).const_mul _

/-- Differentiating `t ↦ extContrOp θ (ω t) s` commutes with bivector contraction. -/
lemma hasDerivAt_extContrOp {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) {ω : ℝ → ExtForm n}
    {ω' : ExtForm n} {t₀ : ℝ} (h : ∀ s, HasDerivAt (fun t ↦ ω t s) (ω' s) t₀)
    (s : Finset (Fin n)) :
    HasDerivAt (fun t ↦ extContrOp θ (ω t) s) (extContrOp θ ω' s) t₀ := by
  simp only [extContrOp, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine (HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_).const_mul _
  exact (hasDerivAt_extContr b (hasDerivAt_extContr a h) s).const_mul _

/-- Differentiating `t ↦ (extContrOp θ)^[k] (ω t) s` commutes with iterated contraction. -/
lemma hasDerivAt_extContrOp_iter {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) {ω : ℝ → ExtForm n} {ω' : ExtForm n} {t₀ : ℝ},
    (∀ s, HasDerivAt (fun t ↦ ω t s) (ω' s) t₀) →
    ∀ s, HasDerivAt (fun t ↦ (extContrOp θ)^[k] (ω t) s) ((extContrOp θ)^[k] ω' s) t₀
  | 0, _, _, _, h, s => h s
  | k + 1, _, _, _, h, s => by
    simp only [Function.iterate_succ_apply']
    exact hasDerivAt_extContrOp θ (hasDerivAt_extContrOp_iter θ k h) s

/-- Differentiating `t ↦ extExpL θ t (ω t)` yields `extExpL θ t₀ (extContrOp θ (ω t₀) + ω')`. -/
theorem hasDerivAt_extExpL {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    {ω : ℝ → ExtForm n} {ω' : ExtForm n} {t₀ : ℝ}
    (h : ∀ s, HasDerivAt (fun t ↦ ω t s) (ω' s) t₀) (s : Finset (Fin n)) :
    HasDerivAt (fun t ↦ extExpL θ t (ω t) s)
      (extExpL θ t₀ (extContrOp θ (ω t₀) + ω') s) t₀ := by
  have hterm : ∀ m ∈ Finset.range (n + 1),
      HasDerivAt
        (fun t : ℝ ↦ ((t : ℂ) ^ m / (m.factorial : ℂ)) * ((extContrOp θ)^[m] (ω t) s))
        ((if m = 0 then 0 else ((t₀ : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ))) *
            ((extContrOp θ)^[m] (ω t₀) s) +
          ((t₀ : ℂ) ^ m / (m.factorial : ℂ)) * ((extContrOp θ)^[m] ω' s)) t₀ := by
    intro m _
    have hpow : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ m / (m.factorial : ℂ)))
        (if m = 0 then 0 else ((t₀ : ℂ) ^ (m - 1) / ((m - 1).factorial : ℂ))) t₀ := by
      cases m with
      | zero => simpa using hasDerivAt_const t₀ (1 : ℂ)
      | succ k =>
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (t₀ : ℂ) ^ k) t₀ := by
          have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t₀ := by
            simpa using (hasDerivAt_id t₀).ofReal_comp
          simpa using hof.fun_pow (k + 1)
        have h2 := h1.div_const ((k + 1).factorial : ℂ)
        convert h2 using 1
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_succ,
          Nat.cast_mul]
        have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hkf]
    exact hpow.mul (hasDerivAt_extContrOp_iter θ m h s)
  have hsum := HasDerivAt.fun_sum hterm
  have heq_fun : (fun t : ℝ ↦ extExpL θ t (ω t) s) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range (n + 1),
        ((t : ℂ) ^ m / (m.factorial : ℂ)) * ((extContrOp θ)^[m] (ω t) s) := by
    funext t; simp [extExpL, Finset.sum_apply]
  rw [heq_fun]
  convert hsum using 1
  rw [extExpL_add, Pi.add_apply, Finset.sum_add_distrib]
  congr 1
  · simp only [extExpL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have htop : ((t₀ : ℂ) ^ n / (n.factorial : ℂ)) *
        ((extContrOp θ)^[n] (extContrOp θ (ω t₀)) s) = 0 := by
      have : (extContrOp θ)^[n] (extContrOp θ (ω t₀)) = (extContrOp θ)^[n + 1] (ω t₀) :=
        (Function.iterate_succ_apply (extContrOp θ) n (ω t₀)).symm
      rw [this, extContrOp_iter_succ_n]; simp
    rw [htop, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Function.iterate_succ_apply]
  · simp only [extExpL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **Global Moyal Transport**: if `ch : ℝ → ExtForm n` satisfies the ODE
`d/dt ch(t) = -L_θ(ch(t))` on `[0, 1]`, then `ch 1 = extExpL θ (-1) (ch 0)`. -/
theorem chernChar_moyal_transport {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (ch : ℝ → ExtForm n)
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s : Finset (Fin n),
      HasDerivAt (fun u ↦ ch u s) (-(extContrOp θ (ch t) s)) t) :
    ch 1 = extExpL θ (-1) (ch 0) := by
  have hconst : extExpL θ 1 (ch 1) = ch 0 := by
    ext s
    let f : ℝ → ℂ := fun t ↦ extExpL θ t (ch t) s
    have hfd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f 0 t := fun t ht ↦ by
      have hd := hasDerivAt_extExpL θ (ω := ch) (ω' := -extContrOp θ (ch t))
        (fun r ↦ hderiv t ht r) s
      have hzero : extExpL θ t (extContrOp θ (ch t) + -extContrOp θ (ch t)) s = 0 := by
        rw [add_neg_cancel]
        simp [extExpL, extContrOp_iter_zero]
      rw [hzero] at hd
      exact hd
    have hcont : ContinuousOn f (Set.Icc 0 1) := fun t ht ↦
      (hfd t ht).continuousAt.continuousWithinAt
    have hright : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt f 0 (Set.Ici t) t := fun t ht ↦
      (hfd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt
    have h10 : f 1 = f 0 :=
      constant_of_has_deriv_right_zero hcont hright 1 (Set.right_mem_Icc.mpr zero_le_one)
    simpa [f, extExpL_zero] using h10
  have h := congrArg (extExpL θ (-1)) hconst
  rwa [extExpL_comp, neg_add_cancel, extExpL_zero] at h

end ExteriorAlgebra

end CStarAlgebra

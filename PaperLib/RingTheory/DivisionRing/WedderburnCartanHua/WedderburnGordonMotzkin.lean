module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.DivisionRing.HuaIdentity
import PaperLib.Algebra.DivisionRing.PowerAdditivity
import PaperLib.Algebra.Field.Centralizer
import PaperLib.LinearAlgebra.Matrix.DivisionRingSpectrum.PolynomialEval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Ring.Center
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Cast.Commute
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.LittleWedderburn

/-!
# Wedderburn, Cartan-Brauer-Hua, and Gordon-Motzkin Theorems for Division Rings

This module develops classical structure theorems for division rings, their subfields and subrings,
polynomial roots, and finite multiplicative subgroups in positive characteristic under standard Lean
axioms (the companion module `HersteinBurnsideSubgroups` treats finite `p`-subgroups in general
characteristic via Burnside's theorem):

1. **Hua's Identity and the Cartan-Brauer-Hua Theorem**:
   * `hua_identity`: for nonzero `a, b` in a division ring with `a * b ≠ 1`,
     `b⁻¹ - a ≠ 0`, `a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0`, and `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`
     (via `PaperLib.Algebra.DivisionRing.HuaIdentity`).
   * `hua_semiHom_mul_triple`: additive maps between division rings preserving nonzeroness and
     inverses preserve triple products `a * b * a`.
   * `cartanBrauerHua_invariantSubdivisionRing` and `cartanBrauerHua_proper_subset_center`: any
     `Dˣ`-conjugation-invariant `Subfield D` is either contained in `Subring.center D` or equal to
     `⊤` (via `PaperLib.Algebra.Field.Centralizer`).
   * `cartanBrauerHua_normalSubgroup_subfieldClosure_eq_top` and
     `cartanBrauerHua_commutatorSubgroup_subfieldClosure_eq_top`: any non-central normal subgroup
     of `Dˣ` (in particular `commutator Dˣ` when `D` is noncommutative) generates `D` as a
     subfield (`Subfield.closure`).

2. **Wedderburn's Little Theorem and Finite Subrings**:
   * `wedderburn_finiteDivisionRing_comm`, `wedderburn_center_eq_top`, and
     `finiteDivisionRing_units_isCyclic`: every finite division ring is commutative, equals its
     center, and has cyclic unit group.
   * `finiteSubring_inv_mem` and `finiteSubring_comm`: every finite subring of a division ring is
     a commutative subfield.

3. **Gordon-Motzkin and Wedderburn Root-Conjugacy Theorems**:
   * `isConj_of_mem_center`: elements in `Subring.center D` are `IsConj`-conjugate only to
     themselves.
   * `eval_mul_X_sub_C_of_ne`: Lam's evaluation lemma for linear factors (delegating directly to
     `PaperLib.LinearAlgebra.Matrix.DivisionRingSpectrum.PolynomialEval`).
   * `gordonMotzkin_divisionRing_polyConjRoots`: a nonzero polynomial `f : D[X]` has roots in at
     most `f.natDegree` distinct `IsConj`-conjugacy classes.
   * `eval_prod_X_sub_C_eq_zero_exists_conj`: every right root of a product of linear factors is
     `IsConj`-conjugate to one of the roots of the linear factors.

4. **Finite Commutative and Positive-Characteristic Multiplicative Subgroups**:
   * `finiteAbelianSubgroup_isCyclic`: every finite commutative subgroup of `Dˣ` is cyclic.
   * `herstein_finiteMultiplicativeSubgroup_isCyclic_of_posChar`: in positive characteristic,
     every finite subgroup of `Dˣ` is cyclic.

5. **Concrete Non-Vacuity and Sharpness Witnesses**:
   * `quaternionReal_X_sq_add_one_root_conj` and `zmodFive_wedderburn_witness`.
-/

public section

open scoped Polynomial commutatorElement
open Polynomial

namespace RingTheory.DiscDivisionMatrix

/-! ### Section 1: Hua's Identity and the Cartan-Brauer-Hua Theorem -/

/-- **Hua's identity**: in any division ring, if `a ≠ 0`, `b ≠ 0`, and `a * b ≠ 1`, then
`b⁻¹ - a ≠ 0`, `a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0`, and `a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a`. -/
theorem hua_identity {D : Type*} [DivisionRing D] {a b : D}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) :
    b⁻¹ - a ≠ 0 ∧ a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0 ∧ a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a * b * a := by
  have hba : b⁻¹ - a ≠ 0 := DivisionRing.inv_sub_ne_zero hb hab
  have hsub : a - a * b * a ≠ 0 := DivisionRing.sub_mul_self_ne_zero ha hab
  have hhua : (a - a * b * a)⁻¹ = a⁻¹ + (b⁻¹ - a)⁻¹ := DivisionRing.hua_identity ha hb hab
  have hc : a⁻¹ + (b⁻¹ - a)⁻¹ ≠ 0 := hhua ▸ inv_ne_zero hsub
  have heq : (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a - a * b * a := by rw [← hhua, inv_inv]
  refine ⟨hba, hc, ?_⟩
  rw [heq]
  abel

/-- Any additive map between division rings that maps nonzero elements to nonzero elements and
preserves inverses also preserves the triple product `a * b * a` whenever `a ≠ 0`, `b ≠ 0`, and
`a * b ≠ 1`. -/
theorem hua_semiHom_mul_triple {D E : Type*} [DivisionRing D] [DivisionRing E]
    (f : D →+ E) (hinv : ∀ x : D, x ≠ 0 → f x ≠ 0 ∧ f x⁻¹ = (f x)⁻¹)
    {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b ≠ 1) (hfab : f a * f b ≠ 1) :
    f (a * b * a) = f a * f b * f a := by
  obtain ⟨hba, hc, hid⟩ := hua_identity ha hb hab
  obtain ⟨_, _, hfid⟩ := hua_identity (hinv a ha).1 (hinv b hb).1 hfab
  rw [← hid, map_sub, (hinv _ hc).2, map_add, (hinv a ha).2, (hinv _ hba).2, map_sub,
    (hinv b hb).2, hfid]

/-- **Cartan-Brauer-Hua theorem**: if `K` is a subfield (division subring) of a division ring `D`
invariant under conjugation by `Dˣ`, then either `K` is contained in the center of `D` or
`K = ⊤`. -/
theorem cartanBrauerHua_invariantSubdivisionRing {D : Type*} [DivisionRing D]
    (K : Subfield D)
    (hconj : ∀ d : Dˣ, ∀ x ∈ K, (d : D) * x * (d⁻¹ : D) ∈ K) :
    (K : Set D) ⊆ Subring.center D ∨ K = ⊤ := by
  have hnorm : K.IsNormal := Subfield.isNormal_iff_units.mpr fun d x hx => by
    simpa only [Units.val_inv_eq_inv_val] using hconj d x hx
  rcases hnorm.eq_top_or_le_center with htop | hle
  · exact Or.inr htop
  · refine Or.inl fun x hx => SetLike.mem_coe.mpr ?_
    have hmem : x ∈ Subfield.center D := hle hx
    simpa only [← Subfield.mem_toSubring, Subfield.center_toSubring] using hmem

/-- A proper conjugate-invariant subfield (division subring) of a division ring lies in the
center. -/
theorem cartanBrauerHua_proper_subset_center {D : Type*} [DivisionRing D]
    (K : Subfield D)
    (hconj : ∀ d : Dˣ, ∀ x ∈ K, (d : D) * x * (d⁻¹ : D) ∈ K) (hne : K ≠ ⊤) :
    (K : Set D) ⊆ Subring.center D :=
  (cartanBrauerHua_invariantSubdivisionRing K hconj).resolve_right hne

/-- **Cartan-Brauer-Hua corollary for normal subgroups**: a non-central normal subgroup of `Dˣ`
generates the entire division ring `D` as a subfield (division subring). -/
theorem cartanBrauerHua_normalSubgroup_subfieldClosure_eq_top {D : Type*} [DivisionRing D]
    (N : Subgroup Dˣ) [hN : N.Normal] (hnc : ¬ ∀ u ∈ N, (u : D) ∈ Subring.center D) :
    Subfield.closure {x : D | ∃ u ∈ N, (u : D) = x} = ⊤ := by
  set S : Set D := {x : D | ∃ u ∈ N, (u : D) = x}
  have hconj : ∀ d : Dˣ, ∀ x ∈ Subfield.closure S,
      (d : D) * x * (d⁻¹ : D) ∈ Subfield.closure S := fun d x hx => by
    have hle : Subfield.closure S ≤
        (Subfield.closure S).comap (DivisionRing.conjRingHom d.ne_zero) := by
      rw [Subfield.closure_le]
      rintro _ ⟨u, huN, rfl⟩
      change DivisionRing.conjRingHom d.ne_zero (u : D) ∈ Subfield.closure S
      rw [DivisionRing.conjRingHom_apply]
      exact Subfield.subset_closure ⟨d * u * d⁻¹, hN.conj_mem u huN d, by simp⟩
    simpa only [Subfield.mem_comap, DivisionRing.conjRingHom_apply,
      Units.val_inv_eq_inv_val] using hle hx
  refine (cartanBrauerHua_invariantSubdivisionRing (Subfield.closure S) hconj).resolve_left ?_
  intro hsub
  exact hnc fun u huN => hsub (Subfield.subset_closure ⟨u, huN, rfl⟩)

/-- **Cartan-Brauer-Hua corollary for the commutator subgroup**: in any noncommutative division
ring `D`, the commutator subgroup `commutator Dˣ` generates `D` as a subfield. -/
theorem cartanBrauerHua_commutatorSubgroup_subfieldClosure_eq_top {D : Type*} [DivisionRing D]
    (hD : ¬ IsMulCommutative D) :
    Subfield.closure {x : D | ∃ u ∈ commutator Dˣ, (u : D) = x} = ⊤ := by
  refine cartanBrauerHua_normalSubgroup_subfieldClosure_eq_top (commutator Dˣ) fun hcent => hD ?_
  refine ⟨⟨fun a b => ?_⟩⟩
  by_contra hab
  have ha0 : a ≠ 0 := fun ha => hab (by simp [ha])
  have hb0 : b ≠ 0 := fun hb => hab (by simp [hb])
  have hb1 : b + 1 ≠ 0 := fun hb => hab (by
    rw [eq_neg_of_add_eq_zero_left hb, mul_neg_one, neg_one_mul])
  let ua : Dˣ := Units.mk0 a ha0
  let ub : Dˣ := Units.mk0 b hb0
  let ub1 : Dˣ := Units.mk0 (b + 1) hb1
  have hc1_mem : ⁅ua, ub⁆ ∈ commutator Dˣ := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet ua ub)
  have hc2_mem : ⁅ua, ub1⁆ ∈ commutator Dˣ := by
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure (commutator_mem_commutatorSet ua ub1)
  set c₁ : D := ((⁅ua, ub⁆ : Dˣ) : D)
  set c₂ : D := ((⁅ua, ub1⁆ : Dˣ) : D)
  have hc1_cent : c₁ ∈ Subring.center D := hcent _ hc1_mem
  have hc2_cent : c₂ ∈ Subring.center D := hcent _ hc2_mem
  have hmul1 : c₁ * b = a * b * a⁻¹ := by
    have h := congrArg Units.val (show ⁅ua, ub⁆ * ub = ua * ub * ua⁻¹ by
      simp [commutatorElement_def, mul_assoc])
    simpa [c₁, ua, ub] using h
  have hmul2 : c₂ * (b + 1) = a * (b + 1) * a⁻¹ := by
    have h := congrArg Units.val (show ⁅ua, ub1⁆ * ub1 = ua * ub1 * ua⁻¹ by
      simp [commutatorElement_def, mul_assoc])
    simpa [c₂, ua, ub1] using h
  have hdiff : (c₁ - c₂) * b = c₂ - 1 := by
    have hconj1 : a * (b + 1) * a⁻¹ = c₁ * b + 1 := by
      rw [mul_add, mul_one, add_mul, mul_inv_cancel₀ ha0, hmul1]
    rw [hconj1, mul_add, mul_one] at hmul2
    calc
      (c₁ - c₂) * b = (c₁ * b + 1) - (c₂ * b + 1) := by rw [sub_mul]; abel
      _ = (c₂ * b + c₂) - (c₂ * b + 1) := by rw [hmul2]
      _ = c₂ - 1 := by abel
  have hc2_ne1 : c₂ ≠ 1 := by
    intro h1
    rw [h1, one_mul] at hmul2
    have hcomm1 := congrArg (· * a) hmul2
    rw [mul_assoc, inv_mul_cancel₀ ha0, mul_one] at hcomm1
    exact hab (by simpa [add_mul, mul_add] using hcomm1.symm)
  have h12 : c₁ - c₂ ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hdiff
    exact hc2_ne1 (sub_eq_zero.mp hdiff.symm)
  have hb_eq : b = (c₁ - c₂)⁻¹ * (c₂ - 1) := by
    rw [← hdiff, ← mul_assoc, inv_mul_cancel₀ h12, one_mul]
  have hb_cent : b ∈ Subring.center D := by
    rw [hb_eq]
    exact (Subring.center D).mul_mem
      (Set.inv_mem_center ((Subring.center D).sub_mem hc1_cent hc2_cent))
      ((Subring.center D).sub_mem hc2_cent (Subring.center D).one_mem)
  exact hab (Subring.mem_center_iff.mp hb_cent a)

/-! ### Section 2: Wedderburn's Little Theorem and Finite Subrings -/

/-- **Wedderburn's Little Theorem**: every finite division ring is commutative. -/
theorem wedderburn_finiteDivisionRing_comm {D : Type*} [DivisionRing D] [Finite D] (a b : D) :
    a * b = b * a :=
  (littleWedderburn D).mul_comm a b

/-- The center of any finite division ring is the entire ring. -/
theorem wedderburn_center_eq_top {D : Type*} [DivisionRing D] [Finite D] :
    Subring.center D = ⊤ :=
  eq_top_iff.mpr fun x _ =>
    Subring.mem_center_iff.mpr fun y => wedderburn_finiteDivisionRing_comm y x

/-- Every finite subring of a division ring is closed under multiplicative inversion. -/
theorem finiteSubring_inv_mem {D : Type*} [DivisionRing D] (R : Subring D) [Finite R]
    {x : D} (hx : x ∈ R) : x⁻¹ ∈ R := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact R.zero_mem
  · have hfield : IsField R := Finite.isDomain_to_isField R
    have hne : (⟨x, hx⟩ : R) ≠ 0 := fun h => hx0 (congrArg Subtype.val h)
    obtain ⟨y, hy⟩ := hfield.mul_inv_cancel hne
    have heq : x⁻¹ = (y : D) := inv_eq_of_mul_eq_one_right (congrArg Subtype.val hy)
    exact heq ▸ y.2

/-- Every finite subring of a division ring is commutative. -/
theorem finiteSubring_comm {D : Type*} [DivisionRing D] (R : Subring D) [Finite R]
    {a b : D} (ha : a ∈ R) (hb : b ∈ R) : a * b = b * a :=
  congrArg Subtype.val ((Finite.isDomain_to_isField R).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)

/-- The multiplicative group of units of a finite division ring is cyclic. -/
theorem finiteDivisionRing_units_isCyclic {D : Type*} [DivisionRing D] [Finite D] :
    IsCyclic Dˣ := by
  let _ : Field D := littleWedderburn D
  exact isCyclic_of_injective_ringHom (Units.coeHom D) Units.val_injective

/-! ### Section 3: Gordon-Motzkin and Wedderburn Root-Conjugacy Theorems -/

/-- An element in the center of a division ring is `IsConj`-conjugate only to itself. -/
theorem isConj_of_mem_center {D : Type*} [DivisionRing D] {a b : D}
    (ha : a ∈ Subring.center D) : IsConj a b ↔ a = b := by
  constructor
  · rintro ⟨d, hd⟩
    have hcomm : (d : D) * a = a * (d : D) := Subring.mem_center_iff.mp ha (d : D)
    exact mul_right_cancel₀ d.ne_zero (hcomm.symm.trans hd.eq)
  · rintro rfl
    exact IsConj.refl a

/-- **Lam's evaluation lemma for linear factors**: for `x ≠ c` in a division ring `D`,
`(q * (X - C c)).eval x = q.eval ((x - c) * x * (x - c)⁻¹) * (x - c)`. -/
theorem eval_mul_X_sub_C_of_ne {D : Type*} [DivisionRing D] (q : D[X]) (c x : D)
    (hx : x ≠ c) :
    (q * (X - C c)).eval x = q.eval ((x - c) * x * (x - c)⁻¹) * (x - c) := by
  have hev : (X - C c).eval x = x - c := by simp
  have hne : (X - C c).eval x ≠ 0 := hev ▸ sub_ne_zero.mpr hx
  simpa only [hev] using PaperLib.Polynomial.eval_mul_of_eval_ne_zero q hne

/-- **Gordon-Motzkin theorem**: a nonzero polynomial `f : D[X]` over a division ring `D` has roots
in at most `f.natDegree` distinct `IsConj`-conjugacy classes. -/
theorem gordonMotzkin_divisionRing_polyConjRoots {D : Type*} [DivisionRing D]
    (f : D[X]) (hf : f ≠ 0) (s : Finset D)
    (hroots : ∀ a ∈ s, f.eval a = 0)
    (hconj : ∀ a ∈ s, ∀ b ∈ s, IsConj a b → a = b) :
    s.card ≤ f.natDegree := by
  classical
  induction hcard : s.card generalizing s f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos n)
    obtain ⟨q, rfl⟩ := PaperLib.Polynomial.exists_eq_mul_X_sub_C_iff_isRoot.mpr (hroots c hc)
    have hq0 : q ≠ 0 := fun h => hf (by simp [h])
    have hdeg : (q * (X - C c)).natDegree = q.natDegree + 1 := by
      rw [Polynomial.natDegree_mul hq0 (Polynomial.X_sub_C_ne_zero c),
        Polynomial.natDegree_X_sub_C]
    set s' : Finset D := s.erase c
    let φ : D → D := fun a => (a - c) * a * (a - c)⁻¹
    have hφ_conj : ∀ a ∈ s', IsConj a (φ a) := fun a ha =>
      ⟨Units.mk0 (a - c) (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha)),
        (inv_mul_cancel_right₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase ha))
          ((a - c) * a)).symm⟩
    have hφ_inj : Set.InjOn φ s' := fun a ha b hb hEq => by
      have h2 := hφ_conj b hb
      rw [← hEq] at h2
      exact hconj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
        ((hφ_conj a ha).trans h2.symm)
    set t : Finset D := s'.image φ
    have ht_card : t.card = n := by
      rw [Finset.card_image_of_injOn hφ_inj, Finset.card_erase_of_mem hc, hcard]
      exact Nat.add_sub_cancel n 1
    have ht_roots : ∀ y ∈ t, q.eval y = 0 := fun y hy => by
      rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
      have hac : a ≠ c := Finset.ne_of_mem_erase ha
      have hroot := hroots a (Finset.mem_of_mem_erase ha)
      rw [eval_mul_X_sub_C_of_ne q c a hac] at hroot
      exact (mul_eq_zero.mp hroot).resolve_right (sub_ne_zero.mpr hac)
    have ht_conj : ∀ y₁ ∈ t, ∀ y₂ ∈ t, IsConj y₁ y₂ → y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂ h12
      rcases Finset.mem_image.mp hy₁ with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨b, hb, rfl⟩
      have hab := (hφ_conj a ha).trans (h12.trans (hφ_conj b hb).symm)
      rw [hconj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab]
    rw [hdeg]
    exact Nat.succ_le_succ (ih q hq0 t ht_roots ht_conj ht_card)

/-- **Wedderburn-Lam factorization root-conjugacy theorem**: any right root of a product of linear
factors `(X - C c₁) * ... * (X - C c_k)` over a division ring `D` is `IsConj`-conjugate to one
of the `cᵢ`. -/
theorem eval_prod_X_sub_C_eq_zero_exists_conj {D : Type*} [DivisionRing D]
    (l : List D) (x : D)
    (hx : (l.map fun c => X - C c).prod.eval x = 0) :
    ∃ c ∈ l, IsConj x c := by
  induction l using List.reverseRecOn generalizing x with
  | nil => simp at hx
  | append_singleton l c ih =>
    rw [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton] at hx
    by_cases hxc : x = c
    · exact ⟨c, by simp, hxc ▸ IsConj.refl c⟩
    · rw [eval_mul_X_sub_C_of_ne _ c x hxc] at hx
      have hq : (l.map fun d => X - C d).prod.eval ((x - c) * x * (x - c)⁻¹) = 0 :=
        (mul_eq_zero.mp hx).resolve_right (sub_ne_zero.mpr hxc)
      obtain ⟨d, hd, hconj⟩ := ih ((x - c) * x * (x - c)⁻¹) hq
      have hxc_conj : IsConj x ((x - c) * x * (x - c)⁻¹) :=
        ⟨Units.mk0 (x - c) (sub_ne_zero.mpr hxc),
          (inv_mul_cancel_right₀ (sub_ne_zero.mpr hxc) ((x - c) * x)).symm⟩
      exact ⟨d, List.mem_append_left [c] hd, hxc_conj.trans hconj⟩

/-! ### Section 4: Finite Commutative and Positive-Characteristic Subgroups -/

private lemma subring_closure_comm {R : Type*} [Ring R] {S : Set R}
    (hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ x ∈ Subring.closure S, ∀ y ∈ Subring.closure S, x * y = y * x := by
  have h1 : ∀ a ∈ S, ∀ y ∈ Subring.closure S, Commute a y := fun a ha y hy => by
    induction hy using Subring.closure_induction with
    | mem b hb => exact hS a ha b hb
    | zero => exact Commute.zero_right a
    | one => exact Commute.one_right a
    | add _ _ _ _ hb hc => exact hb.add_right hc
    | neg _ _ hb => exact hb.neg_right
    | mul _ _ _ _ hb hc => exact hb.mul_right hc
  intro x hx y hy
  induction hx using Subring.closure_induction with
  | mem a ha => exact h1 a ha y hy
  | zero => exact (Commute.zero_left y).eq
  | one => exact (Commute.one_left y).eq
  | add _ _ _ _ ha hb => exact (Commute.add_left ha hb).eq
  | neg _ _ ha => exact (Commute.neg_left ha).eq
  | mul _ _ _ _ ha hb => exact (Commute.mul_left ha hb).eq

/-- Every finite commutative subgroup of the unit group of a division ring is cyclic. -/
theorem finiteAbelianSubgroup_isCyclic {D : Type*} [DivisionRing D]
    (G : Subgroup Dˣ) [Finite G] (hcomm : ∀ x y : G, x * y = y * x) :
    IsCyclic G := by
  set S : Set D := Set.range (fun g : G => (g.1 : D))
  have hScomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    simpa using congrArg (fun u : G => (u.1 : D)) (hcomm g h)
  set R : Subring D := Subring.closure S
  let _ : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun a b => Subtype.ext (subring_closure_comm hScomm a.1 a.2 b.1 b.2) }
  let φ : G →* R :=
    { toFun := fun g => ⟨(g.1 : D), Subring.subset_closure ⟨g, rfl⟩⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl }
  exact isCyclic_of_injective_ringHom φ fun _ _ h =>
    Subtype.ext (Units.ext (congrArg Subtype.val h))

/-- **Herstein's theorem in positive characteristic**: in any division ring of positive
characteristic, every finite multiplicative subgroup is cyclic. -/
theorem herstein_finiteMultiplicativeSubgroup_isCyclic_of_posChar {D : Type*} [DivisionRing D]
    (hchar : ringChar D ≠ 0) (G : Subgroup Dˣ) [Finite G] :
    IsCyclic G := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  set p : ℕ := ringChar D
  have hcharD : CharP D p := ringChar.charP D
  have hp : p.Prime := (CharP.char_is_prime_or_zero D p).resolve_right hchar
  let evalSum : (G → Fin p) → D := fun c => ∑ g : G, ((c g).val : D) * (g.1 : D)
  have hmod : ∀ n : ℕ, ((n % p : ℕ) : D) = (n : D) := fun n => (CharP.cast_eq_mod D p n).symm
  have hneg : ∀ n : ℕ, -((n : D)) = (((p - n % p) % p : ℕ) : D) := fun n => by
    rw [hmod, ← hmod n]
    apply neg_eq_of_add_eq_zero_right
    rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.mod_lt n hp.pos).le, CharP.cast_eq_zero D p]
  let R : Subring D :=
    { carrier := Set.range evalSum
      zero_mem' := ⟨fun _ => ⟨0, hp.pos⟩, by simp [evalSum]⟩
      one_mem' := ⟨fun g => if g = 1 then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩, by
        simp [evalSum, apply_ite]⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨fun g => ⟨((c₁ g).val + (c₂ g).val) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
        simp only [evalSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun g _ => by rw [hmod, Nat.cast_add, add_mul]
      neg_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨fun g => ⟨(p - (c g).val % p) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
        simp only [evalSum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun g _ => by rw [← neg_mul, hneg]
      mul_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        refine ⟨fun k => ⟨(∑ g : G, (c₁ g).val * (c₂ (g⁻¹ * k)).val) % p,
          Nat.mod_lt _ hp.pos⟩, ?_⟩
        simp only [evalSum]
        calc
          ∑ k : G, (((∑ g : G, (c₁ g).val * (c₂ (g⁻¹ * k)).val) % p : ℕ) : D) * (k.1 : D)
              = ∑ k : G, ∑ g : G, ((c₁ g).val : D) * ((c₂ (g⁻¹ * k)).val : D) * (k.1 : D) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hmod, Nat.cast_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun g _ => by rw [Nat.cast_mul]
          _ = ∑ g : G, ∑ k : G, ((c₁ g).val : D) * ((c₂ (g⁻¹ * k)).val : D) * (k.1 : D) :=
                Finset.sum_comm
          _ = ∑ g : G, ∑ h : G, ((c₁ g).val : D) * ((c₂ h).val : D) * ((g * h : G).1 : D) :=
                Finset.sum_congr rfl fun g _ =>
                  Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => by simp
          _ = (∑ g : G, ((c₁ g).val : D) * (g.1 : D)) *
                (∑ h : G, ((c₂ h).val : D) * (h.1 : D)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun h _ => ?_
                simp only [Subgroup.coe_mul, Units.val_mul]
                rw [mul_assoc ((c₁ g).val : D) ((c₂ h).val : D),
                  ← mul_assoc ((c₂ h).val : D) (g.1 : D) (h.1 : D),
                  (Nat.commute_cast (g.1 : D) ((c₂ h).val)).eq.symm]
                simp only [mul_assoc] }
  have : Finite R := Set.finite_range evalSum
  have hmem : ∀ g : G, (g.1 : D) ∈ R := fun g =>
    ⟨fun h => if h = g then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩, by simp [evalSum, apply_ite]⟩
  exact finiteAbelianSubgroup_isCyclic G fun x y =>
    Subtype.ext (Units.ext (finiteSubring_comm R (hmem x) (hmem y)))

/-! ### Section 5: Concrete Non-Vacuity and Sharpness Witnesses -/

/-- In the Hamilton quaternions `Quaternion ℝ`, the three imaginary units `i`, `j`, `k` are
pairwise distinct roots of `X ^ 2 + 1` lying in the same `IsConj`-conjugacy class,
demonstrating that `gordonMotzkin_divisionRing_polyConjRoots` cannot bound the raw number of
roots. -/
theorem quaternionReal_X_sq_add_one_root_conj :
    let i : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let j : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    let k : Quaternion ℝ := ⟨0, 0, 0, 1⟩
    let f : (Quaternion ℝ)[X] := X ^ 2 + 1
    f.eval i = 0 ∧ f.eval j = 0 ∧ f.eval k = 0 ∧
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      IsConj i j ∧ IsConj i k := by
  intro i j k f
  have hi2 : i ^ 2 = -1 := by ext <;> simp [i, sq]
  have hj2 : j ^ 2 = -1 := by ext <;> simp [j, sq]
  have hk2 : k ^ 2 = -1 := by ext <;> simp [k, sq]
  have hu0 : i + j ≠ 0 := fun h => by
    have := congrArg QuaternionAlgebra.imI h; simp [i, j] at this
  have hv0 : i + k ≠ 0 := fun h => by
    have := congrArg QuaternionAlgebra.imI h; simp [i, k] at this
  refine ⟨by simp [f, eval_X_pow, hi2], by simp [f, eval_X_pow, hj2], by simp [f, eval_X_pow, hk2],
    fun h => by have := congrArg QuaternionAlgebra.imI h; simp [i, j] at this,
    fun h => by have := congrArg QuaternionAlgebra.imI h; simp [i, k] at this,
    fun h => by have := congrArg QuaternionAlgebra.imJ h; simp [j, k] at this,
    ⟨Units.mk0 (i + j) hu0, by ext <;> simp [i, j]⟩,
    ⟨Units.mk0 (i + k) hv0, by ext <;> simp [i, k]⟩⟩

/-- Concrete finite-field witness over `ZMod 5` illustrating Wedderburn's theorem and positive
characteristic cyclicity. -/
theorem zmodFive_wedderburn_witness :
    ringChar (ZMod 5) ≠ 0 ∧ Subring.center (ZMod 5) = ⊤ ∧ IsCyclic (ZMod 5)ˣ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, wedderburn_center_eq_top, finiteDivisionRing_units_isCyclic⟩
  rw [ZMod.ringChar_zmod_n]
  decide

end RingTheory.DiscDivisionMatrix

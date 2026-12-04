/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.BivariateShift.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Bounded Invertibility of Surjective Torus Shift-Commuting Operators

Establishes under standard Lean axioms that any surjective bounded linear operator `T` on
vector-valued $L^2(\mathbb{T}^d; K)$ over a finite-dimensional complex Hilbert space $K$ that
commutes with every coordinate bilateral shift `UnitAddTorus.torusShift i` is boundedly invertible
(`IsUnit T`), using an explicit measurable Gram–Schmidt kernel selector to rule out positive-measure
degeneracies of the matrix symbol.

## Main results

* `PaperLib.UnitAddTorus.isUnit_of_surjective_commute_torusShift`: a surjective bounded linear
  operator on `L²(𝕋ᵈ, K)` (`[FiniteDimensional ℂ K]`) commuting with every coordinate shift
  `UnitAddTorus.torusShift i` is a unit.

## References

* P. Ghatage and V. Mandrekar, *On Beurling type invariant subspaces of $L^2(\mathbb{T}^2)$ and
  their equivalence*, Journal of Operator Theory 20 (1988), no. 1, 83–89. Zbl 0703.46038.
* R. G. Douglas, *Banach Algebra Techniques in Operator Theory*, Graduate Texts in Mathematics,
  Springer, 1998. doi:10.1007/978-1-4612-1656-8, ISBN 9780387983776.
* H. Helson, *Lectures on Invariant Subspaces*, Elsevier, 1964.
  doi:10.1016/c2013-0-12454-3, ISBN 9781483232072.

## Tags

torus shift, commutant, multiplication operator, bounded invertibility, Gram-Schmidt
-/

public section

noncomputable section

open MeasureTheory Filter Submodule UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.UnitAddTorus

section GramSchmidtSelector

private def cvecInner {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, conj (x i) * y i

private def cvecNormSq {n : ℕ} (x : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, ‖x i‖ ^ 2

private lemma cvecInner_self {n : ℕ} (x : Fin n → ℂ) :
    cvecInner x x = (cvecNormSq x : ℂ) := by
  simp only [cvecInner, cvecNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.conj_mul', Complex.ofReal_pow]

private lemma cvecInner_conj_symm {n : ℕ} (x y : Fin n → ℂ) :
    cvecInner y x = conj (cvecInner x y) := by
  simp only [cvecInner, map_sum, map_mul, Complex.conj_conj]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma cvecInner_smul_left {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    cvecInner (c • x) y = conj c * cvecInner x y := by
  simp only [cvecInner, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

private lemma cvecInner_smul_right {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) :
    cvecInner x (c • y) = c * cvecInner x y := by
  simp only [cvecInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma cvecInner_add_left {n : ℕ} (x y z : Fin n → ℂ) :
    cvecInner (x + y) z = cvecInner x z + cvecInner y z := by
  simp only [cvecInner, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

private lemma cvecInner_add_right {n : ℕ} (x y z : Fin n → ℂ) :
    cvecInner x (y + z) = cvecInner x y + cvecInner x z := by
  simp only [cvecInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma cvecInner_sub_right {n : ℕ} (x y z : Fin n → ℂ) :
    cvecInner x (y - z) = cvecInner x y - cvecInner x z := by
  simp only [cvecInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma cvecInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι) (x : Fin n → ℂ)
    (y : ι → Fin n → ℂ) :
    cvecInner x (∑ j ∈ s, y j) = ∑ j ∈ s, cvecInner x (y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cvecInner]
  | insert a s ha ih => simp [Finset.sum_insert ha, cvecInner_add_right, ih]

private lemma cvecInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι) (x : ι → Fin n → ℂ)
    (y : Fin n → ℂ) :
    cvecInner (∑ j ∈ s, x j) y = ∑ j ∈ s, cvecInner (x j) y := by
  simp only [cvecInner, Finset.sum_apply, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

private lemma cvecNormSq_eq_zero_iff {n : ℕ} (x : Fin n → ℂ) :
    cvecNormSq x = 0 ↔ x = 0 := by
  rw [cvecNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ‖x i‖]
  simp [funext_iff]

private lemma cvecInner_eq_zero_of_mem_span {n : ℕ} {s : Set (Fin n → ℂ)} {w : Fin n → ℂ}
    (hs : ∀ x ∈ s, cvecInner x w = 0) {z : Fin n → ℂ} (hz : z ∈ Submodule.span ℂ s) :
    cvecInner z w = 0 := by
  induction hz using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [cvecInner]
  | add x y _ _ hx hy => rw [cvecInner_add_left, hx, hy, add_zero]
  | smul c x _ hx => rw [cvecInner_smul_left, hx, mul_zero]

private lemma measurable_cvec {α : Type*} [MeasurableSpace α] {n : ℕ} {f : α → Fin n → ℂ}
    (hf : ∀ i, Measurable fun a ↦ f a i) :
    Measurable f :=
  measurable_pi_iff.mpr hf

private lemma measurable_cvecInner {α : Type*} [MeasurableSpace α] {n : ℕ}
    {f g : α → Fin n → ℂ} (hf : ∀ i, Measurable fun a ↦ f a i)
    (hg : ∀ i, Measurable fun a ↦ g a i) :
    Measurable fun a ↦ cvecInner (f a) (g a) := by
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (Complex.continuous_conj.measurable.comp (hf i)).mul (hg i)

private def gsPrefix {n : ℕ} (v : Fin n → Fin n → ℂ) : ℕ → Fin n → Fin n → ℂ
  | 0 => fun _ _ ↦ 0
  | r + 1 =>
      let u := gsPrefix v r
      if h : r < n then
        let prev := v ⟨r, h⟩ -
          ∑ l : Fin r, cvecInner (u ⟨l.1, l.2.trans h⟩) (v ⟨r, h⟩) • u ⟨l.1, l.2.trans h⟩
        let next := if prev = 0 then 0 else ((Real.sqrt (cvecNormSq prev))⁻¹ : ℂ) • prev
        Function.update u ⟨r, h⟩ next
      else u

private lemma measurable_gsPrefix {α : Type*} [MeasurableSpace α] {n : ℕ}
    (v : Fin n → α → Fin n → ℂ) (hv : ∀ i j, Measurable fun a ↦ v i a j) (r : ℕ) :
    ∀ k j, Measurable fun a ↦ gsPrefix (fun i ↦ v i a) r k j := by
  induction r with
  | zero => intro _ _; exact measurable_const
  | succ r ih =>
      intro k j
      by_cases h : r < n
      · let prevFun (a : α) : Fin n → ℂ := v ⟨r, h⟩ a - ∑ l : Fin r,
          cvecInner (gsPrefix (fun i ↦ v i a) r ⟨l.1, l.2.trans h⟩) (v ⟨r, h⟩ a) •
            gsPrefix (fun i ↦ v i a) r ⟨l.1, l.2.trans h⟩
        have hprev : ∀ m, Measurable fun a ↦ prevFun a m := by
          intro m
          refine (hv ⟨r, h⟩ m).sub ?_
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.measurable_sum _ fun l _ ↦ ?_
          exact (measurable_cvecInner (ih ⟨l.1, l.2.trans h⟩) (hv ⟨r, h⟩)).mul
            (ih ⟨l.1, l.2.trans h⟩ m)
        have hprev_vec : Measurable prevFun := measurable_cvec hprev
        have hnorm : Measurable fun a ↦ ((Real.sqrt (cvecNormSq (prevFun a)))⁻¹ : ℂ) := by
          refine (Complex.continuous_ofReal.measurable.comp
            (Real.continuous_sqrt.measurable.comp ?_)).inv
          exact Finset.measurable_sum _ fun m _ ↦
            (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp (hprev m))
        have hnext : ∀ m, Measurable fun a ↦
            (if prevFun a = 0 then (0 : Fin n → ℂ)
             else ((Real.sqrt (cvecNormSq (prevFun a)))⁻¹ : ℂ) • prevFun a) m := by
          intro m
          have hset : MeasurableSet {a | prevFun a = 0} := hprev_vec (measurableSet_singleton 0)
          have hif : (fun a ↦ (if prevFun a = 0 then (0 : Fin n → ℂ)
              else ((Real.sqrt (cvecNormSq (prevFun a)))⁻¹ : ℂ) • prevFun a) m) =
              fun a ↦ if prevFun a = 0 then (0 : ℂ)
                else ((Real.sqrt (cvecNormSq (prevFun a)))⁻¹ : ℂ) * prevFun a m := by
            ext a; split_ifs <;> simp
          rw [hif]
          exact Measurable.ite hset measurable_const (hnorm.mul (hprev m))
        by_cases hk : k = ⟨r, h⟩
        · subst hk
          simpa [gsPrefix, h, prevFun] using hnext j
        · simpa [gsPrefix, h, hk] using ih k j
      · simpa [gsPrefix, h] using ih k j

private lemma gsPrefix_mem_span {n : ℕ} (v : Fin n → Fin n → ℂ) :
    ∀ s ≤ n, ∀ k : Fin n, gsPrefix v s k ∈ Submodule.span ℂ (Set.range v) := by
  intro s
  induction s with
  | zero => intro _ _; exact Submodule.zero_mem _
  | succ s ih =>
      intro hs k
      by_cases hsn : s < n
      · simp only [gsPrefix, hsn, ↓reduceDIte]
        by_cases hks : k = ⟨s, hsn⟩
        · subst hks
          rw [Function.update_self]
          split_ifs
          · exact Submodule.zero_mem _
          · refine Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.subset_span ⟨⟨s, hsn⟩, rfl⟩) ?_)
            exact Submodule.sum_mem _ fun l _ ↦
              Submodule.smul_mem _ _ (ih (Nat.le_of_succ_le hs) _)
        · rw [Function.update_of_ne hks]
          exact ih (Nat.le_of_succ_le hs) k
      · simp only [gsPrefix, hsn, ↓reduceDIte]
        exact ih (Nat.le_of_succ_le hs) k

private lemma gsPrefix_spec {n : ℕ} (v : Fin n → Fin n → ℂ) (r : ℕ) (hr : r ≤ n) :
    (∀ j : Fin n, r ≤ j.1 → gsPrefix v r j = 0) ∧
    (∀ j : Fin n, j.1 < r → gsPrefix v r j = 0 ∨ cvecNormSq (gsPrefix v r j) = 1) ∧
    (∀ i j : Fin n, i.1 < r → j.1 < r → i ≠ j →
      cvecInner (gsPrefix v r i) (gsPrefix v r j) = 0) ∧
    (∀ k : Fin n, k.1 < r → v k ∈ Submodule.span ℂ (Set.range (gsPrefix v r))) := by
  induction r with
  | zero =>
      refine ⟨fun _ _ ↦ rfl, fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
        fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ r ih =>
      obtain ⟨hzero, hunit, horth, hspan⟩ := ih (Nat.le_of_succ_le hr)
      have hrn : r < n := hr
      set u := gsPrefix v r
      set prev := v ⟨r, hrn⟩ -
        ∑ l : Fin r, cvecInner (u ⟨l.1, l.2.trans hrn⟩) (v ⟨r, hrn⟩) •
          u ⟨l.1, l.2.trans hrn⟩
      set next := if prev = 0 then (0 : Fin n → ℂ)
        else ((Real.sqrt (cvecNormSq prev))⁻¹ : ℂ) • prev
      have hupd : gsPrefix v (r + 1) = Function.update u ⟨r, hrn⟩ next := by
        simp [gsPrefix, hrn, u, prev, next]
      have hprev_orth : ∀ m : Fin n, m.1 < r → cvecInner (u m) prev = 0 := by
        intro m hm
        rw [cvecInner_sub_right, cvecInner_sum_right]
        have heq : (∑ l : Fin r,
            cvecInner (u m) (cvecInner (u ⟨l.1, l.2.trans hrn⟩) (v ⟨r, hrn⟩) •
              u ⟨l.1, l.2.trans hrn⟩)) =
            cvecInner (u m) (v ⟨r, hrn⟩) * cvecInner (u m) (u m) := by
          rw [Finset.sum_eq_single (⟨m.1, hm⟩ : Fin r)]
          · rw [cvecInner_smul_right, mul_comm,
              show (⟨m.1, hm.trans hrn⟩ : Fin n) = m from Fin.ext rfl]
          · intro l _ hl
            have hne : m ≠ ⟨l.1, l.2.trans hrn⟩ := fun he ↦ hl (Fin.ext (congrArg Fin.val he).symm)
            rw [cvecInner_smul_right, horth m ⟨l.1, l.2.trans hrn⟩ hm l.2 hne, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ (⟨m.1, hm⟩ : Fin r)) hmem
        rw [heq]
        rcases hunit m hm with hu0 | hu1
        · change u m = 0 at hu0
          rw [hu0]
          simp [cvecInner]
        · rw [cvecInner_self, hu1, Complex.ofReal_one, mul_one, sub_self]
      have hnext_orth : ∀ m : Fin n, m.1 < r → cvecInner (u m) next = 0 := by
        intro m hm
        dsimp only [next]
        split_ifs
        · simp [cvecInner]
        · rw [cvecInner_smul_right, hprev_orth m hm, mul_zero]
      have hnext_unit : next = 0 ∨ cvecNormSq next = 1 := by
        dsimp only [next]
        split_ifs with hp
        · exact Or.inl rfl
        · right
          have hpos : 0 < cvecNormSq prev :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Ne.symm (mt (cvecNormSq_eq_zero_iff prev).mp hp))
          simp only [cvecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, inv_pow]
          rw [← Finset.mul_sum]
          have hsq : (|Real.sqrt (cvecNormSq prev)| ^ 2)⁻¹ = (cvecNormSq prev)⁻¹ := by
            rw [sq_abs, Real.sq_sqrt hpos.le]
          change (|Real.sqrt (cvecNormSq prev)| ^ 2)⁻¹ * cvecNormSq prev = 1
          rw [hsq]
          exact inv_mul_cancel₀ hpos.ne'
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ ⟨r, hrn⟩ := fun h ↦ by simp [h] at hj
        rw [hupd, Function.update_of_ne hne]
        exact hzero j (Nat.le_of_succ_le hj)
      · intro j hj
        rw [hupd]
        by_cases hjr : j = ⟨r, hrn⟩
        · simpa [hjr] using hnext_unit
        · rw [Function.update_of_ne hjr]
          exact hunit j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦
            hjr (Fin.ext h))
      · intro i j hi hj hij
        rw [hupd]
        by_cases hir : i = ⟨r, hrn⟩
        · have hjne : j ≠ ⟨r, hrn⟩ := fun h ↦ hij (hir.trans h.symm)
          have hjt : j.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦
            hjne (Fin.ext h)
          rw [hir, Function.update_self, Function.update_of_ne hjne,
            cvecInner_conj_symm, hnext_orth j hjt, map_zero]
        · by_cases hjr : j = ⟨r, hrn⟩
          · have hit : i.1 < r := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun h ↦
              hir (Fin.ext h)
            rw [hjr, Function.update_self, Function.update_of_ne hir]
            exact hnext_orth i hit
          · rw [Function.update_of_ne hir, Function.update_of_ne hjr]
            exact horth i j
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) fun h ↦ hir (Fin.ext h))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) fun h ↦ hjr (Fin.ext h)) hij
      · have hprev_mem : ∀ k : Fin n, k.1 < r →
            u k ∈ Submodule.span ℂ (Set.range (gsPrefix v (r + 1))) := by
          intro k hk
          have hne : k ≠ ⟨r, hrn⟩ := fun h ↦ Nat.lt_irrefl r (by subst h; exact hk)
          refine Submodule.subset_span ⟨k, ?_⟩
          rw [hupd, Function.update_of_ne hne]
        have hsub : Submodule.span ℂ (Set.range u) ≤
            Submodule.span ℂ (Set.range (gsPrefix v (r + 1))) := by
          rw [Submodule.span_le]
          rintro _ ⟨k, rfl⟩
          by_cases hk : k.1 < r
          · exact hprev_mem k hk
          · rw [hzero k (Nat.not_lt.mp hk)]
            exact Submodule.zero_mem _
        intro k hk
        by_cases hkr : k.1 < r
        · exact hsub (hspan k hkr)
        · have hk_eq : k = ⟨r, hrn⟩ :=
            Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hkr))
          subst hk_eq
          have hsum_mem : ∑ l : Fin r, cvecInner (u ⟨l.1, l.2.trans hrn⟩) (v ⟨r, hrn⟩) •
              u ⟨l.1, l.2.trans hrn⟩ ∈ Submodule.span ℂ (Set.range (gsPrefix v (r + 1))) :=
            Submodule.sum_mem _ fun l _ ↦
              Submodule.smul_mem _ _ (hprev_mem ⟨l.1, l.2.trans hrn⟩ l.2)
          have hprev_in : prev ∈ Submodule.span ℂ (Set.range (gsPrefix v (r + 1))) := by
            by_cases hp : prev = 0
            · rw [hp]; exact Submodule.zero_mem _
            · have hpos : 0 < Real.sqrt (cvecNormSq prev) := by
                refine Real.sqrt_pos.mpr ?_
                exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                  (Ne.symm (mt (cvecNormSq_eq_zero_iff prev).mp hp))
              have hnext_mem : next ∈ Submodule.span ℂ (Set.range (gsPrefix v (r + 1))) :=
                Submodule.subset_span ⟨⟨r, hrn⟩, by rw [hupd, Function.update_self]⟩
              have hnext_eq : next = ((Real.sqrt (cvecNormSq prev))⁻¹ : ℂ) • prev :=
                ite_eq_right_iff.mpr fun h ↦ absurd h hp
              have hprev_eq : prev = (Real.sqrt (cvecNormSq prev) : ℂ) • next := by
                rw [hnext_eq, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne'),
                  one_smul]
              rw [hprev_eq]
              exact Submodule.smul_mem _ _ hnext_mem
          have hrecon : v ⟨r, hrn⟩ = prev + ∑ l : Fin r,
              cvecInner (u ⟨l.1, l.2.trans hrn⟩) (v ⟨r, hrn⟩) • u ⟨l.1, l.2.trans hrn⟩ := by
            simp only [prev, sub_add_cancel]
          rw [hrecon]
          exact Submodule.add_mem _ hprev_in hsum_mem

private lemma exists_cvec_orth_of_det_eq_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hdet : M.det = 0) :
    ∃ j : Fin n,
      let u := gsPrefix (fun col row ↦ M row col) n
      let e : Fin n → ℂ := Pi.single j 1
      let w := e - ∑ r : Fin n, cvecInner (u r) e • u r
      w ≠ 0 ∧ cvecNormSq w ≤ 1 ∧
        ∀ col : Fin n, cvecInner (fun row ↦ M row col) w = 0 := by
  classical
  let v : Fin n → Fin n → ℂ := fun col row ↦ M row col
  let u := gsPrefix v n
  obtain ⟨_, hunit, horth, hspan⟩ := gsPrefix_spec v n le_rfl
  let w : Fin n → Fin n → ℂ := fun j ↦
    Pi.single j (1 : ℂ) - ∑ r : Fin n, cvecInner (u r) (Pi.single j 1) • u r
  have hu_orth_w : ∀ j r : Fin n, cvecInner (u r) (w j) = 0 := by
    intro j r
    rw [cvecInner_sub_right, cvecInner_sum_right]
    have hsum : (∑ m : Fin n, cvecInner (u r) (cvecInner (u m) (Pi.single j 1) • u m)) =
        cvecInner (u r) (Pi.single j 1) * cvecInner (u r) (u r) := by
      rw [Finset.sum_eq_single r]
      · rw [cvecInner_smul_right, mul_comm]
      · intro m _ hmr
        rw [cvecInner_smul_right, horth r m r.2 m.2 hmr.symm, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [hsum]
    rcases hunit r r.2 with hu0 | hu1
    · change u r = 0 at hu0
      rw [hu0]
      simp [cvecInner]
    · rw [cvecInner_self, hu1, Complex.ofReal_one, mul_one, sub_self]
  have hw_orth_v : ∀ j col : Fin n, cvecInner (v col) (w j) = 0 := fun j col ↦
    cvecInner_eq_zero_of_mem_span (by rintro _ ⟨r, rfl⟩; exact hu_orth_w j r) (hspan col col.2)
  have hw_norm : ∀ j : Fin n, cvecNormSq (w j) ≤ 1 := by
    intro j
    set proj : Fin n → ℂ := ∑ r : Fin n, cvecInner (u r) (Pi.single j 1) • u r
    have hpow : cvecInner proj (w j) = 0 := by
      rw [cvecInner_sum_left]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [cvecInner_smul_left, hu_orth_w j r, mul_zero]
    have hdecomp : Pi.single j (1 : ℂ) = proj + w j := by simp [w, proj]
    have he1 : cvecNormSq (Pi.single j (1 : ℂ)) = 1 := by
      rw [cvecNormSq, Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp
    have hpyth : cvecInner (proj + w j) (proj + w j) =
        cvecInner proj proj + cvecInner proj (w j) +
          cvecInner (w j) proj + cvecInner (w j) (w j) := by
      simp only [cvecInner, Pi.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have hconj : cvecInner (w j) proj = 0 := by
      rw [cvecInner_conj_symm, hpow, map_zero]
    rw [← hdecomp, cvecInner_self, he1, Complex.ofReal_one, hpow, hconj] at hpyth
    have hre := congrArg Complex.re hpyth
    rw [cvecInner_self, cvecInner_self] at hre
    simp only [Complex.one_re, Complex.add_re, Complex.ofReal_re, add_zero] at hre
    have hp_nonneg : 0 ≤ cvecNormSq proj := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  obtain ⟨y, hy0, hyM⟩ := (Matrix.exists_vecMul_eq_zero_iff (M := M)).mpr hdet
  have hex : ∃ j : Fin n, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    let ys : Fin n → ℂ := fun row ↦ conj (y row)
    have hys0 : ys ≠ 0 := fun h ↦ hy0 (funext fun row ↦ by
      have := congrArg conj (congrFun h row)
      simpa [ys] using this)
    have hy_orth_v : ∀ col : Fin n, cvecInner (v col) ys = 0 := by
      intro col
      have hcol : ∑ i : Fin n, y i * M i col = 0 := by
        simpa [Matrix.vecMul, dotProduct] using congrFun hyM col
      have hconj : cvecInner (v col) ys = conj (∑ i : Fin n, y i * M i col) := by
        simp only [cvecInner, ys, v, map_sum, map_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hconj, hcol, map_zero]
    have hy_in : ys ∈ Submodule.span ℂ (Set.range fun j : Fin n ↦ Pi.single j (1 : ℂ)) := by
      have : ys = ∑ j : Fin n, ys j • Pi.single j (1 : ℂ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hys_in_u : ys ∈ Submodule.span ℂ (Set.range u) := by
      refine (Submodule.span_le.mpr ?_) hy_in
      rintro _ ⟨j, rfl⟩
      have hj : Pi.single j (1 : ℂ) = ∑ r : Fin n, cvecInner (u r) (Pi.single j 1) • u r := by
        simpa [w, sub_eq_zero] using hall j
      change Pi.single j (1 : ℂ) ∈ Submodule.span ℂ (Set.range u)
      rw [hj]
      exact Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    have hspan_v : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range v) := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      exact gsPrefix_mem_span v n le_rfl r
    have hy_self : cvecInner ys ys = 0 :=
      cvecInner_eq_zero_of_mem_span (by rintro _ ⟨col, rfl⟩; exact hy_orth_v col)
        (hspan_v hys_in_u)
    rw [cvecInner_self, Complex.ofReal_eq_zero, cvecNormSq_eq_zero_iff] at hy_self
    exact hys0 hy_self
  obtain ⟨j, hj⟩ := hex
  exact ⟨j, hj, hw_norm j, hw_orth_v j⟩

end GramSchmidtSelector

section FiniteDimCommutant

private lemma coeFn_finset_sum_ae {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) (F : ι → Lp E p μ) (G : ι → α → E)
    (hFG : ∀ i ∈ s, (F i : α → E) =ᵐ[μ] G i) :
    (⇑(∑ i ∈ s, F i) : α → E) =ᵐ[μ] fun a ↦ ∑ i ∈ s, G i a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [Lp.coeFn_zero E p μ] with a ha
      simpa only [Finset.sum_empty, Pi.zero_apply] using ha
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hhead : (F a : α → E) =ᵐ[μ] G a := hFG a (Finset.mem_insert_self a s)
      have htail := ih fun i hi ↦ hFG i (Finset.mem_insert_of_mem hi)
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), hhead, htail] with z hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert ha]

private lemma inner_orthonormalBasis_sum_smul {ι K : Type*} [Fintype ι]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (b : OrthonormalBasis ι ℂ K)
    (c : ι → ℂ) (i : ι) :
    ⟪b i, ∑ k : ι, c k • b k⟫_ℂ = c i := by
  classical
  simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma exists_measurable_matrixSymbol_of_commute_torusShift
    {d K : Type*} [Fintype d] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ K)
    {T : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d))}
    (hcomm : ∀ i : d, Commute T (torusShift i)) :
    ∃ φ : Fin n → Fin n → UnitAddTorus d → ℂ,
      (∀ i j, Measurable (φ i j)) ∧
      ∀ f : Lp K 2 (volume : Measure (UnitAddTorus d)),
        (T f : UnitAddTorus d → K) =ᵐ[volume]
          fun z ↦ ∑ i : Fin n, (∑ j : Fin n, φ i j z * ⟪b j, f z⟫_ℂ) • b i := by
  let coordProj (i : Fin n) :
      Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
        Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
    (innerSL ℂ (b i)).compLpL 2 (volume : Measure (UnitAddTorus d))
  let coordIncl (i : Fin n) :
      Lp ℂ 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
        Lp K 2 (volume : Measure (UnitAddTorus d)) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)).compLpL 2 (volume : Measure (UnitAddTorus d))
  have hcoordProj_ae (i : Fin n) (f : Lp K 2 (volume : Measure (UnitAddTorus d))) :
      (coordProj i f : UnitAddTorus d → ℂ) =ᵐ[volume] fun z ↦ ⟪b i, f z⟫_ℂ :=
    (innerSL ℂ (b i)).coeFn_compLpL f
  have hcoordIncl_ae (i : Fin n) (u : Lp ℂ 2 (volume : Measure (UnitAddTorus d))) :
      (coordIncl i u : UnitAddTorus d → K) =ᵐ[volume] fun z ↦ u z • b i :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (b i)).coeFn_compLpL u
  have hdecomp : ∀ f : Lp K 2 (volume : Measure (UnitAddTorus d)),
      f = ∑ j : Fin n, coordIncl j (coordProj j f) := by
    intro f
    have hsum_ae : ⇑(∑ j : Fin n, coordIncl j (coordProj j f)) =ᵐ[volume]
        fun z ↦ ∑ j : Fin n, ⟪b j, f z⟫_ℂ • b j :=
      coeFn_finset_sum_ae Finset.univ _ _ fun j _ ↦ by
        filter_upwards [hcoordIncl_ae j (coordProj j f), hcoordProj_ae j f] with z h1 h2
        rw [h1, h2]
    apply Lp.ext
    filter_upwards [hsum_ae] with z hz
    rw [hz, b.sum_repr']
  have hcoordProj_comm (i : Fin n) (k : d) :
      coordProj i ∘L torusShift (K := K) k = torusShift (K := ℂ) k ∘L coordProj i := by
    apply ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
    filter_upwards [(innerSL ℂ (b i)).coeFn_compLpL (torusShift k f),
      torusShift_ae (K := K) k f, torusShift_ae (K := ℂ) k (coordProj i f),
      hcoordProj_ae i f] with z h1 h2 h3 h4
    change (coordProj i (torusShift k f) : UnitAddTorus d → ℂ) z =
      (torusShift k (coordProj i f) : UnitAddTorus d → ℂ) z
    rw [h1, h2, innerSL_apply_apply, inner_smul_right, h3, h4, smul_eq_mul]
  have hcoordIncl_comm (j : Fin n) (k : d) :
      coordIncl j ∘L torusShift (K := ℂ) k = torusShift (K := K) k ∘L coordIncl j := by
    apply ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    filter_upwards [hcoordIncl_ae j (torusShift k u), torusShift_ae (K := ℂ) k u,
      torusShift_ae (K := K) k (coordIncl j u), hcoordIncl_ae j u] with z h1 h2 h3 h4
    change (coordIncl j (torusShift k u) : UnitAddTorus d → K) z =
      (torusShift k (coordIncl j u) : UnitAddTorus d → K) z
    rw [h1, h2, smul_eq_mul, h3, h4, smul_smul]
  have hmat_comm (i j : Fin n) (k : d) :
      Commute (coordProj i ∘L T ∘L coordIncl j) (torusShift (K := ℂ) k) := by
    rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    have hTk : T ∘L torusShift (K := K) k = torusShift (K := K) k ∘L T := by
      simpa [ContinuousLinearMap.mul_def] using (hcomm k).eq
    calc (coordProj i ∘L T ∘L coordIncl j) ∘L torusShift (K := ℂ) k
        = coordProj i ∘L T ∘L (coordIncl j ∘L torusShift (K := ℂ) k) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = coordProj i ∘L (T ∘L torusShift (K := K) k) ∘L coordIncl j := by
            rw [hcoordIncl_comm]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (coordProj i ∘L torusShift (K := K) k) ∘L T ∘L coordIncl j := by
            rw [hTk]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = torusShift (K := ℂ) k ∘L (coordProj i ∘L T ∘L coordIncl j) := by
            rw [hcoordProj_comm]
            simp only [ContinuousLinearMap.comp_assoc]
  choose Φ hΦ using fun i j ↦
    (commute_torusShift_iff_exists_multiplicationOperator
      (coordProj i ∘L T ∘L coordIncl j)).mp (hmat_comm i j)
  let φ : Fin n → Fin n → UnitAddTorus d → ℂ := fun i j ↦
    (Lp.aestronglyMeasurable (Φ i j)).mk (Φ i j)
  have hφ_ae : ∀ i j, (Φ i j : UnitAddTorus d → ℂ) =ᵐ[volume] φ i j := fun i j ↦
    (Lp.aestronglyMeasurable (Φ i j)).ae_eq_mk
  have hφ_meas : ∀ i j, Measurable (φ i j) := fun i j ↦
    (Lp.aestronglyMeasurable (Φ i j)).stronglyMeasurable_mk.measurable
  refine ⟨φ, hφ_meas, fun f ↦ ?_⟩
  have hTf : T f = ∑ i : Fin n, ∑ j : Fin n,
      coordIncl i (Lp.multiplicationOperator (Φ i j) (coordProj j f)) := by
    conv_lhs => rw [hdecomp (T f)]
    calc ∑ i : Fin n, coordIncl i (coordProj i (T f))
        = ∑ i : Fin n, coordIncl i
            (coordProj i (T (∑ j : Fin n, coordIncl j (coordProj j f)))) :=
            Finset.sum_congr rfl fun i _ ↦ by conv_lhs => rw [hdecomp f]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            coordIncl i ((coordProj i ∘L T ∘L coordIncl j) (coordProj j f)) := by
            simp_rw [map_sum, ContinuousLinearMap.comp_apply]
      _ = ∑ i : Fin n, ∑ j : Fin n,
            coordIncl i (Lp.multiplicationOperator (Φ i j) (coordProj j f)) := by
            simp_rw [hΦ]
  have hterm_ae (i j : Fin n) :
      (coordIncl i (Lp.multiplicationOperator (Φ i j) (coordProj j f)) : UnitAddTorus d → K)
        =ᵐ[volume] fun z ↦ (φ i j z * ⟪b j, f z⟫_ℂ) • b i := by
    filter_upwards [hcoordIncl_ae i (Lp.multiplicationOperator (Φ i j) (coordProj j f)),
      Lp.multiplicationOperator_ae (Φ i j) (coordProj j f),
      hφ_ae i j, hcoordProj_ae j f] with z h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul]
  have hsum_i (i : Fin n) :
      ⇑(∑ j : Fin n, coordIncl i (Lp.multiplicationOperator (Φ i j) (coordProj j f))) =ᵐ[volume]
        fun z ↦ (∑ j : Fin n, φ i j z * ⟪b j, f z⟫_ℂ) • b i := by
    filter_upwards [coeFn_finset_sum_ae Finset.univ _ _ fun j _ ↦ hterm_ae i j] with z hz
    rw [hz, Finset.sum_smul]
  rw [hTf]
  exact coeFn_finset_sum_ae Finset.univ _ _ fun i _ ↦ hsum_i i

private lemma ae_det_ne_zero_of_surjective_matrixSymbol
    {d K : Type*} [Fintype d] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ K)
    {T : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d))}
    (hsurj : Function.Surjective T)
    (φ : Fin n → Fin n → UnitAddTorus d → ℂ) (hφ_meas : ∀ i j, Measurable (φ i j))
    (hT_ae : ∀ f : Lp K 2 (volume : Measure (UnitAddTorus d)),
      (T f : UnitAddTorus d → K) =ᵐ[volume]
        fun z ↦ ∑ i : Fin n, (∑ j : Fin n, φ i j z * ⟪b j, f z⟫_ℂ) • b i) :
    ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)), (Matrix.of fun i j ↦ φ i j z).det ≠ 0 := by
  classical
  let A : UnitAddTorus d → Matrix (Fin n) (Fin n) ℂ := fun z ↦ Matrix.of fun i j ↦ φ i j z
  let S : Set (UnitAddTorus d) := {z | (A z).det = 0}
  have hA_det_meas : Measurable fun z ↦ (A z).det := by
    simp only [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    exact (Finset.measurable_prod _ fun i _ ↦ hφ_meas (σ i) i).const_smul _
  have hS_meas : MeasurableSet S := hA_det_meas (measurableSet_singleton 0)
  suffices hS_null : volume S = 0 from ae_iff.mpr (by simpa [S] using hS_null)
  by_contra hS_pos
  let wFun : Fin n → UnitAddTorus d → Fin n → ℂ := fun j z ↦
    Pi.single j (1 : ℂ) -
      ∑ r : Fin n, cvecInner (gsPrefix (fun col row ↦ φ row col z) n r) (Pi.single j 1) •
        gsPrefix (fun col row ↦ φ row col z) n r
  have hw_meas : ∀ j r, Measurable fun z ↦ wFun j z r := by
    intro j r
    refine measurable_const.sub ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    have hgs := measurable_gsPrefix (fun col z row ↦ φ row col z)
      (fun col row ↦ hφ_meas row col) n
    exact (measurable_cvecInner (g := fun _ ↦ Pi.single j (1 : ℂ))
      (hgs l) fun _ ↦ measurable_const).mul (hgs l r)
  let Ssub (j : Fin n) : Set (UnitAddTorus d) :=
    S ∩ {z | wFun j z ≠ 0 ∧ cvecNormSq (wFun j z) ≤ 1 ∧
      ∀ col : Fin n, cvecInner (fun row ↦ φ row col z) (wFun j z) = 0}
  have hSsub_meas (j : Fin n) : MeasurableSet (Ssub j) := by
    refine hS_meas.inter ?_
    have h1 : MeasurableSet {z | wFun j z ≠ 0} :=
      ((measurable_cvec (hw_meas j)) (measurableSet_singleton 0)).compl
    have h2 : MeasurableSet {z | cvecNormSq (wFun j z) ≤ 1} :=
      (Finset.measurable_sum _ fun r _ ↦
        (continuous_pow 2).measurable.comp (continuous_norm.measurable.comp (hw_meas j r)))
        measurableSet_Iic
    have h3col : ∀ col : Fin n,
        MeasurableSet {z | cvecInner (fun row ↦ φ row col z) (wFun j z) = 0} := fun col ↦
      (measurable_cvecInner (fun row ↦ hφ_meas row col) (hw_meas j)) (measurableSet_singleton 0)
    have h3 : MeasurableSet {z | ∀ col : Fin n,
        cvecInner (fun row ↦ φ row col z) (wFun j z) = 0} := by
      simpa only [Set.ofPred_forall] using MeasurableSet.iInter h3col
    exact h1.inter (h2.inter h3)
  have hS_cov : S ⊆ ⋃ j : Fin n, Ssub j := by
    intro z hzS
    obtain ⟨j, hj1, hj2, hj3⟩ := exists_cvec_orth_of_det_eq_zero (A z) hzS
    exact Set.mem_iUnion.mpr ⟨j, hzS, hj1, hj2, hj3⟩
  have hex_j : ∃ j : Fin n, volume (Ssub j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hS_pos (measure_mono_null hS_cov (measure_iUnion_null hall))
  obtain ⟨j₀, hj₀⟩ := hex_j
  let gFun : UnitAddTorus d → K := fun z ↦
    if z ∈ Ssub j₀ then ∑ i : Fin n, wFun j₀ z i • b i else 0
  have hg_sm : AEStronglyMeasurable gFun volume := by
    have hg0 : StronglyMeasurable fun z ↦ ∑ i : Fin n, wFun j₀ z i • b i :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
        ((hw_meas j₀ i).stronglyMeasurable).smul_const (b i)
    exact (hg0.indicator (hSsub_meas j₀)).aestronglyMeasurable.congr
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ Ssub j₀ <;> simp [gFun, Set.indicator, hz])
  have hg_bdd : ∀ z : UnitAddTorus d, ‖gFun z‖ ≤ 1 := by
    intro z
    dsimp only [gFun]
    split_ifs with hz
    · have hsq : ‖∑ i : Fin n, wFun j₀ z i • b i‖ ^ 2 = cvecNormSq (wFun j₀ z) := by
        have hnorm : ‖∑ i : Fin n, wFun j₀ z i • b i‖ ^ 2 =
            Complex.re ⟪∑ i : Fin n, wFun j₀ z i • b i, ∑ i : Fin n, wFun j₀ z i • b i⟫_ℂ := by
          rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
        rw [hnorm, ← b.sum_inner_mul_inner]
        have hterm (i : Fin n) :
            ⟪∑ k : Fin n, wFun j₀ z k • b k, b i⟫_ℂ *
              ⟪b i, ∑ k : Fin n, wFun j₀ z k • b k⟫_ℂ = ((‖wFun j₀ z i‖ ^ 2 : ℝ) : ℂ) := by
          rw [← inner_conj_symm _ (b i), inner_orthonormalBasis_sum_smul b,
            Complex.conj_mul', Complex.ofReal_pow]
        simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re, cvecNormSq]
      have h1 : ‖∑ i : Fin n, wFun j₀ z i • b i‖ ^ 2 ≤ 1 ^ 2 := by
        rw [hsq, one_pow]; exact hz.2.2.1
      nlinarith [norm_nonneg (∑ i : Fin n, wFun j₀ z i • b i)]
    · simp
  have hg_mem : MemLp gFun 2 (volume : Measure (UnitAddTorus d)) :=
    MemLp.of_bound hg_sm 1 (Eventually.of_forall hg_bdd)
  let g : Lp K 2 (volume : Measure (UnitAddTorus d)) := hg_mem.toLp gFun
  obtain ⟨f, hf⟩ := hsurj g
  have hinner : ⟪T f, g⟫_ℂ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hT_ae f, hg_mem.coeFn_toLp] with z hTf hgf
    rw [hTf, hgf]
    dsimp only [gFun]
    split_ifs with hz
    · have hlhs : ⟪∑ i : Fin n, (∑ col : Fin n, φ i col z * ⟪b col, f z⟫_ℂ) • b i,
          ∑ k : Fin n, wFun j₀ z k • b k⟫_ℂ =
          ∑ i : Fin n, conj (∑ col : Fin n, φ i col z * ⟪b col, f z⟫_ℂ) * wFun j₀ z i := by
        simp only [sum_inner, inner_smul_left]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_orthonormalBasis_sum_smul b]
      rw [hlhs]
      simp_rw [map_sum, Finset.sum_mul]
      have hswap : (∑ i : Fin n, ∑ col : Fin n,
            conj (φ i col z * ⟪b col, f z⟫_ℂ) * wFun j₀ z i) =
          ∑ col : Fin n, ⟪f z, b col⟫_ℂ * cvecInner (fun row ↦ φ row col z) (wFun j₀ z) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        simp only [cvecInner, Finset.mul_sum, map_mul, inner_conj_symm]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hswap]
      exact Finset.sum_eq_zero fun col _ ↦ by rw [hz.2.2.2 col, mul_zero]
    · simp
  rw [hf, inner_self_eq_zero] at hinner
  have hg0 : gFun =ᵐ[volume] 0 := by
    have : (g : UnitAddTorus d → K) =ᵐ[volume] 0 :=
      hinner ▸ Lp.coeFn_zero K 2 volume
    exact hg_mem.coeFn_toLp.symm.trans this
  have hnull : volume (Ssub j₀) = 0 := by
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hg0)
    change gFun z ≠ 0
    simp only [gFun, hz, ↓reduceIte]
    intro hsum0
    apply hz.2.1
    ext i
    have hi := congrArg (fun x : K ↦ ⟪b i, x⟫_ℂ) hsum0
    rw [inner_orthonormalBasis_sum_smul b, inner_zero_right] at hi
    exact hi
  exact hj₀ hnull

/-- Any surjective bounded linear operator on `L²(𝕋ᵈ, K)` (with `FiniteDimensional ℂ K`) that
commutes with all coordinate bilateral shifts `UnitAddTorus.torusShift i` is boundedly
invertible. -/
theorem isUnit_of_surjective_commute_torusShift
    {d K : Type*} [Fintype d] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K]
    {T : Lp K 2 (volume : Measure (UnitAddTorus d)) →L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d))}
    (hsurj : Function.Surjective T) (hcomm : ∀ i : d, Commute T (torusShift i)) :
    IsUnit T := by
  classical
  have : CompleteSpace K := FiniteDimensional.completeSpace ℂ K
  let n : ℕ := Module.finrank ℂ K
  let b : OrthonormalBasis (Fin n) ℂ K := stdOrthonormalBasis ℂ K
  -- Step 1: Represent `T` pointwise a.e. by a measurable `n × n` matrix symbol.
  obtain ⟨φ, hφ_meas, hT_ae⟩ :=
    exists_measurable_matrixSymbol_of_commute_torusShift b hcomm
  -- Step 2: Surjectivity forces the matrix symbol to have nonzero determinant almost everywhere.
  have hdet_ae : ∀ᵐ z ∂(volume : Measure (UnitAddTorus d)),
      (Matrix.of fun i j ↦ φ i j z).det ≠ 0 :=
    ae_det_ne_zero_of_surjective_matrixSymbol b hsurj φ hφ_meas hT_ae
  -- Step 3: Deduce injectivity of `T` and conclude via the Banach bounded inverse theorem.
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hf_ae : (f : UnitAddTorus d → K) =ᵐ[volume] 0 := by
      filter_upwards [hT_ae f, hdet_ae, show (T f : UnitAddTorus d → K) =ᵐ[volume] 0 from
          hf ▸ Lp.coeFn_zero K 2 volume] with z hTf hdet h0
      have hsum0 : ∑ i : Fin n, (∑ j : Fin n, φ i j z * ⟪b j, f z⟫_ℂ) • b i = 0 :=
        hTf.symm.trans h0
      have hmul : Matrix.mulVec (Matrix.of fun i j ↦ φ i j z) (fun j ↦ ⟪b j, f z⟫_ℂ) = 0 := by
        ext i
        have hi := congrArg (fun x : K ↦ ⟪b i, x⟫_ℂ) hsum0
        rw [inner_orthonormalBasis_sum_smul b, inner_zero_right] at hi
        simpa [Matrix.mulVec, dotProduct] using hi
      have hvec0 : (fun j ↦ ⟪b j, f z⟫_ℂ) = 0 := by
        by_contra hne
        exact hdet
          ((Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of fun i j ↦ φ i j z)).mp ⟨_, hne, hmul⟩)
      rw [← b.sum_repr' (f z)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [congrFun hvec0 j]
    exact Lp.ext (hf_ae.trans (Lp.coeFn_zero K 2 volume).symm)
  let e : Lp K 2 (volume : Measure (UnitAddTorus d)) ≃L[ℂ]
      Lp K 2 (volume : Measure (UnitAddTorus d)) :=
    ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨⟨T, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · exact ContinuousLinearMap.ext fun f ↦ e.apply_symm_apply f
  · exact ContinuousLinearMap.ext fun f ↦ e.symm_apply_apply f

end FiniteDimCommutant

end PaperLib.UnitAddTorus

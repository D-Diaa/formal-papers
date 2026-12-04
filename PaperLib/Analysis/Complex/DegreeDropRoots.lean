/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Normed.Field.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic

/-!
# Polynomial Roots Across Degree Drops

This module develops analytic-algebraic root perturbation tools for complex polynomials across
degree drops under standard Lean axioms:

1. **Degree-bounded coefficient-sum polynomials** (`PaperLib.Polynomial.coeffSumPoly`) over an
   arbitrary semiring `K`, together with their coefficient, degree, mapping, and evaluation API.
2. **Degree-drop root perturbation lemma**
   (`PaperLib.Complex.exists_roots_norm_sub_lt_of_degreeDrop_of_eq_prod`,
   `PaperLib.Complex.exists_roots_norm_sub_lt_of_degreeDrop`, and
   `PaperLib.Complex.exists_roots_coeffSumPoly_norm_sub_lt`): when a nonzero polynomial `p` of
   degree `n` is approximated in coefficients up to degree `m ≥ n` by a nonzero polynomial `q` of
   exact degree `m`, `n` roots of `q` stay within `ε` of a fixed enumeration of the roots of `p`
   (counting multiplicity) while the remaining `m - n` roots satisfy `1 / ε < ‖β j‖`, accompanied by
   an explicit sharpness example showing that the top-coefficient nonvanishing hypothesis cannot be
   omitted.

## Main definitions

* `PaperLib.Polynomial.coeffSumPoly`: degree-bounded polynomial
  `∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k`.

## Main results

* `PaperLib.Polynomial.coeffSumPoly_def`, `PaperLib.Polynomial.coeff_coeffSumPoly_of_le`,
  `PaperLib.Polynomial.coeff_coeffSumPoly_of_lt`, `PaperLib.Polynomial.natDegree_coeffSumPoly_le`,
  `PaperLib.Polynomial.degree_coeffSumPoly_le`, `PaperLib.Polynomial.coeffSumPoly_ne_zero`,
  `PaperLib.Polynomial.natDegree_coeffSumPoly_eq`,
  `PaperLib.Polynomial.leadingCoeff_coeffSumPoly_eq`, `PaperLib.Polynomial.map_coeffSumPoly`,
  `PaperLib.Polynomial.eval_coeffSumPoly`, `PaperLib.Polynomial.coeffSumPoly_coeff_eq_self`.
* `PaperLib.Complex.exists_roots_norm_sub_lt_of_degreeDrop_of_eq_prod`: degree-drop root
  perturbation lemma for an arbitrary fixed root enumeration of `p`.
* `PaperLib.Complex.exists_roots_norm_sub_lt_of_degreeDrop`: existential polynomial form with a
  limiting root enumeration independent of `q`.
* `PaperLib.Complex.exists_roots_coeffSumPoly_norm_sub_lt`: coefficient-sequence form with a
  limiting root enumeration independent of `b`.

## References

* J. L. Coolidge, *"The Continuity of the Roots of an Algebraic Equation"*, *Ann. of Math.* **9**
  (1908), 116–118, DOI `10.2307/1967453`.
* F. Cucker and A. G. Corbalan, *"An Alternate Proof of the Continuity of the Roots of a
  Polynomial"*, *Amer. Math. Monthly* **96** (1989), 342–345, DOI `10.1080/00029890.1989.11972193`.
* M. Marden, *Geometry of Polynomials*, Mathematical Surveys and Monographs, Vol. 3, American
  Mathematical Society, 1949, DOI `10.1090/surv/003`.
-/

namespace PaperLib

public section

namespace Polynomial

open _root_.Polynomial

section CoeffSumPoly

variable {K : Type*} [Semiring K]

/-- The degree-bounded polynomial `∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k` built from a
coefficient sequence `a : ℕ → K`. -/
noncomputable def coeffSumPoly (d : ℕ) (a : ℕ → K) : K[X] :=
  ∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k

/-- Definitional expansion of `PaperLib.Polynomial.coeffSumPoly`. -/
theorem coeffSumPoly_def (d : ℕ) (a : ℕ → K) :
    coeffSumPoly d a = ∑ k ∈ Finset.range (d + 1), C (a k) * X ^ k := by
  unfold coeffSumPoly; rfl

/-- For `k ≤ d`, the `k`-th coefficient of `PaperLib.Polynomial.coeffSumPoly d a` is `a k`. -/
@[simp]
theorem coeff_coeffSumPoly_of_le (d : ℕ) (a : ℕ → K) {k : ℕ} (hk : k ≤ d) :
    (coeffSumPoly d a).coeff k = a k := by
  rw [coeffSumPoly_def, ← lcoeff_apply, map_sum, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    rw [lcoeff_apply, coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h.symm hjk
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

/-- For `d < k`, the `k`-th coefficient of `PaperLib.Polynomial.coeffSumPoly d a` is `0`. -/
@[simp]
theorem coeff_coeffSumPoly_of_lt (d : ℕ) (a : ℕ → K) {k : ℕ} (hk : d < k) :
    (coeffSumPoly d a).coeff k = 0 := by
  rw [coeffSumPoly_def, ← lcoeff_apply, map_sum]
  exact Finset.sum_eq_zero fun j hj ↦ by
    have hjd : j < d + 1 := Finset.mem_range.mp hj
    have hjk : j ≠ k := by omega
    rw [lcoeff_apply, coeff_C_mul_X_pow]
    split_ifs with h
    · exact absurd h.symm hjk
    · rfl

/-- The natural degree of `PaperLib.Polynomial.coeffSumPoly d a` is at most `d`. -/
@[simp]
theorem natDegree_coeffSumPoly_le (d : ℕ) (a : ℕ → K) : (coeffSumPoly d a).natDegree ≤ d :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_coeffSumPoly_of_lt d a hk

/-- The degree of `PaperLib.Polynomial.coeffSumPoly d a` is at most `d`. -/
theorem degree_coeffSumPoly_le (d : ℕ) (a : ℕ → K) : (coeffSumPoly d a).degree ≤ d :=
  degree_le_of_natDegree_le (natDegree_coeffSumPoly_le d a)

/-- When `a d ≠ 0`, `PaperLib.Polynomial.coeffSumPoly d a` is nonzero. -/
theorem coeffSumPoly_ne_zero {d : ℕ} {a : ℕ → K} (ha : a d ≠ 0) : coeffSumPoly d a ≠ 0 := by
  intro h
  have hc := congrArg (fun p : K[X] ↦ p.coeff d) h
  rw [coeff_coeffSumPoly_of_le d a le_rfl, coeff_zero] at hc
  exact ha hc

/-- When `a d ≠ 0`, `PaperLib.Polynomial.coeffSumPoly d a` has natural degree `d`. -/
theorem natDegree_coeffSumPoly_eq {d : ℕ} {a : ℕ → K} (ha : a d ≠ 0) :
    (coeffSumPoly d a).natDegree = d :=
  le_antisymm (natDegree_coeffSumPoly_le d a)
    (le_natDegree_of_ne_zero (by simpa [coeff_coeffSumPoly_of_le d a le_rfl] using ha))

/-- When `a d ≠ 0`, the leading coefficient of `PaperLib.Polynomial.coeffSumPoly d a` is
`a d`. -/
theorem leadingCoeff_coeffSumPoly_eq {d : ℕ} {a : ℕ → K} (ha : a d ≠ 0) :
    (coeffSumPoly d a).leadingCoeff = a d := by
  rw [leadingCoeff, natDegree_coeffSumPoly_eq ha, coeff_coeffSumPoly_of_le d a le_rfl]

/-- Mapping coefficients along a ring homomorphism commutes with
`PaperLib.Polynomial.coeffSumPoly`. -/
@[simp]
theorem map_coeffSumPoly {L : Type*} [Semiring L] (φ : K →+* L) (d : ℕ) (a : ℕ → K) :
    (coeffSumPoly d a).map φ = coeffSumPoly d (fun k ↦ φ (a k)) := by
  simp [coeffSumPoly_def, _root_.Polynomial.map_sum]

/-- Evaluation formula for `PaperLib.Polynomial.coeffSumPoly d a` over a commutative
semiring. -/
@[simp]
theorem eval_coeffSumPoly {R : Type*} [CommSemiring R] (d : ℕ) (a : ℕ → R) (x : R) :
    (coeffSumPoly d a).eval x = ∑ k ∈ Finset.range (d + 1), a k * x ^ k := by
  simp [coeffSumPoly_def, eval_finsetSum]

/-- Any polynomial of natural degree at most `d` equals `coeffSumPoly d` applied to its
coefficients. -/
theorem coeffSumPoly_coeff_eq_self {p : K[X]} {d : ℕ} (hp : p.natDegree ≤ d) :
    coeffSumPoly d p.coeff = p := by
  ext k
  by_cases hk : k ≤ d
  · rw [coeff_coeffSumPoly_of_le d p.coeff hk]
  · rw [coeff_coeffSumPoly_of_lt d p.coeff (lt_of_not_ge hk),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp (lt_of_not_ge hk))]

end CoeffSumPoly

end Polynomial

namespace Complex

open Filter Metric Topology
open _root_.Polynomial PaperLib.Polynomial

section DegreeDropRoots

/-- Extract a parallel `Fin n`-indexed enumeration from
`Multiset.Rel r (Finset.univ.val.map a) t`. -/
private theorem exists_fin_of_rel_map_univ {α β : Type*} {r : α → β → Prop} {n : ℕ}
    {a : Fin n → α} {t : Multiset β} (h : Multiset.Rel r (Finset.univ.val.map a) t) :
    ∃ b : Fin n → β, t = Finset.univ.val.map b ∧ ∀ i, r (a i) (b i) := by
  induction n generalizing t with
  | zero =>
    have h0 : Finset.univ.val.map a = 0 := by simp
    rw [h0, Multiset.rel_zero_left] at h; subst h
    exact ⟨Fin.elim0, by simp, fun i ↦ i.elim0⟩
  | succ n ih =>
    have huniv : Finset.univ.val.map a = a 0 ::ₘ Finset.univ.val.map (a ∘ Fin.succ) := by
      rw [Fin.univ_succ]; simp [Function.comp_def]
    rw [huniv, Multiset.rel_cons_left] at h
    obtain ⟨y, t', hy, ht', rfl⟩ := h
    obtain ⟨b', rfl, hb'⟩ := ih ht'
    refine ⟨Fin.cons y b', ?_, fun i ↦ Fin.cases hy hb' i⟩
    rw [Fin.univ_succ]; simp [Function.comp_def]

/-- A monic complex polynomial of natural degree `n` factors as a product of `n` linear factors.
-/
private theorem exists_prod_X_sub_C_of_monic {n : ℕ} {p : ℂ[X]} (hp : p.Monic)
    (hp_deg : p.natDegree = n) :
    ∃ α : Fin n → ℂ, p = ∏ i : Fin n, (X - C (α i)) := by
  have hcard : p.roots.card = n := by
    rw [← hp_deg]; exact splits_iff_card_roots.mp (IsAlgClosed.splits p)
  have hsplit : p = (p.roots.map fun z ↦ X - C z).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp (hcard.trans hp_deg.symm)).symm
  set l := p.roots.toList
  have hl : l.length = n := by simpa [l] using hcard
  let α : Fin n → ℂ := fun i ↦ l[i.1]'(by omega)
  have hroots : p.roots = Finset.univ.val.map α := by
    rw [← Multiset.coe_toList p.roots]
    change (l : Multiset ℂ) = Finset.univ.val.map α
    rw [Fin.univ_val_map]; congr 1
    exact List.ext_getElem (by simp [hl]) fun k hk _ ↦ by simp [α]
  refine ⟨α, ?_⟩
  rw [hsplit, hroots, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

/-- A nonzero complex polynomial of natural degree `n` factors as its leading coefficient times a
product of `n` linear factors. -/
private theorem exists_prod_X_sub_C_of_natDegree_eq {n : ℕ} {p : ℂ[X]} (hp_ne : p ≠ 0)
    (hp_deg : p.natDegree = n) :
    ∃ α : Fin n → ℂ, p = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i)) := by
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
  have hm : (C p.leadingCoeff⁻¹ * p).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
  have hm_deg : (C p.leadingCoeff⁻¹ * p).natDegree = n := by
    rw [natDegree_C_mul (inv_ne_zero hlc), hp_deg]
  obtain ⟨α, hα⟩ := exists_prod_X_sub_C_of_monic hm hm_deg
  have h' := congrArg (C p.leadingCoeff * ·) hα
  exact ⟨α, by simpa only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, mul_inv_cancel₀ hlc,
    C_1, one_mul] using h'⟩

/-- Any nonzero polynomial `p` of natural degree `n` translated by `τ` and reflected at `m ≥ n`
factors explicitly into linear factors in reciprocal coordinates with `m - n` roots at `0`. -/
private theorem reflect_taylor_eq_C_mul_prod {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]}
    (hp_deg : p.natDegree = n) {τ : ℂ} (hτ : p.eval τ ≠ 0)
    {α : Fin n → ℂ} (hp_fac : p = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i))) :
    let u₀ : Fin m → ℂ := fun j ↦ if hj : j.1 < n then (α ⟨j.1, hj⟩ - τ)⁻¹ else 0
    (p.taylor τ).reflect m = C (p.eval τ) * ∏ j : Fin m, (X - C (u₀ j)) := by
  intro u₀
  have hατ : ∀ i : Fin n, α i - τ ≠ 0 := fun i h0 ↦ hτ <| by
    rw [hp_fac, eval_mul, eval_C, eval_prod]
    exact mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sub_eq_zero.mp h0]))
  have htaylor : p.taylor τ = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i - τ)) := by
    conv_lhs => rw [hp_fac]
    rw [taylor_mul, taylor_C, taylor_apply, prod_comp]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp only [sub_comp, X_comp, C_comp, map_sub]; ring
  have htdeg : (p.taylor τ).natDegree = n := by rw [natDegree_taylor, hp_deg]
  have href : (p.taylor τ).reflect m = (p.taylor τ).reverse * X ^ (m - n) := by
    have hm : m = n + (m - n) := by omega
    conv_lhs => rw [hm, ← mul_one (p.taylor τ), reflect_mul _ _ htdeg.le (by simp)]
    rw [reverse, htdeg, reflect_one]
  have hrev : (p.taylor τ).reverse =
      C (p.eval τ) * ∏ i : Fin n, (X - C (α i - τ)⁻¹) := by
    rw [htaylor, reverse_C_mul_prod_X_sub_C Finset.univ (fun i ↦ α i - τ) p.leadingCoeff
      fun i _ ↦ hατ i]
    congr 2
    conv_rhs => rw [hp_fac, eval_mul, eval_C, eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by simp [neg_sub]
  have hprod_split :
      (∏ j : Fin m, (X - C (u₀ j))) =
        (∏ i : Fin n, (X - C (α i - τ)⁻¹)) * X ^ (m - n) := by
    have hm : m = n + (m - n) := by omega
    let e : Fin n ⊕ Fin (m - n) ≃ Fin m := finSumFinEquiv.trans (finCongr hm.symm)
    rw [← Equiv.prod_comp e (fun j ↦ X - C (u₀ j)), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (e (Sum.inl i)).1 < n := by simp [e]
      have hidx : (⟨(e (Sum.inl i)).1, hi⟩ : Fin n) = i := Fin.ext (by simp [e])
      simp [u₀, hi, hidx]
    · have hconst : (∏ j : Fin (m - n), (X - C (u₀ (e (Sum.inr j))))) =
          ∏ _ : Fin (m - n), (X : ℂ[X]) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hj : ¬ (e (Sum.inr j)).1 < n := by simp [e]
        simp [u₀, hj]
      rw [hconst, Finset.prod_const, Finset.card_fin]
  rw [href, hrev, hprod_split, mul_assoc]

/-- **Degree-drop root perturbation lemma (fixed-enumeration polynomial form)**:
given a nonzero polynomial `p` of degree `n` together with an arbitrary fixed root enumeration
`α : Fin n → ℂ` satisfying `p = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i))`, if a nonzero
polynomial `q` of exact degree `m ≥ n` is sufficiently close to `p` in coefficients up to degree
`m`, then `n` roots of `q` stay within `ε` of `α` (counting multiplicity) while the remaining
`m - n` roots satisfy `1 / ε < ‖β j‖`. -/
theorem exists_roots_norm_sub_lt_of_degreeDrop_of_eq_prod {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]}
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n) {α : Fin n → ℂ}
    (hp_fac : p = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i))) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : ℂ[X], q ≠ 0 → q.natDegree = m →
      (∀ k ≤ m, ‖q.coeff k - p.coeff k‖ < δ) →
      ∃ β : Fin m → ℂ,
        q = C q.leadingCoeff * ∏ j : Fin m, (X - C (β j)) ∧
        (∀ i : Fin n, ‖β (Fin.castLE hnm i) - α i‖ < ε) ∧
        (∀ j : Fin m, n ≤ j.val → 1 / ε < ‖β j‖) := by
  by_cases hm0 : m = 0
  · subst hm0; obtain rfl : n = 0 := Nat.eq_zero_of_le_zero hnm
    refine ⟨1, one_pos, fun q _ hq_deg _ ↦ ⟨Fin.elim0, ?_, fun i ↦ i.elim0, fun j ↦ j.elim0⟩⟩
    conv_lhs => rw [eq_C_of_natDegree_eq_zero hq_deg]
    rw [leadingCoeff, hq_deg]; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨τ, hτ⟩ := not_forall.mp fun h ↦
    hp_ne (_root_.Polynomial.funext fun x ↦ by simpa using h x)
  let u₀ : Fin m → ℂ := fun j ↦ if hj : j.1 < n then (α ⟨j.1, hj⟩ - τ)⁻¹ else 0
  let P : ℂ[X] := (p.taylor τ).reflect m
  have hP_eq := reflect_taylor_eq_C_mul_prod hnm hp_deg hτ hp_fac
  change P = C (p.eval τ) * ∏ j : Fin m, (X - C (u₀ j)) at hP_eq
  have hP₁_eq : C (p.eval τ)⁻¹ * P = ∏ j : Fin m, (X - C (u₀ j)) := by
    rw [hP_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hτ, C_1, one_mul]
  have hP_monic : (C (p.eval τ)⁻¹ * P).Monic :=
    hP₁_eq ▸ monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (u₀ j)
  have hP_deg : (C (p.eval τ)⁻¹ * P).natDegree = m := by
    rw [hP₁_eq, natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (u₀ j)]; simp
  have hP_roots : (C (p.eval τ)⁻¹ * P).roots = Finset.univ.val.map u₀ := by
    rw [hP₁_eq, roots_prod_X_sub_C_map]
  have hη_branch : ∀ j : Fin m, ∃ ηj > 0, ∀ w : ℂ, w ≠ 0 → ‖u₀ j - w‖ < ηj →
      (∀ hj : j.1 < n, ‖(w⁻¹ + τ) - α ⟨j.1, hj⟩‖ < ε) ∧
      (n ≤ j.1 → 1 / ε < ‖w⁻¹ + τ‖) := by
    intro j
    by_cases hj : j.1 < n
    · have hu_ne : u₀ j ≠ 0 := by
        simp only [u₀, hj, ↓reduceDIte, ne_eq, inv_eq_zero]
        intro h0; apply hτ; rw [hp_fac, eval_mul, eval_C, eval_prod]
        exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
          (Finset.mem_univ (⟨j.1, hj⟩ : Fin n)) (by simp [sub_eq_zero.mp h0]))
      have hcont : ContinuousAt (fun w : ℂ ↦ ‖(w⁻¹ + τ) - α ⟨j.1, hj⟩‖) (u₀ j) :=
        (((continuousAt_id.inv₀ hu_ne).add continuousAt_const).sub continuousAt_const).norm
      obtain ⟨ηj, hηj, hball⟩ := Metric.eventually_nhds_iff.mp
        (hcont.eventually_lt continuousAt_const (by simpa [u₀, hj] using hε))
      refine ⟨ηj, hηj, fun w _ hw ↦ ⟨fun _ ↦ ?_, fun hle ↦ absurd hj (not_lt.mpr hle)⟩⟩
      simpa [dist_eq_norm, norm_sub_rev] using
        hball (by simpa [dist_eq_norm, norm_sub_rev] using hw)
    · have hpos : 0 < 1 / ε + ‖τ‖ :=
        add_pos_of_pos_of_nonneg (one_div_pos.mpr hε) (norm_nonneg τ)
      refine ⟨(1 / ε + ‖τ‖)⁻¹, inv_pos.mpr hpos,
        fun w hw0 hw ↦ ⟨fun hj' ↦ absurd hj' hj, fun _ ↦ ?_⟩⟩
      have hw_norm : ‖w‖ < (1 / ε + ‖τ‖)⁻¹ := by simpa [u₀, hj] using hw
      have hw_inv : 1 / ε + ‖τ‖ < ‖w‖⁻¹ := (lt_inv_comm₀ (norm_pos_iff.mpr hw0) hpos).mp hw_norm
      have htri : ‖w⁻¹‖ - ‖τ‖ ≤ ‖w⁻¹ + τ‖ := by
        have h := norm_sub_le (w⁻¹ + τ) τ; simp only [add_sub_cancel_right] at h; linarith
      rw [norm_inv] at htri; linarith
  choose ηf hηf_pos hηf_prop using hη_branch
  let η : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ ηf
  have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hηf_pos j
  obtain ⟨δ₁, hδ₁_pos, hδ₁_monic⟩ :=
    hP_monic.exists_rel_roots_norm_sub_lt (f := C (p.eval τ)⁻¹ * P) hη_pos
  let liftPoly : (Fin (m + 1) → ℂ) → ℂ[X] := fun c ↦
    coeffSumPoly m fun k ↦ if hk : k ≤ m then c ⟨k, Nat.lt_succ_of_le hk⟩ else 0
  let reflPoly : (Fin (m + 1) → ℂ) → ℂ[X] := fun c ↦ ((liftPoly c).taylor τ).reflect m
  let c₀ : Fin (m + 1) → ℂ := fun k ↦ p.coeff k.1
  have h_lift_eq : ∀ {r : ℂ[X]}, r.natDegree ≤ m → liftPoly (fun k ↦ r.coeff k.1) = r := by
    intro r hr; ext k
    by_cases hk : k ≤ m
    · simp [liftPoly, hk]
    · simp only [liftPoly, coeff_coeffSumPoly_of_lt m _ (lt_of_not_ge hk)]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have h_refl_p : reflPoly c₀ = P := by
    dsimp only [reflPoly]; rw [h_lift_eq (hp_deg ▸ hnm)]
  have h_refl_cont : ∀ k : ℕ, Continuous fun c : Fin (m + 1) → ℂ ↦ (reflPoly c).coeff k := by
    intro k
    simp only [reflPoly, coeff_reflect, taylor_coeff]
    have hcoeff_cont :
        ∀ j : ℕ, Continuous fun c : Fin (m + 1) → ℂ ↦ (liftPoly c).coeff j := fun j ↦
      if hj : j ≤ m then by
        simp only [liftPoly, coeff_coeffSumPoly_of_le m _ hj, hj, ↓reduceDIte]
        exact continuous_apply (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (m + 1))
      else by simp [liftPoly, coeff_coeffSumPoly_of_lt m _ (lt_of_not_ge hj), continuous_const]
    have hsum_eq : ∀ c : Fin (m + 1) → ℂ,
        (hasseDeriv (revAt m k) (liftPoly c)).eval τ =
          ∑ i ∈ Finset.range (m + 1),
            ((i + revAt m k).choose (revAt m k) : ℂ) *
              (liftPoly c).coeff (i + revAt m k) * τ ^ i := fun c ↦ by
      rw [eval_eq_sum_range' (n := m + 1)]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [hasseDeriv_coeff]
      · exact (natDegree_hasseDeriv_le _ _).trans_lt (Nat.lt_succ_of_le
          ((Nat.sub_le _ _).trans (natDegree_coeffSumPoly_le m _)))
    simp_rw [hsum_eq]
    exact continuous_finsetSum _ fun i _ ↦
      (continuous_const.mul (hcoeff_cont (i + revAt m k))).mul continuous_const
  have h_top_c₀ : (reflPoly c₀).coeff m = p.eval τ := by rw [h_refl_p]; simp [P]
  have h_all_close : ∀ᶠ c in 𝓝 c₀,
      (reflPoly c).coeff m ≠ 0 ∧
        ∀ i : Fin m, ‖((reflPoly c).coeff m)⁻¹ * (reflPoly c).coeff i.1 -
          (C (p.eval τ)⁻¹ * P).coeff i.1‖ < δ₁ := by
    refine ((h_refl_cont m).continuousAt.eventually_ne (by rw [h_top_c₀]; exact hτ)).and
      (eventually_all.mpr fun i ↦ ?_)
    have hcont_i : ContinuousAt
        (fun c : Fin (m + 1) → ℂ ↦ ((reflPoly c).coeff m)⁻¹ * (reflPoly c).coeff i.1) c₀ :=
      ((h_refl_cont m).continuousAt.inv₀ (by rw [h_top_c₀]; exact hτ)).mul
        (h_refl_cont i.1).continuousAt
    have hball : ∀ᶠ z in 𝓝 (((reflPoly c₀).coeff m)⁻¹ * (reflPoly c₀).coeff i.1),
        ‖z - (C (p.eval τ)⁻¹ * P).coeff i.1‖ < δ₁ :=
      Metric.eventually_nhds_iff.mpr ⟨δ₁, hδ₁_pos, fun z hz ↦ by
        rw [h_top_c₀, h_refl_p] at hz; simpa [dist_eq_norm, coeff_C_mul] using hz⟩
    exact hcont_i.tendsto.eventually hball
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp h_all_close
  refine ⟨δ, hδ_pos, fun q hq_ne hq_deg hq_close ↦ ?_⟩
  let c : Fin (m + 1) → ℂ := fun k ↦ q.coeff k.1
  have hdist : dist c c₀ < δ := (dist_pi_lt_iff hδ_pos).mpr fun k ↦ by
    simpa [dist_eq_norm, c, c₀] using hq_close k.1 (Nat.lt_succ_iff.mp k.2)
  obtain ⟨hqτ_ne, hq_coeffs⟩ := hδ_ball hdist
  let Q : ℂ[X] := (q.taylor τ).reflect m
  have h_refl_q : reflPoly c = Q := by dsimp only [reflPoly]; rw [h_lift_eq hq_deg.le]
  rw [h_refl_q] at hqτ_ne hq_coeffs
  have hqt_deg : (q.taylor τ).natDegree = m := by rw [natDegree_taylor, hq_deg]
  have hQ_coeff_m : Q.coeff m = q.eval τ := by simp [Q]
  have hQ_deg : Q.natDegree = m :=
    le_antisymm (natDegree_reflect_le_of_natDegree_le hqt_deg.le) (le_natDegree_of_ne_zero hqτ_ne)
  have hQ_lc : Q.leadingCoeff = Q.coeff m := by rw [leadingCoeff, hQ_deg]
  let Q₁ : ℂ[X] := C (Q.coeff m)⁻¹ * Q
  have hQ₁_monic : Q₁.Monic := by
    dsimp only [Q₁]; rw [← hQ_lc]
    exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (hQ_lc ▸ hqτ_ne))
  have hQ₁_deg : Q₁.natDegree = (C (p.eval τ)⁻¹ * P).natDegree := by
    dsimp only [Q₁]; rw [hP_deg, natDegree_C_mul (inv_ne_zero hqτ_ne), hQ_deg]
  have hrel : (C (p.eval τ)⁻¹ * P).roots.Rel (fun z w ↦ ‖z - w‖ < η) Q₁.roots :=
    hδ₁_monic Q₁ hQ₁_monic hQ₁_deg fun i hi ↦ by
      rw [hP_deg] at hi; simpa [Q₁, coeff_C_mul] using hq_coeffs ⟨i, hi⟩
  rw [hP_roots] at hrel
  obtain ⟨w, hw_roots, hw_dist⟩ := exists_fin_of_rel_map_univ hrel
  have hQ₁_fac : Q₁ = ∏ j : Fin m, (X - C (w j)) := by
    have hcard : Q₁.roots.card = Q₁.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits Q₁)
    have hsplit : Q₁ = (Q₁.roots.map fun z ↦ X - C z).prod :=
      (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQ₁_monic hcard).symm
    rw [hsplit, hw_roots, Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hQ_fac : Q = C (q.eval τ) * ∏ j : Fin m, (X - C (w j)) := by
    rw [← hQ₁_fac]; simp [Q₁, hQ_coeff_m, ← mul_assoc, ← C_mul, hQ_coeff_m ▸ hqτ_ne]
  have hQ_coeff0 : Q.coeff 0 = q.leadingCoeff := by
    simp only [Q, coeff_reflect, revAt_zero]
    rw [← hqt_deg, ← leadingCoeff, leadingCoeff_taylor]
  have hw_ne : ∀ j : Fin m, w j ≠ 0 := fun j hj0 ↦ leadingCoeff_ne_zero.mpr hq_ne <| by
    rw [← hQ_coeff0, coeff_zero_eq_eval_zero, hQ_fac, eval_mul, eval_C, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj0]))
  have hQ_rev : Q.reverse = q.taylor τ := by rw [reverse, hQ_deg]; exact reflect_reflect
  have htaylor_q : q.taylor τ = C (q.eval τ * ∏ j : Fin m, -w j) *
      ∏ j : Fin m, (X - C (w j)⁻¹) := by
    rw [← hQ_rev, hQ_fac]
    exact reverse_C_mul_prod_X_sub_C Finset.univ w (q.eval τ) fun j _ ↦ hw_ne j
  have hq_c : q.eval τ * ∏ j : Fin m, -w j = q.leadingCoeff := by
    have hev0 : Q.eval 0 = q.eval τ * ∏ j : Fin m, -w j := by rw [hQ_fac]; simp [eval_prod]
    rw [← coeff_zero_eq_eval_zero, hQ_coeff0] at hev0; exact hev0.symm
  let β : Fin m → ℂ := fun j ↦ (w j)⁻¹ + τ
  have hq_fac : q = C q.leadingCoeff * ∏ j : Fin m, (X - C (β j)) := by
    have hcomp : (q.taylor τ).comp (X - C τ) = q := by
      rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
    conv_lhs => rw [← hcomp, htaylor_q, hq_c, mul_comp, C_comp, prod_comp]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [sub_comp, X_comp, C_comp, β, map_add]; ring
  refine ⟨β, hq_fac, fun i ↦ ?_, fun j hj ↦ ?_⟩
  · have hbound : ‖u₀ (Fin.castLE hnm i) - w (Fin.castLE hnm i)‖ < ηf (Fin.castLE hnm i) :=
      (hw_dist (Fin.castLE hnm i)).trans_le
        (Finset.inf'_le ηf (Finset.mem_univ (Fin.castLE hnm i)))
    exact (hηf_prop (Fin.castLE hnm i) (w (Fin.castLE hnm i)) (hw_ne _) hbound).1 i.isLt
  · have hbound : ‖u₀ j - w j‖ < ηf j :=
      (hw_dist j).trans_le (Finset.inf'_le ηf (Finset.mem_univ j))
    exact (hηf_prop j (w j) (hw_ne j) hbound).2 hj

/-- **Degree-drop root perturbation lemma (polynomial form)**:
if a nonzero polynomial `p` of degree `n` is approximated in coefficients up to degree `m ≥ n` by a
polynomial `q` of exact degree `m`, then there exist a root enumeration `α` of `p` (independent of
`q`) and `δ > 0` such that whenever `‖q.coeff k - p.coeff k‖ < δ` for all `k ≤ m`, `n` roots of
`q` stay within `ε` of `α` (counting multiplicity) while the remaining `m - n` roots satisfy
`1 / ε < ‖β j‖`. -/
theorem exists_roots_norm_sub_lt_of_degreeDrop {n m : ℕ} (hnm : n ≤ m) {p : ℂ[X]}
    (hp_ne : p ≠ 0) (hp_deg : p.natDegree = n) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Fin n → ℂ,
      p = C p.leadingCoeff * ∏ i : Fin n, (X - C (α i)) ∧
      ∃ δ > 0, ∀ q : ℂ[X], q ≠ 0 → q.natDegree = m →
        (∀ k ≤ m, ‖q.coeff k - p.coeff k‖ < δ) →
        ∃ β : Fin m → ℂ,
          q = C q.leadingCoeff * ∏ j : Fin m, (X - C (β j)) ∧
          (∀ i : Fin n, ‖β (Fin.castLE hnm i) - α i‖ < ε) ∧
          (∀ j : Fin m, n ≤ j.val → 1 / ε < ‖β j‖) := by
  obtain ⟨α, hp_fac⟩ := exists_prod_X_sub_C_of_natDegree_eq hp_ne hp_deg
  exact ⟨α, hp_fac, exists_roots_norm_sub_lt_of_degreeDrop_of_eq_prod hnm hp_ne hp_deg hp_fac hε⟩

/-- **Degree-drop root perturbation lemma (coefficient-sequence form)**:
for `coeffSumPoly n a` (`a n ≠ 0`), there exist a root enumeration `α` of `coeffSumPoly n a`
(independent of `b`) and `δ > 0` such that for any nearby `coeffSumPoly m b` (`m ≥ n`, `b m ≠ 0`)
with `‖b k - a k‖ < δ` for `k ≤ n` and `‖b k‖ < δ` for `n < k ≤ m`, `n` roots of
`coeffSumPoly m b` stay within `ε` of `α` and the remaining `m - n` roots satisfy
`1 / ε < ‖β j‖`. -/
theorem exists_roots_coeffSumPoly_norm_sub_lt {n m : ℕ} (hnm : n ≤ m) {a : ℕ → ℂ}
    (ha : a n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : Fin n → ℂ,
      coeffSumPoly n a = C (a n) * ∏ i : Fin n, (X - C (α i)) ∧
      ∃ δ > 0, ∀ b : ℕ → ℂ, b m ≠ 0 →
        (∀ k ≤ n, ‖b k - a k‖ < δ) →
        (∀ k, n < k → k ≤ m → ‖b k‖ < δ) →
        ∃ β : Fin m → ℂ,
          coeffSumPoly m b = C (b m) * ∏ j : Fin m, (X - C (β j)) ∧
          (∀ i : Fin n, ‖β (Fin.castLE hnm i) - α i‖ < ε) ∧
          (∀ j : Fin m, n ≤ j.val → 1 / ε < ‖β j‖) := by
  let p := coeffSumPoly n a
  obtain ⟨α, hp_fac, δ, hδ, hmain⟩ := exists_roots_norm_sub_lt_of_degreeDrop hnm
    (coeffSumPoly_ne_zero ha) (natDegree_coeffSumPoly_eq ha) hε
  rw [leadingCoeff_coeffSumPoly_eq ha] at hp_fac
  refine ⟨α, hp_fac, δ, hδ, fun b hb_ne hclose_lo hclose_hi ↦ ?_⟩
  let q := coeffSumPoly m b
  have hq_close : ∀ k ≤ m, ‖q.coeff k - p.coeff k‖ < δ := fun k hk ↦ by
    rw [coeff_coeffSumPoly_of_le m b hk]
    by_cases hkn : k ≤ n
    · rw [coeff_coeffSumPoly_of_le n a hkn]; exact hclose_lo k hkn
    · have hnk : n < k := lt_of_not_ge hkn
      rw [coeff_coeffSumPoly_of_lt n a hnk, sub_zero]; exact hclose_hi k hnk hk
  obtain ⟨β, hq_fac, hαβ, hβ_big⟩ :=
    hmain q (coeffSumPoly_ne_zero hb_ne) (natDegree_coeffSumPoly_eq hb_ne) hq_close
  rw [leadingCoeff_coeffSumPoly_eq hb_ne] at hq_fac
  exact ⟨β, hq_fac, hαβ, hβ_big⟩

/- **Sharpness of the `b m ≠ 0` hypothesis**: when `b m = 0` is allowed (`n = 1`, `m = 2`,
`a = ![1, 1]`), for every `δ > 0` the truncated sequence `b k = a k` (`k ≤ 1`), `b 2 = 0`
satisfies all coefficient bounds `‖b k - a k‖ < δ` and `‖b 2‖ < δ`, yet `coeffSumPoly 2 b = X + 1`
has strictly fewer than `2` roots and admits no degree-`2` linear factorization. -/
example :
    let a : ℕ → ℂ := fun k ↦ if k ≤ 1 then 1 else 0
    let b : ℕ → ℂ := fun k ↦ if k ≤ 1 then 1 else 0
    a 1 ≠ 0 ∧ coeffSumPoly 1 a = X + 1 ∧ coeffSumPoly 2 b = X + 1 ∧
      (∀ δ > 0, (∀ k ≤ 1, ‖b k - a k‖ < δ) ∧ (∀ k, 1 < k → k ≤ 2 → ‖b k‖ < δ)) ∧
      (coeffSumPoly 2 b).roots.card < 2 ∧
      ¬ ∃ β : Fin 2 → ℂ,
        coeffSumPoly 2 b = C (coeffSumPoly 2 b).leadingCoeff * ∏ j : Fin 2, (X - C (β j)) := by
  dsimp only
  let a : ℕ → ℂ := fun k ↦ if k ≤ 1 then 1 else 0
  have ha1 : a 1 ≠ 0 := by simp [a]
  have hp : coeffSumPoly 1 a = X + 1 := by
    rw [coeffSumPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [a, add_comm]
  have hq : coeffSumPoly 2 a = X + 1 := by
    rw [coeffSumPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [a, add_comm]
  have hbounds : ∀ δ > 0, (∀ k ≤ 1, ‖a k - a k‖ < δ) ∧ (∀ k, 1 < k → k ≤ 2 → ‖a k‖ < δ) :=
    fun δ hδ ↦ ⟨fun k _ ↦ by simpa using hδ, fun k hk1 _ ↦ by
      have hnot : ¬ k ≤ 1 := by omega
      simpa [a, hnot] using hδ⟩
  have hcard : (coeffSumPoly 2 a).roots.card < 2 := by
    rw [hq]
    have hle : (X + 1 : ℂ[X]).roots.card ≤ (X + 1 : ℂ[X]).natDegree :=
      _root_.Polynomial.card_roots' _
    have hdeg : (X + 1 : ℂ[X]).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    omega
  have hnofac : ¬ ∃ β : Fin 2 → ℂ,
      coeffSumPoly 2 a = C (coeffSumPoly 2 a).leadingCoeff * ∏ j : Fin 2, (X - C (β j)) := by
    rintro ⟨β, hβ⟩; rw [hq] at hβ
    have hlc : (X + 1 : ℂ[X]).leadingCoeff = 1 := by rw [← C_1, leadingCoeff_X_add_C]
    rw [hlc, C_1, one_mul] at hβ
    have hdeg := congrArg _root_.Polynomial.natDegree hβ
    rw [← C_1, natDegree_X_add_C,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (β j)] at hdeg
    simp at hdeg
  exact ⟨ha1, hp, hq, hbounds, hcard, hnofac⟩

end DegreeDropRoots

end Complex

end

end PaperLib

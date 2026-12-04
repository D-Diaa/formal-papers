/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Polynomial.ExpPolynomial.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.MixedMultiple.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.SpecialFunctions.Exp.ExponentialPolynomial

/-!
# Mixed-Type Multiple Orthogonal Polynomials: Exponential Weight Perfectness

Proves zero multiplicity bounds for real polynomial-exponentials, mixed-perfectness of exponential
weight systems $w_{1,i}(x) = e^{\gamma_{1,i} x}$ and $w_{2,j}(x) = e^{\gamma_{2,j} x}$ against
finite compactly supported Borel measures with infinite support, Lebesgue-on-$[a,b]$
specialization, and concrete non-vacuity and sharpness witnesses.

## Main declarations

* `Polynomial.MixedMultiple.sum_zeroMultiplicity_polyExp_le`: Pólya–Szegő-type total zero
  multiplicity bound for $\sum_{i \in s} p_i(x) e^{\gamma_i x}$.
* `Polynomial.MixedMultiple.hasFiniteMixedMoments_of_compact_support`,
  `Polynomial.MixedMultiple.hasFiniteMixedMoments_exp_weights`: finiteness of mixed moments for
  continuous and exponential weights on finite compactly supported measures.
* `Polynomial.MixedMultiple.isMixedPerfect_exp_weights`,
  `Polynomial.MixedMultiple.hasFiniteMixedMoments_volume_Icc_exp_weights`,
  `Polynomial.MixedMultiple.isMixedPerfect_volume_Icc_exp_weights`: mixed-perfectness of
  exponential weight systems (Nikishin's MT-system criterion).
* `Polynomial.MixedMultiple.isMixedPerfect_volume_Icc_exp_weights_three_two`,
  `Polynomial.MixedMultiple.not_isMixedPerfect_zero_measure`,
  `Polynomial.MixedMultiple.not_isMixedPerfect_dirac`: concrete $p_1 = 3, p_2 = 2$ non-vacuity and
  infinite-support sharpness witnesses.
-/

public section

open Finset MeasureTheory Set

namespace Polynomial.MixedMultiple

/-! ### Zero multiplicity bounds for polynomial-exponentials and exponential perfectness -/

section ExponentialWeights

private lemma contDiff_eval_poly (q : ℝ[X]) : ContDiff ℝ ⊤ (fun x : ℝ ↦ q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a => simpa using contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_eval_poly (q : ℝ[X]) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ q.eval t) x = (derivative^[k] q).eval x := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', show (deriv fun t : ℝ ↦ q.eval t) =
      fun t ↦ q.derivative.eval t from _root_.funext fun t ↦ (q.hasDerivAt t).deriv, ih]
    exact congrArg (eval x) (Function.iterate_succ_apply
      (⇑(derivative : ℝ[X] →ₗ[ℝ] ℝ[X])) k q).symm

private lemma contDiff_sum_eval_mul_exp {ι : Type*} (s : Finset ι)
    (γ : ι → ℝ) (p : ι → ℝ[X]) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ ∑ i ∈ s, (p i).eval x * Real.exp (γ i * x)) :=
  ContDiff.sum fun i _ ↦
    (contDiff_eval_poly (p i)).mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

private lemma exists_finset_zeroMultiplicity_deriv_any {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {S : Finset ℝ} {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ PaperLib.Real.HasZeroMultiplicityAt f x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
      (∀ y ∈ S', 1 ≤ m' y ∧ PaperLib.Real.HasZeroMultiplicityAt (deriv f) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  by_cases hS : S.Nonempty
  · exact PaperLib.Real.exists_finset_zeroMultiplicity_deriv_of_contDiff hf hS hm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    exact ⟨∅, fun _ ↦ 0, fun y hy ↦ (Finset.notMem_empty y hy).elim, by simp⟩

/-- **Zero multiplicity bound for real polynomial-exponentials**: if `s` is a nonempty finite set,
`γ` is injective on `s`, and `p i ≠ 0` for all `i ∈ s`, then the sum of zero multiplicities of
$F(x) = \sum_{i \in s} p_i(x) e^{\gamma_i x}$ over any finite set `S` is strictly less than
$\sum_{i \in s} (\deg p_i + 1)$. -/
theorem sum_zeroMultiplicity_polyExp_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {γ : ι → ℝ} (hγ : Set.InjOn γ s) {p : ι → ℝ[X]} (hp : ∀ i ∈ s, p i ≠ 0)
    {S : Finset ℝ} {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧
      PaperLib.Real.HasZeroMultiplicityAt
        (fun x ↦ ∑ i ∈ s, (p i).eval x * Real.exp (γ i * x)) x (m x)) :
    ∑ x ∈ S, m x < ∑ i ∈ s, ((p i).natDegree + 1) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing γ p S m with
  | singleton a =>
    have hpa : p a ≠ 0 := hp a (Finset.mem_singleton_self a)
    have hmul : ∀ x ∈ S, m x ≤ (p a).roots.count x := fun x hx ↦ by
      have hm1 : 1 ≤ m x := (hm x hx).1
      have hmz' : PaperLib.Real.HasZeroMultiplicityAt
          (fun t ↦ Real.exp (γ a * t) * (p a).eval t) x (m x) := by
        simpa [mul_comm] using (hm x hx).2
      have hpoly := (PaperLib.Real.hasZeroMultiplicityAt_exp_mul_iff
        (contDiff_eval_poly (p a)) (γ a) x (m x)).mp hmz'
      have hroot : m x - 1 < (p a).rootMultiplicity x :=
        lt_rootMultiplicity_of_isRoot_iterate_derivative hpa fun j hj ↦ by
          simpa [IsRoot, iteratedDeriv_eval_poly] using hpoly j (by omega)
      rw [count_roots]; omega
    have hsub : S ⊆ (p a).roots.toFinset := fun x hx ↦ by
      have hle := (hm x hx).1.trans (hmul x hx)
      rw [Multiset.mem_toFinset, ← Multiset.count_pos]; omega
    have hcard_sum : ∑ x ∈ (p a).roots.toFinset, (p a).roots.count x =
        Multiset.card (p a).roots := by
      have h := congrArg Multiset.card (Multiset.toFinset_sum_count_nsmul_eq (p a).roots)
      simpa [Multiset.card_nsmul] using h
    calc ∑ x ∈ S, m x ≤ ∑ x ∈ S, (p a).roots.count x := Finset.sum_le_sum hmul
      _ ≤ ∑ x ∈ (p a).roots.toFinset, (p a).roots.count x := Finset.sum_le_sum_of_subset hsub
      _ = Multiset.card (p a).roots := hcard_sum
      _ ≤ (p a).natDegree := card_roots' (p a)
      _ < ∑ i ∈ {a}, ((p i).natDegree + 1) := by simp
  | cons a t hat ht ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at hp
    have hγ' : Set.InjOn γ t := hγ.mono (by simp)
    let δ : ι → ℝ := fun i ↦ γ i - γ a
    let D : ℝ → ℝ[X] → ℝ[X] := fun d r ↦ derivative r + C d * r
    let N : ℕ := (p a).natDegree + 1
    let F : ℕ → ℝ → ℝ := fun n x ↦
      ∑ i ∈ Finset.cons a t hat, ((D (δ i))^[n] (p i)).eval x * Real.exp (δ i * x)
    have hF_deriv : ∀ n : ℕ, deriv (F n) = F (n + 1) := fun n ↦ by
      ext x; simpa [F, D, Function.iterate_succ_apply'] using
        ((Finset.cons a t hat).hasDerivAt_sum_eval_mul_exp δ
          (fun i ↦ (D (δ i))^[n] (p i)) x).deriv
    have hF₀ : ∀ x ∈ S, 1 ≤ m x ∧ PaperLib.Real.HasZeroMultiplicityAt (F 0) x (m x) := fun x hx ↦ by
      have hF0_eq : F 0 = fun y ↦ Real.exp (-γ a * y) *
          ∑ i ∈ Finset.cons a t hat, (p i).eval y * Real.exp (γ i * y) := by
        ext y; simp only [F, δ, Function.iterate_zero_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      exact ⟨(hm x hx).1, hF0_eq ▸ (PaperLib.Real.hasZeroMultiplicityAt_exp_mul_iff
        (contDiff_sum_eval_mul_exp _ γ p) (-γ a) x (m x)).mpr (hm x hx).2⟩
    have hstep : ∀ k : ℕ, ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
        (∀ y ∈ S', 1 ≤ m' y ∧ PaperLib.Real.HasZeroMultiplicityAt (F k) y (m' y)) ∧
        ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + k := fun k ↦ by
      induction k with
      | zero => exact ⟨S, m, hF₀, by simp⟩
      | succ k ihk =>
        obtain ⟨Sk, mk, hSk, hsumk⟩ := ihk
        obtain ⟨Sk', mk', hSk', hrolle⟩ :=
          exists_finset_zeroMultiplicity_deriv_any (contDiff_sum_eval_mul_exp _ δ _) hSk
        exact ⟨Sk', mk', hF_deriv k ▸ hSk', by omega⟩
    obtain ⟨S', m', hS', hsumN⟩ := hstep N
    have hδ : ∀ i ∈ t, δ i ≠ 0 := fun i hi h ↦
      hat (hγ (by simp [hi]) (by simp) (sub_eq_zero.mp h) ▸ hi)
    have hDa : (D (δ a))^[N] (p a) = 0 := by
      simp only [D, δ, sub_self, map_zero, zero_mul, add_zero]
      exact iterate_derivative_eq_zero (Nat.lt_succ_self _)
    have hFN : F N = fun x ↦
        ∑ i ∈ t, ((D (δ i))^[N] (p i)).eval x * Real.exp (δ i * x) := by
      ext x; simp [F, hDa]
    have hlt := ih (γ := δ) (fun i hi j hj h ↦ hγ' hi hj (sub_left_inj.mp h))
      (p := fun i ↦ (D (δ i))^[N] (p i))
      (fun i hi ↦ (iterate_derivative_add_C_mul_eq_zero_iff (hδ i hi) N).not.mpr (hp.2 i hi))
      (hFN ▸ hS')
    have hdeg_eq : ∑ i ∈ t, (((D (δ i))^[N] (p i)).natDegree + 1) =
        ∑ i ∈ t, ((p i).natDegree + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [natDegree_iterate_derivative_add_C_mul (hδ i hi) N]
    rw [Finset.sum_cons]; omega

private noncomputable def signParity (S : Finset ℝ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (S.filter (· < x)).card

private lemma signParity_sq (S : Finset ℝ) (x : ℝ) : (signParity S x) ^ 2 = 1 := by
  simp only [signParity]; rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

private lemma signParity_union_gt {S Y : Finset ℝ} {b x : ℝ}
    (hx : x < b) (hY : ∀ y ∈ Y, b < y) : signParity (S ∪ Y) x = signParity S x := by
  classical
  simp only [signParity]; congr 2; ext u
  simp only [Finset.mem_filter, Finset.mem_union]
  exact ⟨fun ⟨hu, hux⟩ ↦ ⟨hu.elim id fun hy ↦ (lt_asymm hx (lt_trans (hY u hy) hux)).elim, hux⟩,
    fun ⟨hu, hux⟩ ↦ ⟨Or.inl hu, hux⟩⟩

private lemma continuous_mul_pos_of_no_zero {f : ℝ → ℝ} (hf : Continuous f)
    {u v : ℝ} (huv : u ≤ v) (hno : ∀ z ∈ Set.Icc u v, f z ≠ 0) : 0 < f u * f v := by
  by_contra hle
  have hlt : f u * f v < 0 := lt_of_le_of_ne (not_lt.mp hle)
    (mul_ne_zero (hno u (left_mem_Icc.mpr huv)) (hno v (right_mem_Icc.mpr huv)))
  rcases lt_or_gt_of_ne (hno u (left_mem_Icc.mpr huv)) with hu | hu
  · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc huv hf.continuousOn
      ⟨hu.le, (by nlinarith : 0 < f v).le⟩
    exact hno z hz hfz
  · obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' huv hf.continuousOn
      ⟨(by nlinarith : f v < 0).le, hu.le⟩
    exact hno z hz hfz

private lemma exists_signChange_finset_aux {F : ℝ → ℝ} (hFc : Continuous F) :
    ∀ n : ℕ, ∀ {a b : ℝ}, a < b → ∀ Z₀ : Finset ℝ, Z₀.card = n →
      (∀ z ∈ Z₀, z ∈ Set.Ioo a b) → (∀ z ∈ Z₀, F z = 0) →
      (∀ x ∈ Set.Ioo a b, F x = 0 → x ∈ Z₀) →
      ∃ (S : Finset ℝ) (σ : ℝ), S ⊆ Z₀ ∧ (σ = 1 ∨ σ = -1) ∧
        ∀ x ∈ Set.Ioo a b,
          0 ≤ σ * signParity S x * F x ∧ (F x ≠ 0 → 0 < σ * signParity S x * F x) := by
  classical
  intro n; induction n with
  | zero =>
    intro a b hab Z₀ hcard _ _ hzeros
    obtain rfl : Z₀ = ∅ := Finset.card_eq_zero.mp hcard
    let m := (a + b) / 2
    have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    have hFm : F m ≠ 0 := fun h0 ↦ Finset.notMem_empty m (hzeros m hm h0)
    let σ : ℝ := if 0 < F m then 1 else -1
    have hσ_pos : 0 < σ * F m := by
      by_cases h : 0 < F m <;> [simp [σ, h];
        simpa [σ, h] using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hFm)]
    refine ⟨∅, σ, Finset.Subset.rfl, by by_cases h : 0 < F m <;> simp [σ, h], fun x hx ↦ ?_⟩
    have hFx : F x ≠ 0 := fun h0 ↦ Finset.notMem_empty x (hzeros x hx h0)
    have hno : ∀ z ∈ Set.Icc (min m x) (max m x), F z ≠ 0 := fun z hz hz0 ↦
      Finset.notMem_empty z (hzeros z ⟨lt_of_lt_of_le (lt_min hm.1 hx.1) hz.1,
        lt_of_le_of_lt hz.2 (max_lt hm.2 hx.2)⟩ hz0)
    have hmul : 0 < F m * F x := by
      rcases le_total m x with hle | hle
      · exact continuous_mul_pos_of_no_zero hFc hle fun z hz ↦
          hno z ⟨by simpa [hle] using hz.1, by simpa [hle] using hz.2⟩
      · rw [mul_comm]; exact continuous_mul_pos_of_no_zero hFc hle fun z hz ↦
          hno z ⟨by simpa [hle] using hz.1, by simpa [hle] using hz.2⟩
    have hpos : 0 < σ * signParity ∅ x * F x := by
      simpa [signParity] using pos_of_mul_pos_left
        (by nlinarith [mul_pos hσ_pos hmul, show (σ * F x) * (F m) ^ 2 =
          (σ * F m) * (F m * F x) by ring]) (sq_nonneg (F m))
    exact ⟨hpos.le, fun _ ↦ hpos⟩
  | succ n ih =>
    intro a b hab Z₀ hcard hsub heq hzeros
    have hne : Z₀.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.zero_lt_succ n)
    let c := Z₀.min' hne
    have hcZ : c ∈ Z₀ := Finset.min'_mem Z₀ hne
    have hc_Ioo : c ∈ Set.Ioo a b := hsub c hcZ
    let Z₁ := Z₀.erase c
    have hZ₁_card : Z₁.card = n := by rw [Finset.card_erase_of_mem hcZ, hcard]; simp
    have hZ₁_sub : ∀ z ∈ Z₁, z ∈ Set.Ioo c b := fun z hz ↦
      ⟨lt_of_le_of_ne (Z₀.min'_le z (Finset.mem_of_mem_erase hz))
        (Finset.ne_of_mem_erase hz).symm, (hsub z (Finset.mem_of_mem_erase hz)).2⟩
    have hZ₁_zeros : ∀ x ∈ Set.Ioo c b, F x = 0 → x ∈ Z₁ := fun x hx hFx ↦
      Finset.mem_erase.mpr ⟨hx.1.ne', hzeros x ⟨hc_Ioo.1.trans hx.1, hx.2⟩ hFx⟩
    obtain ⟨S₁, σ₂, hS₁_sub, hσ₂_def, hIH⟩ := ih hc_Ioo.2 Z₁ hZ₁_card hZ₁_sub
      (fun z hz ↦ heq z (Finset.mem_of_mem_erase hz)) hZ₁_zeros
    have hL_empty : ∀ x ∈ Set.Ioo a c, F x ≠ 0 := fun x hx hFx ↦
      not_le_of_gt hx.2 (Z₀.min'_le x (hzeros x ⟨hx.1, hx.2.trans hc_Ioo.2⟩ hFx))
    let m₁ := (a + c) / 2
    have hm₁ : m₁ ∈ Set.Ioo a c :=
      ⟨by dsimp [m₁]; linarith [hc_Ioo.1], by dsimp [m₁]; linarith [hc_Ioo.1]⟩
    let σ₁ : ℝ := if 0 < F m₁ then 1 else -1
    have hσ₁_def : σ₁ = 1 ∨ σ₁ = -1 := by by_cases h : 0 < F m₁ <;> simp [σ₁, h]
    have hσ₁_pos : 0 < σ₁ * F m₁ := by
      by_cases h : 0 < F m₁ <;> [simp [σ₁, h];
        simpa [σ₁, h] using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) (hL_empty m₁ hm₁))]
    have hL_pos : ∀ x ∈ Set.Ioo a c, 0 < σ₁ * F x := fun x hx ↦ by
      have hno : ∀ z ∈ Set.Icc (min m₁ x) (max m₁ x), F z ≠ 0 := fun z hz ↦
        hL_empty z ⟨lt_of_lt_of_le (lt_min hm₁.1 hx.1) hz.1,
          lt_of_le_of_lt hz.2 (max_lt hm₁.2 hx.2)⟩
      have hmul : 0 < F m₁ * F x := by
        rcases le_total m₁ x with hle | hle
        · exact continuous_mul_pos_of_no_zero hFc hle fun z hz ↦
            hno z ⟨by simpa [hle] using hz.1, by simpa [hle] using hz.2⟩
        · rw [mul_comm]; exact continuous_mul_pos_of_no_zero hFc hle fun z hz ↦
            hno z ⟨by simpa [hle] using hz.1, by simpa [hle] using hz.2⟩
      exact pos_of_mul_pos_left (by nlinarith [mul_pos hσ₁_pos hmul, show (σ₁ * F x) * (F m₁) ^ 2 =
        (σ₁ * F m₁) * (F m₁ * F x) by ring]) (sq_nonneg (F m₁))
    have hS₁_gt : ∀ s ∈ S₁, c < s := fun s hs ↦ (hZ₁_sub s (hS₁_sub hs)).1
    have hparity_L : ∀ x ∈ Set.Ioo a c, signParity S₁ x = 1 := fun x hx ↦ by
      have hfilt : S₁.filter (· < x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun s hs ↦ by have := Finset.mem_filter.mp hs; linarith [hS₁_gt s this.1, hx.2]
      simp [signParity, hfilt]
    by_cases hσ_eq : σ₁ = σ₂
    · refine ⟨S₁, σ₁, hS₁_sub.trans (Finset.erase_subset c Z₀), hσ₁_def, fun x hx ↦ ?_⟩
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · have hp := hL_pos x ⟨hx.1, hlt⟩
        rw [hparity_L x ⟨hx.1, hlt⟩, mul_one]; exact ⟨hp.le, fun _ ↦ hp⟩
      · exact ⟨by simp [heq c hcZ], fun hne ↦ (hne (heq c hcZ)).elim⟩
      · exact hσ_eq ▸ hIH x ⟨hgt, hx.2⟩
    · have hσ_opp : σ₁ = -σ₂ := by
        rcases hσ₁_def with h1 | h1 <;> rcases hσ₂_def with h2 | h2
        · exact absurd (h1.trans h2.symm) hσ_eq
        · rw [h1, h2]; norm_num
        · rw [h1, h2]
        · exact absurd (h1.trans h2.symm) hσ_eq
      refine ⟨insert c S₁, σ₁, Finset.insert_subset hcZ (hS₁_sub.trans (Finset.erase_subset c Z₀)),
        hσ₁_def, fun x hx ↦ ?_⟩
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · have hfilt : (insert c S₁).filter (· < x) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
          fun s hs ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_filter.mp hs).1 with rfl | hs₁
            · linarith [(Finset.mem_filter.mp hs).2]
            · linarith [hS₁_gt s hs₁, (Finset.mem_filter.mp hs).2]
        have hp : signParity (insert c S₁) x = 1 := by simp [signParity, hfilt]
        have hpos := hL_pos x ⟨hx.1, hlt⟩
        rw [hp, mul_one]; exact ⟨hpos.le, fun _ ↦ hpos⟩
      · exact ⟨by simp [heq c hcZ], fun hne ↦ (hne (heq c hcZ)).elim⟩
      · have hc_not : c ∉ S₁ := fun hcS ↦ lt_irrefl c (hS₁_gt c hcS)
        have hfilt : (insert c S₁).filter (· < x) = insert c (S₁.filter (· < x)) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hs, hsx⟩ ↦ hs.elim (fun h ↦ Or.inl h) (fun hs₁ ↦ Or.inr ⟨hs₁, hsx⟩),
            fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ hgt⟩) (fun ⟨hs₁, hsx⟩ ↦ ⟨Or.inr hs₁, hsx⟩)⟩
        have hp : signParity (insert c S₁) x = -signParity S₁ x := by
          simp only [signParity, hfilt, Finset.card_insert_of_notMem
            (fun h ↦ hc_not (Finset.mem_filter.mp h).1), pow_succ]; ring
        have hprod : σ₁ * signParity (insert c S₁) x * F x = σ₂ * signParity S₁ x * F x := by
          rw [hσ_opp, hp]; ring
        rw [hprod]; exact hIH x ⟨hgt, hx.2⟩

private lemma exists_pos_dist_away (T : Finset ℝ) (t : ℝ) :
    ∃ r > 0, ∀ u ∈ T, u ≠ t → r ≤ |u - t| := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert a s _ ih =>
    obtain ⟨r, hr, h⟩ := ih
    by_cases hat : a = t
    · exact ⟨r, hr, fun u hu hut ↦
        h u ((Finset.mem_insert.mp hu).resolve_left fun h' ↦ hut (h'.trans hat)) hut⟩
    · refine ⟨min r |a - t|, lt_min hr (abs_pos.mpr (sub_ne_zero.mpr hat)), fun u hu hut ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h u hus hut)

private lemma exists_signParity_crossing_nhds {G : ℝ → ℝ} (hG : ContDiff ℝ ⊤ G)
    {T : Finset ℝ} {t x₁ x₂ : ℝ} (htT : t ∈ T) (hGt : G t = 0) (hdGt : deriv G t ≠ 0)
    (hx₁t : x₁ < t) (htx₂ : t < x₂) :
    ∃ δ > 0, x₁ < t - δ ∧ t + δ < x₂ ∧ t - δ ∉ T ∧ t + δ ∉ T ∧
      0 < (signParity T (t - δ) * G (t - δ)) * (signParity T (t + δ) * G (t + δ)) := by
  classical
  have hderiv := ((hG.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt
  obtain ⟨ε₁, hε₁, hR_on⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hderiv.tendsto_slope_zero_right.const_mul (deriv G t)).eventually
      (lt_mem_nhds (mul_self_pos.mpr hdGt)))
  obtain ⟨ε₂, hε₂, hL_on⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    ((hderiv.tendsto_slope_zero_left.const_mul (deriv G t)).eventually
      (lt_mem_nhds (mul_self_pos.mpr hdGt)))
  obtain ⟨r, hr_pos, hr_T⟩ := exists_pos_dist_away T t
  let δ := min (min ε₁ (-ε₂)) (min r (min (t - x₁) (x₂ - t))) / 2
  have hmin_pos : 0 < min (min ε₁ (-ε₂)) (min r (min (t - x₁) (x₂ - t))) := by
    have htx1 : 0 < t - x₁ := sub_pos.mpr hx₁t
    have htx2 : 0 < x₂ - t := sub_pos.mpr htx₂
    have hε1p : 0 < ε₁ := hε₁
    have hε2p : 0 < -ε₂ := neg_pos.mpr hε₂
    positivity
  have hδ_pos : 0 < δ := half_pos hmin_pos
  have hδ_lt : δ < min (min ε₁ (-ε₂)) (min r (min (t - x₁) (x₂ - t))) := half_lt_self hmin_pos
  have hδ_r : δ < r := lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_1 : δ < t - x₁ :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_2 : δ < x₂ - t :=
    lt_of_lt_of_le hδ_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hGR : 0 < deriv G t * (δ⁻¹ * G (t + δ)) := by
    have hδ_e1 : δ ≤ ε₁ := (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
    have hR : 0 < deriv G t * (δ⁻¹ * (G (t + δ) - G t)) := hR_on ⟨hδ_pos, hδ_e1⟩
    rwa [hGt, sub_zero] at hR
  have hGL : 0 < deriv G t * ((-δ)⁻¹ * G (t - δ)) := by
    have hδ_e2 : δ ≤ -ε₂ := (hδ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hL : 0 < deriv G t * ((-δ)⁻¹ * (G (t + -δ) - G t)) :=
      hL_on ⟨(by linarith : ε₂ ≤ -δ), neg_lt_zero.mpr hδ_pos⟩
    rwa [← sub_eq_add_neg, hGt, sub_zero] at hL
  have hGG_neg : G (t - δ) * G (t + δ) < 0 := by
    have hmul : 0 < -(deriv G t) ^ 2 * (δ⁻¹) ^ 2 * (G (t - δ) * G (t + δ)) := by
      have h12 := mul_pos hGR hGL
      have heq : deriv G t * (δ⁻¹ * G (t + δ)) * (deriv G t * ((-δ)⁻¹ * G (t - δ))) =
          -(deriv G t) ^ 2 * (δ⁻¹) ^ 2 * (G (t - δ) * G (t + δ)) := by rw [inv_neg]; ring
      rwa [← heq]
    have hcoef : -(deriv G t) ^ 2 * (δ⁻¹) ^ 2 < 0 := by
      rw [neg_mul]
      exact neg_lt_zero.mpr
        (mul_pos (sq_pos_of_ne_zero hdGt) (sq_pos_of_ne_zero (inv_ne_zero hδ_pos.ne')))
    by_contra hle
    exact absurd (mul_nonpos_of_nonpos_of_nonneg hcoef.le (not_lt.mp hle)) (not_le.mpr hmul)
  have htm_not : t - δ ∉ T := fun h ↦ by
    have := hr_T (t - δ) h (by linarith)
    rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos] at this; linarith
  have htp_not : t + δ ∉ T := fun h ↦ by
    have := hr_T (t + δ) h (by linarith)
    rw [show t + δ - t = δ by ring, abs_of_pos hδ_pos] at this; linarith
  have hmid_flip : signParity T (t + δ) = -signParity T (t - δ) := by
    have hfilt_ins : T.filter (· < t + δ) = insert t (T.filter (· < t - δ)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨huT, hult⟩
        by_cases hut : u = t
        · exact Or.inl hut
        · right; refine ⟨huT, ?_⟩
          have hge : δ < |u - t| := lt_of_lt_of_le hδ_r (hr_T u huT hut)
          rcases le_or_gt 0 (u - t) with hnonneg | hneg
          · rw [abs_of_nonneg hnonneg] at hge; linarith
          · rw [abs_of_neg hneg] at hge; linarith
      · rintro (rfl | ⟨huT, h⟩)
        · exact ⟨htT, by linarith⟩
        · exact ⟨huT, by linarith⟩
    have ht_not : t ∉ T.filter (· < t - δ) := fun h ↦ by linarith [(Finset.mem_filter.mp h).2]
    simp only [signParity, hfilt_ins, Finset.card_insert_of_notMem ht_not, pow_succ]; ring
  refine ⟨δ, hδ_pos, by linarith, by linarith, htm_not, htp_not, ?_⟩
  rw [hmid_flip]
  nlinarith [signParity_sq T (t - δ), show (signParity T (t - δ) * G (t - δ)) *
    (-signParity T (t - δ) * G (t + δ)) =
    -(signParity T (t - δ)) ^ 2 * (G (t - δ) * G (t + δ)) by ring]

private lemma sign_mul_signParity_pos_of_zeroMultiplicity {G : ℝ → ℝ}
    (hG : ContDiff ℝ ⊤ G) {T : Finset ℝ} (hGT : ∀ t ∈ T, G t = 0)
    (hbound : ∀ (W : Finset ℝ) (m : ℝ → ℕ),
      (∀ x ∈ W, 1 ≤ m x ∧ PaperLib.Real.HasZeroMultiplicityAt G x (m x)) → ∑ x ∈ W, m x ≤ T.card) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∉ T, 0 < σ * signParity T x * G x := by
  classical
  have hG_ne : ∀ x ∉ T, G x ≠ 0 := fun x hx hGx ↦ by
    have h := hbound (insert x T) (fun _ ↦ 1) fun y hy ↦ ⟨le_rfl,
      (PaperLib.Real.hasZeroMultiplicityAt_one_iff G y).mpr
        ((Finset.mem_insert.mp hy).elim (· ▸ hGx) (hGT y))⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hx] at h; omega
  have hdG_ne : ∀ t ∈ T, deriv G t ≠ 0 := fun t ht hdt ↦ by
    let m : ℝ → ℕ := fun u ↦ if u = t then 2 else 1
    have h := hbound T m fun u hu ↦ by
      by_cases hut : u = t
      · subst hut; refine ⟨by simp [m], fun j hj ↦ ?_⟩
        have hj2 : j < 2 := by simpa [m] using hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simpa using hGT u hu
        · simpa [iteratedDeriv_one] using hdt
      · simp only [m, hut, ↓reduceIte]
        exact ⟨le_rfl, (PaperLib.Real.hasZeroMultiplicityAt_one_iff G u).mpr (hGT u hu)⟩
    have hsum : ∑ u ∈ T, m u = T.card + 1 := by
      rw [← Finset.add_sum_erase _ m ht]; simp only [m, ↓reduceIte]
      have hrest : ∑ u ∈ T.erase t, (if u = t then 2 else 1) = ∑ _ ∈ T.erase t, 1 :=
        Finset.sum_congr rfl fun u hu ↦ by simp [Finset.ne_of_mem_erase hu]
      rw [hrest, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem ht]
      have := Finset.card_pos.mpr ⟨t, ht⟩; omega
    omega
  have hzero_case : ∀ x₁ x₂ : ℝ, x₁ < x₂ → x₁ ∉ T → x₂ ∉ T →
      T.filter (fun t ↦ x₁ < t ∧ t < x₂) = ∅ →
      0 < (signParity T x₁ * G x₁) * (signParity T x₂ * G x₂) := by
    intro x₁ x₂ hlt hx₁ hx₂ hT_empty
    have hfilt : T.filter (· < x₁) = T.filter (· < x₂) := by
      ext t; simp only [Finset.mem_filter]
      refine ⟨fun ⟨ht, htx₁⟩ ↦ ⟨ht, htx₁.trans hlt⟩, fun ⟨ht, htx₂⟩ ↦ ⟨ht, ?_⟩⟩
      by_contra hle
      exact Finset.notMem_empty t (hT_empty ▸ Finset.mem_filter.mpr
        ⟨ht, lt_of_le_of_ne (not_lt.mp hle) fun heq ↦ hx₁ (heq ▸ ht), htx₂⟩)
    have hno : ∀ z ∈ Set.Icc x₁ x₂, G z ≠ 0 := fun z hz hGz ↦ by
      have hzT : z ∈ T := by_contra fun hnot ↦ hG_ne z hnot hGz
      exact Finset.notMem_empty z (hT_empty ▸ Finset.mem_filter.mpr
        ⟨hzT, lt_of_le_of_ne hz.1 fun heq ↦ hx₁ (heq ▸ hzT),
          lt_of_le_of_ne hz.2 fun heq ↦ hx₂ (heq.symm ▸ hzT)⟩)
    have hp_eq : signParity T x₁ = signParity T x₂ := by simp only [signParity, hfilt]
    have hGpos := continuous_mul_pos_of_no_zero hG.continuous hlt.le hno
    rw [← hp_eq]
    nlinarith [signParity_sq T x₁, show (signParity T x₁ * G x₁) * (signParity T x₁ * G x₂) =
      (signParity T x₁) ^ 2 * (G x₁ * G x₂) by ring]
  have hstep : ∀ n : ℕ, ∀ x₁ x₂ : ℝ, x₁ < x₂ → x₁ ∉ T → x₂ ∉ T →
      (T.filter (fun t ↦ x₁ < t ∧ t < x₂)).card ≤ n →
      0 < (signParity T x₁ * G x₁) * (signParity T x₂ * G x₂) := by
    intro n; induction n with
    | zero =>
      intro x₁ x₂ hlt hx₁ hx₂ hcard
      exact hzero_case x₁ x₂ hlt hx₁ hx₂ (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
    | succ n ih =>
      intro x₁ x₂ hlt hx₁ hx₂ hcard
      let Tin := T.filter (fun t ↦ x₁ < t ∧ t < x₂)
      by_cases hne : Tin.Nonempty
      · let t := Tin.min' hne
        have ht_mem := Finset.mem_filter.mp (Tin.min'_mem hne)
        obtain ⟨δ, hδ_pos, hx₁_lt, hlt_x₂, htm_not, htp_not, hmid_pos⟩ :=
          exists_signParity_crossing_nhds hG ht_mem.1 (hGT t ht_mem.1) (hdG_ne t ht_mem.1)
            ht_mem.2.1 ht_mem.2.2
        have hleft : 0 < (signParity T x₁ * G x₁) * (signParity T (t - δ) * G (t - δ)) := by
          refine hzero_case x₁ (t - δ) hx₁_lt hx₁ htm_not
            (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
          have hu' := Finset.mem_filter.mp hu
          linarith [Tin.min'_le u (Finset.mem_filter.mpr
            ⟨hu'.1, hu'.2.1, lt_trans hu'.2.2 (by linarith [ht_mem.2.2])⟩)]
        have hright : 0 < (signParity T (t + δ) * G (t + δ)) * (signParity T x₂ * G x₂) := by
          have hsub : T.filter (fun u ↦ t + δ < u ∧ u < x₂) ⊆ Tin.erase t := fun u hu ↦ by
            have hu' := Finset.mem_filter.mp hu
            exact Finset.mem_erase.mpr ⟨by linarith, Finset.mem_filter.mpr
              ⟨hu'.1, lt_trans ht_mem.2.1 (lt_trans (by linarith) hu'.2.1), hu'.2.2⟩⟩
          have hcardR : (T.filter (fun u ↦ t + δ < u ∧ u < x₂)).card ≤ n := by
            have hle := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (Tin.min'_mem hne)] at hle
            change Tin.card ≤ n + 1 at hcard; omega
          exact ih (t + δ) x₂ hlt_x₂ htp_not hx₂ hcardR
        have hsq : 0 < (signParity T (t - δ) * G (t - δ)) ^ 2 *
            (signParity T (t + δ) * G (t + δ)) ^ 2 :=
          mul_pos (sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hleft)
            (sq_pos_of_ne_zero fun h0 ↦ by simp [h0] at hright)
        exact pos_of_mul_pos_left (by nlinarith [mul_pos (mul_pos hleft hmid_pos) hright,
          show ((signParity T x₁ * G x₁) * (signParity T x₂ * G x₂)) *
            ((signParity T (t - δ) * G (t - δ)) ^ 2 * (signParity T (t + δ) * G (t + δ)) ^ 2) =
            ((signParity T x₁ * G x₁) * (signParity T (t - δ) * G (t - δ))) *
            ((signParity T (t - δ) * G (t - δ)) * (signParity T (t + δ) * G (t + δ))) *
            ((signParity T (t + δ) * G (t + δ)) * (signParity T x₂ * G x₂)) by ring]) hsq.le
      · exact hzero_case x₁ x₂ hlt hx₁ hx₂ (Finset.not_nonempty_iff_eq_empty.mp hne)
  obtain ⟨x₀, hx₀⟩ := (Set.infinite_univ.sdiff T.finite_toSet).nonempty
  let σ : ℝ := if 0 < signParity T x₀ * G x₀ then 1 else -1
  have hσ_pos : 0 < σ * signParity T x₀ * G x₀ := by
    have hne0 : signParity T x₀ * G x₀ ≠ 0 :=
      mul_ne_zero (fun h ↦ by have := signParity_sq T x₀; simp [h] at this) (hG_ne x₀ hx₀.2)
    by_cases h : 0 < signParity T x₀ * G x₀
    · simp [σ, h]
    · simpa [σ, h, mul_assoc] using neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hne0)
  refine ⟨σ, by by_cases h : 0 < signParity T x₀ * G x₀ <;> simp [σ, h], fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hprod := hstep _ x x₀ hlt hx hx₀.2 le_rfl
    exact pos_of_mul_pos_left (by nlinarith [mul_pos hσ_pos hprod, show (σ * signParity T x * G x) *
      (signParity T x₀ * G x₀) ^ 2 = (σ * signParity T x₀ * G x₀) *
      ((signParity T x * G x) * (signParity T x₀ * G x₀)) by ring]) (sq_nonneg _)
  · exact hσ_pos
  · have hprod := hstep _ x₀ x hgt hx₀.2 hx le_rfl
    exact pos_of_mul_pos_left (by nlinarith [mul_pos hσ_pos hprod, show (σ * signParity T x * G x) *
      (signParity T x₀ * G x₀) ^ 2 = (σ * signParity T x₀ * G x₀) *
      ((signParity T x₀ * G x₀) * (signParity T x * G x)) by ring]) (sq_nonneg _)

/-- Any finite Borel measure supported on a compact interval `[a, b]` has finite mixed moments
against arbitrary continuous weight families. -/
theorem hasFiniteMixedMoments_of_compact_support {p₁ p₂ : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {w₁ : Fin p₁ → ℝ → ℝ} {w₂ : Fin p₂ → ℝ → ℝ}
    (hw₁ : ∀ i, Continuous (w₁ i)) (hw₂ : ∀ j, Continuous (w₂ j)) :
    HasFiniteMixedMoments μ w₁ w₂ := fun i j k ↦ by
  have hres : μ.restrict (Set.Icc a b) = μ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)
  exact hres ▸ (((hw₁ i).mul (hw₂ j)).mul (continuous_pow k)).integrableOn_Icc

/-- A finite Borel measure supported on `[a, b]` has finite mixed moments for exponential
weights. -/
theorem hasFiniteMixedMoments_exp_weights {p₁ p₂ : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) (γ₁ : Fin p₁ → ℝ) (γ₂ : Fin p₂ → ℝ) :
    HasFiniteMixedMoments μ (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) :=
  hasFiniteMixedMoments_of_compact_support hsupp
    (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul continuous_id))
    (fun _ ↦ Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma sum_zeroMultiplicity_linearForm_exp_lt {p : ℕ} {γ : Fin p → ℝ}
    (hγ : Function.Injective γ) {ν : Fin p → ℕ} {P : Fin p → ℝ[X]} (hPne : P ≠ 0)
    (hPdeg : ∀ i, (P i).degree < (ν i : WithBot ℕ)) {W : Finset ℝ} {m : ℝ → ℕ}
    (hm : ∀ x ∈ W, 1 ≤ m x ∧ PaperLib.Real.HasZeroMultiplicityAt
      (linearForm (fun i x ↦ Real.exp (γ i * x)) P) x (m x)) :
    ∑ x ∈ W, m x < multiIndexNorm ν := by
  classical
  let s := Finset.univ.filter (fun i : Fin p ↦ P i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hPne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have h_eq : linearForm (fun i x ↦ Real.exp (γ i * x)) P =
      fun x ↦ ∑ i ∈ s, (P i).eval x * Real.exp (γ i * x) := by
    ext x; simp only [linearForm_def, s]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ P i ≠ 0)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬P i ≠ 0),
        (P i).eval x * Real.exp (γ i * x) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [h0, add_zero]
  have hlt := sum_zeroMultiplicity_polyExp_le hs hγ.injOn
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (h_eq ▸ hm)
  have hdeg : ∑ i ∈ s, ((P i).natDegree + 1) ≤ multiIndexNorm ν := by
    calc ∑ i ∈ s, ((P i).natDegree + 1) ≤ ∑ i ∈ s, ν i :=
          Finset.sum_le_sum fun i hi ↦ (Polynomial.natDegree_lt_iff_degree_lt
            (Finset.mem_filter.mp hi).2).mpr (hPdeg i)
      _ ≤ multiIndexNorm ν := by
          rw [multiIndexNorm_def]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private lemma exists_dual_poly_nonneg_on_Icc {p₁ p₂ : ℕ} {a b : ℝ} (hab : a < b)
    {γ₁ : Fin p₁ → ℝ} {γ₂ : Fin p₂ → ℝ}
    (hγ₁ : Function.Injective γ₁) (hγ₂ : Function.Injective γ₂)
    {ν₁ : Fin p₁ → ℕ} {ν₂ : Fin p₂ → ℕ} (hnorm : multiIndexNorm ν₁ = multiIndexNorm ν₂)
    {A : Fin p₁ → ℝ[X]} (hAne : A ≠ 0) (hAdeg : ∀ i, (A i).degree < (ν₁ i : WithBot ℕ)) :
    ∃ (B : Fin p₂ → ℝ[X]) (σ : ℝ) (Z : Finset ℝ),
      (∀ j, (B j).degree < (ν₂ j : WithBot ℕ)) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ σ *
        (linearForm (fun i x ↦ Real.exp (γ₁ i * x)) A x *
          linearForm (fun j x ↦ Real.exp (γ₂ j * x)) B x)) ∧
      (∀ x ∈ Set.Icc a b, x ∉ Z → 0 < σ *
        (linearForm (fun i x ↦ Real.exp (γ₁ i * x)) A x *
          linearForm (fun j x ↦ Real.exp (γ₂ j * x)) B x)) := by
  classical
  let w₁ : Fin p₁ → ℝ → ℝ := fun i x ↦ Real.exp (γ₁ i * x)
  let w₂ : Fin p₂ → ℝ → ℝ := fun j x ↦ Real.exp (γ₂ j * x)
  let F : ℝ → ℝ := linearForm w₁ A
  have hFc : Continuous F := (contDiff_sum_eval_mul_exp Finset.univ γ₁ A).continuous
  have hN_pos : 0 < multiIndexNorm ν₂ := by
    have hpos := sum_zeroMultiplicity_linearForm_exp_lt hγ₁ hAne hAdeg
      (W := ∅) (m := 0) (by simp)
    omega
  have hF_bound : ∀ (W : Finset ℝ), (∀ x ∈ W, F x = 0) → W.card ≤ multiIndexNorm ν₂ - 1 := by
    intro W hW
    have hlt := sum_zeroMultiplicity_linearForm_exp_lt hγ₁ hAne hAdeg (W := W) (m := fun _ ↦ 1)
      fun x hx ↦ ⟨le_rfl, (PaperLib.Real.hasZeroMultiplicityAt_one_iff F x).mpr (hW x hx)⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt; omega
  have hZ_fin : {x : ℝ | x ∈ Set.Icc a b ∧ F x = 0}.Finite := by
    by_contra hinf_Z
    obtain ⟨W, hW, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf_Z (multiIndexNorm ν₂)
    have := hF_bound W fun x hx ↦ (hW hx).2
    omega
  let Z₀ : Finset ℝ := hZ_fin.toFinset.filter (· ∈ Set.Ioo a b)
  obtain ⟨S, σ_F, hS_sub, hσF_def, hF_sign⟩ :=
    exists_signChange_finset_aux hFc Z₀.card hab Z₀ rfl
      (fun z hz ↦ (Finset.mem_filter.mp hz).2)
      (fun z hz ↦ (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hz).1).2)
      (fun x hx hFx ↦ Finset.mem_filter.mpr
        ⟨hZ_fin.mem_toFinset.mpr ⟨Ioo_subset_Icc_self hx, hFx⟩, hx⟩)
  have hS_le : S.card ≤ multiIndexNorm ν₂ - 1 :=
    (Finset.card_le_card hS_sub).trans (hF_bound Z₀ fun z hz ↦
      (hZ_fin.mem_toFinset.mp (Finset.mem_filter.mp hz).1).2)
  let d := multiIndexNorm ν₂ - 1 - S.card
  let Y : Finset ℝ := (Finset.range d).image (fun k : ℕ ↦ b + (k : ℝ) + 1)
  let T := S ∪ Y
  have hY_gt : ∀ y ∈ Y, b < y := fun y hy ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hS_lt : ∀ s ∈ S, s < b := fun s hs ↦ (Finset.mem_filter.mp (hS_sub hs)).2.2
  have hdisj : Disjoint S Y := Finset.disjoint_left.mpr fun s hsS hsY ↦
    lt_asymm (hS_lt s hsS) (hY_gt s hsY)
  have hY_card : Y.card = d :=
    (Finset.card_image_of_injective _ fun _ _ h ↦
      Nat.cast_injective (R := ℝ) (by linarith)).trans (Finset.card_range d)
  have hT_card : T.card = multiIndexNorm ν₂ - 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hY_card]; omega
  let evalT : ((Σ j : Fin p₂, Fin (ν₂ j)) → ℝ) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun v t ↦ linearForm w₂ (polyOfCoeffVec ν₂ v) t.1
      map_add' := fun u v ↦ by ext t; simp [polyOfCoeffVec_add]
      map_smul' := fun c v ↦ by ext t; simp [polyOfCoeffVec_smul] }
  have hfin_lt : Module.finrank ℝ (T → ℝ) <
      Module.finrank ℝ ((Σ j : Fin p₂, Fin (ν₂ j)) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hT_card, card_sigma_fin]
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hfin_lt)
  let B := polyOfCoeffVec ν₂ v
  have hB_ne : B ≠ 0 := fun h0 ↦ hv_ne (polyOfCoeffVec_eq_zero_iff.mp h0)
  let G : ℝ → ℝ := linearForm w₂ B
  have hGT : ∀ t ∈ T, G t = 0 := fun t ht ↦ by
    change evalT v ⟨t, ht⟩ = 0; rw [hv_ker]; rfl
  have hGc : ContDiff ℝ ⊤ G := contDiff_sum_eval_mul_exp Finset.univ γ₂ B
  have hG_bound : ∀ (W : Finset ℝ) (m : ℝ → ℕ),
      (∀ x ∈ W, 1 ≤ m x ∧ PaperLib.Real.HasZeroMultiplicityAt G x (m x)) →
      ∑ x ∈ W, m x ≤ T.card := by
    intro W m hmW
    have hlt := sum_zeroMultiplicity_linearForm_exp_lt hγ₂ hB_ne
      (degree_polyOfCoeffVec_lt ν₂ v) hmW
    omega
  obtain ⟨σ_G, hσG_def, hG_sign⟩ := sign_mul_signParity_pos_of_zeroMultiplicity hGc hGT hG_bound
  have hIoo_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ (σ_F * σ_G) * (F x * G x) := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · simp [hGT x (Finset.mem_union_left Y hxS)]
    · have hxT : x ∉ T := fun hxT ↦ (Finset.mem_union.mp hxT).elim hxS
        fun hxY ↦ lt_asymm hx.2 (hY_gt x hxY)
      have hsp := signParity_union_gt (S := S) hx.2 hY_gt
      have h1 := (hF_sign x hx).1
      have h2 := hG_sign x hxT; rw [show T = S ∪ Y from rfl, hsp] at h2
      have hsq : (σ_F * signParity S x * F x) * (σ_G * signParity S x * G x) =
          (σ_F * σ_G) * (F x * G x) := by
        rw [show (σ_F * signParity S x * F x) * (σ_G * signParity S x * G x) =
          (σ_F * σ_G) * (F x * G x) * (signParity S x) ^ 2 by ring, signParity_sq, mul_one]
      rw [← hsq]; exact mul_nonneg h1 h2.le
  have hcont : Continuous (fun x ↦ (σ_F * σ_G) * (F x * G x)) :=
    continuous_const.mul (hFc.mul hGc.continuous)
  have hIcc_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ (σ_F * σ_G) * (F x * G x) := by
    have hcl : Set.Icc a b ⊆ closure (Set.Ioo a b) := by rw [closure_Ioo hab.ne]
    exact fun x hx ↦ (isClosed_Ici.preimage hcont).closure_subset_iff.mpr
      (fun y hy ↦ hIoo_nonneg y hy) (hcl hx)
  have hσ_ne : σ_F * σ_G ≠ 0 := mul_ne_zero (hσF_def.elim (by rintro rfl; norm_num)
    (by rintro rfl; norm_num)) (hσG_def.elim (by rintro rfl; norm_num) (by rintro rfl; norm_num))
  refine ⟨B, σ_F * σ_G, hZ_fin.toFinset ∪ T, degree_polyOfCoeffVec_lt ν₂ v, hIcc_nonneg,
    fun x hx hx_not ↦ ?_⟩
  have hx_notF : F x ≠ 0 := fun h0 ↦ hx_not
    (Finset.mem_union_left T (hZ_fin.mem_toFinset.mpr ⟨hx, h0⟩))
  have hx_notG : G x ≠ 0 := fun h0 ↦ by
    have hx_T : x ∉ T := fun hT ↦ hx_not (Finset.mem_union_right _ hT)
    have := hG_sign x hx_T; simp [h0] at this
  exact lt_of_le_of_ne (hIcc_nonneg x hx) (mul_ne_zero hσ_ne (mul_ne_zero hx_notF hx_notG)).symm

/-- **Mixed perfectness of exponential weight systems**: let `μ` be a finite Borel measure
supported on `[a, b]` whose support in `[a, b]` is infinite, and let `γ₁ : Fin p₁ → ℝ` and
`γ₂ : Fin p₂ → ℝ` be injective. Then `(μ, e^{γ₁ x}, e^{γ₂ x})` is mixed-perfect. -/
theorem isMixedPerfect_exp_weights {p₁ p₂ : ℕ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0)
    (hinf : ∀ Z : Finset ℝ, ∃ x ∈ Set.Icc a b, x ∉ Z ∧ ∀ ε > 0, 0 < μ (Set.Ioo (x - ε) (x + ε)))
    {γ₁ : Fin p₁ → ℝ} {γ₂ : Fin p₂ → ℝ}
    (hγ₁ : Function.Injective γ₁) (hγ₂ : Function.Injective γ₂) :
    IsMixedPerfect μ (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) := by
  let w₁ : Fin p₁ → ℝ → ℝ := fun i x ↦ Real.exp (γ₁ i * x)
  let w₂ : Fin p₂ → ℝ → ℝ := fun j x ↦ Real.exp (γ₂ j * x)
  have hmom := hasFiniteMixedMoments_exp_weights hsupp γ₁ γ₂
  have hab : a < b := by
    obtain ⟨x₀, hx₀, _, _⟩ := hinf ∅
    obtain ⟨x₁, hx₁, hx₁_ne, _⟩ := hinf {x₀}
    have hne : x₁ ≠ x₀ := by simpa using hx₁_ne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_le_of_lt hx₁.1 (lt_of_lt_of_le hlt hx₀.2)
    · exact lt_of_le_of_lt hx₀.1 (lt_of_lt_of_le hgt hx₁.2)
  intro ν₁ ν₂ hnorm A hA
  by_contra hAne
  obtain ⟨B, σ, Z, hBdeg, hIcc_nonneg, hIcc_pos⟩ :=
    exists_dual_poly_nonneg_on_Icc hab hγ₁ hγ₂ hnorm hAne hA.1
  let H : ℝ → ℝ := fun x ↦ σ * (linearForm w₁ A x * linearForm w₂ B x)
  have hcont : Continuous H :=
    continuous_const.mul ((contDiff_sum_eval_mul_exp Finset.univ γ₁ A).continuous.mul
      (contDiff_sum_eval_mul_exp Finset.univ γ₂ B).continuous)
  obtain ⟨x₀, hx₀_Icc, hx₀_not, hx₀_pos⟩ := hinf Z
  have hx₀_strict : 0 < H x₀ := hIcc_pos x₀ hx₀_Icc hx₀_not
  let c := H x₀ / 2
  have hc_pos : 0 < c := half_pos hx₀_strict
  have hev : ∀ᶠ x in nhds x₀, c ≤ H x :=
    hcont.continuousAt.eventually (le_mem_nhds (half_lt_self hx₀_strict))
  obtain ⟨l, u, hlu, hsub_ev⟩ := mem_nhds_iff_exists_Ioo_subset.mp hev
  let ε := min (x₀ - l) (u - x₀)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hlu.1) (sub_pos.mpr hlu.2)
  let U := Set.Ioo (x₀ - ε) (x₀ + ε)
  let A_set := U ∩ Set.Icc a b
  have hU_sub : U ⊆ Set.Ioo l u := fun x hx ↦
    ⟨by linarith [hx.1, min_le_left (x₀ - l) (u - x₀)],
      by linarith [hx.2, min_le_right (x₀ - l) (u - x₀)]⟩
  have hA_meas : MeasurableSet A_set := measurableSet_Ioo.inter measurableSet_Icc
  have hA_pos : 0 < μ A_set := by
    have hU_le : μ U ≤ μ A_set + μ (Set.Icc a b)ᶜ := by
      calc μ U ≤ μ (A_set ∪ (Set.Icc a b)ᶜ) := measure_mono fun x hx ↦ by
            by_cases hxI : x ∈ Set.Icc a b
            · exact Or.inl ⟨hx, hxI⟩
            · exact Or.inr hxI
        _ ≤ μ A_set + μ (Set.Icc a b)ᶜ := measure_union_le _ _
    rw [hsupp, add_zero] at hU_le
    exact lt_of_lt_of_le (hx₀_pos ε hε_pos) hU_le
  have hA_real_pos : 0 < μ.real A_set :=
    ENNReal.toReal_pos hA_pos.ne' (measure_ne_top μ A_set)
  have hae_le : A_set.indicator (fun _ ↦ c) ≤ᵐ[μ] H := by
    filter_upwards [ae_iff.mpr hsupp] with x hxI
    by_cases hxA : x ∈ A_set
    · simp only [Set.indicator_of_mem hxA]; exact hsub_ev (hU_sub hxA.1)
    · simp only [Set.indicator_of_notMem hxA]; exact hIcc_nonneg x hxI
  have hint_pos : 0 < ∫ x, H x ∂μ := by
    have hint_ind : Integrable (A_set.indicator (fun _ ↦ c)) μ :=
      (integrable_const c).indicator hA_meas
    have hint_fg : Integrable H μ :=
      (hmom.integrable_linearForm_mul_linearForm A B).const_mul σ
    have hle := integral_mono_ae hint_ind hint_fg hae_le
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul] at hle
    exact lt_of_lt_of_le (mul_pos hA_real_pos hc_pos) hle
  have hint_zero : ∫ x, H x ∂μ = 0 := by
    dsimp only [H]
    rw [integral_const_mul, hA.integral_linearForm_mul_eq_zero hmom hBdeg, mul_zero]
  linarith

/-- Finite mixed moments for Lebesgue measure restricted to a compact interval `[a, b]` with
exponential weights. -/
theorem hasFiniteMixedMoments_volume_Icc_exp_weights {p₁ p₂ : ℕ} {a b : ℝ}
    (γ₁ : Fin p₁ → ℝ) (γ₂ : Fin p₂ → ℝ) :
    HasFiniteMixedMoments (volume.restrict (Set.Icc a b))
      (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hsupp : (volume.restrict (Set.Icc a b)) (Set.Icc a b)ᶜ = 0 := by simp
  exact hasFiniteMixedMoments_exp_weights hsupp γ₁ γ₂

/-- **Mixed perfectness of exponential weights under Lebesgue measure on `[a, b]`**: for `a < b`
and injective exponent families `γ₁ : Fin p₁ → ℝ` and `γ₂ : Fin p₂ → ℝ`, the system
`(volume.restrict (Set.Icc a b), e^{γ₁ x}, e^{γ₂ x})` is mixed-perfect. -/
theorem isMixedPerfect_volume_Icc_exp_weights {p₁ p₂ : ℕ} {a b : ℝ} (hab : a < b)
    {γ₁ : Fin p₁ → ℝ} {γ₂ : Fin p₂ → ℝ}
    (hγ₁ : Function.Injective γ₁) (hγ₂ : Function.Injective γ₂) :
    IsMixedPerfect (volume.restrict (Set.Icc a b))
      (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc a b)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hsupp : (volume.restrict (Set.Icc a b)) (Set.Icc a b)ᶜ = 0 := by simp
  refine isMixedPerfect_exp_weights hsupp (fun Z ↦ ?_) hγ₁ hγ₂
  obtain ⟨x, hx_Ioo, hx_not⟩ := ((Set.Ioo_infinite hab).sdiff Z.finite_toSet).nonempty
  refine ⟨x, Ioo_subset_Icc_self hx_Ioo, hx_not, fun ε hε ↦ ?_⟩
  have hsub : Set.Ioo (max a (x - ε)) (min b (x + ε)) ⊆
      Set.Ioo (x - ε) (x + ε) ∩ Set.Icc a b := fun y hy ↦
    ⟨⟨(le_max_right a (x - ε)).trans_lt hy.1, hy.2.trans_le (min_le_right b (x + ε))⟩,
      ⟨(le_max_left a (x - ε)).trans hy.1.le, hy.2.le.trans (min_le_left b (x + ε))⟩⟩
  have hlt : max a (x - ε) < min b (x + ε) :=
    lt_trans (max_lt hx_Ioo.1 (sub_lt_self x hε)) (lt_min hx_Ioo.2 (lt_add_of_pos_right x hε))
  rw [Measure.restrict_apply measurableSet_Ioo]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.ofReal_pos]
  linarith

end ExponentialWeights

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `(3, 2)` mixed-type perfectness witness on `[0, 1]` with exponential weights
`(1, e^x, e^{2x})` and `(1, e^x)`. -/
theorem isMixedPerfect_volume_Icc_exp_weights_three_two :
    let γ₁ : Fin 3 → ℝ := ![0, 1, 2]
    let γ₂ : Fin 2 → ℝ := ![0, 1]
    HasFiniteMixedMoments (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) ∧
    IsMixedPerfect (volume.restrict (Set.Icc (0 : ℝ) 1))
      (fun i x ↦ Real.exp (γ₁ i * x)) (fun j x ↦ Real.exp (γ₂ j * x)) := by
  intro γ₁ γ₂
  have hγ₁ : Function.Injective γ₁ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [γ₁]
  have hγ₂ : Function.Injective γ₂ := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [γ₂]
  exact ⟨hasFiniteMixedMoments_volume_Icc_exp_weights γ₁ γ₂,
    isMixedPerfect_volume_Icc_exp_weights zero_lt_one hγ₁ hγ₂⟩

/-- Negative witness: the zero measure is not mixed-perfect. -/
theorem not_isMixedPerfect_zero_measure :
    ¬ IsMixedPerfect (0 : Measure ℝ) (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ)) := by
  intro hperf
  have hA : IsMixedOrthogonal (0 : Measure ℝ) (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) := by
    rw [isMixedOrthogonal_iff]
    exact ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  have h0 := hperf (fun _ ↦ 1) (fun _ ↦ 1) rfl (fun _ ↦ 1) hA
  exact one_ne_zero (congrFun h0 0)

/-- Sharpness witness for the infinite-support hypothesis: a single Dirac mass `Measure.dirac x₀`
is a finite Borel measure supported on `[x₀ - 1, x₀ + 1]` with exponential weights (`γ = ![0]`),
yet fails `IsMixedPerfect` because `X - C x₀` vanishes at `x₀`. -/
theorem not_isMixedPerfect_dirac (x₀ : ℝ) :
    ¬ IsMixedPerfect (Measure.dirac x₀) (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ)) := by
  intro hperf
  have hA : IsMixedOrthogonal (Measure.dirac x₀) (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ))
      (fun _ : Fin 1 ↦ fun _ ↦ (1 : ℝ)) (fun _ ↦ 2) (fun _ ↦ 2)
      (fun _ ↦ Polynomial.X - Polynomial.C x₀) := by
    rw [isMixedOrthogonal_iff]
    refine ⟨fun _ ↦ ?_, fun _ j _ ↦ ?_⟩
    · simp only [Nat.cast_ofNat]
      exact lt_of_le_of_lt (Polynomial.degree_X_sub_C_le x₀) (by decide)
    · rw [integral_dirac]
      simp [linearForm_fin_one]
  have h0 := hperf (fun _ ↦ 2) (fun _ ↦ 2) rfl (fun _ ↦ Polynomial.X - Polynomial.C x₀) hA
  exact Polynomial.X_sub_C_ne_zero x₀ (congrFun h0 0)

end Witnesses

end Polynomial.MixedMultiple

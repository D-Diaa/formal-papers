/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.Basic
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Coordinate-Slice Finite Blaschke Decomposition and $L^1$ Derivative Identity

This module establishes coordinate-slice polynomial splitting `Complex.mvPolySplit`, resultant
nonvanishing under `IsRelPrime`, almost-everywhere finite Blaschke factorization along
one-dimensional coordinate slices of rational inner functions on $\mathbb{D}^n$, and the exact
$L^1(\mathbb{T})$ Blaschke derivative identity.

## Main declarations

* `Complex.mvPolySplit`, `Complex.polyReflect1D`, `Complex.resultant_mvPolySplit_ne_zero`,
  `Complex.ae_slice_blaschkeProduct_of_isRelPrime`.
* `Complex.integral_norm_deriv_blaschkeProduct_eq_card`,
  `Complex.integral_norm_deriv_blaschkeProduct_radial_le`,
  `Complex.tendsto_integral_norm_deriv_blaschkeProduct`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

private lemma norm_fourier_one_eq_one (θ : AddCircle (1 : ℝ)) :
    ‖fourier (T := 1) (1 : ℤ) θ‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

/-! ### Section 3: Coordinate Splitting, Resultant Coprimality, and Slice Blaschke Factorization -/

section SliceBlaschke

/-- Algebra equivalence isolating variable `k : Fin (m + 1)` as `Polynomial.X` over
`MvPolynomial (Fin m) ℂ`. -/
def mvPolySplit {m : ℕ} (k : Fin (m + 1)) :
    MvPolynomial (Fin (m + 1)) ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin m) ℂ) :=
  (MvPolynomial.renameEquiv ℂ (finSuccEquiv' k)).trans (MvPolynomial.optionEquivLeft ℂ (Fin m))

theorem mvPolySplit_C {m : ℕ} (k : Fin (m + 1)) (c : ℂ) :
    mvPolySplit k (C c) = Polynomial.C (C c) := by simp [mvPolySplit, optionEquivLeft_C]

theorem mvPolySplit_X_self {m : ℕ} (k : Fin (m + 1)) :
    mvPolySplit k (X k) = Polynomial.X := by simp [mvPolySplit]

theorem mvPolySplit_X_succAbove {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    mvPolySplit k (X (k.succAbove j)) = Polynomial.C (X j) := by simp [mvPolySplit]

theorem natDegree_mvPolySplit {m : ℕ} (k : Fin (m + 1)) (p : MvPolynomial (Fin (m + 1)) ℂ) :
    (mvPolySplit k p).natDegree = p.degreeOf k := by
  rw [mvPolySplit, AlgEquiv.trans_apply, natDegree_optionEquivLeft, renameEquiv_apply]
  simpa using degreeOf_rename_of_injective (p := p) (finSuccEquiv' k).injective k

theorem eval_insertNth_eq_eval_map_mvPolySplit {m : ℕ} (k : Fin (m + 1))
    (p : MvPolynomial (Fin (m + 1)) ℂ) (w : ℂ) (z' : Fin m → ℂ) :
    eval (Fin.insertNth k w z') p =
      Polynomial.eval w (Polynomial.map (eval z') (mvPolySplit k p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [mvPolySplit_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, eval_X, hp]
    rcases eq_or_ne i k with rfl | hne
    · simp [mvPolySplit_X_self]
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simp [mvPolySplit_X_succAbove]

/-- Univariate polynomial reflection relative to degree bound `N : ℕ`. -/
def polyReflect1D (N : ℕ) (f : Polynomial ℂ) : Polynomial ℂ :=
  ∑ i ∈ f.support, Polynomial.monomial (N - i) (starRingEnd ℂ (f.coeff i))

theorem polyReflect1D_def (N : ℕ) (f : Polynomial ℂ) :
    polyReflect1D N f =
      ∑ i ∈ f.support, Polynomial.monomial (N - i) (starRingEnd ℂ (f.coeff i)) := by
  rfl

@[simp, grind =]
theorem polyReflect1D_zero (N : ℕ) : polyReflect1D N 0 = 0 := by simp [polyReflect1D]

@[simp, grind =]
theorem polyReflect1D_monomial (N i : ℕ) (c : ℂ) :
    polyReflect1D N (Polynomial.monomial i c) =
      Polynomial.monomial (N - i) (starRingEnd ℂ c) := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · rw [polyReflect1D_def, Polynomial.support_monomial _ hc, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

@[simp, grind =]
theorem polyReflect1D_add (N : ℕ) (f g : Polynomial ℂ) :
    polyReflect1D N (f + g) = polyReflect1D N f + polyReflect1D N g := by
  classical
  have hsub (r : Polynomial ℂ) (hs : r.support ⊆ f.support ∪ g.support) :
      polyReflect1D N r =
        ∑ i ∈ f.support ∪ g.support, Polynomial.monomial (N - i) (starRingEnd ℂ (r.coeff i)) := by
    rw [polyReflect1D_def]
    refine Finset.sum_subset hs fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi, map_zero]
    ext k; simp
  rw [hsub (f + g) Polynomial.support_add, hsub f Finset.subset_union_left,
    hsub g Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext k; simp [Polynomial.coeff_monomial]

private lemma polyReflect1D_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → Polynomial ℂ) :
    polyReflect1D N (∑ i ∈ s, f i) = ∑ i ∈ s, polyReflect1D N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyReflect1D_add, ih]

theorem polyReflect1D_add_mul {N₁ N₂ : ℕ} {f g : Polynomial ℂ}
    (hf : f.natDegree ≤ N₁) (hg : g.natDegree ≤ N₂) :
    polyReflect1D (N₁ + N₂) (f * g) = polyReflect1D N₁ f * polyReflect1D N₂ g := by
  have hmul : f * g = ∑ i ∈ f.support, ∑ j ∈ g.support,
      Polynomial.monomial i (f.coeff i) * Polynomial.monomial j (g.coeff j) := by
    conv_lhs => rw [f.as_sum_support, g.as_sum_support, Finset.sum_mul_sum]
  rw [hmul, polyReflect1D_sum, polyReflect1D_def, polyReflect1D_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [polyReflect1D_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := (Polynomial.le_natDegree_of_mem_supp i hi).trans hf
  have := (Polynomial.le_natDegree_of_mem_supp j hj).trans hg
  rw [Polynomial.monomial_mul_monomial, polyReflect1D_monomial, Polynomial.monomial_mul_monomial,
    map_mul, show N₁ + N₂ - (i + j) = (N₁ - i) + (N₂ - j) by omega]

theorem polyReflect1D_C (c : ℂ) :
    polyReflect1D 0 (Polynomial.C c) = Polynomial.C (starRingEnd ℂ c) := by
  rw [← Polynomial.monomial_zero_left, polyReflect1D_monomial, Nat.sub_zero,
    Polynomial.monomial_zero_left]

theorem polyReflect1D_one (N : ℕ) : polyReflect1D N 1 = Polynomial.X ^ N := by
  rw [← Polynomial.C_1, ← Polynomial.monomial_zero_left, polyReflect1D_monomial, map_one,
    Nat.sub_zero, Polynomial.X_pow_eq_monomial]

theorem polyReflect1D_X_sub_C (α : ℂ) :
    polyReflect1D 1 (Polynomial.X - Polynomial.C α) =
      1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X := by
  rw [sub_eq_add_neg, polyReflect1D_add, ← Polynomial.monomial_one_one_eq_X, polyReflect1D_monomial,
    Nat.sub_self, map_one, Polynomial.monomial_zero_left, Polynomial.C_1, ← Polynomial.C_neg,
    ← Polynomial.monomial_zero_left, polyReflect1D_monomial, Nat.sub_zero, map_neg]
  ext k; rcases k with _ | _ | k <;> simp [Polynomial.coeff_monomial]; ring

private lemma map_mvPolySplit_mvPolyReflect_torus {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) {ζ' : Fin m → ℂ} (hζ' : ∀ j, ‖ζ' j‖ = 1) :
    Polynomial.map (eval ζ') (mvPolySplit k (mvPolyReflect d p)) =
      Polynomial.C (∏ j : Fin m, ζ' j ^ d (k.succAbove j)) *
        polyReflect1D (d k) (Polynomial.map (eval ζ') (mvPolySplit k p)) := by
  have hζ'ne : ∀ j, ζ' j ≠ 0 := fun j ↦ norm_ne_zero_iff.mp (by rw [hζ' j]; exact one_ne_zero)
  have hζ'inv : ∀ j, starRingEnd ℂ (ζ' j) = (ζ' j)⁻¹ := fun j ↦ eq_inv_of_mul_eq_one_right <| by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ' j, one_pow, Complex.ofReal_one]
  apply Polynomial.funext; intro w
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← eval_insertNth_eq_eval_map_mvPolySplit]
  conv_lhs => rw [p.as_sum, mvPolyReflect_sum, map_sum]
  conv_rhs =>
    rw [p.as_sum, map_sum (mvPolySplit k), Polynomial.map_sum, polyReflect1D_sum,
      show ∀ (s : Finset (Fin (m + 1) →₀ ℕ)) (f : (Fin (m + 1) →₀ ℕ) → Polynomial ℂ),
        Polynomial.eval w (∑ α ∈ s, f α) = ∑ α ∈ s, Polynomial.eval w (f α) from
        fun s f ↦ map_sum (Polynomial.evalRingHom w) f s,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαd : ∀ j, α j ≤ d j := fun j ↦ (monomial_le_degreeOf j hα).trans (hd j)
  have hmon_map : Polynomial.map (eval ζ') (mvPolySplit k (monomial α (p.coeff α))) =
      Polynomial.monomial (α k) (p.coeff α * ∏ j : Fin m, ζ' j ^ α (k.succAbove j)) := by
    apply Polynomial.funext; intro u
    rw [← eval_insertNth_eq_eval_map_mvPolySplit, eval_monomial, Polynomial.eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove]; ring
  rw [hmon_map, polyReflect1D_monomial, Polynomial.eval_monomial, mvPolyReflect_monomial,
    eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same]
  simp only [mvPolyReflectExp_apply, Fin.insertNth_apply_succAbove, map_mul, map_prod, map_pow]
  have hprod : (∏ j : Fin m, ζ' j ^ d (k.succAbove j)) *
      ∏ j : Fin m, (starRingEnd ℂ (ζ' j)) ^ α (k.succAbove j) =
      ∏ j : Fin m, ζ' j ^ (d (k.succAbove j) - α (k.succAbove j)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [hζ'inv j, inv_pow, ← div_eq_mul_inv, pow_sub₀ _ (hζ'ne j) (hαd (k.succAbove j)),
        div_eq_mul_inv]
  rw [← hprod]; ring

private lemma isCoprime_map_fractionRing_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {P Q : Polynomial R} (hrel : IsRelPrime P Q) :
    IsCoprime (P.map (algebraMap R (FractionRing R)))
      (Q.map (algebraMap R (FractionRing R))) := by
  classical
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  by_contra hnot
  let G := EuclideanDomain.gcd (P.map ι) (Q.map ι)
  have hG_not_unit : ¬ IsUnit G := fun hu ↦ by
    have hab : G = P.map ι * EuclideanDomain.gcdA (P.map ι) (Q.map ι) +
        Q.map ι * EuclideanDomain.gcdB (P.map ι) (Q.map ι) :=
      EuclideanDomain.gcd_eq_gcd_ab (P.map ι) (Q.map ι)
    let a := EuclideanDomain.gcdA (P.map ι) (Q.map ι)
    let b := EuclideanDomain.gcdB (P.map ι) (Q.map ι)
    obtain ⟨u_inv, hu_inv⟩ := hu.exists_right_inv
    exact hnot ⟨a * u_inv, b * u_inv, by
      calc a * u_inv * P.map ι + b * u_inv * Q.map ι
          = (P.map ι * a + Q.map ι * b) * u_inv := by ring
        _ = G * u_inv := by rw [← hab]
        _ = 1 := hu_inv⟩
  by_cases hG0 : G = 0
  · have hP : P = 0 := Polynomial.map_injective ι hι (by
      simpa using zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_left (P.map ι) (Q.map ι)))
    have hQ : Q = 0 := Polynomial.map_injective ι hι (by
      simpa using zero_dvd_iff.mp (hG0 ▸ EuclideanDomain.gcd_dvd_right (P.map ι) (Q.map ι)))
    subst hP; subst hQ; exact Polynomial.not_isUnit_X (hrel (dvd_zero _) (dvd_zero _))
  have hG_deg : 0 < G.natDegree := Nat.pos_iff_ne_zero.mpr fun hdeg0 ↦
    hG_not_unit (Polynomial.isUnit_iff.mpr ⟨G.coeff 0,
      Ne.isUnit (fun h0 ↦ hG0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero])),
      (Polynomial.eq_C_of_natDegree_eq_zero hdeg0).symm⟩)
  obtain ⟨U, hU⟩ := EuclideanDomain.gcd_dvd_left (P.map ι) (Q.map ι)
  obtain ⟨V, hV⟩ := EuclideanDomain.gcd_dvd_right (P.map ι) (Q.map ι)
  obtain ⟨cG, hcG_mem, hcG⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) G
  obtain ⟨cU, hcU_mem, hcU⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) U
  obtain ⟨cV, hcV_mem, hcV⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) V
  let d := IsLocalization.integerNormalization (nonZeroDivisors R) G
  let u := IsLocalization.integerNormalization (nonZeroDivisors R) U
  let v := IsLocalization.integerNormalization (nonZeroDivisors R) V
  have hcG_ne : (cG : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcG_mem
  have hcU_ne : (cU : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcU_mem
  have hcV_ne : (cV : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hcV_mem
  have halg (r : R) (f : Polynomial K) : r • f = Polynomial.C (ι r) * f := by
    ext i; simp [Algebra.smul_def, ι]
  rw [halg] at hcG hcU hcV
  have hdP : d * u = Polynomial.C (cG * cU) * P := Polynomial.map_injective ι hι <| by
    rw [Polynomial.map_mul, hcG, hcU, Polynomial.map_mul, Polynomial.map_C, map_mul,
      Polynomial.C_mul]
    calc (Polynomial.C (ι cG) * G) * (Polynomial.C (ι cU) * U)
        = (Polynomial.C (ι cG) * Polynomial.C (ι cU)) * (G * U) := by ring
      _ = Polynomial.C (ι cG) * Polynomial.C (ι cU) * P.map ι := by rw [← hU]
  have hdQ : d * v = Polynomial.C (cG * cV) * Q := Polynomial.map_injective ι hι <| by
    rw [Polynomial.map_mul, hcG, hcV, Polynomial.map_mul, Polynomial.map_C, map_mul,
      Polynomial.C_mul]
    calc (Polynomial.C (ι cG) * G) * (Polynomial.C (ι cV) * V)
        = (Polynomial.C (ι cG) * Polynomial.C (ι cV)) * (G * V) := by ring
      _ = Polynomial.C (ι cG) * Polynomial.C (ι cV) * Q.map ι := by rw [← hV]
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    rcases mul_eq_zero.mp (by
      rw [← hcG, show IsLocalization.integerNormalization (nonZeroDivisors R) G = d from rfl,
        hd0, Polynomial.map_zero] : Polynomial.C (ι cG) * G = 0) with hC0 | hG0'
    · exact hcG_ne (hι (by simpa using congrArg (fun p : Polynomial K ↦ p.coeff 0) hC0))
    · exact hG0 hG0'
  have hd_deg : 0 < d.natDegree := by
    have hιc : ι cG ≠ 0 := fun h0 ↦ hcG_ne (hι (by simpa using h0))
    rw [← Polynomial.natDegree_map_eq_of_injective hι, hcG, Polynomial.natDegree_C_mul hιc]
    exact hG_deg
  obtain ⟨w, hw_prime, u0, hu0⟩ := UniqueFactorizationMonoid.exists_prime_factors d hd_ne
  have hex_pos : ∃ p_fac ∈ w, 0 < p_fac.natDegree := by
    by_contra! hall
    have hprod0 : (u0 : Polynomial R).natDegree = 0 := by
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (Units.isUnit u0)
      rw [← hr, Polynomial.natDegree_C]
    have hmult0 : ∀ m : Multiset (Polynomial R),
        (∀ p_fac ∈ m, p_fac ≠ 0 ∧ p_fac.natDegree ≤ 0) → m.prod.natDegree = 0 := fun m hm ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.prod_cons]
        have ha := hm a (Multiset.mem_cons_self a s)
        have hs := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)
        by_cases hs0 : s.prod = 0
        · simp [hs0]
        · rw [Polynomial.natDegree_mul ha.1 hs0, hs]; omega
    have hw0 := hmult0 w fun p_fac hp ↦ ⟨(hw_prime p_fac hp).ne_zero, hall p_fac hp⟩
    have hd0 : d.natDegree = 0 := by
      rw [← hu0]
      by_cases hmp0 : w.prod = 0
      · simp [hmp0]
      · rw [Polynomial.natDegree_mul hmp0 u0.ne_zero, hw0, hprod0]
    omega
  obtain ⟨p_fac, hpfw, hpf_deg⟩ := hex_pos
  have hpf_prime : Prime p_fac := hw_prime p_fac hpfw
  have hpf_dvd_d : p_fac ∣ d := hu0 ▸ dvd_mul_of_dvd_left (Multiset.dvd_prod hpfw) _
  have dvd_of_clear (c₁ : R) (hc₁ : c₁ ≠ 0) {F A : Polynomial R}
      (hdF : d * A = Polynomial.C c₁ * F) : p_fac ∣ F :=
    (hpf_prime.dvd_or_dvd (hpf_dvd_d.trans ⟨A, hdF.symm⟩)).resolve_left fun hC ↦ by
      have := Polynomial.natDegree_le_of_dvd hC (Polynomial.C_ne_zero.mpr hc₁)
      rw [Polynomial.natDegree_C] at this; omega
  exact hpf_prime.not_isUnit (hrel (dvd_of_clear _ (mul_ne_zero hcG_ne hcU_ne) hdP)
    (dvd_of_clear _ (mul_ne_zero hcG_ne hcV_ne) hdQ))

/-- Under `IsRelPrime p q`, the resultant of `mvPolySplit k p` and `mvPolySplit k q` is nonzero
in `MvPolynomial (Fin m) ℂ`. -/
theorem resultant_mvPolySplit_ne_zero {m : ℕ} (k : Fin (m + 1))
    {p q : MvPolynomial (Fin (m + 1)) ℂ} (hrel : IsRelPrime p q) :
    Polynomial.resultant (mvPolySplit k p) (mvPolySplit k q) ≠ 0 := by
  let R := MvPolynomial (Fin m) ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  have hrelPQ : IsRelPrime (mvPolySplit k p) (mvPolySplit k q) := fun r hrp hrq ↦ by
    have hrp' := map_dvd (mvPolySplit k).symm hrp
    have hrq' := map_dvd (mvPolySplit k).symm hrq
    rw [(mvPolySplit k).symm_apply_apply] at hrp' hrq'
    have h1 := hrel hrp' hrq'
    simpa using (MulEquiv.isUnit_map (mvPolySplit k).toRingEquiv.toMulEquiv).mpr h1
  have hres_ne := Polynomial.resultant_ne_zero _ _ (isCoprime_map_fractionRing_of_isRelPrime hrelPQ)
  intro hres0
  apply hres_ne
  rw [Polynomial.natDegree_map_eq_of_injective hι, Polynomial.natDegree_map_eq_of_injective hι,
    Polynomial.resultant_map_map, hres0, map_zero]

private lemma slice_blaschkeProduct_of_coprime {N : ℕ} {f : Polynomial ℂ} (hf_deg : f.natDegree ≤ N)
    (hf_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Polynomial.eval w f ≠ 0) :
    ∃ (u : Circle) (A : Multiset ℂ), IsUnitDiscBlaschkeZeros A ∧ A.card = N ∧
      ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
        Polynomial.eval w (polyReflect1D N f) / Polynomial.eval w f = blaschkeProduct u A w := by
  classical
  have hf_ne : f ≠ 0 := fun h ↦ hf_closed 0 (mem_closedBall_self zero_le_one) (by simp [h])
  have hlc_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hprod_eq := hsplits.eq_prod_roots
  have hdeg_roots : (f.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod.natDegree =
      f.roots.card := Polynomial.natDegree_multiset_prod_X_sub_C_eq_card f.roots
  have hcard_roots : f.roots.card = f.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hrefl_prod : ∀ s : Multiset ℂ,
      polyReflect1D s.card (s.map fun α ↦ Polynomial.X - Polynomial.C α).prod =
        (s.map fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X).prod := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp [polyReflect1D_one]
    | cons a s ih =>
      rw [Multiset.card_cons, add_comm, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
        Multiset.prod_cons, polyReflect1D_add_mul (Polynomial.natDegree_X_sub_C a).le
          (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card s).le, polyReflect1D_X_sub_C, ih]
  have hrefl_f : polyReflect1D N f =
      Polynomial.X ^ (N - f.natDegree) * Polynomial.C (starRingEnd ℂ f.leadingCoeff) *
        (f.roots.map fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X).prod := by
    have hN_split : N = (N - f.natDegree) + f.roots.card := by omega
    have hmul_prod : f = 1 * (Polynomial.C f.leadingCoeff *
        (f.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod) := by
      rw [one_mul]; exact hprod_eq
    rw [show polyReflect1D N f = polyReflect1D ((N - f.natDegree) + f.roots.card)
        (1 * (Polynomial.C f.leadingCoeff *
          (f.roots.map fun α ↦ Polynomial.X - Polynomial.C α).prod)) by
        rw [← hmul_prod, ← hN_split]]
    rw [polyReflect1D_add_mul (by simp : (1 : Polynomial ℂ).natDegree ≤ N - f.natDegree)
      (by rw [Polynomial.natDegree_C_mul hlc_ne, hdeg_roots]), polyReflect1D_one,
      show f.roots.card = 0 + f.roots.card from (zero_add _).symm,
      polyReflect1D_add_mul (by simp : (Polynomial.C f.leadingCoeff).natDegree ≤ 0) hdeg_roots.le,
      polyReflect1D_C, hrefl_prod]
    ring
  have hroots_gt : ∀ α ∈ f.roots, 1 < ‖α‖ := fun α hα ↦ by
    by_contra! hle
    exact hf_closed α (mem_closedBall_zero_iff.mpr hle) ((Polynomial.mem_roots hf_ne).mp hα)
  have hroots_ne : ∀ α ∈ f.roots, α ≠ 0 := fun α hα ↦
    norm_ne_zero_iff.mp (lt_trans zero_lt_one (hroots_gt α hα)).ne'
  let A_roots : Multiset ℂ := f.roots.map fun α ↦ (starRingEnd ℂ α)⁻¹
  let A : Multiset ℂ := Multiset.replicate (N - f.natDegree) 0 + A_roots
  have hA_zeros : IsUnitDiscBlaschkeZeros A := fun b hb ↦ by
    rcases Multiset.mem_add.mp hb with hb0 | hb1
    · rw [Multiset.eq_of_mem_replicate hb0, norm_zero]; exact zero_lt_one
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hb1
      rw [norm_inv, Complex.norm_conj]; exact inv_lt_one_of_one_lt₀ (hroots_gt α hα)
  have hA_card : A.card = N := by
    simp only [A, A_roots, Multiset.card_add, Multiset.card_replicate, Multiset.card_map,
      hcard_roots]; omega
  let u₀ : ℂ := starRingEnd ℂ f.leadingCoeff / f.leadingCoeff
  have hu₀ : ‖u₀‖ = 1 := by rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hlc_ne)]
  let u_roots : ℂ := (f.roots.map fun α ↦ starRingEnd ℂ α / α).prod
  have hu_roots : ‖u_roots‖ = 1 := by
    dsimp [u_roots]
    have hprod_one : ∀ s : Multiset ℂ, (∀ α ∈ s, α ≠ 0) →
        ‖(s.map fun α ↦ starRingEnd ℂ α / α).prod‖ = 1 := fun s hs ↦ by
      induction s using Multiset.induction_on with
      | empty => simp
      | cons α s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_div, Complex.norm_conj,
          div_self (norm_ne_zero_iff.mpr (hs α (Multiset.mem_cons_self α s))), one_mul]
        exact ih fun β hβ ↦ hs β (Multiset.mem_cons_of_mem hβ)
    exact hprod_one f.roots hroots_ne
  let u : Circle :=
    ⟨u₀ * u_roots, mem_sphere_zero_iff_norm.mpr (by rw [norm_mul, hu₀, hu_roots, mul_one])⟩
  refine ⟨u, A, hA_zeros, hA_card, fun w hw ↦ ?_⟩
  have hfac : ∀ α ∈ f.roots,
      (1 - starRingEnd ℂ α * w) / (w - α) =
        (starRingEnd ℂ α / α) * blaschkeFactor ((starRingEnd ℂ α)⁻¹) w := fun α hα ↦ by
    have hα0 := hroots_ne α hα
    have hαc : starRingEnd ℂ α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα0
    have hwa : w - α ≠ 0 := sub_ne_zero.mpr fun heq ↦
      (mem_closedBall_zero_iff.mp hw).not_gt (heq ▸ hroots_gt α hα)
    have hden : 1 - starRingEnd ℂ ((starRingEnd ℂ α)⁻¹) * w ≠ 0 := by
      rw [map_inv₀, starRingEnd_self_apply]
      intro h0
      have h1 : α⁻¹ * w = 1 := sub_eq_zero.mp h0 |>.symm
      have hwα : w = α := by calc w = α * (α⁻¹ * w) := by field_simp [hα0]
        _ = α := by rw [h1, mul_one]
      exact (mem_closedBall_zero_iff.mp hw).not_gt (hwα ▸ hroots_gt α hα)
    have hden' : 1 - α⁻¹ * w ≠ 0 := by simpa only [map_inv₀, starRingEnd_self_apply] using hden
    rw [blaschkeFactor_def, map_inv₀, starRingEnd_self_apply, div_mul_div_comm]
    rw [div_eq_div_iff hwa (mul_ne_zero hα0 hden')]
    field_simp [hα0]
    ring
  have hprod_fac : ∀ s : Multiset ℂ, (∀ α ∈ s, α ∈ f.roots) →
      (s.map fun α ↦ 1 - starRingEnd ℂ α * w).prod / (s.map fun α ↦ w - α).prod =
        (s.map fun α ↦ starRingEnd ℂ α / α).prod *
          ((s.map fun α ↦ (starRingEnd ℂ α)⁻¹).map fun b ↦ blaschkeFactor b w).prod := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons,
        Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_cons,
        Multiset.prod_cons, ← div_mul_div_comm,
        hfac a (hs a (Multiset.mem_cons_self a s)),
        ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
      ring
  have hnum : Polynomial.eval w (polyReflect1D N f) =
      w ^ (N - f.natDegree) * starRingEnd ℂ f.leadingCoeff *
        (f.roots.map fun α ↦ 1 - starRingEnd ℂ α * w).prod := by
    rw [hrefl_f, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map]
  have hden : Polynomial.eval w f =
      f.leadingCoeff * (f.roots.map fun α ↦ w - α).prod := by
    conv_lhs => rw [hprod_eq]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod]
    simp [Multiset.map_map]
  have hu_coe : (u : ℂ) = u₀ * u_roots := rfl
  rw [hnum, hden, blaschkeProduct_def, hu_coe,
    show (w ^ (N - f.natDegree) * starRingEnd ℂ f.leadingCoeff *
        (f.roots.map fun α ↦ 1 - starRingEnd ℂ α * w).prod) /
        (f.leadingCoeff * (f.roots.map fun α ↦ w - α).prod) =
      w ^ (N - f.natDegree) * (starRingEnd ℂ f.leadingCoeff / f.leadingCoeff) *
        ((f.roots.map fun α ↦ 1 - starRingEnd ℂ α * w).prod /
          (f.roots.map fun α ↦ w - α).prod) by ring,
    hprod_fac f.roots (fun _ h ↦ h)]
  simp only [A, A_roots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, blaschkeFactor_zero, u₀, u_roots]
  ring

/-- **Generic-slice finite Blaschke decomposition**: if `p` is nonvanishing on $\mathbb{D}^{m+1}$,
`∀ j, p.degreeOf j ≤ d j`, and `IsRelPrime p (mvPolyReflect d p)`, then for
`polydiscTorusMeasure m`-almost every `θ' : Fin m → AddCircle 1`, the slice rational function
in variable `k` extends holomorphically across $\overline{\mathbb{D}}$ and agrees on
$\overline{\mathbb{D}}$ with a finite Blaschke product of exact degree `d k`. -/
theorem ae_slice_blaschkeProduct_of_isRelPrime {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j)
    (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (c : Circle) :
    ∀ᵐ θ' ∂polydiscTorusMeasure m,
      ∃ (u : Circle) (A : Multiset ℂ),
        (∀ w ∈ Metric.closedBall (0 : ℂ) 1,
          eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p ≠ 0) ∧
        IsUnitDiscBlaschkeZeros A ∧ A.card = d k ∧
        ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
          (c : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ'))
            (mvPolyReflect d p) /
            eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p =
              blaschkeProduct u A w := by
  let q := mvPolyReflect d p
  let P := mvPolySplit k p
  let Q := mvPolySplit k q
  have hp_ne : p ≠ 0 := fun h ↦ hp_nz 0 (zero_mem_unitPolydisc _) (by simp [h])
  have hq_ne : q ≠ 0 := fun h ↦ hp_ne ((mvPolyReflect_eq_zero_iff hd).mp h)
  have hP_ne : P ≠ 0 := fun h ↦ hp_ne ((mvPolySplit k).injective (by simpa [P] using h))
  have hQ_ne : Q ≠ 0 := fun h ↦ hq_ne ((mvPolySplit k).injective (by simpa [Q] using h))
  have hres_ne : Polynomial.resultant P Q ≠ 0 := resultant_mvPolySplit_ne_zero k hrel
  have hae_ne (r : MvPolynomial (Fin m) ℂ) (hr : r ≠ 0) :
      ∀ᵐ θ' ∂polydiscTorusMeasure m, eval (polydiscRadialPoint (fun _ ↦ 1) θ') r ≠ 0 := by
    rw [ae_iff]; convert polydiscTorusMeasure_setOf_eval_eq_zero hr using 2; ext θ'; simp
  filter_upwards [hae_ne P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP_ne),
    hae_ne Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne),
    hae_ne (Polynomial.resultant P Q) hres_ne] with θ' hP_lc hQ_lc hres_ev
  let ζ' := polydiscRadialPoint (fun _ ↦ 1) θ'
  have hζ' : ∀ j, ‖ζ' j‖ = 1 := norm_polydiscRadialPoint_one m θ'
  let f : Polynomial ℂ := Polynomial.map (eval ζ') P
  let g : Polynomial ℂ := Polynomial.map (eval ζ') Q
  have hf_deg : f.natDegree = P.natDegree := le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hP_lc))
  have hg_deg : g.natDegree = Q.natDegree := le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hQ_lc))
  have hf_lc : f.leadingCoeff = eval ζ' P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hf_deg, Polynomial.coeff_map]; rfl
  have hf_ne : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hf_lc ▸ hP_lc)
  have hcop_fg : IsCoprime f g := by
    have hres_fg : Polynomial.resultant f g ≠ 0 := by
      dsimp [Polynomial.resultant] at hres_ev ⊢
      rw [hf_deg, hg_deg]
      have hm := Polynomial.resultant_map_map (eval ζ') (f := P) (g := Q)
        (m := P.natDegree) (n := Q.natDegree)
      change Polynomial.resultant f g P.natDegree Q.natDegree ≠ 0
      rw [hm]
      exact hres_ev
    exact not_not.mp <| mt (fun hnc ↦ Polynomial.resultant_eq_zero_iff.mpr
      ⟨Or.inl hf_ne, hnc⟩) hres_fg
  have hf_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w f ≠ 0 := by
    let F_seq : ℕ → Polynomial ℂ := fun n ↦
      Polynomial.map (eval ((1 - 1 / ((n : ℝ) + 2)) • ζ')) P
    have hF_nz : ∀ n, ∀ w ∈ Metric.ball (0 : ℂ) 1, Polynomial.eval w (F_seq n) ≠ 0 :=
        fun n w hw ↦ by
      dsimp [F_seq]
      rw [← eval_insertNth_eq_eval_map_mvPolySplit]
      refine hp_nz _ (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
      rcases eq_or_ne i k with hik | hne
      · rw [hik, Fin.insertNth_apply_same]; exact mem_ball_zero_iff.mp hw
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        have hk2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
          have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hk2.le
          linarith
        have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hk2]
        rw [Fin.insertNth_apply_succAbove]
        dsimp only [Pi.smul_apply]
        rw [norm_smul, Real.norm_of_nonneg hnn, hζ' j, mul_one]
        exact hlt1
    have hconv_unif : ∀ K ⊆ Metric.ball (0 : ℂ) 1, IsCompact K →
        TendstoUniformlyOn (fun n w ↦ Polynomial.eval w (F_seq n))
          (fun w ↦ Polynomial.eval w f) atTop K := fun K _ hK ↦ by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by dsimp; push_cast; rw [one_div]; ring
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hrad : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) • ζ') atTop (𝓝 ζ') :=
        tendsto_pi_nhds.mpr fun j ↦ by simpa using h1.smul_const (ζ' j)
      let Φ : (Fin m → ℂ) × ℂ → ℂ := fun pair ↦ eval (Fin.insertNth k pair.2 pair.1) p
      have hΦ_cont : Continuous Φ := p.continuous_eval.comp (continuous_pi fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using continuous_snd
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove]
          fun_prop)
      have hbox : IsCompact ((Metric.closedBall ζ' 1) ×ˢ K) :=
        (isCompact_closedBall ζ' 1).prod hK
      have huc := hbox.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_unif⟩ := huc ε hε
      have hev : ∀ᶠ n : ℕ in atTop, dist ((1 - 1 / ((n : ℝ) + 2)) • ζ') ζ' < min δ 1 :=
        hrad.eventually (Metric.ball_mem_nhds ζ' (lt_min hδ zero_lt_one))
      filter_upwards [hev] with n hn w hw
      have hdist_le : ((1 - 1 / ((n : ℝ) + 2)) • ζ') ∈ Metric.closedBall ζ' 1 :=
        (hn.trans_le (min_le_right _ _)).le
      have hdist_prod : dist (((1 - 1 / ((n : ℝ) + 2)) • ζ'), w) (ζ', w) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hn.trans_le (min_le_left _ _)
      have heq_f : Polynomial.eval w f = Φ (ζ', w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w ζ').symm
      have heq_Fn : Polynomial.eval w (F_seq n) = Φ (((1 - 1 / ((n : ℝ) + 2)) • ζ'), w) :=
        (eval_insertNth_eq_eval_map_mvPolySplit k p w _).symm
      rw [heq_f, heq_Fn, dist_comm]
      exact hδ_unif _ ⟨hdist_le, hw⟩ _ ⟨mem_closedBall_self zero_le_one, hw⟩ hdist_prod
    have hhur := Complex.hurwitz_of_tendstoUniformlyOn_isCompact isOpen_ball
      (convex_ball _ _).isPreconnected
      (Eventually.of_forall fun n ↦ (F_seq n).differentiable.differentiableOn)
      hconv_unif (Frequently.of_forall hF_nz)
    rcases hhur with hok | hall0
    · exact hok
    · exfalso; apply hf_ne
      have hinf : (Metric.ball (0 : ℂ) 1).Infinite :=
        ((Set.Ioo_infinite zero_lt_one).image Complex.ofReal_injective.injOn).mono <| by
          rintro _ ⟨t, ht, rfl⟩
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          exact ht.2
      have hroots : {w : ℂ | f.IsRoot w}.Infinite := hinf.mono fun w hw ↦ by
        simp [Polynomial.IsRoot.def, hall0 w hw]
      exact Polynomial.eq_zero_of_infinite_isRoot f hroots
  have hf_closed : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, Polynomial.eval w f ≠ 0 := fun w hw ↦ by
    rcases (mem_closedBall_zero_iff.mp hw).lt_or_eq with hlt | heq
    · exact hf_ball w (mem_ball_zero_iff.mpr hlt)
    · intro hf0
      have hg0 : Polynomial.eval w g = 0 := by
        dsimp [g, Q, q]
        rw [← eval_insertNth_eq_eval_map_mvPolySplit]
        have hunit : ∀ j, ‖Fin.insertNth (α := fun _ ↦ ℂ) k w ζ' j‖ = 1 := fun j ↦ by
          rcases eq_or_ne j k with hjk | hne
          · rw [hjk, Fin.insertNth_apply_same]; exact heq
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
            rw [Fin.insertNth_apply_succAbove]; exact hζ' i
        rw [eval_mvPolyReflect_eq_zero_iff_unit hd hunit, eval_insertNth_eq_eval_map_mvPolySplit]
        exact hf0
      obtain ⟨a, b, hab⟩ := hcop_fg
      have hev := congrArg (Polynomial.eval w) hab
      simp [hf0, hg0] at hev
  have hf_deg_le : f.natDegree ≤ d k := by
    rw [hf_deg, natDegree_mvPolySplit]; exact hd k
  obtain ⟨u₀, A, hA_zeros, hA_card, hbl⟩ := slice_blaschkeProduct_of_coprime hf_deg_le hf_closed
  let uc_prod : Circle := ⟨(c : ℂ) * ∏ j : Fin m, ζ' j ^ d (k.succAbove j),
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ by rw [norm_pow, hζ' j, one_pow])⟩
  refine ⟨uc_prod * u₀, A, fun w hw ↦ ?_, hA_zeros, hA_card, fun w hw ↦ ?_⟩
  · rw [eval_insertNth_eq_eval_map_mvPolySplit]; exact hf_closed w hw
  · rw [eval_insertNth_eq_eval_map_mvPolySplit, eval_insertNth_eq_eval_map_mvPolySplit]
    have hg_eq : Polynomial.eval w g = (∏ j : Fin m, ζ' j ^ d (k.succAbove j)) *
        Polynomial.eval w (polyReflect1D (d k) f) := by
      dsimp [g, q, Q, f, P]
      rw [map_mvPolySplit_mvPolyReflect_torus k hd hζ', Polynomial.eval_mul, Polynomial.eval_C]
    have huc_coe : ((uc_prod * u₀ : Circle) : ℂ) =
        (c : ℂ) * (∏ j : Fin m, ζ' j ^ d (k.succAbove j)) * (u₀ : ℂ) := rfl
    calc (c : ℂ) * Polynomial.eval w g / Polynomial.eval w f
        = ((c : ℂ) * (∏ j : Fin m, ζ' j ^ d (k.succAbove j))) *
            (Polynomial.eval w (polyReflect1D (d k) f) / Polynomial.eval w f) := by
          rw [hg_eq]; ring
      _ = ((c : ℂ) * (∏ j : Fin m, ζ' j ^ d (k.succAbove j))) * blaschkeProduct u₀ A w := by
          rw [hbl w hw]
      _ = blaschkeProduct (uc_prod * u₀) A w := by
          rw [blaschkeProduct_def, blaschkeProduct_def, huc_coe]; ring

end SliceBlaschke

/-! ### Section 4: One-Dimensional Blaschke Derivative $L^1$ Identity -/

section BlaschkeDerivL1

private lemma hasDerivAt_blaschkeFactor {a z : ℂ} (hden : 1 - starRingEnd ℂ a * z ≠ 0) :
    HasDerivAt (blaschkeFactor a)
      ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) z := by
  have hd1 : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - starRingEnd ℂ a * w) (-starRingEnd ℂ a) z := by
    simpa using ((hasDerivAt_id z).const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hq := hd1.div hd2 hden
  rw [show blaschkeFactor a = fun w ↦ (w - a) / (1 - starRingEnd ℂ a * w) from
    funext (blaschkeFactor_def a)]
  convert hq using 1
  have hns : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2
      = (1 - a * starRingEnd ℂ a) / (1 - starRingEnd ℂ a * z) ^ 2 := by rw [hns]
    _ = (1 * (1 - starRingEnd ℂ a * z) - (z - a) * (-starRingEnd ℂ a)) /
          (1 - starRingEnd ℂ a * z) ^ 2 := by ring

private lemma mul_deriv_blaschkeFactor_div_eq_poissonKernel {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z * deriv (blaschkeFactor a) z / blaschkeFactor a z = (poissonKernel 0 a z : ℂ) := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz1]; exact one_ne_zero)
  have hden : 1 - starRingEnd ℂ a * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz1.le ha
  have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ ha.ne (h ▸ hz1)
  have hb0 : blaschkeFactor a z ≠ 0 := div_ne_zero hza hden
  rw [(hasDerivAt_blaschkeFactor hden).deriv, blaschkeFactor_def, poissonKernel_def]
  have hz_conj : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one]
  have hnorm_za : (z - a) * (1 - starRingEnd ℂ a * z) = z * ((‖z - a‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : 1 - starRingEnd ℂ a * z = z * starRingEnd ℂ (z - a) := by
      calc 1 - starRingEnd ℂ a * z = z * starRingEnd ℂ z - z * starRingEnd ℂ a := by
              rw [hz_conj]; ring
        _ = z * starRingEnd ℂ (z - a) := by rw [map_sub, mul_sub]
    rw [hmul, ← mul_assoc, mul_comm (z - a) z, mul_assoc, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  simp only [sub_zero, hz1, one_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
  calc z * ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (1 - starRingEnd ℂ a * z) ^ 2) /
        ((z - a) / (1 - starRingEnd ℂ a * z))
      = z * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / ((z - a) * (1 - starRingEnd ℂ a * z)) := by
          field_simp [hden, hza]
    _ = z * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / (z * ((‖z - a‖ ^ 2 : ℝ) : ℂ)) := by rw [hnorm_za]
    _ = (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) / ((‖z - a‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_div_mul_left _ _ hz0]

private lemma mul_deriv_blaschkeProduct_div_eq_sum_poissonKernel (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    z * deriv (blaschkeProduct u A) z / blaschkeProduct u A z =
      (((A.map fun a ↦ poissonKernel 0 a z).sum : ℝ) : ℂ) := by
  induction A using Multiset.induction_on with
  | empty =>
    have heq : blaschkeProduct u 0 = fun _ ↦ (u : ℂ) := funext (blaschkeProduct_zero u)
    simp [heq]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    have ha := hA.1
    have hs := hA.2
    have hfa_diff : DifferentiableAt ℂ (blaschkeFactor a) z :=
      (analyticOnNhd_blaschkeFactor a z (fun h ↦
        TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_sphere_zero_iff_norm.mp hz).le ha (by rw [h, sub_self]))).differentiableAt
    have hBs_diff : DifferentiableAt ℂ (blaschkeProduct u s) z :=
      differentiableAt_blaschkeProduct_of_mem_closedBall u hs (sphere_subset_closedBall hz)
    have hfa_ne : blaschkeFactor a z ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_blaschkeFactor_eq_one ha hz]; exact one_ne_zero
    have hBs_ne : blaschkeProduct u s z ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_blaschkeProduct_eq_one u hs hz]; exact one_ne_zero
    have hcons : blaschkeProduct u (a ::ₘ s) = blaschkeFactor a * blaschkeProduct u s :=
      funext (blaschkeProduct_cons u a s)
    rw [hcons, (hfa_diff.hasDerivAt.mul hBs_diff.hasDerivAt).deriv, Multiset.map_cons,
      Multiset.sum_cons, Complex.ofReal_add]
    have heq : z * (deriv (blaschkeFactor a) z * blaschkeProduct u s z +
        blaschkeFactor a z * deriv (blaschkeProduct u s) z) /
        ((blaschkeFactor a * blaschkeProduct u s) z) =
        z * deriv (blaschkeFactor a) z / blaschkeFactor a z +
          z * deriv (blaschkeProduct u s) z / blaschkeProduct u s z := by
      dsimp only [Pi.mul_apply]; field_simp [hfa_ne, hBs_ne]
    rw [heq, mul_deriv_blaschkeFactor_div_eq_poissonKernel ha hz, ih hs]

/-- Pointwise norm of the boundary derivative of a finite Blaschke product on $S^1$. -/
theorem norm_deriv_blaschkeProduct_on_sphere (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    ‖deriv (blaschkeProduct u A) z‖ = (A.map fun a ↦ poissonKernel 0 a z).sum := by
  have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hB1 : ‖blaschkeProduct u A z‖ = 1 := norm_blaschkeProduct_eq_one u hA hz
  have hnn : 0 ≤ (A.map fun a ↦ poissonKernel 0 a z).sum := Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    exact TauCeti.poissonKernel_nonneg (by simpa [hz1] using (hA a ha).le)
  have heq := congrArg norm (mul_deriv_blaschkeProduct_div_eq_sum_poissonKernel u hA hz)
  rw [norm_div, norm_mul, hz1, one_mul, hB1, div_one, Complex.norm_real,
    Real.norm_of_nonneg hnn] at heq
  exact heq

/-- **Boundary $L^1$ derivative identity for finite Blaschke products**:
$\int_{\mathbb{T}} |B_{u, A}'(e^{2\pi i \theta})| \, d\theta = \mathrm{card}(A)$. -/
theorem integral_norm_deriv_blaschkeProduct_eq_card (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    (∫ θ : AddCircle (1 : ℝ), ‖deriv (blaschkeProduct u A) (fourier (T := 1) (1 : ℤ) θ)‖
      ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) = (A.card : ℝ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hparam : (fun θ : AddCircle (1 : ℝ) ↦
      ‖deriv (blaschkeProduct u A) (fourier (T := 1) (1 : ℤ) θ)‖) =
      fun θ ↦ (A.map fun a ↦ poissonKernel 0 a ((1 : ℝ) * (AddCircle.toCircle θ : ℂ) + 0)).sum := by
    funext θ
    have hpt : (1 : ℝ) * (AddCircle.toCircle θ : ℂ) + 0 = fourier (T := 1) (1 : ℤ) θ := by
      rw [fourier_apply]; simp
    rw [hpt]
    exact norm_deriv_blaschkeProduct_on_sphere u hA
      (mem_sphere_zero_iff_norm.mpr (norm_fourier_one_eq_one θ))
  rw [hparam, AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ))
    (fun z ↦ (A.map fun a ↦ poissonKernel 0 a z).sum) 0 1]
  clear hparam
  induction A using Multiset.induction_on with
  | empty =>
    rw [show (fun z : ℂ ↦ (Multiset.map (fun a ↦ poissonKernel 0 a z) 0).sum) = fun _ ↦ 0 from
      rfl, Real.circleAverage_const, Multiset.card_zero, Nat.cast_zero]
  | cons a s ih =>
    rw [isUnitDiscBlaschkeZeros_cons] at hA
    have ha : a ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hA.1
    have hsphere : Metric.sphere (0 : ℂ) |(1 : ℝ)| = Metric.sphere (0 : ℂ) 1 := by rw [abs_one]
    have hca : CircleIntegrable (poissonKernel 0 a) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one ?_
      rw [← hsphere]
      exact TauCeti.continuousOn_poissonKernel (c := 0) (w := a) (s := Metric.sphere 0 |(1 : ℝ)|)
        (by simp [hA.1.ne])
    have hs_zeros : IsUnitDiscBlaschkeZeros s := hA.2
    have hcs : CircleIntegrable (fun z ↦ (s.map fun b ↦ poissonKernel 0 b z).sum) 0 1 := by
      have hcont : ContinuousOn (fun z ↦ (s.map fun b ↦ poissonKernel 0 b z).sum)
          (Metric.sphere 0 |(1 : ℝ)|) := by
        clear hca ha hA ih
        induction s using Multiset.induction_on with
        | empty => simpa using continuousOn_const
        | cons b t iht =>
          simp_rw [Multiset.map_cons, Multiset.sum_cons]
          have hb := hs_zeros b (Multiset.mem_cons_self b t)
          exact (TauCeti.continuousOn_poissonKernel (c := 0) (w := b)
            (s := Metric.sphere 0 |(1 : ℝ)|) (by simp [hb.ne])).add
            (iht (fun x hx ↦ hs_zeros x (Multiset.mem_cons_of_mem hx)))
      exact (hsphere ▸ hcont).circleIntegrable zero_le_one
    have hsum : (fun z ↦ ((a ::ₘ s).map fun b ↦ poissonKernel 0 b z).sum) =
        poissonKernel 0 a + fun z ↦ (s.map fun b ↦ poissonKernel 0 b z).sum := by
      funext z; simp
    rw [hsum, Real.circleAverage_add hca hcs]
    have hpk1 : Real.circleAverage (poissonKernel 0 a) 0 1 = 1 := by
      simpa using TauCeti.circleAverage_poissonKernel (c := 0) (R := (1 : ℝ)) (by rwa [abs_one])
    rw [hpk1, ih hs_zeros, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

private lemma poissonKernel_radial_comm {r : ℝ} {ζ η : ℂ} (hζ : ‖ζ‖ = 1) (hη : ‖η‖ = 1) :
    poissonKernel 0 ((r : ℂ) * ζ) η = poissonKernel 0 ((r : ℂ) * η) ζ := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ, hη,
    mul_one, sq_abs]
  congr 1
  have hsq (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖u - (r : ℂ) * v‖ ^ 2 = 1 + r ^ 2 - 2 * r * (u * starRingEnd ℂ v).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hu, one_pow,
      Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hv, one_pow, mul_one,
      ← sq]
    simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [hsq η ζ hη hζ, hsq ζ η hζ hη]
  have hre : (η * starRingEnd ℂ ζ).re = (ζ * starRingEnd ℂ η).re := by
    rw [← Complex.conj_re (ζ * starRingEnd ℂ η), map_mul, starRingEnd_self_apply, mul_comm]
  rw [hre]

theorem integral_norm_deriv_blaschkeProduct_radial_le (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    (∫ θ : AddCircle (1 : ℝ),
        ‖deriv (blaschkeProduct u A) ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ)‖
        ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ≤ (A.card : ℝ) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : ℂ → ℂ := deriv (blaschkeProduct u A)
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1) := by
    obtain ⟨U, hU_open, hU_sub, hU_an⟩ : ∃ U, IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
        AnalyticOnNhd ℂ (blaschkeProduct u A) U :=
      ⟨{z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1}, isOpen_setOf_conj_mul_ne_one A,
        closedBall_subset_setOf_conj_mul_ne_one hA, analyticOnNhd_blaschkeProduct u A⟩
    exact (hU_an.deriv.mono hU_sub)
  have hF_diff : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hF_an.differentiableOn
  have hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) := hF_an.continuousOn
  have hpt (θ : AddCircle (1 : ℝ)) :
      ‖F ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ)‖ ≤
        ∫ η : AddCircle (1 : ℝ),
          poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ) (fourier (T := 1) (1 : ℤ) η) *
            ‖F (fourier (T := 1) (1 : ℤ) η)‖ ∂AddCircle.haarAddCircle := by
    have hw : (r : ℂ) * fourier (T := 1) (1 : ℤ) θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_fourier_one_eq_one, mul_one]; exact hr.2
    have hpois := hF_diff.circleAverage_poissonKernel_smul hw
    rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) _ 0 1] at hpois
    have hpois' : F ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ) = ∫ η : AddCircle (1 : ℝ),
        poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ) (fourier (T := 1) (1 : ℤ) η) •
          F (fourier (T := 1) (1 : ℤ) η) ∂AddCircle.haarAddCircle := by
      simpa [fourier_apply] using hpois.symm
    rw [hpois']
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (Eventually.of_forall
      fun η ↦ ?_))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.poissonKernel_nonneg (by
      rw [sub_zero, sub_zero, norm_fourier_one_eq_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1, norm_fourier_one_eq_one, mul_one]; exact hr.2.le))]
  have hkern_cont : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) p.1) (fourier (T := 1) (1 : ℤ) p.2) *
        ‖F (fourier (T := 1) (1 : ℤ) p.2)‖) := by
    have hF_c : Continuous (fun η : AddCircle (1 : ℝ) ↦ ‖F (fourier (T := 1) (1 : ℤ) η)‖) :=
      (hF_cont.comp_continuous (fourier (T := 1) (1 : ℤ)).continuous fun η ↦
        mem_closedBall_zero_iff.mpr (norm_fourier_one_eq_one η).le).norm
    have hden_ne : ∀ p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
        fourier (T := 1) (1 : ℤ) p.2 - (r : ℂ) * fourier (T := 1) (1 : ℤ) p.1 ≠ 0 := fun p h0 ↦ by
      have h1 : ‖fourier (T := 1) (1 : ℤ) p.2‖ = ‖(r : ℂ) * fourier (T := 1) (1 : ℤ) p.1‖ := by
        rw [sub_eq_zero.mp h0]
      rw [norm_fourier_one_eq_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
        norm_fourier_one_eq_one, mul_one] at h1
      exact hr.2.ne h1.symm
    have hpk_c : Continuous (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
        poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) p.1)
          (fourier (T := 1) (1 : ℤ) p.2)) := by
      simp only [poissonKernel_def, sub_zero]
      refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden_ne p))
    exact hpk_c.mul (hF_c.comp continuous_snd)
  have hint_prod : Integrable (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) p.1) (fourier (T := 1) (1 : ℤ) p.2) *
        ‖F (fourier (T := 1) (1 : ℤ) p.2)‖)
      ((@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩).prod
        (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)) :=
    hkern_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_l : Integrable (fun θ : AddCircle (1 : ℝ) ↦
      ‖F ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ)‖) AddCircle.haarAddCircle :=
    ((hF_cont.comp_continuous (continuous_const.mul (fourier (T := 1) (1 : ℤ)).continuous) fun θ ↦
      mem_closedBall_zero_iff.mpr (by
        change ‖(r : ℂ) * fourier (T := 1) (1 : ℤ) θ‖ ≤ 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_fourier_one_eq_one, mul_one]; exact hr.2.le)).norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ θ : AddCircle (1 : ℝ), ‖F ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ)‖ ∂AddCircle.haarAddCircle
      ≤ ∫ θ : AddCircle (1 : ℝ), ∫ η : AddCircle (1 : ℝ),
          poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ) (fourier (T := 1) (1 : ℤ) η) *
            ‖F (fourier (T := 1) (1 : ℤ) η)‖ ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle :=
        integral_mono hint_l hint_prod.integral_prod_left hpt
    _ = ∫ η : AddCircle (1 : ℝ), ∫ θ : AddCircle (1 : ℝ),
          poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ) (fourier (T := 1) (1 : ℤ) η) *
            ‖F (fourier (T := 1) (1 : ℤ) η)‖ ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle :=
        integral_integral_swap hint_prod
    _ = ∫ η : AddCircle (1 : ℝ), ‖F (fourier (T := 1) (1 : ℤ) η)‖ ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
        simp_rw [poissonKernel_radial_comm (norm_fourier_one_eq_one _) (norm_fourier_one_eq_one _)]
        rw [integral_mul_const]
        have hpk1 : (∫ θ : AddCircle (1 : ℝ),
            poissonKernel 0 ((r : ℂ) * fourier (T := 1) (1 : ℤ) η)
              (fourier (T := 1) (1 : ℤ) θ) ∂AddCircle.haarAddCircle) = 1 := by
          have hw : (r : ℂ) * fourier (T := 1) (1 : ℤ) η ∈ Metric.ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
              norm_fourier_one_eq_one, mul_one]; exact hr.2
          have hca := TauCeti.circleAverage_poissonKernel (c := 0) (R := (1 : ℝ))
            (by rwa [abs_one])
          rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := (1 : ℝ)) _ 0 1] at hca
          simpa [fourier_apply] using hca
        rw [hpk1, one_mul]
    _ = (A.card : ℝ) := integral_norm_deriv_blaschkeProduct_eq_card u hA

theorem tendsto_integral_norm_deriv_blaschkeProduct (u : Circle) {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) :
    Tendsto (fun r : ℝ ↦ ∫ θ : AddCircle (1 : ℝ),
      ‖deriv (blaschkeProduct u A) ((r : ℂ) * fourier (T := 1) (1 : ℤ) θ)‖
      ∂@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) (𝓝[<] 1) (𝓝 (A.card : ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let F : ℂ → ℂ := deriv (blaschkeProduct u A)
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) 1) := by
    obtain ⟨U, _, hU_sub, hU_an⟩ : ∃ U, IsOpen U ∧ Metric.closedBall (0 : ℂ) 1 ⊆ U ∧
        AnalyticOnNhd ℂ (blaschkeProduct u A) U :=
      ⟨{z : ℂ | ∀ a ∈ A, starRingEnd ℂ a * z ≠ 1}, isOpen_setOf_conj_mul_ne_one A,
        closedBall_subset_setOf_conj_mul_ne_one hA, analyticOnNhd_blaschkeProduct u A⟩
    exact hU_an.deriv.mono hU_sub
  have hF_cont : ContinuousOn F (Metric.closedBall (0 : ℂ) 1) := hF_an.continuousOn
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) hF_cont.norm
  let M : ℝ := ‖F zmax‖
  rw [← integral_norm_deriv_blaschkeProduct_eq_card u hA]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_ (integrable_const M) ?_
  · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact ((hF_cont.comp_continuous (continuous_const.mul (fourier (T := 1) (1 : ℤ)).continuous)
      fun θ ↦ mem_closedBall_zero_iff.mpr (by
        change ‖(r : ℂ) * fourier (T := 1) (1 : ℤ) θ‖ ≤ 1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
          norm_fourier_one_eq_one, mul_one]; exact hr.2.le)).norm).aestronglyMeasurable
  · filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    filter_upwards with θ
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hzmax (mem_closedBall_zero_iff.mpr (by rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.1, norm_fourier_one_eq_one, mul_one]; exact hr.2.le))
  · filter_upwards with θ
    have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * fourier (T := 1) (1 : ℤ) θ) (𝓝[<] (1 : ℝ))
        (𝓝 (fourier (T := 1) (1 : ℤ) θ)) := by
      simpa using ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))).mul tendsto_const_nhds
    have hmem : ∀ᶠ (r : ℝ) in 𝓝[<] (1 : ℝ),
        (r : ℂ) * fourier (T := 1) (1 : ℤ) θ ∈ Metric.closedBall (0 : ℂ) 1 := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      exact mem_closedBall_zero_iff.mpr (by rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.1, norm_fourier_one_eq_one, mul_one]; exact hr.2.le)
    have hcont_at : ContinuousWithinAt (fun z ↦ ‖F z‖) (Metric.closedBall (0 : ℂ) 1)
        (fourier (T := 1) (1 : ℤ) θ) :=
      hF_cont.norm _ (mem_closedBall_zero_iff.mpr (norm_fourier_one_eq_one θ).le)
    exact hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hrad hmem)

end BlaschkeDerivL1

end Complex

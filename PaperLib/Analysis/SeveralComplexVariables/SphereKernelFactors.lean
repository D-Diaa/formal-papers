/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import PaperLib.Analysis.SeveralComplexVariables.BallMapPolarization
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.DenominatorClearing
import PaperLib.Analysis.SeveralComplexVariables.UnitaryBallInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twisted Sphere Kernels, Fixed-Point-Freeness, and Cone Obstructions

This module develops the two-dimensional twisted sphere kernel divisibility machinery for rational
proper holomorphic ball maps and proves fixed-point-freeness of
`PaperLib.ProperBallMap.unitaryInvariantSubgroup f` together with the positive-cone and angular
Cauchy–Schwarz obstructions:

1. **Twisted sphere kernels** (`linKernel`, `irreducible_linKernel`, `not_associated_linKernel`,
   `linKernel_dvd_ballDefectPoly_of_diag_mem`): irreducibility, pairwise non-association, and
   divisibility into `ballDefectPoly P Q` under diagonal unitary symmetries `diagUnitary2 α β`.
2. **Fixed-point-freeness**
   (`isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap`): no non-identity
   unitary symmetry of a rational proper holomorphic ball map fixes a nonzero vector.
3. **Positive-cone and angular obstructions** (`not_cone_of_dvd_ballDefectPoly`,
   `not_angle_cone_of_dvd_ballDefectPoly`): eliminating eigenvalue pairs `(λ₁, λ₂)` whose positive
   real cone contains `1`.

## Main definitions

* `PaperLib.SeveralComplexVariables.linKernel`: twisted linear sphere kernel
  `1 - α z₀ ξ₀ - β z₁ ξ₁` in `MvPolynomial (Fin 4) ℂ`.
* `PaperLib.SeveralComplexVariables.diagUnitary2`: diagonal unitary matrix `diag(α, β) ∈ U(2)`.
* `PaperLib.SeveralComplexVariables.twoEigenSlice`: isometric linear slice `ℂ² →ₗᵢ[ℂ] ℂⁿ` spanned by
  an orthonormal pair `(e₁, e₂)`.

## Main results

* `isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap`:
  fixed-point-freeness of `PaperLib.ProperBallMap.unitaryInvariantSubgroup f`.
* `not_cone_of_dvd_ballDefectPoly`, `not_angle_cone_of_dvd_ballDefectPoly`: positive-cone and
  angular Cauchy–Schwarz obstructions.

## References

* J. A. Cima and T. J. Suffridge, *Boundary behavior of rational proper maps*, Duke Math. J. **60**
  (1990), no. 1, 135–138.
* D. Lichtblau, *Invariant proper holomorphic maps between balls*, Indiana Univ. Math. J. **41**
  (1992), no. 1, 213–231.
* J. P. D'Angelo, *Several Complex Variables and the Geometry of Real Hypersurfaces*, CRC Press,
  Boca Raton, FL, 1992.
-/

public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix Polynomial

namespace PaperLib.SeveralComplexVariables

open PaperLib.ProperBallMap

/-! ### 1. Twisted linear sphere kernels and two-eigenvalue slices -/

section TwistedSphereKernels

/-- The twisted linear sphere kernel `1 - α X₀ X₂ - β X₁ X₃` in `MvPolynomial (Fin 4) ℂ`. -/
noncomputable def linKernel (α β : ℂ) : MvPolynomial (Fin 4) ℂ :=
  1 - MvPolynomial.C α * MvPolynomial.X 0 * MvPolynomial.X 2 -
    MvPolynomial.C β * MvPolynomial.X 1 * MvPolynomial.X 3

/-- Pointwise evaluation of `linKernel α β`. -/
@[simp]
theorem eval_linKernel (α β : ℂ) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x (linKernel α β) = 1 - α * x 0 * x 2 - β * x 1 * x 3 := by
  simp [linKernel]

/-- Image of `linKernel α β` under any `ℂ`-algebra homomorphism. -/
@[simp]
theorem algHom_linKernel {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] A) (α β : ℂ) :
    φ (linKernel α β) =
      1 - algebraMap ℂ A α * φ (MvPolynomial.X 0) * φ (MvPolynomial.X 2) -
        algebraMap ℂ A β * φ (MvPolynomial.X 1) * φ (MvPolynomial.X 3) := by
  unfold linKernel
  simp only [map_sub, map_one, map_mul, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]

private lemma scaleAll_natDegree_eq_totalDegree {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.aeval (fun i : Fin m ↦ Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X)
      p).natDegree = p.totalDegree := by
  classical
  let Φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X] :=
    MvPolynomial.aeval (fun i : Fin m ↦ Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X)
  have hmon : ∀ (s : Fin m →₀ ℕ) (c : ℂ),
      Φ (MvPolynomial.monomial s c) =
        Polynomial.C (MvPolynomial.monomial s c) * Polynomial.X ^ (s.sum fun _ e ↦ e) := by
    intro s c
    have hprod : ∏ i : Fin m, (Polynomial.C (MvPolynomial.X i) * Polynomial.X) ^ s i =
        Polynomial.C (∏ i : Fin m, (MvPolynomial.X (R := ℂ) i) ^ s i) *
          Polynomial.X ^ (∑ i : Fin m, s i) := by
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_prod Polynomial.C]
      congr 1
      exact Finset.prod_congr rfl fun _ _ ↦ Polynomial.C_pow.symm
    dsimp only [Φ]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod]
    simp_rw [map_pow, MvPolynomial.aeval_X]
    rw [hprod, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq, ← mul_assoc,
      ← Polynomial.C_mul, ← Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)]
  have hle : (Φ p).natDegree ≤ p.totalDegree := by
    conv_lhs => rw [p.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [hmon]
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.le_totalDegree hs)
  by_cases hp : p = 0
  · subst hp; simp
  · apply le_antisymm hle
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup p.support
      (MvPolynomial.support_nonempty.mpr hp) (fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e)
    have hcoeff_ne : (Φ p).coeff p.totalDegree ≠ 0 := by
      have hp_sum : Φ p = ∑ s ∈ p.support,
          Polynomial.C (MvPolynomial.monomial s (p.coeff s)) *
            Polynomial.X ^ (s.sum fun _ e ↦ e) := by
        conv_lhs => rw [p.as_sum, map_sum]
        exact Finset.sum_congr rfl fun s _ ↦ hmon s (p.coeff s)
      intro h0
      have hcα := congrArg (fun q : MvPolynomial (Fin m) ℂ ↦ q.coeff α) h0
      rw [hp_sum, Polynomial.finsetSum_coeff] at hcα
      simp_rw [Polynomial.coeff_C_mul_X_pow] at hcα
      change (∑ s ∈ p.support,
        (if p.totalDegree =
          s.sum (fun _ e ↦ e) then MvPolynomial.monomial s (p.coeff s) else 0)).coeff α =
        0 at hcα
      have hsum_coeff : (∑ s ∈ p.support,
          (if p.totalDegree = s.sum (fun _ e ↦ e) then
            MvPolynomial.monomial s (p.coeff s) else 0)).coeff α = p.coeff α := by
        rw [MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single α]
        · have hd : p.totalDegree = α.sum (fun _ e ↦ e) := hα_max
          simp [hd]
        · intro s _ hs_ne
          split_ifs
          · simp [MvPolynomial.coeff_monomial, hs_ne]
          · rfl
        · intro hnot
          exact False.elim (hnot hα_mem)
      rw [hsum_coeff] at hcα
      exact MvPolynomial.mem_support_iff.mp hα_mem hcα
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

private lemma mvTotalDegree_mul {m : ℕ} {p q : MvPolynomial (Fin m) ℂ}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  let Φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] (MvPolynomial (Fin m) ℂ)[X] :=
    MvPolynomial.aeval (fun i : Fin m ↦ Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X)
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hev : ∀ z : MvPolynomial (Fin m) ℂ, (Φ z).eval 1 = z := fun z ↦ by
      let ev1 : (MvPolynomial (Fin m) ℂ)[X] →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
        (Polynomial.aeval (1 : MvPolynomial (Fin m) ℂ)).restrictScalars ℂ
      rw [← Polynomial.coe_aeval_eq_eval]
      have hcomp : ev1.comp Φ = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [ev1, Φ]
      exact DFunLike.congr_fun hcomp z
    rw [← hev x, ← hev y, hxy]
  have hΦp : Φ p ≠ 0 := fun h0 ↦ hp (hΦ_inj (by simp [h0]))
  have hΦq : Φ q ≠ 0 := fun h0 ↦ hq (hΦ_inj (by simp [h0]))
  rw [← scaleAll_natDegree_eq_totalDegree (p * q), ← scaleAll_natDegree_eq_totalDegree p,
    ← scaleAll_natDegree_eq_totalDegree q]
  change (Φ (p * q)).natDegree = (Φ p).natDegree + (Φ q).natDegree
  rw [map_mul, Polynomial.natDegree_mul hΦp hΦq]

private lemma totalDegree_sub_le4 (a b : MvPolynomial (Fin 4) ℂ) :
    (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := by
  have hsub : a - b = a + (-1 : ℂ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  exact (MvPolynomial.totalDegree_add _ _).trans
    (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le (-1 : ℂ) b))

private lemma totalDegree_linKernel {α β : ℂ} (hα : α ≠ 0) :
    (linKernel α β).totalDegree = 2 := by
  classical
  have hle : (linKernel α β).totalDegree ≤ 2 := by
    dsimp only [linKernel]
    refine (totalDegree_sub_le4 _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sub_le4 _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C α * MvPolynomial.X (0 : Fin 4)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have h2 : (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := by simp
      omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.C β * MvPolynomial.X (1 : Fin 4)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have h2 : (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) ℂ).totalDegree ≤ 1 := by simp
      omega
  apply le_antisymm hle
  let s₀ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  have hs₀_supp : s₀ ∈ (linKernel α β).support := by
    rw [MvPolynomial.mem_support_iff]
    let f3 : Fin 3 → MvPolynomial (Fin 4) ℂ :=
      ![1, MvPolynomial.monomial s₀ (-α),
        MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (-β)]
    have h1 : linKernel α β = ∑ i : Fin 3, f3 i := by
      rw [Fin.sum_univ_three]
      dsimp only [linKernel, f3, s₀]
      simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_four]
      ring
    have hne0 : (0 : Fin 4 →₀ ℕ) ≠ s₀ := by
      intro h
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
      simp [s₀] at this
    have hne13 : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1 ≠ s₀ := by
      intro h
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h
      simp [s₀] at this
    rw [h1, MvPolynomial.coeff_sum, Fin.sum_univ_three]
    change (1 : MvPolynomial (Fin 4) ℂ).coeff s₀ + (MvPolynomial.monomial s₀ (-α)).coeff s₀ +
      (MvPolynomial.monomial (Finsupp.single 1 1 + Finsupp.single 3 1) (-β)).coeff s₀ ≠ 0
    rw [MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    simp only [hne0, hne13, ↓reduceIte, zero_add, add_zero]
    exact neg_ne_zero.mpr hα
  have hdeg := MvPolynomial.le_totalDegree hs₀_supp
  have hs₀_sum : s₀.sum (fun _ e ↦ e) = 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four]
    simp [s₀]
  omega

/-- Whenever `α ≠ 0`, `linKernel α β` is irreducible in `MvPolynomial (Fin 4) ℂ`. -/
theorem irreducible_linKernel {α β : ℂ} (hα : α ≠ 0) :
    Irreducible (linKernel α β) := by
  have hdegL : (linKernel α β).totalDegree = 2 := totalDegree_linKernel hα
  have hnot_unit : ¬ IsUnit (linKernel α β) := by
    rintro ⟨⟨u, v, huv, _⟩, hu⟩
    rw [← hu] at hdegL
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at huv; exact zero_ne_one huv
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at huv; exact zero_ne_one huv
    have hmul := mvTotalDegree_mul hu_ne hv_ne
    rw [huv, MvPolynomial.totalDegree_one, hdegL] at hmul
    omega
  refine irreducible_iff.mpr ⟨hnot_unit, fun A B hAB ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hA_nu, hB_nu⟩
  have hL_ne : linKernel α β ≠ 0 := fun h0 ↦ by simp [h0] at hdegL
  have hA_ne : A ≠ 0 := fun h0 ↦ hL_ne (by simp [hAB, h0])
  have hB_ne : B ≠ 0 := fun h0 ↦ hL_ne (by simp [hAB, h0])
  have hA_pos : 1 ≤ A.totalDegree := by
    by_contra hlt
    have h0 : A.totalDegree = 0 := by omega
    let c : ℂ := MvPolynomial.constantCoeff A
    have hA_eq : A = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc_ne : c ≠ 0 := fun hc0 ↦ hA_ne (by rw [hA_eq, hc0, map_zero])
    exact hA_nu (IsUnit.of_mul_eq_one (MvPolynomial.C c⁻¹)
      (by rw [hA_eq, ← map_mul, mul_inv_cancel₀ hc_ne, map_one]))
  have hB_pos : 1 ≤ B.totalDegree := by
    by_contra hlt
    have h0 : B.totalDegree = 0 := by omega
    let c : ℂ := MvPolynomial.constantCoeff B
    have hB_eq : B = MvPolynomial.C c := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc_ne : c ≠ 0 := fun hc0 ↦ hB_ne (by rw [hB_eq, hc0, map_zero])
    exact hB_nu (IsUnit.of_mul_eq_one (MvPolynomial.C c⁻¹)
      (by rw [hB_eq, ← map_mul, mul_inv_cancel₀ hc_ne, map_one]))
  have hsum_deg := mvTotalDegree_mul hA_ne hB_ne
  rw [← hAB, hdegL] at hsum_deg
  have hA_deg1 : A.totalDegree = 1 := by omega
  have hB_deg1 : B.totalDegree = 1 := by omega
  let ax0 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval ![Polynomial.X, 0, 0, 0]
  have hax_prod : ax0 A * ax0 B = 1 := by
    rw [← map_mul, ← hAB]
    simp [ax0]
  have haxA_ne : ax0 A ≠ 0 := fun h0 ↦ by simp [h0] at hax_prod
  have haxB_ne : ax0 B ≠ 0 := fun h0 ↦ by simp [h0] at hax_prod
  have hax_deg0 : (ax0 A).natDegree = 0 ∧ (ax0 B).natDegree = 0 := by
    have hm := Polynomial.natDegree_mul haxA_ne haxB_ne
    rw [hax_prod, Polynomial.natDegree_one] at hm
    omega
  have hno_X0 : ∀ F : MvPolynomial (Fin 4) ℂ, F.totalDegree = 1 → (ax0 F).natDegree = 0 →
      MvPolynomial.eval ![1, 0, 1, 0] F = MvPolynomial.eval ![0, 0, 1, 0] F := by
    intro F hF1 hax0
    have hc1 : (ax0 F).coeff 1 = F.coeff (Finsupp.single 0 1) := by
      have hsum : ax0 F = ∑ s ∈ F.support,
          if s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 then
            Polynomial.C (F.coeff s) * Polynomial.X ^ s 0 else 0 := by
        dsimp only [ax0]
        conv_lhs => rw [F.as_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_four]
        simp_rw [map_pow, MvPolynomial.aeval_X]
        change Polynomial.C (F.coeff s) *
          (Polynomial.X ^ s 0 * 0 ^ s 1 * 0 ^ s 2 * 0 ^ s 3) = _
        by_cases h1 : s 1 = 0 <;> by_cases h2 : s 2 = 0 <;> by_cases h3 : s 3 = 0
        · simp [h1, h2, h3]
        · simp [h3, zero_pow]
        · simp [h2, zero_pow]
        · simp [h2, zero_pow]
        · simp [h1, zero_pow]
        · simp [h1, zero_pow]
        · simp [h1, zero_pow]
        · simp [h1, zero_pow]
      rw [hsum, Polynomial.finsetSum_coeff]
      by_cases hmem : Finsupp.single 0 1 ∈ F.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 1)]
        · simp
        · intro s _ hs_ne
          split_ifs with hz
          · rw [Polynomial.coeff_C_mul_X_pow]
            split_ifs with hs0
            · exfalso
              apply hs_ne
              ext i
              fin_cases i <;> simp [← hs0, hz.1, hz.2.1, hz.2.2]
            · rfl
          · simp
        · intro hn; exact False.elim (hn hmem)
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        split_ifs with hz
        · rw [Polynomial.coeff_C_mul_X_pow]
          split_ifs with hs0
          · exfalso
            apply hmem
            convert hs using 1
            ext i
            fin_cases i <;> simp [← hs0, hz.1, hz.2.1, hz.2.2]
          · rfl
        · simp
    have hF_c0 : F.coeff (Finsupp.single 0 1) = 0 := by
      rw [← hc1]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs0_zero : s 0 = 0 := by
      by_contra hs0_ne
      have hle := MvPolynomial.le_totalDegree hs
      rw [hF1, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four] at hle
      have hs_eq : s = Finsupp.single 0 1 := by
        ext i
        fin_cases i <;> simp <;> omega
      exact MvPolynomial.mem_support_iff.mp hs (hs_eq ▸ hF_c0)
    congr 1
    rw [Fin.prod_univ_four, Fin.prod_univ_four, hs0_zero, pow_zero, pow_zero]
    rfl
  have hev_eq : MvPolynomial.eval ![1, 0, 1, 0] (linKernel α β) =
      MvPolynomial.eval ![0, 0, 1, 0] (linKernel α β) := by
    rw [hAB, map_mul, map_mul, hno_X0 A hA_deg1 hax_deg0.1, hno_X0 B hB_deg1 hax_deg0.2]
  have hev1 : MvPolynomial.eval ![1, 0, 1, 0] (linKernel α β) = 1 - α := by simp
  have hev0 : MvPolynomial.eval ![0, 0, 1, 0] (linKernel α β) = 1 := by simp
  rw [hev1, hev0] at hev_eq
  exact hα (by linear_combination -hev_eq)

/-- Distinct parameter pairs `(α₁, β₁) ≠ (α₂, β₂)` yield non-associated `linKernel`s. -/
theorem not_associated_linKernel {α₁ β₁ α₂ β₂ : ℂ}
    (hne : α₁ ≠ α₂ ∨ β₁ ≠ β₂) :
    ¬ Associated (linKernel α₁ β₁) (linKernel α₂ β₂) := by
  rintro ⟨u, hu⟩
  have hu_ne : (u : MvPolynomial (Fin 4) ℂ) ≠ 0 := u.ne_zero
  have hinv_ne : (↑u⁻¹ : MvPolynomial (Fin 4) ℂ) ≠ 0 := u⁻¹.ne_zero
  have hdeg_u : (u : MvPolynomial (Fin 4) ℂ).totalDegree = 0 := by
    have hm := mvTotalDegree_mul hu_ne hinv_ne
    have hmul1 : (u : MvPolynomial (Fin 4) ℂ) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hmul1, MvPolynomial.totalDegree_one] at hm
    omega
  have hu_const : (u : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.C (MvPolynomial.constantCoeff (u : MvPolynomial (Fin 4) ℂ)) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_u
  have hev0 := congrArg (MvPolynomial.eval 0) hu
  have hL0 : ∀ a b : ℂ, MvPolynomial.eval 0 (linKernel a b) = 1 :=
    fun a b ↦ by rw [eval_linKernel]; simp
  rw [map_mul, hL0, hL0, one_mul, hu_const, MvPolynomial.eval_C] at hev0
  have hu_one : (u : MvPolynomial (Fin 4) ℂ) = 1 := by rw [hu_const, hev0, map_one]
  rw [hu_one, mul_one] at hu
  rcases hne with hα | hβ
  · have h1 := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) hu
    simp only [eval_linKernel, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.cons_val_three, mul_one, mul_zero, sub_zero] at h1
    exact hα (by linear_combination -h1)
  · have h2 := congrArg (MvPolynomial.eval ![0, 1, 0, 1]) hu
    simp only [eval_linKernel, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
      Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.cons_val_three, mul_one, mul_zero, sub_zero] at h2
    exact hβ (by linear_combination -h2)

/-- The product of pairwise non-associated irreducibles dividing `H` also divides `H`. -/
theorem prod_dvd_of_irreducible_of_not_associated {ι : Type*} (s : Finset ι)
    (p : ι → MvPolynomial (Fin 4) ℂ) {H : MvPolynomial (Fin 4) ℂ}
    (hirr : ∀ i ∈ s, Irreducible (p i))
    (hnassoc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ Associated (p i) (p j))
    (hdvd : ∀ i ∈ s, p i ∣ H) :
    (∏ i ∈ s, p i) ∣ H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha_irr : Irreducible (p a) := hirr a (Finset.mem_insert_self a s)
    have ha_prime : Prime (p a) := UniqueFactorizationMonoid.irreducible_iff_prime.mp ha_irr
    obtain ⟨Q_rem, hQ_rem⟩ := ih (fun i hi ↦ hirr i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj ↦ hnassoc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
      (fun i hi ↦ hdvd i (Finset.mem_insert_of_mem hi))
    have ha_dvd : p a ∣ (∏ i ∈ s, p i) * Q_rem := hQ_rem ▸ hdvd a (Finset.mem_insert_self a s)
    have hnot_prod : ¬ (p a ∣ ∏ i ∈ s, p i) := by
      intro hd_prod
      obtain ⟨i, hi_s, ⟨u, hu⟩⟩ := ha_prime.exists_mem_finset_dvd hd_prod
      have hi_irr : Irreducible (p i) := hirr i (Finset.mem_insert_of_mem hi_s)
      have hu_unit : IsUnit u := (hi_irr.isUnit_or_isUnit hu).resolve_left ha_irr.not_isUnit
      obtain ⟨u₀, rfl⟩ := hu_unit
      exact hnassoc a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi_s)
        (fun h_eq ↦ has (h_eq ▸ hi_s)) ⟨u₀, hu.symm⟩
    obtain ⟨Q', hQ'⟩ := (ha_prime.dvd_or_dvd ha_dvd).resolve_left hnot_prod
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert has, hQ_rem, hQ']
    ring

/-- Cyclotomic product identity `∏_{k < m} (w - ζ ^ k * y) = w ^ m - y ^ m` for a primitive `m`-th
root of unity `ζ`. -/
theorem complex_prod_sub_primitiveRoot_mul {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) (w y : ℂ) :
    ∏ k ∈ Finset.range m, (w - ζ ^ k * y) = w ^ m - y ^ m := by
  classical
  have hpoly : ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k)) =
      (Polynomial.X ^ m - 1 : ℂ[X]) := by
    let P_lhs : ℂ[X] := ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ k))
    let P_rhs : ℂ[X] := Polynomial.X ^ m - 1
    have hlhs_monic : P_lhs.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
    have hrhs_monic : P_rhs.Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hlhs_deg : P_lhs.natDegree = m := by
      dsimp only [P_lhs]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hrhs_deg : P_rhs.natDegree = m :=
      Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : ℂ))
    by_contra hne
    let Δ : ℂ[X] := P_lhs - P_rhs
    have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
    have hΔ_deg : Δ.natDegree < m := by
      have hd : P_lhs.degree = P_rhs.degree := by
        rw [Polynomial.degree_eq_natDegree hlhs_monic.ne_zero,
          Polynomial.degree_eq_natDegree hrhs_monic.ne_zero, hlhs_deg, hrhs_deg]
      have hlt := Polynomial.degree_sub_lt_left hd hlhs_monic.ne_zero
        (by rw [hlhs_monic.leadingCoeff, hrhs_monic.leadingCoeff])
      rw [Polynomial.degree_eq_natDegree hΔ_ne,
        Polynomial.degree_eq_natDegree hlhs_monic.ne_zero, hlhs_deg] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    let S_roots : Finset ℂ := (Finset.range m).image (fun k ↦ ζ ^ k)
    have hS_card : S_roots.card = m := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro j hj k hk hjk
      exact hζ.pow_inj (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hjk
    have hS_sub : S_roots ⊆ Δ.roots.toFinset := by
      intro x hx
      obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hΔ_ne, Polynomial.IsRoot.def]
      dsimp only [Δ, P_lhs, P_rhs]
      rw [Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← pow_mul, mul_comm k m, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
        sub_zero, ← Polynomial.coe_evalRingHom, map_prod]
      exact Finset.prod_eq_zero hk_mem (by simp)
    have hcard_le : S_roots.card ≤ Δ.natDegree := by
      calc
        S_roots.card ≤ Δ.roots.toFinset.card := Finset.card_le_card hS_sub
        _ ≤ Δ.roots.card := Multiset.toFinset_card_le _
        _ ≤ Δ.natDegree := Polynomial.card_roots' Δ
    omega
  by_cases hy : y = 0
  · subst hy
    simp [zero_pow (by omega : m ≠ 0)]
  · have hfac : ∀ k : ℕ, w - ζ ^ k * y = y * (w / y - ζ ^ k) := fun k ↦ by
      field_simp [hy]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hev := congrArg (Polynomial.eval (w / y)) hpoly
    rw [← Polynomial.coe_evalRingHom, map_prod] at hev
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_one] at hev
    rw [hev, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero m hy)]

/-- The diagonal unitary matrix `diag(α, β) ∈ Matrix.unitaryGroup (Fin 2) ℂ` for `‖α‖ = ‖β‖ = 1`. -/
noncomputable def diagUnitary2 (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![α, β], diagonal_mem_unitaryGroup _ fun i ↦ by
    fin_cases i <;> simp [hα, hβ]⟩

/-- Underlying matrix of `diagUnitary2 α β hα hβ`. -/
@[simp]
theorem diagUnitary2_val (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) :
    (diagUnitary2 α β hα hβ).1 = Matrix.diagonal ![α, β] := by
  rfl

private lemma rename_finSumFinEquiv_inl (q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (MvPolynomial.rename Sum.inl q) =
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] q := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ q
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp <;> rfl

private lemma rename_finSumFinEquiv_inr (q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (MvPolynomial.rename Sum.inr q) =
      MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] q := by
  rw [← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ q
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp <;> rfl

private lemma algHom_rename_ballDefectPoly {N : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] A)
    (P : Fin N → MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
    φ (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) =
      φ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q) *
          φ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial Q)) -
        ∑ j : Fin N,
          φ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j)) *
            φ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
              (conjMvPolynomial (P j))) := by
  rw [← AlgHom.comp_apply, algHom_ballDefectPoly]
  simp only [AlgHom.comp_apply, rename_finSumFinEquiv_inl, rename_finSumFinEquiv_inr]

private lemma eval_rename_ballDefectPoly {N : ℕ} (w : Fin 4 → ℂ)
    (P : Fin N → MvPolynomial (Fin 2) ℂ) (Q : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval w
        (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) =
      MvPolynomial.eval ![w 0, w 1] Q * MvPolynomial.eval ![w 2, w 3] (conjMvPolynomial Q) -
        ∑ j : Fin N,
          MvPolynomial.eval ![w 0, w 1] (P j) *
            MvPolynomial.eval ![w 2, w 3] (conjMvPolynomial (P j)) := by
  rw [MvPolynomial.eval_rename, eval_ballDefectPoly]
  have h1 : (fun i : Fin 2 ↦ (w ∘ finSumFinEquiv (m := 2) (n := 2)) (Sum.inl i)) = ![w 0, w 1] := by
    ext i; fin_cases i <;> rfl
  have h2 : (fun i : Fin 2 ↦ (w ∘ finSumFinEquiv (m := 2) (n := 2)) (Sum.inr i)) = ![w 2, w 3] := by
    ext i; fin_cases i <;> rfl
  rw [h1, h2]

private lemma sphereKernel4_dvd_rename_ballDefectPoly {N : ℕ}
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2) :
    (1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
  obtain ⟨F, hF⟩ := sphereKernel_dvd_ballDefectPoly hsphere
  refine ⟨MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) F, ?_⟩
  have h1 := congrArg (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2))) hF
  rw [map_mul, map_sub, map_one, Fin.sum_univ_two, map_add, map_mul, map_mul,
    MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X, MvPolynomial.rename_X]
    at h1
  change _ = (1 - (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3)) * _
    at h1
  rwa [sub_sub]

/-- If `(P, Q)` satisfies the sphere norm identity on `S³` and is invariant under
`diagUnitary2 α β`, then `linKernel α β` divides the `Fin 4`-reindexed `ballDefectPoly P Q`. -/
theorem linKernel_dvd_ballDefectPoly_of_diag_mem {N : ℕ}
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hQ_inv : MvPolynomial.aeval (unitaryMvPolySubst (diagUnitary2 α β hα hβ)) Q = Q)
    (hP_inv : ∀ j, MvPolynomial.aeval (unitaryMvPolySubst (diagUnitary2 α β hα hβ)) (P j) = P j) :
    linKernel α β ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
  let σ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.C α * MvPolynomial.X 0,
      MvPolynomial.C β * MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3]
  have hsub_z : ∀ r : MvPolynomial (Fin 2) ℂ,
      σ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
          (MvPolynomial.aeval (unitaryMvPolySubst (diagUnitary2 α β hα hβ)) r) := by
    intro r
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    fin_cases i
    · change σ (MvPolynomial.X 0) = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
        (unitaryMvPolySubst (diagUnitary2 α β hα hβ) 0)
      simp [σ, Fin.sum_univ_two]
    · change σ (MvPolynomial.X 1) = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
        (unitaryMvPolySubst (diagUnitary2 α β hα hβ) 1)
      simp [σ, Fin.sum_univ_two]
  have hsub_ξ : ∀ r : MvPolynomial (Fin 2) ℂ,
      σ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] r) =
        MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] r := by
    intro r
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases i
    · change σ (MvPolynomial.X 2) = MvPolynomial.X 2
      simp [σ]
    · change σ (MvPolynomial.X 3) = MvPolynomial.X 3
      simp [σ]
  have hσH : σ (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) =
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    calc
      σ (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q))
        = σ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q) *
              σ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial Q)) -
            ∑ j : Fin N,
              σ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j)) *
                σ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
                  (conjMvPolynomial (P j))) := algHom_rename_ballDefectPoly σ P Q
      _ = (AlgHom.id ℂ _) (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q) *
              (AlgHom.id ℂ _) (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
                (conjMvPolynomial Q)) -
            ∑ j : Fin N,
              (AlgHom.id ℂ _) (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j)) *
                (AlgHom.id ℂ _) (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
                  (conjMvPolynomial (P j))) := by
            simp only [AlgHom.id_apply]
            rw [hsub_z Q, hQ_inv, hsub_ξ (conjMvPolynomial Q)]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsub_z (P j), hP_inv j, hsub_ξ (conjMvPolynomial (P j))]
      _ = MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) :=
            (algHom_rename_ballDefectPoly (AlgHom.id ℂ _) P Q).symm
  have hσL : σ (1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3) =
      linKernel α β := by
    simp [σ, linKernel, mul_assoc]
  obtain ⟨F, hF⟩ := sphereKernel4_dvd_rename_ballDefectPoly hsphere
  have h1 := congrArg σ hF
  rw [hσH, map_mul, hσL] at h1
  exact ⟨σ F, h1⟩

/-- The `ℂ`-linear isometric slice `w ↦ w 0 • e₁ + w 1 • e₂` determined by orthonormal vectors
`e₁, e₂ : EuclideanSpace ℂ (Fin n)`. -/
noncomputable def twoEigenSlice {n : ℕ} (e₁ e₂ : EuclideanSpace ℂ (Fin n))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0) :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun w := w 0 • e₁ + w 1 • e₂
  map_add' x y := by
    rw [PiLp.add_apply, PiLp.add_apply, add_smul, add_smul]
    abel
  map_smul' c x := by
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_add, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul,
      RingHom.id_apply]
  norm_map' w := by
    change ‖w 0 • e₁ + w 1 • e₂‖ = ‖w‖
    have horth_smul : ⟪w 0 • e₁, w 1 • e₂⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    have hsq : ‖w 0 • e₁ + w 1 • e₂‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth_smul]
      simp [norm_smul, he₁, he₂, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (w 0 • e₁ + w 1 • e₂), norm_nonneg w]

/-- Evaluation of `twoEigenSlice e₁ e₂ he₁ he₂ horth` at `w`. -/
@[simp]
theorem twoEigenSlice_apply {n : ℕ} (e₁ e₂ : EuclideanSpace ℂ (Fin n))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (w : EuclideanSpace ℂ (Fin 2)) :
    twoEigenSlice e₁ e₂ he₁ he₂ horth w = w 0 • e₁ + w 1 • e₂ := by
  rfl

/-- An orthonormal eigenpair `(e₁, e₂)` of `V ∈ unitaryInvariantSubgroup f` with eigenvalues
`(α, β)` induces `diagUnitary2 α β ∈ unitaryInvariantSubgroup (f ∘ twoEigenSlice e₁ e₂ ...)`. -/
theorem diagUnitary2_mem_slice_invariant {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    {e₁ e₂ : EuclideanSpace ℂ (Fin n)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℂ = 0)
    {V : Matrix.unitaryGroup (Fin n) ℂ} (hV : V ∈ unitaryInvariantSubgroup f)
    {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (hVe₁ : unitaryLinearIsometryEquiv V e₁ = α • e₁)
    (hVe₂ : unitaryLinearIsometryEquiv V e₂ = β • e₂) :
    diagUnitary2 α β hα hβ ∈
      unitaryInvariantSubgroup (f ∘ twoEigenSlice e₁ e₂ he₁ he₂ horth) := by
  let ι := twoEigenSlice e₁ e₂ he₁ he₂ horth
  rw [mem_unitaryInvariantSubgroup_iff]
  intro w hw
  have hcomm : ι (unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w) =
      unitaryLinearIsometryEquiv V (ι w) := by
    change (unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w 0) • e₁ +
        (unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w 1) • e₂ =
      unitaryLinearIsometryEquiv V (w 0 • e₁ + w 1 • e₂)
    rw [map_add, map_smul, map_smul, hVe₁, hVe₂, smul_smul, smul_smul]
    have h0 : unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w 0 = w 0 * α := by
      simp [unitaryLinearIsometryEquiv_apply, diagUnitary2, Matrix.mulVec_diagonal,
        mul_comm]
    have h1 : unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w 1 = w 1 * β := by
      simp [unitaryLinearIsometryEquiv_apply, diagUnitary2, Matrix.mulVec_diagonal,
        mul_comm]
    rw [h0, h1]
  change f (ι (unitaryLinearIsometryEquiv (diagUnitary2 α β hα hβ) w)) = f (ι w)
  rw [hcomm]
  exact mem_unitaryInvariantSubgroup_iff.mp hV (ι w)
    (by simpa [mem_ball_zero_iff] using hw)

end TwistedSphereKernels

/-! ### 2. Fixed-point-freeness and positive-cone Cauchy–Schwarz obstruction -/

section FixedPointFreeAndCone

private lemma not_pow_sub_dvd_ballDefectPoly {N m : ℕ} (hm_ge2 : 2 ≤ m)
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hQ0 : MvPolynomial.eval 0 Q = 1)
    (hP0 : ∀ j : Fin N, MvPolynomial.eval 0 (P j) = 0)
    (hball_lt : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ z i) (P j)‖ ^ 2 <
        ‖MvPolynomial.eval (fun i ↦ z i) Q‖ ^ 2)
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    (hprod_dvd : ((1 - MvPolynomial.X 0 * MvPolynomial.X 2) ^ m -
      (MvPolynomial.X 1 * MvPolynomial.X 3) ^ m) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) :
    False := by
  let q₁ : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, 0] Q
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply] at hev
    have hcomp : (Polynomial.aeval (0 : ℂ)).comp
        (MvPolynomial.aeval ![(Polynomial.X : ℂ[X]), 0]) =
        MvPolynomial.aeval (0 : Fin 2 → ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp
    rw [hcomp, map_zero] at hev
    have haev0 : MvPolynomial.aeval (0 : Fin 2 → ℂ) Q = MvPolynomial.eval 0 Q := by
      induction Q using MvPolynomial.induction_on <;> simp_all
    rw [haev0, hQ0] at hev
    exact one_ne_zero hev
  have hex_ζ₀ : ∃ ζ₀ : ℂ, ‖ζ₀‖ = 1 ∧ q₁.eval ζ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hS_inf : ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ''
        (Set.univ : Set ℝ)).Infinite := fun hfin ↦
      Complex.uncountable_image_exp_I_mul Set.not_countable_univ hfin.countable
    refine hS_inf (q₁.roots.toFinset.finite_toSet.subset fun z hz ↦ ?_)
    rcases hz with ⟨θ, _, rfl⟩
    have hnorm1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hq₁_ne).mpr (hall _ hnorm1)))
  obtain ⟨ζ₀, hζ₀_norm, hq₁_ζ₀⟩ := hex_ζ₀
  have hqζ₀_pos : 0 < ‖q₁.eval ζ₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hq₁_ζ₀) 2
  have hqζ₀_c_ne : ((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hqζ₀_pos.ne'
  let sp : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0, Polynomial.C (star ζ₀), 0]
  have hev_z_sp : ∀ r : MvPolynomial (Fin 2) ℂ,
      sp (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] r) =
        MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] r := by
    intro r
    rw [← AlgHom.comp_apply]
    congr 1
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [sp]
  have hev_ξ_sp : ∀ r : MvPolynomial (Fin 2) ℂ,
      sp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial r)) =
        Polynomial.C (star (MvPolynomial.eval ![ζ₀, 0] r)) := by
    intro r
    have h1 : sp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial r)) =
        Polynomial.C (MvPolynomial.eval ![star ζ₀, 0] (conjMvPolynomial r)) := by
      rw [← AlgHom.comp_apply]
      have hcomp : sp.comp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]) =
          (Algebra.ofId ℂ ℂ[X]).comp (MvPolynomial.aeval ![star ζ₀, 0]) := by
        apply MvPolynomial.algHom_ext
        intro i
        rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        fin_cases i <;> simp [sp]
      exact DFunLike.congr_fun hcomp (conjMvPolynomial r)
    have hpt : (![star ζ₀, 0] : Fin 2 → ℂ) = fun i ↦ star (![ζ₀, 0] i) := by
      ext i; fin_cases i <;> simp
    rw [h1, hpt, eval_conjMvPolynomial]
  let a_poly : ℂ[X] := Polynomial.C (q₁.eval ζ₀)⁻¹ *
    MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] Q
  let b_poly : ℂ[X] := Polynomial.C ((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ)⁻¹ *
    ∑ j : Fin N, MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] (P j) *
      Polynomial.C (star (MvPolynomial.eval ![ζ₀, 0] (P j)))
  have hq₁_eval_eq : ∀ w : ℂ,
      (MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] Q).eval w =
        MvPolynomial.eval ![ζ₀ * w, 0] Q := by
    intro w
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
    have hcomp : (Polynomial.aeval w).comp
        (MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0]) =
        MvPolynomial.aeval ![ζ₀ * w, 0] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      fin_cases i
      · change Polynomial.aeval w (Polynomial.C ζ₀ * Polynomial.X) = ζ₀ * w
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      · simp
    exact DFunLike.congr_fun hcomp Q
  have hq₁_ζ₀_eq : q₁.eval ζ₀ = MvPolynomial.eval ![ζ₀, 0] Q := by
    dsimp only [q₁]
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
    have hcomp : (Polynomial.aeval ζ₀).comp
        (MvPolynomial.aeval ![(Polynomial.X : ℂ[X]), 0]) =
        MvPolynomial.aeval ![ζ₀, 0] := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp
    exact DFunLike.congr_fun hcomp Q
  have ha_eval : ∀ w : ℂ, a_poly.eval w = (q₁.eval ζ₀)⁻¹ * MvPolynomial.eval ![ζ₀ * w, 0] Q := by
    intro w
    dsimp only [a_poly]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hq₁_eval_eq]
  have hb_eval : ∀ w : ℂ, b_poly.eval w =
      (((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ)⁻¹) *
        ∑ j : Fin N, MvPolynomial.eval ![ζ₀ * w, 0] (P j) *
          star (MvPolynomial.eval ![ζ₀, 0] (P j)) := by
    intro w
    dsimp only [b_poly]
    have hsum_ev : (∑ j : Fin N, MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] (P j) *
        Polynomial.C (star (MvPolynomial.eval ![ζ₀, 0] (P j)))).eval w =
        ∑ j : Fin N, (MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0] (P j) *
          Polynomial.C (star (MvPolynomial.eval ![ζ₀, 0] (P j)))).eval w := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hsum_ev]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    congr 1
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply]
    have hcomp : (Polynomial.aeval w).comp
        (MvPolynomial.aeval ![Polynomial.C ζ₀ * Polynomial.X, 0]) =
        MvPolynomial.aeval ![ζ₀ * w, 0] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      fin_cases i
      · change Polynomial.aeval w (Polynomial.C ζ₀ * Polynomial.X) = ζ₀ * w
        rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
      · simp
    exact DFunLike.congr_fun hcomp (P j)
  have ha1 : a_poly.eval 1 = 1 := by
    rw [ha_eval, mul_one, ← hq₁_ζ₀_eq, inv_mul_cancel₀ hq₁_ζ₀]
  have hab_ne : a_poly ≠ b_poly := by
    intro heq
    have hev0 := congrArg (Polynomial.eval 0) heq
    have ha0 : a_poly.eval 0 = (q₁.eval ζ₀)⁻¹ := by
      rw [ha_eval, mul_zero]
      have hz0 : ![(0 : ℂ), 0] = (0 : Fin 2 → ℂ) := by ext i; fin_cases i <;> rfl
      rw [hz0, hQ0, mul_one]
    have hb0 : b_poly.eval 0 = 0 := by
      rw [hb_eval, mul_zero]
      have hz0 : ![(0 : ℂ), 0] = (0 : Fin 2 → ℂ) := by ext i; fin_cases i <;> rfl
      simp_rw [hz0, hP0, zero_mul]
      simp
    rw [ha0, hb0] at hev0
    exact inv_ne_zero hq₁_ζ₀ hev0
  have hdvd_ab : (Polynomial.X - 1) ^ 2 ∣ a_poly - b_poly := by
    obtain ⟨F_rem, hF_rem⟩ := hprod_dvd
    have hsp := congrArg sp hF_rem
    have hsp_lhs : sp ((1 - MvPolynomial.X 0 * MvPolynomial.X 2) ^ m -
        (MvPolynomial.X 1 * MvPolynomial.X 3) ^ m) = (1 - Polynomial.X) ^ m := by
      have hstar_ζ₀ : ζ₀ * star ζ₀ = 1 := by
        change ζ₀ * (starRingEnd ℂ) ζ₀ = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ₀_norm, one_pow, Complex.ofReal_one]
      rw [map_sub, map_pow, map_pow]
      have h1 : sp (1 - MvPolynomial.X 0 * MvPolynomial.X 2) = 1 - Polynomial.X := by
        simp only [sp, map_sub, map_one, map_mul, MvPolynomial.aeval_X, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
          Matrix.tail_cons, Matrix.head_cons]
        rw [mul_right_comm, ← Polynomial.C_mul, hstar_ζ₀, map_one, one_mul]
      have h2 : sp (MvPolynomial.X 1 * MvPolynomial.X 3) = 0 := by simp [sp]
      rw [h1, h2, zero_pow (by omega : m ≠ 0), sub_zero]
    have hsp_H : Polynomial.C ((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        sp (MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) =
        a_poly - b_poly := by
      rw [algHom_rename_ballDefectPoly sp P Q, hev_z_sp Q, hev_ξ_sp Q, ← hq₁_ζ₀_eq, mul_sub]
      congr 1
      · dsimp only [a_poly]
        rw [mul_comm (MvPolynomial.aeval _ Q) (Polynomial.C _), ← mul_assoc, ← Polynomial.C_mul]
        congr 2
        have hconj : q₁.eval ζ₀ * star (q₁.eval ζ₀) = ((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ) := by
          change q₁.eval ζ₀ * (starRingEnd ℂ) (q₁.eval ζ₀) = _
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [inv_mul_eq_iff_eq_mul₀ hqζ₀_c_ne, ← hconj, mul_comm (q₁.eval ζ₀), mul_assoc,
          mul_inv_cancel₀ hq₁_ζ₀, mul_one]
      · dsimp only [b_poly]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hev_z_sp (P j), hev_ξ_sp (P j)]
    have h1m_dvd : (Polynomial.X - 1) ^ 2 ∣ (1 - Polynomial.X : ℂ[X]) ^ m := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hm_ge2
      have hneg : (1 - Polynomial.X : ℂ[X]) = -(Polynomial.X - 1) := by ring
      rw [hk', hneg, pow_add _ 2 k', neg_sq]
      exact dvd_mul_right _ _
    obtain ⟨G₁, hG₁⟩ := h1m_dvd
    rw [map_mul, hsp_lhs, hG₁] at hsp
    refine ⟨Polynomial.C ((‖q₁.eval ζ₀‖ ^ 2 : ℝ) : ℂ)⁻¹ * (G₁ * sp F_rem), ?_⟩
    rw [← hsp_H, hsp]
    ring
  have hball_ab : ∀ w : ℂ, ‖w‖ < 1 → ‖b_poly.eval w‖ ≤ ‖a_poly.eval w‖ := by
    intro w hw
    let z_w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![ζ₀ * w, 0]
    let ζ_sp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![ζ₀, 0]
    have hzw_ball : z_w ∈ Metric.ball 0 1 := by
      rw [mem_ball_zero_iff]
      have hsq : ‖z_w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖ζ₀ * w‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = ‖w‖ ^ 2
        rw [norm_mul, hζ₀_norm, one_mul, norm_zero, zero_pow two_ne_zero, add_zero]
      have hw_sq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      nlinarith [norm_nonneg z_w]
    have hζsp_sphere : ζ_sp ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖ζ_sp‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        change ‖ζ₀‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1
        rw [hζ₀_norm, norm_zero, one_pow, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg ζ_sp]
    let p_w : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval ![ζ₀ * w, 0] (P j))
    let p_1 : EuclideanSpace ℂ (Fin N) :=
      WithLp.toLp 2 (fun j ↦ MvPolynomial.eval ![ζ₀, 0] (P j))
    have hp1_norm : ‖p_1‖ = ‖q₁.eval ζ₀‖ := by
      have hsq : ‖p_1‖ ^ 2 = ‖q₁.eval ζ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, hq₁_ζ₀_eq]
        have hf1 : (fun i : Fin 2 ↦ ζ_sp i) = ![ζ₀, 0] := by ext i; fin_cases i <;> rfl
        simpa [p_1, hf1] using hsphere ζ_sp hζsp_sphere
      nlinarith [norm_nonneg p_1, norm_nonneg (q₁.eval ζ₀)]
    have hpw_le : ‖p_w‖ ≤ ‖MvPolynomial.eval ![ζ₀ * w, 0] Q‖ := by
      have hlt := hball_lt z_w hzw_ball
      have hfw : (fun i : Fin 2 ↦ z_w i) = ![ζ₀ * w, 0] := by ext i; fin_cases i <;> rfl
      rw [hfw, ← EuclideanSpace.norm_sq_eq p_w] at hlt
      nlinarith [norm_nonneg p_w, norm_nonneg (MvPolynomial.eval ![ζ₀ * w, 0] Q)]
    have hinner_eq : ∑ j : Fin N, MvPolynomial.eval ![ζ₀ * w, 0] (P j) *
        star (MvPolynomial.eval ![ζ₀, 0] (P j)) = ⟪p_1, p_w⟫_ℂ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = MvPolynomial.eval ![ζ₀ * w, 0] (P j) *
        (starRingEnd ℂ) (MvPolynomial.eval ![ζ₀, 0] (P j))
      rfl
    rw [hb_eval, ha_eval, hinner_eq, norm_mul, norm_mul, norm_inv, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hqζ₀_pos.le]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) p_1 p_w
    rw [hp1_norm] at hcs
    have hq_pos : 0 < ‖q₁.eval ζ₀‖ := norm_pos_iff.mpr hq₁_ζ₀
    calc
      (‖q₁.eval ζ₀‖ ^ 2)⁻¹ * ‖⟪p_1, p_w⟫_ℂ‖
        ≤ (‖q₁.eval ζ₀‖ ^ 2)⁻¹ * (‖q₁.eval ζ₀‖ * ‖p_w‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hqζ₀_pos.le)
      _ = ‖q₁.eval ζ₀‖⁻¹ * ‖p_w‖ := by
          rw [sq, mul_inv, ← mul_assoc, mul_assoc ‖q₁.eval ζ₀‖⁻¹,
            inv_mul_cancel₀ hq_pos.ne', mul_one]
      _ ≤ ‖q₁.eval ζ₀‖⁻¹ * ‖MvPolynomial.eval ![ζ₀ * w, 0] Q‖ :=
          mul_le_mul_of_nonneg_left hpw_le (inv_nonneg.mpr hq_pos.le)
  exact not_norm_le_of_sq_sub_dvd_ball ha1 hab_ne hdvd_ab hball_ab

/-- **Fixed-point-freeness of rational unitary invariant subgroups**: if `f` maps `Metric.ball 0 1`
properly into `Metric.ball 0 1` and is rational without poles on `Metric.ball 0 1`, then
`unitaryInvariantSubgroup f` acts fixed-point-freely on `EuclideanSpace ℂ (Fin n) \ {0}`. -/
theorem isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1)) :
    IsFixedPointFreeUnitarySubgroup (unitaryInvariantSubgroup f) := by
  intro U hU hU1 v hv hUv
  have hfin := finite_unitaryInvariantSubgroup_of_isRationalProperBallMap hf_holo hf hf_prop hf_rat
  have : Finite (unitaryInvariantSubgroup f) := hfin.to_subtype
  have hU_fin : IsOfFinOrder (⟨U, hU⟩ : unitaryInvariantSubgroup f) :=
    isOfFinOrder_of_finite _
  obtain ⟨m₀, hm₀_pos, hUm₀⟩ := isOfFinOrder_iff_pow_eq_one.mp hU_fin
  have hUm₀_val : U ^ m₀ = 1 := congrArg Subtype.val hUm₀
  obtain ⟨P_U, d_U, hd_norm, hP_diag⟩ := exists_unitary_conj_diagonal U
  let w_v : EuclideanSpace ℂ (Fin n) := unitaryLinearIsometryEquiv P_U v
  have hw_v_ne : w_v ≠ 0 :=
    fun h0 ↦ hv ((map_eq_zero_iff _ (unitaryLinearIsometryEquiv P_U).injective).mp h0)
  have hex_i₁ : ∃ i₁ : Fin n, d_U i₁ = 1 := by
    have hex_nz : ∃ i₁ : Fin n, w_v i₁ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw_v_ne (by ext i; exact hall i)
    obtain ⟨i₁, hi₁_nz⟩ := hex_nz
    have hdiag_fix : unitaryLinearIsometryEquiv (MulAut.conj P_U U) w_v = w_v := by
      dsimp only [w_v, MulAut.conj_apply]
      rw [unitaryLinearIsometryEquiv_mul_apply,
        unitaryLinearIsometryEquiv_mul_apply,
        ← unitaryLinearIsometryEquiv_mul_apply P_U⁻¹, inv_mul_cancel,
        unitaryLinearIsometryEquiv_one]
      change unitaryLinearIsometryEquiv P_U (unitaryLinearIsometryEquiv U v) = _
      rw [hUv]
    have hc := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x i₁) hdiag_fix
    simp only [unitaryLinearIsometryEquiv_apply, hP_diag, Matrix.mulVec_diagonal] at hc
    have hsub : (d_U i₁ - 1) * w_v i₁ = 0 := by linear_combination hc
    exact ⟨i₁, sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hi₁_nz)⟩
  have hex_i₂ : ∃ i₂ : Fin n, d_U i₂ ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hU1
    apply (MulAut.conj P_U).injective
    apply Subtype.ext
    rw [hP_diag]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, hall]
  obtain ⟨i₁, hi₁⟩ := hex_i₁
  obtain ⟨i₂, hi₂⟩ := hex_i₂
  have hi₁_ne_i₂ : i₁ ≠ i₂ := fun h ↦ hi₂ (h ▸ hi₁)
  let ζ : ℂ := d_U i₂
  have hζ_norm : ‖ζ‖ = 1 := hd_norm i₂
  have hζ_pow : ζ ^ m₀ = 1 := by
    have hconj_pow : ((MulAut.conj P_U U) ^ m₀).1 i₂ i₂ = 1 := by
      rw [← map_pow, hUm₀_val, map_one]
      simp
    have hdiag_pow : ∀ r : ℕ, ((MulAut.conj P_U U) ^ r).1 =
        Matrix.diagonal (fun i ↦ d_U i ^ r) := by
      intro r
      induction r with
      | zero => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
      | succ r ih =>
        change ((MulAut.conj P_U U) ^ r).1 * (MulAut.conj P_U U).1 = _
        rw [ih, hP_diag, Matrix.diagonal_mul_diagonal]
        rfl
    rw [hdiag_pow m₀, Matrix.diagonal_apply_eq] at hconj_pow
    exact hconj_pow
  let m : ℕ := orderOf ζ
  have hm_pos : 0 < m :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m₀, hm₀_pos, hζ_pow⟩)
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hζ1 : ζ ^ 1 = 1 := hm1 ▸ pow_orderOf_eq_one ζ
    exact hi₂ (by simpa using hζ1)
  have hζ_prim : IsPrimitiveRoot ζ m := IsPrimitiveRoot.iff_orderOf.mpr rfl
  let e₁ : EuclideanSpace ℂ (Fin n) :=
    unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i₁ 1)
  let e₂ : EuclideanSpace ℂ (Fin n) :=
    unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i₂ 1)
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [(unitaryLinearIsometryEquiv P_U⁻¹).norm_map]; simp
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp [e₂]; rw [(unitaryLinearIsometryEquiv P_U⁻¹).norm_map]; simp
  have horth : ⟪e₁, e₂⟫_ℂ = 0 := by
    dsimp [e₁, e₂]
    rw [(unitaryLinearIsometryEquiv P_U⁻¹).inner_map_map, PiLp.inner_apply]
    simp [PiLp.single_apply, hi₁_ne_i₂]
  have hUe_diag : ∀ i : Fin n,
      unitaryLinearIsometryEquiv U
        (unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i 1)) =
        d_U i • unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i 1) := by
    intro i
    apply (unitaryLinearIsometryEquiv P_U).injective
    rw [map_smul]
    have h1 : unitaryLinearIsometryEquiv P_U
        (unitaryLinearIsometryEquiv U
          (unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i 1))) =
        unitaryLinearIsometryEquiv (MulAut.conj P_U U) (EuclideanSpace.single i 1) := by
      dsimp only [MulAut.conj_apply]
      rw [← unitaryLinearIsometryEquiv_mul_apply,
        ← unitaryLinearIsometryEquiv_mul_apply]
    have h2 : unitaryLinearIsometryEquiv P_U
        (unitaryLinearIsometryEquiv P_U⁻¹ (EuclideanSpace.single i 1)) =
        EuclideanSpace.single i 1 := by
      rw [← unitaryLinearIsometryEquiv_mul_apply, mul_inv_cancel,
        unitaryLinearIsometryEquiv_one]; rfl
    rw [h1, h2]
    ext k
    rw [unitaryLinearIsometryEquiv_apply, hP_diag, Matrix.mulVec_diagonal]
    simp only [PiLp.single_apply, PiLp.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hk
    · subst hk; rfl
    · rfl
  have hUe₁ : unitaryLinearIsometryEquiv U e₁ = (1 : ℂ) • e₁ := by
    simpa [e₁, hi₁] using hUe_diag i₁
  have hUe₂ : unitaryLinearIsometryEquiv U e₂ = ζ • e₂ := hUe_diag i₂
  let ι := twoEigenSlice e₁ e₂ he₁_norm he₂_norm horth
  have hfι_maps := mapsTo_ball_comp_linearIsometry hf ι
  have hfι_prop := isProperMap_ball_comp_linearIsometry hf hf_prop ι
  have hfι_rat := isRationalBallMapOn_comp_linearMap hf_rat ι.toLinearMap
    (fun w hw ↦ by simpa [mem_ball_zero_iff] using hw)
  obtain ⟨h, hh_maps, hh0, _, hh_prop, hh_rat, hh_inv⟩ :=
    exists_origin_normalized_rationalProperBallMap hfι_maps hfι_prop hfι_rat
  obtain ⟨P, Q, hQ0, _, hPQ, _, hinv_h, hball_lt, hsphere_eq⟩ :=
    exists_reduced_mvPolynomial_of_isRationalProperBallMap hh_maps hh_prop hh_rat
  have hP0 : ∀ j : Fin N, MvPolynomial.eval 0 (P j) = 0 := by
    intro j
    have h0_b2 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ Metric.ball 0 1 := mem_ball_self zero_lt_one
    have hj := hPQ 0 h0_b2 j
    have hz0 : (fun i : Fin 2 ↦ (0 : EuclideanSpace ℂ (Fin 2)) i) = 0 := rfl
    rw [hh0, PiLp.zero_apply, hz0, hQ0, div_one] at hj
    exact hj.symm
  have hUk_e₁ : ∀ k : ℕ, unitaryLinearIsometryEquiv (U ^ k) e₁ = (1 : ℂ) • e₁ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', unitaryLinearIsometryEquiv_mul_apply, ih, map_smul, hUe₁, smul_smul,
        mul_one]
  have hUk_e₂ : ∀ k : ℕ, unitaryLinearIsometryEquiv (U ^ k) e₂ = (ζ ^ k) • e₂ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', unitaryLinearIsometryEquiv_mul_apply, ih, map_smul, hUe₂,
        smul_smul, pow_succ]
  have hdvd_k : ∀ k ∈ Finset.range m,
      linKernel 1 (ζ ^ k) ∣
        MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    intro k _
    have hUk_mem : U ^ k ∈ unitaryInvariantSubgroup f :=
      (unitaryInvariantSubgroup f).pow_mem hU k
    have hζk_norm : ‖ζ ^ k‖ = 1 := by rw [norm_pow, hζ_norm, one_pow]
    have hD_mem :
        diagUnitary2 1 (ζ ^ k) norm_one hζk_norm ∈ unitaryInvariantSubgroup h := by
      rw [hh_inv]
      exact diagUnitary2_mem_slice_invariant he₁_norm he₂_norm horth hUk_mem norm_one hζk_norm
        (hUk_e₁ k) (hUk_e₂ k)
    obtain ⟨hQ_k, hP_k⟩ := hinv_h _ hD_mem
    exact linKernel_dvd_ballDefectPoly_of_diag_mem hsphere_eq norm_one hζk_norm hQ_k hP_k
  have hprod_dvd : (∏ k ∈ Finset.range m, linKernel 1 (ζ ^ k)) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    refine prod_dvd_of_irreducible_of_not_associated (Finset.range m)
      (fun k ↦ linKernel 1 (ζ ^ k))
      (fun _ _ ↦ irreducible_linKernel one_ne_zero)
      (fun j hj k hk hjk ↦ not_associated_linKernel (Or.inr fun hpow ↦ hjk
        (hζ_prim.pow_inj (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hpow)))
      hdvd_k
  have hprod_eq : ∏ k ∈ Finset.range m, linKernel 1 (ζ ^ k) =
      (1 - MvPolynomial.X 0 * MvPolynomial.X 2) ^ m -
        (MvPolynomial.X 1 * MvPolynomial.X 3) ^ m := by
    apply sub_eq_zero.mp
    have hunc : ∀ _ : Fin 4, ¬ (Set.univ : Set ℂ).Countable := fun _ hcnt ↦
      Set.not_countable_univ (α := ℝ)
        (Set.MapsTo.countable_of_injOn (fun _ _ ↦ trivial) Complex.ofReal_injective.injOn hcnt)
    refine MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero hunc fun x _ ↦ ?_
    rw [map_sub, map_prod, sub_eq_zero]
    have hlhs : ∏ k ∈ Finset.range m, MvPolynomial.eval x (linKernel 1 (ζ ^ k)) =
        ∏ k ∈ Finset.range m, ((1 - x 0 * x 2) - ζ ^ k * (x 1 * x 3)) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      simp [mul_assoc]
    rw [hlhs, complex_prod_sub_primitiveRoot_mul hm_pos hζ_prim]
    simp
  rw [hprod_eq] at hprod_dvd
  exact not_pow_sub_dvd_ballDefectPoly hm_ge2 hQ0 hP0 hball_lt hsphere_eq hprod_dvd

/-- **Positive-cone Cauchy–Schwarz obstruction**: distinct unit complex numbers `μ₁ ≠ μ₂` with
`linKernel μ₁ μ₂` dividing the `Fin 4`-reindexed `ballDefectPoly P Q` cannot satisfy
`μ₁ u + μ₂ v = 1` with `u, v > 0`. -/
theorem not_cone_of_dvd_ballDefectPoly {N : ℕ}
    {h : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin N)}
    (hh : Set.MapsTo h (Metric.ball 0 1) (Metric.ball 0 1))
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hQ0 : MvPolynomial.eval 0 Q = 1)
    (hQ_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      MvPolynomial.eval (fun i ↦ z i) Q ≠ 0)
    (hPQ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ∀ j,
      h z j = MvPolynomial.eval (fun i ↦ z i) (P j) / MvPolynomial.eval (fun i ↦ z i) Q)
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    {μ₁ μ₂ : ℂ} (hμ₁ : ‖μ₁‖ = 1) (hμ₂ : ‖μ₂‖ = 1) (hne : μ₁ ≠ μ₂)
    (hdvd : linKernel μ₁ μ₂ ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q))
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hcone : μ₁ * (u : ℂ) + μ₂ * (v : ℂ) = 1) :
    False := by
  have huv_gt1 : 1 < u + v := by
    have htri : 1 ≤ u + v := by
      have h1 : ‖μ₁ * (u : ℂ) + μ₂ * (v : ℂ)‖ ≤ ‖μ₁ * (u : ℂ)‖ + ‖μ₂ * (v : ℂ)‖ :=
        norm_add_le _ _
      rw [hcone, norm_one, norm_mul, norm_mul, hμ₁, hμ₂, one_mul, one_mul, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hv.le] at h1
      exact h1
    rcases lt_or_eq_of_le htri with hlt | heq
    · exact hlt
    · exfalso
      have hsq1 : Complex.normSq (μ₁ * (u : ℂ) + μ₂ * (v : ℂ)) = 1 := by
        rw [hcone, map_one]
      rw [Complex.normSq_add, map_mul, map_mul, Complex.normSq_eq_norm_sq μ₁,
        Complex.normSq_eq_norm_sq μ₂, hμ₁, hμ₂, one_pow, one_mul, one_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal] at hsq1
      have hcross : ((μ₁ * (u : ℂ)) * (starRingEnd ℂ) (μ₂ * (v : ℂ))).re =
          u * v * (μ₁ * (starRingEnd ℂ) μ₂).re := by
        have hm : (μ₁ * (u : ℂ)) * (starRingEnd ℂ) (μ₂ * (v : ℂ)) =
            ((u * v : ℝ) : ℂ) * (μ₁ * (starRingEnd ℂ) μ₂) := by
          rw [map_mul, Complex.conj_ofReal]; push_cast; ring
        rw [hm, Complex.mul_re]
        simp
      rw [hcross] at hsq1
      have huv_sq : (u + v) ^ 2 = 1 := by rw [← heq]; ring
      have hlin : (2 * (u * v)) * ((μ₁ * (starRingEnd ℂ) μ₂).re - 1) = 0 := by
        linear_combination hsq1 - huv_sq
      have h2uv_ne : 2 * (u * v) ≠ 0 := mul_ne_zero two_ne_zero (mul_pos hu hv).ne'
      have hre1 : (μ₁ * (starRingEnd ℂ) μ₂).re = 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h2uv_ne)
      have hnsq : Complex.normSq (μ₁ * (starRingEnd ℂ) μ₂) = 1 := by
        rw [map_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
          hμ₁, hμ₂, one_pow, one_mul]
      rw [Complex.normSq_apply, hre1] at hnsq
      have him0 : (μ₁ * (starRingEnd ℂ) μ₂).im = 0 := by nlinarith
      have hprod1 : μ₁ * (starRingEnd ℂ) μ₂ = 1 := Complex.ext hre1 him0
      have hμ₂_conj : μ₂ * (starRingEnd ℂ) μ₂ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ₂, one_pow, Complex.ofReal_one]
      have hμ₂_ne : (starRingEnd ℂ) μ₂ ≠ 0 := fun h0 ↦ by simp [h0] at hμ₂_conj
      exact hne (mul_right_cancel₀ hμ₂_ne (hprod1.trans hμ₂_conj.symm))
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  let ru : ℝ := Real.sqrt u
  let rv : ℝ := Real.sqrt v
  have hru_pos : 0 < ru := Real.sqrt_pos.mpr hu
  have hrv_pos : 0 < rv := Real.sqrt_pos.mpr hv
  let U_tor : Fin 2 → Set ℂ :=
    ![(fun θ : ℝ ↦ (ru : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) '' Set.univ,
      (fun θ : ℝ ↦ (rv : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) '' Set.univ]
  have hU_unc : ∀ j : Fin 2, ¬ (U_tor j).Countable := by
    have h1 : ¬ ((fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ''
        (Set.univ : Set ℝ)).Countable :=
      Complex.uncountable_image_exp_I_mul Set.not_countable_univ
    intro j
    fin_cases j
    · intro hcnt
      refine h1 (Set.MapsTo.countable_of_injOn (f := fun z ↦ (ru : ℂ) * z)
        (fun z hz ↦ by rcases hz with ⟨θ, _, rfl⟩; exact ⟨θ, trivial, rfl⟩)
        (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hru_pos.ne')).injOn hcnt)
    · intro hcnt
      refine h1 (Set.MapsTo.countable_of_injOn (f := fun z ↦ (rv : ℂ) * z)
        (fun z hz ↦ by rcases hz with ⟨θ, _, rfl⟩; exact ⟨θ, trivial, rfl⟩)
        (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hrv_pos.ne')).injOn hcnt)
  have hex_w₂ : ∃ w ∈ Set.univ.pi U_tor, MvPolynomial.eval w Q ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hQ_ne (MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero hU_unc hall)
  obtain ⟨w_raw, hw_mem, hQw₂⟩ := hex_w₂
  let w₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 w_raw
  have hw₂_0 : ‖w₂ 0‖ ^ 2 = u := by
    rcases Set.mem_univ_pi.mp hw_mem 0 with ⟨θ, _, hθ⟩
    change ‖w_raw 0‖ ^ 2 = u
    rw [← hθ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hru_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hu.le]
  have hw₂_1 : ‖w₂ 1‖ ^ 2 = v := by
    rcases Set.mem_univ_pi.mp hw_mem 1 with ⟨θ, _, hθ⟩
    change ‖w_raw 1‖ ^ 2 = v
    rw [← hθ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hrv_pos.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Real.sq_sqrt hv.le]
  have hconj_mul (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    change z * (starRingEnd ℂ) z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  let pt₂ : Fin 4 → ℂ := ![w₂ 0, w₂ 1, star (w₂ 0), star (w₂ 1)]
  have hHw₂ : ‖MvPolynomial.eval (fun i ↦ w₂ i) Q‖ ^ 2 =
      ∑ j : Fin N, ‖MvPolynomial.eval (fun i ↦ w₂ i) (P j)‖ ^ 2 := by
    obtain ⟨F, hF⟩ := hdvd
    have hev := congrArg (MvPolynomial.eval pt₂) hF
    have hL0 : MvPolynomial.eval pt₂ (linKernel μ₁ μ₂) = 0 := by
      dsimp only [pt₂]
      simp only [eval_linKernel, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two,
        Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons,
        Matrix.cons_val_one, Matrix.cons_val_three]
      rw [mul_assoc μ₁, mul_assoc μ₂, hconj_mul (w₂ 0), hconj_mul (w₂ 1), hw₂_0, hw₂_1]
      linear_combination -hcone
    have hp01 : ![pt₂ 0, pt₂ 1] = fun i : Fin 2 ↦ w₂ i := by ext i; fin_cases i <;> rfl
    have hp23 : ![pt₂ 2, pt₂ 3] = fun i : Fin 2 ↦ star (w₂ i) := by ext i; fin_cases i <;> rfl
    rw [map_mul, hL0, zero_mul, eval_rename_ballDefectPoly, hp01, hp23] at hev
    simp_rw [eval_conjMvPolynomial, hconj_mul] at hev
    rw [← Complex.ofReal_sum, ← Complex.ofReal_sub] at hev
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hev)
  let y₂ : EuclideanSpace ℂ (Fin N) :=
    WithLp.toLp 2 (fun j ↦ MvPolynomial.eval (fun i ↦ w₂ i) (P j) /
      MvPolynomial.eval (fun i ↦ w₂ i) Q)
  have hy₂_norm : ‖y₂‖ = 1 := by
    have hQpos : 0 < ‖MvPolynomial.eval (fun i ↦ w₂ i) Q‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hQw₂) 2
    have hsq : ‖y₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hdiv : ∑ j : Fin N, ‖y₂ j‖ ^ 2 =
           (∑ j, ‖MvPolynomial.eval (fun i ↦ w₂ i) (P j)‖ ^ 2) /
             ‖MvPolynomial.eval (fun i ↦ w₂ i) Q‖ ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change ‖MvPolynomial.eval (fun i ↦ w₂ i) (P j) /
          MvPolynomial.eval (fun i ↦ w₂ i) Q‖ ^ 2 = _
        rw [norm_div, div_pow]
      rw [hdiv, ← hHw₂, div_self hQpos.ne']
    nlinarith [norm_nonneg y₂]
  have huv_pos : 0 < u + v := by linarith
  let w₁ : EuclideanSpace ℂ (Fin 2) := (((u + v)⁻¹ : ℝ) : ℂ) • w₂
  have hw₁_ball : w₁ ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff]
    have hsq : ‖w₁‖ ^ 2 = (u + v)⁻¹ := by
      dsimp only [w₁]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr huv_pos.le), mul_pow,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hw₂_0, hw₂_1]
      field_simp [huv_pos.ne']
    have hinv_lt1 : (u + v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ huv_gt1
    nlinarith [norm_nonneg w₁]
  obtain ⟨F₀, hF₀⟩ := sphereKernel4_dvd_rename_ballDefectPoly hsphere
  let pt₁₂ : Fin 4 → ℂ := ![w₁ 0, w₁ 1, star (w₂ 0), star (w₂ 1)]
  have hL₁₂ : MvPolynomial.eval pt₁₂
      (1 - MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3) = 0 := by
    dsimp only [pt₁₂, w₁]
    simp only [map_sub, map_one, map_mul, MvPolynomial.eval_X, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_three,
      PiLp.smul_apply, smul_eq_mul]
    rw [mul_assoc, mul_assoc, hconj_mul (w₂ 0), hconj_mul (w₂ 1), hw₂_0, hw₂_1]
    have huv_c : (u : ℂ) + (v : ℂ) ≠ 0 := by exact_mod_cast huv_pos.ne'
    push_cast
    field_simp [huv_c]
    ring
  have hev₁₂ := congrArg (MvPolynomial.eval pt₁₂) hF₀
  have hp12_01 : ![pt₁₂ 0, pt₁₂ 1] = fun i : Fin 2 ↦ w₁ i := by ext i; fin_cases i <;> rfl
  have hp12_23 : ![pt₁₂ 2, pt₁₂ 3] = fun i : Fin 2 ↦ star (w₂ i) := by ext i; fin_cases i <;> rfl
  rw [map_mul, hL₁₂, zero_mul, eval_rename_ballDefectPoly, hp12_01, hp12_23] at hev₁₂
  simp_rw [eval_conjMvPolynomial] at hev₁₂
  have hQw₁ : MvPolynomial.eval (fun i ↦ w₁ i) Q ≠ 0 := hQ_ball w₁ hw₁_ball
  have hinner_one : ⟪y₂, h w₁⟫_ℂ = 1 := by
    rw [PiLp.inner_apply]
    have hsum : ∑ j : Fin N, inner ℂ (y₂ j) (h w₁ j) =
        (∑ j : Fin N, MvPolynomial.eval (fun i ↦ w₁ i) (P j) *
          star (MvPolynomial.eval (fun i ↦ w₂ i) (P j))) /
        (MvPolynomial.eval (fun i ↦ w₁ i) Q *
          star (MvPolynomial.eval (fun i ↦ w₂ i) Q)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hPQ w₁ hw₁_ball j]
      change (MvPolynomial.eval (fun i ↦ w₁ i) (P j) / MvPolynomial.eval (fun i ↦ w₁ i) Q) *
        star (MvPolynomial.eval (fun i ↦ w₂ i) (P j) / MvPolynomial.eval (fun i ↦ w₂ i) Q) = _
      rw [star_div₀, div_mul_div_comm]
    rw [hsum, div_eq_one_iff_eq (mul_ne_zero hQw₁ (star_ne_zero.mpr hQw₂))]
    exact (sub_eq_zero.mp hev₁₂).symm
  have hcs := norm_inner_le_norm (𝕜 := ℂ) y₂ (h w₁)
  have hhw₁_lt : ‖h w₁‖ < 1 := mem_ball_zero_iff.mp (hh hw₁_ball)
  rw [hinner_one, norm_one, hy₂_norm, one_mul] at hcs
  linarith

/-- **Angular Cauchy–Schwarz obstruction**: for `m ≥ 2` and `ζ₀ = exp(2πI / m)`, exponents `a, b`
with `0 < 2 a < m`, `m < 2 b < 2 m`, and `m < 2 (b - a)` cannot satisfy
`linKernel (ζ₀ ^ a) (ζ₀ ^ b) ∣ ballDefectPoly P Q`. -/
theorem not_angle_cone_of_dvd_ballDefectPoly {N m : ℕ} (hm : 2 ≤ m)
    {h : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin N)}
    (hh : Set.MapsTo h (Metric.ball 0 1) (Metric.ball 0 1))
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hQ0 : MvPolynomial.eval 0 Q = 1)
    (hQ_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1,
      MvPolynomial.eval (fun i ↦ z i) Q ≠ 0)
    (hPQ : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1, ∀ j,
      h z j = MvPolynomial.eval (fun i ↦ z i) (P j) / MvPolynomial.eval (fun i ↦ z i) Q)
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    {a b : ℕ} (ha_pos : 0 < a) (ha_half : 2 * a < m)
    (hb_half : m < 2 * b) (hb_lt : b < m) (hdiff : m < 2 * (b - a))
    (hdvd : linKernel (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ a)
      (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ b) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) :
    False := by
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let φ₁ : ℝ := 2 * Real.pi * (a : ℝ) / (m : ℝ)
  let φ₂ : ℝ := 2 * Real.pi * (b : ℝ) / (m : ℝ)
  have hζa : ζ₀ ^ a = Complex.exp ((φ₁ : ℂ) * Complex.I) := by
    dsimp only [ζ₀, φ₁]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζb : ζ₀ ^ b = Complex.exp ((φ₂ : ℂ) * Complex.I) := by
    dsimp only [ζ₀, φ₂]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hφ₁_Ioo : 0 < φ₁ ∧ φ₁ < Real.pi := by
    dsimp only [φ₁]
    have _ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have h2a_r : 2 * (a : ℝ) < (m : ℝ) := by exact_mod_cast ha_half
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsin_φ₁ : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁_Ioo.1 hφ₁_Ioo.2
  have hsin_neg_pi : ∀ θ : ℝ, Real.pi < θ → θ < 2 * Real.pi → Real.sin θ < 0 := fun θ h1 h2 ↦ by
    have hs : Real.sin θ = -Real.sin (θ - Real.pi) := by
      have hsub : θ = (θ - Real.pi) + Real.pi := by ring
      conv_lhs => rw [hsub, Real.sin_add_pi]
    rw [hs, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2b_r : (m : ℝ) < 2 * (b : ℝ) := by exact_mod_cast hb_half
  have hb_r : (b : ℝ) < (m : ℝ) := by exact_mod_cast hb_lt
  have hsin_φ₂ : Real.sin φ₂ < 0 := by
    apply hsin_neg_pi
    · dsimp only [φ₂]; rw [lt_div_iff₀ hm_pos]; nlinarith [Real.pi_pos]
    · dsimp only [φ₂]; rw [div_lt_iff₀ hm_pos]; nlinarith [Real.pi_pos]
  have hab_le : a ≤ b := by omega
  have hdiff_r : (m : ℝ) < 2 * ((b : ℝ) - (a : ℝ)) := by
    have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab_le
    rw [← hcast]
    exact_mod_cast hdiff
  have hsin_diff : Real.sin (φ₂ - φ₁) < 0 := by
    apply hsin_neg_pi
    · dsimp only [φ₁, φ₂]
      rw [← sub_div, ← mul_sub, lt_div_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    · dsimp only [φ₁, φ₂]
      have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      rw [← sub_div, ← mul_sub, div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
  let u : ℝ := Real.sin φ₂ / Real.sin (φ₂ - φ₁)
  let v : ℝ := -Real.sin φ₁ / Real.sin (φ₂ - φ₁)
  have hu_pos : 0 < u := div_pos_of_neg_of_neg hsin_φ₂ hsin_diff
  have hv_pos : 0 < v := div_pos_of_neg_of_neg (neg_lt_zero.mpr hsin_φ₁) hsin_diff
  have hcone : ζ₀ ^ a * (u : ℂ) + ζ₀ ^ b * (v : ℂ) = 1 := by
    rw [hζa, hζb]
    apply Complex.ext
    · dsimp only [u, v]
      rw [Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, mul_zero, mul_zero, sub_zero, sub_zero]
      have hden_ne : Real.sin (φ₂ - φ₁) ≠ 0 := hsin_diff.ne
      field_simp [hden_ne]
      rw [Real.sin_sub]
      ring
    · dsimp only [u, v]
      rw [Complex.add_im, Complex.mul_im, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_im, mul_zero, mul_zero, zero_add, zero_add]
      field_simp [hsin_diff.ne]
      ring
  have hnorm_a : ‖ζ₀ ^ a‖ = 1 := by rw [hζa, Complex.norm_exp_ofReal_mul_I]
  have hnorm_b : ‖ζ₀ ^ b‖ = 1 := by rw [hζb, Complex.norm_exp_ofReal_mul_I]
  have hne_ab : ζ₀ ^ a ≠ ζ₀ ^ b := by
    intro heq
    have him := congrArg Complex.im heq
    rw [hζa, hζb, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im] at him
    linarith
  exact not_cone_of_dvd_ballDefectPoly hh hQ0 hQ_ball hPQ hsphere hnorm_a hnorm_b hne_ab
    hdvd hu_pos hv_pos hcone

end FixedPointFreeAndCone

end PaperLib.SeveralComplexVariables

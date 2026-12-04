/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.ProperBallMap.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import PaperLib.Analysis.SeveralComplexVariables.BallMapPolarization
import PaperLib.Analysis.SeveralComplexVariables.DenominatorClearing
import PaperLib.Analysis.SeveralComplexVariables.SphereKernelFactors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Eigenvalue Squaring Law for Rational Ball Maps

This module proves the Lichtblau–D'Angelo pairwise eigenvalue squaring theorem
(`odd_and_sq_of_two_eigenvalues_isRationalProperBallMap`): for any unitary symmetry
`U ∈ PaperLib.ProperBallMap.unitaryInvariantSubgroup f` of multiplicative order `m ≥ 2` of a
rational proper holomorphic ball map `f` without poles on `Metric.ball 0 1`, any two distinct
eigenvalues `α ≠ β` on orthonormal eigenvectors force `m` to be odd and satisfy
`β = α ^ 2 ∨ α = β ^ 2`.

## Main results

* `PaperLib.SeveralComplexVariables.odd_and_sq_of_two_eigenvalues_isRationalProperBallMap`:
  pairwise odd-order squaring relation for distinct eigenvalues on `unitaryInvariantSubgroup f`.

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

section EigenvaluePair

private lemma exists_pow_two_mul_odd :
    ∀ (m : ℕ), 1 ≤ m → ∃ e b : ℕ, Odd b ∧ m = 2 ^ e * b
  | 0, hm => by omega
  | m + 1, _ => by
    by_cases hodd : Odd (m + 1)
    · exact ⟨0, m + 1, hodd, by simp⟩
    · have heven : Even (m + 1) := Nat.not_odd_iff_even.mp hodd
      obtain ⟨k, hk⟩ := heven
      have hk_pos : 1 ≤ k := by omega
      have _hk_lt : k < m + 1 := by omega
      obtain ⟨e, b, hb_odd, hkeq⟩ := exists_pow_two_mul_odd k hk_pos
      exact ⟨e + 1, b, hb_odd, by rw [hk, ← two_mul, hkeq, pow_succ']; ring⟩
termination_by m => m

private lemma exists_coprime_mul_mod_one {r m : ℕ} (hm : 2 ≤ m) (hcop : Nat.Coprime r m) :
    ∃ c : ℕ, c < m ∧ (r * c) % m = 1 := by
  let f : Fin m → Fin m := fun x ↦ ⟨(r * x.1) % m, Nat.mod_lt _ (by omega)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have hmod : (r * x.1) % m = (r * y.1) % m := congrArg Fin.val hxy
    wlog hle : x.1 ≤ y.1 generalizing x y
    · exact (this hxy.symm hmod.symm (by omega)).symm
    have hdvd : m ∣ r * (y.1 - x.1) := by
      have hm1 := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left r hle)).mp hmod
      rwa [← Nat.mul_sub_left_distrib] at hm1
    have hdvd_diff : m ∣ y.1 - x.1 := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hdiff_lt : y.1 - x.1 < m := by omega
    have hdiff0 : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_diff hdiff_lt
    exact Fin.ext (by omega)
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hinj ⟨1, by omega⟩
  exact ⟨c.1, c.2, congrArg Fin.val hc⟩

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
      change (∑ s ∈ p.support, (if p.totalDegree = s.sum (fun _ e ↦ e) then
          MvPolynomial.monomial s (p.coeff s) else 0)).coeff α = 0 at hcα
      have hsum_coeff : (∑ s ∈ p.support, (if p.totalDegree = s.sum (fun _ e ↦ e) then
          MvPolynomial.monomial s (p.coeff s) else 0)).coeff α = p.coeff α := by
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
        · have hd : p.totalDegree = α.sum (fun _ e ↦ e) := hα_max
          simp [hd]
        · intro s _ hs_ne
          split_ifs
          · simp [MvPolynomial.coeff_monomial, hs_ne]
          · rfl
        · exact fun hn ↦ False.elim (hn hα_mem)
      rw [hsum_coeff] at hcα
      exact MvPolynomial.mem_support_iff.mp hα_mem hcα
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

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
  have h1 : ∀ q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (MvPolynomial.rename Sum.inl q) =
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] q := fun q ↦ by
    rw [← AlgHom.comp_apply]; exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp <;> rfl) q
  have h2 : ∀ q : MvPolynomial (Fin 2) ℂ,
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (MvPolynomial.rename Sum.inr q) =
        MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] q := fun q ↦ by
    rw [← AlgHom.comp_apply]; exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i <;> simp <;> rfl) q
  rw [← AlgHom.comp_apply, algHom_ballDefectPoly]; simp only [AlgHom.comp_apply, h1, h2]

private lemma even_neg_eigenvalues_degree_bounds {N r : ℕ} (hr2 : 2 ≤ r)
    {h : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin N)}
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hQ0 : MvPolynomial.eval 0 Q = 1) (hP0 : ∀ j : Fin N, MvPolynomial.eval 0 (P j) = 0)
    (hinv_h : ∀ U ∈ unitaryInvariantSubgroup h,
      MvPolynomial.aeval (unitaryMvPolySubst U) Q = Q ∧
        ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) = P j)
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    {η : ℂ} (hη_norm : ‖η‖ = 1) (hη_prim : IsPrimitiveRoot η (2 * r))
    (hD_mem : ∀ k : ℕ, diagUnitary2 (η ^ k) ((-η) ^ k)
      (by rw [norm_pow, hη_norm, one_pow])
      (by rw [norm_pow, norm_neg, hη_norm, one_pow]) ∈ unitaryInvariantSubgroup h) :
    ∃ (M : ℕ) (T₀ : MvPolynomial (Fin 4) ℂ),
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) =
        ((1 - (MvPolynomial.X 0 * MvPolynomial.X 2 + MvPolynomial.X 1 * MvPolynomial.X 3) ^ r) *
          (1 + (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3) ^ r)) *
          T₀ ∧
      2 * r ≤ M ∧ T₀.totalDegree ≤ 2 * M - 4 * r ∧ Q.totalDegree ≤ M - 2 * r ∧
      M = Finset.univ.sup (fun j ↦ (P j).totalDegree) := by
  classical
  have hr_pos : 1 ≤ r := by omega
  have hdvd_k : ∀ k ∈ Finset.range (2 * r),
      linKernel (η ^ k) ((-η) ^ k) ∣
        MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    intro k _
    have h1 : ‖η ^ k‖ = 1 := by rw [norm_pow, hη_norm, one_pow]
    have h2 : ‖(-η) ^ k‖ = 1 := by rw [norm_pow, norm_neg, hη_norm, one_pow]
    obtain ⟨hQk, hPk⟩ := hinv_h _ (hD_mem k)
    exact linKernel_dvd_ballDefectPoly_of_diag_mem hsphere h1 h2 hQk hPk
  have hprod_dvd : (∏ k ∈ Finset.range (2 * r), linKernel (η ^ k) ((-η) ^ k)) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    refine prod_dvd_of_irreducible_of_not_associated (Finset.range (2 * r))
      (fun k ↦ linKernel (η ^ k) ((-η) ^ k))
      (fun k _ ↦ irreducible_linKernel (pow_ne_zero k (hη_prim.ne_zero (by omega))))
      (fun j hj k hk hjk ↦ not_associated_linKernel (Or.inl fun hpow ↦ hjk
        (hη_prim.pow_inj (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) hpow)))
      hdvd_k
  let X_var : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2
  let Y_var : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1 * MvPolynomial.X 3
  let K0 : MvPolynomial (Fin 4) ℂ := (1 - (X_var + Y_var) ^ r) * (1 + (X_var - Y_var) ^ r)
  have hηr_neg1 : η ^ r = -1 := by
    have hsq : (η ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm r 2, hη_prim.pow_eq_one]
    have hne1 : η ^ r ≠ 1 := fun h1 ↦
      Nat.not_dvd_of_pos_of_lt hr_pos (by omega : r < 2 * r)
        ((hη_prim.pow_eq_one_iff_dvd r).mp h1)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hη2_prim : IsPrimitiveRoot (η ^ 2) r := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← pow_mul, hη_prim.pow_eq_one], fun l hl ↦ ?_⟩
    rw [← pow_mul] at hl
    exact (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp ((hη_prim.pow_eq_one_iff_dvd (2 * l)).mp hl)
  have hprod_eq_K0 : ∏ k ∈ Finset.range (2 * r), linKernel (η ^ k) ((-η) ^ k) = K0 := by
    apply sub_eq_zero.mp
    have hunc : ∀ _ : Fin 4, ¬ (Set.univ : Set ℂ).Countable := fun _ hcnt ↦
      Set.not_countable_univ (α := ℝ)
        (Set.MapsTo.countable_of_injOn (fun _ _ ↦ trivial) Complex.ofReal_injective.injOn hcnt)
    refine MvPolynomial.eq_zero_of_uncountable_pi_eval_eq_zero hunc fun w _ ↦ ?_
    rw [map_sub, map_prod, sub_eq_zero]
    let x := w 0 * w 2
    let y := w 1 * w 3
    have hsplit_range : ∀ m : ℕ, ∀ g : ℕ → ℂ,
        ∏ k ∈ Finset.range (2 * m), g k =
          (∏ j ∈ Finset.range m, g (2 * j)) * (∏ j ∈ Finset.range m, g (2 * j + 1)) := by
      intro m g
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih,
          Finset.prod_range_succ, Finset.prod_range_succ]; ring
    have hlhs : ∏ k ∈ Finset.range (2 * r), MvPolynomial.eval w (linKernel (η ^ k) ((-η) ^ k)) =
        ∏ k ∈ Finset.range (2 * r), (1 - η ^ k * x - (-η) ^ k * y) :=
      Finset.prod_congr rfl fun k _ ↦ by simp [x, y, mul_assoc]
    rw [hlhs, hsplit_range r]
    have heven_p : ∏ j ∈ Finset.range r, (1 - η ^ (2 * j) * x - (-η) ^ (2 * j) * y) =
        1 - (x + y) ^ r := by
      have hcongr : ∏ j ∈ Finset.range r, (1 - η ^ (2 * j) * x - (-η) ^ (2 * j) * y) =
          ∏ j ∈ Finset.range r, (1 - (η ^ 2) ^ j * (x + y)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [pow_mul, pow_mul, neg_sq]; ring
      rw [hcongr, complex_prod_sub_primitiveRoot_mul hr_pos hη2_prim 1 (x + y), one_pow]
    have hodd_p : ∏ j ∈ Finset.range r, (1 - η ^ (2 * j + 1) * x - (-η) ^ (2 * j + 1) * y) =
        1 + (x - y) ^ r := by
      have hcongr : ∏ j ∈ Finset.range r, (1 - η ^ (2 * j + 1) * x - (-η) ^ (2 * j + 1) * y) =
          ∏ j ∈ Finset.range r, (1 - (η ^ 2) ^ j * (η * (x - y))) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [pow_add, pow_one, pow_add, pow_one, pow_mul, pow_mul, neg_sq]; ring
      rw [hcongr, complex_prod_sub_primitiveRoot_mul hr_pos hη2_prim 1 (η * (x - y)), one_pow,
        mul_pow, hηr_neg1]; ring
    rw [heven_p, hodd_p]; simp [K0, X_var, Y_var, x, y]
  rw [hprod_eq_K0] at hprod_dvd
  obtain ⟨T₀, hH_eq⟩ := hprod_dvd
  let H := MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)
  change H = K0 * T₀ at hH_eq
  let ξZero : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
  have hξZero_z : ∀ q : MvPolynomial (Fin 2) ℂ,
      ξZero (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] q) = q := fun q ↦ by
    have hcomp : ξZero.comp (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]) =
        AlgHom.id _ _ := MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [ξZero]
    exact DFunLike.congr_fun hcomp q
  have hξZero_ξ : ∀ q : MvPolynomial (Fin 2) ℂ,
      ξZero (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial q)) =
        MvPolynomial.C (star (MvPolynomial.eval 0 q)) := by
    intro q
    have hcomp : ξZero.comp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]) =
        (Algebra.ofId ℂ (MvPolynomial (Fin 2) ℂ)).comp (MvPolynomial.aeval 0) := by
      apply MvPolynomial.algHom_ext; intro i
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      fin_cases i <;> simp [ξZero]
    have h1 := DFunLike.congr_fun hcomp (conjMvPolynomial q)
    change ξZero (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial q)) =
      MvPolynomial.C (MvPolynomial.eval 0 (conjMvPolynomial q)) at h1
    have h0_star : (0 : Fin 2 → ℂ) = fun i ↦ star ((0 : Fin 2 → ℂ) i) := by ext i; simp
    conv_lhs => rw [h1, h0_star, eval_conjMvPolynomial]
  have hT₀_z0 : ξZero T₀ = Q := by
    have h1 := congrArg ξZero hH_eq
    have hK00 : ξZero K0 = 1 := by
      dsimp only [K0, X_var, Y_var]; simp [ξZero, zero_pow (by omega : r ≠ 0)]
    have hH0 : ξZero H = Q := by
      dsimp only [H]
      rw [algHom_rename_ballDefectPoly ξZero P Q, hξZero_z Q, hξZero_ξ Q, hQ0, star_one, map_one,
        mul_one]
      have hsum0 : ∑ j : Fin N,
          ξZero (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j)) *
            ξZero (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
              (conjMvPolynomial (P j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [hξZero_z (P j), hξZero_ξ (P j), hP0 j, star_zero, map_zero, mul_zero]
      rw [hsum0, sub_zero]
    rw [hH0, map_mul, hK00, one_mul] at h1; exact h1.symm
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQ0
  have hT₀_ne : T₀ ≠ 0 := fun h0 ↦ hQ_ne (by simpa [h0] using hT₀_z0.symm)
  have hK0_ne : K0 ≠ 0 := by
    intro h0; have hev := congrArg (MvPolynomial.eval 0) h0
    simp [K0, X_var, Y_var, zero_pow (by omega : r ≠ 0)] at hev
  let M : ℕ := max Q.totalDegree (Finset.univ.sup fun j ↦ (P j).totalDegree)
  have hH_deg : H.totalDegree ≤ 2 * M :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_ballDefectPoly_le P Q)
  let scaleZ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] (MvPolynomial (Fin 4) ℂ)[X] :=
    MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0) * Polynomial.X,
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X,
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3)]
  have hscaleZ_inj : Function.Injective scaleZ := by
    intro x y hxy
    have hev1 : ∀ z : MvPolynomial (Fin 4) ℂ, (scaleZ z).eval 1 = z := fun z ↦ by
      let ev1 : (MvPolynomial (Fin 4) ℂ)[X] →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
        (Polynomial.aeval (1 : MvPolynomial (Fin 4) ℂ)).restrictScalars ℂ
      rw [← Polynomial.coe_aeval_eq_eval]
      have hcomp : ev1.comp scaleZ = AlgHom.id ℂ _ := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [ev1, scaleZ]
      exact DFunLike.congr_fun hcomp z
    rw [← hev1 x, ← hev1 y, hxy]
  have hscaleZ_K0_deg : (scaleZ K0).natDegree = 2 * r := by
    have hX : scaleZ X_var = Polynomial.C X_var * Polynomial.X := by
      dsimp only [scaleZ, X_var]
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons, Polynomial.C_mul]
      ring
    have hY : scaleZ Y_var = Polynomial.C Y_var * Polynomial.X := by
      dsimp only [scaleZ, Y_var]
      rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons,
        Polynomial.C_mul]
      ring
    have h1 : scaleZ (1 - (X_var + Y_var) ^ r) =
        1 - Polynomial.C ((X_var + Y_var) ^ r) * Polynomial.X ^ r := by
      rw [map_sub, map_one, map_pow, map_add, hX, hY, ← add_mul, mul_pow, Polynomial.C_pow,
        Polynomial.C_add]
    have h2 : scaleZ (1 + (X_var - Y_var) ^ r) =
        1 + Polynomial.C ((X_var - Y_var) ^ r) * Polynomial.X ^ r := by
      rw [map_add, map_one, map_pow, map_sub, hX, hY, ← sub_mul, mul_pow, Polynomial.C_pow,
        Polynomial.C_sub]
    have hf1_deg : (1 - Polynomial.C ((X_var + Y_var) ^ r) * Polynomial.X ^ r).natDegree = r := by
      apply le_antisymm
      · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_C_mul_X_pow_le _ _))
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        have hr0 : r ≠ 0 := by omega
        simp only [Polynomial.coeff_sub, Polynomial.coeff_one, hr0, ↓reduceIte,
          Polynomial.coeff_C_mul_X_pow, zero_sub, neg_ne_zero]
        refine pow_ne_zero r fun h0 ↦ ?_
        have hev := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h0
        simp [X_var, Y_var] at hev
    have hf2_deg : (1 + Polynomial.C ((X_var - Y_var) ^ r) * Polynomial.X ^ r).natDegree = r := by
      apply le_antisymm
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_C_mul_X_pow_le _ _))
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        have hr0 : r ≠ 0 := by omega
        simp only [Polynomial.coeff_add, Polynomial.coeff_one, hr0, ↓reduceIte,
          Polynomial.coeff_C_mul_X_pow, zero_add]
        refine pow_ne_zero r fun h0 ↦ ?_
        have hev := congrArg (MvPolynomial.eval ![1, 0, 1, 0]) h0
        simp [X_var, Y_var] at hev
    have hf1_ne : (1 - Polynomial.C ((X_var + Y_var) ^ r) * Polynomial.X ^ r) ≠ 0 :=
      fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf1_deg; omega
    have hf2_ne : (1 + Polynomial.C ((X_var - Y_var) ^ r) * Polynomial.X ^ r) ≠ 0 :=
      fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf2_deg; omega
    dsimp only [K0]
    rw [map_mul, h1, h2, Polynomial.natDegree_mul hf1_ne hf2_ne, hf1_deg, hf2_deg, two_mul]
  have hK0_deg : K0.totalDegree = 4 * r := by
    have hle : K0.totalDegree ≤ 4 * r := by
      have hX_deg : X_var.totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have hY_deg : Y_var.totalDegree ≤ 2 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      have hpow_le : ∀ (d : ℕ) (G : MvPolynomial (Fin 4) ℂ), G.totalDegree ≤ 2 →
          (G ^ d).totalDegree ≤ 2 * d := by
        intro d G hG
        induction d with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hsub4 : ∀ a b : MvPolynomial (Fin 4) ℂ,
          (a - b).totalDegree ≤ max a.totalDegree b.totalDegree := fun a b ↦ by
        have hs : a - b = a + (-1 : ℂ) • b := by rw [neg_one_smul, sub_eq_add_neg]
        rw [hs]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le_max le_rfl (MvPolynomial.totalDegree_smul_le (-1 : ℂ) b))
      dsimp only [K0]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (1 - (X_var + Y_var) ^ r).totalDegree ≤ 2 * r :=
        (hsub4 _ _).trans (max_le (by simp)
          (hpow_le r _ ((MvPolynomial.totalDegree_add _ _).trans (max_le hX_deg hY_deg))))
      have h2 : (1 + (X_var - Y_var) ^ r).totalDegree ≤ 2 * r :=
        (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
          (hpow_le r _ ((hsub4 _ _).trans (max_le hX_deg hY_deg))))
      omega
    apply le_antisymm hle
    let diag1 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ[X] :=
      MvPolynomial.aeval ![Polynomial.X, 0, Polynomial.X, 0]
    have hdiag_K0 : diag1 K0 = 1 - Polynomial.X ^ (4 * r) := by
      have hX1 : diag1 X_var = Polynomial.X ^ 2 := by simp [diag1, X_var, sq]
      have hY1 : diag1 Y_var = 0 := by simp [diag1, Y_var]
      dsimp only [K0]
      rw [map_mul, map_sub, map_add, map_one, map_pow, map_pow, map_add, map_sub, hX1, hY1,
        add_zero, sub_zero, ← pow_mul]
      calc (1 - Polynomial.X ^ (2 * r) : ℂ[X]) * (1 + Polynomial.X ^ (2 * r))
          = 1 - (Polynomial.X ^ (2 * r)) ^ 2 := by ring
        _ = 1 - Polynomial.X ^ (4 * r) := by rw [← pow_mul, show 2 * r * 2 = 4 * r by ring]
    have hdiag_le : (diag1 K0).natDegree ≤ K0.totalDegree := by
      have hd0 : diag1 (MvPolynomial.X 0) = Polynomial.X := by simp [diag1]
      have hd1 : diag1 (MvPolynomial.X 1) = 0 := by simp [diag1]
      have hd2 : diag1 (MvPolynomial.X 2) = Polynomial.X := by simp [diag1]
      have hd3 : diag1 (MvPolynomial.X 3) = 0 := by simp [diag1]
      conv_lhs => rw [K0.as_sum, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_four,
        map_pow, map_pow, map_pow, map_pow, hd0, hd1, hd2, hd3]
      by_cases h13 : s 1 = 0 ∧ s 3 = 0
      · rw [h13.1, h13.2, pow_zero, mul_one, mul_one, ← pow_add]
        refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
        have hd := MvPolynomial.le_totalDegree hs
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four] at hd
        omega
      · have hz : Polynomial.X ^ s 0 * 0 ^ s 1 * Polynomial.X ^ s 2 * (0 : ℂ[X]) ^ s 3 = 0 := by
          by_cases hs1 : s 1 = 0
          · have hs3 : s 3 ≠ 0 := fun h3 ↦ h13 ⟨hs1, h3⟩
            rw [zero_pow hs3, mul_zero]
          · rw [zero_pow hs1, mul_zero, zero_mul, zero_mul]
        rw [hz, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le _
    have h14r : (1 - Polynomial.X ^ (4 * r) : ℂ[X]).natDegree = 4 * r := by
      have hneg : (1 - Polynomial.X ^ (4 * r) : ℂ[X]) = -(Polynomial.X ^ (4 * r) - 1) := by ring
      rw [hneg, Polynomial.natDegree_neg]
      exact Polynomial.natDegree_X_pow_sub_C (n := 4 * r) (a := (1 : ℂ))
    rw [hdiag_K0, h14r] at hdiag_le
    exact hdiag_le
  have h4r_add : 4 * r + T₀.totalDegree ≤ 2 * M := by
    let Φ₄ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] (MvPolynomial (Fin 4) ℂ)[X] :=
      MvPolynomial.aeval (fun i : Fin 4 ↦ Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X)
    have hΦ₄_inj : Function.Injective Φ₄ := by
      intro x y hxy
      have hev1 : ∀ z : MvPolynomial (Fin 4) ℂ, (Φ₄ z).eval 1 = z := fun z ↦ by
        let ev1 : (MvPolynomial (Fin 4) ℂ)[X] →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
          (Polynomial.aeval (1 : MvPolynomial (Fin 4) ℂ)).restrictScalars ℂ
        rw [← Polynomial.coe_aeval_eq_eval]
        have hcomp : ev1.comp Φ₄ = AlgHom.id ℂ _ := by
          apply MvPolynomial.algHom_ext
          intro i
          simp [ev1, Φ₄]
        exact DFunLike.congr_fun hcomp z
      rw [← hev1 x, ← hev1 y, hxy]
    have hm : (K0 * T₀).totalDegree = K0.totalDegree + T₀.totalDegree := by
      rw [← scaleAll_natDegree_eq_totalDegree (K0 * T₀), ← scaleAll_natDegree_eq_totalDegree K0,
        ← scaleAll_natDegree_eq_totalDegree T₀]
      change (Φ₄ (K0 * T₀)).natDegree = (Φ₄ K0).natDegree + (Φ₄ T₀).natDegree
      rw [map_mul, Polynomial.natDegree_mul (fun h0 ↦ hK0_ne (hΦ₄_inj (by simp [h0])))
        (fun h0 ↦ hT₀_ne (hΦ₄_inj (by simp [h0])))]
    rw [← hH_eq, hK0_deg] at hm
    omega
  have h2r_le_M : 2 * r ≤ M := by omega
  have hT₀_deg : T₀.totalDegree ≤ 2 * M - 4 * r := by omega
  have hscaleZ_H_deg : (scaleZ H).natDegree ≤ M := by
    have hsz_z : ∀ q : MvPolynomial (Fin 2) ℂ,
        (scaleZ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] q)).natDegree ≤
          q.totalDegree := by
      intro q
      have hx0 : scaleZ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
          (MvPolynomial.X (R := ℂ) 0)) = Polynomial.C (MvPolynomial.X 0) * Polynomial.X := by
        simp [scaleZ]
      have hx1 : scaleZ (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
          (MvPolynomial.X (R := ℂ) 1)) = Polynomial.C (MvPolynomial.X 1) * Polynomial.X := by
        simp [scaleZ]
      conv_lhs => rw [q.as_sum, map_sum, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, AlgHom.commutes,
        Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, map_prod, Fin.prod_univ_two,
        map_pow, map_pow, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow]
      have hrew : Polynomial.C (MvPolynomial.C (q.coeff s)) *
          ((Polynomial.C (MvPolynomial.X (0 : Fin 4))) ^ s 0 * Polynomial.X ^ s 0 *
            ((Polynomial.C (MvPolynomial.X (1 : Fin 4))) ^ s 1 * Polynomial.X ^ s 1)) =
          Polynomial.C (MvPolynomial.C (q.coeff s) *
            MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) *
            Polynomial.X ^ (s 0 + s 1) := by
        simp only [Polynomial.C_pow, Polynomial.C_mul, pow_add]; ring
      rw [hrew]
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have hd := MvPolynomial.le_totalDegree hs
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
    have hsz_ξ : ∀ q : MvPolynomial (Fin 2) ℂ,
        (scaleZ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] q)).natDegree = 0 := by
      intro q
      have hconst : scaleZ (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] q) =
          Polynomial.C (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] q) := by
        let C_alg : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] (MvPolynomial (Fin 4) ℂ)[X] :=
          { __ := Polynomial.C
            commutes' := fun c ↦ by simp [Polynomial.algebraMap_apply] }
        rw [← AlgHom.comp_apply]
        have hcomp : scaleZ.comp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]) =
            C_alg.comp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]) := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp [scaleZ] <;> rfl
        exact DFunLike.congr_fun hcomp q
      rw [hconst, Polynomial.natDegree_C]
    dsimp only [H]
    rw [algHom_rename_ballDefectPoly scaleZ P Q]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [hsz_ξ, add_zero]
      exact (hsz_z Q).trans (le_max_left _ _)
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [hsz_ξ, add_zero]
      exact (hsz_z (P j)).trans
        (le_trans (Finset.le_sup (f := fun k ↦ (P k).totalDegree) (Finset.mem_univ j))
          (le_max_right _ _))
  have hQ_deg_le : Q.totalDegree ≤ M - 2 * r := by
    have hsz_K0_ne : scaleZ K0 ≠ 0 := fun h0 ↦ hK0_ne (hscaleZ_inj (by simp [h0]))
    have hsz_T₀_ne : scaleZ T₀ ≠ 0 := fun h0 ↦ hT₀_ne (hscaleZ_inj (by simp [h0]))
    have hmul_sz : (scaleZ H).natDegree = 2 * r + (scaleZ T₀).natDegree := by
      rw [hH_eq, map_mul, Polynomial.natDegree_mul hsz_K0_ne hsz_T₀_ne, hscaleZ_K0_deg]
    have hsz_T₀_le : (scaleZ T₀).natDegree ≤ M - 2 * r := by omega
    let mapξZeroAlg : (MvPolynomial (Fin 4) ℂ)[X] →ₐ[ℂ] (MvPolynomial (Fin 2) ℂ)[X] :=
      { __ := Polynomial.mapRingHom ξZero.toRingHom
        commutes' := fun c ↦ by simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] }
    have hmap_eq : Polynomial.map ξZero.toRingHom (scaleZ T₀) =
        MvPolynomial.aeval
          (fun i : Fin 2 ↦ Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X) Q := by
      rw [← hT₀_z0]
      have hhom : mapξZeroAlg.comp scaleZ =
          (MvPolynomial.aeval
            (fun i : Fin 2 ↦
              Polynomial.C (MvPolynomial.X (R := ℂ) i) * Polynomial.X)).comp ξZero := by
        apply MvPolynomial.algHom_ext
        intro x
        fin_cases x <;> simp [mapξZeroAlg, scaleZ, ξZero]
      exact AlgHom.congr_fun hhom T₀
    rw [← scaleAll_natDegree_eq_totalDegree Q, ← hmap_eq]
    exact Polynomial.natDegree_map_le.trans hsz_T₀_le
  have hM_eq_supP : M = Finset.univ.sup (fun j ↦ (P j).totalDegree) := by
    rcases max_choice Q.totalDegree (Finset.univ.sup fun j ↦ (P j).totalDegree) with h1 | h2
    · exfalso; have hlt_M : Q.totalDegree < M := by omega
      dsimp only [M] at hlt_M; omega
    · exact h2
  exact ⟨M, T₀, hH_eq, h2r_le_M, hT₀_deg, hQ_deg_le, hM_eq_supP⟩

private lemma not_even_neg_eigenvalues_ballDefectPoly {N r : ℕ} (hr2 : 2 ≤ r)
    {h : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin N)}
    {P : Fin N → MvPolynomial (Fin 2) ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hQ0 : MvPolynomial.eval 0 Q = 1)
    (hP0 : ∀ j : Fin N, MvPolynomial.eval 0 (P j) = 0)
    (hinv_h : ∀ U ∈ unitaryInvariantSubgroup h,
      MvPolynomial.aeval (unitaryMvPolySubst U) Q = Q ∧
        ∀ j, MvPolynomial.aeval (unitaryMvPolySubst U) (P j) = P j)
    (hsphere : ∀ ζ ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      ∑ j, ‖MvPolynomial.eval (fun i ↦ ζ i) (P j)‖ ^ 2 =
        ‖MvPolynomial.eval (fun i ↦ ζ i) Q‖ ^ 2)
    {η : ℂ} (hη_norm : ‖η‖ = 1) (hη_prim : IsPrimitiveRoot η (2 * r))
    (hD_mem : ∀ k : ℕ, diagUnitary2 (η ^ k) ((-η) ^ k)
      (by rw [norm_pow, hη_norm, one_pow])
      (by rw [norm_pow, norm_neg, hη_norm, one_pow]) ∈ unitaryInvariantSubgroup h) :
    False := by
  classical
  obtain ⟨M, T₀, hH_in, h2r_le_M, hT₀_deg, hQ_deg_le, hM_eq_supP⟩ :=
    even_neg_eigenvalues_degree_bounds hr2 hQ0 hP0 hinv_h hsphere hη_norm hη_prim hD_mem
  let X_var : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2
  let Y_var : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 1 * MvPolynomial.X 3
  let K0 : MvPolynomial (Fin 4) ℂ := (1 - (X_var + Y_var) ^ r) * (1 + (X_var - Y_var) ^ r)
  let H : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)
  have hH_eq : H = K0 * T₀ := hH_in
  let L_grid : ℕ := M + 1
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (L_grid : ℂ))
  have hω_prim : IsPrimitiveRoot ω L_grid := Complex.isPrimitiveRoot_exp L_grid (by omega)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    have hdiv : 2 * Real.pi * Complex.I / (L_grid : ℂ) =
        ((2 * Real.pi / (L_grid : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hdiv, Complex.norm_exp_ofReal_mul_I]
  let evTorus (a b : Fin L_grid) : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval ![Polynomial.C (ω ^ a.1) * Polynomial.X,
      Polynomial.C (ω ^ b.1) * Polynomial.X,
      Polynomial.C (star (ω ^ a.1)) * Polynomial.X,
      Polynomial.C (star (ω ^ b.1)) * Polynomial.X]
  have hevTorus_deg : ∀ (a b : Fin L_grid) (F : MvPolynomial (Fin 4) ℂ),
      (evTorus a b F).natDegree ≤ F.totalDegree := by
    intro a b F
    have he0 : evTorus a b (MvPolynomial.X 0) = Polynomial.C (ω ^ a.1) * Polynomial.X :=
      MvPolynomial.aeval_X _ 0
    have he1 : evTorus a b (MvPolynomial.X 1) = Polynomial.C (ω ^ b.1) * Polynomial.X :=
      MvPolynomial.aeval_X _ 1
    have he2 : evTorus a b (MvPolynomial.X 2) = Polynomial.C (star (ω ^ a.1)) * Polynomial.X :=
      MvPolynomial.aeval_X _ 2
    have he3 : evTorus a b (MvPolynomial.X 3) = Polynomial.C (star (ω ^ b.1)) * Polynomial.X :=
      MvPolynomial.aeval_X _ 3
    conv_lhs => rw [F.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_four,
      map_pow (evTorus a b), map_pow (evTorus a b), map_pow (evTorus a b), map_pow (evTorus a b),
      he0, he1, he2, he3, mul_pow, mul_pow, mul_pow, mul_pow]
    have hrew : Polynomial.C (F.coeff s) *
        ((Polynomial.C (ω ^ a.1)) ^ s 0 * Polynomial.X ^ s 0 *
          ((Polynomial.C (ω ^ b.1)) ^ s 1 * Polynomial.X ^ s 1) *
          ((Polynomial.C (star (ω ^ a.1))) ^ s 2 * Polynomial.X ^ s 2) *
          ((Polynomial.C (star (ω ^ b.1))) ^ s 3 * Polynomial.X ^ s 3)) =
        Polynomial.C (F.coeff s * (ω ^ a.1) ^ s 0 * (ω ^ b.1) ^ s 1 *
          star (ω ^ a.1) ^ s 2 * star (ω ^ b.1) ^ s 3) *
          Polynomial.X ^ (s 0 + s 1 + s 2 + s 3) := by
      simp only [Polynomial.C_pow, Polynomial.C_mul, pow_add]; ring
    rw [hrew]
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hd := MvPolynomial.le_totalDegree hs
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_four] at hd
  have hdeg_aeval2 : ∀ (v : Fin 2 → MvPolynomial (Fin 4) ℂ) (_ : ∀ i, (v i).totalDegree ≤ 1)
      (q : MvPolynomial (Fin 2) ℂ),
      (MvPolynomial.aeval v q).totalDegree ≤ q.totalDegree := by
    intro v hv q
    have hpow_le : ∀ (i : Fin 2) (e : ℕ), ((v i) ^ e).totalDegree ≤ e := by
      intro i e
      induction e with
      | zero => simp
      | succ e ih =>
        rw [pow_succ]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by have := hv i; omega)
    conv_lhs => rw [q.as_sum, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun s hs ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
      map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h0 := hpow_le 0 (s 0)
    have h1 := hpow_le 1 (s 1)
    have h01 : (v 0 ^ s 0 * v 1 ^ s 1).totalDegree ≤ s 0 + s 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hc : (MvPolynomial.C (q.coeff s) : MvPolynomial (Fin 4) ℂ).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    have hdeg_s := MvPolynomial.le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hdeg_s
    omega
  have hPsum_coeff_zero : ∀ a b : Fin L_grid,
      (evTorus a b (∑ j : Fin N,
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j) *
          MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
            (conjMvPolynomial (P j)))).coeff (2 * M) = 0 := by
    intro a b
    have hω_conj : ∀ k : ℕ, ω ^ k * star (ω ^ k) = 1 := fun k ↦ by
      change ω ^ k * (starRingEnd ℂ) (ω ^ k) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow, one_pow,
        Complex.ofReal_one]
    have hev_K0 : evTorus a b K0 = 1 - Polynomial.C ((2 : ℂ) ^ r) * Polynomial.X ^ (2 * r) := by
      have hX : evTorus a b X_var = Polynomial.X ^ 2 := by
        dsimp only [evTorus, X_var]
        rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_two, Nat.succ_eq_add_one,
          Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons]
        calc
          Polynomial.C (ω ^ a.1) * Polynomial.X * (Polynomial.C (star (ω ^ a.1)) * Polynomial.X)
            = Polynomial.C (ω ^ a.1 * star (ω ^ a.1)) * Polynomial.X ^ 2 := by
                rw [Polynomial.C_mul]; ring
          _ = Polynomial.X ^ 2 := by rw [hω_conj, map_one, one_mul]
      have hY : evTorus a b Y_var = Polynomial.X ^ 2 := by
        dsimp only [evTorus, Y_var]
        rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_three, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons]
        calc
          Polynomial.C (ω ^ b.1) * Polynomial.X * (Polynomial.C (star (ω ^ b.1)) * Polynomial.X)
            = Polynomial.C (ω ^ b.1 * star (ω ^ b.1)) * Polynomial.X ^ 2 := by
                rw [Polynomial.C_mul]; ring
          _ = Polynomial.X ^ 2 := by rw [hω_conj, map_one, one_mul]
      dsimp only [K0]
      rw [map_mul, map_sub, map_add, map_one, map_pow, map_pow, map_add, map_sub, hX, hY,
        sub_self, zero_pow (by omega : r ≠ 0), add_zero, mul_one, ← two_mul, mul_pow, ← pow_mul,
        Polynomial.C_pow, map_ofNat]
    have hPsum_eq : evTorus a b (∑ j : Fin N,
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j) *
          MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3] (conjMvPolynomial (P j))) =
        evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] Q) *
          evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
            (conjMvPolynomial Q)) -
          evTorus a b K0 * evTorus a b T₀ := by
      have h1 := congrArg (evTorus a b) hH_eq
      dsimp only [H] at h1
      rw [algHom_rename_ballDefectPoly (evTorus a b) P Q, map_mul] at h1
      rw [map_sum]
      simp_rw [map_mul]
      linear_combination -h1
    rw [hPsum_eq]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [← map_mul]
      refine (hevTorus_deg a b _).trans_lt ?_
      have hQQ_deg : (MvPolynomial.aeval
            (![MvPolynomial.X 0, MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 4) ℂ) Q *
          MvPolynomial.aeval
            (![MvPolynomial.X 2, MvPolynomial.X 3] : Fin 2 → MvPolynomial (Fin 4) ℂ)
            (conjMvPolynomial Q)).totalDegree ≤ 2 * Q.totalDegree := by
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 := hdeg_aeval2 ![MvPolynomial.X 0, MvPolynomial.X 1]
          (fun i ↦ by fin_cases i <;> simp) Q
        have h2 := (hdeg_aeval2 ![MvPolynomial.X 2, MvPolynomial.X 3]
          (fun i ↦ by fin_cases i <;> simp) (conjMvPolynomial Q)).trans
          (totalDegree_conjMvPolynomial_le Q)
        omega
      omega
    · refine Polynomial.natDegree_mul_le.trans_lt ?_
      have hK0_d : (evTorus a b K0).natDegree ≤ 2 * r := by
        rw [hev_K0]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
          (Polynomial.natDegree_C_mul_X_pow_le _ _))
      have hT₀_d : (evTorus a b T₀).natDegree ≤ 2 * M - 4 * r :=
        (hevTorus_deg a b T₀).trans hT₀_deg
      omega
  let topSet (j : Fin N) : Finset (Fin 2 →₀ ℕ) :=
    (P j).support.filter (fun s ↦ s 0 + s 1 = M)
  have hnonempty_P : ∃ j₀ : Fin N, (topSet j₀).Nonempty := by
    have hM_pos : 0 < M := by omega
    have hsup_pos : 0 < Finset.univ.sup (fun j ↦ (P j).totalDegree) := hM_eq_supP ▸ hM_pos
    have hex_j : ∃ j₀ : Fin N, (P j₀).totalDegree = M := by
      have huniv : (Finset.univ : Finset (Fin N)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty] at hsup_pos
        exact lt_irrefl 0 hsup_pos
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ huniv
        (fun j ↦ (P j).totalDegree)
      exact ⟨j₀, hj₀.symm.trans hM_eq_supP.symm⟩
    obtain ⟨j₀, hj₀_deg⟩ := hex_j
    have hPj₀_ne : P j₀ ≠ 0 := fun h0 ↦ by simp [h0] at hj₀_deg; omega
    obtain ⟨α, hα_mem, hα_max⟩ := Finset.exists_mem_eq_sup (P j₀).support
      (MvPolynomial.support_nonempty.mpr hPj₀_ne) (fun s : Fin 2 →₀ ℕ ↦ s.sum fun _ e ↦ e)
    refine ⟨j₀, α, Finset.mem_filter.mpr ⟨hα_mem, ?_⟩⟩
    have hd : α.sum (fun _ e ↦ e) = M := hα_max.symm.trans hj₀_deg
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
  have hev_Pj : ∀ (a b : Fin L_grid) (j : Fin N),
      (evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
        (P j))).natDegree ≤ M ∧
      (evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
        (P j))).coeff M =
        ∑ s ∈ topSet j, (P j).coeff s * (ω ^ a.1) ^ s 0 * (ω ^ b.1) ^ s 1 ∧
      (evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
        (conjMvPolynomial (P j)))).natDegree ≤ M ∧
      (evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
        (conjMvPolynomial (P j)))).coeff M =
        ∑ s ∈ topSet j,
          star ((P j).coeff s) * (star (ω ^ a.1)) ^ s 0 * (star (ω ^ b.1)) ^ s 1 := by
    intro a b j
    have hz_sum : evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j)) =
        ∑ s ∈ (P j).support,
          Polynomial.C ((P j).coeff s * (ω ^ a.1) ^ s 0 * (ω ^ b.1) ^ s 1) *
            Polynomial.X ^ (s 0 + s 1) := by
      rw [← AlgHom.comp_apply]
      have hcomp : (evTorus a b).comp (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]) =
          MvPolynomial.aeval ![Polynomial.C (ω ^ a.1) * Polynomial.X,
            Polynomial.C (ω ^ b.1) * Polynomial.X] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [evTorus]
      rw [DFunLike.congr_fun hcomp (P j)]
      conv_lhs => rw [(P j).as_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      let φz : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval
        ![Polynomial.C (ω ^ a.1) * Polynomial.X, Polynomial.C (ω ^ b.1) * Polynomial.X]
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fin.prod_univ_two,
        map_pow φz, map_pow φz, MvPolynomial.aeval_X _ 0, MvPolynomial.aeval_X _ 1]
      change Polynomial.C ((P j).coeff s) *
          ((Polynomial.C (ω ^ a.1) * Polynomial.X) ^ s 0 *
            (Polynomial.C (ω ^ b.1) * Polynomial.X) ^ s 1) = _
      simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]
      ring
    have hξ_sum : evTorus a b (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
        (conjMvPolynomial (P j))) =
        ∑ s ∈ (P j).support,
          Polynomial.C (star ((P j).coeff s) * (star (ω ^ a.1)) ^ s 0 * (star (ω ^ b.1)) ^ s 1) *
            Polynomial.X ^ (s 0 + s 1) := by
      rw [← AlgHom.comp_apply]
      have hcomp : (evTorus a b).comp (MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]) =
          MvPolynomial.aeval ![Polynomial.C (star (ω ^ a.1)) * Polynomial.X,
            Polynomial.C (star (ω ^ b.1)) * Polynomial.X] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp [evTorus]
      rw [DFunLike.congr_fun hcomp (conjMvPolynomial (P j))]
      have hsupp_eq : (conjMvPolynomial (P j)).support = (P j).support :=
        support_conjMvPolynomial (P j)
      conv_lhs => rw [(conjMvPolynomial (P j)).as_sum, map_sum, hsupp_eq]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hc_star : (conjMvPolynomial (P j)).coeff s = star ((P j).coeff s) :=
        coeff_conjMvPolynomial (P j) s
      let φξ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval
        ![Polynomial.C (star (ω ^ a.1)) * Polynomial.X,
          Polynomial.C (star (ω ^ b.1)) * Polynomial.X]
      rw [hc_star, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
        Fin.prod_univ_two, map_pow φξ, map_pow φξ, MvPolynomial.aeval_X _ 0,
        MvPolynomial.aeval_X _ 1]
      change Polynomial.C (star ((P j).coeff s)) *
          ((Polynomial.C (star (ω ^ a.1)) * Polynomial.X) ^ s 0 *
            (Polynomial.C (star (ω ^ b.1)) * Polynomial.X) ^ s 1) = _
      simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, pow_add]
      ring
    have hPM : (P j).totalDegree ≤ M :=
      hM_eq_supP ▸ Finset.le_sup (f := fun k ↦ (P k).totalDegree) (Finset.mem_univ j)
    have hs_le : ∀ s ∈ (P j).support, s 0 + s 1 ≤ M := fun s hs ↦ by
      have hd := MvPolynomial.le_totalDegree hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two] at hd
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hz_sum]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hs_le s hs)
    · rw [hz_sum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow, ← Finset.sum_filter]
      congr 1; ext s; simp [topSet, eq_comm]
    · rw [hξ_sum]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hs_le s hs)
    · rw [hξ_sum, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow, ← Finset.sum_filter]
      congr 1; ext s; simp [topSet, eq_comm]
  have hcoeff_prod_2M : ∀ {p q : ℂ[X]}, p.natDegree ≤ M → q.natDegree ≤ M →
      (p * q).coeff (2 * M) = p.coeff M * q.coeff M := by
    intro p q hp hq
    rw [show 2 * M = M + M from two_mul M, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ p.coeff i * q.coeff j) (M + M),
      Finset.sum_eq_single M]
    · simp
    · intro i _ hne
      rcases lt_or_gt_of_ne hne with _ | _
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have horth_sum : ∀ {k l : ℕ}, k ≤ M → l ≤ M →
      ∑ a : Fin L_grid, (ω ^ a.1) ^ k * (star (ω ^ a.1)) ^ l =
        if k = l then (L_grid : ℂ) else 0 := by
    intro k l hk hl
    by_cases hkl : k = l
    · subst hkl
      have h1 : ∀ a : Fin L_grid, (ω ^ a.1) ^ k * (star (ω ^ a.1)) ^ k = 1 := fun a ↦ by
        rw [← mul_pow]
        have hm : ω ^ a.1 * star (ω ^ a.1) = 1 := by
          change ω ^ a.1 * (starRingEnd ℂ) (ω ^ a.1) = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow, one_pow,
            Complex.ofReal_one]
        rw [hm, one_pow]
      simp_rw [h1]
      simp
    · simp only [hkl, ↓reduceIte]
      wlog hlt : l < k generalizing k l
      · have hgt : k < l := by omega
        have hconj := congrArg (starRingEnd ℂ) (this hl hk (Ne.symm hkl) hgt)
        rw [map_zero, map_sum] at hconj
        rw [← hconj]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change (ω ^ a.1) ^ k * (star (ω ^ a.1)) ^ l =
          star ((ω ^ a.1) ^ l * (star (ω ^ a.1)) ^ k)
        have hs1 : star ((ω ^ a.1) ^ l) = (star (ω ^ a.1)) ^ l := star_pow _ l
        have hs2 : star ((star (ω ^ a.1)) ^ k) = (ω ^ a.1) ^ k := by rw [← star_pow, star_star]
        rw [star_mul, hs1, hs2, mul_comm]
      let d : ℕ := k - l
      have hd_pos : 1 ≤ d := by omega
      have hd_lt : d < L_grid := by dsimp [d, L_grid]; omega
      let ζ_d : ℂ := ω ^ d
      have hζd_ne1 : ζ_d ≠ 1 := fun h1 ↦
        Nat.not_dvd_of_pos_of_lt hd_pos hd_lt ((hω_prim.pow_eq_one_iff_dvd d).mp h1)
      have hζd_pow : ζ_d ^ L_grid = 1 := by
        dsimp only [ζ_d]
        rw [← pow_mul, mul_comm d L_grid, pow_mul, hω_prim.pow_eq_one, one_pow]
      have hterm : ∀ a : Fin L_grid, (ω ^ a.1) ^ k * (star (ω ^ a.1)) ^ l = ζ_d ^ a.1 := by
        intro a
        have hk_eq : k = d + l := by dsimp [d]; omega
        rw [hk_eq, pow_add, mul_assoc]
        have hcancel : (ω ^ a.1) ^ l * (star (ω ^ a.1)) ^ l = 1 := by
          rw [← mul_pow]
          change (ω ^ a.1 * (starRingEnd ℂ) (ω ^ a.1)) ^ l = 1
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hω_norm, one_pow, one_pow,
            Complex.ofReal_one, one_pow]
        rw [hcancel, mul_one, ← pow_mul, mul_comm a.1 d, pow_mul]
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ ζ_d ^ m), geom_sum_eq hζd_ne1, hζd_pow, sub_self,
        zero_div]
  have havg_zero : ∑ a : Fin L_grid, ∑ b : Fin L_grid,
      (evTorus a b (∑ j : Fin N,
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j) *
          MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
            (conjMvPolynomial (P j)))).coeff (2 * M) = 0 := by
    simp_rw [hPsum_coeff_zero, Finset.sum_const_zero]
  have havg_eval : ∑ a : Fin L_grid, ∑ b : Fin L_grid,
      (evTorus a b (∑ j : Fin N,
        MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j) *
          MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
            (conjMvPolynomial (P j)))).coeff (2 * M) =
      ((L_grid : ℂ) ^ 2) * ∑ j : Fin N, ∑ s ∈ topSet j, (((‖(P j).coeff s‖ ^ 2 : ℝ) : ℂ)) := by
    have hterm_ab : ∀ a b : Fin L_grid,
        (evTorus a b (∑ j : Fin N,
          MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1] (P j) *
            MvPolynomial.aeval ![MvPolynomial.X 2, MvPolynomial.X 3]
              (conjMvPolynomial (P j)))).coeff (2 * M) =
        ∑ j : Fin N, ∑ s₁ ∈ topSet j, ∑ s₂ ∈ topSet j,
          ((P j).coeff s₁ * star ((P j).coeff s₂)) *
            ((ω ^ a.1) ^ s₁ 0 * (star (ω ^ a.1)) ^ s₂ 0) *
            ((ω ^ b.1) ^ s₁ 1 * (star (ω ^ b.1)) ^ s₂ 1) := by
      intro a b
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨hd1, hc1, hd2, hc2⟩ := hev_Pj a b j
      rw [map_mul (evTorus a b), hcoeff_prod_2M hd1 hd2, hc1, hc2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      ring
    simp_rw [hterm_ab]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have hswap1 : ∀ f_abj : Fin L_grid → Fin L_grid → Fin N → ℂ,
        ∑ b : Fin L_grid, ∑ a : Fin L_grid, ∑ j : Fin N, f_abj a b j =
          ∑ j : Fin N, ∑ a : Fin L_grid, ∑ b : Fin L_grid, f_abj a b j := by
      intro f_abj
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hswap2 : ∑ a : Fin L_grid, ∑ b : Fin L_grid, ∑ s₁ ∈ topSet j, ∑ s₂ ∈ topSet j,
        ((P j).coeff s₁ * star ((P j).coeff s₂)) *
           ((ω ^ a.1) ^ s₁ 0 * (star (ω ^ a.1)) ^ s₂ 0) *
           ((ω ^ b.1) ^ s₁ 1 * (star (ω ^ b.1)) ^ s₂ 1) =
        ∑ s₁ ∈ topSet j, ∑ s₂ ∈ topSet j,
          ((P j).coeff s₁ * star ((P j).coeff s₂)) *
            (∑ a : Fin L_grid, (ω ^ a.1) ^ s₁ 0 * (star (ω ^ a.1)) ^ s₂ 0) *
            (∑ b : Fin L_grid, (ω ^ b.1) ^ s₁ 1 * (star (ω ^ b.1)) ^ s₂ 1) := by
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_comm]
        arg 2; ext s₁
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    have hs₁_sum : s₁ 0 + s₁ 1 = M := (Finset.mem_filter.mp hs₁).2
    rw [Finset.sum_eq_single s₁]
    · rw [horth_sum (by omega) (by omega), horth_sum (by omega) (by omega)]
      simp only [↓reduceIte]
      have hconj : (P j).coeff s₁ * star ((P j).coeff s₁) = ((‖(P j).coeff s₁‖ ^ 2 : ℝ) : ℂ) := by
        change (P j).coeff s₁ * (starRingEnd ℂ) ((P j).coeff s₁) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hconj]; ring
    · intro s₂ hs₂ hne
      have hs₂_sum : s₂ 0 + s₂ 1 = M := (Finset.mem_filter.mp hs₂).2
      have h0_ne : s₁ 0 ≠ s₂ 0 := by
        intro h0
        apply hne
        ext i
        fin_cases i
        · dsimp; exact h0.symm
        · dsimp; omega
      rw [horth_sum (by omega) (by omega)]
      simp [h0_ne]
    · exact fun hn ↦ False.elim (hn hs₁)
  rw [havg_eval] at havg_zero
  have hL2_ne : ((L_grid : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hsum_sq_zero := (mul_eq_zero.mp havg_zero).resolve_left hL2_ne
  simp_rw [← Complex.ofReal_sum] at hsum_sq_zero
  have hreal_zero : (∑ j : Fin N, ∑ s ∈ topSet j, ‖(P j).coeff s‖ ^ 2) = 0 :=
    Complex.ofReal_eq_zero.mp hsum_sq_zero
  obtain ⟨j₀, s₀, hs₀_mem⟩ := hnonempty_P
  have hj₀_zero : ∑ s ∈ topSet j₀, ‖(P j₀).coeff s‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
      hreal_zero j₀ (Finset.mem_univ j₀)
  have hs₀_zero : ‖(P j₀).coeff s₀‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hj₀_zero s₀ hs₀_mem
  have hc0 : (P j₀).coeff s₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs₀_zero)
  exact MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hs₀_mem).1 hc0

private lemma odd_exponent_eq_two_or_inv_two {N s : ℕ} (hs1 : 1 ≤ s)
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
    {q : ℕ} (hq_gt1 : 1 < q) (hq_lt : q < 2 * s + 1) (hcop : Nat.Coprime q (2 * s + 1))
    (hdvd_pow : ∀ k : ℕ,
      linKernel (Complex.exp (2 * Real.pi * Complex.I / ((2 * s + 1 : ℕ) : ℂ)) ^ k)
        (Complex.exp (2 * Real.pi * Complex.I / ((2 * s + 1 : ℕ) : ℂ)) ^ (q * k)) ∣
        MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) :
    q = 2 ∨ q = s + 1 := by
  let m : ℕ := 2 * s + 1
  have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hq_ne2, hq_nes1⟩
  by_cases hq_ge : s + 2 ≤ q
  · have hd1 := hdvd_pow 1
    rw [mul_one] at hd1
    exact not_angle_cone_of_dvd_ballDefectPoly hm_ge2 hh hQ0 hQ_ball hPQ hsphere
      (a := 1) (b := q) (by omega) (by dsimp [m]; omega) (by dsimp [m]; omega) hq_lt
      (by dsimp [m]; omega) hd1
  · have hq_ge3 : 3 ≤ q := by omega
    have hq_le_s : q ≤ s := by omega
    let t : ℕ := s / (q - 1)
    let rem : ℕ := s % (q - 1)
    have hdiv_s : (q - 1) * t + rem = s := Nat.div_add_mod s (q - 1)
    have hrem_lt : rem < q - 1 := Nat.mod_lt s (by omega)
    have ht_ge1 : 1 ≤ t := Nat.div_pos (by omega) (by omega)
    let k : ℕ := t + 1
    have hk_le_s : k ≤ s := by
      have _ht_le : (q - 1) * t ≤ s := by omega
      have h2t : 2 * t ≤ (q - 1) * t := Nat.mul_le_mul_right t (by omega)
      dsimp [k]
      omega
    have hqk_diff : s + 1 ≤ q * k - k := by
      have h1 : q * k - k = (q - 1) * (t + 1) := by
        dsimp [k]
        rw [Nat.sub_mul, one_mul]
      rw [h1, mul_add, mul_one]
      omega
    have hqk_le_2s : q * k ≤ 2 * s := by
      dsimp only [k]
      obtain ⟨q', hq'⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
      obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hq1 : q - 1 = q' + 2 := by omega
      have hs_exp : s = (q' + 2) * (t' + 1) + rem := by rw [← hdiv_s, hq1, ht']
      by_cases hrem_pos : 1 ≤ rem
      · rw [hq', ht', hs_exp]; nlinarith
      · have hrem0 : rem = 0 := by omega
        rw [hrem0, add_zero] at hs_exp
        rcases t' with _ | _ | t''
        · exfalso; omega
        · rcases q' with _ | q''
          · have hq_eq3 : q = 3 := by omega
            have hs_eq4 : s = 4 := by omega
            have hm_eq9 : 2 * s + 1 = 9 := by omega
            rw [hq_eq3, hm_eq9] at hcop
            exact absurd hcop (by decide)
          · rw [hq', ht', hs_exp]; omega
        · rw [hq', ht', hs_exp]; nlinarith
    exact not_angle_cone_of_dvd_ballDefectPoly hm_ge2 hh hQ0 hQ_ball hPQ hsphere
      (a := k) (b := q * k) (by dsimp [k]; omega) (by dsimp [m]; omega)
      (by dsimp [m]; omega) (by dsimp [m]; omega) (by dsimp [m]; omega) (hdvd_pow k)

/-- **Pairwise eigenvalue squaring law for rational proper ball maps**: if
`U ∈ unitaryInvariantSubgroup f` has multiplicative order `m ≥ 2` and `e₁, e₂` are
orthonormal eigenvectors of `U` with distinct eigenvalues `α ≠ β`, then `m` is odd and
`β = α ^ 2 ∨ α = β ^ 2`. -/
theorem odd_and_sq_of_two_eigenvalues_isRationalProperBallMap {n N : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin N)}
    (hf_holo : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf : Set.MapsTo f (Metric.ball 0 1) (Metric.ball 0 1))
    (hf_prop : IsProperMap (hf.restrict f (Metric.ball 0 1) (Metric.ball 0 1)))
    (hf_rat : IsRationalBallMapOn f (Metric.ball 0 1))
    {U : Matrix.unitaryGroup (Fin n) ℂ} (hU : U ∈ unitaryInvariantSubgroup f)
    (hm2 : 2 ≤ orderOf U)
    {e₁ e₂ : EuclideanSpace ℂ (Fin n)} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : ⟪e₁, e₂⟫_ℂ = 0)
    {α β : ℂ} (hUe₁ : unitaryLinearIsometryEquiv U e₁ = α • e₁)
    (hUe₂ : unitaryLinearIsometryEquiv U e₂ = β • e₂) (hne : α ≠ β) :
    Odd (orderOf U) ∧ (β = α ^ 2 ∨ α = β ^ 2) := by
  let m : ℕ := orderOf U
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hfpf :=
    isFixedPointFree_unitaryInvariantSubgroup_of_isRationalProperBallMap hf_holo hf hf_prop hf_rat
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he₁
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by simp [h0] at he₂
  have hpow_eig : ∀ (v : EuclideanSpace ℂ (Fin n)) (μ : ℂ),
      unitaryLinearIsometryEquiv U v = μ • v →
      ∀ k : ℕ, unitaryLinearIsometryEquiv (U ^ k) v = (μ ^ k) • v := by
    intro v μ hv k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', unitaryLinearIsometryEquiv_mul_apply, ih, map_smul, hv, smul_smul,
        pow_succ]
  have hprim_eig : ∀ (v : EuclideanSpace ℂ (Fin n)) (μ : ℂ), v ≠ 0 →
      unitaryLinearIsometryEquiv U v = μ • v → ‖v‖ = 1 →
      ‖μ‖ = 1 ∧ IsPrimitiveRoot μ m := by
    intro v μ hv_ne hv_eig hv_norm
    have hμ_norm : ‖μ‖ = 1 := by
      have h1 := congrArg norm hv_eig
      rwa [(unitaryLinearIsometryEquiv U).norm_map, norm_smul, hv_norm, mul_one,
        eq_comm] at h1
    refine ⟨hμ_norm, (IsPrimitiveRoot.iff_def μ m).mpr ⟨?_, fun l hl ↦ ?_⟩⟩
    · have hm1 : unitaryLinearIsometryEquiv (U ^ m) v = v := by
        rw [pow_orderOf_eq_one, unitaryLinearIsometryEquiv_one]; rfl
      rw [hpow_eig v μ hv_eig m] at hm1
      have hsub : (μ ^ m - 1) • v = 0 := by rw [sub_smul, one_smul, hm1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
    · by_contra hndvd
      let rem := l % m
      have hrem_lt : rem < m := Nat.mod_lt l (by omega)
      have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0))
      have hμ_rem : μ ^ rem = 1 := by
        have hdiv := Nat.div_add_mod l m
        have h1 : μ ^ l = (μ ^ m) ^ (l / m) * μ ^ rem := by
          conv_lhs => rw [← hdiv, pow_add, pow_mul]
        have hμm : μ ^ m = 1 := by
          have hm1 : unitaryLinearIsometryEquiv (U ^ m) v = v := by
            rw [pow_orderOf_eq_one, unitaryLinearIsometryEquiv_one]; rfl
          rw [hpow_eig v μ hv_eig m] at hm1
          exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hm1, sub_self] :
            (μ ^ m - 1) • v = 0)).resolve_right hv_ne)
        rwa [hl, hμm, one_pow, one_mul, eq_comm] at h1
      have hU_rem_ne1 : U ^ rem ≠ 1 := pow_ne_one_of_lt_orderOf hrem_pos.ne' hrem_lt
      have hU_rem_mem : U ^ rem ∈ unitaryInvariantSubgroup f :=
        (unitaryInvariantSubgroup f).pow_mem hU rem
      refine hfpf (U ^ rem) hU_rem_mem hU_rem_ne1 v hv_ne ?_
      rw [hpow_eig v μ hv_eig rem, hμ_rem, one_smul]
  obtain ⟨hα_norm, hα_prim⟩ := hprim_eig e₁ α he₁_ne hUe₁ he₁
  obtain ⟨_, hβ_prim⟩ := hprim_eig e₂ β he₂_ne hUe₂ he₂
  have : NeZero m := ⟨by omega⟩
  let ζ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ₀_prim : IsPrimitiveRoot ζ₀ m := Complex.isPrimitiveRoot_exp m (by omega)
  obtain ⟨r_α, _, hr_α_eq⟩ := hζ₀_prim.eq_pow_of_pow_eq_one hα_prim.pow_eq_one
  have hr_cop : Nat.Coprime r_α m := by
    rw [← hr_α_eq] at hα_prim
    exact (hζ₀_prim.pow_iff_coprime (by omega) r_α).mp hα_prim
  obtain ⟨c, _, hrc_mod⟩ := exists_coprime_mul_mod_one hm2 hr_cop
  have hαc : α ^ c = ζ₀ := by
    rw [← hr_α_eq, ← pow_mul]
    have hdiv := Nat.div_add_mod (r_α * c) m
    rw [← hdiv, pow_add, pow_mul, hζ₀_prim.pow_eq_one, one_pow, one_mul, hrc_mod, pow_one]
  have hβc_pow : (β ^ c) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hβ_prim.pow_eq_one, one_pow]
  obtain ⟨q, hq_lt, hq_eq⟩ := hζ₀_prim.eq_pow_of_pow_eq_one hβc_pow
  have hβ_eq_αq : β = α ^ q := by
    have h1 : (β ^ c) ^ r_α = ((α ^ q) ^ c) ^ r_α := by
      rw [← hq_eq, ← pow_mul α q c, mul_comm q c, pow_mul α c q, hαc]
    have hpow_rc : ∀ z : ℂ, z ^ m = 1 → (z ^ c) ^ r_α = z := fun z hzm ↦ by
      rw [← pow_mul, mul_comm c r_α]
      have hdiv := Nat.div_add_mod (r_α * c) m
      rw [← hdiv, pow_add, pow_mul, hzm, one_pow, one_mul, hrc_mod, pow_one]
    rwa [hpow_rc β hβ_prim.pow_eq_one,
      hpow_rc (α ^ q) (by rw [← pow_mul, mul_comm, pow_mul, hα_prim.pow_eq_one, one_pow])] at h1
  have hq_cop : Nat.Coprime q m := by
    rw [hβ_eq_αq] at hβ_prim
    exact (hα_prim.pow_iff_coprime (by omega) q).mp hβ_prim
  have hq_gt1 : 1 < q := by
    rcases q with _ | _ | _
    · rw [Nat.coprime_zero_left] at hq_cop; omega
    · exfalso; apply hne; rw [hβ_eq_αq, pow_one]
    · omega
  let ι := twoEigenSlice e₁ e₂ he₁ he₂ horth
  have hfι_maps := mapsTo_ball_comp_linearIsometry hf ι
  have hfι_prop := isProperMap_ball_comp_linearIsometry hf hf_prop ι
  have hfι_rat := isRationalBallMapOn_comp_linearMap hf_rat ι.toLinearMap
    (fun w hw ↦ by simpa [mem_ball_zero_iff] using hw)
  obtain ⟨h, hh_maps, hh0, _, hh_prop, hh_rat, hh_inv⟩ :=
    exists_origin_normalized_rationalProperBallMap hfι_maps hfι_prop hfι_rat
  obtain ⟨P, Q, hQ0, hQ_ball, hPQ, _, hinv_h, _, hsphere2⟩ :=
    exists_reduced_mvPolynomial_of_isRationalProperBallMap hh_maps hh_prop hh_rat
  have hP0 : ∀ j : Fin N, MvPolynomial.eval 0 (P j) = 0 := by
    intro j
    have hj := hPQ 0 (mem_ball_self zero_lt_one) j
    have hz0 : (fun i : Fin 2 ↦ (0 : EuclideanSpace ℂ (Fin 2)) i) = 0 := rfl
    rw [hh0, PiLp.zero_apply, hz0, hQ0, div_one] at hj
    exact hj.symm
  have hdiag_pow_mem : ∀ k : ℕ,
      diagUnitary2 (ζ₀ ^ k) (ζ₀ ^ (q * k))
        (by rw [← hαc, ← pow_mul, norm_pow, hα_norm, one_pow])
        (by rw [← hαc, ← pow_mul, norm_pow, hα_norm, one_pow]) ∈
        unitaryInvariantSubgroup h := by
    intro k
    rw [hh_inv]
    have hUck : U ^ (c * k) ∈ unitaryInvariantSubgroup f :=
      (unitaryInvariantSubgroup f).pow_mem hU (c * k)
    have he₁_k : unitaryLinearIsometryEquiv (U ^ (c * k)) e₁ = (ζ₀ ^ k) • e₁ := by
      rw [hpow_eig e₁ α hUe₁ (c * k), pow_mul, hαc]
    have he₂_k : unitaryLinearIsometryEquiv (U ^ (c * k)) e₂ = (ζ₀ ^ (q * k)) • e₂ := by
      rw [hpow_eig e₂ β hUe₂ (c * k), hβ_eq_αq, ← pow_mul,
        show q * (c * k) = c * (q * k) by ring, pow_mul, hαc]
    exact diagUnitary2_mem_slice_invariant he₁ he₂ horth hUck _ _ he₁_k he₂_k
  have hdvd_ζ₀ : ∀ k : ℕ, linKernel (ζ₀ ^ k) (ζ₀ ^ (q * k)) ∣
      MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
    intro k
    obtain ⟨hQk, hPk⟩ := hinv_h _ (hdiag_pow_mem k)
    exact linKernel_dvd_ballDefectPoly_of_diag_mem hsphere2 _ _ hQk hPk
  by_cases hodd_m : Odd m
  · obtain ⟨s, hs_eq⟩ := hodd_m
    have hs1 : 1 ≤ s := by omega
    have hq_cases : q = 2 ∨ q = s + 1 := by
      have hdvd_s : ∀ k : ℕ,
          linKernel (Complex.exp (2 * Real.pi * Complex.I / ((2 * s + 1 : ℕ) : ℂ)) ^ k)
            (Complex.exp (2 * Real.pi * Complex.I / ((2 * s + 1 : ℕ) : ℂ)) ^ (q * k)) ∣
            MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
        intro k
        have hζ_eq : Complex.exp (2 * Real.pi * Complex.I / ((2 * s + 1 : ℕ) : ℂ)) = ζ₀ := by
          dsimp only [ζ₀]; rw [hs_eq]
        rw [hζ_eq]
        exact hdvd_ζ₀ k
      exact odd_exponent_eq_two_or_inv_two hs1 hh_maps hQ0 hQ_ball hPQ hsphere2
        (by omega) (by omega) (hs_eq ▸ hq_cop) hdvd_s
    refine ⟨⟨s, hs_eq⟩, ?_⟩
    rcases hq_cases with rfl | rfl
    · exact Or.inl hβ_eq_αq
    · right
      rw [hβ_eq_αq, ← pow_mul]
      have h2s : (s + 1) * 2 = m + 1 := by omega
      rw [h2s, pow_add, hα_prim.pow_eq_one, one_mul, pow_one]
  · exfalso
    obtain ⟨e, b, hb_odd, hm_eb⟩ := exists_pow_two_mul_odd m hm_pos
    have he_ge1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | hp
      · rw [pow_zero, one_mul] at hm_eb
        exact False.elim (hodd_m (hm_eb ▸ hb_odd))
      · exact hp
    have hq_odd : Odd q := by
      have hcop2 : Nat.Coprime q 2 := by
        have hdvd2 : 2 ∣ m := ⟨2 ^ (e - 1) * b, by
          rw [hm_eb]
          have h1 : 2 ^ e = 2 * 2 ^ (e - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel he_ge1]
          rw [h1, mul_assoc]⟩
        exact hq_cop.coprime_dvd_right hdvd2
      exact Nat.coprime_two_right.mp hcop2
    by_cases hb_dvd : b ∣ q - 1
    · obtain ⟨f_exp, u_odd, hu_odd, hq1_eq⟩ := exists_pow_two_mul_odd (q - 1) (by omega)
      have hf_ge1 : 1 ≤ f_exp := by
        rcases Nat.eq_zero_or_pos f_exp with rfl | hp
        · rw [pow_zero, one_mul] at hq1_eq
          obtain ⟨k_q, hk_q⟩ := hq_odd
          obtain ⟨k_u, hk_u⟩ := hu_odd
          omega
        · exact hp
      have hf_lt_e : f_exp < e := by
        by_contra hge
        have h2e_dvd : 2 ^ e ∣ q - 1 := by
          rw [hq1_eq]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (not_lt.mp hge)) u_odd
        have hcop_2b : Nat.Coprime (2 ^ e) b := (Nat.coprime_two_left.mpr hb_odd).pow_left e
        have hm_dvd : m ∣ q - 1 := hm_eb ▸ hcop_2b.mul_dvd_of_dvd_of_dvd h2e_dvd hb_dvd
        have h0 := Nat.eq_zero_of_dvd_of_lt hm_dvd (by omega)
        omega
      let r : ℕ := 2 ^ f_exp
      have hr2 : 2 ≤ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ f_exp := Nat.pow_le_pow_right (by decide) hf_ge1
      let step : ℕ := b * 2 ^ (e - 1 - f_exp)
      let η : ℂ := ζ₀ ^ step
      have hη_norm : ‖η‖ = 1 := by
        dsimp [η]; rw [← hαc, ← pow_mul, norm_pow, hα_norm, one_pow]
      have h2r_mul : 2 * r * step = m := by
        dsimp [r, step]
        rw [hm_eb]
        have hexp : 1 + f_exp + (e - 1 - f_exp) = e := by omega
        calc
          2 * 2 ^ f_exp * (b * 2 ^ (e - 1 - f_exp))
            = (2 ^ 1 * 2 ^ f_exp * 2 ^ (e - 1 - f_exp)) * b := by ring
          _ = 2 ^ (1 + f_exp + (e - 1 - f_exp)) * b := by rw [← pow_add, ← pow_add]
          _ = 2 ^ e * b := by rw [hexp]
      have hη_prim : IsPrimitiveRoot η (2 * r) := by
        rw [IsPrimitiveRoot.iff_def]
        refine ⟨by dsimp [η]; rw [← pow_mul, mul_comm step (2 * r), h2r_mul, hζ₀_prim.pow_eq_one],
          fun l hl ↦ ?_⟩
        dsimp [η] at hl
        rw [← pow_mul] at hl
        have hdvd_m : m ∣ step * l := (hζ₀_prim.pow_eq_one_iff_dvd _).mp hl
        rw [← h2r_mul, mul_comm (2 * r) step] at hdvd_m
        have hstep_pos : 0 < step := by
          dsimp [step]; exact Nat.mul_pos hb_odd.pos (pow_pos (by decide) _)
        exact (mul_dvd_mul_iff_left hstep_pos.ne').mp hdvd_m
      have hβ_step : ζ₀ ^ (q * step) = -η := by
        have hq_eq' : q = 1 + 2 ^ f_exp * u_odd := by omega
        have hmul_q : q * step = step + r * step * u_odd := by
          rw [hq_eq', add_mul, one_mul]
          dsimp [r]
          ring
        have hr_step_neg1 : ζ₀ ^ (r * step) = -1 := by
          have h1 : ζ₀ ^ (r * step) = η ^ r := by dsimp [η]; rw [← pow_mul, mul_comm]
          have hsq : (η ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm r 2, hη_prim.pow_eq_one]
          have hne1 : η ^ r ≠ 1 := fun h1' ↦
            Nat.not_dvd_of_pos_of_lt (by omega : 1 ≤ r) (by omega : r < 2 * r)
              ((hη_prim.pow_eq_one_iff_dvd r).mp h1')
          rw [h1]
          exact (sq_eq_one_iff.mp hsq).resolve_left hne1
        rw [hmul_q, pow_add, pow_mul ζ₀ (r * step) u_odd, hr_step_neg1, Odd.neg_one_pow hu_odd]
        dsimp [η]; ring
      exact not_even_neg_eigenvalues_ballDefectPoly hr2 hQ0 hP0 hinv_h hsphere2
        hη_norm hη_prim fun k ↦ by
          have hmem := hdiag_pow_mem (step * k)
          have h1 : ζ₀ ^ (step * k) = η ^ k := by dsimp [η]; rw [pow_mul]
          have h2 : ζ₀ ^ (q * (step * k)) = (-η) ^ k := by
            rw [← mul_assoc, pow_mul, hβ_step]
          convert hmem using 1
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h1, h2]
    · have hb_ge3 : 3 ≤ b := by
        obtain ⟨kb, hkb⟩ := hb_odd
        by_cases hkb0 : kb = 0
        · have hb1 : b = 1 := by omega
          rw [hb1] at hb_dvd; exact False.elim (hb_dvd (one_dvd _))
        · omega
      obtain ⟨s_b, hs_b⟩ := hb_odd
      have hs_b1 : 1 ≤ s_b := by omega
      let step2b : ℕ := 2 ^ (e - 1)
      have h2b_mul : (2 * b) * step2b = m := by
        dsimp [step2b]
        rw [hm_eb, mul_comm (2 * b), ← mul_assoc, ← pow_succ, Nat.sub_add_cancel he_ge1]
      let ζ₂b : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * b : ℕ) : ℂ))
      have hζ₀_2b : ζ₀ ^ step2b = ζ₂b := by
        dsimp only [ζ₀, ζ₂b]; rw [← Complex.exp_nat_mul]; congr 1
        have hm_eq : (m : ℂ) = ((2 * b : ℕ) : ℂ) * (step2b : ℂ) := by exact_mod_cast h2b_mul.symm
        have hst_ne : (step2b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
        have h2b_ne : ((2 * b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hm_eq]; field_simp [hst_ne, h2b_ne]
      have hζ₂b_prim : IsPrimitiveRoot ζ₂b (2 * b) := Complex.isPrimitiveRoot_exp (2 * b) (by omega)
      let q₁ : ℕ := q % (2 * b)
      have hq₁_lt : q₁ < 2 * b := Nat.mod_lt q (by omega)
      have hq₁_cop : Nat.Coprime q₁ (2 * b) := by
        have hcop_2b : Nat.Coprime q (2 * b) := hq_cop.coprime_dvd_right ⟨step2b, h2b_mul.symm⟩
        dsimp [q₁, Nat.Coprime]; rw [← Nat.gcd_rec (2 * b) q]; exact hcop_2b.symm
      have hq₁_odd : Odd q₁ :=
        Nat.coprime_two_right.mp (hq₁_cop.coprime_dvd_right (dvd_mul_right 2 b))
      have hnot_b_dvd_q₁ : ¬ (b ∣ q₁ - 1) := by
        intro hdvd1; apply hb_dvd
        have hq_div := Nat.div_add_mod q (2 * b)
        have hq₁_ge1 : 1 ≤ q₁ := hq₁_odd.pos
        have hsub : q - 1 = 2 * b * (q / (2 * b)) + (q₁ - 1) := by omega
        rw [hsub]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left b 2) _) hdvd1
      have hmod_b_cases : ∀ (p_exp : ℕ), p_exp < 2 * b → Odd p_exp →
          Nat.Coprime p_exp (2 * b) → ¬ (b ∣ p_exp - 1) →
          (∀ k : ℕ, linKernel (ζ₂b ^ k) (ζ₂b ^ (p_exp * k)) ∣
            MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q)) →
          p_exp % b = 2 ∨ p_exp % b = s_b + 1 := by
        intro p_exp _ hp_odd hp_cop hp_ndvd hp_dvd
        let r_b : ℕ := p_exp % b
        have hrb_lt : r_b < b := Nat.mod_lt p_exp (by omega)
        have hrb_cop : Nat.Coprime r_b b := by
          have hc1 : Nat.Coprime p_exp b := hp_cop.coprime_dvd_right (dvd_mul_left b 2)
          dsimp [r_b, Nat.Coprime]
          rw [← Nat.gcd_rec b p_exp]
          exact hc1.symm
        have hrb_gt1 : 1 < r_b := by
          rcases hr_eq : r_b with _ | _ | _
          · rw [hr_eq, Nat.coprime_zero_left] at hrb_cop; omega
          · exfalso; apply hp_ndvd
            have hp_div := Nat.div_add_mod p_exp b
            dsimp [r_b] at hr_eq
            rw [hr_eq] at hp_div
            have _hp_ge1 : 1 ≤ p_exp := hp_odd.pos
            exact ⟨p_exp / b, by omega⟩
          · omega
        let ζ_b : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((2 * s_b + 1 : ℕ) : ℂ))
        have hζ₂b_sq : ζ₂b ^ 2 = ζ_b := by
          dsimp only [ζ₂b, ζ_b]
          rw [← Complex.exp_nat_mul, ← hs_b]
          congr 1
          have hb_ne : ((b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          push_cast
          field_simp [hb_ne]
        have hζb_prim : IsPrimitiveRoot ζ_b b := by
          rw [hs_b]
          exact Complex.isPrimitiveRoot_exp (2 * s_b + 1) (by omega)
        exact odd_exponent_eq_two_or_inv_two hs_b1 hh_maps hQ0 hQ_ball hPQ hsphere2
          hrb_gt1 (hs_b ▸ hrb_lt) (hs_b ▸ hrb_cop) fun k ↦ by
            have hd2 := hp_dvd (2 * k)
            have h1 : ζ₂b ^ (2 * k) = ζ_b ^ k := by rw [pow_mul, hζ₂b_sq]
            have h2 : ζ₂b ^ (p_exp * (2 * k)) = ζ_b ^ (r_b * k) := by
              rw [show p_exp * (2 * k) = 2 * (p_exp * k) by ring, pow_mul, hζ₂b_sq]
              have hp_div := Nat.div_add_mod p_exp b
              conv_lhs => rw [← hp_div, add_mul, mul_assoc, pow_add, pow_mul,
                hζb_prim.pow_eq_one, one_pow, one_mul]
            rwa [h1, h2] at hd2
      have hdvd_q₁ : ∀ k : ℕ, linKernel (ζ₂b ^ k) (ζ₂b ^ (q₁ * k)) ∣
          MvPolynomial.rename (finSumFinEquiv (m := 2) (n := 2)) (ballDefectPoly P Q) := by
        intro k
        have hd := hdvd_ζ₀ (step2b * k)
        have h1 : ζ₀ ^ (step2b * k) = ζ₂b ^ k := by rw [pow_mul, hζ₀_2b]
        have h2 : ζ₀ ^ (q * (step2b * k)) = ζ₂b ^ (q₁ * k) := by
          rw [show q * (step2b * k) = step2b * (q * k) by ring, pow_mul, hζ₀_2b]
          have hq_div := Nat.div_add_mod q (2 * b)
          conv_lhs => rw [← hq_div, add_mul, mul_assoc, pow_add, pow_mul,
            hζ₂b_prim.pow_eq_one, one_pow, one_mul]
        rwa [h1, h2] at hd
      rcases hmod_b_cases q₁ hq₁_lt hq₁_odd hq₁_cop hnot_b_dvd_q₁ hdvd_q₁ with hq₁_2 | hq₁_s1
      · have hq₁_eq : q₁ = b + 2 := by
          have hdiv := Nat.div_add_mod q₁ b
          rw [hq₁_2] at hdiv
          have hlt2 : q₁ / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq₁_lt
          rcases hquot : q₁ / b with _ | _ | _
          · rw [hquot, mul_zero, zero_add] at hdiv
            rw [← hdiv] at hq₁_odd
            exact False.elim (by obtain ⟨x, hx⟩ := hq₁_odd; omega)
          · rw [hquot, zero_add, mul_one] at hdiv; omega
          · rw [hquot] at hlt2; omega
        have hd1 := hdvd_q₁ 1
        rw [mul_one, hq₁_eq] at hd1
        exact not_angle_cone_of_dvd_ballDefectPoly (m := 2 * b) (by omega) hh_maps hQ0 hQ_ball
          hPQ hsphere2 (a := 1) (b := b + 2) (by omega) (by omega) (by omega) (by omega)
          (by omega) hd1
      · obtain ⟨q₂, hq₂_lt, hq₁₂_mod⟩ := exists_coprime_mul_mod_one (by omega : 2 ≤ 2 * b) hq₁_cop
        let ι' := twoEigenSlice e₂ e₁ he₂ he₁
          (by have hc := congrArg (starRingEnd ℂ) horth; rwa [inner_conj_symm, map_zero] at hc)
        have hfι'_maps := mapsTo_ball_comp_linearIsometry hf ι'
        have hfι'_prop := isProperMap_ball_comp_linearIsometry hf hf_prop ι'
        have hfι'_rat := isRationalBallMapOn_comp_linearMap hf_rat ι'.toLinearMap
          (fun w hw ↦ by simpa [mem_ball_zero_iff] using hw)
        obtain ⟨h', hh'_maps, _, _, hh'_prop, hh'_rat, hh'_inv⟩ :=
          exists_origin_normalized_rationalProperBallMap hfι'_maps hfι'_prop hfι'_rat
        obtain ⟨P', Q', hQ'0, hQ'_ball, hP'Q', _, hinv_h', _, hsphere'2⟩ :=
          exists_reduced_mvPolynomial_of_isRationalProperBallMap hh'_maps hh'_prop hh'_rat
        have hq₂_mod_b : q₂ % b = 2 := by
          have h1 : (q₁ * q₂) % b = 1 := by
            have hd := Nat.div_add_mod (q₁ * q₂) (2 * b)
            rw [hq₁₂_mod] at hd
            have h2b : 2 * b * (q₁ * q₂ / (2 * b)) + 1 = b * (2 * (q₁ * q₂ / (2 * b))) + 1 := by
              ring
            rw [← hd, h2b, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]
          have h2 : ((s_b + 1) * q₂) % b = 1 := by
            calc ((s_b + 1) * q₂) % b = ((q₁ % b) * q₂) % b := by rw [hq₁_s1]
              _ = (q₁ * q₂) % b := Nat.mod_mul_mod q₁ q₂ b
              _ = 1 := h1
          have hmul2 : (2 * ((s_b + 1) * q₂)) % b = 2 % b := by
            rw [Nat.mul_mod, h2, mul_one, Nat.mod_mod]
          have h2s1 : (2 * (s_b + 1)) % b = 1 := by
            have hsb : 2 * (s_b + 1) = b * 1 + 1 := by omega
            rw [hsb, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < b)]
          have hlhs : (2 * ((s_b + 1) * q₂)) % b = q₂ % b := by
            rw [← mul_assoc, Nat.mul_mod, h2s1, one_mul, Nat.mod_mod]
          rw [hlhs, Nat.mod_eq_of_lt (by omega : 2 < b)] at hmul2
          exact hmul2
        have hq₂_odd : Odd q₂ := by
          by_contra hnot_odd
          obtain ⟨kq, hkq⟩ := Nat.not_odd_iff_even.mp hnot_odd
          have heven_prod : (q₁ * q₂) % 2 = 0 := by
            rw [hkq, ← two_mul, ← mul_assoc, mul_comm _ 2, mul_assoc, Nat.mul_mod_right]
          have hmod2 : (q₁ * q₂) % 2 = ((q₁ * q₂) % (2 * b)) % 2 :=
            (Nat.mod_mod_of_dvd _ ⟨b, rfl⟩).symm
          rw [hq₁₂_mod] at hmod2
          omega
        have hq₂_eq : q₂ = b + 2 := by
          have hdiv := Nat.div_add_mod q₂ b
          rw [hq₂_mod_b] at hdiv
          have hlt2 : q₂ / b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hq₂_lt
          rcases hquot : q₂ / b with _ | _ | _
          · rw [hquot, mul_zero, zero_add] at hdiv
            rw [← hdiv] at hq₂_odd
            exact False.elim (by obtain ⟨x, hx⟩ := hq₂_odd; omega)
          · rw [hquot, zero_add, mul_one] at hdiv; omega
          · rw [hquot] at hlt2; omega
        have hD'_mem : diagUnitary2 (ζ₂b ^ 1) (ζ₂b ^ (b + 2))
            (by rw [pow_one, ← hζ₀_2b, ← hαc, ← pow_mul, norm_pow, hα_norm, one_pow])
            (by rw [← hζ₀_2b, ← pow_mul, ← hαc, ← pow_mul, norm_pow, hα_norm, one_pow]) ∈
            unitaryInvariantSubgroup h' := by
          rw [hh'_inv]
          let exp_k : ℕ := c * (step2b * q₂)
          have hU_exp : U ^ exp_k ∈ unitaryInvariantSubgroup f :=
            (unitaryInvariantSubgroup f).pow_mem hU exp_k
          have he₂_exp : unitaryLinearIsometryEquiv (U ^ exp_k) e₂ = (ζ₂b ^ 1) • e₂ := by
            rw [hpow_eig e₂ β hUe₂ exp_k, hβ_eq_αq, ← pow_mul]
            have hexp : q * exp_k = c * (step2b * (q * q₂)) := by dsimp [exp_k]; ring
            rw [hexp, pow_mul, hαc, pow_mul, hζ₀_2b]
            have hq_div := Nat.div_add_mod q (2 * b)
            have hmod1 : ζ₂b ^ (q * q₂) = ζ₂b ^ 1 := by
              have hqq₂ : ζ₂b ^ (q * q₂) = ζ₂b ^ (q₁ * q₂) := by
                conv_lhs => rw [← hq_div, add_mul, mul_assoc, pow_add, pow_mul,
                  hζ₂b_prim.pow_eq_one, one_pow, one_mul]
              rw [hqq₂]
              have hd := Nat.div_add_mod (q₁ * q₂) (2 * b)
              conv_lhs => rw [← hd, pow_add, pow_mul, hζ₂b_prim.pow_eq_one, one_pow, one_mul,
                hq₁₂_mod]
            rw [hmod1]
          have he₁_exp : unitaryLinearIsometryEquiv (U ^ exp_k) e₁ =
              (ζ₂b ^ (b + 2)) • e₁ := by
            rw [hpow_eig e₁ α hUe₁ exp_k]
            dsimp only [exp_k]
            rw [pow_mul, hαc, pow_mul, hζ₀_2b, hq₂_eq]
          exact diagUnitary2_mem_slice_invariant he₂ he₁ _ hU_exp _ _ he₂_exp he₁_exp
        obtain ⟨hQ'k, hP'k⟩ := hinv_h' _ hD'_mem
        have hdvd' := linKernel_dvd_ballDefectPoly_of_diag_mem hsphere'2 _ _ hQ'k hP'k
        exact not_angle_cone_of_dvd_ballDefectPoly (m := 2 * b) (by omega) hh'_maps hQ'0
          hQ'_ball hP'Q' hsphere'2 (a := 1) (b := b + 2) (by omega) (by omega) (by omega)
          (by omega) (by omega) hdvd'

end EigenvaluePair

end PaperLib.SeveralComplexVariables

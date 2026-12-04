/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import TauCeti.NumberTheory.DiophantineApproximation.AlgebraicExponent

import Mathlib.Order.CountableDenseLinearOrder
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Polynomial.SupNorm.Factor
import TauCeti.Analysis.Polynomial.SupNorm.Northcott
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.DiophantineApproximation.MahlerExponent
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Uniform Polynomial Approximation Exponent, Gelfond Bounds, and Bugeaud–Wirsing Transference

Defines the uniform polynomial approximation exponent $\widehat{\omega}_n(\xi)$ and proves
Dirichlet's bound $n \le \widehat{\omega}_n(\xi) \le \omega_n(\xi)$, the finite-exponent lower
bound, Gelfond's divisibility and coprimality bounds, the closest-root derivative estimate,
Wirsing's irreducible-polynomial lemma, Bugeaud–Wirsing transference
$\omega_n(\xi) \le \omega_n^*(\xi) + n - 1$, and Wirsing's conjecture $\omega_n^*(\xi) \ge n$
with its unconditional degree-one proof, Liouville witnesses, and transcendence sharpness,
all under standard Lean axioms.

## Main definitions

* `PaperLib.DiophantineApproximation.IsUniformMahlerApprox`: uniform degree-`n` polynomial
  approximation predicate at exponent `w`.
* `PaperLib.DiophantineApproximation.uniformMahlerExponent`: the uniform polynomial approximation
  exponent $\widehat{\omega}_n(\xi)$.
* `PaperLib.DiophantineApproximation.WirsingConjectureFor`,
  `PaperLib.DiophantineApproximation.WirsingConjecture`: canonical statements of Wirsing's
  conjecture in degree `n` and for all `n ≥ 1`.

## Main results

* `PaperLib.DiophantineApproximation.uniformMahlerExponent_le_mahlerExponent`,
  `PaperLib.DiophantineApproximation.natCast_le_uniformMahlerExponent`,
  `PaperLib.Transcendental.natCast_le_uniformMahlerExponent`,
  `PaperLib.DiophantineApproximation.exists_supNorm_rpow_neg_le_abs_aeval_of_mahlerExponent_lt`:
  comparison $\widehat{\omega}_n(\xi) \le \omega_n(\xi)$, Dirichlet's uniform lower bound, and
  the finite-exponent polynomial lower bound.
* `PaperLib.Polynomial.supNorm_le_two_pow_mul_supNorm_of_dvd`,
  `PaperLib.Polynomial.exp_neg_natCast_mul_supNorm_lt_of_dvd`,
  `PaperLib.Polynomial.isCoprime_map_rat_of_supNorm_le_exp_neg_mul`,
  `PaperLib.Polynomial.isCoprime_map_real_of_supNorm_le_exp_neg_mul`:
  Gelfond's divisibility height bounds and coprimality criteria over $\mathbb{Q}$ and
  $\mathbb{R}$.
* `PaperLib.Polynomial.exists_root_min_norm_sub`,
  `PaperLib.Polynomial.norm_sub_mul_norm_eval_derivative_le`,
  `PaperLib.DiophantineApproximation.exists_root_norm_sub_mul_abs_aeval_derivative_le`:
  closest-root derivative estimates and algebraic root height bounds.
* `PaperLib.DiophantineApproximation.infinite_irreducible_supNorm_approx`,
  `PaperLib.DiophantineApproximation.mahlerExponent_le_algebraicApproximationExponent_add`,
  and
`PaperLib.DiophantineApproximation.mahlerExponent_eq_top_iff_algebraicApproximationExponent_eq_top`
  (Wirsing's irreducible-polynomial lemma and Bugeaud–Wirsing transference).
* `PaperLib.DiophantineApproximation.wirsingConjectureFor_one`,
  `PaperLib.DiophantineApproximation.WirsingConjectureFor.infinite_algebraicApproximations`,
  `PaperLib.DiophantineApproximation.algebraicApproximationExponent_liouvilleNumber`,
  `PaperLib.DiophantineApproximation.algebraicApproximationExponent_two_sqrt_two`,
  `PaperLib.DiophantineApproximation.not_two_le_algebraicApproximationExponent_two_sqrt_two`:
  degree-one Wirsing conjecture, Liouville witnesses, and transcendence sharpness.

## References

* V. I. Bernik and M. M. Dodson, *Metric Diophantine Approximation on Manifolds*,
  Cambridge Univ. Press, 1999, DOI: `10.1017/cbo9780511565991`.
* H. Davenport and W. M. Schmidt, *Approximation to real numbers by algebraic integers*,
  Acta Arith. 15 (1969), DOI: `10.4064/aa-15-4-393-416`.
* A. Marnat and N. G. Moshchevitin, *An optimal bound for the ratio between ordinary and
  uniform exponents of Diophantine approximation*, Mathematika 66 (2020),
  DOI: `10.1112/mtk.12045`.
* K. F. Roth, *Rational approximations to algebraic numbers*, Mathematika 2 (1955),
  DOI: `10.1112/s0025579300000644`.
* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972),
  DOI: `10.2307/1970824`.
* W. M. Schmidt, *Diophantine Approximation*, Lecture Notes in Math., Springer, 1980,
  DOI: `10.1007/978-3-540-38645-2`.
* E. Wirsing, *Approximation mit algebraischen Zahlen beschränkten Grades*,
  J. Reine Angew. Math. 206 (1961), DOI: `10.1515/crll.1961.206.67`.
-/

public section

open Filter Finset Polynomial
open scoped ENNReal

namespace PaperLib.Polynomial

private lemma supNorm_map_intCast_complex (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).supNorm = P.supNorm := by
  simp only [supNorm_eq_iSup, coeff_map, Int.coe_castRingHom, Complex.norm_intCast, Int.norm_eq_abs]

private lemma norm_eval_map_complex (S : ℤ[X]) (ξ : ℝ) :
    ‖(S.map (Int.castRingHom ℂ)).eval (ξ : ℂ)‖ = |_root_.Polynomial.aeval ξ S| := by
  rw [show (S.map (Int.castRingHom ℂ)).eval (ξ : ℂ) = _root_.Polynomial.aeval (ξ : ℂ) S by
    simp [eval_map, aeval_def], show (ξ : ℂ) = algebraMap ℝ ℂ ξ from rfl, aeval_algebraMap_apply]
  simp [Real.norm_eq_abs]

private lemma one_le_supNorm_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : (1 : ℝ) ≤ P.supNorm :=
  (by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hP) :
    (1 : ℝ) ≤ |(P.leadingCoeff : ℝ)|).trans
      (by simpa [coeff_natDegree, Int.norm_eq_abs] using P.le_supNorm P.natDegree)

private lemma exists_list_irreducible_of_isPrimitive {Q : ℤ[X]} (hQ : Q.IsPrimitive) :
    ∃ (u : ℤˣ) (L : List ℤ[X]),
      (∀ P ∈ L, Irreducible P ∧ 0 < P.leadingCoeff ∧ 1 ≤ P.natDegree) ∧
        Q = C (u : ℤ) * L.prod := by
  obtain ⟨m, hm, u₀, hu₀⟩ := WfDvdMonoid.exists_factors Q hQ.ne_zero
  have huC : (u₀ : ℤ[X]) = C ((u₀ : ℤ[X]).coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u₀.isUnit)
  obtain ⟨u₁, hu₁⟩ := isUnit_C.mp (huC ▸ u₀.isUnit)
  have hQeq : Q = C (u₁ : ℤ) * m.toList.prod := by
    rw [hu₁, ← huC, mul_comm, Multiset.prod_toList, hu₀]
  have hL₀ : ∀ P ∈ m.toList, Irreducible P ∧ 1 ≤ P.natDegree := fun P hP ↦ by
    have hPm : P ∈ m := Multiset.mem_toList.mp hP
    refine ⟨hm P hPm, Nat.pos_of_ne_zero fun h0 ↦ (hm P hPm).not_isUnit ?_⟩
    have hPp : P.IsPrimitive := isPrimitive_of_dvd hQ
      (hu₀ ▸ dvd_mul_of_dvd_left (Multiset.dvd_prod hPm) _)
    have hC := eq_C_of_natDegree_eq_zero h0
    have hc : P.content = 1 := isPrimitive_iff_content_eq_one.mp hPp
    rw [hC, content_C] at hc
    exact hC ▸ (Int.isUnit_iff_abs_eq.mpr (Int.abs_eq_normalize _ ▸ hc)).map C
  have hnorm : ∀ L₀ : List ℤ[X], (∀ P ∈ L₀, Irreducible P ∧ 1 ≤ P.natDegree) →
      ∃ (s : ℤˣ) (L : List ℤ[X]),
        (∀ P ∈ L, Irreducible P ∧ 0 < P.leadingCoeff ∧ 1 ≤ P.natDegree) ∧
          L₀.prod = C (s : ℤ) * L.prod := by
    intro L₀; induction L₀ with
    | nil => exact fun _ ↦ ⟨1, [], by simp, by simp⟩
    | cons P Ps ih =>
      intro hPPs
      have hP := hPPs P List.mem_cons_self
      obtain ⟨s, L, hL, hPs⟩ := ih fun R hR ↦ hPPs R (List.mem_cons_of_mem P hR)
      by_cases hlc : 0 < P.leadingCoeff
      · refine ⟨s, P :: L, fun R hR ↦ ?_, by rw [List.prod_cons, List.prod_cons, hPs]; ring⟩
        rcases List.mem_cons.mp hR with rfl | hRL
        · exact ⟨hP.1, hlc, hP.2⟩
        · exact hL R hRL
      · refine ⟨-s, -P :: L, fun R hR ↦ ?_, by
          rw [List.prod_cons, List.prod_cons, hPs, Units.val_neg, map_neg]; ring⟩
        rcases List.mem_cons.mp hR with rfl | hRL
        · have hirr_neg : Irreducible (-P) :=
            (show Associated P (-P) from ⟨-1, by simp⟩).irreducible hP.1
          refine ⟨hirr_neg, ?_, (natDegree_neg P).symm ▸ hP.2⟩
          rw [leadingCoeff_neg, Left.neg_pos_iff]
          exact lt_of_le_of_ne (not_lt.mp hlc) (leadingCoeff_ne_zero.mpr hP.1.ne_zero)
        · exact hL R hRL
  obtain ⟨s, L, hL, hprod⟩ := hnorm m.toList hL₀
  exact ⟨u₁ * s, L, hL, by rw [hQeq, hprod, Units.val_mul, C_mul, mul_assoc]⟩

private lemma eval_derivative_prod_X_sub_C_div (m : Multiset ℂ) {z : ℂ} (hz : ∀ β ∈ m, z ≠ β) :
    (m.map fun β ↦ X - C β).prod.derivative.eval z / (m.map fun β ↦ X - C β).prod.eval z =
      (m.map fun β ↦ (z - β)⁻¹).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    have hα : z - α ≠ 0 := sub_ne_zero.mpr (hz α (Multiset.mem_cons_self α s))
    have hs : ∀ β ∈ s, z ≠ β := fun β hβ ↦ hz β (Multiset.mem_cons_of_mem hβ)
    have hq0 : (s.map fun β ↦ X - C β).prod.eval z ≠ 0 := by
      rw [eval_multiset_prod, Multiset.map_map]; refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨β, hβ, hval⟩ := Multiset.mem_map.mp h0
      exact sub_ne_zero.mpr (hs β hβ) (by simpa [eval_sub, eval_X, eval_C] using hval)
    rw [Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_X_sub_C, one_mul,
      eval_add, eval_mul, eval_mul, eval_sub, eval_X, eval_C, Multiset.map_cons,
      Multiset.sum_cons, ← ih hs]; field_simp [hα, hq0]

private lemma norm_multiset_sum_le_sum_norm (m : Multiset ℂ) : ‖m.sum‖ ≤ (m.map norm).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simpa only [Multiset.sum_cons, Multiset.map_cons] using (norm_add_le a s.sum).trans (by gcongr)

/-! ### Gelfond's factor and coprimality bounds -/

/-- **Gelfond's divisor height bound.** If $P, Q \in \mathbb{Z}[X]$ with $Q \ne 0$ and $P \mid Q$,
then $\|P\| \le 2^{\deg Q} \|Q\|$. -/
theorem supNorm_le_two_pow_mul_supNorm_of_dvd {P Q : ℤ[X]} (hQ : Q ≠ 0) (hPQ : P ∣ Q) :
    P.supNorm ≤ (2 : ℝ) ^ Q.natDegree * Q.supNorm := by
  obtain ⟨R, hQeq⟩ := hPQ
  let f : Fin 2 → ℂ[X] := ![P.map (Int.castRingHom ℂ), R.map (Int.castRingHom ℂ)]
  have hG := prod_supNorm_le_two_pow_mul_supNorm_prod (Finset.univ : Finset (Fin 2)) f
  simp only [Fin.prod_univ_two, f, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← _root_.Polynomial.map_mul, ← hQeq,
    natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)),
    supNorm_map_intCast_complex] at hG
  exact (le_mul_of_one_le_right P.supNorm_nonneg
    (one_le_supNorm_of_ne_zero fun (h : R = 0) ↦ hQ (by simp [hQeq, h]))).trans hG

/-- **Gelfond's exponential-shift bound.** For $n \ge 1$ and $P, Q \in \mathbb{Z}[X]$ with
$Q \ne 0$, $\deg Q \le n$, and $P \mid Q$, we have $e^{-n} \|P\| < \|Q\|$. -/
theorem exp_neg_natCast_mul_supNorm_lt_of_dvd {n : ℕ} (hn : 1 ≤ n) {P Q : ℤ[X]} (hQ : Q ≠ 0)
    (hdeg : Q.natDegree ≤ n) (hPQ : P ∣ Q) :
    Real.exp (-(n : ℝ)) * P.supNorm < Q.supNorm := by
  have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hP := (supNorm_le_two_pow_mul_supNorm_of_dvd hQ hPQ).trans_lt (mul_lt_mul_of_pos_right
    ((pow_le_pow_right₀ (by norm_num) hdeg).trans_lt ((pow_lt_pow_left₀ h2lt (by positivity)
      (by omega)).trans_eq (by rw [← Real.exp_nat_mul, mul_one])))
    (zero_lt_one.trans_le (one_le_supNorm_of_ne_zero hQ)))
  calc Real.exp (-(n : ℝ)) * P.supNorm
      < Real.exp (-(n : ℝ)) * (Real.exp (n : ℝ) * Q.supNorm) := by gcongr
    _ = Q.supNorm := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Coprimality over $\mathbb{Q}$ from Gelfond's shift bound.** If $n \ge 1$,
$P \in \mathbb{Z}[X]$ is irreducible, $Q \in \mathbb{Z}[X]$ is nonzero of degree at most $n$,
and $\|Q\| \le e^{-n} \|P\|$, then the images of $P$ and $Q$ in $\mathbb{Q}[X]$ are coprime. -/
theorem isCoprime_map_rat_of_supNorm_le_exp_neg_mul {n : ℕ} (hn : 1 ≤ n) {P Q : ℤ[X]}
    (hP : Irreducible P) (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ n)
    (hsup : Q.supNorm ≤ Real.exp (-(n : ℝ)) * P.supNorm) :
    IsCoprime (P.map (algebraMap ℤ ℚ)) (Q.map (algebraMap ℤ ℚ)) := by
  by_cases hdegP : P.natDegree = 0
  · obtain ⟨u, hu⟩ : IsUnit (P.map (algebraMap ℤ ℚ)) := by
      rw [eq_C_of_natDegree_eq_zero hdegP, _root_.Polynomial.map_C]
      refine isUnit_C.mpr (Ne.isUnit fun h0 ↦ hP.ne_zero ?_)
      rw [eq_C_of_natDegree_eq_zero hdegP, show P.coeff 0 = 0 by simpa [algebraMap_int_eq] using h0,
        map_zero]
    exact ⟨↑u⁻¹, 0, by rw [← hu, Units.inv_mul, zero_mul, add_zero]⟩
  · have hPprim : P.IsPrimitive := isPrimitive_iff_content_eq_one.mpr <|
      (hP.isUnit_or_isUnit P.eq_C_content_mul_primPart).elim
        (fun hu ↦ by rw [← normalize_content, normalize_eq_one.mpr (isUnit_C.mp hu)])
        (fun hu ↦ absurd (natDegree_primPart (p := P) ▸ natDegree_eq_zero_of_isUnit hu) hdegP)
    have hirrQ : Irreducible (P.map (algebraMap ℤ ℚ)) :=
      algebraMap_int_eq ℚ ▸ (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hPprim).mp hP
    exact hirrQ.coprime_iff_not_dvd.mpr fun hdvd ↦
      (exp_neg_natCast_mul_supNorm_lt_of_dvd hn hQ hdeg
        ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hPprim).mpr
          (by simpa [algebraMap_int_eq] using hdvd))).not_ge hsup

/-- **Coprimality over $\mathbb{R}$ from Gelfond's shift bound.** Under the same hypotheses as
`PaperLib.Polynomial.isCoprime_map_rat_of_supNorm_le_exp_neg_mul`, the images of $P$ and $Q$ in
$\mathbb{R}[X]$ are coprime. -/
theorem isCoprime_map_real_of_supNorm_le_exp_neg_mul {n : ℕ} (hn : 1 ≤ n) {P Q : ℤ[X]}
    (hP : Irreducible P) (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ n)
    (hsup : Q.supNorm ≤ Real.exp (-(n : ℝ)) * P.supNorm) :
    IsCoprime (P.map (algebraMap ℤ ℝ)) (Q.map (algebraMap ℤ ℝ)) := by
  have h := (isCoprime_map_rat_of_supNorm_le_exp_neg_mul hn hP hQ hdeg hsup).map
    (_root_.Polynomial.mapRingHom (algebraMap ℚ ℝ))
  simpa only [_root_.Polynomial.coe_mapRingHom, _root_.Polynomial.map_map,
    show (algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℝ from RingHom.ext_int _ _] using h

/-! ### Closest-root derivative bound -/

/-- Every complex polynomial of degree at least `1` has a root minimizing the distance to `z`. -/
theorem exists_root_min_norm_sub {S : ℂ[X]} (hS : 1 ≤ S.natDegree) (z : ℂ) :
    ∃ α ∈ S.roots, ∀ β ∈ S.roots, ‖z - α‖ ≤ ‖z - β‖ := by
  classical
  have hne : S.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr fun h0 ↦ by
    have := (IsAlgClosed.splits S).natDegree_eq_card_roots
    rw [h0, Multiset.card_zero] at this; omega
  obtain ⟨α, hα, hmin⟩ := Finset.exists_min_image S.roots.toFinset (fun β ↦ ‖z - β‖) hne
  exact ⟨α, Multiset.mem_toFinset.mp hα, fun β hβ ↦ hmin β (Multiset.mem_toFinset.mpr hβ)⟩

/-- **Closest-root derivative bound.** If $S \in \mathbb{C}[X]$ has degree at least $1$ and
$\alpha$ is a root of $S$ closest to $z \in \mathbb{C}$, then
$|z - \alpha| \cdot |S'(z)| \le (\deg S) \cdot |S(z)|$. -/
theorem norm_sub_mul_norm_eval_derivative_le {S : ℂ[X]} (hS : 1 ≤ S.natDegree) (z : ℂ)
    {α : ℂ} (hα : α ∈ S.roots) (hmin : ∀ β ∈ S.roots, ‖z - α‖ ≤ ‖z - β‖) :
    ‖z - α‖ * ‖S.derivative.eval z‖ ≤ S.natDegree * ‖S.eval z‖ := by
  have hS0 : S ≠ 0 := fun h ↦ by simp [h] at hS
  by_cases hz : S.eval z = 0
  · simp [show z - α = 0 by simpa using hmin z ((mem_roots hS0).mpr hz), hz]
  · have hne : ∀ β ∈ S.roots, z ≠ β := fun β hβ hEq ↦ hz ((mem_roots hS0).mp (hEq ▸ hβ))
    have hαpos : 0 < ‖z - α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne α hα))
    have hnorm_div : ‖S.derivative.eval z‖ / ‖S.eval z‖ ≤ S.natDegree * ‖z - α‖⁻¹ := by
      rw [← norm_div, show S.derivative.eval z / S.eval z = (S.roots.map fun β ↦ (z - β)⁻¹).sum by
        conv_lhs => rw [(IsAlgClosed.splits S).eq_prod_roots]
        rw [derivative_C_mul, eval_mul, eval_mul, eval_C,
          mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hS0)]
        exact eval_derivative_prod_X_sub_C_div S.roots hne]
      calc ‖(S.roots.map fun β ↦ (z - β)⁻¹).sum‖
          ≤ ((S.roots.map fun β ↦ (z - β)⁻¹).map norm).sum := norm_multiset_sum_le_sum_norm _
        _ = (S.roots.map fun β ↦ ‖z - β‖⁻¹).sum := by rw [Multiset.map_map]; congr 1; ext β; simp
        _ ≤ (S.roots.map fun _ ↦ ‖z - α‖⁻¹).sum :=
            Multiset.sum_map_le_sum_map _ _ fun β hβ ↦ inv_anti₀ hαpos (hmin β hβ)
        _ = S.natDegree * ‖z - α‖⁻¹ := by simp [(IsAlgClosed.splits S).natDegree_eq_card_roots]
    calc ‖z - α‖ * ‖S.derivative.eval z‖
        = ‖z - α‖ * ‖S.eval z‖ * (‖S.derivative.eval z‖ / ‖S.eval z‖) := by
            field_simp [(norm_pos_iff.mpr hz).ne']
      _ ≤ ‖z - α‖ * ‖S.eval z‖ * (S.natDegree * ‖z - α‖⁻¹) := by gcongr
      _ = S.natDegree * ‖S.eval z‖ := by field_simp [hαpos.ne']

end PaperLib.Polynomial

/-! ### Uniform polynomial approximation exponent -/

namespace PaperLib.DiophantineApproximation

open TauCeti

/-- `IsUniformMahlerApprox n ξ w` holds when for all sufficiently large real heights `H ≥ H₀`
(`H₀ ≥ 1`) there exists `P ≠ 0` in `ℤ[X]` with `P.natDegree ≤ n`, `P.supNorm ≤ H`, and
`0 < |P(ξ)| ≤ H ^ (-w)`. -/
def IsUniformMahlerApprox (n : ℕ) (ξ w : ℝ) : Prop :=
  ∃ H₀ ≥ (1 : ℝ), ∀ H ≥ H₀, ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ H ∧
    0 < |_root_.Polynomial.aeval ξ P| ∧ |_root_.Polynomial.aeval ξ P| ≤ H ^ (-w)

/-- Unfolding lemma for `IsUniformMahlerApprox`. -/
theorem isUniformMahlerApprox_def (n : ℕ) (ξ w : ℝ) :
    IsUniformMahlerApprox n ξ w =
      ∃ H₀ ≥ (1 : ℝ), ∀ H ≥ H₀, ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ H ∧
        0 < |_root_.Polynomial.aeval ξ P| ∧ |_root_.Polynomial.aeval ξ P| ≤ H ^ (-w) := by rfl

/-- Characterization of `IsUniformMahlerApprox`. -/
@[grind =]
theorem isUniformMahlerApprox_iff (n : ℕ) (ξ w : ℝ) :
    IsUniformMahlerApprox n ξ w ↔
      ∃ H₀ ≥ (1 : ℝ), ∀ H ≥ H₀, ∃ P : ℤ[X], P ≠ 0 ∧ P.natDegree ≤ n ∧ P.supNorm ≤ H ∧
        0 < |_root_.Polynomial.aeval ξ P| ∧ |_root_.Polynomial.aeval ξ P| ≤ H ^ (-w) := Iff.rfl

/-- Uniform Mahler approximation is antitone in the exponent `w`. -/
theorem IsUniformMahlerApprox.anti {n : ℕ} {ξ w w' : ℝ}
    (h : IsUniformMahlerApprox n ξ w) (hww' : w' ≤ w) : IsUniformMahlerApprox n ξ w' :=
  let ⟨H₀, hH₀, hH⟩ := h
  ⟨H₀, hH₀, fun H hHH₀ ↦ let ⟨P, hP0, hdeg, hsup, hpos, hle⟩ := hH H hHH₀
    ⟨P, hP0, hdeg, hsup, hpos,
      hle.trans (Real.rpow_le_rpow_of_exponent_le (hH₀.trans hHH₀) (neg_le_neg hww'))⟩⟩

/-- Uniform Mahler approximation is monotone in the degree bound `n`. -/
theorem IsUniformMahlerApprox.mono_degree {m n : ℕ} {ξ w : ℝ}
    (h : IsUniformMahlerApprox m ξ w) (hmn : m ≤ n) : IsUniformMahlerApprox n ξ w :=
  let ⟨H₀, hH₀, hH⟩ := h
  ⟨H₀, hH₀, fun H hHH₀ ↦ let ⟨P, hP0, hdeg, hsup, hpos, hle⟩ := hH H hHH₀
    ⟨P, hP0, hdeg.trans hmn, hsup, hpos, hle⟩⟩

/-- Every nonpositive exponent satisfies `IsUniformMahlerApprox n ξ w`, witnessed by `P = 1`. -/
theorem isUniformMahlerApprox_of_nonpos {n : ℕ} (ξ : ℝ) {w : ℝ} (hw : w ≤ 0) :
    IsUniformMahlerApprox n ξ w :=
  ⟨1, le_rfl, fun H hH ↦ ⟨1, one_ne_zero, by rw [natDegree_one]; exact Nat.zero_le n,
    by rw [← _root_.Polynomial.C_1, _root_.Polynomial.supNorm_C, norm_one]; exact hH,
    by rw [map_one, abs_one]; exact zero_lt_one,
    by rw [map_one, abs_one]; exact Real.one_le_rpow hH (neg_nonneg.mpr hw)⟩⟩

/-- The uniform polynomial approximation exponent $\widehat{\omega}_n(\xi)$. -/
noncomputable def uniformMahlerExponent (n : ℕ) (ξ : ℝ) : ℝ≥0∞ :=
  ⨆ (w : ℝ) (_ : IsUniformMahlerApprox n ξ w), ENNReal.ofReal w

/-- Unfolding lemma for `uniformMahlerExponent`. -/
theorem uniformMahlerExponent_def (n : ℕ) (ξ : ℝ) :
    uniformMahlerExponent n ξ =
      ⨆ (w : ℝ) (_ : IsUniformMahlerApprox n ξ w), ENNReal.ofReal w := by rfl

/-- Any uniform approximation exponent `w` gives a lower bound on `uniformMahlerExponent n ξ`. -/
theorem le_uniformMahlerExponent_of_isUniformMahlerApprox {n : ℕ} {ξ w : ℝ}
    (h : IsUniformMahlerApprox n ξ w) : ENNReal.ofReal w ≤ uniformMahlerExponent n ξ :=
  le_iSup₂_of_le w h le_rfl

/-- Characterization of upper bounds on `uniformMahlerExponent n ξ`. -/
theorem uniformMahlerExponent_le_iff {n : ℕ} {ξ : ℝ} {a : ℝ≥0∞} :
    uniformMahlerExponent n ξ ≤ a ↔
      ∀ w : ℝ, IsUniformMahlerApprox n ξ w → ENNReal.ofReal w ≤ a := by
  simp [uniformMahlerExponent]

/-- Every real exponent strictly below `uniformMahlerExponent n ξ` satisfies
`IsUniformMahlerApprox n ξ w`. -/
theorem isUniformMahlerApprox_of_lt_uniformMahlerExponent {n : ℕ} {ξ w : ℝ}
    (h : ENNReal.ofReal w < uniformMahlerExponent n ξ) : IsUniformMahlerApprox n ξ w := by
  rcases le_or_gt w 0 with hw | _
  · exact isUniformMahlerApprox_of_nonpos ξ hw
  · rw [uniformMahlerExponent, lt_iSup_iff] at h
    obtain ⟨w', hw'⟩ := h; rw [lt_iSup_iff] at hw'; obtain ⟨happrox, hlt⟩ := hw'
    exact happrox.anti (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1.le

/-- The uniform polynomial approximation exponent is monotone in the degree `n`. -/
theorem uniformMahlerExponent_mono (ξ : ℝ) : Monotone (uniformMahlerExponent · ξ) :=
  fun _ _ hmn ↦ uniformMahlerExponent_le_iff.mpr fun _ hw ↦
    le_uniformMahlerExponent_of_isUniformMahlerApprox (hw.mono_degree hmn)

/-! ### Comparison with Mahler's exponent and Dirichlet's inequality -/

private lemma aeval_ne_zero_of_not_isAlgebraic_le {n : ℕ} {ξ : ℝ}
    (hξ : ¬(IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n)) {P : ℤ[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ n) : _root_.Polynomial.aeval ξ P ≠ 0 := fun h0 ↦ by
  have hQ0 : P.map (Int.castRingHom ℚ) ≠ 0 :=
    (_root_.Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP
  have hQa : _root_.Polynomial.aeval ξ (P.map (Int.castRingHom ℚ)) = 0 := by
    rwa [← algebraMap_int_eq, aeval_map_algebraMap]
  exact hξ ⟨⟨P.map (Int.castRingHom ℚ), hQ0, hQa⟩,
    (natDegree_le_of_dvd (minpoly.dvd ℚ ξ hQa) hQ0).trans (natDegree_map_le.trans hdeg)⟩

private lemma exists_pos_lt_of_finite_pos {S : Set ℝ} (hS : S.Finite) (hpos : ∀ y ∈ S, 0 < y) :
    ∃ δ > (0 : ℝ), ∀ y ∈ S, δ < y := by
  classical
  obtain ⟨δ, h0, hδ⟩ := Order.exists_between_finsets {0} hS.toFinset (by
    simp only [Finset.mem_singleton, forall_eq]; exact fun y hy ↦ hpos y (hS.mem_toFinset.mp hy))
  exact ⟨δ, h0 0 (Finset.mem_singleton_self 0), fun y hy ↦ hδ y (hS.mem_toFinset.mpr hy)⟩

/-- **Uniform versus ordinary Mahler exponent.** For every `n` and `ξ`,
$\widehat{\omega}_n(\xi) \le \omega_n(\xi)$. -/
theorem uniformMahlerExponent_le_mahlerExponent (n : ℕ) (ξ : ℝ) :
    uniformMahlerExponent n ξ ≤ mahlerExponent n ξ := by
  refine uniformMahlerExponent_le_iff.mpr fun w hw ↦ ?_
  rcases le_or_gt w 0 with hw0 | hw0
  · simp [ENNReal.ofReal_of_nonpos hw0]
  rw [mahlerExponent_def]; refine le_linearFormExponent_of_infinite fun hfin ↦ ?_
  set θ : Fin n → ℝ := fun j ↦ ξ ^ (j.val + 1)
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_lt_of_finite_pos
    (hfin.image fun x ↦ |(x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * θ j|)
    (by rintro _ ⟨x, hx, rfl⟩; exact (mem_linearFormApproximations.mp hx).1)
  obtain ⟨H₀, -, hH⟩ := hw
  obtain ⟨P, -, hdeg, hsup, hpos, hle⟩ := hH (max H₀ ((δ / 2) ^ (-w⁻¹))) (le_max_left _ _)
  set x := coeffVec n P
  have hLx : (x.1 : ℝ) + ∑ j, (x.2 j : ℝ) * θ j = _root_.Polynomial.aeval ξ P :=
    coeffVec_linearForm hdeg ξ
  have hxS : x ∈ linearFormApproximations θ w := by
    rw [mem_linearFormApproximations, hLx]
    exact ⟨hpos, hle.trans (Real.rpow_le_rpow_of_nonpos
      (norm_pos_iff.mpr fun h0 ↦ hpos.ne' (by simp [← hLx, h0]))
      ((norm_coeffVec_le n P).trans hsup) (neg_nonpos.mpr hw0.le))⟩
  have hlt : max H₀ ((δ / 2) ^ (-w⁻¹)) ^ (-w) < δ :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_right _ _)
      (neg_nonpos.mpr hw0.le)).trans_lt (by rw [← Real.rpow_mul (by positivity), neg_mul_neg,
        inv_mul_cancel₀ hw0.ne', Real.rpow_one]; exact half_lt_self hδpos)
  exact (hle.trans_lt hlt).not_ge (hδ _ ⟨x, hxS, congrArg abs hLx⟩).le

/-- Constant integer polynomials give uniform Mahler exponent `0` in degree zero. -/
@[simp] theorem uniformMahlerExponent_zero (ξ : ℝ) : uniformMahlerExponent 0 ξ = 0 :=
  le_antisymm ((uniformMahlerExponent_le_mahlerExponent 0 ξ).trans_eq (mahlerExponent_zero ξ))
    bot_le

/-- Rational numbers have uniform Mahler exponent `0` in every degree. -/
@[simp] theorem uniformMahlerExponent_ratCast (n : ℕ) (q : ℚ) : uniformMahlerExponent n q = 0 :=
  le_antisymm ((uniformMahlerExponent_le_mahlerExponent n q).trans_eq (mahlerExponent_ratCast n q))
    bot_le

private lemma le_rpow_of_rpow_inv_le {a x r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (h : a ^ r⁻¹ ≤ x) :
    a ≤ x ^ r :=
  (by rw [← Real.rpow_mul ha, inv_mul_cancel₀ hr.ne', Real.rpow_one] : a = (a ^ r⁻¹) ^ r).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg ha _) h hr.le)

/-- **Dirichlet's lower bound for the uniform Mahler exponent.** If `ξ` is not algebraic of
degree at most `n`, then $n \le \widehat{\omega}_n(\xi)$. -/
theorem natCast_le_uniformMahlerExponent {n : ℕ} {ξ : ℝ}
    (hξ : ¬(IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n)) :
    (n : ℝ≥0∞) ≤ uniformMahlerExponent n ξ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
  have hrlt : (r : ℝ) < n := by exact_mod_cast hr
  rw [← ENNReal.ofReal_coe_nnreal]; refine le_uniformMahlerExponent_of_isUniformMahlerApprox ?_
  set w : ℝ := (r : ℝ); set C : ℝ := 1 + ∑ j : Fin n, |ξ ^ (j.val + 1)|
  have hC1 : 1 ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  set H₀ : ℝ := max (2 * C) ((C ^ (n : ℝ)) ^ ((n : ℝ) - w)⁻¹)
  have hH₀1 : 1 ≤ H₀ := le_trans (by linarith) (le_max_left _ _)
  refine ⟨H₀, hH₀1, fun H hHH₀ ↦ ?_⟩
  set Q : ℝ := H / C
  have hQ1 : 1 < Q := one_lt_two.trans_le ((le_div_iff₀ hCpos).mpr ((le_max_left _ _).trans hHH₀))
  have hHpos : 0 < H := zero_lt_one.trans_le (hH₀1.trans hHH₀)
  obtain ⟨y, x, hy0, hyQ, hAx⟩ :=
    (Matrix.of fun (_ : Unit) (j : Fin n) ↦ ξ ^ (j.val + 1)).dirichlet_linearForms hQ1
  set v : ℤ × (Fin n → ℤ) := (-x (), y); set P : ℤ[X] := linearFormPoly v
  have hP0 : P ≠ 0 := fun h0 ↦ hy0 <| funext fun j ↦ by
    have hv := congrFun (congrArg Prod.snd (coeffVec_linearFormPoly v)) j
    rw [show linearFormPoly v = 0 from h0, coeffVec_snd] at hv; simpa [v] using hv.symm
  have hdeg : P.natDegree ≤ n := natDegree_linearFormPoly_le v
  have hval : |_root_.Polynomial.aeval ξ P| ≤ Q ^ (-(n : ℝ)) := by
    have hAx0 := hAx ()
    simp only [Matrix.of_apply, Fintype.card_fin, Fintype.card_unit, Nat.cast_one, div_one] at hAx0
    rwa [aeval_linearFormPoly v ξ, show (v.1 : ℝ) + ∑ j : Fin n, (v.2 j : ℝ) * ξ ^ (j.val + 1) =
      ∑ j : Fin n, ξ ^ (j.val + 1) * (y j : ℝ) - (x () : ℝ) by
        simp only [v, Int.cast_neg]; rw [add_comm, sub_eq_add_neg]
        exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
  have hv_norm : ‖v‖ ≤ C * Q := by
    refine (norm_le_max_of_abs_add_sum_mul_le ((aeval_linearFormPoly v ξ ▸ hval).trans
      (Real.rpow_le_one_of_one_le_of_nonpos hQ1.le (neg_nonpos.mpr (Nat.cast_nonneg n))))
      ((pi_norm_le_iff_of_nonneg (by linarith)).mpr fun j ↦
        by simpa [v, Int.norm_eq_abs] using hyQ j)).trans
      (max_le ?_ (le_mul_of_one_le_left (by linarith) hC1))
    have : 0 ≤ ∑ j : Fin n, |ξ ^ (j.val + 1)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    nlinarith
  have hbound : Q ^ (-(n : ℝ)) ≤ H ^ (-w) := by
    have hCn := le_rpow_of_rpow_inv_le (by positivity) (sub_pos.mpr hrlt)
      ((le_max_right _ _).trans hHH₀)
    calc Q ^ (-(n : ℝ)) = C ^ (n : ℝ) * H ^ (-(n : ℝ)) := by
            rw [Real.div_rpow hHpos.le hCpos.le, Real.rpow_neg hCpos.le, div_inv_eq_mul, mul_comm]
      _ ≤ H ^ ((n : ℝ) - w) * H ^ (-(n : ℝ)) := by gcongr
      _ = H ^ (-w) := by rw [← Real.rpow_add hHpos]; ring_nf
  exact ⟨P, hP0, hdeg,
    (supNorm_linearFormPoly v).le.trans (hv_norm.trans_eq (mul_div_cancel₀ H hCpos.ne')),
    abs_pos.mpr (aeval_ne_zero_of_not_isAlgebraic_le hξ hP0 hdeg), hval.trans hbound⟩

end PaperLib.DiophantineApproximation

namespace PaperLib.Transcendental

/-- **Dirichlet's lower bound for transcendental numbers.** Every transcendental real number `ξ`
satisfies $n \le \widehat{\omega}_n(\xi)$ for all $n \in \mathbb{N}$. -/
theorem natCast_le_uniformMahlerExponent {n : ℕ} {ξ : ℝ}
    (hξ : Transcendental ℚ ξ) :
    (n : ℝ≥0∞) ≤ PaperLib.DiophantineApproximation.uniformMahlerExponent n ξ :=
  PaperLib.DiophantineApproximation.natCast_le_uniformMahlerExponent fun h ↦ hξ h.1

end PaperLib.Transcendental

namespace PaperLib.DiophantineApproximation

open TauCeti

/-- **Finite-exponent lower bound on polynomial values.** If $\omega_n(\xi) < u$, then for all
integer polynomials $P$ of degree at most $n$ with sufficiently large height and $P(\xi) \ne 0$,
we have $|P(\xi)| \ge \|P\|^{-u}$. -/
theorem exists_supNorm_rpow_neg_le_abs_aeval_of_mahlerExponent_lt {n : ℕ} {ξ u : ℝ}
    (hu : mahlerExponent n ξ < ENNReal.ofReal u) :
    ∃ N₀ ≥ (1 : ℝ), ∀ P : ℤ[X], P.natDegree ≤ n → N₀ ≤ P.supNorm →
      _root_.Polynomial.aeval ξ P ≠ 0 → P.supNorm ^ (-u) ≤ |_root_.Polynomial.aeval ξ P| := by
  have hfin : (linearFormApproximations (fun j : Fin n ↦ ξ ^ (j.val + 1)) u).Finite := by
    by_contra hinf
    exact hu.not_ge (mahlerExponent_def n ξ ▸ le_linearFormExponent_of_infinite hinf)
  obtain ⟨B, hB⟩ := (hfin.image (fun x : ℤ × (Fin n → ℤ) ↦ ‖x‖)).bddAbove
  refine ⟨max 1 (B + 1), le_max_left _ _, fun P hdeg hsup hne ↦ ?_⟩
  by_contra! hlt
  have hx := norm_coeffVec_eq_supNorm hdeg
  have hleB : ‖coeffVec n P‖ ≤ B := hB ⟨coeffVec n P, by
    rw [mem_linearFormApproximations, coeffVec_linearForm hdeg ξ, hx]
    exact ⟨abs_pos.mpr hne, hlt.le⟩, rfl⟩
  linarith [le_max_right (1 : ℝ) (B + 1), hx]

/-! ### Non-vacuity and sharpness witnesses on `ℝ` -/

private lemma natDegree_minpoly_sqrt_two : (minpoly ℚ (Real.sqrt 2)).natDegree = 2 := by
  have hm : (X ^ 2 - C (2 : ℚ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have he : _root_.Polynomial.aeval (Real.sqrt 2) (X ^ 2 - C (2 : ℚ)) = 0 := by
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hint : IsIntegral ℚ (Real.sqrt 2) := ⟨_, hm, he⟩
  have hle : (minpoly ℚ (Real.sqrt 2)).natDegree ≤ 2 := (natDegree_X_pow_sub_C (n := 2) (2 : ℚ)) ▸
    natDegree_le_of_dvd (minpoly.dvd ℚ _ he) hm.ne_zero
  have hpos := minpoly.natDegree_pos hint
  have hne1 : (minpoly ℚ (Real.sqrt 2)).natDegree ≠ 1 := fun h1 ↦ by
    have hlc : (minpoly ℚ (Real.sqrt 2)).coeff 1 = 1 := by
      have h := (minpoly.monic hint).leadingCoeff; rwa [leadingCoeff, h1] at h
    have hr := minpoly.aeval ℚ (Real.sqrt 2)
    rw [show minpoly ℚ (Real.sqrt 2) = X + C ((minpoly ℚ (Real.sqrt 2)).coeff 0) by
      simpa [hlc] using eq_X_add_C_of_natDegree_le_one h1.le, map_add, aeval_X, aeval_C,
      eq_ratCast] at hr
    exact irrational_sqrt_two ⟨-((minpoly ℚ (Real.sqrt 2)).coeff 0), by push_cast; linarith⟩
  omega

/-- Concrete vanishing witness on `ℝ`: $\widehat{\omega}_1(0) = 0$. -/
theorem uniformMahlerExponent_one_zero : uniformMahlerExponent 1 0 = 0 := by
  simpa using uniformMahlerExponent_ratCast 1 0

/-- Concrete positive witness on `ℝ`: $\widehat{\omega}_1(\sqrt{2}) = 1$. -/
theorem uniformMahlerExponent_one_sqrt_two : uniformMahlerExponent 1 (Real.sqrt 2) = 1 := by
  have hdeg := natDegree_minpoly_sqrt_two
  refine le_antisymm ((uniformMahlerExponent_le_mahlerExponent 1 _).trans_eq (by
    simpa using mahlerExponent_eq_of_natDegree_minpoly_eq (n := 1) hdeg)) ?_
  simpa using natCast_le_uniformMahlerExponent (n := 1) (ξ := Real.sqrt 2) fun h ↦ by omega

/-- Positive witness for `IsUniformMahlerApprox` on `ℝ`. -/
theorem isUniformMahlerApprox_one_sqrt_two : IsUniformMahlerApprox 1 (Real.sqrt 2) (1 / 2) :=
  isUniformMahlerApprox_of_lt_uniformMahlerExponent <| by
    rw [uniformMahlerExponent_one_sqrt_two, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)

/-- Negative witness for `IsUniformMahlerApprox` on `ℝ`. -/
theorem not_isUniformMahlerApprox_one_zero : ¬IsUniformMahlerApprox 1 0 1 := fun h ↦ by
  have hle := le_uniformMahlerExponent_of_isUniformMahlerApprox h
  rw [uniformMahlerExponent_one_zero, ENNReal.ofReal_one] at hle
  exact one_ne_zero (le_antisymm hle bot_le)

/-! ### Closest-root derivative bound for integer polynomials -/

/-- **Closest-root bound for integer polynomials.** Every $S \in \mathbb{Z}[X]$ of degree at
least $1$ has a complex root $\alpha$ that is algebraic of degree at most $\deg S$, satisfies
$H(\alpha) \le 2^{\deg S} \|S\|$, and satisfies
$|\xi - \alpha| \cdot |S'(\xi)| \le (\deg S) \cdot |S(\xi)|$ for any real $\xi$. -/
theorem exists_root_norm_sub_mul_abs_aeval_derivative_le {S : ℤ[X]} (hS : 1 ≤ S.natDegree)
    (ξ : ℝ) :
    ∃ α : ℂ, _root_.Polynomial.aeval α S = 0 ∧ IsAlgebraic ℚ α ∧
      (minpoly ℚ α).natDegree ≤ S.natDegree ∧
      naiveHeight α ≤ (2 : ℝ) ^ S.natDegree * S.supNorm ∧
      ‖(ξ : ℂ) - α‖ * |_root_.Polynomial.aeval ξ S.derivative| ≤
        S.natDegree * |_root_.Polynomial.aeval ξ S| := by
  have hS0 : S ≠ 0 := fun h ↦ by simp [h] at hS
  have hdegSC : (S.map (Int.castRingHom ℂ)).natDegree = S.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) S
  obtain ⟨α, hα, hmin⟩ :=
    PaperLib.Polynomial.exists_root_min_norm_sub (hdegSC.symm ▸ hS) (ξ : ℂ)
  have hroot : _root_.Polynomial.aeval α S = 0 := by
    have hr :=
      (mem_roots ((_root_.Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hS0)).mp hα
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at hr
  have halg : IsAlgebraic ℚ α :=
    ⟨S.map (Int.castRingHom ℚ),
      (_root_.Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hS0,
      by rwa [← algebraMap_int_eq, aeval_map_algebraMap]⟩
  have hdvd : primitiveMinpoly α ∣ S := (primitiveMinpoly_dvd_iff halg).mpr hroot
  have hderiv := PaperLib.Polynomial.norm_sub_mul_norm_eval_derivative_le
    (hdegSC.symm ▸ hS) (ξ : ℂ) hα hmin
  rw [hdegSC, derivative_map, PaperLib.Polynomial.norm_eval_map_complex,
    PaperLib.Polynomial.norm_eval_map_complex] at hderiv
  exact ⟨α, hroot, halg, natDegree_primitiveMinpoly α ▸ natDegree_le_of_dvd hdvd hS0,
    naiveHeight_def α ▸ PaperLib.Polynomial.supNorm_le_two_pow_mul_supNorm_of_dvd hS0 hdvd,
    hderiv⟩

/-! ### Wirsing's irreducible-polynomial lemma -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i)
    (r : ℝ) : (∏ i ∈ s, g i) ^ r = ∏ i ∈ s, (g i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Real.mul_rpow (hg a (Finset.mem_insert_self a s))
      (Finset.prod_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi), Finset.prod_insert ha]

private lemma exists_le_of_prod_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a b : ι → ℝ}
    (hb : ∀ i ∈ s, 0 < b i) (hle : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i) : ∃ i ∈ s, a i ≤ b i := by
  classical
  by_contra! hall; obtain ⟨j, hj⟩ := hs
  have hr : ∏ i ∈ s.erase j, b i ≤ ∏ i ∈ s.erase j, a i := Finset.prod_le_prod₀
    (fun i hi ↦ (hb i (Finset.mem_of_mem_erase hi)).le)
    fun i hi ↦ (hall i (Finset.mem_of_mem_erase hi)).le
  refine (lt_of_lt_of_le ?_ hle).false
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (hall j hj) hr (hb j hj).le
    ((Finset.prod_pos fun i hi ↦ hb i (Finset.mem_of_mem_erase hi)).trans_le hr)

private lemma exists_primitive_supNorm_approx {n : ℕ} {ξ w' : ℝ}
    (hξ : ¬(IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n)) (hw'pos : 0 < w')
    (hinf : (linearFormApproximations (fun j : Fin n ↦ ξ ^ (j.val + 1)) w').Infinite)
    (Hmin : ℝ) :
    ∃ Q₀ : ℤ[X], Q₀.IsPrimitive ∧ Q₀.natDegree ≤ n ∧ Hmin < Q₀.supNorm ∧
      |_root_.Polynomial.aeval ξ Q₀| ≤ Q₀.supNorm ^ (-w') := by
  obtain ⟨δ, hδpos, hδ⟩ := _root_.Polynomial.exists_pos_lt_supNorm_of_norm_aeval_lt ξ n Hmin
  obtain ⟨x, hxS, hxnorm⟩ :
      ∃ x ∈ linearFormApproximations (fun j : Fin n ↦ ξ ^ (j.val + 1)) w', δ ^ (-w'⁻¹) < ‖x‖ := by
    by_contra! h
    exact hinf ((isCompact_closedBall (0 : ℤ × (Fin n → ℤ)) (δ ^ (-w'⁻¹))).finite_of_discrete.subset
      fun x hx ↦ mem_closedBall_zero_iff.mpr (h x hx))
  rw [mem_linearFormApproximations] at hxS
  set Q := linearFormPoly x; set Q₀ := Q.primPart
  have hQdeg := natDegree_linearFormPoly_le x; have hL := aeval_linearFormPoly x ξ
  have hcont1 : (1 : ℝ) ≤ |(Q.content : ℝ)| := by
    exact_mod_cast Int.one_le_abs (content_eq_zero_iff.not.mpr fun h ↦ by
      have : 0 < |_root_.Polynomial.aeval ξ Q| := hL.symm ▸ hxS.1; simp [h] at this)
  have hQeq : Q = Q₀ * C Q.content := mul_comm _ Q₀ ▸ Q.eq_C_content_mul_primPart
  have hQ₀val_le : |_root_.Polynomial.aeval ξ Q₀| ≤ |_root_.Polynomial.aeval ξ Q| := by
    conv_rhs => rw [hQeq, map_mul, aeval_C, eq_intCast, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) hcont1
  have hQ₀sup_le : Q₀.supNorm ≤ Q.supNorm := by
    conv_rhs => rw [hQeq, supNorm_mul_C, Int.norm_eq_abs]
    exact le_mul_of_one_le_right Q₀.supNorm_nonneg hcont1
  have hQ₀deg : Q₀.natDegree ≤ n := (natDegree_primPart (p := Q)).symm ▸ hQdeg
  have hQ₀prim : Q₀.IsPrimitive := isPrimitive_primPart Q
  have hQle : |_root_.Polynomial.aeval ξ Q| ≤ Q.supNorm ^ (-w') := by
    rw [show Q.supNorm = ‖x‖ by simp [Q], hL]
    exact hxS.2
  have hQval : |_root_.Polynomial.aeval ξ Q| < δ := hL ▸ hxS.2.trans_lt
    ((Real.rpow_lt_rpow_of_neg (by positivity) hxnorm (by linarith)).trans_eq
      (by rw [← Real.rpow_mul hδpos.le, neg_mul_neg, inv_mul_cancel₀ hw'pos.ne', Real.rpow_one]))
  exact ⟨Q₀, hQ₀prim, hQ₀deg, hδ Q₀ hQ₀deg
    (aeval_ne_zero_of_not_isAlgebraic_le hξ hQ₀prim.ne_zero hQ₀deg)
    (by simpa [Real.norm_eq_abs] using hQ₀val_le.trans_lt hQval),
    hQ₀val_le.trans (hQle.trans (Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans_le (PaperLib.Polynomial.one_le_supNorm_of_ne_zero hQ₀prim.ne_zero))
      hQ₀sup_le (neg_nonpos.mpr hw'pos.le)))⟩

private lemma exists_irreducible_supNorm_approx {n : ℕ} {ξ : ℝ}
    (hξ : ¬(IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n))
    {w : ℝ} (hw : ENNReal.ofReal w < mahlerExponent n ξ) {B₁ : ℝ} (hB₁ : 2 ≤ B₁) :
    ∃ P : ℤ[X], Irreducible P ∧ 0 < P.leadingCoeff ∧ P.natDegree ≤ n ∧
      B₁ ≤ P.supNorm ∧ |_root_.Polynomial.aeval ξ P| ≤ P.supNorm ^ (-w) := by
  classical
  have hmw : ENNReal.ofReal (max w 0) < mahlerExponent n ξ := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero]; simpa using hw
  rw [mahlerExponent_def, linearFormExponent_def, lt_iSup_iff] at hmw
  obtain ⟨w', hw'⟩ := hmw; rw [lt_iSup_iff] at hw'; obtain ⟨hinf, hlt⟩ := hw'
  obtain ⟨hmaxlt, hw'pos⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp hlt
  set w₀ : ℝ := max w 0; set ℱ : Set ℤ[X] := {P | P.natDegree ≤ n ∧ P.supNorm ≤ B₁ ∧ P ≠ 0}
  obtain ⟨m₀, hm₀pos, hm₀⟩ := exists_pos_lt_of_finite_pos
    (((_root_.Polynomial.finite_setOf_natDegree_le_supNorm_le n B₁).subset (t := ℱ)
      fun _ h ↦ ⟨h.1, h.2.1⟩).image fun P ↦ |_root_.Polynomial.aeval ξ P|)
    (by rintro _ ⟨P, ⟨h1, -, h3⟩, rfl⟩
        exact abs_pos.mpr (aeval_ne_zero_of_not_isAlgebraic_le hξ h3 h1))
  set m := min 1 m₀; have hmpos : 0 < m := lt_min zero_lt_one hm₀pos
  set Cval := (m ^ n)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * w'); set Pmin := max 2 (Cval ^ (w' - w₀)⁻¹)
  obtain ⟨Q₀, hQ₀prim, hQ₀deg, hQ₀gt, hQ₀approx⟩ :=
    exists_primitive_supNorm_approx hξ hw'pos hinf ((2 * B₁) ^ n * Pmin)
  obtain ⟨u, L, hL, hQ₀fac⟩ :=
    PaperLib.Polynomial.exists_list_irreducible_of_isPrimitive hQ₀prim
  let f : Fin L.length → ℤ[X] := fun i ↦ L[i]
  have hf := fun i ↦ hL (f i) (List.getElem_mem i.isLt)
  have hf1 : ∀ i, (1 : ℝ) ≤ (f i).supNorm := fun i ↦
    PaperLib.Polynomial.one_le_supNorm_of_ne_zero (hf i).1.ne_zero
  have hprod_eq : ∏ i : Fin L.length, f i = L.prod := by simp [f]
  have hdeg_prod : (∏ i : Fin L.length, f i).natDegree = Q₀.natDegree := by
    rw [hQ₀fac, natDegree_C_mul (by exact_mod_cast u.ne_zero), hprod_eq]
  have hlen : L.length ≤ n := by
    calc L.length = ∑ _i : Fin L.length, 1 := by simp
      _ ≤ ∑ i : Fin L.length, (f i).natDegree := Finset.sum_le_sum fun i _ ↦ (hf i).2.2
      _ = (∏ i : Fin L.length, f i).natDegree :=
          (_root_.Polynomial.natDegree_prod _ _ fun i _ ↦ (hf i).1.ne_zero).symm
      _ ≤ n := hdeg_prod ▸ hQ₀deg
  have hQ₀sup_eq : Q₀.supNorm = (∏ i : Fin L.length, f i).supNorm := by
    have hu : ‖(u : ℤ)‖ = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
    rw [hQ₀fac, mul_comm, supNorm_mul_C, hu, mul_one, hprod_eq]
  set Sbig := Finset.univ.filter fun i : Fin L.length ↦ B₁ ≤ (f i).supNorm
  set Ssmall := Finset.univ.filter fun i : Fin L.length ↦ ¬B₁ ≤ (f i).supNorm
  have hdisj : Disjoint Sbig Ssmall := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : Sbig ∪ Ssmall = Finset.univ := Finset.filter_union_filter_not_eq _ _
  set prodH : ℝ := ∏ i ∈ Sbig, (f i).supNorm
  have hprodH_pos : 0 < prodH := Finset.prod_pos fun i _ ↦ zero_lt_one.trans_le (hf1 i)
  have hsplit_sup : ∏ i, (f i).supNorm = prodH * ∏ i ∈ Ssmall, (f i).supNorm := by
    rw [← hunion, Finset.prod_union hdisj]
  have hPmin_le : Pmin ≤ prodH := by
    have hsmall_le : ∏ i ∈ Ssmall, (f i).supNorm ≤ B₁ ^ n :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ B₁) (fun i _ ↦ (f i).supNorm_nonneg) fun i hi ↦
        le_of_not_ge (Finset.mem_filter.mp hi).2).trans (by
          rw [Finset.prod_const]
          exact pow_le_pow_right₀ (by linarith) ((Finset.card_le_univ Ssmall).trans (by simpa)))
    have hQ₀_upper : Q₀.supNorm ≤ (2 * B₁) ^ n * prodH := calc
      Q₀.supNorm ≤ 2 ^ (∏ i, f i).natDegree * ∏ i, (f i).supNorm :=
          hQ₀sup_eq ▸ _root_.Polynomial.supNorm_prod_le_two_pow_mul_prod_supNorm Finset.univ f
      _ ≤ 2 ^ n * (prodH * B₁ ^ n) := by
          rw [hsplit_sup, hdeg_prod]
          exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hQ₀deg)
            (mul_le_mul_of_nonneg_left hsmall_le hprodH_pos.le)
            (mul_nonneg hprodH_pos.le (Finset.prod_nonneg fun _ _ ↦ supNorm_nonneg _))
            (by positivity)
      _ = (2 * B₁) ^ n * prodH := by rw [mul_pow]; ring
    have : 0 < (2 * B₁) ^ n := by positivity
    nlinarith
  have hSbig_ne : Sbig.Nonempty := by
    by_contra h0; have : prodH = 1 := by simp [prodH, Finset.not_nonempty_iff_eq_empty.mp h0]
    linarith [le_max_left (2 : ℝ) (Cval ^ (w' - w₀)⁻¹)]
  have hprodH_le : prodH ≤ 2 ^ n * Q₀.supNorm := by
    let fC : Fin L.length → ℂ[X] := fun i ↦ (f i).map (Int.castRingHom ℂ)
    calc prodH ≤ prodH * ∏ i ∈ Ssmall, (f i).supNorm := le_mul_of_one_le_right hprodH_pos.le
          (by simpa using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hf1 i)
      _ = ∏ i, (fC i).supNorm := by
          rw [← hsplit_sup]
          exact Finset.prod_congr rfl fun i _ ↦
            (PaperLib.Polynomial.supNorm_map_intCast_complex _).symm
      _ ≤ 2 ^ (∏ i, fC i).natDegree * (∏ i, fC i).supNorm :=
          _root_.Polynomial.prod_supNorm_le_two_pow_mul_supNorm_prod Finset.univ fC
      _ ≤ 2 ^ n * Q₀.supNorm := by
          rw [show ∏ i, fC i = (∏ i, f i).map (Int.castRingHom ℂ) by
              simp [fC, _root_.Polynomial.map_prod],
            natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg_prod,
            PaperLib.Polynomial.supNorm_map_intCast_complex, ← hQ₀sup_eq]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hQ₀deg)
            Q₀.supNorm_nonneg
  have hdeg_f : ∀ i : Fin L.length, (f i).natDegree ≤ n := fun i ↦
    (natDegree_le_of_dvd (hQ₀fac.symm ▸ hprod_eq ▸ dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem f (Finset.mem_univ i)) _) hQ₀prim.ne_zero).trans hQ₀deg
  have hsmall_val : m ^ n ≤ ∏ i ∈ Ssmall, |_root_.Polynomial.aeval ξ (f i)| :=
    (pow_le_pow_of_le_one hmpos.le (min_le_left 1 m₀)
      ((Finset.card_le_univ Ssmall).trans (by simpa))).trans (by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ ↦ hmpos.le) fun i hi ↦ (min_le_right 1 m₀).trans
          (hm₀ _ ⟨f i, ⟨hdeg_f i, (not_le.mp (Finset.mem_filter.mp hi).2).le,
            (hf i).1.ne_zero⟩, rfl⟩).le)
  have hbig_prod :
      ∏ i ∈ Sbig, |_root_.Polynomial.aeval ξ (f i)| ≤ ∏ i ∈ Sbig, (f i).supNorm ^ (-w₀) := by
    have hsplit_val : |_root_.Polynomial.aeval ξ Q₀| =
        (∏ i ∈ Sbig, |_root_.Polynomial.aeval ξ (f i)|) *
          ∏ i ∈ Ssmall, |_root_.Polynomial.aeval ξ (f i)| := by
      have huR : |(algebraMap ℤ ℝ (u : ℤ))| = 1 := by
        rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
      rw [hQ₀fac, map_mul, aeval_C, abs_mul, huR, one_mul, ← hprod_eq, map_prod, Finset.abs_prod,
        ← hunion, Finset.prod_union hdisj]
    have hCP := le_rpow_of_rpow_inv_le (by positivity) (sub_pos.mpr hmaxlt)
      ((le_max_right _ _).trans hPmin_le)
    have hQ₀_rpow : Q₀.supNorm ^ (-w') ≤ (2 : ℝ) ^ ((n : ℝ) * w') * prodH ^ (-w') :=
      (Real.rpow_le_rpow_of_nonpos (div_pos hprodH_pos (by positivity))
        ((div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by linarith))
        (neg_nonpos.mpr hw'pos.le)).trans_eq (by
          rw [Real.div_rpow hprodH_pos.le (by positivity), ← Real.rpow_natCast (2 : ℝ) n,
            ← Real.rpow_mul (by positivity), mul_neg,
            Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm])
    calc ∏ i ∈ Sbig, |_root_.Polynomial.aeval ξ (f i)|
        = |_root_.Polynomial.aeval ξ Q₀| / ∏ i ∈ Ssmall, |_root_.Polynomial.aeval ξ (f i)| := by
            rw [hsplit_val, mul_div_cancel_right₀ _ ((pow_pos hmpos n).trans_le hsmall_val).ne']
      _ ≤ Q₀.supNorm ^ (-w') / m ^ n := div_le_div₀ (Real.rpow_nonneg Q₀.supNorm_nonneg _)
            hQ₀approx (pow_pos hmpos n) hsmall_val
      _ ≤ ((2 : ℝ) ^ ((n : ℝ) * w') * prodH ^ (-w')) / m ^ n := by gcongr
      _ = Cval * prodH ^ (-w') := by simp [Cval, div_eq_inv_mul]; ring
      _ ≤ prodH ^ (w' - w₀) * prodH ^ (-w') := by gcongr
      _ = prodH ^ (-w₀) := by rw [← Real.rpow_add hprodH_pos]; ring_nf
      _ = ∏ i ∈ Sbig, (f i).supNorm ^ (-w₀) :=
            finset_prod_rpow Sbig (fun i _ ↦ (f i).supNorm_nonneg) _
  obtain ⟨i, hi, hfi⟩ := exists_le_of_prod_le hSbig_ne
    (fun i _ ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le (hf1 i)) _) hbig_prod
  exact ⟨f i, (hf i).1, (hf i).2.1, hdeg_f i, (Finset.mem_filter.mp hi).2,
    hfi.trans (Real.rpow_le_rpow_of_exponent_le (hf1 i) (neg_le_neg (le_max_left w 0)))⟩

/-- **Wirsing's irreducible-polynomial lemma.** If `ξ` is not algebraic of degree at most `n`
and `ENNReal.ofReal w < mahlerExponent n ξ`, then for every height threshold `B` there are
infinitely many irreducible integer polynomials `P` with positive leading coefficient, degree at
most `n`, height at least `B`, and $|P(\xi)| \le \|P\|^{-w}$. -/
theorem infinite_irreducible_supNorm_approx {n : ℕ} {ξ : ℝ}
    (hξ : ¬(IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n))
    {w : ℝ} (hw : ENNReal.ofReal w < mahlerExponent n ξ) (B : ℝ) :
    {P : ℤ[X] | Irreducible P ∧ 0 < P.leadingCoeff ∧ P.natDegree ≤ n ∧
      B ≤ P.supNorm ∧ |_root_.Polynomial.aeval ξ P| ≤ P.supNorm ^ (-w)}.Infinite := fun hfin ↦ by
  obtain ⟨M, hM⟩ := (hfin.image _root_.Polynomial.supNorm).bddAbove
  obtain ⟨P, hirr, hlc, hdeg, hsup, hval⟩ :=
    exists_irreducible_supNorm_approx hξ hw (le_max_left (2 : ℝ) (max B (M + 1)))
  have := hM ⟨P, ⟨hirr, hlc, hdeg, ((le_max_left B (M + 1)).trans (le_max_right 2 _)).trans hsup,
    hval⟩, rfl⟩
  linarith [((le_max_right B (M + 1)).trans (le_max_right 2 _)).trans hsup]

/-! ### Bugeaud–Wirsing transference -/

private lemma prod_norm_sub_le_vandermonde {m : ℕ} (z : Fin m → ℂ) :
    ∏ i : Fin m, ∏ j ∈ Ioi i, ‖z i - z j‖ ≤
      (m : ℝ) ^ ((m : ℝ) / 2) * ∏ i : Fin m, max 1 ‖z i‖ ^ (m - 1) := by
  rcases eq_or_ne m 0 with rfl | _
  · simp
  let w : Fin m → ℝ := fun i ↦ max 1 ‖z i‖
  have hwpos : ∀ i, 0 < w i := fun i ↦ zero_lt_one.trans_le (le_max_left 1 ‖z i‖)
  let W : Matrix (Fin m) (Fin m) ℂ := .of fun i k ↦ ((w i : ℂ)⁻¹) ^ (m - 1) * z i ^ (k : ℕ)
  have hdet : ∏ i : Fin m, ∏ j ∈ Ioi i, ‖z i - z j‖ = (∏ i, w i ^ (m - 1)) * ‖W.det‖ := by
    have hV : Matrix.vandermonde z = .of fun i k ↦ (w i : ℂ) ^ (m - 1) * W i k := by
      ext i k; have hwc : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hwpos i).ne'
      simp [W, Matrix.vandermonde_apply, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ hwc)]
    have hnorm_v : ‖(Matrix.vandermonde z).det‖ = ∏ i : Fin m, ∏ j ∈ Ioi i, ‖z i - z j‖ := by
      rw [Matrix.det_vandermonde, norm_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ norm_sub_rev (z j) (z i)
    rw [← hnorm_v, hV, Matrix.det_mul_column, norm_mul, norm_prod]
    exact congrArg (· * ‖W.det‖) (Finset.prod_congr rfl fun i _ ↦ by
      simp [Complex.norm_real, abs_of_pos (hwpos i)])
  let v : Fin m → EuclideanSpace ℂ (Fin m) := fun i ↦ WithLp.toLp 2 (W i)
  have hWdet : ‖W.det‖ ≤ (m : ℝ) ^ ((m : ℝ) / 2) := by
    have hW_eq : (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.det v = W.det := by
      rw [Module.Basis.det_apply, ← Matrix.det_transpose]; congr 1
    calc ‖W.det‖ ≤ ∏ i : Fin m, ‖v i‖ :=
          hW_eq ▸ (EuclideanSpace.basisFun (Fin m) ℂ).norm_det_le_prod_norm v
      _ ≤ ∏ _i : Fin m, Real.sqrt m := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
          rw [EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt
            ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp))
          have hk : (k : ℕ) ≤ m - 1 := by have := k.isLt; omega
          have hle1 : ‖(v i).ofLp k‖ ≤ 1 := by
            rw [show ‖(v i).ofLp k‖ = (w i)⁻¹ ^ (m - 1) * ‖z i‖ ^ (k : ℕ) by
              simp [v, W, Complex.norm_real, abs_of_pos (hwpos i)]]
            calc (w i)⁻¹ ^ (m - 1) * ‖z i‖ ^ (k : ℕ)
                ≤ (w i)⁻¹ ^ (m - 1) * w i ^ (k : ℕ) := by gcongr; exact le_max_right 1 _
              _ ≤ (w i)⁻¹ ^ (m - 1) * w i ^ (m - 1) := by gcongr; exact le_max_left 1 _
              _ = 1 := by rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (hwpos i).ne')]
          exact (pow_le_pow_left₀ (norm_nonneg _) hle1 2).trans_eq (one_pow 2)
      _ = (m : ℝ) ^ ((m : ℝ) / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
            ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_eq_div]
  rw [hdet, mul_comm]; gcongr

private lemma prod_Ioi_succ_split {m : ℕ} (r : Fin (m + 1) → ℂ) :
    ∏ i : Fin (m + 1), ∏ j ∈ Ioi i, ‖r i - r j‖ =
      (∏ k : Fin m, ‖r 0 - r k.succ‖) *
        ∏ a : Fin m, ∏ b ∈ Ioi a, ‖r a.succ - r b.succ‖ := by
  have h0 : Ioi (0 : Fin (m + 1)) = Finset.univ.image Fin.succ := by
    ext j; simp only [mem_Ioi, mem_image, mem_univ, true_and]
    exact ⟨fun hj ↦ ⟨j.pred (ne_of_gt hj), Fin.succ_pred _ _⟩, fun ⟨k, hk⟩ ↦ hk ▸ Fin.succ_pos k⟩
  have hs : ∀ a : Fin m, Ioi a.succ = (Ioi a).image Fin.succ := fun a ↦ by
    ext j; simp only [mem_Ioi, mem_image]
    refine ⟨fun hj ↦ ⟨j.pred (ne_of_gt ((Fin.zero_le _).trans_lt hj)), ?_, Fin.succ_pred _ _⟩,
      fun ⟨b, hb, hbj⟩ ↦ hbj ▸ Fin.succ_lt_succ_iff.mpr hb⟩
    rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred]
  rw [Fin.prod_univ_succ, h0, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
  exact congrArg _ (Finset.prod_congr rfl fun a _ ↦ by
    rw [hs a, Finset.prod_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)])

private lemma exists_closest_root_uniform_of_irreducible {n : ℕ} (hn2 : 2 ≤ n) {P : ℤ[X]}
    (hirr : Irreducible P) (hlc : 0 < P.leadingCoeff) (hdeg1 : 1 ≤ P.natDegree)
    (hdeg : P.natDegree ≤ n) (ξ : ℝ) :
    ∃ α : ℂ, _root_.Polynomial.aeval α P = 0 ∧
      ‖(ξ : ℂ) - α‖ ≤
        ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n + 1) ^ (n - 2)) *
          P.supNorm ^ (n - 2) * |_root_.Polynomial.aeval ξ P| := by
  classical
  have hH1 : (1 : ℝ) ≤ P.supNorm := PaperLib.Polynomial.one_le_supNorm_of_ne_zero hirr.ne_zero
  have hn1 : 1 ≤ n := by omega
  by_cases h2 : 2 ≤ P.natDegree
  · let PC : ℂ[X] := P.map (Int.castRingHom ℂ)
    have hdegPC : PC.natDegree = P.natDegree :=
      natDegree_map_eq_of_injective (RingHom.injective_int _) P
    have hPC0 : PC ≠ 0 :=
      (_root_.Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hirr.ne_zero
    obtain ⟨r₀, hr₀⟩ : ∃ r : Fin PC.natDegree → ℂ, IsRootEnumeration PC r :=
      (exists_isRootEnumeration_iff_splits (L := ℂ) (by simp)).mpr
        (by simpa using IsAlgClosed.splits PC)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, PC.natDegree = m + 1 := ⟨PC.natDegree - 1, by omega⟩
    let e : Fin (m + 1) ≃o Fin PC.natDegree := Fin.castOrderIso hm.symm
    obtain ⟨i₀, -, hmin₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m + 1)))
      (fun i ↦ ‖(ξ : ℂ) - r₀ (e i)‖) Finset.univ_nonempty
    let r : Fin (m + 1) → ℂ := fun i ↦ r₀ (e (Equiv.swap 0 i₀ i))
    let r' : Fin m → ℂ := fun k ↦ r k.succ
    have hr_enum : IsRootEnumeration PC (r ∘ e.symm) := by
      rw [isRootEnumeration_iff] at hr₀ ⊢
      rw [show PC.map (algebraMap ℂ ℂ) = PC by simp] at hr₀ ⊢
      rw [show r ∘ e.symm = r₀ ∘ (e.symm.toEquiv.trans ((Equiv.swap 0 i₀).trans e.toEquiv)) from
        rfl, ← Multiset.map_map, Multiset.map_univ_val_equiv, hr₀]
    have hroots : PC.roots = Finset.univ.val.map (r ∘ e.symm) := by
      simpa [isRootEnumeration_iff] using hr_enum
    have hα_root : _root_.Polynomial.aeval (r 0) P = 0 := by
      have hmem : r 0 ∈ PC.roots := hroots ▸ Multiset.mem_map.mpr
        ⟨e 0, Finset.mem_val.mpr (Finset.mem_univ _),
          by simp only [Function.comp_apply, OrderIso.symm_apply_apply]⟩
      have hr := (mem_roots hPC0).mp hmem
      rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at hr
    have hsqrt_discr : (1 : ℝ) ≤ ‖PC.leadingCoeff‖ ^ m *
        ∏ i : Fin (m + 1), ∏ j ∈ Ioi i, ‖r i - r j‖ := by
      have hdiscr1 : (1 : ℝ) ≤ ‖PC.discr‖ := by
        rw [discr_map_of_natDegree_eq (Int.castRingHom ℂ) hdegPC, Int.coe_castRingHom,
          Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hirr.squarefree.discr_ne_zero
      have hdiscr_eq : ‖PC.discr‖ = (‖PC.leadingCoeff‖ ^ m *
          ∏ i : Fin (m + 1), ∏ j ∈ Ioi i, ‖r i - r j‖) ^ 2 := by
        have hd_raw := discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr_enum
        simp only [Algebra.algebraMap_self, RingHom.id_apply] at hd_raw
        rw [hd_raw, norm_mul, norm_pow, norm_prod, show 2 * PC.natDegree - 2 = 2 * m by omega,
          mul_pow, ← pow_mul, mul_comm m 2, ← Finset.prod_pow]
        congr 1
        calc ∏ i, ‖∏ j ∈ Ioi i, ((r ∘ e.symm) i - (r ∘ e.symm) j) ^ 2‖
            = ∏ i, ∏ j ∈ Ioi i, ‖(r ∘ e.symm) i - (r ∘ e.symm) j‖ ^ 2 :=
              Finset.prod_congr rfl fun i _ ↦ by
                rw [norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ norm_pow _ 2
          _ = ∏ i, ∏ j ∈ Ioi i, ‖r i - r j‖ ^ 2 :=
              Fintype.prod_equiv e.symm.toEquiv _ _ fun i ↦ Finset.prod_bij (fun j _ ↦ e.symm j)
                (fun j hj ↦ mem_Ioi.mpr (e.symm.lt_iff_lt.mpr (mem_Ioi.mp hj)))
                (fun _ _ _ _ h ↦ e.symm.injective h)
                (fun j hj ↦ ⟨e j, mem_Ioi.mpr (e.lt_iff_lt.mpr (by simpa using mem_Ioi.mp hj)),
                  by simp⟩) (fun _ _ ↦ rfl)
          _ = ∏ i, (∏ j ∈ Ioi i, ‖r i - r j‖) ^ 2 :=
              Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ 2 _
      have : 0 ≤ ‖PC.leadingCoeff‖ ^ m * ∏ i : Fin (m + 1), ∏ j ∈ Ioi i, ‖r i - r j‖ := by
        positivity
      nlinarith [hdiscr1, hdiscr_eq]
    have hM_ge : ‖PC.leadingCoeff‖ ^ (m - 1) * ∏ k : Fin m, max 1 ‖r' k‖ ^ (m - 1) ≤
        PC.mahlerMeasure ^ (m - 1) := by
      have hM_eq : PC.mahlerMeasure = ‖PC.leadingCoeff‖ * ∏ i : Fin (m + 1), max 1 ‖r i‖ := by
        rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hroots, Multiset.map_map,
          ← Finset.prod_eq_multiset_prod]
        exact congrArg (‖PC.leadingCoeff‖ * ·) (Fintype.prod_equiv e.symm.toEquiv _ _ fun _ ↦ rfl)
      rw [hM_eq, Fin.prod_univ_succ, mul_pow, mul_pow, ← Finset.prod_pow]
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_max_left 1 ‖r 0‖))) (by positivity)
    have htri : ∏ k : Fin m, ‖r 0 - r' k‖ ≤ 2 ^ m * ∏ k : Fin m, ‖(ξ : ℂ) - r' k‖ :=
      (Finset.prod_le_prod₀ (g := fun k ↦ 2 * ‖(ξ : ℂ) - r' k‖) (fun _ _ ↦ norm_nonneg _)
        fun k _ ↦ by
          have hmin : ‖(ξ : ℂ) - r 0‖ ≤ ‖(ξ : ℂ) - r k.succ‖ := by
            simpa [r] using hmin₀ (Equiv.swap 0 i₀ k.succ) (Finset.mem_univ _)
          have heq : r 0 - r' k = ((ξ : ℂ) - r' k) - ((ξ : ℂ) - r 0) := by ring
          linarith [heq ▸ norm_sub_le ((ξ : ℂ) - r' k) ((ξ : ℂ) - r 0)]).trans_eq
        (by rw [Finset.prod_mul_distrib]; simp)
    have hPξ_eq : |_root_.Polynomial.aeval ξ P| =
        ‖PC.leadingCoeff‖ * ‖(ξ : ℂ) - r 0‖ * ∏ k : Fin m, ‖(ξ : ℂ) - r' k‖ := by
      have hfac : PC = C PC.leadingCoeff * ∏ i : Fin PC.natDegree, (X - C ((r ∘ e.symm) i)) := by
        simpa using hr_enum.map_eq_C_mul_prod_X_sub_C
      rw [← PaperLib.Polynomial.norm_eval_map_complex]
      conv_lhs => rw [show P.map (Int.castRingHom ℂ) = PC from rfl, hfac]
      rw [eval_mul, eval_C, eval_prod, norm_mul, norm_prod, mul_assoc]
      congr 1; rw [← Fin.prod_univ_succ (f := fun i ↦ ‖(ξ : ℂ) - r i‖)]
      exact Fintype.prod_equiv e.symm.toEquiv _ _ fun i ↦ by simp [eval_sub, eval_X, eval_C]
    have hlandau : PC.mahlerMeasure ^ (m - 1) ≤ (Real.sqrt (n + 1) * P.supNorm) ^ (n - 2) :=
      (pow_le_pow_left₀ PC.mahlerMeasure_nonneg
        (PC.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm.trans
          (by rw [hdegPC, PaperLib.Polynomial.supNorm_map_intCast_complex]; gcongr)) _).trans
        (pow_le_pow_right₀
          (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) hH1) (by omega))
    have hm_rpow : (m : ℝ) ^ ((m : ℝ) / 2) ≤ (n : ℝ) ^ ((n : ℝ) / 2) :=
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : m ≤ n))
        (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by gcongr; exact_mod_cast (by omega : m ≤ n)))
    have hpow2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hvand := prod_norm_sub_le_vandermonde r'
    have hpow_lc : ‖PC.leadingCoeff‖ ^ m = ‖PC.leadingCoeff‖ * ‖PC.leadingCoeff‖ ^ (m - 1) := by
      conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
    refine ⟨r 0, hα_root, ?_⟩
    calc ‖(ξ : ℂ) - r 0‖ = 1 * ‖(ξ : ℂ) - r 0‖ := (one_mul _).symm
      _ ≤ (‖PC.leadingCoeff‖ ^ m * ((∏ k : Fin m, ‖r 0 - r' k‖) *
            ∏ a : Fin m, ∏ b ∈ Ioi a, ‖r' a - r' b‖)) * ‖(ξ : ℂ) - r 0‖ := by
          gcongr; rwa [← prod_Ioi_succ_split r]
      _ ≤ (‖PC.leadingCoeff‖ ^ m * ((2 ^ m * ∏ k : Fin m, ‖(ξ : ℂ) - r' k‖) *
            ((m : ℝ) ^ ((m : ℝ) / 2) * ∏ k : Fin m, max 1 ‖r' k‖ ^ (m - 1)))) *
              ‖(ξ : ℂ) - r 0‖ := by gcongr
      _ = 2 ^ m * (m : ℝ) ^ ((m : ℝ) / 2) *
            (‖PC.leadingCoeff‖ ^ (m - 1) * ∏ k : Fin m, max 1 ‖r' k‖ ^ (m - 1)) *
            |_root_.Polynomial.aeval ξ P| := by rw [hPξ_eq, hpow_lc]; ring
      _ ≤ 2 ^ (n - 1) * (n : ℝ) ^ ((n : ℝ) / 2) *
            (Real.sqrt (n + 1) * P.supNorm) ^ (n - 2) * |_root_.Polynomial.aeval ξ P| := by
          have := hM_ge.trans hlandau; gcongr
      _ = ((2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n + 1) ^ (n - 2)) *
            P.supNorm ^ (n - 2) * |_root_.Polynomial.aeval ξ P| := by rw [mul_pow]; ring
  · have hdeg_eq1 : P.natDegree = 1 := by omega
    obtain ⟨α, hroot, -, -, -, hderiv⟩ := exists_root_norm_sub_mul_abs_aeval_derivative_le hdeg1 ξ
    have hderiv1 : (1 : ℝ) ≤ |_root_.Polynomial.aeval ξ P.derivative| := by
      have heq : P.derivative = C P.leadingCoeff := by
        conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hdeg_eq1.le]
        simp [leadingCoeff, hdeg_eq1]
      rw [heq, aeval_C, eq_intCast, abs_of_pos (by exact_mod_cast hlc)]; exact_mod_cast hlc
    have hCn1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n : ℝ) / 2) *
        Real.sqrt (n + 1) ^ (n - 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_rpow (by exact_mod_cast hn1) (by positivity)))
        (one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith)))
    exact ⟨α, hroot, ((le_mul_of_one_le_right (norm_nonneg _) hderiv1).trans
      (by simpa [hdeg_eq1] using hderiv)).trans (le_mul_of_one_le_left (abs_nonneg _)
        (one_le_mul_of_one_le_of_one_le hCn1 (one_le_pow₀ hH1)))⟩

/-- **Bugeaud–Wirsing transference inequality.** For every $n \ge 1$ and $\xi \in \mathbb{R}$,
$\omega_n(\xi) \le \omega_n^*(\xi) + n - 1$. -/
theorem mahlerExponent_le_algebraicApproximationExponent_add {n : ℕ} (hn : 1 ≤ n) (ξ : ℝ) :
    mahlerExponent n ξ ≤ algebraicApproximationExponent n ξ + ((n - 1 : ℕ) : ℝ≥0∞) := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have heq : mahlerExponent 1 ξ = algebraicApproximationExponent 1 ξ :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp
        ((mahlerExponent_one_add_one ξ).trans (algebraicApproximationExponent_one_add ξ).symm)
    simp [heq]
  by_cases hξ : IsAlgebraic ℚ ξ ∧ (minpoly ℚ ξ).natDegree ≤ n
  · calc mahlerExponent n ξ ≤ ((minpoly ℚ ξ).natDegree - 1 : ℕ) := hξ.1.mahlerExponent_le n
      _ ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.sub_le_sub_right hξ.2 1
      _ ≤ algebraicApproximationExponent n ξ + ((n - 1 : ℕ) : ℝ≥0∞) := le_add_self
  rw [mahlerExponent_def, linearFormExponent_le_iff]
  intro w hw_inf
  rcases le_or_gt w ((n - 1 : ℕ) : ℝ) with hw | hw
  · exact ((ENNReal.ofReal_le_ofReal hw).trans_eq
      (ENNReal.ofReal_natCast (n - 1))).trans le_add_self
  suffices hsub : ENNReal.ofReal (w - ((n - 1 : ℕ) : ℝ)) ≤ algebraicApproximationExponent n ξ by
    calc ENNReal.ofReal w
        = ENNReal.ofReal (w - ((n - 1 : ℕ) : ℝ)) + ((n - 1 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_natCast (n - 1),
              ← ENNReal.ofReal_add (by linarith) (Nat.cast_nonneg _), sub_add_cancel]
      _ ≤ algebraicApproximationExponent n ξ + ((n - 1 : ℕ) : ℝ≥0∞) := by gcongr
  refine le_of_forall_lt fun b hb ↦ ?_
  have hbt : b ≠ ⊤ := hb.ne_top
  have hbw : b.toReal < w - ((n - 1 : ℕ) : ℝ) := (ENNReal.lt_ofReal_iff_toReal_lt hbt).mp hb
  set wstar : ℝ := (b.toReal + (w - ((n - 1 : ℕ) : ℝ))) / 2 with hwstar_def
  set w' : ℝ := (wstar + ((n - 1 : ℕ) : ℝ) + w) / 2 with hw'_def
  set ε : ℝ := w' - ((n - 1 : ℕ) : ℝ) - wstar
  have hε : 0 < ε := by linarith
  have hw'_gt : ((n - 1 : ℕ) : ℝ) < w' := by have := ENNReal.toReal_nonneg (a := b); linarith
  have hw'_lt_exp : ENNReal.ofReal w' < mahlerExponent n ξ :=
    ((ENNReal.ofReal_lt_ofReal_iff ((Nat.cast_nonneg (n - 1)).trans_lt hw)).mpr
      (by linarith)).trans_le
        (by rw [mahlerExponent_def]; exact le_linearFormExponent_of_infinite hw_inf)
  set Cn : ℝ := (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ ((n : ℝ) / 2) * Real.sqrt (n + 1) ^ (n - 2)
  set B : ℝ := max 2 (Cn ^ ε⁻¹)
  set Pset : Set ℤ[X] := {P : ℤ[X] | Irreducible P ∧ 0 < P.leadingCoeff ∧ P.natDegree ≤ n ∧
    B ≤ P.supNorm ∧ |_root_.Polynomial.aeval ξ P| ≤ P.supNorm ^ (-w')}
  have hdeg1_of_mem : ∀ P ∈ Pset, 1 ≤ P.natDegree := fun P hP ↦ by
    by_contra h0
    have hC : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hvaleq : |_root_.Polynomial.aeval ξ P| = P.supNorm := by
      rw [hC, aeval_C, eq_intCast, _root_.Polynomial.supNorm_C, Int.norm_eq_abs]
    have hH2 : 2 ≤ P.supNorm := (le_max_left 2 _).trans hP.2.2.2.1
    have hrpow : P.supNorm ^ (-w') ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (neg_nonpos.mpr ((Nat.cast_nonneg (n - 1)).trans hw'_gt.le))
    linarith [hP.2.2.2.2]
  let chooseRoot : ℤ[X] → ℂ := fun P ↦ if hP : P ∈ Pset then
    (exists_closest_root_uniform_of_irreducible hn2 hP.1 hP.2.1 (hdeg1_of_mem P hP)
      hP.2.2.1 ξ).choose else 0
  have hspec : ∀ P (_ : P ∈ Pset), _root_.Polynomial.aeval (chooseRoot P) P = 0 ∧
      ‖(ξ : ℂ) - chooseRoot P‖ ≤
        Cn * P.supNorm ^ (n - 2) * |_root_.Polynomial.aeval ξ P| := fun P hP ↦ by
    simpa only [chooseRoot, hP, ↓reduceDIte] using
      (exists_closest_root_uniform_of_irreducible hn2 hP.1 hP.2.1 (hdeg1_of_mem P hP)
        hP.2.2.1 ξ).choose_spec
  have hmaps : Set.MapsTo chooseRoot Pset (algebraicApproximations n ξ wstar) := fun P hP ↦ by
    obtain ⟨hroot, hdist⟩ := hspec P hP
    have hHpos : 0 < P.supNorm := lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans hP.2.2.2.1)
    have hpm : primitiveMinpoly (chooseRoot P) = P :=
      primitiveMinpoly_eq_of_irreducible hP.1 hP.2.1 hroot
    have hne : 0 < ‖(ξ : ℂ) - chooseRoot P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq ↦
      aeval_ne_zero_of_not_isAlgebraic_le hξ hP.1.ne_zero hP.2.2.1 (by
        have h1 : ((_root_.Polynomial.aeval ξ P : ℝ) : ℂ) = 0 := by
          have := aeval_algebraMap_apply ℂ ξ P
          rw [show algebraMap ℝ ℂ ξ = (ξ : ℂ) from rfl, hEq, hroot] at this; simpa using this.symm
        exact_mod_cast h1))
    have hCn_le := le_rpow_of_rpow_inv_le (by positivity) hε ((le_max_right 2 _).trans hP.2.2.2.1)
    have hexp : ε + ((n - 2 : ℕ) : ℝ) + (-w') = -wstar - 1 := by
      have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn
      have h2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by simpa using Nat.cast_sub (R := ℝ) hn2
      linarith
    rw [mem_algebraicApproximations, naiveHeight_def, hpm]
    refine ⟨⟨P.map (Int.castRingHom ℚ),
        (_root_.Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hP.1.ne_zero,
        by rwa [← algebraMap_int_eq, aeval_map_algebraMap]⟩,
      by rw [← natDegree_primitiveMinpoly, hpm]; exact hP.2.2.1, hne, ?_⟩
    calc ‖(ξ : ℂ) - chooseRoot P‖
        ≤ Cn * P.supNorm ^ (n - 2) * |_root_.Polynomial.aeval ξ P| := hdist
      _ ≤ Cn * P.supNorm ^ (n - 2) * P.supNorm ^ (-w') := by gcongr; exact hP.2.2.2.2
      _ = Cn * P.supNorm ^ ((n - 2 : ℕ) : ℝ) * P.supNorm ^ (-w') := by rw [Real.rpow_natCast]
      _ ≤ P.supNorm ^ ε * P.supNorm ^ ((n - 2 : ℕ) : ℝ) * P.supNorm ^ (-w') := by gcongr
      _ = P.supNorm ^ (-wstar - 1) := by rw [← Real.rpow_add hHpos, ← Real.rpow_add hHpos, hexp]
  have hinj : Set.InjOn chooseRoot Pset := fun P₁ hP₁ P₂ hP₂ heq ↦ by
    rw [← primitiveMinpoly_eq_of_irreducible hP₁.1 hP₁.2.1 (hspec P₁ hP₁).1, heq,
      primitiveMinpoly_eq_of_irreducible hP₂.1 hP₂.2.1 (hspec P₂ hP₂).1]
  calc b < ENNReal.ofReal wstar := (ENNReal.lt_ofReal_iff_toReal_lt hbt).mpr (by linarith)
    _ ≤ algebraicApproximationExponent n ξ := le_algebraicApproximationExponent_of_infinite
          (((infinite_irreducible_supNorm_approx hξ hw'_lt_exp B).image hinj).mono
            (Set.image_subset_iff.mpr hmaps))

/-- Mahler's exponent is infinite if and only if Koksma's algebraic approximation exponent is
infinite. -/
theorem mahlerExponent_eq_top_iff_algebraicApproximationExponent_eq_top (n : ℕ) (ξ : ℝ) :
    mahlerExponent n ξ = ⊤ ↔ algebraicApproximationExponent n ξ = ⊤ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  refine ⟨fun htop ↦ ?_, fun htop ↦
    top_unique (htop ▸ algebraicApproximationExponent_le_mahlerExponent n ξ)⟩
  have hle := mahlerExponent_le_algebraicApproximationExponent_add hn ξ
  rw [htop, top_le_iff, ENNReal.add_eq_top] at hle
  exact hle.resolve_right (ENNReal.natCast_ne_top _)

/-! ### Wirsing's conjecture, base cases, and sharpness witnesses -/

/-- **Wirsing's conjecture in degree `n` (1961)**: every real number `ξ` transcendental over `ℚ`
satisfies $n \le \omega_n^*(\xi)$. -/
def WirsingConjectureFor (n : ℕ) : Prop :=
  ∀ ξ : ℝ, Transcendental ℚ ξ → (n : ℝ≥0∞) ≤ algebraicApproximationExponent n ξ

/-- Unfolding lemma for `PaperLib.DiophantineApproximation.WirsingConjectureFor`. -/
theorem wirsingConjectureFor_def (n : ℕ) :
    WirsingConjectureFor n =
      (∀ ξ : ℝ, Transcendental ℚ ξ → (n : ℝ≥0∞) ≤ algebraicApproximationExponent n ξ) := by rfl

/-- Characterization of `PaperLib.DiophantineApproximation.WirsingConjectureFor`. -/
@[grind =]
theorem wirsingConjectureFor_iff (n : ℕ) :
    WirsingConjectureFor n ↔
      ∀ ξ : ℝ, Transcendental ℚ ξ → (n : ℝ≥0∞) ≤ algebraicApproximationExponent n ξ := Iff.rfl

/-- **Wirsing's conjecture (1961)**: for every integer $n \ge 1$ and every real number $\xi$
transcendental over $\mathbb{Q}$, Koksma's algebraic approximation exponent satisfies
$\omega_n^*(\xi) \ge n$. -/
def WirsingConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → WirsingConjectureFor n

/-- Unfolding lemma for `PaperLib.DiophantineApproximation.WirsingConjecture`. -/
theorem wirsingConjecture_def :
    WirsingConjecture = ∀ n : ℕ, 1 ≤ n → WirsingConjectureFor n := by rfl

/-- Characterization of `PaperLib.DiophantineApproximation.WirsingConjecture`. -/
@[grind =]
theorem wirsingConjecture_iff :
    WirsingConjecture ↔ ∀ n : ℕ, 1 ≤ n → WirsingConjectureFor n := Iff.rfl

/-- Wirsing's conjecture holds trivially in degree `0`. -/
theorem wirsingConjectureFor_zero : WirsingConjectureFor 0 := fun _ _ ↦ by simp

/-- Equivalent unguarded quantification of `PaperLib.DiophantineApproximation.WirsingConjecture`
over all `n : ℕ`. -/
theorem wirsingConjecture_iff_forall :
    WirsingConjecture ↔ ∀ n : ℕ, WirsingConjectureFor n :=
  ⟨fun h n ↦ if hn : 1 ≤ n then h n hn else by
    obtain rfl : n = 0 := by omega
    exact wirsingConjectureFor_zero, fun h n _ ↦ h n⟩

/-- **Wirsing's conjecture in degree `1` (Dirichlet's theorem)**: every real number `ξ`
transcendental over `ℚ` satisfies $1 \le \omega_1^*(\xi)$. -/
theorem wirsingConjectureFor_one : WirsingConjectureFor 1 := fun ξ hξ ↦ by
  have h1 : ((1 : ℕ) : ℝ≥0∞) ≤ mahlerExponent 1 ξ :=
    (PaperLib.Transcendental.natCast_le_uniformMahlerExponent hξ).trans
      (uniformMahlerExponent_le_mahlerExponent 1 ξ)
  simpa using h1.trans (mahlerExponent_le_algebraicApproximationExponent_add le_rfl ξ)

/-- Under `WirsingConjectureFor n` ($n \ge 1$), every real number `ξ` transcendental over `ℚ` and
every real exponent $w < n$ admit infinitely many algebraic approximations of degree at most `n`. -/
theorem WirsingConjectureFor.infinite_algebraicApproximations {n : ℕ}
    (h : WirsingConjectureFor n) (hn : 1 ≤ n) {ξ : ℝ} (hξ : Transcendental ℚ ξ)
    {w : ℝ} (hw : w < n) : (algebraicApproximations n ξ w).Infinite := by
  refine infinite_algebraicApproximations_of_lt (lt_of_lt_of_le ?_ (h ξ hξ))
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hn)).mpr hw

/-- Positive witness for `PaperLib.DiophantineApproximation.WirsingConjectureFor`: for every base
$m \ge 2$ and degree $n \ge 1$, Liouville's transcendental constant `liouvilleNumber m` satisfies
$\omega_n^*(\mathrm{liouvilleNumber}(m)) = \top$. -/
theorem algebraicApproximationExponent_liouvilleNumber {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    algebraicApproximationExponent n (liouvilleNumber m) = ⊤ := by
  have hadd := algebraicApproximationExponent_one_add (liouvilleNumber m)
  rw [(irrationalityExponent_eq_top_iff _).mpr (liouville_liouvilleNumber hm),
    ENNReal.add_eq_top] at hadd
  exact top_unique
    (hadd.resolve_right ENNReal.one_ne_top ▸ algebraicApproximationExponent_mono _ hn)

/-- Exact evaluation at a quadratic irrational: $\omega_2^*(\sqrt{2}) = 1$. -/
theorem algebraicApproximationExponent_two_sqrt_two :
    algebraicApproximationExponent 2 (Real.sqrt 2) = 1 := by
  have halg : IsAlgebraic ℚ (Real.sqrt 2) := ⟨X ^ 2 - C (2 : ℚ),
    (monic_X_pow_sub_C 2 (by norm_num)).ne_zero,
    by simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
  refine le_antisymm ?_ ?_
  · exact (algebraicApproximationExponent_le_mahlerExponent 2 _).trans
      ((halg.mahlerExponent_le 2).trans_eq (by rw [natDegree_minpoly_sqrt_two]; norm_num))
  · have h1 : (1 : ℝ≥0∞) ≤ algebraicApproximationExponent 1 (Real.sqrt 2) := by
      simpa [uniformMahlerExponent_one_sqrt_two] using
        (uniformMahlerExponent_le_mahlerExponent 1 (Real.sqrt 2)).trans
          (mahlerExponent_le_algebraicApproximationExponent_add le_rfl (Real.sqrt 2))
    exact h1.trans (algebraicApproximationExponent_mono (Real.sqrt 2) (by omega))

/-- Transcendence-sharpness witness for `PaperLib.DiophantineApproximation.WirsingConjectureFor`:
the algebraic number $\sqrt{2}$ violates the degree-`2` Wirsing bound $2 \le \omega_2^*(\xi)$. -/
theorem not_two_le_algebraicApproximationExponent_two_sqrt_two :
    ¬((2 : ℝ≥0∞) ≤ algebraicApproximationExponent 2 (Real.sqrt 2)) := by
  rw [algebraicApproximationExponent_two_sqrt_two]
  norm_num

end PaperLib.DiophantineApproximation

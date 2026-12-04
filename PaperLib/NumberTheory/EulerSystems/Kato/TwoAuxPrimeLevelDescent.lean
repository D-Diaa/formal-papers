/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Elliptic.Gamma.One

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.BurnsideCommutatorIrreducibility
import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity

/-!
# Two-Auxiliary-Prime Fine-Level Descent for Modular Galois Representations and Crystalline Theory

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module proves the
self-contained **Two-Auxiliary-Prime Fine-Level Descent Theorem** resolving stacky modular levels
$N \in \{1, 2, 3\}$ and arbitrary good-prime levels $N \ge 1$ with $p \nmid N$:

1. **Fine-level congruence subgroups $\Gamma_1(L)$, torsion-freeness, and auxiliary primes**:
   proves algebraically that $\Gamma_1(L) \le \mathrm{SL}_2(\mathbb{Z})$ is torsion-free iff
   $L \ge 4$ (`gamma1_eq_one_of_pow_eq_one`, `gamma1_isTorsionFree_of_four_le`,
   `gamma1_torsionFree_iff_four_le`), and for every prime $p$ and $N \ge 1$ with $p \nmid N$
   constructs primes $5 \le q_1 < q_2$ with $q_i \nmid p N$ (`exists_two_auxPrimes_fineLevel`)
   giving $L_i = N q_i \ge 5$, $p \nmid L_i$, $\gcd(L_1, L_2) = N$,
   $\Gamma_1(L_1) \sqcup \Gamma_1(L_2) = \Gamma_1(N)$, and torsion-free $\Gamma_1(L_i)$ with no
   elliptic fixed points.
2. **Unramified-prime coverage and Chebotarev Frobenius rigidity**: proves that
   $\gcd(L_1, L_2) = N$ forces every prime $\ell \nmid p N$ to avoid $p L_1$ or $p L_2$
   (`not_dvd_left_or_right_of_gcd`), yielding
   `goodArithFrobSet (p * N) = goodArithFrobSet (p * L₁) ∪ goodArithFrobSet (p * L₂)` and global
   Frobenius trace/determinant/characteristic-polynomial rigidity
   (`chebotarev_trace_det_charpoly_eq_of_twoLevels`).
3. **Characteristic-free $2$-dimensional Brauer–Nesbitt conjugacy and Galois level descent**:
   proves Skolem–Noether for $M_2(K)$ (`exists_gl2_conj_of_algEquiv_matrixFinTwo`), Burnside's
   full-span theorem (`span_range_eq_top_of_isAbsIrreducible`), and Brauer–Nesbitt conjugacy
   (`brauer_nesbitt_gl2_conj_of_trace_eq`) over any field $K$, descending unramifiedness,
   Frobenius polynomials, and total oddness to $N = \gcd(L_1, L_2)$
   (`twoAuxPrime_galois_level_descent`, `twoAuxPrime_galois_level_descent_odd`).
4. **Crystalline $p$-adic Hodge and Bloch–Kato local orthogonality descent**: descends Saito
   compatibility, Hodge–Tate weights $\{0, k - 1\}$, all-slopes Fontaine–Saito admissibility, and
   Bloch–Kato $H^1_f$ orthogonality (`UnconditionalFontaineSaito`) unconditionally to level $N$
   (`crystallineSaitoFrobOperator_level_descent`, `twoAuxPrime_fineLevel_descent`).
5. **Closed $0$-binder ground realizations**: certifies stacky levels $N = 1, 2, 3$ across primes
   $p = 2, 3, 5$ and weights $k = 2, 4$.

## Main definitions

* `gamma1LevelThreeOrderThree`: explicit order-$3$ torsion element in $\Gamma_1(3)$.
* `goodPrimeBlochKatoDuality`: canonical good-prime crystalline Bloch–Kato duality instance.

## Main results

* `gamma1_eq_one_of_pow_eq_one`, `gamma1_isTorsionFree_of_four_le`,
  `gamma1_torsionFree_iff_four_le`: sharp algebraic torsion-freeness of $\Gamma_1(L)$ iff $L \ge 4$.
* `fineLevel_properties_of_auxPrimes`, `exists_two_auxPrimes_fineLevel`: coprime fine auxiliary
  levels $L_i = N q_i$ with $\gcd(L_1, L_2) = N$ and torsion-free $\Gamma_1(L_i)$.
* `not_dvd_left_or_right_of_gcd`, `goodArithFrobSet_gcd_eq_union`,
  `chebotarev_trace_det_charpoly_eq_of_twoLevels`: unramified-prime coverage and Chebotarev
  rigidity.
* `exists_gl2_conj_of_algEquiv_matrixFinTwo`, `span_range_eq_top_of_isAbsIrreducible`,
  `brauer_nesbitt_gl2_conj_of_trace_eq`: characteristic-free $M_2(K)$ Skolem–Noether, Burnside,
  and Brauer–Nesbitt conjugacy.
* `twoAuxPrime_galois_level_descent`, `twoAuxPrime_galois_level_descent_odd`,
  `crystallineSaitoFrobOperator_level_descent`, `twoAuxPrime_fineLevel_descent`: complete
  two-auxiliary-prime fine-level descent for Galois, crystalline, and Bloch–Kato data.
* `stackyLevels_torsion_and_elliptic_sharpness_realization`,
  `stackyLevelOne_descent_p2_p3_p5_realization`, `stackyLevelTwo_descent_p3_p5_realization`,
  `stackyLevelThree_descent_p2_p5_realization`: closed $0$-binder realizations for $N = 1, 2, 3$,
  $p = 2, 3, 5$, and $k = 2, 4$.

## References

* R. Brauer and C. Nesbitt, *On the modular characters of groups*, Ann. of Math. **42** (1941),
  556–590.
* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki Exp. 355,
  LNM **179**, Springer (1971), 139–172.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Ann. of Math. Stud. **108**,
  Princeton Univ. Press (1985), Ch. 2–3.
* S. Bloch and K. Kato, *$L$-functions and Tamagawa numbers of motives*, Grothendieck Festschrift
  I, Birkhäuser (1990), 333–400.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* J. Neukirch, *Algebraic Number Theory*, Springer (1999), Ch. VII, §13.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005).
-/

public section

noncomputable section

open CongruenceSubgroup Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup MulAction
open Polynomial Subgroup TauCeti UpperHalfPlane
open PaperLib.GaloisRepresentation.ModularNewform
open PaperLib.GaloisRepresentation.ModularNewform.BurnsideCommutatorIrreducibility
open PaperLib.GaloisRepresentation.ModularNewform.ChebotarevFrobeniusRigidity
open PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open FontaineTheory.KisinFiniteHeight HidaOrdinary NumberTheory.EulerSystems.HeckeFrobCharpol
open PadicHodge PadicHodge.FontaineDualExponential
open scoped MatrixGroups NumberField

namespace PaperLib.NumberTheory.EulerSystems.Kato.TwoAuxPrimeLevelDescent

/-! ### 1. Fine-Level Congruence Subgroups `Γ₁(L)`, Torsion-Freeness, and Auxiliary Primes -/

section Gamma1TorsionFree

private lemma matrix_fin2_ext {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by ext i j; fin_cases i <;> fin_cases j <;> assumption

private lemma sl2z_sq_eq_trace_smul_sub_one (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = 1) :
    M ^ 2 = M.trace • M - 1 := by
  rw [Matrix.det_fin_two] at hdet
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.trace_fin_two, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma sl2z_trace_pow_strictMono_of_three_le (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = 1) (htr : 3 ≤ M.trace) :
    ∀ m : ℕ, 2 ≤ (M ^ m).trace ∧ (M ^ m).trace < (M ^ (m + 1)).trace := by
  have hsq : M ^ 2 = M.trace • M - 1 := sl2z_sq_eq_trace_smul_sub_one M hdet
  have hrec : ∀ m : ℕ, (M ^ (m + 2)).trace = M.trace * (M ^ (m + 1)).trace - (M ^ m).trace := by
    intro m
    have hpow : M ^ (m + 2) = M.trace • M ^ (m + 1) - M ^ m := by
      rw [pow_add, hsq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, pow_succ]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  intro m
  induction m with
  | zero =>
    have h0 : ((1 : Matrix (Fin 2) (Fin 2) ℤ)).trace = 2 := by simp
    rw [pow_zero, pow_one, h0]; exact ⟨le_rfl, by omega⟩
  | succ k ih => have hk := hrec k; exact ⟨by omega, by nlinarith [ih.1, ih.2]⟩

private lemma sl2z_not_pow_eq_one_of_three_le_trace (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = 1) (htr : 3 ≤ M.trace) {n : ℕ} (hn : 0 < n) : M ^ n ≠ 1 := fun hpow ↦ by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hlt := sl2z_trace_pow_strictMono_of_three_le M hdet htr k
  have h1 : (M ^ (k + 1)).trace = 2 := by rw [hpow]; simp
  omega

private lemma sl2z_eq_one_of_trace_eq_two_of_pow_eq_one (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = 1) (htr : M.trace = 2) {n : ℕ} (hn : 0 < n) (hpow : M ^ n = 1) :
    M = 1 := by
  have hnil : (M - 1) ^ 2 = 0 := by
    have hsq := sl2z_sq_eq_trace_smul_sub_one M hdet; rw [htr] at hsq
    calc (M - 1) ^ 2 = M ^ 2 - (2 : ℤ) • M + 1 := by
          rw [sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.one_mul, ← sq, two_smul]; abel
      _ = ((2 : ℤ) • M - 1) - (2 : ℤ) • M + 1 := by rw [hsq]
      _ = 0 := by abel
  have hlin : ∀ m : ℕ, M ^ m = 1 + (m : ℤ) • (M - 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ k ih =>
      have hM : M = 1 + (M - 1) := by abel
      calc M ^ (k + 1) = M ^ k * M := pow_succ M k
        _ = (1 + (k : ℤ) • (M - 1)) * (1 + (M - 1)) := by rw [ih]; nth_rw 2 [hM]
        _ = 1 + (M - 1) + (k : ℤ) • (M - 1) + (k : ℤ) • ((M - 1) ^ 2) := by
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
              Matrix.one_mul, Matrix.smul_mul, ← sq]; abel
        _ = 1 + ((k + 1 : ℕ) : ℤ) • (M - 1) := by
            rw [hnil, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
  have hzero : (n : ℤ) • (M - 1) = 0 := by
    have h1 := hlin n; rw [hpow] at h1
    simpa [add_sub_cancel_left] using (show (1 : Matrix (Fin 2) (Fin 2) ℤ) + (n : ℤ) • (M - 1) - 1
      = 0 by rw [← h1, sub_self])
  have hn_ne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hn)
  refine sub_eq_zero.mp (Matrix.ext fun i j ↦ ?_)
  have hij := congr_fun (congr_fun hzero i) j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij
  exact (mul_eq_zero.mp hij).resolve_left hn_ne

/-- **Algebraic torsion-freeness of $\Gamma_1(L)$ for $L \ge 4$**: every element $\gamma \in
\Gamma_1(L)$ satisfying $\gamma^n = 1$ for some $n > 0$ equals the identity. -/
theorem gamma1_eq_one_of_pow_eq_one {L : ℕ} (hL : 4 ≤ L) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 L)
    {n : ℕ} (hn : 0 < n) (hpow : γ ^ n = 1) : γ = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := γ
  have hdet : M.det = 1 := γ.2
  have hMpow : M ^ n = 1 := by
    simpa [M] using congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ)) hpow
  have hneg_det : (-M).det = 1 := by rw [Matrix.det_neg, Fintype.card_fin]; simpa using hdet
  have hneg_pow : (-M) ^ (2 * n) = 1 := by
    rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, hMpow, one_pow]
  have h2n : 0 < 2 * n := by omega
  by_cases hge3 : 3 ≤ M.trace
  · exact absurd hMpow (sl2z_not_pow_eq_one_of_three_le_trace M hdet hge3 hn)
  · by_cases hle_neg3 : M.trace ≤ -3
    · exact absurd hneg_pow (sl2z_not_pow_eq_one_of_three_le_trace (-M) hneg_det
        (by rw [Matrix.trace_neg]; omega) h2n)
    · by_cases h2 : M.trace = 2
      · exact Subtype.ext (sl2z_eq_one_of_trace_eq_two_of_pow_eq_one M hdet h2 hn hMpow)
      · by_cases hneg2 : M.trace = -2
        · have hneg_eq := sl2z_eq_one_of_trace_eq_two_of_pow_eq_one (-M) hneg_det
            (by rw [Matrix.trace_neg]; omega) h2n hneg_pow
          have hγ_neg : γ = -1 := Subtype.ext ((neg_neg M).symm.trans (congrArg Neg.neg hneg_eq))
          rw [hγ_neg, neg_one_mem_Gamma1_iff] at hγ
          have := Nat.le_of_dvd (by decide) hγ; omega
        · have hdiv : (L : ℤ) ∣ 2 - M.trace := dvd_two_sub_trace_of_mem_Gamma1 hγ
          have := Int.le_of_dvd (by omega) hdiv; omega

/-- **Complete fine-level torsion-freeness package for $\Gamma_1(L)$ ($L \ge 4$)**: for every
$L \ge 4$, $\Gamma_1(L)$ omits $-I$, has no nontrivial elements of finite order, has trivial
stabilizers on $\mathbb{H}$, and has zero elliptic points of orders $2$ and $3$. -/
theorem gamma1_isTorsionFree_of_four_le {L : ℕ} (hL : 4 ≤ L) :
    (-1 : SL(2, ℤ)) ∉ Gamma1 L ∧
      (∀ γ ∈ Gamma1 L, IsOfFinOrder γ → γ = 1) ∧
      (∀ z : ℍ, stabilizer (Gamma1 L) z = ⊥) ∧
      (∀ z : ℍ, stabilizer ((Gamma1 L).map sl2zToPSL2R) z = ⊥) ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2} = 0 ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3} = 0 := by
  have hneg : (-1 : SL(2, ℤ)) ∉ Gamma1 L := fun hd ↦ by
    have := Nat.le_of_dvd (by decide) (neg_one_mem_Gamma1_iff.mp hd); omega
  refine ⟨hneg, fun γ hγ hfin ↦ ?_, fun z ↦ stabilizer_Gamma1_eq_bot hL z,
    fun z ↦ stabilizer_Gamma1_map_eq_bot hL z,
    by rw [card_orderTwoElliptic_Gamma1, ite_eq_right (by omega)],
    by rw [card_orderThreeElliptic_Gamma1, ite_eq_right (by omega)]⟩
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact gamma1_eq_one_of_pow_eq_one hL hγ hn hpow

/-- Explicit order-$3$ torsion matrix $\begin{pmatrix} 1 & -1 \\ 3 & -2 \end{pmatrix}$ in
$\Gamma_1(3)$, certifying that level $N = 3$ is stacky despite $-I \notin \Gamma_1(3)$. -/
def gamma1LevelThreeOrderThree : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, -1], ![3, -2]], by rw [Matrix.det_fin_two]; norm_num⟩

/-- `gamma1LevelThreeOrderThree` lies in $\Gamma_1(3)$, is distinct from $1$, and has order $3$. -/
theorem gamma1LevelThreeOrderThree_spec :
    gamma1LevelThreeOrderThree ∈ Gamma1 3 ∧ gamma1LevelThreeOrderThree ≠ 1 ∧
      gamma1LevelThreeOrderThree ^ 3 = 1 ∧ IsOfFinOrder gamma1LevelThreeOrderThree := by
  have hcube : gamma1LevelThreeOrderThree ^ 3 = 1 := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one, pow_succ, pow_two]
    refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
      simp [gamma1LevelThreeOrderThree, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨by rw [Gamma1_mem]; exact ⟨by decide, by decide, by decide⟩, fun h ↦ by
      have h10 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0) h
      norm_num [gamma1LevelThreeOrderThree] at h10,
    hcube, isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, hcube⟩⟩

/-- **Sharp characterization of torsion-free $\Gamma_1(L)$ levels**: for every $L \ge 1$,
$\Gamma_1(L)$ is torsion-free iff $L \ge 4$; the exact three stacky levels are $L = 1, 2, 3$. -/
theorem gamma1_torsionFree_iff_four_le {L : ℕ} (hLpos : 1 ≤ L) :
    (∀ γ ∈ Gamma1 L, IsOfFinOrder γ → γ = 1) ↔ 4 ≤ L := by
  refine ⟨fun htf ↦ ?_, fun h4 ↦ (gamma1_isTorsionFree_of_four_le h4).2.1⟩
  by_contra hlt
  have hneg_ne : (-1 : SL(2, ℤ)) ≠ 1 := fun h ↦ by
    have h00 := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    norm_num at h00
  have hneg_fin : IsOfFinOrder (-1 : SL(2, ℤ)) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  rcases (show L = 1 ∨ L = 2 ∨ L = 3 by omega) with rfl | rfl | rfl
  · exact hneg_ne (htf (-1) (neg_one_mem_Gamma1_iff.mpr (by decide)) hneg_fin)
  · exact hneg_ne (htf (-1) (neg_one_mem_Gamma1_iff.mpr (by decide)) hneg_fin)
  · obtain ⟨hmem, hne, _, hfin⟩ := gamma1LevelThreeOrderThree_spec
    exact hne (htf gamma1LevelThreeOrderThree hmem hfin)

/-- **Fine-level properties of an explicit pair of coprime auxiliary primes**: given a prime $p$,
$N \ge 1$ with $p \nmid N$, and distinct primes $q_1, q_2 \ge 5$ not dividing $p N$, the levels
$L_i = N q_i$ satisfy $L_i \ge 5$, $p \nmid L_i$, $\gcd(L_1, L_2) = N$,
$\Gamma_1(L_1) \sqcup \Gamma_1(L_2) = \Gamma_1(N)$, $-I \notin \Gamma_1(L_i)$, algebraic
torsion-freeness, and trivial elliptic stabilizers on $\mathbb{H}$. -/
theorem fineLevel_properties_of_auxPrimes {p N q₁ q₂ : ℕ}
    (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hq_ne : q₁ ≠ q₂)
    (hq₁_ge : 5 ≤ q₁) (hq₂_ge : 5 ≤ q₂)
    (hq₁_ndvd : ¬ q₁ ∣ p * N) (hq₂_ndvd : ¬ q₂ ∣ p * N) :
    let L₁ := N * q₁
    let L₂ := N * q₂
    5 ≤ L₁ ∧ 5 ≤ L₂ ∧ ¬ p ∣ L₁ ∧ ¬ p ∣ L₂ ∧ Nat.Coprime p L₁ ∧ Nat.Coprime p L₂ ∧
      Nat.gcd L₁ L₂ = N ∧ Nat.lcm L₁ L₂ = N * q₁ * q₂ ∧
      Gamma1 L₁ ≤ Gamma1 N ∧ Gamma1 L₂ ≤ Gamma1 N ∧
      Gamma1 L₁ ⊔ Gamma1 L₂ = Gamma1 N ∧ Gamma1 L₁ ⊓ Gamma1 L₂ = Gamma1 (N * q₁ * q₂) ∧
      (-1 : SL(2, ℤ)) ∉ Gamma1 L₁ ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 L₂ ∧
      (∀ γ ∈ Gamma1 L₁, IsOfFinOrder γ → γ = 1) ∧ (∀ γ ∈ Gamma1 L₂, IsOfFinOrder γ → γ = 1) ∧
      (∀ z : ℍ, stabilizer (Gamma1 L₁) z = ⊥ ∧ stabilizer (Gamma1 L₂) z = ⊥) ∧
      (∀ z : ℍ, stabilizer ((Gamma1 L₁).map sl2zToPSL2R) z = ⊥ ∧
        stabilizer ((Gamma1 L₂).map sl2zToPSL2R) z = ⊥) := by
  intro L₁ L₂
  have hL₁_5 : 5 ≤ L₁ := le_trans hq₁_ge (Nat.le_mul_of_pos_left q₁ (by omega))
  have hL₂_5 : 5 ≤ L₂ := le_trans hq₂_ge (Nat.le_mul_of_pos_left q₂ (by omega))
  have hpL₁ : ¬ p ∣ L₁ := fun hd ↦ (hp.dvd_mul.mp hd).elim hpN fun h ↦
    hq₁_ndvd (((hq₁.dvd_iff_eq hp.ne_one).mp h) ▸ dvd_mul_right p N)
  have hpL₂ : ¬ p ∣ L₂ := fun hd ↦ (hp.dvd_mul.mp hd).elim hpN fun h ↦
    hq₂_ndvd (((hq₂.dvd_iff_eq hp.ne_one).mp h) ▸ dvd_mul_right p N)
  have hq_cop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hq_ne
  have hgcd : Nat.gcd L₁ L₂ = N := by rw [Nat.gcd_mul_left, hq_cop.gcd_eq_one, mul_one]
  have hlcm : Nat.lcm L₁ L₂ = N * q₁ * q₂ := by rw [Nat.lcm_mul_left, hq_cop.lcm_eq_mul, mul_assoc]
  have htf₁ := gamma1_isTorsionFree_of_four_le (by omega : 4 ≤ L₁)
  have htf₂ := gamma1_isTorsionFree_of_four_le (by omega : 4 ≤ L₂)
  exact ⟨hL₁_5, hL₂_5, hpL₁, hpL₂, hp.coprime_iff_not_dvd.mpr hpL₁,
    hp.coprime_iff_not_dvd.mpr hpL₂, hgcd, hlcm,
    Gamma1_le_Gamma1_of_dvd (dvd_mul_right N q₁), Gamma1_le_Gamma1_of_dvd (dvd_mul_right N q₂),
    by rw [← Gamma1_gcd_eq_sup, hgcd], by rw [← Gamma1_lcm_eq_inf, hlcm],
    htf₁.1, htf₂.1, htf₁.2.1, htf₂.2.1,
    fun z ↦ ⟨htf₁.2.2.1 z, htf₂.2.2.1 z⟩, fun z ↦ ⟨htf₁.2.2.2.1 z, htf₂.2.2.2.1 z⟩⟩

/-- **Existence of Coprime Fine-Level Auxiliary Primes**: for every prime $p$ and $N \ge 1$ with
$p \nmid N$, there exist primes $5 \le q_1 < q_2$ with $q_i \nmid p N$ giving fine torsion-free
levels $L_i = N q_i \ge 5$ with $p \nmid L_i$, $\gcd(L_1, L_2) = N$, and
$\Gamma_1(L_1) \sqcup \Gamma_1(L_2) = \Gamma_1(N)$. -/
theorem exists_two_auxPrimes_fineLevel {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) (hpN : ¬ p ∣ N) :
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ 5 ≤ q₁ ∧ 5 ≤ q₂ ∧
      ¬ q₁ ∣ p * N ∧ ¬ q₂ ∣ p * N ∧
      (let L₁ := N * q₁; let L₂ := N * q₂
       5 ≤ L₁ ∧ 5 ≤ L₂ ∧ ¬ p ∣ L₁ ∧ ¬ p ∣ L₂ ∧ Nat.Coprime p L₁ ∧ Nat.Coprime p L₂ ∧
         Nat.gcd L₁ L₂ = N ∧ Nat.lcm L₁ L₂ = N * q₁ * q₂ ∧
         Gamma1 L₁ ≤ Gamma1 N ∧ Gamma1 L₂ ≤ Gamma1 N ∧
         Gamma1 L₁ ⊔ Gamma1 L₂ = Gamma1 N ∧ Gamma1 L₁ ⊓ Gamma1 L₂ = Gamma1 (N * q₁ * q₂) ∧
         (-1 : SL(2, ℤ)) ∉ Gamma1 L₁ ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 L₂ ∧
         (∀ γ ∈ Gamma1 L₁, IsOfFinOrder γ → γ = 1) ∧ (∀ γ ∈ Gamma1 L₂, IsOfFinOrder γ → γ = 1) ∧
         (∀ z : ℍ, stabilizer (Gamma1 L₁) z = ⊥ ∧ stabilizer (Gamma1 L₂) z = ⊥) ∧
         (∀ z : ℍ, stabilizer ((Gamma1 L₁).map sl2zToPSL2R) z = ⊥ ∧
           stabilizer ((Gamma1 L₂).map sl2zToPSL2R) z = ⊥)) := by
  have hpN_pos : 0 < p * N := Nat.mul_pos hp.pos (by omega)
  obtain ⟨q₁, hq₁_ge, hq₁⟩ := Nat.exists_infinite_primes (max 5 (p * N + 1))
  obtain ⟨q₂, hq₂_ge, hq₂⟩ := Nat.exists_infinite_primes (q₁ + 1)
  have hq₁_gt : p * N < q₁ := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right 5 _).trans hq₁_ge)
  have hq₁_5 : 5 ≤ q₁ := (le_max_left 5 _).trans hq₁_ge
  have hq₁_ndvd : ¬ q₁ ∣ p * N := fun hd ↦ not_le_of_gt hq₁_gt (Nat.le_of_dvd hpN_pos hd)
  have hq₂_ndvd : ¬ q₂ ∣ p * N := fun hd ↦ not_le_of_gt
    (lt_trans hq₁_gt ((Nat.lt_succ_self q₁).trans_le hq₂_ge)) (Nat.le_of_dvd hpN_pos hd)
  exact ⟨q₁, q₂, hq₁, hq₂, by omega, hq₁_5, by omega, hq₁_ndvd, hq₂_ndvd,
    fineLevel_properties_of_auxPrimes hp hN hpN hq₁ hq₂ (by omega) hq₁_5 (by omega)
      hq₁_ndvd hq₂_ndvd⟩

end Gamma1TorsionFree

/-! ### 2. Unramified-Prime Coverage and Chebotarev Frobenius Polynomial Rigidity -/

section UnramifiedCoverageAndChebotarev

/-- **Unramified-Prime Coverage Lemma**: whenever $\gcd(L_1, L_2) = N$, every rational prime
$\ell \nmid p N$ avoids at least one of $p L_1$ and $p L_2$. -/
theorem not_dvd_left_or_right_of_gcd {p N L₁ L₂ ℓ : ℕ}
    (hgcd : Nat.gcd L₁ L₂ = N) (hℓ : ℓ.Prime) (hℓpN : ¬ ℓ ∣ p * N) :
    ¬ ℓ ∣ p * L₁ ∨ ¬ ℓ ∣ p * L₂ := by
  have hℓp : ¬ ℓ ∣ p := fun hd ↦ hℓpN (dvd_mul_of_dvd_left hd N)
  have hℓN : ¬ ℓ ∣ N := fun hd ↦ hℓpN (dvd_mul_of_dvd_right hd p)
  by_cases h1 : ℓ ∣ L₁
  · exact Or.inr fun hd2 ↦ hℓN (hgcd ▸ Nat.dvd_gcd h1 ((hℓ.dvd_mul.mp hd2).resolve_left hℓp))
  · exact Or.inl fun hd1 ↦ h1 ((hℓ.dvd_mul.mp hd1).resolve_left hℓp)

/-- **Exact Frobenius-Set Union and Intersection Law**: whenever $\gcd(L_1, L_2) = N$,
`goodArithFrobSet (p * N)` equals the exact union of `goodArithFrobSet (p * L₁)` and
`goodArithFrobSet (p * L₂)`, while `goodArithFrobSet (p * lcm L₁ L₂)` lies inside their
intersection. -/
theorem goodArithFrobSet_gcd_eq_union {p N L₁ L₂ : ℕ} (hgcd : Nat.gcd L₁ L₂ = N) :
    goodArithFrobSet (p * N) = goodArithFrobSet (p * L₁) ∪ goodArithFrobSet (p * L₂) ∧
      goodArithFrobSet (p * Nat.lcm L₁ L₂) ⊆
        goodArithFrobSet (p * L₁) ∩ goodArithFrobSet (p * L₂) := by
  refine ⟨Set.ext fun σ ↦ ⟨?_, ?_⟩, fun σ ⟨ℓ, hℓ, hℓM, Q, _, _, hσ⟩ ↦
    ⟨mem_goodArithFrobSet_of_isArithFrobAt hℓ
        (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_left L₁ L₂)))) Q hσ,
      mem_goodArithFrobSet_of_isArithFrobAt hℓ
        (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_right L₁ L₂)))) Q hσ⟩⟩
  · rintro ⟨ℓ, hℓ, hℓpN, Q, _, _, hσ⟩
    exact (not_dvd_left_or_right_of_gcd hgcd hℓ hℓpN).elim
      (fun h1 ↦ Or.inl (mem_goodArithFrobSet_of_isArithFrobAt hℓ h1 Q hσ))
      (fun h2 ↦ Or.inr (mem_goodArithFrobSet_of_isArithFrobAt hℓ h2 Q hσ))
  · rintro (⟨ℓ, hℓ, h1, Q, _, _, hσ⟩ | ⟨ℓ, hℓ, h2, Q, _, _, hσ⟩)
    · exact mem_goodArithFrobSet_of_isArithFrobAt hℓ
        (fun hd ↦ h1 (dvd_trans hd (mul_dvd_mul_left p (hgcd ▸ Nat.gcd_dvd_left L₁ L₂)))) Q hσ
    · exact mem_goodArithFrobSet_of_isArithFrobAt hℓ
        (fun hd ↦ h2 (dvd_trans hd (mul_dvd_mul_left p (hgcd ▸ Nat.gcd_dvd_right L₁ L₂)))) Q hσ

private lemma two_mul_det_eq_trace_sq_sub_trace_sq {A : Type*} [CommRing A]
    (M : Matrix (Fin 2) (Fin 2) A) : 2 * M.det = M.trace ^ 2 - (M ^ 2).trace := by
  simp only [Matrix.det_fin_two, Matrix.trace_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- **Chebotarev Global Trace, Determinant, and Characteristic-Polynomial Rigidity**: over a
Hausdorff topological commutative ring $A$ with injective multiplication by $2$, entrywise
continuous representations $\rho_1, \rho_2 : G_{\mathbb{Q}} \to \mathrm{GL}_2(A)$ agreeing on
Frobenius traces at primes $\ell \nmid p \cdot \mathrm{lcm}(L_1, L_2)$ have identical traces,
determinants, characteristic polynomials, and reverse characteristic polynomials on
$G_{\mathbb{Q}}$. -/
theorem chebotarev_trace_det_charpoly_eq_of_twoLevels {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (h2 : Function.Injective (fun x : A ↦ 2 * x))
    {p L₁ L₂ : ℕ} [NeZero p] [NeZero L₁] [NeZero L₂]
    {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) A}
    (hcont₁ : Continuous (fun σ ↦ (ρ₁ σ : Matrix (Fin 2) (Fin 2) A)))
    (hcont₂ : Continuous (fun σ ↦ (ρ₂ σ : Matrix (Fin 2) (Fin 2) A)))
    (hfrob : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * L₁ → ¬ ℓ ∣ p * L₂ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
        [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        ∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, IsArithFrobAt ℤ σ Q →
          (ρ₁ σ : Matrix (Fin 2) (Fin 2) A).trace = (ρ₂ σ : Matrix (Fin 2) (Fin 2) A).trace) :
    ∀ g : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ,
      (ρ₁ g : Matrix (Fin 2) (Fin 2) A).trace = (ρ₂ g : Matrix (Fin 2) (Fin 2) A).trace ∧
        (ρ₁ g : Matrix (Fin 2) (Fin 2) A).det = (ρ₂ g : Matrix (Fin 2) (Fin 2) A).det ∧
        (ρ₁ g : Matrix (Fin 2) (Fin 2) A).charpoly = (ρ₂ g : Matrix (Fin 2) (Fin 2) A).charpoly ∧
        reverseCharPoly (ρ₁ g : Matrix (Fin 2) (Fin 2) A) =
          reverseCharPoly (ρ₂ g : Matrix (Fin 2) (Fin 2) A) := by
  let M : ℕ := p * Nat.lcm L₁ L₂
  let _ : NeZero M := ⟨mul_ne_zero (NeZero.ne p) (Nat.lcm_ne_zero (NeZero.ne L₁) (NeZero.ne L₂))⟩
  have htr_all : ∀ g, (ρ₁ g : Matrix (Fin 2) (Fin 2) A).trace =
      (ρ₂ g : Matrix (Fin 2) (Fin 2) A).trace :=
    trace_eq_of_eqOn_goodArithFrobSet M hcont₁ hcont₂ fun σ ⟨ℓ, hℓ, hℓM, Q, _, _, hA⟩ ↦
      hfrob ℓ hℓ (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_left L₁ L₂))))
        (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_right L₁ L₂)))) Q σ hA
  intro g
  have htr := htr_all g
  have hdet : (ρ₁ g : Matrix (Fin 2) (Fin 2) A).det = (ρ₂ g : Matrix (Fin 2) (Fin 2) A).det := by
    apply h2; dsimp only
    rw [two_mul_det_eq_trace_sq_sub_trace_sq, two_mul_det_eq_trace_sq_sub_trace_sq, htr,
      ← Units.val_pow_eq_pow_val, ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow, htr_all (g ^ 2)]
  have hcp : (ρ₁ g : Matrix (Fin 2) (Fin 2) A).charpoly =
      (ρ₂ g : Matrix (Fin 2) (Fin 2) A).charpoly := by
    by_cases hA : Nontrivial A
    · rw [Matrix.charpoly_fin_two, Matrix.charpoly_fin_two, htr, hdet]
    · have _ : Subsingleton A := not_nontrivial_iff_subsingleton.mp hA; exact Subsingleton.elim _ _
  exact ⟨htr, hdet, hcp,
    by rw [reverseCharPoly_eq_trace_det, reverseCharPoly_eq_trace_det, htr, hdet]⟩

end UnramifiedCoverageAndChebotarev

/-! ### 3. Characteristic-Free `GL₂` Skolem–Noether, Burnside, and Brauer–Nesbitt Descent -/

section BrauerNesbittAndGaloisDescent

private def stdMatUnit (K : Type*) [Semiring K] (i j : Fin 2) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun r c ↦ if r = i ∧ c = j then 1 else 0

private lemma stdMatUnit_apply {K : Type*} [Semiring K] (i j r c : Fin 2) :
    stdMatUnit K i j r c = if r = i ∧ c = j then 1 else 0 := rfl

private lemma stdMatUnit_mul {K : Type*} [Semiring K] (i j k l : Fin 2) :
    stdMatUnit K i j * stdMatUnit K k l = if j = k then stdMatUnit K i l else 0 := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    fin_cases r <;> fin_cases c <;> simp [stdMatUnit]

private lemma stdMatUnit_mulVec_basis {K : Type*} [Semiring K] :
    (stdMatUnit K 0 0 *ᵥ ![1, 0] = ![1, 0] ∧ stdMatUnit K 0 1 *ᵥ ![1, 0] = 0 ∧
      stdMatUnit K 1 0 *ᵥ ![1, 0] = ![0, 1] ∧ stdMatUnit K 1 1 *ᵥ ![1, 0] = 0) ∧
    (stdMatUnit K 0 0 *ᵥ ![0, 1] = 0 ∧ stdMatUnit K 0 1 *ᵥ ![0, 1] = ![1, 0] ∧
      stdMatUnit K 1 0 *ᵥ ![0, 1] = 0 ∧ stdMatUnit K 1 1 *ᵥ ![0, 1] = ![0, 1]) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    exact funext (Fin.forall_fin_two.mpr ⟨by simp [stdMatUnit, Matrix.mulVec, dotProduct],
      by simp [stdMatUnit, Matrix.mulVec, dotProduct]⟩)

private lemma matrix_eq_sum_stdMatUnit {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K) :
    M = M 0 0 • stdMatUnit K 0 0 + M 0 1 • stdMatUnit K 0 1 +
      M 1 0 • stdMatUnit K 1 0 + M 1 1 • stdMatUnit K 1 1 := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [stdMatUnit]

private lemma trace_mul_stdMatUnit {K : Type*} [CommRing K] (M : Matrix (Fin 2) (Fin 2) K)
    (i j : Fin 2) : (M * stdMatUnit K j i).trace = M i j := by
  rw [Matrix.trace_fin_two]; fin_cases i <;> fin_cases j <;> simp [stdMatUnit, Matrix.mul_apply]

private lemma exists_nonzero_mulVec_zero_of_det_zero {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) (hdet : M.det = 0) :
    ∃ x : Fin 2 → K, x ≠ 0 ∧ M *ᵥ x = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h0 : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0
  · refine ⟨![-M 0 1, M 0 0], fun hz ↦ h0.elim (fun h ↦ h (congr_fun hz 1))
      (fun h ↦ h (neg_eq_zero.mp (congr_fun hz 0))), funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]; linear_combination hdet
  · push Not at h0
    by_cases h1 : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0
    · refine ⟨![-M 1 1, M 1 0], fun hz ↦ h1.elim (fun h ↦ h (congr_fun hz 1))
        (fun h ↦ h (neg_eq_zero.mp (congr_fun hz 0))), funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]; ring
    · push Not at h1
      refine ⟨![1, 0], fun hz ↦ one_ne_zero (congr_fun hz 0),
        funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩ <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]

/-- **Skolem–Noether Theorem for $M_2(K)$ (characteristic-free)**: every $K$-algebra automorphism
of `Matrix (Fin 2) (Fin 2) K` over any field $K$ is inner conjugation by an explicit
$P \in \mathrm{GL}_2(K)$. -/
theorem exists_gl2_conj_of_algEquiv_matrixFinTwo {K : Type*} [Field K]
    (Φ : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) :
    ∃ P : GL (Fin 2) K, ∀ M : Matrix (Fin 2) (Fin 2) K,
      Φ M = (P : Matrix (Fin 2) (Fin 2) K) * M *
        ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
  let e : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) K := fun i j ↦ Φ (stdMatUnit K i j)
  have he_mul : ∀ i j k l : Fin 2, e i j * e k l = if j = k then e i l else 0 := fun i j k l ↦ by
    dsimp only [e]; rw [← map_mul, stdMatUnit_mul]; split_ifs <;> simp
  have he00_ne : e 0 0 ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun (congr_fun (Φ.injective (h0.trans (map_zero Φ).symm)) 0) 0
    simp [stdMatUnit] at h1
  obtain ⟨j₀, hv0_ne⟩ : ∃ j₀ : Fin 2, (fun i ↦ e 0 0 i j₀) ≠ 0 := by
    by_contra hno; push Not at hno
    exact he00_ne (Matrix.ext fun i j ↦ congr_fun (hno j) i)
  let v₀ : Fin 2 → K := fun i ↦ e 0 0 i j₀
  let v₁ : Fin 2 → K := e 1 0 *ᵥ v₀
  have h00_v0 : e 0 0 *ᵥ v₀ = v₀ := by
    ext i; simpa [v₀, Matrix.mulVec, Matrix.mul_apply] using
      congr_fun (congr_fun (by simpa using he_mul 0 0 0 0 : e 0 0 * e 0 0 = e 0 0) i) j₀
  have h00_v1 : e 0 0 *ᵥ v₁ = 0 := by
    rw [Matrix.mulVec_mulVec, he_mul 0 0 1 0, ite_eq_right Fin.zero_ne_one, Matrix.zero_mulVec]
  have h01_v0 : e 0 1 *ᵥ v₀ = 0 := by
    rw [← h00_v0, Matrix.mulVec_mulVec, he_mul 0 1 0 0, ite_eq_right Fin.zero_ne_one.symm,
      Matrix.zero_mulVec]
  have h01_v1 : e 0 1 *ᵥ v₁ = v₀ := by
    rw [Matrix.mulVec_mulVec, he_mul 0 1 1 0, ite_eq_left rfl, h00_v0]
  have h10_v1 : e 1 0 *ᵥ v₁ = 0 := by
    rw [Matrix.mulVec_mulVec, he_mul 1 0 1 0, ite_eq_right Fin.zero_ne_one, Matrix.zero_mulVec]
  have h11_v0 : e 1 1 *ᵥ v₀ = 0 := by
    rw [← h00_v0, Matrix.mulVec_mulVec, he_mul 1 1 0 0, ite_eq_right Fin.zero_ne_one.symm,
      Matrix.zero_mulVec]
  have h11_v1 : e 1 1 *ᵥ v₁ = v₁ := by rw [Matrix.mulVec_mulVec, he_mul 1 1 1 0, ite_eq_left rfl]
  let Pm : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![v₀ 0, v₁ 0], ![v₀ 1, v₁ 1]]
  have hPm_mulVec : ∀ x : Fin 2 → K, Pm *ᵥ x = x 0 • v₀ + x 1 • v₁ := fun x ↦
    funext (Fin.forall_fin_two.mpr ⟨by simp [Pm, Matrix.mulVec, dotProduct, mul_comm],
      by simp [Pm, Matrix.mulVec, dotProduct, mul_comm]⟩)
  have hPm_det : Pm.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨x, hx_ne, hker⟩ := exists_nonzero_mulVec_zero_of_det_zero Pm hdet0
    rw [hPm_mulVec] at hker
    have hx0 : x 0 = 0 := (smul_eq_zero.mp (by
      have h1 := congrArg (e 0 0 *ᵥ ·) hker
      rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h00_v0, h00_v1, smul_zero,
        add_zero, Matrix.mulVec_zero] at h1)).resolve_right hv0_ne
    have hx1 : x 1 = 0 := (smul_eq_zero.mp (by
      have h1 := congrArg (e 0 1 *ᵥ ·) hker
      rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h01_v0, h01_v1, smul_zero,
        zero_add, Matrix.mulVec_zero] at h1)).resolve_right hv0_ne
    exact hx_ne (funext (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩))
  let P : GL (Fin 2) K := Matrix.nonsingInvUnit Pm hPm_det.isUnit
  have hPm_comm : ∀ i j : Fin 2, e i j * Pm = Pm * stdMatUnit K i j := by
    have hPm_e0 : Pm *ᵥ ![1, 0] = v₀ := by simp [hPm_mulVec]
    have hPm_e1 : Pm *ᵥ ![0, 1] = v₁ := by simp [hPm_mulVec]
    obtain ⟨⟨hu00, hu01, hu10, hu11⟩, ⟨hw00, hw01, hw10, hw11⟩⟩ := stdMatUnit_mulVec_basis (K := K)
    have mk : ∀ {i j : Fin 2}, e i j *ᵥ v₀ = Pm *ᵥ (stdMatUnit K i j *ᵥ ![1, 0]) →
        e i j *ᵥ v₁ = Pm *ᵥ (stdMatUnit K i j *ᵥ ![0, 1]) →
        e i j * Pm = Pm * stdMatUnit K i j := fun {i j} h0 h1 ↦ by
      have h0' : (e i j * Pm) *ᵥ ![1, 0] = (Pm * stdMatUnit K i j) *ᵥ ![1, 0] := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPm_e0, h0]
      have h1' : (e i j * Pm) *ᵥ ![0, 1] = (Pm * stdMatUnit K i j) *ᵥ ![0, 1] := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPm_e1, h1]
      refine matrix_fin2_ext ?_ ?_ ?_ ?_
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0' 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h1' 0
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h0' 1
      · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun h1' 1
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr
      ⟨mk (by rw [hu00, hPm_e0, h00_v0]) (by rw [hw00, Matrix.mulVec_zero, h00_v1]),
       mk (by rw [hu01, Matrix.mulVec_zero, h01_v0]) (by rw [hw01, hPm_e0, h01_v1])⟩,
      Fin.forall_fin_two.mpr
      ⟨mk (by rw [hu10, hPm_e1]) (by rw [hw10, Matrix.mulVec_zero, h10_v1]),
       mk (by rw [hu11, Matrix.mulVec_zero, h11_v0]) (by rw [hw11, hPm_e1, h11_v1])⟩⟩
  refine ⟨P, fun M ↦ ?_⟩
  have hmul : Φ M * Pm = Pm * M := by
    conv_lhs => rw [matrix_eq_sum_stdMatUnit M]
    conv_rhs => rw [matrix_eq_sum_stdMatUnit M]
    simp only [map_add, map_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
    change M 0 0 • (e 0 0 * Pm) + M 0 1 • (e 0 1 * Pm) + M 1 0 • (e 1 0 * Pm) +
        M 1 1 • (e 1 1 * Pm) = _
    rw [hPm_comm 0 0, hPm_comm 0 1, hPm_comm 1 0, hPm_comm 1 1]
  calc Φ M = (Φ M * (P : Matrix (Fin 2) (Fin 2) K)) *
        ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    _ = (P : Matrix (Fin 2) (Fin 2) K) * M *
        ((P⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) := by
          change (Φ M * Pm) * _ = _; rw [hmul]; rfl

private lemma rankOne_factor_of_ne_zero_of_det_zero {F : Type*} [Field F]
    {R : Matrix (Fin 2) (Fin 2) F} (hR : R ≠ 0) (hdet : R.det = 0) :
    ∃ (v₀ α₀ : Fin 2 → F), v₀ ≠ 0 ∧ α₀ ≠ 0 ∧ ∀ i j : Fin 2, R i j = v₀ i * α₀ j := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h00 : R 0 0 ≠ 0
  · refine ⟨![1, R 1 0 / R 0 0], ![R 0 0, R 0 1], fun h ↦ one_ne_zero (congr_fun h 0),
      fun h ↦ h00 (congr_fun h 0), fun i j ↦ ?_⟩
    revert i j
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (div_mul_cancel₀ (R 1 0) h00).symm
    · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [h00]; linear_combination hdet
  · push Not at h00
    by_cases h01 : R 0 1 ≠ 0
    · have h10 : R 1 0 = 0 := by
        rw [h00, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left h01
      refine ⟨![1, R 1 1 / R 0 1], ![0, R 0 1], fun h ↦ one_ne_zero (congr_fun h 0),
        fun h ↦ h01 (congr_fun h 1), fun i j ↦ ?_⟩
      revert i j
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp [h00], by simp⟩,
        Fin.forall_fin_two.mpr ⟨by simp [h10], ?_⟩⟩
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact (div_mul_cancel₀ (R 1 1) h01).symm
    · push Not at h01
      refine ⟨![0, 1], ![R 1 0, R 1 1], fun h ↦ one_ne_zero (congr_fun h 1),
        fun h1 ↦ hR (matrix_fin2_ext h00 h01 (congr_fun h1 0) (congr_fun h1 1)), fun i j ↦ ?_⟩
      revert i j
      refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨by simp [h00], by simp [h01]⟩,
        Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩

private lemma rankOne_sandwich_eq_stdMatUnit {F : Type*} [CommRing F]
    {v₀ v₁ α₀ α₁ : Fin 2 → F} {R B₁ C₁ : Matrix (Fin 2) (Fin 2) F}
    (hR : ∀ i j, R i j = v₀ i * α₀ j) (hv₁ : v₁ = B₁ *ᵥ v₀) (hα₁ : α₁ = C₁ᵀ *ᵥ α₀) :
    let Pm : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![v₀ 0, v₁ 0], ![v₀ 1, v₁ 1]]
    let Qm : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![α₀ 0, α₀ 1], ![α₁ 0, α₁ 1]]
    R = Pm * stdMatUnit F 0 0 * Qm ∧
      R * C₁ = Pm * stdMatUnit F 0 1 * Qm ∧
      B₁ * R = Pm * stdMatUnit F 1 0 * Qm ∧
      B₁ * R * C₁ = Pm * stdMatUnit F 1 1 * Qm := by
  intro Pm Qm
  have hentry : ∀ (A D : Matrix (Fin 2) (Fin 2) F) (i j : Fin 2),
      (A * R * D) i j = (A *ᵥ v₀) i * (Dᵀ *ᵥ α₀) j := fun A D i j ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct,
      Fin.sum_univ_two, hR]
    ring
  have hsand : ∀ (a b i j : Fin 2), (Pm * stdMatUnit F a b * Qm) i j =
      (if a = 0 then v₀ i else v₁ i) * (if b = 0 then α₀ j else α₁ j) := fun a b i j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> simp [Pm, Qm, stdMatUnit_apply]
  refine ⟨Matrix.ext fun i j ↦ by rw [hR, hsand]; simp,
    Matrix.ext fun i j ↦ by
      have h := hentry 1 C₁ i j
      rw [Matrix.one_mul, Matrix.one_mulVec, ← hα₁] at h; rw [h, hsand]; simp,
    Matrix.ext fun i j ↦ by
      have h := hentry B₁ 1 i j
      rw [Matrix.mul_one, Matrix.transpose_one, Matrix.one_mulVec, ← hv₁] at h
      rw [h, hsand]; simp,
    Matrix.ext fun i j ↦ by rw [hentry B₁ C₁, ← hv₁, ← hα₁, hsand]; simp⟩

/-- **Characteristic-Free $2 \times 2$ Burnside Full-Span Theorem**: for any group $G$, any field
$K$, and any absolutely irreducible representation $\rho : G \to \mathrm{GL}_2(K)$, the $K$-linear
span of $\rho(G)$ is the entire matrix algebra $M_2(K)$. -/
theorem span_range_eq_top_of_isAbsIrreducible {G : Type*} [Group G] {K : Type*} [Field K]
    (ρ : G →* GL (Fin 2) K)
    (hirr : Matrix.GeneralLinearGroup.IsAbsIrreducibleOnSubgroup ⊤ ρ) :
    Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤ := by
  let F := AlgebraicClosure K
  let σF : G →* GL (Fin 2) F := (Matrix.GeneralLinearGroup.map (algebraMap K F)).comp ρ
  let SF : Submodule F (Matrix (Fin 2) (Fin 2) F) :=
    Submodule.span F (Set.range fun g : G ↦ (σF g : Matrix (Fin 2) (Fin 2) F))
  have hmul_SF : ∀ X ∈ SF, ∀ Y ∈ SF, X * Y ∈ SF := fun X hX ↦
    Submodule.span_induction (p := fun A _ ↦ ∀ Y ∈ SF, A * Y ∈ SF)
      (by rintro _ ⟨g, rfl⟩ Y hY
          refine Submodule.span_induction
            (p := fun B _ ↦ (σF g : Matrix (Fin 2) (Fin 2) F) * B ∈ SF)
            (by rintro _ ⟨h, rfl⟩; rw [← Units.val_mul, ← map_mul]
                exact Submodule.subset_span ⟨g * h, rfl⟩)
            (by simp [SF.zero_mem])
            (fun _ _ _ _ hA hB ↦ by rw [Matrix.mul_add]; exact SF.add_mem hA hB)
            (fun c _ _ hA ↦ by rw [Matrix.mul_smul]; exact SF.smul_mem c hA) hY)
      (fun _ _ ↦ by simp [SF.zero_mem])
      (fun _ _ _ _ hA hB Y hY ↦ by rw [Matrix.add_mul]; exact SF.add_mem (hA Y hY) (hB Y hY))
      (fun c _ _ hA Y hY ↦ by rw [Matrix.smul_mul]; exact SF.smul_mem c (hA Y hY)) hX
  have hone_SF : (1 : Matrix (Fin 2) (Fin 2) F) ∈ SF :=
    (show (σF 1 : Matrix (Fin 2) (Fin 2) F) = 1 by simp) ▸ Submodule.subset_span ⟨1, rfl⟩
  have hnonscal : ∃ g₀ : G, ¬ Matrix.GeneralLinearGroup.IsScalarGL2 (σF g₀) := by
    by_contra hscal; push Not at hscal
    refine hirr F (Submodule.span F ({![1, 0]} : Set (Fin 2 → F)))
      (finrank_span_singleton fun h ↦ one_ne_zero (congr_fun h 0)) fun g _ v hv ↦ ?_
    obtain ⟨u, hu⟩ := hscal g
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hmat : ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K F)) = (u : F) • 1 := by
      have hu' : ((ρ g : Matrix (Fin 2) (Fin 2) K).map (algebraMap K F)) =
          Matrix.scalar (Fin 2) (u : F) := hu
      rw [hu', Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact Submodule.mem_span_singleton.mpr
      ⟨(u : F) * c, by rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]⟩
  obtain ⟨g₀, hg₀⟩ := hnonscal
  let A₀ : Matrix (Fin 2) (Fin 2) F := σF g₀
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root A₀.charpoly (by
    rw [Polynomial.degree_eq_natDegree A₀.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; norm_num)
  let R : Matrix (Fin 2) (Fin 2) F := A₀ - μ • 1
  have hR_mem : R ∈ SF := SF.sub_mem (Submodule.subset_span ⟨g₀, rfl⟩) (SF.smul_mem μ hone_SF)
  have hR_ne : R ≠ 0 := fun h0 ↦ by
    have hA : A₀ = μ • 1 := sub_eq_zero.mp h0
    have hμ_ne : μ ≠ 0 := fun hμ0 ↦ by
      have h1 : A₀.det * (((σF g₀)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 := by
        rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
      rw [hA, hμ0, zero_smul, Matrix.det_zero, zero_mul] at h1; exact zero_ne_one h1
    refine hg₀ ⟨Units.mk0 μ hμ_ne, ?_⟩
    change A₀ = Matrix.scalar (Fin 2) μ
    rw [hA, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  have hR_det : R.det = 0 := by
    have hev' : μ ^ 2 - A₀.trace * μ + A₀.det = 0 := by
      simpa [Matrix.charpoly_fin_two] using (hμ : Polynomial.eval μ A₀.charpoly = 0)
    rw [Matrix.det_fin_two]
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm),
      mul_one, mul_zero, sub_zero]
    linear_combination hev' + μ * Matrix.trace_fin_two A₀ - Matrix.det_fin_two A₀
  obtain ⟨v₀, α₀, hv₀_ne, hα₀_ne, hR_eq⟩ := rankOne_factor_of_ne_zero_of_det_zero hR_ne hR_det
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : G, (σF g₁ : Matrix (Fin 2) (Fin 2) F) *ᵥ v₀ ∉
      Submodule.span F ({v₀} : Set (Fin 2 → F)) := by
    by_contra hinv; push Not at hinv
    refine hirr F (Submodule.span F ({v₀} : Set (Fin 2 → F))) (finrank_span_singleton hv₀_ne)
      fun g _ v hv ↦ ?_
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c (hinv g)
  let v₁ : Fin 2 → F := (σF g₁ : Matrix (Fin 2) (Fin 2) F) *ᵥ v₀
  let Pm : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![v₀ 0, v₁ 0], ![v₀ 1, v₁ 1]]
  have hPm_det : Pm.det ≠ 0 := fun hdet0 ↦ by
    obtain ⟨x, hx_ne, hker⟩ := exists_nonzero_mulVec_zero_of_det_zero Pm hdet0
    have hlin : x 0 • v₀ + x 1 • v₁ = 0 := funext (Fin.forall_fin_two.mpr
      ⟨by simpa [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congr_fun hker 0,
       by simpa [Pm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using congr_fun hker 1⟩)
    have hx1 : x 1 ≠ 0 := fun hx10 ↦ by
      rw [hx10, zero_smul, add_zero] at hlin
      exact hx_ne (funext (Fin.forall_fin_two.mpr
        ⟨(smul_eq_zero.mp hlin).resolve_right hv₀_ne, hx10⟩))
    have h1 : x 1 • v₁ = (-x 0) • v₀ := by
      rw [_root_.neg_smul]; exact eq_neg_of_add_eq_zero_right hlin
    exact hg₁ (Submodule.mem_span_singleton.mpr ⟨-(x 1)⁻¹ * x 0, (calc
      v₁ = (x 1)⁻¹ • (x 1 • v₁) := by rw [smul_smul, inv_mul_cancel₀ hx1, one_smul]
      _ = (x 1)⁻¹ • ((-x 0) • v₀) := by rw [h1]
      _ = (-(x 1)⁻¹ * x 0) • v₀ := by rw [smul_smul]; ring_nf).symm⟩)
  let u₀ : Fin 2 → F := ![-α₀ 1, α₀ 0]
  have hu₀_ne : u₀ ≠ 0 := fun hz ↦
    hα₀_ne (funext (Fin.forall_fin_two.mpr ⟨congr_fun hz 1, neg_eq_zero.mp (congr_fun hz 0)⟩))
  obtain ⟨g₂, hg₂⟩ : ∃ g₂ : G, dotProduct α₀ ((σF g₂ : Matrix (Fin 2) (Fin 2) F) *ᵥ u₀) ≠ 0 := by
    by_contra hker; push Not at hker
    refine hirr F (Submodule.span F ({u₀} : Set (Fin 2 → F))) (finrank_span_singleton hu₀_ne)
      fun g _ v hv ↦ ?_
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [Matrix.mulVec_smul]; refine Submodule.smul_mem _ c ?_
    let w : Fin 2 → F := (σF g : Matrix (Fin 2) (Fin 2) F) *ᵥ u₀
    have hdot : α₀ 0 * w 0 + α₀ 1 * w 1 = 0 := by
      simpa [w, dotProduct, Fin.sum_univ_two] using hker g
    rw [Submodule.mem_span_singleton]; change ∃ r : F, r • u₀ = w
    by_cases hα0 : α₀ 0 ≠ 0
    · refine ⟨w 1 / α₀ 0, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp only [u₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        field_simp [hα0]; linear_combination -hdot
      · simp only [u₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact div_mul_cancel₀ (w 1) hα0
    · push Not at hα0
      have hα1 : α₀ 1 ≠ 0 := fun h1 ↦ hα₀_ne (funext (Fin.forall_fin_two.mpr ⟨hα0, h1⟩))
      have hw1 : w 1 = 0 := (mul_eq_zero.mp (by simpa [hα0] using hdot)).resolve_left hα1
      refine ⟨-(w 0 / α₀ 1), funext (Fin.forall_fin_two.mpr ⟨?_, by simp [u₀, hα0, hw1]⟩)⟩
      simp only [u₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, neg_mul, mul_neg, neg_neg]
      exact div_mul_cancel₀ (w 0) hα1
  let α₁ : Fin 2 → F := (σF g₂ : Matrix (Fin 2) (Fin 2) F)ᵀ *ᵥ α₀
  let Qm : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![α₀ 0, α₀ 1], ![α₁ 0, α₁ 1]]
  have hQm_det : Qm.det ≠ 0 := (show Qm.det =
      dotProduct α₀ ((σF g₂ : Matrix (Fin 2) (Fin 2) F) *ᵥ u₀) by
    rw [Matrix.det_fin_two]
    simp only [Qm, α₁, u₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two]
    ring).symm ▸ hg₂
  obtain ⟨hs00, hs01, hs10, hs11⟩ := rankOne_sandwich_eq_stdMatUnit hR_eq (hv₁ := rfl) (hα₁ := rfl)
  have hSF_top : SF = ⊤ := eq_top_iff.mpr fun M _ ↦ by
    let P : GL (Fin 2) F := Matrix.nonsingInvUnit Pm hPm_det.isUnit
    let Q : GL (Fin 2) F := Matrix.nonsingInvUnit Qm hQm_det.isUnit
    let W : Matrix (Fin 2) (Fin 2) F :=
      ((P⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * M *
        ((Q⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    have hM_eq : M = Pm * W * Qm := by
      change M = (P : Matrix (Fin 2) (Fin 2) F) * W * (Q : Matrix (Fin 2) (Fin 2) F)
      dsimp only [W]
      rw [← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) F),
        ← Matrix.mul_assoc (P : Matrix (Fin 2) (Fin 2) F), ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul, Matrix.mul_assoc M, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.mul_one]
    have h01 : R * (σF g₂ : Matrix (Fin 2) (Fin 2) F) ∈ SF :=
      hmul_SF R hR_mem _ (Submodule.subset_span ⟨g₂, rfl⟩)
    have h10 : (σF g₁ : Matrix (Fin 2) (Fin 2) F) * R ∈ SF :=
      hmul_SF _ (Submodule.subset_span ⟨g₁, rfl⟩) R hR_mem
    have h11 : (σF g₁ : Matrix (Fin 2) (Fin 2) F) * R * (σF g₂ : Matrix (Fin 2) (Fin 2) F) ∈ SF :=
      hmul_SF _ h10 _ (Submodule.subset_span ⟨g₂, rfl⟩)
    rw [hM_eq, matrix_eq_sum_stdMatUnit W]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hs00, ← hs01, ← hs10, ← hs11]
    exact SF.add_mem (SF.add_mem (SF.add_mem (SF.smul_mem _ hR_mem) (SF.smul_mem _ h01))
      (SF.smul_mem _ h10)) (SF.smul_mem _ h11)
  obtain ⟨π, hπ_left⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K F)
    (LinearMap.ker_eq_bot.mpr (algebraMap K F).injective)
  let SK := Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K))
  let πM : Matrix (Fin 2) (Fin 2) F → Matrix (Fin 2) (Fin 2) K := fun X i j ↦ π (X i j)
  have hind : ∀ X ∈ SF, ∀ c : F, πM (c • X) ∈ SK := fun X hX ↦
    Submodule.span_induction (p := fun Y _ ↦ ∀ c : F, πM (c • Y) ∈ SK)
      (by rintro _ ⟨g, rfl⟩ c
          have hEq : πM (c • (σF g : Matrix (Fin 2) (Fin 2) F)) =
              π c • (ρ g : Matrix (Fin 2) (Fin 2) K) := Matrix.ext fun i j ↦ by
            change π (c * algebraMap K F ((ρ g : Matrix (Fin 2) (Fin 2) K) i j)) =
              π c * (ρ g : Matrix (Fin 2) (Fin 2) K) i j
            rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
          rw [hEq]; exact SK.smul_mem (π c) (Submodule.subset_span ⟨g, rfl⟩))
      (fun c ↦ by
        rw [show πM (c • (0 : Matrix (Fin 2) (Fin 2) F)) = 0 by ext i j; simp [πM]]
        exact SK.zero_mem)
      (fun A B _ _ hA hB c ↦ by
        rw [show πM (c • (A + B)) = πM (c • A) + πM (c • B) by
          ext i j; change π (c * (A i j + B i j)) = π (c * A i j) + π (c * B i j)
          rw [mul_add, map_add]]
        exact SK.add_mem (hA c) (hB c))
      (fun d _ _ hA c ↦ by rw [smul_smul]; exact hA (c * d)) hX
  refine eq_top_iff.mpr fun M _ ↦ ?_
  have hmem := hind (M.map (algebraMap K F)) (hSF_top ▸ Submodule.mem_top) 1
  rwa [show πM ((1 : F) • M.map (algebraMap K F)) = M by
    ext i j; simp only [πM, one_smul, Matrix.map_apply]
    exact LinearMap.congr_fun hπ_left (M i j)] at hmem

/-- **Characteristic-Free $2$-Dimensional Brauer–Nesbitt Conjugacy Theorem**: over any field $K$
(including characteristic $2$), if two representations $\rho_1, \rho_2 : G \to \mathrm{GL}_2(K)$
have identical traces on $G$ and $\rho_1$ is absolutely irreducible, then $\rho_2$ is also
absolutely irreducible, $\rho_1$ and $\rho_2$ are conjugate by an explicit $P \in \mathrm{GL}_2(K)$,
their kernels coincide (`ρ₁.ker = ρ₂.ker`), and their determinants agree on all of $G$. -/
theorem brauer_nesbitt_gl2_conj_of_trace_eq {G : Type*} [Group G] {K : Type*} [Field K]
    (ρ₁ ρ₂ : G →* GL (Fin 2) K)
    (hirr₁ : IsAbsIrreducibleOnSubgroup ⊤ ρ₁)
    (htr : ∀ g : G, (ρ₁ g : Matrix (Fin 2) (Fin 2) K).trace =
      (ρ₂ g : Matrix (Fin 2) (Fin 2) K).trace) :
    IsAbsIrreducibleOnSubgroup ⊤ ρ₂ ∧
      (∃ P : GL (Fin 2) K, ∀ g : G, conjRep P ρ₁ g = ρ₂ g) ∧
      ρ₁.ker = ρ₂.ker ∧
      (∀ g : G, (ρ₁ g : Matrix (Fin 2) (Fin 2) K).det =
        (ρ₂ g : Matrix (Fin 2) (Fin 2) K).det) := by
  have hirr₂ : IsAbsIrreducibleOnSubgroup ⊤ ρ₂ := by
    rw [isAbsIrreducibleOnSubgroup_top_iff_exists_commutator_trace_ne] at hirr₁ ⊢
    obtain ⟨x, g, h, hne⟩ := hirr₁
    exact ⟨x, g, h, by rw [← htr, ← htr]; exact hne⟩
  let φ₁ : MonoidAlgebra K G →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    MonoidAlgebra.lift (R := K) (M := G) (A := Matrix (Fin 2) (Fin 2) K)
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp ρ₁)
  let φ₂ : MonoidAlgebra K G →ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    MonoidAlgebra.lift (R := K) (M := G) (A := Matrix (Fin 2) (Fin 2) K)
      ((Units.coeHom (Matrix (Fin 2) (Fin 2) K)).comp ρ₂)
  have hφ₁_of : ∀ g, φ₁ (MonoidAlgebra.of K G g) = (ρ₁ g : Matrix (Fin 2) (Fin 2) K) := by
    intro g; simp [φ₁]
  have hφ₂_of : ∀ g, φ₂ (MonoidAlgebra.of K G g) = (ρ₂ g : Matrix (Fin 2) (Fin 2) K) := by
    intro g; simp [φ₂]
  have mkSurj : ∀ (ρ : G →* GL (Fin 2) K) (φ : MonoidAlgebra K G →ₐ[K] Matrix (Fin 2) (Fin 2) K),
      (∀ g, φ (MonoidAlgebra.of K G g) = (ρ g : Matrix (Fin 2) (Fin 2) K)) →
      Submodule.span K (Set.range fun g : G ↦ (ρ g : Matrix (Fin 2) (Fin 2) K)) = ⊤ →
      Function.Surjective φ := fun ρ φ hof hsp M ↦
    Submodule.span_induction (p := fun X _ ↦ ∃ x, φ x = X)
      (by rintro _ ⟨g, rfl⟩; exact ⟨MonoidAlgebra.of K G g, hof g⟩) ⟨0, map_zero φ⟩
      (by rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add φ x y⟩)
      (by rintro c _ _ ⟨x, rfl⟩; exact ⟨c • x, map_smul φ c x⟩) (hsp ▸ Submodule.mem_top)
  have hsurj₁ := mkSurj ρ₁ φ₁ hφ₁_of (span_range_eq_top_of_isAbsIrreducible ρ₁ hirr₁)
  have hsurj₂ := mkSurj ρ₂ φ₂ hφ₂_of (span_range_eq_top_of_isAbsIrreducible ρ₂ hirr₂)
  have htr_alg : ∀ x : MonoidAlgebra K G, (φ₁ x).trace = (φ₂ x).trace := fun x ↦ by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, Matrix.trace_add, Matrix.trace_add, ha, hb]
    | single g c =>
      rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.of K G g by
            rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one],
        map_smul, map_smul, Matrix.trace_smul, Matrix.trace_smul, hφ₁_of, hφ₂_of, htr g]
  have kerImp : ∀ (ψ₁ ψ₂ : MonoidAlgebra K G →ₐ[K] Matrix (Fin 2) (Fin 2) K),
      Function.Surjective ψ₂ → (∀ z, (ψ₁ z).trace = (ψ₂ z).trace) →
      ∀ x, ψ₁ x = 0 → ψ₂ x = 0 := fun ψ₁ ψ₂ hs ht x hx ↦ Matrix.ext fun i j ↦ by
    obtain ⟨y, hy⟩ := hs (stdMatUnit K j i)
    have h0 : (ψ₂ x * stdMatUnit K j i).trace = 0 := by
      rw [← hy, ← map_mul, ← ht, map_mul, hx, Matrix.zero_mul, Matrix.trace_zero]
    rwa [trace_mul_stdMatUnit] at h0
  have hwell₁ : ∀ {x y : MonoidAlgebra K G}, φ₁ x = φ₁ y → φ₂ x = φ₂ y := fun {x y} hxy ↦
    sub_eq_zero.mp (by
      rw [← map_sub]; exact kerImp φ₁ φ₂ hsurj₂ htr_alg (x - y) (by rw [map_sub, hxy, sub_self]))
  have hwell₂ : ∀ {x y : MonoidAlgebra K G}, φ₂ x = φ₂ y → φ₁ x = φ₁ y := fun {x y} hxy ↦
    sub_eq_zero.mp (by
      rw [← map_sub]
      exact kerImp φ₂ φ₁ hsurj₁ (fun z ↦ (htr_alg z).symm) (x - y) (by rw [map_sub, hxy, sub_self]))
  let Φ : Matrix (Fin 2) (Fin 2) K ≃ₐ[K] Matrix (Fin 2) (Fin 2) K :=
    { toFun := fun M ↦ φ₂ (hsurj₁ M).choose
      invFun := fun M ↦ φ₁ (hsurj₂ M).choose
      left_inv := fun M ↦ (hwell₂ (hsurj₂ _).choose_spec).trans (hsurj₁ M).choose_spec
      right_inv := fun M ↦ (hwell₁ (hsurj₁ _).choose_spec).trans (hsurj₂ M).choose_spec
      map_mul' := fun M N ↦ (hwell₁ (by
        rw [map_mul, (hsurj₁ _).choose_spec, (hsurj₁ M).choose_spec,
          (hsurj₁ N).choose_spec])).trans (map_mul φ₂ _ _)
      map_add' := fun M N ↦ (hwell₁ (by
        rw [map_add, (hsurj₁ _).choose_spec, (hsurj₁ M).choose_spec,
          (hsurj₁ N).choose_spec])).trans (map_add φ₂ _ _)
      commutes' := fun c ↦
        (hwell₁ (by rw [(hsurj₁ _).choose_spec, AlgHom.commutes])).trans (AlgHom.commutes φ₂ c) }
  obtain ⟨P, hP⟩ := exists_gl2_conj_of_algEquiv_matrixFinTwo Φ
  have hconj : ∀ g : G, conjRep P ρ₁ g = ρ₂ g := fun g ↦ Units.ext <| by
    rw [conjRep_apply, Units.val_mul, Units.val_mul]
    exact (hP _).symm.trans ((hwell₁ (by rw [(hsurj₁ _).choose_spec, hφ₁_of])).trans (hφ₂_of g))
  have hker_grp : ρ₁.ker = ρ₂.ker := by
    ext g; simp only [MonoidHom.mem_ker]
    refine ⟨fun hg ↦ by rw [← hconj g, conjRep_apply, hg, mul_one, mul_inv_cancel], fun hg ↦ ?_⟩
    simpa [mul_assoc] using congrArg (fun u ↦ P⁻¹ * u * P)
      (show P * ρ₁ g * P⁻¹ = 1 by rw [← conjRep_apply, hconj g, hg])
  exact ⟨hirr₂, ⟨P, hconj⟩, hker_grp, fun g ↦ by rw [← hconj g, det_conjRep_apply]⟩

/-- **Two-Auxiliary-Prime Chebotarev–Brauer–Nesbitt Galois Level Descent Theorem**: over any
Hausdorff topological field $K$, two continuous representations $\rho_1, \rho_2 : G_{\mathbb{Q}} \to
\mathrm{GL}_2(K)$ ($\rho_1$ absolutely irreducible) unramified outside $p L_1, p L_2$ with matching
Frobenius traces $a_\ell$ and determinants $d_\ell$ are $\mathrm{GL}_2(K)$-conjugate with equal
kernels, unramified at every prime $\ell \nmid p N$ ($N = \gcd(L_1, L_2)$), and match both
$X^2 - a_\ell X + d_\ell$ and $1 - a_\ell X + d_\ell X^2$. -/
theorem twoAuxPrime_galois_level_descent {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    {p N L₁ L₂ : ℕ} [NeZero p] [NeZero L₁] [NeZero L₂] (hgcd : Nat.gcd L₁ L₂ = N)
    {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) K}
    (hcont₁ : Continuous (fun σ ↦ (ρ₁ σ : Matrix (Fin 2) (Fin 2) K)))
    (hcont₂ : Continuous (fun σ ↦ (ρ₂ σ : Matrix (Fin 2) (Fin 2) K)))
    (hirr₁ : IsAbsIrreducibleOnSubgroup ⊤ ρ₁) (a d : ℕ → K)
    (hfrob₁ : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * L₁ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₁.ker ∧
          ∀ σ, IsArithFrobAt ℤ σ Q →
            (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
              (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ)
    (hfrob₂ : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * L₂ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₂.ker ∧
          ∀ σ, IsArithFrobAt ℤ σ Q →
            (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
              (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ) :
    IsAbsIrreducibleOnSubgroup ⊤ ρ₂ ∧
      (∃ P : GL (Fin 2) K, ∀ g, conjRep P ρ₁ g = ρ₂ g) ∧ ρ₁.ker = ρ₂.ker ∧
      (∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * N →
        ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
          Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₁.ker ∧
            Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₂.ker ∧
            ∀ σ, IsArithFrobAt ℤ σ Q →
              (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
                (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ ∧
                (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).charpoly = X ^ 2 - C (a ℓ) * X + C (d ℓ) ∧
                reverseCharPoly (ρ₁ σ : Matrix (Fin 2) (Fin 2) K) =
                  1 - C (a ℓ) * X + C (d ℓ) * X ^ 2) := by
  let M : ℕ := p * Nat.lcm L₁ L₂
  let _ : NeZero M := ⟨mul_ne_zero (NeZero.ne p) (Nat.lcm_ne_zero (NeZero.ne L₁) (NeZero.ne L₂))⟩
  have htr_all : ∀ g, (ρ₁ g : Matrix (Fin 2) (Fin 2) K).trace =
      (ρ₂ g : Matrix (Fin 2) (Fin 2) K).trace :=
    trace_eq_of_eqOn_goodArithFrobSet M hcont₁ hcont₂ fun σ ⟨ℓ, hℓ, hℓM, Q, _, _, hA⟩ ↦
      ((hfrob₁ ℓ hℓ (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_left L₁ L₂))))
          Q).2 σ hA).1.trans
        ((hfrob₂ ℓ hℓ (fun hd ↦ hℓM (dvd_trans hd (mul_dvd_mul_left p (Nat.dvd_lcm_right L₁ L₂))))
          Q).2 σ hA).1.symm
  obtain ⟨hirr₂, ⟨P, hconj⟩, hker_eq, hdet_all⟩ :=
    brauer_nesbitt_gl2_conj_of_trace_eq ρ₁ ρ₂ hirr₁ htr_all
  refine ⟨hirr₂, ⟨P, hconj⟩, hker_eq, fun ℓ hℓ hℓpN Q _ _ ↦ ?_⟩
  rcases not_dvd_left_or_right_of_gcd hgcd hℓ hℓpN with h1 | h2
  · obtain ⟨hin₁, hf₁⟩ := hfrob₁ ℓ hℓ h1 Q
    refine ⟨hin₁, hker_eq ▸ hin₁, fun σ hσ ↦ ?_⟩
    obtain ⟨htr, hdt⟩ := hf₁ σ hσ
    exact ⟨htr, hdt, by rw [Matrix.charpoly_fin_two, htr, hdt],
      by rw [reverseCharPoly_eq_trace_det, htr, hdt]⟩
  · obtain ⟨hin₂, hf₂⟩ := hfrob₂ ℓ hℓ h2 Q
    refine ⟨hker_eq.symm ▸ hin₂, hin₂, fun σ hσ ↦ ?_⟩
    obtain ⟨htr₂, hdt₂⟩ := hf₂ σ hσ
    have htr₁ : (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ := (htr_all σ).trans htr₂
    have hdt₁ : (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ := (hdet_all σ).trans hdt₂
    exact ⟨htr₁, hdt₁, by rw [Matrix.charpoly_fin_two, htr₁, hdt₁],
      by rw [reverseCharPoly_eq_trace_det, htr₁, hdt₁]⟩

/-- **Global Determinant and Total-Oddness Descent Corollary**: if the Frobenius determinants
$d_\ell$ agree on `goodArithFrobSet (p * N)` with a continuous odd character $\eta : G_{\mathbb{Q}}
\to K^\times$, then $\det \rho_1 = \det \rho_2 = \eta$ and both representations are totally odd. -/
theorem twoAuxPrime_galois_level_descent_odd {K : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T2Space K]
    {p N L₁ L₂ : ℕ} [NeZero p] [NeZero N] [NeZero L₁] [NeZero L₂] (hgcd : Nat.gcd L₁ L₂ = N)
    {ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) K}
    (hcont₁ : Continuous (fun σ ↦ (ρ₁ σ : Matrix (Fin 2) (Fin 2) K)))
    (hcont₂ : Continuous (fun σ ↦ (ρ₂ σ : Matrix (Fin 2) (Fin 2) K)))
    (hirr₁ : IsAbsIrreducibleOnSubgroup ⊤ ρ₁) (a d : ℕ → K)
    (hfrob₁ : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * L₁ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₁.ker ∧
          ∀ σ, IsArithFrobAt ℤ σ Q →
            (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
              (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ)
    (hfrob₂ : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * L₂ →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₂.ker ∧
          ∀ σ, IsArithFrobAt ℤ σ Q →
            (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
              (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ)
    {η : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* Kˣ}
    (hcont_η : Continuous (fun σ ↦ (η σ : K)))
    (hη_frob : ∀ (ℓ : ℕ), ℓ.Prime → ¬ ℓ ∣ p * N →
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
        ∀ σ, IsArithFrobAt ℤ σ Q → (η σ : K) = d ℓ)
    (hη_odd : ∀ c, AlgebraicClosure.IsArchimedeanConj c → (η c : K) = -1) :
    (∀ g, (ρ₁ g : Matrix (Fin 2) (Fin 2) K).det = (η g : K)) ∧
      (∀ g, (ρ₂ g : Matrix (Fin 2) (Fin 2) K).det = (η g : K)) ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ₁ ∧
      IsTotallyOddRep (Subtype.val : {c // AlgebraicClosure.IsArchimedeanConj c} → _) ρ₂ := by
  let _ : NeZero (p * N) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne N)⟩
  obtain ⟨_, ⟨P, hconj⟩, _, hdesc⟩ :=
    twoAuxPrime_galois_level_descent hgcd hcont₁ hcont₂ hirr₁ a d hfrob₁ hfrob₂
  obtain ⟨_, hdet₁, hodd₁⟩ := chebotarev_det_and_oddness_of_goodArithFrob (p * N) hcont₁ hcont_η
    (fun σ ⟨ℓ, hℓ, hℓpN, Q, _, _, hA⟩ ↦
      ((hdesc ℓ hℓ hℓpN Q).2.2 σ hA).2.1.trans (hη_frob ℓ hℓ hℓpN Q σ hA).symm) hη_odd
  have hdet₂ : ∀ g, (ρ₂ g : Matrix (Fin 2) (Fin 2) K).det = (η g : K) := fun g ↦ by
    rw [← hconj g, det_conjRep_apply]; exact hdet₁ g
  exact ⟨hdet₁, hdet₂, hodd₁, fun ⟨c, hc⟩ ↦ (hdet₂ c).trans (hη_odd c hc)⟩

end BrauerNesbittAndGaloisDescent

/-! ### 4. Crystalline Local $p$-Adic Hodge and Bloch–Kato Orthogonality Descent to Level $N$ -/

section CrystallineAndBlochKatoDescent

/-- **Fine-Level-to-Base-Level Crystalline Saito Operator Descent**: for any good prime $p$,
weight $k \ge 2$, levels $L_1, L_2, N$, and matching local Hecke data $(a_p, \chi_p)$ over any
field $K$, the crystalline Saito Frobenius operators at $L_1, L_2, N$ are all Saito-compatible and
share the same characteristic polynomial, reverse Euler polynomial $1 - a_p X + \chi_p p^{k-1} X^2$,
and twisted determinants $\det(I_2 - s \varphi) = 1 - a_p s + \chi_p p^{k-1} s^2$. -/
theorem crystallineSaitoFrobOperator_level_descent {K : Type*} [Field K]
    {p N L₁ L₂ k : ℕ} (hk : 2 ≤ k) (a_p χ_p : K) (F₁ F₂ : SaitoFrobOperator K)
    (hF₁_p : F₁.goodPrime = p) (hF₁_L : F₁.conductorMod = L₁) (hF₁_w : F₁.hodgeShift = k - 1)
    (hF₁_a : F₁.heckeEigenval = a_p) (hF₁_χ : F₁.nebentypusVal = χ_p)
    (hF₁_saito : IsSaitoCompatible F₁)
    (hF₂_p : F₂.goodPrime = p) (hF₂_L : F₂.conductorMod = L₂) (hF₂_w : F₂.hodgeShift = k - 1)
    (hF₂_a : F₂.heckeEigenval = a_p) (hF₂_χ : F₂.nebentypusVal = χ_p)
    (hF₂_saito : IsSaitoCompatible F₂) :
    let S₁ := crystallineSaitoFrobOperator p L₁ k a_p χ_p
    let S₂ := crystallineSaitoFrobOperator p L₂ k a_p χ_p
    let S_N := crystallineSaitoFrobOperator p N k a_p χ_p
    IsSaitoCompatible S₁ ∧ IsSaitoCompatible S₂ ∧ IsSaitoCompatible S_N ∧
      F₁.conductorMod = L₁ ∧ F₂.conductorMod = L₂ ∧
      F₁.frobEndo.charpoly = S_N.frobEndo.charpoly ∧ F₂.frobEndo.charpoly = S_N.frobEndo.charpoly ∧
      reverseCharPoly F₁.frobEndo = heckeEulerPoly S_N ∧
      reverseCharPoly F₂.frobEndo = heckeEulerPoly S_N ∧
      reverseCharPoly S_N.frobEndo = heckeEulerPoly S_N ∧
      ∀ s : K, (1 - s • F₁.frobEndo).det = 1 - a_p * s + χ_p * (p : K) ^ (k - 1) * s ^ 2 ∧
        (1 - s • F₂.frobEndo).det = 1 - a_p * s + χ_p * (p : K) ^ (k - 1) * s ^ 2 := by
  intro S₁ S₂ S_N
  have hinv := crystallineFrobMat_invariants k (p : K) a_p χ_p
  have hhw : 1 ≤ k - 1 := by omega
  have hS_N : IsSaitoCompatible S_N := ⟨hhw, hinv.1, hinv.2.1⟩
  have htr₁ : F₁.frobEndo.trace = a_p := hF₁_saito.2.1.trans hF₁_a
  have hdt₁ : F₁.frobEndo.det = χ_p * (p : K) ^ (k - 1) := by
    rw [hF₁_saito.2.2, hF₁_χ, hF₁_p, hF₁_w]
  have htr₂ : F₂.frobEndo.trace = a_p := hF₂_saito.2.1.trans hF₂_a
  have hdt₂ : F₂.frobEndo.det = χ_p * (p : K) ^ (k - 1) := by
    rw [hF₂_saito.2.2, hF₂_χ, hF₂_p, hF₂_w]
  have hdet_twist : ∀ (M : Matrix (Fin 2) (Fin 2) K) (s : K),
      M.trace = a_p → M.det = χ_p * (p : K) ^ (k - 1) →
      (1 - s • M).det = 1 - a_p * s + χ_p * (p : K) ^ (k - 1) * s ^ 2 := fun M s hMtr hMdt ↦ by
    rw [Matrix.trace_fin_two] at hMtr; rw [Matrix.det_fin_two] at hMdt; rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 from Fin.zero_ne_one),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm)]
    linear_combination -s * hMtr + s ^ 2 * hMdt
  exact ⟨⟨hhw, hinv.1, hinv.2.1⟩, ⟨hhw, hinv.1, hinv.2.1⟩, hS_N, hF₁_L, hF₂_L,
    by rw [Matrix.charpoly_fin_two, htr₁, hdt₁]; exact hinv.2.2.symm,
    by rw [Matrix.charpoly_fin_two, htr₂, hdt₂]; exact hinv.2.2.symm,
    by rw [reverseCharPoly_eq_trace_det, htr₁, hdt₁]; rfl,
    by rw [reverseCharPoly_eq_trace_det, htr₂, hdt₂]; rfl,
    by rw [reverseCharPoly_eq_trace_det, hS_N.2.1, hS_N.2.2]; rfl,
    fun s ↦ ⟨hdet_twist F₁.frobEndo s htr₁ hdt₁, hdet_twist F₂.frobEndo s htr₂ hdt₂⟩⟩

/-- **Master Two-Auxiliary-Prime Fine-Level Descent Theorem**: for every prime $p$, $N \ge 1$ with
$p \nmid N$ (including stacky levels $N = 1, 2, 3$), weight $k \ge 2$, $a_p \in \mathbb{Z}_p$
(all slopes $v_p(a_p) \ge 0$), $\chi_p \in \mathbb{Z}_p^\times$, and Weil group data over
$\mathbb{Q}_p$: constructs primes $5 \le q_1 < q_2$ ($q_i \nmid p N$) with torsion-free levels
$L_i = N q_i \ge 5$, $\gcd(L_1, L_2) = N$, and $\Gamma_1(L_1) \sqcup \Gamma_1(L_2) = \Gamma_1(N)$;
descends Galois conjugacy, unramifiedness, and Frobenius polynomials at all $\ell \nmid p N$; and
descends strongly divisible lattices, Hodge–Tate weights $\{0, k - 1\}$, Fontaine–Laffaille range,
injective Breuil–Kisin Frobenius, zero Artin conductor, Saito compatibility, and Bloch–Kato local
orthogonality unconditionally to level $N$. -/
theorem twoAuxPrime_fineLevel_descent
    {p N k : ℕ} [hp : Fact p.Prime] (hN : 1 ≤ N) (hpN : ¬ p ∣ N) (hk : 2 ≤ k)
    {W : Type*} [Group W] (ν : W →* ℚ_[p]ˣ) (I : Subgroup W) (F : RamificationFiltration I)
    (deg : W →* Multiplicative ℤ) (hdegI : ∀ σ ∈ I, deg σ = 1)
    {frob : W} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ))
    (a_p : ℤ_[p]) {χ_p : ℤ_[p]} (hχ : IsUnit χ_p) :
    have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hχQ : (χ_p : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr fun h0 ↦ by
      have h1 := PadicInt.isUnit_iff.mp hχ; simp [h0] at h1
    let L_lat := crystallineStronglyDivisibleLattice k a_p χ_p hχ
    let H_fil := ordinaryHodgeFiltration ℚ_[p] k
    let M_kis := crystallineKisinModule (RingHom.id ℤ_[p]) (p : ℤ_[p]) k a_p hχ.unit
    let R_wd := crystallineWDRep ν deg k (p_val := (p : ℚ_[p])) (a_p := (a_p : ℚ_[p]))
      (χ_p := (χ_p : ℚ_[p])) hpQ hχQ
    let S_N := crystallineSaitoFrobOperator p N k (a_p : ℚ_[p]) (χ_p : ℚ_[p])
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ < q₂ ∧ 5 ≤ q₁ ∧ 5 ≤ q₂ ∧ ¬ q₁ ∣ p * N ∧ ¬ q₂ ∣ p * N ∧
      (let L₁ := N * q₁; let L₂ := N * q₂
       5 ≤ L₁ ∧ 5 ≤ L₂ ∧ ¬ p ∣ L₁ ∧ ¬ p ∣ L₂ ∧ Nat.gcd L₁ L₂ = N ∧
         Gamma1 L₁ ⊔ Gamma1 L₂ = Gamma1 N ∧
         (-1 : SL(2, ℤ)) ∉ Gamma1 L₁ ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 L₂ ∧
         (∀ γ ∈ Gamma1 L₁, IsOfFinOrder γ → γ = 1) ∧ (∀ γ ∈ Gamma1 L₂, IsOfFinOrder γ → γ = 1) ∧
         (∀ z : ℍ, stabilizer (Gamma1 L₁) z = ⊥ ∧ stabilizer (Gamma1 L₂) z = ⊥) ∧
         (∀ (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]
             (ρ₁ ρ₂ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) K),
             Continuous (fun σ ↦ (ρ₁ σ : Matrix (Fin 2) (Fin 2) K)) →
             Continuous (fun σ ↦ (ρ₂ σ : Matrix (Fin 2) (Fin 2) K)) →
             IsAbsIrreducibleOnSubgroup ⊤ ρ₁ → ∀ (a d : ℕ → K),
             (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ p * L₁ →
               ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
                 [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
                 Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₁.ker ∧
                   ∀ σ, IsArithFrobAt ℤ σ Q →
                     (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
                       (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ) →
             (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ p * L₂ →
               ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
                 [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
                 Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₂.ker ∧
                   ∀ σ, IsArithFrobAt ℤ σ Q →
                     (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).trace = a ℓ ∧
                       (ρ₂ σ : Matrix (Fin 2) (Fin 2) K).det = d ℓ) →
             (∃ P : GL (Fin 2) K, ∀ g, conjRep P ρ₁ g = ρ₂ g) ∧ ρ₁.ker = ρ₂.ker ∧
               ∀ ℓ, ℓ.Prime → ¬ ℓ ∣ p * N →
                 ∀ (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
                   [Q.LiesOver (Ideal.span {(ℓ : ℤ)})],
                   Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤ ρ₁.ker ∧
                     ∀ σ, IsArithFrobAt ℤ σ Q →
                       (ρ₁ σ : Matrix (Fin 2) (Fin 2) K).charpoly = X ^ 2 - C (a ℓ) * X + C (d ℓ) ∧
                       reverseCharPoly (ρ₁ σ : Matrix (Fin 2) (Fin 2) K) =
                         1 - C (a ℓ) * X + C (d ℓ) * X ^ 2)) ∧
      (L_lat.frobMatrix.charpoly = goodOrdinaryHeckePoly k a_p χ_p ∧
        L_lat.frobMatrix.det.valuation = k - 1 ∧
        H_fil.hodgeMult 0 = 1 ∧ H_fil.hodgeMult ((k : ℤ) - 1) = 1 ∧
        (k ≤ p - 1 → H_fil.InFontaineLaffailleRange p) ∧ Function.Injective M_kis.linFrob ∧
        R_wd.wdArtinConductor F = 0 ∧ IsSaitoCompatible S_N ∧
        reverseCharPoly S_N.frobEndo = heckeEulerPoly S_N ∧
        (∀ (s a_pDual χ_pDual sDual : ℚ_[p])
            (heul : 1 - (a_p : ℚ_[p]) * s + (χ_p : ℚ_[p]) * (p : ℚ_[p]) ^ (k - 1) * s ^ 2 ≠ 0)
            (heulDual :
              1 - a_pDual * sDual + χ_pDual * (p : ℚ_[p]) ^ (k - 1) * sDual ^ 2 ≠ 0),
          let φ := s • crystallineFrobMat k (p : ℚ_[p]) (a_p : ℚ_[p]) (χ_p : ℚ_[p])
          let φDual := sDual • crystallineFrobMat k (p : ℚ_[p]) a_pDual χ_pDual
          have hdet : (1 - φ).det ≠ 0 := by rw [det_one_sub_smul_crystallineFrobMat]; exact heul
          have hdetDual : (1 - φDual).det ≠ 0 := by
            rw [det_one_sub_smul_crystallineFrobMat]; exact heulDual
          let D := nonExceptionalBlochKatoDuality φ φDual hdet hdetDual
          D.prim.blochKatoE = D.prim.blochKatoF ∧ D.prim.blochKatoF = D.prim.blochKatoG ∧
            Module.finrank ℚ_[p] D.prim.blochKatoF = 1 ∧
            pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
            pairingOrthLeft D.tatePairing D.dual.blochKatoF = D.prim.blochKatoF ∧
            Function.Bijective D.dualExp)) := by
  intro hpQ hχQ L_lat H_fil M_kis R_wd S_N
  obtain ⟨q₁, q₂, hq₁, hq₂, hq_lt, hq₁_5, hq₂_5, hq₁_ndvd, hq₂_ndvd, hfine⟩ :=
    exists_two_auxPrimes_fineLevel hp.out hN hpN
  obtain ⟨hL₁_5, hL₂_5, hpL₁, hpL₂, _, _, hgcd, _, _, _, hsup, _, hneg₁, hneg₂,
    htf₁, htf₂, hstab, _⟩ := hfine
  have hufs := unconditional_fontaine_saito_all_slopes ν I F deg hdegI hfrob (N := N) hk a_p hχ
  have hbk := (unconditional_blochKato_comparison_all_slopes ℚ_[p]).1
  refine ⟨q₁, q₂, hq₁, hq₂, hq_lt, hq₁_5, hq₂_5, hq₁_ndvd, hq₂_ndvd,
    ⟨hL₁_5, hL₂_5, hpL₁, hpL₂, hgcd, hsup, hneg₁, hneg₂, htf₁, htf₂, hstab, ?_⟩,
    ⟨hufs.1.1, hufs.1.2.1, hufs.1.2.2.1, hufs.1.2.2.2.1, hufs.1.2.2.2.2.1, hufs.1.2.2.2.2.2.1,
      hufs.1.2.2.2.2.2.2.1, hufs.1.2.2.2.2.2.2.2.1, hufs.1.2.2.2.2.2.2.2.2,
      fun s a_pDual χ_pDual sDual heul heulDual ↦
        hbk k (p : ℚ_[p]) (a_p : ℚ_[p]) (χ_p : ℚ_[p]) s a_pDual χ_pDual sDual heul heulDual⟩⟩
  intro K _ _ _ _ ρ₁ ρ₂ hcont₁ hcont₂ hirr₁ a d hf₁ hf₂
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : NeZero (N * q₁) := ⟨by omega⟩
  let _ : NeZero (N * q₂) := ⟨by omega⟩
  obtain ⟨_, hconj, hker, hdesc⟩ :=
    twoAuxPrime_galois_level_descent hgcd hcont₁ hcont₂ hirr₁ a d hf₁ hf₂
  exact ⟨hconj, hker, fun ℓ hℓ hℓpN Q _ _ ↦
    ⟨(hdesc ℓ hℓ hℓpN Q).1, fun σ hσ ↦
      ⟨((hdesc ℓ hℓ hℓpN Q).2.2 σ hσ).2.2.1, ((hdesc ℓ hℓ hℓpN Q).2.2 σ hσ).2.2.2⟩⟩⟩

end CrystallineAndBlochKatoDescent

/-! ### 5. Closed $0$-Binder Ground Realizations ($N = 1, 2, 3$; $p = 2, 3, 5$; $k = 2, 4$) -/

section StackyGroundRealizations

/-- Canonical good-prime crystalline Bloch–Kato duality instance at weight $k$, rational prime
$p_{\mathrm{val}}$, eigenvalue $a_p$, trivial Nebentypus ($\chi_p = 1$), and twist $s = 1$. -/
@[expose] def goodPrimeBlochKatoDuality (k : ℕ) (p_val a_p : ℚ)
    (heul : (1 : ℚ) - a_p * 1 + 1 * p_val ^ (k - 1) * 1 ^ 2 ≠ 0) :
    BlochKatoDuality ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ)
      (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ) :=
  nonExceptionalBlochKatoDuality
    ((1 : ℚ) • crystallineFrobMat k p_val a_p 1)
    ((1 : ℚ) • crystallineFrobMat k p_val a_p 1)
    (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul)
    (by rw [det_one_sub_smul_crystallineFrobMat]; exact heul)

private lemma goodPrime_crystalline_descent_spec {p N k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (a_p : ℤ) (heul : (1 : ℚ) - (a_p : ℚ) * 1 + 1 * (p : ℚ) ^ (k - 1) * 1 ^ 2 ≠ 0) :
    let D := goodPrimeBlochKatoDuality k (p : ℚ) (a_p : ℚ) heul
    (crystallineStronglyDivisibleLattice (p := p) k (a_p : ℤ_[p]) 1
        isUnit_one).frobMatrix.det.valuation = k - 1 ∧
      (ordinaryHodgeFiltration ℚ_[p] k).hodgeMult 0 = 1 ∧
      (ordinaryHodgeFiltration ℚ_[p] k).hodgeMult ((k : ℤ) - 1) = 1 ∧
      IsSaitoCompatible (crystallineSaitoFrobOperator p N k (a_p : ℚ) 1) ∧
      Module.finrank ℚ D.prim.blochKatoF = 1 ∧
      PadicHodge.pairingOrthRight D.tatePairing D.prim.blochKatoF = D.dual.blochKatoF ∧
      Function.Bijective D.dualExp := by
  intro D
  have hL := crystallineStronglyDivisibleLattice_invariants (p := p) k (a_p : ℤ_[p]) 1 isUnit_one
  have hH := ordinaryHodgeFiltration_weights ℚ_[p] hk
  have hinv := crystallineFrobMat_invariants k (p : ℚ) (a_p : ℚ) 1
  have hhw : 1 ≤ k - 1 := by omega
  have hbk := nonOrdinary_blochKato_duality_of_euler_ne_zero (K := ℚ) (k := k)
    (p : ℚ) (a_p : ℚ) 1 1 (a_p : ℚ) 1 1 heul heul
  exact ⟨hL.2.2.2, hH.2.1, hH.2.2.1, ⟨hhw, hinv.1, hinv.2.1⟩,
    hbk.2.2.1, hbk.2.2.2.1, hbk.2.2.2.2.2⟩

private lemma auxFinePair_spec {p N q₁ q₂ : ℕ}
    (h : p.Prime ∧ 1 ≤ N ∧ ¬ p ∣ N ∧ q₁.Prime ∧ q₂.Prime ∧ q₁ ≠ q₂ ∧ 5 ≤ q₁ ∧ 5 ≤ q₂ ∧
      ¬ q₁ ∣ p * N ∧ ¬ q₂ ∣ p * N) :
    Gamma1 (N * q₁) ⊔ Gamma1 (N * q₂) = Gamma1 N ∧
      (-1 : SL(2, ℤ)) ∉ Gamma1 (N * q₁) ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 (N * q₂) ∧
      (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ p * N → ¬ ℓ ∣ p * (N * q₁) ∨ ¬ ℓ ∣ p * (N * q₂)) := by
  obtain ⟨hp, hN, hpN, hq₁, hq₂, hne, h5₁, h5₂, hd₁, hd₂⟩ := h
  have hf := fineLevel_properties_of_auxPrimes hp hN hpN hq₁ hq₂ hne h5₁ h5₂ hd₁ hd₂
  exact ⟨hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun ℓ hℓ h ↦ not_dvd_left_or_right_of_gcd hf.2.2.2.2.2.2.1 hℓ h⟩

/-- **Closed Ground Realization 1 (Stacky vs. Fine-Level Sharpness for $N = 1, 2, 3$)**:
certifies with zero external hypotheses that $\Gamma_1(1)$, $\Gamma_1(2)$, and $\Gamma_1(3)$ fail
torsion-freeness with elliptic counts $(\varepsilon_2, \varepsilon_3) = (1, 1), (1, 0), (0, 1)$,
whereas every auxiliary level $L \in \{5, 7, 10, 14, 15, 21, 22, 33\}$ for
$(N, p) \in \{1, 2, 3\} \times \{2, 3, 5\}$ ($p \nmid N$) is torsion-free with
$-I \notin \Gamma_1(L)$ and $\varepsilon_2 = \varepsilon_3 = 0$. -/
theorem stackyLevels_torsion_and_elliptic_sharpness_realization :
    (¬ ∀ γ ∈ Gamma1 1, IsOfFinOrder γ → γ = 1) ∧
      (¬ ∀ γ ∈ Gamma1 2, IsOfFinOrder γ → γ = 1) ∧
      (¬ ∀ γ ∈ Gamma1 3, IsOfFinOrder γ → γ = 1) ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 1).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2} = 1 ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 1).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3} = 1 ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 2).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 2} = 1 ∧
      Nat.card {q : orbitRel.Quotient ((Gamma1 3).map sl2zToPSL2R) ℍ //
        cardStabilizerOnOrbit q = 3} = 1 ∧
      (∀ L ∈ ({5, 7, 10, 14, 15, 21, 22, 33} : Finset ℕ),
        (-1 : SL(2, ℤ)) ∉ Gamma1 L ∧ (∀ γ ∈ Gamma1 L, IsOfFinOrder γ → γ = 1) ∧
          Nat.card {q : orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
            cardStabilizerOnOrbit q = 2} = 0 ∧
          Nat.card {q : orbitRel.Quotient ((Gamma1 L).map sl2zToPSL2R) ℍ //
            cardStabilizerOnOrbit q = 3} = 0) := by
  refine ⟨fun h ↦ by have := (gamma1_torsionFree_iff_four_le (L := 1) (by decide)).mp h; omega,
    fun h ↦ by have := (gamma1_torsionFree_iff_four_le (L := 2) (by decide)).mp h; omega,
    fun h ↦ by have := (gamma1_torsionFree_iff_four_le (L := 3) (by decide)).mp h; omega,
    by rw [card_orderTwoElliptic_Gamma1]; decide, by rw [card_orderThreeElliptic_Gamma1]; decide,
    by rw [card_orderTwoElliptic_Gamma1]; decide, by rw [card_orderThreeElliptic_Gamma1]; decide,
    fun L hL ↦ ?_⟩
  have htf := gamma1_isTorsionFree_of_four_le (by fin_cases hL <;> decide : 4 ≤ L)
  exact ⟨htf.1, htf.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2⟩

/-- **Closed Ground Realization 2 (Stacky Level $N = 1$ at $p = 2, 3, 5$ and Weights $k = 2, 4$)**:
certifies full two-auxiliary-prime fine-level descent for $N = 1$ across $p \in \{2, 3, 5\}$ and
$k \in \{2, 4\}$ with zero external hypotheses, using $(L_1, L_2) = (5, 7)$ at $p \in \{2, 3\}$ and
$(7, 11)$ at $p = 5$. -/
theorem stackyLevelOne_descent_p2_p3_p5_realization :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e22 : (1 : ℚ) - (1 : ℤ) * 1 + 1 * (2 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e24 : (1 : ℚ) - (2 : ℤ) * 1 + 1 * (2 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e32 : (1 : ℚ) - (0 : ℤ) * 1 + 1 * (3 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e34 : (1 : ℚ) - (2 : ℤ) * 1 + 1 * (3 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e52 : (1 : ℚ) - (2 : ℤ) * 1 + 1 * (5 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e54 : (1 : ℚ) - (5 : ℤ) * 1 + 1 * (5 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    let D22 := goodPrimeBlochKatoDuality 2 2 (1 : ℤ) e22
    let D24 := goodPrimeBlochKatoDuality 4 2 (2 : ℤ) e24
    let D32 := goodPrimeBlochKatoDuality 2 3 (0 : ℤ) e32
    let D34 := goodPrimeBlochKatoDuality 4 3 (2 : ℤ) e34
    let D52 := goodPrimeBlochKatoDuality 2 5 (2 : ℤ) e52
    let D54 := goodPrimeBlochKatoDuality 4 5 (5 : ℤ) e54
    let lat := fun (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ) ↦
      crystallineStronglyDivisibleLattice (p := p) k a 1 isUnit_one
    (Gamma1 5 ⊔ Gamma1 7 = Gamma1 1 ∧ Gamma1 7 ⊔ Gamma1 11 = Gamma1 1 ∧
        (-1 : SL(2, ℤ)) ∉ Gamma1 5 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 7 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 11 ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 2 * 1 → ¬ ℓ ∣ 2 * 5 ∨ ¬ ℓ ∣ 2 * 7) ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 3 * 1 → ¬ ℓ ∣ 3 * 5 ∨ ¬ ℓ ∣ 3 * 7) ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 5 * 1 → ¬ ℓ ∣ 5 * 7 ∨ ¬ ℓ ∣ 5 * 11)) ∧
      ((lat 2 2 1).frobMatrix.det.valuation = 1 ∧ (lat 2 4 2).frobMatrix.det.valuation = 3 ∧
        (ordinaryHodgeFiltration ℚ_[2] 2).hodgeMult 1 = 1 ∧
        (ordinaryHodgeFiltration ℚ_[2] 4).hodgeMult 3 = 1 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 2 1 2 ((1 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 2 1 4 ((2 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D22.tatePairing D22.prim.blochKatoF = D22.dual.blochKatoF ∧
        Function.Bijective D22.dualExp ∧
        pairingOrthRight D24.tatePairing D24.prim.blochKatoF = D24.dual.blochKatoF ∧
        Function.Bijective D24.dualExp) ∧
      ((lat 3 2 0).frobMatrix.det.valuation = 1 ∧ (lat 3 4 2).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 1 2 ((0 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 1 4 ((2 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D32.tatePairing D32.prim.blochKatoF = D32.dual.blochKatoF ∧
        Function.Bijective D32.dualExp ∧
        pairingOrthRight D34.tatePairing D34.prim.blochKatoF = D34.dual.blochKatoF ∧
        Function.Bijective D34.dualExp) ∧
      ((ordinaryHodgeFiltration ℚ_[5] 2).InFontaineLaffailleRange 5 ∧
        (ordinaryHodgeFiltration ℚ_[5] 4).InFontaineLaffailleRange 5 ∧
        (lat 5 2 2).frobMatrix.det.valuation = 1 ∧ (lat 5 4 5).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 1 2 ((2 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 1 4 ((5 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D52.tatePairing D52.prim.blochKatoF = D52.dual.blochKatoF ∧
        Function.Bijective D52.dualExp ∧
        pairingOrthRight D54.tatePairing D54.prim.blochKatoF = D54.dual.blochKatoF ∧
        Function.Bijective D54.dualExp) := by
  intro _ _ _ e22 e24 e32 e34 e52 e54 D22 D24 D32 D34 D52 D54 lat
  have a2 := auxFinePair_spec (p := 2) (N := 1) (q₁ := 5) (q₂ := 7) (by decide)
  have a3 := auxFinePair_spec (p := 3) (N := 1) (q₁ := 5) (q₂ := 7) (by decide)
  have a5 := auxFinePair_spec (p := 5) (N := 1) (q₁ := 7) (q₂ := 11) (by decide)
  have g22 := goodPrime_crystalline_descent_spec (p := 2) (N := 1) (k := 2) (by decide) 1 e22
  have g24 := goodPrime_crystalline_descent_spec (p := 2) (N := 1) (k := 4) (by decide) 2 e24
  have g32 := goodPrime_crystalline_descent_spec (p := 3) (N := 1) (k := 2) (by decide) 0 e32
  have g34 := goodPrime_crystalline_descent_spec (p := 3) (N := 1) (k := 4) (by decide) 2 e34
  have g52 := goodPrime_crystalline_descent_spec (p := 5) (N := 1) (k := 2) (by decide) 2 e52
  have g54 := goodPrime_crystalline_descent_spec (p := 5) (N := 1) (k := 4) (by decide) 5 e54
  exact ⟨⟨by simpa using a2.1, by simpa using a5.1, by simpa using a2.2.1, by simpa using a2.2.2.1,
      by simpa using a5.2.2.1, by simpa using a2.2.2.2, by simpa using a3.2.2.2,
      by simpa using a5.2.2.2⟩,
    ⟨g22.1, g24.1, g22.2.2.1, g24.2.2.1, g22.2.2.2.1, g24.2.2.2.1,
      g22.2.2.2.2.2.1, g22.2.2.2.2.2.2, g24.2.2.2.2.2.1, g24.2.2.2.2.2.2⟩,
    ⟨g32.1, g34.1, g32.2.2.2.1, g34.2.2.2.1,
      g32.2.2.2.2.2.1, g32.2.2.2.2.2.2, g34.2.2.2.2.2.1, g34.2.2.2.2.2.2⟩,
    ⟨crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
      crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
      g52.1, g54.1, g52.2.2.2.1, g54.2.2.2.1,
      g52.2.2.2.2.2.1, g52.2.2.2.2.2.2, g54.2.2.2.2.2.1, g54.2.2.2.2.2.2⟩⟩

/-- **Closed Ground Realization 3 (Stacky Level $N = 2$ at $p = 3, 5$ and $k = 2, 4$, plus
Steinberg $p = 2$)**: certifies fine-level descent for $N = 2$ at good primes $p = 3$
($(10, 14)$) and $p = 5$ ($(14, 22)$) for $k = 2, 4$, plus Steinberg orthogonality at $p = 2$. -/
theorem stackyLevelTwo_descent_p3_p5_realization :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e32 : (1 : ℚ) - (1 : ℤ) * 1 + 1 * (3 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e34 : (1 : ℚ) - (3 : ℤ) * 1 + 1 * (3 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e52 : (1 : ℚ) - (0 : ℤ) * 1 + 1 * (5 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e54 : (1 : ℚ) - (3 : ℤ) * 1 + 1 * (5 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have hp1 : (1 : ℚ_[2]) - (2 : ℚ_[2]) ≠ 0 := fun h ↦
      one_ne_zero (by linear_combination -h : (1 : ℚ_[2]) = 0)
    let D32 := goodPrimeBlochKatoDuality 2 3 (1 : ℤ) e32
    let D34 := goodPrimeBlochKatoDuality 4 3 (3 : ℤ) e34
    let D52 := goodPrimeBlochKatoDuality 2 5 (0 : ℤ) e52
    let D54 := goodPrimeBlochKatoDuality 4 5 (3 : ℤ) e54
    let DSt := steinbergSplitBlochKatoDuality (2 : ℚ_[2]) (1 : ℚ_[2]) hp1
    let lat := fun (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ) ↦
      crystallineStronglyDivisibleLattice (p := p) k a 1 isUnit_one
    (Gamma1 10 ⊔ Gamma1 14 = Gamma1 2 ∧ Gamma1 14 ⊔ Gamma1 22 = Gamma1 2 ∧
        (-1 : SL(2, ℤ)) ∉ Gamma1 10 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 14 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 22 ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 3 * 2 → ¬ ℓ ∣ 3 * 10 ∨ ¬ ℓ ∣ 3 * 14) ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 5 * 2 → ¬ ℓ ∣ 5 * 14 ∨ ¬ ℓ ∣ 5 * 22)) ∧
      ((lat 3 2 1).frobMatrix.det.valuation = 1 ∧ (lat 3 4 3).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 2 2 ((1 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 2 4 ((3 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D32.tatePairing D32.prim.blochKatoF = D32.dual.blochKatoF ∧
        Function.Bijective D32.dualExp ∧
        pairingOrthRight D34.tatePairing D34.prim.blochKatoF = D34.dual.blochKatoF ∧
        Function.Bijective D34.dualExp) ∧
      ((lat 5 2 0).frobMatrix.det.valuation = 1 ∧ (lat 5 4 3).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 2 2 ((0 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 2 4 ((3 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D52.tatePairing D52.prim.blochKatoF = D52.dual.blochKatoF ∧
        Function.Bijective D52.dualExp ∧
        pairingOrthRight D54.tatePairing D54.prim.blochKatoF = D54.dual.blochKatoF ∧
        Function.Bijective D54.dualExp) ∧
      (2 ∣ 2 ∧ Module.finrank ℚ_[2] DSt.prim.blochKatoF = 1 ∧
        pairingOrthRight DSt.tatePairing DSt.prim.blochKatoF = DSt.dual.blochKatoF) := by
  intro _ _ _ e32 e34 e52 e54 hp1 D32 D34 D52 D54 DSt lat
  have a3 := auxFinePair_spec (p := 3) (N := 2) (q₁ := 5) (q₂ := 7) (by decide)
  have a5 := auxFinePair_spec (p := 5) (N := 2) (q₁ := 7) (q₂ := 11) (by decide)
  have g32 := goodPrime_crystalline_descent_spec (p := 3) (N := 2) (k := 2) (by decide) 1 e32
  have g34 := goodPrime_crystalline_descent_spec (p := 3) (N := 2) (k := 4) (by decide) 3 e34
  have g52 := goodPrime_crystalline_descent_spec (p := 5) (N := 2) (k := 2) (by decide) 0 e52
  have g54 := goodPrime_crystalline_descent_spec (p := 5) (N := 2) (k := 4) (by decide) 3 e54
  have hst := (unconditional_blochKato_comparison_all_slopes ℚ_[2]).2
    (Padic.addValuation (p := 2)) (2 : ℚ_[2]) (1 : ℚ_[2]) (padicAddValuation_p (p := 2)) hp1
  exact ⟨⟨by simpa using a3.1, by simpa using a5.1, by simpa using a3.2.1, by simpa using a3.2.2.1,
      by simpa using a5.2.2.1, by simpa using a3.2.2.2, by simpa using a5.2.2.2⟩,
    ⟨g32.1, g34.1, g32.2.2.2.1, g34.2.2.2.1,
      g32.2.2.2.2.2.1, g32.2.2.2.2.2.2, g34.2.2.2.2.2.1, g34.2.2.2.2.2.2⟩,
    ⟨g52.1, g54.1, g52.2.2.2.1, g54.2.2.2.1,
      g52.2.2.2.2.2.1, g52.2.2.2.2.2.2, g54.2.2.2.2.2.1, g54.2.2.2.2.2.2⟩,
    ⟨dvd_rfl, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1⟩⟩

/-- **Closed Ground Realization 4 (Stacky Level $N = 3$ at $p = 2, 5$ and $k = 2, 4$, plus
Steinberg $p = 3$)**: certifies fine-level descent for $N = 3$ at good primes $p = 2$
($(15, 21)$) and $p = 5$ ($(21, 33)$) for $k = 2, 4$, plus Steinberg orthogonality at $p = 3$. -/
theorem stackyLevelThree_descent_p2_p5_realization :
    have _ : Fact (Nat.Prime 2) := ⟨by decide⟩; have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have e22 : (1 : ℚ) - (0 : ℤ) * 1 + 1 * (2 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e24 : (1 : ℚ) - (1 : ℤ) * 1 + 1 * (2 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e52 : (1 : ℚ) - (2 : ℤ) * 1 + 1 * (5 : ℚ) ^ (2 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have e54 : (1 : ℚ) - (5 : ℤ) * 1 + 1 * (5 : ℚ) ^ (4 - 1) * 1 ^ 2 ≠ 0 := by norm_num
    have hp1 : (1 : ℚ_[3]) - (3 : ℚ_[3]) ≠ 0 := fun h ↦
      absurd (by linear_combination -h : (2 : ℚ_[3]) = 0) (by exact_mod_cast (by decide : 2 ≠ 0))
    let D22 := goodPrimeBlochKatoDuality 2 2 (0 : ℤ) e22
    let D24 := goodPrimeBlochKatoDuality 4 2 (1 : ℤ) e24
    let D52 := goodPrimeBlochKatoDuality 2 5 (2 : ℤ) e52
    let D54 := goodPrimeBlochKatoDuality 4 5 (5 : ℤ) e54
    let DSt := steinbergSplitBlochKatoDuality (3 : ℚ_[3]) (2 : ℚ_[3]) hp1
    let lat := fun (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ) ↦
      crystallineStronglyDivisibleLattice (p := p) k a 1 isUnit_one
    (Gamma1 15 ⊔ Gamma1 21 = Gamma1 3 ∧ Gamma1 21 ⊔ Gamma1 33 = Gamma1 3 ∧
        (-1 : SL(2, ℤ)) ∉ Gamma1 15 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 21 ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 33 ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 2 * 3 → ¬ ℓ ∣ 2 * 15 ∨ ¬ ℓ ∣ 2 * 21) ∧
        (∀ ℓ, ℓ.Prime → ¬ ℓ ∣ 5 * 3 → ¬ ℓ ∣ 5 * 21 ∨ ¬ ℓ ∣ 5 * 33)) ∧
      ((lat 2 2 0).frobMatrix.det.valuation = 1 ∧ (lat 2 4 1).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 2 3 2 ((0 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 2 3 4 ((1 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D22.tatePairing D22.prim.blochKatoF = D22.dual.blochKatoF ∧
        Function.Bijective D22.dualExp ∧
        pairingOrthRight D24.tatePairing D24.prim.blochKatoF = D24.dual.blochKatoF ∧
        Function.Bijective D24.dualExp) ∧
      ((ordinaryHodgeFiltration ℚ_[5] 2).InFontaineLaffailleRange 5 ∧
        (ordinaryHodgeFiltration ℚ_[5] 4).InFontaineLaffailleRange 5 ∧
        (lat 5 2 2).frobMatrix.det.valuation = 1 ∧ (lat 5 4 5).frobMatrix.det.valuation = 3 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 3 2 ((2 : ℤ) : ℚ) 1) ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 3 4 ((5 : ℤ) : ℚ) 1) ∧
        pairingOrthRight D52.tatePairing D52.prim.blochKatoF = D52.dual.blochKatoF ∧
        Function.Bijective D52.dualExp ∧
        pairingOrthRight D54.tatePairing D54.prim.blochKatoF = D54.dual.blochKatoF ∧
        Function.Bijective D54.dualExp) ∧
      (3 ∣ 3 ∧ Module.finrank ℚ_[3] DSt.prim.blochKatoF = 1 ∧
        pairingOrthRight DSt.tatePairing DSt.prim.blochKatoF = DSt.dual.blochKatoF) := by
  intro _ _ _ e22 e24 e52 e54 hp1 D22 D24 D52 D54 DSt lat
  have a2 := auxFinePair_spec (p := 2) (N := 3) (q₁ := 5) (q₂ := 7) (by decide)
  have a5 := auxFinePair_spec (p := 5) (N := 3) (q₁ := 7) (q₂ := 11) (by decide)
  have g22 := goodPrime_crystalline_descent_spec (p := 2) (N := 3) (k := 2) (by decide) 0 e22
  have g24 := goodPrime_crystalline_descent_spec (p := 2) (N := 3) (k := 4) (by decide) 1 e24
  have g52 := goodPrime_crystalline_descent_spec (p := 5) (N := 3) (k := 2) (by decide) 2 e52
  have g54 := goodPrime_crystalline_descent_spec (p := 5) (N := 3) (k := 4) (by decide) 5 e54
  have hst := (unconditional_blochKato_comparison_all_slopes ℚ_[3]).2
    (Padic.addValuation (p := 3)) (3 : ℚ_[3]) (2 : ℚ_[3]) (padicAddValuation_p (p := 3)) hp1
  exact ⟨⟨by simpa using a2.1, by simpa using a5.1, by simpa using a2.2.1, by simpa using a2.2.2.1,
      by simpa using a5.2.2.1, by simpa using a2.2.2.2, by simpa using a5.2.2.2⟩,
    ⟨g22.1, g24.1, g22.2.2.2.1, g24.2.2.2.1,
      g22.2.2.2.2.2.1, g22.2.2.2.2.2.2, g24.2.2.2.2.2.1, g24.2.2.2.2.2.2⟩,
    ⟨crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
      crystalline_inFontaineLaffailleRange ℚ_[5] (by decide) (by decide),
      g52.1, g54.1, g52.2.2.2.1, g54.2.2.2.1,
      g52.2.2.2.2.2.1, g52.2.2.2.2.2.2, g54.2.2.2.2.2.1, g54.2.2.2.2.2.2⟩,
    ⟨dvd_rfl, hst.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.1⟩⟩

end StackyGroundRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.TwoAuxPrimeLevelDescent

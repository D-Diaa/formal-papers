module

public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.CarlitzGalois
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Character
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.Moebius
public import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.SecularCoeff

import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.CarlitzArtin
import PaperLib.NumberTheory.FunctionField.PolynomialDirichlet.GaussSum

/-!
# Möbius Power-Series Inverse, Weil Bounds, and Normalized Frobenius Unitary Classes

Over a finite field $F$ ($q = |F|$) and a monic modulus $Q \in F[X]$ of degree $d \ge 1$, this
module establishes the formal power-series Möbius inverse, general Weil bounds, and normalized
Frobenius unitary conjugacy classes of polynomial Dirichlet $L$-polynomials $L(u, \chi)$:

1. **Formal power-series Möbius inverse**: for $\chi \ne 1$, $[u^n] L(u, \chi) =
   \sum_{f \in \mathcal{M}_{n, q}} \chi(f)$ for all $n \in \mathbb{N}$, with inverse
   $\sum_{n=0}^\infty (\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)) u^n$ in `PowerSeries ℂ`.
2. **General Weil bounds**: expanding $\prod_{\alpha \in R} (1 - \alpha u)^{-1}$ as a product of
   geometric series gives $\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)\bigr\| \le
   (n + 1)^{d - 1} q^{n / 2}$ and $\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f)\bigr\| \le
   \binom{d - 1}{n} q^{n / 2}$ for all $n \in \mathbb{N}$.
3. **Odd primitive characters and Frobenius unitary classes**: when $\chi$ is odd and primitive
   modulo $Q$, $\deg L(u, \chi) = d - 1$, every reciprocal root has exact norm $\sqrt{q}$, and
   there exists $\Theta_\chi \in \mathrm{U}(d - 1)$, unique up to $\mathrm{U}(d - 1)$-conjugacy,
   with $L(u, \chi) = \det(I_{d - 1} - u \sqrt{q}\,\Theta_\chi)$, expressing character sums and
   Möbius-twisted character sums via $\mathrm{Sc}_n(\Theta_\chi)$ and
   $\mathrm{Tr}\,\mathrm{Sym}^n(\Theta_\chi)$.

## Main declarations
* `PaperLib.MulChar.IsOddAtInfty.ne_one`, `PaperLib.MulChar.IsOddAtInfty.inv`,
  `PaperLib.MulChar.isOddAtInfty_inv_iff`, `PaperLib.MulChar.inv_inducePolyChar`,
  `PaperLib.MulChar.IsPrimitivePolyChar.inv`, `PaperLib.MulChar.isPrimitivePolyChar_inv_iff`:
  parity and primitivity under character inversion.
* `PaperLib.Polynomial.sum_monicOfDegreeFinset_polyEval_eq_zero`,
  `PaperLib.Polynomial.coeff_dirichletLPoly_eq_sum_polyEval`,
  `PaperLib.Polynomial.coe_dirichletLPoly_mul_moebiusSeries`,
  `PaperLib.Polynomial.norm_sum_monicOfDegreeFinset_polyEval_le`,
  `PaperLib.Polynomial.norm_sum_monicOfDegreeFinset_polyMoebius_mul_polyEval_le`.
* `PaperLib.Polynomial.natDegree_dirichletLPoly_of_odd_primitive`,
  `PaperLib.Polynomial.exists_reciprocalRoots_eq_sqrt_of_odd_primitive`,
  `PaperLib.Polynomial.norm_eq_sqrt_of_eval_inv_dirichletLPoly_eq_zero`,
  `PaperLib.Polynomial.IsFrobeniusUnitary`, `PaperLib.Polynomial.exists_isFrobeniusUnitary`,
  `PaperLib.Polynomial.frobeniusUnitary`,
  `PaperLib.Polynomial.isFrobeniusUnitary_frobeniusUnitary`,
  `PaperLib.Polynomial.isFrobeniusUnitary_isConj_iff`.
* `PaperLib.Polynomial.secularCoeff_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.sqrt_pow_mul_neg_one_pow_mul_secularCoeff_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.trace_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.norm_sum_polyEval_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.norm_sum_polyEval_pow_two_mul_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.norm_sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.norm_sum_polyMoebius_mul_polyEval_pow_two_mul_of_isFrobeniusUnitary`,
  `PaperLib.Polynomial.exists_oddPrimitive_isFrobeniusUnitary_zmod_five`.
-/

public section
open scoped Polynomial

namespace PaperLib.MulChar

open _root_.MulChar
section InvProperties
variable {F : Type*} [Field F]

/-- Every polynomial Dirichlet character that is odd at infinity is non-principal. -/
theorem IsOddAtInfty.ne_one {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : IsOddAtInfty χ) : χ ≠ 1 := fun h ↦ not_isOddAtInfty_one (h ▸ hodd)

/-- The inverse of an odd-at-infinity polynomial Dirichlet character is odd at infinity. -/
theorem IsOddAtInfty.inv {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : IsOddAtInfty χ) : IsOddAtInfty χ⁻¹ := by
  obtain ⟨c, hc⟩ := isOddAtInfty_iff.mp hodd
  refine isOddAtInfty_iff.mpr ⟨c, fun h1 ↦ hc ?_⟩
  have hcop : IsCoprime (Polynomial.C (c : F)) Q :=
    ⟨Polynomial.C (↑c⁻¹ : F), 0, by simp [← map_mul]⟩
  have hmul : polyEval χ⁻¹ (Polynomial.C (c : F)) * polyEval χ (Polynomial.C (c : F)) = 1 := by
    classical rw [← mul_polyEval, inv_mul_cancel, one_polyEval, ite_eq_left hcop]
  rwa [h1, one_mul] at hmul

/-- Character inversion preserves oddness at infinity in both directions. -/
@[grind =] theorem isOddAtInfty_inv_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsOddAtInfty χ⁻¹ ↔ IsOddAtInfty χ :=
  ⟨fun h ↦ inv_inv χ ▸ h.inv, IsOddAtInfty.inv⟩

@[simp, grind =] theorem inv_inducePolyChar {D Q : F[X]} (hDQ : D ∣ Q)
    (ψ : MulChar (F[X] ⧸ Ideal.span {D}) ℂ) :
    inducePolyChar hDQ ψ⁻¹ = (inducePolyChar hDQ ψ)⁻¹ :=
  mul_eq_one_iff_eq_inv.mp (by rw [← mul_inducePolyChar, inv_mul_cancel, one_inducePolyChar])

/-- The inverse of a primitive polynomial Dirichlet character modulo $Q$ is primitive modulo $Q$. -/
theorem IsPrimitivePolyChar.inv {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hprim : IsPrimitivePolyChar χ) : IsPrimitivePolyChar χ⁻¹ :=
  isPrimitivePolyChar_iff.mpr fun D hDQ hDm hDlt ψ hψ ↦
    isPrimitivePolyChar_iff.mp hprim D hDQ hDm hDlt ψ⁻¹ (by rw [inv_inducePolyChar, hψ, inv_inv])

@[simp, grind =] theorem isPrimitivePolyChar_inv_iff {Q : F[X]}
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} :
    IsPrimitivePolyChar χ⁻¹ ↔ IsPrimitivePolyChar χ :=
  ⟨fun h ↦ inv_inv χ ▸ h.inv, IsPrimitivePolyChar.inv⟩
end InvProperties
end PaperLib.MulChar

namespace PaperLib.Polynomial

open _root_.Polynomial

/-! ### 1. Formal Power-Series Möbius Inverse of `dirichletLPoly` -/

private lemma monic_of_mul_monic_right {F : Type*} [Field F] {a b : F[X]}
    (hb : b.Monic) (hab : (a * b).Monic) : a.Monic := by
  rw [Monic.def] at hb hab ⊢
  have hlc := leadingCoeff_mul a b; rwa [hab, hb, mul_one, eq_comm] at hlc

section MoebiusInverse
variable {F : Type*} [Field F] [Fintype F]

/-- For monic $Q \in F[X]$ ($\deg Q \ge 1$), $\chi \ne 1$, and $n \ge \deg Q$, the degree-$n$ monic
character sum $\sum_{f \in \mathcal{M}_{n, q}} \chi(f)$ vanishes. -/
theorem sum_monicOfDegreeFinset_polyEval_eq_zero {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) {n : ℕ} (hn : Q.natDegree ≤ n) :
    ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f = 0 := by
  simp_rw [PaperLib.MulChar.polyEval_def]; exact sum_monicOfDegreeFinset_mulChar_eq_zero hQ hd hχ hn

/-- For monic $Q \in F[X]$ ($\deg Q \ge 1$), $\chi \ne 1$, and all $n \in \mathbb{N}$, the $n$-th
coefficient of `dirichletLPoly Q χ` equals $\sum_{f \in \mathcal{M}_{n, q}} \chi(f)$. -/
theorem coeff_dirichletLPoly_eq_sum_polyEval {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    (dirichletLPoly Q χ).coeff n =
      ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f := by
  simp_rw [PaperLib.MulChar.polyEval_def]
  exact coeff_dirichletLPoly_eq_sum_monicOfDegreeFinset hQ hd hχ n

/-- **Formal power-series Möbius inverse of $L(u, \chi)$**: for monic $Q \in F[X]$ ($\deg Q \ge 1$)
and $\chi \ne 1$, multiplying `dirichletLPoly Q χ` in `PowerSeries ℂ` by
$\sum_{n=0}^\infty (\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)) X^n$ yields $1$. -/
theorem coe_dirichletLPoly_mul_moebiusSeries {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) :
    ((dirichletLPoly Q χ : ℂ[X]) : PowerSeries ℂ) *
      PowerSeries.mk (fun n ↦ ∑ f ∈ monicOfDegreeFinset F n,
        (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f) = 1 := by
  classical
  ext N
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  have hlhs : (∑ j ∈ Finset.range (N + 1),
        PowerSeries.coeff j ((dirichletLPoly Q χ : ℂ[X]) : PowerSeries ℂ) *
          PowerSeries.coeff (N - j) (PowerSeries.mk fun n ↦
            ∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f)) =
      ∑ p ∈ (Finset.range (N + 1)).sigma
        (fun j ↦ monicOfDegreeFinset F j ×ˢ monicOfDegreeFinset F (N - j)),
        (polyMoebius p.2.2 : ℂ) * PaperLib.MulChar.polyEval χ (p.2.1 * p.2.2) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_coe, coeff_dirichletLPoly_eq_sum_polyEval hQ hd hχ j,
      PowerSeries.coeff_mk, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [PaperLib.MulChar.polyEval_mul]; ring
  have hrhs : (∑ f ∈ monicOfDegreeFinset F N,
        ∑ g ∈ monicDivisors f, (polyMoebius g : ℂ) * PaperLib.MulChar.polyEval χ f) =
      if N = 0 then 1 else 0 := by
    have hinner : ∀ f ∈ monicOfDegreeFinset F N,
        (∑ g ∈ monicDivisors f, (polyMoebius g : ℂ) * PaperLib.MulChar.polyEval χ f) =
        (if N = 0 then (1 : ℂ) else 0) * PaperLib.MulChar.polyEval χ f := fun f hf ↦ by
      obtain ⟨hfm, hfdeg⟩ := mem_monicOfDegreeFinset.mp hf
      rw [← Finset.sum_mul, ← Int.cast_sum, sum_monicDivisors_polyMoebius hfm.ne_zero, hfdeg]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]
    by_cases hN0 : N = 0
    · rw [hN0, monicOfDegreeFinset_zero, Finset.sum_singleton, ite_eq_left rfl, one_mul,
        PaperLib.MulChar.polyEval_one]
    · simp [hN0]
  rw [hlhs, ← hrhs, ← Finset.sum_sigma (monicOfDegreeFinset F N) monicDivisors
    (fun p ↦ (polyMoebius p.2 : ℂ) * PaperLib.MulChar.polyEval χ p.1)]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.1 * p.2.2, p.2.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨j, h, g⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product,
      mem_monicOfDegreeFinset] at hp ⊢
    have hghm : (h * g).Monic := hp.2.1.1.mul hp.2.2.1
    refine ⟨⟨hghm, ?_⟩,
      (mem_monicDivisors_of_ne_zero hghm.ne_zero).mpr ⟨hp.2.2.1, dvd_mul_left g h⟩⟩
    rw [hp.2.1.1.natDegree_mul hp.2.2.1, hp.2.1.2, hp.2.2.2]; omega
  · rintro ⟨j₁, h₁, g₁⟩ hp₁ ⟨j₂, h₂, g₂⟩ hp₂ heq
    obtain ⟨hmul, rfl⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
    simp only [Finset.mem_sigma, Finset.mem_product, mem_monicOfDegreeFinset] at hp₁ hp₂
    obtain rfl : h₁ = h₂ := mul_right_cancel₀ hp₁.2.2.1.ne_zero hmul
    obtain rfl : j₁ = j₂ := hp₁.2.1.2.symm.trans hp₂.2.1.2; rfl
  · rintro ⟨f, g⟩ hfg
    simp only [Finset.mem_sigma, mem_monicOfDegreeFinset] at hfg
    obtain ⟨hgm, ⟨h, hfg_eq⟩⟩ := (mem_monicDivisors_of_ne_zero hfg.1.1.ne_zero).mp hfg.2
    have hf_eq : f = h * g := by rw [hfg_eq, mul_comm]
    subst hf_eq
    have hhm : h.Monic := monic_of_mul_monic_right hgm hfg.1.1
    have hdeg_add : h.natDegree + g.natDegree = N := by rw [← hhm.natDegree_mul hgm, hfg.1.2]
    refine ⟨⟨h.natDegree, h, g⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_monicOfDegreeFinset]
    exact ⟨by omega, ⟨hhm, trivial⟩, ⟨hgm, by omega⟩⟩
end MoebiusInverse

/-! ### 2. General Weil Bounds for Non-Principal Characters -/

section GeneralWeilBounds
private noncomputable def geomPowerSeries (α : ℂ) : PowerSeries ℂ := PowerSeries.mk fun k ↦ α ^ k

private lemma coe_one_sub_C_mul_X_mul_geomPowerSeries (α : ℂ) :
    ((1 - Polynomial.C α * Polynomial.X : ℂ[X]) : PowerSeries ℂ) * geomPowerSeries α = 1 := by
  ext k
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, sub_mul, one_mul, map_sub, PowerSeries.coeff_one, mul_assoc,
    PowerSeries.coeff_C_mul]
  cases k with
  | zero => simp [geomPowerSeries]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, geomPowerSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, pow_succ']; simp

private lemma coe_multiset_prod_mul_prod_geomPowerSeries (R : Multiset ℂ) :
    (((R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod : ℂ[X]) : PowerSeries ℂ) *
      (R.map geomPowerSeries).prod = 1 := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons α S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Multiset.map_cons,
      Multiset.prod_cons, mul_mul_mul_comm, coe_one_sub_C_mul_X_mul_geomPowerSeries, ih, one_mul]

private lemma norm_coeff_multiset_prod_geomPowerSeries_le (R : Multiset ℂ) {s : ℝ} (hs : 0 ≤ s)
    (hR : ∀ α ∈ R, ‖α‖ ≤ s) (n : ℕ) :
    ‖PowerSeries.coeff n (R.map geomPowerSeries).prod‖ ≤ ((n + 1 : ℝ) ^ R.card) * s ^ n := by
  induction R using Multiset.induction_on generalizing n with
  | empty => cases n with | zero => simp | succ _ => simp [PowerSeries.coeff_one, hs]
  | cons α S ih =>
    have hα : ‖α‖ ≤ s := hR α (Multiset.mem_cons_self α S)
    have hS : ∀ β ∈ S, ‖β‖ ≤ s := fun β hβ ↦ hR β (Multiset.mem_cons_of_mem hβ)
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Finset.range (n + 1),
        ‖PowerSeries.coeff j (geomPowerSeries α) *
          PowerSeries.coeff (n - j) (S.map geomPowerSeries).prod‖ ≤
        ((n + 1 : ℝ) ^ S.card) * s ^ n := fun j hj ↦ by
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [geomPowerSeries, PowerSeries.coeff_mk, norm_mul, norm_pow]
      have hmono : (((n - j : ℕ) + 1 : ℝ) ^ S.card) ≤ (n + 1 : ℝ) ^ S.card := by
        gcongr; exact_mod_cast Nat.sub_le n j
      calc ‖α‖ ^ j * ‖PowerSeries.coeff (n - j) (S.map geomPowerSeries).prod‖
          ≤ s ^ j * (((n - j : ℕ) + 1 : ℝ) ^ S.card * s ^ (n - j)) :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg α) hα j) (ih hS (n - j))
              (norm_nonneg _) (pow_nonneg hs j)
        _ = (((n - j : ℕ) + 1 : ℝ) ^ S.card) * s ^ n := by
            rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hj_le]
        _ ≤ ((n + 1 : ℝ) ^ S.card) * s ^ n :=
            mul_le_mul_of_nonneg_right hmono (pow_nonneg hs n)
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, pow_succ']; ring

variable {F : Type*} [Field F] [Fintype F]

/-- **General Weil bound for character sums** (`PaperLib.MulChar.polyEval` form): for monic
$Q \in F[X]$ ($\deg Q \ge 1$), $\chi \ne 1$, and all $n \in \mathbb{N}$,
$\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f)\bigr\| \le \binom{\deg Q - 1}{n} |F|^{n / 2}$. -/
theorem norm_sum_monicOfDegreeFinset_polyEval_le {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f‖ ≤
      ((Q.natDegree - 1).choose n : ℝ) * (Real.sqrt (Fintype.card F)) ^ n := by
  simp_rw [PaperLib.MulChar.polyEval_def]; exact norm_sum_monicOfDegreeFinset_mulChar_le hQ hd hχ n

/-- **General Weil bound for Möbius-twisted character sums**: for monic $Q \in F[X]$
($\deg Q \ge 1$), $\chi \ne 1$, and all $n \in \mathbb{N}$,
$\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)\bigr\| \le
(n + 1)^{\deg Q - 1} |F|^{n / 2}$. -/
theorem norm_sum_monicOfDegreeFinset_polyMoebius_mul_polyEval_le {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f‖ ≤
      ((n + 1 : ℝ) ^ (Q.natDegree - 1)) * (Real.sqrt (Fintype.card F)) ^ n := by
  obtain ⟨R, hR_card, hR_bound, hR_prod⟩ := exists_reciprocalRoots_dirichletLPoly hQ hd hχ
  let L_ps : PowerSeries ℂ := ((dirichletLPoly Q χ : ℂ[X]) : PowerSeries ℂ)
  let M_ps : PowerSeries ℂ :=
    PowerSeries.mk fun k ↦
      ∑ f ∈ monicOfDegreeFinset F k, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f
  let G_ps : PowerSeries ℂ := (R.map geomPowerSeries).prod
  have hLM : L_ps * M_ps = 1 := coe_dirichletLPoly_mul_moebiusSeries hQ hd hχ
  have hLG : L_ps * G_ps = 1 := by
    dsimp only [L_ps, G_ps]; rw [hR_prod]; exact coe_multiset_prod_mul_prod_geomPowerSeries R
  have hMG : M_ps = G_ps := by
    calc M_ps = M_ps * (L_ps * G_ps) := by rw [hLG, mul_one]
      _ = (L_ps * M_ps) * G_ps := by ring
      _ = G_ps := by rw [hLM, one_mul]
  have hcoeff :
      (∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f) =
      PowerSeries.coeff n G_ps := by
    simpa only [M_ps, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) hMG
  rw [hcoeff]
  have hs : 0 ≤ Real.sqrt (Fintype.card F) := Real.sqrt_nonneg _
  exact (norm_coeff_multiset_prod_geomPowerSeries_le R hs (fun α hα ↦ (hR_bound α hα).2) n).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ n + 1) hR_card)
      (pow_nonneg hs n))
end GeneralWeilBounds

/-! ### 3. Odd Primitive Characters and Normalized Frobenius Unitary Classes -/

section FrobeniusUnitary
private lemma norm_multiset_prod_complex (S : Multiset ℂ) : ‖S.prod‖ = (S.map norm).prod := by
  induction S using Multiset.induction_on with | empty => simp | cons _ _ ih => simp [ih]

private lemma natDegree_le_and_coeff_card_multiset_prod_one_sub (S : Multiset ℂ) :
    (S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod.natDegree ≤ S.card ∧
      (S.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod.coeff S.card =
        (-1 : ℂ) ^ S.card * S.prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons α T ih =>
    set P : ℂ[X] := (T.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod
    have hdeg1 : (1 - Polynomial.C α * Polynomial.X : ℂ[X]).natDegree ≤ 1 := by
      refine (natDegree_sub_le 1 (Polynomial.C α * Polynomial.X)).trans (max_le (by simp) ?_)
      exact (natDegree_mul_le (p := Polynomial.C α) (q := Polynomial.X)).trans (by simp)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Multiset.prod_cons]
    refine ⟨(natDegree_mul_le (p := 1 - Polynomial.C α * Polynomial.X) (q := P)).trans
      (by have := ih.1; omega), ?_⟩
    rw [sub_mul, one_mul, coeff_sub,
      show Polynomial.C α * Polynomial.X * P = Polynomial.C α * (P * Polynomial.X) by ring,
      coeff_C_mul, coeff_mul_X,
      coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt (Nat.lt_succ_self T.card)),
      ih.2, zero_sub, pow_succ']; ring

private lemma prod_le_and_eq_of_prod_eq_pow_card {M : Multiset ℝ} {s : ℝ} (hs : 0 < s)
    (hM : ∀ x ∈ M, 0 ≤ x ∧ x ≤ s) :
    M.prod ≤ s ^ M.card ∧ (M.prod = s ^ M.card → ∀ x ∈ M, x = s) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x N ih =>
    have hx := hM x (Multiset.mem_cons_self x N)
    have hN : ∀ y ∈ N, 0 ≤ y ∧ y ≤ s := fun y hy ↦ hM y (Multiset.mem_cons_of_mem hy)
    obtain ⟨hN_le, hN_eq⟩ := ih hN
    have hN_nn : 0 ≤ N.prod := Multiset.prod_nonneg fun y hy ↦ (hN y hy).1
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    refine ⟨mul_le_mul hx.2 hN_le hN_nn hs.le, fun hprod ↦ ?_⟩
    have hN_pos : 0 < N.prod := hN_nn.lt_of_ne' fun h0 ↦
      (mul_pos hs (pow_pos hs N.card)).ne (by rw [← hprod, h0, mul_zero])
    have hx_s : x = s := hx.2.eq_of_not_lt fun hlt ↦
      ((mul_lt_mul_of_pos_right hlt hN_pos).trans_le
        (mul_le_mul_of_nonneg_left hN_le hs.le)).ne hprod
    intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyN
    · exact hx_s
    · exact hN_eq (mul_left_cancel₀ hs.ne' (hx_s ▸ hprod)) y hyN

private lemma det_one_sub_C_mul_X_smul_unitaryTorusHom {N : ℕ} (z : Fin N → Circle) (s : ℂ) :
    Matrix.det ((1 : Matrix (Fin N) (Fin N) ℂ[X]) - (Polynomial.C s * Polynomial.X) •
      (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C) =
    ∏ i : Fin N, (1 - Polynomial.C (s * (z i : ℂ)) * Polynomial.X) := by
  rw [show (1 : Matrix (Fin N) (Fin N) ℂ[X]) - (Polynomial.C s * Polynomial.X) •
        (TauCeti.unitaryTorusHom (Fin N) z : Matrix (Fin N) (Fin N) ℂ).map Polynomial.C =
      Matrix.diagonal (fun i : Fin N ↦ 1 - Polynomial.C (s * (z i : ℂ)) * Polynomial.X) by
    ext i j; by_cases hij : i = j
    · subst hij; simp [TauCeti.coe_unitaryTorusHom, mul_right_comm]
    · simp [hij], Matrix.det_diagonal]

variable {F : Type*} [Field F] [Fintype F]

/-- **Exact degree of $L(u, \chi)$ for odd primitive characters**: for monic $Q \in F[X]$
($\deg Q \ge 1$) and odd primitive $\chi$ modulo $Q$, `(dirichletLPoly Q χ).natDegree` equals
`Q.natDegree - 1`. -/
theorem natDegree_dirichletLPoly_of_odd_primitive {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    (dirichletLPoly Q χ).natDegree = Q.natDegree - 1 := by
  refine le_antisymm (natDegree_dirichletLPoly_le hd χ) (le_natDegree_of_ne_zero ?_)
  rw [coeff_dirichletLPoly_eq_sum_polyEval hQ hd hodd.ne_one (Q.natDegree - 1)]
  exact sum_monicOfDegreeFinset_sub_one_ne_zero_of_odd_primitive hQ hd hodd hprim

/-- **Exact $\sqrt{|F|}$ reciprocal-root factorization for odd primitive characters**: if
$Q \in F[X]$ is monic of degree $d \ge 1$ and $\chi$ is odd and primitive modulo $Q$, there exist
unit-circle phases $z : \mathrm{Fin}(d - 1) \to \mathrm{Circle}$ such that
$L(u, \chi) = \prod_{i \in \mathrm{Fin}(d - 1)} (1 - \sqrt{|F|}\,z_i\,u)$. -/
theorem exists_reciprocalRoots_eq_sqrt_of_odd_primitive {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ∃ z : Fin (Q.natDegree - 1) → Circle, dirichletLPoly Q χ = ∏ i : Fin (Q.natDegree - 1),
      (1 - Polynomial.C ((Real.sqrt (Fintype.card F) : ℂ) * (z i : ℂ)) * Polynomial.X) := by
  obtain ⟨R, hR_card_le, hR_bound, hR_prod⟩ :=
    exists_reciprocalRoots_dirichletLPoly hQ hd hodd.ne_one
  obtain ⟨hP_deg_le, hP_top⟩ := natDegree_le_and_coeff_card_multiset_prod_one_sub R
  have hdeg_eq := natDegree_dirichletLPoly_of_odd_primitive hQ hd hodd hprim
  have hR_card : R.card = Q.natDegree - 1 :=
    le_antisymm hR_card_le (by rwa [← hR_prod, hdeg_eq] at hP_deg_le)
  set s : ℝ := Real.sqrt (Fintype.card F)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have htop_norm : (R.map norm).prod = s ^ (R.map norm).card := by
    have hcoeff_eq := congrArg (fun p : ℂ[X] ↦ ‖p.coeff R.card‖) hR_prod
    rw [hP_top, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_multiset_prod_complex] at hcoeff_eq
    rw [hR_card, coeff_dirichletLPoly_eq_sum_polyEval hQ hd hodd.ne_one (Q.natDegree - 1),
      norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive hQ hd hodd hprim] at hcoeff_eq
    rw [Multiset.card_map, ← hcoeff_eq, hR_card]
  have hnorm_eq : ∀ α ∈ R, ‖α‖ = s := fun α hα ↦
    (prod_le_and_eq_of_prod_eq_pow_card hs_pos fun x hx ↦ by
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hx; exact ⟨norm_nonneg β, (hR_bound β hβ).2⟩).2
      htop_norm ‖α‖ (Multiset.mem_map_of_mem norm hα)
  obtain ⟨α, hα_sym⟩ := Sym.ofFn_surjective (⟨R, hR_card⟩ : Sym ℂ (Q.natDegree - 1))
  have hcoe : (Sym.ofFn α : Multiset ℂ) = R := congrArg Subtype.val hα_sym
  have hα_mem : ∀ i : Fin (Q.natDegree - 1), α i ∈ R := fun i ↦ by
    rw [← hcoe, Sym.coe_ofFn]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  refine ⟨fun i ↦ ⟨α i / (s : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, hnorm_eq (α i) (hα_mem i), Complex.norm_of_nonneg hs_pos.le,
      div_self hs_pos.ne']⟩, ?_⟩
  have hR_coe : R = Multiset.ofList (List.ofFn α) := by rw [← hcoe, Sym.coe_ofFn]
  rw [hR_prod, hR_coe, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply]; rw [mul_div_cancel₀ (α i) hsC_ne]

/-- **Exact reciprocal-root norm for odd primitive characters**: if $Q \in F[X]$ is monic of degree
$d \ge 1$, $\chi$ is odd and primitive modulo $Q$, and $\alpha \in \mathbb{C}^\times$ satisfies
$L(\alpha^{-1}, \chi) = 0$, then $\|\alpha\| = \sqrt{|F|}$. -/
theorem norm_eq_sqrt_of_eval_inv_dirichletLPoly_eq_zero {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) {α : ℂ} (hα0 : α ≠ 0)
    (hroot : (dirichletLPoly Q χ).eval α⁻¹ = 0) :
    ‖α‖ = Real.sqrt (Fintype.card F) := by
  obtain ⟨z, hz⟩ := exists_reciprocalRoots_eq_sqrt_of_odd_primitive hQ hd hodd hprim
  rw [hz, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨i, -, hi⟩ := hroot
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, sub_eq_zero] at hi
  have hα_eq : α = (Real.sqrt (Fintype.card F) : ℂ) * (z i : ℂ) := by
    simpa [mul_assoc, inv_mul_cancel₀ hα0] using (congrArg (· * α) hi.symm).symm
  rw [hα_eq, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe, mul_one]

/-- Coordinate-free predicate that $\Theta \in \mathrm{U}(\deg Q - 1)$ represents the normalized
Frobenius class of $\chi$: $L(u, \chi) = \det(I_{\deg Q - 1} - \sqrt{|F|}\,X\,\Theta)$. -/
def IsFrobeniusUnitary (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)
    (Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ) : Prop :=
  dirichletLPoly Q χ = Matrix.det ((1 : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ[X])
    - (Polynomial.C (Real.sqrt (Fintype.card F) : ℂ) * Polynomial.X) •
        (Θ : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ).map Polynomial.C)

/-- Definitional unfolding of `PaperLib.Polynomial.IsFrobeniusUnitary`. -/
theorem isFrobeniusUnitary_def (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)
    (Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ) :
    IsFrobeniusUnitary Q χ Θ = (dirichletLPoly Q χ = Matrix.det
      ((1 : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ[X]) -
        (Polynomial.C (Real.sqrt (Fintype.card F) : ℂ) * Polynomial.X) •
          (Θ : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ).map Polynomial.C)) := by
  rfl

@[simp, grind =] theorem isFrobeniusUnitary_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} :
    IsFrobeniusUnitary Q χ Θ ↔ dirichletLPoly Q χ = Matrix.det
      ((1 : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ[X]) -
        (Polynomial.C (Real.sqrt (Fintype.card F) : ℂ) * Polynomial.X) •
          (Θ : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ).map Polynomial.C) := by
  rw [isFrobeniusUnitary_def]

/-- **Existence of a normalized Frobenius unitary matrix**: for monic $Q \in F[X]$ ($\deg Q \ge 1$)
and odd primitive $\chi$ modulo $Q$, there exists $\Theta \in \mathrm{U}(\deg Q - 1)$ satisfying
`IsFrobeniusUnitary Q χ Θ`. -/
theorem exists_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    ∃ Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ, IsFrobeniusUnitary Q χ Θ := by
  obtain ⟨z, hz⟩ := exists_reciprocalRoots_eq_sqrt_of_odd_primitive hQ hd hodd hprim
  exact ⟨TauCeti.unitaryTorusHom (Fin (Q.natDegree - 1)) z, by
    rw [isFrobeniusUnitary_iff, hz, det_one_sub_C_mul_X_smul_unitaryTorusHom]⟩

/-- Canonical normalized Frobenius unitary representative $\Theta_\chi \in \mathrm{U}(\deg Q - 1)$
attached to $Q \in F[X]$ and $\chi$ modulo $Q$ (defaulting to $1$ when no witness exists). -/
noncomputable def frobeniusUnitary (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ) :
    Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ := by
  classical exact if h : ∃ Θ, IsFrobeniusUnitary Q χ Θ then h.choose else 1

/-- Definitional unfolding of `PaperLib.Polynomial.frobeniusUnitary`. -/
theorem frobeniusUnitary_def (Q : F[X]) (χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ)
    [Decidable (∃ Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ, IsFrobeniusUnitary Q χ Θ)] :
    frobeniusUnitary Q χ = if h : ∃ Θ, IsFrobeniusUnitary Q χ Θ then h.choose else 1 := by
  unfold frobeniusUnitary; split_ifs <;> rfl

/-- For monic $Q \in F[X]$ ($\deg Q \ge 1$) and odd primitive $\chi$ modulo $Q$, the canonical
representative `frobeniusUnitary Q χ` satisfies `IsFrobeniusUnitary Q χ (frobeniusUnitary Q χ)`. -/
theorem isFrobeniusUnitary_frobeniusUnitary {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hodd : PaperLib.MulChar.IsOddAtInfty χ)
    (hprim : PaperLib.MulChar.IsPrimitivePolyChar χ) :
    IsFrobeniusUnitary Q χ (frobeniusUnitary Q χ) := by
  classical
  have hex := exists_isFrobeniusUnitary hQ hd hodd hprim
  rw [frobeniusUnitary_def, dite_eq_left hex]; exact hex.choose_spec

/-- **Uniqueness up to $\mathrm{U}(\deg Q - 1)$-conjugacy**: given `IsFrobeniusUnitary Q χ Θ₁`,
`IsFrobeniusUnitary Q χ Θ₂` holds if and only if `IsConj Θ₁ Θ₂`. -/
theorem isFrobeniusUnitary_isConj_iff {Q : F[X]} {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ}
    {Θ₁ Θ₂ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (h₁ : IsFrobeniusUnitary Q χ Θ₁) :
    IsFrobeniusUnitary Q χ Θ₂ ↔ IsConj Θ₁ Θ₂ := by
  have hs : (Real.sqrt (Fintype.card F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  rw [isFrobeniusUnitary_iff] at h₁ ⊢
  rw [h₁, ← PaperLib.Matrix.unitaryGroup.isConj_iff_det_one_sub_C_mul_X_smul_eq hs]

/-! ### 4. Secular-Coefficient and Symmetric-Power Trace Formulas -/

/-- **Degree-$n$ character sum via secular coefficients**: for monic $Q \in F[X]$ ($\deg Q \ge 1$),
$\chi \ne 1$, any $\Theta \in \mathrm{U}(\deg Q - 1)$ with `IsFrobeniusUnitary Q χ Θ`, and $n : ℕ$,
$(\sqrt{|F|})^n (-1)^n\,\mathrm{Sc}_n(\Theta) = \sum_{f \in \mathcal{M}_{n, q}} \chi(f)$. -/
theorem sqrt_pow_mul_neg_one_pow_mul_secularCoeff_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) (n : ℕ) :
    (Real.sqrt (Fintype.card F) : ℂ) ^ n * (-1 : ℂ) ^ n *
      PaperLib.Matrix.unitaryGroup.secularCoeff Θ n =
      ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f := by
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff n) (isFrobeniusUnitary_iff.mp hΘ)
  rw [coeff_dirichletLPoly_eq_sum_polyEval hQ hd hχ n,
    PaperLib.Matrix.unitaryGroup.coeff_det_one_sub_C_mul_X_smul_map_C] at hc
  linear_combination -hc

/-- **Secular-coefficient formula for Frobenius unitary matrices**: for monic $Q \in F[X]$
($\deg Q \ge 1$), $\chi \ne 1$, any $\Theta \in \mathrm{U}(\deg Q - 1)$ with
`IsFrobeniusUnitary Q χ Θ`, and $n : ℕ$,
$\mathrm{Sc}_n(\Theta) = (-1)^n / (\sqrt{|F|})^n \cdot \sum_{f \in \mathcal{M}_{n, q}} \chi(f)$. -/
theorem secularCoeff_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) (n : ℕ) :
    PaperLib.Matrix.unitaryGroup.secularCoeff Θ n =
      (-1 : ℂ) ^ n / ((Real.sqrt (Fintype.card F) : ℂ) ^ n) *
      ∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f := by
  have hs_ne : ((Real.sqrt (Fintype.card F) : ℂ) ^ n) ≠ 0 := pow_ne_zero n
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne')
  rw [← sqrt_pow_mul_neg_one_pow_mul_secularCoeff_of_isFrobeniusUnitary hQ hd hχ hΘ n,
    div_mul_eq_mul_div, eq_div_iff hs_ne]
  have hneg : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow]
  linear_combination -(PaperLib.Matrix.unitaryGroup.secularCoeff Θ n *
    ((Real.sqrt (Fintype.card F) : ℂ) ^ n)) * hneg

/-- Degree-$1$ trace formula: $\mathrm{Tr}(\Theta) = -(\sqrt{|F|})^{-1} \sum_{\deg f = 1} \chi(f)$.
-/
theorem trace_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) :
    Matrix.trace (Θ : Matrix (Fin (Q.natDegree - 1)) (Fin (Q.natDegree - 1)) ℂ) =
      -((Real.sqrt (Fintype.card F) : ℂ))⁻¹ *
        ∑ f ∈ monicOfDegreeFinset F 1, PaperLib.MulChar.polyEval χ f := by
  rw [← PaperLib.Matrix.unitaryGroup.secularCoeff_one,
    secularCoeff_of_isFrobeniusUnitary hQ hd hχ hΘ 1, pow_one, pow_one, neg_div, one_div]

/-- Norm identity $\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \chi(f)\bigr\| =
(\sqrt{|F|})^n \|\mathrm{Sc}_n(\Theta)\|$ for `IsFrobeniusUnitary Q χ Θ`. -/
theorem norm_sum_polyEval_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree)
    {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) (n : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f‖ =
      Real.sqrt (Fintype.card F) ^ n * ‖PaperLib.Matrix.unitaryGroup.secularCoeff Θ n‖ := by
  rw [← sqrt_pow_mul_neg_one_pow_mul_secularCoeff_of_isFrobeniusUnitary hQ hd hχ hΘ n,
    norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_neg, norm_one, one_pow, mul_one]

/-- **Even-power norm identity for character sums**: $\bigl\|\sum_{f \in \mathcal{M}_{n, q}}
\chi(f)\bigr\|^{2k} = |F|^{n k}\,\|\mathrm{Sc}_n(\Theta)\|^{2k}$ for all $n, k \in \mathbb{N}$. -/
theorem norm_sum_polyEval_pow_two_mul_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ)
    (n k : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, PaperLib.MulChar.polyEval χ f‖ ^ (2 * k) =
      (Fintype.card F : ℝ) ^ (n * k) *
        ‖PaperLib.Matrix.unitaryGroup.secularCoeff Θ n‖ ^ (2 * k) := by
  rw [norm_sum_polyEval_of_isFrobeniusUnitary hQ hd hχ hΘ n, mul_pow, ← pow_mul,
    show n * (2 * k) = 2 * (n * k) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- **Möbius-twisted character-sum formula via symmetric-power traces**: for monic $Q \in F[X]$
($\deg Q \ge 1$), $\chi \ne 1$, any $\Theta \in \mathrm{U}(\deg Q - 1)$ with
`IsFrobeniusUnitary Q χ Θ`, and $n : ℕ$,
$\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f) =
(\sqrt{|F|})^n\,\mathrm{Tr}\,\mathrm{Sym}^n(\Theta)$. -/
theorem sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) (n : ℕ) :
    ∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f =
      (Real.sqrt (Fintype.card F) : ℂ) ^ n * PaperLib.Matrix.unitaryGroup.symPowerTrace Θ n := by
  let L_ps : PowerSeries ℂ := ((dirichletLPoly Q χ : ℂ[X]) : PowerSeries ℂ)
  let M_ps : PowerSeries ℂ :=
    PowerSeries.mk fun m ↦
      ∑ f ∈ monicOfDegreeFinset F m, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f
  let S_ps : PowerSeries ℂ := PowerSeries.mk fun m ↦
    (Real.sqrt (Fintype.card F) : ℂ) ^ m * PaperLib.Matrix.unitaryGroup.symPowerTrace Θ m
  have hLM : L_ps * M_ps = 1 := coe_dirichletLPoly_mul_moebiusSeries hQ hd hχ
  have hLS : L_ps * S_ps = 1 := by
    dsimp only [L_ps, S_ps]; rw [isFrobeniusUnitary_iff.mp hΘ]
    exact PaperLib.Matrix.unitaryGroup.coe_det_one_sub_C_mul_X_smul_mul_mk_symPowerTrace Θ
      (Real.sqrt (Fintype.card F) : ℂ)
  have hMS : M_ps = S_ps := by
    calc M_ps = M_ps * (L_ps * S_ps) := by rw [hLS, mul_one]
      _ = (L_ps * M_ps) * S_ps := by ring
      _ = S_ps := by rw [hLM, one_mul]
  simpa only [M_ps, S_ps, PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) hMS

/-- Norm identity $\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)\bigr\| =
(\sqrt{|F|})^n \|\mathrm{Tr}\,\mathrm{Sym}^n(\Theta)\|$ for `IsFrobeniusUnitary Q χ Θ`. -/
theorem norm_sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary {Q : F[X]} (hQ : Q.Monic)
    (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ) (n : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f‖ =
      Real.sqrt (Fintype.card F) ^ n * ‖PaperLib.Matrix.unitaryGroup.symPowerTrace Θ n‖ := by
  rw [sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary hQ hd hχ hΘ n, norm_mul, norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- **Even-power norm identity for Möbius-twisted character sums**: for all $n, k \in \mathbb{N}$,
$\bigl\|\sum_{f \in \mathcal{M}_{n, q}} \mu(f)\,\chi(f)\bigr\|^{2k} =
|F|^{n k}\,\|\mathrm{Tr}\,\mathrm{Sym}^n(\Theta)\|^{2k}$. -/
theorem norm_sum_polyMoebius_mul_polyEval_pow_two_mul_of_isFrobeniusUnitary {Q : F[X]}
    (hQ : Q.Monic) (hd : 1 ≤ Q.natDegree) {χ : MulChar (F[X] ⧸ Ideal.span {Q}) ℂ} (hχ : χ ≠ 1)
    {Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ} (hΘ : IsFrobeniusUnitary Q χ Θ)
    (n k : ℕ) :
    ‖∑ f ∈ monicOfDegreeFinset F n, (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f‖ ^ (2 * k) =
      (Fintype.card F : ℝ) ^ (n * k) *
        ‖PaperLib.Matrix.unitaryGroup.symPowerTrace Θ n‖ ^ (2 * k) := by
  rw [norm_sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary hQ hd hχ hΘ n, mul_pow, ← pow_mul,
    show n * (2 * k) = 2 * (n * k) by ring, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
end FrobeniusUnitary

/-! ### 5. Concrete Non-Vacuity Benchmark over `ZMod 5` -/

section Benchmark
/-- **Non-vacuity benchmark over $\mathbb{F}_5$** ($Q = X(X - 1)$, $\deg Q = 2$): there exist
$\chi \in \mathcal{X}_{\mathrm{odd}}^{\mathrm{prim}}(Q)$ and $\Theta \in \mathrm{U}(1)$ (`Fin 1`)
with `IsFrobeniusUnitary Q χ Θ`, $\deg L(u, \chi) = 1$, $\|\mathrm{Sc}_1(\Theta)\| = 1$, and
$\bigl\|\sum_{f \in \mathcal{M}_{1, 5}} \mu(f)\,\chi(f)\bigr\| = \sqrt{5}$. -/
theorem exists_oddPrimitive_isFrobeniusUnitary_zmod_five :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let Q : (ZMod 5)[X] := X * (X - C 1)
    ∃ (χ : MulChar ((ZMod 5)[X] ⧸ Ideal.span {Q}) ℂ)
      (Θ : Matrix.unitaryGroup (Fin (Q.natDegree - 1)) ℂ),
      χ ∈ oddPrimitiveChars Q ∧ IsFrobeniusUnitary Q χ Θ ∧ (dirichletLPoly Q χ).natDegree = 1 ∧
        ‖PaperLib.Matrix.unitaryGroup.secularCoeff Θ 1‖ = 1 ∧
        ‖∑ f ∈ monicOfDegreeFinset (ZMod 5) 1,
            (polyMoebius f : ℂ) * PaperLib.MulChar.polyEval χ f‖ =
          Real.sqrt 5 := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  set Q : (ZMod 5)[X] := X * (X - C 1)
  have hQ_mon : Q.Monic := monic_X.mul (monic_X_sub_C (1 : ZMod 5))
  have hQ_deg : Q.natDegree = 2 := by
    dsimp only [Q]; rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero 1), natDegree_X, natDegree_X_sub_C]
  have hsq : Squarefree Q := squarefree_mul_iff.mpr ⟨isRelPrime_iff_isCoprime.mpr ⟨1, -1, by simp⟩,
    irreducible_X.squarefree, (irreducible_X_sub_C (1 : ZMod 5)).squarefree⟩
  obtain ⟨χ, hχ⟩ := oddPrimitiveChars_nonempty hQ_mon hsq (by omega) (by rw [hQ_deg, ZMod.card])
  obtain ⟨hodd, hprim⟩ := (mem_oddPrimitiveChars hQ_mon.ne_zero).mp hχ
  have hΘ := isFrobeniusUnitary_frobeniusUnitary hQ_mon (by omega) hodd hprim
  have hsc1 : ‖PaperLib.Matrix.unitaryGroup.secularCoeff (frobeniusUnitary Q χ) 1‖ = 1 := by
    have h1 := norm_sum_monicOfDegreeFinset_sub_one_of_odd_primitive hQ_mon (by omega) hodd hprim
    rw [hQ_deg, show 2 - 1 = 1 from rfl,
      norm_sum_polyEval_of_isFrobeniusUnitary hQ_mon (by omega) hodd.ne_one hΘ 1, pow_one,
      ZMod.card] at h1
    exact mul_left_cancel₀ (by positivity : Real.sqrt (5 : ℕ) ≠ 0) (by simpa using h1)
  refine ⟨χ, frobeniusUnitary Q χ, hχ, hΘ, ?_, hsc1, ?_⟩
  · rw [natDegree_dirichletLPoly_of_odd_primitive hQ_mon (by omega) hodd hprim, hQ_deg]
  · rw [norm_sum_polyMoebius_mul_polyEval_of_isFrobeniusUnitary hQ_mon (by omega) hodd.ne_one hΘ 1,
      pow_one, PaperLib.Matrix.unitaryGroup.symPowerTrace_one,
      ← PaperLib.Matrix.unitaryGroup.secularCoeff_one, hsc1, mul_one, ZMod.card]
    norm_num
end Benchmark
end PaperLib.Polynomial

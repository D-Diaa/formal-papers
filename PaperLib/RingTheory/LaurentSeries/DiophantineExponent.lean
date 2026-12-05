module

public import PaperLib.RingTheory.LaurentSeries.ContinuedFraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Diophantine Approximation Exponents in Formal Laurent Series $K((z^{-1}))$

Higher-degree Diophantine approximation in $K((z^{-1}))$ over an arbitrary field $K$:
polynomial evaluation and heights (`evalAtInf`, `polyLogHeight`, `polyHeight`), exponents
`approxExpW` ($w_n(\xi)$) and `approxExpLambda` ($\lambda_n(\xi)$), characteristic-free
Sylvester-resultant Liouville inequality ($w_n(\xi) \le d - 1$), rank-nullity Dirichlet theorem
($\lambda_n(\xi) \ge 1/n$), Aggarwal's transference inequality
($n \lambda_n(\xi) + n - 1 \le w_n(\xi)$), and a concrete witness over $\mathbb{F}_2$.

## Main declarations

- `LaurentSeries.evalAtInf`, `LaurentSeries.polyLogHeight`, `LaurentSeries.polyHeight`,
  `LaurentSeries.polyHeight_eq_pow_polyLogHeight`, `LaurentSeries.infAbs_evalAtInf_le`
- `LaurentSeries.HasApproxPoly`, `LaurentSeries.HasSimultApprox`, `LaurentSeries.approxExpW`,
  `LaurentSeries.approxExpLambda`, `LaurentSeries.approxExpW_congr_base`,
  `LaurentSeries.approxExpLambda_congr_base`, `LaurentSeries.approxExpW_mono`,
  `LaurentSeries.approxExpLambda_antitone`, `LaurentSeries.hasApproxPoly_iff_infinite`,
  `LaurentSeries.hasSimultApprox_iff_infinite`
- `LaurentSeries.exists_sylvester_bezout_bound`, `LaurentSeries.liouville_evalAtInf_lower_bound`,
  `LaurentSeries.approxExpW_le_deg_sub_one`, `LaurentSeries.not_isAlgebraic_deg_le_of_lt_approxExpW`
- `LaurentSeries.exists_order_le_of_finDim`, `LaurentSeries.dirichlet_simultaneous_approx`,
  `LaurentSeries.approxExpLambda_ge_inv`
- `LaurentSeries.transference_step`, `LaurentSeries.aggarwal_transference`
- `LaurentSeries.approxExpW_zmodTwo_X_le_one`, `LaurentSeries.approxExpLambda_zmodTwo_X_ge_one`
-/

@[expose] public section

open HahnSeries Polynomial
open scoped ENNReal LaurentSeries Polynomial

namespace LaurentSeries

/-! ### Polynomial Evaluation and Heights at Infinity -/

section PolyHeightEval

variable {K : Type*} [Field K]

/-- Evaluation of $P \in K[z][Y]$ at $\xi \in K((z^{-1}))$ via `polyAtInf`. -/
noncomputable def evalAtInf (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    LaurentSeries K := Polynomial.eval₂ (polyAtInf (K := K)).toRingHom ξ P

lemma evalAtInf_def (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf P ξ = Polynomial.eval₂ (polyAtInf (K := K)).toRingHom ξ P := rfl

@[simp, grind =] theorem evalAtInf_zero (ξ : LaurentSeries K) :
    evalAtInf (0 : Polynomial (Polynomial K)) ξ = 0 := Polynomial.eval₂_zero _ _

@[simp, grind =] theorem evalAtInf_one (ξ : LaurentSeries K) :
    evalAtInf (1 : Polynomial (Polynomial K)) ξ = 1 := Polynomial.eval₂_one _ _

@[simp, grind =] theorem evalAtInf_C (b : Polynomial K) (ξ : LaurentSeries K) :
    evalAtInf (Polynomial.C b) ξ = polyAtInf b := Polynomial.eval₂_C _ _

@[simp, grind =] theorem evalAtInf_X (ξ : LaurentSeries K) :
    evalAtInf (Polynomial.X : Polynomial (Polynomial K)) ξ = ξ := Polynomial.eval₂_X _ _

@[simp, grind =] theorem evalAtInf_add (P Q : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf (P + Q) ξ = evalAtInf P ξ + evalAtInf Q ξ := Polynomial.eval₂_add _ _

@[simp, grind =] theorem evalAtInf_sub (P Q : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf (P - Q) ξ = evalAtInf P ξ - evalAtInf Q ξ := Polynomial.eval₂_sub _

@[simp, grind =] theorem evalAtInf_neg (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf (-P) ξ = -evalAtInf P ξ := Polynomial.eval₂_neg _

@[simp, grind =] theorem evalAtInf_mul (P Q : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf (P * Q) ξ = evalAtInf P ξ * evalAtInf Q ξ := Polynomial.eval₂_mul _ _

@[simp, grind =] theorem evalAtInf_pow (P : Polynomial (Polynomial K)) (n : ℕ)
    (ξ : LaurentSeries K) : evalAtInf (P ^ n) ξ = evalAtInf P ξ ^ n := Polynomial.eval₂_pow _ _ _

theorem evalAtInf_eq_sum (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    evalAtInf P ξ = ∑ i ∈ P.support, polyAtInf (P.coeff i) * ξ ^ i := Polynomial.eval₂_eq_sum

theorem evalAtInf_eq_sum_range (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) {N : ℕ}
    (hN : P.natDegree < N) : evalAtInf P ξ = ∑ i ∈ Finset.range N, polyAtInf (P.coeff i) * ξ ^ i :=
  Polynomial.eval₂_eq_sum_range' _ hN _

/-- Evaluation of $P \in K[z][Y]$ at $\xi \in K((z^{-1}))$ agrees with `Polynomial.aeval` of the
mapped polynomial in $K(z)[Y]$ under `ratFuncAtInf`. -/
theorem evalAtInf_eq_aeval_ratFuncAtInf (P : Polynomial (Polynomial K)) (ξ : LaurentSeries K) :
    let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
    evalAtInf P ξ = Polynomial.aeval ξ (P.map (algebraMap (Polynomial K) (RatFunc K))) := by
  dsimp only; let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
  rw [evalAtInf_def, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1; exact (RingHom.ext fun b ↦ ratFuncAtInf_algebraMap b).symm

/-- Integer log-height $\mathrm{logH}(P) = \max_i \deg_z(p_i)$ of $P \in K[z][Y]$. -/
noncomputable def polyLogHeight (P : Polynomial (Polynomial K)) : ℕ :=
  P.support.sup fun i ↦ (P.coeff i).natDegree

lemma polyLogHeight_def (P : Polynomial (Polynomial K)) :
    polyLogHeight P = P.support.sup fun i ↦ (P.coeff i).natDegree := rfl

@[simp, grind =] theorem polyLogHeight_zero :
    polyLogHeight (0 : Polynomial (Polynomial K)) = 0 := by simp [polyLogHeight_def]

@[simp, grind =] theorem polyLogHeight_C (b : Polynomial K) :
    polyLogHeight (Polynomial.C b) = b.natDegree := by
  by_cases hb : b = 0
  · subst hb; simp
  · rw [polyLogHeight_def, Polynomial.support_C hb, Finset.sup_singleton, Polynomial.coeff_C_zero]

@[simp, grind =] theorem polyLogHeight_X :
    polyLogHeight (Polynomial.X : Polynomial (Polynomial K)) = 0 := by
  rw [polyLogHeight_def, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    Polynomial.natDegree_one]

theorem natDegree_coeff_le_polyLogHeight (P : Polynomial (Polynomial K)) (i : ℕ) :
    (P.coeff i).natDegree ≤ polyLogHeight P := by
  by_cases hi : P.coeff i = 0
  · simp [hi]
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natDegree) (Polynomial.mem_support_iff.mpr hi)

theorem polyLogHeight_le_iff {P : Polynomial (Polynomial K)} {B : ℕ} :
    polyLogHeight P ≤ B ↔ ∀ i, (P.coeff i).natDegree ≤ B :=
  ⟨fun h i ↦ (natDegree_coeff_le_polyLogHeight P i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

theorem exists_coeff_natDegree_eq_polyLogHeight {P : Polynomial (Polynomial K)} (hP : P ≠ 0) :
    ∃ i ∈ P.support, (P.coeff i).natDegree = polyLogHeight P := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image P.support (fun j ↦ (P.coeff j).natDegree)
    (Polynomial.support_nonempty.mpr hP)
  exact ⟨i, hi, le_antisymm (natDegree_coeff_le_polyLogHeight P i) (Finset.sup_le hmax)⟩

/-- Base-$q$ height $H_q(P) = \max_i |p_i|_q$ of $P \in K[z][Y]$ (with $H_q(0) = 0$). -/
noncomputable def polyHeight (q : ℝ) (P : Polynomial (Polynomial K)) : ℝ := by
  classical exact if P = 0 then 0 else q ^ (polyLogHeight P : ℕ)

@[simp, grind =] theorem polyHeight_zero (q : ℝ) :
    polyHeight q (0 : Polynomial (Polynomial K)) = 0 := by classical simp [polyHeight]

theorem polyHeight_eq_pow_polyLogHeight {q : ℝ} {P : Polynomial (Polynomial K)} (hP : P ≠ 0) :
    polyHeight q P = q ^ (polyLogHeight P : ℕ) := by classical simp [polyHeight, hP]

theorem polyHeight_nonneg {q : ℝ} (hq : 1 < q) (P : Polynomial (Polynomial K)) :
    0 ≤ polyHeight q P := by
  by_cases hP : P = 0 <;> [simp [hP]; (rw [polyHeight_eq_pow_polyLogHeight hP]; positivity)]

theorem polyHeight_ge_one_of_ne_zero {q : ℝ} (hq : 1 < q) {P : Polynomial (Polynomial K)}
    (hP : P ≠ 0) : 1 ≤ polyHeight q P := by
  rw [polyHeight_eq_pow_polyLogHeight hP]; exact one_le_pow₀ hq.le

theorem polyHeight_pos_of_ne_zero {q : ℝ} (hq : 1 < q) {P : Polynomial (Polynomial K)}
    (hP : P ≠ 0) : 0 < polyHeight q P :=
  lt_of_lt_of_le zero_lt_one (polyHeight_ge_one_of_ne_zero hq hP)

@[simp] theorem polyHeight_eq_zero_iff {q : ℝ} (hq : 1 < q) {P : Polynomial (Polynomial K)} :
    polyHeight q P = 0 ↔ P = 0 :=
  ⟨fun h ↦ by_contra fun hP ↦ (polyHeight_pos_of_ne_zero hq hP).ne' h,
    fun h ↦ h ▸ polyHeight_zero q⟩

theorem infAbs_coeff_le_polyHeight {q : ℝ} (hq : 1 < q) (P : Polynomial (Polynomial K)) (i : ℕ) :
    infAbs q (polyAtInf (P.coeff i)) ≤ polyHeight q P := by
  by_cases hP : P = 0; · simp [hP]
  by_cases hc : P.coeff i = 0; · simp [hc, polyHeight_nonneg hq]
  rw [infAbs_polyAtInf hc, polyHeight_eq_pow_polyLogHeight hP]
  exact pow_le_pow_right₀ hq.le (natDegree_coeff_le_polyLogHeight P i)

/-- The height $H_q(P)$ equals the maximum of $|p_i|_q$ over $0 \le i \le \deg P$. -/
theorem polyHeight_eq_sup'_range {q : ℝ} (hq : 1 < q) (P : Polynomial (Polynomial K)) :
    polyHeight q P =
      (Finset.range (P.natDegree + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
        (fun i ↦ infAbs q (polyAtInf (P.coeff i))) := by
  by_cases hP : P = 0; · subst hP; simp
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ infAbs_coeff_le_polyHeight hq P i)
  obtain ⟨i, hi, hdeg⟩ := exists_coeff_natDegree_eq_polyLogHeight hP
  have hle := Finset.le_sup' (f := fun j ↦ infAbs q (polyAtInf (P.coeff j)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))
  rwa [infAbs_polyAtInf (Polynomial.mem_support_iff.mp hi), hdeg,
    ← polyHeight_eq_pow_polyLogHeight hP] at hle

@[simp, grind =] theorem polyHeight_C {q : ℝ} (b : Polynomial K) :
    polyHeight q (Polynomial.C b) = infAbs q (polyAtInf b) := by
  by_cases hb : b = 0; · subst hb; simp
  rw [polyHeight_eq_pow_polyLogHeight (Polynomial.C_ne_zero.mpr hb), polyLogHeight_C,
    infAbs_polyAtInf hb]

@[simp, grind =] theorem polyHeight_X (q : ℝ) :
    polyHeight q (Polynomial.X : Polynomial (Polynomial K)) = 1 := by
  rw [polyHeight_eq_pow_polyLogHeight Polynomial.X_ne_zero, polyLogHeight_X, pow_zero]

/-- Ultrametric upper bound for sums in $K((z^{-1}))$. -/
theorem infAbs_sum_le {ι : Type*} {q : ℝ} (hq : 1 < q) (s : Finset ι)
    (f : ι → LaurentSeries K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, infAbs q (f i) ≤ M) :
    infAbs q (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (infAbs_add_le_max hq _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Ultrametric upper bound $|P(\xi)|_q \le H_q(P) \cdot \max(1, |\xi|_q)^{\deg P}$. -/
theorem infAbs_evalAtInf_le {q : ℝ} (hq : 1 < q) (P : Polynomial (Polynomial K))
    (ξ : LaurentSeries K) :
    infAbs q (evalAtInf P ξ) ≤ polyHeight q P * (max 1 (infAbs q ξ)) ^ P.natDegree := by
  rw [evalAtInf_eq_sum]
  refine infAbs_sum_le hq P.support _
    (mul_nonneg (polyHeight_nonneg hq P) (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))
    fun i hi ↦ ?_
  rw [infAbs_mul hq, infAbs_pow hq]
  exact mul_le_mul (infAbs_coeff_le_polyHeight hq P i)
    ((pow_le_pow_left₀ (infAbs_nonneg hq ξ) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Polynomial.le_natDegree_of_mem_supp i hi)))
    (pow_nonneg (infAbs_nonneg hq ξ) _) (polyHeight_nonneg hq P)

end PolyHeightEval

/-! ### Diophantine Approximation Exponents $w_n(\xi)$ and $\lambda_n(\xi)$ -/

section Exponents

variable {K : Type*} [Field K]

/-- Admissibility of exponent $w$ for degree-$n$ polynomial approximation to $\xi \in K((z^{-1}))$:
$0 < |P(\xi)|_q < H_q(P)^{-w}$ admits nonzero solutions $P$ of degree $\le n$ and arbitrarily
large height $H_q(P)$. -/
def HasApproxPoly (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) (w : ℝ) : Prop :=
  ∀ H : ℝ, ∃ P : Polynomial (Polynomial K),
    P ≠ 0 ∧ P.natDegree ≤ n ∧ H < polyHeight q P ∧
      0 < infAbs q (evalAtInf P ξ) ∧ infAbs q (evalAtInf P ξ) < (polyHeight q P) ^ (-w)

lemma hasApproxPoly_def (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) (w : ℝ) :
    HasApproxPoly q n ξ w ↔
      ∀ H : ℝ, ∃ P : Polynomial (Polynomial K),
        P ≠ 0 ∧ P.natDegree ≤ n ∧ H < polyHeight q P ∧
          0 < infAbs q (evalAtInf P ξ) ∧ infAbs q (evalAtInf P ξ) < (polyHeight q P) ^ (-w) :=
  Iff.rfl

/-- Admissibility of exponent $l$ for degree-$n$ simultaneous approximation to $\xi$:
$0 < \max_{1 \le i \le n} \|Q \xi^i\|_q < |Q|_q^{-l}$ admits nonzero solutions $Q \in K[z]$ of
arbitrarily large $|Q|_q$. -/
def HasSimultApprox (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) (l : ℝ) : Prop :=
  ∀ H : ℝ, ∃ Q : Polynomial K,
    Q ≠ 0 ∧ H < infAbs q (polyAtInf Q) ∧
      (∃ i ∈ Finset.Icc 1 n, 0 < infFracAbs q (polyAtInf Q * ξ ^ i)) ∧
      (∀ i ∈ Finset.Icc 1 n, infFracAbs q (polyAtInf Q * ξ ^ i) < (infAbs q (polyAtInf Q)) ^ (-l))

lemma hasSimultApprox_def (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) (l : ℝ) :
    HasSimultApprox q n ξ l ↔
      ∀ H : ℝ, ∃ Q : Polynomial K,
        Q ≠ 0 ∧ H < infAbs q (polyAtInf Q) ∧
          (∃ i ∈ Finset.Icc 1 n, 0 < infFracAbs q (polyAtInf Q * ξ ^ i)) ∧
          (∀ i ∈ Finset.Icc 1 n,
            infFracAbs q (polyAtInf Q * ξ ^ i) < (infAbs q (polyAtInf Q)) ^ (-l)) := Iff.rfl

/-- Higher-degree polynomial approximation exponent $w_n(\xi) \in [0, \infty]$ at base $q > 1$. -/
noncomputable def approxExpW (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) : ℝ≥0∞ :=
  ⨆ (w : ℝ) (_ : HasApproxPoly q n ξ w), ENNReal.ofReal w

lemma approxExpW_def (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) :
    approxExpW q n ξ = ⨆ (w : ℝ) (_ : HasApproxPoly q n ξ w), ENNReal.ofReal w := rfl

/-- Higher-degree simultaneous approximation exponent $\lambda_n(\xi) \in [0, \infty]$ at base
$q > 1$. -/
noncomputable def approxExpLambda (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) : ℝ≥0∞ :=
  ⨆ (l : ℝ) (_ : HasSimultApprox q n ξ l), ENNReal.ofReal l

lemma approxExpLambda_def (q : ℝ) (n : ℕ) (ξ : LaurentSeries K) :
    approxExpLambda q n ξ = ⨆ (l : ℝ) (_ : HasSimultApprox q n ξ l), ENNReal.ofReal l := rfl

theorem le_approxExpW {q : ℝ} {n : ℕ} {ξ : LaurentSeries K} {w : ℝ}
    (h : HasApproxPoly q n ξ w) : ENNReal.ofReal w ≤ approxExpW q n ξ :=
  le_iSup_of_le w (le_iSup_of_le h le_rfl)

theorem approxExpW_le_iff {q : ℝ} {n : ℕ} {ξ : LaurentSeries K} {a : ℝ≥0∞} :
    approxExpW q n ξ ≤ a ↔ ∀ w : ℝ, HasApproxPoly q n ξ w → ENNReal.ofReal w ≤ a := by
  simp [approxExpW_def]

theorem le_approxExpLambda {q : ℝ} {n : ℕ} {ξ : LaurentSeries K} {l : ℝ}
    (h : HasSimultApprox q n ξ l) : ENNReal.ofReal l ≤ approxExpLambda q n ξ :=
  le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem approxExpLambda_le_iff {q : ℝ} {n : ℕ} {ξ : LaurentSeries K} {a : ℝ≥0∞} :
    approxExpLambda q n ξ ≤ a ↔ ∀ l : ℝ, HasSimultApprox q n ξ l → ENNReal.ofReal l ≤ a := by
  simp [approxExpLambda_def]

theorem HasApproxPoly.mono_exp {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K} {w w' : ℝ}
    (hw : w' ≤ w) (h : HasApproxPoly q n ξ w) : HasApproxPoly q n ξ w' := fun H ↦ by
  obtain ⟨P, hP, hdeg, hH, hpos, hlt⟩ := h H
  exact ⟨P, hP, hdeg, hH, hpos, lt_of_lt_of_le hlt
    (Real.rpow_le_rpow_of_exponent_le (polyHeight_ge_one_of_ne_zero hq hP) (neg_le_neg hw))⟩

theorem HasApproxPoly.mono_deg {q : ℝ} {m n : ℕ} (hmn : m ≤ n) {ξ : LaurentSeries K} {w : ℝ}
    (h : HasApproxPoly q m ξ w) : HasApproxPoly q n ξ w := fun H ↦
  let ⟨P, hP, hdeg, hH, hpos, hlt⟩ := h H; ⟨P, hP, hdeg.trans hmn, hH, hpos, hlt⟩

/-- Monotonicity of $w_n(\xi)$ in $n$: $m \le n \implies w_m(\xi) \le w_n(\xi)$. -/
theorem approxExpW_mono {q : ℝ} {m n : ℕ} (hmn : m ≤ n) (ξ : LaurentSeries K) :
    approxExpW q m ξ ≤ approxExpW q n ξ :=
  approxExpW_le_iff.mpr fun _ hw ↦ le_approxExpW (hw.mono_deg hmn)

theorem HasSimultApprox.mono_exp {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K} {l l' : ℝ}
    (hl : l' ≤ l) (h : HasSimultApprox q n ξ l) : HasSimultApprox q n ξ l' := fun H ↦ by
  obtain ⟨Q, hQ, hH, hpos, hlt⟩ := h H
  refine ⟨Q, hQ, hH, hpos, fun i hi ↦ lt_of_lt_of_le (hlt i hi) ?_⟩
  exact Real.rpow_le_rpow_of_exponent_le (by rw [infAbs_polyAtInf hQ]; exact one_le_pow₀ hq.le)
    (neg_le_neg hl)

/-- Irrationality implies $\pi_{\ge 1}(Q \xi) \neq 0$ for every nonzero $Q \in K[z]$. -/
private theorem tailCutoffProj_mul_ne_zero_of_irrational {ξ : LaurentSeries K}
    (hirr : ξ ∉ Set.range (ratFuncAtInf (K := K))) {Q : Polynomial K} (hQ : Q ≠ 0) :
    tailCutoffProj K 1 (polyAtInf Q * ξ) ≠ 0 := fun h0 ↦ hirr <| by
  refine ⟨algebraMap (Polynomial K) (RatFunc K) (polyPartAtInf (polyAtInf Q * ξ)) /
    algebraMap (Polynomial K) (RatFunc K) Q, ?_⟩
  have hsplit := polarCutoffProj_add_tailCutoffProj_apply K 1 (polyAtInf Q * ξ)
  rw [h0, add_zero, ← polyAtInf_polyPartAtInf] at hsplit
  rw [ratFuncAtInf_div, hsplit, mul_div_cancel_left₀ _ (mt polyAtInf_eq_zero_iff.mp hQ)]

/-- Every degree-$n$ simultaneous approximation to irrational $\xi$ restricts to $1 \le m \le n$. -/
theorem HasSimultApprox.anti_deg {q : ℝ} (hq : 1 < q) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {ξ : LaurentSeries K} (hirr : ξ ∉ Set.range (ratFuncAtInf (K := K))) {l : ℝ}
    (h : HasSimultApprox q n ξ l) : HasSimultApprox q m ξ l := fun H ↦ by
  obtain ⟨Q, hQ, hH, _, hlt⟩ := h H
  refine ⟨Q, hQ, hH, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩, ?_⟩, fun i hi ↦ hlt i
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hmn⟩)⟩
  rw [pow_one, infFracAbs_def, infAbs_pos_iff hq]
  exact tailCutoffProj_mul_ne_zero_of_irrational hirr hQ

/-- Antitonicity of $\lambda_n(\xi)$ for irrational $\xi$: $1 \le m \le n \implies
\lambda_n(\xi) \le \lambda_m(\xi)$. -/
theorem approxExpLambda_antitone {q : ℝ} (hq : 1 < q) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {ξ : LaurentSeries K} (hirr : ξ ∉ Set.range (ratFuncAtInf (K := K))) :
    approxExpLambda q n ξ ≤ approxExpLambda q m ξ :=
  approxExpLambda_le_iff.mpr fun _ hl ↦ le_approxExpLambda (hl.anti_deg hq hm hmn hirr)

theorem hasApproxPoly_of_lt_approxExpW {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K} {w : ℝ}
    (hw : ENNReal.ofReal w < approxExpW q n ξ) : HasApproxPoly q n ξ w := by
  rw [approxExpW_def, lt_iSup_iff] at hw; obtain ⟨w', hw'⟩ := hw
  rw [lt_iSup_iff] at hw'; obtain ⟨hP, hlt⟩ := hw'
  exact hP.mono_exp hq ((ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1.le)

theorem hasSimultApprox_of_lt_approxExpLambda {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K}
    {l : ℝ} (hl : ENNReal.ofReal l < approxExpLambda q n ξ) : HasSimultApprox q n ξ l := by
  rw [approxExpLambda_def, lt_iSup_iff] at hl; obtain ⟨l', hl'⟩ := hl
  rw [lt_iSup_iff] at hl'; obtain ⟨hS, hlt⟩ := hl'
  exact hS.mono_exp hq ((ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1.le)

/-- Base-free characterization of `HasApproxPoly` in terms of `polyLogHeight` and `order`. -/
theorem hasApproxPoly_iff_order {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K} {w : ℝ} :
    HasApproxPoly q n ξ w ↔
      ∀ B : ℕ, ∃ P : Polynomial (Polynomial K),
        P ≠ 0 ∧ P.natDegree ≤ n ∧ B < polyLogHeight P ∧
          evalAtInf P ξ ≠ 0 ∧ w * (polyLogHeight P : ℝ) < ((evalAtInf P ξ).order : ℝ) := by
  have hrew (P : Polynomial (Polynomial K)) (hP : P ≠ 0) (hev : evalAtInf P ξ ≠ 0) :
      infAbs q (evalAtInf P ξ) < (polyHeight q P) ^ (-w) ↔
        w * (polyLogHeight P : ℝ) < ((evalAtInf P ξ).order : ℝ) := by
    rw [infAbs_of_ne_zero hev, polyHeight_eq_pow_polyLogHeight hP, ← Real.rpow_intCast,
      ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.rpow_lt_rpow_left_iff hq]
    simp only [Int.cast_neg]; constructor <;> intro h <;> linarith
  refine ⟨fun h B ↦ ?_, fun h H ↦ ?_⟩
  · obtain ⟨P, hP, hdeg, hH, hpos, hlt⟩ := h (q ^ B)
    have hev := (infAbs_pos_iff hq).mp hpos
    rw [polyHeight_eq_pow_polyLogHeight hP] at hH
    exact ⟨P, hP, hdeg, (pow_lt_pow_iff_right₀ hq).mp hH, hev, (hrew P hP hev).mp hlt⟩
  · obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt H hq
    obtain ⟨P, hP, hdeg, hlog, hev, hord⟩ := h B
    refine ⟨P, hP, hdeg, ?_, (infAbs_pos_iff hq).mpr hev, (hrew P hP hev).mpr hord⟩
    rw [polyHeight_eq_pow_polyLogHeight hP]; exact lt_trans hB (pow_lt_pow_right₀ hq hlog)

/-- Base independence of `approxExpW`: for any $q_1, q_2 > 1$,
`approxExpW q₁ n ξ = approxExpW q₂ n ξ`. -/
theorem approxExpW_congr_base {q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) (n : ℕ)
    (ξ : LaurentSeries K) : approxExpW q₁ n ξ = approxExpW q₂ n ξ := by
  simp only [approxExpW_def, (hasApproxPoly_iff_order hq₁).trans (hasApproxPoly_iff_order hq₂).symm]

/-- Base-free characterization of `HasSimultApprox` for $q > 1$. -/
theorem hasSimultApprox_iff_order {q : ℝ} (hq : 1 < q) {n : ℕ} {ξ : LaurentSeries K} {l : ℝ} :
    HasSimultApprox q n ξ l ↔
      ∀ B : ℕ, ∃ Q : Polynomial K,
        Q ≠ 0 ∧ B < Q.natDegree ∧
          (∃ i ∈ Finset.Icc 1 n, tailCutoffProj K 1 (polyAtInf Q * ξ ^ i) ≠ 0) ∧
          (∀ i ∈ Finset.Icc 1 n,
            tailCutoffProj K 1 (polyAtInf Q * ξ ^ i) = 0 ∨
              l * (Q.natDegree : ℝ) <
                ((tailCutoffProj K 1 (polyAtInf Q * ξ ^ i)).order : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hrew (Q : Polynomial K) (hQ : Q ≠ 0) (i : ℕ) :
      infFracAbs q (polyAtInf Q * ξ ^ i) < (infAbs q (polyAtInf Q)) ^ (-l) ↔
        tailCutoffProj K 1 (polyAtInf Q * ξ ^ i) = 0 ∨
          l * (Q.natDegree : ℝ) < ((tailCutoffProj K 1 (polyAtInf Q * ξ ^ i)).order : ℝ) := by
    rw [infFracAbs_def, infAbs_polyAtInf hQ]
    by_cases ht : tailCutoffProj K 1 (polyAtInf Q * ξ ^ i) = 0
    · simp only [ht, infAbs_zero, true_or, iff_true]; exact Real.rpow_pos_of_pos (pow_pos hqpos _) _
    · simp only [ht, false_or]
      rw [infAbs_of_ne_zero ht, ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hqpos.le, Real.rpow_lt_rpow_left_iff hq]
      simp only [Int.cast_neg]; constructor <;> intro h <;> linarith
  refine ⟨fun h B ↦ ?_, fun h H ↦ ?_⟩
  · obtain ⟨Q, hQ, hH, ⟨i₀, hi₀, hpos⟩, hlt⟩ := h (q ^ B)
    rw [infAbs_polyAtInf hQ] at hH; rw [infFracAbs_def, infAbs_pos_iff hq] at hpos
    exact ⟨Q, hQ, (pow_lt_pow_iff_right₀ hq).mp hH, ⟨i₀, hi₀, hpos⟩,
      fun i hi ↦ (hrew Q hQ i).mp (hlt i hi)⟩
  · obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt H hq
    obtain ⟨Q, hQ, hdeg, ⟨i₀, hi₀, hne⟩, hord⟩ := h B
    refine ⟨Q, hQ, ?_, ⟨i₀, hi₀, by rwa [infFracAbs_def, infAbs_pos_iff hq]⟩,
      fun i hi ↦ (hrew Q hQ i).mpr (hord i hi)⟩
    rw [infAbs_polyAtInf hQ]; exact lt_trans hB (pow_lt_pow_right₀ hq hdeg)

/-- Base independence of `approxExpLambda`: for any $q_1, q_2 > 1$,
`approxExpLambda q₁ n ξ = approxExpLambda q₂ n ξ`. -/
theorem approxExpLambda_congr_base {q₁ q₂ : ℝ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) (n : ℕ)
    (ξ : LaurentSeries K) : approxExpLambda q₁ n ξ = approxExpLambda q₂ n ξ := by
  simp only [approxExpLambda_def,
    (hasSimultApprox_iff_order hq₁).trans (hasSimultApprox_iff_order hq₂).symm]

private theorem finite_poly_natDegree_le [Finite K] (B : ℕ) :
    { Q : Polynomial K | Q.natDegree ≤ B }.Finite := by
  refine Set.Finite.of_finite_image (Set.toFinite _)
    (f := fun Q : Polynomial K ↦ fun j : Fin (B + 1) ↦ Q.coeff j.1) fun P hP Q hQ heq ↦ ?_
  ext k; by_cases hk : k < B + 1
  · exact congrFun heq ⟨k, hk⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (not_lt.mp hk)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (not_lt.mp hk))]

private theorem finite_bivar_poly_le [Finite K] (n B : ℕ) :
    { P : Polynomial (Polynomial K) | P.natDegree ≤ n ∧ polyLogHeight P ≤ B }.Finite := by
  refine Set.Finite.of_finite_image (Set.toFinite _)
    (f := fun P : Polynomial (Polynomial K) ↦ fun (i : Fin (n + 1)) (j : Fin (B + 1)) ↦
      (P.coeff i.1).coeff j.1) fun P hP Q hQ heq ↦ ?_
  ext i j; by_cases hi : i < n + 1
  · by_cases hj : j < B + 1
    · exact congrFun (congrFun heq ⟨i, hi⟩) ⟨j, hj⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt ((natDegree_coeff_le_polyLogHeight P i).trans hP.2) (not_lt.mp hj)),
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt ((natDegree_coeff_le_polyLogHeight Q i).trans hQ.2) (not_lt.mp hj))]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 (not_lt.mp hi)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ.1 (not_lt.mp hi))]

/-- Over a finite field $K$, `HasApproxPoly q n ξ w` is equivalent to the infinitude of the set
of nonzero polynomials $P \in K[z][Y]$ of degree $\le n$ satisfying
$0 < |P(\xi)|_q < H_q(P)^{-w}$. -/
theorem hasApproxPoly_iff_infinite [Finite K] {q : ℝ} (hq : 1 < q) {n : ℕ}
    {ξ : LaurentSeries K} {w : ℝ} :
    HasApproxPoly q n ξ w ↔
      { P : Polynomial (Polynomial K) |
        P ≠ 0 ∧ P.natDegree ≤ n ∧ 0 < infAbs q (evalAtInf P ξ) ∧
          infAbs q (evalAtInf P ξ) < (polyHeight q P) ^ (-w) }.Infinite := by
  set S := { P : Polynomial (Polynomial K) |
    P ≠ 0 ∧ P.natDegree ≤ n ∧ 0 < infAbs q (evalAtInf P ξ) ∧
      infAbs q (evalAtInf P ξ) < (polyHeight q P) ^ (-w) }
  refine ⟨fun h hfin ↦ ?_, fun hinf H ↦ ?_⟩
  · by_cases hne : S.Nonempty
    · obtain ⟨P₀, hP₀⟩ := hne
      obtain ⟨P, hP, hdeg, hH, hpos, hlt⟩ :=
        h (hfin.toFinset.sup' ⟨P₀, hfin.mem_toFinset.mpr hP₀⟩ (polyHeight q))
      exact (Finset.le_sup' (polyHeight q) (hfin.mem_toFinset.mpr ⟨hP, hdeg, hpos, hlt⟩)).not_gt hH
    · obtain ⟨P, hP, hdeg, _, hpos, hlt⟩ := h 0; exact hne ⟨P, hP, hdeg, hpos, hlt⟩
  · obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt H hq
    have hsub : (S ∩ { P | P.natDegree ≤ n ∧ polyLogHeight P ≤ B }).Finite :=
      (finite_bivar_poly_le n B).subset Set.inter_subset_right
    obtain ⟨P, hPS, hPnot⟩ := (hinf.sdiff hsub).nonempty
    have hlog_gt : B < polyLogHeight P := by
      by_contra hle; exact hPnot ⟨hPS, hPS.2.1, not_lt.mp hle⟩
    refine ⟨P, hPS.1, hPS.2.1, ?_, hPS.2.2.1, hPS.2.2.2⟩
    rw [polyHeight_eq_pow_polyLogHeight hPS.1]; exact lt_trans hB (pow_lt_pow_right₀ hq hlog_gt)

/-- Over a finite field $K$, `HasSimultApprox q n ξ l` is equivalent to the infinitude of the set
of nonzero polynomials $Q \in K[z]$ satisfying
$0 < \max_{1 \le i \le n} \|Q \xi^i\|_q < |Q|_q^{-l}$. -/
theorem hasSimultApprox_iff_infinite [Finite K] {q : ℝ} (hq : 1 < q) {n : ℕ}
    {ξ : LaurentSeries K} {l : ℝ} :
    HasSimultApprox q n ξ l ↔
      { Q : Polynomial K |
        Q ≠ 0 ∧ (∃ i ∈ Finset.Icc 1 n, 0 < infFracAbs q (polyAtInf Q * ξ ^ i)) ∧
          (∀ i ∈ Finset.Icc 1 n,
            infFracAbs q (polyAtInf Q * ξ ^ i) < (infAbs q (polyAtInf Q)) ^ (-l)) }.Infinite := by
  set S := { Q : Polynomial K |
    Q ≠ 0 ∧ (∃ i ∈ Finset.Icc 1 n, 0 < infFracAbs q (polyAtInf Q * ξ ^ i)) ∧
      (∀ i ∈ Finset.Icc 1 n,
        infFracAbs q (polyAtInf Q * ξ ^ i) < (infAbs q (polyAtInf Q)) ^ (-l)) }
  refine ⟨fun h hfin ↦ ?_, fun hinf H ↦ ?_⟩
  · by_cases hne : S.Nonempty
    · obtain ⟨Q₀, hQ₀⟩ := hne
      obtain ⟨Q, hQ, hH, hpos, hlt⟩ := h (hfin.toFinset.sup' ⟨Q₀, hfin.mem_toFinset.mpr hQ₀⟩
        (fun Q ↦ infAbs q (polyAtInf Q)))
      exact (Finset.le_sup' (fun Q ↦ infAbs q (polyAtInf Q))
        (hfin.mem_toFinset.mpr ⟨hQ, hpos, hlt⟩)).not_gt hH
    · obtain ⟨Q, hQ, _, hpos, hlt⟩ := h 0; exact hne ⟨Q, hQ, hpos, hlt⟩
  · obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt H hq
    have hsub : (S ∩ { Q : Polynomial K | Q.natDegree ≤ B }).Finite :=
      (finite_poly_natDegree_le B).subset Set.inter_subset_right
    obtain ⟨Q, hQS, hQnot⟩ := (hinf.sdiff hsub).nonempty
    have hdeg_gt : B < Q.natDegree := by by_contra hle; exact hQnot ⟨hQS, not_lt.mp hle⟩
    refine ⟨Q, hQS.1, ?_, hQS.2.1, hQS.2.2⟩
    rw [infAbs_polyAtInf hQS.1]; exact lt_trans hB (pow_lt_pow_right₀ hq hdeg_gt)

end Exponents

/-! ### Sylvester-Resultant Liouville Inequality -/

section Liouville

variable {K : Type*} [Field K]

/-- Column-sum degree bound for an entry of `A.adjugate` over $K[z]$. -/
private theorem natDegree_adjugate_le_sum_col {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (Polynomial K)) (c : Fin N → ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ c j) (u v : Fin N) :
    (A.adjugate u v).natDegree ≤ ∑ j ∈ Finset.univ.erase u, c j := by
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  refine (?_ : (↑↑(Equiv.Perm.sign σ) *
      ∏ j : Fin N, (A.updateRow v (Pi.single u 1)) (σ j) j).natDegree ≤
    (∏ j : Fin N, (A.updateRow v (Pi.single u 1)) (σ j) j).natDegree).trans ?_
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  by_cases hσ : σ u = v
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u), hσ,
      Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [Matrix.updateRow_ne fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective (h.trans hσ.symm))]
    exact hA (σ j) j
  · rw [Finset.prod_eq_zero (Finset.mem_univ (σ.symm v)), Polynomial.natDegree_zero]
    · exact Nat.zero_le _
    · have hsym : σ (σ.symm v) = v := σ.apply_symm_apply v
      have hne : σ.symm v ≠ u := fun h ↦ hσ (by rw [← h]; exact hsym)
      rw [hsym, Matrix.updateRow_self, Pi.single_eq_of_ne hne]

private theorem natDegree_sylvester_le (M P : Polynomial (Polynomial K)) (d m : ℕ)
    (i j : Fin (d + m)) :
    (M.sylvester P d m i j).natDegree ≤
      j.addCases (fun _ ↦ polyLogHeight P) (fun _ ↦ polyLogHeight M) := by
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    (split_ifs <;> [exact natDegree_coeff_le_polyLogHeight _ _; simp])

/-- Sylvester-adjugate Bézout height bound over $K[z]$: for any $M, P \in K[z][Y]$ with
$d = \deg_Y M \ge 1$ and $m = \deg_Y P$, there exist $U, V \in K[z][Y]$ with $\deg_Y U < m$,
$\deg_Y V < d$, $M \cdot U + P \cdot V = \mathrm{C}(\mathrm{Res}(M, P))$, and
$\mathrm{logH}(V) \le m \cdot \mathrm{logH}(M) + (d - 1) \cdot \mathrm{logH}(P)$. -/
theorem exists_sylvester_bezout_bound (M P : Polynomial (Polynomial K)) (hd : 1 ≤ M.natDegree) :
    ∃ U V : Polynomial (Polynomial K),
      U.degree < (P.natDegree : WithBot ℕ) ∧
      V.degree < (M.natDegree : WithBot ℕ) ∧
      M * U + P * V = Polynomial.C (Polynomial.resultant M P) ∧
      polyLogHeight V ≤ P.natDegree * polyLogHeight M + (M.natDegree - 1) * polyLogHeight P := by
  set d := M.natDegree; set m := P.natDegree
  have h1mem : (1 : Polynomial (Polynomial K)) ∈ Polynomial.degreeLT (Polynomial K) (d + m) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_one]; exact_mod_cast (show 0 < d + m by omega)
  set UV := Polynomial.adjSylvester (m := d) (n := m) M P ⟨1, h1mem⟩
  set U : Polynomial (Polynomial K) := UV.2.1; set V : Polynomial (Polynomial K) := UV.1.1
  have hV_deg : V.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp UV.1.2
  have hbez : M * U + P * V = Polynomial.C (Polynomial.resultant M P) := by
    simpa [UV, U, V, Algebra.smul_def, Polynomial.resultant] using congrArg Subtype.val
      (LinearMap.congr_fun (Polynomial.sylvesterMap_comp_adjSylvester M P le_rfl le_rfl) ⟨1, h1mem⟩)
  refine ⟨U, V, Polynomial.mem_degreeLT.mp UV.2.2, hV_deg, hbez,
    polyLogHeight_le_iff.mpr fun r ↦ ?_⟩
  by_cases hr : r < d
  · set b₁ := ((Polynomial.degreeLT.basis (Polynomial K) d).prod
      (Polynomial.degreeLT.basis (Polynomial K) m)).reindex finSumFinEquiv
    set b₂ := Polynomial.degreeLT.basis (Polynomial K) (d + m)
    set idx : Fin (d + m) := Fin.castAdd m ⟨r, hr⟩
    have hcoeff : V.coeff r = (M.sylvester P d m).adjugate idx ⟨0, by omega⟩ := by
      have h1 : (b₁.repr UV) idx = V.coeff r := by
        dsimp only [b₁, idx, V]
        rw [Module.Basis.repr_reindex_apply, finSumFinEquiv_symm_apply_castAdd,
          Module.Basis.prod_repr_inl]; rfl
      have h2 : b₂.repr ⟨1, h1mem⟩ = Finsupp.single ⟨0, by omega⟩ (1 : Polynomial K) := by
        ext j; simp only [b₂, Polynomial.degreeLT.basis_repr, Finsupp.single_apply, Fin.ext_iff]
        cases hj : (j : ℕ) with
        | zero => simp
        | succ k =>
          rw [Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
            ite_eq_right (Nat.succ_ne_zero k).symm]
      rw [← h1]
      change (b₁.repr ((Matrix.toLin b₂ b₁ (M.sylvester P d m).adjugate) ⟨1, h1mem⟩)) idx = _
      rw [Matrix.toLin_apply, map_sum, Finset.sum_apply']
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, h2, Matrix.mulVec, dotProduct]
      simp
    rw [hcoeff]
    let c : Fin (d + m) → ℕ :=
      fun j ↦ j.addCases (fun _ ↦ polyLogHeight P) (fun _ ↦ polyLogHeight M)
    have hbound := natDegree_adjugate_le_sum_col (M.sylvester P d m) c
      (natDegree_sylvester_le M P d m) idx ⟨0, by omega⟩
    have hadd := Finset.add_sum_erase Finset.univ c (Finset.mem_univ idx)
    have hsum_all : ∑ j : Fin (d + m), c j = d * polyLogHeight P + m * polyLogHeight M := by
      rw [Fin.sum_univ_add]; simp [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hc_idx : c idx = polyLogHeight P := by dsimp only [c, idx]; rw [Fin.addCases_left]
    rw [hc_idx, hsum_all] at hadd
    have hmul : d * polyLogHeight P = polyLogHeight P + (d - 1) * polyLogHeight P := by
      cases hdeq : d with
      | zero => omega
      | succ k => simp [Nat.succ_mul, add_comm]
    omega
  · rw [Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hV_deg (Nat.cast_le.mpr (not_lt.mp hr))),
      Polynomial.natDegree_zero]; exact Nat.zero_le _

/-- Clearing denominators of a nonzero polynomial in $K(z)[Y]$ into $K[z][Y]$. -/
private theorem exists_clear_denom_ratFunc (f : Polynomial (RatFunc K)) (hf : f ≠ 0) :
    ∃ (D : Polynomial K) (M : Polynomial (Polynomial K)),
      D ≠ 0 ∧ M ≠ 0 ∧ M.natDegree = f.natDegree ∧
      M.map (algebraMap (Polynomial K) (RatFunc K)) =
        Polynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * f := by
  let D : Polynomial K := ∏ i ∈ f.support, (f.coeff i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  let M : Polynomial (Polynomial K) := ∑ i ∈ f.support,
    Polynomial.monomial i ((∏ j ∈ f.support.erase i, (f.coeff j).denom) * (f.coeff i).num)
  have hM_map : M.map (algebraMap (Polynomial K) (RatFunc K)) =
      Polynomial.C (algebraMap (Polynomial K) (RatFunc K) D) * f := by
    ext i; rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ f.support
    · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Polynomial.coeff_monomial, hji])
        (fun hnot ↦ (hnot hi).elim), Polynomial.coeff_monomial_same]
      have hDsplit : D = (f.coeff i).denom * ∏ j ∈ f.support.erase i, (f.coeff j).denom :=
        (Finset.mul_prod_erase f.support (fun j ↦ (f.coeff j).denom) hi).symm
      have hden_ne : algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom ≠ 0 := by
        simpa [map_eq_zero_iff _ hinj] using RatFunc.denom_ne_zero (f.coeff i)
      have hfrac : algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom * f.coeff i =
          algebraMap (Polynomial K) (RatFunc K) (f.coeff i).num := by
        have hnd := RatFunc.num_div_denom (f.coeff i)
        calc
          algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom * f.coeff i
              = algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom *
                  (algebraMap (Polynomial K) (RatFunc K) (f.coeff i).num /
                    algebraMap (Polynomial K) (RatFunc K) (f.coeff i).denom) := by rw [hnd]
          _ = algebraMap (Polynomial K) (RatFunc K) (f.coeff i).num := mul_div_cancel₀ _ hden_ne
      rw [hDsplit, map_mul, map_mul, mul_right_comm, hfrac, mul_comm]
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        simp [Polynomial.coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ hj)]]
      rw [map_zero, Polynomial.notMem_support_iff.mp hi, mul_zero]
  have hDin : algebraMap (Polynomial K) (RatFunc K) D ≠ 0 := by
    simpa [map_eq_zero_iff _ hinj] using hD
  have hM_ne : M ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.map_zero] at hM_map
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr hDin) hf hM_map.symm
  refine ⟨D, M, hD, hM_ne, ?_, hM_map⟩
  rw [← Polynomial.natDegree_map_eq_of_injective hinj M, hM_map, Polynomial.natDegree_C_mul hDin]

/-- **Sylvester-resultant Liouville inequality in $K((z^{-1}))$**:
For any algebraic $\xi \in K((z^{-1}))$ of degree $d = \deg \mathrm{minpoly}_{K(z)}(\xi) \ge 1$
over $K(z)$ (under `ratFuncAtInf`) and any $n \in \mathbb{N}$, there exists $c > 0$ such that
every nonzero $P \in K[z][Y]$ with $\deg_Y P \le n$ and $P(\xi) \neq 0$ satisfies
$c \cdot H_q(P)^{-(d - 1)} \le |P(\xi)|_q$. -/
theorem liouville_evalAtInf_lower_bound {q : ℝ} (hq : 1 < q) {ξ : LaurentSeries K}
    (halg : let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
      IsAlgebraic (RatFunc K) ξ) (n : ℕ) :
    let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
    let d := (minpoly (RatFunc K) ξ).natDegree
    ∃ c > 0, ∀ P : Polynomial (Polynomial K),
      P ≠ 0 → P.natDegree ≤ n → evalAtInf P ξ ≠ 0 →
        c * (polyHeight q P) ^ (-((d - 1 : ℕ) : ℤ)) ≤ infAbs q (evalAtInf P ξ) := by
  let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
  have hint : IsIntegral (RatFunc K) ξ := halg.isIntegral
  set f := minpoly (RatFunc K) ξ; set d := f.natDegree
  have hf_irred : Irreducible f := minpoly.irreducible hint
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hint
  obtain ⟨D, M, hD, hM_ne, hM_deg, hM_map⟩ := exists_clear_denom_ratFunc f hf_irred.ne_zero
  have hM_eval : evalAtInf M ξ = 0 := by
    rw [evalAtInf_eq_aeval_ratFuncAtInf, hM_map, map_mul, minpoly.aeval, mul_zero]
  have hmax1 : (1 : ℝ) ≤ max 1 (infAbs q ξ) := le_max_left _ _
  have hHM1 : (1 : ℝ) ≤ polyHeight q M := polyHeight_ge_one_of_ne_zero hq hM_ne
  set C0 : ℝ := (polyHeight q M) ^ n * (max 1 (infAbs q ξ)) ^ (d - 1)
  have hC0_pos : 0 < C0 := mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)
  refine ⟨C0⁻¹, inv_pos.mpr hC0_pos, fun P hP hPdeg hPev ↦ ?_⟩
  obtain ⟨U, V, _, hVdeg, hbez, hVlog⟩ := exists_sylvester_bezout_bound M P (by omega)
  have hres_ne : Polynomial.resultant M P ≠ 0 := fun hres0 ↦ by
    have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
    have hmap0 : Polynomial.resultant (M.map (algebraMap (Polynomial K) (RatFunc K)))
        (P.map (algebraMap (Polynomial K) (RatFunc K))) = 0 := by
      rw [Polynomial.natDegree_map_eq_of_injective hinj M,
        Polynomial.natDegree_map_eq_of_injective hinj P,
        Polynomial.resultant_map_map, hres0, map_zero]
    have hDin : algebraMap (Polynomial K) (RatFunc K) D ≠ 0 := by
      simpa [map_eq_zero_iff _ hinj] using hD
    have hdvd : f ∣ P.map (algebraMap (Polynomial K) (RatFunc K)) := by
      by_contra hndvd; apply ((Polynomial.resultant_eq_zero_iff).mp hmap0).2; rw [hM_map]
      exact (isCoprime_mul_unit_left_left
        (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hDin)) _ _).mpr
        (hf_irred.coprime_iff_not_dvd.mpr hndvd)
    rcases hdvd with ⟨Q, hQ⟩
    exact hPev (by rw [evalAtInf_eq_aeval_ratFuncAtInf, hQ, map_mul, minpoly.aeval, zero_mul])
  have hev_bez : evalAtInf P ξ * evalAtInf V ξ = polyAtInf (Polynomial.resultant M P) := by
    simpa only [evalAtInf_add, evalAtInf_mul, evalAtInf_C, hM_eval, zero_mul, zero_add] using
      congrArg (fun R ↦ evalAtInf R ξ) hbez
  have h1_le : (1 : ℝ) ≤ infAbs q (evalAtInf P ξ) * infAbs q (evalAtInf V ξ) := by
    rw [← infAbs_mul hq, hev_bez, infAbs_polyAtInf hres_ne]; exact one_le_pow₀ hq.le
  have hV_natdeg : V.natDegree ≤ d - 1 := by
    by_cases hV0 : V = 0; · simp [hV0]
    rw [Polynomial.degree_eq_natDegree hV0, hM_deg] at hVdeg
    have : V.natDegree < d := Nat.cast_lt.mp hVdeg; omega
  have hV_height : polyHeight q V ≤ (polyHeight q M) ^ n * (polyHeight q P) ^ (d - 1) := by
    by_cases hV0 : V = 0
    · rw [hV0, polyHeight_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (polyHeight_nonneg hq P) _)
    · rw [polyHeight_eq_pow_polyLogHeight hV0, polyHeight_eq_pow_polyLogHeight hM_ne,
        polyHeight_eq_pow_polyLogHeight hP, ← pow_mul, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ hq.le ?_; rw [hM_deg] at hVlog
      have := Nat.mul_le_mul_right (polyLogHeight M) hPdeg; linarith
  have hV_eval : infAbs q (evalAtInf V ξ) ≤ C0 * (polyHeight q P) ^ (d - 1) := by
    refine (infAbs_evalAtInf_le hq V ξ).trans ?_
    refine (mul_le_mul hV_height (pow_le_pow_right₀ hmax1 hV_natdeg)
      (pow_nonneg (by linarith) _) (mul_nonneg (pow_nonneg (by linarith) _)
        (pow_nonneg (polyHeight_nonneg hq P) _))).trans_eq (by dsimp only [C0]; ring)
  have hstep := h1_le.trans (mul_le_mul_of_nonneg_left hV_eval (infAbs_nonneg hq _))
  rw [zpow_neg, zpow_natCast, inv_mul_le_iff₀ hC0_pos,
    inv_le_iff_one_le_mul₀ (pow_pos (polyHeight_pos_of_ne_zero hq hP) _)]
  linarith

/-- **Liouville upper bound for $w_n(\xi)$**: if $\xi \in K((z^{-1}))$ is algebraic of degree
$d \ge 1$ over $K(z)$, then $w_n(\xi) \le d - 1$ for every $n \in \mathbb{N}$. -/
theorem approxExpW_le_deg_sub_one {q : ℝ} (hq : 1 < q) {ξ : LaurentSeries K}
    (halg : let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
      IsAlgebraic (RatFunc K) ξ) (n : ℕ) :
    let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
    approxExpW q n ξ ≤ (((minpoly (RatFunc K) ξ).natDegree - 1 : ℕ) : ℝ≥0∞) := by
  let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
  set e : ℕ := (minpoly (RatFunc K) ξ).natDegree - 1
  obtain ⟨c, hc, hliou⟩ := liouville_evalAtInf_lower_bound hq halg n
  rw [approxExpW_le_iff]; intro w hw; rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hew ↦ ?_)
  have hdiff : 0 < w - (e : ℝ) := sub_pos.mpr hew
  obtain ⟨P, hP, hdeg, hH, hpos, hlt⟩ := hw (max 1 (c⁻¹ ^ (w - (e : ℝ))⁻¹))
  have hHP_pos : 0 < polyHeight q P := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hH)
  have hcomb : c * (polyHeight q P) ^ (-(e : ℝ)) < (polyHeight q P) ^ (-w) := by
    have hzeq : (polyHeight q P) ^ (-(e : ℤ)) = (polyHeight q P) ^ (-(e : ℝ)) := by
      rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
    rw [← hzeq]; exact lt_of_le_of_lt (hliou P hP hdeg ((infAbs_pos_iff hq).mp hpos)) hlt
  have hpow_lt : (polyHeight q P) ^ (w - (e : ℝ)) < c⁻¹ := by
    have hmul := mul_lt_mul_of_pos_left hcomb (Real.rpow_pos_of_pos hHP_pos w)
    rw [← Real.rpow_add hHP_pos, add_neg_cancel, Real.rpow_zero, mul_left_comm,
      ← Real.rpow_add hHP_pos, ← sub_eq_add_neg] at hmul
    rw [← one_div, lt_div_iff₀ hc]; linarith
  have hHP_lt : polyHeight q P < c⁻¹ ^ (w - (e : ℝ))⁻¹ := by
    rw [← Real.rpow_rpow_inv hHP_pos.le hdiff.ne']
    exact Real.rpow_lt_rpow (Real.rpow_nonneg hHP_pos.le _) hpow_lt (inv_pos.mpr hdiff)
  exact (lt_of_le_of_lt (le_max_right _ _) hH).not_gt hHP_lt

/-- Degree lower bound from $w_n(\xi)$: if $k < w_n(\xi)$, then $\xi$ cannot be algebraic of
degree $\le k + 1$ over $K(z)$. -/
theorem not_isAlgebraic_deg_le_of_lt_approxExpW {q : ℝ} (hq : 1 < q) {n k : ℕ}
    {ξ : LaurentSeries K} (hgt : (k : ℝ≥0∞) < approxExpW q n ξ) :
    let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
    ¬ (IsAlgebraic (RatFunc K) ξ ∧ (minpoly (RatFunc K) ξ).natDegree ≤ k + 1) := by
  dsimp only; let _ : Algebra (RatFunc K) (LaurentSeries K) := (ratFuncAtInf (K := K)).toAlgebra
  rintro ⟨halg, hdeg⟩
  exact hgt.not_ge ((approxExpW_le_deg_sub_one hq halg n).trans
    (by exact_mod_cast (show (minpoly (RatFunc K) ξ).natDegree - 1 ≤ k by omega)))

end Liouville

/-! ### Finite-Dimensional Order Bound & Rank-Nullity Dirichlet Theorem -/

section FinDimOrderAndDirichlet

variable {K : Type*} [Field K]

private theorem polyAtInf_smul_eq (c : K) (Q : Polynomial K) :
    polyAtInf (c • Q) = c • polyAtInf Q := by
  ext k; rw [HahnSeries.coeff_smul, coeff_polyAtInf, coeff_polyAtInf]
  split_ifs <;> simp

private theorem linearIndependent_of_injective_order {ι : Type*} (v : ι → LaurentSeries K)
    (hne : ∀ i, v i ≠ 0) (hinj : Function.Injective (fun i ↦ (v i).order)) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  by_contra hgi; classical
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image (s.filter fun j ↦ g j ≠ 0)
    (fun j ↦ (v j).order) ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
  have hcoeff0 : (∑ j ∈ s, g j • v j).coeff (v j₀).order = 0 := by rw [hsum, HahnSeries.coeff_zero]
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single j₀ (fun j hj hne_j ↦ ?_)
    (fun hnot ↦ (hnot (Finset.mem_filter.mp hj₀).1).elim),
    HahnSeries.coeff_smul, smul_eq_mul] at hcoeff0
  · exact mul_ne_zero (Finset.mem_filter.mp hj₀).2
      (HahnSeries.coeff_order_eq_zero.not.mpr (hne j₀)) hcoeff0
  · by_cases hgj : g j = 0; · simp [hgj]
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order
      (lt_of_le_of_ne (hmin j (Finset.mem_filter.mpr ⟨hj, hgj⟩))
        (fun heq ↦ hne_j (hinj heq.symm))), smul_zero]

/-- **Finite-dimensional order bound in $K((z^{-1}))$**: in any finite-dimensional $K$-subspace
$W \subseteq K((z^{-1}))$, the orders of nonzero elements are uniformly bounded above. -/
theorem exists_order_le_of_finDim (W : Submodule K (LaurentSeries K)) [Module.Finite K W] :
    ∃ B : ℤ, ∀ f ∈ W, f ≠ 0 → f.order ≤ B := by
  let S : Set ℤ := { k : ℤ | ∃ f ∈ W, f ≠ 0 ∧ f.order = k }
  have hS_fin : S.Finite := by
    by_contra hinf
    set d := Module.finrank K W
    obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    let e : Fin (d + 1) ≃ T := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
    classical
    let pick : Fin (d + 1) → W := fun i ↦
      ⟨Classical.choose (hTS (e i).2), (Classical.choose_spec (hTS (e i).2)).1⟩
    have hli : LinearIndependent K pick := LinearIndependent.of_comp W.subtype <|
      linearIndependent_of_injective_order _ (fun i ↦ (Classical.choose_spec (hTS (e i).2)).2.1)
        fun i₁ i₂ heq ↦ by
          change (Classical.choose (hTS (e i₁).2)).order =
            (Classical.choose (hTS (e i₂).2)).order at heq
          rw [(Classical.choose_spec (hTS (e i₁).2)).2.2,
            (Classical.choose_spec (hTS (e i₂).2)).2.2] at heq
          exact e.injective (Subtype.ext heq)
    have hcard_le := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard_le; omega
  by_cases hne : S.Nonempty
  · exact ⟨hS_fin.toFinset.max' (by simpa [S] using hne),
      fun f hf hf0 ↦ Finset.le_max' _ _ (hS_fin.mem_toFinset.mpr ⟨f, hf, hf0, rfl⟩)⟩
  · exact ⟨0, fun f hf hf0 ↦ (hne ⟨f.order, f, hf, hf0, rfl⟩).elim⟩

/-- Quantitative rank-nullity Dirichlet simultaneous approximation step in $K((z^{-1}))$:
for every $n \in \mathbb{N}$, $\xi \in K((z^{-1}))$, and $D \ge 1$, there exists a nonzero
$Q \in K[z]$ with $\deg Q < D$ and $\|Q \xi^i\|_q \le q^{-(\lfloor (D - 1) / n \rfloor + 1)}$
($1 \le i \le n$). -/
theorem dirichlet_simultaneous_approx {q : ℝ} (hq : 1 < q) {n : ℕ}
    (ξ : LaurentSeries K) {D : ℕ} (hD : 1 ≤ D) :
    ∃ Q : Polynomial K,
      Q ≠ 0 ∧ Q.natDegree < D ∧
        ∀ i ∈ Finset.Icc 1 n,
          infFracAbs q (polyAtInf Q * ξ ^ i) ≤ q ^ (-(((D - 1) / n + 1 : ℕ) : ℤ)) := by
  set m : ℕ := (D - 1) / n
  have hnm_lt : n * m < D := by have hmul : n * m ≤ D - 1 := Nat.mul_div_le (D - 1) n; omega
  let φ : Polynomial.degreeLT K D →ₗ[K] (Fin n → Fin m → K) :=
    { toFun := fun Q i j ↦ (polyAtInf Q.1 * ξ ^ (i.1 + 1)).coeff (j.1 + 1 : ℤ)
      map_add' := fun Q₁ Q₂ ↦ by ext i j; simp [Submodule.coe_add, map_add, add_mul]
      map_smul' := fun c Q ↦ by
        ext i j
        change (polyAtInf (c • Q.1) * ξ ^ (i.1 + 1)).coeff (j.1 + 1 : ℤ) =
          c * (polyAtInf Q.1 * ξ ^ (i.1 + 1)).coeff (j.1 + 1 : ℤ)
        rw [polyAtInf_smul_eq, smul_mul_assoc, HahnSeries.coeff_smul, smul_eq_mul] }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K D), Fintype.card_fin] at hle
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one] at hle
    omega
  obtain ⟨Qsub, hQker, hQne_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hQne : Qsub.1 ≠ 0 := fun h0 ↦ hQne_sub (Subtype.ext h0)
  have hQdeg : Qsub.1.natDegree < D := by
    have hmem := Polynomial.mem_degreeLT.mp Qsub.2
    rw [Polynomial.degree_eq_natDegree hQne] at hmem; exact Nat.cast_lt.mp hmem
  refine ⟨Qsub.1, hQne, hQdeg, fun i hi ↦ ?_⟩
  rw [Finset.mem_Icc] at hi; rw [infFracAbs_def, infAbs_le_zpow_iff hq]
  intro k hk; rw [coeff_tailCutoffProj]
  split_ifs with hk1
  · have hphi := congrFun (congrFun (LinearMap.mem_ker.mp hQker) ⟨i - 1, by omega⟩)
      ⟨(k - 1).toNat, by omega⟩
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hphi
    rwa [show i - 1 + 1 = i by omega, show (((k - 1).toNat : ℤ) + 1) = k by omega] at hphi
  · rfl

private theorem exists_tail_order_le_of_natDegree_le {ξ : LaurentSeries K}
    (hirr : ξ ∉ Set.range (ratFuncAtInf (K := K))) (B : ℕ) :
    ∃ M : ℤ, ∀ Q : Polynomial K, Q ≠ 0 → Q.natDegree ≤ B →
      tailCutoffProj K 1 (polyAtInf Q * ξ) ≠ 0 ∧
        (tailCutoffProj K 1 (polyAtInf Q * ξ)).order ≤ M := by
  let ψ : Polynomial.degreeLT K (B + 1) →ₗ[K] LaurentSeries K :=
    { toFun := fun Q ↦ tailCutoffProj K 1 (polyAtInf Q.1 * ξ)
      map_add' := fun Q₁ Q₂ ↦ by simp [Submodule.coe_add, map_add, add_mul]
      map_smul' := fun c Q ↦ by
        change tailCutoffProj K 1 (polyAtInf (c • Q.1) * ξ) =
          c • tailCutoffProj K 1 (polyAtInf Q.1 * ξ)
        rw [polyAtInf_smul_eq, smul_mul_assoc, map_smul] }
  have : Module.Finite K (LinearMap.range ψ) := Module.Finite.range ψ
  obtain ⟨M, hM⟩ := exists_order_le_of_finDim (LinearMap.range ψ)
  refine ⟨M, fun Q hQ hdeg ↦ ?_⟩
  have hne := tailCutoffProj_mul_ne_zero_of_irrational hirr hQ
  have hQmem : Q ∈ Polynomial.degreeLT K (B + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hQ]
    exact_mod_cast Nat.lt_succ_of_le hdeg
  exact ⟨hne, hM _ ⟨⟨Q, hQmem⟩, rfl⟩ hne⟩

/-- **Dirichlet's lower bound for $\lambda_n(\xi)$**: for every $n \ge 1$ and every irrational
$\xi \in K((z^{-1}))$, $1 / n \le \lambda_n(\xi)$. -/
theorem approxExpLambda_ge_inv {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {ξ : LaurentSeries K} (hirr : ξ ∉ Set.range (ratFuncAtInf (K := K))) :
    ENNReal.ofReal ((n : ℝ)⁻¹) ≤ approxExpLambda q n ξ := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hqpos : 0 < q := by linarith
  have hlt_has (l : ℝ) (hl : l < (n : ℝ)⁻¹) : HasSimultApprox q n ξ l := fun H ↦ by
    obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt H hq
    obtain ⟨M, hM⟩ := exists_tail_order_le_of_natDegree_le hirr B
    set D : ℕ := n * (M.toNat + 1) + 1
    obtain ⟨Q, hQ, hQdeg, hQapprox⟩ :=
      dirichlet_simultaneous_approx hq (n := n) ξ (D := D) (by omega)
    have hdiv : (D - 1) / n = M.toNat + 1 := by
      dsimp only [D]; rw [Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
    have hQdeg_gt : B < Q.natDegree := by
      by_contra hle
      obtain ⟨htne, htord⟩ := hM Q hQ (not_lt.mp hle)
      have h1 := hQapprox 1 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)
      rw [pow_one, infFracAbs_def, infAbs_of_ne_zero htne, zpow_le_zpow_iff_right₀ hq, hdiv] at h1
      omega
    refine ⟨Q, hQ, ?_, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, ?_⟩, fun i hi ↦ ?_⟩
    · rw [infAbs_polyAtInf hQ]; exact lt_trans hB (pow_lt_pow_right₀ hq hQdeg_gt)
    · rw [pow_one, infFracAbs_def, infAbs_pos_iff hq]
      exact tailCutoffProj_mul_ne_zero_of_irrational hirr hQ
    · refine lt_of_le_of_lt (hQapprox i hi) ?_
      rw [infAbs_polyAtInf hQ, ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hqpos.le, Real.rpow_lt_rpow_left_iff hq]
      have hQdeg_le : (Q.natDegree : ℝ) ≤ ((D - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show Q.natDegree ≤ D - 1 by omega)
      have hinv : ((D - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ < (((D - 1) / n + 1 : ℕ) : ℝ) := by
        rw [mul_inv_lt_iff₀ hn_pos]
        have : D - 1 < n * ((D - 1) / n + 1) := by
          have := Nat.lt_div_mul_add (a := D - 1) (b := n) (by omega); linarith
        have hreal : ((D - 1 : ℕ) : ℝ) < (n : ℝ) * (((D - 1) / n + 1 : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      have hl_bound : (Q.natDegree : ℝ) * l < (((D - 1) / n + 1 : ℕ) : ℝ) := by
        by_cases hQ0 : Q.natDegree = 0
        · simp only [hQ0, Nat.cast_zero, zero_mul]; positivity
        · exact ((mul_lt_mul_of_pos_left hl (by exact_mod_cast Nat.pos_of_ne_zero hQ0)).trans_le
            (mul_le_mul_of_nonneg_right hQdeg_le (inv_nonneg.mpr hn_pos.le))).trans hinv
      simp only [Int.cast_neg, Int.cast_natCast]; linarith
  by_cases htop : approxExpLambda q n ξ = ⊤; · rw [htop]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_lt fun l hl ↦ ?_
  have hle := (ENNReal.ofReal_le_iff_le_toReal htop).mp
    (le_approxExpLambda (hlt_has ((l + (n : ℝ)⁻¹) / 2) (by linarith)))
  linarith

end FinDimOrderAndDirichlet

/-! ### Rank-Nullity Aggarwal Transference Inequality -/

section AggarwalTransference

variable {K : Type*} [Field K]

private theorem natDegree_polyPartAtInf_le {q : ℝ} (hq : 1 < q) {f : LaurentSeries K} {d : ℕ}
    (hf : infAbs q f ≤ q ^ (d : ℕ)) : (polyPartAtInf f).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm; rw [coeff_polyPartAtInf]
  rw [← zpow_natCast, infAbs_le_zpow_iff hq] at hf; exact hf (-(m : ℤ)) (by omega)

/-- **Quantitative single-step Aggarwal transference lemma**:
For $n \ge 1$, $q > 1$, $|\xi|_q \le 1$, and nonzero $Q \in K[z]$ of degree $d$ with
$\max_{1 \le i \le n} \|Q \xi^i\|_q \le r$ ($r \ge 0$), there exists a nonzero $R \in K[z][Y]$
with $\deg_Y R \le n$, $\mathrm{logH}(R) \le \lfloor d / n \rfloor$, and
$|R(\xi)|_q \le q^{\lfloor d / n \rfloor - d} \cdot r$. -/
theorem transference_step {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {ξ : LaurentSeries K} (hξ : infAbs q ξ ≤ 1)
    {Q : Polynomial K} (hQ : Q ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (happrox : ∀ i ∈ Finset.Icc 1 n, infFracAbs q (polyAtInf Q * ξ ^ i) ≤ r) :
    ∃ R : Polynomial (Polynomial K),
      R ≠ 0 ∧ R.natDegree ≤ n ∧ polyLogHeight R ≤ Q.natDegree / n ∧
        infAbs q (evalAtInf R ξ) ≤ q ^ (((Q.natDegree / n : ℕ) : ℤ) - (Q.natDegree : ℤ)) * r := by
  set d : ℕ := Q.natDegree; set D : ℕ := d / n + 1
  let P : Fin (n + 1) → Polynomial K := fun j ↦ polyPartAtInf (polyAtInf Q * ξ ^ (j : ℕ))
  have hPdeg (j : Fin (n + 1)) : (P j).natDegree ≤ d := by
    refine natDegree_polyPartAtInf_le hq ?_
    rw [infAbs_mul hq, infAbs_polyAtInf hQ, infAbs_pow hq]
    have hpow : infAbs q ξ ^ (j : ℕ) ≤ 1 := by
      simpa using pow_le_pow_left₀ (infAbs_nonneg hq ξ) hξ (j : ℕ)
    exact (mul_le_mul_of_nonneg_left hpow (pow_nonneg (by linarith) _)).trans_eq (mul_one _)
  have hsum_mem (b : Fin (n + 1) → Polynomial.degreeLT K D) :
      (∑ j : Fin (n + 1), (b j).1 * P j) ∈ Polynomial.degreeLT K (D + d) := by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]; intro j _
    by_cases hbj : (b j).1 = 0; · simp [hbj]
    by_cases hPj : P j = 0; · simp [hPj]
    have hm := Polynomial.mem_degreeLT.mp (b j).2
    rw [Polynomial.degree_eq_natDegree hbj] at hm
    have h1 : (b j).1.natDegree < D := Nat.cast_lt.mp hm
    have h2 : (P j).natDegree ≤ d := hPdeg j
    rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hbj,
      Polynomial.degree_eq_natDegree hPj, ← Nat.cast_add]
    exact Nat.cast_lt.mpr (by omega)
  let φ : (Fin (n + 1) → Polynomial.degreeLT K D) →ₗ[K] Polynomial.degreeLT K (D + d) :=
    { toFun := fun b ↦ ⟨∑ j : Fin (n + 1), (b j).1 * P j, hsum_mem b⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext <| by
        simp [Submodule.coe_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ Subtype.ext <| by
        change ∑ j : Fin (n + 1), (c • (b j).1) * P j = c • ∑ j : Fin (n + 1), (b j).1 * P j
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc c (b j).1 (P j) }
  have hker_ne : LinearMap.ker φ ≠ ⊥ := fun hbot ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K D),
      Module.finrank_eq_card_basis (Polynomial.degreeLT.basis K (D + d)),
      Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at hle
    have := Nat.lt_div_mul_add (a := d) (b := n) (by omega); dsimp only [D] at hle; nlinarith
  obtain ⟨b, hbker, hbne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hb_sum : ∑ j : Fin (n + 1), (b j).1 * P j = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp hbker)
  let R : Polynomial (Polynomial K) := ∑ j : Fin (n + 1), Polynomial.monomial (j : ℕ) (b j).1
  have hR_coeff (k : ℕ) : R.coeff k = if hk : k < n + 1 then (b ⟨k, hk⟩).1 else 0 := by
    dsimp only [R]; rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < n + 1
    · rw [dite_eq_left hk, Finset.sum_eq_single ⟨k, hk⟩
        (fun j _ hjk ↦ by
          simp [Polynomial.coeff_monomial, show (j : ℕ) ≠ k from fun h ↦ hjk (Fin.ext h)])
        (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
      simp
    · rw [dite_eq_right hk, Finset.sum_eq_zero fun j _ ↦ by
        simp [Polynomial.coeff_monomial, show (j : ℕ) ≠ k from fun h ↦ hk (h ▸ j.2)]]
  have hR_ne : R ≠ 0 := fun hR0 ↦ hbne <| funext fun j ↦ Subtype.ext <| by
    have hc := congrArg (fun S : Polynomial (Polynomial K) ↦ S.coeff (j : ℕ)) hR0
    rwa [Polynomial.coeff_zero, hR_coeff, dite_eq_left j.2] at hc
  have hR_deg : R.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [hR_coeff, dite_eq_right (by omega)]
  have hR_log : polyLogHeight R ≤ d / n := polyLogHeight_le_iff.mpr fun k ↦ by
    rw [hR_coeff]; split_ifs with hk
    · by_cases hbk : (b ⟨k, hk⟩).1 = 0; · simp [hbk]
      have hm := Polynomial.mem_degreeLT.mp (b ⟨k, hk⟩).2
      rw [Polynomial.degree_eq_natDegree hbk] at hm
      have : (b ⟨k, hk⟩).1.natDegree < D := Nat.cast_lt.mp hm; omega
    · simp
  refine ⟨R, hR_ne, hR_deg, hR_log, ?_⟩
  have hQ_eval : polyAtInf Q * evalAtInf R ξ =
      ∑ j : Fin (n + 1), polyAtInf (b j).1 * (polyAtInf Q * ξ ^ (j : ℕ) - polyAtInf (P j)) := by
    have hR_eval : evalAtInf R ξ = ∑ j : Fin (n + 1), polyAtInf (b j).1 * ξ ^ (j : ℕ) := by
      rw [evalAtInf_eq_sum_range R ξ (N := n + 1) (by omega), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hR_coeff, dite_eq_left j.2]
    have hsub0 : ∑ j : Fin (n + 1), polyAtInf (b j).1 * polyAtInf (P j) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg (polyAtInf (K := K)) hb_sum
    rw [hR_eval, Finset.mul_sum, ← sub_zero (∑ j : Fin (n + 1), _), ← hsub0,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hprod_bound : infAbs q (polyAtInf Q * evalAtInf R ξ) ≤ q ^ (d / n : ℕ) * r := by
    rw [hQ_eval]
    refine infAbs_sum_le hq Finset.univ _ (mul_nonneg (pow_nonneg (by linarith) _) hr) fun j _ ↦ ?_
    rw [infAbs_mul hq, ← infFracAbs_eq_infAbs_sub_polyPartAtInf]
    have hbj_abs : infAbs q (polyAtInf (b j).1) ≤ q ^ (d / n : ℕ) := by
      by_cases hbj : (b j).1 = 0; · simp [hbj, pow_nonneg (by linarith : (0 : ℝ) ≤ q)]
      rw [infAbs_polyAtInf hbj]
      have hm := Polynomial.mem_degreeLT.mp (b j).2
      rw [Polynomial.degree_eq_natDegree hbj] at hm
      have : (b j).1.natDegree < D := Nat.cast_lt.mp hm
      exact pow_le_pow_right₀ hq.le (by omega)
    by_cases hj0 : (j : ℕ) = 0
    · simp only [hj0, pow_zero, mul_one, infFracAbs_polyAtInf, mul_zero]
      exact mul_nonneg (pow_nonneg (by linarith) _) hr
    · exact mul_le_mul hbj_abs (happrox j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (infFracAbs_nonneg hq _) (pow_nonneg (by linarith) _)
  rw [infAbs_mul hq, infAbs_polyAtInf hQ] at hprod_bound
  rw [zpow_sub₀ (by linarith : q ≠ 0), zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos (by linarith) d)]
  linarith

private theorem exists_evalAtInf_order_le_of_not_alg_deg_le {n : ℕ} {ξ : LaurentSeries K}
    (hnotalg : ∀ P : Polynomial (Polynomial K), P ≠ 0 → P.natDegree ≤ n → evalAtInf P ξ ≠ 0)
    (B : ℕ) :
    ∃ M : ℤ, ∀ R : Polynomial (Polynomial K),
      R ≠ 0 → R.natDegree ≤ n → polyLogHeight R ≤ B →
        evalAtInf R ξ ≠ 0 ∧ (evalAtInf R ξ).order ≤ M := by
  let ψ : (Fin (n + 1) → Polynomial.degreeLT K (B + 1)) →ₗ[K] LaurentSeries K :=
    { toFun := fun b ↦ ∑ j : Fin (n + 1), polyAtInf (b j).1 * ξ ^ (j : ℕ)
      map_add' := fun b₁ b₂ ↦ by
        simp [Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        change ∑ j : Fin (n + 1), polyAtInf (c • (b j).1) * ξ ^ (j : ℕ) =
          c • ∑ j : Fin (n + 1), polyAtInf (b j).1 * ξ ^ (j : ℕ)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [polyAtInf_smul_eq, smul_mul_assoc] }
  have : Module.Finite K (LinearMap.range ψ) := Module.Finite.range ψ
  obtain ⟨M, hM⟩ := exists_order_le_of_finDim (LinearMap.range ψ)
  refine ⟨M, fun R hR hRdeg hRlog ↦ ?_⟩
  have hev_ne : evalAtInf R ξ ≠ 0 := hnotalg R hR hRdeg
  have hcoeff_mem (j : Fin (n + 1)) : R.coeff (j : ℕ) ∈ Polynomial.degreeLT K (B + 1) := by
    rw [Polynomial.mem_degreeLT]
    by_cases hc : R.coeff (j : ℕ) = 0; · simp [hc]
    rw [Polynomial.degree_eq_natDegree hc]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le ((natDegree_coeff_le_polyLogHeight R j).trans hRlog))
  refine ⟨hev_ne, hM _ ⟨fun j ↦ ⟨R.coeff (j : ℕ), hcoeff_mem j⟩, ?_⟩ hev_ne⟩
  rw [evalAtInf_eq_sum_range R ξ (N := n + 1) (by omega), ← Fin.sum_univ_eq_sum_range]; rfl

/-- **Aggarwal's non-Archimedean transference inequality (1968)**:
For any field $K$, base $q > 1$, integer $n \ge 1$, and $\xi \in K((z^{-1}))$ with $|\xi|_q \le 1$
that is not annihilated by any nonzero $P \in K[z][Y]$ of degree $\le n$,
$n \cdot \lambda_n(\xi) + (n - 1) \le w_n(\xi)$. -/
theorem aggarwal_transference {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    {ξ : LaurentSeries K} (hξ : infAbs q ξ ≤ 1)
    (hnotalg : ∀ P : Polynomial (Polynomial K), P ≠ 0 → P.natDegree ≤ n → evalAtInf P ξ ≠ 0) :
    (n : ℝ≥0∞) * approxExpLambda q n ξ + ((n - 1 : ℕ) : ℝ≥0∞) ≤ approxExpW q n ξ := by
  have hqpos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hirr : ξ ∉ Set.range (ratFuncAtInf (K := K)) := by
    rintro ⟨r, hr⟩
    have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
    have hrat : ξ = polyAtInf r.num / polyAtInf r.denom := by
      rw [← hr, ratFuncAtInf_def, RatFunc.liftRingHom_apply]; rfl
    let P : Polynomial (Polynomial K) := Polynomial.C r.denom * Polynomial.X - Polynomial.C r.num
    have hPne : P ≠ 0 := fun h0 ↦ hden_ne <| by
      simpa only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C, one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] using
        congrArg (fun S : Polynomial (Polynomial K) ↦ S.coeff 1) h0
    have hPdeg : P.natDegree ≤ n := ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))).trans hn
    exact hnotalg P hPne hPdeg
      (by simp [P, hrat, mul_div_cancel₀ _ (mt polyAtInf_eq_zero_iff.mp hden_ne)])
  have hstep (l : ℝ) (hl_pos : 0 < l) (hsim : HasSimultApprox q n ξ l) :
      HasApproxPoly q n ξ ((n : ℝ) * l + ((n - 1 : ℕ) : ℝ)) := by
    rw [hasApproxPoly_iff_order hq]; intro B
    obtain ⟨M, hM⟩ := exists_evalAtInf_order_le_of_not_alg_deg_le hnotalg B
    obtain ⟨B0, hB0⟩ := exists_nat_gt ((M.toNat + 1 : ℝ) / l)
    obtain ⟨Q, hQ, hQH, _, hQlt⟩ := hsim (q ^ B0)
    have hd_gt : B0 < Q.natDegree := by
      rw [infAbs_polyAtInf hQ] at hQH; exact (pow_lt_pow_iff_right₀ hq).mp hQH
    set d : ℕ := Q.natDegree; set r : ℝ := (infAbs q (polyAtInf Q)) ^ (-l)
    have hIcc_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
    set r' : ℝ := (Finset.Icc 1 n).sup' hIcc_ne (fun i ↦ infFracAbs q (polyAtInf Q * ξ ^ i))
    have hr'_nonneg : 0 ≤ r' := le_trans (infFracAbs_nonneg hq _)
      (Finset.le_sup' (f := fun i ↦ infFracAbs q (polyAtInf Q * ξ ^ i))
        (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))
    have hr'_lt : r' < r := (Finset.sup'_lt_iff (H := hIcc_ne)).mpr fun i hi ↦ hQlt i hi
    obtain ⟨R, hR, hRdeg, hRlog, hRabs⟩ := transference_step hq hn hξ hQ hr'_nonneg
      fun i hi ↦ Finset.le_sup' (f := fun j ↦ infFracAbs q (polyAtInf Q * ξ ^ j)) hi
    have hRev : evalAtInf R ξ ≠ 0 := hnotalg R hR hRdeg
    have hRabs_lt : infAbs q (evalAtInf R ξ) < q ^ (((d / n : ℕ) : ℤ) - (d : ℤ)) * r :=
      lt_of_le_of_lt hRabs (mul_lt_mul_of_pos_left hr'_lt (zpow_pos hqpos _))
    have hord_gt : ((d : ℝ) - ((d / n : ℕ) : ℝ)) + l * (d : ℝ) < ((evalAtInf R ξ).order : ℝ) := by
      dsimp only [r] at hRabs_lt; rw [infAbs_of_ne_zero hRev, infAbs_polyAtInf hQ] at hRabs_lt
      have hpow_rhs : q ^ (((d / n : ℕ) : ℤ) - (d : ℤ)) * (q ^ d) ^ (-l) =
          q ^ ((((d / n : ℕ) : ℝ) - (d : ℝ)) + (d : ℝ) * (-l)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos]
        congr 1; simp only [Int.cast_sub, Int.cast_natCast]
      rw [hpow_rhs, ← Real.rpow_intCast, Real.rpow_lt_rpow_left_iff hq] at hRabs_lt
      simp only [Int.cast_neg] at hRabs_lt; linarith
    have hdiv_le_d : ((d / n : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.div_le_self d n
    have hRlog_gt : B < polyLogHeight R := by
      by_contra hle
      obtain ⟨_, hord_le⟩ := hM R hR hRdeg (not_lt.mp hle)
      have hM_le : (M : ℝ) ≤ (M.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat M
      have hld := (div_lt_iff₀ hl_pos).mp (lt_trans hB0 (Nat.cast_lt.mpr hd_gt))
      have hord_le_real : ((evalAtInf R ξ).order : ℝ) ≤ (M : ℝ) := by exact_mod_cast hord_le
      linarith
    refine ⟨R, hR, hRdeg, hRlog_gt, hRev, ?_⟩
    have hmul_div : (n : ℝ) * ((d / n : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.mul_div_le d n
    have hlog_le : (polyLogHeight R : ℝ) ≤ ((d / n : ℕ) : ℝ) := by exact_mod_cast hRlog
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_left hlog_le
      (by positivity : 0 ≤ (n : ℝ) * l + ((n - 1 : ℕ) : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hmul_div hl_pos.le
    rw [hnm1] at h1 ⊢; linarith
  have hlam_pos : (0 : ℝ≥0∞) < approxExpLambda q n ξ :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn_pos))
      (approxExpLambda_ge_inv hq hn hirr)
  have hbound_le (l : ℝ) (hl : 0 < l) (hlt : ENNReal.ofReal l < approxExpLambda q n ξ) :
      (n : ℝ≥0∞) * ENNReal.ofReal l + ((n - 1 : ℕ) : ℝ≥0∞) ≤ approxExpW q n ξ := by
    have h1 := le_approxExpW (hstep l hl (hasSimultApprox_of_lt_approxExpLambda hq hlt))
    rwa [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hl.le) (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast] at h1
  by_cases htop : approxExpLambda q n ξ = ⊤
  · rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr (by omega)), top_add, top_le_iff]
    refine top_unique ?_; rw [← ENNReal.iSup_natCast]; refine iSup_le fun k ↦ ?_
    have hk_le := hbound_le (k + 1 : ℝ) (by positivity) (by rw [htop]; exact ENNReal.ofReal_lt_top)
    rw [show (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast] at hk_le
    have h1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast hn
    exact (((by exact_mod_cast Nat.le_succ k : (k : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞)).trans
      ((one_mul _).symm.trans_le (mul_le_mul_left h1 _))).trans le_self_add).trans hk_le
  · set L : ℝ := (approxExpLambda q n ξ).toReal
    have hL_eq : ENNReal.ofReal L = approxExpLambda q n ξ := ENNReal.ofReal_toReal htop
    have hL_pos : 0 < L := ENNReal.toReal_pos hlam_pos.ne' htop
    rw [← hL_eq, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast (n - 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hL_pos.le) (Nat.cast_nonneg _)]
    by_cases hWtop : approxExpW q n ξ = ⊤; · rw [hWtop]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hWtop]
    refine le_of_forall_lt fun y hy ↦ ?_
    set a : ℝ := max 0 ((y - ((n - 1 : ℕ) : ℝ)) / (n : ℝ))
    have ha_lt : a < L := max_lt hL_pos ((div_lt_iff₀ hn_pos).mpr (by linarith))
    set l' : ℝ := (a + L) / 2
    have hl'_pos : 0 < l' := by have : 0 ≤ a := le_max_left _ _; dsimp only [l']; linarith
    have hl'_lt : l' < L := by dsimp only [l']; linarith
    have hy_lt : y < (n : ℝ) * l' + ((n - 1 : ℕ) : ℝ) := by
      have h1 : (y - ((n - 1 : ℕ) : ℝ)) / (n : ℝ) ≤ a := le_max_right _ _
      have := (div_lt_iff₀ hn_pos).mp (by dsimp only [l']; linarith :
        (y - ((n - 1 : ℕ) : ℝ)) / (n : ℝ) < l')
      linarith
    have hle' := hbound_le l' hl'_pos
      (by rw [← hL_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hl'_lt)
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast (n - 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hl'_pos.le) (Nat.cast_nonneg _),
      ENNReal.ofReal_le_iff_le_toReal hWtop] at hle'
    linarith

end AggarwalTransference

/-! ### Non-Vacuity Concrete Witness over $\mathbb{F}_2$ -/

section NonVacuityWitness

/-- The quadratic continued fraction $\xi = [0; z, z, \dots] \in \mathbb{F}_2((z^{-1}))$ is
algebraic of degree $2$ over $\mathbb{F}_2(z)$, hence satisfies $w_1(\xi) \le 1$. -/
theorem approxExpW_zmodTwo_X_le_one :
    approxExpW (2 : ℝ) 1 (cfLimit cfSeqZModTwoX) ≤ 1 := by
  let _ : Algebra (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) :=
    (ratFuncAtInf (K := ZMod 2)).toAlgebra
  set ξ := cfLimit cfSeqZModTwoX
  set z : RatFunc (ZMod 2) := algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)) Polynomial.X
  set P : Polynomial (RatFunc (ZMod 2)) := Polynomial.X ^ 2 + Polynomial.C z * Polynomial.X + 1
  have hdeg1 : (Polynomial.C z * Polynomial.X + (1 : Polynomial (RatFunc (ZMod 2)))).degree <
      (Polynomial.X ^ 2 : Polynomial (RatFunc (ZMod 2))).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ (by simp))
    exact (Polynomial.degree_mul_le _ _).trans_lt
      (lt_of_le_of_lt (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))
  have hP_monic : P.Monic := by
    dsimp only [P]; rw [add_assoc]; exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
  have hP_aeval : Polynomial.aeval ξ P = 0 := by
    have h2 : (1 : LaurentSeries (ZMod 2)) + 1 = 0 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simpa only [map_add, map_one, map_zero] using
        congrArg (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))) h11
    have hmap : algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) z = polyAtInf Polynomial.X :=
      ratFuncAtInf_algebraMap Polynomial.X
    simp only [P, map_add, map_mul, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C, hmap]
    rw [show ξ ^ 2 + polyAtInf Polynomial.X * ξ + 1 =
        (ξ ^ 2 + polyAtInf Polynomial.X * ξ) + 1 by rfl, cfLimit_zmodTwo_X_sq_add_mul, h2]
  have hdeg_le : (minpoly (RatFunc (ZMod 2)) ξ).natDegree ≤ 2 := by
    have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ hP_aeval) hP_monic.ne_zero
    have hd : P.degree = (2 : ℕ) := by
      dsimp only [P]; rw [add_assoc, Polynomial.degree_add_eq_left_of_degree_lt hdeg1,
        Polynomial.degree_X_pow]
    rw [Polynomial.degree_eq_natDegree hP_monic.ne_zero] at hd
    have : P.natDegree = 2 := Nat.cast_injective hd
    omega
  exact (approxExpW_le_deg_sub_one (q := (2 : ℝ)) (by norm_num)
    ⟨P, hP_monic.ne_zero, hP_aeval⟩ 1).trans
    (by exact_mod_cast (show (minpoly (RatFunc (ZMod 2)) ξ).natDegree - 1 ≤ 1 by omega))

/-- Concrete Dirichlet lower bound over $\mathbb{F}_2$: for $\xi = [0; z, z, \dots]$,
$\lambda_1(\xi) \ge 1$. -/
theorem approxExpLambda_zmodTwo_X_ge_one :
    1 ≤ approxExpLambda (2 : ℝ) 1 (cfLimit cfSeqZModTwoX) := by
  have hirr : cfLimit cfSeqZModTwoX ∉ Set.range (ratFuncAtInf (K := ZMod 2)) := by
    refine cfLimit_not_mem_range_ratFuncAtInf fun n hn ↦ ?_
    cases n with
    | zero => omega
    | succ m =>
      have hval : cfSeqZModTwoX (m + 1) = Polynomial.X := rfl
      rw [hval, Polynomial.natDegree_X]
  simpa using approxExpLambda_ge_inv (q := (2 : ℝ)) (by norm_num) (n := 1) le_rfl hirr

end NonVacuityWitness

end LaurentSeries

module

public import PaperLib.NumberTheory.QSeries.TwoColorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import PaperLib.Analysis.QCalculus.RogersFineExt

/-!
# Ramanujan's Third-Order Mock Theta Function $\omega(q)$

Formal and analytic theory of Ramanujan's third-order mock theta function
$$\omega(q) = \sum_{n = 0}^{\infty} \frac{q^{2 n (n + 1)}}{(q; q^2)_{n + 1}^2},$$
over arbitrary commutative rings and complete normed fields, together with its Rogers--Fine
representation
$$q\,\omega(q) = \sum_{n = 0}^{\infty} \frac{q^{n + 1}}{(q; q^2)_{n + 1}}$$
in both the analytic domain $\lVert q \rVert < 1$ and the formal power series ring
$R\llbracket X \rrbracket$, the formal-to-analytic Taylor evaluation bridge on
$\lVert q \rVert < 1$, and explicit low-degree and real-valued witnesses. All proofs use standard
Lean axioms.

## Main declarations

* `PowerSeries.ramanujanOmegaTerm`, `PowerSeries.ramanujanOmegaTerm_def`,
  `PowerSeries.X_pow_dvd_ramanujanOmegaTerm`, `PowerSeries.ramanujanOmega`,
  `PowerSeries.ramanujanOmega_def`, `PowerSeries.coeff_ramanujanOmega`,
  `PowerSeries.map_ramanujanOmega`, `PowerSeries.constantCoeff_ramanujanOmega`,
  `PowerSeries.hasSum_ramanujanOmega`, `PowerSeries.ramanujanOmega_eq_tsum`.
* `QSeries.ramanujanOmegaAnalytic`, `QSeries.ramanujanOmegaAnalytic_def`,
  `QSeries.summable_norm_ramanujanOmegaAnalytic`,
  `QSeries.q_mul_ramanujanOmegaAnalytic_eq_tsum`,
  `QSeries.summable_norm_coeff_ramanujanOmega`,
  `QSeries.hasSum_coeff_ramanujanOmega`,
  `QSeries.tsum_coeff_ramanujanOmega`.
* `PowerSeries.hasSum_X_mul_ramanujanOmega`, `PowerSeries.X_mul_ramanujanOmega_eq_tsum`.
* `PowerSeries.ramanujanOmega_low_coeffs`, `QSeries.ramanujanOmegaAnalytic_witness`.
-/

public section

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

/-! ### Formal Ramanujan third-order mock theta function $\omega(X)$ -/

section FormalOmega

private lemma constantCoeff_qPochhammer_X_sq (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) m) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]
  exact Finset.prod_eq_one fun k _ ↦ by simp

private lemma map_invOfUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {f : R⟦X⟧} {u : Rˣ} (hu : constantCoeff f = u) :
    map φ (invOfUnit f u) = invOfUnit (map φ f) (Units.map φ.toMonoidHom u) := by
  have hmap : constantCoeff (map φ f) = (Units.map φ.toMonoidHom u : S) := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hu]; rfl
  have h1 : map φ f * map φ (invOfUnit f u) = 1 := by
    rw [← map_mul, mul_invOfUnit f u hu, map_one]
  calc map φ (invOfUnit f u)
      = (invOfUnit (map φ f) (Units.map φ.toMonoidHom u) * map φ f) *
          map φ (invOfUnit f u) := by rw [invOfUnit_mul _ _ hmap, one_mul]
    _ = invOfUnit (map φ f) (Units.map φ.toMonoidHom u) := by rw [mul_assoc, h1, mul_one]

private lemma invOfUnit_mul_cancel_eq {R : Type*} [CommRing R] {a b : R⟦X⟧} {ua ub : Rˣ}
    (ha : constantCoeff a = ua) (hb : constantCoeff b = ub) (c : R⟦X⟧) (h : a = b * c) :
    invOfUnit b ub = invOfUnit a ua * c := by
  calc invOfUnit b ub
      = invOfUnit b ub * (a * invOfUnit a ua) := by rw [mul_invOfUnit a ua ha, mul_one]
    _ = (invOfUnit b ub * b) * (invOfUnit a ua * c) := by rw [h]; ring
    _ = invOfUnit a ua * c := by rw [invOfUnit_mul b ub hb, one_mul]

private lemma invOfUnit_mul_one {R : Type*} [CommRing R] {a b : R⟦X⟧}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    invOfUnit (a * b) 1 = invOfUnit a 1 * invOfUnit b 1 := by
  have hab : constantCoeff (a * b) = ((1 : Rˣ) : R) := by
    rw [map_mul, ha, hb, one_mul, Units.val_one]
  have ha' : constantCoeff a = ((1 : Rˣ) : R) := by rw [ha, Units.val_one]
  have hb' : constantCoeff b = ((1 : Rˣ) : R) := by rw [hb, Units.val_one]
  calc invOfUnit (a * b) 1
      = invOfUnit (a * b) 1 * ((a * invOfUnit a 1) * (b * invOfUnit b 1)) := by
        rw [mul_invOfUnit a 1 ha', mul_invOfUnit b 1 hb', one_mul, mul_one]
    _ = (invOfUnit (a * b) 1 * (a * b)) * (invOfUnit a 1 * invOfUnit b 1) := by ring
    _ = invOfUnit a 1 * invOfUnit b 1 := by rw [invOfUnit_mul (a * b) 1 hab, one_mul]

private noncomputable def invQPochOdd (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) m) 1

private lemma invQPochOdd_eq_mul_shift (R : Type*) [CommRing R] (m : ℕ) :
    invQPochOdd R m = invOfUnit (qPochInfShift R 1 2) 1 * qPochInfShift R (1 + 2 * m) 2 := by
  have hfac := qPochInfShift_eq_qPochhammer_mul_shift R 1 2 m (by decide)
  rw [pow_one] at hfac
  have ha : constantCoeff (qPochInfShift R 1 2) = ((1 : Rˣ) : R) := by
    rw [constantCoeff_qPochInfShift R (by decide), Units.val_one]
  have hb : constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) m) =
      ((1 : Rˣ) : R) := by
    rw [constantCoeff_qPochhammer_X_sq R m, Units.val_one]
  exact invOfUnit_mul_cancel_eq ha hb (qPochInfShift R (1 + 2 * m) 2) hfac

private lemma invOfUnit_one_sub_X_pow_eq (e : ℕ) (he : 1 ≤ e) :
    invOfUnit (1 - (X : ℤ⟦X⟧) ^ e) 1 = mk fun d : ℕ ↦ if e ∣ d then 1 else 0 := by
  let g : ℤ⟦X⟧ := mk fun d : ℕ ↦ if e ∣ d then 1 else 0
  have hcc : constantCoeff (1 - (X : ℤ⟦X⟧) ^ e) = ((1 : ℤˣ) : ℤ) := by
    rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega), sub_zero, Units.val_one]
  have hmul : (1 - (X : ℤ⟦X⟧) ^ e) * g = 1 := by
    ext d
    rw [sub_mul, one_mul, map_sub, mul_comm ((X : ℤ⟦X⟧) ^ e) g, coeff_mul_X_pow', coeff_one]
    dsimp only [g]
    rw [coeff_mk]
    by_cases hed : e ≤ d
    · have hd_pos : 0 < d := lt_of_lt_of_le (by omega) hed
      have hdvd : e ∣ d ↔ e ∣ d - e := by
        nth_rw 1 [← Nat.sub_add_cancel hed]
        exact Nat.dvd_add_self_right
      simp only [hed, ↓reduceIte, coeff_mk, hd_pos.ne']
      by_cases h : e ∣ d
      · simp only [h, hdvd.mp h, ↓reduceIte, sub_self]
      · simp only [h, mt hdvd.mpr h, ↓reduceIte, sub_self]
    · have hd_lt : d < e := Nat.lt_of_not_ge hed
      simp only [hed, ↓reduceIte, sub_zero]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [dvd_zero, ↓reduceIte]
      · have hndvd : ¬ e ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
        simp only [hndvd, hd_pos.ne', ↓reduceIte]
  calc invOfUnit (1 - (X : ℤ⟦X⟧) ^ e) 1
      = invOfUnit (1 - (X : ℤ⟦X⟧) ^ e) 1 * ((1 - (X : ℤ⟦X⟧) ^ e) * g) := by
        rw [hmul, mul_one]
    _ = (invOfUnit (1 - (X : ℤ⟦X⟧) ^ e) 1 * (1 - (X : ℤ⟦X⟧) ^ e)) * g := by ring
    _ = g := by rw [invOfUnit_mul _ 1 hcc, one_mul]

private lemma coeff_mul_nonneg {f g : ℤ⟦X⟧} (hf : ∀ d : ℕ, 0 ≤ coeff d f)
    (hg : ∀ d : ℕ, 0 ≤ coeff d g) (d : ℕ) : 0 ≤ coeff d (f * g) := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hf kl.1) (hg kl.2)

private lemma coeff_invQPochOdd_nonneg (m d : ℕ) : 0 ≤ coeff d (invQPochOdd ℤ m) := by
  induction m generalizing d with
  | zero =>
    have h0 : invQPochOdd ℤ 0 = 1 := by
      dsimp only [invQPochOdd]; rw [QAnalogue.qPochhammer_zero]
      calc invOfUnit (1 : ℤ⟦X⟧) 1 = invOfUnit (1 : ℤ⟦X⟧) 1 * 1 := (mul_one _).symm
        _ = 1 := invOfUnit_mul 1 1 rfl
    rw [h0, coeff_one]; split_ifs <;> norm_num
  | succ m ih =>
    have hfac : QAnalogue.qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) (m + 1) =
        QAnalogue.qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) m *
          (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) := by
      rw [QAnalogue.qPochhammer_succ_right, ← pow_mul, ← pow_succ']
    have hcc1 : constantCoeff (QAnalogue.qPochhammer (X : ℤ⟦X⟧) ((X : ℤ⟦X⟧) ^ 2) m) = 1 :=
      constantCoeff_qPochhammer_X_sq ℤ m
    have hcc2 : constantCoeff (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) = 1 := by
      rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (by omega), sub_zero]
    have hinv : invQPochOdd ℤ (m + 1) =
        invQPochOdd ℤ m * invOfUnit (1 - (X : ℤ⟦X⟧) ^ (2 * m + 1)) 1 := by
      dsimp only [invQPochOdd]; rw [hfac, invOfUnit_mul_one hcc1 hcc2]
    rw [hinv]
    refine coeff_mul_nonneg ih (fun k ↦ ?_) d
    rw [invOfUnit_one_sub_X_pow_eq (2 * m + 1) (by omega), coeff_mk]
    split_ifs <;> norm_num

private lemma coeff_X_pow_nonneg (e d : ℕ) : 0 ≤ coeff d ((X : ℤ⟦X⟧) ^ e) := by
  rw [coeff_X_pow]; split_ifs <;> norm_num

/-- The `n`-th formal summand of Ramanujan's third-order mock theta function $\omega(X)$:
$X^{2 n (n + 1)} / (X; X^2)_{n + 1}^2 \in R\llbracket X \rrbracket$. -/
noncomputable def ramanujanOmegaTerm (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
    invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (n + 1)) 1 ^ 2

/-- Definitional unfolding of `PowerSeries.ramanujanOmegaTerm`. -/
theorem ramanujanOmegaTerm_def (R : Type*) [CommRing R] (n : ℕ) :
    ramanujanOmegaTerm R n =
      (X : R⟦X⟧) ^ (2 * n * (n + 1)) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (n + 1)) 1 ^ 2 := by
  rfl

/-- Divisibility of `PowerSeries.ramanujanOmegaTerm R n` by `X ^ (2 * n * (n + 1))`. -/
theorem X_pow_dvd_ramanujanOmegaTerm (R : Type*) [CommRing R] (n : ℕ) :
    (X : R⟦X⟧) ^ (2 * n * (n + 1)) ∣ ramanujanOmegaTerm R n := by
  rw [ramanujanOmegaTerm_def]; exact dvd_mul_right _ _

private lemma coeff_ramanujanOmegaTerm_nonneg (n d : ℕ) :
    0 ≤ coeff d (ramanujanOmegaTerm ℤ n) := by
  rw [ramanujanOmegaTerm_def, sq]
  exact coeff_mul_nonneg (coeff_X_pow_nonneg _)
    (coeff_mul_nonneg (coeff_invQPochOdd_nonneg (n + 1)) (coeff_invQPochOdd_nonneg (n + 1))) d

/-- Ramanujan's formal third-order mock theta function
$$\omega(X) = \sum_{n = 0}^{\infty} \frac{X^{2 n (n + 1)}}{(X; X^2)_{n + 1}^2}
  \in R\llbracket X \rrbracket.$$ -/
noncomputable def ramanujanOmega (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), ramanujanOmegaTerm R n)

/-- Definitional unfolding of `PowerSeries.ramanujanOmega`. -/
theorem ramanujanOmega_def (R : Type*) [CommRing R] :
    ramanujanOmega R =
      mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), ramanujanOmegaTerm R n) := by
  rfl

/-- Coefficient extraction formula for `PowerSeries.ramanujanOmega`. -/
theorem coeff_ramanujanOmega (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (ramanujanOmega R) =
      coeff d (∑ n ∈ Finset.range (d + 1), ramanujanOmegaTerm R n) := by
  exact coeff_mk d _

private lemma map_invQPochOdd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) :
    map φ (invQPochOdd R m) = invQPochOdd S m := by
  have hcc : constantCoeff (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) m) =
      ((1 : Rˣ) : R) := by
    rw [constantCoeff_qPochhammer_X_sq R m, Units.val_one]
  dsimp only [invQPochOdd]
  rw [map_invOfUnit φ hcc, QAnalogue.map_qPochhammer, map_X, map_pow, map_X, map_one]

private lemma map_ramanujanOmegaTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) : map φ (ramanujanOmegaTerm R n) = ramanujanOmegaTerm S n := by
  rw [ramanujanOmegaTerm_def, ramanujanOmegaTerm_def, map_mul, map_pow, map_X, map_pow]
  exact congrArg₂ (· * · ^ 2) rfl (map_invQPochOdd φ (n + 1))

/-- Ring homomorphisms commute with `PowerSeries.ramanujanOmega`. -/
theorem map_ramanujanOmega {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    map φ (ramanujanOmega R) = ramanujanOmega S := by
  ext d
  rw [coeff_map, coeff_ramanujanOmega, coeff_ramanujanOmega, ← coeff_map, map_sum]
  exact congrArg (coeff d) (Finset.sum_congr rfl fun n _ ↦ map_ramanujanOmegaTerm φ n)

/-- Constant coefficient of `PowerSeries.ramanujanOmega R` equals `1`. -/
@[simp, grind =]
theorem constantCoeff_ramanujanOmega (R : Type*) [CommRing R] :
    constantCoeff (ramanujanOmega R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_ramanujanOmega, Finset.range_one,
    Finset.sum_singleton, ramanujanOmegaTerm_def, mul_zero, zero_mul, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff, map_pow, constantCoeff_invOfUnit]
  simp

/-- Coefficientwise convergence of the defining series to `PowerSeries.ramanujanOmega`. -/
theorem hasSum_ramanujanOmega (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (ramanujanOmegaTerm R) (ramanujanOmega R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_ramanujanOmega, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  have hpow : d + 1 ≤ 2 * n * (n + 1) := by nlinarith
  exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : R⟦X⟧) hpow).trans
    (X_pow_dvd_ramanujanOmegaTerm R n)) d (Nat.lt_succ_self d)

/-- `tsum` identity for `PowerSeries.ramanujanOmega` over a Hausdorff topological ring `R`. -/
theorem ramanujanOmega_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    ramanujanOmega R = ∑' n : ℕ, ramanujanOmegaTerm R n :=
  (hasSum_ramanujanOmega R).tsum_eq.symm

private noncomputable def ramanujanOmegaRogersFineSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (n + 1) * invQPochOdd R (n + 1))

private lemma ramanujanOmegaRogersFineSeries_def (R : Type*) [CommRing R] :
    ramanujanOmegaRogersFineSeries R =
      mk fun d ↦ coeff d
        (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (n + 1) * invQPochOdd R (n + 1)) := by
  rfl

private lemma coeff_ramanujanOmegaRogersFineSeries (R : Type*) [CommRing R] (d : ℕ) :
    coeff d (ramanujanOmegaRogersFineSeries R) =
      coeff d (∑ n ∈ Finset.range (d + 1), (X : R⟦X⟧) ^ (n + 1) * invQPochOdd R (n + 1)) :=
  coeff_mk d _

private lemma map_ramanujanOmegaRogersFineSeries {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) :
    map φ (ramanujanOmegaRogersFineSeries R) = ramanujanOmegaRogersFineSeries S := by
  ext d
  rw [coeff_map, coeff_ramanujanOmegaRogersFineSeries, coeff_ramanujanOmegaRogersFineSeries,
    ← coeff_map, map_sum]
  refine congrArg (coeff d) (Finset.sum_congr rfl fun n _ ↦ ?_)
  rw [map_mul, map_pow, map_X, map_invQPochOdd]

end FormalOmega

end PowerSeries

/-! ### Analytic mock theta $\omega(q)$, Rogers--Fine identity, and Taylor evaluation bridge -/

namespace QSeries

open scoped PowerSeries Polynomial

section AnalyticDef

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Analytic Ramanujan third-order mock theta function on the open unit disk
$\lVert q \rVert < 1$:
$$\omega(q) = \sum_{n = 0}^{\infty} \frac{q^{2 n (n + 1)}}{(q; q^2)_{n + 1}^2}.$$ -/
noncomputable def ramanujanOmegaAnalytic (q : 𝕜) : 𝕜 :=
  ∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2

/-- Definitional unfolding of `QSeries.ramanujanOmegaAnalytic`. -/
theorem ramanujanOmegaAnalytic_def (q : 𝕜) :
    ramanujanOmegaAnalytic q =
      ∑' n : ℕ, q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2 := by
  rfl

end AnalyticDef

section AnalyticTheory

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
private lemma norm_pow_lt_one_pos {q : 𝕜} (hq : ‖q‖ < 1) {s : ℕ} (hs : 1 ≤ s) :
    ‖q ^ s‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

omit [CompleteSpace 𝕜] in
private lemma mul_qSq_pow_ne_one {a q : 𝕜} (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    a * (q ^ 2) ^ k ≠ 1 := fun hk ↦ by
  have hlt : ‖a * (q ^ 2) ^ k‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg _) (norm_pow_lt_one_pos hq (by decide)).le)).trans_lt ha
  rw [hk, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma real_qPochhammerInf_sq_pos_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    0 < TauCeti.qPochhammerInf r (r ^ 2) ∧
      TauCeti.qPochhammerInf r (r ^ 2) ≤ TauCeti.qPochhammer r (r ^ 2) m := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hr2_norm : ‖r ^ 2‖ < 1 := norm_pow_lt_one_pos hr_norm (by decide)
  have hpos : 0 < TauCeti.qPochhammerInf r (r ^ 2) := by
    have hle : 0 ≤ TauCeti.qPochhammerInf r (r ^ 2) :=
      ge_of_tendsto (TauCeti.tendsto_qPochhammer hr2_norm r)
        (Filter.Eventually.of_forall fun k ↦
          (TauCeti.qPochhammer_pos hr1 (pow_nonneg hr0 2)
            (pow_le_one₀ hr0 hr1.le) k).le)
    exact lt_of_le_of_ne hle
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr2_norm hr_norm).symm
  have htail : TauCeti.qPochhammerInf (r * (r ^ 2) ^ m) (r ^ 2) ≤ 1 := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hr2_norm (r * (r ^ 2) ^ m))
      (Filter.Eventually.of_forall fun k ↦ ?_)
    rw [TauCeti.qPochhammer_def]
    refine Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr ?_) (fun j _ ↦ sub_le_self 1 ?_)
    · have h1 : r * (r ^ 2) ^ m ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg (pow_nonneg hr0 2) m) hr1.le).trans
          (pow_le_one₀ (pow_nonneg hr0 2) (pow_le_one₀ hr0 hr1.le))
      exact (mul_le_of_le_one_left (pow_nonneg (pow_nonneg hr0 2) j) h1).trans
        (pow_le_one₀ (pow_nonneg hr0 2) (pow_le_one₀ hr0 hr1.le))
    · exact mul_nonneg (mul_nonneg hr0 (pow_nonneg (pow_nonneg hr0 2) m))
        (pow_nonneg (pow_nonneg hr0 2) j)
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hr2_norm r m
  have hle : TauCeti.qPochhammerInf r (r ^ 2) ≤ TauCeti.qPochhammer r (r ^ 2) m := by
    calc TauCeti.qPochhammerInf r (r ^ 2)
        = TauCeti.qPochhammer r (r ^ 2) m * TauCeti.qPochhammerInf (r * (r ^ 2) ^ m) (r ^ 2) :=
          hfac
      _ ≤ TauCeti.qPochhammer r (r ^ 2) m * 1 :=
          mul_le_mul_of_nonneg_left htail
            (TauCeti.qPochhammer_pos hr1 (pow_nonneg hr0 2) (pow_le_one₀ hr0 hr1.le) m).le
      _ = TauCeti.qPochhammer r (r ^ 2) m := mul_one _
  exact ⟨hpos, hle⟩

/-- Absolute summability of `QSeries.ramanujanOmegaAnalytic q` on $\lVert q \rVert < 1$ over any
complete normed field `𝕜`. -/
theorem summable_norm_ramanujanOmegaAnalytic {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hinf_ne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  let C : ℝ := 2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) / ‖TauCeti.qPochhammerInf q (q ^ 2)‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (C ^ 2))
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q (n + 1)
  have hne_qp : TauCeti.qPochhammer q (q ^ 2) (n + 1) ≠ 0 := left_ne_zero_of_mul (hfac ▸ hinf_ne)
  have hne_sh : TauCeti.qPochhammerInf (q * (q ^ 2) ^ (n + 1)) (q ^ 2) ≠ 0 :=
    right_ne_zero_of_mul (hfac ▸ hinf_ne)
  have hinveq : (TauCeti.qPochhammer q (q ^ 2) (n + 1))⁻¹ =
      TauCeti.qPochhammerInf (q * (q ^ 2) ^ (n + 1)) (q ^ 2) /
        TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [hfac]; field_simp [hinf_ne, hne_qp, hne_sh]
  have hsh_le : ‖TauCeti.qPochhammerInf (q * (q ^ 2) ^ (n + 1)) (q ^ 2)‖ ≤
      2 * Real.exp (‖q ^ 2‖ / (1 - ‖q ^ 2‖)) := by
    have hpow1 : ‖q * (q ^ 2) ^ (n + 1)‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg _) hq2.le)).trans hq.le
    have h1 : ‖1 - q * (q ^ 2) ^ (n + 1)‖ ≤ 2 :=
      (norm_sub_le (1 : 𝕜) _).trans (by rw [norm_one]; linarith)
    have h2 : ‖q ^ 2‖ * ‖q * (q ^ 2) ^ (n + 1)‖ / (1 - ‖q ^ 2‖) ≤ ‖q ^ 2‖ / (1 - ‖q ^ 2‖) :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hpow1)
        (sub_pos.mpr hq2).le
    exact (TauCeti.norm_qPochhammerInf_le hq2 _).trans
      (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) (by norm_num))
  have hinv_le : ‖(TauCeti.qPochhammer q (q ^ 2) (n + 1))⁻¹‖ ≤ C := by
    rw [hinveq, norm_div]
    exact div_le_div_of_nonneg_right hsh_le (norm_nonneg _)
  have hpowq : ‖q‖ ^ (2 * n * (n + 1)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  rw [norm_div, norm_pow, norm_pow, div_eq_mul_inv, ← inv_pow, ← norm_inv]
  have hC : 0 ≤ C := by positivity
  calc ‖q‖ ^ (2 * n * (n + 1)) * ‖(TauCeti.qPochhammer q (q ^ 2) (n + 1))⁻¹‖ ^ 2
      ≤ ‖q‖ ^ n * C ^ 2 := by gcongr
    _ = C ^ 2 * ‖q‖ ^ n := by ring

/-- Rogers--Fine representation of Ramanujan's third-order mock theta function on
$\lVert q \rVert < 1$:
$$q\,\omega(q) = \sum_{n = 0}^{\infty} \frac{q^{n + 1}}{(q; q^2)_{n + 1}}.$$ -/
theorem q_mul_ramanujanOmegaAnalytic_eq_tsum {q : 𝕜} (hq : ‖q‖ < 1) :
    q * ramanujanOmegaAnalytic q =
      ∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  · have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq (by decide)
    have hq3 : ‖q ^ 3‖ < 1 := norm_pow_lt_one_pos hq (by decide)
    have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
    have h1q : 1 - q ≠ 0 := fun h ↦ by
      have : q = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hq
      exact lt_irrefl 1 hq
    have hrf := QCalculus.tsum_rogersFine' (α := (0 : 𝕜)) (β := q ^ 3) (q := q ^ 2) (w := q)
      hq2 hq hq3_ne (mul_qSq_pow_ne_one hq3 hq) (mul_qSq_pow_ne_one hq hq)
    have hmul := congrArg ((q / (1 - q)) * ·) hrf
    rw [← tsum_mul_left, ← tsum_mul_left] at hmul
    have hlhs : (∑' n : ℕ, (q / (1 - q)) *
          (TauCeti.qPochhammer (0 : 𝕜) (q ^ 2) n /
            TauCeti.qPochhammer (q ^ 3) (q ^ 2) n * q ^ n)) =
        ∑' n : ℕ, q ^ (n + 1) / TauCeti.qPochhammer q (q ^ 2) (n + 1) := by
      refine tsum_congr fun n ↦ ?_
      have hne : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_qSq_pow_ne_one hq3 hq k
      rw [TauCeti.qPochhammer_zero_left, TauCeti.qPochhammer_succ_left q (q ^ 2) n,
        show q * q ^ 2 = q ^ 3 by ring, pow_succ' q n]
      field_simp [h1q, hne]
    have hrhs : (∑' n : ℕ, (q / (1 - q)) *
          ((TauCeti.qPochhammer (0 : 𝕜) (q ^ 2) n *
              TauCeti.qPochhammer (0 * q * q ^ 2 / q ^ 3) (q ^ 2) n *
              (q ^ 3) ^ n * q ^ n * (q ^ 2) ^ (n ^ 2 - n) *
              (1 - 0 * q * (q ^ 2) ^ (2 * n))) /
            (TauCeti.qPochhammer (q ^ 3) (q ^ 2) n *
              TauCeti.qPochhammer q (q ^ 2) (n + 1)))) =
        q * ramanujanOmegaAnalytic q := by
      rw [ramanujanOmegaAnalytic_def, ← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      have hne3 : TauCeti.qPochhammer (q ^ 3) (q ^ 2) n ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_qSq_pow_ne_one hq3 hq k
      have hne1 : TauCeti.qPochhammer q (q ^ 2) (n + 1) ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ mul_qSq_pow_ne_one hq hq k
      have hpow_eq : (q ^ 3) ^ n * q ^ n * (q ^ 2) ^ (n ^ 2 - n) = q ^ (2 * n * (n + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        have hn_le : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
        congr 1; zify [hn_le]; ring
      simp only [zero_mul, zero_div, TauCeti.qPochhammer_zero_left, one_mul, sub_zero, mul_one]
      rw [hpow_eq, TauCeti.qPochhammer_succ_left q (q ^ 2) n, show q * q ^ 2 = q ^ 3 by ring, sq]
      field_simp [h1q, hne3, hne1]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm

section FormalAnalyticBridge

omit [CompleteSpace 𝕜] in
private lemma norm_intCast_le_abs (z : ℤ) : ‖(z : 𝕜)‖ ≤ |(z : ℝ)| := by
  have hnat : ∀ n : ℕ, ‖(n : 𝕜)‖ ≤ (n : ℝ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ]
      exact (norm_add_le (n : 𝕜) 1).trans (by rw [norm_one]; linarith)
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [Int.negSucc_eq]; push_cast
    rw [norm_neg, abs_neg, abs_of_nonneg (by positivity)]
    simpa using hnat (n + 1)

private lemma qPochhammer_inv_eval_data (m : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦
        ‖((PowerSeries.coeff d (PowerSeries.invQPochOdd ℤ m) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d (PowerSeries.invQPochOdd ℤ m) : ℤ) : 𝕜) * q ^ d)
        (TauCeti.qPochhammer q (q ^ 2) m)⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one_pos hq (by decide)
  have hf := summable_norm_coeff_invOfUnit_qPochInfShift (𝕜 := 𝕜) (by decide : 1 ≤ 1)
    (by decide : 1 ≤ 2) hq
  have hg := summable_norm_coeff_qPochInfShift (𝕜 := 𝕜) (by omega : 1 ≤ 1 + 2 * m)
    (by decide : 1 ≤ 2) hq
  have hAf := hasSum_coeff_invOfUnit_qPochInfShift (𝕜 := 𝕜) (by decide : 1 ≤ 1)
    (by decide : 1 ≤ 2) hq
  have hBg := hasSum_coeff_qPochInfShift (𝕜 := 𝕜) (by omega : 1 ≤ 1 + 2 * m)
    (by decide : 1 ≤ 2) hq
  rw [pow_one] at hAf
  have hpow : q ^ (1 + 2 * m) = q * (q ^ 2) ^ m := by rw [pow_add, pow_one, pow_mul]
  rw [hpow] at hBg
  have hmul_s := summable_norm_coeff_mul_of_summable_norm hf hg
  have hmul_h := hasSum_coeff_mul_of_summable_norm hf hg hAf hBg
  rw [← PowerSeries.invQPochOdd_eq_mul_shift ℤ m] at hmul_s hmul_h
  have hval : (TauCeti.qPochhammerInf q (q ^ 2))⁻¹ *
      TauCeti.qPochhammerInf (q * (q ^ 2) ^ m) (q ^ 2) =
      (TauCeti.qPochhammer q (q ^ 2) m)⁻¹ := by
    have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 q m
    have hqp_ne : TauCeti.qPochhammer q (q ^ 2) m ≠ 0 := left_ne_zero_of_mul (hfac ▸ hinf_ne)
    have hsh_ne : TauCeti.qPochhammerInf (q * (q ^ 2) ^ m) (q ^ 2) ≠ 0 :=
      right_ne_zero_of_mul (hfac ▸ hinf_ne)
    rw [hfac]; field_simp [hinf_ne, hqp_ne, hsh_ne]
  exact ⟨hmul_s, hval ▸ hmul_h⟩

omit [CompleteSpace 𝕜] in
private lemma X_pow_eval_data (e : ℕ) (q : 𝕜) :
    Summable (fun d : ℕ ↦
        ‖((PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ e) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ e) : ℤ) : 𝕜) * q ^ d) (q ^ e) := by
  have heq : (fun d : ℕ ↦ ((PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ e) : ℤ) : 𝕜) * q ^ d) =
      fun d : ℕ ↦ if d = e then q ^ e else 0 := funext fun d ↦ by
    rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> simp [h]
  have hneq : (fun d : ℕ ↦
        ‖((PowerSeries.coeff d ((PowerSeries.X : ℤ⟦X⟧) ^ e) : ℤ) : 𝕜) * q ^ d‖) =
      fun d : ℕ ↦ if d = e then ‖q ^ e‖ else 0 := funext fun d ↦ by
    rw [PowerSeries.coeff_X_pow]; split_ifs with h <;> simp [h]
  rw [heq, hneq]
  exact ⟨(hasSum_ite_eq e ‖q ^ e‖).summable, hasSum_ite_eq e (q ^ e)⟩

private lemma double_sum_bridge (T : ℕ → ℤ⟦X⟧) (A : ℕ → 𝕜) {q : 𝕜} (hq : ‖q‖ < 1) (M : ℝ)
    (hvanish : ∀ d n : ℕ, n ∉ Finset.range (d + 1) → PowerSeries.coeff d (T n) = 0)
    (hT : ∀ n : ℕ,
      Summable (fun d : ℕ ↦ ‖((PowerSeries.coeff d (T n) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d (T n) : ℤ) : 𝕜) * q ^ d) (A n) ∧
      (∑' d : ℕ, ‖((PowerSeries.coeff d (T n) : ℤ) : 𝕜) * q ^ d‖) ≤ M * ‖q‖ ^ n) :
    let F : ℤ⟦X⟧ :=
      PowerSeries.mk fun d ↦ PowerSeries.coeff d (∑ n ∈ Finset.range (d + 1), T n)
    Summable (fun d : ℕ ↦ ‖((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d) (∑' n : ℕ, A n) := by
  intro F
  let u : ℕ × ℕ → 𝕜 := fun p ↦ ((PowerSeries.coeff p.2 (T p.1) : ℤ) : 𝕜) * q ^ p.2
  have hu : ∀ n d : ℕ, ((PowerSeries.coeff d (T n) : ℤ) : 𝕜) * q ^ d = u (n, d) := fun _ _ ↦ rfl
  have hrow : ∀ n : ℕ, Summable fun d : ℕ ↦ ‖u (n, d)‖ := fun n ↦ (hT n).1
  have houter : Summable fun n : ℕ ↦ ∑' d : ℕ, ‖u (n, d)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hT n).2.2) ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left M)
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖u p‖ :=
    (summable_prod_of_nonneg fun p ↦ norm_nonneg (u p)).mpr ⟨hrow, houter⟩
  have hprod : Summable u := hprod_norm.of_norm
  have hswap : Summable fun p : ℕ × ℕ ↦ ‖u (p.2, p.1)‖ :=
    ((Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod_norm).congr fun ⟨_, _⟩ ↦ rfl
  have hcol_summ : Summable fun d : ℕ ↦ ∑' n : ℕ, ‖u (n, d)‖ :=
    ((summable_prod_of_nonneg fun p ↦ norm_nonneg (u (p.2, p.1))).mp hswap).2
  have hcol : ∀ d : ℕ, ((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d = ∑' n : ℕ, u (n, d) :=
    fun d ↦ by
    dsimp only [F]
    rw [PowerSeries.coeff_mk, map_sum, Int.cast_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun n _ ↦ hu n d]
    refine (tsum_eq_sum fun n hn ↦ ?_).symm
    rw [← hu n d, hvanish d n hn, Int.cast_zero, zero_mul]
  have hnorm_le : ∀ d : ℕ, ‖((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d‖ ≤
      ∑' n : ℕ, ‖u (n, d)‖ := fun d ↦ by
    dsimp only [F]
    rw [PowerSeries.coeff_mk, map_sum, Int.cast_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun n _ ↦ hu n d]
    refine (norm_sum_le _ _).trans_eq (tsum_eq_sum fun n hn ↦ ?_).symm
    rw [← hu n d, hvanish d n hn, Int.cast_zero, zero_mul, norm_zero]
  have hF_norm : Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hcol_summ
  have hts : (∑' d : ℕ, ((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d) = ∑' n : ℕ, A n := by
    calc (∑' d : ℕ, ((PowerSeries.coeff d F : ℤ) : 𝕜) * q ^ d)
        = ∑' d : ℕ, ∑' n : ℕ, u (n, d) := tsum_congr hcol
      _ = ∑' n : ℕ, ∑' d : ℕ, u (n, d) :=
          Summable.tsum_comm' (f := fun n d ↦ u (n, d))
            (hprod.congr fun ⟨_, _⟩ ↦ rfl) (fun n ↦ (hrow n).of_norm)
            (fun d ↦ hprod.comp_injective fun _ _ h ↦ by simpa using h)
      _ = ∑' n : ℕ, A n := tsum_congr fun n ↦ (hT n).2.1.tsum_eq
  exact ⟨hF_norm, hts ▸ hF_norm.of_norm.hasSum⟩

private lemma omegaTerm_eval_data (n : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦
        ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : 𝕜) * q ^ d)
        (q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2) ∧
      (∑' d : ℕ,
          ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : 𝕜) * q ^ d‖) ≤
        (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ ^ 2 * ‖q‖ ^ n := by
  have hinv := qPochhammer_inv_eval_data (𝕜 := 𝕜) (n + 1) hq
  have hsq_s := summable_norm_coeff_mul_of_summable_norm hinv.1 hinv.1
  have hsq_h := hasSum_coeff_mul_of_summable_norm hinv.1 hinv.1 hinv.2 hinv.2
  have hpow := X_pow_eval_data (2 * n * (n + 1)) q
  have hterm_s := summable_norm_coeff_mul_of_summable_norm hpow.1 hsq_s
  have hterm_h := hasSum_coeff_mul_of_summable_norm hpow.1 hsq_s hpow.2 hsq_h
  have hterm_eq : PowerSeries.ramanujanOmegaTerm ℤ n =
      (PowerSeries.X : ℤ⟦X⟧) ^ (2 * n * (n + 1)) *
        (PowerSeries.invQPochOdd ℤ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1)) := by
    rw [PowerSeries.ramanujanOmegaTerm_def, sq]; rfl
  rw [← hterm_eq] at hterm_s hterm_h
  rw [← sq, inv_pow, ← div_eq_mul_inv] at hterm_h
  have hq_real : ‖‖q‖‖ < 1 := by simpa only [Real.norm_eq_abs, abs_norm] using hq
  have hinv_r := qPochhammer_inv_eval_data (𝕜 := ℝ) (n + 1) hq_real
  have hsq_rs := summable_norm_coeff_mul_of_summable_norm hinv_r.1 hinv_r.1
  have hsq_rh := hasSum_coeff_mul_of_summable_norm hinv_r.1 hinv_r.1 hinv_r.2 hinv_r.2
  have hpow_r := X_pow_eval_data (2 * n * (n + 1)) ‖q‖
  have hterm_rh := hasSum_coeff_mul_of_summable_norm hpow_r.1 hsq_rs hpow_r.2 hsq_rh
  rw [← hterm_eq] at hterm_rh
  rw [← sq, inv_pow, ← div_eq_mul_inv] at hterm_rh
  have hle : ∀ d : ℕ,
      ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : 𝕜) * q ^ d‖ ≤
        ((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : ℝ) * ‖q‖ ^ d :=
    fun d ↦ by
    rw [norm_mul, norm_pow]
    have hnn := PowerSeries.coeff_ramanujanOmegaTerm_nonneg n d
    have habs : |((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : ℝ)| =
        ((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : ℝ) := by
      exact_mod_cast abs_of_nonneg hnn
    exact mul_le_mul_of_nonneg_right ((norm_intCast_le_abs (𝕜 := 𝕜) _).trans_eq habs)
      (pow_nonneg (norm_nonneg q) d)
  have hts_le : (∑' d : ℕ,
        ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmegaTerm ℤ n) : ℤ) : 𝕜) * q ^ d‖) ≤
      ‖q‖ ^ (2 * n * (n + 1)) / TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) (n + 1) ^ 2 :=
    (hterm_s.tsum_le_tsum hle hterm_rh.summable).trans_eq hterm_rh.tsum_eq
  have hqp := real_qPochhammerInf_sq_pos_le (norm_nonneg q) hq (n + 1)
  have hpow_le : ‖q‖ ^ (2 * n * (n + 1)) ≤ ‖q‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith)
  have hbd : ‖q‖ ^ (2 * n * (n + 1)) / TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) (n + 1) ^ 2 ≤
      (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ ^ 2 * ‖q‖ ^ n := by
    rw [div_eq_mul_inv, ← inv_pow]
    have hinv_le : (TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) (n + 1))⁻¹ ≤
        (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ :=
      inv_anti₀ hqp.1 hqp.2
    have h1 : 0 ≤ (TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) (n + 1))⁻¹ :=
      inv_nonneg.mpr (hqp.1.le.trans hqp.2)
    calc ‖q‖ ^ (2 * n * (n + 1)) * (TauCeti.qPochhammer ‖q‖ (‖q‖ ^ 2) (n + 1))⁻¹ ^ 2
        ≤ ‖q‖ ^ n * (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ ^ 2 := by gcongr
      _ = (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ ^ 2 * ‖q‖ ^ n := by ring
  exact ⟨hterm_s, hterm_h, hts_le.trans hbd⟩

private lemma omega_bridge_pair {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun d : ℕ ↦
        ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmega ℤ) : ℤ) : 𝕜) * q ^ d‖) ∧
      HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d (PowerSeries.ramanujanOmega ℤ) : ℤ) : 𝕜) * q ^ d)
        (ramanujanOmegaAnalytic q) := by
  have hds := double_sum_bridge (PowerSeries.ramanujanOmegaTerm ℤ)
    (fun n : ℕ ↦ q ^ (2 * n * (n + 1)) / TauCeti.qPochhammer q (q ^ 2) (n + 1) ^ 2) hq
    (M := (TauCeti.qPochhammerInf ‖q‖ (‖q‖ ^ 2))⁻¹ ^ 2)
    (fun d n hn ↦ by
      have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      have hpow : d + 1 ≤ 2 * n * (n + 1) := by nlinarith
      exact PowerSeries.X_pow_dvd_iff.mp
        ((pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) hpow).trans
          (PowerSeries.X_pow_dvd_ramanujanOmegaTerm ℤ n)) d (Nat.lt_succ_self d))
    (fun n ↦ omegaTerm_eval_data n hq)
  simpa only [← PowerSeries.ramanujanOmega_def ℤ, ← ramanujanOmegaAnalytic_def q] using hds

/-- Absolute summability of the Taylor series of `PowerSeries.ramanujanOmega ℤ` at `q : 𝕜` for
$\lVert q \rVert < 1$. -/
theorem summable_norm_coeff_ramanujanOmega {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun d : ℕ ↦
      ‖((PowerSeries.coeff d (PowerSeries.ramanujanOmega ℤ) : ℤ) : 𝕜) * q ^ d‖ :=
  (omega_bridge_pair hq).1

/-- Formal-to-analytic `HasSum` bridge: on $\lVert q \rVert < 1$ over any complete normed field
`𝕜`, the Taylor expansion of `PowerSeries.ramanujanOmega ℤ` converges to
`QSeries.ramanujanOmegaAnalytic q`. -/
theorem hasSum_coeff_ramanujanOmega {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum
      (fun d : ℕ ↦ ((PowerSeries.coeff d (PowerSeries.ramanujanOmega ℤ) : ℤ) : 𝕜) * q ^ d)
      (ramanujanOmegaAnalytic q) :=
  (omega_bridge_pair hq).2

/-- Formal-to-analytic `tsum` bridge for `PowerSeries.ramanujanOmega ℤ` at `q : 𝕜`
($\lVert q \rVert < 1$). -/
theorem tsum_coeff_ramanujanOmega {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' d : ℕ, ((PowerSeries.coeff d (PowerSeries.ramanujanOmega ℤ) : ℤ) : 𝕜) * q ^ d) =
      ramanujanOmegaAnalytic q :=
  (hasSum_coeff_ramanujanOmega hq).tsum_eq

private lemma rogersFineTerm_eval_data (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ ↦
        ‖((PowerSeries.coeff d
            ((PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1)) : ℤ) : ℝ) *
          r ^ d‖) ∧
      HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d
              ((PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1)) : ℤ) : ℝ) *
            r ^ d)
        (r ^ (n + 1) / TauCeti.qPochhammer r (r ^ 2) (n + 1)) ∧
      (∑' d : ℕ,
          ‖((PowerSeries.coeff d
              ((PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1)) : ℤ) : ℝ) *
            r ^ d‖) ≤
        (TauCeti.qPochhammerInf r (r ^ 2))⁻¹ * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hinv := qPochhammer_inv_eval_data (𝕜 := ℝ) (n + 1) hr
  have hpow := X_pow_eval_data (n + 1) r
  have hterm_s := summable_norm_coeff_mul_of_summable_norm hpow.1 hinv.1
  have hterm_h := hasSum_coeff_mul_of_summable_norm hpow.1 hinv.1 hpow.2 hinv.2
  rw [← div_eq_mul_inv] at hterm_h
  have hts : (∑' d : ℕ,
        ‖((PowerSeries.coeff d
            ((PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1)) : ℤ) : ℝ) *
          r ^ d‖) =
      r ^ (n + 1) / TauCeti.qPochhammer r (r ^ 2) (n + 1) := by
    rw [← hterm_h.tsum_eq]
    refine tsum_congr fun d ↦ ?_
    have hnn := PowerSeries.coeff_mul_nonneg (PowerSeries.coeff_X_pow_nonneg (n + 1))
      (PowerSeries.coeff_invQPochOdd_nonneg (n + 1)) d
    exact Real.norm_of_nonneg (mul_nonneg (by exact_mod_cast hnn) (pow_nonneg hr0 d))
  have hqp := real_qPochhammerInf_sq_pos_le hr0 hr1 (n + 1)
  have hbd : r ^ (n + 1) / TauCeti.qPochhammer r (r ^ 2) (n + 1) ≤
      (TauCeti.qPochhammerInf r (r ^ 2))⁻¹ * r ^ n := by
    rw [div_eq_mul_inv]
    have hinv_le : (TauCeti.qPochhammer r (r ^ 2) (n + 1))⁻¹ ≤
        (TauCeti.qPochhammerInf r (r ^ 2))⁻¹ :=
      inv_anti₀ hqp.1 hqp.2
    have hpow_le : r ^ (n + 1) ≤ r ^ n := pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)
    have h1 : 0 ≤ (TauCeti.qPochhammer r (r ^ 2) (n + 1))⁻¹ :=
      inv_nonneg.mpr (hqp.1.le.trans hqp.2)
    calc r ^ (n + 1) * (TauCeti.qPochhammer r (r ^ 2) (n + 1))⁻¹
        ≤ r ^ n * (TauCeti.qPochhammerInf r (r ^ 2))⁻¹ := by gcongr
      _ = (TauCeti.qPochhammerInf r (r ^ 2))⁻¹ * r ^ n := by ring
  exact ⟨hterm_s, hterm_h, hts ▸ hbd⟩

private lemma X_mul_ramanujanOmega_eq_rogersFineSeries_int :
    (PowerSeries.X : ℤ⟦X⟧) * PowerSeries.ramanujanOmega ℤ =
      PowerSeries.ramanujanOmegaRogersFineSeries ℤ := by
  refine powerSeries_eq_of_tsum_eq (R := (1 / 2 : ℝ)) (by norm_num) ?_ ?_ ?_
  · intro r hr
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr.1]
    have hx := X_pow_eval_data 1 r
    rw [pow_one] at hx
    exact summable_norm_coeff_mul_of_summable_norm hx.1
      (summable_norm_coeff_ramanujanOmega hr_norm)
  · intro r hr
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr.1]
    have hds := double_sum_bridge
      (fun n : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1))
      (fun n : ℕ ↦ r ^ (n + 1) / TauCeti.qPochhammer r (r ^ 2) (n + 1)) hr_norm
      (M := (TauCeti.qPochhammerInf r (r ^ 2))⁻¹)
      (fun d n hn ↦ by
        have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
        exact PowerSeries.X_pow_dvd_iff.mp
          (dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) (by omega : d + 1 ≤ n + 1)) _)
          d (Nat.lt_succ_self d))
      (fun n ↦ by
        simpa only [Real.norm_of_nonneg hr.1.le] using rogersFineTerm_eval_data n hr.1.le hr1)
    rw [PowerSeries.ramanujanOmegaRogersFineSeries_def ℤ]
    exact hds.1
  · intro r hr
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr.1]
    have hx := X_pow_eval_data 1 r
    rw [pow_one] at hx
    have hmul := hasSum_coeff_mul_of_summable_norm hx.1
      (summable_norm_coeff_ramanujanOmega hr_norm) hx.2 (hasSum_coeff_ramanujanOmega hr_norm)
    have hds := double_sum_bridge
      (fun n : ℕ ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (n + 1) * PowerSeries.invQPochOdd ℤ (n + 1))
      (fun n : ℕ ↦ r ^ (n + 1) / TauCeti.qPochhammer r (r ^ 2) (n + 1)) hr_norm
      (M := (TauCeti.qPochhammerInf r (r ^ 2))⁻¹)
      (fun d n hn ↦ by
        have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
        exact PowerSeries.X_pow_dvd_iff.mp
          (dvd_mul_of_dvd_left (pow_dvd_pow (PowerSeries.X : ℤ⟦X⟧) (by omega : d + 1 ≤ n + 1)) _)
          d (Nat.lt_succ_self d))
      (fun n ↦ by
        simpa only [Real.norm_of_nonneg hr.1.le] using rogersFineTerm_eval_data n hr.1.le hr1)
    rw [PowerSeries.ramanujanOmegaRogersFineSeries_def ℤ, hmul.tsum_eq, pow_one, hds.2.tsum_eq,
      q_mul_ramanujanOmegaAnalytic_eq_tsum hr_norm]

end FormalAnalyticBridge

end AnalyticTheory

end QSeries

/-! ### Formal Rogers--Fine identity for $X \omega(X)$ and witnesses -/

namespace PowerSeries

open QAnalogue
open scoped PowerSeries.WithPiTopology

private lemma X_mul_ramanujanOmega_eq_rogersFineSeries (R : Type*) [CommRing R] :
    (X : R⟦X⟧) * ramanujanOmega R = ramanujanOmegaRogersFineSeries R := by
  have h := congrArg (map (Int.castRingHom R))
    QSeries.X_mul_ramanujanOmega_eq_rogersFineSeries_int
  rw [map_mul, map_X, map_ramanujanOmega, map_ramanujanOmegaRogersFineSeries] at h
  exact h

/-- Formal Rogers--Fine series representation of $X\,\omega(X)$ in $R\llbracket X \rrbracket$:
`HasSum` convergence in the coefficientwise topology. -/
theorem hasSum_X_mul_ramanujanOmega (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun n : ℕ ↦ (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (n + 1)) 1)
      ((X : R⟦X⟧) * ramanujanOmega R) := by
  rw [X_mul_ramanujanOmega_eq_rogersFineSeries R, WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  rw [coeff_ramanujanOmegaRogersFineSeries, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hn' : d + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  exact X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) (by omega : d + 1 ≤ n + 1)) _)
    d (Nat.lt_succ_self d)

/-- Formal Rogers--Fine `tsum` identity for $X\,\omega(X)$ over a Hausdorff topological
commutative ring `R`. -/
theorem X_mul_ramanujanOmega_eq_tsum (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (X : R⟦X⟧) * ramanujanOmega R =
      ∑' n : ℕ, (X : R⟦X⟧) ^ (n + 1) *
        invOfUnit (QAnalogue.qPochhammer (X : R⟦X⟧) ((X : R⟦X⟧) ^ 2) (n + 1)) 1 :=
  (hasSum_X_mul_ramanujanOmega R).tsum_eq.symm

private lemma coeff_ramanujanOmega_lt_four {d : ℕ} (hd : d < 4) :
    coeff d (ramanujanOmega ℤ) = (d : ℤ) + 1 := by
  rw [coeff_ramanujanOmega, map_sum]
  have hvan : ∀ n ∈ Finset.range (d + 1), n ≠ 0 → coeff d (ramanujanOmegaTerm ℤ n) = 0 := by
    intro n _ hn0
    have hpow : d + 1 ≤ 2 * n * (n + 1) := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      nlinarith
    exact X_pow_dvd_iff.mp ((pow_dvd_pow (X : ℤ⟦X⟧) hpow).trans
      (X_pow_dvd_ramanujanOmegaTerm ℤ n)) d (Nat.lt_succ_self d)
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos d)) hvan]
  have h0 : ramanujanOmegaTerm ℤ 0 =
      (mk fun _ : ℕ ↦ (1 : ℤ)) * (mk fun _ : ℕ ↦ (1 : ℤ)) := by
    rw [ramanujanOmegaTerm_def, mul_zero, zero_mul, pow_zero, one_mul, QAnalogue.qPochhammer_one,
      sq, ← pow_one (X : ℤ⟦X⟧), invOfUnit_one_sub_X_pow_eq 1 le_rfl]
    simp only [one_dvd, ↓reduceIte]
  rw [h0, coeff_mul]
  simp only [coeff_mk, mul_one, Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal]
  push_cast; ring

/-- Low-degree coefficient witness for `PowerSeries.ramanujanOmega ℤ`:
`[X^0] ω = 1`, `[X^1] ω = 2`, `[X^2] ω = 3`, and `[X^3] ω = 4`. -/
theorem ramanujanOmega_low_coeffs :
    coeff 0 (ramanujanOmega ℤ) = 1 ∧
      coeff 1 (ramanujanOmega ℤ) = 2 ∧
      coeff 2 (ramanujanOmega ℤ) = 3 ∧
      coeff 3 (ramanujanOmega ℤ) = 4 :=
  ⟨coeff_ramanujanOmega_lt_four (by decide), coeff_ramanujanOmega_lt_four (by decide),
    coeff_ramanujanOmega_lt_four (by decide), coeff_ramanujanOmega_lt_four (by decide)⟩

end PowerSeries

namespace QSeries

/-- Analytic non-vacuity witness: at `q = 1 / 2 : ℝ`, `ramanujanOmegaAnalytic (1 / 2)` is strictly
positive (hence nonzero) and satisfies the Rogers--Fine evaluation identity. -/
theorem ramanujanOmegaAnalytic_witness :
    0 < ramanujanOmegaAnalytic (1 / 2 : ℝ) ∧
      ramanujanOmegaAnalytic (1 / 2 : ℝ) ≠ 0 ∧
      (1 / 2 : ℝ) * ramanujanOmegaAnalytic (1 / 2 : ℝ) =
        ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) /
          TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsumm : Summable fun n : ℕ ↦
      (1 / 2 : ℝ) ^ (2 * n * (n + 1)) /
        TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1) ^ 2 :=
    (summable_norm_ramanujanOmegaAnalytic hq).of_norm
  have hqp_pos : ∀ n : ℕ, 0 < TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1) :=
    fun n ↦ TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) (n + 1)
  have hterm_pos : ∀ n : ℕ,
      0 < (1 / 2 : ℝ) ^ (2 * n * (n + 1)) /
        TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1) ^ 2 :=
    fun n ↦ div_pos (by positivity) (pow_pos (hqp_pos n) 2)
  have hpos : 0 < ramanujanOmegaAnalytic (1 / 2 : ℝ) := by
    rw [ramanujanOmegaAnalytic_def, hsumm.tsum_eq_zero_add]
    have htail : 0 ≤ ∑' n : ℕ,
        (1 / 2 : ℝ) ^ (2 * (n + 1) * (n + 1 + 1)) /
          TauCeti.qPochhammer (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 2) (n + 1 + 1) ^ 2 :=
      tsum_nonneg fun n ↦ (hterm_pos (n + 1)).le
    linarith [hterm_pos 0]
  exact ⟨hpos, hpos.ne', q_mul_ramanujanOmegaAnalytic_eq_tsum hq⟩

end QSeries

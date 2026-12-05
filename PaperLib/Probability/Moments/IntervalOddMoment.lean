module

public import PaperLib.Probability.Moments.TruncatedIntervalMoment

import Mathlib.Analysis.Convex.Cone.Extension
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Odd-Degree Truncated Compact-Interval Moment Problem

This module develops the odd-degree truncated univariate moment problem on compact intervals
$[a, b] \subset \mathbb{R}$ ($a < b$) up to truncation order $2d + 1$ ($d \in \mathbb{N}$),
bridging the odd-degree Markov–Lukács representation
(`Optimization.SumOfSquares.mem_intervalSOSCone_two_mul_add_one_iff`), Marcel Riesz's positive
linear extension theorem (`riesz_extension`), Weierstrass/BLT continuous extension on
$C([a, b], \mathbb{R})$ (`MeasureTheory.existsUnique_continuousLinearMap_Icc_of_nonneg`), and the
compact Riesz–Markov–Kakutani theorem (`LinearMap.exists_regular_integral_eq`):

1. **Odd-degree truncated interval PSD predicate (`IsIntervalOddMomentPSD`)**: for
   $a, b \in \mathbb{R}$, $d \in \mathbb{N}$, and $\mu : \mathbb{N} \to \mathbb{R}$, positive
   semidefiniteness of the two $(d + 1) \times (d + 1)$ localizing moment matrices
   $M_d(\mu; X - a) \succeq 0$ and $M_d(\mu; b - X) \succeq 0$ (specializing on $[0, 1]$ to
   $M_d(\mu; X) \succeq 0$ and $M_d(\mu; 1 - X) \succeq 0$), antitonicity in $d$, implied
   positivity of the unweighted Hankel matrix $M_d(\mu; 1) \succeq 0$ for $a < b$, and
   positivity of $L_\mu(p) \ge 0$ for all polynomials $p \in \mathbb{R}[X]$ with
   $\deg p \le 2d + 1$ nonnegative on $[a, b]$.
2. **Marcel Riesz positive polynomial extension (`exists_positive_extension_polynomial_Icc_odd`)**:
   under `IsIntervalOddMomentPSD a b d μ` ($a < b$), $L_\mu$ restricted to polynomials of
   degree at most $2d + 1$ extends to a linear functional on $\mathbb{R}[X]$ nonnegative on every
   polynomial nonnegative on $[a, b]$.
3. **Odd-degree truncated compact-interval moment theorem
   (`exists_measure_Icc_trunc_odd_moments_iff`)**: for $a < b$ and $d \in \mathbb{N}$,
   `IsIntervalOddMomentPSD a b d μ` holds if and only if there exists a finite regular Borel
   measure $m$ on $\mathbb{R}$ supported on $[a, b]$ matching all moments
   $\int_{\mathbb{R}} x^k\,dm(x) = \mu_k$ for $k \le 2d + 1$, with probability-measure
   specialization when $\mu_0 = 1$
   (`ProbabilityTheory.exists_isProbabilityMeasure_Icc_trunc_odd_moments_iff`)
   and explicit $[0, 1]$ forms.
4. **Sharpness and independence witnesses**: Dirac geometric moments $k \mapsto x^k$ for
   $x \in [a, b]$ satisfy `IsIntervalOddMomentPSD a b d`; on $[0, 1]$ at $d = 0$,
   $(1, 2, 0, \dots)$ satisfies $M_0(\mu; X - 0) \succeq 0$ while failing
   $M_0(\mu; 1 - X) \succeq 0$, whereas $(1, -1, 0, \dots)$ satisfies
   $M_0(\mu; 1 - X) \succeq 0$ while failing $M_0(\mu; X - 0) \succeq 0$.

## Main declarations

- `MeasureTheory.IsIntervalOddMomentPSD`, `MeasureTheory.isIntervalOddMomentPSD_def`,
  `MeasureTheory.isIntervalOddMomentPSD_iff`,
  `MeasureTheory.isIntervalOddMomentPSD_zero_one_iff`,
  `MeasureTheory.IsIntervalOddMomentPSD.of_le`,
  `MeasureTheory.IsIntervalOddMomentPSD.posSemidef_one`,
  `MeasureTheory.IsIntervalOddMomentPSD.zero_nonneg`,
  `MeasureTheory.momentLinearMap_nonneg_of_mem_intervalSOSCone_odd`,
  `MeasureTheory.momentLinearMap_nonneg_of_eval_nonneg_Icc_odd`.
- `MeasureTheory.exists_positive_extension_polynomial_Icc_odd`.
- `MeasureTheory.exists_measure_Icc_of_isIntervalOddMomentPSD`,
  `MeasureTheory.isIntervalOddMomentPSD_of_measure_Icc`,
  `MeasureTheory.exists_measure_Icc_trunc_odd_moments_iff`,
  `MeasureTheory.exists_measure_Icc_zero_one_of_truncMomentMatrix_posSemidef`.
- `ProbabilityTheory.exists_isProbabilityMeasure_Icc_of_isIntervalOddMomentPSD`,
  `ProbabilityTheory.exists_isProbabilityMeasure_Icc_trunc_odd_moments_iff`,
  `ProbabilityTheory.exists_isProbabilityMeasure_Icc_zero_one_of_truncMomentMatrix_posSemidef`.
- `MeasureTheory.isIntervalOddMomentPSD_pow`,
  `MeasureTheory.oneTwoZeroSeq`,
  `MeasureTheory.posSemidef_truncMomentMatrix_X_sub_zero_oneTwoZeroSeq`,
  `MeasureTheory.not_posSemidef_truncMomentMatrix_one_sub_X_oneTwoZeroSeq`,
  `MeasureTheory.not_isIntervalOddMomentPSD_oneTwoZeroSeq`,
  `MeasureTheory.oneNegOneZeroSeq`,
  `MeasureTheory.posSemidef_truncMomentMatrix_one_sub_X_oneNegOneZeroSeq`,
  `MeasureTheory.not_posSemidef_truncMomentMatrix_X_sub_zero_oneNegOneZeroSeq`,
  `MeasureTheory.not_isIntervalOddMomentPSD_oneNegOneZeroSeq`.
-/

public section

open Polynomial Set Optimization.SumOfSquares

namespace MeasureTheory

section OddTruncMomentCondition

/-- A sequence $\mu : \mathbb{N} \to \mathbb{R}$ satisfies the *odd-degree truncated $[a, b]$
moment matrix PSD conditions of order $d$* (governing moments up to order $2d + 1$) if both
$(d + 1) \times (d + 1)$ localizing matrices $M_d(\mu; X - a)$ and $M_d(\mu; b - X)$ are
positive semidefinite. -/
@[expose] def IsIntervalOddMomentPSD (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) : Prop :=
  (truncMomentMatrix d μ (X - C a)).PosSemidef ∧
    (truncMomentMatrix d μ (C b - X)).PosSemidef

/-- Definitional unfolding of `IsIntervalOddMomentPSD`. -/
lemma isIntervalOddMomentPSD_def (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) :
    IsIntervalOddMomentPSD a b d μ =
      ((truncMomentMatrix d μ (X - C a)).PosSemidef ∧
        (truncMomentMatrix d μ (C b - X)).PosSemidef) :=
  rfl

/-- Characterization of `IsIntervalOddMomentPSD a b d μ`. -/
@[simp, grind =]
theorem isIntervalOddMomentPSD_iff (a b : ℝ) (d : ℕ) (μ : ℕ → ℝ) :
    IsIntervalOddMomentPSD a b d μ ↔
      (truncMomentMatrix d μ (X - C a)).PosSemidef ∧
        (truncMomentMatrix d μ (C b - X)).PosSemidef :=
  Iff.rfl

/-- On $[0, 1]$, `IsIntervalOddMomentPSD 0 1 d μ` simplifies to $M_d(\mu; X) \succeq 0$
together with $M_d(\mu; 1 - X) \succeq 0$. -/
theorem isIntervalOddMomentPSD_zero_one_iff (d : ℕ) (μ : ℕ → ℝ) :
    IsIntervalOddMomentPSD 0 1 d μ ↔
      (truncMomentMatrix d μ X).PosSemidef ∧
        (truncMomentMatrix d μ (1 - X)).PosSemidef := by
  simp [isIntervalOddMomentPSD_iff]

/-- `IsIntervalOddMomentPSD` is antitone in the truncation order $d$. -/
theorem IsIntervalOddMomentPSD.of_le {a b : ℝ} {d₁ d₂ : ℕ} {μ : ℕ → ℝ} (hd : d₁ ≤ d₂)
    (h : IsIntervalOddMomentPSD a b d₂ μ) : IsIntervalOddMomentPSD a b d₁ μ :=
  ⟨posSemidef_truncMomentMatrix_of_le hd h.1, posSemidef_truncMomentMatrix_of_le hd h.2⟩

/-- For $a < b$, `IsIntervalOddMomentPSD a b d μ` implies positive semidefiniteness of the
unweighted order-$d$ Hankel moment matrix $M_d(\mu; 1)$, since
$(b - a) = (X - a) + (b - X)$. -/
theorem IsIntervalOddMomentPSD.posSemidef_one {a b : ℝ} (hab : a < b) {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsIntervalOddMomentPSD a b d μ) : (truncMomentMatrix d μ 1).PosSemidef := by
  rw [posSemidef_truncMomentMatrix_iff]
  intro q hq
  have h1 : 0 ≤ momentLinearMap μ ((X - C a) * q ^ 2) :=
    posSemidef_truncMomentMatrix_iff.mp hpsd.1 q hq
  have h2 : 0 ≤ momentLinearMap μ ((C b - X) * q ^ 2) :=
    posSemidef_truncMomentMatrix_iff.mp hpsd.2 q hq
  have hcomb : ((X - C a) * q ^ 2) + ((C b - X) * q ^ 2) = (b - a) • (1 * q ^ 2) := by
    simp only [smul_eq_C_mul, map_sub, one_mul]
    ring
  have hsum : 0 ≤ (b - a) * momentLinearMap μ (1 * q ^ 2) := by
    have hnonneg := add_nonneg h1 h2
    rw [← map_add, hcomb, map_smul, smul_eq_mul] at hnonneg
    exact hnonneg
  exact nonneg_of_mul_nonneg_right hsum (sub_pos.mpr hab)

/-- Under `IsIntervalOddMomentPSD a b d μ`, the moment functional `momentLinearMap μ` is
nonnegative on `intervalSOSCone a b (2 * d + 1)`. -/
theorem momentLinearMap_nonneg_of_mem_intervalSOSCone_odd {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsIntervalOddMomentPSD a b d μ) {p : ℝ[X]}
    (hp : p ∈ intervalSOSCone a b (2 * d + 1)) : 0 ≤ momentLinearMap μ p := by
  rw [mem_intervalSOSCone_two_mul_add_one_iff] at hp
  rcases hp with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
  rw [map_add]
  exact add_nonneg
    (momentLinearMap_mul_isUniBoundedSOS_nonneg hpsd.1 hs₀)
    (momentLinearMap_mul_isUniBoundedSOS_nonneg hpsd.2 hs₁)

/-- Under `IsIntervalOddMomentPSD a b d μ` with $a < b$, the moment functional
`momentLinearMap μ` is nonnegative on every polynomial $p \in \mathbb{R}[X]$ of degree at most
$2d + 1$ that is nonnegative on $[a, b]$. -/
theorem momentLinearMap_nonneg_of_eval_nonneg_Icc_odd {a b : ℝ} (hab : a < b) {d : ℕ}
    {μ : ℕ → ℝ} (hpsd : IsIntervalOddMomentPSD a b d μ) {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 2 * d + 1)
    (hnonneg : ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) : 0 ≤ momentLinearMap μ p :=
  momentLinearMap_nonneg_of_mem_intervalSOSCone_odd hpsd
    ((mem_intervalSOSCone_iff hab).mpr ⟨hdeg, hnonneg⟩)

/-- For $a < b$, every sequence satisfying `IsIntervalOddMomentPSD a b d μ` has nonnegative
zeroth moment $\mu_0 \ge 0$. -/
theorem IsIntervalOddMomentPSD.zero_nonneg {a b : ℝ} (hab : a < b) {d : ℕ} {μ : ℕ → ℝ}
    (hpsd : IsIntervalOddMomentPSD a b d μ) : 0 ≤ μ 0 := by
  have h := momentLinearMap_nonneg_of_eval_nonneg_Icc_odd hab hpsd (p := 1) (by simp)
    (fun _ _ ↦ by simp)
  rw [← pow_zero (X : ℝ[X]), momentLinearMap_X_pow] at h
  exact h

end OddTruncMomentCondition

section PositiveExtensionIccOdd

/-- **Marcel Riesz positive extension for odd-degree truncated interval moments**: under
`IsIntervalOddMomentPSD a b d μ` ($a < b$), there exists a linear functional
$L : \mathbb{R}[X] \to \mathbb{R}$ agreeing with `momentLinearMap μ` on all polynomials of degree
at most $2d + 1$ and nonnegative on every polynomial nonnegative on $[a, b]$. -/
theorem exists_positive_extension_polynomial_Icc_odd {a b : ℝ} (hab : a < b) {d : ℕ}
    {μ : ℕ → ℝ} (hpsd : IsIntervalOddMomentPSD a b d μ) :
    ∃ L : ℝ[X] →ₗ[ℝ] ℝ,
      (∀ p : ℝ[X], p.natDegree ≤ 2 * d + 1 → L p = momentLinearMap μ p) ∧
        ∀ p : ℝ[X], (∀ x ∈ Set.Icc a b, 0 ≤ p.eval x) → 0 ≤ L p := by
  let posCone : PointedCone ℝ ℝ[X] :=
    { carrier := {p : ℝ[X] | ∀ x ∈ Set.Icc a b, 0 ≤ p.eval x}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hp hq x hx ↦ by rw [eval_add]; exact add_nonneg (hp x hx) (hq x hx)
      smul_mem' := fun c _ hp x hx ↦ by
        simp only [eval_smul]; exact mul_nonneg c.2 (hp x hx) }
  let F : Submodule ℝ ℝ[X] := Polynomial.degreeLE ℝ (2 * d + 1)
  let f_pmap : ℝ[X] →ₗ.[ℝ] ℝ := ⟨F, (momentLinearMap μ).domRestrict F⟩
  have hf_nonneg : ∀ p : f_pmap.domain, (p : ℝ[X]) ∈ posCone → 0 ≤ f_pmap p := by
    intro p hp
    have hdeg : (p : ℝ[X]).natDegree ≤ 2 * d + 1 :=
      natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp p.2)
    exact momentLinearMap_nonneg_of_eval_nonneg_Icc_odd hab hpsd hdeg hp
  have hf_dense : ∀ p : ℝ[X], ∃ q : f_pmap.domain, (q : ℝ[X]) + p ∈ posCone := fun p ↦ by
    let M : ℝ := ‖polyToContinuousMapIcc a b p‖
    have hCM_mem : C M ∈ F :=
      Polynomial.mem_degreeLE.mpr (degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
    refine ⟨⟨C M, hCM_mem⟩, fun x hx ↦ ?_⟩
    have hle : |p.eval x| ≤ M := by
      simpa [Real.norm_eq_abs, polyToContinuousMapIcc_apply] using
        (polyToContinuousMapIcc a b p).norm_coe_le_norm ⟨x, hx⟩
    simp only [eval_add, eval_C]
    linarith [(abs_le.mp hle).1]
  obtain ⟨L, hL_eq, hL_pos⟩ := riesz_extension posCone f_pmap hf_nonneg hf_dense
  refine ⟨L, fun p hdeg ↦ ?_, fun p hp ↦ hL_pos p hp⟩
  have hp_mem : p ∈ F :=
    Polynomial.mem_degreeLE.mpr (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg))
  exact hL_eq ⟨p, hp_mem⟩

end PositiveExtensionIccOdd

section IntervalOddMomentTheorem

/-- **Odd-degree truncated compact-interval moment extension theorem (sufficiency)**: for
$a < b$, $d \in \mathbb{N}$, and $\mu : \mathbb{N} \to \mathbb{R}$ satisfying
`IsIntervalOddMomentPSD a b d μ`, there exists a finite regular Borel measure $m$ on
$\mathbb{R}$ supported on $[a, b]$ with $m(\mathbb{R}) = \mathrm{ofReal}(\mu_0)$ such that
$\int_{\mathbb{R}} x^k\,dm(x) = \int_{[a, b]} x^k\,dm(x) = \mu_k$ for all $k \le 2d + 1$. -/
theorem exists_measure_Icc_of_isIntervalOddMomentPSD {a b : ℝ} (hab : a < b) {d : ℕ}
    {μ : ℕ → ℝ} (hpsd : IsIntervalOddMomentPSD a b d μ) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
      m Set.univ = ENNReal.ofReal (μ 0) ∧
      (∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d + 1, ∫ x in Set.Icc a b, x ^ k ∂m = μ k) := by
  obtain ⟨L, hL_eq, hL_pos⟩ := exists_positive_extension_polynomial_Icc_odd hab hpsd
  obtain ⟨Λ, ⟨hΛ_eq, hΛ_pos⟩, _⟩ := existsUnique_continuousLinearMap_Icc_of_nonneg a b L hL_pos
  obtain ⟨ν, _, hν_int⟩ := LinearMap.exists_regular_integral_eq Λ.toLinearMap hΛ_pos
  have hν_fin : IsFiniteMeasure ν := inferInstance
  let m : Measure ℝ := ν.map Subtype.val
  have hm_fin : IsFiniteMeasure m := Measure.isFiniteMeasure_map ν Subtype.val
  have hm_reg : m.Regular := inferInstance
  have hm_compl : m (Set.Icc a b)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have hempty : (Subtype.val ⁻¹' (Set.Icc a b)ᶜ : Set (Set.Icc a b)) = ∅ := by
      ext x; exact ⟨fun hx ↦ hx x.2, False.elim⟩
    rw [hempty, measure_empty]
  have hm_mom : ∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k := fun k hk ↦ by
    have hint : ∫ x : ℝ, x ^ k ∂m = ∫ x : Set.Icc a b, (x : ℝ) ^ k ∂ν :=
      integral_map measurable_subtype_coe.aemeasurable
        (continuous_id.pow k).aestronglyMeasurable
    rw [hint]
    have hpow : (fun x : Set.Icc a b ↦ (x : ℝ) ^ k) =
        fun x : Set.Icc a b ↦ polyToContinuousMapIcc a b (X ^ k) x := by
      ext x; simp
    rw [hpow, hν_int (polyToContinuousMapIcc a b (X ^ k)),
      ContinuousLinearMap.coe_coe, hΛ_eq (X ^ k),
      hL_eq (X ^ k) (by simpa using hk), momentLinearMap_X_pow]
  have hm_set : ∀ k ≤ 2 * d + 1, ∫ x in Set.Icc a b, x ^ k ∂m = μ k := fun k hk ↦ by
    have hrestrict : m.restrict (Set.Icc a b) = m :=
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hm_compl)
    rw [hrestrict]
    exact hm_mom k hk
  have hm_univ : m Set.univ = ENNReal.ofReal (μ 0) := by
    have h0 := hm_mom 0 (Nat.zero_le _)
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one, measureReal_def] at h0
    rw [← h0, ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
  exact ⟨m, hm_fin, hm_reg, hm_compl, hm_univ, hm_mom, hm_set⟩

/-- Every finite Borel measure supported on $[a, b]$ matching $\mu_k$ for $k \le 2d + 1$ induces
a sequence satisfying `IsIntervalOddMomentPSD a b d μ`. -/
theorem isIntervalOddMomentPSD_of_measure_Icc {a b : ℝ} {d : ℕ} {μ : ℕ → ℝ}
    {m : Measure ℝ} [IsFiniteMeasure m] (hsupp : m (Set.Icc a b)ᶜ = 0)
    (hmom : ∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k) :
    IsIntervalOddMomentPSD a b d μ := by
  have hdeg_left : (X - C a).natDegree ≤ 1 := by rw [natDegree_X_sub_C]
  have hdeg_right : (C b - X).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  refine ⟨posSemidef_truncMomentMatrix_of_measure_Icc hsupp
    (fun x hx ↦ by simp [sub_nonneg.mpr hx.1])
    (fun k hk ↦ hmom k (by omega)),
    posSemidef_truncMomentMatrix_of_measure_Icc hsupp
    (fun x hx ↦ by simp [sub_nonneg.mpr hx.2])
    (fun k hk ↦ hmom k (by omega))⟩

/-- **Odd-degree truncated compact-interval moment characterization**: for $a < b$ and
$d \in \mathbb{N}$, a real sequence $\mu : \mathbb{N} \to \mathbb{R}$ satisfies
`IsIntervalOddMomentPSD a b d μ` if and only if there exists a finite regular Borel measure
$m$ supported on $[a, b]$ matching the moments $\int_{\mathbb{R}} x^k\,dm(x) = \mu_k$ for all
$k \le 2d + 1$. -/
theorem exists_measure_Icc_trunc_odd_moments_iff {a b : ℝ} (hab : a < b) (d : ℕ) (μ : ℕ → ℝ) :
    IsIntervalOddMomentPSD a b d μ ↔
      ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
        ∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k := by
  refine ⟨fun hpsd ↦ ?_, fun ⟨m, hfin, _, hsupp, hmom⟩ ↦
    isIntervalOddMomentPSD_of_measure_Icc hsupp hmom⟩
  obtain ⟨m, hfin, hreg, hsupp, _, hmom, _⟩ :=
    exists_measure_Icc_of_isIntervalOddMomentPSD hab hpsd
  exact ⟨m, hfin, hreg, hsupp, hmom⟩

/-- **Odd-degree truncated $[0, 1]$ moment extension theorem**: if $M_d(\mu; X) \succeq 0$ and
$M_d(\mu; 1 - X) \succeq 0$, then there exists a finite regular Borel measure $m$ supported on
$[0, 1]$ with $m(\mathbb{R}) = \mathrm{ofReal}(\mu_0)$ matching all moments $\mu_k$ for
$k \le 2d + 1$. -/
theorem exists_measure_Icc_zero_one_of_truncMomentMatrix_posSemidef (d : ℕ) (μ : ℕ → ℝ)
    (hX : (truncMomentMatrix d μ X).PosSemidef)
    (h1X : (truncMomentMatrix d μ (1 - X)).PosSemidef) :
    ∃ m : Measure ℝ, IsFiniteMeasure m ∧ m.Regular ∧ m (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      m Set.univ = ENNReal.ofReal (μ 0) ∧
      (∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d + 1, ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂m = μ k) :=
  exists_measure_Icc_of_isIntervalOddMomentPSD (by norm_num : (0 : ℝ) < 1)
    ((isIntervalOddMomentPSD_zero_one_iff d μ).mpr ⟨hX, h1X⟩)

end IntervalOddMomentTheorem

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

section ProbabilityMeasureOddExtension

/-- **Odd-degree truncated compact-interval probability measure extension**: if $a < b$,
$\mu_0 = 1$, and `IsIntervalOddMomentPSD a b d μ`, then there exists a regular Borel
probability measure $m$ supported on $[a, b]$ matching $\mu_k$ for all $k \le 2d + 1$. -/
theorem exists_isProbabilityMeasure_Icc_of_isIntervalOddMomentPSD {a b : ℝ} (hab : a < b)
    (d : ℕ) (μ : ℕ → ℝ) (h0 : μ 0 = 1) (hpsd : IsIntervalOddMomentPSD a b d μ) :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
      (∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d + 1, ∫ x in Set.Icc a b, x ^ k ∂m = μ k) := by
  obtain ⟨m, _, hreg, hsupp, huniv, hmom, hset⟩ :=
    exists_measure_Icc_of_isIntervalOddMomentPSD hab hpsd
  have hprob : IsProbabilityMeasure m := ⟨by simpa [h0] using huniv⟩
  exact ⟨m, hprob, hreg, hsupp, hmom, hset⟩

/-- **Odd-degree truncated compact-interval probability moment characterization**: for $a < b$
and $d \in \mathbb{N}$, a real sequence $\mu : \mathbb{N} \to \mathbb{R}$ satisfies
$\mu_0 = 1$ and `IsIntervalOddMomentPSD a b d μ` if and only if there exists a regular Borel
probability measure $m$ supported on $[a, b]$ matching $\mu_k$ for all $k \le 2d + 1$. -/
theorem exists_isProbabilityMeasure_Icc_trunc_odd_moments_iff {a b : ℝ} (hab : a < b)
    (d : ℕ) (μ : ℕ → ℝ) :
    (μ 0 = 1 ∧ IsIntervalOddMomentPSD a b d μ) ↔
      ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m.Regular ∧ m (Set.Icc a b)ᶜ = 0 ∧
        ∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k := by
  refine ⟨fun ⟨h0, hpsd⟩ ↦ ?_, fun ⟨m, hprob, _, hsupp, hmom⟩ ↦ ?_⟩
  · obtain ⟨m, hprob, hreg, hsupp, hmom, _⟩ :=
      exists_isProbabilityMeasure_Icc_of_isIntervalOddMomentPSD hab d μ h0 hpsd
    exact ⟨m, hprob, hreg, hsupp, hmom⟩
  · refine ⟨?_, isIntervalOddMomentPSD_of_measure_Icc hsupp hmom⟩
    have h0 := hmom 0 (Nat.zero_le _)
    simpa only [pow_zero, integral_const, smul_eq_mul, mul_one, probReal_univ] using h0.symm

/-- **Odd-degree truncated $[0, 1]$ probability measure extension**: if $\mu_0 = 1$,
$M_d(\mu; X) \succeq 0$, and $M_d(\mu; 1 - X) \succeq 0$, then there exists a regular Borel
probability measure $m$ supported on $[0, 1]$ matching $\mu_k$ for all $k \le 2d + 1$. -/
theorem exists_isProbabilityMeasure_Icc_zero_one_of_truncMomentMatrix_posSemidef
    (d : ℕ) (μ : ℕ → ℝ) (h0 : μ 0 = 1)
    (hX : (truncMomentMatrix d μ X).PosSemidef)
    (h1X : (truncMomentMatrix d μ (1 - X)).PosSemidef) :
    ∃ m : Measure ℝ, IsProbabilityMeasure m ∧ m.Regular ∧ m (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      (∀ k ≤ 2 * d + 1, ∫ x : ℝ, x ^ k ∂m = μ k) ∧
      (∀ k ≤ 2 * d + 1, ∫ x in Set.Icc (0 : ℝ) 1, x ^ k ∂m = μ k) :=
  exists_isProbabilityMeasure_Icc_of_isIntervalOddMomentPSD (by norm_num : (0 : ℝ) < 1) d μ h0
    ((isIntervalOddMomentPSD_zero_one_iff d μ).mpr ⟨hX, h1X⟩)

end ProbabilityMeasureOddExtension

end ProbabilityTheory

namespace MeasureTheory

section OddSharpnessAndWitnesses

/-- Positive witness: for every $x \in [a, b]$ and $d \in \mathbb{N}$, the geometric Dirac moment
sequence $k \mapsto x^k$ satisfies `IsIntervalOddMomentPSD a b d`. -/
theorem isIntervalOddMomentPSD_pow {a b x : ℝ} (hx : x ∈ Set.Icc a b) (d : ℕ) :
    IsIntervalOddMomentPSD a b d (fun k ↦ x ^ k) := by
  refine isIntervalOddMomentPSD_of_measure_Icc (m := Measure.dirac x) ?_ fun k _ ↦ ?_
  · rw [Measure.dirac_apply' x measurableSet_Icc.compl]
    simp [hx]
  · exact integral_dirac' (fun t : ℝ ↦ t ^ k) x (continuous_id.pow k).stronglyMeasurable

/-- Concrete real sequence $(1, 2, 0, 0, \dots)$ on $[0, 1]$ at $d = 0$ whose left localizing
matrix $M_0(\mu; X - 0) = (2)$ is positive semidefinite while its right localizing matrix
$M_0(\mu; 1 - X) = (-1)$ is negative. -/
@[expose] def oneTwoZeroSeq : ℕ → ℝ | 0 => 1 | 1 => 2 | _ + 2 => 0

/-- Definitional unfolding of `oneTwoZeroSeq`. -/
lemma oneTwoZeroSeq_def (n : ℕ) :
    oneTwoZeroSeq n = match n with | 0 => 1 | 1 => 2 | _ + 2 => 0 :=
  rfl

/-- The zeroth term of `oneTwoZeroSeq` equals $1$. -/
@[simp, grind =] theorem oneTwoZeroSeq_zero : oneTwoZeroSeq 0 = 1 := rfl

/-- The first term of `oneTwoZeroSeq` equals $2$. -/
@[simp, grind =] theorem oneTwoZeroSeq_one : oneTwoZeroSeq 1 = 2 := rfl

/-- Every term of `oneTwoZeroSeq` at index $n + 2$ vanishes. -/
@[simp, grind =] theorem oneTwoZeroSeq_add_two (n : ℕ) : oneTwoZeroSeq (n + 2) = 0 := rfl

private lemma truncMomentMatrix_zero_X_sub_zero_apply (μ : ℕ → ℝ) (i j : Fin 1) :
    truncMomentMatrix 0 μ (X - C 0) i j = μ 1 := by
  rw [map_zero, sub_zero, truncMomentMatrix_apply, natDegree_X, Fin.val_eq_zero i,
    Fin.val_eq_zero j, Finset.sum_range_succ, Finset.sum_range_one]
  simp

private lemma truncMomentMatrix_zero_one_sub_X_apply (μ : ℕ → ℝ) (i j : Fin 1) :
    truncMomentMatrix 0 μ (C 1 - X) i j = μ 0 - μ 1 := by
  have hdeg : (C (1 : ℝ) - X).natDegree = 1 := by
    rw [sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have h1 : (1 : ℝ[X]).coeff 1 = 0 := coeff_one
  rw [truncMomentMatrix_apply, hdeg, Fin.val_eq_zero i, Fin.val_eq_zero j,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp [h1, sub_eq_add_neg]

/-- The left localizing matrix $M_0(\mu; X - 0) = (2)$ of `oneTwoZeroSeq` is positive
semidefinite. -/
theorem posSemidef_truncMomentMatrix_X_sub_zero_oneTwoZeroSeq :
    (truncMomentMatrix 0 oneTwoZeroSeq (X - C 0)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_truncMomentMatrix 0 oneTwoZeroSeq (X - C 0), fun c ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_zero_X_sub_zero_apply, star_trivial,
    oneTwoZeroSeq_one]
  change 0 ≤ ∑ i : Fin 1, c i * ∑ j : Fin 1, (2 : ℝ) * c j
  simp only [Fin.sum_univ_one]
  nlinarith [sq_nonneg (c 0)]

/-- The right localizing matrix $M_0(\mu; 1 - X) = (-1)$ of `oneTwoZeroSeq` is not positive
semidefinite. -/
theorem not_posSemidef_truncMomentMatrix_one_sub_X_oneTwoZeroSeq :
    ¬ (truncMomentMatrix 0 oneTwoZeroSeq (C 1 - X)).PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_zero_one_sub_X_apply, star_trivial,
    oneTwoZeroSeq_zero, oneTwoZeroSeq_one, one_mul, mul_one] at h0
  change 0 ≤ ∑ _ : Fin 1, ∑ _ : Fin 1, ((1 : ℝ) - 2) at h0
  simp only [Fin.sum_univ_one] at h0
  norm_num at h0

/-- Sharpness witness (necessity of the right localizing matrix $M_d(\mu; b - X) \succeq 0$):
`oneTwoZeroSeq` satisfies $M_0(\mu; X - 0) \succeq 0$ yet fails
`IsIntervalOddMomentPSD 0 1 0`. -/
theorem not_isIntervalOddMomentPSD_oneTwoZeroSeq :
    ¬ IsIntervalOddMomentPSD 0 1 0 oneTwoZeroSeq := fun h ↦
  not_posSemidef_truncMomentMatrix_one_sub_X_oneTwoZeroSeq h.2

/-- Concrete real sequence $(1, -1, 0, 0, \dots)$ on $[0, 1]$ at $d = 0$ whose right localizing
matrix $M_0(\mu; 1 - X) = (2)$ is positive semidefinite while its left localizing matrix
$M_0(\mu; X - 0) = (-1)$ is negative. -/
@[expose] def oneNegOneZeroSeq : ℕ → ℝ | 0 => 1 | 1 => -1 | _ + 2 => 0

/-- Definitional unfolding of `oneNegOneZeroSeq`. -/
lemma oneNegOneZeroSeq_def (n : ℕ) :
    oneNegOneZeroSeq n = match n with | 0 => 1 | 1 => -1 | _ + 2 => 0 :=
  rfl

/-- The zeroth term of `oneNegOneZeroSeq` equals $1$. -/
@[simp, grind =] theorem oneNegOneZeroSeq_zero : oneNegOneZeroSeq 0 = 1 := rfl

/-- The first term of `oneNegOneZeroSeq` equals $-1$. -/
@[simp, grind =] theorem oneNegOneZeroSeq_one : oneNegOneZeroSeq 1 = -1 := rfl

/-- Every term of `oneNegOneZeroSeq` at index $n + 2$ vanishes. -/
@[simp, grind =] theorem oneNegOneZeroSeq_add_two (n : ℕ) : oneNegOneZeroSeq (n + 2) = 0 := rfl

/-- The right localizing matrix $M_0(\mu; 1 - X) = (2)$ of `oneNegOneZeroSeq` is positive
semidefinite. -/
theorem posSemidef_truncMomentMatrix_one_sub_X_oneNegOneZeroSeq :
    (truncMomentMatrix 0 oneNegOneZeroSeq (C 1 - X)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_truncMomentMatrix 0 oneNegOneZeroSeq (C 1 - X), fun c ↦ ?_⟩
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_zero_one_sub_X_apply, star_trivial,
    oneNegOneZeroSeq_zero, oneNegOneZeroSeq_one]
  change 0 ≤ ∑ i : Fin 1, c i * ∑ j : Fin 1, ((1 : ℝ) - -1) * c j
  simp only [Fin.sum_univ_one]
  nlinarith [sq_nonneg (c 0)]

/-- The left localizing matrix $M_0(\mu; X - 0) = (-1)$ of `oneNegOneZeroSeq` is not positive
semidefinite. -/
theorem not_posSemidef_truncMomentMatrix_X_sub_zero_oneNegOneZeroSeq :
    ¬ (truncMomentMatrix 0 oneNegOneZeroSeq (X - C 0)).PosSemidef := by
  intro h
  have h0 := h.dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
  simp only [dotProduct, Matrix.mulVec, truncMomentMatrix_zero_X_sub_zero_apply, star_trivial,
    oneNegOneZeroSeq_one, one_mul, mul_one] at h0
  change 0 ≤ ∑ _ : Fin 1, ∑ _ : Fin 1, (-1 : ℝ) at h0
  simp only [Fin.sum_univ_one] at h0
  norm_num at h0

/-- Sharpness witness (necessity of the left localizing matrix $M_d(\mu; X - a) \succeq 0$):
`oneNegOneZeroSeq` satisfies $M_0(\mu; 1 - X) \succeq 0$ yet fails
`IsIntervalOddMomentPSD 0 1 0`. -/
theorem not_isIntervalOddMomentPSD_oneNegOneZeroSeq :
    ¬ IsIntervalOddMomentPSD 0 1 0 oneNegOneZeroSeq := fun h ↦
  not_posSemidef_truncMomentMatrix_X_sub_zero_oneNegOneZeroSeq h.1

end OddSharpnessAndWitnesses

end MeasureTheory

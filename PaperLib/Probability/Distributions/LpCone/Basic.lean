module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.GeneralizedNormal.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.MeasureTheory.Integral.HomogeneousMoments
import TauCeti.Probability.Distributions.GeneralizedNormal.Gamma
import TauCeti.Probability.Distributions.GeneralizedNormal.Relations

/-!
# $\ell_p^n$ Quasinorms, Unit Balls, Radial Projection, and $p$-Generalized Gaussian Laws

This module develops foundational geometry and probability on finite-dimensional $\ell_p^n$ spaces
for $p \in (0, \infty]$, together with the univariate $p$-generalized Gaussian family $\gamma_p$
(interpolating between exponential-power laws for $0 < p < \infty$ and $\mathrm{Unif}([-1, 1])$
at $p = \infty$):

1. **$\ell_p^n$ quasinorm, ball, sphere, volume, and radial projection** (`MeasureTheory`):
   `lpQuasinorm`, `lpUnitBall`, `lpUnitSphere`, `lpBallVolume`, `invExp`, `rpowInvSelf`,
   exact closed-form volume `lpBallVolume_eq` for all $p \in (0, \infty]$ and $n \in \mathbb{N}$
   (bridging $p < \infty$ to `MeasureTheory.volume_real_unitLpBall` via
   `PiLp.volume_preserving_ofLp` and $p = \infty$ to `volume_pi_pi`), and `lpRadialProj`.
2. **$p$-generalized Gaussian distribution $\gamma_p$ and moments** (`ProbabilityTheory`):
   `pGaussianMeasure`, `pGaussianPDFReal`, `pGaussianMoment`, `pGaussianCov`, `pGaussianVar`,
   reflection symmetry (`pGaussianMeasure_neg`), density representation
   (`pGaussianMeasure_eq_withDensity`), absolute power integrability and exact moments, Gamma and
   uniform pushforward laws for $|X|^p$ and $|X|$, and concrete witnesses at $p = 2$.

## Main declarations

- `MeasureTheory.invExp`, `MeasureTheory.rpowInvSelf`: reciprocal exponent $1/p$ and scale
  $p^{1/p}$ on $\mathbb{R}_{\ge 0}^\infty$ (extended to $0$ and $1$ at $p = \infty$).
- `MeasureTheory.lpQuasinorm`, `MeasureTheory.lpUnitBall`, `MeasureTheory.lpUnitSphere`,
  `MeasureTheory.lpBallVolume`, `MeasureTheory.lpBallVolume_eq`: $\ell_p^n$ quasinorm, unit ball
  and sphere on `Fin n → ℝ`, compactness, positivity/finiteness, scaling, and closed-form Gamma
  volume.
- `MeasureTheory.lpRadialProj`, `MeasureTheory.lpRadialProj_mem_lpUnitSphere`,
  `MeasureTheory.lpRadialProj_smul_pos`: radial projection onto `lpUnitSphere p n`.
- `ProbabilityTheory.pGaussianMeasure`, `ProbabilityTheory.pGaussianPDFReal`,
  `ProbabilityTheory.pGaussianMeasure_eq_withDensity`: the $p$-generalized Gaussian law
  $\gamma_p$ and its Lebesgue density.
- `ProbabilityTheory.pGaussianMoment`, `ProbabilityTheory.pGaussianCov`,
  `ProbabilityTheory.pGaussianVar`, `ProbabilityTheory.integral_abs_rpow_pGaussianMeasure`,
  `ProbabilityTheory.hasLaw_abs_rpow_pGaussianMeasure_gamma`,
  `ProbabilityTheory.hasLaw_abs_pGaussianMeasure_top_uniform`: absolute moments, covariances,
  variances, and Gamma/uniform radial representations.
-/

@[expose] public section

open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

open Real Set Finset

/-! ### Extended exponents $1/p$ and $p^{1/p}$ -/

section Exponents

/-- The reciprocal exponent $1/p$ for $p \in [0, \infty]$, taking value $0$ at $p = \infty$ (and
at $p = 0$ by real totalization). -/
noncomputable def invExp (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 0 else p.toReal⁻¹

lemma invExp_def (p : ℝ≥0∞) : invExp p = if p = ⊤ then 0 else p.toReal⁻¹ := rfl

@[simp, grind =] lemma invExp_top : invExp ⊤ = 0 := by simp [invExp]

@[simp, grind =] lemma invExp_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) : invExp p = p.toReal⁻¹ := by
  simp [invExp, hp]

lemma invExp_nonneg (p : ℝ≥0∞) : 0 ≤ invExp p := by
  by_cases hp : p = ⊤ <;> simp [hp, ENNReal.toReal_nonneg]

lemma invExp_pos {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ⊤) : 0 < invExp p := by
  simp [hp, ENNReal.toReal_pos hp0.ne' hp]

/-- The scale factor $p^{1/p}$ for $p \in [0, \infty]$, taking value $1$ at $p = \infty$ (and at
$p = 0$). -/
noncomputable def rpowInvSelf (p : ℝ≥0∞) : ℝ :=
  if p = ⊤ then 1 else p.toReal ^ p.toReal⁻¹

lemma rpowInvSelf_def (p : ℝ≥0∞) :
    rpowInvSelf p = if p = ⊤ then 1 else p.toReal ^ p.toReal⁻¹ := rfl

@[simp, grind =] lemma rpowInvSelf_top : rpowInvSelf ⊤ = 1 := by simp [rpowInvSelf]

@[simp, grind =] lemma rpowInvSelf_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    rpowInvSelf p = p.toReal ^ p.toReal⁻¹ := by simp [rpowInvSelf, hp]

lemma rpowInvSelf_pos (p : ℝ≥0∞) : 0 < rpowInvSelf p := by
  by_cases hp : p = ⊤
  · simp [hp]
  · simp only [rpowInvSelf_of_ne_top hp]
    by_cases hp0 : p = 0
    · simp [hp0]
    · exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hp0 hp) _

end Exponents

/-! ### $\ell_p^n$ quasinorm -/

section LpQuasinorm

/-- The $\ell_p^n$ quasinorm $\|x\|_p$ on `Fin n → ℝ` for $p \in [0, \infty]$: at $p = \infty$
this is $\max_i |x_i|$, and for $p < \infty$ it is $(\sum_i |x_i|^p)^{1/p}$. (At $p = 0$, real
exponentiation totalizes to $1$.) -/
noncomputable def lpQuasinorm (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  if p = ⊤ then ((Finset.univ.sup fun i : Fin n ↦ ‖x i‖₊ : ℝ≥0) : ℝ)
  else (∑ i : Fin n, |x i| ^ p.toReal) ^ p.toReal⁻¹

lemma lpQuasinorm_def (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm p x = if p = ⊤ then ((Finset.univ.sup fun i : Fin n ↦ ‖x i‖₊ : ℝ≥0) : ℝ)
      else (∑ i : Fin n, |x i| ^ p.toReal) ^ p.toReal⁻¹ := rfl

@[simp, grind =] lemma lpQuasinorm_top {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm ⊤ x = ((Finset.univ.sup fun i : Fin n ↦ ‖x i‖₊ : ℝ≥0) : ℝ) := by simp [lpQuasinorm]

@[simp, grind =] lemma lpQuasinorm_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm p x = (∑ i : Fin n, |x i| ^ p.toReal) ^ p.toReal⁻¹ := by simp [lpQuasinorm, hp]

/-- At $p = \infty$, `lpQuasinorm ⊤ x` coincides with the standard sup norm on `Fin n → ℝ`. -/
lemma lpQuasinorm_top_eq_norm {n : ℕ} (x : Fin n → ℝ) : lpQuasinorm ⊤ x = ‖x‖ := by
  rw [lpQuasinorm_top, ← Pi.norm_def]

lemma lpQuasinorm_nonneg (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) : 0 ≤ lpQuasinorm p x := by
  by_cases hp : p = ⊤
  · subst hp; simp
  · rw [lpQuasinorm_of_ne_top hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

@[simp] lemma lpQuasinorm_zero {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} :
    lpQuasinorm p (0 : Fin n → ℝ) = 0 := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [lpQuasinorm_of_ne_top hp_top]
    simp [Real.zero_rpow hpr.ne', Real.zero_rpow (inv_ne_zero hpr.ne')]

lemma lpQuasinorm_smul {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    lpQuasinorm p (c • x) = |c| * lpQuasinorm p x := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp only [lpQuasinorm_top_eq_norm, norm_smul, Real.norm_eq_abs]
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [lpQuasinorm_of_ne_top hp_top, lpQuasinorm_of_ne_top hp_top]
    have hsum : (∑ i : Fin n, |(c • x) i| ^ p.toReal) =
        |c| ^ p.toReal * ∑ i : Fin n, |x i| ^ p.toReal := by
      simp_rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _),
        ← Finset.mul_sum]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      Real.rpow_rpow_inv (abs_nonneg c) hpr.ne']

lemma lpQuasinorm_neg (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm p (-x) = lpQuasinorm p x := by
  by_cases hp : p = ⊤ <;> simp [hp]

lemma lpQuasinorm_eq_zero_iff {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} {x : Fin n → ℝ} :
    lpQuasinorm p x = 0 ↔ x = 0 := by
  by_cases hp_top : p = ⊤
  · subst hp_top; rw [lpQuasinorm_top_eq_norm, norm_eq_zero]
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hinv : p.toReal⁻¹ ≠ 0 := inv_ne_zero hpr.ne'
    have hnonneg : 0 ≤ ∑ i : Fin n, |x i| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [lpQuasinorm_of_ne_top hp_top, Real.rpow_eq_zero hnonneg hinv,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    simp [Real.rpow_eq_zero (abs_nonneg _) hpr.ne', funext_iff]

lemma lpQuasinorm_pos_iff {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} {x : Fin n → ℝ} :
    0 < lpQuasinorm p x ↔ x ≠ 0 := by
  rw [← not_iff_not, not_lt, not_not, ← lpQuasinorm_eq_zero_iff hp]
  exact ⟨fun h ↦ le_antisymm h (lpQuasinorm_nonneg p x), le_of_eq⟩

lemma lpQuasinorm_abs (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm p (fun i ↦ |x i|) = lpQuasinorm p x := by
  by_cases hp : p = ⊤ <;> simp [hp]

lemma abs_apply_le_lpQuasinorm {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ lpQuasinorm p x := by
  by_cases hp_top : p = ⊤
  · subst hp_top; rw [lpQuasinorm_top_eq_norm, ← Real.norm_eq_abs]; exact norm_le_pi_norm x i
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [lpQuasinorm_of_ne_top hp_top]
    have hle : |x i| ^ p.toReal ≤ ∑ j : Fin n, |x j| ^ p.toReal :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    calc |x i| = (|x i| ^ p.toReal) ^ p.toReal⁻¹ := (Real.rpow_rpow_inv (abs_nonneg _) hpr.ne').symm
      _ ≤ (∑ j : Fin n, |x j| ^ p.toReal) ^ p.toReal⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hle (inv_pos.mpr hpr).le

/-- Power-rescaling identity for the $\ell_p^n$ quasinorm: for $p > 0$ and $\alpha > 0$,
$\|(|x_i|^\alpha)_i\|_p = \|x\|_{p \alpha}^\alpha$. -/
lemma lpQuasinorm_rpow_abs {p : ℝ≥0∞} (hp : 0 < p) {α : ℝ} (hα : 0 < α) {n : ℕ}
    (x : Fin n → ℝ) :
    lpQuasinorm p (fun i ↦ |x i| ^ α) = (lpQuasinorm (p * ENNReal.ofReal α) x) ^ α := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    have hmul : (⊤ : ℝ≥0∞) * ENNReal.ofReal α = ⊤ :=
      ENNReal.top_mul (ENNReal.ofReal_pos.mpr hα).ne'
    rw [hmul, lpQuasinorm_top_eq_norm, lpQuasinorm_top_eq_norm]
    set y : Fin n → ℝ := fun i ↦ |x i| ^ α
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      intro i
      rw [show ‖y i‖ = |x i| ^ α from by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]]
      exact Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
        hα.le
    · refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg (norm_nonneg x) _) (norm_nonneg y)
        (inv_pos.mpr hα)).mp ?_
      rw [Real.rpow_rpow_inv (norm_nonneg x) hα.ne',
        pi_norm_le_iff_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      intro i; rw [Real.norm_eq_abs]
      have hyi : |x i| ^ α ≤ ‖y‖ := by
        simpa [y, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using
          norm_le_pi_norm y i
      calc |x i| = (|x i| ^ α) ^ α⁻¹ := (Real.rpow_rpow_inv (abs_nonneg _) hα.ne').symm
        _ ≤ ‖y‖ ^ α⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hyi (inv_pos.mpr hα).le
  · have hmul_ne : p * ENNReal.ofReal α ≠ ⊤ := ENNReal.mul_ne_top hp_top ENNReal.ofReal_ne_top
    rw [lpQuasinorm_of_ne_top hp_top, lpQuasinorm_of_ne_top hmul_ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hα.le]
    have hsum : (∑ i : Fin n, abs (|x i| ^ α) ^ p.toReal) =
        ∑ i : Fin n, |x i| ^ (p.toReal * α) := Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
        mul_comm α p.toReal]
    rw [hsum, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    congr 1; field_simp [hα.ne']

/-- For $p > 0$, `lpQuasinorm p` is continuous on `Fin n → ℝ`. -/
@[fun_prop] theorem continuous_lpQuasinorm {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} :
    Continuous (lpQuasinorm p : (Fin n → ℝ) → ℝ) := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [show (lpQuasinorm ⊤ : (Fin n → ℝ) → ℝ) = fun x ↦ ‖x‖ from funext lpQuasinorm_top_eq_norm]
    exact continuous_norm
  · have hpr : 0 ≤ p.toReal := ENNReal.toReal_nonneg
    have hinv : 0 ≤ p.toReal⁻¹ := inv_nonneg.mpr hpr
    rw [show (lpQuasinorm p : (Fin n → ℝ) → ℝ) =
      fun x ↦ (∑ i : Fin n, |x i| ^ p.toReal) ^ p.toReal⁻¹ from
      funext (lpQuasinorm_of_ne_top hp_top)]
    fun_prop (disch := intro _; exact Or.inr (by assumption))

/-- For all $p \in [0, \infty]$, `lpQuasinorm p` is Borel measurable on `Fin n → ℝ`. -/
@[fun_prop] theorem measurable_lpQuasinorm (p : ℝ≥0∞) {n : ℕ} :
    Measurable (lpQuasinorm p : (Fin n → ℝ) → ℝ) := by
  by_cases hp : 0 < p
  · exact (continuous_lpQuasinorm hp).measurable
  · have hp0 : p = 0 := by simpa [pos_iff_ne_zero] using hp
    subst hp0
    rw [show (lpQuasinorm 0 : (Fin n → ℝ) → ℝ) =
      fun x ↦ (∑ i : Fin n, |x i| ^ (0 : ℝ≥0∞).toReal) ^ (0 : ℝ≥0∞).toReal⁻¹ from
      funext (lpQuasinorm_of_ne_top ENNReal.zero_ne_top)]
    fun_prop

end LpQuasinorm

/-! ### Unit $\ell_p^n$ ball, sphere, and closed-form volume -/

section LpBallAndVolume

/-- The closed unit $\ell_p^n$ ball $\{x \in \mathbb{R}^n : \|x\|_p \le 1\}$. -/
noncomputable def lpUnitBall (p : ℝ≥0∞) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | lpQuasinorm p x ≤ 1}

lemma lpUnitBall_def (p : ℝ≥0∞) (n : ℕ) :
    lpUnitBall p n = {x : Fin n → ℝ | lpQuasinorm p x ≤ 1} := rfl

@[simp, grind =] lemma mem_lpUnitBall_iff {p : ℝ≥0∞} {n : ℕ} {x : Fin n → ℝ} :
    x ∈ lpUnitBall p n ↔ lpQuasinorm p x ≤ 1 := Iff.rfl

/-- The unit $\ell_p^n$ sphere $\{x \in \mathbb{R}^n : \|x\|_p = 1\}$. -/
noncomputable def lpUnitSphere (p : ℝ≥0∞) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | lpQuasinorm p x = 1}

lemma lpUnitSphere_def (p : ℝ≥0∞) (n : ℕ) :
    lpUnitSphere p n = {x : Fin n → ℝ | lpQuasinorm p x = 1} := rfl

@[simp, grind =] lemma mem_lpUnitSphere_iff {p : ℝ≥0∞} {n : ℕ} {x : Fin n → ℝ} :
    x ∈ lpUnitSphere p n ↔ lpQuasinorm p x = 1 := Iff.rfl

/-- The Lebesgue volume of the unit $\ell_p^n$ ball `lpUnitBall p n`. -/
noncomputable def lpBallVolume (p : ℝ≥0∞) (n : ℕ) : ℝ :=
  volume.real (lpUnitBall p n)

lemma lpBallVolume_def (p : ℝ≥0∞) (n : ℕ) : lpBallVolume p n = volume.real (lpUnitBall p n) := rfl

lemma lpUnitSphere_subset_lpUnitBall (p : ℝ≥0∞) (n : ℕ) :
    lpUnitSphere p n ⊆ lpUnitBall p n := fun _ hx ↦ hx.le

lemma zero_mem_lpUnitBall {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) :
    (0 : Fin n → ℝ) ∈ lpUnitBall p n := by simp [mem_lpUnitBall_iff, lpQuasinorm_zero hp]

lemma measurableSet_lpUnitBall (p : ℝ≥0∞) (n : ℕ) : MeasurableSet (lpUnitBall p n) :=
  (measurable_lpQuasinorm p) measurableSet_Iic

lemma measurableSet_lpUnitSphere (p : ℝ≥0∞) (n : ℕ) : MeasurableSet (lpUnitSphere p n) :=
  (measurable_lpQuasinorm p) (measurableSet_singleton 1)

lemma isClosed_lpUnitBall {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) : IsClosed (lpUnitBall p n) :=
  isClosed_le (continuous_lpQuasinorm hp) continuous_const

lemma isClosed_lpUnitSphere {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) : IsClosed (lpUnitSphere p n) :=
  isClosed_eq (continuous_lpQuasinorm hp) continuous_const

/-- For $p > 0$, `lpUnitBall p n` is compact in `Fin n → ℝ`. -/
theorem isCompact_lpUnitBall {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) : IsCompact (lpUnitBall p n) := by
  refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
    (isClosed_lpUnitBall hp n) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; rw [Real.norm_eq_abs]; exact (abs_apply_le_lpQuasinorm hp x i).trans hx

/-- For $p > 0$, `lpUnitBall p n` has strictly positive Lebesgue measure. -/
theorem volume_lpUnitBall_pos {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) :
    0 < volume (lpUnitBall p n) := by
  have hopen : IsOpen {x : Fin n → ℝ | lpQuasinorm p x < 1} :=
    (continuous_lpQuasinorm hp).isOpen_preimage _ isOpen_Iio
  have h0 : (0 : Fin n → ℝ) ∈ {x : Fin n → ℝ | lpQuasinorm p x < 1} := by
    simp [Set.mem_ofPred_eq, lpQuasinorm_zero hp]
  exact (hopen.measure_pos volume ⟨0, h0⟩).trans_le
    (measure_mono fun _ hx ↦ mem_lpUnitBall_iff.mpr hx.le)

/-- For $p > 0$, `lpUnitBall p n` has finite Lebesgue measure. -/
theorem volume_lpUnitBall_lt_top {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) :
    volume (lpUnitBall p n) < ⊤ := (isCompact_lpUnitBall hp n).measure_lt_top

/-- For $p > 0$, the real Lebesgue volume `lpBallVolume p n` is strictly positive. -/
theorem lpBallVolume_pos {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) : 0 < lpBallVolume p n :=
  ENNReal.toReal_pos (volume_lpUnitBall_pos hp n).ne' (volume_lpUnitBall_lt_top hp n).ne

/-- Scaling formula for the Lebesgue volume of the dilated unit $\ell_p^n$ ball: for $r \ge 0$,
$\lambda(r \cdot B_p^n) = r^n \lambda(B_p^n)$. -/
theorem volume_real_smul_lpUnitBall (p : ℝ≥0∞) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • lpUnitBall p n) = r ^ n * lpBallVolume p n := by
  rw [lpBallVolume_def, Measure.real, Measure.real,
    Measure.addHaar_smul_of_nonneg volume hr, Module.finrank_fin_fun,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr n)]

/-- At $p = \infty$, `lpUnitBall ⊤ n` is the cube $[-1, 1]^n$. -/
lemma lpUnitBall_top_eq_pi_Icc (n : ℕ) :
    lpUnitBall ⊤ n = Set.univ.pi (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [mem_lpUnitBall_iff, lpQuasinorm_top_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one,
    Real.norm_eq_abs, abs_le, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]

/-- The volume of the $\ell_\infty^n$ unit cube $[-1, 1]^n$ is $2^n$. -/
@[simp] theorem lpBallVolume_top (n : ℕ) : lpBallVolume ⊤ n = 2 ^ n := by
  rw [lpBallVolume_def, lpUnitBall_top_eq_pi_Icc, Measure.real, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal]; norm_num

/-- Closed-form Lebesgue volume of the unit $\ell_p^n$ ball for all $p \in (0, \infty]$ and
$n \in \mathbb{N}$:
$$\lambda(B_p^n) = \frac{(2\,\Gamma(1/p + 1))^n}{\Gamma(n/p + 1)}.$$ -/
theorem lpBallVolume_eq {p : ℝ≥0∞} (hp : 0 < p) (n : ℕ) :
    lpBallVolume p n =
      (2 * Real.Gamma (invExp p + 1)) ^ n / Real.Gamma ((n : ℝ) * invExp p + 1) := by
  by_cases hp_top : p = ⊤
  · subst hp_top; simp [lpBallVolume_top]
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    have hpre : (@WithLp.ofLp 2 (Fin n → ℝ)) ⁻¹' lpUnitBall p n = unitLpBall n p.toReal := by
      ext x
      simp only [Set.mem_preimage, mem_lpUnitBall_iff, lpQuasinorm_of_ne_top hp_top,
        mem_unitLpBall_iff]
      have hsum_nn : 0 ≤ ∑ i : Fin n, |x i| ^ p.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      constructor <;> intro h
      · simpa only [Real.rpow_inv_rpow hsum_nn hpr.ne', Real.one_rpow] using
          Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) h hpr.le
      · simpa only [Real.one_rpow] using
          Real.rpow_le_rpow hsum_nn h (inv_pos.mpr hpr).le
    have hvol : lpBallVolume p n = volume.real (unitLpBall n p.toReal) := by
      rw [lpBallVolume_def, Measure.real, Measure.real,
        ← (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
          (measurableSet_lpUnitBall p n).nullMeasurableSet, hpre]
    rw [hvol, volume_real_unitLpBall n hpr, invExp_of_ne_top hp_top]
    have hpinv : p.toReal⁻¹ ≠ 0 := (inv_pos.mpr hpr).ne'
    have hΓ_pos : 0 < Real.Gamma (1 + (n : ℝ) / p.toReal) := Real.Gamma_pos_of_pos (by positivity)
    rw [Real.Gamma_add_one hpinv, show (n : ℝ) * p.toReal⁻¹ + 1 = 1 + (n : ℝ) / p.toReal by ring,
      mul_pow, mul_pow, inv_pow, one_div]
    have hp_ne : p.toReal ≠ 0 := hpr.ne'
    field_simp

end LpBallAndVolume

/-! ### Radial projection onto the $\ell_p^n$ unit sphere -/

section RadialProjection

/-- Radial projection onto the $\ell_p^n$ unit sphere: $x \mapsto \|x\|_p^{-1} x$ (totalized to
$0$ at $x = 0$ for $p > 0$). -/
noncomputable def lpRadialProj (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (lpQuasinorm p x)⁻¹ • x

lemma lpRadialProj_def (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) :
    lpRadialProj p x = (lpQuasinorm p x)⁻¹ • x := rfl

@[simp, grind =] lemma lpRadialProj_apply (p : ℝ≥0∞) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    lpRadialProj p x i = (lpQuasinorm p x)⁻¹ * x i := rfl

@[simp] lemma lpRadialProj_zero (p : ℝ≥0∞) {n : ℕ} :
    lpRadialProj p (0 : Fin n → ℝ) = 0 := by simp [lpRadialProj]

/-- Borel measurability of the $\ell_p^n$ radial projection on `Fin n → ℝ`. -/
@[fun_prop] theorem measurable_lpRadialProj (p : ℝ≥0∞) {n : ℕ} :
    Measurable (lpRadialProj p : (Fin n → ℝ) → Fin n → ℝ) :=
  ((measurable_lpQuasinorm p).inv).smul measurable_id

/-- Continuity of the $\ell_p^n$ radial projection away from the origin for $p > 0$. -/
theorem continuousOn_lpRadialProj {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} :
    ContinuousOn (lpRadialProj p : (Fin n → ℝ) → Fin n → ℝ) {0}ᶜ :=
  ((continuous_lpQuasinorm hp).continuousOn.inv₀ fun _ hx ↦
    (lpQuasinorm_eq_zero_iff hp).not.mpr hx).smul continuousOn_id

/-- For $p > 0$ and $x \neq 0$, `lpRadialProj p x` has unit $\ell_p^n$ quasinorm. -/
theorem lpQuasinorm_lpRadialProj {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    lpQuasinorm p (lpRadialProj p x) = 1 := by
  have hpos : 0 < lpQuasinorm p x := (lpQuasinorm_pos_iff hp).mpr hx
  rw [lpRadialProj_def, lpQuasinorm_smul hp, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- For $p > 0$ and $x \neq 0$, `lpRadialProj p x` lies on `lpUnitSphere p n`. -/
theorem lpRadialProj_mem_lpUnitSphere {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} {x : Fin n → ℝ}
    (hx : x ≠ 0) : lpRadialProj p x ∈ lpUnitSphere p n := lpQuasinorm_lpRadialProj hp hx

/-- Positive scale invariance of the $\ell_p^n$ radial projection for $p > 0$. -/
theorem lpRadialProj_smul_pos {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin n → ℝ) : lpRadialProj p (r • x) = lpRadialProj p x := by
  rw [lpRadialProj_def, lpRadialProj_def, lpQuasinorm_smul hp, abs_of_pos hr, mul_inv, smul_smul]
  congr 1; field_simp [hr.ne']

/-- Polar reconstruction $x = \|x\|_p \cdot (x / \|x\|_p)$ for all $x \in \mathbb{R}^n$ when
$p > 0$. -/
lemma lpQuasinorm_smul_lpRadialProj {p : ℝ≥0∞} (hp : 0 < p) {n : ℕ} (x : Fin n → ℝ) :
    lpQuasinorm p x • lpRadialProj p x = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hpos : 0 < lpQuasinorm p x := (lpQuasinorm_pos_iff hp).mpr hx
    rw [lpRadialProj_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end RadialProjection

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory Real Set

/-! ### The $p$-generalized Gaussian distribution $\gamma_p$ -/

section PGaussianMeasure

/-- The $p$-generalized Gaussian distribution $\gamma_p$ on $\mathbb{R}$ for $p \in [0, \infty]$:
the uniform distribution on $[-1, 1]$ when $p = \infty$, and the centered generalized normal law
with scale $p^{1/p}$ and shape $p$ when $p < \infty$ (totalized to $0$ at $p = 0$). -/
noncomputable def pGaussianMeasure (p : ℝ≥0∞) : Measure ℝ :=
  if p = ⊤ then TauCeti.Probability.uniformMeasure (-1) 1
  else TauCeti.Probability.generalizedNormalMeasure 0 (p.toReal ^ p.toReal⁻¹) p.toReal

lemma pGaussianMeasure_def (p : ℝ≥0∞) :
    pGaussianMeasure p =
      if p = ⊤ then TauCeti.Probability.uniformMeasure (-1) 1
      else TauCeti.Probability.generalizedNormalMeasure 0 (p.toReal ^ p.toReal⁻¹) p.toReal := rfl

@[simp, grind =] lemma pGaussianMeasure_top :
    pGaussianMeasure ⊤ = TauCeti.Probability.uniformMeasure (-1) 1 := by simp [pGaussianMeasure]

@[simp, grind =] lemma pGaussianMeasure_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    pGaussianMeasure p =
      TauCeti.Probability.generalizedNormalMeasure 0 (p.toReal ^ p.toReal⁻¹) p.toReal := by
  simp [pGaussianMeasure, hp]

lemma pGaussianMeasure_zero : pGaussianMeasure 0 = 0 := by
  simp [pGaussianMeasure_of_ne_top]

/-- Every totalized $p$-generalized Gaussian measure is a finite measure. -/
instance isFiniteMeasure_pGaussianMeasure (p : ℝ≥0∞) : IsFiniteMeasure (pGaussianMeasure p) := by
  by_cases hp : p = ⊤
  · subst hp; rw [pGaussianMeasure_top]; infer_instance
  · rw [pGaussianMeasure_of_ne_top hp]; infer_instance

lemma isProbabilityMeasure_pGaussianMeasure {p : ℝ≥0∞} (hp : 0 < p) :
    IsProbabilityMeasure (pGaussianMeasure p) := by
  by_cases hp_top : p = ⊤
  · subst hp_top; rw [pGaussianMeasure_top]
    exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [pGaussianMeasure_of_ne_top hp_top]
    exact TauCeti.Probability.isProbabilityMeasure_generalizedNormalMeasure
      (Real.rpow_pos_of_pos hpr _) hpr 0

@[simp] lemma isProbabilityMeasure_pGaussianMeasure_iff {p : ℝ≥0∞} :
    IsProbabilityMeasure (pGaussianMeasure p) ↔ 0 < p := by
  refine ⟨fun h ↦ ?_, isProbabilityMeasure_pGaussianMeasure⟩
  by_contra hp0
  have hp_eq : p = 0 := by simpa [pos_iff_ne_zero] using hp0
  subst hp_eq; rw [pGaussianMeasure_zero] at h; exact not_isProbabilityMeasure_zero h

/-- Every $p$-generalized Gaussian measure assigns zero mass to singletons. -/
instance nullSingletonClass_pGaussianMeasure (p : ℝ≥0∞) :
    NullSingletonClass (pGaussianMeasure p) := by
  by_cases hp : p = ⊤
  · subst hp
    rw [pGaussianMeasure_top, TauCeti.Probability.uniformMeasure_eq_smul]
    refine ⟨fun x ↦ ?_⟩
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]
  · rw [pGaussianMeasure_of_ne_top hp]
    infer_instance

/-- Symmetry of the $p$-generalized Gaussian distribution under reflection $x \mapsto -x$. -/
theorem pGaussianMeasure_neg (p : ℝ≥0∞) :
    (pGaussianMeasure p).map (fun x : ℝ ↦ -x) = pGaussianMeasure p := by
  by_cases hp : p = ⊤
  · subst hp
    rw [pGaussianMeasure_top, TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.map_smul _ measurable_neg.aemeasurable]
    congr 1
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (-1 : ℝ) 1 = Set.Ico (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hlhs : (volume.restrict (Set.Ioc (-1 : ℝ) 1)).map (fun x : ℝ ↦ -x) =
        (volume.restrict (Set.Ico (-1 : ℝ) 1)).map (fun x : ℝ ↦ -x) := by
      rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    rw [hlhs, ← hpre, ← Measure.restrict_map measurable_neg measurableSet_Ioc,
      Measure.map_neg_eq_self]
  · rw [pGaussianMeasure_of_ne_top hp]
    simpa only [mul_zero, zero_sub] using
      TauCeti.Probability.generalizedNormalMeasure_map_two_mul_sub
        0 (p.toReal ^ p.toReal⁻¹) p.toReal

/-- The real-valued Lebesgue density of the $p$-generalized Gaussian distribution $\gamma_p$:
equal to $\frac{1}{2} \mathbf{1}_{[-1, 1]}(x)$ at $p = \infty$ and
$(2 p^{1/p} \Gamma(1/p + 1))^{-1} \exp(-|x|^p / p)$ for $0 < p < \infty$ (vanishing at
$p = 0$). -/
noncomputable def pGaussianPDFReal (p : ℝ≥0∞) (x : ℝ) : ℝ :=
  if p = ⊤ then if |x| ≤ 1 then (2 : ℝ)⁻¹ else 0
  else TauCeti.Probability.generalizedNormalPDFReal 0 (p.toReal ^ p.toReal⁻¹) p.toReal x

lemma pGaussianPDFReal_def (p : ℝ≥0∞) (x : ℝ) :
    pGaussianPDFReal p x = if p = ⊤ then if |x| ≤ 1 then (2 : ℝ)⁻¹ else 0
      else TauCeti.Probability.generalizedNormalPDFReal 0 (p.toReal ^ p.toReal⁻¹) p.toReal x := rfl

@[simp, grind =] lemma pGaussianPDFReal_top (x : ℝ) :
    pGaussianPDFReal ⊤ x = if |x| ≤ 1 then (2 : ℝ)⁻¹ else 0 := by simp [pGaussianPDFReal]

@[simp, grind =] lemma pGaussianPDFReal_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) (x : ℝ) :
    pGaussianPDFReal p x =
      TauCeti.Probability.generalizedNormalPDFReal 0 (p.toReal ^ p.toReal⁻¹) p.toReal x := by
  simp [pGaussianPDFReal, hp]

lemma pGaussianPDFReal_of_pos_of_ne_top {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ⊤) (x : ℝ) :
    pGaussianPDFReal p x =
      (2 * rpowInvSelf p * Real.Gamma (invExp p + 1))⁻¹ *
        Real.exp (-|x| ^ p.toReal / p.toReal) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hs : 0 < p.toReal ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hpr _
  rw [pGaussianPDFReal_of_ne_top hp,
    TauCeti.Probability.generalizedNormalPDFReal_of_pos hs hpr 0 x,
    rpowInvSelf_of_ne_top hp, invExp_of_ne_top hp,
    Real.Gamma_add_one (inv_pos.mpr hpr).ne']
  have habs : |(x - 0) / p.toReal ^ p.toReal⁻¹| ^ p.toReal = |x| ^ p.toReal / p.toReal := by
    rw [sub_zero, abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg x) hs.le,
      Real.rpow_inv_rpow hpr.le hpr.ne']
  rw [habs]
  have hΓ : Real.Gamma p.toReal⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos (inv_pos.mpr hpr)).ne'
  field_simp

lemma pGaussianPDFReal_nonneg (p : ℝ≥0∞) (x : ℝ) : 0 ≤ pGaussianPDFReal p x := by
  by_cases hp : p = ⊤
  · subst hp; rw [pGaussianPDFReal_top]; split_ifs <;> positivity
  · rw [pGaussianPDFReal_of_ne_top hp]
    exact TauCeti.Probability.generalizedNormalPDFReal_nonneg _ _ _ _

lemma pGaussianPDFReal_neg (p : ℝ≥0∞) (x : ℝ) :
    pGaussianPDFReal p (-x) = pGaussianPDFReal p x := by
  by_cases hp : p = ⊤
  · subst hp; simp
  · rw [pGaussianPDFReal_of_ne_top hp, pGaussianPDFReal_of_ne_top hp]
    by_cases hsp : 0 < p.toReal ^ p.toReal⁻¹ ∧ 0 < p.toReal
    · rw [TauCeti.Probability.generalizedNormalPDFReal_of_pos hsp.1 hsp.2,
        TauCeti.Probability.generalizedNormalPDFReal_of_pos hsp.1 hsp.2]
      simp [sub_zero, neg_div]
    · simp [hsp]

/-- Measurability of the real-valued $p$-generalized Gaussian density. -/
@[fun_prop] theorem measurable_pGaussianPDFReal (p : ℝ≥0∞) : Measurable (pGaussianPDFReal p) := by
  by_cases hp : p = ⊤
  · subst hp
    rw [show pGaussianPDFReal ⊤ = fun x ↦ if |x| ≤ 1 then (2 : ℝ)⁻¹ else 0 from
      funext pGaussianPDFReal_top]
    exact Measurable.ite (continuous_abs.measurable measurableSet_Iic) measurable_const
      measurable_const
  · rw [show pGaussianPDFReal p =
      TauCeti.Probability.generalizedNormalPDFReal 0 (p.toReal ^ p.toReal⁻¹) p.toReal from
      funext (pGaussianPDFReal_of_ne_top hp)]
    exact TauCeti.Probability.measurable_generalizedNormalPDFReal _ _ _

/-- Representation of `pGaussianMeasure p` as Lebesgue measure with density
`ENNReal.ofReal (pGaussianPDFReal p ·)`. -/
theorem pGaussianMeasure_eq_withDensity (p : ℝ≥0∞) :
    pGaussianMeasure p = volume.withDensity (fun x ↦ ENNReal.ofReal (pGaussianPDFReal p x)) := by
  by_cases hp : p = ⊤
  · subst hp
    rw [pGaussianMeasure_top, TauCeti.Probability.uniformMeasure_eq_withDensity]
    refine withDensity_congr_ae ?_
    filter_upwards [(volume : Measure ℝ).ae_ne (-1)] with x hx
    rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, pGaussianPDFReal_top]
    congr 1
    by_cases hx_mem : x ∈ Set.Ioc (-1 : ℝ) 1
    · have habs : |x| ≤ 1 := abs_le.mpr ⟨hx_mem.1.le, hx_mem.2⟩
      simp [hx_mem, habs]; norm_num
    · have habs : ¬ |x| ≤ 1 := fun h ↦ hx_mem ⟨lt_of_le_of_ne (abs_le.mp h).1 hx.symm,
        (abs_le.mp h).2⟩
      simp [hx_mem, habs]
  · rw [pGaussianMeasure_of_ne_top hp,
      TauCeti.Probability.generalizedNormalMeasure_eq_withDensity]
    congr 1; ext x
    rw [pGaussianPDFReal_of_ne_top hp, TauCeti.Probability.generalizedNormalPDF_eq_ofReal]

end PGaussianMeasure

/-! ### Absolute moments, covariances, and variances of $\gamma_p$ -/

section PGaussianMoments

/-- The $\alpha$-th absolute moment $M_p^\alpha = \int |x|^\alpha\,\mathrm{d}\gamma_p(x)$ for
$p, \alpha \in [0, \infty]$ (extended at $\alpha = \infty$ by $1$ if $p = \infty$ and $0$
otherwise). -/
noncomputable def pGaussianMoment (p α : ℝ≥0∞) : ℝ :=
  if α = ⊤ then (if p = ⊤ then 1 else 0)
  else (rpowInvSelf p ^ α.toReal / (α.toReal + 1)) *
    Real.Gamma ((α.toReal + 1) * invExp p + 1) / Real.Gamma (invExp p + 1)

lemma pGaussianMoment_def (p α : ℝ≥0∞) :
    pGaussianMoment p α =
      if α = ⊤ then (if p = ⊤ then 1 else 0)
      else (rpowInvSelf p ^ α.toReal / (α.toReal + 1)) *
        Real.Gamma ((α.toReal + 1) * invExp p + 1) / Real.Gamma (invExp p + 1) := rfl

@[simp, grind =] lemma pGaussianMoment_top_top : pGaussianMoment ⊤ ⊤ = 1 := by
  simp [pGaussianMoment]

@[simp, grind =] lemma pGaussianMoment_top_of_ne_top {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    pGaussianMoment p ⊤ = 0 := by simp [pGaussianMoment, hp]

@[simp, grind =] lemma pGaussianMoment_of_ne_top (p : ℝ≥0∞) {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    pGaussianMoment p α =
      (rpowInvSelf p ^ α.toReal / (α.toReal + 1)) *
        Real.Gamma ((α.toReal + 1) * invExp p + 1) / Real.Gamma (invExp p + 1) := by
  simp [pGaussianMoment, hα]

lemma pGaussianMoment_top_apply {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    pGaussianMoment ⊤ α = (α.toReal + 1)⁻¹ := by simp [pGaussianMoment_of_ne_top _ hα]

lemma pGaussianMoment_zero (p : ℝ≥0∞) : pGaussianMoment p 0 = 1 := by
  have hΓ : Real.Gamma (invExp p + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [invExp_nonneg p])).ne'
  simp [pGaussianMoment_of_ne_top, hΓ]

/-- For every $p > 0$, the $p$-th absolute moment of $\gamma_p$ equals $1$: $M_p^p = 1$. -/
theorem pGaussianMoment_self {p : ℝ≥0∞} (hp : 0 < p) : pGaussianMoment p p = 1 := by
  by_cases hp_top : p = ⊤
  · subst hp_top; exact pGaussianMoment_top_top
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [pGaussianMoment_of_ne_top p hp_top, rpowInvSelf_of_ne_top hp_top,
      invExp_of_ne_top hp_top, Real.rpow_inv_rpow hpr.le hpr.ne']
    have harg : (p.toReal + 1) * p.toReal⁻¹ + 1 = (p.toReal⁻¹ + 1) + 1 := by
      field_simp [hpr.ne']; ring
    have hpos : 0 < p.toReal⁻¹ + 1 := by positivity
    have hΓ : Real.Gamma (p.toReal⁻¹ + 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    rw [harg, Real.Gamma_add_one hpos.ne']
    field_simp [hpr.ne', hΓ]
    ring

/-- Every finite-order absolute moment parameter $\alpha < \infty$ satisfies $M_p^\alpha > 0$. -/
theorem pGaussianMoment_pos (p : ℝ≥0∞) {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    0 < pGaussianMoment p α := by
  rw [pGaussianMoment_of_ne_top p hα]
  have h1 := rpowInvSelf_pos p
  have h2 : 0 ≤ α.toReal := ENNReal.toReal_nonneg
  have h3 := invExp_nonneg p
  have hΓ1 := Real.Gamma_pos_of_pos (by positivity : 0 < (α.toReal + 1) * invExp p + 1)
  have hΓ2 := Real.Gamma_pos_of_pos (by positivity : 0 < invExp p + 1)
  positivity

/-- The covariance $C_p^{\alpha, \beta} = M_p^{\alpha + \beta} - M_p^\alpha M_p^\beta$ of
$|X|^\alpha$ and $|X|^\beta$ for $X \sim \gamma_p$ (extended to $0$ when $p = \infty$ and
$\alpha = \infty$ or $\beta = \infty$). -/
noncomputable def pGaussianCov (p α β : ℝ≥0∞) : ℝ :=
  if p = ⊤ ∧ (α = ⊤ ∨ β = ⊤) then 0
  else pGaussianMoment p (α + β) - pGaussianMoment p α * pGaussianMoment p β

lemma pGaussianCov_def (p α β : ℝ≥0∞) :
    pGaussianCov p α β =
      if p = ⊤ ∧ (α = ⊤ ∨ β = ⊤) then 0
      else pGaussianMoment p (α + β) - pGaussianMoment p α * pGaussianMoment p β := rfl

@[simp, grind =] lemma pGaussianCov_top_left (β : ℝ≥0∞) : pGaussianCov ⊤ ⊤ β = 0 := by
  simp [pGaussianCov]

@[simp, grind =] lemma pGaussianCov_top_right (α : ℝ≥0∞) : pGaussianCov ⊤ α ⊤ = 0 := by
  simp [pGaussianCov]

lemma pGaussianCov_left_top (p β : ℝ≥0∞) : pGaussianCov p ⊤ β = 0 := by
  by_cases hp : p = ⊤ <;> simp [pGaussianCov, hp]

lemma pGaussianCov_right_top (p α : ℝ≥0∞) : pGaussianCov p α ⊤ = 0 := by
  by_cases hp : p = ⊤ <;> simp [pGaussianCov, hp]

lemma pGaussianCov_of_ne_top (p : ℝ≥0∞) {α β : ℝ≥0∞} (hα : α ≠ ⊤) (hβ : β ≠ ⊤) :
    pGaussianCov p α β =
      pGaussianMoment p (α + β) - pGaussianMoment p α * pGaussianMoment p β := by
  simp [pGaussianCov, hα, hβ]

/-- The variance $V_p^\alpha = C_p^{\alpha, \alpha}$ of $|X|^\alpha$ for $X \sim \gamma_p$. -/
noncomputable def pGaussianVar (p α : ℝ≥0∞) : ℝ := pGaussianCov p α α

lemma pGaussianVar_def (p α : ℝ≥0∞) : pGaussianVar p α = pGaussianCov p α α := rfl

@[simp, grind =] lemma pGaussianVar_top_self : pGaussianVar ⊤ ⊤ = 0 := by simp [pGaussianVar]

lemma pGaussianVar_top (p : ℝ≥0∞) : pGaussianVar p ⊤ = 0 := pGaussianCov_left_top p ⊤

lemma pGaussianVar_of_ne_top (p : ℝ≥0∞) {α : ℝ≥0∞} (hα : α ≠ ⊤) :
    pGaussianVar p α = pGaussianMoment p (α + α) - pGaussianMoment p α * pGaussianMoment p α :=
  pGaussianCov_of_ne_top p hα hα

end PGaussianMoments

/-! ### Moment integration and radial law bridges -/

section Bridges

private lemma intervalIntegrable_abs_rpow_zero_one {q : ℝ} (hq : -1 < q) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ q) volume 0 1 := by
  refine (intervalIntegral.intervalIntegrable_rpow' hq (a := (0 : ℝ)) (b := 1)).congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [abs_of_pos hx.1]

/-- For $p > 0$ and $q > -1$, the power $|x|^q$ is $\gamma_p$-integrable. -/
theorem integrable_abs_rpow_pGaussianMeasure {p : ℝ≥0∞} (hp : 0 < p) {q : ℝ} (hq : -1 < q) :
    Integrable (fun x : ℝ ↦ |x| ^ q) (pGaussianMeasure p) := by
  by_cases hp_top : p = ⊤
  · subst hp_top; rw [pGaussianMeasure_top]
    refine TauCeti.Probability.integrable_uniformMeasure ?_
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hright := intervalIntegrable_abs_rpow_zero_one hq
    have hleft : IntervalIntegrable (fun x : ℝ ↦ |x| ^ q) volume (-1) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]; simpa using hright.symm
    exact hleft.trans hright
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [pGaussianMeasure_of_ne_top hp_top]
    simpa only [sub_zero] using
      (TauCeti.Probability.integrable_rpow_abs_sub_generalizedNormalMeasure_iff
        (Real.rpow_pos_of_pos hpr _) hpr 0).mpr hq

/-- Exact $\alpha$-th absolute moment identity for $\gamma_p$: for $p > 0$ and $\alpha < \infty$,
$\int |x|^\alpha\,\mathrm{d}\gamma_p(x) = M_p^\alpha$. -/
theorem integral_abs_rpow_pGaussianMeasure {p α : ℝ≥0∞} (hp : 0 < p) (hα : α ≠ ⊤) :
    ∫ x : ℝ, |x| ^ α.toReal ∂(pGaussianMeasure p) = pGaussianMoment p α := by
  have hq : -1 < α.toReal := by linarith [ENNReal.toReal_nonneg (a := α)]
  by_cases hp_top : p = ⊤
  · subst hp_top
    rw [pGaussianMeasure_top, pGaussianMoment_top_apply hα,
      TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul]
    have hright := intervalIntegrable_abs_rpow_zero_one hq
    have hleft : IntervalIntegrable (fun x : ℝ ↦ |x| ^ α.toReal) volume (-1) 0 := by
      rw [IntervalIntegrable.iff_comp_neg]; simpa using hright.symm
    have hneg_eq : (∫ x in (-1 : ℝ)..0, |x| ^ α.toReal) = ∫ x in (0 : ℝ)..1, |x| ^ α.toReal := by
      rw [show (∫ x in (-1 : ℝ)..0, |x| ^ α.toReal) = ∫ x in (-1 : ℝ)..0, |-x| ^ α.toReal by simp,
        intervalIntegral.integral_comp_neg (f := fun x : ℝ ↦ |x| ^ α.toReal)]
      simp
    have h01 : (∫ x in (0 : ℝ)..1, |x| ^ α.toReal) = (α.toReal + 1)⁻¹ := by
      have hcongr : (∫ x in (0 : ℝ)..1, |x| ^ α.toReal) = ∫ x in (0 : ℝ)..1, x ^ α.toReal := by
        simp_rw [intervalIntegral.integral_of_le zero_le_one]
        exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [abs_of_pos hx.1]
      rw [hcongr, integral_rpow (Or.inl hq), Real.one_rpow,
        Real.zero_rpow (by linarith : α.toReal + 1 ≠ 0), sub_zero, one_div]
    rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright, hneg_eq, h01]; ring
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hp_top
    rw [pGaussianMeasure_of_ne_top hp_top, pGaussianMoment_of_ne_top p hα,
      rpowInvSelf_of_ne_top hp_top, invExp_of_ne_top hp_top]
    have hint := TauCeti.Probability.integral_rpow_abs_sub_generalizedNormalMeasure
      (Real.rpow_pos_of_pos hpr p.toReal⁻¹) hpr hq 0
    simp only [sub_zero] at hint
    have h1 : 0 < (α.toReal + 1) * p.toReal⁻¹ := by positivity
    have h2 : 0 < p.toReal⁻¹ := by positivity
    have hΓ : Real.Gamma p.toReal⁻¹ ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
    rw [hint, Real.Gamma_add_one h1.ne', Real.Gamma_add_one h2.ne',
      show (α.toReal + 1) * p.toReal⁻¹ = (α.toReal + 1) / p.toReal by ring]
    field_simp

/-- For $p > 0$ and $\alpha < \infty$, `pGaussianVar p α` equals the variance of $|X|^\alpha$
under $\gamma_p$. -/
theorem pGaussianVar_eq_variance {p α : ℝ≥0∞} (hp : 0 < p) (hα : α ≠ ⊤) :
    pGaussianVar p α = variance (fun x : ℝ ↦ |x| ^ α.toReal) (pGaussianMeasure p) := by
  have _ : IsProbabilityMeasure (pGaussianMeasure p) := isProbabilityMeasure_pGaussianMeasure hp
  have hmem : MemLp (fun x : ℝ ↦ |x| ^ α.toReal) 2 (pGaussianMeasure p) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have hsq : (fun x : ℝ ↦ (|x| ^ α.toReal) ^ 2) = fun x : ℝ ↦ |x| ^ (2 * α.toReal) := by
      ext x; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm]
    rw [hsq]
    exact integrable_abs_rpow_pGaussianMeasure hp (by linarith [ENNReal.toReal_nonneg (a := α)])
  rw [variance_eq_sub hmem, pGaussianVar_of_ne_top p hα,
    integral_abs_rpow_pGaussianMeasure hp hα]
  have h2α : α + α ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hα, hα⟩
  have hsq2 : (fun x : ℝ ↦ |x| ^ α.toReal) ^ 2 = fun x : ℝ ↦ |x| ^ (α + α).toReal := by
    ext x
    rw [Pi.pow_apply, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      ENNReal.toReal_add hα hα, Nat.cast_ofNat, mul_two]
  rw [hsq2, integral_abs_rpow_pGaussianMeasure hp h2α, sq]

/-- **Gamma law of the $p$-th power**: for $0 < p < \infty$, if $X \sim \gamma_p$, then
$|X|^p \sim \mathrm{Gamma}(1/p, 1/p)$ (shape $1/p$, rate $1/p$). -/
theorem hasLaw_abs_rpow_pGaussianMeasure_gamma {p : ℝ≥0∞} (hp0 : 0 < p) (hp : p ≠ ⊤) :
    (pGaussianMeasure p).map (fun x : ℝ ↦ |x| ^ p.toReal) =
      gammaMeasure p.toReal⁻¹ p.toReal⁻¹ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hp
  have hs : 0 < p.toReal ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hpr _
  rw [pGaussianMeasure_of_ne_top hp,
    ← TauCeti.Probability.map_rademacher_prod_gammaMeasure_generalizedNormalMeasure 0 hs hpr,
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def]
  have hae : (fun z : ℝ × ℝ ↦ |0 + p.toReal ^ p.toReal⁻¹ * z.1 * z.2 ^ p.toReal⁻¹| ^ p.toReal)
      =ᵐ[TauCeti.Probability.rademacherMeasure.prod (gammaMeasure p.toReal⁻¹ 1)]
      fun z ↦ p.toReal * z.2 := by
    have hrad : ∀ᵐ ε ∂TauCeti.Probability.rademacherMeasure, ε = 1 ∨ ε = -1 :=
      TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hrad,
      Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_gammaMeasure p.toReal⁻¹ 1)]
      with z hz1 hz2
    have habs1 : |z.1| = 1 := by rcases hz1 with h | h <;> simp [h]
    rw [zero_add, abs_mul, abs_mul, abs_of_pos hs, habs1, mul_one,
      abs_of_pos (Real.rpow_pos_of_pos hz2 _), Real.mul_rpow hs.le (Real.rpow_nonneg hz2.le _),
      Real.rpow_inv_rpow hpr.le hpr.ne', Real.rpow_inv_rpow hz2.le hpr.ne']
  rw [Measure.map_congr hae,
    show (fun z : ℝ × ℝ ↦ p.toReal * z.2) = (p.toReal * ·) ∘ Prod.snd from rfl,
    ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    TauCeti.Probability.gammaMeasure_map_const_mul hpr, one_div]

/-- **Uniform law of the magnitude at $p = \infty$**: if $X \sim \gamma_\infty$, then
$|X| \sim \mathrm{Unif}([0, 1])$. -/
theorem hasLaw_abs_pGaussianMeasure_top_uniform :
    (pGaussianMeasure ⊤).map (fun x : ℝ ↦ |x|) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [pGaussianMeasure_top, TauCeti.Probability.uniformMeasure_eq_smul,
    TauCeti.Probability.uniformMeasure_eq_smul,
    Measure.map_smul _ continuous_abs.measurable.aemeasurable]
  have hsplit : Set.Ioc (-1 : ℝ) 1 = Set.Ioc (-1 : ℝ) 0 ∪ Set.Ioc (0 : ℝ) 1 := by
    ext x; simp only [Set.mem_Ioc, Set.mem_union]
    exact ⟨fun h ↦ (le_or_gt x 0).imp (fun hx ↦ ⟨h.1, hx⟩) (fun hx ↦ ⟨hx, h.2⟩),
      fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans zero_le_one⟩) (fun h ↦ ⟨by linarith, h.2⟩)⟩
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioc (0 : ℝ) 1) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2.1
  have hpos : (volume.restrict (Set.Ioc (0 : ℝ) 1)).map (fun x : ℝ ↦ |x|) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))]
    exact Measure.map_congr <| (ae_restrict_mem measurableSet_Ioc).mono fun _ hx ↦ abs_of_pos hx.1
  have hneg : (volume.restrict (Set.Ioc (-1 : ℝ) 0)).map (fun x : ℝ ↦ |x|) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) := by
    have hae : (volume.restrict (Set.Ico (-1 : ℝ) 0)).map (fun x : ℝ ↦ |x|) =
        (volume.restrict (Set.Ico (-1 : ℝ) 0)).map (fun x : ℝ ↦ -x) :=
      Measure.map_congr <| (ae_restrict_mem measurableSet_Ico).mono fun _ hx ↦ abs_of_neg hx.2
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ico (-1 : ℝ) 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm, hae, ← hpre,
      ← Measure.restrict_map measurable_neg measurableSet_Ioc, Measure.map_neg_eq_self]
  rw [hsplit, Measure.restrict_union hdisj measurableSet_Ioc,
    Measure.map_add _ _ continuous_abs.measurable, hpos, hneg, ← two_smul ENNReal, smul_smul,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, ← ENNReal.ofReal_ofNat 2,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top, one_smul, sub_zero,
    ENNReal.ofReal_one, inv_one, one_smul]

end Bridges

/-! ### Concrete non-vacuity and sanity witnesses -/

section Witnesses

/-- Area of the unit Euclidean disk in $\mathbb{R}^2$: $\lambda(B_2^2) = \pi$. -/
theorem lpBallVolume_two_two : lpBallVolume 2 2 = Real.pi := by
  rw [lpBallVolume_eq (by norm_num : (0 : ℝ≥0∞) < 2) 2, invExp_of_ne_top (by simp)]
  have h2 : ((2 : ℝ≥0∞).toReal)⁻¹ = 1 / 2 := by norm_num
  rw [h2, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  rw [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) + 1 = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
    Real.Gamma_one]
  ring_nf; exact Real.sq_sqrt Real.pi_pos.le

/-- At $p = 2$, the $p$-generalized Gaussian distribution is the standard normal law
$\mathcal{N}(0, 1)$. -/
theorem pGaussianMeasure_two : pGaussianMeasure 2 = gaussianReal 0 1 := by
  rw [pGaussianMeasure_of_ne_top (by simp), show (2 : ℝ≥0∞).toReal = 2 by norm_num,
    TauCeti.Probability.generalizedNormalMeasure_two (Real.rpow_pos_of_pos two_pos _)]
  congr 1
  have hsq : ((2 : ℝ) ^ (2 : ℝ)⁻¹) ^ 2 / 2 = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
  rw [hsq]; ext; norm_num

/-- At $p = 2$, the variance of $X^2$ for $X \sim \mathcal{N}(0, 1)$ is $V_2^2 = 2$. -/
theorem pGaussianVar_two_two : pGaussianVar 2 2 = 2 := by
  rw [pGaussianVar_of_ne_top 2 (by simp), pGaussianMoment_self (by norm_num),
    show (2 : ℝ≥0∞) + 2 = 4 by norm_num, pGaussianMoment_of_ne_top 2 (by simp),
    rpowInvSelf_of_ne_top (by simp), invExp_of_ne_top (by simp),
    show (2 : ℝ≥0∞).toReal = 2 by norm_num, show (4 : ℝ≥0∞).toReal = 4 by norm_num]
  have hpow : ((2 : ℝ) ^ (2 : ℝ)⁻¹) ^ (4 : ℝ) = 4 := by
    rw [← Real.rpow_mul two_pos.le]; norm_num
  have harg : (4 + 1) * (2 : ℝ)⁻¹ + 1 = ((1 / 2 + 1) + 1) + 1 := by norm_num
  have hhalf : (2 : ℝ)⁻¹ + 1 = 1 / 2 + 1 := by norm_num
  rw [hpow, harg, hhalf, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
  have hΓ32 : Real.Gamma (1 / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp; norm_num

end Witnesses

end ProbabilityTheory

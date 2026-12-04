module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Rao's Energy Functional, Hu–Sun–Zhang Fubini Bounds, and Sectorial Criteria

Fourier-analytic energy theory for a complex symbol $\psi : \mathbb{R}^d \to \mathbb{C}$ with
$\mathrm{Re}(\psi) \ge 0$ and finite Borel measures $\nu$ on $\mathbb{R}^d$ via
`MeasureTheory.charFun ν`.

## Main definitions

* `ProbabilityTheory.realPartA`, `ProbabilityTheory.absOneAddPsiB`: the shifted real part
  $A_\psi(z) = 1 + \mathrm{Re}(\psi(z))$ and modulus $B_\psi(z) = \|1 + \psi(z)\|$.
* `ProbabilityTheory.HasFiniteOneEnergy`, `ProbabilityTheory.oneEnergy`: finite $1$-energy
  measures and the $1$-energy integral
  $\mathcal{E}_1(\psi, \nu) = \int (A_\psi / B_\psi^2) \|\hat{\nu}\|^2\,dz$.
* `ProbabilityTheory.raoFunctionalC`, `ProbabilityTheory.raoTruncatedFunctionalC`: Rao's
  resolvent functional $c(\lambda)$ and its truncated counterpart $c_{\le \lambda}(\lambda)$ on
  $\{A_\psi \le \lambda\}$.
* `ProbabilityTheory.SatisfiesRaoEnergyCriterion`,
  `ProbabilityTheory.HasBoundedRaoTruncatedFunctional`: Rao's vanishing-limit energy criterion
  $c(\lambda) \to 0$ and existence of a finite $\lambda \to \infty$ limit of $c(\lambda)$ for
  every finite $1$-energy measure.
* `ProbabilityTheory.SatisfiesKandaForstCondition`, `ProbabilityTheory.SatisfiesRaoCondition`:
  the Kanda–Forst and generalized Rao sectorial growth conditions on $|\mathrm{Im}\,\psi|$.

## Main results

* `ProbabilityTheory.tendsto_sub_raoTruncatedFunctionalC_zero` and
  `ProbabilityTheory.tendsto_raoFunctionalC_iff_tendsto_raoTruncatedFunctionalC`: DCT tail
  reduction showing $c(\lambda) - c_{\le \lambda}(\lambda) \to 0$ as $\lambda \to \infty$.
* `ProbabilityTheory.integral_Ico_mul_setIntegral_rao_eq`: Fubini interchange on
  $[a, b) \times s$ for the weighted Rao resolvent kernel.
* `ProbabilityTheory.lintegral_Ici_inv_mul_raoKernel_le` and
  `ProbabilityTheory.setIntegral_Ici_inv_mul_setIntegral_le_mul_le`: Hu–Sun–Zhang radial and
  Tonelli bounds on the low-ratio region $\{B_\psi \le A_\psi f(A_\psi)\}$.
* `ProbabilityTheory.satisfiesRaoEnergyCriterion_iff_tendsto_gt_mul_of_hasBounded`: high-ratio
  characterization of Rao's energy criterion.
* `ProbabilityTheory.SatisfiesRaoCondition.satisfiesRaoEnergyCriterion_of_hasBounded` and
  `ProbabilityTheory.SatisfiesKandaForstCondition.satisfiesRaoEnergyCriterion`: sectorial
  criteria implying Rao's energy criterion.
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Fourier potential symbols $A_\psi(z)$ and $B_\psi(z)$ -/

section PotentialSymbols

variable {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {z : EuclideanSpace ℝ (Fin d)}

/-- The shifted real part $A_\psi(z) = 1 + \mathrm{Re}(\psi(z))$ of a complex symbol $\psi$. -/
@[expose]
def realPartA {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + (ψ z).re

theorem realPartA_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : realPartA ψ = fun z ↦ 1 + (ψ z).re := rfl

@[simp, grind =] theorem realPartA_apply (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : realPartA ψ z = 1 + (ψ z).re := rfl

/-- The shifted modulus $B_\psi(z) = \|1 + \psi(z)\|$ of a complex symbol $\psi$. -/
@[expose]
noncomputable def absOneAddPsiB {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := ‖1 + ψ z‖

theorem absOneAddPsiB_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    absOneAddPsiB ψ = fun z ↦ ‖1 + ψ z‖ := rfl

@[simp, grind =] theorem absOneAddPsiB_apply (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : absOneAddPsiB ψ z = ‖1 + ψ z‖ := rfl

/-- If $\mathrm{Re}(\psi(z)) \ge 0$, then $1 \le A_\psi(z)$. -/
theorem one_le_realPartA (hre : 0 ≤ (ψ z).re) : 1 ≤ realPartA ψ z := by
  simp only [realPartA_apply]; linarith

/-- If $\mathrm{Re}(\psi(z)) \ge 0$, then $0 < A_\psi(z)$. -/
theorem realPartA_pos (hre : 0 ≤ (ψ z).re) : 0 < realPartA ψ z :=
  zero_lt_one.trans_le (one_le_realPartA hre)

/-- For every symbol $\psi$ and $z$, $A_\psi(z) \le B_\psi(z)$. -/
theorem realPartA_le_absOneAddPsiB (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : realPartA ψ z ≤ absOneAddPsiB ψ z := by
  simpa [realPartA_apply, absOneAddPsiB_apply] using Complex.re_le_norm (1 + ψ z)

/-- If $\mathrm{Re}(\psi(z)) \ge 0$, then $1 \le B_\psi(z)$. -/
theorem one_le_absOneAddPsiB (hre : 0 ≤ (ψ z).re) : 1 ≤ absOneAddPsiB ψ z :=
  (one_le_realPartA hre).trans (realPartA_le_absOneAddPsiB ψ z)

/-- If $\mathrm{Re}(\psi(z)) \ge 0$, then $0 < B_\psi(z)$. -/
theorem absOneAddPsiB_pos (hre : 0 ≤ (ψ z).re) : 0 < absOneAddPsiB ψ z :=
  zero_lt_one.trans_le (one_le_absOneAddPsiB hre)

/-- Pythagorean decomposition $B_\psi(z)^2 = A_\psi(z)^2 + (\mathrm{Im}\,\psi(z))^2$. -/
theorem sq_absOneAddPsiB_eq (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (z : EuclideanSpace ℝ (Fin d)) :
    absOneAddPsiB ψ z ^ 2 = realPartA ψ z ^ 2 + (ψ z).im ^ 2 := by
  simp only [absOneAddPsiB_apply, realPartA_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; ring

/-- For every symbol $\psi$ and $z$, $|\mathrm{Im}\,\psi(z)| \le B_\psi(z)$. -/
theorem abs_im_le_absOneAddPsiB (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (z : EuclideanSpace ℝ (Fin d)) : |(ψ z).im| ≤ absOneAddPsiB ψ z := by
  simpa [absOneAddPsiB_apply] using Complex.abs_im_le_norm (1 + ψ z)

/-- If $\mathrm{Re}(\psi(z)) \ge 0$, then $B_\psi(z) \le A_\psi(z) + |\mathrm{Im}\,\psi(z)|$. -/
theorem absOneAddPsiB_le_realPartA_add_abs_im (hre : 0 ≤ (ψ z).re) :
    absOneAddPsiB ψ z ≤ realPartA ψ z + |(ψ z).im| := by
  have := (realPartA_pos hre).le; have : 0 ≤ absOneAddPsiB ψ z := norm_nonneg _
  have : 0 ≤ |(ψ z).im| := abs_nonneg _
  nlinarith [sq_absOneAddPsiB_eq ψ z, sq_abs (ψ z).im]

/-- Measurability of $A_\psi$ from measurability of $\psi$. -/
@[fun_prop] theorem measurable_realPartA (hψ : Measurable ψ) : Measurable (realPartA ψ) := by
  rw [realPartA_def]; fun_prop

/-- Measurability of $B_\psi$ from measurability of $\psi$. -/
@[fun_prop] theorem measurable_absOneAddPsiB (hψ : Measurable ψ) :
    Measurable (absOneAddPsiB ψ) := by rw [absOneAddPsiB_def]; fun_prop

private lemma div_add_sq_le_mul_realPartA_div_sq (hre : 0 ≤ (ψ z).re) {lam : ℝ} (hlam : 0 ≤ lam) :
    lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) ≤ lam * (realPartA ψ z / absOneAddPsiB ψ z ^ 2) :=
  (div_le_div_of_nonneg_left hlam (sq_pos_of_pos (absOneAddPsiB_pos hre))
    (le_add_of_nonneg_left (sq_nonneg lam))).trans <|
      (by ring : lam / absOneAddPsiB ψ z ^ 2 = lam * (1 / absOneAddPsiB ψ z ^ 2)).trans_le <|
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (one_le_realPartA hre) (sq_nonneg _)) hlam

private lemma div_add_sq_le_realPartA_div_sq (hre : 0 ≤ (ψ z).re) {lam : ℝ}
    (hlam : lam ≤ realPartA ψ z) :
    lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) ≤ realPartA ψ z / absOneAddPsiB ψ z ^ 2 := by
  by_cases h0 : 0 ≤ lam
  · exact (div_le_div_of_nonneg_left h0 (sq_pos_of_pos (absOneAddPsiB_pos hre))
      (le_add_of_nonneg_left (sq_nonneg lam))).trans (div_le_div_of_nonneg_right hlam (sq_nonneg _))
  · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge h0) (by positivity)).trans
      (div_nonneg (realPartA_pos hre).le (sq_nonneg _))

end PotentialSymbols

/-! ### Finite $1$-energy measures and `oneEnergy` -/

section OneEnergy

variable {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- Finite $1$-energy: $\nu$ is finite and $(A_\psi / B_\psi^2) \|\hat{\nu}\|^2 \in L^1$. -/
@[expose]
def HasFiniteOneEnergy {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsFiniteMeasure ν ∧
    Integrable (fun z ↦ realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) volume

theorem hasFiniteOneEnergy_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : HasFiniteOneEnergy ψ ν = (IsFiniteMeasure ν ∧
      Integrable (fun z ↦ realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) volume) := rfl

theorem hasFiniteOneEnergy_iff (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : HasFiniteOneEnergy ψ ν ↔ IsFiniteMeasure ν ∧
      Integrable (fun z ↦ realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) volume :=
  Iff.rfl

/-- Every measure of finite $1$-energy is a finite measure. -/
theorem HasFiniteOneEnergy.isFiniteMeasure (hν : HasFiniteOneEnergy ψ ν) : IsFiniteMeasure ν := hν.1

/-- Every measure of finite $1$-energy has integrable $1$-energy density. -/
theorem HasFiniteOneEnergy.integrable (hν : HasFiniteOneEnergy ψ ν) :
    Integrable (fun z ↦ realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) volume := hν.2

/-- The $1$-energy $\mathcal{E}_1(\psi, \nu) = \int (A_\psi / B_\psi^2) \|\hat{\nu}\|^2\,dz$. -/
@[expose]
noncomputable def oneEnergy {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ z, realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2

theorem oneEnergy_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    oneEnergy ψ ν = ∫ z, realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2 := rfl

/-- Nonnegativity of `oneEnergy` when $\mathrm{Re}(\psi) \ge 0$. -/
theorem oneEnergy_nonneg (hre : ∀ z, 0 ≤ (ψ z).re) (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    0 ≤ oneEnergy ψ ν :=
  integral_nonneg fun z ↦ mul_nonneg (div_nonneg (realPartA_pos (hre z)).le (sq_nonneg _))
    (sq_nonneg _)

/-- The zero measure has finite $1$-energy with respect to every symbol $\psi$. -/
theorem hasFiniteOneEnergy_zero (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : HasFiniteOneEnergy ψ 0 :=
  ⟨inferInstance, by simp⟩

/-- Positive witness: $\delta_0$ on $\mathbb{R}^1$ has finite $1$-energy for $\psi(z) = \|z\|^2$. -/
theorem hasFiniteOneEnergy_norm_sq_dirac_zero :
    HasFiniteOneEnergy (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ))
      (Measure.dirac 0) := by
  refine ⟨inferInstance, (integrable_rpow_neg_one_add_norm_sq (E := EuclideanSpace ℝ (Fin 1))
    (μ := volume) (r := 2) (by simp)).congr (.of_forall fun z ↦ ?_)⟩
  have hB : absOneAddPsiB (fun z : EuclideanSpace ℝ (Fin 1) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) z =
      1 + ‖z‖ ^ 2 := by
    rw [absOneAddPsiB_apply, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  dsimp only; rw [show (-(2 : ℝ)) / 2 = -1 by norm_num, Real.rpow_neg_one, realPartA_apply,
    Complex.ofReal_re, hB, charFun_dirac]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one, one_pow,
    mul_one]; have : 0 < 1 + ‖z‖ ^ 2 := by positivity
  field_simp

/-- Negative witness: for $\psi = 0$ on $\mathbb{R}^d$ ($d \ge 1$), $\delta_0$ lacks finite
$1$-energy. -/
theorem not_hasFiniteOneEnergy_zero_dirac_zero {d : ℕ} [NeZero d] :
    ¬ HasFiniteOneEnergy (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) (Measure.dirac 0) := by
  intro h
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((integrable_const_iff (c := (1 : ℝ))).mp (h.integrable.congr (.of_forall fun z ↦ by
      simp [realPartA_apply, absOneAddPsiB_apply, charFun_dirac]))).resolve_left one_ne_zero
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ 1, fun heq ↦ by
      simpa using congr_fun (congr_arg WithLp.ofLp heq) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩⟩
  exact absurd (measure_univ_of_isAddLeftInvariant (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (measure_lt_top (volume : Measure (EuclideanSpace ℝ (Fin d))) univ).ne

end OneEnergy

/-! ### Rao's energy functional, truncated functional, and DCT tail reductions -/

section RaoFunctional

variable {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- Rao's functional $c(\lambda) = \int \frac{\lambda}{\lambda^2 + B_\psi^2} \|\hat{\nu}\|^2$. -/
@[expose]
noncomputable def raoFunctionalC {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℝ :=
  ∫ z, lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2

theorem raoFunctionalC_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    raoFunctionalC ψ ν lam = ∫ z, lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2 := rfl

/-- Nonnegativity of `raoFunctionalC ψ ν lam` for $\lambda \ge 0$. -/
theorem raoFunctionalC_nonneg {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ raoFunctionalC ψ ν lam :=
  integral_nonneg fun _ ↦ by positivity

/-- Rao's truncated functional $c_{\le \lambda}(\lambda) =
\int_{\{A_\psi \le \lambda\}} \frac{\lambda}{\lambda^2 + B_\psi^2} \|\hat{\nu}\|^2\,dz$. -/
@[expose]
noncomputable def raoTruncatedFunctionalC {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) : ℝ :=
  ∫ z in {z | realPartA ψ z ≤ lam}, lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2

theorem raoTruncatedFunctionalC_def (ψ : EuclideanSpace ℝ (Fin d) → ℂ)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (lam : ℝ) :
    raoTruncatedFunctionalC ψ ν lam = ∫ z in {z | realPartA ψ z ≤ lam},
      lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2 := rfl

/-- Nonnegativity of `raoTruncatedFunctionalC ψ ν lam` for $\lambda \ge 0$. -/
theorem raoTruncatedFunctionalC_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ raoTruncatedFunctionalC ψ ν lam := integral_nonneg fun _ ↦ by positivity

/-- Integrability of Rao's resolvent integrand for $\lambda \ge 0$ under finite $1$-energy. -/
theorem HasFiniteOneEnergy.integrable_raoIntegrand (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) {lam : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun z ↦ lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) volume := by
  have : IsFiniteMeasure ν := hν.isFiniteMeasure; have hB := measurable_absOneAddPsiB hψ
  refine (hν.integrable.const_mul lam).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (div_add_sq_le_mul_realPartA_div_sq (hre z) hlam) (sq_nonneg _)

/-- DCT tail reduction: $c(\lambda) - c_{\le \lambda}(\lambda) \to 0$ as $\lambda \to \infty$. -/
theorem tendsto_sub_raoTruncatedFunctionalC_zero (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) :
    Tendsto (fun lam ↦ raoFunctionalC ψ ν lam - raoTruncatedFunctionalC ψ ν lam) atTop (𝓝 0) := by
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun lam ↦ {z | lam < realPartA ψ z}.indicator
    (fun z ↦ lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2)
  refine (tendsto_congr' (f₂ := fun lam ↦ ∫ z, F lam z) ?_).mpr ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    have hcompl : ({z | realPartA ψ z ≤ lam} : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
        {z | lam < realPartA ψ z} := by ext z; simp [not_le]
    have hadd := integral_add_compl
      (measurableSet_le (measurable_realPartA hψ) (measurable_const (a := lam)))
      (hν.integrable_raoIntegrand hψ hre hlam)
    rw [raoFunctionalC_def, raoTruncatedFunctionalC_def, ← hadd, add_sub_cancel_left, hcompl,
      integral_indicator (measurableSet_lt measurable_const (measurable_realPartA hψ))]
  · rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
          exact (hν.integrable_raoIntegrand hψ hre hlam).aestronglyMeasurable.indicator
            (measurableSet_lt measurable_const (measurable_realPartA hψ))) ?_ hν.integrable ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
      refine .of_forall fun z ↦ ?_
      by_cases hz : lam < realPartA ψ z
      · simp only [F, indicator_of_mem (show z ∈ {z | lam < realPartA ψ z} from hz),
          Real.norm_of_nonneg (by positivity : 0 ≤ lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) *
            ‖charFun ν z‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (div_add_sq_le_realPartA_div_sq (hre z) hz.le)
          (sq_nonneg _)
      · simp only [F, indicator_of_notMem (show z ∉ {z | lam < realPartA ψ z} from hz), norm_zero]
        exact mul_nonneg (div_nonneg (realPartA_pos (hre z)).le (sq_nonneg _)) (sq_nonneg _)
    · refine .of_forall fun z ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (realPartA ψ z)] with lam hlam
      simp only [F, indicator_of_notMem (show z ∉ {z | lam < realPartA ψ z} from not_lt.mpr hlam)]

/-- $c(\lambda) \to L$ iff $c_{\le \lambda}(\lambda) \to L$ as $\lambda \to \infty$. -/
theorem tendsto_raoFunctionalC_iff_tendsto_raoTruncatedFunctionalC (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) {L : ℝ} :
    Tendsto (raoFunctionalC ψ ν) atTop (𝓝 L) ↔ Tendsto (raoTruncatedFunctionalC ψ ν) atTop (𝓝 L) :=
  have hsub := tendsto_sub_raoTruncatedFunctionalC_zero hψ hre hν
  ⟨fun h ↦ by simpa using h.sub hsub, fun h ↦ by simpa using h.add hsub⟩

/-- High-frequency cutoff: the integral over $\{B_\psi < M\}$ vanishes as $\lambda \to \infty$. -/
theorem tendsto_setIntegral_lt_absOneAddPsiB_zero (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) (M : ℝ) :
    Tendsto (fun lam ↦ ∫ z in {z | absOneAddPsiB ψ z < M},
      lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) atTop (𝓝 0) := by
  have h_up : Tendsto (fun lam : ℝ ↦ M ^ 2 / lam * oneEnergy ψ ν) atTop (𝓝 0) := by
    simpa only [zero_mul, id_eq] using
      (tendsto_const_nhds.div_atTop tendsto_id).mul_const (oneEnergy ψ ν)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_up
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
        exact integral_nonneg fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  refine (setIntegral_mono_on (hν.integrable_raoIntegrand hψ hre hlam.le).integrableOn
    (hν.integrable.const_mul (M ^ 2 / lam)).integrableOn
    (measurableSet_lt (measurable_absOneAddPsiB hψ) measurable_const) fun z hz ↦ ?_).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (setIntegral_le_integral
      hν.integrable (.of_forall fun z ↦ mul_nonneg (div_nonneg (realPartA_pos (hre z)).le
        (sq_nonneg _)) (sq_nonneg _))) (by positivity)))
  have hz' : absOneAddPsiB ψ z < M := hz; have hB_pos := absOneAddPsiB_pos (hre z)
  have hA := one_le_realPartA (hre z); rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2)
      ≤ (1 / lam) * (absOneAddPsiB ψ z ^ 2 / absOneAddPsiB ψ z ^ 2) :=
        (div_le_div_of_nonneg_left hlam.le (sq_pos_of_pos hlam)
          (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (by field_simp)
    _ ≤ M ^ 2 / lam * (realPartA ψ z / absOneAddPsiB ψ z ^ 2) :=
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (show absOneAddPsiB ψ z ^ 2 ≤ M ^ 2 * realPartA ψ z by nlinarith) (sq_nonneg _))
          (by positivity)).trans_eq (by ring)

/-- Cutoff equivalence: convergence over $\{B_\psi \ge M\}$ iff $c(\lambda) \to L$. -/
theorem tendsto_setIntegral_ge_absOneAddPsiB_iff (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) (M L : ℝ) :
    Tendsto (fun lam ↦ ∫ z in {z | M ≤ absOneAddPsiB ψ z},
      lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) atTop (𝓝 L) ↔
      Tendsto (raoFunctionalC ψ ν) atTop (𝓝 L) := by
  have hlt := tendsto_setIntegral_lt_absOneAddPsiB_zero hψ hre hν M
  have hsum : ∀ᶠ lam in atTop, (∫ z in {z | absOneAddPsiB ψ z < M},
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) +
      (∫ z in {z | M ≤ absOneAddPsiB ψ z},
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) = raoFunctionalC ψ ν lam := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    rw [show {z | M ≤ absOneAddPsiB ψ z} = ({z | absOneAddPsiB ψ z < M})ᶜ by ext z; simp [not_lt],
      raoFunctionalC_def]
    exact integral_add_compl (measurableSet_lt (measurable_absOneAddPsiB hψ) measurable_const)
      (hν.integrable_raoIntegrand hψ hre hlam)
  exact ⟨fun hge ↦ (zero_add L ▸ hlt.add hge).congr' hsum,
    fun hc ↦ (sub_zero L ▸ hc.sub hlt).congr' (by filter_upwards [hsum] with _ h; linarith)⟩

/-- Global boundedness of $c(\lambda)$ on $[0, \infty)$ from convergence as $\lambda \to \infty$. -/
theorem exists_nonneg_raoFunctionalC_le_of_tendsto (hre : ∀ z, 0 ≤ (ψ z).re)
    (hν : HasFiniteOneEnergy ψ ν) {L : ℝ} (hL : Tendsto (raoFunctionalC ψ ν) atTop (𝓝 L)) :
    ∃ C ≥ 0, ∀ ⦃lam : ℝ⦄, 0 ≤ lam → raoFunctionalC ψ ν lam ≤ C := by
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.mp (hL.eventually (gt_mem_nhds (lt_add_one L)))
  refine ⟨max (max (L + 1) (max Λ₀ 1 * oneEnergy ψ ν)) 0, le_max_right _ _, fun lam hlam ↦ ?_⟩
  by_cases hge : max Λ₀ 1 ≤ lam
  · exact (hΛ₀ lam ((le_max_left Λ₀ 1).trans hge)).le.trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · have hle : raoFunctionalC ψ ν lam ≤ lam * oneEnergy ψ ν := by
      rw [raoFunctionalC_def, oneEnergy_def, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
        (hν.integrable.const_mul lam) (.of_forall fun z ↦ ?_)
      dsimp only; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_add_sq_le_mul_realPartA_div_sq (hre z) hlam)
        (sq_nonneg _)
    exact (hle.trans (mul_le_mul_of_nonneg_right (le_of_not_ge hge) (oneEnergy_nonneg hre ν))).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end RaoFunctional

/-! ### Hu–Sun–Zhang Fubini/Tonelli bounds and sectorial energy criteria -/

section SectorialCriteria

variable {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ} {ν : Measure (EuclideanSpace ℝ (Fin d))}

/-- Rao's energy criterion: $\mathrm{Re}(\psi) \ge 0$ and $\lim_{\lambda \to \infty} c(\lambda) = 0$
for every finite $1$-energy measure $\nu$. -/
@[expose]
def SatisfiesRaoEnergyCriterion {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ z, 0 ≤ (ψ z).re) ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), HasFiniteOneEnergy ψ ν →
      Tendsto (raoFunctionalC ψ ν) atTop (𝓝 0)

theorem satisfiesRaoEnergyCriterion_iff (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesRaoEnergyCriterion ψ ↔ (∀ z, 0 ≤ (ψ z).re) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), HasFiniteOneEnergy ψ ν →
        Tendsto (raoFunctionalC ψ ν) atTop (𝓝 0) := Iff.rfl

/-- Existence of a finite $\lambda \to \infty$ limit of `raoFunctionalC ψ ν` for every finite
$1$-energy measure $\nu$, together with $\mathrm{Re}(\psi) \ge 0$.

When `ψ` is measurable, existence of this limit is equivalent to convergence of
`raoTruncatedFunctionalC ψ ν` (by `tendsto_raoFunctionalC_iff_tendsto_raoTruncatedFunctionalC`)
and implies uniform boundedness of `raoFunctionalC ψ ν` on $[0, \infty)$ (by
`exists_nonneg_raoFunctionalC_le_of_tendsto`). -/
@[expose]
def HasBoundedRaoTruncatedFunctional {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ z, 0 ≤ (ψ z).re) ∧
    ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), HasFiniteOneEnergy ψ ν →
      ∃ L : ℝ, Tendsto (raoFunctionalC ψ ν) atTop (𝓝 L)

theorem hasBoundedRaoTruncatedFunctional_iff (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    HasBoundedRaoTruncatedFunctional ψ ↔ (∀ z, 0 ≤ (ψ z).re) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), HasFiniteOneEnergy ψ ν →
        ∃ L : ℝ, Tendsto (raoFunctionalC ψ ν) atTop (𝓝 L) := Iff.rfl

/-- Rao's energy criterion implies `HasBoundedRaoTruncatedFunctional`. -/
theorem SatisfiesRaoEnergyCriterion.hasBoundedRaoTruncatedFunctional
    (h : SatisfiesRaoEnergyCriterion ψ) : HasBoundedRaoTruncatedFunctional ψ :=
  ⟨h.1, fun ν hν ↦ ⟨0, h.2 ν hν⟩⟩

/-- Product integrability of the weighted Rao resolvent kernel on $[a, b) \times s$. -/
theorem integrable_prod_rao_mul (hψ : Measurable ψ) (hre : ∀ z, 0 ≤ (ψ z).re)
    (hν : HasFiniteOneEnergy ψ ν) {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ico a b) volume) (hg_nonneg : ∀ lam ∈ Ico a b, 0 ≤ g lam)
    {s : Set (EuclideanSpace ℝ (Fin d))} :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        g p.1 * (p.1 / (p.1 ^ 2 + absOneAddPsiB ψ p.2 ^ 2) * ‖charFun ν p.2‖ ^ 2))
      ((volume.restrict (Ico a b)).prod (volume.restrict s)) := by
  have : IsFiniteMeasure ν := hν.isFiniteMeasure; have hB := measurable_absOneAddPsiB hψ
  have hker : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 / (p.1 ^ 2 + absOneAddPsiB ψ p.2 ^ 2) * ‖charFun ν p.2‖ ^ 2) := by fun_prop
  refine (((hg.mul_const b).mul_prod hν.integrable).mono'
    ((hg.aestronglyMeasurable.comp_fst).mul hker.aestronglyMeasurable) ?_).mono_measure
    (Measure.prod_mono le_rfl Measure.restrict_le_self)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)]
    with p hp
  have hp0 := ha.trans hp.1; have hg0 := hg_nonneg p.1 hp
  dsimp only [Pi.mul_apply]; rw [Real.norm_of_nonneg (mul_nonneg hg0 (by positivity))]
  have hrao := (div_add_sq_le_mul_realPartA_div_sq (hre p.2) hp0).trans
    (mul_le_mul_of_nonneg_right hp.2.le (div_nonneg (realPartA_pos (hre p.2)).le (sq_nonneg _)))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrao (sq_nonneg _)) hg0).trans_eq
    (by ring)

/-- Fubini interchange on $[a, b) \times s$ for the weighted Rao resolvent kernel. -/
theorem integral_Ico_mul_setIntegral_rao_eq (hψ : Measurable ψ) (hre : ∀ z, 0 ≤ (ψ z).re)
    (hν : HasFiniteOneEnergy ψ ν) {a b : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ico a b) volume) (hg_nonneg : ∀ lam ∈ Ico a b, 0 ≤ g lam)
    {s : Set (EuclideanSpace ℝ (Fin d))} :
    (∫ lam in Ico a b, g lam *
      ∫ z in s, lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) =
    ∫ z in s, (∫ lam in Ico a b, g lam * (lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2))) *
        ‖charFun ν z‖ ^ 2 := by
  have hint := integrable_prod_rao_mul hψ hre hν ha hg hg_nonneg (s := s)
  calc _ = ∫ lam in Ico a b, ∫ z in s,
          g lam * (lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) := by
        congr 1; ext lam; rw [← integral_const_mul]
    _ = ∫ z in s, ∫ lam in Ico a b,
          g lam * (lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) :=
        (integral_prod _ hint).symm.trans (integral_prod_symm _ hint)
    _ = _ := by congr 1; ext z; rw [← integral_mul_const]; congr 1; ext lam; ring

private lemma lintegral_inv_sq_add_sq_eq {B : ℝ} (hB : 0 < B) :
    ∫⁻ lam : ℝ, ENNReal.ofReal ((lam ^ 2 + B ^ 2)⁻¹) = ENNReal.ofReal (Real.pi / B) := by
  have heq : (fun lam : ℝ ↦ (lam ^ 2 + B ^ 2)⁻¹) =
      fun lam ↦ (B ^ 2)⁻¹ * (1 + (B⁻¹ * lam) ^ 2)⁻¹ := by ext lam; field_simp; ring
  have hint : Integrable (fun lam : ℝ ↦ (lam ^ 2 + B ^ 2)⁻¹) volume := by
    rw [heq]; exact (integrable_inv_one_add_mul_sq (inv_ne_zero hB.ne')).const_mul (B ^ 2)⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity), heq,
    integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hB)]
  congr 1; field_simp

private lemma inv_mul_raoKernel_eq {lam c B : ℝ} (hlam : 0 < lam) :
    (lam * c)⁻¹ * (lam / (lam ^ 2 + B ^ 2)) = c⁻¹ * (lam ^ 2 + B ^ 2)⁻¹ := by
  have : lam ≠ 0 := hlam.ne'; field_simp

/-- Hu–Sun–Zhang radial low-ratio `lintegral` bound on $[N, \infty)$ ($1 \le N$): on
$\{B_\psi(z) \le A_\psi(z) f(A_\psi(z))\}$, bounded by
$(f(N)^{-1} + \pi) (A_\psi(z) / B_\psi(z)^2)$. -/
theorem lintegral_Ici_inv_mul_raoKernel_le {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 1))
    (hf_pos : ∀ x ≥ 1, 0 < f x) {N : ℝ} (hN : 1 ≤ N) {z : EuclideanSpace ℝ (Fin d)}
    (hre : 0 ≤ (ψ z).re) (hlow : absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)) :
    ∫⁻ lam in Ici N,
      ENNReal.ofReal ((lam * f lam)⁻¹ * (lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2))) ≤
      ENNReal.ofReal ((f N)⁻¹ + Real.pi) *
        ENNReal.ofReal (realPartA ψ z / absOneAddPsiB ψ z ^ 2) := by
  set A := realPartA ψ z; set B := absOneAddPsiB ψ z
  have hA1 := one_le_realPartA hre; have hB_pos := absOneAddPsiB_pos hre
  have hfN := hf_pos N hN; have hfA := hf_pos A hA1
  have hcover : Ici N ⊆ Ico N A ∪ Ici (max N A) := fun lam hlam ↦
    if hlt : lam < A then Or.inl ⟨hlam, hlt⟩ else Or.inr (max_le hlam (not_lt.mp hlt))
  have hpart1 : ∫⁻ lam in Ico N A,
      ENNReal.ofReal ((lam * f lam)⁻¹ * (lam / (lam ^ 2 + B ^ 2))) ≤
      ENNReal.ofReal ((f N)⁻¹ * (A / B ^ 2)) := calc
    _ ≤ ∫⁻ _ in Ico N A, ENNReal.ofReal ((f N)⁻¹ * (B ^ 2)⁻¹) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr
            (.of_forall fun lam hlam ↦ ENNReal.ofReal_le_ofReal ?_))
          have hlam1 := hN.trans hlam.1
          rw [inv_mul_raoKernel_eq (zero_lt_one.trans_le hlam1)]
          exact mul_le_mul (inv_anti₀ hfN (hf_mono hN hlam1 hlam.1))
            (inv_anti₀ (sq_pos_of_pos hB_pos) (le_add_of_nonneg_left (sq_nonneg _)))
            (by positivity) (by positivity)
    _ = ENNReal.ofReal ((f N)⁻¹ * (B ^ 2)⁻¹) * ENNReal.ofReal (A - N) := by
          rw [setLIntegral_const, Real.volume_Ico]
    _ ≤ ENNReal.ofReal ((f N)⁻¹ * (B ^ 2)⁻¹) * ENNReal.ofReal A := by gcongr; linarith
    _ = ENNReal.ofReal ((f N)⁻¹ * (A / B ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hpart2 : ∫⁻ lam in Ici (max N A),
      ENNReal.ofReal ((lam * f lam)⁻¹ * (lam / (lam ^ 2 + B ^ 2))) ≤
      ENNReal.ofReal (Real.pi * (A / B ^ 2)) := calc
    _ ≤ ∫⁻ lam in Ici (max N A), ENNReal.ofReal (f A)⁻¹ * ENNReal.ofReal ((lam ^ 2 + B ^ 2)⁻¹) := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
            (.of_forall fun lam hlam ↦ ?_))
          have hlamA := (le_max_right N A).trans hlam; have hlam1 := hA1.trans hlamA
          rw [← ENNReal.ofReal_mul (by positivity),
            inv_mul_raoKernel_eq (zero_lt_one.trans_le hlam1)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (inv_anti₀ hfA (hf_mono hA1 hlam1 hlamA)) (by positivity))
    _ = ENNReal.ofReal (f A)⁻¹ * ∫⁻ lam in Ici (max N A), ENNReal.ofReal ((lam ^ 2 + B ^ 2)⁻¹) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (f A)⁻¹ * ∫⁻ lam : ℝ, ENNReal.ofReal ((lam ^ 2 + B ^ 2)⁻¹) := by
        gcongr; exact Measure.restrict_le_self
    _ = ENNReal.ofReal ((f A)⁻¹ * (Real.pi / B)) := by
        rw [lintegral_inv_sq_add_sq_eq hB_pos, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (Real.pi * (A / B ^ 2)) := by
        apply ENNReal.ofReal_le_ofReal
        have hinv : (f A)⁻¹ ≤ A / B := by
          rw [inv_eq_one_div, div_le_div_iff₀ hfA hB_pos]; linarith
        exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by ring)
  calc _ ≤ ENNReal.ofReal ((f N)⁻¹ * (A / B ^ 2)) + ENNReal.ofReal (Real.pi * (A / B ^ 2)) :=
        ((lintegral_mono_set hcover).trans (lintegral_union_le _ _ _)).trans
          (add_le_add hpart1 hpart2)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

private lemma monotone_comp_max_one {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 1)) :
    Monotone (fun x : ℝ ↦ f (max 1 x)) :=
  fun _ _ hxy ↦ hf (le_max_left 1 _) (le_max_left 1 _) (max_le_max_left 1 hxy)

private lemma aestronglyMeasurable_inv_mul_on {f : ℝ → ℝ} (hf : MonotoneOn f (Ici 1))
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Ici 1) :
    AEStronglyMeasurable (fun lam ↦ (lam * f lam)⁻¹) (volume.restrict s) := by
  let f₁ : ℝ → ℝ := fun x ↦ f (max 1 x)
  have hf₁ : Measurable f₁ := (monotone_comp_max_one hf).measurable
  exact (by fun_prop : Measurable fun lam ↦ (lam * f₁ lam)⁻¹).aestronglyMeasurable.congr
    ((ae_restrict_iff' hs).mpr (.of_forall fun lam hlam ↦ by
      simp only [f₁, max_eq_right (hsub hlam)]))

private lemma measurableSet_lowRatio (hψ : Measurable ψ) (hre : ∀ z, 0 ≤ (ψ z).re)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 1)) :
    MeasurableSet {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)} := by
  have hf₁ : Measurable (fun x : ℝ ↦ f (max 1 x)) := (monotone_comp_max_one hf_mono).measurable
  rw [show {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)} =
      {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (max 1 (realPartA ψ z))} by
    ext z; simp only [mem_ofPred_eq, max_eq_right (one_le_realPartA (hre z))]]
  exact measurableSet_le (measurable_absOneAddPsiB hψ)
    ((measurable_realPartA hψ).mul (hf₁.comp (measurable_realPartA hψ)))

private lemma lintegral_Ici_inv_mul_setIntegral_le_mul_le (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ici 1)) (hf_pos : ∀ x ≥ 1, 0 < f x) {N : ℝ} (hN : 1 ≤ N) :
    ∫⁻ lam in Ici N, ENNReal.ofReal ((lam * f lam)⁻¹ *
      ∫ z in {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)},
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) ≤
      ENNReal.ofReal ((f N)⁻¹ + Real.pi) *
        ∫⁻ z, ENNReal.ofReal (realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) := by
  have : IsFiniteMeasure ν := hν.isFiniteMeasure
  let f₁ : ℝ → ℝ := fun x ↦ f (max 1 x)
  have hf₁ : Measurable f₁ := (monotone_comp_max_one hf_mono).measurable
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)}
  have hS_meas := measurableSet_lowRatio hψ hre hf_mono
  have hA := measurable_realPartA hψ; have hB := measurable_absOneAddPsiB hψ
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦ ENNReal.ofReal
    ((p.1 * f₁ p.1)⁻¹ * (p.1 / (p.1 ^ 2 + absOneAddPsiB ψ p.2 ^ 2) * ‖charFun ν p.2‖ ^ 2))
  have hlhs : ∫⁻ lam in Ici N, ENNReal.ofReal ((lam * f lam)⁻¹ *
        ∫ z in S, lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) =
      ∫⁻ lam in Ici N, ∫⁻ z in S, F (lam, z) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun lam hlam ↦ ?_
    have hlam1 := hN.trans hlam; have := hf_pos lam hlam1
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
      ((hν.integrable_raoIntegrand hψ hre (zero_le_one.trans hlam1)).const_mul _).integrableOn
      (.of_forall fun _ ↦ by positivity)]
    exact setLIntegral_congr_fun hS_meas fun z _ ↦ by simp only [F, f₁, max_eq_right hlam1]
  have hF_meas : Measurable F := ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [hlhs, lintegral_lintegral_swap hF_meas.aemeasurable]
  calc ∫⁻ z in S, ∫⁻ lam in Ici N, F (lam, z)
      ≤ ∫⁻ z in S, ENNReal.ofReal ((f N)⁻¹ + Real.pi) *
          ENNReal.ofReal (realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) := by
        refine lintegral_mono_ae ((ae_restrict_iff' hS_meas).mpr (.of_forall fun z hz ↦ ?_))
        have hpull : ∫⁻ lam in Ici N, F (lam, z) = (∫⁻ lam in Ici N, ENNReal.ofReal
              ((lam * f lam)⁻¹ * (lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2)))) *
              ENNReal.ofReal (‖charFun ν z‖ ^ 2) := by
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ici fun lam hlam ↦ ?_
          have := hf_pos lam (hN.trans hlam); have : 0 ≤ lam := zero_le_one.trans (hN.trans hlam)
          rw [← ENNReal.ofReal_mul (by positivity)]
          simp only [F, f₁, max_eq_right (hN.trans hlam), mul_assoc]
        rw [hpull, ENNReal.ofReal_mul (div_nonneg (realPartA_pos (hre z)).le (sq_nonneg _)),
          ← mul_assoc]
        gcongr; exact lintegral_Ici_inv_mul_raoKernel_le hf_mono hf_pos hN (hre z) hz
    _ = ENNReal.ofReal ((f N)⁻¹ + Real.pi) * ∫⁻ z in S,
          ENNReal.ofReal (realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (by fun_prop))
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Hu–Sun–Zhang Tonelli integrability on $[N, \infty)$ ($N \ge 1$) of the weighted Rao integral
over the low-ratio region $\{B_\psi(z) \le A_\psi(z) f(A_\psi(z))\}$. -/
theorem integrableOn_Ici_inv_mul_setIntegral_le_mul (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ici 1)) (hf_pos : ∀ x ≥ 1, 0 < f x) {N : ℝ} (hN : 1 ≤ N) :
    IntegrableOn (fun lam ↦ (lam * f lam)⁻¹ *
      ∫ z in {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)},
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) (Ici N) volume := by
  have : IsFiniteMeasure ν := hν.isFiniteMeasure; have hB := measurable_absOneAddPsiB hψ
  set S : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)}
  have hker_sm : StronglyMeasurable (Function.uncurry
      fun (lam : ℝ) (z : EuclideanSpace ℝ (Fin d)) ↦
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) :=
    (by fun_prop : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.1 / (p.1 ^ 2 + absOneAddPsiB ψ p.2 ^ 2) * ‖charFun ν p.2‖ ^ 2).stronglyMeasurable
  refine ⟨(aestronglyMeasurable_inv_mul_on hf_mono measurableSet_Ici (Ici_subset_Ici.mpr hN)).mul
    (hker_sm.integral_prod_right (ν := volume.restrict S)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ici fun lam hlam ↦ by
    have := hf_pos lam (hN.trans hlam); have : 0 ≤ lam := zero_le_one.trans (hN.trans hlam)
    exact Real.eNorm_eq_ofReal (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))]
  refine lt_of_le_of_lt
    (lintegral_Ici_inv_mul_setIntegral_le_mul_le hψ hre hν hf_mono hf_pos hN) ?_
  have hlt := hν.integrable.2; rw [hasFiniteIntegral_iff_eNorm] at hlt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun z ↦ by
    rw [Real.eNorm_eq_ofReal
      (mul_nonneg (div_nonneg (realPartA_pos (hre z)).le (sq_nonneg _)) (sq_nonneg _))]) hlt)

/-- Quantitative Hu–Sun–Zhang integral bound on $[N, \infty)$ ($N \ge 1$) over
$\{B_\psi \le A_\psi f(A_\psi)\}$: bounded by $(f(N)^{-1} + \pi)\,\mathcal{E}_1(\psi, \nu)$. -/
theorem setIntegral_Ici_inv_mul_setIntegral_le_mul_le (hψ : Measurable ψ)
    (hre : ∀ z, 0 ≤ (ψ z).re) (hν : HasFiniteOneEnergy ψ ν) {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Ici 1)) (hf_pos : ∀ x ≥ 1, 0 < f x) {N : ℝ} (hN : 1 ≤ N) :
    ∫ lam in Ici N, (lam * f lam)⁻¹ *
      ∫ z in {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)},
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2 ≤
      ((f N)⁻¹ + Real.pi) * oneEnergy ψ ν := by
  have hC : 0 ≤ (f N)⁻¹ + Real.pi := by have := hf_pos N hN; positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (oneEnergy_nonneg hre ν)),
    ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ici_inv_mul_setIntegral_le_mul hψ hre hν hf_mono hf_pos hN)
      ((ae_restrict_iff' measurableSet_Ici).mpr (.of_forall fun lam hlam ↦ by
        have := hf_pos lam (hN.trans hlam); have : 0 ≤ lam := zero_le_one.trans (hN.trans hlam)
        exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))),
    ENNReal.ofReal_mul hC, oneEnergy_def, ofReal_integral_eq_lintegral_ofReal hν.integrable
      (.of_forall fun z ↦ mul_nonneg (div_nonneg (realPartA_pos (hre z)).le (sq_nonneg _))
        (sq_nonneg _))]
  exact lintegral_Ici_inv_mul_setIntegral_le_mul_le hψ hre hν hf_mono hf_pos hN

/-- High-ratio characterization of Rao's energy criterion under
`HasBoundedRaoTruncatedFunctional ψ` for monotone positive $f$ on $[1, \infty)$ with
$\int_N^\infty (\lambda f(\lambda))^{-1}\,d\lambda = \infty$ ($N \ge 1$). -/
theorem satisfiesRaoEnergyCriterion_iff_tendsto_gt_mul_of_hasBounded (hψ : Measurable ψ)
    (hbdd : HasBoundedRaoTruncatedFunctional ψ) {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Ici 1))
    (hf_pos : ∀ x ≥ 1, 0 < f x) {N : ℝ} (hN : 1 ≤ N)
    (hnotint : ¬ IntegrableOn (fun lam ↦ (lam * f lam)⁻¹) (Ici N) volume) :
    SatisfiesRaoEnergyCriterion ψ ↔
      ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), HasFiniteOneEnergy ψ ν →
        Tendsto (fun lam ↦ ∫ z in {z | realPartA ψ z * f (realPartA ψ z) < absOneAddPsiB ψ z},
            lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) atTop (𝓝 0) := by
  set S_low : Set (EuclideanSpace ℝ (Fin d)) :=
    {z | absOneAddPsiB ψ z ≤ realPartA ψ z * f (realPartA ψ z)}
  have hS_meas := measurableSet_lowRatio hψ hbdd.1 hf_mono
  have hcompl : S_lowᶜ = {z | realPartA ψ z * f (realPartA ψ z) < absOneAddPsiB ψ z} := by
    ext z; simp [S_low, not_le]
  constructor
  · intro hRao ν hν
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hRao.2 ν hν)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
          exact integral_nonneg fun _ ↦ by positivity)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
          exact setIntegral_le_integral (hν.integrable_raoIntegrand hψ hRao.1 hlam)
            (.of_forall fun _ ↦ by positivity))
  · intro hhigh; refine ⟨hbdd.1, fun ν hν ↦ ?_⟩
    obtain ⟨L, hL⟩ := hbdd.2 ν hν; suffices L = 0 by simpa [this] using hL
    have hlow_tend : Tendsto (fun lam ↦ ∫ z in S_low,
        lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun ν z‖ ^ 2) atTop (𝓝 L) := by
      refine (sub_zero L ▸ hL.sub (hhigh ν hν)).congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
      have hadd := integral_add_compl hS_meas (hν.integrable_raoIntegrand hψ hbdd.1 hlam)
      rw [hcompl] at hadd; rw [raoFunctionalC_def, ← hadd, add_sub_cancel_right]
    have hL_nonneg : 0 ≤ L := ge_of_tendsto hlow_tend
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
          exact integral_nonneg fun _ ↦ by positivity)
    by_contra hL_ne; have hL_pos := lt_of_le_of_ne hL_nonneg (Ne.symm hL_ne)
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
      (hlow_tend.eventually (lt_mem_nhds (half_lt_self hL_pos)))
    let M := max N M₀; have hNM : N ≤ M := le_max_left N M₀
    have hint_prod := integrableOn_Ici_inv_mul_setIntegral_le_mul hψ hbdd.1 hν hf_mono hf_pos hN
    have hint_tail : IntegrableOn (fun lam ↦ (lam * f lam)⁻¹) (Ici M) volume := by
      refine ((hint_prod.mono_set (Ici_subset_Ici.mpr hNM)).const_mul (2 / L)).mono'
        (aestronglyMeasurable_inv_mul_on hf_mono measurableSet_Ici
          (Ici_subset_Ici.mpr (hN.trans hNM)))
        ((ae_restrict_iff' measurableSet_Ici).mpr (.of_forall fun lam hlam ↦ ?_))
      have := hf_pos lam (hN.trans (hNM.trans hlam)); have : 1 ≤ lam := hN.trans (hNM.trans hlam)
      have hc := (hM₀ lam ((le_max_right N M₀).trans hlam)).le
      rw [Real.norm_of_nonneg (by positivity)]
      calc (lam * f lam)⁻¹ = (2 / L) * ((lam * f lam)⁻¹ * (L / 2)) := by
            have : L ≠ 0 := hL_pos.ne'; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
            (by positivity)
    have hint_head : IntegrableOn (fun lam ↦ (lam * f lam)⁻¹) (Ico N M) volume := by
      have : IsFiniteMeasure (volume.restrict (Ico N M)) := ⟨by simp⟩
      refine (integrable_const ((N * f N)⁻¹)).mono'
        (aestronglyMeasurable_inv_mul_on hf_mono measurableSet_Ico fun _ hx ↦ hN.trans hx.1)
        ((ae_restrict_iff' measurableSet_Ico).mpr (.of_forall fun lam hlam ↦ ?_))
      have hlam1 := hN.trans hlam.1; have hfN := hf_pos N hN
      rw [Real.norm_of_nonneg (by have := hf_pos lam hlam1; positivity)]
      exact inv_anti₀ (mul_pos (zero_lt_one.trans_le hN) hfN)
        (mul_le_mul hlam.1 (hf_mono hN hlam1 hlam.1) hfN.le (zero_le_one.trans hlam1))
    exact hnotint ((hint_head.union hint_tail).mono_set fun lam hlam ↦
      if h : lam < M then Or.inl ⟨hlam, h⟩ else Or.inr (not_lt.mp h))

/-- Kanda–Forst condition: $\mathrm{Re}(\psi) \ge 0$ and
$\exists M > 0, \forall z, |\mathrm{Im}\,\psi(z)| \le M A_\psi(z)$. -/
def SatisfiesKandaForstCondition {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ z, 0 ≤ (ψ z).re) ∧ ∃ M > 0, ∀ z, |(ψ z).im| ≤ M * realPartA ψ z

@[simp, grind =] theorem satisfiesKandaForstCondition_iff (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesKandaForstCondition ψ ↔
      (∀ z, 0 ≤ (ψ z).re) ∧ ∃ M > 0, ∀ z, |(ψ z).im| ≤ M * realPartA ψ z := Iff.rfl

/-- Rao's generalized sectorial condition: $\mathrm{Re}(\psi) \ge 0$ and monotone positive $f$ on
$[1, \infty)$ with $\int_N^\infty (\lambda f(\lambda))^{-1}\,d\lambda = \infty$ and
$|\mathrm{Im}\,\psi(z)| \le A_\psi(z) f(A_\psi(z))$. -/
def SatisfiesRaoCondition {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  (∀ z, 0 ≤ (ψ z).re) ∧
    ∃ f : ℝ → ℝ, MonotoneOn f (Ici 1) ∧ (∀ x ≥ 1, 0 < f x) ∧
      (∀ N ≥ 1, ¬ IntegrableOn (fun lam ↦ (lam * f lam)⁻¹) (Ici N) volume) ∧
      ∀ z, |(ψ z).im| ≤ realPartA ψ z * f (realPartA ψ z)

@[simp, grind =] theorem satisfiesRaoCondition_iff (ψ : EuclideanSpace ℝ (Fin d) → ℂ) :
    SatisfiesRaoCondition ψ ↔ (∀ z, 0 ≤ (ψ z).re) ∧
      ∃ f : ℝ → ℝ, MonotoneOn f (Ici 1) ∧ (∀ x ≥ 1, 0 < f x) ∧
        (∀ N ≥ 1, ¬ IntegrableOn (fun lam ↦ (lam * f lam)⁻¹) (Ici N) volume) ∧
        ∀ z, |(ψ z).im| ≤ realPartA ψ z * f (realPartA ψ z) := Iff.rfl

/-- The Kanda–Forst condition implies Rao's condition via a constant test function. -/
theorem SatisfiesKandaForstCondition.satisfiesRaoCondition
    (hKF : SatisfiesKandaForstCondition ψ) : SatisfiesRaoCondition ψ := by
  obtain ⟨hre, M, hM, hbound⟩ := hKF
  refine ⟨hre, fun _ ↦ M, monotoneOn_const, fun _ _ ↦ hM, fun N _ hint ↦ ?_,
    fun z ↦ by simpa [mul_comm] using hbound z⟩
  exact not_integrableOn_Ici_inv ((hint.const_mul M).congr (.of_forall fun lam ↦ by
    dsimp only; rw [mul_inv, ← mul_assoc, mul_comm M lam⁻¹, mul_assoc, mul_inv_cancel₀ hM.ne',
      mul_one]))

/-- Rao's sectorial condition implies Rao's energy criterion whenever
`HasBoundedRaoTruncatedFunctional ψ` holds. -/
theorem SatisfiesRaoCondition.satisfiesRaoEnergyCriterion_of_hasBounded
    (hRao : SatisfiesRaoCondition ψ) (hψ : Measurable ψ)
    (hbdd : HasBoundedRaoTruncatedFunctional ψ) : SatisfiesRaoEnergyCriterion ψ := by
  obtain ⟨hre, f, hf_mono, hf_pos, hf_notint, hbound⟩ := hRao
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (1 + f x ^ 2)
  have hg_mono : MonotoneOn g (Ici 1) := fun x hx y hy hxy ↦
    Real.sqrt_le_sqrt (by have := (hf_pos x hx).le; have := hf_mono hx hy hxy; nlinarith)
  have hg_pos : ∀ x ≥ 1, 0 < g x := fun x _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hg_notint : ¬ IntegrableOn (fun lam ↦ (lam * g lam)⁻¹) (Ici 1) volume := by
    intro hint; have hf1 := hf_pos 1 le_rfl; have hC : 0 < (f 1)⁻¹ + 1 := by positivity
    refine hf_notint 1 le_rfl ((hint.const_mul ((f 1)⁻¹ + 1)).mono'
      (aestronglyMeasurable_inv_mul_on hf_mono measurableSet_Ici Subset.rfl)
      ((ae_restrict_iff' measurableSet_Ici).mpr (.of_forall fun lam hlam ↦ ?_)))
    have hlam_pos := zero_lt_one.trans_le hlam; have hflam := hf_pos lam hlam
    have hglam := hg_pos lam hlam
    have hg_le : g lam ≤ 1 + f lam := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    have h1_le : 1 ≤ (f 1)⁻¹ * f lam := (inv_mul_cancel₀ hf1.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (hf_mono le_rfl hlam hlam) (by positivity))
    rw [Real.norm_of_nonneg (by positivity)]
    have hne1 : (f 1)⁻¹ + 1 ≠ 0 := hC.ne'
    have hne2 : lam * f lam ≠ 0 := (mul_pos hlam_pos hflam).ne'
    calc (lam * f lam)⁻¹ = ((f 1)⁻¹ + 1) * (((f 1)⁻¹ + 1) * (lam * f lam))⁻¹ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hlam_pos hglam) (by nlinarith)) hC.le
  refine (
    satisfiesRaoEnergyCriterion_iff_tendsto_gt_mul_of_hasBounded
      hψ hbdd hg_mono hg_pos le_rfl hg_notint).mpr fun ν _ ↦ ?_
  have hempty : {z | realPartA ψ z * g (realPartA ψ z) < absOneAddPsiB ψ z} = ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
    have hA_pos := realPartA_pos (hre z); have hB : 0 ≤ absOneAddPsiB ψ z := norm_nonneg _
    have hAg := mul_nonneg hA_pos.le (Real.sqrt_nonneg (1 + f (realPartA ψ z) ^ 2))
    have him_sq : (ψ z).im ^ 2 ≤ (realPartA ψ z * f (realPartA ψ z)) ^ 2 := by
      rw [← sq_abs]
      exact sq_le_sq.mpr (by
        rw [abs_abs, abs_of_nonneg (mul_nonneg hA_pos.le (hf_pos _ (one_le_realPartA (hre z))).le)]
        exact hbound z)
    nlinarith [sq_absOneAddPsiB_eq ψ z, mul_pow (realPartA ψ z) (g (realPartA ψ z)) 2,
      Real.sq_sqrt (show 0 ≤ 1 + f (realPartA ψ z) ^ 2 by positivity)]
  rw [hempty]; simp

/-- Unconditional Kanda–Forst energy criterion by dominated convergence. -/
theorem SatisfiesKandaForstCondition.satisfiesRaoEnergyCriterion
    (hKF : SatisfiesKandaForstCondition ψ) (hψ : Measurable ψ) :
    SatisfiesRaoEnergyCriterion ψ := by
  obtain ⟨hre, M, hM, hbound⟩ := hKF
  refine ⟨hre, fun ν hν ↦ ?_⟩
  rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ (Fin d), (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ((1 + M) / 2) * (realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun ν z‖ ^ 2))
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
        exact (hν.integrable_raoIntegrand hψ hre hlam).aestronglyMeasurable)
    ?_ (hν.integrable.const_mul _) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
    refine .of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hB_pos := absOneAddPsiB_pos (hre z)
    have hB_le : absOneAddPsiB ψ z ≤ (1 + M) * realPartA ψ z := by
      linarith [absOneAddPsiB_le_realPartA_add_abs_im (hre z), hbound z]
    calc lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2)
        ≤ absOneAddPsiB ψ z / (2 * absOneAddPsiB ψ z ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg (lam - absOneAddPsiB ψ z)]
      _ ≤ (1 + M) / 2 * (realPartA ψ z / absOneAddPsiB ψ z ^ 2) :=
          (div_le_div_of_nonneg_right hB_le (by positivity)).trans_eq (by ring)
  · refine .of_forall fun z ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul, id_eq] using
        (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).mul_const (‖charFun ν z‖ ^ 2))
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam; positivity) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_left hlam.le (sq_pos_of_pos hlam)
      (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (by field_simp)) (sq_nonneg _)

/-- Kanda–Forst implies Rao's energy criterion via Rao's condition under boundedness. -/
theorem SatisfiesKandaForstCondition.satisfiesRaoEnergyCriterion_of_hasBounded
    (hKF : SatisfiesKandaForstCondition ψ) (hψ : Measurable ψ)
    (hbdd : HasBoundedRaoTruncatedFunctional ψ) : SatisfiesRaoEnergyCriterion ψ :=
  hKF.satisfiesRaoCondition.satisfiesRaoEnergyCriterion_of_hasBounded hψ hbdd

/-! ### Positive and negative witnesses -/

/-- The zero symbol satisfies the Kanda–Forst condition. -/
theorem satisfiesKandaForstCondition_zero :
    SatisfiesKandaForstCondition (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) :=
  ⟨fun _ ↦ le_rfl, 1, zero_lt_one, fun _ ↦ by simp [realPartA_apply]⟩

/-- The quadratic symbol $\psi(z) = \|z\|^2$ satisfies the Kanda–Forst condition. -/
theorem satisfiesKandaForstCondition_norm_sq :
    SatisfiesKandaForstCondition (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  ⟨fun _ ↦ by simp only [Complex.ofReal_re]; positivity, 1, zero_lt_one, fun _ ↦ by
    simp only [Complex.ofReal_im, abs_zero, one_mul, realPartA_apply, Complex.ofReal_re]
    positivity⟩

/-- The quadratic symbol $\psi(z) = \|z\|^2$ satisfies Rao's condition. -/
theorem satisfiesRaoCondition_norm_sq :
    SatisfiesRaoCondition (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  satisfiesKandaForstCondition_norm_sq.satisfiesRaoCondition

/-- The zero symbol satisfies Rao's energy criterion. -/
theorem satisfiesRaoEnergyCriterion_zero :
    SatisfiesRaoEnergyCriterion (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℂ)) :=
  satisfiesKandaForstCondition_zero.satisfiesRaoEnergyCriterion measurable_const

/-- The quadratic symbol $\psi(z) = \|z\|^2$ satisfies Rao's energy criterion. -/
theorem satisfiesRaoEnergyCriterion_norm_sq :
    SatisfiesRaoEnergyCriterion (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  satisfiesKandaForstCondition_norm_sq.satisfiesRaoEnergyCriterion (by fun_prop)

/-- The quadratic symbol $\psi(z) = \|z\|^2$ satisfies `HasBoundedRaoTruncatedFunctional`. -/
theorem hasBoundedRaoTruncatedFunctional_norm_sq :
    HasBoundedRaoTruncatedFunctional (fun z : EuclideanSpace ℝ (Fin d) ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  satisfiesRaoEnergyCriterion_norm_sq.hasBoundedRaoTruncatedFunctional

/-- Negative witness: the constant symbol $-1$ fails `HasBoundedRaoTruncatedFunctional`. -/
theorem not_hasBoundedRaoTruncatedFunctional_neg_one :
    ¬ HasBoundedRaoTruncatedFunctional (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℂ)) := by
  intro h; have := h.1 0; norm_num at this

/-- Negative witness: the constant symbol $-1$ fails `SatisfiesRaoEnergyCriterion`. -/
theorem not_satisfiesRaoEnergyCriterion_neg_one :
    ¬ SatisfiesRaoEnergyCriterion (fun _ : EuclideanSpace ℝ (Fin d) ↦ (-1 : ℂ)) :=
  fun h ↦ not_hasBoundedRaoTruncatedFunctional_neg_one h.hasBoundedRaoTruncatedFunctional

private noncomputable def finOneLinearIsometryEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun z := z 0
  invFun t := EuclideanSpace.single 0 t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; fin_cases i; simp
  right_inv t := by simp
  norm_map' z := by change |z 0| = ‖z‖; simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Negative witness ($\mathrm{Re}(\psi) = 0$): $\psi(z) = i z_0$ fails Rao's condition. -/
theorem not_satisfiesRaoCondition_unitDrift :
    ¬ SatisfiesRaoCondition (fun z : EuclideanSpace ℝ (Fin 1) ↦ Complex.I * (z 0 : ℂ)) := by
  rintro ⟨_, f, _, hf_pos, _, hbound⟩
  have h := hbound (EuclideanSpace.single 0 (f 1 + 1))
  have hcoord : (EuclideanSpace.single (0 : Fin 1) (f 1 + 1)).ofLp 0 = f 1 + 1 := by simp
  simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
    Complex.ofReal_re, one_mul, zero_add, realPartA_apply, Complex.mul_re, sub_zero,
    hcoord, zero_mul, add_zero, one_mul] at h
  have hf1 := hf_pos 1 le_rfl; rw [abs_of_nonneg (by linarith)] at h; linarith

/-- Negative witness ($\mathrm{Re}(\psi) = 0$): $\psi(z) = i z_0$ fails Kanda–Forst. -/
theorem not_satisfiesKandaForstCondition_unitDrift :
    ¬ SatisfiesKandaForstCondition (fun z : EuclideanSpace ℝ (Fin 1) ↦ Complex.I * (z 0 : ℂ)) :=
  fun h ↦ not_satisfiesRaoCondition_unitDrift h.satisfiesRaoCondition

/-- Negative witness ($\mathrm{Re}(\psi) = 0$): $\psi(z) = i z_0$ fails Rao's energy criterion. -/
theorem not_satisfiesRaoEnergyCriterion_unitDrift :
    ¬ SatisfiesRaoEnergyCriterion (fun z : EuclideanSpace ℝ (Fin 1) ↦ Complex.I * (z 0 : ℂ)) := by
  let ψ : EuclideanSpace ℝ (Fin 1) → ℂ := fun z ↦ Complex.I * (z 0 : ℂ)
  have hmp : MeasurePreserving finOneLinearIsometryEquiv.toMeasurableEquiv volume volume :=
    finOneLinearIsometryEquiv.measurePreserving
  have hB_sq : ∀ z : EuclideanSpace ℝ (Fin 1), absOneAddPsiB ψ z ^ 2 = 1 + (z 0) ^ 2 := fun z ↦ by
    rw [sq_absOneAddPsiB_eq]; simp [ψ, realPartA_apply]
  have hν : HasFiniteOneEnergy ψ (Measure.dirac 0) := by
    refine ⟨inferInstance, ((hmp.integrable_comp_emb
      finOneLinearIsometryEquiv.toMeasurableEquiv.measurableEmbedding).mpr
      integrable_inv_one_add_sq).congr (.of_forall fun z ↦ ?_)⟩
    change (1 + z 0 ^ 2)⁻¹ =
      realPartA ψ z / absOneAddPsiB ψ z ^ 2 * ‖charFun (Measure.dirac 0) z‖ ^ 2
    rw [hB_sq z, charFun_dirac]; simp [ψ, realPartA_apply]
  intro hRao
  have heval : ∀ lam : ℝ, 1 ≤ lam → Real.pi / 2 ≤ raoFunctionalC ψ (Measure.dirac 0) lam := by
    intro lam hlam
    have hr_pos : 0 < Real.sqrt (lam ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
    have hr_sq : Real.sqrt (lam ^ 2 + 1) ^ 2 = lam ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hcalc : raoFunctionalC ψ (Measure.dirac 0) lam =
        lam * Real.pi / Real.sqrt (lam ^ 2 + 1) := by
      have hrew : (fun z : EuclideanSpace ℝ (Fin 1) ↦
            lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun (Measure.dirac 0) z‖ ^ 2) =
          fun z ↦ lam / (lam ^ 2 + 1) * (1 + ((Real.sqrt (lam ^ 2 + 1))⁻¹ *
            finOneLinearIsometryEquiv.toMeasurableEquiv z) ^ 2)⁻¹ := by
        ext z
        change lam / (lam ^ 2 + absOneAddPsiB ψ z ^ 2) * ‖charFun (Measure.dirac 0) z‖ ^ 2 =
          lam / (lam ^ 2 + 1) * (1 + ((Real.sqrt (lam ^ 2 + 1))⁻¹ * z 0) ^ 2)⁻¹
        rw [hB_sq z, charFun_dirac]
        simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one,
          one_pow, mul_one, mul_pow, inv_pow, hr_sq]
        have : lam ^ 2 + 1 ≠ 0 := by positivity
        have : lam ^ 2 + (1 + z 0 ^ 2) ≠ 0 := by positivity
        field_simp; ring
      rw [raoFunctionalC_def, hrew, hmp.integral_comp' (g := fun x : ℝ ↦
        lam / (lam ^ 2 + 1) * (1 + ((Real.sqrt (lam ^ 2 + 1))⁻¹ * x) ^ 2)⁻¹),
        integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hr_pos),
        div_inv_eq_mul, div_mul_eq_mul_div, div_eq_div_iff (by positivity) hr_pos.ne']
      calc lam * (Real.pi * Real.sqrt (lam ^ 2 + 1)) * Real.sqrt (lam ^ 2 + 1)
          = lam * Real.pi * Real.sqrt (lam ^ 2 + 1) ^ 2 := by ring
        _ = lam * Real.pi * (lam ^ 2 + 1) := by rw [hr_sq]
    rw [hcalc, div_le_div_iff₀ (by norm_num) hr_pos]
    have hsqrt_le : Real.sqrt (lam ^ 2 + 1) ≤ 2 * lam :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    nlinarith [Real.pi_pos]
  linarith [Real.pi_pos, ge_of_tendsto (hRao.2 (Measure.dirac 0) hν)
    (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with lam hlam; exact heval lam hlam)]

end SectorialCriteria

end ProbabilityTheory

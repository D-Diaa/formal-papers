module

public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.CollisionOperator
public import PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.MaxwellianMoments

import PaperLib.Analysis.PDE.CollisionInvariant
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Multi-Species Boltzmann $H$-Functional, Entropy Production, and Equilibrium Characterization

Multi-species Boltzmann $H$-functional, binary and $M$-species entropy dissipation functionals in
the $\sigma$-representation, entropy production and Kullback–Leibler decompositions, global
Maxwellian equilibria, the Desvillettes–Monaco–Salvarani equilibrium theorem ($d \ge 2$), and
strict entropy dissipation for unaligned two-species local Maxwellians.

## Main declarations

- Functionals & nonnegativity:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannHFunctional`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.binaryBoltzmannDissipationIntegrand`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.binaryBoltzmannEntropyDissipation`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannEntropyDissipation`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.binaryBoltzmannEntropyDissipation_nonneg`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannEntropyDissipation_nonneg`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.binaryBoltzmannEntropyDissipation_eq_zero_iff`.
- Entropy production & KL decomposition:
  `integral_kl_eq_neg_binaryBoltzmannEntropyDissipation`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_add_mul_log_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.integral_multiBoltzmannCollisionOp_same_mul_log_eq`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.sum_integral_multiBoltzmannCollisionOp_mul_log_eq`,
  `sum_integral_multiBoltzmannCollisionOp_mul_log_nonpos`.
- Equilibria & Desvillettes–Monaco–Salvarani theorem:
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.continuous_multiMaxwellian`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiMaxwellian_eq_iff`,
  `PaperLib.Analysis.PDE.MultiSpeciesBoltzmann.multiBoltzmannCollisionOp_multiMaxwellian_eq_zero`,
  `binaryBoltzmannEntropyDissipation_multiMaxwellian_eq_zero`,
  `multiBoltzmannEntropyDissipation_multiMaxwellian_eq_zero`,
  `multiBoltzmannEntropyDissipation_eq_zero_iff_exists_multiMaxwellian`,
  `integrable_binaryBoltzmannDissipationIntegrand_multiMaxwellian_of_le`,
  `integrable_binaryBoltzmannDissipationIntegrand_constBoltzmannKernel_multiMaxwellian`,
  `multiBoltzmannEntropyDissipation_constBoltzmannKernel_multiMaxwellian_pos`.
-/

public section

open Real MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev CollTriple (d : ℕ) := (Euc d × Euc d) × Euc d

private noncomputable abbrev collMeasure (d : ℕ) : Measure (CollTriple d) :=
  (volume.prod volume).prod (sphereSurfaceMeasure d)

/-! ### Section 1: Multi-Species Boltzmann $H$-Functional and Entropy Dissipation -/

/-- Multi-species Boltzmann $H$-functional $\sum_{p \in \iota} \int f_p(v) \log f_p(v) \, dv$. -/
noncomputable def multiBoltzmannHFunctional {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ := ∑ p : ι, ∫ v, f p v * Real.log (f p v)

/-- Unfolding identity for `multiBoltzmannHFunctional`. -/
theorem multiBoltzmannHFunctional_def {ι : Type*} [Fintype ι] {d : ℕ} :
    multiBoltzmannHFunctional (ι := ι) (d := d) = fun f ↦ ∑ p : ι, ∫ v, f p v * Real.log (f p v) :=
  by rfl

/-- Pointwise evaluation formula for `multiBoltzmannHFunctional`. -/
@[simp, grind =] lemma multiBoltzmannHFunctional_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannHFunctional f = ∑ p : ι, ∫ v, f p v * Real.log (f p v) := by rfl

/-- Two-species unfolding of `multiBoltzmannHFunctional` on `Fin 2`. -/
lemma multiBoltzmannHFunctional_fin_two {d : ℕ} (f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannHFunctional f =
      (∫ v, f 0 v * Real.log (f 0 v)) + ∫ v, f 1 v * Real.log (f 1 v) := by
  rw [multiBoltzmannHFunctional_apply, Fin.sum_univ_two]

/-- Binary cross-collision entropy dissipation integrand in the $\sigma$-representation. -/
noncomputable def binaryBoltzmannDissipationIntegrand {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  B (q.1.1 - q.1.2) q.2 * (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
    g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
    ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))

/-- Unfolding identity for `binaryBoltzmannDissipationIntegrand`. -/
theorem binaryBoltzmannDissipationIntegrand_def {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryBoltzmannDissipationIntegrand m₁ m₂ B f g = fun q ↦ B (q.1.1 - q.1.2) q.2 *
      (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
      ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2)) := by rfl

/-- Pointwise evaluation formula for `binaryBoltzmannDissipationIntegrand`. -/
@[simp, grind =] lemma binaryBoltzmannDissipationIntegrand_apply {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ)
    (q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :
    binaryBoltzmannDissipationIntegrand m₁ m₂ B f g q = B (q.1.1 - q.1.2) q.2 *
      (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
      ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2)) := by rfl

/-- Binary Boltzmann entropy dissipation $D_{12}(f, g)$ in the $\sigma$-representation. -/
noncomputable def binaryBoltzmannEntropyDissipation {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q, B (q.1.1 - q.1.2) q.2 * (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
    g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
    ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
    ∂((volume.prod volume).prod (sphereSurfaceMeasure d))

/-- Unfolding identity for `binaryBoltzmannEntropyDissipation`. -/
theorem binaryBoltzmannEntropyDissipation_def {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryBoltzmannEntropyDissipation m₁ m₂ B = fun f g ↦ (1 / 2 : ℝ) * ∫ q,
      B (q.1.1 - q.1.2) q.2 * (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
      ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rfl

/-- Pointwise evaluation formula for `binaryBoltzmannEntropyDissipation`. -/
@[simp, grind =] lemma binaryBoltzmannEntropyDissipation_apply {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) :
    binaryBoltzmannEntropyDissipation m₁ m₂ B f g = (1 / 2 : ℝ) * ∫ q,
      B (q.1.1 - q.1.2) q.2 * (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) - f q.1.1 * g q.1.2) * Real.log
      ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rfl

/-- Expressing `binaryBoltzmannEntropyDissipation` via `binaryBoltzmannDissipationIntegrand`. -/
lemma binaryBoltzmannEntropyDissipation_eq_half_integral {d : ℕ} (m₁ m₂ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) : binaryBoltzmannEntropyDissipation m₁ m₂ B f g =
      (1 / 2 : ℝ) * ∫ q, binaryBoltzmannDissipationIntegrand m₁ m₂ B f g q
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  simp only [binaryBoltzmannEntropyDissipation_apply, binaryBoltzmannDissipationIntegrand_apply]

/-- Multi-species Boltzmann entropy dissipation $\frac{1}{2} \sum_{p, q} D_{pq}(f_p, f_q)$. -/
noncomputable def multiBoltzmannEntropyDissipation {ι : Type*} [Fintype ι] {d : ℕ} (m : ι → ℝ)
    (B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : ι, ∑ q : ι, binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q)

/-- Unfolding identity for `multiBoltzmannEntropyDissipation`. -/
theorem multiBoltzmannEntropyDissipation_def {ι : Type*} [Fintype ι] {d : ℕ} (m : ι → ℝ)
    (B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannEntropyDissipation m B = fun f ↦ (1 / 2 : ℝ) * ∑ p : ι, ∑ q : ι,
      binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q) := by rfl

/-- Pointwise evaluation formula for `multiBoltzmannEntropyDissipation`. -/
@[simp, grind =] lemma multiBoltzmannEntropyDissipation_apply {ι : Type*} [Fintype ι] {d : ℕ}
    (m : ι → ℝ) (B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) :
    multiBoltzmannEntropyDissipation m B f = (1 / 2 : ℝ) * ∑ p : ι, ∑ q : ι,
      binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q) := by rfl

/-- Two-species unfolding of `multiBoltzmannEntropyDissipation` on `Fin 2`. -/
lemma multiBoltzmannEntropyDissipation_fin_two {d : ℕ} (m : Fin 2 → ℝ)
    (B : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ) : multiBoltzmannEntropyDissipation m B f =
      (1 / 2 : ℝ) * ((binaryBoltzmannEntropyDissipation (m 0) (m 0) (B 0 0) (f 0) (f 0) +
        binaryBoltzmannEntropyDissipation (m 0) (m 1) (B 0 1) (f 0) (f 1)) +
        (binaryBoltzmannEntropyDissipation (m 1) (m 0) (B 1 0) (f 1) (f 0) +
          binaryBoltzmannEntropyDissipation (m 1) (m 1) (B 1 1) (f 1) (f 1))) := by
  rw [multiBoltzmannEntropyDissipation_apply, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma sub_mul_log_div_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * Real.log (a / b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab); nlinarith
  · simp
  · have := Real.log_pos ((one_lt_div hb).mpr hba); nlinarith

private lemma sub_mul_log_div_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * Real.log (a / b) = 0 ↔ a = b := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso; have := Real.log_neg (div_pos ha hb) ((div_lt_one hb).mpr hab); nlinarith
  · rfl
  · exfalso; have := Real.log_pos ((one_lt_div hb).mpr hba); nlinarith

/-- Non-negativity $D_{12}(f, g) \ge 0$ of binary Boltzmann entropy dissipation. -/
theorem binaryBoltzmannEntropyDissipation_nonneg {d : ℕ} {m₁ m₂ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hB : ∀ z σ, 0 ≤ B z σ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v) :
    0 ≤ binaryBoltzmannEntropyDissipation m₁ m₂ B f g := by
  rw [binaryBoltzmannEntropyDissipation_apply]
  refine mul_nonneg (by positivity) (integral_nonneg fun q ↦ ?_); rw [mul_assoc]
  exact mul_nonneg (hB _ _) (sub_mul_log_div_nonneg (mul_pos (hf _) (hg _)) (mul_pos (hf _) (hg _)))

/-- Non-negativity $\mathcal{D}(f) \ge 0$ of multi-species Boltzmann entropy dissipation. -/
theorem multiBoltzmannEntropyDissipation_nonneg {ι : Type*} [Fintype ι] {d : ℕ} {m : ι → ℝ}
    {B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : ∀ p q z σ, 0 ≤ B p q z σ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ p v, 0 < f p v) :
    0 ≤ multiBoltzmannEntropyDissipation m B f := by
  rw [multiBoltzmannEntropyDissipation_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    binaryBoltzmannEntropyDissipation_nonneg (hB p q) (hf p) (hf q))

/-- Vanishing of `binaryBoltzmannEntropyDissipation` characterizes almost-everywhere detailed
balance $f(v'_\sigma) g(v'_{*,\sigma}) = f(v) g(v_*)$ on $\{B(v - v_*, \sigma) > 0\}$. -/
theorem binaryBoltzmannEntropyDissipation_eq_zero_iff {d : ℕ} {m₁ m₂ : ℝ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hB : ∀ z σ, 0 ≤ B z σ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (hint : Integrable (binaryBoltzmannDissipationIntegrand m₁ m₂ B f g)
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    binaryBoltzmannEntropyDissipation m₁ m₂ B f g = 0 ↔
      ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
        0 < B (q.1.1 - q.1.2) q.2 → f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
          g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2) = f q.1.1 * g q.1.2 := by
  rw [binaryBoltzmannEntropyDissipation_eq_half_integral, mul_eq_zero,
    or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0), integral_eq_zero_iff_of_nonneg (fun q ↦ by
      rw [binaryBoltzmannDissipationIntegrand_apply, mul_assoc]; exact mul_nonneg (hB _ _)
        (sub_mul_log_div_nonneg (mul_pos (hf _) (hg _)) (mul_pos (hf _) (hg _)))) hint]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.zero_apply, binaryBoltzmannDissipationIntegrand_apply, mul_assoc, mul_eq_zero,
    sub_mul_log_div_eq_zero_iff (mul_pos (hf _) (hg _)) (mul_pos (hf _) (hg _))]
  exact ⟨fun h hpos ↦ h.resolve_left hpos.ne', fun h ↦
    (eq_or_lt_of_le (hB _ _)).elim (fun h0 ↦ Or.inl h0.symm) (fun hpos ↦ Or.inr (h hpos))⟩

/-! ### Section 2: Entropy Production Identity and Kullback–Leibler Decomposition -/

private lemma multiSigmaPostVel_of_involutive {d : ℕ} {m₁ m₂ : ℝ} {q : CollTriple d}
    (hinv : multiSigmaTransform m₁ m₂ (multiSigmaTransform m₁ m₂ q) = q) :
    multiSigmaPostVel m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
        (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.1 ∧
      multiSigmaPostVelStar m₁ m₂ (multiSigmaTransform m₁ m₂ q).1.1
        (multiSigmaTransform m₁ m₂ q).1.2 (multiSigmaTransform m₁ m₂ q).2 = q.1.2 :=
  ⟨by simpa [multiSigmaTransform_apply] using congrArg (·.1.1) hinv,
   by simpa [multiSigmaTransform_apply] using congrArg (·.1.2) hinv⟩

private lemma integral_mul_log_div_eq_neg_dissipation {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ}
    (hm : m₁ + m₂ ≠ 0) {B : Euc d → Euc d → ℝ}
    (hB_trans : ∀ᵐ q ∂collMeasure d, B ((multiSigmaTransform m₁ m₂ q).1.1 -
      (multiSigmaTransform m₁ m₂ q).1.2) (multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2)
    {f g : Euc d → ℝ} (hInt : Integrable (fun q : CollTriple d ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 *
      g q.1.2 * Real.log ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
        g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))) (collMeasure d)) :
    (∫ q, B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * Real.log
        ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
          g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
      ∂collMeasure d) = -binaryBoltzmannEntropyDissipation m₁ m₂ B f g := by
  let L₀ : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * Real.log
    ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
  let L₁ : CollTriple d → ℝ := fun q ↦ -B (q.1.1 - q.1.2) q.2 *
    (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) * Real.log
    ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
  have hae : (fun q ↦ L₀ (multiSigmaTransform m₁ m₂ q)) =ᵐ[collMeasure d] L₁ := by
    filter_upwards [ae_multiSigmaTransform_involutive hd m₁ m₂ hm, hB_trans] with q hinv hBq
    obtain ⟨hv1, hv2⟩ := multiSigmaPostVel_of_involutive hinv; dsimp only [L₀, L₁]
    rw [hBq, hv1, hv2, multiSigmaTransform_apply]; dsimp only; rw [← inv_div, Real.log_inv]; ring
  have hInt_L₁ : Integrable L₁ (collMeasure d) := (((measurePreserving_multiSigmaTransform hd m₁ m₂
    hm).integrable_comp hInt.aestronglyMeasurable).mpr hInt).congr hae
  have hInt_eq : ∫ q, L₁ q ∂collMeasure d = ∫ q, L₀ q ∂collMeasure d := by
    rw [← integral_congr_ae hae, integral_multiSigmaTransform_eq hd m₁ m₂ hm L₀]
  have hdiss : binaryBoltzmannEntropyDissipation m₁ m₂ B f g =
      -(1 / 2 : ℝ) * ∫ q, (L₀ q + L₁ q) ∂collMeasure d := by
    rw [binaryBoltzmannEntropyDissipation_apply, show -(1 / 2 : ℝ) *
      ∫ q, (L₀ q + L₁ q) ∂collMeasure d = (1 / 2 : ℝ) * -∫ q, (L₀ q + L₁ q) ∂collMeasure d by ring,
      ← integral_neg]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by dsimp [L₀, L₁]; ring)
  change ∫ q, L₀ q ∂collMeasure d = _; rw [hdiss, integral_add hInt hInt_L₁, hInt_eq]; ring

private lemma integrable_sub_of_gain_loss {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {B : Euc d → Euc d → ℝ} (hB_trans : ∀ᵐ q ∂collMeasure d, B ((multiSigmaTransform m₁ m₂ q).1.1 -
      (multiSigmaTransform m₁ m₂ q).1.2) (multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2)
    {f g ψ : Euc d → ℝ}
    (hGain : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g ψ) (collMeasure d))
    (hLoss : Integrable (multiBoltzmannLossIntegrand B f g ψ) (collMeasure d)) :
    Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
      (ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) - ψ q.1.1)) (collMeasure d) := by
  let G' : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
    ψ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2)
  have hae : (fun q ↦ multiBoltzmannGainIntegrand m₁ m₂ B f g ψ
      (multiSigmaTransform m₁ m₂ q)) =ᵐ[collMeasure d] G' := by
    filter_upwards [ae_multiSigmaTransform_involutive hd m₁ m₂ hm, hB_trans] with q hinv hBq
    obtain ⟨hv1, hv2⟩ := multiSigmaPostVel_of_involutive hinv; dsimp only [G']
    rw [multiBoltzmannGainIntegrand_apply, hBq, hv1, hv2, multiSigmaTransform_apply]
  have hG' : Integrable G' (collMeasure d) := (((measurePreserving_multiSigmaTransform hd m₁ m₂
    hm).integrable_comp hGain.aestronglyMeasurable).mpr hGain).congr hae
  exact (hG'.sub hLoss).congr (Filter.Eventually.of_forall fun q ↦ by
    dsimp only [Pi.sub_apply, G']; rw [multiBoltzmannLossIntegrand_apply]; ring)

section BinaryEntropyProduction
variable {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
  {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hB_trans : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B ((multiSigmaTransform m₁ m₂ q).1.1 - (multiSigmaTransform m₁ m₂ q).1.2)
      (multiSigmaTransform m₁ m₂ q).2 = B (q.1.1 - q.1.2) q.2)
include hd hm hB_trans
/-- Kullback–Leibler (`log r - r + 1`) convexity decomposition of binary entropy dissipation. -/
theorem integral_kl_eq_neg_binaryBoltzmannEntropyDissipation
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (hInt_bfg : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hInt_log : Integrable (fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
        Real.log ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
          g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ q, B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
        (Real.log ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
            g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2)) -
          (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
            g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2) + 1)
        ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      -binaryBoltzmannEntropyDissipation m₁ m₂ B f g := by
  let P₀ : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2
  let P₁ : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 *
    (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) * g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2))
  have hae_P : (fun q ↦ P₀ (multiSigmaTransform m₁ m₂ q)) =ᵐ[collMeasure d] P₁ := by
    filter_upwards [hB_trans] with q hBq; dsimp only [P₀, P₁]; rw [hBq, multiSigmaTransform_apply]
    ring
  have hInt_P₁ : Integrable P₁ (collMeasure d) := (((measurePreserving_multiSigmaTransform hd m₁ m₂
    hm).integrable_comp hInt_bfg.aestronglyMeasurable).mpr hInt_bfg).congr hae_P
  have hInt_eq_P : ∫ q, P₁ q ∂collMeasure d = ∫ q, P₀ q ∂collMeasure d := by
    rw [← integral_congr_ae hae_P, integral_multiSigmaTransform_eq hd m₁ m₂ hm P₀]
  let L₀ : CollTriple d → ℝ := fun q ↦ P₀ q * Real.log ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2
    q.2) * g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
  have hkl_pt (q : CollTriple d) : B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
      (Real.log ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
          g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2)) -
        (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
          g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2) + 1) =
      L₀ q - P₁ q + P₀ q := by
    dsimp only [L₀, P₀, P₁]; have hdiv := mul_div_cancel₀ (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2
      q.2) * g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) (mul_pos (hf q.1.1) (hg q.1.2)).ne'
    linear_combination -B (q.1.1 - q.1.2) q.2 * hdiv
  simp_rw [hkl_pt]; have hInt_P₀ : Integrable P₀ (collMeasure d) := hInt_bfg
  have hInt_L₀ : Integrable L₀ (collMeasure d) := hInt_log
  rw [show ((volume.prod volume).prod (sphereSurfaceMeasure d)) = collMeasure d from rfl,
    show (fun q ↦ L₀ q - P₁ q + P₀ q) = (L₀ - P₁) + P₀ from rfl,
    integral_add' (hInt_L₀.sub hInt_P₁) hInt_P₀, integral_sub' hInt_L₀ hInt_P₁, hInt_eq_P,
    sub_add_cancel]
  exact integral_mul_log_div_eq_neg_dissipation hd hm hB_trans hInt_log

/-- Symmetric two-species Boltzmann entropy production identity:
$\int Q_{12}(f, g) \log f \, dv + \int Q_{21}(g, f) \log g \, dv = - D_{12}(f, g)$. -/
theorem integral_multiBoltzmannCollisionOp_add_mul_log_eq
    (hB_swap : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v) (hg : ∀ v, 0 < g v)
    (hGain₁ : Integrable (multiBoltzmannGainIntegrand m₁ m₂ B f g (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₁ : Integrable (multiBoltzmannLossIntegrand B f g (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hGain₂ : Integrable (multiBoltzmannGainIntegrand m₂ m₁ B g f (fun v ↦ Real.log (g v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss₂ : Integrable (multiBoltzmannLossIntegrand B g f (fun v ↦ Real.log (g v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m₁ m₂ B f g v * Real.log (f v)) +
        (∫ v, multiBoltzmannCollisionOp m₂ m₁ B g f v * Real.log (g v)) =
      -binaryBoltzmannEntropyDissipation m₁ m₂ B f g := by
  have hm' : m₂ + m₁ ≠ 0 := by rwa [add_comm]
  have hmp₁ := measurePreserving_multiSigmaTransform hd m₁ m₂ hm
  have hmp_s := measurePreserving_multiSigmaSwapTransform d
  have hB_trans₂ : ∀ᵐ q ∂collMeasure d,
      B ((multiSigmaTransform m₂ m₁ q).1.1 - (multiSigmaTransform m₂ m₁ q).1.2)
        (multiSigmaTransform m₂ m₁ q).2 = B (q.1.1 - q.1.2) q.2 := by
    filter_upwards [hB_swap, hmp_s.quasiMeasurePreserving.ae hB_trans,
      (hmp₁.comp hmp_s).quasiMeasurePreserving.ae hB_swap] with q h0 h1 h2
    simp only [Function.comp_apply] at h2
    have hcomm : multiSigmaTransform m₂ m₁ q =
        multiSigmaSwapTransform (multiSigmaTransform m₁ m₂ (multiSigmaSwapTransform q)) := by
      rw [← multiSigmaTransform_comp_multiSigmaSwapTransform]; simp [multiSigmaSwapTransform_apply]
    rw [hcomm, multiSigmaSwapTransform_apply]; dsimp only [Prod.fst_swap, Prod.snd_swap]
    rw [h2, h1]; simpa [multiSigmaSwapTransform_apply] using h0
  have hS₁ := integrable_sub_of_gain_loss hd hm hB_trans hGain₁ hLoss₁
  have hS₂_raw := integrable_sub_of_gain_loss hd hm' hB_trans₂ hGain₂ hLoss₂
  let S₂ : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
    (Real.log (g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) - Real.log (g q.1.2))
  have hae_S₂ : (fun q ↦ B ((multiSigmaSwapTransform q).1.1 - (multiSigmaSwapTransform q).1.2)
      (multiSigmaSwapTransform q).2 * g (multiSigmaSwapTransform q).1.1 *
      f (multiSigmaSwapTransform q).1.2 * (Real.log (g (multiSigmaPostVel m₂ m₁
        (multiSigmaSwapTransform q).1.1 (multiSigmaSwapTransform q).1.2
        (multiSigmaSwapTransform q).2)) - Real.log (g (multiSigmaSwapTransform q).1.1))) =ᵐ[
      collMeasure d] S₂ := by
    filter_upwards [hB_swap] with q hq; dsimp only [S₂]
    rw [multiSigmaSwapTransform_apply, Prod.fst_swap, Prod.snd_swap, hq, multiSigmaPostVel_swap]
    ring
  have hS₂ : Integrable S₂ (collMeasure d) :=
    ((hmp_s.integrable_comp hS₂_raw.aestronglyMeasurable).mpr hS₂_raw).congr hae_S₂
  let L₀ : CollTriple d → ℝ := fun q ↦ B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 * Real.log
    ((f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) *
      g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) / (f q.1.1 * g q.1.2))
  have hlog_eq (q : CollTriple d) : B (q.1.1 - q.1.2) q.2 * f q.1.1 * g q.1.2 *
      (Real.log (f (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2)) +
        Real.log (g (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)) -
        Real.log (f q.1.1) - Real.log (g q.1.2)) = L₀ q := by
    dsimp only [L₀]; rw [Real.log_div (mul_pos (hf _) (hg _)).ne' (mul_pos (hf _) (hg _)).ne',
      Real.log_mul (hf _).ne' (hg _).ne', Real.log_mul (hf _).ne' (hg _).ne']; ring
  have hInt_L₀ : Integrable L₀ (collMeasure d) := (hS₁.add hS₂).congr
    (Filter.Eventually.of_forall fun q ↦ by dsimp only [Pi.add_apply, S₂]; rw [← hlog_eq q]; ring)
  rw [integral_multiBoltzmannCollisionOp_add_mul_eq hd hm hB_trans hB_swap
    hGain₁ hLoss₁ hGain₂ hLoss₂]; simp_rw [hlog_eq]
  exact integral_mul_log_div_eq_neg_dissipation hd hm hB_trans hInt_L₀
end BinaryEntropyProduction

/-- Equal-species Boltzmann entropy production identity:
$\int Q_{m,m}(f, f) \log f \, dv = -\frac{1}{2} D_{m,m}(f, f)$. -/
theorem integral_multiBoltzmannCollisionOp_same_mul_log_eq {d : ℕ} (hd : 1 ≤ d) {m : ℝ}
    (hm : m ≠ 0) {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_trans : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B ((multiSigmaTransform m m q).1.1 - (multiSigmaTransform m m q).1.2)
        (multiSigmaTransform m m q).2 = B (q.1.1 - q.1.2) q.2)
    (hB_swap : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      B (q.1.2 - q.1.1) (-q.2) = B (q.1.1 - q.1.2) q.2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ v, 0 < f v)
    (hGain : Integrable (multiBoltzmannGainIntegrand m m B f f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hLoss : Integrable (multiBoltzmannLossIntegrand B f f (fun v ↦ Real.log (f v)))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    (∫ v, multiBoltzmannCollisionOp m m B f f v * Real.log (f v)) =
      -(1 / 2 : ℝ) * binaryBoltzmannEntropyDissipation m m B f f := by
  have hm2 : m + m ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  linarith [integral_multiBoltzmannCollisionOp_add_mul_log_eq hd hm2 hB_trans hB_swap
    hf hf hGain hLoss hGain hLoss]

section MultiSpeciesEntropyProduction
variable {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d) {m : ι → ℝ} (hm : ∀ p q, m p + m q ≠ 0)
  {B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  (hB_symm : ∀ p q z σ, B p q z σ = B q p z σ)
  (hB_trans : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B p q ((multiSigmaTransform (m p) (m q) r).1.1 - (multiSigmaTransform (m p) (m q) r).1.2)
      (multiSigmaTransform (m p) (m q) r).2 = B p q (r.1.1 - r.1.2) r.2)
  (hB_swap : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
    B p q (r.1.2 - r.1.1) (-r.2) = B p q (r.1.1 - r.1.2) r.2)
  {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ p v, 0 < f p v)
  (hGain : ∀ p q, Integrable (multiBoltzmannGainIntegrand (m p) (m q) (B p q)
    (f p) (f q) (fun v ↦ Real.log (f p v))) ((volume.prod volume).prod (sphereSurfaceMeasure d)))
  (hLoss : ∀ p q, Integrable (multiBoltzmannLossIntegrand (B p q)
    (f p) (f q) (fun v ↦ Real.log (f p v))) ((volume.prod volume).prod (sphereSurfaceMeasure d)))
include hd hm hB_symm hB_trans hB_swap hf hGain hLoss
/-- $M$-species Boltzmann entropy production identity:
$\sum_{p, q \in \iota} \int Q_{pq}(f_p, f_q)(v) \log f_p(v) \, dv = -\mathcal{D}(f)$. -/
theorem sum_integral_multiBoltzmannCollisionOp_mul_log_eq :
    (∑ p : ι, ∑ q : ι,
        ∫ v, multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v * Real.log (f p v)) =
      -multiBoltzmannEntropyDissipation m B f := by
  let I : ι → ι → ℝ := fun p q ↦
    ∫ v, multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v * Real.log (f p v)
  have hpair (p q : ι) : I p q + I q p =
      -binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q) := by
    dsimp only [I]; have hBeq : B q p = B p q := funext₂ (hB_symm q p)
    have hGain_qp := hGain q p; have hLoss_qp := hLoss q p; rw [hBeq] at hGain_qp hLoss_qp ⊢
    exact integral_multiBoltzmannCollisionOp_add_mul_log_eq hd (hm p q) (hB_trans p q)
      (hB_swap p q) (hf p) (hf q) (hGain p q) (hLoss p q) hGain_qp hLoss_qp
  have hdouble : (2 : ℝ) * (∑ p : ι, ∑ q : ι, I p q) =
      ∑ p : ι, ∑ q : ι, -binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q) := by
    calc (2 : ℝ) * (∑ p : ι, ∑ q : ι, I p q)
        = (∑ p : ι, ∑ q : ι, I p q) + (∑ p : ι, ∑ q : ι, I q p) := by
            rw [two_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := I)]
      _ = ∑ p : ι, ∑ q : ι, (I p q + I q p) := by simp_rw [← Finset.sum_add_distrib]
      _ = _ := by simp_rw [hpair]
  simp_rw [Finset.sum_neg_distrib] at hdouble; rw [multiBoltzmannEntropyDissipation_apply]; linarith

/-- $M$-species Boltzmann $H$-theorem inequality:
$\sum_{p, q \in \iota} \int Q_{pq}(f_p, f_q)(v) \log f_p(v) \, dv \le 0$. -/
theorem sum_integral_multiBoltzmannCollisionOp_mul_log_nonpos
    (hB_nonneg : ∀ p q z σ, 0 ≤ B p q z σ) :
    (∑ p : ι, ∑ q : ι,
      ∫ v, multiBoltzmannCollisionOp (m p) (m q) (B p q) (f p) (f q) v * Real.log (f p v)) ≤ 0 := by
  rw [sum_integral_multiBoltzmannCollisionOp_mul_log_eq hd hm hB_symm hB_trans hB_swap hf
    hGain hLoss]; linarith [multiBoltzmannEntropyDissipation_nonneg (m := m) hB_nonneg hf]
end MultiSpeciesEntropyProduction

/-! ### Section 3: Global Maxwellian Equilibria and Desvillettes–Monaco–Salvarani Theorem -/

/-- Continuity of `multiMaxwellian m n u T` on $\mathbb{R}^d$. -/
theorem continuous_multiMaxwellian {d : ℕ} (m n : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    Continuous (multiMaxwellian m n u T) := by rw [multiMaxwellian_def]; fun_prop

/-- Parameter uniqueness for strictly positive multi-species Maxwellians in dimension $d \ge 1$. -/
theorem multiMaxwellian_eq_iff {d : ℕ} (hd : 1 ≤ d) {m n₁ n₂ T₁ T₂ : ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} (hm : 0 < m) (hn₁ : 0 < n₁) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    multiMaxwellian m n₁ u₁ T₁ = multiMaxwellian m n₂ u₂ T₂ ↔ n₁ = n₂ ∧ u₁ = u₂ ∧ T₁ = T₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hn : n₁ = n₂ := (integral_multiMaxwellian hm n₁ u₁ hT₁).symm.trans
    (by rw [heq]; exact integral_multiMaxwellian hm n₂ u₂ hT₂)
  subst hn; have hu : u₁ = u₂ := smul_right_injective _ hn₁.ne' <|
    (integral_multiMaxwellian_smul_id hm n₁ u₁ hT₁).symm.trans
      (by simp_rw [heq]; exact integral_multiMaxwellian_smul_id hm n₁ u₂ hT₂)
  subst hu; have hE : (d : ℝ) * n₁ * T₁ / m = (d : ℝ) * n₁ * T₂ / m :=
    (integral_norm_sub_sq_multiMaxwellian hm n₁ u₁ hT₁).symm.trans
      (by simp_rw [heq]; exact integral_norm_sub_sq_multiMaxwellian hm n₁ u₁ hT₂)
  have hdn_ne : (d : ℝ) * n₁ ≠ 0 := (mul_pos (Nat.cast_pos.mpr (by omega)) hn₁).ne'
  refine ⟨rfl, rfl, mul_left_cancel₀ hdn_ne ?_⟩
  have := congrArg (· * m) hE; simpa [div_mul_cancel₀ _ hm.ne', mul_assoc] using this

/-- Pointwise vanishing $Q_{12}(M_{m_1, n_1, u, T}, M_{m_2, n_2, u, T}) = 0$ for $m_1 + m_2 \neq 0$.
-/
theorem multiBoltzmannCollisionOp_multiMaxwellian_eq_zero {d : ℕ} {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (n₁ n₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    multiBoltzmannCollisionOp m₁ m₂ B (multiMaxwellian m₁ n₁ u T)
      (multiMaxwellian m₂ n₂ u T) v = 0 := by
  rw [multiBoltzmannCollisionOp_apply, multiBoltzmannGainOp_apply, multiBoltzmannLossOp_apply]
  simp_rw [boltzmannAngularIntegral_apply]; have hinner (vStar : Euc d) :
      (∫ σ, B (v - vStar) σ * multiMaxwellian m₁ n₁ u T (multiSigmaPostVel m₁ m₂ v vStar σ) *
          multiMaxwellian m₂ n₂ u T (multiSigmaPostVelStar m₁ m₂ v vStar σ)
          ∂sphereSurfaceMeasure d) = multiMaxwellian m₁ n₁ u T v *
        ((∫ σ, B (v - vStar) σ ∂sphereSurfaceMeasure d) * multiMaxwellian m₂ n₂ u T vStar) := by
    rw [← integral_mul_const, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with σ hσ
    rw [mul_assoc, multiMaxwellian_mul_multiSigmaPostVel_eq m₁ m₂ hm n₁ n₂ u T v vStar hσ]; ring
  simp_rw [hinner, integral_const_mul, sub_self]

/-- Vanishing of binary entropy dissipation at equal-velocity, equal-temperature Maxwellians. -/
theorem binaryBoltzmannEntropyDissipation_multiMaxwellian_eq_zero {d : ℕ} {m₁ m₂ : ℝ}
    (hm : m₁ + m₂ ≠ 0) (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (n₁ n₂ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    binaryBoltzmannEntropyDissipation m₁ m₂ B (multiMaxwellian m₁ n₁ u T)
      (multiMaxwellian m₂ n₂ u T) = 0 := by
  rw [binaryBoltzmannEntropyDissipation_eq_half_integral]
  suffices h0 : (∫ q, binaryBoltzmannDissipationIntegrand m₁ m₂ B (multiMaxwellian m₁ n₁ u T)
      (multiMaxwellian m₂ n₂ u T) q ∂collMeasure d) = 0 by rw [h0, mul_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hσ
  simp only [Pi.zero_apply, binaryBoltzmannDissipationIntegrand_apply,
    multiMaxwellian_mul_multiSigmaPostVel_eq m₁ m₂ hm n₁ n₂ u T q.1.1 q.1.2 hσ, sub_self,
    mul_zero, zero_mul]

/-- Vanishing of multi-species entropy dissipation at any global Maxwellian mixture ($m_p > 0$). -/
theorem multiBoltzmannEntropyDissipation_multiMaxwellian_eq_zero {ι : Type*} [Fintype ι] {d : ℕ}
    {m : ι → ℝ} (hm : ∀ p, 0 < m p)
    (B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ι → ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    multiBoltzmannEntropyDissipation m B (fun p ↦ multiMaxwellian (m p) (n p) u T) = 0 := by
  rw [multiBoltzmannEntropyDissipation_apply]
  suffices h0 : (∑ p : ι, ∑ q : ι, binaryBoltzmannEntropyDissipation (m p) (m q) (B p q)
      (multiMaxwellian (m p) (n p) u T) (multiMaxwellian (m q) (n q) u T)) = 0 by rw [h0, mul_zero]
  exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦
    binaryBoltzmannEntropyDissipation_multiMaxwellian_eq_zero (add_pos (hm p) (hm q)).ne'
      (B p q) (n p) (n q) u T

private lemma continuous_multiSigmaPostVel_pair {d : ℕ} (m₁ m₂ : ℝ) :
    Continuous (fun r : CollTriple d ↦ multiSigmaPostVel m₁ m₂ r.1.1 r.1.2 r.2) ∧
      Continuous (fun r : CollTriple d ↦ multiSigmaPostVelStar m₁ m₂ r.1.1 r.1.2 r.2) := by
  constructor <;> (simp only [multiSigmaPostVel_apply, multiSigmaPostVelStar_apply,
    collCenterOfMass_def]; fun_prop)

private lemma pointwise_omega_detailed_balance_of_ae {d : ℕ} {m₁ m₂ : ℝ} (hm : m₁ + m₂ ≠ 0)
    {f g : Euc d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hae : ∀ᵐ r ∂collMeasure d, f (multiSigmaPostVel m₁ m₂ r.1.1 r.1.2 r.2) *
      g (multiSigmaPostVelStar m₁ m₂ r.1.1 r.1.2 r.2) = f r.1.1 * g r.1.2)
    (v vStar : Euc d) {ω : Euc d} (hω : ‖ω‖ = 1) :
    f (multiElasticPostVel m₁ m₂ v vStar ω) * g (multiElasticPostVelStar m₁ m₂ v vStar ω) =
      f v * g vStar := by
  by_cases hvv : v = vStar
  · subst hvv; simp [multiElasticPostVel_apply, multiElasticPostVelStar_apply]
  · rw [multiElasticPostVel_eq_multiSigmaPostVel m₁ m₂ hm v vStar hvv ω,
      multiElasticPostVelStar_eq_multiSigmaPostVelStar m₁ m₂ hm v vStar hvv ω]
    let ν : Measure ((Euc d × Euc d) × KineticTransport.UnitSphere d) :=
      (volume.prod volume).prod (KineticTransport.sphereMeasure d)
    let emb : _ → CollTriple d := Prod.map id (Subtype.val : KineticTransport.UnitSphere d → _)
    have hmap : ν.map emb = collMeasure d := by
      dsimp only [ν, emb, collMeasure]; rw [← Measure.map_prod_map _ _ measurable_id
        measurable_subtype_coe, Measure.map_id, sphereSurfaceMeasure_eq_map_sphereMeasure d]
    obtain ⟨hp1_cont, hp2_cont⟩ := continuous_multiSigmaPostVel_pair (d := d) m₁ m₂
    let L : CollTriple d → ℝ := fun r ↦
      f (multiSigmaPostVel m₁ m₂ r.1.1 r.1.2 r.2) * g (multiSigmaPostVelStar m₁ m₂ r.1.1 r.1.2 r.2)
    let R : CollTriple d → ℝ := fun r ↦ f r.1.1 * g r.1.2
    have hL_cont : Continuous L := (hf.comp hp1_cont).mul (hg.comp hp2_cont)
    have hR_cont : Continuous R := (hf.comp continuous_fst.fst).mul (hg.comp continuous_fst.snd)
    have hae_ν : (L ∘ emb) =ᵐ[ν] (R ∘ emb) := (ae_map_iff
      (measurable_id.prodMap measurable_subtype_coe).aemeasurable
      (isClosed_eq hL_cont hR_cont).measurableSet).mp (hmap.symm ▸ hae)
    have heq := (Continuous.ae_eq_iff_eq ν (hL_cont.comp (continuous_id.prodMap
      continuous_subtype_val)) (hR_cont.comp (continuous_id.prodMap
        continuous_subtype_val))).mp hae_ν
    exact congrFun heq
      ((v, vStar), ⟨_, mem_sphere_zero_iff_norm.mpr (norm_collSigmaOfOmega v vStar hvv hω)⟩)

private lemma neg_quad_coeff_of_integrable_exp {d : ℕ} (hd : 1 ≤ d) {a c : ℝ} {b : Euc d}
    (hint : Integrable (fun v : Euc d ↦ Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2)) volume) :
    c < 0 := by
  by_contra hc_not; have hc : 0 ≤ c := le_of_not_gt hc_not
  let F : Euc d → ℝ := fun v ↦ Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2)
  have hle (v : Euc d) : Real.exp a ≤ F v + F (-v) := by
    have hsq : 0 ≤ c * ‖v‖ ^ 2 := mul_nonneg hc (sq_nonneg _)
    rcases le_or_gt 0 (inner ℝ b v) with hbv | hbv
    · linarith [Real.exp_le_exp.mpr (show a ≤ a + inner ℝ b v + c * ‖v‖ ^ 2 by linarith),
        Real.exp_pos (a + inner ℝ b (-v) + c * ‖-v‖ ^ 2)]
    · have hexp : Real.exp a ≤ F (-v) := by
        dsimp only [F]; rw [inner_neg_right, norm_neg]; exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (a + inner ℝ b v + c * ‖v‖ ^ 2)]
  have hconst_int : Integrable (fun _ : Euc d ↦ Real.exp a) volume :=
    (hint.add hint.comp_neg).mono' measurable_const.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos a).le]; exact hle v)
  rcases integrable_const_iff.mp hconst_int with hexp0 | hfin
  · exact (Real.exp_ne_zero a) hexp0
  · have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have he := hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ, volume_pi, Measure.pi_univ] at he
    simp only [Real.volume_univ, Finset.prod_const, Finset.card_fin,
      ENNReal.top_pow (by omega : d ≠ 0)] at he
    exact (@measure_lt_top _ _ (volume : Measure (Euc d)) hfin Set.univ).ne he

private lemma exists_multiMaxwellian_of_exp_quadratic {d : ℕ} {m : ℝ} (hm : 0 < m)
    {f : Euc d → ℝ} {a c : ℝ} {b : Euc d} (hc : c < 0)
    (hf : ∀ v, f v = Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2)) :
    ∃ (u : Euc d) (T n : ℝ), 0 < T ∧ 0 < n ∧ f = multiMaxwellian m n u T := by
  let T : ℝ := m / (-2 * c); have hT : 0 < T := div_pos hm (by linarith)
  let u : Euc d := (-2 * c)⁻¹ • b
  let n : ℝ := Real.exp (a - c * ‖u‖ ^ 2) / (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2)
  refine ⟨u, T, n, hT, by dsimp only [n]; positivity, funext fun v ↦ ?_⟩
  rw [hf v, multiMaxwellian_apply]
  have hpref_pos : 0 < (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2) := by positivity
  have hcT : -(m / (2 * T)) = c := by dsimp only [T]; field_simp [hm.ne', hc.ne]
  have hquad : a + inner ℝ b v + c * ‖v‖ ^ 2 = (a - c * ‖u‖ ^ 2) + c * ‖v - u‖ ^ 2 := by
    rw [norm_sub_sq_real]; have : 2 * c * inner ℝ v u = -inner ℝ b v := by
      dsimp only [u]; rw [real_inner_smul_right, real_inner_comm]; field_simp [hc.ne]
    linarith
  dsimp only [n]; rw [div_mul_cancel₀ _ hpref_pos.ne', hcT, ← Real.exp_add, hquad]

private lemma eq_params_of_cross_detailed_balance {d : ℕ} (hd : 1 ≤ d)
    {m₁ m₂ n₁ n₂ T₁ T₂ : ℝ} {u₁ u₂ : Euc d}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hdb : ∀ v vStar : Euc d, ∀ {ω : Euc d}, ‖ω‖ = 1 →
      multiMaxwellian m₁ n₁ u₁ T₁ (multiElasticPostVel m₁ m₂ v vStar ω) *
        multiMaxwellian m₂ n₂ u₂ T₂ (multiElasticPostVelStar m₁ m₂ v vStar ω) =
        multiMaxwellian m₁ n₁ u₁ T₁ v * multiMaxwellian m₂ n₂ u₂ T₂ vStar) :
    u₁ = u₂ ∧ T₁ = T₂ := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  set α₁ : ℝ := m₁ / (2 * T₁); set α₂ : ℝ := m₂ / (2 * T₂)
  have hquad (v vStar : Euc d) {ω : Euc d} (hω : ‖ω‖ = 1) :
      α₁ * ‖multiElasticPostVel m₁ m₂ v vStar ω - u₁‖ ^ 2 +
        α₂ * ‖multiElasticPostVelStar m₁ m₂ v vStar ω - u₂‖ ^ 2 =
      α₁ * ‖v - u₁‖ ^ 2 + α₂ * ‖vStar - u₂‖ ^ 2 := by
    let C := n₁ * (m₁ / (2 * Real.pi * T₁)) ^ ((d : ℝ) / 2) *
      (n₂ * (m₂ / (2 * Real.pi * T₂)) ^ ((d : ℝ) / 2))
    have hC : 0 < C := by dsimp only [C]; positivity
    have hmul := hdb v vStar hω; simp only [multiMaxwellian_apply] at hmul
    have hexp_eq : Real.exp (-α₁ * ‖multiElasticPostVel m₁ m₂ v vStar ω - u₁‖ ^ 2 +
          -α₂ * ‖multiElasticPostVelStar m₁ m₂ v vStar ω - u₂‖ ^ 2) =
        Real.exp (-α₁ * ‖v - u₁‖ ^ 2 + -α₂ * ‖vStar - u₂‖ ^ 2) := by
      rw [Real.exp_add, Real.exp_add]
      exact mul_left_cancel₀ hC.ne' (by dsimp only [C, α₁, α₂] at hmul ⊢; linarith)
    linarith [Real.exp_injective hexp_eq]
  have hlin {ω : Euc d} (hω : ‖ω‖ = 1) (s : ℝ) :
      (4 / (m₁ + m₂)) * (α₂ * m₁ - α₁ * m₂) * (s + m₁ / (m₁ + m₂)) +
        (4 / (m₁ + m₂)) * (α₁ * m₂ * inner ℝ u₁ ω - α₂ * m₁ * inner ℝ u₂ ω) = 0 := by
    have hq := hquad ((s + 1) • ω) (s • ω) hω
    have hdiff : (s + 1) • ω - s • ω = ω := by rw [← sub_smul, add_sub_cancel_left, one_smul]
    have hω_sq : inner ℝ ω ω = 1 := by rw [real_inner_self_eq_norm_sq, hω, one_pow]
    have hp1 : multiElasticPostVel m₁ m₂ ((s + 1) • ω) (s • ω) ω =
        (s + (m₁ - m₂) / (m₁ + m₂)) • ω := by
      rw [multiElasticPostVel_apply, hdiff, hω_sq, mul_one, ← sub_smul]; congr 1
      field_simp [hm]; ring
    have hp2 : multiElasticPostVelStar m₁ m₂ ((s + 1) • ω) (s • ω) ω =
        (s + 2 * m₁ / (m₁ + m₂)) • ω := by
      rw [multiElasticPostVelStar_apply, hdiff, hω_sq, mul_one, ← add_smul]
    have hnorm_ω (t : ℝ) (u : Euc d) :
        ‖t • ω - u‖ ^ 2 = t ^ 2 - 2 * t * inner ℝ u ω + ‖u‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_left, real_inner_comm ω u]; ring
    rw [hp1, hp2, hnorm_ω, hnorm_ω, hnorm_ω, hnorm_ω] at hq
    convert sub_eq_zero.mpr hq using 1; field_simp [hm]; ring
  have he₀ : ‖(EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) : Euc d)‖ = 1 := by simp
  have hα_eq : α₂ * m₁ = α₁ * m₂ := by
    have hdiff : (4 / (m₁ + m₂)) * (α₂ * m₁ - α₁ * m₂) = 0 := by linarith [hlin he₀ 0, hlin he₀ 1]
    linarith [(mul_eq_zero.mp hdiff).resolve_left (div_ne_zero (by norm_num) hm)]
  have hT_eq : T₁ = T₂ := by
    have h := hα_eq; dsimp only [α₁, α₂] at h
    field_simp [hT₁.ne', hT₂.ne', hm₁.ne', hm₂.ne'] at h; linarith
  refine ⟨?_, hT_eq⟩; by_contra hu_ne; have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hu_ne
  let ω₀ : Euc d := ‖u₁ - u₂‖⁻¹ • (u₁ - u₂)
  have hω₀ : ‖ω₀‖ = 1 := by dsimp only [ω₀]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hsub_ne)]
  have hs0 := hlin hω₀ 0; rw [show α₂ * m₁ - α₁ * m₂ = 0 by linarith, mul_zero, zero_mul, zero_add,
    show α₁ * m₂ * inner ℝ u₁ ω₀ - α₂ * m₁ * inner ℝ u₂ ω₀ =
      α₁ * m₂ * inner ℝ (u₁ - u₂) ω₀ by rw [inner_sub_left, hα_eq]; ring] at hs0
  have hc_pos : 0 < (4 / (m₁ + m₂)) * (α₁ * m₂) := by positivity
  have hinner0 : inner ℝ (u₁ - u₂) ω₀ = 0 := (mul_eq_zero.mp (show
    ((4 / (m₁ + m₂)) * (α₁ * m₂)) * inner ℝ (u₁ - u₂) ω₀ = 0 by linarith)).resolve_left hc_pos.ne'
  dsimp only [ω₀] at hinner0; rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hsub_ne)] at hinner0
  exact (norm_ne_zero_iff.mpr hsub_ne) hinner0

/-- **Desvillettes–Monaco–Salvarani Multi-Species Equilibrium Characterization.**
In velocity dimension $d \ge 2$, for strictly positive continuous integrable species distributions
with $m_p > 0$ and almost-everywhere strictly positive kernels $B_{pq} > 0$, $\mathcal{D}(f) = 0$
if and only if all species are local Maxwellians sharing a common bulk velocity $u$ and $T > 0$. -/
theorem multiBoltzmannEntropyDissipation_eq_zero_iff_exists_multiMaxwellian
    {ι : Type*} [Fintype ι] [Nonempty ι] {d : ℕ} (hd : 2 ≤ d) {m : ι → ℝ} (hm : ∀ p, 0 < m p)
    {B : ι → ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB_nonneg : ∀ p q z σ, 0 ≤ B p q z σ)
    (hB_pos : ∀ p q, ∀ᵐ r ∂((volume.prod volume).prod (sphereSurfaceMeasure d)),
      0 < B p q (r.1.1 - r.1.2) r.2)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ p, Continuous (f p))
    (hf_pos : ∀ p v, 0 < f p v) (hf_int : ∀ p, Integrable (f p) volume)
    (hDiss_int : ∀ p q, Integrable (binaryBoltzmannDissipationIntegrand (m p) (m q)
      (B p q) (f p) (f q)) ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    multiBoltzmannEntropyDissipation m B f = 0 ↔ ∃ (u : EuclideanSpace ℝ (Fin d)) (T : ℝ),
      0 < T ∧ ∀ p : ι, ∃ n : ℝ, 0 < n ∧ f p = multiMaxwellian (m p) n u T := by
  constructor
  · intro hD0
    rw [multiBoltzmannEntropyDissipation_apply, mul_eq_zero,
      or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
        binaryBoltzmannEntropyDissipation_nonneg (hB_nonneg p q) (hf_pos p) (hf_pos q)] at hD0
    have hbin0 (p q : ι) : binaryBoltzmannEntropyDissipation (m p) (m q) (B p q) (f p) (f q) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ binaryBoltzmannEntropyDissipation_nonneg
        (hB_nonneg p r) (hf_pos p) (hf_pos r)).mp (hD0 p (Finset.mem_univ p)) q (Finset.mem_univ q)
    have hdb_omega (p q : ι) (v vStar : Euc d) {ω : Euc d} (hω : ‖ω‖ = 1) :
        f p (multiElasticPostVel (m p) (m q) v vStar ω) *
          f q (multiElasticPostVelStar (m p) (m q) v vStar ω) = f p v * f q vStar := by
      have hae_imp := (binaryBoltzmannEntropyDissipation_eq_zero_iff (hB_nonneg p q) (hf_pos p)
        (hf_pos q) (hDiss_int p q)).mp (hbin0 p q)
      have hae_eq : ∀ᵐ r ∂collMeasure d, f p (multiSigmaPostVel (m p) (m q) r.1.1 r.1.2 r.2) *
          f q (multiSigmaPostVelStar (m p) (m q) r.1.1 r.1.2 r.2) = f p r.1.1 * f q r.1.2 := by
        filter_upwards [hae_imp, hB_pos p q] with r hr hBr using hr hBr
      exact pointwise_omega_detailed_balance_of_ae (add_pos (hm p) (hm q)).ne' (hf_cont p)
        (hf_cont q) hae_eq v vStar hω
    have hloc (p : ι) : ∃ (u : Euc d) (T n : ℝ),
        0 < T ∧ 0 < n ∧ f p = multiMaxwellian (m p) n u T := by
      have hinv : IsCollisionInvariant (fun v ↦ Real.log (f p v)) := by
        rw [isCollisionInvariant_iff]; intro v vStar ω hω
        have hmul := hdb_omega p p v vStar hω
        rw [multiElasticPostVel_same (hm p).ne', multiElasticPostVelStar_same (hm p).ne'] at hmul
        rw [← Real.log_mul (hf_pos p _).ne' (hf_pos p _).ne',
          ← Real.log_mul (hf_pos p _).ne' (hf_pos p _).ne', hmul]
      obtain ⟨a, b, c, hquad_fn⟩ := (isCollisionInvariant_iff_exists_quadratic_of_continuous hd
        ((hf_cont p).log fun v ↦ (hf_pos p v).ne')).mp hinv
      have hfp_exp (v) : f p v = Real.exp (a + inner ℝ b v + c * ‖v‖ ^ 2) := by
        rw [← Real.exp_log (hf_pos p v), congrFun hquad_fn v]
      exact exists_multiMaxwellian_of_exp_quadratic (hm p) (neg_quad_coeff_of_integrable_exp
        (by omega) ((hf_int p).congr (Filter.Eventually.of_forall hfp_exp))) hfp_exp
    obtain ⟨p₀⟩ := ‹Nonempty ι›; obtain ⟨u₀, T₀, n₀, hT₀, hn₀, hfp₀⟩ := hloc p₀
    refine ⟨u₀, T₀, hT₀, fun q ↦ ?_⟩; obtain ⟨uq, Tq, nq, hTq, hnq, hfq⟩ := hloc q
    have halign := eq_params_of_cross_detailed_balance (d := d) (by omega) (hm p₀) (hm q)
      hn₀ hnq hT₀ hTq
      (fun v vStar {ω} hω ↦ by have h := hdb_omega p₀ q v vStar hω; rwa [hfp₀, hfq] at h)
    exact ⟨nq, hnq, halign.1 ▸ halign.2 ▸ hfq⟩
  · rintro ⟨u, T, _, hmax⟩; let n : ι → ℝ := fun p ↦ (hmax p).choose
    rw [show f = fun p ↦ multiMaxwellian (m p) (n p) u T from funext fun p ↦ (hmax p).choose_spec.2]
    exact multiBoltzmannEntropyDissipation_multiMaxwellian_eq_zero hm B n u T

private lemma abs_norm_sub_sq_sub_le {d : ℕ} (x y u : Euc d) :
    |‖x - u‖ ^ 2 - ‖y - u‖ ^ 2| ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 + 4 * ‖u‖ ^ 2 := by
  have h1 : ‖x - u‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have := norm_sub_le x u; nlinarith [sq_nonneg (‖x‖ - ‖u‖), norm_nonneg (x - u)]
  have h2 : ‖y - u‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
    have := norm_sub_le y u; nlinarith [sq_nonneg (‖y‖ - ‖u‖), norm_nonneg (y - u)]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖x - u‖, sq_nonneg ‖y - u‖]

/-- Integrability of `binaryBoltzmannDissipationIntegrand` for any bounded measurable kernel $B$
and any pair of strictly positive local Maxwellians in dimension $d \ge 1$. -/
theorem integrable_binaryBoltzmannDissipationIntegrand_multiMaxwellian_of_le
    {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ n₁ n₂ T₁ T₂ C : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hC : 0 ≤ C)
    (hB_meas : Measurable (Function.uncurry B)) (hB_le : ∀ z σ, |B z σ| ≤ C) :
    Integrable (binaryBoltzmannDissipationIntegrand m₁ m₂ B
      (multiMaxwellian m₁ n₁ u₁ T₁) (multiMaxwellian m₂ n₂ u₂ T₂))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  have hm : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  let M₁ := multiMaxwellian m₁ n₁ u₁ T₁; let M₂ := multiMaxwellian m₂ n₂ u₂ T₂
  obtain ⟨hp1_cont, hp2_cont⟩ := continuous_multiSigmaPostVel_pair (d := d) m₁ m₂
  let a : CollTriple d → ℝ := fun q ↦
    M₁ (multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2) * M₂ (multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2)
  let b : CollTriple d → ℝ := fun q ↦ M₁ q.1.1 * M₂ q.1.2
  have ha_cont : Continuous a := ((continuous_multiMaxwellian m₁ n₁ u₁ T₁).comp hp1_cont).mul
    ((continuous_multiMaxwellian m₂ n₂ u₂ T₂).comp hp2_cont)
  have hb_cont : Continuous b := ((continuous_multiMaxwellian m₁ n₁ u₁ T₁).comp
    continuous_fst.fst).mul ((continuous_multiMaxwellian m₂ n₂ u₂ T₂).comp continuous_fst.snd)
  have ha_pos (q) : 0 < a q :=
    mul_pos (multiMaxwellian_pos hm₁ hn₁ hT₁ _ _) (multiMaxwellian_pos hm₂ hn₂ hT₂ _ _)
  have hb_pos (q) : 0 < b q :=
    mul_pos (multiMaxwellian_pos hm₁ hn₁ hT₁ _ _) (multiMaxwellian_pos hm₂ hn₂ hT₂ _ _)
  have hlog_cont : Continuous (fun q ↦ Real.log (a q / b q)) :=
    (ha_cont.div hb_cont fun q ↦ (hb_pos q).ne').log fun q ↦ (div_pos (ha_pos q) (hb_pos q)).ne'
  let α₁ := m₁ / (2 * T₁); let α₂ := m₂ / (2 * T₂)
  have hα₁ : 0 < α₁ := by positivity
  have hα₂ : 0 < α₂ := by positivity
  let K : ℝ := 4 * (α₁ + α₂) * (1 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + (m₁ + m₂) / min m₁ m₂)
  have hlog_bound {q : CollTriple d} (hσ : ‖q.2‖ = 1) :
      |Real.log (a q / b q)| ≤ K * (1 + ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) := by
    set v' := multiSigmaPostVel m₁ m₂ q.1.1 q.1.2 q.2
    set vStar' := multiSigmaPostVelStar m₁ m₂ q.1.1 q.1.2 q.2
    have hlog_M {m n T : ℝ} (hm' : 0 < m) (hn' : 0 < n) (hT' : 0 < T) (u v : Euc d) :
        Real.log (multiMaxwellian m n u T v) =
          Real.log (n * (m / (2 * Real.pi * T)) ^ ((d : ℝ) / 2)) - m / (2 * T) * ‖v - u‖ ^ 2 := by
      rw [multiMaxwellian_apply, Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
      ring
    have hdiv_eq : Real.log (a q / b q) =
        α₁ * (‖q.1.1 - u₁‖ ^ 2 - ‖v' - u₁‖ ^ 2) + α₂ * (‖q.1.2 - u₂‖ ^ 2 - ‖vStar' - u₂‖ ^ 2) := by
      dsimp only [a, b, M₁, M₂, α₁, α₂, v', vStar']; rw [Real.log_div (ha_pos q).ne' (hb_pos q).ne',
        Real.log_mul (multiMaxwellian_pos hm₁ hn₁ hT₁ _ _).ne'
          (multiMaxwellian_pos hm₂ hn₂ hT₂ _ _).ne',
        Real.log_mul (multiMaxwellian_pos hm₁ hn₁ hT₁ _ _).ne'
          (multiMaxwellian_pos hm₂ hn₂ hT₂ _ _).ne',
        hlog_M hm₁ hn₁ hT₁, hlog_M hm₂ hn₂ hT₂, hlog_M hm₁ hn₁ hT₁, hlog_M hm₂ hn₂ hT₂]; ring
    have hE := multiSigmaPostVel_weighted_norm_sq m₁ m₂ hm q.1.1 q.1.2 hσ
    have hpost_sum : ‖v'‖ ^ 2 + ‖vStar'‖ ^ 2 ≤
        ((m₁ + m₂) / min m₁ m₂) * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (lt_min hm₁ hm₂)]
      nlinarith [min_le_left m₁ m₂, min_le_right m₁ m₂, sq_nonneg ‖v'‖, sq_nonneg ‖vStar'‖,
        sq_nonneg ‖q.1.1‖, sq_nonneg ‖q.1.2‖]
    have ht1 := abs_norm_sub_sq_sub_le q.1.1 v' u₁; have ht2 := abs_norm_sub_sq_sub_le q.1.2 vStar'
      u₂
    have habs : |Real.log (a q / b q)| ≤
        α₁ * |‖q.1.1 - u₁‖ ^ 2 - ‖v' - u₁‖ ^ 2| + α₂ * |‖q.1.2 - u₂‖ ^ 2 - ‖vStar' - u₂‖ ^ 2| := by
      rw [hdiv_eq]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_pos hα₁, abs_of_pos hα₂])
    have hnn : 0 ≤ (m₁ + m₂) / min m₁ m₂ := by positivity
    have hquad_le : 2 * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) + 2 * (‖v'‖ ^ 2 + ‖vStar'‖ ^ 2) +
        4 * ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2 ≤ 4 * (1 + ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + (m₁ + m₂) / min m₁ m₂) *
          (1 + ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) := by
      have : 2 * (‖v'‖ ^ 2 + ‖vStar'‖ ^ 2) ≤
          2 * (((m₁ + m₂) / min m₁ m₂) * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2)) := by linarith
      nlinarith [sq_nonneg ‖q.1.1‖, sq_nonneg ‖q.1.2‖, sq_nonneg ‖u₁‖, sq_nonneg ‖u₂‖,
        mul_nonneg hnn (sq_nonneg ‖q.1.1‖), mul_nonneg hnn (sq_nonneg ‖q.1.2‖)]
    have habs2 : |Real.log (a q / b q)| ≤ (α₁ + α₂) * (2 * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) +
        2 * (‖v'‖ ^ 2 + ‖vStar'‖ ^ 2) + 4 * ‖u₁‖ ^ 2 + 4 * ‖u₂‖ ^ 2) := by
      nlinarith [abs_nonneg (‖q.1.1 - u₁‖ ^ 2 - ‖v' - u₁‖ ^ 2),
        abs_nonneg (‖q.1.2 - u₂‖ ^ 2 - ‖vStar' - u₂‖ ^ 2)]
    exact habs2.trans ((mul_le_mul_of_nonneg_left hquad_le (by positivity)).trans_eq
      (by dsimp only [K]; ring))
  let W : CollTriple d → ℝ := fun q ↦ K * b q * (1 + ‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2)
  have hW_int : Integrable W (collMeasure d) := by
    have h1 := (integrable_multiMaxwellian hm₁ n₁ u₁ hT₁).mul_prod
      (integrable_multiMaxwellian hm₂ n₂ u₂ hT₂)
    have h2 := (integrable_norm_sq_multiMaxwellian hm₁ n₁ u₁ hT₁).mul_prod
      (integrable_multiMaxwellian hm₂ n₂ u₂ hT₂)
    have h3 := (integrable_multiMaxwellian hm₁ n₁ u₁ hT₁).mul_prod
      (integrable_norm_sq_multiMaxwellian hm₂ n₂ u₂ hT₂)
    have hsum_prod : Integrable (fun p : Euc d × Euc d ↦
        K * (M₁ p.1 * M₂ p.2) * (1 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) (volume.prod volume) :=
      (((h1.add h2).add h3).const_mul K).congr (Filter.Eventually.of_forall fun p ↦ by
        dsimp only [Pi.add_apply, M₁, M₂]; ring)
    simpa only [W, b, mul_one] using hsum_prod.mul_prod (integrable_const (1 : ℝ))
  let H : CollTriple d → ℝ := fun q ↦ b q * |Real.log (a q / b q)|
  have hH_int : Integrable H (collMeasure d) := by
    refine hW_int.mono' (hb_cont.mul hlog_cont.abs).aestronglyMeasurable ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (ae_norm_eq_one_sphereSurfaceMeasure (d := d))] with q hσ
    dsimp only [H, W]; rw [Real.norm_of_nonneg (mul_nonneg (hb_pos q).le (abs_nonneg _))]
    nlinarith [hb_pos q, hlog_bound hσ]
  let H' : CollTriple d → ℝ := fun q ↦ a q * |Real.log (a q / b q)|
  have hae_H : (fun q ↦ H (multiSigmaTransform m₁ m₂ q)) =ᵐ[collMeasure d] H' := by
    filter_upwards [ae_multiSigmaTransform_involutive hd m₁ m₂ hm] with q hinv
    obtain ⟨hv1, hv2⟩ := multiSigmaPostVel_of_involutive hinv; dsimp only [H, H', a, b]
    rw [hv1, hv2, multiSigmaTransform_apply]; dsimp only; rw [← inv_div, Real.log_inv, abs_neg]
  have hH'_int : Integrable H' (collMeasure d) := (((measurePreserving_multiSigmaTransform hd m₁ m₂
    hm).integrable_comp hH_int.aestronglyMeasurable).mpr hH_int).congr hae_H
  have hB_comp_meas : Measurable (fun q : CollTriple d ↦ B (q.1.1 - q.1.2) q.2) :=
    hB_meas.comp ((continuous_fst.fst.sub continuous_fst.snd).measurable.prodMk measurable_snd)
  have hInt_meas : Measurable (binaryBoltzmannDissipationIntegrand m₁ m₂ B M₁ M₂) := by
    rw [binaryBoltzmannDissipationIntegrand_def]
    exact (hB_comp_meas.mul (ha_cont.sub hb_cont).measurable).mul hlog_cont.measurable
  refine ((hH'_int.add hH_int).const_mul C).mono' hInt_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [binaryBoltzmannDissipationIntegrand_apply, Real.norm_eq_abs, abs_mul, abs_mul]
  change |B (q.1.1 - q.1.2) q.2| * |a q - b q| * |Real.log (a q / b q)| ≤ C * (H' q + H q)
  have hab : |a q - b q| ≤ a q + b q := by
    rw [abs_le]; constructor <;> linarith [ha_pos q, hb_pos q]
  calc |B (q.1.1 - q.1.2) q.2| * |a q - b q| * |Real.log (a q / b q)|
      ≤ C * (a q + b q) * |Real.log (a q / b q)| :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hB_le _ _) hab (abs_nonneg _) hC) (abs_nonneg _)
    _ = C * (H' q + H q) := by dsimp only [H', H]; ring

/-- Integrability of `binaryBoltzmannDissipationIntegrand` for `constBoltzmannKernel d` and any
pair of strictly positive local Maxwellians in dimension $d \ge 1$. -/
theorem integrable_binaryBoltzmannDissipationIntegrand_constBoltzmannKernel_multiMaxwellian
    {d : ℕ} (hd : 1 ≤ d) {m₁ m₂ n₁ n₂ T₁ T₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    Integrable (binaryBoltzmannDissipationIntegrand m₁ m₂ (constBoltzmannKernel d)
      (multiMaxwellian m₁ n₁ u₁ T₁) (multiMaxwellian m₂ n₂ u₂ T₂))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
  integrable_binaryBoltzmannDissipationIntegrand_multiMaxwellian_of_le hd hm₁ hm₂ hn₁ hn₂ hT₁ hT₂
    zero_le_one (isBoltzmannCollisionKernel_constBoltzmannKernel d).measurable
    (fun _ _ ↦ by simp [constBoltzmannKernel_apply])

/-- Strict positivity of two-species Boltzmann entropy dissipation for local Maxwellians with
distinct bulk velocities ($u_1 \neq u_2$) or distinct temperatures ($T_1 \neq T_2$) ($d \ge 2$). -/
theorem multiBoltzmannEntropyDissipation_constBoltzmannKernel_multiMaxwellian_pos
    {d : ℕ} (hd : 2 ≤ d) {m₁ m₂ n₁ n₂ T₁ T₂ : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hneq : u₁ ≠ u₂ ∨ T₁ ≠ T₂) :
    0 < multiBoltzmannEntropyDissipation ![m₁, m₂] (fun _ _ ↦ constBoltzmannKernel d)
      ![multiMaxwellian m₁ n₁ u₁ T₁, multiMaxwellian m₂ n₂ u₂ T₂] := by
  let m : Fin 2 → ℝ := ![m₁, m₂]
  let B : Fin 2 → Fin 2 → Euc d → Euc d → ℝ := fun _ _ ↦ constBoltzmannKernel d
  let f : Fin 2 → Euc d → ℝ := ![multiMaxwellian m₁ n₁ u₁ T₁, multiMaxwellian m₂ n₂ u₂ T₂]
  have hm_pos : ∀ p : Fin 2, 0 < m p := Fin.forall_fin_two.mpr ⟨hm₁, hm₂⟩
  have hf_pos : ∀ p : Fin 2, ∀ v, 0 < f p v := Fin.forall_fin_two.mpr
    ⟨multiMaxwellian_pos hm₁ hn₁ hT₁ u₁, multiMaxwellian_pos hm₂ hn₂ hT₂ u₂⟩
  refine lt_of_le_of_ne (multiBoltzmannEntropyDissipation_nonneg
    (fun _ _ _ _ ↦ by simp [constBoltzmannKernel_apply]) hf_pos) (fun hzero ↦ ?_)
  have hf_cont : ∀ p : Fin 2, Continuous (f p) := Fin.forall_fin_two.mpr
    ⟨continuous_multiMaxwellian m₁ n₁ u₁ T₁, continuous_multiMaxwellian m₂ n₂ u₂ T₂⟩
  have hf_int : ∀ p : Fin 2, Integrable (f p) volume := Fin.forall_fin_two.mpr
    ⟨integrable_multiMaxwellian hm₁ n₁ u₁ hT₁, integrable_multiMaxwellian hm₂ n₂ u₂ hT₂⟩
  have hDiss_int (p q : Fin 2) : Integrable (binaryBoltzmannDissipationIntegrand (m p) (m q)
      (B p q) (f p) (f q)) ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    fin_cases p <;> fin_cases q <;>
      exact integrable_binaryBoltzmannDissipationIntegrand_constBoltzmannKernel_multiMaxwellian
        (by omega) (by simpa [m]) (by simpa [m]) (by first | exact hn₁ | exact hn₂)
        (by first | exact hn₁ | exact hn₂) (by first | exact hT₁ | exact hT₂)
        (by first | exact hT₁ | exact hT₂)
  obtain ⟨u, T, hT, hmax⟩ := (multiBoltzmannEntropyDissipation_eq_zero_iff_exists_multiMaxwellian
    hd hm_pos (fun _ _ _ _ ↦ by dsimp only [B]; simp [constBoltzmannKernel_apply])
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [B]; simp [constBoltzmannKernel_apply])
    hf_cont hf_pos hf_int hDiss_int).mp hzero.symm
  obtain ⟨n₀', _, heq0⟩ := hmax 0; obtain ⟨n₁', _, heq1⟩ := hmax 1
  have hp0 := (multiMaxwellian_eq_iff (by omega) hm₁ hn₁ hT₁ hT).mp heq0
  have hp1 := (multiMaxwellian_eq_iff (by omega) hm₂ hn₂ hT₂ hT).mp heq1
  exact hneq.elim (fun hu ↦ hu (hp0.2.1.trans hp1.2.1.symm))
    (fun hT_ne ↦ hT_ne (hp0.2.2.trans hp1.2.2.symm))

end PaperLib.Analysis.PDE.MultiSpeciesBoltzmann

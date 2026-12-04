/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Bases
import TauCeti.LinearAlgebra.ExteriorPower.Plucker

/-!
# Gaussian Cylinder Comparison and Integer-Box Linear Projection Anti-Concentration

This module establishes two geometric anti-concentration results in finite-dimensional Euclidean
space:

1. **Gaussian difference bound and cylinder comparison**: for the normalized Gaussian measure
   $\gamma_k = \mathcal{N}(0, (2\pi)^{-1} I_k)$ with Lebesgue density
   $x \mapsto e^{-\pi \|x\|_2^2}$, we prove $\gamma_k(A)^2 \le \gamma_k(A - A)$ for every
   measurable set $A \subseteq \mathbb{R}^k$, and deduce a geometric comparison inequality
   controlling $\gamma_{k+2}(S)$ for any measurable set $S \subseteq \mathbb{R}^{k+2}$ whose
   difference set avoids the punctured cylinder
   $\Gamma_{2\sqrt{k}, 16} \setminus \Gamma_{2\sqrt{k}, s}$.
2. **Integer-box linear projection anti-concentration**: for a $2d \times (n-d)$ real matrix $H$
   whose $(2d-k)$-th singular value satisfies $\sigma_{2d-k}(H) \ge c_0 \sqrt{n} / 16$, we bound the
   fraction of integer vectors $x \in \prod_{i} B_i$ satisfying $\|H x\|_2 \le n$ via spectral
   projection, the Cauchy–Binet formula, and unit-cube volume packing.

## Main declarations

- `ProbabilityTheory.stdGaussianMeasure`: the normalized Gaussian product measure
  $\mathcal{N}(0, (2\pi)^{-1} I_k)$ on `Fin k → ℝ`.
- `ProbabilityTheory.gaussianCylinder`: the Euclidean cylinder
  $\Gamma_{r_1, r_2} \subseteq \mathbb{R}^{k+2}$.
- `ProbabilityTheory.gaussianCylinderFiber`: the shifted $k$-dimensional fiber
  $F_y(S; a, b) \subseteq \mathbb{R}^k$ of a set $S \subseteq \mathbb{R}^{k+2}$.
- `ProbabilityTheory.stdGaussianMeasure_sq_le_diff`:
  $\gamma_k(A)^2 \le \gamma_k(A - A)$ for measurable $A$.
- `ProbabilityTheory.gaussian_cylinder_comparison` and
  `ProbabilityTheory.exists_diff_mem_gaussianCylinder_of_lt`: geometric cylinder comparison bound
  and its contrapositive existence statement.
- `ProbabilityTheory.card_integerBox_mulVec_le_of_singularValue`: unconditional integer-box
  small-ball bound valid for all $c_0 > 0$.
- `ProbabilityTheory.card_integerBox_mulVec_le_of_singularValue_of_le_one`: specialization for
  $0 < c_0 \le 1$.
- `ProbabilityTheory.counterexample_integerBox_mulVec_large_c0`: sharpness counterexample showing
  that the single-term $(C n / (d c_0 N))^{2d-k}$ bound fails for arbitrarily large $c_0$.
-/

public section

open MeasureTheory Set Filter
open scoped Pointwise NNReal ENNReal Matrix RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Definitions and Basic API -/

/-- The unit-peak (Fourier-normalized) $k$-dimensional Gaussian measure
$\gamma_k = \mathcal{N}(0, (2\pi)^{-1} I_k)$ on `Fin k → ℝ`, whose Lebesgue density is
$x \mapsto \exp(-\pi \sum_i x_i^2)$. Note that its coordinate variance is $(2\pi)^{-1}$,
not $1$. -/
noncomputable def stdGaussianMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k ↦ gaussianReal 0 ⟨(2 * Real.pi)⁻¹, by positivity⟩)

/-- Definitional expansion of `stdGaussianMeasure`. -/
theorem stdGaussianMeasure_def (k : ℕ) :
    stdGaussianMeasure k =
      Measure.pi (fun _ : Fin k ↦ gaussianReal 0 ⟨(2 * Real.pi)⁻¹, by positivity⟩) := by
  rfl

/-- `stdGaussianMeasure k` is a probability measure for every dimension `k`. -/
instance isProbabilityMeasure_stdGaussianMeasure (k : ℕ) :
    IsProbabilityMeasure (stdGaussianMeasure k) := by
  let v : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩
  have h : stdGaussianMeasure k = Measure.pi (fun _ : Fin k ↦ gaussianReal 0 v) := rfl
  rw [h]
  exact ⟨by rw [Measure.pi_univ]; simp⟩

/-- The Euclidean cylinder $\Gamma_{r_1, r_2} \subseteq \mathbb{R}^{k+2}$ consisting of vectors
whose first $k$ coordinates have $\ell_2$-norm at most $r_1$ and whose last two coordinates have
$\ell_2$-norm at most $r_2$. -/
def gaussianCylinder (k : ℕ) (r₁ r₂ : ℝ) : Set (Fin (k + 2) → ℝ) :=
  {x | Real.sqrt (∑ i : Fin k, x (Fin.castAdd 2 i) ^ 2) ≤ r₁ ∧
    Real.sqrt (x ⟨k, by omega⟩ ^ 2 + x ⟨k + 1, by omega⟩ ^ 2) ≤ r₂}

/-- Definitional expansion of `gaussianCylinder`. -/
theorem gaussianCylinder_def (k : ℕ) (r₁ r₂ : ℝ) :
    gaussianCylinder k r₁ r₂ =
      {x | Real.sqrt (∑ i : Fin k, x (Fin.castAdd 2 i) ^ 2) ≤ r₁ ∧
        Real.sqrt (x ⟨k, by omega⟩ ^ 2 + x ⟨k + 1, by omega⟩ ^ 2) ≤ r₂} := by
  rfl

/-- Membership criterion for `gaussianCylinder`. -/
@[simp]
theorem mem_gaussianCylinder {k : ℕ} {r₁ r₂ : ℝ} {x : Fin (k + 2) → ℝ} :
    x ∈ gaussianCylinder k r₁ r₂ ↔
      Real.sqrt (∑ i : Fin k, x (Fin.castAdd 2 i) ^ 2) ≤ r₁ ∧
        Real.sqrt (x ⟨k, by omega⟩ ^ 2 + x ⟨k + 1, by omega⟩ ^ 2) ≤ r₂ := by
  rfl

/-- The origin belongs to `gaussianCylinder k r₁ r₂` whenever `0 ≤ r₁` and `0 ≤ r₂`. -/
theorem zero_mem_gaussianCylinder {k : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (0 : Fin (k + 2) → ℝ) ∈ gaussianCylinder k r₁ r₂ := by
  simp [hr₁, hr₂]

/-- `gaussianCylinder k r₁ r₂` is monotone in both radii. -/
theorem gaussianCylinder_mono {k : ℕ} {r₁ r₁' r₂ r₂' : ℝ} (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') :
    gaussianCylinder k r₁ r₂ ⊆ gaussianCylinder k r₁' r₂' := fun _ hx ↦
  ⟨hx.1.trans h₁, hx.2.trans h₂⟩

/-- `gaussianCylinder k r₁ r₂` is symmetric under negation. -/
theorem neg_mem_gaussianCylinder {k : ℕ} {r₁ r₂ : ℝ} {x : Fin (k + 2) → ℝ}
    (hx : x ∈ gaussianCylinder k r₁ r₂) : -x ∈ gaussianCylinder k r₁ r₂ := by
  simpa [mem_gaussianCylinder, neg_sq] using hx

/-- The shifted $k$-dimensional fiber $F_y(S; a, b) \subseteq \mathbb{R}^k$ of a set
$S \subseteq \mathbb{R}^{k+2}$ at basepoint $y \in \mathbb{R}^{k+2}$ and terminal coordinates
$(a, b) \in \mathbb{R}^2$. -/
def gaussianCylinderFiber {k : ℕ} (S : Set (Fin (k + 2) → ℝ)) (y : Fin (k + 2) → ℝ) (a b : ℝ) :
    Set (Fin k → ℝ) :=
  {θ : Fin k → ℝ | Fin.append θ ![a, b] + y ∈ S}

/-- Definitional expansion of `gaussianCylinderFiber`. -/
theorem gaussianCylinderFiber_def {k : ℕ} (S : Set (Fin (k + 2) → ℝ)) (y : Fin (k + 2) → ℝ)
    (a b : ℝ) :
    gaussianCylinderFiber S y a b = {θ : Fin k → ℝ | Fin.append θ ![a, b] + y ∈ S} := by
  rfl

/-- Membership criterion for `gaussianCylinderFiber`. -/
@[simp]
theorem mem_gaussianCylinderFiber {k : ℕ} {S : Set (Fin (k + 2) → ℝ)} {y : Fin (k + 2) → ℝ}
    {a b : ℝ} {θ : Fin k → ℝ} :
    θ ∈ gaussianCylinderFiber S y a b ↔ Fin.append θ ![a, b] + y ∈ S := by
  rfl

/-- The cylinder fiber of the empty set is empty. -/
@[simp]
theorem gaussianCylinderFiber_empty {k : ℕ} (y : Fin (k + 2) → ℝ) (a b : ℝ) :
    gaussianCylinderFiber (∅ : Set (Fin (k + 2) → ℝ)) y a b = ∅ := by
  ext θ; simp

/-- The cylinder fiber of the universal set is universal. -/
@[simp]
theorem gaussianCylinderFiber_univ {k : ℕ} (y : Fin (k + 2) → ℝ) (a b : ℝ) :
    gaussianCylinderFiber (Set.univ : Set (Fin (k + 2) → ℝ)) y a b = Set.univ := by
  ext θ; simp

/-- `gaussianCylinderFiber` is monotone in the ambient set `S`. -/
theorem gaussianCylinderFiber_mono {k : ℕ} {S T : Set (Fin (k + 2) → ℝ)} (hST : S ⊆ T)
    (y : Fin (k + 2) → ℝ) (a b : ℝ) :
    gaussianCylinderFiber S y a b ⊆ gaussianCylinderFiber T y a b := fun _ hθ ↦ hST hθ

/-! ### Part 1: Gaussian Measure Difference Bound and Cylinder Comparison -/

private noncomputable def stdVar : ℝ≥0 := ⟨(2 * Real.pi)⁻¹, by positivity⟩

private lemma stdVar_ne_zero : stdVar ≠ 0 :=
  NNReal.coe_ne_zero.mp (by change (2 * Real.pi)⁻¹ ≠ 0; positivity)

private lemma stdGaussianMeasure_eq_pi (k : ℕ) :
    stdGaussianMeasure k = Measure.pi (fun _ : Fin k ↦ gaussianReal 0 stdVar) := by rfl

private lemma gaussianPDFReal_stdVar (x : ℝ) :
    gaussianPDFReal 0 stdVar x = Real.exp (-Real.pi * x ^ 2) := by
  rw [gaussianPDFReal_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcoe : (stdVar : ℝ) = (2 * Real.pi)⁻¹ := rfl
  have hmul : 2 * Real.pi * (stdVar : ℝ) = 1 := by rw [hcoe]; field_simp
  dsimp only; rw [hmul, Real.sqrt_one, inv_one, one_mul, sub_zero]
  congr 1; rw [hcoe]; field_simp

private lemma stdGaussianMeasure_one_eq_withDensity :
    gaussianReal 0 stdVar =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-Real.pi * x ^ 2))) := by
  rw [gaussianReal_of_var_ne_zero 0 stdVar_ne_zero]
  congr 1; ext x; simp [gaussianPDF, gaussianPDFReal_stdVar]

private lemma gaussianReal_stdVar_linComb (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((gaussianReal 0 stdVar).prod (gaussianReal 0 stdVar)).map
        (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      gaussianReal 0 stdVar := by
  set μ := gaussianReal 0 stdVar
  have hmap : (μ.prod μ).map (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) =
      (μ.map (fun x ↦ a * x)) ∗ (μ.map (fun x ↦ b * x)) := by
    rw [Measure.conv, Measure.map_prod_map μ μ (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  simp only [mul_zero, add_zero]
  congr 1; apply NNReal.coe_injective; push_cast
  calc a ^ 2 * (stdVar : ℝ) + b ^ 2 * (stdVar : ℝ) = (a ^ 2 + b ^ 2) * (stdVar : ℝ) := by ring
    _ = (stdVar : ℝ) := by rw [hab, one_mul]

private lemma stdGaussianMeasure_prod_map_linComb (k : ℕ) (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) :
    ((stdGaussianMeasure k).prod (stdGaussianMeasure k)).map
        (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ a • p.1 + b • p.2) =
      stdGaussianMeasure k := by
  set μ := gaussianReal 0 stdVar
  let e : ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin k → ℝ × ℝ) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin k)).symm
  have hprod : ((stdGaussianMeasure k).prod (stdGaussianMeasure k)).map e =
      Measure.pi (fun _ : Fin k ↦ μ.prod μ) := by
    rw [stdGaussianMeasure_eq_pi]
    exact (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin k)
      (fun _ ↦ μ) (fun _ ↦ μ)).symm.map_eq
  have hcomp : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ a • p.1 + b • p.2) =
      (fun (f : Fin k → ℝ × ℝ) (i : Fin k) ↦ (fun _ (q : ℝ × ℝ) ↦ a * q.1 + b * q.2) i (f i)) ∘
        e := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) e.measurable, hprod, stdGaussianMeasure_eq_pi,
    Measure.pi_map_pi (f := fun (_ : Fin k) (q : ℝ × ℝ) ↦ a * q.1 + b * q.2) (fun _ ↦ by fun_prop)]
  congr 1; funext i; exact gaussianReal_stdVar_linComb a b hab

/-- For every measurable set $A \subseteq \mathbb{R}^k$, the normalized Gaussian measure satisfies
$\gamma_k(A)^2 \le \gamma_k(A - A)$. -/
theorem stdGaussianMeasure_sq_le_diff {k : ℕ} {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    ((stdGaussianMeasure k).real A) ^ 2 ≤ (stdGaussianMeasure k).real (A - A) := by
  let γ := stdGaussianMeasure k
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c ^ 2 + c ^ 2 = 1 := by
    simp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hadd := stdGaussianMeasure_prod_map_linComb k c c hc2
  have hsub := stdGaussianMeasure_prod_map_linComb k c (-c) (by simpa [neg_sq] using hc2)
  have hset : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) | c • p.1 + c • p.2 ∈ A} :=
    hA.preimage (by fun_prop)
  have hmeas_g : Measurable (fun g : Fin k → ℝ ↦ γ {h | c • g + c • h ∈ A}) :=
    measurable_measure_prodMk_left hset
  let f : (Fin k → ℝ) → ℝ := fun g ↦ (γ {h | c • g + c • h ∈ A}).toReal
  have hf_meas : Measurable f := hmeas_g.ennreal_toReal
  have hf_le : ∀ g, f g ≤ 1 := fun g ↦ measureReal_le_one (μ := γ) (s := {h | c • g + c • h ∈ A})
  have hf_int : Integrable f γ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hf_le g)
  have hf2_int : Integrable (fun g ↦ f g ^ 2) γ :=
    Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun g ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [ENNReal.toReal_nonneg (a := γ {h | c • g + c • h ∈ A}), hf_le g])
  have hint_f : ∫ g, f g ∂γ = γ.real A := by
    have h1 : γ A = (γ.prod γ) {p | c • p.1 + c • p.2 ∈ A} := by
      conv_lhs => rw [show γ = stdGaussianMeasure k from rfl, ← hadd]
      rw [Measure.map_apply (by fun_prop) hA]; rfl
    rw [measureReal_def, h1, Measure.prod_apply hset]
    change ∫ g, (γ {h | c • g + c • h ∈ A}).toReal ∂γ =
      (∫⁻ g, γ {h | c • g + c • h ∈ A} ∂γ).toReal
    exact integral_toReal (μ := γ) hmeas_g.aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top γ _)
  have hcs : (∫ g, f g ∂γ) ^ 2 ≤ ∫ g, f g ^ 2 ∂γ := by
    set m := ∫ g, f g ∂γ
    have h0 : 0 ≤ ∫ g, (f g - m) ^ 2 ∂γ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ g, (f g - m) ^ 2 ∂γ = (∫ g, f g ^ 2 ∂γ) - m ^ 2 := by
      have hsq : (fun g ↦ (f g - m) ^ 2) = fun g ↦ (f g ^ 2 - 2 * m * f g) + m ^ 2 := by
        ext g; ring
      have h1 : ∫ g, (f g ^ 2 - 2 * m * f g) ∂γ = (∫ g, f g ^ 2 ∂γ) - 2 * m * m := by
        rw [integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul]
      rw [hsq, integral_add (f := fun g ↦ f g ^ 2 - 2 * m * f g) (g := fun _ ↦ m ^ 2)
        (hf2_int.sub (hf_int.const_mul (2 * m))) (integrable_const _), h1,
        integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    linarith
  set P := γ.prod (γ.prod γ)
  let E : Set ((Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :=
    {ω | c • ω.1 + c • ω.2.1 ∈ A ∧ c • ω.1 + c • ω.2.2 ∈ A}
  have hE_meas : MeasurableSet E :=
    (hA.preimage (by fun_prop)).inter (hA.preimage (by fun_prop))
  have hint_f2 : ∫ g, f g ^ 2 ∂γ = P.real E := by
    have h1 : P E = ∫⁻ g, γ {h | c • g + c • h ∈ A} * γ {h | c • g + c • h ∈ A} ∂γ := by
      rw [Measure.prod_apply hE_meas]
      refine lintegral_congr fun g ↦ ?_
      have hrect : Prod.mk g ⁻¹' E = {h | c • g + c • h ∈ A} ×ˢ {h | c • g + c • h ∈ A} := rfl
      rw [hrect, Measure.prod_prod]
    have h2 := integral_toReal (μ := γ)
      (f := fun g ↦ γ {h | c • g + c • h ∈ A} * γ {h | c • g + c • h ∈ A})
      (hmeas_g.mul hmeas_g).aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.mul_lt_top (measure_lt_top γ _) (measure_lt_top γ _))
    rw [measureReal_def, h1, ← h2]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
    simp [f, sq, ENNReal.toReal_mul]
  have hPE_le : P.real E ≤ γ.real (A - A) := by
    let ψ : (Fin k → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) → Fin k → ℝ :=
      fun ω ↦ c • ω.2.1 + (-c) • ω.2.2
    have hsub_set : E ⊆ ψ ⁻¹' (A - A) := by
      rintro ⟨g, h₁, h₂⟩ ⟨h1, h2⟩
      refine Set.mem_sub.mpr ⟨c • g + c • h₁, h1, c • g + c • h₂, h2, ?_⟩
      ext i; simp only [ψ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hmap_ψ : P.map ψ = γ := by
      have hcomp : ψ = (fun q : (Fin k → ℝ) × (Fin k → ℝ) ↦ c • q.1 + (-c) • q.2) ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact hsub
    refine ENNReal.toReal_mono (measure_ne_top γ _) ?_
    calc P E ≤ P (ψ ⁻¹' (A - A)) := measure_mono hsub_set
      _ ≤ (P.map ψ) (A - A) := Measure.le_map_apply (by fun_prop) (A - A)
      _ = γ (A - A) := by rw [hmap_ψ]
  calc (γ.real A) ^ 2 = (∫ g, f g ∂γ) ^ 2 := by rw [hint_f]
    _ ≤ ∫ g, f g ^ 2 ∂γ := hcs
    _ = P.real E := hint_f2
    _ ≤ γ.real (A - A) := hPE_le

/-! #### Chi-Squared Tail and 2D Cluster Lemma -/

private lemma integral_exp_half_pi_sq_gaussian :
    ∫ x : ℝ, Real.exp ((Real.pi / 2) * x ^ 2) ∂(gaussianReal 0 stdVar) = Real.sqrt 2 := by
  rw [stdGaussianMeasure_one_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun x : ℝ ↦ (ENNReal.ofReal (Real.exp (-Real.pi * x ^ 2))).toReal •
      Real.exp ((Real.pi / 2) * x ^ 2)) = fun x : ℝ ↦ Real.exp (-(Real.pi / 2) * x ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq, integral_gaussian (Real.pi / 2)]
  congr 1; have := Real.pi_ne_zero; field_simp

private lemma integrable_exp_half_pi_sq_gaussian :
    Integrable (fun x : ℝ ↦ Real.exp ((Real.pi / 2) * x ^ 2)) (gaussianReal 0 stdVar) := by
  rw [stdGaussianMeasure_one_eq_withDensity]
  let g : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp (-Real.pi * x ^ 2), Real.exp_nonneg _⟩
  have hg_eq : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * x ^ 2))) =
      fun x ↦ (g x : ℝ≥0∞) := by
    ext x; rw [ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _)]; rfl
  rw [hg_eq, integrable_withDensity_iff_integrable_smul₀ (by fun_prop)]
  have heq : (fun x : ℝ ↦ g x • Real.exp ((Real.pi / 2) * x ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(Real.pi / 2) * x ^ 2) := by
    ext x; change Real.exp (-Real.pi * x ^ 2) * Real.exp ((Real.pi / 2) * x ^ 2) = _
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (by positivity)

private lemma integral_exp_half_pi_sum_sq (k : ℕ) :
    ∫ x : Fin k → ℝ, Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2) ∂(stdGaussianMeasure k) =
      (Real.sqrt 2) ^ k := by
  have hfun : (fun x : Fin k → ℝ ↦ Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2)) =
      fun x ↦ ∏ i : Fin k, Real.exp ((Real.pi / 2) * x i ^ 2) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun, stdGaussianMeasure_eq_pi,
    MeasureTheory.integral_fin_nat_prod_eq_prod (E := fun _ ↦ ℝ)
      (f := fun _ t ↦ Real.exp ((Real.pi / 2) * t ^ 2))]
  simp [integral_exp_half_pi_sq_gaussian]

private lemma integrable_exp_half_pi_sum_sq (k : ℕ) :
    Integrable (fun x : Fin k → ℝ ↦ Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2))
      (stdGaussianMeasure k) := by
  have hfun : (fun x : Fin k → ℝ ↦ Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2)) =
      fun x ↦ ∏ i : Fin k, Real.exp ((Real.pi / 2) * x i ^ 2) := by
    ext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [hfun, stdGaussianMeasure_eq_pi]
  exact Integrable.fin_nat_prod (fun _ ↦ integrable_exp_half_pi_sq_gaussian)

private lemma stdGaussianMeasure_norm_gt_sqrt_le (k : ℕ) :
    (stdGaussianMeasure k).real {x : Fin k → ℝ | Real.sqrt k < Real.sqrt (∑ i : Fin k, x i ^ 2)} ≤
      Real.exp (-(k : ℝ) / 8) := by
  set S := {x : Fin k → ℝ | Real.sqrt k < Real.sqrt (∑ i : Fin k, x i ^ 2)}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have hmarkov : Real.exp ((Real.pi / 2) * (k : ℝ)) * (stdGaussianMeasure k).real S ≤
      (Real.sqrt 2) ^ k := by
    rw [← integral_exp_half_pi_sum_sq k]
    calc Real.exp ((Real.pi / 2) * (k : ℝ)) * (stdGaussianMeasure k).real S
        = ∫ _ in S, Real.exp ((Real.pi / 2) * (k : ℝ)) ∂(stdGaussianMeasure k) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in S, Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2) ∂(stdGaussianMeasure k) :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            (integrable_exp_half_pi_sum_sq k).integrableOn hS_meas fun x hx ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                ((Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg k)).mp hx).le (by positivity))
      _ ≤ ∫ x, Real.exp ((Real.pi / 2) * ∑ i : Fin k, x i ^ 2) ∂(stdGaussianMeasure k) :=
          setIntegral_le_integral (integrable_exp_half_pi_sum_sq k)
            (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  have hbase : Real.sqrt 2 * Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(1 : ℝ) / 8) := by
    have hexp_ge : (2 : ℝ) ≤ Real.exp (Real.pi - 1 / 4) := by
      linarith [Real.add_one_le_exp (Real.pi - 1 / 4), Real.pi_gt_three]
    refine le_of_sq_le_sq ?_ (Real.exp_nonneg _)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (2 * -(Real.pi / 2)))
    rw [← Real.exp_add] at h1; convert h1 using 2; ring
  calc (stdGaussianMeasure k).real S
      = (Real.exp ((Real.pi / 2) * (k : ℝ)) * (stdGaussianMeasure k).real S) *
          Real.exp (-((Real.pi / 2) * (k : ℝ))) := by
        rw [mul_assoc, mul_comm ((stdGaussianMeasure k).real S), ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ (Real.sqrt 2) ^ k * Real.exp (-((Real.pi / 2) * (k : ℝ))) :=
        mul_le_mul_of_nonneg_right hmarkov (Real.exp_nonneg _)
    _ = (Real.sqrt 2 * Real.exp (-(Real.pi / 2))) ^ k := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ (Real.exp (-(1 : ℝ) / 8)) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = Real.exp (-(k : ℝ) / 8) := by rw [← Real.exp_nat_mul]; congr 1; ring

private lemma stdGaussianMeasure_eq_volume_withDensity (k : ℕ) :
    stdGaussianMeasure k =
      volume.withDensity
        (fun x : Fin k → ℝ ↦ ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin k, x i ^ 2))) := by
  rw [stdGaussianMeasure_eq_pi]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∀ x : Fin k → ℝ,
      (Set.univ.pi s).indicator (fun x ↦ Real.exp (-Real.pi * ∑ i : Fin k, x i ^ 2)) x =
        ∏ i : Fin k, (s i).indicator (fun t ↦ Real.exp (-Real.pi * t ^ 2)) (x i) := fun x ↦ by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦
        (Set.indicator_of_mem (hx i trivial) (fun t ↦ Real.exp (-Real.pi * t ^ 2))).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem hi (fun t ↦ Real.exp (-Real.pi * t ^ 2)))).symm
  have hprod_int : Integrable (fun x : Fin k → ℝ ↦ Real.exp (-Real.pi * ∑ i : Fin k, x i ^ 2))
      volume := by
    have heq : (fun x : Fin k → ℝ ↦ Real.exp (-Real.pi * ∑ i : Fin k, x i ^ 2)) =
        fun x ↦ ∏ i : Fin k, Real.exp (-Real.pi * x i ^ 2) := by
      ext x; rw [Finset.mul_sum, Real.exp_sum]
    rw [heq, volume_pi]
    exact Integrable.fin_nat_prod (μ := fun _ : Fin k ↦ (volume : Measure ℝ))
      (fun _ ↦ integrable_exp_neg_mul_sq Real.pi_pos)
  have hofReal_ind : ∀ {α : Type} (u : Set α) (g : α → ℝ) (t : α),
      u.indicator (fun x ↦ ENNReal.ofReal (g x)) t = ENNReal.ofReal (u.indicator g t) :=
    fun u g t ↦ by by_cases ht : t ∈ u <;> simp [ht]
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs),
    lintegral_congr fun x ↦
      hofReal_ind (Set.univ.pi s) (fun x ↦ Real.exp (-Real.pi * ∑ i : Fin k, x i ^ 2)) x,
    ← ofReal_integral_eq_lintegral_ofReal (hprod_int.indicator (MeasurableSet.univ_pi hs))
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) x)]
  simp_rw [hind]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ integral_nonneg fun t ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) t)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [stdGaussianMeasure_one_eq_withDensity, withDensity_apply _ (hs i),
    ← lintegral_indicator (hs i),
    lintegral_congr fun t ↦ hofReal_ind (s i) (fun t ↦ Real.exp (-Real.pi * t ^ 2)) t,
    ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_mul_sq Real.pi_pos).indicator (hs i))
      (ae_of_all _ fun t ↦ Set.indicator_nonneg (fun _ _ ↦ Real.exp_nonneg _) t)]

private lemma two_dim_gaussian_ball_zero_four :
    (1 / 2 : ℝ) ≤ (stdGaussianMeasure 2).real {z : Fin 2 → ℝ | ‖WithLp.toLp 2 z‖ < 4} := by
  set B := {z : Fin 2 → ℝ | ‖WithLp.toLp 2 z‖ < 4}
  have hB_meas : MeasurableSet B := (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hcompl : (stdGaussianMeasure 2).real Bᶜ ≤ 1 / 2 := by
    have hmarkov : Real.exp (8 * Real.pi) * (stdGaussianMeasure 2).real Bᶜ ≤ 2 := by
      have hint2 : ∫ z : Fin 2 → ℝ, Real.exp ((Real.pi / 2) * ∑ i : Fin 2, z i ^ 2)
          ∂(stdGaussianMeasure 2) = 2 := by
        rw [integral_exp_half_pi_sum_sq 2, Real.sq_sqrt (by norm_num)]
      rw [← hint2]
      calc
        Real.exp (8 * Real.pi) * (stdGaussianMeasure 2).real Bᶜ
            = ∫ _ in Bᶜ, Real.exp (8 * Real.pi) ∂(stdGaussianMeasure 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in Bᶜ, Real.exp ((Real.pi / 2) * ∑ i : Fin 2, z i ^ 2) ∂(stdGaussianMeasure 2) := by
              refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
                (integrable_exp_half_pi_sum_sq 2).integrableOn hB_meas.compl fun z hz ↦ ?_
              simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hz
              have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin 2, z i ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
              have hsq : (16 : ℝ) ≤ ∑ i : Fin 2, z i ^ 2 := by nlinarith
              exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
        _ ≤ ∫ z, Real.exp ((Real.pi / 2) * ∑ i : Fin 2, z i ^ 2) ∂(stdGaussianMeasure 2) :=
              setIntegral_le_integral (integrable_exp_half_pi_sum_sq 2)
                (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    have hexp_ge : (4 : ℝ) ≤ Real.exp (8 * Real.pi) := by
      linarith [Real.add_one_le_exp (8 * Real.pi), Real.pi_gt_three]
    nlinarith [ENNReal.toReal_nonneg (a := stdGaussianMeasure 2 Bᶜ)]
  have hadd := measureReal_add_measureReal_compl (μ := stdGaussianMeasure 2) hB_meas
  have huniv : (stdGaussianMeasure 2).real Set.univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  linarith

private lemma two_dim_ball_measure_ratio {s : ℝ} (hs : 0 < s) (hs_lt : s < 1 / 2)
    (w : Fin 2 → ℝ) :
    stdGaussianMeasure 2 {z | ‖WithLp.toLp 2 (z - w)‖ ≤ s} ≤
      ENNReal.ofReal (8 * s ^ 2) * stdGaussianMeasure 2 {z | ‖WithLp.toLp 2 (z - w)‖ < 8} := by
  let C : Set (Fin 2 → ℝ) := {z | ‖WithLp.toLp 2 (z - w)‖ ≤ s}
  let B : Set (Fin 2 → ℝ) := {z | ‖WithLp.toLp 2 (z - w)‖ < 8}
  have hC_meas : MeasurableSet C := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hvol_C : volume C = ENNReal.ofReal (Real.pi * s ^ 2) := by
    have hpre : C = (WithLp.toLp 2) ⁻¹' Metric.closedBall (WithLp.toLp 2 w) s := by
      ext z; simp [C, dist_eq_norm, WithLp.toLp_sub]
    rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
      EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hs.le,
      ← ENNReal.ofReal_mul (sq_nonneg s), mul_comm]
  by_cases hw4 : ‖WithLp.toLp 2 w‖ ≤ 4
  · have hC_le : stdGaussianMeasure 2 C ≤ ENNReal.ofReal (Real.pi * s ^ 2) := by
      rw [stdGaussianMeasure_eq_volume_withDensity, withDensity_apply _ hC_meas]
      calc
        ∫⁻ z in C, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin 2, z i ^ 2))
            ≤ ∫⁻ _ in C, 1 := setLIntegral_mono' hC_meas fun z _ ↦ by
              rw [← ENNReal.ofReal_one]
              have hsum : 0 ≤ ∑ i : Fin 2, z i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
        _ = ENNReal.ofReal (Real.pi * s ^ 2) := by simp [hvol_C]
    have hB_ge : ENNReal.ofReal (1 / 2) ≤ stdGaussianMeasure 2 B := by
      have hsub : {z : Fin 2 → ℝ | ‖WithLp.toLp 2 z‖ < 4} ⊆ B := fun z hz ↦ by
        have htri : ‖WithLp.toLp 2 (z - w)‖ ≤ ‖WithLp.toLp 2 z‖ + ‖WithLp.toLp 2 w‖ := by
          rw [WithLp.toLp_sub]; exact norm_sub_le _ _
        have hz' : ‖WithLp.toLp 2 z‖ < 4 := hz
        change ‖WithLp.toLp 2 (z - w)‖ < 8; linarith
      calc
        ENNReal.ofReal (1 / 2)
            ≤ ENNReal.ofReal ((stdGaussianMeasure 2).real {z | ‖WithLp.toLp 2 z‖ < 4}) :=
              ENNReal.ofReal_le_ofReal two_dim_gaussian_ball_zero_four
        _ = stdGaussianMeasure 2 {z | ‖WithLp.toLp 2 z‖ < 4} := by
              rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        _ ≤ stdGaussianMeasure 2 B := measure_mono hsub
    calc
      stdGaussianMeasure 2 C ≤ ENNReal.ofReal (Real.pi * s ^ 2) := hC_le
      _ ≤ ENNReal.ofReal (8 * s ^ 2) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_lt_four, sq_nonneg s])
      _ ≤ ENNReal.ofReal (8 * s ^ 2) * stdGaussianMeasure 2 B := mul_le_mul_right hB_ge _
  · push Not at hw4
    set nw := ‖WithLp.toLp 2 w‖
    have hnw_pos : 0 < nw := by linarith
    set wstar : Fin 2 → ℝ := (1 - 4 / nw) • w
    let Bstar : Set (Fin 2 → ℝ) := {z | ‖WithLp.toLp 2 (z - wstar)‖ < 2}
    have hBstar_meas : MeasurableSet Bstar :=
      (isOpen_lt (by fun_prop) continuous_const).measurableSet
    have hBstar_sub : Bstar ⊆ B := fun z hz ↦ by
      have hdiff : WithLp.toLp 2 (wstar - w) = (-(4 / nw)) • WithLp.toLp 2 w := by
        ext i; simp [wstar]; ring
      have hnw_diff : ‖WithLp.toLp 2 (wstar - w)‖ = 4 := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
        change 4 / nw * nw = 4; field_simp
      have htri : ‖WithLp.toLp 2 (z - w)‖ ≤
          ‖WithLp.toLp 2 (z - wstar)‖ + ‖WithLp.toLp 2 (wstar - w)‖ := by
        have : WithLp.toLp 2 (z - w) = WithLp.toLp 2 (z - wstar) + WithLp.toLp 2 (wstar - w) := by
          ext i; simp
        rw [this]; exact norm_add_le _ _
      have hz' : ‖WithLp.toLp 2 (z - wstar)‖ < 2 := hz
      change ‖WithLp.toLp 2 (z - w)‖ < 8; linarith
    have hnwstar : ‖WithLp.toLp 2 wstar‖ = nw - 4 := by
      have h1 : WithLp.toLp 2 wstar = (1 - 4 / nw) • WithLp.toLp 2 w := by ext i; simp [wstar]
      rw [h1, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by rw [sub_pos, div_lt_one hnw_pos]; exact hw4)]
      change (1 - 4 / nw) * nw = nw - 4; field_simp
    set c₀ := Real.exp (-Real.pi * (nw - 2) ^ 2)
    have hC_le : stdGaussianMeasure 2 C ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (Real.pi * s ^ 2) := by
      rw [stdGaussianMeasure_eq_volume_withDensity, withDensity_apply _ hC_meas, ← hvol_C]
      calc
        ∫⁻ z in C, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin 2, z i ^ 2))
            ≤ ∫⁻ _ in C, ENNReal.ofReal c₀ := setLIntegral_mono' hC_meas fun z hz ↦ by
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              have hz_le : ‖WithLp.toLp 2 (z - w)‖ ≤ s := hz
              have htri : nw ≤ ‖WithLp.toLp 2 z‖ + ‖WithLp.toLp 2 (z - w)‖ := by
                have : WithLp.toLp 2 w = WithLp.toLp 2 z - WithLp.toLp 2 (z - w) := by ext i; simp
                calc nw = ‖WithLp.toLp 2 z - WithLp.toLp 2 (z - w)‖ := by rw [← this]
                  _ ≤ ‖WithLp.toLp 2 z‖ + ‖WithLp.toLp 2 (z - w)‖ := norm_sub_le _ _
              have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin 2, z i ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
              have h1 : nw - 2 ≤ ‖WithLp.toLp 2 z‖ := by linarith
              have h2 : (nw - 2) ^ 2 ≤ ∑ i : Fin 2, z i ^ 2 := by rw [← hnorm]; nlinarith
              nlinarith [Real.pi_pos]
        _ = ENNReal.ofReal c₀ * volume C := by simp
    have hvol_Bstar : volume Bstar = ENNReal.ofReal (4 * Real.pi) := by
      have hpre : Bstar = (WithLp.toLp 2) ⁻¹' Metric.ball (WithLp.toLp 2 wstar) 2 := by
        ext z; simp [Bstar, dist_eq_norm, WithLp.toLp_sub]
      rw [hpre, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
        Metric.isOpen_ball.measurableSet.nullMeasurableSet, EuclideanSpace.volume_ball_fin_two,
        ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2)]
      congr 1; norm_num
    have hB_ge : ENNReal.ofReal c₀ * ENNReal.ofReal (4 * Real.pi) ≤ stdGaussianMeasure 2 B := by
      calc
        ENNReal.ofReal c₀ * ENNReal.ofReal (4 * Real.pi)
            = ∫⁻ _ in Bstar, ENNReal.ofReal c₀ := by rw [setLIntegral_const, hvol_Bstar]
        _ ≤ ∫⁻ z in Bstar, ENNReal.ofReal (Real.exp (-Real.pi * ∑ i : Fin 2, z i ^ 2)) :=
            setLIntegral_mono' hBstar_meas fun z hz ↦ by
              refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
              have hz_lt : ‖WithLp.toLp 2 (z - wstar)‖ < 2 := hz
              have htri : ‖WithLp.toLp 2 z‖ ≤
                  ‖WithLp.toLp 2 (z - wstar)‖ + ‖WithLp.toLp 2 wstar‖ := by
                have : WithLp.toLp 2 z = WithLp.toLp 2 (z - wstar) + WithLp.toLp 2 wstar := by
                  ext i; simp
                rw [this]; exact norm_add_le _ _
              have hnorm : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin 2, z i ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
              have h1 : ‖WithLp.toLp 2 z‖ ≤ nw - 2 := by linarith
              have h2 : ∑ i : Fin 2, z i ^ 2 ≤ (nw - 2) ^ 2 := by
                rw [← hnorm]; nlinarith [norm_nonneg (WithLp.toLp 2 z)]
              nlinarith [Real.pi_pos]
        _ = stdGaussianMeasure 2 Bstar := by
              rw [stdGaussianMeasure_eq_volume_withDensity, withDensity_apply _ hBstar_meas]
        _ ≤ stdGaussianMeasure 2 B := measure_mono hBstar_sub
    calc
      stdGaussianMeasure 2 C ≤ ENNReal.ofReal c₀ * ENNReal.ofReal (Real.pi * s ^ 2) := hC_le
      _ ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal (8 * s ^ 2) * ENNReal.ofReal (4 * Real.pi)) := by
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos, sq_nonneg s])
      _ = ENNReal.ofReal (8 * s ^ 2) * (ENNReal.ofReal c₀ * ENNReal.ofReal (4 * Real.pi)) :=
        mul_left_comm _ _ _
      _ ≤ ENNReal.ofReal (8 * s ^ 2) * stdGaussianMeasure 2 B := mul_le_mul_right hB_ge _

private lemma two_dim_cluster_cover {E : Set (Fin 2 → ℝ)} {s : ℝ} (hs : 0 < s)
    (hE : ¬ ∃ w₁ ∈ E, ∃ w₂ ∈ E,
      s < ‖WithLp.toLp 2 (w₂ - w₁)‖ ∧ ‖WithLp.toLp 2 (w₂ - w₁)‖ ≤ 16) :
    ∃ U : Set (Fin 2 → ℝ), MeasurableSet U ∧ E ⊆ U ∧
      (stdGaussianMeasure 2).real U ≤ 8 * s ^ 2 := by
  by_cases hs_large : (1 : ℝ) / 2 ≤ s
  · refine ⟨Set.univ, MeasurableSet.univ, Set.subset_univ _, ?_⟩
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]; nlinarith
  push Not at hs_large
  let P : Set (Fin 2 → ℝ) → Prop :=
    fun T ↦ T ⊆ E ∧ T.Pairwise (fun x y ↦ 16 < ‖WithLp.toLp 2 (x - y)‖)
  have hchain : ∀ c ⊆ {T | P T}, IsChain (· ⊆ ·) c → ∃ ub ∈ {T | P T}, ∀ T ∈ c, T ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun T hT ↦ (hc hT).1, fun x hx y hy hxy ↦ ?_⟩,
      fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
    rcases Set.mem_sUnion.mp hx with ⟨T₁, hT₁, hx₁⟩
    rcases Set.mem_sUnion.mp hy with ⟨T₂, hT₂, hy₂⟩
    rcases hch.total hT₁ hT₂ with h12 | h21
    · exact (hc hT₂).2 (h12 hx₁) hy₂ hxy
    · exact (hc hT₁).2 hx₁ (h21 hy₂) hxy
  obtain ⟨W, hW, hW_max⟩ := zorn_subset {T | P T} hchain
  let C : (Fin 2 → ℝ) → Set (Fin 2 → ℝ) := fun w ↦ {z | ‖WithLp.toLp 2 (z - w)‖ ≤ s}
  let B : (Fin 2 → ℝ) → Set (Fin 2 → ℝ) := fun w ↦ {z | ‖WithLp.toLp 2 (z - w)‖ < 8}
  have hdisj : W.PairwiseDisjoint B := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    have hsep : 16 < ‖WithLp.toLp 2 (w₁ - w₂)‖ := hW.2 hw₁ hw₂ hne
    have htri :
        ‖WithLp.toLp 2 (w₁ - w₂)‖ ≤ ‖WithLp.toLp 2 (z - w₁)‖ + ‖WithLp.toLp 2 (z - w₂)‖ := by
      have : WithLp.toLp 2 (w₁ - w₂) = -(WithLp.toLp 2 (z - w₁)) + WithLp.toLp 2 (z - w₂) := by
        ext i; simp
      rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hz1' : ‖WithLp.toLp 2 (z - w₁)‖ < 8 := hz₁
    have hz2' : ‖WithLp.toLp 2 (z - w₂)‖ < 8 := hz₂
    linarith
  have hW_count : W.Countable := hdisj.countable_of_isOpen
    (fun _ _ ↦ isOpen_lt (by fun_prop) continuous_const) (fun w _ ↦ ⟨w, by simp [B]⟩)
  have hcover : E ⊆ ⋃ w ∈ W, C w := by
    intro x hx
    by_cases hxW : x ∈ W
    · exact Set.mem_biUnion hxW (by simp [C, hs.le])
    · have hex : ∃ w ∈ W, ‖WithLp.toLp 2 (x - w)‖ ≤ 16 := by
        by_contra hno; push Not at hno
        have hP : P (insert x W) := ⟨Set.insert_subset hx hW.1, fun a ha b hb hab ↦ by
          rcases Set.mem_insert_iff.mp ha with ha' | haW <;>
            rcases Set.mem_insert_iff.mp hb with hb' | hbW
          · exact absurd (ha'.trans hb'.symm) hab
          · rw [ha']; exact hno b hbW
          · rw [hb']
            have hsym : ‖WithLp.toLp 2 (a - x)‖ = ‖WithLp.toLp 2 (x - a)‖ := by
              rw [← norm_neg]; congr 1; ext i; simp
            rw [hsym]; exact hno a haW
          · exact hW.2 haW hbW hab⟩
        exact hxW (hW_max hP (Set.subset_insert x W) (Set.mem_insert x W))
      obtain ⟨w, hwW, hdist⟩ := hex
      refine Set.mem_biUnion hwW ?_
      change ‖WithLp.toLp 2 (x - w)‖ ≤ s
      by_contra hgt; push Not at hgt
      exact hE ⟨w, hW.1 hwW, x, hx, hgt, hdist⟩
  let U := ⋃ w ∈ W, C w
  have hU_meas : MeasurableSet U :=
    MeasurableSet.biUnion hW_count fun _ _ ↦
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hU_bound : stdGaussianMeasure 2 U ≤ ENNReal.ofReal (8 * s ^ 2) := by
    have : Countable W := hW_count.to_subtype
    calc
      stdGaussianMeasure 2 U = stdGaussianMeasure 2 (⋃ w : W, C w.1) := by
        congr 1; ext z; simp [U]
      _ ≤ ∑' w : W, stdGaussianMeasure 2 (C w.1) := measure_iUnion_le _
      _ ≤ ∑' w : W, ENNReal.ofReal (8 * s ^ 2) * stdGaussianMeasure 2 (B w.1) :=
        tsum_le_tsum fun w ↦ two_dim_ball_measure_ratio hs hs_large w.1
      _ = ENNReal.ofReal (8 * s ^ 2) * ∑' w : W, stdGaussianMeasure 2 (B w.1) :=
        ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (8 * s ^ 2) * stdGaussianMeasure 2 (⋃ w : W, B w.1) := by
        rw [measure_iUnion (f := fun w : W ↦ B w.1)
          (fun a b hab ↦ hdisj a.2 b.2 (fun h ↦ hab (Subtype.ext h)))
          (fun _ ↦ (isOpen_lt (by fun_prop) continuous_const).measurableSet)]
      _ ≤ ENNReal.ofReal (8 * s ^ 2) * 1 :=
        mul_le_mul_right ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) _
      _ = ENNReal.ofReal (8 * s ^ 2) := mul_one _
  exact ⟨U, hU_meas, hcover, by
    rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU_bound⟩

private def appendMeasurableEquiv (k : ℕ) :
    ((Fin k → ℝ) × (Fin 2 → ℝ)) ≃ᵐ (Fin (k + 2) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun x := (fun i ↦ x (Fin.castAdd 2 i), fun j ↦ x (Fin.natAdd k j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv x := by
    ext i
    refine Fin.addCases (fun j ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) i
  measurable_toFun := Measurable.of_eval fun i ↦
    Fin.addCases
      (fun j ↦ by
        change Measurable fun p : (Fin k → ℝ) × (Fin 2 → ℝ) ↦ Fin.append p.1 p.2 (Fin.castAdd 2 j)
        simp_rw [Fin.append_left]; exact (measurable_pi_apply j).comp measurable_fst)
      (fun j ↦ by
        change Measurable fun p : (Fin k → ℝ) × (Fin 2 → ℝ) ↦ Fin.append p.1 p.2 (Fin.natAdd k j)
        simp_rw [Fin.append_right]; exact (measurable_pi_apply j).comp measurable_snd) i
  measurable_invFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castAdd 2 i)).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply (Fin.natAdd k j))

private lemma stdGaussianMeasure_append_map (k : ℕ) :
    ((stdGaussianMeasure k).prod (stdGaussianMeasure 2)).map (appendMeasurableEquiv k) =
      stdGaussianMeasure (k + 2) := by
  symm
  rw [stdGaussianMeasure_eq_pi]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply (appendMeasurableEquiv k).measurable (MeasurableSet.univ_pi hs)]
  have hpre : (appendMeasurableEquiv k) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i : Fin k ↦ s (Fin.castAdd 2 i)) ×ˢ
        (Set.univ.pi fun j : Fin 2 ↦ s (Fin.natAdd k j)) := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, appendMeasurableEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    refine ⟨fun h ↦ ⟨fun i ↦ by simpa [Fin.append_left] using h (Fin.castAdd 2 i),
        fun j ↦ by simpa [Fin.append_right] using h (Fin.natAdd k j)⟩,
      fun ⟨hu, hv⟩ i ↦ Fin.addCases (fun j ↦ by simpa [Fin.append_left] using hu j)
        (fun j ↦ by simpa [Fin.append_right] using hv j) i⟩
  rw [hpre, Measure.prod_prod, stdGaussianMeasure_eq_pi, stdGaussianMeasure_eq_pi,
    Measure.pi_pi, Measure.pi_pi, Fin.prod_univ_add]

private lemma fin_two_vec_eq (v : Fin 2 → ℝ) : ![v 0, v 1] = v := by
  ext i; fin_cases i <;> rfl

private lemma append_sub_mem_gaussianCylinder {k : ℕ} {s : ℝ} {u₁ u₂ : Fin k → ℝ}
    {v₁ v₂ : Fin 2 → ℝ} (hu : Real.sqrt (∑ i : Fin k, (u₂ i - u₁ i) ^ 2) ≤ 2 * Real.sqrt k)
    (hvs : s < ‖WithLp.toLp 2 (v₂ - v₁)‖) (hv16 : ‖WithLp.toLp 2 (v₂ - v₁)‖ ≤ 16) :
    Fin.append u₂ v₂ - Fin.append u₁ v₁ ∈
      gaussianCylinder k (2 * Real.sqrt k) 16 \ gaussianCylinder k (2 * Real.sqrt k) s := by
  have hfirst : ∀ i : Fin k, (Fin.append u₂ v₂ - Fin.append u₁ v₁) (Fin.castAdd 2 i) =
      u₂ i - u₁ i := fun i ↦ by simp [Fin.append_left]
  have hlast0 : (Fin.append u₂ v₂ - Fin.append u₁ v₁) ⟨k, by omega⟩ = v₂ 0 - v₁ 0 := by
    rw [show (⟨k, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 0 by ext; simp]; simp [Fin.append_right]
  have hlast1 : (Fin.append u₂ v₂ - Fin.append u₁ v₁) ⟨k + 1, by omega⟩ = v₂ 1 - v₁ 1 := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.natAdd k 1 by ext; simp]
    simp [Fin.append_right]
  have hnorm2 : Real.sqrt ((v₂ 0 - v₁ 0) ^ 2 + (v₂ 1 - v₁ 1) ^ 2) = ‖WithLp.toLp 2 (v₂ - v₁)‖ := by
    rw [EuclideanSpace.norm_eq]; congr 1; rw [Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  simp only [Set.mem_sdiff, mem_gaussianCylinder, hfirst, hlast0, hlast1, hnorm2]
  exact ⟨⟨hu, hv16⟩, fun h ↦ hvs.not_ge h.2⟩

/-- **Gaussian Cylinder Comparison**: if a measurable set $S \subseteq \mathbb{R}^{k+2}$ has no
pair $x, z \in S$ with $z - x \in \Gamma_{2\sqrt{k}, 16} \setminus \Gamma_{2\sqrt{k}, s}$
($s > 0$), then $\gamma_{k+2}(S)$ is bounded by the tail term $8 s^2 e^{-k/8}$ plus
$32 s^2 \sup_{y, a, b} \gamma_k(F_y(S; a, b) - F_y(S; a, b))^{1/4}$. -/
theorem gaussian_cylinder_comparison {k : ℕ} {S : Set (Fin (k + 2) → ℝ)} (hS : MeasurableSet S)
    {s : ℝ} (hs : 0 < s)
    (havoid : ¬ ∃ x ∈ S, ∃ z ∈ S,
      z - x ∈ gaussianCylinder k (2 * Real.sqrt k) 16 \
        gaussianCylinder k (2 * Real.sqrt k) s) :
    (stdGaussianMeasure (k + 2)).real S ≤
      8 * s ^ 2 * Real.exp (-(k : ℝ) / 8) +
        32 * s ^ 2 * ⨆ (y : Fin (k + 2) → ℝ) (a : ℝ) (b : ℝ),
          ((stdGaussianMeasure k).real
            (gaussianCylinderFiber S y a b - gaussianCylinderFiber S y a b)) ^ ((1 : ℝ) / 4) := by
  set e := appendMeasurableEquiv k
  set γk := stdGaussianMeasure k
  set γ2 := stdGaussianMeasure 2
  let g (y : Fin (k + 2) → ℝ) (a b : ℝ) : ℝ :=
    (γk.real (gaussianCylinderFiber S y a b - gaussianCylinderFiber S y a b)) ^ ((1 : ℝ) / 4)
  let M : ℝ := ⨆ y, ⨆ a, ⨆ b, g y a b
  have hM_bdd : ∀ y a b, g y a b ≤ 1 := fun _ _ _ ↦
    Real.rpow_le_one ENNReal.toReal_nonneg measureReal_le_one (by norm_num)
  have hM_le : ∀ y a b, g y a b ≤ M := fun y a b ↦
    (le_ciSup (f := fun b' ↦ g y a b') ⟨1, by rintro _ ⟨b', rfl⟩; exact hM_bdd y a b'⟩ b).trans <|
    (le_ciSup (f := fun a' ↦ ⨆ b', g y a' b')
      ⟨1, by rintro _ ⟨a', rfl⟩; exact ciSup_le fun b' ↦ hM_bdd y a' b'⟩ a).trans <|
    le_ciSup (f := fun y' ↦ ⨆ a', ⨆ b', g y' a' b')
      ⟨1, by rintro _ ⟨y', rfl⟩; exact ciSup_le fun a' ↦ ciSup_le fun b' ↦ hM_bdd y' a' b'⟩ y
  have hM_nonneg : 0 ≤ M := (Real.rpow_nonneg ENNReal.toReal_nonneg _).trans (hM_le 0 0 0)
  let A_big : Set (Fin k → ℝ) := {u | Real.sqrt k < Real.sqrt (∑ i : Fin k, u i ^ 2)}
  have hAbig_meas : MeasurableSet A_big := measurableSet_lt measurable_const (by fun_prop)
  let T := e ⁻¹' S
  let T₁ := T ∩ (A_big ×ˢ Set.univ)
  let T₂ := T ∩ (A_bigᶜ ×ˢ Set.univ)
  have hT₁_meas : MeasurableSet T₁ :=
    (hS.preimage e.measurable).inter (hAbig_meas.prod MeasurableSet.univ)
  have hT₂_meas : MeasurableSet T₂ :=
    (hS.preimage e.measurable).inter (hAbig_meas.compl.prod MeasurableSet.univ)
  have hT₁_bound : (γk.prod γ2) T₁ ≤ ENNReal.ofReal (8 * s ^ 2 * Real.exp (-(k : ℝ) / 8)) := by
    rw [Measure.prod_apply hT₁_meas]
    calc ∫⁻ u, γ2 (Prod.mk u ⁻¹' T₁) ∂γk
        ≤ ∫⁻ u, A_big.indicator (fun _ ↦ ENNReal.ofReal (8 * s ^ 2)) u ∂γk :=
          lintegral_mono fun u ↦ by
            by_cases hu : u ∈ A_big
            · rw [Set.indicator_of_mem hu]
              have hEu : ¬ ∃ v₁ ∈ {v | Fin.append u v ∈ S}, ∃ v₂ ∈ {v | Fin.append u v ∈ S},
                  s < ‖WithLp.toLp 2 (v₂ - v₁)‖ ∧ ‖WithLp.toLp 2 (v₂ - v₁)‖ ≤ 16 := by
                rintro ⟨v₁, hv₁, v₂, hv₂, hvs, hv16⟩
                exact havoid ⟨Fin.append u v₁, hv₁, Fin.append u v₂, hv₂,
                  append_sub_mem_gaussianCylinder (by simp) hvs hv16⟩
              obtain ⟨U, _, hsubU, hU_le⟩ := two_dim_cluster_cover hs hEu
              calc γ2 (Prod.mk u ⁻¹' T₁) ≤ γ2 U := measure_mono (fun v hv ↦ hsubU hv.1)
                _ = ENNReal.ofReal (γ2.real U) := by
                      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top γ2 _)]
                _ ≤ ENNReal.ofReal (8 * s ^ 2) := ENNReal.ofReal_le_ofReal hU_le
            · rw [Set.indicator_of_notMem hu,
                show Prod.mk u ⁻¹' T₁ = ∅ by ext v; simp [T₁, hu], measure_empty]
      _ = ENNReal.ofReal (8 * s ^ 2) * ENNReal.ofReal (γk.real A_big) := by
            rw [lintegral_indicator hAbig_meas, setLIntegral_const, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top γk _)]
      _ ≤ ENNReal.ofReal (8 * s ^ 2) * ENNReal.ofReal (Real.exp (-(k : ℝ) / 8)) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal (stdGaussianMeasure_norm_gt_sqrt_le k)) _
      _ = ENNReal.ofReal (8 * s ^ 2 * Real.exp (-(k : ℝ) / 8)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
  have hT₂_bound : (γk.prod γ2) T₂ ≤ ENNReal.ofReal (32 * s ^ 2 * M) := by
    let E₀ : Set (Fin 2 → ℝ) := {v | ∃ u : Fin k → ℝ, u ∉ A_big ∧ Fin.append u v ∈ S}
    have hE₀_avoid : ¬ ∃ v₁ ∈ E₀, ∃ v₂ ∈ E₀,
        s < ‖WithLp.toLp 2 (v₂ - v₁)‖ ∧ ‖WithLp.toLp 2 (v₂ - v₁)‖ ≤ 16 := by
      rintro ⟨v₁, ⟨u₁, hu₁, hS₁⟩, v₂, ⟨u₂, hu₂, hS₂⟩, hvs, hv16⟩
      refine havoid ⟨Fin.append u₁ v₁, hS₁, Fin.append u₂ v₂, hS₂,
        append_sub_mem_gaussianCylinder ?_ hvs hv16⟩
      simp only [A_big, Set.mem_ofPred_eq, not_lt] at hu₁ hu₂
      have hnorm : ∀ w : Fin k → ℝ, Real.sqrt (∑ i : Fin k, w i ^ 2) = ‖WithLp.toLp 2 w‖ :=
        fun w ↦ by rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hnorm] at hu₁ hu₂
      have hdn : Real.sqrt (∑ i : Fin k, (u₂ i - u₁ i) ^ 2) =
          ‖WithLp.toLp 2 u₂ - WithLp.toLp 2 u₁‖ := by
        rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hdn]; exact (norm_sub_le _ _).trans (by linarith)
    obtain ⟨U, hU_meas, hE₀U, hU_le⟩ := two_dim_cluster_cover hs hE₀_avoid
    rw [Measure.prod_apply_symm hT₂_meas]
    calc ∫⁻ v, γk ((fun u ↦ (u, v)) ⁻¹' T₂) ∂γ2
        ≤ ∫⁻ v, U.indicator (fun _ ↦ ENNReal.ofReal M) v ∂γ2 :=
          lintegral_mono fun v ↦ by
            by_cases hv : v ∈ U
            · rw [Set.indicator_of_mem hv]
              let F := gaussianCylinderFiber S 0 (v 0) (v 1)
              have hF_meas : MeasurableSet F := by
                have hm1 : Measurable (fun u : Fin k → ℝ ↦ Fin.append u ![v 0, v 1]) := by
                  change Measurable (fun u ↦ e (u, ![v 0, v 1]))
                  exact e.measurable.comp (measurable_id.prodMk measurable_const)
                exact hS.preimage (hm1.add measurable_const)
              have hsubF : (fun u ↦ (u, v)) ⁻¹' T₂ ⊆ F := fun u hu ↦ by
                change Fin.append u ![v 0, v 1] + 0 ∈ S
                rw [add_zero, fin_two_vec_eq]; exact hu.1
              have hF_le : γk.real F ≤ M := by
                have hsq := stdGaussianMeasure_sq_le_diff hF_meas
                set y := γk.real (F - F)
                have hx_le : γk.real F ≤ y ^ ((1 : ℝ) / 2) := by
                  rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hsq
                have hsqrt_le : y ^ ((1 : ℝ) / 2) ≤ y ^ ((1 : ℝ) / 4) := by
                  by_cases hyz : y = 0
                  · simp [hyz]
                  · exact Real.rpow_le_rpow_of_exponent_ge
                      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hyz)) measureReal_le_one
                      (by norm_num)
                exact hx_le.trans (hsqrt_le.trans (hM_le 0 (v 0) (v 1)))
              calc γk ((fun u ↦ (u, v)) ⁻¹' T₂) ≤ γk F := measure_mono hsubF
                _ = ENNReal.ofReal (γk.real F) := by
                      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top γk _)]
                _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hF_le
            · rw [Set.indicator_of_notMem hv,
                show (fun u ↦ (u, v)) ⁻¹' T₂ = ∅ by
                  ext u; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
                  exact fun hu ↦ hv (hE₀U ⟨u, hu.2.1, hu.1⟩),
                measure_empty]
      _ = ENNReal.ofReal M * ENNReal.ofReal (γ2.real U) := by
            rw [lintegral_indicator hU_meas, setLIntegral_const, measureReal_def,
              ENNReal.ofReal_toReal (measure_ne_top γ2 _)]
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (8 * s ^ 2) :=
            mul_le_mul_right (ENNReal.ofReal_le_ofReal hU_le) _
      _ ≤ ENNReal.ofReal (32 * s ^ 2 * M) := by
            rw [← ENNReal.ofReal_mul hM_nonneg]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg s, hM_nonneg])
  have htotal : stdGaussianMeasure (k + 2) S ≤
      ENNReal.ofReal (8 * s ^ 2 * Real.exp (-(k : ℝ) / 8) + 32 * s ^ 2 * M) := by
    rw [← stdGaussianMeasure_append_map k, Measure.map_apply e.measurable hS]
    have hT_sub : T ⊆ T₁ ∪ T₂ := fun ⟨u, v⟩ huv ↦
      if hu : u ∈ A_big then Or.inl ⟨huv, hu, trivial⟩ else Or.inr ⟨huv, hu, trivial⟩
    calc (γk.prod γ2) T ≤ (γk.prod γ2) T₁ + (γk.prod γ2) T₂ :=
          (measure_mono hT_sub).trans (measure_union_le T₁ T₂)
      _ ≤ ENNReal.ofReal (8 * s ^ 2 * Real.exp (-(k : ℝ) / 8)) + ENNReal.ofReal (32 * s ^ 2 * M) :=
          add_le_add hT₁_bound hT₂_bound
      _ = ENNReal.ofReal (8 * s ^ 2 * Real.exp (-(k : ℝ) / 8) + 32 * s ^ 2 * M) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htotal

/-- Contrapositive form of `gaussian_cylinder_comparison`: if $\gamma_{k+2}(S)$ strictly exceeds
the comparison threshold, then $S$ contains a pair $x, z \in S$ whose difference lies in
$\Gamma_{2\sqrt{k}, 16} \setminus \Gamma_{2\sqrt{k}, s}$. -/
theorem exists_diff_mem_gaussianCylinder_of_lt {k : ℕ} {S : Set (Fin (k + 2) → ℝ)}
    (hS : MeasurableSet S) {s : ℝ} (hs : 0 < s)
    (hlt : 8 * s ^ 2 * Real.exp (-(k : ℝ) / 8) +
        32 * s ^ 2 * ⨆ (y : Fin (k + 2) → ℝ) (a : ℝ) (b : ℝ),
          ((stdGaussianMeasure k).real
            (gaussianCylinderFiber S y a b - gaussianCylinderFiber S y a b)) ^ ((1 : ℝ) / 4) <
      (stdGaussianMeasure (k + 2)).real S) :
    ∃ x ∈ S, ∃ z ∈ S,
      z - x ∈ gaussianCylinder k (2 * Real.sqrt k) 16 \
        gaussianCylinder k (2 * Real.sqrt k) s := by
  by_contra h
  exact (gaussian_cylinder_comparison hS hs h).not_gt hlt

/-! ### Part 2: Linear Projection Small-Ball for Integer Boxes -/

private lemma pow_le_two_exp_mul_gamma_sq (m : ℕ) (hm : 1 ≤ m) :
    ((m : ℝ) / (2 * Real.exp 1)) ^ m ≤ Real.Gamma ((m : ℝ) / 2 + 1) ^ 2 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => omega
    | 1 =>
      simp only [Nat.cast_one, pow_one]
      have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = Real.sqrt Real.pi / 2 := by
        rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
      rw [hG, div_pow, Real.sq_sqrt Real.pi_pos.le, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.pi_gt_three]
    | 2 =>
      simp only [Nat.cast_ofNat]
      have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
        rw [show (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp
      rw [hG, one_pow]
      exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr
        (by linarith [Real.add_one_le_exp (1 : ℝ)]))
    | m + 3 =>
      have hih := ih (m + 1) (by omega) (by omega)
      have hstep : Real.Gamma (((m + 3 : ℕ) : ℝ) / 2 + 1) =
          (((m + 1 : ℕ) : ℝ) / 2 + 1) * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + 1) := by
        rw [show ((m + 3 : ℕ) : ℝ) / 2 + 1 = (((m + 1 : ℕ) : ℝ) / 2 + 1) + 1 by push_cast; ring,
          Real.Gamma_add_one (by positivity)]
      rw [hstep, mul_pow]
      have hratio : (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ Real.exp 2 := by
        have hbase : ((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
            Real.exp (2 / ((m + 1 : ℕ) : ℝ)) := by
          rw [show ((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 2 / ((m + 1 : ℕ) : ℝ) + 1 by
            push_cast; field_simp; ring]
          exact Real.add_one_le_exp _
        calc _ ≤ (Real.exp (2 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = Real.exp 2 := by
              rw [← Real.exp_nat_mul]; congr 1
              have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp
      have halg : (((m + 3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (m + 3) =
          (((m + 3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ 2 *
            (((m + 3 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) *
            (((m + 1 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ (m + 1) := by
        rw [show m + 3 = 2 + (m + 1) by omega, pow_add, mul_assoc, ← mul_pow]; congr 2
        have : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      have hcoeff : (((m + 3 : ℕ) : ℝ) / (2 * Real.exp 1)) ^ 2 * Real.exp 2 =
          (((m + 1 : ℕ) : ℝ) / 2 + 1) ^ 2 := by
        have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        push_cast; rw [div_pow, mul_pow, he2]; field_simp; ring
      rw [halg, ← hcoeff]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hih
        (by positivity) (by positivity)

private lemma choose_le_exp_mul_div_pow {p m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose p m : ℝ) ≤ (Real.exp 1 * (p : ℝ) / (m : ℝ)) ^ m := by
  have h1 : (Nat.choose p m : ℝ) ≤ ((p : ℝ) ^ m) / (m.factorial : ℝ) :=
    Nat.choose_le_pow_div m p
  have h2 : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ)) (Nat.cast_nonneg m) m
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_ge : (m : ℝ) ^ m / Real.exp (m : ℝ) ≤ (m.factorial : ℝ) := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ hfact_pos).mp h2
    linarith
  calc (Nat.choose p m : ℝ) ≤ (p : ℝ) ^ m / (m.factorial : ℝ) := h1
    _ ≤ (p : ℝ) ^ m / ((m : ℝ) ^ m / Real.exp (m : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfact_ge
    _ = (Real.exp 1 * (p : ℝ) / (m : ℝ)) ^ m := by
      rw [div_div_eq_mul_div, div_pow, mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm ((p : ℝ) ^ m)]

private lemma card_subbox_mulVec_le {m : ℕ} (hm : 1 ≤ m)
    (Q : Matrix (Fin m) (Fin m) ℝ) (hQ_det : Q.det ≠ 0)
    (hQ_op : ∀ y : EuclideanSpace ℝ (Fin m), ‖Q.toEuclideanLin y‖ ≤ ‖y‖)
    (v : Fin m → ℝ) {R : ℝ} (hR : 0 ≤ R) (B : Fin m → Finset ℤ) :
    ((Finset.univ.filter fun z : (j : Fin m) → B j ↦
        ‖WithLp.toLp 2 (Q *ᵥ (fun j ↦ ((z j : ℤ) : ℝ)) + v)‖ ≤ R).card : ℝ) ≤
      |Q.det|⁻¹ * ((R + Real.sqrt m / 2) ^ m *
        (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set S := Finset.univ.filter fun z : (j : Fin m) → B j ↦
    ‖WithLp.toLp 2 (Q *ᵥ (fun j ↦ ((z j : ℤ) : ℝ)) + v)‖ ≤ R
  let cube : ((j : Fin m) → B j) → Set (EuclideanSpace ℝ (Fin m)) := fun z ↦
    (WithLp.ofLp (p := 2)) ⁻¹' Set.univ.pi
      (fun j ↦ Set.Ioo (((z j : ℤ) : ℝ) - 1 / 2) (((z j : ℤ) : ℝ) + 1 / 2))
  have hcube_meas : ∀ z, MeasurableSet (cube z) := fun _ ↦
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).preimage
      (PiLp.volume_preserving_ofLp (Fin m)).measurable
  have hcube_vol : ∀ z, volume (cube z) = 1 := fun z ↦ by
    rw [(PiLp.volume_preserving_ofLp (Fin m)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Ioo]; norm_num
  have hcube_disj : (S : Set _).PairwiseDisjoint cube := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne; ext j
    have h1 := hy₁ j trivial
    have h2 := hy₂ j trivial
    have hlt : |(((z₁ j : ℤ) - (z₂ j : ℤ) : ℤ) : ℝ)| < 1 := by
      push_cast; rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    rw [← Int.cast_abs] at hlt
    have habs : |(z₁ j : ℤ) - (z₂ j : ℤ)| < 1 := by exact_mod_cast hlt
    rcases abs_lt.mp habs with ⟨ha, hb⟩
    omega
  set E := Q.toEuclideanLin ⁻¹' Metric.closedBall (-WithLp.toLp 2 v) (R + Real.sqrt m / 2)
  have hcube_sub : ∀ z ∈ S, cube z ⊆ E := by
    intro z hz y hy
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [E, Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    let zvec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ ((z j : ℤ) : ℝ))
    have hδ : ‖y - zvec‖ ≤ Real.sqrt m / 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin m, ‖(y - zvec) j‖ ^ 2 ≤ (m : ℝ) / 4 := by
        calc ∑ j : Fin m, ‖(y - zvec) j‖ ^ 2
            ≤ ∑ _j : Fin m, (1 / 4 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
              have hj := hy j trivial
              have habs : |y.ofLp j - ((z j : ℤ) : ℝ)| ≤ 1 / 2 := by
                rw [abs_le]; constructor <;> linarith [hj.1, hj.2]
              change |y.ofLp j - ((z j : ℤ) : ℝ)| ^ 2 ≤ 1 / 4
              nlinarith [abs_nonneg (y.ofLp j - ((z j : ℤ) : ℝ))]
          _ = (m : ℝ) / 4 := by simp [div_eq_mul_inv]
      calc Real.sqrt (∑ j : Fin m, ‖(y - zvec) j‖ ^ 2) ≤ Real.sqrt ((m : ℝ) / 4) :=
            Real.sqrt_le_sqrt hsum
        _ = Real.sqrt m / 2 := by
            rw [Real.sqrt_div (Nat.cast_nonneg m), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hlin : Q.toEuclideanLin y + WithLp.toLp 2 v =
        (Q.toEuclideanLin zvec + WithLp.toLp 2 v) + Q.toEuclideanLin (y - zvec) := by
      rw [map_sub]; abel
    have hz_eq : Q.toEuclideanLin zvec + WithLp.toLp 2 v =
        WithLp.toLp 2 (Q *ᵥ (fun j ↦ ((z j : ℤ) : ℝ)) + v) := by
      ext j; simp [zvec, Matrix.toLpLin_apply]
    rw [hlin, hz_eq]
    exact (norm_add_le _ _).trans (add_le_add hz ((hQ_op (y - zvec)).trans hδ))
  have hdet_lin : LinearMap.det Q.toEuclideanLin = Q.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  set V : ℝ := |Q.det|⁻¹ * ((R + Real.sqrt m / 2) ^ m *
    (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))
  have hvol_E : volume E = ENNReal.ofReal V := by
    rw [Measure.addHaar_preimage_linearMap volume (by rwa [hdet_lin]), hdet_lin, abs_inv,
      EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
  have hcard_enn : (S.card : ℝ≥0∞) ≤ ENNReal.ofReal V := by
    rw [← hvol_E]
    calc (S.card : ℝ≥0∞) = ∑ z ∈ S, volume (cube z) := by simp [hcube_vol]
      _ = volume (⋃ z ∈ S, cube z) :=
          (measure_biUnion_finset hcube_disj (fun z _ ↦ hcube_meas z)).symm
      _ ≤ volume E := measure_mono (Set.iUnion₂_subset hcube_sub)
  have hnn : 0 ≤ V := mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
    (mul_nonneg (pow_nonneg (by positivity) m)
      (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le))
  simpa using ENNReal.toReal_le_of_le_ofReal hnn hcard_enn

private lemma exists_large_minor_projection {q p m : ℕ} (hm : 1 ≤ m) (hmp : m ≤ p)
    (H : Matrix (Fin q) (Fin p) ℝ) :
    ∃ (P : Matrix (Fin m) (Fin p) ℝ) (e_s : Fin m ↪ Fin p),
      (∀ x : Fin p → ℝ,
        H.toEuclideanLin.singularValues (m - 1) * ‖WithLp.toLp 2 (P *ᵥ x)‖ ≤
          ‖WithLp.toLp 2 (H *ᵥ x)‖) ∧
      (∀ y : EuclideanSpace ℝ (Fin m), ‖(P.submatrix id e_s).toEuclideanLin y‖ ≤ ‖y‖) ∧
      (Nat.choose p m : ℝ)⁻¹ ≤ (P.submatrix id e_s).det ^ 2 := by
  classical
  set T := H.toEuclideanLin
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hfin
  let P : Matrix (Fin m) (Fin p) ℝ := Matrix.of fun j i ↦ (b (Fin.castLE hmp j)).ofLp i
  have hP_mulVec : ∀ x : Fin p → ℝ, ∀ j : Fin m,
      (P *ᵥ x) j = ⟪b (Fin.castLE hmp j), WithLp.toLp 2 x⟫ := fun x j ↦ by
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [P, Matrix.of_apply, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hPPt : P * P.transpose = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ i : Fin p, P j₁ i * P.transpose i j₂ =
        ⟪b (Fin.castLE hmp j₁), b (Fin.castLE hmp j₂)⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [P, Matrix.of_apply, Matrix.transpose_apply, dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.castLE_inj]
  have hP_op : ∀ x : Fin p → ℝ, ‖WithLp.toLp 2 (P *ᵥ x)‖ ≤ ‖WithLp.toLp 2 x‖ := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (P *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← b.sum_sq_norm_inner_right (WithLp.toLp 2 x)]
      simp_rw [Real.norm_eq_abs, sq_abs, hP_mulVec]
      let f : Fin m ↪ Fin p := ⟨Fin.castLE hmp, Fin.castLE_injective hmp⟩
      calc ∑ j : Fin m, ⟪b (Fin.castLE hmp j), WithLp.toLp 2 x⟫ ^ 2
          = ∑ j ∈ Finset.univ.map f, ⟪b j, WithLp.toLp 2 x⟫ ^ 2 := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ j : Fin p, ⟪b j, WithLp.toLp 2 x⟫ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hσ_mul : ∀ x : Fin p → ℝ,
      T.singularValues (m - 1) * ‖WithLp.toLp 2 (P *ᵥ x)‖ ≤ ‖WithLp.toLp 2 (H *ᵥ x)‖ := fun x ↦ by
    set v := WithLp.toLp 2 x
    have hTv : ‖T v‖ ^ 2 = ∑ j : Fin p, (T.singularValues j) ^ 2 * ⟪b j, v⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply]
      have hv_exp := (b.sum_repr' v).symm
      conv_lhs => rw [hv_exp]
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hfin j,
        ← T.sq_singularValues_fin hfin j, smul_smul, real_inner_smul_left, ← hv_exp]
      change ⟪b j, v⟫ * T.singularValues j ^ 2 * ⟪b j, v⟫ = T.singularValues j ^ 2 * ⟪b j, v⟫ ^ 2
      ring
    have hsq : (T.singularValues (m - 1) * ‖WithLp.toLp 2 (P *ᵥ x)‖) ^ 2 ≤ ‖T v‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, hTv]
      simp_rw [Real.norm_eq_abs, sq_abs, hP_mulVec]
      rw [Finset.mul_sum]
      let f : Fin m ↪ Fin p := ⟨Fin.castLE hmp, Fin.castLE_injective hmp⟩
      calc ∑ j : Fin m, T.singularValues (m - 1) ^ 2 * ⟪b (Fin.castLE hmp j), v⟫ ^ 2
          ≤ ∑ j : Fin m, T.singularValues (f j) ^ 2 * ⟪b (f j), v⟫ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (T.singularValues_nonneg _)
                (T.singularValues_antitone (by change j.1 ≤ m - 1; omega)) 2) (sq_nonneg _)
        _ = ∑ j ∈ Finset.univ.map f, T.singularValues j ^ 2 * ⟪b j, v⟫ ^ 2 := by
            rw [Finset.sum_map]
        _ ≤ ∑ j : Fin p, T.singularValues j ^ 2 * ⟪b j, v⟫ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have hT_eq : T v = WithLp.toLp 2 (H *ᵥ x) := by ext i; simp [T, v, Matrix.toLpLin_apply]
    rw [hT_eq] at hsq
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hcb : (1 : ℝ) = ∑ s : Set.powersetCard (Fin p) m, TauCeti.plucker P.row s ^ 2 := by
    have := Matrix.det_mul_transpose_eq_sum_plucker_sq P
    rw [hPPt, Matrix.det_one] at this; exact this
  have hcard_pc : Fintype.card (Set.powersetCard (Fin p) m) = Nat.choose p m := by
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hchoose_pos : 0 < Nat.choose p m := Nat.choose_pos hmp
  obtain ⟨s, hs_det⟩ : ∃ s : Set.powersetCard (Fin p) m,
      (Nat.choose p m : ℝ)⁻¹ ≤ TauCeti.plucker P.row s ^ 2 := by
    by_contra hno; push Not at hno
    have : Nonempty (Set.powersetCard (Fin p) m) :=
      Fintype.card_pos_iff.mp (hcard_pc.symm ▸ hchoose_pos)
    have hlt : ∑ s : Set.powersetCard (Fin p) m, TauCeti.plucker P.row s ^ 2 < 1 := by
      calc ∑ s : Set.powersetCard (Fin p) m, TauCeti.plucker P.row s ^ 2
          < ∑ _s : Set.powersetCard (Fin p) m, (Nat.choose p m : ℝ)⁻¹ :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hno s
        _ = (Nat.choose p m : ℝ) * (Nat.choose p m : ℝ)⁻¹ := by simp [hcard_pc]
        _ = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hchoose_pos.ne')
    linarith
  let e_s : Fin m ↪ Fin p := (Set.powersetCard.ofFinEmbEquiv.symm s).toEmbedding
  have hdet_eq : (P.submatrix id e_s).det = TauCeti.plucker P.row s := by
    rw [TauCeti.plucker_apply]; rfl
  refine ⟨P, e_s, hσ_mul, fun y ↦ ?_, by rw [hdet_eq]; exact hs_det⟩
  let x : Fin p → ℝ := fun i ↦ if hi : i ∈ Set.range e_s then y.ofLp (Classical.choose hi) else 0
  have hsum_eq : ∀ g : Fin p → ℝ, (∀ i ∉ Set.range e_s, g i = 0) →
      ∑ i : Fin p, g i = ∑ r : Fin m, g (e_s r) := fun g hg ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e_s)), Finset.sum_map]
    intro i _ hi
    exact hg i (fun ⟨r, hr⟩ ↦ hi (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hr⟩))
  have hx_at : ∀ r : Fin m, x (e_s r) = y.ofLp r := fun r ↦ by
    have hr : e_s r ∈ Set.range e_s := ⟨r, rfl⟩
    simp only [x, dite_eq_left_iff.mpr fun h ↦ (h hr).elim,
      e_s.injective (Classical.choose_spec hr)]
  have hQx : (P.submatrix id e_s).toEuclideanLin y = WithLp.toLp 2 (P *ᵥ x) := by
    ext j
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [hsum_eq (fun i ↦ P j i * x i) (fun i hi ↦ by
      simp only [x, dite_eq_right_iff.mpr fun h ↦ (hi h).elim, mul_zero])]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hx_at r]
  have hx_norm : ‖WithLp.toLp 2 x‖ = ‖y‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    rw [hsum_eq (fun i ↦ ‖x i‖ ^ 2) (fun i hi ↦ by
      simp only [x, dite_eq_right_iff.mpr fun h ↦ (hi h).elim, norm_zero, zero_pow two_ne_zero])]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hx_at r]
  rw [hQx, ← hx_norm]; exact hP_op x

private lemma packing_constant_le {n d p m : ℕ} {c₀ detVal : ℝ}
    (hd_pos : 0 < d) (hm_gt_d : d < m) (hmp : m ≤ p) (hpn : p ≤ n) (hc₀ : 0 < c₀)
    (hdet : (Nat.choose p m : ℝ)⁻¹ ≤ detVal ^ 2) :
    |detVal|⁻¹ * ((16 * Real.sqrt n / c₀ + Real.sqrt m / 2) ^ m *
        (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1))) ≤
      (1024 * ((n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ)))) ^ m := by
  have hm_pos : 1 ≤ m := by omega
  have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : 0 < Nat.choose p m := Nat.choose_pos hmp
  set R := 16 * Real.sqrt n / c₀
  set K := (n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ))
  have hdet_sq : (|detVal|⁻¹) ^ 2 ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
    rw [inv_pow, sq_abs]
    have hpos : 0 < detVal ^ 2 := lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr hchoose_pos)) hdet
    calc (detVal ^ 2)⁻¹ ≤ (Nat.choose p m : ℝ) :=
          (inv_le_comm₀ hpos (Nat.cast_pos.mpr hchoose_pos)).mpr hdet
      _ ≤ (Real.exp 1 * (p : ℝ) / (m : ℝ)) ^ m := choose_le_exp_mul_div_pow hm_pos
      _ ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) (by gcongr) m
  have hgam_sq : (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) ^ 2 ≤
      (2 * Real.exp 1 * Real.pi / (m : ℝ)) ^ m := by
    rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    calc Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1) ^ 2
        ≤ Real.pi ^ m / ((m : ℝ) / (2 * Real.exp 1)) ^ m :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_two_exp_mul_gamma_sq m hm_pos)
      _ = (2 * Real.exp 1 * Real.pi / (m : ℝ)) ^ m := by
          rw [div_pow, div_div_eq_mul_div, ← mul_pow, ← div_pow]; congr 1; ring
  have hconst : 2 * Real.pi * Real.exp 1 ^ 2 ≤ 64 ^ 2 := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.pi_lt_four, Real.pi_pos, Real.exp_pos 1]
  have hfactor : Real.sqrt (n : ℝ) / (m : ℝ) * (R + Real.sqrt m / 2) ≤ 16 * K := by
    have hm_ge_d : (d : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_gt_d.le
    have h1 : Real.sqrt (n : ℝ) / (m : ℝ) * R ≤ 16 * ((n : ℝ) / ((d : ℝ) * c₀)) := by
      have heq : Real.sqrt (n : ℝ) / (m : ℝ) * (16 * Real.sqrt (n : ℝ) / c₀) =
          16 * ((n : ℝ) / ((m : ℝ) * c₀)) := by
        have hsqn := Real.mul_self_sqrt (Nat.cast_nonneg n)
        field_simp; nlinarith [hsqn]
      rw [heq]; gcongr
    have h2 : Real.sqrt (n : ℝ) / (m : ℝ) * (Real.sqrt m / 2) ≤
        16 * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
      have heq : Real.sqrt (n : ℝ) / (m : ℝ) * (Real.sqrt m / 2) =
          Real.sqrt ((n : ℝ) / (m : ℝ)) / 2 := by
        have hsm_ne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_r).ne'
        rw [Real.sqrt_div (Nat.cast_nonneg n)]; field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [heq]
      have hmono := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd_r hm_ge_d)
      linarith [Real.sqrt_nonneg ((n : ℝ) / (d : ℝ))]
    linarith
  have hbase_sq :
      2 * Real.pi * Real.exp 1 ^ 2 * (n : ℝ) / (m : ℝ) ^ 2 * (R + Real.sqrt m / 2) ^ 2 ≤
        (1024 * K) ^ 2 := by
    have hfsq : (n : ℝ) / (m : ℝ) ^ 2 * (R + Real.sqrt m / 2) ^ 2 ≤ (16 * K) ^ 2 := by
      rw [show (n : ℝ) / (m : ℝ) ^ 2 * (R + Real.sqrt m / 2) ^ 2 =
        (Real.sqrt (n : ℝ) / (m : ℝ) * (R + Real.sqrt m / 2)) ^ 2 by
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]]
      exact pow_le_pow_left₀ (by positivity) hfactor 2
    calc _ = (2 * Real.pi * Real.exp 1 ^ 2) * ((n : ℝ) / (m : ℝ) ^ 2 * (R + Real.sqrt m / 2) ^ 2) :=
          by ring
      _ ≤ 64 ^ 2 * (16 * K) ^ 2 := mul_le_mul hconst hfsq (by positivity) (by positivity)
      _ = (1024 * K) ^ 2 := by ring
  have hsq : (|detVal|⁻¹ * ((R + Real.sqrt m / 2) ^ m *
      (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))) ^ 2 ≤ ((1024 * K) ^ m) ^ 2 := by
    rw [show (|detVal|⁻¹ * ((R + Real.sqrt m / 2) ^ m *
        (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))) ^ 2 =
        (|detVal|⁻¹) ^ 2 * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) ^ 2 *
          ((R + Real.sqrt m / 2) ^ 2) ^ m by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; ring]
    have hprod : (|detVal|⁻¹) ^ 2 * (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)) ^ 2 ≤
        (2 * Real.pi * Real.exp 1 ^ 2 * (n : ℝ) / (m : ℝ) ^ 2) ^ m := by
      calc _ ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m * (2 * Real.exp 1 * Real.pi / (m : ℝ)) ^ m :=
            mul_le_mul hdet_sq hgam_sq (by positivity) (by positivity)
        _ = (2 * Real.pi * Real.exp 1 ^ 2 * (n : ℝ) / (m : ℝ) ^ 2) ^ m := by
            rw [← mul_pow]; congr 1; ring
    calc _ ≤ (2 * Real.pi * Real.exp 1 ^ 2 * (n : ℝ) / (m : ℝ) ^ 2) ^ m *
              ((R + Real.sqrt m / 2) ^ 2) ^ m := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = (2 * Real.pi * Real.exp 1 ^ 2 * (n : ℝ) / (m : ℝ) ^ 2 * (R + Real.sqrt m / 2) ^ 2) ^ m :=
          (mul_pow _ _ _).symm
      _ ≤ ((1024 * K) ^ 2) ^ m := pow_le_pow_left₀ (by positivity) hbase_sq m
      _ = ((1024 * K) ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m, pow_mul]
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Unconditional Linear Projection Small-Ball Bound for Integer Boxes**: if $H$ is a
$2d \times (n-d)$ real matrix ($n - d \ge 2d > 2k$) whose $(2d - k)$-th singular value satisfies
$\sigma_{2d-k}(H) \ge c_0 \sqrt{n} / 16$ ($c_0 > 0$), and $B_1, \dots, B_{n-d} \subset \mathbb{Z}$
each have cardinality at least $N \ge 1$, then the proportion of $x \in \prod_i B_i$ satisfying
$\|H x\|_2 \le n$ is at most
$\left(1024 \left(\frac{n}{d c_0} + \sqrt{\frac{n}{d}}\right) / N\right)^{2d-k}$. -/
theorem card_integerBox_mulVec_le_of_singularValue {n d k N : ℕ} {c₀ : ℝ}
    (hN : 1 ≤ N) (hk : 2 * k < 2 * d) (hd : 2 * d ≤ n - d) (hc₀ : 0 < c₀)
    (H : Matrix (Fin (2 * d)) (Fin (n - d)) ℝ)
    (hσ : c₀ * Real.sqrt n / 16 ≤ H.toEuclideanLin.singularValues (2 * d - k - 1))
    (B : Fin (n - d) → Finset ℤ) (hB : ∀ i, N ≤ (B i).card) :
    ((Finset.univ.filter fun x : (i : Fin (n - d)) → B i ↦
        ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ (n : ℝ)).card : ℝ) /
      (∏ i : Fin (n - d), ((B i).card : ℝ)) ≤
      (1024 * ((n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ))) / (N : ℝ)) ^
        (2 * d - k) := by
  classical
  have hd_pos : 0 < d := by omega
  have hm_gt_d : d < 2 * d - k := by omega
  have hm_pos : 1 ≤ 2 * d - k := by omega
  have hm_le_p : 2 * d - k ≤ n - d := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m := 2 * d - k
  obtain ⟨P, e_s, hσ_mul, hQ_op, hs_det⟩ := exists_large_minor_projection hm_pos hm_le_p H
  set Q := P.submatrix id e_s
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ) < (Nat.choose (n - d) m : ℝ)⁻¹ :=
      inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hm_le_p))
    rw [h0, zero_pow two_ne_zero] at hs_det; linarith
  set R : ℝ := 16 * Real.sqrt n / c₀
  let I : Finset (Fin (n - d)) := Finset.univ.map e_s
  let vOf : ((i : {i : Fin (n - d) // i ∉ I}) → B i.1) → (Fin m → ℝ) :=
    fun w j ↦ ∑ i ∈ Iᶜ, P j i * if hi : i ∉ I then ((w ⟨i, hi⟩ : ℤ) : ℝ) else 0
  let goodFull := Finset.univ.filter fun x : (i : Fin (n - d)) → B i ↦
    ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ (n : ℝ)
  let goodPair := Finset.univ.filter fun zw :
      ((j : Fin m) → B (e_s j)) × ((i : {i : Fin (n - d) // i ∉ I}) → B i.1) ↦
    ‖WithLp.toLp 2 (Q *ᵥ (fun j ↦ ((zw.1 j : ℤ) : ℝ)) + vOf zw.2)‖ ≤ R
  let splitFun : ((i : Fin (n - d)) → B i) →
      ((j : Fin m) → B (e_s j)) × ((i : {i : Fin (n - d) // i ∉ I}) → B i.1) :=
    fun x ↦ (fun j ↦ x (e_s j), fun i ↦ x i.1)
  have hsplit_inj : Function.Injective splitFun := fun x y hxy ↦ by
    funext i
    by_cases hi : i ∈ I
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
      exact congrFun (congrArg Prod.fst hxy) j
    · exact congrFun (congrArg Prod.snd hxy) ⟨i, hi⟩
  have hcard_le_pair : goodFull.card ≤ goodPair.card := by
    refine Finset.card_le_card_of_injOn splitFun (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ hsplit_inj h)
    simp only [goodFull, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [goodPair, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdecomp : Q *ᵥ (fun j ↦ (((splitFun x).1 j : ℤ) : ℝ)) + vOf (splitFun x).2 =
        P *ᵥ (fun i ↦ ((x i : ℤ) : ℝ)) := by
      ext j
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id_eq,
        splitFun, vOf]
      rw [← Finset.sum_add_sum_compl I (fun i ↦ P j i * ((x i : ℤ) : ℝ)), Finset.sum_map]
      congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Finset.mem_compl.mp hi]
    rw [hdecomp]
    have h1 : (c₀ * Real.sqrt n / 16) *
        ‖WithLp.toLp 2 (P *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hσ (norm_nonneg _)).trans ((hσ_mul _).trans hx)
    have h2 := (le_div_iff₀' (show 0 < c₀ * Real.sqrt n / 16 by positivity)).mpr h1
    have hR_eq : (n : ℝ) / (c₀ * Real.sqrt n / 16) = R := by
      have hsn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsqn := Real.mul_self_sqrt (Nat.cast_nonneg n)
      simp only [R]; field_simp; linarith
    rwa [hR_eq] at h2
  set M_pack : ℝ := |Q.det|⁻¹ * ((R + Real.sqrt m / 2) ^ m *
    (Real.sqrt Real.pi ^ m / Real.Gamma ((m : ℝ) / 2 + 1)))
  have hM_nn : 0 ≤ M_pack :=
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (mul_nonneg (pow_nonneg (by positivity) m)
        (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le))
  set PI := ∏ j : Fin m, ((B (e_s j)).card : ℝ)
  set Pcompl := ∏ i : {i : Fin (n - d) // i ∉ I}, ((B i.1).card : ℝ)
  have hpair_le : (goodPair.card : ℝ) ≤ Pcompl * M_pack := by
    have hnat : goodPair.card =
        ∑ w : (i : {i : Fin (n - d) // i ∉ I}) → B i.1,
          (Finset.univ.filter fun z : (j : Fin m) → B (e_s j) ↦
            ‖WithLp.toLp 2 (Q *ᵥ (fun j ↦ ((z j : ℤ) : ℝ)) + vOf w)‖ ≤ R).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hnat, Nat.cast_sum]
    calc _ ≤ ∑ _w : (i : {i : Fin (n - d) // i ∉ I}) → B i.1, M_pack :=
          Finset.sum_le_sum fun w _ ↦
            card_subbox_mulVec_le hm_pos Q hQ_det_ne hQ_op (vOf w) (by positivity)
              (fun j ↦ B (e_s j))
      _ = Pcompl * M_pack := by simp [Pcompl, Fintype.card_pi]
  have hprod_split : (∏ i : Fin (n - d), ((B i).card : ℝ)) = PI * Pcompl := by
    simp only [PI, Pcompl]
    rw [← Finset.prod_mul_prod_compl I (fun i ↦ ((B i).card : ℝ)), Finset.prod_map,
      ← Finset.prod_subtype Iᶜ (fun _ ↦ Finset.mem_compl) (fun i ↦ ((B i).card : ℝ))]
  have hcompl_pos : 0 < Pcompl :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hB i.1))
  have hI_ge : (N : ℝ) ^ m ≤ PI := by
    calc (N : ℝ) ^ m = ∏ _j : Fin m, (N : ℝ) := by simp
      _ ≤ PI := by simp only [PI]; gcongr with j _; exact_mod_cast hB (e_s j)
  have hM_bound := packing_constant_le hd_pos hm_gt_d hm_le_p (Nat.sub_le n d) hc₀ hs_det
  rw [hprod_split]
  calc (goodFull.card : ℝ) / (PI * Pcompl)
      ≤ (Pcompl * M_pack) / (PI * Pcompl) :=
        div_le_div_of_nonneg_right ((Nat.cast_le.mpr hcard_le_pair).trans hpair_le)
          (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) hcompl_pos.le)
    _ = M_pack / PI := by rw [mul_comm Pcompl M_pack, mul_div_mul_right _ _ hcompl_pos.ne']
    _ ≤ M_pack / (N : ℝ) ^ m := div_le_div_of_nonneg_left hM_nn (by positivity) hI_ge
    _ ≤ (1024 * ((n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ)))) ^ m / (N : ℝ) ^ m :=
        div_le_div_of_nonneg_right hM_bound (by positivity)
    _ = (1024 * ((n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ))) / (N : ℝ)) ^ m :=
        (div_pow _ _ _).symm

/-- **Linear Projection Small-Ball Bound for Integer Boxes ($c_0 \le 1$)**: under the additional
hypothesis $c_0 \le 1$, the additive $\sqrt{n / d}$ term is dominated by $n / (d c_0)$, yielding
the single-term bound $(2048 n / (d c_0 N))^{2d - k}$. -/
theorem card_integerBox_mulVec_le_of_singularValue_of_le_one {n d k N : ℕ} {c₀ : ℝ}
    (hN : 1 ≤ N) (hk : 2 * k < 2 * d) (hd : 2 * d ≤ n - d) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1)
    (H : Matrix (Fin (2 * d)) (Fin (n - d)) ℝ)
    (hσ : c₀ * Real.sqrt n / 16 ≤ H.toEuclideanLin.singularValues (2 * d - k - 1))
    (B : Fin (n - d) → Finset ℤ) (hB : ∀ i, N ≤ (B i).card) :
    ((Finset.univ.filter fun x : (i : Fin (n - d)) → B i ↦
        ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ (n : ℝ)).card : ℝ) /
      (∏ i : Fin (n - d), ((B i).card : ℝ)) ≤
      (2048 * (n : ℝ) / ((d : ℝ) * c₀ * (N : ℝ))) ^ (2 * d - k) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd : (1 : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (one_le_div hd_pos).mpr (by exact_mod_cast (show d ≤ n by omega))
  have hsqrt_le : Real.sqrt ((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) / ((d : ℝ) * c₀) :=
    calc Real.sqrt ((n : ℝ) / (d : ℝ)) ≤ (n : ℝ) / (d : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      _ = (n : ℝ) / ((d : ℝ) * 1) := by rw [mul_one]
      _ ≤ (n : ℝ) / ((d : ℝ) * c₀) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
            (mul_le_mul_of_nonneg_left hc₀_le hd_pos.le)
  refine (card_integerBox_mulVec_le_of_singularValue hN hk hd hc₀ H hσ B hB).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ (2 * d - k)
  calc 1024 * ((n : ℝ) / ((d : ℝ) * c₀) + Real.sqrt ((n : ℝ) / (d : ℝ))) / (N : ℝ)
      ≤ 1024 * ((n : ℝ) / ((d : ℝ) * c₀) + (n : ℝ) / ((d : ℝ) * c₀)) / (N : ℝ) := by gcongr
    _ = 2048 * (n : ℝ) / ((d : ℝ) * c₀ * (N : ℝ)) := by ring

/-- **Sharpness counterexample for large $c_0$**: for every absolute constant $C > 0$, there exist
parameters $n, d, k, N, c_0, H, B$ satisfying all hypotheses of
`card_integerBox_mulVec_le_of_singularValue` (with $c_0 > 1$) for which the single-term bound
$(C n / (d c_0 N))^{2d - k}$ fails, because the zero vector always satisfies
$\|H \cdot 0\|_2 = 0 \le n$. -/
theorem counterexample_integerBox_mulVec_large_c0 (C : ℝ) (hC : 0 < C) :
    ∃ (n d k N : ℕ) (c₀ : ℝ) (H : Matrix (Fin (2 * d)) (Fin (n - d)) ℝ)
      (B : Fin (n - d) → Finset ℤ),
      1 ≤ N ∧ 2 * k < 2 * d ∧ 2 * d ≤ n - d ∧ 0 < c₀ ∧
      c₀ * Real.sqrt n / 16 ≤ H.toEuclideanLin.singularValues (2 * d - k - 1) ∧
      (∀ i, N ≤ (B i).card) ∧
      (C * (n : ℝ) / ((d : ℝ) * c₀ * (N : ℝ))) ^ (2 * d - k) <
        ((Finset.univ.filter fun x : (i : Fin (n - d)) → B i ↦
            ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ (n : ℝ)).card : ℝ) /
          (∏ i : Fin (n - d), ((B i).card : ℝ)) := by
  let c₀ : ℝ := max 1 (4 * C)
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc₀_ge : 4 * C ≤ c₀ := le_max_right _ _
  let H : Matrix (Fin (2 * 1)) (Fin (3 - 1)) ℝ :=
    (c₀ * Real.sqrt 3) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let B : Fin (3 - 1) → Finset ℤ := fun _ ↦ ({0, 1} : Finset ℤ)
  refine ⟨3, 1, 0, 2, c₀, H, B, by omega, by omega, by omega, hc₀_pos, ?_, fun _ ↦ by simp [B], ?_⟩
  · have hHlin : H.toEuclideanLin = (c₀ * Real.sqrt 3) • LinearMap.id := by
      ext v i; simp [H]
    have hTadj : ∀ v : EuclideanSpace ℝ (Fin (3 - 1)),
        (H.toEuclideanLin.adjoint ∘ₗ H.toEuclideanLin) v = (c₀ * Real.sqrt 3) ^ 2 • v := fun v ↦ by
      apply ext_inner_right ℝ; intro w
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, hHlin]
      simp [inner_smul_left, inner_smul_right]; ring
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 - 1))) = 2 := by simp
    have hval : H.toEuclideanLin.singularValues 1 ^ 2 = (c₀ * Real.sqrt 3) ^ 2 := by
      rw [H.toEuclideanLin.sq_singularValues_of_lt hfin (by omega)]
      set ev := H.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis hfin ⟨1, by omega⟩
      have hev := H.toEuclideanLin.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hfin
        ⟨1, by omega⟩
      have hne : ev ≠ 0 :=
        (H.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvectorBasis hfin).orthonormal.ne_zero _
      have h1 := hTadj ev
      rw [hev] at h1
      exact smul_left_injective ℝ hne h1
    have hsv : H.toEuclideanLin.singularValues 1 = c₀ * Real.sqrt 3 := by
      nlinarith [H.toEuclideanLin.singularValues_nonneg 1, show 0 ≤ c₀ * Real.sqrt 3 by positivity]
    rw [show 2 * 1 - 0 - 1 = 1 by rfl, hsv]
    linarith [show 0 ≤ c₀ * Real.sqrt 3 by positivity]
  · have hcard_ge : (1 : ℝ) ≤
        ((Finset.univ.filter fun x : (i : Fin (3 - 1)) → B i ↦
            ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ ((3 : ℕ) : ℝ)).card : ℝ) := by
      have hmem : (fun i : Fin (3 - 1) ↦ (⟨0, by simp [B]⟩ : B i)) ∈
          Finset.univ.filter fun x : (i : Fin (3 - 1)) → B i ↦
            ‖WithLp.toLp 2 (H *ᵥ fun i ↦ ((x i : ℤ) : ℝ))‖ ≤ ((3 : ℕ) : ℝ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_zero]
        rw [show (fun _ : Fin (3 - 1) ↦ (0 : ℝ)) = 0 from rfl, Matrix.mulVec_zero]
        simp
      exact_mod_cast Finset.one_le_card.mpr ⟨_, hmem⟩
    have hprod : (∏ i : Fin (3 - 1), ((B i).card : ℝ)) = 4 := by
      rw [Fin.prod_univ_two]; norm_num [B]
    have hlhs : (C * ((3 : ℕ) : ℝ) / (((1 : ℕ) : ℝ) * c₀ * ((2 : ℕ) : ℝ))) ^ (2 * 1 - 0) ≤
        (3 / 8 : ℝ) ^ 2 := by
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [hprod]
    calc _ ≤ (3 / 8 : ℝ) ^ 2 := hlhs
      _ < 1 / 4 := by norm_num
      _ ≤ _ / 4 := div_le_div_of_nonneg_right hcard_ge (by norm_num)

end ProbabilityTheory

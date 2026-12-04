/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.NuclearDualPaths
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Law Uniqueness from Conditional Characteristic Functions for Nuclear Ornstein–Uhlenbeck Laws

This module proves finite-dimensional characteristic-function determination and law uniqueness on
$D([0, T], N'_\beta)$ for continuous-path Borel probability measures sharing centered Gaussian
initial marginals and satisfying the Holley–Stroock conditional characteristic function identity,
under standard Lean axioms.

## Main declarations

- `PaperLib.ProbabilityTheory.unique_nuclearOU_law_of_condExp_cexp`: any two continuous-path Borel
  probability measures on $D([0, T], N'_\beta)$ with the same centered Gaussian initial marginals
  and satisfying the conditional characteristic function formula are equal.
-/

public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Topology Uniformity

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section Uniqueness

private lemma condExp_mul_complex_left {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ m₀) {g f : Ω → ℂ}
    (hg : StronglyMeasurable[m] g) (hg_bdd : ∀ ω, ‖g ω‖ ≤ 1) (hf : Integrable f μ) :
    μ[fun ω ↦ g ω * f ω | m] =ᵐ[μ] fun ω ↦ g ω * μ[f | m] ω := by
  let gre : Ω → ℝ := fun ω ↦ (g ω).re; let gim : Ω → ℝ := fun ω ↦ (g ω).im
  have hre_sm : StronglyMeasurable[m] gre := Complex.continuous_re.comp_stronglyMeasurable hg
  have him_sm : StronglyMeasurable[m] gim := Complex.continuous_im.comp_stronglyMeasurable hg
  have hre_int : Integrable (gre • f) μ :=
    Integrable.mono' hf.norm ((hre_sm.mono hm).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        change ‖gre ω • f ω‖ ≤ ‖f ω‖; rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (le_trans (Complex.abs_re_le_norm (g ω)) (hg_bdd ω))
          (norm_nonneg _)).trans_eq (one_mul _))
  have him_int : Integrable (gim • f) μ :=
    Integrable.mono' hf.norm ((him_sm.mono hm).aestronglyMeasurable.smul hf.aestronglyMeasurable)
      (.of_forall fun ω ↦ by
        change ‖gim ω • f ω‖ ≤ ‖f ω‖; rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right (le_trans (Complex.abs_im_le_norm (g ω)) (hg_bdd ω))
          (norm_nonneg _)).trans_eq (one_mul _))
  have hsplit : (fun ω ↦ g ω * f ω) = gre • f + Complex.I • (gim • f) := by
    ext ω; change g ω * f ω = (g ω).re • f ω + Complex.I * ((g ω).im • f ω)
    rw [Complex.real_smul, Complex.real_smul]; conv_lhs => rw [← Complex.re_add_im (g ω)]
    ring
  rw [hsplit]
  filter_upwards [condExp_add hre_int (him_int.smul Complex.I) m,
    condExp_smul Complex.I (gim • f) m,
    condExp_smul_of_aestronglyMeasurable_left hre_sm.aestronglyMeasurable hre_int hf,
    condExp_smul_of_aestronglyMeasurable_left him_sm.aestronglyMeasurable him_int hf]
    with ω h1 h2 h3 h4
  simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  change (g ω).re • μ[f | m] ω + Complex.I * ((g ω).im • μ[f | m] ω) = g ω * μ[f | m] ω
  rw [Complex.real_smul, Complex.real_smul]; conv_rhs => rw [← Complex.re_add_im (g ω)]
  ring

private lemma integral_cexp_sum_eq_of_condExp_cexp
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N} {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ x : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u x))
    {ν₁ ν₂ : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (h0₁ : ∀ x : N, ν₁.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x)))
    (h0₂ : ∀ x : N, ν₂.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x)))
    (hcf₁ : ∀ (x : N) {s t : Set.Icc (0 : ℝ) T}, (s : ℝ) ≤ (t : ℝ) → ∀ (ξ : ℝ),
      ν₁.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | ℱ s] =ᵐ[ν₁.toMeasure]
        fun Y ↦ Complex.exp
          (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
            ((ξ : ℂ) ^ 2 / 2) *
              Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))))
    (hcf₂ : ∀ (x : N) {s t : Set.Icc (0 : ℝ) T}, (s : ℝ) ≤ (t : ℝ) → ∀ (ξ : ℝ),
      ν₂.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | ℱ s] =ᵐ[ν₂.toMeasure]
        fun Y ↦ Complex.exp
          (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
            ((ξ : ℂ) ^ 2 / 2) *
              Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x)))) :
    ∀ (m : ℕ) (τ : Fin m → Set.Icc (0 : ℝ) T) (v : Fin m → N),
      ∫ Y, Complex.exp (Complex.I * ∑ i, (Y (τ i) (v i) : ℂ)) ∂ν₁.toMeasure =
      ∫ Y, Complex.exp (Complex.I * ∑ i, (Y (τ i) (v i) : ℂ)) ∂ν₂.toMeasure := by
  intro m
  induction m with
  | zero => intro _ _; simp [integral_const]
  | succ k ih =>
    intro τ v
    obtain ⟨i_max, _, hi_max⟩ := Finset.univ.exists_max_image τ Finset.univ_nonempty
    cases k with
    | zero =>
      let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
      let t := τ 0; let x := v 0; let w0 := S ((t : ℝ) - (t₀ : ℝ)) x
      let c0 : ℂ := Complex.exp (-((((1 : ℝ) : ℂ) ^ 2 / 2) *
        Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (t₀ : ℝ)), B (S r x) (S r x))))
      rw [show (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Complex.exp (Complex.I * ∑ i : Fin 1, (Y (τ i) (v i) : ℂ))) =
          fun Y ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (Y t x : ℂ)) by ext Y; simp [t, x]]
      have hstep : ∀ (ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))),
          ν.toMeasure.map (fun Y ↦ Y t₀ w0) = gaussianReal 0 (Real.toNNReal (Q₀ w0 w0)) →
          (ν.toMeasure[fun Y ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (Y t x : ℂ)) | ℱ t₀]
            =ᵐ[ν.toMeasure] fun Y ↦ Complex.exp
              (Complex.I * ((1 : ℝ) : ℂ) * (Y t₀ w0 : ℂ) - (((1 : ℝ) : ℂ) ^ 2 / 2) *
                Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (t₀ : ℝ)), B (S r x) (S r x)))) →
          ∫ Y, Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (Y t x : ℂ)) ∂ν.toMeasure =
            c0 * ∫ r : ℝ, Complex.exp (Complex.I * (r : ℂ))
              ∂(gaussianReal 0 (Real.toNNReal (Q₀ w0 w0))) := fun ν h0 hcf ↦ by
        rw [← integral_condExp (ℱ.le t₀), integral_congr_ae hcf,
          show (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
            Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (Y t₀ w0 : ℂ) -
              (((1 : ℝ) : ℂ) ^ 2 / 2) *
                Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (t₀ : ℝ)), B (S r x) (S r x)))) =
            fun Y ↦ c0 * Complex.exp (Complex.I * (Y t₀ w0 : ℂ)) by
            ext Y; simp only [c0, sub_eq_add_neg, Complex.exp_add, mul_comm, Complex.ofReal_one,
              mul_one], integral_const_mul, ← h0]
        congr 1
        have hf_sm : AEStronglyMeasurable (fun r : ℝ ↦ Complex.exp (Complex.I * (r : ℂ)))
            (ν.toMeasure.map (fun Y ↦ Y t₀ w0)) :=
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
        exact (integral_map (((hℱ_eval t₀ t₀ le_rfl w0).mono (ℱ.le t₀)).measurable.aemeasurable)
          hf_sm).symm
      rw [hstep ν₁ (h0₁ w0) (hcf₁ x (s := t₀) (t := t) t.2.1 1),
        hstep ν₂ (h0₂ w0) (hcf₂ x (s := t₀) (t := t) t.2.1 1)]
    | succ k' =>
      let τ' : Fin (k' + 1) → Set.Icc (0 : ℝ) T := fun j ↦ τ (i_max.succAbove j)
      let v' : Fin (k' + 1) → N := fun j ↦ v (i_max.succAbove j)
      obtain ⟨j_max, _, hj_max⟩ := Finset.univ.exists_max_image τ' Finset.univ_nonempty
      let s := τ' j_max; let t := τ i_max; let x := v i_max
      have hst : (s : ℝ) ≤ (t : ℝ) := hi_max (i_max.succAbove j_max) (Finset.mem_univ _)
      let w : N := S ((t : ℝ) - (s : ℝ)) x
      let v'' : Fin (k' + 1) → N := Function.update v' j_max (v' j_max + w)
      let g : SkorokhodIcc T (StrongDual ℝ N) → ℂ :=
        fun Y ↦ Complex.exp (Complex.I * ∑ j : Fin (k' + 1), (Y (τ' j) (v' j) : ℂ))
      let f : SkorokhodIcc T (StrongDual ℝ N) → ℂ :=
        fun Y ↦ Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * (Y t x : ℂ))
      have hg_sm : StronglyMeasurable[ℱ s] g := by
        refine Complex.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul ?_)
        rw [show (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
            ∑ j : Fin (k' + 1), (Y (τ' j) (v' j) : ℂ)) =
            ∑ j : Fin (k' + 1), fun Y ↦ (Y (τ' j) (v' j) : ℂ) by ext Y; simp]
        exact Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin (k' + 1))) fun j _ ↦
          Complex.continuous_ofReal.comp_stronglyMeasurable
            (hℱ_eval (τ' j) s (hj_max j (Finset.mem_univ _)) (v' j))
      have hg_norm : ∀ Y, ‖g Y‖ ≤ 1 := fun Y ↦ by
        have hsum : (∑ j : Fin (k' + 1), (Y (τ' j) (v' j) : ℂ)) =
            ((∑ j : Fin (k' + 1), Y (τ' j) (v' j) : ℝ) : ℂ) := by push_cast; rfl
        simp only [g, hsum, Complex.norm_exp_I_mul_ofReal, le_rfl]
      have hf_sm : StronglyMeasurable f :=
        Complex.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_stronglyMeasurable
            ((hℱ_eval t t le_rfl x).mono (ℱ.le t))))
      have hprod_eq : (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦
          Complex.exp (Complex.I * ∑ i : Fin (k' + 2), (Y (τ i) (v i) : ℂ))) =
          fun Y ↦ g Y * f Y := by
        ext Y; simp only [g, f, ← Complex.exp_add, Complex.ofReal_one, mul_one]
        congr 1; rw [Fin.sum_univ_succAbove _ i_max]; dsimp only [τ', v', t, x]; ring
      let c1 : ℂ := Complex.exp (-((((1 : ℝ) : ℂ) ^ 2 / 2) *
        Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))))
      have hpeel : ∀ (ν : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))),
          (ν.toMeasure[f | ℱ s] =ᵐ[ν.toMeasure] fun Y ↦ Complex.exp
            (Complex.I * ((1 : ℝ) : ℂ) * (Y s w : ℂ) - (((1 : ℝ) : ℂ) ^ 2 / 2) *
              Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x)))) →
          ∫ Y, g Y * f Y ∂ν.toMeasure = c1 *
            ∫ Y, Complex.exp (Complex.I * ∑ j : Fin (k' + 1), (Y (τ' j) (v'' j) : ℂ))
              ∂ν.toMeasure := fun ν hcf ↦ by
        have hf_int : Integrable f ν.toMeasure :=
          Integrable.of_bound hf_sm.aestronglyMeasurable 1 (.of_forall fun Y ↦ by
            simp only [f, Complex.ofReal_one, mul_one, Complex.norm_exp_I_mul_ofReal, le_rfl])
        rw [← integral_condExp (ℱ.le s),
          integral_congr_ae (condExp_mul_complex_left (ℱ.le s) hg_sm hg_norm hf_int)]
        have hmul_ae : (fun Y ↦ g Y * ν.toMeasure[f | ℱ s] Y) =ᵐ[ν.toMeasure]
            fun Y ↦ c1 * Complex.exp (Complex.I * ∑ j : Fin (k' + 1), (Y (τ' j) (v'' j) : ℂ)) := by
          filter_upwards [hcf] with Y hY
          rw [hY]; simp only [g, c1, ← Complex.exp_add, Complex.ofReal_one, mul_one]; congr 1
          have hsum_upd : ∑ j : Fin (k' + 1), (Y (τ' j) (v'' j) : ℂ) =
              (∑ j : Fin (k' + 1), (Y (τ' j) (v' j) : ℂ)) + (Y s w : ℂ) := by
            have hrest : ∑ j ∈ Finset.univ.erase j_max, (Y (τ' j) (v'' j) : ℂ) =
                ∑ j ∈ Finset.univ.erase j_max, (Y (τ' j) (v' j) : ℂ) :=
              Finset.sum_congr rfl fun j hj ↦ by
                simp only [v'', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_max),
              ← Finset.add_sum_erase _ (fun j ↦ (Y (τ' j) (v' j) : ℂ)) (Finset.mem_univ j_max),
              hrest]
            simp only [v'', Function.update_self, s, map_add, Complex.ofReal_add]; ring
          rw [hsum_upd]; ring
        rw [integral_congr_ae hmul_ae, integral_const_mul]
      rw [hprod_eq, hpeel ν₁ (hcf₁ x hst 1), hpeel ν₂ (hcf₂ x hst 1), ih τ' v'']

/-- **Law uniqueness from conditional characteristic functions**: any two Borel probability
measures on $D([0, T], N'_\beta)$ ($T > 0$, $N$ nuclear Fréchet) concentrating on
$C([0, T], N'_\beta)$, sharing the same centered Gaussian initial marginals, and satisfying the
Holley–Stroock conditional characteristic function formula are equal. -/
theorem unique_nuclearOU_law_of_condExp_cexp
    {N : Type*} [AddCommGroup N] [Module ℝ N] [UniformSpace N]
    [IsFrechetSpace ℝ N] [IsNuclearSpace ℝ N]
    {T : ℝ} (hT : 0 < T) {S : ℝ → N →L[ℝ] N}
    {B Q₀ : N →L[ℝ] N →L[ℝ] ℝ}
    {ℱ : Filtration (Set.Icc (0 : ℝ) T)
      (inferInstance : MeasurableSpace (SkorokhodIcc T (StrongDual ℝ N)))}
    (hℱ_eval : ∀ (u v : Set.Icc (0 : ℝ) T), u ≤ v → ∀ x : N,
      StronglyMeasurable[ℱ v] (fun Y : SkorokhodIcc T (StrongDual ℝ N) ↦ Y u x))
    {ν₁ ν₂ : MeasureTheory.ProbabilityMeasure (SkorokhodIcc T (StrongDual ℝ N))}
    (hc₁ : ν₁.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1)
    (hc₂ : ν₂.toMeasure (Set.range (SkorokhodIcc.ofContinuous :
      C(Set.Icc (0 : ℝ) T, StrongDual ℝ N) → SkorokhodIcc T (StrongDual ℝ N))) = 1)
    (h0₁ : ∀ x : N, ν₁.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x)))
    (h0₂ : ∀ x : N, ν₂.toMeasure.map (fun Y ↦ Y ⟨0, le_rfl, hT.le⟩ x) =
      gaussianReal 0 (Real.toNNReal (Q₀ x x)))
    (hcf₁ : ∀ (x : N) {s t : Set.Icc (0 : ℝ) T}, (s : ℝ) ≤ (t : ℝ) → ∀ (ξ : ℝ),
      ν₁.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | ℱ s] =ᵐ[ν₁.toMeasure]
        fun Y ↦ Complex.exp
          (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
            ((ξ : ℂ) ^ 2 / 2) *
              Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x))))
    (hcf₂ : ∀ (x : N) {s t : Set.Icc (0 : ℝ) T}, (s : ℝ) ≤ (t : ℝ) → ∀ (ξ : ℝ),
      ν₂.toMeasure[fun Y ↦ Complex.exp (Complex.I * (ξ : ℂ) * (Y t x : ℂ)) | ℱ s] =ᵐ[ν₂.toMeasure]
        fun Y ↦ Complex.exp
          (Complex.I * (ξ : ℂ) * (Y s (S ((t : ℝ) - (s : ℝ)) x) : ℂ) -
            ((ξ : ℂ) ^ 2 / 2) *
              Complex.ofReal (∫ r in (0 : ℝ)..((t : ℝ) - (s : ℝ)), B (S r x) (S r x)))) :
    ν₁ = ν₂ := by
  refine SkorokhodIcc.measure_eq_of_charFun_dualCylinder_of_continuous hT hc₁ hc₂ fun m τ v ξ ↦ ?_
  have hlin : ∀ (Y : SkorokhodIcc T (StrongDual ℝ N)),
      (∑ i : Fin m, (ξ i : ℂ) * (Y (τ i) (v i) : ℂ)) =
      ∑ i : Fin m, (Y (τ i) ((ξ i) • v i) : ℂ) := fun Y ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, Complex.ofReal_mul]
  simpa only [hlin] using integral_cexp_sum_eq_of_condExp_cexp hT hℱ_eval h0₁ h0₂ hcf₁ hcf₂
    m τ (fun i ↦ (ξ i) • v i)

end Uniqueness

end PaperLib.ProbabilityTheory

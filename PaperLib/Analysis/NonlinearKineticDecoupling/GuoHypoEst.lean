/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoMacroPde

/-!
# Macroscopic Hypocoercive Interaction Functional and Remainder Bounds

This module constructs the macroscopic cross-term functional `macroHypoFunc` built from pairings
against `dualZetaC`, `dualZetaB`, and `dualZetaA`, establishes its equivalence bound against
`phaseNormSq`, bounds its microscopic/linearized remainders against `phaseDissSq` and
`macroGradSq`, and provides single-index `H^N` and tame `H^m` bounds for the nonlinear collision
operator `guoGammaWith` tested against macroscopic spatial gradients.
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section MacroHypoFunctional

/-- Cross-term functional coercing $\nabla_x c(\partial_x^\alpha H)$ via `dualZetaC`. -/
@[expose] noncomputable def macroCrossC (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
    macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
      (guoBasis d ⟨d + 1, by omega⟩) x *
    macroPairing d (phasePartialDeriv α 0 H) (dualZetaC d i) x

/-- Cross-term functional coercing the trace-free symmetric gradient of
$b(\partial_x^\alpha H)$ via `dualZetaB`. -/
@[expose] noncomputable def macroCrossB (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
    (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
        (guoBasis d ⟨j.1 + 1, by omega⟩) x +
      macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 H)
        (guoBasis d ⟨i.1 + 1, by omega⟩) x -
      (if i = j then
        (2 / (d : ℝ)) * ∑ k : Fin d,
          macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
            (guoBasis d ⟨k.1 + 1, by omega⟩) x
      else 0)) *
    macroPairing d (phasePartialDeriv α 0 H) (dualZetaB d i j) x

/-- Cross-term functional coercing $\nabla_x a(\partial_x^\alpha H)$ via `dualZetaA`. -/
@[expose] noncomputable def macroCrossA (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
    macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H) (guoBasis d 0) x *
    macroPairing d (phasePartialDeriv α 0 H) (dualZetaA d i) x

/-- Weighted single-multiindex macroscopic interaction functional at level $\alpha$. -/
@[expose] noncomputable def macroHypoSingle (d : ℕ) (wC wB : ℝ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  wC * macroCrossC d α H + wB * macroCrossB d α H + macroCrossA d α H

/-- Total macroscopic interaction functional of Sobolev order $m \ge 1$. -/
@[expose] noncomputable def macroHypoFunc (d m : ℕ) (wC wB : ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ torusMultiIndices d (m - 1), macroHypoSingle d wC wB α H

@[simp]
lemma macroCrossC_def (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroCrossC d α H = ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
        (guoBasis d ⟨d + 1, by omega⟩) x *
      macroPairing d (phasePartialDeriv α 0 H) (dualZetaC d i) x := rfl

@[simp]
lemma macroCrossB_def (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroCrossB d α H = ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
      (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
          (guoBasis d ⟨j.1 + 1, by omega⟩) x +
        macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 H)
          (guoBasis d ⟨i.1 + 1, by omega⟩) x -
        (if i = j then
          (2 / (d : ℝ)) * ∑ k : Fin d,
            macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
              (guoBasis d ⟨k.1 + 1, by omega⟩) x
        else 0)) *
      macroPairing d (phasePartialDeriv α 0 H) (dualZetaB d i j) x := rfl

@[simp]
lemma macroCrossA_def (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroCrossA d α H = ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H) (guoBasis d 0) x *
      macroPairing d (phasePartialDeriv α 0 H) (dualZetaA d i) x := rfl

@[simp]
lemma macroHypoSingle_def (d : ℕ) (wC wB : ℝ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroHypoSingle d wC wB α H =
      wC * macroCrossC d α H + wB * macroCrossB d α H + macroCrossA d α H := rfl

@[simp]
lemma macroHypoFunc_def (d m : ℕ) (wC wB : ℝ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroHypoFunc d m wC wB H =
      ∑ α ∈ torusMultiIndices d (m - 1), macroHypoSingle d wC wB α H := rfl

lemma macroPairing_add_single_eq_torusOnlyDeriv {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hh : HasPhaseBoundedDerivs d (∑ k, α k + 2) H)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_m : AEStronglyMeasurable ζ volume)
    {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (i : Fin d) (x : UnitAddTorus (Fin d)) :
    macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H) ζ x =
      torusOnlyDeriv i (macroPairing d (phasePartialDeriv α 0 H) ζ) x := by
  have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α 0 H) :=
    (hh.of_le hHα_ord).phasePartialDeriv_bdd α 0
  have hζ_l1 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |ζ w|) volume :=
    integrable_abs_of_le_qM hζ_m hζ_bd
  have hmp := (macroPairing_contDiff_one hHα hζ_m hζ_l1).2 i x
  have hsm : IsPhaseSmooth d (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k + 1 : ℕ) H :=
    hh.1.of_le (Nat.cast_le.mpr (by simp))
  have htd := phasePartialDeriv_add_single_left_sharp α 0 i hsm
  rw [hmp, ← htd]

lemma integral_macroPairing_sq_le {d : ℕ}
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (F q.1 q.2) ^ 2) (volume.prod volume))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_m : AEStronglyMeasurable ζ volume)
    {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (macroPairing d F ζ x) ^ 2) volume ∧
    (∫ x : UnitAddTorus (Fin d), (macroPairing d F ζ x) ^ 2) ≤
      (∫ w : EuclideanSpace ℝ (Fin d), (ζ w) ^ 2) *
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (F q.1 q.2) ^ 2 := by
  have hζ_l2 : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ (ζ w) ^ 2) volume :=
    integrable_sq_of_le_qM hζ_m hζ_bd
  have hζ_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2 * ζ q.2)
      (volume.prod volume) :=
    hF_cont.aestronglyMeasurable.mul
      (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmp_aem : AEStronglyMeasurable (macroPairing d F ζ) volume :=
    hζ_aem.integral_prod_right'
  have hae_x : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      Integrable (fun w ↦ (F x w) ^ 2) volume :=
    hF_l2.prod_right_ae
  have hpt : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      (macroPairing d F ζ x) ^ 2 ≤
        (∫ w, (ζ w) ^ 2) * ∫ w, (F x w) ^ 2 := by
    filter_upwards [hae_x] with x hx_l2
    have hx_m : AEStronglyMeasurable (fun w ↦ F x w) volume :=
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hmul : Integrable (fun w ↦ F x w * ζ w) volume :=
      integrable_mul_of_sq_integrable hx_m hζ_m hx_l2 hζ_l2
    have hcs := integral_sq_mul_le hx_l2 hζ_l2 hmul
    change (∫ w, F x w * ζ w) ^ 2 ≤ _
    linarith [mul_comm (∫ w, (F x w) ^ 2) (∫ w, (ζ w) ^ 2)]
  have hint_rhs : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∫ w, (ζ w) ^ 2) * ∫ w, (F x w) ^ 2) volume :=
    hF_l2.integral_prod_left.const_mul _
  have hint_lhs : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (macroPairing d F ζ x) ^ 2) volume := by
    refine hint_rhs.mono' (hmp_aem.pow 2) ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hint_lhs, ?_⟩
  calc (∫ x : UnitAddTorus (Fin d), (macroPairing d F ζ x) ^ 2)
      ≤ ∫ x : UnitAddTorus (Fin d), (∫ w, (ζ w) ^ 2) * ∫ w, (F x w) ^ 2 :=
        integral_mono_ae hint_lhs hint_rhs hpt
    _ = (∫ w, (ζ w) ^ 2) * ∫ x : UnitAddTorus (Fin d), ∫ w, (F x w) ^ 2 :=
        integral_const_mul _ _
    _ = (∫ w, (ζ w) ^ 2) *
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (F q.1 q.2) ^ 2 := by
        rw [Measure.volume_eq_prod, integral_prod _ hF_l2]

lemma abs_integral_mul_le_sq_avg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hg : Integrable (fun ω ↦ (g ω) ^ 2) μ) :
    Integrable (fun ω ↦ f ω * g ω) μ ∧
    |∫ ω, f ω * g ω ∂μ| ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hmul : Integrable (fun ω ↦ f ω * g ω) μ :=
    integrable_mul_of_sq_integrable hf_m hg_m hf hg
  have hcs := integral_sq_mul_le hf hg hmul
  have hsq : |∫ ω, f ω * g ω ∂μ| ^ 2 ≤
      (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hcs
  have hrhs_nn : 0 ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨hmul, ?_⟩
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

lemma abs_integral_mul_le_half_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun ω ↦ (f ω) ^ 2) μ) (hg : Integrable (fun ω ↦ (g ω) ^ 2) μ) :
    |∫ ω, f ω * g ω ∂μ| ≤
      (1 / 2 : ℝ) * ((∫ ω, (f ω) ^ 2 ∂μ) + (∫ ω, (g ω) ^ 2 ∂μ)) := by
  have h := (abs_integral_mul_le_sq_avg hf_m hg_m hf hg).2
  have hsq : Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) ≤
      (1 / 2 : ℝ) * ((∫ ω, (f ω) ^ 2 ∂μ) + (∫ ω, (g ω) ^ 2 ∂μ)) := by
    have h1 := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω))
    have h2 := Real.sq_sqrt (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (g ω))
    nlinarith [sq_nonneg
      (Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) - Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ))]
  exact h.trans hsq

lemma integral_phasePartialDeriv_sq_le_phaseNormSq {d m : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α β : Fin d → ℕ} (hαβ : ∑ i, α i + ∑ i, β i ≤ m) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α β H q.1 q.2) ^ 2) ≤ phaseNormSq d m H := by
  rw [phaseNormSq_def]
  exact Finset.single_le_sum (f := fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ((mem_phaseMultiIndices (p := (α, β))).mpr hαβ)

lemma macroPairing_contDiff_of_phaseSmooth {d : ℕ}
    {F : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : Continuous (Function.uncurry F))
    (hF_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (F q.1 q.2) ^ 2) (volume.prod volume))
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ} (hζ_m : AEStronglyMeasurable ζ volume)
    {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v) :
    AEStronglyMeasurable (macroPairing d F ζ) volume ∧
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (macroPairing d F ζ x) ^ 2) volume := by
  have hζ_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F q.1 q.2 * ζ q.2)
      (volume.prod volume) :=
    hF_cont.aestronglyMeasurable.mul
      (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  exact ⟨hζ_aem.integral_prod_right',
    (integral_macroPairing_sq_le hF_cont hF_l2 hζ_m hζ_bd).1⟩

private lemma sq_sum_le_card_mul_sum_sq_hypo {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hcross : 2 * f a * ∑ i ∈ s, f i ≤
        (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
      rw [Finset.mul_sum]
      calc (∑ i ∈ s, 2 * f a * f i)
          ≤ ∑ i ∈ s, ((f a) ^ 2 + (f i) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (f a - f i)]
        _ = (s.card : ℝ) * (f a) ^ 2 + ∑ i ∈ s, (f i) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    nlinarith [sq_nonneg (f a), ih]

/-- Pure spatial-derivative ($\beta = 0$) phase-space Sobolev norm squared. -/
@[expose] noncomputable def phaseZeroNormSq (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ torusMultiIndices d m,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α 0 H q.1 q.2) ^ 2

lemma phaseZeroNormSq_def (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseZeroNormSq d m H =
      ∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv α 0 H q.1 q.2) ^ 2 := rfl

lemma phaseZeroNormSq_nonneg (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseZeroNormSq d m H :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

lemma phaseZeroNormSq_le_phaseNormSq (d m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseZeroNormSq d m H ≤ phaseNormSq d m H := by
  rw [phaseZeroNormSq_def, phaseNormSq_def]
  have heq : (∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv α 0 H q.1 q.2) ^ 2) =
      ∑ p ∈ (phaseMultiIndices d m).filter (fun p ↦ p.2 = 0),
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2 := by
    refine Finset.sum_bij (fun α _ ↦ (α, 0)) ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter, mem_phaseMultiIndices]
      refine ⟨?_, rfl⟩
      simpa using mem_torusMultiIndices.mp hα
    · intro α₁ _ α₂ _ h; exact (Prod.mk.inj h).1
    · intro p hp
      rw [Finset.mem_filter, mem_phaseMultiIndices] at hp
      refine ⟨p.1, mem_torusMultiIndices.mpr (by omega), Prod.ext rfl hp.2.symm⟩
    · intro α _; rfl
  rw [heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

lemma integral_phasePartialDeriv_sq_le_phaseZeroNormSq {d m : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ m) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (phasePartialDeriv α 0 H q.1 q.2) ^ 2) ≤ phaseZeroNormSq d m H := by
  rw [phaseZeroNormSq_def]
  exact Finset.single_le_sum (f := fun α' : Fin d → ℕ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (phasePartialDeriv α' 0 H q.1 q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (mem_torusMultiIndices.mpr hα)

lemma exists_macroHypoFunc_abs_le_zero {d m : ℕ} (hm : 1 ≤ m) (wC wB : ℝ) :
    ∃ Ceq : ℝ, 0 ≤ Ceq ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d m H →
        (∀ p ∈ phaseMultiIndices d m,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) →
        |macroHypoFunc d m wC wB H| ≤ Ceq * phaseZeroNormSq d m H := by
  have hterm : ∀ α ∈ torusMultiIndices d (m - 1),
      ∃ Cα : ℝ, 0 ≤ Cα ∧
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d m H →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) →
          |macroHypoSingle d wC wB α H| ≤ Cα * phaseZeroNormSq d m H := by
    intro α hα
    have hα_ord : ∑ i, α i ≤ m - 1 := mem_torusMultiIndices.mp hα
    have hζ_norm_le : ∀ {ζ : EuclideanSpace ℝ (Fin d) → ℝ},
        AEStronglyMeasurable ζ volume → ∀ {C : ℝ}, (∀ v, |ζ v| ≤ C * qM d v) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d m H →
          (∀ p ∈ phaseMultiIndices d m,
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) →
          ∀ (γ_idx : Fin d → ℕ), ∑ k, γ_idx k ≤ m →
            AEStronglyMeasurable (macroPairing d (phasePartialDeriv γ_idx 0 H) ζ) volume ∧
            Integrable (fun x : UnitAddTorus (Fin d) ↦
              (macroPairing d (phasePartialDeriv γ_idx 0 H) ζ x) ^ 2) volume ∧
            (∫ x : UnitAddTorus (Fin d),
              (macroPairing d (phasePartialDeriv γ_idx 0 H) ζ x) ^ 2) ≤
              (∫ w, (ζ w) ^ 2) * phaseZeroNormSq d m H := by
      intro ζ hζ_m C hζ_bd H hH_sm hH_l2 γ_idx hγ_ord
      have hγ_ord' : ∑ k, γ_idx k + ∑ k, (0 : Fin d → ℕ) k ≤ m := by simpa using hγ_ord
      have hsm_γ : Continuous (Function.uncurry (phasePartialDeriv γ_idx 0 H)) :=
        (IsPhaseSmooth.phasePartialDeriv_smooth γ_idx 0
          (hH_sm.of_le (by
            exact_mod_cast (by simpa using hγ_ord :
              0 + ∑ k, γ_idx k + ∑ k, (0 : Fin d → ℕ) k ≤ m)))).continuous
      have hl2_γ := hH_l2 (γ_idx, 0) (mem_phaseMultiIndices.mpr hγ_ord')
      obtain ⟨hm_γ, hi_γ⟩ := macroPairing_contDiff_of_phaseSmooth hsm_γ hl2_γ hζ_m hζ_bd
      have hle := (integral_macroPairing_sq_le hsm_γ hl2_γ hζ_m hζ_bd).2
      have hζ_nn : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), (ζ w) ^ 2 :=
        integral_nonneg fun _ ↦ sq_nonneg _
      refine ⟨hm_γ, hi_γ, hle.trans (mul_le_mul_of_nonneg_left
        (integral_phasePartialDeriv_sq_le_phaseZeroNormSq hγ_ord) hζ_nn)⟩
    have hα_m : ∑ i, α i ≤ m := by omega
    have hα_s : ∀ i : Fin d, ∑ k, (α + Pi.single i 1 : Fin d → ℕ) k ≤ m := fun i ↦ by
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ↓reduceIte]
      omega
    let K_c : ℝ := ∑ i : Fin d, (1 / 2 : ℝ) *
      ((∫ w, (guoBasis d ⟨d + 1, by omega⟩ w) ^ 2) + ∫ w, (dualZetaC d i w) ^ 2)
    let K_b : ℝ := ∑ i : Fin d, ∑ j : Fin d, (1 / 2 : ℝ) *
      (3 * ((∫ w, (guoBasis d ⟨j.1 + 1, by omega⟩ w) ^ 2) +
          (∫ w, (guoBasis d ⟨i.1 + 1, by omega⟩ w) ^ 2) +
          (2 / (d : ℝ)) ^ 2 * (d : ℝ) * ∑ k : Fin d,
            (∫ w, (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2)) +
        ∫ w, (dualZetaB d i j w) ^ 2)
    let K_a : ℝ := ∑ i : Fin d, (1 / 2 : ℝ) *
      ((∫ w, (guoBasis d 0 w) ^ 2) + ∫ w, (dualZetaA d i w) ^ 2)
    let Cα : ℝ := |wC| * K_c + |wB| * K_b + K_a
    have hCα_nn : 0 ≤ Cα := by
      have hint_nn : ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ}, 0 ≤ ∫ w, (g w) ^ 2 :=
        fun {g} ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : 0 ≤ K_c := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by norm_num) (add_nonneg hint_nn hint_nn)
      have h2 : 0 ≤ K_b := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        have hs1 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d),
            (guoBasis d ⟨j.1 + 1, by omega⟩ w) ^ 2 := hint_nn
        have hs2 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d),
            (guoBasis d ⟨i.1 + 1, by omega⟩ w) ^ 2 := hint_nn
        have hs3 : 0 ≤ ∑ k : Fin d, ∫ w : EuclideanSpace ℝ (Fin d),
            (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ hint_nn
        have hs4 : 0 ≤ ∫ w : EuclideanSpace ℝ (Fin d), (dualZetaB d i j w) ^ 2 := hint_nn
        positivity
      have h3 : 0 ≤ K_a := Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (by norm_num) (add_nonneg hint_nn hint_nn)
      dsimp only [Cα]
      positivity
    refine ⟨Cα, hCα_nn, fun {H} hH_sm hH_l2 ↦ ?_⟩
    have hbdC : |macroCrossC d α H| ≤ K_c * phaseZeroNormSq d m H := by
      dsimp only [K_c]
      rw [macroCrossC, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨_, _, hbd0⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
      obtain ⟨_, _, hbd1⟩ := dualZetaC_abs_le_qM d i
      obtain ⟨hm1, hi1, hle1⟩ := hζ_norm_le
        (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd0 hH_sm hH_l2
        (α + Pi.single i 1) (hα_s i)
      obtain ⟨hm2, hi2, hle2⟩ := hζ_norm_le
        (measurable_dualZetaC d i).aestronglyMeasurable hbd1 hH_sm hH_l2 α hα_m
      calc |∫ x : UnitAddTorus (Fin d),
              macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
                (guoBasis d ⟨d + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 H) (dualZetaC d i) x|
          ≤ (1 / 2 : ℝ) * ((∫ x, (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
                (guoBasis d ⟨d + 1, by omega⟩) x) ^ 2) +
              ∫ x, (macroPairing d (phasePartialDeriv α 0 H) (dualZetaC d i) x) ^ 2) :=
            abs_integral_mul_le_half_add hm1 hm2 hi1 hi2
        _ ≤ (1 / 2 : ℝ) *
              (((∫ w, (guoBasis d ⟨d + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H) +
                (∫ w, (dualZetaC d i w) ^ 2) * phaseZeroNormSq d m H) := by gcongr
        _ = _ := by ring
    have hbdA : |macroCrossA d α H| ≤ K_a * phaseZeroNormSq d m H := by
      dsimp only [K_a]
      rw [macroCrossA, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      obtain ⟨_, _, hbd0⟩ := guoBasis_abs_le_qM d 0
      obtain ⟨_, _, hbd1⟩ := dualZetaA_abs_le_qM d i
      obtain ⟨hm1, hi1, hle1⟩ := hζ_norm_le
        (measurable_guoBasis d 0).aestronglyMeasurable hbd0 hH_sm hH_l2
        (α + Pi.single i 1) (hα_s i)
      obtain ⟨hm2, hi2, hle2⟩ := hζ_norm_le
        (measurable_dualZetaA d i).aestronglyMeasurable hbd1 hH_sm hH_l2 α hα_m
      calc |∫ x : UnitAddTorus (Fin d),
              macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H) (guoBasis d 0) x *
              macroPairing d (phasePartialDeriv α 0 H) (dualZetaA d i) x|
          ≤ (1 / 2 : ℝ) * ((∫ x, (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
                (guoBasis d 0) x) ^ 2) +
              ∫ x, (macroPairing d (phasePartialDeriv α 0 H) (dualZetaA d i) x) ^ 2) :=
            abs_integral_mul_le_half_add hm1 hm2 hi1 hi2
        _ ≤ (1 / 2 : ℝ) *
              (((∫ w, (guoBasis d 0 w) ^ 2) * phaseZeroNormSq d m H) +
                (∫ w, (dualZetaA d i w) ^ 2) * phaseZeroNormSq d m H) := by gcongr
        _ = _ := by ring
    have hbdB : |macroCrossB d α H| ≤ K_b * phaseZeroNormSq d m H := by
      dsimp only [K_b]
      rw [macroCrossB, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hbm : ∀ r s : Fin d,
          AEStronglyMeasurable (macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
            (guoBasis d ⟨s.1 + 1, by omega⟩)) volume ∧
          Integrable (fun x ↦ (macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
            (guoBasis d ⟨s.1 + 1, by omega⟩) x) ^ 2) volume ∧
          (∫ x, (macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
              (guoBasis d ⟨s.1 + 1, by omega⟩) x) ^ 2) ≤
            (∫ w, (guoBasis d ⟨s.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H :=
            fun r s ↦
        let ⟨_, _, hbd_s⟩ := guoBasis_abs_le_qM d ⟨s.1 + 1, by omega⟩
        hζ_norm_le (measurable_guoBasis d ⟨s.1 + 1, by omega⟩).aestronglyMeasurable
          hbd_s hH_sm hH_l2 (α + Pi.single r 1) (hα_s r)
      obtain ⟨_, _, hbdZ⟩ := dualZetaB_abs_le_qM d i j
      obtain ⟨hmZ, hiZ, hleZ⟩ := hζ_norm_le
        (measurable_dualZetaB d i j).aestronglyMeasurable hbdZ hH_sm hH_l2 α hα_m
      let P1 : UnitAddTorus (Fin d) → ℝ :=
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
          (guoBasis d ⟨j.1 + 1, by omega⟩)
      let P2 : UnitAddTorus (Fin d) → ℝ :=
        macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 H)
          (guoBasis d ⟨i.1 + 1, by omega⟩)
      let Pdiv : UnitAddTorus (Fin d) → ℝ := fun x ↦
        if i = j then (2 / (d : ℝ)) * ∑ k : Fin d,
          macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
            (guoBasis d ⟨k.1 + 1, by omega⟩) x else 0
      let Psym : UnitAddTorus (Fin d) → ℝ := fun x ↦ P1 x + P2 x - Pdiv x
      have hP1 := hbm i j
      have hP2 := hbm j i
      have hPdiv_m : AEStronglyMeasurable Pdiv volume := by
        by_cases hij : i = j
        · have hsum_m : AEStronglyMeasurable (fun x ↦ ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) volume :=
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hbm k k).1
          have heq : Pdiv = fun x ↦ (2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x := funext fun x ↦ by
            simp only [Pdiv, hij, ↓reduceIte]
          rw [heq]
          exact hsum_m.const_mul _
        · simp only [Pdiv, hij, ↓reduceIte]; exact aestronglyMeasurable_const
      have hPsym_m : AEStronglyMeasurable Psym volume := (hP1.1.add hP2.1).sub hPdiv_m
      have hPdiv_sq : Integrable (fun x ↦ (Pdiv x) ^ 2) volume ∧
          (∫ x, (Pdiv x) ^ 2) ≤ (2 / (d : ℝ)) ^ 2 * (d : ℝ) *
            ∑ k : Fin d,
              (∫ w, (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H := by
        by_cases hij : i = j
        · have hsum_m : AEStronglyMeasurable (fun x ↦ ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) volume :=
            Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ (hbm k k).1
          have hsum_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
              (∑ k : Fin d, macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2) volume := by
            have hmaj : Integrable (fun x : UnitAddTorus (Fin d) ↦ (d : ℝ) * ∑ k : Fin d,
                (macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2) volume :=
              (integrable_finset_sum_macro Finset.univ fun k _ ↦ (hbm k k).2.1).const_mul _
            refine hmaj.mono' (hsum_m.pow 2) (.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            simpa only [Finset.card_univ, Fintype.card_fin] using
              sq_sum_le_card_mul_sum_sq_hypo (Finset.univ)
                (fun k : Fin d ↦ macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x)
          have hPdiv_eq : (fun x ↦ (Pdiv x) ^ 2) = fun x ↦ (2 / (d : ℝ)) ^ 2 *
              (∑ k : Fin d, macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2 := by
            ext x; simp only [Pdiv, hij, ↓reduceIte, mul_pow]
          rw [hPdiv_eq]
          refine ⟨hsum_int.const_mul _, ?_⟩
          rw [integral_const_mul]
          have hle_sum : (∫ x, (∑ k : Fin d, macroPairing d
                (phasePartialDeriv (α + Pi.single k 1) 0 H)
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2) ≤
              (d : ℝ) * ∑ k : Fin d,
                (∫ w, (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H := by
            have hmaj : Integrable (fun x : UnitAddTorus (Fin d) ↦ (d : ℝ) * ∑ k : Fin d,
                (macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2) volume :=
              (integrable_finset_sum_macro Finset.univ fun k _ ↦ (hbm k k).2.1).const_mul _
            have h1 := integral_mono hsum_int hmaj fun x ↦ by
              simpa only [Finset.card_univ, Fintype.card_fin] using
                sq_sum_le_card_mul_sum_sq_hypo (Finset.univ)
                  (fun k : Fin d ↦ macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
                    (guoBasis d ⟨k.1 + 1, by omega⟩) x)
            rw [integral_const_mul, integral_finset_sum_macro Finset.univ fun k _ ↦ (hbm k k).2.1]
              at h1
            exact h1.trans (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ (hbm k k).2.2) (Nat.cast_nonneg _))
          calc (2 / (d : ℝ)) ^ 2 * ∫ x, (∑ k : Fin d, macroPairing d
                  (phasePartialDeriv (α + Pi.single k 1) 0 H)
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) ^ 2
              ≤ (2 / (d : ℝ)) ^ 2 * ((d : ℝ) * ∑ k : Fin d,
                  (∫ w, (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H) :=
                mul_le_mul_of_nonneg_left hle_sum (sq_nonneg _)
            _ = _ := by ring
        · have hPdiv_z : (fun x ↦ (Pdiv x) ^ 2) = fun _ ↦ (0 : ℝ) := by
            ext x; simp [Pdiv, hij]
          rw [hPdiv_z]
          refine ⟨integrable_zero _ _ _, ?_⟩
          rw [integral_zero]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
              (phaseZeroNormSq_nonneg d m H))
      have hPsym_sq : Integrable (fun x ↦ (Psym x) ^ 2) volume ∧
          (∫ x, (Psym x) ^ 2) ≤
            3 * ((∫ x, (P1 x) ^ 2) + (∫ x, (P2 x) ^ 2) + ∫ x, (Pdiv x) ^ 2) := by
        have hP1_sq : Integrable (fun x ↦ (P1 x) ^ 2) volume := hP1.2.1
        have hP2_sq : Integrable (fun x ↦ (P2 x) ^ 2) volume := hP2.2.1
        have hP12_sq : Integrable (fun x ↦ (P1 x) ^ 2 + (P2 x) ^ 2) volume := hP1_sq.add hP2_sq
        have hmaj : Integrable (fun x ↦ 3 * ((P1 x) ^ 2 + (P2 x) ^ 2 + (Pdiv x) ^ 2)) volume :=
          (hP12_sq.add hPdiv_sq.1).const_mul 3
        have hint : Integrable (fun x ↦ (Psym x) ^ 2) volume := by
          refine hmaj.mono' (hPsym_m.pow 2) (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          dsimp only [Psym]
          nlinarith [sq_nonneg (P1 x - P2 x), sq_nonneg (P1 x + Pdiv x),
            sq_nonneg (P2 x + Pdiv x)]
        refine ⟨hint, ?_⟩
        have hmono := integral_mono hint hmaj fun x ↦ by
          dsimp only [Psym]
          nlinarith [sq_nonneg (P1 x - P2 x), sq_nonneg (P1 x + Pdiv x),
            sq_nonneg (P2 x + Pdiv x)]
        rw [integral_const_mul, integral_add hP12_sq hPdiv_sq.1,
          integral_add hP1_sq hP2_sq] at hmono
        exact hmono
      calc |∫ x : UnitAddTorus (Fin d), Psym x *
              macroPairing d (phasePartialDeriv α 0 H) (dualZetaB d i j) x|
          ≤ (1 / 2 : ℝ) * ((∫ x, (Psym x) ^ 2) +
              ∫ x, (macroPairing d (phasePartialDeriv α 0 H) (dualZetaB d i j) x) ^ 2) :=
            abs_integral_mul_le_half_add hPsym_m hmZ hPsym_sq.1 hiZ
        _ ≤ (1 / 2 : ℝ) *
              (3 * ((∫ w, (guoBasis d ⟨j.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H +
                  (∫ w, (guoBasis d ⟨i.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H +
                  (2 / (d : ℝ)) ^ 2 * (d : ℝ) * ∑ k : Fin d,
                    (∫ w, (guoBasis d ⟨k.1 + 1, by omega⟩ w) ^ 2) * phaseZeroNormSq d m H) +
                (∫ w, (dualZetaB d i j w) ^ 2) * phaseZeroNormSq d m H) := by
            gcongr
            exact hPsym_sq.2.trans (mul_le_mul_of_nonneg_left
              (add_le_add (add_le_add hP1.2.2 hP2.2.2) hPdiv_sq.2) (by norm_num))
        _ = _ := by
            simp only [← Finset.sum_mul]
            ring
    rw [macroHypoSingle]
    have htri : |wC * macroCrossC d α H + wB * macroCrossB d α H + macroCrossA d α H| ≤
        |wC| * |macroCrossC d α H| + |wB| * |macroCrossB d α H| + |macroCrossA d α H| := by
      calc |wC * macroCrossC d α H + wB * macroCrossB d α H + macroCrossA d α H|
          ≤ |wC * macroCrossC d α H + wB * macroCrossB d α H| + |macroCrossA d α H| :=
            abs_add_le _ _
        _ ≤ (|wC * macroCrossC d α H| + |wB * macroCrossB d α H|) + |macroCrossA d α H| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by rw [abs_mul, abs_mul]
    calc |wC * macroCrossC d α H + wB * macroCrossB d α H + macroCrossA d α H|
        ≤ |wC| * |macroCrossC d α H| + |wB| * |macroCrossB d α H| + |macroCrossA d α H| := htri
      _ ≤ |wC| * (K_c * phaseZeroNormSq d m H) + |wB| * (K_b * phaseZeroNormSq d m H) +
            K_a * phaseZeroNormSq d m H := by gcongr
      _ = Cα * phaseZeroNormSq d m H := by dsimp only [Cα]; ring
  classical
  choose Cα hCα_nn hCα_bd using
    fun α : { q : Fin d → ℕ // q ∈ torusMultiIndices d (m - 1) } ↦ hterm α.1 α.2
  let Ceq : ℝ := ∑ α : { q : Fin d → ℕ // q ∈ torusMultiIndices d (m - 1) }, Cα α
  refine ⟨Ceq, Finset.sum_nonneg fun α _ ↦ hCα_nn α, fun {H} hH_sm hH_l2 ↦ ?_⟩
  rw [macroHypoFunc, ← Finset.sum_coe_sort (torusMultiIndices d (m - 1))]
  calc |∑ α : { q : Fin d → ℕ // q ∈ torusMultiIndices d (m - 1) },
          macroHypoSingle d wC wB α.1 H|
      ≤ ∑ α : { q : Fin d → ℕ // q ∈ torusMultiIndices d (m - 1) },
          |macroHypoSingle d wC wB α.1 H| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α : { q : Fin d → ℕ // q ∈ torusMultiIndices d (m - 1) },
          Cα α * phaseZeroNormSq d m H := Finset.sum_le_sum fun α _ ↦ hCα_bd α hH_sm hH_l2
    _ = Ceq * phaseZeroNormSq d m H := by rw [← Finset.sum_mul]

lemma exists_macroHypoFunc_abs_le {d m : ℕ} (hm : 1 ≤ m) (wC wB : ℝ) :
    ∃ Ceq : ℝ, 0 ≤ Ceq ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d m H →
        (∀ p ∈ phaseMultiIndices d m,
          Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (phasePartialDeriv p.1 p.2 H q.1 q.2) ^ 2) (volume.prod volume)) →
        |macroHypoFunc d m wC wB H| ≤ Ceq * phaseNormSq d m H := by
  obtain ⟨Ceq, hCeq_nn, hbd⟩ := exists_macroHypoFunc_abs_le_zero (d := d) hm wC wB
  refine ⟨Ceq, hCeq_nn, fun {H} hsm hl2 ↦ ?_⟩
  exact (hbd hsm hl2).trans
    (mul_le_mul_of_nonneg_left (phaseZeroNormSq_le_phaseNormSq d m H) hCeq_nn)

end MacroHypoFunctional

section MacroMicroRemainders

private lemma continuous_finset_sum_hypo {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_guoBasis_hypo (d : ℕ) (j : Fin (d + 2)) :
    Continuous (guoBasis d j) := by
  have hsqrtM : Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d v)) :=
    (contDiff_standardMaxwellian d).continuous.sqrt
  by_cases hj0 : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    simpa [funext (guoBasis_zero d)] using hsqrtM
  · by_cases hjd : j.1 ≤ d
    · let i : Fin d := ⟨j.1 - 1, by omega⟩
      have hj' : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hj']
      have heq : guoBasis d ⟨i.1 + 1, by omega⟩ =
          fun v ↦ v i * Real.sqrt (standardMaxwellian d v) := funext (guoBasis_coord i)
      rw [heq]
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).mul hsqrtM
    · have hj_lt : j.1 < d + 2 := j.isLt
      have hj_eq : j.1 = d + 1 := by omega
      have hj' : j = ⟨d + 1, by omega⟩ := Fin.ext hj_eq
      rw [hj']
      have heq : guoBasis d ⟨d + 1, by omega⟩ = fun v ↦
          ((‖v‖ ^ 2 - (d : ℝ)) / Real.sqrt (2 * (d : ℝ))) *
            Real.sqrt (standardMaxwellian d v) := funext (guoBasis_energy d)
      rw [heq]
      exact (((continuous_norm.pow 2).sub continuous_const).div_const _).mul hsqrtM

private lemma continuous_macroCoord_of_bdd {d : ℕ}
    {G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : HasPhaseBoundedDerivs d 0 G) (j : Fin (d + 2)) :
    Continuous (macroCoord d j G) := by
  obtain ⟨C₀, _, hC₀⟩ := hG.2 0 0 (by simp)
  have hC₀' : ∀ x w, |G x w| ≤ C₀ := fun x w ↦ by
    simpa [phasePartialDeriv_zero_zero] using hC₀ x w
  obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d j
  have hζ_int : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦ |guoBasis d j w|) volume :=
    integrable_abs_of_le_qM (measurable_guoBasis d j).aestronglyMeasurable hbj
  refine continuous_of_dominated
    (F := fun (x : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) ↦
      G x w * guoBasis d j w)
    (bound := fun w ↦ C₀ * |guoBasis d j w|) ?_ ?_ (hζ_int.const_mul C₀) ?_
  · intro x
    exact ((hG.1.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (measurable_guoBasis d j).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC₀' x w) (abs_nonneg _)
  · refine Filter.Eventually.of_forall fun w ↦ ?_
    exact (hG.1.continuous.comp (continuous_id.prodMk continuous_const)).mul continuous_const

/-- Pure spatial-derivative ($\beta = 0$) microscopic collision dissipation squared. -/
@[expose] noncomputable def phaseZeroDissSq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ α ∈ torusMultiIndices d m,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b q.2 *
        (phasePartialDeriv α 0 H q.1 q.2 -
          guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2

@[simp]
lemma phaseZeroDissSq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseZeroDissSq d γ b m H =
      ∑ α ∈ torusMultiIndices d m,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          guoCollisionFreq d γ b q.2 *
            (phasePartialDeriv α 0 H q.1 q.2 -
              guoMacroProj d (phasePartialDeriv α 0 H q.1) q.2) ^ 2 := rfl

lemma phaseZeroDissSq_nonneg {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ phaseZeroDissSq d γ b m H := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  exact Finset.sum_nonneg fun _ _ ↦
    integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)

lemma phaseZeroDissSq_le_phaseDissSq {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (m : ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseZeroDissSq d γ b m H ≤ phaseDissSq d γ b m H := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hbd v).1
  rw [phaseZeroDissSq_def, phaseDissSq_def]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by
    split_ifs
    · exact integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _)
    · exact le_rfl)

lemma integrable_guoNuNormSq_sub_proj {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hh_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b m H)
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ m) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦
      guoNuNormSq d γ b (fun w ↦ phasePartialDeriv α 0 H x w -
        guoMacroProj d (phasePartialDeriv α 0 H x) w)) volume ∧
    (∫ x : UnitAddTorus (Fin d),
      guoNuNormSq d γ b (fun w ↦ phasePartialDeriv α 0 H x w -
        guoMacroProj d (phasePartialDeriv α 0 H x) w)) ≤ phaseZeroDissSq d γ b m H := by
  let Hα := phasePartialDeriv α 0 H
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ m := by simpa using hα
  have hα_bdd_ord : 0 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 1 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add, le_refl]
  have hh_bdd : HasPhaseBoundedDerivs d 0 Hα :=
    ((hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (∑ i, α i + 1)).of_le
      hα_bdd_ord).phasePartialDeriv_bdd α 0
  have hP_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoMacroProj d (Hα q.1) q.2) := by
    have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoMacroProj d (Hα q.1) q.2) =
        fun q ↦ ∑ j : Fin (d + 2), macroCoord d j Hα q.1 * guoBasis d j q.2 := rfl
    rw [hsum]
    refine continuous_finset_sum_hypo Finset.univ fun j _ ↦ ?_
    exact ((continuous_macroCoord_of_bdd hh_bdd j).comp continuous_fst).mul
      ((continuous_guoBasis_hypo d j).comp continuous_snd)
  obtain ⟨ν₀, _, hν₀, _, hν_bd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_nn : ∀ v, 0 ≤ guoCollisionFreq d γ b v := fun v ↦
    (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)).le.trans (hν_bd v).1
  have hP_nu_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2)
      (volume.prod volume) := by
    have hterm_int : ∀ j : Fin (d + 2),
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2)
          (volume.prod volume) := fun j ↦ by
      obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ
        (continuous_macroCoord_of_bdd hh_bdd j).continuousOn
      have hj_nu := guoNuMem_guoBasis hd hγ₀ hγ₁ hb j
      have hmaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B ^ 2 * (guoCollisionFreq d γ b q.2 * (guoBasis d j q.2) ^ 2))
          (volume.prod volume) :=
        (integrable_const (B ^ 2)).mul_prod hj_nu.2
      have hm : AEStronglyMeasurable
          (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            guoCollisionFreq d γ b q.2 * (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2)
          (volume.prod volume) :=
        (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd).mul
          ((((continuous_macroCoord_of_bdd hh_bdd j).comp continuous_fst).mul
            ((continuous_guoBasis_hypo d j).comp continuous_snd)).pow 2)).aestronglyMeasurable
      refine hmaj.mono' hm (.of_forall fun q ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _)), mul_pow]
      have hq := hB q.1 (Set.mem_univ q.1)
      rw [Real.norm_eq_abs] at hq
      have hsq : (macroCoord d j Hα q.1) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (macroCoord d j Hα q.1)]
        exact pow_le_pow_left₀ (abs_nonneg _) hq 2
      calc guoCollisionFreq d γ b q.2 * ((macroCoord d j Hα q.1) ^ 2 * (guoBasis d j q.2) ^ 2)
          ≤ guoCollisionFreq d γ b q.2 * (B ^ 2 * (guoBasis d j q.2) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (hν_nn q.2)
        _ = B ^ 2 * (guoCollisionFreq d γ b q.2 * (guoBasis d j q.2) ^ 2) := by ring
    have hmaj : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
          guoCollisionFreq d γ b q.2 * (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2)
        (volume.prod volume) :=
      (integrable_finset_sum_macro Finset.univ fun j _ ↦ hterm_int j).const_mul _
    have hm : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2)
        (volume.prod volume) :=
      (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd).mul
        (hP_cont.pow 2)).aestronglyMeasurable
    refine hmaj.mono' hm (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
    have hP_def : guoMacroProj d (Hα q.1) q.2 =
        ∑ j : Fin (d + 2), macroCoord d j Hα q.1 * guoBasis d j q.2 := rfl
    have hcs : (guoMacroProj d (Hα q.1) q.2) ^ 2 ≤
        ((d : ℝ) + 2) * ∑ j : Fin (d + 2), (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2 := by
      rw [hP_def]
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] using
        sq_sum_le_card_mul_sum_sq_hypo Finset.univ
          (fun j : Fin (d + 2) ↦ macroCoord d j Hα q.1 * guoBasis d j q.2)
    calc guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2
        ≤ guoCollisionFreq d γ b q.2 *
            (((d : ℝ) + 2) * ∑ j : Fin (d + 2),
              (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (hν_nn q.2)
      _ = ((d : ℝ) + 2) * ∑ j : Fin (d + 2),
            guoCollisionFreq d γ b q.2 * (macroCoord d j Hα q.1 * guoBasis d j q.2) ^ 2 := by
          rw [mul_left_comm, Finset.mul_sum]
  have hH_nu_int := hh_nu (α, 0) (mem_phaseMultiIndices.mpr hα_ord)
  have hrem_int : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2)
        (volume.prod volume) :=
      (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.comp continuous_snd).mul
        ((hh_bdd.1.continuous.sub hP_cont).pow 2)).aestronglyMeasurable
    refine ((hH_nu_int.const_mul 2).add (hP_nu_int.const_mul 2)).mono' hm (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hν_nn q.2) (sq_nonneg _))]
    have hsq : (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2 ≤
        2 * (Hα q.1 q.2) ^ 2 + 2 * (guoMacroProj d (Hα q.1) q.2) ^ 2 := by
      nlinarith [sq_nonneg (Hα q.1 q.2 + guoMacroProj d (Hα q.1) q.2)]
    dsimp only [Pi.add_apply]
    calc guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2
        ≤ guoCollisionFreq d γ b q.2 *
            (2 * (Hα q.1 q.2) ^ 2 + 2 * (guoMacroProj d (Hα q.1) q.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (hν_nn q.2)
      _ = 2 * (guoCollisionFreq d γ b q.2 * (Hα q.1 q.2) ^ 2) +
            2 * (guoCollisionFreq d γ b q.2 * (guoMacroProj d (Hα q.1) q.2) ^ 2) := by ring
  refine ⟨hrem_int.integral_prod_left, ?_⟩
  have hprod : (∫ x : UnitAddTorus (Fin d),
      guoNuNormSq d γ b (fun w ↦ Hα x w - guoMacroProj d (Hα x) w)) =
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) ^ 2 := by
    rw [Measure.volume_eq_prod, integral_prod _ hrem_int]
    rfl
  rw [hprod, phaseZeroDissSq_def]
  exact Finset.single_le_sum (f := fun α' : Fin d → ℕ ↦
      ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 *
          (phasePartialDeriv α' 0 H q.1 q.2 -
            guoMacroProj d (phasePartialDeriv α' 0 H q.1) q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun q ↦ mul_nonneg (hν_nn q.2) (sq_nonneg _))
    (mem_torusMultiIndices.mpr hα)

lemma torus_integral_sq_le_phaseZeroDissSq_of_ae_le {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H)
    (hh_fin : ∀ k : ℕ, phaseSobolevENorm k H < ⊤)
    (hh_nu : HasPhaseNuNorm d γ b m H)
    {α : Fin d → ℕ} (hα : ∑ i, α i ≤ m)
    {F : UnitAddTorus (Fin d) → ℝ} (hF_m : AEStronglyMeasurable F volume)
    {K : ℝ} (hK_nn : 0 ≤ K)
    (hF_bd : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      |F x| ≤ K * Real.sqrt (guoNuNormSq d γ b (fun w ↦
        phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w))) :
    Integrable (fun x : UnitAddTorus (Fin d) ↦ (F x) ^ 2) volume ∧
    (∫ x : UnitAddTorus (Fin d), (F x) ^ 2) ≤ K ^ 2 * phaseZeroDissSq d γ b m H := by
  let _ := hK_nn
  obtain ⟨hnu_int, hnu_le⟩ :=
    integrable_guoNuNormSq_sub_proj hd hγ₀ hγ₁ hb hh_sm hh_fin hh_nu hα
  have hpt : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      (F x) ^ 2 ≤ K ^ 2 * guoNuNormSq d γ b (fun w ↦
        phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w) := by
    filter_upwards [hF_bd] with x hx
    have hgnn := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb
      (fun w ↦ phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w)
    calc (F x) ^ 2 = |F x| ^ 2 := (sq_abs _).symm
      _ ≤ (K * Real.sqrt (guoNuNormSq d γ b (fun w ↦
            phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hx 2
      _ = K ^ 2 * guoNuNormSq d γ b (fun w ↦
            phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w) := by
          rw [mul_pow, Real.sq_sqrt hgnn]
  have hF_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦ (F x) ^ 2) volume := by
    refine (hnu_int.const_mul (K ^ 2)).mono' (hF_m.pow 2) ?_
    filter_upwards [hpt] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hF_sq_int, ?_⟩
  calc (∫ x : UnitAddTorus (Fin d), (F x) ^ 2)
      ≤ ∫ x : UnitAddTorus (Fin d), K ^ 2 * guoNuNormSq d γ b (fun w ↦
          phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w) :=
        integral_mono_ae hF_sq_int (hnu_int.const_mul _) hpt
    _ = K ^ 2 * ∫ x : UnitAddTorus (Fin d), guoNuNormSq d γ b (fun w ↦
          phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w) :=
        integral_const_mul _ _
    _ ≤ K ^ 2 * phaseZeroDissSq d γ b m H :=
        mul_le_mul_of_nonneg_left hnu_le (sq_nonneg _)

lemma torus_macroPairing_orthog_sq_le_phaseZeroDissSq {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (horth : ∀ j : Fin (d + 2), (∫ v, guoBasis d j v * ζ v) = 0)
    (α : Fin d → ℕ) (hα : ∑ i, α i ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
        (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
        HasPhaseNuNorm d γ b m H →
        Integrable (fun x : UnitAddTorus (Fin d) ↦
          (macroPairing d (phasePartialDeriv α 0 H) ζ x) ^ 2) volume ∧
        (∫ x : UnitAddTorus (Fin d),
          (macroPairing d (phasePartialDeriv α 0 H) ζ x) ^ 2) ≤
          K * phaseZeroDissSq d γ b m H := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    abs_macroPairing_le_of_orthog hd hγ₀ hγ₁ hb hζ_m hζ_bd horth
  refine ⟨K₀ ^ 2, sq_nonneg _, fun {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ m := by simpa using hα
  have hsm_α := IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α 0 (hh_sm.of_infty)
  have hm_mp : AEStronglyMeasurable (macroPairing d (phasePartialDeriv α 0 H) ζ) volume :=
    (hsm_α.continuous.aestronglyMeasurable.mul
      (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      guoNuMem d γ b (phasePartialDeriv α 0 H x) :=
    hh_nu.ae_guoNuMem (hh_sm.of_infty) hα_ord
  have hbd : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      |macroPairing d (phasePartialDeriv α 0 H) ζ x| ≤
        K₀ * Real.sqrt (guoNuNormSq d γ b (fun w ↦
          phasePartialDeriv α 0 H x w - guoMacroProj d (phasePartialDeriv α 0 H x) w)) := by
    filter_upwards [hae_nu] with x hx
    exact hK₀ (phasePartialDeriv α 0 H) x hx
  exact torus_integral_sq_le_phaseZeroDissSq_of_ae_le hd hγ₀ hγ₁ hb hh_sm hh_fin hh_nu hα
    hm_mp hK₀_nn hbd

lemma torus_coord_sub_proj_sq_le_phaseZeroDissSq {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (k : Fin d) (α : Fin d → ℕ) (hα : ∑ i, α i ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
        (∀ k' : ℕ, phaseSobolevENorm k' H < ⊤) →
        HasPhaseNuNorm d γ b m H →
        Integrable (fun x : UnitAddTorus (Fin d) ↦
          (∫ w, w k * (phasePartialDeriv α 0 H x w -
            guoMacroProj d (phasePartialDeriv α 0 H x) w) * ζ w) ^ 2) volume ∧
        (∫ x : UnitAddTorus (Fin d),
          (∫ w, w k * (phasePartialDeriv α 0 H x w -
            guoMacroProj d (phasePartialDeriv α 0 H x) w) * ζ w) ^ 2) ≤
          K * phaseZeroDissSq d γ b m H := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    abs_integral_coord_mul_sub_guoMacroProj_le hd hγ₀ hγ₁ hb hζ_m hζ_bd k
  refine ⟨K₀ ^ 2, sq_nonneg _, fun {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ m := by simpa using hα
  have hα_bdd_ord : 0 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 1 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add, le_refl]
  have hh_bdd : HasPhaseBoundedDerivs d 0 Hα :=
    ((hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (∑ i, α i + 1)).of_le
      hα_bdd_ord).phasePartialDeriv_bdd α 0
  have hP_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoMacroProj d (Hα q.1) q.2) := by
    have hsum : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        guoMacroProj d (Hα q.1) q.2) =
        fun q ↦ ∑ j : Fin (d + 2), macroCoord d j Hα q.1 * guoBasis d j q.2 := rfl
    rw [hsum]
    exact continuous_finset_sum_hypo Finset.univ fun j _ ↦
      ((continuous_macroCoord_of_bdd hh_bdd j).comp continuous_fst).mul
        ((continuous_guoBasis_hypo d j).comp continuous_snd)
  have hF_m : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, w k * (Hα x w - guoMacroProj d (Hα x) w) * ζ w) volume := by
    have hae : AEStronglyMeasurable
        (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          q.2 k * (Hα q.1 q.2 - guoMacroProj d (Hα q.1) q.2) * ζ q.2) (volume.prod volume) :=
      ((((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp continuous_snd).mul
        (hh_bdd.1.continuous.sub hP_cont)).aestronglyMeasurable).mul
        (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    exact hae.integral_prod_right'
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      guoNuMem d γ b (Hα x) :=
    hh_nu.ae_guoNuMem (hh_sm.of_infty) hα_ord
  have hbd : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      |∫ w, w k * (Hα x w - guoMacroProj d (Hα x) w) * ζ w| ≤
        K₀ * Real.sqrt (guoNuNormSq d γ b (fun w ↦ Hα x w - guoMacroProj d (Hα x) w)) := by
    filter_upwards [hae_nu] with x hx
    exact (hK₀ hx).2
  exact torus_integral_sq_le_phaseZeroDissSq_of_ae_le hd hγ₀ hγ₁ hb hh_sm hh_fin hh_nu hα
    hF_m hK₀_nn hbd

lemma torus_guoLinearL_sq_le_phaseZeroDissSq {d m : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (α : Fin d → ℕ) (hα : ∑ i, α i ≤ m) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
        (∀ k' : ℕ, phaseSobolevENorm k' H < ⊤) →
        HasPhaseNuNorm d γ b m H →
        Integrable (fun x : UnitAddTorus (Fin d) ↦
          (∫ w, guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w) ^ 2) volume ∧
        (∫ x : UnitAddTorus (Fin d),
          (∫ w, guoLinearL d γ b (phasePartialDeriv α 0 H x) w * ζ w) ^ 2) ≤
          K * phaseZeroDissSq d γ b m H := by
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    abs_integral_guoLinearL_mul_sub_proj_le hd hγ₀ hγ₁ hb hζ_m hζ_bd
  refine ⟨K₀ ^ 2, sq_nonneg _, fun {H} hh_sm hh_fin hh_nu ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  have hα_ord : ∑ i, α i + ∑ i, (0 : Fin d → ℕ) i ≤ m := by simpa using hα
  have hα_bdd_ord : 0 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 1 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add, le_refl]
  have hbdd_α : HasPhaseBoundedDerivs d 0 Hα :=
    ((hasPhaseBoundedDerivs_of_infty hh_sm hh_fin (∑ i, α i + 1)).of_le
      hα_bdd_ord).phasePartialDeriv_bdd α 0
  have hL_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoLinearL d γ b (Hα q.1) q.2) :=
    (isPhaseSmooth_guoLinearL hd hγ₀ hγ₁ hb 0 hbdd_α).continuous
  have hF_m : AEStronglyMeasurable (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, guoLinearL d γ b (Hα x) w * ζ w) volume :=
    (hL_cont.aestronglyMeasurable.mul
      (hζ_m.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).integral_prod_right'
  have hae_nu : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      guoNuMem d γ b (Hα x) :=
    hh_nu.ae_guoNuMem (hh_sm.of_infty) hα_ord
  have hbd : ∀ᵐ x ∂(volume : Measure (UnitAddTorus (Fin d))),
      |∫ w, guoLinearL d γ b (Hα x) w * ζ w| ≤
        K₀ * Real.sqrt (guoNuNormSq d γ b (fun w ↦ Hα x w - guoMacroProj d (Hα x) w)) := by
    filter_upwards [hae_nu] with x hx
    exact (hK₀ hx).2
  exact torus_integral_sq_le_phaseZeroDissSq_of_ae_le hd hγ₀ hγ₁ hb hh_sm hh_fin hh_nu hα
    hF_m hK₀_nn hbd

lemma torus_coord_proj_sq_le_macroGradSq {d : ℕ} (hd : 2 ≤ d)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : AEStronglyMeasurable ζ volume) {C : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ C * qM d v)
    (k : Fin d) (α : Fin d → ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
        HasPhaseBoundedDerivs d (∑ i, α i + 2) H →
        Integrable (fun x : UnitAddTorus (Fin d) ↦
          (∫ w, w k * guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w * ζ w) ^ 2)
          volume ∧
        (∫ x : UnitAddTorus (Fin d),
          (∫ w, w k * guoMacroProj d (phasePartialDeriv (α + Pi.single k 1) 0 H x) w * ζ w) ^ 2)
          ≤ K * macroGradSq d (phasePartialDeriv α 0 H) := by
  let c_l : Fin (d + 2) → ℝ := fun l ↦ ∫ w, w k * guoBasis d l w * ζ w
  let K : ℝ := ((d : ℝ) + 2) * ∑ l : Fin (d + 2), (c_l l) ^ 2
  have hK_nn : 0 ≤ K := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine ⟨K, hK_nn, fun {H} hh_bdd ↦ ?_⟩
  let Hα := phasePartialDeriv α 0 H
  let Hk := phasePartialDeriv (α + Pi.single k 1) 0 H
  have hHα_ord : 1 + (∑ i, α i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤ ∑ i, α i + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    (hh_bdd.of_le hHα_ord).phasePartialDeriv_bdd α 0
  have hHk_ord :
      0 + (∑ i, (α + Pi.single k 1 : Fin d → ℕ) i + ∑ i, (0 : Fin d → ℕ) i) + 1 ≤
      ∑ i, α i + 2 := by
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    omega
  have hHk_bdd0 : HasPhaseBoundedDerivs d 0 Hk :=
    (hh_bdd.of_le hHk_ord).phasePartialDeriv_bdd (α + Pi.single k 1) 0
  have hint_l : ∀ l : Fin (d + 2),
      Integrable (fun w ↦ w k * guoBasis d l w * ζ w) volume := fun l ↦ by
    obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
    have hC_nn : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (ζ 0)).trans (hζ_bd 0)) (qM_pos 0)
    have hCl_nn : 0 ≤ Cl := nonneg_of_mul_nonneg_left
      ((abs_nonneg (guoBasis d l 0)).trans (hbl 0)) (qM_pos 0)
    have hbase : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * qM d w)) volume := by
      simpa only [Real.rpow_one] using (integrable_rpow_norm_qM d 1).const_mul (2 * Cl * C)
    have hm : AEStronglyMeasurable (fun w ↦ w k * guoBasis d l w * ζ w) volume :=
      (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).aestronglyMeasurable.mul
        (measurable_guoBasis d l).aestronglyMeasurable).mul hζ_m)
    refine hbase.mono' hm (.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hwk : |w k| ≤ 2 * (1 + ‖w‖ ^ 2) := by
      have h1 : |w k| ≤ ‖w‖ := PiLp.norm_apply_le w k
      nlinarith [sq_nonneg (‖w‖ - 1)]
    have hq2 : qM d w * qM d w ≤ 1 * qM d w :=
      mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le
    calc |w k| * |guoBasis d l w| * |ζ w|
        ≤ (2 * (1 + ‖w‖ ^ 2)) * (Cl * qM d w) * (C * qM d w) :=
          mul_le_mul (mul_le_mul hwk (hbl w) (abs_nonneg _) (by positivity))
            (hζ_bd w) (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg hCl_nn (qM_pos w).le))
      _ = (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * (qM d w * qM d w)) := by ring
      _ ≤ (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * (1 * qM d w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq2 (by positivity))
            (mul_nonneg (mul_nonneg (by positivity) hCl_nn) hC_nn)
      _ = (2 * Cl * C) * ((1 + ‖w‖ ^ 2) * qM d w) := by ring
  have hmc_cont : ∀ l : Fin (d + 2), Continuous (macroCoord d l Hk) := fun l ↦
    continuous_macroCoord_of_bdd hHk_bdd0 l
  have hmc_sq_int : ∀ l : Fin (d + 2),
      Integrable (fun x : UnitAddTorus (Fin d) ↦ (macroCoord d l Hk x) ^ 2) volume := fun l ↦
    ((hmc_cont l).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmc_eq_deriv : ∀ l : Fin (d + 2), ∀ x : UnitAddTorus (Fin d),
      macroCoord d l Hk x = torusOnlyDeriv k (macroCoord d l Hα) x := fun l x ↦ by
    obtain ⟨Cl, _, hbl⟩ := guoBasis_abs_le_qM d l
    exact macroPairing_add_single_eq_torusOnlyDeriv hh_bdd
      (measurable_guoBasis d l).aestronglyMeasurable hbl k x
  have hmc_le_grad : ∀ l : Fin (d + 2),
      (∫ x : UnitAddTorus (Fin d), (macroCoord d l Hk x) ^ 2) ≤ macroGradSq d Hα := by
    intro l
    have heq : (fun x : UnitAddTorus (Fin d) ↦ (macroCoord d l Hk x) ^ 2) =
        fun x ↦ (torusOnlyDeriv k (macroCoord d l Hα) x) ^ 2 := funext fun x ↦ by
      rw [hmc_eq_deriv l x]
    rw [heq, macroGradSq_eq_split hHα_bdd1]
    by_cases hl0 : l.1 = 0
    · obtain rfl : l = 0 := Fin.ext hl0
      have ha : (∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv k (macroCoord d 0 Hα) x) ^ 2) ≤
          ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin d ↦
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2)
          (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have hb_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
          ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ sq_nonneg _
      have hc_nn : 0 ≤ ∑ i : Fin d,
          ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    · by_cases hld : l.1 ≤ d
      · let s : Fin d := ⟨l.1 - 1, by omega⟩
        have hl' : l = ⟨s.1 + 1, by omega⟩ := Fin.ext (by dsimp [s]; omega)
        rw [hl']
        have hb1 : (∫ x : UnitAddTorus (Fin d),
              (torusOnlyDeriv k (macroCoord d ⟨s.1 + 1, by omega⟩ Hα) x) ^ 2) ≤
            ∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv k (macroB d Hα j) x) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin d ↦
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv k (macroB d Hα j) x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ s)
        have hb2 : (∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv k (macroB d Hα j) x) ^ 2) ≤
            ∑ i : Fin d, ∑ j : Fin d,
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦
              ∑ j : Fin d,
                ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (Finset.mem_univ k)
        have ha_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hc_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        linarith
      · have hl_lt : l.1 < d + 2 := l.isLt
        have hl_eq : l.1 = d + 1 := by omega
        have hl' : l = ⟨d + 1, by omega⟩ := Fin.ext hl_eq
        rw [hl']
        have hc : (∫ x : UnitAddTorus (Fin d),
              (torusOnlyDeriv k (macroCoord d ⟨d + 1, by omega⟩ Hα) x) ^ 2) ≤
            ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦
              ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroC d Hα) x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
        have ha_nn : 0 ≤ ∑ i : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroA d Hα) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
        have hb_nn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
            ∫ x : UnitAddTorus (Fin d), (torusOnlyDeriv i (macroB d Hα j) x) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            integral_nonneg fun _ ↦ sq_nonneg _
        linarith
  have hF_eq : (fun x : UnitAddTorus (Fin d) ↦
        ∫ w, w k * guoMacroProj d (Hk x) w * ζ w) =
      fun x ↦ ∑ l : Fin (d + 2), c_l l * macroCoord d l Hk x := by
    ext x
    have hpt : (fun w ↦ w k * guoMacroProj d (Hk x) w * ζ w) =
        fun w ↦ ∑ l : Fin (d + 2), macroCoord d l Hk x * (w k * guoBasis d l w * ζ w) := by
      ext w
      change w k * (∑ l : Fin (d + 2), macroCoord d l Hk x * guoBasis d l w) * ζ w = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpt, integral_finset_sum_macro Finset.univ fun l _ ↦ (hint_l l).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, mul_comm]
  have hF_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
      ∫ w, w k * guoMacroProj d (Hk x) w * ζ w) := by
    rw [hF_eq]
    exact continuous_finset_sum_hypo Finset.univ fun l _ ↦ continuous_const.mul (hmc_cont l)
  have hF_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (∫ w, w k * guoMacroProj d (Hk x) w * ζ w) ^ 2) volume :=
    (hF_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hF_sq_int, ?_⟩
  have hmaj_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ((d : ℝ) + 2) * ∑ l : Fin (d + 2), (c_l l) ^ 2 * (macroCoord d l Hk x) ^ 2) volume :=
    (integrable_finset_sum_macro Finset.univ fun l _ ↦
      (hmc_sq_int l).const_mul ((c_l l) ^ 2)).const_mul _
  have hmono := integral_mono hF_sq_int hmaj_int fun x ↦ by
    have hx_eq := congrFun hF_eq x
    dsimp only at hx_eq
    rw [hx_eq]
    have hcs := sq_sum_le_card_mul_sum_sq_hypo Finset.univ
      (fun l : Fin (d + 2) ↦ c_l l * macroCoord d l Hk x)
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat] at hcs
    refine hcs.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [integral_const_mul, integral_finset_sum_macro Finset.univ fun l _ ↦
    (hmc_sq_int l).const_mul ((c_l l) ^ 2)] at hmono
  refine hmono.trans ?_
  dsimp only [K]
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hmc_le_grad l) (sq_nonneg _)

lemma gamma_torus_pairing_le_H_N {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ i, α i ≤ N)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : Measurable ζ) {Cζ : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ Cζ * qM d v) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b N H →
          ∀ {u : UnitAddTorus (Fin d) → ℝ},
            Measurable u → Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x) ^ 2) volume →
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                (u q.1 * ζ q.2)) (volume.prod volume) ∧
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                (u q.1 * ζ q.2)| ≤
              K * max Mθ 0 * Real.sqrt (phaseNormSq d N H) *
                Real.sqrt (phaseNuNormSq d γ b N H) *
                Real.sqrt (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) := by
  have hζ_nu : guoNuMem d γ b ζ :=
    guoNuMem_of_le_qM hd hγ₀ hγ₁ hb hζ_m.aestronglyMeasurable hζ_bd
  obtain ⟨K₀, hK₀_nn, hK₀⟩ :=
    phasePartialDeriv_guoGammaWith_H_N_single hd hN hγ₀ hγ₁ hb α 0 (by simpa using hα)
  let K : ℝ := 2 * K₀ * Real.sqrt (guoNuNormSq d γ b ζ)
  refine ⟨K, mul_nonneg (mul_nonneg (by norm_num) hK₀_nn) (Real.sqrt_nonneg _),
    fun {θ} hθ_m {Mθ} hθ_bd {H} hh_sm hh_fin hh_nu {u} hu_m hu_l2 ↦ ?_⟩
  let C : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun x v ↦ u x * ζ v
  have hC_m : Measurable (Function.uncurry C) :=
    (hu_m.comp measurable_fst).mul (hζ_m.comp measurable_snd)
  have hC_nu : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) (volume.prod volume) := by
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) =
        fun q ↦ (u q.1) ^ 2 * (guoCollisionFreq d γ b q.2 * (ζ q.2) ^ 2) := by
      ext q; dsimp only [C]; ring
    rw [heq]
    exact hu_l2.mul_prod hζ_nu.2
  obtain ⟨hInt, hBd⟩ := hK₀ hθ_m hθ_bd hh_sm hh_fin hh_nu hh_sm hh_fin hh_nu hC_m hC_nu
  have hC_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) =
      (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) * guoNuNormSq d γ b ζ := by
    have heq : (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          guoCollisionFreq d γ b q.2 * (C q.1 q.2) ^ 2) =
        fun q ↦ (u q.1) ^ 2 * (guoCollisionFreq d γ b q.2 * (ζ q.2) ^ 2) := by
      ext q; dsimp only [C]; ring
    rw [heq, Measure.volume_eq_prod, integral_prod_mul (f := fun x ↦ (u x) ^ 2)
      (g := fun v ↦ guoCollisionFreq d γ b v * (ζ v) ^ 2), guoNuNormSq_def]
  refine ⟨hInt, hBd.trans_eq ?_⟩
  rw [hC_eq, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  dsimp only [K, C]
  ring

lemma gamma_torus_pairing_le_tame {d N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N) (hm : N + 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ i, α i ≤ m - 1)
    {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ_m : Measurable ζ) {Cζ : ℝ} (hζ_bd : ∀ v, |ζ v| ≤ Cζ * qM d v) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsPhaseSmooth d ((⊤ : ℕ∞) : WithTop ℕ∞) H →
          (∀ k : ℕ, phaseSobolevENorm k H < ⊤) →
          HasPhaseNuNorm d γ b (m - 1) H →
          ∀ {u : UnitAddTorus (Fin d) → ℝ},
            Measurable u → Integrable (fun x : UnitAddTorus (Fin d) ↦ (u x) ^ 2) volume →
            Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                (u q.1 * ζ q.2)) (volume.prod volume) ∧
            |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
              phasePartialDeriv α 0 (fun y w ↦ guoGammaWith d γ b θ (H y) (H y) w) q.1 q.2 *
                (u q.1 * ζ q.2)| ≤
              K * max Mθ 0 * Real.sqrt (phaseNormSq d (m - 1) H) *
                Real.sqrt (phaseNuNormSq d γ b (m - 1) H) *
                Real.sqrt (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) :=
  gamma_torus_pairing_le_H_N hd (by omega : d + 2 ≤ m - 1) hγ₀ hγ₁ hb α hα hζ_m hζ_bd

end MacroMicroRemainders

end MeasureTheory

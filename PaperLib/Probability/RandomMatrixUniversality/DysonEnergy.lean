/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.DysonCutoffs

/-!
# Adapted Martingale Maximal Inequalities and Second-Order Dyson Step Expansions

This file provides probabilistic and perturbative building blocks along the discrete Dyson
Ornstein--Uhlenbeck chain `dysonChain`:
1. Adapted exponential martingale maximal inequalities for diagonal Gaussian sums on
   `dysonChainMeasure` (`prob_exists_abs_adapted_diag_martingale_ge_le`) and Doob `L²` maximal
   inequality (`prob_exists_abs_adapted_martingale_ge_le`) with product-measure orthogonality
   (`integral_adapted_mul_centered_eq_zero`).
2. Second-order eigenvalue and `C^{2,1}` weight step expansions along `dysonStep`
   (`dysonStep_second_order_expansion`, `dysonStep_weight_expansion`).
-/

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal BigOperators Matrix ComplexConjugate Topology
open scoped Matrix.Norms.L2Operator

@[expose] public section

namespace ProbabilityTheory

/-! ### Section 1: Adapted exponential and `L²` martingale maximal inequalities -/

section AdaptedMartingaleMaximal

/-- Projecting `gaussianMatrixMeasure N` to the diagonal entries `g (p, p)` yields `N` i.i.d.
standard Gaussians. -/
theorem measurePreserving_gaussianMatrixMeasure_diag (N : ℕ) :
    MeasurePreserving
      (fun (g : Fin N × Fin N → ℝ) (p : Fin N) ↦ g (p, p))
      (gaussianMatrixMeasure N)
      (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) := by
  let proj : (Fin N × Fin N → ℝ) → (Fin N → ℝ) := fun g p ↦ g (p, p)
  have hmeas : Measurable proj := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p, p)
  refine ⟨hmeas, ?_⟩
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  let t : Fin N × Fin N → Set ℝ := fun q ↦ if q.1 = q.2 then s q.1 else Set.univ
  have hpre : proj ⁻¹' Set.univ.pi s = Set.univ.pi t := by
    ext g
    simp only [Set.mem_preimage, Set.mem_univ_pi, proj, t]
    constructor
    · intro hg ⟨a, b⟩
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte]; exact hg a
      · simp only [hab, ↓reduceIte]; trivial
    · intro hg p
      simpa only [↓reduceIte] using hg (p, p)
  rw [hpre, gaussianMatrixMeasure_def, Measure.pi_pi]
  let emb : Fin N ↪ Fin N × Fin N := ⟨fun p ↦ (p, p), fun a b hab ↦ (Prod.mk.inj hab).1⟩
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    change (gaussianReal 0 1) (if p = p then s p else univ) = _
    simp only [↓reduceIte]
  · intro ⟨a, b⟩ _ hnot
    have hab : a ≠ b := by
      intro h; subst h; apply hnot
      rw [Finset.mem_map]; exact ⟨a, Finset.mem_univ a, rfl⟩
    simp only [t, hab, ↓reduceIte, measure_univ]

/-- Moment generating function (`lintegral`) of a linear combination of the diagonal entries under
`gaussianMatrixMeasure N`. -/
theorem lintegral_gaussianMatrixMeasure_exp_diag_sum {N : ℕ} (c : Fin N → ℝ) (θ : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (θ * ∑ p : Fin N, c p * g (p, p)))
        ∂gaussianMatrixMeasure N =
      ENNReal.ofReal (Real.exp (θ ^ 2 / 2 * ∑ p : Fin N, (c p) ^ 2)) := by
  have hmp := measurePreserving_gaussianMatrixMeasure_diag N
  have hmeas_F : Measurable (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (θ * ∑ p : Fin N, c p * x p))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
        measurable_const.mul (measurable_pi_apply p))))
  have hcomp := hmp.lintegral_comp hmeas_F
  dsimp only at hcomp
  rw [hcomp]
  have hpref := lintegral_prefix_mul_exp_suffix (n := N) 0 (Nat.zero_le N) c θ
    (fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl)
  simp only [Nat.zero_le, Finset.filter_true, one_mul, lintegral_const, measure_univ] at hpref
  exact hpref

/-- Martingale exponential step identity on `dysonChainMeasure N K`: for any `< k₀ + m`-measurable
nonnegative `f` and adapted diagonal weights `c`, multiplying by the normalized exponential
martingale increment preserves the `lintegral`. -/
theorem lintegral_dysonChainMeasure_prefix_mul_exp_diag {N K k₀ m : ℕ} (hkm : k₀ + m < K)
    (f : (Fin K → Fin N × Fin N → ℝ) → ℝ≥0∞)
    (c : (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ) (θ : ℝ)
    (hf_meas : Measurable f)
    (hf_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ + m → g₁ r = g₂ r) → f g₁ = f g₂)
    (hc_meas : ∀ p : Fin N, Measurable fun g ↦ c g p)
    (hc_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ + m → g₁ r = g₂ r) → c g₁ = c g₂) :
    ∫⁻ g, f g * ENNReal.ofReal (Real.exp
        (θ * (∑ p : Fin N, c g p * g ⟨k₀ + m, hkm⟩ (p, p)) -
          θ ^ 2 / 2 * (∑ p : Fin N, (c g p) ^ 2))) ∂dysonChainMeasure N K =
      ∫⁻ g, f g ∂dysonChainMeasure N K := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  let idx : Fin (K' + 1) := ⟨k₀ + m, hkm⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ Fin N × Fin N → ℝ) idx
  have hmp : MeasurePreserving e.symm
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K'))
      (dysonChainMeasure N (K' + 1)) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) idx).symm
  let g0 : Fin N × Fin N → ℝ := fun _ ↦ 0
  have hindep_coord : ∀ (r : Fin (K' + 1)), r.val < k₀ + m →
      ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
        e.symm (x, y) r = e.symm (g0, y) r := fun r hr x y ↦ by
    have hne : r ≠ idx := fun h ↦ by
      have h' := congrArg Fin.val h; dsimp only [idx] at h'; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have h1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (x, y))) j
    have h2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (g0, y))) j
    exact h1.trans h2.symm
  have hidx_eq : ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
      e.symm (x, y) idx = x := fun x y ↦ congrArg Prod.fst (e.apply_symm_apply (x, y))
  have hf_indep : ∀ x y, f (e.symm (x, y)) = f (e.symm (g0, y)) := fun x y ↦
    hf_adapt _ _ fun r hr ↦ hindep_coord r hr x y
  have hc_indep : ∀ x y, c (e.symm (x, y)) = c (e.symm (g0, y)) := fun x y ↦
    hc_adapt _ _ fun r hr ↦ hindep_coord r hr x y
  have hmeas_lhs : Measurable (fun g : Fin (K' + 1) → Fin N × Fin N → ℝ ↦
      f g * ENNReal.ofReal (Real.exp
        (θ * (∑ p : Fin N, c g p * g idx (p, p)) -
          θ ^ 2 / 2 * (∑ p : Fin N, (c g p) ^ 2)))) :=
    hf_meas.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
        (hc_meas p).mul ((measurable_pi_apply (p, p)).comp (measurable_pi_apply idx)))).sub
        (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ (hc_meas p).pow_const 2)))))
  rw [← hmp.lintegral_comp hmeas_lhs, ← hmp.lintegral_comp hf_meas]
  have hprod1 := lintegral_prod_symm
    (f := fun a : (Fin N × Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦
      f (e.symm a) * ENNReal.ofReal (Real.exp
        (θ * (∑ p : Fin N, c (e.symm a) p * e.symm a idx (p, p)) -
          θ ^ 2 / 2 * (∑ p : Fin N, (c (e.symm a) p) ^ 2))))
    (μ := gaussianMatrixMeasure N) (ν := dysonChainMeasure N K')
    (hmeas_lhs.comp e.symm.measurable).aemeasurable
  have hprod2 := lintegral_prod_symm
    (f := fun a : (Fin N × Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦ f (e.symm a))
    (μ := gaussianMatrixMeasure N) (ν := dysonChainMeasure N K')
    (hf_meas.comp e.symm.measurable).aemeasurable
  rw [hprod1, hprod2]
  refine lintegral_congr fun y ↦ ?_
  set c_y : Fin N → ℝ := c (e.symm (g0, y))
  set f_y : ℝ≥0∞ := f (e.symm (g0, y))
  have hinner : ∀ x : Fin N × Fin N → ℝ,
      f (e.symm (x, y)) * ENNReal.ofReal (Real.exp
        (θ * (∑ p : Fin N, c (e.symm (x, y)) p * e.symm (x, y) idx (p, p)) -
          θ ^ 2 / 2 * (∑ p : Fin N, (c (e.symm (x, y)) p) ^ 2))) =
      (f_y * ENNReal.ofReal (Real.exp (-(θ ^ 2 / 2 * ∑ p : Fin N, (c_y p) ^ 2)))) *
        ENNReal.ofReal (Real.exp (θ * ∑ p : Fin N, c_y p * x (p, p))) := fun x ↦ by
    rw [hf_indep x y, hc_indep x y, hidx_eq x y]
    rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ring
  simp_rw [hinner, hf_indep _ y]
  have hmeas_exp : Measurable (fun x : Fin N × Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (θ * ∑ p : Fin N, c_y p * x (p, p)))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
        measurable_const.mul (measurable_pi_apply (p, p)))))
  rw [lintegral_const_mul
      (f := fun x : Fin N × Fin N → ℝ ↦
        ENNReal.ofReal (Real.exp (θ * ∑ p : Fin N, c_y p * x (p, p)))) _ hmeas_exp,
    lintegral_gaussianMatrixMeasure_exp_diag_sum c_y θ,
    lintegral_const, measure_univ, mul_one, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one, mul_one]

/-- One-sided exponential maximal inequality for an adapted diagonal Gaussian martingale on
`dysonChainMeasure N K`: if the quadratic variation `Q n` stays `≤ V`, then
`P(∃ n ≤ L, lam ≤ M n ∧ Q n ≤ V) ≤ exp (-lam^2 / (2 V))`. -/
theorem prob_exists_adapted_diag_martingale_ge_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (c : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ)
    {V lam : ℝ} (hV : 0 < V) (hlam : 0 ≤ lam)
    (hc_meas : ∀ (m : Fin L) (p : Fin N), Measurable fun g ↦ c m g p)
    (hc_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → c m g₁ = c m g₂) :
    let M : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
        ∑ p : Fin N, c m g p * g ⟨k₀ + m.val, by omega⟩ (p, p)
    let Q : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n), ∑ p : Fin N, (c m g p) ^ 2
    (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ M n g ∧ Q n g ≤ V} ≤
      Real.exp (-(lam ^ 2) / (2 * V)) := by
  intro M Q
  by_cases hlam0 : lam = 0
  · subst hlam0
    simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
  set θ : ℝ := lam / V
  have hθ_pos : 0 < θ := div_pos hlam_pos hV
  let Z : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ≥0∞ := fun n g ↦
    ENNReal.ofReal (Real.exp (θ * M n g - θ ^ 2 / 2 * Q n g))
  have hM_meas : ∀ n : ℕ, Measurable (M n) := fun n ↦
    Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun p _ ↦
      (hc_meas m p).mul ((measurable_pi_apply (p, p)).comp
        (measurable_pi_apply (⟨k₀ + m.val, by omega⟩ : Fin K)))
  have hQ_meas : ∀ n : ℕ, Measurable (Q n) := fun n ↦
    Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun p _ ↦
      (hc_meas m p).pow_const 2
  have hM_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → M n g₁ = M n g₂ := fun n g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m.val < n := (Finset.mem_filter.mp hm).2
    have hcm : c m g₁ = c m g₂ := hc_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)
    have hgm : g₁ ⟨k₀ + m.val, by omega⟩ = g₂ ⟨k₀ + m.val, by omega⟩ :=
      h12 ⟨k₀ + m.val, by omega⟩ (by change k₀ + m.val < k₀ + n; omega)
    rw [hcm, hgm]
  have hQ_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → Q n g₁ = Q n g₂ := fun n g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m.val < n := (Finset.mem_filter.mp hm).2
    rw [hc_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)]
  have hZ_meas : ∀ n : ℕ, Measurable (Z n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hM_meas n)).sub (measurable_const.mul (hQ_meas n))))
  have hZ_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → Z n g₁ = Z n g₂ := fun n g₁ g₂ h12 ↦ by
    dsimp only [Z]; rw [hM_adapt n g₁ g₂ h12, hQ_adapt n g₁ g₂ h12]
  have hZ_step : ∀ (n : ℕ) (hn : n < L) (f : (Fin K → Fin N × Fin N → ℝ) → ℝ≥0∞),
      Measurable f →
      (∀ g₁ g₂, (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → f g₁ = f g₂) →
      ∫⁻ g, f g * Z (n + 1) g ∂dysonChainMeasure N K =
        ∫⁻ g, f g * Z n g ∂dysonChainMeasure N K := by
    intro n hn f hf_m hf_a
    have hfilt : Finset.univ.filter (fun m : Fin L ↦ m.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter (fun m : Fin L ↦ m.val < n)) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnotmem : (⟨n, hn⟩ : Fin L) ∉ Finset.univ.filter (fun m : Fin L ↦ m.val < n) := by
      simp
    have hZ_mul : ∀ g, Z (n + 1) g = Z n g * ENNReal.ofReal (Real.exp
        (θ * (∑ p : Fin N, c ⟨n, hn⟩ g p * g ⟨k₀ + n, by omega⟩ (p, p)) -
          θ ^ 2 / 2 * (∑ p : Fin N, (c ⟨n, hn⟩ g p) ^ 2))) := fun g ↦ by
      dsimp only [Z, M, Q]
      rw [hfilt, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have heq_fun : (fun g ↦ f g * Z (n + 1) g) = fun g ↦ (f g * Z n g) *
        ENNReal.ofReal (Real.exp
          (θ * (∑ p : Fin N, c ⟨n, hn⟩ g p * g ⟨k₀ + n, by omega⟩ (p, p)) -
            θ ^ 2 / 2 * (∑ p : Fin N, (c ⟨n, hn⟩ g p) ^ 2))) := by
      ext g; rw [hZ_mul g, mul_assoc]
    rw [heq_fun]
    exact lintegral_dysonChainMeasure_prefix_mul_exp_diag (k₀ := k₀) (m := n) (by omega)
      (fun g ↦ f g * Z n g) (c ⟨n, hn⟩) θ (hf_m.mul (hZ_meas n))
      (fun g₁ g₂ h12 ↦ by rw [hf_a g₁ g₂ h12, hZ_adapt n g₁ g₂ h12])
      (hc_meas ⟨n, hn⟩) (hc_adapt ⟨n, hn⟩)
  have hZ_mart : ∀ (n k : ℕ), n + k ≤ L → ∀ (f : (Fin K → Fin N × Fin N → ℝ) → ℝ≥0∞),
      Measurable f →
      (∀ g₁ g₂, (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → f g₁ = f g₂) →
      ∫⁻ g, f g * Z (n + k) g ∂dysonChainMeasure N K =
        ∫⁻ g, f g * Z n g ∂dysonChainMeasure N K := by
    intro n k
    induction k with
    | zero => intro _ f _ _; simp
    | succ k ih =>
      intro hnk f hf_m hf_a
      have h1 := hZ_step (n + k) (by omega) f hf_m
        (fun g₁ g₂ h12 ↦ hf_a g₁ g₂ fun r hr ↦ h12 r (by omega))
      rw [show n + (k + 1) = (n + k) + 1 by omega, h1]
      exact ih (by omega) f hf_m hf_a
  have hZL_eq : ∫⁻ g, Z L g ∂dysonChainMeasure N K = 1 := by
    have h1 := hZ_mart 0 L (by omega) (fun _ ↦ 1) measurable_const (fun _ _ _ ↦ rfl)
    simp only [zero_add, one_mul] at h1
    have hZ0 : ∀ g, Z 0 g = 1 := fun g ↦ by simp [Z, M, Q]
    simp_rw [hZ0] at h1
    simpa [lintegral_const, measure_univ] using h1
  let E : ℕ → Set (Fin K → Fin N × Fin N → ℝ) := fun n ↦
    {g | lam ≤ M n g ∧ Q n g ≤ V ∧ ∀ r < n, ¬ (lam ≤ M r g ∧ Q r g ≤ V)}
  have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦ by
    have heq : E n = {g | lam ≤ M n g} ∩ {g | Q n g ≤ V} ∩
        ⋂ r : Fin n, ({g | lam ≤ M r.val g} ∩ {g | Q r.val g ≤ V})ᶜ := by
      ext g; simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun r ↦ h3 r.val r.isLt⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun r hr ↦ h3 ⟨r, hr⟩⟩⟩
    rw [heq]
    exact ((measurableSet_le measurable_const (hM_meas n)).inter
      (measurableSet_le (hQ_meas n) measurable_const)).inter
      (MeasurableSet.iInter fun r ↦
        ((measurableSet_le measurable_const (hM_meas r.val)).inter
          (measurableSet_le (hQ_meas r.val) measurable_const)).compl)
  have hE_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → (g₁ ∈ E n ↔ g₂ ∈ E n) := fun n g₁ g₂ h12 ↦ by
    have hMn := hM_adapt n g₁ g₂ h12
    have hQn := hQ_adapt n g₁ g₂ h12
    have hMr : ∀ r < n, M r g₁ = M r g₂ := fun r hr ↦
      hM_adapt r g₁ g₂ fun u hu ↦ h12 u (by omega)
    have hQr : ∀ r < n, Q r g₁ = Q r g₂ := fun r hr ↦
      hQ_adapt r g₁ g₂ fun u hu ↦ h12 u (by omega)
    simp only [E, Set.mem_ofPred_eq, hMn, hQn]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun r hr ↦ ?_⟩
    · rw [← hMr r hr, ← hQr r hr]; exact h3 r hr
    · rw [hMr r hr, hQr r hr]; exact h3 r hr
  have hE_disj : Pairwise fun n₁ n₂ : Fin (L + 1) ↦ Disjoint (E n₁.val) (E n₂.val) := by
    intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro g hg1 hg2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hg2.2.2 n₁.val hlt ⟨hg1.1, hg1.2.1⟩
    · exact hg1.2.2 n₂.val hgt ⟨hg2.1, hg2.2.1⟩
  have hUnion : {g | ∃ n ≤ L, lam ≤ M n g ∧ Q n g ≤ V} =
      ⋃ n : Fin (L + 1), E n.val := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hnL, h1, h2⟩
      have hex : ∃ m : ℕ, lam ≤ M m g ∧ Q m g ≤ V := ⟨n, h1, h2⟩
      let m₀ := Nat.find hex
      have hm₀_spec := Nat.find_spec hex
      have hm₀_le : m₀ ≤ n := Nat.find_min' hex ⟨h1, h2⟩
      refine ⟨⟨m₀, by omega⟩, hm₀_spec.1, hm₀_spec.2, fun r hr ↦ Nat.find_min hex hr⟩
    · rintro ⟨n, h1, h2, _⟩
      exact ⟨n.val, Nat.lt_succ_iff.mp n.isLt, h1, h2⟩
  set c_exp : ℝ≥0∞ := ENNReal.ofReal (Real.exp (lam ^ 2 / (2 * V)))
  have hc_pos : c_exp ≠ 0 := by
    dsimp only [c_exp]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hEach : ∀ n : Fin (L + 1),
      c_exp * dysonChainMeasure N K (E n.val) ≤
        ∫⁻ g in E n.val, Z L g ∂dysonChainMeasure N K := by
    intro n
    have hlow : ∀ g ∈ E n.val, c_exp ≤ Z n.val g := fun g hg ↦ by
      dsimp only [c_exp, Z]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have h1 : θ * lam ≤ θ * M n.val g := mul_le_mul_of_nonneg_left hg.1 hθ_pos.le
      have h2 : θ ^ 2 / 2 * Q n.val g ≤ θ ^ 2 / 2 * V :=
        mul_le_mul_of_nonneg_left hg.2.1 (by positivity)
      have h3 : θ * lam - θ ^ 2 / 2 * V = lam ^ 2 / (2 * V) := by
        dsimp only [θ]; field_simp [hV.ne']; ring
      linarith only [h1, h2, h3]
    have hstep1 : c_exp * dysonChainMeasure N K (E n.val) ≤
        ∫⁻ g in E n.val, Z n.val g ∂dysonChainMeasure N K := by
      calc c_exp * dysonChainMeasure N K (E n.val)
          = ∫⁻ _g in E n.val, c_exp ∂dysonChainMeasure N K := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ g in E n.val, Z n.val g ∂dysonChainMeasure N K :=
            setLIntegral_mono' (hE_meas n.val) hlow
    have hstep2 : ∫⁻ g in E n.val, Z n.val g ∂dysonChainMeasure N K =
        ∫⁻ g in E n.val, Z L g ∂dysonChainMeasure N K := by
      have hind : ∀ k, ∫⁻ g in E n.val, Z k g ∂dysonChainMeasure N K =
          ∫⁻ g, (E n.val).indicator (fun _ ↦ (1 : ℝ≥0∞)) g * Z k g ∂dysonChainMeasure N K := by
        intro k
        rw [← lintegral_indicator (hE_meas n.val)]
        refine lintegral_congr fun g ↦ ?_
        by_cases hg : g ∈ E n.val
        · simp [Set.indicator_of_mem hg]
        · simp [Set.indicator_of_notMem hg]
      rw [hind n.val, hind L]
      have hmart := hZ_mart n.val (L - n.val) (by omega)
        ((E n.val).indicator fun _ ↦ (1 : ℝ≥0∞))
        (measurable_const.indicator (hE_meas n.val))
        (fun g₁ g₂ h12 ↦ by
          have hiff := hE_adapt n.val g₁ g₂ h12
          by_cases hg : g₁ ∈ E n.val
          · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hiff.mp hg)]
          · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hiff.mpr hg)])
      rw [show n.val + (L - n.val) = L by omega] at hmart
      exact hmart.symm
    exact hstep1.trans_eq hstep2
  have htot : c_exp * dysonChainMeasure N K (⋃ n : Fin (L + 1), E n.val) ≤ 1 := by
    rw [measure_iUnion hE_disj (fun n ↦ hE_meas n.val), tsum_fintype, Finset.mul_sum]
    calc ∑ n : Fin (L + 1), c_exp * dysonChainMeasure N K (E n.val)
        ≤ ∑ n : Fin (L + 1), ∫⁻ g in E n.val, Z L g ∂dysonChainMeasure N K :=
          Finset.sum_le_sum fun n _ ↦ hEach n
      _ = ∫⁻ g in ⋃ n : Fin (L + 1), E n.val, Z L g ∂dysonChainMeasure N K :=
          ((lintegral_iUnion (s := fun n : Fin (L + 1) ↦ E n.val)
            (fun n ↦ hE_meas n.val) hE_disj (Z L)).trans (tsum_fintype _)).symm
      _ ≤ ∫⁻ g, Z L g ∂dysonChainMeasure N K := setLIntegral_le_lintegral _ _
      _ = 1 := hZL_eq
  rw [hUnion, Measure.real]
  have hmeas_le : dysonChainMeasure N K (⋃ n : Fin (L + 1), E n.val) ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2) / (2 * V))) := by
    have hmul : c_exp * dysonChainMeasure N K (⋃ n : Fin (L + 1), E n.val) ≤
        c_exp * ENNReal.ofReal (Real.exp (-(lam ^ 2) / (2 * V))) := by
      refine htot.trans_eq ?_
      dsimp only [c_exp]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have h0 : lam ^ 2 / (2 * V) + -(lam ^ 2) / (2 * V) = 0 := by ring
      rw [h0, Real.exp_zero, ENNReal.ofReal_one]
    exact (ENNReal.mul_le_mul_iff_right hc_pos ENNReal.ofReal_ne_top).mp hmul
  calc (dysonChainMeasure N K (⋃ n : Fin (L + 1), E n.val)).toReal
      ≤ (ENNReal.ofReal (Real.exp (-(lam ^ 2) / (2 * V)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    _ = Real.exp (-(lam ^ 2) / (2 * V)) := ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- Two-sided exponential maximal inequality for an adapted diagonal Gaussian martingale on
`dysonChainMeasure N K`. -/
theorem prob_exists_abs_adapted_diag_martingale_ge_le {N K k₀ L : ℕ} (hkL : k₀ + L ≤ K)
    (c : Fin L → (Fin K → Fin N × Fin N → ℝ) → Fin N → ℝ)
    {V lam : ℝ} (hV : 0 < V) (hlam : 0 ≤ lam)
    (hc_meas : ∀ (m : Fin L) (p : Fin N), Measurable fun g ↦ c m g p)
    (hc_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → c m g₁ = c m g₂) :
    let M : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
        ∑ p : Fin N, c m g p * g ⟨k₀ + m.val, by omega⟩ (p, p)
    let Q : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n), ∑ p : Fin N, (c m g p) ^ 2
    (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |M n g| ∧ Q n g ≤ V} ≤
      2 * Real.exp (-(lam ^ 2) / (2 * V)) := by
  intro M Q
  let Mneg : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
      ∑ p : Fin N, (-c m g p) * g ⟨k₀ + m.val, by omega⟩ (p, p)
  have hMneg : ∀ n g, Mneg n g = -M n g := fun n g ↦ by
    dsimp only [Mneg, M]
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  have hQneg : ∀ n g, (∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
      ∑ p : Fin N, (-c m g p) ^ 2) = Q n g := fun n g ↦ by
    dsimp only [Q]; simp_rw [neg_sq]
  have hsub : {g | ∃ n ≤ L, lam ≤ |M n g| ∧ Q n g ≤ V} ⊆
      {g | ∃ n ≤ L, lam ≤ M n g ∧ Q n g ≤ V} ∪
      {g | ∃ n ≤ L, lam ≤ Mneg n g ∧
        (∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n),
          ∑ p : Fin N, (-c m g p) ^ 2) ≤ V} := by
    intro g ⟨n, hn, habs, hq⟩
    rcases le_abs.mp habs with h1 | h2
    · exact Or.inl ⟨n, hn, h1, hq⟩
    · refine Or.inr ⟨n, hn, ?_, ?_⟩
      · rw [hMneg]; exact h2
      · rw [hQneg]; exact hq
  have hpos := prob_exists_adapted_diag_martingale_ge_le hkL c hV hlam hc_meas hc_adapt
  have hneg := prob_exists_adapted_diag_martingale_ge_le hkL (fun m g p ↦ -c m g p) hV hlam
    (fun m p ↦ (hc_meas m p).neg)
    (fun m g₁ g₂ h12 ↦ by ext p; simp [hc_adapt m g₁ g₂ h12])
  calc (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |M n g| ∧ Q n g ≤ V}
      ≤ (dysonChainMeasure N K).real ({g | ∃ n ≤ L, lam ≤ M n g ∧ Q n g ≤ V} ∪ _) :=
        measureReal_mono hsub
    _ ≤ (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ M n g ∧ Q n g ≤ V} +
        (dysonChainMeasure N K).real _ := measureReal_union_le _ _
    _ ≤ Real.exp (-(lam ^ 2) / (2 * V)) + Real.exp (-(lam ^ 2) / (2 * V)) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(lam ^ 2) / (2 * V)) := by ring

/-- Centered diagonal square `g (p, p)^2 - 1` belongs to `L²(gaussianMatrixMeasure N)`, has mean
zero, and second moment `2`. -/
theorem memLp_and_moments_diag_sq_sub_one (N : ℕ) (p : Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g (p, p) ^ 2 - 1) 2 (gaussianMatrixMeasure N) ∧
    (∫ g : Fin N × Fin N → ℝ, (g (p, p) ^ 2 - 1) ∂gaussianMatrixMeasure N = 0) ∧
    (∫ g : Fin N × Fin N → ℝ, (g (p, p) ^ 2 - 1) ^ 2 ∂gaussianMatrixMeasure N = 2) := by
  have h4 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g (p, p) ^ 4) (gaussianMatrixMeasure N) :=
    (memLp_eval_gaussianMatrixMeasure N (p, p) 4).integrable_norm_rpow (by norm_num) (by simp)
      |>.congr (ae_of_all _ fun g ↦ by
        dsimp only; rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast,
          Even.pow_abs (by decide : Even 4)])
  have h2 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g (p, p) ^ 2) (gaussianMatrixMeasure N) :=
    (memLp_eval_gaussianMatrixMeasure N (p, p) 2).integrable_sq
  have hsq_eq : (fun g : Fin N × Fin N → ℝ ↦ (g (p, p) ^ 2 - 1) ^ 2) =
      fun g ↦ g (p, p) ^ 4 - 2 * g (p, p) ^ 2 + 1 := by ext g; ring
  have hsq_int : Integrable (fun g : Fin N × Fin N → ℝ ↦ (g (p, p) ^ 2 - 1) ^ 2)
      (gaussianMatrixMeasure N) := by
    rw [hsq_eq]; exact (h4.sub (h2.const_mul 2)).add (integrable_const 1)
  refine ⟨?_, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq
      ((((measurable_pi_apply (p, p)).pow_const 2).sub measurable_const).aestronglyMeasurable)).mpr
      hsq_int
  · rw [integral_sub h2 (integrable_const 1), integral_eval_sq_gaussianMatrixMeasure,
      integral_const, probReal_univ, one_smul, sub_self]
  · have h42 : Integrable (fun g : Fin N × Fin N → ℝ ↦ g (p, p) ^ 4 - 2 * g (p, p) ^ 2)
        (gaussianMatrixMeasure N) := h4.sub (h2.const_mul 2)
    rw [hsq_eq,
      integral_add (f := fun g : Fin N × Fin N → ℝ ↦ g (p, p) ^ 4 - 2 * g (p, p) ^ 2)
        (g := fun _ ↦ (1 : ℝ)) h42 (integrable_const 1),
      integral_sub h4 (h2.const_mul 2), integral_const_mul,
      integral_eval_pow_four_gaussianMatrixMeasure, integral_eval_sq_gaussianMatrixMeasure,
      integral_const, probReal_univ, one_smul]
    norm_num

/-- Orthogonality of a `< idx`-adapted function against a centered fresh coordinate draw
`c g * ψ (g idx)` under `dysonChainMeasure N K`. -/
theorem integral_adapted_mul_centered_eq_zero {N K : ℕ} (idx : Fin K)
    {F c : (Fin K → Fin N × Fin N → ℝ) → ℝ}
    (hF_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < idx.val → g₁ r = g₂ r) → F g₁ = F g₂)
    (hc_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < idx.val → g₁ r = g₂ r) → c g₁ = c g₂)
    {ψ : (Fin N × Fin N → ℝ) → ℝ}
    (hψ_zero : ∫ x, ψ x ∂gaussianMatrixMeasure N = 0) :
    ∫ g, F g * (c g * ψ (g idx)) ∂dysonChainMeasure N K = 0 := by
  obtain ⟨K', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos idx).ne'
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K' + 1) ↦ Fin N × Fin N → ℝ) idx
  have hmp : MeasurePreserving e.symm
      ((gaussianMatrixMeasure N).prod (dysonChainMeasure N K'))
      (dysonChainMeasure N (K' + 1)) :=
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (K' + 1) ↦ gaussianMatrixMeasure N) idx).symm
  let g0 : Fin N × Fin N → ℝ := fun _ ↦ 0
  have hindep_coord : ∀ (r : Fin (K' + 1)), r.val < idx.val →
      ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
        e.symm (x, y) r = e.symm (g0, y) r := fun r hr x y ↦ by
    have hne : r ≠ idx := fun h ↦ by
      have h' := congrArg Fin.val h; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    have h1 := congrFun (congrArg Prod.snd (e.apply_symm_apply (x, y))) j
    have h2 := congrFun (congrArg Prod.snd (e.apply_symm_apply (g0, y))) j
    exact h1.trans h2.symm
  have hidx_eq : ∀ (x : Fin N × Fin N → ℝ) (y : Fin K' → Fin N × Fin N → ℝ),
      e.symm (x, y) idx = x := fun x y ↦ congrArg Prod.fst (e.apply_symm_apply (x, y))
  rw [← hmp.integral_comp' (g := fun g ↦ F g * (c g * ψ (g idx)))]
  have hfun : (fun p : (Fin N × Fin N → ℝ) × (Fin K' → Fin N × Fin N → ℝ) ↦
        F (e.symm p) * (c (e.symm p) * ψ (e.symm p idx))) =
      fun p ↦ ψ p.1 * (F (e.symm (g0, p.2)) * c (e.symm (g0, p.2))) := by
    ext ⟨x, y⟩
    rw [hF_adapt _ _ fun r hr ↦ hindep_coord r hr x y,
      hc_adapt _ _ fun r hr ↦ hindep_coord r hr x y, hidx_eq x y]
    ring
  rw [hfun, integral_prod_mul (f := ψ)
    (g := fun y ↦ F (e.symm (g0, y)) * c (e.symm (g0, y))), hψ_zero, zero_mul]

/-- `L²` orthogonality expansion for a sum of adapted martingale increments. -/
private lemma adapted_martingale_sq_sum_eq {N K k₀ L : ℕ}
    (X : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ)
    (hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N K))
    (hX_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val + 1 → g₁ r = g₂ r) → X m g₁ = X m g₂)
    (hX_orth : ∀ (m : Fin L) (F : (Fin K → Fin N × Fin N → ℝ) → ℝ),
      MemLp F 2 (dysonChainMeasure N K) →
      (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → F g₁ = F g₂) →
      ∫ g, F g * X m g ∂dysonChainMeasure N K = 0) :
    ∫ g, (∑ m : Fin L, X m g) ^ 2 ∂dysonChainMeasure N K =
      ∑ m : Fin L, ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K := by
  have hexp : (fun g ↦ (∑ m : Fin L, X m g) ^ 2) =
      fun g ↦ ∑ m₁ : Fin L, ∑ m₂ : Fin L, X m₁ g * X m₂ g := by
    ext g; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m₁ _ ↦ Finset.mul_sum _ _ _
  rw [hexp, integral_finsetSum (f := fun m₁ g ↦ ∑ m₂ : Fin L, X m₁ g * X m₂ g) _ fun m₁ _ ↦
    integrable_finsetSum _ fun m₂ _ ↦ (hX_lp m₁).integrable_mul (hX_lp m₂)]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [integral_finsetSum (f := fun m₂ g ↦ X m₁ g * X m₂ g) _ fun m₂ _ ↦
    (hX_lp m₁).integrable_mul (hX_lp m₂),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁)]
  have hrest : ∑ m₂ ∈ Finset.univ.erase m₁,
      ∫ g, X m₁ g * X m₂ g ∂dysonChainMeasure N K = 0 := by
    refine Finset.sum_eq_zero fun m₂ hm₂ ↦ ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm₂) with hlt | hgt
    · have heq : (fun g ↦ X m₁ g * X m₂ g) = fun g ↦ X m₂ g * X m₁ g := by ext g; ring
      rw [heq]
      exact hX_orth m₁ (X m₂) (hX_lp m₂) fun g₁ g₂ h12 ↦
        hX_adapt m₂ g₁ g₂ fun r hr ↦ h12 r (by omega)
    · exact hX_orth m₂ (X m₁) (hX_lp m₁) fun g₁ g₂ h12 ↦
        hX_adapt m₁ g₁ g₂ fun r hr ↦ h12 r (by omega)
  rw [hrest, add_zero]; simp_rw [sq]

/-- Optional-stopping `L²` inequality on a `< k₀ + n`-adapted event `E`. -/
private lemma adapted_martingale_stopping_sq_le {N K k₀ L : ℕ}
    (X : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N K))
    (hX_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val + 1 → g₁ r = g₂ r) → X m g₁ = X m g₂)
    (hX_orth : ∀ (m : Fin L) (F : (Fin K → Fin N × Fin N → ℝ) → ℝ),
      MemLp F 2 (dysonChainMeasure N K) →
      (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → F g₁ = F g₂) →
      ∫ g, F g * X m g ∂dysonChainMeasure N K = 0)
    (n : Fin (L + 1)) {E : Set (Fin K → Fin N × Fin N → ℝ)}
    (hE_meas : MeasurableSet E)
    (hE_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ + n.val → g₁ r = g₂ r) → (g₁ ∈ E ↔ g₂ ∈ E))
    (hE_ge : ∀ g ∈ E, lam ≤ |∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n.val), X m g|) :
    lam ^ 2 * (dysonChainMeasure N K).real E ≤
      ∫ g in E, (∑ m : Fin L, X m g) ^ 2 ∂dysonChainMeasure N K := by
  let Sn : (Fin K → Fin N × Fin N → ℝ) → ℝ := fun g ↦
    ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n.val), X m g
  let SL : (Fin K → Fin N × Fin N → ℝ) → ℝ := fun g ↦ ∑ m : Fin L, X m g
  have hSn_lp : MemLp Sn 2 (dysonChainMeasure N K) := memLp_finsetSum _ fun m _ ↦ hX_lp m
  have hSL_lp : MemLp SL 2 (dysonChainMeasure N K) := memLp_finsetSum _ fun m _ ↦ hX_lp m
  have hSn_adapt : ∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
      (∀ r : Fin K, r.val < k₀ + n.val → g₁ r = g₂ r) → Sn g₁ = Sn g₂ := fun g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m.val < n.val := (Finset.mem_filter.mp hm).2
    exact hX_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)
  have hdiff_eq : ∀ g, SL g - Sn g =
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ n.val ≤ m.val), X m g := fun g ↦ by
    dsimp only [SL, Sn]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin L ↦ m.val < n.val)]
    have hnot : Finset.univ.filter (fun m : Fin L ↦ ¬ m.val < n.val) =
        Finset.univ.filter (fun m : Fin L ↦ n.val ≤ m.val) := by
      ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [hnot]; ring
  have hcross_zero : ∫ g in E, Sn g * (SL g - Sn g) ∂dysonChainMeasure N K = 0 := by
    simp_rw [hdiff_eq, Finset.mul_sum]
    rw [integral_finsetSum (f := fun m g ↦ Sn g * X m g) _ fun m _ ↦
      (hSn_lp.integrable_mul (hX_lp m)).integrableOn]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hnm : n.val ≤ m.val := (Finset.mem_filter.mp hm).2
    rw [← integral_indicator hE_meas]
    have heq_ind : E.indicator (fun g ↦ Sn g * X m g) =
        fun g ↦ E.indicator Sn g * X m g := by
      ext g
      by_cases hg : g ∈ E
      · simp [Set.indicator_of_mem hg]
      · simp [Set.indicator_of_notMem hg]
    rw [heq_ind]
    refine hX_orth m (E.indicator Sn)
      (hSn_lp.indicator hE_meas.nullMeasurableSet) fun g₁ g₂ h12 ↦ ?_
    have hiff := hE_adapt g₁ g₂ fun r hr ↦ h12 r (by omega)
    have hSn := hSn_adapt g₁ g₂ fun r hr ↦ h12 r (by omega)
    by_cases hg : g₁ ∈ E
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (hiff.mp hg), hSn]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt hiff.mpr hg)]
  have hlow : lam ^ 2 * (dysonChainMeasure N K).real E ≤
      ∫ g in E, (Sn g) ^ 2 ∂dysonChainMeasure N K := by
    calc lam ^ 2 * (dysonChainMeasure N K).real E
        = ∫ _g in E, lam ^ 2 ∂dysonChainMeasure N K := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ g in E, (Sn g) ^ 2 ∂dysonChainMeasure N K :=
          setIntegral_mono_on (integrableOn_const (by simp))
            hSn_lp.integrable_sq.integrableOn hE_meas fun g hg ↦ by
              rw [← sq_abs (Sn g)]
              exact pow_le_pow_left₀ hlam.le (hE_ge g hg) 2
  have hpyth : ∫ g in E, (Sn g) ^ 2 ∂dysonChainMeasure N K ≤
      ∫ g in E, (SL g) ^ 2 ∂dysonChainMeasure N K := by
    have hexp : ∀ g, (SL g) ^ 2 =
        (Sn g) ^ 2 + 2 * (Sn g * (SL g - Sn g)) + (SL g - Sn g) ^ 2 := fun g ↦ by ring
    have h1 : IntegrableOn (fun g ↦ (Sn g) ^ 2) E (dysonChainMeasure N K) :=
      hSn_lp.integrable_sq.integrableOn
    have h2 : IntegrableOn (fun g ↦ 2 * (Sn g * (SL g - Sn g))) E (dysonChainMeasure N K) :=
      ((hSn_lp.integrable_mul (hSL_lp.sub hSn_lp)).const_mul 2).integrableOn
    have h3 : IntegrableOn (fun g ↦ (SL g - Sn g) ^ 2) E (dysonChainMeasure N K) :=
      (hSL_lp.sub hSn_lp).integrable_sq.integrableOn
    have h12 : IntegrableOn (fun g ↦ (Sn g) ^ 2 + 2 * (Sn g * (SL g - Sn g))) E
        (dysonChainMeasure N K) := h1.add h2
    simp_rw [hexp]
    rw [integral_add (f := fun g ↦ (Sn g) ^ 2 + 2 * (Sn g * (SL g - Sn g)))
        (g := fun g ↦ (SL g - Sn g) ^ 2) h12 h3,
      integral_add (f := fun g ↦ (Sn g) ^ 2)
        (g := fun g ↦ 2 * (Sn g * (SL g - Sn g))) h1 h2,
      integral_const_mul, hcross_zero, mul_zero, add_zero]
    have hnn : 0 ≤ ∫ g in E, (SL g - Sn g) ^ 2 ∂dysonChainMeasure N K :=
      setIntegral_nonneg hE_meas fun g _ ↦ sq_nonneg (SL g - Sn g)
    linarith only [hnn]
  exact hlow.trans hpyth

/-- First-hitting set at index `n` for the threshold `lam ≤ |S n g|`. -/
private def martingaleFirstHit {Ω : Type*} (S : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) : Set Ω :=
  {g | lam ≤ |S n g| ∧ ∀ r < n, |S r g| < lam}

/-- Measurability, pairwise disjointness, and union identity for `martingaleFirstHit`. -/
private lemma martingaleFirstHit_props {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Ω → ℝ) (lam : ℝ) (L : ℕ) (hS_meas : ∀ n : ℕ, Measurable (S n)) :
    (∀ n : ℕ, MeasurableSet (martingaleFirstHit S lam n)) ∧
    (Pairwise fun n₁ n₂ : Fin (L + 1) ↦
      Disjoint (martingaleFirstHit S lam n₁.val) (martingaleFirstHit S lam n₂.val)) ∧
    ({g | ∃ n ≤ L, lam ≤ |S n g|} = ⋃ n : Fin (L + 1), martingaleFirstHit S lam n.val) := by
  refine ⟨fun n ↦ ?_, ?_, ?_⟩
  · have heq : martingaleFirstHit S lam n =
        {g | lam ≤ |S n g|} ∩ ⋂ r : Fin n, {g | |S r.val g| < lam} := by
      ext g; simp only [martingaleFirstHit, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun r ↦ h2 r.val r.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun r hr ↦ h2 ⟨r, hr⟩⟩⟩
    rw [heq]
    exact (measurableSet_le measurable_const (continuous_abs.measurable.comp (hS_meas n))).inter
      (MeasurableSet.iInter fun r ↦
        measurableSet_lt (continuous_abs.measurable.comp (hS_meas r.val)) measurable_const)
  · intro n₁ n₂ hne
    rw [Set.disjoint_left]
    intro g hg1 hg2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith only [hg1.1, hg2.2 n₁.val hlt]
    · linarith only [hg2.1, hg1.2 n₂.val hgt]
  · ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, martingaleFirstHit]
    constructor
    · rintro ⟨n, hnL, h1⟩
      have hex : ∃ m : ℕ, lam ≤ |S m g| := ⟨n, h1⟩
      let m₀ := Nat.find hex
      have hm₀_spec := Nat.find_spec hex
      have hm₀_le : m₀ ≤ n := Nat.find_min' hex h1
      exact ⟨⟨m₀, by omega⟩, hm₀_spec, fun r hr ↦ not_le.mp (Nat.find_min hex hr)⟩
    · rintro ⟨n, h1, _⟩
      exact ⟨n.val, Nat.lt_succ_iff.mp n.isLt, h1⟩

/-- Disjoint finite-union integral bound for an arbitrary finite measure `μ`. -/
private lemma measureReal_iUnion_le_integral_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : ℕ}
    {E : Fin m → Set Ω} (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_disj : Pairwise fun n₁ n₂ ↦ Disjoint (E n₁) (E n₂))
    {f : Ω → ℝ} (hf_int : Integrable f μ) (hf_nn : ∀ ω, 0 ≤ f ω)
    {c : ℝ} (hc_pos : 0 < c)
    (hEach : ∀ n : Fin m, c * μ.real (E n) ≤ ∫ ω in E n, f ω ∂μ) :
    μ.real (⋃ n : Fin m, E n) ≤ (∫ ω, f ω ∂μ) / c := by
  rw [le_div_iff₀ hc_pos, mul_comm, measureReal_iUnion_fintype hE_disj hE_meas, Finset.mul_sum]
  calc ∑ n : Fin m, c * μ.real (E n)
      ≤ ∑ n : Fin m, ∫ ω in E n, f ω ∂μ := Finset.sum_le_sum fun n _ ↦ hEach n
    _ = ∫ ω in ⋃ n : Fin m, E n, f ω ∂μ :=
        (integral_iUnion_fintype hE_meas hE_disj fun _ ↦ hf_int.integrableOn).symm
    _ ≤ ∫ ω, f ω ∂μ := setIntegral_le_integral hf_int (ae_of_all _ hf_nn)

/-- **Doob `L²` maximal inequality** for adapted `L²` martingale increments `X : Fin L → Ω → ℝ`
on `dysonChainMeasure N K`. -/
theorem prob_exists_abs_adapted_martingale_ge_le {N K k₀ L : ℕ}
    (X : Fin L → (Fin K → Fin N × Fin N → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hX_meas : ∀ m : Fin L, Measurable (X m))
    (hX_lp : ∀ m : Fin L, MemLp (X m) 2 (dysonChainMeasure N K))
    (hX_adapt : ∀ (m : Fin L) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + m.val + 1 → g₁ r = g₂ r) → X m g₁ = X m g₂)
    (hX_orth : ∀ (m : Fin L) (F : (Fin K → Fin N × Fin N → ℝ) → ℝ),
      MemLp F 2 (dysonChainMeasure N K) →
      (∀ g₁ g₂ : Fin K → Fin N × Fin N → ℝ,
        (∀ r : Fin K, r.val < k₀ + m.val → g₁ r = g₂ r) → F g₁ = F g₂) →
      ∫ g, F g * X m g ∂dysonChainMeasure N K = 0) :
    let S : ℕ → (Fin K → Fin N × Fin N → ℝ) → ℝ := fun n g ↦
      ∑ m ∈ Finset.univ.filter (fun m : Fin L ↦ m.val < n), X m g
    (dysonChainMeasure N K).real {g | ∃ n ≤ L, lam ≤ |S n g|} ≤
      (∑ m : Fin L, ∫ g, (X m g) ^ 2 ∂dysonChainMeasure N K) / lam ^ 2 := by
  intro S
  have hS_meas : ∀ n : ℕ, Measurable (S n) := fun n ↦
    Finset.measurable_sum _ fun m _ ↦ hX_meas m
  have hS_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) → S n g₁ = S n g₂ := fun n g₁ g₂ h12 ↦ by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m.val < n := (Finset.mem_filter.mp hm).2
    exact hX_adapt m g₁ g₂ fun r hr ↦ h12 r (by omega)
  obtain ⟨hE_meas, hE_disj, hUnion⟩ := martingaleFirstHit_props S lam L hS_meas
  have hE_adapt : ∀ (n : ℕ) (g₁ g₂ : Fin K → Fin N × Fin N → ℝ),
      (∀ r : Fin K, r.val < k₀ + n → g₁ r = g₂ r) →
        (g₁ ∈ martingaleFirstHit S lam n ↔ g₂ ∈ martingaleFirstHit S lam n) :=
    fun n g₁ g₂ h12 ↦ by
      have hSn := hS_adapt n g₁ g₂ h12
      have hSr : ∀ r < n, S r g₁ = S r g₂ := fun r hr ↦
        hS_adapt r g₁ g₂ fun u hu ↦ h12 u (by omega)
      simp only [martingaleFirstHit, Set.mem_ofPred_eq, hSn]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun r hr ↦ ?_⟩
      · rw [← hSr r hr]; exact h2 r hr
      · rw [hSr r hr]; exact h2 r hr
  have hSL_sq_int : Integrable (fun g ↦ (∑ m : Fin L, X m g) ^ 2) (dysonChainMeasure N K) :=
    (memLp_finsetSum _ fun m _ ↦ hX_lp m).integrable_sq
  have hbd := measureReal_iUnion_le_integral_of_disjoint
    (E := fun n : Fin (L + 1) ↦ martingaleFirstHit S lam n.val)
    (fun n ↦ hE_meas n.val) hE_disj hSL_sq_int (fun _ ↦ sq_nonneg _) (sq_pos_of_pos hlam)
    (fun n ↦ adapted_martingale_stopping_sq_le X hlam hX_lp hX_adapt hX_orth n
      (hE_meas n.val) (hE_adapt n.val) (fun g hg ↦ hg.1))
  rw [hUnion]
  exact hbd.trans_eq
    (congrArg (· / lam ^ 2) (adapted_martingale_sq_sum_eq X hX_lp hX_adapt hX_orth))

end AdaptedMartingaleMaximal

/-! ### Section 4: Second-order `dysonStep` eigenvalue and weight expansions -/

section DysonStepExpansion

/-- Auxiliary scalar bounds for `δ = 1 - exp (-h)` when `0 < h ≤ 1 / 2`. -/
private lemma exp_step_scalar_bounds {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) :
    let δ : ℝ := 1 - Real.exp (-h)
    0 < δ ∧ δ ≤ h ∧ δ ≤ 1 / 2 ∧
    |Real.sqrt (1 - δ) - (1 - h / 2)| ≤ h ^ 2 / 2 ∧
    |δ / Real.sqrt (1 - δ) - h| ≤ 2 * h ^ 2 ∧
    |δ - h| ≤ h ^ 2 := by
  intro δ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh0)]
  have hδ_le_h : δ ≤ h := by
    dsimp only [δ]; linarith [Real.add_one_le_exp (-h)]
  have hδ_half : δ ≤ 1 / 2 := hδ_le_h.trans hh1
  have h1d_eq : 1 - δ = Real.exp (-h) := by dsimp only [δ]; ring
  have hsqrt_eq : Real.sqrt (1 - δ) = Real.exp (-(h / 2)) := by
    rw [h1d_eq, ← Real.exp_half, show -h / 2 = -(h / 2) by ring]
  have hexp_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-x) ≤ 1 - x + x ^ 2 := fun x hx0 _ ↦ by
    have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have hprod : 1 ≤ (1 - x + x ^ 2) * (1 + x) := by
      have : (1 - x + x ^ 2) * (1 + x) = 1 + x ^ 3 := by ring
      nlinarith [pow_nonneg hx0 3]
    rw [Real.exp_neg]
    calc (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ (by linarith) h1
      _ ≤ 1 - x + x ^ 2 := (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
  have hδ_abs : |δ - h| ≤ h ^ 2 := by
    have hu : Real.exp (-h) ≤ 1 - h + h ^ 2 := hexp_le h hh0.le hh1
    dsimp only [δ]
    exact abs_le.mpr ⟨by linarith, by linarith [Real.add_one_le_exp (-h)]⟩
  have hsq_abs : |Real.sqrt (1 - δ) - (1 - h / 2)| ≤ h ^ 2 / 2 := by
    rw [hsqrt_eq]
    have h1 := Real.add_one_le_exp (-(h / 2))
    have h2 := hexp_le (h / 2) (by linarith) (by linarith)
    exact abs_le.mpr ⟨by linarith, by nlinarith⟩
  have hrat_abs : |δ / Real.sqrt (1 - δ) - h| ≤ 2 * h ^ 2 := by
    have hsq_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 - δ) := by
      have : (1 / 2 : ℝ) ≤ 1 - h / 2 := by linarith
      have := (abs_le.mp hsq_abs).1
      nlinarith
    have hsq_pos : 0 < Real.sqrt (1 - δ) := by linarith
    have hnum : |δ - h * Real.sqrt (1 - δ)| ≤ h ^ 2 := by
      have h1 : Real.sqrt (1 - δ) ≤ 1 := by
        rw [hsqrt_eq]; exact Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 1 - h / 2 ≤ Real.sqrt (1 - δ) := by
        rw [hsqrt_eq]; linarith [Real.add_one_le_exp (-(h / 2))]
      have h3 : h - h ^ 2 ≤ δ := by linarith [(abs_le.mp hδ_abs).1]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have heq : δ / Real.sqrt (1 - δ) - h = (δ - h * Real.sqrt (1 - δ)) / Real.sqrt (1 - δ) := by
      field_simp [hsq_pos.ne']
    rw [heq, abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
    nlinarith
  exact ⟨hδ_pos, hδ_le_h, hδ_half, hsq_abs, hrat_abs, hδ_abs⟩

/-- **Second-order eigenvalue step expansion** for `dysonStep δ g z` when `δ = 1 - exp (-h)`. -/
theorem dysonStep_second_order_expansion {N : ℕ} (hN : 1 ≤ N)
    {h r_gap M_z R_G : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hr : 0 < r_gap) (hRG : 0 ≤ R_G)
    {z : Fin N → ℝ} (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p)
    (hz_bd : ∀ p : Fin N, |z p| ≤ M_z)
    {g : Fin N × Fin N → ℝ}
    (hH_bd : ‖gaussianEnsemble 2 N g‖ ≤ R_G)
    (hsmall : Real.sqrt (1 - Real.exp (-h)) * R_G ≤
      Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8) (p : Fin N) :
    let δ : ℝ := 1 - Real.exp (-h)
    let H := gaussianEnsemble 2 N g
    |(dysonStep δ g z) p - z p -
        (Real.sqrt (δ / (N : ℝ)) * g (p, p) +
          (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          (-(h / 2)) * z p +
          (δ / Real.sqrt (1 - δ)) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q))| ≤
      256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (M_z / 2 + 2 / r_gap) := by
  intro δ H
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hδ_pos, hδ_le_h, hδ_half, hsq_abs, hrat_abs, _⟩ := exp_step_scalar_bounds hh0 hh1
  have h1d_pos : 0 < 1 - δ := by linarith
  have ha_pos : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr h1d_pos
  have hb_nn : 0 ≤ Real.sqrt δ := Real.sqrt_nonneg _
  set M_mat := ((Real.sqrt (1 - δ) : ℝ) : ℂ) • diagReal z + ((Real.sqrt δ : ℝ) : ℂ) • H
  have hH_herm : H.IsHermitian := isHermitian_gaussianEnsemble 2 N g
  have hM_herm : M_mat.IsHermitian :=
    ((isHermitian_diagReal z).smul (Complex.conj_ofReal _)).add
      (hH_herm.smul (Complex.conj_ofReal _))
  obtain ⟨U, hU⟩ := exists_unitary_eq_conj_diagReal_eigAsc hM_herm
  have hsmall_H : Real.sqrt δ * ‖H‖ ≤ Real.sqrt (1 - δ) * r_gap / 8 :=
    (mul_le_mul_of_nonneg_left hH_bd hb_nn).trans hsmall
  have hpert := (second_order_diag_perturbation hH_herm ha_pos hb_nn hr hgap hsmall_H hU).2 p
  have heig_eq : eigAsc M_mat hM_herm p = dysonStep δ g z p := by
    have hM_eq : M_mat = matrixOUMix δ (diagReal z) g := by
      dsimp only [M_mat, H]; rw [matrixOUMix_def]
    have haux : ∀ {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian),
        A = B → eigAsc A hA p = eigAsc B hB p := by rintro _ _ _ _ rfl; rfl
    exact haux hM_herm (isHermitian_matrixOUMix δ (isHermitian_diagReal z) g) hM_eq
  rw [heig_eq] at hpert
  have hdiag_eq : Real.sqrt δ * (H p p).re = Real.sqrt (δ / (N : ℝ)) * g (p, p) := by
    dsimp only [H]
    rw [re_gaussianEnsemble_two_self g p, Real.sqrt_div hδ_pos.le, div_eq_mul_inv]
    ring
  have hsum_split : (Real.sqrt δ ^ 2 / Real.sqrt (1 - δ)) *
        ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q) =
      (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q) +
        (δ / Real.sqrt (1 - δ) - h) * ((N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹) +
        (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ := by
    rw [Real.sq_sqrt hδ_pos.le]
    have hsub : ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q) =
        (∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)) +
          (N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsub]; ring
  have hsplit : dysonStep δ g z p - z p -
        (Real.sqrt (δ / (N : ℝ)) * g (p, p) +
          (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          (-(h / 2)) * z p +
          (δ / Real.sqrt (1 - δ)) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)) =
      (dysonStep δ g z p - Real.sqrt (1 - δ) * z p - Real.sqrt δ * (H p p).re -
          (Real.sqrt δ ^ 2 / Real.sqrt (1 - δ)) *
            ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q)) +
        (Real.sqrt (1 - δ) - (1 - h / 2)) * z p +
        (δ / Real.sqrt (1 - δ) - h) * ((N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹) := by
    rw [hdiag_eq, hsum_split]; ring
  rw [hsplit]
  have h1 : |dysonStep δ g z p - Real.sqrt (1 - δ) * z p - Real.sqrt δ * (H p p).re -
        (Real.sqrt δ ^ 2 / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q)| ≤
      256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 := by
    have hnum : (Real.sqrt δ * ‖H‖) ^ 3 ≤ (Real.sqrt h * R_G) ^ 3 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (Real.sqrt_le_sqrt hδ_le_h) hH_bd (norm_nonneg _) (Real.sqrt_nonneg _)) 3
    have hden : (1 / 2 : ℝ) * r_gap ^ 2 ≤ (Real.sqrt (1 - δ) * r_gap) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1d_pos.le]
      nlinarith [sq_nonneg r_gap]
    calc _ ≤ 64 * (Real.sqrt δ * ‖H‖) ^ 3 / (Real.sqrt (1 - δ) * r_gap) ^ 2 := hpert
      _ ≤ 64 * (Real.sqrt h * R_G) ^ 3 / ((1 / 2 : ℝ) * r_gap ^ 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
            (by positivity) hden
      _ = 128 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 := by ring
      _ ≤ 256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 := by
          have : 0 ≤ (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 := by positivity
          rw [mul_div_assoc, mul_div_assoc]
          linarith only [this]
  have h2 : |(Real.sqrt (1 - δ) - (1 - h / 2)) * z p| ≤ h ^ 2 * (M_z / 2) := by
    rw [abs_mul]
    calc |Real.sqrt (1 - δ) - (1 - h / 2)| * |z p|
        ≤ (h ^ 2 / 2) * M_z := mul_le_mul hsq_abs (hz_bd p) (abs_nonneg _) (by positivity)
      _ = h ^ 2 * (M_z / 2) := by ring
  have h3 : |(δ / Real.sqrt (1 - δ) - h) *
        ((N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹)| ≤ h ^ 2 * (2 / r_gap) := by
    have hsum_bd : |(N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹| ≤ 1 / r_gap := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
      calc (N : ℝ)⁻¹ * |∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹|
          ≤ (N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, |(z p - z q)⁻¹| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (N : ℝ)⁻¹ * ∑ _q : Fin N, r_gap⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc ∑ q ∈ Finset.univ.erase p, |(z p - z q)⁻¹|
                ≤ ∑ q ∈ Finset.univ.erase p, r_gap⁻¹ := by
                  refine Finset.sum_le_sum fun q hq ↦ ?_
                  rw [abs_inv]
                  refine inv_anti₀ hr ?_
                  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hq) with hlt | hgt
                  · rw [abs_of_pos (lt_of_lt_of_le hr (hgap q p hlt))]; exact hgap q p hlt
                  · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hr (hgap p q hgt))]
                    exact hgap p q hgt
              _ ≤ ∑ _q : Fin N, r_gap⁻¹ :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ inv_nonneg.mpr hr.le
        _ = 1 / r_gap := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
    rw [abs_mul]
    calc |δ / Real.sqrt (1 - δ) - h| * |(N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹|
        ≤ (2 * h ^ 2) * (1 / r_gap) :=
          mul_le_mul hrat_abs hsum_bd (abs_nonneg _) (by positivity)
      _ = h ^ 2 * (2 / r_gap) := by ring
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans
    (by linarith only [h1, h2, h3]))

/-- Row `ℓ²` norm of a matrix is bounded by its `L²` operator norm squared. -/
private lemma sum_sq_norm_row_le_opNorm_sq {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) (p : Fin N) :
    ∑ q : Fin N, ‖H p q‖ ^ 2 ≤ ‖H‖ ^ 2 := by
  have h1 : ∑ q : Fin N, ‖Hᴴ q p‖ ^ 2 = ∑ q : Fin N, ‖H p q‖ ^ 2 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [Matrix.conjTranspose_apply]
  rw [← h1]
  let e_p : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (Pi.single p (1 : ℂ))
  have hep_norm : ‖e_p‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ q : Fin N, ‖e_p q‖ ^ 2 = 1 := by
      have : ∀ q : Fin N, ‖e_p q‖ ^ 2 = if q = p then 1 else 0 := fun q ↦ by
        simp only [e_p, Pi.single_apply]
        split_ifs <;> simp
      simp_rw [this]; simp
    rw [hsum, Real.sqrt_one]
  have hvec : ∀ q : Fin N, ((EuclideanSpace.equiv (Fin N) ℂ).symm (Hᴴ *ᵥ e_p.ofLp)) q = Hᴴ q p :=
    fun q ↦ by
      change (Hᴴ *ᵥ (Pi.single p (1 : ℂ))) q = Hᴴ q p
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hnorm_le : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (Hᴴ *ᵥ e_p.ofLp)‖ ≤ ‖H‖ := by
    have hop := Matrix.l2_opNorm_mulVec Hᴴ e_p
    rw [hep_norm, mul_one, Matrix.l2_opNorm_conjTranspose] at hop
    exact hop
  have hsq : ‖(EuclideanSpace.equiv (Fin N) ℂ).symm (Hᴴ *ᵥ e_p.ofLp)‖ ^ 2 ≤ ‖H‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [hvec] using hsq

/-- Deterministic `O(h)` bound on the non-martingale part `Δ₂ = Δz - Δ₁` of a Dyson step. -/
private lemma dysonStep_drift_part_abs_le {N : ℕ} (hN : 1 ≤ N)
    {h r_gap M_z R_G : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hr : 0 < r_gap) (hMz : 0 ≤ M_z) (hRG : 0 ≤ R_G)
    {z : Fin N → ℝ} (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p)
    (hz_bd : ∀ p : Fin N, |z p| ≤ M_z)
    {g : Fin N × Fin N → ℝ} (hH_bd : ‖gaussianEnsemble 2 N g‖ ≤ R_G)
    (hsmall : Real.sqrt (1 - Real.exp (-h)) * R_G ≤
      Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8) (p : Fin N) :
    let δ : ℝ := 1 - Real.exp (-h)
    let B_det : ℝ := M_z + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    |(dysonStep δ g z) p - z p - Real.sqrt (δ / (N : ℝ)) * g (p, p)| ≤ h * B_det := by
  intro δ B_det
  set H := gaussianEnsemble 2 N g
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨hδ_pos, _, hδ_half, _, hrat_abs, _⟩ := exp_step_scalar_bounds hh0 hh1
  have h1d_pos : 0 < 1 - δ := by linarith
  have hstep := dysonStep_second_order_expansion hN hh0 hh1 hr hRG hgap hz_bd hH_bd hsmall p
  set Δz : ℝ := (dysonStep δ g z) p - z p
  set Δ₁ : ℝ := Real.sqrt (δ / (N : ℝ)) * g (p, p)
  set Δ₂ : ℝ := Δz - Δ₁
  have hrow_sum : ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 ≤ R_G ^ 2 := by
    calc ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2
        ≤ ∑ q : Fin N, ‖H p q‖ ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ ≤ ‖H‖ ^ 2 := sum_sq_norm_row_le_opNorm_sq H p
      _ ≤ R_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH_bd 2
  have hgap_inv : ∀ q ∈ Finset.univ.erase p, |(z p - z q)⁻¹| ≤ r_gap⁻¹ := fun q hq ↦ by
    rw [abs_inv]; refine inv_anti₀ hr ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hq) with hlt | hgt
    · rw [abs_of_pos (lt_of_lt_of_le hr (hgap q p hlt))]; exact hgap q p hlt
    · rw [abs_sub_comm, abs_of_pos (lt_of_lt_of_le hr (hgap p q hgt))]; exact hgap p q hgt
  have hou_bd : |(-(h / 2)) * z p| ≤ h * (M_z / 2) := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < h / 2)]
    nlinarith [hz_bd p]
  have htri : |Δ₂| ≤ |(h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
        (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)| +
      |(-(h / 2)) * z p| +
      |Δz - (Δ₁ + (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
        (-(h / 2)) * z p + (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q))| := by
    have heq : Δ₂ = ((h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
        (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)) +
        (-(h / 2)) * z p +
        (Δz - (Δ₁ + (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          (-(h / 2)) * z p + (δ / Real.sqrt (1 - δ)) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q))) := by
      dsimp only [Δ₂]; ring
    rw [heq]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hpart2_tight : h ^ 2 * (M_z / 2 + 2 / r_gap) ≤ h * (M_z / 2 + 1 / r_gap) := by
    have hmul : h * h * (M_z / 2 + 2 / r_gap) ≤ h * (1 / 2) * (M_z / 2 + 2 / r_gap) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh1 hh0.le) (by positivity)
    have hnonneg : 0 ≤ h * (M_z / 4) := by positivity
    have heq1 : h ^ 2 * (M_z / 2 + 2 / r_gap) = h * h * (M_z / 2 + 2 / r_gap) := by ring
    have heq2 : h * (1 / 2) * (M_z / 2 + 2 / r_gap) + h * (M_z / 4) =
        h * (M_z / 2 + 1 / r_gap) := by ring
    linarith only [hmul, hnonneg, heq1, heq2]
  have hrem_bd2 : 256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (M_z / 2 + 2 / r_gap) ≤
      h * (256 * R_G ^ 3 / r_gap ^ 2 + M_z / 2 + 1 / r_gap) := by
    have hpow : (Real.sqrt h * R_G) ^ 3 ≤ h * R_G ^ 3 := by
      rw [mul_pow, show Real.sqrt h ^ 3 = h * Real.sqrt h by
        rw [pow_succ, Real.sq_sqrt hh0.le]]
      have hsqh : Real.sqrt h ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      calc h * Real.sqrt h * R_G ^ 3 ≤ h * 1 * R_G ^ 3 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqh hh0.le) (pow_nonneg hRG 3)
        _ = h * R_G ^ 3 := by ring
    have h1 : 256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 ≤ h * (256 * R_G ^ 3 / r_gap ^ 2) := by
      calc 256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2
          ≤ 256 * (h * R_G ^ 3) / r_gap ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (by norm_num)) (sq_nonneg _)
        _ = h * (256 * R_G ^ 3 / r_gap ^ 2) := by ring
    have hsum_eq : h * (256 * R_G ^ 3 / r_gap ^ 2) + h * (M_z / 2 + 1 / r_gap) =
        h * (256 * R_G ^ 3 / r_gap ^ 2 + M_z / 2 + 1 / r_gap) := by ring
    linarith only [h1, hpart2_tight, hsum_eq]
  have hdrift_bd2 : |(h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
      (δ / Real.sqrt (1 - δ)) *
        ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)| ≤
      h * (2 * R_G ^ 2 / r_gap + 1 / r_gap) := by
    have hcomb : (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
        (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q) =
        (δ / Real.sqrt (1 - δ)) * ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q) +
        (h - δ / Real.sqrt (1 - δ)) * ((N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹) := by
      have hs : ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q) =
          (∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q)) -
            (N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ by ring
      rw [hs]; ring
    rw [hcomb]
    have hrat_le : δ / Real.sqrt (1 - δ) ≤ 2 * h := by
      have h2h : 2 * h ^ 2 ≤ h := by nlinarith only [hh0, hh1]
      linarith only [(abs_le.mp hrat_abs).2, h2h]
    have hpart1 : |(δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q)| ≤
        2 * h * (R_G ^ 2 / r_gap) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul hrat_le ?_ (abs_nonneg _) (by positivity)
      calc |∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 / (z p - z q)|
          ≤ ∑ q ∈ Finset.univ.erase p, |‖H p q‖ ^ 2 / (z p - z q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2 * r_gap⁻¹ := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (sq_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hgap_inv q hq) (sq_nonneg _)
        _ = (∑ q ∈ Finset.univ.erase p, ‖H p q‖ ^ 2) * r_gap⁻¹ := (Finset.sum_mul _ _ _).symm
        _ ≤ R_G ^ 2 / r_gap := by
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hrow_sum (by positivity)
    have hpart2 : |(h - δ / Real.sqrt (1 - δ)) *
          ((N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹)| ≤ h / r_gap := by
      rw [abs_mul, abs_sub_comm]
      have hsum2 : |(N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹| ≤ r_gap⁻¹ := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
        calc (N : ℝ)⁻¹ * |∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹|
            ≤ (N : ℝ)⁻¹ * ∑ q ∈ Finset.univ.erase p, |(z p - z q)⁻¹| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (N : ℝ)⁻¹ * ∑ _q : Fin N, r_gap⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact (Finset.sum_le_sum fun q hq ↦ hgap_inv q hq).trans
                (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
          _ = r_gap⁻¹ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hN_pos.ne']
      have h2h : 2 * h ^ 2 ≤ h := by nlinarith only [hh0, hh1]
      calc |δ / Real.sqrt (1 - δ) - h| * _ ≤ (2 * h ^ 2) * r_gap⁻¹ :=
            mul_le_mul hrat_abs hsum2 (abs_nonneg _) (by positivity)
        _ ≤ h * r_gap⁻¹ := mul_le_mul_of_nonneg_right h2h (by positivity)
        _ = h / r_gap := by ring
    have heq_rhs : 2 * h * (R_G ^ 2 / r_gap) + h / r_gap =
        h * (2 * R_G ^ 2 / r_gap + 1 / r_gap) := by ring
    exact (abs_add_le _ _).trans (by linarith only [hpart1, hpart2, heq_rhs])
  have hfin2 := htri.trans (add_le_add (add_le_add hdrift_bd2 hou_bd) (hstep.trans hrem_bd2))
  have hB_eq : h * (2 * R_G ^ 2 / r_gap + 1 / r_gap) + h * (M_z / 2) +
      h * (256 * R_G ^ 3 / r_gap ^ 2 + M_z / 2 + 1 / r_gap) = h * B_det := by
    dsimp only [B_det]; ring
  linarith only [hfin2, hB_eq]

/-- **Second-order `C^{2,1}` weight step expansion** along `dysonStep δ g z`: expands
`φ (dysonStep δ g z p) - φ (z p)` into the diagonal Gaussian martingale, singular Dyson drift,
OU + Itô drift, `O(h)` centered fluctuations, and an explicit `O(h^{3/2})` remainder. -/
theorem dysonStep_weight_expansion {N : ℕ} (hN : 1 ≤ N)
    {h r_gap M_z R_G K₁ K₂ L₂ : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 2)
    (hr : 0 < r_gap) (hMz : 0 ≤ M_z) (hRG : 0 ≤ R_G)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hL₂ : 0 ≤ L₂)
    {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hφ1 : ∀ u, |φ' u| ≤ K₁) (hφ2 : ∀ u, |φ'' u| ≤ K₂)
    (hφlip : ∀ a b, |φ'' a - φ'' b| ≤ L₂ * |a - b|)
    {z : Fin N → ℝ} (hgap : ∀ p q : Fin N, p < q → r_gap ≤ z q - z p)
    (hz_bd : ∀ p : Fin N, |z p| ≤ M_z)
    {g : Fin N × Fin N → ℝ} (hH_bd : ‖gaussianEnsemble 2 N g‖ ≤ R_G)
    (hsmall : Real.sqrt (1 - Real.exp (-h)) * R_G ≤
      Real.sqrt (1 - (1 - Real.exp (-h))) * r_gap / 8) (p : Fin N) :
    let δ : ℝ := 1 - Real.exp (-h)
    let H := gaussianEnsemble 2 N g
    let B_det : ℝ := M_z + 2 * R_G ^ 2 / r_gap + 256 * R_G ^ 3 / r_gap ^ 2 + 2 / r_gap
    |φ ((dysonStep δ g z) p) - φ (z p) -
        (Real.sqrt (δ / (N : ℝ)) * φ' (z p) * g (p, p) +
          (h / (N : ℝ)) * φ' (z p) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          h * (-(1 / 2 : ℝ) * z p * φ' (z p) + (1 / (2 * (N : ℝ))) * φ'' (z p)) +
          (δ / (2 * (N : ℝ))) * φ'' (z p) * (g (p, p) ^ 2 - 1) +
          (δ / Real.sqrt (1 - δ)) * φ' (z p) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q))| ≤
      K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (M_z / 2 + 2 / r_gap)) +
      K₂ * (h ^ 2 / (2 * (N : ℝ)) + h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) +
      L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
  intro δ H B_det
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hBdet_nn : 0 ≤ B_det := by dsimp only [B_det]; positivity
  obtain ⟨hδ_pos, hδ_le_h, _, _, _, hδ_abs⟩ := exp_step_scalar_bounds hh0 hh1
  have hstep := dysonStep_second_order_expansion hN hh0 hh1 hr hRG hgap hz_bd hH_bd hsmall p
  set Δz : ℝ := (dysonStep δ g z) p - z p
  set Δ₁ : ℝ := Real.sqrt (δ / (N : ℝ)) * g (p, p)
  set Δ₂ : ℝ := Δz - Δ₁
  have hΔ₁_bd : |Δ₁| ≤ Real.sqrt h * R_G := by
    have hdiag : Δ₁ = Real.sqrt δ * (H p p).re := by
      dsimp only [Δ₁, H]
      rw [re_gaussianEnsemble_two_self g p, Real.sqrt_div hδ_pos.le, div_eq_mul_inv]; ring
    have hre_le : |(H p p).re| ≤ R_G := by
      have hrow := sum_sq_norm_row_le_opNorm_sq H p
      have hsingle : ‖H p p‖ ^ 2 ≤ ‖H‖ ^ 2 :=
        (Finset.single_le_sum (fun q _ ↦ sq_nonneg ‖H p q‖) (Finset.mem_univ p)).trans hrow
      have hnorm_pp : ‖H p p‖ ≤ R_G := by
        have h1 : ‖H p p‖ ≤ ‖H‖ := by
          nlinarith [norm_nonneg (H p p), norm_nonneg H]
        exact h1.trans hH_bd
      exact (Complex.abs_re_le_norm (H p p)).trans hnorm_pp
    rw [hdiag, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt hδ_le_h) hre_le (abs_nonneg _) (Real.sqrt_nonneg _)
  have hΔ₂_bd : |Δ₂| ≤ h * B_det :=
    dysonStep_drift_part_abs_le hN hh0 hh1 hr hMz hRG hgap hz_bd hH_bd hsmall p
  have hΔz_bd : |Δz| ≤ Real.sqrt h * (R_G + B_det) := by
    have h1 : h ≤ Real.sqrt h := by
      have hle : Real.sqrt h ≤ 1 := by rw [Real.sqrt_le_one]; linarith
      nlinarith [Real.sq_sqrt hh0.le, Real.sqrt_nonneg h, hle]
    have h2 : |Δz| ≤ |Δ₁| + |Δ₂| := by
      have : Δz = Δ₁ + Δ₂ := by dsimp only [Δ₂]; ring
      rw [this]; exact abs_add_le _ _
    have h3 : h * B_det ≤ Real.sqrt h * B_det := mul_le_mul_of_nonneg_right h1 hBdet_nn
    linarith only [h2, hΔ₁_bd, hΔ₂_bd, h3]
  have hΔ_sq_diff : |(1 / 2 : ℝ) * (Δz ^ 2 - Δ₁ ^ 2)| ≤
      h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det) := by
    have hfac : (1 / 2 : ℝ) * (Δz ^ 2 - Δ₁ ^ 2) = Δ₂ * (Δ₁ + (1 / 2 : ℝ) * Δ₂) := by
      dsimp only [Δ₂]; ring
    rw [hfac, abs_mul]
    have hmid : |Δ₁ + (1 / 2 : ℝ) * Δ₂| ≤ Real.sqrt h * (R_G + B_det) := by
      have h1 : h ≤ Real.sqrt h := by
        have hle : Real.sqrt h ≤ 1 := by rw [Real.sqrt_le_one]; linarith
        nlinarith [Real.sq_sqrt hh0.le, Real.sqrt_nonneg h, hle]
      have h2 : |(1 / 2 : ℝ) * Δ₂| ≤ Real.sqrt h * B_det := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have : h * B_det ≤ Real.sqrt h * B_det := mul_le_mul_of_nonneg_right h1 hBdet_nn
        linarith only [hΔ₂_bd, this, show 0 ≤ Real.sqrt h * B_det by positivity]
      exact (abs_add_le _ _).trans (by linarith only [hΔ₁_bd, h2])
    have hrpow : h * Real.sqrt h = h ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => arg 1; rw [← Real.rpow_one h]
      rw [← Real.rpow_add hh0]; norm_num
    calc |Δ₂| * |Δ₁ + (1 / 2 : ℝ) * Δ₂|
        ≤ (h * B_det) * (Real.sqrt h * (R_G + B_det)) :=
          mul_le_mul hΔ₂_bd hmid (abs_nonneg _) (by positivity)
      _ = (h * Real.sqrt h) * B_det * (R_G + B_det) := by ring
      _ = h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det) := by rw [hrpow]
  have htay := taylor_order2_le_of_lip_deriv2 hL₂ hφ hφ' hφlip (z p) ((dysonStep δ g z) p)
  have hΔ₁_sq : (1 / 2 : ℝ) * φ'' (z p) * Δ₁ ^ 2 =
      (δ / (2 * (N : ℝ))) * φ'' (z p) * (g (p, p) ^ 2 - 1) +
        (δ / (2 * (N : ℝ))) * φ'' (z p) := by
    dsimp only [Δ₁]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hδ_pos.le hN_pos.le)]; ring
  have hsplit_tot : φ ((dysonStep δ g z) p) - φ (z p) -
        (Real.sqrt (δ / (N : ℝ)) * φ' (z p) * g (p, p) +
          (h / (N : ℝ)) * φ' (z p) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          h * (-(1 / 2 : ℝ) * z p * φ' (z p) + (1 / (2 * (N : ℝ))) * φ'' (z p)) +
          (δ / (2 * (N : ℝ))) * φ'' (z p) * (g (p, p) ^ 2 - 1) +
          (δ / Real.sqrt (1 - δ)) * φ' (z p) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)) =
      (φ ((dysonStep δ g z) p) - φ (z p) - φ' (z p) * Δz - (1 / 2 : ℝ) * φ'' (z p) * Δz ^ 2) +
      φ' (z p) * (Δz - (Δ₁ + (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
          (-(h / 2)) * z p + (δ / Real.sqrt (1 - δ)) *
            ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q))) +
      φ'' (z p) * ((1 / 2 : ℝ) * (Δz ^ 2 - Δ₁ ^ 2)) +
      φ'' (z p) * ((δ - h) / (2 * (N : ℝ))) := by
    have haux : φ'' (z p) * ((1 / 2 : ℝ) * (Δz ^ 2 - Δ₁ ^ 2)) =
        (1 / 2 : ℝ) * φ'' (z p) * Δz ^ 2 - (1 / 2 : ℝ) * φ'' (z p) * Δ₁ ^ 2 := by ring
    rw [haux, hΔ₁_sq]
    dsimp only [Δ₁]
    ring
  rw [hsplit_tot]
  have hp1 : |φ ((dysonStep δ g z) p) - φ (z p) - φ' (z p) * Δz -
        (1 / 2 : ℝ) * φ'' (z p) * Δz ^ 2| ≤ L₂ * h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
    have hcub : |Δz| ^ 3 ≤ h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
      calc |Δz| ^ 3 ≤ (Real.sqrt h * (R_G + B_det)) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hΔz_bd 3
        _ = (Real.sqrt h) ^ 3 * (R_G + B_det) ^ 3 := mul_pow _ _ 3
        _ = h ^ ((3 : ℝ) / 2) * (R_G + B_det) ^ 3 := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
    exact htay.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcub hL₂)
  have hp2 : |φ' (z p) * (Δz - (Δ₁ + (h / (N : ℝ)) * ∑ q ∈ Finset.univ.erase p, (z p - z q)⁻¹ +
        (-(h / 2)) * z p + (δ / Real.sqrt (1 - δ)) *
          ∑ q ∈ Finset.univ.erase p, (‖H p q‖ ^ 2 - (N : ℝ)⁻¹) / (z p - z q)))| ≤
      K₁ * (256 * (Real.sqrt h * R_G) ^ 3 / r_gap ^ 2 + h ^ 2 * (M_z / 2 + 2 / r_gap)) := by
    rw [abs_mul]; exact mul_le_mul (hφ1 (z p)) hstep (abs_nonneg _) hK₁
  have hp3 : |φ'' (z p) * ((1 / 2 : ℝ) * (Δz ^ 2 - Δ₁ ^ 2))| ≤
      K₂ * (h ^ ((3 : ℝ) / 2) * B_det * (R_G + B_det)) := by
    rw [abs_mul]; exact mul_le_mul (hφ2 (z p)) hΔ_sq_diff (abs_nonneg _) hK₂
  have hp4 : |φ'' (z p) * ((δ - h) / (2 * (N : ℝ)))| ≤ K₂ * (h ^ 2 / (2 * (N : ℝ))) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * (N : ℝ))]
    exact mul_le_mul (hφ2 (z p))
      (div_le_div_of_nonneg_right hδ_abs (by positivity)) (by positivity) hK₂
  exact (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans
      (by linarith only [hp1, hp2, hp3, hp4]))

end DysonStepExpansion

end ProbabilityTheory

end

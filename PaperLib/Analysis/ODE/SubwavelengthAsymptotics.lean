module

public import PaperLib.Analysis.ODE.SubwavelengthField

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Subwavelength Resonance Asymptotics for Uniform Gauge Resonator Arrays

This module establishes the full high-contrast low-frequency asymptotic tracking theorem
`PaperLib.Analysis.ODE.subwavelengthGaugeAsymptotic` for uniform one-dimensional subwavelength
resonator chains with non-Hermitian gauge potentials under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Given any eigenpair `(lam, a)` of the rescaled gauge capacitance matrix
`ODE.gaugeCapMat N (γ * ρ_b) ℓ s` and any compact spatial window `[-R, R]`, there exist `δ₀ > 0`
and `C ≥ 0` such that for every contrast `δ ∈ (0, δ₀)` (with background wave speed `v > 0` fixed
via `κ = v^2 ρ_b / δ`, `ρ = ρ_b / δ`), there exists a nontrivial subwavelength eigenpair `(ω, u)` of
`ODE.IsSubwavelengthResonance` satisfying `‖ω - v_b √(δ lam)‖ ≤ C * δ` and
`‖u x - ∑ j, a_j V_j(x)‖ ≤ C * √δ` uniformly on `[-R, R]`.

## Main declarations

- `PaperLib.Analysis.ODE.subwavelengthGaugeAsymptotic`.
-/

public section

open Filter Set
open scoped BigOperators Matrix NNReal Topology

namespace PaperLib.Analysis.ODE

open _root_.ODE

section AsymptoticProof

private noncomputable def weightedDot (γb ℓ : ℝ) {N : ℕ} (x y : Fin N → ℂ) : ℂ :=
  ∑ i : Fin N, (gaugeWeight γb ℓ i : ℂ) * x i * y i

private lemma weightedDot_add_right (γb ℓ : ℝ) {N : ℕ} (x y z : Fin N → ℂ) :
    weightedDot γb ℓ x (y + z) = weightedDot γb ℓ x y + weightedDot γb ℓ x z := by
  simp only [weightedDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma weightedDot_smul_right (γb ℓ : ℝ) {N : ℕ} (c : ℂ) (x y : Fin N → ℂ) :
    weightedDot γb ℓ x (c • y) = c * weightedDot γb ℓ x y := by
  simp only [weightedDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma weightedDot_real_self_ne_zero (γb ℓ : ℝ) {N : ℕ} {a : Fin N → ℝ} (ha : a ≠ 0) :
    weightedDot γb ℓ (fun i ↦ (a i : ℂ)) (fun i ↦ (a i : ℂ)) ≠ 0 := by
  have heq : weightedDot γb ℓ (fun i ↦ (a i : ℂ)) (fun i ↦ (a i : ℂ)) =
      ((∑ i : Fin N, gaugeWeight γb ℓ i * (a i) ^ 2 : ℝ) : ℂ) := by
    simp only [weightedDot, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, ne_eq, Complex.ofReal_eq_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  have hterm : 0 < gaugeWeight γb ℓ i₀ * (a i₀) ^ 2 :=
    mul_pos (gaugeWeight_pos γb ℓ i₀) (sq_pos_of_ne_zero hi₀)
  have hsum : gaugeWeight γb ℓ i₀ * (a i₀) ^ 2 ≤
      ∑ i : Fin N, gaugeWeight γb ℓ i * (a i) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (gaugeWeight_pos γb ℓ j).le (sq_nonneg (a j)))
      (Finset.mem_univ i₀)
  exact (lt_of_lt_of_le hterm hsum).ne'

private lemma gaugeCapMatC_mulVec_ofReal {N : ℕ} (γb ℓ s : ℝ) (x : Fin N → ℝ) :
    (gaugeCapMat N γb ℓ s).map Complex.ofRealHom *ᵥ (fun i ↦ (x i : ℂ)) =
      fun i ↦ ((gaugeCapMat N γb ℓ s *ᵥ x) i : ℂ) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma gaugeCapMatC_upperHessenberg {N : ℕ} (hN : 2 ≤ N) {γb ℓ s : ℝ}
    (hγb : γb ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) :
    let Cℂ := (gaugeCapMat N γb ℓ s).map Complex.ofRealHom
    (∀ i j : Fin N, i.1 + 1 < j.1 → Cℂ i j = 0) ∧
    (∀ i : Fin (N - 1), Cℂ ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ ≠ 0) := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    have h1 : i.1 ≠ j.1 + 1 := by omega
    have h2 : i.1 + 1 ≠ j.1 := by omega
    change (((gaugeCapMat N γb ℓ s i j : ℝ) : ℂ)) = 0
    rw [gaugeCapMat_apply hN hγb hℓ.ne' i j]
    simp only [hne, h1, h2, ↓reduceIte, Complex.ofReal_zero]
  · let i0 : Fin N := ⟨i.1, by omega⟩
    let i1 : Fin N := ⟨i.1 + 1, by omega⟩
    have hne : i0 ≠ i1 := Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)
    have h1 : i0.1 ≠ i1.1 + 1 := by dsimp [i0, i1]; omega
    have h2 : i0.1 + 1 = i1.1 := by dsimp [i0, i1]
    change (((gaugeCapMat N γb ℓ s i0 i1 : ℝ) : ℂ)) ≠ 0
    rw [gaugeCapMat_apply hN hγb hℓ.ne' i0 i1]
    simp only [hne, h1, h2, ↓reduceIte, Complex.ofReal_ne_zero]
    have hgl : -γb * ℓ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hγb) hℓ.ne'
    have hexp : 1 - Real.exp (-γb * ℓ) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hgl (Real.exp_injective (h.symm.trans Real.exp_zero.symm))
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hγb hs.ne')) (one_div_ne_zero hexp)

private noncomputable def borderedLin (N : ℕ) (γb ℓ s : ℝ) (lam : ℝ) (μ₀ vb : ℂ)
    (a : Fin N → ℝ) : (ℂ × (Fin N → ℂ)) →ₗ[ℂ] (ℂ × (Fin N → ℂ)) where
  toFun z :=
    let aℂ : Fin N → ℂ := fun i ↦ (a i : ℂ)
    let Cℂ := (gaugeCapMat N γb ℓ s).map Complex.ofRealHom
    (weightedDot γb ℓ aℂ z.2,
      ((2 * μ₀ / vb ^ 2) * z.1) • aℂ + ((lam : ℂ) • z.2 - Cℂ *ᵥ z.2))
  map_add' z₁ z₂ := by
    ext
    · exact weightedDot_add_right γb ℓ _ z₁.2 z₂.2
    · simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
  map_smul' c z := by
    ext
    · simpa [Prod.smul_snd] using weightedDot_smul_right γb ℓ c _ z.2
    · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Matrix.mulVec_smul, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

private lemma borderedLin_injective {N : ℕ} (hN : 2 ≤ N) {γb ℓ s lam : ℝ} {μ₀ vb : ℂ}
    {a : Fin N → ℝ} (hγb : γb ≠ 0) (hℓ : 0 < ℓ) (hs : 0 < s) (hμ₀ : μ₀ ≠ 0) (hvb : vb ≠ 0)
    (ha_ne : a ≠ 0) (ha_mv : gaugeCapMat N γb ℓ s *ᵥ a = lam • a) :
    Function.Injective (borderedLin N γb ℓ s lam μ₀ vb a) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨ν, y⟩ hz
  have hz1 : weightedDot γb ℓ (fun i ↦ (a i : ℂ)) y = 0 := by
    simpa [borderedLin] using congrArg Prod.fst hz
  have hz2 : ((2 * μ₀ / vb ^ 2) * ν) • (fun i ↦ (a i : ℂ)) +
      ((lam : ℂ) • y - (gaugeCapMat N γb ℓ s).map Complex.ofRealHom *ᵥ y) = 0 := by
    simpa [borderedLin] using congrArg Prod.snd hz
  let aℂ : Fin N → ℂ := fun i ↦ (a i : ℂ)
  let Cℂ := (gaugeCapMat N γb ℓ s).map Complex.ofRealHom
  have haℂ_ne : aℂ ≠ 0 := fun h ↦ ha_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))
  have haℂ_mv : Cℂ *ᵥ aℂ = (lam : ℂ) • aℂ := by
    rw [gaugeCapMatC_mulVec_ofReal, ha_mv]
    ext i
    simp [aℂ]
  have hself_ne : weightedDot γb ℓ aℂ aℂ ≠ 0 := weightedDot_real_self_ne_zero γb ℓ ha_ne
  have horth : weightedDot γb ℓ aℂ ((lam : ℂ) • y - Cℂ *ᵥ y) = 0 := by
    have hsym : weightedDot γb ℓ aℂ (Cℂ *ᵥ y) = weightedDot γb ℓ (Cℂ *ᵥ aℂ) y :=
      gaugeWeight_mulVec_gaugeCapMat_eq hN hγb hℓ.ne' aℂ y
    have hsym2 : weightedDot γb ℓ (Cℂ *ᵥ aℂ) y = (lam : ℂ) * weightedDot γb ℓ aℂ y := by
      rw [haℂ_mv]
      simp only [weightedDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hsub : weightedDot γb ℓ aℂ ((lam : ℂ) • y - Cℂ *ᵥ y) =
        weightedDot γb ℓ aℂ ((lam : ℂ) • y) - weightedDot γb ℓ aℂ (Cℂ *ᵥ y) := by
      simp only [weightedDot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, weightedDot_smul_right, hsym, hsym2, sub_self]
  have htest : weightedDot γb ℓ aℂ (((2 * μ₀ / vb ^ 2) * ν) • aℂ + ((lam : ℂ) • y - Cℂ *ᵥ y)) =
      0 := by
    rw [hz2]
    simp [weightedDot]
  rw [weightedDot_add_right, weightedDot_smul_right, horth, add_zero] at htest
  have hcoef_ne : (2 * μ₀ / vb ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hμ₀) (pow_ne_zero 2 hvb)
  have hν : ν = 0 := by
    have hmul := (mul_eq_zero.mp htest).resolve_right hself_ne
    exact (mul_eq_zero.mp hmul).resolve_left hcoef_ne
  subst hν
  rw [mul_zero, zero_smul, zero_add] at hz2
  have hy_mv : Cℂ *ᵥ y = (lam : ℂ) • y := (sub_eq_zero.mp hz2).symm
  obtain ⟨hband, hsuper⟩ := gaugeCapMatC_upperHessenberg hN hγb hℓ hs
  obtain ⟨c, hc⟩ :=
    Matrix.exists_smul_eq_of_upperHessenberg_mulVec_eq_smul hband hsuper hy_mv haℂ_mv haℂ_ne
  rw [hc, weightedDot_smul_right] at hz1
  have hc0 : c = 0 := (mul_eq_zero.mp hz1).resolve_right hself_ne
  rw [hc, hc0, zero_smul]
  rfl

private lemma gaugeTransferResidual_expand_zero {N : ℕ} (hN : 2 ≤ N)
    {ℓ s γ v κb ρb lam : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hκb : 0 < κb) (hρb : 0 < ρb)
    {a : Fin N → ℝ} (ha_mv : gaugeCapMat N (γ * ρb) ℓ s *ᵥ a = lam • a)
    {μ₀ : ℂ} (hmu0_sq : μ₀ ^ 2 / ((Real.sqrt (κb / ρb) : ℝ) : ℂ) ^ 2 = (lam : ℂ))
    (ν : ℂ) (y : Fin N → ℂ) :
    let vb : ℝ := Real.sqrt (κb / ρb)
    let aℂ : Fin N → ℂ := fun i ↦ (a i : ℂ)
    gaugeTransferResidual N ℓ s γ v κb ρb 0 (μ₀ + ν) (aℂ + y) =
      (borderedLin N (γ * ρb) ℓ s lam μ₀ (vb : ℂ) a (ν, y)).2 +
        ((ν ^ 2 / (vb : ℂ) ^ 2) • aℂ + (((2 * μ₀ * ν + ν ^ 2) / (vb : ℂ) ^ 2) • y)) := by
  dsimp only
  set vb : ℝ := Real.sqrt (κb / ρb)
  set aℂ : Fin N → ℂ := fun i ↦ (a i : ℂ)
  set Cℂ := (gaugeCapMat N (γ * ρb) ℓ s).map Complex.ofRealHom
  have hvb_sq : (vb : ℂ) ^ 2 = (κb : ℂ) / (ρb : ℂ) := by
    have h := congrArg Complex.ofReal (Real.sq_sqrt (div_nonneg hκb.le hρb.le))
    push_cast at h
    exact h
  have haℂ_mv : Cℂ *ᵥ aℂ = (lam : ℂ) • aℂ := by
    rw [gaugeCapMatC_mulVec_ofReal, ha_mv]
    ext i
    simp [aℂ]
  rw [gaugeTransferResidual_zero_left hN hℓ hs hγ hκb hρb, ← hvb_sq]
  dsimp only [borderedLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Matrix.mulVec_add, haℂ_mv]
  have hlam : (lam : ℂ) = μ₀ ^ 2 / (vb : ℂ) ^ 2 := hmu0_sq.symm
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlam]
  ring

private lemma gaugeTransferResidual_norm_bounds {s γ v κb ρb M τ₁ : ℝ}
    (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb) (hs : 0 < s)
    (hks₁ : τ₁ * M * s / v ≤ 1 / 2)
    (hw₁ : τ₁ ^ 2 * M ^ 2 / (κb / ρb) ≤ (γ * ρb) ^ 2 / 8)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ τ₁) {μ : ℂ} (hμ : ‖μ‖ ≤ M) :
    ‖(τ : ℂ) * μ / (v : ℂ) * (s : ℂ)‖ ≤ 1 / 2 ∧
    ‖(τ : ℂ) ^ 2 * μ ^ 2 / ((κb / ρb : ℝ) : ℂ)‖ ≤ (γ * ρb) ^ 2 / 8 := by
  have hτ₁_nn : 0 ≤ τ₁ := hτ_pos.le.trans hτ_le
  refine ⟨?_, ?_⟩
  · rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hτ_pos, abs_of_pos hv, abs_of_pos hs]
    calc τ * ‖μ‖ / v * s ≤ τ₁ * M / v * s := by gcongr
      _ = τ₁ * M * s / v := by ring
      _ ≤ 1 / 2 := hks₁
  · rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hτ_pos, abs_of_pos (div_pos hκb hρb)]
    calc τ ^ 2 * ‖μ‖ ^ 2 / (κb / ρb) ≤ τ₁ ^ 2 * M ^ 2 / (κb / ρb) := by gcongr
      _ ≤ (γ * ρb) ^ 2 / 8 := hw₁

private noncomputable def quadTerm (vb : ℝ) (μ₀ : ℂ) {N : ℕ} (aℂ : Fin N → ℂ)
    (z : ℂ × (Fin N → ℂ)) : Fin N → ℂ :=
  (z.1 ^ 2 / (vb : ℂ) ^ 2) • aℂ + (((2 * μ₀ * z.1 + z.1 ^ 2) / (vb : ℂ) ^ 2) • z.2)

private lemma norm_quadTerm_sub_le {N : ℕ} {vb r : ℝ} (hvb : 0 < vb) (hr_le : r ≤ 1)
    {μ₀ : ℂ} {aℂ : Fin N → ℂ} {z₁ z₂ : ℂ × (Fin N → ℂ)}
    (hz₁ : ‖z₁‖ ≤ r) (hz₂ : ‖z₂‖ ≤ r) :
    ‖quadTerm vb μ₀ aℂ z₁ - quadTerm vb μ₀ aℂ z₂‖ ≤
      ((2 * ‖aℂ‖ + 4 * ‖μ₀‖ + 3) / vb ^ 2) * r * ‖z₁ - z₂‖ := by
  have hz₁₁ : ‖z₁.1‖ ≤ r := (le_max_left _ _).trans ((Prod.norm_def z₁).symm.trans_le hz₁)
  have hz₂₁ : ‖z₂.1‖ ≤ r := (le_max_left _ _).trans ((Prod.norm_def z₂).symm.trans_le hz₂)
  have hz₂₂ : ‖z₂.2‖ ≤ r := (le_max_right _ _).trans ((Prod.norm_def z₂).symm.trans_le hz₂)
  have hr_nn : 0 ≤ r := (norm_nonneg z₁.1).trans hz₁₁
  have hd₁ : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ :=
    (le_max_left _ _).trans (Prod.norm_def (z₁ - z₂)).symm.le
  have hd₂ : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ :=
    (le_max_right _ _).trans (Prod.norm_def (z₁ - z₂)).symm.le
  have hvb2_norm : ‖(vb : ℂ) ^ 2‖ = vb ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hvb]
  have hsq_diff : ‖z₁.1 ^ 2 - z₂.1 ^ 2‖ ≤ 2 * r * ‖z₁ - z₂‖ := by
    have hfac : z₁.1 ^ 2 - z₂.1 ^ 2 = (z₁.1 - z₂.1) * (z₁.1 + z₂.1) := by ring
    rw [hfac, norm_mul]
    calc ‖z₁.1 - z₂.1‖ * ‖z₁.1 + z₂.1‖
        ≤ ‖z₁ - z₂‖ * (‖z₁.1‖ + ‖z₂.1‖) := mul_le_mul hd₁ (norm_add_le _ _)
          (norm_nonneg _) (norm_nonneg _)
      _ ≤ ‖z₁ - z₂‖ * (r + r) := by gcongr
      _ = 2 * r * ‖z₁ - z₂‖ := by ring
  have hQ_eq : quadTerm vb μ₀ aℂ z₁ - quadTerm vb μ₀ aℂ z₂ =
      ((z₁.1 ^ 2 - z₂.1 ^ 2) / (vb : ℂ) ^ 2) • aℂ +
      ((2 * μ₀ * z₁.1 + z₁.1 ^ 2) / (vb : ℂ) ^ 2) • (z₁.2 - z₂.2) +
      ((2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)) / (vb : ℂ) ^ 2) • z₂.2 := by
    ext i
    simp only [quadTerm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hQ1 : ‖((z₁.1 ^ 2 - z₂.1 ^ 2) / (vb : ℂ) ^ 2) • aℂ‖ ≤
      (2 * ‖aℂ‖ / vb ^ 2) * r * ‖z₁ - z₂‖ := by
    rw [norm_smul, norm_div, hvb2_norm]
    calc (‖z₁.1 ^ 2 - z₂.1 ^ 2‖ / vb ^ 2) * ‖aℂ‖
        ≤ ((2 * r * ‖z₁ - z₂‖) / vb ^ 2) * ‖aℂ‖ := by gcongr
      _ = (2 * ‖aℂ‖ / vb ^ 2) * r * ‖z₁ - z₂‖ := by ring
  have hQ2 : ‖((2 * μ₀ * z₁.1 + z₁.1 ^ 2) / (vb : ℂ) ^ 2) • (z₁.2 - z₂.2)‖ ≤
      ((2 * ‖μ₀‖ + 1) / vb ^ 2) * r * ‖z₁ - z₂‖ := by
    rw [norm_smul, norm_div, hvb2_norm]
    have hnum : ‖2 * μ₀ * z₁.1 + z₁.1 ^ 2‖ ≤ (2 * ‖μ₀‖ + 1) * r := by
      have hsq : ‖z₁.1‖ ^ 2 ≤ r * 1 := by
        rw [sq]
        exact mul_le_mul hz₁₁ (hz₁₁.trans hr_le) (norm_nonneg _) hr_nn
      calc ‖2 * μ₀ * z₁.1 + z₁.1 ^ 2‖
          ≤ ‖2 * μ₀ * z₁.1‖ + ‖z₁.1 ^ 2‖ := norm_add_le _ _
        _ = 2 * ‖μ₀‖ * ‖z₁.1‖ + ‖z₁.1‖ ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow]
        _ ≤ 2 * ‖μ₀‖ * r + r * 1 := add_le_add (by gcongr) hsq
        _ = (2 * ‖μ₀‖ + 1) * r := by ring
    calc (‖2 * μ₀ * z₁.1 + z₁.1 ^ 2‖ / vb ^ 2) * ‖z₁.2 - z₂.2‖
        ≤ ((2 * ‖μ₀‖ + 1) * r / vb ^ 2) * ‖z₁ - z₂‖ := by gcongr
      _ = ((2 * ‖μ₀‖ + 1) / vb ^ 2) * r * ‖z₁ - z₂‖ := by ring
  have hQ3 : ‖((2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)) / (vb : ℂ) ^ 2) • z₂.2‖ ≤
      ((2 * ‖μ₀‖ + 2) / vb ^ 2) * r * ‖z₁ - z₂‖ := by
    rw [norm_smul, norm_div, hvb2_norm]
    have hnum : ‖2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)‖ ≤
        (2 * ‖μ₀‖ + 2) * ‖z₁ - z₂‖ := by
      calc ‖2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)‖
          ≤ ‖2 * μ₀ * (z₁.1 - z₂.1)‖ + ‖z₁.1 ^ 2 - z₂.1 ^ 2‖ := norm_add_le _ _
        _ ≤ (2 * ‖μ₀‖) * ‖z₁ - z₂‖ + 2 * r * ‖z₁ - z₂‖ := by
            refine add_le_add ?_ hsq_diff
            rw [norm_mul, norm_mul, Complex.norm_ofNat]
            gcongr
        _ ≤ (2 * ‖μ₀‖) * ‖z₁ - z₂‖ + 2 * 1 * ‖z₁ - z₂‖ := by gcongr
        _ = (2 * ‖μ₀‖ + 2) * ‖z₁ - z₂‖ := by ring
    calc (‖2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)‖ / vb ^ 2) * ‖z₂.2‖
        ≤ ((2 * ‖μ₀‖ + 2) * ‖z₁ - z₂‖ / vb ^ 2) * r := by gcongr
      _ = ((2 * ‖μ₀‖ + 2) / vb ^ 2) * r * ‖z₁ - z₂‖ := by ring
  rw [hQ_eq]
  calc ‖((z₁.1 ^ 2 - z₂.1 ^ 2) / (vb : ℂ) ^ 2) • aℂ +
          ((2 * μ₀ * z₁.1 + z₁.1 ^ 2) / (vb : ℂ) ^ 2) • (z₁.2 - z₂.2) +
          ((2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)) / (vb : ℂ) ^ 2) • z₂.2‖
      ≤ ‖((z₁.1 ^ 2 - z₂.1 ^ 2) / (vb : ℂ) ^ 2) • aℂ‖ +
          ‖((2 * μ₀ * z₁.1 + z₁.1 ^ 2) / (vb : ℂ) ^ 2) • (z₁.2 - z₂.2)‖ +
          ‖((2 * μ₀ * (z₁.1 - z₂.1) + (z₁.1 ^ 2 - z₂.1 ^ 2)) / (vb : ℂ) ^ 2) • z₂.2‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (2 * ‖aℂ‖ / vb ^ 2) * r * ‖z₁ - z₂‖ +
          ((2 * ‖μ₀‖ + 1) / vb ^ 2) * r * ‖z₁ - z₂‖ +
          ((2 * ‖μ₀‖ + 2) / vb ^ 2) * r * ‖z₁ - z₂‖ :=
        add_le_add (add_le_add hQ1 hQ2) hQ3
    _ = ((2 * ‖aℂ‖ + 4 * ‖μ₀‖ + 3) / vb ^ 2) * r * ‖z₁ - z₂‖ := by ring

private lemma subwavelengthGaugeAsymptotic_pos {N : ℕ} (hN : 2 ≤ N)
    {ℓ s γ v κb ρb : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v)
    (hκb : 0 < κb) (hρb : 0 < ρb) {lam : ℝ} (hlam : 0 < lam)
    {a : Fin N → ℝ} (ha_ne : a ≠ 0) (ha_mv : gaugeCapMat N (γ * ρb) ℓ s *ᵥ a = lam • a)
    (R : ℝ) (hR : 0 < R) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
        let c := SubwavelengthChain.uniform N ℓ s hℓ hs
        let m : SubwavelengthMedium :=
          ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
            div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ.1,
            hκb, div_pos hρb hδ.1, hρb⟩
        ∃ (ω : ℂ) (u : ℝ → ℂ),
          u ≠ 0 ∧ IsSubwavelengthResonance c m ω u ∧
          ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ C * δ ∧
          ∀ x ∈ Set.Icc (-R) R,
            ‖u x - ∑ j : Fin N, (a j : ℂ) * (exteriorBasis c j x : ℂ)‖ ≤
              C * Real.sqrt δ := by
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ hρb.ne'
  let vb : ℝ := Real.sqrt (κb / ρb)
  have hvb_pos : 0 < vb := Real.sqrt_pos.mpr (div_pos hκb hρb)
  have hvb_sq : vb ^ 2 = κb / ρb := Real.sq_sqrt (div_nonneg hκb.le hρb.le)
  have hvbℂ_ne : (vb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvb_pos.ne'
  let μ₀ : ℂ := ((vb * Real.sqrt lam : ℝ) : ℂ)
  have hμ₀_ne : μ₀ ≠ 0 := by
    dsimp [μ₀]
    exact Complex.ofReal_ne_zero.mpr (mul_pos hvb_pos (Real.sqrt_pos.mpr hlam)).ne'
  have hmu0_sq : μ₀ ^ 2 / (vb : ℂ) ^ 2 = (lam : ℂ) := by
    dsimp [μ₀]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      mul_pow, Real.sq_sqrt hlam.le]
    congr 1
    field_simp [hvb_pos.ne']
  let aℂ : Fin N → ℂ := fun i ↦ (a i : ℂ)
  have haℂ_ne : aℂ ≠ 0 := fun h ↦ ha_ne (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))
  have haℂ_pos : 0 < ‖aℂ‖ := norm_pos_iff.mpr haℂ_ne
  let J := borderedLin N (γ * ρb) ℓ s lam μ₀ (vb : ℂ) a
  have hJ_inj : Function.Injective J :=
    borderedLin_injective hN hγρ hℓ hs hμ₀_ne hvbℂ_ne ha_ne ha_mv
  have hJ_surj : Function.Surjective J := LinearMap.injective_iff_surjective.mp hJ_inj
  let eJc : (ℂ × (Fin N → ℂ)) ≃L[ℂ] (ℂ × (Fin N → ℂ)) :=
    (LinearEquiv.ofBijective J ⟨hJ_inj, hJ_surj⟩).toContinuousLinearEquiv
  let Jinv : (ℂ × (Fin N → ℂ)) →L[ℂ] (ℂ × (Fin N → ℂ)) := eJc.symm.toContinuousLinearMap
  let Binv : ℝ := ‖Jinv‖ + 1
  have hBinv_pos : 0 < Binv := by positivity
  have hJinv_le : ∀ z : ℂ × (Fin N → ℂ), ‖Jinv z‖ ≤ Binv * ‖z‖ := fun z ↦
    (Jinv.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg Jinv])
      (norm_nonneg z))
  let M : ℝ := ‖μ₀‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨τ₁, Bd, Ku, K, hτ₁_pos, _, _, hK_nn, hks₁, hw₁, _, hres_bd⟩ :=
    gaugeTransferResidual_error_bounds N hℓ hs hγ hv hκb hρb hM_nn
  obtain ⟨τ₀, C_u, hτ₀_pos, hCu_nn, hfield_bd⟩ :=
    norm_gaugeTransferField_sub_exteriorBasis_le (by omega : 0 < N)
      hℓ hs hγ hv hκb hρb hM_nn hR
  let R_fp : ℝ := 2 * (Binv * K * ‖aℂ‖) + 1
  have hRfp_pos : 0 < R_fp := by positivity
  let L_Q : ℝ := (2 * ‖aℂ‖ + 4 * ‖μ₀‖ + 3) / vb ^ 2
  have hLQ_nn : 0 ≤ L_Q := by positivity
  let L_tot : ℝ := Binv * (L_Q * R_fp + K * (‖aℂ‖ + 2))
  have hLtot_nn : 0 ≤ L_tot := by positivity
  let τStar : ℝ :=
    min τ₁ (min τ₀ (min (1 / R_fp) (min (‖aℂ‖ / (2 * R_fp)) (1 / (2 * L_tot + 1)))))
  have hτstar_pos : 0 < τStar := by positivity
  let δ₀ : ℝ := τStar ^ 2
  let C : ℝ := max R_fp (C_u * (‖aℂ‖ + 1) + (N : ℝ) * R_fp)
  have hδ₀_pos : 0 < δ₀ := sq_pos_of_ne_zero hτstar_pos.ne'
  have hC_nn : 0 ≤ C := le_max_of_le_left hRfp_pos.le
  refine ⟨δ₀, C, hδ₀_pos, hC_nn, fun δ hδ ↦ ?_⟩
  dsimp only
  let τ : ℝ := Real.sqrt δ
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hδ.1
  have hτ_sq : τ ^ 2 = δ := Real.sq_sqrt hδ.1.le
  have hτ_lt : τ < τStar := by
    by_contra hge
    rw [not_lt] at hge
    have h1 : τStar ^ 2 ≤ τ ^ 2 := by nlinarith [hτstar_pos.le]
    linarith [hδ.2, hτ_sq]
  have hτ_le₁ : τ ≤ τ₁ := hτ_lt.le.trans (min_le_left _ _)
  have hτ_le₀ : τ ≤ τ₀ := hτ_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_leR1 : τ ≤ 1 / R_fp :=
    hτ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_leRa : τ ≤ ‖aℂ‖ / (2 * R_fp) :=
    hτ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hτ_leL : τ ≤ 1 / (2 * L_tot + 1) :=
    hτ_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  let r : ℝ := R_fp * τ
  have hr_pos : 0 < r := mul_pos hRfp_pos hτ_pos
  have hr_le_one : r ≤ 1 := by
    calc r = R_fp * τ := rfl
      _ ≤ R_fp * (1 / R_fp) := mul_le_mul_of_nonneg_left hτ_leR1 hRfp_pos.le
      _ = 1 := mul_one_div_cancel hRfp_pos.ne'
  have hr_le_half : r ≤ ‖aℂ‖ / 2 := by
    calc r = R_fp * τ := rfl
      _ ≤ R_fp * (‖aℂ‖ / (2 * R_fp)) := mul_le_mul_of_nonneg_left hτ_leRa hRfp_pos.le
      _ = ‖aℂ‖ / 2 := by field_simp [hRfp_pos.ne']
  have hLtot_tau : L_tot * τ ≤ 1 / 2 := by
    calc L_tot * τ ≤ L_tot * (1 / (2 * L_tot + 1)) := mul_le_mul_of_nonneg_left hτ_leL hLtot_nn
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) two_pos]
          linarith
  let Q : (ℂ × (Fin N → ℂ)) → Fin N → ℂ := quadTerm vb μ₀ aℂ
  let Rdiff (μ : ℂ) (u : Fin N → ℂ) : Fin N → ℂ :=
    gaugeTransferResidual N ℓ s γ v κb ρb τ μ u -
      gaugeTransferResidual N ℓ s γ v κb ρb 0 μ u
  let nl (z : ℂ × (Fin N → ℂ)) : Fin N → ℂ := -(Q z + Rdiff (μ₀ + z.1) (aℂ + z.2))
  let T (z : ℂ × (Fin N → ℂ)) : ℂ × (Fin N → ℂ) := Jinv ((0 : ℂ), nl z)
  let s_ball : Set (ℂ × (Fin N → ℂ)) := Metric.closedBall 0 r
  have hT0 : ‖T 0‖ ≤ (1 / 2 : ℝ) * r := by
    have hμ₀_le : ‖μ₀‖ ≤ M := by dsimp [M]; linarith
    have hτ_abs : |τ| ≤ τ₁ := by simpa [abs_of_pos hτ_pos] using hτ_le₁
    have hE0 : ‖Rdiff (μ₀ + (0 : ℂ)) (aℂ + 0)‖ ≤ K * τ * ‖aℂ‖ := by
      have hb := (hres_bd (μ₁ := μ₀) (μ₂ := μ₀) aℂ hτ_abs hμ₀_le hμ₀_le).1
      rw [abs_of_pos hτ_pos] at hb
      simpa [Rdiff] using hb
    have hnl0 : ‖nl 0‖ ≤ K * τ * ‖aℂ‖ := by
      simpa [nl, Q, quadTerm, norm_neg] using hE0
    have h0_norm : ‖((0 : ℂ), nl 0)‖ = ‖nl 0‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    calc ‖T 0‖ = ‖Jinv ((0 : ℂ), nl 0)‖ := rfl
      _ ≤ Binv * ‖((0 : ℂ), nl 0)‖ := hJinv_le _
      _ = Binv * ‖nl 0‖ := by rw [h0_norm]
      _ ≤ Binv * (K * τ * ‖aℂ‖) := mul_le_mul_of_nonneg_left hnl0 hBinv_pos.le
      _ = (Binv * K * ‖aℂ‖) * τ := by ring
      _ ≤ (1 / 2 : ℝ) * r := by
          have h1 : 0 ≤ 1 / 2 * τ := by positivity
          calc (Binv * K * ‖aℂ‖) * τ ≤ (Binv * K * ‖aℂ‖ + 1 / 2) * τ := by linarith
            _ = (1 / 2 : ℝ) * r := by dsimp [r, R_fp]; ring
  have hT_lip : ∀ z₁ ∈ s_ball, ∀ z₂ ∈ s_ball, ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    have hz₁_le : ‖z₁‖ ≤ r := by simpa [s_ball] using mem_closedBall_zero_iff.mp hz₁
    have hz₂_le : ‖z₂‖ ≤ r := by simpa [s_ball] using mem_closedBall_zero_iff.mp hz₂
    have hz₁₁ : ‖z₁.1‖ ≤ r := (le_max_left _ _).trans ((Prod.norm_def z₁).symm.trans_le hz₁_le)
    have hz₂₁ : ‖z₂.1‖ ≤ r := (le_max_left _ _).trans ((Prod.norm_def z₂).symm.trans_le hz₂_le)
    have hz₂₂ : ‖z₂.2‖ ≤ r := (le_max_right _ _).trans ((Prod.norm_def z₂).symm.trans_le hz₂_le)
    have hd₁ : ‖z₁.1 - z₂.1‖ ≤ ‖z₁ - z₂‖ :=
      (le_max_left _ _).trans (Prod.norm_def (z₁ - z₂)).symm.le
    have hd₂ : ‖z₁.2 - z₂.2‖ ≤ ‖z₁ - z₂‖ :=
      (le_max_right _ _).trans (Prod.norm_def (z₁ - z₂)).symm.le
    have hμ₁ : ‖μ₀ + z₁.1‖ ≤ M :=
      (norm_add_le _ _).trans (by
        calc ‖μ₀‖ + ‖z₁.1‖ ≤ ‖μ₀‖ + r := add_le_add le_rfl hz₁₁
          _ ≤ ‖μ₀‖ + 1 := add_le_add le_rfl hr_le_one
          _ = M := rfl)
    have hμ₂ : ‖μ₀ + z₂.1‖ ≤ M :=
      (norm_add_le _ _).trans (by
        calc ‖μ₀‖ + ‖z₂.1‖ ≤ ‖μ₀‖ + r := add_le_add le_rfl hz₂₁
          _ ≤ ‖μ₀‖ + 1 := add_le_add le_rfl hr_le_one
          _ = M := rfl)
    have hQ_bd : ‖Q z₁ - Q z₂‖ ≤ L_Q * R_fp * τ * ‖z₁ - z₂‖ := by
      have hqb := norm_quadTerm_sub_le hvb_pos hr_le_one (μ₀ := μ₀) (aℂ := aℂ) hz₁_le hz₂_le
      simpa [Q, L_Q, r, mul_assoc] using hqb
    have hRdiff_split : Rdiff (μ₀ + z₁.1) (aℂ + z₁.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2) =
        Rdiff (μ₀ + z₁.1) (z₁.2 - z₂.2) +
          (Rdiff (μ₀ + z₁.1) (aℂ + z₂.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)) := by
      dsimp [Rdiff]
      simp only [map_add, map_sub]
      abel
    have hτ_abs : |τ| ≤ τ₁ := by simpa [abs_of_pos hτ_pos] using hτ_le₁
    have hRdiff1 : ‖Rdiff (μ₀ + z₁.1) (z₁.2 - z₂.2)‖ ≤ K * τ * ‖z₁ - z₂‖ := by
      have hb := (hres_bd (μ₁ := μ₀ + z₁.1) (μ₂ := μ₀ + z₁.1) (z₁.2 - z₂.2) hτ_abs hμ₁ hμ₁).1
      rw [abs_of_pos hτ_pos] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left hd₂ (mul_nonneg hK_nn hτ_pos.le))
    have hRdiff2 : ‖Rdiff (μ₀ + z₁.1) (aℂ + z₂.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)‖ ≤
        K * (‖aℂ‖ + 1) * τ * ‖z₁ - z₂‖ := by
      have hb := (hres_bd (aℂ + z₂.2) hτ_abs hμ₁ hμ₂).2
      rw [abs_of_pos hτ_pos] at hb
      have hμdiff : ‖(μ₀ + z₁.1) - (μ₀ + z₂.1)‖ ≤ ‖z₁ - z₂‖ := by
        simpa [add_sub_add_left_eq_sub] using hd₁
      have had : ‖aℂ + z₂.2‖ ≤ ‖aℂ‖ + 1 :=
        (norm_add_le _ _).trans (add_le_add le_rfl (hz₂₂.trans hr_le_one))
      calc ‖Rdiff (μ₀ + z₁.1) (aℂ + z₂.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)‖
          ≤ K * τ * ‖(μ₀ + z₁.1) - (μ₀ + z₂.1)‖ * ‖aℂ + z₂.2‖ := hb
        _ ≤ K * τ * ‖z₁ - z₂‖ * (‖aℂ‖ + 1) := by gcongr
        _ = K * (‖aℂ‖ + 1) * τ * ‖z₁ - z₂‖ := by ring
    have hE_bd : ‖Rdiff (μ₀ + z₁.1) (aℂ + z₁.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)‖ ≤
        K * (‖aℂ‖ + 2) * τ * ‖z₁ - z₂‖ := by
      rw [hRdiff_split]
      calc ‖Rdiff (μ₀ + z₁.1) (z₁.2 - z₂.2) +
              (Rdiff (μ₀ + z₁.1) (aℂ + z₂.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2))‖
          ≤ ‖Rdiff (μ₀ + z₁.1) (z₁.2 - z₂.2)‖ +
              ‖Rdiff (μ₀ + z₁.1) (aℂ + z₂.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)‖ := norm_add_le _ _
        _ ≤ K * τ * ‖z₁ - z₂‖ + K * (‖aℂ‖ + 1) * τ * ‖z₁ - z₂‖ := add_le_add hRdiff1 hRdiff2
        _ = K * (‖aℂ‖ + 2) * τ * ‖z₁ - z₂‖ := by ring
    have hnl_bd : ‖nl z₁ - nl z₂‖ ≤ (L_Q * R_fp + K * (‖aℂ‖ + 2)) * τ * ‖z₁ - z₂‖ := by
      have hid : nl z₁ - nl z₂ =
          -((Q z₁ - Q z₂) + (Rdiff (μ₀ + z₁.1) (aℂ + z₁.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2))) := by
        dsimp [nl]; abel
      rw [hid, norm_neg]
      calc ‖(Q z₁ - Q z₂) + (Rdiff (μ₀ + z₁.1) (aℂ + z₁.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2))‖
          ≤ ‖Q z₁ - Q z₂‖ +
              ‖Rdiff (μ₀ + z₁.1) (aℂ + z₁.2) - Rdiff (μ₀ + z₂.1) (aℂ + z₂.2)‖ := norm_add_le _ _
        _ ≤ L_Q * R_fp * τ * ‖z₁ - z₂‖ + K * (‖aℂ‖ + 2) * τ * ‖z₁ - z₂‖ := add_le_add hQ_bd hE_bd
        _ = (L_Q * R_fp + K * (‖aℂ‖ + 2)) * τ * ‖z₁ - z₂‖ := by ring
    have hdiff_norm : ‖((0 : ℂ), nl z₁ - nl z₂)‖ = ‖nl z₁ - nl z₂‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    have hdiff_eq : T z₁ - T z₂ = Jinv ((0 : ℂ), nl z₁ - nl z₂) := by
      dsimp [T]
      rw [← map_sub]
      congr 1
      ext <;> simp
    calc ‖T z₁ - T z₂‖ = ‖Jinv ((0 : ℂ), nl z₁ - nl z₂)‖ := by rw [hdiff_eq]
      _ ≤ Binv * ‖((0 : ℂ), nl z₁ - nl z₂)‖ := hJinv_le _
      _ = Binv * ‖nl z₁ - nl z₂‖ := by rw [hdiff_norm]
      _ ≤ Binv * ((L_Q * R_fp + K * (‖aℂ‖ + 2)) * τ * ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left hnl_bd hBinv_pos.le
      _ = (L_tot * τ) * ‖z₁ - z₂‖ := by dsimp [L_tot]; ring
      _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hLtot_tau (norm_nonneg _)
  have hmaps : MapsTo T s_ball s_ball := fun z hz ↦ by
    have hz_le : ‖z‖ ≤ r := by dsimp only [s_ball] at hz; exact mem_closedBall_zero_iff.mp hz
    dsimp only [s_ball]
    rw [mem_closedBall_zero_iff]
    have h0_mem : (0 : ℂ × (Fin N → ℂ)) ∈ s_ball := Metric.mem_closedBall_self hr_pos.le
    calc ‖T z‖ = ‖T 0 + (T z - T 0)‖ := congrArg norm (by abel)
      _ ≤ ‖T 0‖ + ‖T z - T 0‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * ‖z - 0‖ := add_le_add hT0 (hT_lip z hz 0 h0_mem)
      _ ≤ (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * r := by
          rw [sub_zero]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz_le (by norm_num))
      _ = r := by ring
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T s_ball s_ball) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
    change dist (T z₁.1) (T z₂.1) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist z₁.1 z₂.1
    rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num]
    exact hT_lip z₁.1 z₁.2 z₂.1 z₂.2
  obtain ⟨z, hz_mem, hz_fp, -⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hmaps hcontr (Metric.mem_closedBall_self hr_pos.le)
    (edist_ne_top 0 (T 0))
  set ν : ℂ := z.1
  set y : Fin N → ℂ := z.2
  have hz_norm : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp hz_mem
  have hν_norm : ‖ν‖ ≤ r := (le_max_left _ _).trans ((Prod.norm_def z).symm.trans_le hz_norm)
  have hy_norm : ‖y‖ ≤ r := (le_max_right _ _).trans ((Prod.norm_def z).symm.trans_le hz_norm)
  have hμ_le : ‖μ₀ + ν‖ ≤ M := (norm_add_le _ _).trans <| by
    calc ‖μ₀‖ + ‖ν‖ ≤ ‖μ₀‖ + r := add_le_add le_rfl hν_norm
      _ ≤ ‖μ₀‖ + 1 := add_le_add le_rfl hr_le_one
      _ = M := rfl
  have hJ_eq : J z = ((0 : ℂ), nl z) := by
    have h1 : eJc.symm ((0 : ℂ), nl z) = z := hz_fp
    have h2 : eJc z = eJc (eJc.symm ((0 : ℂ), nl z)) := congrArg eJc h1.symm
    rwa [eJc.apply_symm_apply] at h2
  have hJ2_eq : (J z).2 = nl z := congrArg Prod.snd hJ_eq
  have hres_zero : gaugeTransferResidual N ℓ s γ v κb ρb τ (μ₀ + ν) (aℂ + y) = 0 := by
    have hsplit : gaugeTransferResidual N ℓ s γ v κb ρb τ (μ₀ + ν) (aℂ + y) =
        gaugeTransferResidual N ℓ s γ v κb ρb 0 (μ₀ + ν) (aℂ + y) + Rdiff (μ₀ + ν) (aℂ + y) := by
      dsimp [Rdiff]; abel
    rw [hsplit, gaugeTransferResidual_expand_zero hN hℓ hs hγ hκb hρb ha_mv hmu0_sq ν y]
    change (J z).2 + Q z + Rdiff (μ₀ + ν) (aℂ + y) = 0
    rw [hJ2_eq]
    dsimp [nl, ν, y]
    abel
  let uL : Fin N → ℂ := aℂ + y
  have huL_ne : uL ≠ 0 := by
    intro h0
    have hy_neg : y = -aℂ := eq_neg_of_add_eq_zero_right h0
    have ha_le : ‖aℂ‖ ≤ ‖aℂ‖ / 2 := by
      calc ‖aℂ‖ = ‖-aℂ‖ := (norm_neg aℂ).symm
        _ = ‖y‖ := by rw [← hy_neg]
        _ ≤ r := hy_norm
        _ ≤ ‖aℂ‖ / 2 := hr_le_half
    linarith [haℂ_pos]
  have huL_norm : ‖uL‖ ≤ ‖aℂ‖ + 1 :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hy_norm.trans hr_le_one))
  obtain ⟨hks, hw⟩ :=
    gaugeTransferResidual_norm_bounds hv hκb hρb hs hks₁ hw₁ hτ_pos hτ_le₁ hμ_le
  let c := SubwavelengthChain.uniform N ℓ s hℓ hs
  let m : SubwavelengthMedium :=
    ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
      div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) hδ.1,
      hκb, div_pos hρb hδ.1, hρb⟩
  let ω : ℂ := (τ : ℂ) * (μ₀ + ν)
  let u : ℝ → ℂ := gaugeTransferField N ℓ s γ v κb ρb τ (μ₀ + ν) uL
  refine ⟨ω, u, ?_, ?_, ?_, ?_⟩
  · exact gaugeTransferField_ne_zero (by omega : 0 < N) hℓ hs hγρ hκb hρb
      (sinc_ball_bounds hks).2.2 hw huL_ne
  · have hres_raw := isSubwavelengthResonance_gaugeTransferField (by omega : 0 < N)
      hℓ hs hγ hv hκb hρb hτ_pos (sinc_ball_bounds hks).2.2 hw hres_zero
    have hm_eq :
        (⟨v ^ 2 * ρb / τ ^ 2, κb, ρb / τ ^ 2, ρb, γ,
          div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) (sq_pos_of_ne_zero hτ_pos.ne'),
          hκb, div_pos hρb (sq_pos_of_ne_zero hτ_pos.ne'), hρb⟩ : SubwavelengthMedium) = m := by
      congr 1 <;> simp [hτ_sq]
    simpa only [c, hm_eq] using hres_raw
  · have hlead : ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ) = (τ : ℂ) * μ₀ := by
      rw [SubwavelengthMedium.resonatorWaveSpeed_def]
      dsimp [m, μ₀]
      have hsq : Real.sqrt (δ * lam) = τ * Real.sqrt lam := by
        rw [← hτ_sq, Real.sqrt_mul (sq_nonneg τ), Real.sqrt_sq hτ_pos.le]
      rw [hsq]
      push_cast
      ring
    rw [hlead]
    have hdiff : ω - (τ : ℂ) * μ₀ = (τ : ℂ) * ν := by dsimp [ω]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ_pos]
    calc τ * ‖ν‖ ≤ τ * r := mul_le_mul_of_nonneg_left hν_norm hτ_pos.le
      _ = R_fp * τ ^ 2 := by dsimp [r]; ring
      _ = R_fp * δ := by rw [hτ_sq]
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.1.le
  · intro x hx
    have hτ_abs₀ : |τ| ≤ τ₀ := by simpa [abs_of_pos hτ_pos] using hτ_le₀
    have h1 := hfield_bd uL hτ_abs₀ hμ_le x hx
    rw [abs_of_pos hτ_pos] at h1
    have h2 : ‖∑ j : Fin N, y j * (exteriorBasis c j x : ℂ)‖ ≤ (N : ℝ) * R_fp * τ := by
      calc ‖∑ j : Fin N, y j * (exteriorBasis c j x : ℂ)‖
          ≤ ∑ j : Fin N, ‖y j * (exteriorBasis c j x : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin N, (R_fp * τ) * 1 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul ((norm_le_pi_norm y j).trans hy_norm)
              (abs_exteriorBasis_le_one c j x) (abs_nonneg _) (mul_nonneg hRfp_pos.le hτ_pos.le)
        _ = (N : ℝ) * R_fp * τ := by simp; ring
    have hsplit_u : u x - ∑ j : Fin N, (a j : ℂ) * (exteriorBasis c j x : ℂ) =
        (u x - ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ)) +
          ∑ j : Fin N, y j * (exteriorBasis c j x : ℂ) := by
      have hy_sum : ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ) -
          ∑ j : Fin N, (a j : ℂ) * (exteriorBasis c j x : ℂ) =
          ∑ j : Fin N, y j * (exteriorBasis c j x : ℂ) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [uL, aℂ]
        ring
      rw [← hy_sum]
      ring
    rw [hsplit_u]
    calc ‖(u x - ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ)) +
            ∑ j : Fin N, y j * (exteriorBasis c j x : ℂ)‖
        ≤ ‖u x - ∑ j : Fin N, uL j * (exteriorBasis c j x : ℂ)‖ +
            ‖∑ j : Fin N, y j * (exteriorBasis c j x : ℂ)‖ := norm_add_le _ _
      _ ≤ C_u * τ * ‖uL‖ + (N : ℝ) * R_fp * τ := add_le_add h1 h2
      _ ≤ C_u * τ * (‖aℂ‖ + 1) + (N : ℝ) * R_fp * τ := by gcongr
      _ = (C_u * (‖aℂ‖ + 1) + (N : ℝ) * R_fp) * τ := by ring
      _ ≤ C * τ := mul_le_mul_of_nonneg_right (le_max_right _ _) hτ_pos.le

end AsymptoticProof

/-- Full unconditional high-contrast subwavelength resonance asymptotics under standard Lean
axioms: for `2 ≤ N`, `0 < ℓ, s, v, κ_b, ρ_b, R`, `γ ≠ 0`, and any eigenpair `(lam, a)` of the
rescaled gauge capacitance matrix `ODE.gaugeCapMat N (γ * ρ_b) ℓ s` (`a ≠ 0`), there exist `δ₀ > 0`
and `C ≥ 0` such that for every `δ ∈ (0, δ₀)` (with background wave speed `v > 0` held fixed via
`κ = v^2 ρ_b / δ`, `ρ = ρ_b / δ`), there exists a nontrivial subwavelength eigenpair `(ω, u)` of
`ODE.IsSubwavelengthResonance` satisfying `‖ω - v_b √(δ lam)‖ ≤ C δ` and
`‖u(x) - ∑_j a_j V_j(x)‖ ≤ C √δ` uniformly on `[-R, R]`. -/
theorem subwavelengthGaugeAsymptotic
    {N : ℕ} (hN : 2 ≤ N) {ℓ s γ v κb ρb : ℝ}
    (hℓ : 0 < ℓ) (hs : 0 < s) (hγ : γ ≠ 0) (hv : 0 < v) (hκb : 0 < κb) (hρb : 0 < ρb)
    {lam : ℝ} {a : Fin N → ℝ} (ha_ne : a ≠ 0)
    (ha_mv : gaugeCapMat N (γ * ρb) ℓ s *ᵥ a = lam • a)
    (R : ℝ) (hR : 0 < R) :
    ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 ≤ C ∧
      ∀ δ, (hδ : δ ∈ Set.Ioo 0 δ₀) →
        let c := SubwavelengthChain.uniform N ℓ s hℓ hs
        let m : SubwavelengthMedium :=
          ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
            div_pos (mul_pos (sq_pos_of_ne_zero (ne_of_gt hv)) hρb) hδ.1,
            hκb, div_pos hρb hδ.1, hρb⟩
        ∃ (ω : ℂ) (u : ℝ → ℂ),
          u ≠ 0 ∧ IsSubwavelengthResonance c m ω u ∧
          ‖ω - ((m.resonatorWaveSpeed * Real.sqrt (δ * lam) : ℝ) : ℂ)‖ ≤ C * δ ∧
          ∀ x ∈ Set.Icc (-R) R,
            ‖u x - ∑ j : Fin N, (a j : ℂ) * (exteriorBasis c j x : ℂ)‖ ≤
              C * Real.sqrt δ := by
  have hγρ : γ * ρb ≠ 0 := mul_ne_zero hγ hρb.ne'
  have hlam_nn : 0 ≤ lam := gaugeCapMat_eigenvalue_nonneg hN hγρ hℓ hs ha_ne ha_mv
  by_cases hlam0 : lam = 0
  · subst hlam0
    rw [zero_smul] at ha_mv
    obtain ⟨c₀, hc₀⟩ := gaugeCapMat_zero_eigenvector_const hN hγρ hℓ.ne' hs.ne' ha_mv
    have hc₀_ne : c₀ ≠ 0 := by
      intro hc
      apply ha_ne
      ext i
      simp [hc₀, hc]
    refine ⟨1, 0, zero_lt_one, le_rfl, fun δ hδ ↦ ?_⟩
    dsimp only
    let c := SubwavelengthChain.uniform N ℓ s hℓ hs
    let m : SubwavelengthMedium :=
      ⟨v ^ 2 * ρb / δ, κb, ρb / δ, ρb, γ,
        div_pos (mul_pos (sq_pos_of_ne_zero hv.ne') hρb) hδ.1,
        hκb, div_pos hρb hδ.1, hρb⟩
    refine ⟨0, fun _ ↦ (c₀ : ℂ), ?_, ?_, ?_, fun x _ ↦ ?_⟩
    · intro h0
      exact hc₀_ne (Complex.ofReal_eq_zero.mp (congrFun h0 (0 : ℝ)))
    · simpa only [mul_one] using (isSubwavelengthResonance_zero_const_one c m).1.smul (c₀ : ℂ)
    · simp
    · have hsum : ∑ j : Fin N, (a j : ℂ) * (exteriorBasis c j x : ℂ) = (c₀ : ℂ) := by
        have hcomp : ∀ j : Fin N, (a j : ℂ) = (c₀ : ℂ) := fun j ↦ by simp [hc₀]
        simp_rw [hcomp, ← Finset.mul_sum, ← Complex.ofReal_sum,
          sum_exteriorBasis_eq_one c (by omega) x, Complex.ofReal_one, mul_one]
      rw [hsum, sub_self, norm_zero, zero_mul]
  · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
    exact subwavelengthGaugeAsymptotic_pos hN hℓ hs hγ hv hκb hρb hlam_pos ha_ne ha_mv R hR

end PaperLib.Analysis.ODE

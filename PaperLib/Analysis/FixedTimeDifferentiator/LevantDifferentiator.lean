/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.HomogeneousBackstepping
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Levant Arbitrary-Order Sliding-Mode Differentiator Lyapunov Theory

Recursive $C^1$ negative-degree homogeneous Lyapunov construction (Cruz-Zavala & Moreno) and noisy
homogeneous dissipation for Levant's arbitrary-order sliding-mode differentiator in `ODE`:

1. **Negative-degree homogeneous dilation and set-valued error inclusion**
   (`ODE.levantDilate`, `ODE.levantErrorField`, `ODE.mem_levantErrorField_scale_inv`):
   dilation $(\Delta_\rho^{(d)} x)_i = \rho^{d - i} x_i$ (`0 ≤ i < d`), set-valued Levant error
   inclusion driven by measurement noise sample `n_t` and signal disturbance `|d_y| ≤ L`, and exact
   degree-`(-1)` scaling invariance.
2. **Recursive $C^1$ homogeneous Lyapunov construction and noisy perturbation bound**
   (`ODE.exists_levantLyapunov`, `ODE.levant_noiseless_lyapunov_witness`):
   for every order `1 ≤ m` and disturbance bound `0 ≤ L`, induction on dimension via
   `ODE.levantIntegral` constructs positive gains `κ : Fin m → ℝ` with `L < κ ⟨m - 1, _⟩` and a
   globally $C^1$ positive-definite function `V : (Fin m → ℝ) → ℝ` of homogeneity degree `p = 4 m`
   satisfying weighted coordinate bounds and strict negative-degree homogeneous dissipation
   `gradV x w ≤ -c₀ * (V x) ^ ((p - 1) / p)` outside an optimal noise sublevel `C_η * η ^ (p / m)`.

## Main declarations

- `ODE.levantDilate`, `ODE.levantDilate_def`, `ODE.levantDilate_apply`, `ODE.levantDilate_one`,
  `ODE.levantDilate_mul`.
- `ODE.levantErrorField`, `ODE.levantErrorField_def`, `ODE.mem_levantErrorField_iff`,
  `ODE.levantErrorField_nonempty`, `ODE.mem_levantErrorField_scale_inv`.
- `ODE.exists_levantLyapunov`, `ODE.levant_noiseless_lyapunov_witness`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

open PaperLib.ODE

/-! ## 1. Negative-Degree Homogeneous Dilation and Set-Valued Error Inclusion -/

section DilationAndInclusion

/-- Integer-weight homogeneous dilation $(\Delta_\rho^{(d)} x)_i = \rho^{d - i} x_i$ for Levant's
order-`d` differentiator error dynamics on `Fin d → ℝ`. -/
def levantDilate {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  ρ ^ (d - i.val) * x i

theorem levantDilate_def {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    levantDilate ρ x i = ρ ^ (d - i.val) * x i := by rfl

@[simp, grind =]
theorem levantDilate_apply {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    levantDilate ρ x i = ρ ^ (d - i.val) * x i := by rfl

/-- Identity action of `ODE.levantDilate` at `ρ = 1`. -/
@[simp]
theorem levantDilate_one {d : ℕ} (x : Fin d → ℝ) :
    levantDilate 1 x = x := by
  ext i; simp [levantDilate_apply]

/-- Multiplicative semigroup action of `ODE.levantDilate`. -/
theorem levantDilate_mul {d : ℕ} (ρ₁ ρ₂ : ℝ) (x : Fin d → ℝ) :
    levantDilate (ρ₁ * ρ₂) x = levantDilate ρ₁ (levantDilate ρ₂ x) := by
  ext i; simp only [levantDilate_apply, mul_pow, mul_assoc]

@[simp]
private lemma levantDilate_zero_right {d : ℕ} (ρ : ℝ) :
    levantDilate ρ (0 : Fin d → ℝ) = 0 := by
  ext i; simp

private lemma levantDilate_cancel_inv {d : ℕ} {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin d → ℝ) :
    levantDilate ρ (levantDilate ρ⁻¹ x) = x := by
  rw [← levantDilate_mul, mul_inv_cancel₀ hρ, levantDilate_one]

private noncomputable def levantDilateCLM (d : ℕ) (ρ : ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := levantDilate ρ
      map_add' := fun x y ↦ by ext i; simp [levantDilate_apply, mul_add]
      map_smul' := fun c x ↦ by ext i; simp [levantDilate_apply, mul_left_comm] }

@[simp]
private lemma levantDilateCLM_apply {d : ℕ} (ρ : ℝ) (x : Fin d → ℝ) :
    levantDilateCLM d ρ x = levantDilate ρ x := rfl

/-- Set-valued right-hand side of the order-`d` Levant differentiator error inclusion with
top-derivative bound `L`, gains `κ : Fin d → ℝ`, and measurement noise sample `n_t`. -/
noncomputable def levantErrorField (d : ℕ) (L : ℝ) (κ : Fin d → ℝ)
    (n_t : ℝ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {w : Fin d → ℝ | ∀ i : Fin d,
    let e₁ := x ⟨0, i.pos⟩ - n_t
    if h : i.val + 1 < d then
      w i = -κ i * signedRpow (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) e₁ + x ⟨i.val + 1, h⟩
    else
      ∃ s ∈ setValuedSgn e₁, ∃ d_y : ℝ, |d_y| ≤ L ∧ w i = -κ i * s - d_y}

theorem levantErrorField_def (d : ℕ) (L : ℝ) (κ : Fin d → ℝ) (n_t : ℝ) (x : Fin d → ℝ) :
    levantErrorField d L κ n_t x =
      {w : Fin d → ℝ | ∀ i : Fin d,
        let e₁ := x ⟨0, i.pos⟩ - n_t
        if h : i.val + 1 < d then
          w i = -κ i * signedRpow (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) e₁ + x ⟨i.val + 1, h⟩
        else
          ∃ s ∈ setValuedSgn e₁, ∃ d_y : ℝ, |d_y| ≤ L ∧ w i = -κ i * s - d_y} := by rfl

@[simp, grind =]
theorem mem_levantErrorField_iff {d : ℕ} {L : ℝ} {κ : Fin d → ℝ} {n_t : ℝ} {x w : Fin d → ℝ} :
    w ∈ levantErrorField d L κ n_t x ↔
      ∀ i : Fin d,
        let e₁ := x ⟨0, i.pos⟩ - n_t
        if h : i.val + 1 < d then
          w i = -κ i * signedRpow (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) e₁ + x ⟨i.val + 1, h⟩
        else
          ∃ s ∈ setValuedSgn e₁, ∃ d_y : ℝ, |d_y| ≤ L ∧ w i = -κ i * s - d_y := Iff.rfl

/-- Nonemptiness of `ODE.levantErrorField` whenever `0 ≤ L`. -/
theorem levantErrorField_nonempty (d : ℕ) {L : ℝ} (hL : 0 ≤ L) (κ : Fin d → ℝ)
    (n_t : ℝ) (x : Fin d → ℝ) :
    (levantErrorField d L κ n_t x).Nonempty := by
  refine ⟨fun i ↦
    let e₁ := x ⟨0, i.pos⟩ - n_t
    if h : i.val + 1 < d then
      -κ i * signedRpow (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) e₁ + x ⟨i.val + 1, h⟩
    else -κ i * scalarSgn e₁, ?_⟩
  rw [mem_levantErrorField_iff]
  intro i
  by_cases h : i.val + 1 < d
  · simp [h]
  · simp only [dite_eq_right h]
    exact ⟨scalarSgn (x ⟨0, i.pos⟩ - n_t), scalarSgn_mem_setValuedSgn _, 0,
      by simpa using hL, by ring⟩

private lemma mem_setValuedSgn_mul_pos_iff {c u s : ℝ} (hc : 0 < c) :
    s ∈ setValuedSgn (c * u) ↔ s ∈ setValuedSgn u := by
  rw [mem_setValuedSgn_iff, mem_setValuedSgn_iff, abs_mul, abs_of_pos hc, mul_assoc,
    mul_right_inj' hc.ne']

/-- Degree-`(-1)` homogeneous scaling of `ODE.levantErrorField`: if `0 < ρ` and
`w ∈ ODE.levantErrorField d L κ n_t (ODE.levantDilate ρ ξ)`, then
`(fun i ↦ (ρ⁻¹) ^ (d - 1 - i.val) * w i) ∈ ODE.levantErrorField d L κ ((ρ⁻¹) ^ d * n_t) ξ`
and `ODE.levantDilate ρ (fun i ↦ (ρ⁻¹) ^ (d - 1 - i.val) * w i) = ρ • w`. -/
theorem mem_levantErrorField_scale_inv {d : ℕ} {L ρ n_t : ℝ} (hρ : 0 < ρ)
    {κ ξ w : Fin d → ℝ} (hw : w ∈ levantErrorField d L κ n_t (levantDilate ρ ξ)) :
    (fun i : Fin d ↦ (ρ⁻¹) ^ (d - 1 - i.val) * w i) ∈
        levantErrorField d L κ ((ρ⁻¹) ^ d * n_t) ξ ∧
      levantDilate ρ (fun i : Fin d ↦ (ρ⁻¹) ^ (d - 1 - i.val) * w i) = ρ • w := by
  constructor
  · rw [mem_levantErrorField_iff] at hw ⊢
    intro i
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr i.pos
    have hρd_pos : 0 < ρ ^ d := pow_pos hρ d
    have he1 : levantDilate ρ ξ ⟨0, i.pos⟩ - n_t =
        ρ ^ d * (ξ ⟨0, i.pos⟩ - (ρ⁻¹) ^ d * n_t) := by
      rw [levantDilate_apply, Nat.sub_zero, mul_sub, ← mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hρ.ne', one_pow, one_mul]
    have hwi := hw i
    dsimp only at hwi ⊢
    rw [he1] at hwi
    by_cases h : i.val + 1 < d
    · simp only [dite_eq_left h] at hwi ⊢
      have hsub_eq : d - (i.val + 1) = d - 1 - i.val := by omega
      have hpow_sr : (ρ ^ d) ^ (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) =
          ρ ^ (d - 1 - i.val) := by
        rw [← Real.rpow_natCast ρ d, ← Real.rpow_mul hρ.le,
          mul_div_cancel₀ _ hd_pos.ne', hsub_eq, Real.rpow_natCast]
      rw [hwi, levantDilate_apply, signedRpow_mul_pos _ hρd_pos, hpow_sr]
      simp only [hsub_eq]
      have hcancel : (ρ⁻¹) ^ (d - 1 - i.val) * ρ ^ (d - 1 - i.val) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
      calc (ρ⁻¹) ^ (d - 1 - i.val) *
              (-κ i * (ρ ^ (d - 1 - i.val) *
                signedRpow (((d - 1 - i.val : ℕ) : ℝ) / (d : ℝ))
                  (ξ ⟨0, i.pos⟩ - (ρ⁻¹) ^ d * n_t)) +
                ρ ^ (d - 1 - i.val) * ξ ⟨i.val + 1, h⟩)
          = ((ρ⁻¹) ^ (d - 1 - i.val) * ρ ^ (d - 1 - i.val)) *
              (-κ i * signedRpow (((d - 1 - i.val : ℕ) : ℝ) / (d : ℝ))
                (ξ ⟨0, i.pos⟩ - (ρ⁻¹) ^ d * n_t) + ξ ⟨i.val + 1, h⟩) := by ring
        _ = -κ i * signedRpow (((d - 1 - i.val : ℕ) : ℝ) / (d : ℝ))
              (ξ ⟨0, i.pos⟩ - (ρ⁻¹) ^ d * n_t) + ξ ⟨i.val + 1, h⟩ := by rw [hcancel, one_mul]
    · simp only [dite_eq_right h] at hwi ⊢
      obtain ⟨s, hs_mem, d_y, hdy, hwi_eq⟩ := hwi
      have hi_eq : d - 1 - i.val = 0 := by have := i.isLt; omega
      rw [mem_setValuedSgn_mul_pos_iff hρd_pos] at hs_mem
      exact ⟨s, hs_mem, d_y, hdy, by rw [hi_eq, pow_zero, one_mul, hwi_eq]⟩
  · ext i
    rw [levantDilate_apply, Pi.smul_apply, smul_eq_mul]
    have hexp : d - i.val = (d - 1 - i.val) + 1 := by have := i.isLt; omega
    rw [hexp, pow_succ', mul_assoc, ← mul_assoc (ρ ^ (d - 1 - i.val)),
      ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul]

private lemma exists_delta_levantErrorField_le_half_neg
    {d : ℕ} (hd : 1 ≤ d) {L : ℝ} {κ : Fin d → ℝ}
    {S : Set ((Fin d → ℝ) × ℝ)} (hS : IsCompact S)
    {Φ : (Fin d → ℝ) → ℝ → (Fin d → ℝ) → ℝ}
    (hΦ_cont : Continuous (fun p : (Fin d → ℝ) × ℝ × (Fin d → ℝ) ↦ Φ p.1 p.2.1 p.2.2))
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hzero : ∀ y : Fin d → ℝ, (y, 0) ∈ S →
      ∀ w ∈ levantErrorField d L κ 0 y, Φ y 0 w ≤ -c₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (y : Fin d → ℝ) (ν : ℝ),
      (y, ν) ∈ S → |ν| ≤ δ →
      ∀ w ∈ levantErrorField d L κ ν y, Φ y ν w ≤ -(c₀ / 2) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let mkVec : (Fin d → ℝ) → ℝ → ℝ → ℝ → Fin d → ℝ := fun y ν s d_y i ↦
    if h : i.val + 1 < d then
      -κ i * signedRpow (((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ)) (y ⟨0, i.pos⟩ - ν) +
        y ⟨i.val + 1, h⟩
    else -κ i * s - d_y
  have hmk_cont : Continuous
      (fun q : ((Fin d → ℝ) × ℝ) × (ℝ × ℝ) ↦ mkVec q.1.1 q.1.2 q.2.1 q.2.2) := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i.val + 1 < d
    · simp only [mkVec, dite_eq_left h]
      have hexp_pos : 0 < ((d - (i.val + 1) : ℕ) : ℝ) / (d : ℝ) :=
        div_pos (Nat.cast_pos.mpr (by omega)) hd_pos
      exact (continuous_const.mul ((continuous_signedRpow hexp_pos).comp
        (((continuous_apply (⟨0, i.pos⟩ : Fin d)).comp
          (continuous_fst.comp continuous_fst)).sub
          (continuous_snd.comp continuous_fst)))).add
        ((continuous_apply (⟨i.val + 1, h⟩ : Fin d)).comp (continuous_fst.comp continuous_fst))
    · simp only [mkVec, dite_eq_right h]
      exact (continuous_const.mul (continuous_fst.comp continuous_snd)).sub
        (continuous_snd.comp continuous_snd)
  by_contra hnot
  push Not at hnot
  have hex_seq : ∀ n : ℕ, ∃ q : ((Fin d → ℝ) × ℝ) × (ℝ × ℝ),
      q ∈ S ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-L) L) ∧
      |q.1.2| ≤ ((n : ℝ) + 1)⁻¹ ∧
      q.2.1 ∈ setValuedSgn (q.1.1 ⟨0, hd⟩ - q.1.2) ∧
      -(c₀ / 2) < Φ q.1.1 q.1.2 (mkVec q.1.1 q.1.2 q.2.1 q.2.2) := fun n ↦ by
    obtain ⟨y, ν, hyS, hν_le, w, hw_mem, hΦ_gt⟩ :=
      hnot (((n : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
    let i_last : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
    have hw_last := (mem_levantErrorField_iff.mp hw_mem) i_last
    dsimp only [i_last] at hw_last
    simp only [Nat.sub_add_cancel hd, lt_self_iff_false, dite_false] at hw_last
    obtain ⟨s, hs_sgn, d_y, hdy_abs, hw_last_eq⟩ := hw_last
    have hw_eq : w = mkVec y ν s d_y := by
      ext i
      have hwi := (mem_levantErrorField_iff.mp hw_mem) i
      dsimp only at hwi
      by_cases h : i.val + 1 < d
      · simp only [dite_eq_left h, mkVec] at hwi ⊢; exact hwi
      · simp only [mkVec, dite_eq_right h]
        have hi_eq : i = i_last := Fin.ext (by dsimp only [i_last]; have := i.isLt; omega)
        rw [hi_eq]; exact hw_last_eq
    rw [hw_eq] at hΦ_gt
    exact ⟨((y, ν), (s, d_y)),
      ⟨hyS, abs_le.mp (mem_setValuedSgn_iff.mp hs_sgn).1, abs_le.mp hdy_abs⟩,
      hν_le, hs_sgn, hΦ_gt⟩
  let qSeq : ℕ → ((Fin d → ℝ) × ℝ) × (ℝ × ℝ) := fun n ↦ (hex_seq n).choose
  have hK : IsCompact (S ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-L) L)) :=
    hS.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨qLim, hqLim_mem, φ, hφ, hq_tendsto⟩ :=
    hK.tendsto_subseq (x := qSeq) fun n ↦ (hex_seq n).choose_spec.1
  rcases qLim with ⟨⟨yLim, νLim⟩, ⟨sLim, dyLim⟩⟩
  have hν_tendsto : Tendsto (fun k ↦ (qSeq (φ k)).1.2) atTop (𝓝 νLim) :=
    ((continuous_snd.comp continuous_fst).continuousAt.tendsto).comp hq_tendsto
  have hν_zero : Tendsto (fun k ↦ (qSeq (φ k)).1.2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹)
      (Eventually.of_forall fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]; exact (hex_seq (φ k)).choose_spec.2.1
    · exact tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hνLim_eq : νLim = 0 := tendsto_nhds_unique hν_tendsto hν_zero
  subst hνLim_eq
  have hyLim_S : (yLim, 0) ∈ S := hqLim_mem.1
  have hsLim_abs : |sLim| ≤ 1 := abs_le.mpr hqLim_mem.2.1
  have hdyLim_abs : |dyLim| ≤ L := abs_le.mpr hqLim_mem.2.2
  have hsLim_sgn : sLim ∈ setValuedSgn (yLim ⟨0, hd⟩ - 0) := by
    rw [mem_setValuedSgn_iff]
    refine ⟨hsLim_abs, ?_⟩
    let argFun : ((Fin d → ℝ) × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ q.1.1 ⟨0, hd⟩ - q.1.2
    have harg_cont : Continuous argFun :=
      ((continuous_apply (⟨0, hd⟩ : Fin d)).comp (continuous_fst.comp continuous_fst)).sub
        (continuous_snd.comp continuous_fst)
    have harg_lim : Tendsto (fun k ↦ argFun (qSeq (φ k))) atTop (𝓝 (yLim ⟨0, hd⟩ - 0)) :=
      harg_cont.continuousAt.tendsto.comp hq_tendsto
    have hs_lim : Tendsto (fun k ↦ (qSeq (φ k)).2.1) atTop (𝓝 sLim) :=
      ((continuous_fst.comp continuous_snd).continuousAt.tendsto).comp hq_tendsto
    have hprod_eq : ∀ k : ℕ, argFun (qSeq (φ k)) * (qSeq (φ k)).2.1 = |argFun (qSeq (φ k))| :=
      fun k ↦ (mem_setValuedSgn_iff.mp (hex_seq (φ k)).choose_spec.2.2.1).2
    exact tendsto_nhds_unique ((harg_lim.mul hs_lim).congr hprod_eq) harg_lim.abs
  have hwLim_mem : mkVec yLim 0 sLim dyLim ∈ levantErrorField d L κ 0 yLim := by
    rw [mem_levantErrorField_iff]; intro i
    have h0eq : (⟨0, i.pos⟩ : Fin d) = ⟨0, hd⟩ := rfl
    by_cases h : i.val + 1 < d
    · simp [mkVec, h]
    · simp only [mkVec, dite_eq_right h, h0eq]
      exact ⟨sLim, hsLim_sgn, dyLim, hdyLim_abs, rfl⟩
  let evalΦ : ((Fin d → ℝ) × ℝ) × (ℝ × ℝ) → ℝ :=
    fun q ↦ Φ q.1.1 q.1.2 (mkVec q.1.1 q.1.2 q.2.1 q.2.2)
  have heval_cont : Continuous evalΦ :=
    hΦ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk hmk_cont))
  have hΦ_lim : Tendsto (fun k ↦ evalΦ (qSeq (φ k))) atTop
      (𝓝 (Φ yLim 0 (mkVec yLim 0 sLim dyLim))) :=
    heval_cont.continuousAt.tendsto.comp hq_tendsto
  have hge : -(c₀ / 2) ≤ Φ yLim 0 (mkVec yLim 0 sLim dyLim) :=
    ge_of_tendsto hΦ_lim (Eventually.of_forall fun k ↦ (hex_seq (φ k)).choose_spec.2.2.2.le)
  have hle : Φ yLim 0 (mkVec yLim 0 sLim dyLim) ≤ -c₀ :=
    hzero yLim hyLim_S _ hwLim_mem
  linarith

end DilationAndInclusion

/-! ## 2. Recursive $C^1$ Homogeneous Lyapunov Construction and Noisy Dissipation -/

section RecursiveLyapunov

private lemma fderiv_levantDilate_eq {d p : ℕ} {V : (Fin d → ℝ) → ℝ}
    {gradV : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ}
    (hV_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin d → ℝ, V (levantDilate ρ x) = ρ ^ p * V x)
    (hV_fderiv : ∀ x : Fin d → ℝ, HasFDerivAt V (gradV x) x)
    {ρ : ℝ} (hρ : 0 < ρ) (ξ v : Fin d → ℝ) :
    gradV (levantDilate ρ ξ) (levantDilate ρ v) = ρ ^ p * gradV ξ v := by
  have hd1 : HasFDerivAt (fun x ↦ V (levantDilate ρ x))
      ((gradV (levantDilate ρ ξ)).comp (levantDilateCLM d ρ)) ξ := by
    change HasFDerivAt (V ∘ levantDilateCLM d ρ) _ ξ
    exact (hV_fderiv (levantDilate ρ ξ)).comp ξ (levantDilateCLM d ρ).hasFDerivAt
  have hd2 : HasFDerivAt (fun x ↦ ρ ^ p * V x) (ρ ^ p • gradV ξ) ξ :=
    (hV_fderiv ξ).const_mul (ρ ^ p)
  have heq : (gradV (levantDilate ρ ξ)).comp (levantDilateCLM d ρ) = ρ ^ p • gradV ξ :=
    (hd1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hV_hom hρ x).symm)).unique hd2
  simpa only [ContinuousLinearMap.comp_apply, levantDilateCLM_apply, smul_apply, smul_eq_mul]
    using congrArg (fun L : (Fin d → ℝ) →L[ℝ] ℝ ↦ L v) heq

private lemma coord_bound_of_unit_sphere {d p : ℕ} (hp : 1 ≤ p) {V : (Fin d → ℝ) → ℝ}
    (hV0 : V 0 = 0) (hV_pos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < V x)
    (hV_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin d → ℝ, V (levantDilate ρ x) = ρ ^ p * V x)
    {B : ℝ} (hB : 0 < B)
    (hunit : ∀ ξ : Fin d → ℝ, V ξ = 1 → ∀ i : Fin d, |ξ i| ≤ B)
    (x : Fin d → ℝ) (i : Fin d) :
    |x i| ≤ B * (V x) ^ (((d - i.val : ℕ) : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hV0, Pi.zero_apply, abs_zero]
    exact mul_nonneg hB.le (Real.rpow_nonneg le_rfl _)
  · have hv_pos : 0 < V x := hV_pos x hx
    set ρ : ℝ := (V x) ^ (1 / (p : ℝ))
    have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hv_pos _
    have hρ_pow : ρ ^ p = V x := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hv_pos.le, one_div_mul_cancel hp_pos.ne',
        Real.rpow_one]
    let ξ : Fin d → ℝ := levantDilate ρ⁻¹ x
    have hVξ : V ξ = 1 := by
      have h1 := hV_hom (inv_pos.mpr hρ_pos) x
      rw [inv_pow, hρ_pow] at h1
      exact h1.trans (inv_mul_cancel₀ hv_pos.ne')
    have hξi : |ξ i| ≤ B := hunit ξ hVξ i
    have hxi : x i = ρ ^ (d - i.val) * ξ i := by
      have hc := congrFun (levantDilate_cancel_inv hρ_pos.ne' x) i
      rw [levantDilate_apply] at hc; exact hc.symm
    have hρ_di : ρ ^ (d - i.val) = (V x) ^ (((d - i.val : ℕ) : ℝ) / (p : ℝ)) := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast _ (d - i.val), ← Real.rpow_mul hv_pos.le, one_div_mul_eq_div]
    rw [hxi, abs_mul, abs_of_pos (pow_pos hρ_pos _), hρ_di, mul_comm]
    exact mul_le_mul_of_nonneg_right hξi (Real.rpow_nonneg hv_pos.le _)

private lemma exists_levant_step_gain {m' q : ℕ} (hm' : 1 ≤ m') (hq : 2 * (m' + 1) ≤ q)
    {L : ℝ} (hL : 0 ≤ L)
    {κ' : Fin m' → ℝ} {V' : (Fin m' → ℝ) → ℝ}
    {gradV' : (Fin m' → ℝ) → (Fin m' → ℝ) →L[ℝ] ℝ} {c' Ccoord' : ℝ}
    (hc' : 0 < c') (hCcoord' : 0 < Ccoord')
    (hV'_nn : ∀ y, 0 ≤ V' y)
    (hV'_coord : ∀ (y : Fin m' → ℝ) (j : Fin m'),
      |y j| ≤ Ccoord' * (V' y) ^ (((m' - j.val : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ)))
    (hV'_fderiv : ∀ y : Fin m' → ℝ, HasFDerivAt V' (gradV' y) y)
    (hgradV'_cont : Continuous (fun r : (Fin m' → ℝ) × (Fin m' → ℝ) ↦ gradV' r.1 r.2))
    (hdiss' : ∀ y : Fin m' → ℝ, V' y = 1 →
      ∀ w' ∈ levantErrorField m' L κ' 0 y, gradV' y w' ≤ -c') :
    let d : ℕ := m' + 1
    let p : ℕ := 2 * q
    let μ : ℝ := (d : ℝ) / (m' : ℝ)
    let ν : ℝ := ((p - d : ℕ) : ℝ) / (m' : ℝ)
    ∃ (B_Sd κ₀ : ℝ), 0 < B_Sd ∧ 1 < κ₀ ∧
      (∀ (y : Fin m' → ℝ) (ν_s : ℝ),
        levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - ν_s)) (y ⟨0, hm'⟩) + V' y = 1 →
        ‖y‖ ≤ Ccoord' ∧ |ν_s| ≤ B_Sd) ∧
      (∀ (y : Fin m' → ℝ) (σ_tilde : ℝ) (w' : Fin m' → ℝ),
        levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde))) (y ⟨0, hm'⟩) + V' y = 1 →
        w' ∈ levantErrorField m' L κ' (-σ_tilde) y →
        -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) +
          (levantIntegralDerivB μ ν (signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde))) (y ⟨0, hm'⟩) *
            w' ⟨0, hm'⟩ + gradV' y w') ≤ -(c' / 2)) := by
  classical
  intro d p μ ν
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hμ : 1 < μ := by
    dsimp only [μ, d]; rw [one_lt_div hm'_pos]; push_cast; linarith
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hν : 2 < ν := by
    dsimp only [ν]; rw [lt_div_iff₀ hm'_pos]
    have hpd : 3 * m' < p - d := by dsimp only [p, d] at *; omega
    have hcast : (3 : ℝ) * (m' : ℝ) < ((p - d : ℕ) : ℝ) := by exact_mod_cast hpd
    linarith
  have hV'_cont : Continuous V' :=
    continuous_iff_continuousAt.mpr fun y ↦ (hV'_fderiv y).continuousAt
  let S_d : Set ((Fin m' → ℝ) × ℝ) :=
    {r | levantIntegral μ ν (signedRpow μ (r.1 ⟨0, hm'⟩ - r.2)) (r.1 ⟨0, hm'⟩) + V' r.1 = 1}
  have hI_cont : Continuous (fun q : ℝ × ℝ ↦ levantIntegral μ ν q.1 q.2) :=
    continuous_iff_continuousAt.mpr fun ⟨y₀, b₀⟩ ↦
      (hasFDerivAt_levantIntegral hμ hν y₀ b₀).continuousAt
  have hSd_closed : IsClosed S_d := isClosed_eq
    ((hI_cont.comp (((continuous_signedRpow hμ0).comp
      (((continuous_apply (⟨0, hm'⟩ : Fin m')).comp continuous_fst).sub continuous_snd)).prodMk
      ((continuous_apply (⟨0, hm'⟩ : Fin m')).comp continuous_fst))).add
      (hV'_cont.comp continuous_fst))
    continuous_const
  obtain ⟨B_Sd, hBSd_def⟩ : ∃ x : ℝ, x = 2 * Ccoord' + 3 := ⟨_, rfl⟩
  have hBSd_pos : 0 < B_Sd := by rw [hBSd_def]; positivity
  have hSd_bdd : ∀ r ∈ S_d, ‖r.1‖ ≤ Ccoord' ∧ |r.2| ≤ B_Sd := by
    rintro ⟨y, ν_s⟩ hr
    have hI_nn : 0 ≤ levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - ν_s)) (y ⟨0, hm'⟩) :=
      (levantIntegral_nonneg_and_pos hμ hν _ _).1
    have hVy_le1 : V' y ≤ 1 := by change _ + V' y = 1 at hr; linarith
    have hI_le1 : levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - ν_s)) (y ⟨0, hm'⟩) ≤ 1 := by
      change _ + V' y = 1 at hr; linarith [hV'_nn y]
    have hy_norm : ‖y‖ ≤ Ccoord' := by
      refine (pi_norm_le_iff_of_nonneg hCcoord'.le).mpr fun j ↦ ?_
      rw [Real.norm_eq_abs]
      refine (hV'_coord y j).trans ?_
      exact mul_le_of_le_one_right hCcoord'.le
        (Real.rpow_le_one (hV'_nn y) hVy_le1 (by positivity))
    have hy0_abs : |y ⟨0, hm'⟩| ≤ Ccoord' :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm y ⟨0, hm'⟩).trans hy_norm
    have hν_le : |ν_s| ≤ B_Sd := by
      by_contra hgt; push Not at hgt
      have hgt' : 2 * Ccoord' + 3 ≤ |-ν_s| := by rw [abs_neg]; rw [hBSd_def] at hgt; linarith
      have hI_gt := gt_one_levantIntegral_of_abs_sigma_ge hμ hν hy0_abs hgt'
      rw [sub_eq_add_neg] at hI_le1
      linarith
    exact ⟨hy_norm, hν_le⟩
  have hSd_compact : IsCompact S_d :=
    (isCompact_closedBall (0 : (Fin m' → ℝ) × ℝ) B_Sd).of_isClosed_subset hSd_closed fun r hr ↦ by
      rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
      obtain ⟨h1, h2⟩ := hSd_bdd r hr
      exact max_le (h1.trans (by rw [hBSd_def]; linarith)) h2
  let Φ : (Fin m' → ℝ) → ℝ → (Fin m' → ℝ) → ℝ := fun y ν_s w' ↦
    levantIntegralDerivB μ ν (signedRpow μ (y ⟨0, hm'⟩ - ν_s)) (y ⟨0, hm'⟩) * w' ⟨0, hm'⟩ +
      gradV' y w'
  have hΦ_cont : Continuous (fun q : (Fin m' → ℝ) × ℝ × (Fin m' → ℝ) ↦ Φ q.1 q.2.1 q.2.2) := by
    have h1 : Continuous (fun q : (Fin m' → ℝ) × ℝ × (Fin m' → ℝ) ↦
        levantIntegralDerivB μ ν (signedRpow μ (q.1 ⟨0, hm'⟩ - q.2.1)) (q.1 ⟨0, hm'⟩)) :=
      (continuous_levantIntegralDerivB hμ hν).comp
        (((continuous_signedRpow hμ0).comp
          (((continuous_apply (⟨0, hm'⟩ : Fin m')).comp continuous_fst).sub
            (continuous_fst.comp continuous_snd))).prodMk
          ((continuous_apply (⟨0, hm'⟩ : Fin m')).comp continuous_fst))
    exact (h1.mul ((continuous_apply (⟨0, hm'⟩ : Fin m')).comp
        (continuous_snd.comp continuous_snd))).add
      (hgradV'_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hΦ_zero : ∀ y : Fin m' → ℝ, (y, 0) ∈ S_d →
      ∀ w' ∈ levantErrorField m' L κ' 0 y, Φ y 0 w' ≤ -c' := by
    intro y hyS w' hw'
    have hI0 : levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - 0)) (y ⟨0, hm'⟩) = 0 := by
      rw [sub_zero, levantIntegral_def, intervalIntegral.integral_same]
    have hVy1 : V' y = 1 := by change _ + V' y = 1 at hyS; linarith
    have hIb0 : levantIntegralDerivB μ ν (signedRpow μ (y ⟨0, hm'⟩ - 0)) (y ⟨0, hm'⟩) = 0 := by
      rw [sub_zero, levantIntegralDerivB_def, intervalIntegral.integral_same]
    dsimp only [Φ]
    rw [hIb0, zero_mul, zero_add]
    exact hdiss' y hVy1 w' hw'
  obtain ⟨δ_d, hδ_d_pos, hδ_d⟩ :=
    exists_delta_levantErrorField_le_half_neg hm' hSd_compact hΦ_cont hc' hΦ_zero
  obtain ⟨R_w, hRw_def⟩ :
      ∃ x : ℝ, x = L + Ccoord' + ∑ j : Fin m', |κ' j| * (Ccoord' + B_Sd + 1) := ⟨_, rfl⟩
  have hRw_nn : 0 ≤ R_w := by
    rw [hRw_def]
    exact add_nonneg (add_nonneg hL hCcoord'.le)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (by positivity))
  have hCB_ge1 : 1 ≤ Ccoord' + B_Sd + 1 := by linarith
  have hw'_ball : ∀ (y : Fin m' → ℝ) (ν_s : ℝ), (y, ν_s) ∈ S_d →
      ∀ w' ∈ levantErrorField m' L κ' ν_s y, w' ∈ closedBall (0 : Fin m' → ℝ) R_w := by
    intro y ν_s hyS w' hw'
    obtain ⟨hy_norm, hν_le⟩ := hSd_bdd (y, ν_s) hyS
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hRw_nn).mpr fun j ↦ ?_
    rw [Real.norm_eq_abs]
    have hwj := (mem_levantErrorField_iff.mp hw') j
    dsimp only at hwj
    by_cases hj : j.val + 1 < m'
    · simp only [dite_eq_left hj] at hwj
      rw [hwj]
      set qj : ℝ := ((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)
      have hqj_pos : 0 < qj := div_pos (Nat.cast_pos.mpr (by omega)) hm'_pos
      have hqj_le1 : qj ≤ 1 := (div_le_one hm'_pos).mpr (Nat.cast_le.mpr (by omega))
      have harg_le : |y ⟨0, j.pos⟩ - ν_s| ≤ Ccoord' + B_Sd + 1 := by
        have h1 := abs_add_le (y ⟨0, j.pos⟩) (-ν_s)
        rw [← sub_eq_add_neg, abs_neg] at h1
        have hy0 : |y ⟨0, j.pos⟩| ≤ Ccoord' :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm y ⟨0, j.pos⟩).trans hy_norm
        linarith
      have hpow_le : |y ⟨0, j.pos⟩ - ν_s| ^ qj ≤ Ccoord' + B_Sd + 1 := by
        rcases le_or_gt |y ⟨0, j.pos⟩ - ν_s| 1 with hle1 | hgt1
        · exact (Real.rpow_le_one (abs_nonneg _) hle1 hqj_pos.le).trans hCB_ge1
        · exact (Real.rpow_le_rpow_of_exponent_le hgt1.le hqj_le1).trans
            (by rw [Real.rpow_one]; exact harg_le)
      have hsum_j : |κ' j| * (Ccoord' + B_Sd + 1) ≤
          ∑ l : Fin m', |κ' l| * (Ccoord' + B_Sd + 1) :=
        Finset.single_le_sum (f := fun l : Fin m' ↦ |κ' l| * (Ccoord' + B_Sd + 1))
          (fun l _ ↦ mul_nonneg (abs_nonneg _) (by positivity)) (Finset.mem_univ j)
      have htri := abs_add_le (-κ' j * signedRpow qj (y ⟨0, j.pos⟩ - ν_s)) (y ⟨j.val + 1, hj⟩)
      rw [abs_mul, abs_neg, abs_signedRpow hqj_pos] at htri
      have hysucc : |y ⟨j.val + 1, hj⟩| ≤ Ccoord' :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm y ⟨j.val + 1, hj⟩).trans hy_norm
      have hkj_le := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg (κ' j))
      rw [hRw_def]; linarith
    · simp only [dite_eq_right hj] at hwj
      obtain ⟨s, hs_sgn, d_y, hdy, hwj_eq⟩ := hwj
      rw [hwj_eq]
      have htri := abs_add_le (-κ' j * s) (-d_y)
      rw [← sub_eq_add_neg, abs_neg, abs_mul, abs_neg] at htri
      have hs1 : |s| ≤ 1 := (mem_setValuedSgn_iff.mp hs_sgn).1
      have hkj_le : |κ' j| * |s| ≤ |κ' j| * (Ccoord' + B_Sd + 1) :=
        mul_le_mul_of_nonneg_left (hs1.trans hCB_ge1) (abs_nonneg _)
      have hsum_j : |κ' j| * (Ccoord' + B_Sd + 1) ≤
          ∑ l : Fin m', |κ' l| * (Ccoord' + B_Sd + 1) :=
        Finset.single_le_sum (f := fun l : Fin m' ↦ |κ' l| * (Ccoord' + B_Sd + 1))
          (fun l _ ↦ mul_nonneg (abs_nonneg _) (by positivity)) (Finset.mem_univ j)
      rw [hRw_def]; linarith
  obtain ⟨M_Φ_raw, hM_Φ_raw⟩ :=
    (hSd_compact.prod (isCompact_closedBall (0 : Fin m' → ℝ) R_w)).exists_bound_of_continuousOn
      (show Continuous (fun q : ((Fin m' → ℝ) × ℝ) × (Fin m' → ℝ) ↦ Φ q.1.1 q.1.2 q.2) from
        hΦ_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).continuousOn
  obtain ⟨M_Φ, hM_Φ_def⟩ : ∃ x : ℝ, x = max 0 M_Φ_raw := ⟨_, rfl⟩
  have hM_Φ_nn : 0 ≤ M_Φ := by rw [hM_Φ_def]; exact le_max_left _ _
  have hM_Φ_ge : M_Φ_raw ≤ M_Φ := by rw [hM_Φ_def]; exact le_max_right _ _
  obtain ⟨κ₀, hκ₀_def⟩ : ∃ x : ℝ, x = ((M_Φ + c' / 2) / δ_d ^ (ν + 1)) ^ (1 / μ) + 1 := ⟨_, rfl⟩
  have hκ₀_gt1 : 1 < κ₀ := by
    rw [hκ₀_def]
    have hpos_r : 0 < ((M_Φ + c' / 2) / δ_d ^ (ν + 1)) ^ (1 / μ) :=
      Real.rpow_pos_of_pos (by positivity) _
    linarith
  have hκ₀_pos : 0 < κ₀ := zero_lt_one.trans hκ₀_gt1
  have hκ₀_pow_ge : (M_Φ + c' / 2) / δ_d ^ (ν + 1) ≤ κ₀ ^ μ := by
    have hbase_pos : 0 < (M_Φ + c' / 2) / δ_d ^ (ν + 1) := by positivity
    have hle : ((M_Φ + c' / 2) / δ_d ^ (ν + 1)) ^ (1 / μ) ≤ κ₀ := by rw [hκ₀_def]; linarith
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hle hμ0.le
    rwa [← Real.rpow_mul hbase_pos.le, one_div_mul_cancel hμ0.ne', Real.rpow_one] at hpow
  refine ⟨B_Sd, κ₀, hBSd_pos, hκ₀_gt1, fun y ν_s hr ↦ hSd_bdd (y, ν_s) hr, ?_⟩
  intro y σ_tilde w' hmem_Sd hw'
  change -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) + Φ y (-σ_tilde) w' ≤ -(c' / 2)
  rcases le_or_gt |-σ_tilde| δ_d with hle_δ | hgt_δ
  · have hΦ_le := hδ_d y (-σ_tilde) hmem_Sd hle_δ w' hw'
    have hneg_term : -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.rpow_nonneg hκ₀_pos.le _))
        (Real.rpow_nonneg (abs_nonneg _) _)
    linarith
  · have hσ_gt : δ_d < |σ_tilde| := by simpa only [abs_neg] using hgt_δ
    have hΦ_ub : Φ y (-σ_tilde) w' ≤ M_Φ := by
      have hbw := hw'_ball y (-σ_tilde) hmem_Sd w' hw'
      have hn := hM_Φ_raw ((y, -σ_tilde), w') ⟨hmem_Sd, hbw⟩
      exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hn).trans hM_Φ_ge)
    have hpow_gt : δ_d ^ (ν + 1) ≤ |σ_tilde| ^ (ν + 1) :=
      Real.rpow_le_rpow hδ_d_pos.le hσ_gt.le (by linarith)
    have hk_prod : M_Φ + c' / 2 ≤ κ₀ ^ μ * |σ_tilde| ^ (ν + 1) := by
      calc M_Φ + c' / 2
          = ((M_Φ + c' / 2) / δ_d ^ (ν + 1)) * δ_d ^ (ν + 1) := by
            field_simp [(Real.rpow_pos_of_pos hδ_d_pos (ν + 1)).ne']
        _ ≤ κ₀ ^ μ * |σ_tilde| ^ (ν + 1) :=
            mul_le_mul hκ₀_pow_ge hpow_gt (by positivity) (Real.rpow_nonneg hκ₀_pos.le _)
    linarith

private lemma exists_levantLyapunov_step {m' q : ℕ} (hm' : 1 ≤ m') (hq : 2 * (m' + 1) ≤ q)
    {L : ℝ} (hL : 0 ≤ L)
    {κ' : Fin m' → ℝ} {V' : (Fin m' → ℝ) → ℝ}
    {gradV' : (Fin m' → ℝ) → (Fin m' → ℝ) →L[ℝ] ℝ} {c' Ccoord' : ℝ}
    (hκ'_pos : ∀ j : Fin m', 0 < κ' j)
    (hκ'_last : L < κ' ⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩)
    (hc' : 0 < c') (hCcoord' : 0 < Ccoord')
    (hV'0 : V' 0 = 0) (hV'_nn : ∀ y, 0 ≤ V' y) (hV'_pos : ∀ y, y ≠ 0 → 0 < V' y)
    (hV'_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ y : Fin m' → ℝ, V' (levantDilate ρ y) = ρ ^ (2 * q) * V' y)
    (hV'_coord : ∀ (y : Fin m' → ℝ) (j : Fin m'),
      |y j| ≤ Ccoord' * (V' y) ^ (((m' - j.val : ℕ) : ℝ) / ((2 * q : ℕ) : ℝ)))
    (hV'_fderiv : ∀ y : Fin m' → ℝ, HasFDerivAt V' (gradV' y) y)
    (hgradV'_cont : Continuous (fun r : (Fin m' → ℝ) × (Fin m' → ℝ) ↦ gradV' r.1 r.2))
    (hdiss' : ∀ y : Fin m' → ℝ, V' y = 1 →
      ∀ w' ∈ levantErrorField m' L κ' 0 y, gradV' y w' ≤ -c') :
    let d : ℕ := m' + 1
    let p : ℕ := 2 * q
    ∃ (κ : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) (gradV : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
      (c₀ Ccoord : ℝ),
      (∀ i : Fin d, 0 < κ i) ∧ L < κ ⟨d - 1, Nat.sub_lt (Nat.succ_pos m') Nat.zero_lt_one⟩ ∧
      0 < c₀ ∧ 0 < Ccoord ∧
      V 0 = 0 ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
      (∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin d → ℝ, V (levantDilate ρ x) = ρ ^ p * V x) ∧
      (∀ (x : Fin d → ℝ) (i : Fin d),
        |x i| ≤ Ccoord * (V x) ^ (((d - i.val : ℕ) : ℝ) / (p : ℝ))) ∧
      (∀ x : Fin d → ℝ, HasFDerivAt V (gradV x) x) ∧
      Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradV r.1 r.2) ∧
      (∀ ξ : Fin d → ℝ, V ξ = 1 →
        ∀ w ∈ levantErrorField d L κ 0 ξ, gradV ξ w ≤ -c₀) := by
  intro d p
  have hd : 1 ≤ d := Nat.le_add_left 1 m'
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let μ : ℝ := (d : ℝ) / (m' : ℝ)
  let ν : ℝ := ((p - d : ℕ) : ℝ) / (m' : ℝ)
  have hμ : 1 < μ := by
    dsimp only [μ, d]; rw [one_lt_div hm'_pos]; push_cast; linarith
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hν : 2 < ν := by
    dsimp only [ν]; rw [lt_div_iff₀ hm'_pos]
    have hpd : 3 * m' < p - d := by dsimp only [p, d] at *; omega
    have hcast : (3 : ℝ) * (m' : ℝ) < ((p - d : ℕ) : ℝ) := by exact_mod_cast hpd
    linarith
  obtain ⟨B_Sd, κ₀, hBSd_pos, hκ₀_gt1, hSd_bdd, hstep_diss⟩ :=
    exists_levant_step_gain hm' hq hL hc' hCcoord' hV'_nn hV'_coord hV'_fderiv hgradV'_cont hdiss'
  have hκ₀_pos : 0 < κ₀ := zero_lt_one.trans hκ₀_gt1
  let κ : Fin d → ℝ := Fin.cases κ₀
    (fun j : Fin m' ↦ κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) * κ' j)
  have hκ_pos : ∀ i : Fin d, 0 < κ i := Fin.cases hκ₀_pos fun j ↦
    mul_pos (Real.rpow_pos_of_pos hκ₀_pos _) (hκ'_pos j)
  have hκ_last : L < κ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ := by
    have hidx : (⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ : Fin d) =
        (⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩ : Fin m').succ :=
      Fin.ext (by simp [d]; omega)
    rw [hidx]
    change L < κ₀ ^ (((m' - ((m' - 1) + 1) : ℕ) : ℝ) / (m' : ℝ)) *
      κ' ⟨m' - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩
    rw [Nat.sub_add_cancel hm', Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
    exact hκ'_last
  let i0 : Fin d := ⟨0, hd⟩
  let i1 : Fin d := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (by omega))⟩
  let tailCLM : (Fin d → ℝ) →L[ℝ] (Fin m' → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin m' ↦ ContinuousLinearMap.proj j.succ
  let pairCLM : (Fin d → ℝ) →L[ℝ] (ℝ × ℝ) :=
    ((κ₀ ^ μ) • ContinuousLinearMap.proj i0).prod (ContinuousLinearMap.proj i1)
  let V : (Fin d → ℝ) → ℝ := fun x ↦
    levantIntegral μ ν (κ₀ ^ μ * x i0) (x i1) + V' (Fin.tail x)
  let gradV : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun x ↦
    ((levantIntegralDerivY μ ν (κ₀ ^ μ * x i0) (x i1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        levantIntegralDerivB μ ν (κ₀ ^ μ * x i0) (x i1) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      pairCLM) + (gradV' (Fin.tail x)).comp tailCLM
  have hV0 : V 0 = 0 := by
    have htail0 : Fin.tail (0 : Fin d → ℝ) = 0 := by ext j; rfl
    dsimp only [V]
    rw [htail0, hV'0, Pi.zero_apply, Pi.zero_apply, mul_zero, levantIntegral_def,
      signedRpow_zero_right, intervalIntegral.integral_same, add_zero]
  have hV_nn : ∀ x : Fin d → ℝ, 0 ≤ V x := fun x ↦
    add_nonneg (levantIntegral_nonneg_and_pos hμ hν _ _).1 (hV'_nn _)
  have hV_pos : ∀ x : Fin d → ℝ, x ≠ 0 → 0 < V x := fun x hx ↦ by
    by_cases htail : Fin.tail x = 0
    · have hi1_succ : (⟨0, hm'⟩ : Fin m').succ = i1 := Fin.ext (by simp [i1])
      have hx1 : x i1 = 0 := by
        rw [← hi1_succ]; exact congrFun htail ⟨0, hm'⟩
      have hx0_ne : x i0 ≠ 0 := by
        intro hx0; apply hx; ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact hx0
        · exact congrFun htail j
      have hy_ne : κ₀ ^ μ * x i0 ≠ signedRpow μ (x i1) := by
        rw [hx1, signedRpow_zero_right]
        exact mul_ne_zero (Real.rpow_pos_of_pos hκ₀_pos μ).ne' hx0_ne
      exact add_pos_of_pos_of_nonneg
        ((levantIntegral_nonneg_and_pos hμ hν _ _).2 hy_ne) (hV'_nn _)
    · exact add_pos_of_nonneg_of_pos
        (levantIntegral_nonneg_and_pos hμ hν _ _).1 (hV'_pos _ htail)
  have hV_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin d → ℝ, V (levantDilate ρ x) = ρ ^ p * V x := by
    intro ρ hρ x
    have htail_dil : Fin.tail (levantDilate ρ x) = levantDilate ρ (Fin.tail x) := by
      ext j; simp [Fin.tail, levantDilate_apply, d]
    have hx0_dil : levantDilate ρ x i0 = ρ ^ d * x i0 := by simp [levantDilate_apply, i0]
    have hx1_dil : levantDilate ρ x i1 = ρ ^ m' * x i1 := by simp [levantDilate_apply, i1, d]
    have hν_eq : ν = ((p : ℝ) - (d : ℝ)) / (m' : ℝ) := by
      dsimp only [ν]
      rw [Nat.cast_sub (by dsimp only [p, d] at *; omega)]
    have hscale : levantIntegral μ ν (ρ ^ d * (κ₀ ^ μ * x i0)) (ρ ^ m' * x i1) =
        ρ ^ p * levantIntegral μ ν (κ₀ ^ μ * x i0) (x i1) := by
      dsimp only [μ]
      rw [hν_eq, ← Real.rpow_natCast ρ d, ← Real.rpow_natCast ρ m', ← Real.rpow_natCast ρ p]
      exact levantIntegral_scale hd_pos.ne' hm'_pos.ne' hρ _ _
    dsimp only [V]
    rw [hx0_dil, hx1_dil, htail_dil, hV'_hom hρ,
      show κ₀ ^ μ * (ρ ^ d * x i0) = ρ ^ d * (κ₀ ^ μ * x i0) by ring,
      hscale, mul_add]
  have hV_fderiv : ∀ x : Fin d → ℝ, HasFDerivAt V (gradV x) x := fun x ↦ by
    have hdI : HasFDerivAt (fun z : Fin d → ℝ ↦ levantIntegral μ ν (κ₀ ^ μ * z i0) (z i1))
        ((levantIntegralDerivY μ ν (κ₀ ^ μ * x i0) (x i1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          levantIntegralDerivB μ ν (κ₀ ^ μ * x i0) (x i1) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          pairCLM) x := by
      change HasFDerivAt ((fun q : ℝ × ℝ ↦ levantIntegral μ ν q.1 q.2) ∘ pairCLM) _ x
      exact (hasFDerivAt_levantIntegral hμ hν _ _).comp x pairCLM.hasFDerivAt
    have hdT : HasFDerivAt (fun z : Fin d → ℝ ↦ V' (Fin.tail z))
        ((gradV' (Fin.tail x)).comp tailCLM) x := by
      change HasFDerivAt (V' ∘ tailCLM) _ x
      exact (hV'_fderiv (Fin.tail x)).comp x tailCLM.hasFDerivAt
    exact hdI.add hdT
  have hgradV_apply : ∀ x dx : Fin d → ℝ,
      gradV x dx =
        levantIntegralDerivY μ ν (κ₀ ^ μ * x i0) (x i1) * (κ₀ ^ μ * dx i0) +
          levantIntegralDerivB μ ν (κ₀ ^ μ * x i0) (x i1) * dx i1 +
          gradV' (Fin.tail x) (Fin.tail dx) := fun x dx ↦ by
    dsimp only [gradV, pairCLM, tailCLM]
    change (levantIntegralDerivY μ ν (κ₀ ^ μ * x i0) (x i1) * (κ₀ ^ μ * dx i0) +
      levantIntegralDerivB μ ν (κ₀ ^ μ * x i0) (x i1) * dx i1) +
      gradV' (Fin.tail x) (Fin.tail dx) = _
    ring
  have hgradV_cont : Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradV r.1 r.2) := by
    simp_rw [hgradV_apply]
    have hcY : Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
        levantIntegralDerivY μ ν (κ₀ ^ μ * r.1 i0) (r.1 i1)) := by
      simp_rw [levantIntegralDerivY_def]
      exact (continuous_signedRpow (by linarith : 0 < ν)).comp
        (((continuous_signedRpow (one_div_pos.mpr hμ0)).comp
          (continuous_const.mul ((continuous_apply i0).comp continuous_fst))).sub
          ((continuous_apply i1).comp continuous_fst))
    have hcB : Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
        levantIntegralDerivB μ ν (κ₀ ^ μ * r.1 i0) (r.1 i1)) := by
      change Continuous ((fun p : ℝ × ℝ ↦ levantIntegralDerivB μ ν p.1 p.2) ∘
        fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦ (κ₀ ^ μ * r.1 i0, r.1 i1))
      exact (continuous_levantIntegralDerivB hμ hν).comp
        ((continuous_const.mul ((continuous_apply i0).comp continuous_fst)).prodMk
          ((continuous_apply i1).comp continuous_fst))
    have hcTail : Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦
        gradV' (Fin.tail r.1) (Fin.tail r.2)) :=
      hgradV'_cont.comp ((tailCLM.continuous.comp continuous_fst).prodMk
        (tailCLM.continuous.comp continuous_snd))
    exact ((hcY.mul (continuous_const.mul ((continuous_apply i0).comp continuous_snd))).add
      (hcB.mul ((continuous_apply i1).comp continuous_snd))).add hcTail
  obtain ⟨Ccoord, hCcoord_def⟩ :
      ∃ x : ℝ, x = max (Ccoord' + 1) ((Ccoord' + B_Sd + 1) ^ μ) := ⟨_, rfl⟩
  have hCcoord_pos : 0 < Ccoord := by
    rw [hCcoord_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hunit_coord : ∀ ξ : Fin d → ℝ, V ξ = 1 → ∀ i : Fin d, |ξ i| ≤ Ccoord := by
    intro ξ hVξ
    let y : Fin m' → ℝ := Fin.tail ξ
    have hy0_eq : y ⟨0, hm'⟩ = ξ i1 := rfl
    set ν_s : ℝ := y ⟨0, hm'⟩ - κ₀ * signedRpow (1 / μ) (ξ i0)
    have hsr_inv : signedRpow μ (signedRpow (1 / μ) (ξ i0)) = ξ i0 := by
      simpa only [one_div_one_div] using signedRpow_inv_comp (one_div_pos.mpr hμ0) (ξ i0)
    have harg_eq : signedRpow μ (y ⟨0, hm'⟩ - ν_s) = κ₀ ^ μ * ξ i0 := by
      have h1 : y ⟨0, hm'⟩ - ν_s = κ₀ * signedRpow (1 / μ) (ξ i0) := by dsimp only [ν_s]; ring
      rw [h1, signedRpow_mul_pos μ hκ₀_pos, hsr_inv]
    have hmem_Sd :
        levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - ν_s)) (y ⟨0, hm'⟩) + V' y = 1 := by
      rwa [harg_eq, hy0_eq]
    obtain ⟨hy_norm, hν_le⟩ := hSd_bdd y ν_s hmem_Sd
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hy0_abs : |y ⟨0, hm'⟩| ≤ Ccoord' :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm y ⟨0, hm'⟩).trans hy_norm
      have hksr : |κ₀ * signedRpow (1 / μ) (ξ i0)| ≤ Ccoord' + B_Sd := by
        have h1 : κ₀ * signedRpow (1 / μ) (ξ i0) = y ⟨0, hm'⟩ - ν_s := by dsimp only [ν_s]; ring
        rw [h1]
        have htri := abs_add_le (y ⟨0, hm'⟩) (-ν_s)
        rw [← sub_eq_add_neg, abs_neg] at htri
        linarith
      have hsr_le : |ξ i0| ^ (1 / μ) ≤ Ccoord' + B_Sd + 1 := by
        rw [abs_mul, abs_of_pos hκ₀_pos, abs_signedRpow (one_div_pos.mpr hμ0)] at hksr
        have hle1 : |ξ i0| ^ (1 / μ) ≤ κ₀ * |ξ i0| ^ (1 / μ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _) hκ₀_gt1.le
        linarith
      have hξ0_le : |ξ i0| ≤ (Ccoord' + B_Sd + 1) ^ μ := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsr_le hμ0.le
        rwa [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hμ0.ne', Real.rpow_one] at hpow
      rw [hCcoord_def]
      exact hξ0_le.trans (le_max_right _ _)
    · have hyj : |y j| ≤ Ccoord' :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm y j).trans hy_norm
      rw [hCcoord_def]
      exact hyj.trans ((by linarith : Ccoord' ≤ Ccoord' + 1).trans (le_max_left _ _))
  have hV_coord : ∀ (x : Fin d → ℝ) (i : Fin d),
      |x i| ≤ Ccoord * (V x) ^ (((d - i.val : ℕ) : ℝ) / (p : ℝ)) :=
    coord_bound_of_unit_sphere (by dsimp only [p]; omega) hV0 hV_pos hV_hom hCcoord_pos hunit_coord
  have hdiss_d : ∀ ξ : Fin d → ℝ, V ξ = 1 →
      ∀ w ∈ levantErrorField d L κ 0 ξ, gradV ξ w ≤ -(c' / 2) := by
    intro ξ hVξ w hw
    let y : Fin m' → ℝ := Fin.tail ξ
    have hy0_eq : y ⟨0, hm'⟩ = ξ i1 := rfl
    set σ_tilde : ℝ := κ₀ * signedRpow (1 / μ) (ξ i0) - y ⟨0, hm'⟩
    have hsub_ν : y ⟨0, hm'⟩ - (-σ_tilde) = κ₀ * signedRpow (1 / μ) (ξ i0) := by
      dsimp only [σ_tilde]; ring
    have hsr_inv : signedRpow μ (signedRpow (1 / μ) (ξ i0)) = ξ i0 := by
      simpa only [one_div_one_div] using signedRpow_inv_comp (one_div_pos.mpr hμ0) (ξ i0)
    have harg_eq : signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde)) = κ₀ ^ μ * ξ i0 := by
      rw [hsub_ν, signedRpow_mul_pos μ hκ₀_pos, hsr_inv]
    have hmem_Sd :
        levantIntegral μ ν (signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde))) (y ⟨0, hm'⟩) + V' y = 1 := by
      rwa [harg_eq, hy0_eq]
    have hw0_eq : w i0 = -σ_tilde := by
      have hw0 := (mem_levantErrorField_iff.mp hw) i0
      dsimp only [i0] at hw0
      have h0lt : 0 + 1 < d := by dsimp only [d]; omega
      simp only [dite_eq_left h0lt, sub_zero] at hw0
      have hexp0 : ((d - 1 : ℕ) : ℝ) / (d : ℝ) = 1 / μ := by
        dsimp only [μ, d]; rw [Nat.add_sub_cancel]; field_simp [hd_pos.ne']
      have hκ0_val : κ ⟨0, hd⟩ = κ₀ := rfl
      have hi1_eq : (⟨0 + 1, h0lt⟩ : Fin d) = i1 := rfl
      rw [hw0, hexp0, hκ0_val, hi1_eq, ← hy0_eq]
      dsimp only [σ_tilde]; ring
    have htail_mem : Fin.tail w ∈ levantErrorField m' L κ' (-σ_tilde) y := by
      rw [mem_levantErrorField_iff]; intro j
      have hwj := (mem_levantErrorField_iff.mp hw) j.succ
      dsimp only at hwj
      have h0eq : (⟨0, j.succ.pos⟩ : Fin d) = i0 := rfl
      rw [h0eq, sub_zero] at hwj
      have hξ0_from_ν : ξ i0 = κ₀ ^ (-μ) * signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde)) := by
        rw [harg_eq, ← mul_assoc, ← Real.rpow_add hκ₀_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      by_cases hj : j.val + 1 < m'
      · have hjsucc : j.succ.val + 1 < d := by dsimp only [d]; simp [hj]
        simp only [dite_eq_left hj, dite_eq_left hjsucc] at hwj ⊢
        have hκj : κ j.succ = κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) * κ' j := rfl
        have hexp_j : ((d - (j.succ.val + 1) : ℕ) : ℝ) / (d : ℝ) =
            ((m' - (j.val + 1) : ℕ) : ℝ) / (d : ℝ) := by
          congr 2; dsimp only [d]; simp
        have hsr_j : signedRpow (((m' - (j.val + 1) : ℕ) : ℝ) / (d : ℝ)) (ξ i0) =
            κ₀ ^ (-(((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))) *
              signedRpow (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) (y ⟨0, hm'⟩ - (-σ_tilde)) := by
          rw [hξ0_from_ν, signedRpow_mul_pos _ (Real.rpow_pos_of_pos hκ₀_pos _),
            ← Real.rpow_mul hκ₀_pos.le]
          have hexp_mul : (-μ) * (((m' - (j.val + 1) : ℕ) : ℝ) / (d : ℝ)) =
              -(((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) := by
            dsimp only [μ]; field_simp [hm'_pos.ne', hd_pos.ne']
          rw [hexp_mul]
          congr 1
          have hrat : (((m' - (j.val + 1) : ℕ) : ℝ) / (d : ℝ)) =
              (1 / μ) * (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) := by
            dsimp only [μ]; field_simp [hm'_pos.ne', hd_pos.ne']
          rcases lt_trichotomy (y ⟨0, hm'⟩ - (-σ_tilde)) 0 with hu | hu | hu
          · have hmu : signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde)) < 0 :=
              (signedRpow_neg_iff hμ0).mpr hu
            rw [signedRpow_of_neg hmu, signedRpow_of_neg hu, signedRpow_of_neg hu, neg_neg,
              ← Real.rpow_mul (neg_pos.mpr hu).le, hrat, ← mul_assoc,
              mul_one_div_cancel hμ0.ne', one_mul]
          · rw [hu, signedRpow_zero_right, signedRpow_zero_right, signedRpow_zero_right]
          · have hmu : 0 < signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde)) :=
              (signedRpow_pos_iff hμ0).mpr hu
            rw [signedRpow_of_pos hmu, signedRpow_of_pos hu, signedRpow_of_pos hu,
              ← Real.rpow_mul hu.le, hrat, ← mul_assoc, mul_one_div_cancel hμ0.ne', one_mul]
        have htail_succ : ξ ⟨j.succ.val + 1, hjsucc⟩ = y ⟨j.val + 1, hj⟩ := rfl
        change w j.succ = _
        rw [hwj, hκj, hexp_j, hsr_j, htail_succ]
        have hcancel_k : κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) *
            κ₀ ^ (-(((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))) = 1 := by
          rw [← Real.rpow_add hκ₀_pos, add_neg_cancel, Real.rpow_zero]
        calc -(κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) * κ' j) *
                (κ₀ ^ (-(((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))) *
                  signedRpow (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))
                    (y ⟨0, hm'⟩ - (-σ_tilde))) +
                y ⟨j.val + 1, hj⟩
            = -(κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) *
                κ₀ ^ (-(((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)))) *
                (κ' j * signedRpow (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))
                  (y ⟨0, hm'⟩ - (-σ_tilde))) +
                y ⟨j.val + 1, hj⟩ := by ring
          _ = -κ' j * signedRpow (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ))
                (y ⟨0, hm'⟩ - (-σ_tilde)) + y ⟨j.val + 1, hj⟩ := by rw [hcancel_k]; ring
      · have hjsucc : ¬ (j.succ.val + 1 < d) := by dsimp only [d]; simp [hj]
        simp only [dite_eq_right hj, dite_eq_right hjsucc] at hwj ⊢
        obtain ⟨s, hs_sgn, d_y, hdy, hwj_eq⟩ := hwj
        have hj_eq : j.val + 1 = m' := by have := j.isLt; omega
        have hκj : κ j.succ = κ' j := by
          change κ₀ ^ (((m' - (j.val + 1) : ℕ) : ℝ) / (m' : ℝ)) * κ' j = κ' j
          rw [hj_eq, Nat.sub_self, Nat.cast_zero, zero_div, Real.rpow_zero, one_mul]
        have hs_sgn' : s ∈ setValuedSgn (y ⟨0, j.pos⟩ - (-σ_tilde)) := by
          have h0j : (⟨0, j.pos⟩ : Fin m') = ⟨0, hm'⟩ := rfl
          rw [h0j]
          rw [hξ0_from_ν, mem_setValuedSgn_mul_pos_iff (Real.rpow_pos_of_pos hκ₀_pos _)] at hs_sgn
          rcases lt_trichotomy (y ⟨0, hm'⟩ - (-σ_tilde)) 0 with hu | hu | hu
          · rwa [setValuedSgn_of_neg ((signedRpow_neg_iff hμ0).mpr hu),
              ← setValuedSgn_of_neg hu] at hs_sgn
          · rw [hu]; rwa [hu, signedRpow_zero_right] at hs_sgn
          · rwa [setValuedSgn_of_pos ((signedRpow_pos_iff hμ0).mpr hu),
              ← setValuedSgn_of_pos hu] at hs_sgn
        exact ⟨s, hs_sgn', d_y, hdy, by change w j.succ = _; rw [hwj_eq, hκj]⟩
    have hIY_eq : levantIntegralDerivY μ ν (κ₀ ^ μ * ξ i0) (ξ i1) = signedRpow ν σ_tilde := by
      rw [levantIntegralDerivY_def, ← harg_eq, signedRpow_inv_comp hμ0, ← hy0_eq]
      congr 1; dsimp only [σ_tilde]; ring
    have hgrad_decomp : gradV ξ w =
        -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) +
          (levantIntegralDerivB μ ν (signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde))) (y ⟨0, hm'⟩) *
            (Fin.tail w) ⟨0, hm'⟩ + gradV' y (Fin.tail w)) := by
      rw [hgradV_apply, hIY_eq, hw0_eq]
      have hmul_sr : signedRpow ν σ_tilde * (κ₀ ^ μ * (-σ_tilde)) =
          -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) := by
        calc signedRpow ν σ_tilde * (κ₀ ^ μ * (-σ_tilde))
            = -κ₀ ^ μ * (σ_tilde * signedRpow ν σ_tilde) := by ring
          _ = -κ₀ ^ μ * |σ_tilde| ^ (ν + 1) := by
              rw [mul_signedRpow_eq_abs_rpow (by linarith : 0 < ν)]
      have hIb_eq : levantIntegralDerivB μ ν (κ₀ ^ μ * ξ i0) (ξ i1) * w i1 =
          levantIntegralDerivB μ ν (signedRpow μ (y ⟨0, hm'⟩ - (-σ_tilde))) (y ⟨0, hm'⟩) *
            (Fin.tail w) ⟨0, hm'⟩ := by
        rw [harg_eq, hy0_eq]; rfl
      rw [hmul_sr, hIb_eq]
      ring
    rw [hgrad_decomp]
    exact hstep_diss y σ_tilde (Fin.tail w) hmem_Sd htail_mem
  exact ⟨κ, V, gradV, c' / 2, Ccoord, hκ_pos, hκ_last, half_pos hc', hCcoord_pos,
    hV0, hV_nn, hV_pos, hV_hom, hV_coord, hV_fderiv, hgradV_cont, hdiss_d⟩

private lemma exists_levantLyapunov_induction (d : ℕ) (hd : 1 ≤ d) (q : ℕ) (hq : 2 * d ≤ q)
    {L : ℝ} (hL : 0 ≤ L) :
    let p : ℕ := 2 * q
    ∃ (κ : Fin d → ℝ) (V : (Fin d → ℝ) → ℝ) (gradV : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ)
      (c₀ Ccoord : ℝ),
      (∀ i : Fin d, 0 < κ i) ∧ L < κ ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩ ∧
      0 < c₀ ∧ 0 < Ccoord ∧
      V 0 = 0 ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
      (∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin d → ℝ, V (levantDilate ρ x) = ρ ^ p * V x) ∧
      (∀ (x : Fin d → ℝ) (i : Fin d),
        |x i| ≤ Ccoord * (V x) ^ (((d - i.val : ℕ) : ℝ) / (p : ℝ))) ∧
      (∀ x : Fin d → ℝ, HasFDerivAt V (gradV x) x) ∧
      Continuous (fun r : (Fin d → ℝ) × (Fin d → ℝ) ↦ gradV r.1 r.2) ∧
      (∀ ξ : Fin d → ℝ, V ξ = 1 →
        ∀ w ∈ levantErrorField d L κ 0 ξ, gradV ξ w ≤ -c₀) := by
  induction d with
  | zero => exact absurd hd (by omega)
  | succ m' ih =>
    rcases eq_or_ne m' 0 with rfl | hm'_ne
    · -- Base case `d = 1`
      intro p
      have hq_ge2 : 2 ≤ q := by omega
      have hp_ge4 : 4 ≤ p := by dsimp only [p]; omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
      let κ : Fin 1 → ℝ := fun _ ↦ L + 1
      let V : (Fin 1 → ℝ) → ℝ := fun x ↦ (1 / (p : ℝ)) * (x 0) ^ p
      let gradV : (Fin 1 → ℝ) → (Fin 1 → ℝ) →L[ℝ] ℝ :=
        fun x ↦ ((x 0) ^ (p - 1)) • proj0
      have hpow_even : ∀ u : ℝ, u ^ p = |u| ^ p := fun u ↦ by
        dsimp only [p]; rw [pow_mul, pow_mul, sq_abs]
      have hV0 : V 0 = 0 := by
        dsimp only [V]; rw [Pi.zero_apply, zero_pow (by omega), mul_zero]
      have hV_nn : ∀ x : Fin 1 → ℝ, 0 ≤ V x := fun x ↦ by
        dsimp only [V]; rw [hpow_even]; positivity
      have hV_pos : ∀ x : Fin 1 → ℝ, x ≠ 0 → 0 < V x := fun x hx ↦ by
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; rw [Subsingleton.elim i 0]; exact h0)
        dsimp only [V]; rw [hpow_even]
        exact mul_pos (one_div_pos.mpr hp_pos) (pow_pos (abs_pos.mpr hx0) p)
      have hV_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin 1 → ℝ, V (levantDilate ρ x) = ρ ^ p * V x := by
        intro ρ _ x
        dsimp only [V]
        rw [levantDilate_apply, Fin.val_zero, Nat.sub_zero, pow_one, mul_pow]
        ring
      have hV_fderiv : ∀ x : Fin 1 → ℝ, HasFDerivAt V (gradV x) x := fun x ↦ by
        have hd_pow : HasDerivAt (fun u : ℝ ↦ (1 / (p : ℝ)) * u ^ p) ((x 0) ^ (p - 1)) (x 0) := by
          have h1 := ((hasDerivAt_pow p (x 0)).const_mul (1 / (p : ℝ)))
          refine h1.congr_deriv ?_
          field_simp [hp_pos.ne']
        change HasFDerivAt ((fun u : ℝ ↦ (1 / (p : ℝ)) * u ^ p) ∘ proj0) _ x
        exact hd_pow.comp_hasFDerivAt x proj0.hasFDerivAt
      have hgradV_cont : Continuous (fun r : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ gradV r.1 r.2) := by
        have heq : (fun r : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ gradV r.1 r.2) =
            fun r ↦ (r.1 0) ^ (p - 1) * r.2 0 := by
          ext r; simp [gradV, proj0, smul_eq_mul]
        rw [heq]
        exact (((continuous_apply (0 : Fin 1)).comp continuous_fst).pow (p - 1)).mul
          ((continuous_apply (0 : Fin 1)).comp continuous_snd)
      set Ccoord1 : ℝ := (p : ℝ) ^ (1 / (p : ℝ)) + 1
      have hC1_pos : 0 < Ccoord1 := by dsimp only [Ccoord1]; positivity
      have hunit1 : ∀ ξ : Fin 1 → ℝ, V ξ = 1 → ∀ i : Fin 1, |ξ i| ≤ Ccoord1 := by
        intro ξ hVξ i
        rw [Subsingleton.elim i 0]
        dsimp only [V] at hVξ
        rw [hpow_even] at hVξ
        have habs_p : |ξ 0| ^ p = (p : ℝ) := by field_simp [hp_pos.ne'] at hVξ; linarith
        have habs_eq : |ξ 0| = (p : ℝ) ^ (1 / (p : ℝ)) := by
          calc |ξ 0| = (|ξ 0| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
                rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
            _ = (|ξ 0| ^ p) ^ (1 / (p : ℝ)) := by rw [Real.rpow_natCast]
            _ = (p : ℝ) ^ (1 / (p : ℝ)) := by rw [habs_p]
        dsimp only [Ccoord1]; linarith
      have hV_coord : ∀ (x : Fin 1 → ℝ) (i : Fin 1),
          |x i| ≤ Ccoord1 * (V x) ^ (((1 - i.val : ℕ) : ℝ) / (p : ℝ)) :=
        coord_bound_of_unit_sphere (by omega) hV0 hV_pos hV_hom hC1_pos hunit1
      have hdiss1 : ∀ ξ : Fin 1 → ℝ, V ξ = 1 →
          ∀ w ∈ levantErrorField 1 L κ 0 ξ, gradV ξ w ≤ -1 := by
        intro ξ hVξ w hw
        have hw0 := (mem_levantErrorField_iff.mp hw) 0
        simp only [Fin.val_zero, zero_add, lt_self_iff_false, dite_false] at hw0
        have h0eq : (⟨0, (0 : Fin 1).pos⟩ : Fin 1) = 0 := rfl
        rw [h0eq, sub_zero] at hw0
        obtain ⟨s, hs_sgn, d_y, hdy, hw0_eq⟩ := hw0
        have habs_dy := abs_le.mp hdy
        dsimp only [V] at hVξ
        have hpow_p : (ξ 0) ^ p = (p : ℝ) := by field_simp [hp_pos.ne'] at hVξ; linarith
        have habs_p : |ξ 0| ^ p = (p : ℝ) := by rwa [← hpow_even]
        have habs_ge1 : 1 ≤ |ξ 0| := by
          by_contra hlt1; push Not at hlt1
          have hle1 : |ξ 0| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) hlt1.le
          have hp4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge4
          linarith
        have habs_pm1_ge1 : 1 ≤ |ξ 0| ^ (p - 1) := one_le_pow₀ habs_ge1
        change (ξ 0) ^ (p - 1) * w 0 ≤ -1
        rw [hw0_eq]
        dsimp only [κ]
        rcases lt_trichotomy (ξ 0) 0 with hneg | hzero | hpos
        · rw [setValuedSgn_of_neg hneg, mem_singleton_iff] at hs_sgn
          subst hs_sgn
          have hw_ge1 : 1 ≤ -(L + 1) * (-1) - d_y := by linarith
          have hodd_neg : (ξ 0) ^ (p - 1) = -(|ξ 0| ^ (p - 1)) := by
            have hmul1 : (ξ 0) ^ (p - 1) * (ξ 0) = (ξ 0) ^ p := by
              rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            have hmul2 : (-(|ξ 0| ^ (p - 1))) * (ξ 0) = |ξ 0| ^ p := by
              calc (-(|ξ 0| ^ (p - 1))) * (ξ 0)
                  = |ξ 0| ^ (p - 1) * (-ξ 0) := by ring
                _ = |ξ 0| ^ (p - 1) * |ξ 0| := by rw [abs_of_neg hneg]
                _ = |ξ 0| ^ p := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
            exact mul_right_cancel₀ hneg.ne
              (hmul1.trans (hpow_p.trans (habs_p.symm.trans hmul2.symm)))
          rw [hodd_neg]
          nlinarith
        · exfalso
          rw [hzero, zero_pow (by omega)] at hpow_p
          linarith
        · rw [setValuedSgn_of_pos hpos, mem_singleton_iff] at hs_sgn
          subst hs_sgn
          have hw_le_neg1 : -(L + 1) * 1 - d_y ≤ -1 := by linarith
          rw [← abs_of_pos hpos]
          nlinarith
      exact ⟨κ, V, gradV, 1, Ccoord1, fun _ ↦ by dsimp only [κ]; linarith,
        by dsimp only [κ]; linarith, zero_lt_one, hC1_pos, hV0, hV_nn, hV_pos, hV_hom,
        hV_coord, hV_fderiv, hgradV_cont, hdiss1⟩
    · -- Inductive step `d = m' + 1` with `1 ≤ m'`
      have hm' : 1 ≤ m' := Nat.pos_of_ne_zero hm'_ne
      obtain ⟨κ', V', gradV', c', Ccoord', hκ'_pos, hκ'_last, hc', hCcoord', hV'0, hV'_nn,
        hV'_pos, hV'_hom, hV'_coord, hV'_fderiv, hgradV'_cont, hdiss'⟩ :=
        ih hm' (by omega)
      exact exists_levantLyapunov_step hm' hq hL hκ'_pos hκ'_last hc' hCcoord' hV'0 hV'_nn
        hV'_pos hV'_hom hV'_coord hV'_fderiv hgradV'_cont hdiss'

/-- **Cruz-Zavala–Moreno Recursive $C^1$ Homogeneous Lyapunov Theorem with Noisy Dissipation**:
for every order `1 ≤ m` and disturbance Lipschitz bound `0 ≤ L`, there exist positive sliding-mode
gains `κ : Fin m → ℝ` with `L < κ ⟨m - 1, _⟩`, a globally $C^1$ positive-definite function
`V : (Fin m → ℝ) → ℝ` homogeneous of degree `p = 4 * m` under `ODE.levantDilate`, its continuous
Fréchet derivative `gradV`, and positive constants `c₀, Ccoord, δ_noise > 0` such that whenever
`|n_t| ≤ η` (`0 ≤ η`) and `δ_noise ^ (-p / m) * η ^ (p / m) < V x`, every
`w ∈ ODE.levantErrorField m L κ n_t x` satisfies
`gradV x w ≤ -c₀ * (V x) ^ ((p - 1) / p)`. -/
theorem exists_levantLyapunov (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) :
    let p : ℕ := 4 * m
    ∃ (κ : Fin m → ℝ) (V : (Fin m → ℝ) → ℝ) (gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ)
      (c₀ Ccoord δ_noise : ℝ),
      (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      0 < c₀ ∧ 0 < Ccoord ∧ 0 < δ_noise ∧
      V 0 = 0 ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, x ≠ 0 → 0 < V x) ∧
      (∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin m → ℝ, V (levantDilate ρ x) = ρ ^ p * V x) ∧
      (∀ (x : Fin m → ℝ) (i : Fin m),
        |x i| ≤ Ccoord * (V x) ^ (((m - i.val : ℕ) : ℝ) / (p : ℝ))) ∧
      (∀ x : Fin m → ℝ, HasFDerivAt V (gradV x) x) ∧
      Continuous (fun r : (Fin m → ℝ) × (Fin m → ℝ) ↦ gradV r.1 r.2) ∧
      (∀ {η n_t : ℝ} {x w : Fin m → ℝ},
        0 ≤ η → |n_t| ≤ η → w ∈ levantErrorField m L κ n_t x →
        δ_noise ^ (-(p : ℝ) / (m : ℝ)) * η ^ ((p : ℝ) / (m : ℝ)) < V x →
        gradV x w ≤ -c₀ * (V x) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ))) := by
  intro p
  have hp_eq : p = 2 * (2 * m) := by dsimp only [p]; ring
  obtain ⟨κ, V, gradV, c₁, Ccoord, hκ_pos, hκ_last, hc₁, hCcoord, hV0, hV_nn, hV_pos,
    hV_hom_raw, hV_coord_raw, hV_fderiv, hgradV_cont, hdiss_unit⟩ :=
    exists_levantLyapunov_induction m hm (2 * m) le_rfl hL
  have hV_hom : ∀ {ρ : ℝ}, 0 < ρ → ∀ x : Fin m → ℝ, V (levantDilate ρ x) = ρ ^ p * V x :=
    fun hρ x ↦ hp_eq ▸ hV_hom_raw hρ x
  have hV_coord : ∀ (x : Fin m → ℝ) (i : Fin m),
      |x i| ≤ Ccoord * (V x) ^ (((m - i.val : ℕ) : ℝ) / (p : ℝ)) :=
    fun x i ↦ hp_eq ▸ hV_coord_raw x i
  have hV_cont : Continuous V := continuous_iff_continuousAt.mpr fun x ↦ (hV_fderiv x).continuousAt
  let S_unit : Set (Fin m → ℝ) := {ξ | V ξ = 1}
  have hSu_closed : IsClosed S_unit := isClosed_eq hV_cont continuous_const
  have hSu_compact : IsCompact S_unit :=
    (isCompact_closedBall (0 : Fin m → ℝ) Ccoord).of_isClosed_subset hSu_closed fun ξ hξ ↦ by
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg hCcoord.le).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs]
      have hc := hV_coord ξ i
      change V ξ = 1 at hξ
      rwa [hξ, Real.one_rpow, mul_one] at hc
  let S_prod : Set ((Fin m → ℝ) × ℝ) := S_unit ×ˢ Icc (-1 : ℝ) 1
  have hSp_compact : IsCompact S_prod := hSu_compact.prod isCompact_Icc
  let Φ : (Fin m → ℝ) → ℝ → (Fin m → ℝ) → ℝ := fun ξ _ w ↦ gradV ξ w
  have hΦ_cont : Continuous (fun q : (Fin m → ℝ) × ℝ × (Fin m → ℝ) ↦ Φ q.1 q.2.1 q.2.2) :=
    hgradV_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  obtain ⟨δ_raw, hδ_raw_pos, hδ_raw⟩ :=
    exists_delta_levantErrorField_le_half_neg hm hSp_compact hΦ_cont hc₁
      (fun ξ hξ w hw ↦ hdiss_unit ξ hξ.1 w hw)
  set δ_noise : ℝ := min 1 δ_raw
  have hδ_pos : 0 < δ_noise := lt_min zero_lt_one hδ_raw_pos
  have hδ_le1 : δ_noise ≤ 1 := min_le_left _ _
  have hδ_le_raw : δ_noise ≤ δ_raw := min_le_right _ _
  refine ⟨κ, V, gradV, c₁ / 2, Ccoord, δ_noise, hκ_pos, hκ_last, half_pos hc₁, hCcoord, hδ_pos,
    hV0, hV_nn, hV_pos, hV_hom, hV_coord, hV_fderiv, hgradV_cont, ?_⟩
  intro η n_t x w hη hn_le hw hV_gt
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp_pos : (0 : ℝ) < (p : ℝ) := by dsimp only [p]; positivity
  have hv_pos : 0 < V x := lt_of_le_of_lt
    (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg hη _)) hV_gt
  set ρ : ℝ := (V x) ^ (1 / (p : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hv_pos _
  have hρ_pow_p : ρ ^ p = V x := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hv_pos.le, one_div_mul_cancel hp_pos.ne',
      Real.rpow_one]
  let ξ : Fin m → ℝ := levantDilate ρ⁻¹ x
  have hx_eq : x = levantDilate ρ ξ := (levantDilate_cancel_inv hρ_pos.ne' x).symm
  have hVξ : V ξ = 1 := by
    have h1 := hV_hom (inv_pos.mpr hρ_pos) x
    rw [inv_pow, hρ_pow_p] at h1
    exact h1.trans (inv_mul_cancel₀ hv_pos.ne')
  rw [hx_eq] at hw
  obtain ⟨hw_ξ, hdil_w⟩ := mem_levantErrorField_scale_inv hρ_pos hw
  set w_ξ : Fin m → ℝ := fun i ↦ (ρ⁻¹) ^ (m - 1 - i.val) * w i
  set ν_n : ℝ := (ρ⁻¹) ^ m * n_t
  have hν_le_δ : |ν_n| ≤ δ_noise := by
    dsimp only [ν_n]
    rw [abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hρ_pos) m), inv_pow]
    have hρm_gt : δ_noise⁻¹ * η ≤ ρ ^ m := by
      rcases hη.eq_or_lt with rfl | hη_pos
      · rw [mul_zero]; exact (pow_pos hρ_pos m).le
      · have hpow_m := Real.rpow_lt_rpow
          (mul_nonneg (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg hη_pos.le _))
          hV_gt (div_pos hm_pos hp_pos)
        have hlhs : (δ_noise ^ (-(p : ℝ) / (m : ℝ)) * η ^ ((p : ℝ) / (m : ℝ))) ^
            ((m : ℝ) / (p : ℝ)) = δ_noise⁻¹ * η := by
          rw [Real.mul_rpow (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg hη_pos.le _),
            ← Real.rpow_mul hδ_pos.le, ← Real.rpow_mul hη_pos.le,
            show (-(p : ℝ) / (m : ℝ)) * ((m : ℝ) / (p : ℝ)) = -1 by
              field_simp [hm_pos.ne', hp_pos.ne'],
            show ((p : ℝ) / (m : ℝ)) * ((m : ℝ) / (p : ℝ)) = 1 by
              field_simp [hm_pos.ne', hp_pos.ne'],
            Real.rpow_neg_one, Real.rpow_one]
        have hrhs : (V x) ^ ((m : ℝ) / (p : ℝ)) = ρ ^ m := by
          dsimp only [ρ]
          rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hv_pos.le, one_div_mul_eq_div]
        rw [hlhs, hrhs] at hpow_m
        exact hpow_m.le
    have hη_le : η ≤ δ_noise * ρ ^ m := by
      calc η = δ_noise * (δ_noise⁻¹ * η) := by field_simp [hδ_pos.ne']
        _ ≤ δ_noise * ρ ^ m := mul_le_mul_of_nonneg_left hρm_gt hδ_pos.le
    calc (ρ ^ m)⁻¹ * |n_t| ≤ (ρ ^ m)⁻¹ * η :=
          mul_le_mul_of_nonneg_left hn_le (inv_nonneg.mpr (pow_pos hρ_pos m).le)
      _ ≤ (ρ ^ m)⁻¹ * (δ_noise * ρ ^ m) :=
          mul_le_mul_of_nonneg_left hη_le (inv_nonneg.mpr (pow_pos hρ_pos m).le)
      _ = δ_noise := by field_simp [(pow_pos hρ_pos m).ne']
  have hmem_Sp : (ξ, ν_n) ∈ S_prod :=
    ⟨hVξ, abs_le.mp (hν_le_δ.trans hδ_le1)⟩
  have hgrad_ξ : gradV ξ w_ξ ≤ -(c₁ / 2) :=
    hδ_raw ξ ν_n hmem_Sp (hν_le_δ.trans hδ_le_raw) w_ξ hw_ξ
  have heuler := fderiv_levantDilate_eq hV_hom hV_fderiv hρ_pos ξ w_ξ
  rw [← hx_eq, hdil_w, map_smul, smul_eq_mul] at heuler
  have hgrad_x : gradV x w = ρ ^ (p - 1) * gradV ξ w_ξ := by
    have hp1 : p = (p - 1) + 1 := by dsimp only [p]; omega
    have h1 : ρ * gradV x w = ρ * (ρ ^ (p - 1) * gradV ξ w_ξ) := by
      calc ρ * gradV x w = ρ ^ p * gradV ξ w_ξ := heuler
        _ = (ρ ^ (p - 1) * ρ) * gradV ξ w_ξ := by rw [← pow_succ, ← hp1]
        _ = ρ * (ρ ^ (p - 1) * gradV ξ w_ξ) := by ring
    exact mul_left_cancel₀ hρ_pos.ne' h1
  have hρ_pm1 : ρ ^ (p - 1) = (V x) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast _ (p - 1), ← Real.rpow_mul hv_pos.le, one_div_mul_eq_div]
  rw [hgrad_x, hρ_pm1]
  exact (mul_le_mul_of_nonneg_left hgrad_ξ (Real.rpow_nonneg hv_pos.le _)).trans_eq (by ring)

/-- Non-degenerate noiseless witness instantiating `ODE.exists_levantLyapunov` at `L = 1` for every
order `1 ≤ m`. -/
theorem levant_noiseless_lyapunov_witness (m : ℕ) (hm : 1 ≤ m) :
    ∃ (κ : Fin m → ℝ) (V : (Fin m → ℝ) → ℝ) (gradV : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ)
      (c₀ : ℝ),
      (∀ i : Fin m, 0 < κ i) ∧ 1 < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      0 < c₀ ∧ V 0 = 0 ∧
      (∀ x : Fin m → ℝ, HasFDerivAt V (gradV x) x) ∧
      ∀ {x w : Fin m → ℝ}, x ≠ 0 → w ∈ levantErrorField m 1 κ 0 x →
        gradV x w ≤ -c₀ * (V x) ^ (((4 * m - 1 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ)) := by
  obtain ⟨κ, V, gradV, c₀, _, δ_noise, hκ_pos, hκ_last, hc₀, _, hδ, hV0, _, hV_pos,
    _, _, hV_fderiv, _, hdiss⟩ := exists_levantLyapunov m hm zero_le_one
  refine ⟨κ, V, gradV, c₀, hκ_pos, hκ_last, hc₀, hV0, hV_fderiv, fun {x w} hx hw ↦ ?_⟩
  have h0_pow : (0 : ℝ) ^ (((4 * m : ℕ) : ℝ) / (m : ℝ)) = 0 :=
    Real.zero_rpow (div_pos (by positivity) (Nat.cast_pos.mpr hm)).ne'
  have hv_gt : δ_noise ^ (-(((4 * m : ℕ) : ℝ) / (m : ℝ))) *
      (0 : ℝ) ^ (((4 * m : ℕ) : ℝ) / (m : ℝ)) < V x := by
    rw [h0_pow, mul_zero]; exact hV_pos x hx
  have hd := hdiss (η := 0) (n_t := 0) le_rfl (by simp) hw
    (by simpa only [neg_div] using hv_gt)
  simpa using hd

end RecursiveLyapunov

end ODE

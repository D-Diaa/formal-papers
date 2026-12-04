module

public import PaperLib.Analysis.SemilinearEllipticSplitting.GroundState.Defs

/-!
# Mass-Subcritical Ground-State Rescaling and Vector Yukawa Gradient Asymptotics

Unconditional mass-subcritical rescaling laws for autonomous whole-space focusing nonlinear
Schrödinger ground states on $\mathbb{R}^N$, together with Yukawa prefactor limits, scalar radial
decay, and vector Yukawa gradient asymptotics as $\|x\| \to \infty$.

## Main declarations

* `TauCeti.IsAutonomousGroundStateAt.rescaled_mem_massSphere`,
  `TauCeti.IsAutonomousGroundStateAt.rescaled_isAutonomousLimitSol`,
  `TauCeti.IsAutonomousGroundStateAt.rescaled_freq_pos`,
  `TauCeti.IsAutonomousGroundStateAt.rescaled_bddBelow`,
  `TauCeti.IsAutonomousGroundStateAt.autonomousEnergy_rescaledGroundState`,
  `TauCeti.IsAutonomousGroundStateAt.sInf_autonomousEnergy_rescaled`,
  `TauCeti.IsAutonomousGroundStateAt.rescaled_energy_neg`: exact mass-subcritical rescaling laws.
* `TauCeti.tendsto_rescaledYukawaPrefactor_one`,
  `TauCeti.IsMassSubcritical.tendsto_rescaledYukawaPrefactor_zero_right`,
  `TauCeti.IsAutonomousGroundStateAt.tendsto_rescaledGroundStateRad_yukawa`,
  `TauCeti.IsAutonomousGroundStateAt.tendsto_deriv_rescaledGroundStateRad_yukawa`,
  `TauCeti.IsAutonomousGroundStateAt.tendsto_gradient_yukawa`,
  `TauCeti.IsAutonomousGroundStateAt.tendsto_gradient_rescaled_yukawa`: Yukawa prefactor limits,
  scalar radial decay, and vector Yukawa gradient asymptotics on $\mathbb{R}^N$.
-/

public section
noncomputable section

namespace TauCeti

open Bornology Filter _root_.MeasureTheory Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2
local notation "H¹(" Ω ")" => W1p volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Exact mass-subcritical rescaling and vector Yukawa gradient asymptotics -/

section RescalingAndYukawa

private lemma rescaledGroundState_of_pos {N : ℕ} (p : ℝ) (w : H₀¹(⊤Ω[N])) {k : ℝ} (hk : 0 < k) :
    rescaledGroundState p w k =
      (k ^ (massSubcriticalScaleExp N p / (p - 2))) •
        W1p0.dilateUniv (N := N) (k ^ (massSubcriticalScaleExp N p / 2))
          (Real.rpow_pos_of_pos hk _) w :=
  (rescaledGroundState_def p w k).trans (dite_eq_left hk)

private lemma massSubcritical_scale_eq {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    massSubcriticalScaleExp N p = 2 * (p - 2) / (4 - (N : ℝ) * (p - 2)) ∧
      massSubcriticalScaleExp N p / (p - 2) = 2 / (4 - (N : ℝ) * (p - 2)) ∧
      4 - (N : ℝ) * (p - 2) ≠ 0 := by
  have hp' := isMassSubcritical_iff.mp hp
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp'.2.1).ne'
  have hden : 4 - (N : ℝ) * (p - 2) ≠ 0 := hp.four_sub_dim_mul_sub_two_pos.ne'
  have hs := massSubcriticalScaleExp_eq_div hp'.1 p
  refine ⟨hs, ?_, hden⟩
  rw [hs, div_div, mul_comm (4 - (N : ℝ) * (p - 2)) (p - 2), ← div_div, mul_div_cancel_right₀ _ hp2]

private lemma exp_sub_half_dim {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    massSubcriticalScaleExp N p / (p - 2) - (N : ℝ) * (massSubcriticalScaleExp N p / 2) / 2 =
      1 / 2 := by
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq hp
  rw [hsp, hs]
  field_simp [hden]
  ring

private lemma exp_grad_sq {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    2 * (massSubcriticalScaleExp N p / (p - 2) +
      (1 - (N : ℝ) / 2) * (massSubcriticalScaleExp N p / 2)) =
      1 + massSubcriticalScaleExp N p := by
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq hp
  rw [hsp, hs]
  field_simp [hden]
  ring

private lemma exp_pot_rpow {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    p * (massSubcriticalScaleExp N p / (p - 2)) - (N : ℝ) * (massSubcriticalScaleExp N p / 2) =
      1 + massSubcriticalScaleExp N p := by
  obtain ⟨hs, hsp, hden⟩ := massSubcritical_scale_eq hp
  rw [hsp, hs]
  field_simp [hden]
  ring

private lemma exp_nonlin_ratio {N : ℕ} {p : ℝ} (hp : IsMassSubcritical N p) :
    (p - 1) * (massSubcriticalScaleExp N p / (p - 2)) =
      massSubcriticalScaleExp N p / (p - 2) + massSubcriticalScaleExp N p := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr (isMassSubcritical_iff.mp hp).2.1).ne'
  field_simp [hp2]
  ring

private lemma rpow_scale_l2 {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    k ^ (massSubcriticalScaleExp N p / (p - 2)) *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (-(N : ℝ) / 2) = √k := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_add hk, Real.sqrt_eq_rpow]
  congr 1
  have h := exp_sub_half_dim hp
  linarith

private lemma rpow_scale_grad_sq {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    (k ^ (massSubcriticalScaleExp N p / (p - 2)) *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (1 - (N : ℝ) / 2)) ^ 2 =
      k ^ (1 + massSubcriticalScaleExp N p) := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_add hk, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hk.le]
  congr 1
  have h := exp_grad_sq hp
  push_cast
  linarith

private lemma rpow_scale_pot {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    (k ^ (massSubcriticalScaleExp N p / (p - 2))) ^ p *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (-(N : ℝ)) =
      k ^ (1 + massSubcriticalScaleExp N p) := by
  rw [← Real.rpow_mul hk.le, ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
  congr 1
  have h := exp_pot_rpow hp
  linarith

private lemma norm_value_rescaled {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k)
    (u : H₀¹(⊤Ω[N])) :
    ‖W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N]))‖ =
      √k * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := by
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hval : W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N])) =
      c • W1p.value (v : H¹(⊤Ω[N])) := by
    rw [rescaledGroundState_of_pos p u hk]
    exact W1p.value_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) c (v : H¹(⊤Ω[N]))
  rw [hval, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)]
  calc c * ‖W1p.value (v : H¹(⊤Ω[N]))‖
      = c * (t ^ (-(N : ℝ) / 2) * ‖W1p.value (u : H¹(⊤Ω[N]))‖) :=
        congrArg (c * ·) (W1p0.norm_value_dilateUniv (N := N) t ht u)
    _ = (c * t ^ (-(N : ℝ) / 2)) * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := (mul_assoc _ _ _).symm
    _ = √k * ‖W1p.value (u : H¹(⊤Ω[N]))‖ := congrArg (· * _) (rpow_scale_l2 hp hk)

private lemma norm_gradient_rescaled_sq {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    ‖W1p.gradient (rescaledGroundState p u k : H¹(⊤Ω[N]))‖ ^ 2 =
      k ^ (1 + massSubcriticalScaleExp N p) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := by
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht u
  have hgrad : W1p.gradient (rescaledGroundState p u k : H¹(⊤Ω[N])) =
      c • W1p.gradient (v : H¹(⊤Ω[N])) := by
    rw [rescaledGroundState_of_pos p u hk]
    exact W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) c (v : H¹(⊤Ω[N]))
  rw [hgrad, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hk.le _)]
  have hng : ‖W1p.gradient (v : H¹(⊤Ω[N]))‖ =
      t ^ (1 - (N : ℝ) / 2) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ :=
    W1p0.norm_gradient_dilateUniv (N := N) t ht u
  calc (c * ‖W1p.gradient (v : H¹(⊤Ω[N]))‖) ^ 2
      = ((c * t ^ (1 - (N : ℝ) / 2)) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖) ^ 2 := by
        rw [hng, mul_assoc]
    _ = (c * t ^ (1 - (N : ℝ) / 2)) ^ 2 * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 := mul_pow _ _ 2
    _ = k ^ (1 + massSubcriticalScaleExp N p) * ‖W1p.gradient (u : H¹(⊤Ω[N]))‖ ^ 2 :=
        congrArg (· * _) (rpow_scale_grad_sq hp hk)

private lemma integral_abs_rpow_smul_dilate {N : ℕ} {c t p : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f g : ℝ^[N] → ℝ} (hae : f =ᵐ[volume] fun x ↦ c * g (t • x)) :
    (∫ x : ℝ^[N], |f x| ^ p) = c ^ p * t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], |g x| ^ p := by
  have heq : (fun x : ℝ^[N] ↦ |f x| ^ p) =ᵐ[volume] fun x ↦ c ^ p * |g (t • x)| ^ p :=
    hae.mono fun x hx ↦ by
      dsimp only
      rw [hx, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  rw [integral_congr_ae heq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun x ↦ |g x| ^ p) t (hR := ht.le),
    finrank_euclideanSpace_fin, smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast, ← mul_assoc]

private lemma integral_abs_rpow_rescaled {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    (∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (rescaledGroundState p u k : H¹(⊤Ω[N])) x| ^ p) =
      k ^ (1 + massSubcriticalScaleExp N p) *
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (u : H¹(⊤Ω[N])) x| ^ p := by
  simp only [Opens.coe_top, setIntegral_univ]
  rw [integral_abs_rpow_smul_dilate (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos hk _)
    (value_rescaledGroundState_ae p u hk), rpow_scale_pot hp hk]

private lemma autonomousEnergy_rescaled_any {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p)
    (hk : 0 < k) (u : H₀¹(⊤Ω[N])) :
    autonomousEnergy ⊤Ω[N] p (rescaledGroundState p u k) =
      k ^ (1 + massSubcriticalScaleExp N p) * autonomousEnergy ⊤Ω[N] p u := by
  rw [autonomousEnergy_def, autonomousEnergy_def, norm_gradient_rescaled_sq hp hk u,
    integral_abs_rpow_rescaled hp hk u]
  ring

private lemma rescaledGroundState_mem_massSphere_any {N : ℕ} {p ρ k : ℝ}
    (hp : IsMassSubcritical N p) (hk : 0 < k) {u : H₀¹(⊤Ω[N])} (hu : u ∈ massSphere ⊤Ω[N] ρ) :
    rescaledGroundState p u k ∈ massSphere ⊤Ω[N] (√k * ρ) := by
  rw [mem_massSphere_iff, norm_value_rescaled hp hk u, mem_massSphere_iff.mp hu]

private lemma integral_comp_smul_real {N : ℕ} {t : ℝ} (ht : 0 < t) (g : ℝ^[N] → ℝ) :
    (∫ x : ℝ^[N], g (t • x)) = t ^ (-(N : ℝ)) * ∫ x : ℝ^[N], g x := by
  rw [Measure.integral_comp_smul_of_nonneg volume g t (hR := ht.le), finrank_euclideanSpace_fin,
    smul_eq_mul, Real.rpow_neg ht.le, Real.rpow_natCast]

private lemma inner_l2_scale_real {N : ℕ} {c t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ c * f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (c * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ c * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢
      rw [hxf, hxg, ← smul_eq_mul c, real_inner_smul_left])
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), mul_assoc]

private lemma integrable_and_integral_nonlin_scale {N : ℕ} {p c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : ℝ^[N] → ℝ}
    (hf : f₁ =ᵐ[volume] fun x ↦ c * f₂ (t • x))
    (hg : g₁ =ᵐ[volume] fun x ↦ g₂ (t • x))
    (hint : Integrable (fun x : ℝ^[N] ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x) volume) :
    Integrable (fun x : ℝ^[N] ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) volume ∧
      (∫ x : ℝ^[N], |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =
        (c ^ (p - 1) * t ^ (-(N : ℝ))) * ∫ x : ℝ^[N], |f₂ x| ^ (p - 2) * f₂ x * g₂ x := by
  have hc_pow : c ^ (p - 2) * c = c ^ (p - 1) := by
    calc c ^ (p - 2) * c = c ^ (p - 2) * c ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = c ^ ((p - 2) + 1) := (Real.rpow_add hc (p - 2) 1).symm
      _ = c ^ (p - 1) := by congr 1; ring
  have hae : (fun x : ℝ^[N] ↦ |f₁ x| ^ (p - 2) * f₁ x * g₁ x) =ᵐ[volume]
      fun x ↦ c ^ (p - 1) * (|f₂ (t • x)| ^ (p - 2) * f₂ (t • x) * g₂ (t • x)) :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only
      rw [hxf, hxg, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), ← hc_pow]
      ring)
  have hint_comp : Integrable
      (fun x : ℝ^[N] ↦ |f₂ (t • x)| ^ (p - 2) * f₂ (t • x) * g₂ (t • x)) volume :=
    hint.comp_smul ht.ne'
  refine ⟨(hint_comp.const_mul (c ^ (p - 1))).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ |f₂ x| ^ (p - 2) * f₂ x * g₂ x), mul_assoc]

private lemma weak_scale_alg {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ lam c t rN : ℝ}
    (ha : a₁ = c * t * t * rN * a₂) (hb : b₁ = c * rN * b₂)
    (hc1 : c₁ = 0) (hc2 : c₂ = 0) (hd : d₁ = c * t ^ 2 * rN * d₂)
    (h0 : a₂ + lam * b₂ + c₂ = d₂) :
    a₁ + (t ^ 2 * lam) * b₁ + c₁ = d₁ := by
  rw [ha, hb, hc1, hd]
  rw [hc2] at h0
  have h0' : d₂ = a₂ + lam * b₂ := by linarith
  rw [h0']
  ring

private lemma gradient_rescaled_ae {N : ℕ} {p k : ℝ} (hk : 0 < k) (w : H₀¹(⊤Ω[N])) :
    (W1p.gradient (rescaledGroundState p w k : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ (k ^ (massSubcriticalScaleExp N p / (p - 2)) *
        k ^ (massSubcriticalScaleExp N p / 2)) •
        W1p.gradient (w : H¹(⊤Ω[N])) ((k ^ (massSubcriticalScaleExp N p / 2)) • x) := by
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t ht w
  have hgrad : W1p.gradient (rescaledGroundState p w k : H¹(⊤Ω[N])) =
      c • W1p.gradient (v : H¹(⊤Ω[N])) := by
    rw [rescaledGroundState_of_pos p w hk]
    exact W1p.gradient_smul (mu := volume) (Omega := ⊤Ω[N]) (p := 2) c (v : H¹(⊤Ω[N]))
  rw [hgrad]
  have hsmul := Lp.coeFn_smul c (W1p.gradient (v : H¹(⊤Ω[N])))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsmul
  have hdil := W1p0.gradient_dilateUniv_ae (N := N) t ht w
  filter_upwards [hsmul, hdil] with x hx1 hx2
  rw [hx1, Pi.smul_apply, hx2, smul_smul]

private lemma eq_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (v : H₀¹(⊤Ω[N])) :
    v = W1p0.dilateUniv (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v) := by
  simpa only [W1p0.dilateUniv_symm] using
    ((W1p0.dilateUniv (N := N) t ht).apply_symm_apply v).symm

private lemma value_eq_ae_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (v : H₀¹(⊤Ω[N])) :
    (W1p.value (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ) =ᵐ[volume]
      fun x ↦ W1p.value (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v : H¹(⊤Ω[N])) (t • x) := by
  have h := congrArg (fun w : H₀¹(⊤Ω[N]) ↦ (W1p.value (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ))
    (eq_dilate_inv ht v)
  rw [h]
  exact W1p0.value_dilateUniv_ae (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v)

private lemma gradient_eq_ae_dilate_inv {N : ℕ} {t : ℝ} (ht : 0 < t) (v : H₀¹(⊤Ω[N])) :
    (W1p.gradient (v : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]) =ᵐ[volume]
      fun x ↦ t • W1p.gradient (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v : H¹(⊤Ω[N]))
        (t • x) := by
  have h := congrArg (fun w : H₀¹(⊤Ω[N]) ↦ (W1p.gradient (w : H¹(⊤Ω[N])) : ℝ^[N] → ℝ^[N]))
    (eq_dilate_inv ht v)
  rw [h]
  exact W1p0.gradient_dilateUniv_ae (N := N) t ht (W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v)

private lemma inner_gradient_scale_vec {N : ℕ} {c t : ℝ} (ht : 0 < t)
    {f₁ g₁ f₂ g₂ : Lp ℝ^[N] 2 (volume.restrict (⊤Ω[N] : Set ℝ^[N]))}
    (hf : (f₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ (c * t) • f₂ (t • x))
    (hg : (g₁ : ℝ^[N] → ℝ^[N]) =ᵐ[volume] fun x ↦ t • g₂ (t • x)) :
    ⟪f₁, g₁⟫_ℝ = (c * t * t * t ^ (-(N : ℝ))) * ⟪f₂, g₂⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  simp only [Opens.coe_top, setIntegral_univ]
  have hae : (fun x : ℝ^[N] ↦ ⟪f₁ x, g₁ x⟫_ℝ) =ᵐ[volume]
      fun x ↦ (c * t * t) * ⟪f₂ (t • x), g₂ (t • x)⟫_ℝ :=
    hf.mp (hg.mono fun x hxg hxf ↦ by
      dsimp only at hxf hxg ⊢
      rw [hxf, hxg, real_inner_smul_left, real_inner_smul_right]
      ring)
  rw [integral_congr_ae hae, integral_const_mul,
    integral_comp_smul_real ht (fun x ↦ ⟪f₂ x, g₂ x⟫_ℝ), ← mul_assoc]

/-- Mass-sphere membership of the rescaled ground state $w_{k\rho^2} \in
S_{\sqrt{k}\,\rho}(\mathbb{R}^N)$. -/
theorem IsAutonomousGroundStateAt.rescaled_mem_massSphere {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) :
    rescaledGroundState p w k ∈ massSphere ⊤Ω[N] (√k * ρ) :=
  rescaledGroundState_mem_massSphere_any hp hk (isAutonomousGroundStateAt_iff.mp hw).1.1

private lemma rescaled_nonlin_rel {N : ℕ} {p k : ℝ} (hp : IsMassSubcritical N p) (hk : 0 < k) :
    (k ^ (massSubcriticalScaleExp N p / 2)) ^ 2 = k ^ massSubcriticalScaleExp N p ∧
      (k ^ (massSubcriticalScaleExp N p / (p - 2))) ^ (p - 1) =
        k ^ (massSubcriticalScaleExp N p / (p - 2)) *
          (k ^ (massSubcriticalScaleExp N p / 2)) ^ 2 := by
  have ht2 : (k ^ (massSubcriticalScaleExp N p / 2)) ^ 2 = k ^ massSubcriticalScaleExp N p := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk.le]
    congr 1; push_cast; ring
  refine ⟨ht2, ?_⟩
  rw [ht2, ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
  congr 1
  have h := exp_nonlin_ratio hp
  linarith

/-- Autonomous whole-space weak solvability of the rescaled ground state $w_{k\rho^2}$ at
frequency $\lambda_{k\rho^2} = k^{s(N,p)} \lambda_\infty$. -/
theorem IsAutonomousGroundStateAt.rescaled_isAutonomousLimitSol {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) :
    IsAutonomousLimitSol p (rescaledGroundStateFreq N p lam_inf k)
      (rescaledGroundState p w k) := by
  rw [isAutonomousLimitSol_iff, isWeakSchrodingerSol_iff]
  intro v
  let c : ℝ := k ^ (massSubcriticalScaleExp N p / (p - 2))
  let t : ℝ := k ^ (massSubcriticalScaleExp N p / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos hk _
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  let v' : H₀¹(⊤Ω[N]) := W1p0.dilateUniv (N := N) t⁻¹ (inv_pos.mpr ht) v
  have hsol :=
    (isWeakSchrodingerSol_iff.mp (isAutonomousLimitSol_iff.mp
      (isAutonomousGroundStateAt_iff.mp hw).1.2.1)) v'
  have hint_w : Integrable (fun x : ℝ^[N] ↦ |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
      W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x) volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hsol.2.1
  have hnonlin := integrable_and_integral_nonlin_scale hc ht
    (value_rescaledGroundState_ae p w hk) (value_eq_ae_dilate_inv ht v) hint_w
  refine ⟨by simp only [Pi.zero_apply, zero_mul]; exact integrable_zero ℝ^[N] ℝ _, ?_, ?_⟩
  · simpa only [Opens.coe_top, Measure.restrict_univ] using hnonlin.1
  · obtain ⟨ht2, hc_rel⟩ := rescaled_nonlin_rel hp hk
    have hgrad := inner_gradient_scale_vec ht
      (gradient_rescaled_ae (p := p) hk w) (gradient_eq_ae_dilate_inv ht v)
    have hval := inner_l2_scale_real ht
      (value_rescaledGroundState_ae p w hk) (value_eq_ae_dilate_inv ht v)
    have hlam : rescaledGroundStateFreq N p lam_inf k = t ^ 2 * lam_inf := by
      rw [rescaledGroundStateFreq_def, ht2]
    have hc_mul : c ^ (p - 1) * t ^ (-(N : ℝ)) = c * t ^ 2 * t ^ (-(N : ℝ)) :=
      congrArg (· * t ^ (-(N : ℝ))) hc_rel
    have hd : (∫ x in (⊤Ω[N] : Set ℝ^[N]),
        |W1p.value (rescaledGroundState p w k : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (rescaledGroundState p w k : H¹(⊤Ω[N])) x * W1p.value (v : H¹(⊤Ω[N])) x) =
      (c * t ^ 2 * t ^ (-(N : ℝ))) *
        ∫ x in (⊤Ω[N] : Set ℝ^[N]), |W1p.value (w : H¹(⊤Ω[N])) x| ^ (p - 2) *
          W1p.value (w : H¹(⊤Ω[N])) x * W1p.value (v' : H¹(⊤Ω[N])) x := by
      simp only [Opens.coe_top, setIntegral_univ]
      exact hnonlin.2.trans (congrArg (· * _) hc_mul)
    have hsol' := hsol.2.2
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hsol'
    rw [hlam]
    exact weak_scale_alg hgrad hval
      (by simp only [Pi.zero_apply, zero_mul, integral_zero]) rfl hd hsol'

/-- Strict positivity of the rescaled ground-state frequency $\lambda_{k\rho^2} > 0$. -/
theorem IsAutonomousGroundStateAt.rescaled_freq_pos {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) {k : ℝ} (hk : 0 < k) :
    0 < rescaledGroundStateFreq N p lam_inf k := by
  rw [rescaledGroundStateFreq_def]
  exact mul_pos (Real.rpow_pos_of_pos hk _) (isAutonomousGroundStateAt_iff.mp hw).1.2.2.1

private lemma rescaled_energy_le_of_mem_massSphere {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) {u : H₀¹(⊤Ω[N])}
    (hu : u ∈ massSphere ⊤Ω[N] (√k * ρ)) :
    rescaledGroundStateEnergy N p m k ≤ autonomousEnergy ⊤Ω[N] p u := by
  have hw' := isAutonomousGroundStateAt_iff.mp hw
  have hu0 : rescaledGroundState p u k⁻¹ ∈ massSphere ⊤Ω[N] ρ := by
    have h := rescaledGroundState_mem_massSphere_any hp (inv_pos.mpr hk) hu
    rwa [← mul_assoc, ← Real.sqrt_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hk.ne',
      Real.sqrt_one, one_mul] at h
  have hle : m ≤ autonomousEnergy ⊤Ω[N] p (rescaledGroundState p u k⁻¹) := by
    rw [hw'.2.1.2.2.1]
    exact csInf_le hw'.2.1.1 ⟨_, hu0, rfl⟩
  rw [autonomousEnergy_rescaled_any hp (inv_pos.mpr hk) u, Real.inv_rpow hk.le] at hle
  rw [rescaledGroundStateEnergy_def]
  have hpos : 0 < k ^ (1 + massSubcriticalScaleExp N p) := Real.rpow_pos_of_pos hk _
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-- Lower boundedness of $E_\infty$ on $S_{\sqrt{k}\,\rho}(\mathbb{R}^N)$. -/
theorem IsAutonomousGroundStateAt.rescaled_bddBelow {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) :
    BddBelow (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] (√k * ρ)) :=
  ⟨rescaledGroundStateEnergy N p m k, by
    rintro _ ⟨u, hu, rfl⟩
    exact rescaled_energy_le_of_mem_massSphere hw hp hk hu⟩

/-- Exact energy identity $E_\infty(w_{k\rho^2}) = m_{k\rho^2} = k^{1+s} m$. -/
theorem IsAutonomousGroundStateAt.autonomousEnergy_rescaledGroundState {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) :
    autonomousEnergy ⊤Ω[N] p (rescaledGroundState p w k) =
      rescaledGroundStateEnergy N p m k := by
  rw [autonomousEnergy_rescaled_any hp hk w, ← (isAutonomousGroundStateAt_iff.mp hw).2.1.2.1,
    rescaledGroundStateEnergy_def]

/-- Exact infimum identity
$m_{k\rho^2} = \inf_{u \in S_{\sqrt{k}\,\rho}(\mathbb{R}^N)} E_\infty(u)$. -/
theorem IsAutonomousGroundStateAt.sInf_autonomousEnergy_rescaled {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁)
    (hp : IsMassSubcritical N p) {k : ℝ} (hk : 0 < k) :
    rescaledGroundStateEnergy N p m k =
      sInf (autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] (√k * ρ)) := by
  have hmem : rescaledGroundStateEnergy N p m k ∈
      autonomousEnergy ⊤Ω[N] p '' massSphere ⊤Ω[N] (√k * ρ) :=
    ⟨rescaledGroundState p w k, hw.rescaled_mem_massSphere hp hk,
      hw.autonomousEnergy_rescaledGroundState hp hk⟩
  refine le_antisymm (le_csInf ⟨_, hmem⟩ ?_) (csInf_le (hw.rescaled_bddBelow hp hk) hmem)
  rintro _ ⟨u, hu, rfl⟩
  exact rescaled_energy_le_of_mem_massSphere hw hp hk hu

/-- Strict negativity of the rescaled ground-state energy $m_{k\rho^2} < 0$. -/
theorem IsAutonomousGroundStateAt.rescaled_energy_neg {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) {k : ℝ} (hk : 0 < k) :
    rescaledGroundStateEnergy N p m k < 0 := by
  rw [rescaledGroundStateEnergy_def]
  exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hk _)
    (isAutonomousGroundStateAt_iff.mp hw).2.1.2.2.2.1

/-- Limit $\lim_{k \to 1} c_k = c_1$ for the rescaled Yukawa prefactor. -/
theorem tendsto_rescaledYukawaPrefactor_one (N : ℕ) (p c₁ : ℝ) :
    Tendsto (rescaledYukawaPrefactor N p c₁) (𝓝 1) (𝓝 c₁) := by
  have hcont : ContinuousAt
      (fun k : ℝ ↦ k ^ (massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4))) 1 :=
    Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
  have hlim : Tendsto
      (fun k : ℝ ↦ c₁ * k ^ (massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4)))
      (𝓝 1) (𝓝 (c₁ * (1 : ℝ) ^ (massSubcriticalScaleExp N p *
        (1 / (p - 2) - ((N : ℝ) - 1) / 4)))) :=
    tendsto_const_nhds.mul hcont.tendsto
  rw [Real.one_rpow, mul_one] at hlim
  exact hlim.congr fun k ↦ (rescaledYukawaPrefactor_def N p c₁ k).symm

/-- Right-hand limit $\lim_{k \to 0^+} c_k = 0$ in the mass-subcritical regime. -/
theorem IsMassSubcritical.tendsto_rescaledYukawaPrefactor_zero_right {N : ℕ} {p : ℝ}
    (hp : IsMassSubcritical N p) (c₁ : ℝ) :
    Tendsto (rescaledYukawaPrefactor N p c₁) (𝓝[>] 0) (𝓝 0) := by
  have hγ : 0 < massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4) :=
    mul_pos hp.massSubcriticalScaleExp_pos hp.inv_sub_two_sub_dim_div_four_pos
  have hpow : Tendsto
      (fun k : ℝ ↦ k ^ (massSubcriticalScaleExp N p * (1 / (p - 2) - ((N : ℝ) - 1) / 4)))
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero hγ
  have hlim := tendsto_const_nhds (x := c₁).mul hpow
  rw [mul_zero] at hlim
  exact hlim.congr fun k ↦ (rescaledYukawaPrefactor_def N p c₁ k).symm

private lemma yukawa_prefactor_mul_rpow {N : ℕ} {p c₁ k : ℝ} (hk : 0 < k) :
    rescaledYukawaPrefactor N p c₁ k *
      (k ^ (massSubcriticalScaleExp N p / 2)) ^ (((N : ℝ) - 1) / 2) =
      c₁ * k ^ (massSubcriticalScaleExp N p / (p - 2)) := by
  rw [rescaledYukawaPrefactor_def, mul_assoc, ← Real.rpow_mul hk.le, ← Real.rpow_add hk]
  congr 2
  ring

private lemma sqrt_rescaled_freq {N : ℕ} {p lam_inf k : ℝ} (hk : 0 < k) :
    √(rescaledGroundStateFreq N p lam_inf k) =
      k ^ (massSubcriticalScaleExp N p / 2) * √lam_inf := by
  rw [rescaledGroundStateFreq_def, Real.sqrt_mul (Real.rpow_nonneg hk.le _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]
  congr 2
  ring

/-- Scalar Yukawa decay limit for the rescaled radial profile $w_{k\rho^2,\mathrm{rad}}$. -/
theorem IsAutonomousGroundStateAt.tendsto_rescaledGroundStateRad_yukawa {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ rescaledGroundStateRad N p w_rad k r *
        Real.exp (√(rescaledGroundStateFreq N p lam_inf k) * r) * r ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 (rescaledYukawaPrefactor N p c₁ k)) := by
  set t := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  have hcomp : Tendsto (fun r : ℝ ↦
      (w_rad (t * r) * Real.exp (√lam_inf * (t * r)) * (t * r) ^ (((N : ℝ) - 1) / 2)))
      atTop (𝓝 c₁) :=
    (isAutonomousGroundStateAt_iff.mp hw).2.2.2.1.comp (tendsto_id.const_mul_atTop ht)
  have hfac : k ^ (massSubcriticalScaleExp N p / (p - 2)) * t ^ (-(((N : ℝ) - 1) / 2)) * c₁ =
      rescaledYukawaPrefactor N p c₁ k := by
    have hmul := yukawa_prefactor_mul_rpow (N := N) (p := p) (c₁ := c₁) hk
    have htp : 0 < t ^ (((N : ℝ) - 1) / 2) := Real.rpow_pos_of_pos ht _
    rw [Real.rpow_neg ht.le]
    apply mul_right_cancel₀ htp.ne'
    calc k ^ (massSubcriticalScaleExp N p / (p - 2)) * (t ^ (((N : ℝ) - 1) / 2))⁻¹ * c₁ *
          t ^ (((N : ℝ) - 1) / 2)
        = c₁ * k ^ (massSubcriticalScaleExp N p / (p - 2)) *
          ((t ^ (((N : ℝ) - 1) / 2))⁻¹ * t ^ (((N : ℝ) - 1) / 2)) := by ring
      _ = c₁ * k ^ (massSubcriticalScaleExp N p / (p - 2)) := by
          rw [inv_mul_cancel₀ htp.ne', mul_one]
      _ = rescaledYukawaPrefactor N p c₁ k * t ^ (((N : ℝ) - 1) / 2) := hmul.symm
  have hlim := (tendsto_const_nhds (x := k ^ (massSubcriticalScaleExp N p / (p - 2)) *
    t ^ (-(((N : ℝ) - 1) / 2)))).mul hcomp
  rw [hfac] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have htp : t ^ (((N : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [rescaledGroundStateRad_def, sqrt_rescaled_freq hk,
    Real.mul_rpow ht.le hr.le, Real.rpow_neg ht.le]
  have hexp : √lam_inf * (t * r) = t * √lam_inf * r := by ring
  rw [hexp]
  change k ^ (massSubcriticalScaleExp N p / (p - 2)) * (t ^ (((N : ℝ) - 1) / 2))⁻¹ *
      (w_rad (t * r) * Real.exp (t * √lam_inf * r) * (t ^ (((N : ℝ) - 1) / 2) *
        r ^ (((N : ℝ) - 1) / 2))) =
    k ^ (massSubcriticalScaleExp N p / (p - 2)) * w_rad (t * r) *
      Real.exp (t * √lam_inf * r) * r ^ (((N : ℝ) - 1) / 2)
  field_simp [htp]

/-- Scalar Yukawa derivative decay limit for the rescaled radial profile
$w_{k\rho^2,\mathrm{rad}}'$. -/
theorem IsAutonomousGroundStateAt.tendsto_deriv_rescaledGroundStateRad_yukawa {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun r : ℝ ↦ deriv (rescaledGroundStateRad N p w_rad k) r *
        Real.exp (√(rescaledGroundStateFreq N p lam_inf k) * r) * r ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 (-rescaledYukawaPrefactor N p c₁ k *
        √(rescaledGroundStateFreq N p lam_inf k))) := by
  set c := k ^ (massSubcriticalScaleExp N p / (p - 2))
  set t := k ^ (massSubcriticalScaleExp N p / 2)
  have ht : 0 < t := Real.rpow_pos_of_pos hk _
  have hdiff : Differentiable ℝ w_rad :=
    (isAutonomousGroundStateAt_iff.mp hw).2.2.1.1.differentiable (by norm_num)
  have hrad_eq : rescaledGroundStateRad N p w_rad k = fun s : ℝ ↦ c * w_rad (t * s) :=
    funext fun s ↦ rescaledGroundStateRad_def N p w_rad k s
  have hderiv : ∀ r : ℝ, deriv (rescaledGroundStateRad N p w_rad k) r =
      c * t * deriv w_rad (t * r) := by
    intro r
    have h1 : HasDerivAt (fun s : ℝ ↦ w_rad (t * s)) (deriv w_rad (t * r) * t) r :=
      (hdiff (t * r)).hasDerivAt.comp r (hasDerivAt_const_mul t)
    have h2 : HasDerivAt (rescaledGroundStateRad N p w_rad k) (c * (deriv w_rad (t * r) * t)) r :=
      hrad_eq.symm ▸ h1.const_mul c
    rw [h2.deriv]; ring
  have hcomp : Tendsto (fun r : ℝ ↦
      deriv w_rad (t * r) * Real.exp (√lam_inf * (t * r)) * (t * r) ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 (-c₁ * √lam_inf)) :=
    (isAutonomousGroundStateAt_iff.mp hw).2.2.2.2.comp (tendsto_id.const_mul_atTop ht)
  have hfac : c * t * t ^ (-(((N : ℝ) - 1) / 2)) * (-c₁ * √lam_inf) =
      -rescaledYukawaPrefactor N p c₁ k * √(rescaledGroundStateFreq N p lam_inf k) := by
    rw [sqrt_rescaled_freq hk, Real.rpow_neg ht.le]
    have hmul := yukawa_prefactor_mul_rpow (N := N) (p := p) (c₁ := c₁) hk
    have htp : 0 < t ^ (((N : ℝ) - 1) / 2) := Real.rpow_pos_of_pos ht _
    apply mul_right_cancel₀ htp.ne'
    calc c * t * (t ^ (((N : ℝ) - 1) / 2))⁻¹ * (-c₁ * √lam_inf) * t ^ (((N : ℝ) - 1) / 2)
        = -(c₁ * c) * (t * √lam_inf) *
          ((t ^ (((N : ℝ) - 1) / 2))⁻¹ * t ^ (((N : ℝ) - 1) / 2)) := by ring
      _ = -(c₁ * c) * (t * √lam_inf) := by rw [inv_mul_cancel₀ htp.ne', mul_one]
      _ = -(rescaledYukawaPrefactor N p c₁ k * t ^ (((N : ℝ) - 1) / 2)) * (t * √lam_inf) := by
          rw [hmul]
      _ = -rescaledYukawaPrefactor N p c₁ k * (t * √lam_inf) * t ^ (((N : ℝ) - 1) / 2) := by ring
  have hlim := (tendsto_const_nhds (x := c * t * t ^ (-(((N : ℝ) - 1) / 2)))).mul hcomp
  rw [hfac] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have htp : t ^ (((N : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [hderiv r, sqrt_rescaled_freq hk, Real.mul_rpow ht.le hr.le, Real.rpow_neg ht.le]
  have hexp : √lam_inf * (t * r) = t * √lam_inf * r := by ring
  rw [hexp]
  change c * t * (t ^ (((N : ℝ) - 1) / 2))⁻¹ *
      (deriv w_rad (t * r) * Real.exp (t * √lam_inf * r) *
        (t ^ (((N : ℝ) - 1) / 2) * r ^ (((N : ℝ) - 1) / 2))) =
    c * t * deriv w_rad (t * r) * Real.exp (t * √lam_inf * r) * r ^ (((N : ℝ) - 1) / 2)
  field_simp [htp]

private lemma hasGradientAt_norm_of_ne_zero {N : ℕ} {x : ℝ^[N]} (hx : x ≠ 0) :
    HasGradientAt (fun y : ℝ^[N] ↦ ‖y‖) ((‖x‖⁻¹) • x) x := by
  have hsq : HasGradientAt (fun y : ℝ^[N] ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa only [sub_zero] using hasGradientAt_norm_sq_sub (0 : ℝ^[N]) x
  have hnx : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt : HasGradientAt (fun y : ℝ^[N] ↦ √(‖y‖ ^ 2))
      ((1 / (2 * √(‖x‖ ^ 2))) • ((2 : ℝ) • x)) x :=
    HasDerivAt.comp_hasGradientAt (g := fun y : ℝ^[N] ↦ ‖y‖ ^ 2) (Real.hasDerivAt_sqrt hnx) hsq
  have heq : (fun y : ℝ^[N] ↦ √(‖y‖ ^ 2)) = fun y : ℝ^[N] ↦ ‖y‖ :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg y)
  rw [heq, Real.sqrt_sq (norm_nonneg x), smul_smul] at hsqrt
  convert hsqrt using 2
  have hnorm0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hnorm0]

private lemma gradient_radial_of_ne_zero {N : ℕ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {x : ℝ^[N]} (hx : x ≠ 0) :
    ∇ (fun y : ℝ^[N] ↦ f ‖y‖) x = (deriv f ‖x‖ * ‖x‖⁻¹) • x := by
  have hgrad := HasDerivAt.comp_hasGradientAt (g := fun y : ℝ^[N] ↦ ‖y‖)
    (hf ‖x‖).hasDerivAt (hasGradientAt_norm_of_ne_zero hx)
  rw [smul_smul] at hgrad
  exact hgrad.gradient

private lemma tendsto_vector_yukawa_of_deriv {N : ℕ} {f : ℝ → ℝ} {μ c : ℝ}
    (hf : Differentiable ℝ f)
    (hlim : Tendsto (fun r : ℝ ↦ deriv f r * Real.exp (μ * r) * r ^ (((N : ℝ) - 1) / 2))
      atTop (𝓝 (-c * μ))) :
    Tendsto (fun x : ℝ^[N] ↦
      (Real.exp (μ * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2)) • ∇ (fun y : ℝ^[N] ↦ f ‖y‖) x +
        (c * μ * ‖x‖⁻¹) • x)
      (cobounded ℝ^[N]) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hscal : Tendsto (fun x : ℝ^[N] ↦
      |deriv f ‖x‖ * Real.exp (μ * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2) + c * μ|)
      (cobounded ℝ^[N]) (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ^[N] ↦
        deriv f ‖x‖ * Real.exp (μ * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2))
        (cobounded ℝ^[N]) (𝓝 (-c * μ)) :=
      hlim.comp (tendsto_norm_cobounded_atTop (E := ℝ^[N]))
    have h1 := hcomp.add (tendsto_const_nhds (x := c * μ))
    rw [neg_mul, neg_add_cancel] at h1
    simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp h1
  refine hscal.congr' ?_
  filter_upwards [eventually_cobounded_le_norm (E := ℝ^[N]) 1] with x hx1
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp hx_pos.ne'
  rw [gradient_radial_of_ne_zero hf hx_ne, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
  have hcomb : Real.exp (μ * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2) * (deriv f ‖x‖ * ‖x‖⁻¹) +
      c * μ * ‖x‖⁻¹ =
      (deriv f ‖x‖ * Real.exp (μ * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2) + c * μ) * ‖x‖⁻¹ := by
    ring
  rw [hcomb, abs_mul, abs_inv, abs_of_pos hx_pos, mul_assoc _ ‖x‖⁻¹ ‖x‖,
    inv_mul_cancel₀ hx_pos.ne', mul_one]

/-- Vector Yukawa gradient asymptotics as $\|x\| \to \infty$ for the ground state
$w_{\mathrm{rad}}(\|\cdot\|)$. -/
theorem IsAutonomousGroundStateAt.tendsto_gradient_yukawa {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) :
    Tendsto (fun x : ℝ^[N] ↦
      (Real.exp (√lam_inf * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2)) •
        ∇ (fun y : ℝ^[N] ↦ w_rad ‖y‖) x + (c₁ * √lam_inf * ‖x‖⁻¹) • x)
      (cobounded ℝ^[N]) (𝓝 0) :=
  let hw' := isAutonomousGroundStateAt_iff.mp hw
  tendsto_vector_yukawa_of_deriv (hw'.2.2.1.1.differentiable (by norm_num)) hw'.2.2.2.2

/-- Vector Yukawa gradient asymptotics as $\|x\| \to \infty$ for the rescaled ground state
$w_{k\rho^2,\mathrm{rad}}(\|\cdot\|)$ ($k > 0$). -/
theorem IsAutonomousGroundStateAt.tendsto_gradient_rescaled_yukawa {N : ℕ} {p ρ : ℝ}
    {w : H₀¹(⊤Ω[N])} {w_rad : ℝ → ℝ} {m lam_inf c₁ : ℝ}
    (hw : IsAutonomousGroundStateAt p ρ w w_rad m lam_inf c₁) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun x : ℝ^[N] ↦
      (Real.exp (√(rescaledGroundStateFreq N p lam_inf k) * ‖x‖) * ‖x‖ ^ (((N : ℝ) - 1) / 2)) •
        ∇ (fun y : ℝ^[N] ↦ rescaledGroundStateRad N p w_rad k ‖y‖) x +
        (rescaledYukawaPrefactor N p c₁ k * √(rescaledGroundStateFreq N p lam_inf k) * ‖x‖⁻¹) • x)
      (cobounded ℝ^[N]) (𝓝 0) := by
  have hrad_eq : rescaledGroundStateRad N p w_rad k = fun r : ℝ ↦
      k ^ (massSubcriticalScaleExp N p / (p - 2)) *
        w_rad (k ^ (massSubcriticalScaleExp N p / 2) * r) :=
    funext fun r ↦ rescaledGroundStateRad_def N p w_rad k r
  have hdiff : Differentiable ℝ (rescaledGroundStateRad N p w_rad k) := by
    rw [hrad_eq]
    intro r
    exact (((isAutonomousGroundStateAt_iff.mp hw).2.2.1.1.differentiable (by norm_num) _).comp r
      (differentiableAt_id.const_mul _)).const_mul _
  exact tendsto_vector_yukawa_of_deriv hdiff (hw.tendsto_deriv_rescaledGroundStateRad_yukawa hk)

end RescalingAndYukawa

end TauCeti

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.FormEstimate

/-!
# Time-Ordered Stone Product Chains and Total-Variation Energy Bounds

This module defines the `K`-step frozen-time Stone product chain `LinearPMap.stoneStepChain`
and proves:
1. Group concatenation and adjoint-reversal identities (`LinearPMap.stoneStepChain_add`,
   `LinearPMap.stoneStepChain_adjoint_eq`).
2. Shifted-energy recursion (`LinearPMap.stoneStepChain_shifted_energy_le`) and sharp
   `A^{1/2}`-norm propagation (`LinearPMap.stoneStepChain_rpow_bound`) in terms of the total
   time variation `∑ |f(j+1) - f(j)|`.
3. The master `K`-step `R_A`-norm comparison inequality
   (`LinearPMap.stoneStepChain_refInvSqrt_sub_le` and
   `LinearPMap.stoneStepChain_refInvSqrt_sub_le_of_var`).

## Main declarations

* `LinearPMap.stoneStepChain`, `LinearPMap.stoneStepChain_zero`, `LinearPMap.stoneStepChain_succ`,
  `LinearPMap.norm_stoneStepChain_apply`, `LinearPMap.norm_stoneStepChain_le_one`,
  `LinearPMap.stoneStepChain_congr`, `LinearPMap.stoneStepChain_add`,
  `LinearPMap.stoneStepChain_adjoint_eq`, `LinearPMap.stoneStepChain_shifted_energy_le`,
  `LinearPMap.stoneStepChain_rpow_bound`, `LinearPMap.stoneStepChain_refInvSqrt_sub_le`,
  `LinearPMap.stoneStepChain_refInvSqrt_sub_le_of_var`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal Interval

namespace LinearPMap

section StoneChain

open intervalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `K`-step Stone product chain `stoneStep H_fam (f (K - 1)) η ... (stoneStep H_fam (f 0) η x)`. -/
def stoneStepChain (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) : ℕ → H →L[ℂ] H
  | 0 => 1
  | j + 1 => stoneStep H_fam (f j) η ∘L stoneStepChain H_fam f η j

@[simp] theorem stoneStepChain_zero (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) :
    stoneStepChain H_fam f η 0 = 1 := rfl

theorem stoneStepChain_succ (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) (j : ℕ) :
    stoneStepChain H_fam f η (j + 1) =
      stoneStep H_fam (f j) η ∘L stoneStepChain H_fam f η j := rfl

/-- Isometricity of `stoneStepChain`. -/
@[simp] theorem norm_stoneStepChain_apply (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) :
    ∀ K (x : H), ‖stoneStepChain H_fam f η K x‖ = ‖x‖
  | 0, x => by simp
  | j + 1, x => by
      rw [stoneStepChain_succ, ContinuousLinearMap.comp_apply, norm_stoneStep_apply]
      exact norm_stoneStepChain_apply H_fam f η j x

/-- Operator-norm contraction bound for `stoneStepChain`. -/
theorem norm_stoneStepChain_le_one (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) (K : ℕ) :
    ‖stoneStepChain H_fam f η K‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_stoneStepChain_apply]

/-- Congruence of `stoneStepChain` under agreement on indices `< K`. -/
theorem stoneStepChain_congr (H_fam : ℝ → H →ₗ.[ℂ] H) {f₁ f₂ : ℕ → ℝ} (η : ℝ) :
    ∀ {K : ℕ}, (∀ j < K, f₁ j = f₂ j) → stoneStepChain H_fam f₁ η K = stoneStepChain H_fam f₂ η K
  | 0, _ => rfl
  | j + 1, h => by
      simp only [stoneStepChain_succ, h j (Nat.lt_succ_self j),
        stoneStepChain_congr H_fam η fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- Concatenation law for `stoneStepChain`. -/
theorem stoneStepChain_add (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) (a : ℕ) :
    ∀ b : ℕ, stoneStepChain H_fam f η (a + b) =
      stoneStepChain H_fam (fun j ↦ f (a + j)) η b ∘L stoneStepChain H_fam f η a
  | 0 => by ext x; simp
  | b + 1 => by
      rw [Nat.add_succ, stoneStepChain_succ, stoneStepChain_succ,
        stoneStepChain_add H_fam f η a b]; rfl

/-- Adjoint reversal formula for `stoneStepChain`. -/
theorem stoneStepChain_adjoint_eq (H_fam : ℝ → H →ₗ.[ℂ] H) (f : ℕ → ℝ) (η : ℝ) :
    ∀ K : ℕ, (stoneStepChain H_fam f η K).adjoint =
      stoneStepChain H_fam (fun j ↦ f (K - 1 - j)) (-η) K
  | 0 => by simp [← ContinuousLinearMap.star_eq_adjoint]
  | K + 1 => by
      simp only [stoneStepChain_succ, ContinuousLinearMap.adjoint_comp, stoneStep_adjoint,
        stoneStepChain_adjoint_eq H_fam f η K, Nat.add_sub_cancel]
      have h1 := stoneStepChain_add H_fam (fun j ↦ f (K - j)) (-η) 1 K
      rw [show 1 + K = K + 1 from Nat.add_comm 1 K] at h1
      change _ = stoneStepChain H_fam (fun j ↦ f (K - j)) (-η) (K + 1)
      rw [h1, stoneStepChain_congr H_fam (-η) (K := K) (f₁ := fun j ↦ f (K - 1 - j))
        (f₂ := fun j ↦ f (K - (1 + j))) fun j _ ↦ by congr 1; omega]
      ext x; simp [stoneStepChain_succ]

section ChainBounds

variable {T₀ : H →ₗ.[ℂ] H} {hT₀ : IsSelfAdjoint T₀} {hT₀_nn : T₀.IsNonnegative}
  {H_fam : ℝ → H →ₗ.[ℂ] H} {T μ c₁ c₂ L : ℝ}

/-- Total-variation shifted-energy recursion along a `(m + 1)`-step Stone chain, bounding
`‖S_{f m}^{1/2} w‖²` in terms of `‖S_{f 0}^{1/2} u‖²` with zero `(c₂ / c₁)` prefactor loss. -/
theorem stoneStepChain_shifted_energy_le
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L) {f : ℕ → ℝ} {η : ℝ}
    {m : ℕ} (hf_mem : ∀ j < m + 1, f j ∈ Icc (-T) T)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ hmem : stoneStepChain H_fam f η (m + 1) (u : H) ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖shiftedSqrt H_fam μ (f m) (hfam.hsa _ (hf_mem m (Nat.lt_succ_self m)))
          (hfam.hnn _ (hf_mem m (Nat.lt_succ_self m)))
          ⟨stoneStepChain H_fam f η (m + 1) (u : H),
            (hfam.hdom _ (hf_mem m (Nat.lt_succ_self m))).symm ▸ hmem⟩‖ ^ 2 ≤
        Real.exp ((L / c₁) * ∑ j ∈ Finset.range m, |f (j + 1) - f j|) *
          ‖shiftedSqrt H_fam μ (f 0) (hfam.hsa _ (hf_mem 0 (Nat.zero_lt_succ m)))
            (hfam.hnn _ (hf_mem 0 (Nat.zero_lt_succ m)))
            ⟨(u : H), (hfam.hdom _ (hf_mem 0 (Nat.zero_lt_succ m))).symm ▸ u.2⟩‖ ^ 2 := by
  have hc₁ := hfam.c₁_pos; have hL := hfam.L_nonneg
  induction m with
  | zero =>
      have h0 := hf_mem 0 (Nat.zero_lt_succ 0)
      obtain ⟨hm0, heq0⟩ := stoneStep_mem_form hfam h0 η u.2
      refine ⟨hm0, ?_⟩
      simp only [stoneStepChain_succ, stoneStepChain_zero, Finset.range_zero, Finset.sum_empty,
        mul_zero, Real.exp_zero, one_mul]
      exact heq0.le
  | succ j ih =>
      obtain ⟨hmj, hEj⟩ := ih (fun i hi ↦ hf_mem i (Nat.lt_succ_of_lt hi))
      have hfj := hf_mem j (Nat.lt_succ_of_lt (Nat.lt_succ_self j))
      have hfj1 := hf_mem (j + 1) (Nat.lt_succ_self (j + 1))
      set wj : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
        ⟨stoneStepChain H_fam f η (j + 1) (u : H), hmj⟩
      obtain ⟨hm1, heq1⟩ := stoneStep_mem_form hfam hfj1 η wj.2
      refine ⟨hm1, ?_⟩
      change ‖shiftedSqrt H_fam μ (f (j + 1)) _ _
        ⟨stoneStep H_fam (f (j + 1)) η (wj : H), _⟩‖ ^ 2 ≤ _
      rw [heq1]
      set δf : ℝ := |f (j + 1) - f j|
      have hδf : 0 ≤ δf := abs_nonneg _
      have hq_diff : ‖shiftedSqrt H_fam μ (f (j + 1)) (hfam.hsa _ hfj1) (hfam.hnn _ hfj1)
            ⟨(wj : H), (hfam.hdom _ hfj1).symm ▸ wj.2⟩‖ ^ 2 -
          ‖shiftedSqrt H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
            ⟨(wj : H), (hfam.hdom _ hfj).symm ▸ wj.2⟩‖ ^ 2 ≤
          L * δf * ‖refFormHalf T₀ hT₀ hT₀_nn wj‖ ^ 2 := by
        have hl := hfam.hlip (f (j + 1)) hfj1 (f j) hfj wj wj
        have hre : ‖shiftedSqrt H_fam μ (f (j + 1)) (hfam.hsa _ hfj1) (hfam.hnn _ hfj1)
              ⟨(wj : H), (hfam.hdom _ hfj1).symm ▸ wj.2⟩‖ ^ 2 -
            ‖shiftedSqrt H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
              ⟨(wj : H), (hfam.hdom _ hfj).symm ▸ wj.2⟩‖ ^ 2 =
            (formQuadForm hT₀ hT₀_nn H_fam μ (f (j + 1)) (hfam.hsa _ hfj1) (hfam.hnn _ hfj1)
              (hfam.hdom _ hfj1) wj wj -
            formQuadForm hT₀ hT₀_nn H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
              (hfam.hdom _ hfj) wj wj).re := by
          simp only [formQuadForm_apply, sub_sub_sub_cancel_right, Complex.sub_re,
            norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
        rw [hre]; exact (Complex.re_le_norm _).trans (hl.trans_eq (by ring))
      have hcoer := (hfam.hequiv (f j) hfj wj).1
      have hmult : ‖shiftedSqrt H_fam μ (f (j + 1)) (hfam.hsa _ hfj1) (hfam.hnn _ hfj1)
            ⟨(wj : H), (hfam.hdom _ hfj1).symm ▸ wj.2⟩‖ ^ 2 ≤
          Real.exp ((L / c₁) * δf) *
            ‖shiftedSqrt H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
              ⟨(wj : H), (hfam.hdom _ hfj).symm ▸ wj.2⟩‖ ^ 2 := by
        have h1 : L * δf * ‖refFormHalf T₀ hT₀ hT₀_nn wj‖ ^ 2 ≤
            (L / c₁) * δf * ‖shiftedSqrt H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
              ⟨(wj : H), (hfam.hdom _ hfj).symm ▸ wj.2⟩‖ ^ 2 := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hc₁]
          nlinarith [mul_le_mul_of_nonneg_left hcoer (mul_nonneg hL hδf)]
        have h2 := Real.add_one_le_exp ((L / c₁) * δf)
        nlinarith [sq_nonneg ‖shiftedSqrt H_fam μ (f j) (hfam.hsa _ hfj) (hfam.hnn _ hfj)
          ⟨(wj : H), (hfam.hdom _ hfj).symm ▸ wj.2⟩‖]
      exact hmult.trans ((mul_le_mul_of_nonneg_left hEj (Real.exp_nonneg _)).trans_eq <| by
        rw [Finset.sum_range_succ, mul_add (L / c₁), Real.exp_add]; ring)

/-- `A^{1/2}`-norm propagation bound for `stoneStepChain` in terms of total time variation `D`. -/
theorem stoneStepChain_rpow_bound
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {f : ℕ → ℝ} {η D : ℝ} (hD : 0 ≤ D) {K : ℕ} (hf_mem : ∀ j < K, f j ∈ Icc (-T) T)
    (hf_var : ∑ j ∈ Finset.range (K - 1), |f (j + 1) - f j| ≤ D)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ∃ hmem : stoneStepChain H_fam f η K (u : H) ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖refFormHalf T₀ hT₀ hT₀_nn ⟨stoneStepChain H_fam f η K (u : H), hmem⟩‖ ≤
        Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D) *
          ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  by_cases hK0 : K = 0
  · subst hK0; refine ⟨u.2, ?_⟩
    by_cases h0 : ‖refFormHalf T₀ hT₀ hT₀_nn u‖ = 0
    · simp [h0]
    · have h1le : 1 ≤ Real.sqrt (c₂ / c₁) := Real.one_le_sqrt.2 ((one_le_div hc₁).2 <| by
        have hpos : 0 < ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 := sq_pos_of_ne_zero h0
        have heq := hfam.hequiv 0 ⟨by linarith [hfam.T_pos], by linarith [hfam.T_pos]⟩ u
        nlinarith [heq.1, heq.2])
      have hexp : 1 ≤ Real.exp ((L / (2 * c₁)) * D) := Real.one_le_exp (by positivity)
      calc ‖refFormHalf T₀ hT₀ hT₀_nn ⟨stoneStepChain H_fam f η 0 (u : H), u.2⟩‖
          = 1 * 1 * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
              change ‖refFormHalf T₀ hT₀ hT₀_nn u‖ = _; ring
        _ ≤ Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D) *
              ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by gcongr
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0
    obtain ⟨hmem, hE⟩ := stoneStepChain_shifted_energy_le hfam hf_mem u
    refine ⟨hmem, (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_⟩
    have hlow := (hfam.hequiv (f m) (hf_mem m (Nat.lt_succ_self m)) ⟨_, hmem⟩).1
    have hup0 := (hfam.hequiv (f 0) (hf_mem 0 (Nat.zero_lt_succ m)) u).2
    have hexp_le : Real.exp ((L / c₁) * ∑ j ∈ Finset.range m, |f (j + 1) - f j|) ≤
        (Real.exp ((L / (2 * c₁)) * D)) ^ 2 := by
      rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.2 ?_
      have h2 : (2 : ℝ) * ((L / (2 * c₁)) * D) = (L / c₁) * D := by field_simp
      push_cast; rw [h2]; exact mul_le_mul_of_nonneg_left hf_var (by positivity)
    have hE2 :
        c₁ * ‖refFormHalf T₀ hT₀ hT₀_nn ⟨stoneStepChain H_fam f η (m + 1) (u : H), hmem⟩‖ ^ 2 ≤
          c₂ * (Real.exp ((L / (2 * c₁)) * D)) ^ 2 * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ ^ 2 :=
      hlow.trans (hE.trans ((mul_le_mul hexp_le hup0 (sq_nonneg _) (by positivity)).trans_eq
        (by ring)))
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hc₁]
    linarith [hE2]

/-- **Master `K`-step chain comparison bound** in `R_A`-norm: compares any two `K`-step Stone chains
`stoneStepChain H₂ f₂ η₂ K` and `stoneStepChain H₁ f₁ η₁ K`. -/
theorem stoneStepChain_refInvSqrt_sub_le {H₁ H₂ : ℝ → H →ₗ.[ℂ] H}
    (hf₁ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₁ T μ c₁ c₂ L)
    (hf₂ : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H₂ T μ c₁ c₂ L)
    {f₁ f₂ : ℕ → ℝ} {η₁ η₂ B₁ B₂ ε_q : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hε_q : 0 ≤ ε_q)
    {K : ℕ} (hmem₁ : ∀ j < K, f₁ j ∈ Icc (-T) T) (hmem₂ : ∀ j < K, f₂ j ∈ Icc (-T) T)
    (hq_step : ∀ j (hj : j < K), ∀ x y : (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ‖formQuadForm hT₀ hT₀_nn H₂ μ (f₂ j) (hf₂.hsa _ (hmem₂ j hj)) (hf₂.hnn _ (hmem₂ j hj))
          (hf₂.hdom _ (hmem₂ j hj)) x y -
        formQuadForm hT₀ hT₀_nn H₁ μ (f₁ j) (hf₁.hsa _ (hmem₁ j hj)) (hf₁.hnn _ (hmem₁ j hj))
          (hf₁.hdom _ (hmem₁ j hj)) x y‖ ≤
        ε_q * ‖refFormHalf T₀ hT₀ hT₀_nn x‖ * ‖refFormHalf T₀ hT₀ hT₀_nn y‖)
    (hpref₁ : ∀ j < K, ∀ u : (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ∃ hm : stoneStepChain H₁ f₁ η₁ j (u : H) ∈ (refFormHalf T₀ hT₀ hT₀_nn).domain,
        ‖refFormHalf T₀ hT₀ hT₀_nn ⟨stoneStepChain H₁ f₁ η₁ j (u : H), hm⟩‖ ≤
          B₁ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖)
    (hsuff₂ : ∀ j < K, ∀ v : (refFormHalf T₀ hT₀ hT₀_nn).domain,
      ∃ hm : (stoneStepChain H₂ (fun i ↦ f₂ (j + 1 + i)) η₂ (K - 1 - j)).adjoint (v : H) ∈
          (refFormHalf T₀ hT₀ hT₀_nn).domain,
        ‖refFormHalf T₀ hT₀ hT₀_nn ⟨_, hm⟩‖ ≤ B₂ * ‖refFormHalf T₀ hT₀ hT₀_nn v‖)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((stoneStepChain H₂ f₂ η₂ K - stoneStepChain H₁ f₁ η₁ K) (u : H))‖ ≤
      K * (B₁ * B₂ * (c₂ / c₁) * (ε_q * |η₁| + (c₂ + μ) * |η₂ - η₁|)) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hf₁.c₁_pos; have hc₂ := hf₁.c₂_pos; have hμ := hf₁.μ_nonneg
  refine norm_refInvSqrt_le_of_inner hT₀ (by positivity) fun z ↦ ?_
  set vz : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
    ⟨refInvSqrt T₀ hT₀ z, refInvSqrt_mem_rpow_half_domain hT₀ hT₀_nn z⟩
  let g (m : ℕ) : H := stoneStepChain H₂ (fun i ↦ f₂ (m + i)) η₂ (K - m)
    (stoneStepChain H₁ f₁ η₁ m (u : H))
  have htel : ∀ m ≤ K, ‖⟪(vz : H), g 0 - g m⟫_ℂ‖ ≤
      m * (B₁ * B₂ * (c₂ / c₁) * (ε_q * |η₁| + (c₂ + μ) * |η₂ - η₁|)) *
        ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by
    intro m hm; induction m with
    | zero => simp
    | succ j ih =>
        have hjK : j < K := Nat.lt_of_succ_le hm
        have hsplit_suff : stoneStepChain H₂ (fun i ↦ f₂ (j + i)) η₂ (K - j) =
            stoneStepChain H₂ (fun i ↦ f₂ (j + 1 + i)) η₂ (K - 1 - j) ∘L
              stoneStep H₂ (f₂ j) η₂ := by
          have h1 := stoneStepChain_add H₂ (fun i ↦ f₂ (j + i)) η₂ 1 (K - 1 - j)
          rw [show 1 + (K - 1 - j) = K - j by omega] at h1; rw [h1]
          have hfun : (fun i ↦ f₂ (j + (1 + i))) = (fun i ↦ f₂ (j + 1 + i)) := by
            ext i; rw [Nat.add_assoc]
          rw [hfun]; ext x; simp [stoneStepChain_succ]
        let S := stoneStepChain H₂ (fun i ↦ f₂ (j + 1 + i)) η₂ (K - 1 - j)
        obtain ⟨hm_u, hb_u⟩ := hpref₁ j hjK u
        obtain ⟨hm_v, hb_v⟩ := hsuff₂ j hjK vz
        rw [rpow_half_refInvSqrt_apply] at hb_v
        set uj : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨stoneStepChain H₁ f₁ η₁ j (u : H), hm_u⟩
        have hstep_g : g j - g (j + 1) =
            S ((stoneStep H₂ (f₂ j) η₂ - stoneStep H₁ (f₁ j) η₁) (uj : H)) := by
          dsimp only [g, S, uj]
          rw [hsplit_suff, show K - (j + 1) = K - 1 - j by omega, stoneStepChain_succ]
          simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply]
          exact (S.map_sub _ _).symm
        rw [show g 0 - g (j + 1) = (g 0 - g j) + (g j - g (j + 1)) by abel,
          hstep_g, inner_add_right]
        set vj : (refFormHalf T₀ hT₀ hT₀_nn).domain := ⟨S.adjoint (vz : H), hm_v⟩
        set uj_H2 : (refFormHalf T₀ hT₀ hT₀_nn).domain :=
          ⟨stoneStep H₂ (f₂ j) η₁ (uj : H), (stoneStep_mem_form hf₂ (hmem₂ j hjK) η₁ uj.2).1⟩
        have hstep_id :
            ⟪(vz : H), S ((stoneStep H₂ (f₂ j) η₂ - stoneStep H₁ (f₁ j) η₁) (uj : H))⟫_ℂ =
            ⟪(vj : H), (stoneStep H₂ (f₂ j) η₁ - stoneStep H₁ (f₁ j) η₁) (uj : H)⟫_ℂ +
            ⟪(vj : H), (stoneStep H₂ (f₂ j) (η₂ - η₁) - 1) (uj_H2 : H)⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          change ⟪(vj : H), _⟫_ℂ = _
          simp only [uj_H2, _root_.sub_apply, one_apply_eq_self, ← ContinuousLinearMap.comp_apply,
            stoneStep_comp, sub_add_cancel, inner_sub_right]
          ring
        have hsq : Real.sqrt (c₂ / c₁) * Real.sqrt (c₂ / c₁) = c₂ / c₁ :=
          Real.mul_self_sqrt (by positivity)
        have hpart1 :
            ‖⟪(vj : H), (stoneStep H₂ (f₂ j) η₁ - stoneStep H₁ (f₁ j) η₁) (uj : H)⟫_ℂ‖ ≤
            B₁ * B₂ * (c₂ / c₁) * (ε_q * |η₁|) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by
          rw [stoneStep_duhamel_inner hf₁ hf₂ (hmem₁ j hjK) (hmem₂ j hjK) η₁ vj uj,
            norm_mul, norm_neg, Complex.norm_I, one_mul]
          have hbd1 (θ : ℝ) :
              ‖formQuadForm hT₀ hT₀_nn H₂ μ (f₂ j) (hf₂.hsa _ (hmem₂ j hjK))
                  (hf₂.hnn _ (hmem₂ j hjK)) (hf₂.hdom _ (hmem₂ j hjK))
                  ⟨stoneStep H₁ (f₁ j) (-(η₁ - θ)) (vj : H),
                    (stoneStep_mem_form hf₁ (hmem₁ j hjK) _ vj.2).1⟩
                  ⟨stoneStep H₂ (f₂ j) θ (uj : H),
                    (stoneStep_mem_form hf₂ (hmem₂ j hjK) θ uj.2).1⟩ -
                formQuadForm hT₀ hT₀_nn H₁ μ (f₁ j) (hf₁.hsa _ (hmem₁ j hjK))
                  (hf₁.hnn _ (hmem₁ j hjK)) (hf₁.hdom _ (hmem₁ j hjK))
                  ⟨stoneStep H₁ (f₁ j) (-(η₁ - θ)) (vj : H),
                    (stoneStep_mem_form hf₁ (hmem₁ j hjK) _ vj.2).1⟩
                  ⟨stoneStep H₂ (f₂ j) θ (uj : H),
                    (stoneStep_mem_form hf₂ (hmem₂ j hjK) θ uj.2).1⟩‖ ≤
              ε_q * (Real.sqrt (c₂ / c₁) * (B₂ * ‖z‖)) *
                (Real.sqrt (c₂ / c₁) * (B₁ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖)) := by
            have hbv := (stoneStep_rpow_bound hf₁ (hmem₁ j hjK) (-(η₁ - θ)) vj).trans
              (mul_le_mul_of_nonneg_left hb_v (by positivity))
            have hbu := (stoneStep_rpow_bound hf₂ (hmem₂ j hjK) θ uj).trans
              (mul_le_mul_of_nonneg_left hb_u (by positivity))
            exact (hq_step j hjK _ _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hbv hε_q) hbu (norm_nonneg _) (by positivity))
          exact (norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η₁)
            fun θ _ ↦ hbd1 θ).trans_eq (by
              rw [sub_zero]; linear_combination
                B₁ * B₂ * ε_q * |η₁| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ * hsq)
        have hpart2 :
            ‖⟪(vj : H), (stoneStep H₂ (f₂ j) (η₂ - η₁) - 1) (uj_H2 : H)⟫_ℂ‖ ≤
            B₁ * B₂ * (c₂ / c₁) * ((c₂ + μ) * |η₂ - η₁|) *
              ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by
          rw [(stoneStep_sub_one_inner hf₂ (hmem₂ j hjK) (η₂ - η₁) vj uj_H2).1,
            norm_mul, norm_neg, Complex.norm_I, one_mul]
          have hbd2 (θ : ℝ) :
              ‖formQuadForm hT₀ hT₀_nn H₂ μ (f₂ j) (hf₂.hsa _ (hmem₂ j hjK))
                  (hf₂.hnn _ (hmem₂ j hjK)) (hf₂.hdom _ (hmem₂ j hjK)) vj
                  ⟨stoneStep H₂ (f₂ j) θ (uj_H2 : H),
                    (stoneStep_mem_form hf₂ (hmem₂ j hjK) θ uj_H2.2).1⟩‖ ≤
              (c₂ + μ) * (B₂ * ‖z‖) *
                (Real.sqrt (c₂ / c₁) * (Real.sqrt (c₂ / c₁) *
                  (B₁ * ‖refFormHalf T₀ hT₀ hT₀_nn u‖))) := by
            have hbu2 := (stoneStep_rpow_bound hf₂ (hmem₂ j hjK) θ uj_H2).trans
              (mul_le_mul_of_nonneg_left ((stoneStep_rpow_bound hf₂ (hmem₂ j hjK) η₁ uj).trans
                (mul_le_mul_of_nonneg_left hb_u (by positivity))) (by positivity))
            exact (norm_formQuadForm_le hf₂ (hmem₂ j hjK) vj _).trans (mul_le_mul
              (mul_le_mul_of_nonneg_left hb_v (by positivity)) hbu2 (norm_nonneg _)
              (by positivity))
          exact (norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η₂ - η₁)
            fun θ _ ↦ hbd2 θ).trans_eq (by
              rw [sub_zero]; linear_combination
                B₁ * B₂ * (c₂ + μ) * |η₂ - η₁| * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ * hsq)
        have hstep_bd :
            ‖⟪(vz : H), S ((stoneStep H₂ (f₂ j) η₂ - stoneStep H₁ (f₁ j) η₁) (uj : H))⟫_ℂ‖ ≤
            B₁ * B₂ * (c₂ / c₁) * (ε_q * |η₁| + (c₂ + μ) * |η₂ - η₁|) *
              ‖refFormHalf T₀ hT₀ hT₀_nn u‖ * ‖z‖ := by
          rw [hstep_id]; refine (norm_add_le _ _).trans ?_
          linarith [hpart1, hpart2]
        have hprev := ih (Nat.le_of_succ_le hm)
        refine (norm_add_le _ _).trans ((add_le_add hprev hstep_bd).trans_eq ?_)
        push_cast; ring
  have hK := htel K le_rfl
  have hg : g 0 - g K = (stoneStepChain H₂ f₂ η₂ K - stoneStepChain H₁ f₁ η₁ K) (u : H) := by
    simp [g]
  rw [← hg]; exact hK.trans_eq (by ring)

/-- Specialized `stoneStepChain_refInvSqrt_sub_le` using total variation bounds `D₁, D₂` and a
grid time difference bound `ε_t`. -/
theorem stoneStepChain_refInvSqrt_sub_le_of_var
    (hfam : IsFormLipschitzFamily T₀ hT₀ hT₀_nn H_fam T μ c₁ c₂ L)
    {f₁ f₂ : ℕ → ℝ} {η₁ η₂ D₁ D₂ ε_t : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hε_t : 0 ≤ ε_t)
    {K : ℕ} (hmem₁ : ∀ j < K, f₁ j ∈ Icc (-T) T) (hmem₂ : ∀ j < K, f₂ j ∈ Icc (-T) T)
    (hvar₁ : ∑ j ∈ Finset.range (K - 1), |f₁ (j + 1) - f₁ j| ≤ D₁)
    (hvar₂ : ∑ j ∈ Finset.range (K - 1), |f₂ (j + 1) - f₂ j| ≤ D₂)
    (hdiff : ∀ j < K, |f₂ j - f₁ j| ≤ ε_t)
    (u : (refFormHalf T₀ hT₀ hT₀_nn).domain) :
    ‖refInvSqrt T₀ hT₀ ((stoneStepChain H_fam f₂ η₂ K - stoneStepChain H_fam f₁ η₁ K) (u : H))‖ ≤
      K * ((c₂ / c₁) ^ 2 * Real.exp ((L / (2 * c₁)) * (D₁ + D₂)) *
        (L * ε_t * |η₁| + (c₂ + μ) * |η₂ - η₁|)) * ‖refFormHalf T₀ hT₀ hT₀_nn u‖ := by
  have hc₁ := hfam.c₁_pos; have hc₂ := hfam.c₂_pos; have hL := hfam.L_nonneg
  set B₁ := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D₁)
  set B₂ := Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D₂)
  have hbase := stoneStepChain_refInvSqrt_sub_le hfam hfam
    (η₁ := η₁) (η₂ := η₂) (B₁ := B₁) (B₂ := B₂) (ε_q := L * ε_t)
    (by positivity) (by positivity) (mul_nonneg hL hε_t) hmem₁ hmem₂
    (fun j hj x y ↦ (hfam.hlip _ (hmem₂ j hj) _ (hmem₁ j hj) x y).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hdiff j hj) hL) (norm_nonneg _)) (norm_nonneg _))
    (fun j hj w ↦ stoneStepChain_rpow_bound hfam hD₁ (η := η₁) (fun i hi ↦ hmem₁ i (by omega))
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ abs_nonneg _).trans hvar₁) w)
    (fun j hj v ↦ by
      rw [stoneStepChain_adjoint_eq]
      set M := K - 1 - j
      set g : ℕ → ℝ := fun i ↦ f₂ (j + 1 + (M - 1 - i))
      have hg_var : ∑ i ∈ Finset.range (M - 1), |g (i + 1) - g i| ≤ D₂ := by
        by_cases hM : M ≤ 1
        · rw [Nat.sub_eq_zero_of_le hM, Finset.range_zero, Finset.sum_empty]; exact hD₂
        · have hsum1 : ∑ i ∈ Finset.range (M - 1), |g (i + 1) - g i| =
              ∑ i ∈ Finset.range (M - 1),
                |f₂ (j + 1 + (M - 2 - i) + 1) - f₂ (j + 1 + (M - 2 - i))| := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            simp only [g, show M - 1 - (i + 1) = M - 2 - i by omega,
              show j + 1 + (M - 1 - i) = j + 1 + (M - 2 - i) + 1 by omega, abs_sub_comm]
          have hsum2 : ∑ i ∈ Finset.range (M - 1),
                |f₂ (j + 1 + (M - 2 - i) + 1) - f₂ (j + 1 + (M - 2 - i))| =
              ∑ i ∈ Finset.range (M - 1), |f₂ (j + 1 + i + 1) - f₂ (j + 1 + i)| := by
            simpa only [show ∀ i, M - 1 - 1 - i = M - 2 - i by intro i; omega] using
              Finset.sum_range_reflect (fun i ↦ |f₂ (j + 1 + i + 1) - f₂ (j + 1 + i)|) (M - 1)
          have hsum3 : ∑ i ∈ Finset.range (M - 1), |f₂ (j + 1 + i + 1) - f₂ (j + 1 + i)| =
              ∑ i ∈ Finset.Ico (j + 1) (j + M), |f₂ (i + 1) - f₂ i| := by
            rw [Finset.sum_Ico_eq_sum_range, show j + M - (j + 1) = M - 1 by omega]
          rw [hsum1, hsum2, hsum3]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
            fun _ _ _ ↦ abs_nonneg _).trans hvar₂
          rw [Finset.mem_Ico] at hi; rw [Finset.mem_range]; omega
      exact stoneStepChain_rpow_bound hfam hD₂ (f := g) (η := -η₂)
        (fun i hi ↦ hmem₂ _ (by omega)) hg_var v)
    u
  refine hbase.trans_eq ?_
  have hsq : Real.sqrt (c₂ / c₁) * Real.sqrt (c₂ / c₁) = c₂ / c₁ :=
    Real.mul_self_sqrt (by positivity)
  have hexp : Real.exp ((L / (2 * c₁)) * D₁) * Real.exp ((L / (2 * c₁)) * D₂) =
      Real.exp ((L / (2 * c₁)) * (D₁ + D₂)) := by
    rw [← Real.exp_add, mul_add]
  have hB : B₁ * B₂ = (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (D₁ + D₂)) := by
    dsimp only [B₁, B₂]
    calc (Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D₁)) *
          (Real.sqrt (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * D₂))
        = (Real.sqrt (c₂ / c₁) * Real.sqrt (c₂ / c₁)) *
            (Real.exp ((L / (2 * c₁)) * D₁) * Real.exp ((L / (2 * c₁)) * D₂)) := by ring
      _ = (c₂ / c₁) * Real.exp ((L / (2 * c₁)) * (D₁ + D₂)) := by rw [hsq, hexp]
  rw [hB]; ring

end ChainBounds

end StoneChain

end LinearPMap

end

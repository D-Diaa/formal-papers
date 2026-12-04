/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ProximalStepSize

/-!
# Step-Size Lipschitz Stability of the Proximal Operator

Quantitative Lipschitz and rescaling bounds for the proximal mapping
$(x, \tau) \mapsto \mathrm{prox}_{\tau \varphi}(x)$ and its real objective evaluation
$\mathrm{re}(\varphi(\mathrm{prox}_{\tau \varphi}(x)))$ on a real Hilbert space, together with
step-size invariance for indicator potentials of closed convex sets, the closed-form proximal
operator of a continuous linear functional, and `[Nontrivial]` saturation witnesses.

## Main declarations

- Step-size and joint perturbation bounds: `norm_proximalOp_sub_proximalOp_le`,
  `norm_proximalOp_sub_proximalOp_le_add`, `norm_sub_proximalOp_le_of_pos_of_pos`,
  `norm_sub_proximalOp_div_le_of_le`.
- Objective-value perturbation bound: `abs_toReal_apply_proximalOp_sub_le`.
- Indicator step-size invariance: `proximalOp_charIndicator_eq`,
  `norm_proximalOp_charIndicator_sub_le`.
- Linear proximal formula and saturation witness: `proximalOp_inner`,
  `exists_nontrivial_eq_proximalOp_stepSize_bound`.

## Source correspondence

- H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Example 12.25 and Proposition 23.31; A. Beck, *First-Order
  Methods in Optimization*, MOS-SIAM Series on Optimization, SIAM, 2017, Theorem 10.9.
-/

public section

open Filter Set Topology
open scoped NNReal InnerProductSpace

namespace VariationalAnalysis

/-! ### Step-size and joint perturbation bounds -/

section StepLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {φ : H → EReal}

/-- **Step-size Lipschitz stability of the proximal operator**: for proper, convex-epigraph, lower
semicontinuous $\varphi$ and $\tau_1, \tau_2 > 0$,
$\|\mathrm{prox}_{\tau_1 \varphi}(x) - \mathrm{prox}_{\tau_2 \varphi}(x)\| \le
|\tau_1 - \tau_2| \frac{\|x - \mathrm{prox}_{\tau_2 \varphi}(x)\|}{\tau_2}$. -/
private theorem norm_proximalOp_sub_proximalOp_le {τ₁ τ₂ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ ≤
      |(τ₁ : ℝ) - (τ₂ : ℝ)| * (‖x - proximalOp φ τ₂ x‖ / (τ₂ : ℝ)) := by
  have h1_pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
  have h2_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  set p₁ := proximalOp φ τ₁ x
  set p₂ := proximalOp φ τ₂ x
  have hsub₁ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₁ x
  have hsub₂ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₂ x
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H) hsub₂ hsub₁
  rw [innerₗ_apply_apply, innerₗ_apply_apply, ← sub_nonneg, ← inner_sub_right] at hmono
  have hmul : 0 ≤ (τ₁ : ℝ) *
      ⟪p₁ - p₂, (τ₁ : ℝ)⁻¹ • (x - p₁) - (τ₂ : ℝ)⁻¹ • (x - p₂)⟫_ℝ :=
    mul_nonneg h1_pos.le hmono
  rw [← real_inner_smul_right, smul_sub, smul_smul, mul_inv_cancel₀ h1_pos.ne', one_smul,
    smul_smul, ← div_eq_mul_inv] at hmul
  have hid : (x - p₁) - ((τ₁ : ℝ) / (τ₂ : ℝ)) • (x - p₂) =
      -(p₁ - p₂) + (((τ₂ : ℝ) - (τ₁ : ℝ)) / (τ₂ : ℝ)) • (x - p₂) := by
    rw [show ((τ₂ : ℝ) - (τ₁ : ℝ)) / (τ₂ : ℝ) = 1 - (τ₁ : ℝ) / (τ₂ : ℝ) by
      rw [sub_div, div_self h2_pos.ne'], sub_smul, one_smul]
    abel
  rw [hid, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
    real_inner_smul_right] at hmul
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤
      (((τ₂ : ℝ) - (τ₁ : ℝ)) / (τ₂ : ℝ)) * ⟪p₁ - p₂, x - p₂⟫_ℝ := by linarith
  have hle : ‖p₁ - p₂‖ ^ 2 ≤
      ‖p₁ - p₂‖ * (|(τ₁ : ℝ) - (τ₂ : ℝ)| * (‖x - p₂‖ / (τ₂ : ℝ))) := by
    calc ‖p₁ - p₂‖ ^ 2
        ≤ (((τ₂ : ℝ) - (τ₁ : ℝ)) / (τ₂ : ℝ)) * ⟪p₁ - p₂, x - p₂⟫_ℝ := hsq
      _ ≤ |(((τ₂ : ℝ) - (τ₁ : ℝ)) / (τ₂ : ℝ)) * ⟪p₁ - p₂, x - p₂⟫_ℝ| := le_abs_self _
      _ = (|(τ₂ : ℝ) - (τ₁ : ℝ)| / (τ₂ : ℝ)) * |⟪p₁ - p₂, x - p₂⟫_ℝ| := by
        rw [abs_mul, abs_div, abs_of_pos h2_pos]
      _ ≤ (|(τ₂ : ℝ) - (τ₁ : ℝ)| / (τ₂ : ℝ)) * (‖p₁ - p₂‖ * ‖x - p₂‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
      _ = ‖p₁ - p₂‖ * (|(τ₁ : ℝ) - (τ₂ : ℝ)| * (‖x - p₂‖ / (τ₂ : ℝ))) := by
        rw [abs_sub_comm]; ring
  rcases eq_or_lt_of_le (norm_nonneg (p₁ - p₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by simpa [sq] using hle) hpos

/-- **Joint state-and-step-size perturbation bound** for the proximal operator: for proper,
convex-epigraph, lower semicontinuous $\varphi$ and $\tau_1, \tau_2 > 0$,
$\|\mathrm{prox}_{\tau_1 \varphi}(x_1) - \mathrm{prox}_{\tau_2 \varphi}(x_2)\| \le
\|x_1 - x_2\| + |\tau_1 - \tau_2| \frac{\|x_2 - \mathrm{prox}_{\tau_2 \varphi}(x_2)\|}{\tau_2}$. -/
theorem norm_proximalOp_sub_proximalOp_le_add {τ₁ τ₂ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    ‖proximalOp φ τ₁ x₁ - proximalOp φ τ₂ x₂‖ ≤
      ‖x₁ - x₂‖ + |(τ₁ : ℝ) - (τ₂ : ℝ)| * (‖x₂ - proximalOp φ τ₂ x₂‖ / (τ₂ : ℝ)) := by
  have h1 : ‖proximalOp φ τ₁ x₁ - proximalOp φ τ₁ x₂‖ ≤ ‖x₁ - x₂‖ := by
    simpa [dist_eq_norm] using
      (lipschitzWith_one_proximalOp hφ hconv hlsc hτ₁).dist_le_mul x₁ x₂
  have h2 := norm_proximalOp_sub_proximalOp_le hφ hconv hlsc hτ₁ hτ₂ x₂
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 h2)

/-- **Step-displacement rescaling from an arbitrary positive reference step**: for proper,
convex-epigraph, lower semicontinuous $\varphi$ and any $\eta, \tau > 0$,
$\|x - \mathrm{prox}_{\tau \varphi}(x)\| \le
\max(1, \tau / \eta) \|x - \mathrm{prox}_{\eta \varphi}(x)\|$. -/
theorem norm_sub_proximalOp_le_of_pos_of_pos {η τ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hη : 0 < η) (hτ : 0 < τ) (x : H) :
    ‖x - proximalOp φ τ x‖ ≤ max 1 ((τ : ℝ) / (η : ℝ)) * ‖x - proximalOp φ η x‖ := by
  rcases le_total τ η with hle | hge
  · calc ‖x - proximalOp φ τ x‖
        ≤ ‖x - proximalOp φ η x‖ := norm_sub_proximalOp_le hφ hconv hlsc hτ hle x
      _ = 1 * ‖x - proximalOp φ η x‖ := (one_mul _).symm
      _ ≤ max 1 ((τ : ℝ) / (η : ℝ)) * ‖x - proximalOp φ η x‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hdiv := norm_sub_proximalOp_div_le hφ hconv hlsc hη hge x
    have hmul : ‖x - proximalOp φ τ x‖ ≤ ((τ : ℝ) / (η : ℝ)) * ‖x - proximalOp φ η x‖ := by
      have h' := (div_le_iff₀ hτ_pos).mp hdiv
      linarith [show ‖x - proximalOp φ η x‖ / (η : ℝ) * (τ : ℝ) =
        ((τ : ℝ) / (η : ℝ)) * ‖x - proximalOp φ η x‖ by ring]
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- **Uniform scaled proximal residual bound above a lower step-size threshold**: for proper,
convex-epigraph, lower semicontinuous $\varphi$ and $0 < \tau_{\min} \le \tau$,
$\frac{\|x - \mathrm{prox}_{\tau \varphi}(x)\|}{\tau} \le
\frac{\|x - x^\star\| + \|x^\star - \mathrm{prox}_{\tau_{\min} \varphi}(x^\star)\|}{\tau_{\min}}$.
-/
theorem norm_sub_proximalOp_div_le_of_le {τ_min τ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ_min : 0 < τ_min) (hτ : τ_min ≤ τ) (x xStar : H) :
    ‖x - proximalOp φ τ x‖ / (τ : ℝ) ≤
      (‖x - xStar‖ + ‖xStar - proximalOp φ τ_min xStar‖) / (τ_min : ℝ) := by
  have hmin_pos : (0 : ℝ) < τ_min := NNReal.coe_pos.2 hτ_min
  have hdiv := norm_sub_proximalOp_div_le hφ hconv hlsc hτ_min hτ x
  have hlip : ‖(x - proximalOp φ τ_min x) - (xStar - proximalOp φ τ_min xStar)‖ ≤ ‖x - xStar‖ := by
    have hd :=
      (isFirmlyNonexpansive_id_sub_proximalOp hφ hconv hlsc hτ_min).lipschitzWith_one.dist_le_mul
        x xStar
    rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd
  have htri : ‖x - proximalOp φ τ_min x‖ ≤
      ‖x - xStar‖ + ‖xStar - proximalOp φ τ_min xStar‖ := by
    have h := norm_add_le ((x - proximalOp φ τ_min x) - (xStar - proximalOp φ τ_min xStar))
      (xStar - proximalOp φ τ_min xStar)
    rw [sub_add_cancel] at h
    linarith
  exact hdiv.trans (div_le_div_of_nonneg_right htri hmin_pos.le)

/-- **Lipschitz bound for real objective values at proximal points**: for proper, convex-epigraph,
lower semicontinuous $\varphi$ and $\tau_1, \tau_2 > 0$, setting
$p_i = \mathrm{prox}_{\tau_i \varphi}(x_i)$,
$|\mathrm{re}(\varphi(p_1)) - \mathrm{re}(\varphi(p_2))| \le
\max\bigl(\frac{\|x_1 - p_1\|}{\tau_1}, \frac{\|x_2 - p_2\|}{\tau_2}\bigr) \|p_1 - p_2\|$. -/
theorem abs_toReal_apply_proximalOp_sub_le {τ₁ τ₂ : ℝ≥0}
    (hφ : IsProperPotential φ) (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous φ) (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    let p₁ := proximalOp φ τ₁ x₁
    let p₂ := proximalOp φ τ₂ x₂
    |(φ p₁).toReal - (φ p₂).toReal| ≤
      max (‖x₁ - p₁‖ / (τ₁ : ℝ)) (‖x₂ - p₂‖ / (τ₂ : ℝ)) * ‖p₁ - p₂‖ := by
  intro p₁ p₂
  have h1_pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
  have h2_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  have hp₁_top : φ p₁ ≠ ⊤ := apply_proximalOp_ne_top hφ hconv hlsc hτ₁ x₁
  have hp₂_top : φ p₂ ≠ ⊤ := apply_proximalOp_ne_top hφ hconv hlsc hτ₂ x₂
  have hsub₁ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₁ x₁
  have hsub₂ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₂ x₂
  set M := max (‖x₁ - p₁‖ / (τ₁ : ℝ)) (‖x₂ - p₂‖ / (τ₂ : ℝ))
  have hineq₁ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub₁ hp₂_top
  have hineq₂ := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub₂ hp₁_top
  rw [innerₗ_apply_apply, real_inner_smul_right] at hineq₁ hineq₂
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hstep : (φ p₂).toReal - (φ p₁).toReal ≤ (‖x₂ - p₂‖ / (τ₂ : ℝ)) * ‖p₁ - p₂‖ := by
      calc (φ p₂).toReal - (φ p₁).toReal
          ≤ -((τ₂ : ℝ)⁻¹ * ⟪p₁ - p₂, x₂ - p₂⟫_ℝ) := by linarith
        _ = (τ₂ : ℝ)⁻¹ * ⟪p₂ - p₁, x₂ - p₂⟫_ℝ := by
          rw [← mul_neg, ← inner_neg_left, neg_sub]
        _ ≤ (τ₂ : ℝ)⁻¹ * (‖p₂ - p₁‖ * ‖x₂ - p₂‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.2 h2_pos.le)
        _ = (‖x₂ - p₂‖ / (τ₂ : ℝ)) * ‖p₁ - p₂‖ := by
          rw [norm_sub_rev p₂ p₁, div_eq_inv_mul]; ring
    have hmax : (‖x₂ - p₂‖ / (τ₂ : ℝ)) * ‖p₁ - p₂‖ ≤ M * ‖p₁ - p₂‖ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    linarith
  · have hstep : (φ p₁).toReal - (φ p₂).toReal ≤ (‖x₁ - p₁‖ / (τ₁ : ℝ)) * ‖p₁ - p₂‖ := by
      calc (φ p₁).toReal - (φ p₂).toReal
          ≤ -((τ₁ : ℝ)⁻¹ * ⟪p₂ - p₁, x₁ - p₁⟫_ℝ) := by linarith
        _ = (τ₁ : ℝ)⁻¹ * ⟪p₁ - p₂, x₁ - p₁⟫_ℝ := by
          rw [← mul_neg, ← inner_neg_left, neg_sub]
        _ ≤ (τ₁ : ℝ)⁻¹ * (‖p₁ - p₂‖ * ‖x₁ - p₁‖) :=
          mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (inv_nonneg.2 h1_pos.le)
        _ = (‖x₁ - p₁‖ / (τ₁ : ℝ)) * ‖p₁ - p₂‖ := by
          rw [div_eq_inv_mul]; ring
    exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-! ### Step-size invariance for indicator potentials -/

/-- **Step-size invariance of the proximal operator of an indicator potential**: for a nonempty,
closed, convex subset $C \subseteq H$ and any $\tau_1, \tau_2 > 0$,
$\mathrm{prox}_{\tau_1 \iota_C}(x) = \mathrm{prox}_{\tau_2 \iota_C}(x)$. -/
theorem proximalOp_charIndicator_eq {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : H) :
    proximalOp (charIndicator C) τ₁ x = proximalOp (charIndicator C) τ₂ x := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  have hφ : IsProperPotential (charIndicator C) :=
    ⟨charIndicator_ne_bot C, z₀, by simp [charIndicator_of_mem hz₀]⟩
  have hconv : Convex ℝ {q : H × ℝ | charIndicator C q.1 ≤ q.2} :=
    convex_epigraph_charIndicator_iff.mpr hC_conv
  have hlsc : LowerSemicontinuous (charIndicator C) :=
    lowerSemicontinuous_charIndicator_iff.mpr hC_closed
  have h1_pos : (0 : ℝ) < τ₁ := NNReal.coe_pos.2 hτ₁
  have h2_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  set p := proximalOp (charIndicator C) τ₂ x
  have hsub₂ := smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hτ₂ x
  rw [mem_subdifferential_charIndicator_iff] at hsub₂
  refine ((eq_proximalOp_iff_mem_subdifferential hφ hconv hlsc hτ₁).mpr ?_).symm
  rw [mem_subdifferential_charIndicator_iff]
  refine ⟨hsub₂.1, fun z hz ↦ ?_⟩
  have hz₂ := hsub₂.2 z hz
  rw [innerₗ_apply_apply, real_inner_smul_right] at hz₂ ⊢
  have hnonpos : ⟪z - p, x - p⟫_ℝ ≤ 0 := by
    by_contra! hpos
    linarith [mul_pos (inv_pos.2 h2_pos) hpos]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 h1_pos.le) hnonpos

/-- **Nonexpansiveness of indicator proximal evaluations across distinct step sizes**: for a
nonempty, closed, convex subset $C \subseteq H$ and any $\tau_1, \tau_2 > 0$,
$\|\mathrm{prox}_{\tau_1 \iota_C}(x_1) - \mathrm{prox}_{\tau_2 \iota_C}(x_2)\| \le \|x_1 - x_2\|$.
-/
theorem norm_proximalOp_charIndicator_sub_le {C : Set H}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {τ₁ τ₂ : ℝ≥0} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x₁ x₂ : H) :
    ‖proximalOp (charIndicator C) τ₁ x₁ - proximalOp (charIndicator C) τ₂ x₂‖ ≤ ‖x₁ - x₂‖ := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  have hφ : IsProperPotential (charIndicator C) :=
    ⟨charIndicator_ne_bot C, z₀, by simp [charIndicator_of_mem hz₀]⟩
  rw [← proximalOp_charIndicator_eq ⟨z₀, hz₀⟩ hC_closed hC_conv hτ₁ hτ₂ x₂]
  have hd := (lipschitzWith_one_proximalOp hφ (convex_epigraph_charIndicator_iff.mpr hC_conv)
    (lowerSemicontinuous_charIndicator_iff.mpr hC_closed) hτ₁).dist_le_mul x₁ x₂
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at hd

end StepLipschitz

/-! ### Linear proximal formula and saturation witness -/

section LinearWitness

private lemma convex_epigraph_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : H) : Convex ℝ {q : H × ℝ | (⟪c, q.1⟫_ℝ : EReal) ≤ q.2} := by
  rintro ⟨z₁, r₁⟩ hz₁ ⟨z₂, r₂⟩ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hz₁ hz₂ ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith

/-- Closed-form proximal operator of the continuous linear potential $z \mapsto \langle c, z
\rangle$: $\mathrm{prox}_{\tau \langle c, \cdot \rangle}(x) = x - \tau c$ for $\tau > 0$. -/
theorem proximalOp_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : H) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    proximalOp (fun z : H ↦ (⟪c, z⟫_ℝ : EReal)) τ x = x - (τ : ℝ) • c := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p : H := x - (τ : ℝ) • c
  have hc_sub : c ∈ TauCeti.subdifferential (innerₗ H)
      (fun z : H ↦ (⟪c, z⟫_ℝ : EReal)) p := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ ⟪c, z⟫_ℝ)]
    intro y
    rw [innerₗ_apply_apply, real_inner_comm c (y - p), inner_sub_right c y p]
    linarith
  have heq : (τ : ℝ)⁻¹ • (x - p) = c := by
    dsimp only [p]
    rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hτ_pos.ne', one_smul]
  have hsub : (τ : ℝ)⁻¹ • (x - p) ∈
      TauCeti.subdifferential (innerₗ H) (fun z : H ↦ (⟪c, z⟫_ℝ : EReal)) p := by
    rw [heq]; exact hc_sub
  have hmem := mem_moreauYosidaResolvent_of_mem_subdifferential hτ hsub
  have hsubsing := subsingleton_moreauYosidaResolvent
    (φ := fun z : H ↦ (⟪c, z⟫_ℝ : EReal)) hτ
    (fun _ ↦ EReal.coe_ne_bot _) (convex_epigraph_inner c) ⟨0, EReal.coe_ne_top _⟩ x
  refine proximalOp_eq_of_moreauYosidaResolvent_eq_singleton ?_
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hmem, fun h ↦ h ▸ hmem⟩

/-- **Exact saturation witness for proximal step-size Lipschitz stability**: on any nontrivial real
inner product space, the linear potential $\varphi(z) = \langle c, z \rangle$ ($c \ne 0$) saturates
the step-size bound with equality for all $\tau_1, \tau_2 > 0$, with strict positivity whenever
$\tau_1 \ne \tau_2$. -/
theorem exists_nontrivial_eq_proximalOp_stepSize_bound (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ (φ : H → EReal) (x : H),
      IsProperPotential φ ∧ Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} ∧ LowerSemicontinuous φ ∧
        ∀ {τ₁ τ₂ : ℝ≥0}, 0 < τ₁ → 0 < τ₂ →
          ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖ =
            |(τ₁ : ℝ) - (τ₂ : ℝ)| * (‖x - proximalOp φ τ₂ x‖ / (τ₂ : ℝ)) ∧
          (τ₁ ≠ τ₂ → 0 < ‖proximalOp φ τ₁ x - proximalOp φ τ₂ x‖) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : H)
  let φ : H → EReal := fun z ↦ (⟪c, z⟫_ℝ : EReal)
  refine ⟨φ, 0, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, convex_epigraph_inner c,
    (continuous_coe_real_ereal.comp (continuous_const.inner continuous_id)).lowerSemicontinuous,
    fun {τ₁ τ₂} hτ₁ hτ₂ ↦ ?_⟩
  have h2_pos : (0 : ℝ) < τ₂ := NNReal.coe_pos.2 hτ₂
  have hp1 : proximalOp φ τ₁ 0 = -((τ₁ : ℝ) • c) := by
    simpa [φ] using proximalOp_inner c hτ₁ 0
  have hp2 : proximalOp φ τ₂ 0 = -((τ₂ : ℝ) • c) := by
    simpa [φ] using proximalOp_inner c hτ₂ 0
  have hdiff : proximalOp φ τ₁ 0 - proximalOp φ τ₂ 0 = ((τ₂ : ℝ) - (τ₁ : ℝ)) • c := by
    rw [hp1, hp2]; module
  have hnorm_diff : ‖proximalOp φ τ₁ 0 - proximalOp φ τ₂ 0‖ =
      |(τ₁ : ℝ) - (τ₂ : ℝ)| * ‖c‖ := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_sub_comm]
  have hnorm_res : ‖(0 : H) - proximalOp φ τ₂ 0‖ / (τ₂ : ℝ) = ‖c‖ := by
    rw [hp2, zero_sub, neg_neg, norm_smul, Real.norm_of_nonneg h2_pos.le,
      mul_div_cancel_left₀ _ h2_pos.ne']
  refine ⟨by rw [hnorm_diff, hnorm_res], fun hneq ↦ ?_⟩
  rw [hnorm_diff]
  have hτ_ne : (τ₁ : ℝ) ≠ (τ₂ : ℝ) := mt NNReal.coe_injective.eq_iff.mp hneq
  exact mul_pos (abs_sub_pos.2 hτ_ne) (norm_pos_iff.2 hc)

end LinearWitness

end VariationalAnalysis

end

module

public import TauCeti.Analysis.Holder.Localization

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Holder.Inclusion
import TauCeti.Analysis.Holder.Interpolation

/-!
# Hölder Young Absorption, Multiplicative Derivative Interpolation, and Cutoff Localization

This module establishes quantitative interpolation and localization estimates for bounded Hölder
spaces `TauCeti.HolderSpace` ($C_b^{0,\alpha}(X, Y)$) and higher-order bounded jet spaces
`TauCeti.CkHolderSpace` ($C_b^{k,\alpha}(E, F)$):

1. weighted Young absorption for intermediate Hölder seminorms $[f]_{\beta}$
   ($0 < \beta < \alpha$) at arbitrary positive scale $\varepsilon > 0$;
2. the scale-free multiplicative Landau--Kolmogorov--Hölder derivative interpolation inequality
   bounding $\|D^{k+1} f(x)\|$ by $2 (2 M)^{\alpha / (1 + \alpha)} H^{1 / (1 + \alpha)}$, together
   with its specializations to $C_b^{k+1,\alpha}(E, F)$ and $C_b^{1,\alpha}(E, F)$;
3. jet-order agreement of the cutoff localization `TauCeti.CkHolderSpace.cutoff` on the
   topological interior of $\{x \in E : \chi(x) = 1\}$, paired with a nontrivial smooth bump
   witness on $\mathbb{R}$.

## Main declarations

- `HolderSpace.nnHolderNorm_le_young_interpolate`: weighted Young seminorm absorption
  $[f]_{\beta} \le \frac{\beta}{\alpha} \varepsilon^{\alpha / \beta} [f]_{\alpha} +
  (1 - \frac{\beta}{\alpha}) \varepsilon^{-\alpha / (\alpha - \beta)} (2 \|f\|_{\infty})$
  for $0 < \beta < \alpha$ and $\varepsilon > 0$.
- `HolderWith.norm_iteratedFDeriv_succ_le_mul_rpow`: multiplicative Landau--Kolmogorov--Hölder
  inequality $\|D^{k+1} f(x)\| \le 2 (2 M)^{\alpha / (1 + \alpha)} H^{1 / (1 + \alpha)}$.
- `CkHolderSpace.norm_iteratedFDeriv_succ_le_mul_rpow`,
  `CkHolderSpace.norm_fderiv_le_mul_rpow`,
  `CkHolderSpace.norm_iteratedFDeriv_one_le_mul_rpow`: multiplicative derivative
  interpolation bounds on $C_b^{k+1,\alpha}(E, F)$ and $C_b^{1,\alpha}(E, F)$.
- `CkHolderSpace.iteratedFDeriv_cutoff_eq_of_mem_interior`,
  `CkHolderSpace.exists_cutoff_ne_zero_fderiv_ne_zero`: jet-order agreement of
  `TauCeti.CkHolderSpace.cutoff` on $\mathrm{int}\{\chi = 1\}$ and nontrivial localization witness
  on $\mathbb{R}$.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace HolderSpace

variable {α β : ℝ≥0} {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Weighted Young seminorm absorption.** For `0 < β < α` and `ε > 0`, every
`f ∈ C_b^{0,α}(X, Y)` satisfies
`[f]_β ≤ (β / α) ε^(α / β) [f]_α + (1 - β / α) ε^(-α / (α - β)) (2 ‖f‖_∞)`. -/
theorem nnHolderNorm_le_young_interpolate (hβ0 : 0 < β) (hβα : β < α) {ε : ℝ} (hε : 0 < ε)
    (f : TauCeti.HolderSpace α X Y) :
    (nnHolderNorm β (f : X → Y) : ℝ) ≤
      (β / α : ℝ) * ε ^ ((α : ℝ) / β) * nnHolderNorm α (f : X → Y) +
        (1 - (β / α : ℝ)) * ε ^ (-(α : ℝ) / ((α : ℝ) - β)) *
          (2 * ‖f.toBoundedContinuousFunction‖) := by
  have hα0 : 0 < α := hβ0.trans hβα
  have hβR : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hαR : (0 : ℝ) < α := NNReal.coe_pos.2 hα0
  have hsubR : (0 : ℝ) < (α : ℝ) - β := sub_pos.2 (NNReal.coe_lt_coe.2 hβα)
  set θ : ℝ := (β : ℝ) / α
  have hθ0 : 0 ≤ θ := div_nonneg hβR.le hαR.le
  have hθ1 : θ ≤ 1 := (div_le_one hαR).2 (NNReal.coe_le_coe.2 hβα.le)
  have h1θ : 0 ≤ 1 - θ := sub_nonneg.2 hθ1
  have h1θ_eq : 1 - θ = ((α : ℝ) - β) / α := by
    dsimp [θ]; rw [sub_div, div_self hαR.ne']
  set A : ℝ := (nnHolderNorm α (f : X → Y) : ℝ)
  set B : ℝ := 2 * ‖f.toBoundedContinuousFunction‖
  have hA0 : 0 ≤ A := NNReal.coe_nonneg _
  have hB0 : 0 ≤ B := mul_nonneg zero_le_two (norm_nonneg _)
  set p₁ : ℝ := ε ^ ((α : ℝ) / β) * A
  set p₂ : ℝ := ε ^ (-(α : ℝ) / ((α : ℝ) - β)) * B
  have hp₁0 : 0 ≤ p₁ := mul_nonneg (Real.rpow_nonneg hε.le _) hA0
  have hp₂0 : 0 ≤ p₂ := mul_nonneg (Real.rpow_nonneg hε.le _) hB0
  have hinterp : (nnHolderNorm β (f : X → Y) : ℝ) ≤ A ^ θ * B ^ (1 - θ) := by
    have h := NNReal.coe_le_coe.2
      (TauCeti.HolderSpace.nnHolderNorm_le_interpolate hβα.le hα0.ne' f)
    have hexp₁ : ((β / α : ℝ≥0) : ℝ) = θ := NNReal.coe_div β α
    have hexp₂ : ((1 - β / α : ℝ≥0) : ℝ) = 1 - θ := by
      rw [NNReal.coe_sub (div_le_one_of_le₀ hβα.le zero_le), NNReal.coe_one, NNReal.coe_div]
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat, coe_nnNorm, hexp₁, hexp₂,
      A, B] using h
  have hp₁_pow : p₁ ^ θ = ε * A ^ θ := by
    dsimp [p₁]
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) hA0, ← Real.rpow_mul hε.le]
    have hexp : (α : ℝ) / β * θ = 1 := by dsimp [θ]; field_simp [hβR.ne', hαR.ne']
    rw [hexp, Real.rpow_one]
  have hp₂_pow : p₂ ^ (1 - θ) = ε⁻¹ * B ^ (1 - θ) := by
    dsimp [p₂]
    rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) hB0, ← Real.rpow_mul hε.le]
    have hexp : -(α : ℝ) / ((α : ℝ) - β) * (1 - θ) = -1 := by
      rw [h1θ_eq]; field_simp [hsubR.ne', hαR.ne']
    rw [hexp, Real.rpow_neg_one]
  have hprod : A ^ θ * B ^ (1 - θ) = p₁ ^ θ * p₂ ^ (1 - θ) := by
    rw [hp₁_pow, hp₂_pow]
    calc A ^ θ * B ^ (1 - θ) = (ε * ε⁻¹) * (A ^ θ * B ^ (1 - θ)) := by
          rw [mul_inv_cancel₀ hε.ne', one_mul]
      _ = (ε * A ^ θ) * (ε⁻¹ * B ^ (1 - θ)) := by ring
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hθ0 h1θ hp₁0 hp₂0 (add_sub_cancel θ 1)
  calc (nnHolderNorm β (f : X → Y) : ℝ)
      ≤ A ^ θ * B ^ (1 - θ) := hinterp
    _ = p₁ ^ θ * p₂ ^ (1 - θ) := hprod
    _ ≤ θ * p₁ + (1 - θ) * p₂ := hyoung
    _ = (β / α : ℝ) * ε ^ ((α : ℝ) / β) * nnHolderNorm α (f : X → Y) +
          (1 - (β / α : ℝ)) * ε ^ (-(α : ℝ) / ((α : ℝ) - β)) *
            (2 * ‖f.toBoundedContinuousFunction‖) := by
        dsimp [θ, p₁, p₂, A, B]; ring

end HolderSpace

/-! ### Multiplicative Landau--Kolmogorov--Hölder derivative interpolation -/

namespace HolderWith

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Multiplicative Landau--Kolmogorov--Hölder derivative interpolation.** If `D^k f` is
differentiable on `E` with `‖D^k f y‖ ≤ M` everywhere and `D^{k+1} f` is globally `(H, α)`-Hölder,
then `‖D^{k+1} f x‖ ≤ 2 (2 M)^(α / (1 + α)) H^(1 / (1 + α))` for every `x ∈ E` and every
`α ∈ [0, ∞)`. -/
theorem norm_iteratedFDeriv_succ_le_mul_rpow {f : E → F} {k : ℕ} {H α : ℝ≥0}
    (hH : HolderWith H α (iteratedFDeriv ℝ (k + 1) f))
    (hf : Differentiable ℝ (iteratedFDeriv ℝ k f)) {M : ℝ}
    (hM : ∀ y, ‖iteratedFDeriv ℝ k f y‖ ≤ M) (x : E) :
    ‖iteratedFDeriv ℝ (k + 1) f x‖ ≤
      2 * (2 * M) ^ ((α : ℝ) / (1 + (α : ℝ))) * (H : ℝ) ^ (1 / (1 + (α : ℝ))) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have h1α : 0 < 1 + (α : ℝ) := by positivity
  rcases hM0.eq_or_lt with rfl | hM_pos
  · have hzero : iteratedFDeriv ℝ k f = 0 := funext fun y ↦ norm_le_zero_iff.1 (hM y)
    have hf0 : fderiv ℝ (iteratedFDeriv ℝ k f) x = 0 := by
      rw [hzero]; exact fderiv_const_apply (0 : E [×k]→L[ℝ] F)
    rw [← norm_fderiv_iteratedFDeriv, hf0, ContinuousLinearMap.opNorm_zero]
    positivity
  rcases (zero_le : (0 : ℝ≥0) ≤ H).eq_or_lt with hH0 | hH_pos
  · subst hH0
    have hRHS : 2 * (2 * M) ^ ((α : ℝ) / (1 + (α : ℝ))) *
        ((0 : ℝ≥0) : ℝ) ^ (1 / (1 + (α : ℝ))) = 0 := by
      rw [NNReal.coe_zero, Real.zero_rpow (one_div_ne_zero h1α.ne'), mul_zero]
    rw [hRHS]
    by_contra! hpos
    set η : ℝ := ‖iteratedFDeriv ℝ (k + 1) f x‖
    set ε : ℝ := (2 * M + 1) / η
    have hε : 0 < ε := div_pos (by positivity) hpos
    have hbound := hH.norm_iteratedFDeriv_succ_le_of_norm_le hf hM hε x
    rw [NNReal.coe_zero, zero_mul, add_zero] at hbound
    have hlt : 2 * M / ε < η := by
      dsimp [ε]; rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have hH_posR : (0 : ℝ) < H := NNReal.coe_pos.2 hH_pos
    have h2M_pos : 0 < 2 * M := by positivity
    set θ : ℝ := 1 / (1 + (α : ℝ))
    have h1θ : 1 - θ = (α : ℝ) / (1 + (α : ℝ)) := by dsimp [θ]; field_simp [h1α.ne']; ring
    have hθα : θ * (α : ℝ) = 1 - θ := by rw [h1θ]; dsimp [θ]; ring
    set ε : ℝ := (2 * M / (H : ℝ)) ^ θ
    have hε : 0 < ε := Real.rpow_pos_of_pos (div_pos h2M_pos hH_posR) θ
    have hbound := hH.norm_iteratedFDeriv_succ_le_of_norm_le hf hM hε x
    have hterm1 : 2 * M / ε = (2 * M) ^ (1 - θ) * (H : ℝ) ^ θ := by
      dsimp [ε]
      rw [Real.div_rpow h2M_pos.le hH_posR.le θ, div_div_eq_mul_div, mul_div_right_comm]
      have hexp : 2 * M / (2 * M) ^ θ = (2 * M) ^ (1 - θ) := by
        nth_rw 1 [← Real.rpow_one (2 * M)]; exact (Real.rpow_sub h2M_pos 1 θ).symm
      rw [hexp]
    have hterm2 : (H : ℝ) * ε ^ (α : ℝ) = (2 * M) ^ (1 - θ) * (H : ℝ) ^ θ := by
      dsimp [ε]
      rw [← Real.rpow_mul (div_nonneg h2M_pos.le hH_posR.le), hθα,
        Real.div_rpow h2M_pos.le hH_posR.le (1 - θ), mul_div_left_comm]
      have hexpH : (H : ℝ) / (H : ℝ) ^ (1 - θ) = (H : ℝ) ^ θ := by
        nth_rw 1 [← Real.rpow_one (H : ℝ)]; rw [← Real.rpow_sub hH_posR, sub_sub_cancel]
      rw [hexpH, mul_comm]
    rw [hterm1, hterm2, h1θ] at hbound
    linarith

end HolderWith

/-! ### Specializations to `CkHolderSpace` and cutoff localization on `{χ = 1}` -/

namespace CkHolderSpace

/-- Local shortcut normed group instance on bounded continuous multilinear fields. -/
local instance instNormedAddCommGroupBCFMultilinearInterp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] F)) :=
  inferInstance

variable {k : ℕ} {α : ℝ≥0} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `f ∈ C_b^{k+1,α}(E, F)`, the top derivative `D^{k+1} f` satisfies the multiplicative
Landau--Kolmogorov--Hölder bound
`‖D^{k+1} f x‖ ≤ 2 (2 ‖D^k f‖_∞)^(α / (1 + α)) [D^{k+1} f]_α^(1 / (1 + α))`. -/
theorem norm_iteratedFDeriv_succ_le_mul_rpow (f : TauCeti.CkHolderSpace (k + 1) α E F) (x : E) :
    ‖_root_.iteratedFDeriv ℝ (k + 1) f x‖ ≤
      2 * (2 * ‖f.iteratedFDeriv (Fin.castSucc (Fin.last k))‖) ^ ((α : ℝ) / (1 + (α : ℝ))) *
        (nnHolderNorm α (_root_.iteratedFDeriv ℝ (k + 1) f) : ℝ) ^ (1 / (1 + (α : ℝ))) := by
  refine f.memHolder_iteratedFDeriv.holderWith.norm_iteratedFDeriv_succ_le_mul_rpow
    (f.contDiff.differentiable_iteratedFDeriv (by norm_cast; omega)) (fun y ↦ ?_) x
  exact (TauCeti.CkHolderSpace.iteratedFDeriv_eq f (Fin.castSucc (Fin.last k)) y).symm ▸
    (f.iteratedFDeriv (Fin.castSucc (Fin.last k))).norm_coe_le_norm y

private theorem nnHolderNorm_iteratedFDeriv_one_eq (f : TauCeti.CkHolderSpace 1 α E F) :
    nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 f) = nnHolderNorm α (fderiv ℝ f) := by
  have hiff : ∀ C : ℝ≥0,
      HolderWith C α (_root_.iteratedFDeriv ℝ 1 f) ↔ HolderWith C α (fderiv ℝ f) := fun C ↦ by
    rw [← holderOnWith_univ, ← holderOnWith_univ,
      TauCeti.holderOnWith_iteratedFDeriv_succ_iff (j := 0),
      TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
  have h1 : HolderWith (nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 f)) α (fderiv ℝ f) :=
    (hiff _).1 f.memHolder_iteratedFDeriv.holderWith
  have h2 : HolderWith (nnHolderNorm α (fderiv ℝ f)) α (_root_.iteratedFDeriv ℝ 1 f) :=
    (hiff _).2 h1.memHolder.holderWith
  exact le_antisymm h2.nnholderNorm_le h1.nnholderNorm_le

/-- For `f ∈ C_b^{1,α}(E, F)`, the Fréchet derivative satisfies
`‖Df x‖ ≤ 2 (2 ‖f‖_∞)^(α / (1 + α)) [Df]_α^(1 / (1 + α))` at every `x ∈ E`. -/
theorem norm_fderiv_le_mul_rpow (f : TauCeti.CkHolderSpace 1 α E F) (x : E) :
    ‖fderiv ℝ f x‖ ≤
      2 * (2 * ‖f.iteratedFDeriv 0‖) ^ ((α : ℝ) / (1 + (α : ℝ))) *
        (nnHolderNorm α (fderiv ℝ f) : ℝ) ^ (1 / (1 + (α : ℝ))) := by
  have h := norm_iteratedFDeriv_succ_le_mul_rpow (k := 0) f x
  change ‖_root_.iteratedFDeriv ℝ 1 f x‖ ≤
    2 * (2 * ‖f.iteratedFDeriv 0‖) ^ ((α : ℝ) / (1 + (α : ℝ))) *
      (nnHolderNorm α (_root_.iteratedFDeriv ℝ 1 f) : ℝ) ^ (1 / (1 + (α : ℝ))) at h
  rwa [norm_iteratedFDeriv_one, nnHolderNorm_iteratedFDeriv_one_eq] at h

/-- Uniform-norm form of first-order multiplicative derivative interpolation on `C_b^{1,α}(E, F)`:
`‖D^1 f‖_∞ ≤ 2 (2 ‖D^0 f‖_∞)^(α / (1 + α)) [Df]_α^(1 / (1 + α))`. -/
theorem norm_iteratedFDeriv_one_le_mul_rpow (f : TauCeti.CkHolderSpace 1 α E F) :
    ‖f.iteratedFDeriv 1‖ ≤
      2 * (2 * ‖f.iteratedFDeriv 0‖) ^ ((α : ℝ) / (1 + (α : ℝ))) *
        (nnHolderNorm α (fderiv ℝ f) : ℝ) ^ (1 / (1 + (α : ℝ))) := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
  rw [← TauCeti.CkHolderSpace.iteratedFDeriv_eq f 1 x, Fin.val_one, norm_iteratedFDeriv_one]
  exact norm_fderiv_le_mul_rpow f x

/-- On the topological interior of `{y | χ y = 1}`, the localized map
`TauCeti.CkHolderSpace.cutoff` agrees with `f` to every iterated Fréchet derivative order
`j ∈ ℕ`. -/
theorem iteratedFDeriv_cutoff_eq_of_mem_interior {s : Set E} {f : E → F} {χ : E → ℝ}
    {M N H : ℝ≥0} (hf : ContDiffOn ℝ k f s) (hχ : ContDiff ℝ (k + 1) χ)
    (hs : IsOpen s) (hc : Convex ℝ s) (hχs : tsupport χ ⊆ s) (hα : α ≤ 1)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖_root_.iteratedFDeriv ℝ i f x‖ ≤ M)
    (hχb : ∀ i ≤ k + 1, ∀ x, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ N)
    (hfH : HolderOnWith H α (_root_.iteratedFDeriv ℝ k f) s)
    {x : E} (hx : x ∈ interior {y : E | χ y = 1}) (j : ℕ) :
    _root_.iteratedFDeriv ℝ j (TauCeti.CkHolderSpace.cutoff hf hχ hs hc hχs hα hfb hχb hfH) x =
      _root_.iteratedFDeriv ℝ j f x := by
  refine TauCeti.CkHolderSpace.iteratedFDeriv_cutoff_eq hf hχ hs hc hχs hα hfb hχb hfH ?_ j
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy
  exact hy

/-- Non-vacuity witness on `ℝ` with nontrivial target `F`: for `α ≤ 1`, cutting off a linear map
`t ↦ t • v₀` with a smooth bump produces a nonzero supported element of `C_b^{1,α}(ℝ, F)` with
nonzero Fréchet derivative at `0`. -/
theorem exists_cutoff_ne_zero_fderiv_ne_zero [Nontrivial F] (hα : α ≤ 1) :
    ∃ u : TauCeti.CkHolderSpace 1 α ℝ F,
      u ∈ TauCeti.supportedCkHolderSubmodule 1 α (ball 0 3) ∧
        u ≠ 0 ∧ fderiv ℝ u 0 ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight v₀
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχs : tsupport χ ⊆ ball (0 : ℝ) 3 :=
    χ.tsupport_eq.symm ▸ closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)
  let M : ℝ≥0 := 3 * ‖L‖₊
  have hfb : ∀ i ≤ 1, ∀ x ∈ ball (0 : ℝ) 3, ‖_root_.iteratedFDeriv ℝ i L x‖ ≤ M := by
    intro i hi x hx
    have hM_eq : (M : ℝ) = 3 * ‖L‖ := by simp [M]
    rw [hM_eq]
    rcases eq_or_ne i 0 with rfl | hi1
    · rw [norm_iteratedFDeriv_zero]
      have hx3 : ‖x‖ ≤ 3 := (mem_ball_zero_iff.1 hx).le
      exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg L])
    · have hi_eq : i = 1 := by omega
      subst hi_eq
      rw [norm_iteratedFDeriv_one, L.fderiv]
      linarith [norm_nonneg L]
  have hχb_ex : ∀ i : Fin 3, ∃ C : ℝ, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ C := fun i ↦
    (χ.hasCompactSupport.iteratedFDeriv i).exists_bound_of_continuous
      ((χ.contDiff (n := 2)).continuous_iteratedFDeriv (by exact_mod_cast i.is_le))
  choose Cχ hCχ using hχb_ex
  let N : ℝ≥0 := ∑ i : Fin 3, (Cχ i).toNNReal
  have hχb : ∀ i ≤ 2, ∀ x : ℝ, ‖_root_.iteratedFDeriv ℝ i χ x‖ ≤ N := by
    intro i hi x
    let idx : Fin 3 := ⟨i, by omega⟩
    exact (hCχ idx x).trans ((Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2
      (Finset.single_le_sum (f := fun j : Fin 3 ↦ (Cχ j).toNNReal)
        (fun _ _ ↦ zero_le) (Finset.mem_univ idx))))
  have hfH : HolderOnWith 0 α (_root_.iteratedFDeriv ℝ 1 L) (ball (0 : ℝ) 3) := by
    rw [TauCeti.holderOnWith_iteratedFDeriv_succ_iff (j := 0),
      TauCeti.holderOnWith_iteratedFDeriv_zero_iff]
    have hconst : fderiv ℝ L = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hconst]
    exact HolderWith.const.holderOnWith _
  let u : TauCeti.CkHolderSpace 1 α ℝ F :=
    TauCeti.CkHolderSpace.cutoff L.contDiff.contDiffOn (χ.contDiff (n := 2)) isOpen_ball
      (convex_ball 0 3) hχs hα hfb hχb hfH
  have hu_mem : u ∈ TauCeti.supportedCkHolderSubmodule 1 α (ball 0 3) :=
    TauCeti.CkHolderSpace.cutoff_mem_supported _ _ _ _ _ _ _ _ _
  have h0_int : (0 : ℝ) ∈ interior {y : ℝ | χ y = 1} :=
    mem_interior_iff_mem_nhds.2 (χ.eventuallyEq_one)
  have hfderiv0 : fderiv ℝ u 0 = L := by
    have h1 := iteratedFDeriv_cutoff_eq_of_mem_interior L.contDiff.contDiffOn
      (χ.contDiff (n := 2)) isOpen_ball (convex_ball 0 3) hχs hα hfb hχb hfH h0_int 1
    ext1
    have hu1 := congrArg (fun M : ℝ [×1]→L[ℝ] F ↦ M (fun _ ↦ 1)) h1
    simpa [iteratedFDeriv_one_apply, L.fderiv] using hu1
  have hL_ne : L ≠ 0 := fun hL0 ↦ hv₀ (by simpa [L] using congrArg (fun T : ℝ →L[ℝ] F ↦ T 1) hL0)
  have hfderiv_ne : fderiv ℝ u 0 ≠ 0 := hfderiv0 ▸ hL_ne
  have hu_ne : u ≠ 0 := fun hu0 ↦ hfderiv_ne <| by
    rw [hu0, TauCeti.CkHolderSpace.coe_zero]; exact fderiv_const_apply (0 : F)
  exact ⟨u, hu_mem, hu_ne, hfderiv_ne⟩

end CkHolderSpace

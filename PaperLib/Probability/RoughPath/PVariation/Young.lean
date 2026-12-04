module

public import PaperLib.Probability.RoughPath.PVariation.Control
public import PaperLib.Probability.RoughPath.Sewing
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.MeasureTheory.VectorMeasure.FiniteHorizon

import TauCeti.MeasureTheory.VectorMeasure.RiemannSums

/-!
# $p$-Variation Young Integration and Finite-Horizon Stieltjes Bridge

This module develops Young integration in the $p$-variation regime $1 / p + 1 / q > 1$ using
`RoughPath.sewingMap` and `RoughPath.youngIntegral`, and bridges the $p$-variation Young integral to
TauCeti's finite-horizon Riemann–Stieltjes vector-measure integral when the integrator has bounded
variation.

## Main declarations

- `RoughPath.youngVarControl`: continuous superadditive control
  $\omega_Y^{(1/q)/\theta} \omega_X^{(1/p)/\theta}$ ($\theta = 1 / p + 1 / q$) on $[a, b]$.
- `RoughPath.isChaslesAdditiveOn_youngIntegral_of_pVar`,
  `RoughPath.tendsto_partitionGermSum_youngIntegral_of_pVar`: Chasles additivity and vanishing-mesh
  convergence of Riemann sums for `RoughPath.youngIntegral`.
- `RoughPath.norm_youngIntegral_sub_youngGerm_le_of_pVar`,
  `RoughPath.norm_youngIntegral_le_of_pVar`,
  `RoughPath.norm_youngIntegral_le_of_zero_left_of_pVar`,
  `RoughPath.hasFinitePVariationOn_youngIntegral`: local remainder bound, total increment bound,
  vanishing-left-endpoint bound, and $p$-variation regularity of the indefinite Young integral.
- `RoughPath.youngIntegral_eq_stieltjes_of_boundedVariationOn`: identification of
  `RoughPath.youngIntegral Y X (s, t)` with the finite-horizon Stieltjes integral
  `∫ᵛ r in Ioc s t, Y r ∂[ContinuousLinearMap.id ℝ (V →L[ℝ] F); hBV.vectorMeasureIcc hab]`
  whenever $X$ is continuous of bounded variation on $[a, b]$ and $Y$ is continuous on $[s, t]$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace RoughPath

/-! ### Young $p$-variation control and coboundary bound -/

section YoungControl

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Combined continuous superadditive control for $p$-variation Young integration in the regime
$\theta = 1 / p + 1 / q > 1$:
$(s, t) \mapsto \omega_Y(s, t)^{(1/q)/\theta} \omega_X(s, t)^{(1/p)/\theta}$. -/
noncomputable def youngVarControl (p q : ℝ) (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) : ℝ≥0 :=
  let θ : ℝ := 1 / p + 1 / q
  pVariationControl q Y st ^ ((1 / q) / θ) * pVariationControl p X st ^ ((1 / p) / θ)

/-- Explicit equational unfolding of `RoughPath.youngVarControl`. -/
theorem youngVarControl_def (p q : ℝ) (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) :
    youngVarControl p q Y X = fun st : ℝ × ℝ ↦
      let θ : ℝ := 1 / p + 1 / q
      pVariationControl q Y st ^ ((1 / q) / θ) * pVariationControl p X st ^ ((1 / p) / θ) := rfl

/-- Pointwise evaluation of `RoughPath.youngVarControl`. -/
@[simp, grind =]
theorem youngVarControl_apply (p q : ℝ) (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) (st : ℝ × ℝ) :
    youngVarControl p q Y X st =
      let θ : ℝ := 1 / p + 1 / q
      pVariationControl q Y st ^ ((1 / q) / θ) * pVariationControl p X st ^ ((1 / p) / θ) := rfl

/-- Superadditivity of `RoughPath.youngVarControl` on $[a, b]$ when $0 < p, q$. -/
theorem isControlOn_youngVarControl {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hY : HasFinitePVariationOn q Y (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    IsControlOn (youngVarControl p q Y X) (Icc a b) := by
  let θ : ℝ := 1 / p + 1 / q
  have hθ : 0 < θ := by positivity
  let α : ℝ := (1 / q) / θ
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by
    rw [div_lt_one hθ]
    linarith [one_div_pos.mpr hp]
  have h1α : 1 - α = (1 / p) / θ := by
    dsimp only [α, θ]
    have hθ_ne : 1 / p + 1 / q ≠ 0 := hθ.ne'
    field_simp
    ring
  have heq : youngVarControl p q Y X =
      fun st ↦ pVariationControl q Y st ^ α * pVariationControl p X st ^ (1 - α) := by
    ext st
    simp only [youngVarControl_apply, h1α, α, θ]
  rw [heq]
  exact (isControlOn_pVariationControl hq hY).rpow_mul_rpow (isControlOn_pVariationControl hp hX)
    hα0 hα1

/-- Joint continuity of `RoughPath.youngVarControl` on $[a, b] \times [a, b]$ for continuous
paths $Y$ and $X$ of finite $q$- and $p$-variation ($0 < p, q$). -/
theorem continuousOn_youngVarControl {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    ContinuousOn (youngVarControl p q Y X) (Icc a b ×ˢ Icc a b) := by
  have hcont_q := continuousOn_pVariationControl hq hcontY hY
  have hcont_p := continuousOn_pVariationControl hp hcontX hX
  have heq1 : 0 < (1 / q) / (1 / p + 1 / q) := by positivity
  have heq2 : 0 < (1 / p) / (1 / p + 1 / q) := by positivity
  exact ((NNReal.continuous_rpow_const heq1.le).comp_continuousOn hcont_q).mul
    ((NNReal.continuous_rpow_const heq2.le).comp_continuousOn hcont_p)

/-- Evaluation of `(youngVarControl p q Y X (s, t) : ℝ) ^ (1 / p + 1 / q)` for $s \le t$. -/
theorem youngVarControl_rpow_of_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (Y : ℝ → V →L[ℝ] F) (X : ℝ → V) {s t : ℝ} (hst : s ≤ t) :
    (youngVarControl p q Y X (s, t) : ℝ) ^ (1 / p + 1 / q) =
      pVariationSeminorm q Y (Icc s t) * pVariationSeminorm p X (Icc s t) := by
  let θ : ℝ := 1 / p + 1 / q
  have hθ : 0 < θ := by positivity
  rw [youngVarControl_apply, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow,
    Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _),
    ← Real.rpow_mul (NNReal.coe_nonneg _), ← Real.rpow_mul (NNReal.coe_nonneg _),
    div_mul_cancel₀ _ hθ.ne', div_mul_cancel₀ _ hθ.ne',
    pVariationControl_rpow_one_div hq Y hst, pVariationControl_rpow_one_div hp X hst]

/-- Coboundary estimate for `RoughPath.youngGerm` under `youngVarControl` when $0 < p, q$. -/
theorem norm_germCoboundary_youngGerm_le_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hY : HasFinitePVariationOn q Y (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    ∀ ⦃s u t : ℝ⦄, s ∈ Icc a b → u ∈ Icc a b → t ∈ Icc a b → s ≤ u → u ≤ t →
      ‖germCoboundary (youngGerm Y X) (s, u, t)‖ ≤
        1 * (youngVarControl p q Y X (s, t) : ℝ) ^ (1 / p + 1 / q) := by
  intro s u t hs hu ht hsu hut
  rw [one_mul, youngVarControl_rpow_of_le hp hq Y X (hsu.trans hut),
    germCoboundary_youngGerm, norm_neg]
  have hYsu : HasFinitePVariationOn q Y (Icc s u) := hY.mono (Icc_subset_Icc hs.1 (hu.2))
  have hXut : HasFinitePVariationOn p X (Icc u t) := hX.mono (Icc_subset_Icc hu.1 ht.2)
  have hYu : ‖Y u - Y s‖ ≤ pVariationSeminorm q Y (Icc s u) := by
    rw [← dist_eq_norm]
    exact hYsu.dist_le_pVariationSeminorm hq (right_mem_Icc.mpr hsu) (left_mem_Icc.mpr hsu)
  have hXt : ‖X t - X u‖ ≤ pVariationSeminorm p X (Icc u t) := by
    rw [← dist_eq_norm]
    exact hXut.dist_le_pVariationSeminorm hp (right_mem_Icc.mpr hut) (left_mem_Icc.mpr hut)
  have hYmono : pVariationSeminorm q Y (Icc s u) ≤ pVariationSeminorm q Y (Icc s t) :=
    pVariationSeminorm_mono hq (Icc_subset_Icc_right hut) (hY.mono (Icc_subset_Icc hs.1 ht.2))
  have hXmono : pVariationSeminorm p X (Icc u t) ≤ pVariationSeminorm p X (Icc s t) :=
    pVariationSeminorm_mono hp (Icc_subset_Icc_left hsu) (hX.mono (Icc_subset_Icc hs.1 ht.2))
  calc ‖(Y u - Y s) (X t - X u)‖
      ≤ ‖Y u - Y s‖ * ‖X t - X u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ pVariationSeminorm q Y (Icc s u) * pVariationSeminorm p X (Icc u t) :=
        mul_le_mul hYu hXt (norm_nonneg _) (pVariationSeminorm_nonneg _ _ _)
    _ ≤ pVariationSeminorm q Y (Icc s t) * pVariationSeminorm p X (Icc s t) :=
        mul_le_mul hYmono hXmono (pVariationSeminorm_nonneg _ _ _)
          (pVariationSeminorm_nonneg _ _ _)

end YoungControl

/-! ### $p$-Variation Young integration theorems -/

section YoungPVariation

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Full Chasles additivity of `RoughPath.youngIntegral Y X` on $[a, b]$ in the $p$-variation
Young regime ($0 < p, q$, $1 / p + 1 / q > 1$). -/
theorem isChaslesAdditiveOn_youngIntegral_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    IsChaslesAdditiveOn (youngIntegral Y X) (Icc a b) := by
  rw [youngIntegral_def]
  exact isChaslesAdditiveOn_sewingMap (isControlOn_youngVarControl hp hq hY hX)
    (continuousOn_youngVarControl hp hq hcontY hY hcontX hX) hpq zero_le_one
    (norm_germCoboundary_youngGerm_le_pVar hp hq hY hX)

/-- Vanishing-mesh Riemann–Stieltjes sum convergence to `RoughPath.youngIntegral Y X (s, t)`
in the $p$-variation Young regime ($0 < p, q$, $1 / p + 1 / q > 1$). -/
theorem tendsto_partitionGermSum_youngIntegral_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {ι : Type*} {l : Filter ι} {m : ι → ℕ} {π : ∀ k : ι, Fin (m k + 1) → ℝ}
    (hmono : ∀ k, Monotone (π k)) (h0 : ∀ k, π k 0 = s) (hlast : ∀ k, π k (Fin.last (m k)) = t)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in l, ∀ i : Fin (m k), π k i.succ - π k i.castSucc ≤ δ) :
    Tendsto (fun k ↦ partitionGermSum (youngGerm Y X) (π k)) l (𝓝 (youngIntegral Y X (s, t))) :=
  tendsto_partitionGermSum_sewingMap (isControlOn_youngVarControl hp hq hY hX)
    (continuousOn_youngVarControl hp hq hcontY hY hcontX hX) hpq zero_le_one
    (norm_germCoboundary_youngGerm_le_pVar hp hq hY hX) hs ht hst hmono h0 hlast hmesh

/-- Local $p$-variation Young integral remainder estimate ($0 < p, q$, $1 / p + 1 / q > 1$,
$s \le t$ in $[a, b]$):
`‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ ≤ sewingConst (1 / p + 1 / q) *
pVariationSeminorm q Y (Icc s t) * pVariationSeminorm p X (Icc s t)`. -/
theorem norm_youngIntegral_sub_youngGerm_le_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ ≤
      sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
        pVariationSeminorm p X (Icc s t) := by
  have hbound := norm_sewingMap_sub_le_of_control (isControlOn_youngVarControl hp hq hY hX)
    (continuousOn_youngVarControl hp hq hcontY hY hcontX hX) hpq zero_le_one
    (norm_germCoboundary_youngGerm_le_pVar hp hq hY hX) hs ht hst
  rw [one_mul, youngVarControl_rpow_of_le hp hq Y X hst, ← mul_assoc] at hbound
  exact hbound

/-- Total $p$-variation Young integral norm bound for $s \le t$ in $[a, b]$:
`‖youngIntegral Y X (s, t)‖ ≤ (‖Y s‖ + sewingConst (1 / p + 1 / q) *
pVariationSeminorm q Y (Icc s t)) * pVariationSeminorm p X (Icc s t)`. -/
theorem norm_youngIntegral_le_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    ‖youngIntegral Y X (s, t)‖ ≤
      (‖Y s‖ + sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t)) *
        pVariationSeminorm p X (Icc s t) := by
  have hXst : HasFinitePVariationOn p X (Icc s t) := hX.mono (Icc_subset_Icc hs.1 ht.2)
  have hX_inc : ‖X t - X s‖ ≤ pVariationSeminorm p X (Icc s t) := by
    rw [← dist_eq_norm]
    exact hXst.dist_le_pVariationSeminorm hp (right_mem_Icc.mpr hst) (left_mem_Icc.mpr hst)
  have hgerm : ‖Y s (X t - X s)‖ ≤ ‖Y s‖ * pVariationSeminorm p X (Icc s t) :=
    ((Y s).le_opNorm _).trans (mul_le_mul_of_nonneg_left hX_inc (norm_nonneg _))
  have hrem := norm_youngIntegral_sub_youngGerm_le_of_pVar hp hq hpq hcontY hY hcontX hX hs ht hst
  calc ‖youngIntegral Y X (s, t)‖
      = ‖Y s (X t - X s) + (youngIntegral Y X (s, t) - Y s (X t - X s))‖ := by
        congr 1; abel
    _ ≤ ‖Y s (X t - X s)‖ + ‖youngIntegral Y X (s, t) - Y s (X t - X s)‖ := norm_add_le _ _
    _ ≤ ‖Y s‖ * pVariationSeminorm p X (Icc s t) +
          sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
            pVariationSeminorm p X (Icc s t) := add_le_add hgerm hrem
    _ = (‖Y s‖ + sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t)) *
          pVariationSeminorm p X (Icc s t) := by ring

/-- Vanishing-left-endpoint $p$-variation Young integral bound: when $Y(s) = 0$ and $s \le t$ in
$[a, b]$,
`‖youngIntegral Y X (s, t)‖ ≤ sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
pVariationSeminorm p X (Icc s t)`. -/
theorem norm_youngIntegral_le_of_zero_left_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) (hYs : Y s = 0) :
    ‖youngIntegral Y X (s, t)‖ ≤
      sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc s t) *
        pVariationSeminorm p X (Icc s t) := by
  have h := norm_youngIntegral_sub_youngGerm_le_of_pVar hp hq hpq hcontY hY hcontX hX hs ht hst
  simpa only [hYs, zero_apply, sub_zero] using h

/-- Diagonal vanishing of `RoughPath.youngIntegral` in the $p$-variation Young regime. -/
theorem youngIntegral_diag_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    youngIntegral Y X (t, t) = 0 :=
  (isChaslesAdditiveOn_youngIntegral_of_pVar hp hq hpq hcontY hY hcontX hX).diag_eq_zero ht

/-- Endpoint antisymmetry of `RoughPath.youngIntegral` in the $p$-variation Young regime. -/
theorem youngIntegral_swap_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral Y X (t, s) = -youngIntegral Y X (s, t) :=
  (isChaslesAdditiveOn_youngIntegral_of_pVar hp hq hpq hcontY hY hcontX hX).swap_eq_neg hs ht

/-- Additivity of `RoughPath.youngIntegral` in the integrand $Y$ under $p$-variation regularity. -/
theorem youngIntegral_add_left_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y₁ Y₂ : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY₁ : ContinuousOn Y₁ (Icc a b)) (hY₁ : HasFinitePVariationOn q Y₁ (Icc a b))
    (hcontY₂ : ContinuousOn Y₂ (Icc a b)) (hY₂ : HasFinitePVariationOn q Y₂ (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral (Y₁ + Y₂) X (s, t) = youngIntegral Y₁ X (s, t) + youngIntegral Y₂ X (s, t) := by
  have heq : youngGerm (Y₁ + Y₂) X = youngGerm Y₁ X + youngGerm Y₂ X := by
    ext ⟨u, v⟩; simp [youngGerm_apply]
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      youngIntegral (Y₁ + Y₂) X (u, v) = youngIntegral Y₁ X (u, v) + youngIntegral Y₂ X (u, v) :=
    fun u v hu hv huv ↦ by
      refine sewingMap_of_tendsto_of_le huv ?_
      rw [heq]
      simp_rw [dyadicGermSum_add]
      exact (tendsto_dyadicGermSum_sewingMap (isControlOn_youngVarControl hp hq hY₁ hX)
        (continuousOn_youngVarControl hp hq hcontY₁ hY₁ hcontX hX) hpq zero_le_one
        (norm_germCoboundary_youngGerm_le_pVar hp hq hY₁ hX) hu hv huv).add
        (tendsto_dyadicGermSum_sewingMap (isControlOn_youngVarControl hp hq hY₂ hX)
        (continuousOn_youngVarControl hp hq hcontY₂ hY₂ hcontX hX) hpq zero_le_one
        (norm_germCoboundary_youngGerm_le_pVar hp hq hY₂ hX) hu hv huv)
  rcases le_or_gt s t with hst | hlt
  · exact hle hs ht hst
  · rw [youngIntegral_apply, sewingMap_swap_of_lt _ hlt, ← youngIntegral_apply, hle ht hs hlt.le,
      youngIntegral_swap_of_pVar hp hq hpq hcontY₁ hY₁ hcontX hX hs ht,
      youngIntegral_swap_of_pVar hp hq hpq hcontY₂ hY₂ hcontX hX hs ht]
    abel

/-- Real scalar linearity of `RoughPath.youngIntegral` in the integrand $Y$ under $p$-variation
regularity. -/
theorem youngIntegral_smul_left_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) (c : ℝ) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral (c • Y) X (s, t) = c • youngIntegral Y X (s, t) := by
  have heq : youngGerm (c • Y) X = c • youngGerm Y X := by
    ext ⟨u, v⟩; simp [youngGerm_apply]
  rw [youngIntegral_apply, youngIntegral_apply, heq]
  exact sewingMap_smul (isControlOn_youngVarControl hp hq hY hX)
    (continuousOn_youngVarControl hp hq hcontY hY hcontX hX) hpq zero_le_one
    (norm_germCoboundary_youngGerm_le_pVar hp hq hY hX) c hs ht

/-- Subtraction linearity of `RoughPath.youngIntegral` in the integrand $Y$ under $p$-variation
regularity. -/
theorem youngIntegral_sub_left_of_pVar {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y₁ Y₂ : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b : ℝ}
    (hcontY₁ : ContinuousOn Y₁ (Icc a b)) (hY₁ : HasFinitePVariationOn q Y₁ (Icc a b))
    (hcontY₂ : ContinuousOn Y₂ (Icc a b)) (hY₂ : HasFinitePVariationOn q Y₂ (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    youngIntegral (Y₁ - Y₂) X (s, t) = youngIntegral Y₁ X (s, t) - youngIntegral Y₂ X (s, t) := by
  rw [sub_eq_add_neg, youngIntegral_add_left_of_pVar hp hq hpq hcontY₁ hY₁ hcontY₂.neg hY₂.neg
    hcontX hX hs ht, show (-Y₂) = (-1 : ℝ) • Y₂ by ext; simp,
    youngIntegral_smul_left_of_pVar hp hq hpq (-1) hcontY₂ hY₂ hcontX hX hs ht, neg_one_smul,
    ← sub_eq_add_neg]

/-- Finite $p$-variation and seminorm bound for the indefinite Young integral
$t \mapsto \int_a^t Y\,\mathrm{d}X$ on $[a, b]$. -/
theorem hasFinitePVariationOn_youngIntegral {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hpq : 1 < 1 / p + 1 / q) {Y : ℝ → V →L[ℝ] F} {X : ℝ → V} {a b M_Y : ℝ}
    (hMY0 : 0 ≤ M_Y) (hMY : ∀ t ∈ Icc a b, ‖Y t‖ ≤ M_Y)
    (hcontY : ContinuousOn Y (Icc a b)) (hY : HasFinitePVariationOn q Y (Icc a b))
    (hcontX : ContinuousOn X (Icc a b)) (hX : HasFinitePVariationOn p X (Icc a b)) :
    HasFinitePVariationOn p (fun t ↦ youngIntegral Y X (a, t)) (Icc a b) ∧
      pVariationSeminorm p (fun t ↦ youngIntegral Y X (a, t)) (Icc a b) ≤
        (M_Y + sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc a b)) *
          pVariationSeminorm p X (Icc a b) := by
  let C : ℝ := M_Y + sewingConst (1 / p + 1 / q) * pVariationSeminorm q Y (Icc a b)
  have hsew_pos : 0 ≤ sewingConst (1 / p + 1 / q) := (sewingConst_pos hpq).le
  have hC0 : 0 ≤ C := add_nonneg hMY0 (mul_nonneg hsew_pos (pVariationSeminorm_nonneg _ _ _))
  have hchasles := isChaslesAdditiveOn_youngIntegral_of_pVar hp hq hpq hcontY hY hcontX hX
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
      ‖youngIntegral Y X (a, v) - youngIntegral Y X (a, u)‖ ≤
        C * (pVariationControl p X (u, v) : ℝ) ^ (1 / p) := fun u v hu hv huv ↦ by
    have ha : a ∈ Icc a b := left_mem_Icc.mpr (hu.1.trans hu.2)
    rw [← hchasles.eq_sub_of_basepoint ha hu hv, pVariationControl_rpow_one_div hp X huv]
    refine (norm_youngIntegral_le_of_pVar hp hq hpq hcontY hY hcontX hX hu hv huv).trans ?_
    refine mul_le_mul_of_nonneg_right (add_le_add (hMY u hu) ?_) (pVariationSeminorm_nonneg _ _ _)
    exact mul_le_mul_of_nonneg_left
      (pVariationSeminorm_mono hq (Icc_subset_Icc hu.1 hv.2) hY) hsew_pos
  have hfin : HasFinitePVariationOn p (fun t ↦ youngIntegral Y X (a, t)) (Icc a b) := by
    rw [← hasFiniteTwoParamPVar_chordalIncrement_iff p]
    exact (hasFiniteTwoParamPVar_and_twoParamPVar_le_of_control hp hC0
      (isControlOn_pVariationControl hp hX) hle).1
  refine ⟨hfin, ?_⟩
  rcases lt_or_ge b a with hba | hab
  · simp [Icc_eq_empty_of_lt hba, pVariationSeminorm_empty hp]
  · refine (pVariationSeminorm_le_of_control hp hC0
      (isControlOn_pVariationControl hp hX) hle).trans_eq ?_
    rw [pVariationControl_rpow_one_div hp X hab]

/-- **Stieltjes bridge for the Young integral.** When $X$ is continuous of bounded variation on
$[a, b]$ and $Y$ is continuous on $[s, t] \subseteq [a, b]$, `RoughPath.youngIntegral Y X (s, t)`
agrees with TauCeti's finite-horizon Riemann–Stieltjes vector-measure integral. -/
theorem youngIntegral_eq_stieltjes_of_boundedVariationOn [CompleteSpace V] {a b s t : ℝ}
    (hab : a ≤ b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {Y : ℝ → V →L[ℝ] F} (hcontY : ContinuousOn Y (Icc s t))
    {X : ℝ → V} (hcontX : ContinuousOn X (Icc a b)) (hBV : BoundedVariationOn X (Icc a b)) :
    youngIntegral Y X (s, t) =
      ∫ᵛ r in Ioc s t, Y r ∂[ContinuousLinearMap.id ℝ (V →L[ℝ] F); hBV.vectorMeasureIcc hab] := by
  let τ : ℕ → ℕ → ℝ := fun k i ↦ s + (i : ℝ) * ((t - s) / (2 : ℝ) ^ k)
  have hτ_mono : ∀ k, Monotone (τ k) := fun k i j hij ↦ by
    dsimp only [τ]
    have hstep : 0 ≤ (t - s) / (2 : ℝ) ^ k := div_nonneg (sub_nonneg.mpr hst) (by positivity)
    gcongr
  have hτ_zero : ∀ k, τ k 0 = s := fun k ↦ by simp [τ]
  have hτ_last : ∀ k, τ k (2 ^ k) = t := fun k ↦ by
    dsimp only [τ]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2]
    ring
  have hτ_mem : ∀ k i, i ≤ 2 ^ k → τ k i ∈ Icc a b := fun k i hi ↦ by
    have hst_mem : τ k i ∈ Icc s t := by
      simpa only [hτ_zero k, hτ_last k] using (hτ_mono k).mapsTo_Icc ⟨Nat.zero_le i, hi⟩
    exact Icc_subset_Icc hs.1 ht.2 hst_mem
  have hmesh : ∀ k i, i < 2 ^ k → τ k (i + 1) - τ k i ≤ (t - s) / (2 : ℝ) ^ k := fun k i _ ↦ by
    dsimp only [τ]
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hδ : Tendsto (fun k : ℕ ↦ (t - s) / (2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h_stieltjes := MeasureTheory.VectorMeasure.tendsto_sum_tagged_Ioc
    (μ := hBV.vectorMeasureIcc hab) (B := ContinuousLinearMap.id ℝ (V →L[ℝ] F))
    hcontY hτ_mono hτ_zero hτ_last (fun k i _ ↦ ⟨le_rfl, hτ_mono k (Nat.le_succ i)⟩) hmesh hδ
  have hsum_eq : ∀ k,
      (∑ i ∈ Finset.range (2 ^ k), ContinuousLinearMap.id ℝ (V →L[ℝ] F) (Y (τ k i))
        (hBV.vectorMeasureIcc hab (Ioc (τ k i) (τ k (i + 1))))) =
      dyadicGermSum k (youngGerm Y X) (s, t) := fun k ↦ by
    rw [dyadicGermSum_apply, partitionGermSum_def,
      ← Fin.sum_univ_eq_sum_range (fun i ↦
        ContinuousLinearMap.id ℝ (V →L[ℝ] F) (Y (τ k i))
          (hBV.vectorMeasureIcc hab (Ioc (τ k i) (τ k (i + 1)))))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi' : (i : ℕ) < 2 ^ k := i.isLt
    have hmem_i := hτ_mem k i hi'.le
    have hmem_succ := hτ_mem k (i + 1) hi'
    have hci : ContinuousWithinAt X (Icc (τ k i) b) (τ k i) :=
      (hcontX (τ k i) hmem_i).mono (Icc_subset_Icc_left hmem_i.1)
    have hcsucc : ContinuousWithinAt X (Icc (τ k (i + 1)) b) (τ k (i + 1)) :=
      (hcontX (τ k (i + 1)) hmem_succ).mono (Icc_subset_Icc_left hmem_succ.1)
    rw [hBV.vectorMeasureIcc_Ioc hab hci hcsucc hmem_i hmem_succ (hτ_mono k (Nat.le_succ i)),
      ContinuousLinearMap.id_apply]
    simp only [dyadicInterpNode_apply, youngGerm_apply, τ, Fin.val_castSucc, Fin.val_succ,
      Nat.cast_add, Nat.cast_one]
  simp_rw [hsum_eq] at h_stieltjes
  exact sewingMap_of_tendsto_of_le hst h_stieltjes

end YoungPVariation

end RoughPath

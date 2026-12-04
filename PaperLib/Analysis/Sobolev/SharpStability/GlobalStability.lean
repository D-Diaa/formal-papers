module

public import PaperLib.Analysis.Sobolev.SharpStability.BubbleConvergence
public import PaperLib.Analysis.Sobolev.SharpStability.NonlinearExcess

import PaperLib.Analysis.Sobolev.SharpEuclidean.Extremals

/-!
# Qualitative Signed Talenti Convergence and Global Figalli–Zhang Gradient Stability

This module combines Lions's qualitative bubble convergence (`BubbleConvergence`), the sharp
Euclidean Sobolev inequality (`SharpEuclidean/Inequality`), the classification of signed Sobolev
extremals (`SharpEuclidean/Extremals`), and the canonical Talenti elements in `D^{1,p}_0(ℝⁿ)`
(`TalentiD1p0`) to establish:

1. **Qualitative signed Talenti profile convergence** (`1 < p < n`): every minimizing sequence
   `(u_k)` in `D^{1,p}_0(ℝⁿ)` with `‖u_k‖_{L^{p*}} = 1` and `‖u_k‖ → S_{n,p}⁻¹`
   admits a subsequence, scales `lam_k > 0`, translations `y_k ∈ ℝⁿ`, and a sign
   `σ ∈ {-1, 1}` such that
   `σ • dilate (lam_k) (translate (y_k) (u_{φ(k)})) → talentiProfileD1p0 n p` strongly in
   `D^{1,p}_0(ℝⁿ)`.
2. **Global Figalli–Zhang quantitative gradient stability from local stability**
   (`2 ≤ n`, `2n / (n + 2) < p < n`): any local quantitative gradient stability bound in a
   `D^{1,p}_0`-neighborhood of `talentiProfileD1p0 n p` upgrades to the global scale-,
   translation-, and sign-invariant Figalli–Zhang gradient stability inequality for all nonzero
   `u ∈ D^{1,p}_0(ℝⁿ)`, both directly in terms of `talentiBubbleD1p0` and in the existential
   `L^{p*}`-a.e. form used by downstream spherical concentration arguments.

## Main declarations

* `TauCeti.exists_subseq_translate_dilate_tendsto_talentiProfileD1p0`:
  qualitative signed Talenti profile convergence in `D^{1,p}_0(ℝⁿ)` (`1 < p < n`).
* `TauCeti.exists_talenti_gradient_stability_d1p0_of_local`:
  global Figalli–Zhang quantitative gradient stability in `D^{1,p}_0(ℝⁿ)` with explicit
  `talentiBubbleD1p0` approximant, parameterized by local quantitative stability around
  `talentiProfileD1p0 n p`.
* `TauCeti.exists_figalli_zhang_stability_of_local`:
  global Figalli–Zhang quantitative gradient stability in existential `U : D1p0` form matching
  downstream `L^{p*}`-a.e. Talenti bubble interfaces.
* `TauCeti.talentiProfileD1p0_qualitative_convergence_witness`:
  concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Real Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

/-! ### 1. Abstract group-action algebra and concrete `D^{1,p}_0` specialization -/

section GroupActionHelpers

/-- Mean-value upper bound `x ^ p - 1 ≤ p * 2 ^ (p - 1) * (x - 1)` for `1 < p` and
`1 ≤ x ≤ 2`. -/
private lemma rpow_sub_one_le_mul_sub_one {p x : ℝ} (hp : 1 < p) (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    x ^ p - 1 ≤ p * (2 : ℝ) ^ (p - 1) * (x - 1) := by
  rcases eq_or_lt_of_le hx1 with rfl | h1x
  · simp
  obtain ⟨ξ, ⟨hξ1, hξx⟩, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t ↦ p * t ^ (p - 1)) h1x
    (fun t ht ↦ (Real.continuousAt_rpow_const t p
      (Or.inl (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt)
    (fun t ht ↦ by
      simpa using Real.hasDerivAt_rpow_const (x := t) (p := p)
        (Or.inl (zero_lt_one.trans ht.1).ne'))
  rw [Real.one_rpow, eq_div_iff (sub_pos.mpr h1x).ne'] at hslope
  have hξ_pos : 0 ≤ ξ := (zero_lt_one.trans hξ1).le
  have hξ_pow : ξ ^ (p - 1) ≤ (2 : ℝ) ^ (p - 1) :=
    Real.rpow_le_rpow hξ_pos (hξx.le.trans hx2) (sub_nonneg.mpr hp.le)
  have h1 : p * ξ ^ (p - 1) * (x - 1) ≤ p * (2 : ℝ) ^ (p - 1) * (x - 1) := by
    gcongr
  linarith

/-- Abstract pull-back of `D(r_k)(T(y_k) w_k) → c • T(-z₀)(D(lam₀) V₀)` to
`c • D(lam₀⁻¹ * r_k)(T(r_k⁻¹ • z₀ + y_k) w_k) → V₀` in a real normed space `X`. -/
private lemma abstract_tendsto_profile_of_bubble_limit
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (V₀ U : X) (T : Y → X ≃ₗᵢ[ℝ] X) (D : ∀ r : ℝ, 0 < r → X ≃ₗᵢ[ℝ] X)
    (hT_add : ∀ y₁ y₂ : Y, ∀ w : X, T (y₁ + y₂) w = T y₁ (T y₂ w))
    (hT_cancel : ∀ y : Y, ∀ w : X, T y (T (-y) w) = w)
    (hD_mul : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : X),
      D (r * s) (mul_pos hr hs) w = D r hr (D s hs w))
    (hD_cancel : ∀ {r : ℝ} (hr : 0 < r) (w : X), D r⁻¹ (inv_pos.mpr hr) (D r hr w) = w)
    (hDT_comm : ∀ {r : ℝ} (hr : 0 < r) (y : Y) (w : X),
      D r hr (T y w) = T (r • y) (D r hr w))
    {c lam₀ : ℝ} (hc : c = 1 ∨ c = -1) (hlam₀ : 0 < lam₀) (z₀ : Y)
    (hU : U = c • T (-z₀) (D lam₀ hlam₀ V₀))
    {w_seq : ℕ → X} {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) {y : ℕ → Y}
    (hconv : Tendsto (fun k ↦ D (r k) (hr k) (T (y k) (w_seq k))) atTop (𝓝 U)) :
    Tendsto (fun k ↦ c • D (lam₀⁻¹ * r k) (mul_pos (inv_pos.mpr hlam₀) (hr k))
      (T ((r k)⁻¹ • z₀ + y k) (w_seq k))) atTop (𝓝 V₀) := by
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have h1 := (T z₀).continuous.continuousAt.tendsto.comp hconv
  have h2 := (D lam₀⁻¹ (inv_pos.mpr hlam₀)).continuous.continuousAt.tendsto.comp h1
  have h3 := h2.const_smul c
  have hlim : c • D lam₀⁻¹ (inv_pos.mpr hlam₀) (T z₀ U) = V₀ := by
    rw [hU, map_smul, map_smul, hT_cancel, hD_cancel, smul_smul, hcc, one_smul]
  rw [hlim] at h3
  refine h3.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  congr 1
  rw [hD_mul (inv_pos.mpr hlam₀) (hr k)]
  congr 1
  calc T z₀ (D (r k) (hr k) (T (y k) (w_seq k)))
      = T z₀ (T (r k • y k) (D (r k) (hr k) (w_seq k))) := by rw [hDT_comm (hr k)]
    _ = T (z₀ + r k • y k) (D (r k) (hr k) (w_seq k)) := (hT_add _ _ _).symm
    _ = T (r k • ((r k)⁻¹ • z₀ + y k)) (D (r k) (hr k) (w_seq k)) := by
        rw [smul_add, smul_inv_smul₀ (hr k).ne']
    _ = D (r k) (hr k) (T ((r k)⁻¹ • z₀ + y k) (w_seq k)) := (hDT_comm (hr k) _ _).symm

/-- Abstract deficit-to-neighborhood contradiction argument on a normed space `X`. -/
private lemma abstract_exists_deficit_threshold
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ)
    (V₀ : X) (T : Y → X ≃ₗᵢ[ℝ] X) (D : ∀ r : ℝ, 0 < r → X ≃ₗᵢ[ℝ] X)
    (L : X →L[ℝ] Z)
    (hSob : ∀ w : X, ‖L w‖ ≤ S * ‖w‖)
    (hQual : ∀ {u : ℕ → X}, (∀ k, ‖L (u k)‖ = 1) →
      Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 S⁻¹) →
      ∃ (φ : ℕ → ℕ) (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k)
        (y₀ : ℕ → Y) (σ : ℝ),
        StrictMono φ ∧ (σ = 1 ∨ σ = -1) ∧
        Tendsto (fun k ↦ σ • D (lam k) (hlam k) (T (y₀ k) (u (φ k)))) atTop (𝓝 V₀)) :
    ∃ δ_def > 0, δ_def ≤ 1 ∧
      ∀ w : X, ‖L w‖ = 1 → S * ‖w‖ - 1 < δ_def →
        ∃ (lam : ℝ) (hlam : 0 < lam) (y₀ : Y) (σ : ℝ),
          (σ = 1 ∨ σ = -1) ∧ ‖σ • D lam hlam (T y₀ w) - V₀‖ < δ := by
  by_contra hnone
  push Not at hnone
  have hex_seq : ∀ k : ℕ, ∃ w : X,
      ‖L w‖ = 1 ∧ S * ‖w‖ - 1 < 1 / ((k : ℝ) + 1) ∧
      ∀ (lam : ℝ) (hlam : 0 < lam) (y₀ : Y) (σ : ℝ), (σ = 1 ∨ σ = -1) →
        δ ≤ ‖σ • D lam hlam (T y₀ w) - V₀‖ := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk_le1 : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact hnone (1 / ((k : ℝ) + 1)) hk_pos hk_le1
  choose u hu_norm hu_def hu_far using hex_seq
  have hu_min : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 S⁻¹) := by
    have hdiff_tend : Tendsto (fun k ↦ ‖u k‖ - S⁻¹) atTop (𝓝 0) := by
      refine squeeze_zero_norm'
        (f := fun k ↦ ‖u k‖ - S⁻¹)
        (a := fun k ↦ S⁻¹ * (1 / ((k : ℝ) + 1))) ?_ ?_
      · refine Eventually.of_forall fun k ↦ ?_
        have h1 : (1 : ℝ) ≤ S * ‖u k‖ := (hu_norm k).symm.trans_le (hSob (u k))
        have hge : S⁻¹ ≤ ‖u k‖ := by rw [inv_le_iff_one_le_mul₀ hS, mul_comm]; exact h1
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hge)]
        have hmul := mul_le_mul_of_nonneg_left (hu_def k).le (inv_nonneg.mpr hS.le)
        have heq : S⁻¹ * (S * ‖u k‖ - 1) = ‖u k‖ - S⁻¹ := by
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hS.ne', one_mul, mul_one]
        linarith [hmul, heq]
      · have hmul : Tendsto (fun k : ℕ ↦ S⁻¹ * (1 / ((k : ℝ) + 1)))
            atTop (𝓝 (S⁻¹ * 0)) :=
          tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [mul_zero] using hmul
    simpa only [sub_add_cancel, zero_add] using hdiff_tend.add_const S⁻¹
  obtain ⟨φ, lam, hlam, y₀, σ, _, hσ, hconv⟩ := hQual hu_norm hu_min
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hconv) δ hδ).exists
  rw [dist_eq_norm] at hk
  exact not_lt_of_ge (hu_far (φ k) (lam k) (hlam k) (y₀ k) σ hσ) hk

/-- Abstract global-from-local quantitative stability reduction on a normed space `X` equipped
with linear isometric translations `T`, dilations `D`, and an injective continuous linear map
`L : X → Z` that intertwines `T` and `D` in norm and satisfies `‖L u‖ ≤ S * ‖u‖`. -/
private lemma abstract_global_stability_of_local
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {p S : ℝ} (hp : 1 < p) (hS : 0 < S)
    (V₀ : X) (T : Y → X ≃ₗᵢ[ℝ] X) (D : ∀ r : ℝ, 0 < r → X ≃ₗᵢ[ℝ] X)
    (B : ℝ → ℝ → Y → X) (L : X →L[ℝ] Z)
    (hL_inj : Function.Injective L)
    (hSob : ∀ u : X, ‖L u‖ ≤ S * ‖u‖)
    (hL_T : ∀ (y : Y) (u : X), ‖L (T y u)‖ = ‖L u‖)
    (hL_D : ∀ {r : ℝ} (hr : 0 < r) (u : X), ‖L (D r hr u)‖ = ‖L u‖)
    (hT_add : ∀ y₁ y₂ : Y, ∀ w : X, T (y₁ + y₂) w = T y₁ (T y₂ w))
    (hT_neg_cancel : ∀ y : Y, ∀ w : X, T (-y) (T y w) = w)
    (hD_mul : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (w : X),
      D (r * s) (mul_pos hr hs) w = D r hr (D s hs w))
    (hD_inv_cancel : ∀ {r : ℝ} (hr : 0 < r) (w : X), D r⁻¹ (inv_pos.mpr hr) (D r hr w) = w)
    (hDT_comm : ∀ {r : ℝ} (hr : 0 < r) (y : Y) (w : X),
      D r hr (T y w) = T (r • y) (D r hr w))
    (hB_eq : ∀ (c : ℝ) {lam : ℝ} (hlam : 0 < lam) (y₀ : Y),
      B c lam y₀ = c • T (-y₀) (D lam hlam V₀))
    (hB_norm_one : ∀ c : ℝ, ‖B c 1 0‖ = |c| * S⁻¹)
    {δ C_loc δ_def : ℝ} (hC_loc : 0 < C_loc) (hδ_def_pos : 0 < δ_def)
    (hδ_def_le1 : δ_def ≤ 1)
    (hnear : ∀ w : X, ‖L w‖ = 1 → S * ‖w‖ - 1 < δ_def →
      ∃ (lam : ℝ) (hlam : 0 < lam) (y₀ : Y) (σ : ℝ),
        (σ = 1 ∨ σ = -1) ∧ ‖σ • D lam hlam (T y₀ w) - V₀‖ < δ)
    (hloc : ∀ v : X, ‖v - V₀‖ < δ →
      ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : Y,
        ‖v - B c lam y₀‖ ^ max 2 p ≤ C_loc * (S ^ p * ‖v‖ ^ p - ‖L v‖ ^ p)) :
    ∃ C_fz > 0, ∀ u : X, u ≠ 0 →
      ∃ (c lam : ℝ) (y₀ : Y),
        c ≠ 0 ∧ 0 < lam ∧
        (‖u - B c lam y₀‖ / ‖u‖) ^ max 2 p ≤ C_fz * (S * ‖u‖ / ‖L u‖ - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hγ_pos : 0 < max 2 p := lt_of_lt_of_le two_pos (le_max_left 2 p)
  let C_large : ℝ := (3 / 2 : ℝ) ^ max 2 p / δ_def
  let C_small : ℝ := S ^ max 2 p * C_loc * (p * (2 : ℝ) ^ (p - 1))
  let C_fz : ℝ := max C_large C_small
  have hC_fz_pos : 0 < C_fz :=
    lt_of_lt_of_le (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hδ_def_pos) (le_max_left _ _)
  refine ⟨C_fz, hC_fz_pos, fun u hu_ne ↦ ?_⟩
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have hu_L_ne : L u ≠ 0 := fun h0 ↦ hu_ne (hL_inj (by rwa [map_zero]))
  have hu_L_pos : 0 < ‖L u‖ := norm_pos_iff.mpr hu_L_ne
  let α : ℝ := ‖L u‖
  let w : X := α⁻¹ • u
  have hw_L : ‖L w‖ = 1 := by
    dsimp only [w, α]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_L_pos),
      inv_mul_cancel₀ hu_L_pos.ne']
  have hw_norm : ‖w‖ = ‖u‖ / α := by
    dsimp only [w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_L_pos), inv_mul_eq_div]
  have hdef_eq : S * ‖w‖ - 1 = S * ‖u‖ / α - 1 := by
    rw [hw_norm, mul_div_assoc]
  by_cases hbig : δ_def ≤ S * ‖w‖ - 1
  · let c : ℝ := (1 / 2 : ℝ) * S * ‖u‖
    have hc_pos : 0 < c := by positivity
    refine ⟨c, 1, 0, hc_pos.ne', one_pos, ?_⟩
    have hB_norm : ‖B c 1 0‖ = (1 / 2 : ℝ) * ‖u‖ := by
      rw [hB_norm_one c, abs_of_pos hc_pos]
      dsimp only [c]
      field_simp [hS.ne']
    have hsub_le : ‖u - B c 1 0‖ / ‖u‖ ≤ 3 / 2 := by
      rw [div_le_iff₀ hu_norm_pos]
      linarith [norm_sub_le u (B c 1 0), hB_norm]
    have hpow_le : (‖u - B c 1 0‖ / ‖u‖) ^ max 2 p ≤ (3 / 2 : ℝ) ^ max 2 p :=
      Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hu_norm_pos.le) hsub_le hγ_pos.le
    have hdef_ge : δ_def ≤ S * ‖u‖ / α - 1 := hdef_eq ▸ hbig
    have h1 : (3 / 2 : ℝ) ^ max 2 p ≤ C_large * (S * ‖u‖ / α - 1) := by
      dsimp only [C_large]
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ_def_pos]
      exact mul_le_mul_of_nonneg_left hdef_ge (Real.rpow_nonneg (by norm_num) _)
    have h2 : C_large * (S * ‖u‖ / α - 1) ≤ C_fz * (S * ‖u‖ / α - 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (hδ_def_pos.le.trans hdef_ge)
    exact hpow_le.trans (h1.trans h2)
  · push Not at hbig
    obtain ⟨lam₁, hlam₁_pos, y₁, σ, hσ, hv_near⟩ := hnear w hw_L hbig
    let v : X := σ • D lam₁ hlam₁_pos (T y₁ w)
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ_sq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hv_norm : ‖v‖ = ‖w‖ := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul,
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have hv_L : ‖L v‖ = 1 := by
      dsimp only [v]
      rw [map_smul, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul, hL_D hlam₁_pos, hL_T, hw_L]
    obtain ⟨c₀, lam₀, hc₀_pos, hlam₀_pos, y₀, hloc_bd⟩ := hloc v hv_near
    let c_u : ℝ := α * σ * c₀
    let lam_u : ℝ := lam₁⁻¹ * lam₀
    let y_u : Y := y₁ + lam₁⁻¹ • y₀
    have hc_u_ne : c_u ≠ 0 := by
      dsimp only [c_u]
      have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
      exact mul_ne_zero (mul_ne_zero hu_L_pos.ne' hσ_ne) hc₀_pos.ne'
    have hlam_u_pos : 0 < lam_u := mul_pos (inv_pos.mpr hlam₁_pos) hlam₀_pos
    refine ⟨c_u, lam_u, y_u, hc_u_ne, hlam_u_pos, ?_⟩
    have hrecon_u : u = α • (σ • T (-y₁) (D lam₁⁻¹ (inv_pos.mpr hlam₁_pos) v)) := by
      dsimp only [v, w]
      rw [map_smul, map_smul, hD_inv_cancel, hT_neg_cancel, smul_smul σ σ, hσ_sq, one_smul,
        smul_smul, mul_inv_cancel₀ hu_L_pos.ne', one_smul]
    have hrecon_B : B c_u lam_u y_u =
        α • (σ • T (-y₁)
          (D lam₁⁻¹ (inv_pos.mpr hlam₁_pos) (B c₀ lam₀ y₀))) := by
      rw [hB_eq c_u hlam_u_pos y_u, hB_eq c₀ hlam₀_pos y₀, map_smul, map_smul, smul_smul,
        smul_smul, show α * σ * c₀ = c_u from rfl]
      congr 1
      rw [hDT_comm (inv_pos.mpr hlam₁_pos), ← hT_add, ← hD_mul]
      have hneg : -y₁ + lam₁⁻¹ • -y₀ = -y_u := by
        dsimp only [y_u]; rw [smul_neg, neg_add]
      rw [hneg]
    have hdist_eq : ‖u - B c_u lam_u y_u‖ / ‖u‖ =
        ‖v - B c₀ lam₀ y₀‖ / ‖v‖ := by
      have hsub_eq : u - B c_u lam_u y_u =
          α • (σ • T (-y₁) (D lam₁⁻¹ (inv_pos.mpr hlam₁_pos)
            (v - B c₀ lam₀ y₀))) := by
        rw [hrecon_u, hrecon_B, map_sub, map_sub, smul_sub, smul_sub]
      rw [hsub_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hu_L_pos, hσ_abs, one_mul,
        LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, hv_norm, hw_norm]
      dsimp only [α]
      field_simp [hu_L_pos.ne', hu_norm_pos.ne']
    have hSv_ge1 : 1 ≤ S * ‖v‖ := hv_L.symm.trans_le (hSob v)
    have hSv_le2 : S * ‖v‖ ≤ 2 := by rw [hv_norm]; linarith
    have hv_ge_invS : S⁻¹ ≤ ‖v‖ := by
      rw [inv_le_iff_one_le_mul₀ hS, mul_comm]; exact hSv_ge1
    have hv_pos : 0 < ‖v‖ := (inv_pos.mpr hS).trans_le hv_ge_invS
    have hinv_v_le : ‖v‖⁻¹ ≤ S := (inv_le_comm₀ hv_pos hS).mpr hv_ge_invS
    have hloc_rhs : S ^ p * ‖v‖ ^ p - ‖L v‖ ^ p ≤
        p * (2 : ℝ) ^ (p - 1) * (S * ‖u‖ / α - 1) := by
      rw [hv_L, Real.one_rpow, ← Real.mul_rpow hS.le (norm_nonneg v)]
      calc (S * ‖v‖) ^ p - 1
          ≤ p * (2 : ℝ) ^ (p - 1) * (S * ‖v‖ - 1) :=
            rpow_sub_one_le_mul_sub_one hp hSv_ge1 hSv_le2
        _ = p * (2 : ℝ) ^ (p - 1) * (S * ‖u‖ / α - 1) := by rw [hv_norm, hdef_eq]
    rw [hdist_eq, div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.mpr hv_pos.le)]
    have hpow_inv : (‖v‖⁻¹) ^ max 2 p ≤ S ^ max 2 p :=
      Real.rpow_le_rpow (inv_nonneg.mpr hv_pos.le) hinv_v_le hγ_pos.le
    calc ‖v - B c₀ lam₀ y₀‖ ^ max 2 p * (‖v‖⁻¹) ^ max 2 p
        ≤ (C_loc * (S ^ p * ‖v‖ ^ p - ‖L v‖ ^ p)) * S ^ max 2 p :=
          mul_le_mul hloc_bd hpow_inv (Real.rpow_nonneg (inv_nonneg.mpr hv_pos.le) _)
            (mul_nonneg hC_loc.le (sub_nonneg.mpr (by
              rw [hv_L, Real.one_rpow, ← Real.mul_rpow hS.le (norm_nonneg v)]
              exact Real.one_le_rpow hSv_ge1 hp0.le)))
      _ ≤ (C_loc * (p * (2 : ℝ) ^ (p - 1) * (S * ‖u‖ / α - 1))) * S ^ max 2 p := by gcongr
      _ = C_small * (S * ‖u‖ / α - 1) := by dsimp only [C_small]; ring
      _ ≤ C_fz * (S * ‖u‖ / α - 1) := by
          have hdef_nn : 0 ≤ S * ‖u‖ / α - 1 := by rw [← hdef_eq, ← hv_norm]; linarith
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) hdef_nn

/-- Commutation of translation and dilation in `D^{1,p}_0(ℝⁿ)`:
`dilate r (translate y u) = translate (r • y) (dilate r u)`. -/
private lemma d1p0_dilate_translate {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y : EuclideanSpace ℝ (Fin n))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) r hr
        (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) y u) =
      D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (r • y)
        (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p)
          r hr u) := by
  let E := EuclideanSpace ℝ (Fin n)
  let psE := ENNReal.ofReal (sobolevConjugate n p)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ psE) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
  rw [D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hr,
    D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
    D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
    D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hr]
  set f : Lp ℝ psE nu := D1p0.sobolevEmbeddingL hexp u
  have hqmp_smul : QuasiMeasurePreserving (fun x : E ↦ r⁻¹ • x) nu nu :=
    Measure.quasiMeasurePreserving_smul nu (inv_ne_zero hr.ne')
  have hqmp_tr : QuasiMeasurePreserving (fun x : E ↦ x + r • y) nu nu :=
    (measurePreserving_add_right nu (r • y)).quasiMeasurePreserving
  apply Lp.ext
  filter_upwards [Measure.coeFn_dilateLp (μ := nu) hr (nu.translateLp psE y f),
    hqmp_smul.ae_eq_comp (Measure.coeFn_translateLp (mu := nu) y f),
    Measure.coeFn_translateLp (mu := nu) (r • y) (nu.dilateLp psE r hr f),
    hqmp_tr.ae_eq_comp (Measure.coeFn_dilateLp (μ := nu) hr f)] with x hx1 hx2 hx3 hx4
  simp only [Function.comp_apply] at hx2 hx3 hx4
  rw [hx1, hx2, hx3, hx4, smul_add, inv_smul_smul₀ hr.ne']

/-- Right inverse of `D1p0.translate`: `translate (-y) (translate y u) = u`. -/
private lemma d1p0_translate_neg_self {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y : EuclideanSpace ℝ (Fin n))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (-y)
        (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) y u) =
      u := by
  rw [← D1p0.translate_add, neg_add_cancel, D1p0.translate_zero]

/-- Left inverse of `D1p0.translate`: `translate y (translate (-y) u) = u`. -/
private lemma d1p0_translate_self_neg {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y : EuclideanSpace ℝ (Fin n))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) y
        (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) (-y) u) =
      u := by
  rw [← D1p0.translate_add, add_neg_cancel, D1p0.translate_zero]

/-- Right inverse of `D1p0.dilate`: `dilate r⁻¹ (dilate r u) = u`. -/
private lemma d1p0_dilate_inv_self {n : ℕ} {p r : ℝ} (hr : 0 < r)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) r⁻¹
        (inv_pos.mpr hr)
        (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) r hr u) =
      u := by
  rw [← D1p0.dilate_symm hr]
  exact (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (ENNReal.ofReal p) r hr).symm_apply_apply u

/-- Exact `L^{p*}` norm of `talentiProfileD1p0 n p` equals `1`. -/
private lemma norm_sobolevEmbeddingL_talentiProfileD1p0 {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (talentiProfileD1p0 n p)‖ = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpstar_pos : 0 < sobolevConjugate n p := sobolevConjugate_pos hp0 hpn
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hrpow : ‖D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p)‖ ^ sobolevConjugate n p =
      (1 : ℝ) ^ sobolevConjugate n p := by
    rw [Real.one_rpow, ← Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow hp hpn,
      ← integral_talentiProfile_rpow_sobolevConjugate (n := n) hp hpn]
    refine integral_congr_ae ?_
    filter_upwards [sobolevEmbeddingL_talentiProfileD1p0_ae hp hpn] with y hy
    rw [hy, abs_of_nonneg (talentiProfile_nonneg hp hpn y)]
  exact (Real.rpow_left_inj (norm_nonneg _) zero_le_one hpstar_pos.ne').mp hrpow

/-- Exact `L^{p*}` norm invariance of `D1p0.translate`. -/
private lemma norm_sobolevEmbeddingL_translate {n : ℕ} {p : ℝ}
    (hp : 1 < p) (hpn : p < n) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (y : EuclideanSpace ℝ (Fin n))
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) y u)‖ =
      ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) u‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  rw [D1p0.sobolevEmbeddingL_translate ENNReal.ofReal_ne_top hexp,
    LinearIsometryEquiv.norm_map]

/-- Exact `L^{p*}` norm invariance of `D1p0.dilate`. -/
private lemma norm_sobolevEmbeddingL_dilate {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hpn : p < n) (hr : 0 < r) [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p) r hr u)‖ =
      ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) u‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hnu_haar : nu.IsAddHaarMeasure := by
    dsimp [nu]; rw [Measure.restrict_univ]; infer_instance
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn
  rw [D1p0.sobolevEmbeddingL_dilate ENNReal.ofReal_ne_top hexp hr,
    LinearIsometryEquiv.norm_map]

/-- Exact `L^{p*}` norm of `talentiBubbleD1p0 n p c lam y₀` equals `|c|` for `0 < lam`. -/
private lemma norm_sobolevEmbeddingL_talentiBubbleD1p0 {n : ℕ} {p c lam : ℝ}
    (hp : 1 < p) (hpn : p < n) (hlam : 0 < lam) (y₀ : EuclideanSpace ℝ (Fin n))
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] :
    ‖D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
        (talentiBubbleD1p0 n p c lam y₀)‖ = |c| := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  rw [talentiBubbleD1p0_def, dite_eq_left hlam, map_smul, norm_smul, Real.norm_eq_abs,
    norm_sobolevEmbeddingL_translate hp hpn, norm_sobolevEmbeddingL_dilate hp hpn hlam,
    norm_sobolevEmbeddingL_talentiProfileD1p0 hp hpn, mul_one]

end GroupActionHelpers

/-! ### 2. Part (a): Qualitative signed Talenti profile convergence -/

section QualitativeConvergence

/-- **Qualitative signed Talenti profile convergence in `D^{1,p}_0(ℝⁿ)`** (`1 < p < n`):
every minimizing sequence `(u_k)` in `D^{1,p}_0(ℝⁿ)` with `‖u_k‖_{L^{p*}} = 1` and
`‖u_k‖ → (sharpSobolevConst n p)⁻¹` admits a strictly increasing subsequence `φ`, dilation
scales `lam_k > 0`, translations `y₀_k ∈ ℝⁿ`, and a sign `σ ∈ {-1, 1}` such that
`σ • D1p0.dilate (lam_k) (D1p0.translate (y₀_k) (u_{φ(k)})) → talentiProfileD1p0 n p`
strongly in `D^{1,p}_0(ℝⁿ)`. -/
theorem exists_subseq_translate_dilate_tendsto_talentiProfileD1p0 {n : ℕ} {p : ℝ}
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)] (hp : 1 < p) (hpn : p < n)
    {u : ℕ → D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)}
    (hu_norm : ∀ k,
      ‖D1p0.sobolevEmbeddingL
          (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) (u k)‖ = 1)
    (hu_min : Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 (sharpSobolevConst n p)⁻¹)) :
    ∃ (φ : ℕ → ℕ) (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k)
      (y₀ : ℕ → EuclideanSpace ℝ (Fin n)) (σ : ℝ),
      StrictMono φ ∧ (σ = 1 ∨ σ = -1) ∧
      Tendsto (fun k ↦
          σ • D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p)
            (lam k) (hlam k)
            (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p)
              (y₀ k) (u (φ k))))
        atTop (𝓝 (talentiProfileD1p0 n p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  have hSob : ∀ w : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
      ‖D1p0.sobolevEmbeddingL (sobolevConjugate_ennreal_inv_add_finrank_inv_eq hp hpn) w‖ ≤
        sharpSobolevConst n p * ‖w‖ := fun w ↦ sharp_sobolev_d1p0 hp hpn w
  obtain ⟨φ, r, hr, y, U, hφ, hU_emb, hU_norm, hconv⟩ :=
    exists_subseq_translate_dilate_tendsto_extremal_euclideanSpace hp hpn hS_pos hSob
      hu_norm hu_min
  have hU_ne : U ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, norm_zero] at hU_emb
    exact zero_ne_one hU_emb
  have hU_eq : (∫ x : EuclideanSpace ℝ (Fin n),
      |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) U :
        EuclideanSpace ℝ (Fin n) → ℝ) x| ^ sobolevConjugate n p) ^
        (((n : ℝ) - p) / (n : ℝ)) =
      sharpSobolevConst n p ^ p *
        ∫ x : EuclideanSpace ℝ (Fin n),
          ‖(U.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ^ p := by
    have hL : ∫ x : EuclideanSpace ℝ (Fin n),
        |(D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) U :
          EuclideanSpace ℝ (Fin n) → ℝ) x| ^ sobolevConjugate n p = 1 := by
      rw [Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow hp hpn]
      have h1 :
          ‖D1p0.sobolevEmbeddingL (inv_sobolevConjugate_add_inv_finrank n hp hpn) U‖ = 1 :=
        hU_emb
      rw [h1, Real.one_rpow]
    have hR : ∫ x : EuclideanSpace ℝ (Fin n),
        ‖(U.1 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x‖ ^ p =
        (sharpSobolevConst n p)⁻¹ ^ p := by
      rw [D1p0.integral_norm_rpow_eq_norm_rpow hp U, hU_norm]
    rw [hL, Real.one_rpow, hR, Real.inv_rpow hS_pos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hS_pos p).ne']
  obtain ⟨c, lam₀, z₀, -, hlam₀_pos, hU_ae⟩ :=
    exists_talentiBubble_ae_eq_of_sobolev_eq hp hpn hU_ne hU_eq
  have hU_eq_bubble : U = talentiBubbleD1p0 n p c lam₀ z₀ := by
    apply D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp
    apply Lp.ext
    exact ae_restrict_of_ae
      (hU_ae.trans (sobolevEmbeddingL_talentiBubbleD1p0_ae hp hpn hlam₀_pos z₀).symm)
  have habs_c : |c| = 1 := by
    have h1 : ‖D1p0.sobolevEmbeddingL hexp U‖ = 1 := hU_emb
    rwa [hU_eq_bubble, norm_sobolevEmbeddingL_talentiBubbleD1p0 hp hpn hlam₀_pos z₀] at h1
  have hc_sign : c = 1 ∨ c = -1 := (abs_eq zero_le_one).mp habs_c
  refine ⟨φ, fun k ↦ lam₀⁻¹ * r k, fun k ↦ mul_pos (inv_pos.mpr hlam₀_pos) (hr k),
    fun k ↦ (r k)⁻¹ • z₀ + y k, c, hφ, hc_sign, ?_⟩
  exact abstract_tendsto_profile_of_bubble_limit
    (talentiProfileD1p0 n p) U
    (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (fun y₁ y₂ w ↦ D1p0.translate_add y₁ y₂ w)
    (fun z w ↦ d1p0_translate_self_neg z w)
    (fun hr₁ hr₂ w ↦ D1p0.dilate_mul hr₁ hr₂ w)
    (fun hr₁ w ↦ d1p0_dilate_inv_self hr₁ w)
    (fun hr₁ z w ↦ d1p0_dilate_translate hp hpn hr₁ z w)
    hc_sign hlam₀_pos z₀
    (hU_eq_bubble.trans
      ((talentiBubbleD1p0_def n p c lam₀ z₀).trans (dite_eq_left hlam₀_pos)))
    hr hconv

end QualitativeConvergence

/-! ### 3. Part (b): Global Figalli–Zhang quantitative gradient stability from local stability -/

section GlobalStability

/-- **Global Figalli–Zhang quantitative gradient stability in `D^{1,p}_0(ℝⁿ)` from local
stability** (`2 ≤ n`, `2n / (n + 2) < p < n`): given local quantitative stability around
`talentiProfileD1p0 n p`, there exists `C_fz > 0` such that every nonzero `u ∈ D^{1,p}_0(ℝⁿ)`
admits `c ≠ 0`, `0 < lam`, and `y₀ : ℝⁿ` satisfying
`(‖u - talentiBubbleD1p0 n p c lam y₀‖ / ‖u‖) ^ max 2 p ≤
  C_fz * (S_{n,p} * ‖u‖ / ‖sobolevEmbeddingL u‖ - 1)`. -/
theorem exists_talenti_gradient_stability_d1p0_of_local {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hLocal : ∃ δ > 0, ∃ C_loc > 0,
      ∀ v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ‖v - talentiProfileD1p0 n p‖ < δ →
        ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖v - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p ≤
            C_loc * (sharpSobolevConst n p ^ p * ‖v‖ ^ p -
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos
                  (zero_lt_one.trans
                    (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1) hpn)
                v‖ ^ p)) :
    ∃ C_fz > 0,
      ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        u ≠ 0 →
        ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)),
          c ≠ 0 ∧ 0 < lam ∧
          (‖u - talentiBubbleD1p0 n p c lam y₀‖ / ‖u‖) ^ max 2 p ≤
            C_fz * (sharpSobolevConst n p * ‖u‖ /
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos
                  (zero_lt_one.trans
                    (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1) hpn)
                u‖ - 1) := by
  have hp : 1 < p := (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (sobolevConjugate n p)) :=
    ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  obtain ⟨δ, hδ, C_loc, hC_loc, hloc⟩ := hLocal
  obtain ⟨δ_def, hδ_def_pos, hδ_def_le1, hnear⟩ :=
    abstract_exists_deficit_threshold hS_pos hδ
      (talentiProfileD1p0 n p)
      (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
      (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
      (D1p0.sobolevEmbeddingL hexp)
      (fun w ↦ sharp_sobolev_d1p0 hp hpn w)
      (fun hu_norm hu_min ↦
        exists_subseq_translate_dilate_tendsto_talentiProfileD1p0 hp hpn hu_norm hu_min)
  exact abstract_global_stability_of_local hp hS_pos
    (talentiProfileD1p0 n p)
    (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin n))) (ENNReal.ofReal p))
    (fun c lam y₀ ↦ talentiBubbleD1p0 n p c lam y₀)
    (D1p0.sobolevEmbeddingL hexp)
    (D1p0.sobolevEmbeddingL_injective ENNReal.ofReal_ne_top hexp)
    (fun w ↦ sharp_sobolev_d1p0 hp hpn w)
    (fun y w ↦ norm_sobolevEmbeddingL_translate hp hpn y w)
    (fun hr w ↦ norm_sobolevEmbeddingL_dilate hp hpn hr w)
    (fun y₁ y₂ w ↦ D1p0.translate_add y₁ y₂ w)
    (fun y w ↦ d1p0_translate_neg_self y w)
    (fun hr hs w ↦ D1p0.dilate_mul hr hs w)
    (fun hr w ↦ d1p0_dilate_inv_self hr w)
    (fun hr y w ↦ d1p0_dilate_translate hp hpn hr y w)
    (fun c _ hlam y₀ ↦ (talentiBubbleD1p0_def n p c _ y₀).trans (dite_eq_left hlam))
    (fun c ↦ norm_talentiBubbleD1p0 hp hpn one_pos 0)
    hC_loc hδ_def_pos hδ_def_le1 hnear hloc

/-- **Existential `D^{1,p}_0` form of global Figalli–Zhang quantitative gradient stability**
(`2 ≤ n`, `2n / (n + 2) < p < n`): packages `U := talentiBubbleD1p0 n p c lam y₀` together with
its a.e. `L^{p*}` identification `sobolevEmbeddingL hexp U =ᵐ[volume] talentiBubble p c lam y₀`
for any proof `hexp` of the critical Sobolev exponent identity. -/
theorem exists_figalli_zhang_stability_of_local {n : ℕ} {p : ℝ} (hn : 2 ≤ n)
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (hexp : (ENNReal.ofReal (sobolevConjugate n p))⁻¹ +
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹)
    (hLocal : ∃ δ > 0, ∃ C_loc > 0,
      ∀ v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        ‖v - talentiProfileD1p0 n p‖ < δ →
        ∃ (c lam : ℝ), 0 < c ∧ 0 < lam ∧ ∃ y₀ : EuclideanSpace ℝ (Fin n),
          ‖v - talentiBubbleD1p0 n p c lam y₀‖ ^ max 2 p ≤
            C_loc * (sharpSobolevConst n p ^ p * ‖v‖ ^ p -
              ‖D1p0.sobolevEmbeddingL
                (sobolevConjugate_inv_add_finrank_inv_of_pos
                  (zero_lt_one.trans
                    (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1) hpn)
                v‖ ^ p)) :
    ∃ C_fz > 0,
      ∀ u : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p),
        u ≠ 0 →
        ∃ (c lam : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
          (U : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
          c ≠ 0 ∧ 0 < lam ∧
          (∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
            (D1p0.sobolevEmbeddingL hexp U : EuclideanSpace ℝ (Fin n) → ℝ) y =
              talentiBubble p c lam y₀ y) ∧
          (‖u - U‖ / ‖u‖) ^ max 2 p ≤
            C_fz * (sharpSobolevConst n p * ‖u‖ / ‖D1p0.sobolevEmbeddingL hexp u‖ - 1) := by
  have hp : 1 < p := (one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt hn hp_lo hpn).1
  obtain ⟨C_fz, hC_fz_pos, hstab⟩ :=
    exists_talenti_gradient_stability_d1p0_of_local hn hp_lo hpn hLocal
  refine ⟨C_fz, hC_fz_pos, fun u hu_ne ↦ ?_⟩
  obtain ⟨c, lam, y₀, hc_ne, hlam_pos, hbd⟩ := hstab u hu_ne
  exact ⟨c, lam, y₀, talentiBubbleD1p0 n p c lam y₀, hc_ne, hlam_pos,
    sobolevEmbeddingL_talentiBubbleD1p0_ae hp hpn hlam_pos y₀, hbd⟩

end GlobalStability

/-! ### 4. Concrete `[Nontrivial]` non-vacuity witness -/

section NonVacuityWitness

/-- Concrete `[Nontrivial]` non-vacuity witness on `EuclideanSpace ℝ (Fin 3)` (`p = 2`):
`talentiProfileD1p0 3 2` is nonzero and the constant sequence `k ↦ talentiProfileD1p0 3 2`
satisfies all hypotheses of `exists_subseq_translate_dilate_tendsto_talentiProfileD1p0`, yielding
a strictly increasing subsequence, positive scales, translations, and a sign `σ ∈ {-1, 1}`
converging strongly to `talentiProfileD1p0 3 2`. -/
theorem talentiProfileD1p0_qualitative_convergence_witness :
    let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) :=
      ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
    talentiProfileD1p0 3 (2 : ℝ) ≠ 0 ∧
    ∃ (φ : ℕ → ℕ) (lam : ℕ → ℝ) (hlam : ∀ k, 0 < lam k)
      (y₀ : ℕ → EuclideanSpace ℝ (Fin 3)) (σ : ℝ),
      StrictMono φ ∧ (σ = 1 ∨ σ = -1) ∧
      Tendsto (fun k ↦
          σ • D1p0.dilate (volume : Measure (EuclideanSpace ℝ (Fin 3)))
              (ENNReal.ofReal (2 : ℝ)) (lam k) (hlam k)
            (D1p0.translate (volume : Measure (EuclideanSpace ℝ (Fin 3)))
              (ENNReal.ofReal (2 : ℝ)) (y₀ k) (talentiProfileD1p0 3 (2 : ℝ))))
        atTop (𝓝 (talentiProfileD1p0 3 (2 : ℝ))) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 : ℝ)) :=
    ⟨one_le_ofReal_of_one_lt (by norm_num)⟩
  have hp : (1 : ℝ) < 2 := by norm_num
  have hpn : (2 : ℝ) < (3 : ℕ) := by norm_num
  refine ⟨?_, exists_subseq_translate_dilate_tendsto_talentiProfileD1p0 (n := 3) (p := 2) hp hpn
    (u := fun _ ↦ talentiProfileD1p0 3 2)
    (fun _ ↦ norm_sobolevEmbeddingL_talentiProfileD1p0 hp hpn)
    (by simpa only [norm_talentiProfileD1p0 hp hpn] using tendsto_const_nhds)⟩
  exact norm_pos_iff.mp ((norm_talentiProfileD1p0 hp hpn).symm ▸
    inv_pos.mpr (sharpSobolevConst_pos hp hpn))

end NonVacuityWitness

end TauCeti

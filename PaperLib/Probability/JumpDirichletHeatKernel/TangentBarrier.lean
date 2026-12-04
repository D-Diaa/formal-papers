module

public import PaperLib.Probability.JumpDirichletHeatKernel.TangentGraph

/-!
# Tangent-Power Clamped Barriers and Nonlocal Generator Approximation

For a smooth $n$-invariant tangent graph $\psi_\varepsilon$ from `TangentGraph`, defines the signed
height $s(z) = \langle z - Q, n \rangle + \sigma \psi_\varepsilon(z - Q)$ ($\sigma = \pm 1$) and
clamped power $u(z) = \min(\max(s(z), \delta_0), H_{\mathrm{cap}})^q$, establishes its global
Lipschitz / Hölder / local $C^2$ regularity, and compares its nonlocal generator against the
exact tangent half-space fractional Laplacian from `HalfSpaceFractional`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Unified Tangent-Power Clamped Barrier and Generator Approximation -/

section TangentRpowGenerator

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Signed smooth height function
$s(z) = \langle z - Q, n \rangle + \sigma \psi_\varepsilon(z - Q)$ ($\sigma = \pm 1$). -/
noncomputable def tangentHeight (Q n : EuclideanSpace ℝ (Fin d))
    (η Λ₀ ε σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪z - Q, n⟫_ℝ + σ * tangentGraph η Λ₀ n ε (z - Q)

lemma tangentHeight_def (Q n : EuclideanSpace ℝ (Fin d))
    (η Λ₀ ε σ : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    tangentHeight Q n η Λ₀ ε σ z =
      ⟪z - Q, n⟫_ℝ + σ * tangentGraph η Λ₀ n ε (z - Q) := rfl

/-- Clamped power of the smooth signed height:
$u(z) = \min(\max(s(z), \delta_0), H_{\mathrm{cap}})^q$. -/
noncomputable def clampedTangentRpow (Q n : EuclideanSpace ℝ (Fin d))
    (η Λ₀ ε σ δ₀ H q : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (min (max (tangentHeight Q n η Λ₀ ε σ z) δ₀) H) ^ q

lemma clampedTangentRpow_def (Q n : EuclideanSpace ℝ (Fin d))
    (η Λ₀ ε σ δ₀ H q : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q z =
      (min (max (tangentHeight Q n η Λ₀ ε σ z) δ₀) H) ^ q := rfl

/-- Elementary subadditivity $|a^q - b^q| \le |a - b|^q$ for $a, b \ge 0$ and $q \in (0, 1]$. -/
private lemma abs_rpow_sub_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    |a ^ q - b ^ q| ≤ |a - b| ^ q := by
  wlog hle : b ≤ a generalizing a b
  · rw [abs_sub_comm (a ^ q), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hle hq₀.le)),
    abs_of_nonneg (sub_nonneg.mpr hle)]
  have hsub : a = b + (a - b) := by ring
  have hadd : (b + (a - b)) ^ q ≤ b ^ q + (a - b) ^ q := by
    by_cases h0 : b + (a - b) = 0
    · have hb0 : b = 0 := by linarith
      have hab0 : a - b = 0 := by linarith
      rw [h0, hab0, hb0, Real.zero_rpow hq₀.ne']; linarith
    · have hpos : 0 < b + (a - b) := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have ht1 : b / (b + (a - b)) ≤ (b / (b + (a - b))) ^ q := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hb hpos.le)
          (div_le_one_of_le₀ (by linarith) hpos.le) hq₀.le hq₁
      have ht2 : (a - b) / (b + (a - b)) ≤ ((a - b) / (b + (a - b))) ^ q := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
          (div_nonneg (sub_nonneg.mpr hle) hpos.le)
          (div_le_one_of_le₀ (by linarith) hpos.le) hq₀.le hq₁
      have hsum : (1 : ℝ) ≤ (b / (b + (a - b))) ^ q + ((a - b) / (b + (a - b))) ^ q := by
        have h1 : b / (b + (a - b)) + (a - b) / (b + (a - b)) = 1 := by
          rw [← add_div, div_self hpos.ne']
        linarith
      rw [Real.div_rpow hb hpos.le, Real.div_rpow (sub_nonneg.mpr hle) hpos.le, ← add_div] at hsum
      have hpow_pos : 0 < (b + (a - b)) ^ q := Real.rpow_pos_of_pos hpos q
      exact (one_le_div hpow_pos).mp hsum
  rw [← hsub] at hadd
  linarith

/-- Global Lipschitz bound for `tangentHeight` with constant $L_s = 1 + 4 \Lambda_0$. -/
lemma lipschitzWith_tangentHeight {Q n : EuclideanSpace ℝ (Fin d)}
    {η Λ₀ ε σ : ℝ} (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hσ : |σ| ≤ 1) :
    LipschitzWith (1 + 4 * Λ₀).toNNReal (tangentHeight Q n η Λ₀ ε σ) := by
  have hlip_g : LipschitzWith (4 * Λ₀).toNNReal (tangentGraph η Λ₀ n ε) :=
    lipschitzWith_of_nnNorm_fderiv_le (differentiable_tangentGraph hn hε₀) fun u ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by linarith)]
      exact norm_fderiv_tangentGraph_le hn hη₀ hη₁ hΛ₀ hε₀ hε₁ u
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by linarith)]
  dsimp only [tangentHeight]
  have h1 : ⟪x - Q, n⟫_ℝ - ⟪y - Q, n⟫_ℝ = ⟪x - y, n⟫_ℝ := by
    rw [← inner_sub_left]; congr 1; abel
  have h2 : |⟪x - y, n⟫_ℝ| ≤ ‖x - y‖ := by
    simpa [hn] using abs_real_inner_le_norm (x - y) n
  have h3 : |tangentGraph η Λ₀ n ε (x - Q) - tangentGraph η Λ₀ n ε (y - Q)| ≤
      4 * Λ₀ * ‖x - y‖ := by
    have hd := hlip_g.dist_le_mul (x - Q) (y - Q)
    have hsub : (x - Q) - (y - Q) = x - y := by abel
    simpa [Real.dist_eq, dist_eq_norm, hsub,
      Real.coe_toNNReal (4 * Λ₀) (by linarith)] using hd
  have hrew : (⟪x - Q, n⟫_ℝ + σ * tangentGraph η Λ₀ n ε (x - Q)) -
      (⟪y - Q, n⟫_ℝ + σ * tangentGraph η Λ₀ n ε (y - Q)) =
      ⟪x - y, n⟫_ℝ +
        σ * (tangentGraph η Λ₀ n ε (x - Q) - tangentGraph η Λ₀ n ε (y - Q)) := by
    linarith
  rw [hrew, dist_eq_norm]
  calc |⟪x - y, n⟫_ℝ +
        σ * (tangentGraph η Λ₀ n ε (x - Q) - tangentGraph η Λ₀ n ε (y - Q))|
      ≤ |⟪x - y, n⟫_ℝ| + |σ| * |tangentGraph η Λ₀ n ε (x - Q) -
          tangentGraph η Λ₀ n ε (y - Q)| :=
        (abs_add_le ⟪x - y, n⟫_ℝ
          (σ * (tangentGraph η Λ₀ n ε (x - Q) - tangentGraph η Λ₀ n ε (y - Q)))).trans_eq
          (by rw [abs_mul])
    _ ≤ ‖x - y‖ + 1 * (4 * Λ₀ * ‖x - y‖) := by gcongr
    _ = (1 + 4 * Λ₀) * ‖x - y‖ := by ring

/-- Global Lipschitz bound and uniform value bound for `clampedTangentRpow`. -/
lemma clampedTangentRpow_bounds {Q n : EuclideanSpace ℝ (Fin d)}
    {η Λ₀ ε σ δ₀ H q : ℝ} (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hσ : |σ| ≤ 1)
    (hδ₀ : 0 < δ₀) (hδH : δ₀ ≤ H) (hq₀ : 0 < q) (hq₁ : q ≤ 1) :
    (∀ z, 0 ≤ clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q z ∧
        clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q z ≤ H ^ q) ∧
      LipschitzWith (q * δ₀ ^ (q - 1) * (1 + 4 * Λ₀)).toNNReal
        (clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q) ∧
      (∀ x y, |clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q x -
          clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q y| ≤
        (1 + 4 * Λ₀) ^ q * ‖x - y‖ ^ q) := by
  have hs_lip := lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ
  have hclamp_lip : ∀ a b : ℝ,
      |min (max a δ₀) H - min (max b δ₀) H| ≤ |a - b| := fun a b ↦ by
    have h1 : |min (max a δ₀) H - min (max b δ₀) H| ≤ |max a δ₀ - max b δ₀| :=
      abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp)
    have h2 : |max a δ₀ - max b δ₀| ≤ |a - b| :=
      abs_max_sub_max_le_max _ _ _ _ |>.trans (by simp)
    exact h1.trans h2
  have hval : ∀ z, 0 ≤ clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q z ∧
      clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q z ≤ H ^ q := fun z ↦ by
    dsimp only [clampedTangentRpow]
    have hge : δ₀ ≤ min (max (tangentHeight Q n η Λ₀ ε σ z) δ₀) H :=
      le_min (le_max_right _ _) hδH
    exact ⟨Real.rpow_nonneg (hδ₀.le.trans hge) q,
      Real.rpow_le_rpow (hδ₀.le.trans hge) (min_le_right _ _) hq₀.le⟩
  have hlip : LipschitzWith (q * δ₀ ^ (q - 1) * (1 + 4 * Λ₀)).toNNReal
      (clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    set a := min (max (tangentHeight Q n η Λ₀ ε σ x) δ₀) H
    set b := min (max (tangentHeight Q n η Λ₀ ε σ y) δ₀) H
    have ha : δ₀ ≤ a := le_min (le_max_right _ _) hδH
    have hb : δ₀ ≤ b := le_min (le_max_right _ _) hδH
    have hab : |a ^ q - b ^ q| ≤ q * δ₀ ^ (q - 1) * |a - b| := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Ici δ₀) (f := fun r : ℝ ↦ r ^ q) (f' := fun r : ℝ ↦ q * r ^ (q - 1))
        (fun r hr ↦ by
          have hrp : 0 < r := hδ₀.trans_le hr
          simpa using (hasDerivAt_id r).rpow_const (p := q) (Or.inl hrp.ne') |>.hasDerivWithinAt)
        (fun r hr ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq₀,
            abs_of_nonneg (Real.rpow_nonneg (hδ₀.le.trans hr) _)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hδ₀ hr (by linarith)) hq₀.le)
        (convex_Ici δ₀) hb ha
      simpa [Real.norm_eq_abs] using hmvt
    have hs_xy : |tangentHeight Q n η Λ₀ ε σ x - tangentHeight Q n η Λ₀ ε σ y| ≤
        (1 + 4 * Λ₀) * dist x y := by
      simpa [Real.dist_eq, Real.coe_toNNReal (1 + 4 * Λ₀) (by linarith)] using
        hs_lip.dist_le_mul x y
    calc |a ^ q - b ^ q|
        ≤ q * δ₀ ^ (q - 1) * |a - b| := hab
      _ ≤ q * δ₀ ^ (q - 1) * ((1 + 4 * Λ₀) * dist x y) := by
          gcongr; exact (hclamp_lip _ _).trans hs_xy
      _ = q * δ₀ ^ (q - 1) * (1 + 4 * Λ₀) * dist x y := by ring
  have hhol : ∀ x y, |clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q x -
      clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q y| ≤
      (1 + 4 * Λ₀) ^ q * ‖x - y‖ ^ q := fun x y ↦ by
    dsimp only [clampedTangentRpow]
    set a := min (max (tangentHeight Q n η Λ₀ ε σ x) δ₀) H
    set b := min (max (tangentHeight Q n η Λ₀ ε σ y) δ₀) H
    have ha : 0 ≤ a := hδ₀.le.trans (le_min (le_max_right _ _) hδH)
    have hb : 0 ≤ b := hδ₀.le.trans (le_min (le_max_right _ _) hδH)
    have hs_xy : |tangentHeight Q n η Λ₀ ε σ x - tangentHeight Q n η Λ₀ ε σ y| ≤
        (1 + 4 * Λ₀) * ‖x - y‖ := by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal (1 + 4 * Λ₀) (by linarith)] using
        hs_lip.dist_le_mul x y
    calc |a ^ q - b ^ q|
        ≤ |a - b| ^ q := abs_rpow_sub_rpow_le ha hb hq₀ hq₁
      _ ≤ ((1 + 4 * Λ₀) * ‖x - y‖) ^ q :=
          Real.rpow_le_rpow (abs_nonneg _) ((hclamp_lip _ _).trans hs_xy) hq₀.le
      _ = (1 + 4 * Λ₀) ^ q * ‖x - y‖ ^ q :=
          Real.mul_rpow (by linarith) (norm_nonneg _)
  exact ⟨hval, hlip, hhol⟩

/-- Local $C^2$ second-difference bound for `clampedTangentRpow` on any set $S$ where
$\delta_0 + r_0 \le s(z) \le H - r_0$ uniformly. -/
lemma clampedTangentRpow_local_c2 {Q n : EuclideanSpace ℝ (Fin d)}
    {η Λ₀ ε σ δ₀ H q r_m : ℝ} (hn : ‖n‖ = 1) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hΛ₀ : 0 ≤ Λ₀) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hσ : |σ| ≤ 1)
    (hδ₀ : 0 < δ₀) (hrm : 0 < r_m) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x ∈ S, δ₀ + r_m ≤ tangentHeight Q n η Λ₀ ε σ x ∧
      tangentHeight Q n η Λ₀ ε σ x ≤ H - r_m) :
    ∃ M₂ ≥ (0 : ℝ), ∃ δ_c2 > (0 : ℝ),
      ∀ x ∈ S, ∀ h : EuclideanSpace ℝ (Fin d), ‖h‖ < δ_c2 →
        |clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x + h) +
          clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x - h) -
          2 * clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q x| ≤ M₂ * ‖h‖ ^ 2 := by
  set L_s : ℝ := 1 + 4 * Λ₀
  have hLs : 0 < L_s := by dsimp only [L_s]; linarith
  set δ_c2 : ℝ := r_m / (2 * L_s)
  have hδ_pos : 0 < δ_c2 := by positivity
  set M_s : ℝ := 24 * Λ₀ * ε ^ (η - 1)
  have hMs_nn : 0 ≤ M_s := by positivity
  set M₂ : ℝ := q * δ₀ ^ (q - 1) * M_s + q * (1 - q) * δ₀ ^ (q - 2) * L_s ^ 2
  have hM₂_nn : 0 ≤ M₂ := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  refine ⟨M₂, hM₂_nn, δ_c2, hδ_pos, fun x hxS h hh ↦ ?_⟩
  have hs_lip := lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη₁ hΛ₀ hε₀ hε₁ hσ
  have hstep : ∀ y, |tangentHeight Q n η Λ₀ ε σ y - tangentHeight Q n η Λ₀ ε σ x| ≤
      L_s * ‖y - x‖ := fun y ↦ by
    simpa [Real.dist_eq, dist_eq_norm, L_s,
      Real.coe_toNNReal (1 + 4 * Λ₀) (by linarith)] using hs_lip.dist_le_mul y x
  have hdiff_p :
      |tangentHeight Q n η Λ₀ ε σ (x + h) - tangentHeight Q n η Λ₀ ε σ x| ≤
        r_m / 2 := by
    have h1 := hstep (x + h)
    rw [add_sub_cancel_left] at h1
    calc |tangentHeight Q n η Λ₀ ε σ (x + h) - tangentHeight Q n η Λ₀ ε σ x|
        ≤ L_s * ‖h‖ := h1
      _ ≤ L_s * δ_c2 := mul_le_mul_of_nonneg_left hh.le hLs.le
      _ = r_m / 2 := by dsimp only [δ_c2]; field_simp [hLs.ne']
  have hdiff_m :
      |tangentHeight Q n η Λ₀ ε σ (x - h) - tangentHeight Q n η Λ₀ ε σ x| ≤
        r_m / 2 := by
    have h1 := hstep (x - h)
    rw [sub_sub_cancel_left, norm_neg] at h1
    calc |tangentHeight Q n η Λ₀ ε σ (x - h) - tangentHeight Q n η Λ₀ ε σ x|
        ≤ L_s * ‖h‖ := h1
      _ ≤ L_s * δ_c2 := mul_le_mul_of_nonneg_left hh.le hLs.le
      _ = r_m / 2 := by dsimp only [δ_c2]; field_simp [hLs.ne']
  set sx := tangentHeight Q n η Λ₀ ε σ x
  set sp := tangentHeight Q n η Λ₀ ε σ (x + h)
  set sm := tangentHeight Q n η Λ₀ ε σ (x - h)
  have hsx_lo : δ₀ ≤ sx := by linarith [(hS x hxS).1]
  have hsx_hi : sx ≤ H := by linarith [(hS x hxS).2]
  have hsp_lo : δ₀ ≤ sp := by linarith [(hS x hxS).1, (abs_le.mp hdiff_p).1]
  have hsp_hi : sp ≤ H := by linarith [(hS x hxS).2, (abs_le.mp hdiff_p).2]
  have hsm_lo : δ₀ ≤ sm := by linarith [(hS x hxS).1, (abs_le.mp hdiff_m).1]
  have hsm_hi : sm ≤ H := by linarith [(hS x hxS).2, (abs_le.mp hdiff_m).2]
  have hu_x : clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q x = sx ^ q := by
    dsimp only [clampedTangentRpow]; rw [max_eq_left hsx_lo, min_eq_left hsx_hi]
  have hu_p : clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x + h) = sp ^ q := by
    dsimp only [clampedTangentRpow]; rw [max_eq_left hsp_lo, min_eq_left hsp_hi]
  have hu_m : clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q (x - h) = sm ^ q := by
    dsimp only [clampedTangentRpow]; rw [max_eq_left hsm_lo, min_eq_left hsm_hi]
  rw [hu_x, hu_p, hu_m]
  -- Second-order Taylor for `r ↦ r^q` on `[δ₀, ∞)`.
  have hquad : ∀ r ≥ δ₀,
      |r ^ q - sx ^ q - q * sx ^ (q - 1) * (r - sx)| ≤
        (1 / 2 : ℝ) * q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2 := fun r hr ↦ by
    let F : ℝ → ℝ :=
      fun t ↦ (sx + t * (r - sx)) ^ q - sx ^ q - t * (q * sx ^ (q - 1) * (r - sx))
    let F' : ℝ → ℝ := fun t ↦ q * ((sx + t * (r - sx)) ^ (q - 1) - sx ^ (q - 1)) * (r - sx)
    have hpos_seg : ∀ t ∈ Icc (0 : ℝ) 1, δ₀ ≤ sx + t * (r - sx) := fun t ht ↦ by
      have : sx + t * (r - sx) = (1 - t) * sx + t * r := by ring
      nlinarith [ht.1, ht.2, hsx_lo, hr]
    have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (F' t) (Icc 0 1) t := fun t ht ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ sx + s * (r - sx)) (r - sx) t := by
        simpa using ((hasDerivAt_id t).mul_const (r - sx)).const_add sx
      have h1 : HasDerivAt (fun s : ℝ ↦ (sx + s * (r - sx)) ^ q)
          (q * (sx + t * (r - sx)) ^ (q - 1) * (r - sx)) t :=
        (hlin.rpow_const (p := q) (Or.inl (hδ₀.trans_le (hpos_seg t ht)).ne')).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * (q * sx ^ (q - 1) * (r - sx)))
          (q * sx ^ (q - 1) * (r - sx)) t := by
        simpa using (hasDerivAt_id t).mul_const (q * sx ^ (q - 1) * (r - sx))
      convert ((h1.sub_const (sx ^ q)).sub h2).hasDerivWithinAt using 1
      dsimp only [F']; ring
    have hFb : ∀ t ∈ Icc (0 : ℝ) 1,
        |F' t| ≤ q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2 * t := fun t ht ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := Ici δ₀) (f := fun z : ℝ ↦ z ^ (q - 1))
        (f' := fun z : ℝ ↦ (q - 1) * z ^ (q - 2))
        (fun z hz ↦ by
          have hzp : 0 < z := hδ₀.trans_le hz
          have h := (hasDerivAt_id z).rpow_const (p := q - 1) (Or.inl hzp.ne')
          simpa [show q - 1 - 1 = q - 2 by ring] using h.hasDerivWithinAt)
        (fun z hz ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (by linarith),
            abs_of_nonneg (Real.rpow_nonneg (hδ₀.le.trans hz) _)]
          have : -(q - 1) = 1 - q := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hδ₀ hz (by linarith)) (by linarith))
        (convex_Ici δ₀) hsx_lo (hpos_seg t ht)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_mul,
        abs_of_nonneg ht.1] at hmvt
      dsimp only [F']
      rw [abs_mul, abs_mul, abs_of_pos hq₀]
      calc q * |(sx + t * (r - sx)) ^ (q - 1) - sx ^ (q - 1)| * |r - sx|
          ≤ q * ((1 - q) * δ₀ ^ (q - 2) * (t * |r - sx|)) * |r - sx| := by gcongr
        _ = q * (1 - q) * δ₀ ^ (q - 2) * (|r - sx| ^ 2) * t := by ring
        _ = q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2 * t := by rw [sq_abs]
    set K : ℝ := (1 / 2 : ℝ) * q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2
    have hm1 : MonotoneOn (fun s : ℝ ↦ K * s ^ 2 - F s) (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * K * t - F' t)
        (convex_Icc 0 1)
        (fun t ht ↦ ((continuous_const.mul (continuous_pow 2)).continuousWithinAt).sub
          (hFd t ht).continuousWithinAt)
        (fun t ht ↦
          (((hasDerivAt_pow 2 t).const_mul K).congr_deriv (by ring) |>.hasDerivWithinAt.sub
            (hFd t (interior_subset ht))).mono interior_subset)
        (fun t ht ↦ by
          have h := hFb t (interior_subset ht)
          have hrew : 2 * K * t = q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2 * t := by
            dsimp only [K]; ring
          rw [hrew]; linarith [(abs_le.mp h).2])
    have hm2 : MonotoneOn (fun s : ℝ ↦ K * s ^ 2 + F s) (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ 2 * K * t + F' t)
        (convex_Icc 0 1)
        (fun t ht ↦ ((continuous_const.mul (continuous_pow 2)).continuousWithinAt).add
          (hFd t ht).continuousWithinAt)
        (fun t ht ↦
          (((hasDerivAt_pow 2 t).const_mul K).congr_deriv (by ring) |>.hasDerivWithinAt.add
            (hFd t (interior_subset ht))).mono interior_subset)
        (fun t ht ↦ by
          have h := hFb t (interior_subset ht)
          have hrew : 2 * K * t = q * (1 - q) * δ₀ ^ (q - 2) * (r - sx) ^ 2 * t := by
            dsimp only [K]; ring
          rw [hrew]; linarith [(abs_le.mp h).1])
    have hF0 : F 0 = 0 := by dsimp only [F]; simp
    have hF1 : F 1 = r ^ q - sx ^ q - q * sx ^ (q - 1) * (r - sx) := by
      dsimp only [F]; simp
    have h1 := hm1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have h2 := hm2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simp only [hF0, hF1, zero_pow two_ne_zero, mul_zero, sub_zero, add_zero, one_pow, mul_one]
      at h1 h2
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hsd_s : |sp + sm - 2 * sx| ≤ M_s * ‖h‖ ^ 2 := by
    have hrew : sp + sm - 2 * sx =
        σ * (tangentGraph η Λ₀ n ε ((x - Q) + h) + tangentGraph η Λ₀ n ε ((x - Q) - h) -
          2 * tangentGraph η Λ₀ n ε (x - Q)) := by
      dsimp only [sp, sm, sx, tangentHeight]
      have ha1 : x + h - Q = (x - Q) + h := by abel
      have ha2 : x - h - Q = (x - Q) - h := by abel
      rw [ha1, ha2]; simp only [inner_add_left, inner_sub_left]; ring
    rw [hrew, abs_mul]
    calc |σ| * |tangentGraph η Λ₀ n ε ((x - Q) + h) +
            tangentGraph η Λ₀ n ε ((x - Q) - h) -
            2 * tangentGraph η Λ₀ n ε (x - Q)|
        ≤ 1 * (M_s * ‖h‖ ^ 2) := by
          gcongr; exact tangentGraph_second_diff_le hn hη₀ hη₁ hΛ₀ hε₀ hε₁ (x - Q) h
      _ = M_s * ‖h‖ ^ 2 := one_mul _
  have hqp := hquad sp hsp_lo
  have hqm := hquad sm hsm_lo
  have hsp_sq : (sp - sx) ^ 2 ≤ (L_s * ‖h‖) ^ 2 := by
    have h1 := hstep (x + h); rw [add_sub_cancel_left] at h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsm_sq : (sm - sx) ^ 2 ≤ (L_s * ‖h‖) ^ 2 := by
    have h1 := hstep (x - h); rw [sub_sub_cancel_left, norm_neg] at h1
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hlin_bd :
      |q * sx ^ (q - 1) * (sp + sm - 2 * sx)| ≤ q * δ₀ ^ (q - 1) * M_s * ‖h‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hq₀,
      abs_of_nonneg (Real.rpow_nonneg (hδ₀.le.trans hsx_lo) _)]
    have hpow : sx ^ (q - 1) ≤ δ₀ ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hδ₀ hsx_lo (by linarith)
    calc q * sx ^ (q - 1) * |sp + sm - 2 * sx|
        ≤ q * δ₀ ^ (q - 1) * (M_s * ‖h‖ ^ 2) := by gcongr
      _ = q * δ₀ ^ (q - 1) * M_s * ‖h‖ ^ 2 := by ring
  have hdecomp : sp ^ q + sm ^ q - 2 * sx ^ q =
      (sp ^ q - sx ^ q - q * sx ^ (q - 1) * (sp - sx)) +
      (sm ^ q - sx ^ q - q * sx ^ (q - 1) * (sm - sx)) +
      q * sx ^ (q - 1) * (sp + sm - 2 * sx) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    ((sp ^ q - sx ^ q - q * sx ^ (q - 1) * (sp - sx)) +
      (sm ^ q - sx ^ q - q * sx ^ (q - 1) * (sm - sx)))
    (q * sx ^ (q - 1) * (sp + sm - 2 * sx))
  have htri2 := abs_add_le
    (sp ^ q - sx ^ q - q * sx ^ (q - 1) * (sp - sx))
    (sm ^ q - sx ^ q - q * sx ^ (q - 1) * (sm - sx))
  have hc_nn : 0 ≤ (1 / 2 : ℝ) * q * (1 - q) * δ₀ ^ (q - 2) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  have hqsum : (1 / 2 : ℝ) * q * (1 - q) * δ₀ ^ (q - 2) * (sp - sx) ^ 2 +
      (1 / 2 : ℝ) * q * (1 - q) * δ₀ ^ (q - 2) * (sm - sx) ^ 2 ≤
      q * (1 - q) * δ₀ ^ (q - 2) * L_s ^ 2 * ‖h‖ ^ 2 := by
    nlinarith [hsp_sq, hsm_sq]
  dsimp only [M₂]; linarith

private lemma inner_tangentGraphGrad_eq_zero {η Λ₀ ε : ℝ} {n : EuclideanSpace ℝ (Fin d)}
    (hn : ‖n‖ = 1) (hε : 0 < ε) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪tangentGraphGrad η Λ₀ n ε v, n⟫_ℝ = 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ v + t • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add v
  have hf : HasFDerivAt (tangentGraph η Λ₀ n ε)
      (innerSL ℝ (tangentGraphGrad η Λ₀ n ε v)) (v + (0 : ℝ) • n) := by
    simpa using hasFDerivAt_tangentGraph (η := η) (Λ₀ := Λ₀) hn hε v
  have hcomp : HasDerivAt (fun t : ℝ ↦ tangentGraph η Λ₀ n ε (v + t • n))
      ⟪tangentGraphGrad η Λ₀ n ε v, n⟫_ℝ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using hf.comp_hasDerivAt (0 : ℝ) hline
  have hconst : HasDerivAt (fun t : ℝ ↦ tangentGraph η Λ₀ n ε (v + t • n)) 0 0 := by
    have heq : (fun t : ℝ ↦ tangentGraph η Λ₀ n ε (v + t • n)) =
        fun _ ↦ tangentGraph η Λ₀ n ε v := funext fun t ↦ tangentGraph_add_smul hn v t
    rw [heq]; exact hasDerivAt_const (0 : ℝ) _
  exact hcomp.unique hconst

private lemma clampedTangentRpow_drift_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {L₃ L₄ ρ C_ball_ρ C_tail0 q L_s : ℝ}
    (hL₃ : 0 < L₃) (hL₄ : 0 < L₄)
    (hq₀ : 0 < q) (hρ : 0 < ρ) (hLs_pos : 0 < L_s)
    (hκ_bd : ∀ x y, L₃⁻¹ ≤ κ x y ∧ κ x y ≤ L₃)
    (hκ_hol : ∀ x y, ‖x - y‖ < 1 → |κ x y - κ x x| ≤ L₄ * ‖x - y‖ ^ ρ)
    (hball_ρ : ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ (q + ρ) * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖z‖ ^ (q + ρ) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C_ball_ρ * R ^ (q + ρ - α))
    (htail0 : ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R)ᶜ volume ∧
      ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        stableLikeRadialProfile β d α ψ ‖z‖ ≤ C_tail0 * R ^ (-α))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu_bdd1 : ∀ y, |u y| ≤ 1)
    (hu_hol : ∀ z y, |u z - u y| ≤ L_s ^ q * ‖z - y‖ ^ q)
    (hi₁ : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      (u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖) volume) :
    |∫ h : EuclideanSpace ℝ (Fin d),
        (u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖| ≤
      L_s ^ q * L₄ * C_ball_ρ + 4 * L₃ * C_tail0 := by
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖
  have h1 : |∫ h : EuclideanSpace ℝ (Fin d),
      (u (x + h) - u x) * (κ x (x + h) - κ x x) *
        stableLikeRadialProfile β d α ψ ‖h‖| ≤
      ∫ h : EuclideanSpace ℝ (Fin d),
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        (u (x + h) - u x) * (κ x (x + h) - κ x x) * stableLikeRadialProfile β d α ψ ‖h‖)
  have hsplit : ∫ h : EuclideanSpace ℝ (Fin d),
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖| =
      (∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖|) +
      (∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖|) := by
    rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
      hi₁.abs.integrableOn hi₁.abs.integrableOn, union_compl_self, setIntegral_univ]
  have hball_part : ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖| ≤ L_s ^ q * L₄ * C_ball_ρ := by
    obtain ⟨hb_int, hb_le⟩ := hball_ρ zero_lt_one
    have hmono := setIntegral_mono_on hi₁.abs.integrableOn (hb_int.const_mul (L_s ^ q * L₄))
      Metric.isOpen_ball.measurableSet fun h hh ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
        have hu_d : |u (x + h) - u x| ≤ L_s ^ q * ‖h‖ ^ q := by
          simpa [add_sub_cancel_left] using hu_hol (x + h) x
        have hκ_d : |κ x (x + h) - κ x x| ≤ L₄ * ‖h‖ ^ ρ := by
          have hh1 : ‖x - (x + h)‖ < 1 := by
            rw [sub_add_cancel_left, norm_neg]
            simpa [Metric.mem_ball, dist_zero_right] using hh
          simpa [sub_add_cancel_left, norm_neg] using hκ_hol x (x + h) hh1
        have hpow : ‖h‖ ^ q * ‖h‖ ^ ρ = ‖h‖ ^ (q + ρ) := by
          by_cases hh0 : ‖h‖ = 0
          · rw [hh0, Real.zero_rpow hq₀.ne', zero_mul, Real.zero_rpow (by linarith : q + ρ ≠ 0)]
          · exact (Real.rpow_add (lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)) q ρ).symm
        have hjh := hj_nn h
        calc |u (x + h) - u x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ (L_s ^ q * ‖h‖ ^ q) * (L₄ * ‖h‖ ^ ρ) *
                stableLikeRadialProfile β d α ψ ‖h‖ := by gcongr
          _ = (L_s ^ q * L₄) * (‖h‖ ^ (q + ρ) *
                stableLikeRadialProfile β d α ψ ‖h‖) := by rw [← hpow]; ring
    rw [integral_const_mul] at hmono
    calc _ ≤ L_s ^ q * L₄ * (C_ball_ρ * (1 : ℝ) ^ (q + ρ - α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hb_le (by positivity))
      _ = L_s ^ q * L₄ * C_ball_ρ := by rw [Real.one_rpow, mul_one]
  have htail_part : ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
        |(u (x + h) - u x) * (κ x (x + h) - κ x x) *
          stableLikeRadialProfile β d α ψ ‖h‖| ≤ 4 * L₃ * C_tail0 := by
    obtain ⟨ht_int, ht_le⟩ := htail0 zero_lt_one
    have hmono := setIntegral_mono_on hi₁.abs.integrableOn (ht_int.const_mul (4 * L₃))
      Metric.isOpen_ball.measurableSet.compl fun h _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (hj_nn h)]
        have hu_d : |u (x + h) - u x| ≤ 2 := by
          have := abs_sub (u (x + h)) (u x); linarith [hu_bdd1 (x + h), hu_bdd1 x]
        have hκ_d : |κ x (x + h) - κ x x| ≤ 2 * L₃ := by
          have h1 : 0 ≤ κ x (x + h) := (inv_nonneg.mpr hL₃.le).trans (hκ_bd x (x + h)).1
          have h2 := (hκ_bd x (x + h)).2
          have h3 : 0 ≤ κ x x := (inv_nonneg.mpr hL₃.le).trans (hκ_bd x x).1
          have h4 := (hκ_bd x x).2
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        have hjh := hj_nn h
        calc |u (x + h) - u x| * |κ x (x + h) - κ x x| *
                stableLikeRadialProfile β d α ψ ‖h‖
            ≤ 2 * (2 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ := by gcongr
          _ = (4 * L₃) * stableLikeRadialProfile β d α ψ ‖h‖ := by ring
    rw [integral_const_mul] at hmono
    calc _ ≤ 4 * L₃ * (C_tail0 * (1 : ℝ) ^ (-α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))
      _ = 4 * L₃ * C_tail0 := by rw [Real.one_rpow, mul_one]
  linarith

private lemma clampedTangentRpow_curv_ball_bound
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η Λ₀ q θ C_ball_η C_tail_θ : ℝ} (hη₀ : 0 < η) (hη_hi : η ≤ 1) (hΛ₀ : 0 < Λ₀)
    (hq₀ : 0 < q) (hq_lt_1 : q < 1) (hθ_pos : 0 < θ) (hθ_le : θ ≤ q * (1 + η))
    (hball_η : ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖z‖ ^ (1 + η) * stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R) volume ∧
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R,
        ‖z‖ ^ (1 + η) * stableLikeRadialProfile β d α ψ ‖z‖ ≤ C_ball_η * R ^ (1 + η - α))
    (htail_θ : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (θ - (d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
        ‖h‖ ^ (θ - (d : ℝ) - α) ≤ C_tail_θ * r ^ (θ - α))
    {Q n x : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    {ε σ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hσ : |σ| ≤ 1)
    (hs_pos : 0 < tangentHeight Q n η Λ₀ ε σ x)
    (hs_le_half : tangentHeight Q n η Λ₀ ε σ x ≤ 1 / 2) :
    let s := tangentHeight Q n η Λ₀ ε σ
    let gvec := n + σ • tangentGraphGrad η Λ₀ n ε (x - Q)
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s x + ⟪gvec, h⟫_ℝ) 0) ^ q
    let s_pos_part : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s (x + h)) 0) ^ q
    let c₀ : ℝ := (4 * (1 + 4 * Λ₀))⁻¹
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α)) (Metric.ball 0 1) volume ∧
      ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) ≤
        (q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * C_ball_η * c₀ ^ (1 + η - α)) *
            (s x) ^ (q + η - α) +
          ((24 * Λ₀) ^ q * C_tail_θ * c₀ ^ (θ - α)) * (s x) ^ (θ - α) := by
  intro s gvec v s_pos_part c₀
  have hψ := hadm.hasTemperingProfile
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hψ ‖h‖
  set L_s : ℝ := 1 + 4 * Λ₀
  have hLs : 1 ≤ L_s := by dsimp only [L_s]; linarith
  have hLs_pos : 0 < L_s := zero_lt_one.trans_le hLs
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hc₀_le1 : c₀ ≤ 1 := by
    dsimp only [c₀]; rw [inv_le_one₀ (by linarith)]; linarith
  have hL_le : ‖gvec‖ ≤ L_s := by
    dsimp only [gvec, L_s]
    calc ‖n + σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖
        ≤ ‖n‖ + ‖σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖ := norm_add_le _ _
      _ = 1 + |σ| * ‖tangentGraphGrad η Λ₀ n ε (x - Q)‖ := by
          rw [hn, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + 1 * (4 * Λ₀) := by
          gcongr
          exact (norm_tangentGraphGrad_bounds hη₀ hη_hi hΛ₀.le hε₀ hε₁ (x - Q)).1
      _ = 1 + 4 * Λ₀ := by ring
  have htaylor : ∀ h : EuclideanSpace ℝ (Fin d),
      |s (x + h) - (s x + ⟪gvec, h⟫_ℝ)| ≤ 24 * Λ₀ * ‖h‖ ^ (1 + η) := fun h ↦ by
    have hrew : s (x + h) - (s x + ⟪gvec, h⟫_ℝ) =
        σ * (tangentGraph η Λ₀ n ε ((x - Q) + h) - tangentGraph η Λ₀ n ε (x - Q) -
          ⟪tangentGraphGrad η Λ₀ n ε (x - Q), h⟫_ℝ) := by
      dsimp only [s, tangentHeight, gvec]
      have ha : x + h - Q = (x - Q) + h := by abel
      rw [ha, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_comm n h]
      ring
    rw [hrew, abs_mul]
    calc |σ| * |tangentGraph η Λ₀ n ε ((x - Q) + h) - tangentGraph η Λ₀ n ε (x - Q) -
            ⟪tangentGraphGrad η Λ₀ n ε (x - Q), h⟫_ℝ|
        ≤ 1 * (24 * Λ₀ * ‖h‖ ^ (1 + η)) := by
          gcongr; exact tangentGraph_taylor_le hn hη₀ hη_hi hΛ₀.le hε₀ hε₁ (x - Q) h
      _ = 24 * Λ₀ * ‖h‖ ^ (1 + η) := one_mul _
  set δ₁ : ℝ := c₀ * s x
  have hδ₁_pos : 0 < δ₁ := mul_pos hc₀_pos hs_pos
  have hδ₁_le1 : δ₁ ≤ 1 := by
    have : c₀ * s x ≤ 1 * (1 / 2) := mul_le_mul hc₀_le1 hs_le_half hs_pos.le zero_le_one
    linarith
  have hs_pos_meas : Measurable s_pos_part :=
    ((((lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη_hi hΛ₀.le hε₀ hε₁ hσ).continuous).comp
      (continuous_const.add continuous_id)).max continuous_const).measurable.pow_const q
  have hv_meas : Measurable v :=
    ((continuous_const.add (continuous_const.inner continuous_id)).max
      continuous_const).measurable.pow_const q
  have hmeas_d : Measurable (fun h : EuclideanSpace ℝ (Fin d) ↦
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α)) :=
    (continuous_abs.measurable.comp (hs_pos_meas.sub hv_meas)).mul
      (continuous_norm.measurable.pow_const _)
  have hdiff_reg1 : ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₁,
      |s_pos_part h - v h| ≤
        q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * (s x) ^ (q - 1) *
          ‖h‖ ^ (1 + η) := fun h hh ↦ by
    have hh_lt : ‖h‖ < δ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hLs_h : L_s * ‖h‖ ≤ s x / 4 := by
      have h1 : L_s * δ₁ = s x / 4 := by dsimp only [δ₁, c₀, L_s]; field_simp [hLs_pos.ne']
      nlinarith
    have hs_ge : s x / 2 ≤ s (x + h) := by
      have h1 := (lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη_hi hΛ₀.le hε₀ hε₁
        hσ).dist_le_mul (x + h) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
        Real.coe_toNNReal (1 + 4 * Λ₀) (by linarith)] at h1
      linarith [(abs_le.mp h1).1]
    have hlin_ge : s x / 2 ≤ s x + ⟪gvec, h⟫_ℝ := by
      have h1 : |⟪gvec, h⟫_ℝ| ≤ ‖gvec‖ * ‖h‖ := abs_real_inner_le_norm gvec h
      have h2 : ‖gvec‖ * ‖h‖ ≤ L_s * ‖h‖ := mul_le_mul_of_nonneg_right hL_le (norm_nonneg h)
      linarith [(abs_le.mp h1).1]
    dsimp only [s_pos_part, v]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Ici (s x / 2)) (f := fun r : ℝ ↦ r ^ q) (f' := fun r : ℝ ↦ q * r ^ (q - 1))
      (fun r hr ↦ by
        have hrp : 0 < r := (half_pos hs_pos).trans_le hr
        simpa using (hasDerivAt_id r).rpow_const (p := q) (Or.inl hrp.ne') |>.hasDerivWithinAt)
      (fun r hr ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq₀,
          abs_of_nonneg (Real.rpow_nonneg ((half_pos hs_pos).le.trans hr) _)]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos hs_pos) hr (by linarith)) hq₀.le)
      (convex_Ici (s x / 2)) hlin_ge hs_ge
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hpow : (s x / 2) ^ (q - 1) = (1 / 2 : ℝ) ^ (q - 1) * (s x) ^ (q - 1) := by
      rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by norm_num) hs_pos.le]
    calc |(s (x + h)) ^ q - (s x + ⟪gvec, h⟫_ℝ) ^ q|
        ≤ q * (s x / 2) ^ (q - 1) * |s (x + h) - (s x + ⟪gvec, h⟫_ℝ)| := hmvt
      _ ≤ q * ((1 / 2 : ℝ) ^ (q - 1) * (s x) ^ (q - 1)) *
            (24 * Λ₀ * ‖h‖ ^ (1 + η)) := by
          rw [hpow]; gcongr; exact htaylor h
      _ = q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * (s x) ^ (q - 1) *
            ‖h‖ ^ (1 + η) := by ring
  have hdiff_reg2 : ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      |s_pos_part h - v h| ≤ (24 * Λ₀) ^ q * ‖h‖ ^ θ := fun h hh ↦ by
    have hh1 : ‖h‖ ≤ 1 :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < 1).le
    dsimp only [s_pos_part, v]
    have h1 := abs_rpow_sub_rpow_le (le_max_right (s (x + h)) 0)
      (le_max_right (s x + ⟪gvec, h⟫_ℝ) 0) hq₀ hq_lt_1.le
    have h2 : |max (s (x + h)) 0 - max (s x + ⟪gvec, h⟫_ℝ) 0| ≤
        |s (x + h) - (s x + ⟪gvec, h⟫_ℝ)| :=
      (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
    have h3 : |s_pos_part h - v h| ≤ (24 * Λ₀) ^ q * ‖h‖ ^ (q * (1 + η)) := by
      calc |max (s (x + h)) 0 ^ q - max (s x + ⟪gvec, h⟫_ℝ) 0 ^ q|
          ≤ (24 * Λ₀ * ‖h‖ ^ (1 + η)) ^ q :=
            h1.trans (Real.rpow_le_rpow (abs_nonneg _) (h2.trans (htaylor h)) hq₀.le)
        _ = (24 * Λ₀) ^ q * (‖h‖ ^ (1 + η)) ^ q :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg h) _)
        _ = (24 * Λ₀) ^ q * ‖h‖ ^ (q * (1 + η)) := by
            rw [← Real.rpow_mul (norm_nonneg h)]; congr 2; ring
    refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    by_cases hh0 : ‖h‖ = 0
    · rw [hh0, Real.zero_rpow (by positivity), Real.zero_rpow hθ_pos.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0))
        hh1 hθ_le
  -- Region I: `B(0, δ₁)`.
  obtain ⟨hb1_int, hb1_le⟩ := hball_η hδ₁_pos
  set M1 : ℝ := q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * (s x) ^ (q - 1)
  have hpt_reg1 : ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₁,
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) ≤
        M1 * (‖h‖ ^ (1 + η) * stableLikeRadialProfile β d α ψ ‖h‖) := fun h hh ↦ by
    by_cases hh0 : ‖h‖ = 0
    · have hzero : h = 0 := norm_eq_zero.mp hh0
      subst hzero
      simp [s_pos_part, v, Real.zero_rpow (by linarith : (1 : ℝ) + η ≠ 0)]
    · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
      have hh_le1 : ‖h‖ ≤ 1 :=
        ((by simpa [Metric.mem_ball, dist_zero_right] using hh : ‖h‖ < δ₁).le).trans hδ₁_le1
      rw [← stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hψ ⟨hh_pos, hh_le1⟩]
      calc |s_pos_part h - v h| * stableLikeRadialProfile β d α ψ ‖h‖
          ≤ (M1 * ‖h‖ ^ (1 + η)) * stableLikeRadialProfile β d α ψ ‖h‖ :=
            mul_le_mul_of_nonneg_right (hdiff_reg1 h hh) (hj_nn h)
        _ = M1 * (‖h‖ ^ (1 + η) * stableLikeRadialProfile β d α ψ ‖h‖) := by ring
  have hreg1_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α)) (Metric.ball 0 δ₁) volume := by
    refine (hb1_int.const_mul M1).mono' hmeas_d.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with h hh
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg h) _))]
    exact hpt_reg1 h hh
  have hreg1_le : ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₁,
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) ≤
      (q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * C_ball_η * c₀ ^ (1 + η - α)) *
        (s x) ^ (q + η - α) := by
    have hmono := setIntegral_mono_on hreg1_int (hb1_int.const_mul M1)
      Metric.isOpen_ball.measurableSet hpt_reg1
    rw [integral_const_mul] at hmono
    calc _ ≤ M1 * (C_ball_η * δ₁ ^ (1 + η - α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left hb1_le (by positivity))
      _ = (q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * C_ball_η * c₀ ^ (1 + η - α)) *
            (s x) ^ (q + η - α) := by
          dsimp only [M1, δ₁]
          rw [Real.mul_rpow hc₀_pos.le hs_pos.le]
          have hpow : (s x) ^ (q - 1) * (s x) ^ (1 + η - α) = (s x) ^ (q + η - α) := by
            rw [← Real.rpow_add hs_pos]; congr 1; ring
          calc q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * (s x) ^ (q - 1) *
                (C_ball_η * (c₀ ^ (1 + η - α) * (s x) ^ (1 + η - α)))
              = q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * C_ball_η * c₀ ^ (1 + η - α) *
                  ((s x) ^ (q - 1) * (s x) ^ (1 + η - α)) := by ring
            _ = _ := by rw [hpow]
  -- Region II: `B(0, 1) \ B(0, δ₁)`.
  obtain ⟨ht2_int, ht2_le⟩ := htail_θ hδ₁_pos
  have hpt_reg2 : ∀ h ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 δ₁,
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) ≤
        (24 * Λ₀) ^ q * ‖h‖ ^ (θ - (d : ℝ) - α) := fun h hh ↦ by
    have hh_pos : 0 < ‖h‖ := hδ₁_pos.trans_le (by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hh.2)
    have hpow : ‖h‖ ^ θ * ‖h‖ ^ (-(d : ℝ) - α) = ‖h‖ ^ (θ - (d : ℝ) - α) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    calc |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α)
        ≤ ((24 * Λ₀) ^ q * ‖h‖ ^ θ) * ‖h‖ ^ (-(d : ℝ) - α) :=
          mul_le_mul_of_nonneg_right (hdiff_reg2 h hh.1) (Real.rpow_nonneg (norm_nonneg h) _)
      _ = (24 * Λ₀) ^ q * ‖h‖ ^ (θ - (d : ℝ) - α) := by rw [← hpow]; ring
  have hreg2_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 1 \ Metric.ball 0 δ₁) volume := by
    refine ((ht2_int.mono_set (sdiff_subset_compl _ _)).const_mul ((24 * Λ₀) ^ q)).mono'
      hmeas_d.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (Metric.isOpen_ball.measurableSet.diff
      Metric.isOpen_ball.measurableSet)] with h hh
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg h) _))]
    exact hpt_reg2 h hh
  have hreg2_le : ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 δ₁,
      |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) ≤
      ((24 * Λ₀) ^ q * C_tail_θ * c₀ ^ (θ - α)) * (s x) ^ (θ - α) := by
    have hmono := setIntegral_mono_on hreg2_int
      ((ht2_int.mono_set (sdiff_subset_compl _ _)).const_mul ((24 * Λ₀) ^ q))
      (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hpt_reg2
    rw [integral_const_mul] at hmono
    have hset_le : ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 \ Metric.ball 0 δ₁,
          ‖h‖ ^ (θ - (d : ℝ) - α) ≤
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ₁)ᶜ,
          ‖h‖ ^ (θ - (d : ℝ) - α) :=
      setIntegral_mono_set ht2_int (ae_of_all _ fun h ↦ Real.rpow_nonneg (norm_nonneg h) _)
        (sdiff_subset_compl _ _).eventuallySubset
    calc _ ≤ (24 * Λ₀) ^ q * (C_tail_θ * δ₁ ^ (θ - α)) :=
          hmono.trans (mul_le_mul_of_nonneg_left (hset_le.trans ht2_le) (by positivity))
      _ = ((24 * Λ₀) ^ q * C_tail_θ * c₀ ^ (θ - α)) * (s x) ^ (θ - α) := by
          dsimp only [δ₁]; rw [Real.mul_rpow hc₀_pos.le hs_pos.le]; ring
  have hunion : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 =
      Metric.ball 0 δ₁ ∪ (Metric.ball 0 1 \ Metric.ball 0 δ₁) :=
    (union_sdiff_cancel (Metric.ball_subset_ball hδ₁_le1)).symm
  refine ⟨by rw [hunion]; exact hreg1_int.union hreg2_int, ?_⟩
  rw [hunion, setIntegral_union disjoint_sdiff_self_right
    (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) hreg1_int hreg2_int]
  linarith

private lemma clampedTangentRpow_far_bounds
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail0 C_tail_q q L_s : ℝ}
    (hq₀ : 0 < q) (hq_lt_1 : q < 1) (hLs : 1 ≤ L_s)
    (htail0 : ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R)ᶜ volume ∧
      ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        stableLikeRadialProfile β d α ψ ‖z‖ ≤ C_tail0 * R ^ (-α))
    (htail_q : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (q - (d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
        ‖h‖ ^ (q - (d : ℝ) - α) ≤ C_tail_q * r ^ (q - α))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x gvec : EuclideanSpace ℝ (Fin d)} {sx : ℝ}
    (hsx_pos : 0 < sx) (hsx_le : sx ≤ 1 / 2) (hL_le : ‖gvec‖ ≤ L_s)
    (hu_bdd1 : ∀ y, |u y| ≤ 1)
    (hi₀ : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖) volume)
    (hv_int : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      ((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
        ‖h‖ ^ (-(d : ℝ) - α)) volume) :
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
    |∫ h in Bᶜ, (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
        4 * C_tail0 ∧
      |∫ h in Bᶜ,
        ((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
          ‖h‖ ^ (-(d : ℝ) - α)| ≤ 4 * L_s ^ q * C_tail_q := by
  intro B
  have hLs_pos : 0 < L_s := zero_lt_one.trans_le hLs
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖
  have hfar_u : |∫ h in Bᶜ,
      (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
      4 * C_tail0 := by
    obtain ⟨ht_int, ht_le⟩ := htail0 zero_lt_one
    have h1 : |∫ h in Bᶜ,
          (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖| ≤
        ∫ h in Bᶜ,
          |(u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict Bᶜ)
        (fun h : EuclideanSpace ℝ (Fin d) ↦
          (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖)
    have h2 := setIntegral_mono_on hi₀.abs.integrableOn (ht_int.const_mul 4)
      Metric.isOpen_ball.measurableSet.compl fun h _ ↦ by
        rw [abs_mul, abs_of_nonneg (hj_nn h)]
        have habs : |u (x + h) + u (x - h) - 2 * u x| ≤ 4 := by
          have := hu_bdd1 (x + h); have := hu_bdd1 (x - h); have := hu_bdd1 x
          rw [abs_le] at *; constructor <;> linarith
        exact mul_le_mul_of_nonneg_right habs (hj_nn h)
    rw [integral_const_mul] at h2
    calc _ ≤ 4 * (C_tail0 * (1 : ℝ) ^ (-α)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left ht_le (by norm_num))
      _ = 4 * C_tail0 := by rw [Real.one_rpow, mul_one]
  have hfar_v : |∫ h in Bᶜ,
      ((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
        ‖h‖ ^ (-(d : ℝ) - α)| ≤ 4 * L_s ^ q * C_tail_q := by
    obtain ⟨htq_int, htq_le⟩ := htail_q zero_lt_one
    have h1 : |∫ h in Bᶜ,
          ((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
            ‖h‖ ^ (-(d : ℝ) - α)| ≤
        ∫ h in Bᶜ,
          |((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
            ‖h‖ ^ (-(d : ℝ) - α)| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict Bᶜ)
        (fun h : EuclideanSpace ℝ (Fin d) ↦
          ((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
            ‖h‖ ^ (-(d : ℝ) - α))
    have hdom_bd : ∀ h ∈ Bᶜ,
        |((max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q - 2 * sx ^ q) *
          ‖h‖ ^ (-(d : ℝ) - α)| ≤ 4 * L_s ^ q * ‖h‖ ^ (q - (d : ℝ) - α) := fun h hh ↦ by
      have hh1 : 1 ≤ ‖h‖ := by simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hh
      have hh_pos : 0 < ‖h‖ := zero_lt_one.trans_le hh1
      have hhq_ge1 : 1 ≤ ‖h‖ ^ q := Real.one_le_rpow hh1 hq₀.le
      have hLsq_ge1 : 1 ≤ L_s ^ q := Real.one_le_rpow hLs hq₀.le
      have hv_bd : ∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ = ‖h‖ →
          (max (sx + ⟪gvec, z⟫_ℝ) 0) ^ q ≤ 2 * L_s ^ q * ‖h‖ ^ q := fun z hz ↦ by
        have hlin : sx + ⟪gvec, z⟫_ℝ ≤ 2 * L_s * ‖h‖ := by
          have hcs := abs_real_inner_le_norm gvec z
          have hLz : ‖gvec‖ * ‖z‖ ≤ L_s * ‖h‖ := by
            rw [hz]; exact mul_le_mul_of_nonneg_right hL_le hh_pos.le
          have hsx : sx ≤ L_s * ‖h‖ := by nlinarith
          linarith [(abs_le.mp hcs).2]
        calc (max (sx + ⟪gvec, z⟫_ℝ) 0) ^ q
            ≤ (2 * L_s * ‖h‖) ^ q :=
              Real.rpow_le_rpow (le_max_right _ _) (max_le hlin (by positivity)) hq₀.le
          _ = (2 : ℝ) ^ q * L_s ^ q * ‖h‖ ^ q := by
              rw [Real.mul_rpow (by positivity) hh_pos.le, Real.mul_rpow zero_le_two hLs_pos.le]
          _ ≤ 2 * L_s ^ q * ‖h‖ ^ q := by
              have h2q : (2 : ℝ) ^ q ≤ 2 := by
                calc (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_lt_1.le
                  _ = 2 := Real.rpow_one 2
              gcongr
      have hv0_le : sx ^ q ≤ 1 := Real.rpow_le_one hsx_pos.le (by linarith) hq₀.le
      have hvn_nn : 0 ≤ (max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q := Real.rpow_nonneg (le_max_right _ _) q
      have hvm_nn : 0 ≤ (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q := Real.rpow_nonneg (le_max_right _ _) q
      have hv0_nn : 0 ≤ sx ^ q := Real.rpow_nonneg hsx_pos.le q
      have habs : |(max (sx + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (sx + ⟪gvec, -h⟫_ℝ) 0) ^ q -
          2 * sx ^ q| ≤ 4 * L_s ^ q * ‖h‖ ^ q := by
        have hvp := hv_bd h rfl
        have hvm := hv_bd (-h) (norm_neg h)
        have hprod_ge1 : 1 ≤ L_s ^ q * ‖h‖ ^ q := by nlinarith
        rw [abs_le]; constructor <;> nlinarith
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh_pos.le _)]
      have hpow : ‖h‖ ^ q * ‖h‖ ^ (-(d : ℝ) - α) = ‖h‖ ^ (q - (d : ℝ) - α) := by
        rw [← Real.rpow_add hh_pos]; congr 1; ring
      calc _ ≤ (4 * L_s ^ q * ‖h‖ ^ q) * ‖h‖ ^ (-(d : ℝ) - α) :=
            mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hh_pos.le _)
        _ = 4 * L_s ^ q * ‖h‖ ^ (q - (d : ℝ) - α) := by rw [← hpow]; ring
    have h2 := setIntegral_mono_on hv_int.abs.integrableOn
      (htq_int.const_mul (4 * L_s ^ q)) Metric.isOpen_ball.measurableSet.compl hdom_bd
    rw [integral_const_mul] at h2
    calc _ ≤ 4 * L_s ^ q * (C_tail_q * (1 : ℝ) ^ (q - α)) :=
          (h1.trans h2).trans (mul_le_mul_of_nonneg_left htq_le (by positivity))
      _ = 4 * L_s ^ q * C_tail_q := by rw [Real.one_rpow, mul_one]
  exact ⟨hfar_u, hfar_v⟩

private lemma clampedTangentRpow_cap_lower_on_ball
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail_q q L_s δ₀ H : ℝ} (hq₀ : 0 < q) (hLs_pos : 0 < L_s)
    (hδ₀ : 0 < δ₀) (hδH : δ₀ ≤ H) (hH_pos : 0 < H)
    (htail_q : ∀ {r : ℝ}, 0 < r →
      IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (q - (d : ℝ) - α))
        (Metric.ball 0 r)ᶜ volume ∧
      ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ,
        ‖h‖ ^ (q - (d : ℝ) - α) ≤ C_tail_q * r ^ (q - α))
    {s : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_lo : δ₀ < s x) (hs_hi : s x ≤ H / 2) (hv0 : v 0 = (s x) ^ q)
    (hs_step : ∀ z, |s (x + z) - s x| ≤ L_s * ‖z‖)
    {fu fv g_curv : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfu : ∀ h, fu h =
      ((min (max (s (x + h)) δ₀) H) ^ q + (min (max (s (x - h)) δ₀) H) ^ q -
        2 * (s x) ^ q) * stableLikeRadialProfile β d α ψ ‖h‖)
    (hfv : ∀ h, fv h = (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α))
    (hg_curv : ∀ h, g_curv h =
      (|(max (s (x + h)) 0) ^ q - v h| + |(max (s (x - h)) 0) ^ q - v (-h)|) *
        ‖h‖ ^ (-(d : ℝ) - α))
    (hfu_int : IntegrableOn fu (Metric.ball 0 1) volume)
    (hfv_int : IntegrableOn fv (Metric.ball 0 1) volume)
    (hg_curv_int : IntegrableOn g_curv (Metric.ball 0 1) volume) :
    -((∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, g_curv h) +
        (2 * (2 * L_s) ^ q * C_tail_q * (2 * L_s) ^ (α - q)) * H ^ (q - α)) ≤
      ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (fu h - fv h) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (min (max (s z) δ₀) H) ^ q
  let sp : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s (x + h)) 0) ^ q
  set r_cap : ℝ := H / (2 * L_s)
  have hr_cap : 0 < r_cap := by positivity
  obtain ⟨hcap_int, hcap_le⟩ := htail_q hr_cap
  let g_cap : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    2 * (2 * L_s) ^ q *
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
        (fun w ↦ ‖w‖ ^ (q - (d : ℝ) - α)) h
  have hg_cap_int : Integrable g_cap volume :=
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
      hcap_int).const_mul (2 * (2 * L_s) ^ q)
  have hg_cap_nn : ∀ h, 0 ≤ g_cap h := fun h ↦ by
    dsimp only [g_cap]
    refine mul_nonneg (by positivity) ?_
    by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ
    · rw [Set.indicator_of_mem hh]; exact Real.rpow_nonneg (norm_nonneg h) _
    · rw [Set.indicator_of_notMem hh]
  have hg_cap_le : ∫ h in B, g_cap h ≤
      (2 * (2 * L_s) ^ q * C_tail_q * (2 * L_s) ^ (α - q)) * H ^ (q - α) := by
    have h1 : ∫ h in B, g_cap h ≤ ∫ h, g_cap h :=
      setIntegral_le_integral hg_cap_int (ae_of_all _ hg_cap_nn)
    have h2 : ∫ h, g_cap h = 2 * (2 * L_s) ^ q *
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ,
          ‖h‖ ^ (q - (d : ℝ) - α) := by
      dsimp only [g_cap]
      rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet.compl]
    calc ∫ h in B, g_cap h
        ≤ 2 * (2 * L_s) ^ q * (C_tail_q * r_cap ^ (q - α)) := by
          exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hcap_le (by positivity))
      _ = (2 * (2 * L_s) ^ q * C_tail_q * (2 * L_s) ^ (α - q)) * H ^ (q - α) := by
          dsimp only [r_cap]
          rw [Real.div_rpow hH_pos.le (by positivity : 0 ≤ 2 * L_s), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity : 0 ≤ 2 * L_s), show -(q - α) = α - q by ring]
          ring
  have hpt_cap : ∀ z : EuclideanSpace ℝ (Fin d),
      u (x + z) - sp z ≥
        -((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
          (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) z := fun z ↦ by
    by_cases hsH : s (x + z) ≤ H
    · have hge : max (s (x + z)) 0 ≤ min (max (s (x + z)) δ₀) H :=
        le_min (max_le_max_left _ hδ₀.le) (max_le hsH hH_pos.le)
      have hu_ge : sp z ≤ u (x + z) := Real.rpow_le_rpow (le_max_right _ _) hge hq₀.le
      have hind_nn : 0 ≤ ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
          (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) z := by
        by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ
        · rw [Set.indicator_of_mem hz]; positivity
        · rw [Set.indicator_of_notMem hz]
      linarith
    · push Not at hsH
      have hstep_z := hs_step z
      have hz_mem : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        dsimp only [r_cap]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L_s)]
        linarith [(abs_le.mp hstep_z).2]
      have hsz_le : s (x + z) ≤ 2 * L_s * ‖z‖ := by linarith [(abs_le.mp hstep_z).2]
      have hsp_le : sp z ≤ (2 * L_s) ^ q * ‖z‖ ^ q := by
        dsimp only [sp]
        rw [max_eq_left (hH_pos.trans hsH).le, ← Real.mul_rpow (by positivity) (norm_nonneg z)]
        exact Real.rpow_le_rpow (hH_pos.trans hsH).le hsz_le hq₀.le
      have hu_nn : 0 ≤ u (x + z) :=
        Real.rpow_nonneg (hδ₀.le.trans (le_min (le_max_right _ _) hδH)) q
      rw [Set.indicator_of_mem hz_mem]; linarith
  have hae_lo : ∀ᵐ h ∂(volume.restrict B), -(g_curv h + g_cap h) ≤ fu h - fv h := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with h hhB
    by_cases hh0 : h = 0
    · subst hh0
      have hfu0 : fu 0 = 0 := by
        rw [hfu 0, add_zero, sub_zero, max_eq_left hs_lo.le, min_eq_left (by linarith)]; ring
      have hfv0 : fv 0 = 0 := by rw [hfv 0, neg_zero]; ring
      have hgc0 : 0 ≤ g_curv 0 := by
        rw [hg_curv 0]
        exact mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      linarith [hg_cap_nn 0]
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hh_le1 : ‖h‖ ≤ 1 :=
      (by simpa [B, Metric.mem_ball, dist_zero_right] using hhB : ‖h‖ < 1).le
    have hj_eq : stableLikeRadialProfile β d α ψ ‖h‖ = ‖h‖ ^ (-(d : ℝ) - α) :=
      stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hadm.hasTemperingProfile ⟨hh_pos, hh_le1⟩
    have hxmh : x - h = x + (-h) := by abel
    have hdiff_eq : fu h - fv h =
        ((u (x + h) - sp h) + (u (x + (-h)) - sp (-h)) +
          (sp h - v h) + (sp (-h) - v (-h))) * ‖h‖ ^ (-(d : ℝ) - α) := by
      rw [hfu h, hfv h, hj_eq, hv0, hxmh]; dsimp only [u, sp]; ring
    rw [hdiff_eq]
    have hp1 := hpt_cap h
    have hp2 := hpt_cap (-h)
    have hmem_neg : (-h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ) ↔
        (h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ) := by
      simp [Metric.mem_ball, dist_zero_right]
    have hind_neg : ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
        (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) (-h) =
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
          (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) h := by
      by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ
      · rw [Set.indicator_of_mem (hmem_neg.mpr hh), Set.indicator_of_mem hh, norm_neg]
      · rw [Set.indicator_of_notMem (mt hmem_neg.mp hh), Set.indicator_of_notMem hh]
    rw [hind_neg] at hp2
    have hg_cap_eq : g_cap h =
        2 * (((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
          (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) h) * ‖h‖ ^ (-(d : ℝ) - α) := by
      dsimp only [g_cap]
      by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh]
        have hpow : ‖h‖ ^ q * ‖h‖ ^ (-(d : ℝ) - α) = ‖h‖ ^ (q - (d : ℝ) - α) := by
          rw [← Real.rpow_add hh_pos]; congr 1; ring
        rw [← hpow]; ring
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh]; ring
    have hc1 : -|sp h - v h| ≤ sp h - v h := neg_abs_le _
    have hc2 : -|sp (-h) - v (-h)| ≤ sp (-h) - v (-h) := neg_abs_le _
    have hbr : -(|sp h - v h| + |sp (-h) - v (-h)|) -
        2 * ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_cap)ᶜ).indicator
          (fun w ↦ (2 * L_s) ^ q * ‖w‖ ^ q) h ≤
        (u (x + h) - sp h) + (u (x + (-h)) - sp (-h)) +
          (sp h - v h) + (sp (-h) - v (-h)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hbr (Real.rpow_nonneg hh_pos.le (-(d : ℝ) - α))
    have hgc : g_curv h = (|sp h - v h| + |sp (-h) - v (-h)|) * ‖h‖ ^ (-(d : ℝ) - α) := by
      rw [hg_curv h, hxmh]
    rw [hgc, hg_cap_eq]; linarith
  have hint_lo : ∫ h in B, (-(g_curv h + g_cap h)) ≤ ∫ h in B, (fu h - fv h) :=
    integral_mono_ae (hg_curv_int.add hg_cap_int.integrableOn).neg (hfu_int.sub hfv_int) hae_lo
  rw [integral_neg, integral_add hg_curv_int hg_cap_int.integrableOn] at hint_lo
  linarith

private lemma clampedTangentRpow_clip_upper_on_ball
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail0 q L_s δ₀ H : ℝ} (hq₀ : 0 < q) (hLs_pos : 0 < L_s)
    (hδ₀ : 0 < δ₀) (hδH : δ₀ ≤ H)
    (htail0 : ∀ {R : ℝ}, 0 < R →
      IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableLikeRadialProfile β d α ψ ‖z‖) (Metric.ball 0 R)ᶜ volume ∧
      ∫ z in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        stableLikeRadialProfile β d α ψ ‖z‖ ≤ C_tail0 * R ^ (-α))
    {s : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hs_pos : 0 < s x) (h2δ : 2 * δ₀ ≤ s x) (hs_hi : s x ≤ H / 2) (hv0 : v 0 = (s x) ^ q)
    (hs_step : ∀ z, |s (x + z) - s x| ≤ L_s * ‖z‖)
    {fu fv g_curv : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfu : ∀ h, fu h =
      ((min (max (s (x + h)) δ₀) H) ^ q + (min (max (s (x - h)) δ₀) H) ^ q -
        2 * (s x) ^ q) * stableLikeRadialProfile β d α ψ ‖h‖)
    (hfv : ∀ h, fv h = (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α))
    (hg_curv : ∀ h, g_curv h =
      (|(max (s (x + h)) 0) ^ q - v h| + |(max (s (x - h)) 0) ^ q - v (-h)|) *
        ‖h‖ ^ (-(d : ℝ) - α))
    (hfu_int : IntegrableOn fu (Metric.ball 0 1) volume)
    (hfv_int : IntegrableOn fv (Metric.ball 0 1) volume)
    (hg_curv_int : IntegrableOn g_curv (Metric.ball 0 1) volume) :
    ∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, (fu h - fv h) ≤
      (∫ h in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, g_curv h) +
        (2 * C_tail0 * (2 * L_s) ^ α) * (δ₀ ^ q * (s x) ^ (-α)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (min (max (s z) δ₀) H) ^ q
  let sp : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s (x + h)) 0) ^ q
  have hj_nn : ∀ h : EuclideanSpace ℝ (Fin d), 0 ≤ stableLikeRadialProfile β d α ψ ‖h‖ :=
    fun h ↦ stableLikeRadialProfile_nonneg d α hadm.hasTemperingProfile ‖h‖
  set r_clip : ℝ := s x / (2 * L_s)
  have hr_clip : 0 < r_clip := by positivity
  obtain ⟨hclip_int, hclip_le⟩ := htail0 hr_clip
  let g_clip : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    2 * δ₀ ^ q *
      ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
        (fun w ↦ stableLikeRadialProfile β d α ψ ‖w‖) h
  have hg_clip_int : Integrable g_clip volume :=
    ((integrable_indicator_iff Metric.isOpen_ball.measurableSet.compl).mpr
      hclip_int).const_mul (2 * δ₀ ^ q)
  have hg_clip_nn : ∀ h, 0 ≤ g_clip h := fun h ↦ by
    dsimp only [g_clip]
    refine mul_nonneg (by positivity) ?_
    by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ
    · rw [Set.indicator_of_mem hh]; exact hj_nn h
    · rw [Set.indicator_of_notMem hh]
  have hg_clip_le : ∫ h in B, g_clip h ≤
      (2 * C_tail0 * (2 * L_s) ^ α) * (δ₀ ^ q * (s x) ^ (-α)) := by
    have h1 : ∫ h in B, g_clip h ≤ ∫ h, g_clip h :=
      setIntegral_le_integral hg_clip_int (ae_of_all _ hg_clip_nn)
    have h2 : ∫ h, g_clip h = 2 * δ₀ ^ q *
        ∫ h in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ,
          stableLikeRadialProfile β d α ψ ‖h‖ := by
      dsimp only [g_clip]
      rw [integral_const_mul, integral_indicator Metric.isOpen_ball.measurableSet.compl]
    calc ∫ h in B, g_clip h
        ≤ 2 * δ₀ ^ q * (C_tail0 * r_clip ^ (-α)) :=
          h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hclip_le (by positivity))
      _ = (2 * C_tail0 * (2 * L_s) ^ α) * (δ₀ ^ q * (s x) ^ (-α)) := by
          dsimp only [r_clip]
          rw [Real.div_rpow hs_pos.le (by positivity : 0 ≤ 2 * L_s), div_eq_mul_inv,
            ← Real.rpow_neg (by positivity : 0 ≤ 2 * L_s), neg_neg]
          ring
  have hpt_clip : ∀ z : EuclideanSpace ℝ (Fin d),
      u (x + z) - sp z ≤
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
          (fun _ ↦ δ₀ ^ q) z := fun z ↦ by
    by_cases hsδ : δ₀ ≤ s (x + z)
    · have hle : min (max (s (x + z)) δ₀) H ≤ max (s (x + z)) 0 := by
        rw [max_eq_left hsδ, max_eq_left (hδ₀.le.trans hsδ)]
        exact min_le_left _ _
      have hu_le : u (x + z) ≤ sp z :=
        Real.rpow_le_rpow (hδ₀.le.trans (le_min (le_max_right _ _) hδH)) hle hq₀.le
      have hind_nn : 0 ≤ ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
          (fun _ ↦ δ₀ ^ q) z := by
        by_cases hz : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ
        · rw [Set.indicator_of_mem hz]; positivity
        · rw [Set.indicator_of_notMem hz]
      linarith
    · push Not at hsδ
      have hstep_z := hs_step z
      have hz_mem : z ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        dsimp only [r_clip]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L_s)]
        linarith [(abs_le.mp hstep_z).1]
      have hu_eq : u (x + z) = δ₀ ^ q := by
        dsimp only [u]; rw [max_eq_right hsδ.le, min_eq_left hδH]
      rw [Set.indicator_of_mem hz_mem, hu_eq]
      linarith [Real.rpow_nonneg (le_max_right (s (x + z)) 0) q]
  have hae_hi : ∀ᵐ h ∂(volume.restrict B), fu h - fv h ≤ g_curv h + g_clip h := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with h hhB
    by_cases hh0 : h = 0
    · subst hh0
      have hfu0 : fu 0 = 0 := by
        rw [hfu 0, add_zero, sub_zero, max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      have hfv0 : fv 0 = 0 := by rw [hfv 0, neg_zero]; ring
      have hgc0 : 0 ≤ g_curv 0 := by
        rw [hg_curv 0]
        exact mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Real.rpow_nonneg (norm_nonneg _) _)
      linarith [hg_clip_nn 0]
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
    have hh_le1 : ‖h‖ ≤ 1 :=
      (by simpa [B, Metric.mem_ball, dist_zero_right] using hhB : ‖h‖ < 1).le
    have hj_eq : stableLikeRadialProfile β d α ψ ‖h‖ = ‖h‖ ^ (-(d : ℝ) - α) :=
      stableLikeRadialProfile_eq_rpow_of_mem_Ioc d α hadm.hasTemperingProfile ⟨hh_pos, hh_le1⟩
    have hxmh : x - h = x + (-h) := by abel
    have hdiff_eq : fu h - fv h =
        ((u (x + h) - sp h) + (u (x + (-h)) - sp (-h)) +
          (sp h - v h) + (sp (-h) - v (-h))) * ‖h‖ ^ (-(d : ℝ) - α) := by
      rw [hfu h, hfv h, hj_eq, hv0, hxmh]; dsimp only [u, sp]; ring
    rw [hdiff_eq]
    have hp1 := hpt_clip h
    have hp2 := hpt_clip (-h)
    have hmem_neg : (-h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ) ↔
        (h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ) := by
      simp [Metric.mem_ball, dist_zero_right]
    have hind_neg : ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
        (fun _ ↦ δ₀ ^ q) (-h) =
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
          (fun _ ↦ δ₀ ^ q) h := by
      by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ
      · rw [Set.indicator_of_mem (hmem_neg.mpr hh), Set.indicator_of_mem hh]
      · rw [Set.indicator_of_notMem (mt hmem_neg.mp hh), Set.indicator_of_notMem hh]
    rw [hind_neg] at hp2
    have hg_clip_eq : g_clip h =
        2 * (((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
          (fun _ ↦ δ₀ ^ q) h) * ‖h‖ ^ (-(d : ℝ) - α) := by
      dsimp only [g_clip]
      by_cases hh : h ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, hj_eq]
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh]; ring
    have hc1 : sp h - v h ≤ |sp h - v h| := le_abs_self _
    have hc2 : sp (-h) - v (-h) ≤ |sp (-h) - v (-h)| := le_abs_self _
    have hbr : (u (x + h) - sp h) + (u (x + (-h)) - sp (-h)) +
          (sp h - v h) + (sp (-h) - v (-h)) ≤
        (|sp h - v h| + |sp (-h) - v (-h)|) +
          2 * ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r_clip)ᶜ).indicator
            (fun _ ↦ δ₀ ^ q) h := by linarith
    have hmul := mul_le_mul_of_nonneg_right hbr (Real.rpow_nonneg hh_pos.le (-(d : ℝ) - α))
    have hgc : g_curv h = (|sp h - v h| + |sp (-h) - v (-h)|) * ‖h‖ ^ (-(d : ℝ) - α) := by
      rw [hg_curv h, hxmh]
    rw [hgc, hg_clip_eq]; linarith
  have hint_hi : ∫ h in B, (fu h - fv h) ≤ ∫ h in B, (g_curv h + g_clip h) :=
    integral_mono_ae (hfu_int.sub hfv_int) (hg_curv_int.add hg_clip_int.integrableOn) hae_hi
  rw [integral_add hg_curv_int hg_clip_int.integrableOn] at hint_hi
  linarith

/-- **Unified tangent-power nonlocal generator approximation**: for $d \ge 1$,
$\alpha \in (0, 2)$, $\eta \in (\alpha / 2, 1]$, $\Lambda_0 > 0$, and
$q \in [\alpha / 2, \min(\alpha, 1))$ with $\theta \in (0, \alpha)$ and
$\theta \le q (1 + \eta)$, there exist constants $C_{\mathrm{err}}, C_{\mathrm{drift}} \ge 0$
independent of $Q, n, \varepsilon, \sigma, \delta_0, H, x$ such that for every
$x \in \mathbb{R}^d$ with $\delta_0 < s(x) \le H / 2$ and $H \le 1$, the principal and
drift integrals of `u := clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q` at $x$ are integrable
and satisfy:
1. **Lower bound** on principal integral (zero $\delta_0$-error):
   $$I_0(u, x) \ge L(x)^\alpha C_{\mathrm{slice}}(d, \alpha) I_1(\alpha, q) s(x)^{q - \alpha}
     - C_{\mathrm{err}}\bigl(s(x)^{q + \eta - \alpha} + s(x)^{\theta - \alpha} +
       H^{q - \alpha} + 1\bigr);$$
2. **Upper bound** on principal integral (zero $H$-error, requiring $2 \delta_0 \le s(x)$):
   $$I_0(u, x) \le L(x)^\alpha C_{\mathrm{slice}}(d, \alpha) I_1(\alpha, q) s(x)^{q - \alpha}
     + C_{\mathrm{err}}\bigl(s(x)^{q + \eta - \alpha} + s(x)^{\theta - \alpha} +
       \delta_0^q s(x)^{-\alpha} + 1\bigr);$$
3. **Uniform drift bound**: $|I_1(u, x)| \le C_{\mathrm{drift}}$. -/
theorem clampedTangentRpow_generator_approx (hd : 1 ≤ d)
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η Λ₀ q θ : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1) (hΛ₀ : 0 < Λ₀)
    (hq_lo : α / 2 ≤ q) (hq_lt_α : q < α) (hq_lt_1 : q < 1)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ q * (1 + η)) (hθ_lt_α : θ < α) :
    ∃ C_err ≥ (0 : ℝ), ∃ C_drift ≥ (0 : ℝ),
      ∀ {Q n : EuclideanSpace ℝ (Fin d)}, ‖n‖ = 1 →
      ∀ {ε σ δ₀ H : ℝ}, 0 < ε → ε ≤ 1 → |σ| ≤ 1 → 0 < δ₀ → H ≤ 1 →
      ∀ {x : EuclideanSpace ℝ (Fin d)},
        let s := tangentHeight Q n η Λ₀ ε σ
        let u := clampedTangentRpow Q n η Λ₀ ε σ δ₀ H q
        let L := ‖n + σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖
        δ₀ < s x → s x ≤ H / 2 →
        Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) + u (x - h) - 2 * u x) *
              stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
            (u (x + h) - u x) * (κ x (x + h) - κ x x) *
              stableLikeRadialProfile β d α ψ ‖h‖) volume ∧
          L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) -
            C_err * ((s x) ^ (q + η - α) + (s x) ^ (θ - α) + H ^ (q - α) + 1) ≤
            ∫ h : EuclideanSpace ℝ (Fin d),
              (u (x + h) + u (x - h) - 2 * u x) *
                stableLikeRadialProfile β d α ψ ‖h‖ ∧
          (2 * δ₀ ≤ s x →
            ∫ h : EuclideanSpace ℝ (Fin d),
              (u (x + h) + u (x - h) - 2 * u x) *
                stableLikeRadialProfile β d α ψ ‖h‖ ≤
              L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) +
                C_err * ((s x) ^ (q + η - α) + (s x) ^ (θ - α) +
                  δ₀ ^ q * (s x) ^ (-α) + 1)) ∧
          |∫ h : EuclideanSpace ℝ (Fin d),
              (u (x + h) - u x) * (κ x (x + h) - κ x x) *
                stableLikeRadialProfile β d α ψ ‖h‖| ≤ C_drift := by
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hq₀ : 0 < q := lt_of_lt_of_le (half_pos hα₀) hq_lo
  have hη₀ : 0 < η := lt_trans (half_pos hα₀) hη_lo
  obtain ⟨L₃, L₄, ρ, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  obtain ⟨C₂, _, Cρ, _, Ctail, _, hgen_bd⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
  rcases hκ with ⟨hL₃, hL₄, hρ_half, _, _, hκ_bd, hκ_hol⟩
  have hρ_pos : 0 < ρ := by linarith
  obtain ⟨C_ball_η, hC_ball_η, hball_η⟩ :=
    radialProfile_ball_rpow_bound hadm (by linarith : α < 1 + η)
  obtain ⟨C_ball_ρ, hC_ball_ρ, hball_ρ⟩ :=
    radialProfile_ball_rpow_bound hadm (by linarith : α < q + ρ)
  obtain ⟨C_tail0, hC_tail0, htail0⟩ := radialProfile_compl_ball_bound hadm
  obtain ⟨C_tail_θ, hC_tail_θ, htail_θ⟩ := integral_compl_ball_norm_rpow_le hd hθ_lt_α
  obtain ⟨C_tail_q, hC_tail_q, htail_q⟩ := integral_compl_ball_norm_rpow_le hd hq_lt_α
  set L_s : ℝ := 1 + 4 * Λ₀
  have hLs : 1 ≤ L_s := by dsimp only [L_s]; linarith
  have hLs_pos : 0 < L_s := zero_lt_one.trans_le hLs
  set c₀ : ℝ := (4 * L_s)⁻¹
  have hc₀_pos : 0 < c₀ := by positivity
  set K_reg1 : ℝ :=
    2 * (q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀)) * C_ball_η * c₀ ^ (1 + η - α)
  set K_reg2 : ℝ := 2 * (24 * Λ₀) ^ q * C_tail_θ * c₀ ^ (θ - α)
  set K_cap : ℝ := 2 * (2 * L_s) ^ q * C_tail_q * (2 * L_s) ^ (α - q)
  set K_clip : ℝ := 2 * C_tail0 * (2 * L_s) ^ α
  set K_far : ℝ := 4 * C_tail0 + 4 * L_s ^ q * C_tail_q
  set C_err : ℝ := max (max K_reg1 K_reg2) (max (max K_cap K_clip) K_far)
  set C_drift : ℝ := L_s ^ q * L₄ * C_ball_ρ + 4 * L₃ * C_tail0
  have hC_err_nn : 0 ≤ C_err := le_trans (by positivity : 0 ≤ K_reg1)
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C_err, hC_err_nn, C_drift, by positivity,
    fun {Q n} hn {ε σ δ₀ H} hε₀ hε₁ hσ hδ₀ hH1 {x} ↦ ?_⟩
  intro s u L hs_lo hs_hi
  have hs_pos : 0 < s x := hδ₀.trans hs_lo
  have hH_pos : 0 < H := by linarith
  have hδH : δ₀ ≤ H := by linarith
  have hs_le_half : s x ≤ 1 / 2 := by linarith
  -- Step 1: Integrability via local `C^2` bound at `{x}` and uniform drift bound.
  obtain ⟨hu_val, hu_lip, hu_hol⟩ := clampedTangentRpow_bounds (Q := Q) hn hη₀ hη_hi
    hΛ₀.le hε₀ hε₁ hσ hδ₀ hδH hq₀ hq_lt_1.le
  have hrm : 0 < min (s x - δ₀) (H - s x) := lt_min (by linarith) (by linarith)
  obtain ⟨M₂, hM₂_nn, δ_c2, hδ_c2, hc2_x⟩ := clampedTangentRpow_local_c2 (Q := Q)
    (S := {x}) hn hη₀ hη_hi hΛ₀.le hε₀ hε₁ hσ hδ₀ hrm hq₀ hq_lt_1.le
    (fun z hz ↦ by
      rw [mem_singleton_iff.mp hz]
      change δ₀ + min (s x - δ₀) (H - s x) ≤ s x ∧ s x ≤ H - min (s x - δ₀) (H - s x)
      exact ⟨by linarith [min_le_left (s x - δ₀) (H - s x)],
        by linarith [min_le_right (s x - δ₀) (H - s x)]⟩)
  have hu_bdd1 : ∀ y, |u y| ≤ 1 := fun y ↦ by
    rw [abs_of_nonneg (hu_val y).1]
    exact (hu_val y).2.trans (Real.rpow_le_one hH_pos.le hH1 hq₀.le)
  have hu_lip_loc : ∀ h, ‖h‖ < min δ_c2 1 →
      |u (x + h) - u x| ≤ (q * δ₀ ^ (q - 1) * L_s) * ‖h‖ := fun h _ ↦ by
    have hd := hu_lip.dist_le_mul (x + h) x
    simpa [Real.dist_eq, dist_eq_norm, L_s,
      Real.coe_toNNReal (q * δ₀ ^ (q - 1) * (1 + 4 * Λ₀)) (by positivity)] using hd
  obtain ⟨hi₀, hi₁, _⟩ := hgen_bd hu_lip.continuous.measurable zero_le_one (by positivity)
    hM₂_nn (lt_min hδ_c2 zero_lt_one) (min_le_right _ _) hu_bdd1 hu_lip_loc
    (fun h hh ↦ hc2_x x (mem_singleton x) h (hh.trans_le (min_le_left _ _)))
  have hdrift_bd := clampedTangentRpow_drift_bound hadm hL₃ hL₄ hq₀ hρ_pos
    hLs_pos hκ_bd hκ_hol hball_ρ htail0 hu_bdd1 hu_hol hi₁
  -- Step 2: Half-space linear approximation `v` and exact evaluation.
  set gvec : EuclideanSpace ℝ (Fin d) := n + σ • tangentGraphGrad η Λ₀ n ε (x - Q)
  have hgrad_orth : ⟪tangentGraphGrad η Λ₀ n ε (x - Q), n⟫_ℝ = 0 :=
    inner_tangentGraphGrad_eq_zero hn hε₀ (x - Q)
  have hL_ge1 : 1 ≤ L := by
    have hsq : L ^ 2 = 1 + ‖σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖ ^ 2 := by
      change ‖gvec‖ ^ 2 = _
      dsimp only [gvec]
      rw [norm_add_sq_real, hn, one_pow, real_inner_smul_right,
        real_inner_comm (tangentGraphGrad η Λ₀ n ε (x - Q)) n,
        hgrad_orth, mul_zero, mul_zero, add_zero]
    nlinarith [norm_nonneg gvec, sq_nonneg ‖σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖]
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  have hL_le : ‖gvec‖ ≤ L_s := by
    dsimp only [gvec, L_s]
    calc ‖n + σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖
        ≤ ‖n‖ + ‖σ • tangentGraphGrad η Λ₀ n ε (x - Q)‖ := norm_add_le _ _
      _ = 1 + |σ| * ‖tangentGraphGrad η Λ₀ n ε (x - Q)‖ := by
          rw [hn, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 + 1 * (4 * Λ₀) := by
          gcongr
          exact (norm_tangentGraphGrad_bounds hη₀ hη_hi hΛ₀.le hε₀ hε₁ (x - Q)).1
      _ = 1 + 4 * Λ₀ := by ring
  set ntilde : EuclideanSpace ℝ (Fin d) := L⁻¹ • gvec
  have hntilde : ‖ntilde‖ = 1 := by
    dsimp only [ntilde]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    exact inv_mul_cancel₀ hL_pos.ne'
  set t₀ : ℝ := s x / L
  have ht₀_pos : 0 < t₀ := div_pos hs_pos hL_pos
  have hslin_eq : ∀ h : EuclideanSpace ℝ (Fin d),
      s x + ⟪gvec, h⟫_ℝ = L * (t₀ + ⟪ntilde, h⟫_ℝ) := fun h ↦ by
    dsimp only [t₀, ntilde]
    rw [real_inner_smul_left, mul_add, mul_div_cancel₀ _ hL_pos.ne',
      ← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
  let v : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s x + ⟪gvec, h⟫_ℝ) 0) ^ q
  let s_pos_part : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦ (max (s (x + h)) 0) ^ q
  have hv_eq : ∀ h, v h = L ^ q * (max (t₀ + ⟪h, ntilde⟫_ℝ) 0) ^ q := fun h ↦ by
    dsimp only [v]
    rw [hslin_eq h, real_inner_comm h ntilde,
      show max (L * (t₀ + ⟪h, ntilde⟫_ℝ)) 0 = L * max (t₀ + ⟪h, ntilde⟫_ℝ) 0 by
        rw [mul_max_of_nonneg _ _ hL_pos.le, mul_zero],
      Real.mul_rpow hL_pos.le (le_max_right _ _)]
  have hv0 : v 0 = (s x) ^ q := by
    dsimp only [v]; rw [inner_zero_right, add_zero, max_eq_left hs_pos.le]
  have hux : u x = (s x) ^ q := by
    dsimp only [u, clampedTangentRpow]; rw [max_eq_left hs_lo.le, min_eq_left (by linarith)]
  obtain ⟨hhs_int, hhs_eval⟩ :=
    halfSpace_fractional_eval hd hα₀ hα₂ hq₀ hq_lt_α ht₀_pos hntilde
  have hv_int : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α)) volume := by
    refine (hhs_int.const_mul (L ^ q)).congr (ae_of_all _ fun h ↦ ?_)
    dsimp only
    rw [hv_eq h, hv_eq (-h), hv_eq 0, inner_neg_left, inner_zero_left, add_zero,
      max_eq_left ht₀_pos.le, ← sub_eq_add_neg]
    ring
  have hv_eval : ∫ h : EuclideanSpace ℝ (Fin d),
      (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α) =
      L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) := by
    have hcongr : ∫ h : EuclideanSpace ℝ (Fin d),
        (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α) =
        L ^ q * ∫ h : EuclideanSpace ℝ (Fin d),
          ((max (t₀ + ⟪h, ntilde⟫_ℝ) 0) ^ q +
            (max (t₀ - ⟪h, ntilde⟫_ℝ) 0) ^ q - 2 * t₀ ^ q) * ‖h‖ ^ (-(d : ℝ) - α) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
      dsimp only
      rw [hv_eq h, hv_eq (-h), hv_eq 0, inner_neg_left, inner_zero_left, add_zero,
        max_eq_left ht₀_pos.le, ← sub_eq_add_neg]
      ring
    rw [hcongr, hhs_eval]
    have hpow : L ^ q * t₀ ^ (q - α) = L ^ α * (s x) ^ (q - α) := by
      dsimp only [t₀]
      rw [Real.div_rpow hs_pos.le hL_pos.le, div_eq_mul_inv, ← Real.rpow_neg hL_pos.le,
        mul_left_comm, ← Real.rpow_add hL_pos, show q + -(q - α) = α by ring, mul_comm]
    calc L ^ q * (sliceConst d α * oneDimFractionalConst α q * t₀ ^ (q - α))
        = sliceConst d α * oneDimFractionalConst α q * (L ^ q * t₀ ^ (q - α)) := by ring
      _ = L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) := by
          rw [hpow]; ring
  -- Step 3: Curvature bound on `B(0, 1)` and far-field bounds on `B(0, 1)ᶜ`.
  obtain ⟨hcurv_int, hcurv_le⟩ := clampedTangentRpow_curv_ball_bound hadm hη₀ hη_hi hΛ₀ hq₀ hq_lt_1
    hθ_pos hθ_le hball_η htail_θ hn hε₀ hε₁ hσ hs_pos hs_le_half
  have hv_int' : Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
      ((max (s x + ⟪gvec, h⟫_ℝ) 0) ^ q + (max (s x + ⟪gvec, -h⟫_ℝ) 0) ^ q -
        2 * (s x) ^ q) * ‖h‖ ^ (-(d : ℝ) - α)) volume := by
    simpa only [v, hv0] using hv_int
  obtain ⟨hfar_u, hfar_v⟩ := clampedTangentRpow_far_bounds hadm hq₀ hq_lt_1
    hLs htail0 htail_q hs_pos hs_le_half hL_le hu_bdd1 hi₀ hv_int'
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  let fu : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (u (x + h) + u (x - h) - 2 * u x) * stableLikeRadialProfile β d α ψ ‖h‖
  let fv : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (v h + v (-h) - 2 * v 0) * ‖h‖ ^ (-(d : ℝ) - α)
  have hdiff_split : (∫ h, fu h) - (∫ h, fv h) =
      (∫ h in B, (fu h - fv h)) + ((∫ h in Bᶜ, fu h) - ∫ h in Bᶜ, fv h) := by
    have hsu : ∫ h, fu h = (∫ h in B, fu h) + ∫ h in Bᶜ, fu h := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hi₀.integrableOn hi₀.integrableOn, union_compl_self, setIntegral_univ]
    have hsv : ∫ h, fv h = (∫ h in B, fv h) + ∫ h in Bᶜ, fv h := by
      rw [← setIntegral_union disjoint_compl_right Metric.isOpen_ball.measurableSet.compl
        hv_int.integrableOn hv_int.integrableOn, union_compl_self, setIntegral_univ]
    rw [hsu, hsv, integral_sub hi₀.integrableOn hv_int.integrableOn]; ring
  have hfar_diff : |(∫ h in Bᶜ, fu h) - ∫ h in Bᶜ, fv h| ≤ K_far := by
    have htri := abs_sub (∫ h in Bᶜ, fu h) (∫ h in Bᶜ, fv h)
    have hfv_far : |∫ h in Bᶜ, fv h| ≤ 4 * L_s ^ q * C_tail_q := by
      simpa only [fv, v, hv0] using hfar_v
    dsimp only [K_far, B, fu]; linarith [hfar_u, hfv_far]
  let g_curv : EuclideanSpace ℝ (Fin d) → ℝ := fun h ↦
    (|s_pos_part h - v h| + |s_pos_part (-h) - v (-h)|) * ‖h‖ ^ (-(d : ℝ) - α)
  have hcurv_neg : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦
        |s_pos_part (-h) - v (-h)| * ‖h‖ ^ (-(d : ℝ) - α)) B volume ∧
      ∫ h in B, |s_pos_part (-h) - v (-h)| * ‖h‖ ^ (-(d : ℝ) - α) =
        ∫ h in B, |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α) := by
    have hB_neg : ∀ h : EuclideanSpace ℝ (Fin d), (-h ∈ B) ↔ (h ∈ B) := fun h ↦ by
      simp [B, Metric.mem_ball, dist_zero_right]
    have hind_eq : (B.indicator (fun h : EuclideanSpace ℝ (Fin d) ↦
        |s_pos_part (-h) - v (-h)| * ‖h‖ ^ (-(d : ℝ) - α))) =
        fun h ↦ B.indicator
          (fun w ↦ |s_pos_part w - v w| * ‖w‖ ^ (-(d : ℝ) - α)) (-h) := by
      ext h
      by_cases hh : h ∈ B
      · rw [Set.indicator_of_mem hh, Set.indicator_of_mem ((hB_neg h).mpr hh), norm_neg]
      · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem (mt (hB_neg h).mp hh)]
    have h1 : Integrable (B.indicator (fun w : EuclideanSpace ℝ (Fin d) ↦
        |s_pos_part w - v w| * ‖w‖ ^ (-(d : ℝ) - α))) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hcurv_int
    have h2 : Integrable (B.indicator (fun h : EuclideanSpace ℝ (Fin d) ↦
        |s_pos_part (-h) - v (-h)| * ‖h‖ ^ (-(d : ℝ) - α))) volume := by
      rw [hind_eq]; exact h1.comp_neg
    refine ⟨(integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp h2, ?_⟩
    rw [← integral_indicator Metric.isOpen_ball.measurableSet,
      ← integral_indicator Metric.isOpen_ball.measurableSet, hind_eq]
    exact integral_neg_eq_self
      (B.indicator (fun w ↦ |s_pos_part w - v w| * ‖w‖ ^ (-(d : ℝ) - α))) volume
  have hg_curv_int : IntegrableOn g_curv B volume :=
    (hcurv_int.add hcurv_neg.1).congr_fun
      (fun h _ ↦ by dsimp only [g_curv, Pi.add_apply]; ring) Metric.isOpen_ball.measurableSet
  have hg_curv_le : ∫ h in B, g_curv h ≤
      K_reg1 * (s x) ^ (q + η - α) + K_reg2 * (s x) ^ (θ - α) := by
    have heq : ∫ h in B, g_curv h =
        (∫ h in B, |s_pos_part h - v h| * ‖h‖ ^ (-(d : ℝ) - α)) +
        (∫ h in B, |s_pos_part (-h) - v (-h)| * ‖h‖ ^ (-(d : ℝ) - α)) := by
      rw [← integral_add hcurv_int hcurv_neg.1]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun h _ ↦ by
        dsimp only [g_curv]; ring
    rw [heq, hcurv_neg.2]
    have h2c : 2 * ((q * (1 / 2 : ℝ) ^ (q - 1) * (24 * Λ₀) * C_ball_η * c₀ ^ (1 + η - α)) *
          (s x) ^ (q + η - α) +
        ((24 * Λ₀) ^ q * C_tail_θ * c₀ ^ (θ - α)) * (s x) ^ (θ - α)) =
        K_reg1 * (s x) ^ (q + η - α) + K_reg2 * (s x) ^ (θ - α) := by
      dsimp only [K_reg1, K_reg2]; ring
    linarith [hcurv_le]
  have hs_lip := lipschitzWith_tangentHeight (Q := Q) hn hη₀ hη_hi hΛ₀.le hε₀ hε₁ hσ
  have hs_step : ∀ z : EuclideanSpace ℝ (Fin d), |s (x + z) - s x| ≤ L_s * ‖z‖ := fun z ↦ by
    have h1 := hs_lip.dist_le_mul (x + z) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left,
      Real.coe_toNNReal (1 + 4 * Λ₀) (by linarith)] at h1
    exact h1
  have hfu_eq : ∀ h, fu h = ((min (max (s (x + h)) δ₀) H) ^ q +
      (min (max (s (x - h)) δ₀) H) ^ q - 2 * (s x) ^ q) *
      stableLikeRadialProfile β d α ψ ‖h‖ := fun h ↦ by dsimp only [fu]; rw [hux]; rfl
  have hgc_eq : ∀ h, g_curv h = (|(max (s (x + h)) 0) ^ q - v h| +
      |(max (s (x - h)) 0) ^ q - v (-h)|) * ‖h‖ ^ (-(d : ℝ) - α) := fun h ↦ by
    dsimp only [g_curv, s_pos_part]; rw [show x + -h = x - h by abel]
  have hK1 : K_reg1 ≤ C_err := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : K_reg2 ≤ C_err := (le_max_right _ _).trans (le_max_left _ _)
  have hKc : K_cap ≤ C_err := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hKcl : K_clip ≤ C_err :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hKf : K_far ≤ C_err := (le_max_right _ _).trans (le_max_right _ _)
  have h1_nn : 0 ≤ (s x) ^ (q + η - α) := Real.rpow_nonneg hs_pos.le _
  have h2_nn : 0 ≤ (s x) ^ (θ - α) := Real.rpow_nonneg hs_pos.le _
  -- Step 4: Lower and upper bounds on `∫ h, fu h`.
  have hlower : L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) -
      C_err * ((s x) ^ (q + η - α) + (s x) ^ (θ - α) + H ^ (q - α) + 1) ≤ ∫ h, fu h := by
    have hball_lo := clampedTangentRpow_cap_lower_on_ball hadm hq₀ hLs_pos hδ₀ hδH hH_pos
      htail_q hs_lo hs_hi hv0 hs_step hfu_eq (fun _ ↦ rfl) hgc_eq hi₀.integrableOn
      hv_int.integrableOn hg_curv_int
    have h3_nn : 0 ≤ H ^ (q - α) := Real.rpow_nonneg hH_pos.le _
    have ha := mul_le_mul_of_nonneg_right hK1 h1_nn
    have hb := mul_le_mul_of_nonneg_right hK2 h2_nn
    have hc := mul_le_mul_of_nonneg_right hKc h3_nn
    linarith [hdiff_split, (abs_le.mp hfar_diff).1, hball_lo, hg_curv_le, hv_eval]
  have hupper : 2 * δ₀ ≤ s x → ∫ h, fu h ≤
      L ^ α * sliceConst d α * oneDimFractionalConst α q * (s x) ^ (q - α) +
        C_err * ((s x) ^ (q + η - α) + (s x) ^ (θ - α) + δ₀ ^ q * (s x) ^ (-α) + 1) := by
    intro h2δ
    have hball_hi := clampedTangentRpow_clip_upper_on_ball hadm hq₀ hLs_pos hδ₀ hδH
      htail0 hs_pos h2δ hs_hi hv0 hs_step hfu_eq (fun _ ↦ rfl) hgc_eq hi₀.integrableOn
      hv_int.integrableOn hg_curv_int
    have h3_nn : 0 ≤ δ₀ ^ q * (s x) ^ (-α) := by positivity
    have ha := mul_le_mul_of_nonneg_right hK1 h1_nn
    have hb := mul_le_mul_of_nonneg_right hK2 h2_nn
    have hc := mul_le_mul_of_nonneg_right hKcl h3_nn
    linarith [hdiff_split, (abs_le.mp hfar_diff).2, hball_hi, hg_curv_le, hv_eval]
  exact ⟨hi₀, hi₁, hlower, hupper, hdrift_bd⟩

end TangentRpowGenerator

end ProbabilityTheory

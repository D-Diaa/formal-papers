module

public import PaperLib.Analysis.RotationalWaterWaves.StripCompactness
public import PaperLib.Analysis.RotationalWaterWaves.HurStripElliptic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dubreil–Jacotin Difference Operator, Supercritical Positivity, and Far-Field Jet Convergence

This module establishes the nonlinear elliptic comparison and far-field convergence pillars of
Hur's asymptotics theorem for rotational solitary water waves on the unit strip
$\overline{S} = \mathbb{R} \times [0, 1]$:

- Exact linear non-divergence elliptic operator for the height difference $v = h - H(\cdot; s)$
  between any Dubreil–Jacotin height solution $h$ and any admissible laminar shear profile
  $H(\cdot; s)$, together with uniform ellipticity, coefficient, trace, and drift bounds;
- Global supercritical positivity $h(q, p) \ge H(p; s)$ on $\overline{S}$ whenever $I(s) < 1$
  and $R(s) = r$;
- Strict positivity $h(q, p) > H(p; s)$ on $\mathbb{R} \times (0, 1]$ and strict bottom Hopf
  slope $h_p(q, 0) > H_p(0; s)$ for every nontrivial solution $h \not\equiv H(\cdot; s)$;
- Uniform $C^2$ convergence of the full $2$-jet $(h, h_q, h_p, h_{qq}, h_{qp}, h_{pp})$ to the
  laminar $2$-jet as $q \to +\infty$ whenever $h(q, 1) \to d(s)$.

## Main declarations

- `WaterWave.djDiffA11`, `WaterWave.djDiffA12`, `WaterWave.djDiffA22`, `WaterWave.djDiffB1`,
  `WaterWave.djDiffB2`, `WaterWave.stripEllipticOp_djDiff_eq_zero`,
  `WaterWave.djDiff_elliptic_bounds`: exact non-divergence elliptic equation and uniform bounds
  for $h - H(\cdot; s)$.
- `WaterWave.laminarHeightProfile_le_of_isDubreilJacotinHeightSolution`,
  `WaterWave.laminarHeightProfile_lt_of_ne`, `WaterWave.tendsto_stripJet_laminar_atTop`:
  global positivity, strict positivity / Hopf slope, and uniform $C^2$ convergence at $+\infty$.
-/

@[expose] public section

namespace WaterWave

open Filter MeasureTheory Metric Set Topology intervalIntegral

/-! ### Exact Dubreil–Jacotin difference elliptic operator -/

section DJDifferenceOperator

/-- Principal coefficient $a_{11} \equiv 1$ of the Dubreil–Jacotin difference operator. -/
def djDiffA11 (_ _ : ℝ) : ℝ := 1

/-- Cross principal coefficient $a_{12} = -h_q / h_p$ of the Dubreil–Jacotin difference operator. -/
noncomputable def djDiffA12 (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(stripDerivQ h q p / stripDerivP h q p)

/-- Vertical principal coefficient $a_{22} = (1 + h_q^2) / h_p^2$ of the Dubreil–Jacotin
difference operator. -/
noncomputable def djDiffA22 (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  (1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2

/-- Horizontal drift coefficient $b_1 = (h_q / h_p^2) \omega(p) H_p(p; s)^3$ of the
Dubreil–Jacotin difference operator. -/
noncomputable def djDiffB1 (ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  stripDerivQ h q p / stripDerivP h q p ^ 2 *
    (ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3)

/-- Vertical drift coefficient
$b_2 = -\omega(p) \bigl(1 + (h_p + H_p(p; s)) H_p(p; s) / h_p^2\bigr)$ of the Dubreil–Jacotin
difference operator. -/
noncomputable def djDiffB2 (ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(ω p * (1 + (stripDerivP h q p + laminarDerivProfile (vorticityPrimitive ω) s p) *
    laminarDerivProfile (vorticityPrimitive ω) s p / stripDerivP h q p ^ 2))

@[simp]
theorem djDiffA11_apply (q p : ℝ) : djDiffA11 q p = 1 := rfl

@[simp]
theorem djDiffA12_apply (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDiffA12 h q p = -(stripDerivQ h q p / stripDerivP h q p) := rfl

@[simp]
theorem djDiffA22_apply (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDiffA22 h q p = (1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2 := rfl

@[simp]
theorem djDiffB1_apply (ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDiffB1 ω s h q p = stripDerivQ h q p / stripDerivP h q p ^ 2 *
      (ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3) := rfl

@[simp]
theorem djDiffB2_apply (ω : ℝ → ℝ) (s : ℝ) (h : ℝ → ℝ → ℝ) (q p : ℝ) :
    djDiffB2 ω s h q p =
      -(ω p * (1 + (stripDerivP h q p + laminarDerivProfile (vorticityPrimitive ω) s p) *
        laminarDerivProfile (vorticityPrimitive ω) s p / stripDerivP h q p ^ 2)) := rfl

/-- Exact non-divergence elliptic PDE for the difference $v = h - H(\cdot; s)$ between a
Dubreil–Jacotin height solution $h$ and any admissible laminar profile $H(\cdot; s)$ on the open
unit strip $S = \mathbb{R} \times (0, 1)$. -/
theorem stripEllipticOp_djDiff_eq_zero {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) {q p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    stripEllipticOp djDiffA11 (djDiffA12 h) (djDiffA22 h) (djDiffB1 ω s h) (djDiffB2 ω s h)
      (fun q' p' ↦ h q' p' - laminarStripHeight (vorticityPrimitive ω) s q' p') q p = 0 := by
  set Ω := vorticityPrimitive ω
  have hp_Icc : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  have hcd_h := hh.memStripC2Holder.contDiffOn
  have hcd_H := (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  have hlin := stripEllipticOp_add_smul (a₁₁ := djDiffA11) (a₁₂ := djDiffA12 h)
    (a₂₂ := djDiffA22 h) (b₁ := djDiffB1 ω s h) (b₂ := djDiffB2 ω s h) (-1) hcd_h hcd_H
    (q := q) hp
  have hfun : (fun q' p' ↦ h q' p' + -1 * laminarStripHeight Ω s q' p') =
      fun q' p' ↦ h q' p' - laminarStripHeight Ω s q' p' := by ext q' p'; ring
  rw [hfun] at hlin
  rw [hlin, stripEllipticOp_apply, stripEllipticOp_apply,
    stripDerivQ_laminarStripHeight, stripDerivP_laminarStripHeight hΩ hs q hp_Icc,
    stripDerivQQ_laminarStripHeight, stripDerivQP_laminarStripHeight,
    stripDerivPP_laminarStripHeight hω_cont hs q hp_Icc]
  have hpde := hh.pde_closed hω_cont (q := q) hp_Icc
  rw [dubreilJacotinOp_apply] at hpde
  have hhp_ne : stripDerivP h q p ≠ 0 := hh.stripDerivP_ne_zero hp_Icc
  dsimp only [djDiffA11, djDiffA12, djDiffA22, djDiffB1, djDiffB2]
  have halg : ∀ hq hpv hqq hqp hpp H w : ℝ, hpv ≠ 0 →
      (1 * hqq + 2 * -(hq / hpv) * hqp + (1 + hq ^ 2) / hpv ^ 2 * hpp +
        hq / hpv ^ 2 * (w * H ^ 3) * hq +
        -(w * (1 + (hpv + H) * H / hpv ^ 2)) * hpv) +
      -1 * (1 * 0 + 2 * -(hq / hpv) * 0 + (1 + hq ^ 2) / hpv ^ 2 * (w * H ^ 3) +
        hq / hpv ^ 2 * (w * H ^ 3) * 0 +
        -(w * (1 + (hpv + H) * H / hpv ^ 2)) * H) =
      (1 + hq ^ 2) / hpv ^ 2 * hpp - 2 * (hq / hpv) * hqp + hqq - w * hpv :=
    fun hq hpv hqq hqp hpp H w hne ↦ by field_simp [hne]; ring
  rw [halg (stripDerivQ h q p) (stripDerivP h q p) (stripDerivQQ h q p) (stripDerivQP h q p)
    (stripDerivPP h q p) (laminarDerivProfile Ω s p) (ω p) hhp_ne, hpde]

/-- Uniform ellipticity, principal-entry, trace, and drift bounds for the Dubreil–Jacotin
difference coefficients `(djDiffA11, djDiffA12, djDiffA22, djDiffB1, djDiffB2)` on $\overline{S}$.
-/
theorem djDiff_elliptic_bounds {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s) {h : ℝ → ℝ → ℝ}
    (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∃ lam Λ β : ℝ, 0 < lam ∧ 0 ≤ Λ ∧ 0 ≤ β ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, ∀ ξ₁ ξ₂ : ℝ,
        lam * (ξ₁ ^ 2 + ξ₂ ^ 2) ≤
          djDiffA11 q p * ξ₁ ^ 2 + 2 * djDiffA12 h q p * ξ₁ * ξ₂ + djDiffA22 h q p * ξ₂ ^ 2) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1,
        |djDiffA11 q p| ≤ Λ ∧ |djDiffA12 h q p| ≤ Λ ∧ djDiffA11 q p + djDiffA22 h q p ≤ Λ) ∧
      (∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, |djDiffB1 ω s h q p| ≤ β ∧ |djDiffB2 ω s h q p| ≤ β) := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨B, _, hB, _, hbdd, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  obtain ⟨Mω, hMω, hbω⟩ := hω.exists_abs_le
  obtain ⟨pmax, hpmax, hHp_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuousOn_laminarDerivProfile hΩ hs)
  let MH : ℝ := laminarDerivProfile Ω s pmax
  have hMH_pos : 0 < MH := laminarDerivProfile_pos (hs.radicand_pos hpmax)
  let M : ℝ := B / δ
  let c : ℝ := 1 / (B + 1) ^ 2
  have hc_pos : 0 < c := by positivity
  let lam : ℝ := c / (c + M ^ 2 + 1)
  have hlam_pos : 0 < lam := by positivity
  let Λ : ℝ := max (1 + (1 + B ^ 2) / δ ^ 2) M
  let β₁ : ℝ := (B / δ ^ 2) * (Mω * MH ^ 3)
  let β₂ : ℝ := Mω * (1 + (B + MH) * MH / δ ^ 2)
  let β : ℝ := max β₁ β₂
  have hΛ_nn : 0 ≤ Λ := le_trans (by positivity : (0 : ℝ) ≤ 1 + (1 + B ^ 2) / δ ^ 2)
    (le_max_left _ _)
  have hβ_nn : 0 ≤ β := le_trans (by positivity : 0 ≤ β₁) (le_max_left _ _)
  refine ⟨lam, Λ, β, hlam_pos, hΛ_nn, hβ_nn, fun q p hp ξ₁ ξ₂ ↦ ?_, fun q p hp ↦ ?_,
    fun q p hp ↦ ?_⟩
  · have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
    have hhp_pos : 0 < stripDerivP h q p := hδ.trans_le hhp_ge
    have hhp_le : stripDerivP h q p ≤ B :=
      (le_abs_self _).trans (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
    have hhq_le : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
    let α : ℝ := stripDerivQ h q p / stripDerivP h q p
    have hα_le : |α| ≤ M := by
      dsimp only [α, M]
      rw [abs_div, abs_of_pos hhp_pos]
      exact div_le_div₀ hB hhq_le hδ hhp_ge
    have hα_sq : α ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs α, abs_nonneg α, show 0 ≤ M by positivity]
    have hinv_ge : c ≤ 1 / stripDerivP h q p ^ 2 := by
      dsimp only [c]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hhp_pos) (by nlinarith)
    have hquad : djDiffA11 q p * ξ₁ ^ 2 + 2 * djDiffA12 h q p * ξ₁ * ξ₂ +
        djDiffA22 h q p * ξ₂ ^ 2 = (ξ₁ - α * ξ₂) ^ 2 + (1 / stripDerivP h q p ^ 2) * ξ₂ ^ 2 := by
      dsimp only [djDiffA11, djDiffA12, djDiffA22, α]
      field_simp [hhp_pos.ne']; ring
    rw [hquad]
    have hden_pos : 0 < c + M ^ 2 + 1 := by positivity
    have h1mlam : 1 - lam = (M ^ 2 + 1) / (c + M ^ 2 + 1) := by
      dsimp only [lam]; field_simp [hden_pos.ne']; ring
    have hcs : (1 - lam) * ((ξ₁ - α * ξ₂) ^ 2 - lam * ξ₁ ^ 2) + lam * α ^ 2 * ξ₂ ^ 2 =
        ((1 - lam) * ξ₁ - α * ξ₂) ^ 2 := by ring
    have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam]; positivity
    have hcs_ge : lam * ξ₁ ^ 2 - (lam / (1 - lam)) * α ^ 2 * ξ₂ ^ 2 ≤ (ξ₁ - α * ξ₂) ^ 2 := by
      have hsq : 0 ≤ ((1 - lam) * ξ₁ - α * ξ₂) ^ 2 := sq_nonneg _
      have h1 : 0 ≤ (1 - lam) * ((ξ₁ - α * ξ₂) ^ 2 - lam * ξ₁ ^ 2) + lam * α ^ 2 * ξ₂ ^ 2 := by
        linarith
      have h2 := div_nonneg h1 h1mlam_pos.le
      rw [add_div, mul_div_cancel_left₀ _ h1mlam_pos.ne'] at h2
      have h3 : lam * α ^ 2 * ξ₂ ^ 2 / (1 - lam) = (lam / (1 - lam)) * α ^ 2 * ξ₂ ^ 2 := by ring
      linarith
    have hratio : lam / (1 - lam) = c / (M ^ 2 + 1) := by
      rw [h1mlam]; dsimp only [lam]; field_simp [hden_pos.ne', (by positivity : M ^ 2 + 1 ≠ 0)]
    have hcoef2 : lam ≤ c - (lam / (1 - lam)) * α ^ 2 := by
      rw [hratio]
      have h1 : c / (M ^ 2 + 1) * α ^ 2 ≤ c / (M ^ 2 + 1) * M ^ 2 :=
        mul_le_mul_of_nonneg_left hα_sq (by positivity)
      have h2 : c - c / (M ^ 2 + 1) * M ^ 2 = c / (M ^ 2 + 1) := by
        field_simp [(by positivity : M ^ 2 + 1 ≠ 0)]; ring
      have h3 : lam ≤ c / (M ^ 2 + 1) := by
        dsimp only [lam]
        exact div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hinv_ge (sq_nonneg ξ₂),
      mul_le_mul_of_nonneg_right hcoef2 (sq_nonneg ξ₂)]
  · have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
    have hhp_pos : 0 < stripDerivP h q p := hδ.trans_le hhp_ge
    have hhq_le : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
    have hhq_sq : stripDerivQ h q p ^ 2 ≤ B ^ 2 := by
      nlinarith [sq_abs (stripDerivQ h q p), abs_nonneg (stripDerivQ h q p)]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [djDiffA11, Λ]; rw [abs_one]
      exact le_trans (by linarith [show (0 : ℝ) ≤ (1 + B ^ 2) / δ ^ 2 by positivity])
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      dsimp only [djDiffA12, M]
      rw [abs_neg, abs_div, abs_of_pos hhp_pos]
      exact div_le_div₀ hB hhq_le hδ hhp_ge
    · refine le_trans ?_ (le_max_left _ _)
      dsimp only [djDiffA11, djDiffA22]
      have hdiv : (1 + stripDerivQ h q p ^ 2) / stripDerivP h q p ^ 2 ≤ (1 + B ^ 2) / δ ^ 2 :=
        div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hδ) (by nlinarith)
      linarith
  · have hhp_ge : δ ≤ stripDerivP h q p := hδ_le (q, p) ⟨mem_univ _, hp⟩
    have hhp_pos : 0 < stripDerivP h q p := hδ.trans_le hhp_ge
    have hhp_le : stripDerivP h q p ≤ B :=
      (le_abs_self _).trans (hbdd (q, p) ⟨mem_univ _, hp⟩).2.2.1
    have hhq_le : |stripDerivQ h q p| ≤ B := (hbdd (q, p) ⟨mem_univ _, hp⟩).2.1
    have hHp_pos : 0 < laminarDerivProfile Ω s p := laminarDerivProfile_pos (hs.radicand_pos hp)
    have hHp_le : laminarDerivProfile Ω s p ≤ MH := hHp_max hp
    have hw_le : |ω p| ≤ Mω := hbω p hp
    constructor
    · refine le_trans ?_ (le_max_left β₁ β₂)
      dsimp only [djDiffB1, β₁]
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hhp_pos), abs_mul,
        abs_of_pos (pow_pos hHp_pos 3)]
      have h1 : |stripDerivQ h q p| / stripDerivP h q p ^ 2 ≤ B / δ ^ 2 :=
        div_le_div₀ hB hhq_le (sq_pos_of_pos hδ) (by nlinarith)
      have h2 : |ω p| * laminarDerivProfile Ω s p ^ 3 ≤ Mω * MH ^ 3 :=
        mul_le_mul hw_le (pow_le_pow_left₀ hHp_pos.le hHp_le 3) (by positivity) hMω
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    · refine le_trans ?_ (le_max_right β₁ β₂)
      dsimp only [djDiffB2, β₂]
      rw [abs_neg, abs_mul, abs_of_pos (by positivity :
        0 < 1 + (stripDerivP h q p + laminarDerivProfile Ω s p) *
          laminarDerivProfile Ω s p / stripDerivP h q p ^ 2)]
      have hnum : (stripDerivP h q p + laminarDerivProfile Ω s p) * laminarDerivProfile Ω s p ≤
          (B + MH) * MH :=
        mul_le_mul (add_le_add hhp_le hHp_le) hHp_le hHp_pos.le (by positivity)
      have hdiv : (stripDerivP h q p + laminarDerivProfile Ω s p) * laminarDerivProfile Ω s p /
          stripDerivP h q p ^ 2 ≤ (B + MH) * MH / δ ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hδ) (by nlinarith)
      exact mul_le_mul hw_le (by linarith) (by positivity) hMω

end DJDifferenceOperator

/-! ### Global supercritical positivity, strict positivity, and far-field jet convergence -/

section PositivityAndFarField

private lemma exists_laminarDepth_lt {Ω : ℝ → ℝ} (hΩ : ContinuousOn Ω (Icc (0 : ℝ) 1))
    {s d : ℝ} (hs : IsAdmissibleLaminarSpeed Ω s) (hd : 0 < d) :
    ∃ sHi : ℝ, s < sHi ∧ IsAdmissibleLaminarSpeed Ω sHi ∧ laminarDepth Ω sHi < d := by
  obtain ⟨pmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) hΩ
  let MΩ : ℝ := max (Ω pmax) 0
  let sHi : ℝ := max (s + 1) (Real.sqrt (2 * MΩ + (2 / d) ^ 2) + 1)
  have hs_lt : s < sHi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hsHi_adm : IsAdmissibleLaminarSpeed Ω sHi := hs.of_le hs_lt.le
  refine ⟨sHi, hs_lt, hsHi_adm, ?_⟩
  have hsHi_sq : 2 * MΩ + (2 / d) ^ 2 < sHi ^ 2 := by
    have h1 : Real.sqrt (2 * MΩ + (2 / d) ^ 2) < sHi :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h2 : 0 ≤ Real.sqrt (2 * MΩ + (2 / d) ^ 2) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 2 * MΩ + (2 / d) ^ 2)
    nlinarith
  have hHp_lt : ∀ p ∈ Icc (0 : ℝ) 1, laminarDerivProfile Ω sHi p < d / 2 := by
    intro p hp
    have hrad_gt : (2 / d) ^ 2 < laminarRadicand Ω sHi p := by
      rw [laminarRadicand_apply]
      have hΩp : Ω p ≤ MΩ := (hmax hp).trans (le_max_left _ _)
      linarith
    have hsqrt_gt : 2 / d < Real.sqrt (laminarRadicand Ω sHi p) := by
      have h1 : Real.sqrt ((2 / d) ^ 2) = 2 / d := Real.sqrt_sq (by positivity)
      rw [← h1]
      exact Real.sqrt_lt_sqrt (by positivity) hrad_gt
    rw [laminarDerivProfile_apply]
    have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 2 / d) hsqrt_gt
    simpa [inv_div] using hinv
  rw [laminarDepth_apply, laminarHeightProfile_apply]
  have hle : (∫ p in (0 : ℝ)..1, laminarDerivProfile Ω sHi p) ≤ ∫ _ in (0 : ℝ)..1, (d / 2) :=
    intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_laminarDerivProfile hΩ hsHi_adm).intervalIntegrable_of_Icc zero_le_one)
      intervalIntegrable_const fun p hp ↦ (hHp_lt p hp).le
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
  linarith

private lemma stripDerivP_one_nonpos_of_nonneg_of_zero {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) closedUnitStrip) {q : ℝ}
    (hnn : ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ u q p) (hz : u q 1 = 0) :
    stripDerivP u q 1 ≤ 0 := by
  have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hu (q := q)
    (right_mem_Icc.mpr zero_le_one)
  rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hu (right_mem_Icc.mpr zero_le_one)] at hd
  have hslope0 : Tendsto (slope (fun p' ↦ u q p') 1)
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (stripDerivP u q 1)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 1 fun p hp ↦ ⟨Ioo_subset_Icc_self hp, ne_of_lt hp.2⟩)
  have hslope : Tendsto (fun p ↦ (u q p - u q 1) / (p - 1))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 (stripDerivP u q 1)) :=
    hslope0.congr fun p ↦ by rw [slope_def_field]
  have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.mpr zero_le_one)
  exact le_of_tendsto hslope (Filter.mem_of_superset self_mem_nhdsWithin fun p hp ↦ by
    change (u q p - u q 1) / (p - 1) ≤ 0
    rw [hz, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos (hnn p (Ioo_subset_Icc_self hp)) (by linarith [hp.2]))

/-- **Global supercritical positivity**: every classical Dubreil–Jacotin height solution $h$ with
supercritical laminar parameters ($I(s) < 1$, $R(s) = r$) lies everywhere above the laminar
profile, $h(q, p) \ge H(p; s)$ on $\overline{S}$. -/
theorem laminarHeightProfile_le_of_isDubreilJacotinHeightSolution {γ : ℝ} {ω : ℝ → ℝ}
    (hω : IsStripHolderVorticity γ ω) {r s : ℝ}
    (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h) :
    ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p ≤ h q p := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  obtain ⟨δ, hδ, hδ_le⟩ := hh.exists_pos_le_stripDerivP
  have htop_ge_δ : ∀ q : ℝ, δ ≤ h q 1 := by
    intro q
    have hcd1 := hh.memStripC2Holder.contDiffOn.of_le one_le_two
    have hint := integral_eq_sub_of_hasDerivWithinAt_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
      (f := h q) (f' := stripDerivP h q)
      (fun p hp ↦ by
        have hd := hasDerivWithinAt_stripDerivP_of_contDiffOn_one hcd1 (q := q) hp
        rwa [← stripDerivP_eq_fderivWithin_of_contDiffOn_one hcd1 hp] at hd)
      (hh.continuousOn_slice_jet q).2.2
    rw [hh.bot_zero q, sub_zero] at hint
    have hge : (∫ _ in (0 : ℝ)..1, δ) ≤ ∫ p in (0 : ℝ)..1, stripDerivP h q p :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        ((hh.continuousOn_slice_jet q).2.2.intervalIntegrable_of_Icc zero_le_one)
        fun p hp ↦ hδ_le (q, p) ⟨mem_univ _, hp⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, hint] at hge
    exact hge
  let S_top : Set ℝ := Set.range fun q : ℝ ↦ h q 1
  have hS_ne : S_top.Nonempty := ⟨h 0 1, 0, rfl⟩
  have hS_bdd : BddBelow S_top := ⟨δ, by rintro _ ⟨q, rfl⟩; exact htop_ge_δ q⟩
  let dInf : ℝ := sInf S_top
  have hdInf_pos : 0 < dInf := hδ.trans_le (le_csInf hS_ne fun _ ⟨q, hq⟩ ↦ hq ▸ htop_ge_δ q)
  have hd_le_dInf : laminarDepth Ω s ≤ dInf := by
    by_contra hlt
    push Not at hlt
    obtain ⟨sHi, hs_lt_Hi, _, hHi_lt⟩ := exists_laminarDepth_lt hΩ hs hdInf_pos
    have hd_cont : ContinuousOn (laminarDepth Ω) (Icc s sHi) := fun s' hs' ↦
      (hasDerivAt_laminarDepth hΩ (hs.of_le hs'.1)).continuousAt.continuousWithinAt
    have hmem_ivt : dInf ∈ Icc (laminarDepth Ω sHi) (laminarDepth Ω s) := ⟨hHi_lt.le, hlt.le⟩
    obtain ⟨sTilde, hsTilde_mem, hsTilde_eq⟩ :=
      intermediate_value_Icc' hs_lt_Hi.le hd_cont hmem_ivt
    have hsTilde_adm : IsAdmissibleLaminarSpeed Ω sTilde := hs.of_le hsTilde_mem.1
    have hs_lt_Tilde : s < sTilde := lt_of_le_of_ne hsTilde_mem.1 fun heq ↦ by
      rw [← heq] at hsTilde_eq; linarith
    have hR_lt : r < laminarBernoulli Ω sTilde := by
      rw [← hbern]
      refine laminarBernoulli_strictMonoOn_of_dispersion_lt_one hΩ (convex_Icc s sTilde)
        (fun s' hs' ↦ hs.of_le hs'.1) (fun s' hs' ↦ ?_)
        (left_mem_Icc.mpr hs_lt_Tilde.le) (right_mem_Icc.mpr hs_lt_Tilde.le) hs_lt_Tilde
      rw [interior_Icc] at hs'
      exact (laminarDispersionIntegral_strictAnti hΩ hs hs'.1).trans hdisp
    have hex_q : ∀ n : ℕ, ∃ q : ℝ, h q 1 < dInf + 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨y, ⟨q, rfl⟩, hy⟩ := Real.lt_sInf_add_pos hS_ne (by positivity :
        0 < (1 : ℝ) / ((n : ℝ) + 1))
      exact ⟨q, hy⟩
    choose qSeq hqSeq using hex_q
    obtain ⟨hLim, φ, hφ, hhLim_mem, hconv⟩ :=
      exists_stripTranslateLimit_subseq hh.memStripC2Holder qSeq
    have hlim_rel : IsStripTranslateLimit γ h hLim := ⟨qSeq ∘ φ, hhLim_mem, hconv⟩
    have hhLim_sol : IsDubreilJacotinHeightSolution γ ω r hLim :=
      hh.of_isStripTranslateLimit hlim_rel
    have htop_lim_ge : ∀ q : ℝ, dInf ≤ hLim q 1 := by
      intro q
      have hconv_q : Tendsto (fun n ↦ h (q + qSeq (φ n)) 1) atTop (𝓝 (hLim q 1)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hconv {(q, 1)} isCompact_singleton
          (singleton_subset_iff.mpr ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩)
          (γ / 2)
          ⟨half_pos hh.memStripC2Holder.gamma_pos, half_lt_self hh.memStripC2Holder.gamma_pos⟩
          (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := ((hN n hn).1 (q, 1) (mem_singleton _)).1
        rw [horizShift_apply] at h1
        rw [Real.dist_eq]; linarith
      exact ge_of_tendsto hconv_q (Eventually.of_forall fun n ↦ csInf_le hS_bdd ⟨_, rfl⟩)
    have htop_lim_zero : hLim 0 1 = dInf := by
      have hconv_0 : Tendsto (fun n ↦ h (qSeq (φ n)) 1) atTop (𝓝 (hLim 0 1)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hconv {(0, 1)} isCompact_singleton
          (singleton_subset_iff.mpr ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩)
          (γ / 2)
          ⟨half_pos hh.memStripC2Holder.gamma_pos, half_lt_self hh.memStripC2Holder.gamma_pos⟩
          (ε / 2) (half_pos hε)
        refine ⟨N, fun n hn ↦ ?_⟩
        have h1 := ((hN n hn).1 (0, 1) (mem_singleton _)).1
        rw [horizShift_apply, zero_add] at h1
        rw [Real.dist_eq]; linarith
      have htend_dInf : Tendsto (fun n ↦ h (qSeq (φ n)) 1) atTop (𝓝 dInf) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun n ↦ csInf_le hS_bdd ⟨_, rfl⟩) (fun n ↦ (hqSeq (φ n)).le)
        have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
        simpa using tendsto_const_nhds.add hinv
      exact tendsto_nhds_unique hconv_0 htend_dInf
    let v : ℝ → ℝ → ℝ := fun q p ↦ hLim q p - laminarStripHeight Ω sTilde q p
    have hv_cd : ContDiffOn ℝ 2 (Function.uncurry v) closedUnitStrip :=
      hhLim_sol.memStripC2Holder.contDiffOn.sub
        (memStripC2Holder_laminarStripHeight hω hsTilde_adm).contDiffOn
    obtain ⟨lam, Λ, β, hlam, _, _, hell, ha_bdd, hb⟩ :=
      djDiff_elliptic_bounds hω hsTilde_adm hhLim_sol
    obtain ⟨B₁, _, _, _, hbdd₁, _⟩ := hhLim_sol.memStripC2Holder.exists_common_bounds
    obtain ⟨B₂, _, _, _, hbdd₂, _⟩ :=
      (memStripC2Holder_laminarStripHeight hω hsTilde_adm).exists_common_bounds
    have hv_nonneg : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ v q p := fun q p hp ↦
      strip_nonneg_of_elliptic_le_zero (Λ := Λ) (β := β) (M := B₁ + B₂) hlam hv_cd
        (fun q' p' hp' ↦ by
          have h1 := (abs_le.mp (hbdd₁ (q', p') ⟨mem_univ _, hp'⟩).1).1
          have h2 := (abs_le.mp (hbdd₂ (q', p') ⟨mem_univ _, hp'⟩).1).2
          dsimp only [v]; linarith)
        (fun q' p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
        (fun q' p' hp' ↦
          ⟨(ha_bdd q' p' (Ioo_subset_Icc_self hp')).1,
            (ha_bdd q' p' (Ioo_subset_Icc_self hp')).2.1⟩)
        (fun q' p' hp' ↦ hb q' p' (Ioo_subset_Icc_self hp'))
        (fun q' p' hp' ↦ (stripEllipticOp_djDiff_eq_zero hω hsTilde_adm hhLim_sol hp').le)
        (fun q' ↦ by
          dsimp only [v]
          rw [hhLim_sol.bot_zero q', laminarStripHeight_apply, laminarHeightProfile_zero, sub_self])
        (fun q' ↦ by
          dsimp only [v]; rw [laminarStripHeight_apply, ← laminarDepth_apply, hsTilde_eq]
          linarith [htop_lim_ge q']) hp
    have hv_dp_le : stripDerivP v 0 1 ≤ 0 :=
      stripDerivP_one_nonpos_of_nonneg_of_zero (hv_cd.of_le one_le_two) (hv_nonneg 0)
        (by dsimp only [v]; rw [laminarStripHeight_apply, ← laminarDepth_apply, hsTilde_eq,
          htop_lim_zero, sub_self])
    have hhp_le : stripDerivP hLim 0 1 ≤ laminarDerivProfile Ω sTilde 1 := by
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
        (hhLim_sol.memStripC2Holder.contDiffOn.of_le one_le_two) (q := 0) hp1
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
        (hhLim_sol.memStripC2Holder.contDiffOn.of_le one_le_two) hp1] at h1
      have h2 := hasDerivWithinAt_laminarHeightProfile hΩ hsTilde_adm hp1
      have hv_eq : stripDerivP v 0 1 = stripDerivP hLim 0 1 - laminarDerivProfile Ω sTilde 1 :=
        (h1.sub h2).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 hp1)
      linarith
    have htop0 := hhLim_sol.top_bernoulli 0
    have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
    have hhp_pos : 0 < stripDerivP hLim 0 1 := hhLim_sol.stripDerivP_pos hp1
    have hHp_pos : 0 < laminarDerivProfile Ω sTilde 1 :=
      laminarDerivProfile_pos (hsTilde_adm.radicand_pos hp1)
    have hkin_ge : 1 / (2 * laminarDerivProfile Ω sTilde 1 ^ 2) ≤
        (1 + stripDerivQ hLim 0 1 ^ 2) / (2 * stripDerivP hLim 0 1 ^ 2) := by
      have h1 : 1 / (2 * laminarDerivProfile Ω sTilde 1 ^ 2) ≤
          1 / (2 * stripDerivP hLim 0 1 ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : 1 / (2 * stripDerivP hLim 0 1 ^ 2) ≤
          (1 + stripDerivQ hLim 0 1 ^ 2) / (2 * stripDerivP hLim 0 1 ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (stripDerivQ hLim 0 1)]) (by positivity)
      exact h1.trans h2
    have hkin_eq : 1 / (2 * laminarDerivProfile Ω sTilde 1 ^ 2) = sTilde ^ 2 / 2 - Ω 1 := by
      have hi := interior_bernoulli_laminarDerivProfile (hsTilde_adm.radicand_pos hp1)
      linarith
    have hR_eq : laminarBernoulli Ω sTilde =
        1 / (2 * laminarDerivProfile Ω sTilde 1 ^ 2) + dInf := by
      rw [hkin_eq, laminarBernoulli_apply, hsTilde_eq]
    linarith [htop0, htop_lim_zero, hkin_ge, hR_eq, hR_lt]
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hh.memStripC2Holder.contDiffOn.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  obtain ⟨lam, Λ, β, hlam, _, _, hell, ha_bdd, hb⟩ := djDiff_elliptic_bounds hω hs hh
  obtain ⟨B₁, _, _, _, hbdd₁, _⟩ := hh.memStripC2Holder.exists_common_bounds
  obtain ⟨B₂, _, _, _, hbdd₂, _⟩ := (memStripC2Holder_laminarStripHeight hω hs).exists_common_bounds
  intro q p hp
  have hw_nn : 0 ≤ w q p := strip_nonneg_of_elliptic_le_zero (Λ := Λ) (β := β) (M := B₁ + B₂)
    hlam hw_cd
    (fun q' p' hp' ↦ by
      have h1 := (abs_le.mp (hbdd₁ (q', p') ⟨mem_univ _, hp'⟩).1).1
      have h2 := (abs_le.mp (hbdd₂ (q', p') ⟨mem_univ _, hp'⟩).1).2
      dsimp only [w]; linarith)
    (fun q' p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
    (fun q' p' hp' ↦
      ⟨(ha_bdd q' p' (Ioo_subset_Icc_self hp')).1, (ha_bdd q' p' (Ioo_subset_Icc_self hp')).2.1⟩)
    (fun q' p' hp' ↦ hb q' p' (Ioo_subset_Icc_self hp'))
    (fun q' p' hp' ↦ (stripEllipticOp_djDiff_eq_zero hω hs hh hp').le)
    (fun q' ↦ by
      dsimp only [w]
      rw [hh.bot_zero q', laminarStripHeight_apply, laminarHeightProfile_zero, sub_self])
    (fun q' ↦ by
      dsimp only [w]; rw [laminarStripHeight_apply, ← laminarDepth_apply]
      have hge : dInf ≤ h q' 1 := csInf_le hS_bdd ⟨q', rfl⟩
      linarith) hp
  dsimp only [w] at hw_nn; rw [laminarStripHeight_apply] at hw_nn; linarith

/-- **Strict positivity and strict bottom Hopf slope for nontrivial waves**: if $h \ge H(\cdot; s)$
on $\overline{S}$ and $h \not\equiv H(\cdot; s)$, then $h(q, p) > H(p; s)$ for all
$(q, p) \in \mathbb{R} \times (0, 1]$ and $h_p(q, 0) > H_p(0; s)$ for all $q \in \mathbb{R}$. -/
theorem laminarHeightProfile_lt_of_ne {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (hle : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p ≤ h q p)
    (hne : ∃ q₀ : ℝ, ∃ p₀ ∈ Icc (0 : ℝ) 1,
      h q₀ p₀ ≠ laminarHeightProfile (vorticityPrimitive ω) s p₀) :
    ∀ q : ℝ, (∀ p ∈ Ioc (0 : ℝ) 1, laminarHeightProfile (vorticityPrimitive ω) s p < h q p) ∧
      laminarDerivProfile (vorticityPrimitive ω) s 0 < stripDerivP h q 0 := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  let w : ℝ → ℝ → ℝ := fun q p ↦ h q p - laminarStripHeight Ω s q p
  have hw_cd : ContDiffOn ℝ 2 (Function.uncurry w) closedUnitStrip :=
    hh.memStripC2Holder.contDiffOn.sub (memStripC2Holder_laminarStripHeight hω hs).contDiffOn
  obtain ⟨lam, Λ, β, hlam, _, _, hell, ha_bdd, hb⟩ := djDiff_elliptic_bounds hω hs hh
  have hw_nn : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ w q p :=
    fun q p hp ↦ sub_nonneg.mpr (hle q p hp)
  have hw_int_pos : ∀ q : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, 0 < w q p := by
    intro q p hp
    rcases lt_or_eq_of_le (hw_nn q p (Ioo_subset_Icc_self hp)) with hpos | hzero
    · exact hpos
    · exfalso
      have hall := strip_strong_min_principle hp hlam hw_cd
        (fun q' p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
        (fun q' p' hp' ↦ (ha_bdd q' p' (Ioo_subset_Icc_self hp')).2.2)
        (fun q' p' hp' ↦ hb q' p' (Ioo_subset_Icc_self hp'))
        (fun q' p' hp' ↦ (stripEllipticOp_djDiff_eq_zero hω hs hh hp').le)
        hw_nn hzero.symm
      obtain ⟨q₀, p₀, hp₀, hne₀⟩ := hne
      have h0 := hall q₀ p₀ hp₀
      dsimp only [w] at h0; rw [laminarStripHeight_apply] at h0
      exact hne₀ (sub_eq_zero.mp h0)
  have hw_top_pos : ∀ q : ℝ, 0 < w q 1 := by
    intro q
    rcases lt_or_eq_of_le (hw_nn q 1 (right_mem_Icc.mpr zero_le_one)) with hpos | hzero
    · exact hpos
    · exfalso
      have hhopf : stripDerivP w q 1 < 0 := strip_hopf_top (q₁ := q - 1) (q₂ := q + 1)
        ⟨by linarith, by linarith⟩ hlam hw_cd
        (fun q' _ p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
        (fun q' _ p' hp' ↦ (ha_bdd q' p' (Ioo_subset_Icc_self hp')).2.2)
        (fun q' _ p' hp' ↦ hb q' p' (Ioo_subset_Icc_self hp'))
        (fun q' _ p' hp' ↦ (stripEllipticOp_djDiff_eq_zero hω hs hh hp').le)
        (fun q' _ p' hp' ↦ hw_int_pos q' p' hp') hzero.symm
      have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
      have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
        (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) hp1
      rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
        (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hp1] at h1
      have h2 := hasDerivWithinAt_laminarHeightProfile hΩ hs hp1
      have hwp : stripDerivP w q 1 = stripDerivP h q 1 - laminarDerivProfile Ω s 1 :=
        (h1.sub h2).derivWithin (uniqueDiffOn_Icc zero_lt_one 1 hp1)
      have hhp_lt : stripDerivP h q 1 < laminarDerivProfile Ω s 1 := by linarith
      have hhp_pos : 0 < stripDerivP h q 1 := hh.stripDerivP_pos hp1
      have hkin_lt : 1 / (2 * laminarDerivProfile Ω s 1 ^ 2) <
          (1 + stripDerivQ h q 1 ^ 2) / (2 * stripDerivP h q 1 ^ 2) := by
        have hlt1 : 1 / (2 * laminarDerivProfile Ω s 1 ^ 2) < 1 / (2 * stripDerivP h q 1 ^ 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
        have hle2 : 1 / (2 * stripDerivP h q 1 ^ 2) ≤
            (1 + stripDerivQ h q 1 ^ 2) / (2 * stripDerivP h q 1 ^ 2) :=
          div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (stripDerivQ h q 1)]) (by positivity)
        exact hlt1.trans_le hle2
      have hkin_eq : 1 / (2 * laminarDerivProfile Ω s 1 ^ 2) = s ^ 2 / 2 - Ω 1 := by
        linarith [interior_bernoulli_laminarDerivProfile (hs.radicand_pos hp1)]
      have htop_eq : h q 1 = laminarDepth Ω s := by
        have h0 := hzero.symm; dsimp only [w] at h0
        rw [laminarStripHeight_apply, ← laminarDepth_apply] at h0; linarith
      have htop_b := hh.top_bernoulli q
      rw [← hbern, laminarBernoulli_apply] at htop_b
      linarith
  intro q
  constructor
  · intro p hp
    rcases eq_or_lt_of_le hp.2 with rfl | hplt
    · have hpos := hw_top_pos q; dsimp only [w] at hpos
      rw [laminarStripHeight_apply] at hpos; linarith
    · have hpos := hw_int_pos q p ⟨hp.1, hplt⟩; dsimp only [w] at hpos
      rw [laminarStripHeight_apply] at hpos; linarith
  · have hhopf : 0 < stripDerivP w q 0 := strip_hopf_bot (q₁ := q - 1) (q₂ := q + 1)
      ⟨by linarith, by linarith⟩ hlam hw_cd
      (fun q' _ p' hp' ↦ hell q' p' (Ioo_subset_Icc_self hp'))
      (fun q' _ p' hp' ↦ (ha_bdd q' p' (Ioo_subset_Icc_self hp')).2.2)
      (fun q' _ p' hp' ↦ hb q' p' (Ioo_subset_Icc_self hp'))
      (fun q' _ p' hp' ↦ (stripEllipticOp_djDiff_eq_zero hω hs hh hp').le)
      (fun q' _ p' hp' ↦ hw_int_pos q' p' hp')
      (by dsimp only [w]; rw [hh.bot_zero q, laminarStripHeight_apply, laminarHeightProfile_zero,
        sub_self])
    have hp0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
    have h1 := hasDerivWithinAt_stripDerivP_of_contDiffOn_one
      (hh.memStripC2Holder.contDiffOn.of_le one_le_two) (q := q) hp0
    rw [← stripDerivP_eq_fderivWithin_of_contDiffOn_one
      (hh.memStripC2Holder.contDiffOn.of_le one_le_two) hp0] at h1
    have h2 := hasDerivWithinAt_laminarHeightProfile hΩ hs hp0
    have hwp : stripDerivP w q 0 = stripDerivP h q 0 - laminarDerivProfile Ω s 0 :=
      (h1.sub h2).derivWithin (uniqueDiffOn_Icc zero_lt_one 0 hp0)
    linarith

/-- **Uniform $C^2$ far-field convergence to the laminar $2$-jet**: if $h(q, 1) \to d(s)$ as
$q \to +\infty$, then all six components of the $2$-jet $(h, h_q, h_p, h_{qq}, h_{qp}, h_{pp})$
converge uniformly on $p \in [0, 1]$ to the laminar $2$-jet as $q \to +\infty$. -/
theorem tendsto_stripJet_laminar_atTop {γ : ℝ} {ω : ℝ → ℝ} (hω : IsStripHolderVorticity γ ω)
    {r s : ℝ} (hs : IsAdmissibleLaminarSpeed (vorticityPrimitive ω) s)
    (hdisp : laminarDispersionIntegral (vorticityPrimitive ω) s < 1)
    (hbern : laminarBernoulli (vorticityPrimitive ω) s = r)
    {h : ℝ → ℝ → ℝ} (hh : IsDubreilJacotinHeightSolution γ ω r h)
    (htop_lim : Tendsto (fun q ↦ h q 1) atTop (𝓝 (laminarDepth (vorticityPrimitive ω) s))) :
    ∀ ε > 0, ∃ Q : ℝ, ∀ q ≥ Q, ∀ p ∈ Icc (0 : ℝ) 1,
      |h q p - laminarHeightProfile (vorticityPrimitive ω) s p| ≤ ε ∧
      |stripDerivQ h q p| ≤ ε ∧
      |stripDerivP h q p - laminarDerivProfile (vorticityPrimitive ω) s p| ≤ ε ∧
      |stripDerivQQ h q p| ≤ ε ∧
      |stripDerivQP h q p| ≤ ε ∧
      |stripDerivPP h q p - ω p * laminarDerivProfile (vorticityPrimitive ω) s p ^ 3| ≤ ε := by
  set Ω := vorticityPrimitive ω
  have hω_cont := hω.continuousOn
  have hΩ := continuousOn_vorticityPrimitive_Icc hω_cont
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ q : ℝ, (n : ℝ) ≤ q ∧ ∃ p ∈ Icc (0 : ℝ) 1,
      ¬ (|h q p - laminarHeightProfile Ω s p| ≤ ε ∧
        |stripDerivQ h q p| ≤ ε ∧
        |stripDerivP h q p - laminarDerivProfile Ω s p| ≤ ε ∧
        |stripDerivQQ h q p| ≤ ε ∧
        |stripDerivQP h q p| ≤ ε ∧
        |stripDerivPP h q p - ω p * laminarDerivProfile Ω s p ^ 3| ≤ ε) := fun n ↦ by
    obtain ⟨q, hq, p, hp, hfail⟩ := hnot (n : ℝ)
    refine ⟨q, hq, p, hp, fun hall ↦ ?_⟩
    have hfail' := hfail hall.1 hall.2.1 hall.2.2.1 hall.2.2.2.1 hall.2.2.2.2.1
    linarith [hall.2.2.2.2.2]
  choose qSeq hq_ge pSeq hp_mem hfail using hex
  obtain ⟨hLim, φ, hφ, hhLim_mem, hconv⟩ :=
    exists_stripTranslateLimit_subseq hh.memStripC2Holder qSeq
  have hhLim_sol : IsDubreilJacotinHeightSolution γ ω r hLim :=
    hh.of_isStripTranslateLimit ⟨qSeq ∘ φ, hhLim_mem, hconv⟩
  have htop_eq : ∀ q : ℝ, hLim q 1 = laminarDepth Ω s := by
    intro q
    have hq_inf : Tendsto (fun n ↦ q + qSeq (φ n)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ add_le_add (le_refl q) (hq_ge (φ n)))
        (tendsto_atTop_add_const_left atTop q (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
    have h1 : Tendsto (fun n ↦ h (q + qSeq (φ n)) 1) atTop (𝓝 (laminarDepth Ω s)) :=
      htop_lim.comp hq_inf
    have h2 : Tendsto (fun n ↦ h (q + qSeq (φ n)) 1) atTop (𝓝 (hLim q 1)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N, hN⟩ := hconv {(q, 1)} isCompact_singleton
        (singleton_subset_iff.mpr ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩)
        (γ / 2) ⟨half_pos hh.memStripC2Holder.gamma_pos, half_lt_self hh.memStripC2Holder.gamma_pos⟩
        (η / 2) (half_pos hη)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hb := ((hN n hn).1 (q, 1) (mem_singleton _)).1
      rw [horizShift_apply] at hb
      rw [Real.dist_eq]; linarith
    exact tendsto_nhds_unique h2 h1
  have hLim_le := laminarHeightProfile_le_of_isDubreilJacotinHeightSolution hω hs hdisp hbern
    hhLim_sol
  have hLim_eq : ∀ q : ℝ, ∀ p ∈ Icc (0 : ℝ) 1, hLim q p = laminarHeightProfile Ω s p := by
    by_contra hne
    push Not at hne
    obtain ⟨q₀, p₀, hp₀, hne₀⟩ := hne
    have hlt := (laminarHeightProfile_lt_of_ne hω hs hbern hhLim_sol hLim_le
      ⟨q₀, p₀, hp₀, hne₀⟩ 0).1 1 (right_mem_Ioc.mpr zero_lt_one)
    rw [← laminarDepth_apply, htop_eq 0] at hlt
    exact lt_irrefl _ hlt
  have hLim_jet_zero : ∀ p ∈ Icc (0 : ℝ) 1,
      hLim 0 p = laminarHeightProfile Ω s p ∧
      stripDerivQ hLim 0 p = 0 ∧
      stripDerivP hLim 0 p = laminarDerivProfile Ω s p ∧
      stripDerivQQ hLim 0 p = 0 ∧
      stripDerivQP hLim 0 p = 0 ∧
      stripDerivPP hLim 0 p = ω p * laminarDerivProfile Ω s p ^ 3 := by
    intro p hp
    have hQ : ∀ q : ℝ, stripDerivQ hLim q p = 0 := fun q ↦ by
      have hfun : (fun q' ↦ hLim q' p) = fun _ ↦ laminarHeightProfile Ω s p :=
        funext fun q' ↦ hLim_eq q' p hp
      rw [stripDerivQ_apply, hfun, deriv_const]
    have hP : ∀ q : ℝ, ∀ p' ∈ Icc (0 : ℝ) 1, stripDerivP hLim q p' = laminarDerivProfile Ω s p' :=
      fun q p' hp' ↦ by
        have heq : EqOn (hLim q) (laminarHeightProfile Ω s) (Icc (0 : ℝ) 1) :=
          fun τ hτ ↦ hLim_eq q τ hτ
        rw [stripDerivP_apply, derivWithin_congr heq (heq hp')]
        exact (hasDerivWithinAt_laminarHeightProfile hΩ hs hp').derivWithin
          (uniqueDiffOn_Icc zero_lt_one p' hp')
    refine ⟨hLim_eq 0 p hp, hQ 0, hP 0 p hp, ?_, ?_, ?_⟩
    · have hfun : (fun q' ↦ stripDerivQ hLim q' p) = fun _ ↦ 0 := funext hQ
      rw [stripDerivQQ_apply, hfun, deriv_const]
    · have hfun : (fun q' ↦ stripDerivP hLim q' p) = fun _ ↦ laminarDerivProfile Ω s p :=
        funext fun q' ↦ hP q' p hp
      rw [stripDerivQP_apply, hfun, deriv_const]
    · have heq : EqOn (stripDerivP hLim 0) (laminarDerivProfile Ω s) (Icc (0 : ℝ) 1) :=
        fun τ hτ ↦ hP 0 τ hτ
      rw [stripDerivPP_apply, derivWithin_congr heq (heq hp)]
      exact (hasDerivWithinAt_laminarDerivProfile_Icc hω_cont hs hp).derivWithin
        (uniqueDiffOn_Icc zero_lt_one p hp)
  obtain ⟨N, hN⟩ := hconv ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1)
    (isCompact_singleton.prod isCompact_Icc) (fun z hz ↦ ⟨mem_univ _, hz.2⟩)
    (γ / 2) ⟨half_pos hh.memStripC2Holder.gamma_pos, half_lt_self hh.memStripC2Holder.gamma_pos⟩
    ε hε
  have hz_mem : ((0 : ℝ), pSeq (φ N)) ∈ ({(0 : ℝ)} ×ˢ Icc (0 : ℝ) 1) :=
    ⟨mem_singleton 0, hp_mem (φ N)⟩
  have hclose := (hN N le_rfl).1 (0, pSeq (φ N)) hz_mem
  have hj := hLim_jet_zero (pSeq (φ N)) (hp_mem (φ N))
  rw [horizShift_apply, stripDerivQ_horizShift, stripDerivP_horizShift, stripDerivQQ_horizShift,
    stripDerivQP_horizShift, stripDerivPP_horizShift, zero_add,
    hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2,
    sub_zero, sub_zero, sub_zero] at hclose
  exact hfail (φ N) hclose

end PositivityAndFarField

end WaterWave

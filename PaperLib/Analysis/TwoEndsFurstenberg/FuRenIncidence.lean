module

public import PaperLib.Analysis.TwoEndsFurstenberg.HighLow
public import PaperLib.Analysis.TwoEndsFurstenberg.SlopeLineIncidence

import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Fu–Ren Dual Line Corollaries, Base Case, and Sharpness Witnesses

This module re-exports the unconditional under standard Lean axioms Fu–Ren (2024, Theorem 1.5)
planar point–tube
incidence theorem `Metric.fuRen_planar_tube_incidence` from
`PaperLib.Analysis.TwoEndsFurstenberg.HighLow`, derives its rescaled ball and dual
inner-product line incidence corollaries for $0 \le d \le 2$, and records base-case and sharpness
witnesses ($d = 0$ incidence bound, necessity of the Katz–Tao condition, and sharpness of
`Metric.fuRenExp 2 = 1 / 3` on a planar $\eta$-grid).

## Main declarations

- `Metric.fuRen_planar_tube_incidence_ball`, `Metric.fuRen_dual_line_incidence`,
  `Metric.fuRen_dual_line_incidence_self`: rescaling and dual inner-product $\eta$-neighborhood
  incidence corollaries for $0 \le d \le 2$.
- `Metric.fuRen_planar_tube_incidence_zero`: $d = 0$ base case showing that the Fu–Ren incidence
  bound holds at $d = 0$ with constant $C = 1$ for every $\varepsilon > 0$.
- `Metric.not_fuRen_planar_tube_incidence_two_of_neg`: negative witness refuting the Fu–Ren bound
  at $d = 2$ for every $\varepsilon < 0$.
- `Metric.not_fuRen_bound_without_katzTao`, `Metric.fuRenExp_two_sharp`,
  `Metric.fuRenExp_two_joint_sharp`: necessity of the Katz–Tao hypothesis and sharpness of
  `Metric.fuRenExp 2 = 1 / 3` on a planar $\eta$-grid.

## Source correspondence

- `\label{sec:fu_ren_incidence}`: `Metric.fuRen_planar_tube_incidence_ball`,
  `Metric.fuRen_dual_line_incidence`, `Metric.fuRen_dual_line_incidence_self`.
- `\label{cor:fu_ren_ball_and_dual_line}`: `Metric.fuRen_planar_tube_incidence_ball`,
  `Metric.fuRen_dual_line_incidence`, `Metric.fuRen_dual_line_incidence_self`.
- `\label{prop:fu_ren_base_and_sharpness}`:
  `Metric.fuRen_planar_tube_incidence_zero`,
  `Metric.not_fuRen_planar_tube_incidence_two_of_neg`,
  `Metric.not_fuRen_bound_without_katzTao`, `Metric.fuRenExp_two_sharp`,
  `Metric.fuRenExp_two_joint_sharp`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace Metric

/-! ### Private planar coordinate helpers -/

section PlanarHelpers

private noncomputable def mkPlane (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private lemma mkPlane_apply_zero (a b : ℝ) : mkPlane a b 0 = a := rfl

private lemma mkPlane_apply_one (a b : ℝ) : mkPlane a b 1 = b := rfl

private lemma norm_sq_plane (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]; rfl

private lemma inner_plane (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma one_le_sqrt_one_add_sq (t : ℝ) : 1 ≤ √(1 + t ^ 2) :=
  Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])

private lemma abs_le_of_sq_le {a r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := by
  nlinarith [sq_abs a, abs_nonneg a]

private lemma norm_le_of_sq_le {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2) : ‖x‖ ≤ r := by
  nlinarith [norm_sq_plane x, norm_nonneg x]

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

end PlanarHelpers

/-! ### Rescaled ball and dual inner-product line incidence corollaries -/

section FuRenCorollaries

private lemma trivial_incidence_le_fuRen_rhs (d : ℝ) {ε η M K_P K_L I_val P_card L_card : ℝ}
    (hη_pos : 0 < η) (hη_lt : η < 1) (hM : 0 < M) (hKP : 0 ≤ K_P) (hKL : 0 ≤ K_L)
    (hP0 : 0 ≤ P_card) (hL0 : 0 ≤ L_card) (hP_le : P_card ≤ M * K_P)
    (hL_le : L_card ≤ M * K_L) (hI_le : I_val ≤ P_card * L_card) (hε : 0 < ε) :
    I_val ≤ M ^ (2 * fuRenExp d) * η ^ (-(fuRenExp d) - ε) *
      (K_P * K_L) ^ (fuRenExp d) * (P_card * L_card) ^ (1 - fuRenExp d) := by
  set θ : ℝ := fuRenExp d
  have hθ_pos : 0 < θ := fuRenExp_pos d
  have hPL_pow : (P_card * L_card) ^ θ ≤ M ^ (2 * θ) * (K_P * K_L) ^ θ := by
    have hle : P_card * L_card ≤ M ^ 2 * (K_P * K_L) := by
      nlinarith [mul_le_mul hP_le hL_le hL0 (mul_nonneg hM.le hKP)]
    calc (P_card * L_card) ^ θ ≤ (M ^ 2 * (K_P * K_L)) ^ θ :=
          Real.rpow_le_rpow (mul_nonneg hP0 hL0) hle hθ_pos.le
      _ = (M ^ 2) ^ θ * (K_P * K_L) ^ θ := Real.mul_rpow (sq_nonneg M) (mul_nonneg hKP hKL)
      _ = M ^ (2 * θ) * (K_P * K_L) ^ θ := by
          rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM.le]; norm_num
  have hdecomp : P_card * L_card = (P_card * L_card) ^ θ * (P_card * L_card) ^ (1 - θ) := by
    rcases (mul_nonneg hP0 hL0).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ_pos.ne', zero_mul]
    · rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
  have hstep1 : I_val ≤ M ^ (2 * θ) * (K_P * K_L) ^ θ * (P_card * L_card) ^ (1 - θ) := by
    refine hI_le.trans (hdecomp.le.trans ?_)
    exact mul_le_mul_of_nonneg_right hPL_pow (Real.rpow_nonneg (mul_nonneg hP0 hL0) _)
  have hη1 : 1 ≤ η ^ (-θ - ε) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hη_pos hη_lt.le (by linarith)
  exact hstep1.trans (by
    rw [show M ^ (2 * θ) * (K_P * K_L) ^ θ * (P_card * L_card) ^ (1 - θ) =
        M ^ (2 * θ) * 1 * (K_P * K_L) ^ θ * (P_card * L_card) ^ (1 - θ) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hη1 (by positivity)) (by positivity)) (by positivity))

private lemma card_le_of_isKatzTaoSet_closedBall {δ d K R : ℝ}
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (hδR : δ ≤ R)
    (hsub : ∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hKT : IsKatzTaoSet δ d K (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    (P.card : ℝ) ≤ K * (R / δ) ^ d := by
  have hb := hKT.ncard_inter_closedBall_le 0 hδR
  rwa [inter_eq_left.mpr fun p hp ↦ hsub p hp, Set.ncard_coe_finset] at hb

private lemma fuRen_rhs_mono_const {d ε η C₁ C₂ K_P K_L P_card L_card : ℝ}
    (hη : 0 < η) (hC : C₁ ≤ C₂) (hKP : 0 ≤ K_P) (hKL : 0 ≤ K_L)
    (hP : 0 ≤ P_card) (hL : 0 ≤ L_card) :
    C₁ * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        (P_card * L_card) ^ (1 - fuRenExp d) ≤
      C₂ * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        (P_card * L_card) ^ (1 - fuRenExp d) :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (by positivity)) (by positivity)) (by positivity)

/-- **Fu–Ren planar point–tube incidence bound on arbitrary balls and tolerances.**
For $0 \le d \le 2$, $\varepsilon > 0$, radius $R > 0$, and tolerance $C_{\mathrm{tol}} > 0$, there
exists $C > 0$ depending only on $(d, \varepsilon, R, C_{\mathrm{tol}})$ such that for all
$\eta \in (0, 1)$, $K_P, K_L \ge 0$, and finite Katz–Tao $(\eta, d, K_P)$- and $(\eta, d, K_L)$-sets
$P, L \subseteq \overline{B}(0, R) \subset \mathbb{R}^2$,
$$I_{C_{\mathrm{tol}} \eta}(P, L) \le
  C\,\eta^{-\theta(d) - \varepsilon}\,(K_P K_L)^{\theta(d)}\,(\# P \cdot \# L)^{1 - \theta(d)}.$$ -/
theorem fuRen_planar_tube_incidence_ball
    {d ε R C_tol : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε) (hR : 0 < R) (hCtol : 0 < C_tol) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η K_P K_L : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L →
        (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) →
        (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) →
        Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
        Metric.IsKatzTaoSet η d K_L (L : Set (EuclideanSpace ℝ (Fin 2))) →
        (slopeTubeIncidences (C_tol * η) P L : ℝ) ≤
          C * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
            ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp d) := by
  classical
  obtain ⟨C₀, hC₀_pos, hfu⟩ := fuRen_planar_tube_incidence hd2 hε
  set S : ℝ := max 1 R
  have hS1 : 1 ≤ S := le_max_left _ _
  have hSR : R ≤ S := le_max_right _ _
  have hS_pos : 0 < S := zero_lt_one.trans_le hS1
  have hS2_ge1 : 1 ≤ S ^ 2 := by nlinarith
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ mkPlane (x 0 / S) (x 1 / S ^ 2)
  have hΦ_anti : ∀ x y : EuclideanSpace ℝ (Fin 2), S⁻¹ ^ 2 * dist x y ≤ dist (Φ x) (Φ y) := by
    intro x y
    have hsq : (S⁻¹ ^ 2 * dist x y) ^ 2 ≤ dist (Φ x) (Φ y) ^ 2 := by
      rw [mul_pow, dist_sq_plane, dist_sq_plane]
      simp only [Φ, mkPlane_apply_zero, mkPlane_apply_one]
      have : S ≠ 0 := hS_pos.ne'
      have h0 : (S⁻¹ ^ 2) ^ 2 * (x 0 - y 0) ^ 2 ≤ (x 0 / S - y 0 / S) ^ 2 := by
        rw [show (x 0 / S - y 0 / S) ^ 2 = (x 0 - y 0) ^ 2 / S ^ 2 by field_simp,
          show (S⁻¹ ^ 2) ^ 2 * (x 0 - y 0) ^ 2 = (x 0 - y 0) ^ 2 / S ^ 4 by field_simp]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg S])
      have h1 : (S⁻¹ ^ 2) ^ 2 * (x 1 - y 1) ^ 2 = (x 1 / S ^ 2 - y 1 / S ^ 2) ^ 2 := by field_simp
      linarith
    nlinarith [mul_nonneg (sq_nonneg S⁻¹) (dist_nonneg (x := x) (y := y)),
      dist_nonneg (x := Φ x) (y := Φ y)]
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ dist_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [hxy] using hΦ_anti x y) (by positivity)) dist_nonneg)
  have hΦ_ball : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      Φ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    refine norm_le_of_sq_le zero_le_one ?_
    simp only [Φ, mkPlane_apply_zero, mkPlane_apply_one]
    have hxsq : x 0 ^ 2 + x 1 ^ 2 ≤ S ^ 2 := by
      rw [← norm_sq_plane]; nlinarith [hx.trans hSR, norm_nonneg x]
    have h1 : (x 1 / S ^ 2) ^ 2 ≤ (x 1 / S) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg S])
    have hsum : (x 0 / S) ^ 2 + (x 1 / S) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]; exact hxsq
    linarith
  set α : ℝ := max 1 (C_tol * √(1 + S ^ 2) / S ^ 2)
  have hα_pos : 0 < α := zero_lt_one.trans_le (le_max_left _ _)
  set η₀ : ℝ := (2 * α)⁻¹
  have hη₀_pos : 0 < η₀ := by positivity
  set θ : ℝ := fuRenExp d
  set K_fac : ℝ := α ^ d * (2 * S ^ 2) ^ d
  have hK_fac_pos : 0 < K_fac := by positivity
  set C_small : ℝ := C₀ * α ^ (-θ - ε) * (K_fac * K_fac) ^ θ
  set M_triv : ℝ := (S / η₀) ^ d
  set C_large : ℝ := M_triv ^ (2 * θ)
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity : 0 < C_large) (le_max_right _ _), ?_⟩
  intro η K_P K_L P L hη_pos hη_lt1 hKP hKL hP_ball hL_ball hP_KT hL_KT
  by_cases hsmall : α * η < 1
  · set η' : ℝ := α * η
    have hη'_pos : 0 < η' := mul_pos hα_pos hη_pos
    set P' : Finset (EuclideanSpace ℝ (Fin 2)) := P.image Φ
    set L' : Finset (EuclideanSpace ℝ (Fin 2)) := L.image Φ
    have hKT_push : ∀ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (K : ℝ), 0 ≤ K →
        IsKatzTaoSet η d K (Q : Set (EuclideanSpace ℝ (Fin 2))) →
        IsKatzTaoSet η' d (K_fac * K)
          ((Q.image Φ : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro Q K hK hQ
      rw [Finset.coe_image]
      have h1 := hQ.image_of_antiLipschitz_same_scale hη_pos hK (by positivity : 0 < S⁻¹ ^ 2)
        (fun x _ y _ ↦ hΦ_anti x y)
      rw [show max 1 (S⁻¹ ^ 2)⁻¹ = S ^ 2 by rw [inv_pow, inv_inv, max_eq_right hS2_ge1]] at h1
      have hη_le_η' : η ≤ η' := by nlinarith [le_max_left 1 (C_tol * √(1 + S ^ 2) / S ^ 2)]
      have h2 := h1.scale_up hη_pos hη_le_η'
      rwa [mul_div_cancel_right₀ α hη_pos.ne', ← mul_assoc] at h2
    have hinc_le : slopeTubeIncidences (C_tol * η) P L ≤ slopeTubeIncidences η' P' L' := by
      rw [slopeTubeIncidences_eq_card_filter, slopeTubeIncidences_eq_card_filter]
      let g := fun pℓ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (Φ pℓ.1, Φ pℓ.2)
      have hg_inj : Function.Injective g := fun a b hab ↦
        Prod.ext (hΦ_inj (congrArg Prod.fst hab)) (hΦ_inj (congrArg Prod.snd hab))
      rw [← Finset.card_image_of_injective _ hg_inj]
      refine Finset.card_le_card fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨⟨p, ℓ⟩, hpℓ, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product] at hpℓ ⊢
      refine ⟨⟨Finset.mem_image_of_mem Φ hpℓ.1.1, Finset.mem_image_of_mem Φ hpℓ.1.2⟩, ?_⟩
      rw [mem_cthickening_slopeLine_iff (mul_nonneg hCtol.le hη_pos.le)] at hpℓ
      rw [mem_cthickening_slopeLine_iff hη'_pos.le]
      simp only [g, Φ, mkPlane_apply_zero, mkPlane_apply_one]
      have : S ≠ 0 := hS_pos.ne'
      rw [show p 1 / S ^ 2 - (ℓ 0 / S * (p 0 / S) + ℓ 1 / S ^ 2) =
          (p 1 - (ℓ 0 * p 0 + ℓ 1)) / S ^ 2 by field_simp,
        abs_div, abs_of_pos (by positivity : 0 < S ^ 2)]
      have hℓ0_sq : ℓ 0 ^ 2 ≤ S ^ 2 := by
        have hℓ_R : ‖ℓ‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hL_ball ℓ hpℓ.1.2
        have hℓ_norm : ‖ℓ‖ ≤ S := hℓ_R.trans hSR
        nlinarith [abs_coord_le_norm ℓ 0, sq_abs (ℓ 0), abs_nonneg (ℓ 0)]
      calc |p 1 - (ℓ 0 * p 0 + ℓ 1)| / S ^ 2
          ≤ C_tol * η * √(1 + ℓ 0 ^ 2) / S ^ 2 :=
            div_le_div_of_nonneg_right hpℓ.2 (sq_nonneg S)
        _ ≤ C_tol * η * √(1 + S ^ 2) / S ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
            (sq_nonneg S)
        _ = (C_tol * √(1 + S ^ 2) / S ^ 2) * η := by ring
        _ ≤ α * η := mul_le_mul_of_nonneg_right (le_max_right _ _) hη_pos.le
        _ ≤ η' * √(1 + (ℓ 0 / S) ^ 2) := by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (one_le_sqrt_one_add_sq _) hη'_pos.le
    have hP'_ball : ∀ p' ∈ P', p' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro p' hp'; rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩; exact hΦ_ball p (hP_ball p hp)
    have hL'_ball : ∀ ℓ' ∈ L', ℓ' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      intro ℓ' hℓ'; rcases Finset.mem_image.mp hℓ' with ⟨ℓ, hℓ, rfl⟩; exact hΦ_ball ℓ (hL_ball ℓ hℓ)
    have hmain := hfu η' (K_fac * K_P) (K_fac * K_L) P' L' hη'_pos hsmall
      (mul_nonneg hK_fac_pos.le hKP) (mul_nonneg hK_fac_pos.le hKL)
      hP'_ball hL'_ball (hKT_push P K_P hKP hP_KT) (hKT_push L K_L hKL hL_KT)
    rw [Finset.card_image_of_injective P hΦ_inj, Finset.card_image_of_injective L hΦ_inj,
      Real.mul_rpow hα_pos.le hη_pos.le,
      show (K_fac * K_P) * (K_fac * K_L) = (K_fac * K_fac) * (K_P * K_L) by ring,
      Real.mul_rpow (mul_nonneg hK_fac_pos.le hK_fac_pos.le) (mul_nonneg hKP hKL)] at hmain
    have hcast : (slopeTubeIncidences (C_tol * η) P L : ℝ) ≤
        C_small * η ^ (-θ - ε) * (K_P * K_L) ^ θ * ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - θ) :=
      (Nat.cast_le.mpr hinc_le).trans (by convert hmain using 1; dsimp only [C_small]; ring)
    exact hcast.trans (fuRen_rhs_mono_const hη_pos (le_max_left _ _) hKP hKL
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · have hη_ge : η₀ ≤ η := (inv_anti₀ hα_pos (by linarith)).trans
      ((inv_le_iff_one_le_mul₀' hα_pos).mpr (not_lt.mp hsmall))
    have hpow : (S / η) ^ d ≤ M_triv := Real.rpow_le_rpow (div_nonneg hS_pos.le hη_pos.le)
      (div_le_div_of_nonneg_left hS_pos.le hη₀_pos hη_ge) (by linarith)
    have hcard : ∀ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (K : ℝ), 0 ≤ K →
        (∀ q ∈ Q, q ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) →
        IsKatzTaoSet η d K (Q : Set (EuclideanSpace ℝ (Fin 2))) →
        (Q.card : ℝ) ≤ M_triv * K := fun Q K hK hQ hKT ↦ by
      rw [mul_comm]
      exact (card_le_of_isKatzTaoSet_closedBall (by linarith)
        (fun q hq ↦ Metric.closedBall_subset_closedBall hSR (hQ q hq)) hKT).trans
        (mul_le_mul_of_nonneg_left hpow hK)
    exact (trivial_incidence_le_fuRen_rhs d hη_pos hη_lt1 (by positivity : 0 < M_triv) hKP hKL
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hcard P K_P hKP hP_ball hP_KT)
      (hcard L K_L hKL hL_ball hL_KT)
      (by exact_mod_cast slopeTubeIncidences_le_card_mul_card (C_tol * η) P L) hε).trans
      (fuRen_rhs_mono_const hη_pos (le_max_right _ _) hKP hKL
        (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma sector_abs_one_ge {R_min : ℝ} (hRmin : 0 < R_min) {a : EuclideanSpace ℝ (Fin 2)}
    (ha_lo : R_min ≤ ‖a‖) (ha_cone : |a 0| ≤ |a 1|) : R_min / √2 ≤ |a 1| := by
  have hsq : R_min ^ 2 ≤ 2 * a 1 ^ 2 := by
    have h1 : R_min ^ 2 ≤ a 0 ^ 2 + a 1 ^ 2 := by rw [← norm_sq_plane]; nlinarith
    have h2 : a 0 ^ 2 ≤ a 1 ^ 2 := by nlinarith [sq_abs (a 0), sq_abs (a 1), abs_nonneg (a 0)]
    linarith
  have hsq' : (R_min / √2) ^ 2 ≤ |a 1| ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two, sq_abs]; linarith
  nlinarith [div_nonneg hRmin.le (Real.sqrt_nonneg 2), abs_nonneg (a 1)]

/-- Co-Lipschitz bound for `a ↦ (-a 0 / a 1, s / a 1)` on `|a 0| ≤ |a 1|` inside the annulus. -/
private lemma dual_line_map_antiLipschitz {R_min R_max s : ℝ} (hRmin : 0 < R_min)
    (hR : R_min ≤ R_max) (hs : s = 1 ∨ s = -1) {a b : EuclideanSpace ℝ (Fin 2)}
    (ha_lo : R_min ≤ ‖a‖) (ha_hi : ‖a‖ ≤ R_max) (ha_cone : |a 0| ≤ |a 1|)
    (hb_lo : R_min ≤ ‖b‖) (hb_hi : ‖b‖ ≤ R_max) (hb_cone : |b 0| ≤ |b 1|) :
    let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ mkPlane (-(u 0) / u 1) (s / u 1)
    (√2 * (1 + R_max) * R_max)⁻¹ * dist a b ≤ dist (ψ a) (ψ b) := by
  intro ψ
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hRmax_pos : 0 < R_max := hRmin.trans_le hR
  have ha1_ne : a 1 ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (sector_abs_one_ge hRmin ha_lo ha_cone))
  have hb1_ne : b 1 ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (by positivity) (sector_abs_one_ge hRmin hb_lo hb_cone))
  have ha1_hi : |a 1| ≤ R_max := (abs_coord_le_norm a 1).trans ha_hi
  have hb1_hi : |b 1| ≤ R_max := (abs_coord_le_norm b 1).trans hb_hi
  set d0 : ℝ := -(a 0) / a 1 - (-(b 0) / b 1)
  set d1 : ℝ := s / a 1 - s / b 1
  set D : ℝ := dist (ψ a) (ψ b)
  have hD_nn : 0 ≤ D := dist_nonneg
  have hD_sq : D ^ 2 = d0 ^ 2 + d1 ^ 2 := by
    dsimp only [D]; rw [dist_sq_plane]; simp only [ψ, mkPlane_apply_zero, mkPlane_apply_one, d0, d1]
  have hd0_le : |d0| ≤ D := abs_le_of_sq_le hD_nn (by rw [hD_sq]; linarith [sq_nonneg d1])
  have hd1_le : |d1| ≤ D := abs_le_of_sq_le hD_nn (by rw [hD_sq]; linarith [sq_nonneg d0])
  have hdiff1 : |a 1 - b 1| ≤ R_max ^ 2 * |d1| := by
    have hid : a 1 - b 1 = -(a 1 * b 1 * s * d1) := by
      dsimp only [d1]; rw [show a 1 * b 1 * s * (s / a 1 - s / b 1) = s ^ 2 * (b 1 - a 1) by
        field_simp, hs_sq]; ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_mul, hs_abs, mul_one]
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [abs_nonneg (a 1), abs_nonneg (b 1)]) (abs_nonneg d1)
  have hdiff0 : |a 0 - b 0| ≤ R_max * |d0| + R_max ^ 2 * |d1| := by
    have hid : a 0 - b 0 = -(b 1 * d0) + (a 0 / a 1) * (a 1 - b 1) := by
      dsimp only [d0]; field_simp; ring
    have hratio : |a 0 / a 1| ≤ 1 := by
      rw [abs_div, div_le_one (abs_pos.mpr ha1_ne)]; exact ha_cone
    calc |a 0 - b 0| ≤ |-(b 1 * d0)| + |(a 0 / a 1) * (a 1 - b 1)| := by
          rw [hid]; exact abs_add_le _ _
      _ = |b 1| * |d0| + |a 0 / a 1| * |a 1 - b 1| := by rw [abs_neg, abs_mul, abs_mul]
      _ ≤ R_max * |d0| + 1 * (R_max ^ 2 * |d1|) := add_le_add
          (mul_le_mul_of_nonneg_right hb1_hi (abs_nonneg d0))
          (mul_le_mul hratio hdiff1 (abs_nonneg _) zero_le_one)
      _ = R_max * |d0| + R_max ^ 2 * |d1| := by ring
  set Lc : ℝ := (1 + R_max) * R_max
  have hLc_pos : 0 < Lc := by positivity
  have h0_le : |a 0 - b 0| ≤ Lc * D := hdiff0.trans (by dsimp only [Lc]; nlinarith)
  have h1_le : |a 1 - b 1| ≤ Lc * D := hdiff1.trans (by dsimp only [Lc]; nlinarith)
  have hdist_le : dist a b ≤ √2 * Lc * D := by
    have hsq : dist a b ^ 2 ≤ (√2 * Lc * D) ^ 2 := by
      rw [dist_sq_plane, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      nlinarith [sq_abs (a 0 - b 0), abs_nonneg (a 0 - b 0),
        sq_abs (a 1 - b 1), abs_nonneg (a 1 - b 1)]
    have hrhs_nn : 0 ≤ √2 * Lc * D := by positivity
    nlinarith [dist_nonneg (x := a) (y := b)]
  rw [show √2 * (1 + R_max) * R_max = √2 * Lc by dsimp only [Lc]; ring,
    inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm D]
  exact hdist_le

private theorem fuRen_dual_line_incidence_sector
    {d ε R_min R_max C_tol : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (hRmin : 0 < R_min) (hR : R_min ≤ R_max) (hCtol : 0 < C_tol) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η K_P K_L s : ℝ) (P A : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L → (s = 1 ∨ s = -1) →
        (∀ p ∈ P, ‖p‖ ≤ R_max) →
        (∀ a ∈ A, R_min ≤ ‖a‖ ∧ ‖a‖ ≤ R_max ∧ |a 0| ≤ |a 1|) →
        Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
        Metric.IsKatzTaoSet η d K_L (A : Set (EuclideanSpace ℝ (Fin 2))) →
        (((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
          C * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
            ((P.card : ℝ) * (A.card : ℝ)) ^ (1 - fuRenExp d) := by
  classical
  have hRmax_pos : 0 < R_max := hRmin.trans_le hR
  set R_big : ℝ := max R_max (1 + √2 / R_min)
  have hRbig_pos : 0 < R_big := lt_of_lt_of_le hRmax_pos (le_max_left _ _)
  set C_tol' : ℝ := √2 * C_tol / R_min
  have hCtol'_pos : 0 < C_tol' := by positivity
  obtain ⟨C₀, hC₀_pos, hball⟩ :=
    fuRen_planar_tube_incidence_ball hd0 hd2 hε hRbig_pos hCtol'_pos
  set c_anti : ℝ := (√2 * (1 + R_max) * R_max)⁻¹
  have hc_anti_pos : 0 < c_anti := by positivity
  set K_fac : ℝ := (2 * max 1 c_anti⁻¹) ^ d
  have hK_fac_pos : 0 < K_fac := Real.rpow_pos_of_pos (by positivity) d
  set θ : ℝ := fuRenExp d
  refine ⟨C₀ * K_fac ^ θ, by positivity, ?_⟩
  intro η K_P K_L s P A hη0 hη1 hKP hKL hs hP_norm hA_sec hP_KT hA_KT
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun a ↦ mkPlane (-(a 0) / a 1) (s / a 1)
  have ha1_lo : ∀ a ∈ A, R_min / √2 ≤ |a 1| := fun a ha ↦
    sector_abs_one_ge hRmin (hA_sec a ha).1 (hA_sec a ha).2.2
  have hψ_anti : ∀ a ∈ (A : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ b ∈ (A : Set (EuclideanSpace ℝ (Fin 2))), c_anti * dist a b ≤ dist (ψ a) (ψ b) :=
    fun a ha b hb ↦ dual_line_map_antiLipschitz hRmin hR hs
      (hA_sec a ha).1 (hA_sec a ha).2.1 (hA_sec a ha).2.2
      (hA_sec b hb).1 (hA_sec b hb).2.1 (hA_sec b hb).2.2
  have hψ_injOn : Set.InjOn ψ (A : Set (EuclideanSpace ℝ (Fin 2))) := fun a ha b hb hab ↦
    dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right
      (by simpa [hab] using hψ_anti a ha b hb) hc_anti_pos) dist_nonneg)
  set L : Finset (EuclideanSpace ℝ (Fin 2)) := A.image ψ
  have hL_ball : ∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_big := by
    intro ℓ hℓ
    rcases Finset.mem_image.mp hℓ with ⟨a, ha, rfl⟩
    have ha1_ge := ha1_lo a ha
    have ha1_pos : 0 < |a 1| := lt_of_lt_of_le (by positivity) ha1_ge
    have h0_le : |-(a 0) / a 1| ≤ 1 := by
      rw [abs_div, abs_neg, div_le_one ha1_pos]; exact (hA_sec a ha).2.2
    have h1_le : |s / a 1| ≤ √2 / R_min := by
      rw [abs_div, hs_abs, div_le_iff₀ ha1_pos]
      have hsq : R_min / √2 * (√2 / R_min) = 1 := by
        have : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have : R_min ≠ 0 := hRmin.ne'; field_simp
      calc (1 : ℝ) = R_min / √2 * (√2 / R_min) := hsq.symm
        _ ≤ |a 1| * (√2 / R_min) := mul_le_mul_of_nonneg_right ha1_ge (by positivity)
        _ = √2 / R_min * |a 1| := mul_comm _ _
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_of_sq_le (by positivity : 0 ≤ 1 + √2 / R_min) ?_).trans (le_max_right _ _)
    simp only [ψ, mkPlane_apply_zero, mkPlane_apply_one]
    nlinarith [sq_abs (-(a 0) / a 1), abs_nonneg (-(a 0) / a 1),
      sq_abs (s / a 1), abs_nonneg (s / a 1), div_nonneg (Real.sqrt_nonneg 2) hRmin.le]
  have hinc_le :
      ((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card ≤
        slopeTubeIncidences (C_tol' * η) P L := by
    rw [slopeTubeIncidences_eq_card_filter]
    let g := fun pa : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (pa.1, ψ pa.2)
    have hg_injOn : Set.InjOn g
        (((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η) : Finset _) : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product] at hx hy
      rcases Prod.mk.inj (hxy : (x.1, ψ x.2) = (y.1, ψ y.2)) with ⟨hfst, hsnd⟩
      exact Prod.ext hfst (hψ_injOn hx.1.2 hy.1.2 hsnd)
    rw [← Finset.card_image_of_injOn hg_injOn]
    refine Finset.card_le_card fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨⟨p, a⟩, hpa, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hpa ⊢
    refine ⟨⟨hpa.1.1, Finset.mem_image_of_mem ψ hpa.1.2⟩, ?_⟩
    rw [mem_cthickening_slopeLine_iff (mul_nonneg hCtol'_pos.le hη0.le)]
    simp only [g, ψ, mkPlane_apply_zero, mkPlane_apply_one]
    have ha1_ge := ha1_lo a hpa.1.2
    have ha1_pos : 0 < |a 1| := lt_of_lt_of_le (by positivity) ha1_ge
    have ha1_ne : a 1 ≠ 0 := abs_pos.mp ha1_pos
    rw [show p 1 - (-(a 0) / a 1 * p 0 + s / a 1) = (⟪a, p⟫_ℝ - s) / a 1 by
      rw [inner_plane]; field_simp; ring, abs_div]
    have hdiv_le : |⟪a, p⟫_ℝ - s| / |a 1| ≤ C_tol' * η := by
      rw [div_le_iff₀ ha1_pos]
      have hC_eq : C_tol' * η * (R_min / √2) = C_tol * η := by
        dsimp only [C_tol']
        have : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have : R_min ≠ 0 := hRmin.ne'; field_simp
      calc |⟪a, p⟫_ℝ - s| ≤ C_tol' * η * (R_min / √2) := hC_eq.symm ▸ hpa.2
        _ ≤ C_tol' * η * |a 1| := mul_le_mul_of_nonneg_left ha1_ge (by positivity)
    exact hdiv_le.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_sqrt_one_add_sq _)
        (mul_nonneg hCtol'_pos.le hη0.le))
  have hP_big : ∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_big := fun p hp ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (hP_norm p hp).trans (le_max_left _ _)
  have hL_KT : IsKatzTaoSet η d (K_fac * K_L) (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.coe_image]
    exact hA_KT.image_of_antiLipschitz_same_scale hη0 hKL hc_anti_pos hψ_anti
  have hmain := hball η K_P (K_fac * K_L) P L hη0 hη1 hKP (mul_nonneg hK_fac_pos.le hKL)
    hP_big hL_ball hP_KT hL_KT
  rw [Finset.card_image_of_injOn hψ_injOn,
    show K_P * (K_fac * K_L) = K_fac * (K_P * K_L) by ring,
    Real.mul_rpow hK_fac_pos.le (mul_nonneg hKP hKL)] at hmain
  exact (Nat.cast_le.mpr hinc_le).trans (by convert hmain using 1; ring)

private noncomputable def swapPlane (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  mkPlane (x 1) (x 0)

private lemma swapPlane_isometry : Isometry swapPlane := Isometry.of_dist_eq fun x y ↦ by
  have hsq : dist (swapPlane x) (swapPlane y) ^ 2 = dist x y ^ 2 := by
    rw [dist_sq_plane, dist_sq_plane]; simp only [swapPlane, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  nlinarith [dist_nonneg (x := swapPlane x) (y := swapPlane y), dist_nonneg (x := x) (y := y)]

private lemma swapPlane_involutive : Function.Involutive swapPlane := fun x ↦ by
  ext i; fin_cases i <;> rfl

private lemma swapPlane_inner (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪swapPlane x, swapPlane y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [inner_plane, inner_plane]; simp only [swapPlane, mkPlane_apply_zero, mkPlane_apply_one]; ring

private lemma swapPlane_norm (x : EuclideanSpace ℝ (Fin 2)) : ‖swapPlane x‖ = ‖x‖ := by
  have hsq : ‖swapPlane x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane]; simp only [swapPlane, mkPlane_apply_zero, mkPlane_apply_one]
    ring
  nlinarith [norm_nonneg (swapPlane x), norm_nonneg x]

/-- **Dual inner-product line incidence bound (Fu–Ren corollary).**
For $0 \le d \le 2$, $\varepsilon > 0$, annulus radii $0 < R_{\min} \le R_{\max}$, and tolerance
$C_{\mathrm{tol}} > 0$, there exists $C > 0$ depending only on
$(d, \varepsilon, R_{\min}, R_{\max}, C_{\mathrm{tol}})$ such that for all $\eta \in (0, 1)$,
$K_P, K_L \ge 0$, sign $s \in \{1, -1\}$, and finite Katz–Tao $(\eta, d, K_P)$- and
$(\eta, d, K_L)$-sets $P, A \subset \mathbb{R}^2$ with $\|p\| \le R_{\max}$ for all $p \in P$
and $R_{\min} \le \|a\| \le R_{\max}$ for all $a \in A$,
$$\#\{(p, a) \in P \times A : |\langle a, p \rangle - s| \le C_{\mathrm{tol}} \eta\} \le
  C\,\eta^{-\theta(d) - \varepsilon}\,(K_P K_L)^{\theta(d)}\,(\# P \cdot \# A)^{1 - \theta(d)}.$$ -/
theorem fuRen_dual_line_incidence
    {d ε R_min R_max C_tol : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (hRmin : 0 < R_min) (hR : R_min ≤ R_max) (hCtol : 0 < C_tol) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η K_P K_L s : ℝ) (P A : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L → (s = 1 ∨ s = -1) →
        (∀ p ∈ P, ‖p‖ ≤ R_max) →
        (∀ a ∈ A, R_min ≤ ‖a‖ ∧ ‖a‖ ≤ R_max) →
        Metric.IsKatzTaoSet η d K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
        Metric.IsKatzTaoSet η d K_L (A : Set (EuclideanSpace ℝ (Fin 2))) →
        (((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
          C * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
            ((P.card : ℝ) * (A.card : ℝ)) ^ (1 - fuRenExp d) := by
  classical
  obtain ⟨C₁, hC₁_pos, hsec⟩ := fuRen_dual_line_incidence_sector hd0 hd2 hε hRmin hR hCtol
  refine ⟨2 * C₁, by positivity, ?_⟩
  intro η K_P K_L s P A hη0 hη1 hKP hKL hs hP_norm hA_ann hP_KT hA_KT
  set A₁ : Finset (EuclideanSpace ℝ (Fin 2)) := A.filter (fun a ↦ |a 0| ≤ |a 1|)
  set A₂ : Finset (EuclideanSpace ℝ (Fin 2)) := A.filter (fun a ↦ ¬ |a 0| ≤ |a 1|)
  have hsplit :
      ((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card ≤
        ((P ×ˢ A₁).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card +
        ((P ×ˢ A₂).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card := by
    refine (Finset.card_le_card fun pa hpa ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, A₁, A₂] at hpa ⊢
    by_cases h : |pa.2 0| ≤ |pa.2 1|
    · exact Or.inl ⟨⟨hpa.1.1, hpa.1.2, h⟩, hpa.2⟩
    · exact Or.inr ⟨⟨hpa.1.1, hpa.1.2, h⟩, hpa.2⟩
  have hmono_A : ∀ (B : Finset (EuclideanSpace ℝ (Fin 2))), B ⊆ A →
      ((P.card : ℝ) * (B.card : ℝ)) ^ (1 - fuRenExp d) ≤
        ((P.card : ℝ) * (A.card : ℝ)) ^ (1 - fuRenExp d) := fun B hB ↦
    Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hB) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (fuRenExp_lt_one d).le)
  have hbound₁ : (((P ×ˢ A₁).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
      C₁ * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        ((P.card : ℝ) * (A.card : ℝ)) ^ (1 - fuRenExp d) :=
    (hsec η K_P K_L s P A₁ hη0 hη1 hKP hKL hs hP_norm
      (fun a ha ↦ ⟨(hA_ann a (Finset.mem_of_mem_filter a ha)).1,
        (hA_ann a (Finset.mem_of_mem_filter a ha)).2, (Finset.mem_filter.mp ha).2⟩)
      hP_KT (hA_KT.mono_subset (Finset.coe_subset.mpr (Finset.filter_subset _ A)))).trans
      (mul_le_mul_of_nonneg_left (hmono_A A₁ (Finset.filter_subset _ A)) (by positivity))
  set P_sw := P.image swapPlane
  set A₂_sw := A₂.image swapPlane
  have hcard_sw :
      ((P ×ˢ A₂).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card =
        ((P_sw ×ˢ A₂_sw).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card := by
    let g := fun pa : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (swapPlane pa.1, swapPlane pa.2)
    have hg_inj : Function.Injective g := fun x y hxy ↦ Prod.ext
      (swapPlane_involutive.injective (congrArg Prod.fst hxy))
      (swapPlane_involutive.injective (congrArg Prod.snd hxy))
    rw [← Finset.card_image_of_injective _ hg_inj]; congr 1; ext ⟨p', a'⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, P_sw, A₂_sw, g]
    constructor
    · rintro ⟨⟨p, a⟩, ⟨⟨hp, ha⟩, hineq⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨⟨⟨p, hp, rfl⟩, ⟨a, ha, rfl⟩⟩, by rwa [swapPlane_inner]⟩
    · rintro ⟨⟨⟨p, hp, rfl⟩, ⟨a, ha, rfl⟩⟩, hineq⟩
      rw [swapPlane_inner] at hineq; exact ⟨(p, a), ⟨⟨hp, ha⟩, hineq⟩, rfl⟩
  have hbound₂ : (((P ×ˢ A₂).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
      C₁ * η ^ (-(fuRenExp d) - ε) * (K_P * K_L) ^ (fuRenExp d) *
        ((P.card : ℝ) * (A.card : ℝ)) ^ (1 - fuRenExp d) := by
    rw [hcard_sw]
    have hb := hsec η K_P K_L s P_sw A₂_sw hη0 hη1 hKP hKL hs
      (fun _ hp' ↦ by
        rcases Finset.mem_image.mp hp' with ⟨p, hp, rfl⟩; rw [swapPlane_norm]; exact hP_norm p hp)
      (fun _ ha' ↦ by
        rcases Finset.mem_image.mp ha' with ⟨a, ha, rfl⟩
        have hnot : ¬ |a 0| ≤ |a 1| := (Finset.mem_filter.mp ha).2
        refine ⟨by rw [swapPlane_norm]; exact (hA_ann a (Finset.mem_of_mem_filter a ha)).1,
          by rw [swapPlane_norm]; exact (hA_ann a (Finset.mem_of_mem_filter a ha)).2, ?_⟩
        simp only [swapPlane, mkPlane_apply_zero, mkPlane_apply_one]; linarith)
      (by rw [Finset.coe_image]
          exact (swapPlane_isometry.isKatzTaoSet_image swapPlane_involutive.bijective).mpr hP_KT)
      (by rw [Finset.coe_image]
          exact (swapPlane_isometry.isKatzTaoSet_image swapPlane_involutive.bijective).mpr
            (hA_KT.mono_subset (Finset.coe_subset.mpr (Finset.filter_subset _ A))))
    rw [Finset.card_image_of_injective P swapPlane_involutive.injective,
      Finset.card_image_of_injective A₂ swapPlane_involutive.injective] at hb
    exact hb.trans
      (mul_le_mul_of_nonneg_left (hmono_A A₂ (Finset.filter_subset _ A)) (by positivity))
  have hsplit_real :
      (((P ×ˢ A).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
        (((P ×ˢ A₁).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) +
        (((P ×ˢ A₂).filter (fun pa ↦ |⟪pa.2, pa.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) := by
    exact_mod_cast hsplit
  linarith

/-- Symmetric specialization of `Metric.fuRen_dual_line_incidence` for a single Katz–Tao set
$A \subseteq \{x \in \mathbb{R}^2 : R_{\min} \le \|x\| \le R_{\max}\}$. -/
theorem fuRen_dual_line_incidence_self
    {d ε R_min R_max C_tol : ℝ} (hd0 : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (hRmin : 0 < R_min) (hR : R_min ≤ R_max) (hCtol : 0 < C_tol) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η K s : ℝ) (A : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K → (s = 1 ∨ s = -1) →
        (∀ a ∈ A, R_min ≤ ‖a‖ ∧ ‖a‖ ≤ R_max) →
        Metric.IsKatzTaoSet η d K (A : Set (EuclideanSpace ℝ (Fin 2))) →
        (((A ×ˢ A).filter (fun ab ↦ |⟪ab.2, ab.1⟫_ℝ - s| ≤ C_tol * η)).card : ℝ) ≤
          C * η ^ (-(fuRenExp d) - ε) * K ^ (2 * fuRenExp d) *
            (A.card : ℝ) ^ (2 * (1 - fuRenExp d)) := by
  obtain ⟨C, hC_pos, hdual⟩ := fuRen_dual_line_incidence hd0 hd2 hε hRmin hR hCtol
  refine ⟨C, hC_pos, fun η K s A hη0 hη1 hK hs hA_ann hA_KT ↦ ?_⟩
  have h := hdual η K K s A A hη0 hη1 hK hK hs (fun a ha ↦ (hA_ann a ha).2) hA_ann hA_KT hA_KT
  rw [← sq, ← Real.rpow_natCast K 2, ← Real.rpow_mul hK, ← sq, ← Real.rpow_natCast (A.card : ℝ) 2,
    ← Real.rpow_mul (Nat.cast_nonneg _)] at h
  simpa only [Nat.cast_ofNat] using h

end FuRenCorollaries

/-! ### base case (under standard Lean axioms), necessity of Katz–Tao, and sharpness at $d = 2$ -/

section SharpnessCounterexamples

/-- **Unconditional under standard Lean axioms $d = 0$ base case of the Fu–Ren planar point–tube
  incidence
  bound.**
For every $\varepsilon > 0$, the Fu–Ren incidence inequality at $d = 0$ holds with constant $C = 1$:
a Katz–Tao $(\eta, 0, K)$-set inside $\overline{B}(0, 1)$ has cardinality at most $K$. -/
theorem fuRen_planar_tube_incidence_zero {ε : ℝ} (hε : 0 < ε) :
    ∀ (η K_P K_L : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L →
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      Metric.IsKatzTaoSet η 0 K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
      Metric.IsKatzTaoSet η 0 K_L (L : Set (EuclideanSpace ℝ (Fin 2))) →
      (slopeTubeIncidences η P L : ℝ) ≤
        1 * η ^ (-(fuRenExp 0) - ε) * (K_P * K_L) ^ (fuRenExp 0) *
          ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp 0) := by
  intro η K_P K_L P L hη0 hη1 hKP hKL hP_ball hL_ball hP_KT hL_KT
  have hP_le : (P.card : ℝ) ≤ 1 * K_P := by
    simpa only [Real.rpow_zero, mul_one, one_mul] using
      card_le_of_isKatzTaoSet_closedBall hη1.le hP_ball hP_KT
  have hL_le : (L.card : ℝ) ≤ 1 * K_L := by
    simpa only [Real.rpow_zero, mul_one, one_mul] using
      card_le_of_isKatzTaoSet_closedBall hη1.le hL_ball hL_KT
  have hI_le : (slopeTubeIncidences η P L : ℝ) ≤ (P.card : ℝ) * (L.card : ℝ) := by
    exact_mod_cast slopeTubeIncidences_le_card_mul_card η P L
  have h := trivial_incidence_le_fuRen_rhs 0 hη0 hη1 zero_lt_one hKP hKL
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hP_le hL_le hI_le hε
  simpa only [Real.one_rpow] using h

/-- **Counterexample #1 (Necessity of the Katz–Tao hypothesis).** Without the Katz–Tao condition
on $P$ and $L$, no uniform power-saving bound of the Fu–Ren form can hold: for every
$d, \varepsilon \in \mathbb{R}$, $C > 0$, and $\eta > 0$, there exist finite sets
$P, L \subseteq \overline{B}(0, 1) \subset \mathbb{R}^2$ such that
$$I_\eta(P, L) > C\,\eta^{-\theta(d) - \varepsilon}\,(\# P \cdot \# L)^{1 - \theta(d)}.$$ -/
theorem not_fuRen_bound_without_katzTao {d ε C η : ℝ} (hC : 0 < C) (hη0 : 0 < η) :
    ∃ P L : Finset (EuclideanSpace ℝ (Fin 2)),
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      C * η ^ (-(fuRenExp d) - ε) * ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp d) <
        (slopeTubeIncidences η P L : ℝ) := by
  classical
  set θ : ℝ := fuRenExp d
  have hθ_pos : 0 < θ := fuRenExp_pos d
  set B : ℝ := C * η ^ (-θ - ε)
  have hB_pos : 0 < B := mul_pos hC (Real.rpow_pos_of_pos hη0 _)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 1 (B ^ (1 / (2 * θ))))
  have hN_pos : 0 < N := by
    exact_mod_cast (zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hN_gt))
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set r : ℝ := min 1 η
  have hr_pos : 0 < r := lt_min zero_lt_one hη0
  let pt : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ mkPlane ((k : ℝ) * r / (2 * (N : ℝ))) 0
  let ln : ℕ → EuclideanSpace ℝ (Fin 2) := fun j ↦ mkPlane ((j : ℝ) / (N : ℝ)) 0
  have hpt_inj : Function.Injective pt := fun a b hab ↦ by
    have h0 := congrArg (fun v ↦ v 0) hab; simp only [pt, mkPlane_apply_zero] at h0
    exact Nat.cast_injective ((mul_left_inj' hr_pos.ne').mp ((div_left_inj₀ (by positivity)).mp h0))
  have hln_inj : Function.Injective ln := fun a b hab ↦ by
    have h0 := congrArg (fun v ↦ v 0) hab; simp only [ln, mkPlane_apply_zero] at h0
    exact Nat.cast_injective ((div_left_inj₀ hN_real_pos.ne').mp h0)
  let P : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range N).image pt
  let L : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range N).image ln
  have hP_card : P.card = N := by rw [Finset.card_image_of_injective _ hpt_inj, Finset.card_range]
  have hL_card : L.card = N := by rw [Finset.card_image_of_injective _ hln_inj, Finset.card_range]
  refine ⟨P, L, ?_, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_sq_le zero_le_one ?_
    simp only [pt, mkPlane_apply_zero, mkPlane_apply_one, zero_pow two_ne_zero, add_zero]
    have hle1 : (k : ℝ) * r / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [min_le_left (1 : ℝ) η]
    nlinarith [show 0 ≤ (k : ℝ) * r / (2 * (N : ℝ)) by positivity]
  · intro ℓ hℓ; rcases Finset.mem_image.mp hℓ with ⟨j, hj, rfl⟩
    have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
    rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_sq_le zero_le_one ?_
    simp only [ln, mkPlane_apply_zero, mkPlane_apply_one, zero_pow two_ne_zero, add_zero]
    nlinarith [(div_le_one hN_real_pos).mpr hj_le, show 0 ≤ (j : ℝ) / (N : ℝ) by positivity]
  · have hall : slopeTubeIncidences η P L = N * N := by
      rw [slopeTubeIncidences_eq_card_filter,
        show N * N = P.card * L.card by rw [hP_card, hL_card], ← Finset.card_product]
      congr 1; rw [Finset.filter_eq_self]
      intro pℓ hpℓ
      rcases Finset.mem_product.mp hpℓ with ⟨hp, hℓ⟩
      rcases Finset.mem_image.mp hp with ⟨k, hk, hpk⟩
      rcases Finset.mem_image.mp hℓ with ⟨j, hj, hℓj⟩
      rw [← hpk, ← hℓj, mem_cthickening_slopeLine_iff hη0.le]
      simp only [pt, ln, mkPlane_apply_zero, mkPlane_apply_one, add_zero, zero_sub, abs_neg]
      have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hk).le
      have hj_le : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
      have hprod_le : |(j : ℝ) / (N : ℝ) * ((k : ℝ) * r / (2 * (N : ℝ)))| ≤ η := by
        rw [abs_of_nonneg (by positivity)]
        have hj1 : (j : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_real_pos).mpr hj_le
        have hk1 : (k : ℝ) * r / (2 * (N : ℝ)) ≤ r := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        exact (mul_le_mul hj1 hk1 (by positivity) zero_le_one).trans
          (by linarith [min_le_right 1 η])
      exact hprod_le.trans (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_sqrt_one_add_sq _) hη0.le)
    rw [hall, hP_card, hL_card, Nat.cast_mul]
    have hB_lt : B < ((N : ℝ) * (N : ℝ)) ^ θ := by
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hB_pos.le _)
        (lt_of_le_of_lt (le_max_right _ _) hN_gt) (by positivity : 0 < 2 * θ)
      rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel (by positivity), Real.rpow_one] at h2
      rwa [show (N : ℝ) ^ (2 * θ) = ((N : ℝ) * (N : ℝ)) ^ θ by
        rw [← sq, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_real_pos.le]; norm_num] at h2
    have hNN_pos : 0 < (N : ℝ) * (N : ℝ) := mul_pos hN_real_pos hN_real_pos
    calc C * η ^ (-θ - ε) * ((N : ℝ) * (N : ℝ)) ^ (1 - θ)
        < ((N : ℝ) * (N : ℝ)) ^ θ * ((N : ℝ) * (N : ℝ)) ^ (1 - θ) :=
          mul_lt_mul_of_pos_right hB_lt (Real.rpow_pos_of_pos hNN_pos _)
      _ = (N : ℝ) * (N : ℝ) := by rw [← Real.rpow_add hNN_pos, add_sub_cancel, Real.rpow_one]

/-- Shared asymptotic sharpness lemma on the planar $\eta$-grid $G_m$: whenever
$\alpha + 4 \beta < 3$, any upper bound of the form
$C \eta^{-\alpha} (9 \cdot 9)^\gamma (\# P \cdot \# L)^\beta$ is violated by $P = L = G_m$
for sufficiently large $m$. -/
private lemma planar_grid_violates_exponents {α β γ C : ℝ} (hC : 0 < C)
    (hexp : α + 4 * β < 3) :
    ∃ (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < η ∧ η < 1 ∧
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Metric.IsKatzTaoSet η 2 9 (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.IsKatzTaoSet η 2 9 (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      C * η ^ (-α) * (9 * 9 : ℝ) ^ γ * ((P.card : ℝ) * (L.card : ℝ)) ^ β <
        (slopeTubeIncidences η P L : ℝ) := by
  set δ : ℝ := 3 - (α + 4 * β)
  have hδ_pos : 0 < δ := sub_pos.mpr hexp
  set B : ℝ := C * (4 : ℝ) ^ α * (9 * 9 : ℝ) ^ γ * (16 : ℝ) ^ β
  have hB_pos : 0 < B := by positivity
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 1 ((B / 4) ^ (1 / δ)))
  have hm_pos : 0 < m := by
    exact_mod_cast (zero_lt_one.trans (lt_of_le_of_lt (le_max_left _ _) hm_gt))
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  obtain ⟨G, hG_card, hG_ball, hG_KT, hG_inc⟩ :=
    exists_planar_grid_isKatzTaoSet_and_slopeTubeIncidences hm_pos
  set M : ℕ := 2 * m
  set η : ℝ := (2 * (M : ℝ))⁻¹
  have hη_eq : η = (4 * (m : ℝ))⁻¹ := by dsimp only [η, M]; push_cast; ring_nf
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_lt1 : η < 1 := by
    rw [hη_eq, inv_lt_one₀ (by positivity)]
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos]
  refine ⟨η, G, G, hη_pos, hη_lt1, hG_ball, hG_ball, hG_KT, hG_KT, ?_⟩
  have hcard_prod : (G.card : ℝ) * (G.card : ℝ) = 16 * (m : ℝ) ^ (4 : ℝ) := by
    rw [hG_card]; dsimp only [M]; push_cast
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  have hη_pow : η ^ (-α) = (4 : ℝ) ^ α * (m : ℝ) ^ α := by
    rw [hη_eq, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
      Real.mul_rpow (by norm_num) hm_real_pos.le]
  have hcard_pow : ((G.card : ℝ) * (G.card : ℝ)) ^ β = (16 : ℝ) ^ β * (m : ℝ) ^ (4 * β) := by
    rw [hcard_prod, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hm_real_pos.le _),
      ← Real.rpow_mul hm_real_pos.le]
  have hlhs_eq : C * η ^ (-α) * (9 * 9 : ℝ) ^ γ * ((G.card : ℝ) * (G.card : ℝ)) ^ β =
      B * (m : ℝ) ^ (α + 4 * β) := by
    rw [hη_pow, hcard_pow, Real.rpow_add hm_real_pos]; dsimp only [B]; ring
  have hB_lt : B < 4 * (m : ℝ) ^ δ := by
    have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _)
      (lt_of_le_of_lt (le_max_right _ _) hm_gt) hδ_pos
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h2
    linarith
  have hm_pow_eq : (m : ℝ) ^ δ * (m : ℝ) ^ (α + 4 * β) = (m : ℝ) ^ 3 := by
    rw [← Real.rpow_add hm_real_pos,
      show δ + (α + 4 * β) = (3 : ℕ) by dsimp only [δ]; norm_num, Real.rpow_natCast]
  rw [hlhs_eq]
  calc B * (m : ℝ) ^ (α + 4 * β)
      < (4 * (m : ℝ) ^ δ) * (m : ℝ) ^ (α + 4 * β) :=
        mul_lt_mul_of_pos_right hB_lt (Real.rpow_pos_of_pos hm_real_pos _)
    _ = 4 * (m : ℝ) ^ 3 := by rw [mul_assoc, hm_pow_eq]
    _ ≤ (slopeTubeIncidences η G G : ℝ) := by exact_mod_cast hG_inc

/-- **Counterexample #2 (Sharpness of `Metric.fuRenExp 2 = 1 / 3` at $d = 2$, $\eta$-exponent).**
On a planar $\eta$-grid inside $\overline{B}(0, 1)$, both sets are Katz–Tao $(\eta, 2, 9)$-sets
with $\# P = \# L \asymp \eta^{-2}$ and $I_\eta(P, L) \gtrsim \eta^{-3}$. Consequently, at fixed
cardinality exponent $1 - \mathrm{fuRenExp}(2) = 2 / 3$, the $\eta$-loss exponent
$\mathrm{fuRenExp}(2) = 1 / 3$ cannot be replaced by any strictly smaller $\alpha < 1 / 3$:
for every $\alpha < \mathrm{fuRenExp}(2)$ and $C > 0$, there exist $\eta \in (0, 1)$ and
Katz–Tao $(\eta, 2, 9)$-sets $P, L \subseteq \overline{B}(0, 1)$ violating the bound. -/
theorem fuRenExp_two_sharp {α C : ℝ} (hα : α < fuRenExp 2) (hC : 0 < C) :
    ∃ (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < η ∧ η < 1 ∧
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Metric.IsKatzTaoSet η 2 9 (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.IsKatzTaoSet η 2 9 (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      C * η ^ (-α) * (9 * 9 : ℝ) ^ (fuRenExp 2) *
          ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp 2) <
        (slopeTubeIncidences η P L : ℝ) :=
  planar_grid_violates_exponents hC (by rw [fuRenExp_two] at hα ⊢; linarith)

/-- **Unconditional under standard Lean axioms negative witness at $d = 2$ for $\varepsilon < 0$.**
For every $\varepsilon < 0$, no constant $C > 0$ can satisfy the Fu–Ren planar point–tube incidence
inequality at $d = 2$ with loss $\varepsilon$ (the planar $\eta$-grid refutes any $\eta$-exponent
strictly smaller than `Metric.fuRenExp 2 = 1 / 3`). -/
theorem not_fuRen_planar_tube_incidence_two_of_neg {ε : ℝ} (hε : ε < 0) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ (η K_P K_L : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
        0 < η → η < 1 → 0 ≤ K_P → 0 ≤ K_L →
        (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        Metric.IsKatzTaoSet η 2 K_P (P : Set (EuclideanSpace ℝ (Fin 2))) →
        Metric.IsKatzTaoSet η 2 K_L (L : Set (EuclideanSpace ℝ (Fin 2))) →
        (slopeTubeIncidences η P L : ℝ) ≤
          C * η ^ (-(fuRenExp 2) - ε) * (K_P * K_L) ^ (fuRenExp 2) *
            ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - fuRenExp 2) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨η, P, L, hη0, hη1, hP_ball, hL_ball, hP_KT, hL_KT, hlt⟩ :=
    fuRenExp_two_sharp (α := fuRenExp 2 + ε) (by linarith) hC_pos
  have hle := hbound η 9 9 P L hη0 hη1 (by norm_num) (by norm_num) hP_ball hL_ball hP_KT hL_KT
  rw [show -(fuRenExp 2 + ε) = -(fuRenExp 2) - ε by ring] at hlt
  linarith

/-- **Counterexample #2b (Sharpness of the joint saving exponent at $d = 2$).**
On the same planar $\eta$-grid, the joint Fu–Ren saving exponent
$\theta = 1 / 3 = \mathrm{fuRenExp}(2)$ in
$\eta^{-\theta} (K_P K_L)^{\theta} (\# P \cdot \# L)^{1 - \theta}$ cannot be increased to any
strictly larger saving exponent $\theta' > 1 / 3$: for every $\theta' > \mathrm{fuRenExp}(2)$ and
every $C > 0$, there exist $\eta \in (0, 1)$ and Katz–Tao $(\eta, 2, 9)$-sets
$P, L \subseteq \overline{B}(0, 1)$ violating the bound with exponent $\theta'$. -/
theorem fuRenExp_two_joint_sharp {θ' C : ℝ} (hθ' : fuRenExp 2 < θ') (hC : 0 < C) :
    ∃ (η : ℝ) (P L : Finset (EuclideanSpace ℝ (Fin 2))),
      0 < η ∧ η < 1 ∧
      (∀ p ∈ P, p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (∀ ℓ ∈ L, ℓ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Metric.IsKatzTaoSet η 2 9 (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Metric.IsKatzTaoSet η 2 9 (L : Set (EuclideanSpace ℝ (Fin 2))) ∧
      C * η ^ (-θ') * (9 * 9 : ℝ) ^ θ' * ((P.card : ℝ) * (L.card : ℝ)) ^ (1 - θ') <
        (slopeTubeIncidences η P L : ℝ) :=
  planar_grid_violates_exponents hC (by rw [fuRenExp_two] at hθ'; linarith)

end SharpnessCounterexamples

end Metric

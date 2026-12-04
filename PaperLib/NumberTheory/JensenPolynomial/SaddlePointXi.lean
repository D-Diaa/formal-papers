module

public import PaperLib.Analysis.SpecialFunctions.StirlingAppell
public import PaperLib.NumberTheory.JensenPolynomial.LaplaceSaddle
public import PaperLib.NumberTheory.JensenPolynomial.XiMoments
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Saddle-Point Parameters and Rational Asymptotic Coefficients for Riemann's $F(x)$

This module constructs the saddle-point root function $L(x)$, normalized curvature $K(x)$,
saddle-point prefactor, and the constructive rational function sequence $b_k \in \mathbb{Q}(L)$
appearing in the all-orders saddle-point asymptotic expansion
of Riemann's theta moment integral
$$F(x) = \int_1^\infty (\log t)^x\,t^{-3/4}\,\psi(t)\,dt \qquad (x > 0),$$
where $L = L(x)$ is the unique positive root of $x = L(\pi e^L + \frac{3}{4})$ and each
$b_k \in \mathbb{Q}(L)$ is a rational function with denominator $(L + 1)^{3 k}$ and explicit first
coefficient
$$b_1(L) = \frac{2 L^4 + 9 L^3 + 16 L^2 + 6 L + 2}{24 (L + 1)^3}.$$

## Main Definitions

* `riemannThetaSaddleMap`: the strictly increasing map $L \mapsto L(\pi e^L + 3/4)$ on
  $[0, \infty)$.
* `riemannThetaSaddleL`: the unique positive solution $L = L(x)$ of $L(\pi e^L + 3/4) = x$ for
  $x > 0$ (and `0` for $x \le 0$).
* `riemannThetaSaddleK`: the normalized saddle curvature
  $K(x) = (L(x)^{-1} + L(x)^{-2}) x - \frac{3}{4} = \frac{(1 + L) x - \frac{3}{4} L^2}{L^2}$.
* `riemannThetaPrefactor`: the saddle-point main-term prefactor
  $\sqrt{2\pi}\,\frac{L^{x + 1}}{\sqrt{(1 + L) x - \frac{3}{4} L^2}}\,e^{L/4 - x/L + 3/4}$.
* `riemannThetaAsympNum`, `riemannThetaAsympRat`, `riemannThetaAsympCoeff`: the numerator polynomial
  $P_k \in \mathbb{Q}[X]$ of degree $\le 4 k$, rational function $b_k = P_k(X)/(X + 1)^{3 k} \in
  \mathbb{Q}(X)$, and real evaluation $b_k(L) = P_k(L)/(L + 1)^{3 k}$.

## Main Results

* `existsUnique_riemannThetaSaddleL`, `contDiffOn_riemannThetaSaddleL`,
  `hasDerivAt_riemannThetaSaddleL`, `tendsto_riemannThetaSaddleL_div_log_div_log`:
  existence, uniqueness, $C^\infty$ smoothness, exact derivative $L'(x) = (L(x) K(x))^{-1}$, and
  logarithmic asymptotic $L(x) \sim \log(x / \log x)$.
* `riemannThetaAsympCoeff_zero`, `riemannThetaAsympCoeff_one`, `riemannThetaAsympRat_one`:
  $b_0(L) = 1$ and $b_1(L) = \frac{2 L^4 + 9 L^3 + 16 L^2 + 6 L + 2}{24 (L + 1)^3}$.
* `exists_abs_riemannThetaAsympCoeff_le` and `truncExpPoly_saddlePhasePolyR_coeff_eq`:
  degree bound $\deg P_k \le 4 k$ (`|b_k(L)| \le C_k (L + 1)^k`) and polynomial coefficient
  correspondence for the truncated saddle exponential.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set Topology
open scoped Polynomial ContDiff

/-! ### 1. The Saddle-Point Function $L(x)$, Smoothness, and Logarithmic Asymptotics -/

/-- The saddle-point defining function $\Phi(L) = L(\pi e^L + 3/4)$. -/
noncomputable def riemannThetaSaddleMap (L : ℝ) : ℝ :=
  L * (Real.pi * Real.exp L + 3 / 4)

/-- Definitional formula for `riemannThetaSaddleMap`. -/
theorem riemannThetaSaddleMap_def (L : ℝ) :
    riemannThetaSaddleMap L = L * (Real.pi * Real.exp L + 3 / 4) :=
  rfl

/-- At `L = 0`, `riemannThetaSaddleMap 0 = 0`. -/
@[simp]
theorem riemannThetaSaddleMap_zero : riemannThetaSaddleMap 0 = 0 := by
  simp [riemannThetaSaddleMap_def]

/-- Smoothness of `riemannThetaSaddleMap` on `ℝ`. -/
theorem contDiff_riemannThetaSaddleMap {n : WithTop ℕ∞} :
    ContDiff ℝ n riemannThetaSaddleMap := by
  rw [show riemannThetaSaddleMap = fun L : ℝ ↦ L * (Real.pi * Real.exp L + 3 / 4) from rfl]
  fun_prop

/-- Exact strict derivative $\Phi'(L) = \pi (1 + L) e^L + 3/4$ on `ℝ`. -/
theorem hasStrictDerivAt_riemannThetaSaddleMap (L : ℝ) :
    HasStrictDerivAt riemannThetaSaddleMap (Real.pi * (1 + L) * Real.exp L + 3 / 4) L := by
  have hd : HasDerivAt riemannThetaSaddleMap (Real.pi * (1 + L) * Real.exp L + 3 / 4) L := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.pi * Real.exp u + 3 / 4)
        (Real.pi * Real.exp L) L := by
      simpa using ((Real.hasDerivAt_exp L).const_mul Real.pi).add_const (3 / 4 : ℝ)
    have hmul := (hasDerivAt_id L).mul h1
    rw [show (1 : ℝ) * (Real.pi * Real.exp L + 3 / 4) + id L * (Real.pi * Real.exp L) =
      Real.pi * (1 + L) * Real.exp L + 3 / 4 by dsimp [id]; ring] at hmul
    exact hmul
  exact (contDiff_riemannThetaSaddleMap (n := 1)).contDiffAt.hasStrictDerivAt hd one_ne_zero

/-- Strict monotonicity of `riemannThetaSaddleMap` on `[0, ∞)`. -/
theorem strictMonoOn_riemannThetaSaddleMap :
    StrictMonoOn riemannThetaSaddleMap (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (contDiff_riemannThetaSaddleMap (n := 0)).continuous.continuousOn fun L hL ↦ ?_
  have hL0 : 0 < L := by simpa [interior_Ici] using hL
  rw [(hasStrictDerivAt_riemannThetaSaddleMap L).hasDerivAt.deriv]
  positivity

/-- For every `x > 0`, there exists a unique `L > 0` such that `L * (π * exp L + 3 / 4) = x`. -/
theorem existsUnique_riemannThetaSaddleL {x : ℝ} (hx : 0 < x) :
    ∃! L : ℝ, 0 < L ∧ riemannThetaSaddleMap L = x := by
  let B : ℝ := (4 / 3) * x
  have hB_pos : 0 < B := by positivity
  have h0 : riemannThetaSaddleMap 0 ≤ x := by simp [hx.le]
  have hB : x ≤ riemannThetaSaddleMap B := by
    rw [riemannThetaSaddleMap_def]
    have hexp_nn : 0 ≤ Real.pi * Real.exp B := by positivity
    nlinarith [show B * (3 / 4) = x by dsimp [B]; ring]
  have hmem : x ∈ Set.Icc (riemannThetaSaddleMap 0) (riemannThetaSaddleMap B) := ⟨h0, hB⟩
  obtain ⟨L, hL_mem, hL_eq⟩ := intermediate_value_Icc hB_pos.le
    (contDiff_riemannThetaSaddleMap (n := 0)).continuous.continuousOn hmem
  have hL_pos : 0 < L := by
    rcases eq_or_lt_of_le hL_mem.1 with rfl | hpos
    · rw [riemannThetaSaddleMap_zero] at hL_eq; linarith
    · exact hpos
  refine ⟨L, ⟨hL_pos, hL_eq⟩, fun L' ⟨hL'_pos, hL'_eq⟩ ↦ ?_⟩
  exact strictMonoOn_riemannThetaSaddleMap.injOn hL'_pos.le hL_pos.le (hL'_eq.trans hL_eq.symm)

/-- The saddle-point parameter $L(x)$ solving $L(\pi e^L + 3/4) = x$ for $x > 0$ (and `0` for
$x \le 0$). -/
noncomputable def riemannThetaSaddleL (x : ℝ) : ℝ :=
  if hx : 0 < x then Classical.choose (existsUnique_riemannThetaSaddleL hx).exists else 0

/-- Definitional formula for `riemannThetaSaddleL`. -/
theorem riemannThetaSaddleL_def (x : ℝ) :
    riemannThetaSaddleL x =
      if hx : 0 < x then Classical.choose (existsUnique_riemannThetaSaddleL hx).exists else 0 :=
  rfl

/-- For `x ≤ 0`, `riemannThetaSaddleL x = 0`. -/
theorem riemannThetaSaddleL_of_nonpos {x : ℝ} (hx : x ≤ 0) : riemannThetaSaddleL x = 0 := by
  have hnot : ¬ (0 < x) := not_lt.mpr hx
  simp [riemannThetaSaddleL_def, hnot]

/-- Positivity `0 < riemannThetaSaddleL x` for `x > 0`. -/
theorem riemannThetaSaddleL_pos {x : ℝ} (hx : 0 < x) : 0 < riemannThetaSaddleL x := by
  simp only [riemannThetaSaddleL_def, hx, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_riemannThetaSaddleL hx).exists).1

/-- Defining equation `L(x) * (π * exp (L(x)) + 3 / 4) = x` for `x > 0`. -/
theorem riemannThetaSaddleL_spec {x : ℝ} (hx : 0 < x) :
    riemannThetaSaddleL x * (Real.pi * Real.exp (riemannThetaSaddleL x) + 3 / 4) = x := by
  have h : riemannThetaSaddleMap (riemannThetaSaddleL x) = x := by
    simp only [riemannThetaSaddleL_def, hx, ↓reduceDIte]
    exact (Classical.choose_spec (existsUnique_riemannThetaSaddleL hx).exists).2
  rwa [riemannThetaSaddleMap_def] at h

/-- Characterization `riemannThetaSaddleL x = L ↔ L * (π * exp L + 3 / 4) = x` for `x > 0` and
`L > 0`. -/
theorem riemannThetaSaddleL_eq_iff {x L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    riemannThetaSaddleL x = L ↔ L * (Real.pi * Real.exp L + 3 / 4) = x := by
  refine ⟨fun h ↦ h ▸ riemannThetaSaddleL_spec hx, fun heq ↦ ?_⟩
  exact (existsUnique_riemannThetaSaddleL hx).unique
    ⟨riemannThetaSaddleL_pos hx, riemannThetaSaddleL_spec hx⟩ ⟨hL, heq⟩

/-- Left-inverse identity `riemannThetaSaddleL (riemannThetaSaddleMap L) = L` for `L > 0`. -/
theorem riemannThetaSaddleL_map {L : ℝ} (hL : 0 < L) :
    riemannThetaSaddleL (riemannThetaSaddleMap L) = L := by
  have hx : 0 < riemannThetaSaddleMap L := by rw [riemannThetaSaddleMap_def]; positivity
  exact (riemannThetaSaddleL_eq_iff hx hL).mpr rfl

/-- Strict monotonicity of `riemannThetaSaddleL` on `(0, ∞)`. -/
theorem strictMonoOn_riemannThetaSaddleL :
    StrictMonoOn riemannThetaSaddleL (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hLx : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
  have hLy : 0 < riemannThetaSaddleL y := riemannThetaSaddleL_pos hy
  by_contra hnot
  have hle : riemannThetaSaddleL y ≤ riemannThetaSaddleL x := not_lt.mp hnot
  have hmap_le : riemannThetaSaddleMap (riemannThetaSaddleL y) ≤
      riemannThetaSaddleMap (riemannThetaSaddleL x) :=
    strictMonoOn_riemannThetaSaddleMap.monotoneOn hLy.le hLx.le hle
  rw [riemannThetaSaddleMap_def, riemannThetaSaddleL_spec hy,
    riemannThetaSaddleMap_def, riemannThetaSaddleL_spec hx] at hmap_le
  linarith

/-- Normalized saddle curvature $K(x) = (L(x)^{-1} + L(x)^{-2}) x - 3/4$. -/
noncomputable def riemannThetaSaddleK (x : ℝ) : ℝ :=
  ((riemannThetaSaddleL x)⁻¹ + ((riemannThetaSaddleL x) ^ 2)⁻¹) * x - 3 / 4

/-- Definitional formula for `riemannThetaSaddleK`. -/
theorem riemannThetaSaddleK_def (x : ℝ) :
    riemannThetaSaddleK x =
      ((riemannThetaSaddleL x)⁻¹ + ((riemannThetaSaddleL x) ^ 2)⁻¹) * x - 3 / 4 :=
  rfl

/-- Rational-expression identity
`riemannThetaSaddleK x = ((1 + L) * x - 3 / 4 * L ^ 2) / L ^ 2` for `x > 0`. -/
theorem riemannThetaSaddleK_eq_div {x : ℝ} (hx : 0 < x) :
    riemannThetaSaddleK x =
      ((1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2) /
        (riemannThetaSaddleL x) ^ 2 := by
  have hL : riemannThetaSaddleL x ≠ 0 := (riemannThetaSaddleL_pos hx).ne'
  rw [riemannThetaSaddleK_def]
  field_simp [hL]
  ring

/-- Fundamental positivity and lower bound `(1 + L) * x - 3 / 4 * L ^ 2 > L * x > 0` for all
`x > 0`. -/
theorem mul_lt_saddleDiscriminant {x : ℝ} (hx : 0 < x) :
    riemannThetaSaddleL x * x <
      (1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2 := by
  set L : ℝ := riemannThetaSaddleL x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hspec : x = L * (Real.pi * Real.exp L + 3 / 4) := (riemannThetaSaddleL_spec hx).symm
  have hexp : 1 + L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
  have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have h1 : 2 * (1 + L) ≤ Real.pi * Real.exp L := by
    calc
      2 * (1 + L) ≤ Real.pi * (1 + L) := mul_le_mul_of_nonneg_right hpi.le (by positivity)
      _ ≤ Real.pi * Real.exp L := mul_le_mul_of_nonneg_left hexp Real.pi_pos.le
  have hx_ge : L * (2 * (1 + L) + 3 / 4) ≤ x := by
    rw [hspec]
    exact mul_le_mul_of_nonneg_left (by linarith) hL.le
  nlinarith

/-- Strict bounds `x / L < riemannThetaSaddleK x < (1 + L) * x / L ^ 2` and positivity of
`riemannThetaSaddleK x` for all `x > 0`. -/
theorem riemannThetaSaddleK_bounds {x : ℝ} (hx : 0 < x) :
    0 < riemannThetaSaddleK x ∧
      x / riemannThetaSaddleL x < riemannThetaSaddleK x ∧
      riemannThetaSaddleK x < (1 + riemannThetaSaddleL x) * x / (riemannThetaSaddleL x) ^ 2 := by
  set L : ℝ := riemannThetaSaddleL x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hdisc := mul_lt_saddleDiscriminant hx
  rw [riemannThetaSaddleK_eq_div hx]
  have h1 : x / L < ((1 + L) * x - 3 / 4 * L ^ 2) / L ^ 2 := by
    rw [div_lt_div_iff₀ hL (sq_pos_of_pos hL)]
    nlinarith
  have h2 : ((1 + L) * x - 3 / 4 * L ^ 2) / L ^ 2 < (1 + L) * x / L ^ 2 := by
    refine div_lt_div_of_pos_right ?_ (sq_pos_of_pos hL)
    nlinarith [sq_pos_of_pos hL]
  exact ⟨lt_trans (by positivity) h1, h1, h2⟩

/-- Connection between `riemannThetaSaddleK x` and $\Phi'(L(x))$:
`π * (1 + L) * exp L + 3 / 4 = L * K(x)` for `x > 0`. -/
theorem saddleMap_deriv_eq_mul_K {x : ℝ} (hx : 0 < x) :
    Real.pi * (1 + riemannThetaSaddleL x) * Real.exp (riemannThetaSaddleL x) + 3 / 4 =
      riemannThetaSaddleL x * riemannThetaSaddleK x := by
  set L : ℝ := riemannThetaSaddleL x
  have hL : L ≠ 0 := (riemannThetaSaddleL_pos hx).ne'
  have hspec : L * (Real.pi * Real.exp L + 3 / 4) = x := riemannThetaSaddleL_spec hx
  have hpie : Real.pi * Real.exp L = x / L - 3 / 4 := by
    field_simp [hL]
    linarith
  rw [riemannThetaSaddleK_eq_div hx,
    show Real.pi * (1 + L) * Real.exp L = (1 + L) * (Real.pi * Real.exp L) by ring, hpie]
  change (1 + L) * (x / L - 3 / 4) + 3 / 4 = L * (((1 + L) * x - 3 / 4 * L ^ 2) / L ^ 2)
  field_simp [hL]
  ring

/-- Exact strict derivative `L'(x) = (L(x) * K(x))⁻¹` for every `x > 0`. -/
theorem hasStrictDerivAt_riemannThetaSaddleL {x : ℝ} (hx : 0 < x) :
    HasStrictDerivAt riemannThetaSaddleL (1 / (riemannThetaSaddleL x * riemannThetaSaddleK x))
      x := by
  set L : ℝ := riemannThetaSaddleL x
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have hK : 0 < riemannThetaSaddleK x := (riemannThetaSaddleK_bounds hx).1
  have hd_map := hasStrictDerivAt_riemannThetaSaddleMap L
  rw [saddleMap_deriv_eq_mul_K hx] at hd_map
  have hleft : ∀ᶠ u in 𝓝 L, riemannThetaSaddleL (riemannThetaSaddleMap u) = u := by
    filter_upwards [isOpen_Ioi.mem_nhds hL] with u hu
    exact riemannThetaSaddleL_map hu
  have hinv := hd_map.to_local_left_inverse (mul_pos hL hK).ne' hleft
  have hmap_eq : riemannThetaSaddleMap L = x := by
    rw [riemannThetaSaddleMap_def]; exact riemannThetaSaddleL_spec hx
  rw [hmap_eq, ← one_div] at hinv
  exact hinv

/-- Pointwise `HasDerivAt` formula `L'(x) = 1 / (L(x) * K(x))` for `x > 0`. -/
theorem hasDerivAt_riemannThetaSaddleL {x : ℝ} (hx : 0 < x) :
    HasDerivAt riemannThetaSaddleL (1 / (riemannThetaSaddleL x * riemannThetaSaddleK x)) x :=
  (hasStrictDerivAt_riemannThetaSaddleL hx).hasDerivAt

/-- $C^\infty$ smoothness of `riemannThetaSaddleL` on `(0, ∞)`. -/
theorem contDiffOn_riemannThetaSaddleL :
    ContDiffOn ℝ ∞ riemannThetaSaddleL (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ riemannThetaSaddleL (Set.Ioi 0) := fun x hx ↦
    (hasDerivAt_riemannThetaSaddleL hx).differentiableAt.differentiableWithinAt
  have hder_eq : Set.EqOn (deriv riemannThetaSaddleL)
      (fun x : ℝ ↦
        (riemannThetaSaddleL x) /
          ((1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2))
      (Set.Ioi 0) := by
    intro x (hx : 0 < x)
    rw [(hasDerivAt_riemannThetaSaddleL hx).deriv, riemannThetaSaddleK_eq_div hx]
    have hL : riemannThetaSaddleL x ≠ 0 := (riemannThetaSaddleL_pos hx).ne'
    have hdisc : (1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2 ≠ 0 :=
      (lt_trans (mul_pos (riemannThetaSaddleL_pos hx) hx) (mul_lt_saddleDiscriminant hx)).ne'
    field_simp [hL, hdisc]
  have hall : ∀ m : ℕ, ContDiffOn ℝ m riemannThetaSaddleL (Set.Ioi 0) := by
    intro m
    induction m with
    | zero => exact contDiffOn_zero.mpr hdiff.continuousOn
    | succ m ihm =>
      rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 by push_cast; rfl,
        contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
      refine ContDiffOn.congr ?_ hder_eq
      refine ihm.div ?_ fun x (hx : 0 < x) ↦
        (lt_trans (mul_pos (riemannThetaSaddleL_pos hx) hx) (mul_lt_saddleDiscriminant hx)).ne'
      exact ((contDiffOn_const.add ihm).mul contDiffOn_id).sub
        (contDiffOn_const.mul (ihm.pow 2))
  exact contDiffOn_infty.mpr hall

/-- `riemannThetaSaddleL x → +∞` as `x → +∞`. -/
theorem tendsto_riemannThetaSaddleL_atTop :
    Tendsto riemannThetaSaddleL atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let B' : ℝ := max B 1
  have hB'_pos : 0 < B' := by positivity
  have hmap_pos : 0 < riemannThetaSaddleMap B' := by rw [riemannThetaSaddleMap_def]; positivity
  refine ⟨riemannThetaSaddleMap B', fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le hmap_pos hx
  have hLB' : B' ≤ riemannThetaSaddleL x := by
    have h1 := strictMonoOn_riemannThetaSaddleL.monotoneOn hmap_pos hx_pos hx
    rwa [riemannThetaSaddleL_map hB'_pos] at h1
  exact (le_max_left B 1).trans hLB'

/-- Upper bound `riemannThetaSaddleL x < log x` for `x ≥ 4`. -/
theorem riemannThetaSaddleL_lt_log {x : ℝ} (hx : 4 ≤ x) :
    riemannThetaSaddleL x < Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlog_gt1 : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx_pos]
    have he1 : Real.exp 1 < 4 := by
      have hb := Real.exp_bound' zero_le_one le_rfl (n := 2) two_pos
      norm_num [Finset.sum_range_succ] at hb
      linarith
    linarith
  have hmap_gt : x < riemannThetaSaddleMap (Real.log x) := by
    rw [riemannThetaSaddleMap_def, Real.exp_log hx_pos]
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hpx : 2 * x < Real.pi * x + 3 / 4 := by nlinarith
    calc
      x < 1 * (2 * x) := by linarith
      _ < Real.log x * (Real.pi * x + 3 / 4) :=
        mul_lt_mul'' hlog_gt1 hpx zero_le_one (by positivity)
  have hlt := strictMonoOn_riemannThetaSaddleL hx_pos
    (lt_trans hx_pos hmap_gt) hmap_gt
  rwa [riemannThetaSaddleL_map (by linarith)] at hlt

/-- Logarithmic asymptotic `riemannThetaSaddleL x / log (x / log x) → 1` as `x → +∞`. -/
theorem tendsto_riemannThetaSaddleL_div_log_div_log :
    Tendsto (fun x : ℝ ↦ riemannThetaSaddleL x / Real.log (x / Real.log x)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (tendsto_atTop.mp tendsto_riemannThetaSaddleL_atTop 4)
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log (4 * Real.log x) / Real.log (x / Real.log x))
      atTop (𝓝 0) := by
    have h_l_o := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    have h_ev : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 2 : ℝ) ∧ 16 ≤ x := by
      filter_upwards [(h_l_o.bound one_pos), eventually_ge_atTop 16] with x hx1 hx16
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)] at hx1
      exact ⟨hx1, hx16⟩
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have htop : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x) atTop atTop :=
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    have hrat0' : Tendsto
        (fun x : ℝ ↦ (Real.log 4 + Real.log (Real.log x)) / ((1 / 2 : ℝ) * Real.log x))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log 4 / ((1 / 2 : ℝ) * Real.log x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop htop
      have h2 : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) :=
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp Real.tendsto_log_atTop
      have h2' := h2.const_mul 2
      rw [mul_zero] at h2'
      have h12 := h1.add h2'
      rw [add_zero] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx1
      have hln_ne : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
      field_simp [hln_ne]
    filter_upwards [h_ev, Metric.tendsto_nhds.mp hrat0' δ hδ] with x ⟨hlx, hx16⟩ hrat_lt
    have hx1 : 1 < x := by linarith
    have hln_pos : 0 < Real.log x := Real.log_pos hx1
    have hden_ge : (1 / 2 : ℝ) * Real.log x ≤ Real.log (x / Real.log x) := by
      rw [Real.log_div (by linarith) hln_pos.ne']
      have hle_ln : Real.log (Real.log x) ≤ (1 / 2 : ℝ) * Real.log x := by
        have h := Real.log_le_log hln_pos hlx
        rwa [Real.log_rpow (by linarith)] at h
      linarith
    have hln_gt1 : 1 < 4 * Real.log x := by
      have he1 : Real.exp 1 < 16 := by
        have hb := Real.exp_bound' zero_le_one le_rfl (n := 2) two_pos
        norm_num [Finset.sum_range_succ] at hb; linarith
      have : 1 < Real.log x := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
      linarith
    have hnum_pos : 0 < Real.log (4 * Real.log x) := Real.log_pos hln_gt1
    have hnum_eq : Real.log (4 * Real.log x) = Real.log 4 + Real.log (Real.log x) :=
      Real.log_mul (by norm_num) hln_pos.ne'
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hnum_pos (by linarith))]
    rw [Real.dist_eq, sub_zero, abs_of_pos (by rw [← hnum_eq]; positivity)] at hrat_lt
    exact (div_le_div_of_nonneg_left hnum_pos.le (by positivity) hden_ge).trans_lt
      (by rwa [← hnum_eq] at hrat_lt)
  have hlog_log : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log (x / Real.log x))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp hlog_div δ hδ, eventually_ge_atTop 16] with x hxδ hx16
    have hx1 : 1 < x := by linarith
    have hln_pos : 0 < Real.log x := Real.log_pos hx1
    have he1 : Real.exp 1 < 16 := by
      have hb := Real.exp_bound' zero_le_one le_rfl (n := 2) two_pos
      norm_num [Finset.sum_range_succ] at hb; linarith
    have hln1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
    have hden_pos : 0 < Real.log (x / Real.log x) :=
      Real.log_pos ((one_lt_div hln_pos).mpr (by
        have h := Real.add_one_le_exp (Real.log x)
        rw [Real.exp_log (by linarith)] at h; linarith))
    have hnum_le : Real.log (Real.log x) ≤ Real.log (4 * Real.log x) :=
      Real.log_le_log hln_pos (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (Real.log_pos hln1) hden_pos)]
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos (Real.log_pos (by linarith)) hden_pos)] at hxδ
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_lt hxδ
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hlog_div (ε / 2) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hlog_log (ε / 2) (by positivity)
  refine ⟨max (max X₀ 16) (max X₁ X₂), fun x hx ↦ ?_⟩
  have hx0 : X₀ ≤ x := (le_max_left X₀ 16).trans ((le_max_left _ _).trans hx)
  have hx16 : 16 ≤ x := (le_max_right X₀ 16).trans ((le_max_left _ _).trans hx)
  have hx1 : X₁ ≤ x := (le_max_left X₁ X₂).trans ((le_max_right _ _).trans hx)
  have hx2 : X₂ ≤ x := (le_max_right X₁ X₂).trans ((le_max_right _ _).trans hx)
  set L : ℝ := riemannThetaSaddleL x
  have hL4 : 4 ≤ L := hX₀ x hx0
  have hL_lt : L < Real.log x := riemannThetaSaddleL_lt_log (by linarith)
  have hln_pos : 0 < Real.log x := by linarith
  have hspec := riemannThetaSaddleL_spec (by linarith : 0 < x)
  have hexp_ge : x / (4 * Real.log x) ≤ Real.exp L := by
    have hle4 : Real.pi * Real.exp L + 3 / 4 ≤ 4 * Real.exp L := by
      have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
      have he4 : 1 ≤ Real.exp L := Real.one_le_exp (by linarith)
      nlinarith
    have hx_le : x ≤ Real.log x * (4 * Real.exp L) := by
      calc
        x = L * (Real.pi * Real.exp L + 3 / 4) := hspec.symm
        _ ≤ Real.log x * (4 * Real.exp L) :=
          mul_le_mul hL_lt.le hle4 (by positivity) hln_pos.le
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hL_ge : Real.log (x / Real.log x) - Real.log 4 ≤ L := by
    have hq_pos : 0 < x / (4 * Real.log x) := by positivity
    have h1 := Real.log_le_log hq_pos hexp_ge
    rw [Real.log_exp, show x / (4 * Real.log x) = (x / Real.log x) / 4 by ring,
      Real.log_div (by positivity) (by norm_num)] at h1
    exact h1
  have hden_pos : 0 < Real.log (x / Real.log x) :=
    Real.log_pos ((one_lt_div hln_pos).mpr (by
      have h := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log (by linarith)] at h; linarith))
  have hub : L / Real.log (x / Real.log x) - 1 < ε / 2 := by
    have hdiff : L - Real.log (x / Real.log x) < Real.log (Real.log x) := by
      rw [Real.log_div (by linarith) hln_pos.ne']
      linarith
    have hdiv : L / Real.log (x / Real.log x) - 1 <
        Real.log (Real.log x) / Real.log (x / Real.log x) := by
      rw [div_sub_one hden_pos.ne']
      exact div_lt_div_of_pos_right hdiff hden_pos
    have hd2 := hX₂ x hx2
    have hll_nn : 0 ≤ Real.log (Real.log x) :=
      Real.log_nonneg (by linarith : (1 : ℝ) ≤ Real.log x)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hll_nn hden_pos.le)] at hd2
    exact hdiv.trans hd2
  have hlb : -(ε / 2) < L / Real.log (x / Real.log x) - 1 := by
    have hln4_le : Real.log 4 ≤ Real.log (4 * Real.log x) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hdiv : -(Real.log (4 * Real.log x) / Real.log (x / Real.log x)) ≤
        L / Real.log (x / Real.log x) - 1 := by
      rw [div_sub_one hden_pos.ne', ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hd1 := hX₁ x hx1
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
        hden_pos.le)] at hd1
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Super-polynomial decay of `exp (-c * x ^ δ)` as `x → +∞` for `c > 0`, `δ > 0`, and `K : ℕ`. -/
theorem isBigO_exp_neg_mul_rpow_atTop {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (K : ℕ) :
    (fun x : ℝ ↦ Real.exp (-c * x ^ δ)) =O[atTop] (fun x : ℝ ↦ 1 / x ^ K) := by
  let m : ℕ := Nat.ceil ((K : ℝ) / δ) + 1
  rw [Asymptotics.isBigO_iff]
  refine ⟨(m.factorial : ℝ) / c ^ m, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx1
  have hx_pos : 0 < x := by linarith
  have hy_nn : 0 ≤ c * x ^ δ := by positivity
  have hpow_le_exp : (c * x ^ δ) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * x ^ δ) :=
    Real.pow_div_factorial_le_exp (c * x ^ δ) hy_nn m
  have hm_ge : (K : ℝ) ≤ (m : ℝ) * δ := by
    have h1 : (K : ℝ) / δ ≤ (Nat.ceil ((K : ℝ) / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((K : ℝ) / δ) : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact (div_le_iff₀ hδ).mp (h1.trans h2)
  have hxK_le : x ^ K ≤ (x ^ δ) ^ m := by
    rw [← Real.rpow_natCast x K, ← Real.rpow_natCast (x ^ δ) m, ← Real.rpow_mul hx_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    neg_mul, Real.exp_neg]
  have hexp_ge : c ^ m * x ^ K / (m.factorial : ℝ) ≤ Real.exp (c * x ^ δ) := by
    calc
      c ^ m * x ^ K / (m.factorial : ℝ)
        ≤ c ^ m * (x ^ δ) ^ m / (m.factorial : ℝ) := by gcongr
      _ = (c * x ^ δ) ^ m / (m.factorial : ℝ) := by rw [mul_pow]
      _ ≤ Real.exp (c * x ^ δ) := hpow_le_exp
  have hpos_lhs : 0 < c ^ m * x ^ K / (m.factorial : ℝ) := by positivity
  have hinv := inv_anti₀ hpos_lhs hexp_ge
  calc
    (Real.exp (c * x ^ δ))⁻¹ ≤ (c ^ m * x ^ K / (m.factorial : ℝ))⁻¹ := hinv
    _ = ((m.factorial : ℝ) / c ^ m) * (1 / x ^ K) := by
        field_simp [hc.ne', hx_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]

/-! ### 2. Constructive Rational Functions $b_k \in \mathbb{Q}(L)$ -/

/-- Mercator rational coefficient `(-1)^(r + 1) / r` for `r ≥ 1` (`0` at `r = 0`). -/
def saddleMercatorRat (r : ℕ) : ℚ :=
  if r = 0 then 0 else (-1 : ℚ) ^ (r + 1) / (r : ℚ)

/-- Definitional formula for `saddleMercatorRat`. -/
theorem saddleMercatorRat_def (r : ℕ) :
    saddleMercatorRat r = if r = 0 then 0 else (-1 : ℚ) ^ (r + 1) / (r : ℚ) :=
  rfl

/-- Convolution coefficient `[λ^r] (∑_{a ≥ 1} (-1)^{a+1} λ^a / a)^j` over `ℚ`. -/
def saddleMercatorPowCoeff : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, r =>
    ∑ a ∈ Finset.range (r + 1), saddleMercatorRat a * saddleMercatorPowCoeff j (r - a)

/-- Successor recurrence for `saddleMercatorPowCoeff`. -/
theorem saddleMercatorPowCoeff_def (j r : ℕ) :
    saddleMercatorPowCoeff (j + 1) r =
      ∑ a ∈ Finset.range (r + 1), saddleMercatorRat a * saddleMercatorPowCoeff j (r - a) :=
  rfl

/-- Coefficient of $\varepsilon^d x^s \lambda^r$ ($r \ge 3$, $s \in \{0, 1\}$, $0 \le d \le r$) in
the cubic-and-higher saddle phase $R_x(\lambda)$. -/
def saddlePhaseCoeff (r s d : ℕ) : ℚ :=
  if r < 3 then 0
  else if s = 0 then (if d = 0 then -(3 / 4 : ℚ) * saddleMercatorRat r else 0)
  else if s = 1 then
    (if 1 ≤ d ∧ d ≤ r then saddleMercatorRat d * saddleMercatorPowCoeff d r else 0)
  else 0

/-- Definitional formula for `saddlePhaseCoeff`. -/
theorem saddlePhaseCoeff_def (r s d : ℕ) :
    saddlePhaseCoeff r s d =
      if r < 3 then 0
      else if s = 0 then (if d = 0 then -(3 / 4 : ℚ) * saddleMercatorRat r else 0)
      else if s = 1 then
        (if 1 ≤ d ∧ d ≤ r then saddleMercatorRat d * saddleMercatorPowCoeff d r else 0)
      else 0 :=
  rfl

/-- Iterated convolution coefficient `[ε^d x^s λ^n] (R_x(λ))^m` over `ℚ`. -/
def saddlePhasePowCoeff : ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, n, s, d => if n = 0 ∧ s = 0 ∧ d = 0 then 1 else 0
  | m + 1, n, s, d =>
    ∑ r ∈ Finset.range (n + 1),
      ∑ s₁ ∈ Finset.range (s + 1),
        ∑ d₁ ∈ Finset.range (d + 1),
          saddlePhaseCoeff r s₁ d₁ * saddlePhasePowCoeff m (n - r) (s - s₁) (d - d₁)

/-- Successor recurrence for `saddlePhasePowCoeff`. -/
theorem saddlePhasePowCoeff_def (m n s d : ℕ) :
    saddlePhasePowCoeff (m + 1) n s d =
      ∑ r ∈ Finset.range (n + 1),
        ∑ s₁ ∈ Finset.range (s + 1),
          ∑ d₁ ∈ Finset.range (d + 1),
            saddlePhaseCoeff r s₁ d₁ * saddlePhasePowCoeff m (n - r) (s - s₁) (d - d₁) :=
  rfl

/-- Exponential saddle coefficient `[ε^d x^s λ^n] exp(R_x(λ))` over `ℚ`. -/
def saddleExpBivarCoeff (n s d : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n + 1),
    ((m.factorial : ℚ)⁻¹) * saddlePhasePowCoeff m n s d

/-- Definitional formula for `saddleExpBivarCoeff`. -/
theorem saddleExpBivarCoeff_def (n s d : ℕ) :
    saddleExpBivarCoeff n s d =
      ∑ m ∈ Finset.range (n + 1), ((m.factorial : ℚ)⁻¹) * saddlePhasePowCoeff m n s d :=
  rfl

/-- Negative-binomial coefficient `[θ^t] (1 - θ)^{-i}` (`1` for `i = t = 0`, `0` for `i = 0 < t`,
and `choose(i - 1 + t, t)` for `i ≥ 1`). -/
def saddleNegBinomRat (i t : ℕ) : ℚ :=
  if i = 0 then (if t = 0 then 1 else 0) else ((i - 1 + t).choose t : ℚ)

/-- Definitional formula for `saddleNegBinomRat`. -/
theorem saddleNegBinomRat_def (i t : ℕ) :
    saddleNegBinomRat i t =
      if i = 0 then (if t = 0 then 1 else 0) else ((i - 1 + t).choose t : ℚ) :=
  rfl

/-- Numerator polynomial $P_k(X) \in \mathbb{Q}[X]$ such that
$b_k(L) = P_k(L) / (L + 1)^{3 k}$. -/
noncomputable def riemannThetaAsympNum (k : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (3 * k + 1),
    Polynomial.C (((2 * i).factorial : ℚ) / ((2 : ℚ) ^ i * (i.factorial : ℚ))) *
      ∑ s ∈ Finset.range (min i (2 * k) + 1),
        if i ≤ k + s then
          let t : ℕ := k + s - i
          Polynomial.C (saddleNegBinomRat i t * (3 / 4 : ℚ) ^ t) *
            (∑ d ∈ Finset.range (2 * i + 1),
              Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d)) *
            (Polynomial.X : ℚ[X]) ^ (2 * t) *
            (Polynomial.X + 1) ^ (3 * k - (i + t))
        else 0

/-- Definitional formula for `riemannThetaAsympNum`. -/
theorem riemannThetaAsympNum_def (k : ℕ) :
    riemannThetaAsympNum k =
      ∑ i ∈ Finset.range (3 * k + 1),
        Polynomial.C (((2 * i).factorial : ℚ) / ((2 : ℚ) ^ i * (i.factorial : ℚ))) *
          ∑ s ∈ Finset.range (min i (2 * k) + 1),
            if i ≤ k + s then
              let t : ℕ := k + s - i
              Polynomial.C (saddleNegBinomRat i t * (3 / 4 : ℚ) ^ t) *
                (∑ d ∈ Finset.range (2 * i + 1),
                  Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d)) *
                (Polynomial.X : ℚ[X]) ^ (2 * t) *
                (Polynomial.X + 1) ^ (3 * k - (i + t))
            else 0 :=
  rfl

/-- Rational function $b_k \in \mathbb{Q}(X)$ in the saddle-point expansion of $F(x)$:
`riemannThetaAsympRat k = P_k(X) / (X + 1) ^ (3 * k)`. -/
noncomputable def riemannThetaAsympRat (k : ℕ) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (riemannThetaAsympNum k) /
    (RatFunc.X + 1) ^ (3 * k)

/-- Definitional formula for `riemannThetaAsympRat`. -/
theorem riemannThetaAsympRat_def (k : ℕ) :
    riemannThetaAsympRat k =
      algebraMap ℚ[X] (RatFunc ℚ) (riemannThetaAsympNum k) /
        (RatFunc.X + 1) ^ (3 * k) :=
  rfl

/-- Real evaluation $b_k(L) = P_k(L) / (L + 1)^{3 k}$ for $L \in \mathbb{R}$. -/
noncomputable def riemannThetaAsympCoeff (k : ℕ) (L : ℝ) : ℝ :=
  ((riemannThetaAsympNum k).map (algebraMap ℚ ℝ)).eval L / (L + 1) ^ (3 * k)

/-- Definitional formula for `riemannThetaAsympCoeff`. -/
theorem riemannThetaAsympCoeff_def (k : ℕ) (L : ℝ) :
    riemannThetaAsympCoeff k L =
      ((riemannThetaAsympNum k).map (algebraMap ℚ ℝ)).eval L / (L + 1) ^ (3 * k) :=
  rfl

/-- Leading coefficient $P_0 = 1$. -/
@[simp]
theorem riemannThetaAsympNum_zero : riemannThetaAsympNum 0 = 1 := by
  rw [riemannThetaAsympNum_def]
  simp [saddleNegBinomRat, saddleExpBivarCoeff, saddlePhasePowCoeff]

/-- Leading real evaluation $b_0(L) = 1$. -/
@[simp]
theorem riemannThetaAsympCoeff_zero (L : ℝ) : riemannThetaAsympCoeff 0 L = 1 := by
  simp [riemannThetaAsympCoeff_def]

/-- `saddlePhasePowCoeff m n s d = 0` whenever `n < 3 * m`. -/
theorem saddlePhasePowCoeff_eq_zero_of_lt {m n s d : ℕ} (h : n < 3 * m) :
    saddlePhasePowCoeff m n s d = 0 := by
  induction m generalizing n s d with
  | zero => omega
  | succ m ih =>
    simp only [saddlePhasePowCoeff]
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s₁ _ ↦
      Finset.sum_eq_zero fun d₁ _ ↦ ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hr3 : r < 3
    · simp [saddlePhaseCoeff_def, hr3]
    · rw [ih (by omega : n - r < 3 * m), mul_zero]

/-- `saddlePhasePowCoeff m n s d = 0` whenever `m < s`. -/
theorem saddlePhasePowCoeff_s_gt {m n s d : ℕ} (h : m < s) :
    saddlePhasePowCoeff m n s d = 0 := by
  induction m generalizing n s d with
  | zero => simp [saddlePhasePowCoeff, show s ≠ 0 by omega]
  | succ m ih =>
    simp only [saddlePhasePowCoeff]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s₁ hs₁ ↦
      Finset.sum_eq_zero fun d₁ _ ↦ ?_
    have hs1_le : s₁ ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
    by_cases hs1 : s₁ ≤ 1
    · rw [ih (by omega : m < s - s₁), mul_zero]
    · have hs0 : s₁ ≠ 0 := by omega
      have hs1' : s₁ ≠ 1 := by omega
      have hph0 : saddlePhaseCoeff r s₁ d₁ = 0 := by
        simp [saddlePhaseCoeff_def, hs0, hs1']
      rw [hph0, zero_mul]

/-- `saddlePhasePowCoeff m n s d = 0` whenever `n < d`. -/
theorem saddlePhasePowCoeff_d_gt {m n s d : ℕ} (h : n < d) :
    saddlePhasePowCoeff m n s d = 0 := by
  induction m generalizing n s d with
  | zero => simp [saddlePhasePowCoeff, show d ≠ 0 by omega]
  | succ m ih =>
    simp only [saddlePhasePowCoeff]
    refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s₁ _ ↦
      Finset.sum_eq_zero fun d₁ hd₁ ↦ ?_
    have hr_le : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hd1_le : d₁ ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
    by_cases hd1 : d₁ ≤ r
    · rw [ih (by omega : n - r < d - d₁), mul_zero]
    · have hph0 : saddlePhaseCoeff r s₁ d₁ = 0 := by
        rw [saddlePhaseCoeff_def]
        split_ifs with h1 h2 h3 h4 h5
        · rfl
        · omega
        · rfl
        · omega
        · rfl
        · rfl
      rw [hph0, zero_mul]

private lemma saddlePhaseCoeff_three_four :
    (∀ s ≤ 1, ∀ d ≤ 6, saddlePhaseCoeff 3 s d =
      if s = 0 then (if d = 0 then -1 / 4 else 0)
      else (if d = 1 then 1 / 3 else if d = 2 then 1 / 2
        else if d = 3 then 1 / 3 else 0)) ∧
    (∀ s ≤ 1, ∀ d ≤ 4, saddlePhaseCoeff 4 s d =
      if s = 0 then (if d = 0 then 3 / 16 else 0)
      else (if d = 1 then -1 / 4 else if d = 2 then -11 / 24
        else if d = 3 then -1 / 2 else if d = 4 then -1 / 4 else 0)) := by
  have hmp1 : ∀ r ≤ 4, saddleMercatorPowCoeff 1 r =
      if r = 1 then 1 else if r = 2 then -1 / 2 else if r = 3 then 1 / 3
      else if r = 4 then -1 / 4 else 0 := by
    intro r hr; interval_cases r <;>
      simp [saddleMercatorPowCoeff, Finset.sum_range_succ, saddleMercatorRat] <;> norm_num
  have hmp2 : ∀ r ≤ 4, saddleMercatorPowCoeff 2 r =
      if r = 2 then 1 else if r = 3 then -1 else if r = 4 then 11 / 12 else 0 := by
    intro r hr; interval_cases r <;>
      (rw [saddleMercatorPowCoeff_def];
       simp [Finset.sum_range_succ, hmp1, saddleMercatorRat]) <;> norm_num
  have hmp3 : ∀ r ≤ 4, saddleMercatorPowCoeff 3 r =
      if r = 3 then 1 else if r = 4 then -3 / 2 else 0 := by
    intro r hr; interval_cases r <;>
      (rw [saddleMercatorPowCoeff_def];
       simp [Finset.sum_range_succ, hmp2, saddleMercatorRat])
    norm_num
  have hmp4 : ∀ r ≤ 4, saddleMercatorPowCoeff 4 r = if r = 4 then 1 else 0 := by
    intro r hr; interval_cases r <;>
      (rw [saddleMercatorPowCoeff_def];
       simp [Finset.sum_range_succ, hmp3, saddleMercatorRat])
  refine ⟨fun s hs d hd ↦ ?_, fun s hs d hd ↦ ?_⟩
  · interval_cases s <;> interval_cases d <;>
      (rw [saddlePhaseCoeff_def];
       simp [hmp1, hmp2, hmp3, saddleMercatorRat]) <;> norm_num
  · interval_cases s <;> interval_cases d <;>
      (rw [saddlePhaseCoeff_def];
       simp [hmp1, hmp2, hmp3, hmp4, saddleMercatorRat]) <;> norm_num

/-- Explicit first rational numerator $P_1(X) = \frac{1}{24}(2 X^4 + 9 X^3 + 16 X^2 + 6 X + 2)$. -/
theorem riemannThetaAsympNum_one :
    riemannThetaAsympNum 1 =
      Polynomial.C (1 / 24 : ℚ) *
        (2 * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 +
          6 * Polynomial.X + 2) := by
  obtain ⟨hp3, hp4⟩ := saddlePhaseCoeff_three_four
  have hb41 : ∀ d ∈ Finset.range 5,
      saddleExpBivarCoeff 4 1 d =
        if d = 1 then -1 / 4 else if d = 2 then -11 / 24
        else if d = 3 then -1 / 2 else if d = 4 then -1 / 4 else 0 := by
    intro d hd
    have h41_eq : saddleExpBivarCoeff 4 1 d = saddlePhaseCoeff 4 1 d := by
      rw [saddleExpBivarCoeff_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hm0 : saddlePhasePowCoeff 0 4 1 d = 0 := by simp [saddlePhasePowCoeff]
      have hm2 : saddlePhasePowCoeff 2 4 1 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm3 : saddlePhasePowCoeff 3 4 1 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm4 : saddlePhasePowCoeff 4 4 1 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm1 : saddlePhasePowCoeff 1 4 1 d = saddlePhaseCoeff 4 1 d := by
        simp only [saddlePhasePowCoeff, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add]
        have hd4 : d ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        interval_cases d <;>
          simp [saddlePhaseCoeff_def, Finset.sum_range_succ]
      rw [hm0, hm1, hm2, hm3, hm4]
      norm_num
    rw [h41_eq]
    exact hp4 1 le_rfl d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
  have hb62 : ∀ d ∈ Finset.range 7,
      saddleExpBivarCoeff 6 2 d =
        if d = 2 then 1 / 18 else if d = 3 then 1 / 6
        else if d = 4 then 17 / 72 else if d = 5 then 1 / 6
        else if d = 6 then 1 / 18 else 0 := by
    intro d hd
    have hd6 : d ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have h62_eq : saddleExpBivarCoeff 6 2 d = (1 / 2 : ℚ) * saddlePhasePowCoeff 2 6 2 d := by
      rw [saddleExpBivarCoeff_def]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have hm0 : saddlePhasePowCoeff 0 6 2 d = 0 := saddlePhasePowCoeff_s_gt (by omega)
      have hm1 : saddlePhasePowCoeff 1 6 2 d = 0 := saddlePhasePowCoeff_s_gt (by omega)
      have hm3 : saddlePhasePowCoeff 3 6 2 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm4 : saddlePhasePowCoeff 4 6 2 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm5 : saddlePhasePowCoeff 5 6 2 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      have hm6 : saddlePhasePowCoeff 6 6 2 d = 0 := saddlePhasePowCoeff_eq_zero_of_lt (by omega)
      rw [hm0, hm1, hm3, hm4, hm5, hm6]
      norm_num
    rw [h62_eq]
    have hp2 : saddlePhasePowCoeff 2 6 2 d =
        ∑ d₁ ∈ Finset.range (d + 1),
          saddlePhaseCoeff 3 1 d₁ * saddlePhaseCoeff 3 1 (d - d₁) := by
      rw [saddlePhasePowCoeff_def]
      have hr : ∀ r ∈ Finset.range 7,
          (∑ s₁ ∈ Finset.range 3, ∑ d₁ ∈ Finset.range (d + 1),
            saddlePhaseCoeff r s₁ d₁ * saddlePhasePowCoeff 1 (6 - r) (2 - s₁) (d - d₁)) =
          if r = 3 then
            ∑ d₁ ∈ Finset.range (d + 1),
              saddlePhaseCoeff 3 1 d₁ * saddlePhaseCoeff 3 1 (d - d₁)
          else 0 := by
        intro r hr_mem
        have hr6 : r ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
        by_cases hr3 : r = 3
        · subst hr3
          simp only [↓reduceIte]
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          have hs0 : (∑ d₁ ∈ Finset.range (d + 1),
              saddlePhaseCoeff 3 0 d₁ * saddlePhasePowCoeff 1 3 2 (d - d₁)) = 0 :=
            Finset.sum_eq_zero fun d₁ _ ↦ by
              rw [saddlePhasePowCoeff_s_gt (by omega : 1 < 2), mul_zero]
          have hs2 : (∑ d₁ ∈ Finset.range (d + 1),
              saddlePhaseCoeff 3 2 d₁ * saddlePhasePowCoeff 1 3 0 (d - d₁)) = 0 :=
            Finset.sum_eq_zero fun d₁ _ ↦ by
              change 0 * _ = 0; exact zero_mul _
          rw [hs0, zero_add, hs2, add_zero]
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
          congr 1
          rw [saddlePhasePowCoeff_def]
          have hd_sub : d - d₁ ≤ 6 := by omega
          interval_cases (d - d₁) <;>
            simp [Finset.sum_range_succ, saddlePhasePowCoeff, saddlePhaseCoeff_def]
        · simp only [hr3, ↓reduceIte]
          refine Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun d₁ _ ↦ ?_
          by_cases hlt3 : r < 3
          · simp [saddlePhaseCoeff_def, hlt3]
          · rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : 6 - r < 3 * 1), mul_zero]
      rw [Finset.sum_congr rfl hr]
      simp [Finset.sum_range_succ]
    rw [hp2]
    interval_cases d <;>
      simp [Finset.sum_range_succ, hp3] <;> norm_num
  have hb21 : ∀ d, saddleExpBivarCoeff 2 1 d = 0 := fun d ↦ by
    simp only [saddleExpBivarCoeff]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp [saddlePhasePowCoeff]
    · rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : 2 < 3 * m), mul_zero]
  have hb42 : ∀ d, saddleExpBivarCoeff 4 2 d = 0 := fun d ↦ by
    simp only [saddleExpBivarCoeff]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm2 : m < 2
    · rw [saddlePhasePowCoeff_s_gt hm2, mul_zero]
    · rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : 4 < 3 * m), mul_zero]
  have hi1_0 : ∀ d, saddleExpBivarCoeff 2 0 d = 0 := fun d ↦ by
    rw [saddleExpBivarCoeff_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp [saddlePhasePowCoeff]
    · rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : 2 < 3 * m), mul_zero]
  have hsum_i :
      riemannThetaAsympNum 1 =
        Polynomial.C (3 : ℚ) *
          (∑ d ∈ Finset.range 5, Polynomial.monomial (4 - d) (saddleExpBivarCoeff 4 1 d)) *
          (Polynomial.X + 1) +
        Polynomial.C (15 : ℚ) *
          (∑ d ∈ Finset.range 7, Polynomial.monomial (6 - d) (saddleExpBivarCoeff 6 2 d)) := by
    rw [riemannThetaAsympNum_def]
    simp only [Nat.mul_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hmin0 : min 0 2 = 0 := rfl
    have hmin1 : min 1 2 = 1 := rfl
    have hmin2 : min 2 2 = 2 := rfl
    have hmin3 : min 3 2 = 2 := rfl
    rw [hmin0, hmin1, hmin2, hmin3]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hi1_0, hb21, hb42, Polynomial.monomial_zero_right,
      ↓reduceIte, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceEqDiff,
      saddleNegBinomRat, Nat.factorial, Nat.choose_zero_right]
    norm_num
    ring
  rw [hsum_i]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    hb41 0 (by simp), hb41 1 (by simp), hb41 2 (by simp), hb41 3 (by simp), hb41 4 (by simp),
    hb62 0 (by simp), hb62 1 (by simp), hb62 2 (by simp), hb62 3 (by simp), hb62 4 (by simp),
    hb62 5 (by simp), hb62 6 (by simp),
    ↓reduceIte, Nat.reduceSub, Nat.reduceEqDiff, Polynomial.monomial_zero_right]
  rw [show (2 : ℚ[X]) * Polynomial.X ^ 4 + 9 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 +
      6 * Polynomial.X + 2 =
      Polynomial.monomial 4 2 + Polynomial.monomial 3 9 + Polynomial.monomial 2 16 +
        Polynomial.monomial 1 6 + Polynomial.monomial 0 2 by
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_ofNat]
      ring]
  ext deg
  simp only [mul_add, add_mul, mul_one, Polynomial.C_mul_monomial, Polynomial.monomial_mul_X,
    Polynomial.coeff_add, Polynomial.coeff_monomial, zero_add]
  rcases lt_or_ge deg 5 with hdeg | hdeg
  · interval_cases deg <;> norm_num
  · simp [show ¬(4 = deg) by omega, show ¬(3 = deg) by omega, show ¬(2 = deg) by omega,
      show ¬(1 = deg) by omega, show ¬(0 = deg) by omega]

/-- Explicit real formula for the first saddle-point coefficient $b_1(L)$:
$$b_1(L) = \frac{2 L^4 + 9 L^3 + 16 L^2 + 6 L + 2}{24 (L + 1)^3}.$$ -/
theorem riemannThetaAsympCoeff_one (L : ℝ) :
    riemannThetaAsympCoeff 1 L =
      (2 * L ^ 4 + 9 * L ^ 3 + 16 * L ^ 2 + 6 * L + 2) / (24 * (L + 1) ^ 3) := by
  rw [riemannThetaAsympCoeff_def, riemannThetaAsympNum_one]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_add, Polynomial.map_ofNat,
    Polynomial.map_pow, Polynomial.map_X, map_div₀, map_one, map_ofNat,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat, Nat.mul_one]
  rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Explicit `RatFunc ℚ` identity for $b_1$:
`riemannThetaAsympRat 1 = (2 * X^4 + 9 * X^3 + 16 * X^2 + 6 * X + 2) / (24 * (X + 1)^3)`. -/
theorem riemannThetaAsympRat_one :
    riemannThetaAsympRat 1 =
      (2 * RatFunc.X ^ 4 + 9 * RatFunc.X ^ 3 + 16 * RatFunc.X ^ 2 + 6 * RatFunc.X + 2) /
        (24 * (RatFunc.X + 1) ^ 3) := by
  rw [riemannThetaAsympRat_def, riemannThetaAsympNum_one, Nat.mul_one]
  simp only [map_mul, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hC : RatFunc.C (1 / 24 : ℚ) = (1 : RatFunc ℚ) / 24 := by
    rw [← RatFunc.algebraMap_eq_C, map_div₀, map_one, map_ofNat]
  rw [hC, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Degree bound `(riemannThetaAsympNum k).natDegree ≤ 4 * k` and polylogarithmic bound
`|riemannThetaAsympCoeff k L| ≤ C_k * (L + 1) ^ k` for `L ≥ 0`. -/
theorem exists_abs_riemannThetaAsympCoeff_le (k : ℕ) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧
      ∀ L : ℝ, 0 ≤ L → |riemannThetaAsympCoeff k L| ≤ C_b * (L + 1) ^ k := by
  have hs_zero : ∀ {n s d : ℕ}, d < s → saddleExpBivarCoeff n s d = 0 := by
    intro n s d hds
    simp only [saddleExpBivarCoeff]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hp0 : ∀ {m' n' s' d' : ℕ}, d' < s' → saddlePhasePowCoeff m' n' s' d' = 0 := by
      intro m'
      induction m' with
      | zero => intro n' s' d' h; simp [saddlePhasePowCoeff, show s' ≠ 0 by omega]
      | succ m' ih =>
        intro n' s' d' h
        simp only [saddlePhasePowCoeff]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s₁ hs₁ ↦
          Finset.sum_eq_zero fun d₁ hd₁ ↦ ?_
        have hs1_le : s₁ ≤ s' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
        have hd1_le : d₁ ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd₁)
        by_cases hd1s1 : d₁ < s₁
        · have hph0 : saddlePhaseCoeff r s₁ d₁ = 0 := by
            rw [saddlePhaseCoeff_def]
            split_ifs with h1 h2 h3 h4
            · rfl
            · omega
            · omega
            · omega
            · rfl
            · rfl
          rw [hph0, zero_mul]
        · rw [ih (by omega : d' - d₁ < s' - s₁), mul_zero]
    rw [hp0 hds, mul_zero]
  have hdeg_le : (riemannThetaAsympNum k).natDegree ≤ 4 * k := by
    rw [riemannThetaAsympNum_def]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    have hi_le : i ≤ 3 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sum_le _ _).trans ?_)
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun s hs ↦ ?_⟩
    have hs_le : s ≤ i ∧ s ≤ 2 * k := Nat.le_min.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
    dsimp only [Function.comp_def]
    split_ifs with hiks
    · set t : ℕ := k + s - i
      have hit_le : i + t ≤ 3 * k := by omega
      have hrev_deg : (∑ d ∈ Finset.range (2 * i + 1),
          Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d)).natDegree ≤
            2 * i - s := by
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun d _ ↦ ?_⟩
        dsimp only [Function.comp_def]
        by_cases hds : d < s
        · rw [hs_zero hds, Polynomial.monomial_zero_right, Polynomial.natDegree_zero]
          exact Nat.zero_le _
        · exact Polynomial.natDegree_monomial_le _ |>.trans (by omega)
      have hxp1_deg : ((Polynomial.X + 1 : ℚ[X]) ^ (3 * k - (i + t))).natDegree ≤
          3 * k - (i + t) := by
        have hx1 : (Polynomial.X + 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree
        calc
          ((Polynomial.X + 1 : ℚ[X]) ^ (3 * k - (i + t))).natDegree
            ≤ (3 * k - (i + t)) * (Polynomial.X + 1 : ℚ[X]).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ (3 * k - (i + t)) * 1 := Nat.mul_le_mul_left _ hx1
          _ = 3 * k - (i + t) := Nat.mul_one _
      calc
        (Polynomial.C (saddleNegBinomRat i t * (3 / 4 : ℚ) ^ t) *
            (∑ d ∈ Finset.range (2 * i + 1),
              Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d)) *
            (Polynomial.X : ℚ[X]) ^ (2 * t) *
            (Polynomial.X + 1) ^ (3 * k - (i + t))).natDegree
          ≤ (Polynomial.C (saddleNegBinomRat i t * (3 / 4 : ℚ) ^ t) *
              (∑ d ∈ Finset.range (2 * i + 1),
                Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d)) *
              (Polynomial.X : ℚ[X]) ^ (2 * t)).natDegree +
              ((Polynomial.X + 1 : ℚ[X]) ^ (3 * k - (i + t))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ (Polynomial.C (saddleNegBinomRat i t * (3 / 4 : ℚ) ^ t) *
              (∑ d ∈ Finset.range (2 * i + 1),
                Polynomial.monomial (2 * i - d) (saddleExpBivarCoeff (2 * i) s d))).natDegree +
              ((Polynomial.X : ℚ[X]) ^ (2 * t)).natDegree + (3 * k - (i + t)) :=
            add_le_add Polynomial.natDegree_mul_le hxp1_deg
        _ ≤ (2 * i - s) + 2 * t + (3 * k - (i + t)) := by
            have hcx : ((Polynomial.X : ℚ[X]) ^ (2 * t)).natDegree ≤ 2 * t := by
              rw [Polynomial.natDegree_X_pow]
            exact add_le_add (add_le_add
              ((Polynomial.natDegree_C_mul_le _ _).trans hrev_deg) hcx) le_rfl
        _ = 4 * k := by omega
    · simp
  let P_R : ℝ[X] := (riemannThetaAsympNum k).map (algebraMap ℚ ℝ)
  have hdeg_R : P_R.natDegree ≤ 4 * k := Polynomial.natDegree_map_le.trans hdeg_le
  refine ⟨∑ r ∈ Finset.range (4 * k + 1), |P_R.coeff r|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L + 1 := by linarith
  have hev_le :
      |P_R.eval L| ≤ (∑ r ∈ Finset.range (4 * k + 1), |P_R.coeff r|) * (L + 1) ^ (4 * k) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_R), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
    have hr_le : r ≤ 4 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_pow, abs_of_nonneg hL]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact (pow_le_pow_left₀ hL (by linarith : L ≤ L + 1) r).trans (pow_le_pow_right₀ hL1 hr_le)
  rw [riemannThetaAsympCoeff_def, abs_div, abs_of_pos (by positivity : 0 < (L + 1) ^ (3 * k))]
  calc
    |P_R.eval L| / (L + 1) ^ (3 * k)
      ≤ ((∑ r ∈ Finset.range (4 * k + 1), |P_R.coeff r|) * (L + 1) ^ (4 * k)) /
          (L + 1) ^ (3 * k) :=
        div_le_div_of_nonneg_right hev_le (by positivity)
    _ = (∑ r ∈ Finset.range (4 * k + 1), |P_R.coeff r|) * (L + 1) ^ k := by
        rw [show 4 * k = k + 3 * k by omega, pow_add]
        have hpos : (L + 1) ^ (3 * k) ≠ 0 := by positivity
        field_simp [hpos]

/-! ### 3. Saddle-Point Prefactor and Truncated Exponential Coefficients -/

/-- The saddle-point main-term prefactor:
$$\mathrm{riemannThetaPrefactor}(x) =
  \sqrt{2\pi}\,\frac{L^{x + 1}}{\sqrt{(1 + L) x - \frac{3}{4} L^2}}\,e^{L/4 - x/L + 3/4},$$
where $L = \mathrm{riemannThetaSaddleL}(x)$. -/
noncomputable def riemannThetaPrefactor (x : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) *
    ((riemannThetaSaddleL x) ^ (x + 1) /
      Real.sqrt ((1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2)) *
    Real.exp (riemannThetaSaddleL x / 4 - x / riemannThetaSaddleL x + 3 / 4)

/-- Definitional formula for `riemannThetaPrefactor`. -/
theorem riemannThetaPrefactor_def (x : ℝ) :
    riemannThetaPrefactor x =
      Real.sqrt (2 * Real.pi) *
        ((riemannThetaSaddleL x) ^ (x + 1) /
          Real.sqrt ((1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2)) *
        Real.exp (riemannThetaSaddleL x / 4 - x / riemannThetaSaddleL x + 3 / 4) :=
  rfl

/-- Strict positivity of `riemannThetaPrefactor x` for all `x > 0`. -/
theorem riemannThetaPrefactor_pos {x : ℝ} (hx : 0 < x) : 0 < riemannThetaPrefactor x := by
  rw [riemannThetaPrefactor_def]
  have hL : 0 < riemannThetaSaddleL x := riemannThetaSaddleL_pos hx
  have hdisc : 0 < (1 + riemannThetaSaddleL x) * x - 3 / 4 * (riemannThetaSaddleL x) ^ 2 :=
    lt_trans (mul_pos hL hx) (mul_lt_saddleDiscriminant hx)
  positivity

/-- Leading single-term theta integrand $(\log t)^x t^{-3/4} e^{-\pi t}$. -/
noncomputable def riemannThetaLeadIntegrand (x t : ℝ) : ℝ :=
  (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.exp (-Real.pi * t)

/-- Definitional formula for `riemannThetaLeadIntegrand`. -/
theorem riemannThetaLeadIntegrand_def (x t : ℝ) :
    riemannThetaLeadIntegrand x t =
      (Real.log t) ^ x * t ^ (-(3 / 4 : ℝ)) * Real.exp (-Real.pi * t) :=
  rfl

/-- Exact saddle-peak evaluation: for `x > 0` and `a = exp (riemannThetaSaddleL x)`,
`a * riemannThetaLeadIntegrand x a * √(2 * π / riemannThetaSaddleK x) =
riemannThetaPrefactor x`. -/
theorem riemannThetaPrefactor_eq_saddle_peak {x : ℝ} (hx : 0 < x) :
    let L := riemannThetaSaddleL x
    let a := Real.exp L
    a * riemannThetaLeadIntegrand x a * Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) =
      riemannThetaPrefactor x := by
  intro L a
  have hL : 0 < L := riemannThetaSaddleL_pos hx
  have ha : 0 < a := Real.exp_pos L
  have hdisc : 0 < (1 + L) * x - 3 / 4 * L ^ 2 :=
    lt_trans (mul_pos hL hx) (mul_lt_saddleDiscriminant hx)
  have hK : 0 < riemannThetaSaddleK x := (riemannThetaSaddleK_bounds hx).1
  have hspec := riemannThetaSaddleL_spec hx
  have hpi_a : Real.pi * Real.exp L = x / L - 3 / 4 := by
    rw [eq_sub_iff_add_eq]
    field_simp [hL.ne']
    linarith
  have hfa : a * riemannThetaLeadIntegrand x a =
      L ^ x * Real.exp (L / 4 - x / L + 3 / 4) := by
    dsimp [riemannThetaLeadIntegrand, a]
    rw [Real.log_exp, ← Real.exp_mul L (-(3 / 4 : ℝ))]
    calc
      Real.exp L * (L ^ x * Real.exp (L * -(3 / 4 : ℝ)) * Real.exp (-Real.pi * Real.exp L))
        = L ^ x * (Real.exp L * Real.exp (L * -(3 / 4 : ℝ)) *
            Real.exp (-(x / L - 3 / 4))) := by
            rw [show -Real.pi * Real.exp L = -(Real.pi * Real.exp L) by ring, hpi_a]; ring
      _ = L ^ x * Real.exp (L / 4 - x / L + 3 / 4) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hsqrtK : Real.sqrt (2 * Real.pi / riemannThetaSaddleK x) =
      Real.sqrt (2 * Real.pi) * (L / Real.sqrt ((1 + L) * x - 3 / 4 * L ^ 2)) := by
    rw [riemannThetaSaddleK_eq_div hx, div_div_eq_mul_div, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq hL.le]
    ring
  rw [hfa, hsqrtK, riemannThetaPrefactor_def, Real.rpow_add hL, Real.rpow_one]
  dsimp [L]
  ring

/-- Polynomial power identity connecting `(∑_{a=1}^D monomial a (saddleMercatorRat a))^j` to
`saddleMercatorPowCoeff j r` for `r ≤ D`. -/
theorem mercatorPoly_pow_coeff_eq (D j r : ℕ) (hr : r ≤ D) :
    (((∑ a ∈ Finset.Icc 1 D, Polynomial.monomial a (saddleMercatorRat a)) ^ j).coeff r) =
      saddleMercatorPowCoeff j r := by
  induction j generalizing r with
  | zero =>
    rcases r with _ | r <;> simp [saddleMercatorPowCoeff, Polynomial.coeff_one]
  | succ j ih =>
    rw [pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
      saddleMercatorPowCoeff_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · have h0 : (∑ x ∈ Finset.Icc 1 D, if x = 0 then saddleMercatorRat x else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx0 : x ≠ 0 := by have := (Finset.mem_Icc.mp hx).1; omega
          simp only [hx0, ↓reduceIte]
      rw [h0, saddleMercatorRat_def]
      simp only [↓reduceIte, zero_mul]
    · rw [Finset.sum_eq_single k
        (fun b _ hbk ↦ by simp only [hbk, ↓reduceIte])
        (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hk_pos, hk_le.trans hr⟩)))]
      simp only [↓reduceIte, ih (r - k) (by omega)]

/-- Truncated cubic-and-higher real saddle phase polynomial in $\lambda$ up to degree $D$. -/
noncomputable def saddlePhasePolyR (D : ℕ) (x ε : ℝ) : ℝ[X] :=
  ∑ r ∈ Finset.Icc 3 D,
    Polynomial.monomial r
      (∑ s ∈ Finset.range 2,
        ∑ d ∈ Finset.range (r + 1),
          ((saddlePhaseCoeff r s d : ℝ) * ε ^ d * x ^ s))

/-- Definitional formula for `saddlePhasePolyR`. -/
theorem saddlePhasePolyR_def (D : ℕ) (x ε : ℝ) :
    saddlePhasePolyR D x ε =
      ∑ r ∈ Finset.Icc 3 D,
        Polynomial.monomial r
          (∑ s ∈ Finset.range 2,
            ∑ d ∈ Finset.range (r + 1),
              ((saddlePhaseCoeff r s d : ℝ) * ε ^ d * x ^ s)) :=
  rfl

private lemma sum_mul_sum_pow_eq_cauchy {A B : ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i, A < i → f i = 0) (hg : ∀ j, B < j → g j = 0) (u : ℝ) :
    (∑ i ∈ Finset.range (A + 1), f i * u ^ i) *
        (∑ j ∈ Finset.range (B + 1), g j * u ^ j) =
      ∑ k ∈ Finset.range (A + B + 1),
        (∑ i ∈ Finset.range (k + 1), f i * g (k - i)) * u ^ k := by
  let Pf : ℝ[X] := ∑ i ∈ Finset.range (A + 1), Polynomial.monomial i (f i)
  let Pg : ℝ[X] := ∑ j ∈ Finset.range (B + 1), Polynomial.monomial j (g j)
  have hPf_c : ∀ i, Pf.coeff i = f i := fun i ↦ by
    dsimp [Pf]; rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hi : i ≤ A
    · rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp only [h, ↓reduceIte])
        (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))]
      simp only [↓reduceIte]
    · rw [hf i (not_le.mp hi)]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hbi : b ≠ i := by have := Finset.mem_range.mp hb; omega
        simp only [hbi, ↓reduceIte]
  have hPg_c : ∀ j, Pg.coeff j = g j := fun j ↦ by
    dsimp [Pg]; rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    by_cases hj : j ≤ B
    · rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp only [h, ↓reduceIte])
        (fun h ↦ False.elim (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))))]
      simp only [↓reduceIte]
    · rw [hg j (not_le.mp hj)]
      exact Finset.sum_eq_zero fun b hb ↦ by
        have hbj : b ≠ j := by have := Finset.mem_range.mp hb; omega
        simp only [hbj, ↓reduceIte]
  have hPf_deg : Pf.natDegree ≤ A := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun i hi ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))⟩
  have hPg_deg : Pg.natDegree ≤ B := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j hj ↦
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩
  have hev_f : Pf.eval u = ∑ i ∈ Finset.range (A + 1), f i * u ^ i := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPf_deg)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hPf_c]
  have hev_g : Pg.eval u = ∑ j ∈ Finset.range (B + 1), g j * u ^ j := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPg_deg)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hPg_c]
  rw [← hev_f, ← hev_g, ← Polynomial.eval_mul,
    Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans (add_le_add hPf_deg hPg_deg)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hPf_c, hPg_c]

private lemma saddlePhasePolyR_pow_coeff_eq (D m k : ℕ) (hkD : k ≤ D) (x ε : ℝ) :
    ((saddlePhasePolyR D x ε) ^ m).coeff k =
      ∑ s ∈ Finset.range (m + 1),
        ∑ d ∈ Finset.range (k + 1),
          (saddlePhasePowCoeff m k s d : ℝ) * ε ^ d * x ^ s := by
  induction m generalizing k with
  | zero =>
    rcases k with _ | k <;> simp [saddlePhasePowCoeff, Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ', Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hlhs : (∑ r ∈ Finset.range (k + 1),
        (saddlePhasePolyR D x ε).coeff r * ((saddlePhasePolyR D x ε) ^ m).coeff (k - r)) =
        ∑ r ∈ Finset.range (k + 1),
          (∑ s₁ ∈ Finset.range 2, ∑ d₁ ∈ Finset.range (r + 1),
            (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁ * x ^ s₁) *
          (∑ s₂ ∈ Finset.range (m + 1), ∑ d₂ ∈ Finset.range (k - r + 1),
            (saddlePhasePowCoeff m (k - r) s₂ d₂ : ℝ) * ε ^ d₂ * x ^ s₂) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      by_cases hr3 : 3 ≤ r
      · have hcr : (saddlePhasePolyR D x ε).coeff r =
            ∑ s₁ ∈ Finset.range 2, ∑ d₁ ∈ Finset.range (r + 1),
              (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁ * x ^ s₁ := by
          dsimp [saddlePhasePolyR]
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial_apply]
          rw [Finset.sum_eq_single r (fun b _ hbr ↦ by simp only [hbr, ↓reduceIte])
            (fun hnot ↦ False.elim (hnot (Finset.mem_Icc.mpr ⟨hr3, hrk.trans hkD⟩)))]
          simp only [↓reduceIte]
        rw [hcr, ih (k - r) (by omega)]
      · have hcr0 : (saddlePhasePolyR D x ε).coeff r = 0 := by
          dsimp [saddlePhasePolyR]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hbr : r ≠ b := by have := (Finset.mem_Icc.mp hb).1; omega
          rw [Polynomial.coeff_monomial_apply]
          simp only [hbr.symm, ↓reduceIte]
        have hph0 : (∑ s₁ ∈ Finset.range 2, ∑ d₁ ∈ Finset.range (r + 1),
            (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁ * x ^ s₁) = 0 :=
          Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun d₁ _ ↦ by
            have hrlt : r < 3 := by omega
            simp [saddlePhaseCoeff_def, hrlt]
        rw [hcr0, hph0, zero_mul, zero_mul]
    rw [hlhs]
    have hterm_prod : ∀ r ∈ Finset.range (k + 1),
        (∑ s₁ ∈ Finset.range 2, ∑ d₁ ∈ Finset.range (r + 1),
            (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁ * x ^ s₁) *
          (∑ s₂ ∈ Finset.range (m + 1), ∑ d₂ ∈ Finset.range (k - r + 1),
            (saddlePhasePowCoeff m (k - r) s₂ d₂ : ℝ) * ε ^ d₂ * x ^ s₂) =
        ∑ s ∈ Finset.range (m + 2), ∑ d ∈ Finset.range (k + 1),
          (∑ s₁ ∈ Finset.range (s + 1), ∑ d₁ ∈ Finset.range (d + 1),
            (saddlePhaseCoeff r s₁ d₁ : ℝ) *
              (saddlePhasePowCoeff m (k - r) (s - s₁) (d - d₁) : ℝ)) * ε ^ d * x ^ s := by
      intro r hr
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      simp_rw [← Finset.sum_mul]
      have hc_s := sum_mul_sum_pow_eq_cauchy (A := 1) (B := m)
        (f := fun s₁ ↦ ∑ d₁ ∈ Finset.range (r + 1), (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁)
        (g := fun s₂ ↦ ∑ d₂ ∈ Finset.range (k - r + 1),
          (saddlePhasePowCoeff m (k - r) s₂ d₂ : ℝ) * ε ^ d₂)
        (fun s₁ hs₁ ↦ Finset.sum_eq_zero fun d₁ _ ↦ by
          have hs0 : s₁ ≠ 0 := by omega
          have hs1' : s₁ ≠ 1 := by omega
          have h0 : saddlePhaseCoeff r s₁ d₁ = 0 := by
            simp [saddlePhaseCoeff_def, hs0, hs1']
          rw [h0]; simp)
        (fun s₂ hs₂ ↦ Finset.sum_eq_zero fun d₂ _ ↦ by
          rw [saddlePhasePowCoeff_s_gt hs₂]; simp) x
      rw [show 1 + m + 1 = m + 2 by omega] at hc_s
      rw [hc_s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have inner_eq :
          (∑ s₁ ∈ Finset.range (s + 1),
            (∑ d₁ ∈ Finset.range (r + 1), (saddlePhaseCoeff r s₁ d₁ : ℝ) * ε ^ d₁) *
              (∑ d₂ ∈ Finset.range (k - r + 1),
                (saddlePhasePowCoeff m (k - r) (s - s₁) d₂ : ℝ) * ε ^ d₂)) =
          ∑ d ∈ Finset.range (k + 1),
            (∑ s₁ ∈ Finset.range (s + 1), ∑ d₁ ∈ Finset.range (d + 1),
              (saddlePhaseCoeff r s₁ d₁ : ℝ) *
                (saddlePhasePowCoeff m (k - r) (s - s₁) (d - d₁) : ℝ)) * ε ^ d := by
        trans ∑ s₁ ∈ Finset.range (s + 1),
          ∑ d ∈ Finset.range (k + 1),
            (∑ d₁ ∈ Finset.range (d + 1),
              (saddlePhaseCoeff r s₁ d₁ : ℝ) *
                (saddlePhasePowCoeff m (k - r) (s - s₁) (d - d₁) : ℝ)) * ε ^ d
        · refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          have hc_d := sum_mul_sum_pow_eq_cauchy (A := r) (B := k - r)
            (f := fun d₁ ↦ (saddlePhaseCoeff r s₁ d₁ : ℝ))
            (g := fun d₂ ↦ (saddlePhasePowCoeff m (k - r) (s - s₁) d₂ : ℝ))
            (fun d₁ hd₁ ↦ by
              have h0 : saddlePhaseCoeff r s₁ d₁ = 0 := by
                rw [saddlePhaseCoeff_def]
                split_ifs with h1 h2 h3 h4 h5
                · rfl
                · omega
                · rfl
                · omega
                · rfl
                · rfl
              rw [h0]; simp)
            (fun d₂ hd₂ ↦ by rw [saddlePhasePowCoeff_d_gt hd₂]; simp) ε
          rwa [show r + (k - r) + 1 = k + 1 by omega] at hc_d
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ ↦ (Finset.sum_mul _ _ _).symm
      rw [inner_eq, Finset.sum_mul]
    rw [Finset.sum_congr rfl hterm_prod, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [saddlePhasePowCoeff_def]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]

/-- Exact bivariate expansion of `(truncExpPoly N (saddlePhasePolyR D x ε)).coeff n` for `n ≤ D`
and `n ≤ N`. -/
theorem truncExpPoly_saddlePhasePolyR_coeff_eq {D N n : ℕ} (hnD : n ≤ D) (hnN : n ≤ N)
    (x ε : ℝ) :
    (Polynomial.truncExpPoly N (saddlePhasePolyR D x ε)).coeff n =
      ∑ s ∈ Finset.range (n + 1),
        ∑ d ∈ Finset.range (n + 1),
          (saddleExpBivarCoeff n s d : ℝ) * ε ^ d * x ^ s := by
  have hpow : ∀ m, ((saddlePhasePolyR D x ε) ^ m).coeff n =
      ∑ s ∈ Finset.range (m + 1),
        ∑ d ∈ Finset.range (n + 1),
          (saddlePhasePowCoeff m n s d : ℝ) * ε ^ d * x ^ s :=
    fun m ↦ saddlePhasePolyR_pow_coeff_eq D m n hnD x ε
  rw [Polynomial.truncExpPoly_def, Polynomial.finsetSum_coeff]
  have hsub_m : Finset.range (n + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ hnN)
  rw [← Finset.sum_subset hsub_m]
  · simp only [Polynomial.coeff_C_mul, hpow]
    have hexpand : ∀ m ∈ Finset.range (n + 1),
        ((m.factorial : ℝ)⁻¹) *
          (∑ s ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (n + 1),
            (saddlePhasePowCoeff m n s d : ℝ) * ε ^ d * x ^ s) =
        ∑ s ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          (((m.factorial : ℚ)⁻¹ * saddlePhasePowCoeff m n s d : ℚ) : ℝ) * ε ^ d * x ^ s := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpad : (∑ s ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (n + 1),
          (saddlePhasePowCoeff m n s d : ℝ) * ε ^ d * x ^ s) =
          ∑ s ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
            (saddlePhasePowCoeff m n s d : ℝ) * ε ^ d * x ^ s := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun s _ hs_not ↦ ?_
        have hms : m < s := by rw [Finset.mem_range] at hs_not; omega
        exact Finset.sum_eq_zero fun d _ ↦ by rw [saddlePhasePowCoeff_s_gt hms]; simp
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      push_cast; ring
    rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [saddleExpBivarCoeff_def, ← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    push_cast; rfl
  · intro m _ hm_not
    have hnm : n < m := by rw [Finset.mem_range] at hm_not; omega
    rw [Polynomial.coeff_C_mul, hpow m]
    have hsum0 : (∑ s ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (n + 1),
        (saddlePhasePowCoeff m n s d : ℝ) * ε ^ d * x ^ s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun d _ ↦ by
        rw [saddlePhasePowCoeff_eq_zero_of_lt (by omega : n < 3 * m)]; simp
    rw [hsum0, mul_zero]

/-- At saddle parameter `L = 1`, the first rational saddle-point coefficient evaluates to
`riemannThetaAsympCoeff 1 1 = 35 / 192`. -/
theorem riemannThetaAsympCoeff_one_one :
    riemannThetaAsympCoeff 1 1 = 35 / 192 := by
  rw [riemannThetaAsympCoeff_one]
  norm_num

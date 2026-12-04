module

public import PaperLib.Analysis.PDE.DegenerateParabolic.Fichera
public import PaperLib.Analysis.PDE.DegenerateParabolic.TacklindWeight
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Parabolic Maximum Principle and Half-Space Täcklind Uniqueness

This module establishes the compact-cylinder parabolic maximum principle and the
Kamynin–Khimchenko / Täcklind uniqueness theorem on half-spaces for second-order linear parabolic
equations with quadratic diffusion growth and linear drift growth:

* **Parabolic operator and compact-cylinder maximum principle**:
  `PaperLib.DegenerateParabolic.parabolicOp` and
  `PaperLib.DegenerateParabolic.parabolic_max_principle_compact`.
* **Half-space Kamynin–Khimchenko / Täcklind uniqueness**:
  `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace_loc`,
  `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace`, and
  `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace_away` on
  `(0, T] × {x : 0 < x_k}` under `|a_{ij}(τ, x)| ≤ C_a (‖x‖² + 1)`,
  `|b_i(τ, x)| ≤ C_b (‖x‖ + 1)`, `c(τ, x) ≤ 0`, `HasLogRadialTacklindGrowth · T h` at infinity
  (or away from `x_k = 0`), and `o(Φ(x_k))` control near `x_k = 0⁺`.

## Main declarations

* `PaperLib.DegenerateParabolic.parabolicOp`, `PaperLib.DegenerateParabolic.parabolicOp_def`,
  `PaperLib.DegenerateParabolic.parabolicOp_zero`,
  `PaperLib.DegenerateParabolic.parabolicOp_const`,
  `PaperLib.DegenerateParabolic.parabolicOp_neg`, `PaperLib.DegenerateParabolic.parabolicOp_smul`,
  `PaperLib.DegenerateParabolic.parabolicOp_add`, `PaperLib.DegenerateParabolic.parabolicOp_sub`,
  `PaperLib.DegenerateParabolic.parabolic_max_principle_compact`.
* `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace_loc`,
  `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace`,
  `PaperLib.DegenerateParabolic.eq_of_parabolicOp_eq_of_linear_growth_halfspace_away`.

## References

* D. G. Aronson and P. Besala, *Uniqueness of solutions of the Cauchy problem for parabolic
  equations*, J. Math. Anal. Appl. 13 (1966), 516–526. doi:10.1016/0022-247x(66)90046-1.
* S. Eidelman, S. Kamin, and F. Porper, *Uniqueness of solutions of the Cauchy problem for
  parabolic equations degenerating at infinity*, Asymptotic Anal. 22 (2000), 349–358.
  doi:10.3233/asy-2000-388.
* C. D. Hill, *A sharp maximum principle for degenerate elliptic-parabolic equations*, Indiana
  Univ. Math. J. 20 (1970), 213–229. doi:10.1512/iumj.1971.20.20020.
* O. A. Oleĭnik and E. V. Radkevič, *Second Order Equations with Nonnegative Characteristic Form*,
  Springer, 1973. doi:10.1007/978-1-4684-8965-1.
-/

public section

noncomputable section

open Filter Set Real MeasureTheory
open scoped Topology InnerProductSpace

namespace PaperLib.DegenerateParabolic

/-! ### Part 1: Parabolic Maximum Principle and Half-Space Täcklind Uniqueness -/

section ParabolicHalfSpace

/-- Forward-time linear parabolic differential operator in non-divergence form:
`(\mathcal{L}_{\mathrm{parab}} u)(τ, x) = ∂_τ u(τ, x) - (\mathcal{L} u(τ, ·))(x)`. -/
@[expose]
def parabolicOp {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  deriv (fun s ↦ u s x) τ - ellipticParabolicOp (a τ) (b τ) (c τ) (u τ) x

theorem parabolicOp_def {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    parabolicOp a b c u τ x =
      deriv (fun s ↦ u s x) τ - ellipticParabolicOp (a τ) (b τ) (c τ) (u τ) x :=
  rfl

@[simp]
theorem parabolicOp_zero {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    parabolicOp a b c 0 τ x = 0 := by
  simp [parabolicOp_def]

@[simp]
theorem parabolicOp_const {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (κ τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    parabolicOp a b c (fun _ _ ↦ κ) τ x = -(c τ x * κ) := by
  rw [parabolicOp_def, deriv_const, ellipticParabolicOp_const, zero_sub]

@[simp]
theorem parabolicOp_neg {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    parabolicOp a b c (-u) τ x = -parabolicOp a b c u τ x := by
  have ht : deriv (fun s ↦ -u s x) τ = -deriv (fun s ↦ u s x) τ := deriv.neg
  simp only [parabolicOp_def, Pi.neg_apply, ht]
  have hel : ellipticParabolicOp (a τ) (b τ) (c τ) (-u τ) x =
      -ellipticParabolicOp (a τ) (b τ) (c τ) (u τ) x := ellipticParabolicOp_neg _ _ _ _ _
  rw [hel]
  ring

@[simp]
theorem parabolicOp_smul {m : ℕ}
    (a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (r : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (τ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    parabolicOp a b c (r • u) τ x = r * parabolicOp a b c u τ x := by
  have ht : deriv (fun s ↦ r * u s x) τ = r * deriv (fun s ↦ u s x) τ := deriv_const_mul_field r
  simp only [parabolicOp_def, Pi.smul_apply, smul_eq_mul, ht]
  have hel : ellipticParabolicOp (a τ) (b τ) (c τ) (r • u τ) x =
      r * ellipticParabolicOp (a τ) (b τ) (c τ) (u τ) x := ellipticParabolicOp_smul _ _ _ _ _ _
  rw [hel]
  ring

theorem parabolicOp_add {m : ℕ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    parabolicOp a b c (u + v) τ x = parabolicOp a b c u τ x + parabolicOp a b c v τ x := by
  have ht : deriv (fun s ↦ u s x + v s x) τ =
      deriv (fun s ↦ u s x) τ + deriv (fun s ↦ v s x) τ :=
    (hu_t.hasDerivAt.add hv_t.hasDerivAt).deriv
  simp only [parabolicOp_def, Pi.add_apply, ht]
  rw [ellipticParabolicOp_add hu_x hv_x]
  ring

theorem parabolicOp_sub {m : ℕ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {τ : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hu_x : ContDiffAt ℝ 2 (u τ) x) (hv_x : ContDiffAt ℝ 2 (v τ) x)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hv_t : DifferentiableAt ℝ (fun s ↦ v s x) τ) :
    parabolicOp a b c (u - v) τ x = parabolicOp a b c u τ x - parabolicOp a b c v τ x := by
  rw [sub_eq_add_neg, parabolicOp_add hu_x hv_x.neg hu_t hv_t.neg, parabolicOp_neg,
    sub_eq_add_neg]

private lemma deriv_nonneg_of_isMaxOn_Ioc {f : ℝ → ℝ} {τ₁ τ₂ τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioc τ₁ τ₂) (hf : DifferentiableAt ℝ f τ₀)
    (hmax : ∀ s ∈ Icc τ₁ τ₂, f s ≤ f τ₀) :
    0 ≤ deriv f τ₀ := by
  have hslope : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 ≤ h⁻¹ * (f (τ₀ + h) - f τ₀) := by
    have hlt : Ioo (τ₁ - τ₀) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (sub_neg.2 hτ₀.1)
    filter_upwards [hlt] with h hh
    have hle_τ₀ : τ₀ + h ≤ τ₀ := by linarith [hh.2]
    have hs : τ₀ + h ∈ Icc τ₁ τ₂ := ⟨by linarith [hh.1], hle_τ₀.trans hτ₀.2⟩
    have hle : f (τ₀ + h) ≤ f τ₀ := hmax (τ₀ + h) hs
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hh.2.le) (sub_nonpos.2 hle)
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (f (τ₀ + h) - f τ₀)) (𝓝[<] 0) (𝓝 (deriv f τ₀)) := by
    simpa [smul_eq_mul] using hf.hasDerivAt.tendsto_slope_zero_left
  exact ge_of_tendsto htend hslope

/-- Compact-cylinder parabolic maximum principle: if `w` is continuous on `[τ₁, τ₂] × K`,
satisfies `w ≤ M` (`M ≥ 0`) on the parabolic boundary `({τ₁} × K) ∪ ([τ₁, τ₂] × frontier K)`,
and `parabolicOp a b c w < 0` on `(τ₁, τ₂] × interior K` with `A ≥ 0` and `c ≤ 0`, then
`w ≤ M` throughout `[τ₁, τ₂] × K`. -/
theorem parabolic_max_principle_compact {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {τ₁ τ₂ M : ℝ} (hτ : τ₁ < τ₂) (hM : 0 ≤ M)
    (ha : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ interior K →
      ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (hc : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ interior K →
      c τ x ≤ 0)
    (hw_cont : ContinuousOn (Function.uncurry w) (Icc τ₁ τ₂ ×ˢ K))
    (hw_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ interior K →
      ContDiffAt ℝ 2 (w τ) x)
    (hw_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ interior K →
      DifferentiableAt ℝ (fun s ↦ w s x) τ)
    (hw_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ interior K →
      parabolicOp a b c w τ x < 0)
    (hw_init : ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ K → w τ₁ x ≤ M)
    (hw_lat : ∀ ⦃τ : ℝ⦄, τ ∈ Icc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ frontier K →
      w τ x ≤ M) :
    ∀ ⦃τ : ℝ⦄, τ ∈ Icc τ₁ τ₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, x ∈ K → w τ x ≤ M := by
  by_contra! hex
  obtain ⟨τ', hτ', x', hx', hgt⟩ := hex
  have hne : (Icc τ₁ τ₂ ×ˢ K).Nonempty := ⟨(τ', x'), ⟨hτ', hx'⟩⟩
  obtain ⟨⟨τ₀, x₀⟩, hp₀, hmax⟩ := (isCompact_Icc.prod hK).exists_isMaxOn hne hw_cont
  have hmax' : ∀ p ∈ Icc τ₁ τ₂ ×ˢ K, w p.1 p.2 ≤ w τ₀ x₀ := fun p hp ↦
    isMaxOn_iff.mp hmax p hp
  have hmx : w τ' x' ≤ w τ₀ x₀ := hmax' (τ', x') ⟨hτ', hx'⟩
  have hw_pos : M < w τ₀ x₀ := hgt.trans_le hmx
  have hτ₀_ne : τ₀ ≠ τ₁ := fun h ↦ by subst h; linarith [hw_init hp₀.2]
  have hτ₀_mem : τ₀ ∈ Ioc τ₁ τ₂ := ⟨lt_of_le_of_ne hp₀.1.1 hτ₀_ne.symm, hp₀.1.2⟩
  have hx₀_not_fr : x₀ ∉ frontier K := fun hfr ↦ by linarith [hw_lat hp₀.1 hfr]
  have hx₀_int : x₀ ∈ interior K := by
    rw [frontier, hK.isClosed.closure_eq] at hx₀_not_fr
    by_contra hnot
    exact hx₀_not_fr ⟨hp₀.2, hnot⟩
  have hmax_x : IsLocalMax (w τ₀) x₀ := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [mem_interior_iff_mem_nhds.mp hx₀_int] with x hx
    exact hmax' (τ₀, x) ⟨hp₀.1, hx⟩
  have hfd_zero : fderiv ℝ (w τ₀) x₀ = 0 := hmax_x.fderiv_eq_zero
  have hsec_nonpos : ∑ i : Fin m, ∑ j : Fin m,
      a τ₀ x₀ i j * fderiv ℝ (fderiv ℝ (w τ₀)) x₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ 0 :=
    TauCeti.PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax (ha hτ₀_mem hx₀_int)
      (hw_c2 hτ₀_mem hx₀_int) hmax_x
  have hc_nonpos : c τ₀ x₀ * w τ₀ x₀ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (hc hτ₀_mem hx₀_int) (hM.trans hw_pos.le)
  have hell_nonpos : ellipticParabolicOp (a τ₀) (b τ₀) (c τ₀) (w τ₀) x₀ ≤ 0 := by
    rw [ellipticParabolicOp_def, hfd_zero]
    simp only [zero_apply]
    linarith
  have hdt_nonneg : 0 ≤ deriv (fun s ↦ w s x₀) τ₀ :=
    deriv_nonneg_of_isMaxOn_Ioc hτ₀_mem (hw_diff hτ₀_mem hx₀_int) fun s hs ↦
      hmax' (s, x₀) ⟨hs, hp₀.2⟩
  have hpde := hw_pde hτ₀_mem hx₀_int
  rw [parabolicOp_def] at hpde
  linarith

private def sqRadiusNorm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖x‖ ^ 2 + Real.exp 2

private lemma sqRadiusNorm_pos {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    0 < sqRadiusNorm x := by
  dsimp [sqRadiusNorm]; positivity

private lemma logRadialCoord_eq_half_log {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    logRadialCoord x = (1 / 2) * Real.log (sqRadiusNorm x) := by
  rw [logRadialCoord_def, sqRadiusNorm, Real.log_sqrt (by positivity), one_div, mul_comm]; ring

private lemma contDiff_sqRadiusNorm {m : ℕ} :
    ContDiff ℝ 2 (sqRadiusNorm (m := m)) :=
  (contDiff_id.norm_sq ℝ).add contDiff_const

private lemma contDiff_logRadialCoord {m : ℕ} :
    ContDiff ℝ 2 (logRadialCoord (m := m)) := by
  have heq : (logRadialCoord (m := m)) = fun x ↦ (1 / 2) * Real.log (sqRadiusNorm x) :=
    funext logRadialCoord_eq_half_log
  rw [heq]
  exact contDiff_const.mul (contDiff_sqRadiusNorm.log fun x ↦ (sqRadiusNorm_pos x).ne')

private lemma hasFDerivAt_sqRadiusNorm {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt sqRadiusNorm (2 • innerSL ℝ x) x := by
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y - 0‖ ^ 2)
      (2 • innerSL ℝ (x - 0)) x := TauCeti.hasFDerivAt_norm_sq_sub 0 x
  have heq : (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖y - 0‖ ^ 2 + Real.exp 2) = sqRadiusNorm :=
    funext fun y ↦ by simp [sqRadiusNorm]
  rw [← heq]
  simpa [sub_zero] using h0.add_const (Real.exp 2)

private lemma fderiv_logRadialCoord_apply {m : ℕ} (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ logRadialCoord x v = ⟪x, v⟫_ℝ / sqRadiusNorm x := by
  have heq : (logRadialCoord (m := m)) = fun y ↦ (1 / 2) * Real.log (sqRadiusNorm y) :=
    funext logRadialCoord_eq_half_log
  rw [heq]
  have hlog := ((hasFDerivAt_sqRadiusNorm x).log (sqRadiusNorm_pos x).ne').const_mul (1 / 2 : ℝ)
  rw [hlog.fderiv]
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
  have hS_ne : sqRadiusNorm x ≠ 0 := (sqRadiusNorm_pos x).ne'
  rw [nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

private lemma fderiv_logRadialCoord_single {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    fderiv ℝ logRadialCoord x (EuclideanSpace.single i 1) = x i / sqRadiusNorm x := by
  rw [fderiv_logRadialCoord_apply, EuclideanSpace.inner_single_right]; simp

private lemma fderiv_fderiv_logRadialCoord_single {m : ℕ}
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ logRadialCoord) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (if i = j then (1 : ℝ) else 0) / sqRadiusNorm x -
        2 * x i * x j / sqRadiusNorm x ^ 2 := by
  have h2 : ContDiffAt ℝ 2 logRadialCoord x := contDiff_logRadialCoord.contDiffAt
  have hsymm : fderiv ℝ (fderiv ℝ logRadialCoord) x (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ logRadialCoord) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) :=
    (h2.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
  have hclm : HasFDerivAt (fun y ↦ fderiv ℝ logRadialCoord y (EuclideanSpace.single i 1))
      ((fderiv ℝ (fderiv ℝ logRadialCoord) x).flip (EuclideanSpace.single i 1)) x :=
    h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
  have hfun : (fun y : EuclideanSpace ℝ (Fin m) ↦
      fderiv ℝ logRadialCoord y (EuclideanSpace.single i 1)) =
      fun y ↦ y i * (sqRadiusNorm y)⁻¹ :=
    funext fun y ↦ by rw [fderiv_logRadialCoord_single y i, div_eq_mul_inv]
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hinv_base : HasFDerivAt (fun r : ℝ ↦ r⁻¹)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(sqRadiusNorm x ^ 2)⁻¹))
      (sqRadiusNorm x) :=
    hasFDerivAt_inv (sqRadiusNorm_pos x).ne'
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ (sqRadiusNorm y)⁻¹)
      ((-(sqRadiusNorm x ^ 2)⁻¹) • (2 • innerSL ℝ x)) x := by
    refine (hinv_base.comp x (hasFDerivAt_sqRadiusNorm x)).congr_fderiv ?_
    ext v; simp; ring
  have hprod := hproj.mul hinv
  rw [hfun] at hclm
  have happ := DFunLike.congr_fun (hclm.unique hprod) (EuclideanSpace.single j 1)
  simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, EuclideanSpace.coe_proj, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    one_mul, PiLp.single_apply] at happ
  rw [hsymm] at happ
  rw [happ]
  have hS_ne : sqRadiusNorm x ≠ 0 := (sqRadiusNorm_pos x).ne'
  by_cases hij : i = j
  · subst hij; simp; field_simp; ring
  · simp [hij]; field_simp

private lemma sqRadiusNorm_bounds {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 + 1 ≤ sqRadiusNorm x ∧
      ‖x‖ * (‖x‖ + 1) ≤ 2 * sqRadiusNorm x ∧
      (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 ≤ sqRadiusNorm x ^ 2 := by
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) he1 2
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : ‖x‖ ^ 2 + 1 ≤ sqRadiusNorm x := by dsimp [sqRadiusNorm]; linarith
  have h2 : ‖x‖ * (‖x‖ + 1) ≤ 2 * sqRadiusNorm x := by
    dsimp [sqRadiusNorm]
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have h3 : (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 ≤ sqRadiusNorm x ^ 2 := by
    have hle2 : ‖x‖ ^ 2 ≤ sqRadiusNorm x := by dsimp [sqRadiusNorm]; linarith
    have hsq : sqRadiusNorm x ^ 2 = sqRadiusNorm x * sqRadiusNorm x := sq (sqRadiusNorm x)
    rw [hsq]
    exact mul_le_mul h1 hle2 (sq_nonneg ‖x‖) (sqRadiusNorm_pos x).le
  exact ⟨h1, h2, h3⟩

private lemma parabolicOp_logRadialExp_pos {m : ℕ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Ca Cb α β ρ₀ τ₀ τ : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hα : 1 ≤ α)
    (hβ : (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 + 1 ≤ β)
    {x : EuclideanSpace ℝ (Fin m)}
    (ha_pos : ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (ha_bnd : ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1))
    (hb_bnd : ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1))
    (hc_nonpos : c τ x ≤ 0) :
    0 < parabolicOp a b c
      (fun s y ↦ Real.exp (α * (logRadialCoord y - ρ₀) + β * (s - τ₀))) τ x := by
  let B : ℝ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s y ↦ Real.exp (α * (logRadialCoord y - ρ₀) + β * (s - τ₀))
  have hB_pos : 0 < B τ x := Real.exp_pos _
  have ht_deriv : deriv (fun s ↦ B s x) τ = β * B τ x := by
    have hd : HasDerivAt (fun s ↦ α * (logRadialCoord x - ρ₀) + β * (s - τ₀))
        (0 + β * 1) τ :=
      (hasDerivAt_const τ _).add (((hasDerivAt_id' τ).sub_const τ₀).const_mul β)
    simpa [B, mul_comm] using (hd.exp).deriv
  have hx_fderiv : ∀ y : EuclideanSpace ℝ (Fin m),
      fderiv ℝ (B τ) y = (α * B τ y) • fderiv ℝ logRadialCoord y := fun y ↦ by
    have hd : HasFDerivAt (fun z ↦ α * (logRadialCoord z - ρ₀) + β * (τ - τ₀))
        (α • fderiv ℝ logRadialCoord y) y :=
      (((contDiff_logRadialCoord.contDiffAt.differentiableAt (by simp)).hasFDerivAt.sub_const
        ρ₀).const_mul α).add_const _
    rw [hd.exp.fderiv, smul_smul, mul_comm]
  have hx_d1 : ∀ y i, fderiv ℝ (B τ) y (EuclideanSpace.single i 1) =
      α * B τ y * (y i / sqRadiusNorm y) := fun y i ↦ by
    rw [hx_fderiv y, smul_apply, smul_eq_mul, fderiv_logRadialCoord_single]
  have hx_d2 : ∀ i j,
      fderiv ℝ (fderiv ℝ (B τ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        B τ x * (α * ((if i = j then (1 : ℝ) else 0) / sqRadiusNorm x -
            2 * x i * x j / sqRadiusNorm x ^ 2) +
          α ^ 2 * (x i / sqRadiusNorm x) * (x j / sqRadiusNorm x)) := fun i j ↦ by
    have hB_c2 : ContDiffAt ℝ 2 (B τ) x := by
      unfold B
      exact ((contDiff_const.mul (contDiff_logRadialCoord.sub contDiff_const)).add
        contDiff_const).exp.contDiffAt
    have hsymmB : fderiv ℝ (fderiv ℝ (B τ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ (B τ)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      (hB_c2.isSymmSndFDerivAt (by simp)) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    have hclm : HasFDerivAt (fun y ↦ fderiv ℝ (B τ) y (EuclideanSpace.single i 1))
        ((fderiv ℝ (fderiv ℝ (B τ)) x).flip (EuclideanSpace.single i 1)) x :=
      hB_c2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
    have hfun : (fun y ↦ fderiv ℝ (B τ) y (EuclideanSpace.single i 1)) =
        fun y ↦ (α * B τ y) * fderiv ℝ logRadialCoord y (EuclideanSpace.single i 1) :=
      funext fun y ↦ by rw [hx_fderiv y, smul_apply, smul_eq_mul]
    have h1 : HasFDerivAt (fun y ↦ α * B τ y) (α • fderiv ℝ (B τ) x) x :=
      ((hB_c2.differentiableAt (by simp)).hasFDerivAt).const_mul α
    have h2 : HasFDerivAt (fun y ↦ fderiv ℝ logRadialCoord y (EuclideanSpace.single i 1))
        ((fderiv ℝ (fderiv ℝ logRadialCoord) x).flip (EuclideanSpace.single i 1)) x :=
      contDiff_logRadialCoord.contDiffAt.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
    rw [hfun] at hclm
    have happ := DFunLike.congr_fun (hclm.unique (h1.mul h2)) (EuclideanSpace.single j 1)
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul] at happ
    have hsymmL : fderiv ℝ (fderiv ℝ logRadialCoord) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ logRadialCoord) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) :=
      (contDiff_logRadialCoord.contDiffAt.isSymmSndFDerivAt (by simp))
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    rw [hsymmB, hsymmL] at happ
    rw [happ, hx_d1 x j, fderiv_logRadialCoord_single, fderiv_fderiv_logRadialCoord_single]
    ring
  have hS_pos : 0 < sqRadiusNorm x := sqRadiusNorm_pos x
  obtain ⟨hb1, hb2, hb3⟩ := sqRadiusNorm_bounds x
  have hquad_nn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j := by
    have hq := ha_pos x
    simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum] at hq
    refine hq.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
  have htrace_le : ∑ i : Fin m, a τ x i i ≤ m * Ca * sqRadiusNorm x := by
    calc ∑ i : Fin m, a τ x i i ≤ ∑ i : Fin m, |a τ x i i| :=
          Finset.sum_le_sum fun i _ ↦ le_abs_self _
      _ ≤ ∑ _ : Fin m, Ca * (‖x‖ ^ 2 + 1) := Finset.sum_le_sum fun i _ ↦ ha_bnd i i
      _ = m * (Ca * (‖x‖ ^ 2 + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ m * (Ca * sqRadiusNorm x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1 hCa) (Nat.cast_nonneg _)
      _ = m * Ca * sqRadiusNorm x := by ring
  have hq_le : ∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j ≤
      m ^ 2 * Ca * sqRadiusNorm x ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j
        ≤ ∑ i : Fin m, ∑ j : Fin m, |a τ x i j| * ‖x‖ * ‖x‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
            have hxj : |x j| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
            calc a τ x i j * x i * x j ≤ |a τ x i j * x i * x j| := le_abs_self _
              _ = |a τ x i j| * |x i| * |x j| := by simp [abs_mul]
              _ ≤ |a τ x i j| * ‖x‖ * ‖x‖ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)) hxj
                  (abs_nonneg _) (by positivity)
      _ ≤ ∑ _ : Fin m, ∑ _ : Fin m, Ca * (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have := mul_le_mul_of_nonneg_right (ha_bnd i j) (sq_nonneg ‖x‖)
            linarith [show Ca * (‖x‖ ^ 2 + 1) * ‖x‖ * ‖x‖ =
              Ca * (‖x‖ ^ 2 + 1) * ‖x‖ ^ 2 by ring]
      _ = m ^ 2 * (Ca * ((‖x‖ ^ 2 + 1) * ‖x‖ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; ring
      _ ≤ m ^ 2 * (Ca * sqRadiusNorm x ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb3 hCa) (sq_nonneg _)
      _ = m ^ 2 * Ca * sqRadiusNorm x ^ 2 := by ring
  have hdrift_le : fderiv ℝ (B τ) x (b τ x) ≤ B τ x * (α * (2 * m * Cb)) := by
    rw [hx_fderiv x, smul_apply, smul_eq_mul, fderiv_logRadialCoord_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    have hsum : ∑ i : Fin m, b τ x i * x i ≤ 2 * m * Cb * sqRadiusNorm x := by
      calc ∑ i : Fin m, b τ x i * x i ≤ ∑ i : Fin m, |b τ x i| * |x i| :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ ∑ _ : Fin m, (Cb * (‖x‖ + 1)) * ‖x‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul (hb_bnd i)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i)
              (abs_nonneg _) (by positivity)
        _ = m * (Cb * (‖x‖ * (‖x‖ + 1))) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ m * (Cb * (2 * sqRadiusNorm x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb2 hCb) (Nat.cast_nonneg _)
        _ = 2 * m * Cb * sqRadiusNorm x := by ring
    have hdiv : (∑ i : Fin m, b τ x i * x i) / sqRadiusNorm x ≤ 2 * m * Cb :=
      (div_le_iff₀ hS_pos).2 hsum
    have _hα_pos : 0 < α := zero_lt_one.trans_le hα
    calc α * B τ x * ((∑ i : Fin m, b τ x i * x i) / sqRadiusNorm x)
        ≤ α * B τ x * (2 * m * Cb) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = B τ x * (α * (2 * m * Cb)) := by ring
  have hsec_sum : ∑ i : Fin m, ∑ j : Fin m,
      a τ x i j * fderiv ℝ (fderiv ℝ (B τ)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤
      B τ x * (α * (m * Ca) + α ^ 2 * (m ^ 2 * Ca)) := by
    have hdiag_sum : ∑ i : Fin m, ∑ j : Fin m,
        a τ x i j * ((if i = j then (1 : ℝ) else 0) / sqRadiusNorm x) =
        (∑ i : Fin m, a τ x i i) / sqRadiusNorm x := by
      have hrow : ∀ i : Fin m,
          ∑ j : Fin m, a τ x i j * ((if i = j then (1 : ℝ) else 0) / sqRadiusNorm x) =
            a τ x i i / sqRadiusNorm x := fun i ↦ by
        rw [Finset.sum_eq_single i]
        · simp [div_eq_mul_inv]
        · intro j _ hij; simp [hij.symm]
        · simp
      rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    have hquad_sum : ∑ i : Fin m, ∑ j : Fin m,
        a τ x i j * (2 * x i * x j / sqRadiusNorm x ^ 2) =
        2 * (∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2 := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        show a τ x i j * (2 * x i * x j / sqRadiusNorm x ^ 2) =
          (2 / sqRadiusNorm x ^ 2) * (a τ x i j * x i * x j) by ring]
      simp only [← Finset.mul_sum]; ring
    have hquad_sum2 : ∑ i : Fin m, ∑ j : Fin m,
        a τ x i j * (α ^ 2 * (x i / sqRadiusNorm x) * (x j / sqRadiusNorm x)) =
        α ^ 2 * ((∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2) := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        show a τ x i j * (α ^ 2 * (x i / sqRadiusNorm x) * (x j / sqRadiusNorm x)) =
          (α ^ 2 / sqRadiusNorm x ^ 2) * (a τ x i j * x i * x j) by ring]
      simp only [← Finset.mul_sum]; ring
    have hrewrite : ∑ i : Fin m, ∑ j : Fin m,
        a τ x i j * fderiv ℝ (fderiv ℝ (B τ)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        B τ x * (α * ((∑ i : Fin m, a τ x i i) / sqRadiusNorm x -
            2 * (∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2) +
          α ^ 2 * ((∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2)) := by
      have hsplit : ∀ i j : Fin m,
          a τ x i j * fderiv ℝ (fderiv ℝ (B τ)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          B τ x * α * (a τ x i j * ((if i = j then (1 : ℝ) else 0) / sqRadiusNorm x)) -
            B τ x * α * (a τ x i j * (2 * x i * x j / sqRadiusNorm x ^ 2)) +
            B τ x * (a τ x i j * (α ^ 2 * (x i / sqRadiusNorm x) * (x j / sqRadiusNorm x))) :=
        fun i j ↦ by rw [hx_d2 i j]; ring
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdiag_sum, hquad_sum, hquad_sum2]; ring
    rw [hrewrite]
    have h1 : (∑ i : Fin m, a τ x i i) / sqRadiusNorm x ≤ m * Ca :=
      (div_le_iff₀ hS_pos).2 htrace_le
    have h2 : 0 ≤ 2 * (∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2 :=
      by positivity
    have h3 : (∑ i : Fin m, ∑ j : Fin m, a τ x i j * x i * x j) / sqRadiusNorm x ^ 2 ≤ m ^ 2 * Ca :=
      (div_le_iff₀ (sq_pos_of_pos hS_pos)).2 hq_le
    have hα_pos : 0 < α := zero_lt_one.trans_le hα
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) hα_pos.le)
      (mul_le_mul_of_nonneg_left h3 (sq_nonneg α))) hB_pos.le
  have hc_term : c τ x * B τ x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_nonpos hB_pos.le
  have hα_le_sq : α ≤ α ^ 2 := by nlinarith
  have hCa_nn : 0 ≤ m * Ca := by positivity
  have hCb_nn : 0 ≤ 2 * m * Cb := by positivity
  have hcomb : α * (m * Ca) + α ^ 2 * (m ^ 2 * Ca) + α * (2 * m * Cb) + 1 ≤ β := by nlinarith
  rw [parabolicOp_def, ht_deriv, ellipticParabolicOp_def]
  nlinarith

private lemma slab_compact_frontier {m : ℕ} (k : Fin m) {δ R₁ : ℝ} :
    IsClosed {y : EuclideanSpace ℝ (Fin m) | δ ≤ y k ∧ logRadialCoord y ≤ R₁} ∧
      IsCompact {y : EuclideanSpace ℝ (Fin m) | δ ≤ y k ∧ logRadialCoord y ≤ R₁} ∧
      (∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄,
        y ∈ frontier {y : EuclideanSpace ℝ (Fin m) | δ ≤ y k ∧ logRadialCoord y ≤ R₁} →
          y k = δ ∨ logRadialCoord y = R₁) := by
  let K : Set (EuclideanSpace ℝ (Fin m)) := {y | δ ≤ y k ∧ logRadialCoord y ≤ R₁}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (EuclideanSpace.proj k).continuous).inter
      (isClosed_le contDiff_logRadialCoord.continuous continuous_const)
  have hK_sub : K ⊆ Metric.closedBall 0 (Real.exp R₁) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖y‖ ≤ Real.sqrt (‖y‖ ^ 2 + Real.exp 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (Real.exp_pos 2).le)
    have h2 : Real.sqrt (‖y‖ ^ 2 + Real.exp 2) ≤ Real.exp R₁ := by
      rw [← Real.log_le_iff_le_exp (Real.sqrt_pos.2 (by positivity))]
      exact hy.2
    exact h1.trans h2
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.exp R₁)).of_isClosed_subset
      hK_closed hK_sub
  refine ⟨hK_closed, hK_compact, fun y hy ↦ ?_⟩
  rw [frontier, hK_closed.closure_eq] at hy
  by_contra hnot
  push Not at hnot
  have hopen : IsOpen ({z : EuclideanSpace ℝ (Fin m) | δ < z k} ∩
      {z : EuclideanSpace ℝ (Fin m) | logRadialCoord z < R₁}) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj k).continuous).inter
      (isOpen_lt contDiff_logRadialCoord.continuous continuous_const)
  have hsub : ({z : EuclideanSpace ℝ (Fin m) | δ < z k} ∩
      {z : EuclideanSpace ℝ (Fin m) | logRadialCoord z < R₁}) ⊆ K :=
    fun z hz ↦ ⟨hz.1.le, hz.2.le⟩
  exact hy.2 (interior_maximal hsub hopen
    ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hnot.1), lt_of_le_of_ne hy.1.2 hnot.2⟩)

private noncomputable def halfspaceBarrier {m : ℕ} (k : Fin m)
    (Φ : ℝ → ℝ) (t₁ R₁ M₁ C_out α β η : ℝ) (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  M₁ * Real.exp (β * (s - t₁)) +
    C_out * Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁)) + η * Φ (y k)

private lemma halfspaceBarrier_apply {m : ℕ} (k : Fin m)
    (Φ : ℝ → ℝ) (t₁ R₁ M₁ C_out α β η s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η s y =
      M₁ * Real.exp (β * (s - t₁)) +
        C_out * Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁)) + η * Φ (y k) :=
  rfl

private lemma parabolicOp_halfspace_barrier_pos {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : ℝ → ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (ha_pos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (ha_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1))
    (hb_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1))
    (hc_nonpos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      c τ x ≤ 0)
    (hΦ_c2 : ∀ ⦃y : ℝ⦄, 0 < y → ContDiffAt ℝ 2 Φ y)
    (hΦ_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) τ x)
    {t₁ τ R₁ M₁ C_out α β η : ℝ}
    (ht₁_nn : 0 ≤ t₁) (hτ_T : τ ≤ T)
    (hM₁_pos : 0 < M₁) (hCout_nn : 0 ≤ C_out) (hη_pos : 0 < η)
    (hα_one : 1 ≤ α) (hβ_ge : (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 + 1 ≤ β) :
    ContinuousOn (Function.uncurry (halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η))
        (Icc t₁ τ ×ˢ {y : EuclideanSpace ℝ (Fin m) | 0 < y k}) ∧
      (∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        ContDiffAt ℝ 2 (halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η s) y) ∧
      (∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        DifferentiableAt ℝ (fun r ↦ halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η r y) s) ∧
      (∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        0 < parabolicOp a b c (halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η) s y) := by
  have hβ_pos : 0 < β := by
    have : 0 ≤ (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 := by positivity
    linarith
  let E_time : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun s _ ↦ Real.exp (β * (s - t₁))
  let B : ℝ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s y ↦ Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁))
  let W0 : ℝ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s y ↦ M₁ * E_time s y + C_out * B s y + η * Φ (y k)
  have hW_eq0 : halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η = W0 := by
    ext s y; exact halfspaceBarrier_apply k Φ t₁ R₁ M₁ C_out α β η s y
  have hW_cont : ContinuousOn (Function.uncurry W0)
      (Icc t₁ τ ×ˢ {y : EuclideanSpace ℝ (Fin m) | 0 < y k}) := by
    have hE_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ E_time p.1 p.2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
    have hB_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ B p.1 p.2) :=
      Real.continuous_exp.comp ((continuous_const.mul
        ((contDiff_logRadialCoord.continuous.comp continuous_snd).sub continuous_const)).add
        (continuous_const.mul (continuous_fst.sub continuous_const)))
    have hΦ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ Φ (p.2 k))
        (Icc t₁ τ ×ˢ {y : EuclideanSpace ℝ (Fin m) | 0 < y k}) := fun p hp ↦
      (hΦ_c2 hp.2).continuousAt.comp_continuousWithinAt
        (f := fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ q.2 k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).continuousWithinAt
    exact ((continuous_const.mul hE_cont).continuousOn.add
      (continuous_const.mul hB_cont).continuousOn).add (continuousOn_const.mul hΦ_cont)
  have hW_c2 : ∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ →
      ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k → ContDiffAt ℝ 2 (W0 s) y := by
    intro s _ y hy
    have hB_c2 : ContDiffAt ℝ 2 (B s) y :=
      ((contDiff_const.mul (contDiff_logRadialCoord.sub contDiff_const)).add
        contDiff_const).exp.contDiffAt
    have hΦ_y : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin m) ↦ Φ (z k)) y :=
      (hΦ_c2 hy).comp y (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
    exact ((contDiffAt_const.mul contDiffAt_const).add (contDiffAt_const.mul hB_c2)).add
      (contDiffAt_const.mul hΦ_y)
  have hW_diff : ∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ →
      ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k → DifferentiableAt ℝ (fun r ↦ W0 r y) s := by
    intro s _ y _
    have h1 : DifferentiableAt ℝ (fun r ↦ M₁ * E_time r y) s :=
      ((((differentiableAt_id.sub_const t₁).const_mul β).exp)).const_mul M₁
    have h2 : DifferentiableAt ℝ (fun r ↦ C_out * B r y) s :=
      (((((differentiableAt_id.sub_const t₁).const_mul β).const_add
        (α * (logRadialCoord y - R₁))).exp)).const_mul C_out
    exact (h1.add h2).add (differentiableAt_const _)
  have hW_pde : ∀ ⦃s : ℝ⦄, s ∈ Ioc t₁ τ →
      ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k → 0 < parabolicOp a b c W0 s y := by
    intro s hs y hy
    have hs_T : s ∈ Ioc 0 T := ⟨ht₁_nn.trans_lt hs.1, hs.2.trans hτ_T⟩
    have hB_c2 : ContDiffAt ℝ 2 (B s) y :=
      ((contDiff_const.mul (contDiff_logRadialCoord.sub contDiff_const)).add
        contDiff_const).exp.contDiffAt
    have hΦ_y : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin m) ↦ Φ (z k)) y :=
      (hΦ_c2 hy).comp y (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt
    have hE_diff : DifferentiableAt ℝ (fun r ↦ E_time r y) s :=
      ((differentiableAt_id.sub_const t₁).const_mul β).exp
    have hB_diff : DifferentiableAt ℝ (fun r ↦ B r y) s :=
      ((((differentiableAt_id.sub_const t₁).const_mul β).const_add
        (α * (logRadialCoord y - R₁))).exp)
    have hW_eq : parabolicOp a b c W0 s y = M₁ * parabolicOp a b c E_time s y +
        C_out * parabolicOp a b c B s y + η * parabolicOp a b c (fun _ z ↦ Φ (z k)) s y := by
      let u1 : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := M₁ • E_time
      let u2 : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := C_out • B
      let u3 : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun _ z ↦ Φ (z k)
      have h1 := parabolicOp_add (a := a) (b := b) (c := c) (τ := s) (x := y)
        (u := u1) (v := u2) ((contDiffAt_const (c := M₁)).mul contDiffAt_const)
        ((contDiffAt_const (c := C_out)).mul hB_c2)
        (hE_diff.const_mul M₁) (hB_diff.const_mul C_out)
      have h2 := parabolicOp_add (a := a) (b := b) (c := c) (τ := s) (x := y)
        (u := u1 + u2) (v := η • u3)
        (((contDiffAt_const (c := M₁)).mul contDiffAt_const).add
          ((contDiffAt_const (c := C_out)).mul hB_c2))
        ((contDiffAt_const (c := η)).mul hΦ_y)
        ((hE_diff.const_mul M₁).add (hB_diff.const_mul C_out))
        (differentiableAt_const (η * Φ (y k)))
      change parabolicOp a b c ((u1 + u2) + η • u3) s y = _
      rw [h2, h1, parabolicOp_smul, parabolicOp_smul, parabolicOp_smul]
    have hE_pde : 0 < parabolicOp a b c E_time s y := by
      have hd : deriv (fun r ↦ E_time r y) s = β * E_time s y := by
        have hhd : HasDerivAt (fun r ↦ β * (r - t₁)) (β * 1) s :=
          ((hasDerivAt_id' s).sub_const t₁).const_mul β
        simpa [E_time, mul_comm] using hhd.exp.deriv
      rw [parabolicOp_def, hd, ellipticParabolicOp_const]
      have hE_pos : 0 < E_time s y := Real.exp_pos _
      have hc_le : c s y ≤ 0 := hc_nonpos hs_T hy
      nlinarith
    have hB_pde : 0 < parabolicOp a b c B s y :=
      parabolicOp_logRadialExp_pos hCa hCb hα_one hβ_ge
        (ha_pos hs_T hy) (ha_bnd hs_T hy) (hb_bnd hs_T hy) (hc_nonpos hs_T hy)
    have hΦ_ge : 0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) s y := hΦ_pde hs_T hy
    rw [hW_eq]
    have ht1 : 0 < M₁ * parabolicOp a b c E_time s y := mul_pos hM₁_pos hE_pde
    have ht2 : 0 ≤ C_out * parabolicOp a b c B s y := mul_nonneg hCout_nn hB_pde.le
    have ht3 : 0 ≤ η * parabolicOp a b c (fun _ z ↦ Φ (z k)) s y := mul_nonneg hη_pos.le hΦ_ge
    linarith
  rw [hW_eq0]
  exact ⟨hW_cont, hW_c2, hW_diff, hW_pde⟩

private lemma parabolic_halfspace_slab_K_bound {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : ℝ → ℝ}
    (hcoeff : 0 ≤ Ca ∧ 0 ≤ Cb ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1)) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1)) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → c τ x ≤ 0))
    (hΦ : (∀ ⦃y : ℝ⦄, 0 < y → 0 < Φ y) ∧ (∀ ⦃y : ℝ⦄, 0 < y → ContDiffAt ℝ 2 Φ y) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) τ x))
    (hreg : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ {x | 0 < x k}) ∧
      ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ {x | 0 < x k}) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        ContDiffAt ℝ 2 (u₁ τ) x) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        ContDiffAt ℝ 2 (u₂ τ) x) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        DifferentiableAt ℝ (fun s ↦ u₁ s x) τ) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        DifferentiableAt ℝ (fun s ↦ u₂ s x) τ) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
        parabolicOp a b c u₁ τ x = parabolicOp a b c u₂ τ x))
    {t₁ t₂ R₀ R₁ M₁ C_out α β E_out δ η : ℝ} (hδ_pos : 0 < δ) (hη_pos : 0 < η)
    (htime : 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 1 ≤ R₀ ∧ R₀ < R₁ ∧ 0 < M₁ ∧ 0 ≤ C_out ∧
      1 ≤ α ∧ (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 + 1 ≤ β)
    (hbnd : (∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄,
        δ ≤ y k → logRadialCoord y ≤ R₁ → |u₁ t₁ y - u₂ t₁ y| ≤ M₁ + η * Φ (y k)) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄,
        δ ≤ y k → logRadialCoord y = R₁ → |u₁ τ y - u₂ τ y| ≤ C_out) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄,
        y k = δ → logRadialCoord y ≤ R₁ → |u₁ τ y - u₂ τ y| ≤ η * Φ (y k)) ∧
      (∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ →
        C_out * Real.exp (α * (R₀ - R₁) + β * (τ - t₁)) ≤ E_out)) :
    ∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, δ ≤ x k →
      logRadialCoord x ≤ R₀ →
      |u₁ τ x - u₂ τ x| ≤ M₁ * Real.exp (β * (τ - t₁)) + E_out + η * Φ (x k) := by
  rcases hcoeff with ⟨hCa, hCb, ha_pos, ha_bnd, hb_bnd, hc_nonpos⟩
  rcases hΦ with ⟨hΦ_pos, hΦ_c2, hΦ_pde⟩
  rcases hreg with ⟨hu₁_cont, hu₂_cont, hu₁_c2, hu₂_c2, hu₁_diff, hu₂_diff, hu₁_pde⟩
  rcases htime with ⟨ht₁_nn, ht₁₂, ht₂_T, _, hR₀₁, hM₁_pos, hCout_nn, hα_one, hβ_ge⟩
  rcases hbnd with ⟨hinit_ball, hsphere, hbot, hexp_bnd⟩
  have hβ_pos : 0 < β := by
    have hnn : 0 ≤ (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 := by positivity
    linarith only [hnn, hβ_ge]
  intro τ hτ x hxδ hxR₀
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
  · have hE_nn : 0 ≤ E_out :=
      (mul_nonneg hCout_nn (Real.exp_pos _).le).trans (hexp_bnd ⟨le_rfl, ht₁₂⟩)
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    linarith only [hinit_ball hxδ (hxR₀.trans hR₀₁.le), hE_nn]
  let K : Set (EuclideanSpace ℝ (Fin m)) := {y | δ ≤ y k ∧ logRadialCoord y ≤ R₁}
  obtain ⟨hK_closed, hK_compact, hK_fr⟩ := slab_compact_frontier k (δ := δ) (R₁ := R₁)
  have hx_mem_K : x ∈ K := ⟨hxδ, hxR₀.trans hR₀₁.le⟩
  have hK_pos : ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y ∈ K → 0 < y k :=
    fun _ hy ↦ hδ_pos.trans_le hy.1
  obtain ⟨hW_cont0, hW_c20, hW_diff0, hW_pde0⟩ :=
    parabolicOp_halfspace_barrier_pos k hCa hCb ha_pos ha_bnd hb_bnd hc_nonpos hΦ_c2 hΦ_pde
      (t₁ := t₁) (τ := τ) (R₁ := R₁) (M₁ := M₁) (C_out := C_out) (α := α) (β := β) (η := η)
      ht₁_nn (hτ.2.trans ht₂_T) hM₁_pos hCout_nn hη_pos hα_one hβ_ge
  let W := halfspaceBarrier k Φ t₁ R₁ M₁ C_out α β η
  have hinit_W : ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y ∈ K → |u₁ t₁ y - u₂ t₁ y| ≤ W t₁ y := by
    intro y hy
    have hB_nn : 0 ≤ C_out * Real.exp (α * (logRadialCoord y - R₁) + β * (t₁ - t₁)) :=
      mul_nonneg hCout_nn (Real.exp_pos _).le
    dsimp only [W]; rw [halfspaceBarrier_apply]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hB_nn ⊢
    linarith only [hinit_ball hy.1 hy.2, hB_nn]
  have hlat_W : ∀ ⦃s : ℝ⦄, s ∈ Icc t₁ τ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y ∈ frontier K →
      |u₁ s y - u₂ s y| ≤ W s y := by
    intro s hs y hy
    have hyK : y ∈ K := frontier_subset_iff_isClosed.mpr hK_closed hy
    have hE_nn : 0 ≤ M₁ * Real.exp (β * (s - t₁)) := mul_nonneg hM₁_pos.le (Real.exp_pos _).le
    have hB_nn : 0 ≤ C_out * Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁)) :=
      mul_nonneg hCout_nn (Real.exp_pos _).le
    have hΦ_nn : 0 ≤ η * Φ (y k) := mul_nonneg hη_pos.le (hΦ_pos (hK_pos hyK)).le
    dsimp only [W]; rw [halfspaceBarrier_apply]
    rcases hK_fr hy with hyδ | hyR₁
    · linarith only [hbot ⟨hs.1, hs.2.trans hτ.2⟩ hyδ hyK.2, hE_nn, hB_nn]
    · have hsp := hsphere ⟨hs.1, hs.2.trans hτ.2⟩ hyK.1 hyR₁
      have hB_ge : 1 ≤ Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁)) := by
        rw [hyR₁, sub_self, mul_zero, zero_add]
        exact Real.one_le_exp (mul_nonneg hβ_pos.le (sub_nonneg.2 hs.1))
      have hCB : C_out ≤ C_out * Real.exp (α * (logRadialCoord y - R₁) + β * (s - t₁)) := by
        simpa using mul_le_mul_of_nonneg_left hB_ge hCout_nn
      linarith only [hsp, hCB, hE_nn, hΦ_nn]
  have hside : ∀ (v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ),
      ContinuousOn (Function.uncurry v₁) (Icc 0 T ×ˢ {y | 0 < y k}) →
      ContinuousOn (Function.uncurry v₂) (Icc 0 T ×ˢ {y | 0 < y k}) →
      (∀ ⦃s : ℝ⦄, s ∈ Ioc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        ContDiffAt ℝ 2 (v₁ s) y) →
      (∀ ⦃s : ℝ⦄, s ∈ Ioc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        ContDiffAt ℝ 2 (v₂ s) y) →
      (∀ ⦃s : ℝ⦄, s ∈ Ioc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        DifferentiableAt ℝ (fun r ↦ v₁ r y) s) →
      (∀ ⦃s : ℝ⦄, s ∈ Ioc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        DifferentiableAt ℝ (fun r ↦ v₂ r y) s) →
      (∀ ⦃s : ℝ⦄, s ∈ Ioc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, 0 < y k →
        parabolicOp a b c v₁ s y = parabolicOp a b c v₂ s y) →
      (∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y ∈ K → |v₁ t₁ y - v₂ t₁ y| ≤ W t₁ y) →
      (∀ ⦃s : ℝ⦄, s ∈ Icc t₁ τ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y ∈ frontier K →
        |v₁ s y - v₂ s y| ≤ W s y) →
      v₁ τ x - v₂ τ x ≤ W τ x := fun v₁ v₂ hc₁ hc₂ h2₁ h2₂ hd₁ hd₂ hpde hi hl ↦ by
    have hs : ∀ {s : ℝ}, s ∈ Ioc t₁ τ → s ∈ Ioc 0 T := fun h ↦
      ⟨ht₁_nn.trans_lt h.1, h.2.trans (hτ.2.trans ht₂_T)⟩
    have hsub : Icc t₁ τ ×ˢ K ⊆ Icc 0 T ×ˢ {y : EuclideanSpace ℝ (Fin m) | 0 < y k} :=
      fun _ p ↦ ⟨⟨ht₁_nn.trans p.1.1, p.1.2.trans (hτ.2.trans ht₂_T)⟩, hK_pos p.2⟩
    have h := parabolic_max_principle_compact (a := a) (b := b) (c := c) (w := (v₁ - v₂) - W)
      hK_compact hτ_gt le_rfl
      (fun _ s _ y ↦ ha_pos (hs s) (hK_pos (interior_subset y)))
      (fun _ s _ y ↦ hc_nonpos (hs s) (hK_pos (interior_subset y)))
      ((((hc₁.sub hc₂).mono hsub).sub (hW_cont0.mono fun _ p ↦ ⟨p.1, hK_pos p.2⟩)).congr
        fun _ _ ↦ rfl)
      (fun _ s _ y ↦ ((h2₁ (hs s) (hK_pos (interior_subset y))).sub
        (h2₂ (hs s) (hK_pos (interior_subset y)))).sub (hW_c20 s (hK_pos (interior_subset y))))
      (fun _ s _ y ↦ ((hd₁ (hs s) (hK_pos (interior_subset y))).sub
        (hd₂ (hs s) (hK_pos (interior_subset y)))).sub
        (hW_diff0 s (hK_pos (interior_subset y))))
      (fun r s y hy ↦ by
        have hyk : 0 < y k := hK_pos (interior_subset hy)
        have hp0 : parabolicOp a b c (v₁ - v₂) r y = 0 := by
          rw [parabolicOp_sub (h2₁ (hs s) hyk) (h2₂ (hs s) hyk)
            (hd₁ (hs s) hyk) (hd₂ (hs s) hyk), hpde (hs s) hyk, sub_self]
        rw [parabolicOp_sub ((h2₁ (hs s) hyk).sub (h2₂ (hs s) hyk)) (hW_c20 s hyk)
          ((hd₁ (hs s) hyk).sub (hd₂ (hs s) hyk)) (hW_diff0 s hyk), hp0, zero_sub]
        exact neg_lt_zero.2 (hW_pde0 s hyk))
      (fun _ y ↦ sub_nonpos.2 ((le_abs_self _).trans (hi y)))
      (fun _ s _ y ↦ sub_nonpos.2 ((le_abs_self _).trans (hl s y))) ⟨hτ_gt.le, le_rfl⟩ hx_mem_K
    simpa only [Pi.sub_apply, sub_nonpos] using h
  have hpos_bound := hside u₁ u₂ hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff hu₂_diff hu₁_pde
    hinit_W hlat_W
  have hneg_bound := hside u₂ u₁ hu₂_cont hu₁_cont hu₂_c2 hu₁_c2 hu₂_diff hu₁_diff
    (fun _ h _ y ↦ (hu₁_pde h y).symm) (fun _ y ↦ by simpa [abs_sub_comm] using hinit_W y)
    (fun _ s _ y ↦ by simpa [abs_sub_comm] using hlat_W s y)
  have habs_W : |u₁ τ x - u₂ τ x| ≤ W τ x := abs_le.2 ⟨by linarith only [hneg_bound], hpos_bound⟩
  have hBx_le : C_out * Real.exp (α * (logRadialCoord x - R₁) + β * (τ - t₁)) ≤ E_out :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxR₀ R₁) (zero_le_one.trans hα_one)) le_rfl))
      hCout_nn).trans (hexp_bnd hτ)
  dsimp only [W] at habs_W; rw [halfspaceBarrier_apply] at habs_W
  linarith only [habs_W, hBx_le]

private lemma tacklind_dyadic_step_setup {h : ℝ → ℝ} (hh : IsTacklindFunction h)
    {r₀ A T : ℝ} (hr₀ : 1 ≤ r₀) (hA : 0 < A) :
    let h₅ : ℝ → ℝ := fun s ↦ 5 * h s
    let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
    let α : ℕ → ℝ := fun j ↦ max (2 * h₅ (r j)) 1
    let β : ℕ → ℝ := fun j ↦ A * (α j) ^ 2 + 1
    let Δt : ℕ → ℝ := fun j ↦ (h (r j) * (r j - r (j - 1))) / (4 * β (j + 1))
    ∃ N : ℕ, 1 ≤ N ∧ T < ∑ j ∈ Finset.Icc 1 N, Δt j := by
  let h₅ : ℝ → ℝ := fun s ↦ 5 * h s
  have hh₅ : IsTacklindFunction h₅ := by
    refine IsTacklindFunction.of_le (h₂ := fun s ↦ 5 * h (5 * s))
      (fun s hs ↦ by have := hh.pos hs; positivity)
      (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hh.monotoneOn hx hy hxy) (by norm_num))
      (fun s hs ↦ mul_le_mul_of_nonneg_left
        (hh.monotoneOn hs (show 1 ≤ 5 * s by linarith) (by linarith)) (by norm_num))
      (hh.comp_mul_const (by norm_num))
  let C_grid : ℝ := 2 + (h₅ r₀)⁻¹
  have hCgrid_pos : 0 < C_grid := by have := hh₅.pos hr₀; positivity
  obtain ⟨N, hN_one, hsum_gt⟩ :=
    exists_tacklind_grid_sum_gt hh₅ hr₀ hA (T₀ := 20 * C_grid * T)
  let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
  let α : ℕ → ℝ := fun j ↦ max (2 * h₅ (r j)) 1
  let β : ℕ → ℝ := fun j ↦ A * (α j) ^ 2 + 1
  let Δt : ℕ → ℝ := fun j ↦ (h (r j) * (r j - r (j - 1))) / (4 * β (j + 1))
  have hr_one : ∀ j, 1 ≤ r j := fun j ↦ hr₀.trans (by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ j)
      (zero_le_one.trans hr₀))
  have hr_pos : ∀ j, 0 < r j := fun j ↦ zero_lt_one.trans_le (hr_one j)
  have hr_succ : ∀ j, r (j + 1) = 2 * r j := fun j ↦ by dsimp [r]; rw [pow_succ]; ring
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ by dsimp [β]; positivity
  have hα_le_h₅ : ∀ j, α j ≤ C_grid * h₅ (r j) := fun j ↦ by
    refine max_le ?_ ?_
    · have : (2 : ℝ) ≤ C_grid := by dsimp [C_grid]; linarith [inv_pos.2 (hh₅.pos hr₀)]
      exact mul_le_mul_of_nonneg_right this (hh₅.pos (hr_one j)).le
    · have h0 : 1 = (h₅ r₀)⁻¹ * h₅ (r 0) := by
        simp [r, inv_mul_cancel₀ (hh₅.pos hr₀).ne']
      have h1 : 1 ≤ (h₅ r₀)⁻¹ * h₅ (r j) :=
        h0 ▸ mul_le_mul_of_nonneg_left (hh₅.monotoneOn (hr_one 0) (hr_one j)
          (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num))
            (zero_le_one.trans hr₀))) (inv_nonneg.2 (hh₅.pos hr₀).le)
      have h2 : (h₅ r₀)⁻¹ * h₅ (r j) ≤ C_grid * h₅ (r j) := by
        dsimp [C_grid]; nlinarith [hh₅.pos (hr_one j)]
      exact h1.trans h2
  have hterm_le : ∀ j ∈ Finset.Icc 1 N,
      (max (2 * h₅ ((2 : ℝ) ^ j * r₀)) 1 * ((2 : ℝ) ^ j * r₀ - (2 : ℝ) ^ (j - 1) * r₀)) /
        (A * (max (2 * h₅ ((2 : ℝ) ^ (j + 1) * r₀)) 1) ^ 2 + 1) ≤
      (20 * C_grid) * Δt j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hj).1)
    have hdiff : 0 ≤ r (m + 1) - r m := by rw [hr_succ]; linarith [hr_pos m]
    have h1 : α (m + 1) ≤ (5 * C_grid) * h (r (m + 1)) := by
      have := hα_le_h₅ (m + 1); dsimp [h₅] at this; linarith
    have hnum : α (m + 1) * (r (m + 1) - r m) ≤
        (5 * C_grid) * (h (r (m + 1)) * (r (m + 1) - r m)) :=
      (mul_le_mul_of_nonneg_right h1 hdiff).trans_eq (by ring)
    change α (m + 1) * (r (m + 1) - r m) / β (m + 2) ≤ (20 * C_grid) * Δt (m + 1)
    dsimp [Δt]
    rw [div_le_iff₀ (hβ_pos (m + 2))]
    have hb' : β (m + 2) ≠ 0 := (hβ_pos (m + 2)).ne'
    calc α (m + 1) * (r (m + 1) - r m)
        ≤ (5 * C_grid) * (h (r (m + 1)) * (r (m + 1) - r m)) := hnum
      _ = (20 * C_grid * (h (r (m + 1)) * (r (m + 1) - r m) / (4 * β (m + 2)))) * β (m + 2) := by
        field_simp; ring
  have hsum_le : ∑ j ∈ Finset.Icc 1 N,
      (max (2 * h₅ ((2 : ℝ) ^ j * r₀)) 1 * ((2 : ℝ) ^ j * r₀ - (2 : ℝ) ^ (j - 1) * r₀)) /
        (A * (max (2 * h₅ ((2 : ℝ) ^ (j + 1) * r₀)) 1) ^ 2 + 1) ≤
      (20 * C_grid) * ∑ j ∈ Finset.Icc 1 N, Δt j := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
  exact ⟨N, hN_one, (mul_lt_mul_iff_of_pos_left (by positivity)).1 (hsum_gt.trans_le hsum_le)⟩

private lemma tacklind_Mstep_exact_formula (E : ℕ → ℝ) (β Δt : ℕ → ℝ) (N : ℕ) :
    ∀ s ≤ N,
      Nat.rec (E (N + 1)) (fun s prev ↦
          let j := N - s
          prev * Real.exp (β (j + 1) * Δt j) + E j) s =
        ∑ i ∈ Finset.range (s + 1),
          E (N + 1 - i) *
            Real.exp (∑ p ∈ Finset.Icc (N + 1 - s) (N - i), β (p + 1) * Δt p) := by
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hsN
    have _hs_lt : s < N := Nat.lt_of_succ_le hsN
    change Nat.rec (E (N + 1)) (fun k prev ↦
        prev * Real.exp (β (N - k + 1) * Δt (N - k)) + E (N - k)) s *
        Real.exp (β (N - s + 1) * Δt (N - s)) + E (N - s) = _
    rw [ih (Nat.le_of_succ_le hsN), Finset.sum_mul]
    have hleft : (∑ x ∈ Finset.range (s + 1),
          E (N + 1 - x) * Real.exp (∑ p ∈ Finset.Icc (N + 1 - s) (N - x), β (p + 1) * Δt p) *
            Real.exp (β (N - s + 1) * Δt (N - s))) =
        ∑ i ∈ Finset.range (s + 1),
          E (N + 1 - i) *
            Real.exp (∑ p ∈ Finset.Icc (N + 1 - (s + 1)) (N - i), β (p + 1) * Δt p) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [mul_assoc, ← Real.exp_add]
      have h_icc : Finset.Icc (N + 1 - (s + 1)) (N - i) =
          insert (N - s) (Finset.Icc (N + 1 - s) (N - i)) := by
        ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h_icc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      congr 2; ring
    have hright : E (N - s) =
        E (N + 1 - (s + 1)) *
          Real.exp (∑ p ∈ Finset.Icc (N + 1 - (s + 1)) (N - (s + 1)), β (p + 1) * Δt p) := by
      have hemp : Finset.Icc (N + 1 - (s + 1)) (N - (s + 1)) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      have hidx : N + 1 - (s + 1) = N - s := by omega
      rw [hemp, hidx, Finset.sum_empty, Real.exp_zero, mul_one]
    rw [hleft, Finset.sum_range_succ (n := s + 1), hright]

private lemma tacklind_geom_tail_le {C ε r₀ h₀ : ℝ} {N : ℕ} {E : ℕ → ℝ} {β Δt : ℕ → ℝ}
    (hC : 0 < C) (hε : 0 < ε)
    (htail_base : 2 * C / ε + 1 ≤ Real.exp ((1 / 4) * r₀ * h₀))
    (hterm_bnd : ∀ i ∈ Finset.range (N + 1),
      E (N + 1 - i) * Real.exp (∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p) ≤
        C * (Real.exp (-(1 / 4) * r₀ * h₀)) ^ (N + 1 - i)) :
    ∑ i ∈ Finset.range (N + 1),
        E (N + 1 - i) * Real.exp (∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p) ≤ ε := by
  let q : ℝ := Real.exp (-(1 / 4) * r₀ * h₀)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le : q ≤ (2 * C / ε + 1)⁻¹ := by
    dsimp [q]; rw [neg_mul, neg_mul, Real.exp_neg]
    exact inv_anti₀ (by positivity) htail_base
  have hq_lt_one : q < 1 := hq_le.trans_lt
    (inv_lt_one_iff₀.2 (Or.inr (by linarith [div_pos (mul_pos two_pos hC) hε])))
  have hsum1 : ∑ i ∈ Finset.range (N + 1),
      E (N + 1 - i) * Real.exp (∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p) ≤
      ∑ i ∈ Finset.range (N + 1), C * q ^ (N + 1 - i) :=
    Finset.sum_le_sum hterm_bnd
  have hsum_shift : ∑ i ∈ Finset.range (N + 1), C * q ^ (N + 1 - i) =
      C * q * ∑ j ∈ Finset.range (N + 1), q ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ N - i)
      (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_range] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨N - j, Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
        by rw [Finset.mem_range] at hj; omega⟩)
      fun i hi ↦ by
        rw [Finset.mem_range] at hi
        rw [show N + 1 - i = (N - i) + 1 by omega, pow_succ']; ring
  have hgeom : ∑ j ∈ Finset.range (N + 1), q ^ j ≤ (1 - q)⁻¹ := by
    have h1 : (∑ j ∈ Finset.range (N + 1), q ^ j) * (1 - q) = 1 - q ^ (N + 1) := by
      linarith [geom_sum_mul q (N + 1)]
    rw [inv_eq_one_div, le_div_iff₀ (sub_pos.2 hq_lt_one)]
    linarith [sub_le_self 1 (pow_nonneg hq_pos.le (N + 1))]
  have hfinal : C * q * (1 - q)⁻¹ ≤ ε := by
    have hq_sub : 2 * C / ε ≤ q⁻¹ - 1 := by
      linarith [(le_inv_comm₀ (by positivity) hq_pos).2 hq_le]
    have hq_ratio : q / (1 - q) = (q⁻¹ - 1)⁻¹ := by
      have hq' : q ≠ 0 := hq_pos.ne'
      have h1q : 1 - q ≠ 0 := (sub_pos.2 hq_lt_one).ne'; field_simp
    calc C * q * (1 - q)⁻¹ = C * (q / (1 - q)) := by ring
      _ = C * (q⁻¹ - 1)⁻¹ := by rw [hq_ratio]
      _ ≤ C * (2 * C / ε)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hq_sub) hC.le
      _ = ε / 2 := by have hC' : C ≠ 0 := hC.ne'; have hε' : ε ≠ 0 := hε.ne'; field_simp
      _ ≤ ε := half_le_self hε.le
  exact hsum1.trans ((hsum_shift.trans_le
    (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC.le hq_pos.le))).trans hfinal)

private lemma tacklind_halfspace_dyadic_core {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ} {Φ h : ℝ → ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hh : IsTacklindFunction h)
    (P : EuclideanSpace ℝ (Fin m) → Prop)
    (hP_pos : ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, P y → 0 < y k)
    {τ₀ : ℝ} {x₀ : EuclideanSpace ℝ (Fin m)} (hτ₀ : τ₀ ∈ Ioc 0 T) (hPx₀ : P x₀)
    (hinit : ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → u₁ 0 x = u₂ 0 x)
    {C : ℝ} (hC_pos : 0 < C)
    (hC_gr : ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, P y →
      |u₁ τ y - u₂ τ y| ≤ C * Real.exp (logRadialCoord y * h (logRadialCoord y)))
    {ε₀ ε_tail : ℝ} (hε₀_nn : 0 ≤ ε₀) (hε_tail_pos : 0 < ε_tail)
    (hΦ_pos : ∀ ⦃y : ℝ⦄, 0 < y → 0 < Φ y)
    (hstep : ∀ ⦃t₁ t₂ R₀ R₁ M₁ C_out α β E_out : ℝ⦄,
      0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ T ∧ 1 ≤ R₀ ∧ R₀ < R₁ ∧ 0 < M₁ ∧ 0 ≤ C_out ∧
        1 ≤ α ∧ (m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1) * α ^ 2 + 1 ≤ β →
      (∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, P y → logRadialCoord y ≤ R₁ →
        |u₁ t₁ y - u₂ t₁ y| ≤ M₁ + ε₀ * Φ (y k)) →
      (∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, P y →
        logRadialCoord y = R₁ → |u₁ τ y - u₂ τ y| ≤ C_out) →
      (∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ →
        C_out * Real.exp (α * (R₀ - R₁) + β * (τ - t₁)) ≤ E_out) →
      ∀ ⦃τ : ℝ⦄, τ ∈ Icc t₁ t₂ → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, P x →
        logRadialCoord x ≤ R₀ →
        |u₁ τ x - u₂ τ x| ≤ M₁ * Real.exp (β * (τ - t₁)) + E_out + ε₀ * Φ (x k)) :
    |u₁ τ₀ x₀ - u₂ τ₀ x₀| ≤ ε_tail + ε₀ * Φ (x₀ k) := by
  have _hT_pos : 0 < T := hτ₀.1.trans_le hτ₀.2
  let h₅ : ℝ → ℝ := fun s ↦ 5 * h s
  let A : ℝ := m * Ca + m ^ 2 * Ca + 2 * m * Cb + 1
  have hA_pos : 0 < A := by positivity
  have hh1_pos : 0 < h 1 := hh.pos le_rfl
  let M_tail : ℝ := Real.log (2 * C / ε_tail + 2) / (h 1 / 4)
  let r₀ : ℝ := max (max 1 (logRadialCoord x₀ + 1)) M_tail
  have hr₀_one : 1 ≤ r₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hx₀_r₀ : logRadialCoord x₀ < r₀ := by
    have : logRadialCoord x₀ + 1 ≤ r₀ := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  have htail_base : 2 * C / ε_tail + 1 ≤ Real.exp ((1 / 4) * r₀ * h r₀) := by
    have hprod : Real.log (2 * C / ε_tail + 2) ≤ (1 / 4) * r₀ * h r₀ := by
      calc Real.log (2 * C / ε_tail + 2) = M_tail * (h 1 / 4) := by dsimp [M_tail]; field_simp
        _ ≤ r₀ * (h r₀ / 4) := mul_le_mul (le_max_right _ _)
            (div_le_div_of_nonneg_right (hh.monotoneOn le_rfl hr₀_one hr₀_one) (by norm_num))
            (by positivity) (zero_le_one.trans hr₀_one)
        _ = (1 / 4) * r₀ * h r₀ := by ring
    calc 2 * C / ε_tail + 1 ≤ 2 * C / ε_tail + 2 := by linarith
      _ = Real.exp (Real.log (2 * C / ε_tail + 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((1 / 4) * r₀ * h r₀) := Real.exp_le_exp.2 hprod
  let r : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ j * r₀
  let α : ℕ → ℝ := fun j ↦ max (2 * h₅ (r j)) 1
  let β : ℕ → ℝ := fun j ↦ A * (α j) ^ 2 + 1
  let Δt : ℕ → ℝ := fun j ↦ (h (r j) * (r j - r (j - 1))) / (4 * β (j + 1))
  obtain ⟨N, _hN_one, hΔt_sum_gt⟩ := tacklind_dyadic_step_setup hh hr₀_one hA_pos (T := T)
  have hr_one : ∀ j, 1 ≤ r j := fun j ↦ hr₀_one.trans (by
    simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ j)
      (zero_le_one.trans hr₀_one))
  have hr_pos : ∀ j, 0 < r j := fun j ↦ zero_lt_one.trans_le (hr_one j)
  have hr_succ : ∀ j, r (j + 1) = 2 * r j := fun j ↦ by simp [r, pow_succ, mul_assoc, mul_comm]
  have hh_mono : ∀ {i j : ℕ}, i ≤ j → h (r i) ≤ h (r j) := fun {i j} hij ↦
    hh.monotoneOn (hr_one i) (hr_one j)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hij) (zero_le_one.trans hr₀_one))
  have hα_ge_one : ∀ j, 1 ≤ α j := fun j ↦ le_max_right _ _
  have hα_ge_ten : ∀ j, 10 * h (r j) ≤ α j := fun j ↦ by
    have : 2 * h₅ (r j) ≤ α j := le_max_left _ _; dsimp [h₅] at this; linarith
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ by dsimp [β]; positivity
  have hΔt_pos : ∀ j ≥ 1, 0 < Δt j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
    have hdiff : 0 < r (m + 1) - r m := by rw [hr_succ]; linarith [hr_pos m]
    dsimp [Δt]; exact div_pos (mul_pos (hh.pos (hr_one _)) hdiff) (mul_pos (by norm_num) (hβ_pos _))
  have hΔt_nn : ∀ j, 0 ≤ Δt j := fun j ↦
    (Nat.eq_zero_or_pos j).elim (fun h0 ↦ by subst h0; simp [Δt]) fun hj ↦ (hΔt_pos j hj).le
  let E : ℕ → ℝ := fun j ↦ C * Real.exp (-r j * h (r j))
  let Mstep : ℕ → ℝ := Nat.rec (E (N + 1)) fun s prev ↦
    let j := N - s
    prev * Real.exp (β (j + 1) * Δt j) + E j
  have hMstep_pos : ∀ s, 0 < Mstep s := fun s ↦ by induction s <;> dsimp [Mstep, E] <;> positivity
  let tgrid : ℕ → ℝ := fun s ↦ min τ₀ (∑ i ∈ Finset.range s, Δt (N - i))
  have htgrid_zero : tgrid 0 = 0 := by simp [tgrid, hτ₀.1.le]
  have htgrid_mono : ∀ {a b}, a ≤ b → tgrid a ≤ tgrid b := fun hab ↦
    min_le_min_left τ₀ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      fun i _ _ ↦ hΔt_nn _)
  have htgrid_N : tgrid N = τ₀ := by
    have hrev : ∑ i ∈ Finset.range N, Δt (N - i) = ∑ j ∈ Finset.Icc 1 N, Δt j := by
      rw [Finset.range_eq_Ico]
      exact Finset.sum_bij (fun i _ ↦ N - i)
        (fun i hi ↦ Finset.mem_Icc.2 ⟨by rw [Finset.mem_Ico] at hi; omega,
          by rw [Finset.mem_Ico] at hi; omega⟩)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨N - j, Finset.mem_Ico.mpr
          ⟨by rw [Finset.mem_Icc] at hj; omega, by rw [Finset.mem_Icc] at hj; omega⟩,
          by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
    dsimp only [tgrid]; rw [hrev]; exact min_eq_left (hτ₀.2.trans hΔt_sum_gt.le)
  have hstep_inv : ∀ s ≤ N, ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, P y →
      logRadialCoord y ≤ r (N + 1 - s) →
      |u₁ (tgrid s) y - u₂ (tgrid s) y| ≤ Mstep s + ε₀ * Φ (y k) := by
    intro s
    induction s with
    | zero =>
      intro _ y hy _
      rw [htgrid_zero, hinit (hP_pos hy), sub_self, abs_zero]
      exact add_nonneg (hMstep_pos 0).le (mul_nonneg hε₀_nn (hΦ_pos (hP_pos hy)).le)
    | succ s ih =>
      intro hsN y hy hy_ball
      have _hs_lt : s < N := Nat.lt_of_succ_le hsN
      let j : ℕ := N - s
      have hj1 : 1 ≤ j := by omega
      have h_idx0 : N + 1 - s = j + 1 := by omega
      have h_idx1 : N + 1 - (s + 1) = j := by omega
      rw [h_idx1] at hy_ball
      have ht_diff : tgrid (s + 1) - tgrid s ≤ Δt j := by
        have hsum_succ : ∑ i ∈ Finset.range (s + 1), Δt (N - i) =
            (∑ i ∈ Finset.range s, Δt (N - i)) + Δt j := Finset.sum_range_succ _ s
        dsimp [tgrid]; rw [hsum_succ]
        by_cases h1 : τ₀ ≤ ∑ i ∈ Finset.range s, Δt (N - i)
        · rw [min_eq_left (h1.trans (le_add_of_nonneg_right (hΔt_nn j))), min_eq_left h1, sub_self]
          exact hΔt_nn j
        · push Not at h1; rw [min_eq_right h1.le]
          linarith [min_le_right τ₀ ((∑ i ∈ Finset.range s, Δt (N - i)) + Δt j)]
      have ht_nn : ∀ r_idx, 0 ≤ tgrid r_idx := fun r_idx ↦
        le_min hτ₀.1.le (Finset.sum_nonneg fun i _ ↦ hΔt_nn _)
      have hbound := hstep (t₁ := tgrid s) (t₂ := tgrid (s + 1)) (R₀ := r j) (R₁ := r (j + 1))
        (M₁ := Mstep s) (C_out := C * Real.exp (r (j + 1) * h (r (j + 1))))
        (α := α (j + 1)) (β := β (j + 1)) (E_out := E j)
        ⟨ht_nn s, htgrid_mono (Nat.le_succ s), (min_le_left _ _).trans hτ₀.2,
          hr_one j, by rw [hr_succ]; linarith [hr_pos j], hMstep_pos s, by positivity,
          hα_ge_one (j + 1), le_rfl⟩
        (fun z hz hzR₁ ↦ ih (Nat.le_of_succ_le hsN) hz (h_idx0 ▸ hzR₁))
        (fun τ hτ z hz hzR₁ ↦ by
          have hτT : τ ∈ Icc 0 T :=
            ⟨(ht_nn s).trans hτ.1, hτ.2.trans ((min_le_left _ _).trans hτ₀.2)⟩
          simpa only [hzR₁] using hC_gr hτT hz)
        (fun τ hτ ↦ by
          have hβΔt : β (j + 1) * (τ - tgrid s) ≤ (1 / 4) * h (r (j + 1)) * r j := by
            have hstep' : r j = 2 * r (j - 1) :=
              (congrArg r (Nat.sub_add_cancel hj1).symm).trans (hr_succ (j - 1))
            have hprod : h (r j) * (r j - r (j - 1)) ≤ h (r (j + 1)) * r j :=
              mul_le_mul (hh_mono (Nat.le_succ j)) (by linarith [(hr_pos (j - 1)).le])
                (by linarith [hr_pos (j - 1)]) (hh.pos (hr_one (j + 1))).le
            have h2 : β (j + 1) * Δt j ≤ (1 / 4) * h (r (j + 1)) * r j := by
              dsimp [Δt]; rw [mul_div_assoc', div_le_iff₀ (mul_pos (by norm_num) (hβ_pos (j + 1)))]
              linarith [mul_le_mul_of_nonneg_left hprod (hβ_pos (j + 1)).le]
            exact (mul_le_mul_of_nonneg_left ((sub_le_sub_right hτ.2 _).trans ht_diff)
              (hβ_pos (j + 1)).le).trans h2
          have hexp_le : r (j + 1) * h (r (j + 1)) +
              (α (j + 1) * (r j - r (j + 1)) + β (j + 1) * (τ - tgrid s)) ≤ -r j * h (r j) := by
            have hr_eq : r j - r (j + 1) = -r j := by rw [hr_succ]; ring
            have hαr : 10 * (h (r (j + 1)) * r j) ≤ α (j + 1) * r j := by
              linarith [mul_le_mul_of_nonneg_right (hα_ge_ten (j + 1)) (hr_pos j).le]
            have hhr : r j * h (r j) ≤ h (r (j + 1)) * r j := by
              linarith [mul_le_mul_of_nonneg_right (hh_mono (Nat.le_succ j)) (hr_pos j).le]
            have heq : r (j + 1) * h (r (j + 1)) +
                (α (j + 1) * (r j - r (j + 1)) + β (j + 1) * (τ - tgrid s)) =
                2 * (h (r (j + 1)) * r j) - α (j + 1) * r j + β (j + 1) * (τ - tgrid s) := by
              rw [hr_eq, hr_succ]; ring
            linarith [heq, hαr, hβΔt, hhr, mul_nonneg (hh.pos (hr_one (j + 1))).le (hr_pos j).le]
          dsimp [E]; rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) hC_pos.le)
        ⟨htgrid_mono (Nat.le_succ s), le_rfl⟩ hy hy_ball
      have hstep_le : Mstep s * Real.exp (β (j + 1) * (tgrid (s + 1) - tgrid s)) + E j ≤
          Mstep (s + 1) := by
        dsimp [Mstep, j]
        have hexp : Real.exp (β (N - s + 1) * (tgrid (s + 1) - tgrid s)) ≤
            Real.exp (β (N - s + 1) * Δt (N - s)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht_diff (hβ_pos _).le)
        linarith [mul_le_mul_of_nonneg_left hexp (hMstep_pos s).le]
      linarith only [hbound, hstep_le]
  have hM_at_x₀ : |u₁ τ₀ x₀ - u₂ τ₀ x₀| ≤ Mstep N + ε₀ * Φ (x₀ k) := by
    have hx_r₁ : logRadialCoord x₀ ≤ r 1 :=
      hx₀_r₀.le.trans (by dsimp [r]; nlinarith [zero_le_one.trans hr₀_one])
    simpa [htgrid_N] using hstep_inv N le_rfl hPx₀ ((show N + 1 - N = 1 by omega).symm ▸ hx_r₁)
  have hsum_βΔt : ∀ (a_idx b_idx : ℕ), 1 ≤ a_idx → a_idx ≤ b_idx →
      ∑ i ∈ Finset.Icc a_idx b_idx, β (i + 1) * Δt i ≤ (1 / 4) * h (r b_idx) * r b_idx := by
    intro a_idx b_idx ha1 hab
    have hterm : ∀ i ∈ Finset.Icc a_idx b_idx,
        β (i + 1) * Δt i ≤ (1 / 4) * h (r b_idx) * (r i - r (i - 1)) := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp (ha1.trans hi.1))
      have hdiff : 0 ≤ r (m + 1) - r m := by rw [hr_succ]; linarith [hr_pos m]
      have hprod := mul_le_mul_of_nonneg_right (hh_mono hi.2) hdiff
      dsimp [Δt]; rw [mul_div_assoc', div_le_iff₀ (mul_pos (by norm_num) (hβ_pos (m + 2)))]
      have heq2 : 1 / 4 * h (r b_idx) * (r (m + 1) - r (m + 1 - 1)) * (4 * β (m + 2)) =
          β (m + 2) * (h (r b_idx) * (r (m + 1) - r m)) := by rw [Nat.add_sub_cancel]; ring
      exact heq2 ▸ mul_le_mul_of_nonneg_left hprod (hβ_pos (m + 2)).le
    have htelescope : ∑ i ∈ Finset.Icc a_idx b_idx, (r i - r (i - 1)) ≤ r b_idx := by
      have h1 : ∀ k : ℕ, a_idx ≤ k →
          ∑ i ∈ Finset.Icc a_idx k, (r i - r (i - 1)) = r k - r (a_idx - 1) := by
        intro k
        induction k with
        | zero => intro h0; omega
        | succ k ih =>
          intro hk; rcases eq_or_lt_of_le hk with rfl | hlt
          · simp
          · rw [Finset.sum_Icc_succ_top hlt.le, ih (Nat.le_of_lt_succ hlt), Nat.add_sub_cancel]
            ring
      exact (h1 b_idx hab).le.trans (sub_le_self _ (hr_pos (a_idx - 1)).le)
    exact (Finset.sum_le_sum hterm).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left htelescope (by have := hh.pos (hr_one b_idx); positivity)))
  have hMstep_exact := tacklind_Mstep_exact_formula E β Δt N N le_rfl
  rw [show N + 1 - N = 1 by omega] at hMstep_exact
  have hterm_geom : ∀ i ∈ Finset.range (N + 1),
      E (N + 1 - i) * Real.exp (∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p) ≤
        C * (Real.exp (-(1 / 4) * r₀ * h r₀)) ^ (N + 1 - i) := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    let k_idx : ℕ := N + 1 - i
    have _hk_pos : 1 ≤ k_idx := by omega
    have hsum_le :
        ∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p ≤ (1 / 4) * h (r k_idx) * r k_idx := by
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hiN | hilt
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        have := hh.pos (hr_one k_idx); positivity
      · have hab : N - i ≤ k_idx := by omega
        exact (hsum_βΔt 1 (N - i) le_rfl (by omega)).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hh_mono hab) (by norm_num))
            (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab)
              (zero_le_one.trans hr₀_one))
            (hr_pos _).le (by have := hh.pos (hr_one k_idx); positivity))
    have hexp_q : Real.exp (-(1 / 4) * r k_idx * h (r k_idx)) ≤
        (Real.exp (-(1 / 4) * r₀ * h r₀)) ^ k_idx := by
      have h1 : (k_idx : ℝ) * r₀ ≤ r k_idx := mul_le_mul_of_nonneg_right
        (mod_cast (Nat.lt_two_pow_self (n := k_idx)).le) (zero_le_one.trans hr₀_one)
      have h3 : ((k_idx : ℝ) * r₀) * h r₀ ≤ r k_idx * h (r k_idx) := mul_le_mul h1
        (by simpa [r] using hh_mono (Nat.zero_le k_idx)) (hh.pos hr₀_one).le (hr_pos k_idx).le
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith)
    dsimp [E]; rw [mul_assoc, ← Real.exp_add]
    have hcomb : -r k_idx * h (r k_idx) + ∑ p ∈ Finset.Icc 1 (N - i), β (p + 1) * Δt p ≤
        -(1 / 4) * r k_idx * h (r k_idx) := by
      have : 0 ≤ r k_idx * h (r k_idx) := mul_nonneg (hr_pos k_idx).le (hh.pos (hr_one k_idx)).le
      linarith
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hcomb) hC_pos.le).trans
      (mul_le_mul_of_nonneg_left hexp_q hC_pos.le)
  have hMstep_N_le : Mstep N ≤ ε_tail := by
    dsimp only [Mstep]; rw [hMstep_exact]
    exact tacklind_geom_tail_le hC_pos hε_tail_pos htail_base hterm_geom
  linarith only [hM_at_x₀, hMstep_N_le]

/-- **Local Half-Space Kamynin–Khimchenko / Täcklind Uniqueness**: on `(0, T] × {x : 0 < x k}`, if
`u₁` and `u₂` solve the same linear second-order parabolic equation with positive semidefinite
diffusion `|a_{ij}(τ, x)| ≤ Ca (‖x‖² + 1)`, drift `|b_i(τ, x)| ≤ Cb (‖x‖ + 1)`, and `c(τ, x) ≤ 0`,
agree at `τ = 0`, belong to `HasLogRadialTacklindGrowth · T h` for a Täcklind function `h`, and
satisfy `|uᵢ(τ, x)| = o(Φ(x k))` as `x k → 0⁺` locally uniformly on `logRadialCoord x ≤ R` against a
positive normal supersolution `Φ`, then `u₁ τ x = u₂ τ x` for all `τ ∈ [0, T]` and `0 < x k`. -/
theorem eq_of_parabolicOp_eq_of_linear_growth_halfspace_loc {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hh : IsTacklindFunction h)
    (ha_pos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (ha_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1))
    (hb_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1))
    (hc_nonpos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → c τ x ≤ 0)
    (hΦ_pos : ∀ ⦃y : ℝ⦄, 0 < y → 0 < Φ y)
    (hΦ_c2 : ∀ ⦃y : ℝ⦄, 0 < y → ContDiffAt ℝ 2 Φ y)
    (hΦ_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) τ x)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₁_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₁ τ) x)
    (hu₂_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₂ τ) x)
    (hu₁_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₁ s x) τ)
    (hu₂_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₂ s x) τ)
    (hu₁_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      parabolicOp a b c u₁ τ x = parabolicOp a b c u₂ τ x)
    (hinit : ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → u₁ 0 x = u₂ 0 x)
    (hu₁_growth : HasLogRadialTacklindGrowth u₁ T h)
    (hu₂_growth : HasLogRadialTacklindGrowth u₂ T h)
    (hu₁_orig : ∀ R ≥ 1, ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → logRadialCoord x ≤ R →
        |u₁ τ x| ≤ η * Φ (x k))
    (hu₂_orig : ∀ R ≥ 1, ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → logRadialCoord x ≤ R →
        |u₂ τ x| ≤ η * Φ (x k)) :
    ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      u₁ τ x = u₂ τ x := by
  intro τ₀ hτ₀ x₀ hx₀
  rcases eq_or_lt_of_le hτ₀.1 with rfl | hτ₀_pos
  · exact hinit hx₀
  obtain ⟨C, hC_pos, hC_gr⟩ := hu₁_growth.sub hu₂_growth
  refine eq_of_abs_sub_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  have hcore := tacklind_halfspace_dyadic_core k (u₁ := u₁) (u₂ := u₂) (Φ := Φ) hCa hCb hh
    (fun y ↦ 0 < y k) (fun _ hy ↦ hy) ⟨hτ₀_pos, hτ₀.2⟩ hx₀ hinit hC_pos
    (fun τ hτ y _ ↦ by simpa only [Pi.sub_apply] using hC_gr hτ y) le_rfl hε hΦ_pos
    fun t₁ t₂ R₀ R₁ M₁ C_out α β E_out htime hinit_b hsphere hexp_b τ hτ x hx hxR₀ ↦ by
      simp only [zero_mul, add_zero]
      refine le_of_forall_pos_le_add fun ε₁ hε₁ ↦ ?_
      have hΦx_pos : 0 < Φ (x k) := hΦ_pos hx
      let η : ℝ := ε₁ / Φ (x k)
      have hη_pos : 0 < η := div_pos hε₁ hΦx_pos
      have hR₁_one : 1 ≤ R₁ := htime.2.2.2.1.trans htime.2.2.2.2.1.le
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu₁_orig R₁ hR₁_one (η / 2) (half_pos hη_pos)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hu₂_orig R₁ hR₁_one (η / 2) (half_pos hη_pos)
      let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (x k / 2)
      have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (half_pos hx)
      have hδ_lt_δ₁ : δ < δ₁ :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
      have hδ_lt_δ₂ : δ < δ₂ :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
      have hinit_k : ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, δ ≤ y k → logRadialCoord y ≤ R₁ →
          |u₁ t₁ y - u₂ t₁ y| ≤ M₁ + η * Φ (y k) := fun y hy hyR₁ ↦ by
        have h1 := hinit_b (hδ_pos.trans_le hy) hyR₁; simp only [zero_mul, add_zero] at h1
        exact h1.trans (le_add_of_nonneg_right (mul_nonneg hη_pos.le
          (hΦ_pos (hδ_pos.trans_le hy)).le))
      have hbot_k : ∀ ⦃s : ℝ⦄, s ∈ Icc t₁ t₂ → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y k = δ →
          logRadialCoord y ≤ R₁ → |u₁ s y - u₂ s y| ≤ η * Φ (y k) := fun s hs y hyδ hyR₁ ↦ by
        have hsT : s ∈ Icc 0 T := ⟨htime.1.trans hs.1, hs.2.trans htime.2.2.1⟩
        have h1 := hδ₁ hsT (hyδ ▸ hδ_pos) (hyδ ▸ hδ_lt_δ₁) hyR₁
        have h2 := hδ₂ hsT (hyδ ▸ hδ_pos) (hyδ ▸ hδ_lt_δ₂) hyR₁
        exact (abs_sub (u₁ s y) (u₂ s y)).trans (by linarith only [h1, h2])
      have hK_step := parabolic_halfspace_slab_K_bound k
        ⟨hCa, hCb, ha_pos, ha_bnd, hb_bnd, hc_nonpos⟩ ⟨hΦ_pos, hΦ_c2, hΦ_pde⟩
        ⟨hu₁_cont, hu₂_cont, hu₁_c2, hu₂_c2, hu₁_diff, hu₂_diff, hu₁_pde⟩ hδ_pos hη_pos htime
        ⟨hinit_k, fun s hs y hy hyR₁ ↦ hsphere hs (hδ_pos.trans_le hy) hyR₁, hbot_k, hexp_b⟩
        hτ ((min_le_right _ _).trans (half_lt_self hx).le) hxR₀
      have hηΦ : η * Φ (x k) = ε₁ := div_mul_cancel₀ ε₁ hΦx_pos.ne'
      linarith only [hK_step, hηΦ]
  simpa only [zero_mul, add_zero] using hcore

/-- **Global Half-Space Kamynin–Khimchenko / Täcklind Uniqueness**: specialization of
`eq_of_parabolicOp_eq_of_linear_growth_halfspace_loc` when the near-boundary asymptotic
`|uᵢ(τ, x)| = o(Φ(x k))` holds uniformly in the tangential coordinates as `x k → 0⁺`. -/
theorem eq_of_parabolicOp_eq_of_linear_growth_halfspace {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hh : IsTacklindFunction h)
    (ha_pos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (ha_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1))
    (hb_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1))
    (hc_nonpos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → c τ x ≤ 0)
    (hΦ_pos : ∀ ⦃y : ℝ⦄, 0 < y → 0 < Φ y)
    (hΦ_c2 : ∀ ⦃y : ℝ⦄, 0 < y → ContDiffAt ℝ 2 Φ y)
    (hΦ_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) τ x)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₁_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₁ τ) x)
    (hu₂_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₂ τ) x)
    (hu₁_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₁ s x) τ)
    (hu₂_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₂ s x) τ)
    (hu₁_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      parabolicOp a b c u₁ τ x = parabolicOp a b c u₂ τ x)
    (hinit : ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → u₁ 0 x = u₂ 0 x)
    (hu₁_growth : HasLogRadialTacklindGrowth u₁ T h)
    (hu₂_growth : HasLogRadialTacklindGrowth u₂ T h)
    (hu₁_orig : ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → |u₁ τ x| ≤ η * Φ (x k))
    (hu₂_orig : ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → |u₂ τ x| ≤ η * Φ (x k)) :
    ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      u₁ τ x = u₂ τ x :=
  eq_of_parabolicOp_eq_of_linear_growth_halfspace_loc k hCa hCb hh ha_pos ha_bnd hb_bnd hc_nonpos
    hΦ_pos hΦ_c2 hΦ_pde hu₁_cont hu₂_cont hu₁_c2 hu₂_c2 hu₁_diff hu₂_diff hu₁_pde hinit
    hu₁_growth hu₂_growth
    (fun _ _ η hη ↦ let ⟨δ, hδ, hb⟩ := hu₁_orig η hη; ⟨δ, hδ, fun _ hτ _ hx0 hxδ _ ↦ hb hτ hx0 hxδ⟩)
    (fun _ _ η hη ↦ let ⟨δ, hδ, hb⟩ := hu₂_orig η hη; ⟨δ, hδ, fun _ hτ _ hx0 hxδ _ ↦ hb hτ hx0 hxδ⟩)

/-- **Away-from-Boundary Half-Space Kamynin–Khimchenko / Täcklind Uniqueness**: strengthens
`eq_of_parabolicOp_eq_of_linear_growth_halfspace` by requiring `HasLogRadialTacklindGrowth` only on
each closed half-slab `{x | v₀ ≤ x k}` (`v₀ > 0`), paired with uniform `|uᵢ(τ, x)| = o(Φ(x k))`
near `x k = 0⁺`, so solutions with unbounded `o(Φ(x k))` singularities as `x k → 0⁺` are
admitted. -/
theorem eq_of_parabolicOp_eq_of_linear_growth_halfspace_away {m : ℕ} (k : Fin m) {T Ca Cb : ℝ}
    {a : ℝ → EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {c : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin m) → ℝ}
    {Φ : ℝ → ℝ} {h : ℝ → ℝ}
    (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hh : IsTacklindFunction h)
    (ha_pos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ ξ : EuclideanSpace ℝ (Fin m), 0 ≤ (a τ x).toQuadraticForm' ξ)
    (ha_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i j : Fin m, |a τ x i j| ≤ Ca * (‖x‖ ^ 2 + 1))
    (hb_bnd : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ∀ i : Fin m, |b τ x i| ≤ Cb * (‖x‖ + 1))
    (hc_nonpos : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → c τ x ≤ 0)
    (hΦ_pos : ∀ ⦃y : ℝ⦄, 0 < y → 0 < Φ y)
    (hΦ_c2 : ∀ ⦃y : ℝ⦄, 0 < y → ContDiffAt ℝ 2 Φ y)
    (hΦ_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      0 ≤ parabolicOp a b c (fun _ z ↦ Φ (z k)) τ x)
    (hu₁_cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₂_cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ {x | 0 < x k}))
    (hu₁_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₁ τ) x)
    (hu₂_c2 : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      ContDiffAt ℝ 2 (u₂ τ) x)
    (hu₁_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₁ s x) τ)
    (hu₂_diff : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      DifferentiableAt ℝ (fun s ↦ u₂ s x) τ)
    (hu₁_pde : ∀ ⦃τ : ℝ⦄, τ ∈ Ioc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      parabolicOp a b c u₁ τ x = parabolicOp a b c u₂ τ x)
    (hinit : ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → u₁ 0 x = u₂ 0 x)
    (hu₁_growth : ∀ ⦃v₀ : ℝ⦄, 0 < v₀ →
      HasLogRadialTacklindGrowth (fun τ x ↦ if v₀ ≤ x k then u₁ τ x else 0) T h)
    (hu₂_growth : ∀ ⦃v₀ : ℝ⦄, 0 < v₀ →
      HasLogRadialTacklindGrowth (fun τ x ↦ if v₀ ≤ x k then u₂ τ x else 0) T h)
    (hu₁_orig : ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → |u₁ τ x| ≤ η * Φ (x k))
    (hu₂_orig : ∀ η > 0, ∃ δ > 0, ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T →
      ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k → x k < δ → |u₂ τ x| ≤ η * Φ (x k)) :
    ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃x : EuclideanSpace ℝ (Fin m)⦄, 0 < x k →
      u₁ τ x = u₂ τ x := by
  intro τ₀ hτ₀ x₀ hx₀
  rcases eq_or_lt_of_le hτ₀.1 with rfl | hτ₀_pos
  · exact hinit hx₀
  refine eq_of_abs_sub_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (abs_nonneg _))
  rw [zero_add]
  let ε₀ : ℝ := (ε / 2) / Φ (x₀ k)
  have hε₀_pos : 0 < ε₀ := div_pos (half_pos hε) (hΦ_pos hx₀)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hu₁_orig (ε₀ / 2) (half_pos hε₀_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hu₂_orig (ε₀ / 2) (half_pos hε₀_pos)
  let δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (x₀ k / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (half_pos hx₀)
  have hδ_lt_δ₁ : δ < δ₁ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hδ_lt_δ₂ : δ < δ₂ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₂_pos)
  have hx₀_δ : δ ≤ x₀ k := (min_le_right _ _).trans (half_lt_self hx₀).le
  obtain ⟨C, hC_pos, hC_gr⟩ := (hu₁_growth hδ_pos).sub (hu₂_growth hδ_pos)
  have hC_gr' : ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, δ ≤ y k →
      |u₁ τ y - u₂ τ y| ≤ C * Real.exp (logRadialCoord y * h (logRadialCoord y)) :=
    fun _ hτ y hy ↦ by simpa only [Pi.sub_apply, hy, ↓reduceIte] using hC_gr hτ y
  have hbot : ∀ ⦃τ : ℝ⦄, τ ∈ Icc 0 T → ∀ ⦃y : EuclideanSpace ℝ (Fin m)⦄, y k = δ →
      |u₁ τ y - u₂ τ y| ≤ ε₀ * Φ (y k) := fun τ hτ y hy ↦ (abs_sub (u₁ τ y) (u₂ τ y)).trans (by
    linarith only [hδ₁ hτ (hy ▸ hδ_pos) (hy ▸ hδ_lt_δ₁), hδ₂ hτ (hy ▸ hδ_pos) (hy ▸ hδ_lt_δ₂)])
  have hcore := tacklind_halfspace_dyadic_core k (u₁ := u₁) (u₂ := u₂) (Φ := Φ) hCa hCb hh
    (fun y ↦ δ ≤ y k) (fun _ hy ↦ hδ_pos.trans_le hy) ⟨hτ₀_pos, hτ₀.2⟩ hx₀_δ hinit hC_pos hC_gr'
    hε₀_pos.le (half_pos hε) hΦ_pos
    fun t₁ t₂ R₀ R₁ M₁ C_out α β E_out htime hinit_b hsphere hexp_b τ hτ x hx hxR₀ ↦
      parabolic_halfspace_slab_K_bound k ⟨hCa, hCb, ha_pos, ha_bnd, hb_bnd, hc_nonpos⟩
        ⟨hΦ_pos, hΦ_c2, hΦ_pde⟩
        ⟨hu₁_cont, hu₂_cont, hu₁_c2, hu₂_c2, hu₁_diff, hu₂_diff, hu₁_pde⟩
        hδ_pos hε₀_pos htime
        ⟨hinit_b, hsphere, fun s hs y hy _ ↦
          hbot ⟨htime.1.trans hs.1, hs.2.trans htime.2.2.1⟩ hy, hexp_b⟩
        hτ hx hxR₀
  have hεΦ : ε₀ * Φ (x₀ k) = ε / 2 := div_mul_cancel₀ (ε / 2) (hΦ_pos hx₀).ne'
  linarith only [hcore, hεΦ]

end ParabolicHalfSpace

end PaperLib.DegenerateParabolic

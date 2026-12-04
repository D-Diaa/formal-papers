module

public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteEigen
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.CrumDarboux
import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteCompleteness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Courant Nodal Bound for Exceptional Hermite Eigenfunctions

Defines the `C²`-regular quintic step cutoff `Real.clampQuintic` on `[0, 1]` and establishes the
Courant nodal-domain upper bound `Polynomial.exceptionalHermiteEigen_nodal_card_le` for the
number of real zeros of a non-seed exceptional Hermite eigenfunction `φ_{λ, m₀}` via a
multi-interval variational Rayleigh–Parseval argument.

## Main declarations

* `Real.clampQuintic`, `Real.clampQuintic_def`, `Real.clampQuintic_of_nonpos`,
  `Real.clampQuintic_of_one_le`, `Real.clampQuintic_nonneg`, `Real.clampQuintic_le_one`,
  `Real.contDiff_clampQuintic`, `Real.abs_deriv_clampQuintic_le`: `C²` quintic transition
  function on `ℝ` interpolating smoothly between `0` on `(-∞, 0]` and `1` on `[1, +∞)` with
  uniform derivative bound `|deriv clampQuintic t| ≤ 15 / 8`.
* `Polynomial.exceptionalHermiteEigen_nodal_card_le`: every finite set of real zeros of
  `exceptionalHermiteEigen lam m₀` (for decreasing `lam`, nonvanishing `H_λ^ℝ`, and non-seed
  degree `m₀`) has cardinality at most `#{k < m₀ | k ∉ Set.range (partitionSeedDeg lam)}`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Smooth `C²` Quintic Step Function -/

namespace Real

/-- `C²` quintic transition function equal to `0` for `t ≤ 0`, `1` for `t ≥ 1`, and
`t^3 * (10 - 15 * t + 6 * t^2)` on `[0, 1]`. -/
def clampQuintic (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else t ^ 3 * (10 - 15 * t + 6 * t ^ 2)

/-- Definitional expansion of `Real.clampQuintic`. -/
theorem clampQuintic_def (t : ℝ) :
    clampQuintic t =
      if t ≤ 0 then 0 else if 1 ≤ t then 1 else t ^ 3 * (10 - 15 * t + 6 * t ^ 2) := (rfl)

/-- On `(-∞, 0]`, `Real.clampQuintic` vanishes identically. -/
theorem clampQuintic_of_nonpos {t : ℝ} (ht : t ≤ 0) : clampQuintic t = 0 := by
  simp [clampQuintic_def, ht]

/-- On `[1, +∞)`, `Real.clampQuintic` equals `1`. -/
theorem clampQuintic_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampQuintic t = 1 := by
  rw [clampQuintic_def]
  split_ifs <;> linarith

/-- Nonnegativity of `Real.clampQuintic` everywhere on `ℝ`. -/
theorem clampQuintic_nonneg (t : ℝ) : 0 ≤ clampQuintic t := by
  rw [clampQuintic_def]
  split_ifs with h0 h1
  · exact le_rfl
  · exact zero_le_one
  · have ht0 : 0 ≤ t := by linarith
    have hq : 0 ≤ 10 - 15 * t + 6 * t ^ 2 := by nlinarith [sq_nonneg (t - 5 / 4)]
    exact mul_nonneg (pow_nonneg ht0 3) hq

/-- Upper bound `Real.clampQuintic t ≤ 1` everywhere on `ℝ`. -/
theorem clampQuintic_le_one (t : ℝ) : clampQuintic t ≤ 1 := by
  rw [clampQuintic_def]
  split_ifs with h0 h1
  · exact zero_le_one
  · exact le_rfl
  · have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ 1 - t := by linarith
    have hdiff : 1 - t ^ 3 * (10 - 15 * t + 6 * t ^ 2) =
        (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by ring
    have hnn : 0 ≤ (1 - t) ^ 3 * (1 + 3 * t + 6 * t ^ 2) := by positivity
    linarith

private noncomputable def piecewiseZeroOne (c₀ c₁ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then c₀ else if 1 ≤ t then c₁ else p t

private lemma hasDerivAt_piecewiseZeroOne {c₀ c₁ : ℝ} {p p' : ℝ → ℝ}
    (hp : ∀ t : ℝ, HasDerivAt p (p' t) t)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (t : ℝ) :
    HasDerivAt (piecewiseZeroOne c₀ c₁ p) (piecewiseZeroOne 0 0 p' t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hev : piecewiseZeroOne c₀ c₁ p =ᶠ[𝓝 t] fun _ ↦ c₀ :=
      Filter.eventually_of_mem (Iio_mem_nhds ht_neg) fun s hs ↦ by
        simp [piecewiseZeroOne, hs.le]
    simpa [piecewiseZeroOne, ht_neg.le] using (hasDerivAt_const t c₀).congr_of_eventuallyEq hev
  · have hL : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 (Iic 0) c₀).congr
        (fun s hs ↦ by have hs' : s ≤ 0 := hs; simp [piecewiseZeroOne, hs'])
        (by simp [piecewiseZeroOne])
    have hR_sub : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Ici 0 ∩ Iio 1) 0 := by
      have hp0' : HasDerivWithinAt p 0 (Ici 0 ∩ Iio 1) 0 := by
        simpa only [hp'0] using (hp 0).hasDerivWithinAt
      refine hp0'.congr (fun s hs ↦ ?_) (by simp [piecewiseZeroOne, hp0])
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp [piecewiseZeroOne, hp0]
      · simp [piecewiseZeroOne, not_le.mpr hs_pos, not_le.mpr hs.2]
    have hR : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_inter (Iio_mem_nhds zero_lt_one)).mp hR_sub
    have hU := hasDerivWithinAt_univ.mp
      (by rw [← Set.Iic_union_Ici (a := (0 : ℝ))]; exact hL.union hR)
    simpa [piecewiseZeroOne] using hU
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have hev : piecewiseZeroOne c₀ c₁ p =ᶠ[𝓝 t] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht_pos ht_lt1) fun s hs ↦ by
          simp [piecewiseZeroOne, not_le.mpr hs.1, not_le.mpr hs.2]
      simpa [piecewiseZeroOne, not_le.mpr ht_pos, not_le.mpr ht_lt1] using
        (hp t).congr_of_eventuallyEq hev
    · have hL_sub : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Iic 1 ∩ Ioi 0) 1 := by
        have hp1' : HasDerivWithinAt p 0 (Iic 1 ∩ Ioi 0) 1 := by
          simpa only [hp'1] using (hp 1).hasDerivWithinAt
        refine hp1'.congr (fun s hs ↦ ?_)
          (by simp [piecewiseZeroOne, show ¬ (1 : ℝ) ≤ 0 by norm_num, hp1])
        rcases eq_or_lt_of_le hs.1 with rfl | hs_lt1
        · simp [piecewiseZeroOne, show ¬ (1 : ℝ) ≤ 0 by norm_num, hp1]
        · simp [piecewiseZeroOne, not_le.mpr hs.2, not_le.mpr hs_lt1]
      have hL : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Iic 1) 1 :=
        (hasDerivWithinAt_inter (Ioi_mem_nhds zero_lt_one)).mp hL_sub
      have hR : HasDerivWithinAt (piecewiseZeroOne c₀ c₁ p) 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const 1 (Ici 1) c₁).congr
          (fun s hs ↦ by simp [piecewiseZeroOne, show ¬ s ≤ 0 by linarith [Set.mem_Ici.mp hs],
            Set.mem_Ici.mp hs])
          (by simp [piecewiseZeroOne])
      have hU := hasDerivWithinAt_univ.mp
        (by rw [← Set.Iic_union_Ici (a := (1 : ℝ))]; exact hL.union hR)
      simpa [piecewiseZeroOne] using hU
    · have hev : piecewiseZeroOne c₀ c₁ p =ᶠ[𝓝 t] fun _ ↦ c₁ :=
        Filter.eventually_of_mem (Ioi_mem_nhds ht_gt1) fun s hs ↦ by
          have hs' : 1 ≤ s := hs.le
          simp [piecewiseZeroOne, show ¬ s ≤ 0 by linarith, hs']
      simpa [piecewiseZeroOne, show ¬ t ≤ 0 by linarith, ht_gt1.le] using
        (hasDerivAt_const t c₁).congr_of_eventuallyEq hev

private noncomputable def clampQuinticDeriv (t : ℝ) : ℝ :=
  piecewiseZeroOne 0 0 (fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2) t

private lemma hasDerivAt_clampQuintic (t : ℝ) :
    HasDerivAt clampQuintic (clampQuinticDeriv t) t := by
  let p : ℝ → ℝ := fun s ↦ s ^ 3 * (10 - 15 * s + 6 * s ^ 2)
  let p' : ℝ → ℝ := fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2
  have hp : ∀ s : ℝ, HasDerivAt p (p' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_pow 3 s).mul
      (((hasDerivAt_const s 10).sub ((hasDerivAt_id s).const_mul 15)).add
        ((hasDerivAt_pow 2 s).const_mul 6)))
    refine h1.congr_deriv ?_
    dsimp [p']
    ring
  have hres := hasDerivAt_piecewiseZeroOne (c₀ := 0) (c₁ := 1) hp (by norm_num [p])
    (by norm_num [p]) (by norm_num [p']) (by norm_num [p']) t
  exact hres

/-- Twice continuous differentiability (`C²`) of `Real.clampQuintic` on `ℝ`. -/
theorem contDiff_clampQuintic : ContDiff ℝ 2 clampQuintic := by
  let q₂ : ℝ → ℝ := piecewiseZeroOne 0 0 (fun s ↦ 60 * s * (1 - s) * (1 - 2 * s))
  have hderiv1 : deriv clampQuintic = clampQuinticDeriv :=
    _root_.funext fun t ↦ (hasDerivAt_clampQuintic t).deriv
  have hderiv2 : ∀ t : ℝ, HasDerivAt clampQuinticDeriv (q₂ t) t := fun t ↦ by
    let p₁ : ℝ → ℝ := fun s ↦ 30 * s ^ 2 * (1 - s) ^ 2
    let p₂ : ℝ → ℝ := fun s ↦ 60 * s * (1 - s) * (1 - 2 * s)
    have hp₁ : ∀ s : ℝ, HasDerivAt p₁ (p₂ s) s := fun s ↦ by
      have h1 := (((hasDerivAt_pow 2 s).const_mul 30).mul
        (((hasDerivAt_const s 1).sub (hasDerivAt_id s)).pow 2))
      refine h1.congr_deriv ?_
      dsimp [p₂]
      ring
    exact hasDerivAt_piecewiseZeroOne hp₁ (by norm_num [p₁]) (by norm_num [p₁])
      (by norm_num [p₂]) (by norm_num [p₂]) t
  have hcont2 : Continuous q₂ := by
    have hinner :
        Continuous (fun s : ℝ ↦ if 1 ≤ s then (0 : ℝ) else 60 * s * (1 - s) * (1 - 2 * s)) :=
      continuous_const.if_le (by fun_prop) continuous_const continuous_id
        fun s hs ↦ by simp [hs]
    exact continuous_const.if_le hinner continuous_id continuous_const
      fun s hs ↦ by simp [hs]
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_clampQuintic t).differentiableAt, by simp, ?_⟩
  rw [hderiv1, show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hderiv2 t).differentiableAt, by simp, ?_⟩
  rw [show deriv clampQuinticDeriv = q₂ from _root_.funext fun t ↦ (hderiv2 t).deriv]
  exact contDiff_zero.mpr hcont2

/-- Global derivative bound `|deriv Real.clampQuintic t| ≤ 15 / 8` for all `t : ℝ`. -/
theorem abs_deriv_clampQuintic_le (t : ℝ) : |deriv clampQuintic t| ≤ 15 / 8 := by
  rw [(hasDerivAt_clampQuintic t).deriv]
  dsimp only [clampQuinticDeriv, piecewiseZeroOne]
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · have ht0 : 0 ≤ t := by linarith
    have ht1 : 0 ≤ 1 - t := by linarith
    have hnonneg : 0 ≤ 30 * t ^ 2 * (1 - t) ^ 2 := by positivity
    have hgap : 15 / 8 - 30 * t ^ 2 * (1 - t) ^ 2 =
        (15 / 8) * (1 - 2 * t) ^ 2 * (1 + 4 * t * (1 - t)) := by ring
    have hgap_nn : 0 ≤ (15 / 8) * (1 - 2 * t) ^ 2 * (1 + 4 * t * (1 - t)) := by positivity
    rw [abs_of_nonneg hnonneg]
    linarith

end Real

/-! ### 2. Courant Nodal-Domain Bound for Non-Seed Eigenfunctions -/

namespace Polynomial

section NodalBound

private noncomputable def nodalBump (a₀ a₁ b₀ b₁ x : ℝ) : ℝ :=
  Real.clampQuintic ((x - a₀) / (a₁ - a₀)) * (1 - Real.clampQuintic ((x - b₀) / (b₁ - b₀)))

private lemma contDiff_nodalBump {a₀ a₁ b₀ b₁ : ℝ} :
    ContDiff ℝ 2 (nodalBump a₀ a₁ b₀ b₁) := by
  have hc1 : ContDiff ℝ 2 (fun x : ℝ ↦ Real.clampQuintic ((x - a₀) / (a₁ - a₀))) :=
    Real.contDiff_clampQuintic.comp (((contDiff_id.sub contDiff_const).div_const _).of_le le_top)
  have hc2 : ContDiff ℝ 2 (fun x : ℝ ↦ 1 - Real.clampQuintic ((x - b₀) / (b₁ - b₀))) :=
    contDiff_const.sub (Real.contDiff_clampQuintic.comp
      (((contDiff_id.sub contDiff_const).div_const _).of_le le_top))
  exact hc1.mul hc2

private lemma nodalBump_eq_zero_of_le {a₀ a₁ b₀ b₁ x : ℝ} (ha : a₀ < a₁) (hx : x ≤ a₀) :
    nodalBump a₀ a₁ b₀ b₁ x = 0 := by
  have hle : (x - a₀) / (a₁ - a₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [nodalBump, Real.clampQuintic_of_nonpos hle]

private lemma nodalBump_eq_zero_of_ge {a₀ a₁ b₀ b₁ x : ℝ} (hb : b₀ < b₁) (hx : b₁ ≤ x) :
    nodalBump a₀ a₁ b₀ b₁ x = 0 := by
  have hge : 1 ≤ (x - b₀) / (b₁ - b₀) :=
    (one_le_div (by linarith)).mpr (by linarith)
  simp [nodalBump, Real.clampQuintic_of_one_le hge]

private lemma nodalBump_eq_one_of_mem {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (hb : b₀ < b₁) (hx1 : a₁ ≤ x) (hx2 : x ≤ b₀) :
    nodalBump a₀ a₁ b₀ b₁ x = 1 := by
  have hge : 1 ≤ (x - a₀) / (a₁ - a₀) := (one_le_div (by linarith)).mpr (by linarith)
  have hle : (x - b₀) / (b₁ - b₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [nodalBump, Real.clampQuintic_of_one_le hge, Real.clampQuintic_of_nonpos hle]

private lemma deriv_clampQuintic_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.clampQuintic t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hev : Real.clampQuintic =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ Real.clampQuintic_of_nonpos hs.le
    rw [hev.deriv_eq, deriv_const']
  · exact (Real.hasDerivAt_clampQuintic 0).deriv.trans (by
      simp [Real.clampQuinticDeriv, Real.piecewiseZeroOne])

private lemma deriv_clampQuintic_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    deriv Real.clampQuintic t = 0 := by
  rcases lt_or_eq_of_le ht with hgt | rfl
  · have hev : Real.clampQuintic =ᶠ[𝓝 t] fun _ ↦ 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ Real.clampQuintic_of_one_le hs.le
    rw [hev.deriv_eq, deriv_const']
  · exact (Real.hasDerivAt_clampQuintic 1).deriv.trans (by
      simp [Real.clampQuinticDeriv, Real.piecewiseZeroOne])

private lemma deriv_nodalBump_eq {a₀ a₁ b₀ b₁ x : ℝ} :
    deriv (nodalBump a₀ a₁ b₀ b₁) x =
      (deriv Real.clampQuintic ((x - a₀) / (a₁ - a₀)) * (a₁ - a₀)⁻¹) *
        (1 - Real.clampQuintic ((x - b₀) / (b₁ - b₀))) -
      Real.clampQuintic ((x - a₀) / (a₁ - a₀)) *
        (deriv Real.clampQuintic ((x - b₀) / (b₁ - b₀)) * (b₁ - b₀)⁻¹) := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.clampQuintic ((s - a₀) / (a₁ - a₀)))
      (deriv Real.clampQuintic ((x - a₀) / (a₁ - a₀)) * (a₁ - a₀)⁻¹) x := by
    have haff : HasDerivAt (fun s : ℝ ↦ (s - a₀) / (a₁ - a₀)) (a₁ - a₀)⁻¹ x := by
      simpa using (((hasDerivAt_id x).sub_const a₀).div_const (a₁ - a₀)).congr_deriv
        (by rw [one_div])
    exact
      ((Real.contDiff_clampQuintic.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp
        x haff
  have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.clampQuintic ((s - b₀) / (b₁ - b₀)))
      (-(deriv Real.clampQuintic ((x - b₀) / (b₁ - b₀)) * (b₁ - b₀)⁻¹)) x := by
    have haff : HasDerivAt (fun s : ℝ ↦ (s - b₀) / (b₁ - b₀)) (b₁ - b₀)⁻¹ x := by
      simpa using (((hasDerivAt_id x).sub_const b₀).div_const (b₁ - b₀)).congr_deriv
        (by rw [one_div])
    exact
      (((Real.contDiff_clampQuintic.differentiable (by norm_num)).differentiableAt.hasDerivAt).comp
        x haff).const_sub 1
  have hfun : nodalBump a₀ a₁ b₀ b₁ = fun s : ℝ ↦
      Real.clampQuintic ((s - a₀) / (a₁ - a₀)) *
        (1 - Real.clampQuintic ((s - b₀) / (b₁ - b₀))) := rfl
  rw [hfun, (hd1.fun_mul hd2).deriv]
  ring

private lemma deriv_nodalBump_eq_zero_of_le {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (hab : a₁ ≤ b₀) (hb : b₀ < b₁) (hx : x ≤ a₀) :
    deriv (nodalBump a₀ a₁ b₀ b₁) x = 0 := by
  have ha0 : (x - a₀) / (a₁ - a₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hb0 : (x - b₀) / (b₁ - b₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [deriv_nodalBump_eq, deriv_clampQuintic_of_nonpos ha0, deriv_clampQuintic_of_nonpos hb0]
  ring

private lemma deriv_nodalBump_eq_zero_of_ge {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (hab : a₁ ≤ b₀) (hb : b₀ < b₁) (hx : b₁ ≤ x) :
    deriv (nodalBump a₀ a₁ b₀ b₁) x = 0 := by
  have ha1 : 1 ≤ (x - a₀) / (a₁ - a₀) := (one_le_div (by linarith)).mpr (by linarith)
  have hb1 : 1 ≤ (x - b₀) / (b₁ - b₀) := (one_le_div (by linarith)).mpr (by linarith)
  rw [deriv_nodalBump_eq, deriv_clampQuintic_of_one_le ha1, deriv_clampQuintic_of_one_le hb1]
  ring

private lemma abs_deriv_nodalBump_le_left {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (_hab : a₁ ≤ b₀) (hb : b₀ < b₁) (hx : x ≤ b₀) :
    |deriv (nodalBump a₀ a₁ b₀ b₁) x| ≤ 2 / (a₁ - a₀) := by
  have hb0 : (x - b₀) / (b₁ - b₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [deriv_nodalBump_eq, deriv_clampQuintic_of_nonpos hb0,
    Real.clampQuintic_of_nonpos hb0, sub_zero, mul_one, zero_mul, mul_zero, sub_zero, abs_mul,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < a₁ - a₀)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((Real.abs_deriv_clampQuintic_le _).trans (by norm_num))
    (inv_nonneg.mpr (by linarith))

private lemma abs_deriv_nodalBump_le_right {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (_hab : a₁ ≤ b₀) (hb : b₀ < b₁) (hx : a₁ ≤ x) :
    |deriv (nodalBump a₀ a₁ b₀ b₁) x| ≤ 2 / (b₁ - b₀) := by
  have ha1 : 1 ≤ (x - a₀) / (a₁ - a₀) := (one_le_div (by linarith)).mpr (by linarith)
  rw [deriv_nodalBump_eq, deriv_clampQuintic_of_one_le ha1,
    Real.clampQuintic_of_one_le ha1, zero_mul, zero_mul, zero_sub, one_mul, abs_neg, abs_mul,
    abs_of_pos (inv_pos.mpr (by linarith : 0 < b₁ - b₀)), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((Real.abs_deriv_clampQuintic_le _).trans (by norm_num))
    (inv_nonneg.mpr (by linarith))

private lemma deriv_nodalBump_eq_zero_of_mid {a₀ a₁ b₀ b₁ x : ℝ}
    (ha : a₀ < a₁) (hb : b₀ < b₁) (hx1 : a₁ ≤ x) (hx2 : x ≤ b₀) :
    deriv (nodalBump a₀ a₁ b₀ b₁) x = 0 := by
  have ha1 : 1 ≤ (x - a₀) / (a₁ - a₀) := (one_le_div (by linarith)).mpr (by linarith)
  have hb0 : (x - b₀) / (b₁ - b₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [deriv_nodalBump_eq, deriv_clampQuintic_of_one_le ha1, deriv_clampQuintic_of_nonpos hb0]
  ring

private lemma schrodingerOp_mul_self_ibp {U g φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hg : ContDiff ℝ 2 g) (hg_supp : ∀ x : ℝ, R ≤ |x| → g x = 0)
    (hφ : ContDiff ℝ ∞ φ) {E₀ : ℝ} (heig : ∀ x : ℝ, ODE.schrodingerOp U φ x = E₀ * φ x) :
    ∫ x : ℝ, (g x * φ x) * ODE.schrodingerOp U (fun t ↦ g t * φ t) x =
      E₀ * (∫ x : ℝ, (g x * φ x) ^ 2) + ∫ x : ℝ, (deriv g x * φ x) ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ g t * φ t
  let A : ℝ → ℝ := fun t ↦ g t * deriv g t * φ t ^ 2
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : Differentiable ℝ (deriv g) := hg.differentiable_deriv_two
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ2 : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have hh_cd : ContDiff ℝ 2 h := hg.mul (hφ.of_le (by norm_num))
  have hh_deriv : ∀ t : ℝ, deriv h t = deriv g t * φ t + g t * deriv φ t := fun t ↦
    ((hg1 t).hasDerivAt.mul (hφ1 t).hasDerivAt).deriv
  have hh_dderiv : ∀ t : ℝ, deriv (deriv h) t =
      deriv (deriv g) t * φ t + 2 * deriv g t * deriv φ t + g t * deriv (deriv φ) t := fun t ↦ by
    have hfun : deriv h = fun s ↦ deriv g s * φ s + g s * deriv φ s := _root_.funext hh_deriv
    rw [hfun]
    have hd1 := (hg2 t).hasDerivAt.fun_mul (hφ1 t).hasDerivAt
    have hd2 := (hg1 t).hasDerivAt.fun_mul (hφ2 t).hasDerivAt
    rw [(hd1.fun_add hd2).deriv]
    ring
  have hA_deriv : ∀ t : ℝ,
      HasDerivAt A
        ((deriv g t ^ 2 + g t * deriv (deriv g) t) * φ t ^ 2 +
          2 * g t * deriv g t * φ t * deriv φ t) t := fun t ↦ by
    have hd_gg' : HasDerivAt (fun s ↦ g s * deriv g s)
        (deriv g t * deriv g t + g t * deriv (deriv g) t) t :=
      (hg1 t).hasDerivAt.fun_mul (hg2 t).hasDerivAt
    have hd_φ2 : HasDerivAt (fun s ↦ φ s ^ 2) (2 * φ t * deriv φ t) t :=
      ((hφ1 t).hasDerivAt.fun_pow 2).congr_deriv (by norm_num)
    refine (hd_gg'.fun_mul hd_φ2).congr_deriv ?_
    ring
  have hpt : ∀ x : ℝ, h x * ODE.schrodingerOp U h x =
      E₀ * h x ^ 2 + (deriv g x * φ x) ^ 2 - deriv A x := fun x ↦ by
    have he := heig x
    rw [ODE.schrodingerOp_def] at he ⊢
    rw [hh_dderiv x, (hA_deriv x).deriv]
    have hφ'' : deriv (deriv φ) x = U x * φ x - E₀ * φ x := by linarith
    dsimp only [h]
    rw [hφ'']
    ring
  have hg_van : ∀ x : ℝ, R < |x| → g x = 0 ∧ deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
    intro x hx
    have hU : {s : ℝ | R < |s|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    have hev0 : g =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hU fun s hs ↦ hg_supp s hs.le
    have h0fn : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
    refine ⟨hg_supp x hx.le, ?_, ?_⟩
    · rw [hev0.deriv_eq, h0fn, deriv_const']
    · rw [hev0.deriv.deriv_eq, h0fn, deriv_const', deriv_const']
  let B : ℝ := R + 1
  have hnotIoc : ∀ x : ℝ, x ∉ Ioc (-B) B → R < |x| := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h1 | h2
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hsupp_AB : A (-B) = 0 ∧ A B = 0 := by
    have h1 := hg_supp (-B) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h2 := hg_supp B (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp [A, h1, h2]
  have hcont_h2 : Continuous (fun x : ℝ ↦ h x ^ 2) := (hh_cd.continuous).pow 2
  have hcont_g'φ : Continuous (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) :=
    ((hg.continuous_deriv (by norm_num)).mul hφ.continuous).pow 2
  have hcont_A' : Continuous (deriv A) := by
    have hfn : deriv A = fun t ↦
        (deriv g t ^ 2 + g t * deriv (deriv g) t) * φ t ^ 2 +
          2 * g t * deriv g t * φ t * deriv φ t := _root_.funext fun t ↦ (hA_deriv t).deriv
    rw [hfn]
    have hg1c := hg.continuous
    have hg2c := hg.continuous_deriv (by norm_num)
    have hg3c :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hg).2.2.continuous_deriv (by norm_num)
    have hφ1c := hφ.continuous
    have hφ2c := (contDiff_infty_iff_deriv.mp hφ).2.continuous
    fun_prop
  have int_eq_Ioc : ∀ (F : ℝ → ℝ), (∀ x : ℝ, R < |x| → F x = 0) →
      ∫ x : ℝ, F x = ∫ x in (-B)..B, F x := fun F hsupp ↦ by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    exact hsupp x (hnotIoc x hx)
  have hint_A' : ∫ x in (-B)..B, deriv A x = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hA_deriv x).congr_deriv ((hA_deriv x).deriv).symm)
      (hcont_A'.intervalIntegrable (-B) B)
    rw [hftc, hsupp_AB.1, hsupp_AB.2, sub_self]
  have hLHS_int : ∫ x : ℝ, h x * ODE.schrodingerOp U h x =
      ∫ x in (-B)..B, h x * ODE.schrodingerOp U h x :=
    int_eq_Ioc _ fun x hx ↦ by simp [h, (hg_van x hx).1]
  have hh2_int : ∫ x : ℝ, (g x * φ x) ^ 2 = ∫ x in (-B)..B, h x ^ 2 :=
    int_eq_Ioc _ fun x hx ↦ by simp [(hg_van x hx).1]
  have hg'2_int : ∫ x : ℝ, (deriv g x * φ x) ^ 2 = ∫ x in (-B)..B, (deriv g x * φ x) ^ 2 :=
    int_eq_Ioc _ fun x hx ↦ by simp [(hg_van x hx).2.1]
  rw [hLHS_int, hh2_int, hg'2_int]
  calc ∫ x in (-B)..B, h x * ODE.schrodingerOp U h x
      = ∫ x in (-B)..B, ((E₀ * h x ^ 2 + (deriv g x * φ x) ^ 2) - deriv A x) :=
          intervalIntegral.integral_congr fun x _ ↦ hpt x
    _ = (∫ x in (-B)..B, (E₀ * h x ^ 2 + (deriv g x * φ x) ^ 2)) -
          ∫ x in (-B)..B, deriv A x :=
        intervalIntegral.integral_sub
          ((hcont_h2.const_mul E₀).add hcont_g'φ |>.intervalIntegrable (-B) B)
          (hcont_A'.intervalIntegrable (-B) B)
    _ = (∫ x in (-B)..B, E₀ * h x ^ 2) + ∫ x in (-B)..B, (deriv g x * φ x) ^ 2 := by
        rw [hint_A', sub_zero, intervalIntegral.integral_add
          ((hcont_h2.const_mul E₀).intervalIntegrable (-B) B)
          (hcont_g'φ.intervalIntegrable (-B) B)]
    _ = E₀ * (∫ x in (-B)..B, h x ^ 2) + ∫ x in (-B)..B, (deriv g x * φ x) ^ 2 := by
        rw [intervalIntegral.integral_const_mul]

private lemma integral_schrodingerOp_symm {U h φ : ℝ → ℝ} {R : ℝ}
    (hR : 0 < R) (hU : Continuous U) (hh : ContDiff ℝ 2 h)
    (hh_supp : ∀ x : ℝ, R ≤ |x| → h x = 0) (hφ : ContDiff ℝ ∞ φ) :
    ∫ x : ℝ, ODE.schrodingerOp U h x * φ x = ∫ x : ℝ, h x * ODE.schrodingerOp U φ x := by
  let W : ℝ → ℝ := fun t ↦ deriv h t * φ t - h t * deriv φ t
  have hh1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hh2 : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ2 : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have hW_deriv : ∀ t : ℝ,
      HasDerivAt W (h t * ODE.schrodingerOp U φ t - ODE.schrodingerOp U h t * φ t) t := by
    intro t
    have hd1 := (hh2 t).hasDerivAt.mul (hφ1 t).hasDerivAt
    have hd2 := (hh1 t).hasDerivAt.mul (hφ2 t).hasDerivAt
    refine (hd1.sub hd2).congr_deriv ?_
    rw [ODE.schrodingerOp_def, ODE.schrodingerOp_def]
    ring
  have hh_van : ∀ x : ℝ, R < |x| → h x = 0 ∧ deriv h x = 0 ∧ deriv (deriv h) x = 0 := by
    intro x hx
    have hUset : {s : ℝ | R < |s|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    have hev0 : h =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hUset fun s hs ↦ hh_supp s hs.le
    have h0fn : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
    refine ⟨hh_supp x hx.le, ?_, ?_⟩
    · rw [hev0.deriv_eq, h0fn, deriv_const']
    · rw [hev0.deriv.deriv_eq, h0fn, deriv_const', deriv_const']
  let B : ℝ := R + 1
  have hW_B : W (-B) = 0 ∧ W B = 0 := by
    have h1 := hh_van (-B) (by rw [abs_of_nonpos (by linarith)]; linarith)
    have h2 := hh_van B (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp [W, h1.1, h1.2.1, h2.1, h2.2.1]
  have hc1 := hh.continuous
  have hc2 : Continuous (deriv (deriv h)) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hh).2.2.continuous_deriv (by norm_num)
  have hp1 := hφ.continuous
  have hp2 := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2.continuous
  have hcont_d :
      Continuous (fun t : ℝ ↦ h t * ODE.schrodingerOp U φ t - ODE.schrodingerOp U h t * φ t) := by
    have hfn : (fun t : ℝ ↦ h t * ODE.schrodingerOp U φ t - ODE.schrodingerOp U h t * φ t) =
        fun t ↦ deriv (deriv h) t * φ t - h t * deriv (deriv φ) t := _root_.funext fun t ↦ by
      rw [ODE.schrodingerOp_def, ODE.schrodingerOp_def]; ring
    rw [hfn]
    fun_prop
  have hint_0 :
      ∫ t in (-B)..B, (h t * ODE.schrodingerOp U φ t - ODE.schrodingerOp U h t * φ t) = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hW_deriv t)
      (hcont_d.intervalIntegrable (-B) B)
    rw [hftc, hW_B.1, hW_B.2, sub_self]
  have hnotIoc : ∀ x : ℝ, x ∉ Ioc (-B) B → R < |x| := by
    intro x hx
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hlt | hgt
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have h1 : ∫ x : ℝ, ODE.schrodingerOp U h x * φ x =
      ∫ x in (-B)..B, ODE.schrodingerOp U h x * φ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hv := hh_van x (hnotIoc x hx)
    rw [ODE.schrodingerOp_def, hv.1, hv.2.2]
    ring
  have h2 : ∫ x : ℝ, h x * ODE.schrodingerOp U φ x =
      ∫ x in (-B)..B, h x * ODE.schrodingerOp U φ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    have hv := hh_van x (hnotIoc x hx)
    rw [hv.1, zero_mul]
  have hc_hLφ : Continuous (fun t ↦ h t * ODE.schrodingerOp U φ t) := by
    simp_rw [ODE.schrodingerOp_def]
    fun_prop
  have hc_Lhφ : Continuous (fun t ↦ ODE.schrodingerOp U h t * φ t) := by
    simp_rw [ODE.schrodingerOp_def]
    fun_prop
  rw [h1, h2]
  have hsub :
      (∫ x in (-B)..B, h x * ODE.schrodingerOp U φ x) -
        (∫ x in (-B)..B, ODE.schrodingerOp U h x * φ x) = 0 := by
    rw [← intervalIntegral.integral_sub (hc_hLφ.intervalIntegrable (-B) B)
      (hc_Lhφ.intervalIntegrable (-B) B)]
    exact hint_0
  exact (sub_eq_zero.mp hsub).symm

private lemma continuous_darbouxPotential_denomPolyR {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    Continuous (ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
      (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)) := by
  let H := exceptionalHermiteDenomPolyR lam
  have hH_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ H.eval t) := by
    rw [show (fun t : ℝ ↦ H.eval t) =
        fun t ↦ ∑ i ∈ Finset.range (H.natDegree + 1), H.coeff i * t ^ i from
      _root_.funext fun t ↦ H.eval_eq_sum_range t]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
  have hdH : deriv (fun t : ℝ ↦ H.eval t) = fun t ↦ H.derivative.eval t :=
    _root_.funext fun t ↦ (H.hasDerivAt t).deriv
  have hddH : deriv (deriv (fun t : ℝ ↦ H.eval t)) = fun t ↦ H.derivative.derivative.eval t := by
    rw [hdH]
    exact _root_.funext fun t ↦ (H.derivative.hasDerivAt t).deriv
  have heq : ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ)) (fun t ↦ H.eval t) =
      fun x ↦ x ^ 2 + 2 * (lam.length : ℝ) -
        2 * ((H.derivative.derivative.eval x * H.eval x - (H.derivative.eval x) ^ 2) /
          (H.eval x) ^ 2) := by
    ext x
    rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs (hH_cd.contDiffAt.of_le le_top) (hH x),
      hddH, hdH]
  rw [heq]
  have hc0 : Continuous (fun x : ℝ ↦ H.eval x) := H.continuous
  have hc1 : Continuous (fun x : ℝ ↦ H.derivative.eval x) := H.derivative.continuous
  have hc2 : Continuous (fun x : ℝ ↦ H.derivative.derivative.eval x) :=
    H.derivative.derivative.continuous
  exact ((continuous_pow 2).add continuous_const).sub
    (continuous_const.mul (((hc2.mul hc0).sub (hc1.pow 2)).div (hc0.pow 2)
      (fun x ↦ pow_ne_zero 2 (hH x))))

private lemma hasCompactSupport_of_vanish_outside {f : ℝ → ℝ} {R : ℝ}
    (hf_supp : ∀ x : ℝ, R ≤ |x| → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
    fun x hx ↦ ?_
  have hlt : |x| < R := by
    by_contra hle
    exact hx (hf_supp x (not_lt.mp hle))
  obtain ⟨h1, h2⟩ := abs_lt.mp hlt
  exact ⟨h1.le, h2.le⟩

private lemma memLp_two_of_contDiff_supp {f : ℝ → ℝ} {R : ℝ}
    (hf : ContDiff ℝ 2 f) (hf_supp : ∀ x : ℝ, R ≤ |x| → f x = 0) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).mpr ?_
  exact (hf.continuous.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_outside (R := R) fun x hx ↦ by simp [hf_supp x hx])

private lemma memLp_two_of_continuous_supp {f : ℝ → ℝ} {R : ℝ}
    (hf : Continuous f) (hf_supp : ∀ x : ℝ, R ≤ |x| → f x = 0) : MemLp f 2 volume := by
  refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
  exact (hf.pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_outside (R := R) fun x hx ↦ by simp [hf_supp x hx])

private lemma integral_sq_pos_on_Icc {lam : List ℕ} (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) {m₀ : ℕ}
    (hm₀ : m₀ ∉ Set.range (partitionSeedDeg lam)) {u v : ℝ} (huv : u < v) :
    0 < ∫ x in u..v, exceptionalHermiteEigen lam m₀ x ^ 2 := by
  let P := exceptionalHermitePolyBySeedR lam m₀
  let φ := exceptionalHermiteEigen lam m₀
  have hP_ne : P ≠ 0 := exceptionalHermitePolyBySeedR_ne_zero hlam hm₀
  have hinf : (Set.Ioo u v \ (P.roots.toFinset : Set ℝ)).Infinite :=
    (Set.Ioo_infinite huv).sdiff P.roots.toFinset.finite_toSet
  obtain ⟨x₀, hx₀_ioo, hx₀_not⟩ := hinf.nonempty
  have hx₀_root : P.eval x₀ ≠ 0 := by
    intro hr
    exact hx₀_not (Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hr))
  have hφ_ne : φ x₀ ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 ?_
    simp only [φ, exceptionalHermiteEigen_def]
    exact div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hx₀_root) (hH x₀)
  have hcont : Continuous (fun x : ℝ ↦ φ x ^ 2) :=
    (contDiff_exceptionalHermiteEigen hH m₀).continuous.pow 2
  have hopen : IsOpen (Function.support (fun x : ℝ ↦ φ x ^ 2) ∩ Ioo u v) :=
    (isOpen_ne_fun hcont continuous_const).inter isOpen_Ioo
  have hpos : 0 < volume (Function.support (fun x : ℝ ↦ φ x ^ 2) ∩ Ioo u v) :=
    hopen.measure_pos volume ⟨x₀, hφ_ne, hx₀_ioo⟩
  refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (hcont.intervalIntegrable u v)).mpr
    ⟨huv, hpos.trans_le (measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Ioc_self))⟩

private lemma tendsto_setIntegral_Iic_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Iic (-R + 1), f x) atTop (𝓝 0) := by
  have heq : (fun R : ℝ ↦ ∫ x in Set.Iic (-R + 1), f x) =
      fun R : ℝ ↦ ∫ x : ℝ, (Set.Iic (-R + 1)).indicator f x :=
    _root_.funext fun R ↦ (MeasureTheory.integral_indicator measurableSet_Iic).symm
  rw [heq]
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (ι := ℝ) (l := atTop) (F := fun R x ↦ (Set.Iic (-R + 1)).indicator f x) (f := fun _ ↦ (0 : ℝ))
    (bound := fun x ↦ ‖f x‖)
    (Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
    hf.norm
    (Eventually.of_forall fun x ↦ ?_)
  · simpa using hlim
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 - x)] with R hR
    have hnot : x ∉ Set.Iic (-R + 1) := by simp only [Set.mem_Iic, not_le]; linarith
    simp [hnot]

private lemma tendsto_setIntegral_Ici_zero {f : ℝ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun R : ℝ ↦ ∫ x in Set.Ici (R - 1), f x) atTop (𝓝 0) := by
  have heq : (fun R : ℝ ↦ ∫ x in Set.Ici (R - 1), f x) =
      fun R : ℝ ↦ ∫ x : ℝ, (Set.Ici (R - 1)).indicator f x :=
    _root_.funext fun R ↦ (MeasureTheory.integral_indicator measurableSet_Ici).symm
  rw [heq]
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (ι := ℝ) (l := atTop) (F := fun R x ↦ (Set.Ici (R - 1)).indicator f x) (f := fun _ ↦ (0 : ℝ))
    (bound := fun x ↦ ‖f x‖)
    (Eventually.of_forall fun R ↦ hf.aestronglyMeasurable.indicator measurableSet_Ici)
    (Eventually.of_forall fun R ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self f x)
    hf.norm
    (Eventually.of_forall fun x ↦ ?_)
  · simpa using hlim
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (x + 1)] with R hR
    have hnot : x ∉ Set.Ici (R - 1) := by simp only [Set.mem_Ici, not_le]; linarith
    simp [hnot]

private lemma integral_deriv_nodalBump_split {a₀ a₁ b₀ b₁ : ℝ} {φ : ℝ → ℝ}
    (ha : a₀ < a₁) (hab : a₁ ≤ b₀) (hb : b₀ < b₁) (hφ : Continuous φ) :
    ∫ x : ℝ, (deriv (nodalBump a₀ a₁ b₀ b₁) x * φ x) ^ 2 =
      (∫ x in a₀..a₁, (deriv (nodalBump a₀ a₁ b₀ b₁) x * φ x) ^ 2) +
        (∫ x in b₀..b₁, (deriv (nodalBump a₀ a₁ b₀ b₁) x * φ x) ^ 2) := by
  let g := nodalBump a₀ a₁ b₀ b₁
  let f : ℝ → ℝ := fun x ↦ (deriv g x * φ x) ^ 2
  have hg' : Continuous (deriv g) :=
    (contDiff_nodalBump (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)).continuous_deriv (by norm_num)
  have hf_cont : Continuous f := (hg'.mul hφ).pow 2
  have hab_full : a₀ ≤ b₁ := by linarith
  have hfull : ∫ x : ℝ, f x = ∫ x in a₀..b₁, f x := by
    rw [intervalIntegral.integral_of_le hab_full]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx1 | hx2
    · simp [f, g, deriv_nodalBump_eq_zero_of_le ha hab hb hx1]
    · simp [f, g, deriv_nodalBump_eq_zero_of_ge ha hab hb hx2.le]
  have hadj1 : (∫ x in a₀..a₁, f x) + (∫ x in a₁..b₁, f x) = ∫ x in a₀..b₁, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable a₀ a₁) (hf_cont.intervalIntegrable a₁ b₁)
  have hadj2 : (∫ x in a₁..b₀, f x) + (∫ x in b₀..b₁, f x) = ∫ x in a₁..b₁, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable a₁ b₀) (hf_cont.intervalIntegrable b₀ b₁)
  have hmid : ∫ x in a₁..b₀, f x = 0 := by
    have h0 : ∫ x in a₁..b₀, f x = ∫ _ in a₁..b₀, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hab] at hx
        simp [f, g, deriv_nodalBump_eq_zero_of_mid ha hb hx.1 hx.2]
    rw [h0, intervalIntegral.integral_zero]
  rw [hfull, ← hadj1, ← hadj2, hmid, zero_add]

private lemma integral_deriv_nodalBump_zero_ramp_left {z₀ δ b₀ b₁ M₁ : ℝ} {φ : ℝ → ℝ}
    (hδ : 0 < δ) (hab : z₀ + δ ≤ b₀) (hb : b₀ < b₁)
    (hφ : ContDiff ℝ ∞ φ) (hz₀ : φ z₀ = 0)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x ∈ Icc z₀ (z₀ + δ), |deriv φ x| ≤ M₁) :
    ∫ x in z₀..(z₀ + δ), (deriv (nodalBump z₀ (z₀ + δ) b₀ b₁) x * φ x) ^ 2 ≤ 4 * M₁ ^ 2 * δ := by
  let g := nodalBump z₀ (z₀ + δ) b₀ b₁
  have ha : z₀ < z₀ + δ := by linarith
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hg' : Continuous (deriv g) :=
    (contDiff_nodalBump (a₀ := z₀) (a₁ := z₀ + δ) (b₀ := b₀) (b₁ := b₁)).continuous_deriv
      (by norm_num)
  have hf_cont : Continuous (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) := (hg'.mul hφ.continuous).pow 2
  have hpt : ∀ x ∈ Icc z₀ (z₀ + δ), (deriv g x * φ x) ^ 2 ≤ 4 * M₁ ^ 2 := by
    intro x hx
    have hdg : |deriv g x| ≤ 2 / δ := by
      have h1 := abs_deriv_nodalBump_le_left ha hab hb (hx.2.trans hab)
      simpa only [add_sub_cancel_left] using h1
    have hmv := (convex_Icc z₀ (z₀ + δ)).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hφ1 y) (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₁ y hy)
      (left_mem_Icc.mpr ha.le) hx
    rw [hz₀, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hφx : |φ x| ≤ M₁ * δ := hmv.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]) hM₁_nn)
    have hmul : |deriv g x * φ x| ≤ 2 * M₁ := by
      calc |deriv g x * φ x| = |deriv g x| * |φ x| := abs_mul _ _
        _ ≤ (2 / δ) * (M₁ * δ) := mul_le_mul hdg hφx (abs_nonneg _) (div_nonneg zero_le_two hδ.le)
        _ = 2 * M₁ := by field_simp [hδ.ne']
    calc (deriv g x * φ x) ^ 2 = |deriv g x * φ x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * M₁) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hmul
      _ = 4 * M₁ ^ 2 := by ring
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha.le
    (hf_cont.intervalIntegrable z₀ (z₀ + δ))
    (intervalIntegrable_const) hpt
  simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm,
    mul_assoc, mul_left_comm] using hmono

private lemma integral_deriv_nodalBump_zero_ramp_right {a₀ a₁ z₁ δ M₁ : ℝ} {φ : ℝ → ℝ}
    (ha : a₀ < a₁) (hab : a₁ ≤ z₁ - δ) (hδ : 0 < δ)
    (hφ : ContDiff ℝ ∞ φ) (hz₁ : φ z₁ = 0)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x ∈ Icc (z₁ - δ) z₁, |deriv φ x| ≤ M₁) :
    ∫ x in (z₁ - δ)..z₁, (deriv (nodalBump a₀ a₁ (z₁ - δ) z₁) x * φ x) ^ 2 ≤ 4 * M₁ ^ 2 * δ := by
  let g := nodalBump a₀ a₁ (z₁ - δ) z₁
  have hb : z₁ - δ < z₁ := by linarith
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hg' : Continuous (deriv g) :=
    (contDiff_nodalBump (a₀ := a₀) (a₁ := a₁) (b₀ := z₁ - δ) (b₁ := z₁)).continuous_deriv
      (by norm_num)
  have hf_cont : Continuous (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) := (hg'.mul hφ.continuous).pow 2
  have hpt : ∀ x ∈ Icc (z₁ - δ) z₁, (deriv g x * φ x) ^ 2 ≤ 4 * M₁ ^ 2 := by
    intro x hx
    have hdg : |deriv g x| ≤ 2 / δ := by
      have h1 := abs_deriv_nodalBump_le_right ha hab hb (hab.trans hx.1)
      simpa only [sub_sub_cancel] using h1
    have hmv := (convex_Icc (z₁ - δ) z₁).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hφ1 y) (fun y hy ↦ by simpa [Real.norm_eq_abs] using hM₁ y hy)
      (right_mem_Icc.mpr hb.le) hx
    rw [hz₁, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hφx : |φ x| ≤ M₁ * δ := hmv.trans (mul_le_mul_of_nonneg_left
      (by rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]; linarith [hx.1]) hM₁_nn)
    have hmul : |deriv g x * φ x| ≤ 2 * M₁ := by
      calc |deriv g x * φ x| = |deriv g x| * |φ x| := abs_mul _ _
        _ ≤ (2 / δ) * (M₁ * δ) := mul_le_mul hdg hφx (abs_nonneg _) (div_nonneg zero_le_two hδ.le)
        _ = 2 * M₁ := by field_simp [hδ.ne']
    calc (deriv g x * φ x) ^ 2 = |deriv g x * φ x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * M₁) ^ 2 := by
        rw [sq, sq]
        exact mul_self_le_mul_self (abs_nonneg _) hmul
      _ = 4 * M₁ ^ 2 := by ring
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hb.le
    (hf_cont.intervalIntegrable (z₁ - δ) z₁)
    (intervalIntegrable_const) hpt
  simpa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, mul_comm,
    mul_assoc, mul_left_comm] using hmono

private lemma integral_deriv_nodalBump_tail_left {R b₀ b₁ : ℝ} {φ : ℝ → ℝ}
    (hab : -R + 1 ≤ b₀) (hb : b₀ < b₁) (hφ : Continuous φ)
    (hφ2 : Integrable (fun x : ℝ ↦ φ x ^ 2) volume) :
    ∫ x in (-R)..(-R + 1), (deriv (nodalBump (-R) (-R + 1) b₀ b₁) x * φ x) ^ 2 ≤
      4 * ∫ x in Set.Iic (-R + 1), φ x ^ 2 := by
  let g := nodalBump (-R) (-R + 1) b₀ b₁
  have ha : -R < -R + 1 := by linarith
  have hg' : Continuous (deriv g) :=
    (contDiff_nodalBump (a₀ := -R) (a₁ := -R + 1) (b₀ := b₀) (b₁ := b₁)).continuous_deriv
      (by norm_num)
  have hf_cont : Continuous (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) := (hg'.mul hφ).pow 2
  have hpt : ∀ x ∈ Icc (-R) (-R + 1), (deriv g x * φ x) ^ 2 ≤ 4 * φ x ^ 2 := by
    intro x hx
    have hdg : |deriv g x| ≤ 2 := by
      have h1 := abs_deriv_nodalBump_le_left ha hab hb (hx.2.trans hab)
      simpa only [show (-R + 1) - (-R) = (1 : ℝ) by ring, div_one] using h1
    have hsq : (deriv g x) ^ 2 ≤ 4 := by
      calc (deriv g x) ^ 2 = |deriv g x| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hdg
        _ = 4 := by norm_num
    calc (deriv g x * φ x) ^ 2 = (deriv g x) ^ 2 * φ x ^ 2 := by ring
      _ ≤ 4 * φ x ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h4φ : Continuous (fun x : ℝ ↦ 4 * φ x ^ 2) := continuous_const.mul (hφ.pow 2)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ha.le
    (hf_cont.intervalIntegrable (-R) (-R + 1)) (h4φ.intervalIntegrable (-R) (-R + 1)) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have htail :
      ∫ x in (-R)..(-R + 1), φ x ^ 2 ≤ ∫ x in Set.Iic (-R + 1), φ x ^ 2 := by
    rw [intervalIntegral.integral_of_le ha.le]
    exact setIntegral_mono_set hφ2.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ Set.Ioc_subset_Iic_self hx)
  exact hmono.trans (mul_le_mul_of_nonneg_left htail (by norm_num))

private lemma integral_deriv_nodalBump_tail_right {a₀ a₁ R : ℝ} {φ : ℝ → ℝ}
    (ha : a₀ < a₁) (hab : a₁ ≤ R - 1) (hφ : Continuous φ)
    (hφ2 : Integrable (fun x : ℝ ↦ φ x ^ 2) volume) :
    ∫ x in (R - 1)..R, (deriv (nodalBump a₀ a₁ (R - 1) R) x * φ x) ^ 2 ≤
      4 * ∫ x in Set.Ici (R - 1), φ x ^ 2 := by
  let g := nodalBump a₀ a₁ (R - 1) R
  have hb : R - 1 < R := by linarith
  have hg' : Continuous (deriv g) :=
    (contDiff_nodalBump (a₀ := a₀) (a₁ := a₁) (b₀ := R - 1) (b₁ := R)).continuous_deriv
      (by norm_num)
  have hf_cont : Continuous (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) := (hg'.mul hφ).pow 2
  have hpt : ∀ x ∈ Icc (R - 1) R, (deriv g x * φ x) ^ 2 ≤ 4 * φ x ^ 2 := by
    intro x hx
    have hdg : |deriv g x| ≤ 2 := by
      have h1 := abs_deriv_nodalBump_le_right ha hab hb (hab.trans hx.1)
      simpa only [show R - (R - 1) = (1 : ℝ) by ring, div_one] using h1
    have hsq : (deriv g x) ^ 2 ≤ 4 := by
      calc (deriv g x) ^ 2 = |deriv g x| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by rw [sq, sq]; exact mul_self_le_mul_self (abs_nonneg _) hdg
        _ = 4 := by norm_num
    calc (deriv g x * φ x) ^ 2 = (deriv g x) ^ 2 * φ x ^ 2 := by ring
      _ ≤ 4 * φ x ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have h4φ : Continuous (fun x : ℝ ↦ 4 * φ x ^ 2) := continuous_const.mul (hφ.pow 2)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hb.le
    (hf_cont.intervalIntegrable (R - 1) R) (h4φ.intervalIntegrable (R - 1) R) hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  have htail : ∫ x in (R - 1)..R, φ x ^ 2 ≤ ∫ x in Set.Ici (R - 1), φ x ^ 2 := by
    rw [intervalIntegral.integral_of_le hb.le]
    exact setIntegral_mono_set hφ2.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun _ hx ↦ le_of_lt hx.1)
  exact hmono.trans (mul_le_mul_of_nonneg_left htail (by norm_num))

private lemma sum_sq_eq_of_pairwise_zero {N : ℕ} {c u : Fin N → ℝ}
    (hdisj : ∀ j k : Fin N, j ≠ k → u j * u k = 0) :
    (∑ j : Fin N, c j * u j) ^ 2 = ∑ j : Fin N, c j ^ 2 * u j ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · ring
  · intro k _ hne
    have h0 : u j * u k = 0 := hdisj j k hne.symm
    calc (c j * u j) * (c k * u k) = (c j * c k) * (u j * u k) := by ring
      _ = 0 := by rw [h0, mul_zero]
  · simp

/-- **Courant nodal-domain upper bound** for non-seed exceptional Hermite eigenfunctions:
every finite set `S : Finset ℝ` of zeros of `exceptionalHermiteEigen lam m₀` (with decreasing
`lam`, nonvanishing `H_λ^ℝ`, and `m₀ ∉ Set.range (partitionSeedDeg lam)`) has cardinality at most
`#{k < m₀ | k ∉ Set.range (partitionSeedDeg lam)}`. -/
theorem exceptionalHermiteEigen_nodal_card_le {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {m₀ : ℕ} (hm₀ : m₀ ∉ Set.range (partitionSeedDeg lam))
    {S : Finset ℝ} (hS : ∀ z ∈ S, exceptionalHermiteEigen lam m₀ z = 0) :
    S.card ≤ ((Finset.range m₀).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))).card := by
  classical
  let φ : ℝ → ℝ := exceptionalHermiteEigen lam m₀
  let K : ℕ := ((Finset.range m₀).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))).card
  by_contra hlt
  have hle : K + 1 ≤ S.card := Nat.lt_of_not_ge hlt
  obtain ⟨Z, hZS, hZcard⟩ := Finset.exists_subset_card_eq hle
  let z : Fin (K + 1) → ℝ := fun i ↦ Z.orderEmbOfFin hZcard i
  have hz_strict : StrictMono z := (Z.orderEmbOfFin hZcard).strictMono
  have hz_mono : Monotone z := hz_strict.monotone
  have hz_zero : ∀ i : Fin (K + 1), φ (z i) = 0 := fun i ↦
    hS _ (hZS (Finset.orderEmbOfFin_mem Z hZcard i))
  let zLast : ℝ := z ⟨K, Nat.lt_succ_self K⟩
  let u : Fin (K + 2) → ℝ := fun j ↦
    if h0 : j.val = 0 then z 0 - 2
    else if hK : j.val = K + 1 then zLast + 1
    else (2 * z ⟨j.val - 1, by omega⟩ + z ⟨j.val, by omega⟩) / 3
  let v : Fin (K + 2) → ℝ := fun j ↦
    if h0 : j.val = 0 then z 0 - 1
    else if hK : j.val = K + 1 then zLast + 2
    else (z ⟨j.val - 1, by omega⟩ + 2 * z ⟨j.val, by omega⟩) / 3
  have huv : ∀ j : Fin (K + 2), u j < v j := fun j ↦ by
    dsimp only [u, v]
    split_ifs with h0 hK
    · linarith
    · linarith
    · have hltz : z ⟨j.val - 1, by omega⟩ < z ⟨j.val, by omega⟩ :=
        hz_strict (Fin.mk_lt_mk.mpr (by omega))
      linarith
  let c_int : Fin (K + 2) → ℝ := fun j ↦ ∫ x in (u j)..(v j), φ x ^ 2
  have hc_pos : ∀ j : Fin (K + 2), 0 < c_int j :=
    fun j ↦ integral_sq_pos_on_Icc hlam hH hm₀ (huv j)
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c_int
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hc_pos j
  have hc_min_le : ∀ j : Fin (K + 2), c_min ≤ c_int j :=
    fun j ↦ Finset.inf'_le c_int (Finset.mem_univ j)
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_exceptionalHermiteEigen hH m₀
  have hφ_mem : MemLp φ 2 volume := memLp_two_exceptionalHermiteEigen hH m₀
  have hφ2_int : Integrable (fun x : ℝ ↦ φ x ^ 2) volume := hφ_mem.integrable_sq
  let R_base : ℝ := max (max (|z 0| + 3) (|zLast| + 3)) 1
  have hlim_L : Tendsto (fun R : ℝ ↦ 4 * ∫ x in Set.Iic (-R + 1), φ x ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_Iic_zero hφ2_int).const_mul 4
  have hlim_R : Tendsto (fun R : ℝ ↦ 4 * ∫ x in Set.Ici (R - 1), φ x ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_Ici_zero hφ2_int).const_mul 4
  obtain ⟨R, hR_ge, hR_left, hR_right⟩ :=
    ((eventually_ge_atTop R_base).and
      ((hlim_L.eventually (gt_mem_nhds (show 0 < c_min / 3 by linarith))).and
        (hlim_R.eventually (gt_mem_nhds (show 0 < c_min / 3 by linarith))))).exists
  have hR_pos : 0 < R := by
    have : 1 ≤ R := (le_max_right _ _).trans hR_ge
    linarith
  have hR_z0 : |z 0| + 3 ≤ R :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hR_ge
  have hR_zLast : |zLast| + 3 ≤ R :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hR_ge
  have hz0_ge : -R ≤ z 0 := by linarith [neg_le_abs (z 0)]
  have hzLast_le : zLast ≤ R := by linarith [le_abs_self zLast]
  have hdφ_cont : Continuous (deriv φ) := (contDiff_infty_iff_deriv.mp hφ_cd).2.continuous
  obtain ⟨C₀, hC₀⟩ :=
    (isCompact_Icc (a := z 0 - 1) (b := zLast + 1)).exists_bound_of_continuousOn
      hdφ_cont.continuousOn
  let M₁ : ℝ := max C₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hM₁_bd : ∀ x ∈ Icc (z 0 - 1) (zLast + 1), |deriv φ x| ≤ M₁ := by
    intro x hx
    have h1 : |deriv φ x| ≤ C₀ := by simpa [Real.norm_eq_abs] using hC₀ x hx
    exact h1.trans (le_max_left _ _)
  let gaps : Finset ℝ :=
    insert 1 (Finset.image (fun i : Fin K ↦ z i.succ - z i.castSucc) Finset.univ)
  have hg_pos : ∀ g ∈ gaps, 0 < g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | him
    · exact zero_lt_one
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp him
      exact sub_pos.mpr (hz_strict i.castSucc_lt_succ)
  let gap₀ : ℝ := gaps.inf' (Finset.insert_nonempty _ _) id
  have hgap₀_pos : 0 < gap₀ := (Finset.lt_inf'_iff (Finset.insert_nonempty _ _)).mpr hg_pos
  have hgap₀_le_one : gap₀ ≤ 1 := Finset.inf'_le id (Finset.mem_insert_self 1 _)
  have hgap₀_le : ∀ i : Fin K, gap₀ ≤ z i.succ - z i.castSucc := fun i ↦
    Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  let δ : ℝ := min (gap₀ / 4) (c_min / (24 * (M₁ ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hc_min_pos (by positivity))
  have hδ_le_quarter : δ ≤ 1 / 4 := (min_le_left _ _).trans (by linarith)
  have hδ_mul_lt : 4 * M₁ ^ 2 * δ < c_min / 3 := by
    have h1 : δ ≤ c_min / (24 * (M₁ ^ 2 + 1)) := min_le_right _ _
    have h2 : 4 * M₁ ^ 2 * δ ≤ 4 * (M₁ ^ 2 + 1) * (c_min / (24 * (M₁ ^ 2 + 1))) := by
      have hm : 4 * M₁ ^ 2 ≤ 4 * (M₁ ^ 2 + 1) := by linarith
      exact mul_le_mul hm h1 hδ_pos.le (by positivity)
    have h3 : 4 * (M₁ ^ 2 + 1) * (c_min / (24 * (M₁ ^ 2 + 1))) = c_min / 6 := by
      have hne : M₁ ^ 2 + 1 ≠ 0 := by positivity
      field_simp [hne]; norm_num
    linarith
  let a₀ : Fin (K + 2) → ℝ := fun j ↦
    if h0 : j.val = 0 then -R else z ⟨j.val - 1, by omega⟩
  let a₁ : Fin (K + 2) → ℝ := fun j ↦
    if h0 : j.val = 0 then -R + 1 else z ⟨j.val - 1, by omega⟩ + δ
  let b₀ : Fin (K + 2) → ℝ := fun j ↦
    if hK : j.val = K + 1 then R - 1 else z ⟨j.val, by omega⟩ - δ
  let b₁ : Fin (K + 2) → ℝ := fun j ↦
    if hK : j.val = K + 1 then R else z ⟨j.val, by omega⟩
  have hbounds : ∀ j : Fin (K + 2),
      a₀ j < a₁ j ∧ a₁ j ≤ u j ∧ u j < v j ∧ v j ≤ b₀ j ∧ b₀ j < b₁ j := by
    intro j
    by_cases h0 : j.val = 0
    · have hK : j.val ≠ K + 1 := by omega
      have hj0 : (⟨j.val, by omega⟩ : Fin (K + 1)) = 0 := Fin.ext h0
      dsimp only [a₀, a₁, b₀, b₁, u, v]
      simp only [dite_eq_left h0, dite_eq_right hK]
      rw [hj0]
      have hz0_abs : -z 0 ≤ |z 0| := neg_le_abs (z 0)
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hK : j.val = K + 1
      · have hjK : (⟨j.val - 1, by omega⟩ : Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ :=
          Fin.ext (by dsimp; omega)
        dsimp only [a₀, a₁, b₀, b₁, u, v]
        simp only [dite_eq_right h0, dite_eq_left hK]
        rw [hjK]
        change zLast < zLast + δ ∧ zLast + δ ≤ zLast + 1 ∧ zLast + 1 < zLast + 2 ∧
          zLast + 2 ≤ R - 1 ∧ R - 1 < R
        have hzL_abs : zLast ≤ |zLast| := le_abs_self zLast
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · dsimp only [a₀, a₁, b₀, b₁, u, v]
        simp only [dite_eq_right h0, dite_eq_right hK]
        let i : Fin K := ⟨j.val - 1, by omega⟩
        have hgap : gap₀ ≤ z i.succ - z i.castSucc := hgap₀_le i
        have hδ_gap : δ ≤ (z ⟨j.val, by omega⟩ - z ⟨j.val - 1, by omega⟩) / 4 := by
          have hi1 : i.castSucc = ⟨j.val - 1, by omega⟩ := Fin.ext rfl
          have hi2 : i.succ = ⟨j.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          rw [← hi1, ← hi2]
          exact (min_le_left _ _).trans (by linarith)
        have hltz : z ⟨j.val - 1, by omega⟩ < z ⟨j.val, by omega⟩ :=
          hz_strict (Fin.mk_lt_mk.mpr (by omega))
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have ha₀_ge : ∀ j : Fin (K + 2), -R ≤ a₀ j := fun j ↦ by
    dsimp only [a₀]
    by_cases h0 : j.val = 0
    · rw [dite_eq_left h0]
    · rw [dite_eq_right h0]
      exact hz0_ge.trans (hz_mono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
  have hb₁_le : ∀ j : Fin (K + 2), b₁ j ≤ R := fun j ↦ by
    dsimp only [b₁]
    by_cases hK : j.val = K + 1
    · rw [dite_eq_left hK]
    · rw [dite_eq_right hK]
      exact (hz_mono (Fin.mk_le_mk.mpr (by omega : j.val ≤ K))).trans hzLast_le
  have hsep : ∀ j k : Fin (K + 2), j < k → b₁ j ≤ a₀ k := fun j k hjk ↦ by
    have hjK : j.val ≠ K + 1 := by omega
    have hk0 : k.val ≠ 0 := by omega
    dsimp only [b₁, a₀]
    rw [dite_eq_right hjK, dite_eq_right hk0]
    exact hz_mono (Fin.mk_le_mk.mpr (by omega))
  let g_fn : Fin (K + 2) → ℝ → ℝ := fun j ↦ nodalBump (a₀ j) (a₁ j) (b₀ j) (b₁ j)
  let ψ : Fin (K + 2) → ℝ → ℝ := fun j x ↦ g_fn j x * φ x
  have hg_cd : ∀ j : Fin (K + 2), ContDiff ℝ 2 (g_fn j) := fun _ ↦ contDiff_nodalBump
  have hg_supp : ∀ (j : Fin (K + 2)) (x : ℝ), R ≤ |x| → g_fn j x = 0 := fun j x hx ↦ by
    rcases le_total x 0 with hx0 | hx0
    · have hxle : x ≤ -R := by rw [abs_of_nonpos hx0] at hx; linarith
      exact nodalBump_eq_zero_of_le (hbounds j).1 (hxle.trans (ha₀_ge j))
    · have hxge : R ≤ x := by rw [abs_of_nonneg hx0] at hx; exact hx
      exact nodalBump_eq_zero_of_ge (hbounds j).2.2.2.2 ((hb₁_le j).trans hxge)
  have hg_disj : ∀ j k : Fin (K + 2), j ≠ k → ∀ x : ℝ,
      g_fn j x * g_fn k x = 0 ∧ deriv (g_fn j) x * deriv (g_fn k) x = 0 := by
    suffices hlt : ∀ j k : Fin (K + 2), j < k → ∀ x : ℝ,
        g_fn j x * g_fn k x = 0 ∧ deriv (g_fn j) x * deriv (g_fn k) x = 0 by
      intro j k hne x
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hlt j k h1 x
      · obtain ⟨hg0, hd0⟩ := hlt k j h2 x
        exact ⟨by rw [mul_comm, hg0], by rw [mul_comm, hd0]⟩
    intro j k hjk x
    have hbj := hbounds j
    have hbk := hbounds k
    have hab := hsep j k hjk
    rcases le_or_gt x (a₀ k) with hxle | hxgt
    · have hk0 := nodalBump_eq_zero_of_le (b₀ := b₀ k) (b₁ := b₁ k) hbk.1 hxle
      have hdk0 := deriv_nodalBump_eq_zero_of_le hbk.1
        (hbk.2.1.trans (hbk.2.2.1.le.trans hbk.2.2.2.1)) hbk.2.2.2.2 hxle
      simp [g_fn, hk0, hdk0]
    · have hxge : b₁ j ≤ x := hab.trans hxgt.le
      have hj0 := nodalBump_eq_zero_of_ge (a₀ := a₀ j) (a₁ := a₁ j) hbj.2.2.2.2 hxge
      have hdj0 := deriv_nodalBump_eq_zero_of_ge hbj.1
        (hbj.2.1.trans (hbj.2.2.1.le.trans hbj.2.2.2.1)) hbj.2.2.2.2 hxge
      simp [g_fn, hj0, hdj0]
  have hψ_cd : ∀ j : Fin (K + 2), ContDiff ℝ 2 (ψ j) :=
    fun j ↦ (hg_cd j).mul (hφ_cd.of_le (by norm_num))
  have hψ_supp : ∀ (j : Fin (K + 2)) (x : ℝ), R ≤ |x| → ψ j x = 0 :=
    fun j x hx ↦ by simp [ψ, hg_supp j x hx]
  have hψ_mem : ∀ j : Fin (K + 2), MemLp (ψ j) 2 volume :=
    fun j ↦ memLp_two_of_contDiff_supp (hψ_cd j) (hψ_supp j)
  have hψ_norm_ge : ∀ j : Fin (K + 2), c_min ≤ ∫ x : ℝ, ψ j x ^ 2 := by
    intro j
    have hb := hbounds j
    have h1 : c_int j = ∫ x in Ioc (u j) (v j), ψ j x ^ 2 := by
      dsimp only [c_int]
      rw [intervalIntegral.integral_of_le hb.2.2.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      have hmem : nodalBump (a₀ j) (a₁ j) (b₀ j) (b₁ j) x = 1 :=
        nodalBump_eq_one_of_mem hb.1 hb.2.2.2.2 (hb.2.1.trans hx.1.le) (hx.2.trans hb.2.2.2.1)
      simp [ψ, g_fn, hmem]
    have h2 : ∫ x in Ioc (u j) (v j), ψ j x ^ 2 ≤ ∫ x : ℝ, ψ j x ^ 2 :=
      setIntegral_le_integral (hψ_mem j).integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
    exact (hc_min_le j).trans (h1.le.trans h2)
  have hg'_lt : ∀ j : Fin (K + 2),
      ∫ x : ℝ, (deriv (g_fn j) x * φ x) ^ 2 < ∫ x : ℝ, ψ j x ^ 2 := by
    intro j
    have hb := hbounds j
    have hsplit := integral_deriv_nodalBump_split hb.1
      (hb.2.1.trans (hb.2.2.1.le.trans hb.2.2.2.1)) hb.2.2.2.2 hφ_cd.continuous
    have hL : ∫ x in (a₀ j)..(a₁ j), (deriv (g_fn j) x * φ x) ^ 2 < c_min / 3 := by
      by_cases h0 : j.val = 0
      · have ha0 : a₀ j = -R := by dsimp only [a₀]; rw [dite_eq_left h0]
        have ha1 : a₁ j = -R + 1 := by dsimp only [a₁]; rw [dite_eq_left h0]
        rw [ha0, ha1]
        have hhab : -R + 1 ≤ b₀ j := ha1 ▸ (hb.2.1.trans (hb.2.2.1.le.trans hb.2.2.2.1))
        have htl := integral_deriv_nodalBump_tail_left hhab hb.2.2.2.2 hφ_cd.continuous hφ2_int
        have hge : (fun x ↦ (deriv (g_fn j) x * φ x) ^ 2) =
            fun x ↦ (deriv (nodalBump (-R) (-R + 1) (b₀ j) (b₁ j)) x * φ x) ^ 2 := by
          simp [g_fn, ha0, ha1]
        rw [hge]
        exact htl.trans_lt hR_left
      · let idx : Fin (K + 1) := ⟨j.val - 1, by omega⟩
        have ha0 : a₀ j = z idx := by dsimp only [a₀]; rw [dite_eq_right h0]
        have ha1 : a₁ j = z idx + δ := by dsimp only [a₁]; rw [dite_eq_right h0]
        rw [ha0, ha1]
        have hhab : z idx + δ ≤ b₀ j := ha1 ▸ (hb.2.1.trans (hb.2.2.1.le.trans hb.2.2.2.1))
        have hge0 : z 0 ≤ z idx := hz_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hleL : z idx ≤ zLast := hz_mono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp idx.isLt))
        have hM : ∀ x ∈ Icc (z idx) (z idx + δ), |deriv φ x| ≤ M₁ := fun x hx ↦
          hM₁_bd x ⟨by linarith [hx.1, hge0], by linarith [hx.2, hleL]⟩
        have hzr := integral_deriv_nodalBump_zero_ramp_left hδ_pos hhab hb.2.2.2.2
          hφ_cd (hz_zero idx) hM₁_nn hM
        have hge : (fun x ↦ (deriv (g_fn j) x * φ x) ^ 2) =
            fun x ↦ (deriv (nodalBump (z idx) (z idx + δ) (b₀ j) (b₁ j)) x * φ x) ^ 2 := by
          simp [g_fn, ha0, ha1]
        rw [hge]
        exact hzr.trans_lt hδ_mul_lt
    have hR : ∫ x in (b₀ j)..(b₁ j), (deriv (g_fn j) x * φ x) ^ 2 < c_min / 3 := by
      by_cases hK : j.val = K + 1
      · have hb0 : b₀ j = R - 1 := by dsimp only [b₀]; rw [dite_eq_left hK]
        have hb1 : b₁ j = R := by dsimp only [b₁]; rw [dite_eq_left hK]
        rw [hb0, hb1]
        have hhab : a₁ j ≤ R - 1 := hb0 ▸ (hb.2.1.trans (hb.2.2.1.le.trans hb.2.2.2.1))
        have htr := integral_deriv_nodalBump_tail_right hb.1 hhab hφ_cd.continuous hφ2_int
        have hge : (fun x ↦ (deriv (g_fn j) x * φ x) ^ 2) =
            fun x ↦ (deriv (nodalBump (a₀ j) (a₁ j) (R - 1) R) x * φ x) ^ 2 := by
          simp [g_fn, hb0, hb1]
        rw [hge]
        exact htr.trans_lt hR_right
      · let idx : Fin (K + 1) := ⟨j.val, by omega⟩
        have hb0 : b₀ j = z idx - δ := by dsimp only [b₀]; rw [dite_eq_right hK]
        have hb1 : b₁ j = z idx := by dsimp only [b₁]; rw [dite_eq_right hK]
        rw [hb0, hb1]
        have hhab : a₁ j ≤ z idx - δ := hb0 ▸ (hb.2.1.trans (hb.2.2.1.le.trans hb.2.2.2.1))
        have hge0 : z 0 ≤ z idx := hz_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hleL : z idx ≤ zLast := hz_mono (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp idx.isLt))
        have hM : ∀ x ∈ Icc (z idx - δ) (z idx), |deriv φ x| ≤ M₁ := fun x hx ↦
          hM₁_bd x ⟨by linarith [hx.1, hge0], by linarith [hx.2, hleL]⟩
        have hzr := integral_deriv_nodalBump_zero_ramp_right hb.1 hhab hδ_pos
          hφ_cd (hz_zero idx) hM₁_nn hM
        have hge : (fun x ↦ (deriv (g_fn j) x * φ x) ^ 2) =
            fun x ↦ (deriv (nodalBump (a₀ j) (a₁ j) (z idx - δ) (z idx)) x * φ x) ^ 2 := by
          simp [g_fn, hb0, hb1]
        rw [hge]
        exact hzr.trans_lt hδ_mul_lt
    have hlt_c : ∫ x : ℝ, (deriv (g_fn j) x * φ x) ^ 2 < c_min := by
      dsimp only [g_fn] at hsplit ⊢
      linarith
    exact hlt_c.trans_le (hψ_norm_ge j)
  let T : Finset ℕ := (Finset.range (m₀ + 1)).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))
  have hT_eq : T = insert m₀ ((Finset.range m₀).filter
      (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))) := by
    dsimp only [T]
    rw [Finset.range_add_one, Finset.filter_insert]
    simp [hm₀]
  have hT_card : T.card = K + 1 := by
    rw [hT_eq, Finset.card_insert_of_notMem]
    simp
  let Lmap : (Fin (K + 2) → ℝ) →ₗ[ℝ] (↥T → ℝ) :=
    { toFun := fun c k ↦ ∑ j : Fin (K + 2), c j * ∫ x : ℝ, ψ j x * exceptionalHermiteEigen lam k.1 x
      map_add' := fun c₁ c₂ ↦ by
        ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext k; simp [smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hdim : Module.finrank ℝ (↥T → ℝ) < Module.finrank ℝ (Fin (K + 2) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe, hT_card]
    omega
  have hker_ne : LinearMap.ker Lmap ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
  let g : ℝ → ℝ := fun x ↦ ∑ j : Fin (K + 2), c j * g_fn j x
  let h : ℝ → ℝ := fun x ↦ g x * φ x
  have hg_comb_cd : ContDiff ℝ 2 g := ContDiff.sum fun j _ ↦ contDiff_const.mul (hg_cd j)
  have hg_comb_supp : ∀ x : ℝ, R ≤ |x| → g x = 0 := fun x hx ↦
    Finset.sum_eq_zero fun j _ ↦ by simp [hg_supp j x hx]
  have hh_cd : ContDiff ℝ 2 h := hg_comb_cd.mul (hφ_cd.of_le (by norm_num))
  have hh_supp : ∀ x : ℝ, R ≤ |x| → h x = 0 := fun x hx ↦ by simp [h, hg_comb_supp x hx]
  have hh_mem : MemLp h 2 volume := memLp_two_of_contDiff_supp hh_cd hh_supp
  have hh_eq_sum : ∀ x : ℝ, h x = ∑ j : Fin (K + 2), c j * ψ j x := fun x ↦ by
    simp only [h, g, ψ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hg'_eq_sum : ∀ x : ℝ, deriv g x = ∑ j : Fin (K + 2), c j * deriv (g_fn j) x := fun x ↦ by
    have hd : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun t ↦ c j * g_fn j t) x :=
      fun j _ ↦ ((hg_cd j).differentiable (by norm_num) x).const_mul _
    change deriv (fun t ↦ ∑ j : Fin (K + 2), c j * g_fn j t) x = _
    rw [deriv_fun_sum hd]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact deriv_const_mul_field (c j)
  have hh2_eq : ∫ x : ℝ, h x ^ 2 = ∑ j : Fin (K + 2), c j ^ 2 * ∫ x : ℝ, ψ j x ^ 2 := by
    have hpt : (fun x : ℝ ↦ h x ^ 2) = fun x ↦ ∑ j : Fin (K + 2), c j ^ 2 * ψ j x ^ 2 := by
      ext x
      rw [hh_eq_sum x]
      refine sum_sq_eq_of_pairwise_zero fun j k hne ↦ ?_
      have hg0 := (hg_disj j k hne x).1
      calc ψ j x * ψ k x = (g_fn j x * g_fn k x) * (φ x * φ x) := by dsimp [ψ]; ring
        _ = 0 := by rw [hg0, zero_mul]
    have hint : ∀ j ∈ Finset.univ, Integrable (fun x : ℝ ↦ c j ^ 2 * ψ j x ^ 2) volume :=
      fun j _ ↦ (hψ_mem j).integrable_sq.const_mul _
    rw [hpt, integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hh2_pos : 0 < ∫ x : ℝ, h x ^ 2 := by
    rw [hh2_eq]
    have hj₀_pos : 0 < c j₀ ^ 2 * ∫ x : ℝ, ψ j₀ x ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hj₀) ((hc_min_pos).trans_le (hψ_norm_ge j₀))
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
      ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
  have hg'2_eq : ∫ x : ℝ, (deriv g x * φ x) ^ 2 =
      ∑ j : Fin (K + 2), c j ^ 2 * ∫ x : ℝ, (deriv (g_fn j) x * φ x) ^ 2 := by
    have hpt : (fun x : ℝ ↦ (deriv g x * φ x) ^ 2) =
        fun x ↦ ∑ j : Fin (K + 2), c j ^ 2 * (deriv (g_fn j) x * φ x) ^ 2 := by
      ext x
      have hlin : deriv g x * φ x = ∑ j : Fin (K + 2), c j * (deriv (g_fn j) x * φ x) := by
        rw [hg'_eq_sum x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hlin]
      refine sum_sq_eq_of_pairwise_zero fun j k hne ↦ ?_
      have hd0 := (hg_disj j k hne x).2
      calc (deriv (g_fn j) x * φ x) * (deriv (g_fn k) x * φ x) =
            (deriv (g_fn j) x * deriv (g_fn k) x) * (φ x * φ x) := by ring
        _ = 0 := by rw [hd0, zero_mul]
    have hg'_int : ∀ j : Fin (K + 2),
        Integrable (fun x : ℝ ↦ (deriv (g_fn j) x * φ x) ^ 2) volume := by
      intro j
      have hcd1 : Continuous (fun x : ℝ ↦ deriv (g_fn j) x * φ x) :=
        ((hg_cd j).continuous_deriv (by norm_num)).mul hφ_cd.continuous
      refine (hcd1.pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_of_vanish_outside (R := R + 1) ?_)
      intro x hx
      have hUset : {s : ℝ | R < |s|} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : R < |x|)
      have hev0 : g_fn j =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hUset fun s hs ↦ hg_supp j s hs.le
      simp [hev0.deriv_eq]
    have hint : ∀ j ∈ Finset.univ,
        Integrable (fun x : ℝ ↦ c j ^ 2 * (deriv (g_fn j) x * φ x) ^ 2) volume :=
      fun j _ ↦ (hg'_int j).const_mul _
    rw [hpt, integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hg'2_lt : ∫ x : ℝ, (deriv g x * φ x) ^ 2 < ∫ x : ℝ, h x ^ 2 := by
    rw [hg'2_eq, hh2_eq]
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hg'_lt j).le (sq_nonneg _)) ?_
    exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hg'_lt j₀) (sq_pos_of_ne_zero hj₀)⟩
  let U : ℝ → ℝ := ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
    (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)
  have hU_cont : Continuous U := continuous_darbouxPotential_denomPolyR hH
  have heig_all : ∀ (k : ℕ) (x : ℝ),
      ODE.schrodingerOp U (exceptionalHermiteEigen lam k) x =
        (2 * (k : ℝ) + 1) * exceptionalHermiteEigen lam k x :=
    fun k x ↦ schrodingerOp_exceptionalHermiteEigen hlam k (hH x)
  have hibp := schrodingerOp_mul_self_ibp hR_pos hg_comb_cd hg_comb_supp hφ_cd (heig_all m₀)
  change ∫ x : ℝ, h x * ODE.schrodingerOp U h x =
    (2 * (m₀ : ℝ) + 1) * (∫ x : ℝ, h x ^ 2) + ∫ x : ℝ, (deriv g x * φ x) ^ 2 at hibp
  have hupper : ∫ x : ℝ, h x * ODE.schrodingerOp U h x < (2 * (m₀ : ℝ) + 2) * ∫ x : ℝ, h x ^ 2 := by
    rw [hibp, show (2 * (m₀ : ℝ) + 2) * (∫ x : ℝ, h x ^ 2) =
        (2 * (m₀ : ℝ) + 1) * (∫ x : ℝ, h x ^ 2) + ∫ x : ℝ, h x ^ 2 by ring]
    linarith [hg'2_lt]
  have hLh_cont : Continuous (ODE.schrodingerOp U h) := by
    have hfn : ODE.schrodingerOp U h = fun x ↦ -deriv (deriv h) x + U x * h x := rfl
    rw [hfn]
    have hc1 := hh_cd.continuous
    have hc2 : Continuous (deriv (deriv h)) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hh_cd).2.2.continuous_deriv (by norm_num)
    fun_prop
  have hLh_supp : ∀ x : ℝ, (R + 1) ≤ |x| → ODE.schrodingerOp U h x = 0 := by
    intro x hx
    have hUset : {s : ℝ | R < |s|} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds (by linarith : R < |x|)
    have hev0 : h =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem hUset fun s hs ↦ hh_supp s hs.le
    have hx0 : h x = 0 := hh_supp x (by linarith)
    have h0fn : (0 : ℝ → ℝ) = fun _ ↦ 0 := rfl
    have hdd0 : deriv (deriv h) x = 0 := by
      rw [hev0.deriv.deriv_eq, h0fn, deriv_const', deriv_const']
    rw [ODE.schrodingerOp_def, hx0, hdd0]
    ring
  have hLh_mem : MemLp (ODE.schrodingerOp U h) 2 volume :=
    memLp_two_of_continuous_supp hLh_cont hLh_supp
  let b := exceptionalHermiteHilbertBasis hlam hH
  have hparseval_eq := tsum_inner_mul_inner_exceptionalHermiteEigen hlam hH hh_mem hLh_mem
  have hparseval_sq := tsum_inner_mul_inner_exceptionalHermiteEigen hlam hH hh_mem hh_mem
  have hsumm_L : Summable (fun m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) } ↦
      (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
        (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) /
        ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2) := by
    refine (b.summable_inner_mul_inner (hh_mem.toLp h)
      (hLh_mem.toLp (ODE.schrodingerOp U h))).congr fun m ↦ ?_
    let S_m := ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2
    have hS_m : 0 < S_m := normSq_exceptionalHermiteEigen_pos hlam hH m.2
    have h1 : inner ℝ (hh_mem.toLp h) (b m) =
        (Real.sqrt S_m)⁻¹ * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp, coeFn_exceptionalHermiteHilbertBasis hlam hH m]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : inner ℝ (b m) (hLh_mem.toLp (ODE.schrodingerOp U h)) =
        (Real.sqrt S_m)⁻¹ *
          ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_exceptionalHermiteHilbertBasis hlam hH m, hLh_mem.coeFn_toLp]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    rw [h1, h2]
    have hsq : Real.sqrt S_m * Real.sqrt S_m = S_m := Real.mul_self_sqrt hS_m.le
    calc ((Real.sqrt S_m)⁻¹ * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
          ((Real.sqrt S_m)⁻¹ *
            ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x)
        = (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) /
            (Real.sqrt S_m * Real.sqrt S_m) := by ring
      _ = (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) / S_m := by
          rw [hsq]
  have hsumm_sq : Summable (fun m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) } ↦
      (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
        (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x) /
        ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2) := by
    refine (b.summable_inner_mul_inner (hh_mem.toLp h) (hh_mem.toLp h)).congr fun m ↦ ?_
    let S_m := ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2
    have hS_m : 0 < S_m := normSq_exceptionalHermiteEigen_pos hlam hH m.2
    have h1 : inner ℝ (hh_mem.toLp h) (b m) =
        (Real.sqrt S_m)⁻¹ * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hh_mem.coeFn_toLp, coeFn_exceptionalHermiteHilbertBasis hlam hH m]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : inner ℝ (b m) (hh_mem.toLp h) =
        (Real.sqrt S_m)⁻¹ * ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_exceptionalHermiteHilbertBasis hlam hH m, hh_mem.coeFn_toLp]
        with x h1 h2
      rw [h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    rw [h1, h2]
    have hsq : Real.sqrt S_m * Real.sqrt S_m = S_m := Real.mul_self_sqrt hS_m.le
    calc ((Real.sqrt S_m)⁻¹ * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
          ((Real.sqrt S_m)⁻¹ * ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x)
        = (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x) /
            (Real.sqrt S_m * Real.sqrt S_m) := by ring
      _ = (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x) / S_m := by rw [hsq]
  have hterm_symm : ∀ m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
      ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x =
        (2 * (m.1 : ℝ) + 1) * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x := by
    intro m
    have hcomm : (fun x : ℝ ↦ exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) =
        fun x ↦ ODE.schrodingerOp U h x * exceptionalHermiteEigen lam m.1 x :=
      _root_.funext fun x ↦ mul_comm _ _
    rw [hcomm, integral_schrodingerOp_symm hR_pos hU_cont hh_cd hh_supp
      (contDiff_exceptionalHermiteEigen hH m.1)]
    have heq : (fun x : ℝ ↦ h x * ODE.schrodingerOp U (exceptionalHermiteEigen lam m.1) x) =
        fun x ↦ (2 * (m.1 : ℝ) + 1) * (h x * exceptionalHermiteEigen lam m.1 x) :=
      _root_.funext fun x ↦ by rw [heig_all m.1 x]; ring
    rw [heq, integral_const_mul]
  have horth_T : ∀ k ∈ T, ∫ x : ℝ, h x * exceptionalHermiteEigen lam k x = 0 := by
    intro k hk
    have hlin : (fun x : ℝ ↦ h x * exceptionalHermiteEigen lam k x) =
        fun x ↦ ∑ j : Fin (K + 2), c j * (ψ j x * exceptionalHermiteEigen lam k x) := by
      ext x
      rw [hh_eq_sum x, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hint : ∀ j ∈ Finset.univ,
        Integrable (fun x : ℝ ↦ c j * (ψ j x * exceptionalHermiteEigen lam k x)) volume :=
      fun j _ ↦ ((hψ_mem j).integrable_mul (memLp_two_exceptionalHermiteEigen hH k)).const_mul _
    rw [hlin, integral_finsetSum _ hint]
    simp_rw [integral_const_mul]
    have hker := congrFun (LinearMap.mem_ker.mp hc_ker) ⟨k, hk⟩
    simpa [Lmap] using hker
  have hterm_le : ∀ m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
      (2 * (m₀ : ℝ) + 3) *
          ((∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x) /
            ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2) ≤
        (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
          (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) /
          ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 := by
    intro m
    rw [hterm_symm m]
    have hcomm_int : ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x =
        ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x := by
      congr 1; ext x; exact mul_comm _ _
    rw [hcomm_int]
    by_cases hm_le : m.1 ≤ m₀
    · have hmT : m.1 ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), m.2⟩
      simp [horth_T m.1 hmT]
    · have hm_ge : m₀ + 1 ≤ m.1 := Nat.lt_of_not_ge hm_le
      have hcoef : (2 * (m₀ : ℝ) + 3) ≤ (2 * (m.1 : ℝ) + 1) := by
        have hm_r : (m₀ : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast hm_ge
        linarith
      have hS_pos : 0 < ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 :=
        normSq_exceptionalHermiteEigen_pos hlam hH m.2
      have hnn : 0 ≤ (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
          (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) /
          ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 :=
        div_nonneg (mul_self_nonneg _) hS_pos.le
      calc (2 * (m₀ : ℝ) + 3) *
              ((∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
                (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) /
                ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2)
          ≤ (2 * (m.1 : ℝ) + 1) *
              ((∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
                (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) /
                ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef hnn
        _ = (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
              ((2 * (m.1 : ℝ) + 1) * ∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) /
              ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 := by ring
  have hlower_tsum := (hsumm_sq.mul_left (2 * (m₀ : ℝ) + 3)).tsum_le_tsum hterm_le hsumm_L
  rw [tsum_mul_left] at hlower_tsum
  have hh2_eq_prod : ∫ x : ℝ, h x ^ 2 = ∫ x : ℝ, h x * h x := by
    congr 1; ext x; ring
  have hlower : (2 * (m₀ : ℝ) + 3) * ∫ x : ℝ, h x ^ 2 ≤
      ∫ x : ℝ, h x * ODE.schrodingerOp U h x := by
    calc (2 * (m₀ : ℝ) + 3) * ∫ x : ℝ, h x ^ 2
        = (2 * (m₀ : ℝ) + 3) * ∫ x : ℝ, h x * h x := by rw [hh2_eq_prod]
      _ = (2 * (m₀ : ℝ) + 3) * ∑' m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
            (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
              (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * h x) /
              ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 := by rw [hparseval_sq]
      _ ≤ ∑' m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
            (∫ x : ℝ, h x * exceptionalHermiteEigen lam m.1 x) *
              (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * ODE.schrodingerOp U h x) /
              ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 := hlower_tsum
      _ = ∫ x : ℝ, h x * ODE.schrodingerOp U h x := hparseval_eq
  have hlt_mul :
      (2 * (m₀ : ℝ) + 2) * (∫ x : ℝ, h x ^ 2) < (2 * (m₀ : ℝ) + 3) * (∫ x : ℝ, h x ^ 2) := by
    rw [show (2 * (m₀ : ℝ) + 3) * (∫ x : ℝ, h x ^ 2) =
        (2 * (m₀ : ℝ) + 2) * (∫ x : ℝ, h x ^ 2) + ∫ x : ℝ, h x ^ 2 by ring]
    linarith [hh2_pos]
  linarith [hupper, hlower, hlt_mul]

end NodalBound

end Polynomial

end

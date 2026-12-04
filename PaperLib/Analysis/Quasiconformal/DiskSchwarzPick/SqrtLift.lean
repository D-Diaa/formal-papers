module

public import PaperLib.Analysis.Quasiconformal.DiskSchwarzPick.SymmetricBeltrami

import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersCont
import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiExists
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Square-Root Lift of Schwarz-Symmetric Planar Beltrami Solutions

This module constructs the odd square-root lift of a normalized Schwarz-symmetric $k$-Beltrami
solution $w : \mathbb{C} \simeq_t \mathbb{C}$ fixing $0, 1, \infty$ and preserving $B(0, 1)$,
together with a smooth compactly supported Schwarz-symmetric approximating sequence converging
uniformly on compact sets together with its inverses.

## Main results

- `PaperLib.Complex.exists_sqrt_lift_symmetric_beltrami`:
  for every normalized Schwarz-symmetric $k$-Beltrami solution `Φ` with Beltrami coefficient `μ`,
  there exists an odd normalized Schwarz-symmetric $k$-Beltrami solution `ΦHat` satisfying
  `(planarRestriction ΦHat z) ^ 2 = planarRestriction Φ (z ^ 2)` together with smooth odd
  Schwarz-symmetric approximants `wHatN → planarRestriction ΦHat` and inverses converging
  uniformly on compacts.

## References

- J. Hersch and A. Pfluger, *C. R. Acad. Sci. Paris* **234** (1952), 43–45.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, 2nd ed., Springer, 1973,
  Ch. II §6, `doi:10.1007/978-3-642-65513-5`.
- M. Vuorinen, *Conformal Geometry and Quasiregular Mappings*, LNM **1319**, Springer, 1988,
  Ch. III, `doi:10.1007/bfb0077904`.

## Tags

quasiconformal, beltrami, square-root lift, landen, hersch-pfluger
-/

public section

namespace PaperLib.Complex

open Filter Function MeasureTheory Metric Set Topology
open _root_.Complex _root_.Complex.AhlforsBers
open scoped ContDiff ENNReal

local notation "conj" => starRingEnd ℂ

/-! ### 2. Square-Root Lift of Schwarz-Symmetric Beltrami Solutions -/

/-- Principal complex square root with `sqrtC 0 = 0`. -/
private noncomputable def sqrtC (ζ : ℂ) : ℂ :=
  if ζ = 0 then 0 else Complex.exp (Complex.log ζ / 2)

private lemma sqrtC_zero : sqrtC 0 = 0 := by simp [sqrtC]

private lemma sqrtC_sq (ζ : ℂ) : (sqrtC ζ) ^ 2 = ζ := by
  by_cases hζ : ζ = 0
  · subst hζ; simp [sqrtC]
  · simp only [sqrtC, hζ, ↓reduceIte, sq, ← Complex.exp_add, add_halves, Complex.exp_log hζ]

private lemma norm_sqrtC (ζ : ℂ) : ‖sqrtC ζ‖ = Real.sqrt ‖ζ‖ := by
  have hsq : ‖sqrtC ζ‖ ^ 2 = ‖ζ‖ := by
    rw [← norm_pow, sqrtC_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- If a global `C¹` normalized Beltrami diffeomorphism `w` solves an even Beltrami coefficient
`μ (-z) = μ z`, then `w` is odd: `w (-z) = -w z`. -/
private theorem c1_beltrami_odd_of_even {w : ℂ ≃ₜ ℂ} {a μ : ℂ → ℂ}
    (hw_cd : ContDiff ℝ 1 w) (ha : ∀ z, a z ≠ 0) (hμ_lt1 : ∀ z, ‖μ z‖ < 1)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hw0 : w 0 = 0) (hw1 : w 1 = 1) (heven : ∀ z, μ (-z) = μ z) :
    ∀ z : ℂ, w (-z) = -w z := by
  let v : ℂ ≃ₜ ℂ := (Homeomorph.neg ℂ).trans (w.trans (Homeomorph.neg ℂ))
  have hv_apply : ∀ z, v z = -w (-z) := fun _ ↦ rfl
  have hv0 : v 0 = 0 := by simp [hv_apply, hw0]
  have hv_deriv : ∀ z, HasFDerivAt v (wirtingerCLM (a (-z)) (μ z * a (-z))) z := by
    intro z
    have hneg1 : HasFDerivAt (fun x : ℂ ↦ -x) (wirtingerCLM (-1) 0) z :=
      hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hasDerivAt_neg z)
    have hneg2 : HasFDerivAt (fun x : ℂ ↦ -x) (wirtingerCLM (-1) 0) (w (-z)) :=
      hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hasDerivAt_neg (w (-z)))
    have h1 := (hw_deriv (-z)).comp z hneg1
    have h2 := hneg2.comp z h1
    rw [wirtingerCLM_comp, wirtingerCLM_comp] at h2
    have hclm :
        wirtingerCLM
          ((-1 : ℂ) * (a (-z) * -1 + μ (-z) * a (-z) * conj 0) +
            0 * conj (a (-z) * 0 + μ (-z) * a (-z) * conj (-1)))
          ((-1 : ℂ) * (a (-z) * 0 + μ (-z) * a (-z) * conj (-1)) +
            0 * conj (a (-z) * -1 + μ (-z) * a (-z) * conj 0)) =
        wirtingerCLM (a (-z)) (μ z * a (-z)) := by
      congr 1 <;> simp [heven z]
    rwa [hclm] at h2
  have hhol : Differentiable ℂ (v ∘ w.symm) :=
    c1_beltrami_comp_symm_differentiable hw_cd ha hμ_lt1 hv_deriv hw_deriv
  obtain ⟨c, d, _, hcd⟩ := hhol.exists_eq_mul_add_of_injective (v.injective.comp w.symm.injective)
  have hd0 : d = 0 := by
    have hs0 : w.symm 0 = 0 := w.injective (by rw [w.apply_symm_apply, hw0])
    have := hcd 0
    simp [Function.comp_apply, hs0, hv0] at this
    exact this.symm
  have hlin : ∀ z, -w (-z) = c * w z := fun z ↦ by
    have := hcd (w z)
    simpa [Function.comp_apply, hv_apply, hd0] using this
  have hc2 : c ^ 2 = 1 := by
    have h1 := hlin 1
    have h2 := hlin (-1)
    rw [hw1, mul_one] at h1
    rw [neg_neg, hw1] at h2
    have : (1 : ℂ) = c * c := by
      calc (1 : ℂ) = -(-1) := by ring
        _ = -(c * w (-1)) := congrArg Neg.neg h2
        _ = c * (-w (-1)) := by ring
        _ = c * c := by rw [h1]
    linear_combination -this
  rcases sq_eq_one_iff.mp hc2 with rfl | rfl
  · intro z
    have h := hlin z
    rw [one_mul] at h
    linear_combination -h
  · exfalso
    have h := hlin 1
    rw [hw1, mul_one] at h
    have hneg1 : w (-1) = w 1 := by rw [hw1]; linear_combination -h
    have : (-1 : ℂ) = 1 := w.injective hneg1
    norm_num at this

/-- For a `C¹` global normalized solution `w` of `μ` (vanishing on `ball 0 δ`) and the `C¹` odd
global normalized solution `wHat` of `μHat z = (conj z / z) * μ (z^2)`, we have
`(wHat z)^2 = w (z^2)` for all `z : ℂ`. -/
private theorem c1_sqrt_lift_sq_eq {w wHat : ℂ ≃ₜ ℂ} {a aHat μ μHat : ℂ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hw_cd : ContDiff ℝ 1 w) (ha : ∀ z, a z ≠ 0) (hμ_lt1 : ∀ z, ‖μ z‖ < 1)
    (hμ_lo : ∀ z, ‖z‖ < δ → μ z = 0)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hw0 : w 0 = 0) (hw1 : w 1 = 1) (hwHat_cd : ContDiff ℝ 1 wHat)
    (hwHat_deriv : ∀ z, HasFDerivAt wHat (wirtingerCLM (aHat z) (μHat z * aHat z)) z)
    (hwHat0 : wHat 0 = 0) (hwHat1 : wHat 1 = 1)
    (hwHat_odd : ∀ z, wHat (-z) = -wHat z)
    (hμHat_eq : ∀ z, z ≠ 0 → μHat z = (conj z / z) * μ (z ^ 2)) :
    ∀ z : ℂ, (wHat z) ^ 2 = w (z ^ 2) := by
  have hwHat_symm_odd : ∀ u : ℂ, wHat.symm (-u) = -wHat.symm u := fun u ↦ by
    apply wHat.injective
    rw [wHat.apply_symm_apply, hwHat_odd, wHat.apply_symm_apply]
  have hwHat_sq_eq : ∀ z : ℂ, (wHat (sqrtC (z ^ 2))) ^ 2 = (wHat z) ^ 2 := fun z ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqrtC_sq (z ^ 2)) with hpos | hneg
    · rw [hpos]
    · rw [hneg, hwHat_odd, neg_sq]
  have hwHat_symm_sq_eq : ∀ u : ℂ, (wHat.symm (sqrtC (u ^ 2))) ^ 2 = (wHat.symm u) ^ 2 := fun u ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqrtC_sq (u ^ 2)) with hpos | hneg
    · rw [hpos]
    · rw [hneg, hwHat_symm_odd, neg_sq]
  let Hfun : ℂ → ℂ := fun ζ ↦ (wHat (sqrtC ζ)) ^ 2
  let Hinv : ℂ → ℂ := fun η ↦ (wHat.symm (sqrtC η)) ^ 2
  have hH_sq : ∀ z, Hfun (z ^ 2) = (wHat z) ^ 2 := hwHat_sq_eq
  have hH_left : ∀ ζ, Hinv (Hfun ζ) = ζ := fun ζ ↦ by
    dsimp only [Hinv, Hfun]
    rw [hwHat_symm_sq_eq, wHat.symm_apply_apply, sqrtC_sq]
  have hH_right : ∀ η, Hfun (Hinv η) = η := fun η ↦ by
    dsimp only [Hinv, Hfun]
    rw [hwHat_sq_eq, wHat.apply_symm_apply, sqrtC_sq]
  -- Explicit holomorphic square-root branch near any `ζ₀ ≠ 0`.
  have hlocal_branch : ∀ ζ₀ : ℂ, ζ₀ ≠ 0 →
      ∃ s : ℂ → ℂ, s ζ₀ = sqrtC ζ₀ ∧
        (∀ᶠ ζ in 𝓝 ζ₀, (s ζ) ^ 2 = ζ) ∧
        HasDerivAt s (1 / (2 * sqrtC ζ₀)) ζ₀ ∧
        ContDiffAt ℝ 1 s ζ₀ := by
    intro ζ₀ hζ₀
    set z₀ := sqrtC ζ₀
    have hz₀_sq : z₀ ^ 2 = ζ₀ := sqrtC_sq ζ₀
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ hζ₀ (by rw [← hz₀_sq, h]; norm_num)
    set α : ℂ := ζ₀⁻¹
    have hαζ₀ : α * ζ₀ = 1 := inv_mul_cancel₀ hζ₀
    have h1_slit : (1 : ℂ) ∈ Complex.slitPlane := Or.inl zero_lt_one
    let U : Set ℂ := {ζ : ℂ | α * ζ ∈ Complex.slitPlane}
    have hU_open : IsOpen U :=
      Complex.isOpen_slitPlane.preimage (continuous_const.mul continuous_id)
    have hU_mem : U ∈ 𝓝 ζ₀ :=
      hU_open.mem_nhds (by change α * ζ₀ ∈ Complex.slitPlane; rw [hαζ₀]; exact h1_slit)
    let s : ℂ → ℂ := fun ζ ↦ z₀ * Complex.exp (Complex.log (α * ζ) / 2)
    have hs_eq : s ζ₀ = z₀ := by simp [s, hαζ₀]
    have hs_right : ∀ᶠ ζ in 𝓝 ζ₀, (s ζ) ^ 2 = ζ := by
      filter_upwards [hU_mem] with ζ hζ
      have hne : α * ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
      dsimp only [s]
      rw [mul_pow, sq (Complex.exp _), ← Complex.exp_add, add_halves, Complex.exp_log hne,
        hz₀_sq, ← mul_assoc, mul_inv_cancel₀ hζ₀, one_mul]
    have hhol_U : DifferentiableOn ℂ s U := fun ζ hζ ↦ by
      have hmul : HasDerivAt (fun x : ℂ ↦ α * x) α ζ := by
        simpa using (hasDerivAt_id ζ).const_mul α
      have hlog : HasDerivAt (fun x : ℂ ↦ Complex.log (α * x)) ((α * ζ)⁻¹ * α) ζ :=
        (Complex.hasDerivAt_log hζ).comp ζ hmul
      have hdiv : HasDerivAt (fun x : ℂ ↦ Complex.log (α * x) / 2) (((α * ζ)⁻¹ * α) / 2) ζ :=
        hlog.div_const 2
      have hexp : HasDerivAt (fun x : ℂ ↦ Complex.exp (Complex.log (α * x) / 2))
          (Complex.exp (Complex.log (α * ζ) / 2) * (((α * ζ)⁻¹ * α) / 2)) ζ := hdiv.cexp
      exact (hexp.const_mul z₀).differentiableAt.differentiableWithinAt
    have hs_deriv : HasDerivAt s (1 / (2 * z₀)) ζ₀ := by
      have hmul : HasDerivAt (fun x : ℂ ↦ α * x) α ζ₀ := by
        simpa using (hasDerivAt_id ζ₀).const_mul α
      have hlog : HasDerivAt (fun x : ℂ ↦ Complex.log (α * x)) ((α * ζ₀)⁻¹ * α) ζ₀ :=
        (Complex.hasDerivAt_log (by rw [hαζ₀]; exact h1_slit)).comp ζ₀ hmul
      have hdiv : HasDerivAt (fun x : ℂ ↦ Complex.log (α * x) / 2) (((α * ζ₀)⁻¹ * α) / 2) ζ₀ :=
        hlog.div_const 2
      have hexp : HasDerivAt (fun x : ℂ ↦ Complex.exp (Complex.log (α * x) / 2))
          (Complex.exp (Complex.log (α * ζ₀) / 2) * (((α * ζ₀)⁻¹ * α) / 2)) ζ₀ := hdiv.cexp
      have htot := hexp.const_mul z₀
      have hval : z₀ * (Complex.exp (Complex.log (α * ζ₀) / 2) * (((α * ζ₀)⁻¹ * α) / 2)) =
          1 / (2 * z₀) := by
        rw [hαζ₀, Complex.log_one, zero_div, Complex.exp_zero, inv_one, one_mul, one_mul]
        dsimp only [α]
        rw [← hz₀_sq]
        field_simp [hz₀_ne]
      rwa [hval] at htot
    have hs_cd : ContDiffAt ℝ 1 s ζ₀ :=
      ((hhol_U.contDiffOn hU_open (n := (1 : ℕ∞))).contDiffAt hU_mem).restrict_scalars ℝ
    exact ⟨s, hs_eq, hs_right, hs_deriv, hs_cd⟩
  -- Continuity of `Hfun` and `Hinv` everywhere.
  have hH_cont : Continuous Hfun := by
    rw [continuous_iff_continuousAt]
    intro ζ₀
    by_cases hζ₀ : ζ₀ = 0
    · subst hζ₀
      have h0 : Hfun 0 = 0 := by simp [Hfun, sqrtC_zero, hwHat0]
      rw [ContinuousAt, h0]
      have hsqrt_lim : Tendsto sqrtC (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : (fun ζ : ℂ ↦ ‖sqrtC ζ‖) = fun ζ ↦ Real.sqrt ‖ζ‖ := funext norm_sqrtC
        rw [this]
        have h1 : Tendsto (fun ζ : ℂ ↦ Real.sqrt ‖ζ‖) (𝓝 (0 : ℂ)) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) :=
          (Real.continuous_sqrt.comp continuous_norm).continuousAt
        simpa using h1
      have hw_lim : Tendsto (fun ζ : ℂ ↦ wHat (sqrtC ζ)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hct : Tendsto wHat (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa [ContinuousAt, hwHat0] using wHat.continuous.continuousAt (x := (0 : ℂ))
        exact hct.comp hsqrt_lim
      simpa [Hfun] using hw_lim.pow 2
    · obtain ⟨s, _, hs_right, hs_deriv, _⟩ := hlocal_branch ζ₀ hζ₀
      have hev : Hfun =ᶠ[𝓝 ζ₀] (fun ζ ↦ (wHat (s ζ)) ^ 2) := by
        filter_upwards [hs_right] with ζ hζ
        conv_lhs => rw [← hζ]
        exact hH_sq (s ζ)
      exact (((wHat.continuous.continuousAt.comp hs_deriv.continuousAt).pow 2).congr hev.symm)
  have hHinv_cont : Continuous Hinv := by
    rw [continuous_iff_continuousAt]
    intro η₀
    by_cases hη₀ : η₀ = 0
    · subst hη₀
      have hs0 : wHat.symm 0 = 0 := wHat.injective (by rw [wHat.apply_symm_apply, hwHat0])
      have h0 : Hinv 0 = 0 := by simp [Hinv, sqrtC_zero, hs0]
      rw [ContinuousAt, h0]
      have hsqrt_lim : Tendsto sqrtC (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : (fun η : ℂ ↦ ‖sqrtC η‖) = fun η ↦ Real.sqrt ‖η‖ := funext norm_sqrtC
        rw [this]
        have h1 : Tendsto (fun η : ℂ ↦ Real.sqrt ‖η‖) (𝓝 (0 : ℂ)) (𝓝 (Real.sqrt ‖(0 : ℂ)‖)) :=
          (Real.continuous_sqrt.comp continuous_norm).continuousAt
        simpa using h1
      have hw_lim : Tendsto (fun η : ℂ ↦ wHat.symm (sqrtC η)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hct : Tendsto wHat.symm (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa [ContinuousAt, hs0] using wHat.symm.continuous.continuousAt (x := (0 : ℂ))
        exact hct.comp hsqrt_lim
      simpa [Hinv] using hw_lim.pow 2
    · obtain ⟨s, _, hs_right, hs_deriv, _⟩ := hlocal_branch η₀ hη₀
      have hev : Hinv =ᶠ[𝓝 η₀] (fun η ↦ (wHat.symm (s η)) ^ 2) := by
        filter_upwards [hs_right] with η hη
        conv_lhs => rw [← hη]
        exact hwHat_symm_sq_eq (s η)
      exact (((wHat.symm.continuous.continuousAt.comp hs_deriv.continuousAt).pow 2).congr hev.symm)
  let H : ℂ ≃ₜ ℂ :=
    { toFun := Hfun, invFun := Hinv, left_inv := hH_left, right_inv := hH_right,
      continuous_toFun := hH_cont, continuous_invFun := hHinv_cont }
  -- Differentiability & Beltrami equation for `H` at every `ζ₀ ≠ 0`.
  have hH_ne_zero : ∀ ζ₀ : ℂ, ζ₀ ≠ 0 →
      ContDiffAt ℝ 1 H ζ₀ ∧
        HasFDerivAt H
          (wirtingerCLM (wHat (sqrtC ζ₀) * aHat (sqrtC ζ₀) / sqrtC ζ₀)
            (μ ζ₀ * (wHat (sqrtC ζ₀) * aHat (sqrtC ζ₀) / sqrtC ζ₀))) ζ₀ := by
    intro ζ₀ hζ₀
    obtain ⟨s, hs_eq, hs_right, hs_deriv, hs_cd⟩ := hlocal_branch ζ₀ hζ₀
    set z₀ := sqrtC ζ₀
    have hz₀_sq : z₀ ^ 2 = ζ₀ := sqrtC_sq ζ₀
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ hζ₀ (by rw [← hz₀_sq, h]; norm_num)
    have hcz₀_ne : conj z₀ ≠ 0 := by simpa using hz₀_ne
    have hev : (H : ℂ → ℂ) =ᶠ[𝓝 ζ₀] (fun ζ ↦ (wHat (s ζ)) ^ 2) := by
      filter_upwards [hs_right] with ζ hζ
      change Hfun ζ = _
      conv_lhs => rw [← hζ]
      exact hH_sq (s ζ)
    have hcd : ContDiffAt ℝ 1 H ζ₀ :=
      ((hwHat_cd.contDiffAt.comp ζ₀ hs_cd).pow 2).congr_of_eventuallyEq hev
    have hsq_d : HasFDerivAt (fun x : ℂ ↦ x ^ 2) (wirtingerCLM (2 * wHat z₀) 0) (wHat z₀) := by
      simpa using hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hasDerivAt_pow 2 (wHat z₀))
    have hs_fd : HasFDerivAt s (wirtingerCLM (1 / (2 * z₀)) 0) ζ₀ :=
      hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt hs_deriv
    have hcomp1 := (by rw [hs_eq]; exact hwHat_deriv z₀ :
      HasFDerivAt wHat (wirtingerCLM (aHat z₀) (μHat z₀ * aHat z₀)) (s ζ₀)).comp ζ₀ hs_fd
    have hcomp2 := (by rw [hs_eq]; exact hsq_d :
      HasFDerivAt (fun x : ℂ ↦ x ^ 2) (wirtingerCLM (2 * wHat z₀) 0) (wHat (s ζ₀))).comp ζ₀ hcomp1
    rw [wirtingerCLM_comp, wirtingerCLM_comp] at hcomp2
    have hμHat_val : μHat z₀ = (conj z₀ / z₀) * μ ζ₀ := by
      rw [hμHat_eq z₀ hz₀_ne, hz₀_sq]
    have hclm :
        wirtingerCLM
          (2 * wHat z₀ * (aHat z₀ * (1 / (2 * z₀)) + μHat z₀ * aHat z₀ * conj 0) +
            0 * conj (aHat z₀ * 0 + μHat z₀ * aHat z₀ * conj (1 / (2 * z₀))))
          (2 * wHat z₀ * (aHat z₀ * 0 + μHat z₀ * aHat z₀ * conj (1 / (2 * z₀))) +
            0 * conj (aHat z₀ * (1 / (2 * z₀)) + μHat z₀ * aHat z₀ * conj 0)) =
        wirtingerCLM (wHat z₀ * aHat z₀ / z₀) (μ ζ₀ * (wHat z₀ * aHat z₀ / z₀)) := by
      congr 1
      · simp only [map_zero, mul_zero, add_zero, zero_mul]
        field_simp [hz₀_ne]
      · simp only [mul_zero, zero_add, zero_mul, add_zero, map_div₀, map_one, map_mul,
          map_ofNat, hμHat_val]
        field_simp [hz₀_ne, hcz₀_ne]
    rw [hclm] at hcomp2
    exact ⟨hcd, hcomp2.congr_of_eventuallyEq hev⟩
  -- Holomorphy of `H` on `ball 0 δ` via removable singularity at `0`, with `deriv H 0 ≠ 0`.
  have hH_hol : DifferentiableOn ℂ H (ball (0 : ℂ) δ) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hδ)]
    refine ⟨?_, H.continuous.continuousAt⟩
    intro ζ hζ
    have hζ_ne : ζ ≠ 0 := hζ.2
    have hμ0 : μ ζ = 0 := hμ_lo ζ (mem_ball_zero_iff.1 hζ.1)
    have hfd := (hH_ne_zero ζ hζ_ne).2
    rw [hμ0, zero_mul] at hfd
    exact (hasDerivAt_of_hasFDerivAt_wirtingerCLM_zero hfd).differentiableAt.differentiableWithinAt
  have hderiv0_ne : deriv H 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hH_hol isOpen_ball H.injective.injOn (mem_ball_self hδ)
  have hH_cd0 : ContDiffAt ℝ 1 H 0 :=
    ((hH_hol.contDiffOn isOpen_ball (n := (1 : ℕ∞))).contDiffAt
      (ball_mem_nhds 0 hδ)).restrict_scalars ℝ
  have hH_deriv0 : HasFDerivAt H (wirtingerCLM (deriv H 0) (μ 0 * deriv H 0)) 0 := by
    rw [hμ_lo 0 (by simpa using hδ), zero_mul]
    exact hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
      (hH_hol.differentiableAt (ball_mem_nhds 0 hδ)).hasDerivAt
  -- Assemble `aH` and conclude `H = w` via `c1_beltrami_eq_of_zero_one`.
  let aH : ℂ → ℂ := fun ζ ↦ if ζ = 0 then deriv H 0 else wHat (sqrtC ζ) * aHat (sqrtC ζ) / sqrtC ζ
  have hH_cd : ContDiff ℝ 1 H := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ; exact hH_cd0
    · exact (hH_ne_zero ζ hζ).1
  have hH_deriv : ∀ ζ, HasFDerivAt H (wirtingerCLM (aH ζ) (μ ζ * aH ζ)) ζ := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ; simpa [aH] using hH_deriv0
    · simpa [aH, hζ] using (hH_ne_zero ζ hζ).2
  have hH0 : H 0 = 0 := by change Hfun 0 = 0; simp [Hfun, sqrtC_zero, hwHat0]
  have hH1 : H 1 = 1 := by
    change Hfun 1 = 1
    have h1 := hH_sq 1
    simp only [one_pow, hwHat1] at h1
    exact h1
  have hHw : H = w :=
    c1_beltrami_eq_of_zero_one hw_cd ha hμ_lt1 hH_deriv hw_deriv hH0 hH1 hw0 hw1
  intro z
  calc (wHat z) ^ 2 = H (z ^ 2) := (hH_sq z).symm
    _ = w (z ^ 2) := congrArg (fun f : ℂ ≃ₜ ℂ ↦ f (z ^ 2)) hHw

/-- **Square-root lift of a normalized Schwarz-symmetric `k`-Beltrami solution**: produces an odd
Schwarz-symmetric normalized solution `(μHat, ΦHat)` with `(planarRestriction ΦHat z)^2 =
planarRestriction Φ (z^2)` together with smooth compactly supported symmetric odd approximants
`(μHatN, wHatN)` converging uniformly on compacts (along with their inverses). -/
theorem exists_sqrt_lift_symmetric_beltrami {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hμ : IsSymmetricBeltrami k μ) (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    ∃ (μHat : ℂ → ℂ) (ΦHat : OnePoint ℂ ≃ₜ OnePoint ℂ)
      (hΦHat : IsNormalizedSphericalBeltramiSolution k μHat ΦHat)
      (μHatN : ℕ → ℂ → ℂ) (δHatN : ℕ → ℝ) (wHatN : ℕ → (ℂ ≃ₜ ℂ)) (aHatN : ℕ → ℂ → ℂ),
      IsSymmetricBeltrami k μHat ∧
      (∀ n, 0 < δHatN n ∧ δHatN n < 1) ∧
      (∀ n, IsGlobalBeltramiCoeff k (μHatN n)) ∧
      (∀ n z, ‖μHatN n z‖ ≤ k) ∧
      (∀ n z, ‖z‖ < δHatN n → μHatN n z = 0) ∧
      (∀ n, support (μHatN n) ⊆ closedBall 0 (δHatN n)⁻¹) ∧
      (∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μHatN n z) atTop (𝓝 (μHat z))) ∧
      (∀ n, Continuous (aHatN n) ∧ (∀ z, aHatN n z ≠ 0) ∧ ContDiff ℝ 1 (wHatN n) ∧
        ContDiff ℝ 1 (wHatN n).symm ∧
        (∀ z, HasFDerivAt (wHatN n) (wirtingerCLM (aHatN n z) (μHatN n z * aHatN n z)) z) ∧
        wHatN n 0 = 0 ∧ wHatN n 1 = 1 ∧
        (∀ z, wHatN n (-z) = -wHatN n z) ∧
        (∀ z, z ≠ 0 → wHatN n (1 / conj z) = 1 / conj (wHatN n z)) ∧
        wHatN n '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1) ∧
      (∀ z, (planarRestriction ΦHat z) ^ 2 = planarRestriction Φ (z ^ 2)) ∧
      (∀ z, planarRestriction ΦHat (-z) = -planarRestriction ΦHat z) ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n ↦ (wHatN n : ℂ → ℂ)) (planarRestriction ΦHat) atTop K) ∧
      (∀ K : Set ℂ, IsCompact K →
        TendstoUniformlyOn (fun n ↦ ((wHatN n).symm : ℂ → ℂ))
          ((planarHomeomorphOfFixInfty ΦHat hΦHat.map_infty).symm : ℂ → ℂ) atTop K) := by
  have hμ' := isSymmetricBeltrami_iff.1 hμ
  have hk := hμ'.1.isBeltramiCoeff
  obtain ⟨μn, δn, wn, an, hδn, hμn_sm, hμn_bel, hμn_le, hμn_lo, hμn_hi, hμn_supp, hμn_sym,
    hμn_ae, hwn_c1, hwn_lim, _⟩ := exists_smooth_symmetric_approx hμ hΦ
  -- Define pulled-back coefficients `μHat` and `μHat₀ n`.
  let μHat : ℂ → ℂ := fun z ↦ if z = 0 then 0 else (conj z / z) * μ (z ^ 2)
  let μHat₀ : ℕ → ℂ → ℂ := fun n z ↦ if z = 0 then 0 else (conj z / z) * μn n (z ^ 2)
  let δHat₀ : ℕ → ℝ := fun n ↦ Real.sqrt (δn n)
  have hδHat₀ : ∀ n, 0 < δHat₀ n ∧ δHat₀ n < 1 := fun n ↦
    ⟨Real.sqrt_pos.2 (hδn n).1, by
      rw [Real.sqrt_lt' one_pos]; linarith [(hδn n).2]⟩
  have hδHat₀_sq : ∀ n, (δHat₀ n) ^ 2 = δn n := fun n ↦ Real.sq_sqrt (hδn n).1.le
  -- Properties of `μHat`.
  have hμHat_meas : AEStronglyMeasurable μHat volume := by
    have hq_meas : Measurable (fun z : ℂ ↦ if z = 0 then (0 : ℂ) else conj z / z) :=
      Measurable.ite (measurableSet_singleton 0) measurable_const
        (Complex.continuous_conj.measurable.div measurable_id)
    have hprod := hq_meas.aestronglyMeasurable.mul
      (aestronglyMeasurable_comp_sq hμ'.1.aestronglyMeasurable)
    refine hprod.congr (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z = 0 <;> simp [μHat, hz]
  have hμHat_le_ae : ∀ᵐ z : ℂ ∂volume, ‖μHat z‖ ≤ k := by
    filter_upwards [ae_comp_sq hμ'.1.ae_norm_le] with z hz
    by_cases h0 : z = 0
    · simp [μHat, h0, hk.nonneg]
    · simp only [μHat, h0, ↓reduceIte, norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_ne_zero_iff.2 h0), one_mul]
      exact hz
  have hμHat_bel : IsGlobalBeltramiCoeff k μHat := ⟨hk, hμHat_meas, hμHat_le_ae⟩
  have hμHat_sym_ae :
      ∀ᵐ z : ℂ ∂volume, z ≠ 0 → μHat z = conj (μHat (1 / conj z)) * (z ^ 2 / conj z ^ 2) := by
    filter_upwards [ae_comp_sq hμ'.2] with z hsq hz
    have hcz : conj z ≠ 0 := by simpa using hz
    have hinv_ne : (1 : ℂ) / conj z ≠ 0 := div_ne_zero one_ne_zero hcz
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hsym := hsq hz2
    simp only [μHat, hz, hinv_ne, ↓reduceIte, map_mul, map_div₀, map_one, Complex.conj_conj,
      div_pow, one_pow]
    have harg : (1 : ℂ) / conj z ^ 2 = 1 / conj (z ^ 2) := by rw [map_pow]
    rw [harg]
    have hcz2 : conj (z ^ 2) ≠ 0 := by simpa using hz2
    have hsolved : conj (μ (1 / conj (z ^ 2))) = μ (z ^ 2) * (conj z ^ 4 / z ^ 4) := by
      have h1 := congrArg (fun x ↦ x * (conj (z ^ 2) ^ 2 / (z ^ 2) ^ 2)) hsym
      have h2 : (z ^ 2) ^ 2 / conj (z ^ 2) ^ 2 * (conj (z ^ 2) ^ 2 / (z ^ 2) ^ 2) = 1 := by
        field_simp [hz2, hcz2]
      rw [mul_assoc, h2, mul_one] at h1
      rw [← h1]
      rw [map_pow]; ring
    rw [hsolved]
    field_simp [hz, hcz]
  have hμHat_isSym : IsSymmetricBeltrami k μHat :=
    isSymmetricBeltrami_iff.2 ⟨hμHat_bel, hμHat_sym_ae⟩
  -- Existence of normalized spherical solution `ΦHat` for `μHat`.
  obtain ⟨ΦHat, hΦHat, _⟩ := ahlforsBersMorrey_measurableRiemann_exists_proof hμHat_bel
  -- Properties of `μHat₀ n`.
  have hμHat₀_lo : ∀ n z, ‖z‖ < δHat₀ n → μHat₀ n z = 0 := fun n z hz ↦ by
    by_cases h0 : z = 0
    · simp [μHat₀, h0]
    · have hsq : ‖z ^ 2‖ < δn n := by
        rw [norm_pow, ← hδHat₀_sq n]
        exact pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
      simp [μHat₀, h0, hμn_lo n (z ^ 2) hsq]
  have hμHat₀_hi : ∀ n z, (δHat₀ n)⁻¹ < ‖z‖ → μHat₀ n z = 0 := fun n z hz ↦ by
    have h0 : z ≠ 0 := norm_ne_zero_iff.1 ((inv_pos.2 (hδHat₀ n).1).trans hz).ne'
    have hsq : (δn n)⁻¹ < ‖z ^ 2‖ := by
      rw [norm_pow, ← hδHat₀_sq n, ← inv_pow]
      exact pow_lt_pow_left₀ hz (inv_nonneg.2 (hδHat₀ n).1.le) two_ne_zero
    simp [μHat₀, h0, hμn_hi n (z ^ 2) hsq]
  have hμHat₀_supp : ∀ n, support (μHat₀ n) ⊆ closedBall 0 (δHat₀ n)⁻¹ := fun n z hz ↦ by
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact hz (hμHat₀_hi n z hgt)
  have hμHat₀_le : ∀ n z, ‖μHat₀ n z‖ ≤ k := fun n z ↦ by
    by_cases h0 : z = 0
    · simp [μHat₀, h0, hk.nonneg]
    · simp only [μHat₀, h0, ↓reduceIte, norm_mul, norm_div, Complex.norm_conj,
        div_self (norm_ne_zero_iff.2 h0), one_mul]
      exact hμn_le n (z ^ 2)
  have hμHat₀_sm : ∀ n, ContDiff ℝ ∞ (μHat₀ n) := fun n ↦ by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h0 : z = 0
    · subst h0
      have hev : μHat₀ n =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℂ) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) (hδHat₀ n).1] with x hx
        exact hμHat₀_lo n x (mem_ball_zero_iff.1 hx)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : μHat₀ n =ᶠ[𝓝 z] (fun x : ℂ ↦ (conj x / x) * μn n (x ^ 2)) := by
        filter_upwards [isOpen_ne.mem_nhds h0] with x hx
        simp [μHat₀, hx]
      have hcd_q : ContDiffAt ℝ ∞ (fun x : ℂ ↦ conj x * x⁻¹) z :=
        Complex.conjCLE.contDiff.contDiffAt.mul ((contDiffAt_inv (𝕜 := ℂ) h0).restrict_scalars ℝ)
      have hcd_sq : ContDiffAt ℝ ∞ (fun x : ℂ ↦ x ^ 2) z :=
        (((contDiff_id (𝕜 := ℂ)).pow 2).contDiffAt (x := z)).restrict_scalars ℝ
      have hcd_p : ContDiffAt ℝ ∞ (fun x : ℂ ↦ (conj x / x) * μn n (x ^ 2)) z := by
        simpa [div_eq_mul_inv] using hcd_q.mul ((hμn_sm n).contDiffAt.comp z hcd_sq)
      exact hcd_p.congr_of_eventuallyEq hev
  have hμHat₀_bel : ∀ n, IsGlobalBeltramiCoeff k (μHat₀ n) := fun n ↦
    ⟨hk, (hμHat₀_sm n).continuous.aestronglyMeasurable, Eventually.of_forall (hμHat₀_le n)⟩
  have hμHat₀_even : ∀ n z, μHat₀ n (-z) = μHat₀ n z := fun n z ↦ by
    by_cases h0 : z = 0
    · simp [h0]
    · have hn0 : -z ≠ 0 := neg_ne_zero.2 h0
      simp only [μHat₀, h0, hn0, ↓reduceIte, map_neg, neg_div_neg_eq, neg_sq]
  have hμHat₀_sym : ∀ n z, z ≠ 0 →
      μHat₀ n z = conj (μHat₀ n (1 / conj z)) * (z ^ 2 / conj z ^ 2) := fun n z hz ↦ by
    have hcz : conj z ≠ 0 := by simpa using hz
    have hinv_ne : (1 : ℂ) / conj z ≠ 0 := div_ne_zero one_ne_zero hcz
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hsym := hμn_sym n (z ^ 2) hz2
    simp only [μHat₀, hz, hinv_ne, ↓reduceIte, map_mul, map_div₀, map_one, Complex.conj_conj,
      div_pow, one_pow]
    have harg : (1 : ℂ) / conj z ^ 2 = 1 / conj (z ^ 2) := by rw [map_pow]
    rw [harg]
    have hcz2 : conj (z ^ 2) ≠ 0 := by simpa using hz2
    have hsolved : conj (μn n (1 / conj (z ^ 2))) = μn n (z ^ 2) * (conj z ^ 4 / z ^ 4) := by
      have h1 := congrArg (fun x ↦ x * (conj (z ^ 2) ^ 2 / (z ^ 2) ^ 2)) hsym
      have h2 : (z ^ 2) ^ 2 / conj (z ^ 2) ^ 2 * (conj (z ^ 2) ^ 2 / (z ^ 2) ^ 2) = 1 := by
        field_simp [hz2, hcz2]
      rw [mul_assoc, h2, mul_one] at h1
      rw [← h1, map_pow]; ring
    rw [hsolved]
    field_simp [hz, hcz]
  have hμHat₀_ae : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μHat₀ n z) atTop (𝓝 (μHat z)) := by
    filter_upwards [ae_comp_sq hμn_ae] with z hz
    by_cases h0 : z = 0
    · simp [μHat₀, μHat, h0]
    · simp only [μHat₀, μHat, h0, ↓reduceIte]
      exact hz.const_mul (conj z / z)
  -- Solve `μHat₀ n` via `normalizedBeltramiHomeomorph`.
  obtain ⟨p, hp2, _, hcontr⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hR_nn : ∀ n, 0 ≤ (δHat₀ n)⁻¹ := fun n ↦ inv_nonneg.2 (hδHat₀ n).1.le
  let wHat₀ : ℕ → (ℂ ≃ₜ ℂ) := fun n ↦
    normalizedBeltramiHomeomorph hp2 (hR_nn n) (hμHat₀_bel n) (hμHat₀_supp n) hcontr
  have hc1Hat₀ : ∀ n, ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 (wHat₀ n) ∧
      ContDiff ℝ 1 (wHat₀ n).symm ∧
      (∀ z, HasFDerivAt (wHat₀ n) (wirtingerCLM (a z) (μHat₀ n z * a z)) z) ∧
      wHat₀ n 0 = 0 ∧ wHat₀ n 1 = 1 ∧
      (∀ z, wHat₀ n (-z) = -wHat₀ n z) ∧
      (∀ z, z ≠ 0 → wHat₀ n (1 / conj z) = 1 / conj (wHat₀ n z)) ∧
      wHat₀ n '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 ∧
      (∀ z, (wHat₀ n z) ^ 2 = wn n (z ^ 2)) := fun n ↦ by
    obtain ⟨a, hac, hane, hcd, hscd, hderiv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 hp2 (hR_nn n) (hμHat₀_bel n) (hμHat₀_sm n)
        (hμHat₀_supp n) hcontr
    have hw0 : wHat₀ n 0 = 0 := normalizeHomeomorphZeroOne_zero _
    have hw1 : wHat₀ n 1 = 1 := normalizeHomeomorphZeroOne_one _
    have hlt1 : ∀ z, ‖μHat₀ n z‖ < 1 := fun z ↦ (hμHat₀_le n z).trans_lt hk.lt_one
    have hμ0 : μHat₀ n 0 = 0 := by simp [μHat₀]
    obtain ⟨hinv_c, hball_c⟩ := c1_beltrami_inv_conj_of_symmetric (hR_nn n) hcd hane hlt1
      (hμHat₀_supp n) hderiv hw0 hw1 hμ0 (hμHat₀_sym n)
    have hodd : ∀ z, wHat₀ n (-z) = -wHat₀ n z :=
      c1_beltrami_odd_of_even hcd hane hlt1 hderiv hw0 hw1 (hμHat₀_even n)
    obtain ⟨_, hane_w, hcd_w, _, hderiv_w, hw_0, hw_1, _, _⟩ := hwn_c1 n
    have hsq : ∀ z, (wHat₀ n z) ^ 2 = wn n (z ^ 2) :=
      c1_sqrt_lift_sq_eq (hδn n).1 hcd_w hane_w (fun z ↦ (hμn_le n z).trans_lt hk.lt_one)
        (hμn_lo n) hderiv_w hw_0 hw_1 hcd hderiv hw0 hw1 hodd
        (fun z hz ↦ by simp [μHat₀, hz])
    exact ⟨a, hac, hane, hcd, hscd, hderiv, hw0, hw1, hodd, hinv_c, hball_c, hsq⟩
  -- Extract compact-uniform convergent subsequence for `wHat₀` and `(wHat₀ ·).symm`.
  have hbd_eq : ∀ (S : ℝ), 0 ≤ S →
      (∃ M > 0, ∀ n, ∀ z ∈ closedBall (0 : ℂ) S,
        ‖wHat₀ n z‖ ≤ M ∧ ‖(wHat₀ n).symm z‖ ≤ M) ∧
      (∀ ε > 0, ∃ δ' > 0, ∀ n, ∀ z₁ ∈ closedBall (0 : ℂ) S, ∀ z₂ ∈ closedBall (0 : ℂ) S,
        ‖z₁ - z₂‖ < δ' →
          ‖wHat₀ n z₁ - wHat₀ n z₂‖ < ε ∧ ‖(wHat₀ n).symm z₁ - (wHat₀ n).symm z₂‖ < ε) := by
    intro S hS
    obtain ⟨⟨M, hM, hb⟩, heq⟩ := exists_uniform_bounds_equicontinuous_smoothBeltrami hk hS
    refine ⟨⟨M, hM, fun n z hz ↦ ?_⟩, fun ε hε ↦ ?_⟩
    · obtain ⟨a, _, ha, hcd, _, hd, h0, h1, _, _, _, _⟩ := hc1Hat₀ n
      exact hb (μHat₀ n) (wHat₀ n) a (hμHat₀_bel n) (hμHat₀_sm n)
        ⟨(δHat₀ n)⁻¹, hR_nn n, hμHat₀_supp n⟩ hcd ha hd h0 h1 z hz
    · obtain ⟨δ', hδ', hmod⟩ := heq ε hε
      refine ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ ?_⟩
      obtain ⟨a, _, ha, hcd, _, hd, h0, h1, _, _, _, _⟩ := hc1Hat₀ n
      exact hmod (μHat₀ n) (wHat₀ n) a (hμHat₀_bel n) (hμHat₀_sm n)
        ⟨(δHat₀ n)⁻¹, hR_nn n, hμHat₀_supp n⟩ hcd ha hd h0 h1 z₁ hz₁ z₂ hz₂ hlt
  obtain ⟨φ₁, g, hφ₁, hg_cont, hg_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ (wHat₀ n : ℂ → ℂ))
      (fun n ↦ (wHat₀ n).continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS; ⟨M, hM, fun n z hz ↦ (hb n z hz).1⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm n z₁ hz₁ z₂ hz₂ hlt).1⟩)
  obtain ⟨φ₂, gInv, hφ₂, hgInv_cont, hgInv_lim⟩ :=
    exists_subseq_tendstoUniformlyOn_compact (fun n ↦ ((wHat₀ (φ₁ n)).symm : ℂ → ℂ))
      (fun n ↦ (wHat₀ (φ₁ n)).symm.continuous)
      (fun S hS ↦ let ⟨⟨M, hM, hb⟩, _⟩ := hbd_eq S hS
        ⟨M, hM, fun n z hz ↦ (hb (φ₁ n) z hz).2⟩)
      (fun S hS ε hε ↦ let ⟨_, heq⟩ := hbd_eq S hS
        let ⟨δ', hδ', hm⟩ := heq ε hε
        ⟨δ', hδ', fun n z₁ hz₁ z₂ hz₂ hlt ↦ (hm (φ₁ n) z₁ hz₁ z₂ hz₂ hlt).2⟩)
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ : StrictMono ψ := hφ₁.comp hφ₂
  have hg_lim' : ∀ K : Set ℂ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ (wHat₀ (ψ n) : ℂ → ℂ)) g atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    exact hφ₂.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hg_lim K hK) ε hε)
  have hae_ψ : ∀ᵐ z : ℂ ∂volume, Tendsto (fun n ↦ μHat₀ (ψ n) z) atTop (𝓝 (μHat z)) := by
    filter_upwards [hμHat₀_ae] with z hz
    exact hz.comp hψ.tendsto_atTop
  have hg_eq : ∀ z : ℂ, g z = planarRestriction ΦHat z :=
    identify_limit_eq_planarRestriction hk hμHat_bel (fun n ↦ hμHat₀_bel (ψ n)) hae_ψ
      (fun n ↦ let ⟨a, hac, hane, hcd, _, hd, h0, h1, _, _, _, _⟩ := hc1Hat₀ (ψ n)
        ⟨a, hac, hane, hcd, hd, h0, h1⟩)
      hg_cont hgInv_cont hg_lim' hgInv_lim hΦHat
  have hgInv_eq : gInv = ((planarHomeomorphOfFixInfty ΦHat hΦHat.map_infty).symm : ℂ → ℂ) := by
    ext u
    let fe := planarHomeomorphOfFixInfty ΦHat hΦHat.map_infty
    apply fe.injective
    rw [fe.apply_symm_apply]
    change planarRestriction ΦHat (gInv u) = u
    rw [← hg_eq (gInv u)]
    have hgi_pt : Tendsto (fun n ↦ (wHat₀ (ψ n)).symm u) atTop (𝓝 (gInv u)) :=
      (hgInv_lim {u} isCompact_singleton).tendsto_at (mem_singleton u)
    have hK_nhds : closedBall (gInv u) 1 ∈ 𝓝 (gInv u) := closedBall_mem_nhds _ one_pos
    have hev_mem : ∀ᶠ n in atTop, (wHat₀ (ψ n)).symm u ∈ closedBall (gInv u) 1 :=
      hgi_pt.eventually hK_nhds
    have hcomp_lim :
        Tendsto (fun n ↦ wHat₀ (ψ n) ((wHat₀ (ψ n)).symm u)) atTop (𝓝 (g (gInv u))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h1 : ∀ᶠ n in atTop, dist (g ((wHat₀ (ψ n)).symm u)) (g (gInv u)) < ε / 2 :=
        (hg_cont.continuousAt.tendsto.comp hgi_pt).eventually
          (Metric.ball_mem_nhds _ (half_pos hε))
      have h2 := Metric.tendstoUniformlyOn_iff.1
        (hg_lim' (closedBall (gInv u) 1) (isCompact_closedBall _ _)) (ε / 2) (half_pos hε)
      filter_upwards [hev_mem, h1, h2] with n hmem h1n h2n
      calc dist (wHat₀ (ψ n) ((wHat₀ (ψ n)).symm u)) (g (gInv u))
          ≤ dist (wHat₀ (ψ n) ((wHat₀ (ψ n)).symm u)) (g ((wHat₀ (ψ n)).symm u)) +
            dist (g ((wHat₀ (ψ n)).symm u)) (g (gInv u)) := dist_triangle _ _ _
        _ = dist (g ((wHat₀ (ψ n)).symm u)) (wHat₀ (ψ n) ((wHat₀ (ψ n)).symm u)) +
            dist (g ((wHat₀ (ψ n)).symm u)) (g (gInv u)) := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add (h2n ((wHat₀ (ψ n)).symm u) hmem) h1n
        _ = ε := add_halves ε
    have hconst : (fun n ↦ wHat₀ (ψ n) ((wHat₀ (ψ n)).symm u)) = fun _ ↦ u := by
      ext n; exact (wHat₀ (ψ n)).apply_symm_apply u
    rw [hconst] at hcomp_lim
    exact tendsto_nhds_unique hcomp_lim tendsto_const_nhds
  have hg_fun : g = planarRestriction ΦHat := funext hg_eq
  have hΦHat_sq : ∀ z, (planarRestriction ΦHat z) ^ 2 = planarRestriction Φ (z ^ 2) := fun z ↦ by
    have h1 : Tendsto (fun n ↦ (wHat₀ (ψ n) z) ^ 2) atTop (𝓝 ((planarRestriction ΦHat z) ^ 2)) := by
      have ht := (hg_lim' {z} isCompact_singleton).tendsto_at (mem_singleton z)
      rw [hg_eq z] at ht
      exact ht.pow 2
    have h2 : Tendsto (fun n ↦ wn (ψ n) (z ^ 2)) atTop (𝓝 (planarRestriction Φ (z ^ 2))) :=
      ((hwn_lim {z ^ 2} isCompact_singleton).tendsto_at (mem_singleton _)).comp hψ.tendsto_atTop
    have heq : (fun n ↦ (wHat₀ (ψ n) z) ^ 2) = (fun n ↦ wn (ψ n) (z ^ 2)) := by
      ext n
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hsq⟩ := hc1Hat₀ (ψ n)
      exact hsq z
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hΦHat_odd : ∀ z, planarRestriction ΦHat (-z) = -planarRestriction ΦHat z := fun z ↦ by
    have h1 : Tendsto (fun n ↦ wHat₀ (ψ n) (-z)) atTop (𝓝 (planarRestriction ΦHat (-z))) := by
      have ht := (hg_lim' {-z} isCompact_singleton).tendsto_at (mem_singleton _)
      rwa [hg_eq (-z)] at ht
    have h2 : Tendsto (fun n ↦ -wHat₀ (ψ n) z) atTop (𝓝 (-planarRestriction ΦHat z)) := by
      have ht := (hg_lim' {z} isCompact_singleton).tendsto_at (mem_singleton _)
      rw [hg_eq z] at ht
      exact ht.neg
    have heq : (fun n ↦ wHat₀ (ψ n) (-z)) = (fun n ↦ -wHat₀ (ψ n) z) := by
      ext n
      obtain ⟨_, _, _, _, _, _, _, _, hodd, _, _, _⟩ := hc1Hat₀ (ψ n)
      exact hodd z
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  refine ⟨μHat, ΦHat, hΦHat, fun n ↦ μHat₀ (ψ n), fun n ↦ δHat₀ (ψ n), fun n ↦ wHat₀ (ψ n),
    fun n ↦ (hc1Hat₀ (ψ n)).choose, hμHat_isSym, fun n ↦ hδHat₀ (ψ n),
    fun n ↦ hμHat₀_bel (ψ n), fun n ↦ hμHat₀_le (ψ n), fun n ↦ hμHat₀_lo (ψ n),
    fun n ↦ hμHat₀_supp (ψ n), hae_ψ, fun n ↦ ?_, hΦHat_sq, hΦHat_odd, ?_, ?_⟩
  · obtain ⟨hac, hane, hcd, hscd, hd, h0, h1, hodd, hinv_c, hball_c, _⟩ :=
      (hc1Hat₀ (ψ n)).choose_spec
    exact ⟨hac, hane, hcd, hscd, hd, h0, h1, hodd, hinv_c, hball_c⟩
  · intro K hK; rw [← hg_fun]; exact hg_lim' K hK
  · intro K hK; rw [← hgInv_eq]; exact hgInv_lim K hK

end PaperLib.Complex

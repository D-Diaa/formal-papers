/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.WeylLocalization
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Littlewood–Paley Frequency Decomposition for the Fefferman–Phong Bound

This module connects a uniform scalar symbol `a : Symbol n ℂ ℂ 2` with the phase-space Weyl
calculus and performs the dyadic frequency-shell decomposition reducing the Fefferman–Phong lower
bound to the semiclassical class `S(R⁴, R⁻² |dz|²)`.

## Main results

* `TauCeti.Symbol.symbolRealPhase`: the real-valued phase-space symbol
  `(x, ζ) ↦ (a.coefficient (x, (2π) • ζ) 1).re`.
* `TauCeti.Symbol.symbolRealPhase_mixedCrossDeriv_sq_S00`: `L² (symbolRealPhase a)` belongs to
  `S⁰₀,₀`, feeding the Kohn–Nirenberg vs. Weyl comparison `re_quadTau_one_sub_half`.
* `TauCeti.Symbol.lpRootSchwartz` and `TauCeti.Symbol.lpEnlarged`: smooth compactly supported
  dyadic square-root multipliers `φ_j` (`∑ φ_j² = 1`) and nonnegative enlarged cutoffs `χ_j`
  (`χ_j φ_j² = φ_j²`, overlap `≤ 6`) with exact high-frequency self-similarity
  `lpRoot n (m + 2) ξ = lpRoot n 2 ((2 ^ m)⁻¹ • ξ)`.
* `TauCeti.Symbol.exists_lp_conv_remainder_S00`: uniform-in-`N` `C^{2n+1}` `S⁰₀,₀` bound on the
  summed spatial-convolution localization remainders.
* `TauCeti.Symbol.exists_lp_rescaled_S4_bounds`: uniform `S(s_j⁴, s_j⁻² |dz|²)` derivative bounds
  for the symplectically rescaled shell symbols `b_j` at scale `s_j = 2^{j/2}`.
* `TauCeti.Symbol.lp_plancherel_sum_le` and `TauCeti.Symbol.tendsto_quadHalf_lp_partial`:
  Plancherel `L²` sum bound and dominated convergence of the partial Littlewood–Paley quadratic
  forms.
-/

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped FourierTransform ContDiff ComplexInnerProductSpace SchwartzMap

namespace TauCeti.Symbol

section PolymorphicHelpers

/-- Polymorphic right-slice smoothness helper avoiding concrete `CoordinateSpace` `whnf` blowup. -/
theorem contDiff_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ m (fun p : E₁ × E₂ ↦ f p.1 p.2)) (x : E₁) :
    ContDiff ℝ m (f x) :=
  hf.comp (contDiff_prodMk_right x)

/-- Second-order Taylor formula with integral remainder on `[0, 1]` for a `C²` function. -/
theorem taylor_order_two_integral_rem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (z v : E) :
    f (z + v) - f z - fderiv ℝ f z v =
      ∫ t in (0 : ℝ)..1, (1 - t) * iteratedFDeriv ℝ 2 f (z + t • v) ![v, v] := by
  let g : ℝ → ℝ := fun t ↦ f (z + t • v)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ f (z + t • v) v
  let g'' : ℝ → ℝ := fun t ↦ iteratedFDeriv ℝ 2 f (z + t • v) ![v, v]
  have hline : ContDiff ℝ 2 (fun t : ℝ ↦ z + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add z
    exact ((hf.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt).comp_hasDerivAt t h1
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ z + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add z
    have hfd_cd : ContDiff ℝ 1 (fderiv ℝ f) :=
      hf.fderiv_right (m := 1) (by norm_num)
    have h2 : HasFDerivAt (fun w : E ↦ fderiv ℝ f w v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) (z + t • v)))
        (z + t • v) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp (z + t • v)
        (hfd_cd.contDiffAt.differentiableAt (by norm_num)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    have hval : ((ContinuousLinearMap.apply ℝ ℝ v).comp
        (fderiv ℝ (fderiv ℝ f) (z + t • v))) v = g'' t := by
      dsimp only [g'']
      rw [iteratedFDeriv_two_apply]
      rfl
    rwa [hval] at h3
  have hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 - s) * g' s + g s) ((1 - t) * g'' t) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hprod := hsub.mul (hg'_deriv t)
    have htot := hprod.add (hg_deriv t)
    convert htot using 1
    ring
  have hg''_cont : Continuous (fun t : ℝ ↦ (1 - t) * g'' t) := by
    have h2 : Continuous (iteratedFDeriv ℝ 2 f) :=
      hf.continuous_iteratedFDeriv (m := 2) le_rfl
    exact (continuous_const.sub continuous_id).mul
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![v, v]).continuous.comp
        (h2.comp hline.continuous))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hg''_cont.intervalIntegrable 0 1)
  have hval0 : (1 - (0 : ℝ)) * g' 0 + g 0 = fderiv ℝ f z v + f z := by
    simp [g, g']
  have hval1 : (1 - (1 : ℝ)) * g' 1 + g 1 = f (z + v) := by
    simp [g]
  rw [hval1, hval0] at hftc
  linarith


/-- Polymorphic slice `iteratedFDeriv` in the second argument of a jointly `C^m` map. -/
theorem iteratedFDeriv_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ m (fun p : E₁ × E₂ ↦ f p.1 p.2)) (x : E₁) (y : E₂) :
    iteratedFDeriv ℝ k (f x) y =
      (iteratedFDeriv ℝ k (fun p : E₁ × E₂ ↦ f p.1 p.2) (x, y)).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂) := by
  let ι : E₂ →L[ℝ] E₁ × E₂ := ContinuousLinearMap.inr ℝ E₁ E₂
  let g : E₁ × E₂ → F := fun q ↦ (fun p : E₁ × E₂ ↦ f p.1 p.2) ((x, 0) + q)
  have h1 : f x = g ∘ ι := by funext η; simp [g, ι]
  have hg_cd : ContDiff ℝ m g := hf.comp (contDiff_const.add contDiff_id)
  rw [h1, ι.iteratedFDeriv_comp_right (hg_cd.of_le hk) y le_rfl]
  have hg_eq : iteratedFDeriv ℝ k g (ι y) =
      iteratedFDeriv ℝ k (fun p : E₁ × E₂ ↦ f p.1 p.2) ((x, 0) + ι y) :=
    iteratedFDeriv_comp_add_left (n := k) (f := fun p : E₁ × E₂ ↦ f p.1 p.2) (x, 0) (ι y)
  rw [hg_eq]
  simp [ι]

/-- Joint continuity of the second-variable `k`-th Fréchet derivative of a jointly `C^m` map. -/
theorem continuous_iteratedFDeriv_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : WithTop ℕ∞} {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ m (fun p : E₁ × E₂ ↦ f p.1 p.2)) :
    Continuous (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ k (f p.1) p.2) := by
  have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ k (f p.1) p.2) = fun p ↦
      (iteratedFDeriv ℝ k (fun q : E₁ × E₂ ↦ f q.1 q.2) p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂) :=
    funext fun p ↦ iteratedFDeriv_snd_of_joint hk hf p.1 p.2
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ E₁ E₂)).continuous.comp
    (hf.continuous_iteratedFDeriv (m := k) hk)

/-- Smoothness of the second-variable `k`-th Fréchet derivative of a jointly smooth map. -/
theorem contDiff_iteratedFDeriv_snd_of_joint
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {f : E₁ → E₂ → F}
    (hf : ContDiff ℝ ∞ (fun p : E₁ × E₂ ↦ f p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ k (f p.1) p.2) := by
  have heq : (fun p : E₁ × E₂ ↦ iteratedFDeriv ℝ k (f p.1) p.2) = fun p ↦
      (iteratedFDeriv ℝ k (fun q : E₁ × E₂ ↦ f q.1 q.2) p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.inr ℝ E₁ E₂) :=
    funext fun p ↦ iteratedFDeriv_snd_of_joint (mod_cast le_top) hf p.1 p.2
  rw [heq]
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin k ↦ ContinuousLinearMap.inr ℝ E₁ E₂)).contDiff.comp
    (hf.iteratedFDeriv_right (m := ∞) (by simp))

end PolymorphicHelpers


/-! ### Phase-space symbol representation and coordinate derivative bounds -/

section SymbolRealPhase

/-- First-half phase-space projection `z ↦ phaseFst z` as a continuous linear map. -/
noncomputable def phaseFstCLM (n : ℕ) : CoordinateSpace (n + n) →L[ℝ] CoordinateSpace n :=
  (ContinuousLinearMap.fst ℝ (CoordinateSpace n) (CoordinateSpace n)).comp
    (phaseJoin n).symm.toContinuousLinearMap

@[simp]
theorem phaseFstCLM_apply (n : ℕ) (z : CoordinateSpace (n + n)) :
    phaseFstCLM n z = phaseFst z := by
  have h : (phaseJoin n).symm z = (phaseFst z, phaseSnd z) :=
    (phaseJoin n).symm_apply_eq.2 (phaseJoin_phaseFst_phaseSnd z).symm
  simp only [phaseFstCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h]
  rfl

/-- Second-half phase-space projection `z ↦ phaseSnd z` as a continuous linear map. -/
noncomputable def phaseSndCLM (n : ℕ) : CoordinateSpace (n + n) →L[ℝ] CoordinateSpace n :=
  (ContinuousLinearMap.snd ℝ (CoordinateSpace n) (CoordinateSpace n)).comp
    (phaseJoin n).symm.toContinuousLinearMap

@[simp]
theorem phaseSndCLM_apply (n : ℕ) (z : CoordinateSpace (n + n)) :
    phaseSndCLM n z = phaseSnd z := by
  have h : (phaseJoin n).symm z = (phaseFst z, phaseSnd z) :=
    (phaseJoin n).symm_apply_eq.2 (phaseJoin_phaseFst_phaseSnd z).symm
  simp only [phaseSndCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h]
  rfl

theorem opNorm_phaseSndCLM_le (n : ℕ) : ‖phaseSndCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
    simpa only [phaseSndCLM_apply, one_mul] using norm_phaseSnd_le w

/-- The real-valued phase-space symbol associated with a scalar symbol `a : Symbol n ℂ ℂ 2`,
evaluated in the `(2π)`-rescaled Weyl frequency convention `ξ = (2π) • ζ`. -/
noncomputable def symbolRealPhase {n : ℕ} (a : Symbol n ℂ ℂ 2) (z : CoordinateSpace (n + n)) : ℝ :=
  (a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1).re

@[simp]
theorem symbolRealPhase_apply {n : ℕ} (a : Symbol n ℂ ℂ 2) (z : CoordinateSpace (n + n)) :
    symbolRealPhase a z = (a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1).re := by rfl

/-- If `a` is pointwise self-adjoint, then `symbolRealPhase a` equals `a.coefficient (x, 2π ζ) 1`
in `ℂ`. -/
theorem symbolRealPhase_ofReal_eq {n : ℕ} (a : Symbol n ℂ ℂ 2)
    (hadj : ∀ p, (a.coefficient p).adjoint = a.coefficient p)
    (z : CoordinateSpace (n + n)) :
    (symbolRealPhase a z : ℂ) = a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1 := by
  have him : (a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1).im = 0 := by
    have h1 : starRingEnd ℂ ((a.coefficient (phaseFst z, (2 * π) • phaseSnd z)).adjoint 1) =
        a.coefficient (phaseFst z, (2 * π) • phaseSnd z) 1 := by
      have h := ContinuousLinearMap.adjoint_inner_left
        (a.coefficient (phaseFst z, (2 * π) • phaseSnd z)) 1 1
      simpa [RCLike.inner_apply] using h
    rw [hadj] at h1
    exact Complex.conj_eq_iff_im.1 h1
  exact Complex.ext (by simp [symbolRealPhase]) (by simp [him])

/-- `symbolRealPhase a` is smooth. -/
theorem contDiff_symbolRealPhase {n : ℕ} (a : Symbol n ℂ ℂ 2) :
    ContDiff ℝ ∞ (symbolRealPhase a) := by
  let L : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)
  have hcomp : symbolRealPhase a =
      L ∘ a.coefficient ∘ fun z : CoordinateSpace (n + n) ↦
        (phaseFst z, (2 * π) • phaseSnd z) := by rfl
  rw [hcomp]
  exact L.contDiff.comp (a.contDiff_coefficient.comp
    (contDiff_phaseFst.prodMk (contDiff_phaseSnd.const_smul (2 * π))))

/-- Rescaled phase-space map `z ↦ (sx • phaseFst z, sζ • phaseSnd z)`. -/
private noncomputable def phaseScaleCLM (n : ℕ) (sx sζ : ℝ) :
    CoordinateSpace (n + n) →L[ℝ] CoordinateSpace n × CoordinateSpace n :=
  (sx • phaseFstCLM n).prod (sζ • phaseSndCLM n)

private lemma phaseScaleCLM_apply (n : ℕ) (sx sζ : ℝ) (z : CoordinateSpace (n + n)) :
    phaseScaleCLM n sx sζ z = (sx • phaseFst z, sζ • phaseSnd z) := by
  simp only [phaseScaleCLM, ContinuousLinearMap.prod_apply, smul_apply,
    phaseFstCLM_apply, phaseSndCLM_apply]

/-- Map `Fin (n + n)` to `Fin n ⊕ Fin n` separating position (`castAdd`) and frequency
(`natAdd`) indices. -/
def finAddToSum {n : ℕ} : Fin (n + n) → Fin n ⊕ Fin n :=
  Fin.addCases Sum.inl Sum.inr

@[simp]
theorem finAddToSum_castAdd {n : ℕ} (i : Fin n) :
    finAddToSum (Fin.castAdd n i) = Sum.inl i := by
  exact Fin.addCases_left i

theorem finAddToSum_natAdd {n : ℕ} (i : Fin n) :
    finAddToSum (Fin.natAdd n i) = Sum.inr i := by
  exact Fin.addCases_right i

private lemma phaseScaleCLM_single (n : ℕ) (sx sζ : ℝ) (j : Fin (n + n)) :
    phaseScaleCLM n sx sζ (EuclideanSpace.single j (1 : ℝ)) =
      (match finAddToSum j with | Sum.inl _ => sx | Sum.inr _ => sζ) •
        mixedDirection (finAddToSum j) := by
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
  · simp only [finAddToSum_castAdd, mixedDirection_inl, phaseScaleCLM_apply]
    have h1 : phaseFst (EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ)) =
        EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp only [phaseFst_apply, EuclideanSpace.single, PiLp.single_apply, Fin.castAdd_inj]
    have h2 : phaseSnd (EuclideanSpace.single (Fin.castAdd n i) (1 : ℝ)) = 0 := by
      ext k; simp only [phaseSnd_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply,
        ite_eq_right_iff]
      intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
    rw [h1, h2, smul_zero, Prod.smul_mk, smul_zero]
  · simp only [finAddToSum_natAdd, mixedDirection_inr, phaseScaleCLM_apply]
    have h1 : phaseFst (EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ)) = 0 := by
      ext k; simp only [phaseFst_apply, EuclideanSpace.single, PiLp.single_apply, PiLp.zero_apply,
        ite_eq_right_iff]
      intro h; exact absurd (congrArg Fin.val h) (by simp; omega)
    have h2 : phaseSnd (EuclideanSpace.single (Fin.natAdd n i) (1 : ℝ)) =
        EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp only [phaseSnd_apply, EuclideanSpace.single, PiLp.single_apply, Fin.natAdd_inj]
    rw [h1, h2, smul_zero, Prod.smul_mk, smul_zero]

/-- Exact formula for any coordinate derivative of `F ∘ phaseScaleCLM n sx sζ` in terms of
`mixedDeriv`. -/
private lemma coordinateDeriv_comp_phaseScaleCLM {n : ℕ} {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {F : CoordinateSpace n × CoordinateSpace n → A} (hF : ContDiff ℝ ∞ F)
    (sx sζ : ℝ) (w : List (Fin (n + n))) (z : CoordinateSpace (n + n)) :
    let ws := w.map finAddToSum
    let α := ws.filterMap Sum.getLeft?
    let β := ws.filterMap Sum.getRight?
    coordinateDeriv w (F ∘ phaseScaleCLM n sx sζ) z =
      (sx ^ α.length * sζ ^ β.length) •
        mixedDeriv α β F (sx • phaseFst z) (sζ • phaseSnd z) := by
  intro ws α β
  have hcomp_cd : ContDiff ℝ w.length (F ∘ phaseScaleCLM n sx sζ) :=
    (hF.of_le (mod_cast le_top)).comp (phaseScaleCLM n sx sζ).contDiff
  rw [coordinateDeriv_eq_iteratedFDeriv w hcomp_cd z]
  rw [(phaseScaleCLM n sx sζ).iteratedFDeriv_comp_right hF z (mod_cast le_top)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  let c : Fin w.length → ℝ := fun i ↦
    match finAddToSum (w.get i) with | Sum.inl _ => sx | Sum.inr _ => sζ
  have hvec : (fun i : Fin w.length ↦
      phaseScaleCLM n sx sζ (EuclideanSpace.single (w.get i) (1 : ℝ))) =
      fun i ↦ c i • mixedDirection (finAddToSum (w.get i)) := by
    funext i; exact phaseScaleCLM_single n sx sζ (w.get i)
  rw [hvec, ContinuousMultilinearMap.map_smul_univ]
  have hprod : ∏ i : Fin w.length, c i = sx ^ α.length * sζ ^ β.length := by
    dsimp only [c, α, β, ws]
    clear hF hcomp_cd hvec c α β ws
    induction w with
    | nil => simp
    | cons j rest ih =>
      simp only [List.length_cons, List.map_cons, List.filterMap_cons]
      rw [Fin.prod_univ_succ]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
        Fin.val_succ, List.getElem_cons_succ]
      have htail : (∏ i : Fin rest.length,
          match finAddToSum rest[i.val] with | Sum.inl _ => sx | Sum.inr _ => sζ) =
          sx ^ ((rest.map finAddToSum).filterMap Sum.getLeft?).length *
            sζ ^ ((rest.map finAddToSum).filterMap Sum.getRight?).length := by
        simpa [List.get_eq_getElem] using ih
      rw [htail]
      cases finAddToSum j with
      | inl _ => simp [Sum.getLeft?, Sum.getRight?, pow_succ]; ring
      | inr _ => simp [Sum.getLeft?, Sum.getRight?, pow_succ]; ring
  rw [hprod]
  congr 1
  have hdirs : (fun i : Fin w.length ↦ mixedDirection (finAddToSum (w.get i))) =
      fun i : Fin w.length ↦ (ws.map mixedDirection).get (i.cast (by simp [ws])) := by
    funext i; simp [ws]
  have hval : iteratedFDeriv ℝ w.length F (phaseScaleCLM n sx sζ z)
      (fun i ↦ mixedDirection (finAddToSum (w.get i))) =
      iteratedFDerivAlong ℝ (ws.map mixedDirection) F (phaseScaleCLM n sx sζ z) := by
    have hof := iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (f := F) (hF.of_le (mod_cast le_top))
      (fun i : Fin w.length ↦ mixedDirection (finAddToSum (w.get i))) (phaseScaleCLM n sx sζ z)
    rw [← hof]
    congr 1
    apply List.ext_getElem
    · simp [ws]
    · intro i h1 h2; simp [ws]
  rw [hval, iteratedFDerivAlong_map_mixedDirection ws (hF.of_le (mod_cast le_top)),
    phaseScaleCLM_apply]

/-- Norm bound for any coordinate derivative of `symbolRealPhase a ∘ phaseScale` from `a.IsUniform`.
For any word `w` with `α` position letters and `β` frequency letters:
`‖∂^w (F ∘ phaseScaleCLM sx sζ) z‖ ≤ C * |sx|^|α| * |sζ|^|β| * (1 + ‖sζ • ζ‖²)^((2 - |β|)/2)`. -/
private lemma exists_norm_coordinateDeriv_symbolRealPhase_scale_le {n : ℕ}
    (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) (w : List (Fin (n + n))) :
    let ws := w.map finAddToSum
    let α := ws.filterMap Sum.getLeft?
    let β := ws.filterMap Sum.getRight?
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sx sζ : ℝ) (z : CoordinateSpace (n + n)),
      ‖coordinateDeriv w
          (fun y ↦ (a.coefficient (phaseScaleCLM n sx sζ y) 1).re) z‖ ≤
        C * |sx| ^ α.length * |sζ| ^ β.length *
          (1 + ‖sζ • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - β.length) / 2) := by
  intro ws α β
  let L : (ℂ →L[ℂ] ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).restrictScalars ℝ)
  have hL_norm : ∀ T : ℂ →L[ℂ] ℂ, ‖L T‖ ≤ ‖T‖ := fun T ↦ by
    change |(T 1).re| ≤ ‖T‖
    calc |(T 1).re| ≤ ‖T 1‖ := Complex.abs_re_le_norm (T 1)
      _ ≤ ‖T‖ * ‖(1 : ℂ)‖ := T.le_opNorm 1
      _ = ‖T‖ := by simp
  let F : CoordinateSpace n × CoordinateSpace n → ℝ := fun p ↦ L (a.coefficient p)
  have hF_cd : ContDiff ℝ ∞ F := L.contDiff.comp a.contDiff_coefficient
  obtain ⟨C, hC0, hC⟩ := isUniform_iff.1 ha α β
  refine ⟨C, hC0, fun sx sζ z ↦ ?_⟩
  have hcd := coordinateDeriv_comp_phaseScaleCLM hF_cd sx sζ w z
  change ‖coordinateDeriv w (F ∘ phaseScaleCLM n sx sζ) z‖ ≤ _
  rw [hcd, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  have hmd : mixedDeriv α β F (sx • phaseFst z) (sζ • phaseSnd z) =
      L (mixedDeriv α β a.coefficient (sx • phaseFst z) (sζ • phaseSnd z)) :=
    L.mixedDeriv_comp_left a.contDiff_coefficient α β _ _
  rw [hmd]
  calc |sx| ^ α.length * |sζ| ^ β.length *
        ‖L (mixedDeriv α β a.coefficient (sx • phaseFst z) (sζ • phaseSnd z))‖
      ≤ |sx| ^ α.length * |sζ| ^ β.length *
          ‖mixedDeriv α β a.coefficient (sx • phaseFst z) (sζ • phaseSnd z)‖ :=
        mul_le_mul_of_nonneg_left (hL_norm _) (by positivity)
    _ ≤ |sx| ^ α.length * |sζ| ^ β.length *
          (C * (1 + ‖sζ • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - β.length) / 2)) :=
        mul_le_mul_of_nonneg_left (hC _ _) (by positivity)
    _ = C * |sx| ^ α.length * |sζ| ^ β.length *
          (1 + ‖sζ • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - β.length) / 2) := by ring

/-- Uniform weighted derivative bound for any coordinate derivative `coordinateDeriv w` of
`symbolRealPhase a`: if `w` contains `b` frequency indices, then every `k`-th Fréchet derivative
is bounded by `C * (1 + ‖(2π) • phaseSnd z‖²)^((2 - b)/2)`. -/
theorem exists_norm_iteratedFDeriv_coordinateDeriv_symbolRealPhase_le {n : ℕ}
    (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) (w : List (Fin (n + n))) (k : ℕ) :
    let b := (w.map finAddToSum).filterMap Sum.getRight? |>.length
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k (coordinateDeriv w (symbolRealPhase a)) z‖ ≤
        C * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - b) / 2) := by
  intro b
  have hword : ∀ r : Fin k → Fin (n + n), ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ z,
      ‖coordinateDeriv (List.ofFn r ++ w) (symbolRealPhase a) z‖ ≤
        Cr * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - b) / 2) := fun r ↦ by
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_coordinateDeriv_symbolRealPhase_scale_le a ha (List.ofFn r ++ w)
    set ws := (List.ofFn r ++ w).map finAddToSum
    set α := ws.filterMap Sum.getLeft?
    set β := ws.filterMap Sum.getRight?
    have hb_le : b ≤ β.length := by
      have hlen : β.length =
          ((List.ofFn r).map finAddToSum |>.filterMap Sum.getRight?).length + b := by
        simp only [β, ws, b, List.map_append, List.filterMap_append, List.length_append]
      omega
    refine ⟨C * |1| ^ α.length * |2 * π| ^ β.length, by positivity, fun z ↦ ?_⟩
    have h1 := hC 1 (2 * π) z
    have hfn : (fun y ↦ (a.coefficient (phaseScaleCLM n 1 (2 * π) y) 1).re) =
        symbolRealPhase a := by
      funext y; simp [phaseScaleCLM_apply, symbolRealPhase]
    rw [hfn] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖(2 * π) • phaseSnd z‖]) ?_
    have hb_r : (b : ℝ) ≤ (β.length : ℝ) := by exact_mod_cast hb_le
    linarith
  choose Cr hCr0 hCr using hword
  refine ⟨∑ r : Fin k → Fin (n + n), Cr r, Finset.sum_nonneg fun r _ ↦ hCr0 r, fun z ↦ ?_⟩
  have hcd_smooth : ContDiff ℝ k (coordinateDeriv w (symbolRealPhase a)) :=
    (contDiff_symbolRealPhase a).coordinateDeriv w |>.of_le (mod_cast le_top)
  calc ‖iteratedFDeriv ℝ k (coordinateDeriv w (symbolRealPhase a)) z‖
      ≤ ∑ r : Fin k → Fin (n + n),
          ‖coordinateDeriv (List.ofFn r) (coordinateDeriv w (symbolRealPhase a)) z‖ :=
        norm_iteratedFDeriv_le_sum_coordinateDeriv hcd_smooth z
    _ = ∑ r : Fin k → Fin (n + n),
          ‖coordinateDeriv (List.ofFn r ++ w) (symbolRealPhase a) z‖ := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [coordinateDeriv_append]
    _ ≤ ∑ r : Fin k → Fin (n + n),
          Cr r * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - b) / 2) :=
        Finset.sum_le_sum fun r _ ↦ hCr r z
    _ = (∑ r : Fin k → Fin (n + n), Cr r) *
          (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) ^ (((2 : ℝ) - b) / 2) := by
        rw [Finset.sum_mul]

/-- Every derivative of `symbolRealPhase a` grows at most quadratically in `phaseSnd z`. -/
theorem exists_norm_iteratedFDeriv_symbolRealPhase_le {n : ℕ}
    (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k (symbolRealPhase a) z‖ ≤ C * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_norm_iteratedFDeriv_coordinateDeriv_symbolRealPhase_le a ha [] k
  refine ⟨C, hC0, fun z ↦ ?_⟩
  simpa using hC z

/-- Polynomial growth bounds for `symbolRealPhase a` up to order `4`, matching the hypothesis of
`re_quadTau_one_sub_half`. -/
theorem symbolRealPhase_poly_bounds {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) :
    ∀ k ≤ 4, ∃ C M, ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k (symbolRealPhase a) z‖ ≤ C * (1 + ‖z‖) ^ M := by
  intro k _
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_symbolRealPhase_le a ha k
  refine ⟨C * (1 + (2 * π) ^ 2), 2, fun z ↦ (hC z).trans ?_⟩
  have h1 : 1 + ‖(2 * π) • phaseSnd z‖ ^ 2 ≤ (1 + (2 * π) ^ 2) * (1 + ‖z‖) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hsnd : ‖phaseSnd z‖ ≤ ‖z‖ := norm_phaseSnd_le z
    have hsq : ‖phaseSnd z‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr
    have h1z : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
    have hz2 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg (2 * π)]
  calc C * (1 + ‖(2 * π) • phaseSnd z‖ ^ 2)
      ≤ C * ((1 + (2 * π) ^ 2) * (1 + ‖z‖) ^ 2) := mul_le_mul_of_nonneg_left h1 hC0
    _ = C * (1 + (2 * π) ^ 2) * (1 + ‖z‖) ^ 2 := by ring

/-- `L² (symbolRealPhase a)` belongs to `S⁰₀,₀`: it is smooth and uniformly bounded together with
all derivatives up to any order `K`. -/
theorem symbolRealPhase_mixedCrossDeriv_sq_S00 {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (K : ℕ) :
    let g := mixedCrossDeriv (A := ℝ) (mixedCrossDeriv (A := ℝ) (symbolRealPhase a))
    ContDiff ℝ ∞ g ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ K, ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k g z‖ ≤ B := by
  intro g
  have hg_eq : g = fun z ↦ ∑ j : Fin n, ∑ i : Fin n,
      coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i]
        (symbolRealPhase a) z := by
    funext z
    dsimp only [g]
    rw [mixedCrossDeriv_apply]
    have hinner : mixedCrossDeriv (A := ℝ) (symbolRealPhase a) =
        fun w ↦ ∑ i : Fin n,
          coordinateDeriv [Fin.castAdd n i, Fin.natAdd n i] (symbolRealPhase a) w :=
      funext fun w ↦ mixedCrossDeriv_apply _ w
    rw [hinner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : (fun w ↦ ∑ i : Fin n,
        coordinateDeriv [Fin.castAdd n i, Fin.natAdd n i] (symbolRealPhase a) w) =
        ∑ i : Fin n,
          coordinateDeriv [Fin.castAdd n i, Fin.natAdd n i] (symbolRealPhase a) := by
      funext w; simp
    rw [hsum, coordinateDeriv_sum]
    · simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← coordinateDeriv_append]; rfl
    · intro i _
      exact ((contDiff_symbolRealPhase a).coordinateDeriv _).of_le (mod_cast le_top)
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [hg_eq]
    exact ContDiff.sum fun j _ ↦ ContDiff.sum fun i _ ↦
      (contDiff_symbolRealPhase a).coordinateDeriv _
  refine ⟨hg_cd, ?_⟩
  have hterm : ∀ (j i : Fin n) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : CoordinateSpace (n + n),
      ‖iteratedFDeriv ℝ k
        (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i]
          (symbolRealPhase a)) z‖ ≤ C := fun j i k ↦ by
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_iteratedFDeriv_coordinateDeriv_symbolRealPhase_le a ha
        [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i] k
    have hb : (([Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i].map
        finAddToSum).filterMap Sum.getRight?).length = 2 := by
      simp only [List.map_cons, List.map_nil, finAddToSum_castAdd, finAddToSum_natAdd,
        List.filterMap_cons, List.filterMap_nil, Sum.getRight?_inl, Sum.getRight?_inr,
        List.length_cons, List.length_nil]
    refine ⟨C, hC0, fun z ↦ ?_⟩
    have hz := hC z
    rw [hb] at hz
    simpa using hz
  choose C hC0 hC using hterm
  refine ⟨∑ k ∈ Finset.range (K + 1), ∑ j : Fin n, ∑ i : Fin n, C j i k,
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hC0 j i k,
    fun k hk z ↦ ?_⟩
  have hfg_sum : iteratedFDeriv ℝ k g z = ∑ j : Fin n, ∑ i : Fin n,
      iteratedFDeriv ℝ k
        (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i]
          (symbolRealPhase a)) z := by
    rw [hg_eq, iteratedFDeriv_fun_sum_apply fun j _ ↦
      ((ContDiff.sum fun i _ ↦ (contDiff_symbolRealPhase a).coordinateDeriv _).of_le
        (mod_cast le_top)).contDiffAt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact iteratedFDeriv_fun_sum_apply (fun i _ ↦
      (((contDiff_symbolRealPhase a).coordinateDeriv _).of_le (mod_cast le_top)).contDiffAt)
  rw [hfg_sum]
  calc ‖∑ j : Fin n, ∑ i : Fin n, iteratedFDeriv ℝ k
          (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i]
            (symbolRealPhase a)) z‖
      ≤ ∑ j : Fin n, ∑ i : Fin n, ‖iteratedFDeriv ℝ k
          (coordinateDeriv [Fin.castAdd n j, Fin.natAdd n j, Fin.castAdd n i, Fin.natAdd n i]
            (symbolRealPhase a)) z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, C j i k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hC j i k z
    _ ≤ ∑ m ∈ Finset.range (K + 1), ∑ j : Fin n, ∑ i : Fin n, C j i m :=
        Finset.single_le_sum
          (f := fun m ↦ ∑ j : Fin n, ∑ i : Fin n, C j i m)
          (fun m _ ↦ Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ hC0 j i m)
          (Finset.mem_range.2 (by omega))

end SymbolRealPhase

/-! ### Dyadic Littlewood–Paley square-root partition and enlarged cutoffs -/

section LittlewoodPaleyRoot

/-- Canonical smooth radial bump function on `CoordinateSpace n` with `rIn = 1`, `rOut = 2`. -/
noncomputable def lpBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

@[simp]
theorem lpBump_rIn (n : ℕ) : (lpBump n).rIn = 1 := by rfl

@[simp]
theorem lpBump_rOut (n : ℕ) : (lpBump n).rOut = 2 := by rfl

/-- The `j`-th piece of the inhomogeneous Littlewood–Paley partition for `lpBump n`. -/
noncomputable def lpPiece (n j : ℕ) (ξ : CoordinateSpace n) : ℝ :=
  (lpBump n).inhomogeneousLittlewoodPaley j ξ

@[simp]
theorem lpPiece_apply (n j : ℕ) (ξ : CoordinateSpace n) :
    lpPiece n j ξ = (lpBump n).inhomogeneousLittlewoodPaley j ξ := by rfl

theorem lpPiece_eq_zero_of_le_norm {n j : ℕ} {ξ : CoordinateSpace n}
    (hξ : 2 ^ (j + 1) ≤ ‖ξ‖) : lpPiece n j ξ = 0 :=
  (lpBump n).inhomogeneousLittlewoodPaley_eq_zero_of_le_norm (by
    simpa [lpBump_rOut, pow_succ] using hξ)

theorem lpPiece_succ_eq_zero_of_norm_le {n j : ℕ} {ξ : CoordinateSpace n}
    (hξ : ‖ξ‖ ≤ 2 ^ j) : lpPiece n (j + 1) ξ = 0 :=
  (lpBump n).inhomogeneousLittlewoodPaley_succ_eq_zero_of_norm_le (by
    simpa [lpBump_rIn] using hξ)

/-- Exact overlap `L = 2` for `lpPiece`: pieces whose indices differ by at least `2` have
disjoint supports. -/
theorem lpPiece_mul_eq_zero {n j k : ℕ} (hjk : j + 2 ≤ k) (ξ : CoordinateSpace n) :
    lpPiece n j ξ * lpPiece n k ξ = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
  rcases le_or_gt ‖ξ‖ (2 ^ k') with hle | hgt
  · rw [lpPiece_succ_eq_zero_of_norm_le hle, mul_zero]
  · have h1 : (2 : ℝ) ^ (j + 1) ≤ 2 ^ k' := pow_le_pow_right₀ one_le_two (by omega)
    rw [lpPiece_eq_zero_of_le_norm (h1.trans hgt.le), zero_mul]

/-- The sum of squares `∑' j, lpPiece n j ξ ^ 2`. -/
noncomputable def lpSumSq (n : ℕ) (ξ : CoordinateSpace n) : ℝ :=
  ∑' j : ℕ, lpPiece n j ξ ^ 2

@[simp]
theorem lpSumSq_apply (n : ℕ) (ξ : CoordinateSpace n) :
    lpSumSq n ξ = ∑' j : ℕ, lpPiece n j ξ ^ 2 := by rfl

/-- Locally around any `ξ`, only finitely many `lpPiece` terms are nonzero. -/
private lemma lpSumSq_eventuallyEq_sum (n : ℕ) (ξ : CoordinateSpace n) :
    ∃ M : ℕ, lpSumSq n =ᶠ[𝓝 ξ] fun η ↦ ∑ j ∈ Finset.range (M + 1), lpPiece n j η ^ 2 := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (‖ξ‖ + 1) (one_lt_two (α := ℝ))
  refine ⟨M, Filter.eventually_of_mem (Metric.ball_mem_nhds ξ zero_lt_one) fun η hη ↦ ?_⟩
  have hη_le : ‖η‖ ≤ 2 ^ M := by
    have hdist : ‖η - ξ‖ < 1 := by simpa [dist_eq_norm] using hη
    have htri : ‖η‖ ≤ ‖η - ξ‖ + ‖ξ‖ := by
      simpa using norm_add_le (η - ξ) ξ
    linarith
  have hzero : ∀ j ∉ Finset.range (M + 1), lpPiece n j η ^ 2 = 0 := fun j hj ↦ by
    simp only [Finset.mem_range, not_lt] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
    have hpow : (2 : ℝ) ^ M ≤ 2 ^ j' := pow_le_pow_right₀ one_le_two (by omega)
    rw [lpPiece_succ_eq_zero_of_norm_le (hη_le.trans hpow), zero_pow two_ne_zero]
  exact tsum_eq_sum hzero

theorem contDiff_lpSumSq (n : ℕ) : ContDiff ℝ ∞ (lpSumSq n) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  obtain ⟨M, hM⟩ := lpSumSq_eventuallyEq_sum n ξ
  exact (ContDiff.sum fun j _ ↦
    ((lpBump n).contDiff_inhomogeneousLittlewoodPaley j).pow 2).contDiffAt.congr_of_eventuallyEq hM

/-- Uniform lower bound `1 / 2 ≤ lpSumSq n ξ`: at most two adjacent pieces are nonzero at `ξ`
and they sum to `1`. -/
theorem half_le_lpSumSq (n : ℕ) (ξ : CoordinateSpace n) : (1 / 2 : ℝ) ≤ lpSumSq n ξ := by
  obtain ⟨M, hM⟩ := lpSumSq_eventuallyEq_sum n ξ
  have hzeroM : ∀ j ∉ Finset.range (M + 1), lpPiece n j ξ = 0 := by
    have hval := hM.self_of_nhds
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two (α := ℝ))
    intro j hj
    -- Better: directly bound via a fresh threshold N ≥ M
    exact by
      by_contra hne
      have hsq : lpPiece n j ξ ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hsum_ne : ∑ k ∈ Finset.range (M + 1), lpPiece n k ξ ^ 2 ≠ lpSumSq n ξ := by
        have hpos : 0 < lpPiece n j ξ ^ 2 := sq_pos_of_ne_zero hne
        have hsumm : Summable (fun k : ℕ ↦ lpPiece n k ξ ^ 2) := by
          refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ ?_
          simp only [Finset.mem_range, not_lt] at hk
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_add_one.2 (by omega)
          have hp : (2 : ℝ) ^ N ≤ 2 ^ k' := pow_le_pow_right₀ one_le_two (by omega)
          rw [lpPiece_succ_eq_zero_of_norm_le (hN.le.trans hp), zero_pow two_ne_zero]
        have hge : ∑ k ∈ insert j (Finset.range (M + 1)), lpPiece n k ξ ^ 2 ≤ lpSumSq n ξ :=
          hsumm.sum_le_tsum _ (fun _ _ ↦ sq_nonneg _)
        rw [Finset.sum_insert hj] at hge
        linarith
      exact hsum_ne hval.symm
  let S : Finset ℕ := (Finset.range (M + 1)).filter (fun j ↦ lpPiece n j ξ ≠ 0)
  have hsum1 : ∑ j ∈ S, lpPiece n j ξ = 1 := by
    have h1 := ((lpBump n).hasSum_inhomogeneousLittlewoodPaley ξ).unique
      (hasSum_sum_of_ne_finset_zero (f := fun j ↦ lpPiece n j ξ) (s := S) fun j hj ↦ by
        by_cases hmem : j ∈ Finset.range (M + 1)
        · simp only [S, Finset.mem_filter, hmem, true_and, not_not] at hj; exact hj
        · exact hzeroM j hmem)
    exact h1.symm
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hsum1
  let j₀ := S.min' hS_ne
  have hj₀_mem : j₀ ∈ S := S.min'_mem hS_ne
  have hsub : S ⊆ {j₀, j₀ + 1} := fun j hj ↦ by
    have hle : j₀ ≤ j := S.min'_le j hj
    have hlt : j < j₀ + 2 := by
      by_contra hge
      push Not at hge
      exact mul_ne_zero (Finset.mem_filter.1 hj₀_mem).2 (Finset.mem_filter.1 hj).2
        (lpPiece_mul_eq_zero hge ξ)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hout : ∀ j ∉ ({j₀, j₀ + 1} : Finset ℕ), lpPiece n j ξ = 0 := fun j hj ↦ by
    by_contra hne
    have hmem : j ∈ Finset.range (M + 1) := by
      by_contra hnm; exact hne (hzeroM j hnm)
    exact hj (hsub (Finset.mem_filter.2 ⟨hmem, hne⟩))
  have hpair : lpPiece n j₀ ξ + lpPiece n (j₀ + 1) ξ = 1 := by
    have h1 := ((lpBump n).hasSum_inhomogeneousLittlewoodPaley ξ).unique
      (hasSum_sum_of_ne_finset_zero hout)
    rw [Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)] at h1
    exact h1.symm
  have hsq : lpSumSq n ξ = lpPiece n j₀ ξ ^ 2 + lpPiece n (j₀ + 1) ξ ^ 2 := by
    rw [lpSumSq_apply, tsum_eq_sum (s := {j₀, j₀ + 1}) (fun j hj ↦ by
      rw [hout j hj, zero_pow two_ne_zero]), Finset.sum_pair (by omega : j₀ ≠ j₀ + 1)]
  rw [hsq]
  nlinarith [sq_nonneg (lpPiece n j₀ ξ - lpPiece n (j₀ + 1) ξ)]

/-- Exact dyadic invariance of `lpSumSq n` on `{ξ | 2 ≤ ‖ξ‖}`. -/
private lemma lpSumSq_two_smul {n : ℕ} {ξ : CoordinateSpace n} (hξ : 2 ≤ ‖ξ‖) :
    lpSumSq n ((2 : ℝ) • ξ) = lpSumSq n ξ := by
  have h0 : lpPiece n 0 ((2 : ℝ) • ξ) = 0 := by
    refine lpPiece_eq_zero_of_le_norm ?_
    rw [norm_smul, Real.norm_of_nonneg two_pos.le]; norm_num; linarith
  have hshift : ∀ k : ℕ, lpPiece n (k + 1) ((2 : ℝ) • ξ) = lpPiece n k ξ := fun k ↦ by
    cases k with
    | zero =>
      have h1 : lpPiece n 1 ((2 : ℝ) • ξ) = 0 := by
        refine lpPiece_eq_zero_of_le_norm ?_
        rw [norm_smul, Real.norm_of_nonneg two_pos.le]; norm_num; linarith
      have h2 : lpPiece n 0 ξ = 0 := lpPiece_eq_zero_of_le_norm (by simpa using hξ)
      rw [h1, h2]
    | succ m =>
      rw [lpPiece_apply, lpPiece_apply,
        (lpBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply (m + 1),
        (lpBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply m]
      congr 1
      rw [smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ two_ne_zero, mul_one]
  obtain ⟨M, hM⟩ := lpSumSq_eventuallyEq_sum n ((2 : ℝ) • ξ)
  have hsumm : Summable (fun j : ℕ ↦ lpPiece n j ((2 : ℝ) • ξ) ^ 2) := by
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖(2 : ℝ) • ξ‖ (one_lt_two (α := ℝ))
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [lpPiece_succ_eq_zero_of_norm_le
      (hN.le.trans (pow_le_pow_right₀ one_le_two (by omega))), zero_pow two_ne_zero]
  rw [lpSumSq_apply, hsumm.tsum_eq_zero_add, h0, zero_pow two_ne_zero, zero_add]
  simp_rw [hshift]
  rfl

/-- Exact `2^m`-scaling invariance of `lpSumSq n` for `2 ≤ ‖ξ‖`. -/
theorem lpSumSq_pow_two_smul {n : ℕ} (m : ℕ) {ξ : CoordinateSpace n} (hξ : 2 ≤ ‖ξ‖) :
    lpSumSq n ((2 : ℝ) ^ m • ξ) = lpSumSq n ξ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnorm : 2 ≤ ‖(2 : ℝ) ^ m • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      nlinarith
    rw [pow_succ', mul_smul, lpSumSq_two_smul hnorm, ih]

/-- Smooth real-valued Littlewood–Paley square-root multiplier `φ_j(ξ) = ψ_j(ξ) / √(∑ ψ_k(ξ)²)`. -/
noncomputable def lpRoot (n j : ℕ) (ξ : CoordinateSpace n) : ℝ :=
  lpPiece n j ξ / Real.sqrt (lpSumSq n ξ)

@[simp]
theorem lpRoot_apply (n j : ℕ) (ξ : CoordinateSpace n) :
    lpRoot n j ξ = lpPiece n j ξ / Real.sqrt (lpSumSq n ξ) := by rfl

theorem contDiff_lpRoot (n j : ℕ) : ContDiff ℝ ∞ (lpRoot n j) := by
  have hsqrt : ContDiff ℝ ∞ (fun ξ : CoordinateSpace n ↦ Real.sqrt (lpSumSq n ξ)) := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    have hpos : lpSumSq n ξ ≠ 0 := by linarith [half_le_lpSumSq n ξ]
    exact (Real.contDiffAt_sqrt hpos).comp ξ (contDiff_lpSumSq n).contDiffAt
  exact ((lpBump n).contDiff_inhomogeneousLittlewoodPaley j).div hsqrt fun ξ ↦
    (Real.sqrt_pos.2 (by linarith [half_le_lpSumSq n ξ])).ne'

theorem hasCompactSupport_lpRoot (n j : ℕ) : HasCompactSupport (lpRoot n j) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((lpBump n).hasCompactSupport_inhomogeneousLittlewoodPaley j).isCompact ?_
  intro ξ hξ
  simp only [Function.mem_support, lpRoot_apply, ne_eq, div_eq_zero_iff, not_or] at hξ
  exact subset_tsupport _ hξ.1

theorem lpRoot_eq_zero_of_le_norm {n j : ℕ} {ξ : CoordinateSpace n}
    (hξ : 2 ^ (j + 1) ≤ ‖ξ‖) : lpRoot n j ξ = 0 := by
  rw [lpRoot_apply, lpPiece_eq_zero_of_le_norm hξ, zero_div]

/-- Exact high-frequency self-similarity of `lpRoot`: for every `m : ℕ` and `ξ`,
`lpRoot n (m + 2) ξ = lpRoot n 2 ((2 ^ m)⁻¹ • ξ)`. -/
theorem lpRoot_add_two (n m : ℕ) (ξ : CoordinateSpace n) :
    lpRoot n (m + 2) ξ = lpRoot n 2 (((2 : ℝ) ^ m)⁻¹ • ξ) := by
  rcases le_or_gt ‖ξ‖ (2 ^ (m + 1)) with hle | hgt
  · have h1 : lpPiece n (m + 2) ξ = 0 := lpPiece_succ_eq_zero_of_norm_le hle
    have h2 : lpPiece n 2 (((2 : ℝ) ^ m)⁻¹ • ξ) = 0 := by
      refine lpPiece_succ_eq_zero_of_norm_le (j := 1) ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      simpa [pow_succ, mul_comm] using hle
    simp only [lpRoot_apply, h1, h2, zero_div]
  · have hη : 2 ≤ ‖((2 : ℝ) ^ m)⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)]
      have hmul : (2 : ℝ) ^ m * 2 = 2 ^ (m + 1) := by rw [pow_succ]
      linarith
    have hsum : lpSumSq n ξ = lpSumSq n (((2 : ℝ) ^ m)⁻¹ • ξ) := by
      have heq : ξ = (2 : ℝ) ^ m • (((2 : ℝ) ^ m)⁻¹ • ξ) := by
        rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
      conv_lhs => rw [heq]
      exact lpSumSq_pow_two_smul m hη
    have hpiece : lpPiece n (m + 2) ξ = lpPiece n 2 (((2 : ℝ) ^ m)⁻¹ • ξ) := by
      rw [lpPiece_apply, lpPiece_apply,
        (lpBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply (m + 1),
        (lpBump n).inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply 1]
      congr 1
      rw [smul_smul, pow_succ', mul_inv, pow_one]
    rw [lpRoot_apply, lpRoot_apply, hpiece, hsum]

/-- The `j`-th Littlewood–Paley square-root multiplier as a complex-valued Schwartz function. -/
noncomputable def lpRootSchwartz (n j : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  compactSupportToSchwartz (fun ξ ↦ (lpRoot n j ξ : ℂ))
    (Complex.ofRealCLM.contDiff.comp (contDiff_lpRoot n j))
    ((hasCompactSupport_lpRoot n j).comp_left Complex.ofReal_zero)

@[simp]
theorem lpRootSchwartz_apply (n j : ℕ) (ξ : CoordinateSpace n) :
    lpRootSchwartz n j ξ = (lpRoot n j ξ : ℂ) :=
  compactSupportToSchwartz_apply _ _ _ ξ

theorem hasSum_lpRoot_sq (n : ℕ) (ξ : CoordinateSpace n) :
    HasSum (fun j : ℕ ↦ lpRoot n j ξ ^ 2) 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ‖ξ‖ (one_lt_two (α := ℝ))
  have hsumm : Summable (fun j : ℕ ↦ lpPiece n j ξ ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun j hj ↦ ?_
    simp only [Finset.mem_range, not_lt] at hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_add_one.2 (by omega)
    rw [lpPiece_succ_eq_zero_of_norm_le
      (hN.le.trans (pow_le_pow_right₀ one_le_two (by omega))), zero_pow two_ne_zero]
  have hpos : 0 < lpSumSq n ξ := by linarith [half_le_lpSumSq n ξ]
  have hfun : (fun j : ℕ ↦ lpRoot n j ξ ^ 2) =
      fun j ↦ lpPiece n j ξ ^ 2 / lpSumSq n ξ := by
    funext j
    rw [lpRoot_apply, div_pow, Real.sq_sqrt hpos.le]
  rw [hfun]
  have hdiv := hsumm.hasSum.div_const (lpSumSq n ξ)
  change HasSum (fun i ↦ lpPiece n i ξ ^ 2 / lpSumSq n ξ) (lpSumSq n ξ / lpSumSq n ξ) at hdiv
  rwa [div_self hpos.ne'] at hdiv

theorem sum_lpRoot_sq_le_one (n N : ℕ) (ξ : CoordinateSpace n) :
    ∑ j ∈ Finset.range N, lpRoot n j ξ ^ 2 ≤ 1 :=
  ((hasSum_lpRoot_sq n ξ).summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)).trans_eq
    (hasSum_lpRoot_sq n ξ).tsum_eq

/-- Smooth nonnegative enlarged cutoff `χ_j(ξ) = ((lpBump n).enlargedLittlewoodPaley 2 j ξ)²`. -/
noncomputable def lpEnlarged (n j : ℕ) (ξ : CoordinateSpace n) : ℝ :=
  ((lpBump n).enlargedLittlewoodPaley 2 j ξ) ^ 2

@[simp]
theorem lpEnlarged_apply (n j : ℕ) (ξ : CoordinateSpace n) :
    lpEnlarged n j ξ = ((lpBump n).enlargedLittlewoodPaley 2 j ξ) ^ 2 := by rfl

theorem lpEnlarged_nonneg (n j : ℕ) (ξ : CoordinateSpace n) : 0 ≤ lpEnlarged n j ξ :=
  sq_nonneg _

theorem contDiff_lpEnlarged (n j : ℕ) : ContDiff ℝ ∞ (lpEnlarged n j) :=
  ((lpBump n).contDiff_enlargedLittlewoodPaley 2 j).pow 2

theorem lpEnlarged_mul_lpRoot_sq (n j : ℕ) (ξ : CoordinateSpace n) :
    lpEnlarged n j ξ * lpRoot n j ξ ^ 2 = lpRoot n j ξ ^ 2 := by
  have hmul := (lpBump n).enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley
    (L := 2) (fun j' k' hjk η ↦ lpPiece_mul_eq_zero hjk η) j ξ
  rw [lpEnlarged_apply, lpRoot_apply, lpPiece_apply, div_pow, ← mul_div_assoc, ← mul_pow, hmul]

theorem tsupport_lpEnlarged_subset_closedBall (n j : ℕ) :
    tsupport (lpEnlarged n j) ⊆ closedBall 0 (2 ^ (j + 3)) := by
  refine (tsupport_comp_subset (g := fun x : ℝ ↦ x ^ 2) (by norm_num) _).trans ?_
  refine ((lpBump n).tsupport_enlargedLittlewoodPaley_subset 2 j).trans ?_
  simp [lpBump_rOut, pow_succ]

theorem tsupport_lpEnlarged_subset_of_le {n j : ℕ} (hj : 2 ≤ j) :
    tsupport (lpEnlarged n j) ⊆ {ξ : CoordinateSpace n | 2 ^ (j - 2) ≤ ‖ξ‖} := by
  refine (tsupport_comp_subset (g := fun x : ℝ ↦ x ^ 2) (by norm_num) _).trans ?_
  simpa [lpBump_rIn] using (lpBump n).tsupport_enlargedLittlewoodPaley_subset_of_le hj

/-- At every frequency `ζ`, at most `6` indices `j` have `ζ ∈ tsupport (lpEnlarged n j)`. -/
theorem card_filter_mem_tsupport_lpEnlarged_le (n N : ℕ) (ζ : CoordinateSpace n)
    [DecidablePred (fun j : ℕ ↦ ζ ∈ tsupport (lpEnlarged n j))] :
    ((Finset.range N).filter (fun j ↦ ζ ∈ tsupport (lpEnlarged n j))).card ≤ 6 := by
  set S := (Finset.range N).filter (fun j ↦ ζ ∈ tsupport (lpEnlarged n j))
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  let j₀ := S.min' hS
  have hj₀ : ζ ∈ tsupport (lpEnlarged n j₀) := (Finset.mem_filter.1 (S.min'_mem hS)).2
  have hup : ‖ζ‖ ≤ 2 ^ (j₀ + 3) :=
    mem_closedBall_zero_iff.1 (tsupport_lpEnlarged_subset_closedBall n j₀ hj₀)
  have hsub : S ⊆ Finset.Ico j₀ (j₀ + 6) := fun j hj ↦ by
    refine Finset.mem_Ico.2 ⟨S.min'_le j hj, ?_⟩
    by_contra hge
    push Not at hge
    have hj_mem : ζ ∈ tsupport (lpEnlarged n j) := (Finset.mem_filter.1 hj).2
    have hlo : (2 : ℝ) ^ (j - 2) ≤ ‖ζ‖ := tsupport_lpEnlarged_subset_of_le (by omega) hj_mem
    have hlt : (2 : ℝ) ^ (j₀ + 3) < 2 ^ (j - 2) :=
      pow_lt_pow_right₀ one_lt_two (by omega)
    linarith
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Uniform rescaled derivative bounds `‖D^k (lpEnlarged n j) ξ‖ ≤ B / (2^j)^k`. -/
theorem exists_norm_iteratedFDeriv_lpEnlarged_le (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : ℕ) (ξ : CoordinateSpace n),
      ‖iteratedFDeriv ℝ k (lpEnlarged n j) ξ‖ ≤ B / (2 ^ j) ^ k := by
  choose Bi hBi0 hBi using fun i : ℕ ↦
    (lpBump n).exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le 2 i
  let B : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (Bi i * Bi (k - i))
  refine ⟨B, Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (hBi0 i) (hBi0 (k - i))), fun j ξ ↦ ?_⟩
  have hsq : lpEnlarged n j =
      fun η ↦ (lpBump n).enlargedLittlewoodPaley 2 j η *
        (lpBump n).enlargedLittlewoodPaley 2 j η := by
    funext η; simp [lpEnlarged, sq]
  rw [hsq]
  have hcd := (lpBump n).contDiff_enlargedLittlewoodPaley (n := (⊤ : ℕ∞)) 2 j
  calc ‖iteratedFDeriv ℝ k (fun η ↦ (lpBump n).enlargedLittlewoodPaley 2 j η *
          (lpBump n).enlargedLittlewoodPaley 2 j η) ξ‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i ((lpBump n).enlargedLittlewoodPaley 2 j) ξ‖ *
          ‖iteratedFDeriv ℝ (k - i) ((lpBump n).enlargedLittlewoodPaley 2 j) ξ‖ :=
        norm_iteratedFDeriv_mul_le (hcd.of_le (mod_cast le_top))
          (hcd.of_le (mod_cast le_top)) ξ le_rfl
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          (Bi i / (2 ^ j) ^ i) * (Bi (k - i) / (2 ^ j) ^ (k - i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h0i := hBi0 i
        have h0k := hBi0 (k - i)
        have h1 := hBi i j ξ
        have h2 := hBi (k - i) j ξ
        gcongr
    _ = B / (2 ^ j) ^ k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hpow : ((2 : ℝ) ^ j) ^ i * ((2 : ℝ) ^ j) ^ (k - i) = ((2 : ℝ) ^ j) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [← hpow]
        field_simp

end LittlewoodPaleyRoot

/-! ### Spatial convolution remainder bounds, rescaled `S(R⁴, R⁻² |dz|²)` bounds, and Plancherel -/

/-! ### Semiclassical `S(R⁴, R⁻² |dz|²)` rescaling of the Littlewood–Paley shells -/

section RescaledShells

/-- Semiclassical scale parameter `s_j = 2^{j/2}` for the `j`-th Littlewood–Paley shell. -/
noncomputable def lpScale (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)

@[simp]
theorem lpScale_apply (j : ℕ) : lpScale j = (2 : ℝ) ^ ((j : ℝ) / 2) := by rfl

theorem lpScale_ge_one (j : ℕ) : 1 ≤ lpScale j :=
  Real.one_le_rpow one_le_two (by positivity)

theorem lpScale_pos (j : ℕ) : 0 < lpScale j := lt_of_lt_of_le zero_lt_one (lpScale_ge_one j)

theorem lpScale_sq (j : ℕ) : lpScale j ^ 2 = (2 : ℝ) ^ j := by
  rw [lpScale_apply, ← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]
  norm_num

/-- The symplectically rescaled `j`-th Littlewood–Paley shell symbol
`b_j(x, ζ) = χ_j(s_j ζ) * symbolRealPhase a (s_j⁻¹ x, s_j ζ)`. -/
noncomputable def lpRescaledSymbol {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ)
    (z : CoordinateSpace (n + n)) : ℝ :=
  lpEnlarged n j (lpScale j • phaseSnd z) *
    symbolRealPhase a (phaseDilate (lpScale_pos j).ne' z)

@[simp]
theorem lpRescaledSymbol_apply {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ)
    (z : CoordinateSpace (n + n)) :
    lpRescaledSymbol a j z =
      lpEnlarged n j (lpScale j • phaseSnd z) *
        symbolRealPhase a (phaseDilate (lpScale_pos j).ne' z) := by rfl

theorem lpRescaledSymbol_nonneg {n : ℕ} (a : Symbol n ℂ ℂ 2)
    (hnn : ∀ p, 0 ≤ (a.coefficient p 1).re) (j : ℕ) (z : CoordinateSpace (n + n)) :
    0 ≤ lpRescaledSymbol a j z :=
  mul_nonneg (lpEnlarged_nonneg n j _) (hnn _)

theorem contDiff_lpRescaledSymbol {n : ℕ} (a : Symbol n ℂ ℂ 2) (j : ℕ) :
    ContDiff ℝ ∞ (lpRescaledSymbol a j) :=
  ((contDiff_lpEnlarged n j).comp (contDiff_phaseSnd.const_smul (lpScale j))).mul
    ((contDiff_symbolRealPhase a).comp (phaseDilate (lpScale_pos j).ne').contDiff)

/-- **Uniform semiclassical `S(s_j⁴, s_j⁻² |dz|²)` derivative bounds** for the rescaled shell
symbols `lpRescaledSymbol a j`: `‖D^k b_j z‖ ≤ M k * s_j^{4 - k}` uniformly in `j` and `z`. -/
theorem exists_lp_rescaled_S4_bounds {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform) :
    ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ ∀ (j k : ℕ) (z : CoordinateSpace (n + n)),
      ‖iteratedFDeriv ℝ k (lpRescaledSymbol a j) z‖ ≤ M k * (lpScale j) ^ (4 - (k : ℤ)) := by
  obtain ⟨c_lo, c_hi, hclo_pos, hcomp_lp⟩ :=
    (lpBump n).exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley 2
  have hcomp_2pi : ∀ (j : ℕ) (ξ : CoordinateSpace n), ξ ∈ tsupport (lpEnlarged n j) →
      c_lo * ((2 : ℝ) ^ j) ^ 2 ≤ 1 + ‖(2 * π) • ξ‖ ^ 2 ∧
      1 + ‖(2 * π) • ξ‖ ^ 2 ≤ (1 + (2 * π) ^ 2) * c_hi * ((2 : ℝ) ^ j) ^ 2 := by
    intro j ξ hξ
    have hξ' : ξ ∈ tsupport ((lpBump n).enlargedLittlewoodPaley 2 j) :=
      tsupport_comp_subset (g := fun x : ℝ ↦ x ^ 2) (by norm_num) _ hξ
    obtain ⟨hlo, hhi⟩ := hcomp_lp j ξ hξ'
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have h2pi_ge : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.two_le_pi]
    refine ⟨?_, ?_⟩
    · calc c_lo * ((2 : ℝ) ^ j) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := hlo
        _ ≤ 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
    · calc 1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2
          ≤ (1 + (2 * π) ^ 2) * (1 + ‖ξ‖ ^ 2) := by nlinarith [sq_nonneg (2 * π), sq_nonneg ‖ξ‖]
        _ ≤ (1 + (2 * π) ^ 2) * (c_hi * ((2 : ℝ) ^ j) ^ 2) :=
            mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = (1 + (2 * π) ^ 2) * c_hi * ((2 : ℝ) ^ j) ^ 2 := by ring
  have hchi_pos : 0 < (1 + (2 * π) ^ 2) * c_hi := by
    have h0 := hcomp_lp 0 0 (by
      have hval : (lpBump n).enlargedLittlewoodPaley 2 0 0 ≠ 0 := by
        have hm := (lpBump n).enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley
          (L := 2) (fun j' k' hjk η ↦ lpPiece_mul_eq_zero hjk η) 0 0
        have h00 : (lpBump n).inhomogeneousLittlewoodPaley 0 0 = 1 := by
          rw [(lpBump n).inhomogeneousLittlewoodPaley_zero]
          exact (lpBump n).one_of_mem_closedBall
            (mem_closedBall_zero_iff.2 (by simp [lpBump_rIn]))
        rw [h00, mul_one] at hm
        linarith
      exact subset_tsupport _ hval)
    have : 0 < c_hi := by nlinarith [h0.2]
    positivity
  -- Bound on `D^m (symbolRealPhase a ∘ phaseDilate s_j)` when `s_j • phaseSnd z ∈ tsupport χ_j`.
  have hsym_bd : ∀ m : ℕ, ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (j : ℕ) (z : CoordinateSpace (n + n)),
      lpScale j • phaseSnd z ∈ tsupport (lpEnlarged n j) →
      ‖iteratedFDeriv ℝ m (fun w ↦ symbolRealPhase a (phaseDilate (lpScale_pos j).ne' w)) z‖ ≤
        Cs * (lpScale j) ^ (4 - (m : ℤ)) := by
    intro m
    have hword : ∀ r : Fin m → Fin (n + n),
        ∃ Cr : ℝ, 0 ≤ Cr ∧ ∀ (j : ℕ) (z : CoordinateSpace (n + n)),
        lpScale j • phaseSnd z ∈ tsupport (lpEnlarged n j) →
        ‖coordinateDeriv (List.ofFn r)
            (fun w ↦ symbolRealPhase a (phaseDilate (lpScale_pos j).ne' w)) z‖ ≤
          Cr * (lpScale j) ^ (4 - (m : ℤ)) := fun r ↦ by
      obtain ⟨C, hC0, hC⟩ :=
        exists_norm_coordinateDeriv_symbolRealPhase_scale_le a ha (List.ofFn r)
      set ws := (List.ofFn r).map finAddToSum
      set α := ws.filterMap Sum.getLeft?
      set β := ws.filterMap Sum.getRight?
      have hlen : α.length + β.length = m := by
        have hperm : ws.Perm (α.map Sum.inl ++ β.map Sum.inr) := by
          dsimp only [α, β]
          clear hC hC0
          induction ws with
          | nil => rfl
          | cons l rest ih =>
            cases l with
            | inl x => simpa [List.filterMap_cons] using ih
            | inr x =>
                simpa [List.filterMap_cons] using (ih.cons (Sum.inr x)).trans List.perm_middle.symm
        have hlen_ws : ws.length = m := by simp [ws]
        simpa [hlen_ws] using hperm.length_eq.symm
      let t : ℝ := ((2 : ℝ) - β.length) / 2
      let C_wt : ℝ := max (c_lo ^ t) (((1 + (2 * π) ^ 2) * c_hi) ^ t)
      refine ⟨C * (2 * π) ^ β.length * C_wt, by positivity, fun j z hζ ↦ ?_⟩
      have hsj := lpScale_pos j
      have hfn : (fun w ↦ symbolRealPhase a (phaseDilate hsj.ne' w)) =
          fun w ↦ (a.coefficient (phaseScaleCLM n (lpScale j)⁻¹ (2 * π * lpScale j) w) 1).re := by
        funext w
        simp [symbolRealPhase, phaseScaleCLM_apply, phaseFst_phaseDilate, phaseSnd_phaseDilate,
          smul_smul]
      rw [hfn]
      have h1 := hC (lpScale j)⁻¹ (2 * π * lpScale j) z
      rw [abs_inv, abs_of_pos hsj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
        abs_of_pos hsj, mul_pow, mul_smul] at h1
      obtain ⟨hlo, hhi⟩ := hcomp_2pi j (lpScale j • phaseSnd z) hζ
      have hpow4 : ((2 : ℝ) ^ j) ^ 2 = (lpScale j) ^ 4 := by
        rw [← lpScale_sq j, ← pow_mul]
      rw [hpow4] at hlo hhi
      have hwt_bd : (1 + ‖(2 * π) • (lpScale j • phaseSnd z)‖ ^ 2) ^ t ≤
          C_wt * (lpScale j) ^ (4 - 2 * (β.length : ℤ)) := by
        have hbase4 : ((lpScale j) ^ 4) ^ t = (lpScale j) ^ (4 - 2 * (β.length : ℤ)) := by
          rw [← Real.rpow_natCast (lpScale j) 4, ← Real.rpow_mul hsj.le, ← Real.rpow_intCast]
          congr 1; dsimp only [t]; push_cast; ring
        rcases le_total 0 t with ht | ht
        · calc (1 + ‖(2 * π) • (lpScale j • phaseSnd z)‖ ^ 2) ^ t
              ≤ (((1 + (2 * π) ^ 2) * c_hi) * (lpScale j) ^ 4) ^ t :=
                Real.rpow_le_rpow (by positivity) hhi ht
            _ = ((1 + (2 * π) ^ 2) * c_hi) ^ t * ((lpScale j) ^ 4) ^ t :=
                Real.mul_rpow hchi_pos.le (by positivity)
            _ ≤ C_wt * (lpScale j) ^ (4 - 2 * (β.length : ℤ)) := by
                rw [hbase4]; gcongr; exact le_max_right _ _
        · calc (1 + ‖(2 * π) • (lpScale j • phaseSnd z)‖ ^ 2) ^ t
              ≤ (c_lo * (lpScale j) ^ 4) ^ t :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hlo ht
            _ = c_lo ^ t * ((lpScale j) ^ 4) ^ t :=
                Real.mul_rpow hclo_pos.le (by positivity)
            _ ≤ C_wt * (lpScale j) ^ (4 - 2 * (β.length : ℤ)) := by
                rw [hbase4]; gcongr; exact le_max_left _ _
      have hexp : (lpScale j)⁻¹ ^ α.length * (lpScale j) ^ β.length *
          (lpScale j) ^ (4 - 2 * (β.length : ℤ)) = (lpScale j) ^ (4 - (m : ℤ)) := by
        rw [inv_pow, ← zpow_natCast (lpScale j) α.length, ← zpow_neg,
          ← zpow_natCast (lpScale j) β.length, ← zpow_add₀ hsj.ne', ← zpow_add₀ hsj.ne']
        congr 1; omega
      calc ‖coordinateDeriv (List.ofFn r)
              (fun w ↦
                (a.coefficient (phaseScaleCLM n (lpScale j)⁻¹ (2 * π * lpScale j) w) 1).re) z‖
          ≤ C * (lpScale j)⁻¹ ^ α.length * ((2 * π) ^ β.length * (lpScale j) ^ β.length) *
              (1 + ‖(2 * π) • (lpScale j • phaseSnd z)‖ ^ 2) ^ t := h1
        _ ≤ C * (lpScale j)⁻¹ ^ α.length * ((2 * π) ^ β.length * (lpScale j) ^ β.length) *
              (C_wt * (lpScale j) ^ (4 - 2 * (β.length : ℤ))) := by gcongr
        _ = (C * (2 * π) ^ β.length * C_wt) *
              ((lpScale j)⁻¹ ^ α.length * (lpScale j) ^ β.length *
                (lpScale j) ^ (4 - 2 * (β.length : ℤ))) := by ring
        _ = (C * (2 * π) ^ β.length * C_wt) * (lpScale j) ^ (4 - (m : ℤ)) := by rw [hexp]
    choose Cr hCr0 hCr using hword
    refine ⟨∑ r : Fin m → Fin (n + n), Cr r, Finset.sum_nonneg fun r _ ↦ hCr0 r, fun j z hζ ↦ ?_⟩
    have hcd : ContDiff ℝ m (fun w ↦ symbolRealPhase a (phaseDilate (lpScale_pos j).ne' w)) :=
      ((contDiff_symbolRealPhase a).comp (phaseDilate (lpScale_pos j).ne').contDiff).of_le
        (mod_cast le_top)
    calc ‖iteratedFDeriv ℝ m (fun w ↦ symbolRealPhase a (phaseDilate (lpScale_pos j).ne' w)) z‖
        ≤ ∑ r : Fin m → Fin (n + n), ‖coordinateDeriv (List.ofFn r)
            (fun w ↦ symbolRealPhase a (phaseDilate (lpScale_pos j).ne' w)) z‖ :=
          norm_iteratedFDeriv_le_sum_coordinateDeriv hcd z
      _ ≤ ∑ r : Fin m → Fin (n + n), Cr r * (lpScale j) ^ (4 - (m : ℤ)) :=
          Finset.sum_le_sum fun r _ ↦ hCr r j z hζ
      _ = (∑ r : Fin m → Fin (n + n), Cr r) * (lpScale j) ^ (4 - (m : ℤ)) := by
          rw [Finset.sum_mul]
  choose Cs hCs0 hCs using hsym_bd
  choose Bχ hBχ0 hBχ using fun i : ℕ ↦ exists_norm_iteratedFDeriv_lpEnlarged_le n i
  let M : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Bχ i * Cs (k - i)
  have hM0 : ∀ k, 0 ≤ M k := fun k ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hBχ0 i)) (hCs0 (k - i))
  refine ⟨M, hM0, fun j k z ↦ ?_⟩
  have hsj := lpScale_pos j
  by_cases hζ : lpScale j • phaseSnd z ∈ tsupport (lpEnlarged n j)
  · let g₁ : CoordinateSpace (n + n) → ℝ := fun w ↦ lpEnlarged n j (lpScale j • phaseSnd w)
    let g₂ : CoordinateSpace (n + n) → ℝ := fun w ↦
      symbolRealPhase a (phaseDilate hsj.ne' w)
    have hg₁_cd : ContDiff ℝ k g₁ :=
      ((contDiff_lpEnlarged n j).comp (contDiff_phaseSnd.const_smul (lpScale j))).of_le (by simp)
    have hg₂_cd : ContDiff ℝ k g₂ :=
      ((contDiff_symbolRealPhase a).comp (phaseDilate hsj.ne').contDiff).of_le (by simp)
    have hg₁_bd : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g₁ z‖ ≤ Bχ i * (lpScale j) ^ (-(i : ℤ)) :=
      fun i _ ↦ by
        let L : CoordinateSpace (n + n) →L[ℝ] CoordinateSpace n := lpScale j • phaseSndCLM n
        have hL_le : ‖L‖ ≤ lpScale j := ContinuousLinearMap.opNorm_le_bound _ hsj.le fun w ↦ by
          simp only [L, smul_apply, phaseSndCLM_apply, norm_smul, Real.norm_of_nonneg hsj.le]
          exact mul_le_mul_of_nonneg_left (norm_phaseSnd_le w) hsj.le
        have hcomp : g₁ = lpEnlarged n j ∘ L := by
          funext w; simp only [g₁, Function.comp_apply, L, smul_apply, phaseSndCLM_apply]
        rw [hcomp, L.iteratedFDeriv_comp_right
          ((contDiff_lpEnlarged n j).of_le (by simp)) z le_rfl]
        calc ‖(iteratedFDeriv ℝ i (lpEnlarged n j) (L z)).compContinuousLinearMap (fun _ ↦ L)‖
            ≤ ‖iteratedFDeriv ℝ i (lpEnlarged n j) (L z)‖ * ∏ _m : Fin i, ‖L‖ :=
              ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
          _ ≤ (Bχ i / ((2 : ℝ) ^ j) ^ i) * (lpScale j) ^ i := by
              refine mul_le_mul (hBχ i j (L z)) ?_ (by positivity)
                (div_nonneg (hBχ0 i) (by positivity))
              simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              exact pow_le_pow_left₀ (norm_nonneg _) hL_le i
          _ = Bχ i * (lpScale j) ^ (-(i : ℤ)) := by
              rw [← lpScale_sq j, ← pow_mul, zpow_neg, zpow_natCast, div_eq_mul_inv,
                mul_comm 2 i, pow_mul, sq, mul_inv]
              have hne : (lpScale j) ^ i ≠ 0 := (pow_pos hsj i).ne'
              field_simp [hne]
    have hprod : lpRescaledSymbol a j = fun w ↦ g₁ w * g₂ w := rfl
    rw [hprod]
    calc ‖iteratedFDeriv ℝ k (fun w ↦ g₁ w * g₂ w) z‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i g₁ z‖ * ‖iteratedFDeriv ℝ (k - i) g₂ z‖ :=
          norm_iteratedFDeriv_mul_le hg₁_cd hg₂_cd z le_rfl
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            (Bχ i * (lpScale j) ^ (-(i : ℤ))) *
            (Cs (k - i) * (lpScale j) ^ (4 - ((k - i : ℕ) : ℤ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have h0b := hBχ0 i
          have h0c := hCs0 (k - i)
          gcongr
          · exact hg₁_bd i (by omega)
          · exact hCs (k - i) j z hζ
      _ = M k * (lpScale j) ^ (4 - (k : ℤ)) := by
          dsimp only [M]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hexp : (lpScale j) ^ (-(i : ℤ)) * (lpScale j) ^ (4 - ((k - i : ℕ) : ℤ)) =
              (lpScale j) ^ (4 - (k : ℤ)) := by
            rw [← zpow_add₀ hsj.ne']; congr 1; omega
          linear_combination ((k.choose i : ℝ) * Bχ i * Cs (k - i)) * hexp
  · have hopen : IsOpen ((fun w : CoordinateSpace (n + n) ↦ lpScale j • phaseSnd w) ⁻¹'
        (tsupport (lpEnlarged n j))ᶜ) :=
      (isClosed_tsupport _).isOpen_compl.preimage
        (continuous_phaseSnd.const_smul (lpScale j))
    have hzero : lpRescaledSymbol a j =ᶠ[𝓝 z] fun _ ↦ 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hζ) fun w hw ↦ by
        simp only [lpRescaledSymbol_apply, image_eq_zero_of_notMem_tsupport hw, zero_mul]
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds]
    have h0 : iteratedFDeriv ℝ k (fun _ : CoordinateSpace (n + n) ↦ (0 : ℝ)) z = 0 := by simp
    rw [h0, norm_zero]
    exact mul_nonneg (hM0 k) (zpow_nonneg hsj.le _)

end RescaledShells

/-! ### Plancherel sum bound and dominated convergence for partial Littlewood–Paley forms -/

section PlancherelAndDCT

/-- Plancherel `L²` sum bound for the Littlewood–Paley square-root multipliers `lpRootSchwartz n j`:
`∑_{j < N} ‖M_{φ_j} u‖_{L²}² ≤ ‖u‖_{L²}²`. -/
theorem lp_plancherel_sum_le {n : ℕ} (N : ℕ) (u : 𝓢(CoordinateSpace n, ℂ)) :
    ∑ j ∈ Finset.range N,
        ‖(SchwartzMap.fourierMultiplierCLM ℂ (lpRootSchwartz n j : _ → ℂ) u).toLp 2
          (volume : Measure (CoordinateSpace n))‖ ^ 2 ≤
      ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by
  have hF (g : 𝓢(CoordinateSpace n, ℂ)) :
      ‖g.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 = ∫ ξ, ‖𝓕 g ξ‖ ^ 2 := by
    rw [← SchwartzMap.norm_fourier_toL2_eq]
    have hq := quadTau_half_one_self (𝓕 g)
    rw [quadTau_half_one] at hq
    have hre := congrArg Complex.re hq
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    have hof : ∫ ξ : CoordinateSpace n, 𝓕 g ξ * starRingEnd ℂ (𝓕 g ξ) =
        ((∫ ξ : CoordinateSpace n, ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) := by
      have hof' : ∫ ξ : CoordinateSpace n, ((‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) =
          ((∫ ξ : CoordinateSpace n, ‖𝓕 g ξ‖ ^ 2 : ℝ) : ℂ) :=
        integral_ofReal
      rw [← hof']
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    rw [hof, Complex.ofReal_re]
  have hint_u : Integrable (fun ξ : CoordinateSpace n ↦ ‖𝓕 u ξ‖ ^ 2) volume :=
    ((𝓕 u).memLp 2 volume).integrable_norm_pow two_ne_zero
  have hterm : ∀ j : ℕ,
      ‖(SchwartzMap.fourierMultiplierCLM ℂ (lpRootSchwartz n j : _ → ℂ) u).toLp 2
          (volume : Measure (CoordinateSpace n))‖ ^ 2 =
        ∫ ξ : CoordinateSpace n, lpRoot n j ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2 := fun j ↦ by
    rw [hF]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    have hf_eq : 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (lpRootSchwartz n j : _ → ℂ) u) =
        SchwartzMap.smulLeftCLM ℂ (lpRootSchwartz n j : _ → ℂ) (𝓕 u) := by
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq]
    rw [hf_eq, SchwartzMap.smulLeftCLM_apply_apply (lpRootSchwartz n j).hasTemperateGrowth,
      smul_eq_mul, norm_mul, lpRootSchwartz_apply, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hint_j : ∀ j : ℕ, Integrable (fun ξ : CoordinateSpace n ↦ lpRoot n j ξ ^ 2 * ‖𝓕 u ξ‖ ^ 2)
      volume := fun j ↦ by
    refine hint_u.mono'
      (((contDiff_lpRoot n j).continuous.pow 2).mul
        ((𝓕 u).continuous.norm.pow 2)).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hle1 : lpRoot n j ξ ^ 2 ≤ 1 := by
      have h := sum_lpRoot_sq_le_one n (j + 1) ξ
      have hs : lpRoot n j ξ ^ 2 ≤ ∑ i ∈ Finset.range (j + 1), lpRoot n i ξ ^ 2 :=
        Finset.single_le_sum (f := fun i ↦ lpRoot n i ξ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_self j))
      exact hs.trans h
    nlinarith [sq_nonneg ‖𝓕 u ξ‖]
  simp_rw [hterm]
  rw [← integral_finsetSum _ fun j _ ↦ hint_j j, hF u]
  refine integral_mono_of_nonneg (.of_forall fun ξ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)
    hint_u (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (sum_lpRoot_sq_le_one n N ξ)

/-- Dominated convergence for the partial Littlewood–Paley Weyl quadratic forms:
`Q_{1/2}((∑_{j < N} φ_j²) f; u, u) → Q_{1/2}(f; u, u)` as `N → ∞`. -/
theorem tendsto_quadHalf_lp_partial {n : ℕ} (a : Symbol n ℂ ℂ 2) (ha : a.IsUniform)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    Tendsto (fun N : ℕ ↦ quadTau (1 / 2)
        (fun z ↦ ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ) *
          (symbolRealPhase a z : ℂ)) u u)
      atTop (𝓝 (quadTau (1 / 2) (fun z ↦ (symbolRealPhase a z : ℂ)) u u)) := by
  obtain ⟨C, M, hC⟩ := symbolRealPhase_poly_bounds a ha 0 (by omega)
  have hC0 : 0 ≤ C := by
    have h0 := hC 0
    simp only [norm_iteratedFDeriv_zero, norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hbd : ∀ z : CoordinateSpace (n + n), ‖(symbolRealPhase a z : ℂ)‖ ≤ C * (1 + ‖z‖) ^ M :=
    fun z ↦ by
      have hz := hC z
      simpa [norm_iteratedFDeriv_zero] using hz
  have hdom : Integrable (fun z : CoordinateSpace (n + n) ↦
      (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u u z‖) volume := by
    have hint := integrable_mul_wignerTau_of_poly (1 / 2) u u
      (f := fun z ↦ ((C * (1 + ‖z‖) ^ M : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.add continuous_norm).pow M))).aestronglyMeasurable
      (fun z ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hC0 (by positivity))])
    refine hint.norm.congr (.of_forall fun z ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hC0 (by positivity))]
  simp only [quadTau_def]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun z ↦ (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u u z‖)
    (fun N ↦ (((Complex.continuous_ofReal.comp
        (ContDiff.sum fun j _ ↦
          ((contDiff_lpRoot n j).comp contDiff_phaseSnd).pow 2).continuous).mul
        (Complex.continuous_ofReal.comp (contDiff_symbolRealPhase a).continuous)).mul
        (continuous_wignerTau (1 / 2) u u)).aestronglyMeasurable)
    hdom
    (fun N ↦ .of_forall fun z ↦ by
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      calc (∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2) *
              ‖(symbolRealPhase a z : ℂ)‖ * ‖wignerTau (1 / 2) u u z‖
          ≤ 1 * (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u u z‖ := by
            gcongr
            · exact sum_lpRoot_sq_le_one n N (phaseSnd z)
            · exact hbd z
        _ = (C * (1 + ‖z‖) ^ M) * ‖wignerTau (1 / 2) u u z‖ := by ring)
    (.of_forall fun z ↦ ?_)
  have hsum := (hasSum_lpRoot_sq n (phaseSnd z)).tendsto_sum_nat
  have h1 : Tendsto (fun N : ℕ ↦
      ((∑ j ∈ Finset.range N, lpRoot n j (phaseSnd z) ^ 2 : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto 1).comp hsum
    simpa only [Function.comp_def, Complex.ofReal_one] using hcomp
  simpa using (h1.mul tendsto_const_nhds).mul tendsto_const_nhds

end PlancherelAndDCT

end TauCeti.Symbol

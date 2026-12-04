/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import all PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount

/-!
# Selberg's Argument Function and Integrated `S₁(t)`

This module bridges `Complex.backlundS` with `ExplicitPrimeAbundancy.zetaZeroCount` and
`ExplicitPrimeAbundancy.riemannSiegelTheta`, proves local interval integrability of
`Complex.backlundS` on `[0, ∞)`, defines Selberg's integrated argument function
`Complex.selbergS1 t = ∫ u in (0 : ℝ)..t, Complex.backlundS u`, and establishes its algebraic,
continuity, and integrability API alongside the `O(log t)` Backlund bound on `|backlundS t|`.

## Main declarations

* `Complex.backlundS_eq_zetaZeroCount_sub` — exact identity
  `backlundS T = (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) - (riemannSiegelTheta T / π + 1)`
  for `0 < T` avoiding zero ordinates.
* `Complex.backlundS_ae_eq` — almost-everywhere identification of `backlundS` on `(0, ∞)` with
  the zero-counting minus `riemannSiegelTheta` difference.
* `Complex.intervalIntegrable_backlundS` — `IntervalIntegrable backlundS volume a b` for all
  `0 ≤ a`, `0 ≤ b`.
* `Complex.selbergS1`, `Complex.selbergS1_def`, `Complex.selbergS1_zero`,
  `Complex.selbergS1_sub_selbergS1`, `Complex.continuousOn_selbergS1`,
  `Complex.intervalIntegrable_selbergS1_add_pow` — Selberg's `S₁(t)` and its API.
* `Complex.abs_backlundS_le_of_ge_ten` — `|backlundS t| ≤ 5 * Real.log t + 23` for `10 ≤ t`
  avoiding zero ordinates.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open scoped Interval

namespace Complex

private lemma backlundS_eq_aux (T : ℝ) :
    backlundS T = (1 / Real.pi) *
      (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) +
        ∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im :=
  rfl

private lemma zetaEntireCompletion_ne_zero_of_avoid {T : ℝ}
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T := by
  intro ρ hρ him
  have hdiv : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ ρ ≠ 0 :=
    (divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hρ
  let s : ZetaZeroSupport := ⟨ρ, hdiv⟩
  let i : ZetaZeroIdx := ⟨s, ⟨0, zetaZeroMult_pos s⟩⟩
  exact havoid i (by rw [zetaZeroVal_def]; exact him)

private lemma continuousOn_logDeriv_zeta_path {g : ℝ → ℂ} {s : Set ℝ} (hg : Continuous g)
    (hne1 : ∀ x ∈ s, g x ≠ 1) (hnz : ∀ x ∈ s, riemannZeta (g x) ≠ 0) :
    ContinuousOn (fun x : ℝ ↦ logDeriv riemannZeta (g x)) s := by
  intro x hx
  have han : AnalyticAt ℂ riemannZeta (g x) :=
    (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) (g x) (hne1 x hx)
  have hld : ContinuousAt (logDeriv riemannZeta) (g x) :=
    han.deriv.continuousAt.div han.continuousAt (hnz x hx)
  exact (hld.comp hg.continuousAt).continuousWithinAt

private lemma im_I_mul_integral_logDeriv_zeta_vert (T : ℝ) :
    (I * ∫ t in (0 : ℝ)..T, logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)).im =
      (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg := by
  have hre_pos : ∀ t ∈ uIcc (0 : ℝ) T, 0 < (riemannZeta ((2 : ℂ) + (t : ℂ) * I)).re :=
    fun t _ ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3)
      (re_riemannZeta_ge_one_third (by simp))
  have hne1 : ∀ t ∈ uIcc (0 : ℝ) T, (2 : ℂ) + (t : ℂ) * I ≠ 1 := fun t _ h ↦ by
    have := congrArg Complex.re h
    simp at this
  have hcont : ContinuousOn (fun t : ℝ ↦ logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))
      (uIcc 0 T) :=
    continuousOn_logDeriv_zeta_path (by fun_prop) hne1 fun t ht h0 ↦ by
      have := hre_pos t ht
      rw [h0, zero_re] at this
      exact lt_irrefl 0 this
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun y : ℝ ↦ Complex.log (riemannZeta ((2 : ℂ) + (y : ℂ) * I)))
        (I * logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)) t := by
    intro t ht
    have hline : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add (2 : ℂ)
    have hcomp : HasDerivAt (fun y : ℝ ↦ riemannZeta ((2 : ℂ) + (y : ℂ) * I))
        (deriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) * I) t :=
      ((differentiableAt_riemannZeta (hne1 t ht)).hasDerivAt.comp (t : ℂ) hline).comp_ofReal
    have hlog := hcomp.clog_real (Complex.mem_slitPlane_iff.mpr (Or.inl (hre_pos t ht)))
    rw [show deriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) * I /
        riemannZeta ((2 : ℂ) + (t : ℂ) * I) =
        I * logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I) by rw [logDeriv_apply]; ring] at hlog
    exact hlog
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_const.mul hcont).intervalIntegrable)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [ofReal_zero, zero_mul, add_zero] at hint
  have harg2 : (riemannZeta (2 : ℂ)).arg = 0 := by
    have hconj : starRingEnd ℂ (riemannZeta 2) = riemannZeta 2 := by
      have h := (riemannZeta_conj 2).symm
      rwa [map_ofNat] at h
    have him : (riemannZeta 2).im = 0 := by
      have := congrArg Complex.im hconj
      simp at this
      linarith
    have hre : 0 ≤ (riemannZeta 2).re :=
      le_trans (by norm_num) (re_riemannZeta_ge_one_third (by norm_num))
    exact Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩
  have him := congrArg Complex.im hint
  simpa [Complex.sub_im, Complex.log_im, harg2] using him

private lemma im_integral_logDeriv_zeta_horiz {T : ℝ} (hT : 0 < T)
    (hno : ∀ ρ : ℂ, TauCeti.LFunctions.zetaEntireCompletion ρ = 0 → ρ.im ≠ T) :
    (∫ σ in (2 : ℝ)..(1 / 2 : ℝ), logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im =
      -∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im := by
  have hne1 : ∀ x ∈ Icc (1 / 2 : ℝ) 2, (x : ℂ) + (T : ℂ) * I ≠ 1 := fun x _ h ↦ by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hnz : ∀ x ∈ Icc (1 / 2 : ℝ) 2, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro x hx h0
    have hre : 0 < ((x : ℂ) + (T : ℂ) * I).re := by simp; linarith [hx.1]
    have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ((x : ℂ) + (T : ℂ) * I) = 0 :=
      (zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero hre (hne1 x hx)).mpr h0
    exact hno _ hξ0 (by simp)
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)) volume (1 / 2) 2 :=
    (continuousOn_logDeriv_zeta_path (by fun_prop) hne1 hnz).intervalIntegrable_of_Icc
      (by norm_num)
  rw [intervalIntegral.integral_symm (1 / 2) 2, Complex.neg_im, ← Complex.imCLM_apply,
    ← Complex.imCLM.intervalIntegral_comp_comm hint]
  rfl

/-- For `0 < T` avoiding all imaginary parts of nontrivial zeros of `riemannZeta`,
`Complex.backlundS T` equals `(ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) -
(ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1)`. -/
theorem backlundS_eq_zetaZeroCount_sub {T : ℝ} (hT : 0 < T)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T) :
    backlundS T =
      (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) -
        (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) := by
  have hno := zetaEntireCompletion_ne_zero_of_avoid havoid
  have hpi := ExplicitPrimeAbundancy.pi_mul_zetaZeroCount_eq hT hno
  rw [backlundS_eq_aux, Complex.add_im, im_I_mul_integral_logDeriv_zeta_vert T,
    im_integral_logDeriv_zeta_horiz hT hno]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hdiff :
      (riemannZeta ((2 : ℂ) + (T : ℂ) * I)).arg +
          -∫ x in (1 / 2 : ℝ)..2, (logDeriv riemannZeta ((x : ℂ) + (T : ℂ) * I)).im =
        Real.pi * (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) -
          (ExplicitPrimeAbundancy.riemannSiegelTheta T + Real.pi) := by
    linarith
  rw [hdiff]
  field_simp

/-- Almost everywhere on `(0, ∞)`, `Complex.backlundS` agrees with the zero-counting minus
`riemannSiegelTheta` difference. -/
theorem backlundS_ae_eq :
    backlundS =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun T : ℝ ↦
        (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) -
          (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) := by
  have hU : (Set.univ : Set ZetaZeroIdx).Countable := by
    have hunion : (Set.univ : Set ZetaZeroIdx) =
        ⋃ n : ℕ, {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Icc (-(n : ℝ)) (n : ℝ)} := by
      ext i
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_Icc, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge |(zetaZeroVal i).im|
      exact ⟨n, neg_le_of_abs_le hn, (le_abs_self _).trans hn⟩
    rw [hunion]
    exact Set.countable_iUnion fun n ↦ (finite_zetaZeroIdx_im_mem_Icc (-(n : ℝ)) n).countable
  have hZ_null : volume ((fun i : ZetaZeroIdx ↦ (zetaZeroVal i).im) '' Set.univ) = 0 :=
    (hU.image _).measure_zero volume
  have havoid_ae : ∀ᵐ T : ℝ ∂volume, ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T := by
    rw [ae_iff]
    convert hZ_null using 2
    ext T
    simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae havoid_ae] with T hT
    havoid
  exact backlundS_eq_zetaZeroCount_sub hT havoid

/-- `Complex.backlundS` is interval-integrable on every interval `[a, b]` with `0 ≤ a` and
`0 ≤ b`. -/
theorem intervalIntegrable_backlundS {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable backlundS volume a b := by
  let g : ℝ → ℝ := fun T : ℝ ↦
    (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ) -
      (ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1)
  have hg_mono : Monotone (fun T : ℝ ↦ (ExplicitPrimeAbundancy.zetaZeroCount T : ℝ)) :=
    fun _ _ hxy ↦ Nat.cast_le.mpr (ExplicitPrimeAbundancy.zetaZeroCount_mono hxy)
  have hg_cont :
      Continuous (fun T : ℝ ↦ ExplicitPrimeAbundancy.riemannSiegelTheta T / Real.pi + 1) :=
    (ExplicitPrimeAbundancy.continuous_riemannSiegelTheta.div_const Real.pi).add continuous_const
  have hg_int : IntervalIntegrable g volume a b :=
    hg_mono.intervalIntegrable.sub (hg_cont.intervalIntegrable a b)
  have hsub : uIoc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
    lt_of_le_of_lt (le_min ha hb) hx.1
  have hae : g =ᵐ[volume.restrict (uIoc a b)] backlundS :=
    Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub backlundS_ae_eq)
  exact hg_int.congr_ae hae

/-- Selberg's integrated argument function `S₁(t) = ∫ u in (0 : ℝ)..t, backlundS u`. -/
noncomputable def selbergS1 (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, backlundS u

/-- Definitional unfolding of `Complex.selbergS1`. -/
theorem selbergS1_def (t : ℝ) :
    selbergS1 t = ∫ u in (0 : ℝ)..t, backlundS u :=
  rfl

/-- At `t = 0`, `selbergS1 0 = 0`. -/
@[simp, grind =]
theorem selbergS1_zero : selbergS1 0 = 0 := by
  simp [selbergS1_def]

/-- Difference of `selbergS1` values equals the interval integral of `backlundS` on `a..b` for
`0 ≤ a` and `0 ≤ b`. -/
theorem selbergS1_sub_selbergS1 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    selbergS1 b - selbergS1 a = ∫ u in a..b, backlundS u := by
  rw [selbergS1_def, selbergS1_def]
  have h0a := intervalIntegrable_backlundS le_rfl ha
  have hab := intervalIntegrable_backlundS ha hb
  linarith [intervalIntegral.integral_add_adjacent_intervals h0a hab]

/-- `Complex.selbergS1` is continuous on `[0, ∞)`. -/
theorem continuousOn_selbergS1 : ContinuousOn selbergS1 (Set.Ici (0 : ℝ)) := by
  intro t₀ ht₀
  have h0t : (0 : ℝ) ≤ t₀ + 1 := by linarith [Set.mem_Ici.mp ht₀]
  have hint := intervalIntegrable_backlundS le_rfl h0t
  have hcont_icc : ContinuousOn selbergS1 (uIcc (0 : ℝ) (t₀ + 1)) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le h0t]; exact ⟨le_rfl, h0t⟩)
    simpa only [show (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, backlundS x) = selbergS1 from
      funext fun b ↦ (selbergS1_def b).symm] using hprim
  have hmem : Set.Ico (0 : ℝ) (t₀ + 1) ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t₀ + 1), isOpen_Iio, by simp, fun x ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩⟩
  have hsub : Set.Ico (0 : ℝ) (t₀ + 1) ⊆ uIcc (0 : ℝ) (t₀ + 1) := by
    rw [uIcc_of_le h0t]
    exact Set.Ico_subset_Icc_self
  exact (hcont_icc t₀ (by rw [uIcc_of_le h0t]; exact ⟨ht₀, by linarith⟩)).mono_of_mem_nhdsWithin
    (Filter.mem_of_superset hmem hsub)

/-- For all `0 ≤ c`, `0 ≤ d`, `a : ℝ`, and `m : ℕ`, `t ↦ (selbergS1 t + a) ^ m` is
interval-integrable on `c..d`. -/
theorem intervalIntegrable_selbergS1_add_pow {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (a : ℝ)
    (m : ℕ) :
    IntervalIntegrable (fun t ↦ (selbergS1 t + a) ^ m) volume c d := by
  have hcont : ContinuousOn (fun t ↦ (selbergS1 t + a) ^ m) (Set.Ici (0 : ℝ)) :=
    (continuousOn_selbergS1.add continuousOn_const).pow m
  exact ContinuousOn.intervalIntegrable (hcont.mono fun x hx ↦ (le_min hc hd).trans hx.1)

/-- Explicit Backlund bound `|backlundS t| ≤ 5 * Real.log t + 23` for `10 ≤ t` avoiding all zero
ordinates. -/
theorem abs_backlundS_le_of_ge_ten {t : ℝ} (ht : 10 ≤ t)
    (havoid : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ t) :
    |backlundS t| ≤ 5 * Real.log t + 23 := by
  have h1 := abs_zetaZeroCount_sub_main_sub_backlundS_le (by linarith : 9 ≤ t) havoid
  have h2 := abs_zetaZeroCount_sub_main_le ht
  have h2t : 2 / t ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have htri : |backlundS t| ≤
      |(zetaZeroCount t : ℝ) - riemannVonMangoldtMain t| +
        |(zetaZeroCount t : ℝ) - (riemannVonMangoldtMain t + backlundS t)| := by
    have hsub := abs_sub ((zetaZeroCount t : ℝ) - riemannVonMangoldtMain t)
      ((zetaZeroCount t : ℝ) - (riemannVonMangoldtMain t + backlundS t))
    simpa [sub_sub_sub_cancel_left, add_sub_cancel_left] using hsub
  linarith

end Complex

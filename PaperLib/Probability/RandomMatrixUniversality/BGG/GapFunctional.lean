module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.BulkRigidity
public import PaperLib.Probability.RandomMatrixUniversality.BGG.GapCount
public import Mathlib.Analysis.Calculus.ParametricIntegral

import PaperLib.Probability.RandomMatrixUniversality.BGG.ResolventSchur
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mixed Partial Integrals and Smoothed Bulk Gap Functionals

Constructs `bggCutoff`, coordinate-wise `bggPartDeriv`, reverse-order `mixedPartial`, the
`d`-fold fundamental theorem of calculus `eq_neg_one_pow_mul_integral_mixedPartial`, the cutoff
gap test function `gapTestFn`, and `smoothedGapFunctional` together with uniform `L¹`, marginal
`L¹`, and single-entry `k`-th derivative bounds.
-/

public section
noncomputable section

open Complex Finset Filter Function MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

/-- The real normed algebra structure on complex square matrices induced by the Euclidean `L^2`
operator norm. -/
local instance instNormedAlgebraRealMatrixComplexFunc (n : Type*) [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

namespace ProbabilityTheory

/-! ### 3. `bggCutoff`, `mixedPartial`, `(d)`-fold FTC, and `smoothedGapFunctional` -/

section MixedPartialAndFunctional

/-- Smooth bump cutoff equal to `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def bggCutoff (u : ℝ) : ℝ :=
  Real.smoothTransition (u + 2) * Real.smoothTransition (2 - u)

/-- Definitional expansion of `ProbabilityTheory.bggCutoff`. -/
theorem smoothCutoff_def (u : ℝ) :
    bggCutoff u = Real.smoothTransition (u + 2) * Real.smoothTransition (2 - u) := (rfl)

theorem bgg_cutoff_nonneg (u : ℝ) : 0 ≤ bggCutoff u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem bgg_cutoff_le_one (u : ℝ) : bggCutoff u ≤ 1 := by
  rw [smoothCutoff_def]
  exact (mul_le_mul (Real.smoothTransition.le_one (u + 2)) (Real.smoothTransition.le_one (2 - u))
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem smoothCutoff_eq_one_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : bggCutoff u = 1 := by
  rcases abs_le.mp hu with ⟨h1, h2⟩
  rw [smoothCutoff_def, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

@[simp] theorem smoothCutoff_zero : bggCutoff 0 = 1 :=
  smoothCutoff_eq_one_of_abs_le (by norm_num)

theorem smoothCutoff_eq_zero_of_abs_ge {u : ℝ} (hu : 2 ≤ |u|) : bggCutoff u = 0 := by
  rcases le_abs.mp hu with h1 | h2
  · rw [smoothCutoff_def, Real.smoothTransition.zero_of_nonpos (x := 2 - u) (by linarith), mul_zero]
  · rw [smoothCutoff_def, Real.smoothTransition.zero_of_nonpos (x := u + 2) (by linarith), zero_mul]

theorem bgg_contDiff_cutoff : ContDiff ℝ ∞ bggCutoff :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The first derivative of `bggCutoff` is globally bounded on `ℝ`. -/
theorem exists_deriv_smoothCutoff_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, |deriv bggCutoff u| ≤ C := by
  have hcont : Continuous (fun u : ℝ ↦ |deriv bggCutoff u|) :=
    continuous_abs.comp (contDiff_infty_iff_deriv.mp bgg_contDiff_cutoff).2.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max 1 (max M 0), le_max_left _ _, fun u ↦ ?_⟩
  by_cases hmem : u ∈ Icc (-3 : ℝ) 3
  · have h := hM u hmem
    rw [Real.norm_eq_abs, abs_abs] at h
    exact h.trans ((le_max_left M 0).trans (le_max_right 1 _))
  · have hzero : deriv bggCutoff u = 0 := by
      rcases not_and_or.mp hmem with hlt | hgt
      · push Not at hlt
        have hev : bggCutoff =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds (by linarith : u < -2)) fun v hv ↦ by
            have hv' : v < -2 := mem_Iio.mp hv
            exact smoothCutoff_eq_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)
        rw [hev.deriv_eq, deriv_const]
      · push Not at hgt
        have hev : bggCutoff =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : 2 < u)) fun v hv ↦ by
            have hv' : 2 < v := mem_Ioi.mp hv
            exact smoothCutoff_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)
        rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]; positivity

/-- Coordinate partial derivative `∂_r f(x) = fderiv ℝ f x (Pi.single r 1)`. -/
def bggPartDeriv {d : ℕ} (r : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single r 1)

/-- Definitional expansion of `ProbabilityTheory.bggPartDeriv`. -/
theorem bggPartDeriv_def {d : ℕ} (r : Fin d) (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    bggPartDeriv r f x = fderiv ℝ f x (Pi.single r 1) := (rfl)

theorem contDiff_partialDeriv {d : ℕ} (r : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (bggPartDeriv r f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_update_eq {d : ℕ} (x : Fin d → ℝ) (r : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update x r s) (Pi.single r (1 : ℝ)) t := by
  refine hasDerivAt_pi.mpr fun q ↦ ?_
  by_cases hqr : q = r
  · subst hqr; simpa using (hasDerivAt_id t).smul_const (1 : ℝ)
  · simpa [Function.update_of_ne hqr, Pi.single_eq_of_ne hqr] using hasDerivAt_const t (x q)

theorem partialDeriv_eq_deriv_update {d : ℕ} (r : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) :
    bggPartDeriv r f x = deriv (fun s : ℝ ↦ f (Function.update x r s)) (x r) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x r (x r)) := by
    simpa only [Function.update_eq_self] using (hf.differentiable (by simp) x).hasFDerivAt
  have h1 := hf'.comp_hasDerivAt (x r) (hasDerivAt_update_eq x r (x r))
  rw [bggPartDeriv_def]
  exact h1.deriv.symm

private lemma partialDeriv_eq_zero_of_eventually_zero {d : ℕ} (r : Fin d)
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] 0) :
    bggPartDeriv r f x = 0 := by
  rw [bggPartDeriv_def, h.fderiv_eq]
  change (fderiv ℝ (fun _ : Fin d → ℝ ↦ (0 : ℝ)) x) (Pi.single r 1) = 0
  rw [fderiv_fun_const]; rfl

/-- Iterated mixed partial differentiating coordinates `d - 1, d - 2, ..., d - k` in reverse order
so coordinate `0` is differentiated outermost when `k = d`. -/
def mixedPartialFrom {d : ℕ} : ℕ → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ
  | 0, f => f
  | k + 1, f =>
      if h : d - (k + 1) < d then
        bggPartDeriv ⟨d - (k + 1), h⟩ (mixedPartialFrom k f)
      else mixedPartialFrom k f

/-- Definitional expansion of `ProbabilityTheory.mixedPartialFrom` at `0`. -/
@[simp] theorem mixedPartialFrom_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    mixedPartialFrom 0 f = f := (rfl)

/-- Full mixed partial derivative `∂_0 ∂_1 ⋯ ∂_{d-1} f` on `Fin d → ℝ`. -/
def mixedPartial (d : ℕ) (f : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  mixedPartialFrom d f

/-- Definitional expansion of `ProbabilityTheory.mixedPartial`. -/
theorem mixedPartial_def (d : ℕ) (f : (Fin d → ℝ) → ℝ) :
    mixedPartial d f = mixedPartialFrom d f := (rfl)

theorem contDiff_mixedPartialFrom {d : ℕ} (k : ℕ) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (mixedPartialFrom k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    simp only [mixedPartialFrom]
    split_ifs with h
    · exact contDiff_partialDeriv _ ih
    · exact ih

theorem contDiff_mixedPartial (d : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mixedPartial d f) :=
  contDiff_mixedPartialFrom d hf

private lemma mixedPartialFrom_eq_zero_of_eventually_zero {d : ℕ} (k : ℕ)
    {f : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ} (h : f =ᶠ[𝓝 x] 0) :
    mixedPartialFrom k f =ᶠ[𝓝 x] 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [mixedPartialFrom]
    split_ifs with hlt
    · filter_upwards [ih.eventually_nhds] with y hy
      exact partialDeriv_eq_zero_of_eventually_zero _ hy
    · exact ih

private lemma mixedPartialFrom_cons_tail {d : ℕ} (k : ℕ) (hk : k ≤ d)
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Fin d → ℝ) :
    mixedPartialFrom k f (Fin.cons t y) =
      mixedPartialFrom k (fun y' : Fin d → ℝ ↦ f (Fin.cons t y')) y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    have h1 : d + 1 - (k + 1) < d + 1 := by omega
    have h2 : d - (k + 1) < d := by omega
    have hidx : (⟨d + 1 - (k + 1), h1⟩ : Fin (d + 1)) =
        (⟨d - (k + 1), h2⟩ : Fin d).succ := by
      ext; simp; omega
    simp only [mixedPartialFrom, h1, h2, ↓reduceDIte, hidx]
    have hcd_f : ContDiff ℝ ∞ (mixedPartialFrom k f) := contDiff_mixedPartialFrom k hf
    have hcd_cons : ContDiff ℝ ∞ (fun y' : Fin d → ℝ ↦ f (Fin.cons (α := fun _ ↦ ℝ) t y')) :=
      hf.comp (contDiff_pi.mpr fun r ↦
        Fin.cases (motive := fun r ↦ ContDiff ℝ ∞ fun y' : Fin d → ℝ ↦
            Fin.cons (α := fun _ ↦ ℝ) t y' r)
          contDiff_const (fun q ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) q) r)
    have hcd_tail :
        ContDiff ℝ ∞ (mixedPartialFrom k (fun y' : Fin d → ℝ ↦ f (Fin.cons t y'))) :=
      contDiff_mixedPartialFrom k hcd_cons
    rw [partialDeriv_eq_deriv_update _ hcd_f, partialDeriv_eq_deriv_update _ hcd_tail]
    simp only [Fin.cons_succ]
    congr 1
    funext s
    have hupd : Function.update (Fin.cons (α := fun _ ↦ ℝ) t y)
          (⟨d - (k + 1), h2⟩ : Fin d).succ s =
        Fin.cons (α := fun _ ↦ ℝ) t (Function.update y ⟨d - (k + 1), h2⟩ s) := by
      funext r
      refine Fin.cases ?_ (fun q ↦ ?_) r
      · simp
      · by_cases hq : q = ⟨d - (k + 1), h2⟩
        · subst hq; simp
        · have hne : q.succ ≠ (⟨d - (k + 1), h2⟩ : Fin d).succ := (Fin.succ_injective _).ne hq
          rw [Function.update_of_ne hne, Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hq]
    rw [hupd, ih (Nat.le_of_succ_le hk)]

private lemma mixedPartial_succ_cons {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Fin d → ℝ) :
    mixedPartial (d + 1) f (Fin.cons t y) =
      deriv (fun s : ℝ ↦
        mixedPartial d (fun y' : Fin d → ℝ ↦ f (Fin.cons s y')) y) t := by
  have hlt : d + 1 - (d + 1) < d + 1 := by omega
  have hzero : (⟨d + 1 - (d + 1), hlt⟩ : Fin (d + 1)) = 0 := by ext; simp
  rw [mixedPartial_def, mixedPartialFrom]
  simp only [hlt, ↓reduceDIte, hzero]
  rw [partialDeriv_eq_deriv_update 0 (contDiff_mixedPartialFrom d hf)]
  simp only [Fin.cons_zero]
  congr 1
  funext s
  have hupd : Function.update (Fin.cons (α := fun _ ↦ ℝ) t y) 0 s =
      Fin.cons (α := fun _ ↦ ℝ) s y := by
    funext r; refine Fin.cases (by simp) (fun q ↦ by simp) r
  rw [hupd, mixedPartialFrom_cons_tail d le_rfl hf s y, mixedPartial_def]

/-- **`d`-fold Fundamental Theorem of Calculus** for smooth compactly supported functions on
`Fin d → ℝ`. -/
theorem eq_neg_one_pow_mul_integral_mixedPartial :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → ℝ}, ContDiff ℝ ∞ f →
      ∀ {R : ℝ}, 0 < R →
      (∀ x : Fin d → ℝ, (∃ r : Fin d, R ≤ |x r|) → f x = 0) →
      ∀ (a : Fin d → ℝ), (∀ r : Fin d, |a r| ≤ R) →
      f a = (-1 : ℝ) ^ d *
        ∫ E : Fin d → ℝ,
          mixedPartial d f E * ∏ r : Fin d, (Ici (a r)).indicator (1 : ℝ → ℝ) (E r)
  | 0, f, _, _, _, _, a, _ => by
      have ha : ∀ E : Fin 0 → ℝ, E = a := fun E ↦ funext fun r ↦ Fin.elim0 r
      simp only [mixedPartial_def, mixedPartialFrom_zero, Finset.univ_eq_empty, Finset.prod_empty,
        mul_one, pow_zero, one_mul, ha, integral_const, smul_eq_mul]
      rw [Measure.real_def, show (volume : Measure (Fin 0 → ℝ)) =
        Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) from rfl, Measure.pi_empty_univ,
        ENNReal.toReal_one, one_mul]
  | d + 1, f, hf, R, hR, hsupp, a, ha => by
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
      set g : (Fin (d + 1) → ℝ) → ℝ := fun E ↦
        mixedPartial (d + 1) f E *
          ∏ r : Fin (d + 1), (Ici (a r)).indicator (1 : ℝ → ℝ) (E r)
      have hmp_int : ∫ E : Fin (d + 1) → ℝ, g E =
          ∫ p : ℝ × (Fin d → ℝ), g (Fin.cons p.1 p.2) := by
        have h := hmp.integral_comp' (g := fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2))
        have hcomp : (fun E ↦ g (Fin.cons (MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (d + 1) ↦ ℝ) 0 E).1
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0 E).2)) = g := by
          funext E; congr 1
          funext r; refine Fin.cases (by simp) (fun q ↦ by simp [Fin.tail]) r
        rw [← h, hcomp]
      have hsupp_mp : ∀ E : Fin (d + 1) → ℝ, (∃ r : Fin (d + 1), R < |E r|) →
          mixedPartial (d + 1) f E = 0 := by
        intro E ⟨r, hr⟩
        have hev : f =ᶠ[𝓝 E] 0 := by
          have hopen : IsOpen {z : Fin (d + 1) → ℝ | R < |z r|} :=
            isOpen_lt continuous_const (continuous_abs.comp (continuous_apply r))
          exact Filter.eventually_of_mem (hopen.mem_nhds hr) fun z hz ↦
            hsupp z ⟨r, le_of_lt hz⟩
        exact (mixedPartialFrom_eq_zero_of_eventually_zero (d + 1) hev).eq_of_nhds
      have hint_prod :
          Integrable (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2)) volume := by
        have hcont_mp : Continuous (mixedPartial (d + 1) f) :=
          (contDiff_mixedPartial (d + 1) hf).continuous
        have hbox_comp : IsCompact (Set.pi Set.univ fun _ : Fin (d + 1) ↦ Icc (-R - 1) (R + 1)) :=
          isCompact_univ_pi fun _ ↦ isCompact_Icc
        obtain ⟨M, hM⟩ := hbox_comp.exists_bound_of_continuousOn hcont_mp.continuousOn
        set M₀ : ℝ := max M 0
        have hbd (p : ℝ × (Fin d → ℝ)) :
            ‖g (Fin.cons p.1 p.2)‖ ≤
              ((Icc (-R - 1) (R + 1)).indicator (fun _ ↦ M₀) p.1) *
                (∏ r : Fin d,
                  (Icc (-R - 1) (R + 1)).indicator (fun _ ↦ (1 : ℝ)) (p.2 r)) := by
          by_cases hall : ∀ r : Fin (d + 1), |Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r| ≤ R + 1
          · have hmem : Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 ∈
                Set.pi Set.univ (fun _ : Fin (d + 1) ↦ Icc (-R - 1) (R + 1)) := fun r _ ↦ by
              have := abs_le.mp (hall r); exact ⟨by linarith, by linarith⟩
            have hmp_bd : |mixedPartial (d + 1) f (Fin.cons p.1 p.2)| ≤ M₀ :=
              ((hM _ hmem).trans (le_max_left M 0))
            have hprod_le1 : |∏ r : Fin (d + 1),
                (Ici (a r)).indicator (1 : ℝ → ℝ) (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r)| ≤ 1 := by
              rw [Finset.abs_prod]
              refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ ?_).trans_eq
                Finset.prod_const_one
              by_cases h : Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r ∈ Ici (a r)
              · simp [Set.indicator_of_mem h]
              · simp [Set.indicator_of_notMem h]
            have hp1 : p.1 ∈ Icc (-R - 1) (R + 1) := by simpa using hmem 0 (Set.mem_univ _)
            have hp2 (r : Fin d) : p.2 r ∈ Icc (-R - 1) (R + 1) := by
              simpa using hmem r.succ (Set.mem_univ _)
            have hprod2 : ∏ r : Fin d,
                (Icc (-R - 1) (R + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) (p.2 r) = 1 :=
              Finset.prod_eq_one fun r _ ↦ Set.indicator_of_mem (hp2 r) _
            rw [Set.indicator_of_mem hp1, hprod2]
            simp only [mul_one, g, Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul hmp_bd hprod_le1 (abs_nonneg _) (le_max_right M 0)).trans_eq
              (mul_one M₀)
          · push Not at hall
            obtain ⟨r, hr⟩ := hall
            have hz : mixedPartial (d + 1) f (Fin.cons p.1 p.2) = 0 :=
              hsupp_mp _ ⟨r, by linarith⟩
            rw [show g (Fin.cons p.1 p.2) = 0 by simp [g, hz], norm_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ le_max_right M 0) _)
              (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        have hint_1 : Integrable ((Icc (-R - 1) (R + 1)).indicator (fun _ : ℝ ↦ M₀)) volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr
            (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have hint_2 : Integrable
            (fun y : Fin d → ℝ ↦ ∏ r : Fin d, (Icc (-R - 1) (R + 1)).indicator
              (fun _ : ℝ ↦ (1 : ℝ)) (y r)) volume :=
          MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin d ↦ (volume : Measure ℝ))
            (f := fun _ x ↦ (Icc (-R - 1) (R + 1)).indicator (fun _ : ℝ ↦ (1 : ℝ)) x)
            fun _ ↦ (integrable_indicator_iff measurableSet_Icc).mpr
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have hg_meas :
            AEStronglyMeasurable (fun p : ℝ × (Fin d → ℝ) ↦ g (Fin.cons p.1 p.2)) volume := by
          have hcons :
              Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
            continuous_pi fun r ↦
              Fin.cases (motive := fun r ↦ Continuous fun p : ℝ × (Fin d → ℝ) ↦
                  Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r)
                continuous_fst (fun q ↦ (continuous_apply q).comp continuous_snd) r
          refine (hcont_mp.comp hcons).aestronglyMeasurable.mul ?_
          exact (Finset.measurable_prod Finset.univ fun r _ ↦
            (measurable_const.indicator measurableSet_Ici).comp
              ((continuous_apply r).comp hcons).measurable).aestronglyMeasurable
        exact (hint_1.mul_prod hint_2).mono' hg_meas (.of_forall hbd)
      have hinner (y : Fin d → ℝ) :
          ∫ t : ℝ, g (Fin.cons t y) =
            -(mixedPartial d (fun y' ↦ f (Fin.cons (a 0) y')) y *
              ∏ r : Fin d, (Ici (a r.succ)).indicator (1 : ℝ → ℝ) (y r)) := by
        have hfactor (t : ℝ) : g (Fin.cons t y) =
            (∏ r : Fin d, (Ici (a r.succ)).indicator (1 : ℝ → ℝ) (y r)) *
              (deriv (fun s : ℝ ↦ mixedPartial d (fun y' ↦ f (Fin.cons s y')) y) t *
                (Ici (a 0)).indicator (1 : ℝ → ℝ) t) := by
          simp only [g, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
            mixedPartial_succ_cons hf t y]
          ring
        simp_rw [hfactor]
        rw [integral_const_mul]
        set φ : ℝ → ℝ := fun s ↦ mixedPartial d (fun y' ↦ f (Fin.cons s y')) y
        have hφ_cd : ContDiff ℝ ∞ φ := by
          have h_eq : φ = fun s ↦ mixedPartialFrom d f (Fin.cons (α := fun _ ↦ ℝ) s y) :=
            funext fun s ↦ by
              dsimp only [φ]
              rw [mixedPartial_def, mixedPartialFrom_cons_tail d le_rfl hf s y]
          rw [h_eq]
          exact (contDiff_mixedPartialFrom d hf).comp
            (contDiff_pi.mpr fun r ↦
              Fin.cases (motive := fun r ↦ ContDiff ℝ ∞ fun s : ℝ ↦
                  Fin.cons (α := fun _ ↦ ℝ) s y r)
                contDiff_id (fun _ ↦ contDiff_const) r)
        have hφ_zero (s : ℝ) (hs : R < |s|) : φ s = 0 := by
          have hev : (fun y' : Fin d → ℝ ↦ f (Fin.cons s y')) =ᶠ[𝓝 y] 0 :=
            .of_forall fun y' ↦ hsupp (Fin.cons s y') ⟨0, by simpa using le_of_lt hs⟩
          exact (mixedPartialFrom_eq_zero_of_eventually_zero d hev).eq_of_nhds
        have hφ'_zero (t : ℝ) (ht : R + 1 < t) : deriv φ t = 0 := by
          have hev : φ =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : R < t)) fun s hs ↦ by
              have hs' : R < s := mem_Ioi.mp hs
              exact hφ_zero s (by rw [abs_of_pos (by linarith)]; exact hs')
          rw [hev.deriv_eq, deriv_const]
        have ha0_le : a 0 ≤ R + 1 := by linarith [(abs_le.mp (ha 0)).2]
        have h1d :
            ∫ t : ℝ, deriv φ t * (Ici (a 0)).indicator (1 : ℝ → ℝ) t = -φ (a 0) := by
          have hae_eq :
              (fun t : ℝ ↦ deriv φ t * (Ici (a 0)).indicator (1 : ℝ → ℝ) t) =ᵐ[volume]
                (Ioc (a 0) (R + 1)).indicator (deriv φ) := by
            have hne : ∀ᵐ t : ℝ ∂volume, t ≠ a 0 := by
              rw [ae_iff]; simp
            filter_upwards [hne] with t ht
            by_cases h1 : a 0 ≤ t
            · by_cases h2 : t ≤ R + 1
              · have hmem : t ∈ Ioc (a 0) (R + 1) := ⟨lt_of_le_of_ne h1 ht.symm, h2⟩
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
              · push Not at h2
                have hnot : t ∉ Ioc (a 0) (R + 1) := fun h ↦ not_le.mpr h2 h.2
                rw [Set.indicator_of_notMem hnot, hφ'_zero t h2, zero_mul]
            · have hnot : t ∉ Ioc (a 0) (R + 1) := fun h ↦ h1 h.1.le
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot, mul_zero]
          rw [integral_congr_ae hae_eq, integral_indicator measurableSet_Ioc,
            ← intervalIntegral.integral_of_le ha0_le]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a 0) (b := R + 1)
            (fun t _ ↦ (hφ_cd.differentiable (by simp) t).hasDerivAt)
            ((contDiff_infty_iff_deriv.mp hφ_cd).2.continuous.intervalIntegrable (a 0) (R + 1))
          rw [hftc, hφ_zero (R + 1) (by rw [abs_of_pos (by linarith)]; linarith), zero_sub]
        rw [h1d]; ring
      rw [hmp_int, Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
      simp_rw [hinner]
      rw [integral_neg]
      have hf_tail : ContDiff ℝ ∞ (fun y' : Fin d → ℝ ↦ f (Fin.cons (α := fun _ ↦ ℝ) (a 0) y')) :=
        hf.comp (contDiff_pi.mpr fun r ↦
          Fin.cases (motive := fun r ↦ ContDiff ℝ ∞ fun y' : Fin d → ℝ ↦
              Fin.cons (α := fun _ ↦ ℝ) (a 0) y' r)
            contDiff_const (fun q ↦ contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) q) r)
      have hsupp_tail :
          ∀ y : Fin d → ℝ, (∃ r : Fin d, R ≤ |y r|) → f (Fin.cons (a 0) y) = 0 :=
        fun y ⟨r, hr⟩ ↦ hsupp (Fin.cons (a 0) y) ⟨r.succ, by simpa using hr⟩
      have hih := eq_neg_one_pow_mul_integral_mixedPartial d hf_tail hR hsupp_tail
        (Fin.tail a) (fun r ↦ ha r.succ)
      have hcons_a : Fin.cons (a 0) (Fin.tail a) = a := Fin.cons_self_tail a
      rw [hcons_a] at hih
      calc f a = (-1 : ℝ) ^ d * ∫ E : Fin d → ℝ,
              mixedPartial d (fun y' ↦ f (Fin.cons (a 0) y')) E *
                ∏ r : Fin d, (Ici (a r.succ)).indicator (1 : ℝ → ℝ) (E r) := hih
        _ = (-1 : ℝ) ^ (d + 1) * -∫ E : Fin d → ℝ,
              mixedPartial d (fun y' ↦ f (Fin.cons (a 0) y')) E *
                ∏ r : Fin d, (Ici (a r.succ)).indicator (1 : ℝ → ℝ) (E r) := by
            rw [pow_succ]; ring

/-- Smooth bulk gap test function on `Fin (m + 1) → ℝ`:
`bggCutoff ((x 0 - γ_{i.rev}) / L₀) * O (fun q ↦ N * ρ_sc(γ_{i.rev}) * (x q.succ - x 0))`. -/
def gapTestFn (N : ℕ) {m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N) (L₀ : ℝ)
    (x : Fin (m + 1) → ℝ) : ℝ :=
  bggCutoff ((x 0 - semicircleClassicalLocation N i.rev) / L₀) *
    O (fun q : Fin m ↦
      (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
        (x q.succ - x 0))

/-- Definitional expansion of `ProbabilityTheory.gapTestFn`. -/
theorem gapTestFn_def (N : ℕ) {m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N) (L₀ : ℝ)
    (x : Fin (m + 1) → ℝ) :
    gapTestFn N O i L₀ x =
      bggCutoff ((x 0 - semicircleClassicalLocation N i.rev) / L₀) *
        O (fun q : Fin m ↦
          (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
            (x q.succ - x 0)) := (rfl)

theorem contDiff_gapTestFn (N : ℕ) {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO : ContDiff ℝ ∞ O) (i : Fin N) (L₀ : ℝ) :
    ContDiff ℝ ∞ (gapTestFn N O i L₀) := by
  have h1 : ContDiff ℝ ∞ (fun x : Fin (m + 1) → ℝ ↦
      bggCutoff ((x 0 - semicircleClassicalLocation N i.rev) / L₀)) :=
    bgg_contDiff_cutoff.comp
      (((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) (0 : Fin (m + 1))).sub
        contDiff_const).div_const L₀)
  have h2 : ContDiff ℝ ∞ (fun x : Fin (m + 1) → ℝ ↦
      O (fun q : Fin m ↦
        (N : ℝ) * stdSemicircleDensity (semicircleClassicalLocation N i.rev) *
          (x q.succ - x 0))) :=
    hO.comp (contDiff_pi.mpr fun q ↦
      contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) q.succ).sub
        (contDiff_apply ℝ (fun _ : Fin (m + 1) ↦ ℝ) 0)))
  exact h1.mul h2

/-- Smoothed bulk gap functional obtained by substituting `smoothStep (bggSmoothCnt A η (E r) -
(i + r))` for the sharp eigenvalue indicators in the `(m + 1)`-fold FTC identity for
`gapTestFn`. -/
def smoothedGapFunctional {N m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N) (L₀ η : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) *
    ∫ E : Fin (m + 1) → ℝ,
      mixedPartial (m + 1) (gapTestFn N O i L₀) E *
        ∏ r : Fin (m + 1), smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ))

/-- Definitional expansion of `ProbabilityTheory.smoothedGapFunctional`. -/
theorem smoothedGapFunctional_def {N m : ℕ} (O : (Fin m → ℝ) → ℝ) (i : Fin N) (L₀ η : ℝ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    smoothedGapFunctional O i L₀ η A =
      (-1 : ℝ) ^ (m + 1) *
        ∫ E : Fin (m + 1) → ℝ,
          mixedPartial (m + 1) (gapTestFn N O i L₀) E *
            ∏ r : Fin (m + 1),
              smoothStep (bggSmoothCnt A η (E r) - ((i.val + r.val : ℕ) : ℝ)) :=
  (rfl)

private lemma mixedPartialFrom_const_mul {d : ℕ} (k : ℕ) (c : ℝ)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (x : Fin d → ℝ) :
    mixedPartialFrom k (fun y ↦ c * f y) x = c * mixedPartialFrom k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [mixedPartialFrom]
    split_ifs with hlt
    · have hfn : mixedPartialFrom k (fun y ↦ c * f y) = fun y ↦ c * mixedPartialFrom k f y :=
        funext ih
      rw [hfn, partialDeriv_eq_deriv_update _ (contDiff_const.mul (contDiff_mixedPartialFrom k hf)),
        partialDeriv_eq_deriv_update _ (contDiff_mixedPartialFrom k hf)]
      simp only [deriv_const_mul_field]
    · exact ih x

private lemma mixedPartialFrom_comp_affine {d : ℕ} (k : ℕ) (hk : k ≤ d) (s t : ℝ)
    {O : (Fin d → ℝ) → ℝ} (hO : ContDiff ℝ ∞ O) (y : Fin d → ℝ) :
    mixedPartialFrom k (fun z : Fin d → ℝ ↦ O (fun q ↦ s * (z q - t))) y =
      s ^ k * mixedPartialFrom k O (fun q ↦ s * (y q - t)) := by
  induction k generalizing y with
  | zero => simp [mixedPartialFrom]
  | succ k ih =>
    have hlt : d - (k + 1) < d := by omega
    simp only [mixedPartialFrom, hlt, ↓reduceDIte]
    set r : Fin d := ⟨d - (k + 1), hlt⟩
    have hfn : mixedPartialFrom k (fun z : Fin d → ℝ ↦ O (fun q ↦ s * (z q - t))) =
        fun z ↦ s ^ k * mixedPartialFrom k O (fun q ↦ s * (z q - t)) :=
      funext (ih (Nat.le_of_succ_le hk))
    have haff : ContDiff ℝ ∞ (fun z : Fin d → ℝ ↦ fun q ↦ s * (z q - t)) :=
      contDiff_pi.mpr fun q ↦
        contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) q).sub contDiff_const)
    have hcdG : ContDiff ℝ ∞ (mixedPartialFrom k O) := contDiff_mixedPartialFrom k hO
    have hcd_lhs : ContDiff ℝ ∞
        (fun z : Fin d → ℝ ↦ s ^ k * mixedPartialFrom k O (fun q ↦ s * (z q - t))) :=
      contDiff_const.mul (hcdG.comp haff)
    rw [hfn, partialDeriv_eq_deriv_update r hcd_lhs,
      partialDeriv_eq_deriv_update r hcdG, deriv_const_mul_field]
    have hchain : deriv (fun u : ℝ ↦
          mixedPartialFrom k O (fun q ↦ s * (Function.update y r u q - t))) (y r) =
        deriv (fun v : ℝ ↦
            mixedPartialFrom k O (Function.update (fun q ↦ s * (y q - t)) r v))
          (s * (y r - t)) * s := by
      have hcomp_eq : (fun u : ℝ ↦
            mixedPartialFrom k O (fun q ↦ s * (Function.update y r u q - t))) =
          (fun v : ℝ ↦
              mixedPartialFrom k O (Function.update (fun q ↦ s * (y q - t)) r v)) ∘
            (fun u : ℝ ↦ s * (u - t)) := by
        funext u; congr 1; funext q
        by_cases hqr : q = r
        · subst hqr; simp
        · simp [Function.update_of_ne hqr]
      rw [hcomp_eq]
      have hd1 : DifferentiableAt ℝ
          (fun v : ℝ ↦ mixedPartialFrom k O (Function.update (fun q ↦ s * (y q - t)) r v))
          (s * (y r - t)) :=
        ((hcdG.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
          (hasDerivAt_update_eq _ r _)).differentiableAt
      have hd2 : HasDerivAt (fun u : ℝ ↦ s * (u - t)) s (y r) := by
        simpa using ((hasDerivAt_id (y r)).sub_const t).const_mul s
      exact (hd1.hasDerivAt.comp (y r) hd2).deriv
    rw [hchain, pow_succ]; ring

/-- Explicit `L¹`, support, and marginal `L¹` bounds for
`mixedPartial (m + 1) (gapTestFn N O i L₀)` uniform in `N`, `i`, and `L₀`. -/
theorem exists_mixedPartial_gapTestFn_bounds {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_cd : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) :
    ∃ R_O C_O : ℝ, 0 < R_O ∧ 0 < C_O ∧
      (∀ u : Fin m → ℝ, (∃ q : Fin m, R_O < |u q|) → O u = 0) ∧
      ∀ {N : ℕ} (i : Fin N) {L₀ : ℝ} (_hL₀ : 0 < L₀),
        let γ := semicircleClassicalLocation N i.rev
        let s := (N : ℝ) * stdSemicircleDensity γ
        0 < s → R_O / s ≤ L₀ →
        (∀ E : Fin (m + 1) → ℝ,
          (2 * L₀ < |E 0 - γ| ∨ ∃ q : Fin m, R_O < |s * (E q.succ - E 0)|) →
          mixedPartial (m + 1) (gapTestFn N O i L₀) E = 0) ∧
        Integrable (fun E : Fin (m + 1) → ℝ ↦
          |mixedPartial (m + 1) (gapTestFn N O i L₀) E|) volume ∧
        (∫ E : Fin (m + 1) → ℝ, |mixedPartial (m + 1) (gapTestFn N O i L₀) E| ≤
          C_O * (1 + s * L₀)) ∧
        (∀ (r₀ : Fin (m + 1)) (g : ℝ → ℝ),
          Measurable g → (∀ u, 0 ≤ g u) → (∀ u, g u ≤ 1) →
          ∫ E : Fin (m + 1) → ℝ,
              |mixedPartial (m + 1) (gapTestFn N O i L₀) E| * g (E r₀) ≤
            C_O * (s + L₀⁻¹) * ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), g u) := by
  obtain ⟨R₀, hR₀⟩ := hO_supp.isCompact.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set R_O : ℝ := max R₀ 1
  have hRO_pos : 0 < R_O := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hO_zero_of_gt :
      ∀ u : Fin m → ℝ, (∃ q : Fin m, R_O < |u q|) → O =ᶠ[𝓝 u] 0 := by
    intro u ⟨q, hq⟩
    have hopen : IsOpen {v : Fin m → ℝ | R_O < |v q|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_apply q))
    refine Filter.eventually_of_mem (hopen.mem_nhds hq) fun v hv ↦ ?_
    have hv' : R_O < |v q| := hv
    by_contra hne
    have hmem : v ∈ Metric.closedBall (0 : Fin m → ℝ) R₀ := hR₀ (subset_tsupport O hne)
    have hnorm : ‖v‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have hq_le : |v q| ≤ R₀ := (norm_le_pi_norm v q).trans hnorm
    linarith [le_max_left R₀ 1]
  set G : (Fin m → ℝ) → ℝ := mixedPartial m O
  have hG_cd : ContDiff ℝ ∞ G := contDiff_mixedPartial m hO_cd
  have hG_zero_of_gt :
      ∀ u : Fin m → ℝ, (∃ q : Fin m, R_O < |u q|) → G u = 0 ∧ fderiv ℝ G u = 0 := by
    intro u hu
    have hev : G =ᶠ[𝓝 u] 0 :=
      mixedPartialFrom_eq_zero_of_eventually_zero m (hO_zero_of_gt u hu)
    refine ⟨by simpa only [Pi.zero_apply] using hev.eq_of_nhds, ?_⟩
    rw [hev.fderiv_eq]
    change fderiv ℝ (fun _ : Fin m → ℝ ↦ (0 : ℝ)) u = 0
    rw [fderiv_fun_const]; rfl
  have hbox_comp : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Icc (-R_O) R_O) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hbox_comp.exists_bound_of_continuousOn hG_cd.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hbox_comp.exists_bound_of_continuousOn
    (hG_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨C_χ, hCχ_ge1, hCχ_bd⟩ := exists_deriv_smoothCutoff_bound
  set M_O : ℝ := max M₁ 1
  set M'_O : ℝ := max M₂ 1
  have hMO_pos : 0 < M_O := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM'O_pos : 0 < M'_O := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bd (u : Fin m → ℝ) : |G u| ≤ M_O := by
    by_cases h : ∀ q : Fin m, |u q| ≤ R_O
    · have hmem : u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Icc (-R_O) R_O) :=
        fun q _ ↦ abs_le.mp (h q)
      exact (hM₁ u hmem).trans (le_max_left _ _)
    · push Not at h
      rw [(hG_zero_of_gt u h).1, abs_zero]; positivity
  have hfG_bd (u : Fin m → ℝ) : ‖fderiv ℝ G u‖ ≤ M'_O := by
    by_cases h : ∀ q : Fin m, |u q| ≤ R_O
    · have hmem : u ∈ Set.pi Set.univ (fun _ : Fin m ↦ Icc (-R_O) R_O) :=
        fun q _ ↦ abs_le.mp (h q)
      exact (hM₂ u hmem).trans (le_max_left _ _)
    · push Not at h
      rw [(hG_zero_of_gt u h).2, norm_zero]; positivity
  set C_O : ℝ := 4 * (C_χ * M_O + M'_O) * (2 * R_O) ^ m
  refine ⟨R_O, C_O, hRO_pos, by positivity,
    fun u hu ↦ by simpa only [Pi.zero_apply] using (hO_zero_of_gt u hu).eq_of_nhds, ?_⟩
  intro N i L₀ hL₀ γ s hs hRL
  set ψ := gapTestFn N O i L₀
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_gapTestFn N hO_cd i L₀
  have hmp_cons (t : ℝ) (y : Fin m → ℝ) :
      mixedPartial (m + 1) ψ (Fin.cons t y) =
        (deriv bggCutoff ((t - γ) / L₀) * L₀⁻¹) * (s ^ m * G (fun q ↦ s * (y q - t))) +
        bggCutoff ((t - γ) / L₀) *
          (s ^ m * fderiv ℝ G (fun q ↦ s * (y q - t)) (fun _ ↦ -s)) := by
    rw [mixedPartial_succ_cons hψ_cd t y]
    have hinner_eq : (fun u : ℝ ↦ mixedPartial m (fun y' ↦ ψ (Fin.cons u y')) y) =
        fun u ↦ bggCutoff ((u - γ) / L₀) * (s ^ m * G (fun q ↦ s * (y q - u))) := by
      funext u
      have hψ_eq : (fun y' : Fin m → ℝ ↦ ψ (Fin.cons u y')) =
          fun y' ↦ bggCutoff ((u - γ) / L₀) * O (fun q ↦ s * (y' q - u)) := by
        funext y'; simp [ψ, gapTestFn_def, γ, s]
      have hOaff_cd : ContDiff ℝ ∞ (fun y' : Fin m → ℝ ↦ O (fun q ↦ s * (y' q - u))) :=
        hO_cd.comp (contDiff_pi.mpr fun q ↦
          contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) q).sub contDiff_const))
      rw [hψ_eq, mixedPartial_def,
        mixedPartialFrom_const_mul m (bggCutoff ((u - γ) / L₀)) hOaff_cd y,
        mixedPartialFrom_comp_affine m le_rfl s u hO_cd y]
      rfl
    rw [hinner_eq]
    have hd1 : HasDerivAt (fun u : ℝ ↦ bggCutoff ((u - γ) / L₀))
        (deriv bggCutoff ((t - γ) / L₀) * L₀⁻¹) t := by
      have hlin : HasDerivAt (fun u : ℝ ↦ (u - γ) / L₀) L₀⁻¹ t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const γ).div_const L₀
      exact (bgg_contDiff_cutoff.differentiable (by simp) _).hasDerivAt.comp t hlin
    have hd2 : HasDerivAt (fun u : ℝ ↦ s ^ m * G (fun q ↦ s * (y q - u)))
        (s ^ m * fderiv ℝ G (fun q ↦ s * (y q - t)) (fun _ ↦ -s)) t := by
      have hvec : HasDerivAt (fun u : ℝ ↦ fun q : Fin m ↦ s * (y q - u)) (fun _ ↦ -s) t :=
        hasDerivAt_pi.mpr fun q ↦ by
          simpa using ((hasDerivAt_id t).const_sub (y q)).const_mul s
      exact (((hG_cd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hvec).const_mul _
    exact (hd1.mul hd2).deriv
  have hsupp_mp : ∀ E : Fin (m + 1) → ℝ,
      (2 * L₀ < |E 0 - γ| ∨ ∃ q : Fin m, R_O < |s * (E q.succ - E 0)|) →
      mixedPartial (m + 1) ψ E = 0 := by
    intro E hE
    rw [← Fin.cons_self_tail E, hmp_cons]
    rcases hE with h0 | ⟨q, hq⟩
    · have hcut0 : bggCutoff ((E 0 - γ) / L₀) = 0 :=
        smoothCutoff_eq_zero_of_abs_ge (by
          rw [abs_div, abs_of_pos hL₀, le_div_iff₀ hL₀]; linarith)
      have hdcut0 : deriv bggCutoff ((E 0 - γ) / L₀) = 0 := by
        have hgt : 2 < |(E 0 - γ) / L₀| := by
          rw [abs_div, abs_of_pos hL₀, lt_div_iff₀ hL₀]; exact h0
        have hev : bggCutoff =ᶠ[𝓝 ((E 0 - γ) / L₀)] fun _ : ℝ ↦ (0 : ℝ) := by
          have hopen : IsOpen {u : ℝ | 2 < |u|} := isOpen_lt continuous_const continuous_abs
          exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun u hu ↦
            smoothCutoff_eq_zero_of_abs_ge (le_of_lt hu)
        rw [hev.deriv_eq, deriv_const]
      simp [hcut0, hdcut0]
    · have hGt := hG_zero_of_gt (fun r ↦ s * (Fin.tail E r - E 0)) ⟨q, by simpa [Fin.tail] using hq⟩
      simp [hGt.1, hGt.2]
  set A_c : ℝ := (C_χ * M_O * L₀⁻¹ + M'_O * s) * s ^ m
  have hAc_nn : 0 ≤ A_c := by positivity
  set W : (Fin (m + 1) → ℝ) → ℝ := fun E ↦
    A_c * ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) (E 0) *
      ∏ q : Fin m, (Icc (E 0 - R_O / s) (E 0 + R_O / s)).indicator (1 : ℝ → ℝ) (E q.succ))
  have hpt_W (E : Fin (m + 1) → ℝ) : |mixedPartial (m + 1) ψ E| ≤ W E := by
    by_cases h0 : 2 * L₀ < |E 0 - γ|
    · rw [hsupp_mp E (Or.inl h0), abs_zero]
      exact mul_nonneg hAc_nn (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    · by_cases hq : ∃ q : Fin m, R_O < |s * (E q.succ - E 0)|
      · rw [hsupp_mp E (Or.inr hq), abs_zero]
        exact mul_nonneg hAc_nn (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      · push Not at h0 hq
        have hmem0 : E 0 ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀) := by
          rcases abs_le.mp h0 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
        have hmemq (q : Fin m) : E q.succ ∈ Icc (E 0 - R_O / s) (E 0 + R_O / s) := by
          have h1 : |E q.succ - E 0| ≤ R_O / s := by
            rw [le_div_iff₀ hs, mul_comm]
            simpa [abs_mul, abs_of_pos hs] using hq q
          rcases abs_le.mp h1 with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
        have hW_eq : W E = A_c := by
          have hprod1 : ∏ q : Fin m,
              (Icc (E 0 - R_O / s) (E 0 + R_O / s)).indicator (1 : ℝ → ℝ) (E q.succ) = 1 :=
            Finset.prod_eq_one fun q _ ↦ by rw [Set.indicator_of_mem (hmemq q), Pi.one_apply]
          simp only [W, Set.indicator_of_mem hmem0, Pi.one_apply, hprod1, mul_one]
        rw [hW_eq, ← Fin.cons_self_tail E, hmp_cons]
        have h1 : |(deriv bggCutoff ((E 0 - γ) / L₀) * L₀⁻¹) *
            (s ^ m * G (fun q ↦ s * (Fin.tail E q - E 0)))| ≤
              C_χ * M_O * L₀⁻¹ * s ^ m := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hL₀),
            abs_of_pos (pow_pos hs m)]
          have hstep1 := mul_le_mul_of_nonneg_right (hCχ_bd ((E 0 - γ) / L₀))
            (inv_nonneg.mpr hL₀.le)
          have hstep2 := mul_le_mul_of_nonneg_left
            (hG_bd (fun q ↦ s * (Fin.tail E q - E 0))) (pow_nonneg hs.le m)
          exact (mul_le_mul hstep1 hstep2 (by positivity) (by positivity)).trans_eq (by ring)
        have h2 : |bggCutoff ((E 0 - γ) / L₀) *
            (s ^ m * fderiv ℝ G (fun q ↦ s * (Fin.tail E q - E 0)) (fun _ ↦ -s))| ≤
            M'_O * s * s ^ m := by
          rw [abs_mul, abs_mul, abs_of_nonneg (bgg_cutoff_nonneg _),
            abs_of_pos (pow_pos hs m)]
          have hfnorm : ‖(fun _ : Fin m ↦ -s)‖ ≤ s := by
            refine (pi_norm_le_iff_of_nonneg hs.le).mpr fun _ ↦ ?_
            simp [abs_of_pos hs]
          have hfd :
              |fderiv ℝ G (fun q ↦ s * (Fin.tail E q - E 0)) (fun _ ↦ -s)| ≤ M'_O * s := by
            have h := ContinuousLinearMap.le_opNorm
              (fderiv ℝ G (fun q ↦ s * (Fin.tail E q - E 0))) (fun _ ↦ -s)
            rw [Real.norm_eq_abs] at h
            exact h.trans (mul_le_mul (hfG_bd _) hfnorm (norm_nonneg _) hM'O_pos.le)
          calc bggCutoff ((E 0 - γ) / L₀) *
                  (s ^ m * |fderiv ℝ G (fun q ↦ s * (Fin.tail E q - E 0)) (fun _ ↦ -s)|)
              ≤ 1 * (s ^ m * (M'_O * s)) :=
                mul_le_mul (bgg_cutoff_le_one _)
                  (mul_le_mul_of_nonneg_left hfd (pow_nonneg hs.le m)) (by positivity) zero_le_one
            _ = M'_O * s * s ^ m := by ring
        calc |(deriv bggCutoff ((E 0 - γ) / L₀) * L₀⁻¹) *
                (s ^ m * G (fun q ↦ s * (Fin.tail E q - E 0))) +
              bggCutoff ((E 0 - γ) / L₀) *
                (s ^ m * fderiv ℝ G (fun q ↦ s * (Fin.tail E q - E 0)) (fun _ ↦ -s))|
            ≤ C_χ * M_O * L₀⁻¹ * s ^ m + M'_O * s * s ^ m :=
              (abs_add_le _ _).trans (add_le_add h1 h2)
          _ = A_c := by dsimp only [A_c]; ring
  have hint_prod_box (t : ℝ) :
      ∫ y : Fin m → ℝ,
        ∏ q : Fin m, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q) =
      (2 * R_O / s) ^ m := by
    rw [MeasureTheory.integral_fintype_prod_volume_eq_pow]
    have h1d : ∫ u : ℝ, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u =
        2 * R_O / s := by
      rw [integral_indicator measurableSet_Icc]
      simp only [Pi.one_apply]
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Icc_of_le (by linarith [div_pos hRO_pos hs])]
      ring
    simp [h1d]
  have hmp_split (h : (Fin (m + 1) → ℝ) → ℝ) :
      ∫ E : Fin (m + 1) → ℝ, h E =
        ∫ p : ℝ × (Fin m → ℝ), h (Fin.cons p.1 p.2) := by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have h1 := hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) ↦ h (Fin.cons p.1 p.2))
    have hcomp : (fun E ↦ h (Fin.cons (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (m + 1) ↦ ℝ) 0 E).1
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 E).2)) = h := by
      funext E; congr 1; funext r; refine Fin.cases (by simp) (fun q ↦ by simp [Fin.tail]) r
    rw [← h1, hcomp]
  have hint_W_prod :
      Integrable (fun p : ℝ × (Fin m → ℝ) ↦ W (Fin.cons p.1 p.2)) volume := by
    have hmeas_W : Measurable (fun p : ℝ × (Fin m → ℝ) ↦ W (Fin.cons p.1 p.2)) := by
      refine measurable_const.mul ((measurable_const.indicator measurableSet_Icc |>.comp
        measurable_fst).mul (Finset.measurable_prod Finset.univ fun q _ ↦ ?_))
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hms : MeasurableSet
          {p : ℝ × (Fin m → ℝ) | p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} :=
        (measurableSet_le (measurable_fst.sub_const (R_O / s))
          ((measurable_pi_apply q).comp measurable_snd)).inter
          (measurableSet_le ((measurable_pi_apply q).comp measurable_snd)
            (measurable_fst.add_const (R_O / s)))
      have heq : (fun p : ℝ × (Fin m → ℝ) ↦
            (Icc (p.1 - R_O / s) (p.1 + R_O / s)).indicator (1 : ℝ → ℝ) (p.2 q)) =
          {p : ℝ × (Fin m → ℝ) | p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)}.indicator
            (fun _ ↦ (1 : ℝ)) := by
        funext p
        by_cases hp : p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)
        · have hp' : p ∈ {p : ℝ × (Fin m → ℝ) | p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} := hp
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']; rfl
        · have hp' : p ∉ {p : ℝ × (Fin m → ℝ) | p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} := hp
          rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
      rw [heq]; exact measurable_const.indicator hms
    have hW_bd (p : ℝ × (Fin m → ℝ)) :
        ‖W (Fin.cons p.1 p.2)‖ ≤
          A_c * ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) p.1 *
            ∏ q : Fin m,
              (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator (1 : ℝ → ℝ) (p.2 q)) := by
      have hW_nn : 0 ≤ W (Fin.cons p.1 p.2) :=
        mul_nonneg hAc_nn (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.prod_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      rw [Real.norm_eq_abs, abs_of_nonneg hW_nn]
      dsimp only [W]; simp only [Fin.cons_zero, Fin.cons_succ]
      by_cases hp1 : p.1 ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀)
      · simp only [Set.indicator_of_mem hp1, Pi.one_apply, one_mul]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) fun q _ ↦ ?_) hAc_nn
        by_cases hpq : p.2 q ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)
        · have hpq3 : p.2 q ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀) :=
            ⟨by linarith [hp1.1, hpq.1], by linarith [hp1.2, hpq.2]⟩
          rw [Set.indicator_of_mem hpq, Set.indicator_of_mem hpq3]
        · rw [Set.indicator_of_notMem hpq]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · rw [Set.indicator_of_notMem hp1, zero_mul, mul_zero, zero_mul, mul_zero]
    have hdom : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
        A_c * ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) p.1 *
          ∏ q : Fin m,
            (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator (1 : ℝ → ℝ) (p.2 q))) volume :=
      (((integrable_indicator_iff measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))).mul_prod
        (MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
          fun _ ↦ (integrable_indicator_iff measurableSet_Icc).mpr
            (integrableOn_const (hs := measure_Icc_lt_top.ne)))).const_mul A_c
    exact hdom.mono' hmeas_W.aestronglyMeasurable (.of_forall hW_bd)
  have hint_W : Integrable W volume := by
    have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hcomp : (fun p : ℝ × (Fin m → ℝ) ↦ W (Fin.cons p.1 p.2)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) = W := by
      funext E; simp only [Function.comp_apply]; congr 1
      funext r; refine Fin.cases (by simp) (fun q ↦ by simp [Fin.tail]) r
    rw [← hcomp]
    exact (hmp2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint_W_prod
  have hint_mp : Integrable (fun E : Fin (m + 1) → ℝ ↦ |mixedPartial (m + 1) ψ E|) volume :=
    hint_W.mono' ((continuous_abs.comp (contDiff_mixedPartial (m + 1) hψ_cd).continuous)
      |>.aestronglyMeasurable) (.of_forall fun E ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hpt_W E)
  have hL1_W :
      ∫ E : Fin (m + 1) → ℝ, W E = 4 * (C_χ * M_O + M'_O * (s * L₀)) * (2 * R_O) ^ m := by
    rw [hmp_split W, Measure.volume_eq_prod, integral_prod _ hint_W_prod]
    have hinner (t : ℝ) : ∫ y : Fin m → ℝ, W (Fin.cons t y) =
        A_c * (2 * R_O / s) ^ m *
          (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t := by
      simp only [W, Fin.cons_zero, Fin.cons_succ]
      rw [integral_const_mul, integral_const_mul, hint_prod_box t]; ring
    simp_rw [hinner]
    rw [integral_const_mul, integral_indicator measurableSet_Icc]
    simp only [Pi.one_apply]
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
    have hpow : s ^ m * (2 * R_O / s) ^ m = (2 * R_O) ^ m := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hs.ne')]
    calc A_c * (2 * R_O / s) ^ m * (γ + 2 * L₀ - (γ - 2 * L₀))
        = (C_χ * M_O * L₀⁻¹ + M'_O * s) * (4 * L₀) * (s ^ m * (2 * R_O / s) ^ m) := by
          dsimp only [A_c]; ring
      _ = (C_χ * M_O * L₀⁻¹ + M'_O * s) * (4 * L₀) * (2 * R_O) ^ m := by rw [hpow]
      _ = 4 * (C_χ * M_O + M'_O * (s * L₀)) * (2 * R_O) ^ m := by
          field_simp [hL₀.ne']
  have hL1_mp :
      ∫ E : Fin (m + 1) → ℝ, |mixedPartial (m + 1) ψ E| ≤ C_O * (1 + s * L₀) := by
    refine (integral_mono hint_mp hint_W hpt_W).trans ?_
    rw [hL1_W]
    dsimp only [C_O]
    have h1 : C_χ * M_O + M'_O * (s * L₀) ≤ (C_χ * M_O + M'_O) * (1 + s * L₀) := by
      have hnn1 : 0 ≤ C_χ * M_O := by positivity
      have hnn2 : 0 ≤ M'_O := hM'O_pos.le
      have hnn3 : 0 ≤ s * L₀ := by positivity
      nlinarith
    have hpow_nn : 0 ≤ (2 * R_O) ^ m := by positivity
    nlinarith
  refine ⟨hsupp_mp, hint_mp, hL1_mp, ?_⟩
  intro r₀ g hg_meas hg_nn hg_le1
  have hint_Wg : Integrable (fun E : Fin (m + 1) → ℝ ↦ W E * g (E r₀)) volume :=
    hint_W.mono' (hint_W.aestronglyMeasurable.mul
      (hg_meas.comp (measurable_pi_apply r₀)).aestronglyMeasurable)
      (.of_forall fun E ↦ by
        have hW_nn : 0 ≤ W E := (abs_nonneg _).trans (hpt_W E)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (hg_nn _))]
        exact mul_le_of_le_one_right hW_nn (hg_le1 _))
  have hint_mpg : Integrable (fun E : Fin (m + 1) → ℝ ↦
      |mixedPartial (m + 1) ψ E| * g (E r₀)) volume :=
    hint_Wg.mono' (hint_mp.aestronglyMeasurable.mul
      (hg_meas.comp (measurable_pi_apply r₀)).aestronglyMeasurable)
      (.of_forall fun E ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn _))]
        exact mul_le_mul_of_nonneg_right (hpt_W E) (hg_nn _))
  refine (integral_mono hint_mpg hint_Wg fun E ↦
    mul_le_mul_of_nonneg_right (hpt_W E) (hg_nn _)).trans ?_
  have hint_Wg_prod (r₁ : Fin (m + 1)) : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      W (Fin.cons p.1 p.2) * g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r₁)) volume := by
    have hcons : Continuous (fun p : ℝ × (Fin m → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2) :=
      continuous_pi fun r ↦
        Fin.cases (motive := fun r ↦ Continuous fun p : ℝ × (Fin m → ℝ) ↦
            Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r)
          continuous_fst (fun q ↦ (continuous_apply q).comp continuous_snd) r
    have hmeas_g : Measurable (fun p : ℝ × (Fin m → ℝ) ↦
        g (Fin.cons (α := fun _ ↦ ℝ) p.1 p.2 r₁)) :=
      hg_meas.comp ((measurable_pi_apply r₁).comp hcons.measurable)
    refine hint_W_prod.mono' (hint_W_prod.aestronglyMeasurable.mul
      hmeas_g.aestronglyMeasurable) (.of_forall fun p ↦ ?_)
    have hW_nn : 0 ≤ W (Fin.cons p.1 p.2) := (abs_nonneg _).trans (hpt_W _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW_nn (hg_nn _))]
    exact mul_le_of_le_one_right hW_nn (hg_le1 _)
  have hAc_mul : A_c * (2 * R_O / s) ^ m ≤ C_O * (s + L₀⁻¹) := by
    have hpow : s ^ m * (2 * R_O / s) ^ m = (2 * R_O) ^ m := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero m hs.ne')]
    have heq : A_c * (2 * R_O / s) ^ m = (C_χ * M_O * L₀⁻¹ + M'_O * s) * (2 * R_O) ^ m := by
      calc A_c * (2 * R_O / s) ^ m
          = (C_χ * M_O * L₀⁻¹ + M'_O * s) * (s ^ m * (2 * R_O / s) ^ m) := by
            dsimp only [A_c]; ring
        _ = (C_χ * M_O * L₀⁻¹ + M'_O * s) * (2 * R_O) ^ m := by rw [hpow]
    rw [heq]; dsimp only [C_O]
    have hnn1 : 0 ≤ C_χ * M_O := by positivity
    have hnn2 : 0 ≤ M'_O := hM'O_pos.le
    have hnn3 : 0 ≤ (2 * R_O) ^ m := by positivity
    have hnn4 : 0 ≤ L₀⁻¹ := inv_nonneg.mpr hL₀.le
    have hstep : C_χ * M_O * L₀⁻¹ + M'_O * s ≤ 4 * (C_χ * M_O + M'_O) * (s + L₀⁻¹) := by
      nlinarith [mul_nonneg hnn1 hs.le, mul_nonneg hnn2 hnn4]
    calc (C_χ * M_O * L₀⁻¹ + M'_O * s) * (2 * R_O) ^ m
        ≤ (4 * (C_χ * M_O + M'_O) * (s + L₀⁻¹)) * (2 * R_O) ^ m :=
          mul_le_mul_of_nonneg_right hstep hnn3
      _ = 4 * (C_χ * M_O + M'_O) * (2 * R_O) ^ m * (s + L₀⁻¹) := by ring
  have hg_int3 : Integrable ((Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g) volume :=
    ((integrable_indicator_iff (f := fun _ : ℝ ↦ (1 : ℝ)) measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))).mono'
      (hg_meas.indicator measurableSet_Icc).aestronglyMeasurable (.of_forall fun u ↦ by
        by_cases hu : u ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀)
        · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, Real.norm_eq_abs,
            abs_of_nonneg (hg_nn u)]
          exact hg_le1 u
        · simp [Set.indicator_of_notMem hu])
  have hIcc_eq_interval : ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u =
      ∫ u in (γ - 3 * L₀)..(γ + 3 * L₀), g u := by
    rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine Fin.cases ?_ (fun q₀ ↦ ?_) r₀
  · rw [hmp_split (fun E ↦ W E * g (E 0)), Measure.volume_eq_prod,
      integral_prod _ (hint_Wg_prod 0)]
    have hinner (t : ℝ) :
        ∫ y : Fin m → ℝ, W (Fin.cons t y) * g (Fin.cons (α := fun _ ↦ ℝ) t y 0) =
        A_c * (2 * R_O / s) ^ m *
          ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t * g t) := by
      simp only [W, Fin.cons_zero, Fin.cons_succ]
      have hrew : (fun y : Fin m → ℝ ↦
            A_c * ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
              ∏ q : Fin m, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q)) *
              g t) =
          fun y ↦ (A_c *
              ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t * g t)) *
            ∏ q : Fin m, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q) := by
        funext y; ring
      rw [hrew, integral_const_mul, hint_prod_box t]; ring
    simp_rw [hinner]
    rw [integral_const_mul, ← hIcc_eq_interval]
    refine mul_le_mul hAc_mul (integral_mono ?_ hg_int3 fun t ↦ ?_)
      (integral_nonneg fun t ↦
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hg_nn t))
      (by positivity)
    · exact ((integrable_indicator_iff (f := fun _ : ℝ ↦ (1 : ℝ)) measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).mono'
        ((measurable_const.indicator measurableSet_Icc).mul hg_meas).aestronglyMeasurable
        (.of_forall fun t ↦ by
          by_cases ht : t ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀)
          · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Pi.one_apply, one_mul,
              Real.norm_eq_abs, abs_of_nonneg (hg_nn t)]
            exact hg_le1 t
          · simp [Set.indicator_of_notMem ht])
    · by_cases ht : t ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀)
      · have ht3 : t ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀) :=
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht3, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem ht, zero_mul]
        exact Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos q₀).ne'
    rw [hmp_split (fun E ↦ W E * g (E q₀.succ)), Measure.volume_eq_prod,
      integral_prod _ (hint_Wg_prod q₀.succ)]
    have hinner (t : ℝ) :
        ∫ y : Fin (m' + 1) → ℝ,
          W (Fin.cons t y) * g (Fin.cons (α := fun _ ↦ ℝ) t y q₀.succ) =
        A_c * (2 * R_O / s) ^ m' *
          ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
            ∫ u : ℝ,
              (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u * g u) := by
      simp only [W, Fin.cons_zero, Fin.cons_succ]
      have hrew : (fun y : Fin (m' + 1) → ℝ ↦
            A_c * ((Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
              ∏ q : Fin (m' + 1),
                (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q)) *
              g (y q₀)) =
          fun y ↦ (A_c * (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t) *
            ((∏ q : Fin (m' + 1),
                (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q)) *
              g (y q₀)) := by
        funext y; ring
      rw [hrew, integral_const_mul]
      have hmpq := volume_preserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) q₀
      set Fq : ℝ × (Fin m' → ℝ) → ℝ := fun p ↦
        ((Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) p.1 * g p.1) *
          ∏ q : Fin m', (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (p.2 q)
      have hcomp_q : (fun y : Fin (m' + 1) → ℝ ↦
            (∏ q : Fin (m' + 1),
                (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (y q)) *
              g (y q₀)) =
          fun y ↦ Fq (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) q₀ y) := by
        funext y
        simp only [Fq, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
          Fin.removeNth]
        rw [Fin.prod_univ_succAbove _ q₀]
        ring
      rw [hcomp_q, hmpq.integral_comp' (g := Fq), Measure.volume_eq_prod]
      dsimp only [Fq]
      rw [integral_prod_mul
        (f := fun u : ℝ ↦ (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u * g u)
        (g := fun z : Fin m' → ℝ ↦
          ∏ q : Fin m', (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (z q))]
      have hprod_m' : ∫ z : Fin m' → ℝ,
          ∏ q : Fin m', (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) (z q) =
          (2 * R_O / s) ^ m' := by
        rw [MeasureTheory.integral_fintype_prod_volume_eq_pow]
        have h1d : ∫ u : ℝ, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u =
            2 * R_O / s := by
          rw [integral_indicator measurableSet_Icc]
          simp only [Pi.one_apply]
          rw [setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le (by linarith [div_pos hRO_pos hs])]
          ring
        simp [h1d]
      rw [hprod_m']; ring
    simp_rw [hinner]
    rw [integral_const_mul]
    set K : ℝ → ℝ → ℝ := fun t u ↦
      (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
        ((Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u * g u)
    have hK_eq (t : ℝ) :
        (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
          ∫ u : ℝ, (Icc (t - R_O / s) (t + R_O / s)).indicator (1 : ℝ → ℝ) u * g u =
        ∫ u : ℝ, K t u := by
      simp only [K, integral_const_mul]
    simp_rw [hK_eq]
    have hint_K : Integrable (Function.uncurry K) (volume.prod volume) := by
      have hmeas_K : Measurable (Function.uncurry K) := by
        have hms : MeasurableSet
            {p : ℝ × ℝ | p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} :=
          (measurableSet_le (measurable_fst.sub_const (R_O / s)) measurable_snd).inter
            (measurableSet_le measurable_snd (measurable_fst.add_const (R_O / s)))
        have heq : Function.uncurry K = fun p : ℝ × ℝ ↦
            (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) p.1 *
              ({p : ℝ × ℝ | p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)}.indicator
                (fun _ ↦ (1 : ℝ)) p * g p.2) := by
          funext p; dsimp only [Function.uncurry, K]
          by_cases hp : p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)
          · have hp' : p ∈ {p : ℝ × ℝ | p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} := hp
            rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']; rfl
          · have hp' : p ∉ {p : ℝ × ℝ | p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)} := hp
            rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
        rw [heq]
        exact ((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul
          ((measurable_const.indicator hms).mul (hg_meas.comp measurable_snd))
      have hdom : Integrable (fun p : ℝ × ℝ ↦
          (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) p.1 *
            (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator (1 : ℝ → ℝ) p.2) (volume.prod volume) :=
        ((integrable_indicator_iff (f := (1 : ℝ → ℝ)) measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))).mul_prod
          ((integrable_indicator_iff (f := (1 : ℝ → ℝ)) measurableSet_Icc).mpr
            (integrableOn_const (hs := measure_Icc_lt_top.ne)))
      refine hdom.mono' hmeas_K.aestronglyMeasurable (.of_forall fun p ↦ ?_)
      have hK_nn : 0 ≤ Function.uncurry K p :=
        mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hg_nn _))
      rw [Real.norm_eq_abs, abs_of_nonneg hK_nn]
      dsimp only [Function.uncurry, K]
      by_cases h1 : p.1 ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀)
      · simp only [Set.indicator_of_mem h1, Pi.one_apply, one_mul]
        by_cases h2 : p.2 ∈ Icc (p.1 - R_O / s) (p.1 + R_O / s)
        · have h3 : p.2 ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀) :=
            ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
          simp only [Set.indicator_of_mem h2, Set.indicator_of_mem h3, Pi.one_apply, one_mul]
          exact hg_le1 p.2
        · rw [Set.indicator_of_notMem h2, zero_mul]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
      · rw [Set.indicator_of_notMem h1, zero_mul, zero_mul]
    rw [integral_integral_swap hint_K]
    have hu_bd (u : ℝ) : ∫ t : ℝ, K t u ≤
        (2 * R_O / s) * (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := by
      have hpt_t (t : ℝ) : K t u ≤
          (Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ) t *
            (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := by
        dsimp only [K]
        by_cases h1 : t ∈ Icc (γ - 2 * L₀) (γ + 2 * L₀)
        · by_cases h2 : u ∈ Icc (t - R_O / s) (t + R_O / s)
          · have h3 : u ∈ Icc (γ - 3 * L₀) (γ + 3 * L₀) :=
              ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
            have h4 : t ∈ Icc (u - R_O / s) (u + R_O / s) :=
              ⟨by linarith [h2.2], by linarith [h2.1]⟩
            simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
              Set.indicator_of_mem h4, Pi.one_apply, one_mul, le_refl]
          · rw [Set.indicator_of_notMem h2, zero_mul, mul_zero]
            exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
              (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)
        · rw [Set.indicator_of_notMem h1, zero_mul]
          exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)
      have hint_Iu :
          Integrable ((Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ)) volume :=
        (integrable_indicator_iff (f := (1 : ℝ → ℝ)) measurableSet_Icc).mpr
          (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hint_Ku : Integrable (fun t : ℝ ↦ K t u) volume :=
        (hint_Iu.mul_const ((Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u)).mono'
          (by
            have heq_t : (fun t : ℝ ↦ K t u) = fun t ↦
                (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
                  ((Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ) t * g u) := by
              funext t; dsimp only [K]
              have hiff : u ∈ Icc (t - R_O / s) (t + R_O / s) ↔
                  t ∈ Icc (u - R_O / s) (u + R_O / s) := by
                simp only [Set.mem_Icc]; constructor <;> intro h <;>
                  exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
              by_cases ht : t ∈ Icc (u - R_O / s) (u + R_O / s)
              · simp only [Set.indicator_of_mem (hiff.mpr ht),
                  Set.indicator_of_mem ht, Pi.one_apply]
              · rw [Set.indicator_of_notMem (fun h ↦ ht (hiff.mp h)), Set.indicator_of_notMem ht]
            rw [heq_t]
            have hmeas_t : Measurable (fun t : ℝ ↦
                (Icc (γ - 2 * L₀) (γ + 2 * L₀)).indicator (1 : ℝ → ℝ) t *
                  ((Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ) t * g u)) :=
              (measurable_const.indicator measurableSet_Icc).mul
                ((measurable_const.indicator measurableSet_Icc).mul measurable_const)
            exact hmeas_t.aestronglyMeasurable)
          (.of_forall fun t ↦ by
            have hnn : 0 ≤ K t u :=
              mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
                (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hg_nn _))
            rw [Real.norm_eq_abs, abs_of_nonneg hnn]
            exact hpt_t t)
      calc ∫ t : ℝ, K t u
          ≤ ∫ t : ℝ, (Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ) t *
              (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u :=
            integral_mono hint_Ku (hint_Iu.mul_const _) hpt_t
        _ = (∫ t : ℝ, (Icc (u - R_O / s) (u + R_O / s)).indicator (1 : ℝ → ℝ) t) *
              (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := integral_mul_const _ _
        _ = (2 * R_O / s) * (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := by
            rw [integral_indicator measurableSet_Icc]
            simp only [Pi.one_apply]
            rw [setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Icc_of_le (by linarith [div_pos hRO_pos hs])]
            ring
    have hint_u :
        Integrable (fun u : ℝ ↦ ∫ t : ℝ, K t u) volume := hint_K.integral_prod_right
    have hstep : ∫ u : ℝ, ∫ t : ℝ, K t u ≤
        (2 * R_O / s) * ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := by
      calc ∫ u : ℝ, ∫ t : ℝ, K t u
          ≤ ∫ u : ℝ, (2 * R_O / s) * (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u :=
            integral_mono hint_u (hg_int3.const_mul _) hu_bd
        _ = (2 * R_O / s) * ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u :=
            integral_const_mul _ _
    rw [← hIcc_eq_interval]
    calc A_c * (2 * R_O / s) ^ m' * ∫ u : ℝ, ∫ t : ℝ, K t u
        ≤ A_c * (2 * R_O / s) ^ m' *
            ((2 * R_O / s) * ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (A_c * (2 * R_O / s) ^ (m' + 1)) *
            ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u := by
          rw [pow_succ]; ring
      _ ≤ C_O * (s + L₀⁻¹) *
            ∫ u : ℝ, (Icc (γ - 3 * L₀) (γ + 3 * L₀)).indicator g u :=
          mul_le_mul_of_nonneg_right hAc_mul
            (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ hg_nn _) _)

private lemma contDiff_fin_prod_real : ∀ {d : ℕ} {h : Fin d → ℝ → ℝ},
    (∀ r, ContDiff ℝ ∞ (h r)) → ContDiff ℝ ∞ (fun s : ℝ ↦ ∏ r : Fin d, h r s)
  | 0, _, _ => by simpa only [Finset.univ_eq_empty, Finset.prod_empty] using contDiff_const
  | d + 1, h, hcd => by
      have hsplit : (fun s : ℝ ↦ ∏ r : Fin (d + 1), h r s) =
          (fun s : ℝ ↦ ∏ r : Fin d, h r.castSucc s) * h (Fin.last d) := by
        funext s; exact Fin.prod_univ_castSucc (fun r ↦ h r s)
      rw [hsplit]
      exact (contDiff_fin_prod_real fun r ↦ hcd r.castSucc).mul (hcd (Fin.last d))

private lemma contDiff_iteratedDeriv_real {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∀ k : ℕ, ContDiff ℝ ∞ (iteratedDeriv k g)
  | 0 => by simpa only [iteratedDeriv_zero] using hg
  | k + 1 => by
      rw [iteratedDeriv_succ']
      exact contDiff_iteratedDeriv_real (contDiff_infty_iff_deriv.mp hg).2 k

/-- Differentiating `t ↦ smoothedGapFunctional O i L₀ η (A + t • symmElementary a b)` `j ≤ k`
times under the `E`-integral yields `|d^j/dt^j smoothedGapFunctional| ≤ C * (1 + s * L₀) * M^j`
whenever all resolvent entries on `[-4, 4] + i η` are bounded by `M ≥ 1`. -/
theorem exists_iteratedDeriv_smoothedGapFunctional_bound {m : ℕ} {O : (Fin m → ℝ) → ℝ}
    (hO_cd : ContDiff ℝ ∞ O) (hO_supp : HasCompactSupport O) (k : ℕ) :
    ∃ R_O C_d : ℝ, 0 < R_O ∧ 0 < C_d ∧
      ∀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (_hA : A.IsHermitian)
        (a b : Fin N) (i : Fin N) {L₀ η t M : ℝ} (_hL₀ : 0 < L₀) (_hη : 0 < η)
        (_hM : 1 ≤ M),
        let γ := semicircleClassicalLocation N i.rev
        let s := (N : ℝ) * stdSemicircleDensity γ
        0 < s → R_O / s ≤ L₀ → 3 * L₀ ≤ 1 →
        (∀ x ∈ Icc (-4 : ℝ) 4, ∀ p q : Fin N,
          ‖(A + t • Matrix.symmElementary a b -
            ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ M) →
        ContDiff ℝ ∞ (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
          (A + u • Matrix.symmElementary a b)) ∧
        ∀ j ≤ k,
          |iteratedDeriv j (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η
            (A + u • Matrix.symmElementary a b)) t| ≤
            C_d * (1 + s * L₀) * M ^ j := by
  obtain ⟨R_O, C_O, hRO_pos, hCO_pos, _, hmp_bds⟩ :=
    exists_mixedPartial_gapTestFn_bounds hO_cd hO_supp
  obtain ⟨C_p, hCp_pos, hprod_bd⟩ := exists_iteratedDeriv_prod_smoothStep_bound (m + 1) k
  refine ⟨R_O, C_O * C_p, hRO_pos, mul_pos hCO_pos hCp_pos, ?_⟩
  intro N A hA a b i L₀ η t M hL₀ hη hM γ s hs hRL h3L hres_bd
  obtain ⟨hsupp_mp, hint_mp, hL1_mp, _⟩ := hmp_bds i hL₀ hs hRL
  set B := Matrix.symmElementary a b
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary a b
  set w : (Fin (m + 1) → ℝ) → ℝ := mixedPartial (m + 1) (gapTestFn N O i L₀)
  set P : ℝ → (Fin (m + 1) → ℝ) → ℝ := fun u E ↦
    ∏ r : Fin (m + 1),
      smoothStep (bggSmoothCnt (A + u • B) η (E r) - ((i.val + r.val : ℕ) : ℝ))
  have hP_cd (E : Fin (m + 1) → ℝ) : ContDiff ℝ ∞ (fun u : ℝ ↦ P u E) :=
    contDiff_fin_prod_real fun r ↦ contDiff_smoothStep.comp
      ((contDiff_smoothedCount_add_smul hA hB hη (E r)).sub contDiff_const)
  have hglobal_M (u : ℝ) (x : ℝ) (p q : Fin N) :
      ‖(A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ max 1 η⁻¹ := by
    have hAt : (A + u • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
    have h := norm_resolvent_apply_le hAt (z := (x : ℂ) + (η : ℂ) * I) (by simpa using hη) p q
    have h' : ‖(A + u • B - ((x : ℂ) + (η : ℂ) * I) • 1)⁻¹ p q‖ ≤ η⁻¹ := by simpa using h
    exact h'.trans (le_max_right 1 η⁻¹)
  have hmeas_Fn (k' : ℕ) : ∀ u : ℝ, AEStronglyMeasurable
      (fun E ↦ w E * iteratedDeriv k' (fun v ↦ P v E) u) volume := by
    induction k' with
    | zero =>
      intro u
      have hAt : (A + u • B).IsHermitian := hA.add (hB.smul (by simp [IsSelfAdjoint]))
      have hP_cont : Continuous (fun E ↦ P u E) :=
        continuous_finsetProd Finset.univ fun r _ ↦
          contDiff_smoothStep.continuous.comp
            (((continuous_smoothedCount hAt hη).comp (continuous_apply r)).sub continuous_const)
      have hw_cont : Continuous w :=
        (contDiff_mixedPartial (m + 1) (contDiff_gapTestFn N hO_cd i L₀)).continuous
      exact (hw_cont.mul hP_cont).aestronglyMeasurable
    | succ k' ihk =>
      intro u
      have hlim : ∀ E, Tendsto (fun q : ℕ ↦
          ((q : ℝ) + 1) * (w E * iteratedDeriv k' (fun v ↦ P v E) (u + ((q : ℝ) + 1)⁻¹) -
            w E * iteratedDeriv k' (fun v ↦ P v E) u)) atTop
          (𝓝 (w E * iteratedDeriv (k' + 1) (fun v ↦ P v E) u)) := fun E ↦ by
        have hd :=
          (((contDiff_iteratedDeriv_real (hP_cd E) k').differentiable (by simp) u).hasDerivAt)
          |>.const_mul (w E)
        rw [← iteratedDeriv_succ] at hd
        have hseq : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (.of_forall fun q ↦ Set.mem_Ioi.mpr (by positivity))
        refine (hd.tendsto_slope_zero_right.comp hseq).congr fun q ↦ ?_
        simp only [Function.comp_apply, smul_eq_mul, inv_inv]
      exact aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
        (fun q : ℕ ↦ ((ihk (u + ((q : ℝ) + 1)⁻¹)).sub (ihk u)).const_mul ((q : ℝ) + 1))
        (.of_forall hlim)
  have hparam_step (k' : ℕ) (u₀ : ℝ) :
      HasDerivAt (fun v : ℝ ↦ ∫ E : Fin (m + 1) → ℝ,
          w E * iteratedDeriv k' (fun s ↦ P s E) v)
        (∫ E : Fin (m + 1) → ℝ, w E * iteratedDeriv (k' + 1) (fun s ↦ P s E) u₀) u₀ := by
    obtain ⟨C_next, _, hbd_next⟩ := exists_iteratedDeriv_prod_smoothStep_bound (m + 1) (k' + 1)
    have hF_int : Integrable (fun E ↦ w E * iteratedDeriv k' (fun s ↦ P s E) u₀) volume :=
      (hint_mp.mul_const (C_next * max 1 η⁻¹ ^ k')).mono' (hmeas_Fn k' u₀) (.of_forall fun E ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact hbd_next hA a b hη (le_max_left 1 η⁻¹) E (fun r ↦ ((i.val + r.val : ℕ) : ℝ))
          (fun r p q ↦ hglobal_M u₀ (E r) p q) (fun p q ↦ hglobal_M u₀ (-4) p q) k'
          (Nat.le_succ k'))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (x₀ := u₀) (μ := volume)
      (F := fun u E ↦ w E * iteratedDeriv k' (fun s ↦ P s E) u)
      (F' := fun u E ↦ w E * iteratedDeriv (k' + 1) (fun s ↦ P s E) u)
      (bound := fun E ↦ |w E| * (C_next * max 1 η⁻¹ ^ (k' + 1)))
      Filter.univ_mem (.of_forall (hmeas_Fn k')) hF_int (hmeas_Fn (k' + 1) u₀)
      (.of_forall fun E u _ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact hbd_next hA a b hη (le_max_left 1 η⁻¹) E (fun r ↦ ((i.val + r.val : ℕ) : ℝ))
          (fun r p q ↦ hglobal_M u (E r) p q) (fun p q ↦ hglobal_M u (-4) p q) (k' + 1)
          le_rfl)
      (hint_mp.mul_const _)
      (.of_forall fun E u _ ↦ by
        have hd :=
          (((contDiff_iteratedDeriv_real (hP_cd E) k').differentiable (by simp) u).hasDerivAt)
          |>.const_mul (w E)
        rwa [← iteratedDeriv_succ] at hd)).2
  have hderiv_comm : ∀ n : ℕ, ∀ u : ℝ,
      iteratedDeriv n (fun v : ℝ ↦ ∫ E : Fin (m + 1) → ℝ, w E * P v E) u =
        ∫ E : Fin (m + 1) → ℝ, w E * iteratedDeriv n (fun v ↦ P v E) u := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun v ↦ ∫ E, w E * P v E) =
        fun v ↦ ∫ E, w E * iteratedDeriv n (fun s ↦ P s E) v from funext ih]
      exact (hparam_step n u).deriv
  have hcd_int : ContDiff ℝ ∞ (fun u : ℝ ↦ ∫ E : Fin (m + 1) → ℝ, w E * P u E) := by
    refine contDiff_of_differentiable_iteratedDeriv fun n _ ↦ ?_
    have heq : iteratedDeriv n (fun u : ℝ ↦ ∫ E : Fin (m + 1) → ℝ, w E * P u E) =
        fun u ↦ ∫ E : Fin (m + 1) → ℝ, w E * iteratedDeriv n (fun s ↦ P s E) u :=
      funext (hderiv_comm n)
    rw [heq]
    exact fun u ↦ (hparam_step n u).differentiableAt
  have hfn_eq : (fun u : ℝ ↦ smoothedGapFunctional O i L₀ η (A + u • B)) =
      fun u ↦ (-1 : ℝ) ^ (m + 1) * ∫ E : Fin (m + 1) → ℝ, w E * P u E := by
    funext u; rw [smoothedGapFunctional_def]
  rw [hfn_eq]
  refine ⟨contDiff_const.mul hcd_int, fun j hj ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, hderiv_comm j t, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  have hγ_mem : γ ∈ Ioo (-2 : ℝ) 2 := semicircleClassicalLocation_mem_Ioo N i.rev
  have hpt_bd (E : Fin (m + 1) → ℝ) :
      |w E * iteratedDeriv j (fun v ↦ P v E) t| ≤ |w E| * (C_p * M ^ j) := by
    by_cases h0 : 2 * L₀ < |E 0 - γ|
    · rw [hsupp_mp E (Or.inl h0), zero_mul, abs_zero]; positivity
    · by_cases hq : ∃ q : Fin m, R_O < |s * (E q.succ - E 0)|
      · rw [hsupp_mp E (Or.inr hq), zero_mul, abs_zero]; positivity
      · push Not at h0 hq
        have hEr_in (r : Fin (m + 1)) : E r ∈ Icc (-4 : ℝ) 4 := by
          refine Fin.cases ?_ (fun q ↦ ?_) r
          · rcases abs_le.mp h0 with ⟨h1, h2⟩
            exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
          · have h1 : |E q.succ - E 0| ≤ L₀ := by
              have hdiv : |E q.succ - E 0| ≤ R_O / s := by
                rw [le_div_iff₀ hs, mul_comm]
                simpa [abs_mul, abs_of_pos hs] using hq q
              exact hdiv.trans hRL
            rcases abs_le.mp h0 with ⟨ha, hb⟩
            rcases abs_le.mp h1 with ⟨hc, hd⟩
            exact ⟨by linarith [hγ_mem.1], by linarith [hγ_mem.2]⟩
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact hprod_bd hA a b hη hM E (fun r ↦ ((i.val + r.val : ℕ) : ℝ))
          (fun r p q ↦ hres_bd (E r) (hEr_in r) p q)
          (fun p q ↦ hres_bd (-4) ⟨le_rfl, by norm_num⟩ p q) j hj
  calc |∫ E : Fin (m + 1) → ℝ, w E * iteratedDeriv j (fun v ↦ P v E) t|
      ≤ ∫ E : Fin (m + 1) → ℝ, |w E * iteratedDeriv j (fun v ↦ P v E) t| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ E : Fin (m + 1) → ℝ, |w E| * (C_p * M ^ j) := by
        refine integral_mono ?_ (hint_mp.mul_const _) hpt_bd
        exact (hint_mp.mul_const (C_p * M ^ j)).mono'
          (continuous_abs.comp_aestronglyMeasurable (hmeas_Fn j t))
          (.of_forall fun E ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hpt_bd E)
    _ = (∫ E : Fin (m + 1) → ℝ, |w E|) * (C_p * M ^ j) := integral_mul_const _ _
    _ ≤ (C_O * (1 + s * L₀)) * (C_p * M ^ j) :=
        mul_le_mul_of_nonneg_right hL1_mp (by positivity)
    _ = (C_O * C_p) * (1 + s * L₀) * M ^ j := by ring

end MixedPartialAndFunctional

end ProbabilityTheory

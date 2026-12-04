module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Semiclassical Cubic Nonlinear Schrödinger Equation and Moving-Frame Reduction

Analytical foundation for the periodic semiclassical cubic nonlinear Schrödinger equation (NLS)
on $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ and its 1D WKB modulation and Galilean–gauge
moving-frame reduction.

## Main declarations

* `TauCeti.PDE.IsMultiPeriodicTwoPi`, `TauCeti.PDE.coordPartial`, `TauCeti.PDE.torusLaplacian`,
  `TauCeti.PDE.IsPeriodicSemiclassicalNLS`: $2\pi$-periodic functions on $\mathbb{R}^d$, coordinate
  partials, toroidal Laplacian, and classical $C^2$ solutions of
  $i \varepsilon \partial_t u + \frac{\varepsilon^2}{2} \Delta u = \lambda \varepsilon |u|^2 u$.
* `TauCeti.PDE.semiclassicalMass`, `TauCeti.PDE.semiclassicalEnergy`,
  `TauCeti.PDE.IsPeriodicSemiclassicalNLS.semiclassicalMass_eq`,
  `TauCeti.PDE.IsPeriodicSemiclassicalNLS.semiclassicalEnergy_eq`,
  `TauCeti.PDE.semiclassicalPlaneWave`: multi-dimensional mass/energy conservation and exact
  plane-wave solutions.
* `TauCeti.PDE.IsPeriodicSemiclassicalNLS1D`, `TauCeti.PDE.semiclassicalMass1D`,
  `TauCeti.PDE.semiclassicalEnergy1D`,
  `TauCeti.PDE.IsPeriodicSemiclassicalNLS1D.semiclassicalMass1D_eq`,
  `TauCeti.PDE.IsPeriodicSemiclassicalNLS1D.semiclassicalEnergy1D_eq`: 1D periodic semiclassical
  and moving-frame cubic NLS and conservation laws.
* `TauCeti.PDE.IsEnvelopeTransportSol`, `TauCeti.PDE.envelopeSol`,
  `TauCeti.PDE.isEnvelopeTransportSol_envelopeSol`,
  `TauCeti.PDE.IsEnvelopeTransportSol.eq_envelopeSol`: hyperbolic modulation IVP, explicit
  solution, smoothness, and characteristic uniqueness.
* `TauCeti.PDE.carrierWave1D`, `TauCeti.PDE.wkbApprox1D`, `TauCeti.PDE.toMovingFrame`,
  `TauCeti.PDE.fromMovingFrame`, `TauCeti.PDE.toMovingFrame_wkbApprox1D`,
  `TauCeti.PDE.isPeriodicSemiclassicalNLS1D_fromMovingFrame_iff`: carrier wave, WKB ansatz, and
  exact Galilean–gauge PDE equivalence.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TauCeti.PDE

/-! ### Private analytical helpers -/

private lemma periodic_deriv_aux {f : ℝ → ℂ} {P : ℝ} (hf : Function.Periodic f P) :
    Function.Periodic (deriv f) P := fun x ↦ by
  rw [← deriv_comp_add_const f P x]; congr 1; ext y; exact hf y

private lemma is_const_of_continuousOn_Icc_of_hasDerivAt_zero {T : ℝ} {F : ℝ → ℝ}
    (hcont : ContinuousOn F (Set.Icc 0 T)) (hderiv : ∀ t ∈ Set.Ioo 0 T, HasDerivAt F 0 t) :
    ∀ t ∈ Set.Icc 0 T, F t = F 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) ht0
      (hcont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hsub : F t - F 0 = 0 :=
      (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr ht0.ne')
    linarith

private lemma re_conj_mul_I_real_mul (z : ℂ) (r : ℝ) :
    (starRingEnd ℂ z * (Complex.I * (r : ℂ) * z)).re = 0 := by
  have h : starRingEnd ℂ z * (Complex.I * (r : ℂ) * z) = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    have hn : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc starRingEnd ℂ z * (Complex.I * (r : ℂ) * z)
        = (starRingEnd ℂ z * z) * (r : ℂ) * Complex.I := by ring
      _ = ((r * ‖z‖ ^ 2 : ℝ) : ℂ) * Complex.I := by rw [hn]; push_cast; ring
  rw [h, Complex.mul_I_re, Complex.ofReal_im, neg_zero]

private lemma re_conj_mul_I_real_mul_norm_sq (z : ℂ) (lam : ℝ) :
    (starRingEnd ℂ z * (Complex.I * (lam : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) * z)).re = 0 := by
  have h := re_conj_mul_I_real_mul z (lam * ‖z‖ ^ 2)
  rw [Complex.ofReal_mul] at h; convert h using 2; ring

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (starRingEnd ℂ (f t) * f').re) t := by
  have h := hf.norm_sq
  rw [Complex.inner, mul_comm f' (starRingEnd ℂ (f t))] at h; exact h

private lemma hasDerivAt_norm_pow_four_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 4) (4 * ‖f t‖ ^ 2 * (starRingEnd ℂ (f t) * f').re) t := by
  have hsq : HasDerivAt (fun s ↦ (‖f s‖ ^ 2) ^ 2)
      (2 * (‖f t‖ ^ 2) ^ 1 * (2 * (starRingEnd ℂ (f t) * f').re)) t :=
    (hasDerivAt_norm_sq_complex hf).fun_pow 2
  have hfun : (fun s ↦ (‖f s‖ ^ 2) ^ 2) = fun s ↦ ‖f s‖ ^ 4 := by ext s; ring
  rw [hfun] at hsq; convert hsq using 1; ring

private lemma hasDerivAt_re_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (starRingEnd ℂ (f s) * g s).re)
      ((starRingEnd ℂ f' * g t).re + (starRingEnd ℂ (f t) * g').re) t := by
  have hconj : HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hconj.fun_mul hg)
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.add_re] using! h

private lemma hasDerivAt_im_conj_mul {f g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (starRingEnd ℂ (f s) * g s).im)
      ((starRingEnd ℂ f' * g t).im + (starRingEnd ℂ (f t) * g').im) t := by
  have hconj : HasDerivAt (fun s ↦ starRingEnd ℂ (f s)) (starRingEnd ℂ f') t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hconj.fun_mul hg)
  simpa only [Function.comp_def, Complex.imCLM_apply, Complex.add_im] using! h

private lemma hasDerivAt_cexp_I_ofReal {θ : ℝ → ℝ} {θ' t : ℝ} (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (θ s : ℂ)) (θ' : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hθ
  have h2 := (h1.const_mul Complex.I).cexp
  convert h2 using 1; ring

private lemma hasDerivAt_comp_time_shift {f : ℝ → ℝ → ℂ} {t x v : ℝ} {dt dx : ℂ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, x + v * t))
    (hdt : HasDerivAt (fun s ↦ f s (x + v * t)) dt t)
    (hdx : HasDerivAt (f t) dx (x + v * t)) :
    HasDerivAt (fun s ↦ f s (x + v * s)) (dt + (v : ℂ) * dx) t := by
  set L := fderiv ℝ (Function.uncurry f) (t, x + v * t)
  have hF : HasFDerivAt (Function.uncurry f) L (t, x + v * t) := hdiff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ f s (x + v * t)) (L (1, 0)) t := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x + v * t)))
  have h2 : HasDerivAt (f t) (L (0, 1)) (x + v * t) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      hF.comp_hasDerivAt (x + v * t)
        ((hasDerivAt_const (x + v * t) t).prodMk (hasDerivAt_id (x + v * t)))
  have h3 : HasDerivAt (fun s : ℝ ↦ (s, x + v * s)) ((1 : ℝ), v) t :=
    (hasDerivAt_id t).prodMk
      (by simpa using (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).const_mul v))
  have hcomp : HasDerivAt (fun s ↦ f s (x + v * s)) (L (1, v)) t := by
    simpa only [Function.comp_def, Function.uncurry] using hF.comp_hasDerivAt t h3
  have hvec : ((1 : ℝ), v) = ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hval : L (1, v) = dt + (v : ℂ) * dx := by
    rw [hvec, map_add, map_smul, h1.unique hdt, h2.unique hdx, Complex.real_smul]
  rwa [hval] at hcomp

private lemma hasDerivAt_comp_time_shift_of_diff {f : ℝ → ℝ → ℂ} {t x v : ℝ}
    (hdiff : DifferentiableAt ℝ (Function.uncurry f) (t, x + v * t)) :
    HasDerivAt (fun s ↦ f s (x + v * s))
      (deriv (fun s ↦ f s (x + v * t)) t + (v : ℂ) * deriv (f t) (x + v * t)) t := by
  have hdt : HasDerivAt (fun s ↦ f s (x + v * t))
      (fderiv ℝ (Function.uncurry f) (t, x + v * t) (1, 0)) t := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      hdiff.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x + v * t)))
  have hdx : HasDerivAt (f t)
      (fderiv ℝ (Function.uncurry f) (t, x + v * t) (0, 1)) (x + v * t) := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      hdiff.hasFDerivAt.comp_hasDerivAt (x + v * t)
        ((hasDerivAt_const (x + v * t) t).prodMk (hasDerivAt_id (x + v * t)))
  exact hasDerivAt_comp_time_shift hdiff hdt.differentiableAt.hasDerivAt
    hdx.differentiableAt.hasDerivAt

private lemma hasDerivAt_update_coord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) (s : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i (1 : ℝ)) s := by
  have hfun : Function.update x i = fun r ↦ Function.update x i 0 + r • Pi.single i (1 : ℝ) := by
    ext r j; by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Pi.single_eq_of_ne]
  rw [hfun]
  simpa using (hasDerivAt_const s (Function.update x i 0)).fun_add
    ((hasDerivAt_id s).smul_const (Pi.single i (1 : ℝ)))

private lemma integrableOn_torusBox_of_continuous {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
  (hf.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)

private lemma intervalIntegral_twoPi_eq_torusBox_one (g : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
      ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), g (x 0) := by
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    ← MeasureTheory.integral_indicator measurableSet_Ioc,
    ← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
    ← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  congr 1; ext x
  have hmem : x ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)) ↔
      x 0 ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := by simp [Fin.forall_fin_one]
  by_cases hx : x 0 ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) <;>
    simp [hx, hmem, MeasurableEquiv.funUnique]

private lemma integral_torusBox_deriv_eq_zero {d : ℕ} (i : Fin d)
    {F F' : (Fin d → ℝ) → ℝ} (hF' : Continuous F')
    (hper : ∀ x : Fin d → ℝ, F (Function.update x i (2 * Real.pi)) = F (Function.update x i 0))
    (hderiv : ∀ x : Fin d → ℝ, HasDerivAt (fun s ↦ F (Function.update x i s)) (F' x) (x i)) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), F' x = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    set Qn : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))
    set Q : Set (Fin (n + 1) → ℝ) :=
      Set.pi Set.univ (fun _ : Fin (n + 1) ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))
    rw [← MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc),
      ← (MeasureTheory.volume_preserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ℝ) i).symm.integral_comp']
    have hmem : ∀ p : ℝ × (Fin n → ℝ),
        i.insertNth (α := fun _ ↦ ℝ) p.1 p.2 ∈ Q ↔ p ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Qn :=
      fun ⟨s, y⟩ ↦ ⟨fun h ↦ ⟨by simpa [Q] using h i (Set.mem_univ i), fun j _ ↦ by
          simpa [Q, Fin.insertNth_apply_succAbove] using h (i.succAbove j) (Set.mem_univ _)⟩,
        fun ⟨hs, hy⟩ k _ ↦ i.succAboveCases
          (α := fun k ↦ i.insertNth (α := fun _ ↦ ℝ) s y k ∈ Set.Ioc (0 : ℝ) (2 * Real.pi))
          (by simpa using hs)
          (fun j ↦ by simpa [Fin.insertNth_apply_succAbove] using hy j trivial) k⟩
    have hind : (fun p : ℝ × (Fin n → ℝ) ↦ Q.indicator F' (i.insertNth p.1 p.2)) =
        (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Qn).indicator (fun p ↦ F' (i.insertNth p.1 p.2)) := by
      ext p; by_cases hp : i.insertNth p.1 p.2 ∈ Q <;> simp [hp, ← hmem p]
    have hcont_ins : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F' (i.insertNth p.1 p.2)) :=
      hF'.comp (continuous_pi fun k ↦ i.succAboveCases
        (α := fun k ↦ Continuous (fun p : ℝ × (Fin n → ℝ) ↦ i.insertNth (α := fun _ ↦ ℝ) p.1 p.2 k))
        (by simpa using (continuous_fst : Continuous (Prod.fst : ℝ × (Fin n → ℝ) → ℝ)))
        (fun j ↦ by
          simpa [Fin.insertNth_apply_succAbove, Function.comp_def] using
            (continuous_apply j).comp continuous_snd) k)
    have hint : Integrable
        ((Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Qn).indicator (fun p ↦ F' (i.insertNth p.1 p.2)))
        (volume.prod volume) := by
      rw [integrable_indicator_iff
        (measurableSet_Ioc.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc))]
      exact (hcont_ins.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc))).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self (Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self))
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    rw [hind, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint]
    refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Pi.zero_apply]
    have hupd : ∀ (s r : ℝ),
        Function.update (i.insertNth (α := fun _ ↦ ℝ) s y) i r =
          i.insertNth (α := fun _ ↦ ℝ) r y := fun s r ↦
      funext fun k ↦ i.succAboveCases
        (α := fun k ↦ Function.update (i.insertNth (α := fun _ ↦ ℝ) s y) i r k =
          i.insertNth (α := fun _ ↦ ℝ) r y k)
        (by simp) (fun j ↦ by simp [Fin.succAbove_ne, Fin.insertNth_apply_succAbove]) k
    by_cases hy : y ∈ Qn
    · have hslice : (fun s : ℝ ↦ (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Qn).indicator
          (fun p ↦ F' (i.insertNth p.1 p.2)) (s, y)) =
          (Set.Ioc (0 : ℝ) (2 * Real.pi)).indicator (fun s ↦ F' (i.insertNth s y)) := by
        ext s; by_cases hs : s ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) <;> simp [hs, hy]
      rw [hslice, MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      have hcs : Continuous (fun s : ℝ ↦ F' (i.insertNth s y)) :=
        hcont_ins.comp (continuous_id.prodMk continuous_const)
      have hFTC : ∫ s in (0 : ℝ)..(2 * Real.pi), F' (i.insertNth s y) =
          F (i.insertNth (2 * Real.pi) y) - F (i.insertNth 0 y) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ by simpa [hupd s] using hderiv (i.insertNth s y)) (hcs.intervalIntegrable _ _)
      have h0 := hper (i.insertNth 0 y); rw [hupd 0 (2 * Real.pi), hupd 0 0] at h0; linarith
    · have hzero : (fun s : ℝ ↦ (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Qn).indicator
          (fun p ↦ F' (i.insertNth p.1 p.2)) (s, y)) = 0 := by ext s; simp [hy]
      rw [hzero]; simp

private lemma integral_torusBox_const_of_hasDerivAt_zero {d : ℕ} {T : ℝ}
    {F F' : ℝ → (Fin d → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F))
    (hF' : ContinuousOn (Function.uncurry F') (Set.Icc 0 T ×ˢ Set.univ))
    (hderiv : ∀ t ∈ Set.Ioo 0 T, ∀ x : Fin d → ℝ, HasDerivAt (fun s ↦ F s x) (F' t x) t)
    (hint0 : ∀ t ∈ Set.Ioo 0 T,
      ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), F' t x = 0) :
    ∀ t ∈ Set.Icc 0 T,
      ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), F t x =
        ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), F 0 x := by
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))
  let Kx : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi))
  have hKx : IsCompact Kx := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hQsub : Q ⊆ Kx := Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self
  have : IsFiniteMeasure (volume.restrict Q) :=
    ⟨by simpa using lt_of_le_of_lt (measure_mono hQsub) hKx.measure_lt_top⟩
  have hcont : ContinuousOn (fun t ↦ ∫ x in Q, F t x) (Set.Icc 0 T) := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod hKx).exists_bound_of_continuousOn hF.continuousOn
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M)
      (fun t _ ↦ (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun t ht ↦ ?_) (integrable_const M)
      (Filter.Eventually.of_forall fun x ↦
        (hF.comp (continuous_id.prodMk continuous_const)).continuousOn)
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)] with x hx
    exact hM (t, x) ⟨ht, hQsub hx⟩
  refine is_const_of_continuousOn_Icc_of_hasDerivAt_zero hcont fun t ht ↦ ?_
  set δ := min (t / 2) ((T - t) / 2)
  have hδ : 0 < δ := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  have hIcc_sub : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo 0 T := fun s hs ↦
    ⟨by linarith [hs.1, min_le_left (t / 2) ((T - t) / 2), ht.1],
     by linarith [hs.2, min_le_right (t / 2) ((T - t) / 2), ht.2]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hKx).exists_bound_of_continuousOn
    (hF'.mono (Set.prod_mono (hIcc_sub.trans Set.Ioo_subset_Icc_self) (Set.subset_univ _)))
  have hF't : Continuous (F' t) := continuousOn_univ.mp
    (hF'.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
      fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self ht, trivial⟩)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := t)
    (s := Set.Ioo (t - δ) (t + δ)) (bound := fun _ ↦ M) (μ := volume.restrict Q)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.of_forall fun s ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrableOn_torusBox_of_continuous (hF.comp (continuous_const.prodMk continuous_id)))
    hF't.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)]
        with x hx s hs
      exact hM (s, x) ⟨Set.Ioo_subset_Icc_self hs, hQsub hx⟩)
    (integrable_const M)
    (Filter.Eventually.of_forall fun x s hs ↦
      hderiv s (hIcc_sub (Set.Ioo_subset_Icc_self hs)) x)
  have h0 : ∫ x in Q, F' t x = 0 := hint0 t ht
  rw [h0] at hres; exact hres.2

/-! ### Part 1: Multi-dimensional $2\pi$-periodic semiclassical cubic NLS on $\mathbb{T}^d$ -/

/-- A function `f : (Fin d → ℝ) → ℂ` is $2\pi$-periodic in every coordinate. -/
def IsMultiPeriodicTwoPi (d : ℕ) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (i : Fin d), f (Function.update x i (x i + 2 * Real.pi)) = f x

theorem isMultiPeriodicTwoPi_iff {d : ℕ} {f : (Fin d → ℝ) → ℂ} :
    IsMultiPeriodicTwoPi d f ↔
      ∀ (x : Fin d → ℝ) (i : Fin d), f (Function.update x i (x i + 2 * Real.pi)) = f x :=
  Iff.rfl

theorem IsMultiPeriodicTwoPi.periodic_update {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : IsMultiPeriodicTwoPi d f) (x : Fin d → ℝ) (i : Fin d) :
    Function.Periodic (fun s : ℝ ↦ f (Function.update x i s)) (2 * Real.pi) := fun s ↦ by
  simpa [Function.update_idem] using hf (Function.update x i s) i

theorem IsMultiPeriodicTwoPi.add_int_mul {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : IsMultiPeriodicTwoPi d f) (x : Fin d → ℝ) (i : Fin d) (k : ℤ) :
    f (Function.update x i (x i + k * (2 * Real.pi))) = f x := by
  simpa [Function.update_eq_self] using (hf.periodic_update x i).int_mul k (x i)

theorem isMultiPeriodicTwoPi_const (d : ℕ) (c : ℂ) : IsMultiPeriodicTwoPi d (fun _ ↦ c) :=
  fun _ _ ↦ rfl

theorem not_isMultiPeriodicTwoPi_coord {d : ℕ} [NeZero d] :
    ¬ IsMultiPeriodicTwoPi d (fun x ↦ (x 0 : ℂ)) := fun h ↦ by
  have h0 := h 0 0; simp only [Pi.zero_apply, zero_add, Function.update_self] at h0
  linarith [Complex.ofReal_injective h0, Real.pi_pos]

/-- The $i$-th coordinate partial derivative $\partial_{x_i} f(x)$ of `f : (Fin d → ℝ) → ℂ`. -/
noncomputable def coordPartial {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i)

theorem coordPartial_def {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    coordPartial i f x = deriv (fun s : ℝ ↦ f (Function.update x i s)) (x i) := rfl

theorem coordPartial_eq_fderiv {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) : coordPartial i f x = fderiv ℝ f x (Pi.single i 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i (x i))).deriv

theorem IsMultiPeriodicTwoPi.coordPartial {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : IsMultiPeriodicTwoPi d f) (j : Fin d) : IsMultiPeriodicTwoPi d (coordPartial j f) := by
  intro x i
  by_cases hij : i = j
  · subst hij
    have hfun : (fun s ↦ f (Function.update (Function.update x i (x i + 2 * Real.pi)) i s)) =
        fun s ↦ f (Function.update x i s) := by ext s; simp [Function.update_idem]
    change deriv (fun s ↦ f (Function.update (Function.update x i (x i + 2 * Real.pi)) i s))
        (Function.update x i (x i + 2 * Real.pi) i) =
      deriv (fun s ↦ f (Function.update x i s)) (x i)
    rw [Function.update_self, hfun]; exact periodic_deriv_aux (hf.periodic_update x i) (x i)
  · have hfun : (fun s ↦ f (Function.update (Function.update x i (x i + 2 * Real.pi)) j s)) =
        fun s ↦ f (Function.update x j s) := by
      ext s; rw [Function.update_comm hij]
      have hval : (Function.update x j s) i = x i := Function.update_of_ne hij s x
      rw [← hval]; exact hf (Function.update x j s) i
    change deriv (fun s ↦ f (Function.update (Function.update x i (x i + 2 * Real.pi)) j s))
        (Function.update x i (x i + 2 * Real.pi) j) =
      deriv (fun s ↦ f (Function.update x j s)) (x j)
    rw [Function.update_of_ne (Ne.symm hij), hfun]

/-- The toroidal Laplacian $\Delta f(x) = \sum_{i=1}^d \partial_{x_i}^2 f(x)$ on $\mathbb{R}^d$. -/
noncomputable def torusLaplacian {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i : Fin d, coordPartial i (coordPartial i f) x

theorem torusLaplacian_def {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    torusLaplacian f x = ∑ i : Fin d, coordPartial i (coordPartial i f) x := rfl

theorem IsMultiPeriodicTwoPi.torusLaplacian {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : IsMultiPeriodicTwoPi d f) : IsMultiPeriodicTwoPi d (torusLaplacian f) := fun x j ↦
  Finset.sum_congr rfl fun i _ ↦ (hf.coordPartial i).coordPartial i x j

/-- A classical $C^2$ $2\pi$-periodic solution of the $d$-dimensional semiclassical cubic NLS
$i \varepsilon \partial_t u + \frac{\varepsilon^2}{2} \Delta u = \lambda \varepsilon |u|^2 u$
on $[0, T] \times \mathbb{T}^d$. -/
def IsPeriodicSemiclassicalNLS (d : ℕ) (ε lam T : ℝ) (u : ℝ → (Fin d → ℝ) → ℂ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧
  (∀ t ∈ Set.Icc 0 T, IsMultiPeriodicTwoPi d (u t)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ,
    Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t +
      ((ε ^ 2 / 2 : ℝ) : ℂ) * torusLaplacian (u t) x =
    ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x)

theorem isPeriodicSemiclassicalNLS_iff {d : ℕ} {ε lam T : ℝ} {u : ℝ → (Fin d → ℝ) → ℂ} :
    IsPeriodicSemiclassicalNLS d ε lam T u ↔
      ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t ∈ Set.Icc 0 T, IsMultiPeriodicTwoPi d (u t)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : Fin d → ℝ,
        Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t +
          ((ε ^ 2 / 2 : ℝ) : ℂ) * torusLaplacian (u t) x =
        ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x) := Iff.rfl

/-- The $L^2$ mass $\int_{(0, 2\pi]^d} |u(t, x)|^2\,dx$ of a $d$-dimensional wavefunction. -/
noncomputable def semiclassicalMass (d : ℕ) (u : ℝ → (Fin d → ℝ) → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), ‖u t x‖ ^ 2

theorem semiclassicalMass_def (d : ℕ) (u : ℝ → (Fin d → ℝ) → ℂ) (t : ℝ) :
    semiclassicalMass d u t =
      ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), ‖u t x‖ ^ 2 := rfl

theorem semiclassicalMass_nonneg (d : ℕ) (u : ℝ → (Fin d → ℝ) → ℂ) (t : ℝ) :
    0 ≤ semiclassicalMass d u t := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- The semiclassical Hamiltonian energy
$\int_{(0, 2\pi]^d} \bigl(\frac{\varepsilon^2}{2} \sum_i |\partial_{x_i} u|^2
  + \frac{\lambda \varepsilon}{2} |u|^4\bigr)\,dx$. -/
noncomputable def semiclassicalEnergy (d : ℕ) (ε lam : ℝ)
    (u : ℝ → (Fin d → ℝ) → ℂ) (t : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
    ((ε ^ 2 / 2) * (∑ i : Fin d, ‖coordPartial i (u t) x‖ ^ 2) + (lam * ε / 2) * ‖u t x‖ ^ 4)

theorem semiclassicalEnergy_def (d : ℕ) (ε lam : ℝ) (u : ℝ → (Fin d → ℝ) → ℂ) (t : ℝ) :
    semiclassicalEnergy d ε lam u t =
      ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
        ((ε ^ 2 / 2) * (∑ i : Fin d, ‖coordPartial i (u t) x‖ ^ 2) + (lam * ε / 2) * ‖u t x‖ ^ 4) :=
  rfl

private lemma hasDerivAt_uncurry_time {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℂ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  simpa only [Function.comp_def, Function.uncurry, id_eq] using
    hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_uncurry_coord {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℂ} {t : ℝ} {x : Fin d → ℝ}
    (i : Fin d) (hf : DifferentiableAt ℝ (Function.uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f t (Function.update x i s))
      (fderiv ℝ (Function.uncurry f) (t, x) (0, Pi.single i 1)) (x i) := by
  have hf' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (t, x))
      (t, Function.update x i (x i)) := by simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x i)
    ((hasDerivAt_const (x i) t).prodMk (hasDerivAt_update_coord x i (x i)))

private lemma contDiff_one_deriv_time {d : ℕ} {u : ℝ → (Fin d → ℝ) → ℂ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ u s p.2) p.1) := by
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ u s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) :=
    funext fun ⟨t, x⟩ ↦ (hasDerivAt_uncurry_time (hu.differentiable (by norm_num) (t, x))).deriv
  rw [heq]; exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_one_coordPartial {d : ℕ} {u : ℝ → (Fin d → ℝ) → ℂ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (i : Fin d) :
    ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) ↦ coordPartial i (u p.1) p.2) := by
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ coordPartial i (u p.1) p.2) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (0, Pi.single i 1) :=
    funext fun ⟨t, x⟩ ↦ (hasDerivAt_uncurry_coord i (hu.differentiable (by norm_num) (t, x))).deriv
  rw [heq]; exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma continuous_coordPartial_twice {d : ℕ} {u : ℝ → (Fin d → ℝ) → ℂ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (i : Fin d) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ coordPartial i (coordPartial i (u p.1)) p.2) := by
  have hC1 := contDiff_one_coordPartial hu i
  have heq : (fun p : ℝ × (Fin d → ℝ) ↦ coordPartial i (coordPartial i (u p.1)) p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦ coordPartial i (u q.1) q.2) p
        (0, Pi.single i 1) :=
    funext fun ⟨t, x⟩ ↦ (hasDerivAt_uncurry_coord (f := fun s y ↦ coordPartial i (u s) y) i
      (hC1.differentiable one_ne_zero (t, x))).deriv
  rw [heq]; exact ((hC1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous

private lemma deriv_time_coordPartial_eq_coordPartial_deriv_time {d : ℕ}
    {u : ℝ → (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : Fin d → ℝ) (i : Fin d) :
    deriv (fun s ↦ coordPartial i (u s) x) t =
      coordPartial i (fun y ↦ deriv (fun s ↦ u s y) t) x := by
  set F := Function.uncurry u
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (t, x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (t, x)
  have hL : deriv (fun s ↦ coordPartial i (u s) x) t =
      fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, Pi.single i 1) := by
    have heq : (fun s ↦ coordPartial i (u s) x) = fun s ↦ fderiv ℝ F (s, x) (0, Pi.single i 1) :=
      funext fun s ↦ (hasDerivAt_uncurry_coord i (hu.differentiable (by norm_num) (s, x))).deriv
    rw [heq]
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (s, x)) (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) t :=
      hF'.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) (0, Pi.single i 1))
        (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, Pi.single i 1)) t := by
      simpa using h1.clm_apply (hasDerivAt_const t ((0 : ℝ), Pi.single i (1 : ℝ)))
    exact h2.deriv
  have hR : coordPartial i (fun y ↦ deriv (fun s ↦ u s y) t) x =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single i 1) (1, 0) := by
    have heq : (fun s ↦ deriv (fun r ↦ u r (Function.update x i s)) t) =
        fun s ↦ fderiv ℝ F (t, Function.update x i s) (1, 0) :=
      funext fun s ↦ (hasDerivAt_uncurry_time (hu.differentiable (by norm_num)
        (t, Function.update x i s))).deriv
    change deriv (fun s ↦ deriv (fun r ↦ u r (Function.update x i s)) t) (x i) = _
    rw [heq]
    have hF'' : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x))
        (t, Function.update x i (x i)) := by simpa [Function.update_eq_self] using hF'.hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ fderiv ℝ F (t, Function.update x i s))
        (fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single i 1)) (x i) :=
      hF''.comp_hasDerivAt (x i)
        ((hasDerivAt_const (x i) t).prodMk (hasDerivAt_update_coord x i (x i)))
    have h2 : HasDerivAt (fun s ↦ fderiv ℝ F (t, Function.update x i s) (1, 0))
        (fderiv ℝ (fderiv ℝ F) (t, x) (0, Pi.single i 1) (1, 0)) (x i) := by
      simpa using h1.clm_apply (hasDerivAt_const (x i) ((1 : ℝ), (0 : Fin d → ℝ)))
    exact h2.deriv
  rw [hL, hR]; exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- Continuous $L^2$ mass conservation for classical periodic solutions of the $d$-dimensional
semiclassical cubic NLS with $\varepsilon \ne 0$. -/
theorem IsPeriodicSemiclassicalNLS.semiclassicalMass_eq {d : ℕ} {ε lam T : ℝ}
    {u : ℝ → (Fin d → ℝ) → ℂ} (hu : IsPeriodicSemiclassicalNLS d ε lam T u) (hε : ε ≠ 0) :
    ∀ t ∈ Set.Icc 0 T, semiclassicalMass d u t = semiclassicalMass d u 0 := by
  obtain ⟨hC2, hper, hpde⟩ := hu
  have hdt_C1 := contDiff_one_deriv_time hC2
  refine integral_torusBox_const_of_hasDerivAt_zero
    (F := fun t x ↦ ‖u t x‖ ^ 2)
    (F' := fun t x ↦ 2 * (starRingEnd ℂ (u t x) * deriv (fun s ↦ u s x) t).re)
    (by have := hC2.continuous; fun_prop)
    (by have := hC2.continuous; have := hdt_C1.continuous
        exact Continuous.continuousOn (by fun_prop))
    (fun t _ x ↦ by
      have hd := hasDerivAt_uncurry_time (hC2.differentiable (by norm_num) (t, x))
      rw [← hd.deriv] at hd; exact hasDerivAt_norm_sq_complex hd)
    (fun t ht ↦ ?_)
  have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hpt : ∀ x : Fin d → ℝ,
      2 * (starRingEnd ℂ (u t x) * deriv (fun s ↦ u s x) t).re =
        -ε * ∑ i : Fin d, (starRingEnd ℂ (u t x) * coordPartial i (coordPartial i (u t)) x).im := by
    intro x
    have hdt : deriv (fun s ↦ u s x) t =
        Complex.I * ((ε / 2 : ℝ) : ℂ) * torusLaplacian (u t) x -
          Complex.I * (lam : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x := by
      apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε))
      calc Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t
          = ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x -
              ((ε ^ 2 / 2 : ℝ) : ℂ) * torusLaplacian (u t) x := eq_sub_of_add_eq (hpde t htIcc x)
        _ = _ := by push_cast; ring_nf; simp [Complex.I_sq]; ring
    rw [hdt, mul_sub, Complex.sub_re, re_conj_mul_I_real_mul_norm_sq, sub_zero]
    have hlap : starRingEnd ℂ (u t x) *
        (Complex.I * ((ε / 2 : ℝ) : ℂ) * torusLaplacian (u t) x) =
        Complex.I * (((ε / 2 : ℝ) : ℂ) * (starRingEnd ℂ (u t x) * torusLaplacian (u t) x)) := by
      ring
    rw [hlap, Complex.I_mul_re, Complex.im_ofReal_mul, torusLaplacian_def,
      Finset.mul_sum, Complex.im_sum]; ring
  have hcont_t : Continuous (u t) :=
    hC2.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hcont_dii : ∀ i : Fin d, Continuous (coordPartial i (coordPartial i (u t))) := fun i ↦
    (continuous_coordPartial_twice hC2 i).comp ((continuous_const (y := t)).prodMk continuous_id)
  simp_rw [hpt, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    integrableOn_torusBox_of_continuous (by have := hcont_dii i; fun_prop)]
  have hzero : ∀ i : Fin d,
      ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
        (starRingEnd ℂ (u t x) * coordPartial i (coordPartial i (u t)) x).im = 0 := fun i ↦
    integral_torusBox_deriv_eq_zero i
      (F := fun x ↦ (starRingEnd ℂ (u t x) * coordPartial i (u t) x).im)
      (by have := hcont_dii i; fun_prop)
      (fun x ↦ by
        have h1 := hper t htIcc (Function.update x i 0) i
        have h2 := (hper t htIcc).coordPartial i (Function.update x i 0) i
        simp only [Function.update_self, zero_add, Function.update_idem] at h1 h2; rw [h1, h2])
      (fun x ↦ by
        have hdu := hasDerivAt_uncurry_coord i (hC2.differentiable (by norm_num) (t, x))
        have hddu := hasDerivAt_uncurry_coord (f := fun s y ↦ coordPartial i (u s) y) i
          ((contDiff_one_coordPartial hC2 i).differentiable one_ne_zero (t, x))
        rw [← hdu.deriv] at hdu; rw [← hddu.deriv] at hddu
        have hnim : (starRingEnd ℂ (coordPartial i (u t) x) * coordPartial i (u t) x).im = 0 := by
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
        have hprod := hasDerivAt_im_conj_mul hdu hddu
        rw [Function.update_eq_self] at hprod
        convert hprod using 1; simp only [coordPartial_def] at hnim ⊢; linarith)
  simp only [hzero, Finset.sum_const_zero, mul_zero]

/-- Continuous Hamiltonian energy conservation for classical periodic solutions of the
$d$-dimensional semiclassical cubic NLS. -/
theorem IsPeriodicSemiclassicalNLS.semiclassicalEnergy_eq {d : ℕ} {ε lam T : ℝ}
    {u : ℝ → (Fin d → ℝ) → ℂ} (hu : IsPeriodicSemiclassicalNLS d ε lam T u) :
    ∀ t ∈ Set.Icc 0 T, semiclassicalEnergy d ε lam u t = semiclassicalEnergy d ε lam u 0 := by
  obtain ⟨hC2, hper, hpde⟩ := hu
  have hdt_C1 := contDiff_one_deriv_time hC2
  have hdt_d : ∀ i : Fin d, Continuous (fun p : ℝ × (Fin d → ℝ) ↦
      deriv (fun s ↦ coordPartial i (u s) p.2) p.1) := fun i ↦ by
    have hC1 := contDiff_one_coordPartial hC2 i
    have heq : (fun p : ℝ × (Fin d → ℝ) ↦ deriv (fun s ↦ coordPartial i (u s) p.2) p.1) =
        fun p ↦ fderiv ℝ (fun q : ℝ × (Fin d → ℝ) ↦ coordPartial i (u q.1) q.2) p (1, 0) :=
      funext fun ⟨t, x⟩ ↦ (hasDerivAt_uncurry_time (f := fun s y ↦ coordPartial i (u s) y)
        (hC1.differentiable one_ne_zero (t, x))).deriv
    rw [heq]; exact ((hC1.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
  refine integral_torusBox_const_of_hasDerivAt_zero
    (F := fun t x ↦ (ε ^ 2 / 2) * (∑ i : Fin d, ‖coordPartial i (u t) x‖ ^ 2) +
      (lam * ε / 2) * ‖u t x‖ ^ 4)
    (F' := fun t x ↦ ε ^ 2 * (∑ i : Fin d,
        (starRingEnd ℂ (coordPartial i (u t) x) * deriv (fun s ↦ coordPartial i (u s) x) t).re) +
      2 * lam * ε * ‖u t x‖ ^ 2 * (starRingEnd ℂ (u t x) * deriv (fun s ↦ u s x) t).re)
    (by have := hC2.continuous; have := fun i ↦ (contDiff_one_coordPartial hC2 i).continuous
        fun_prop)
    (by have := hC2.continuous; have := hdt_C1.continuous
        have := fun i ↦ (contDiff_one_coordPartial hC2 i).continuous
        exact Continuous.continuousOn (by fun_prop))
    (fun t _ x ↦ by
      have hgrad : HasDerivAt
          (fun s ↦ (ε ^ 2 / 2) * ∑ i : Fin d, ‖coordPartial i (u s) x‖ ^ 2)
          ((ε ^ 2 / 2) * ∑ i : Fin d,
            2 * (starRingEnd ℂ (coordPartial i (u t) x) *
              deriv (fun r ↦ coordPartial i (u r) x) t).re) t := by
        refine (HasDerivAt.fun_sum fun i _ ↦ ?_).const_mul (ε ^ 2 / 2)
        have hd := hasDerivAt_uncurry_time (f := fun s y ↦ coordPartial i (u s) y)
          ((contDiff_one_coordPartial hC2 i).differentiable one_ne_zero (t, x))
        rw [← hd.deriv] at hd; exact hasDerivAt_norm_sq_complex hd
      have hdu := hasDerivAt_uncurry_time (hC2.differentiable (by norm_num) (t, x))
      rw [← hdu.deriv] at hdu
      have hpot := (hasDerivAt_norm_pow_four_complex hdu).const_mul (lam * ε / 2)
      convert hgrad.fun_add hpot using 1; rw [← Finset.mul_sum]; ring)
    (fun t ht ↦ ?_)
  let Q : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioc (0 : ℝ) (2 * Real.pi))
  change ∫ x in Q, _ = 0
  have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
  have hper_dt : IsMultiPeriodicTwoPi d (fun x ↦ deriv (fun s ↦ u s x) t) := fun x i ↦
    Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      hper s (Set.Ioo_subset_Icc_self hs) x i)
  have hcont_t : Continuous (u t) :=
    hC2.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hcont_dt : Continuous (fun x ↦ deriv (fun s ↦ u s x) t) :=
    hdt_C1.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hcont_di : ∀ i : Fin d, Continuous (coordPartial i (u t)) := fun i ↦
    (contDiff_one_coordPartial hC2 i).continuous.comp
      ((continuous_const (y := t)).prodMk continuous_id)
  have hcont_dii : ∀ i : Fin d, Continuous (coordPartial i (coordPartial i (u t))) := fun i ↦
    (continuous_coordPartial_twice hC2 i).comp ((continuous_const (y := t)).prodMk continuous_id)
  have hcont_dtdi : ∀ i : Fin d, Continuous (fun x ↦ deriv (fun s ↦ coordPartial i (u s) x) t) :=
    fun i ↦ (hdt_d i).comp ((continuous_const (y := t)).prodMk continuous_id)
  have hibp : ∀ i : Fin d,
      ∫ x in Q, (starRingEnd ℂ (coordPartial i (u t) x) *
          deriv (fun s ↦ coordPartial i (u s) x) t).re =
      -∫ x in Q, (starRingEnd ℂ (coordPartial i (coordPartial i (u t)) x) *
          deriv (fun s ↦ u s x) t).re := fun i ↦ by
    have h0 : ∫ x in Q,
        ((starRingEnd ℂ (coordPartial i (coordPartial i (u t)) x) * deriv (fun s ↦ u s x) t).re +
          (starRingEnd ℂ (coordPartial i (u t) x) *
            deriv (fun s ↦ coordPartial i (u s) x) t).re) = 0 :=
      integral_torusBox_deriv_eq_zero i
        (F := fun x ↦ (starRingEnd ℂ (coordPartial i (u t) x) * deriv (fun s ↦ u s x) t).re)
        (by have := hcont_di i; have := hcont_dii i; have := hcont_dtdi i; fun_prop)
        (fun x ↦ by
          have h1 := (hper t htIcc).coordPartial i (Function.update x i 0) i
          have h2 := hper_dt (Function.update x i 0) i
          simp only [Function.update_self, zero_add, Function.update_idem] at h1 h2; rw [h1, h2])
        (fun x ↦ by
          have hd1 := hasDerivAt_uncurry_coord (f := fun s y ↦ coordPartial i (u s) y) i
            ((contDiff_one_coordPartial hC2 i).differentiable one_ne_zero (t, x))
          have hd2 := hasDerivAt_uncurry_coord (f := fun r y ↦ deriv (fun s ↦ u s y) r) i
            (hdt_C1.differentiable one_ne_zero (t, x))
          rw [← hd1.deriv] at hd1; rw [← hd2.deriv] at hd2
          have hprod := hasDerivAt_re_conj_mul hd1 hd2
          rw [Function.update_eq_self] at hprod
          have hsymm := deriv_time_coordPartial_eq_coordPartial_deriv_time hC2 t x i
          convert hprod using 1; rw [hsymm]; rfl)
    rw [MeasureTheory.integral_add
      (integrableOn_torusBox_of_continuous (by have := hcont_dii i; fun_prop))
      (integrableOn_torusBox_of_continuous (by have := hcont_di i; have := hcont_dtdi i; fun_prop))]
      at h0
    linarith
  have hint_lap_i : ∀ i : Fin d, IntegrableOn (fun x ↦
      (starRingEnd ℂ (coordPartial i (coordPartial i (u t)) x) * deriv (fun s ↦ u s x) t).re) Q :=
    fun i ↦ integrableOn_torusBox_of_continuous (by have := hcont_dii i; fun_prop)
  have hint_pot : IntegrableOn (fun x ↦ 2 * lam * ε * ‖u t x‖ ^ 2 *
      (starRingEnd ℂ (u t x) * deriv (fun s ↦ u s x) t).re) Q :=
    integrableOn_torusBox_of_continuous (by fun_prop)
  rw [MeasureTheory.integral_add
      (integrableOn_torusBox_of_continuous (by fun_prop)) hint_pot,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrableOn_torusBox_of_continuous (by have := hcont_di i; have := hcont_dtdi i; fun_prop)]
  rw [Finset.sum_congr rfl fun i _ ↦ hibp i, Finset.sum_neg_distrib, mul_neg,
    ← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_lap_i i,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_neg,
    ← MeasureTheory.integral_add
      (integrableOn_torusBox_of_continuous (f := fun x ↦ -(ε ^ 2 * ∑ i : Fin d,
        (starRingEnd ℂ (coordPartial i (coordPartial i (u t)) x) * deriv (fun s ↦ u s x) t).re))
        (by fun_prop))
      hint_pot]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hre_symm : ∀ z w : ℂ, (starRingEnd ℂ z * w).re = (z * starRingEnd ℂ w).re := fun z w ↦ by
    rw [← Complex.conj_re (starRingEnd ℂ z * w), map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
  have hsum_re : ∑ i : Fin d,
      (starRingEnd ℂ (coordPartial i (coordPartial i (u t)) x) * deriv (fun s ↦ u s x) t).re =
      (torusLaplacian (u t) x * starRingEnd ℂ (deriv (fun s ↦ u s x) t)).re := by
    simp_rw [hre_symm, ← Complex.re_sum, ← Finset.sum_mul, torusLaplacian_def]
  rw [hsum_re, hre_symm (u t x)]
  have hcomb : -(ε ^ 2 * (torusLaplacian (u t) x * starRingEnd ℂ (deriv (fun s ↦ u s x) t)).re) +
      2 * lam * ε * ‖u t x‖ ^ 2 * (u t x * starRingEnd ℂ (deriv (fun s ↦ u s x) t)).re =
      ((2 * ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x -
        ((ε ^ 2 : ℝ) : ℂ) * torusLaplacian (u t) x) *
        starRingEnd ℂ (deriv (fun s ↦ u s x) t)).re := by
    simp only [sub_mul, Complex.sub_re]
    have hc : 2 * ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) =
        ((2 * lam * ε * ‖u t x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [mul_assoc (2 * ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ)), hc,
      Complex.re_ofReal_mul, mul_assoc ((ε ^ 2 : ℝ) : ℂ), Complex.re_ofReal_mul]; ring
  rw [hcomb]
  have hpde2 : 2 * ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x -
      ((ε ^ 2 : ℝ) : ℂ) * torusLaplacian (u t) x =
      2 * Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t := by
    have hmul := congrArg (2 * ·) (hpde t htIcc x)
    push_cast at hmul ⊢; linear_combination -hmul
  rw [hpde2]
  have h0 := re_conj_mul_I_real_mul (deriv (fun s ↦ u s x) t) (2 * ε)
  convert h0 using 2; push_cast; ring

/-- Explicit $d$-dimensional $2\pi$-periodic plane-wave solution of the semiclassical cubic NLS
with integer wavevector `k : Fin d → ℤ` and complex amplitude `A : ℂ`. -/
noncomputable def semiclassicalPlaneWave {d : ℕ} (ε lam : ℝ) (k : Fin d → ℤ) (A : ℂ)
    (t : ℝ) (x : Fin d → ℝ) : ℂ :=
  A * Complex.exp (Complex.I * (((∑ j : Fin d, (k j : ℝ) * x j) -
    ((ε / 2) * (∑ j : Fin d, (k j : ℝ) ^ 2) + lam * ‖A‖ ^ 2) * t : ℝ) : ℂ))

theorem semiclassicalPlaneWave_def {d : ℕ} (ε lam : ℝ) (k : Fin d → ℤ) (A : ℂ)
    (t : ℝ) (x : Fin d → ℝ) :
    semiclassicalPlaneWave ε lam k A t x =
      A * Complex.exp (Complex.I * (((∑ j : Fin d, (k j : ℝ) * x j) -
        ((ε / 2) * (∑ j : Fin d, (k j : ℝ) ^ 2) + lam * ‖A‖ ^ 2) * t : ℝ) : ℂ)) := rfl

@[simp]
theorem norm_semiclassicalPlaneWave {d : ℕ} (ε lam : ℝ) (k : Fin d → ℤ) (A : ℂ)
    (t : ℝ) (x : Fin d → ℝ) : ‖semiclassicalPlaneWave ε lam k A t x‖ = ‖A‖ := by
  rw [semiclassicalPlaneWave_def, norm_mul, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every plane wave `semiclassicalPlaneWave ε lam k A` is a classical $2\pi$-periodic solution of
the $d$-dimensional semiclassical cubic NLS. -/
theorem isPeriodicSemiclassicalNLS_semiclassicalPlaneWave (d : ℕ) (ε lam T : ℝ)
    (k : Fin d → ℤ) (A : ℂ) :
    IsPeriodicSemiclassicalNLS d ε lam T (semiclassicalPlaneWave ε lam k A) := by
  set ω : ℝ := (ε / 2) * (∑ j : Fin d, (k j : ℝ) ^ 2) + lam * ‖A‖ ^ 2
  have hC2 : ContDiff ℝ 2 (Function.uncurry (semiclassicalPlaneWave ε lam k A)) := by
    have hcoord : ∀ j : Fin d, ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) ↦ p.2 j) := fun j ↦ by
      fun_prop
    have hθ : ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) ↦
        (∑ j : Fin d, (k j : ℝ) * p.2 j) - ω * p.1) :=
      (ContDiff.sum fun j _ ↦ contDiff_const.mul (hcoord j)).sub (contDiff_const.mul contDiff_fst)
    exact contDiff_const.mul (Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hθ)))
  refine ⟨hC2, fun t _ x i ↦ ?_, fun t _ x ↦ ?_⟩
  · rw [semiclassicalPlaneWave_def, semiclassicalPlaneWave_def]; congr 1
    have hsum : (∑ j : Fin d, (k j : ℝ) * Function.update x i (x i + 2 * Real.pi) j) =
        (∑ j : Fin d, (k j : ℝ) * x j) + (k i : ℝ) * (2 * Real.pi) := by
      have hd : ∀ j : Fin d, (k j : ℝ) * Function.update x i (x i + 2 * Real.pi) j =
          (k j : ℝ) * x j + if j = i then (k i : ℝ) * (2 * Real.pi) else 0 := fun j ↦ by
        by_cases hji : j = i <;> simp [hji, mul_add]
      simp [hd, Finset.sum_add_distrib]
    rw [hsum]
    have hexp : Complex.I * ((((∑ j : Fin d, (k j : ℝ) * x j) + (k i : ℝ) * (2 * Real.pi) -
        ω * t : ℝ) : ℂ)) =
        Complex.I * (((∑ j : Fin d, (k j : ℝ) * x j) - ω * t : ℝ) : ℂ) +
          (k i : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hdt : HasDerivAt (fun s ↦ semiclassicalPlaneWave ε lam k A s x)
        ((-Complex.I * (ω : ℂ)) * semiclassicalPlaneWave ε lam k A t x) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (∑ j : Fin d, (k j : ℝ) * x j) - ω * s) (-ω) t := by
        simpa using (hasDerivAt_const t _).fun_sub ((hasDerivAt_id t).const_mul ω)
      change HasDerivAt (fun s : ℝ ↦ A * Complex.exp
        (Complex.I * (((∑ j : Fin d, (k j : ℝ) * x j) - ω * s : ℝ) : ℂ))) _ t
      convert (hasDerivAt_cexp_I_ofReal hlin).const_mul A using 1
      change (-Complex.I * (ω : ℂ)) * (A * Complex.exp
        (Complex.I * (((∑ j : Fin d, (k j : ℝ) * x j) - ω * t : ℝ) : ℂ))) = _
      push_cast; ring
    have hdx_has : ∀ i : Fin d, ∀ y : Fin d → ℝ,
        HasDerivAt (fun s ↦ semiclassicalPlaneWave ε lam k A t (Function.update y i s))
          ((Complex.I * ((k i : ℝ) : ℂ)) * semiclassicalPlaneWave ε lam k A t y) (y i) := by
      intro i y
      have hsum_upd : ∀ s : ℝ, (∑ j : Fin d, (k j : ℝ) * Function.update y i s j) =
          (∑ j : Fin d, if j = i then 0 else (k j : ℝ) * y j) + (k i : ℝ) * s := fun s ↦ by
        have ht : ∀ j : Fin d, (k j : ℝ) * Function.update y i s j =
            (if j = i then 0 else (k j : ℝ) * y j) + if j = i then (k i : ℝ) * s else 0 :=
          fun j ↦ by by_cases hji : j = i <;> simp [hji]
        simp [ht, Finset.sum_add_distrib]
      have hlin : HasDerivAt
          (fun s : ℝ ↦ (∑ j : Fin d, (k j : ℝ) * Function.update y i s j) - ω * t)
          (k i : ℝ) (y i) := by
        simp_rw [hsum_upd]
        simpa using ((hasDerivAt_const (y i)
          (∑ j : Fin d, if j = i then 0 else (k j : ℝ) * y j)).fun_add
          ((hasDerivAt_id (y i)).const_mul (k i : ℝ))).fun_sub (hasDerivAt_const (y i) (ω * t))
      change HasDerivAt (fun s : ℝ ↦ A * Complex.exp
        (Complex.I * (((∑ j : Fin d, (k j : ℝ) * Function.update y i s j) - ω * t : ℝ) : ℂ))) _
        (y i)
      convert (hasDerivAt_cexp_I_ofReal hlin).const_mul A using 1
      rw [semiclassicalPlaneWave_def, Function.update_eq_self]; ring
    have hdxx : ∀ i : Fin d,
        coordPartial i (coordPartial i (semiclassicalPlaneWave ε lam k A t)) x =
          (-(((k i : ℝ) ^ 2 : ℝ) : ℂ)) * semiclassicalPlaneWave ε lam k A t x := fun i ↦ by
      have hfun : coordPartial i (semiclassicalPlaneWave ε lam k A t) =
          fun y ↦ (Complex.I * ((k i : ℝ) : ℂ)) * semiclassicalPlaneWave ε lam k A t y :=
        funext fun y ↦ (hdx_has i y).deriv
      rw [coordPartial_def, hfun, ((hdx_has i x).const_mul (Complex.I * ((k i : ℝ) : ℂ))).deriv]
      push_cast; ring_nf; simp [Complex.I_sq]
    rw [hdt.deriv, torusLaplacian_def]
    simp_rw [hdxx, ← Finset.sum_mul, norm_semiclassicalPlaneWave]
    have hsum_cast : (∑ i : Fin d, -(((k i : ℝ) ^ 2 : ℝ) : ℂ)) =
        -(((∑ i : Fin d, (k i : ℝ) ^ 2 : ℝ) : ℂ)) := by simp [Finset.sum_neg_distrib]
    rw [hsum_cast]; simp only [ω]; push_cast; ring_nf; simp [Complex.I_sq]

/-- Non-tautology witness: the constant function $u \equiv 1$ fails the cubic NLS with
$\varepsilon = \lambda = T = 1$. -/
theorem not_isPeriodicSemiclassicalNLS_const_one (d : ℕ) :
    ¬ IsPeriodicSemiclassicalNLS d 1 1 1 (fun _ _ ↦ (1 : ℂ)) := fun h ↦ by
  have hp := h.2.2 0 ⟨le_rfl, zero_le_one⟩ 0
  have hlap : torusLaplacian (fun _ : Fin d → ℝ ↦ (1 : ℂ)) 0 = 0 := by
    simp [torusLaplacian_def, coordPartial_def, deriv_const]
  rw [deriv_const, hlap] at hp; norm_num at hp

/-! ### Part 2: 1D periodic semiclassical cubic NLS and conservation laws -/

/-- A classical $2\pi$-periodic solution of the 1D semiclassical / moving-frame cubic NLS
$i \partial_t u + \frac{\varepsilon}{2} \partial_{xx} u = \lambda |u|^2 u$ on
$[0, T] \times \mathbb{T}$. -/
def IsPeriodicSemiclassicalNLS1D (ε lam T : ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  Continuous (Function.uncurry u) ∧
  (∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (2 * Real.pi)) ∧
  (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t)) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
  ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry u) (t, x)) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    HasDerivAt (fun s ↦ u s x)
      (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x -
        Complex.I * (lam : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x) t)

theorem isPeriodicSemiclassicalNLS1D_iff {ε lam T : ℝ} {u : ℝ → ℝ → ℂ} :
    IsPeriodicSemiclassicalNLS1D ε lam T u ↔
      Continuous (Function.uncurry u) ∧
      (∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (2 * Real.pi)) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry u) (t, x)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        HasDerivAt (fun s ↦ u s x)
          (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x -
            Complex.I * (lam : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x) t) := Iff.rfl

/-- Every solution of `IsPeriodicSemiclassicalNLS1D` satisfies the $\varepsilon$-scaled
semiclassical PDE $i \varepsilon \partial_t u + \frac{\varepsilon^2}{2} \partial_{xx} u
= \lambda \varepsilon |u|^2 u$. -/
theorem IsPeriodicSemiclassicalNLS1D.pde_eq {ε lam T : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicSemiclassicalNLS1D ε lam T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t +
      ((ε ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x =
    ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x := by
  rw [(hu.2.2.2.2.2.2 t ht x).deriv]; push_cast; ring_nf; simp [Complex.I_sq]

/-- Converse: when $\varepsilon \ne 0$, any $2\pi$-periodic jointly differentiable $C^2_x$
function satisfying $i \varepsilon \partial_t u + \frac{\varepsilon^2}{2} \partial_{xx} u
= \lambda \varepsilon |u|^2 u$ satisfies `IsPeriodicSemiclassicalNLS1D`. -/
theorem isPeriodicSemiclassicalNLS1D_of_pde_eq {ε lam T : ℝ} {u : ℝ → ℝ → ℂ} (hε : ε ≠ 0)
    (hcont : Continuous (Function.uncurry u))
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (2 * Real.pi))
    (hC2 : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t))
    (hdx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hdxx : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hdiff : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, DifferentiableAt ℝ (Function.uncurry u) (t, x))
    (hpde : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t +
        ((ε ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x =
      ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x) :
    IsPeriodicSemiclassicalNLS1D ε lam T u := by
  refine ⟨hcont, hper, hC2, hdx, hdxx, hdiff, fun t ht x ↦ ?_⟩
  have hdt_has : HasDerivAt (fun s ↦ u s x) (fderiv ℝ (Function.uncurry u) (t, x) (1, 0)) t := by
    simpa only [Function.comp_def, Function.uncurry, id_eq] using
      (hdiff t ht x).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hdt_eq : deriv (fun s ↦ u s x) t =
      Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x -
        Complex.I * (lam : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε))
    calc Complex.I * (ε : ℂ) * deriv (fun s ↦ u s x) t
        = ((lam * ε : ℝ) : ℂ) * ((‖u t x‖ ^ 2 : ℝ) : ℂ) * u t x -
            ((ε ^ 2 / 2 : ℝ) : ℂ) * deriv (deriv (u t)) x := eq_sub_of_add_eq (hpde t ht x)
      _ = _ := by push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [← hdt_has.deriv, hdt_eq] at hdt_has; exact hdt_has

/-- A $d = 1$ multi-dimensional solution with $\varepsilon \ne 0$ restricts to a 1D solution
via `fun t x ↦ u t (fun _ ↦ x)`. -/
theorem IsPeriodicSemiclassicalNLS.to_1D {ε lam T : ℝ} {u : ℝ → (Fin 1 → ℝ) → ℂ}
    (hu : IsPeriodicSemiclassicalNLS 1 ε lam T u) (hε : ε ≠ 0) :
    IsPeriodicSemiclassicalNLS1D ε lam T (fun t x ↦ u t (fun _ ↦ x)) := by
  obtain ⟨hC2, hper, hpde⟩ := hu
  let emb : ℝ × ℝ → ℝ × (Fin 1 → ℝ) := fun p ↦ (p.1, fun _ ↦ p.2)
  have hemb : ContDiff ℝ 2 emb := contDiff_fst.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_snd)
  have hC2_1d : ContDiff ℝ 2 (Function.uncurry (fun t x ↦ u t (fun _ ↦ x))) := hC2.comp hemb
  have hdx_eq : ∀ t x, deriv (fun y ↦ u t (fun _ ↦ y)) x = coordPartial 0 (u t) (fun _ ↦ x) := by
    intro t x; rw [coordPartial_def]; congr 1; ext s; congr 1; ext i; fin_cases i; simp
  have hdxx_eq : ∀ t x, deriv (deriv (fun y ↦ u t (fun _ ↦ y))) x =
      torusLaplacian (u t) (fun _ ↦ x) := by
    intro t x; simp only [torusLaplacian_def, Fin.sum_univ_one]
    have hfun : deriv (fun y ↦ u t (fun _ ↦ y)) = fun y ↦ coordPartial 0 (u t) (fun _ ↦ y) :=
      funext fun y ↦ hdx_eq t y
    rw [hfun, coordPartial_def]; congr 1; ext s; congr 1; ext i; fin_cases i; simp
  refine isPeriodicSemiclassicalNLS1D_of_pde_eq hε hC2_1d.continuous
    (fun t ht x ↦ by convert hper t ht (fun _ ↦ x) 0 using 2; ext i; fin_cases i; simp)
    (fun t _ ↦ hC2_1d.comp (contDiff_const.prodMk contDiff_id))
    (by
      have heq : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u p.1 (fun _ ↦ y)) p.2) =
          fun p ↦ coordPartial 0 (u p.1) (fun _ ↦ p.2) := funext fun ⟨t, x⟩ ↦ hdx_eq t x
      rw [heq]
      exact ((contDiff_one_coordPartial hC2 0).continuous.comp hemb.continuous).continuousOn)
    (by
      have heq : (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ u p.1 (fun _ ↦ y))) p.2) =
          fun p ↦ coordPartial 0 (coordPartial 0 (u p.1)) (fun _ ↦ p.2) :=
        funext fun ⟨t, x⟩ ↦ by simpa [torusLaplacian_def] using hdxx_eq t x
      rw [heq]; exact ((continuous_coordPartial_twice hC2 0).comp hemb.continuous).continuousOn)
    (fun t _ x ↦ (hC2_1d.differentiable (by norm_num)).differentiableAt)
    (fun t ht x ↦ by rw [hdxx_eq]; exact hpde t ht (fun _ ↦ x))

/-- The 1D $L^2$ mass $\int_0^{2\pi} |u(t, x)|^2\,dx$. -/
noncomputable def semiclassicalMass1D (u : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u t x‖ ^ 2

theorem semiclassicalMass1D_def (u : ℝ → ℝ → ℂ) (t : ℝ) :
    semiclassicalMass1D u t = ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u t x‖ ^ 2 := rfl

theorem semiclassicalMass1D_nonneg (u : ℝ → ℝ → ℂ) (t : ℝ) :
    0 ≤ semiclassicalMass1D u t :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ sq_nonneg _

/-- The 1D semiclassical Hamiltonian energy
$\int_0^{2\pi} \bigl(\frac{\varepsilon^2}{2} |\partial_x u|^2
  + \frac{\lambda \varepsilon}{2} |u|^4\bigr)\,dx$. -/
noncomputable def semiclassicalEnergy1D (ε lam : ℝ) (u : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), ((ε ^ 2 / 2) * ‖deriv (u t) x‖ ^ 2 + (lam * ε / 2) * ‖u t x‖ ^ 4)

theorem semiclassicalEnergy1D_def (ε lam : ℝ) (u : ℝ → ℝ → ℂ) (t : ℝ) :
    semiclassicalEnergy1D ε lam u t =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((ε ^ 2 / 2) * ‖deriv (u t) x‖ ^ 2 + (lam * ε / 2) * ‖u t x‖ ^ 4) := rfl

/-- Continuous $L^2$ mass conservation for 1D periodic solutions of the semiclassical cubic NLS. -/
theorem IsPeriodicSemiclassicalNLS1D.semiclassicalMass1D_eq {ε lam T : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicSemiclassicalNLS1D ε lam T u) :
    ∀ t ∈ Set.Icc 0 T, semiclassicalMass1D u t = semiclassicalMass1D u 0 := by
  obtain ⟨hcont, hper, hC2, _, hdxx, _, hdt⟩ := hu
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hcoord : Continuous (fun p : ℝ × (Fin 1 → ℝ) ↦ (p.1, p.2 0)) :=
    continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
  have hM : ∀ t ∈ Set.Icc 0 T,
      ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)), ‖u t (x 0)‖ ^ 2 =
        ∫ x in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)),
          ‖u 0 (x 0)‖ ^ 2 :=
    integral_torusBox_const_of_hasDerivAt_zero
      (F := fun t (x : Fin 1 → ℝ) ↦ ‖u t (x 0)‖ ^ 2)
      (F' := fun t (x : Fin 1 → ℝ) ↦
        -ε * (starRingEnd ℂ (u t (x 0)) * deriv (deriv (u t)) (x 0)).im)
      ((hcont.comp hcoord).norm.pow 2)
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn
        ((Complex.continuous_conj.comp_continuousOn (hcont.comp hcoord).continuousOn).mul
          (hdxx.comp hcoord.continuousOn fun p hp ↦ ⟨hp.1, trivial⟩))))
      (fun s hs x ↦ by
        convert hasDerivAt_norm_sq_complex (hdt s (Set.Ioo_subset_Icc_self hs) (x 0)) using 1
        rw [mul_sub, Complex.sub_re, re_conj_mul_I_real_mul_norm_sq, sub_zero]
        have hlap : starRingEnd ℂ (u s (x 0)) *
            (Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (u s)) (x 0)) =
            Complex.I * (((ε / 2 : ℝ) : ℂ) *
              (starRingEnd ℂ (u s (x 0)) * deriv (deriv (u s)) (x 0))) := by ring
        rw [hlap, Complex.I_mul_re, Complex.im_ofReal_mul]; ring)
      (fun t ht ↦ by
        have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
        rw [← intervalIntegral_twoPi_eq_torusBox_one
          (fun y ↦ -ε * (starRingEnd ℂ (u t y) * deriv (deriv (u t)) y).im),
          intervalIntegral.integral_const_mul]
        have hdxx_t : Continuous (fun y ↦ deriv (deriv (u t)) y) := continuousOn_univ.mp
          (hdxx.comp ((continuous_const (y := t)).prodMk continuous_id).continuousOn
            fun _ _ ↦ ⟨htIcc, trivial⟩)
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := (0 : ℝ)) (b := 2 * Real.pi)
          (f := fun y ↦ (starRingEnd ℂ (u t y) * deriv (u t) y).im)
          (f' := fun y ↦ (starRingEnd ℂ (u t y) * deriv (deriv (u t)) y).im)
          (fun y _ ↦ by
            have h1 := ((hC2 t htIcc).differentiable (by norm_num) y).hasDerivAt
            have h2 := ((hC2 t htIcc).deriv'.differentiable one_ne_zero y).hasDerivAt
            have hnim : (starRingEnd ℂ (deriv (u t) y) * deriv (u t) y).im = 0 := by
              rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
            convert hasDerivAt_im_conj_mul h1 h2 using 1; linarith)
          ((Complex.continuous_im.comp ((Complex.continuous_conj.comp
            (hcont.comp ((continuous_const (y := t)).prodMk continuous_id))).mul
              hdxx_t)).intervalIntegrable 0 (2 * Real.pi))
        have hp0 : u t (2 * Real.pi) = u t 0 := by simpa using hper t htIcc 0
        have hdp0 : deriv (u t) (2 * Real.pi) = deriv (u t) 0 := by
          simpa using periodic_deriv_aux (hper t htIcc) 0
        rw [hFTC, hp0, hdp0, sub_self, mul_zero])
  intro t ht
  rw [semiclassicalMass1D_def, semiclassicalMass1D_def,
    intervalIntegral_twoPi_eq_torusBox_one, intervalIntegral_twoPi_eq_torusBox_one]
  exact hM t ht

/-- Continuous Hamiltonian energy conservation for 1D periodic $C^2$ solutions of the
semiclassical cubic NLS. -/
theorem IsPeriodicSemiclassicalNLS1D.semiclassicalEnergy1D_eq {ε lam T : ℝ} {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicSemiclassicalNLS1D ε lam T u) (hC2 : ContDiff ℝ 2 (Function.uncurry u)) :
    ∀ t ∈ Set.Icc 0 T, semiclassicalEnergy1D ε lam u t = semiclassicalEnergy1D ε lam u 0 := by
  let U : ℝ → (Fin 1 → ℝ) → ℂ := fun t x ↦ u t (x 0)
  have hcoord : ContDiff ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ p.2 0) := by fun_prop
  have hdxU : ∀ t (x : Fin 1 → ℝ), coordPartial 0 (U t) x = deriv (u t) (x 0) := fun t x ↦ by
    simp [coordPartial_def, U]
  have hdxxU : ∀ t (x : Fin 1 → ℝ), torusLaplacian (U t) x = deriv (deriv (u t)) (x 0) := by
    intro t x; simp only [torusLaplacian_def, Fin.sum_univ_one]
    have hfun : coordPartial 0 (U t) = fun y ↦ deriv (u t) (y 0) := funext fun y ↦ hdxU t y
    rw [hfun]; simp [coordPartial_def]
  have hU : IsPeriodicSemiclassicalNLS 1 ε lam T U :=
    ⟨hC2.comp (contDiff_fst.prodMk hcoord),
      fun t ht x i ↦ by fin_cases i; simpa [U] using hu.2.1 t ht (x 0),
      fun t ht x ↦ by rw [hdxxU]; exact hu.pde_eq ht (x 0)⟩
  have hEeq : ∀ t : ℝ, semiclassicalEnergy1D ε lam u t = semiclassicalEnergy 1 ε lam U t :=
    fun t ↦ by
      rw [semiclassicalEnergy1D_def, semiclassicalEnergy_def,
        intervalIntegral_twoPi_eq_torusBox_one]
      simp [hdxU, U]
  intro t ht; rw [hEeq t, hEeq 0]; exact hU.semiclassicalEnergy_eq t ht

/-- Non-constant plane-wave witness for `IsPeriodicSemiclassicalNLS1D` when $\varepsilon \ne 0$. -/
theorem isPeriodicSemiclassicalNLS1D_planeWave {ε : ℝ} (hε : ε ≠ 0) (lam T : ℝ) (k : ℤ) (A : ℂ) :
    IsPeriodicSemiclassicalNLS1D ε lam T
      (fun t x ↦ semiclassicalPlaneWave ε lam (fun _ : Fin 1 ↦ k) A t (fun _ ↦ x)) :=
  (isPeriodicSemiclassicalNLS_semiclassicalPlaneWave 1 ε lam T (fun _ ↦ k) A).to_1D hε

/-- Non-tautology witness: the constant function $u \equiv 1$ fails `IsPeriodicSemiclassicalNLS1D`
for $\varepsilon = \lambda = T = 1$. -/
theorem not_isPeriodicSemiclassicalNLS1D_const_one :
    ¬ IsPeriodicSemiclassicalNLS1D 1 1 1 (fun _ _ ↦ (1 : ℂ)) := fun h ↦ by
  have hp := h.pde_eq ⟨le_rfl, zero_le_one⟩ 0; simp [deriv_const] at hp

/-! ### Part 3: Hyperbolic modulation IVP -/

/-- A $C^1$ solution of the hyperbolic modulation initial-value problem
$\partial_t a + \kappa \partial_x a = -i \lambda |a|^2 a$ with initial data $a(0, x) = a_0(x)$
on $[0, T] \times \mathbb{R}$. -/
def IsEnvelopeTransportSol (κ lam T : ℝ) (a₀ : ℝ → ℂ) (a : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry a) ∧ (∀ x : ℝ, a 0 x = a₀ x) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
    deriv (fun s ↦ a s x) t + (κ : ℂ) * deriv (a t) x =
      -Complex.I * (lam : ℂ) * ((‖a t x‖ ^ 2 : ℝ) : ℂ) * a t x)

theorem isEnvelopeTransportSol_iff {κ lam T : ℝ} {a₀ : ℝ → ℂ} {a : ℝ → ℝ → ℂ} :
    IsEnvelopeTransportSol κ lam T a₀ a ↔
      ContDiff ℝ 1 (Function.uncurry a) ∧ (∀ x : ℝ, a 0 x = a₀ x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        deriv (fun s ↦ a s x) t + (κ : ℂ) * deriv (a t) x =
          -Complex.I * (lam : ℂ) * ((‖a t x‖ ^ 2 : ℝ) : ℂ) * a t x) := Iff.rfl

/-- The explicit closed-form solution
$a(t, x) = a_0(x - \kappa t) \exp(-i \lambda |a_0(x - \kappa t)|^2 t)$ of the hyperbolic
modulation IVP. -/
noncomputable def envelopeSol (κ lam : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  a₀ (x - κ * t) *
    Complex.exp (-Complex.I * (lam : ℂ) * ((‖a₀ (x - κ * t)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ))

theorem envelopeSol_def (κ lam : ℝ) (a₀ : ℝ → ℂ) :
    envelopeSol κ lam a₀ = fun t x ↦
      a₀ (x - κ * t) *
        Complex.exp (-Complex.I * (lam : ℂ) * ((‖a₀ (x - κ * t)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

theorem envelopeSol_apply (κ lam : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    envelopeSol κ lam a₀ t x =
      a₀ (x - κ * t) *
        Complex.exp (-Complex.I * (lam : ℂ) * ((‖a₀ (x - κ * t)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ)) := rfl

@[simp]
theorem envelopeSol_zero (κ lam : ℝ) (a₀ : ℝ → ℂ) (x : ℝ) : envelopeSol κ lam a₀ 0 x = a₀ x := by
  simp [envelopeSol_apply]

@[simp]
theorem norm_envelopeSol (κ lam : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    ‖envelopeSol κ lam a₀ t x‖ = ‖a₀ (x - κ * t)‖ := by
  rw [envelopeSol_apply, norm_mul]
  have hexp : -Complex.I * (lam : ℂ) * ((‖a₀ (x - κ * t)‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) =
      ((-(lam * ‖a₀ (x - κ * t)‖ ^ 2 * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem periodic_envelopeSol {κ lam P : ℝ} {a₀ : ℝ → ℂ} (hper : Function.Periodic a₀ P)
    (t : ℝ) : Function.Periodic (envelopeSol κ lam a₀ t) P := fun x ↦ by
  have hshift : x + P - κ * t = (x - κ * t) + P := by ring
  rw [envelopeSol_apply, envelopeSol_apply, hshift, hper (x - κ * t)]

/-- Arbitrary-order space-time smoothness of `envelopeSol` whenever `a₀` is `ContDiff ℝ n`. -/
theorem contDiff_envelopeSol {κ lam : ℝ} {a₀ : ℝ → ℂ} {n : WithTop ℕ∞} (ha₀ : ContDiff ℝ n a₀) :
    ContDiff ℝ n (Function.uncurry (envelopeSol κ lam a₀)) := by
  have hbase : ContDiff ℝ n (fun p : ℝ × ℝ ↦ a₀ (p.2 - κ * p.1)) :=
    ha₀.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hnorm : ContDiff ℝ n (fun p : ℝ × ℝ ↦ ‖a₀ (p.2 - κ * p.1)‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := ℂ)).comp hbase
  exact hbase.mul (Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hnorm)).mul
      (Complex.ofRealCLM.contDiff.comp contDiff_fst)))

/-- For any $C^1$ initial datum `a₀`, `envelopeSol κ lam a₀` solves `IsEnvelopeTransportSol`. -/
theorem isEnvelopeTransportSol_envelopeSol {κ lam T : ℝ} {a₀ : ℝ → ℂ} (ha₀ : ContDiff ℝ 1 a₀) :
    IsEnvelopeTransportSol κ lam T a₀ (envelopeSol κ lam a₀) := by
  have hC1 := contDiff_envelopeSol (κ := κ) (lam := lam) ha₀
  refine ⟨hC1, fun x ↦ envelopeSol_zero κ lam a₀ x, fun t _ x ↦ ?_⟩
  set x₀ := x - κ * t
  have hx : x₀ + κ * t = x := by simp [x₀]
  have hchar1 := hasDerivAt_comp_time_shift_of_diff (f := envelopeSol κ lam a₀) (v := κ)
    (hC1.differentiable one_ne_zero (t, x₀ + κ * t))
  have hchar_fun : (fun s : ℝ ↦ envelopeSol κ lam a₀ s (x₀ + κ * s)) = fun s : ℝ ↦
      a₀ x₀ * Complex.exp (Complex.I * ((-(lam * ‖a₀ x₀‖ ^ 2) * s : ℝ) : ℂ)) := by
    ext s; rw [envelopeSol_apply]; have hs : x₀ + κ * s - κ * s = x₀ := by ring
    rw [hs]; congr 2; push_cast; ring
  have hchar2 : HasDerivAt (fun s ↦ envelopeSol κ lam a₀ s (x₀ + κ * s))
      (-Complex.I * (lam : ℂ) * ((‖a₀ x₀‖ ^ 2 : ℝ) : ℂ) *
        envelopeSol κ lam a₀ t (x₀ + κ * t)) t := by
    rw [hchar_fun]
    have hlin : HasDerivAt (fun s : ℝ ↦ -(lam * ‖a₀ x₀‖ ^ 2) * s) (-(lam * ‖a₀ x₀‖ ^ 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(lam * ‖a₀ x₀‖ ^ 2))
    convert (hasDerivAt_cexp_I_ofReal hlin).const_mul (a₀ x₀) using 1
    rw [envelopeSol_apply]; have hst : x₀ + κ * t - κ * t = x₀ := by ring
    rw [hst]
    have hexp : -Complex.I * (lam : ℂ) * ((‖a₀ x₀‖ ^ 2 : ℝ) : ℂ) * (t : ℂ) =
        Complex.I * ((-(lam * ‖a₀ x₀‖ ^ 2) * t : ℝ) : ℂ) := by push_cast; ring
    rw [hexp]; push_cast; ring
  have heq := hchar1.unique hchar2; rw [hx] at heq; rw [heq, norm_envelopeSol]

/-- Uniqueness along characteristics for the hyperbolic modulation IVP on $[0, T]$. -/
theorem IsEnvelopeTransportSol.eq_envelopeSol {κ lam T : ℝ} {a₀ : ℝ → ℂ} {a : ℝ → ℝ → ℂ}
    (ha : IsEnvelopeTransportSol κ lam T a₀ a) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    a t x = envelopeSol κ lam a₀ t x := by
  obtain ⟨hC1, hinit, hpde⟩ := ha
  set x₀ := x - κ * t
  let c : ℝ → ℂ := fun s ↦ a s (x₀ + κ * s)
  have hc_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt c (-Complex.I * (lam : ℂ) * ((‖c s‖ ^ 2 : ℝ) : ℂ) * c s) s := fun s hs ↦ by
    have hcomp := hasDerivAt_comp_time_shift_of_diff (f := a) (v := κ)
      (hC1.differentiable one_ne_zero (s, x₀ + κ * s))
    rwa [hpde s hs (x₀ + κ * s)] at hcomp
  have hc_cont : Continuous c := hC1.continuous.comp
    (continuous_id.prodMk (continuous_const.add (continuous_const.mul continuous_id)))
  have hnorm_const : ∀ s ∈ Set.Icc 0 T, ‖c s‖ ^ 2 = ‖a₀ x₀‖ ^ 2 := by
    have hconst := is_const_of_continuousOn_Icc_of_hasDerivAt_zero (T := T)
      (F := fun s ↦ ‖c s‖ ^ 2) (hc_cont.norm.pow 2).continuousOn fun s hs ↦ by
      have hd := hasDerivAt_norm_sq_complex (hc_deriv s (Set.Ioo_subset_Icc_self hs))
      have hre : (starRingEnd ℂ (c s) *
          (-Complex.I * (lam : ℂ) * ((‖c s‖ ^ 2 : ℝ) : ℂ) * c s)).re = 0 := by
        have h := re_conj_mul_I_real_mul_norm_sq (c s) (-lam)
        convert h using 2; push_cast; ring
      rw [hre, mul_zero] at hd; exact hd
    intro s hs
    have h0 : c 0 = a₀ x₀ := by simp [c, hinit]
    simpa [h0] using hconst s hs
  let α : ℝ := lam * ‖a₀ x₀‖ ^ 2
  let w : ℝ → ℂ := fun s ↦ c s * Complex.exp (Complex.I * ((α * s : ℝ) : ℂ))
  have hw_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt w 0 s := fun s hs ↦ by
    have hsIcc : s ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self hs
    have hc' : HasDerivAt c (-Complex.I * (α : ℂ) * c s) s := by
      have hd := hc_deriv s hsIcc; rw [hnorm_const s hsIcc] at hd
      convert hd using 1; simp only [α]; push_cast; ring
    have hexp' := hasDerivAt_cexp_I_ofReal (θ := fun r : ℝ ↦ α * r) (θ' := α)
      (by simpa using (hasDerivAt_id s).const_mul α)
    convert hc'.fun_mul hexp' using 1; ring
  have hw_cont : Continuous w := by fun_prop
  have hw_re : (w t).re = (w 0).re :=
    is_const_of_continuousOn_Icc_of_hasDerivAt_zero (T := T) (F := fun s ↦ (w s).re)
      (Complex.continuous_re.comp hw_cont).continuousOn (fun s hs ↦ by
        simpa only [Function.comp_def, Complex.reCLM_apply, map_zero] using!
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hw_deriv s hs)) t ht
  have hw_im : (w t).im = (w 0).im :=
    is_const_of_continuousOn_Icc_of_hasDerivAt_zero (T := T) (F := fun s ↦ (w s).im)
      (Complex.continuous_im.comp hw_cont).continuousOn (fun s hs ↦ by
        simpa only [Function.comp_def, Complex.imCLM_apply, map_zero] using!
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hw_deriv s hs)) t ht
  have hwt : w t = a₀ x₀ := by simpa [w, c, hinit] using Complex.ext hw_re hw_im
  have hx : x₀ + κ * t = x := by simp [x₀]
  calc a t x = c t := by simp [c, hx]
    _ = w t * Complex.exp (-(Complex.I * ((α * t : ℝ) : ℂ))) := by
        simp only [w, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = envelopeSol κ lam a₀ t x := by
        rw [hwt, envelopeSol_apply]; congr 2; simp only [α, x₀]; push_cast; ring

/-- Non-tautology witness: the zero function fails `IsEnvelopeTransportSol` when $a_0(0) \ne 0$. -/
theorem not_isEnvelopeTransportSol_zero_of_ne_zero {κ lam T : ℝ} {a₀ : ℝ → ℂ} (h : a₀ 0 ≠ 0) :
    ¬ IsEnvelopeTransportSol κ lam T a₀ (fun _ _ ↦ 0) := fun ha ↦ h (ha.2.1 0).symm

/-! ### Part 4: Carrier wave, WKB ansatz, and moving-frame reduction -/

/-- The 1D WKB carrier plane wave
$E_{\kappa, \varepsilon}(t, x) = \exp\bigl(i (\kappa x - \kappa^2 t / 2) / \varepsilon\bigr)$. -/
noncomputable def carrierWave1D (κ ε t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((κ * x - κ ^ 2 * t / 2) / ε : ℝ) : ℂ))

theorem carrierWave1D_def (κ ε t x : ℝ) :
    carrierWave1D κ ε t x = Complex.exp (Complex.I * (((κ * x - κ ^ 2 * t / 2) / ε : ℝ) : ℂ)) :=
  rfl

@[simp]
theorem norm_carrierWave1D (κ ε t x : ℝ) : ‖carrierWave1D κ ε t x‖ = 1 := by
  rw [carrierWave1D_def, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

@[simp]
theorem carrierWave1D_ne_zero (κ ε t x : ℝ) : carrierWave1D κ ε t x ≠ 0 := Complex.exp_ne_zero _

theorem carrierWave1D_time_add (κ ε t τ x : ℝ) :
    carrierWave1D κ ε (t + τ) x =
      carrierWave1D κ ε t x * Complex.exp (-Complex.I * (((κ ^ 2 * τ / 2) / ε : ℝ) : ℂ)) := by
  rw [carrierWave1D_def, carrierWave1D_def, ← Complex.exp_add]; congr 1; push_cast; ring

theorem carrierWave1D_time_sub (κ ε t τ x : ℝ) :
    carrierWave1D κ ε (t - τ) x =
      carrierWave1D κ ε t x * Complex.exp (Complex.I * (((κ ^ 2 * τ / 2) / ε : ℝ) : ℂ)) := by
  rw [carrierWave1D_def, carrierWave1D_def, ← Complex.exp_add]; congr 1; push_cast; ring

theorem carrierWave1D_space_add (κ ε t x h : ℝ) :
    carrierWave1D κ ε t (x + h) =
      carrierWave1D κ ε t x * Complex.exp (Complex.I * (((κ * h) / ε : ℝ) : ℂ)) := by
  rw [carrierWave1D_def, carrierWave1D_def, ← Complex.exp_add]; congr 1; push_cast; ring

theorem carrierWave1D_space_sub (κ ε t x h : ℝ) :
    carrierWave1D κ ε t (x - h) =
      carrierWave1D κ ε t x * Complex.exp (-Complex.I * (((κ * h) / ε : ℝ) : ℂ)) := by
  rw [carrierWave1D_def, carrierWave1D_def, ← Complex.exp_add]; congr 1; push_cast; ring

/-- When $\kappa = K \varepsilon$ ($K \in \mathbb{Z}$, $\varepsilon \ne 0$), `carrierWave1D κ ε t`
is $2\pi$-periodic in space. -/
theorem periodic_carrierWave1D {κ ε : ℝ} {K : ℤ} (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) (t : ℝ) :
    Function.Periodic (carrierWave1D κ ε t) (2 * Real.pi) := fun x ↦ by
  rw [carrierWave1D_space_add]
  have harg : Complex.I * (((κ * (2 * Real.pi)) / ε : ℝ) : ℂ) =
      (K : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hκ, mul_assoc, mul_comm ε, ← mul_assoc, mul_div_cancel_right₀ _ hε]; push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem hasDerivAt_carrierWave1D_time (κ ε t x : ℝ) :
    HasDerivAt (fun s ↦ carrierWave1D κ ε s x)
      (-Complex.I * (((κ ^ 2 / 2) / ε : ℝ) : ℂ) * carrierWave1D κ ε t x) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (κ * x - κ ^ 2 * s / 2) / ε) (-(κ ^ 2 / 2) / ε) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ κ ^ 2 * s / 2) (κ ^ 2 / 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (κ ^ 2)).div_const (2 : ℝ)
    simpa using ((hasDerivAt_const t (κ * x)).fun_sub h2).div_const ε
  change HasDerivAt (fun s : ℝ ↦
    Complex.exp (Complex.I * (((κ * x - κ ^ 2 * s / 2) / ε : ℝ) : ℂ))) _ t
  convert hasDerivAt_cexp_I_ofReal hlin using 1; rw [carrierWave1D_def]; push_cast; ring

theorem hasDerivAt_carrierWave1D_space (κ ε t x : ℝ) :
    HasDerivAt (fun y ↦ carrierWave1D κ ε t y)
      (Complex.I * ((κ / ε : ℝ) : ℂ) * carrierWave1D κ ε t x) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (κ * y - κ ^ 2 * t / 2) / ε) (κ / ε) x := by
    simpa using (((hasDerivAt_id x).const_mul κ).fun_sub
      (hasDerivAt_const x (κ ^ 2 * t / 2))).div_const ε
  exact hasDerivAt_cexp_I_ofReal hlin

/-- Leading-order 1D WKB approximation
$u_{\mathrm{WKB}}(t, x) = a(t, x) E_{\kappa, \varepsilon}(t, x)$. -/
noncomputable def wkbApprox1D (κ lam ε : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) : ℂ :=
  envelopeSol κ lam a₀ t x * carrierWave1D κ ε t x

theorem wkbApprox1D_def (κ lam ε : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    wkbApprox1D κ lam ε a₀ t x = envelopeSol κ lam a₀ t x * carrierWave1D κ ε t x := rfl

@[simp]
theorem norm_wkbApprox1D (κ lam ε : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    ‖wkbApprox1D κ lam ε a₀ t x‖ = ‖a₀ (x - κ * t)‖ := by
  rw [wkbApprox1D_def, norm_mul, norm_envelopeSol, norm_carrierWave1D, mul_one]

theorem periodic_wkbApprox1D {κ lam ε : ℝ} {K : ℤ} {a₀ : ℝ → ℂ}
    (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) (ha₀ : Function.Periodic a₀ (2 * Real.pi)) (t : ℝ) :
    Function.Periodic (wkbApprox1D κ lam ε a₀ t) (2 * Real.pi) :=
  (periodic_envelopeSol ha₀ t).mul (periodic_carrierWave1D hκ hε t)

/-- Galilean–gauge transformation from the laboratory frame to the moving frame. -/
noncomputable def toMovingFrame (κ ε : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  u t (x + κ * t) * (carrierWave1D κ ε t (x + κ * t))⁻¹

theorem toMovingFrame_def (κ ε : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    toMovingFrame κ ε u t x = u t (x + κ * t) * (carrierWave1D κ ε t (x + κ * t))⁻¹ := rfl

@[simp]
theorem norm_toMovingFrame (κ ε : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    ‖toMovingFrame κ ε u t x‖ = ‖u t (x + κ * t)‖ := by
  rw [toMovingFrame_def, norm_mul, norm_inv, norm_carrierWave1D, inv_one, mul_one]

/-- Inverse Galilean–gauge transformation from the moving frame back to the laboratory frame. -/
noncomputable def fromMovingFrame (κ ε : ℝ) (b : ℝ → ℝ → ℂ) (t x : ℝ) : ℂ :=
  b t (x - κ * t) * carrierWave1D κ ε t x

theorem fromMovingFrame_def (κ ε : ℝ) (b : ℝ → ℝ → ℂ) (t x : ℝ) :
    fromMovingFrame κ ε b t x = b t (x - κ * t) * carrierWave1D κ ε t x := rfl

@[simp]
theorem norm_fromMovingFrame (κ ε : ℝ) (b : ℝ → ℝ → ℂ) (t x : ℝ) :
    ‖fromMovingFrame κ ε b t x‖ = ‖b t (x - κ * t)‖ := by
  rw [fromMovingFrame_def, norm_mul, norm_carrierWave1D, mul_one]

theorem toMovingFrame_eq_fromMovingFrame_neg (κ ε : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    toMovingFrame κ ε u t x = fromMovingFrame (-κ) ε u t x := by
  rw [toMovingFrame_def, fromMovingFrame_def, carrierWave1D_def, carrierWave1D_def,
    ← Complex.exp_neg]
  have hshift : x + κ * t = x - (-κ) * t := by ring
  rw [hshift]; congr 2; push_cast; ring

@[simp]
theorem fromMovingFrame_toMovingFrame (κ ε : ℝ) (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    fromMovingFrame κ ε (toMovingFrame κ ε u) t x = u t x := by
  rw [fromMovingFrame_def, toMovingFrame_def]
  have hshift : x - κ * t + κ * t = x := by ring
  rw [hshift, mul_assoc, inv_mul_cancel₀ (carrierWave1D_ne_zero κ ε t x), mul_one]

@[simp]
theorem toMovingFrame_fromMovingFrame (κ ε : ℝ) (b : ℝ → ℝ → ℂ) (t x : ℝ) :
    toMovingFrame κ ε (fromMovingFrame κ ε b) t x = b t x := by
  rw [toMovingFrame_def, fromMovingFrame_def]
  have hshift : x + κ * t - κ * t = x := by ring
  rw [hshift, mul_assoc, mul_inv_cancel₀ (carrierWave1D_ne_zero κ ε t (x + κ * t)), mul_one]

/-- Moving-frame pullback maps `wkbApprox1D κ lam ε a₀` to the stationary envelope
`envelopeSol 0 lam a₀`. -/
theorem toMovingFrame_wkbApprox1D (κ lam ε : ℝ) (a₀ : ℝ → ℂ) (t x : ℝ) :
    toMovingFrame κ ε (wkbApprox1D κ lam ε a₀) t x = envelopeSol 0 lam a₀ t x := by
  rw [toMovingFrame_def, wkbApprox1D_def, mul_assoc,
    mul_inv_cancel₀ (carrierWave1D_ne_zero κ ε t (x + κ * t)), mul_one,
    envelopeSol_apply, envelopeSol_apply]
  have hshift : x + κ * t - κ * t = x - 0 * t := by ring
  rw [hshift]

/-- Forward Galilean–gauge invariance: `fromMovingFrame κ ε` preserves solutions of the 1D
periodic semiclassical cubic NLS when $\kappa = K \varepsilon$ and $\varepsilon \ne 0$. -/
theorem IsPeriodicSemiclassicalNLS1D.fromMovingFrame {ε lam T κ : ℝ} {K : ℤ}
    (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) {b : ℝ → ℝ → ℂ}
    (hb : IsPeriodicSemiclassicalNLS1D ε lam T b) :
    IsPeriodicSemiclassicalNLS1D ε lam T (TauCeti.PDE.fromMovingFrame κ ε b) := by
  obtain ⟨hcont, hper, hC2, hdx, hdxx, hdiff, hdt⟩ := hb
  have hE_C2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ carrierWave1D κ ε p.1 p.2) :=
    Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (((contDiff_const.mul contDiff_snd).sub
        ((contDiff_const.mul contDiff_fst).div_const 2)).div_const ε)))
  have hshift_C2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2 - κ * p.1)) :=
    contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  have hsub_d : ∀ t x : ℝ, HasDerivAt (fun y : ℝ ↦ y - κ * t) 1 x := fun t x ↦ by
    simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x (κ * t))
  have hdx_form : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (TauCeti.PDE.fromMovingFrame κ ε b t) x =
        (deriv (b t) (x - κ * t) +
          Complex.I * ((κ / ε : ℝ) : ℂ) * b t (x - κ * t)) * carrierWave1D κ ε t x := by
    intro t ht x
    have hb1 : HasDerivAt (fun y ↦ b t (y - κ * t)) (deriv (b t) (x - κ * t)) x := by
      simpa only [Function.comp_def, one_smul] using!
        ((hC2 t ht).differentiable (by norm_num) (x - κ * t)).hasDerivAt.scomp x (hsub_d t x)
    have hmul := hb1.fun_mul (hasDerivAt_carrierWave1D_space κ ε t x)
    change deriv (fun y ↦ b t (y - κ * t) * carrierWave1D κ ε t y) x = _
    rw [hmul.deriv]; ring
  have hdxx_form : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (deriv (TauCeti.PDE.fromMovingFrame κ ε b t)) x =
        (deriv (deriv (b t)) (x - κ * t) +
          2 * Complex.I * ((κ / ε : ℝ) : ℂ) * deriv (b t) (x - κ * t) -
          (((κ / ε) ^ 2 : ℝ) : ℂ) * b t (x - κ * t)) * carrierWave1D κ ε t x := by
    intro t ht x
    have hfun : deriv (TauCeti.PDE.fromMovingFrame κ ε b t) = fun y ↦
        (deriv (b t) (y - κ * t) +
          Complex.I * ((κ / ε : ℝ) : ℂ) * b t (y - κ * t)) * carrierWave1D κ ε t y :=
      funext fun y ↦ hdx_form t ht y
    rw [hfun]
    have hb1 : HasDerivAt (fun y ↦ b t (y - κ * t)) (deriv (b t) (x - κ * t)) x := by
      simpa only [Function.comp_def, one_smul] using!
        ((hC2 t ht).differentiable (by norm_num) (x - κ * t)).hasDerivAt.scomp x (hsub_d t x)
    have hb2 : HasDerivAt (fun y ↦ deriv (b t) (y - κ * t))
        (deriv (deriv (b t)) (x - κ * t)) x := by
      simpa only [Function.comp_def, one_smul] using!
        ((hC2 t ht).deriv'.differentiable one_ne_zero (x - κ * t)).hasDerivAt.scomp x (hsub_d t x)
    have hmul := (hb2.fun_add (hb1.const_mul (Complex.I * ((κ / ε : ℝ) : ℂ)))).fun_mul
      (hasDerivAt_carrierWave1D_space κ ε t x)
    rw [hmul.deriv]; push_cast; ring_nf; simp [Complex.I_sq]; ring
  refine ⟨(hcont.comp hshift_C2.continuous).mul hE_C2.continuous, fun t ht ↦ ?_, fun t ht ↦ ?_,
    ?_, ?_, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hsp : Function.Periodic (fun x ↦ b t (x - κ * t)) (2 * Real.pi) := fun x ↦ by
      dsimp only; have hx : x + 2 * Real.pi - κ * t = (x - κ * t) + 2 * Real.pi := by ring
      rw [hx, hper t ht]
    exact hsp.mul (periodic_carrierWave1D hκ hε t)
  · exact ((hC2 t ht).comp (contDiff_id.sub contDiff_const)).mul
      (hE_C2.comp (contDiff_const.prodMk contDiff_id))
  · exact (((hdx.comp hshift_C2.continuous.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩)).add
      (continuousOn_const.mul (hcont.comp hshift_C2.continuous).continuousOn)).mul
      hE_C2.continuous.continuousOn).congr fun p hp ↦ hdx_form p.1 hp.1 p.2
  · exact ((((hdxx.comp hshift_C2.continuous.continuousOn
      (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩)).add
      (continuousOn_const.mul (hdx.comp hshift_C2.continuous.continuousOn
        (fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc 0 T ×ˢ Set.univ) ↦ ⟨hp.1, trivial⟩)))).sub
      (continuousOn_const.mul (hcont.comp hshift_C2.continuous).continuousOn)).mul
      hE_C2.continuous.continuousOn).congr fun p hp ↦ hdxx_form p.1 hp.1 p.2
  · exact ((hdiff t ht (x - κ * t)).comp (t, x)
      ((hshift_C2.differentiable (by norm_num)).differentiableAt)).mul
      ((hE_C2.differentiable (by norm_num)).differentiableAt)
  · have hshift_eq : (fun s ↦ b s (x - κ * s)) = fun s ↦ b s (x + (-κ) * s) := by ext s; ring_nf
    have hx' : x + (-κ) * t = x - κ * t := by ring
    have hcomp : HasDerivAt (fun s ↦ b s (x - κ * s))
        ((Complex.I * ((ε / 2 : ℝ) : ℂ) * deriv (deriv (b t)) (x - κ * t) -
          Complex.I * (lam : ℂ) * ((‖b t (x - κ * t)‖ ^ 2 : ℝ) : ℂ) * b t (x - κ * t)) +
          ((-κ : ℝ) : ℂ) * deriv (b t) (x - κ * t)) t := by
      rw [hshift_eq]
      exact hasDerivAt_comp_time_shift (by rw [hx']; exact hdiff t ht (x - κ * t))
        (by rw [hx']; exact hdt t ht (x - κ * t))
        (by rw [hx']; exact ((hC2 t ht).differentiable (by norm_num) (x - κ * t)).hasDerivAt)
    have hprod := hcomp.fun_mul (hasDerivAt_carrierWave1D_time κ ε t x)
    rw [hdxx_form t ht x, norm_fromMovingFrame, fromMovingFrame_def]
    change HasDerivAt (fun s ↦ b s (x - κ * s) * carrierWave1D κ ε s x) _ t
    convert hprod using 1
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    push_cast; field_simp [hεC]; ring_nf; rw [Complex.I_sq]; ring

/-- Backward Galilean–gauge invariance: `toMovingFrame κ ε` preserves solutions of the 1D
periodic semiclassical cubic NLS when $\kappa = K \varepsilon$ and $\varepsilon \ne 0$. -/
theorem IsPeriodicSemiclassicalNLS1D.toMovingFrame {ε lam T κ : ℝ} {K : ℤ}
    (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) {u : ℝ → ℝ → ℂ}
    (hu : IsPeriodicSemiclassicalNLS1D ε lam T u) :
    IsPeriodicSemiclassicalNLS1D ε lam T (TauCeti.PDE.toMovingFrame κ ε u) := by
  have heq : TauCeti.PDE.toMovingFrame κ ε u = TauCeti.PDE.fromMovingFrame (-κ) ε u := by
    ext t x; exact toMovingFrame_eq_fromMovingFrame_neg κ ε u t x
  rw [heq]; exact hu.fromMovingFrame (K := -K) (by rw [hκ]; push_cast; ring) hε

/-- Exact Galilean–gauge PDE equivalence for `fromMovingFrame κ ε` when $\kappa = K \varepsilon$
and $\varepsilon \ne 0$. -/
theorem isPeriodicSemiclassicalNLS1D_fromMovingFrame_iff {ε lam T κ : ℝ} {K : ℤ}
    (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) {b : ℝ → ℝ → ℂ} :
    IsPeriodicSemiclassicalNLS1D ε lam T (fromMovingFrame κ ε b) ↔
      IsPeriodicSemiclassicalNLS1D ε lam T b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.fromMovingFrame hκ hε⟩
  have hback : toMovingFrame κ ε (fromMovingFrame κ ε b) = b := by
    ext t x; exact toMovingFrame_fromMovingFrame κ ε b t x
  rw [← hback]; exact h.toMovingFrame hκ hε

/-- Exact Galilean–gauge PDE equivalence for `toMovingFrame κ ε` when $\kappa = K \varepsilon$
and $\varepsilon \ne 0$. -/
theorem isPeriodicSemiclassicalNLS1D_toMovingFrame_iff {ε lam T κ : ℝ} {K : ℤ}
    (hκ : κ = (K : ℝ) * ε) (hε : ε ≠ 0) {u : ℝ → ℝ → ℂ} :
    IsPeriodicSemiclassicalNLS1D ε lam T (toMovingFrame κ ε u) ↔
      IsPeriodicSemiclassicalNLS1D ε lam T u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.toMovingFrame hκ hε⟩
  have hback : fromMovingFrame κ ε (toMovingFrame κ ε u) = u := by
    ext t x; exact fromMovingFrame_toMovingFrame κ ε u t x
  rw [← hback]; exact h.fromMovingFrame hκ hε

end TauCeti.PDE

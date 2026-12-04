module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicLaplacian
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Fourier-Mode Green Identity and Abel Representation for Subharmonic Functions

Solves the Fourier-mode ODE `v̂_k'' - (2π|k|)² v̂_k = μ̂_k` on `[-a, a]` via Wronskians, splits the
Green kernel into an exponentially decaying smooth part `H_ρ` and an Abel-regularized log potential
`P_ρ`, and establishes the uniform Birkhoff-sum bound on `H_ρ` along rational approximants.
-/

open MeasureTheory Set Filter Topology

namespace Dynamics

public section

/-! ### 4. Fourier-Mode ODE, Wronskian Green's Identity, and Abel Decomposition -/

private noncomputable def fourierMode (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * (f x : ℂ)

private lemma fourierMode_neg (f : ℝ → ℝ) (k : ℤ) :
    fourierMode f (-k) = starRingEnd ℂ (fourierMode f k) := by
  unfold fourierMode
  rw [← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 2
  simp [Complex.conj_I, map_ofNat]

private lemma norm_fourierMode_le {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ C) (k : ℤ) :
    ‖fourierMode f k‖ ≤ C := by
  unfold fourierMode
  have hb : ∀ x ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * (f x : ℂ)‖ ≤ C := by
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
      rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp, one_mul]
    exact hf x ⟨hx.1.le, hx.2⟩
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb

private lemma fourierMode_vFixedXX {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8)
    {t : ℝ} (ht : |t| ≤ (5 / 4 : ℝ) * a) (k : ℤ) :
    fourierMode (fun x ↦ vFixedXX u η a x t) k =
      -(((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ) * fourierMode (fun x ↦ vFixed u η a x t) k := by
  have ha : 0 < a := by linarith
  obtain ⟨hvC, hvXC, hvXXC, _, _⟩ := continuous_vFixed_family hu η a
  set c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
  let e : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
  have he_deriv : ∀ x, HasDerivAt e (c * e x) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [e, mul_comm] using h1.cexp
  have he_end : e 1 = 1 ∧ e 0 = 1 := by
    refine ⟨?_, by simp [e]⟩
    dsimp only [e, c]
    rw [Complex.ofReal_one, mul_one,
      show -2 * Real.pi * Complex.I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  have hv_end : vFixed u η a 1 t = vFixed u η a 0 t := by
    have ht' : |t| ≤ (11 / 8 : ℝ) * a := ht.trans (by linarith)
    rw [← mollify2D_eq_fixed hu hη hη1 hηa ⟨by norm_num, by norm_num⟩ ht',
      ← mollify2D_eq_fixed hu hη hη1 hηa ⟨by norm_num, by norm_num⟩ ht']
    simpa using mollify2D_periodic hper η 0 t
  have hvX_end : vFixedX u η a 1 t = vFixedX u η a 0 t :=
    vFixedX_one_eq_zero hu hper hM hnn hle hη hη1 hηa (ht.trans (by linarith))
  have hdv : ∀ x, HasDerivAt (fun x ↦ (vFixed u η a x t : ℂ)) (vFixedX u η a x t : ℂ) x :=
    fun x ↦ (hasDerivAt_vFixed_x hu hM hnn hle hη ha x t).ofReal_comp
  have hdvX : ∀ x, HasDerivAt (fun x ↦ (vFixedX u η a x t : ℂ)) (vFixedXX u η a x t : ℂ) x :=
    fun x ↦ (hasDerivAt_vFixedX_x hu hM hnn hle hη ha x t).ofReal_comp
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := e) (u' := fun x ↦ c * e x) (v := fun x ↦ (vFixedX u η a x t : ℂ))
    (v' := fun x ↦ (vFixedXX u η a x t : ℂ)) (a := (0 : ℝ)) (b := 1)
    (by fun_prop : Continuous e).continuousOn
    (Complex.continuous_ofReal.comp
      (hvXC.comp (continuous_id.prodMk continuous_const))).continuousOn
    (fun x _ ↦ he_deriv x) (fun x _ ↦ hdvX x)
    ((by fun_prop : Continuous fun x ↦ c * e x).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.comp
      (hvXXC.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := e) (u' := fun x ↦ c * e x) (v := fun x ↦ (vFixed u η a x t : ℂ))
    (v' := fun x ↦ (vFixedX u η a x t : ℂ)) (a := (0 : ℝ)) (b := 1)
    (by fun_prop : Continuous e).continuousOn
    (Complex.continuous_ofReal.comp (hvC.comp (continuous_id.prodMk continuous_const))).continuousOn
    (fun x _ ↦ he_deriv x) (fun x _ ↦ hdv x)
    ((by fun_prop : Continuous fun x ↦ c * e x).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.comp
      (hvXC.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
  rw [he_end.1, he_end.2, hvX_end, sub_self, zero_sub] at h1
  rw [he_end.1, he_end.2, hv_end, sub_self, zero_sub] at h2
  have hmul1 : ∫ x in (0 : ℝ)..1, c * e x * (vFixedX u η a x t : ℂ) =
      c * ∫ x in (0 : ℝ)..1, e x * (vFixedX u η a x t : ℂ) := by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  have hmul2 : ∫ x in (0 : ℝ)..1, c * e x * (vFixed u η a x t : ℂ) =
      c * ∫ x in (0 : ℝ)..1, e x * (vFixed u η a x t : ℂ) := by
    simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  rw [hmul1] at h1
  rw [hmul2] at h2
  change ∫ x in (0 : ℝ)..1, e x * (vFixedXX u η a x t : ℂ) =
    -(((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ) * ∫ x in (0 : ℝ)..1, e x * (vFixed u η a x t : ℂ)
  rw [h1, h2]
  have hc2 : c * c = -(((2 * Real.pi * (k : ℝ)) ^ 2 : ℝ) : ℂ) := by
    dsimp only [c]; push_cast
    calc (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))
        = (2 * (Real.pi : ℂ) * (k : ℂ)) ^ 2 * Complex.I ^ 2 := by ring
      _ = -((2 * (Real.pi : ℂ) * (k : ℂ)) ^ 2) := by rw [Complex.I_sq]; ring
  rw [mul_neg, neg_neg, ← mul_assoc, hc2]

private lemma hasDerivAt_fourierMode_vFixed {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (k : ℤ) (t : ℝ) :
    HasDerivAt (fun y ↦ fourierMode (fun x ↦ vFixed u η a x y) k)
      (fourierMode (fun x ↦ vFixedY u η a x t) k) t ∧
    HasDerivAt (fun y ↦ fourierMode (fun x ↦ vFixedY u η a x y) k)
      (fourierMode (fun x ↦ vFixedYY u η a x t) k) t := by
  obtain ⟨hvC, _, _, hvYC, hvYYC⟩ := continuous_vFixed_family hu η a
  set c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ)
  let e : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ))
  have he_norm : ∀ x : ℝ, ‖e x‖ = 1 := fun x ↦ by
    dsimp only [e, c]
    rw [show -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  constructor
  · exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun y x ↦ e x * (vFixed u η a x y : ℂ))
      (F' := fun y x ↦ e x * (vFixedY u η a x y : ℂ))
      (bound := fun _ ↦ 5 * ((2 * η⁻¹) * (3 * a * (7 * η⁻¹ ^ 2 * M)))) (x₀ := t)
      (s := Set.univ) univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((by fun_prop : Continuous e).mul
          (Complex.continuous_ofReal.comp
            (hvC.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (((by fun_prop : Continuous e).mul
        (Complex.continuous_ofReal.comp
          (hvC.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous e).mul
        (Complex.continuous_ofReal.comp
          (hvYC.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x _ y _ ↦ by
        rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_vFixedY_le hu hM hnn hle hη ha x y)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ y _ ↦
        ((hasDerivAt_vFixed_y hu hM hnn hle hη ha x y).ofReal_comp).const_mul (e x))).2
  · exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := (0 : ℝ)) (b := 1)
      (F := fun y x ↦ e x * (vFixedY u η a x y : ℂ))
      (F' := fun y x ↦ e x * (vFixedYY u η a x y : ℂ))
      (bound := fun _ ↦ 5 * ((2 * η⁻¹) * (3 * a * (27 * η⁻¹ ^ 3 * M)))) (x₀ := t)
      (s := Set.univ) univ_mem
      (Filter.Eventually.of_forall fun y ↦
        ((by fun_prop : Continuous e).mul
          (Complex.continuous_ofReal.comp
            (hvYC.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (((by fun_prop : Continuous e).mul
        (Complex.continuous_ofReal.comp
          (hvYC.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _)
      ((by fun_prop : Continuous e).mul
        (Complex.continuous_ofReal.comp
          (hvYYC.comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x _ y _ ↦ by
        rw [norm_mul, he_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact abs_vFixedYY_le hu hM hnn hle hη ha x y)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun x _ y _ ↦
        ((hasDerivAt_vFixedY_y hu hM hnn hle hη ha x y).ofReal_comp).const_mul (e x))).2

private noncomputable def smoothCoeff (u : ℝ → ℝ → ℝ) (η a : ℝ) (m : ℕ) : ℂ :=
  let ω : ℝ := 2 * Real.pi * (m : ℝ)
  (fourierMode (fun x ↦ vFixed u η a x a) (m : ℤ) +
    fourierMode (fun x ↦ vFixed u η a x (-a)) (m : ℤ)) / ((2 * Real.cosh (ω * a) : ℝ) : ℂ) +
  ∫ t in (-a)..a,
    (((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
      fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)

private noncomputable def potCoeff (u : ℝ → ℝ → ℝ) (η a : ℝ) (m : ℕ) : ℂ :=
  let ω : ℝ := 2 * Real.pi * (m : ℝ);
  -(∫ t in (-a)..a,
    (((Real.exp (-ω * |t|) / (2 * ω) : ℝ) : ℂ)) *
      fourierMode (fun x ↦ vLap u η a x t) (m : ℤ))

private lemma fourierMode_green_split {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8)
    {m : ℕ} (hm : 1 ≤ m) :
    fourierMode (fun x ↦ vFixed u η a x 0) (m : ℤ) =
      smoothCoeff u η a m + potCoeff u η a m := by
  have ha : 0 < a := by linarith
  obtain ⟨_, _, hvXXC, _, hvYYC⟩ := continuous_vFixed_family hu η a
  set ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hω : 0 < ω := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    dsimp [ω]; positivity
  have hcosh_pos : 0 < Real.cosh (ω * a) := Real.cosh_pos _
  let F : ℝ → ℂ := fun t ↦ fourierMode (fun x ↦ vFixed u η a x t) (m : ℤ)
  let F1 : ℝ → ℂ := fun t ↦ fourierMode (fun x ↦ vFixedY u η a x t) (m : ℤ)
  let F2 : ℝ → ℂ := fun t ↦ fourierMode (fun x ↦ vFixedYY u η a x t) (m : ℤ)
  let μhat : ℝ → ℂ := fun t ↦ fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)
  have hμhat_cont : Continuous μhat := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    have hLap : Continuous (Function.uncurry (vLap u η a)) := hvXXC.add hvYYC
    have he : Continuous (fun p : ℝ × ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (p.2 : ℂ))) := by fun_prop
    exact he.mul (Complex.continuous_ofReal.comp
      (hLap.comp (continuous_snd.prodMk continuous_fst)))
  have hode : ∀ t, |t| ≤ a → F2 t - ((ω ^ 2 : ℝ) : ℂ) * F t = μhat t := by
    intro t ht
    have hxx := fourierMode_vFixedXX hu hper hM hnn hle hη hη1 hηa (ht.trans (by linarith)) (m : ℤ)
    have hadd : μhat t = fourierMode (fun x ↦ vFixedXX u η a x t) (m : ℤ) + F2 t := by
      dsimp only [μhat, F2, fourierMode]; simp_rw [vLap_def]
      have hsplit : (fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) *
            ((vFixedXX u η a x t + vFixedYY u η a x t : ℝ) : ℂ)) =
          fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) *
            (vFixedXX u η a x t : ℂ) +
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ)) *
            (vFixedYY u η a x t : ℂ) := by ext x; push_cast; ring
      rw [hsplit, intervalIntegral.integral_add]
      · exact ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ))).mul
          (Complex.continuous_ofReal.comp
            (hvXXC.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
      · exact ((by fun_prop : Continuous fun x : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (x : ℂ))).mul
          (Complex.continuous_ofReal.comp
            (hvYYC.comp (continuous_id.prodMk continuous_const)))).intervalIntegrable _ _
    rw [hadd, hxx]
    have hcast : ((2 * Real.pi * ((m : ℤ) : ℝ)) ^ 2 : ℝ) = ω ^ 2 := by dsimp [ω]; push_cast; ring
    rw [hcast]; ring
  let Wp : ℝ → ℂ := fun t ↦
    (Real.sinh (ω * (a - t)) : ℂ) * F1 t - ((-ω * Real.cosh (ω * (a - t)) : ℝ) : ℂ) * F t
  let Wm : ℝ → ℂ := fun t ↦
    (Real.sinh (ω * (a + t)) : ℂ) * F1 t - ((ω * Real.cosh (ω * (a + t)) : ℝ) : ℂ) * F t
  have hWp_d : ∀ t ∈ uIcc (0 : ℝ) a,
      HasDerivAt Wp ((Real.sinh (ω * (a - t)) : ℂ) * μhat t) t := by
    intro t ht
    rw [uIcc_of_le ha.le] at ht
    have hF := hasDerivAt_fourierMode_vFixed hu hM hnn hle hη ha (m : ℤ) t
    have harg : HasDerivAt (fun t : ℝ ↦ ω * (a - t)) (-ω) t :=
      (((hasDerivAt_id t).const_sub a).const_mul ω).congr_deriv (by ring)
    have hs_r : HasDerivAt (fun t : ℝ ↦ Real.sinh (ω * (a - t)))
        (-ω * Real.cosh (ω * (a - t))) t := by
      have h := (Real.hasDerivAt_sinh (ω * (a - t))).comp t harg
      exact h.congr_deriv (by ring)
    have hc_r : HasDerivAt (fun t : ℝ ↦ -ω * Real.cosh (ω * (a - t)))
        (ω ^ 2 * Real.sinh (ω * (a - t))) t := by
      have h := ((Real.hasDerivAt_cosh (ω * (a - t))).comp t harg).const_mul (-ω)
      exact h.congr_deriv (by ring)
    have hcomb := (hs_r.ofReal_comp.mul hF.2).sub (hc_r.ofReal_comp.mul hF.1)
    rw [← hode t (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)]
    refine hcomb.congr_deriv ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]; ring
  have hWm_d : ∀ t ∈ uIcc (-a) (0 : ℝ),
      HasDerivAt Wm ((Real.sinh (ω * (a + t)) : ℂ) * μhat t) t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have hF := hasDerivAt_fourierMode_vFixed hu hM hnn hle hη ha (m : ℤ) t
    have harg : HasDerivAt (fun t : ℝ ↦ ω * (a + t)) ω t :=
      (((hasDerivAt_id t).const_add a).const_mul ω).congr_deriv (by ring)
    have hs_r : HasDerivAt (fun t : ℝ ↦ Real.sinh (ω * (a + t)))
        (ω * Real.cosh (ω * (a + t))) t := by
      have h := (Real.hasDerivAt_sinh (ω * (a + t))).comp t harg
      exact h.congr_deriv (by ring)
    have hc_r : HasDerivAt (fun t : ℝ ↦ ω * Real.cosh (ω * (a + t)))
        (ω ^ 2 * Real.sinh (ω * (a + t))) t := by
      have h := ((Real.hasDerivAt_cosh (ω * (a + t))).comp t harg).const_mul ω
      exact h.congr_deriv (by ring)
    have hcomb := (hs_r.ofReal_comp.mul hF.2).sub (hc_r.ofReal_comp.mul hF.1)
    rw [← hode t (abs_le.mpr ⟨ht.1, by linarith [ht.2]⟩)]
    refine hcomb.congr_deriv ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hIp : ∫ t in (0 : ℝ)..a, (Real.sinh (ω * (a - t)) : ℂ) * μhat t =
      (ω : ℂ) * F a - (Real.sinh (ω * a) : ℂ) * F1 0 -
        ((ω * Real.cosh (ω * a) : ℝ) : ℂ) * F 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hWp_d
      (((Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.sub continuous_id)))).mul
          hμhat_cont).intervalIntegrable _ _)
    rw [h]; dsimp only [Wp]; simp [sub_self, sub_zero]; ring
  have hIm : ∫ t in (-a)..(0 : ℝ), (Real.sinh (ω * (a + t)) : ℂ) * μhat t =
      (Real.sinh (ω * a) : ℂ) * F1 0 - ((ω * Real.cosh (ω * a) : ℝ) : ℂ) * F 0 +
        (ω : ℂ) * F (-a) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hWm_d
      (((Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp (continuous_const.mul (continuous_const.add continuous_id)))).mul
          hμhat_cont).intervalIntegrable _ _)
    rw [h]; dsimp only [Wm]; simp [add_zero]
  have hItot : ∫ t in (-a)..a, (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t =
      (ω : ℂ) * (F a + F (-a)) - ((2 * ω * Real.cosh (ω * a) : ℝ) : ℂ) * F 0 := by
    have hc : Continuous (fun t : ℝ ↦ (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t) :=
      (Complex.continuous_ofReal.comp
        (Real.continuous_sinh.comp
          (continuous_const.mul (continuous_const.sub continuous_abs)))).mul hμhat_cont
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-a) 0)
      (hc.intervalIntegrable 0 a)]
    have he1 : ∫ t in (-a)..(0 : ℝ), (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t =
        ∫ t in (-a)..(0 : ℝ), (Real.sinh (ω * (a + t)) : ℂ) * μhat t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        rw [abs_of_nonpos ht.2, sub_neg_eq_add]
    have he2 : ∫ t in (0 : ℝ)..a, (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t =
        ∫ t in (0 : ℝ)..a, (Real.sinh (ω * (a - t)) : ℂ) * μhat t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le ha.le] at ht; rw [abs_of_nonneg ht.1]
    rw [he1, he2, hIm, hIp]; push_cast; ring
  have hker_id : ∀ t : ℝ,
      Real.exp (-ω * |t|) / (2 * ω) -
        Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) =
      Real.sinh (ω * (a - |t|)) / (2 * ω * Real.cosh (ω * a)) := by
    intro t
    have hnum : Real.exp (-ω * |t|) * Real.cosh (ω * a) - Real.exp (-ω * a) * Real.cosh (ω * |t|) =
        Real.sinh (ω * (a - |t|)) := by
      rw [Real.cosh_eq, Real.cosh_eq, Real.sinh_eq]
      have h1 : Real.exp (-ω * |t|) * Real.exp (ω * a) = Real.exp (ω * (a - |t|)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-ω * |t|) * Real.exp (-(ω * a)) =
          Real.exp (-ω * a) * Real.exp (-(ω * |t|)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-ω * a) * Real.exp (ω * |t|) = Real.exp (-(ω * (a - |t|))) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hnum' : Real.exp (-(ω * |t|)) * Real.cosh (ω * a) -
        Real.exp (-(ω * a)) * Real.cosh (ω * |t|) = Real.sinh (ω * (a - |t|)) := by
      simpa only [neg_mul] using hnum
    field_simp [hω.ne', hcosh_pos.ne']
    linarith
  have hden : ((2 * ω * Real.cosh (ω * a) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * ω * Real.cosh (ω * a)).ne'
  have hF0 : F 0 = (F a + F (-a)) / ((2 * Real.cosh (ω * a) : ℝ) : ℂ) -
      ∫ t in (-a)..a,
        (((Real.sinh (ω * (a - |t|)) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) * μhat t := by
    have hdiv : (∫ t in (-a)..a, (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t) /
        ((2 * ω * Real.cosh (ω * a) : ℝ) : ℂ) =
        (F a + F (-a)) / ((2 * Real.cosh (ω * a) : ℝ) : ℂ) - F 0 := by
      rw [hItot, sub_div, mul_div_cancel_left₀ _ hden]
      congr 1
      have hωc : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
      have hcc : ((2 * Real.cosh (ω * a) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.cosh (ω * a)).ne'
      rw [show ((2 * ω * Real.cosh (ω * a) : ℝ) : ℂ) = (ω : ℂ) * ((2 * Real.cosh (ω * a) : ℝ) : ℂ)
        by push_cast; ring, mul_div_mul_left _ _ hωc]
    have hint_div : (∫ t in (-a)..a, (Real.sinh (ω * (a - |t|)) : ℂ) * μhat t) /
        ((2 * ω * Real.cosh (ω * a) : ℝ) : ℂ) =
        ∫ t in (-a)..a,
          (((Real.sinh (ω * (a - |t|)) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) * μhat t := by
      rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Complex.ofReal_div, div_eq_inv_mul]; ring
    rw [hint_div] at hdiv
    have hadd := eq_add_of_sub_eq hdiv.symm
    exact eq_sub_of_add_eq (by rw [add_comm]; exact hadd.symm)
  change F 0 = smoothCoeff u η a m + potCoeff u η a m
  rw [hF0]
  unfold smoothCoeff potCoeff
  dsimp only [F, μhat]
  have hsub_int : (∫ t in (-a)..a,
      (((Real.exp (-ω * |t|) / (2 * ω) : ℝ) : ℂ)) *
        fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)) -
      (∫ t in (-a)..a,
        (((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
          fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)) =
      ∫ t in (-a)..a,
        (((Real.sinh (ω * (a - |t|)) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
          fourierMode (fun x ↦ vLap u η a x t) (m : ℤ) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← sub_mul, ← Complex.ofReal_sub, hker_id t]
    · exact ((Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).div_const _)).mul
          hμhat_cont).intervalIntegrable _ _
    · exact ((Complex.continuous_ofReal.comp
        ((continuous_const.mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_abs))).div_const _)).mul
          hμhat_cont).intervalIntegrable _ _
  rw [← hsub_int]; ring

private lemma norm_smoothCoeff_le {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a r₀ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8) (hr₀ : 0 < r₀)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ))
    {m : ℕ} (hm : 1 ≤ m) :
    ‖smoothCoeff u η a m‖ ≤ (2 + 11 / a) * M * Real.exp (-2 * Real.pi * a * (m : ℝ)) := by
  have ha : 0 < a := by linarith
  obtain ⟨_, _, hvXXC, _, hvYYC⟩ := continuous_vFixed_family hu η a
  set ω : ℝ := 2 * Real.pi * (m : ℝ)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hω_ge : 2 * Real.pi ≤ ω := by dsimp [ω]; nlinarith [Real.pi_pos]
  have hcosh_ge : Real.exp (ω * a) ≤ 2 * Real.cosh (ω * a) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-(ω * a))]
  have h2cosh_pos : 0 < 2 * Real.cosh (ω * a) := by positivity
  have h1 : ‖(fourierMode (fun x ↦ vFixed u η a x a) (m : ℤ) +
      fourierMode (fun x ↦ vFixed u η a x (-a)) (m : ℤ)) / ((2 * Real.cosh (ω * a) : ℝ) : ℂ)‖ ≤
      2 * M * Real.exp (-ω * a) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h2cosh_pos.le]
    have hv_a : ∀ x ∈ Icc (0 : ℝ) 1, |vFixed u η a x a| ≤ M := fun x hx ↦ by
      rw [← mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [abs_of_pos ha]; linarith)]
      obtain ⟨h0, h1⟩ := mollify2D_nonneg_le hu hnn hle hη x a
      rwa [abs_of_nonneg h0]
    have hv_na : ∀ x ∈ Icc (0 : ℝ) 1, |vFixed u η a x (-a)| ≤ M := fun x hx ↦ by
      rw [← mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [abs_neg, abs_of_pos ha]; linarith)]
      obtain ⟨h0, h1⟩ := mollify2D_nonneg_le hu hnn hle hη x (-a)
      rwa [abs_of_nonneg h0]
    have hnum : ‖fourierMode (fun x ↦ vFixed u η a x a) (m : ℤ) +
        fourierMode (fun x ↦ vFixed u η a x (-a)) (m : ℤ)‖ ≤ 2 * M := by
      calc _ ≤ ‖fourierMode (fun x ↦ vFixed u η a x a) (m : ℤ)‖ +
              ‖fourierMode (fun x ↦ vFixed u η a x (-a)) (m : ℤ)‖ := norm_add_le _ _
        _ ≤ M + M := add_le_add (norm_fourierMode_le hv_a _) (norm_fourierMode_le hv_na _)
        _ = 2 * M := by ring
    calc _ ≤ (2 * M) / (2 * Real.cosh (ω * a)) := div_le_div_of_nonneg_right hnum h2cosh_pos.le
      _ ≤ (2 * M) / Real.exp (ω * a) :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hcosh_ge
      _ = 2 * M * Real.exp (-ω * a) := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]
  have h2 : ‖∫ t in (-a)..a,
      (((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
        fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)‖ ≤
      (11 / a) * M * Real.exp (-ω * a) := by
    have hLap_cont : Continuous (Function.uncurry (vLap u η a)) := hvXXC.add hvYYC
    have hI_cont : Continuous (fun t ↦ ∫ s in (0 : ℝ)..1, vLap u η a s t) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) (f := fun t s ↦ vLap u η a s t)
        (hLap_cont.comp (continuous_snd.prodMk continuous_fst)) 0 1
    have hpt : ∀ t ∈ Icc (-a) a,
        ‖(((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
          fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)‖ ≤
        (Real.exp (-ω * a) / (2 * ω)) * ∫ s in (0 : ℝ)..1, vLap u η a s t := by
      intro t ht
      have htb : |t| ≤ a := abs_le.mpr ht
      have hcr : Real.cosh (ω * |t|) ≤ Real.cosh (ω * a) := by
        rw [Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hω.le (abs_nonneg t)),
          abs_of_nonneg (mul_nonneg hω.le ha.le)]
        exact mul_le_mul_of_nonneg_left htb hω.le
      have hcoeff_nn : 0 ≤ Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) :=
        by positivity
      have hcoeff_le : Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) ≤
          Real.exp (-ω * a) / (2 * ω) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left hcr
          (by positivity : (0 : ℝ) ≤ Real.exp (-ω * a) * (2 * ω))
        linarith
      have hμ_le : ‖fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)‖ ≤
          ∫ s in (0 : ℝ)..1, vLap u η a s t := by
        unfold fourierMode
        refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hexp : ‖Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (s : ℂ))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (s : ℂ) =
            ((-2 * Real.pi * (m : ℝ) * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hexp, one_mul, abs_of_nonneg
          (vLap_nonneg hu hM hnn hle hη hη1 hηa hr₀ hsub hs (htb.trans (by linarith)))]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nn]
      exact mul_le_mul hcoeff_le hμ_le (norm_nonneg _) (by positivity)
    have hμhat_cont : Continuous (fun t ↦ fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (p.2 : ℂ))).mul
            (Complex.continuous_ofReal.comp
              (hLap_cont.comp (continuous_snd.prodMk continuous_fst)))) 0 1
    have hc_int : Continuous (fun t : ℝ ↦
        (((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
          fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)) :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.mul
          (Real.continuous_cosh.comp (continuous_const.mul continuous_abs))).div_const _)).mul
        hμhat_cont
    have hmass := vLap_mass_le hu hper hM hnn hle hη hη1 hηa hr₀ hsub
    have h2ω_ge : 12 ≤ 2 * ω := by linarith [Real.pi_gt_three]
    calc ‖∫ t in (-a)..a,
            (((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
              fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)‖
        ≤ ∫ t in (-a)..a,
            ‖(((Real.exp (-ω * a) * Real.cosh (ω * |t|) / (2 * ω * Real.cosh (ω * a)) : ℝ) : ℂ)) *
              fourierMode (fun x ↦ vLap u η a x t) (m : ℤ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ t in (-a)..a,
            (Real.exp (-ω * a) / (2 * ω)) * ∫ s in (0 : ℝ)..1, vLap u η a s t :=
          intervalIntegral.integral_mono_on (by linarith)
            (hc_int.norm.intervalIntegrable _ _)
            ((continuous_const.mul hI_cont).intervalIntegrable _ _) hpt
      _ = (Real.exp (-ω * a) / (2 * ω)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, vLap u η a s t :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (Real.exp (-ω * a) / (2 * ω)) * (128 * M / a) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ (Real.exp (-ω * a) / 12) * (128 * M / a) := by
          gcongr
      _ ≤ (11 / a) * M * Real.exp (-ω * a) := by
          have : 0 ≤ M / a * Real.exp (-ω * a) := by positivity
          have heq1 : (Real.exp (-ω * a) / 12) * (128 * M / a) =
              (32 / 3 : ℝ) * (M / a * Real.exp (-ω * a)) := by ring
          have heq2 : (11 / a) * M * Real.exp (-ω * a) =
              11 * (M / a * Real.exp (-ω * a)) := by ring
          rw [heq1, heq2]; linarith
  have hωa : -ω * a = -2 * Real.pi * a * (m : ℝ) := by dsimp [ω]; ring
  calc ‖smoothCoeff u η a m‖
      ≤ 2 * M * Real.exp (-ω * a) + (11 / a) * M * Real.exp (-ω * a) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = (2 + 11 / a) * M * Real.exp (-2 * Real.pi * a * (m : ℝ)) := by rw [hωa]; ring

/-! ### 5. Log-Kernel Series, Potential Identification, and Smooth Birkhoff Bound -/

private lemma potSeries_hasSum {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    {η a ρ : ℝ} (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (x : ℝ) :
    HasSum
      (fun n : ℕ ↦ 2 * ρ ^ (n + 1) *
        (potCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re)
      ((1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖) := by
  obtain ⟨_, _, hvXXC, _, hvYYC⟩ := continuous_vFixed_family hu η a
  have hLapC : Continuous (Function.uncurry (vLap u η a)) := by
    have : Function.uncurry (vLap u η a) =
        fun p ↦ vFixedXX u η a p.1 p.2 + vFixedYY u η a p.1 p.2 := by
      ext p; exact vLap_def u η a p.1 p.2
    rw [this]; exact hvXXC.add hvYYC
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := -a) (b := a)) |>.exists_bound_of_continuousOn hLapC.continuousOn
  have hB_nn : 0 ≤ B := by
    have h0 := hB (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨by linarith, ha.le⟩⟩
    exact (norm_nonneg _).trans h0
  have hterm : ∀ n : ℕ,
      2 * ρ ^ (n + 1) *
        (potCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re =
      (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          (-((ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1) / ((n : ℝ) + 1) *
            Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s)))) := by
    intro n
    set m : ℕ := n + 1
    set ω : ℝ := 2 * Real.pi * (m : ℝ)
    have hω_pos : 0 < ω := by dsimp [ω, m]; positivity
    have hinner : ∀ t : ℝ,
        (fourierMode (fun s ↦ vLap u η a s t) (m : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x : ℂ))).re =
        ∫ s in (0 : ℝ)..1, vLap u η a s t * Real.cos (2 * Real.pi * (m : ℝ) * (x - s)) := by
      intro t
      unfold fourierMode
      rw [← intervalIntegral.integral_mul_const]
      have hc : Continuous (fun s : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (s : ℂ)) *
            (vLap u η a s t : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x : ℂ))) :=
        ((by fun_prop : Continuous fun s : ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (s : ℂ))).mul
          (Complex.continuous_ofReal.comp
            (hLapC.comp (continuous_id.prodMk continuous_const)))).mul continuous_const
      rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
        (hc.intervalIntegrable 0 1)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Complex.reCLM_apply]
      have hmul : Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (s : ℂ)) *
          (vLap u η a s t : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x : ℂ)) =
          (vLap u η a s t : ℂ) *
            Complex.exp (((2 * Real.pi * (m : ℝ) * (x - s) : ℝ) : ℂ) * Complex.I) := by
        rw [mul_right_comm, ← Complex.exp_add, mul_comm]
        congr 1; congr 1; push_cast; ring
      rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    unfold potCoeff
    rw [neg_mul, Complex.neg_re, ← intervalIntegral.integral_mul_const]
    have hμhat_c : Continuous (fun t : ℝ ↦ fourierMode (fun s ↦ vLap u η a s t) (m : ℤ)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (p.2 : ℂ))).mul
          (Complex.continuous_ofReal.comp
            (hLapC.comp (continuous_snd.prodMk continuous_fst)))) 0 1
    have houter_c : Continuous (fun t : ℝ ↦
        ((Real.exp (-ω * |t|) / (2 * ω) : ℝ) : ℂ) *
          fourierMode (fun s ↦ vLap u η a s t) (m : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℝ) * (x : ℂ))) :=
      ((Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).div_const _)).mul
          hμhat_c).mul continuous_const
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm
      (houter_c.intervalIntegrable (-a) a)]
    rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.reCLM_apply, mul_assoc, Complex.re_ofReal_mul, hinner t,
      ← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hexp_pow : (ρ * Real.exp (-2 * Real.pi * |t|)) ^ m =
        ρ ^ m * Real.exp (-ω * |t|) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; dsimp [ω]; ring
    rw [hexp_pow]
    have hm_cast : ((n : ℝ) + 1) = (m : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_cast]
    dsimp only [ω]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [hpi, hm_ne]
  simp_rw [hterm]
  refine (HasSum.mul_left (1 / (2 * Real.pi)) ?_)
  have hr_lt : ∀ t : ℝ, ρ * Real.exp (-2 * Real.pi * |t|) < 1 := fun t ↦ by
    have he : Real.exp (-2 * Real.pi * |t|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t])
    nlinarith
  have hinner_sum : ∀ t ∈ Icc (-a) a,
      HasSum (fun n : ℕ ↦ ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          (-((ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1) / ((n : ℝ) + 1) *
            Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s)))))
        (∫ s in (0 : ℝ)..1, vLap u η a s t *
          Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖) := by
    intro t ht
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ ↦ B * ρ ^ (n + 1)) ?_ ?_ ?_ intervalIntegrable_const ?_
    · intro n
      exact ((hLapC.comp (continuous_id.prodMk continuous_const)).mul
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).neg).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_div]
      have hBst : |vLap u η a s t| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (s, t) ⟨⟨hs.1.le, hs.2⟩, ht⟩
      have hre_le : ρ * Real.exp (-2 * Real.pi * |t|) ≤ ρ :=
        mul_le_of_le_one_right hρ0.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t]))
      have hpow_le : |(ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1)| ≤ ρ ^ (n + 1) := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hre_le _
      have hden_ge : (1 : ℝ) ≤ |(n : ℝ) + 1| := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hfrac : |(ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1)| / |(n : ℝ) + 1| ≤
          ρ ^ (n + 1) := by
        calc _ ≤ ρ ^ (n + 1) / 1 := div_le_div₀ (by positivity) hpow_le zero_lt_one hden_ge
          _ = ρ ^ (n + 1) := div_one _
      have hcos : |Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s))| ≤ 1 :=
        Real.abs_cos_le_one _
      calc |vLap u η a s t| *
              (|(ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1)| / |(n : ℝ) + 1| *
                |Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s))|)
          ≤ B * (ρ ^ (n + 1) * 1) :=
            mul_le_mul hBst (mul_le_mul hfrac hcos (abs_nonneg _) (by positivity))
              (by positivity) hB_nn
        _ = B * ρ ^ (n + 1) := by ring
    · refine Filter.Eventually.of_forall fun _ _ ↦ ?_
      exact ((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective Nat.succ_injective).mul_left B
    · refine Filter.Eventually.of_forall fun s _ ↦ ?_
      exact (log_norm_exp_sub_eq_tsum (by positivity) (hr_lt t) (x - s)).mul_left _
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n _ ↦ B * ρ ^ (n + 1)) ?_ ?_ ?_ intervalIntegrable_const ?_
  · intro n
    refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t s ↦ vLap u η a s t *
        (-((ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1) / ((n : ℝ) + 1) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s))))) ?_ 0 1).aestronglyMeasurable
    have h1 : Continuous (fun p : ℝ × ℝ ↦ vLap u η a p.2 p.1) :=
      hLapC.comp (continuous_snd.prodMk continuous_fst)
    have h2 : Continuous (fun p : ℝ × ℝ ↦
        -((ρ * Real.exp (-2 * Real.pi * |p.1|)) ^ (n + 1) / ((n : ℝ) + 1) *
          Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - p.2)))) := by fun_prop
    exact h1.mul h2
  · intro n
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    have hbd : ∀ s ∈ uIoc (0 : ℝ) 1,
        ‖vLap u η a s t *
          (-((ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1) / ((n : ℝ) + 1) *
            Real.cos (2 * Real.pi * ((n + 1 : ℕ) : ℝ) * (x - s))))‖ ≤ B * ρ ^ (n + 1) := by
      intro s hs
      rw [uIoc_of_le zero_le_one] at hs
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_div]
      have hBst : |vLap u η a s t| ≤ B := by
        simpa [Real.norm_eq_abs] using hB (s, t) ⟨⟨hs.1.le, hs.2⟩, ⟨ht.1.le, ht.2⟩⟩
      have hre_le : ρ * Real.exp (-2 * Real.pi * |t|) ≤ ρ :=
        mul_le_of_le_one_right hρ0.le
          (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg t]))
      have hpow_le : |(ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1)| ≤ ρ ^ (n + 1) := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by positivity) hre_le _
      have hden_ge : (1 : ℝ) ≤ |(n : ℝ) + 1| := by
        rw [abs_of_nonneg (by positivity)]; linarith
      have hfrac : |(ρ * Real.exp (-2 * Real.pi * |t|)) ^ (n + 1)| / |(n : ℝ) + 1| ≤
          ρ ^ (n + 1) := by
        calc _ ≤ ρ ^ (n + 1) / 1 := div_le_div₀ (by positivity) hpow_le zero_lt_one hden_ge
          _ = ρ ^ (n + 1) := div_one _
      calc _ ≤ B * (ρ ^ (n + 1) * 1) :=
            mul_le_mul hBst (mul_le_mul hfrac (Real.abs_cos_le_one _) (abs_nonneg _)
              (by positivity)) (by positivity) hB_nn
        _ = B * ρ ^ (n + 1) := by ring
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  · refine Filter.Eventually.of_forall fun _ _ ↦ ?_
    exact ((summable_geometric_of_lt_one hρ0.le hρ1).comp_injective Nat.succ_injective).mul_left B
  · refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le (by linarith)] at ht
    exact hinner_sum t ⟨ht.1.le, ht.2⟩

private noncomputable def smoothPart (u : ℝ → ℝ → ℝ) (η a ρ x : ℝ) : ℝ :=
  ∑' n : ℕ, 2 * ρ ^ (n + 1) *
    (smoothCoeff u η a (n + 1) *
      Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re

private lemma smoothPart_props {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a r₀ ρ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8) (hr₀ : 0 < r₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ)) :
    Continuous (smoothPart u η a ρ) ∧
    (∀ x, smoothPart u η a ρ (x + 1) = smoothPart u η a ρ x) ∧
    (∀ (β : ℝ) (a₀ : ℤ) (b : ℕ), 2 ≤ b → Nat.Coprime a₀.natAbs b →
      |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2) →
      ∀ x, |(1 / (b : ℝ)) * ∑ j ∈ Finset.range b, smoothPart u η a ρ (x + (j : ℝ) * β)| ≤
        (2 + 16 / a) * M / (a ^ 2 * (b : ℝ))) := by
  have ha : 0 < a := by linarith
  set C : ℝ := (2 + 11 / a) * M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoeff : ∀ n : ℕ, ‖smoothCoeff u η a (n + 1)‖ ≤
      C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ)) := fun n ↦
    norm_smoothCoeff_le hu hper hM hnn hle hη hη1 hηa hr₀ hsub (Nat.succ_pos n)
  have hdom : ∀ n : ℕ, ∀ x : ℝ,
      ‖2 * ρ ^ (n + 1) *
        (smoothCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re‖ ≤
      2 * C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ)) := by
    intro n x
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hρ0 _)]
    have hre : |(smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re| ≤
        ‖smoothCoeff u η a (n + 1)‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hρp : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    calc 2 * ρ ^ (n + 1) *
          |(smoothCoeff u η a (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re|
        ≤ 2 * 1 * (C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρp two_pos.le) (hre.trans (hcoeff n))
            (abs_nonneg _) (by positivity)
      _ = 2 * C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ)) := by ring
  have hsum_exp : Summable
      (fun n : ℕ ↦ 2 * C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) := by
    have hr : Real.exp (-2 * Real.pi * a) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    have hg := (summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective
      Nat.succ_injective
    refine (hg.mul_left (2 * C)).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Real.exp_nat_mul]; congr 2; ring
  have hcont : Continuous (smoothPart u η a ρ) := by
    refine continuous_tsum (fun n ↦ by fun_prop) hsum_exp fun n x ↦ hdom n x
  have hperS : ∀ x, smoothPart u η a ρ (x + 1) = smoothPart u η a ρ x := fun x ↦ by
    unfold smoothPart
    congr 1; ext n; congr 2
    rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, Complex.exp_add]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ)) = 1 := by
      rw [show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) =
        (((n + 1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1, mul_one]
  refine ⟨hcont, hperS, fun β a₀ b hb hcop happrox x ↦ ?_⟩
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hsumm : ∀ y : ℝ, Summable (fun n : ℕ ↦ 2 * ρ ^ (n + 1) *
      (smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (y : ℂ))).re) := fun y ↦
    Summable.of_norm_bounded hsum_exp fun n ↦ hdom n y
  have havg_eq : (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, smoothPart u η a ρ (x + (j : ℝ) * β) =
      ∑' n : ℕ, 2 * ρ ^ (n + 1) *
        (smoothCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ)) *
          ((1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ)))).re := by
    unfold smoothPart
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsumm _, ← tsum_mul_left]
    congr 1; ext n
    have hsum_re : (1 / (b : ℝ)) * ∑ j ∈ Finset.range b, 2 * ρ ^ (n + 1) *
        (smoothCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) *
            ((x + (j : ℝ) * β : ℝ) : ℂ))).re =
        2 * ρ ^ (n + 1) * ((1 / (b : ℝ)) * ∑ j ∈ Finset.range b,
          (smoothCoeff u η a (n + 1) *
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) *
              ((x + (j : ℝ) * β : ℝ) : ℂ))).re) := by
      rw [← Finset.mul_sum]; ring
    rw [hsum_re]; congr 1
    rw [← Complex.re_sum, ← Complex.re_ofReal_mul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
    have hexp : 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * ((j : ℝ) * (β : ℂ)) =
        2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ) := by ring
    rw [hexp]; ring
  rw [havg_eq]
  obtain ⟨hsum_w, htsum_w⟩ := tsum_succ_mul_exp_neg_le (α := 2 * Real.pi * a) (by positivity)
  have hterm_b : ∀ n : ℕ,
      ‖2 * ρ ^ (n + 1) *
        (smoothCoeff u η a (n + 1) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ)) *
          ((1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
            Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ)))).re‖ ≤
      (8 * Real.pi * C / (b : ℝ)) *
        (((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * Real.pi * a) * ((n + 1 : ℕ) : ℝ))) := by
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hρ0 _)]
    have hre : |(smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ)) *
        ((1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ)))).re| ≤
        ‖smoothCoeff u η a (n + 1)‖ *
        ‖(1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ))‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, norm_mul, show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hdir := norm_dirichlet_avg_le hb hcop happrox (Nat.succ_pos n)
    have hρp : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hprod : ‖smoothCoeff u η a (n + 1)‖ *
        ‖(1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ))‖ ≤
        (C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) *
          (4 * Real.pi * ((n + 1 : ℕ) : ℝ) / (b : ℝ)) :=
      mul_le_mul (hcoeff n) hdir (norm_nonneg _) (by positivity)
    calc 2 * ρ ^ (n + 1) * _
        ≤ 2 * 1 * ((C * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) *
            (4 * Real.pi * ((n + 1 : ℕ) : ℝ) / (b : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρp two_pos.le) (hre.trans hprod)
            (abs_nonneg _) (by positivity)
      _ = (8 * Real.pi * C / (b : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * Real.pi * a) * ((n + 1 : ℕ) : ℝ))) := by
          rw [show -(2 * Real.pi * a) * ((n + 1 : ℕ) : ℝ) =
            -2 * Real.pi * a * ((n + 1 : ℕ) : ℝ) by ring]
          ring
  have hle_sum : |∑' n : ℕ, 2 * ρ ^ (n + 1) *
      (smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ)) *
        ((1 / (b : ℂ)) * ∑ j ∈ Finset.range b,
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (j : ℝ) * (β : ℂ)))).re| ≤
      (8 * Real.pi * C / (b : ℝ)) * (1 / (2 * Real.pi * a) ^ 2) := by
    calc |∑' n : ℕ, _|
        ≤ ∑' n : ℕ, ‖_‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            hterm_b (hsum_w.mul_left _))
      _ ≤ ∑' n : ℕ, (8 * Real.pi * C / (b : ℝ)) *
            (((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * Real.pi * a) * ((n + 1 : ℕ) : ℝ))) :=
          Summable.tsum_le_tsum hterm_b
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_b (hsum_w.mul_left _))
            (hsum_w.mul_left _)
      _ = (8 * Real.pi * C / (b : ℝ)) *
            ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * Real.exp (-(2 * Real.pi * a) * ((n + 1 : ℕ) : ℝ)) :=
          tsum_mul_left
      _ ≤ (8 * Real.pi * C / (b : ℝ)) * (1 / (2 * Real.pi * a) ^ 2) :=
          mul_le_mul_of_nonneg_left htsum_w (by positivity)
  refine hle_sum.trans ?_
  have hpi3 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hsimp : (8 * Real.pi * C / (b : ℝ)) * (1 / (2 * Real.pi * a) ^ 2) =
      (2 / Real.pi) * (C / (a ^ 2 * (b : ℝ))) := by
    field_simp [Real.pi_pos.ne', ha.ne', hb_pos.ne']; ring
  rw [hsimp]
  have h2pi_le1 : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi3
  have hC_le : C ≤ (2 + 16 / a) * M := by
    dsimp only [C]
    have : 11 / a ≤ 16 / a := by gcongr; norm_num
    nlinarith
  calc (2 / Real.pi) * (C / (a ^ 2 * (b : ℝ)))
      ≤ 1 * (C / (a ^ 2 * (b : ℝ))) := mul_le_mul_of_nonneg_right h2pi_le1 (by positivity)
    _ ≤ (2 + 16 / a) * M / (a ^ 2 * (b : ℝ)) := by
        rw [one_mul]; exact div_le_div_of_nonneg_right hC_le (by positivity)

private lemma fourier_vFixed_zero_hasSum {u : ℝ → ℝ → ℝ} (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M : ℝ} (hM : 0 ≤ M) (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    {η a : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hηa : η ≤ a / 8) :
    Summable (fun n : ℕ ↦ ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) ∧
    ∀ x : ℝ, HasSum
      (fun n : ℕ ↦ 2 *
        (fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re)
      (mollify2D u η x 0 - ∫ s in (0 : ℝ)..1, mollify2D u η s 0) := by
  have ha : 0 < a := by linarith
  have hmoll_cont : Continuous (fun x ↦ (mollify2D u η x 0 : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    obtain ⟨hvC, _, _, _, _⟩ := continuous_vFixed_family hu η a
    rw [continuous_iff_continuousAt]
    intro x
    have hper_int : ∀ (k : ℤ) (y : ℝ), mollify2D u η (y + (k : ℝ)) 0 = mollify2D u η y 0 := by
      intro k
      induction k using Int.induction_on with
      | zero => intro y; simp
      | succ n ih =>
        intro y
        rw [show y + ((n + 1 : ℤ) : ℝ) = (y + ((n : ℤ) : ℝ)) + 1 by push_cast; ring,
          mollify2D_periodic hper, ih]
      | pred n ih =>
        intro y
        have h := ih (y - 1)
        rw [show y - 1 + ((-n : ℤ) : ℝ) = y + ((-n - 1 : ℤ) : ℝ) by push_cast; ring] at h
        have h1 := mollify2D_periodic hper η (y - 1) 0
        rw [sub_add_cancel] at h1
        exact h.trans h1.symm
    set k : ℤ := ⌊x⌋
    have hev : (fun y ↦ mollify2D u η y 0) =ᶠ[𝓝 x] fun y ↦ vFixed u η a (y - (k : ℝ)) 0 := by
      filter_upwards [Ioo_mem_nhds (by linarith [Int.floor_le x] : (k : ℝ) - 1 < x)
        (by linarith [Int.lt_floor_add_one x] : x < (k : ℝ) + 2)] with y hy
      have hy0 : y - (k : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hsh := hper_int k (y - (k : ℝ))
      rw [sub_add_cancel] at hsh
      rw [hsh, mollify2D_eq_fixed hu hη hη1 hηa hy0 (by rw [abs_zero]; positivity)]
    exact ContinuousAt.congr
      ((hvC.comp ((continuous_id.sub continuous_const).prodMk continuous_const)).continuousAt)
      hev.symm
  have hmoll_per : Function.Periodic (fun x ↦ (mollify2D u η x 0 : ℂ)) 1 := fun x ↦ by
    simp [mollify2D_periodic hper]
  let F : C(UnitAddCircle, ℂ) := ⟨hmoll_per.lift, continuous_coinduced_dom.mpr hmoll_cont⟩
  have hcoeff_eq : ∀ k : ℤ, fourierCoeff F k = fourierMode (fun x ↦ vFixed u η a x 0) k := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral F k 0, one_div_one, one_smul, zero_add]
    unfold fourierMode
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hfx : F (x : UnitAddCircle) = (vFixed u η a x 0 : ℂ) := by
      change hmoll_per.lift (x : UnitAddCircle) = (vFixed u η a x 0 : ℂ)
      rw [Function.Periodic.lift_coe]
      congr 1
      exact mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hx.1], by linarith [hx.2]⟩
        (by rw [abs_zero]; positivity)
    rw [smul_eq_mul, hfx, fourier_coe_apply]
    congr 2; push_cast; ring
  set Cxx : ℝ := 5 * ((27 * η⁻¹ ^ 3) * (3 * a * (2 * η⁻¹ * M)))
  have hCxx : 0 ≤ Cxx := by dsimp [Cxx]; positivity
  have hdecay : ∀ k : ℤ, k ≠ 0 →
      ‖fourierMode (fun x ↦ vFixed u η a x 0) k‖ ≤ Cxx / ((2 * Real.pi * (k : ℝ)) ^ 2) := by
    intro k hk
    have hxx := fourierMode_vFixedXX hu hper hM hnn hle hη hη1 hηa (t := 0)
      (by rw [abs_zero]; positivity) k
    have hpos : 0 < (2 * Real.pi * (k : ℝ)) ^ 2 := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      positivity
    have hnorm := congrArg norm hxx
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
    have hle_xx : ‖fourierMode (fun x ↦ vFixedXX u η a x 0) k‖ ≤ Cxx :=
      norm_fourierMode_le (fun x _ ↦ abs_vFixedXX_le hu hM hnn hle hη ha x 0) k
    rw [le_div_iff₀' hpos]
    linarith
  have hsum_nat : Summable
      (fun n : ℕ ↦ ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) := by
    have hsq : Summable (fun n : ℕ ↦ Cxx / (4 * Real.pi ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsq
    have h := hdecay ((n + 1 : ℕ) : ℤ) (by omega)
    refine h.trans_eq ?_
    push_cast; field_simp [Real.pi_pos.ne']; ring
  have hsum_int : Summable (fourierCoeff F) := by
    refine Summable.of_norm ?_
    rw [summable_int_iff_summable_nat_and_neg]
    have hpos : Summable (fun n : ℕ ↦ ‖fourierCoeff F (n : ℤ)‖) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_nat.congr fun n ↦ by rw [hcoeff_eq]
    have hneg : Summable (fun n : ℕ ↦ ‖fourierCoeff F (-(n : ℤ))‖) := by
      rw [← summable_nat_add_iff 1]
      exact hsum_nat.congr fun n ↦ by
        rw [hcoeff_eq, fourierMode_neg, Complex.norm_conj]
    exact ⟨hpos, hneg⟩
  refine ⟨hsum_nat, fun x ↦ ?_⟩
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_int (x : UnitAddCircle)
  have hpt_re := Complex.reCLM.hasSum hpt
  have hFval : (F (x : UnitAddCircle)).re = mollify2D u η x 0 := by
    change (hmoll_per.lift (x : UnitAddCircle)).re = mollify2D u η x 0
    rw [Function.Periodic.lift_coe, Complex.ofReal_re]
  rw [Complex.reCLM_apply, hFval] at hpt_re
  let term : ℤ → ℝ := fun k ↦ (fourierCoeff F k • fourier k (x : UnitAddCircle)).re
  have hterm_even : Function.Even term := by
    intro k
    dsimp only [term]
    rw [smul_eq_mul, smul_eq_mul, hcoeff_eq, hcoeff_eq, fourierMode_neg, fourier_coe_apply,
      fourier_coe_apply]
    have hconj : starRingEnd ℂ (fourierMode (fun x ↦ vFixed u η a x 0) k) *
        Complex.exp (2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ) / (1 : ℝ)) =
        starRingEnd ℂ (fourierMode (fun x ↦ vFixed u η a x 0) k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) / (1 : ℝ))) := by
      rw [map_mul, ← Complex.exp_conj]
      congr 2; simp [Complex.conj_I, map_ofNat]
    rw [hconj, Complex.conj_re]
  have htsum_eq : mollify2D u η x 0 = term 0 + 2 * ∑' n : ℕ+, term (n : ℤ) := by
    rw [← hpt_re.tsum_eq]
    simpa [term, nsmul_eq_mul] using
      tsum_int_eq_zero_add_two_mul_tsum_pnat hterm_even hpt_re.summable
  have hterm0 : term 0 = ∫ s in (0 : ℝ)..1, mollify2D u η s 0 := by
    dsimp only [term]
    rw [hcoeff_eq, smul_eq_mul, fourier_zero, mul_one]
    unfold fourierMode
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm]
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [Complex.reCLM_apply, Complex.ofReal_re]
      exact (mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hs.1], by linarith [hs.2]⟩
        (by rw [abs_zero]; positivity)).symm
    · obtain ⟨hvC, _, _, _, _⟩ := continuous_vFixed_family hu η a
      exact (Complex.continuous_ofReal.comp
        (hvC.comp (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1
  have hsumm_pnat : Summable (fun n : ℕ ↦ 2 *
      (fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re) := by
    refine Summable.of_norm_bounded (hsum_nat.mul_left 2) fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) two_pos.le
    rw [norm_mul, show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ) =
      ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine hsumm_pnat.hasSum_iff.mpr ?_
  have hpnat_eq : ∑' n : ℕ+, term (n : ℤ) = ∑' n : ℕ,
      (fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ term (n : ℤ))]
    congr 1; ext n
    dsimp only [term]
    rw [smul_eq_mul, hcoeff_eq, fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one, Int.cast_natCast, Complex.ofReal_natCast]
  rw [tsum_mul_left, ← hpnat_eq]
  linarith

/-- Main subharmonic Abel representation on a horizontal strip: approximates `u(x, 0) - ū`
uniformly within `δ` by a smooth `1`-periodic part `H` (with quantitative Birkhoff cancellation
along rational approximants) plus an Abel-regularized logarithmic potential with nonnegative
measure `μ` of total mass `≤ 128 M / a`. -/
theorem subharmonic_abel_representation {u : ℝ → ℝ → ℝ}
    (hu : Continuous (Function.uncurry u))
    (hper : ∀ x y, u (x + 1) y = u x y)
    {M a r₀ : ℝ} (hM : 0 < M) (ha : 0 < a) (hr₀ : 0 < r₀)
    (hnn : ∀ x y, 0 ≤ u x y) (hle : ∀ x y, u x y ≤ M)
    (hsub : ∀ x y, |y| ≤ (3 / 2 : ℝ) * a → ∀ r ∈ Ioo 0 r₀,
      u x y ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        u (x + r * Real.cos θ) (y + r * Real.sin θ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ : ℝ) (μ : ℝ → ℝ → ℝ) (H : ℝ → ℝ),
      0 < ρ ∧ ρ < 1 ∧
      Continuous (Function.uncurry μ) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ a → 0 ≤ μ s t) ∧
      (∫ t in (-a)..a, ∫ s in (0 : ℝ)..1, μ s t ≤ 128 * M / a) ∧
      Continuous H ∧
      (∀ x, H (x + 1) = H x) ∧
      (∀ x, |(u x 0 - ∫ s in (0 : ℝ)..1, u s 0) -
        (H x + (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
          μ s t * Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖)| ≤ δ) ∧
      (∀ (β : ℝ) (a₀ : ℤ) (b : ℕ), 2 ≤ b → Nat.Coprime a₀.natAbs b →
        |β - (a₀ : ℝ) / (b : ℝ)| ≤ 2 / ((b : ℝ) ^ 2) →
        ∀ x, |(1 / (b : ℝ)) * ∑ j ∈ Finset.range b, H (x + (j : ℝ) * β)| ≤
          (2 + 16 / a) * M / (a ^ 2 * (b : ℝ))) := by
  obtain ⟨η, hη, hη1, hηa, hclose⟩ := exists_mollify2D_close hu hper ha (by positivity : 0 < δ / 4)
  obtain ⟨hsum_c, hpt_v⟩ := fourier_vFixed_zero_hasSum hu hper hM.le hnn hle hη hη1 hηa
  have hsum2 : Summable
      (fun n : ℕ ↦ 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) :=
    hsum_c.mul_left 2
  -- Choose N with tail < δ / 4, then ρ ∈ (0, 1) with (1 - ρ^N) * S < δ / 4.
  have htend := hsum2.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (δ / 4) (by positivity)
  have htail : ∑' n : ℕ,
      2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + N + 1 : ℕ) : ℤ)‖ ≤ δ / 4 := by
    have hsplit := hsum2.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    have htail_eq : ∑' n : ℕ, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + N + 1 : ℕ) : ℤ)‖ =
        (∑' n : ℕ, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) -
          ∑ n ∈ Finset.range N, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖ := by
      have : (fun n : ℕ ↦ 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + N + 1 : ℕ) : ℤ)‖) =
          fun n ↦ 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + N + 1 : ℕ) : ℤ)‖ := rfl
      have hs : ∑' n : ℕ, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) (((n + N) + 1 : ℕ) : ℤ)‖ =
          (∑' n : ℕ, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) -
            ∑ n ∈ Finset.range N,
              2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖ := by
        linarith
      exact hs
    rw [htail_eq]
    have hnn_t : 0 ≤ (∑' n : ℕ, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖) -
        ∑ n ∈ Finset.range N, 2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖ := by
      rw [← htail_eq]; exact tsum_nonneg fun _ ↦ by positivity
    rw [abs_sub_comm, abs_of_nonneg hnn_t] at hdist
    exact hdist.le
  set S : ℝ := 1 + ∑ n ∈ Finset.range N,
      2 * ‖fourierMode (fun x ↦ vFixed u η a x 0) ((n + 1 : ℕ) : ℤ)‖
  have hS_pos : 0 < S :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ by positivity)
  set ε_ρ : ℝ := min (1 / 2) (δ / (4 * ((N : ℝ) + 1) * S))
  have hερ0 : 0 < ε_ρ := by dsimp [ε_ρ]; positivity
  have hερ_half : ε_ρ ≤ 1 / 2 := min_le_left _ _
  set ρ : ℝ := 1 - ε_ρ
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  obtain ⟨_, _, hvXXC, _, hvYYC⟩ := continuous_vFixed_family hu η a
  have hLapC : Continuous (Function.uncurry (vLap u η a)) := by
    have : Function.uncurry (vLap u η a) =
        fun p ↦ vFixedXX u η a p.1 p.2 + vFixedYY u η a p.1 p.2 := by
      ext p; exact vLap_def u η a p.1 p.2
    rw [this]; exact hvXXC.add hvYYC
  obtain ⟨hHC, hHper, hHbirk⟩ := smoothPart_props hu hper hM.le hnn hle hη hη1 hηa hr₀ hρ0 hρ1 hsub
  refine ⟨ρ, vLap u η a, smoothPart u η a ρ, hρ0, hρ1, hLapC,
    fun s hs t ht ↦ vLap_nonneg hu hM.le hnn hle hη hη1 hηa hr₀ hsub hs (ht.trans (by linarith)),
    vLap_mass_le hu hper hM.le hnn hle hη hη1 hηa hr₀ hsub, hHC, hHper, ?_, hHbirk⟩
  intro x
  -- Show |(mollify2D u η x 0 - ∫ mollify2D) - (smoothPart + potIntegral)| ≤ δ / 2
  have hpot := potSeries_hasSum (η := η) hu ha hρ0 hρ1 x
  have hsmooth_sum : HasSum (fun n : ℕ ↦ 2 * ρ ^ (n + 1) *
      (smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re)
      (smoothPart u η a ρ x) := by
    have hcoeff : ∀ n : ℕ, ‖smoothCoeff u η a (n + 1)‖ ≤
        (2 + 11 / a) * M * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ)) := fun n ↦
      norm_smoothCoeff_le hu hper hM.le hnn hle hη hη1 hηa hr₀ hsub (Nat.succ_pos n)
    have hsum_e : Summable (fun n : ℕ ↦
        2 * ((2 + 11 / a) * M) * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) := by
      have hr : Real.exp (-2 * Real.pi * a) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
      exact (((summable_geometric_of_lt_one (Real.exp_pos _).le hr).comp_injective
        Nat.succ_injective).mul_left (2 * ((2 + 11 / a) * M))).congr fun n ↦ by
          dsimp only [Function.comp_apply]; rw [← Real.exp_nat_mul]; congr 2; ring
    refine (Summable.of_norm_bounded hsum_e fun n ↦ ?_).hasSum
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (pow_pos hρ0 _)]
    have hre : |(smoothCoeff u η a (n + 1) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re| ≤
        ‖smoothCoeff u η a (n + 1)‖ := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    calc 2 * ρ ^ (n + 1) * _
        ≤ 2 * 1 * ((2 + 11 / a) * M * Real.exp (-2 * Real.pi * a * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0.le hρ1.le) two_pos.le)
            (hre.trans (hcoeff n)) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hcomb : HasSum (fun n : ℕ ↦ 2 * ρ ^ (n + 1) *
      (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
        Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re)
      (smoothPart u η a ρ x + (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖) := by
    refine (hsmooth_sum.add hpot).congr_fun fun n ↦ ?_
    rw [fourierMode_green_split hu hper hM.le hnn hle hη hη1 hηa (Nat.succ_pos n),
      add_mul, Complex.add_re, mul_add]
  have hdiff_sum := (hpt_v x).sub hcomb
  have habel : |(mollify2D u η x 0 - ∫ s in (0 : ℝ)..1, mollify2D u η s 0) -
      (smoothPart u η a ρ x + (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖)| ≤ δ / 2 := by
    rw [← hdiff_sum.tsum_eq]
    have hdom_d : ∀ n : ℕ,
        ‖2 * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re -
         2 * ρ ^ (n + 1) * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re‖ ≤
        (1 - ρ ^ (n + 1)) * (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖) := by
      intro n
      have hfac : 2 * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re -
         2 * ρ ^ (n + 1) * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re =
         (1 - ρ ^ (n + 1)) * (2 * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re) := by ring
      rw [hfac, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hρ0.le hρ1.le)),
        abs_mul, abs_of_pos two_pos]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans_eq ?_) two_pos.le)
        (sub_nonneg.mpr (pow_le_one₀ hρ0.le hρ1.le))
      rw [norm_mul, show 2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ) =
        ((2 * Real.pi * ((n + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_rhs : Summable (fun n : ℕ ↦
        (1 - ρ ^ (n + 1)) * (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖)) :=
      Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hρ0.le hρ1.le))
        (by positivity)) (fun n ↦ mul_le_of_le_one_left (by positivity)
          (by linarith [pow_pos hρ0 (n + 1)])) hsum2
    have hsum_lhs : Summable (fun n : ℕ ↦
        ‖2 * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re -
         2 * ρ ^ (n + 1) * (fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ) *
          Complex.exp (2 * Real.pi * Complex.I * ((n + 1 : ℕ) : ℝ) * (x : ℂ))).re‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom_d hsum_rhs
    have hts_le : |∑' n : ℕ, _| ≤ ∑' n : ℕ,
        (1 - ρ ^ (n + 1)) * (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖) :=
      (norm_tsum_le_tsum_norm hsum_lhs).trans (Summable.tsum_le_tsum hdom_d hsum_lhs hsum_rhs)
    rw [← hsum_rhs.sum_add_tsum_nat_add N] at hts_le
    have hhead : ∑ n ∈ Finset.range N, (1 - ρ ^ (n + 1)) *
        (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖) ≤ δ / 4 := by
      have hbern : ∀ k : ℕ, 1 - ρ ^ k ≤ (k : ℝ) * ε_ρ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.cast_succ]
          have : 1 - ρ ^ k * ρ = (1 - ρ ^ k) + ρ ^ k * ε_ρ := by dsimp [ρ]; ring
          have hp : ρ ^ k ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
          nlinarith
      calc ∑ n ∈ Finset.range N, (1 - ρ ^ (n + 1)) *
              (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖)
          ≤ ∑ n ∈ Finset.range N, (((N : ℝ) + 1) * ε_ρ) *
              (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖) := by
            refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hn1 : ((n + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
              exact_mod_cast (by have := Finset.mem_range.mp hn; omega : n + 1 ≤ N + 1)
            exact (hbern (n + 1)).trans (mul_le_mul_of_nonneg_right hn1 hερ0.le)
        _ = (((N : ℝ) + 1) * ε_ρ) * ∑ n ∈ Finset.range N,
              2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + 1 : ℕ) : ℤ)‖ :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (((N : ℝ) + 1) * ε_ρ) * S :=
            mul_le_mul_of_nonneg_left (by dsimp [S]; linarith) (by positivity)
        _ ≤ (((N : ℝ) + 1) * (δ / (4 * ((N : ℝ) + 1) * S))) * S := by
            gcongr; exact min_le_right _ _
        _ = δ / 4 := by field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne', hS_pos.ne']
    have htail' : ∑' n : ℕ, (1 - ρ ^ (n + N + 1)) *
        (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + N + 1 : ℕ) : ℤ)‖) ≤ δ / 4 := by
      have hs1 : Summable (fun n : ℕ ↦ (1 - ρ ^ (n + N + 1)) *
          (2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + N + 1 : ℕ) : ℤ)‖)) :=
        (summable_nat_add_iff N).mpr hsum_rhs
      have hs2 : Summable (fun n : ℕ ↦
          2 * ‖fourierMode (fun s ↦ vFixed u η a s 0) ((n + N + 1 : ℕ) : ℤ)‖) :=
        (summable_nat_add_iff N).mpr hsum2
      refine (Summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left (by positivity)
        (by linarith [pow_pos hρ0 (n + N + 1)])) hs1 hs2).trans htail
    linarith
  have hint_diff :
      |(∫ s in (0 : ℝ)..1, u s 0) - (∫ s in (0 : ℝ)..1, mollify2D u η s 0)| ≤ δ / 4 := by
    have hu_c : Continuous (fun s ↦ u s 0) := hu.comp (continuous_id.prodMk continuous_const)
    have hm_c : Continuous (fun s ↦ vFixed u η a s 0) :=
      (continuous_vFixed_family hu η a).1.comp (continuous_id.prodMk continuous_const)
    have hmeq : ∫ s in (0 : ℝ)..1, mollify2D u η s 0 = ∫ s in (0 : ℝ)..1, vFixed u η a s 0 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le zero_le_one] at hs
        exact mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hs.1], by linarith [hs.2]⟩
          (by rw [abs_zero]; positivity)
    rw [hmeq, ← intervalIntegral.integral_sub (hu_c.intervalIntegrable 0 1)
      (hm_c.intervalIntegrable 0 1)]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    calc ∫ s in (0 : ℝ)..1, |u s 0 - vFixed u η a s 0|
        ≤ ∫ _ in (0 : ℝ)..1, δ / 4 := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hu_c.sub hm_c).abs.intervalIntegrable 0 1) intervalIntegrable_const fun s hs ↦ ?_
          rw [← mollify2D_eq_fixed hu hη hη1 hηa ⟨by linarith [hs.1], by linarith [hs.2]⟩
            (by rw [abs_zero]; positivity), abs_sub_comm]
          exact hclose s
      _ = δ / 4 := by simp
  have hx_close : |u x 0 - mollify2D u η x 0| ≤ δ / 4 := by rw [abs_sub_comm]; exact hclose x
  have htri : (u x 0 - ∫ s in (0 : ℝ)..1, u s 0) -
      (smoothPart u η a ρ x + (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
        vLap u η a s t *
          Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
            ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖) =
      (u x 0 - mollify2D u η x 0) -
      ((∫ s in (0 : ℝ)..1, u s 0) - (∫ s in (0 : ℝ)..1, mollify2D u η s 0)) +
      ((mollify2D u η x 0 - ∫ s in (0 : ℝ)..1, mollify2D u η s 0) -
        (smoothPart u η a ρ x + (1 / (2 * Real.pi)) * ∫ t in (-a)..a, ∫ s in (0 : ℝ)..1,
          vLap u η a s t *
            Real.log ‖Complex.exp (2 * Real.pi * Complex.I * ((x - s : ℝ) : ℂ)) -
              ((ρ * Real.exp (-2 * Real.pi * |t|) : ℝ) : ℂ)‖)) := by ring
  rw [htri]
  calc _ ≤ |(u x 0 - mollify2D u η x 0) -
            ((∫ s in (0 : ℝ)..1, u s 0) - (∫ s in (0 : ℝ)..1, mollify2D u η s 0))| +
          |(mollify2D u η x 0 - ∫ s in (0 : ℝ)..1, mollify2D u η s 0) - _| := abs_add_le _ _
    _ ≤ (|u x 0 - mollify2D u η x 0| +
          |(∫ s in (0 : ℝ)..1, u s 0) - (∫ s in (0 : ℝ)..1, mollify2D u η s 0)|) +
          δ / 2 := add_le_add (abs_sub _ _) habel
    _ ≤ δ := by linarith

end

end Dynamics

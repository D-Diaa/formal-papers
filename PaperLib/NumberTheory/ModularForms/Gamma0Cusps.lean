module

public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.Order.AtCusp
import TauCeti.NumberTheory.ModularForms.Order.OfVanishing

/-!
# Cusps, Widths, and Meromorphic Modular Functions on $\Gamma_0(N)$

Arithmetic and analytic foundations for cusps of $\Gamma_0(N) \le \mathrm{SL}_2(\mathbb{Z})$:
1. Canonical $\mathrm{SL}_2(\mathbb{Z})$ cusp representatives (`ModularForm.sl2zOfCusp`) with
   first column $(a, c)^{\mathsf{T}}$ sending $\infty$ to $a/c$.
2. Meromorphic modular functions of weight $0$ on $\Gamma_0(N)$
   (`ModularForm.IsModularFunctionOnGamma0`), closed under arithmetic operations and level raising.
3. Biagioli's cusp width formula (`ModularForm.gamma0CuspWidth`)
   $h_{\Gamma_0(N)}(a/c) = N / \gcd(N, c^2)$ characterizing powers of $T$ whose conjugates lie in
   $\Gamma_0(N)$ or $\pm\Gamma_0(N)$.
4. Chua–Lang complete, irredundant cusp representatives (`ModularForm.gamma0Cusps`).

## Main declarations

- `ModularForm.sl2zOfCusp`, `ModularForm.IsModularFunctionOnGamma0`,
  `ModularForm.gamma0CuspWidth`, `ModularForm.gamma0Cusps`,
  `ModularForm.exists_mem_gamma0Cusps_doubleCoset`,
  `ModularForm.eq_of_mem_gamma0Cusps_doubleCoset`.
-/

@[expose] public noncomputable section

open Complex Filter Function Matrix Matrix.SpecialLinearGroup Set Topology UpperHalfPlane
open TauCeti.UpperHalfPlane

open scoped CongruenceSubgroup Manifold MatrixGroups ModularForm OnePoint Pointwise Real

namespace ModularForm

/-! ### 1. Canonical $\mathrm{SL}_2(\mathbb{Z})$ Cusp Representatives -/

private def sl2zOfDetOne (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by simpa [Matrix.det_fin_two] using h⟩

private theorem bezout_id {a b : ℤ} (h : Int.gcd a b = 1) :
    a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
  have h1 := Int.gcd_eq_gcd_ab a b
  rw [h] at h1
  exact_mod_cast h1.symm

/-- Canonical element of `SL(2, ℤ)` with first column `(a, c)` built from Bézout coefficients
`Int.gcdA a c` and `-Int.gcdB a c`, mapping `∞` to `a / c`. -/
def sl2zOfCusp (a c : ℤ) (hac : Int.gcd a c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![a, -Int.gcdB a c], ![c, Int.gcdA a c]], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination bezout_id hac⟩

/-- Defining matrix equality for `ModularForm.sl2zOfCusp`. -/
theorem sl2zOfCusp_def (a c : ℤ) (hac : Int.gcd a c = 1) :
    (sl2zOfCusp a c hac : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![a, -Int.gcdB a c], ![c, Int.gcdA a c]] := rfl

@[simp, grind =] theorem sl2zOfCusp_zero_zero (a c : ℤ) (hac : Int.gcd a c = 1) :
    (sl2zOfCusp a c hac) 0 0 = a := rfl

@[simp, grind =] theorem sl2zOfCusp_zero_one (a c : ℤ) (hac : Int.gcd a c = 1) :
    (sl2zOfCusp a c hac) 0 1 = -Int.gcdB a c := rfl

@[simp, grind =] theorem sl2zOfCusp_one_zero (a c : ℤ) (hac : Int.gcd a c = 1) :
    (sl2zOfCusp a c hac) 1 0 = c := rfl

@[simp, grind =] theorem sl2zOfCusp_one_one (a c : ℤ) (hac : Int.gcd a c = 1) :
    (sl2zOfCusp a c hac) 1 1 = Int.gcdA a c := rfl

/-- `sl2zOfCusp a c hac` sends `∞` to `a / c` in `OnePoint ℚ` (and to `∞` when `c = 0`). -/
theorem sl2zOfCusp_smul_infty (a c : ℤ) (hac : Int.gcd a c = 1) :
    (mapGL ℚ (sl2zOfCusp a c hac)) • (∞ : OnePoint ℚ) =
      if c = 0 then ∞ else (((a : ℚ) / (c : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp [sl2zOfCusp_zero_zero, sl2zOfCusp_one_zero]

private theorem sl2z_mul_zero_zero (A B : SL(2, ℤ)) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2z_mul_one_zero (A B : SL(2, ℤ)) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2z_mul_one_one (A B : SL(2, ℤ)) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2z_gcd_col0 (γ : SL(2, ℤ)) : Int.gcd (γ 0 0) (γ 1 0) = 1 := by
  have hdet := γ.prop
  rw [Matrix.det_fin_two] at hdet
  have hg : (Int.gcd (γ 0 0) (γ 1 0) : ℤ) ∣ γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 :=
    dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  rw [hdet] at hg
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg)

/-- Any `γ ∈ SL(2, ℤ)` with first column `(a, c)` equals `sl2zOfCusp a c hac * T ^ k`. -/
theorem exists_eq_sl2zOfCusp_mul_T_zpow {a c : ℤ} (hac : Int.gcd a c = 1) {γ : SL(2, ℤ)}
    (h0 : γ 0 0 = a) (h1 : γ 1 0 = c) : ∃ k : ℤ, γ = sl2zOfCusp a c hac * ModularGroup.T ^ k := by
  let γ₀ := sl2zOfCusp a c hac
  let u : SL(2, ℤ) := γ₀⁻¹ * γ
  have hbez := bezout_id hac
  have hu00 : u 0 0 = 1 := by
    change (γ₀⁻¹ * γ) 0 0 = 1
    rw [sl2z_mul_zero_zero, SpecialLinearGroup.SL2_inv_expl]
    simp only [γ₀, sl2zOfCusp_def, SpecialLinearGroup.mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    linarith
  have hu10 : u 1 0 = 0 := by
    change (γ₀⁻¹ * γ) 1 0 = 0
    rw [sl2z_mul_one_zero, SpecialLinearGroup.SL2_inv_expl]
    simp only [γ₀, sl2zOfCusp_def, SpecialLinearGroup.mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
    ring
  have hu11 : u 1 1 = 1 := by
    have hdet := u.prop
    rw [Matrix.det_fin_two, hu00, hu10] at hdet
    linarith
  refine ⟨u 0 1, ?_⟩
  have hu : u = ModularGroup.T ^ (u 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T_zpow, hu00, hu10, hu11]
  rw [← hu]
  simp [u, γ₀]

/-! ### 2. Analytic and Meromorphic Cusp-Function Periodicity Helpers -/

private theorem mdiff_smul_sl2z (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ ↦ γ • τ) :=
  UpperHalfPlane.mdifferentiable_smul (det_pos_of_mem_slGL ⟨γ, rfl⟩)

private theorem upperHalfPlane_im_gt_mem {Y : ℝ} :
    ((Y + 1 : ℝ) * Complex.I) ∈ {z : ℂ | Y < z.im} := by
  simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
  linarith

private theorem exists_im_threshold_qParam_lt {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    ∃ Y : ℝ, 0 < Y ∧ ∀ z : ℂ, Y < z.im → ‖Function.Periodic.qParam h z‖ < r := by
  let r₁ := min r 1
  have hr₁ : 0 < r₁ := lt_min hr zero_lt_one
  refine ⟨max 1 (-h / (2 * Real.pi) * Real.log (r₁ / 2)),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hz ↦ ?_⟩
  rw [Function.Periodic.norm_qParam]
  have hlog := lt_of_le_of_lt (le_max_right (1 : ℝ) _) hz
  have harg : -2 * Real.pi * z.im / h < Real.log (r₁ / 2) := by
    rw [div_lt_iff₀ hh]
    have hcalc : 2 * Real.pi * (-h / (2 * Real.pi) * Real.log (r₁ / 2)) =
        -h * Real.log (r₁ / 2) := by field_simp
    have := mul_lt_mul_of_pos_left hlog (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith
  exact lt_of_lt_of_le ((Real.exp_lt_exp.mpr harg).trans_eq (Real.exp_log (half_pos hr₁)) |>.trans
    (half_lt_self hr₁)) (min_le_left r 1)

private theorem cuspFunction_nat_mul_eventuallyEq {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) {m : ℕ} (hm : 0 < m) :
    UpperHalfPlane.cuspFunction ((m : ℝ) * h) f =ᶠ[𝓝[≠] 0]
      fun q ↦ UpperHalfPlane.cuspFunction h f (q ^ m) := by
  have hmh : 0 < (m : ℝ) * h := by positivity
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq hqn
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
  have him := Function.Periodic.im_invQParam_pos_of_norm_lt_one hmh (mem_ball_zero_iff.mp hqn) hq
  let τ : ℍ := ⟨Function.Periodic.invQParam ((m : ℝ) * h) q, him⟩
  rw [cuspFunction_of_ne_zero hq, ofComplex_apply_of_im_pos him,
    ← eq_cuspFunction τ hh.ne' hfper, ← TauCeti.Periodic.qParam_nat_mul_pow hm.ne' (τ : ℂ),
    Function.Periodic.qParam_right_inv hmh.ne' hq]

private theorem meromorphicAt_cuspFunction_nat_mul {h : ℝ} {f : ℍ → ℂ} (hh : 0 < h)
    (hfper : Periodic (f ∘ ofComplex) h) (hf : MeromorphicAt (UpperHalfPlane.cuspFunction h f) 0)
    {m : ℕ} (hm : 0 < m) : MeromorphicAt (UpperHalfPlane.cuspFunction ((m : ℝ) * h) f) 0 := by
  have hm' : MeromorphicAt (fun q : ℂ ↦ UpperHalfPlane.cuspFunction h f (q ^ m)) 0 := by
    refine ⟨hf.choose * m, ?_⟩
    rw [(funext fun q ↦ by simp [mul_comm, pow_mul] :
      (fun q : ℂ ↦ (q - 0) ^ (hf.choose * m) • UpperHalfPlane.cuspFunction h f (q ^ m)) =
        fun q : ℂ ↦ (q ^ m - 0) ^ hf.choose • UpperHalfPlane.cuspFunction h f (q ^ m))]
    exact AnalyticAt.comp (g := fun w : ℂ ↦ (w - 0) ^ hf.choose • UpperHalfPlane.cuspFunction h f w)
      (f := fun q : ℂ ↦ q ^ m) (by simpa [zero_pow hm.ne'] using hf.choose_spec)
      (analyticAt_id.pow m)
  exact hm'.congr (cuspFunction_nat_mul_eventuallyEq hh hfper hm).symm

private theorem periodic_of_mdiff_of_meromorphicAt_cuspFunction {n : ℕ} (hn : 0 < n)
    {f : ℍ → ℂ} (hf : MDiff f) (hmer : MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) f) 0) :
    Periodic (f ∘ ofComplex) (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨k, hk_an⟩ := hmer
  obtain ⟨r, hr_pos, hr_an⟩ := hk_an.exists_ball_analyticOnNhd
  have hr_cusp : AnalyticOnNhd ℂ (UpperHalfPlane.cuspFunction (n : ℝ) f)
      (Metric.ball (0 : ℂ) r \ {0}) := fun w hw ↦ by
    have hcongr : (fun q : ℂ ↦ (q ^ k)⁻¹ * ((q - 0) ^ k • UpperHalfPlane.cuspFunction (n : ℝ) f q))
        =ᶠ[𝓝 w] UpperHalfPlane.cuspFunction (n : ℝ) f := by
      filter_upwards [isOpen_ne.mem_nhds hw.2] with q hq
      simp [inv_mul_cancel_left₀ (pow_ne_zero k hq)]
    exact (((analyticAt_id.pow k).inv (pow_ne_zero k hw.2)).mul (hr_an w hw.1)).congr hcongr
  obtain ⟨Y, hY_pos, hY_bound⟩ := exists_im_threshold_qParam_lt hn_pos hr_pos
  have h_an_uhp : AnalyticOnNhd ℂ (f ∘ ofComplex) upperHalfPlaneSet :=
    fun z hz ↦ analyticAt_comp_ofComplex hf hz
  let U : Set ℂ := {z : ℂ | Y < z.im ∧ -(n : ℝ) / 2 < z.re ∧ z.re < (n : ℝ) / 2}
  have hz₀_mem : ((Y + 1 : ℝ) * Complex.I) ∈ U := by
    refine ⟨upperHalfPlane_im_gt_mem, ?_, ?_⟩ <;>
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self]
      linarith
  have hU_nhds : U ∈ 𝓝 ((Y + 1 : ℝ) * Complex.I) :=
    IsOpen.mem_nhds ((isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const))) hz₀_mem
  have h_eq_Ω := (h_an_uhp.mono fun z hz ↦ lt_trans hY_pos hz).eqOn_of_preconnected_of_frequently_eq
    (fun z hz ↦ (hr_cusp _ ⟨mem_ball_zero_iff.mpr (hY_bound z hz),
      Function.Periodic.qParam_ne_zero z⟩).comp
      (Function.Periodic.differentiable_qParam.analyticAt z))
    (convex_halfSpace_im_gt Y).isPreconnected hz₀_mem.1
    (Filter.Eventually.frequently (nhdsWithin_le_nhds
      (Filter.eventually_of_mem hU_nhds fun z hz ↦ by
      dsimp only [Function.comp_apply]
      rw [cuspFunction_of_ne_zero (Function.Periodic.qParam_ne_zero z)]
      congr 1
      have him_eq : (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im =
          2 * Real.pi * z.re / (n : ℝ) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im]
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      have him_arg : -(Real.pi) < (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im ∧
          (2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ)).im ≤ Real.pi := by
        rw [him_eq, lt_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
        exact ⟨by nlinarith [hz.2.1, Real.pi_pos], by nlinarith [hz.2.2, Real.pi_pos]⟩
      have hlog_eq : Complex.log (Function.Periodic.qParam (n : ℝ) z) =
          2 * (Real.pi : ℂ) * Complex.I * z / (n : ℂ) := by
        simpa [Function.Periodic.qParam] using Complex.log_exp him_arg.1 him_arg.2
      simp only [Function.Periodic.invQParam, hlog_eq]
      congr 2
      field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne',
        Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
      exact (mul_div_cancel_right₀ z (Nat.cast_ne_zero.mpr hn.ne')).symm)))
  have h_an_shift : AnalyticOnNhd ℂ (fun w : ℂ ↦ (f ∘ ofComplex) (w + (n : ℝ))) upperHalfPlaneSet :=
    fun z hz ↦ AnalyticAt.comp (g := f ∘ ofComplex) (f := fun w : ℂ ↦ w + (n : ℝ))
      (h_an_uhp (z + (n : ℝ)) (by simpa using hz)) (analyticAt_id.add analyticAt_const)
  have h_eq_uhp := h_an_shift.eqOn_of_preconnected_of_frequently_eq
    h_an_uhp (convex_halfSpace_im_gt 0).isPreconnected
    (lt_trans hY_pos hz₀_mem.1 : ((Y + 1 : ℝ) * Complex.I) ∈ {w : ℂ | 0 < w.im})
    (Filter.Eventually.frequently (nhdsWithin_le_nhds (Filter.eventually_of_mem
      (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_im) hz₀_mem.1)
      fun z hz ↦ by
        have hzY : Y < z.im := hz
        have hzYn : Y < (z + (n : ℝ)).im := by simpa using hzY
        rw [h_eq_Ω hzYn, h_eq_Ω hzY]
        dsimp only [Function.comp_apply]
        have hqper : Function.Periodic.qParam (n : ℝ) (z + (n : ℝ)) =
            Function.Periodic.qParam (n : ℝ) z := by
          have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
          simp only [Function.Periodic.qParam, mul_add, add_div]
          rw [mul_div_cancel_right₀ _ hn_ne, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        exact congrArg (UpperHalfPlane.cuspFunction (n : ℝ) f) hqper)))
  intro z
  by_cases hzim : 0 < z.im
  · exact h_eq_uhp hzim
  · have hzim' : (z + (n : ℝ)).im ≤ 0 := by simpa using le_of_not_gt hzim
    dsimp only [Function.comp_apply]
    rw [ofComplex_apply_of_im_nonpos (le_of_not_gt hzim), ofComplex_apply_of_im_nonpos hzim']

/-! ### 3. Meromorphic Modular Functions on $\Gamma_0(N)$ -/

/-- A function `F : ℍ → ℂ` is a **meromorphic modular function on `Γ₀(N)`** if it is
weight-`0` invariant under `Γ₀(N)` and, for every `γ ∈ SL(2, ℤ)`, the cusp function of
`τ ↦ F (γ • τ)` in some positive integer width `n` is meromorphic at `0`. -/
def IsModularFunctionOnGamma0 (N : ℕ) (F : ℍ → ℂ) : Prop :=
  (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) ∧
    ∀ γ : SL(2, ℤ), ∃ (n : ℕ), 0 < n ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0

/-- Unfolding characterization of `ModularForm.IsModularFunctionOnGamma0`. -/
theorem isModularFunctionOnGamma0_def (N : ℕ) (F : ℍ → ℂ) : IsModularFunctionOnGamma0 N F ↔
      (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) ∧
        ∀ γ : SL(2, ℤ), ∃ (n : ℕ), 0 < n ∧
          MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0 := Iff.rfl

/-- Characterization of `ModularForm.IsModularFunctionOnGamma0`. -/
@[simp, grind =]
theorem isModularFunctionOnGamma0_iff (N : ℕ) (F : ℍ → ℂ) : IsModularFunctionOnGamma0 N F ↔
      (∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ τ : ℍ, F (γ • τ) = F τ) ∧
        ∀ γ : SL(2, ℤ), ∃ (n : ℕ), 0 < n ∧
          MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0 := Iff.rfl

/-- Weight-`0` invariance extracted from `IsModularFunctionOnGamma0`. -/
theorem IsModularFunctionOnGamma0.slash_eq {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N)
    (τ : ℍ) : F (γ • τ) = F τ := hF.1 γ hγ τ

/-- Meromorphy at a cusp extracted from `IsModularFunctionOnGamma0`. -/
theorem IsModularFunctionOnGamma0.meromorphicAt_cuspFunction {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) (γ : SL(2, ℤ)) : ∃ (n : ℕ), 0 < n ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0 := hF.2 γ

/-- Every constant function is a meromorphic modular function on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.const (N : ℕ) (c : ℂ) : IsModularFunctionOnGamma0 N (fun _ ↦ c) :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨1, Nat.one_pos, meromorphicAt_cuspFunction_const c⟩⟩

/-- The zero function is a meromorphic modular function on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.zero (N : ℕ) : IsModularFunctionOnGamma0 N (0 : ℍ → ℂ) :=
  IsModularFunctionOnGamma0.const N 0

/-- The constant-one function is a meromorphic modular function on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.one (N : ℕ) : IsModularFunctionOnGamma0 N (1 : ℍ → ℂ) :=
  IsModularFunctionOnGamma0.const N 1

/-- Negation preserves meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.neg {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) : IsModularFunctionOnGamma0 N (-F) :=
  ⟨fun γ hγ τ ↦ by rw [Pi.neg_apply, Pi.neg_apply, hF.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, hmer⟩ := hF.2 γ; ⟨n, hn, meromorphicAt_cuspFunction_neg hmer⟩⟩

/-- Scalar multiplication preserves meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.smul {N : ℕ} {F : ℍ → ℂ} (c : ℂ)
    (hF : IsModularFunctionOnGamma0 N F) : IsModularFunctionOnGamma0 N (c • F) :=
  ⟨fun γ hγ τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, hF.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, hmer⟩ := hF.2 γ; ⟨n, hn, by
     rw [(funext fun τ ↦ by simp :
       (fun τ : ℍ ↦ (c • F) (γ • τ)) = (fun _ : ℍ ↦ c) * (fun τ : ℍ ↦ F (γ • τ)))]
     exact meromorphicAt_cuspFunction_mul (meromorphicAt_cuspFunction_const c) hmer⟩⟩

private theorem meromorphicAt_cuspFunction_common_width {N : ℕ} {F G : ℍ → ℂ}
    (hF_holo : MDiff F) (hG_holo : MDiff G)
    (hF : IsModularFunctionOnGamma0 N F) (hG : IsModularFunctionOnGamma0 N G) (γ : SL(2, ℤ)) :
    ∃ (n : ℕ), 0 < n ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ F (γ • τ))) 0 ∧
      MeromorphicAt (UpperHalfPlane.cuspFunction (n : ℝ) (fun τ : ℍ ↦ G (γ • τ))) 0 := by
  obtain ⟨n₁, hn₁, hmer₁⟩ := hF.2 γ
  obtain ⟨n₂, hn₂, hmer₂⟩ := hG.2 γ
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_, ?_⟩
  · rw [Nat.cast_mul, mul_comm]
    exact meromorphicAt_cuspFunction_nat_mul (Nat.cast_pos.mpr hn₁)
      (periodic_of_mdiff_of_meromorphicAt_cuspFunction hn₁
        (hF_holo.comp (mdiff_smul_sl2z γ)) hmer₁) hmer₁ hn₂
  · rw [Nat.cast_mul]
    exact meromorphicAt_cuspFunction_nat_mul (Nat.cast_pos.mpr hn₂)
      (periodic_of_mdiff_of_meromorphicAt_cuspFunction hn₂
        (hG_holo.comp (mdiff_smul_sl2z γ)) hmer₂) hmer₂ hn₁

/-- Addition of holomorphic meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.add {N : ℕ} {F G : ℍ → ℂ} (hF_holo : MDiff F)
    (hG_holo : MDiff G) (hF : IsModularFunctionOnGamma0 N F)
    (hG : IsModularFunctionOnGamma0 N G) : IsModularFunctionOnGamma0 N (F + G) :=
  ⟨fun γ hγ τ ↦ by rw [Pi.add_apply, Pi.add_apply, hF.1 γ hγ τ, hG.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, h₁, h₂⟩ := meromorphicAt_cuspFunction_common_width hF_holo hG_holo hF hG γ
     ⟨n, hn, meromorphicAt_cuspFunction_add h₁ h₂⟩⟩

/-- Subtraction of holomorphic meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.sub {N : ℕ} {F G : ℍ → ℂ} (hF_holo : MDiff F)
    (hG_holo : MDiff G) (hF : IsModularFunctionOnGamma0 N F)
    (hG : IsModularFunctionOnGamma0 N G) : IsModularFunctionOnGamma0 N (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hF_holo hG_holo.neg hG.neg

/-- Multiplication of holomorphic meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.mul {N : ℕ} {F G : ℍ → ℂ} (hF_holo : MDiff F)
    (hG_holo : MDiff G) (hF : IsModularFunctionOnGamma0 N F)
    (hG : IsModularFunctionOnGamma0 N G) : IsModularFunctionOnGamma0 N (F * G) :=
  ⟨fun γ hγ τ ↦ by rw [Pi.mul_apply, Pi.mul_apply, hF.1 γ hγ τ, hG.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, h₁, h₂⟩ := meromorphicAt_cuspFunction_common_width hF_holo hG_holo hF hG γ
     ⟨n, hn, meromorphicAt_cuspFunction_mul h₁ h₂⟩⟩

/-- Natural-number powers preserve meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.pow {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) (k : ℕ) : IsModularFunctionOnGamma0 N (F ^ k) :=
  ⟨fun γ hγ τ ↦ by rw [Pi.pow_apply, Pi.pow_apply, hF.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, hmer⟩ := hF.2 γ; ⟨n, hn, meromorphicAt_cuspFunction_pow hmer k⟩⟩

/-- Pointwise inversion preserves meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.inv {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) : IsModularFunctionOnGamma0 N F⁻¹ :=
  ⟨fun γ hγ τ ↦ by rw [Pi.inv_apply, Pi.inv_apply, hF.1 γ hγ τ],
   fun γ ↦ let ⟨n, hn, hmer⟩ := hF.2 γ; ⟨n, hn, meromorphicAt_cuspFunction_inv hmer⟩⟩

/-- Integer powers preserve meromorphic modular functions on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.zpow {N : ℕ} {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 N F) (k : ℤ) : IsModularFunctionOnGamma0 N (F ^ k) := by
  cases k with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hF.pow m
  | negSucc m => simpa only [zpow_negSucc] using (hF.pow (m + 1)).inv

/-- Level-raising inclusion: if `M ∣ N`, then every meromorphic modular function on `Γ₀(M)`
is also a meromorphic modular function on `Γ₀(N)`. -/
theorem IsModularFunctionOnGamma0.of_dvd {M N : ℕ} (hMN : M ∣ N) {F : ℍ → ℂ}
    (hF : IsModularFunctionOnGamma0 M F) : IsModularFunctionOnGamma0 N F := by
  refine ⟨fun γ hγ τ ↦ hF.1 γ ?_ τ, hF.2⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  obtain ⟨k, rfl⟩ := hMN
  exact dvd_trans (Int.ofNat_dvd.mpr ⟨k, rfl⟩) hγ

/-! ### 4. Biagioli's Cusp Width Formula on $\Gamma_0(N)$ -/

/-- Biagioli's cusp width formula `h_{Γ₀(N)}(a/c) = N / gcd(N, c²)` on `Γ₀(N)`. -/
def gamma0CuspWidth (N : ℕ) (_a c : ℤ) : ℕ := N / Nat.gcd N (c.natAbs ^ 2)

/-- Unfolding equation for `ModularForm.gamma0CuspWidth`. -/
theorem gamma0CuspWidth_def (N : ℕ) (a c : ℤ) :
    gamma0CuspWidth N a c = N / Nat.gcd N (c.natAbs ^ 2) := rfl

/-- For positive level `N`, the cusp width `gamma0CuspWidth N a c` is positive. -/
theorem gamma0CuspWidth_pos (N : ℕ) [NeZero N] (a c : ℤ) : 0 < gamma0CuspWidth N a c :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))

/-- The cusp width `gamma0CuspWidth N a c` always divides the level `N`. -/
theorem gamma0CuspWidth_dvd (N : ℕ) (a c : ℤ) : gamma0CuspWidth N a c ∣ N :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- At the cusp `0` (represented by `(1, 1)`), the cusp width on `Γ₀(N)` equals `N`. -/
@[simp, grind =]
theorem gamma0CuspWidth_one_one (N : ℕ) : gamma0CuspWidth N 1 1 = N := by simp [gamma0CuspWidth_def]

/-- At the cusp `∞` (represented by `(1, N)`), the cusp width on `Γ₀(N)` equals `1`. -/
@[simp, grind =]
theorem gamma0CuspWidth_one_self (N : ℕ) [NeZero N] : gamma0CuspWidth N 1 (N : ℤ) = 1 := by
  rw [gamma0CuspWidth_def, Int.natAbs_natCast,
    Nat.gcd_eq_left ⟨N, by ring⟩, Nat.div_self (NeZero.pos N)]

/-- For a divisor `c ∣ N`, the cusp width at `1 / c` is `N / (c * gcd(c, N / c))`. -/
theorem gamma0CuspWidth_eq_of_dvd {N c : ℕ} (hc : c ∣ N) :
    gamma0CuspWidth N 1 (c : ℤ) = N / (c * Nat.gcd c (N / c)) := by
  obtain ⟨m, rfl⟩ := hc
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · simp [gamma0CuspWidth_def]
  rw [gamma0CuspWidth_def, Int.natAbs_natCast, sq, Nat.gcd_mul_left, Nat.gcd_comm m c,
    Nat.mul_div_cancel_left m hc_pos]

private theorem sl2zOfCusp_mul_T_zpow_mul_inv_one_zero (a c : ℤ) (hac : Int.gcd a c = 1) (m : ℤ) :
    (sl2zOfCusp a c hac * ModularGroup.T ^ m * (sl2zOfCusp a c hac)⁻¹) 1 0 = -c ^ 2 * m := by
  rw [sl2z_mul_one_zero, sl2z_mul_one_zero, sl2z_mul_one_one, SpecialLinearGroup.SL2_inv_expl]
  simp only [ModularGroup.coe_T_zpow, SpecialLinearGroup.mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, sl2zOfCusp_zero_zero, sl2zOfCusp_one_zero,
    sl2zOfCusp_one_one]
  ring

/-- Biagioli's stabilizer characterization: for `γ = sl2zOfCusp a c hac` and `m : ℤ`,
`γ * T ^ m * γ⁻¹ ∈ Γ₀(N)` if and only if `gamma0CuspWidth N a c` divides `m`. -/
theorem sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff (N : ℕ) [NeZero N] (a c : ℤ)
    (hac : Int.gcd a c = 1) (m : ℤ) :
    sl2zOfCusp a c hac * ModularGroup.T ^ m * (sl2zOfCusp a c hac)⁻¹ ∈
        CongruenceSubgroup.Gamma0 N ↔ (gamma0CuspWidth N a c : ℤ) ∣ m := by
  rw [CongruenceSubgroup.Gamma0_mem, sl2zOfCusp_mul_T_zpow_mul_inv_one_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd, neg_mul, dvd_neg, Int.ofNat_dvd_left,
    Int.natAbs_mul, Int.natAbs_pow, gamma0CuspWidth_def, Int.ofNat_dvd_left]
  set g := Nat.gcd N (c.natAbs ^ 2)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (NeZero.pos N)
  calc (N : ℕ) ∣ c.natAbs ^ 2 * m.natAbs ↔ g * (N / g) ∣ g * (c.natAbs ^ 2 / g * m.natAbs) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
          Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ ↔ (N / g) ∣ c.natAbs ^ 2 / g * m.natAbs := Nat.mul_dvd_mul_iff_left hg_pos
    _ ↔ (N / g) ∣ m.natAbs := (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_mul_left

/-- Conjugating `T ^ (gamma0CuspWidth N a c)` by `sl2zOfCusp a c hac` lies in `Γ₀(N)`. -/
theorem sl2zOfCusp_mul_T_pow_width_mul_inv_mem_gamma0 (N : ℕ) [NeZero N] (a c : ℤ)
    (hac : Int.gcd a c = 1) : sl2zOfCusp a c hac * ModularGroup.T ^ (gamma0CuspWidth N a c : ℤ) *
      (sl2zOfCusp a c hac)⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
  (sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff N a c hac _).mpr dvd_rfl

/-- Minimality of `gamma0CuspWidth N a c`: any positive `m` with
`sl2zOfCusp a c hac * T ^ m * (sl2zOfCusp a c hac)⁻¹ ∈ Γ₀(N)` satisfies
`gamma0CuspWidth N a c ≤ m`. -/
theorem gamma0CuspWidth_le_of_mem_gamma0 (N : ℕ) [NeZero N] (a c : ℤ) (hac : Int.gcd a c = 1)
    {m : ℕ} (hm : 0 < m) (hmem : sl2zOfCusp a c hac * ModularGroup.T ^ (m : ℤ) *
      (sl2zOfCusp a c hac)⁻¹ ∈ CongruenceSubgroup.Gamma0 N) : gamma0CuspWidth N a c ≤ m :=
  Nat.le_of_dvd hm (Int.ofNat_dvd.mp
    ((sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff N a c hac (m : ℤ)).mp hmem))

/-- Projective stabilizer characterization:
`-(sl2zOfCusp a c hac * T ^ m * (sl2zOfCusp a c hac)⁻¹) ∈ Γ₀(N)` iff
`(gamma0CuspWidth N a c : ℤ) ∣ m`. -/
theorem neg_sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff (N : ℕ) [NeZero N] (a c : ℤ)
    (hac : Int.gcd a c = 1) (m : ℤ) :
    -(sl2zOfCusp a c hac * ModularGroup.T ^ m * (sl2zOfCusp a c hac)⁻¹) ∈
        CongruenceSubgroup.Gamma0 N ↔ (gamma0CuspWidth N a c : ℤ) ∣ m := by
  rw [CongruenceSubgroup.Gamma0_mem, SpecialLinearGroup.coe_neg, Matrix.neg_apply,
    Int.cast_neg, neg_eq_zero, ← CongruenceSubgroup.Gamma0_mem]
  exact sl2zOfCusp_mul_T_zpow_mul_inv_mem_gamma0_iff N a c hac m

/-! ### 5. Chua–Lang Complete Cusp Representatives `gamma0Cusps N` -/

/-- Canonical singleton selecting the least `x ∈ Finset.Icc 1 d` with `Nat.gcd x d = 1` and
`x % Nat.gcd d (N / d) = r`, yielding `(x, d)`. -/
def gamma0CuspClassRep (N d r : ℕ) : Finset (ℤ × ℤ) :=
  let w := Nat.gcd d (N / d)
  let S := (Finset.Icc 1 d).filter fun x ↦ Nat.gcd x d = 1 ∧ x % w = r
  if hne : S.Nonempty then {((S.min' hne : ℤ), (d : ℤ))} else ∅

/-- Chua–Lang complete, irredundant finite set of cusp representatives `(x, d)` for `Γ₀(N)`. -/
def gamma0Cusps (N : ℕ) : Finset (ℤ × ℤ) := N.divisors.biUnion fun d ↦
    (Finset.range (Nat.gcd d (N / d))).biUnion fun r ↦ gamma0CuspClassRep N d r

/-- Defining equation for `ModularForm.gamma0Cusps`. -/
theorem gamma0Cusps_def (N : ℕ) : gamma0Cusps N = N.divisors.biUnion fun d ↦
      (Finset.range (Nat.gcd d (N / d))).biUnion fun r ↦ gamma0CuspClassRep N d r := rfl

/-- Every element `(a, c) ∈ gamma0Cusps N` has `Int.gcd a c = 1` and `c = d` for
`d ∈ N.divisors`. -/
theorem mem_gamma0Cusps_spec {N : ℕ} {s : ℤ × ℤ} (hs : s ∈ gamma0Cusps N) :
    ∃ (d : ℕ) (x : ℕ), d ∈ N.divisors ∧ x ∈ Finset.Icc 1 d ∧ Nat.gcd x d = 1 ∧
      s = ((x : ℤ), (d : ℤ)) ∧ ∀ y ∈ Finset.Icc 1 d, Nat.gcd y d = 1 →
        y % Nat.gcd d (N / d) = x % Nat.gcd d (N / d) → x ≤ y := by
  simp only [gamma0Cusps_def, Finset.mem_biUnion, Finset.mem_range] at hs
  obtain ⟨d, hd, r, _, hrep⟩ := hs
  simp only [gamma0CuspClassRep] at hrep
  split_ifs at hrep with hne
  · rw [Finset.mem_singleton] at hrep
    set S := (Finset.Icc 1 d).filter fun x ↦ Nat.gcd x d = 1 ∧ x % Nat.gcd d (N / d) = r
    have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S hne)
    exact ⟨d, S.min' hne, hd, hmin_mem.1, hmin_mem.2.1, hrep, fun y hy1 hy2 hy3 ↦
      Finset.min'_le S y (Finset.mem_filter.mpr ⟨hy1, hy2, hy3.trans hmin_mem.2.2⟩)⟩
  · simp at hrep

/-- Every cusp `(a, c) ∈ gamma0Cusps N` satisfies `Int.gcd a c = 1`. -/
theorem gcd_eq_one_of_mem_gamma0Cusps {N : ℕ} {s : ℤ × ℤ} (hs : s ∈ gamma0Cusps N) :
    Int.gcd s.1 s.2 = 1 := by
  obtain ⟨_, _, _, _, hgcd, rfl, _⟩ := mem_gamma0Cusps_spec hs
  exact_mod_cast hgcd

private theorem gamma0CuspClassRep_one {N d : ℕ} (hd : 0 < d) (hw : Nat.gcd d (N / d) = 1) :
    gamma0CuspClassRep N d 0 = {((1 : ℤ), (d : ℤ))} := by
  simp only [gamma0CuspClassRep, hw]
  set S := (Finset.Icc 1 d).filter fun x ↦ Nat.gcd x d = 1 ∧ x % 1 = 0
  have h1 : 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_rfl, hd⟩, Nat.gcd_one_left d, Nat.mod_one 1⟩
  have hne : S.Nonempty := ⟨1, h1⟩
  split_ifs with h_ne
  · congr 1
    ext
    · simp only [Nat.cast_eq_one]
      exact le_antisymm (Finset.min'_le S 1 h1)
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem S hne)).1).1
    · rfl
  · exact absurd hne h_ne

private theorem squarefree_coprime_div {N d : ℕ} (hN : Squarefree N) (hd : d ∣ N) :
    Nat.gcd d (N / d) = 1 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  by_contra hnc
  obtain ⟨p, hp, hpd, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hpp : p * p ∣ N := by
    rw [← Nat.mul_div_cancel' hd]
    exact Nat.mul_dvd_mul hpd hpn
  exact (Nat.prime_iff.mp hp).not_isUnit (hN p hpp)

/-- For every positive level `N`, the cusp `(1, N)` (representing `∞`) belongs to
`gamma0Cusps N`. -/
theorem one_self_mem_gamma0Cusps (N : ℕ) [NeZero N] : (1, (N : ℤ)) ∈ gamma0Cusps N := by
  rw [gamma0Cusps_def, Finset.mem_biUnion]
  have hw : Nat.gcd N (N / N) = 1 := by rw [Nat.div_self (NeZero.pos N), Nat.gcd_one_right]
  refine ⟨N, Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne N⟩,
    Finset.mem_biUnion.mpr ⟨0, by simp [hw], ?_⟩⟩
  rw [gamma0CuspClassRep_one (NeZero.pos N) hw, Finset.mem_singleton]

/-- For squarefree positive level `N`, `gamma0Cusps N` equals `{(1, d) | d ∈ N.divisors}`. -/
theorem gamma0Cusps_squarefree {N : ℕ} [NeZero N] (hN : Squarefree N) :
    gamma0Cusps N = N.divisors.image fun d : ℕ ↦ ((1 : ℤ), (d : ℤ)) := by
  ext s
  simp only [gamma0Cusps_def, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, r, hr, hrep⟩
    have hd_dvd := (Nat.mem_divisors.mp hd).1
    have hw := squarefree_coprime_div hN hd_dvd
    rw [hw, Nat.lt_one_iff] at hr
    subst hr
    rw [gamma0CuspClassRep_one (Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos N)) hw,
      Finset.mem_singleton] at hrep
    exact ⟨d, hd, hrep.symm⟩
  · rintro ⟨d, hd, rfl⟩
    have hd_dvd := (Nat.mem_divisors.mp hd).1
    have hw := squarefree_coprime_div hN hd_dvd
    refine ⟨d, hd, 0, by simp [hw], ?_⟩
    rw [gamma0CuspClassRep_one (Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos N)) hw,
      Finset.mem_singleton]

/-- For level `N = 30`, `gamma0Cusps 30` consists of the eight cusps `(1, d)` for `d ∣ 30`. -/
theorem gamma0Cusps_thirty : gamma0Cusps 30 =
    {(1, 1), (1, 2), (1, 3), (1, 5), (1, 6), (1, 10), (1, 15), (1, 30)} := by
  have hsq30 : Squarefree 30 := by
    rintro x ⟨k, hk⟩
    by_cases hx0 : x = 0
    · simp [hx0] at hk
    · by_cases hk0 : k = 0
      · simp [hk0] at hk
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hxx : x * x ≤ 30 := by nlinarith
        have hx5 : x ≤ 5 := by nlinarith
        interval_cases x <;> first | exact isUnit_one | omega
  rw [gamma0Cusps_squarefree hsq30,
    (by decide : Nat.divisors 30 = {1, 2, 3, 5, 6, 10, 15, 30})]
  simp

private theorem exists_add_mul_gcd_eq_one {z₀ M : ℤ} (hcop : Int.gcd z₀ M = 1) {N : ℕ}
    (hN : 0 < N) : ∃ t : ℤ, Int.gcd (z₀ + t * M) (N : ℤ) = 1 := by
  let P : Finset ℕ := N.primeFactors.filter fun p ↦ ¬ ((p : ℤ) ∣ z₀)
  refine ⟨∏ p ∈ P, (p : ℤ), ?_⟩
  rw [Int.gcd, Int.natAbs_natCast, ← Nat.coprime_iff_gcd_eq_one]
  by_contra hnc
  obtain ⟨p, hp_prime, hp_dvd_z, hp_dvd_N⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  have hp' : Nat.Prime p := hp_prime
  have hp_mem := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN.ne'⟩
  have hp_dvd_z_int : (p : ℤ) ∣ z₀ + (∏ p ∈ P, (p : ℤ)) * M := Int.ofNat_dvd_left.mpr hp_dvd_z
  by_cases hpz₀ : (p : ℤ) ∣ z₀
  · have hdvd_nat : p ∣ (∏ q ∈ P, q) * M.natAbs := by
      have hd1 : (p : ℤ) ∣ ((∏ q ∈ P, (q : ℤ)) * M) := by simpa using dvd_sub hp_dvd_z_int hpz₀
      have hd2 := Int.ofNat_dvd_left.mp hd1
      rwa [Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast] at hd2
    rcases hp'.dvd_mul.mp hdvd_nat with hp_t | hp_M
    · have hex_q : ∃ q ∈ P, p ∣ q := by
        generalize hP : P = Q at hp_t ⊢
        clear hP
        induction Q using Finset.induction_on with
        | empty => rw [Finset.prod_empty, Nat.dvd_one] at hp_t; exact absurd hp_t hp'.ne_one
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha] at hp_t
          rcases hp'.dvd_mul.mp hp_t with hpa | hps
          · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
          · obtain ⟨q, hq_mem, hpq⟩ := ih hps
            exact ⟨q, Finset.mem_insert_of_mem hq_mem, hpq⟩
      obtain ⟨q, hq_mem, hp_q⟩ := hex_q
      have hq_eq := (Nat.prime_dvd_prime_iff_eq hp_prime
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1)).mp hp_q
      subst hq_eq
      exact (Finset.mem_filter.mp hq_mem).2 hpz₀
    · have hp_gcd : (p : ℤ) ∣ (Int.gcd z₀ M : ℤ) :=
        Int.ofNat_dvd.mpr (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpz₀) hp_M)
      rw [hcop, Int.ofNat_one] at hp_gcd
      exact hp'.not_dvd_one (Int.ofNat_dvd.mp hp_gcd)
  · have hp_dvd_prod : (p : ℤ) ∣ ∏ q ∈ P, (q : ℤ) :=
      Finset.dvd_prod_of_mem (fun q : ℕ ↦ (q : ℤ)) (Finset.mem_filter.mpr ⟨hp_mem, hpz₀⟩)
    exact hpz₀ (by simpa using dvd_sub hp_dvd_z_int (dvd_mul_of_dvd_left hp_dvd_prod M))

/-- Completeness of `gamma0Cusps N`: every `γ ∈ SL(2, ℤ)` lies in the `(Γ₀(N), ⟨T⟩)` double
coset of `sl2zOfCusp s.1 s.2 hs` for some `s ∈ gamma0Cusps N`. -/
theorem exists_mem_gamma0Cusps_doubleCoset {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    ∃ (s : ℤ × ℤ) (hs : Int.gcd s.1 s.2 = 1) (g : SL(2, ℤ)) (k : ℤ),
      s ∈ gamma0Cusps N ∧ g ∈ CongruenceSubgroup.Gamma0 N ∧
        g * γ = sl2zOfCusp s.1 s.2 hs * ModularGroup.T ^ k := by
  have hN_pos : 0 < N := NeZero.pos N
  have hdet0 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.prop
    rwa [Matrix.det_fin_two] at h
  have hstep1 : ∃ g₁ ∈ CongruenceSubgroup.Gamma0 N, 0 < (g₁ * γ) 1 0 := by
    rcases lt_trichotomy (γ 1 0) 0 with hc_neg | hc_zero | hc_pos
    · refine ⟨-1, by rw [CongruenceSubgroup.Gamma0_mem]; simp, ?_⟩
      simp
      linarith
    · rw [hc_zero, mul_zero, sub_zero] at hdet0
      rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet0).imp (·.1) (·.1) with ha1 | ha_neg1
      · let g₁ := sl2zOfDetOne 1 0 (N : ℤ) 1 (by ring)
        refine ⟨g₁, by rw [CongruenceSubgroup.Gamma0_mem]; simp [g₁, sl2zOfDetOne], ?_⟩
        rw [sl2z_mul_one_zero]
        simp only [g₁, sl2zOfDetOne, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, ha1, hc_zero]
        omega
      · let g₁ := sl2zOfDetOne (-1) 0 (-(N : ℤ)) (-1) (by ring)
        refine ⟨g₁, by rw [CongruenceSubgroup.Gamma0_mem]; simp [g₁, sl2zOfDetOne], ?_⟩
        rw [sl2z_mul_one_zero]
        simp only [g₁, sl2zOfDetOne, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, ha_neg1, hc_zero]
        omega
    · exact ⟨1, (CongruenceSubgroup.Gamma0 N).one_mem, by simpa using hc_pos⟩
  obtain ⟨g₁, hg₁, hc₁_pos⟩ := hstep1
  let γ₁ := g₁ * γ
  let a₁ := γ₁ 0 0
  let c₁ := γ₁ 1 0
  have hgcd₁ := sl2z_gcd_col0 γ₁
  let d : ℕ := Nat.gcd c₁.natAbs N
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ hN_pos
  let q : ℕ := c₁.natAbs / d
  let N₁ : ℕ := N / d
  have hcq : c₁ = (d : ℤ) * (q : ℤ) := by
    have hc₁_pos' : 0 < c₁ := hc₁_pos
    rw [← Int.natAbs_of_nonneg hc₁_pos'.le, ← Nat.cast_mul,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have hN_eq : (N : ℤ) = (d : ℤ) * (N₁ : ℤ) := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hd_dvd_N]
  have hcop_q_a₁ : Int.gcd (q : ℤ) a₁ = 1 := by
    have hg : Int.gcd (q : ℤ) a₁ ∣ Int.gcd a₁ c₁ := Int.dvd_gcd (Int.gcd_dvd_right _ _)
      (dvd_trans (Int.gcd_dvd_left _ _) ⟨(d : ℤ), by rw [hcq, mul_comm]⟩)
    rw [hgcd₁] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hcop_q_N₁a₁ : Int.gcd (q : ℤ) ((N₁ : ℤ) * a₁) = 1 := by
    rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.coprime_div_gcd_div_gcd hd_pos).mul_right
      (by simpa [Int.gcd, Int.gcd_comm] using hcop_q_a₁)
  let z₀ := Int.gcdA (q : ℤ) ((N₁ : ℤ) * a₁)
  let y₀ := Int.gcdB (q : ℤ) ((N₁ : ℤ) * a₁)
  have hbez₀ : z₀ * (q : ℤ) + y₀ * ((N₁ : ℤ) * a₁) = 1 := by
    linear_combination bezout_id hcop_q_N₁a₁
  have hcop_z₀_M : Int.gcd z₀ ((N₁ : ℤ) * a₁) = 1 := by
    have hg : (Int.gcd z₀ ((N₁ : ℤ) * a₁) : ℤ) ∣ 1 := by
      rw [← hbez₀]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg)
  obtain ⟨t, hz_cop_N⟩ := exists_add_mul_gcd_eq_one hcop_z₀_M hN_pos
  let z := z₀ + t * ((N₁ : ℤ) * a₁)
  let y := y₀ - t * (q : ℤ)
  have hbez_zy : z * (q : ℤ) + y * ((N₁ : ℤ) * a₁) = 1 := by simp only [z, y]; linarith
  have hcop_z_Ny : Int.gcd z ((N : ℤ) * y) = 1 := by
    have hcop_z_y : Int.gcd z y = 1 := by
      have hg : (Int.gcd z y : ℤ) ∣ 1 := by
        rw [← hbez_zy]
        exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
          (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
      exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg)
    rw [Int.gcd, Int.natAbs_mul] at *
    exact Nat.Coprime.mul_right hz_cop_N hcop_z_y
  let g₂ := sl2zOfDetOne (Int.gcdA z ((N : ℤ) * y)) (-Int.gcdB z ((N : ℤ) * y))
    ((N : ℤ) * y) z (by linear_combination bezout_id hcop_z_Ny)
  have hg₂_mem : g₂ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [g₂, sl2zOfDetOne]
  let γ₂ := g₂ * γ₁
  have hγ₂_10 : γ₂ 1 0 = (d : ℤ) := by
    rw [sl2z_mul_one_zero]
    change g₂ 1 0 * a₁ + g₂ 1 1 * c₁ = (d : ℤ)
    simp only [g₂, sl2zOfDetOne, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      hN_eq, hcq]
    linear_combination (d : ℤ) * hbez_zy
  let a₂ := γ₂ 0 0
  have hgcd₂ : Int.gcd a₂ (d : ℤ) = 1 := by
    have h := sl2z_gcd_col0 γ₂
    rwa [hγ₂_10] at h
  let x₁ : ℕ := if a₂ % (d : ℤ) = 0 then 1 else (a₂ % (d : ℤ)).toNat
  have hx₁_Icc : x₁ ∈ Finset.Icc 1 d := by
    rw [Finset.mem_Icc]
    simp only [x₁]
    split_ifs with hmod0
    · exact ⟨le_rfl, hd_pos⟩
    · have := Int.emod_nonneg a₂ (Nat.cast_ne_zero.mpr hd_pos.ne')
      have := Int.emod_lt_of_pos a₂ (Nat.cast_pos.mpr hd_pos)
      omega
  have hx₁_mod : (x₁ : ℤ) ≡ a₂ [ZMOD (d : ℤ)] := by
    simp only [x₁]
    split_ifs with hmod0
    · have hd_eq1 : d = 1 := Nat.eq_one_of_dvd_one (hgcd₂ ▸
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hmod0)) dvd_rfl)
      rw [hd_eq1]
      simp [Int.ModEq]
    · rw [Int.ModEq, Int.toNat_of_nonneg (Int.emod_nonneg a₂ (Nat.cast_ne_zero.mpr hd_pos.ne')),
        Int.emod_emod]
  have hx₁_gcd : Nat.gcd x₁ d = 1 := by
    obtain ⟨q_m, hq_m⟩ := hx₁_mod.symm.dvd
    have ha₂_dvd : ((Nat.gcd x₁ d : ℕ) : ℤ) ∣ a₂ := by
      rw [(by linarith : a₂ = (x₁ : ℤ) - (d : ℤ) * q_m)]
      exact dvd_sub (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left x₁ d))
        (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right x₁ d)) _)
    exact Nat.eq_one_of_dvd_one (hgcd₂ ▸
      Nat.dvd_gcd (Int.ofNat_dvd_left.mp ha₂_dvd) (Nat.gcd_dvd_right x₁ d))
  let w : ℕ := Nat.gcd d (N / d)
  let r : ℕ := x₁ % w
  let S := (Finset.Icc 1 d).filter fun x ↦ Nat.gcd x d = 1 ∧ x % w = r
  have hx₁_mem_S : x₁ ∈ S := Finset.mem_filter.mpr ⟨hx₁_Icc, hx₁_gcd, rfl⟩
  have hne_S : S.Nonempty := ⟨x₁, hx₁_mem_S⟩
  let x : ℕ := S.min' hne_S
  have hx_mem_S := Finset.mem_filter.mp (Finset.min'_mem S hne_S)
  have hs_mem : ((x : ℤ), (d : ℤ)) ∈ gamma0Cusps N := by
    rw [gamma0Cusps_def, Finset.mem_biUnion]
    refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd_N, hN_pos.ne'⟩, Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_range.mpr (Nat.mod_lt x₁ (Nat.gcd_pos_of_pos_left _ hd_pos)), ?_⟩⟩
    dsimp only [gamma0CuspClassRep]
    split_ifs with h_ne
    · exact Finset.mem_singleton.mpr rfl
    · exact absurd hne_S h_ne
  have hx_mod_a₂ : (x : ℤ) ≡ a₂ [ZMOD (w : ℤ)] :=
    (by rw [Int.ModEq]; exact_mod_cast hx_mem_S.2.2 : (x : ℤ) ≡ (x₁ : ℤ) [ZMOD (w : ℤ)]).trans
      (hx₁_mod.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d (N / d))))
  have hgcd_xd : Int.gcd (x : ℤ) (d : ℤ) = 1 := by exact_mod_cast hx_mem_S.2.1
  let x_inv := Int.gcdA (x : ℤ) (d : ℤ)
  have hx_inv_mod : (x : ℤ) * x_inv ≡ 1 [ZMOD (d : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨Int.gcdB (x : ℤ) (d : ℤ), by linear_combination -bezout_id hgcd_xd⟩
  have hgcd_N₁a₂_d : Int.gcd ((N₁ : ℤ) * a₂) (d : ℤ) = w := by
    rw [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have hcop_a₂_d : Nat.Coprime a₂.natAbs d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      exact_mod_cast hgcd₂
    rw [hcop_a₂_d.gcd_mul_right_cancel N₁, Nat.gcd_comm]
  obtain ⟨k_bez, hk_bez⟩ := ((hx_mod_a₂.symm.mul_right x_inv).trans
    (hx_inv_mod.of_dvd (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d (N / d))))).dvd
  let y₃ := Int.gcdA ((N₁ : ℤ) * a₂) (d : ℤ) * k_bez
  let z₃ := 1 - (N₁ : ℤ) * y₃ * a₂
  have hz₃_mod : z₃ ≡ a₂ * x_inv [ZMOD (d : ℤ)] := by
    have h : (w : ℤ) = (N₁ : ℤ) * a₂ * Int.gcdA ((N₁ : ℤ) * a₂) (d : ℤ) +
        (d : ℤ) * Int.gcdB ((N₁ : ℤ) * a₂) (d : ℤ) := by
      have h1 := Int.gcd_eq_gcd_ab ((N₁ : ℤ) * a₂) (d : ℤ)
      rw [hgcd_N₁a₂_d] at h1
      exact_mod_cast h1
    refine Int.modEq_iff_dvd.mpr ⟨-Int.gcdB ((N₁ : ℤ) * a₂) (d : ℤ) * k_bez, ?_⟩
    simp only [z₃, y₃]
    linear_combination -hk_bez - k_bez * h
  have hd_dvd_v₃ : (d : ℤ) ∣ (z₃ * (x : ℤ) - a₂) := by
    have h1 : x_inv * (x : ℤ) ≡ 1 [ZMOD (d : ℤ)] := by simpa [mul_comm] using hx_inv_mod
    have h2 : a₂ * x_inv * (x : ℤ) ≡ a₂ * 1 [ZMOD (d : ℤ)] := by
      simpa [mul_assoc] using h1.mul_left a₂
    simpa using ((hz₃_mod.mul_right (x : ℤ)).trans h2).symm.dvd
  let u₃ := 1 + (N₁ : ℤ) * y₃ * (x : ℤ)
  let v₃ := (z₃ * (x : ℤ) - a₂) / (d : ℤ)
  have hv₃_mul : v₃ * (d : ℤ) = z₃ * (x : ℤ) - a₂ := Int.ediv_mul_cancel hd_dvd_v₃
  let g₃ := sl2zOfDetOne u₃ v₃ ((N : ℤ) * y₃) z₃
    (by rw [hN_eq]; linear_combination -((N₁ : ℤ) * y₃) * hv₃_mul)
  have hg₃_mem : g₃ ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem]
    simp [g₃, sl2zOfDetOne]
  let γ₃ := g₃ * γ₂
  have hγ₃_00 : γ₃ 0 0 = (x : ℤ) := by
    rw [sl2z_mul_zero_zero]
    simp only [g₃, sl2zOfDetOne, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hγ₂_10, hv₃_mul, u₃, z₃]
    ring
  have hγ₃_10 : γ₃ 1 0 = (d : ℤ) := by
    rw [sl2z_mul_one_zero]
    simp only [g₃, sl2zOfDetOne, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hγ₂_10, hN_eq, z₃]
    ring
  obtain ⟨k, hk⟩ := exists_eq_sl2zOfCusp_mul_T_zpow hgcd_xd hγ₃_00 hγ₃_10
  refine ⟨((x : ℤ), (d : ℤ)), hgcd_xd, g₃ * g₂ * g₁, k, hs_mem,
    (CongruenceSubgroup.Gamma0 N).mul_mem
      ((CongruenceSubgroup.Gamma0 N).mul_mem hg₃_mem hg₂_mem) hg₁, by
    simpa [γ₃, γ₂, γ₁, mul_assoc] using hk⟩

/-- Non-redundancy (disjointness of `(Γ₀(N), ⟨T⟩)` double cosets) of `gamma0Cusps N`. -/
theorem eq_of_mem_gamma0Cusps_doubleCoset {N : ℕ} [NeZero N] {s₁ s₂ : ℤ × ℤ}
    (hs₁ : s₁ ∈ gamma0Cusps N) (hs₂ : s₂ ∈ gamma0Cusps N)
    (h₁ : Int.gcd s₁.1 s₁.2 = 1) (h₂ : Int.gcd s₂.1 s₂.2 = 1)
    {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma0 N) {k : ℤ}
    (heq : g * sl2zOfCusp s₁.1 s₁.2 h₁ = sl2zOfCusp s₂.1 s₂.2 h₂ * ModularGroup.T ^ k) :
    s₁ = s₂ := by
  obtain ⟨d₁, x₁, hd₁_div, hx₁_Icc, hx₁_gcd, hs₁_eq, hx₁_min⟩ := mem_gamma0Cusps_spec hs₁
  obtain ⟨d₂, x₂, hd₂_div, hx₂_Icc, hx₂_gcd, hs₂_eq, hx₂_min⟩ := mem_gamma0Cusps_spec hs₂
  subst hs₁_eq hs₂_eq
  have hd₁_dvd := (Nat.mem_divisors.mp hd₁_div).1
  have hd₂_dvd := (Nat.mem_divisors.mp hd₂_div).1
  have hd₁_pos := Nat.pos_of_dvd_of_pos hd₁_dvd (NeZero.pos N)
  have col0 : g 0 0 * (x₁ : ℤ) + g 0 1 * (d₁ : ℤ) = (x₂ : ℤ) := by
    simpa [sl2z_mul_zero_zero, ModularGroup.coe_T_zpow] using
      congrArg (fun M : SL(2, ℤ) ↦ M 0 0) heq
  have col1 : g 1 0 * (x₁ : ℤ) + g 1 1 * (d₁ : ℤ) = (d₂ : ℤ) := by
    simpa [sl2z_mul_one_zero, ModularGroup.coe_T_zpow] using
      congrArg (fun M : SL(2, ℤ) ↦ M 1 0) heq
  obtain ⟨y, hy⟩ : (N : ℤ) ∣ g 1 0 := by
    simpa [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] using hg
  have hdet_g : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.prop
    rwa [Matrix.det_fin_two] at h
  have hcop_g11_N : Int.gcd (g 1 1) (N : ℤ) = 1 := by
    have hg_div : (Int.gcd (g 1 1) (N : ℤ) : ℤ) ∣ g 0 0 * g 1 1 - g 0 1 * g 1 0 := by
      rw [hy]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _) _)
    rw [hdet_g] at hg_div
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg_div)
  have hd_eq : d₁ = d₂ := by
    obtain ⟨q_d, hq_d⟩ := (Int.modEq_iff_dvd.mpr
      ⟨-y * (x₁ : ℤ), by linear_combination col1 - hy * (x₁ : ℤ)⟩ :
        (d₂ : ℤ) ≡ g 1 1 * (d₁ : ℤ) [ZMOD (N : ℤ)]).dvd
    have h12 : d₁ ∣ d₂ := by
      rw [← Int.ofNat_dvd]
      refine ⟨g 1 1 - ((N / d₁ : ℕ) : ℤ) * q_d, ?_⟩
      have hN1 : (N : ℤ) = (d₁ : ℤ) * ((N / d₁ : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hd₁_dvd]
      calc (d₂ : ℤ) = g 1 1 * (d₁ : ℤ) - (N : ℤ) * q_d := by linarith [hq_d]
        _ = (d₁ : ℤ) * (g 1 1 - ((N / d₁ : ℕ) : ℤ) * q_d) := by rw [hN1]; ring
    have h21 : d₂ ∣ d₁ := by
      have hg_dvd : (d₂ : ℤ) ∣ g 1 1 * (d₁ : ℤ) := ⟨1 + ((N / d₂ : ℕ) : ℤ) * q_d, by
        have hN2 : (N : ℤ) = (d₂ : ℤ) * ((N / d₂ : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hd₂_dvd]
        calc g 1 1 * (d₁ : ℤ) = (d₂ : ℤ) + (N : ℤ) * q_d := by linarith [hq_d]
          _ = (d₂ : ℤ) * (1 + ((N / d₂ : ℕ) : ℤ) * q_d) := by rw [hN2]; ring⟩
      have hcop_N_g11 : Nat.Coprime N (g 1 1).natAbs := by
        rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
        simpa [Int.gcd] using hcop_g11_N
      have hdvd_nat : d₂ ∣ (g 1 1).natAbs * d₁ := by
        have h := Int.ofNat_dvd_left.mp hg_dvd
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h
      exact (hcop_N_g11.coprime_dvd_left hd₂_dvd).dvd_of_dvd_mul_left hdvd_nat
    exact Nat.dvd_antisymm h12 h21
  subst hd_eq
  let N₁ := N / d₁
  have hN_eq : (N : ℤ) = (d₁ : ℤ) * (N₁ : ℤ) := by rw [← Nat.cast_mul, Nat.mul_div_cancel' hd₁_dvd]
  have hg11_eq : g 1 1 = 1 - (N₁ : ℤ) * y * (x₁ : ℤ) := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd₁_pos.ne')
    linear_combination col1 - (x₁ : ℤ) * hy - y * (x₁ : ℤ) * hN_eq
  let w := Nat.gcd d₁ N₁
  have hw_dvd_d₁ : (w : ℤ) ∣ (d₁ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left d₁ N₁)
  have hw_dvd_N₁ : (w : ℤ) ∣ (N₁ : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right d₁ N₁)
  have hg11_mod_w : g 1 1 ≡ 1 [ZMOD (w : ℤ)] := by
    obtain ⟨m_w, hm_w⟩ := hw_dvd_N₁
    exact Int.modEq_iff_dvd.mpr
      ⟨m_w * y * (x₁ : ℤ), by linear_combination -hg11_eq + y * (x₁ : ℤ) * hm_w⟩
  have hg00_mod_w : g 0 0 ≡ 1 [ZMOD (w : ℤ)] := by
    have h00_11 : g 0 0 * g 1 1 ≡ 1 [ZMOD (w : ℤ)] := by
      obtain ⟨m_d, hm_d⟩ := hw_dvd_d₁
      rw [hy, hN_eq] at hdet_g
      exact Int.modEq_iff_dvd.mpr ⟨-(g 0 1 * m_d * (N₁ : ℤ) * y),
        by linear_combination -hdet_g - g 0 1 * (N₁ : ℤ) * y * hm_d⟩
    simpa using (hg11_mod_w.symm.mul_left (g 0 0)).trans h00_11
  have hx_mod_w : (x₂ : ℤ) ≡ (x₁ : ℤ) [ZMOD (w : ℤ)] := by
    have h1 : (x₂ : ℤ) ≡ g 0 0 * (x₁ : ℤ) [ZMOD (w : ℤ)] := by
      obtain ⟨m_d, hm_d⟩ := hw_dvd_d₁
      refine Int.modEq_iff_dvd.mpr ⟨-(g 0 1 * m_d), ?_⟩
      calc g 0 0 * (x₁ : ℤ) - (x₂ : ℤ) = -(g 0 1 * (d₁ : ℤ)) := by linarith [col0]
        _ = (w : ℤ) * -(g 0 1 * m_d) := by rw [hm_d]; ring
    simpa using h1.trans (hg00_mod_w.mul_right (x₁ : ℤ))
  have hmod_nat : x₂ % w = x₁ % w := by
    rw [Int.ModEq] at hx_mod_w
    exact_mod_cast hx_mod_w
  simp [le_antisymm (hx₁_min x₂ hx₂_Icc hx₂_gcd hmod_nat)
    (hx₂_min x₁ hx₁_Icc hx₁_gcd hmod_nat.symm)]

end ModularForm

end

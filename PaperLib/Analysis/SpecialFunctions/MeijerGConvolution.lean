module

public import PaperLib.Analysis.SpecialFunctions.MeijerG
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Meijer $G$-Function Logarithmic Convolutions and Gamma Moments

This module extends `PaperLib.Analysis.SpecialFunctions.MeijerG` with parameter-permutation
invariance for `Real.meijerG`, the rational--incomplete-Gamma Mellin convolution
$\int_0^\infty (z + 1)^{-1}\,\Gamma(\alpha, \omega z)\,\mathrm{d}z = G^{3,1}_{2,3}(\omega \mid
0, 1 ; 0, 0, \alpha)$ (Prudnikov, Brychkov, and Marichev, Vol. 3, 2.10.3.2), and closed-form
expectations of $\ln(1 + c X)$ and $\ln(1 + c X^2)$ when $X \sim \mathrm{Gamma}(a, r)$.

## Main declarations

* `Real.meijerG_comp_equiv_right`: permutation invariance of `Real.meijerG` under active-block
  reordering of the lower parameter vector `b`.
* `Real.integrableOn_one_add_inv_mul_upperIncompleteGamma`,
  `Real.integral_one_add_inv_mul_upperIncompleteGamma`: integrability and closed-form
  $G^{3,1}_{2,3}(\omega)$ evaluation of $\int_0^\infty (z + 1)^{-1}\Gamma(\alpha, \omega z)\,dz$.
* `ProbabilityTheory.integrable_log_one_add_mul_gammaMeasure`,
  `ProbabilityTheory.integral_log_one_add_mul_gammaMeasure`: integrability and $G^{3,1}_{2,3}$
  evaluation of $\mathbb{E}[\ln(1 + c X)]$ for $X \sim \mathrm{Gamma}(a, r)$.
* `ProbabilityTheory.integrable_log_one_add_mul_sq_gammaMeasure`,
  `ProbabilityTheory.integral_log_one_add_mul_sq_gammaMeasure`: integrability and $G^{5,1}_{3,5}$
  evaluation of $\mathbb{E}[\ln(1 + c X^2)]$ for $X \sim \mathrm{Gamma}(a, r)$.
* `ProbabilityTheory.integral_log_one_add_mul_gammaMeasure_pos`,
  `ProbabilityTheory.integral_log_one_add_mul_sq_gammaMeasure_pos`,
  `Real.meijerG_three_one_pos`: strict positivity results for the Gamma logarithmic moments and
  $G^{3,1}_{2,3}$.
* `Real.meijerGSeparated_three_one_iff`, `Real.not_meijerGSeparated_three_one_neg_one`: exact
  pole-separation criterion (`-1 < α`) for $G^{3,1}_{2,3}(\omega \mid 0, 1 ; 0, 0, \alpha)$ and its
  failure at the boundary $\alpha = -1$.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Real

/-! ### Parameter-permutation invariance of `Real.meijerG` -/

private lemma meijerGKernel_comp_equiv_right (m n : ℕ) {p q : ℕ} (a : Fin p → ℂ)
    (b : Fin q → ℂ) (σ : Equiv.Perm (Fin q))
    (hσ : ∀ k : Fin q, (σ k).val < m ↔ k.val < m) (u : ℂ) :
    Complex.meijerGKernel m n a (b ∘ σ) u = Complex.meijerGKernel m n a b u := by
  rw [Complex.meijerGKernel_def, Complex.meijerGKernel_def]
  congr 1
  conv_rhs => rw [← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, hσ k]

private lemma meijerGSeparated_comp_equiv_right_iff {m n p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} (σ : Equiv.Perm (Fin q))
    (hσ : ∀ k : Fin q, (σ k).val < m ↔ k.val < m) :
    MeijerGSeparated m n a (b ∘ σ) ↔ MeijerGSeparated m n a b := by
  simp only [meijerGSeparated_iff]
  constructor
  · rintro ⟨hmq, hnp, h⟩
    refine ⟨hmq, hnp, fun j k hj hk ↦ ?_⟩
    have h' := h j (σ.symm k) hj ((hσ (σ.symm k)).mp (by simpa using hk))
    simpa using h'
  · rintro ⟨hmq, hnp, h⟩
    exact ⟨hmq, hnp, fun j k hj hk ↦ h j (σ k) hj ((hσ k).mpr hk)⟩

private lemma meijerGAbscissa_comp_equiv_right {m n p q : ℕ} {a : Fin p → ℝ}
    {b : Fin q → ℝ} (σ : Equiv.Perm (Fin q))
    (hσ : ∀ k : Fin q, (σ k).val < m ↔ k.val < m) :
    meijerGAbscissa m n a (b ∘ σ) = meijerGAbscissa m n a b := by
  let sm : Finset (Fin q) := Finset.univ.filter (fun k : Fin q ↦ k.val < m)
  have hsup : ∀ hsm : sm.Nonempty,
      sm.sup' hsm (fun k ↦ -(b ∘ σ) k) = sm.sup' hsm (fun k ↦ -b k) := fun hsm ↦ by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro k hk
      have hmem : σ k ∈ sm := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hσ k).mpr (Finset.mem_filter.mp hk).2⟩
      exact Finset.le_sup' (fun i : Fin q ↦ -b i) hmem
    · rw [Finset.sup'_le_iff]
      intro k hk
      have hmem : σ.symm k ∈ sm := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hσ (σ.symm k)).mp (by simpa using (Finset.mem_filter.mp hk).2)⟩
      have hle := Finset.le_sup' (fun i : Fin q ↦ -(b ∘ σ) i) hmem
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hle
  rw [meijerGAbscissa_def, meijerGAbscissa_def]
  dsimp only
  split_ifs with hsm hsn
  · congr 1; congr 1
    exact hsup hsm
  · congr 1
    exact hsup hsm
  · rfl
  · rfl

/-- Permutation invariance of `Real.meijerG`: reordering the lower parameter vector `b` by an
equivalence `σ : Equiv.Perm (Fin q)` that stabilizes `{k : Fin q | k.val < m}` leaves
`Real.meijerG m n a b z` unchanged. -/
theorem meijerG_comp_equiv_right (m n : ℕ) {p q : ℕ} (a : Fin p → ℝ) (b : Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) (hσ : ∀ k : Fin q, (σ k).val < m ↔ k.val < m) (z : ℝ) :
    meijerG m n a (b ∘ σ) z = meijerG m n a b z := by
  rw [meijerG_def, meijerG_def]
  have hsep := meijerGSeparated_comp_equiv_right_iff (m := m) (n := n) (a := a) (b := b) σ hσ
  have habs := meijerGAbscissa_comp_equiv_right (m := m) (n := n) (a := a) (b := b) σ hσ
  have hK : Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ ((b ∘ σ) k : ℂ)) =
      Complex.meijerGKernel m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) := by
    ext u
    exact meijerGKernel_comp_equiv_right m n (fun j ↦ (a j : ℂ)) (fun k ↦ (b k : ℂ)) σ hσ u
  simp only [hsep, habs, hK]

/-! ### Rational--incomplete-Gamma Mellin convolution for $G^{3,1}_{2,3}$ -/

private lemma measurable_cpow_pair_conv {α : Type*} [MeasurableSpace α] {f g : α → ℂ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a ↦ f a ^ g a := by
  simp_rw [Complex.cpow_def]
  exact Measurable.ite (hf (measurableSet_singleton 0))
    (Measurable.ite (hg (measurableSet_singleton 0)) measurable_const measurable_const)
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul hg))

private lemma measurable_cpow_const_ofReal_conv (c : ℂ) : Measurable fun x : ℝ ↦ (x : ℂ) ^ c :=
  measurable_cpow_pair_conv Complex.continuous_ofReal.measurable measurable_const

private lemma continuous_one_add_max_inv : Continuous fun x : ℝ ↦ (1 : ℝ) + max x 0 :=
  continuous_const.add (continuous_id.max continuous_const)

private lemma continuous_gamma_vertical_conv {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  refine continuous_iff_continuousAt.mpr fun t ↦
    (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
  have hr := congrArg Complex.re hm
  simp at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma abs_deriv_smul_beta_pullback_one (u : ℂ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    |((1 - v) ^ 2)⁻¹| •
      (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1) * (((1 + v / (1 - v)) ^ (-1 : ℝ) : ℝ) : ℂ)) =
        (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((1 : ℂ) - u - 1) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv.2
  have h1v_eq : (1 - (v : ℂ)) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
  have h1v_ne : (1 - (v : ℂ)) ≠ 0 := h1v_eq ▸ Complex.ofReal_ne_zero.mpr h1v.ne'
  have hpow_re : (1 + v / (1 - v)) ^ (-1 : ℝ) = (1 - v) ^ (1 : ℝ) := by
    rw [show 1 + v / (1 - v) = (1 - v)⁻¹ by field_simp; ring,
      inv_rpow h1v.le, ← rpow_neg h1v.le, neg_neg]
  have hdiv_c : (((v / (1 - v) : ℝ) : ℂ) ^ (u - 1)) =
      (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ (-(u - 1)) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hv.1.le (inv_nonneg.mpr h1v.le), Complex.ofReal_inv,
      ← h1v_eq, Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun harg ↦ absurd
        (by rw [h1v_eq, Complex.arg_ofReal_of_nonneg h1v.le] at harg; exact harg)
        Real.pi_ne_zero.symm, ← Complex.cpow_neg]
  rw [Complex.real_smul, abs_of_nonneg (by positivity), hpow_re, Complex.ofReal_cpow h1v.le,
    ← h1v_eq, Complex.ofReal_inv, Complex.ofReal_pow, h1v_eq, ← h1v_eq,
    show ((1 - (v : ℂ)) ^ 2)⁻¹ = (1 - (v : ℂ)) ^ (-2 : ℂ) by
      rw [← Complex.cpow_ofNat, ← Complex.cpow_neg],
    hdiv_c, mul_left_comm ((1 - (v : ℂ)) ^ (-2 : ℂ)), mul_assoc,
    ← Complex.cpow_add _ _ h1v_ne, ← Complex.cpow_add _ _ h1v_ne]
  congr 2
  push_cast
  ring

private lemma hasMellin_one_add_max_inv {u : ℂ} (hu0 : 0 < u.re) (hu1 : u.re < 1) :
    HasMellin (fun x : ℝ ↦ (((1 + max x 0) ^ (-1 : ℝ) : ℝ) : ℂ)) u
      (Complex.Gamma u * Complex.Gamma (1 - u)) := by
  have h1u : 0 < ((1 : ℂ) - u).re := by simp [Complex.sub_re]; linarith
  have hcont : Continuous fun x : ℝ ↦ (1 + max x 0) ^ (-1 : ℝ) :=
    continuous_one_add_max_inv.rpow_const fun x ↦ Or.inl (by linarith [le_max_right x (0 : ℝ)])
  refine ⟨?_, ?_⟩
  · refine (TauCeti.integrableOn_rpow_mul_one_add_rpow hu0 (show 0 < 1 - u.re by linarith)).mono'
      ((measurable_cpow_const_ofReal_conv (u - 1)).mul
        (Complex.continuous_ofReal.measurable.comp hcont.measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re,
      Complex.one_re, max_eq_left hx.le, Complex.norm_real,
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _)]
    exact le_of_eq (by ring_nf)
  · rw [mellin]
    have hcongr : ∫ x in Ioi (0 : ℝ),
        (x : ℂ) ^ (u - 1) • (((1 + max x 0) ^ (-1 : ℝ) : ℝ) : ℂ) =
        ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (u - 1) * (((1 + x) ^ (-1 : ℝ) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [smul_eq_mul, max_eq_left hx.le]
    have hchart : (fun v : ℝ ↦ v / (1 - v)) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
      rw [TauCeti.image_div_one_sub_Ioo (u0 := 0) zero_lt_one]
      norm_num
    have hbeta : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ (u - 1) * (1 - (v : ℂ)) ^ ((1 : ℂ) - u - 1) =
        Complex.betaIntegral u (1 - u) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      exact setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hcongr, ← hchart,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
        (fun v hv ↦ (TauCeti.hasDerivAt_div_one_sub hv.2.ne).hasDerivWithinAt)
        (TauCeti.strictMonoOn_div_one_sub.injOn.mono Ioo_subset_Iio_self),
      setIntegral_congr_fun measurableSet_Ioo (fun v hv ↦ abs_deriv_smul_beta_pullback_one u hv),
      hbeta]
    have hmul := Complex.Gamma_mul_Gamma_eq_betaIntegral hu0 h1u
    rw [add_sub_cancel, Complex.Gamma_one, one_mul] at hmul
    exact hmul.symm

private lemma verticalIntegrable_gamma_mul_one_sub {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Complex.VerticalIntegrable (fun u : ℂ ↦ Complex.Gamma u * Complex.Gamma (1 - u)) σ := by
  have h1 : Integrable (fun t : ℝ ↦ Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I)) volume :=
    Complex.verticalIntegrable_Gamma fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont2 : Continuous (fun t : ℝ ↦
      Complex.Gamma ((1 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))) :=
    ((continuous_gamma_vertical_conv (show 0 < 1 - σ by linarith)).comp continuous_neg).congr
      fun _ ↦ congrArg Complex.Gamma (by push_cast; ring)
  refine (h1.norm.const_mul (Real.Gamma (1 - σ))).mono'
    (h1.aestronglyMeasurable.mul hcont2.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul, mul_comm]
  have hre : 0 < (((1 : ℂ) - ((σ : ℂ) + (t : ℂ) * Complex.I))).re := by
    simp [Complex.sub_re]
    linarith
  exact mul_le_mul_of_nonneg_right
    (by simpa [Complex.sub_re] using Complex.norm_Gamma_le_Gamma_re hre) (norm_nonneg _)

private lemma one_add_inv_eq_vertical_integral_conv {σ z : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) :
    ((z + 1)⁻¹ : ℂ) = (1 / (2 * Real.pi) : ℝ) •
      ∫ t : ℝ, (z : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) *
        (Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          Complex.Gamma (1 - ((σ : ℂ) + (t : ℂ) * Complex.I))) := by
  let f : ℝ → ℂ := fun x ↦ (((1 + max x 0) ^ (-1 : ℝ) : ℝ) : ℂ)
  let σ' : ℝ := 1 - σ
  have h1σ_pos : 0 < σ' := by dsimp [σ']; linarith
  have h1σ_lt : σ' < 1 := by dsimp [σ']; linarith
  have hmellin : ∀ t : ℝ, mellin f ((σ' : ℂ) + (t : ℂ) * Complex.I) =
      Complex.Gamma ((σ' : ℂ) + (t : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((σ' : ℂ) + (t : ℂ) * Complex.I)) := fun t ↦
    (hasMellin_one_add_max_inv (u := (σ' : ℂ) + (t : ℂ) * Complex.I)
      (by simp [h1σ_pos]) (by simp [h1σ_lt])).2
  have hcont : ContinuousAt f z :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuous_one_add_max_inv.rpow_const fun x ↦
        Or.inl (by linarith [le_max_right x (0 : ℝ)])).continuousAt)
  have hinv := mellinInv_mellin_eq σ' f hz
    (hasMellin_one_add_max_inv (u := (σ' : ℂ)) (by simpa using h1σ_pos) (by simpa using h1σ_lt)).1
    ((verticalIntegrable_gamma_mul_one_sub h1σ_pos h1σ_lt).congr
      (Eventually.of_forall fun t ↦ (hmellin t).symm))
    hcont
  have hf_z : f z = ((z + 1)⁻¹ : ℂ) := by
    simp [f, max_eq_left hz.le, rpow_neg_one, add_comm]
  rw [← hf_z, ← hinv, mellinInv]
  congr 1
  simp_rw [hmellin, smul_eq_mul]
  let G : ℝ → ℂ := fun t ↦ (z : ℂ) ^ (-((σ' : ℂ) + (t : ℂ) * Complex.I)) *
    (Complex.Gamma ((σ' : ℂ) + (t : ℂ) * Complex.I) *
      Complex.Gamma (1 - ((σ' : ℂ) + (t : ℂ) * Complex.I)))
  rw [← MeasureTheory.integral_neg_eq_self G volume]
  refine congrArg (fun g : ℝ → ℂ ↦ ∫ t : ℝ, g t) (funext fun t ↦ ?_)
  dsimp only [G, σ']
  rw [show -(((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 by push_cast; ring,
      show (((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
        1 - ((σ : ℂ) + (t : ℂ) * Complex.I) by push_cast; ring,
      show 1 - (1 - ((σ : ℂ) + (t : ℂ) * Complex.I)) = (σ : ℂ) + (t : ℂ) * Complex.I by ring,
      mul_comm (Complex.Gamma (1 - _))]

private lemma hasMellin_upperIncompleteGamma_mul {α ω : ℝ} {u : ℂ} (hα : 0 < α) (hω : 0 < ω)
    (hu : 0 < u.re) :
    HasMellin (fun z : ℝ ↦ (upperIncompleteGamma α (ω * z) : ℂ)) u
      ((ω : ℂ) ^ (-u) * (Complex.Gamma ((α : ℂ) + u) / u)) := by
  let h : ℝ → ℂ := fun x ↦ (upperIncompleteGamma α x : ℂ)
  have hconv : MellinConvergent (fun z : ℝ ↦ h (ω * z)) u :=
    (MellinConvergent.comp_mul_left hω).mpr (hasMellin_upperIncompleteGamma hα hu).1
  refine ⟨hconv, ?_⟩
  rw [show mellin (fun z : ℝ ↦ (upperIncompleteGamma α (ω * z) : ℂ)) u =
        mellin (fun z : ℝ ↦ h (ω * z)) u from rfl,
    mellin_comp_mul_left h u hω,
    mellin_upperIncompleteGamma hα hu,
    smul_eq_mul]

/-- Integrability of $z \mapsto (z + 1)^{-1}\,\Gamma(\alpha, \omega z)$ on $(0, \infty)$ for
$\alpha > 0$ and $\omega > 0$. -/
theorem integrableOn_one_add_inv_mul_upperIncompleteGamma {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    IntegrableOn (fun z : ℝ ↦ (z + 1)⁻¹ * upperIncompleteGamma α (ω * z)) (Ioi 0) := by
  refine (hasMellin_upperIncompleteGamma_mul hα hω (u := (1 / 2 : ℂ)) (by norm_num)).1.norm.mono'
    (((measurable_id.add measurable_const).inv).mul
      ((continuous_upperIncompleteGamma hα).measurable.comp
        (measurable_const.mul measurable_id))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
  have hnonneg : 0 ≤ upperIncompleteGamma α (ω * z) := upperIncompleteGamma_nonneg α _
  have hle_inv : (z + 1)⁻¹ ≤ z ^ ((1 / 2 : ℝ) - 1) := by
    have hinv : (z + 1)⁻¹ ≤ (Real.sqrt z)⁻¹ := inv_anti₀ (Real.sqrt_pos.mpr hz)
      (by nlinarith [sq_nonneg (Real.sqrt z - 1), Real.sq_sqrt hz.le, Real.sqrt_pos.mpr hz])
    rwa [Real.sqrt_eq_rpow, ← rpow_neg hz.le, show -(1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by ring] at hinv
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hnonneg), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos hz, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  simpa using mul_le_mul_of_nonneg_right hle_inv hnonneg

private lemma meijerGKernel_three_one_mul_prefactor {α ω : ℝ} {u : ℂ} (hu : 0 < u.re) :
    ((ω : ℂ) ^ (-u) *
      Complex.meijerGKernel 3 1 (fun j ↦ ((![0, 1] j : ℝ) : ℂ))
        (fun k ↦ ((![0, 0, α] k : ℝ) : ℂ)) u) =
      ((ω : ℂ) ^ (-u) * (Complex.Gamma ((α : ℂ) + u) / u)) *
        (Complex.Gamma u * Complex.Gamma (1 - u)) := by
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu
  have hΓu : Complex.Gamma u ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hu
  rw [Complex.meijerGKernel_def]
  have hprod3 : (∏ k : Fin 3, if k.val < 3 then
        Complex.Gamma (((![0, 0, α] k : ℝ) : ℂ) + u)
      else (Complex.Gamma (1 - ((![0, 0, α] k : ℝ) : ℂ) - u))⁻¹) =
      Complex.Gamma u * Complex.Gamma u * Complex.Gamma ((α : ℂ) + u) := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
      Nat.lt_succ_self, show (0 : ℕ) < 3 by decide, show 0 + 1 < 3 by decide, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Complex.ofReal_zero, zero_add, mul_one]
    ring
  have hprod2 : (∏ j : Fin 2, if j.val < 1 then
        Complex.Gamma (1 - ((![0, 1] j : ℝ) : ℂ) - u)
      else (Complex.Gamma (((![0, 1] j : ℝ) : ℂ) + u))⁻¹) =
      Complex.Gamma (1 - u) * (u * Complex.Gamma u)⁻¹ := by
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.isValue, Fin.val_zero, Fin.val_succ,
      zero_lt_one, show ¬ (0 + 1 < 1) by decide, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Complex.ofReal_zero, sub_zero, Complex.ofReal_one, mul_one]
    rw [add_comm (1 : ℂ) u, Complex.Gamma_add_one u hu_ne]
  rw [hprod3, hprod2]
  field_simp [hu_ne, hΓu]

/-- **Rational--incomplete-Gamma Mellin convolution** (Prudnikov, Brychkov, and Marichev, Vol. 3,
2.10.3.2): for all $\alpha > 0$ and $\omega > 0$,
$\int_0^\infty (z + 1)^{-1}\,\Gamma(\alpha, \omega z)\,\mathrm{d}z =
 G^{3,1}_{2,3}(\omega \mid 0, 1 ; 0, 0, \alpha)$. -/
theorem integral_one_add_inv_mul_upperIncompleteGamma {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    ∫ z in Ioi (0 : ℝ), (z + 1)⁻¹ * upperIncompleteGamma α (ω * z) =
      meijerG 3 1 ![0, 1] ![0, 0, α] ω := by
  let a₃ : Fin 2 → ℝ := ![0, 1]
  let b₃ : Fin 3 → ℝ := ![0, 0, α]
  have hsep : MeijerGSeparated 3 1 a₃ b₃ := by
    rw [meijerGSeparated_iff]
    refine ⟨le_rfl, by decide, fun j k hj _ ↦ ?_⟩
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    fin_cases k <;> simp [a₃, b₃]; linarith
  have hvalid := meijerGValidAbscissa_iff.mp (meijerGValidAbscissa_meijerGAbscissa hsep)
  set σ : ℝ := meijerGAbscissa 3 1 a₃ b₃
  have hσ0 : 0 < σ := by simpa [b₃] using hvalid.2.2.1 0 (by decide)
  have hσ1 : σ < 1 := by simpa [a₃] using hvalid.2.2.2 0 (by decide)
  let g : ℝ → ℂ := fun z ↦ (upperIncompleteGamma α (ω * z) : ℂ)
  let u : ℝ → ℂ := fun t ↦ (σ : ℂ) + (t : ℂ) * Complex.I
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let Φ : ℝ → ℝ → ℂ := fun z t ↦
    ((z : ℂ) ^ (u t - 1) * g z) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t))
  have hA : Integrable (fun z : ℝ ↦ ‖(z : ℂ) ^ ((σ : ℂ) - 1) • g z‖) μ :=
    (hasMellin_upperIncompleteGamma_mul hα hω (u := (σ : ℂ)) (by simpa using hσ0)).1.norm
  have hB : Integrable (fun t : ℝ ↦ ‖Complex.Gamma (u t) * Complex.Gamma (1 - u t)‖) volume :=
    (verticalIntegrable_gamma_mul_one_sub hσ0 hσ1).norm
  have hmeas_Φ : AEStronglyMeasurable (Function.uncurry Φ) (μ.prod volume) := by
    have hm1 : Measurable g := Complex.continuous_ofReal.measurable.comp
      ((continuous_upperIncompleteGamma hα).measurable.comp (measurable_const.mul measurable_id))
    have hm_u : Measurable u :=
      measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const)
    have hcont_G2 : Continuous (fun t : ℝ ↦ Complex.Gamma (1 - u t)) :=
      ((continuous_gamma_vertical_conv (show 0 < 1 - σ by linarith)).comp continuous_neg).congr
        fun _ ↦ congrArg Complex.Gamma (by dsimp [u]; push_cast; ring)
    exact (((measurable_cpow_pair_conv (Complex.continuous_ofReal.measurable.comp measurable_fst)
        ((hm_u.comp measurable_snd).sub measurable_const)).mul (hm1.comp measurable_fst)).mul
      (((continuous_gamma_vertical_conv hσ0).measurable.mul hcont_G2.measurable).comp
        measurable_snd)).aestronglyMeasurable
  have hint_Φ : Integrable (Function.uncurry Φ) (μ.prod volume) := by
    refine (hA.mul_prod hB).mono' hmeas_Φ ?_
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioi)] with p (hp : 0 < p.1)
    simp only [Function.uncurry, Φ, smul_eq_mul, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hp, u, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, Complex.one_re, add_zero]
    exact le_rfl
  have hleft : (1 / (2 * Real.pi) : ℝ) • (∫ z, ∫ t : ℝ, Φ z t ∂volume ∂μ) =
      ((∫ z in Ioi (0 : ℝ), (z + 1)⁻¹ * upperIncompleteGamma α (ω * z) : ℝ) : ℂ) := by
    have hcongr : ∫ z, (∫ t : ℝ, Φ z t) ∂μ = ∫ z in Ioi (0 : ℝ), ((2 * Real.pi : ℝ) : ℂ) *
        (((z + 1)⁻¹ * upperIncompleteGamma α (ω * z) : ℝ) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : 0 < z) ↦ ?_
      have hpull : ∫ t : ℝ, Φ z t = g z * ∫ t : ℝ, (z : ℂ) ^ (u t - 1) *
          (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) := by
        rw [show (fun t : ℝ ↦ Φ z t) = fun t ↦
          g z * ((z : ℂ) ^ (u t - 1) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t))) from
          funext fun _ ↦ by dsimp only [Φ]; ring, integral_const_mul]
      have hvert_z := one_add_inv_eq_vertical_integral_conv hσ0 hσ1 hz
      rw [Complex.real_smul, one_div, Complex.ofReal_inv] at hvert_z
      have hint_z : ∫ t : ℝ, (z : ℂ) ^ (u t - 1) *
          (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) =
          ((2 * Real.pi : ℝ) : ℂ) * ((z + 1)⁻¹ : ℂ) := by
        rw [hvert_z, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)),
          one_mul]
      rw [hpull, hint_z]
      dsimp only [g]
      push_cast
      ring
    rw [hcongr, integral_const_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      one_div_mul_cancel (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
    exact integral_ofReal (μ := μ) (f := fun z ↦ (z + 1)⁻¹ * upperIncompleteGamma α (ω * z))
  have hright : (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, ∫ z, Φ z t ∂μ) =
      mellinInv σ (Complex.meijerGKernel 3 1 (fun j ↦ (a₃ j : ℂ)) (fun k ↦ (b₃ k : ℂ))) ω := by
    have hinner : ∀ t : ℝ, ∫ z, Φ z t ∂μ = (ω : ℂ) ^ (-u t) *
        Complex.meijerGKernel 3 1 (fun j ↦ (a₃ j : ℂ)) (fun k ↦ (b₃ k : ℂ)) (u t) := fun t ↦ by
      have hu_re : 0 < (u t).re := by simp [u, hσ0]
      change ∫ z in Ioi (0 : ℝ),
          ((z : ℂ) ^ (u t - 1) • g z) * (Complex.Gamma (u t) * Complex.Gamma (1 - u t)) = _
      rw [integral_mul_const]
      exact ((congrArg (· * _) (hasMellin_upperIncompleteGamma_mul hα hω hu_re).2).trans
        (meijerGKernel_three_one_mul_prefactor hu_re).symm)
    simp_rw [hinner]
    rw [mellinInv, Complex.real_smul, Complex.real_smul, one_div, Complex.ofReal_inv]
    simp only [smul_eq_mul, u]
  have hre := congrArg Complex.re
    (hleft.symm.trans ((congrArg _ (MeasureTheory.integral_integral_swap hint_Φ)).trans hright))
  rwa [Complex.ofReal_re, ← meijerG_of_pos hω hsep] at hre

end Real

namespace ProbabilityTheory

open Real

/-! ### Gamma logarithmic moments in terms of `Real.meijerG` -/

private lemma integral_Ioc_inv_one_add {y : ℝ} (hy : 0 ≤ y) :
    ∫ z in Ioc (0 : ℝ) y, (z + 1)⁻¹ = Real.log (1 + y) := by
  rw [← intervalIntegral.integral_of_le hy]
  have hderiv : ∀ z ∈ uIcc 0 y, HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (z + 1)⁻¹ z := by
    intro z hz
    rw [uIcc_of_le hy] at hz
    have hpos : 0 < 1 + z := by linarith [hz.1]
    have h := (Real.hasDerivAt_log hpos.ne').comp z ((hasDerivAt_id z).const_add 1)
    have h' : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + z)⁻¹ z := by
      simpa [Function.comp_def, mul_one] using h
    rwa [add_comm 1 z] at h'
  have hint : IntervalIntegrable (fun z : ℝ ↦ (z + 1)⁻¹) volume 0 y := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_inv₀.comp (continuous_id.add continuous_const).continuousOn fun z hz h0 ↦ ?_
    rw [uIcc_of_le hy] at hz
    have h0' : z + 1 = 0 := h0
    linarith [hz.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma integrableOn_rpow_mul_exp_neg_mul_log_one_add {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u)) (Ioi 0) := by
  refine
    ((integrableOn_rpow_mul_exp_neg_Ioi_of_pos (by linarith : 0 < a + 1) le_rfl).const_mul c).mono'
    (((continuousOn_id.rpow_const fun u (hu : u ∈ Ioi 0) ↦ Or.inl hu.ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (Real.continuousOn_log.comp
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun u (hu : u ∈ Ioi 0) ↦ (by have : 0 < u := hu; positivity : 0 < 1 + c * u).ne')
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hlog_nonneg : 0 ≤ Real.log (1 + c * u) := Real.log_nonneg (by nlinarith)
  have hlog_le : Real.log (1 + c * u) ≤ c * u := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c * u)]
  have hnonneg : 0 ≤ u ^ (a - 1) * Real.exp (-u) :=
    mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hnonneg hlog_nonneg)]
  calc u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u)
      ≤ u ^ (a - 1) * Real.exp (-u) * (c * u) := mul_le_mul_of_nonneg_left hlog_le hnonneg
    _ = c * ((u ^ (a - 1) * u) * Real.exp (-u)) := by ring
    _ = c * (u ^ ((a + 1) - 1) * Real.exp (-u)) := by
        rw [← Real.rpow_add_one hu.ne' (a - 1)]
        congr 2; ring_nf

private lemma integral_Ioi_rpow_mul_exp_neg_mul_log_one_add {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u) =
      Real.meijerG 3 1 ![0, 1] ![0, 0, a] c⁻¹ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ c⁻¹ * p.2 < p.1}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul continuous_snd) continuous_fst)).measurableSet
  let F : ℝ → ℝ → ENNReal := fun u z ↦ S.indicator (fun p ↦
    ENNReal.ofReal ((p.2 + 1)⁻¹ * (p.1 ^ (a - 1) * Real.exp (-p.1)))) (u, z)
  have hF : Measurable (Function.uncurry F) := Measurable.indicator
    (ENNReal.continuous_ofReal.measurable.comp
      (((measurable_snd.add measurable_const).inv).mul
        ((measurable_fst.pow_const (a - 1)).mul (Real.measurable_exp.comp measurable_fst.neg))))
    hS
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ) hF.aemeasurable
  have hlhs : ∫⁻ u : ℝ, ∫⁻ z : ℝ, F u z ∂μ ∂μ =
      ENNReal.ofReal (∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u)) := by
    have hinner : ∀ u : ℝ, u ∈ Ioi (0 : ℝ) → ∫⁻ z : ℝ, F u z ∂μ =
        ENNReal.ofReal (u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u)) := fun u hu ↦ by
      have hsub : (fun z : ℝ ↦ F u z) = (Ioo 0 (c * u)).indicator
          (fun z ↦ ENNReal.ofReal ((z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))) := by
        ext z
        by_cases hz : z ∈ Ioo 0 (c * u)
        · have hzS : (u, z) ∈ S := ⟨hz.1, by
            calc c⁻¹ * z < c⁻¹ * (c * u) := mul_lt_mul_of_pos_left hz.2 (inv_pos.mpr hc)
              _ = u := inv_mul_cancel_left₀ hc.ne' u⟩
          dsimp only [F]
          rw [indicator_of_mem hzS, indicator_of_mem hz]
        · have hzS : (u, z) ∉ S := fun h ↦ hz ⟨h.1, by
            have hmul := mul_lt_mul_of_pos_left h.2 hc
            rwa [mul_inv_cancel_left₀ hc.ne'] at hmul⟩
          dsimp only [F]
          rw [indicator_of_notMem hzS, indicator_of_notMem hz]
      rw [hsub, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
      have hint_z : IntegrableOn (fun z : ℝ ↦ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))
          (Ioc 0 (c * u)) :=
        (((continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const)
          fun z (hz : z ∈ Icc 0 (c * u)) h0 ↦ by
            have h0' : z + 1 = 0 := h0
            linarith [hz.1]).mul continuousOn_const).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hnonneg_z : ∀ᵐ z ∂(volume.restrict (Ioo 0 (c * u))),
          0 ≤ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact mul_nonneg (by linarith [hz.1] |> inv_nonneg.mpr)
          (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_z.mono_set Ioo_subset_Ioc_self)
        hnonneg_z, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
        integral_Ioc_inv_one_add (mul_pos hc hu).le, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hnonneg_u : ∀ᵐ u ∂μ, 0 ≤ u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _))
        (Real.log_nonneg (by nlinarith))
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_mul_log_one_add ha hc) hnonneg_u).symm
  have hrhs : ∫⁻ z : ℝ, ∫⁻ u : ℝ, F u z ∂μ ∂μ =
      ENNReal.ofReal (Real.meijerG 3 1 ![0, 1] ![0, 0, a] c⁻¹) := by
    have hinner : ∀ z : ℝ, z ∈ Ioi (0 : ℝ) → ∫⁻ u : ℝ, F u z ∂μ =
        ENNReal.ofReal ((z + 1)⁻¹ * Real.upperIncompleteGamma a (c⁻¹ * z)) :=
      fun z (hz : 0 < z) ↦ by
      have hsub : (fun u : ℝ ↦ F u z) = (Ioi (c⁻¹ * z)).indicator
          (fun u ↦ ENNReal.ofReal ((z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))) := by
        ext u
        dsimp only [F]
        by_cases hu : u ∈ Ioi (c⁻¹ * z)
        · rw [indicator_of_mem (show (u, z) ∈ S from ⟨hz, hu⟩), indicator_of_mem hu]
        · rw [indicator_of_notMem (show (u, z) ∉ S from fun h ↦ hu h.2), indicator_of_notMem hu]
      rw [hsub, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (mul_pos (inv_pos.mpr hc) hz).le)]
      have hint_u : IntegrableOn (fun u : ℝ ↦ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))
          (Ioi (c⁻¹ * z)) :=
        (Real.integrableOn_rpow_mul_exp_neg_Ioi (mul_pos (inv_pos.mpr hc) hz)).const_mul _
      have hnonneg_u : ∀ᵐ u ∂(volume.restrict (Ioi (c⁻¹ * z))),
          0 ≤ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : c⁻¹ * z < u)
        exact mul_nonneg (by positivity)
          (mul_nonneg (rpow_nonneg (le_trans (by positivity) hu.le) _) (exp_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u,
        integral_const_mul, ← Real.upperIncompleteGamma_eq_integral (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hnonneg_z : ∀ᵐ z ∂μ, 0 ≤ (z + 1)⁻¹ * Real.upperIncompleteGamma a (c⁻¹ * z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact mul_nonneg (by positivity) (Real.upperIncompleteGamma_nonneg a _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (Real.integrableOn_one_add_inv_mul_upperIncompleteGamma ha (inv_pos.mpr hc)) hnonneg_z,
      Real.integral_one_add_inv_mul_upperIncompleteGamma ha (inv_pos.mpr hc)]
  have heq := hlhs.symm.trans (hswap.trans hrhs)
  have hleft_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
      mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _)) (Real.log_nonneg (by nlinarith))
  have hright_nn : 0 ≤ Real.meijerG 3 1 ![0, 1] ![0, 0, a] c⁻¹ := by
    rw [← Real.integral_one_add_inv_mul_upperIncompleteGamma ha (inv_pos.mpr hc)]
    exact setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦
      mul_nonneg (by positivity) (Real.upperIncompleteGamma_nonneg a _)
  exact (ENNReal.ofReal_eq_ofReal_iff hleft_nn hright_nn).mp heq

private lemma integrableOn_rpow_mul_exp_neg_mul_log_one_add_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2)) (Ioi 0) := by
  refine ((integrableOn_rpow_mul_exp_neg_Ioi_of_pos
      (by linarith : 0 < a + 1 + 1) le_rfl).const_mul c).mono'
    (((continuousOn_id.rpow_const fun u (hu : u ∈ Ioi 0) ↦ Or.inl hu.ne').mul
      (Real.continuous_exp.comp continuous_neg).continuousOn).mul
      (Real.continuousOn_log.comp
        (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2)))
        fun u (hu : u ∈ Ioi 0) ↦ (by have : 0 < u := hu; positivity : 0 < 1 + c * u ^ 2).ne')
      |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hlog_nonneg : 0 ≤ Real.log (1 + c * u ^ 2) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hlog_le : Real.log (1 + c * u ^ 2) ≤ c * u ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + c * u ^ 2)]
  have hnonneg : 0 ≤ u ^ (a - 1) * Real.exp (-u) :=
    mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hnonneg hlog_nonneg)]
  calc u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2)
      ≤ u ^ (a - 1) * Real.exp (-u) * (c * u ^ 2) := mul_le_mul_of_nonneg_left hlog_le hnonneg
    _ = c * ((u ^ (a - 1) * u ^ (2 : ℝ)) * Real.exp (-u)) := by norm_cast; ring
    _ = c * (u ^ ((a + 1 + 1) - 1) * Real.exp (-u)) := by
        rw [← Real.rpow_add hu]
        congr 2; ring_nf

private lemma meijerG_five_one_perm (a z : ℝ) :
    Real.meijerG 5 1 ![0, 1 / 2, 1] ![a / 2, (a + 1) / 2, 0, 1 / 2, 0] z =
      Real.meijerG 5 1 ![0, 1 / 2, 1] ![0, 0, 1 / 2, a / 2, (a + 1) / 2] z := by
  let σ : Equiv.Perm (Fin 5) :=
    { toFun := ![3, 4, 0, 2, 1]
      invFun := ![2, 4, 3, 0, 1]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  have hcomp := Real.meijerG_comp_equiv_right 5 1 ![0, 1 / 2, 1]
    ![0, 0, 1 / 2, a / 2, (a + 1) / 2] σ (fun k ↦ by simp [Fin.is_lt]) z
  have heq : (![0, 0, 1 / 2, a / 2, (a + 1) / 2] ∘ ⇑σ) =
      ![a / 2, (a + 1) / 2, 0, 1 / 2, 0] := by
    ext i
    fin_cases i <;> simp [σ]
  rwa [heq] at hcomp

private lemma integral_Ioi_rpow_mul_exp_neg_mul_log_one_add_sq {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2) =
      2 ^ (a - 1) / Real.sqrt Real.pi *
        Real.meijerG 5 1 ![0, 1 / 2, 1] ![0, 0, 1 / 2, a / 2, (a + 1) / 2] (4 * c)⁻¹ := by
  let ω : ℝ := (Real.sqrt c)⁻¹
  have hω : 0 < ω := inv_pos.mpr (Real.sqrt_pos.mpr hc)
  have hωsq : ω ^ 2 / 4 = (4 * c)⁻¹ := by
    dsimp [ω]
    rw [inv_pow, Real.sq_sqrt hc.le, div_eq_mul_inv, ← mul_inv]
    ring_nf
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ ω * Real.sqrt p.2 < p.1}
  have hS : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp continuous_snd))
        continuous_fst)).measurableSet
  let F : ℝ → ℝ → ENNReal := fun u z ↦ S.indicator (fun p ↦
    ENNReal.ofReal ((p.2 + 1)⁻¹ * (p.1 ^ (a - 1) * Real.exp (-p.1)))) (u, z)
  have hF : Measurable (Function.uncurry F) := Measurable.indicator
    (ENNReal.continuous_ofReal.measurable.comp
      (((measurable_snd.add measurable_const).inv).mul
        ((measurable_fst.pow_const (a - 1)).mul (Real.measurable_exp.comp measurable_fst.neg))))
    hS
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ) hF.aemeasurable
  have hlhs : ∫⁻ u : ℝ, ∫⁻ z : ℝ, F u z ∂μ ∂μ =
      ENNReal.ofReal
        (∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2)) := by
    have hinner : ∀ u : ℝ, u ∈ Ioi (0 : ℝ) → ∫⁻ z : ℝ, F u z ∂μ =
        ENNReal.ofReal (u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2)) :=
      fun u (hu : 0 < u) ↦ by
      have hsub : (fun z : ℝ ↦ F u z) = (Ioo 0 (c * u ^ 2)).indicator
          (fun z ↦ ENNReal.ofReal ((z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))) := by
        ext z
        dsimp only [F]
        by_cases hz : z ∈ Ioo 0 (c * u ^ 2)
        · have hsq : ω * Real.sqrt z < u := by
            have hlt : Real.sqrt z < Real.sqrt c * u := by
              rw [← Real.sqrt_sq hu.le, ← Real.sqrt_mul hc.le]
              exact Real.sqrt_lt_sqrt hz.1.le hz.2
            calc ω * Real.sqrt z < ω * (Real.sqrt c * u) := mul_lt_mul_of_pos_left hlt hω
              _ = u := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hc).ne' u
          rw [indicator_of_mem (show (u, z) ∈ S from ⟨hz.1, hsq⟩), indicator_of_mem hz]
        · have hzS : (u, z) ∉ S := fun h ↦ by
            have hlt1 : Real.sqrt z < Real.sqrt c * u := by
              have hmul := mul_lt_mul_of_pos_left h.2 (Real.sqrt_pos.mpr hc)
              rwa [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hc).ne'] at hmul
            have hlt2 : z < c * u ^ 2 := by
              have hsq := sq_lt_sq' (by nlinarith [Real.sqrt_nonneg z, Real.sqrt_pos.mpr hc]) hlt1
              rwa [Real.sq_sqrt h.1.le, mul_pow, Real.sq_sqrt hc.le] at hsq
            exact hz ⟨h.1, hlt2⟩
          rw [indicator_of_notMem hzS, indicator_of_notMem hz]
      rw [hsub, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self]
      have hint_z : IntegrableOn (fun z : ℝ ↦ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))
          (Ioc 0 (c * u ^ 2)) :=
        (((continuousOn_inv₀.comp (continuousOn_id.add continuousOn_const)
          fun z (hz : z ∈ Icc 0 (c * u ^ 2)) h0 ↦ by
            have h0' : z + 1 = 0 := h0
            linarith [hz.1]).mul continuousOn_const).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hnonneg_z : ∀ᵐ z ∂(volume.restrict (Ioo 0 (c * u ^ 2))),
          0 ≤ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
        exact mul_nonneg (by linarith [hz.1] |> inv_nonneg.mpr)
          (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_z.mono_set Ioo_subset_Ioc_self)
        hnonneg_z, setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
        integral_Ioc_inv_one_add (by positivity), mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hnonneg_u : ∀ᵐ u ∂μ, 0 ≤ u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _))
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (integrableOn_rpow_mul_exp_neg_mul_log_one_add_sq ha hc) hnonneg_u).symm
  have hrhs : ∫⁻ z : ℝ, ∫⁻ u : ℝ, F u z ∂μ ∂μ = ENNReal.ofReal
      (2 ^ (a - 1) / Real.sqrt Real.pi *
        Real.meijerG 5 1 ![0, 1 / 2, 1] ![0, 0, 1 / 2, a / 2, (a + 1) / 2] (4 * c)⁻¹) := by
    have hinner : ∀ z : ℝ, z ∈ Ioi (0 : ℝ) → ∫⁻ u : ℝ, F u z ∂μ =
        ENNReal.ofReal ((z + 1)⁻¹ * Real.upperIncompleteGamma a (ω * Real.sqrt z)) :=
      fun z (hz : 0 < z) ↦ by
      have hsub : (fun u : ℝ ↦ F u z) = (Ioi (ω * Real.sqrt z)).indicator
          (fun u ↦ ENNReal.ofReal ((z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))) := by
        ext u
        dsimp only [F]
        by_cases hu : u ∈ Ioi (ω * Real.sqrt z)
        · rw [indicator_of_mem (show (u, z) ∈ S from ⟨hz, hu⟩), indicator_of_mem hu]
        · rw [indicator_of_notMem (show (u, z) ∉ S from fun h ↦ hu h.2), indicator_of_notMem hu]
      rw [hsub, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi (mul_pos hω (Real.sqrt_pos.mpr hz)).le)]
      have hint_u : IntegrableOn (fun u : ℝ ↦ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)))
          (Ioi (ω * Real.sqrt z)) :=
        (Real.integrableOn_rpow_mul_exp_neg_Ioi (mul_pos hω (Real.sqrt_pos.mpr hz))).const_mul _
      have hnonneg_u : ∀ᵐ u ∂(volume.restrict (Ioi (ω * Real.sqrt z))),
          0 ≤ (z + 1)⁻¹ * (u ^ (a - 1) * Real.exp (-u)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : ω * Real.sqrt z < u)
        exact mul_nonneg (by positivity)
          (mul_nonneg (rpow_nonneg (le_trans (by positivity) hu.le) _) (exp_nonneg _))
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_u hnonneg_u,
        integral_const_mul, ← Real.upperIncompleteGamma_eq_integral (by positivity)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hnonneg_z : ∀ᵐ z ∂μ,
        0 ≤ (z + 1)⁻¹ * Real.upperIncompleteGamma a (ω * Real.sqrt z) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact mul_nonneg (by positivity) (Real.upperIncompleteGamma_nonneg a _)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (Real.integrableOn_one_add_inv_mul_upperIncompleteGamma_sqrt ha hω) hnonneg_z,
      Real.integral_one_add_inv_mul_upperIncompleteGamma_sqrt ha hω, hωsq,
      meijerG_five_one_perm]
  have heq := hlhs.symm.trans (hswap.trans hrhs)
  have hleft_nn :
      0 ≤ ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) * Real.log (1 + c * u ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
      mul_nonneg (mul_nonneg (rpow_nonneg hu.le _) (exp_nonneg _))
        (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hright_nn : 0 ≤ 2 ^ (a - 1) / Real.sqrt Real.pi *
      Real.meijerG 5 1 ![0, 1 / 2, 1] ![0, 0, 1 / 2, a / 2, (a + 1) / 2] (4 * c)⁻¹ := by
    have hpos : 0 < Real.meijerG 5 1 ![0, 1 / 2, 1] ![a / 2, (a + 1) / 2, 0, 1 / 2, 0]
        (ω ^ 2 / 4) := Real.meijerG_five_one_pos ha hω
    rw [hωsq, meijerG_five_one_perm] at hpos
    exact mul_nonneg (div_nonneg (rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)) hpos.le
  exact (ENNReal.ofReal_eq_ofReal_iff hleft_nn hright_nn).mp heq

/-- Integrability of $x \mapsto \ln(1 + c x)$ under `gammaMeasure a r` for $a, r > 0$,
$c \ge 0$. -/
theorem integrable_log_one_add_mul_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 ≤ c) : Integrable (fun x : ℝ ↦ Real.log (1 + c * x)) (gammaMeasure a r) := by
  have hint_id : Integrable (fun x : ℝ ↦ c * x) (gammaMeasure a r) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1).const_mul c |>.congr
      (Eventually.of_forall fun x ↦ by simp)
  refine hint_id.mono' ((Real.measurable_log.comp
    (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable) ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x (hx : 0 < x)
  have hnonneg : 0 ≤ Real.log (1 + c * x) := Real.log_nonneg (by nlinarith)
  have hle : Real.log (1 + c * x) ≤ c * x := by
    linarith [Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + c * x)]
  rw [Real.norm_of_nonneg hnonneg]
  exact hle

/-- Exact Meijer-$G_{2,3}^{3,1}$ closed form for $\mathbb{E}[\ln(1 + c X)]$ under
$X \sim \mathrm{Gamma}(a, r)$ ($a, r, c > 0$):
$\int \ln(1 + c x)\,\mathrm{d}(\mathrm{Gamma}(a, r))(x) =
 \Gamma(a)^{-1}\,G^{3,1}_{2,3}(r / c \mid 0, 1 ; 0, 0, a)$. -/
theorem integral_log_one_add_mul_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 < c) :
    ∫ x : ℝ, Real.log (1 + c * x) ∂gammaMeasure a r =
      (Real.Gamma a)⁻¹ * Real.meijerG 3 1 ![0, 1] ![0, 0, a] (r / c) := by
  have hmap : (gammaMeasure a r).map (r * ·) = gammaMeasure a 1 := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hr, div_self hr.ne']
  have hint_one : Integrable (fun u : ℝ ↦ Real.log (1 + (c / r) * u)) (gammaMeasure a 1) :=
    integrable_log_one_add_mul_gammaMeasure ha zero_lt_one (div_pos hc hr).le
  have hchg : ∫ x : ℝ, Real.log (1 + c * x) ∂gammaMeasure a r =
      ∫ u : ℝ, Real.log (1 + (c / r) * u) ∂gammaMeasure a 1 := by
    calc ∫ x : ℝ, Real.log (1 + c * x) ∂gammaMeasure a r
        = ∫ x : ℝ, Real.log (1 + (c / r) * (r * x)) ∂gammaMeasure a r := by
            congr 1; ext x; field_simp [hr.ne']
      _ = ∫ u : ℝ, Real.log (1 + (c / r) * u) ∂((gammaMeasure a r).map (r * ·)) :=
            (integral_map (f := fun u : ℝ ↦ Real.log (1 + (c / r) * u))
              (measurable_const_mul r).aemeasurable
              (by rw [hmap]; exact hint_one.aestronglyMeasurable)).symm
      _ = ∫ u : ℝ, Real.log (1 + (c / r) * u) ∂gammaMeasure a 1 := by rw [hmap]
  rw [hchg, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha zero_lt_one]
  conv_lhs =>
    arg 2; ext u
    rw [one_rpow, one_mul, one_div, smul_eq_mul]
  have hfactor : ∫ u in Ioi (0 : ℝ),
      ((Real.Gamma a)⁻¹ * u ^ (a - 1) * Real.exp (-u)) * Real.log (1 + (c / r) * u) =
      (Real.Gamma a)⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (a - 1) * Real.exp (-u) * Real.log (1 + (c / r) * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [hfactor, integral_Ioi_rpow_mul_exp_neg_mul_log_one_add ha (div_pos hc hr), inv_div]

/-- Integrability of $x \mapsto \ln(1 + c x^2)$ under `gammaMeasure a r` for $a, r > 0$,
$c \ge 0$. -/
theorem integrable_log_one_add_mul_sq_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 ≤ c) : Integrable (fun x : ℝ ↦ Real.log (1 + c * x ^ 2)) (gammaMeasure a r) := by
  have hint_sq : Integrable (fun x : ℝ ↦ c * x ^ 2) (gammaMeasure a r) :=
    (TauCeti.Probability.integrable_pow_gammaMeasure ha hr 2).const_mul c
  refine hint_sq.mono' ((Real.measurable_log.comp
    (measurable_const.add (measurable_const.mul (measurable_id.pow_const 2)))).aestronglyMeasurable)
    ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x _
  have hnonneg : 0 ≤ Real.log (1 + c * x ^ 2) := Real.log_nonneg (by nlinarith [sq_nonneg x])
  have hle : Real.log (1 + c * x ^ 2) ≤ c * x ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos (by nlinarith [sq_nonneg x] : 0 < 1 + c * x ^ 2)]
  rw [Real.norm_of_nonneg hnonneg]
  exact hle

/-- Exact Meijer-$G_{3,5}^{5,1}$ closed form for $\mathbb{E}[\ln(1 + c X^2)]$ under
$X \sim \mathrm{Gamma}(a, r)$ ($a, r, c > 0$):
$\int \ln(1 + c x^2)\,\mathrm{d}(\mathrm{Gamma}(a, r))(x) =
 \frac{2^{a - 1/2}}{\Gamma(a)\sqrt{2\pi}}\,
 G^{5,1}_{3,5}\!\left(\frac{r^2}{4 c} \,\middle|\,
   0, \frac{1}{2}, 1 ; 0, 0, \frac{1}{2}, \frac{a}{2}, \frac{a + 1}{2}\right)$. -/
theorem integral_log_one_add_mul_sq_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 < c) :
    ∫ x : ℝ, Real.log (1 + c * x ^ 2) ∂gammaMeasure a r =
      2 ^ (a - 1 / 2) / (Real.Gamma a * Real.sqrt (2 * Real.pi)) *
        Real.meijerG 5 1 ![0, 1 / 2, 1] ![0, 0, 1 / 2, a / 2, (a + 1) / 2] (r ^ 2 / (4 * c)) := by
  have hmap : (gammaMeasure a r).map (r * ·) = gammaMeasure a 1 := by
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hr, div_self hr.ne']
  have hcr2 : 0 < c / r ^ 2 := div_pos hc (sq_pos_of_pos hr)
  have hint_one : Integrable (fun u : ℝ ↦ Real.log (1 + (c / r ^ 2) * u ^ 2)) (gammaMeasure a 1) :=
    integrable_log_one_add_mul_sq_gammaMeasure ha zero_lt_one hcr2.le
  have hchg : ∫ x : ℝ, Real.log (1 + c * x ^ 2) ∂gammaMeasure a r =
      ∫ u : ℝ, Real.log (1 + (c / r ^ 2) * u ^ 2) ∂gammaMeasure a 1 := by
    calc ∫ x : ℝ, Real.log (1 + c * x ^ 2) ∂gammaMeasure a r
        = ∫ x : ℝ, Real.log (1 + (c / r ^ 2) * (r * x) ^ 2) ∂gammaMeasure a r := by
            congr 1; ext x; field_simp [hr.ne']
      _ = ∫ u : ℝ, Real.log (1 + (c / r ^ 2) * u ^ 2) ∂((gammaMeasure a r).map (r * ·)) :=
            (integral_map (f := fun u : ℝ ↦ Real.log (1 + (c / r ^ 2) * u ^ 2))
              (measurable_const_mul r).aemeasurable
              (by rw [hmap]; exact hint_one.aestronglyMeasurable)).symm
      _ = ∫ u : ℝ, Real.log (1 + (c / r ^ 2) * u ^ 2) ∂gammaMeasure a 1 := by rw [hmap]
  rw [hchg, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi ha zero_lt_one]
  conv_lhs =>
    arg 2; ext u
    rw [one_rpow, one_mul, one_div, smul_eq_mul]
  have hfactor : ∫ u in Ioi (0 : ℝ),
      ((Real.Gamma a)⁻¹ * u ^ (a - 1) * Real.exp (-u)) * Real.log (1 + (c / r ^ 2) * u ^ 2) =
      (Real.Gamma a)⁻¹ * ∫ u in Ioi (0 : ℝ),
        u ^ (a - 1) * Real.exp (-u) * Real.log (1 + (c / r ^ 2) * u ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  rw [hfactor, integral_Ioi_rpow_mul_exp_neg_mul_log_one_add_sq ha hcr2]
  have harg : (4 * (c / r ^ 2))⁻¹ = r ^ 2 / (4 * c) := by field_simp [hr.ne', hc.ne']
  have hpref : (Real.Gamma a)⁻¹ * (2 ^ (a - 1) / Real.sqrt Real.pi) =
      2 ^ (a - 1 / 2) / (Real.Gamma a * Real.sqrt (2 * Real.pi)) := by
    have hsqrt2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have h2pow : (2 : ℝ) ^ (a - 1 / 2) = 2 ^ (a - 1) * Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    rw [hsqrt2, h2pow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  rw [harg, ← mul_assoc, hpref]

end ProbabilityTheory

namespace Real

/-- Strict positivity of $G^{3,1}_{2,3}(\omega \mid 0, 1 ; 0, 0, \alpha)$ for
$\alpha, \omega > 0$. -/
theorem meijerG_three_one_pos {α ω : ℝ} (hα : 0 < α) (hω : 0 < ω) :
    0 < meijerG 3 1 ![0, 1] ![0, 0, α] ω := by
  rw [← integral_one_add_inv_mul_upperIncompleteGamma hα hω]
  have hf_pos : ∀ z ∈ Ioi (0 : ℝ), 0 < (z + 1)⁻¹ * upperIncompleteGamma α (ω * z) :=
    fun z (hz : 0 < z) ↦ mul_pos (inv_pos.mpr (by linarith))
      (upperIncompleteGamma_pos_of_pos_right (mul_pos hω hz))
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
    (integrableOn_one_add_inv_mul_upperIncompleteGamma hα hω)).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz using (hf_pos z hz).le
  · rw [show Function.support
        (fun z : ℝ ↦ (z + 1)⁻¹ * upperIncompleteGamma α (ω * z)) ∩ Ioi 0 = Ioi 0 from
        Set.ext fun z ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨(hf_pos z h).ne', h⟩⟩, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- Exact pole-separation criterion for $G^{3,1}_{2,3}(\omega \mid 0, 1 ; 0, 0, \alpha)$:
`Real.MeijerGSeparated 3 1 ![0, 1] ![0, 0, α]` holds if and only if `-1 < α`. -/
theorem meijerGSeparated_three_one_iff {α : ℝ} :
    MeijerGSeparated 3 1 ![0, 1] ![0, 0, α] ↔ -1 < α := by
  constructor
  · intro h
    have hlt := (meijerGSeparated_iff.mp h).2.2 0 (Fin.succ (Fin.succ 0)) (by decide) (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ] at hlt
    linarith
  · intro hα
    rw [meijerGSeparated_iff]
    refine ⟨le_rfl, by decide, fun j k hj _ ↦ ?_⟩
    obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    fin_cases k
    · simp
    · simp
    · simp
      linarith

/-- At $\alpha = -1$, pole separation for $G^{3,1}_{2,3}(\omega \mid 0, 1 ; 0, 0, \alpha)$ fails:
both the right-half-plane pole $s = 1 - a_0 = 1$ and the left-half-plane pole $s = -b_2 = 1$ lie
at $s = 1$, matching the boundary of the exact criterion `Real.meijerGSeparated_three_one_iff`. -/
theorem not_meijerGSeparated_three_one_neg_one : ¬ MeijerGSeparated 3 1 ![0, 1] ![0, 0, -1] := by
  rw [meijerGSeparated_three_one_iff]
  norm_num

end Real

namespace ProbabilityTheory

open Real

/-! ### Positivity of Gamma logarithmic moments -/

/-- Strict positivity of $\mathbb{E}[\ln(1 + c X)]$ for $X \sim \mathrm{Gamma}(a, r)$
($a, r, c > 0$). -/
theorem integral_log_one_add_mul_gammaMeasure_pos {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 < c) : 0 < ∫ x : ℝ, Real.log (1 + c * x) ∂gammaMeasure a r := by
  rw [integral_log_one_add_mul_gammaMeasure ha hr hc]
  exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos ha))
    (Real.meijerG_three_one_pos ha (div_pos hr hc))

/-- Strict positivity of $\mathbb{E}[\ln(1 + c X^2)]$ for $X \sim \mathrm{Gamma}(a, r)$
($a, r, c > 0$). -/
theorem integral_log_one_add_mul_sq_gammaMeasure_pos {a r c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 < c) : 0 < ∫ x : ℝ, Real.log (1 + c * x ^ 2) ∂gammaMeasure a r := by
  rw [integral_log_one_add_mul_sq_gammaMeasure ha hr hc]
  have hω : 0 < r / Real.sqrt c := div_pos hr (Real.sqrt_pos.mpr hc)
  have hpos := Real.meijerG_five_one_pos ha hω
  have hωsq : (r / Real.sqrt c) ^ 2 / 4 = r ^ 2 / (4 * c) := by
    rw [div_pow, Real.sq_sqrt hc.le, div_div, mul_comm 4 c]
  rw [hωsq, meijerG_five_one_perm] at hpos
  exact mul_pos
    (div_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (mul_pos (Real.Gamma_pos_of_pos ha) (Real.sqrt_pos.mpr (by positivity))))
    hpos

end ProbabilityTheory

end

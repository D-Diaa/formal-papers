module
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces
public import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Concrete Fredholm Determinant Theory for Hankel-Squared Integral Operators

Concrete scalar Fredholm determinant theory on $H_0 = L^2((0, \infty), dx)$ for Hankel-squared
trace-class operators $K_s = A_s^2$ associated with continuous $a : \mathbb{R} \to \mathbb{R}$
having exponential right-tail decay on every $[s, \infty)$. Proves operator-ideal membership
(Hilbert–Schmidt $A_s$, trace-class $K_s$), translation invariance, Hadamard bounds, right-tail
limit $1$, spectral product formula, strict positivity, Hadamard/Fischer upper bound for
orthonormal families, and the exact logarithmic derivative
$\frac{d}{ds}\log\det(I - K)_{L^2(s, \infty)} = \langle a_s, (I - K_s)^{-1} a_s \rangle$.
-/

@[expose] public section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder
namespace ProbabilityTheory
section CoreDefs

/-- The Lebesgue measure restricted to the open positive half-line $(0, \infty)$. -/
noncomputable abbrev halfLineMeasure : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
/-- The real Hilbert space $L^2((0, \infty), dx)$ on the positive half-line. -/
abbrev HalfLineL2 : Type := Lp ℝ 2 halfLineMeasure
/-- Exponential right-tail decay on every half-line $[s, \infty)$:
for each $s \in \mathbb{R}$ there exists $C > 0$ such that $|a(x)| \le C e^{-x}$ for $x \ge s$. -/
def HasExpDecayOnIci (a : ℝ → ℝ) : Prop :=
  ∀ s : ℝ, ∃ C > 0, ∀ x : ℝ, s ≤ x → |a x| ≤ C * Real.exp (-x)
@[simp] lemma hasExpDecayOnIci_iff (a : ℝ → ℝ) :
    HasExpDecayOnIci a ↔ ∀ s : ℝ, ∃ C > 0, ∀ x : ℝ, s ≤ x → |a x| ≤ C * Real.exp (-x) := Iff.rfl
/-- Hankel-squared kernel $K(x, y) = \int_0^\infty a(x + t) a(y + t)\,dt$. -/
noncomputable def hankelSqKernel (a : ℝ → ℝ) (x y : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), a (x + t) * a (y + t)
lemma hankelSqKernel_def (a : ℝ → ℝ) (x y : ℝ) :
    hankelSqKernel a x y = ∫ t in Set.Ioi (0 : ℝ), a (x + t) * a (y + t) := rfl
lemma hankelSqKernel_symm (a : ℝ → ℝ) (x y : ℝ) :
    hankelSqKernel a x y = hankelSqKernel a y x := by simp only [hankelSqKernel_def, mul_comm]
lemma hankelSqKernel_self_nonneg (a : ℝ → ℝ) (x : ℝ) : 0 ≤ hankelSqKernel a x x :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_self_nonneg (a (x + t))
private lemma integrableOn_exp_neg_mul {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * t))) (Ioi a) :=
  (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) a).congr_fun
    (fun t _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi
private lemma memLp_exp_neg_halfLine : MemLp (fun t : ℝ ↦ Real.exp (-t)) 2 halfLineMeasure := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  exact (integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2) 0).congr_fun
    (fun t _ ↦ by dsimp only; rw [sq, ← Real.exp_add]; congr 1; ring) measurableSet_Ioi

section FixedA
variable (a : ℝ → ℝ) (ha_cont : Continuous a) (ha_dec : HasExpDecayOnIci a)
include ha_cont ha_dec
/-- For continuous $a$ with exponential right-tail decay, $t \mapsto a(s+t) \in L^2(0, \infty)$. -/
theorem memLp_shift (s : ℝ) : MemLp (fun t : ℝ ↦ a (s + t)) 2 halfLineMeasure := by
  obtain ⟨C, _, hbd⟩ := ha_dec s
  refine (memLp_exp_neg_halfLine.const_mul (C * Real.exp (-s))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs]
  calc |a (s + t)| ≤ C * Real.exp (-(s + t)) := hbd (s + t) (by linarith [show (0 : ℝ) < t from ht])
    _ = C * Real.exp (-s) * Real.exp (-t) := by rw [neg_add, Real.exp_add, mul_assoc]
/-- The shifted $L^2((0, \infty))$ vector $a_s(t) = a(s + t)$. -/
noncomputable def shiftVec (s : ℝ) : HalfLineL2 :=
  (memLp_shift a ha_cont ha_dec s).toLp (fun t : ℝ ↦ a (s + t))
lemma shiftVec_def (s : ℝ) : shiftVec a ha_cont ha_dec s =
    (memLp_shift a ha_cont ha_dec s).toLp (fun t : ℝ ↦ a (s + t)) := rfl
theorem coeFn_shiftVec (s : ℝ) :
    (shiftVec a ha_cont ha_dec s : ℝ → ℝ) =ᵐ[halfLineMeasure] fun t ↦ a (s + t) :=
  MemLp.coeFn_toLp (memLp_shift a ha_cont ha_dec s)
/-- $\langle a_x, a_y \rangle_{L^2(0, \infty)} = K(x, y)$. -/
@[simp] theorem inner_shiftVec_eq_hankelSqKernel (x y : ℝ) :
    @inner ℝ HalfLineL2 _ (shiftVec a ha_cont ha_dec x) (shiftVec a ha_cont ha_dec y) =
      hankelSqKernel a x y := by
  rw [L2.inner_def, hankelSqKernel_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftVec a ha_cont ha_dec x, coeFn_shiftVec a ha_cont ha_dec y] with t hx hy
  rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
theorem norm_sq_shiftVec_eq_hankelSqKernel (x : ℝ) :
    ‖shiftVec a ha_cont ha_dec x‖ ^ 2 = hankelSqKernel a x x := by
  rw [← real_inner_self_eq_norm_sq, inner_shiftVec_eq_hankelSqKernel]
/-- The map $s \mapsto a_s \in L^2(0, \infty)$ is globally continuous. -/
theorem continuous_shiftVec : Continuous (shiftVec a ha_cont ha_dec) := by
  let sv := shiftVec a ha_cont ha_dec
  rw [continuous_iff_continuousAt]; intro s₀; obtain ⟨C, _, hbd⟩ := ha_dec (s₀ - 1)
  have hsq_tendsto : Tendsto (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), (a (s + t) - a (s₀ + t)) ^ 2)
      (𝓝 s₀) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦ ∫ t in Ioi (0 : ℝ), (a (s + t) - a (s₀ + t)) ^ 2) (𝓝 s₀)
        (𝓝 (∫ t in Ioi (0 : ℝ), (a (s₀ + t) - a (s₀ + t)) ^ 2)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun t : ℝ ↦ (2 * C * Real.exp (-(s₀ - 1))) ^ 2 * Real.exp (-(2 * t)))
        (Eventually.of_forall fun _ ↦ by fun_prop) ?_
        ((integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2) 0).const_mul _)
        (Eventually.of_forall fun t ↦ (((ha_cont.comp (continuous_id.add continuous_const)).sub
          continuous_const).pow 2 |>.continuousAt).tendsto)
      filter_upwards [Ioi_mem_nhds (show s₀ - 1 < s₀ by linarith)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h_at : ∀ r, s₀ - 1 ≤ r → |a (r + t)| ≤ C * Real.exp (-(s₀ - 1)) * Real.exp (-t) :=
        fun r hr ↦ calc |a (r + t)| ≤ C * Real.exp (-(r + t)) := hbd _ (by linarith [ht.out])
          _ ≤ C * Real.exp (-((s₀ - 1) + t)) := by gcongr
          _ = C * Real.exp (-(s₀ - 1)) * Real.exp (-t) := by rw [neg_add, Real.exp_add, mul_assoc]
      have hd : |a (s + t) - a (s₀ + t)| ≤ 2 * C * Real.exp (-(s₀ - 1)) * Real.exp (-t) := by
        linarith [abs_sub (a (s + t)) (a (s₀ + t)), h_at s hs.le, h_at s₀ (by linarith)]
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      calc |a (s + t) - a (s₀ + t)| ^ 2 ≤ (2 * C * Real.exp (-(s₀ - 1)) * Real.exp (-t)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hd 2
        _ = (2 * C * Real.exp (-(s₀ - 1))) ^ 2 * Real.exp (-(2 * t)) := by
            rw [mul_pow, sq (Real.exp (-t)), ← Real.exp_add]; congr 2; ring
    simpa only [sub_self, sq, zero_mul, integral_zero] using hlim
  have hnorm_eq : ∀ s : ℝ, ‖sv s - sv s₀‖ ^ 2 = ∫ t in Ioi (0 : ℝ), (a (s + t) - a (s₀ + t)) ^ 2 :=
    fun s ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (sv s) (sv s₀), coeFn_shiftVec a ha_cont ha_dec s,
        coeFn_shiftVec a ha_cont ha_dec s₀] with t hsub hs hs₀
      rw [hsub, Pi.sub_apply, hs, hs₀, RCLike.inner_apply, conj_trivial, sq]
  rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hsq_tendsto.eventually (Iio_mem_nhds (sq_pos_of_pos hε)))
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩; rw [dist_eq_norm]
  have hsq : ‖sv s - sv s₀‖ ^ 2 < ε ^ 2 := by rw [hnorm_eq]; exact hball hs
  nlinarith [norm_nonneg (sv s - sv s₀)]
/-- The Hankel-squared kernel $(x, y) \mapsto K(x, y)$ is jointly continuous on $\mathbb{R}^2$. -/
theorem continuous_hankelSqKernel : Continuous (Function.uncurry (hankelSqKernel a)) := by
  have heq : Function.uncurry (hankelSqKernel a) = fun p : ℝ × ℝ ↦
      ⟪shiftVec a ha_cont ha_dec p.1, shiftVec a ha_cont ha_dec p.2⟫_ℝ := by
    ext ⟨x, y⟩; exact (inner_shiftVec_eq_hankelSqKernel a ha_cont ha_dec x y).symm
  rw [heq]; exact ((continuous_shiftVec a ha_cont ha_dec).comp continuous_fst).inner
    ((continuous_shiftVec a ha_cont ha_dec).comp continuous_snd)
private lemma hankelSqKernel_diag_le_exp (s : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, s ≤ x → hankelSqKernel a x x ≤ M * Real.exp (-(2 * x)) := by
  obtain ⟨C, _, hbd⟩ := ha_dec s
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * t))) (Ioi (0 : ℝ)) :=
    integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2) 0
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ (Real.exp_pos _).le
  refine ⟨C ^ 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)), mul_nonneg (sq_nonneg _) hI_nn,
    fun x hx ↦ ?_⟩; rw [hankelSqKernel_def]
  have hsq : IntegrableOn (fun t ↦ a (x + t) * a (x + t)) (Ioi (0 : ℝ)) :=
    (memLp_shift a ha_cont ha_dec x).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp [sq])
  have hle : ∫ t in Ioi (0 : ℝ), a (x + t) * a (x + t) ≤
      ∫ t in Ioi (0 : ℝ), (C ^ 2 * Real.exp (-(2 * x))) * Real.exp (-(2 * t)) :=
    setIntegral_mono_on hsq (hint_exp.const_mul _) measurableSet_Ioi fun t ht ↦ by
      rw [← sq, ← sq_abs]
      calc |a (x + t)| ^ 2 ≤ (C * Real.exp (-(x + t))) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hbd (x + t) (by linarith [ht.out])) 2
        _ = (C ^ 2 * Real.exp (-(2 * x))) * Real.exp (-(2 * t)) := by
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [integral_const_mul] at hle
  linarith [show C ^ 2 * Real.exp (-(2 * x)) * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t)) =
      (C ^ 2 * ∫ t in Ioi (0 : ℝ), Real.exp (-(2 * t))) * Real.exp (-(2 * x)) by ring]
/-- The diagonal $x \mapsto K(x, x)$ is integrable on every right half-line $(s, \infty)$. -/
theorem integrableOn_hankelSqKernel_diag (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ hankelSqKernel a x x) (Ioi s) := by
  obtain ⟨M, _, hM⟩ := hankelSqKernel_diag_le_exp a ha_cont ha_dec s
  refine ((integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2) s).const_mul M).mono'
    ((continuous_hankelSqKernel a ha_cont ha_dec).comp
      (continuous_id.prodMk continuous_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (hankelSqKernel_self_nonneg a x)]; exact hM x (le_of_lt hx)
/-- The shifted Hankel kernel $(u, v) \mapsto a(s + u + v)$ lies in $L^2((0, \infty)^2)$. -/
theorem memLp_hankelKernel (s : ℝ) :
    MemLp (fun p : ℝ × ℝ ↦ a (s + p.1 + p.2)) 2 (halfLineMeasure.prod halfLineMeasure) := by
  obtain ⟨C, _, hbd⟩ := ha_dec s
  refine ((memLp_exp_neg_halfLine.mul_prod memLp_exp_neg_halfLine).const_mul
    (C * Real.exp (-s))).mono' (by fun_prop) ?_
  have hae : ∀ᵐ p : ℝ × ℝ ∂(halfLineMeasure.prod halfLineMeasure), 0 < p.1 ∧ 0 < p.2 := by
    rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
  filter_upwards [hae] with p ⟨hp1, hp2⟩; rw [Real.norm_eq_abs]
  calc |a (s + p.1 + p.2)| ≤ C * Real.exp (-(s + p.1 + p.2)) := hbd _ (by linarith)
    _ = C * Real.exp (-s) * (Real.exp (-p.1) * Real.exp (-p.2)) := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
/-- The shifted Hankel kernel as an element of $L^2((0, \infty) \times (0, \infty))$. -/
noncomputable def hankelKernelL2 (s : ℝ) : Lp ℝ 2 (halfLineMeasure.prod halfLineMeasure) :=
  (memLp_hankelKernel a ha_cont ha_dec s).toLp (fun p : ℝ × ℝ ↦ a (s + p.1 + p.2))
theorem coeFn_hankelKernelL2 (s : ℝ) :
    (hankelKernelL2 a ha_cont ha_dec s : ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p : ℝ × ℝ ↦ a (s + p.1 + p.2) := MemLp.coeFn_toLp (memLp_hankelKernel a ha_cont ha_dec s)
/-- The Hankel Hilbert–Schmidt operator $(A_s f)(u) = \int_0^\infty a(s + u + v) f(v)\,dv$. -/
noncomputable def hankelOp (s : ℝ) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  MeasureTheory.hilbertSchmidtIntegralCLM (hankelKernelL2 a ha_cont ha_dec s)
lemma hankelOp_def (s : ℝ) : hankelOp a ha_cont ha_dec s =
    MeasureTheory.hilbertSchmidtIntegralCLM (hankelKernelL2 a ha_cont ha_dec s) := rfl
/-- The Hankel-squared trace-class operator $K_s = A_s^2$ on $L^2((0, \infty))$. -/
noncomputable def hankelSqOp (s : ℝ) : HalfLineL2 →L[ℝ] HalfLineL2 :=
  (hankelOp a ha_cont ha_dec s).comp (hankelOp a ha_cont ha_dec s)
@[simp] lemma hankelSqOp_def (s : ℝ) : hankelSqOp a ha_cont ha_dec s =
    (hankelOp a ha_cont ha_dec s).comp (hankelOp a ha_cont ha_dec s) := rfl
/-- The bounded inverse $(I - K_s)^{-1} \in \mathcal{L}(L^2(0, \infty))$ when $\|K_s\| < 1$. -/
noncomputable def hankelSqResolvent (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    HalfLineL2 →L[ℝ] HalfLineL2 := ↑(Units.oneSub (hankelSqOp a ha_cont ha_dec s) hnorm)⁻¹
lemma hankelSqResolvent_def (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    hankelSqResolvent a ha_cont ha_dec s hnorm =
      ↑(Units.oneSub (hankelSqOp a ha_cont ha_dec s) hnorm)⁻¹ := rfl
theorem one_sub_hankelSqOp_comp_hankelSqResolvent (s : ℝ)
    (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    (1 - hankelSqOp a ha_cont ha_dec s).comp (hankelSqResolvent a ha_cont ha_dec s hnorm) = 1 :=
  Units.mul_inv (Units.oneSub (hankelSqOp a ha_cont ha_dec s) hnorm)
theorem hankelSqResolvent_comp_one_sub_hankelSqOp (s : ℝ)
    (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    (hankelSqResolvent a ha_cont ha_dec s hnorm).comp (1 - hankelSqOp a ha_cont ha_dec s) = 1 :=
  Units.inv_mul (Units.oneSub (hankelSqOp a ha_cont ha_dec s) hnorm)
theorem hankelSqResolvent_apply_sub (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1)
    (f : HalfLineL2) :
    hankelSqResolvent a ha_cont ha_dec s hnorm f -
      hankelSqOp a ha_cont ha_dec s (hankelSqResolvent a ha_cont ha_dec s hnorm f) = f := by
  simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
    (one_sub_hankelSqOp_comp_hankelSqResolvent a ha_cont ha_dec s hnorm) f
theorem hankelSqResolvent_eq_ringInverse (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    hankelSqResolvent a ha_cont ha_dec s hnorm = Ring.inverse (1 - hankelSqOp a ha_cont ha_dec s) :=
  (NormedRing.inverse_one_sub (hankelSqOp a ha_cont ha_dec s) hnorm).symm
end FixedA
end CoreDefs

section OperatorProperties
private theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM {α ι : Type*}
    [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (K : Lp ℝ 2 (μ.prod μ)) (b : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    (MeasureTheory.hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ b b]
  have hinner (i j : ι) :
      @inner ℝ (Lp ℝ 2 μ) _ (b j) (MeasureTheory.hilbertSchmidtIntegralCLM K (b i)) =
        @inner ℝ (Lp ℝ 2 (μ.prod μ)) _ ((b.prod b) (j, i)) K := by
    rw [MeasureTheory.inner_hilbertSchmidtIntegralCLM_right, HilbertBasis.prod_apply, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.Lp.coeFn_prodMul (b j) (b i)] with p hp
    simp only [hp, RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hinner]
  rw [tsum_comm, ← tsum_prod' (f := fun p : ι × ι ↦ ‖⟪(b.prod b) p, K⟫_ℝ‖ₑ ^ 2)]
  exact (b.prod b).tsum_enorm_sq_inner K
section FixedA
variable (a : ℝ → ℝ) (ha_cont : Continuous a) (ha_dec : HasExpDecayOnIci a)
include ha_cont ha_dec
theorem coeFn_hankelOp (s : ℝ) (f : HalfLineL2) :
    (hankelOp a ha_cont ha_dec s f : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun u ↦ ∫ v in Ioi (0 : ℝ), a (s + u + v) * f v := by
  rw [hankelOp_def]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM
      (hankelKernelL2 a ha_cont ha_dec s) f,
    Measure.ae_ae_of_ae_prod (coeFn_hankelKernelL2 a ha_cont ha_dec s)] with u hu hker
  rw [hu]; exact integral_congr_ae (hker.mono fun v hv ↦ by dsimp only; rw [hv])
theorem coeFn_hankelOp_eq_inner (s : ℝ) (f : HalfLineL2) :
    (hankelOp a ha_cont ha_dec s f : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun u ↦ @inner ℝ HalfLineL2 _ (shiftVec a ha_cont ha_dec (s + u)) f := by
  filter_upwards [coeFn_hankelOp a ha_cont ha_dec s f] with u hu
  rw [hu, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_shiftVec a ha_cont ha_dec (s + u)] with v hv
  rw [hv, RCLike.inner_apply, conj_trivial, mul_comm, add_assoc]
/-- The Hankel integral operator $A_s$ is self-adjoint on $L^2((0, \infty))$. -/
theorem isSelfAdjoint_hankelOp (s : ℝ) : IsSelfAdjoint (hankelOp a ha_cont ha_dec s) := by
  rw [hankelOp_def]
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq
    (MeasureTheory.adjointKernelL2_eq_iff.2 ?_)
  filter_upwards [(Measure.measurePreserving_swap (μ := halfLineMeasure)
      (ν := halfLineMeasure)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_hankelKernelL2 a ha_cont ha_dec s),
    coeFn_hankelKernelL2 a ha_cont ha_dec s] with q hswap hq
  change hankelKernelL2 a ha_cont ha_dec s q.swap = hankelKernelL2 a ha_cont ha_dec s q
  have hswap' : hankelKernelL2 a ha_cont ha_dec s q.swap = a (s + q.2 + q.1) := hswap
  rw [hswap', hq, add_right_comm]
/-- The Hankel integral operator $A_s$ is Hilbert–Schmidt on $L^2((0, \infty))$. -/
theorem isHilbertSchmidt_hankelOp (s : ℝ) : (hankelOp a ha_cont ha_dec s).IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff, hankelOp_def,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM]
  exact ENNReal.pow_ne_top eNorm_ne_top
/-- The Hankel integral operator $A_s$ is compact on $L^2((0, \infty))$. -/
theorem isCompactOperator_hankelOp (s : ℝ) : IsCompactOperator (hankelOp a ha_cont ha_dec s) :=
  ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    ((ContinuousLinearMap.isHilbertSchmidt_iff _).mp (isHilbertSchmidt_hankelOp a ha_cont ha_dec s))
/-- The Hankel-squared operator $K_s = A_s^2$ is self-adjoint on $L^2((0, \infty))$. -/
theorem isSelfAdjoint_hankelSqOp (s : ℝ) : IsSelfAdjoint (hankelSqOp a ha_cont ha_dec s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', hankelSqOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_hankelOp a ha_cont ha_dec s)]
/-- The Hankel-squared operator $K_s = A_s^2$ is positive semidefinite. -/
theorem inner_hankelSqOp_nonneg (s : ℝ) (f : HalfLineL2) :
    0 ≤ @inner ℝ HalfLineL2 _ f (hankelSqOp a ha_cont ha_dec s f) := by
  rw [hankelSqOp_def, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_hankelOp a ha_cont ha_dec s),
    real_inner_self_eq_norm_sq]
  exact sq_nonneg _
/-- The Hankel-squared operator $K_s = A_s^2$ is compact on $L^2((0, \infty))$. -/
theorem isCompactOperator_hankelSqOp (s : ℝ) : IsCompactOperator (hankelSqOp a ha_cont ha_dec s) :=
  (isCompactOperator_hankelOp a ha_cont ha_dec s).clm_comp (hankelOp a ha_cont ha_dec s)
/-- The Hankel-squared operator $K_s = A_s^2$ has finite trace-class (nuclear) norm. -/
theorem nuclearENorm_hankelSqOp_lt_top (s : ℝ) : (hankelSqOp a ha_cont ha_dec s).nuclearENorm < ⊤ :=
  (isHilbertSchmidt_hankelOp a ha_cont ha_dec s).nuclearENorm_comp_lt_top
    (isHilbertSchmidt_hankelOp a ha_cont ha_dec s)
/-- The Hankel-squared operator $K_s = A_s^2$ belongs to the trace-class ideal on $L^2$. -/
theorem hankelSqOp_mem_traceClass (s : ℝ) :
    hankelSqOp a ha_cont ha_dec s ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
      HalfLineL2 HalfLineL2).finiteSubmodule :=
  (isHilbertSchmidt_hankelOp a ha_cont ha_dec s).comp_mem_traceClass
    (isHilbertSchmidt_hankelOp a ha_cont ha_dec s)
/-- Pointwise a.e. integral-operator action of $K_s = A_s^2$ with kernel $K(s + u, s + v)$. -/
theorem coeFn_hankelSqOp (s : ℝ) (f : HalfLineL2) :
    (hankelSqOp a ha_cont ha_dec s f : ℝ → ℝ) =ᵐ[halfLineMeasure]
      fun u ↦ ∫ v in Set.Ioi (0 : ℝ), hankelSqKernel a (s + u) (s + v) * f v := by
  let K := hankelKernelL2 a ha_cont ha_dec s
  have hcomp : hankelSqOp a ha_cont ha_dec s =
      MeasureTheory.hilbertSchmidtIntegralCLM (MeasureTheory.compKernelL2 K K) := by
    rw [hankelSqOp_def, hankelOp_def, MeasureTheory.hilbertSchmidtIntegralCLM_compKernelL2]
  have hK2 : (MeasureTheory.compKernelL2 K K : ℝ × ℝ → ℝ) =ᵐ[halfLineMeasure.prod halfLineMeasure]
      fun p : ℝ × ℝ ↦ hankelSqKernel a (s + p.1) (s + p.2) := by
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := halfLineMeasure)
      (ν := halfLineMeasure)).tendsto_ae.eventually
      (Measure.ae_ae_of_ae_prod (coeFn_hankelKernelL2 a ha_cont ha_dec s))
    have h3 := (Measure.quasiMeasurePreserving_snd (μ := halfLineMeasure)
      (ν := halfLineMeasure)).tendsto_ae.eventually <| Measure.ae_ae_of_ae_prod <|
        (Measure.measurePreserving_swap (μ := halfLineMeasure)
          (ν := halfLineMeasure)).quasiMeasurePreserving.ae_eq_comp
          (coeFn_hankelKernelL2 a ha_cont ha_dec s)
    filter_upwards [MeasureTheory.coeFn_compKernelL2 K K, h2, h3] with q hq hq1 hq2
    rw [hq, hankelSqKernel_def]; refine integral_congr_ae ?_
    filter_upwards [hq1, hq2] with t ht1 ht2
    change K (t, q.2) = a (s + t + q.2) at ht2; rw [ht1, ht2, add_right_comm s t q.2]
  rw [hcomp]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM (MeasureTheory.compKernelL2 K K) f,
    Measure.ae_ae_of_ae_prod hK2] with u hu hku
  rw [hu]; exact integral_congr_ae (hku.mono fun v hv ↦ by dsimp only; rw [hv])
end FixedA
private lemma measurePreserving_add_left_Ioi (s : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ s + x) halfLineMeasure (volume.restrict (Ioi s)) := by
  have hmp := (MeasureTheory.measurePreserving_add_left (volume : Measure ℝ) s).restrict_preimage
    (s := Ioi s) measurableSet_Ioi
  rwa [show (fun x : ℝ ↦ s + x) ⁻¹' Ioi s = Ioi (0 : ℝ) by ext x; simp] at hmp
private lemma fredholmTerm_shift (K : ℝ → ℝ → ℝ) (s : ℝ) (n : ℕ) :
    fredholmTerm (volume.restrict (Ioi s)) K n =
      fredholmTerm halfLineMeasure (fun u v ↦ K (s + u) (s + v)) n := by
  rw [fredholmTerm_def, fredholmTerm_def]
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ : Fin n ↦ MeasurableEquiv.addLeft s
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin n ↦ halfLineMeasure)
      (Measure.pi fun _ : Fin n ↦ volume.restrict (Ioi s)) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_left_Ioi s
  exact (hmp.integral_comp' (g := fun x : Fin n → ℝ ↦
    (Matrix.of fun i j : Fin n ↦ K (x i) (x j)).det)).symm
/-- Translation invariance of the scalar Fredholm determinant on $(s, \infty)$. -/
theorem fredholmDet_hankelSqKernel_shift (a : ℝ → ℝ) (s : ℝ) :
    fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a) =
      fredholmDet halfLineMeasure (fun u v ↦ hankelSqKernel a (s + u) (s + v)) := by
  rw [fredholmDet_def, fredholmDet_def]; congr 1; ext n; rw [fredholmTerm_shift]
end OperatorProperties

section SpectralAndHadamard
private noncomputable abbrev μI (r : ℝ) : Measure ℝ := volume.restrict (Set.Ioi r)
private noncomputable abbrev piM (n : ℕ) (μ : Measure ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ μ
private abbrev kDet {n : ℕ} (K : ℝ → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  (Matrix.of fun p q : Fin n ↦ K (x p) (x q)).det
private abbrev embFin {m k : ℕ} (s : Set.powersetCard (Fin m) k) : Fin k ↪o Fin m :=
  Set.powersetCard.ofFinEmbEquiv.symm s
private abbrev consR {n : ℕ} (y : ℝ) (z : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons y z
private lemma consR_zero {n : ℕ} (y : ℝ) (z : Fin n → ℝ) : consR y z 0 = y := rfl
private lemma consR_succ {n : ℕ} (y : ℝ) (z : Fin n → ℝ) (i : Fin n) : consR y z i.succ = z i := rfl
private lemma continuous_consR_pair (m : ℕ) :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ consR p.1 p.2) :=
  continuous_pi fun i ↦ Fin.cases continuous_fst
    (fun r ↦ (continuous_apply r).comp continuous_snd) i
private lemma continuous_consR (m : ℕ) (y : ℝ) :
    Continuous (consR y : (Fin m → ℝ) → Fin (m + 1) → ℝ) :=
  (continuous_consR_pair m).comp (continuous_const.prodMk continuous_id)
private lemma norm_neg_one_pow_div_fac_mul_le {n : ℕ} {x B : ℝ} (hx : 0 ≤ x) (hB : x ≤ B) :
    ‖(-1 : ℝ) ^ n / (n.factorial : ℝ) * x‖ ≤ B / (n.factorial : ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hx, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hB (Nat.cast_nonneg _)
private lemma integral_det_bound_pow {μ : Measure ℝ} [SigmaFinite μ] {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {d : ℝ → ℝ} (c : ℝ) (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ c * ∏ p : Fin n, d (x p)) (hint : Integrable d μ) :
    Integrable f (piM n μ) ∧ ∫ x : Fin n → ℝ, f x ∂piM n μ ≤ c * (∫ u, d u ∂μ) ^ n := by
  have hdom : Integrable (fun x : Fin n → ℝ ↦ c * ∏ p : Fin n, d (x p)) (piM n μ) :=
    (Integrable.fintype_prod fun _ ↦ hint).const_mul c
  have hf : Integrable f (piM n μ) := hdom.mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hnn x)]; exact hle x)
  refine ⟨hf, (integral_mono hf hdom hle).trans_eq ?_⟩
  rw [integral_const_mul]; congr 1
  simpa using integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) d
private lemma det_gramKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (V : ℝ → E) (x : Fin n → ℝ) : 0 ≤ kDet (fun u v ↦ ⟪V u, V v⟫_ℝ) x := by
  simpa [Matrix.gram] using Matrix.re_det_gram_nonneg (𝕜 := ℝ) (fun i : Fin n ↦ V (x i))
private lemma det_gramKernel_le_prod {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (V : ℝ → E) (x : Fin n → ℝ) :
    kDet (fun u v ↦ ⟪V u, V v⟫_ℝ) x ≤ ∏ i : Fin n, ‖V (x i)‖ ^ 2 := by
  simpa [Matrix.gram] using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) (fun i : Fin n ↦ V (x i))
section BasicBounds
variable (a : ℝ → ℝ) (ha_cont : Continuous a) (ha_dec : HasExpDecayOnIci a)
include ha_cont ha_dec
private lemma det_hankelSqKernel_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ kDet (hankelSqKernel a) x := by
  simpa only [inner_shiftVec_eq_hankelSqKernel a ha_cont ha_dec] using
    det_gramKernel_nonneg (shiftVec a ha_cont ha_dec) x
private lemma det_hankelSqKernel_le_prod {n : ℕ} (x : Fin n → ℝ) :
    kDet (hankelSqKernel a) x ≤ ∏ i : Fin n, hankelSqKernel a (x i) (x i) := by
  simpa only [inner_shiftVec_eq_hankelSqKernel a ha_cont ha_dec,
    norm_sq_shiftVec_eq_hankelSqKernel a ha_cont ha_dec] using
    det_gramKernel_le_prod (shiftVec a ha_cont ha_dec) x
private lemma continuous_det_hankelSqKernel (n : ℕ) :
    Continuous fun x : Fin n → ℝ ↦ kDet (hankelSqKernel a) x :=
  Continuous.matrix_det (continuous_matrix fun i j ↦
    (continuous_hankelSqKernel a ha_cont ha_dec).comp
      ((continuous_apply i).prodMk (continuous_apply j) :
        Continuous fun x : Fin n → ℝ ↦ (x i, x j)))
/-- Each Fredholm expansion term for a Hankel-squared kernel is nonnegative. -/
theorem fredholmTerm_hankelSqKernel_nonneg (s : ℝ) (n : ℕ) :
    0 ≤ fredholmTerm (volume.restrict (Set.Ioi s)) (hankelSqKernel a) n := by
  rw [fredholmTerm_def]; exact integral_nonneg fun x ↦ det_hankelSqKernel_nonneg a ha_cont ha_dec x
/-- Hadamard upper bound $I_n(s) \le \left(\int_s^\infty K(x, x)\,dx\right)^n$. -/
theorem fredholmTerm_hankelSqKernel_le_pow (s : ℝ) (n : ℕ) :
    fredholmTerm (volume.restrict (Set.Ioi s)) (hankelSqKernel a) n ≤
      (∫ x in Set.Ioi s, hankelSqKernel a x x) ^ n := by
  rw [fredholmTerm_def]
  simpa only [one_mul] using (integral_det_bound_pow (μ := μI s) (c := 1)
    (continuous_det_hankelSqKernel a ha_cont ha_dec n)
    (fun x ↦ det_hankelSqKernel_nonneg a ha_cont ha_dec x)
    (fun x ↦ by rw [one_mul]; exact det_hankelSqKernel_le_prod a ha_cont ha_dec x)
    (integrableOn_hankelSqKernel_diag a ha_cont ha_dec s)).2
/-- Absolute summability of the Fredholm determinant series for a Hankel-squared kernel. -/
theorem summable_fredholmDet_hankelSqKernel (s : ℝ) :
    Summable fun n : ℕ ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ) *
      fredholmTerm (volume.restrict (Set.Ioi s)) (hankelSqKernel a) n :=
  Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (∫ x in Set.Ioi s, hankelSqKernel a x x))
    fun n ↦ norm_neg_one_pow_div_fac_mul_le
      (fredholmTerm_hankelSqKernel_nonneg a ha_cont ha_dec s n)
      (fredholmTerm_hankelSqKernel_le_pow a ha_cont ha_dec s n)
private lemma tendsto_integral_hankelSqKernel_diag_atTop :
    Tendsto (fun s : ℝ ↦ ∫ x in Ioi s, hankelSqKernel a x x) atTop (𝓝 0) := by
  obtain ⟨M, _, hM⟩ := hankelSqKernel_diag_le_exp a ha_cont ha_dec 0
  refine squeeze_zero_norm' ?_ (by simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    |>.div_const 2 |>.const_mul M))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
    hankelSqKernel_self_nonneg a x)]
  have hle : ∫ x in Ioi s, hankelSqKernel a x x ≤ ∫ x in Ioi s, M * Real.exp (-(2 * x)) :=
    setIntegral_mono_on (integrableOn_hankelSqKernel_diag a ha_cont ha_dec s)
      ((integrableOn_exp_neg_mul (by norm_num : (0 : ℝ) < 2) s).const_mul M)
      measurableSet_Ioi fun x hx ↦ hM x (by linarith [show s < x from hx])
  have hexp : ∫ x in Ioi s, Real.exp (-(2 * x)) = Real.exp (-(2 * s)) / 2 := by
    have hcongr : ∫ x in Ioi s, Real.exp (-(2 * x)) = ∫ x in Ioi s, Real.exp ((-2 : ℝ) * x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [neg_mul]
    rw [hcongr, integral_exp_mul_Ioi (a := -2) (by norm_num) s, neg_mul]; ring
  rwa [integral_const_mul, hexp] at hle
/-- Right-tail asymptotics: $\det(I - K)_{L^2(s, \infty)} \to 1$ as $s \to +\infty$. -/
theorem tendsto_fredholmDet_hankelSqKernel_atTop :
    Tendsto (fun s : ℝ ↦ fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a))
      atTop (𝓝 1) := by
  have hsub : Tendsto (fun s : ℝ ↦ fredholmDet (μI s) (hankelSqKernel a) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ ?_) (by simpa using (Real.continuous_exp.tendsto 0 |>.comp
      (tendsto_integral_hankelSqKernel_diag_atTop a ha_cont ha_dec)).sub_const 1)
    let L : ℝ := ∫ x in Set.Ioi s, hankelSqKernel a x x
    have hsum := summable_fredholmDet_hankelSqKernel a ha_cont ha_dec s
    have hsplit : fredholmDet (μI s) (hankelSqKernel a) - 1 = ∑' k : ℕ,
        (-1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) *
          fredholmTerm (μI s) (hankelSqKernel a) (k + 1) := by
      rw [fredholmDet_def, hsum.tsum_eq_zero_add]; simp [fredholmTerm_zero]
    have hexp : Real.exp L - 1 = ∑' k : ℕ, L ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      have h : Real.exp L = ∑' n : ℕ, L ^ n / (n.factorial : ℝ) := by
        rw [Real.exp_eq_exp_ℝ]; exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) L
      rw [(Real.summable_pow_div_factorial L).tsum_eq_zero_add] at h
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h; linarith
    rw [hsplit, hexp]
    exact (norm_tsum_le_tsum_norm (hsum.comp_injective Nat.succ_injective).norm).trans <|
      Summable.tsum_le_tsum (fun k ↦ norm_neg_one_pow_div_fac_mul_le
          (fredholmTerm_hankelSqKernel_nonneg a ha_cont ha_dec s (k + 1))
          (fredholmTerm_hankelSqKernel_le_pow a ha_cont ha_dec s (k + 1)))
        (hsum.comp_injective Nat.succ_injective).norm
        ((Real.summable_pow_div_factorial L).comp_injective Nat.succ_injective)
  simpa using hsub.add_const 1
end BasicBounds
private lemma exists_tendsto_finset_atTop {α : Type*} [Countable α] :
    ∃ G : ℕ → Finset α, Tendsto G atTop atTop := by
  classical
  rcases isEmpty_or_nonempty α with hE | hNE
  · exact ⟨fun _ ↦ ∅, tendsto_atTop_atTop.mpr fun _ ↦
      ⟨0, fun _ _ ↦ Finset.subset_iff.mpr fun x _ ↦ (hE.false x).elim⟩⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat α; choose idx hidx using he
    exact ⟨fun k ↦ (Finset.range k).image e, tendsto_atTop_atTop.mpr fun F ↦
      ⟨F.sup idx + 1, fun k hk x hx ↦ Finset.mem_image.mpr
        ⟨idx x, Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup hx)
          (Nat.lt_of_succ_le hk)), hidx x⟩⟩⟩
private lemma continuous_eq_zero_on_Ici_of_ae_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hae : f =ᵐ[halfLineMeasure] 0) {u : ℝ} (hu : 0 ≤ u) : f u = 0 := by
  by_contra hne
  have hopen : IsOpen {x : ℝ | f x ≠ 0} := isOpen_ne.preimage hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen u hne
  have hsub : Ioo u (u + δ) ⊆ {x : ℝ | f x ≠ 0} ∩ Ioi (0 : ℝ) := fun x hx ↦
    ⟨hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]; linarith [hx.2]),
      show (0 : ℝ) < x by linarith [hx.1]⟩
  have hnull : halfLineMeasure {x : ℝ | f x ≠ 0} = 0 := by
    rw [show {x : ℝ | f x ≠ 0} = {x : ℝ | f x = 0}ᶜ by ext x; simp]; exact hae
  have hle : volume (Ioo u (u + δ)) ≤ halfLineMeasure {x : ℝ | f x ≠ 0} := by
    rw [Measure.restrict_apply hopen.measurableSet]; exact measure_mono hsub
  rw [hnull, Real.volume_Ioo] at hle
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by linarith))) hle
private lemma det_finiteRank_eq_sum_plucker_expand {m k : ℕ} (ψ : Fin m → ℝ → ℝ) (y : Fin k → ℝ) :
    kDet (fun u v ↦ ∑ j : Fin m, ψ j u * ψ j v) y =
      ∑ s : Set.powersetCard (Fin m) k, ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          ∏ p : Fin k, (ψ (embFin s (σ p)) (y p) * ψ (embFin s (τ p)) (y p)) := by
  let M : Matrix (Fin k) (Fin m) ℝ := Matrix.of fun p j ↦ ψ j (y p)
  have hMM : (Matrix.of fun p q : Fin k ↦ ∑ j : Fin m, ψ j (y p) * ψ j (y q)) = M * Mᵀ := by
    ext p q; simp [M, Matrix.mul_apply]
  rw [kDet, hMM, Matrix.det_mul_transpose_eq_sum_plucker_sq]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hpl : TauCeti.plucker M.row s = ∑ σ : Equiv.Perm (Fin k),
      (Equiv.Perm.sign σ : ℝ) * ∏ p : Fin k, ψ (embFin s (σ p)) (y p) := by
    rw [TauCeti.plucker_apply, ← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [M, embFin, Units.smul_def, zsmul_eq_mul]
  rw [hpl, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by
    rw [Finset.prod_mul_distrib]; ring
private lemma sign_mul_self_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign σ : ℝ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
private lemma integral_prod_psi_orth {m k : ℕ} (ψ : Fin m → ℝ → ℝ) (lam : Fin m → ℝ)
    (hψ_orth : ∀ j l, ∫ u in Ioi (0 : ℝ), ψ j u * ψ l u = if j = l then lam j else 0)
    (f g : Fin k → Fin m) :
    ∫ x : Fin k → ℝ, ∏ p : Fin k, (ψ (f p) (x p) * ψ (g p) (x p)) ∂piM k halfLineMeasure =
      if f = g then ∏ p : Fin k, lam (f p) else 0 := by
  rw [integral_fintype_prod_eq_prod (f := fun (p : Fin k) (u : ℝ) ↦ ψ (f p) u * ψ (g p) u)]
  simp_rw [hψ_orth]; split_ifs with hfg
  · subst hfg; simp
  · obtain ⟨p, hp⟩ : ∃ p : Fin k, f p ≠ g p := by
      by_contra hall; push Not at hall; exact hfg (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)
private lemma sum_powersetCard_neg_eq_prod_one_sub {m : ℕ} (S : Finset (Fin m)) (lam : Fin m → ℝ) :
    (∑' n : ℕ, (-1 : ℝ) ^ n * ∑ t ∈ S.powersetCard n, ∏ j ∈ t, lam j) = ∏ j ∈ S, (1 - lam j) := by
  classical
  have hterm : ∀ n : ℕ, (-1 : ℝ) ^ n * ∑ t ∈ S.powersetCard n, ∏ j ∈ t, lam j =
      ∑ t ∈ S.powersetCard n, ∏ j ∈ t, (-lam j) := fun n ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht ↦ by
      rw [Finset.prod_neg, (Finset.mem_powersetCard.mp ht).2]
  simp_rw [hterm]; rw [tsum_eq_sum (s := Finset.range (S.card + 1))]
  · have hmaps : ∀ t ∈ S.powerset, t.card ∈ Finset.range (S.card + 1) := fun t ht ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp ht)))
    have hfib : ∑ n ∈ Finset.range (S.card + 1), ∑ t ∈ S.powersetCard n, ∏ j ∈ t, (-lam j) =
        ∑ t ∈ S.powerset, ∏ j ∈ t, (-lam j) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun n _ ↦
        Finset.sum_congr (by ext t; simp [Finset.mem_powersetCard]) fun _ _ ↦ rfl
    rw [hfib, ← Finset.prod_one_add]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  · intro n hn; simp [Finset.powersetCard_eq_empty.mpr
      (Nat.lt_of_not_le (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn))]
private lemma powersetCard_image_ofFinEmbEquiv {m k : ℕ} (s : Set.powersetCard (Fin m) k) :
    Finset.univ.image (embFin s : Fin k → Fin m) = (s : Finset (Fin m)) := by
  ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j
private lemma sum_powersetCard_of_equiv {m k : ℕ} (f : Finset (Fin m) → ℝ) :
    ∑ s : Set.powersetCard (Fin m) k, f (s : Finset (Fin m)) =
      ∑ t ∈ Finset.univ.powersetCard k, f t := by
  let e : Set.powersetCard (Fin m) k ≃ ↥((Finset.univ : Finset (Fin m)).powersetCard k) :=
    Equiv.subtypeEquivRight fun t ↦ by simp [Set.powersetCard.mem_iff, Finset.mem_powersetCard]
  rw [← Finset.sum_coe_sort (Finset.univ.powersetCard k) f]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
private lemma neg_one_pow_div_fac_mul_fac (n : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ n / (n.factorial : ℝ) * ((n.factorial : ℝ) * x) = (-1 : ℝ) ^ n * x := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]
private lemma fredholmDet_finiteRank {m : ℕ} (ψ : Fin m → ℝ → ℝ) (lam : Fin m → ℝ)
    (hψ_mem : ∀ j, MemLp (ψ j) 2 halfLineMeasure)
    (hψ_orth : ∀ j k, ∫ u in Ioi (0 : ℝ), ψ j u * ψ k u = if j = k then lam j else 0) :
    fredholmDet halfLineMeasure (fun u v ↦ ∑ j : Fin m, ψ j u * ψ j v) =
      ∏ j : Fin m, (1 - lam j) := by
  classical
  have hterm : ∀ n : ℕ, fredholmTerm halfLineMeasure (fun u v ↦ ∑ j : Fin m, ψ j u * ψ j v) n =
      (n.factorial : ℝ) * ∑ t ∈ Finset.univ.powersetCard n, ∏ j ∈ t, lam j := fun n ↦ by
    let μ₀ := halfLineMeasure; rw [fredholmTerm_def]; simp_rw [det_finiteRank_eq_sum_plucker_expand]
    let F (s : Set.powersetCard (Fin m) n) (σ τ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : ℝ :=
      ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
        ∏ p : Fin n, (ψ (embFin s (σ p)) (x p) * ψ (embFin s (τ p)) (x p))
    have hint : ∀ s σ τ, Integrable (F s σ τ) (piM n μ₀) := fun _ _ _ ↦
      (Integrable.fintype_prod fun _ ↦ (hψ_mem _).integrable_mul (hψ_mem _)).const_mul _
    change ∫ x, ∑ s, ∑ σ, ∑ τ, F s σ τ x ∂piM n μ₀ = _
    rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun σ _ ↦
      integrable_finsetSum _ fun τ _ ↦ hint s σ τ]
    have hsub : ∀ s : Set.powersetCard (Fin m) n, ∫ x, ∑ σ, ∑ τ, F s σ τ x ∂piM n μ₀ =
        (n.factorial : ℝ) * ∏ j ∈ (s : Finset (Fin m)), lam j := fun s ↦ by
      let e : Fin n ↪o Fin m := embFin s
      rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint s σ τ]
      have hinner (σ : Equiv.Perm (Fin n)) :
          ∫ x, ∑ τ, F s σ τ x ∂piM n μ₀ = ∏ q : Fin n, lam (e q) := by
        rw [integral_finsetSum _ fun τ _ ↦ hint s σ τ]
        have hdiag (τ : Equiv.Perm (Fin n)) :
            ∫ x, F s σ τ x ∂piM n μ₀ = if τ = σ then ∏ q : Fin n, lam (e q) else 0 := by
          dsimp only [F]; rw [integral_const_mul, integral_prod_psi_orth ψ lam hψ_orth]
          have hiff : (fun p : Fin n ↦ e (σ p)) = (fun p ↦ e (τ p)) ↔ τ = σ :=
            ⟨fun h ↦ Equiv.ext fun p ↦ (e.injective (congrFun h p)).symm, fun h ↦ h ▸ rfl⟩
          change _ * (if (fun p : Fin n ↦ e (σ p)) = (fun p ↦ e (τ p)) then _ else _) = _
          rw [if_congr hiff rfl rfl]; split_ifs with hτσ
          · subst hτσ; rw [sign_mul_self_real, one_mul]; exact Equiv.prod_comp τ fun q ↦ lam (e q)
          · rw [mul_zero]
        rw [Finset.sum_congr rfl fun τ _ ↦ hdiag τ, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ σ)]
      rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← powersetCard_image_ofFinEmbEquiv s,
        Finset.prod_image fun _ _ _ _ h ↦ e.injective h]
    simp_rw [hsub, ← Finset.mul_sum]; congr 1
    exact sum_powersetCard_of_equiv (fun t ↦ ∏ j ∈ t, lam j)
  rw [fredholmDet_def]; simp_rw [hterm, neg_one_pow_div_fac_mul_fac]
  exact sum_powersetCard_neg_eq_prod_one_sub Finset.univ lam
private lemma tsum_borderedTerm_finiteRank {m : ℕ} (ψ : Fin m → ℝ → ℝ) (lam : Fin m → ℝ)
    (hψ_mem : ∀ j, MemLp (ψ j) 2 halfLineMeasure)
    (hψ_orth : ∀ j k, ∫ u in Ioi (0 : ℝ), ψ j u * ψ k u = if j = k then lam j else 0) :
    (∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) * ∫ x : Fin n → ℝ,
      kDet (fun u v ↦ ∑ j : Fin m, ψ j u * ψ j v) (consR 0 x) ∂piM n halfLineMeasure) =
      ∑ j : Fin m, (ψ j 0) ^ 2 * ∏ i ∈ Finset.univ.erase j, (1 - lam i) := by
  classical
  have hterm : ∀ n : ℕ, ∫ x : Fin n → ℝ,
      kDet (fun u v ↦ ∑ j : Fin m, ψ j u * ψ j v) (consR 0 x) ∂piM n halfLineMeasure =
      (n.factorial : ℝ) * ∑ j : Fin m, (ψ j 0) ^ 2 *
        ∑ u ∈ (Finset.univ.erase j).powersetCard n, ∏ i ∈ u, lam i := fun n ↦ by
    let μ₀ := halfLineMeasure
    simp_rw [det_finiteRank_eq_sum_plucker_expand, Fin.prod_univ_succ, consR, Fin.cons_zero,
      Fin.cons_succ]
    let F (s : Set.powersetCard (Fin m) (n + 1)) (σ τ : Equiv.Perm (Fin (n + 1)))
        (x : Fin n → ℝ) : ℝ :=
      ((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
        ((ψ (embFin s (σ 0)) 0 * ψ (embFin s (τ 0)) 0) *
          ∏ p : Fin n, (ψ (embFin s (σ p.succ)) (x p) * ψ (embFin s (τ p.succ)) (x p)))
    have hint : ∀ s σ τ, Integrable (F s σ τ) (piM n μ₀) := fun s σ τ ↦
      ((Integrable.fintype_prod fun _ : Fin n ↦ (hψ_mem _).integrable_mul (hψ_mem _)).const_mul
        (((Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ)) *
          (ψ (embFin s (σ 0)) 0 * ψ (embFin s (τ 0)) 0))).congr
        (Eventually.of_forall fun _ ↦ by dsimp only [Pi.mul_apply, F]; ring)
    change ∫ x, ∑ s, ∑ σ, ∑ τ, F s σ τ x ∂piM n μ₀ = _
    rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun σ _ ↦
      integrable_finsetSum _ fun τ _ ↦ hint s σ τ]
    have hsub : ∀ s : Set.powersetCard (Fin m) (n + 1), ∫ x, ∑ σ, ∑ τ, F s σ τ x ∂piM n μ₀ =
        (n.factorial : ℝ) * ∑ j ∈ (s : Finset (Fin m)), (ψ j 0) ^ 2 *
          ∏ i ∈ (s : Finset (Fin m)).erase j, lam i := fun s ↦ by
      let e : Fin (n + 1) ↪o Fin m := embFin s
      rw [integral_finsetSum _ fun σ _ ↦ integrable_finsetSum _ fun τ _ ↦ hint s σ τ]
      have hinner (σ : Equiv.Perm (Fin (n + 1))) : ∫ x, ∑ τ, F s σ τ x ∂piM n μ₀ =
          (ψ (e (σ 0)) 0) ^ 2 * ∏ p : Fin n, lam (e (σ p.succ)) := by
        rw [integral_finsetSum _ fun τ _ ↦ hint s σ τ]
        have hdiag (τ : Equiv.Perm (Fin (n + 1))) : ∫ x, F s σ τ x ∂piM n μ₀ =
            if τ = σ then (ψ (e (σ 0)) 0) ^ 2 * ∏ p : Fin n, lam (e (σ p.succ)) else 0 := by
          dsimp only [F]; rw [integral_const_mul, integral_const_mul,
            integral_prod_psi_orth ψ lam hψ_orth]
          have hiff : (fun p : Fin n ↦ e (σ p.succ)) = (fun p ↦ e (τ p.succ)) ↔ τ = σ := by
            refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
            have hall : ∀ p : Fin n, σ p.succ = τ p.succ := fun p ↦ e.injective (congrFun h p)
            have h0 : σ 0 = τ 0 := by
              by_contra h0ne; obtain ⟨q, hq⟩ := σ.surjective (τ 0)
              exact Fin.cases (fun hq0 ↦ h0ne hq0)
                (fun p hqp ↦ (Fin.succ_ne_zero p) (τ.injective (by rw [← hall p, hqp]))) q hq
            exact Equiv.ext fun q ↦ Fin.cases h0.symm (fun p ↦ (hall p).symm) q
          change _ * (_ * if (fun p : Fin n ↦ e (σ p.succ)) = _ then _ else _) = _
          rw [if_congr hiff rfl rfl]; split_ifs with hτσ
          · subst hτσ; rw [sign_mul_self_real, one_mul, sq]
          · simp
        rw [Finset.sum_congr rfl fun τ _ ↦ hdiag τ, Finset.sum_ite_eq',
          ite_eq_left (Finset.mem_univ σ)]
      rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, Fintype.sum_equiv Equiv.Perm.decomposeFin
        (fun σ ↦ (ψ (e (σ 0)) 0) ^ 2 * ∏ p : Fin n, lam (e (σ p.succ)))
        (fun q : Fin (n + 1) × Equiv.Perm (Fin n) ↦
          (ψ (e q.1) 0) ^ 2 * ∏ r ∈ Finset.univ.erase q.1, lam (e r)) fun σ ↦ by
        obtain ⟨k, ρ, rfl⟩ : ∃ k ρ, σ = Equiv.Perm.decomposeFin.symm (k, ρ) :=
          ⟨(Equiv.Perm.decomposeFin σ).1, (Equiv.Perm.decomposeFin σ).2, by simp⟩
        simp only [Equiv.apply_symm_apply, Equiv.Perm.decomposeFin_symm_apply_zero,
          Equiv.Perm.decomposeFin_symm_apply_succ]; congr 1
        rw [Equiv.prod_comp ρ fun p : Fin n ↦ lam (e (Equiv.swap 0 k p.succ))]
        refine Finset.prod_nbij (fun p : Fin n ↦ Equiv.swap 0 k p.succ)
          (fun p _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero p
            ((Equiv.swap 0 k).injective (by simpa using h)), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective _ ((Equiv.swap 0 k).injective h))
          (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨p, hp⟩ := Fin.exists_succ_eq.mpr fun h ↦
          (Finset.mem_erase.mp hr).1 ((Equiv.swap 0 k).injective (by simpa using h))
        exact ⟨p, Finset.mem_univ p, by dsimp only; rw [hp, Equiv.swap_apply_self]⟩]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      simp_rw [nsmul_eq_mul]
      rw [← powersetCard_image_ofFinEmbEquiv s, Finset.sum_image fun _ _ _ _ h ↦ e.injective h]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.image_erase e.injective Finset.univ k,
        Finset.prod_image fun _ _ _ _ h ↦ e.injective h]
    simp_rw [hsub, ← Finset.mul_sum]; congr 1
    rw [sum_powersetCard_of_equiv (fun t ↦ ∑ j ∈ t, (ψ j 0) ^ 2 * ∏ i ∈ t.erase j, lam i)]
    trans ∑ j : Fin m, ∑ t ∈ (Finset.univ.powersetCard (n + 1)).filter (j ∈ ·),
        (ψ j 0) ^ 2 * ∏ i ∈ t.erase j, lam i
    · simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun t ↦ t.erase j) (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ h ↦ ?_)
        (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
      · obtain ⟨htp, hjt⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase j (Finset.subset_univ t), ?_⟩
        rw [Finset.card_erase_of_mem hjt, (Finset.mem_powersetCard.mp htp).2]; omega
      · rw [← Finset.insert_erase (Finset.mem_filter.mp ht₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp ht₂).2]; exact congrArg (insert j) h
      · obtain ⟨husub, hucard⟩ := Finset.mem_powersetCard.mp hu
        have hjn : j ∉ u := fun hju ↦ (Finset.mem_erase.mp (husub hju)).1 rfl
        exact ⟨insert j u, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hjn, hucard]⟩,
          Finset.mem_insert_self j u⟩, Finset.erase_insert hjn⟩
  simp_rw [hterm, neg_one_pow_div_fac_mul_fac]
  have hre : ∀ n : ℕ, (-1 : ℝ) ^ n * ∑ j : Fin m, (ψ j 0) ^ 2 *
      ∑ u ∈ (Finset.univ.erase j).powersetCard n, ∏ i ∈ u, lam i = ∑ j : Fin m, (ψ j 0) ^ 2 *
      ((-1 : ℝ) ^ n * ∑ u ∈ (Finset.univ.erase j).powersetCard n, ∏ i ∈ u, lam i) := fun n ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hre]; refine (hasSum_sum fun j _ ↦ ?_).tsum_eq
  have hsum_j : Summable fun n : ℕ ↦
      (-1 : ℝ) ^ n * ∑ u ∈ (Finset.univ.erase j).powersetCard n, ∏ i ∈ u, lam i := by
    refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn ↦ ?_
    have hcard : (Finset.univ.erase j).card ≤ m :=
      (Finset.card_le_card (Finset.erase_subset _ _)).trans (by simp)
    simp [Finset.powersetCard_eq_empty.mpr (Nat.lt_of_le_of_lt hcard
      (Nat.lt_of_not_le (by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn)))]
  rw [← sum_powersetCard_neg_eq_prod_one_sub]; exact hsum_j.hasSum.mul_left ((ψ j 0) ^ 2)
private lemma posSemidef_det_le_prod_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : M.det ≤ ∏ i : ι, M i i := by
  let S : Matrix ι ι ℝ := CFC.sqrt M
  have hS : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  let v : ι → EuclideanSpace ℝ ι := fun i ↦ WithLp.toLp 2 (fun k ↦ S k i)
  have hgram : Matrix.gram ℝ v = M := by
    ext i j; rw [Matrix.gram_apply, PiLp.inner_apply, ← hSS, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hki : S k i = S i k := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hS i) k
    simp [v, hki, mul_comm]
  have hnorm : ∀ i : ι, ‖v i‖ ^ 2 = M i i := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.gram_apply, hgram]
  simpa [hgram, hnorm] using Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) v
section FixedSpec
variable (a : ℝ → ℝ) (ha_cont : Continuous a) (ha_dec : HasExpDecayOnIci a)
include ha_cont ha_dec
private lemma exists_spectral_exhaustion (s : ℝ) :
    ∃ (S : Set HalfLineL2) (b : HilbertBasis S ℝ HalfLineL2) (ν : S → ℝ)
      (G : ℕ → Finset {i : S // ν i ≠ 0}),
      (∀ i : S, hankelOp a ha_cont ha_dec s (b i) = ν i • b i) ∧
      (∀ i : S, hankelSqOp a ha_cont ha_dec s (b i) = (ν i ^ 2) • b i) ∧
      Summable (fun i : S ↦ ν i ^ 2) ∧
      (∀ i : S, ν i = 0 → ∀ u : ℝ, 0 ≤ u → ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ = 0) ∧
      (∀ i : S, ∫ u in Ioi (0 : ℝ), ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ *
        ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ = ν i ^ 2) ∧
      (∀ i j : S, i ≠ j → ∫ u in Ioi (0 : ℝ), ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ *
        ⟪shiftVec a ha_cont ha_dec (s + u), b j⟫_ℝ = 0) ∧ Tendsto G atTop atTop := by
  let As := hankelOp a ha_cont ha_dec s
  have hsymm : ((As : HalfLineL2 →L[ℝ] HalfLineL2) : HalfLineL2 →ₗ[ℝ] HalfLineL2).IsSymmetric :=
    fun x y ↦ by
      change ⟪As x, y⟫_ℝ = ⟪x, As y⟫_ℝ
      rw [← ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_hankelOp a ha_cont ha_dec s)]
  obtain ⟨S, b, ν, hb, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_hankelOp a ha_cont ha_dec s) hsymm
  have heig : ∀ i : S, As (b i) = ν i • b i := fun i ↦ by
    rw [hb]; exact Module.End.mem_eigenspace_iff.mp (hev i).1
  have heig2 : ∀ i : S, hankelSqOp a ha_cont ha_dec s (b i) = (ν i ^ 2) • b i := fun i ↦ by
    rw [hankelSqOp_def, ContinuousLinearMap.comp_apply, heig i, map_smul, heig i, smul_smul, sq]
  have hsum_sq : Summable (fun i : S ↦ ν i ^ 2) :=
    ((isHilbertSchmidt_hankelOp a ha_cont ha_dec s).summable_norm_sq_apply b).congr fun i ↦ by
      rw [heig i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  have _ : Countable {i : S // ν i ≠ 0} := by
    have hs := hsum_sq.countable_support
    rw [← show {i : S | ν i ≠ 0} = Function.support fun i : S ↦ ν i ^ 2 by
      ext i; simp [Function.mem_support]] at hs
    exact hs.to_subtype
  obtain ⟨G, hG⟩ := exists_tendsto_finset_atTop (α := {i : S // ν i ≠ 0})
  have hψ_ae : ∀ i : S, (fun u : ℝ ↦ ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ)
      =ᵐ[halfLineMeasure] (As (b i) : ℝ → ℝ) :=
    fun i ↦ (coeFn_hankelOp_eq_inner a ha_cont ha_dec s (b i)).symm
  have hinner_eq : ∀ i j : S, ∫ u in Ioi (0 : ℝ), ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ *
      ⟪shiftVec a ha_cont ha_dec (s + u), b j⟫_ℝ = ⟪As (b i), As (b j)⟫_ℝ := fun i j ↦ by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hψ_ae i, hψ_ae j] with u hui huj
    rw [hui, huj, RCLike.inner_apply, conj_trivial, mul_comm]
  refine ⟨S, b, ν, G, heig, heig2, hsum_sq, fun i hi u hu ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, hG⟩
  · refine continuous_eq_zero_on_Ici_of_ae_zero
      (((continuous_shiftVec a ha_cont ha_dec).comp (continuous_const.add continuous_id)).inner
        continuous_const) ?_ hu
    filter_upwards [hψ_ae i, Lp.coeFn_zero ℝ 2 halfLineMeasure] with v hv h0
    dsimp only [Function.comp_apply, Pi.add_apply, id_eq]; rw [hv, heig i, hi, zero_smul]; exact h0
  · rw [hinner_eq i i, heig i, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      b.orthonormal.1 i, conj_trivial, one_pow, mul_one, ← sq]
  · rw [hinner_eq i j, heig i, heig j, inner_smul_left, inner_smul_right,
      b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
private lemma eig_sq_le_opNorm_hankelSqOp (s : ℝ) {S : Set HalfLineL2}
    (b : HilbertBasis S ℝ HalfLineL2) {ν : S → ℝ}
    (heig2 : ∀ i : S, hankelSqOp a ha_cont ha_dec s (b i) = (ν i ^ 2) • b i) (i : S) :
    ν i ^ 2 ≤ ‖hankelSqOp a ha_cont ha_dec s‖ := by
  have h1 := (hankelSqOp a ha_cont ha_dec s).le_opNorm (b i)
  rwa [heig2 i, norm_smul, b.orthonormal.1 i, mul_one, mul_one,
    Real.norm_of_nonneg (sq_nonneg _)] at h1
private lemma tendsto_spectral_fredholm_and_bordered (s : ℝ) {S : Set HalfLineL2} [DecidableEq S]
    (b : HilbertBasis S ℝ HalfLineL2) (ν : S → ℝ)
    (hzero : ∀ i : S, ν i = 0 → ∀ u : ℝ, 0 ≤ u → ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ = 0)
    (hdiag : ∀ i : S, ∫ u in Ioi (0 : ℝ), ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ *
      ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ = ν i ^ 2)
    (hoff : ∀ i j : S, i ≠ j → ∫ u in Ioi (0 : ℝ), ⟪shiftVec a ha_cont ha_dec (s + u), b i⟫_ℝ *
      ⟪shiftVec a ha_cont ha_dec (s + u), b j⟫_ℝ = 0)
    {G : ℕ → Finset {i : S // ν i ≠ 0}} (hG : Tendsto G atTop atTop) :
    Tendsto (fun k : ℕ ↦ ∏ j ∈ G k, (1 - ν j.1 ^ 2)) atTop
      (𝓝 (fredholmDet (μI s) (hankelSqKernel a))) ∧
    Tendsto (fun k : ℕ ↦ ∑ j ∈ G k, ⟪shiftVec a ha_cont ha_dec s, b j.1⟫_ℝ ^ 2 *
        ∏ i ∈ (G k).erase j, (1 - ν i.1 ^ 2)) atTop
      (𝓝 (∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) * ∫ x : Fin n → ℝ,
        kDet (fun u v ↦ hankelSqKernel a (s + u) (s + v)) (consR 0 x) ∂piM n halfLineMeasure)) := by
  classical
  let sv := shiftVec a ha_cont ha_dec; let μ₀ := halfLineMeasure
  let ψ : S → ℝ → ℝ := fun i u ↦ ⟪sv (s + u), b i⟫_ℝ
  let K_s : ℝ → ℝ → ℝ := fun u v ↦ hankelSqKernel a (s + u) (s + v)
  let K_k : ℕ → ℝ → ℝ → ℝ := fun k u v ↦ ∑ j ∈ G k, ψ j.1 u * ψ j.1 v
  have hψ_mem : ∀ i : S, MemLp (ψ i) 2 μ₀ := fun i ↦
    (Lp.memLp (hankelOp a ha_cont ha_dec s (b i))).ae_eq
      (coeFn_hankelOp_eq_inner a ha_cont ha_dec s (b i))
  have hψ_cont : ∀ i : S, Continuous (ψ i) := fun i ↦
    ((continuous_shiftVec a ha_cont ha_dec).comp (continuous_const.add continuous_id)).inner
      continuous_const
  have hparseval : ∀ u v : ℝ, HasSum (fun i : S ↦ ψ i u * ψ i v) (K_s u v) := fun u v ↦ by
    have hp := b.hasSum_inner_mul_inner (sv (s + u)) (sv (s + v))
    rw [inner_shiftVec_eq_hankelSqKernel] at hp
    exact hp.congr_fun fun i ↦ by dsimp only [ψ]; rw [real_inner_comm (b i) (sv (s + v))]
  have hK_k_ptwise : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → Tendsto (fun k ↦ K_k k u v) atTop (𝓝 (K_s u v)) :=
    fun u v hu _ ↦ ((hasSum_subtype_iff_of_support_subset (s := {i : S | ν i ≠ 0}) fun i hi h0 ↦
      hi (show ψ i u * ψ i v = 0 by dsimp only [ψ]; rw [hzero i h0 u hu, zero_mul])).mpr
      (hparseval u v)).comp hG
  have hK_k_diag_le : ∀ k : ℕ, ∀ u : ℝ, K_k k u u ≤ K_s u u := fun k u ↦ by
    have hle := (hparseval u u).summable.sum_le_tsum ((G k).image Subtype.val)
      (fun _ _ ↦ mul_self_nonneg _)
    rwa [(hparseval u u).tsum_eq, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)] at hle
  have hdet_bounds : ∀ k n : ℕ, ∀ x : Fin n → ℝ,
      0 ≤ kDet (K_k k) x ∧ kDet (K_k k) x ≤ ∏ p : Fin n, K_s (x p) (x p) := fun k n x ↦ by
    let V : ℝ → EuclideanSpace ℝ (G k) := fun u ↦ WithLp.toLp 2 (fun j : G k ↦ ψ j.1.1 u)
    have hV : ∀ u v : ℝ, ⟪V u, V v⟫_ℝ = K_k k u v := fun u v ↦ by
      dsimp only [K_k]; rw [PiLp.inner_apply, ← Finset.sum_coe_sort (G k)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [V, mul_comm]
    have hVn : ∀ u : ℝ, ‖V u‖ ^ 2 = K_k k u u := fun u ↦ by rw [← real_inner_self_eq_norm_sq, hV]
    have h1 : kDet (K_k k) x ≤ ∏ p : Fin n, K_k k (x p) (x p) := by
      simpa only [hV, hVn] using det_gramKernel_le_prod V x
    exact ⟨by simpa only [hV] using det_gramKernel_nonneg V x,
      h1.trans (Finset.prod_le_prod₀ (fun p _ ↦ by rw [← hVn]; exact sq_nonneg _)
        fun p _ ↦ hK_k_diag_le k (x p))⟩
  have hK_s_diag_int : Integrable (fun u : ℝ ↦ K_s u u) μ₀ :=
    ((measurePreserving_add_left_Ioi s).integrable_comp_emb
      (MeasurableEquiv.addLeft s).measurableEmbedding
      (g := fun x : ℝ ↦ hankelSqKernel a x x)).mpr
      (integrableOn_hankelSqKernel_diag a ha_cont ha_dec s)
  have hK_k_det_cont : ∀ k n : ℕ, Continuous fun x : Fin n → ℝ ↦ kDet (K_k k) x := fun k n ↦
    Continuous.matrix_det (continuous_matrix fun p q ↦ continuous_finsetSum (G k) fun j _ ↦
      ((hψ_cont j.1).comp (continuous_apply p)).mul ((hψ_cont j.1).comp (continuous_apply q)))
  have hdet_lim_pt : ∀ (n : ℕ) (x : Fin n → ℝ), (∀ p : Fin n, 0 ≤ x p) →
      Tendsto (fun k : ℕ ↦ kDet (K_k k) x) atTop (𝓝 (kDet K_s x)) := fun n x hx ↦ by
    simp_rw [kDet, Matrix.det_apply]
    exact tendsto_finsetSum Finset.univ fun σ _ ↦ Tendsto.const_smul
      (tendsto_finsetProd Finset.univ fun p _ ↦ hK_k_ptwise (x (σ p)) (x p) (hx (σ p)) (hx p)) _
  have hae_pos : ∀ n : ℕ, ∀ᵐ x : Fin n → ℝ ∂piM n μ₀, ∀ p : Fin n, 0 < x p := fun n ↦
    ae_all_iff.mpr fun p ↦ (Measure.tendsto_eval_ae_ae (i := p)).eventually
      (ae_restrict_mem measurableSet_Ioi)
  let L : ℝ := ∫ u in Ioi (0 : ℝ), K_s u u
  have hK_k_eval : ∀ k : ℕ, fredholmDet μ₀ (K_k k) = ∏ j ∈ G k, (1 - ν j.1 ^ 2) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ n / (n.factorial : ℝ) *
        ∫ x : Fin n → ℝ, kDet (K_k k) (consR 0 x) ∂piM n μ₀) =
        ∑ j ∈ G k, ⟪sv s, b j.1⟫_ℝ ^ 2 * ∏ i ∈ (G k).erase j, (1 - ν i.1 ^ 2) := fun k ↦ by
    let e : Fin (Fintype.card (G k)) ≃ (G k) := (Fintype.equivFin (G k)).symm
    have hK_eq : K_k k = fun u v ↦ ∑ r, ψ (e r).1.1 u * ψ (e r).1.1 v := by
      ext u v; dsimp only [K_k]; rw [← Finset.sum_coe_sort (G k)]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    have horth_e : ∀ r₁ r₂ : Fin (Fintype.card (G k)),
        ∫ u in Ioi (0 : ℝ), ψ (e r₁).1.1 u * ψ (e r₂).1.1 u =
          if r₁ = r₂ then ν (e r₁).1.1 ^ 2 else 0 := fun r₁ r₂ ↦ by
      by_cases h : r₁ = r₂
      · subst h; simpa [ψ] using hdiag (e r₁).1.1
      · rw [ite_eq_right h]
        exact hoff _ _ fun heq ↦ h (e.injective (Subtype.ext (Subtype.ext heq)))
    refine ⟨?_, ?_⟩
    · rw [hK_eq, fredholmDet_finiteRank _ _ (fun _ ↦ hψ_mem _) horth_e,
        ← Finset.prod_coe_sort (G k) (fun j ↦ 1 - ν j.1 ^ 2)]
      exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
    · rw [hK_eq, tsum_borderedTerm_finiteRank _ _ (fun _ ↦ hψ_mem _) horth_e,
        ← Finset.sum_coe_sort (G k) (fun j ↦
          ⟪sv s, b j.1⟫_ℝ ^ 2 * ∏ i ∈ (G k).erase j, (1 - ν i.1 ^ 2))]
      refine Fintype.sum_equiv e _ _ fun r ↦ ?_
      rw [show ψ (e r).1.1 0 = ⟪sv s, b (e r).1.1⟫_ℝ by simp [ψ]]; congr 1
      refine Finset.prod_nbij (fun r' ↦ (e r').1)
        (fun r' hr' ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hr').1 (e.injective (Subtype.ext h)), (e r').2⟩)
        (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
        (fun i hi ↦ ⟨e.symm ⟨i, Finset.mem_of_mem_erase hi⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hi).1
            (by have := congrArg (fun x ↦ (e x).1) h; simpa using this), Finset.mem_univ _⟩,
          by simp⟩) (fun _ _ ↦ rfl)
  refine ⟨?_, ?_⟩
  · rw [fredholmDet_hankelSqKernel_shift]
    have hterm_lim : ∀ n : ℕ, Tendsto (fun k ↦ fredholmTerm μ₀ (K_k k) n) atTop
        (𝓝 (fredholmTerm μ₀ K_s n)) := fun n ↦ by
      simp_rw [fredholmTerm_def]
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x : Fin n → ℝ ↦ ∏ p : Fin n, K_s (x p) (x p))
        (fun k ↦ (hK_k_det_cont k n).aestronglyMeasurable)
        (Integrable.fintype_prod fun _ ↦ hK_s_diag_int)
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hdet_bounds k n x).1]; exact (hdet_bounds k n x).2) ?_
      filter_upwards [hae_pos n] with x hx; exact hdet_lim_pt n x fun p ↦ (hx p).le
    refine (tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial L)
      (fun n ↦ (hterm_lim n).const_mul _) (Eventually.of_forall fun k n ↦ ?_)).congr
      fun k ↦ (hK_k_eval k).1
    refine norm_neg_one_pow_div_fac_mul_le
      (by rw [fredholmTerm_def]; exact integral_nonneg fun x ↦ (hdet_bounds k n x).1) ?_
    rw [fredholmTerm_def]
    simpa only [one_mul, L] using (integral_det_bound_pow (μ := μ₀) (c := 1) (hK_k_det_cont k n)
      (fun x ↦ (hdet_bounds k n x).1) (fun x ↦ by rw [one_mul]; exact (hdet_bounds k n x).2)
      hK_s_diag_int).2
  · have hbd_cons : ∀ k n : ℕ, ∀ x : Fin n → ℝ,
        0 ≤ kDet (K_k k) (consR 0 x) ∧
        kDet (K_k k) (consR 0 x) ≤ K_s 0 0 * ∏ p : Fin n, K_s (x p) (x p) := fun k n x ↦ by
      simpa only [Fin.prod_univ_succ, consR, Fin.cons_zero, Fin.cons_succ] using
        hdet_bounds k (n + 1) (consR 0 x)
    have hbterm_lim : ∀ n : ℕ, Tendsto (fun k ↦ ∫ x : Fin n → ℝ, kDet (K_k k) (consR 0 x) ∂piM n μ₀)
        atTop (𝓝 (∫ x : Fin n → ℝ, kDet K_s (consR 0 x) ∂piM n μ₀)) := fun n ↦ by
      refine tendsto_integral_of_dominated_convergence
        (bound := fun x : Fin n → ℝ ↦ K_s 0 0 * ∏ p : Fin n, K_s (x p) (x p))
        (fun k ↦ ((hK_k_det_cont k (n + 1)).comp (continuous_consR n 0)).aestronglyMeasurable)
        ((Integrable.fintype_prod fun _ ↦ hK_s_diag_int).const_mul (K_s 0 0))
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hbd_cons k n x).1]; exact (hbd_cons k n x).2) ?_
      filter_upwards [hae_pos n] with x hx
      exact hdet_lim_pt (n + 1) (consR 0 x) fun p ↦ Fin.cases le_rfl (fun r ↦ (hx r).le) p
    refine (tendsto_tsum_of_dominated_convergence
      ((Real.summable_pow_div_factorial L).mul_left (K_s 0 0))
      (fun n ↦ (hbterm_lim n).const_mul _) (Eventually.of_forall fun k n ↦ ?_)).congr
      fun k ↦ (hK_k_eval k).2
    rw [← mul_div_assoc]; exact norm_neg_one_pow_div_fac_mul_le
      (integral_nonneg fun x ↦ (hbd_cons k n x).1)
      (integral_det_bound_pow (μ := μ₀) (d := fun u ↦ K_s u u) (c := K_s 0 0)
        (f := fun x : Fin n → ℝ ↦ kDet (K_k k) (consR 0 x))
        ((hK_k_det_cont k (n + 1)).comp (continuous_consR n 0))
        (fun x ↦ (hbd_cons k n x).1) (fun x ↦ (hbd_cons k n x).2) hK_s_diag_int).2
/-- Strict positivity of the scalar Fredholm determinant when $\|K_s\| < 1$. -/
theorem fredholmDet_hankelSqKernel_pos (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    0 < fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a) := by
  classical
  obtain ⟨S, b, ν, G, _, heig2, hsum_sq, hzero, hdiag, hoff, hG⟩ :=
    exists_spectral_exhaustion a ha_cont ha_dec s
  have hlim1 :=
    (tendsto_spectral_fredholm_and_bordered a ha_cont ha_dec s b ν hzero hdiag hoff hG).1
  let r : ℝ := ‖hankelSqOp a ha_cont ha_dec s‖
  have hν_le : ∀ i : S, ν i ^ 2 ≤ r := eig_sq_le_opNorm_hankelSqOp a ha_cont ha_dec s b heig2
  have hsum_log : Summable fun j : {i : S // ν i ≠ 0} ↦ Real.log (1 - ν j.1 ^ 2) := by
    refine Summable.of_norm_bounded
      ((hsum_sq.subtype (fun i : S ↦ ν i ≠ 0)).mul_right (1 - r)⁻¹) fun j ↦ ?_
    have hpos : 0 < 1 - ν j.1 ^ 2 := by linarith [hν_le j.1]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at hinv
    have hstep : (1 - ν j.1 ^ 2)⁻¹ - 1 ≤ ν j.1 ^ 2 * (1 - r)⁻¹ := by
      rw [show (1 - ν j.1 ^ 2)⁻¹ - 1 = ν j.1 ^ 2 * (1 - ν j.1 ^ 2)⁻¹ by field_simp [hpos.ne']; ring]
      have := sub_pos.mpr hnorm; have := hν_le j.1; gcongr
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hpos.le (by linarith [sq_nonneg (ν j.1)]))]
    linarith
  have hlim2 : Tendsto (fun k : ℕ ↦ ∏ j ∈ G k, (1 - ν j.1 ^ 2)) atTop
      (𝓝 (Real.exp (∑' j : {i : S // ν i ≠ 0}, Real.log (1 - ν j.1 ^ 2)))) := by
    have hexp_eq : ∀ k : ℕ, ∏ j ∈ G k, (1 - ν j.1 ^ 2) =
        Real.exp (∑ j ∈ G k, Real.log (1 - ν j.1 ^ 2)) := fun k ↦ by
      rw [Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ ↦ (Real.exp_log (by linarith [hν_le j.1])).symm
    simp_rw [hexp_eq]; exact (Real.continuous_exp.tendsto _).comp (hsum_log.hasSum.comp hG)
  rw [tendsto_nhds_unique hlim1 hlim2]; exact Real.exp_pos _
/-- **Hadamard / Fischer upper bound** for the scalar Fredholm determinant:
for any finite orthonormal family $f_0, \dots, f_{m-1} \in L^2(0, \infty)$,
$\det(I - K)_{L^2(s, \infty)} \le \prod_{i=0}^{m-1} (1 - \langle f_i, K_s f_i \rangle)$. -/
theorem fredholmDet_hankelSqKernel_le_prod_one_sub_inner (s : ℝ)
    (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1)
    {m : ℕ} (f : Fin m → HalfLineL2) (horth : Orthonormal ℝ f) :
    fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a) ≤
      ∏ i : Fin m, (1 - @inner ℝ HalfLineL2 _ (f i) (hankelSqOp a ha_cont ha_dec s (f i))) := by
  classical
  let Ks := hankelSqOp a ha_cont ha_dec s; let As := hankelOp a ha_cont ha_dec s
  obtain ⟨S, b, ν, G, heig, _, _, hzero, hdiag, hoff, hG⟩ :=
    exists_spectral_exhaustion a ha_cont ha_dec s
  let J := {i : S // ν i ≠ 0}
  have hinner_hasSum : ∀ v : HalfLineL2, HasSum (fun j : J ↦ ν j.1 ^ 2 * ⟪b j.1, v⟫_ℝ ^ 2)
      ⟪v, Ks v⟫_ℝ := fun v ↦ by
    have hA := ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_hankelOp a ha_cont ha_dec s)
    change HasSum _ ⟪v, hankelSqOp a ha_cont ha_dec s v⟫_ℝ
    rw [hankelSqOp_def, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      hA, real_inner_self_eq_norm_sq]
    have hcongr : HasSum (fun i : S ↦ ν i ^ 2 * ⟪b i, v⟫_ℝ ^ 2) (‖As v‖ ^ 2) :=
      (b.hasSum_norm_sq_inner (As v)).congr_fun fun i ↦ by
        rw [← ContinuousLinearMap.adjoint_inner_left, hA, heig i, inner_smul_left, conj_trivial,
          Real.norm_eq_abs, sq_abs, mul_pow]
    exact (hasSum_subtype_iff_of_support_subset (s := {i : S | ν i ≠ 0})
      (fun i hi h0 ↦ hi (by simp [h0]))).mpr hcongr
  refine le_of_tendsto_of_tendsto
    (tendsto_spectral_fredholm_and_bordered a ha_cont ha_dec s b ν hzero hdiag hoff hG).1
    (tendsto_finsetProd _ fun i _ ↦ tendsto_const_nhds.sub ((hinner_hasSum (f i)).comp hG))
    (Eventually.of_forall fun k ↦ ?_)
  let F : Finset J := G k
  let K_F : HalfLineL2 →ₗ[ℝ] HalfLineL2 :=
    ∑ j ∈ F, (ν j.1 ^ 2) • LinearMap.smulRight (innerₛₗ ℝ (b j.1)) (b j.1)
  let T_F : HalfLineL2 →ₗ[ℝ] HalfLineL2 := LinearMap.id - K_F
  have hKF_apply : ∀ v : HalfLineL2, K_F v = ∑ j ∈ F, (ν j.1 ^ 2 * ⟪b j.1, v⟫_ℝ) • b j.1 :=
    fun v ↦ by simp only [K_F, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      innerₛₗ_apply_apply, smul_smul]
  have hKF_inner : ∀ u v : HalfLineL2, ⟪u, K_F v⟫_ℝ =
      ∑ j ∈ F, ν j.1 ^ 2 * ⟪b j.1, u⟫_ℝ * ⟪b j.1, v⟫_ℝ := fun u v ↦ by
    rw [hKF_apply, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, real_inner_comm u (b j.1)]; ring
  let W : Submodule ℝ HalfLineL2 :=
    Submodule.span ℝ (Set.range f ∪ Set.range (fun j : F ↦ b j.1.1))
  have _ : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hTF_maps : ∀ v ∈ W, T_F v ∈ W := fun v hv ↦ W.sub_mem hv <| by
    rw [hKF_apply]; exact W.sum_mem fun j hj ↦
      W.smul_mem _ (Submodule.subset_span (Or.inr ⟨⟨j, hj⟩, rfl⟩))
  let T_W : W →ₗ[ℝ] W := T_F.restrict hTF_maps
  have hTW_inner : ∀ u v : W, ⟪u, T_W v⟫_ℝ = ⟪u.1, v.1⟫_ℝ - ⟪u.1, K_F v.1⟫_ℝ :=
    fun u v ↦ inner_sub_right u.1 v.1 (K_F v.1)
  have hTW_pos : T_W.IsPositive := ⟨fun u v ↦ by
    rw [real_inner_comm v (T_W u), hTW_inner, hTW_inner, real_inner_comm u.1 v.1, hKF_inner]
    rw [hKF_inner]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring, fun w ↦ by
    have hdw : ∑ j ∈ F, ν j.1 ^ 2 * ⟪b j.1, w.1⟫_ℝ * ⟪b j.1, w.1⟫_ℝ =
        ∑ j ∈ F, ν j.1 ^ 2 * ⟪b j.1, w.1⟫_ℝ ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [RCLike.re_to_real, real_inner_comm w (T_W w), hTW_inner, real_inner_self_eq_norm_sq,
      hKF_inner, hdw]
    have hle := (hinner_hasSum w.1).summable.sum_le_tsum F
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [(hinner_hasSum w.1).tsum_eq] at hle
    have hle2 : ⟪w.1, Ks w.1⟫_ℝ ≤ ‖Ks‖ * ‖w.1‖ ^ 2 := (real_inner_le_norm _ _).trans <| by
      nlinarith [Ks.le_opNorm w.1, norm_nonneg w.1]
    nlinarith [sq_nonneg ‖w.1‖]⟩
  have h_ext : ∀ {ι : Type} [Fintype ι] (v : ι → W), Orthonormal ℝ v →
      ∃ (u : Finset W) (c : OrthonormalBasis u ℝ W),
        Finset.univ.image v ⊆ u ∧ ∀ w : u, (c w : W) = w.1 := fun v hv ↦ by
    obtain ⟨u, c, hu, hc⟩ := ((orthonormal_subtype_range hv.linearIndependent.injective).mpr hv :
      Orthonormal ℝ ((↑) : Set.range v → W)).exists_orthonormalBasis_extension
    exact ⟨u, c, fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hu ⟨i, rfl⟩,
      fun w ↦ by rw [hc]⟩
  let vF : F → W := fun j ↦ ⟨b j.1.1, Submodule.subset_span (Or.inr ⟨j, rfl⟩)⟩
  have hvF_orth : Orthonormal ℝ vF :=
    b.orthonormal.comp (fun j : F ↦ j.1.1) fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  obtain ⟨u₁, c₁, hsub_u₁, hc₁⟩ := h_ext vF hvF_orth
  have hdet_eq : LinearMap.det T_W = ∏ j ∈ F, (1 - ν j.1 ^ 2) := by
    rw [← LinearMap.det_toMatrix c₁.toBasis]
    let d : u₁ → ℝ := fun w ↦ if h : ∃ j : F, vF j = w.1 then 1 - ν h.choose.1.1 ^ 2 else 1
    have hdiag_mat : LinearMap.toMatrix c₁.toBasis c₁.toBasis T_W = Matrix.diagonal d := by
      ext w₁ w₂
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, c₁.repr_apply_apply, Matrix.diagonal_apply]
      have hTw2 : T_W (c₁ w₂) = d w₂ • c₁ w₂ := by
        apply Subtype.ext; rw [hc₁ w₂]; change w₂.1.1 - K_F w₂.1.1 = d w₂ • w₂.1.1
        dsimp only [d]; split_ifs with hex
        · let j₀ : F := hex.choose
          rw [congrArg Subtype.val hex.choose_spec.symm, hKF_apply, Finset.sum_eq_single j₀.1]
          · rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, mul_one, sub_smul, one_smul]
          · intro j _ hne
            rw [b.orthonormal.inner_eq_zero (fun h ↦ hne (Subtype.ext h)), mul_zero, zero_smul]
          · intro hnot; exact (hnot j₀.2).elim
        · have hKF0 : K_F w₂.1.1 = 0 := by
            rw [hKF_apply]; refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hmem : vF ⟨j, hj⟩ ∈ u₁ := hsub_u₁ (Finset.mem_image_of_mem vF (Finset.mem_univ _))
            have hne : (⟨vF ⟨j, hj⟩, hmem⟩ : u₁) ≠ w₂ := fun heq ↦
              hex ⟨⟨j, hj⟩, congrArg Subtype.val heq⟩
            rw [show ⟪b j.1, w₂.1.1⟫_ℝ = 0 by
              simpa [hc₁, vF] using c₁.orthonormal.inner_eq_zero hne, mul_zero, zero_smul]
          rw [hKF0, sub_zero, one_smul]
      rw [hTw2, show ⟪c₁ w₁, d w₂ • c₁ w₂⟫_ℝ = d w₂ * ⟪c₁ w₁, c₁ w₂⟫_ℝ from
          inner_smul_right (c₁ w₁).1 (c₁ w₂).1 (d w₂), orthonormal_iff_ite.mp c₁.orthonormal w₁ w₂]
      split_ifs with h12 <;> [subst h12; skip] <;> simp
    rw [hdiag_mat, Matrix.det_diagonal]; dsimp only [d]
    rw [Finset.prod_coe_sort u₁
        (fun w ↦ if h : ∃ j : F, vF j = w then 1 - ν h.choose.1.1 ^ 2 else 1),
      (Finset.prod_subset hsub_u₁ fun _ _ hnot ↦ dite_eq_right fun ⟨j, hj⟩ ↦
        hnot (hj ▸ Finset.mem_image_of_mem vF (Finset.mem_univ j))).symm,
      Finset.prod_image fun _ _ _ _ h ↦ hvF_orth.linearIndependent.injective h,
      ← Finset.prod_coe_sort F (fun j ↦ 1 - ν j.1 ^ 2)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hex : ∃ j' : F, vF j' = vF j := ⟨j, rfl⟩
    rw [dite_eq_left hex, hvF_orth.linearIndependent.injective hex.choose_spec]
  let vf : Fin m → W := fun i ↦ ⟨f i, Submodule.subset_span (Or.inl ⟨i, rfl⟩)⟩
  obtain ⟨u₂, c₂, hsub_u₂, hc₂⟩ := h_ext vf horth
  let M : Matrix u₂ u₂ ℝ := LinearMap.toMatrix c₂.toBasis c₂.toBasis T_W
  let g_diag : W → ℝ := fun w ↦ 1 - ∑ j ∈ F, ν j.1 ^ 2 * ⟪b j.1, w.1⟫_ℝ ^ 2
  have hM_diag : ∀ w : u₂, M w w = g_diag w.1 := fun w ↦ by
    dsimp only [M, g_diag]; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, c₂.repr_apply_apply, hTW_inner, hKF_inner]
    have hnorm1 : ‖w.1.1‖ = 1 := by simpa [hc₂ w] using c₂.orthonormal.1 w
    rw [hc₂ w, real_inner_self_eq_norm_sq, hnorm1, one_pow]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hM_bounds : ∀ w : u₂, 0 ≤ g_diag w.1 ∧ g_diag w.1 ≤ 1 := fun w ↦
    ⟨by have h := hTW_pos.2 (c₂ w); rw [RCLike.re_to_real, real_inner_comm] at h
        rw [← hM_diag w]; simpa [M, LinearMap.toMatrix_apply, c₂.repr_apply_apply] using h,
      by dsimp only [g_diag]; linarith [Finset.sum_nonneg (s := F) fun j _ ↦
        mul_nonneg (sq_nonneg (ν j.1)) (sq_nonneg ⟪b j.1, w.1.1⟫_ℝ)]⟩
  calc ∏ j ∈ F, (1 - ν j.1 ^ 2) = M.det := by rw [LinearMap.det_toMatrix, hdet_eq]
    _ ≤ ∏ w : u₂, M w w :=
        posSemidef_det_le_prod_diag ((LinearMap.posSemidef_toMatrix_iff c₂).2 hTW_pos)
    _ = ∏ w ∈ u₂, g_diag w := by simp_rw [hM_diag]; exact Finset.prod_coe_sort u₂ g_diag
    _ = (∏ w ∈ u₂ \ Finset.univ.image vf, g_diag w) * (∏ w ∈ Finset.univ.image vf, g_diag w) :=
        (Finset.prod_sdiff hsub_u₂).symm
    _ ≤ 1 * (∏ w ∈ Finset.univ.image vf, g_diag w) := mul_le_mul_of_nonneg_right
        (Finset.prod_le_one₀ (fun w hw ↦ (hM_bounds ⟨w, (Finset.mem_sdiff.mp hw).1⟩).1)
          (fun w hw ↦ (hM_bounds ⟨w, (Finset.mem_sdiff.mp hw).1⟩).2))
        (Finset.prod_nonneg fun w hw ↦ (hM_bounds ⟨w, hsub_u₂ hw⟩).1)
    _ = ∏ i : Fin m, (1 - ∑ j ∈ F, ν j.1 ^ 2 * ⟪b j.1, f i⟫_ℝ ^ 2) := by
        rw [one_mul, Finset.prod_image fun _ _ _ _ h ↦
          horth.linearIndependent.injective (congrArg Subtype.val h)]
/-- Upper bound $\det(I - K)_{L^2(s, \infty)} \le 1$ whenever $\|K_s\| < 1$. -/
theorem fredholmDet_hankelSqKernel_le_one (s : ℝ) (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a) ≤ 1 := by
  simpa using fredholmDet_hankelSqKernel_le_prod_one_sub_inner a ha_cont ha_dec s hnorm
    (m := 0) Fin.elim0 ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
end FixedSpec
end SpectralAndHadamard

section Differentiation
private abbrev insertR {m : ℕ} (k : Fin (m + 1)) (y : ℝ) (z : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  k.insertNth y z
private lemma fin_sum_sub {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (f k.succ - f k.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i ↦ f i.castSucc); simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h
    rw [Fin.sum_univ_castSucc, h, Fin.succ_last]; ring
private lemma det_hankelSqKernel_insertNth (a : ℝ → ℝ) {m : ℕ} (k : Fin (m + 1)) (y : ℝ)
    (z : Fin m → ℝ) :
    kDet (hankelSqKernel a) (insertR k y z) = kDet (hankelSqKernel a) (consR y z) := by
  have hbij : Function.Bijective (Fin.cases k k.succAbove : Fin (m + 1) → Fin (m + 1)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun p q h ↦ Fin.cases (fun hq ↦ Fin.cases (fun _ ↦ rfl)
        (fun r hr ↦ (k.succAbove_ne r hr.symm).elim) q hq)
      (fun r₁ hr₁ ↦ Fin.cases (fun h0 ↦ (k.succAbove_ne r₁ h0).elim)
        (fun r₂ hr₂ ↦ congrArg Fin.succ (k.succAbove_right_injective hr₂)) q hr₁) p h, rfl⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective _ hbij
  have hcons : ∀ p : Fin (m + 1), insertR k y z (σ p) = consR y z p := fun p ↦
    Fin.cases (by simp [σ, insertR, consR]) (fun r ↦ by simp [σ, insertR, consR]) p
  have hsub : (Matrix.of fun p q : Fin (m + 1) ↦ hankelSqKernel a (consR y z p) (consR y z q)) =
      (Matrix.of fun p q : Fin (m + 1) ↦
        hankelSqKernel a (insertR k y z p) (insertR k y z q)).submatrix σ σ := by
    ext p q; simp [hcons]
  rw [kDet, kDet, hsub, Matrix.det_submatrix_equiv_self]
section FixedDiff
variable (a : ℝ → ℝ) (ha_cont : Continuous a) (ha_dec : HasExpDecayOnIci a)
include ha_cont ha_dec
private lemma exists_bound_hankelSqKernel_diag (t : ℝ) :
    ∃ M : ℝ, ∀ y ∈ Icc (t - 1) (t + 1), hankelSqKernel a y y ≤ M := by
  have hc : Continuous fun x : ℝ ↦ hankelSqKernel a x x :=
    (continuous_hankelSqKernel a ha_cont ha_dec).comp (continuous_id.prodMk continuous_id)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (t - 1) (t + 1)))
  exact ⟨M, fun y hy ↦ by
    have h := hM y hy; rwa [Real.norm_of_nonneg (hankelSqKernel_self_nonneg a y)] at h⟩
private lemma integrable_det_consR_prod {m : ℕ} (b : ℝ) (w : Fin m → ℝ) :
    Integrable (fun p : ℝ × (Fin m → ℝ) ↦ kDet (hankelSqKernel a) (consR p.1 p.2))
      ((μI b).prod (Measure.pi fun r : Fin m ↦ μI (w r))) := by
  refine ((integrableOn_hankelSqKernel_diag a ha_cont ha_dec b).mul_prod
    (Integrable.fintype_prod fun r ↦ integrableOn_hankelSqKernel_diag a ha_cont ha_dec (w r))).mono'
    ((continuous_det_hankelSqKernel a ha_cont ha_dec (m + 1)).comp
      (continuous_consR_pair m)).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (det_hankelSqKernel_nonneg a ha_cont ha_dec (consR p.1 p.2))]
  simpa only [Fin.prod_univ_succ, consR_zero, consR_succ] using
    det_hankelSqKernel_le_prod a ha_cont ha_dec (consR p.1 p.2)
private lemma hasDerivAt_fredholmTerm_succ (m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fredholmTerm (μI s) (hankelSqKernel a) (m + 1))
      (-((m + 1 : ℝ) * ∫ z : Fin m → ℝ, kDet (hankelSqKernel a) (consR t z) ∂piM m (μI t))) t := by
  let K := hankelSqKernel a; let D : (Fin (m + 1) → ℝ) → ℝ := kDet K
  let hI := integrableOn_hankelSqKernel_diag a ha_cont ha_dec
  let hKnn := hankelSqKernel_self_nonneg a
  let hC := continuous_det_hankelSqKernel a ha_cont ha_dec (m + 1)
  let Φ : (Fin (m + 1) → ℝ) → ℝ := fun u ↦ ∫ x, D x ∂Measure.pi fun i ↦ μI (u i)
  let gW : (Fin m → ℝ) → ℝ → ℝ := fun w y ↦ ∫ z, D (consR y z) ∂Measure.pi fun r ↦ μI (w r)
  let g : ℝ → ℝ := gW (fun _ ↦ t)
  obtain ⟨M, hK_le_M⟩ := exists_bound_hankelSqKernel_diag a ha_cont ha_dec t
  have hD_cons : ∀ (y : ℝ) (z : Fin m → ℝ),
      0 ≤ D (consR y z) ∧ D (consR y z) ≤ K y y * ∏ r : Fin m, K (z r) (z r) := fun y z ↦
    ⟨det_hankelSqKernel_nonneg a ha_cont ha_dec _, by
      simpa only [Fin.prod_univ_succ, consR_zero, consR_succ] using
        det_hankelSqKernel_le_prod a ha_cont ha_dec (consR y z)⟩
  have hIcc_nhds : Icc (t - 1) (t + 1) ∈ 𝓝 t :=
    Icc_mem_nhds (show t - 1 < t by linarith) (show t < t + 1 by linarith)
  have hg_cont : ContinuousAt g t := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun z : Fin m → ℝ ↦ M * ∏ r : Fin m, K (z r) (z r))
      (Eventually.of_forall fun y ↦ (hC.comp (continuous_consR m y)).aestronglyMeasurable) ?_
      ((Integrable.fintype_prod fun _ ↦ hI t).const_mul M)
      (Eventually.of_forall fun z ↦ ((hC.comp ((continuous_consR_pair m).comp
        (continuous_id.prodMk continuous_const))).continuousAt).tendsto)
    filter_upwards [hIcc_nhds] with y hy
    exact Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (hD_cons y z).1]
      exact (hD_cons y z).2.trans (mul_le_mul_of_nonneg_right (hK_le_M y hy)
        (Finset.prod_nonneg fun r _ ↦ hKnn (z r)))
  have hL_cont : ContinuousAt (fun c : ℝ ↦ ∫ x in Ioi c, K x x) t := by
    have h0 : Tendsto (fun c : ℝ ↦ (∫ x in Ioi c, K x x) - (∫ x in Ioi t, K x x)) (𝓝 t) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        simpa using ((continuous_id.sub (continuous_const (y := t))).norm.const_mul M).tendsto t)
      filter_upwards [hIcc_nhds] with c hc
      rw [intervalIntegral.integral_Ioi_sub_Ioi' (hI c) (hI t),
        intervalIntegral.integral_symm, norm_neg]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (hKnn x)]
      exact hK_le_M x (by rcases Set.mem_uIoc.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    rw [ContinuousAt]; simpa using h0.add_const (∫ x in Ioi t, K x x)
  have hfub : ∀ (k : Fin (m + 1)) (w : Fin m → ℝ) (b : ℝ),
      Φ (insertR k b w) = ∫ y in Ioi b, gW w y ∧ IntegrableOn (gW w) (Ioi b) := fun k w b ↦ by
    let μ : Fin (m + 1) → Measure ℝ := fun i ↦ μI (insertR k b w i)
    have hint := integrable_det_consR_prod a ha_cont ha_dec b w
    have hphi : Φ (insertR k b w) = ∫ p : ℝ × (Fin m → ℝ), D (consR p.1 p.2)
        ∂((μI b).prod (Measure.pi fun r : Fin m ↦ μI (w r))) := by
      change ∫ x, D x ∂Measure.pi μ = _
      rw [← (measurePreserving_piFinSuccAbove μ k).symm.integral_comp',
        show μ k = μI b by simp [μ, insertR],
        show (fun r : Fin m ↦ μ (k.succAbove r)) = fun r ↦ μI (w r) by ext r; simp [μ, insertR]]
      exact integral_congr_ae
        (Eventually.of_forall fun p ↦ det_hankelSqKernel_insertNth a k p.1 p.2)
    rw [hphi, integral_prod _ hint]; exact ⟨rfl, hint.integral_prod_left⟩
  have hgw_bound : ∀ (s : ℝ) (w : Fin m → ℝ) (y : ℝ), y ∈ Icc (t - 1) (t + 1) →
      (∀ r, min s t ≤ w r ∧ w r ≤ max s t) →
      |gW w y - g y| ≤ M * ((∫ x in Ioi (min s t), K x x) ^ m -
        (∫ x in Ioi (max s t), K x x) ^ m) := fun s w y hy hw ↦ by
    let lo := min s t; let hi := max s t; let μV : Measure (Fin m → ℝ) := piM m volume
    let box : (Fin m → ℝ) → Set (Fin m → ℝ) := fun u ↦ Set.univ.pi fun r ↦ Ioi (u r)
    have hpi : ∀ u : Fin m → ℝ, Measure.pi (fun r ↦ μI (u r)) = μV.restrict (box u) :=
      fun _ ↦ (Measure.restrict_pi_pi (μ := fun _ : Fin m ↦ (volume : Measure ℝ)) _).symm
    have hbm : ∀ u : Fin m → ℝ, MeasurableSet (box u) :=
      fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
    have hsub_hl : box (fun _ ↦ hi) ⊆ box (fun _ ↦ lo) :=
      fun z hz r _ ↦ lt_of_le_of_lt min_le_max (hz r trivial)
    have hint_lo : IntegrableOn (fun z : Fin m → ℝ ↦ D (consR y z)) (box (fun _ ↦ lo)) μV := by
      rw [IntegrableOn, ← hpi]
      exact (integral_det_bound_pow (μ := μI lo) (d := fun u ↦ K u u) (f := fun z ↦ D (consR y z))
        (c := K y y) (hC.comp (continuous_consR m y)) (fun z ↦ (hD_cons y z).1)
        (fun z ↦ (hD_cons y z).2) (hI lo)).1
    have hint_dom : IntegrableOn (fun z : Fin m → ℝ ↦ K y y * ∏ r : Fin m, K (z r) (z r))
        (box (fun _ ↦ lo)) μV := by
      rw [IntegrableOn, ← hpi]; exact (Integrable.fintype_prod fun _ ↦ hI lo).const_mul _
    have hsand : ∀ u : Fin m → ℝ, (∀ r, lo ≤ u r ∧ u r ≤ hi) →
        (∫ z in box (fun _ ↦ hi), D (consR y z) ∂μV) ≤ gW u y ∧
        gW u y ≤ (∫ z in box (fun _ ↦ lo), D (consR y z) ∂μV) := fun u hu ↦ by
      dsimp only [gW]; rw [hpi]
      have h1 : box (fun _ ↦ hi) ⊆ box u := fun z hz r _ ↦ lt_of_le_of_lt (hu r).2 (hz r trivial)
      have h2 : box u ⊆ box (fun _ ↦ lo) := fun z hz r _ ↦ lt_of_le_of_lt (hu r).1 (hz r trivial)
      exact ⟨setIntegral_mono_set (hint_lo.mono_set h2)
          (Eventually.of_forall fun z ↦ (hD_cons y z).1) (Eventually.of_forall h1),
        setIntegral_mono_set hint_lo (Eventually.of_forall fun z ↦ (hD_cons y z).1)
          (Eventually.of_forall h2)⟩
    have hsw := hsand w hw
    have hst := hsand (fun _ ↦ t) (fun _ ↦ ⟨min_le_right _ _, le_max_right _ _⟩)
    have hdiff_eq : ∀ {f : (Fin m → ℝ) → ℝ}, IntegrableOn f (box (fun _ ↦ lo)) μV →
        (∫ z in box (fun _ ↦ lo), f z ∂μV) - (∫ z in box (fun _ ↦ hi), f z ∂μV) =
        ∫ z in box (fun _ ↦ lo) \ box (fun _ ↦ hi), f z ∂μV := fun hf ↦ by
      have hun := setIntegral_union disjoint_sdiff_self_left (hbm _)
        (hf.mono_set Set.sdiff_subset) (hf.mono_set hsub_hl)
      rw [Set.sdiff_union_of_subset hsub_hl] at hun; linarith
    have hdom_eval : ∀ c : ℝ, ∫ z in box (fun _ ↦ c), K y y * ∏ r : Fin m, K (z r) (z r) ∂μV =
        K y y * (∫ x in Ioi c, K x x) ^ m := fun c ↦ by
      rw [← hpi, integral_const_mul]; congr 1
      simpa using integral_fintype_prod_eq_pow (ι := Fin m) (μ := μI c) (fun x ↦ K x x)
    calc |gW w y - g y|
        ≤ (∫ z in box (fun _ ↦ lo), D (consR y z) ∂μV) -
            (∫ z in box (fun _ ↦ hi), D (consR y z) ∂μV) :=
          abs_sub_le_iff.mpr ⟨by linarith [hsw.2, hst.1], by linarith [hsw.1, hst.2]⟩
      _ = ∫ z in box (fun _ ↦ lo) \ box (fun _ ↦ hi), D (consR y z) ∂μV := hdiff_eq hint_lo
      _ ≤ ∫ z in box (fun _ ↦ lo) \ box (fun _ ↦ hi), K y y * ∏ r : Fin m, K (z r) (z r) ∂μV :=
          setIntegral_mono_on (hint_lo.mono_set Set.sdiff_subset)
            (hint_dom.mono_set Set.sdiff_subset) ((hbm _).diff (hbm _)) fun z _ ↦ (hD_cons y z).2
      _ = K y y * ((∫ x in Ioi lo, K x x) ^ m - (∫ x in Ioi hi, K x x) ^ m) := by
          rw [← hdiff_eq hint_dom, hdom_eval lo, hdom_eval hi]; ring
      _ ≤ M * ((∫ x in Ioi lo, K x x) ^ m - (∫ x in Ioi hi, K x x) ^ m) :=
          mul_le_mul_of_nonneg_right (hK_le_M y hy) <| sub_nonneg.mpr <|
            pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hKnn x)
              (setIntegral_mono_set (hI lo) (Eventually.of_forall hKnn)
                (Eventually.of_forall fun x (hx : hi < x) ↦ show lo < x from
                  lt_of_le_of_lt min_le_max hx)) m
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let η : ℝ := ε / (3 * (m + 1 : ℝ)); have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hg_cont η hη
  have hpow_lim : Tendsto (fun s : ℝ ↦
      M * ((∫ x in Ioi (min s t), K x x) ^ m - (∫ x in Ioi (max s t), K x x) ^ m))
      (𝓝 t) (𝓝 0) := by
    have h1 := (hL_cont.tendsto.comp
      (by simpa using (continuous_id.min (continuous_const (y := t))).tendsto t)).pow m
    have h2 := (hL_cont.tendsto.comp
      (by simpa using (continuous_id.max (continuous_const (y := t))).tendsto t)).pow m
    simpa using (h1.sub h2).const_mul M
  obtain ⟨δ₂, hδ₂, hball₂⟩ :=
    Metric.eventually_nhds_iff.mp (hpow_lim.eventually (Metric.ball_mem_nhds 0 hη))
  refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) one_pos, fun s hs_ne hdist ↦ ?_⟩
  have hst_lt1 : |s - t| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
  let u_step : Fin (m + 2) → Fin (m + 1) → ℝ := fun j i ↦ if i.1 < j.1 then s else t
  have htele : fredholmTerm (μI s) K (m + 1) - fredholmTerm (μI t) K (m + 1) =
      ∑ k : Fin (m + 1), (Φ (u_step k.succ) - Φ (u_step k.castSucc)) := by
    have hsum := fin_sum_sub (fun j : Fin (m + 2) ↦ Φ (u_step j))
    have hlast : Φ (u_step (Fin.last (m + 1))) = fredholmTerm (μI s) K (m + 1) := by
      rw [fredholmTerm_def]; congr 1; funext i; simp [u_step, i.isLt]
    have hzero : Φ (u_step 0) = fredholmTerm (μI t) K (m + 1) := by rw [fredholmTerm_def]; congr 1
    linarith
  have hterm_err : ∀ k : Fin (m + 1),
      ‖(Φ (u_step k.succ) - Φ (u_step k.castSucc)) - (s - t) * (-g t)‖ ≤ (2 * η) * |s - t| := by
    intro k; let w_k : Fin m → ℝ := fun r ↦ if (k.succAbove r).1 < k.1 then s else t
    have hu_succ : u_step k.succ = insertR k s w_k := by
      ext i; by_cases hi : i = k
      · subst hi; simp [u_step, insertR]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
        have hne : (k.succAbove r).1 ≠ k.1 := fun h ↦ hi (Fin.ext h)
        have hiff : (k.succAbove r).1 < k.1 + 1 ↔ (k.succAbove r).1 < k.1 := by omega
        simp [insertR, w_k, u_step, hiff]
    have hu_cast : u_step k.castSucc = insertR k t w_k := by
      ext i; by_cases hi : i = k
      · subst hi; simp [u_step, insertR]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi; simp [w_k, u_step, insertR]
    rw [hu_succ, hu_cast, (hfub k w_k s).1, (hfub k w_k t).1,
      intervalIntegral.integral_Ioi_sub_Ioi' (hfub k w_k s).2 (hfub k w_k t).2,
      intervalIntegral.integral_symm, show (s - t) * (-g t) = - ∫ _y in t..s, g t by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring,
      neg_sub_neg, norm_sub_rev, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
      have hy_dist : |y - t| ≤ |s - t| := by
        rcases Set.mem_uIoc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]; linarith
      have hy_Icc : y ∈ Icc (t - 1) (t + 1) := by
        have := abs_le.mp (hy_dist.trans hst_lt1.le); exact ⟨by linarith, by linarith⟩
      have hst1 : |s - t| < δ₁ := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      have h1 : |g y - g t| < η := by
        have hy1 : dist y t < δ₁ := by rw [Real.dist_eq]; exact lt_of_le_of_lt hy_dist hst1
        simpa [Real.dist_eq] using hball₁ hy1
      have h2 : M * ((∫ x in Ioi (min s t), K x x) ^ m -
          (∫ x in Ioi (max s t), K x x) ^ m) < η := by
        have hb := hball₂ (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
        rw [Real.dist_eq, sub_zero] at hb; exact (le_abs_self _).trans_lt hb
      have h3 := hgw_bound s w_k y hy_Icc fun r ↦ by
        dsimp only [w_k]; split_ifs
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · exact ⟨min_le_right _ _, le_max_right _ _⟩
      rw [Real.norm_eq_abs]
      calc |gW w_k y - g t| ≤ |gW w_k y - g y| + |g y - g t| := abs_sub_le _ _ _
        _ ≤ η + η := add_le_add (h3.trans h2.le) h1.le
        _ = 2 * η := by ring
    · have hint_w : IntegrableOn (gW w_k) (Ioi (t - 1)) :=
        (integrable_det_consR_prod a ha_cont ha_dec (t - 1) w_k).integral_prod_left
      exact (hint_w.mono_set fun x hx ↦ by
        rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact show t - 1 < x by linarith
        · rw [abs_lt] at hst_lt1; exact show t - 1 < x by linarith).intervalIntegrable
    · exact intervalIntegrable_const
  have htot : ‖(fredholmTerm (μI s) K (m + 1) - fredholmTerm (μI t) K (m + 1)) -
      (s - t) * (-((m + 1 : ℝ) * g t))‖ ≤ ((m + 1 : ℝ) * (2 * η)) * |s - t| := by
    have hc : (s - t) * (-((m + 1 : ℝ) * g t)) = ∑ _k : Fin (m + 1), (s - t) * (-g t) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    rw [htele, hc, ← Finset.sum_sub_distrib]
    calc ‖∑ k : Fin (m + 1), ((Φ (u_step k.succ) - Φ (u_step k.castSucc)) - (s - t) * (-g t))‖
        ≤ ∑ k : Fin (m + 1),
            ‖(Φ (u_step k.succ) - Φ (u_step k.castSucc)) - (s - t) * (-g t)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (m + 1), (2 * η) * |s - t| := Finset.sum_le_sum fun k _ ↦ hterm_err k
      _ = ((m + 1 : ℝ) * (2 * η)) * |s - t| := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne; have habs_pos : 0 < |s - t| := abs_pos.mpr hne
  rw [show dist (slope (fun r ↦ fredholmTerm (μI r) K (m + 1)) t s) (-((m + 1 : ℝ) * g t)) =
      ‖(fredholmTerm (μI s) K (m + 1) - fredholmTerm (μI t) K (m + 1)) -
        (s - t) * (-((m + 1 : ℝ) * g t))‖ / |s - t| by
      rw [slope_def_field, dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_div]
      congr 1; field_simp [hne]]
  calc _ ≤ ((m + 1 : ℝ) * (2 * η)) * |s - t| / |s - t| :=
        div_le_div_of_nonneg_right htot habs_pos.le
    _ = (m + 1 : ℝ) * (2 * η) := mul_div_cancel_right₀ _ habs_pos.ne'
    _ = 2 / 3 * ε := by dsimp only [η]; field_simp [show (m + 1 : ℝ) ≠ 0 by positivity]
    _ < ε := by linarith
/-- Exact differentiation formula for the Fredholm determinant of a Hankel-squared operator:
for $\|K_s\| < 1$, $\frac{d}{dt}\big|_{t=s} \det(I - K)_{L^2(t, \infty)}
  = \det(I - K)_{L^2(s, \infty)} \cdot \langle a_s, (I - K_s)^{-1} a_s \rangle_{L^2(0, \infty)}$. -/
theorem hasDerivAt_fredholmDet_hankelSqKernel (s : ℝ)
    (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ fredholmDet (volume.restrict (Set.Ioi t)) (hankelSqKernel a))
      (fredholmDet (volume.restrict (Set.Ioi s)) (hankelSqKernel a) *
        @inner ℝ HalfLineL2 _ (shiftVec a ha_cont ha_dec s)
          (hankelSqResolvent a ha_cont ha_dec s hnorm (shiftVec a ha_cont ha_dec s))) s := by
  let K := hankelSqKernel a; let hI := integrableOn_hankelSqKernel_diag a ha_cont ha_dec
  let f : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ n / (n.factorial : ℝ) * fredholmTerm (μI t) K n
  let B : ℕ → ℝ → ℝ := fun m t ↦ ∫ z : Fin m → ℝ, kDet K (consR t z) ∂piM m (μI t)
  let f' (n : ℕ) (t : ℝ) : ℝ := match n with | 0 => 0 | m + 1 => (-1 : ℝ) ^ m / m.factorial * B m t
  obtain ⟨M, hM⟩ := exists_bound_hankelSqKernel_diag a ha_cont ha_dec s
  have hK_le_M : ∀ t ∈ Ioo (s - 1) (s + 1), K t t ≤ M := fun t ht ↦ hM t ⟨ht.1.le, ht.2.le⟩
  let L₀ : ℝ := ∫ x in Ioi (s - 1), K x x
  let u (n : ℕ) : ℝ := match n with | 0 => 0 | m + 1 => M * (L₀ ^ m / (m.factorial : ℝ))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]; exact (Real.summable_pow_div_factorial L₀).mul_left M
  have hf_deriv : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (s - 1) (s + 1) → HasDerivAt (f n) (f' n t) t := by
    intro n t _; cases n with
    | zero =>
      have h0 : f 0 = fun _ ↦ (1 : ℝ) := by ext; simp [f, fredholmTerm_zero]
      rw [h0]; exact hasDerivAt_const t 1
    | succ m =>
      have hd := (hasDerivAt_fredholmTerm_succ a ha_cont ha_dec m t).const_mul
        ((-1 : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ))
      convert hd using 1; dsimp only [f', B]; rw [Nat.factorial_succ, pow_succ]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      push_cast; field_simp [hm1, hfac]; ring
  have hf'_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Ioo (s - 1) (s + 1) → ‖f' n t‖ ≤ u n := by
    intro n t ht; cases n with
    | zero => simp [f', u]
    | succ m =>
      dsimp only [f', u]; rw [← mul_div_assoc]
      refine norm_neg_one_pow_div_fac_mul_le
        (integral_nonneg fun z ↦ det_hankelSqKernel_nonneg a ha_cont ha_dec (consR t z)) ?_
      have hB1 := (integral_det_bound_pow (μ := μI t) (d := fun x ↦ K x x)
        (f := fun z : Fin m → ℝ ↦ kDet K (consR t z)) (c := K t t)
        ((continuous_det_hankelSqKernel a ha_cont ha_dec (m + 1)).comp (continuous_consR m t))
        (fun z ↦ det_hankelSqKernel_nonneg a ha_cont ha_dec (consR t z))
        (fun z ↦ by simpa only [Fin.prod_univ_succ, consR_zero, consR_succ] using
          det_hankelSqKernel_le_prod a ha_cont ha_dec (consR t z)) (hI t)).2
      have hL_le : ∫ x in Ioi t, K x x ≤ L₀ := setIntegral_mono_set (hI (s - 1))
        (Eventually.of_forall (hankelSqKernel_self_nonneg a))
        (Eventually.of_forall fun x (hx : t < x) ↦ show s - 1 < x from lt_trans ht.1 hx)
      have hL_nn : 0 ≤ ∫ x in Ioi t, K x x :=
        setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hankelSqKernel_self_nonneg a x
      exact hB1.trans (mul_le_mul (hK_le_M t ht) (pow_le_pow_left₀ hL_nn hL_le m)
        (pow_nonneg hL_nn m) ((hankelSqKernel_self_nonneg a t).trans (hK_le_M t ht)))
  have hs_mem : s ∈ Ioo (s - 1) (s + 1) := ⟨by linarith, by linarith⟩
  have hderiv_tsum : HasDerivAt (fun t : ℝ ↦ fredholmDet (μI t) K) (∑' n : ℕ, f' n s) s :=
    (hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo (convex_Ioo _ _).isPreconnected
      hf_deriv hf'_bound hs_mem (summable_fredholmDet_hankelSqKernel a ha_cont ha_dec s)
      hs_mem).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (fredholmDet_def _ _).symm)
  have hshift_B : ∀ m : ℕ, B m s = ∫ x : Fin m → ℝ,
      kDet (fun u v ↦ K (s + u) (s + v)) (consR 0 x) ∂piM m halfLineMeasure := fun m ↦ by
    let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
      MeasurableEquiv.piCongrRight fun _ : Fin m ↦ MeasurableEquiv.addLeft s
    have hmp : MeasurePreserving e (piM m halfLineMeasure) (piM m (μI s)) :=
      measurePreserving_pi _ _ fun _ ↦ measurePreserving_add_left_Ioi s
    refine (hmp.integral_comp' (g := fun z : Fin m → ℝ ↦ kDet K (consR s z))).symm.trans
      (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    have hcons : ∀ r : Fin (m + 1), consR s (e x) r = s + consR 0 x r :=
      fun r ↦ Fin.cases (by simp [consR]) (fun _ ↦ rfl) r
    exact congrArg Matrix.det (Matrix.ext fun p q ↦ by simp [hcons p, hcons q])
  have htsum_eq : ∑' n : ℕ, f' n s = fredholmDet (μI s) K * ⟪shiftVec a ha_cont ha_dec s,
      hankelSqResolvent a ha_cont ha_dec s hnorm (shiftVec a ha_cont ha_dec s)⟫_ℝ := by
    classical
    rw [(Summable.of_norm_bounded hu_sum fun n ↦ hf'_bound n s hs_mem).tsum_eq_zero_add]
    simp only [f', zero_add]; simp_rw [hshift_B]
    obtain ⟨S, b, ν, G, _, heig2, _, hzero, hdiag, hoff, hG⟩ :=
      exists_spectral_exhaustion a ha_cont ha_dec s
    have ⟨hlim_det, hlim_bord⟩ :=
      tendsto_spectral_fredholm_and_bordered a ha_cont ha_dec s b ν hzero hdiag hoff hG
    let a_s := shiftVec a ha_cont ha_dec s; let R := hankelSqResolvent a ha_cont ha_dec s hnorm
    let Ks := hankelSqOp a ha_cont ha_dec s
    have hν_lt1 : ∀ i : S, 1 - ν i ^ 2 ≠ 0 :=
      fun i ↦ by linarith [eig_sq_le_opNorm_hankelSqOp a ha_cont ha_dec s b heig2 i]
    have hR_coord : ∀ i : S, ⟪b i, R a_s⟫_ℝ = ⟪b i, a_s⟫_ℝ / (1 - ν i ^ 2) := fun i ↦ by
      have hK_symm :=
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_hankelSqOp a ha_cont ha_dec s)
      have h1 : (1 - ν i ^ 2) * ⟪b i, R a_s⟫_ℝ = ⟪b i, a_s⟫_ℝ := by
        calc (1 - ν i ^ 2) * ⟪b i, R a_s⟫_ℝ = ⟪(1 - ν i ^ 2) • b i, R a_s⟫_ℝ := by
              rw [inner_smul_left, conj_trivial]
          _ = ⟪b i - Ks (b i), R a_s⟫_ℝ := by rw [sub_smul, one_smul, heig2 i]
          _ = ⟪b i, R a_s - Ks (R a_s)⟫_ℝ := by
              rw [inner_sub_left, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_right,
                hK_symm]
          _ = ⟪b i, a_s⟫_ℝ := by rw [hankelSqResolvent_apply_sub]
      exact eq_div_of_mul_eq (hν_lt1 i) (by linarith)
    have hsum_res : HasSum (fun j : {i : S // ν i ≠ 0} ↦ ⟪a_s, b j.1⟫_ℝ ^ 2 / (1 - ν j.1 ^ 2))
        ⟪a_s, R a_s⟫_ℝ := by
      have hp : HasSum (fun i : S ↦ ⟪a_s, b i⟫_ℝ ^ 2 / (1 - ν i ^ 2)) ⟪a_s, R a_s⟫_ℝ :=
        (b.hasSum_inner_mul_inner a_s (R a_s)).congr_fun fun i ↦ by
          rw [hR_coord i, real_inner_comm a_s (b i), ← mul_div_assoc, ← sq]
      exact (hasSum_subtype_iff_of_support_subset (s := {i : S | ν i ≠ 0}) fun i hi h0 ↦
        hi (by simp [show ⟪a_s, b i⟫_ℝ = 0 by simpa [a_s] using hzero i h0 0 le_rfl])).mpr hp
    refine tendsto_nhds_unique hlim_bord ((hlim_det.mul (hsum_res.comp hG)).congr fun k ↦ ?_)
    dsimp only [Function.comp_apply, a_s]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.mul_prod_erase (G k) (fun i ↦ 1 - ν i.1 ^ 2) hj]; field_simp [hν_lt1 j.1]
  rwa [htsum_eq] at hderiv_tsum
/-- Logarithmic derivative of the scalar Fredholm determinant: when $\|K_s\| < 1$,
$\frac{d}{dt}\big|_{t=s} \log \det(I - K)_{L^2(t, \infty)}
  = \langle a_s, (I - K_s)^{-1} a_s \rangle_{L^2(0, \infty)}$. -/
theorem hasDerivAt_log_fredholmDet_hankelSqKernel (s : ℝ)
    (hnorm : ‖hankelSqOp a ha_cont ha_dec s‖ < 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (fredholmDet (volume.restrict (Set.Ioi t)) (hankelSqKernel a)))
      (@inner ℝ HalfLineL2 _ (shiftVec a ha_cont ha_dec s)
        (hankelSqResolvent a ha_cont ha_dec s hnorm (shiftVec a ha_cont ha_dec s))) s := by
  have hpos := fredholmDet_hankelSqKernel_pos a ha_cont ha_dec s hnorm
  have hlog := (hasDerivAt_fredholmDet_hankelSqKernel a ha_cont ha_dec s hnorm).log hpos.ne'
  rwa [mul_div_cancel_left₀ _ hpos.ne'] at hlog
end FixedDiff
end Differentiation
end ProbabilityTheory

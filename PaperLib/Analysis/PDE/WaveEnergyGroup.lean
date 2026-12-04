module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Free and Convected Wave Energy Groups and Unitary Duhamel Scattering

Constructs the pointwise Fourier-energy propagator and strongly continuous one-parameter unitary
dynamical groups $W_v(t)$ and $W_0(t)$ on $L^2(E; H) \oplus_2 L^2(E; H)$ for the convected wave
system $\dot{A} = v \cdot \nabla A + \Pi$, $\dot{\Pi} = \Delta A + v \cdot \nabla \Pi$, proves
invariance of divergence-free and Hermitian-symmetric subspaces on $\mathbb{R}^d$, and establishes
the abstract unitary-group Duhamel scattering theorem with tail-decay bounds on any Banach space.
All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace HyperbolicWave

open Filter MeasureTheory Set Topology

/-! ### Pointwise unitary Fourier-energy propagator -/

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise unitary $2 \times 2$ Fourier-energy propagator at frequency $k \in E$,
convection velocity $v \in E$, and time $t \in \mathbb{R}$, acting on $H \oplus_2 H$. -/
def convectedWaveMatrixMul (v : E) (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    WithLp 2 (H × H) :=
  WithLp.toLp 2
    (Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
      ((Real.cos (‖k‖ * t) : ℂ) • u.fst + (Real.sin (‖k‖ * t) : ℂ) • u.snd),
     Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
      ((-(Real.sin (‖k‖ * t) : ℂ)) • u.fst + (Real.cos (‖k‖ * t) : ℂ) • u.snd))

/-- Unfolding formula for `convectedWaveMatrixMul`. -/
theorem convectedWaveMatrixMul_def (v : E) (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    convectedWaveMatrixMul v t k u =
      WithLp.toLp 2
        (Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
          ((Real.cos (‖k‖ * t) : ℂ) • u.fst + (Real.sin (‖k‖ * t) : ℂ) • u.snd),
         Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
          ((-(Real.sin (‖k‖ * t) : ℂ)) • u.fst + (Real.cos (‖k‖ * t) : ℂ) • u.snd)) := by rfl

/-- First component of `convectedWaveMatrixMul`. -/
@[simp]
theorem convectedWaveMatrixMul_fst (v : E) (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    (convectedWaveMatrixMul v t k u).fst =
      Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
        ((Real.cos (‖k‖ * t) : ℂ) • u.fst + (Real.sin (‖k‖ * t) : ℂ) • u.snd) := by rfl

/-- Second component of `convectedWaveMatrixMul`. -/
@[simp]
theorem convectedWaveMatrixMul_snd (v : E) (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    (convectedWaveMatrixMul v t k u).snd =
      Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t)) •
        ((-(Real.sin (‖k‖ * t) : ℂ)) • u.fst + (Real.cos (‖k‖ * t) : ℂ) • u.snd) := by rfl

/-- Pointwise unitary Fourier-energy propagator for the free wave equation ($v = 0$). -/
def freeWaveMatrixMul (t : ℝ) (k : E) (u : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  convectedWaveMatrixMul 0 t k u

/-- Unfolding formula for `freeWaveMatrixMul`. -/
theorem freeWaveMatrixMul_def (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    freeWaveMatrixMul t k u = convectedWaveMatrixMul 0 t k u := by rfl

/-- First component of `freeWaveMatrixMul`. -/
@[simp]
theorem freeWaveMatrixMul_fst (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    (freeWaveMatrixMul t k u).fst =
      (Real.cos (‖k‖ * t) : ℂ) • u.fst + (Real.sin (‖k‖ * t) : ℂ) • u.snd := by
  simp [freeWaveMatrixMul]

/-- Second component of `freeWaveMatrixMul`. -/
@[simp]
theorem freeWaveMatrixMul_snd (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    (freeWaveMatrixMul t k u).snd =
      (-(Real.sin (‖k‖ * t) : ℂ)) • u.fst + (Real.cos (‖k‖ * t) : ℂ) • u.snd := by
  simp [freeWaveMatrixMul]

private theorem withLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- At time $t = 0$, the pointwise propagator is the identity. -/
@[simp]
theorem convectedWaveMatrixMul_zero_time (v : E) (k : E) (u : WithLp 2 (H × H)) :
    convectedWaveMatrixMul v 0 k u = u := by
  apply withLp_prod_ext <;> simp

/-- One-parameter group law for the pointwise Fourier-energy propagator. -/
theorem convectedWaveMatrixMul_add_time (v : E) (s t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    convectedWaveMatrixMul v (s + t) k u =
      convectedWaveMatrixMul v s k (convectedWaveMatrixMul v t k u) := by
  have hexp : Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * ↑(s + t))) =
      Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * ↑s)) *
        Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * ↑t)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcos : (Real.cos (‖k‖ * (s + t)) : ℂ) =
      (Real.cos (‖k‖ * s) : ℂ) * (Real.cos (‖k‖ * t) : ℂ) -
        (Real.sin (‖k‖ * s) : ℂ) * (Real.sin (‖k‖ * t) : ℂ) := by
    rw [mul_add, Real.cos_add]; push_cast; ring
  have hsin : (Real.sin (‖k‖ * (s + t)) : ℂ) =
      (Real.sin (‖k‖ * s) : ℂ) * (Real.cos (‖k‖ * t) : ℂ) +
        (Real.cos (‖k‖ * s) : ℂ) * (Real.sin (‖k‖ * t) : ℂ) := by
    rw [mul_add, Real.sin_add]; push_cast; ring
  apply withLp_prod_ext <;>
    simp only [convectedWaveMatrixMul_fst, convectedWaveMatrixMul_snd, hexp, hcos, hsin] <;> module

/-- Additivity of `convectedWaveMatrixMul` in the state argument. -/
theorem convectedWaveMatrixMul_add (v : E) (t : ℝ) (k : E) (u w : WithLp 2 (H × H)) :
    convectedWaveMatrixMul v t k (u + w) =
      convectedWaveMatrixMul v t k u + convectedWaveMatrixMul v t k w := by
  apply withLp_prod_ext
  · simp only [convectedWaveMatrixMul_fst, WithLp.add_fst, WithLp.add_snd]; module
  · simp only [convectedWaveMatrixMul_snd, WithLp.add_fst, WithLp.add_snd]; module

/-- Complex homogeneity of `convectedWaveMatrixMul` in the state argument. -/
theorem convectedWaveMatrixMul_smul (v : E) (t : ℝ) (k : E) (c : ℂ) (u : WithLp 2 (H × H)) :
    convectedWaveMatrixMul v t k (c • u) = c • convectedWaveMatrixMul v t k u := by
  apply withLp_prod_ext
  · simp only [convectedWaveMatrixMul_fst, WithLp.smul_fst, WithLp.smul_snd]; module
  · simp only [convectedWaveMatrixMul_snd, WithLp.smul_fst, WithLp.smul_snd]; module

private theorem norm_exp_phase (v : E) (t : ℝ) (k : E) :
    ‖Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t))‖ = 1 := by
  have h : -(Complex.I * (inner ℝ v k : ℂ) * t) =
      (((-(inner ℝ v k * t) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The pointwise Fourier-energy propagator is an isometry on $H \oplus_2 H$. -/
@[simp]
theorem norm_convectedWaveMatrixMul (v : E) (t : ℝ) (k : E) (u : WithLp 2 (H × H)) :
    ‖convectedWaveMatrixMul v t k u‖ = ‖u‖ := by
  have hsq : ‖convectedWaveMatrixMul v t k u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [convectedWaveMatrixMul_fst, convectedWaveMatrixMul_snd, norm_smul,
      norm_exp_phase, one_mul]
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ)]
    simp only [norm_smul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal]
    have hc : |Real.cos (‖k‖ * t)| ^ 2 = Real.cos (‖k‖ * t) ^ 2 := sq_abs _
    have hs : |Real.sin (‖k‖ * t)| ^ 2 = Real.sin (‖k‖ * t) ^ 2 := sq_abs _
    have hre1 : RCLike.re ((Real.sin (‖k‖ * t) : ℂ) *
        ((Real.cos (‖k‖ * t) : ℂ) * inner ℂ u.fst u.snd)) =
        Real.sin (‖k‖ * t) * Real.cos (‖k‖ * t) * (inner ℂ u.fst u.snd).re := by
      rw [← mul_assoc, ← Complex.ofReal_mul]; exact Complex.re_ofReal_mul _ _
    have hre2 : RCLike.re ((Real.cos (‖k‖ * t) : ℂ) *
        ((-(Real.sin (‖k‖ * t) : ℂ)) * inner ℂ u.fst u.snd)) =
        -(Real.sin (‖k‖ * t) * Real.cos (‖k‖ * t) * (inner ℂ u.fst u.snd).re) := by
      rw [← mul_assoc, mul_neg, ← Complex.ofReal_mul, neg_mul, map_neg]
      change -(Complex.re ((Real.cos (‖k‖ * t) * Real.sin (‖k‖ * t) : ℝ) *
        inner ℂ u.fst u.snd)) = _
      rw [Complex.re_ofReal_mul, mul_comm (Real.cos _) (Real.sin _)]
    nlinarith [hc, hs, hre1, hre2, Real.cos_sq_add_sin_sq (‖k‖ * t)]
  nlinarith [norm_nonneg (convectedWaveMatrixMul v t k u), norm_nonneg u]

/-- Joint continuity of `convectedWaveMatrixMul` in time, frequency, and state. -/
theorem continuous_convectedWaveMatrixMul (v : E) :
    Continuous (fun p : ℝ × E × WithLp 2 (H × H) ↦
      convectedWaveMatrixMul v p.1 p.2.1 p.2.2) := by
  have hphase : Continuous (fun p : ℝ × E × WithLp 2 (H × H) ↦
      Complex.exp (-(Complex.I * (inner ℝ v p.2.1 : ℂ) * p.1))) :=
    Complex.continuous_exp.comp (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_fst.comp continuous_snd)))).mul
      (Complex.continuous_ofReal.comp continuous_fst)).neg)
  have hcos : Continuous (fun p : ℝ × E × WithLp 2 (H × H) ↦ (Real.cos (‖p.2.1‖ * p.1) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_cos.comp
      ((continuous_norm.comp (continuous_fst.comp continuous_snd)).mul continuous_fst))
  have hsin : Continuous (fun p : ℝ × E × WithLp 2 (H × H) ↦ (Real.sin (‖p.2.1‖ * p.1) : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sin.comp
      ((continuous_norm.comp (continuous_fst.comp continuous_snd)).mul continuous_fst))
  have hof : Continuous (fun p : ℝ × E × WithLp 2 (H × H) ↦ WithLp.ofLp p.2.2) :=
    (WithLp.prod_continuous_ofLp 2 H H).comp (continuous_snd.comp continuous_snd)
  refine (WithLp.prod_continuous_toLp 2 H H).comp (Continuous.prodMk ?_ ?_)
  · exact hphase.smul ((hcos.smul (continuous_fst.comp hof)).add
      (hsin.smul (continuous_snd.comp hof)))
  · exact hphase.smul (((hsin.neg).smul (continuous_fst.comp hof)).add
      (hcos.smul (continuous_snd.comp hof)))

end Pointwise

/-! ### Energy space and unitary dynamical groups -/

/-- The Fourier-energy space $L^2(E; H) \oplus_2 L^2(E; H)$ for the first-order wave system. -/
abbrev FreeWaveEnergySpace (E H : Type*) [MeasureSpace E] [NormedAddCommGroup H] :=
  WithLp 2 (Lp H 2 (volume : Measure E) × Lp H 2 (volume : Measure E))

section EnergyGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E] [BorelSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [InnerProductSpace ℝ E] in
private theorem memLp_smul_bound {c : E → ℂ} (hc : Continuous c) (hcb : ∀ k, ‖c k‖ ≤ 1)
    (f : Lp H 2 (volume : Measure E)) :
    MemLp (fun k ↦ c k • (f : E → H) k) 2 volume := by
  refine (Lp.memLp f).norm.mono'
    (hc.stronglyMeasurable.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with k
  rw [norm_smul]
  calc ‖c k‖ * ‖(f : E → H) k‖ ≤ 1 * ‖(f : E → H) k‖ :=
        mul_le_mul_of_nonneg_right (hcb k) (norm_nonneg _)
    _ = ‖(f : E → H) k‖ := one_mul _

private theorem memLp_convectedWave_pair (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    MemLp (fun k ↦ (convectedWaveMatrixMul v t k
        (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).fst) 2 volume ∧
      MemLp (fun k ↦ (convectedWaveMatrixMul v t k
        (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).snd) 2 volume := by
  let p : E → ℂ := fun k ↦ Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t))
  let c : E → ℂ := fun k ↦ p k * (Real.cos (‖k‖ * t) : ℂ)
  let s : E → ℂ := fun k ↦ p k * (Real.sin (‖k‖ * t) : ℂ)
  have hp : Continuous p := Complex.continuous_exp.comp
    (((continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner continuous_id))).mul continuous_const).neg)
  have hc : Continuous c := hp.mul (Complex.continuous_ofReal.comp
    (Real.continuous_cos.comp (continuous_norm.mul continuous_const)))
  have hs : Continuous s := hp.mul (Complex.continuous_ofReal.comp
    (Real.continuous_sin.comp (continuous_norm.mul continuous_const)))
  have hcb : ∀ k, ‖c k‖ ≤ 1 := fun k ↦ by
    simp only [c, p, norm_mul, norm_exp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsb : ∀ k, ‖s k‖ ≤ 1 := fun k ↦ by
    simp only [s, p, norm_mul, norm_exp_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  constructor
  · convert (memLp_smul_bound hc hcb Ψ.fst).add (memLp_smul_bound hs hsb Ψ.snd) using 1
    ext k
    simp only [convectedWaveMatrixMul_fst, WithLp.toLp_fst, WithLp.toLp_snd, Pi.add_apply,
      c, s, p, smul_add, mul_smul]
  · convert (memLp_smul_bound hs.neg (fun k ↦ by simp only [Pi.neg_apply, norm_neg]; exact hsb k)
        Ψ.fst).add (memLp_smul_bound hc hcb Ψ.snd) using 1
    ext k
    simp only [convectedWaveMatrixMul_snd, WithLp.toLp_fst, WithLp.toLp_snd, Pi.add_apply,
      Pi.neg_apply, c, s, p, smul_add, mul_smul, neg_smul, smul_neg]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] in
private theorem l2_norm_sq_eq_integral (f : Lp H 2 (volume : Measure E)) :
    ‖f‖ ^ 2 = ∫ k : E, ‖(f : E → H) k‖ ^ 2 := by
  have hre : ‖f‖ ^ 2 = (inner ℂ f f).re := by
    rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
  rw [hre, L2.inner_def]
  have hint : Integrable (fun k : E ↦ inner ℂ ((f : E → H) k) ((f : E → H) k)) volume :=
    (Complex.ofRealCLM.integrable_comp (Lp.memLp f).norm.integrable_sq).congr
      (Eventually.of_forall fun k ↦ by simp [inner_self_eq_norm_sq_to_K])
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
  dsimp only; rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

private def convectedWaveEnergyFun (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    FreeWaveEnergySpace E H :=
  WithLp.toLp 2
    ((memLp_convectedWave_pair v t Ψ).1.toLp _, (memLp_convectedWave_pair v t Ψ).2.toLp _)

private theorem convectedWaveEnergyFun_ae (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ∀ᵐ k ∂(volume : Measure E),
      ((convectedWaveEnergyFun v t Ψ).fst : E → H) k =
        (convectedWaveMatrixMul v t k
          (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).fst ∧
      ((convectedWaveEnergyFun v t Ψ).snd : E → H) k =
        (convectedWaveMatrixMul v t k
          (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).snd :=
  (MemLp.coeFn_toLp (memLp_convectedWave_pair v t Ψ).1).and
    (MemLp.coeFn_toLp (memLp_convectedWave_pair v t Ψ).2)

private theorem convectedWaveEnergyFun_add (v : E) (t : ℝ) (Ψ Φ : FreeWaveEnergySpace E H) :
    convectedWaveEnergyFun v t (Ψ + Φ) =
      convectedWaveEnergyFun v t Ψ + convectedWaveEnergyFun v t Φ := by
  have hae : ∀ᵐ k ∂(volume : Measure E),
      ((convectedWaveEnergyFun v t (Ψ + Φ)).fst : E → H) k =
        ((convectedWaveEnergyFun v t Ψ + convectedWaveEnergyFun v t Φ).fst : E → H) k ∧
      ((convectedWaveEnergyFun v t (Ψ + Φ)).snd : E → H) k =
        ((convectedWaveEnergyFun v t Ψ + convectedWaveEnergyFun v t Φ).snd : E → H) k := by
    filter_upwards [convectedWaveEnergyFun_ae v t (Ψ + Φ), convectedWaveEnergyFun_ae v t Ψ,
      convectedWaveEnergyFun_ae v t Φ,
      Lp.coeFn_add (convectedWaveEnergyFun v t Ψ).fst (convectedWaveEnergyFun v t Φ).fst,
      Lp.coeFn_add (convectedWaveEnergyFun v t Ψ).snd (convectedWaveEnergyFun v t Φ).snd,
      Lp.coeFn_add Ψ.fst Φ.fst, Lp.coeFn_add Ψ.snd Φ.snd]
      with k ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ ⟨h3a, h3b⟩ h4a h4b h5 h6
    have hu : WithLp.toLp 2 (((Ψ + Φ).fst : E → H) k, ((Ψ + Φ).snd : E → H) k) =
        WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k) +
          WithLp.toLp 2 ((Φ.fst : E → H) k, (Φ.snd : E → H) k) :=
      withLp_prod_ext (by simpa only [WithLp.toLp_fst, WithLp.add_fst, Pi.add_apply] using h5)
        (by simpa only [WithLp.toLp_snd, WithLp.add_snd, Pi.add_apply] using h6)
    exact ⟨by rw [WithLp.add_fst, h4a, Pi.add_apply, h1a, h2a, h3a, hu,
        convectedWaveMatrixMul_add, WithLp.add_fst],
      by rw [WithLp.add_snd, h4b, Pi.add_apply, h1b, h2b, h3b, hu,
        convectedWaveMatrixMul_add, WithLp.add_snd]⟩
  exact withLp_prod_ext (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.1))
    (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.2))

private theorem convectedWaveEnergyFun_smul (v : E) (t : ℝ) (c : ℂ)
    (Ψ : FreeWaveEnergySpace E H) :
    convectedWaveEnergyFun v t (c • Ψ) = c • convectedWaveEnergyFun v t Ψ := by
  have hae : ∀ᵐ k ∂(volume : Measure E),
      ((convectedWaveEnergyFun v t (c • Ψ)).fst : E → H) k =
        ((c • convectedWaveEnergyFun v t Ψ).fst : E → H) k ∧
      ((convectedWaveEnergyFun v t (c • Ψ)).snd : E → H) k =
        ((c • convectedWaveEnergyFun v t Ψ).snd : E → H) k := by
    filter_upwards [convectedWaveEnergyFun_ae v t (c • Ψ), convectedWaveEnergyFun_ae v t Ψ,
      Lp.coeFn_smul c (convectedWaveEnergyFun v t Ψ).fst,
      Lp.coeFn_smul c (convectedWaveEnergyFun v t Ψ).snd,
      Lp.coeFn_smul c Ψ.fst, Lp.coeFn_smul c Ψ.snd]
      with k ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ h3a h3b h4 h5
    have hu : WithLp.toLp 2 (((c • Ψ).fst : E → H) k, ((c • Ψ).snd : E → H) k) =
        c • WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k) :=
      withLp_prod_ext (by simpa only [WithLp.toLp_fst, WithLp.smul_fst, Pi.smul_apply] using h4)
        (by simpa only [WithLp.toLp_snd, WithLp.smul_snd, Pi.smul_apply] using h5)
    exact ⟨by rw [WithLp.smul_fst, h3a, Pi.smul_apply, h1a, h2a, hu,
        convectedWaveMatrixMul_smul, WithLp.smul_fst],
      by rw [WithLp.smul_snd, h3b, Pi.smul_apply, h1b, h2b, hu,
        convectedWaveMatrixMul_smul, WithLp.smul_snd]⟩
  exact withLp_prod_ext (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.1))
    (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.2))

private theorem norm_convectedWaveEnergyFun (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ‖convectedWaveEnergyFun v t Ψ‖ = ‖Ψ‖ := by
  have hsq : ‖convectedWaveEnergyFun v t Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
      l2_norm_sq_eq_integral, l2_norm_sq_eq_integral,
      l2_norm_sq_eq_integral, l2_norm_sq_eq_integral,
      ← integral_add ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq),
      ← integral_add ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq)]
    refine integral_congr_ae ?_
    filter_upwards [convectedWaveEnergyFun_ae v t Ψ] with k ⟨h1, h2⟩
    rw [h1, h2]
    let u : WithLp 2 (H × H) := WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k)
    have hnorm := congrArg (· ^ 2) (norm_convectedWaveMatrixMul v t k u)
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at hnorm
    simpa only [u, WithLp.toLp_fst, WithLp.toLp_snd] using hnorm
  nlinarith [norm_nonneg (convectedWaveEnergyFun v t Ψ), norm_nonneg Ψ]

private theorem convectedWaveEnergyFun_zero (v : E) (Ψ : FreeWaveEnergySpace E H) :
    convectedWaveEnergyFun v 0 Ψ = Ψ :=
  withLp_prod_ext
    (Lp.ext_iff.mpr ((convectedWaveEnergyFun_ae v 0 Ψ).mono fun k h ↦ by
      rw [h.1, convectedWaveMatrixMul_zero_time, WithLp.toLp_fst]))
    (Lp.ext_iff.mpr ((convectedWaveEnergyFun_ae v 0 Ψ).mono fun k h ↦ by
      rw [h.2, convectedWaveMatrixMul_zero_time, WithLp.toLp_snd]))

private theorem convectedWaveEnergyFun_add_time (v : E) (s t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    convectedWaveEnergyFun v (s + t) Ψ =
      convectedWaveEnergyFun v s (convectedWaveEnergyFun v t Ψ) := by
  have hae : ∀ᵐ k ∂(volume : Measure E),
      ((convectedWaveEnergyFun v (s + t) Ψ).fst : E → H) k =
        ((convectedWaveEnergyFun v s (convectedWaveEnergyFun v t Ψ)).fst : E → H) k ∧
      ((convectedWaveEnergyFun v (s + t) Ψ).snd : E → H) k =
        ((convectedWaveEnergyFun v s (convectedWaveEnergyFun v t Ψ)).snd : E → H) k := by
    filter_upwards [convectedWaveEnergyFun_ae v (s + t) Ψ,
      convectedWaveEnergyFun_ae v s (convectedWaveEnergyFun v t Ψ),
      convectedWaveEnergyFun_ae v t Ψ] with k ⟨hst1, hst2⟩ ⟨hs1, hs2⟩ ⟨h1, h2⟩
    have heq : convectedWaveMatrixMul v t k
        (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k)) =
        WithLp.toLp 2 (((convectedWaveEnergyFun v t Ψ).fst : E → H) k,
          ((convectedWaveEnergyFun v t Ψ).snd : E → H) k) :=
      withLp_prod_ext (by simp [h1]) (by simp [h2])
    exact ⟨by rw [hst1, hs1, convectedWaveMatrixMul_add_time, heq],
      by rw [hst2, hs2, convectedWaveMatrixMul_add_time, heq]⟩
  exact withLp_prod_ext (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.1))
    (Lp.ext_iff.mpr (hae.mono fun _ h ↦ h.2))

/-- The unitary dynamical group $W_v(t)$ of the convected wave equation on
`FreeWaveEnergySpace E H`. -/
def convectedWaveEnergyGroup (v : E) (t : ℝ) :
    FreeWaveEnergySpace E H ≃ₗᵢ[ℂ] FreeWaveEnergySpace E H where
  toFun := convectedWaveEnergyFun v t
  map_add' := convectedWaveEnergyFun_add v t
  map_smul' := convectedWaveEnergyFun_smul v t
  invFun := convectedWaveEnergyFun v (-t)
  left_inv Ψ := by
    rw [← convectedWaveEnergyFun_add_time, neg_add_cancel, convectedWaveEnergyFun_zero]
  right_inv Ψ := by
    rw [← convectedWaveEnergyFun_add_time, add_neg_cancel, convectedWaveEnergyFun_zero]
  norm_map' := norm_convectedWaveEnergyFun v t

/-- Almost-everywhere formula for the first component of `convectedWaveEnergyGroup v t Ψ`. -/
theorem convectedWaveEnergyGroup_fst_ae (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ∀ᵐ k ∂(volume : Measure E), ((convectedWaveEnergyGroup v t Ψ).fst : E → H) k =
      (convectedWaveMatrixMul v t k
        (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).fst :=
  (convectedWaveEnergyFun_ae v t Ψ).mono fun _ h ↦ h.1

/-- Almost-everywhere formula for the second component of `convectedWaveEnergyGroup v t Ψ`. -/
theorem convectedWaveEnergyGroup_snd_ae (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ∀ᵐ k ∂(volume : Measure E), ((convectedWaveEnergyGroup v t Ψ).snd : E → H) k =
      (convectedWaveMatrixMul v t k
        (WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k))).snd :=
  (convectedWaveEnergyFun_ae v t Ψ).mono fun _ h ↦ h.2

/-- At time $t = 0$, `convectedWaveEnergyGroup v 0` is the identity isometry. -/
@[simp]
theorem convectedWaveEnergyGroup_zero (v : E) :
    convectedWaveEnergyGroup (E := E) (H := H) v 0 = LinearIsometryEquiv.refl ℂ _ := by
  ext Ψ; exact convectedWaveEnergyFun_zero v Ψ

/-- One-parameter group law for `convectedWaveEnergyGroup`. -/
theorem convectedWaveEnergyGroup_add (v : E) (s t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    convectedWaveEnergyGroup v (s + t) Ψ =
      convectedWaveEnergyGroup v s (convectedWaveEnergyGroup v t Ψ) :=
  convectedWaveEnergyFun_add_time v s t Ψ

/-- The inverse of `convectedWaveEnergyGroup v t` is `convectedWaveEnergyGroup v (-t)`. -/
@[simp]
theorem convectedWaveEnergyGroup_symm (v : E) (t : ℝ) :
    (convectedWaveEnergyGroup (E := E) (H := H) v t).symm = convectedWaveEnergyGroup v (-t) := by
  ext Ψ; rfl

/-- `convectedWaveEnergyGroup v t` preserves the Fourier-energy norm. -/
theorem norm_convectedWaveEnergyGroup (v : E) (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ‖convectedWaveEnergyGroup v t Ψ‖ = ‖Ψ‖ :=
  (convectedWaveEnergyGroup v t).norm_map Ψ

/-- Strong continuity of `t ↦ convectedWaveEnergyGroup v t Ψ`, proved via dominated
convergence in $L^2(E; H) \oplus_2 L^2(E; H)$. -/
theorem continuous_convectedWaveEnergyGroup_apply (v : E) (Ψ : FreeWaveEnergySpace E H) :
    Continuous (fun t : ℝ ↦ convectedWaveEnergyGroup v t Ψ) := by
  let u : E → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 ((Ψ.fst : E → H) k, (Ψ.snd : E → H) k)
  let F : ℝ → E → ℝ := fun t k ↦ ‖convectedWaveMatrixMul v t k (u k) - u k‖ ^ 2
  have haeEq : ∀ t : ℝ,
      (fun k ↦ ‖((convectedWaveEnergyGroup v t Ψ - Ψ).fst : E → H) k‖ ^ 2 +
        ‖((convectedWaveEnergyGroup v t Ψ - Ψ).snd : E → H) k‖ ^ 2) =ᵐ[volume] F t := fun t ↦ by
    filter_upwards [convectedWaveEnergyGroup_fst_ae v t Ψ, convectedWaveEnergyGroup_snd_ae v t Ψ,
      Lp.coeFn_sub (convectedWaveEnergyGroup v t Ψ).fst Ψ.fst,
      Lp.coeFn_sub (convectedWaveEnergyGroup v t Ψ).snd Ψ.snd] with k h1 h2 h3 h4
    rw [WithLp.sub_fst, WithLp.sub_snd, h3, h4, Pi.sub_apply, Pi.sub_apply, h1, h2]
    simp only [F, u, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd]
  have hzero : Tendsto (fun t : ℝ ↦ ‖convectedWaveEnergyGroup v t Ψ - Ψ‖ ^ 2) (𝓝 0) (𝓝 0) := by
    have hEq : ∀ t : ℝ, ‖convectedWaveEnergyGroup v t Ψ - Ψ‖ ^ 2 = ∫ k : E, F t k := fun t ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2, l2_norm_sq_eq_integral, l2_norm_sq_eq_integral,
        ← integral_add ((Lp.memLp _).norm.integrable_sq) ((Lp.memLp _).norm.integrable_sq)]
      exact integral_congr_ae (haeEq t)
    simp_rw [hEq]
    have hInt0 : (0 : ℝ) = ∫ _k : E, (0 : ℝ) := (integral_zero E ℝ).symm
    conv_rhs => rw [hInt0]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun k : E ↦ 4 * (‖(Ψ.fst : E → H) k‖ ^ 2 + ‖(Ψ.snd : E → H) k‖ ^ 2)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t ↦
        ((((Lp.aestronglyMeasurable _).norm).pow 2).add
          (((Lp.aestronglyMeasurable _).norm).pow 2)).congr (haeEq t)
    · refine Eventually.of_forall fun t ↦ Eventually.of_forall fun k ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have htri : ‖convectedWaveMatrixMul v t k (u k) - u k‖ ≤ 2 * ‖u k‖ := by
        calc ‖convectedWaveMatrixMul v t k (u k) - u k‖
              ≤ ‖convectedWaveMatrixMul v t k (u k)‖ + ‖u k‖ := norm_sub_le _ _
          _ = 2 * ‖u k‖ := by rw [norm_convectedWaveMatrixMul]; ring
      have hu2 : ‖u k‖ ^ 2 = ‖(Ψ.fst : E → H) k‖ ^ 2 + ‖(Ψ.snd : E → H) k‖ ^ 2 := by
        simpa only [u, WithLp.toLp_fst, WithLp.toLp_snd] using WithLp.prod_norm_sq_eq_of_L2 (u k)
      nlinarith [norm_nonneg (convectedWaveMatrixMul v t k (u k) - u k), norm_nonneg (u k)]
    · exact (((Lp.memLp Ψ.fst).norm.integrable_sq).add
        ((Lp.memLp Ψ.snd).norm.integrable_sq)).const_mul 4
    · refine Eventually.of_forall fun k ↦ ?_
      have hcont : Continuous (fun t : ℝ ↦ F t k) :=
        ((((continuous_convectedWaveMatrixMul v).comp
          (continuous_id.prodMk (continuous_const.prodMk continuous_const))).sub
          continuous_const).norm).pow 2
      have hval : F 0 k = 0 := by simp [F]
      simpa only [hval] using hcont.tendsto 0
  have hzero_norm : Tendsto (fun t : ℝ ↦ ‖convectedWaveEnergyGroup v t Ψ - Ψ‖) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hzero
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift : ∀ t : ℝ, ‖convectedWaveEnergyGroup v t Ψ - convectedWaveEnergyGroup v t₀ Ψ‖ =
      ‖convectedWaveEnergyGroup v (t - t₀) Ψ - Ψ‖ := fun t ↦ by
    have heq : convectedWaveEnergyGroup v t Ψ - convectedWaveEnergyGroup v t₀ Ψ =
        convectedWaveEnergyGroup v t₀ (convectedWaveEnergyGroup v (t - t₀) Ψ - Ψ) := by
      rw [map_sub, ← convectedWaveEnergyGroup_add, add_sub_cancel]
    rw [heq, norm_convectedWaveEnergyGroup]
  simp_rw [hshift]
  have hsub : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝 t₀) (𝓝 0) := by
    simpa only [sub_self] using (continuous_sub_right t₀).tendsto t₀
  exact hzero_norm.comp hsub

/-- The unitary dynamical group $W_0(t)$ of the free wave equation ($v = 0$) on
`FreeWaveEnergySpace E H`. -/
def freeWaveEnergyGroup (t : ℝ) : FreeWaveEnergySpace E H ≃ₗᵢ[ℂ] FreeWaveEnergySpace E H :=
  convectedWaveEnergyGroup 0 t

/-- Unfolding formula for `freeWaveEnergyGroup`. -/
theorem freeWaveEnergyGroup_def (t : ℝ) :
    freeWaveEnergyGroup (E := E) (H := H) t = convectedWaveEnergyGroup 0 t := by rfl

/-- At time $t = 0$, `freeWaveEnergyGroup 0` is the identity isometry. -/
@[simp]
theorem freeWaveEnergyGroup_zero :
    freeWaveEnergyGroup (E := E) (H := H) 0 = LinearIsometryEquiv.refl ℂ _ :=
  convectedWaveEnergyGroup_zero 0

/-- One-parameter group law for `freeWaveEnergyGroup`. -/
theorem freeWaveEnergyGroup_add (s t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    freeWaveEnergyGroup (s + t) Ψ = freeWaveEnergyGroup s (freeWaveEnergyGroup t Ψ) :=
  convectedWaveEnergyGroup_add 0 s t Ψ

/-- The inverse of `freeWaveEnergyGroup t` is `freeWaveEnergyGroup (-t)`. -/
@[simp]
theorem freeWaveEnergyGroup_symm (t : ℝ) :
    (freeWaveEnergyGroup (E := E) (H := H) t).symm = freeWaveEnergyGroup (-t) :=
  convectedWaveEnergyGroup_symm 0 t

/-- `freeWaveEnergyGroup t` preserves the Fourier-energy norm. -/
theorem norm_freeWaveEnergyGroup (t : ℝ) (Ψ : FreeWaveEnergySpace E H) :
    ‖freeWaveEnergyGroup t Ψ‖ = ‖Ψ‖ :=
  norm_convectedWaveEnergyGroup 0 t Ψ

/-- Strong continuity of `t ↦ freeWaveEnergyGroup t Ψ`. -/
theorem continuous_freeWaveEnergyGroup_apply (Ψ : FreeWaveEnergySpace E H) :
    Continuous (fun t : ℝ ↦ freeWaveEnergyGroup t Ψ) :=
  continuous_convectedWaveEnergyGroup_apply 0 Ψ

end EnergyGroup

/-! ### Invariant subspaces on $\mathbb{R}^d$ -/

section InvariantSubspaces

/-- Predicate stating that a Fourier-energy state on $\mathbb{R}^d$ is almost-everywhere
divergence-free: $k \cdot \hat{u}_1(k) = 0$ and $k \cdot \hat{u}_2(k) = 0$ a.e. -/
def IsFourierDivFree {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
    (∑ j : Fin d, (k j : ℂ) *
      (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0 ∧
    (∑ j : Fin d, (k j : ℂ) *
      (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0

/-- Unfolding formula for `IsFourierDivFree`. -/
theorem isFourierDivFree_def {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) :
    IsFourierDivFree Ψ ↔
      ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∑ j : Fin d, (k j : ℂ) *
          (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0 ∧
        (∑ j : Fin d, (k j : ℂ) *
          (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0 := by rfl

/-- Characterization of `IsFourierDivFree`. -/
@[simp]
theorem isFourierDivFree_iff {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) :
    IsFourierDivFree Ψ ↔
      ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∑ j : Fin d, (k j : ℂ) *
          (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0 ∧
        (∑ j : Fin d, (k j : ℂ) *
          (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j) = 0 := by rfl

/-- The divergence-free subspace is preserved by the convected wave group $W_v(t)$. -/
theorem IsFourierDivFree.convectedWaveEnergyGroup {d : ℕ}
    {Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))}
    (hΨ : IsFourierDivFree Ψ) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsFourierDivFree (convectedWaveEnergyGroup v t Ψ) := by
  rw [isFourierDivFree_iff] at hΨ ⊢
  filter_upwards [hΨ, convectedWaveEnergyGroup_fst_ae v t Ψ,
    convectedWaveEnergyGroup_snd_ae v t Ψ] with k ⟨h1, h2⟩ hfst hsnd
  have hlin : ∀ (p a b : ℂ),
      (∑ j : Fin d, (k j : ℂ) * (p * (a * (Ψ.fst : _ → _) k j + b * (Ψ.snd : _ → _) k j))) = 0 :=
    fun p a b ↦ by
      have hsum :
          (∑ j : Fin d, (k j : ℂ) * (p * (a * (Ψ.fst : _ → _) k j + b * (Ψ.snd : _ → _) k j))) =
            p * a * (∑ j : Fin d, (k j : ℂ) * (Ψ.fst : _ → _) k j) +
              p * b * (∑ j : Fin d, (k j : ℂ) * (Ψ.snd : _ → _) k j) := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum, h1, h2]; ring
  constructor
  · rw [hfst, convectedWaveMatrixMul_fst]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact hlin _ _ _
  · rw [hsnd, convectedWaveMatrixMul_snd]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact hlin _ _ _

/-- The divergence-free subspace is preserved by the free wave group $W_0(t)$. -/
theorem IsFourierDivFree.freeWaveEnergyGroup {d : ℕ}
    {Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))}
    (hΨ : IsFourierDivFree Ψ) (t : ℝ) :
    IsFourierDivFree (freeWaveEnergyGroup t Ψ) :=
  hΨ.convectedWaveEnergyGroup 0 t

/-- Predicate stating that a Fourier-energy state on $\mathbb{R}^d$ satisfies Hermitian
reality symmetry: $\hat{u}_1(-k) = \overline{\hat{u}_1(k)}$ and
$\hat{u}_2(-k) = \overline{\hat{u}_2(k)}$ componentwise almost everywhere. -/
def IsHermitianSymmetric {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) : Prop :=
  ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
    (∀ j : Fin d, (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
      star ((Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j)) ∧
    (∀ j : Fin d, (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
      star ((Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j))

/-- Unfolding formula for `IsHermitianSymmetric`. -/
theorem isHermitianSymmetric_def {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) :
    IsHermitianSymmetric Ψ ↔
      ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ j : Fin d, (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
          star ((Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j)) ∧
        (∀ j : Fin d, (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
          star ((Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j)) := by rfl

/-- Characterization of `IsHermitianSymmetric`. -/
@[simp]
theorem isHermitianSymmetric_iff {d : ℕ}
    (Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))) :
    IsHermitianSymmetric Ψ ↔
      ∀ᵐ k ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        (∀ j : Fin d, (Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
          star ((Ψ.fst : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j)) ∧
        (∀ j : Fin d, (Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) (-k) j =
          star ((Ψ.snd : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin d)) k j)) := by rfl

/-- Hermitian symmetry is preserved by the convected wave group $W_v(t)$. -/
theorem IsHermitianSymmetric.convectedWaveEnergyGroup {d : ℕ}
    {Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))}
    (hΨ : IsHermitianSymmetric Ψ) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsHermitianSymmetric (convectedWaveEnergyGroup v t Ψ) := by
  rw [isHermitianSymmetric_iff] at hΨ ⊢
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      volume volume := Measure.measurePreserving_neg volume
  filter_upwards [hΨ, convectedWaveEnergyGroup_fst_ae v t Ψ,
    convectedWaveEnergyGroup_snd_ae v t Ψ,
    hmp.quasiMeasurePreserving.ae (convectedWaveEnergyGroup_fst_ae v t Ψ),
    hmp.quasiMeasurePreserving.ae (convectedWaveEnergyGroup_snd_ae v t Ψ)]
    with k ⟨h1, h2⟩ hf hs hfn hsn
  have hexp : Complex.exp (-(Complex.I * (inner ℝ v (-k) : ℂ) * t)) =
      star (Complex.exp (-(Complex.I * (inner ℝ v k : ℂ) * t))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [inner_neg_right]
  constructor
  · intro j
    rw [hfn, hf, convectedWaveMatrixMul_fst, convectedWaveMatrixMul_fst]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      norm_neg, h1 j, h2 j, hexp, star_mul', star_add, RCLike.star_def, Complex.conj_ofReal]
  · intro j
    rw [hsn, hs, convectedWaveMatrixMul_snd, convectedWaveMatrixMul_snd]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      norm_neg, h1 j, h2 j, hexp, star_mul', star_add, star_neg, RCLike.star_def,
      Complex.conj_ofReal]

/-- Hermitian symmetry is preserved by the free wave group $W_0(t)$. -/
theorem IsHermitianSymmetric.freeWaveEnergyGroup {d : ℕ}
    {Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℂ (Fin d))}
    (hΨ : IsHermitianSymmetric Ψ) (t : ℝ) :
    IsHermitianSymmetric (freeWaveEnergyGroup t Ψ) :=
  hΨ.convectedWaveEnergyGroup 0 t

end InvariantSubspaces

/-! ### Abstract unitary-group Duhamel scattering theorem -/

section DuhamelScattering

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]

/-- Forward-time asymptotic scattering state
$\Phi_+ = \mathcal{D}_0 - \int_0^\infty W(-s) R(s)\,ds$. -/
def duhamelScatteringState (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (D₀ : X) (R : ℝ → X) : X :=
  D₀ - ∫ s in Set.Ici (0 : ℝ), W (-s) (R s)

/-- Unfolding formula for `duhamelScatteringState`. -/
theorem duhamelScatteringState_def (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (D₀ : X) (R : ℝ → X) :
    duhamelScatteringState W D₀ R = D₀ - ∫ s in Set.Ici (0 : ℝ), W (-s) (R s) := by rfl

/-- Forward-time scattering remainder $r_+(t) = \int_t^\infty W(t - s) R(s)\,ds$. -/
def duhamelScatteringRemainder (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) : X :=
  ∫ s in Set.Ici t, W (t - s) (R s)

/-- Unfolding formula for `duhamelScatteringRemainder`. -/
theorem duhamelScatteringRemainder_def (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) :
    duhamelScatteringRemainder W R t = ∫ s in Set.Ici t, W (t - s) (R s) := by rfl

private theorem duhamel_comm_shift [CompleteSpace X] (W : ℝ → (X ≃ₗᵢ[𝕜] X))
    (hWadd : ∀ s t x, W (s + t) x = W s (W t x)) (R : ℝ → X) (t : ℝ) {S : Set ℝ}
    (hInt : IntegrableOn (fun s : ℝ ↦ W (-s) (R s)) S) :
    IntegrableOn (fun s : ℝ ↦ W (t - s) (R s)) S ∧
      W t (∫ s in S, W (-s) (R s)) = ∫ s in S, W (t - s) (R s) := by
  let L : X →L[𝕜] X := (W t).toContinuousLinearEquiv.toContinuousLinearMap
  have hshift : ∀ s : ℝ, L (W (-s) (R s)) = W (t - s) (R s) := fun s ↦ by
    change W t (W (-s) (R s)) = W (t - s) (R s); rw [← hWadd, ← sub_eq_add_neg]
  refine ⟨(L.integrable_comp hInt).congr (Eventually.of_forall hshift), ?_⟩
  change L (∫ s in S, W (-s) (R s)) = _
  rw [← L.integral_comp_comm hInt]
  exact integral_congr_ae (Eventually.of_forall hshift)

/-- Forward-time abstract unitary-group Duhamel scattering decomposition:
for $t \ge 0$ and integrable $s \mapsto W(-s) R(s)$ on $[0, \infty)$,
$W(t)\mathcal{D}_0 - \int_0^t W(t-s) R(s)\,ds = W(t)\Phi_+ + r_+(t)$. -/
theorem duhamel_eq_group_add_remainder [CompleteSpace X] (W : ℝ → (X ≃ₗᵢ[𝕜] X))
    (hWadd : ∀ s t x, W (s + t) x = W s (W t x))
    (D₀ : X) (R : ℝ → X) {t : ℝ} (ht : 0 ≤ t)
    (hInt : IntegrableOn (fun s : ℝ ↦ W (-s) (R s)) (Set.Ici (0 : ℝ))) :
    W t D₀ - ∫ s in (0 : ℝ)..t, W (t - s) (R s) =
      W t (duhamelScatteringState W D₀ R) + duhamelScatteringRemainder W R t := by
  obtain ⟨hIntShift, hcomm⟩ := duhamel_comm_shift W hWadd R t hInt
  have hdisj : Disjoint (Set.Ico (0 : ℝ) t) (Set.Ici t) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx2 hx1.2
  have hsplit : (∫ s in Set.Ici (0 : ℝ), W (t - s) (R s)) =
      (∫ s in Set.Ico (0 : ℝ) t, W (t - s) (R s)) + (∫ s in Set.Ici t, W (t - s) (R s)) := by
    rw [← Set.Ico_union_Ici_eq_Ici ht]
    exact setIntegral_union hdisj measurableSet_Ici
      (hIntShift.mono_set Set.Ico_subset_Ici_self)
      (hIntShift.mono_set (Set.Ici_subset_Ici.mpr ht))
  rw [duhamelScatteringState_def, duhamelScatteringRemainder_def, map_sub, hcomm, hsplit,
    intervalIntegral.integral_of_le ht, ← integral_Ico_eq_integral_Ioc]
  abel

/-- Tail $L^1$ bound on the forward-time scattering remainder:
$\|r_+(t)\| \le \int_t^\infty \|R(s)\|\,ds$. -/
theorem norm_duhamelScatteringRemainder_le (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) :
    ‖duhamelScatteringRemainder W R t‖ ≤ ∫ s in Set.Ici t, ‖R s‖ := by
  rw [duhamelScatteringRemainder_def]
  calc ‖∫ s in Set.Ici t, W (t - s) (R s)‖ ≤ ∫ s in Set.Ici t, ‖W (t - s) (R s)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s in Set.Ici t, ‖R s‖ :=
        integral_congr_ae (Eventually.of_forall fun s ↦ (W (t - s)).norm_map (R s))

private theorem integral_Ici_one_add_rpow_neg_three_halves {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Set.Ici t, (1 + s) ^ (-(3 / 2 : ℝ))) = 2 * (1 + t) ^ (-(1 / 2 : ℝ)) := by
  have hmp : MeasurePreserving (fun s : ℝ ↦ (1 : ℝ) + s) volume volume :=
    measurePreserving_add_left volume 1
  have hpre : (fun s : ℝ ↦ (1 : ℝ) + s) ⁻¹' Set.Ioi (1 + t) = Set.Ioi t := by ext s; simp
  rw [integral_Ici_eq_integral_Ioi, ← hpre,
    hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft 1)
      (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 + t)),
    integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]
  have hexp : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hexp]; ring

private theorem integrableOn_Ici_one_add_rpow_neg_three_halves {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ (1 + s) ^ (-(3 / 2 : ℝ))) (Set.Ici t) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hmp : MeasurePreserving (fun s : ℝ ↦ (1 : ℝ) + s) volume volume :=
    measurePreserving_add_left volume 1
  have hpre : (fun s : ℝ ↦ (1 : ℝ) + s) ⁻¹' Set.Ioi (1 + t) = Set.Ioi t := by ext s; simp
  rw [← hpre]
  exact (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft 1)).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith))

/-- Algebraic decay bound on the forward-time scattering remainder:
if $\|R(s)\| \le C (1 + s)^{-3/2}$ for all $s \ge 0$, then
$\|r_+(t)\| \le 2 C (1 + t)^{-1/2}$ for all $t \ge 0$. -/
theorem norm_duhamelScatteringRemainder_le_of_decay (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X)
    {C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t)
    (hR : ∀ s : ℝ, 0 ≤ s → ‖R s‖ ≤ C * (1 + s) ^ (-(3 / 2 : ℝ))) :
    ‖duhamelScatteringRemainder W R t‖ ≤ 2 * C * (1 + t) ^ (-(1 / 2 : ℝ)) := by
  refine (norm_duhamelScatteringRemainder_le W R t).trans ?_
  by_cases hInt : IntegrableOn (fun s : ℝ ↦ ‖R s‖) (Set.Ici t)
  · calc (∫ s in Set.Ici t, ‖R s‖)
          ≤ ∫ s in Set.Ici t, C * (1 + s) ^ (-(3 / 2 : ℝ)) :=
            setIntegral_mono_on hInt
              ((integrableOn_Ici_one_add_rpow_neg_three_halves ht).const_mul C)
              measurableSet_Ici (fun s hs ↦ hR s (ht.trans hs))
      _ = C * ∫ s in Set.Ici t, (1 + s) ^ (-(3 / 2 : ℝ)) := integral_const_mul _ _
      _ = 2 * C * (1 + t) ^ (-(1 / 2 : ℝ)) := by
            rw [integral_Ici_one_add_rpow_neg_three_halves ht]; ring
  · rw [integral_undef hInt]; positivity

/-- Backward-time asymptotic scattering state
$\Phi_- = \mathcal{D}_0 + \int_{-\infty}^0 W(-s) R(s)\,ds$. -/
def duhamelScatteringStateNeg (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (D₀ : X) (R : ℝ → X) : X :=
  D₀ + ∫ s in Set.Iic (0 : ℝ), W (-s) (R s)

/-- Unfolding formula for `duhamelScatteringStateNeg`. -/
theorem duhamelScatteringStateNeg_def (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (D₀ : X) (R : ℝ → X) :
    duhamelScatteringStateNeg W D₀ R = D₀ + ∫ s in Set.Iic (0 : ℝ), W (-s) (R s) := by rfl

/-- Backward-time scattering remainder $r_-(t) = -\int_{-\infty}^t W(t - s) R(s)\,ds$. -/
def duhamelScatteringRemainderNeg (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) : X :=
  -(∫ s in Set.Iic t, W (t - s) (R s))

/-- Unfolding formula for `duhamelScatteringRemainderNeg`. -/
theorem duhamelScatteringRemainderNeg_def (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) :
    duhamelScatteringRemainderNeg W R t = -(∫ s in Set.Iic t, W (t - s) (R s)) := by rfl

/-- Backward-time abstract unitary-group Duhamel scattering decomposition:
for $t \le 0$ and integrable $s \mapsto W(-s) R(s)$ on $(-\infty, 0]$,
$W(t)\mathcal{D}_0 - \int_0^t W(t-s) R(s)\,ds = W(t)\Phi_- + r_-(t)$. -/
theorem duhamel_eq_group_add_remainder_neg [CompleteSpace X] (W : ℝ → (X ≃ₗᵢ[𝕜] X))
    (hWadd : ∀ s t x, W (s + t) x = W s (W t x))
    (D₀ : X) (R : ℝ → X) {t : ℝ} (ht : t ≤ 0)
    (hInt : IntegrableOn (fun s : ℝ ↦ W (-s) (R s)) (Set.Iic (0 : ℝ))) :
    W t D₀ - ∫ s in (0 : ℝ)..t, W (t - s) (R s) =
      W t (duhamelScatteringStateNeg W D₀ R) + duhamelScatteringRemainderNeg W R t := by
  obtain ⟨hIntShift, hcomm⟩ := duhamel_comm_shift W hWadd R t hInt
  have hdisj : Disjoint (Set.Iic t) (Set.Ioc t (0 : ℝ)) :=
    Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
  have hsplit : (∫ s in Set.Iic (0 : ℝ), W (t - s) (R s)) =
      (∫ s in Set.Iic t, W (t - s) (R s)) + (∫ s in Set.Ioc t (0 : ℝ), W (t - s) (R s)) := by
    rw [← Set.Iic_union_Ioc_eq_Iic ht]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hIntShift.mono_set (Set.Iic_subset_Iic.mpr ht))
      (hIntShift.mono_set Set.Ioc_subset_Iic_self)
  rw [duhamelScatteringStateNeg_def, duhamelScatteringRemainderNeg_def, map_add, hcomm, hsplit,
    intervalIntegral.integral_symm, sub_neg_eq_add, intervalIntegral.integral_of_le ht]
  abel

/-- Tail $L^1$ bound on the backward-time scattering remainder:
$\|r_-(t)\| \le \int_{-\infty}^t \|R(s)\|\,ds$. -/
theorem norm_duhamelScatteringRemainderNeg_le (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X) (t : ℝ) :
    ‖duhamelScatteringRemainderNeg W R t‖ ≤ ∫ s in Set.Iic t, ‖R s‖ := by
  rw [duhamelScatteringRemainderNeg_def, norm_neg]
  calc ‖∫ s in Set.Iic t, W (t - s) (R s)‖ ≤ ∫ s in Set.Iic t, ‖W (t - s) (R s)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ s in Set.Iic t, ‖R s‖ :=
        integral_congr_ae (Eventually.of_forall fun s ↦ (W (t - s)).norm_map (R s))

/-- Algebraic decay bound on the backward-time scattering remainder:
if $\|R(s)\| \le C (1 - s)^{-3/2}$ for all $s \le 0$, then
$\|r_-(t)\| \le 2 C (1 - t)^{-1/2}$ for all $t \le 0$. -/
theorem norm_duhamelScatteringRemainderNeg_le_of_decay (W : ℝ → (X ≃ₗᵢ[𝕜] X)) (R : ℝ → X)
    {C t : ℝ} (hC : 0 ≤ C) (ht : t ≤ 0)
    (hR : ∀ s : ℝ, s ≤ 0 → ‖R s‖ ≤ C * (1 - s) ^ (-(3 / 2 : ℝ))) :
    ‖duhamelScatteringRemainderNeg W R t‖ ≤ 2 * C * (1 - t) ^ (-(1 / 2 : ℝ)) := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic t = Set.Ici (-t) := by ext u; simp
  have hneg_eq : (∫ s in Set.Iic t, ‖R s‖) = ∫ u in Set.Ici (-t), ‖R (-u)‖ := by
    rw [← hpre]
    exact (hmp.setIntegral_preimage_emb measurableEmbedding_neg (fun s ↦ ‖R s‖) (Set.Iic t)).symm
  refine (norm_duhamelScatteringRemainderNeg_le W R t).trans ?_
  rw [hneg_eq]
  have hnt : 0 ≤ -t := neg_nonneg.mpr ht
  by_cases hInt : IntegrableOn (fun u : ℝ ↦ ‖R (-u)‖) (Set.Ici (-t))
  · calc (∫ u in Set.Ici (-t), ‖R (-u)‖)
          ≤ ∫ u in Set.Ici (-t), C * (1 + u) ^ (-(3 / 2 : ℝ)) := by
            refine setIntegral_mono_on hInt
              ((integrableOn_Ici_one_add_rpow_neg_three_halves hnt).const_mul C)
              measurableSet_Ici (fun u hu ↦ ?_)
            simpa only [sub_neg_eq_add] using hR (-u) (neg_nonpos.mpr (hnt.trans hu))
      _ = C * ∫ u in Set.Ici (-t), (1 + u) ^ (-(3 / 2 : ℝ)) := integral_const_mul _ _
      _ = 2 * C * (1 - t) ^ (-(1 / 2 : ℝ)) := by
            rw [integral_Ici_one_add_rpow_neg_three_halves hnt]; ring_nf
  · rw [integral_undef hInt]
    have h1t : 0 ≤ 1 - t := by linarith
    positivity

end DuhamelScattering

/-! ### Non-vacuity witness -/

section NonVacuity

private def witnessMode2D (k : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
    (fun ξ ↦ WithLp.toLp 2 ![-(Complex.I * (ξ 1 : ℂ)), Complex.I * (ξ 0 : ℂ)]) k

private theorem memLp_witnessMode2D :
    MemLp witnessMode2D 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![-(Complex.I * (ξ 1 : ℂ)), Complex.I * (ξ 0 : ℂ)] :
        EuclideanSpace ℂ (Fin 2))) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_const.mul
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous))).neg
    · exact continuous_const.mul
        (Complex.continuous_ofReal.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous))
  have hdom : MemLp ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ))) 2
      volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet 1
      (Or.inr Metric.isBounded_ball.measure_lt_top.ne)
  refine hdom.mono' (hcont.measurable.indicator measurableSet_ball).aestronglyMeasurable ?_
  filter_upwards with k
  by_cases hk : k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  · simp only [witnessMode2D, Set.indicator_of_mem hk]
    have hsq : ‖(WithLp.toLp 2 ![-(Complex.I * (k 1 : ℂ)), Complex.I * (k 0 : ℂ)] :
        EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, add_comm]
    have hlt : ‖k‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hk
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(Complex.I * (k 1 : ℂ)), Complex.I * (k 0 : ℂ)] :
      EuclideanSpace ℂ (Fin 2)), norm_nonneg k]
  · simp [witnessMode2D, Set.indicator_of_notMem hk]

/-- Non-vacuity witness: there exists a nonzero, divergence-free, Hermitian-symmetric Fourier
energy state in $\mathbb{R}^2$ whose norm and invariant subspaces are preserved by every
convected wave propagator `convectedWaveEnergyGroup v t`. -/
theorem exists_nonzero_freeWaveEnergyGroup_divFree :
    ∃ Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2)),
      Ψ ≠ 0 ∧ 0 < ‖Ψ‖ ∧ IsFourierDivFree Ψ ∧ IsHermitianSymmetric Ψ ∧
      ∀ (v : EuclideanSpace ℝ (Fin 2)) (t : ℝ),
        IsFourierDivFree (convectedWaveEnergyGroup v t Ψ) ∧
        IsHermitianSymmetric (convectedWaveEnergyGroup v t Ψ) ∧
        ‖convectedWaveEnergyGroup v t Ψ‖ = ‖Ψ‖ ∧
        0 < ‖convectedWaveEnergyGroup v t Ψ‖ := by
  let z0 : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := 0
  let f : Lp (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    memLp_witnessMode2D.toLp witnessMode2D
  let Ψ : FreeWaveEnergySpace (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℂ (Fin 2)) :=
    WithLp.toLp 2 (f, z0)
  have hf_ne : f ≠ 0 := by
    intro hf0
    have hae : witnessMode2D =ᵐ[volume] 0 := by
      filter_upwards [MemLp.coeFn_toLp memLp_witnessMode2D,
        Lp.coeFn_zero (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
        with k hk h0
      have hkf : (f : _ → _) k = witnessMode2D k := hk
      rw [← hkf, hf0, h0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    have hpos : 0 < volume (Metric.ball x₀ (1 / 4 : ℝ)) :=
      Metric.measure_ball_pos volume x₀ (by norm_num)
    have hzero : volume (Metric.ball x₀ (1 / 4 : ℝ)) = 0 := by
      refine measure_mono_null (fun k hk ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, Pi.zero_apply]
      have hx0 : ‖x₀‖ = 1 / 2 := by
        have hsq : ‖x₀‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
        nlinarith [norm_nonneg x₀]
      have hdist : ‖k - x₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hk
      have hk_ball : k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith [show ‖k‖ ≤ ‖k - x₀‖ + ‖x₀‖ by
          simpa only [sub_add_cancel] using norm_add_le (k - x₀) x₀]
      have hk0_pos : 0 < k 0 := by
        have hcoord : |k 0 - 1 / 2| < 1 / 4 := by
          have h1 : |k 0 - x₀ 0| ≤ ‖k - x₀‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (k - x₀) (0 : Fin 2)
          have hx00 : x₀ 0 = 1 / 2 := by simp [x₀]
          rw [hx00] at h1; linarith
        linarith [(abs_lt.mp hcoord).1]
      intro hfk
      have h1 : witnessMode2D k 1 = 0 := by rw [hfk]; rfl
      simp only [witnessMode2D, Set.indicator_of_mem hk_ball] at h1
      have h1' : Complex.I * (k 0 : ℂ) = 0 := by simpa using h1
      have hk0 : (k 0 : ℂ) = 0 := (mul_eq_zero.mp h1').resolve_left Complex.I_ne_zero
      exact hk0_pos.ne' (Complex.ofReal_eq_zero.mp hk0)
    exact hpos.ne' hzero
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦ hf_ne (congrArg (fun x : FreeWaveEnergySpace _ _ ↦ x.fst) h0)
  have hΨ_pos : 0 < ‖Ψ‖ := norm_pos_iff.mpr hΨ_ne
  have hdiv : IsFourierDivFree Ψ := by
    rw [isFourierDivFree_iff]
    filter_upwards [MemLp.coeFn_toLp memLp_witnessMode2D,
      Lp.coeFn_zero (EuclideanSpace ℂ (Fin 2)) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))]
      with k hk _
    constructor
    · rw [Fin.sum_univ_two]
      change (k 0 : ℂ) * (f : _ → _) k 0 + (k 1 : ℂ) * (f : _ → _) k 1 = 0
      rw [show (f : _ → _) k = witnessMode2D k from hk]
      by_cases hb : k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · simp only [witnessMode2D, Set.indicator_of_mem hb]
        change (k 0 : ℂ) * -(Complex.I * (k 1 : ℂ)) + (k 1 : ℂ) * (Complex.I * (k 0 : ℂ)) = 0
        ring
      · simp [witnessMode2D, Set.indicator_of_notMem hb]
    · rw [Fin.sum_univ_two]
      change (k 0 : ℂ) * (z0 : _ → _) k 0 + (k 1 : ℂ) * (z0 : _ → _) k 1 = 0
      simp [z0]
  have hherm : IsHermitianSymmetric Ψ := by
    rw [isHermitianSymmetric_iff]
    have hmp : MeasurePreserving
        (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) volume volume :=
      Measure.measurePreserving_neg volume
    filter_upwards [MemLp.coeFn_toLp memLp_witnessMode2D,
      hmp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp memLp_witnessMode2D)] with k hk hkn
    constructor
    · intro j
      change (f : _ → _) (-k) j = star ((f : _ → _) k j)
      rw [show (f : _ → _) (-k) = witnessMode2D (-k) from hkn,
        show (f : _ → _) k = witnessMode2D k from hk]
      have hmem : (-k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ↔
          (k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        simp [Metric.mem_ball, dist_zero_right]
      by_cases hb : k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
      · have hbn : -k ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hmem.mpr hb
        fin_cases j <;> simp [witnessMode2D, Set.indicator_of_mem hb, Set.indicator_of_mem hbn,
          RCLike.star_def]
      · have hbn : -k ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by rwa [hmem]
        simp [witnessMode2D, Set.indicator_of_notMem hb, Set.indicator_of_notMem hbn]
    · intro j
      change (z0 : _ → _) (-k) j = star ((z0 : _ → _) k j)
      simp [z0]
  refine ⟨Ψ, hΨ_ne, hΨ_pos, hdiv, hherm, fun v t ↦ ⟨hdiv.convectedWaveEnergyGroup v t,
    hherm.convectedWaveEnergyGroup v t, norm_convectedWaveEnergyGroup v t Ψ, ?_⟩⟩
  rwa [norm_convectedWaveEnergyGroup]

end NonVacuity

end HyperbolicWave

end

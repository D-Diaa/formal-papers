module

public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.Fourier.Torus.Smooth

import PaperLib.Dynamics.Ergodic.WeightedBirkhoff.Rates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Neutral and Twisted Fourier Cohomological Equations on the Unit Circle

Fourier cohomology for rigid rotations $T_\omega(\theta) = \theta + \omega$
(`PaperLib.Dynamics.circleRot`) on the additive unit circle `UnitAddCircle`
($\mathbb{T} = \mathbb{R}/\mathbb{Z}$) and on $1$-periodic smooth functions
$\mathbb{R} \to \mathbb{R}$:

1. **Rigid Rotations and Smooth Circle Functions**: `PaperLib.Dynamics.circleRot`, Haar/volume
   invariance, `PaperLib.Dynamics.IsSmoothCircleFun`, its equivalence with membership in
   `TauCeti.UnitAddTorus.smoothFunctions (Fin 1)`, polynomial Fourier decay, and smoothness of
   rapidly decaying trigonometric series
   (`PaperLib.Dynamics.isSmoothCircleFun_tsum_fourier_of_bounded`).
2. **Rotation Multiplier Law**: $\widehat{(\phi \circ T_\omega)}_k =
   e^{2\pi\mathrm{i} k \omega}\,\widehat{\phi}_k$ (`PaperLib.Dynamics.fourierCoeff_comp_circleRot`,
   `PaperLib.Dynamics.integrable_and_fourierCoeff_comp_circleRot`).
3. **Neutral Cohomological Equation ($\phi \circ T_\omega - \phi = \eta$)**: necessary conditions,
   irrational multiplier nonvanishing (`PaperLib.Dynamics.exp_two_pi_I_mul_ne_one_of_irrational`),
   uniqueness of continuous solutions up to an additive constant
   (`PaperLib.Dynamics.exists_const_sub_eq_of_continuous_circleRot_sub_eq`), Diophantine
   small-divisor bounds via Jordan's chord inequality
   (`PaperLib.Dynamics.four_mul_abs_sub_round_le_norm_exp_sub_one`), unique zero-mean smooth
   solution (`PaperLib.Dynamics.neutralFourierCoeff`, `PaperLib.Dynamics.neutralCircleSol`,
   `PaperLib.Dynamics.existsUnique_smooth_zeroMean_circleRot_sub_eq`), and real-part preservation
   (`PaperLib.Dynamics.isSmoothCircleFun_re_of_circleRot_sub_eq`).
4. **Twisted Cohomological Equation ($\phi \circ T_\omega - \lambda\,\phi = \eta$)**: Fourier
   multiplier relation, pointwise nonresonance uniqueness among continuous functions
   (`PaperLib.Dynamics.eq_of_continuous_circleRot_sub_mul_eq`), uniform spectral gap existence and
   series formula (`PaperLib.Dynamics.twistedFourierCoeff`, `PaperLib.Dynamics.twistedCircleSol`,
   `PaperLib.Dynamics.existsUnique_smooth_circleRot_sub_mul_eq_of_spectralGap`), hyperbolic
   specialization $\|\lambda\| \neq 1$ (`PaperLib.Dynamics.abs_one_sub_norm_le_norm_exp_sub`,
   `PaperLib.Dynamics.existsUnique_smooth_circleRot_sub_mul_eq_of_norm_ne_one`), real-part
   specialization (`PaperLib.Dynamics.isSmoothCircleFun_re_of_circleRot_sub_real_mul_eq`), and
   sharpness on the unit circle at $\omega = \sqrt{2}$, $\lambda = e^{2\pi\mathrm{i}\sqrt{2}}$
   (`PaperLib.Dynamics.exp_two_pi_I_sqrt_two_pow_ne_one`,
   `PaperLib.Dynamics.not_exists_integrable_circleRot_sqrt_two_sub_mul_fourier_one`,
   `PaperLib.Dynamics.not_exists_continuous_circleRot_sqrt_two_sub_mul_fourier_one`,
   `PaperLib.Dynamics.twisted_cohomological_unitCircle_sharpness`).
5. **$1$-Periodic Smooth Real Bridge**: unit-period mean `PaperLib.Dynamics.periodicMean`,
   zero-mean projection `PaperLib.Dynamics.periodicZeroMean`, and existence/uniqueness of
   $1$-periodic $C^\infty$ real solutions (`PaperLib.Dynamics.periodicNeutralSol`,
   `PaperLib.Dynamics.existsUnique_periodic_contDiff_zeroMean_sub_eq`,
   `PaperLib.Dynamics.periodicTwistedSol`,
   `PaperLib.Dynamics.existsUnique_periodic_contDiff_sub_mul_eq`,
   `PaperLib.Dynamics.periodicMean_eq_zero_of_periodic_sub_mul_eq`).

## Main definitions

- `PaperLib.Dynamics.circleRot`: rigid rotation $T_\omega(\theta) = \theta + [\omega]$ on
  `UnitAddCircle`.
- `PaperLib.Dynamics.IsSmoothCircleFun`: $C^\infty$ smoothness predicate for functions on
  `UnitAddCircle`.
- `PaperLib.Dynamics.neutralFourierCoeff`, `PaperLib.Dynamics.neutralCircleSol`: Fourier
  coefficient sequence and series candidate solution for the neutral cohomological equation
  $\phi \circ T_\omega - \phi = \eta$.
- `PaperLib.Dynamics.twistedFourierCoeff`, `PaperLib.Dynamics.twistedCircleSol`: Fourier
  coefficient sequence and series candidate solution for the twisted cohomological equation
  $\phi \circ T_\omega - \lambda\,\phi = \eta$.
- `PaperLib.Dynamics.periodicMean`, `PaperLib.Dynamics.periodicZeroMean`,
  `PaperLib.Dynamics.circleComplexLift`, `PaperLib.Dynamics.periodicNeutralSol`,
  `PaperLib.Dynamics.periodicTwistedSol`: unit-period mean, zero-mean projection, coset lift, and
  $1$-periodic real candidate solution operators.

## Main results

- `PaperLib.Dynamics.isSmoothCircleFun_iff_mem_smoothFunctions`,
  `PaperLib.Dynamics.IsSmoothCircleFun.summable_norm_fourierCoeff_mul_pow`,
  `PaperLib.Dynamics.isSmoothCircleFun_tsum_fourier_of_bounded`: bridge to
  `TauCeti.UnitAddTorus.smoothFunctions (Fin 1)` and rapid Fourier decay equivalence.
- `PaperLib.Dynamics.fourierCoeff_comp_circleRot`,
  `PaperLib.Dynamics.integrable_and_fourierCoeff_comp_circleRot`: rotation Fourier multiplier law.
- `PaperLib.Dynamics.sqrt_two_diophantine_circle`,
  `PaperLib.Dynamics.existsUnique_smooth_zeroMean_circleRot_sub_eq`,
  `PaperLib.Dynamics.isSmoothCircleFun_re_of_circleRot_sub_eq`: Diophantine small-divisor
  existence and uniqueness for the neutral cohomological equation.
- `PaperLib.Dynamics.existsUnique_smooth_circleRot_sub_mul_eq_of_spectralGap`,
  `PaperLib.Dynamics.existsUnique_smooth_circleRot_sub_mul_eq_of_norm_ne_one`,
  `PaperLib.Dynamics.isSmoothCircleFun_re_of_circleRot_sub_real_mul_eq`,
  `PaperLib.Dynamics.twisted_cohomological_unitCircle_sharpness`: spectral-gap and hyperbolic
  solvability of the twisted equation together with unit-circle non-solvability sharpness.
- `PaperLib.Dynamics.existsUnique_periodic_contDiff_zeroMean_sub_eq`,
  `PaperLib.Dynamics.existsUnique_periodic_contDiff_sub_mul_eq`: existence and uniqueness of
  $1$-periodic $C^\infty$ real solutions.

## References

- R. Calleja, A. Celletti, and R. de la Llave, *A KAM theory for conformally symplectic systems:
  Efficient algorithms and their validation*, J. Differential Equations 255 (2013), no. 5,
  978–1049. doi:10.1016/j.jde.2013.05.001.
- R. de la Llave, *A tutorial on KAM theory*, Smooth Ergodic Theory and Its Applications,
  Proc. Sympos. Pure Math. 69, Amer. Math. Soc., 2001, 175–292. doi:10.1090/pspum/069/1858536.
- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and Its Applications 54, Cambridge Univ. Press, 1995.
  doi:10.1017/cbo9780511809187.
- M. R. Herman, *Sur la conjugaison différentiable des difféomorphismes du cercle à des
  rotations*, Publ. Math. Inst. Hautes Études Sci. 49 (1979), 5–233. doi:10.1007/bf02684798.
-/

public section

namespace PaperLib.Dynamics

open MeasureTheory Complex Filter Topology
open scoped Real

/-! ### 1. Rigid rotations and smooth functions on `UnitAddCircle` -/

section CircleDefs

private lemma haarAddCircle_unit_eq_volume :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma integrable_haarAddCircle_iff {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddCircle → E} : Integrable f AddCircle.haarAddCircle ↔ Integrable f := by
  rw [haarAddCircle_unit_eq_volume]

/-- Rigid rotation $T_\omega(\theta) = \theta + \omega$ on `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$)
by real angle $\omega \in \mathbb{R}$. -/
@[expose]
noncomputable def circleRot (ω : ℝ) (θ : UnitAddCircle) : UnitAddCircle :=
  θ + (ω : UnitAddCircle)

/-- Evaluation formula for rigid rotation `PaperLib.Dynamics.circleRot`. -/
@[grind =]
lemma circleRot_apply (ω : ℝ) (θ : UnitAddCircle) : circleRot ω θ = θ + (ω : UnitAddCircle) := rfl

/-- Rotation by $0$ is the identity map on `UnitAddCircle`. -/
@[simp, grind =]
lemma circleRot_zero : circleRot 0 = id := by ext θ; simp [circleRot]

/-- Composition law $T_{\omega_1 + \omega_2} = T_{\omega_2} \circ T_{\omega_1}$ for rigid circle
rotations. -/
lemma circleRot_add (ω₁ ω₂ : ℝ) : circleRot (ω₁ + ω₂) = circleRot ω₂ ∘ circleRot ω₁ := by
  ext θ; simp [circleRot, add_assoc]

/-- Pointwise composition law $T_{\omega_1 + \omega_2}(\theta) =
T_{\omega_2}(T_{\omega_1}(\theta))$. -/
@[grind =]
lemma circleRot_add_apply (ω₁ ω₂ : ℝ) (θ : UnitAddCircle) :
    circleRot (ω₁ + ω₂) θ = circleRot ω₂ (circleRot ω₁ θ) := by
  simp [circleRot, add_assoc]

/-- Evaluation of `PaperLib.Dynamics.circleRot` on the quotient projection of a real angle. -/
lemma circleRot_coe (ω x : ℝ) :
    circleRot ω (x : UnitAddCircle) = ((x + ω : ℝ) : UnitAddCircle) := by
  simp [circleRot]

/-- For every $\omega \in \mathbb{R}$, the rigid rotation `circleRot ω` is continuous. -/
@[fun_prop]
theorem continuous_circleRot (ω : ℝ) : Continuous (circleRot ω) := by
  change Continuous fun θ : UnitAddCircle ↦ θ + (ω : UnitAddCircle); fun_prop

/-- Rigid rotation preserves the normalized Haar probability measure on `UnitAddCircle`. -/
theorem measurePreserving_circleRot_haar (ω : ℝ) :
    MeasurePreserving (circleRot ω) AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  measurePreserving_add_right AddCircle.haarAddCircle (ω : UnitAddCircle)

/-- Rigid rotation preserves `volume` on `UnitAddCircle`. -/
theorem measurePreserving_circleRot (ω : ℝ) :
    MeasurePreserving (circleRot ω) volume volume := by
  rw [← haarAddCircle_unit_eq_volume]; exact measurePreserving_circleRot_haar ω

/-- Precomposition with `circleRot ω` preserves integrability on `UnitAddCircle`. -/
theorem integrable_comp_circleRot {E : Type*} [NormedAddCommGroup E] {φ : UnitAddCircle → E}
    (hφ : Integrable φ) (ω : ℝ) : Integrable (φ ∘ circleRot ω) := by
  have hemb : MeasurableEmbedding (circleRot ω) :=
    measurableEmbedding_addRight (ω : UnitAddCircle)
  exact ((measurePreserving_circleRot ω).integrable_comp_emb hemb).2 hφ

/-- A complex-valued function $\eta : \mathbb{T} \to \mathbb{C}$ on `UnitAddCircle` is smooth
($C^\infty$) if its $1$-periodic lift $x \mapsto \eta(x \bmod 1)$ on $\mathbb{R}$ is $C^\infty$. -/
@[expose]
def IsSmoothCircleFun (η : UnitAddCircle → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ η (x : UnitAddCircle))

/-- Equivalence unfolding `PaperLib.Dynamics.IsSmoothCircleFun`. -/
@[grind =]
lemma isSmoothCircleFun_iff {η : UnitAddCircle → ℂ} :
    IsSmoothCircleFun η ↔ ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ η (x : UnitAddCircle)) := Iff.rfl

/-- Bridge identifying `PaperLib.Dynamics.IsSmoothCircleFun` on `UnitAddCircle` with membership in
`TauCeti.UnitAddTorus.smoothFunctions (Fin 1)` via $u \mapsto \eta(u(0))$. -/
theorem isSmoothCircleFun_iff_mem_smoothFunctions {η : UnitAddCircle → ℂ} :
    IsSmoothCircleFun η ↔
      (fun u : UnitAddTorus (Fin 1) ↦ η (u 0)) ∈
        TauCeti.UnitAddTorus.smoothFunctions (Fin 1) := by
  rw [isSmoothCircleFun_iff, TauCeti.UnitAddTorus.mem_smoothFunctions]
  constructor
  · intro h
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0
    exact h.comp p₀.contDiff
  · intro h
    let ιL : ℝ →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
    exact h.comp ιL.contDiff

/-- Every smooth function on `UnitAddCircle` is continuous. -/
@[fun_prop]
theorem IsSmoothCircleFun.continuous {η : UnitAddCircle → ℂ} (hη : IsSmoothCircleFun η) :
    Continuous η :=
  QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2
    (isSmoothCircleFun_iff.1 hη).continuous

/-- Every smooth function on `UnitAddCircle` is Bochner integrable with respect to `volume`. -/
@[fun_prop]
theorem IsSmoothCircleFun.integrable {η : UnitAddCircle → ℂ} (hη : IsSmoothCircleFun η) :
    Integrable η :=
  hη.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Constant functions on `UnitAddCircle` are smooth. -/
theorem isSmoothCircleFun_const (c : ℂ) : IsSmoothCircleFun (fun _ ↦ c) := contDiff_const

/-- Every Fourier character `fourier k` ($k \in \mathbb{Z}$) is smooth on `UnitAddCircle`. -/
theorem isSmoothCircleFun_fourier (k : ℤ) : IsSmoothCircleFun (fun θ ↦ fourier k θ) := by
  rw [isSmoothCircleFun_iff_mem_smoothFunctions]
  have heq : (fun u : UnitAddTorus (Fin 1) ↦ fourier k (u 0)) =
      ⇑(UnitAddTorus.mFourier (fun _ : Fin 1 ↦ k)) := by ext u; simp [UnitAddTorus.mFourier]
  rw [heq]; exact TauCeti.UnitAddTorus.mFourier_mem_smoothFunctions (fun _ : Fin 1 ↦ k)

/-- Pointwise sums of smooth functions on `UnitAddCircle` are smooth. -/
theorem IsSmoothCircleFun.add {η₁ η₂ : UnitAddCircle → ℂ} (h₁ : IsSmoothCircleFun η₁)
    (h₂ : IsSmoothCircleFun η₂) : IsSmoothCircleFun (fun θ ↦ η₁ θ + η₂ θ) :=
  (isSmoothCircleFun_iff.1 h₁).add (isSmoothCircleFun_iff.1 h₂)

/-- Pointwise differences of smooth functions on `UnitAddCircle` are smooth. -/
theorem IsSmoothCircleFun.sub {η₁ η₂ : UnitAddCircle → ℂ} (h₁ : IsSmoothCircleFun η₁)
    (h₂ : IsSmoothCircleFun η₂) : IsSmoothCircleFun (fun θ ↦ η₁ θ - η₂ θ) :=
  (isSmoothCircleFun_iff.1 h₁).sub (isSmoothCircleFun_iff.1 h₂)

/-- Pointwise negation preserves `PaperLib.Dynamics.IsSmoothCircleFun`. -/
theorem IsSmoothCircleFun.neg {η : UnitAddCircle → ℂ} (h : IsSmoothCircleFun η) :
    IsSmoothCircleFun (fun θ ↦ -η θ) := (isSmoothCircleFun_iff.1 h).neg

/-- Scalar multiplication by a complex constant preserves `PaperLib.Dynamics.IsSmoothCircleFun`. -/
theorem IsSmoothCircleFun.const_mul {η : UnitAddCircle → ℂ} (h : IsSmoothCircleFun η) (c : ℂ) :
    IsSmoothCircleFun (fun θ ↦ c * η θ) := contDiff_const.mul (isSmoothCircleFun_iff.1 h)

/-- Precomposition with `circleRot ω` preserves `PaperLib.Dynamics.IsSmoothCircleFun`. -/
theorem IsSmoothCircleFun.comp_circleRot {η : UnitAddCircle → ℂ} (h : IsSmoothCircleFun η)
    (ω : ℝ) : IsSmoothCircleFun (η ∘ circleRot ω) := by
  rw [isSmoothCircleFun_iff]
  have heq : (fun x : ℝ ↦ (η ∘ circleRot ω) (x : UnitAddCircle)) =
      (fun y : ℝ ↦ η (y : UnitAddCircle)) ∘ (fun x : ℝ ↦ x + ω) := by ext x; simp [circleRot]
  rw [heq]; exact (isSmoothCircleFun_iff.1 h).comp (contDiff_id.add contDiff_const)

/-- Taking the real part (viewed in $\mathbb{C}$) preserves `IsSmoothCircleFun`. -/
theorem IsSmoothCircleFun.ofReal_re {η : UnitAddCircle → ℂ} (h : IsSmoothCircleFun η) :
    IsSmoothCircleFun (fun θ ↦ ((η θ).re : ℂ)) :=
  (Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp (isSmoothCircleFun_iff.1 h)

private lemma mFourierCoeff_fin1_eq_fourierCoeff (η : UnitAddCircle → ℂ) (k : ℤ) :
    UnitAddTorus.mFourierCoeff (fun u : UnitAddTorus (Fin 1) ↦ η (u 0)) (fun _ ↦ k) =
      fourierCoeff η k := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, fourierCoeff,
    haarAddCircle_unit_eq_volume]
  have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle
  rw [← hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).measurableEmbedding]
  congr 1 with u; simp [UnitAddTorus.mFourier]

private lemma norm_const_fin1_int (k : ℤ) : ‖(fun _ : Fin 1 ↦ k)‖ = |(k : ℝ)| := by
  rw [pi_norm_const, Int.norm_eq_abs]

/-- For a smooth circle function $\eta$, `‖fourierCoeff η k‖ * (1 + |(k : ℝ)|) ^ N` is summable
over $k \in \mathbb{Z}$ for every $N \in \mathbb{N}$. -/
theorem IsSmoothCircleFun.summable_norm_fourierCoeff_mul_pow {η : UnitAddCircle → ℂ}
    (hη : IsSmoothCircleFun η) (N : ℕ) :
    Summable fun k : ℤ ↦ ‖fourierCoeff η k‖ * (1 + |(k : ℝ)|) ^ N := by
  have hmem := isSmoothCircleFun_iff_mem_smoothFunctions.1 hη
  have hsum := TauCeti.UnitAddTorus.summable_norm_mFourierCoeff_mul_pow hmem zero_le_one N
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  rw [← e.summable_iff]
  refine hsum.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hn : (fun _ : Fin 1 ↦ e n) = n := e.symm_apply_apply n
  rw [← mFourierCoeff_fin1_eq_fourierCoeff η (e n), ← norm_const_fin1_int (e n), hn, one_mul]

/-- The Fourier coefficients of a smooth circle function are absolutely summable. -/
theorem IsSmoothCircleFun.summable_norm_fourierCoeff {η : UnitAddCircle → ℂ}
    (hη : IsSmoothCircleFun η) : Summable fun k : ℤ ↦ ‖fourierCoeff η k‖ := by
  simpa using hη.summable_norm_fourierCoeff_mul_pow 0

private lemma exists_one_add_abs_pow_mul_norm_fourierCoeff_le {η : UnitAddCircle → ℂ}
    (hη : IsSmoothCircleFun η) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, (1 + |(k : ℝ)|) ^ N * ‖fourierCoeff η k‖ ≤ C := by
  have hmem := isSmoothCircleFun_iff_mem_smoothFunctions.1 hη
  obtain ⟨M, hM⟩ := TauCeti.UnitAddTorus.exists_derivBound hmem N
  refine ⟨2 ^ (N + 1) * M, mul_nonneg (by positivity) hM.nonneg, fun k ↦ ?_⟩
  have hdec := TauCeti.UnitAddTorus.one_add_norm_pow_mul_norm_mFourierCoeff_le
    ((TauCeti.UnitAddTorus.mem_smoothFunctions.1 hmem).of_le (mod_cast le_top))
    hM (fun _ : Fin 1 ↦ k)
  rwa [mFourierCoeff_fin1_eq_fourierCoeff, norm_const_fin1_int] at hdec

/-- Rapidly decaying Fourier coefficients $c : \mathbb{Z} \to \mathbb{C}$ (satisfying uniform
bounds $|k|^m \|c_k\| \le C_m$ for all $m \in \mathbb{N}$) are absolutely summable and define a
smooth function $\theta \mapsto \sum_{k \in \mathbb{Z}} c_k e_k(\theta)$ on `UnitAddCircle`. -/
theorem isSmoothCircleFun_tsum_fourier_of_bounded {c : ℤ → ℂ}
    (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ k : ℤ, |(k : ℝ)| ^ m * ‖c k‖ ≤ C) :
    (Summable fun k : ℤ ↦ ‖c k‖) ∧
      IsSmoothCircleFun (fun θ : UnitAddCircle ↦ ∑' k : ℤ, c k * fourier k θ) := by
  have hc1 : ∀ m : ℕ, ∃ C : ℝ, ∀ n : Fin 1 → ℤ, ‖n‖ ^ m * ‖c (n 0)‖ ≤ C := fun m ↦ by
    obtain ⟨C, hC⟩ := hc m
    refine ⟨C, fun n ↦ ?_⟩
    have hn : n = fun _ : Fin 1 ↦ n 0 := funext fun i ↦ congrArg n (Subsingleton.elim i 0)
    rw [hn, norm_const_fin1_int]; exact hC (n 0)
  have hsm := TauCeti.UnitAddTorus.tsum_smul_mFourier_mem_smoothFunctions_of_bounded hc1
  let e : (Fin 1 → ℤ) ≃ ℤ := Equiv.funUnique (Fin 1) ℤ
  have hsumm : Summable fun k : ℤ ↦ ‖c k‖ := by
    obtain ⟨C₀, hC₀⟩ := hc 0; obtain ⟨C₂, hC₂⟩ := hc 2
    refine e.summable_iff.1 (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (TauCeti.summable_pi_int_inv_one_add_norm_pow.mul_left (4 * (|C₀| + |C₂|))))
    dsimp only [Function.comp_apply, e, Equiv.funUnique_apply]
    have hn : n = fun _ : Fin 1 ↦ n 0 := funext fun i ↦ congrArg n (Subsingleton.elim i 0)
    have h0 : ‖c (n 0)‖ ≤ |C₀| := by
      have := hC₀ (n 0); rw [pow_zero, one_mul] at this; exact this.trans (le_abs_self _)
    have h2 : ‖n‖ ^ 2 * ‖c (n 0)‖ ≤ |C₂| := by
      rw [hn, norm_const_fin1_int]; exact (hC₂ (n 0)).trans (le_abs_self _)
    rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖c (n 0)‖ * (1 + ‖n‖) ^ (1 + 1)
        = 2 * ‖c (n 0)‖ + 2 * (‖n‖ ^ 2 * ‖c (n 0)‖) - (1 - ‖n‖) ^ 2 * ‖c (n 0)‖ := by ring
      _ ≤ 2 * ‖c (n 0)‖ + 2 * (‖n‖ ^ 2 * ‖c (n 0)‖) :=
          sub_le_self _ (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ ≤ 4 * (|C₀| + |C₂|) := by
          linarith [norm_nonneg (c (n 0)), mul_nonneg (sq_nonneg ‖n‖) (norm_nonneg (c (n 0)))]
  refine ⟨hsumm, isSmoothCircleFun_iff_mem_smoothFunctions.2 ?_⟩
  have heq : (fun u : UnitAddTorus (Fin 1) ↦ ∑' k : ℤ, c k * fourier k (u 0)) =
      fun u : UnitAddTorus (Fin 1) ↦ ∑' n : Fin 1 → ℤ, c (n 0) • UnitAddTorus.mFourier n u := by
    ext u; rw [← e.tsum_eq]; congr 1 with n
    simp [e, UnitAddTorus.mFourier, smul_eq_mul]
  rwa [heq]

end CircleDefs

/-! ### 2. Rotation multiplier law -/

section RotationMultiplier

/-- **Rotation multiplier law**: precomposing $\phi : \mathbb{T} \to \mathbb{C}$ with the rigid
rotation $T_\omega(\theta) = \theta + \omega$ multiplies its $k$-th Fourier coefficient by
$e^{2\pi\mathrm{i} k \omega}$. -/
theorem fourierCoeff_comp_circleRot (φ : UnitAddCircle → ℂ) (ω : ℝ) (k : ℤ) :
    fourierCoeff (φ ∘ circleRot ω) k =
      Complex.exp (2 * Real.pi * Complex.I * k * ω) * fourierCoeff φ k := by
  have hexp : fourier k (ω : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * k * ω) := by
    rw [fourier_coe_apply]; simp
  rw [← hexp, fourierCoeff, fourierCoeff, ← integral_const_mul,
    ← integral_add_right_eq_self
      (fun θ : UnitAddCircle ↦ fourier k (ω : UnitAddCircle) * (fourier (-k) θ • φ θ))
      (ω : UnitAddCircle)]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [Function.comp_apply, circleRot_apply, smul_eq_mul]
  have hchar : fourier k (ω : UnitAddCircle) * fourier (-k) (θ + (ω : UnitAddCircle)) =
      fourier (-k) θ := by
    rw [show fourier (-k) (θ + (ω : UnitAddCircle)) =
        fourier (-k) θ * fourier (-k) (ω : UnitAddCircle) by
      rw [← TauCeti.fourierAddChar_apply, AddChar.map_add_eq_mul,
        TauCeti.fourierAddChar_apply, TauCeti.fourierAddChar_apply]]
    calc fourier k (ω : UnitAddCircle) * (fourier (-k) θ * fourier (-k) (ω : UnitAddCircle))
        = fourier (-k) θ * (fourier (-k) (ω : UnitAddCircle) * fourier k (ω : UnitAddCircle)) := by
          ring
      _ = fourier (-k) θ := by rw [TauCeti.fourier_neg_mul_fourier, mul_one]
  calc fourier (-k) θ * φ (θ + (ω : UnitAddCircle))
      = (fourier k (ω : UnitAddCircle) * fourier (-k) (θ + (ω : UnitAddCircle))) *
          φ (θ + (ω : UnitAddCircle)) := by rw [hchar]
    _ = fourier k (ω : UnitAddCircle) *
          (fourier (-k) (θ + (ω : UnitAddCircle)) * φ (θ + (ω : UnitAddCircle))) := by ring

/-- Combined integrability and Fourier rotation multiplier law for integrable functions on
`UnitAddCircle`. -/
theorem integrable_and_fourierCoeff_comp_circleRot {φ : UnitAddCircle → ℂ} (hφ : Integrable φ)
    (ω : ℝ) :
    Integrable (φ ∘ circleRot ω) ∧
      ∀ k : ℤ, fourierCoeff (φ ∘ circleRot ω) k =
        Complex.exp (2 * Real.pi * Complex.I * k * ω) * fourierCoeff φ k :=
  ⟨integrable_comp_circleRot hφ ω, fourierCoeff_comp_circleRot φ ω⟩

end RotationMultiplier

/-! ### 3. Neutral cohomological equation $\phi \circ T_\omega - \phi = \eta$ -/

section NeutralCohomology

private lemma fourierCoeff_sub_unit {f g : UnitAddCircle → ℂ} (hf : Integrable f)
    (hg : Integrable g) (k : ℤ) :
    fourierCoeff (fun θ ↦ f θ - g θ) k = fourierCoeff f k - fourierCoeff g k := by
  have hf' : Integrable f AddCircle.haarAddCircle := integrable_haarAddCircle_iff.2 hf
  have hg' : Integrable g AddCircle.haarAddCircle := integrable_haarAddCircle_iff.2 hg
  have hsub : (fun θ ↦ f θ - g θ) = f + (-1 : ℂ) • g := by ext θ; simp [sub_eq_add_neg]
  rw [hsub, congrFun (fourierCoeff.add hf' (hg'.smul (-1 : ℂ))) k, Pi.add_apply,
    fourierCoeff.const_smul, neg_one_smul, sub_eq_add_neg]

private lemma circleRot_sub_mul_eq_of_fourierCoeff {φ η : UnitAddCircle → ℂ} {ω : ℝ} {lam : ℂ}
    (hφ : IsSmoothCircleFun φ) (hη : IsSmoothCircleFun η)
    (hfc : ∀ k : ℤ, (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam) * fourierCoeff φ k =
      fourierCoeff η k) :
    ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ := by
  let R : UnitAddCircle → ℂ := fun θ ↦ φ (circleRot ω θ) - lam * φ θ - η θ
  let RF : C(UnitAddCircle, ℂ) :=
    ⟨R, ((hφ.comp_circleRot ω).sub (hφ.const_mul lam) |>.sub hη).continuous⟩
  have hRF : RF = 0 := by
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero RF fun k ↦ ?_
    have h1 : Integrable (φ ∘ circleRot ω) := integrable_comp_circleRot hφ.integrable ω
    have h2 : Integrable (fun θ ↦ lam * φ θ) := hφ.integrable.smul lam
    have h12 : Integrable (fun θ ↦ (φ ∘ circleRot ω) θ - lam * φ θ) := h1.sub h2
    change fourierCoeff (fun θ ↦ (fun θ' ↦ (φ ∘ circleRot ω) θ' - lam * φ θ') θ - η θ) k = 0
    rw [fourierCoeff_sub_unit h12 hη.integrable k,
      fourierCoeff_sub_unit h1 h2 k, fourierCoeff_comp_circleRot, fourierCoeff.const_mul]
    linear_combination hfc k
  intro θ
  exact sub_eq_zero.mp (DFunLike.congr_fun hRF θ)

/-- If $\phi \in L^1(\mathbb{T})$ satisfies $\phi(T_\omega \theta) - \phi(\theta) = \eta(\theta)$
everywhere on `UnitAddCircle`, then $\eta$ is integrable. -/
theorem integrable_of_circleRot_sub_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ} (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ) : Integrable η := by
  rw [show η = fun θ ↦ (φ ∘ circleRot ω) θ - φ θ from funext fun θ ↦ (hcoh θ).symm]
  exact (integrable_comp_circleRot hφ ω).sub hφ

/-- Every integrable solution $\phi$ of $\phi \circ T_\omega - \phi = \eta$ satisfies the Fourier
multiplier relation $(e^{2\pi\mathrm{i} k \omega} - 1)\,\widehat{\phi}_k = \widehat{\eta}_k$ for
all $k \in \mathbb{Z}$. -/
theorem fourierCoeff_of_circleRot_sub_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ} (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ) (k : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1) * fourierCoeff φ k =
      fourierCoeff η k := by
  rw [show η = fun θ ↦ (φ ∘ circleRot ω) θ - φ θ from funext fun θ ↦ (hcoh θ).symm,
    fourierCoeff_sub_unit (integrable_comp_circleRot hφ ω) hφ k, fourierCoeff_comp_circleRot]
  ring

/-- Zero-mean obstruction: if $\phi \circ T_\omega - \phi = \eta$ admits an integrable solution
$\phi$, then $\widehat{\eta}_0 = 0$. -/
theorem fourierCoeff_zero_eq_zero_of_circleRot_sub_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ}
    (hφ : Integrable φ) (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ) :
    fourierCoeff η 0 = 0 := by
  simpa using (fourierCoeff_of_circleRot_sub_eq hφ hcoh 0).symm

/-- Necessary conditions for an integrable solution of $\phi \circ T_\omega - \phi = \eta$:
$\eta$ is integrable, $\widehat{\eta}_0 = 0$, and
$(e^{2\pi\mathrm{i} k \omega} - 1)\,\widehat{\phi}_k = \widehat{\eta}_k$ for all
$k \in \mathbb{Z}$. -/
theorem neutral_cohomological_necessary {φ η : UnitAddCircle → ℂ} {ω : ℝ} (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ) :
    Integrable η ∧ fourierCoeff η 0 = 0 ∧
      ∀ k : ℤ, (Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1) * fourierCoeff φ k =
        fourierCoeff η k :=
  ⟨integrable_of_circleRot_sub_eq hφ hcoh,
    fourierCoeff_zero_eq_zero_of_circleRot_sub_eq hφ hcoh,
    fourierCoeff_of_circleRot_sub_eq hφ hcoh⟩

/-- When $\omega \in \mathbb{R}$ is irrational, $e^{2\pi\mathrm{i} k \omega} \neq 1$ for every
nonzero integer $k \in \mathbb{Z} \setminus \{0\}$. -/
theorem exp_two_pi_I_mul_ne_one_of_irrational {ω : ℝ} (hω : Irrational ω) {k : ℤ} (hk : k ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * k * ω) ≠ 1 := by
  intro hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  have hkeq : (((k : ℝ) * ω : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) * ω : ℝ) : ℂ)
        = 2 * Real.pi * Complex.I * k * ω := by push_cast; ring
      _ = n * (2 * Real.pi * Complex.I) := hn
      _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℝ) : ℂ) := by push_cast; ring
  exact (hω.intCast_mul hk).ne_int n (by exact_mod_cast Complex.ofReal_inj.mp hkeq)

/-- For irrational $\omega$, every nonzero Fourier coefficient of an integrable solution $\phi$ of
$\phi \circ T_\omega - \phi = \eta$ is given by
$\widehat{\phi}_k = \widehat{\eta}_k / (e^{2\pi\mathrm{i} k \omega} - 1)$. -/
theorem fourierCoeff_eq_div_of_circleRot_sub_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ}
    (hω : Irrational ω) (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff φ k =
      fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1) := by
  refine eq_div_of_mul_eq (sub_ne_zero.mpr (exp_two_pi_I_mul_ne_one_of_irrational hω hk)) ?_
  rw [mul_comm]; exact fourierCoeff_of_circleRot_sub_eq hφ hcoh k

/-- For irrational $\omega$, any two continuous solutions $\phi_1, \phi_2$ of
$\phi \circ T_\omega - \phi = \eta$ on `UnitAddCircle` differ by an additive constant. -/
theorem exists_const_sub_eq_of_continuous_circleRot_sub_eq {φ₁ φ₂ η : UnitAddCircle → ℂ} {ω : ℝ}
    (hω : Irrational ω) (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hcoh₁ : ∀ θ : UnitAddCircle, φ₁ (circleRot ω θ) - φ₁ θ = η θ)
    (hcoh₂ : ∀ θ : UnitAddCircle, φ₂ (circleRot ω θ) - φ₂ θ = η θ) :
    ∃ c : ℂ, ∀ θ : UnitAddCircle, φ₁ θ - φ₂ θ = c := by
  let ψ : UnitAddCircle → ℂ := fun θ ↦ φ₁ θ - φ₂ θ
  have hψ_cont : Continuous ψ := hφ₁.sub hφ₂
  have hψ_int : Integrable ψ := hψ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hψ_coh : ∀ θ : UnitAddCircle, ψ (circleRot ω θ) - ψ θ = 0 := fun θ ↦ by
    dsimp only [ψ]; linear_combination hcoh₁ θ - hcoh₂ θ
  set c : ℂ := fourierCoeff ψ 0
  let F : C(UnitAddCircle, ℂ) := ⟨fun θ ↦ ψ θ - c, hψ_cont.sub continuous_const⟩
  have hF_zero : F = 0 := by
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun k ↦ ?_
    change fourierCoeff (fun θ ↦ ψ θ - c) k = 0
    rw [fourierCoeff_sub_unit hψ_int (integrable_const c) k,
      congrFun (fourierCoeff_const (T := (1 : ℝ)) c) k]
    by_cases hk : k = 0
    · subst hk; simp [c]
    · rw [fourierCoeff_eq_div_of_circleRot_sub_eq hω hψ_int hψ_coh hk,
        show fourierCoeff (fun _ : UnitAddCircle ↦ (0 : ℂ)) k = 0 by simp [fourierCoeff_const],
        zero_div, Pi.single_eq_of_ne hk, sub_zero]
  exact ⟨c, fun θ ↦ sub_eq_zero.mp (DFunLike.congr_fun hF_zero θ)⟩

/-- For irrational $\omega$, continuous zero-mean solutions of $\phi \circ T_\omega - \phi = \eta$
are unique. -/
theorem eq_of_continuous_zeroMean_circleRot_sub_eq {φ₁ φ₂ η : UnitAddCircle → ℂ} {ω : ℝ}
    (hω : Irrational ω) (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hm₁ : fourierCoeff φ₁ 0 = 0) (hm₂ : fourierCoeff φ₂ 0 = 0)
    (hcoh₁ : ∀ θ : UnitAddCircle, φ₁ (circleRot ω θ) - φ₁ θ = η θ)
    (hcoh₂ : ∀ θ : UnitAddCircle, φ₂ (circleRot ω θ) - φ₂ θ = η θ) : φ₁ = φ₂ := by
  obtain ⟨c, hc⟩ := exists_const_sub_eq_of_continuous_circleRot_sub_eq hω hφ₁ hφ₂ hcoh₁ hcoh₂
  have h₁ : Integrable φ₁ := hφ₁.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable φ₂ := hφ₂.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hc0 : c = 0 := by
    have hfc : fourierCoeff (fun θ ↦ φ₁ θ - φ₂ θ) 0 = fourierCoeff (fun _ ↦ c) 0 :=
      congrArg (fourierCoeff · 0) (funext hc)
    rw [fourierCoeff_sub_unit h₁ h₂ 0, hm₁, hm₂, sub_zero,
      congrFun (fourierCoeff_const (T := (1 : ℝ)) c) 0, Pi.single_eq_same] at hfc
    exact hfc.symm
  ext θ; exact sub_eq_zero.mp ((hc θ).trans hc0)

/-- Any real number $\omega$ satisfying $\nu / |k|^\tau \le |\omega k - q|$ for all
$k \in \mathbb{Z} \setminus \{0\}$ and $q \in \mathbb{Z}$ (with $\nu > 0$) is irrational. -/
theorem irrational_of_diophantine_circle {ω ν τ : ℝ} (hν : 0 < ν)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|) : Irrational ω := by
  rw [irrational_iff_ne_rational]
  intro p q hq hω
  have hpos : 0 < ν / |(q : ℝ)| ^ τ :=
    div_pos hν (Real.rpow_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hq)) τ)
  have hle := hdioph q hq p
  have hzero : ω * (q : ℝ) - (p : ℝ) = 0 := by
    rw [hω]; field_simp [Int.cast_ne_zero.mpr hq]; ring
  rw [hzero, abs_zero] at hle; linarith

/-- Quantitative small-divisor lower bound $4\nu / |k|^\tau \le \|e^{2\pi\mathrm{i} k \omega} - 1\|$
for Diophantine rotations on `UnitAddCircle`. -/
theorem four_mul_div_rpow_le_norm_exp_sub_one_of_diophantine {ω ν τ : ℝ}
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|) {k : ℤ} (hk : k ≠ 0) :
    4 * ν / |(k : ℝ)| ^ τ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1‖ := by
  have h1 := hdioph k hk (round (ω * k))
  have h2 := PaperLib.Dynamics.four_mul_abs_sub_round_le_norm_exp_sub_one (ω * k)
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((ω * k : ℝ) : ℂ)) =
      2 * Real.pi * Complex.I * k * ω by push_cast; ring] at h2
  linarith [show 4 * ν / |(k : ℝ)| ^ τ = 4 * (ν / |(k : ℝ)| ^ τ) by ring]

/-- Explicit Diophantine witness on `UnitAddCircle`: the quadratic irrational $\omega = \sqrt{2}$
satisfies $(1 / 4) / |k|^1 \le |\sqrt{2}\,k - q|$ for all $k \in \mathbb{Z} \setminus \{0\}$ and
$q \in \mathbb{Z}$. -/
theorem sqrt_two_diophantine_circle (k : ℤ) (hk : k ≠ 0) (q : ℤ) :
    (1 / 4 : ℝ) / |(k : ℝ)| ^ (1 : ℝ) ≤ |Real.sqrt 2 * k - q| := by
  rw [Real.rpow_one]
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  by_cases hfar : (1 / 2 : ℝ) ≤ |Real.sqrt 2 * k - q|
  · have hle : (1 / 4 : ℝ) / |(k : ℝ)| ≤ 1 / 4 := div_le_self (by norm_num) hk1
    linarith
  · push Not at hfar
    have hnz : (2 * k ^ 2 - q ^ 2 : ℤ) ≠ 0 := by
      intro hz
      have hsq : (Real.sqrt 2 * k) ^ 2 = (q : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        have hzR : (2 * (k : ℝ) ^ 2 - (q : ℝ) ^ 2) = 0 := by exact_mod_cast hz
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · exact (irrational_sqrt_two.intCast_mul hk).ne_int q (by linarith)
      · exact (irrational_sqrt_two.intCast_mul hk).ne_int (-q) (by push_cast; linarith)
    have hprod_ge : (1 : ℝ) ≤ |Real.sqrt 2 * k - q| * |Real.sqrt 2 * k + q| := by
      rw [← abs_mul, show (Real.sqrt 2 * k - q) * (Real.sqrt 2 * k + q) =
          ((2 * k ^ 2 - q ^ 2 : ℤ) : ℝ) by
        push_cast; calc (Real.sqrt 2 * k - q) * (Real.sqrt 2 * k + q)
            = (Real.sqrt 2) ^ 2 * (k : ℝ) ^ 2 - (q : ℝ) ^ 2 := by ring
          _ = 2 * (k : ℝ) ^ 2 - (q : ℝ) ^ 2 := by rw [Real.sq_sqrt zero_le_two]]
      exact_mod_cast Int.one_le_abs hnz
    have hsqrt_le : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have hsum_le : |Real.sqrt 2 * k + q| ≤ 4 * |(k : ℝ)| := by
      have htri : |Real.sqrt 2 * k + q| ≤
          |2 * Real.sqrt 2 * k| + |Real.sqrt 2 * k - q| := by
        have := abs_sub (2 * Real.sqrt 2 * k) (Real.sqrt 2 * k - q)
        rwa [show 2 * Real.sqrt 2 * k - (Real.sqrt 2 * k - q) = Real.sqrt 2 * k + q by ring]
          at this
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
        abs_of_nonneg (Real.sqrt_nonneg 2)] at htri
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (Real.sqrt 2 * k - q)]

/-- Zero-mean Fourier coefficient sequence for $\phi \circ T_\omega - \phi = \eta$, given by $0$ at
$k = 0$ and $\widehat{\eta}_k / (e^{2\pi\mathrm{i} k \omega} - 1)$ for $k \neq 0$. -/
@[expose]
noncomputable def neutralFourierCoeff (ω : ℝ) (η : UnitAddCircle → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 0 else fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1)

@[simp, grind =]
lemma neutralFourierCoeff_zero (ω : ℝ) (η : UnitAddCircle → ℂ) :
    neutralFourierCoeff ω η 0 = 0 := by simp [neutralFourierCoeff]

/-- Formula for `PaperLib.Dynamics.neutralFourierCoeff` at nonzero frequency $k \neq 0$. -/
lemma neutralFourierCoeff_of_ne_zero (ω : ℝ) (η : UnitAddCircle → ℂ) {k : ℤ} (hk : k ≠ 0) :
    neutralFourierCoeff ω η k =
      fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1) := by
  simp [neutralFourierCoeff, hk]

/-- Zero-mean Fourier series candidate solution
$\phi(\theta) = \sum_{k \in \mathbb{Z}} c_k\,e_k(\theta)$ for
$\phi \circ T_\omega - \phi = \eta$. -/
@[expose]
noncomputable def neutralCircleSol (ω : ℝ) (η : UnitAddCircle → ℂ) (θ : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, neutralFourierCoeff ω η k * fourier k θ

/-- Evaluation formula for `PaperLib.Dynamics.neutralCircleSol`. -/
@[grind =]
lemma neutralCircleSol_apply (ω : ℝ) (η : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    neutralCircleSol ω η θ = ∑' k : ℤ, neutralFourierCoeff ω η k * fourier k θ := rfl

private lemma neutralFourierCoeff_rapid_decay {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) (m : ℕ) :
    ∃ C : ℝ, ∀ k : ℤ, |(k : ℝ)| ^ m * ‖neutralFourierCoeff ω η k‖ ≤ C := by
  obtain ⟨B, hB0, hB⟩ := exists_one_add_abs_pow_mul_norm_fourierCoeff_le hη (m + Nat.ceil τ)
  refine ⟨(4 * ν)⁻¹ * B, fun k ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; rw [neutralFourierCoeff_zero, norm_zero, mul_zero]; positivity
  · rw [neutralFourierCoeff_of_ne_zero ω η hk, norm_div]
    have hlow := four_mul_div_rpow_le_norm_exp_sub_one_of_diophantine hdioph hk
    have hk_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    have hrpow_pos : 0 < |(k : ℝ)| ^ τ := Real.rpow_pos_of_pos hk_pos τ
    have hdiv_le : ‖fourierCoeff η k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1‖ ≤
        (4 * ν)⁻¹ * (1 + |(k : ℝ)|) ^ (Nat.ceil τ) * ‖fourierCoeff η k‖ := by
      have h1 := div_le_div_of_nonneg_left (norm_nonneg (fourierCoeff η k))
        (div_pos (by positivity : 0 < 4 * ν) hrpow_pos) hlow
      rw [show ‖fourierCoeff η k‖ / (4 * ν / |(k : ℝ)| ^ τ) =
          (4 * ν)⁻¹ * |(k : ℝ)| ^ τ * ‖fourierCoeff η k‖ by
        field_simp [hν.ne', hrpow_pos.ne']] at h1
      have h2 : |(k : ℝ)| ^ τ ≤ (1 + |(k : ℝ)|) ^ τ :=
        Real.rpow_le_rpow hk_pos.le (by linarith) (by linarith [hτ])
      have h3 : (1 + |(k : ℝ)|) ^ τ ≤ (1 + |(k : ℝ)|) ^ (Nat.ceil τ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil τ)
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)) (norm_nonneg _))
    have hpow_le : |(k : ℝ)| ^ m ≤ (1 + |(k : ℝ)|) ^ m :=
      pow_le_pow_left₀ hk_pos.le (by linarith) m
    calc |(k : ℝ)| ^ m * (‖fourierCoeff η k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - 1‖)
        ≤ (1 + |(k : ℝ)|) ^ m *
            ((4 * ν)⁻¹ * (1 + |(k : ℝ)|) ^ (Nat.ceil τ) * ‖fourierCoeff η k‖) :=
          mul_le_mul hpow_le hdiv_le (by positivity) (by positivity)
      _ = (4 * ν)⁻¹ * ((1 + |(k : ℝ)|) ^ (m + Nat.ceil τ) * ‖fourierCoeff η k‖) := by
          rw [pow_add]; ring
      _ ≤ (4 * ν)⁻¹ * B := mul_le_mul_of_nonneg_left (hB k) (by positivity)

/-- Under the Diophantine hypothesis $\nu / |k|^\tau \le |\omega k - q|$ ($\nu > 0$, $\tau \ge 1$)
and smoothness of $\eta$, `neutralFourierCoeff ω η` is absolutely summable. -/
theorem summable_norm_neutralFourierCoeff {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) : Summable fun k : ℤ ↦ ‖neutralFourierCoeff ω η k‖ :=
  (isSmoothCircleFun_tsum_fourier_of_bounded
    (neutralFourierCoeff_rapid_decay hν hτ hdioph hη)).1

/-- Under the Diophantine hypothesis and smoothness of $\eta$, `neutralCircleSol ω η` is smooth. -/
theorem isSmoothCircleFun_neutralCircleSol {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) : IsSmoothCircleFun (neutralCircleSol ω η) :=
  (isSmoothCircleFun_tsum_fourier_of_bounded
    (neutralFourierCoeff_rapid_decay hν hτ hdioph hη)).2

/-- Under the Diophantine hypothesis and smoothness of $\eta$, the Fourier coefficients of
`neutralCircleSol ω η` equal `neutralFourierCoeff ω η`. -/
theorem fourierCoeff_neutralCircleSol {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) (k : ℤ) :
    fourierCoeff (neutralCircleSol ω η) k = neutralFourierCoeff ω η k := by
  have hsum := summable_norm_neutralFourierCoeff hν hτ hdioph hη
  have heq : neutralCircleSol ω η =
      fun θ : UnitAddCircle ↦ ∑' m : ℤ, fourier m θ • neutralFourierCoeff ω η m := by
    ext θ; simp only [neutralCircleSol_apply, smul_eq_mul, mul_comm]
  rw [heq]; exact congrFun (fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) hsum) k

/-- Under the Diophantine hypothesis and smoothness of $\eta$, `neutralCircleSol ω η` has zero mean
and solves $\phi(T_\omega\theta) - \phi(\theta) = \eta(\theta)$ whenever $\widehat{\eta}_0 = 0$. -/
theorem neutralCircleSol_circleRot_sub {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) (hη0 : fourierCoeff η 0 = 0) :
    fourierCoeff (neutralCircleSol ω η) 0 = 0 ∧
      ∀ θ : UnitAddCircle,
        neutralCircleSol ω η (circleRot ω θ) - neutralCircleSol ω η θ = η θ := by
  have hφ_sm := isSmoothCircleFun_neutralCircleSol hν hτ hdioph hη
  have hω := irrational_of_diophantine_circle hν hdioph
  refine ⟨by rw [fourierCoeff_neutralCircleSol hν hτ hdioph hη 0, neutralFourierCoeff_zero],
    fun θ ↦ ?_⟩
  simpa using circleRot_sub_mul_eq_of_fourierCoeff (lam := 1) hφ_sm hη (fun k ↦ by
    rw [fourierCoeff_neutralCircleSol hν hτ hdioph hη k]
    by_cases hk : k = 0
    · subst hk; simp [hη0]
    · rw [neutralFourierCoeff_of_ne_zero ω η hk]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr (exp_two_pi_I_mul_ne_one_of_irrational hω hk))) θ

/-- **Diophantine neutral cohomological solvability and uniqueness on `UnitAddCircle`**: if
$\omega$ satisfies $\nu / |k|^\tau \le |\omega k - q|$ for all $k \in \mathbb{Z} \setminus \{0\}$
and $q \in \mathbb{Z}$ ($\nu > 0$, $\tau \ge 1$), and $\eta \in C^\infty(\mathbb{T}, \mathbb{C})$
has zero mean $\widehat{\eta}_0 = 0$, then there exists a unique zero-mean smooth function
$\phi \in C^\infty(\mathbb{T}, \mathbb{C})$ solving
$\phi(T_\omega\theta) - \phi(\theta) = \eta(\theta)$ for all $\theta \in \mathbb{T}$. -/
theorem existsUnique_smooth_zeroMean_circleRot_sub_eq {ω ν τ : ℝ} {η : UnitAddCircle → ℂ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hη : IsSmoothCircleFun η) (hη0 : fourierCoeff η 0 = 0) :
    ∃! φ : UnitAddCircle → ℂ,
      IsSmoothCircleFun φ ∧ fourierCoeff φ 0 = 0 ∧
        ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ := by
  have hω := irrational_of_diophantine_circle hν hdioph
  have hφ_sm := isSmoothCircleFun_neutralCircleSol hν hτ hdioph hη
  obtain ⟨hφ0, hcoh⟩ := neutralCircleSol_circleRot_sub hν hτ hdioph hη hη0
  exact ⟨neutralCircleSol ω η, ⟨hφ_sm, hφ0, hcoh⟩, fun ψ ⟨hψ_sm, hψ0, hψ_coh⟩ ↦
    eq_of_continuous_zeroMean_circleRot_sub_eq hω hψ_sm.continuous hφ_sm.continuous
      hψ0 hφ0 hψ_coh hcoh⟩

private lemma fourierCoeff_zero_ofReal_re {φ : UnitAddCircle → ℂ} (hφ : Integrable φ) :
    fourierCoeff (fun θ ↦ ((φ θ).re : ℂ)) 0 = ((fourierCoeff φ 0).re : ℂ) := by
  let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  have hφ' : Integrable φ AddCircle.haarAddCircle := integrable_haarAddCircle_iff.2 hφ
  calc fourierCoeff (fun θ ↦ ((φ θ).re : ℂ)) 0
      = ∫ θ : UnitAddCircle, L (φ θ) ∂AddCircle.haarAddCircle := by simp [fourierCoeff, L]
    _ = L (∫ θ : UnitAddCircle, φ θ ∂AddCircle.haarAddCircle) := L.integral_comp_comm hφ'
    _ = ((fourierCoeff φ 0).re : ℂ) := by simp [fourierCoeff, L]

/-- Real-valued preservation for the neutral cohomological equation: if $\phi$ is a zero-mean
smooth solution of $\phi \circ T_\omega - \phi = \eta$ and $\mathrm{Im}\,\eta = 0$ everywhere,
then $\theta \mapsto (\mathrm{Re}\,\phi(\theta) : \mathbb{C})$ is a smooth, real-valued, zero-mean
solution of the same equation. -/
theorem isSmoothCircleFun_re_of_circleRot_sub_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ}
    (hφ : IsSmoothCircleFun φ) (hφ0 : fourierCoeff φ 0 = 0)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - φ θ = η θ)
    (hη_real : ∀ θ : UnitAddCircle, (η θ).im = 0) :
    IsSmoothCircleFun (fun θ ↦ ((φ θ).re : ℂ)) ∧
      (∀ θ : UnitAddCircle, (((φ θ).re : ℂ)).im = 0) ∧
      fourierCoeff (fun θ ↦ ((φ θ).re : ℂ)) 0 = 0 ∧
      ∀ θ : UnitAddCircle, ((φ (circleRot ω θ)).re : ℂ) - ((φ θ).re : ℂ) = η θ := by
  refine ⟨hφ.ofReal_re, fun _ ↦ Complex.ofReal_im _, ?_, fun θ ↦ ?_⟩
  · rw [fourierCoeff_zero_ofReal_re hφ.integrable, hφ0, Complex.zero_re, Complex.ofReal_zero]
  · rw [← Complex.ofReal_sub, ← Complex.sub_re, hcoh θ]
    exact Complex.ext rfl (hη_real θ).symm

end NeutralCohomology

/-! ### 4. Twisted cohomological equation $\phi \circ T_\omega - \lambda\,\phi = \eta$ -/

section TwistedCohomology

/-- If $\phi \in L^1(\mathbb{T})$ satisfies
$\phi(T_\omega\theta) - \lambda\,\phi(\theta) = \eta(\theta)$ everywhere on `UnitAddCircle`, then
$\eta$ is integrable. -/
theorem integrable_of_circleRot_sub_mul_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ} {lam : ℂ}
    (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) : Integrable η := by
  rw [show η = fun θ ↦ (φ ∘ circleRot ω) θ - (lam • φ) θ from funext fun θ ↦ (hcoh θ).symm]
  exact (integrable_comp_circleRot hφ ω).sub (hφ.smul lam)

/-- Every integrable solution $\phi$ of $\phi \circ T_\omega - \lambda\,\phi = \eta$ satisfies
$(e^{2\pi\mathrm{i} k \omega} - \lambda)\,\widehat{\phi}_k = \widehat{\eta}_k$ for all
$k \in \mathbb{Z}$. -/
theorem fourierCoeff_of_circleRot_sub_mul_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ} {lam : ℂ}
    (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) (k : ℤ) :
    (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam) * fourierCoeff φ k =
      fourierCoeff η k := by
  rw [show η = fun θ ↦ (φ ∘ circleRot ω) θ - (lam • φ) θ from funext fun θ ↦ (hcoh θ).symm,
    fourierCoeff_sub_unit (integrable_comp_circleRot hφ ω) (hφ.smul lam) k,
    fourierCoeff_comp_circleRot, fourierCoeff.const_smul, smul_eq_mul]
  ring

/-- Whenever $e^{2\pi\mathrm{i} k \omega} \neq \lambda$ for all $k \in \mathbb{Z}$, the Fourier
coefficients of any integrable solution $\phi$ of $\phi \circ T_\omega - \lambda\,\phi = \eta$ are
uniquely given by
$\widehat{\phi}_k = \widehat{\eta}_k / (e^{2\pi\mathrm{i} k \omega} - \lambda)$. -/
theorem fourierCoeff_eq_div_of_circleRot_sub_mul_eq {φ η : UnitAddCircle → ℂ} {ω : ℝ} {lam : ℂ}
    (hnonres : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ω) ≠ lam)
    (hφ : Integrable φ)
    (hcoh : ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) (k : ℤ) :
    fourierCoeff φ k =
      fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam) := by
  refine eq_div_of_mul_eq (sub_ne_zero.mpr (hnonres k)) ?_
  rw [mul_comm]; exact fourierCoeff_of_circleRot_sub_mul_eq hφ hcoh k

/-- Whenever $e^{2\pi\mathrm{i} k \omega} \neq \lambda$ for all $k \in \mathbb{Z}$, continuous
solutions of $\phi \circ T_\omega - \lambda\,\phi = \eta$ on `UnitAddCircle` are unique. -/
theorem eq_of_continuous_circleRot_sub_mul_eq {φ₁ φ₂ η : UnitAddCircle → ℂ} {ω : ℝ} {lam : ℂ}
    (hnonres : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ω) ≠ lam)
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hcoh₁ : ∀ θ : UnitAddCircle, φ₁ (circleRot ω θ) - lam * φ₁ θ = η θ)
    (hcoh₂ : ∀ θ : UnitAddCircle, φ₂ (circleRot ω θ) - lam * φ₂ θ = η θ) : φ₁ = φ₂ := by
  have h₁ : Integrable φ₁ := hφ₁.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable φ₂ := hφ₂.integrable_of_hasCompactSupport (.of_compactSpace _)
  let F : C(UnitAddCircle, ℂ) := ⟨fun θ ↦ φ₁ θ - φ₂ θ, hφ₁.sub hφ₂⟩
  have hF : F = 0 := by
    refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F fun k ↦ ?_
    change fourierCoeff (fun θ ↦ φ₁ θ - φ₂ θ) k = 0
    rw [fourierCoeff_sub_unit h₁ h₂ k,
      fourierCoeff_eq_div_of_circleRot_sub_mul_eq hnonres h₁ hcoh₁ k,
      fourierCoeff_eq_div_of_circleRot_sub_mul_eq hnonres h₂ hcoh₂ k, sub_self]
  ext θ; exact sub_eq_zero.mp (DFunLike.congr_fun hF θ)

/-- Fourier coefficient sequence $\widehat{\eta}_k / (e^{2\pi\mathrm{i} k \omega} - \lambda)$ for
the twisted cohomological equation $\phi \circ T_\omega - \lambda\,\phi = \eta$. -/
@[expose]
noncomputable def twistedFourierCoeff (ω : ℝ) (lam : ℂ) (η : UnitAddCircle → ℂ) (k : ℤ) : ℂ :=
  fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam)

/-- Evaluation formula for `PaperLib.Dynamics.twistedFourierCoeff`. -/
@[grind =]
lemma twistedFourierCoeff_apply (ω : ℝ) (lam : ℂ) (η : UnitAddCircle → ℂ) (k : ℤ) :
    twistedFourierCoeff ω lam η k =
      fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam) := rfl

/-- Fourier series candidate solution
$\phi(\theta) = \sum_{k \in \mathbb{Z}}
  (\widehat{\eta}_k / (e^{2\pi\mathrm{i} k \omega} - \lambda))\,e_k(\theta)$
for $\phi \circ T_\omega - \lambda\,\phi = \eta$. -/
@[expose]
noncomputable def twistedCircleSol (ω : ℝ) (lam : ℂ) (η : UnitAddCircle → ℂ)
    (θ : UnitAddCircle) : ℂ :=
  ∑' k : ℤ, twistedFourierCoeff ω lam η k * fourier k θ

/-- Evaluation formula for `PaperLib.Dynamics.twistedCircleSol`. -/
@[grind =]
lemma twistedCircleSol_apply (ω : ℝ) (lam : ℂ) (η : UnitAddCircle → ℂ) (θ : UnitAddCircle) :
    twistedCircleSol ω lam η θ = ∑' k : ℤ, twistedFourierCoeff ω lam η k * fourier k θ := rfl

private lemma twistedFourierCoeff_rapid_decay {ω δ : ℝ} {lam : ℂ} {η : UnitAddCircle → ℂ}
    (hδ : 0 < δ)
    (hgap : ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖)
    (hη : IsSmoothCircleFun η) (m : ℕ) :
    ∃ C : ℝ, ∀ k : ℤ, |(k : ℝ)| ^ m * ‖twistedFourierCoeff ω lam η k‖ ≤ C := by
  obtain ⟨B, _, hB⟩ := exists_one_add_abs_pow_mul_norm_fourierCoeff_le hη m
  refine ⟨δ⁻¹ * B, fun k ↦ ?_⟩
  rw [twistedFourierCoeff_apply, norm_div]
  have hdiv : ‖fourierCoeff η k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖ ≤
      δ⁻¹ * ‖fourierCoeff η k‖ := by
    rw [inv_mul_eq_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hgap k)
  have hpow : |(k : ℝ)| ^ m ≤ (1 + |(k : ℝ)|) ^ m :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith) m
  calc |(k : ℝ)| ^ m * (‖fourierCoeff η k‖ / ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖)
      ≤ |(k : ℝ)| ^ m * (δ⁻¹ * ‖fourierCoeff η k‖) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = δ⁻¹ * (|(k : ℝ)| ^ m * ‖fourierCoeff η k‖) := by ring
    _ ≤ δ⁻¹ * ((1 + |(k : ℝ)|) ^ m * ‖fourierCoeff η k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (inv_nonneg.2 hδ.le)
    _ ≤ δ⁻¹ * B := mul_le_mul_of_nonneg_left (hB k) (inv_nonneg.2 hδ.le)

/-- Under a uniform spectral gap $\delta \le \|e^{2\pi\mathrm{i} k \omega} - \lambda\|$
($\delta > 0$) and smoothness of $\eta$, `twistedFourierCoeff ω lam η` is absolutely summable and
$\sum_{k \in \mathbb{Z}} \frac{\widehat{\eta}_k}{e^{2\pi\mathrm{i} k \omega} - \lambda} e_k(\theta)$
is summable at every $\theta \in \mathbb{T}$. -/
theorem summable_norm_twistedFourierCoeff {ω : ℝ} {lam : ℂ} {η : UnitAddCircle → ℂ}
    (hgap : ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖)
    (hη : IsSmoothCircleFun η) :
    (Summable fun k : ℤ ↦ ‖twistedFourierCoeff ω lam η k‖) ∧
      ∀ θ : UnitAddCircle,
        Summable fun k : ℤ ↦
          (fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam)) *
            fourier k θ := by
  obtain ⟨δ, hδ, hδ_le⟩ := hgap
  have hnorm := (isSmoothCircleFun_tsum_fourier_of_bounded
    (twistedFourierCoeff_rapid_decay hδ hδ_le hη)).1
  refine ⟨hnorm, fun θ ↦ Summable.of_norm (hnorm.congr fun k ↦ ?_)⟩
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one, twistedFourierCoeff_apply]

/-- Under a uniform spectral gap and smoothness of $\eta$, `twistedCircleSol ω lam η` is smooth and
solves $\phi(T_\omega\theta) - \lambda\,\phi(\theta) = \eta(\theta)$ for all
$\theta \in \mathbb{T}$. -/
theorem twistedCircleSol_spec_of_spectralGap {ω : ℝ} {lam : ℂ} {η : UnitAddCircle → ℂ}
    (hgap : ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖)
    (hη : IsSmoothCircleFun η) :
    IsSmoothCircleFun (twistedCircleSol ω lam η) ∧
      ∀ θ : UnitAddCircle,
        twistedCircleSol ω lam η (circleRot ω θ) -
          lam * twistedCircleSol ω lam η θ = η θ := by
  obtain ⟨δ, hδ, hδ_le⟩ := hgap
  obtain ⟨hnorm, hφ_sm⟩ := isSmoothCircleFun_tsum_fourier_of_bounded
    (twistedFourierCoeff_rapid_decay hδ hδ_le hη)
  refine ⟨hφ_sm, circleRot_sub_mul_eq_of_fourierCoeff hφ_sm hη fun k ↦ ?_⟩
  have hfc : fourierCoeff (twistedCircleSol ω lam η) k = twistedFourierCoeff ω lam η k := by
    have heq : twistedCircleSol ω lam η =
        fun θ : UnitAddCircle ↦ ∑' m : ℤ, fourier m θ • twistedFourierCoeff ω lam η m := by
      ext θ; simp only [twistedCircleSol_apply, smul_eq_mul, mul_comm]
    rw [heq]; exact congrFun (fourierCoeff_tsum_fourier_smul (T := (1 : ℝ)) hnorm) k
  rw [hfc, twistedFourierCoeff_apply]
  refine mul_div_cancel₀ _ fun hz ↦ ?_
  have := hδ_le k; rw [hz, norm_zero] at this; linarith

/-- **Twisted cohomological solvability and uniqueness under uniform spectral gap**: if there
exists $\delta > 0$ with $\delta \le \|e^{2\pi\mathrm{i} k \omega} - \lambda\|$ for all
$k \in \mathbb{Z}$, then for every smooth $\eta \in C^\infty(\mathbb{T}, \mathbb{C})$ there exists
a unique smooth solution $\phi$ of $\phi \circ T_\omega - \lambda\,\phi = \eta$, given explicitly
by the convergent Fourier series `twistedCircleSol ω lam η`. -/
theorem existsUnique_smooth_circleRot_sub_mul_eq_of_spectralGap {ω : ℝ} {lam : ℂ}
    {η : UnitAddCircle → ℂ}
    (hgap : ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖)
    (hη : IsSmoothCircleFun η) :
    (∃! φ : UnitAddCircle → ℂ,
      IsSmoothCircleFun φ ∧
        ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) ∧
    (∀ φ : UnitAddCircle → ℂ, Continuous φ →
      (∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) →
      ∀ θ : UnitAddCircle,
        φ θ = ∑' k : ℤ,
          (fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam)) *
            fourier k θ) := by
  have hnonres : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ω) ≠ lam := fun k heq ↦ by
    obtain ⟨δ, hδ, hle⟩ := hgap
    have := hle k; rw [heq, sub_self, norm_zero] at this; linarith
  obtain ⟨hφ_sm, hcoh⟩ := twistedCircleSol_spec_of_spectralGap hgap hη
  have huniq : ∀ φ : UnitAddCircle → ℂ, Continuous φ →
      (∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) →
      φ = twistedCircleSol ω lam η := fun φ hφ_cont hφ_coh ↦
    eq_of_continuous_circleRot_sub_mul_eq hnonres hφ_cont hφ_sm.continuous hφ_coh hcoh
  refine ⟨⟨twistedCircleSol ω lam η, ⟨hφ_sm, hcoh⟩,
    fun φ ⟨hsm, hc⟩ ↦ huniq φ hsm.continuous hc⟩, fun φ hφ_cont hφ_coh θ ↦ ?_⟩
  rw [huniq φ hφ_cont hφ_coh, twistedCircleSol_apply]; rfl

/-- Reverse-triangle spectral gap bound
$|1 - \|\lambda\|| \le \|e^{2\pi\mathrm{i} k \omega} - \lambda\|$ for all $\omega \in \mathbb{R}$,
$\lambda \in \mathbb{C}$, and $k \in \mathbb{Z}$. -/
theorem abs_one_sub_norm_le_norm_exp_sub (ω : ℝ) (lam : ℂ) (k : ℤ) :
    |1 - ‖lam‖| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖ := by
  have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * k * ω)‖ = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * k * ω =
        ((2 * Real.pi * k * ω : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [← hunit]; exact abs_norm_sub_norm_le _ _

private lemma abs_one_sub_norm_pos_of_norm_ne_one {lam : ℂ} (hlam : ‖lam‖ ≠ 1) :
    0 < |1 - ‖lam‖| :=
  abs_pos.mpr (sub_ne_zero.mpr hlam.symm)

/-- **Hyperbolic twisted cohomological solvability ($\|\lambda\| \neq 1$)**: for any frequency
$\omega \in \mathbb{R}$, multiplier $\lambda \in \mathbb{C}$ with $\|\lambda\| \neq 1$, and smooth
$\eta \in C^\infty(\mathbb{T}, \mathbb{C})$, the twisted Fourier series converges absolutely to the
unique smooth (and unique continuous) solution $\phi$ of
$\phi \circ T_\omega - \lambda\,\phi = \eta$. -/
theorem existsUnique_smooth_circleRot_sub_mul_eq_of_norm_ne_one (ω : ℝ) {lam : ℂ}
    (hlam : ‖lam‖ ≠ 1) {η : UnitAddCircle → ℂ} (hη : IsSmoothCircleFun η) :
    (Summable fun k : ℤ ↦ ‖twistedFourierCoeff ω lam η k‖) ∧
      (∃! φ : UnitAddCircle → ℂ,
        IsSmoothCircleFun φ ∧
          ∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) ∧
      (∀ φ : UnitAddCircle → ℂ, Continuous φ →
        (∀ θ : UnitAddCircle, φ (circleRot ω θ) - lam * φ θ = η θ) →
        ∀ θ : UnitAddCircle,
          φ θ = ∑' k : ℤ,
            (fourierCoeff η k / (Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam)) *
              fourier k θ) := by
  have hgap : ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - lam‖ :=
    ⟨|1 - ‖lam‖|, abs_one_sub_norm_pos_of_norm_ne_one hlam, abs_one_sub_norm_le_norm_exp_sub ω lam⟩
  exact ⟨(summable_norm_twistedFourierCoeff hgap hη).1,
    existsUnique_smooth_circleRot_sub_mul_eq_of_spectralGap hgap hη⟩

/-- Real-valued specialization for the hyperbolic twisted cohomological equation: if
$\lambda \in \mathbb{R}$ satisfies $|\lambda| \neq 1$ and $\eta$ is smooth with
$\mathrm{Im}\,\eta = 0$ everywhere, then $\phi = \mathrm{twistedCircleSol}\,\omega\,\lambda\,\eta$
is real-valued ($\mathrm{Im}\,\phi = 0$), and
$\theta \mapsto (\mathrm{Re}\,\phi(\theta) : \mathbb{C})$ is the unique continuous solution. -/
theorem isSmoothCircleFun_re_of_circleRot_sub_real_mul_eq (ω : ℝ) {lam : ℝ}
    (hlam : |lam| ≠ 1) {η : UnitAddCircle → ℂ} (hη : IsSmoothCircleFun η)
    (hη_real : ∀ θ : UnitAddCircle, (η θ).im = 0) :
    let φ := twistedCircleSol ω (lam : ℂ) η
    IsSmoothCircleFun (fun θ ↦ ((φ θ).re : ℂ)) ∧
      (∀ θ : UnitAddCircle, (φ θ).im = 0) ∧
      (∀ θ : UnitAddCircle,
        ((φ (circleRot ω θ)).re : ℂ) - (lam : ℂ) * ((φ θ).re : ℂ) = η θ) ∧
      ∀ ψ : UnitAddCircle → ℂ, Continuous ψ →
        (∀ θ : UnitAddCircle, ψ (circleRot ω θ) - (lam : ℂ) * ψ θ = η θ) →
        ψ = fun θ ↦ ((φ θ).re : ℂ) := by
  have hlamC : ‖(lam : ℂ)‖ ≠ 1 := by simpa [Complex.norm_real] using hlam
  have hgap : ∃ δ > 0, ∀ k : ℤ, δ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * k * ω) - (lam : ℂ)‖ :=
    ⟨|1 - ‖(lam : ℂ)‖|, abs_one_sub_norm_pos_of_norm_ne_one hlamC,
      abs_one_sub_norm_le_norm_exp_sub ω (lam : ℂ)⟩
  obtain ⟨hφ_sm, hcoh⟩ := twistedCircleSol_spec_of_spectralGap hgap hη
  have hnonres : ∀ k : ℤ, Complex.exp (2 * Real.pi * Complex.I * k * ω) ≠ (lam : ℂ) :=
    fun k heq ↦ by
      have := abs_one_sub_norm_le_norm_exp_sub ω (lam : ℂ) k
      rw [heq, sub_self, norm_zero] at this
      linarith [abs_one_sub_norm_pos_of_norm_ne_one hlamC]
  let φ_re : UnitAddCircle → ℂ := fun θ ↦ ((twistedCircleSol ω (lam : ℂ) η θ).re : ℂ)
  have hre_coh : ∀ θ : UnitAddCircle, φ_re (circleRot ω θ) - (lam : ℂ) * φ_re θ = η θ := fun θ ↦ by
    dsimp only [φ_re]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub,
      show (twistedCircleSol ω (lam : ℂ) η (circleRot ω θ)).re -
          lam * (twistedCircleSol ω (lam : ℂ) η θ).re =
        (twistedCircleSol ω (lam : ℂ) η (circleRot ω θ) -
          (lam : ℂ) * twistedCircleSol ω (lam : ℂ) η θ).re by simp,
      hcoh θ]
    exact Complex.ext rfl (hη_real θ).symm
  have heq_re : twistedCircleSol ω (lam : ℂ) η = φ_re :=
    eq_of_continuous_circleRot_sub_mul_eq hnonres hφ_sm.continuous hφ_sm.ofReal_re.continuous
      hcoh hre_coh
  refine ⟨hφ_sm.ofReal_re, fun θ ↦ ?_, hre_coh, fun ψ hψ_cont hψ_coh ↦
    eq_of_continuous_circleRot_sub_mul_eq hnonres hψ_cont hφ_sm.ofReal_re.continuous hψ_coh hre_coh⟩
  rw [congrFun heq_re θ]; exact Complex.ofReal_im _

/-- The unit-modulus multiplier $\lambda = e^{2\pi\mathrm{i}\sqrt{2}}$ is not a root of unity:
$\lambda^m \neq 1$ for every integer $m \ge 1$. -/
theorem exp_two_pi_I_sqrt_two_pow_ne_one {m : ℕ} (hm : 1 ≤ m) :
    (Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2)) ^ m ≠ 1 := by
  rw [← Complex.exp_nat_mul, show (m : ℂ) * (2 * Real.pi * Complex.I * (Real.sqrt 2 : ℂ)) =
      2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (Real.sqrt 2 : ℂ) by push_cast; ring]
  exact exp_two_pi_I_mul_ne_one_of_irrational irrational_sqrt_two (by omega)

/-- For $\omega = \sqrt{2}$ and $\lambda = e^{2\pi\mathrm{i}\sqrt{2}}$, the smooth first harmonic
$\eta(\theta) = e_1(\theta)$ admits no integrable solution $\phi : \mathbb{T} \to \mathbb{C}$ to
$\phi(T_{\sqrt{2}}\theta) - \lambda\,\phi(\theta) = e_1(\theta)$. -/
theorem not_exists_integrable_circleRot_sqrt_two_sub_mul_fourier_one :
    ¬ ∃ φ : UnitAddCircle → ℂ, Integrable φ ∧
      ∀ θ : UnitAddCircle,
        φ (circleRot (Real.sqrt 2) θ) -
          Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2) * φ θ = fourier 1 θ := by
  rintro ⟨φ, hφ, hcoh⟩
  have h1 := fourierCoeff_of_circleRot_sub_mul_eq hφ hcoh 1
  have hlhs : (Complex.exp (2 * Real.pi * Complex.I * (1 : ℤ) * Real.sqrt 2) -
      Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2)) * fourierCoeff φ 1 = 0 := by simp
  have hrhs : fourierCoeff (fun θ : UnitAddCircle ↦ fourier 1 θ) 1 = 1 := by
    change fourierCoeff (⇑(fourier (T := (1 : ℝ)) 1)) 1 = 1
    rw [fourierCoeff_fourier, Pi.single_eq_same]
  rw [hlhs, hrhs] at h1
  exact zero_ne_one h1

/-- Corollary: for $\omega = \sqrt{2}$ and $\lambda = e^{2\pi\mathrm{i}\sqrt{2}}$, no continuous
function $\phi : \mathbb{T} \to \mathbb{C}$ solves
$\phi(T_{\sqrt{2}}\theta) - \lambda\,\phi(\theta) = e_1(\theta)$. -/
theorem not_exists_continuous_circleRot_sqrt_two_sub_mul_fourier_one :
    ¬ ∃ φ : UnitAddCircle → ℂ, Continuous φ ∧
      ∀ θ : UnitAddCircle,
        φ (circleRot (Real.sqrt 2) θ) -
          Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2) * φ θ = fourier 1 θ := by
  rintro ⟨φ, hφ, hcoh⟩
  exact not_exists_integrable_circleRot_sqrt_two_sub_mul_fourier_one
    ⟨φ, hφ.integrable_of_hasCompactSupport (.of_compactSpace _), hcoh⟩

/-- **Sharpness on the unit circle against the non-root-of-unity condition**: for
$\omega = \sqrt{2}$ and $\lambda = e^{2\pi\mathrm{i}\sqrt{2}}$, $\lambda^m \neq 1$ for every
$m \ge 1$ and $\eta = e_1$ is smooth, yet neither an integrable nor a continuous solution exists
for $\phi \circ T_{\sqrt{2}} - \lambda\,\phi = e_1$. -/
theorem twisted_cohomological_unitCircle_sharpness :
    let lam := Complex.exp (2 * Real.pi * Complex.I * Real.sqrt 2)
    (∀ m : ℕ, 1 ≤ m → lam ^ m ≠ 1) ∧
      IsSmoothCircleFun (fun θ ↦ fourier 1 θ) ∧
      (¬ ∃ φ : UnitAddCircle → ℂ, Integrable φ ∧
        ∀ θ : UnitAddCircle, φ (circleRot (Real.sqrt 2) θ) - lam * φ θ = fourier 1 θ) ∧
      (¬ ∃ φ : UnitAddCircle → ℂ, Continuous φ ∧
        ∀ θ : UnitAddCircle, φ (circleRot (Real.sqrt 2) θ) - lam * φ θ = fourier 1 θ) :=
  ⟨fun _ hm ↦ exp_two_pi_I_sqrt_two_pow_ne_one hm,
    isSmoothCircleFun_fourier 1,
    not_exists_integrable_circleRot_sqrt_two_sub_mul_fourier_one,
    not_exists_continuous_circleRot_sqrt_two_sub_mul_fourier_one⟩

end TwistedCohomology

/-! ### 5. Ergonomic $1$-periodic real smooth bridge ($\mathbb{R} \to \mathbb{R}$) -/

section PeriodicRealBridge

/-- Unit-period average $\int_0^1 g(\theta)\,d\theta$ of a real-valued function
$g : \mathbb{R} \to \mathbb{R}$. -/
@[expose]
noncomputable def periodicMean (g : ℝ → ℝ) : ℝ := ∫ θ in (0 : ℝ)..1, g θ



@[simp]
lemma periodicMean_const (c : ℝ) : periodicMean (fun _ ↦ c) = c := by simp [periodicMean]

@[simp, grind =]
lemma periodicMean_zero : periodicMean 0 = 0 := by simp [periodicMean]

/-- Additivity of `periodicMean` for interval-integrable functions on $[0, 1]$. -/
theorem periodicMean_add {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 1) (hg₂ : IntervalIntegrable g₂ volume 0 1) :
    periodicMean (fun θ ↦ g₁ θ + g₂ θ) = periodicMean g₁ + periodicMean g₂ :=
  intervalIntegral.integral_add hg₁ hg₂

/-- Additivity of `periodicMean` for continuous functions on $\mathbb{R}$. -/
theorem periodicMean_add_of_continuous {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    periodicMean (fun θ ↦ g₁ θ + g₂ θ) = periodicMean g₁ + periodicMean g₂ :=
  periodicMean_add (hg₁.intervalIntegrable 0 1) (hg₂.intervalIntegrable 0 1)

/-- Linearity of `periodicMean` under subtraction for interval-integrable functions on $[0, 1]$. -/
theorem periodicMean_sub {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 1) (hg₂ : IntervalIntegrable g₂ volume 0 1) :
    periodicMean (fun θ ↦ g₁ θ - g₂ θ) = periodicMean g₁ - periodicMean g₂ :=
  intervalIntegral.integral_sub hg₁ hg₂

/-- Linearity of `periodicMean` under subtraction for continuous functions on $\mathbb{R}$. -/
theorem periodicMean_sub_of_continuous {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    periodicMean (fun θ ↦ g₁ θ - g₂ θ) = periodicMean g₁ - periodicMean g₂ :=
  periodicMean_sub (hg₁.intervalIntegrable 0 1) (hg₂.intervalIntegrable 0 1)

@[simp, grind =]
lemma periodicMean_neg (g : ℝ → ℝ) : periodicMean (-g) = -periodicMean g :=
  intervalIntegral.integral_neg

@[simp, grind =]
lemma periodicMean_smul (c : ℝ) (g : ℝ → ℝ) : periodicMean (c • g) = c * periodicMean g :=
  intervalIntegral.integral_smul c g

@[simp]
lemma periodicMean_const_mul (c : ℝ) (g : ℝ → ℝ) :
    periodicMean (fun θ ↦ c * g θ) = c * periodicMean g :=
  intervalIntegral.integral_const_mul c g

/-- Shift invariance of `periodicMean` for $1$-periodic functions
$g : \mathbb{R} \to \mathbb{R}$. -/
theorem periodicMean_comp_add_right {g : ℝ → ℝ} (hper : Function.Periodic g 1) (ω : ℝ) :
    periodicMean (fun θ ↦ g (θ + ω)) = periodicMean g := by
  change ∫ θ in (0 : ℝ)..1, g (θ + ω) = ∫ θ in (0 : ℝ)..1, g θ
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hper.intervalIntegral_add_eq ω 0

/-- Shift invariance of `periodicMean` together with interval integrability for $1$-periodic
continuous functions. -/
theorem intervalIntegrable_and_periodicMean_comp_add_right {g : ℝ → ℝ}
    (hper : Function.Periodic g 1) (hcont : Continuous g) (ω : ℝ) :
    IntervalIntegrable (fun θ ↦ g (θ + ω)) volume 0 1 ∧
      periodicMean (fun θ ↦ g (θ + ω)) = periodicMean g :=
  ⟨(hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1,
    periodicMean_comp_add_right hper ω⟩

/-- Fluctuation projection subtracting the unit-period mean:
$(\mathrm{periodicZeroMean}\,g)(\theta) = g(\theta) - \int_0^1 g(s)\,ds$. -/
@[expose]
noncomputable def periodicZeroMean (g : ℝ → ℝ) (θ : ℝ) : ℝ := g θ - periodicMean g

/-- Pointwise formula for the zero-mean fluctuation projection
`PaperLib.Dynamics.periodicZeroMean`. -/
@[grind =]
lemma periodicZeroMean_apply (g : ℝ → ℝ) (θ : ℝ) :
    periodicZeroMean g θ = g θ - periodicMean g := rfl

/-- The fluctuation projection `periodicZeroMean g` always has zero `periodicMean`. -/
@[simp, grind =]
theorem periodicMean_periodicZeroMean (g : ℝ → ℝ) :
    periodicMean (periodicZeroMean g) = 0 := by
  by_cases hint : IntervalIntegrable g volume 0 1
  · change periodicMean (fun θ ↦ g θ - periodicMean g) = 0
    rw [periodicMean_sub hint intervalIntegrable_const, periodicMean_const, sub_self]
  · have h0 : periodicMean g = 0 := intervalIntegral.integral_undef hint
    have heq : periodicZeroMean g = g := funext fun θ ↦ by rw [periodicZeroMean_apply, h0, sub_zero]
    rw [heq]
    exact intervalIntegral.integral_undef hint

/-- `periodicZeroMean` preserves $1$-periodicity. -/
theorem periodic_periodicZeroMean {g : ℝ → ℝ} (hper : Function.Periodic g 1) :
    Function.Periodic (periodicZeroMean g) 1 := fun θ ↦ by
  simp [periodicZeroMean_apply, hper θ]

/-- `periodicZeroMean` preserves $C^n$ smoothness. -/
@[fun_prop]
theorem contDiff_periodicZeroMean {n : WithTop ℕ∞} {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (periodicZeroMean g) :=
  hg.sub contDiff_const

/-- Complexified descent of $g : \mathbb{R} \to \mathbb{R}$ to `UnitAddCircle` via representative
selection; coincides with $x \mapsto (g(x) : \mathbb{C})$ whenever $g$ is $1$-periodic. -/
@[expose]
noncomputable def circleComplexLift (g : ℝ → ℝ) (z : UnitAddCircle) : ℂ :=
  (g (Quotient.out z) : ℂ)

/-- On $1$-periodic functions, `circleComplexLift g` evaluates at $(x : \mathrm{UnitAddCircle})$ to
$(g(x) : \mathbb{C})$. -/
theorem circleComplexLift_coe {g : ℝ → ℝ} (hper : Function.Periodic g 1) (x : ℝ) :
    circleComplexLift g (x : UnitAddCircle) = (g x : ℂ) := by
  have hout : ((Quotient.out (x : UnitAddCircle) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
    Quotient.out_eq (x : UnitAddCircle)
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq_iff_sub_mem.1 hout)
  have hshift : Quotient.out (x : UnitAddCircle) = x + (m : ℝ) * 1 := by
    simp only [zsmul_eq_mul, mul_one] at hm; linarith
  change (g (Quotient.out (x : UnitAddCircle)) : ℂ) = (g x : ℂ)
  rw [hshift, hper.int_mul m x]

private lemma isSmoothCircleFun_circleComplexLift {g : ℝ → ℝ} (hper : Function.Periodic g 1)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : IsSmoothCircleFun (circleComplexLift g) := by
  rw [isSmoothCircleFun_iff,
    show (fun x : ℝ ↦ circleComplexLift g (x : UnitAddCircle)) = Complex.ofRealCLM ∘ g from
      funext (circleComplexLift_coe hper)]
  exact Complex.ofRealCLM.contDiff.comp hg

private lemma fourierCoeff_zero_circleComplexLift {g : ℝ → ℝ} (hper : Function.Periodic g 1) :
    fourierCoeff (circleComplexLift g) 0 = (periodicMean g : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ 0 0]
  simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, smul_eq_mul, one_mul,
    circleComplexLift_coe hper]
  exact intervalIntegral.integral_ofReal

private lemma periodicMean_re_comp_coe {φ : UnitAddCircle → ℂ} (hφ : Continuous φ) :
    periodicMean (fun θ : ℝ ↦ (φ (θ : UnitAddCircle)).re) = (fourierCoeff φ 0).re := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ φ (θ : UnitAddCircle)) volume 0 1 :=
    (hφ.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
  rw [fourierCoeff_eq_intervalIntegral φ 0 0]
  simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, smul_eq_mul, one_mul]
  simpa [periodicMean] using Complex.reCLM.intervalIntegral_comp_comm hint

/-- Canonical $1$-periodic candidate solution operator on $\mathbb{R}$ for
$\varphi(\theta + \omega) - \varphi(\theta) = g(\theta)$. -/
@[expose]
noncomputable def periodicNeutralSol (ω : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (neutralCircleSol ω (circleComplexLift g) (θ : UnitAddCircle)).re

/-- Evaluation formula for `PaperLib.Dynamics.periodicNeutralSol`. -/
@[grind =]
lemma periodicNeutralSol_apply (ω : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    periodicNeutralSol ω g θ =
      (neutralCircleSol ω (circleComplexLift g) (θ : UnitAddCircle)).re := rfl

/-- `periodicNeutralSol ω g` is always $1$-periodic. -/
theorem periodic_periodicNeutralSol (ω : ℝ) (g : ℝ → ℝ) :
    Function.Periodic (periodicNeutralSol ω g) 1 := fun θ ↦ by
  simp only [periodicNeutralSol_apply]
  rw [show ((θ + 1 : ℝ) : UnitAddCircle) = (θ : UnitAddCircle) by simp]

/-- **Diophantine neutral cohomological solvability and uniqueness for $1$-periodic $C^\infty$
functions $\mathbb{R} \to \mathbb{R}$**: if $\omega$ satisfies $\nu / |k|^\tau \le |\omega k - q|$
for all $k \in \mathbb{Z} \setminus \{0\}$ and $q \in \mathbb{Z}$ ($\nu > 0$, $\tau \ge 1$), and
$g : \mathbb{R} \to \mathbb{R}$ is $1$-periodic, $C^\infty$, and has `periodicMean g = 0`, then
there exists a unique $1$-periodic $C^\infty$ zero-mean $\varphi : \mathbb{R} \to \mathbb{R}$
solving $\varphi(\theta + \omega) - \varphi(\theta) = g(\theta)$ for all $\theta \in \mathbb{R}$. -/
theorem existsUnique_periodic_contDiff_zeroMean_sub_eq {ω ν τ : ℝ} {g : ℝ → ℝ}
    (hν : 0 < ν) (hτ : 1 ≤ τ)
    (hdioph : ∀ k : ℤ, k ≠ 0 → ∀ q : ℤ, ν / |(k : ℝ)| ^ τ ≤ |ω * k - q|)
    (hper : Function.Periodic g 1) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hmean : periodicMean g = 0) :
    ∃! φ : ℝ → ℝ,
      Function.Periodic φ 1 ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧ periodicMean φ = 0 ∧
        ∀ θ : ℝ, φ (θ + ω) - φ θ = g θ := by
  have hη : IsSmoothCircleFun (circleComplexLift g) := isSmoothCircleFun_circleComplexLift hper hg
  have hη0 : fourierCoeff (circleComplexLift g) 0 = 0 := by
    rw [fourierCoeff_zero_circleComplexLift hper, hmean, Complex.ofReal_zero]
  have hφ_circ_sm := isSmoothCircleFun_neutralCircleSol hν hτ hdioph hη
  obtain ⟨hφ_circ_0, hφ_circ_coh⟩ := neutralCircleSol_circleRot_sub hν hτ hdioph hη hη0
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (periodicNeutralSol ω g) :=
    Complex.reCLM.contDiff.comp (isSmoothCircleFun_iff.1 hφ_circ_sm)
  have hφ_mean : periodicMean (periodicNeutralSol ω g) = 0 := by
    change periodicMean (fun θ : ℝ ↦
        (neutralCircleSol ω (circleComplexLift g) (θ : UnitAddCircle)).re) = 0
    rw [periodicMean_re_comp_coe hφ_circ_sm.continuous, hφ_circ_0, Complex.zero_re]
  have hφ_coh : ∀ θ : ℝ, periodicNeutralSol ω g (θ + ω) - periodicNeutralSol ω g θ = g θ :=
    fun θ ↦ by
      simp only [periodicNeutralSol_apply]
      rw [← circleRot_coe ω θ, ← Complex.sub_re, hφ_circ_coh (θ : UnitAddCircle),
        circleComplexLift_coe hper θ, Complex.ofReal_re]
  refine ⟨periodicNeutralSol ω g,
    ⟨periodic_periodicNeutralSol ω g, hφ_cd, hφ_mean, hφ_coh⟩,
    fun ψ ⟨hψ_per, hψ_cd, hψ_mean, hψ_coh⟩ ↦ ?_⟩
  have hω := irrational_of_diophantine_circle hν hdioph
  have hψ_sm : IsSmoothCircleFun (circleComplexLift ψ) :=
    isSmoothCircleFun_circleComplexLift hψ_per hψ_cd
  have hψ_0 : fourierCoeff (circleComplexLift ψ) 0 = 0 := by
    rw [fourierCoeff_zero_circleComplexLift hψ_per, hψ_mean, Complex.ofReal_zero]
  have hψ_circ_coh :
      ∀ z : UnitAddCircle,
        circleComplexLift ψ (circleRot ω z) - circleComplexLift ψ z = circleComplexLift g z := by
    intro z; induction z using QuotientAddGroup.induction_on with | H θ => ?_
    rw [circleRot_coe, circleComplexLift_coe hψ_per, circleComplexLift_coe hψ_per,
      circleComplexLift_coe hper, ← Complex.ofReal_sub, hψ_coh θ]
  have heq := eq_of_continuous_zeroMean_circleRot_sub_eq hω
    hψ_sm.continuous hφ_circ_sm.continuous hψ_0 hφ_circ_0 hψ_circ_coh hφ_circ_coh
  ext θ
  have hpt := congrArg Complex.re (congrFun heq (θ : UnitAddCircle))
  simpa [circleComplexLift_coe hψ_per θ, periodicNeutralSol_apply] using hpt

/-- Canonical $1$-periodic candidate solution operator on $\mathbb{R}$ for
$\varphi(\theta + \omega) - \lambda\,\varphi(\theta) = g(\theta)$. -/
@[expose]
noncomputable def periodicTwistedSol (ω lam : ℝ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (twistedCircleSol ω (lam : ℂ) (circleComplexLift g) (θ : UnitAddCircle)).re

/-- Evaluation formula for `PaperLib.Dynamics.periodicTwistedSol`. -/
@[grind =]
lemma periodicTwistedSol_apply (ω lam : ℝ) (g : ℝ → ℝ) (θ : ℝ) :
    periodicTwistedSol ω lam g θ =
      (twistedCircleSol ω (lam : ℂ) (circleComplexLift g) (θ : UnitAddCircle)).re := rfl

/-- `periodicTwistedSol ω lam g` is always $1$-periodic. -/
theorem periodic_periodicTwistedSol (ω lam : ℝ) (g : ℝ → ℝ) :
    Function.Periodic (periodicTwistedSol ω lam g) 1 := fun θ ↦ by
  simp only [periodicTwistedSol_apply]
  rw [show ((θ + 1 : ℝ) : UnitAddCircle) = (θ : UnitAddCircle) by simp]

/-- Zero-mean preservation for the hyperbolic twisted cohomological equation on $\mathbb{R}$:
if $|\lambda| \neq 1$, $\varphi$ is $1$-periodic and continuous,
$\varphi(\theta + \omega) - \lambda\,\varphi(\theta) = g(\theta)$ for all $\theta \in \mathbb{R}$,
and `periodicMean g = 0`, then `periodicMean φ = 0`. -/
theorem periodicMean_eq_zero_of_periodic_sub_mul_eq {ω lam : ℝ} {φ g : ℝ → ℝ}
    (hlam : |lam| ≠ 1) (hper : Function.Periodic φ 1) (hcont : Continuous φ)
    (hcoh : ∀ θ : ℝ, φ (θ + ω) - lam * φ θ = g θ) (hmean : periodicMean g = 0) :
    periodicMean φ = 0 := by
  have heq : g = fun θ ↦ φ (θ + ω) - lam * φ θ := funext fun θ ↦ (hcoh θ).symm
  have h1 : periodicMean g = periodicMean (fun θ ↦ φ (θ + ω)) - lam * periodicMean φ := by
    rw [heq, periodicMean_sub_of_continuous
      (by fun_prop : Continuous fun θ ↦ φ (θ + ω))
      (by fun_prop : Continuous fun θ ↦ lam * φ θ), periodicMean_const_mul]
  rw [periodicMean_comp_add_right hper ω, hmean] at h1
  have h1lam : 1 - lam ≠ 0 := fun hz ↦ hlam (by rw [show lam = 1 by linarith, abs_one])
  exact (mul_eq_zero.mp (show (1 - lam) * periodicMean φ = 0 by linarith)).resolve_left h1lam

/-- **Hyperbolic twisted cohomological solvability and uniqueness for $1$-periodic $C^\infty$
functions $\mathbb{R} \to \mathbb{R}$**: if $\lambda \in \mathbb{R}$ satisfies $|\lambda| \neq 1$
and $g : \mathbb{R} \to \mathbb{R}$ is $1$-periodic and $C^\infty$, then there exists a unique
$1$-periodic $C^\infty$ function $\varphi : \mathbb{R} \to \mathbb{R}$ satisfying
$\varphi(\theta + \omega) - \lambda\,\varphi(\theta) = g(\theta)$ for all $\theta \in \mathbb{R}$;
moreover, if `periodicMean g = 0`, then `periodicMean φ = 0`. -/
theorem existsUnique_periodic_contDiff_sub_mul_eq (ω : ℝ) {lam : ℝ} (hlam : |lam| ≠ 1)
    {g : ℝ → ℝ} (hper : Function.Periodic g 1) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    (∃! φ : ℝ → ℝ,
      Function.Periodic φ 1 ∧ ContDiff ℝ (⊤ : ℕ∞) φ ∧
        ∀ θ : ℝ, φ (θ + ω) - lam * φ θ = g θ) ∧
    (periodicMean g = 0 →
      ∀ φ : ℝ → ℝ, Function.Periodic φ 1 → Continuous φ →
        (∀ θ : ℝ, φ (θ + ω) - lam * φ θ = g θ) → periodicMean φ = 0) := by
  have hη : IsSmoothCircleFun (circleComplexLift g) := isSmoothCircleFun_circleComplexLift hper hg
  obtain ⟨hφ_re_sm, _, hφ_re_coh, hφ_re_uniq⟩ :=
    isSmoothCircleFun_re_of_circleRot_sub_real_mul_eq ω hlam hη (fun _ ↦ Complex.ofReal_im _)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (periodicTwistedSol ω lam g) := by
    have hfun : periodicTwistedSol ω lam g =
        Complex.reCLM ∘ fun x : ℝ ↦
          ((twistedCircleSol ω (lam : ℂ) (circleComplexLift g) (x : UnitAddCircle)).re : ℂ) :=
      funext fun x ↦ by simp [periodicTwistedSol]
    rw [hfun]
    exact Complex.reCLM.contDiff.comp (isSmoothCircleFun_iff.1 hφ_re_sm)
  have hφ_coh : ∀ θ : ℝ,
      periodicTwistedSol ω lam g (θ + ω) - lam * periodicTwistedSol ω lam g θ = g θ := fun θ ↦ by
    have hpt := congrArg Complex.re (hφ_re_coh (θ : UnitAddCircle))
    rw [circleRot_coe ω θ, circleComplexLift_coe hper θ] at hpt
    simpa [periodicTwistedSol_apply] using hpt
  refine ⟨⟨periodicTwistedSol ω lam g,
    ⟨periodic_periodicTwistedSol ω lam g, hφ_cd, hφ_coh⟩,
    fun ψ ⟨hψ_per, hψ_cd, hψ_coh⟩ ↦ ?_⟩,
    fun hmean φ hφ_per hφ_cont hcoh ↦
      periodicMean_eq_zero_of_periodic_sub_mul_eq hlam hφ_per hφ_cont hcoh hmean⟩
  have hψ_sm : IsSmoothCircleFun (circleComplexLift ψ) :=
    isSmoothCircleFun_circleComplexLift hψ_per hψ_cd
  have hψ_circ_coh :
      ∀ z : UnitAddCircle,
        circleComplexLift ψ (circleRot ω z) - (lam : ℂ) * circleComplexLift ψ z =
          circleComplexLift g z := by
    intro z; induction z using QuotientAddGroup.induction_on with | H θ => ?_
    rw [circleRot_coe, circleComplexLift_coe hψ_per, circleComplexLift_coe hψ_per,
      circleComplexLift_coe hper, ← Complex.ofReal_mul, ← Complex.ofReal_sub, hψ_coh θ]
  have heq := hφ_re_uniq (circleComplexLift ψ) hψ_sm.continuous hψ_circ_coh
  ext θ
  have hpt := congrArg Complex.re (congrFun heq (θ : UnitAddCircle))
  simpa [circleComplexLift_coe hψ_per θ, periodicTwistedSol_apply] using hpt

end PeriodicRealBridge

end PaperLib.Dynamics

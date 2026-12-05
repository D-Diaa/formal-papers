module

public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Spectral Cosine and Sine Wave Propagators and Light-Cone Energy Bounds

Spectral cosine/sine wave propagators on a Hilbert basis, Euclidean backward light-cone energy
monotonicity and finite speed of propagation, phase-space ball volume, and witnesses under
standard Lean axioms.

## Main declarations
- `SpectralWave.spectralCosWave`, `SpectralWave.spectralSinWave`,
  `SpectralWave.spectralCosWave_add_add_sub`, `SpectralWave.spectralSinWave_add_add_sub`,
  `SpectralWave.continuous_spectralCosWave_apply`, `SpectralWave.continuous_spectralSinWave_apply`,
  `SpectralWave.hasDerivAt_spectralCosWave_basis`, `SpectralWave.hasDerivAt_spectralSinWave_basis`,
  `SpectralWave.spectralWaveEnergy_eq_const`.
- `SpectralWave.regDist`, `SpectralWave.coneWeight`, `SpectralWave.coneWaveEnergy`,
  `SpectralWave.hasDerivAt_coneWaveEnergy`, `SpectralWave.coneWaveEnergy_le_initial`,
  `SpectralWave.wave_eq_zero_in_lightCone`, `SpectralWave.wave_eq_on_lightCone_of_eq_initial`.
- `SpectralWave.volume_ball_div_two_pi_pow`, `SpectralWave.travelingWave_witness`,
  `SpectralWave.stdL2_spectralWave_witness`, `SpectralWave.speedTwo_violates_unitLightCone_witness`.

## Source correspondence
Self-contained spectral wave propagator and hyperbolic light-cone energy foundation.
-/

public section
open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian InnerProductSpace

namespace SpectralWave

/-! ### Part 1: Spectral Cosine and Sine Wave Propagators -/

section SpectralPropagators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b : HilbertBasis ℕ ℝ H)

private lemma sq_mul_le {a c x : ℝ} (h : |a| ≤ c) : a ^ 2 * x ^ 2 ≤ c ^ 2 * x ^ 2 :=
  mul_le_mul_of_nonneg_right
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2) (sq_nonneg _)

private lemma summable_repr_sq (f : H) : Summable fun k : ℕ ↦ (b.repr f k) ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using
    (b.repr f).2.summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)

private lemma inner_eq_tsum_repr (x y : H) : ⟪x, y⟫_ℝ = ∑' k : ℕ, b.repr x k * b.repr y k := by
  rw [← b.tsum_inner_mul_inner x y]
  exact tsum_congr fun k ↦ by rw [b.repr_apply_apply x k, b.repr_apply_apply y k, real_inner_comm]

private lemma memℓp_mul_repr {m : ℕ → ℝ} {C : ℝ} (hm : ∀ k, |m k| ≤ C) (f : H) :
    Memℓp (fun k : ℕ ↦ m k * b.repr f k) 2 := by
  refine memℓp_gen ?_; rw [ENNReal.toReal_ofNat]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      sq_abs, mul_pow]; exact sq_mul_le (hm k)) ((summable_repr_sq b f).mul_left (C ^ 2))

private noncomputable def spectralMultiplier (m : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ k, |m k| ≤ C) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ b.repr.symm ⟨fun k ↦ m k * b.repr f k, memℓp_mul_repr b hm f⟩
      map_add' := fun f g ↦ b.repr.injective (by
        ext k; simp only [map_add, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_add,
          Pi.add_apply]; ring)
      map_smul' := fun r f ↦ b.repr.injective (by
        ext k; simp only [map_smul, LinearIsometryEquiv.apply_symm_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
    C fun f ↦ by
      set y := b.repr.symm ⟨fun k ↦ m k * b.repr f k, memℓp_mul_repr b hm f⟩; change ‖y‖ ≤ C * ‖f‖
      have hsq : ‖y‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_eq_tsum_repr b, inner_eq_tsum_repr b, ← tsum_mul_left]
        exact (show Summable fun k ↦ b.repr y k * b.repr y k by
          simpa [sq] using summable_repr_sq b y).tsum_le_tsum (fun k ↦ by
            simp only [y, LinearIsometryEquiv.apply_symm_apply, ← sq, mul_pow]
            exact sq_mul_le (hm k)) (show Summable fun k ↦ C ^ 2 * (b.repr f k * b.repr f k) by
            convert (summable_repr_sq b f).mul_left (C ^ 2) using 1; ext k; ring)
      nlinarith [norm_nonneg y, mul_nonneg hC (norm_nonneg f)]

private lemma repr_mult {m : ℕ → ℝ} {C : ℝ} {hC : 0 ≤ C} {hm : ∀ k, |m k| ≤ C} (f : H) (k : ℕ) :
    b.repr (spectralMultiplier b m C hC hm f) k = m k * b.repr f k := by simp [spectralMultiplier]

private lemma opNorm_mult {m : ℕ → ℝ} {C : ℝ} {hC : 0 ≤ C} {hm : ∀ k, |m k| ≤ C} :
    ‖spectralMultiplier b m C hC hm‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

private lemma inner_mult {m : ℕ → ℝ} {C : ℝ} {hC : 0 ≤ C} {hm : ∀ k, |m k| ≤ C} (f g : H) :
    ⟪spectralMultiplier b m C hC hm f, g⟫_ℝ = ⟪f, spectralMultiplier b m C hC hm g⟫_ℝ := by
  rw [inner_eq_tsum_repr b, inner_eq_tsum_repr b]
  exact tsum_congr fun k ↦ by simp only [repr_mult]; ring

private lemma mult_basis {m : ℕ → ℝ} {C : ℝ} {hC : 0 ≤ C} {hm : ∀ k, |m k| ≤ C} (k : ℕ) :
    spectralMultiplier b m C hC hm (b k) = m k • b k := by
  apply b.repr.injective; ext j; classical
  simp only [repr_mult, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    b.repr_self, lp.single_apply, Pi.single_apply]; split_ifs with h <;> simp [h]

private lemma continuous_mult {M : ℝ → ℕ → ℝ} {C : ℝ → ℝ} (hC : ∀ t, 0 ≤ C t)
    (hM : ∀ t k, |M t k| ≤ C t) (hcont : ∀ k, Continuous (fun t ↦ M t k))
    (hloc : ∀ t₀, ∃ B ≥ 0, ∀ t ∈ Ioo (t₀ - 1) (t₀ + 1), ∀ k, |M t k| ≤ B) (f : H) :
    Continuous (fun t ↦ spectralMultiplier b (M t) (C t) (hC t) (hM t) f) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨B, _, hBnd⟩ := hloc t₀
  have hdom : Tendsto (fun t ↦ ∑' k : ℕ, (M t k - M t₀ k) ^ 2 * (b.repr f k) ^ 2)
      (𝓝 t₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence ((summable_repr_sq b f).mul_left ((2 * B) ^ 2))
      (fun k ↦ by
        have hc : Continuous fun t ↦ (M t k - M t₀ k) ^ 2 * (b.repr f k) ^ 2 :=
          (((hcont k).sub continuous_const).pow 2).mul continuous_const
        simpa using (hc.continuousAt (x := t₀)).tendsto)
      (by filter_upwards [Ioo_mem_nhds (by linarith : t₀ - 1 < t₀) (by linarith : t₀ < t₀ + 1)]
            with t ht k
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact sq_mul_le ((abs_sub _ _).trans
            (by linarith [hBnd t ht k, hBnd t₀ ⟨by linarith, by linarith⟩ k])))
  filter_upwards [(Metric.tendsto_nhds.mp
    (by simpa only [tsum_zero, Real.sqrt_zero] using hdom.sqrt)) ε hε] with t ht
  have hsq : ‖spectralMultiplier b (M t) (C t) (hC t) (hM t) f -
      spectralMultiplier b (M t₀) (C t₀) (hC t₀) (hM t₀) f‖ ^ 2 =
      ∑' k, (M t k - M t₀ k) ^ 2 * (b.repr f k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_tsum_repr b]
    exact tsum_congr fun k ↦ by simp [repr_mult]; ring
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hsq]
  simpa [Real.dist_eq, abs_of_nonneg (Real.sqrt_nonneg _)] using ht

private lemma mul_sinc_eq_div {r fr : ℝ} (hfr : fr ≠ 0) :
    r * Real.sinc (r * fr) = Real.sin (r * fr) / fr := by
  by_cases hr : r = 0; · simp [hr]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hr hfr)]; field_simp [hr, hfr]

private lemma hasDerivAt_cos_mul (fr t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (s * fr)) (-(fr * Real.sin (t * fr))) t := by
  convert ((hasDerivAt_id' t).mul_const fr).cos using 1; ring

private lemma hasDerivAt_mul_sinc_mul (fr t : ℝ) :
    HasDerivAt (fun s ↦ s * Real.sinc (s * fr)) (Real.cos (t * fr)) t := by
  by_cases hfr : fr = 0; · simpa [hfr] using hasDerivAt_id' t
  · rw [show (fun s ↦ s * Real.sinc (s * fr)) = fun s ↦ Real.sin (s * fr) / fr from
      funext fun _ ↦ mul_sinc_eq_div hfr]
    convert (((hasDerivAt_id' t).mul_const fr).sin).div_const fr using 1; field_simp [hfr]

section ExplicitEv
variable (ev : ℕ → ℝ)
/-- Spectral cosine wave propagator `cos(t √(A₊))`. -/
noncomputable def spectralCosWave (t : ℝ) : H →L[ℝ] H :=
  spectralMultiplier b (fun k ↦ Real.cos (t * Real.sqrt (max (ev k) 0))) 1 zero_le_one
    (fun _ ↦ Real.abs_cos_le_one _)

/-- Spectral sine wave propagator `t · sinc(t √(A₊))`. -/
noncomputable def spectralSinWave (t : ℝ) : H →L[ℝ] H :=
  spectralMultiplier b (fun k ↦ t * Real.sinc (t * Real.sqrt (max (ev k) 0))) |t| (abs_nonneg t)
    (fun _ ↦ by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _))

/-- Coordinate representation of `spectralCosWave`. -/
@[simp, grind =] theorem repr_spectralCosWave (t : ℝ) (f : H) (k : ℕ) :
    b.repr (spectralCosWave b ev t f) k = Real.cos (t * Real.sqrt (max (ev k) 0)) * b.repr f k :=
  repr_mult b f k

/-- Coordinate representation of `spectralSinWave`. -/
@[simp, grind =] theorem repr_spectralSinWave (t : ℝ) (f : H) (k : ℕ) :
    b.repr (spectralSinWave b ev t f) k =
      t * Real.sinc (t * Real.sqrt (max (ev k) 0)) * b.repr f k := repr_mult b f k

/-- At `t = 0`, `spectralCosWave` is the identity operator. -/
@[simp, grind =] theorem spectralCosWave_zero :
    spectralCosWave b ev 0 = ContinuousLinearMap.id ℝ H := by
  ext f; apply b.repr.injective; ext k; simp

/-- At `t = 0`, `spectralSinWave` is the zero operator. -/
@[simp, grind =] theorem spectralSinWave_zero : spectralSinWave b ev 0 = 0 := by
  ext f; apply b.repr.injective; ext k; simp

/-- `spectralCosWave` is even in `t`. -/
@[simp, grind =] theorem spectralCosWave_neg (t : ℝ) :
    spectralCosWave b ev (-t) = spectralCosWave b ev t := by
  ext f; apply b.repr.injective; ext k; simp [neg_mul, Real.cos_neg]

/-- `spectralSinWave` is odd in `t`. -/
@[simp, grind =] theorem spectralSinWave_neg (t : ℝ) :
    spectralSinWave b ev (-t) = -spectralSinWave b ev t := by
  ext f; apply b.repr.injective; ext k; simp [neg_mul, Real.sinc_neg]

/-- Operator norm bound `‖spectralCosWave b ev t‖ ≤ 1`. -/
theorem opNorm_spectralCosWave_le_one (t : ℝ) : ‖spectralCosWave b ev t‖ ≤ 1 := opNorm_mult b

/-- Operator norm bound `‖spectralSinWave b ev t‖ ≤ |t|`. -/
theorem opNorm_spectralSinWave_le_abs (t : ℝ) : ‖spectralSinWave b ev t‖ ≤ |t| := opNorm_mult b

/-- Symmetry of `spectralCosWave` with respect to the inner product. -/
theorem inner_spectralCosWave_symm (t : ℝ) (f g : H) :
    ⟪spectralCosWave b ev t f, g⟫_ℝ = ⟪f, spectralCosWave b ev t g⟫_ℝ := inner_mult b f g

/-- Symmetry of `spectralSinWave` with respect to the inner product. -/
theorem inner_spectralSinWave_symm (t : ℝ) (f g : H) :
    ⟪spectralSinWave b ev t f, g⟫_ℝ = ⟪f, spectralSinWave b ev t g⟫_ℝ := inner_mult b f g

/-- Action of `spectralCosWave` on a basis vector. -/
@[simp, grind =] theorem spectralCosWave_basis (t : ℝ) (k : ℕ) :
    spectralCosWave b ev t (b k) = Real.cos (t * Real.sqrt (max (ev k) 0)) • b k := mult_basis b k

/-- Action of `spectralSinWave` on a basis vector. -/
@[simp, grind =] theorem spectralSinWave_basis (t : ℝ) (k : ℕ) :
    spectralSinWave b ev t (b k) = (t * Real.sinc (t * Real.sqrt (max (ev k) 0))) • b k :=
  mult_basis b k

/-- d'Alembert functional equation for `spectralCosWave`. -/
theorem spectralCosWave_add_add_sub (t s : ℝ) :
    spectralCosWave b ev (t + s) + spectralCosWave b ev (t - s) =
      (2 : ℝ) • ((spectralCosWave b ev t).comp (spectralCosWave b ev s)) := by
  ext f; apply b.repr.injective; ext k; simp [add_mul, sub_mul, Real.cos_add, Real.cos_sub]; ring

/-- d'Alembert functional equation coupling `spectralSinWave` and `spectralCosWave`. -/
theorem spectralSinWave_add_add_sub (t s : ℝ) :
    spectralSinWave b ev (t + s) + spectralSinWave b ev (t - s) =
      (2 : ℝ) • ((spectralCosWave b ev s).comp (spectralSinWave b ev t)) := by
  ext f; apply b.repr.injective; ext k
  simp only [ContinuousLinearMap.comp_apply, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_spectralSinWave, repr_spectralCosWave,
    add_apply, smul_apply]
  set fr := Real.sqrt (max (ev k) 0); by_cases hfr : fr = 0; · simp [hfr]; ring
  · rw [mul_sinc_eq_div hfr, mul_sinc_eq_div hfr, mul_sinc_eq_div hfr, add_mul, sub_mul,
      Real.sin_add, Real.sin_sub]; ring

/-- Strong continuity of `t ↦ spectralCosWave b ev t f`. -/
theorem continuous_spectralCosWave_apply (f : H) : Continuous (fun t ↦ spectralCosWave b ev t f) :=
  continuous_mult b (fun _ ↦ zero_le_one) (fun _ _ ↦ Real.abs_cos_le_one _)
    (fun _ ↦ Real.continuous_cos.comp (continuous_id.mul continuous_const))
    (fun _ ↦ ⟨1, zero_le_one, fun _ _ _ ↦ Real.abs_cos_le_one _⟩) f

/-- Strong continuity of `t ↦ spectralSinWave b ev t f`. -/
theorem continuous_spectralSinWave_apply (f : H) : Continuous (fun t ↦ spectralSinWave b ev t f) :=
  continuous_mult (M := fun t k ↦ t * Real.sinc (t * Real.sqrt (max (ev k) 0))) b
    (fun t ↦ abs_nonneg t) (fun t _ ↦ by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _))
    (fun _ ↦ continuous_id.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))
    (fun t₀ ↦ ⟨|t₀| + 1, by positivity, fun t ht _ ↦ by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)).trans
        (abs_le.mpr ⟨by linarith [ht.1, neg_le_abs t₀], by linarith [ht.2, le_abs_self t₀]⟩)⟩) f

/-- Modewise velocity of `spectralCosWave b ev t f + spectralSinWave b ev t g`. -/
noncomputable def spectralWaveModeVel (f g : H) (t : ℝ) (k : ℕ) : ℝ :=
  -(Real.sqrt (max (ev k) 0) * Real.sin (t * Real.sqrt (max (ev k) 0))) * b.repr f k +
    Real.cos (t * Real.sqrt (max (ev k) 0)) * b.repr g k

/-- Definitional expansion of `spectralWaveModeVel`. -/
theorem spectralWaveModeVel_def (f g : H) (t : ℝ) (k : ℕ) :
    spectralWaveModeVel b ev f g t k =
      -(Real.sqrt (max (ev k) 0) * Real.sin (t * Real.sqrt (max (ev k) 0))) * b.repr f k +
        Real.cos (t * Real.sqrt (max (ev k) 0)) * b.repr g k := by rfl

/-- Total spectral wave energy `∑' k, (u_k'(t))^2 + ev k * (u_k(t))^2`. -/
noncomputable def spectralWaveEnergy (f g : H) (t : ℝ) : ℝ :=
  ∑' k : ℕ, ((spectralWaveModeVel b ev f g t k) ^ 2 +
    ev k * (b.repr (spectralCosWave b ev t f + spectralSinWave b ev t g) k) ^ 2)

/-- Definitional expansion of `spectralWaveEnergy`. -/
theorem spectralWaveEnergy_def (f g : H) (t : ℝ) :
    spectralWaveEnergy b ev f g t = ∑' k : ℕ, ((spectralWaveModeVel b ev f g t k) ^ 2 +
      ev k * (b.repr (spectralCosWave b ev t f + spectralSinWave b ev t g) k) ^ 2) := by rfl
end ExplicitEv

section ImplicitEv
variable {ev : ℕ → ℝ}
/-- Time derivative of `spectralCosWave b ev t (b k)` for `0 ≤ ev k`. -/
theorem hasDerivAt_spectralCosWave_basis {k : ℕ} (hev : 0 ≤ ev k) (t : ℝ) :
    HasDerivAt (fun s ↦ spectralCosWave b ev s (b k))
      (-(Real.sqrt (ev k) * Real.sin (t * Real.sqrt (ev k))) • b k) t := by
  simpa [max_eq_left hev] using (hasDerivAt_cos_mul (Real.sqrt (ev k)) t).smul_const (b k)

/-- Time derivative of `spectralSinWave b ev t (b k)` for `0 ≤ ev k`. -/
theorem hasDerivAt_spectralSinWave_basis {k : ℕ} (hev : 0 ≤ ev k) (t : ℝ) :
    HasDerivAt (fun s ↦ spectralSinWave b ev s (b k)) (Real.cos (t * Real.sqrt (ev k)) • b k) t :=
  by simpa [max_eq_left hev] using (hasDerivAt_mul_sinc_mul (Real.sqrt (ev k)) t).smul_const (b k)

/-- Exact time derivative of the `k`-th mode of `spectralCosWave + spectralSinWave`. -/
theorem hasDerivAt_spectralWaveMode {k : ℕ} (hev : 0 ≤ ev k) (f g : H) (t : ℝ) :
    HasDerivAt (fun s ↦ b.repr (spectralCosWave b ev s f + spectralSinWave b ev s g) k)
      (spectralWaveModeVel b ev f g t k) t := by
  simpa [spectralWaveModeVel_def, max_eq_left hev] using
    ((hasDerivAt_cos_mul (Real.sqrt (ev k)) t).mul_const (b.repr f k)).fun_add
      ((hasDerivAt_mul_sinc_mul (Real.sqrt (ev k)) t).mul_const (b.repr g k))

/-- Exact modewise wave ODE `u_k''(t) = -ev k * u_k(t)`. -/
theorem hasDerivAt_spectralWaveModeVel {k : ℕ} (hev : 0 ≤ ev k) (f g : H) (t : ℝ) :
    HasDerivAt (fun s ↦ spectralWaveModeVel b ev f g s k)
      (-ev k * b.repr (spectralCosWave b ev t f + spectralSinWave b ev t g) k) t := by
  set fr := Real.sqrt (ev k); have hfr2 : fr ^ 2 = ev k := Real.sq_sqrt hev
  rw [show (fun s ↦ spectralWaveModeVel b ev f g s k) =
      fun s ↦ -(fr * Real.sin (s * fr)) * b.repr f k + Real.cos (s * fr) * b.repr g k from
    funext fun _ ↦ by simp [spectralWaveModeVel_def, fr, max_eq_left hev]]
  convert ((((((hasDerivAt_id' t).mul_const fr).sin).const_mul fr).neg).mul_const
    (b.repr f k)).add ((hasDerivAt_cos_mul fr t).mul_const (b.repr g k)) using 1
  simp only [map_add, lp.coeFn_add, Pi.add_apply, repr_spectralCosWave, repr_spectralSinWave,
    max_eq_left hev]
  change -ev k * (Real.cos (t * fr) * b.repr f k + t * Real.sinc (t * fr) * b.repr g k) = _
  by_cases hfr : fr = 0; · simp [hfr, show ev k = 0 by rw [← hfr2, hfr]; norm_num]
  · rw [mul_sinc_eq_div hfr, ← hfr2]; field_simp [hfr]; ring

/-- Modewise exact conservation of wave energy. -/
theorem spectralWaveMode_energy_eq_const {k : ℕ} (hev : 0 ≤ ev k) (f g : H) (t : ℝ) :
    (spectralWaveModeVel b ev f g t k) ^ 2 +
        ev k * (b.repr (spectralCosWave b ev t f + spectralSinWave b ev t g) k) ^ 2 =
      (b.repr g k) ^ 2 + ev k * (b.repr f k) ^ 2 := by
  set fr := Real.sqrt (ev k); have hfr2 : fr ^ 2 = ev k := Real.sq_sqrt hev
  simp only [spectralWaveModeVel_def, map_add, lp.coeFn_add, Pi.add_apply,
    repr_spectralCosWave, repr_spectralSinWave, max_eq_left hev]
  change (-(fr * Real.sin (t * fr)) * b.repr f k + Real.cos (t * fr) * b.repr g k) ^ 2 +
      ev k * (Real.cos (t * fr) * b.repr f k + t * Real.sinc (t * fr) * b.repr g k) ^ 2 = _
  by_cases hfr : fr = 0; · simp [hfr, show ev k = 0 by rw [← hfr2, hfr]; norm_num]
  · rw [mul_sinc_eq_div hfr, ← hfr2]; have hsc := Real.sin_sq_add_cos_sq (fr * t); field_simp [hfr]
    linear_combination ((b.repr g k) ^ 2 + fr ^ 2 * (b.repr f k) ^ 2) * hsc

/-- Exact conservation of total spectral wave energy in time. -/
theorem spectralWaveEnergy_eq_const (hev : ∀ k, 0 ≤ ev k) (f g : H) (t : ℝ) :
    spectralWaveEnergy b ev f g t = spectralWaveEnergy b ev f g 0 := by
  simp only [spectralWaveEnergy_def]; exact tsum_congr fun k ↦ by
    rw [spectralWaveMode_energy_eq_const b (hev k) f g t,
      spectralWaveMode_energy_eq_const b (hev k) f g 0]

/-- Summability of the modewise spectral wave energy when `f` lies in the `1/2`-Hilbert scale. -/
theorem summable_spectralWaveEnergy (hev : ∀ k, 0 ≤ ev k) {f : H}
    (hf : b.MemHilbertScale ev (1 / 2) f) (g : H) (t : ℝ) :
    Summable fun k : ℕ ↦ ((spectralWaveModeVel b ev f g t k) ^ 2 +
      ev k * (b.repr (spectralCosWave b ev t f + spectralSinWave b ev t g) k) ^ 2) := by
  simp only [spectralWaveMode_energy_eq_const b (hev _) f g t]
  rw [HilbertBasis.memHilbertScale_def] at hf
  exact (summable_repr_sq b g).add (by simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hf)

/-- Evaluation of conserved total spectral wave energy via initial `L²` and `1/2`-scale norms. -/
theorem spectralWaveEnergy_eq_initial_norms (hev : ∀ k, 0 ≤ ev k) {f : H}
    (hf : b.MemHilbertScale ev (1 / 2) f) (g : H) (t : ℝ) :
    spectralWaveEnergy b ev f g t = ‖g‖ ^ 2 + (b.hilbertScaleNorm ev (1 / 2) f) ^ 2 := by
  have hf' : Summable fun k : ℕ ↦ ev k * (b.repr f k) ^ 2 := by
    rw [HilbertBasis.memHilbertScale_def] at hf
    simpa [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hf
  rw [spectralWaveEnergy_def, tsum_congr fun k ↦ spectralWaveMode_energy_eq_const b (hev k) f g t,
    (summable_repr_sq b g).tsum_add hf', b.hilbertScaleNorm_sq hev (1 / 2) f,
    ← real_inner_self_eq_norm_sq, inner_eq_tsum_repr b]
  exact congrArg₂ (· + ·) (tsum_congr fun _ ↦ sq _) (tsum_congr fun _ ↦ by simp)
end ImplicitEv
end SpectralPropagators

/-! ### Part 2: Finite Speed of Propagation via Regularized Backward Light-Cone Energy -/

section LightConeEnergy
variable {d : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin d)

private lemma hasGradientAt_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℝ → ℝ} {f' : ℝ} {g : E → ℝ} {g' x : E}
    (hg : HasGradientAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasGradientAt (fun y ↦ f (g y)) (f' • g') x := hf.comp_hasGradientAt hg

private lemma hasDerivAt_comp {f g : ℝ → ℝ} {f' g' t : ℝ} (hg : HasDerivAt g g' t)
    (hf : HasDerivAt f f' (g t)) : HasDerivAt (fun s ↦ f (g s)) (f' * g') t := hf.comp t hg

/-- Smooth regularized Euclidean distance `√(‖x - x₀‖² + δ²)` on `ℝᵈ`. -/
noncomputable def regDist (δ : ℝ) (x₀ x : Euc) : ℝ := Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2)

/-- Definitional expansion of `regDist`. -/
theorem regDist_def (δ : ℝ) (x₀ x : Euc) :
    regDist δ x₀ x = Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) := by rfl

/-- Positivity of `regDist` for `δ > 0`. -/
theorem regDist_pos {δ : ℝ} (hδ : 0 < δ) (x₀ x : Euc) :
    0 < regDist δ x₀ x := Real.sqrt_pos.mpr (by positivity)

/-- `regDist δ x₀` is `C^∞` everywhere on `ℝᵈ` for `δ > 0`. -/
theorem contDiff_regDist {δ : ℝ} (hδ : 0 < δ) (x₀ : Euc) : ContDiff ℝ ∞ (regDist δ x₀) := by
  have h : ContDiff ℝ ∞ (fun x : Euc ↦ ‖x - x₀‖ ^ 2 + δ ^ 2) := by
    rw [show (fun x : Euc ↦ ‖x - x₀‖ ^ 2 + δ ^ 2) = fun x ↦ ⟪x - x₀, x - x₀⟫_ℝ + δ ^ 2 from
      funext fun _ ↦ by rw [real_inner_self_eq_norm_sq]]
    exact ((contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)).add
      contDiff_const
  exact h.sqrt fun _ ↦ ne_of_gt (by positivity)

/-- Exact gradient of `regDist δ x₀` for `δ > 0`. -/
theorem hasGradientAt_regDist {δ : ℝ} (hδ : 0 < δ) (x₀ x : Euc) :
    HasGradientAt (regDist δ x₀) ((regDist δ x₀ x)⁻¹ • (x - x₀)) x := by
  have hadd : HasGradientAt (fun y ↦ ‖y - x₀‖ ^ 2 + δ ^ 2) ((2 : ℝ) • (x - x₀)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa using (hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_norm_sq_sub x₀ x)).fun_add
      (hasFDerivAt_const (δ ^ 2) x)
  have hcomp : HasGradientAt (regDist δ x₀)
      ((1 / (2 * Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2))) • ((2 : ℝ) • (x - x₀))) x :=
    hasGradientAt_comp hadd (Real.hasDerivAt_sqrt (ne_of_gt (by positivity)))
  convert hcomp using 1; rw [smul_smul, regDist_def]
  have hr : Real.sqrt (‖x - x₀‖ ^ 2 + δ ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  congr 1; field_simp [hr]

/-- Formula for `gradient (regDist δ x₀) x` for `δ > 0`. -/
theorem gradient_regDist {δ : ℝ} (hδ : 0 < δ) (x₀ x : Euc) :
    gradient (regDist δ x₀) x = (regDist δ x₀ x)⁻¹ • (x - x₀) :=
  (hasGradientAt_regDist hδ x₀ x).gradient

/-- The gradient of `regDist δ x₀` has Euclidean norm strictly less than `1`. -/
theorem norm_gradient_regDist_lt_one {δ : ℝ} (hδ : 0 < δ) (x₀ x : Euc) :
    ‖gradient (regDist δ x₀) x‖ < 1 := by
  rw [gradient_regDist hδ x₀ x, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (regDist_pos hδ x₀ x)), inv_mul_lt_iff₀ (regDist_pos hδ x₀ x),
    mul_one, regDist_def]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith))

/-- The gradient of `regDist δ x₀` has Euclidean norm at most `1`. -/
theorem norm_gradient_regDist_le_one {δ : ℝ} (hδ : 0 < δ) (x₀ x : Euc) :
    ‖gradient (regDist δ x₀) x‖ ≤ 1 := (norm_gradient_regDist_lt_one hδ x₀ x).le

/-- Regularized backward light-cone cutoff weight `χ(regDist δ x₀ x + t - R)`. -/
noncomputable def coneWeight (χ : ℝ → ℝ) (δ R : ℝ) (x₀ : Euc) (t : ℝ) (x : Euc) : ℝ :=
  χ (regDist δ x₀ x + t - R)

/-- Definitional expansion of `coneWeight`. -/
theorem coneWeight_def (χ : ℝ → ℝ) (δ R : ℝ) (x₀ : Euc) (t : ℝ) (x : Euc) :
    coneWeight χ δ R x₀ t x = χ (regDist δ x₀ x + t - R) := by rfl

/-- Local wave energy inside the regularized backward light cone. -/
noncomputable def coneWaveEnergy (χ : ℝ → ℝ) (δ R : ℝ) (x₀ : Euc) (u : ℝ → Euc → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x, coneWeight χ δ R x₀ t x *
    ((deriv (fun s ↦ u s x) t) ^ 2 + ‖gradient (u t) x‖ ^ 2)

/-- Definitional expansion of `coneWaveEnergy`. -/
theorem coneWaveEnergy_def (χ : ℝ → ℝ) (δ R : ℝ) (x₀ : Euc) (u : ℝ → Euc → ℝ) (t : ℝ) :
    coneWaveEnergy χ δ R x₀ u t = (1 / 2 : ℝ) * ∫ x, coneWeight χ δ R x₀ t x *
      ((deriv (fun s ↦ u s x) t) ^ 2 + ‖gradient (u t) x‖ ^ 2) := by rfl

private lemma norm_le_regDist (δ : ℝ) (x₀ x : Euc) : ‖x - x₀‖ ≤ regDist δ x₀ x :=
  (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt (by nlinarith))

private lemma coneWeight_eq_zero_outside {χ : ℝ → ℝ} (hχ0 : ∀ s ≥ 0, χ s = 0) {δ R : ℝ} (x₀ : Euc)
    {t r : ℝ} (hr : R - t ≤ r) {x : Euc} (hx : x ∉ Metric.closedBall x₀ r) :
    coneWeight χ δ R x₀ t x = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  exact hχ0 _ (by linarith [norm_le_regDist δ x₀ x])

private lemma deriv_coneWeight_eq_zero_outside {χ : ℝ → ℝ} (hχ0 : ∀ s ≥ 0, χ s = 0) {δ R : ℝ}
    (x₀ : Euc) {t r : ℝ} (hr : R - t ≤ r) {x : Euc} (hx : x ∉ Metric.closedBall x₀ r) :
    deriv χ (regDist δ x₀ x + t - R) = 0 := by
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  have hev : χ =ᶠ[𝓝 (regDist δ x₀ x + t - R)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds (by linarith [norm_le_regDist δ x₀ x] :
      0 < regDist δ x₀ x + t - R)] with s hs; exact hχ0 s hs.le
  rw [hev.deriv_eq, deriv_const]

private lemma hasCompactSupport_coneWeight {χ : ℝ → ℝ} (hχ0 : ∀ s ≥ 0, χ s = 0) (δ R : ℝ)
    (x₀ : Euc) (t : ℝ) : HasCompactSupport (coneWeight χ δ R x₀ t) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (R - t)) fun _ hx ↦
    by_contra fun hnot ↦ hx (coneWeight_eq_zero_outside hχ0 x₀ le_rfl hnot)

private lemma contDiff_coneWeight {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {δ : ℝ} (hδ : 0 < δ) (R : ℝ)
    (x₀ : Euc) (t : ℝ) : ContDiff ℝ 1 (coneWeight χ δ R x₀ t) :=
  hχ.comp ((((contDiff_regDist hδ x₀).of_le (by simp)).add contDiff_const).sub contDiff_const)

private lemma hasDerivAt_timePath (x : Euc) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : Euc)) t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have h : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  convert h using 1; exact ContinuousLinearMap.ext fun r ↦ by simp

private lemma hasDerivAt_timeEval {F : ℝ × Euc → ℝ} (hF : Differentiable ℝ F) (t : ℝ) (x : Euc) :
    HasDerivAt (fun s ↦ F (s, x)) (fderiv ℝ F (t, x) (1, 0)) t :=
  (hF (t, x)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_timePath x t)

private lemma contDiff_timeDeriv_uncurry {u : ℝ → Euc → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) :
    ContDiff ℝ 1 (fun p : ℝ × Euc ↦ deriv (fun s ↦ u s p.2) p.1) := by
  rw [show (fun p : ℝ × Euc ↦ deriv (fun s ↦ u s p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry u) p (1, 0) from
    funext fun ⟨t, x⟩ ↦ (hasDerivAt_timeEval (hu.differentiable (by simp)) t x).deriv]
  exact (hu.fderiv_right (by norm_num)).clm_apply contDiff_const

private noncomputable def gradSliceCLM : ((ℝ × Euc) →L[ℝ] ℝ) →L[ℝ] Euc :=
  (InnerProductSpace.toDual ℝ Euc).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Euc (ℝ × Euc) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Euc))

private lemma gradient_slice_eq {F : ℝ × Euc → ℝ} (hF : Differentiable ℝ F) (t : ℝ) (x : Euc) :
    gradient (fun y ↦ F (t, y)) x = gradSliceCLM (fderiv ℝ F (t, x)) := by
  have h : HasFDerivAt (fun y ↦ F (t, y))
      ((fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _)) x :=
    (hF (t, x)).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [gradient, h.fderiv]; rfl

private lemma continuous_gradient_of_contDiff {f : ℝ × Euc → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × Euc ↦ gradient (fun y ↦ f (p.1, y)) p.2) := by
  rw [show (fun p : ℝ × Euc ↦ gradient (fun y ↦ f (p.1, y)) p.2) =
      fun p ↦ gradSliceCLM (fderiv ℝ f p) from
    funext fun ⟨t, x⟩ ↦ gradient_slice_eq (hf.differentiable (by simp)) t x]
  exact gradSliceCLM.continuous.comp (hf.continuous_fderiv (by simp))

private lemma hasDerivAt_gradient_time {u : ℝ → Euc → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (t : ℝ) (x : Euc) :
    HasDerivAt (fun s ↦ gradient (u s) x) (gradient (fun y ↦ deriv (fun s ↦ u s y) t) x) t := by
  set F := Function.uncurry u
  rw [show (fun s ↦ gradient (u s) x) = fun s ↦ gradSliceCLM (fderiv ℝ F (s, x)) from
    funext fun s ↦ gradient_slice_eq (hu.differentiable (by simp)) s x]
  have hF2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) (t, x)).hasFDerivAt
  have hd : HasDerivAt (fun s ↦ gradSliceCLM (fderiv ℝ F (s, x)))
      (gradSliceCLM (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0))) t :=
    gradSliceCLM.hasFDerivAt.comp_hasDerivAt t (hF2.comp_hasDerivAt t (hasDerivAt_timePath x t))
  convert hd using 1; apply (InnerProductSpace.toDual ℝ Euc).injective; ext v
  have hL : (InnerProductSpace.toDual ℝ Euc)
      (gradSliceCLM (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0))) v =
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0)) (0, v) := by simp [gradSliceCLM]
  rw [hL, (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, v)]
  have hd_ut : HasFDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
      (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).comp (fderiv ℝ (fderiv ℝ F) (t, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ Euc)) x := by
    rw [show (fun y ↦ deriv (fun s ↦ u s y) t) = fun y ↦ fderiv ℝ F (t, y) (1, 0) from
      funext fun y ↦ (hasDerivAt_timeEval (hu.differentiable (by simp)) t y).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ (1, 0)).hasFDerivAt.comp x
      (hF2.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)))
  rw [gradient, hd_ut.fderiv, LinearIsometryEquiv.apply_symm_apply]; simp

/-- Exact time derivative of the regularized backward light-cone energy for any `C²` solution
of the Euclidean wave equation `u_tt = Δ u`. -/
theorem hasDerivAt_coneWaveEnergy {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hχ0 : ∀ s ≥ 0, χ s = 0)
    {δ : ℝ} (hδ : 0 < δ) (R : ℝ) (x₀ : Euc) {u : ℝ → Euc → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x) (t : ℝ) :
    HasDerivAt (coneWaveEnergy χ δ R x₀ u)
      (∫ x, deriv χ (regDist δ x₀ x + t - R) *
        ((1 / 2 : ℝ) * ((deriv (fun s ↦ u s x) t) ^ 2 + ‖gradient (u t) x‖ ^ 2) -
          deriv (fun s ↦ u s x) t * ⟪gradient (u t) x, gradient (regDist δ x₀) x⟫_ℝ)) t := by
  let ut s x := deriv (fun τ ↦ u τ x) s; let dχ s x := deriv χ (regDist δ x₀ x + s - R)
  let E s x := coneWeight χ δ R x₀ s x * ((ut s x) ^ 2 + ‖gradient (u s) x‖ ^ 2)
  let E' s x := dχ s x * ((ut s x) ^ 2 + ‖gradient (u s) x‖ ^ 2) + coneWeight χ δ R x₀ s x *
    (2 * ut s x * deriv (fun τ ↦ ut τ x) s + 2 * ⟪gradient (u s) x, gradient (ut s) x⟫_ℝ)
  have hu_t : ∀ s, ContDiff ℝ 2 (u s) := fun _ ↦ hu.comp (contDiff_const.prodMk contDiff_id)
  have hut_u := contDiff_timeDeriv_uncurry hu
  have hut_t : ∀ s, ContDiff ℝ 1 (ut s) := fun _ ↦ hut_u.comp (contDiff_const.prodMk contDiff_id)
  have hcI : ∀ {f : Euc → ℝ}, Continuous f → HasCompactSupport f → Integrable f :=
    fun c s ↦ c.integrable_of_hasCompactSupport s
  have hE'_deriv : ∀ s x, HasDerivAt (fun τ ↦ E τ x) (E' s x) s := fun s x ↦ by
    have hw : HasDerivAt (fun τ ↦ coneWeight χ δ R x₀ τ x) (dχ s x) s := by
      simpa [coneWeight_def, dχ] using hasDerivAt_comp
        (by simpa using (((hasDerivAt_const s (regDist δ x₀ x)).fun_add (hasDerivAt_id' s)).fun_sub
          (hasDerivAt_const s R)) : HasDerivAt (fun τ ↦ regDist δ x₀ x + τ - R) 1 s)
        ((hχ.differentiable (by simp) _).hasDerivAt)
    have hsq : HasDerivAt (fun τ ↦ (ut τ x) ^ 2) (2 * ut s x * deriv (fun τ ↦ ut τ x) s) s := by
      have h2 := hasDerivAt_timeEval (hut_u.differentiable (by simp)) s x
      convert (h2.deriv ▸ h2).fun_pow 2 using 1; ring
    have hgrad : HasDerivAt (fun τ ↦ ‖gradient (u τ) x‖ ^ 2)
        (2 * ⟪gradient (u s) x, gradient (ut s) x⟫_ℝ) s := by
      rw [show (fun τ ↦ ‖gradient (u τ) x‖ ^ 2) = fun τ ↦ ⟪gradient (u τ) x, gradient (u τ) x⟫_ℝ
        from funext fun _ ↦ (real_inner_self_eq_norm_sq _).symm]
      convert (hasDerivAt_gradient_time hu s x).inner ℝ (hasDerivAt_gradient_time hu s x) using 1
      rw [real_inner_comm]; ring
    exact hw.fun_mul (hsq.fun_add hgrad)
  have hE_cont : ∀ s, Continuous (E s) := fun s ↦ (contDiff_coneWeight hχ hδ R x₀ s).continuous.mul
    (((hut_t s).continuous.pow 2).add (((hu_t s).continuous_gradient (by simp)).norm.pow 2))
  have hE'_c : Continuous (Function.uncurry E') := by
    have hutt_c : Continuous fun p : ℝ × Euc ↦ deriv (fun τ ↦ ut τ p.2) p.1 := by
      rw [show (fun p : ℝ × Euc ↦ deriv (fun τ ↦ ut τ p.2) p.1) =
          fun p ↦ fderiv ℝ (Function.uncurry ut) p (1, 0) from funext fun ⟨s, x⟩ ↦
        (hasDerivAt_timeEval (hut_u.differentiable (by simp)) s x).deriv]
      exact (hut_u.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgu := continuous_gradient_of_contDiff (hu.of_le (by norm_num))
    have harg : Continuous fun p : ℝ × Euc ↦ regDist δ x₀ p.2 + p.1 - R :=
      (((contDiff_regDist hδ x₀).continuous.comp continuous_snd).add continuous_fst).sub
        continuous_const
    exact (((hχ.continuous_deriv (by simp)).comp harg).mul
      ((hut_u.continuous.pow 2).add (hgu.norm.pow 2))).add ((hχ.continuous.comp harg).mul
        (((continuous_const.mul hut_u.continuous).mul hutt_c).add
          (continuous_const.mul (hgu.inner (continuous_gradient_of_contDiff hut_u)))))
  set Kx : Set Euc := Metric.closedBall x₀ (R - (t - 1))
  have hKx := isCompact_closedBall x₀ (R - (t - 1))
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
    hKx).exists_bound_of_continuousOn hE'_c.continuousOn
  have hd_int : HasDerivAt (fun s ↦ ∫ x, E s x) (∫ x, E' t x) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t - 1) (t + 1))
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s ↦ (hE_cont s).aestronglyMeasurable)
      (hcI (hE_cont t) (hasCompactSupport_coneWeight hχ0 δ R x₀ t).mul_right)
      ((hE'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ((integrableOn_const (C := max M 0) hKx.measure_lt_top.ne).integrable_indicator
        hKx.isClosed.measurableSet) (Eventually.of_forall fun x s _ ↦ hE'_deriv s x)).2
    refine Eventually.of_forall fun x s hs ↦ ?_; by_cases hx : x ∈ Kx
    · rw [Set.indicator_of_mem hx]
      exact (hM (s, x) ⟨⟨hs.1.le, hs.2.le⟩, hx⟩).trans (le_max_left M 0)
    · rw [Set.indicator_of_notMem hx]
      simp [E', dχ, coneWeight_eq_zero_outside (δ := δ) (R := R) hχ0 x₀ (t := s)
        (by linarith [hs.1]) hx, deriv_coneWeight_eq_zero_outside (δ := δ) (R := R) hχ0 x₀
        (t := s) (by linarith [hs.1]) hx]
  have hd_half : HasDerivAt (coneWaveEnergy χ δ R x₀ u) ((1 / 2 : ℝ) * ∫ x, E' t x) t := by
    rw [show coneWaveEnergy χ δ R x₀ u = fun s ↦ (1 / 2 : ℝ) * ∫ x, E s x from
      funext fun _ ↦ coneWaveEnergy_def _ _ _ _ _ _]; exact hd_int.const_mul (1 / 2 : ℝ)
  convert hd_half using 1
  let v x := coneWeight χ δ R x₀ t x * ut t x; let g2 x := v x * Δ (u t) x
  let g1 x := dχ t x * ((ut t x) ^ 2 + ‖gradient (u t) x‖ ^ 2)
  let g3 x := coneWeight χ δ R x₀ t x * ⟪gradient (u t) x, gradient (ut t) x⟫_ℝ
  let g4 x := dχ t x * (ut t x * ⟪gradient (u t) x, gradient (regDist δ x₀) x⟫_ℝ)
  have hv_c1 : ContDiff ℝ 1 v := (contDiff_coneWeight hχ hδ R x₀ t).mul (hut_t t)
  have hv_supp : HasCompactSupport v := (hasCompactSupport_coneWeight hχ0 δ R x₀ t).mul_right
  have hibp := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := volume) (hu_t t) hv_c1 hv_supp
  have hgrad_v : ∀ x, gradient v x = ut t x • (dχ t x • gradient (regDist δ x₀) x) +
      coneWeight χ δ R x₀ t x • gradient (ut t) x := fun x ↦ by
    have hadd : HasGradientAt (fun y ↦ regDist δ x₀ y + t - R) (gradient (regDist δ x₀) x) x := by
      rw [hasGradientAt_iff_hasFDerivAt, gradient_regDist hδ x₀ x]
      simpa [sub_eq_add_neg, add_assoc] using (hasGradientAt_iff_hasFDerivAt.mp
        (hasGradientAt_regDist hδ x₀ x)).fun_add (hasFDerivAt_const (t - R) x)
    have hgw : HasGradientAt (coneWeight χ δ R x₀ t) (dχ t x • gradient (regDist δ x₀) x) x :=
      hasGradientAt_comp hadd (hχ.differentiable (by simp) _).hasDerivAt
    exact (show HasGradientAt v (ut t x • (dχ t x • gradient (regDist δ x₀) x) +
        coneWeight χ δ R x₀ t x • gradient (ut t) x) x by
      rw [hasGradientAt_iff_hasFDerivAt]; convert (hasGradientAt_iff_hasFDerivAt.mp hgw).mul
        (hasGradientAt_iff_hasFDerivAt.mp ((hut_t t).differentiable (by simp) x).hasGradientAt)
        using 1; ext w; simp; ring).gradient
  have hsupp_dχ : HasCompactSupport (dχ t) := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ (R - t)) fun _ hx ↦
      by_contra fun hnot ↦ hx (deriv_coneWeight_eq_zero_outside hχ0 x₀ le_rfl hnot)
  have hcdχ : Continuous (dχ t) := (hχ.continuous_deriv (by simp)).comp
    (((contDiff_regDist hδ x₀).continuous.add continuous_const).sub continuous_const)
  have hcg := (hu_t t).continuous_gradient (by simp)
  have hT1 : Integrable g1 :=
    hcI (hcdχ.mul (((hut_t t).continuous.pow 2).add (hcg.norm.pow 2))) hsupp_dχ.mul_right
  have hT2 : Integrable g2 :=
    hcI (hv_c1.continuous.mul (hu_t t).continuous_laplacian) hv_supp.mul_right
  have hT3 : Integrable g3 := hcI ((contDiff_coneWeight hχ hδ R x₀ t).continuous.mul
    (hcg.inner ((hut_t t).continuous_gradient (by simp))))
    (hasCompactSupport_coneWeight hχ0 δ R x₀ t).mul_right
  have hT4 : Integrable g4 := hcI (hcdχ.mul ((hut_t t).continuous.mul (hcg.inner
    ((contDiff_regDist hδ x₀).continuous_gradient (by simp))))) hsupp_dχ.mul_right
  have hsplit : ∫ x, ⟪gradient (u t) x, gradient v x⟫_ℝ = (∫ x, g4 x) + ∫ x, g3 x := by
    rw [← integral_add hT4 hT3]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only [g3, g4]; rw [hgrad_v x, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right]; ring)
  have hT23 : Integrable (fun x ↦ 2 * g2 x + 2 * g3 x) := (hT2.const_mul 2).add (hT3.const_mul 2)
  have hE'_eq : ∫ x, E' t x = (∫ x, g1 x) + 2 * (∫ x, g2 x) + 2 * (∫ x, g3 x) := by
    rw [integral_congr_ae (Eventually.of_forall fun x ↦
        show E' t x = g1 x + (2 * g2 x + 2 * g3 x) by
          simp only [E', g1, g2, g3, v, ut, hwave t x]; ring),
      integral_add hT1 hT23, integral_add (hT2.const_mul 2) (hT3.const_mul 2),
      integral_const_mul, integral_const_mul]
    ring
  have hfinal : (1 / 2 : ℝ) * (∫ x, g1 x) - ∫ x, g4 x =
      ∫ x, dχ t x * ((1 / 2 : ℝ) * ((ut t x) ^ 2 + ‖gradient (u t) x‖ ^ 2) -
        ut t x * ⟪gradient (u t) x, gradient (regDist δ x₀) x⟫_ℝ) := by
    rw [← integral_const_mul, ← integral_sub (hT1.const_mul (1 / 2 : ℝ)) hT4]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [g1, g4]; ring)
  linarith [hibp, hsplit, hE'_eq, hfinal]

/-- Regularized backward light-cone energy monotonicity for `t ≥ 0`. -/
theorem coneWaveEnergy_le_initial {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ_deriv : ∀ s, deriv χ s ≤ 0) (hχ0 : ∀ s ≥ 0, χ s = 0) {δ R : ℝ} (hδ : 0 < δ)
    (x₀ : Euc) {u : ℝ → Euc → ℝ} (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x)
    {t : ℝ} (ht0 : 0 ≤ t) :
    coneWaveEnergy χ δ R x₀ u t ≤ coneWaveEnergy χ δ R x₀ u 0 := by
  refine (antitone_of_deriv_nonpos
    (fun s ↦ (hasDerivAt_coneWaveEnergy hχ hχ0 hδ R x₀ hu hwave s).differentiableAt)
    fun s ↦ ?_) ht0
  rw [(hasDerivAt_coneWaveEnergy hχ hχ0 hδ R x₀ hu hwave s).deriv]
  refine integral_nonpos_of_ae (Eventually.of_forall fun x ↦
    mul_nonpos_of_nonpos_of_nonneg (hχ_deriv _) ?_)
  have hcs : |deriv (fun τ ↦ u τ x) s * ⟪gradient (u s) x, gradient (regDist δ x₀) x⟫_ℝ| ≤
      |deriv (fun τ ↦ u τ x) s| * ‖gradient (u s) x‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (norm_gradient_regDist_le_one hδ x₀ x) (norm_nonneg _)))
      (abs_nonneg _)
  nlinarith [sq_nonneg (|deriv (fun τ ↦ u τ x) s| - ‖gradient (u s) x‖),
    sq_abs (deriv (fun τ ↦ u τ x) s),
    le_abs_self (deriv (fun τ ↦ u τ x) s * ⟪gradient (u s) x, gradient (regDist δ x₀) x⟫_ℝ), hcs]

/-- Domain-of-dependence uniqueness (finite speed of propagation) for the Euclidean wave
equation. -/
theorem wave_eq_zero_in_lightCone {R : ℝ} (x₀ : Euc) {u : ℝ → Euc → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hwave : ∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x)
    (h0 : ∀ x ∈ Metric.ball x₀ R, u 0 x = 0 ∧ deriv (fun s ↦ u s x) 0 = 0)
    {t : ℝ} (ht0 : 0 ≤ t) {x : Euc} (hx : x ∈ Metric.ball x₀ (R - t)) :
    u t x = 0 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx; let χ r := Real.smoothTransition (-r)
  have hχ : ContDiff ℝ 1 χ := (Real.smoothTransition.contDiff (n := 1)).comp contDiff_neg
  have hχ0 : ∀ s ≥ 0, χ s = 0 := fun _ hs ↦ Real.smoothTransition.zero_of_nonpos (by linarith)
  let δ := (R - t - ‖x - x₀‖) / 2; have hδ : 0 < δ := by dsimp [δ]; linarith
  have hE0 : coneWaveEnergy χ δ R x₀ u 0 = 0 := by
    rw [coneWaveEnergy_def]; suffices ∀ y, coneWeight χ δ R x₀ 0 y *
        ((deriv (fun s ↦ u s y) 0) ^ 2 + ‖gradient (u 0) y‖ ^ 2) = 0 by simp [this]
    intro y; by_cases hy : y ∈ Metric.ball x₀ R
    · have hev : u 0 =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz; exact (h0 z hz).1
      simp [(h0 y hy).2, gradient, hev.fderiv_eq, fderiv_const_apply]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hy
      rw [coneWeight_def, hχ0 _ (by linarith [norm_le_regDist δ x₀ y]), zero_mul]
  have hderiv_zero : ∀ s ∈ Icc (0 : ℝ) t, deriv (fun τ ↦ u τ x) s = 0 := fun s hs ↦ by
    have hle : coneWaveEnergy χ δ R x₀ u s ≤ 0 := hE0 ▸ coneWaveEnergy_le_initial hχ
      (fun _ ↦ Antitone.deriv_nonpos (fun _ _ h ↦ Real.smoothTransition.monotone (neg_le_neg h)))
      hχ0 hδ x₀ hu hwave hs.1
    let f : Euc → ℝ := fun y ↦ coneWeight χ δ R x₀ s y *
      ((deriv (fun τ ↦ u τ y) s) ^ 2 + ‖gradient (u s) y‖ ^ 2)
    have hf_nn : ∀ y, 0 ≤ f y := fun _ ↦ mul_nonneg (Real.smoothTransition.nonneg _) (by positivity)
    have hf_c : Continuous f := (contDiff_coneWeight hχ hδ R x₀ s).continuous.mul
      ((((contDiff_timeDeriv_uncurry hu).comp (contDiff_const.prodMk contDiff_id)).continuous.pow
        2).add (((hu.comp (contDiff_const.prodMk contDiff_id)).continuous_gradient
        (by simp)).norm.pow 2))
    have hnn : 0 ≤ ∫ y, f y := integral_nonneg hf_nn
    have hfx0 : f x = 0 := congrFun ((hf_c.ae_eq_iff_eq volume continuous_const).mp
      ((integral_eq_zero_iff_of_nonneg hf_nn (hf_c.integrable_of_hasCompactSupport
        (hasCompactSupport_coneWeight hχ0 δ R x₀ s).mul_right)).mp
        (by rw [coneWaveEnergy_def] at hle; linarith))) x
    have hreg : regDist δ x₀ x ≤ ‖x - x₀‖ + δ := (Real.sqrt_le_sqrt
      (by nlinarith [norm_nonneg (x - x₀)])).trans_eq (Real.sqrt_sq (by positivity))
    have hsum0 := (mul_eq_zero.mp hfx0).resolve_left (Real.smoothTransition.pos_of_pos
      (by dsimp [δ] at hreg ⊢; linarith [hs.2]) : 0 < coneWeight χ δ R x₀ s x).ne'
    exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖gradient (u s) x‖])
  have hdiff : Differentiable ℝ (fun τ ↦ u τ x) := fun τ ↦
    (hasDerivAt_timeEval (hu.differentiable (by simp)) τ x).differentiableAt
  have hconst : u t x = u 0 x := le_antisymm
    ((antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hdiff.continuous.continuousOn
      (fun s _ ↦ (hdiff s).differentiableWithinAt)
      (fun s hs ↦ (hderiv_zero s (interior_subset hs)).le)) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0)
    ((monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hdiff.continuous.continuousOn
      (fun s _ ↦ (hdiff s).differentiableWithinAt)
      (fun s hs ↦ (hderiv_zero s (interior_subset hs)).ge)) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0)
  rw [hconst]; exact (h0 x (by rw [Metric.mem_ball, dist_eq_norm]; linarith)).1

/-- Interior locality: two `C²` wave solutions with identical Cauchy data on
`Metric.ball x₀ R` agree identically on the backward light cone. -/
theorem wave_eq_on_lightCone_of_eq_initial {R : ℝ} (x₀ : Euc) {u v : ℝ → Euc → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hv : ContDiff ℝ 2 (Function.uncurry v))
    (hu_wave : ∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x)
    (hv_wave : ∀ t x, deriv (deriv (fun s ↦ v s x)) t = Δ (v t) x)
    (heq0 : ∀ x ∈ Metric.ball x₀ R,
      u 0 x = v 0 x ∧ deriv (fun s ↦ u s x) 0 = deriv (fun s ↦ v s x) 0)
    {t : ℝ} (ht0 : 0 ≤ t) {x : Euc} (hx : x ∈ Metric.ball x₀ (R - t)) :
    u t x = v t x := by
  let w s y := u s y - v s y; have hw_cd : ContDiff ℝ 2 (Function.uncurry w) := hu.sub hv
  have hdu : ∀ y τ, DifferentiableAt ℝ (fun r ↦ u r y) τ := fun y τ ↦
    (hasDerivAt_timeEval (hu.differentiable (by simp)) τ y).differentiableAt
  have hdv : ∀ y τ, DifferentiableAt ℝ (fun r ↦ v r y) τ := fun y τ ↦
    (hasDerivAt_timeEval (hv.differentiable (by simp)) τ y).differentiableAt
  have hw_wave : ∀ s y, deriv (deriv (fun τ ↦ w τ y)) s = Δ (w s) y := fun s y ↦ by
    rw [show deriv (fun τ ↦ w τ y) = fun τ ↦ deriv (fun r ↦ u r y) τ - deriv (fun r ↦ v r y) τ
      from funext fun τ ↦ deriv_fun_sub (hdu y τ) (hdv y τ), deriv_fun_sub
        (hasDerivAt_timeEval ((contDiff_timeDeriv_uncurry hu).differentiable (by simp)) s
          y).differentiableAt
        (hasDerivAt_timeEval ((contDiff_timeDeriv_uncurry hv).differentiable (by simp)) s
          y).differentiableAt, hu_wave s y, hv_wave s y]
    exact ((hu.comp (contDiff_const.prodMk contDiff_id)).contDiffAt.laplacian_sub
      (hv.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).symm
  exact sub_eq_zero.mp (wave_eq_zero_in_lightCone x₀ hw_cd hw_wave (fun y hy ↦
    ⟨sub_eq_zero.mpr (heq0 y hy).1, by
      rw [deriv_fun_sub (hdu y 0) (hdv y 0), sub_eq_zero]; exact (heq0 y hy).2⟩) ht0 hx)
end LightConeEnergy

/-! ### Part 3: Free-Space Semiclassical Weyl Volume Identity & Witnesses -/

section WeylVolumeAndWitnesses
local notation "Euc1" => EuclideanSpace ℝ (Fin 1)
/-- Free-space semiclassical phase-space Weyl volume identity for every dimension `d ≥ 1`. -/
theorem volume_ball_div_two_pi_pow {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 ≤ μ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) μ) / (2 * Real.pi) ^ d =
      (1 / ((4 * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (1 + (d : ℝ) / 2))) * μ ^ d := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGamma : 0 < Real.Gamma (1 + (d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) μ) =
      μ ^ d * (Real.sqrt Real.pi ^ d / Real.Gamma (1 + (d : ℝ) / 2)) := by
    rw [Measure.real, EuclideanSpace.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hμ, Fintype.card_fin, add_comm ((d : ℝ) / 2) 1,
      ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hGamma.le)]
  have hpow : (4 * Real.pi) ^ ((d : ℝ) / 2) = (2 * Real.sqrt Real.pi) ^ d := by
    rw [show (4 * Real.pi : ℝ) = (2 * Real.sqrt Real.pi) ^ (2 : ℕ) by
        rw [mul_pow, Real.sq_sqrt hpi.le]; ring,
      ← Real.rpow_natCast (2 * Real.sqrt Real.pi) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]
  have h2pi : (2 * Real.pi) ^ d = (2 * Real.sqrt Real.pi) ^ d * Real.sqrt Real.pi ^ d := by
    rw [← mul_pow, mul_assoc, Real.mul_self_sqrt hpi.le]
  rw [hvol, hpow, h2pi]
  have h1 : (2 * Real.sqrt Real.pi) ^ d ≠ 0 := by positivity
  have h2 : Real.sqrt Real.pi ^ d ≠ 0 := by positivity
  field_simp [h1, h2, hGamma.ne']

private lemma deriv_deriv_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a c t : ℝ) :
    deriv (deriv (fun s ↦ g (a + c * s))) t = c ^ 2 * deriv (deriv g) (a + c * t) := by
  have hlin : ∀ s, HasDerivAt (fun r : ℝ ↦ a + c * r) c s := fun s ↦ by
    simpa using (hasDerivAt_const s a).fun_add ((hasDerivAt_id' s).const_mul c)
  rw [show deriv (fun s ↦ g (a + c * s)) = fun s ↦ c * deriv g (a + c * s) from funext fun s ↦ by
    simpa [mul_comm] using (hasDerivAt_comp (hlin s)
      ((hg.differentiable (by simp) _).hasDerivAt)).deriv]
  convert ((hasDerivAt_comp (hlin t) ((((contDiff_succ_iff_deriv (n := 1)).mp
    hg).2.2.differentiable (by simp) _).hasDerivAt)).const_mul c).deriv using 1; ring

private lemma wave_eq_comp_affine {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (a c t : ℝ) (x : Euc1) :
    deriv (deriv (fun s ↦ g (x 0 + c * s + a))) t =
      c ^ 2 * Δ (fun y : Euc1 ↦ g (y 0 + c * t + a)) x := by
  let b := EuclideanSpace.basisFun (Fin 1) ℝ; let p := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let gt r := g ((c * t + a) + 1 * r)
  have hgt : ContDiff ℝ 2 gt := hg.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hlap : Δ (fun y : Euc1 ↦ g (y 0 + c * t + a)) x = deriv (deriv gt) (x 0) := by
    rw [show (fun y : Euc1 ↦ g (y 0 + c * t + a)) = gt ∘ p from funext fun y ↦ by
      dsimp [gt, p]; congr 1; ring, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        (((hgt.comp (p.contDiff (n := 2))).fderiv_right (m := 1) (by norm_num)).differentiable
          (by simp) x), Fin.sum_univ_one]
    have hf1 : ∀ y : Euc1, fderiv ℝ (gt ∘ p) y (b 0) = deriv gt (y 0) := fun y ↦ by
      have h1 := ((hgt.differentiable (by simp) (y 0)).hasDerivAt).comp_hasFDerivAt y p.hasFDerivAt
      rw [h1.fderiv]; simp [b, p, EuclideanSpace.basisFun_apply]
    rw [show (fun y : Euc1 ↦ fderiv ℝ (gt ∘ p) y (b 0)) = deriv gt ∘ p from
      funext hf1, ((((contDiff_succ_iff_deriv (n := 1)).mp hgt).2.2.differentiable (by simp)
        (x 0)).hasDerivAt.comp_hasFDerivAt x p.hasFDerivAt).fderiv]
    simp [b, p, EuclideanSpace.basisFun_apply]
  rw [show (fun s ↦ g (x 0 + c * s + a)) = fun s ↦ g ((x 0 + a) + c * s) from
    funext fun _ ↦ by ring_nf, deriv_deriv_comp_affine hg, hlap, deriv_deriv_comp_affine hg,
    one_pow, one_mul, show (c * t + a) + 1 * x 0 = (x 0 + a) + c * t by ring]

/-- Non-degenerate 1D traveling-wave witness satisfying the wave equation and light-cone
energy monotonicity. -/
theorem travelingWave_witness :
    let u : ℝ → Euc1 → ℝ := fun t x ↦ Real.cos (x 0 - t)
    ContDiff ℝ 2 (Function.uncurry u) ∧ (∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x) ∧
      coneWaveEnergy (fun s ↦ Real.smoothTransition (-s)) 1 2 0 u 1 ≤
        coneWaveEnergy (fun s ↦ Real.smoothTransition (-s)) 1 2 0 u 0 := by
  intro u
  have hu : ContDiff ℝ 2 (Function.uncurry u) := (Real.contDiff_cos (n := 2)).comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := 2)).comp contDiff_snd).sub
      contDiff_fst)
  have hw : ∀ t x, deriv (deriv (fun s ↦ u s x)) t = Δ (u t) x := fun t x ↦ by
    simpa [u, sub_eq_add_neg] using wave_eq_comp_affine (Real.contDiff_cos (n := 2)) 0 (-1) t x
  exact ⟨hu, hw, coneWaveEnergy_le_initial
    ((Real.smoothTransition.contDiff (n := 1)).comp contDiff_neg)
    (fun _ ↦ Antitone.deriv_nonpos (fun _ _ h ↦ Real.smoothTransition.monotone (neg_le_neg h)))
    (fun _ hs ↦ Real.smoothTransition.zero_of_nonpos (by linarith))
    zero_lt_one 0 hu hw zero_le_one⟩

/-- Explicit `ℓ²(ℕ)` witness for `spectralCosWave` and `spectralSinWave` with `ev k = (k + 1)²`. -/
theorem stdL2_spectralWave_witness :
    let b := HilbertBasis.stdL2Basis; let ev : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2
    spectralCosWave b ev (Real.pi / 2) (b 0) = 0 ∧ spectralSinWave b ev (Real.pi / 2) (b 0) = b 0 ∧
      spectralSinWave b ev (Real.pi / 2) (b 0) ≠ 0 ∧
      spectralCosWave b ev (Real.pi / 2 + Real.pi / 2) +
        spectralCosWave b ev (Real.pi / 2 - Real.pi / 2) =
        (2 : ℝ) • ((spectralCosWave b ev (Real.pi / 2)).comp
          (spectralCosWave b ev (Real.pi / 2))) ∧
      ∀ t : ℝ, spectralWaveEnergy b ev (b 0) (b 1) t = 2 := by
  intro b ev; have hev : ∀ k, 0 ≤ ev k := fun _ ↦ sq_nonneg _
  have hsin : spectralSinWave b ev (Real.pi / 2) (b 0) = b 0 := by
    rw [spectralSinWave_basis, show Real.sqrt (max (ev 0) 0) = 1 by simp [ev], mul_one,
      Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two,
      mul_div_cancel₀ _ (by positivity), one_smul]
  refine ⟨by rw [spectralCosWave_basis]; simp [ev, Real.cos_pi_div_two], hsin,
    fun h0 ↦ by rw [hsin] at h0; have := congrArg norm h0; simp [b.orthonormal.1 0] at this,
    spectralCosWave_add_add_sub b ev (Real.pi / 2) (Real.pi / 2), fun t ↦ by
      rw [spectralWaveEnergy_eq_initial_norms b hev (b.memHilbertScale_basis ev (1 / 2) 0) (b 1) t,
        b.hilbertScaleNorm_basis (hev 0) (1 / 2), b.orthonormal.1 1]; simp [ev]; norm_num⟩

/-- Sharpness witness: a `C²` speed-`2` wave solves `v_tt = 4 Δ v` with vanishing Cauchy
data on `Metric.ball 0 1`, yet is nonzero at `(t = 3/4, x = 0)` inside the unit light cone. -/
theorem speedTwo_violates_unitLightCone_witness :
    let v : ℝ → Euc1 → ℝ := fun t x ↦ Real.smoothTransition (x 0 + 2 * t - 1)
    ContDiff ℝ 2 (Function.uncurry v) ∧ (∀ t x, deriv (deriv (fun s ↦ v s x)) t = 4 * Δ (v t) x) ∧
      (∀ x ∈ Metric.ball (0 : Euc1) 1, v 0 x = 0 ∧ deriv (fun s ↦ v s x) 0 = 0) ∧
      (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) < 1 ∧ (0 : Euc1) ∈ Metric.ball 0 (1 - 3 / 4) ∧
      v (3 / 4) 0 ≠ 0 := by
  intro v
  refine ⟨(Real.smoothTransition.contDiff (n := 2)).comp
    (((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := 2)).comp contDiff_snd).add
      (contDiff_const.mul contDiff_fst)).sub contDiff_const),
    fun t x ↦ by simpa [v, sub_eq_add_neg, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      wave_eq_comp_affine (Real.smoothTransition.contDiff (n := 2)) (-1) 2 t x,
    fun x hx ↦ ?_, by norm_num, by norm_num, by simp [Metric.mem_ball]; norm_num,
    (Real.smoothTransition.pos_of_pos (by simp; norm_num)).ne'⟩
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0 : x 0 < 1 := (le_abs_self (x 0)).trans_lt
    (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 1)).trans_lt hx)
  refine ⟨Real.smoothTransition.zero_of_nonpos (by linarith), ?_⟩
  have hev : (fun s ↦ v s x) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds (by linarith : (0 : ℝ) < (1 - x 0) / 2)] with s hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [show s < (1 - x 0) / 2 from hs])
  rw [hev.deriv_eq, deriv_const]
end WeylVolumeAndWitnesses
end SpectralWave

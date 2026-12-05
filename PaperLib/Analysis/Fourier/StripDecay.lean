module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import PaperLib.Dynamics.Hamiltonian.StripFourierSolver
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Multidimensional Analytic Strips and Euclidean Fourier Tail Bounds

Banach-space-valued periodic holomorphic strip Fourier decay and Euclidean lattice shell and
exponential-polynomial tail bounds on $\mathbb{Z}^d$ (proved under standard Lean axioms):
- **Euclidean lattice frequency norm** (`PaperLib.Fourier.euclidFreqNorm`):
  $|k|_2 = \sqrt{\sum_{i=1}^d k_i^2}$ on `Fin d → ℤ`, `EuclideanSpace ℝ (Fin d)` norm bridge,
  `Dynamics.intL1Norm` bounds, triangle inequalities, and `UnitAddTorus.periodicFreqSq` scaling.
- **Banach-space-valued complex-strip Fourier decay** (`PaperLib.Fourier.stripCoeff`): vector-valued
  Fourier coefficients on $(0, 1]^d$, CLM commutation, `Dynamics.stripFourierCoeff` and
  `UnitAddTorus.mFourierCoeff` bridges, real-slice periodicity lifting, and exact-constant strip
  decay via Hahn–Banach.
- **Euclidean lattice shells and tail bounds** (`PaperLib.Fourier.euclidShell`): unit-width shells,
  arbitrary-dimension shell counting via Euclidean ball volumes, general exponential tail bound,
  and Bessel-weighted exponential-polynomial tail decay.
- **Dimension-free strip witnesses and sharpness** (`PaperLib.Fourier.stripCos`,
  `PaperLib.Fourier.periodicStep`): non-constant holomorphic strip witness and bounded periodic
  step profile refuting exponential decay for any $d \ge 1$.

## Main declarations
* `PaperLib.Fourier.euclidFreqNorm`, `PaperLib.Fourier.euclidFreqNorm_le_intL1Norm`,
  `PaperLib.Fourier.intL1Norm_le_sqrt_mul_euclidFreqNorm`, `PaperLib.Fourier.euclidFreqNorm_add_le`,
  `PaperLib.Fourier.euclidFreqNorm_sub_le`,
  `PaperLib.Fourier.periodicFreqSq_eq_mul_euclidFreqNorm_sq`
* `PaperLib.Fourier.stripCoeff`, `PaperLib.Fourier.map_stripCoeff`,
  `PaperLib.Fourier.stripCoeff_complex_eq_stripFourierCoeff`,
  `PaperLib.Fourier.stripCoeff_torusLift_eq_mFourierCoeff`,
  `PaperLib.Fourier.isTwoPiPeriodicOnC_of_real_periodic`,
  `PaperLib.Fourier.norm_stripCoeff_le_exp_neg_intL1Norm`,
  `PaperLib.Fourier.norm_stripCoeff_le_exp_neg_euclidFreqNorm`
* `PaperLib.Fourier.euclidShell`, `PaperLib.Fourier.card_euclidShell_le`,
  `PaperLib.Fourier.exists_card_euclidShell_le`,
  `PaperLib.Fourier.summable_exp_neg_mul_euclidFreqNorm`,
  `PaperLib.Fourier.exists_tsum_exp_neg_euclidFreqNorm_gt_le`,
  `PaperLib.Fourier.exists_one_add_rpow_mul_exp_neg_le`,
  `PaperLib.Fourier.summable_rpow_mul_exp_neg_euclidFreqNorm`,
  `PaperLib.Fourier.exists_tsum_rpow_mul_exp_neg_euclidFreqNorm_gt_le`
* `PaperLib.Fourier.stripCos`, `PaperLib.Fourier.periodicStep`,
  `PaperLib.Fourier.not_exists_exp_decay_stripCoeff_periodicStep`

## References
* L. Grafakos, *Classical Fourier Analysis*, Graduate Texts in Mathematics, Springer, 2014.
* Y. Katznelson, *An Introduction to Harmonic Analysis*, Cambridge University Press, 2004.
* W. Rudin, *Fourier Analysis on Groups*, Wiley, 1990.
* L. N. Trefethen and J. A. C. Weideman, *The Exponentially Convergent Trapezoidal Rule*,
  SIAM Review 56 (2014), 385–458.
-/

public section
noncomputable section
open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal
namespace PaperLib.Fourier

/-! ### 1. Euclidean Lattice Frequency Norm -/
section EuclidFreqNorm
/-- The Euclidean lattice frequency norm $|k|_2 = \sqrt{\sum_{i=1}^d k_i^2}$ of $k : \mathrm{Fin}\,d
\to \mathbb{Z}$. -/
def euclidFreqNorm {d : ℕ} (k : Fin d → ℤ) : ℝ := Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2)

/-- Definitional formula for `PaperLib.Fourier.euclidFreqNorm`. -/
theorem euclidFreqNorm_def {d : ℕ} (k : Fin d → ℤ) :
    euclidFreqNorm k = Real.sqrt (∑ i : Fin d, (k i : ℝ) ^ 2) := by rfl

private def euclidVec {d : ℕ} (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ)

private lemma euclidVec_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) : euclidVec k i = (k i : ℝ) := rfl

private lemma euclidVec_add {d : ℕ} (k l : Fin d → ℤ) :
    euclidVec (k + l) = euclidVec k + euclidVec l := by ext i; simp [euclidVec_apply]

private lemma euclidVec_sub {d : ℕ} (k l : Fin d → ℤ) :
    euclidVec (k - l) = euclidVec k - euclidVec l := by ext i; simp [euclidVec_apply]

/-- `PaperLib.Fourier.euclidFreqNorm k` coincides with the norm of `(k_1, \dots, k_d)` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toLp_intCast_eq_euclidFreqNorm {d : ℕ} (k : Fin d → ℤ) :
    ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i ↦ (k i : ℝ))‖ = euclidFreqNorm k := by
  rw [EuclideanSpace.norm_eq, euclidFreqNorm_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖(k i : ℝ)‖ ^ 2 = (k i : ℝ) ^ 2; rw [Real.norm_eq_abs, sq_abs]

private lemma norm_euclidVec {d : ℕ} (k : Fin d → ℤ) : ‖euclidVec k‖ = euclidFreqNorm k :=
  norm_toLp_intCast_eq_euclidFreqNorm k

/-- The Euclidean lattice frequency norm of the zero multi-index is $0$. -/
@[simp, grind =] theorem euclidFreqNorm_zero {d : ℕ} : euclidFreqNorm (0 : Fin d → ℤ) = 0 := by
  simp [euclidFreqNorm_def]

/-- The Euclidean lattice frequency norm is invariant under negation. -/
@[simp, grind =] theorem euclidFreqNorm_neg {d : ℕ} (k : Fin d → ℤ) :
    euclidFreqNorm (-k) = euclidFreqNorm k := by simp [euclidFreqNorm_def]

/-- The Euclidean lattice frequency norm is always nonnegative. -/
theorem euclidFreqNorm_nonneg {d : ℕ} (k : Fin d → ℤ) : 0 ≤ euclidFreqNorm k := by
  rw [euclidFreqNorm_def]; exact Real.sqrt_nonneg _

/-- Squaring `Fourier.euclidFreqNorm k` recovers $\sum_{i=1}^d k_i^2$. -/
theorem euclidFreqNorm_sq {d : ℕ} (k : Fin d → ℤ) :
    euclidFreqNorm k ^ 2 = ∑ i : Fin d, (k i : ℝ) ^ 2 := by
  rw [euclidFreqNorm_def]; exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `PaperLib.Fourier.euclidFreqNorm k` vanishes if and only if $k = 0$. -/
@[simp, grind =] theorem euclidFreqNorm_eq_zero {d : ℕ} {k : Fin d → ℤ} :
    euclidFreqNorm k = 0 ↔ k = 0 := by
  rw [← norm_euclidVec, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ Int.cast_eq_zero.mp (by rw [← euclidVec_apply, h]; rfl), ?_⟩
  rintro rfl; ext i; simp [euclidVec_apply]

/-- Every nonzero integer wavevector $k \ne 0$ has strictly positive Euclidean frequency norm. -/
theorem euclidFreqNorm_pos_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < euclidFreqNorm k := by
  exact lt_of_le_of_ne (euclidFreqNorm_nonneg k) (Ne.symm (euclidFreqNorm_eq_zero.not.mpr hk))

/-- Every nonzero integer wavevector $k \ne 0$ satisfies $1 \le |k|_2$. -/
theorem one_le_euclidFreqNorm_of_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    1 ≤ euclidFreqNorm k := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ 0 := by by_contra h; push Not at h; exact hk (funext h)
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  simpa [euclidFreqNorm_def] using Real.sqrt_le_sqrt ((one_le_pow₀ h1).trans
    ((sq_abs (k i : ℝ)).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))))

/-- Each coordinate magnitude $|k_i|$ is bounded above by `PaperLib.Fourier.euclidFreqNorm k`. -/
theorem abs_coord_le_euclidFreqNorm {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ euclidFreqNorm k := by
  rw [← Real.sqrt_sq_eq_abs, euclidFreqNorm_def]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hs0 : 0 ≤ ∑ i ∈ s, f i :=
        Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hcross : 0 ≤ 2 * f a * ∑ i ∈ s, f i := by positivity
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]; linarith

/-- The Euclidean frequency norm is bounded above by `Dynamics.intL1Norm`: $|k|_2 \le |k|_1$. -/
theorem euclidFreqNorm_le_intL1Norm {d : ℕ} (k : Fin d → ℤ) :
    euclidFreqNorm k ≤ (Dynamics.intL1Norm k : ℝ) := by
  rw [euclidFreqNorm_def, Dynamics.cast_intL1Norm]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  exact (Finset.sum_congr rfl fun i _ ↦ (sq_abs (k i : ℝ)).symm).trans_le
    (sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ abs_nonneg _)

/-- Cauchy–Schwarz bound $|k|_1 \le \sqrt{d}\,|k|_2$ between lattice $\ell^1$ and $\ell^2$ norms. -/
theorem intL1Norm_le_sqrt_mul_euclidFreqNorm {d : ℕ} (k : Fin d → ℤ) :
    (Dynamics.intL1Norm k : ℝ) ≤ Real.sqrt d * euclidFreqNorm k := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
    (fun i ↦ |(k i : ℝ)|)
  rw [euclidFreqNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.le_sqrt_of_sq_le ?_
  rw [Dynamics.cast_intL1Norm]; simpa [sq_abs] using hcs

/-- Triangle inequality for `PaperLib.Fourier.euclidFreqNorm` under lattice addition. -/
theorem euclidFreqNorm_add_le {d : ℕ} (k l : Fin d → ℤ) :
    euclidFreqNorm (k + l) ≤ euclidFreqNorm k + euclidFreqNorm l := by
  rw [← norm_euclidVec, ← norm_euclidVec, ← norm_euclidVec, euclidVec_add]; exact norm_add_le _ _

/-- Triangle inequality for `PaperLib.Fourier.euclidFreqNorm` under lattice subtraction. -/
theorem euclidFreqNorm_sub_le {d : ℕ} (k l : Fin d → ℤ) :
    euclidFreqNorm (k - l) ≤ euclidFreqNorm k + euclidFreqNorm l := by
  rw [← norm_euclidVec, ← norm_euclidVec, ← norm_euclidVec, euclidVec_sub]; exact norm_sub_le _ _

/-- Reverse triangle inequality `||k|_2 - |l|_2| ≤ |k - l|_2` for
`PaperLib.Fourier.euclidFreqNorm`. -/
theorem abs_euclidFreqNorm_sub_le {d : ℕ} (k l : Fin d → ℤ) :
    |euclidFreqNorm k - euclidFreqNorm l| ≤ euclidFreqNorm (k - l) := by
  rw [← norm_euclidVec, ← norm_euclidVec, ← norm_euclidVec, euclidVec_sub]
  exact abs_norm_sub_norm_le _ _

/-- Scaling relation $|2\pi k / L|^2 = (2\pi / L)^2 |k|_2^2$ for `UnitAddTorus.periodicFreqSq`. -/
theorem periodicFreqSq_eq_mul_euclidFreqNorm_sq {d : ℕ} (L : ℝ) (k : Fin d → ℤ) :
    UnitAddTorus.periodicFreqSq L k = (2 * Real.pi / L) ^ 2 * euclidFreqNorm k ^ 2 := by
  rw [UnitAddTorus.periodicFreqSq_def, euclidFreqNorm_sq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end EuclidFreqNorm

/-! ### 2. Banach-Space-Valued Periodic Holomorphic Strip Decay -/

section StripCoeff
variable {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The $k$-th Fourier coefficient of $g : (\mathrm{Fin}\,d \to \mathbb{C}) \to E$ integrated over
$(0, 1]^d$: $\hat{g}_k = \int_{(0, 1]^d} e^{-2\pi i k \cdot x}\,g(2\pi x)\,dx$. -/
def stripCoeff (g : (Fin d → ℂ) → E) (k : Fin d → ℤ) : E :=
  ∫ x in Dynamics.unitCube (Fin d),
    Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
      g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))

/-- Definitional formula for `PaperLib.Fourier.stripCoeff`. -/
theorem stripCoeff_def (g : (Fin d → ℂ) → E) (k : Fin d → ℤ) :
    stripCoeff g k = ∫ x in Dynamics.unitCube (Fin d),
      Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) := by rfl

/-- All Fourier coefficients of the zero function vanish. -/
@[simp, grind =] theorem stripCoeff_zero_fun (k : Fin d → ℤ) :
    stripCoeff (fun _ : Fin d → ℂ ↦ (0 : E)) k = 0 := by simp [stripCoeff_def]

/-- The zeroth Fourier coefficient of a constant vector $v \in E$ equals $v$. -/
@[simp] theorem stripCoeff_const_zero [CompleteSpace E] (v : E) :
    stripCoeff (fun _ : Fin d → ℂ ↦ v) (0 : Fin d → ℤ) = v := by simp [stripCoeff_def]

/-- `PaperLib.Fourier.stripCoeff` commutes with complex scalar multiplication. -/
theorem stripCoeff_smul (c : ℂ) (g : (Fin d → ℂ) → E) (k : Fin d → ℤ) :
    stripCoeff (fun z ↦ c • g z) k = c • stripCoeff g k := by
  rw [stripCoeff_def, stripCoeff_def, ← MeasureTheory.integral_smul]
  exact MeasureTheory.setIntegral_congr_fun
    (by rw [Dynamics.unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    fun _ _ ↦ smul_comm _ c _

/-- Negating the input map negates `PaperLib.Fourier.stripCoeff`. -/
theorem stripCoeff_neg (g : (Fin d → ℂ) → E) (k : Fin d → ℤ) :
    stripCoeff (-g) k = -stripCoeff g k := by
  simpa [Pi.neg_def] using stripCoeff_smul (-1 : ℂ) g k

private lemma fourierMode_twoPi_eq_mFourier (k : Fin d → ℤ) (x : Fin d → ℝ) :
    Dynamics.fourierMode k (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) =
      UnitAddTorus.mFourier k (fun i ↦ (x i : AddCircle (1 : ℝ))) := by
  rw [Dynamics.fourierMode_def, UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hcoord : ∀ i : Fin d, fourier (k i) (x i : AddCircle (1 : ℝ)) =
      Complex.exp (Complex.I * ((k i : ℂ) * ((2 * Real.pi * x i : ℝ) : ℂ))) := fun i ↦ by
    rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    congr 1; push_cast; ring
  simp_rw [hcoord, ← Complex.exp_sum, Finset.mul_sum]

private lemma integrableOn_stripCoeff_of_continuous_real {g : (Fin d → ℂ) → E}
    (hg : Continuous fun x : Fin d → ℝ ↦ g (Dynamics.ofRealVec x)) (k : Fin d → ℤ) :
    IntegrableOn (fun x : Fin d → ℝ ↦
      Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) (Dynamics.unitCube (Fin d)) volume := by
  have hm_cont : Continuous (fun x : Fin d → ℝ ↦
      Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) := by
    rw [show (fun x : Fin d → ℝ ↦
        Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) =
      fun x ↦ UnitAddTorus.mFourier (-k) (fun i ↦ (x i : AddCircle (1 : ℝ))) from
        funext (fourierMode_twoPi_eq_mFourier (-k))]
    exact (UnitAddTorus.mFourier (-k)).continuous.comp
      (continuous_pi fun i ↦ continuous_quotient_mk'.comp (continuous_apply i))
  have hg_cont : Continuous (fun x : Fin d → ℝ ↦ g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) :=
    hg.comp (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i))
  exact ((hm_cont.smul hg_cont).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (by rw [Dynamics.unitCube_def]; exact Set.pi_mono fun _ _ ↦ Set.Ioc_subset_Icc_self)

/-- Additivity of `PaperLib.Fourier.stripCoeff` for functions continuous along the real slice. -/
theorem stripCoeff_add {g h : (Fin d → ℂ) → E}
    (hg : Continuous fun x : Fin d → ℝ ↦ g (Dynamics.ofRealVec x))
    (hh : Continuous fun x : Fin d → ℝ ↦ h (Dynamics.ofRealVec x)) (k : Fin d → ℤ) :
    stripCoeff (g + h) k = stripCoeff g k + stripCoeff h k := by
  rw [stripCoeff_def, stripCoeff_def, stripCoeff_def, show (fun x : Fin d → ℝ ↦
      Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        (g + h) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) =
      (fun x ↦ Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) +
      (fun x ↦ Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        h (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) by ext x; simp [smul_add]]
  exact MeasureTheory.integral_add (integrableOn_stripCoeff_of_continuous_real hg k)
    (integrableOn_stripCoeff_of_continuous_real hh k)

/-- Subtraction formula for `PaperLib.Fourier.stripCoeff` for functions continuous along the real
slice. -/
theorem stripCoeff_sub {g h : (Fin d → ℂ) → E}
    (hg : Continuous fun x : Fin d → ℝ ↦ g (Dynamics.ofRealVec x))
    (hh : Continuous fun x : Fin d → ℝ ↦ h (Dynamics.ofRealVec x)) (k : Fin d → ℤ) :
    stripCoeff (g - h) k = stripCoeff g k - stripCoeff h k := by
  rw [sub_eq_add_neg, stripCoeff_add hg (by simpa [Pi.neg_def] using hh.neg) k,
    stripCoeff_neg, sub_eq_add_neg]

/-- Continuous $\mathbb{C}$-linear maps commute with `PaperLib.Fourier.stripCoeff` when the
real-slice restriction of $g$ is continuous. -/
theorem map_stripCoeff [CompleteSpace E] [CompleteSpace F] (φ : E →L[ℂ] F)
    {g : (Fin d → ℂ) → E} (hg : Continuous fun x : Fin d → ℝ ↦ g (Dynamics.ofRealVec x))
    (k : Fin d → ℤ) : φ (stripCoeff g k) = stripCoeff (φ ∘ g) k := by
  rw [stripCoeff_def, stripCoeff_def]
  have hcomm : ∫ x in Dynamics.unitCube (Fin d),
      φ (Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) =
      φ (∫ x in Dynamics.unitCube (Fin d),
        Dynamics.fourierMode (-k) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
          g (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) :=
    (φ.restrictScalars ℝ).integral_comp_comm (integrableOn_stripCoeff_of_continuous_real hg k)
  rw [← hcomm]
  exact MeasureTheory.setIntegral_congr_fun
    (by rw [Dynamics.unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    fun _ _ ↦ φ.map_smul _ _

/-- For complex-valued functions ($E = \mathbb{C}$), `PaperLib.Fourier.stripCoeff` coincides with
`Dynamics.stripFourierCoeff`. -/
theorem stripCoeff_complex_eq_stripFourierCoeff (g : (Fin d → ℂ) → ℂ) (k : Fin d → ℤ) :
    stripCoeff g k = Dynamics.stripFourierCoeff g k := by
  rw [stripCoeff_def, Dynamics.stripFourierCoeff_def]
  exact MeasureTheory.setIntegral_congr_fun
    (by rw [Dynamics.unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    fun _ _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Bridge to `UnitAddTorus.mFourierCoeff`: pulling $f : \mathrm{UnitAddTorus}\,(\mathrm{Fin}\,d)
\to E$ back via $z \mapsto (\mathrm{Re}(z_i) / (2\pi) \bmod 1)_i$ identifies
`PaperLib.Fourier.stripCoeff` with `UnitAddTorus.mFourierCoeff f k`. -/
theorem stripCoeff_torusLift_eq_mFourierCoeff (f : UnitAddTorus (Fin d) → E) (k : Fin d → ℤ) :
    stripCoeff (fun z : Fin d → ℂ ↦
      f (fun i ↦ (((z i).re / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) k =
      UnitAddTorus.mFourierCoeff f k := by
  rw [stripCoeff_def, UnitAddTorus.mFourierCoeff_eq_integral f k (0 : Fin d → ℝ),
    show {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin d → ℝ) i) ((0 : Fin d → ℝ) i + 1)} =
      Dynamics.unitCube (Fin d) by ext x; simp [Dynamics.mem_unitCube_iff]]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine MeasureTheory.setIntegral_congr_fun
    (by rw [Dynamics.unitCube_def]; exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
    fun x _ ↦ ?_
  have harg : (fun i : Fin d ↦
      (((((2 * Real.pi * x i : ℝ) : ℂ).re / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)))) =
      fun i ↦ (x i : AddCircle (1 : ℝ)) := by
    ext i; rw [Complex.ofReal_re, mul_div_cancel_left₀ (x i) h2pi]
  rw [fourierMode_twoPi_eq_mFourier (-k) x, harg]

/-- **Real-slice periodicity lifting**: if $g : (\mathrm{Fin}\,d \to \mathbb{C}) \to E$ is complex
differentiable on `Dynamics.complexStrip (Fin d) δ` ($\delta > 0$) and $2\pi\mathbb{Z}^d$-periodic
along the real slice, then $g$ is $2\pi\mathbb{Z}^d$-periodic on `Dynamics.complexStrip (Fin d) δ`.
-/
theorem isTwoPiPeriodicOnC_of_real_periodic {δ : ℝ} (hδ : 0 < δ)
    {g : (Fin d → ℂ) → E} (hg_diff : DifferentiableOn ℂ g (Dynamics.complexStrip (Fin d) δ))
    (hg_real_per : ∀ (x : Fin d → ℝ) (ℓ : Fin d → ℤ),
      g (Dynamics.ofRealVec x + Dynamics.twoPiLatticeComplex ℓ) = g (Dynamics.ofRealVec x)) :
    Dynamics.IsTwoPiPeriodicOnC g (Dynamics.complexStrip (Fin d) δ) := by
  rw [Dynamics.isTwoPiPeriodicOnC_iff]; intro z hz ℓ
  obtain ⟨φ, -, hφ_eq⟩ := exists_dual_vector'' ℂ (g (z + Dynamics.twoPiLatticeComplex ℓ) - g z)
  have hdiff_shift : DifferentiableOn ℂ (fun w ↦ g (w + Dynamics.twoPiLatticeComplex ℓ))
      (Dynamics.complexStrip (Fin d) δ) := fun w hw ↦ by
    have hw_shift := Dynamics.add_twoPiLatticeComplex_mem_complexStrip hw ℓ
    exact (((hg_diff _ hw_shift).differentiableAt
      ((Dynamics.isOpen_complexStrip δ).mem_nhds hw_shift)).comp w
        (differentiableAt_id.add_const _)).differentiableWithinAt
  have hscalar_zero := Dynamics.eq_zero_on_complexStrip_of_real_zero hδ
    (φ.differentiable.comp_differentiableOn (hdiff_shift.sub hg_diff)) fun x ↦ by
      simp only [Function.comp_apply, Pi.sub_apply]; rw [hg_real_per x ℓ, sub_self, map_zero]
  have hz0 := congrArg norm (hscalar_zero z hz)
  simp only [Function.comp_apply, Pi.sub_apply] at hz0
  rw [hφ_eq, norm_algebraMap', Real.norm_of_nonneg (norm_nonneg _), norm_zero] at hz0
  exact sub_eq_zero.mp (norm_eq_zero.mp hz0)

private lemma continuous_realSlice_of_differentiableOn_strip {δ : ℝ} (hδ : 0 < δ)
    {g : (Fin d → ℂ) → E} (hg_diff : DifferentiableOn ℂ g (Dynamics.complexStrip (Fin d) δ)) :
    Continuous (fun x : Fin d → ℝ ↦ g (Dynamics.ofRealVec x)) :=
  hg_diff.continuousOn.comp_continuous (Dynamics.ofRealVecCLM (Fin d)).continuous fun x ↦
    Dynamics.ofRealVec_mem_complexStrip hδ x

/-- **Dimension-free complex-strip $\ell^1$ Fourier decay**: if $g : (\mathrm{Fin}\,d \to
\mathbb{C}) \to E$ is complex differentiable, $2\pi\mathbb{Z}^d$-periodic, and bounded by $M$ on
`Dynamics.complexStrip (Fin d) δ` ($\delta > 0$), then $\|\hat{g}_k\|_E \le M e^{-\delta |k|_1}$. -/
theorem norm_stripCoeff_le_exp_neg_intL1Norm [CompleteSpace E] {δ M : ℝ} (hδ : 0 < δ)
    {g : (Fin d → ℂ) → E} (hg_diff : DifferentiableOn ℂ g (Dynamics.complexStrip (Fin d) δ))
    (hg_per : Dynamics.IsTwoPiPeriodicOnC g (Dynamics.complexStrip (Fin d) δ))
    (hg_bd : ∀ z ∈ Dynamics.complexStrip (Fin d) δ, ‖g z‖ ≤ M) (k : Fin d → ℤ) :
    ‖stripCoeff g k‖ ≤ M * Real.exp (-δ * (Dynamics.intL1Norm k : ℝ)) := by
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' ℂ (stripCoeff g k)
  have hg_cont := continuous_realSlice_of_differentiableOn_strip hδ hg_diff
  have hφ_coeff : φ (stripCoeff g k) = Dynamics.stripFourierCoeff (φ ∘ g) k := by
    rw [map_stripCoeff φ hg_cont k, stripCoeff_complex_eq_stripFourierCoeff]
  have hφg_per : Dynamics.IsTwoPiPeriodicOnC (φ ∘ g) (Dynamics.complexStrip (Fin d) δ) := by
    rw [Dynamics.isTwoPiPeriodicOnC_iff] at hg_per ⊢
    exact fun z hz ℓ ↦ congrArg φ (hg_per z hz ℓ)
  have hφg_bd : ∀ z ∈ Dynamics.complexStrip (Fin d) δ, ‖(φ ∘ g) z‖ ≤ M := fun z hz ↦
    (φ.le_opNorm (g z)).trans
      ((mul_le_mul hφ_norm (hg_bd z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
  have hscalar := Dynamics.norm_stripFourierCoeff_le hδ
    (φ.differentiable.comp_differentiableOn hg_diff) hφg_per hφg_bd k
  have hφ_norm_eq : ‖φ (stripCoeff g k)‖ = ‖stripCoeff g k‖ := by
    rw [hφ_val, norm_algebraMap', Real.norm_of_nonneg (norm_nonneg _)]
  rwa [← hφ_norm_eq, hφ_coeff]

/-- **Dimension-free complex-strip Euclidean Fourier decay**: if $g : (\mathrm{Fin}\,d \to
\mathbb{C}) \to E$ is complex differentiable, $2\pi\mathbb{Z}^d$-periodic, and bounded by $M$ on
`Dynamics.complexStrip (Fin d) δ` ($\delta > 0$), then $\|\hat{g}_k\|_E \le M e^{-\delta |k|_2}$. -/
theorem norm_stripCoeff_le_exp_neg_euclidFreqNorm [CompleteSpace E] {δ M : ℝ} (hδ : 0 < δ)
    {g : (Fin d → ℂ) → E} (hg_diff : DifferentiableOn ℂ g (Dynamics.complexStrip (Fin d) δ))
    (hg_per : Dynamics.IsTwoPiPeriodicOnC g (Dynamics.complexStrip (Fin d) δ))
    (hg_bd : ∀ z ∈ Dynamics.complexStrip (Fin d) δ, ‖g z‖ ≤ M) (k : Fin d → ℤ) :
    ‖stripCoeff g k‖ ≤ M * Real.exp (-δ * euclidFreqNorm k) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg_bd _ (Dynamics.ofRealVec_mem_complexStrip hδ 0))
  refine (norm_stripCoeff_le_exp_neg_intL1Norm hδ hg_diff hg_per hg_bd k).trans ?_
  have hle := mul_le_mul_of_nonneg_left (euclidFreqNorm_le_intL1Norm k) hδ.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM
end StripCoeff

/-! ### 3. Euclidean Lattice Shell Counting and Exponential-Polynomial Tail Sums -/

section EuclidShell

/-- The $m$-th unit-width Euclidean spherical lattice shell
$\mathcal{S}_{d, m} = \{k \in \mathbb{Z}^d : m < |k|_2 \le m + 1\}$. -/
def euclidShell (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ)).filter
    fun k ↦ (m : ℝ) < euclidFreqNorm k ∧ euclidFreqNorm k ≤ (m : ℝ) + 1

/-- Definitional formula for `PaperLib.Fourier.euclidShell`. -/
theorem euclidShell_def (d m : ℕ) :
    euclidShell d m =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(m + 1 : ℤ)) (m + 1 : ℤ)).filter
        fun k ↦ (m : ℝ) < euclidFreqNorm k ∧ euclidFreqNorm k ≤ (m : ℝ) + 1 := by rfl

/-- Exact membership characterization for `PaperLib.Fourier.euclidShell`. -/
@[simp, grind =] theorem mem_euclidShell_iff {d m : ℕ} {k : Fin d → ℤ} :
    k ∈ euclidShell d m ↔ (m : ℝ) < euclidFreqNorm k ∧ euclidFreqNorm k ≤ (m : ℝ) + 1 := by
  rw [euclidShell_def, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_Icc]
  have habs : |(k i : ℝ)| ≤ ((m + 1 : ℤ) : ℝ) :=
    (abs_coord_le_euclidFreqNorm k i).trans (h.2.trans_eq (by push_cast; ring))
  exact abs_le.mp (by exact_mod_cast habs)

/-- The origin $0$ does not belong to any Euclidean lattice shell
`PaperLib.Fourier.euclidShell d m`. -/
theorem zero_notMem_euclidShell (d m : ℕ) : (0 : Fin d → ℤ) ∉ euclidShell d m := by
  rw [mem_euclidShell_iff, euclidFreqNorm_zero]
  exact fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, h.1]

/-- Distinct Euclidean lattice shells are pairwise disjoint. -/
theorem pairwiseDisjoint_euclidShell (d : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (euclidShell d) := by
  intro m₁ _ m₂ _ hne; change Disjoint (euclidShell d m₁) (euclidShell d m₂)
  rw [Finset.disjoint_left]; intro k hk₁ hk₂
  rw [mem_euclidShell_iff] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hk₁.2, hk₂.1]
  · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith [hk₂.2, hk₁.1]

private def latticeUnitCube {d : ℕ} (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, (k i : ℝ) ≤ x i ∧ x i < (k i : ℝ) + 1}

private lemma measurableSet_latticeUnitCube {d : ℕ} (k : Fin d → ℤ) :
    MeasurableSet (latticeUnitCube k) := by
  have heq : latticeUnitCube k = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹'
      (Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1)) := by
    ext x; simp [latticeUnitCube]
  rw [heq]
  exact (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

private lemma volume_latticeUnitCube {d : ℕ} (k : Fin d → ℤ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) (latticeUnitCube k) = 1 := by
  have hpre : (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      (latticeUnitCube k) = Set.univ.pi fun i : Fin d ↦ Set.Ico (k i : ℝ) ((k i : ℝ) + 1) := by
    ext x; simp [latticeUnitCube]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
    (measurableSet_latticeUnitCube k).nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

private lemma pairwiseDisjoint_latticeUnitCube (d : ℕ) :
    (Set.univ : Set (Fin d → ℤ)).PairwiseDisjoint latticeUnitCube := by
  intro k₁ _ k₂ _ hne; change Disjoint (latticeUnitCube k₁) (latticeUnitCube k₂)
  rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
  have h1 : ((k₁ i : ℤ) : ℝ) < ((k₂ i + 1 : ℤ) : ℝ) := by push_cast; linarith [(hx₁ i).1, (hx₂ i).2]
  have h2 : ((k₂ i : ℤ) : ℝ) < ((k₁ i + 1 : ℤ) : ℝ) := by push_cast; linarith [(hx₂ i).1, (hx₁ i).2]
  have := Int.cast_lt.mp h1; have := Int.cast_lt.mp h2; omega

private lemma norm_sub_euclidVec_le_sqrt {d : ℕ} {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ latticeUnitCube k) : ‖x - euclidVec k‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hcoord : ∀ i : Fin d, ‖(x - euclidVec k) i‖ ^ 2 ≤ 1 := fun i ↦ by
    have hlo : (k i : ℝ) ≤ x i := (hx i).1; have hhi : x i < (k i : ℝ) + 1 := (hx i).2
    change ‖x i - (k i : ℝ)‖ ^ 2 ≤ 1; rw [Real.norm_eq_abs, sq_abs, sq_le_one_iff_abs_le_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i

private lemma latticeUnitCube_subset_annulus {d m : ℕ} {k : Fin d → ℤ} (hk : k ∈ euclidShell d m) :
    latticeUnitCube k ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) + 1 + Real.sqrt d) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((m : ℝ) - Real.sqrt d) := by
  rw [mem_euclidShell_iff, ← norm_euclidVec] at hk; intro x hx
  have hdist := norm_sub_euclidVec_le_sqrt hx
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hk.2, show ‖x‖ ≤ ‖euclidVec k‖ + ‖x - euclidVec k‖ by
      simpa using norm_add_le (euclidVec k) (x - euclidVec k)]
  · rw [Metric.mem_ball, dist_zero_right, not_lt]
    have h1 := norm_add_le x (euclidVec k - x); rw [add_sub_cancel, norm_sub_rev] at h1
    linarith [hk.1]

private lemma pow_sub_pow_le (n : ℕ) {A B : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    A ^ (n + 1) - B ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * (A - B) * A ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
      have hA : 0 ≤ A := hB.trans hBA
      have hdiff : 0 ≤ A ^ (k + 1) - B ^ (k + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hB hBA (k + 1))
      calc A ^ (k + 2) - B ^ (k + 2)
          = (A - B) * A ^ (k + 1) + B * (A ^ (k + 1) - B ^ (k + 1)) := by ring
        _ ≤ (A - B) * A ^ (k + 1) + A * (A ^ (k + 1) - B ^ (k + 1)) := by gcongr
        _ ≤ (A - B) * A ^ (k + 1) + A * (((k + 1 : ℕ) : ℝ) * (A - B) * A ^ k) := by gcongr
        _ = ((k + 2 : ℕ) : ℝ) * (A - B) * A ^ (k + 1) := by push_cast; ring

/-- Explicit polynomial upper bound on the cardinality of the $d$-dimensional Euclidean lattice
shell `PaperLib.Fourier.euclidShell d m`:
$\#\mathcal{S}_{d, m} \le \frac{\pi^{d/2}}{\Gamma(d/2 + 1)}\, d (1 + 2\sqrt{d})^d (1 + m)^{d - 1}$.
-/
theorem card_euclidShell_le (d m : ℕ) :
    ((euclidShell d m).card : ℝ) ≤
      (Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
        (d : ℝ) * (1 + 2 * Real.sqrt d) ^ d * (1 + (m : ℝ)) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h_empty : euclidShell 0 m = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false, mem_euclidShell_iff]
      rw [Subsingleton.elim k 0, euclidFreqNorm_zero]
      exact fun h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m, h.1]
    simp [h_empty]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    have : Nonempty (Fin (k + 1)) := ⟨0⟩
    let S : Finset (Fin (k + 1) → ℤ) := euclidShell (k + 1) m
    let ω : ℝ := Real.sqrt Real.pi ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) / 2 + 1)
    have hω_nonneg : 0 ≤ ω :=
      div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le
    let R : ℝ := (m : ℝ) + 1 + Real.sqrt (k + 1 : ℕ)
    let r : ℝ := (m : ℝ) - Real.sqrt (k + 1 : ℕ)
    have hR_nonneg : 0 ≤ R := by positivity
    have hcard_vol : (S.card : ℝ≥0∞) =
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))) (⋃ l ∈ S, latticeUnitCube l) := by
      rw [measure_biUnion_finset
        ((pairwiseDisjoint_latticeUnitCube (k + 1)).subset (Set.subset_univ _))
        (fun l _ ↦ measurableSet_latticeUnitCube l)]
      simp [volume_latticeUnitCube]
    have hvol_le : (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
        (⋃ l ∈ S, latticeUnitCube l) ≤
        (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R \
            Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r) :=
      measure_mono (Set.iUnion₂_subset fun _ hl ↦ latticeUnitCube_subset_annulus hl)
    have hsub_ball : Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r ⊆
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R :=
      (Metric.ball_subset_ball (by dsimp [r, R]; linarith [Real.sqrt_nonneg (k + 1 : ℕ)])).trans
        Metric.ball_subset_closedBall
    have hA_vol : (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) R \
          Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) r) =
        ENNReal.ofReal ((R ^ (k + 1) - max r 0 ^ (k + 1)) * ω) := by
      rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
        EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin]
      have hmax0 : 0 ≤ max r 0 := le_max_right _ _
      have hmax : ENNReal.ofReal r = ENNReal.ofReal (max r 0) := by
        rcases le_or_gt r 0 with hle | hgt
        · rw [ENNReal.ofReal_eq_zero.mpr hle, max_eq_right hle, ENNReal.ofReal_zero]
        · rw [max_eq_left hgt.le]
      rw [hmax, ← ENNReal.ofReal_pow hR_nonneg, ← ENNReal.ofReal_pow hmax0,
        ← ENNReal.ofReal_mul (pow_nonneg hR_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg hmax0 _),
        ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hmax0 _) hω_nonneg)]
      congr 1; ring
    have hdiff_le : R ^ (k + 1) - max r 0 ^ (k + 1) ≤
        ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) * (1 + (m : ℝ)) ^ k := by
      have hC1 : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hm1 : 1 ≤ (1 + (m : ℝ)) ^ k := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      rcases le_or_gt r 0 with hr_le | hr_pos
      · rw [max_eq_right hr_le, zero_pow (Nat.succ_ne_zero k), sub_zero]
        have hR_le : R ≤ 1 + 2 * Real.sqrt (k + 1 : ℕ) := by dsimp [R, r] at *; linarith
        have hpow_le : R ^ (k + 1) ≤ (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) :=
          pow_le_pow_left₀ hR_nonneg hR_le (k + 1)
        calc R ^ (k + 1)
            ≤ 1 * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) * 1 := by linarith
          _ ≤ ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) *
                (1 + (m : ℝ)) ^ k := by gcongr
      · rw [max_eq_left hr_pos.le]
        have hR_sub_r : R - r = 1 + 2 * Real.sqrt (k + 1 : ℕ) := by dsimp [R, r]; ring
        have hR_bound : R ≤ (1 + 2 * Real.sqrt (k + 1 : ℕ)) * (1 + (m : ℝ)) := by
          have hsqrt_m : 0 ≤ 2 * Real.sqrt (k + 1 : ℕ) * (m : ℝ) := by positivity
          have hsqrt_nn : 0 ≤ Real.sqrt (k + 1 : ℕ) := Real.sqrt_nonneg _
          dsimp [R]; nlinarith
        have hrR : r ≤ R := by dsimp [r, R]; linarith [Real.sqrt_nonneg (k + 1 : ℕ)]
        have h1 := pow_sub_pow_le k hr_pos.le hrR
        rw [hR_sub_r] at h1
        have h2 : R ^ k ≤ (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ k * (1 + (m : ℝ)) ^ k := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hR_nonneg hR_bound k
        calc R ^ (k + 1) - r ^ (k + 1)
            ≤ ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) * R ^ k := h1
          _ ≤ ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) *
                ((1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ k * (1 + (m : ℝ)) ^ k) := by gcongr
          _ = ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) *
                (1 + (m : ℝ)) ^ k := by rw [pow_succ']; ring
    have hpoly : (R ^ (k + 1) - max r 0 ^ (k + 1)) * ω ≤
        ω * ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) *
          (1 + (m : ℝ)) ^ (k + 1 - 1) := by
      have hmul := mul_le_mul_of_nonneg_right hdiff_le hω_nonneg
      simpa only [Nat.add_sub_cancel] using hmul.trans_eq (by ring)
    have hrhs_nn : 0 ≤ ω * ((k + 1 : ℕ) : ℝ) * (1 + 2 * Real.sqrt (k + 1 : ℕ)) ^ (k + 1) *
        (1 + (m : ℝ)) ^ (k + 1 - 1) := by positivity
    refine (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp ?_
    rw [ENNReal.ofReal_natCast, hcard_vol]
    exact le_trans hvol_le (le_of_eq_of_le hA_vol (ENNReal.ofReal_le_ofReal hpoly))

/-- Existence of a dimension-dependent constant $C > 0$ bounding the cardinality of the
$d$-dimensional Euclidean lattice shell by $C(1 + m)^{d - 1}$ for all $m \in \mathbb{N}$. -/
theorem exists_card_euclidShell_le (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ((euclidShell d m).card : ℝ) ≤ C * (1 + (m : ℝ)) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, fun m ↦ ?_⟩
    exact (card_euclidShell_le 0 m).trans (by simp)
  · refine ⟨(Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) *
      (d : ℝ) * (1 + 2 * Real.sqrt d) ^ d, ?_, card_euclidShell_le d⟩
    exact mul_pos (mul_pos (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) d)
      (Real.Gamma_pos_of_pos (by positivity))) (Nat.cast_pos.mpr hd)) (by positivity)

/-- Exponential lattice summability $\sum_{k \in \mathbb{Z}^d} e^{-a |k|_2} < \infty$ for every
dimension $d \in \mathbb{N}$ and decay rate $a > 0$. -/
theorem summable_exp_neg_mul_euclidFreqNorm {d : ℕ} {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin d → ℤ ↦ Real.exp (-a * euclidFreqNorm k)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Summable.of_finite
  · have hsd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    let r : ℝ := Real.exp (-(a / Real.sqrt d))
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
      (Dynamics.summable_pow_intL1Norm (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha hsd))))
    have hl1 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀' hsd).mpr (intL1Norm_le_sqrt_mul_euclidFreqNorm k)) ha.le
    rw [show r ^ Dynamics.intL1Norm k =
      Real.exp (-(a / Real.sqrt d) * (Dynamics.intL1Norm k : ℝ)) by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring]
    exact Real.exp_le_exp.mpr (by linarith [show a * ((Dynamics.intL1Norm k : ℝ) / Real.sqrt d) =
      (a / Real.sqrt d) * (Dynamics.intL1Norm k : ℝ) by ring])

private lemma mem_euclidShell_ceil_sub_one {d : ℕ} {k : Fin d → ℤ} (hk : 0 < euclidFreqNorm k) :
    k ∈ euclidShell d (Nat.ceil (euclidFreqNorm k) - 1) := by
  have hceil_pos : 1 ≤ Nat.ceil (euclidFreqNorm k) := Nat.ceil_pos.mpr hk
  rw [mem_euclidShell_iff]
  refine ⟨by by_contra hle; push Not at hle; have := Nat.ceil_le.mpr hle; omega, ?_⟩
  rw [show ((Nat.ceil (euclidFreqNorm k) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (euclidFreqNorm k) : ℝ) by
    exact_mod_cast Nat.sub_add_cancel hceil_pos]
  exact Nat.le_ceil _

private lemma summable_one_add_pow_mul_pow (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ p * r ^ n) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [Finset.mem_singleton] at hn; simp [zero_pow hn]
  · obtain ⟨q, hqr, hq1⟩ := exists_between hr1
    have hq_pos : 0 < q := hr_pos.trans hqr
    let β : ℝ := Real.log (q / r)
    have hβ_pos : 0 < β := Real.log_pos ((one_lt_div hr_pos).mpr hqr)
    have hbound : ∀ n : ℕ, (1 + (n : ℝ)) ^ p * r ^ n ≤
        Real.exp β * ((p : ℝ) / (Real.exp 1 * β)) ^ (p : ℝ) * q ^ n := fun n ↦ by
      have hopt := Dynamics.rpow_mul_exp_neg_le (α := (p : ℝ)) (Nat.cast_nonneg p) hβ_pos
        (by positivity : (0 : ℝ) < 1 + (n : ℝ))
      rw [Real.rpow_natCast] at hopt
      have hexp_n : (r / q) ^ n = Real.exp (-β * (n : ℝ)) := by
        rw [show r / q = Real.exp (-β) by
          dsimp [β]; rw [Real.exp_neg, Real.exp_log (div_pos hq_pos hr_pos), inv_div],
          ← Real.exp_nat_mul]; congr 1; ring
      have h1 : (1 + (n : ℝ)) ^ p * (r / q) ^ n ≤
          Real.exp β * ((p : ℝ) / (Real.exp 1 * β)) ^ (p : ℝ) := by
        rw [hexp_n, show (1 + (n : ℝ)) ^ p * Real.exp (-β * (n : ℝ)) =
          Real.exp β * ((1 + (n : ℝ)) ^ p * Real.exp (-β * (1 + (n : ℝ)))) by
            rw [← mul_assoc, mul_comm (Real.exp β), mul_assoc, ← Real.exp_add]; congr 2; ring]
        exact mul_le_mul_of_nonneg_left hopt (Real.exp_nonneg β)
      have hmul := mul_le_mul_of_nonneg_right h1 (pow_nonneg hq_pos.le n)
      rwa [mul_assoc, div_pow, div_mul_cancel₀ _ (pow_ne_zero n hq_pos.ne')] at hmul
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound
      ((summable_geometric_of_lt_one hq_pos.le hq1).mul_left _)

/-- **Sharp arbitrary-dimension exponential lattice tail bound**: for every $d \in \mathbb{N}$ and
$a > 0$, there exists $C > 0$ such that for all $K \ge 0$,
$\sum_{|k|_2 > K} e^{-a |k|_2} \le C (1 + K)^{d - 1} e^{-a K}$. -/
theorem exists_tsum_exp_neg_euclidFreqNorm_gt_le {d : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K →
      (∑' k : Fin d → ℤ, if K < euclidFreqNorm k then Real.exp (-a * euclidFreqNorm k) else 0) ≤
        C * (1 + K) ^ (d - 1) * Real.exp (-a * K) := by
  obtain ⟨C₀, hC₀_pos, hshell_card⟩ := exists_card_euclidShell_le d
  let r : ℝ := Real.exp (-a)
  have hsum_n := summable_one_add_pow_mul_pow (d - 1) (Real.exp_nonneg (-a))
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  let S : ℝ := ∑' n : ℕ, (1 + (n : ℝ)) ^ (d - 1) * r ^ n
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one
    ((by simp : (1 : ℝ) ≤ (1 + ((0 : ℕ) : ℝ)) ^ (d - 1) * r ^ 0).trans
      (hsum_n.le_tsum 0 fun _ _ ↦ by positivity))
  let C : ℝ := C₀ * Real.exp a * S
  refine ⟨C, by positivity, fun K hK ↦ ?_⟩
  let m₀ : ℕ := Nat.floor K
  have hm₀_le : (m₀ : ℝ) ≤ K := Nat.floor_le hK
  have hK_lt_m₀ : K < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one K
  let g : (Fin d → ℤ) → ℝ := fun k ↦
    if K < euclidFreqNorm k then Real.exp (-a * euclidFreqNorm k) else 0
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k ↦ by dsimp [g]; split_ifs <;> positivity
  have hg_summable : Summable g := Summable.of_nonneg_of_le hg_nonneg
    (fun k ↦ by dsimp [g]; split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
    (summable_exp_neg_mul_euclidFreqNorm ha)
  let σ : (Σ n : ℕ, euclidShell d (m₀ + n)) → (Fin d → ℤ) := fun p ↦ p.2.1
  have hσ_inj : Function.Injective σ := by
    rintro ⟨n₁, k₁, hk₁⟩ ⟨n₂, k₂, hk₂⟩ heq; dsimp [σ] at heq; subst heq
    have hmn : m₀ + n₁ = m₀ + n₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (pairwiseDisjoint_euclidShell d (Set.mem_univ _) (Set.mem_univ _) hne) hk₁ hk₂
    cases Nat.add_left_cancel hmn; rfl
  have htsum_eq : (∑' k : Fin d → ℤ, g k) =
      ∑' p : (Σ n : ℕ, euclidShell d (m₀ + n)), g (σ p) := by
    symm; refine hσ_inj.tsum_eq fun k hk ↦ ?_
    rw [Function.mem_support, ne_eq] at hk
    have hK_lt : K < euclidFreqNorm k := by by_contra hle; exact hk (by simp [g, hle])
    let m : ℕ := Nat.ceil (euclidFreqNorm k) - 1
    have hm_mem : k ∈ euclidShell d m := mem_euclidShell_ceil_sub_one (lt_of_le_of_lt hK hK_lt)
    have hm₀_le_m : m₀ ≤ m := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by
      push_cast; exact hm₀_le.trans_lt (hK_lt.trans_le (mem_euclidShell_iff.mp hm_mem).2)))
    exact ⟨⟨m - m₀, ⟨k, by simpa [Nat.add_sub_of_le hm₀_le_m] using hm_mem⟩⟩, rfl⟩
  have hsigma_sum : Summable (fun p : (Σ n : ℕ, euclidShell d (m₀ + n)) ↦ g (σ p)) :=
    hg_summable.comp_injective hσ_inj
  have hsub_eq : ∀ n : ℕ, (∑' y : euclidShell d (m₀ + n), g (σ ⟨n, y⟩)) =
      ∑ k ∈ euclidShell d (m₀ + n), g k :=
    fun n ↦ Finset.tsum_subtype' (euclidShell d (m₀ + n)) g
  have houter_sum : Summable (fun n : ℕ ↦ ∑ k ∈ euclidShell d (m₀ + n), g k) := by
    simpa only [hsub_eq] using ((summable_sigma_of_nonneg fun p ↦ hg_nonneg (σ p)).mp hsigma_sum).2
  have hshell_le : ∀ n : ℕ, ∑ k ∈ euclidShell d (m₀ + n), g k ≤
      (C₀ * Real.exp a * (1 + K) ^ (d - 1) * Real.exp (-a * K)) *
        ((1 + (n : ℝ)) ^ (d - 1) * r ^ n) := fun n ↦ by
    have hterm : ∀ k ∈ euclidShell d (m₀ + n), g k ≤ Real.exp (-a * ((m₀ + n : ℕ) : ℝ)) :=
      fun k hk ↦ by
        have hk_gt := mul_lt_mul_of_pos_left (mem_euclidShell_iff.mp hk).1 ha
        dsimp [g]; split_ifs <;> [exact Real.exp_le_exp.mpr (by linarith); exact Real.exp_nonneg _]
    have hsq_le : (1 + ((m₀ + n : ℕ) : ℝ)) ^ (d - 1) ≤
        (1 + K) ^ (d - 1) * (1 + (n : ℝ)) ^ (d - 1) := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ (d - 1)
      have hkn : 0 ≤ K * (n : ℝ) := by positivity
      push_cast; linarith
    have hexp_split : Real.exp (-a * ((m₀ + n : ℕ) : ℝ)) ≤
        Real.exp a * Real.exp (-a * K) * r ^ n := by
      rw [show r ^ n = Real.exp (-a * (n : ℝ)) by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring, ← Real.exp_add, ← Real.exp_add]
      have haK := mul_lt_mul_of_pos_left hK_lt_m₀ ha; refine Real.exp_le_exp.mpr ?_
      push_cast; linarith
    calc ∑ k ∈ euclidShell d (m₀ + n), g k
        ≤ ∑ _k ∈ euclidShell d (m₀ + n), Real.exp (-a * ((m₀ + n : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((euclidShell d (m₀ + n)).card : ℝ) * Real.exp (-a * ((m₀ + n : ℕ) : ℝ)) := by simp
      _ ≤ (C₀ * (1 + ((m₀ + n : ℕ) : ℝ)) ^ (d - 1)) *
            (Real.exp a * Real.exp (-a * K) * r ^ n) :=
          mul_le_mul (hshell_card (m₀ + n)) hexp_split (Real.exp_nonneg _) (by positivity)
      _ ≤ (C₀ * ((1 + K) ^ (d - 1) * (1 + (n : ℝ)) ^ (d - 1))) *
            (Real.exp a * Real.exp (-a * K) * r ^ n) := by gcongr
      _ = (C₀ * Real.exp a * (1 + K) ^ (d - 1) * Real.exp (-a * K)) *
            ((1 + (n : ℝ)) ^ (d - 1) * r ^ n) := by ring
  calc (∑' k : Fin d → ℤ, g k)
      = ∑' n : ℕ, ∑ k ∈ euclidShell d (m₀ + n), g k := by
        rw [htsum_eq, hsigma_sum.tsum_sigma]; exact tsum_congr hsub_eq
    _ ≤ ∑' n : ℕ, (C₀ * Real.exp a * (1 + K) ^ (d - 1) * Real.exp (-a * K)) *
          ((1 + (n : ℝ)) ^ (d - 1) * r ^ n) :=
        houter_sum.tsum_le_tsum hshell_le (hsum_n.mul_left _)
    _ = C * (1 + K) ^ (d - 1) * Real.exp (-a * K) := by
        rw [tsum_mul_left]; dsimp [C, S]; ring

/-- **Polynomial-exponential rate absorption**: for any $p \ge 0$ and $c < \delta$, there exists
$C > 0$ such that $(1 + K)^p e^{-\delta K} \le C e^{-c K}$ for all $K \ge 0$. -/
theorem exists_one_add_rpow_mul_exp_neg_le {p c δ : ℝ} (hp : 0 ≤ p) (hcδ : c < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K →
      (1 + K) ^ p * Real.exp (-δ * K) ≤ C * Real.exp (-c * K) := by
  let β : ℝ := δ - c
  have hβ : 0 < β := sub_pos.mpr hcδ
  let C : ℝ := Real.exp β * max 1 ((p / (Real.exp 1 * β)) ^ p)
  refine ⟨C, mul_pos (Real.exp_pos β) (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun K hK ↦ ?_⟩
  have hopt := (Dynamics.rpow_mul_exp_neg_le hp hβ (by linarith : 0 < 1 + K)).trans
    (le_max_right 1 _)
  have h1 : (1 + K) ^ p * Real.exp (-β * K) ≤ C := by
    rw [show (1 + K) ^ p * Real.exp (-β * K) =
      Real.exp β * ((1 + K) ^ p * Real.exp (-β * (1 + K))) by
        rw [← mul_assoc, mul_comm (Real.exp β), mul_assoc, ← Real.exp_add]; congr 2; ring]
    exact mul_le_mul_of_nonneg_left hopt (Real.exp_nonneg β)
  rw [show (1 + K) ^ p * Real.exp (-δ * K) =
    ((1 + K) ^ p * Real.exp (-β * K)) * Real.exp (-c * K) by
      rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [β]; ring]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)

private lemma one_add_sq_rpow_le_one_add_rpow {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :
    (1 + x ^ 2) ^ s ≤ (1 + x) ^ max (0 : ℝ) (2 * s) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_left (by linarith), Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg x]) hs
  · rw [max_eq_right (by linarith)]
    have hbase : 1 + x ^ 2 ≤ (1 + x) ^ (2 : ℝ) := by rw [Real.rpow_two, add_sq]; linarith
    exact (Real.rpow_le_rpow (by positivity) hbase hs.le).trans_eq
      ((Real.rpow_mul (by linarith) 2 s).symm)

/-- Bessel-weighted exponential summability
$\sum_{k \in \mathbb{Z}^d} (1 + |k|_2^2)^s e^{-a |k|_2} < \infty$ for every $d \in \mathbb{N}$,
$s \in \mathbb{R}$, and $a > 0$. -/
theorem summable_rpow_mul_exp_neg_euclidFreqNorm {d : ℕ} (s : ℝ) {a : ℝ} (ha : 0 < a) :
    Summable (fun k : Fin d → ℤ ↦ (1 + euclidFreqNorm k ^ 2) ^ s *
      Real.exp (-a * euclidFreqNorm k)) := by
  obtain ⟨C, -, hC⟩ := exists_one_add_rpow_mul_exp_neg_le
    (p := max 0 (2 * s)) (c := a / 2) (δ := a) (le_max_left _ _) (half_lt_self ha)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    ((summable_exp_neg_mul_euclidFreqNorm (half_pos ha)).mul_left C)
  have hk0 := euclidFreqNorm_nonneg k
  exact (mul_le_mul_of_nonneg_right (one_add_sq_rpow_le_one_add_rpow hk0 s)
    (Real.exp_nonneg _)).trans (hC (euclidFreqNorm k) hk0)

/-- **General Bessel-weighted exponential lattice tail bound**: for every $d \in \mathbb{N}$,
$s \in \mathbb{R}$, and $0 < c < a$, there exists $C > 0$ such that for all $K \ge 0$,
$\sum_{|k|_2 > K} (1 + |k|_2^2)^s e^{-a |k|_2} \le C e^{-c K}$. -/
theorem exists_tsum_rpow_mul_exp_neg_euclidFreqNorm_gt_le {d : ℕ} (s : ℝ) {a c : ℝ}
    (hc : 0 < c) (hca : c < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 ≤ K →
      (∑' k : Fin d → ℤ,
        if K < euclidFreqNorm k then
          (1 + euclidFreqNorm k ^ 2) ^ s * Real.exp (-a * euclidFreqNorm k)
        else 0) ≤ C * Real.exp (-c * K) := by
  have hmaj_sum := summable_rpow_mul_exp_neg_euclidFreqNorm (d := d) s (sub_pos.mpr hca)
  let f : (Fin d → ℤ) → ℝ := fun k ↦
    (1 + euclidFreqNorm k ^ 2) ^ s * Real.exp (-(a - c) * euclidFreqNorm k)
  let C : ℝ := max 1 (∑' k : Fin d → ℤ, f k)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun K _hK ↦ ?_⟩
  let g : (Fin d → ℤ) → ℝ := fun k ↦
    if K < euclidFreqNorm k then
      (1 + euclidFreqNorm k ^ 2) ^ s * Real.exp (-a * euclidFreqNorm k)
    else 0
  have hterm : ∀ k : Fin d → ℤ, g k ≤ f k * Real.exp (-c * K) := fun k ↦ by
    dsimp [g, f]; split_ifs with hlt
    · rw [mul_assoc, ← Real.exp_add]; have hck := mul_lt_mul_of_pos_left hlt hc
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    · positivity
  have hg_sum : Summable g := Summable.of_nonneg_of_le
    (fun k ↦ by dsimp [g]; split_ifs <;> positivity) hterm (hmaj_sum.mul_right _)
  exact (hg_sum.tsum_le_tsum hterm (hmaj_sum.mul_right _)).trans
    (tsum_mul_right.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)))
end EuclidShell

/-! ### 4. Dimension-Free Strip Witnesses and Regularity Sharpness -/

section Witnesses

private lemma setIntegral_unitCube_eval_zero {d : ℕ} [NeZero d] (f : ℝ → ℂ) :
    ∫ x in Dynamics.unitCube (Fin d), f (x 0) = ∫ t in Set.Ioc (0 : ℝ) 1, f t := by
  let μ : Fin d → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let F : Fin d → ℝ → ℂ := fun i t ↦ if i = 0 then f t else 1
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (Dynamics.unitCube (Fin d)) =
      Measure.pi μ := by rw [Dynamics.unitCube_def, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hprod_fn : (fun x : Fin d → ℝ ↦ f (x 0)) = fun x ↦ ∏ i : Fin d, F i (x i) := by
    ext x
    rw [Finset.prod_eq_single (0 : Fin d) (fun i _ hi ↦ by simp [F, hi])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp [F]
  rw [hmeas, hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod,
    Finset.prod_eq_single (0 : Fin d) (fun i _ hi ↦ by simp [F, μ, hi])
      (fun h ↦ absurd (Finset.mem_univ 0) h)]
  simp [F, μ]

/-- Explicit non-constant $2\pi$-periodic holomorphic witness $z \mapsto \cos(z_0)$ on
$\mathbb{C}^d$ for any $d \ge 1$. -/
def stripCos {d : ℕ} [NeZero d] (z : Fin d → ℂ) : ℂ := Complex.cos (z 0)

/-- Definitional formula for `PaperLib.Fourier.stripCos`. -/
theorem stripCos_def {d : ℕ} [NeZero d] (z : Fin d → ℂ) :
    stripCos z = Complex.cos (z 0) := by rfl

/-- `PaperLib.Fourier.stripCos` is complex differentiable on `Dynamics.complexStrip (Fin d) δ`. -/
theorem differentiableOn_stripCos {d : ℕ} [NeZero d] (δ : ℝ) :
    DifferentiableOn ℂ (stripCos (d := d)) (Dynamics.complexStrip (Fin d) δ) := by
  exact (Complex.differentiable_cos.comp (differentiable_apply 0)).differentiableOn

/-- `PaperLib.Fourier.stripCos` is $2\pi\mathbb{Z}^d$-periodic on
`Dynamics.complexStrip (Fin d) δ`. -/
theorem isTwoPiPeriodicOnC_stripCos {d : ℕ} [NeZero d] (δ : ℝ) :
    Dynamics.IsTwoPiPeriodicOnC (stripCos (d := d)) (Dynamics.complexStrip (Fin d) δ) := by
  rw [Dynamics.isTwoPiPeriodicOnC_iff]; intro z _ ℓ
  rw [stripCos_def, stripCos_def, Pi.add_apply, Dynamics.twoPiLatticeComplex_apply,
    show z 0 + ((2 * Real.pi * (ℓ 0 : ℝ) : ℝ) : ℂ) = z 0 + (ℓ 0 : ℂ) * (2 * Real.pi) by
      push_cast; ring]
  exact Complex.cos_add_int_mul_two_pi (z 0) (ℓ 0)

/-- Uniform strip bound $\|\cos(z_0)\| \le e^\delta$ on `Dynamics.complexStrip (Fin d) δ`. -/
theorem norm_stripCos_le_exp {d : ℕ} [NeZero d] {δ : ℝ} {z : Fin d → ℂ}
    (hz : z ∈ Dynamics.complexStrip (Fin d) δ) : ‖stripCos z‖ ≤ Real.exp δ := by
  have him : |(z 0).im| < δ := (Dynamics.mem_complexStrip_iff.mp hz) 0
  rw [stripCos_def, Complex.cos, norm_div, Complex.norm_ofNat]
  have h1 : ‖Complex.exp ((z 0) * Complex.I)‖ ≤ Real.exp δ := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
    exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp him).1])
  have h2 : ‖Complex.exp (-(z 0) * Complex.I)‖ ≤ Real.exp δ := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im]
    exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp him).2])
  linarith [(norm_add_le (Complex.exp ((z 0) * Complex.I))
    (Complex.exp (-(z 0) * Complex.I))).trans (add_le_add h1 h2)]

/-- The $e_0$ Fourier coefficient of `PaperLib.Fourier.stripCos` equals $1/2$. -/
theorem stripCoeff_stripCos_single_zero {d : ℕ} [NeZero d] :
    stripCoeff (stripCos (d := d)) (Pi.single (0 : Fin d) 1) = (1 / 2 : ℂ) := by
  let c : ℂ := -(4 * Real.pi * Complex.I)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  let h1d : ℝ → ℂ := fun t ↦ (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (c * (t : ℂ))
  have heq : (fun x : Fin d → ℝ ↦
      Dynamics.fourierMode (-(Pi.single (0 : Fin d) 1)) (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
        stripCos (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) = fun x ↦ h1d (x 0) := by
    ext x; rw [smul_eq_mul, Dynamics.fourierMode_def, stripCos_def, Complex.cos,
      Fintype.sum_eq_single (0 : Fin d) fun i hi ↦ by simp [hi]]
    simp only [Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_one]
    have ha : Complex.I * (-1 * ((2 * Real.pi * x 0 : ℝ) : ℂ)) +
        ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I = 0 := by ring
    have hb : Complex.I * (-1 * ((2 * Real.pi * x 0 : ℝ) : ℂ)) +
        -(((2 * Real.pi * x 0 : ℝ) : ℂ)) * Complex.I = c * (x 0 : ℂ) := by
      dsimp [c]; push_cast; ring
    rw [mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add, ha, hb, Complex.exp_zero]
    dsimp [h1d]; ring
  rw [stripCoeff_def, heq, setIntegral_unitCube_eval_zero, ← intervalIntegral.integral_of_le
    zero_le_one]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℂ)) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.exp (c * (t : ℂ)))
      volume 0 1 := (continuous_const.mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  dsimp only [h1d]
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_exp_mul_complex hc_ne,
    show Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 by
      rw [show c * ((1 : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp [c]; push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I (-2),
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero, add_zero]
  simp

-- Joint non-vacuity check: for any `d ≥ 1` and `δ > 0`, `stripCos` is non-constant,
-- holomorphic, `2πℤ^d`-periodic, bounded by `e^δ`, and satisfies the strip decay bound.
example {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ g (Dynamics.complexStrip (Fin d) δ) ∧
      Dynamics.IsTwoPiPeriodicOnC g (Dynamics.complexStrip (Fin d) δ) ∧
      (∀ z ∈ Dynamics.complexStrip (Fin d) δ, ‖g z‖ ≤ Real.exp δ) ∧
      (∃ x y : Fin d → ℝ, g (Dynamics.ofRealVec x) ≠ g (Dynamics.ofRealVec y)) ∧
      stripCoeff g (Pi.single 0 1) ≠ 0 ∧
      ∀ k : Fin d → ℤ, ‖stripCoeff g k‖ ≤ Real.exp (-δ * (euclidFreqNorm k - 1)) := by
  refine ⟨stripCos, differentiableOn_stripCos δ, isTwoPiPeriodicOnC_stripCos δ,
    fun _ hz ↦ norm_stripCos_le_exp hz, ⟨0, fun _ ↦ Real.pi, ?_⟩, ?_, fun k ↦ ?_⟩
  · simp [stripCos_def, Dynamics.ofRealVec_apply]; norm_num
  · rw [stripCoeff_stripCos_single_zero]; norm_num
  · have hb := norm_stripCoeff_le_exp_neg_euclidFreqNorm hδ
      (differentiableOn_stripCos δ) (isTwoPiPeriodicOnC_stripCos δ)
      (fun _ hz ↦ norm_stripCos_le_exp hz) k
    rwa [← Real.exp_add, show δ + -δ * euclidFreqNorm k = -δ * (euclidFreqNorm k - 1) by ring] at hb

/-- Bounded $2\pi\mathbb{Z}^d$-periodic step profile $z \mapsto \mathbf{1}_{\sin(\mathrm{Re}\,z_0)
\ge 0}$ lacking a holomorphic strip extension for any $d \ge 1$. -/
def periodicStep {d : ℕ} [NeZero d] (z : Fin d → ℂ) : ℂ :=
  if 0 ≤ Real.sin (z 0).re then 1 else 0

/-- Definitional formula for `PaperLib.Fourier.periodicStep`. -/
theorem periodicStep_def {d : ℕ} [NeZero d] (z : Fin d → ℂ) :
    periodicStep z = if 0 ≤ Real.sin (z 0).re then 1 else 0 := by rfl

/-- `PaperLib.Fourier.periodicStep` is $2\pi\mathbb{Z}^d$-periodic on
`Dynamics.complexStrip (Fin d) δ`. -/
theorem isTwoPiPeriodicOnC_periodicStep {d : ℕ} [NeZero d] (δ : ℝ) :
    Dynamics.IsTwoPiPeriodicOnC (periodicStep (d := d)) (Dynamics.complexStrip (Fin d) δ) := by
  rw [Dynamics.isTwoPiPeriodicOnC_iff]; intro z _ ℓ
  rw [periodicStep_def, periodicStep_def, Pi.add_apply,
    Dynamics.twoPiLatticeComplex_apply, Complex.add_re, Complex.ofReal_re,
    show 2 * Real.pi * (ℓ 0 : ℝ) = (ℓ 0 : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi (z 0).re (ℓ 0)]

/-- `PaperLib.Fourier.periodicStep` is uniformly bounded in norm by $1$ everywhere on
$\mathbb{C}^d$. -/
theorem norm_periodicStep_le_one {d : ℕ} [NeZero d] (z : Fin d → ℂ) :
    ‖periodicStep z‖ ≤ 1 := by
  rw [periodicStep_def]; split_ifs <;> norm_num

/-- At every odd harmonic $k_m = (2m + 1) e_0$, the Fourier coefficient of
`PaperLib.Fourier.periodicStep` has exact norm $(\pi (2m + 1))^{-1}$. -/
theorem norm_stripCoeff_periodicStep_odd {d : ℕ} [NeZero d] (m : ℕ) :
    ‖stripCoeff (periodicStep (d := d)) (Pi.single (0 : Fin d) ((2 * m + 1 : ℕ) : ℤ))‖ =
      1 / (Real.pi * (2 * m + 1 : ℝ)) := by
  let n : ℕ := 2 * m + 1
  let c : ℂ := -(2 * Real.pi * (n : ℂ) * Complex.I)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Nat.cast_ne_zero.mpr (by dsimp [n]; omega))) Complex.I_ne_zero)
  let h1d : ℝ → ℂ := fun t ↦
    Complex.exp (c * (t : ℂ)) * (if 0 ≤ Real.sin (2 * Real.pi * t) then (1 : ℂ) else 0)
  have hh1d_meas : Measurable h1d :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable).mul
      (Measurable.ite (measurableSet_le measurable_const
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable)
        measurable_const measurable_const)
  have hprod : stripCoeff (periodicStep (d := d)) (Pi.single (0 : Fin d) (n : ℤ)) =
      ∫ t in Set.Ioc (0 : ℝ) 1, h1d t := by
    rw [stripCoeff_def, show (fun x : Fin d → ℝ ↦
        Dynamics.fourierMode (-(Pi.single (0 : Fin d) (n : ℤ)))
          (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ)) •
          periodicStep (fun i ↦ ((2 * Real.pi * x i : ℝ) : ℂ))) = fun x ↦ h1d (x 0) by
      ext x; rw [smul_eq_mul, Dynamics.fourierMode_def, periodicStep_def, Complex.ofReal_re,
        Fintype.sum_eq_single (0 : Fin d) fun i hi ↦ by simp [hi]]
      simp only [Pi.neg_apply, Pi.single_eq_same, Int.cast_neg, Int.cast_natCast]
      congr 1; congr 1; dsimp [c]; push_cast; ring, setIntegral_unitCube_eval_zero]
  have hh1d_int : ∀ a b : ℝ, a ≤ b → IntervalIntegrable h1d volume a b := fun a b hab ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hh1d_meas.aestronglyMeasurable 1 ?_
    rw [ae_restrict_iff' measurableSet_Ioc]; refine Filter.Eventually.of_forall fun t _ ↦ ?_
    have hexp_norm : ‖Complex.exp (c * (t : ℂ))‖ = 1 := by rw [Complex.norm_exp]; dsimp [c]; simp
    dsimp [h1d]; split_ifs <;> simp [hexp_norm]
  have hsplit : ∫ t in Set.Ioc (0 : ℝ) 1, h1d t =
      (∫ t in (0 : ℝ)..(1 / 2), h1d t) + ∫ t in (1 / 2 : ℝ)..1, h1d t := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hh1d_int 0 (1 / 2) (by norm_num)) (hh1d_int (1 / 2) 1 (by norm_num))]
  have hfirst : ∫ t in (0 : ℝ)..(1 / 2), h1d t = ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (c * t) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_le := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [mul_pos Real.two_pi_pos ht.1])
      (by linarith : 2 * Real.pi * t ≤ Real.pi)
    simp [h1d, hsin]
  have hsecond : ∫ t in (1 / 2 : ℝ)..1, h1d t = 0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    have hae0 : h1d =ᵐ[(volume : Measure ℝ).restrict (Set.Ioc (1 / 2) 1)] fun _ ↦ (0 : ℂ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 ht_mem
      have hlo := mul_lt_mul_of_pos_left ht_mem.1 Real.two_pi_pos
      have hhi := mul_lt_mul_of_pos_left (lt_of_le_of_ne ht_mem.2 ht1) Real.two_pi_pos
      have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < 2 * Real.pi * t - Real.pi)
        (by linarith : 2 * Real.pi * t - Real.pi < Real.pi)
      have hsin : Real.sin (2 * Real.pi * t) < 0 := by
        rw [show 2 * Real.pi * t = (2 * Real.pi * t - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        linarith
      simp [h1d, not_le.mpr hsin]
    rw [MeasureTheory.integral_congr_ae hae0, MeasureTheory.integral_zero]
  have hint_eval : ∫ t in (0 : ℝ)..(1 / 2), Complex.exp (c * (t : ℂ)) = (-2 : ℂ) / c := by
    rw [integral_exp_mul_complex hc_ne]
    have hexp_half : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show c * ((1 / 2 : ℝ) : ℂ) =
        ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + (-(Real.pi * Complex.I)) by
          dsimp [c, n]; push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul, Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp_half]; ring
  rw [hprod, hsplit, hfirst, hsecond, add_zero, hint_eval, norm_div, norm_neg, Complex.norm_ofNat]
  have hc_norm : ‖c‖ = 2 * Real.pi * (n : ℝ) := by
    dsimp [c]
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hc_norm]; dsimp [n]; push_cast
  field_simp [Real.pi_pos.ne', (show (2 * (m : ℝ) + 1) ≠ 0 by positivity)]

/-- **Regularity sharpness**: despite being bounded by $1$ and $2\pi\mathbb{Z}^d$-periodic on
$\mathbb{C}^d$ ($d \ge 1$), `PaperLib.Fourier.periodicStep` admits no exponential Fourier decay
bound $\|\hat{g}_k\| \le C e^{-\delta |k|_2}$ for any $\delta > 0$. -/
theorem not_exists_exp_decay_stripCoeff_periodicStep {d : ℕ} [NeZero d] {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ k : Fin d → ℤ,
      ‖stripCoeff (periodicStep (d := d)) k‖ ≤ C * Real.exp (-δ * euclidFreqNorm k) := by
  rintro ⟨C, hC, hdecay⟩
  let m : ℕ := Nat.ceil (4 * Real.pi * C / δ ^ 2) + 1
  let k : Fin d → ℤ := Pi.single (0 : Fin d) ((2 * m + 1 : ℕ) : ℤ)
  let x : ℝ := 2 * (m : ℝ) + 1
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hk_norm : euclidFreqNorm k = x := by
    rw [euclidFreqNorm_def, Fintype.sum_eq_single (0 : Fin d) fun i hi ↦ by simp [k, hi]]
    simp only [k, Pi.single_eq_same]; dsimp [x]; push_cast; exact Real.sqrt_sq hx_pos.le
  have hb := hdecay k
  rw [show ‖stripCoeff (periodicStep (d := d)) k‖ = 1 / (Real.pi * x) by
    simpa [k, x] using norm_stripCoeff_periodicStep_odd (d := d) m, hk_norm] at hb
  have hexp_ge : (δ * x / 2) ^ 2 ≤ Real.exp (δ * x) := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((by linarith : δ * x / 2 ≤ δ * x / 2 + 1).trans (Real.add_one_le_exp _)) 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (δ * x / 2) = δ * x by ring] at hsq
  have hexp_le : Real.exp (-δ * x) ≤ 4 / (δ ^ 2 * x ^ 2) := by
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact (show δ ^ 2 * x ^ 2 / 4 = (δ * x / 2) ^ 2 by ring).trans_le hexp_ge
  have hx_le : 1 / (Real.pi * x) ≤ C * (4 / (δ ^ 2 * x ^ 2)) :=
    hb.trans (mul_le_mul_of_nonneg_left hexp_le hC.le)
  have hmul := mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ Real.pi * x ^ 2)
  rw [show (Real.pi * x ^ 2) * (1 / (Real.pi * x)) = x by field_simp [Real.pi_pos.ne', hx_pos.ne'],
    show (Real.pi * x ^ 2) * (C * (4 / (δ ^ 2 * x ^ 2))) = 4 * Real.pi * C / δ ^ 2 by
      field_simp [hδ.ne', hx_pos.ne']] at hmul
  have hceil := Nat.le_ceil (4 * Real.pi * C / δ ^ 2)
  dsimp [x, m] at hmul; push_cast at hmul; linarith
end Witnesses
end PaperLib.Fourier

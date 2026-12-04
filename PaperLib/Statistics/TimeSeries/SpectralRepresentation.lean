module

public import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
public import PaperLib.Statistics.TimeSeries.WoldDecomposition
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multivariate Spectral Representation of Hilbert-Stationary Processes

Textbook multivariate spectral theory of discrete-time Hilbert-stationary processes
$X : \mathbb{Z} \to \mathrm{Fin}\,T \to H$ over an arbitrary complex Hilbert space $H$ (Cramér,
Karhunen, Hannan, Rozanov): lag-$m$ autocovariance matrices (`hilbertAutocov`), matrix-valued
Herglotz spectral measures (`MatrixSpectralMeasure`, `existsUnique_matrixSpectralMeasure`),
spectral density matrices (`HasSpectralDensity`), weighted spectral sesquilinear forms
(`spectralSesq`, `inner_linearCombination_eq_spectralSesq`), Kolmogorov's spectral isometry
(`spectralIsometry`), and the Karhunen–Cramér orthogonal-increment representation
(`IsOrthogonalIncrementProcess`, `spectralProcess`, `exists_spectralRepresentation`).
-/

public section

open ComplexConjugate Filter Function MeasureTheory Submodule
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Section 1: Multivariate Autocovariance Matrix -/
section Autocovariance
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}
/-- Multivariate lag-$m$ autocovariance matrix $\Gamma_X(m)$ with $(p, q)$-entry
$\langle X_0(q), X_m(p) \rangle_{\mathbb{C}}$. -/
noncomputable def hilbertAutocov (X : ℤ → Fin T → H) (m : ℤ) : Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ ⟪X 0 q, X m p⟫_ℂ
theorem hilbertAutocov_def (X : ℤ → Fin T → H) (m : ℤ) :
    hilbertAutocov X m = Matrix.of fun p q ↦ ⟪X 0 q, X m p⟫_ℂ := by rw [hilbertAutocov]
@[simp, grind =] theorem hilbertAutocov_apply (X : ℤ → Fin T → H) (m : ℤ) (p q : Fin T) :
    hilbertAutocov X m p q = ⟪X 0 q, X m p⟫_ℂ := by rw [hilbertAutocov, Matrix.of_apply]
@[simp, grind =] theorem hilbertAutocov_zero_process (m : ℤ) :
    hilbertAutocov (0 : ℤ → Fin T → H) m = 0 := by ext p q; simp [hilbertAutocov_apply]
/-- For a Hilbert-stationary process, $\langle X_s(q), X_t(p) \rangle_{\mathbb{C}} =
\Gamma_X(t - s)_{p, q}$. -/
theorem IsHilbertStationary.inner_eq_hilbertAutocov {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (t s : ℤ) (p q : Fin T) :
    ⟪X s q, X t p⟫_ℂ = hilbertAutocov X (t - s) p q := by
  have h := hX.inner_eq (t - s) 0 s p q
  rw [zero_add, sub_add_cancel] at h; rw [hilbertAutocov_apply]; exact h
/-- Hermitian reflection symmetry $\Gamma_X(-m) = \Gamma_X(m)^*$ for stationary processes. -/
theorem IsHilbertStationary.hilbertAutocov_neg {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (m : ℤ) : hilbertAutocov X (-m) = (hilbertAutocov X m)ᴴ := by
  ext p q; rw [Matrix.conjTranspose_apply, hilbertAutocov_apply, hilbertAutocov_apply]
  have h := hX.inner_eq (-m) 0 m p q
  rw [zero_add, neg_add_cancel] at h; rw [← h, ← inner_conj_symm]; rfl
private lemma inner_self_complex_nonneg (w : H) : (0 : ℂ) ≤ ⟪w, w⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K]; change (0 : ℂ) ≤ ((‖w‖ : ℂ) ^ 2); rw [← Complex.ofReal_pow]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩
/-- The zero-lag autocovariance matrix $\Gamma_X(0)$ is positive semidefinite. -/
theorem hilbertAutocov_zero_posSemidef (X : ℤ → Fin T → H) : (hilbertAutocov X 0).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext p q; rw [Matrix.conjTranspose_apply, hilbertAutocov_apply, hilbertAutocov_apply]
             exact inner_conj_symm (X 0 q) (X 0 p), fun u ↦ ?_⟩
  let w : H := ∑ p : Fin T, star (u p) • X 0 p
  rw [show star u ⬝ᵥ (hilbertAutocov X 0 *ᵥ u) = ⟪w, w⟫_ℂ by
    simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Pi.star_apply, hilbertAutocov_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [RCLike.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring]
  exact inner_self_complex_nonneg w
/-- For any Hilbert-stationary $X$ and $u \in \mathbb{C}^T$, $m \mapsto u^* \Gamma_X(m) u$ is
positive definite on $\mathbb{Z}$. -/
theorem IsHilbertStationary.isPositiveDefiniteSub_quadAutocov {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (u : Fin T → ℂ) :
    TauCeti.IsPositiveDefiniteSub (fun m : ℤ ↦ star u ⬝ᵥ (hilbertAutocov X m *ᵥ u)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_toeplitz_sum_nonneg]; intro N v
  let w : H := ∑ j : Fin N, ∑ p : Fin T, (star (v j) * star (u p)) • X (j : ℤ) p
  rw [show ∑ j : Fin N, ∑ k : Fin N,
      conj (v j) * (star u ⬝ᵥ (hilbertAutocov X ((j : ℤ) - (k : ℤ)) *ᵥ u)) * v k = ⟪w, w⟫_ℂ by
    simp only [w, inner_sum, sum_inner, inner_smul_left, inner_smul_right, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hX.inner_eq_hilbertAutocov (j : ℤ) (k : ℤ) p q]
    simp only [RCLike.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring]
  exact inner_self_complex_nonneg w
end Autocovariance

/-! ### Section 2: Matrix-Valued Herglotz Spectral Measure -/
section MatrixSpectralMeasureSection
/-- Complex Hermitian polarization of a quadratic functional on standard basis vectors. -/
noncomputable def hermitianPolarize {T : ℕ} (q : (Fin T → ℂ) → ℂ) (p r : Fin T) : ℂ :=
  (1 / 4 : ℂ) * (q (Pi.single p 1 + Pi.single r 1) - q (Pi.single p 1 - Pi.single r 1) +
    Complex.I * (q (Pi.single p 1 - Complex.I • Pi.single r 1) -
      q (Pi.single p 1 + Complex.I • Pi.single r 1)))
theorem hermitianPolarize_def {T : ℕ} (q : (Fin T → ℂ) → ℂ) (p r : Fin T) :
    hermitianPolarize q p r = (1 / 4 : ℂ) *
      (q (Pi.single p 1 + Pi.single r 1) - q (Pi.single p 1 - Pi.single r 1) +
        Complex.I * (q (Pi.single p 1 - Complex.I • Pi.single r 1) -
          q (Pi.single p 1 + Complex.I • Pi.single r 1))) := by rw [hermitianPolarize]
private lemma continuous_circle_zpow (m : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ m :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) m)).congr fun z ↦ Circle.coe_zpow z m
private lemma nonneg_measure_sum_props {ι : Type*} [Fintype ι] (ν : ι → Measure Circle)
    [∀ i, IsFiniteMeasure (ν i)] {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) :
    let μ : Measure Circle := ∑ i : ι, ENNReal.ofReal (b i) • ν i
    IsFiniteMeasure μ ∧ (∀ m : ℤ, ∫ z : Circle, (z : ℂ) ^ m ∂μ =
      ∑ i : ι, (b i : ℂ) * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i)) ∧
      (∀ E : Set Circle, μ.real E = ∑ i : ι, b i * (ν i).real E) := by
  have : ∀ i : ι, IsFiniteMeasure (ENNReal.ofReal (b i) • ν i) := fun i ↦
    Measure.smul_finite (ν i) ENNReal.ofReal_ne_top
  have happ : ∀ E : Set Circle, (∑ i : ι, ENNReal.ofReal (b i) • ν i) E =
      ∑ i : ι, (ENNReal.ofReal (b i) • ν i) E := fun E ↦ by
    simpa only [Finset.sum_apply] using congrFun (FunLike.coe_sum Finset.univ _) E
  refine ⟨⟨by rw [happ]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _⟩, fun m ↦ by
      rw [integral_finsetSum_measure fun _ _ ↦
        (continuous_circle_zpow m).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (hb i), Complex.real_smul], fun E ↦ by
      rw [measureReal_def, happ, ENNReal.toReal_sum fun _ _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb i),
          measureReal_def]⟩
private lemma sum_smul_measureReal_eq_zero {ι : Type*} [Fintype ι] (ν : ι → Measure Circle)
    [∀ i, IsFiniteMeasure (ν i)] (a : ι → ℝ)
    (h : ∀ m : ℤ, ∑ i : ι, (a i : ℂ) * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i) = 0) (E : Set Circle) :
    ∑ i : ι, a i * (ν i).real E = 0 := by
  obtain ⟨hfp, hip, hrp⟩ :=
    nonneg_measure_sum_props ν (b := fun i ↦ max (a i) 0) fun _ ↦ le_max_right _ _
  obtain ⟨hfn, hin, hrn⟩ :=
    nonneg_measure_sum_props ν (b := fun i ↦ max (-a i) 0) fun _ ↦ le_max_right _ _
  have hreal := congrArg (fun μ : Measure Circle ↦ μ.real E)
    (@Measure.ext_of_forall_integral_zpow_eq _ _ hfp hfn fun m ↦ by
      rw [hip m, hin m, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun _ _ ↦ by
        rw [← sub_mul, ← Complex.ofReal_sub, max_zero_sub_eq_self]).trans (h m))
  rw [hrp E, hrn E, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hreal
  exact (Finset.sum_congr rfl fun _ _ ↦ by rw [← sub_mul, max_zero_sub_eq_self]).symm.trans hreal
private lemma sum_mul_measureReal_eq_zero {ι : Type*} [Fintype ι] (ν : ι → Measure Circle)
    [∀ i, IsFiniteMeasure (ν i)] (c : ι → ℂ)
    (h : ∀ m : ℤ, ∑ i : ι, c i * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i) = 0) (E : Set Circle) :
    ∑ i : ι, c i * ((ν i).real E : ℂ) = 0 := by
  have hconj : ∀ m : ℤ, ∑ i : ι, conj (c i) * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i) = 0 := fun m ↦ by
    have h0 := congrArg conj (h (-m)); rw [map_sum, map_zero] at h0
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans h0
    rw [map_mul, ← integral_conj]; congr 1
    exact integral_congr_ae (Eventually.of_forall fun z : Circle ↦ by
      dsimp only
      rw [← Circle.coe_zpow, ← Circle.coe_inv_eq_conj, ← zpow_neg, neg_neg, Circle.coe_zpow])
  have hpart : ∀ (a : ι → ℝ) (k s : ℂ), k ≠ 0 →
      (∀ i, k * (a i : ℂ) = c i + s * conj (c i)) → ∑ i : ι, a i * (ν i).real E = 0 :=
    fun a k s hk hks ↦ sum_smul_measureReal_eq_zero ν a (fun m ↦
      (mul_eq_zero.mp (by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, hks i],
          show ∑ i, (c i + s * conj (c i)) * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i) =
            (∑ i, c i * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i)) +
            s * ∑ i, conj (c i) * ∫ z : Circle, (z : ℂ) ^ m ∂(ν i) by
              simp_rw [add_mul, mul_assoc]; rw [Finset.sum_add_distrib, Finset.mul_sum],
          h m, hconj m, mul_zero, add_zero])).resolve_left hk) E
  have hre := hpart (fun i ↦ (c i).re) 2 1 two_ne_zero fun i ↦ by
    rw [one_mul, Complex.add_conj]; push_cast; ring
  have him := hpart (fun i ↦ (c i).im) (2 * Complex.I) (-1)
    (mul_ne_zero two_ne_zero Complex.I_ne_zero) fun i ↦ by
    rw [neg_one_mul, ← sub_eq_add_neg, Complex.sub_conj]; push_cast; ring
  rw [show ∑ i : ι, c i * ((ν i).real E : ℂ) = ((∑ i : ι, (c i).re * (ν i).real E : ℝ) : ℂ) +
      Complex.I * ((∑ i : ι, (c i).im * (ν i).real E : ℝ) : ℂ) by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Complex.ofReal_mul, Complex.ofReal_mul]; conv_lhs => rw [← Complex.re_add_im (c i)]
      ring, hre, him]; simp
private lemma dotProduct_single_add_smul_single {T : ℕ} (A : Matrix (Fin T) (Fin T) ℂ)
    (p q : Fin T) (a b : ℂ) :
    star (Pi.single p (1 : ℂ) + a • Pi.single q (1 : ℂ)) ⬝ᵥ
        (A *ᵥ (Pi.single p (1 : ℂ) + b • Pi.single q (1 : ℂ))) =
      A p p + b * A p q + star a * A q p + star a * b * A q q := by
  have h1 : ∀ r s : Fin T, star (Pi.single r (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single s (1 : ℂ)) = A r s :=
    fun r s ↦ by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply]
      rw [Finset.sum_eq_single r (fun _ _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ r) h)]
      simp only [ite_true, star_one, one_mul]
      rw [Finset.sum_eq_single s (fun _ _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ s) h)]
      simp
  simp only [star_add, star_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h1]; ring
private lemma dotProduct_single_self {T : ℕ} (A : Matrix (Fin T) (Fin T) ℂ) (r : Fin T) :
    star (Pi.single r (1 : ℂ)) ⬝ᵥ (A *ᵥ Pi.single r (1 : ℂ)) = A r r := by
  simpa only [zero_smul, add_zero, zero_mul, star_zero] using
    dotProduct_single_add_smul_single A r r 0 0
private lemma matrix_polar_entry {T : ℕ} (A : Matrix (Fin T) (Fin T) ℂ) (p q : Fin T) :
    A p q = hermitianPolarize (fun w ↦ star w ⬝ᵥ (A *ᵥ w)) p q := by
  rw [hermitianPolarize_def]
  have h1 := dotProduct_single_add_smul_single A p q 1 1
  have h2 := dotProduct_single_add_smul_single A p q (-1) (-1)
  have h3 := dotProduct_single_add_smul_single A p q (-Complex.I) (-Complex.I)
  have h4 := dotProduct_single_add_smul_single A p q Complex.I Complex.I
  simp only [one_smul, neg_smul, ← sub_eq_add_neg, star_one, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg] at h1 h2 h3 h4; rw [h1, h2, h3, h4]
  linear_combination (1 / 2 : ℂ) * A p q * Complex.I_sq - (1 / 2 : ℂ) * A q p * Complex.I_sq
private lemma isHermitian_of_forall_quad_im_zero {T : ℕ} (A : Matrix (Fin T) (Fin T) ℂ)
    (h : ∀ u : Fin T → ℂ, (star u ⬝ᵥ (A *ᵥ u)).im = 0) : A.IsHermitian := by
  ext p q; rw [Matrix.conjTranspose_apply]
  have hdiag : ∀ r : Fin T, (A r r).im = 0 := fun r ↦ by
    rw [← dotProduct_single_self A r]; exact h (Pi.single r 1)
  have h1 := h (Pi.single p 1 + (1 : ℂ) • Pi.single q 1)
  have hI := h (Pi.single p 1 + Complex.I • Pi.single q 1)
  rw [dotProduct_single_add_smul_single] at h1 hI
  rw [show star Complex.I * Complex.I = (1 : ℂ) by simp [Complex.conj_I, Complex.I_mul_I],
    one_mul] at hI
  simp only [one_mul, star_one, Complex.star_def, Complex.conj_I, neg_mul, Complex.add_im,
    Complex.neg_im, Complex.I_mul_im, hdiag p, hdiag q, zero_add, add_zero] at h1 hI
  apply Complex.ext <;> simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im] <;> linarith
/-- A $T \times T$ Hermitian positive-semidefinite matrix-valued finite Borel measure on `Circle`,
represented by quadratic-form Borel measures compatible with `hermitianPolarize`. -/
@[ext]
structure MatrixSpectralMeasure (T : ℕ) where
  /-- Nonnegative finite Borel measure on `Circle` for the quadratic form at `u`. -/
  quadMeasure : (Fin T → ℂ) → Measure Circle
  /-- Each quadratic-form measure is finite. -/
  isFiniteMeasure_quadMeasure : ∀ u : Fin T → ℂ, IsFiniteMeasure (quadMeasure u)
  /-- Quadratic-form evaluations agree with the polarized matrix quadratic form on every set. -/
  quadMeasure_real_eq_polarized : ∀ (u : Fin T → ℂ) (E : Set Circle),
    ((quadMeasure u).real E : ℂ) = ∑ p : Fin T, ∑ q : Fin T,
      star (u p) * hermitianPolarize (fun w ↦ ((quadMeasure w).real E : ℂ)) p q * u q
section MatrixSpectralMeasureAPI
variable {T : ℕ}
instance instIsFiniteMeasureQuadMeasure (M : MatrixSpectralMeasure T) (u : Fin T → ℂ) :
    IsFiniteMeasure (M.quadMeasure u) := M.isFiniteMeasure_quadMeasure u
/-- Polarized $(p, q)$-entry of a matrix spectral measure evaluated on `E : Set Circle`. -/
noncomputable def MatrixSpectralMeasure.entry (M : MatrixSpectralMeasure T)
    (p q : Fin T) (E : Set Circle) : ℂ :=
  hermitianPolarize (fun w ↦ ((M.quadMeasure w).real E : ℂ)) p q
theorem MatrixSpectralMeasure.entry_def (M : MatrixSpectralMeasure T) (p q : Fin T)
    (E : Set Circle) : M.entry p q E =
      hermitianPolarize (fun w ↦ ((M.quadMeasure w).real E : ℂ)) p q := by rw [entry]
/-- Matrix evaluation of a `MatrixSpectralMeasure` on `E : Set Circle`. -/
noncomputable def MatrixSpectralMeasure.eval (M : MatrixSpectralMeasure T)
    (E : Set Circle) : Matrix (Fin T) (Fin T) ℂ := Matrix.of fun p q ↦ M.entry p q E
theorem MatrixSpectralMeasure.eval_def (M : MatrixSpectralMeasure T) (E : Set Circle) :
    M.eval E = Matrix.of fun p q ↦ M.entry p q E := by rw [eval]
@[simp, grind =] theorem MatrixSpectralMeasure.eval_apply (M : MatrixSpectralMeasure T)
    (E : Set Circle) (p q : Fin T) : M.eval E p q = M.entry p q E := by rw [eval, Matrix.of_apply]
/-- Quadratic form of `M.eval E` at `u` equals `(M.quadMeasure u).real E`. -/
theorem MatrixSpectralMeasure.dotProduct_eval_mulVec (M : MatrixSpectralMeasure T)
    (u : Fin T → ℂ) (E : Set Circle) :
    star u ⬝ᵥ (M.eval E *ᵥ u) = ((M.quadMeasure u).real E : ℂ) := by
  rw [M.quadMeasure_real_eq_polarized u E]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, eval_apply, entry_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem MatrixSpectralMeasure.eval_isHermitian (M : MatrixSpectralMeasure T) (E : Set Circle) :
    (M.eval E).IsHermitian :=
  isHermitian_of_forall_quad_im_zero (M.eval E) fun u ↦ by
    rw [M.dotProduct_eval_mulVec u E, Complex.ofReal_im]
/-- For every set `E : Set Circle`, `M.eval E` is positive semidefinite. -/
theorem MatrixSpectralMeasure.eval_posSemidef (M : MatrixSpectralMeasure T) (E : Set Circle) :
    (M.eval E).PosSemidef :=
  Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨M.eval_isHermitian E, fun u ↦ by
    rw [M.dotProduct_eval_mulVec u E]
    exact Complex.nonneg_iff.mpr ⟨measureReal_nonneg, (Complex.ofReal_im _).symm⟩⟩
@[simp, grind =] theorem MatrixSpectralMeasure.entry_empty (M : MatrixSpectralMeasure T)
    (p q : Fin T) : M.entry p q ∅ = 0 := by simp [entry_def, hermitianPolarize_def]
@[simp, grind =] theorem MatrixSpectralMeasure.eval_empty (M : MatrixSpectralMeasure T) :
    M.eval ∅ = 0 := by ext p q; simp
/-- Finite additivity of `MatrixSpectralMeasure.entry` on disjoint sets. -/
theorem MatrixSpectralMeasure.entry_union (M : MatrixSpectralMeasure T)
    {E F : Set Circle} (hd : Disjoint E F) (hF : MeasurableSet F) (p q : Fin T) :
    M.entry p q (E ∪ F) = M.entry p q E + M.entry p q F := by
  have hu : ∀ u : Fin T → ℂ, (M.quadMeasure u).real (E ∪ F) =
      (M.quadMeasure u).real E + (M.quadMeasure u).real F := fun _ ↦ measureReal_union hd hF
  simp only [entry_def, hermitianPolarize_def, hu, Complex.ofReal_add]; ring
/-- Polarized $m$-th Fourier moment matrix of a `MatrixSpectralMeasure`. -/
noncomputable def MatrixSpectralMeasure.integralZpow (M : MatrixSpectralMeasure T) (m : ℤ) :
    Matrix (Fin T) (Fin T) ℂ :=
  Matrix.of fun p q ↦ hermitianPolarize (fun w ↦ ∫ z : Circle, (z : ℂ) ^ m ∂(M.quadMeasure w)) p q
theorem MatrixSpectralMeasure.integralZpow_def (M : MatrixSpectralMeasure T) (m : ℤ) :
    M.integralZpow m = Matrix.of fun p q ↦
      hermitianPolarize (fun w ↦ ∫ z : Circle, (z : ℂ) ^ m ∂(M.quadMeasure w)) p q := by
  rw [integralZpow]
@[simp, grind =] theorem MatrixSpectralMeasure.integralZpow_apply (M : MatrixSpectralMeasure T)
    (m : ℤ) (p q : Fin T) : M.integralZpow m p q =
      hermitianPolarize (fun w ↦ ∫ z : Circle, (z : ℂ) ^ m ∂(M.quadMeasure w)) p q := by
  rw [integralZpow, Matrix.of_apply]
end MatrixSpectralMeasureAPI
section HerglotzExistence
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ} {X : ℤ → Fin T → H}
/-- The canonical matrix-valued Herglotz spectral measure of a Hilbert-stationary process $X$. -/
noncomputable def matrixSpectralMeasure (hX : IsHilbertStationary X) : MatrixSpectralMeasure T where
  quadMeasure u := TauCeti.herglotzMeasure (fun m : ℤ ↦ star u ⬝ᵥ (hilbertAutocov X m *ᵥ u))
  isFiniteMeasure_quadMeasure _ := inferInstance
  quadMeasure_real_eq_polarized u E := by
    let μ := fun w ↦ TauCeti.herglotzMeasure (fun m : ℤ ↦ star w ⬝ᵥ (hilbertAutocov X m *ᵥ w))
    let ι := Option ((Fin T × Fin T) × Fin 4)
    let vec : ι → Fin T → ℂ
      | none => u | some ((p, q), ⟨0, _⟩) => Pi.single p 1 + Pi.single q 1
      | some ((p, q), ⟨1, _⟩) => Pi.single p 1 - Pi.single q 1
      | some ((p, q), ⟨2, _⟩) => Pi.single p 1 - Complex.I • Pi.single q 1
      | some ((p, q), ⟨3, _⟩) => Pi.single p 1 + Complex.I • Pi.single q 1
    let coeff : ι → ℂ
      | none => 1 | some ((p, q), ⟨0, _⟩) => -((1 / 4 : ℂ) * star (u p) * u q)
      | some ((p, q), ⟨1, _⟩) => (1 / 4 : ℂ) * star (u p) * u q
      | some ((p, q), ⟨2, _⟩) => -((1 / 4 : ℂ) * Complex.I * star (u p) * u q)
      | some ((p, q), ⟨3, _⟩) => (1 / 4 : ℂ) * Complex.I * star (u p) * u q
    have hexpand : ∀ g : (Fin T → ℂ) → ℂ, ∑ i : ι, coeff i * g (vec i) =
        g u - ∑ p : Fin T, ∑ q : Fin T, star (u p) * hermitianPolarize g p q * u q := fun g ↦ by
      rw [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_four, vec, coeff, one_mul, hermitianPolarize_def]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hE := sum_mul_measureReal_eq_zero (fun i ↦ μ (vec i)) coeff (fun m ↦ by
      simp_rw [show ∀ w, ∫ z : Circle, (z : ℂ) ^ m ∂(μ w) = star w ⬝ᵥ (hilbertAutocov X m *ᵥ w)
        from fun w ↦
          TauCeti.integral_zpow_herglotzMeasure (hX.isPositiveDefiniteSub_quadAutocov w) m]
      rw [hexpand (fun w ↦ star w ⬝ᵥ (hilbertAutocov X m *ᵥ w)), sub_eq_zero]
      conv_lhs => simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [← matrix_polar_entry (hilbertAutocov X m) p q]; ring) E
    rwa [hexpand (fun w ↦ ((μ w).real E : ℂ)), sub_eq_zero] at hE
theorem matrixSpectralMeasure_quadMeasure_def (hX : IsHilbertStationary X) (u : Fin T → ℂ) :
    (matrixSpectralMeasure hX).quadMeasure u =
      TauCeti.herglotzMeasure (fun m : ℤ ↦ star u ⬝ᵥ (hilbertAutocov X m *ᵥ u)) := by
  rw [matrixSpectralMeasure]
theorem integral_zpow_matrixSpectralMeasure_quadMeasure (hX : IsHilbertStationary X) (m : ℤ)
    (u : Fin T → ℂ) : ∫ z : Circle, (z : ℂ) ^ m ∂((matrixSpectralMeasure hX).quadMeasure u) =
      star u ⬝ᵥ (hilbertAutocov X m *ᵥ u) := by
  rw [matrixSpectralMeasure_quadMeasure_def]
  exact TauCeti.integral_zpow_herglotzMeasure (hX.isPositiveDefiniteSub_quadAutocov u) m
theorem matrixSpectralMeasure_integralZpow (hX : IsHilbertStationary X) (m : ℤ) :
    (matrixSpectralMeasure hX).integralZpow m = hilbertAutocov X m := by
  ext p q; rw [MatrixSpectralMeasure.integralZpow_apply]
  simp only [integral_zpow_matrixSpectralMeasure_quadMeasure hX m]
  exact (matrix_polar_entry (hilbertAutocov X m) p q).symm
theorem eq_matrixSpectralMeasure (hX : IsHilbertStationary X) {M : MatrixSpectralMeasure T}
    (hM : ∀ (m : ℤ) (u : Fin T → ℂ),
      star u ⬝ᵥ (hilbertAutocov X m *ᵥ u) = ∫ z : Circle, (z : ℂ) ^ m ∂(M.quadMeasure u)) :
    M = matrixSpectralMeasure hX :=
  MatrixSpectralMeasure.ext (funext fun u ↦ by
    rw [matrixSpectralMeasure_quadMeasure_def]; exact TauCeti.eq_herglotzMeasure fun m ↦ hM m u)
/-- **Multivariate Herglotz spectral measure theorem (existence and uniqueness)**. -/
theorem existsUnique_matrixSpectralMeasure (hX : IsHilbertStationary X) :
    ∃! M : MatrixSpectralMeasure T, ∀ (m : ℤ) (u : Fin T → ℂ),
      star u ⬝ᵥ (hilbertAutocov X m *ᵥ u) = ∫ z : Circle, (z : ℂ) ^ m ∂(M.quadMeasure u) :=
  ⟨matrixSpectralMeasure hX,
    fun m u ↦ (integral_zpow_matrixSpectralMeasure_quadMeasure hX m u).symm,
    fun _ hM ↦ eq_matrixSpectralMeasure hX hM⟩
end HerglotzExistence
end MatrixSpectralMeasureSection

/-! ### Section 3: Absolutely Continuous Spectral Density Matrix -/
section SpectralDensity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {T : ℕ}
/-- A $T$-variate process $X$ has spectral density matrix $f$ if $f$ is a.e. positive semidefinite
and entrywise integrable on $[-\pi, \pi]$ with $\Gamma_X(m)_{p, q} = (2\pi)^{-1} \int_{-\pi}^{\pi}
e^{i m \omega} f(\omega)_{p, q}\,d\omega$. -/
def HasSpectralDensity (X : ℤ → Fin T → H) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef) ∧
    (∀ p q : Fin T, IntegrableOn (fun ω ↦ f ω p q) (Set.Icc (-Real.pi) Real.pi) volume) ∧
    (∀ m : ℤ, ∀ p q : Fin T, hilbertAutocov X m p q = (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) * f ω p q)
/-- The normalized Lebesgue measure $(2\pi)^{-1} \mathrm{Leb}|_{[-\pi, \pi]}$ on $\mathbb{R}$. -/
noncomputable def spectralBaseMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi)
theorem spectralBaseMeasure_def : spectralBaseMeasure =
    ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi) := by
  rw [spectralBaseMeasure]
instance instIsProbabilityMeasureSpectralBaseMeasure :
    IsProbabilityMeasure spectralBaseMeasure where
  measure_univ := by
    rw [spectralBaseMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      Real.volume_Icc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity)), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
private lemma ae_of_ae_smul_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0∞} {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff, smul_apply, smul_eq_mul, ae_iff.mp hp, mul_zero]
private lemma integral_spectralBaseMeasure_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (g : ℝ → E) :
    ∫ ω, g ω ∂spectralBaseMeasure = ((2 * Real.pi : ℂ)⁻¹) • ∫ ω in (-Real.pi)..Real.pi, g ω := by
  rw [spectralBaseMeasure_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]
private lemma integrable_exp_mul_density {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc (-Real.pi) Real.pi) volume) (k : ℤ) :
    Integrable (fun ω : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ)) * g ω)
      (volume.restrict (Set.Icc (-Real.pi) Real.pi)) :=
  hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun ω ↦ by
      rw [show Complex.I * (k : ℂ) * (ω : ℂ) = (((k : ℝ) * ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
variable {X : ℤ → Fin T → H} {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
theorem hasSpectralDensity_iff : HasSpectralDensity X f ↔
    (∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef) ∧
      (∀ p q : Fin T, IntegrableOn (fun ω ↦ f ω p q) (Set.Icc (-Real.pi) Real.pi) volume) ∧
      (∀ m : ℤ, ∀ p q : Fin T, hilbertAutocov X m p q = (2 * Real.pi : ℂ)⁻¹ *
        ∫ ω in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) * f ω p q) := by
  rw [HasSpectralDensity]
theorem HasSpectralDensity.posSemidef_ae (hf : HasSpectralDensity X f) :
    ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef :=
  (hasSpectralDensity_iff.mp hf).1
theorem HasSpectralDensity.integrableOn (hf : HasSpectralDensity X f) (p q : Fin T) :
    IntegrableOn (fun ω ↦ f ω p q) (Set.Icc (-Real.pi) Real.pi) volume :=
  (hasSpectralDensity_iff.mp hf).2.1 p q
theorem HasSpectralDensity.hilbertAutocov_eq (hf : HasSpectralDensity X f) (m : ℤ) (p q : Fin T) :
    hilbertAutocov X m p q = (2 * Real.pi : ℂ)⁻¹ *
      ∫ ω in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) * f ω p q :=
  (hasSpectralDensity_iff.mp hf).2.2 m p q
/-- When $X$ has spectral density $f$, `(matrixSpectralMeasure hX).quadMeasure u` is the
`Circle.exp`-pushforward of $u^* f(\omega) u$ against `spectralBaseMeasure`. -/
theorem HasSpectralDensity.matrixSpectralMeasure_quadMeasure_eq (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) (u : Fin T → ℂ) :
    (matrixSpectralMeasure hX).quadMeasure u = (spectralBaseMeasure.withDensity
      (fun ω ↦ ENNReal.ofReal (star u ⬝ᵥ (f ω *ᵥ u)).re)).map Circle.exp := by
  let q : ℝ → ℂ := fun ω ↦ star u ⬝ᵥ (f ω *ᵥ u)
  let ρ : Measure ℝ := spectralBaseMeasure.withDensity (fun ω ↦ ENNReal.ofReal (q ω).re)
  have hq_re : Integrable (fun ω ↦ (q ω).re) spectralBaseMeasure :=
    Complex.reCLM.integrable_comp (((show q = fun ω ↦ ∑ p : Fin T, ∑ q' : Fin T,
      star (u p) * (f ω p q' * u q') by
        ext ω; simp only [q, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]) ▸
      integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q' _ ↦
        ((hf.integrableOn p q').mul_const (u q')).const_mul (star (u p))).smul_measure
      ENNReal.ofReal_ne_top)
  have hq_ae : ∀ᵐ ω ∂spectralBaseMeasure, 0 ≤ (q ω).re ∧ (q ω).im = 0 :=
    (ae_of_ae_smul_measure hf.posSemidef_ae).mono fun _ hω ↦
      let ⟨h1, h2⟩ := Complex.nonneg_iff.mp (hω.dotProduct_mulVec_nonneg u); ⟨h1, h2.symm⟩
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (hq_ae.mono fun _ h ↦ h.1)).mp hq_re.hasFiniteIntegral⟩
  have : IsFiniteMeasure (ρ.map Circle.exp) := Measure.isFiniteMeasure_map ρ Circle.exp
  rw [matrixSpectralMeasure_quadMeasure_def]; symm
  refine TauCeti.eq_herglotzMeasure (μ := ρ.map Circle.exp) fun m ↦ ?_
  rw [integral_map Circle.exp.continuous.aemeasurable
      (continuous_circle_zpow m).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀
      hq_re.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (hq_ae.mono fun ω ⟨hre, him⟩ ↦ by
      rw [ENNReal.toReal_ofReal hre, Complex.real_smul, Circle.coe_exp, ← Complex.exp_int_mul,
        show (m : ℂ) * ((ω : ℂ) * Complex.I) = Complex.I * (m : ℂ) * (ω : ℂ) by ring,
        show ((q ω).re : ℂ) = q ω from Complex.ext rfl (by simp [him]), mul_comm])]
  let term : Fin T → Fin T → ℝ → ℂ := fun p q' ω ↦
    star (u p) * ((Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) * f ω p q') * u q')
  have hti : ∀ p q', Integrable (term p q') spectralBaseMeasure := fun p q' ↦ by
    rw [spectralBaseMeasure_def]
    exact (((integrable_exp_mul_density (hf.integrableOn p q') m).mul_const (u q')).const_mul
      (star (u p))).smul_measure ENNReal.ofReal_ne_top
  rw [show (fun ω : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) * q ω) =
      fun ω : ℝ ↦ ∑ p : Fin T, ∑ q' : Fin T, term p q' ω by
        ext ω; simp only [q, term, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q' _ ↦ hti p q']
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [integral_finsetSum Finset.univ fun q' _ ↦ hti p q']
    exact Finset.sum_congr rfl fun q' _ ↦ by
      simp only [term, integral_const_mul, integral_mul_const,
        integral_spectralBaseMeasure_eq_intervalIntegral, smul_eq_mul, hf.hilbertAutocov_eq m p q']
/-- A Hilbert-stationary process admitting a spectral density has an atom-free spectral measure. -/
theorem HasSpectralDensity.quadMeasure_singleton_eq_zero (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) (u : Fin T → ℂ) (ζ : Circle) :
    (matrixSpectralMeasure hX).quadMeasure u {ζ} = 0 := by
  rw [hf.matrixSpectralMeasure_quadMeasure_eq hX u,
    Measure.map_apply Circle.exp.continuous.measurable (measurableSet_singleton ζ),
    withDensity_apply _ (Circle.exp.continuous.measurable (measurableSet_singleton ζ))]
  have hpre : (Circle.exp ⁻¹' {ζ}).Countable := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    exact (Set.countable_range (fun k : ℤ ↦ θ + k * (2 * Real.pi))).mono fun x hx ↦ by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hx; exact ⟨k, by linarith⟩
  rw [Measure.restrict_eq_zero.mpr (by
    rw [spectralBaseMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply (Circle.exp.continuous.measurable (measurableSet_singleton ζ)),
      measure_mono_null Set.inter_subset_left (hpre.measure_zero volume), mul_zero]),
    lintegral_zero_measure]
private lemma fourier_two_pi_coe (k : ℤ) (ω : ℝ) :
    @fourier (2 * Real.pi) k (ω : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ)) := by
  rw [fourier_coe_apply]; congr 1
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; push_cast; ring
private lemma equivIoc_two_pi_coe (x : ℝ) (hx : x ∈ Set.Ioc (-Real.pi) Real.pi) :
    have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
    ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (x : AddCircle (2 * Real.pi))) : ℝ) = x := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  exact congrArg Subtype.val ((AddCircle.equivIoc (2 * Real.pi) (-Real.pi)).right_inv
    ⟨x, by simpa only [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hx⟩)
end SpectralDensity

/-! ### Section 4: Weighted Spectral Sesquilinear Form and Trigonometric Polynomial Isometry -/
section SpectralSesqSection
variable {T : ℕ}
/-- Weighted spectral sesquilinear form with respect to $f$, conjugate-linear in the first slot
and linear in the second. -/
noncomputable def spectralSesq (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (φ ψ : ℝ → Fin T → ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ *
    ∫ ω in (-Real.pi)..Real.pi, ∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * ψ ω p
theorem spectralSesq_def (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (φ ψ : ℝ → Fin T → ℂ) :
    spectralSesq f φ ψ = (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      ∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * ψ ω p := by rw [spectralSesq]
@[simp, grind =] theorem spectralSesq_zero_left (f : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (ψ : ℝ → Fin T → ℂ) : spectralSesq f 0 ψ = 0 := by simp [spectralSesq_def]
@[simp, grind =] theorem spectralSesq_zero_right (f : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (φ : ℝ → Fin T → ℂ) : spectralSesq f φ 0 = 0 := by simp [spectralSesq_def]
theorem spectralSesq_smul_left (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (c : ℂ)
    (φ ψ : ℝ → Fin T → ℂ) : spectralSesq f (c • φ) ψ = star c * spectralSesq f φ ψ := by
  rw [spectralSesq_def, spectralSesq_def, show (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star ((c • φ) ω q) * f ω p q * ψ ω p) = fun ω ↦ star c * ∑ p : Fin T, ∑ q : Fin T,
      star (φ ω q) * f ω p q * ψ ω p by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul]; ring
theorem spectralSesq_smul_right (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (c : ℂ)
    (φ ψ : ℝ → Fin T → ℂ) : spectralSesq f φ (c • ψ) = c * spectralSesq f φ ψ := by
  rw [spectralSesq_def, spectralSesq_def, show (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (φ ω q) * f ω p q * (c • ψ) ω p) = fun ω ↦ c * ∑ p : Fin T, ∑ q : Fin T,
      star (φ ω q) * f ω p q * ψ ω p by
    ext ω; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_const_mul]; ring
theorem spectralSesq_add_left (f : ℝ → Matrix (Fin T) (Fin T) ℂ) {φ₁ φ₂ ψ : ℝ → Fin T → ℂ}
    (h₁ : IntervalIntegrable (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (φ₁ ω q) * f ω p q * ψ ω p) volume (-Real.pi) Real.pi)
    (h₂ : IntervalIntegrable (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (φ₂ ω q) * f ω p q * ψ ω p) volume (-Real.pi) Real.pi) :
    spectralSesq f (φ₁ + φ₂) ψ = spectralSesq f φ₁ ψ + spectralSesq f φ₂ ψ := by
  rw [spectralSesq_def, spectralSesq_def, spectralSesq_def, ← mul_add,
    ← intervalIntegral.integral_add h₁ h₂]
  exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib])
theorem spectralSesq_add_right (f : ℝ → Matrix (Fin T) (Fin T) ℂ) {φ ψ₁ ψ₂ : ℝ → Fin T → ℂ}
    (h₁ : IntervalIntegrable (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (φ ω q) * f ω p q * ψ₁ ω p) volume (-Real.pi) Real.pi)
    (h₂ : IntervalIntegrable (fun ω ↦ ∑ p : Fin T, ∑ q : Fin T,
      star (φ ω q) * f ω p q * ψ₂ ω p) volume (-Real.pi) Real.pi) :
    spectralSesq f φ (ψ₁ + ψ₂) = spectralSesq f φ ψ₁ + spectralSesq f φ ψ₂ := by
  rw [spectralSesq_def, spectralSesq_def, spectralSesq_def, ← mul_add,
    ← intervalIntegral.integral_add h₁ h₂]
  exact congrArg _ (intervalIntegral.integral_congr fun _ _ ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
/-- Vector-valued trigonometric polynomial $\omega \mapsto \sum_{(k, p)} c_{k, p} e^{i k \omega}
\delta_p$. -/
noncomputable def trigPolyVec (c : (ℤ × Fin T) →₀ ℂ) (ω : ℝ) (p : Fin T) : ℂ :=
  c.sum fun kp a ↦ if kp.2 = p then a * Complex.exp (Complex.I * (kp.1 : ℂ) * (ω : ℂ)) else 0
theorem trigPolyVec_def (c : (ℤ × Fin T) →₀ ℂ) (ω : ℝ) (p : Fin T) :
    trigPolyVec c ω p = c.sum fun kp a ↦
      if kp.2 = p then a * Complex.exp (Complex.I * (kp.1 : ℂ) * (ω : ℂ)) else 0 := by
  rw [trigPolyVec]
@[simp, grind =] theorem trigPolyVec_zero : trigPolyVec (0 : (ℤ × Fin T) →₀ ℂ) = 0 := by
  ext ω p; simp [trigPolyVec_def]
@[simp, grind =] theorem trigPolyVec_single (k : ℤ) (p : Fin T) (a : ℂ) (ω : ℝ) (q : Fin T) :
    trigPolyVec (Finsupp.single (k, p) a) ω q =
      if p = q then a * Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ)) else 0 := by
  rw [trigPolyVec_def, Finsupp.sum_single_index (by simp)]
variable {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
/-- Conjugate symmetry of `spectralSesq` when $f$ is a.e. Hermitian on $[-\pi, \pi]$. -/
theorem spectralSesq_conj_symm
    (hf : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).IsHermitian)
    (φ ψ : ℝ → Fin T → ℂ) : star (spectralSesq f ψ φ) = spectralSesq f φ ψ := by
  rw [spectralSesq_def, spectralSesq_def, star_mul',
    show star ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ by simp]; congr 1
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  change starRingEnd ℂ (∫ ω, _ ∂volume.restrict (Set.Icc (-Real.pi) Real.pi)) = _
  rw [← integral_conj]; refine integral_congr_ae (hf.mono fun ω hω ↦ ?_)
  simp only [map_sum, map_mul, ← RCLike.star_def, star_star]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [show star (f ω q p) = f ω p q by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hω.eq p) q]; ring
/-- Positive semidefiniteness of `spectralSesq` when $f$ is a.e. positive semidefinite. -/
theorem spectralSesq_self_nonneg
    (hf : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef)
    (φ : ℝ → Fin T → ℂ) : 0 ≤ spectralSesq f φ φ := by
  rw [spectralSesq_def, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  let g : ℝ → ℂ := fun ω ↦ ∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * φ ω p
  have hpt : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), 0 ≤ (g ω).re ∧ (g ω).im = 0 :=
    hf.mono fun ω hω ↦ by
      have hq := hω.dotProduct_mulVec_nonneg (star (φ ω))
      rw [show star (star (φ ω)) ⬝ᵥ (f ω *ᵥ star (φ ω)) = g ω by
        simp only [g, star_star, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring] at hq
      exact ⟨(Complex.nonneg_iff.mp hq).1, (Complex.nonneg_iff.mp hq).2.symm⟩
  change 0 ≤ (2 * Real.pi : ℂ)⁻¹ * ∫ ω, g ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi)
  rw [show ∫ ω, g ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi) =
        ((∫ ω, (g ω).re ∂volume.restrict (Set.Icc (-Real.pi) Real.pi) : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (hpt.mono fun ω ⟨_, him⟩ ↦ Complex.ext rfl (by simp [him])),
    show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul]
  exact Complex.nonneg_iff.mpr ⟨mul_nonneg (inv_nonneg.mpr (by positivity))
    (integral_nonneg_of_ae (hpt.mono fun _ h ↦ h.1)), (Complex.ofReal_im _).symm⟩
theorem spectralSesq_self_re_nonneg
    (hf : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef)
    (φ : ℝ → Fin T → ℂ) : 0 ≤ (spectralSesq f φ φ).re :=
  (Complex.nonneg_iff.mp (spectralSesq_self_nonneg hf φ)).1
theorem spectralSesq_self_im_eq_zero
    (hf : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef)
    (φ : ℝ → Fin T → ℂ) : (spectralSesq f φ φ).im = 0 :=
  (Complex.nonneg_iff.mp (spectralSesq_self_nonneg hf φ)).2.symm
/-- **Trigonometric polynomial spectral isometry**: inner products of finite linear combinations
of $X$ equal `spectralSesq` of their associated trigonometric polynomials. -/
theorem inner_linearCombination_eq_spectralSesq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f) (c₁ c₂ : (ℤ × Fin T) →₀ ℂ) :
    ⟪Finsupp.linearCombination ℂ (fun kp : ℤ × Fin T ↦ X kp.1 kp.2) c₁,
      Finsupp.linearCombination ℂ (fun kp : ℤ × Fin T ↦ X kp.1 kp.2) c₂⟫_ℂ =
      spectralSesq f (trigPolyVec c₁) (trigPolyVec c₂) := by
  let term : (ℤ × Fin T) → (ℤ × Fin T) → ℝ → ℂ := fun a b ω ↦
    (star (c₁ a) * Complex.exp (-(Complex.I * (a.1 : ℂ) * (ω : ℂ)))) * f ω b.2 a.2 *
      (c₂ b * Complex.exp (Complex.I * (b.1 : ℂ) * (ω : ℂ)))
  have hterm_eq : ∀ a b ω, term a b ω = (star (c₁ a) * c₂ b) *
      (Complex.exp (Complex.I * ((b.1 - a.1 : ℤ) : ℂ) * (ω : ℂ)) * f ω b.2 a.2) := fun a b ω ↦ by
    dsimp only [term]
    rw [← show Complex.exp (-(Complex.I * (a.1 : ℂ) * (ω : ℂ))) *
        Complex.exp (Complex.I * (b.1 : ℂ) * (ω : ℂ)) =
        Complex.exp (Complex.I * ((b.1 - a.1 : ℤ) : ℂ) * (ω : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring
  have hint_ab : ∀ a b, Integrable (term a b) spectralBaseMeasure := fun a b ↦ by
    rw [show term a b = _ from funext (hterm_eq a b), spectralBaseMeasure_def]
    exact ((integrable_exp_mul_density (hf.integrableOn b.2 a.2) (b.1 - a.1)).const_mul
      _).smul_measure ENNReal.ofReal_ne_top
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    sum_inner, spectralSesq_def, ← smul_eq_mul, ← integral_spectralBaseMeasure_eq_intervalIntegral]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← RCLike.star_def]
  rw [show ∑ a ∈ c₁.support, ∑ b ∈ c₂.support, star (c₁ a) * (c₂ b * ⟪X a.1 a.2, X b.1 b.2⟫_ℂ) =
      ∑ a ∈ c₁.support, ∑ b ∈ c₂.support, ∫ ω, term a b ω ∂spectralBaseMeasure from
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [hX.inner_eq_hilbertAutocov b.1 a.1 b.2 a.2, hf.hilbertAutocov_eq (b.1 - a.1) b.2 a.2]
      simp_rw [hterm_eq a b]
      rw [integral_const_mul, integral_spectralBaseMeasure_eq_intervalIntegral, smul_eq_mul]; ring,
    Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum c₂.support fun b _ ↦ hint_ab a b).symm,
    ← integral_finsetSum c₁.support fun a _ ↦ integrable_finsetSum c₂.support fun b _ ↦ hint_ab a b]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hconj : ∀ k : ℤ, star (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ))) =
      Complex.exp (-(Complex.I * (k : ℂ) * (ω : ℂ))) := fun k ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  symm
  calc ∑ p : Fin T, ∑ q : Fin T, star (trigPolyVec c₁ ω q) * f ω p q * trigPolyVec c₂ ω p
      = ∑ p : Fin T, ∑ q : Fin T, ∑ a ∈ c₁.support, ∑ b ∈ c₂.support,
          if a.2 = q ∧ b.2 = p then term a b ω else 0 :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          simp only [trigPolyVec_def, Finsupp.sum, star_sum, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            by_cases ha : a.2 = q <;> by_cases hb : b.2 = p <;>
              simp [ha, hb, term, star_mul', hconj]
    _ = ∑ a ∈ c₁.support, ∑ b ∈ c₂.support, term a b ω := by
        simp_rw [ite_and]
        trans ∑ p : Fin T, ∑ a ∈ c₁.support, ∑ b ∈ c₂.support,
            if b.2 = p then term a b ω else 0
        · exact Finset.sum_congr rfl fun p _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by simp
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦ by simp
/-- Norm-squared isometry on finite linear combinations of $X$. -/
theorem norm_sq_linearCombination_eq_re_spectralSesq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {X : ℤ → Fin T → H}
    (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f) (c : (ℤ × Fin T) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun kp : ℤ × Fin T ↦ X kp.1 kp.2) c‖ ^ 2 =
      (spectralSesq f (trigPolyVec c) (trigPolyVec c)).re := by
  rw [@norm_sq_eq_re_inner ℂ, inner_linearCombination_eq_spectralSesq hX hf c c]; rfl
end SpectralSesqSection

/-! ### Section 5: Kolmogorov Spectral Isometry and Karhunen–Cramér Representation -/
section SpectralIsometrySection
variable {T : ℕ}
/-- Pointwise square-root embedding $\omega \mapsto \mathrm{toLp}_2((f(\omega)^{1/2})^\top
\varphi(\omega))$ into `EuclideanSpace ℂ (Fin T)`. -/
noncomputable def spectralSqrtApply (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (φ : ℝ → Fin T → ℂ)
    (ω : ℝ) : EuclideanSpace ℂ (Fin T) := WithLp.toLp 2 ((CFC.sqrt (f ω))ᵀ *ᵥ φ ω)
theorem spectralSqrtApply_def (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (φ : ℝ → Fin T → ℂ) (ω : ℝ) :
    spectralSqrtApply f φ ω = WithLp.toLp 2 ((CFC.sqrt (f ω))ᵀ *ᵥ φ ω) := by rw [spectralSqrtApply]
@[simp, grind =] theorem spectralSqrtApply_zero (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (ω : ℝ) :
    spectralSqrtApply f 0 ω = 0 := by ext r; simp [spectralSqrtApply_def]
theorem spectralSqrtApply_sub (f : ℝ → Matrix (Fin T) (Fin T) ℂ) (φ ψ : ℝ → Fin T → ℂ) (ω : ℝ) :
    spectralSqrtApply f (φ - ψ) ω = spectralSqrtApply f φ ω - spectralSqrtApply f ψ ω := by
  ext r; simp [spectralSqrtApply_def, Matrix.mulVec_sub]
section SpectralSqrtProps
variable {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
/-- Pointwise Euclidean inner product of `spectralSqrtApply` reproduces the spectral form. -/
theorem spectralSqrtApply_inner {ω : ℝ} (hω : (f ω).PosSemidef) (φ ψ : ℝ → Fin T → ℂ) :
    ⟪spectralSqrtApply f φ ω, spectralSqrtApply f ψ ω⟫_ℂ =
      ∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * ψ ω p := by
  rw [spectralSqrtApply_def, spectralSqrtApply_def, PiLp.inner_apply]
  set S : Matrix (Fin T) (Fin T) ℂ := CFC.sqrt (f ω)
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (f ω))
  have hS_sq : S * S = f ω := CFC.sqrt_mul_sqrt_self (f ω) (Matrix.nonneg_iff_posSemidef.mpr hω)
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, RCLike.inner_apply, map_sum,
    map_mul, Finset.sum_mul, Finset.mul_sum]
  calc ∑ r : Fin T, ∑ q : Fin T, ∑ p : Fin T,
          S p r * ψ ω p * ((starRingEnd ℂ) (S q r) * (starRingEnd ℂ) (φ ω q))
      = ∑ p : Fin T, ∑ q : Fin T, ∑ r : Fin T, star (φ ω q) * (S p r * S r q) * ψ ω p := by
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by
            rw [show (starRingEnd ℂ) (S q r) = S r q by
              simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS_psd.1.eq r) q,
              ← RCLike.star_def]; ring
    _ = ∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * ψ ω p :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
          rw [← Finset.sum_mul, ← Finset.mul_sum, show ∑ r : Fin T, S p r * S r q = f ω p q by
            simpa [Matrix.mul_apply] using congrFun (congrFun hS_sq p) q]
theorem spectralSqrtApply_norm_sq {ω : ℝ} (hω : (f ω).PosSemidef) (φ : ℝ → Fin T → ℂ) :
    ‖spectralSqrtApply f φ ω‖ ^ 2 =
      (∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * φ ω p).re := by
  rw [@norm_sq_eq_re_inner ℂ, spectralSqrtApply_inner hω φ φ]; rfl
private lemma posSemidef_diag_re_nonneg {A : Matrix (Fin T) (Fin T) ℂ} (hA : A.PosSemidef)
    (p : Fin T) : 0 ≤ (A p p).re := by
  have hd := hA.dotProduct_mulVec_nonneg (Pi.single p 1)
  rw [dotProduct_single_self] at hd; exact (Complex.nonneg_iff.mp hd).1
private lemma spectralSqrtApply_single_norm_sq {ω : ℝ} (hω : (f ω).PosSemidef) (p : Fin T)
    (g : ℝ → ℂ) : ‖spectralSqrtApply f (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ)) ω‖ ^ 2 =
      ‖g ω‖ ^ 2 * (f ω p p).re := by
  rw [spectralSqrtApply_norm_sq hω, Finset.sum_eq_single p
      (fun _ _ hp' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Pi.single_eq_of_ne hp'])
      (fun hp ↦ absurd (Finset.mem_univ p) hp),
    Finset.sum_eq_single p (fun _ _ hq ↦ by simp [Pi.single_eq_of_ne hq])
      (fun hp ↦ absurd (Finset.mem_univ p) hp), Pi.single_eq_same,
    show star (g ω) * f ω p p * g ω = ((‖g ω‖ ^ 2 : ℝ) : ℂ) * f ω p p by
      rw [mul_comm (star (g ω)) (f ω p p), mul_assoc, mul_comm (star (g ω)) (g ω),
        RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; ring, Complex.re_ofReal_mul]
private lemma aestronglyMeasurable_matrix_sqrt (hf : AEMeasurable f spectralBaseMeasure) :
    AEStronglyMeasurable (fun ω ↦ CFC.sqrt (f ω)) spectralBaseMeasure := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedSpace ℝ (Matrix (Fin T) (Fin T) ℂ) :=
    NormedSpace.restrictScalars ℝ ℂ (Matrix (Fin T) (Fin T) ℂ)
  exact (CFC.measurable_sqrt.comp_aemeasurable hf).aestronglyMeasurable
/-- Every bounded `AEStronglyMeasurable` vector function maps via `spectralSqrtApply` into
$L^2(\mathrm{spectralBaseMeasure}; \mathbb{C}^T)$. -/
theorem memLp_spectralSqrtApply_of_bounded
    (hf_psd : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef)
    (hf_int : ∀ p q : Fin T, IntegrableOn (fun ω ↦ f ω p q) (Set.Icc (-Real.pi) Real.pi) volume)
    {φ : ℝ → Fin T → ℂ} (hφ_meas : AEStronglyMeasurable φ spectralBaseMeasure)
    {C : ℝ} (hφ_bdd : ∀ᵐ ω ∂spectralBaseMeasure, ∀ p : Fin T, ‖φ ω p‖ ≤ C) :
    MemLp (spectralSqrtApply f φ) 2 spectralBaseMeasure := by
  have hf_int' : ∀ p q : Fin T, Integrable (fun ω ↦ f ω p q) spectralBaseMeasure := fun p q ↦ by
    rw [spectralBaseMeasure_def]; exact (hf_int p q).smul_measure ENNReal.ofReal_ne_top
  have hpair_cont : Continuous
      (fun p : Matrix (Fin T) (Fin T) ℂ × (Fin T → ℂ) ↦ WithLp.toLp 2 (p.1ᵀ *ᵥ p.2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin T ↦ ℂ)).comp (continuous_pi fun r ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuous_finsetSum Finset.univ fun q _ ↦ ((continuous_apply r).comp
      ((continuous_apply q).comp (continuous_fst :
        Continuous fun p : (Fin T → Fin T → ℂ) × (Fin T → ℂ) ↦ p.1))).mul
      ((continuous_apply q).comp continuous_snd)
  have haesm : AEStronglyMeasurable (spectralSqrtApply f φ) spectralBaseMeasure :=
    hpair_cont.comp_aestronglyMeasurable ((aestronglyMeasurable_matrix_sqrt
      ((Matrix.ofMeasurableEquiv (Fin T) (Fin T) ℂ).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr fun p ↦ aemeasurable_pi_iff.mpr fun q ↦
          (hf_int' p q).aestronglyMeasurable.aemeasurable))).prodMk hφ_meas)
  rw [memLp_two_iff_integrable_sq_norm haesm]
  let M : ℝ := max C 0
  refine ((integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
    (hf_int' p q).norm).const_mul (M ^ 2)).mono' (haesm.norm.pow 2) ?_
  filter_upwards [ae_of_ae_smul_measure hf_psd, hφ_bdd] with ω hω hC
  rw [Real.norm_of_nonneg (sq_nonneg _), spectralSqrtApply_norm_sq hω φ]
  calc (∑ p : Fin T, ∑ q : Fin T, star (φ ω q) * f ω p q * φ ω p).re
      ≤ ∑ p : Fin T, ∑ q : Fin T, ‖star (φ ω q) * f ω p q * φ ω p‖ :=
        (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ ≤ M ^ 2 * ∑ p : Fin T, ∑ q : Fin T, ‖f ω p q‖ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
        rw [norm_mul, norm_mul, norm_star]
        have hprod : ‖φ ω q‖ * ‖φ ω p‖ ≤ M ^ 2 := by
          rw [sq]; exact mul_le_mul ((hC q).trans (le_max_left C 0))
            ((hC p).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right C 0)
        nlinarith [norm_nonneg (f ω p q)]
/-- The $L^2(\mathrm{spectralBaseMeasure}; \mathbb{C}^T)$ inner product of `spectralSqrtApply`
images coincides with `spectralSesq`. -/
theorem inner_toLp_spectralSqrtApply
    (hf_psd : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef)
    {φ ψ : ℝ → Fin T → ℂ} (hφ : MemLp (spectralSqrtApply f φ) 2 spectralBaseMeasure)
    (hψ : MemLp (spectralSqrtApply f ψ) 2 spectralBaseMeasure) :
    ⟪hφ.toLp (spectralSqrtApply f φ), hψ.toLp (spectralSqrtApply f ψ)⟫_ℂ = spectralSesq f φ ψ := by
  rw [L2.inner_def, spectralSesq_def, ← smul_eq_mul,
    ← integral_spectralBaseMeasure_eq_intervalIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp, ae_of_ae_smul_measure hf_psd] with ω h1 h2 hω
  rw [h1, h2, spectralSqrtApply_inner hω φ ψ]
end SpectralSqrtProps
section SpectralL2Space
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Orthogonal-increment spectral process on $[-\pi, \pi]$ for spectral density $f$. -/
def IsOrthogonalIncrementProcess (Z : ℝ → Fin T → H) (f : ℝ → Matrix (Fin T) (Fin T) ℂ) : Prop :=
  (∀ p : Fin T, Z (-Real.pi) p = 0) ∧
    (∀ {a b c d : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ Real.pi →
      ∀ p q : Fin T, ⟪Z d q - Z c q, Z b p - Z a p⟫_ℂ = 0) ∧
    (∀ {a b : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → ∀ p q : Fin T,
      ⟪Z b q - Z a q, Z b p - Z a p⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ ω in a..b, f ω p q)
theorem isOrthogonalIncrementProcess_iff {Z : ℝ → Fin T → H}
    {f : ℝ → Matrix (Fin T) (Fin T) ℂ} :
    IsOrthogonalIncrementProcess Z f ↔
      (∀ p : Fin T, Z (-Real.pi) p = 0) ∧
        (∀ {a b c d : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ Real.pi →
          ∀ p q : Fin T, ⟪Z d q - Z c q, Z b p - Z a p⟫_ℂ = 0) ∧
        (∀ {a b : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → ∀ p q : Fin T,
          ⟪Z b q - Z a q, Z b p - Z a p⟫_ℂ = (2 * Real.pi : ℂ)⁻¹ * ∫ ω in a..b, f ω p q) := by
  rw [IsOrthogonalIncrementProcess]
/-- Uniform $N$-grid Riemann–Stieltjes sum for $\int_{-\pi}^{\pi} g(\omega)\,dZ_p(\omega)$. -/
noncomputable def spectralRiemannSum (Z : ℝ → Fin T → H) (g : ℝ → ℂ) (N : ℕ) (p : Fin T) : H :=
  ∑ j : Fin N, g (-Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) •
    (Z (-Real.pi + (((j : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) p -
      Z (-Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) p)
theorem spectralRiemannSum_def (Z : ℝ → Fin T → H) (g : ℝ → ℂ) (N : ℕ) (p : Fin T) :
    spectralRiemannSum Z g N p = ∑ j : Fin N,
      g (-Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) •
        (Z (-Real.pi + (((j : ℕ) + 1 : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) p -
          Z (-Real.pi + ((j : ℕ) : ℝ) * (2 * Real.pi / (N : ℝ))) p) := by
  rw [spectralRiemannSum]
private lemma piSingle_props (p : Fin T) {g : ℝ → ℂ}
    (hg : AEStronglyMeasurable g spectralBaseMeasure) {C : ℝ}
    (hC : ∀ᵐ ω ∂spectralBaseMeasure, ‖g ω‖ ≤ C) :
    AEStronglyMeasurable (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ)) spectralBaseMeasure ∧
      ∀ᵐ ω ∂spectralBaseMeasure, ∀ r : Fin T, ‖(Pi.single p (g ω) : Fin T → ℂ) r‖ ≤ max C 0 :=
  ⟨aestronglyMeasurable_iff_aemeasurable.mpr (aemeasurable_pi_iff.mpr fun r ↦ by
      by_cases hr : r = p
      · subst hr; simp only [Pi.single_eq_same]; exact hg.aemeasurable
      · simp only [Pi.single_eq_of_ne hr]; exact aemeasurable_const),
    hC.mono fun ω hω r ↦ by
      by_cases hr : r = p
      · subst hr; simp only [Pi.single_eq_same]; exact hω.trans (le_max_left C 0)
      · simp [Pi.single_eq_of_ne hr]⟩
private lemma spectralExp_props (k : ℤ) (p : Fin T) :
    AEStronglyMeasurable
      (fun ω : ℝ ↦ (Pi.single p (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ))) : Fin T → ℂ))
      spectralBaseMeasure ∧ ∀ᵐ ω : ℝ ∂spectralBaseMeasure, ∀ r : Fin T,
        ‖(Pi.single p (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ))) : Fin T → ℂ) r‖ ≤ max 1 0 :=
  piSingle_props p (g := fun ω : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ)))
    (Continuous.aestronglyMeasurable (by fun_prop)) (C := 1) (Eventually.of_forall fun ω ↦ by
      rw [show Complex.I * (k : ℂ) * (ω : ℂ) = (((k : ℝ) * ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
private lemma spectralSqrtApply_sum_smul_single {ι : Type*} (f : ℝ → Matrix (Fin T) (Fin T) ℂ)
    (s : Finset ι) (a : ι → ℂ) (g : ι → ℝ → ℂ) (p : Fin T) (ω : ℝ) :
    ∑ i ∈ s, a i • spectralSqrtApply f (fun ω' ↦ (Pi.single p (g i ω') : Fin T → ℂ)) ω =
      spectralSqrtApply f (fun ω' ↦ (Pi.single p (∑ i ∈ s, a i * g i ω') : Fin T → ℂ)) ω := by
  ext r; simp only [spectralSqrtApply_def, WithLp.ofLp_toLp, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hqp : q = p
  · subst hqp; simp only [Pi.single_eq_same, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp [Pi.single_eq_of_ne hqp]
variable {X : ℤ → Fin T → H} {f : ℝ → Matrix (Fin T) (Fin T) ℂ}
/-- Every Fourier mode $\omega \mapsto e^{i k \omega} \delta_p$ embeds into
$L^2(\mathrm{spectralBaseMeasure}; \mathbb{C}^T)$ under `spectralSqrtApply`. -/
theorem memLp_spectralSqrtApply_exp (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T) :
    MemLp (spectralSqrtApply f
      (fun ω ↦ (Pi.single p (Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ))) : Fin T → ℂ)))
      2 spectralBaseMeasure :=
  memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn
    (spectralExp_props k p).1 (spectralExp_props k p).2
/-- The $L^2(\mathrm{spectralBaseMeasure}; \mathbb{C}^T)$ representative of
$e^{i k \omega}\delta_p$. -/
noncomputable def spectralExpLp (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T) :
    Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure :=
  (memLp_spectralSqrtApply_exp hf k p).toLp _
theorem spectralExpLp_def (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T) :
    spectralExpLp hf k p = (memLp_spectralSqrtApply_exp hf k p).toLp _ := by rw [spectralExpLp]
/-- Inner products of Fourier modes `spectralExpLp` match inner products of the process $X$. -/
theorem inner_spectralExpLp (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f)
    (k l : ℤ) (p q : Fin T) :
    ⟪spectralExpLp hf l q, spectralExpLp hf k p⟫_ℂ = ⟪X l q, X k p⟫_ℂ := by
  rw [spectralExpLp_def, spectralExpLp_def, inner_toLp_spectralSqrtApply hf.posSemidef_ae,
    spectralSesq_def, hX.inner_eq_hilbertAutocov k l p q, hf.hilbertAutocov_eq (k - l) p q]
  congr 1; refine intervalIntegral.integral_congr fun ω _ ↦ ?_
  rw [Finset.sum_eq_single p (fun _ _ hp' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [Pi.single_eq_of_ne hp']) (fun hp ↦ absurd (Finset.mem_univ p) hp),
    Finset.sum_eq_single q (fun _ _ hq' ↦ by simp [Pi.single_eq_of_ne hq'])
      (fun hq ↦ absurd (Finset.mem_univ q) hq), Pi.single_eq_same, Pi.single_eq_same]
  rw [← show star (Complex.exp (Complex.I * (l : ℂ) * (ω : ℂ))) *
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ)) =
      Complex.exp (Complex.I * ((k - l : ℤ) : ℂ) * (ω : ℂ)) by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
    simp [Complex.conj_I]; ring]; ring
/-- The closed spectral $L^2$ subspace generated by the Fourier modes `spectralExpLp hf k p`. -/
noncomputable def spectralL2Subspace (hf : HasSpectralDensity X f) :
    Submodule ℂ (Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure) :=
  (Submodule.span ℂ (Set.range fun kp : ℤ × Fin T ↦ spectralExpLp hf kp.1 kp.2)).topologicalClosure
theorem spectralL2Subspace_def (hf : HasSpectralDensity X f) : spectralL2Subspace hf =
    (Submodule.span ℂ
      (Set.range fun kp : ℤ × Fin T ↦ spectralExpLp hf kp.1 kp.2)).topologicalClosure := by
  rw [spectralL2Subspace]
theorem spectralExpLp_mem_spectralL2Subspace (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T) :
    spectralExpLp hf k p ∈ spectralL2Subspace hf :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(k, p), rfl⟩)
instance instCompleteSpaceSpectralL2Subspace (hf : HasSpectralDensity X f) :
    CompleteSpace (spectralL2Subspace hf) := by
  rw [spectralL2Subspace_def]; exact (Submodule.isClosed_topologicalClosure _).completeSpace_coe
private noncomputable abbrev SpecLp (T : ℕ) := Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure
private lemma ae_mem_Ioc_spectralBaseMeasure :
    ∀ᵐ ω ∂spectralBaseMeasure, ω ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [spectralBaseMeasure_def]; refine ae_of_ae_smul_measure ?_
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]; exact ae_restrict_mem measurableSet_Ioc
private lemma coeFn_sum_smul_Lp {ι : Type*} (s : Finset ι) (a : ι → ℂ) (u : ι → SpecLp T)
    (g : ι → ℝ → EuclideanSpace ℂ (Fin T))
    (hu : ∀ i ∈ s, (u i : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure] g i) :
    ((∑ i ∈ s, a i • u i : SpecLp T) : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      fun ω ↦ ∑ i ∈ s, a i • g i ω := by
  have h2 : ∀ i ∈ s, ((a i • u i : SpecLp T) : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      fun ω ↦ a i • g i ω := fun i hi ↦ by
    filter_upwards [Lp.coeFn_smul (a i) (u i), hu i hi] with ω hsm hgi; rw [hsm, Pi.smul_apply, hgi]
  filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ a i • u i),
    (ae_ball_iff s.countable_toSet).mpr h2] with ω hsum hall
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hall i hi
private lemma norm_sq_sub_spectralSqrtApply_single
    (hf_psd : ∀ᵐ ω ∂volume.restrict (Set.Icc (-Real.pi) Real.pi), (f ω).PosSemidef) (p : Fin T)
    {u₁ u₂ : SpecLp T} {g₁ g₂ : ℝ → ℂ}
    (h₁ : (u₁ : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      spectralSqrtApply f (fun ω ↦ (Pi.single p (g₁ ω) : Fin T → ℂ)))
    (h₂ : (u₂ : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      spectralSqrtApply f (fun ω ↦ (Pi.single p (g₂ ω) : Fin T → ℂ))) :
    ‖u₁ - u₂‖ ^ 2 = ∫ ω, ‖g₁ ω - g₂ ω‖ ^ 2 * (f ω p p).re ∂spectralBaseMeasure ∧
      Integrable (fun ω ↦ ‖g₁ ω - g₂ ω‖ ^ 2 * (f ω p p).re) spectralBaseMeasure := by
  have hae : (fun ω ↦ (⟪(u₁ - u₂) ω, (u₁ - u₂) ω⟫_ℂ).re) =ᵐ[spectralBaseMeasure]
      fun ω ↦ ‖g₁ ω - g₂ ω‖ ^ 2 * (f ω p p).re := by
    filter_upwards [Lp.coeFn_sub u₁ u₂, h₁, h₂, ae_of_ae_smul_measure hf_psd] with ω hsub c1 c2 hω
    rw [hsub, Pi.sub_apply, c1, c2, ← spectralSqrtApply_sub,
      show (fun ω' ↦ (Pi.single p (g₁ ω') : Fin T → ℂ)) -
          (fun ω' ↦ (Pi.single p (g₂ ω') : Fin T → ℂ)) =
        fun ω' ↦ (Pi.single p (g₁ ω' - g₂ ω') : Fin T → ℂ) by ext ω' r; simp [Pi.single_sub],
      ← spectralSqrtApply_single_norm_sq hω p (fun ω' ↦ g₁ ω' - g₂ ω'), @norm_sq_eq_re_inner ℂ]; rfl
  refine ⟨?_, (Complex.reCLM.integrable_comp (L2.integrable_inner (u₁ - u₂) (u₁ - u₂))).congr hae⟩
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  exact integral_congr_ae hae
private lemma mem_spectralL2Subspace_single_of_bounded (hf : HasSpectralDensity X f) (p : Fin T)
    {g : ℝ → ℂ} (hg_meas : AEStronglyMeasurable g spectralBaseMeasure)
    {C : ℝ} (hg_bdd : ∀ᵐ ω ∂spectralBaseMeasure, ‖g ω‖ ≤ C)
    (hmem : MemLp (spectralSqrtApply f (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ))) 2
      spectralBaseMeasure) :
    hmem.toLp (spectralSqrtApply f (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ))) ∈
      spectralL2Subspace hf := by
  have : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨by positivity⟩
  let qMap : ℝ → AddCircle (2 * Real.pi) := fun ω ↦ (ω : AddCircle (2 * Real.pi))
  have hw_int : Integrable (fun ω ↦ (f ω p p).re) spectralBaseMeasure := by
    rw [spectralBaseMeasure_def]
    exact Complex.reCLM.integrable_comp ((hf.integrableOn p p).smul_measure ENNReal.ofReal_ne_top)
  have hw_nn : ∀ᵐ ω ∂spectralBaseMeasure, 0 ≤ (f ω p p).re :=
    (ae_of_ae_smul_measure hf.posSemidef_ae).mono fun _ hω ↦ posSemidef_diag_re_nonneg hω p
  let ρ : Measure ℝ := spectralBaseMeasure.withDensity (fun ω ↦ ENNReal.ofReal (f ω p p).re)
  have : IsFiniteMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal hw_nn).mp hw_int.hasFiniteIntegral⟩
  let ν : Measure (AddCircle (2 * Real.pi)) := ρ.map qMap
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map ρ qMap
  let M : ℝ := max C 0
  let g₀ : ℝ → ℂ := fun ω ↦ if ‖hg_meas.mk g ω‖ ≤ M then hg_meas.mk g ω else 0
  have hg₀_ae : g =ᵐ[spectralBaseMeasure] g₀ := by
    filter_upwards [hg_meas.ae_eq_mk, hg_bdd] with ω hmk hbdd
    simp [g₀, show ‖hg_meas.mk g ω‖ ≤ M by rw [← hmk]; exact hbdd.trans (le_max_left C 0), hmk]
  let gBar : AddCircle (2 * Real.pi) → ℂ := fun x ↦
    g₀ (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) x : ℝ)
  have hgBar_sm : StronglyMeasurable gBar :=
    (hg_meas.stronglyMeasurable_mk.ite
      (measurableSet_le hg_meas.stronglyMeasurable_mk.norm.measurable measurable_const)
      stronglyMeasurable_const).comp_measurable (measurable_subtype_coe.comp
        (AddCircle.measurePreserving_equivIoc (2 * Real.pi) (a := -Real.pi)).measurable)
  have hgBar_mem : MemLp gBar 2 ν := MemLp.of_bound hgBar_sm.aestronglyMeasurable M
    (Eventually.of_forall fun x ↦ by
      dsimp only [gBar, g₀]; split_ifs with h
      · exact h
      · rw [norm_zero]; exact le_max_right C 0)
  rw [spectralL2Subspace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]; intro ε hε
  obtain ⟨y, hy_span, hdist⟩ := Metric.mem_closure_iff.mp (show hgBar_mem.toLp gBar ∈
    closure (Submodule.span ℂ (Set.range fun k : ℤ ↦
      ContinuousMap.toLp 2 ν ℂ (@fourier (2 * Real.pi) k)) : Set (Lp ℂ 2 ν)) by
      rw [← Submodule.topologicalClosure_coe, show (Submodule.span ℂ (Set.range fun k : ℤ ↦
          ContinuousMap.toLp 2 ν ℂ (@fourier (2 * Real.pi) k))).topologicalClosure = ⊤ by
        convert! (ContinuousMap.toLp_denseRange ℂ ν ℂ (by simp : (2 : ℝ≥0∞) ≠ ∞)
          ).topologicalClosure_map_submodule (@span_fourier_closure_eq_top (2 * Real.pi) _)
        rw [Submodule.map_span, Set.range_comp']; rfl]; trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  let P : C(AddCircle (2 * Real.pi), ℂ) := c.sum fun k a ↦ a • @fourier (2 * Real.pi) k
  let u := c.sum fun k a ↦ a • spectralExpLp hf k p
  refine ⟨u, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, p), rfl⟩), ?_⟩
  have hu_ae : (u : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      spectralSqrtApply f (fun ω ↦ (Pi.single p (P (qMap ω)) : Fin T → ℂ)) := by
    filter_upwards [coeFn_sum_smul_Lp c.support c (fun k ↦ spectralExpLp hf k p)
      (fun k ↦ spectralSqrtApply f
        (fun ω' ↦ (Pi.single p (Complex.exp (Complex.I * (k : ℂ) * (ω' : ℂ))) : Fin T → ℂ)))
      fun k _ ↦ by rw [spectralExpLp_def]; exact (memLp_spectralSqrtApply_exp hf k p).coeFn_toLp]
      with ω hω
    dsimp only [u]; rw [Finsupp.sum, hω, spectralSqrtApply_sum_smul_single]
    congr 1; ext ω' r; congr 1
    simp only [P, Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, qMap, fourier_two_pi_coe]
  have hnorm_sq_eq : ‖hmem.toLp _ - u‖ ^ 2 = ‖hgBar_mem.toLp gBar - y‖ ^ 2 := by
    rw [(norm_sq_sub_spectralSqrtApply_single hf.posSemidef_ae p hmem.coeFn_toLp hu_ae).1,
      @norm_sq_eq_re_inner ℂ, L2.inner_def,
      show y = ContinuousMap.toLp 2 ν ℂ P by
        rw [← hc]; dsimp only [P]; rw [map_finsuppSum]
        exact Finsupp.sum_congr fun _ _ ↦ (map_smul _ _ _).symm,
      ← integral_re (L2.integrable_inner _ _)]
    change _ = ∫ x, (⟪(hgBar_mem.toLp gBar - ContinuousMap.toLp 2 ν ℂ P) x,
      (hgBar_mem.toLp gBar - ContinuousMap.toLp 2 ν ℂ P) x⟫_ℂ).re ∂ν
    rw [show ∫ x, (⟪(hgBar_mem.toLp gBar - ContinuousMap.toLp 2 ν ℂ P) x,
            (hgBar_mem.toLp gBar - ContinuousMap.toLp 2 ν ℂ P) x⟫_ℂ).re ∂ν =
          ∫ x, ‖gBar x - P x‖ ^ 2 ∂ν by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (hgBar_mem.toLp gBar) (ContinuousMap.toLp 2 ν ℂ P),
          hgBar_mem.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) ν P] with x hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2, @norm_sq_eq_re_inner ℂ]; rfl,
      integral_map (show Continuous qMap from QuotientAddGroup.continuous_mk).aemeasurable
        (show AEStronglyMeasurable (fun x : AddCircle (2 * Real.pi) ↦ ‖gBar x - P x‖ ^ 2) ν from
          ((hgBar_sm.sub P.continuous.stronglyMeasurable).norm.pow 2).aestronglyMeasurable),
      integral_withDensity_eq_integral_toReal_smul₀
        hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hw_nn, hg₀_ae, ae_mem_Ioc_spectralBaseMeasure] with ω hw0 hg0 hIoc
    rw [ENNReal.toReal_ofReal hw0, smul_eq_mul, mul_comm]
    dsimp only [gBar, qMap]; rw [equivIoc_two_pi_coe ω hIoc, ← hg0]
  rw [dist_eq_norm, show ‖hmem.toLp _ - u‖ = ‖hgBar_mem.toLp gBar - y‖ by
    nlinarith [norm_nonneg (hmem.toLp _ - u), norm_nonneg (hgBar_mem.toLp gBar - y)],
    ← dist_eq_norm]; exact hdist
/-- Every bounded `AEStronglyMeasurable` vector function lies in `spectralL2Subspace hf`. -/
theorem mem_spectralL2Subspace_of_bounded (hf : HasSpectralDensity X f)
    {φ : ℝ → Fin T → ℂ} (hφ_meas : AEStronglyMeasurable φ spectralBaseMeasure)
    {C : ℝ} (hφ_bdd : ∀ᵐ ω ∂spectralBaseMeasure, ∀ p : Fin T, ‖φ ω p‖ ≤ C) :
    (memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hφ_meas hφ_bdd).toLp
      (spectralSqrtApply f φ) ∈ spectralL2Subspace hf := by
  have hcm := fun p : Fin T ↦ (continuous_apply p).comp_aestronglyMeasurable hφ_meas
  have hcp := fun p : Fin T ↦ let hp := piSingle_props p (hcm p) (hφ_bdd.mono fun _ hω ↦ hω p)
    memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hp.1 hp.2
  rw [show (memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hφ_meas hφ_bdd).toLp
        (spectralSqrtApply f φ) = ∑ p : Fin T, (hcp p).toLp _ by
    have hsum := coeFn_sum_smul_Lp Finset.univ (fun _ : Fin T ↦ (1 : ℂ)) (fun p ↦ (hcp p).toLp _)
      (fun p ↦ spectralSqrtApply f (fun ω ↦ (Pi.single p (φ ω p) : Fin T → ℂ)))
      fun p _ ↦ (hcp p).coeFn_toLp
    simp only [one_smul] at hsum; refine Lp.ext ?_
    filter_upwards [(memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hφ_meas
      hφ_bdd).coeFn_toLp, hsum] with ω h1 h2
    rw [h1, h2]; ext r; simp only [spectralSqrtApply_def, WithLp.ofLp_toLp, WithLp.ofLp_sum,
      Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.sum_eq_single p (fun _ _ hq ↦ by simp [Pi.single_eq_of_ne hq])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)]; simp]
  exact Submodule.sum_mem _ fun p _ ↦ mem_spectralL2Subspace_single_of_bounded hf p (hcm p)
    (hφ_bdd.mono fun _ hω ↦ hω p) (hcp p)
private noncomputable def evalToClosure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (v : ι → E) (K : Submodule ℂ E) (hv : ∀ i, v i ∈ K) : (ι →₀ ℂ) →ₗ[ℂ] K where
  toFun c := ⟨Finsupp.linearCombination ℂ v c, by
    rw [Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hv i)⟩
  map_add' c₁ c₂ := Subtype.ext (map_add _ c₁ c₂)
  map_smul' a c := Subtype.ext (map_smul _ a c)
private lemma denseRange_evalToClosure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (v : ι → E) (K : Submodule ℂ E) (hv : ∀ i, v i ∈ K)
    (hK : K = (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    DenseRange (evalToClosure v K hv) := fun u ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp (show (u : E) ∈
    closure (Submodule.span ℂ (Set.range v) : Set E) by
      rw [← Submodule.topologicalClosure_coe, ← hK]; exact u.2) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine ⟨evalToClosure v K hv c, ⟨c, rfl⟩, ?_⟩
  change dist (u : E) (Finsupp.linearCombination ℂ v c) < ε
  rwa [Finsupp.linearCombination_apply, hc]
private noncomputable def spectralL2Eval (hf : HasSpectralDensity X f) :=
  evalToClosure (fun kp : ℤ × Fin T ↦ spectralExpLp hf kp.1 kp.2) (spectralL2Subspace hf)
    fun kp ↦ spectralExpLp_mem_spectralL2Subspace hf kp.1 kp.2
private noncomputable def timeSeriesEval (X : ℤ → Fin T → H) :=
  evalToClosure (fun kp : ℤ × Fin T ↦ X kp.1 kp.2) (closedSpanTimeSeries X)
    fun kp ↦ Submodule.le_topologicalClosure _ (mem_spanTimeSeries_self X kp.1 kp.2)
private lemma denseRange_timeSeriesEval (X : ℤ → Fin T → H) : DenseRange (timeSeriesEval X) :=
  denseRange_evalToClosure _ _ _ (by
    rw [closedSpanTimeSeries_def, spanTimeSeries_def]; congr 2; ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range, Prod.exists, eq_comm])
private lemma norm_timeSeriesEval_eq (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f)
    (c : (ℤ × Fin T) →₀ ℂ) :
    ‖timeSeriesEval X ((LinearEquiv.refl ℂ ((ℤ × Fin T) →₀ ℂ)) c)‖ = ‖spectralL2Eval hf c‖ := by
  dsimp only [LinearEquiv.refl_apply]
  have hsq : ‖timeSeriesEval X c‖ ^ 2 = ‖spectralL2Eval hf c‖ ^ 2 := by
    change ‖Finsupp.linearCombination ℂ (fun kp : ℤ × Fin T ↦ X kp.1 kp.2) c‖ ^ 2 =
      ‖Finsupp.linearCombination ℂ (fun kp : ℤ × Fin T ↦ spectralExpLp hf kp.1 kp.2) c‖ ^ 2
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]; congr 1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    exact Finset.sum_congr rfl fun a _ ↦ congrArg (c a * ·) (Finset.sum_congr rfl fun b _ ↦ by
      rw [inner_spectralExpLp hX hf a.1 b.1 a.2 b.2])
  nlinarith [norm_nonneg (timeSeriesEval X c), norm_nonneg (spectralL2Eval hf c)]
private lemma spectralIndicator_props (S : Set ℝ) (hS : MeasurableSet S) (p : Fin T) :
    AEStronglyMeasurable (fun ω ↦ (Pi.single p (S.indicator (fun _ ↦ (1 : ℂ)) ω) : Fin T → ℂ))
      spectralBaseMeasure ∧ ∀ᵐ ω : ℝ ∂spectralBaseMeasure, ∀ r : Fin T,
        ‖(Pi.single p (S.indicator (fun _ ↦ (1 : ℂ)) ω) : Fin T → ℂ) r‖ ≤ max 1 0 :=
  piSingle_props p (g := S.indicator (fun _ ↦ (1 : ℂ)))
    (aestronglyMeasurable_const.indicator hS) (C := 1)
    (Eventually.of_forall fun ω ↦ by simp only [Set.indicator]; split_ifs <;> simp)
private noncomputable def spectralIndElem (hf : HasSpectralDensity X f) (S : Set ℝ)
    (hS : MeasurableSet S) (p : Fin T) : spectralL2Subspace hf :=
  ⟨(memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn
      (spectralIndicator_props S hS p).1 (spectralIndicator_props S hS p).2).toLp _,
    mem_spectralL2Subspace_of_bounded hf
      (spectralIndicator_props S hS p).1 (spectralIndicator_props S hS p).2⟩
private lemma spectralIndElem_coeFn (hf : HasSpectralDensity X f) (S : Set ℝ)
    (hS : MeasurableSet S) (p : Fin T) :
    ((spectralIndElem hf S hS p : SpecLp T) : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      spectralSqrtApply f (fun ω ↦ (Pi.single p (S.indicator (fun _ ↦ (1 : ℂ)) ω) : Fin T → ℂ)) :=
  (memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn
    (spectralIndicator_props S hS p).1 (spectralIndicator_props S hS p).2).coeFn_toLp
variable [CompleteSpace H]
/-- **Kolmogorov spectral isometry** from `spectralL2Subspace hf` onto `closedSpanTimeSeries X`. -/
noncomputable def spectralIsometry (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f) :
    spectralL2Subspace hf ≃ₗᵢ[ℂ] closedSpanTimeSeries X :=
  (LinearEquiv.refl ℂ ((ℤ × Fin T) →₀ ℂ)).extendOfIsometry (spectralL2Eval hf) (timeSeriesEval X)
    (denseRange_evalToClosure _ _ _ (spectralL2Subspace_def hf)) (denseRange_timeSeriesEval X)
    (norm_timeSeriesEval_eq hX hf)
@[simp] theorem spectralIsometry_apply_exp (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) (k : ℤ) (p : Fin T) :
    ((spectralIsometry hX hf ⟨spectralExpLp hf k p,
      spectralExpLp_mem_spectralL2Subspace hf k p⟩) : H) = X k p := by
  have h := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ ((ℤ × Fin T) →₀ ℂ))
    (spectralL2Eval hf) (timeSeriesEval X)
    (denseRange_evalToClosure _ _ _ (spectralL2Subspace_def hf)) (denseRange_timeSeriesEval X)
    (norm_timeSeriesEval_eq hX hf) (Finsupp.single (k, p) (1 : ℂ))
  simpa [spectralIsometry, spectralL2Eval, timeSeriesEval, evalToClosure] using
    congrArg Subtype.val h
theorem spectralIsometry_inner (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f)
    (u v : spectralL2Subspace hf) :
    ⟪(spectralIsometry hX hf u : H), (spectralIsometry hX hf v : H)⟫_ℂ =
      ⟪(u : Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure),
        (v : Lp (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure)⟫_ℂ :=
  (spectralIsometry hX hf).inner_map_map u v
/-- The canonical Karhunen–Cramér orthogonal-increment process $Z_X(t, p) \in \mathcal{H}(X)$. -/
noncomputable def spectralProcess (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f)
    (t : ℝ) (p : Fin T) : H :=
  (spectralIsometry hX hf (spectralIndElem hf (Set.Ioc (-Real.pi) t) measurableSet_Ioc p) : H)
theorem spectralProcess_mem_closedSpanTimeSeries (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) (t : ℝ) (p : Fin T) :
    spectralProcess hX hf t p ∈ closedSpanTimeSeries X := by
  rw [spectralProcess]; exact (spectralIsometry hX hf _).2
private lemma spectralProcess_sub_eq (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f)
    {a b : ℝ} (ha : -Real.pi ≤ a) (hab : a ≤ b) (p : Fin T) :
    spectralProcess hX hf b p - spectralProcess hX hf a p =
      (spectralIsometry hX hf (spectralIndElem hf (Set.Ioc a b) measurableSet_Ioc p) : H) := by
  rw [spectralProcess, spectralProcess, ← Submodule.coe_sub, ← map_sub]
  congr 2; apply Subtype.ext; apply Lp.ext
  filter_upwards [Lp.coeFn_sub
      (spectralIndElem hf (Set.Ioc (-Real.pi) b) measurableSet_Ioc p : SpecLp T)
      (spectralIndElem hf (Set.Ioc (-Real.pi) a) measurableSet_Ioc p : SpecLp T),
    spectralIndElem_coeFn hf (Set.Ioc (-Real.pi) b) measurableSet_Ioc p,
    spectralIndElem_coeFn hf (Set.Ioc (-Real.pi) a) measurableSet_Ioc p,
    spectralIndElem_coeFn hf (Set.Ioc a b) measurableSet_Ioc p] with ω hsub h1 h2 h3
  rw [Submodule.coe_sub, hsub, Pi.sub_apply, h1, h2, h3, ← spectralSqrtApply_sub]
  congr 1; ext ω' r; simp only [Pi.sub_apply]
  by_cases hr : r = p
  · subst hr; simp only [Pi.single_eq_same, Set.indicator, Set.mem_Ioc]
    by_cases h1' : -Real.pi < ω' <;> by_cases h2' : ω' ≤ a <;> by_cases h3' : ω' ≤ b <;>
      simp_all <;> linarith
  · simp [Pi.single_eq_of_ne hr]
/-- `spectralProcess hX hf` satisfies `IsOrthogonalIncrementProcess` with spectral density $f$. -/
theorem isOrthogonalIncrementProcess_spectralProcess (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) : IsOrthogonalIncrementProcess (spectralProcess hX hf) f := by
  have hsingle : ∀ (A : Matrix (Fin T) (Fin T) ℂ) (p q : Fin T) (a b : ℂ),
      ∑ p' : Fin T, ∑ q' : Fin T, star ((Pi.single q b : Fin T → ℂ) q') * A p' q' *
        (Pi.single p a : Fin T → ℂ) p' = star b * A p q * a := fun A p q a b ↦ by
    rw [Finset.sum_eq_single p (fun _ _ hp' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Pi.single_eq_of_ne hp']) (fun hp ↦ absurd (Finset.mem_univ p) hp),
      Finset.sum_eq_single q (fun _ _ hq' ↦ by simp [Pi.single_eq_of_ne hq'])
        (fun hq ↦ absurd (Finset.mem_univ q) hq), Pi.single_eq_same, Pi.single_eq_same]
  rw [isOrthogonalIncrementProcess_iff]; refine ⟨fun p ↦ ?_, ?_, ?_⟩
  · rw [spectralProcess, show spectralIndElem hf (Set.Ioc (-Real.pi) (-Real.pi))
        measurableSet_Ioc p = 0 by
      apply Subtype.ext; apply Lp.ext
      filter_upwards [spectralIndElem_coeFn hf _ measurableSet_Ioc p,
        Lp.coeFn_zero (EuclideanSpace ℂ (Fin T)) 2 spectralBaseMeasure] with ω h1 h2
      rw [h1, ZeroMemClass.coe_zero, h2, Set.Ioc_self]; simp [spectralSqrtApply_def],
      map_zero, Submodule.coe_zero]
  · intro a b c d ha hab hbc hcd _ p q
    rw [spectralProcess_sub_eq hX hf (ha.trans (hab.trans hbc)) hcd q,
      spectralProcess_sub_eq hX hf ha hab p, spectralIsometry_inner, spectralIndElem,
      spectralIndElem, inner_toLp_spectralSqrtApply hf.posSemidef_ae, spectralSesq_def]
    simp_rw [hsingle]
    rw [show (fun ω : ℝ ↦ star ((Set.Ioc c d).indicator (fun _ ↦ (1 : ℂ)) ω) * f ω p q *
        (Set.Ioc a b).indicator (fun _ ↦ (1 : ℂ)) ω) = fun _ ↦ (0 : ℂ) by
      ext ω; simp only [Set.indicator, Set.mem_Ioc]
      by_cases h1 : c < ω ∧ ω ≤ d <;> by_cases h2 : a < ω ∧ ω ≤ b <;>
        simp [h1, h2]; linarith [h1.1, h2.2], intervalIntegral.integral_zero, mul_zero]
  · intro a b ha hab hb p q
    rw [spectralProcess_sub_eq hX hf ha hab q, spectralProcess_sub_eq hX hf ha hab p,
      spectralIsometry_inner, spectralIndElem, spectralIndElem,
      inner_toLp_spectralSqrtApply hf.posSemidef_ae, spectralSesq_def]; congr 1; simp_rw [hsingle]
    rw [show (fun ω : ℝ ↦ star ((Set.Ioc a b).indicator (fun _ ↦ (1 : ℂ)) ω) * f ω p q *
          (Set.Ioc a b).indicator (fun _ ↦ (1 : ℂ)) ω) =
        (Set.Ioc a b).indicator (fun ω ↦ f ω p q) by
      ext ω; simp only [Set.indicator]; split_ifs <;> simp,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le hab, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb)]
/-- Stochastic Riemann–Stieltjes integration of continuous functions against `spectralProcess`. -/
theorem tendsto_spectralRiemannSum_spectralProcess (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (-Real.pi) Real.pi))
    (p : Fin T)
    (hg_meas : AEStronglyMeasurable (fun ω ↦ (Pi.single p (g ω) : Fin T → ℂ)) spectralBaseMeasure)
    {C : ℝ} (hg_bdd : ∀ᵐ ω ∂spectralBaseMeasure, ∀ r : Fin T,
      ‖(Pi.single p (g ω) : Fin T → ℂ) r‖ ≤ C) :
    Tendsto (fun N ↦ spectralRiemannSum (spectralProcess hX hf) g N p) atTop
      (nhds (spectralIsometry hX hf
        ⟨(memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hg_meas hg_bdd).toLp
            _, mem_spectralL2Subspace_of_bounded hf hg_meas hg_bdd⟩ : H)) := by
  let I : ℝ := ∫ ω, (f ω p p).re ∂spectralBaseMeasure
  have hI_nn : 0 ≤ I := integral_nonneg_of_ae
    ((ae_of_ae_smul_measure hf.posSemidef_ae).mono fun _ hω ↦ posSemidef_diag_re_nonneg hω p)
  have hfpp_int : Integrable (fun ω ↦ (f ω p p).re) spectralBaseMeasure := by
    rw [spectralBaseMeasure_def]
    exact Complex.reCLM.integrable_comp ((hf.integrableOn p p).smul_measure ENNReal.ofReal_ne_top)
  rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / (Real.sqrt I + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) δ hδ
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / η)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
    (le_of_max_le_right hN))
  have hstep_lt : 2 * Real.pi / (N : ℝ) < η := (div_lt_iff₀ hN_pos).mpr (by
    have := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_of_max_le_left hN)))
    linarith)
  let t : ℕ → ℝ := fun k ↦ -Real.pi + (k : ℝ) * (2 * Real.pi / (N : ℝ))
  have ht_mono : ∀ j k : ℕ, j ≤ k → t j ≤ t k := fun _ _ _ ↦ by dsimp only [t]; gcongr
  have ht0 : t 0 = -Real.pi := by simp [t]
  have htN : t N = Real.pi := by dsimp only [t]; field_simp [hN_pos.ne']; ring
  let stepN := fun ω ↦ ∑ j : Fin N, (Set.Ioc (t j) (t (j + 1))).indicator (fun _ ↦ g (t j)) ω
  let uSum : spectralL2Subspace hf := ∑ j : Fin N,
    g (t j) • spectralIndElem hf (Set.Ioc (t j) (t (j + 1))) measurableSet_Ioc p
  let uTarget : spectralL2Subspace hf :=
    ⟨(memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hg_meas hg_bdd).toLp _,
      mem_spectralL2Subspace_of_bounded hf hg_meas hg_bdd⟩
  change dist (spectralRiemannSum (spectralProcess hX hf) g N p)
    (spectralIsometry hX hf uTarget : H) < ε
  rw [show spectralRiemannSum (spectralProcess hX hf) g N p = (spectralIsometry hX hf uSum : H) by
      rw [spectralRiemannSum_def, map_sum, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, Submodule.coe_smul]
        exact congrArg (g (t j) • ·) (spectralProcess_sub_eq hX hf
          (by rw [← ht0]; exact ht_mono 0 j (Nat.zero_le _))
          (ht_mono j (j + 1) (Nat.le_succ _)) p),
    dist_eq_norm, ← Submodule.coe_sub, ← map_sub]
  change ‖spectralIsometry hX hf (uSum - uTarget)‖ < ε
  rw [(spectralIsometry hX hf).norm_map (uSum - uTarget)]
  have huSum_ae : ((uSum : SpecLp T) : ℝ → EuclideanSpace ℂ (Fin T)) =ᵐ[spectralBaseMeasure]
      spectralSqrtApply f (fun ω ↦ (Pi.single p (stepN ω) : Fin T → ℂ)) := by
    rw [show (uSum : SpecLp T) = ∑ j : Fin N, g (t j) •
      (spectralIndElem hf (Set.Ioc (t j) (t (j + 1))) measurableSet_Ioc p : SpecLp T) by
        simp [uSum]]
    filter_upwards [coeFn_sum_smul_Lp Finset.univ (fun j : Fin N ↦ g (t j))
      (fun j ↦ (spectralIndElem hf (Set.Ioc (t j) (t (j + 1))) measurableSet_Ioc p : SpecLp T))
      (fun j ↦ spectralSqrtApply f (fun ω' ↦
        (Pi.single p ((Set.Ioc (t j) (t (j + 1))).indicator (fun _ ↦ (1 : ℂ)) ω') : Fin T → ℂ)))
      fun j _ ↦ spectralIndElem_coeFn hf _ measurableSet_Ioc p] with ω hω
    rw [hω, spectralSqrtApply_sum_smul_single]; congr 1; ext ω' r; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Set.indicator]; split_ifs <;> ring
  have hstep_err : ∀ ω ∈ Set.Ioc (-Real.pi) Real.pi, ‖stepN ω - g ω‖ ≤ δ := fun ω hω ↦ by
    have hcov : ∀ m ≤ N, ω ∈ Set.Ioc (t 0) (t m) → ∃ j : Fin N, ω ∈ Set.Ioc (t j) (t (j + 1)) := by
      intro m; induction m with
      | zero => exact fun _ h ↦ absurd h.1 (not_lt_of_ge h.2)
      | succ m ih => exact fun hm h ↦ if hle : ω ≤ t m then ih (Nat.le_of_succ_le hm) ⟨h.1, hle⟩
          else ⟨⟨m, hm⟩, lt_of_not_ge hle, h.2⟩
    obtain ⟨j, hj⟩ := hcov N le_rfl (by rwa [ht0, htN])
    rw [show stepN ω = g (t j) by
      dsimp only [stepN]; rw [Finset.sum_eq_single j (fun k _ hkj ↦ by
        rw [Set.indicator_of_notMem]; intro hk
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt
        · have := ht_mono (k + 1) j (Nat.succ_le_of_lt hlt); linarith [hk.2, hj.1]
        · have := ht_mono (j + 1) k (Nat.succ_le_of_lt hgt); linarith [hj.2, hk.1])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem), Set.indicator_of_mem hj], ← dist_eq_norm]
    have hdiff : t (j + 1) - t j = 2 * Real.pi / (N : ℝ) := by dsimp only [t]; push_cast; ring
    exact le_of_lt (hη_spec (t j) ⟨by rw [← ht0]; exact ht_mono 0 j (Nat.zero_le _),
      by rw [← htN]; exact ht_mono j N (le_of_lt j.2)⟩ ω (Set.Ioc_subset_Icc_self hω)
      (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hj.1), neg_sub]; linarith [hj.2]))
  obtain ⟨hv_eq, hv_int⟩ := norm_sq_sub_spectralSqrtApply_single hf.posSemidef_ae p huSum_ae
    (memLp_spectralSqrtApply_of_bounded hf.posSemidef_ae hf.integrableOn hg_meas hg_bdd).coeFn_toLp
  have hsq_le : ‖(uSum : SpecLp T) - (uTarget : SpecLp T)‖ ^ 2 ≤ δ ^ 2 * I :=
    (hv_eq.trans_le (integral_mono_ae hv_int (hfpp_int.const_mul (δ ^ 2)) (by
      filter_upwards [ae_of_ae_smul_measure hf.posSemidef_ae, ae_mem_Ioc_spectralBaseMeasure]
        with ω hω hIoc
      exact mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [norm_nonneg (stepN ω - g ω), hδ])
        (hstep_err ω hIoc)) (posSemidef_diag_re_nonneg hω p)))).trans_eq (integral_const_mul _ _)
  have hmul : δ * Real.sqrt I < ε := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < Real.sqrt I + 1)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hε
  have hlt : δ ^ 2 * I < ε ^ 2 := by
    rw [(Real.sq_sqrt hI_nn).symm, ← mul_pow]
    exact sq_lt_sq' (by nlinarith [hδ, Real.sqrt_nonneg I, hε]) hmul
  change ‖(uSum : SpecLp T) - (uTarget : SpecLp T)‖ < ε
  nlinarith [norm_nonneg ((uSum : SpecLp T) - (uTarget : SpecLp T)), hε]
/-- **Karhunen–Cramér Fourier inversion**: Riemann–Stieltjes sums of
$\int_{-\pi}^{\pi} e^{i m \omega}\,dZ_X(\omega, p)$ converge in $H$ to $X_m(p)$. -/
theorem tendsto_spectralRiemannSum_exp_spectralProcess (hX : IsHilbertStationary X)
    (hf : HasSpectralDensity X f) (m : ℤ) (p : Fin T) :
    Tendsto (fun N ↦ spectralRiemannSum (spectralProcess hX hf)
        (fun ω ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ))) N p) atTop (nhds (X m p)) := by
  have ht := tendsto_spectralRiemannSum_spectralProcess hX hf
    (Continuous.continuousOn (by fun_prop)) p (spectralExp_props m p).1 (spectralExp_props m p).2
  rwa [show (spectralIsometry hX hf _ : H) = X m p by
    rw [← spectralIsometry_apply_exp hX hf m p]; congr 1] at ht
/-- **Multivariate Karhunen–Cramér Spectral Representation Theorem**. -/
theorem exists_spectralRepresentation (hX : IsHilbertStationary X) (hf : HasSpectralDensity X f) :
    ∃ Z : ℝ → Fin T → H, (∀ t : ℝ, ∀ p : Fin T, Z t p ∈ closedSpanTimeSeries X) ∧
      IsOrthogonalIncrementProcess Z f ∧ ∀ m : ℤ, ∀ p : Fin T, Tendsto (fun N ↦
        spectralRiemannSum Z (fun ω ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ))) N p)
        atTop (nhds (X m p)) :=
  ⟨spectralProcess hX hf, spectralProcess_mem_closedSpanTimeSeries hX hf,
    isOrthogonalIncrementProcess_spectralProcess hX hf,
    tendsto_spectralRiemannSum_exp_spectralProcess hX hf⟩
end SpectralL2Space
end SpectralIsometrySection

/-! ### Section 6: Bivariate ($T = 2$) Positive and Negative Witnesses -/
section BivariateSpectralWitnesses
private lemma integral_trig3 (m : ℤ) (a0 a1 aNeg : ℂ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) *
        (a0 + a1 * Complex.exp (-(Complex.I * (ω : ℂ))) +
          aNeg * Complex.exp (Complex.I * (ω : ℂ))) =
    (if m = 0 then a0 else 0) + (if m = 1 then a1 else 0) + (if m = -1 then aNeg else 0) := by
  have hint : ∀ (k : ℤ) (a : ℂ), (2 * Real.pi : ℂ)⁻¹ * ∫ ω in (-Real.pi)..Real.pi,
      a * Complex.exp (Complex.I * ((m + k : ℤ) : ℂ) * (ω : ℂ)) =
      if m + k = 0 then a else 0 := fun k a ↦ by
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm _ a, mul_assoc]
    by_cases hn : m + k = 0
    · simp only [hn, ↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
        intervalIntegral.integral_const, Complex.real_smul, mul_one]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, Complex.ofReal_mul, Complex.ofReal_ofNat,
        inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
        mul_one]
    · simp only [hn, ↓reduceIte]
      rw [integral_exp_mul_complex (a := -Real.pi) (b := Real.pi)
          (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
        show Complex.exp (Complex.I * ((m + k : ℤ) : ℂ) * (Real.pi : ℂ)) =
          Complex.exp (Complex.I * ((m + k : ℤ) : ℂ) * ((-Real.pi : ℝ) : ℂ)) by
          rw [show Complex.I * ((m + k : ℤ) : ℂ) * (Real.pi : ℂ) = Complex.I * ((m + k : ℤ) : ℂ) *
            ((-Real.pi : ℝ) : ℂ) + ((m + k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
        sub_self, zero_div, mul_zero, mul_zero]
  have hci : ∀ (c : ℂ) (k : ℤ), IntervalIntegrable
      (fun ω : ℝ ↦ c * Complex.exp (Complex.I * ((m + k : ℤ) : ℂ) * (ω : ℂ)))
      volume (-Real.pi) Real.pi := fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  rw [show (fun ω : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ)) *
        (a0 + a1 * Complex.exp (-(Complex.I * (ω : ℂ))) +
          aNeg * Complex.exp (Complex.I * (ω : ℂ)))) =
      fun ω : ℝ ↦ a0 * Complex.exp (Complex.I * ((m + 0 : ℤ) : ℂ) * (ω : ℂ)) +
        a1 * Complex.exp (Complex.I * ((m + -1 : ℤ) : ℂ) * (ω : ℂ)) +
        aNeg * Complex.exp (Complex.I * ((m + 1 : ℤ) : ℂ) * (ω : ℂ)) by
        ext ω; rw [mul_add, mul_add, mul_comm _ a0, add_zero, mul_left_comm _ a1, ← Complex.exp_add,
          mul_left_comm _ aNeg, ← Complex.exp_add]; congr 2 <;> congr 2 <;> (push_cast; ring),
    intervalIntegral.integral_add ((hci a0 0).add (hci a1 (-1))) (hci aNeg 1),
    intervalIntegral.integral_add (hci a0 0) (hci a1 (-1)), mul_add, mul_add,
    hint 0 a0, hint (-1) a1, hint 1 aNeg]
  simp [show (m + -1 = 0) ↔ m = 1 by omega, show (m + 1 = 0) ↔ m = -1 by omega]
/-- Explicit $2 \times 2$ spectral density matrix $B(\omega) B(\omega)^*$ of
`correlatedBivariateMA1`. -/
noncomputable def correlatedBivariateMA1SpectralDensity (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let b : ℂ := 1 + (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)))
  !![b, 0; (1 / 2 : ℂ), b] * !![b, 0; (1 / 2 : ℂ), b]ᴴ
theorem correlatedBivariateMA1SpectralDensity_def (ω : ℝ) :
    correlatedBivariateMA1SpectralDensity ω =
      (!![1 + (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))), 0;
          (1 / 2 : ℂ), 1 + (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)))]) *
        (!![1 + (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))), 0;
            (1 / 2 : ℂ), 1 + (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)))])ᴴ := by
  rw [correlatedBivariateMA1SpectralDensity]
private lemma conj_half_eq' : starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
  rw [one_div, map_inv₀, map_ofNat]
/-- `correlatedBivariateMA1` has spectral density `correlatedBivariateMA1SpectralDensity`. -/
theorem hasSpectralDensity_correlatedBivariateMA1 :
    HasSpectralDensity correlatedBivariateMA1 correlatedBivariateMA1SpectralDensity := by
  have hconj : ∀ ω : ℝ, (starRingEnd ℂ) (Complex.exp (-(Complex.I * (ω : ℂ)))) =
      Complex.exp (Complex.I * (ω : ℂ)) := fun _ ↦ by
    rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hprod : ∀ ω : ℝ, Complex.exp (-(Complex.I * (ω : ℂ))) *
      Complex.exp (Complex.I * (ω : ℂ)) = 1 := fun _ ↦ by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hf_entry :
      (∀ ω, correlatedBivariateMA1SpectralDensity ω 0 0 = (5 / 4 : ℂ) +
        (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω : ℂ))) ∧
      (∀ ω, correlatedBivariateMA1SpectralDensity ω 0 1 = (1 / 2 : ℂ) +
        (1 / 4 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))) +
        (0 : ℂ) * Complex.exp (Complex.I * (ω : ℂ))) ∧
      (∀ ω, correlatedBivariateMA1SpectralDensity ω 1 0 = (1 / 2 : ℂ) +
        (0 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))) +
        (1 / 4 : ℂ) * Complex.exp (Complex.I * (ω : ℂ))) ∧
      (∀ ω, correlatedBivariateMA1SpectralDensity ω 1 1 = (3 / 2 : ℂ) +
        (1 / 2 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ))) +
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (ω : ℂ))) := by
    refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩ <;>
      simp only [correlatedBivariateMA1SpectralDensity_def, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_add, map_one, map_mul,
        map_zero, hconj, conj_half_eq']
    · linear_combination (1 / 4 : ℂ) * hprod ω
    · ring
    · ring
    · linear_combination (1 / 4 : ℂ) * hprod ω
  rw [hasSpectralDensity_iff]
  refine ⟨Eventually.of_forall fun ω ↦ by
      rw [correlatedBivariateMA1SpectralDensity_def]
      exact Matrix.posSemidef_self_mul_conjTranspose _,
    fun p q ↦ Continuous.integrableOn_Icc (by
      fin_cases p <;> fin_cases q <;>
        simp only [Fin.zero_eta, Fin.mk_one, hf_entry.1, hf_entry.2.1, hf_entry.2.2.1,
          hf_entry.2.2.2] <;> fun_prop), fun m p q ↦ ?_⟩
  fin_cases p <;> fin_cases q <;>
    (simp only [Fin.zero_eta, Fin.mk_one, hf_entry.1, hf_entry.2.1, hf_entry.2.2.1, hf_entry.2.2.2,
      integral_trig3, hilbertAutocov_apply, correlatedBivariateMA1_zero, correlatedBivariateMA1_one,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_rademacherBivariateInnovations_eq_ite, conj_half_eq'];
     by_cases h0 : m = 0; · subst h0; norm_num
     by_cases h1 : m = 1; · subst h1; norm_num
     by_cases hm1 : m = -1; · subst hm1; norm_num
     simp [h0, h1, hm1, show m - 1 ≠ 0 by omega, show m - 1 ≠ -1 by omega])
/-- **Positive bivariate $L^2$ spectral witness ($T = 2$)**: correlated stationary `MA(1)` process
with non-diagonal spectral density matrix and Karhunen–Cramér spectral representation. -/
theorem exists_nontrivial_bivariate_spectralRepresentation :
    ∃ (X : ℤ → Fin 2 → Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure)))
      (f : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (Z : ℝ → Fin 2 → Lp ℂ 2 (Measure.infinitePi (Function.const ℤ fairCoinMeasure))),
      IsHilbertStationary X ∧ HasSpectralDensity X f ∧ f 0 0 1 ≠ 0 ∧
        IsOrthogonalIncrementProcess Z f ∧ ∀ m : ℤ, ∀ p : Fin 2, Tendsto (fun N ↦
          spectralRiemannSum Z (fun ω ↦ Complex.exp (Complex.I * (m : ℂ) * (ω : ℂ))) N p)
          atTop (nhds (X m p)) := by
  obtain ⟨Z, _, hZ, hrep⟩ := exists_spectralRepresentation
    isHilbertStationary_correlatedBivariateMA1 hasSpectralDensity_correlatedBivariateMA1
  refine ⟨_, _, Z, isHilbertStationary_correlatedBivariateMA1,
    hasSpectralDensity_correlatedBivariateMA1, ?_, hZ, hrep⟩
  simp only [correlatedBivariateMA1SpectralDensity_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, neg_zero,
    Complex.exp_zero, mul_one, RCLike.star_def, conj_half_eq']; norm_num
/-- **Negative witness**: `constBivariateBoolProcess` has an atomic Herglotz spectral measure at
$1 \in S^1$ and admits no spectral density matrix. -/
theorem not_exists_hasSpectralDensity_constBivariateBoolProcess :
    ¬ ∃ f : ℝ → Matrix (Fin 2) (Fin 2) ℂ, HasSpectralDensity constBivariateBoolProcess f := by
  rintro ⟨f, hf⟩
  have hdirac : (matrixSpectralMeasure isHilbertStationary_constBivariateBoolProcess).quadMeasure
      (Pi.single 0 1) = Measure.dirac (1 : Circle) := by
    rw [matrixSpectralMeasure_quadMeasure_def]; symm
    refine TauCeti.eq_herglotzMeasure (μ := Measure.dirac (1 : Circle)) fun m ↦ ?_
    rw [dotProduct_single_self, hilbertAutocov_apply, integral_dirac, Circle.coe_one, one_zpow]
    simp only [constBivariateBoolProcess_def, ↓reduceIte, inner_toLp_eq_integral, map_one,
      mul_one, integral_const, probReal_univ, one_smul]
  have h0 := hf.quadMeasure_singleton_eq_zero
    isHilbertStationary_constBivariateBoolProcess (Pi.single 0 1) 1
  rw [hdirac, Measure.dirac_apply' _ (measurableSet_singleton 1), Set.indicator_of_mem rfl] at h0
  exact one_ne_zero h0
/-- There exists a nonzero Hilbert-stationary bivariate ($T = 2$) process admitting no spectral
density matrix. -/
theorem exists_stationary_without_spectralDensity :
    ∃ X : ℤ → Fin 2 → Lp ℂ 2 fairCoinMeasure, X ≠ 0 ∧ IsHilbertStationary X ∧
      ¬ ∃ f : ℝ → Matrix (Fin 2) (Fin 2) ℂ, HasSpectralDensity X f :=
  ⟨constBivariateBoolProcess,
    fun h0 ↦ constBivariateBoolProcess_ne_zero 0 0 (congrFun (congrFun h0 0) 0),
    isHilbertStationary_constBivariateBoolProcess,
    not_exists_hasSpectralDensity_constBivariateBoolProcess⟩
end BivariateSpectralWitnesses

end ProbabilityTheory

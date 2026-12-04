module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! # The Oscillator Semigroup, Siegel Contraction Disk, and Gaussian Kernel Calculus
Analytic and algebraic foundations of Howe's contraction oscillator semigroup $\mathcal{H}^0$,
the Siegel--Cayley contraction transform, Bargmann--Fock nuclearity, and Schur-complement
Gaussian kernel composition with metaplectic cocycle scalars.
* R. Howe (1988), *The oscillator semigroup*, Proc. Sympos. Pure Math. **48**, AMS, 61--132.
* G. B. Folland (1989), *Harmonic Analysis in Phase Space*, Ann. of Math. Stud. **122**, Ch. 5. -/
@[expose] public section
open Complex Matrix MeasureTheory Real Set
open scoped Matrix Real Topology
namespace RepresentationTheory.RealReductive.OscillatorSemigroupKernel
/-- Half-phase-space dimension $N = 2 m r$ for a reductive dual pair of ranks $(m, r)$. -/
def dualPairDim (m r : ℕ) : ℕ := 2 * m * r
/-- Simp unfolding identity for the dual-pair half-dimension `dualPairDim`. -/
@[scoped simp] theorem dualPairDim_eq (m r : ℕ) : dualPairDim m r = 2 * m * r := rfl
/-- Lower bound $4 \le 2 m r$ for reductive dual-pair ranks $m \ge 1$ and $r \ge 2$. -/
theorem four_le_dualPairDim {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) : 4 ≤ dualPairDim m r :=
    Nat.le_trans (by decide : 4 ≤ 2 * 1 * 2) (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm) hr)
/-- Entrywise real part $\mathrm{Re}(Z) \in \mathrm{Mat}_n(\mathbb{R})$ of a complex matrix. -/
def siegelReal {n : Type*} (Z : Matrix n n ℂ) : Matrix n n ℝ := Z.map Complex.re
/-- Entrywise imaginary part $\mathrm{Im}(Z) \in \mathrm{Mat}_n(\mathbb{R})$ of a complex matrix. -/
def siegelImag {n : Type*} (Z : Matrix n n ℂ) : Matrix n n ℝ := Z.map Complex.im
/-- Complex matrix $X + i Y$ assembled from real matrices $X, Y \in \mathrm{Mat}_n(\mathbb{R})$. -/
def siegelMat {n : Type*} (X Y : Matrix n n ℝ) : Matrix n n ℂ := X.map ofReal + I • Y.map ofReal
/-- Extracting the real part of `siegelMat X Y` recovers `X`. -/
@[scoped simp] theorem siegelReal_siegelMat {n : Type*} (X Y : Matrix n n ℝ) : siegelReal (siegelMat
    X Y) = X := Matrix.ext fun i j => by simp [siegelReal, siegelMat]
/-- Extracting the imaginary part of `siegelMat X Y` recovers `Y`. -/
@[scoped simp] theorem siegelImag_siegelMat {n : Type*} (X Y : Matrix n n ℝ) : siegelImag (siegelMat
    X Y) = Y := Matrix.ext fun i j => by simp [siegelImag, siegelMat]
/-- Reassembling a complex matrix from its entrywise real and imaginary parts. -/
theorem siegelMat_real_imag {n : Type*} (Z : Matrix n n ℂ) : siegelMat (siegelReal Z) (siegelImag Z)
    = Z := Matrix.ext fun i j => by
  simp [siegelMat, siegelReal, siegelImag, re_add_im, mul_comm I]
/-- Matrix transposition commutes entrywise with `siegelMat` assembly. -/
@[scoped simp] theorem siegelMat_transpose {n : Type*} (X Y : Matrix n n ℝ) : (siegelMat X Y)ᵀ =
    siegelMat Xᵀ Yᵀ := Matrix.ext fun i j => by simp [siegelMat]
/-- Siegel upper half-space $\mathfrak{S}_n$: $Z^T = Z$ and $\mathrm{Im}(Z) > 0$. -/
def IsSiegelUpper {n : Type*} (Z : Matrix n n ℂ) : Prop := Z.IsSymm ∧ (siegelImag Z).PosDef
/-- Characterization of `IsSiegelUpper` in real-imaginary coordinates $Z = X + i Y$. -/
theorem isSiegelUpper_siegelMat_iff {n : Type*} (X Y : Matrix n n ℝ) : IsSiegelUpper (siegelMat X Y)
    ↔ X.IsSymm ∧ Y.PosDef := ⟨fun ⟨hZ, hY⟩ => ⟨Matrix.ext fun i j => by
      simpa [siegelMat] using congrArg Complex.re (congr_fun (congr_fun hZ i) j),
    by simpa [siegelImag_siegelMat] using hY⟩, fun ⟨hX, hY⟩ =>
      ⟨by rw [Matrix.IsSymm, siegelMat_transpose, hX.eq,
      (isHermitian_iff_isSymm.mp hY.isHermitian).eq], by simpa [siegelImag_siegelMat] using hY⟩⟩
/-- Symmetry and positive imaginary determinant for elements of the Siegel upper half-space. -/
theorem isSiegelUpper_det_imag_pos {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hZ :
    IsSiegelUpper Z) : Z.IsSymm ∧ (siegelReal Z).IsSymm ∧ 0 < (siegelImag Z).det ∧ IsUnit
    (siegelImag Z).det := ⟨hZ.1, Matrix.ext fun i j => by
    simpa [siegelReal] using congrArg Complex.re (congr_fun (congr_fun hZ.1 i) j),
    hZ.2.det_pos, isUnit_iff_ne_zero.mpr hZ.2.det_pos.ne'⟩
/-- Real embedding of a vector $w : n \to \mathbb{R}$ into $n \to \mathbb{C}$. -/
def realToComplex {n : Type*} (w : n → ℝ) : n → ℂ := fun i => (w i : ℂ)
/-- Embedding the zero real vector gives the zero complex vector. -/
@[scoped simp] theorem realToComplex_zero {n : Type*} : realToComplex (0 : n → ℝ) = 0 := funext fun
    _ => ofReal_zero
/-- Imaginary part of a complex quadratic form evaluated on a real vector `realToComplex u`. -/
theorem im_realToComplex_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℂ) (u : n → ℝ) :
    (realToComplex u ⬝ᵥ (M *ᵥ realToComplex u)).im = u ⬝ᵥ (siegelImag M *ᵥ u) := by
  simp only [realToComplex, siegelImag, dotProduct, mulVec, Matrix.map_apply, im_sum, mul_im,
    ofReal_re, ofReal_im, re_sum, mul_re, zero_mul, mul_zero, add_zero, zero_add]
private theorem star_dot_map_ofReal {n : Type*} [Fintype n] {A : Matrix n n ℝ} (hA : A.IsSymm) (v :
    n → ℂ) : star v ⬝ᵥ (A.map ofReal *ᵥ v) = (((fun i => (v i).re) ⬝ᵥ (A *ᵥ fun i => (v i).re) +
    (fun i => (v i).im) ⬝ᵥ (A *ᵥ fun i => (v i).im) : ℝ) : ℂ) := by
  have hsymm : (∑ i, ∑ j, (v i).re * A i j * (v j).im) = ∑ i, ∑ j, (v i).im * A i j * (v j).re :=
    (Finset.sum_comm).trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hA.apply i j]
      ring)
  apply Complex.ext
  · rw [ofReal_re]
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def, re_sum, mul_re,
      conj_re, conj_im, ofReal_re, ofReal_im, Finset.mul_sum, zero_mul, sub_zero, im_ofReal_mul, ←
      Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def, im_sum, mul_im,
      mul_re, conj_re, conj_im, ofReal_re, ofReal_im, ofReal_add, Finset.mul_sum]
    simpa [mul_zero, zero_mul, add_zero, zero_add] using (show (∑ i, ∑ j, ((v i).re * (A i j * (v
      j).im) + -((v i).im * (A i j * (v j).re)))) = (∑ i, ∑ j, (v i).re * A i j * (v j).im) - ∑ i, ∑
      j, (v i).im * A i j * (v j).re by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring).trans
      (sub_eq_zero.mpr hsymm)
private theorem im_star_dot_siegel {n : Type*} [Fintype n] {Z : Matrix n n ℂ} (hSymm : Z.IsSymm) (v
    : n → ℂ) : (star v ⬝ᵥ (Z *ᵥ v)).im = (fun i => (v i).re) ⬝ᵥ (siegelImag Z *ᵥ fun i => (v i).re)
    + (fun i => (v i).im) ⬝ᵥ (siegelImag Z *ᵥ fun i => (v i).im) := by
  conv_lhs => rw [← siegelMat_real_imag Z]
  simp only [siegelMat, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [star_dot_map_ofReal (Matrix.ext fun i j => by
      simpa [siegelReal] using congrArg Complex.re (congr_fun (congr_fun hSymm i) j)) v,
    star_dot_map_ofReal (Matrix.ext fun i j => by
      simpa [siegelImag] using congrArg Complex.im (congr_fun (congr_fun hSymm i) j)) v]
  simp [add_im, mul_im]
private theorem pos_of_posDef_re_im {n : Type*} [Fintype n] {Y : Matrix n n ℝ} (hY : Y.PosDef) {w :
    n → ℂ} (hw : w ≠ 0) : 0 < (fun i => (w i).re) ⬝ᵥ (Y *ᵥ fun i => (w i).re) + (fun i => (w i).im)
    ⬝ᵥ (Y *ᵥ fun i => (w i).im) := (show (fun i => (w i).re) ≠ 0 ∨ (fun i => (w i).im) ≠ 0 by
    by_contra! h
    exact hw (funext fun i => Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))).elim
    (fun h => add_pos_of_pos_of_nonneg (by simpa using hY.dotProduct_mulVec_pos h)
      (by simpa using hY.posSemidef.dotProduct_mulVec_nonneg _))
    (fun h => add_pos_of_nonneg_of_pos (by simpa using hY.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa using hY.dotProduct_mulVec_pos h))
private theorem isSiegelUpper_isUnit_det_aux {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n
    ℂ} (hZ : IsSiegelUpper Z) : IsUnit Z.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro u v huv
  by_contra hne
  have him : (star (u - v) ⬝ᵥ (Z *ᵥ (u - v))).im = 0 := by
    rw [mulVec_sub, huv, sub_self, dotProduct_zero, zero_im]
  rw [im_star_dot_siegel hZ.1 (u - v)] at him
  linarith [pos_of_posDef_re_im hZ.2 (sub_ne_zero.mpr hne)]
/-- Symmetric complex matrices with positive-semidefinite imaginary part have $\det(Z+iI)\neq 0$. -/
theorem isUnit_det_add_I_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hSymm : Z.IsSymm) (hIm : (siegelImag Z).PosSemidef) : IsUnit (Z + I • (1 : Matrix n n ℂ)).det
    := by
  have hImEq : siegelImag (Z + I • (1 : Matrix n n ℂ)) = siegelImag Z + 1 := Matrix.ext fun i j =>
    (eq_or_ne i j).elim (fun h => h ▸ by simp [siegelImag]) (fun h => by simp [siegelImag, h])
  refine isSiegelUpper_isUnit_det_aux ⟨by
    rw [Matrix.IsSymm, transpose_add, transpose_smul, transpose_one, hSymm.eq], hImEq ▸ ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos (hIm.isHermitian.add isHermitian_one) fun w hw => ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  rw [add_mulVec, dotProduct_add, one_mulVec, star_trivial]
  exact add_pos_of_nonneg_of_pos (by simpa using hIm.dotProduct_mulVec_nonneg w) (Finset.sum_pos'
    (fun j _ => mul_self_nonneg (w j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)
/-- Every matrix $Z \in \mathfrak{S}_n$ has invertible $\det Z$ and $\det(Z + i I)$. -/
theorem isSiegelUpper_units_det {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hZ :
    IsSiegelUpper Z) : IsUnit Z.det ∧ IsUnit (Z + I • (1 : Matrix n n ℂ)).det :=
    ⟨isSiegelUpper_isUnit_det_aux hZ, isUnit_det_add_I_of_posSemidef hZ.1 hZ.2.posSemidef⟩
/-- Minimum eigenvalue spectral floor of a positive-definite real matrix $Y$. -/
noncomputable def spectralFloor {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {Y : Matrix n n
    ℝ} (hY : Y.PosDef) : ℝ := Finset.univ.inf' Finset.univ_nonempty hY.isHermitian.eigenvalues
private theorem spectral_quad_sum {n : Type*} [Fintype n] [DecidableEq n] {Y : Matrix n n ℝ} (hY :
    Y.PosDef) (w : n → ℝ) : w ⬝ᵥ w = (star (hY.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ w)
    ⬝ᵥ (star (hY.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ w) ∧ w ⬝ᵥ (Y *ᵥ w) = ∑ i,
    hY.isHermitian.eigenvalues i * ((star (hY.isHermitian.eigenvectorUnitary : Matrix n n ℝ) *ᵥ w)
    i) ^ 2 := by
  let U : Matrix n n ℝ := hY.isHermitian.eigenvectorUnitary
  have hU : U * star U = 1 := mem_unitaryGroup_iff.mp hY.isHermitian.eigenvectorUnitary.2
  have hvecU : w ᵥ* U = star U *ᵥ w := (mulVec_transpose U w).symm
  refine ⟨(by rw [hU, one_mulVec] : w ⬝ᵥ w = w ⬝ᵥ ((U * star U) *ᵥ w)).trans
    (by rw [← mulVec_mulVec, dotProduct_mulVec, hvecU]), ?_⟩
  conv_lhs => rw [show Y = U * diagonal hY.isHermitian.eigenvalues * star U by
    simpa [U] using hY.isHermitian.spectral_theorem]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvecU]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring
/-- Positivity and quadratic coercion of `spectralFloor`. -/
theorem spectralFloor_pos_and_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] {Y : Matrix n
    n ℝ} (hY : Y.PosDef) : 0 < spectralFloor hY ∧ ∀ w : n → ℝ, spectralFloor hY * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Y
    *ᵥ w) := by
  refine ⟨(Finset.lt_inf'_iff _).mpr fun i _ => hY.eigenvalues_pos i, fun w => ?_⟩
  obtain ⟨hnorm, hquad⟩ := spectral_quad_sum hY w
  rw [hnorm, hquad, dotProduct, Finset.mul_sum]
  let U : Matrix n n ℝ := hY.isHermitian.eigenvectorUnitary
  exact Finset.sum_le_sum fun i _ => (sq ((star U *ᵥ w) i)) ▸ mul_le_mul_of_nonneg_right
    (Finset.inf'_le hY.isHermitian.eigenvalues (Finset.mem_univ i)) (sq_nonneg _)
/-- Complex quadratic form $\langle (x, y), Z (x, y) \rangle$ on $\mathbb{R}^\iota^2$. -/
def quadPairForm {ι : Type*} [Fintype ι] (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (x y : ι → ℝ) : ℂ :=
    realToComplex (Sum.elim x y) ⬝ᵥ (Z *ᵥ realToComplex (Sum.elim x y))
/-- Howe's Gaussian integral kernel $K_Z(x, y) = \exp(\pi i \langle (x, y), Z (x, y) \rangle)$. -/
noncomputable def oscillatorKernel {ι : Type*} [Fintype ι] (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (x y : ι →
    ℝ) : ℂ := Complex.exp (π * I * quadPairForm Z x y)
/-- At the origin $(0, 0)$, every Gaussian oscillator kernel evaluates to $1$. -/
@[scoped simp] theorem oscillatorKernel_zero_zero {ι : Type*} [Fintype ι] (Z : Matrix (ι ⊕ ι) (ι ⊕
    ι) ℂ) : oscillatorKernel Z 0 0 = 1 := by
  simp [oscillatorKernel, quadPairForm, show Sum.elim (0 : ι → ℝ) (0 : ι → ℝ) = 0 from funext fun k
    => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)]
/-- Pointwise modulus $\|K_Z(x, y)\| = \exp(-\pi \langle (x, y), \mathrm{Im}(Z)(x, y) \rangle)$. -/
theorem norm_oscillatorKernel {ι : Type*} [Fintype ι] (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (x y : ι → ℝ) :
    ‖oscillatorKernel Z x y‖ = Real.exp (-π * (Sum.elim x y ⬝ᵥ (siegelImag Z *ᵥ Sum.elim x y))) :=
    by
  rw [oscillatorKernel, norm_exp, show (π * I * quadPairForm Z x y).re = -π * (quadPairForm Z x
    y).im by simp [mul_assoc, mul_re],
    quadPairForm, im_realToComplex_mulVec]
/-- Pointwise Gaussian decay bound for `oscillatorKernel` under a spectral floor $c$. -/
theorem norm_oscillatorKernel_le {ι : Type*} [Fintype ι] {Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (c : ℝ) (hc
    : ∀ w : (ι ⊕ ι) → ℝ, c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (siegelImag Z *ᵥ w)) (x y : ι → ℝ) : ‖oscillatorKernel
    Z x y‖ ≤ Real.exp (-π * c * ((x ⬝ᵥ x) + (y ⬝ᵥ y))) := by
  rw [norm_oscillatorKernel]
  have hb : c * ((x ⬝ᵥ x) + (y ⬝ᵥ y)) ≤ Sum.elim x y ⬝ᵥ (siegelImag Z *ᵥ Sum.elim x y) := by
    simpa [dotProduct, Fintype.sum_sum_type] using hc (Sum.elim x y)
  exact Real.exp_le_exp.mpr (by nlinarith [pi_pos])
private theorem continuous_oscillatorKernel {ι : Type*} [Fintype ι] (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :
    Continuous (fun p : (ι → ℝ) × (ι → ℝ) => oscillatorKernel Z p.1 p.2) := by
  have hw : Continuous (fun p : (ι → ℝ) × (ι → ℝ) => realToComplex (Sum.elim p.1 p.2)) :=
    continuous_pi fun k => Sum.casesOn k (fun i => continuous_ofReal.comp ((continuous_apply i).comp
    continuous_fst)) (fun j => continuous_ofReal.comp ((continuous_apply j).comp continuous_snd))
  unfold oscillatorKernel quadPairForm
  simp only [dotProduct, mulVec]
  fun_prop
private theorem integrable_real_gaussian_vec {α : Type*} [Fintype α] {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : α → ℝ => Real.exp (-a * (u ⬝ᵥ u))) volume := (show (fun u : α → ℝ =>
    Real.exp (-a * (u ⬝ᵥ u))) = fun u : α → ℝ => ∏ i : α, Real.exp (-a * (u i) ^ 2) from funext fun
    u => by
    rw [← Real.exp_sum]
    simp only [dotProduct, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun i _ => by ring)) ▸
    Integrable.fintype_prod (f := fun _ (t : ℝ) => Real.exp (-a * t ^ 2)) fun _ =>
      integrable_exp_neg_mul_sq ha
/-- Every Siegel upper half-space Gaussian kernel $K_Z$ is both $L^1$ and $L^2$ integrable. -/
theorem integrable_oscillatorKernel_sq {ι : Type*} [Fintype ι] {Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hZ :
    IsSiegelUpper Z) : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => oscillatorKernel Z p.1 p.2) volume ∧
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ‖oscillatorKernel Z p.1 p.2‖ ^ 2) volume := by
  classical
  by_cases hEmpty : IsEmpty ι
  · exact ⟨(continuous_oscillatorKernel Z).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _), ((continuous_oscillatorKernel Z).norm.pow
      2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hEmpty
    have hneSum : Nonempty (ι ⊕ ι) := ⟨Sum.inl i₀⟩
    obtain ⟨hc_pos, hc_le⟩ := spectralFloor_pos_and_le hZ.2
    have ha1 : 0 < π * spectralFloor hZ.2 := mul_pos pi_pos hc_pos
    have ha2 : 0 < 2 * π * spectralFloor hZ.2 := by positivity
    refine ⟨((integrable_real_gaussian_vec (α := ι) ha1).mul_prod (integrable_real_gaussian_vec (α
      := ι) ha1)).mono' (continuous_oscillatorKernel Z).aestronglyMeasurable (ae_of_all _ fun p =>
      by
          rw [← Real.exp_add]
          exact (norm_oscillatorKernel_le _ hc_le p.1 p.2).trans (Real.exp_le_exp.mpr
            (by linarith))),
      ((integrable_real_gaussian_vec (α := ι) ha2).mul_prod (integrable_real_gaussian_vec (α := ι)
        ha2)).mono' ((continuous_oscillatorKernel Z).norm.pow 2).aestronglyMeasurable (ae_of_all _
        fun p => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.exp_add]
          refine (pow_le_pow_left₀ (norm_nonneg _) (norm_oscillatorKernel_le _ hc_le p.1 p.2)
            2).trans ?_
          rw [← Real.exp_nat_mul]
          apply Real.exp_le_exp.mpr
          push_cast
          linarith)⟩
/-- Exact Hilbert--Schmidt $L^2(\mathbb{R}^\iota \times \mathbb{R}^\iota)$ norm-square identity. -/
theorem l2NormSq_oscillatorKernel {ι : Type*} [Fintype ι] [DecidableEq ι] {Z : Matrix (ι ⊕ ι) (ι ⊕
    ι) ℂ} (hZ : IsSiegelUpper Z) : (∫ p : (ι → ℝ) × (ι → ℝ), ‖oscillatorKernel Z p.1 p.2‖ ^ 2) =
    (Real.sqrt ((2 : ℝ) ^ (2 * Fintype.card ι) * (siegelImag Z).det))⁻¹ := by
  have hY : (siegelImag Z).PosDef := hZ.2
  let eSum := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm
  have hsumPres : MeasurePreserving eSum volume volume := (measurePreserving_sumPiEquivProdPi (fun _
    : ι ⊕ ι => (volume : Measure ℝ))).symm
  have hstep1 : (∫ p : (ι → ℝ) × (ι → ℝ), ‖oscillatorKernel Z p.1 p.2‖ ^ 2) = ∫ w : (ι ⊕ ι) → ℝ,
    Real.exp (-2 * π * (w ⬝ᵥ (siegelImag Z *ᵥ w))) := by
    rw [← hsumPres.integral_comp eSum.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [Function.comp_def]
    rw [norm_oscillatorKernel, ← Real.exp_nat_mul, show eSum p = Sum.elim p.1 p.2 from funext fun k
      => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)]
    congr 1
    push_cast
    ring
  let U : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := hY.isHermitian.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.orthogonalGroup (ι ⊕ ι) ℝ := hY.isHermitian.eigenvectorUnitary.2
  have htrU : Uᵀ * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
  let eLin : EuclideanSpace ℝ (ι ⊕ ι) ≃ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) := LinearEquiv.ofLinearMap
    (Matrix.toEuclideanLin U) (Matrix.toEuclideanLin (star U)) (LinearMap.ext fun x =>
    by simp [← Matrix.toLpLin_mul_same, mem_unitaryGroup_iff.mp hU_mem]) (LinearMap.ext fun x =>
    by simp [← Matrix.toLpLin_mul_same, mem_unitaryGroup_iff'.mp hU_mem])
  let eOrth : EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) :=
    { toLinearEquiv := eLin,
      norm_map' := fun x => by
        have hv : (U *ᵥ x.ofLp) ᵥ* U = x.ofLp := by
          rw [← mulVec_transpose, mulVec_mulVec, htrU, one_mulVec]
        simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
        exact congrArg Real.sqrt (by simpa [eLin, Matrix.toLpLin_apply, dotProduct, sq] using
          (dotProduct_mulVec (U *ᵥ x.ofLp) U x.ofLp).trans (congrArg (· ⬝ᵥ x.ofLp) hv)) }
  let mEquiv : ((ι ⊕ ι) → ℝ) ≃ᵐ ((ι ⊕ ι) → ℝ) := (MeasurableEquiv.toLp 2 ((ι ⊕ ι) → ℝ)).trans
    (eOrth.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 ((ι ⊕ ι) → ℝ)).symm)
  have hmPres : MeasurePreserving mEquiv volume volume := (PiLp.volume_preserving_toLp (ι ⊕
    ι)).trans (eOrth.measurePreserving.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _))
  let ev := hY.isHermitian.eigenvalues
  have hstep2 : (∫ w : (ι ⊕ ι) → ℝ, Real.exp (-2 * π * (w ⬝ᵥ (siegelImag Z *ᵥ w)))) = ∫ u : (ι ⊕ ι)
    → ℝ, ∏ k : ι ⊕ ι, Real.exp (-(2 * π * ev k) * (u k) ^ 2) := by
    rw [← hmPres.integral_comp mEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only [Function.comp_def]
    have hsu : star U *ᵥ mEquiv u = u := by
      rw [show mEquiv u = U *ᵥ u from funext fun k => by simp [mEquiv, eOrth, eLin, toLpLin_apply],
        mulVec_mulVec, mem_unitaryGroup_iff'.mp hU_mem, one_mulVec]
    have hq := (spectral_quad_sum hY (mEquiv u)).2
    rw [show (hY.isHermitian.eigenvectorUnitary : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) = U from rfl, hsu] at hq
    rw [hq, ← Real.exp_sum, Finset.mul_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun k _ => by ring)
  rw [hstep1, hstep2, integral_fintype_prod_volume_eq_prod (E := fun _ : ι ⊕ ι => ℝ) (f := fun k (t
    : ℝ) => Real.exp (-(2 * π * ev k) * t ^ 2)), show (∏ k : ι ⊕ ι, ∫ t : ℝ, Real.exp (-(2 * π * ev
    k) * t ^ 2)) = ∏ k : ι ⊕ ι, (Real.sqrt (2 * ev k))⁻¹ from Finset.prod_congr rfl fun k _ => by
      rw [integral_gaussian, show π / (2 * π * ev k) = (2 * ev k)⁻¹ by
        field_simp [pi_ne_zero, (hY.eigenvalues_pos k).ne'], Real.sqrt_inv],
    show Real.sqrt ((2 : ℝ) ^ (2 * Fintype.card ι) * (siegelImag Z).det) = ∏ k : ι ⊕ ι, Real.sqrt (2
      * ev k) by
      rw [← Real.sqrt_prod Finset.univ fun k _ => by positivity [hY.eigenvalues_pos k]]
      congr 1
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_sum, ← two_mul]
      exact congrArg ((2 : ℝ) ^ (2 * Fintype.card ι) * ·)
        (by simpa [ev] using hY.isHermitian.det_eq_prod_eigenvalues), Finset.prod_inv_distrib]
/-- Coordinate-free oscillator Gaussian kernel on $V \times V$ induced by an orthonormal basis. -/
noncomputable def spaceKernel {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype
    ι] (b : OrthonormalBasis ι ℝ V) (Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v₁ v₂ : V) : ℂ :=
    oscillatorKernel Z (fun i => b.repr v₁ i) (fun i => b.repr v₂ i)
/-- Coordinate-free Lebesgue integrability and Hilbert--Schmidt $L^2(V \times V)$ norm-square. -/
theorem spaceKernel_integrable_and_l2 {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι] [DecidableEq ι] (b :
    OrthonormalBasis ι ℝ V) {Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ} (hZ : IsSiegelUpper Z) : Integrable (fun
    p : V × V => spaceKernel b Z p.1 p.2) volume ∧ (∫ p : V × V, ‖spaceKernel b Z p.1 p.2‖ ^ 2) =
    (Real.sqrt ((2 : ℝ) ^ (2 * Fintype.card ι) * (siegelImag Z).det))⁻¹ := by
  let coord : V ≃ᵐ (ι → ℝ) := b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (ι → ℝ)).symm
  let pairCoord : V × V ≃ᵐ (ι → ℝ) × (ι → ℝ) := MeasurableEquiv.prodCongr coord coord
  have hpairPres : MeasurePreserving pairCoord volume volume :=
    (b.measurePreserving_measurableEquiv.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι)).prod
    (b.measurePreserving_measurableEquiv.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι))
  refine ⟨(hpairPres.integrable_comp_emb pairCoord.measurableEmbedding).mpr
    (integrable_oscillatorKernel_sq hZ).1, ?_⟩
  rw [← l2NormSq_oscillatorKernel hZ, ← hpairPres.integral_comp pairCoord.measurableEmbedding]
  rfl
/-- The Siegel--Howe Cayley transform $C(Z) = (Z - i I)(Z + i I)^{-1}$. -/
noncomputable def siegelCayley {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) : Matrix n
    n ℂ := (Z - I • (1 : Matrix n n ℂ)) * (Z + I • (1 : Matrix n n ℂ))⁻¹
/-- The inverse Siegel--Howe Cayley transform $C^{-1}(W) = i(I + W)(I - W)^{-1}$. -/
noncomputable def siegelInvCayley {n : Type*} [Fintype n] [DecidableEq n] (W : Matrix n n ℂ) :
    Matrix n n ℂ := I • ((1 + W) * (1 - W)⁻¹)
private theorem mul_nonsing_inv_comm {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    (hcomm : B * A = A * B) (hB : IsUnit B.det) : A * B⁻¹ = B⁻¹ * A := by
  rw [← Matrix.one_mul (A * B⁻¹), ← nonsing_inv_mul B hB, Matrix.mul_assoc B⁻¹, ← Matrix.mul_assoc B
    A, hcomm, Matrix.mul_assoc A B, mul_nonsing_inv B hB, Matrix.mul_one]
/-- Left-right commutativity of the Cayley factors when $\det(Z + i I)$ is invertible. -/
theorem siegelCayley_eq_inv_mul {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hdet :
    IsUnit (Z + I • (1 : Matrix n n ℂ)).det) : siegelCayley Z = (Z + I • (1 : Matrix n n ℂ))⁻¹ * (Z
    - I • (1 : Matrix n n ℂ)) := mul_nonsing_inv_comm (Matrix.ext fun i j => by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring) hdet
/-- The Cayley transform preserves matrix symmetry $C(Z)^T = C(Z)$. -/
theorem siegelCayley_isSymm {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hSymm :
    Z.IsSymm) (hdet : IsUnit (Z + I • (1 : Matrix n n ℂ)).det) : (siegelCayley Z).IsSymm := by
  rw [Matrix.IsSymm, siegelCayley, transpose_mul, transpose_sub, transpose_nonsing_inv,
    transpose_add, transpose_smul, transpose_one, hSymm.eq]
  exact (siegelCayley_eq_inv_mul hdet).symm
/-- The inverse Cayley transform preserves matrix symmetry $C^{-1}(W)^T = C^{-1}(W)$. -/
theorem siegelInvCayley_isSymm {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (hSymm :
    W.IsSymm) (hdet : IsUnit ((1 : Matrix n n ℂ) - W).det) : (siegelInvCayley W).IsSymm := by
  rw [Matrix.IsSymm, siegelInvCayley, transpose_smul, transpose_mul, transpose_nonsing_inv,
    transpose_sub, transpose_add, transpose_one, hSymm.eq, ← mul_nonsing_inv_comm (Matrix.ext fun i
    j => by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply]
      ring) hdet]
/-- Hermitian defect $I - C(Z)^* C(Z) = 4 (Z^* - i I)^{-1} \mathrm{Im}(Z) (Z + i I)^{-1}$. -/
theorem cayleyDefect_eq {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hSymm :
    Z.IsSymm) (hdet : IsUnit (Z + I • (1 : Matrix n n ℂ)).det) : (1 : Matrix n n ℂ) - (siegelCayley
    Z)ᴴ * siegelCayley Z = (4 : ℂ) • ((Zᴴ - I • (1 : Matrix n n ℂ))⁻¹ * (siegelImag Z).map ofReal *
    (Z + I • (1 : Matrix n n ℂ))⁻¹) := by
  let J : Matrix n n ℂ := I • 1
  have hconjAdd : (Z + J)ᴴ = Zᴴ - J := by
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_one, RCLike.star_def, conj_I, neg_smul,
      sub_eq_add_neg]
  have hconjSub : (Z - J)ᴴ = Zᴴ + J := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, RCLike.star_def, conj_I, neg_smul,
      sub_neg_eq_add]
  have hdiffZ : Z - Zᴴ = (2 * I) • (siegelImag Z).map ofReal := Matrix.ext fun i j => by
    simp only [Matrix.sub_apply, conjTranspose_apply, hSymm.apply i j, Matrix.smul_apply,
      Matrix.map_apply, siegelImag, RCLike.star_def, smul_eq_mul]
    refine Complex.ext (by simp) ?_
    simp only [sub_im, conj_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
      im_ofNat]
    ring
  have hmid : (Zᴴ - J) * (Z + J) - (Zᴴ + J) * (Z - J) = (4 : ℂ) • (siegelImag Z).map ofReal := by
    rw [show (Zᴴ - J) * (Z + J) - (Zᴴ + J) * (Z - J) = (-2 * I) • (Z - Zᴴ) from Matrix.ext fun i j
      => by
      simp only [J, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
        Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring, hdiffZ, smul_smul]
    exact congrArg (· • (siegelImag Z).map ofReal) (by linear_combination -4 * I_sq)
  conv_lhs => rw [show (1 : Matrix n n ℂ) = (Zᴴ - J)⁻¹ * ((Zᴴ - J) * (Z + J)) * (Z + J)⁻¹ by
      rw [← Matrix.mul_assoc, nonsing_inv_mul _ (hconjAdd ▸ det_conjTranspose (Z + J) ▸ hdet.star),
        Matrix.one_mul, mul_nonsing_inv _ hdet],
    show (siegelCayley Z)ᴴ * siegelCayley Z = (Zᴴ - J)⁻¹ * ((Zᴴ + J) * (Z - J)) * (Z + J)⁻¹ by
      rw [siegelCayley, show I • (1 : Matrix n n ℂ) = J from rfl, conjTranspose_mul,
        conjTranspose_nonsing_inv, hconjAdd, hconjSub]
      simp only [Matrix.mul_assoc]]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, hmid, Matrix.mul_smul, Matrix.smul_mul]
private theorem euclidean_norm_sq_eq {n : Type*} [Fintype n] (w : n → ℂ) : ‖WithLp.toLp 2 w‖ ^ 2 =
    (star w ⬝ᵥ w).re := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, re_sum, mul_re, conj_re, conj_im]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
/-- Strict Euclidean contraction $\|C(Z) v\| < \|v\|$ for nonzero $v$ and $Z \in \mathfrak{S}_n$. -/
theorem norm_siegelCayley_mulVec_lt {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ} (hZ :
    IsSiegelUpper Z) {v : n → ℂ} (hv : v ≠ 0) : ‖WithLp.toLp 2 (siegelCayley Z *ᵥ v)‖ < ‖WithLp.toLp
    2 v‖ := by
  have hdet : IsUnit (Z + I • (1 : Matrix n n ℂ)).det := (isSiegelUpper_units_det hZ).2
  let u := (Z + I • (1 : Matrix n n ℂ))⁻¹ *ᵥ v
  have hu_pos : 0 < (star u ⬝ᵥ ((siegelImag Z).map ofReal *ᵥ u)).re := by
    rw [star_dot_map_ofReal (isHermitian_iff_isSymm.mp hZ.2.isHermitian) u, ofReal_re]
    exact pos_of_posDef_re_im hZ.2 (w := u) fun hu0 => hv <|
      (by rw [mul_nonsing_inv _ hdet, one_mulVec] : v = ((Z + I • 1) * (Z + I • 1)⁻¹) *ᵥ v).trans
      (by rw [← mulVec_mulVec, show (Z + I • 1)⁻¹ *ᵥ v = u from rfl, hu0, mulVec_zero])
  have hdefect : (star v ⬝ᵥ (((1 : Matrix n n ℂ) - (siegelCayley Z)ᴴ * siegelCayley Z) *ᵥ v)).re = 4
    * (star u ⬝ᵥ ((siegelImag Z).map ofReal *ᵥ u)).re := by
    rw [cayleyDefect_eq hZ.1 hdet, smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ←
      mulVec_mulVec, ← show ((Z + I • (1 : Matrix n n ℂ))⁻¹)ᴴ = (Zᴴ - I • 1)⁻¹ by
        rw [conjTranspose_nonsing_inv, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
          RCLike.star_def, conj_I, neg_smul, sub_eq_add_neg],
      dotProduct_mulVec, show star v ᵥ* ((Z + I • (1 : Matrix n n ℂ))⁻¹)ᴴ = star u by
        simpa [u] using (star_mulVec (Z + I • (1 : Matrix n n ℂ))⁻¹ v).symm]
    simp [u]
  have hExpand : (star v ⬝ᵥ (((1 : Matrix n n ℂ) - (siegelCayley Z)ᴴ * siegelCayley Z) *ᵥ v)).re =
    ‖WithLp.toLp 2 v‖ ^ 2 - ‖WithLp.toLp 2 (siegelCayley Z *ᵥ v)‖ ^ 2 := by
    rw [euclidean_norm_sq_eq v, euclidean_norm_sq_eq (siegelCayley Z *ᵥ v), sub_mulVec, one_mulVec,
      dotProduct_sub, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec, sub_re]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
private theorem isUnit_det_and_inv_smul {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ}
    {c : ℂ} (hc : c ≠ 0) (hB : IsUnit B.det) (hEq : A = c • B⁻¹) : IsUnit A.det ∧ A⁻¹ = c⁻¹ • B :=
    by
  have hmulR : A * (c⁻¹ • B) = 1 := by
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      nonsing_inv_mul _ hB]
  have hRmul : (c⁻¹ • B) * A = 1 := by
    rw [hEq, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      mul_nonsing_inv _ hB]
  exact ⟨(isUnit_iff_isUnit_det _).mp ⟨⟨A, c⁻¹ • B, hmulR, hRmul⟩, rfl⟩, inv_eq_right_inv hmulR⟩
private theorem add_sub_pairs {n : Type*} (A B : Matrix n n ℂ) : (A + B) - (A - B) = (2 : ℂ) • B ∧
    (A + B) + (A - B) = (2 : ℂ) • A := ⟨Matrix.ext fun i j => by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring,
   Matrix.ext fun i j => by
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring⟩
/-- Two-sided left inverse identity $C^{-1}(C(Z)) = Z$ when $\det(Z + i I)$ is a unit. -/
theorem siegelInvCayley_siegelCayley {n : Type*} [Fintype n] [DecidableEq n] {Z : Matrix n n ℂ}
    (hdet : IsUnit (Z + I • (1 : Matrix n n ℂ)).det) : IsUnit ((1 : Matrix n n ℂ) - siegelCayley
    Z).det ∧ siegelInvCayley (siegelCayley Z) = Z := by
  let J : Matrix n n ℂ := I • 1
  have hOneSub : (1 : Matrix n n ℂ) - siegelCayley Z = (2 * I) • (Z + J)⁻¹ :=
    (by rw [Matrix.sub_mul, mul_nonsing_inv _ hdet, siegelCayley] :
      (1 : Matrix n n ℂ) - siegelCayley Z = ((Z + J) - (Z - J)) * (Z + J)⁻¹).trans
        (by rw [(add_sub_pairs Z J).1, smul_smul, Matrix.smul_mul, Matrix.one_mul])
  have hOneAdd : (1 : Matrix n n ℂ) + siegelCayley Z = (2 : ℂ) • (Z * (Z + J)⁻¹) :=
    (by rw [Matrix.add_mul, mul_nonsing_inv _ hdet, siegelCayley] :
      (1 : Matrix n n ℂ) + siegelCayley Z = ((Z + J) + (Z - J)) * (Z + J)⁻¹).trans
        (by rw [(add_sub_pairs Z J).2, Matrix.smul_mul])
  obtain ⟨hu, hinv⟩ := isUnit_det_and_inv_smul (mul_ne_zero two_ne_zero I_ne_zero) hdet hOneSub
  refine ⟨hu, ?_⟩
  rw [siegelInvCayley, hOneAdd, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    nonsing_inv_mul _ hdet, Matrix.mul_one, smul_smul, smul_smul, show I * (2 * I)⁻¹ * 2 = 1
    by field_simp [I_ne_zero], one_smul]
/-- Two-sided right inverse identity $C(C^{-1}(W)) = W$ when $\det(I - W)$ is a unit. -/
theorem siegelCayley_siegelInvCayley {n : Type*} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hdet : IsUnit ((1 : Matrix n n ℂ) - W).det) : IsUnit (siegelInvCayley W + I • (1 : Matrix n n
    ℂ)).det ∧ siegelCayley (siegelInvCayley W) = W := by
  have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hAddI : siegelInvCayley W + I • (1 : Matrix n n ℂ) = (2 * I) • (1 - W)⁻¹ :=
    (by rw [Matrix.add_mul, mul_nonsing_inv _ hdet, smul_add, siegelInvCayley] :
      siegelInvCayley W + I • (1 : Matrix n n ℂ) = I • (((1 + W) + (1 - W)) * (1 - W)⁻¹)).trans
        (by rw [(add_sub_pairs 1 W).2, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm I 2])
  have hSubI : siegelInvCayley W - I • (1 : Matrix n n ℂ) = (2 * I) • (W * (1 - W)⁻¹) :=
    (by rw [Matrix.sub_mul, mul_nonsing_inv _ hdet, smul_sub, siegelInvCayley] :
      siegelInvCayley W - I • (1 : Matrix n n ℂ) = I • (((1 + W) - (1 - W)) * (1 - W)⁻¹)).trans
        (by rw [(add_sub_pairs 1 W).1, Matrix.smul_mul, smul_smul, mul_comm I 2])
  obtain ⟨hu, hinv⟩ := isUnit_det_and_inv_smul h2I hdet hAddI
  refine ⟨hu, ?_⟩
  rw [siegelCayley, hSubI, hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul
    _ hdet, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h2I, one_smul]
/-- Scalar Cayley contraction modulus $|(y - 1) / (y + 1)| < 1$ for positive damping $y > 0$. -/
theorem scalarCayley_lt_one (y : ℝ) (hy : 0 < y) : |(y - 1) / (y + 1)| < 1 := by
  rw [abs_div, abs_of_pos (by linarith : 0 < y + 1), div_lt_one (by linarith : 0 < y + 1), abs_lt]
  exact ⟨by linarith, by linarith⟩
/-- Real multi-index Bargmann--Fock singular-value weight $\prod_{j=0}^{N-1} \rho_j^{k_j}$. -/
def modeWeight {N : ℕ} (ρ : Fin N → ℝ) (k : Fin N → ℕ) : ℝ := ∏ j : Fin N, (ρ j) ^ (k j)
/-- Twisted Bargmann--Fock eigenvalue $\prod_{j=0}^{N-1} (\rho_j e^{i \theta_j})^{k_j}$. -/
noncomputable def modeEigenval {N : ℕ} (ρ θ : Fin N → ℝ) (k : Fin N → ℕ) : ℂ := ∏ j : Fin N, ((ρ j :
    ℂ) * Complex.exp (I * (θ j : ℂ))) ^ (k j)
/-- Diagonal Bargmann contraction matrix $\mathrm{diag}(\rho_j e^{i \theta_j})$. -/
noncomputable def bargmannDiag {N : ℕ} (ρ θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ := diagonal fun
    j => (ρ j : ℂ) * Complex.exp (I * (θ j : ℂ))
/-- Coupled Bargmann contraction matrix $P \mathrm{diag}(\rho_j e^{i \theta_j}) P^{-1}$. -/
noncomputable def coupledBargmann {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (ρ θ : Fin N → ℝ) : Matrix
    (Fin N) (Fin N) ℂ := P * bargmannDiag ρ θ * P⁻¹
/-- Trivial similarity coupling reduces `coupledBargmann` to `bargmannDiag`. -/
@[scoped simp] theorem coupledBargmann_one {N : ℕ} (ρ θ : Fin N → ℝ) : coupledBargmann (1 : Matrix
    (Fin N) (Fin N) ℂ) ρ θ = bargmannDiag ρ θ := by
  simp [coupledBargmann]
/-- Pointwise modulus identity equating twisted Bargmann singular values to `modeWeight`. -/
theorem norm_modeEigenval {N : ℕ} {ρ : Fin N → ℝ} (hρ : ∀ j, 0 ≤ ρ j) (θ : Fin N → ℝ) (k : Fin N →
    ℕ) : ‖modeEigenval ρ θ k‖ = modeWeight ρ k := by
  rw [modeEigenval, modeWeight, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_pow, norm_mul, Complex.norm_of_nonneg (hρ j), norm_exp]
  simp
private def finConsEquiv (N : ℕ) : (ℕ × (Fin N → ℕ)) ≃ (Fin (N + 1) → ℕ) where
  toFun p := Fin.cons p.1 p.2
  invFun k := (k 0, Fin.tail k)
  left_inv p := by simp
  right_inv k := Fin.cons_self_tail k
private theorem hasSum_multiModeComplex : ∀ {N : ℕ} (z : Fin N → ℂ), (∀ j, ‖z j‖ < 1) → Summable
    (fun k : Fin N → ℕ => ‖∏ j : Fin N, (z j) ^ (k j)‖) ∧ HasSum (fun k : Fin N → ℕ => ∏ j : Fin N,
    (z j) ^ (k j)) (∏ j : Fin N, (1 - z j)⁻¹)
  | 0, z, _ => by
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [show (∏ j, (1 - z j)⁻¹) = ∑ k : _ → ℕ, ∏ j, (z j) ^ (k j) by
      simp [Finset.univ_unique, Finset.univ_eq_empty]]
    exact hasSum_fintype _
  | N + 1, z, hz => by
    obtain ⟨hsum_tail_norm, hhas_tail⟩ := hasSum_multiModeComplex (fun j : Fin N => z j.succ) fun j
      => hz j.succ
    have hprod_norm : Summable (fun p : ℕ × (Fin N → ℕ) => ‖(z 0) ^ p.1 * ∏ j : Fin N, (z j.succ) ^
      (p.2 j)‖) := by
      simpa only [norm_mul] using summable_mul_of_summable_norm (f := fun m : ℕ => ‖(z 0) ^ m‖) (g
        := fun k' : Fin N → ℕ => ‖∏ j : Fin N, (z j.succ) ^ (k' j)‖)
        (by simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) (hz 0))
        (by simpa using hsum_tail_norm)
    have hcongr (p : ℕ × (Fin N → ℕ)) : (∏ j : Fin (N + 1), (z j) ^ (finConsEquiv N p j)) = (z 0) ^
      p.1 * ∏ j : Fin N, (z j.succ) ^ (p.2 j) := Fin.prod_univ_succ _
    refine ⟨(finConsEquiv N).summable_iff.mp (hprod_norm.congr fun p => congrArg norm (hcongr
      p).symm), ?_⟩
    rw [Fin.prod_univ_succ, ← (finConsEquiv N).hasSum_iff]
    exact ((hasSum_geometric_of_norm_lt_one (hz 0)).mul hhas_tail hprod_norm.of_norm).congr_fun
      hcongr
/-- Multi-index geometric singular-value summation on $\mathbb{N}^N$. -/
theorem hasSum_and_tsum_modeWeight {N : ℕ} {ρ : Fin N → ℝ} (hρ0 : ∀ j, 0 ≤ ρ j) (hρ1 : ∀ j, ρ j < 1)
    : Summable (modeWeight ρ) ∧ HasSum (modeWeight ρ) (∏ j : Fin N, (1 - ρ j)⁻¹) ∧ (∑' k : Fin N →
    ℕ, modeWeight ρ k) = ∏ j : Fin N, (1 - ρ j)⁻¹ := by
  obtain ⟨hsum_norm, hhas_c⟩ := hasSum_multiModeComplex (fun j => (ρ j : ℂ)) fun j => by
    rw [Complex.norm_of_nonneg (hρ0 j)]
    exact hρ1 j
  rw [show (fun k : Fin N → ℕ => ‖∏ j : Fin N, ((ρ j : ℂ)) ^ (k j)‖) = modeWeight ρ from funext fun
    k => (norm_prod _ _).trans (Finset.prod_congr rfl fun j _ =>
    by rw [norm_pow, Complex.norm_of_nonneg (hρ0 j)])] at hsum_norm
  rw [← show (fun k : Fin N → ℕ => ((modeWeight ρ k : ℝ) : ℂ)) = fun k : Fin N → ℕ => ∏ j : Fin N,
    ((ρ j : ℂ)) ^ (k j) from funext fun _ => by simp [modeWeight],
    ← (by simp : (((∏ j : Fin N, (1 - ρ j)⁻¹ : ℝ) : ℂ)) = ∏ j : Fin N, (1 - (ρ j : ℂ))⁻¹),
      hasSum_ofReal] at hhas_c
  exact ⟨hsum_norm, hhas_c, hhas_c.tsum_eq⟩
/-- Trace-class nuclearity and determinant-trace identity for Bargmann--Howe contractions. -/
theorem bargmann_nuclear_trace_and_det {N : ℕ} {ρ : Fin N → ℝ} (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j
    < 1) (θ : Fin N → ℝ) {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsUnit P.det) : Summable (fun k : Fin
    N → ℕ => ‖modeEigenval ρ θ k‖) ∧ ‖∑' k : Fin N → ℕ, modeEigenval ρ θ k‖ ≤ ∏ j : Fin N, (1 - ρ
    j)⁻¹ ∧ IsUnit ((1 : Matrix (Fin N) (Fin N) ℂ) - coupledBargmann P ρ θ).det ∧ (((1 : Matrix (Fin
    N) (Fin N) ℂ) - coupledBargmann P ρ θ).det)⁻¹ = ∑' k : Fin N → ℕ, modeEigenval ρ θ k := by
  let z : Fin N → ℂ := fun j => (ρ j : ℂ) * Complex.exp (I * (θ j : ℂ))
  have hz : ∀ j : Fin N, ‖z j‖ < 1 := fun j => by
    rw [norm_mul, Complex.norm_of_nonneg (hρ0 j).le, norm_exp]
    simpa using hρ1 j
  obtain ⟨hsum_norm, hhas⟩ := hasSum_multiModeComplex z hz
  change Summable (fun k : Fin N → ℕ => ‖modeEigenval ρ θ k‖) at hsum_norm
  obtain ⟨_, _, htsum_real⟩ := hasSum_and_tsum_modeWeight (fun j => (hρ0 j).le) hρ1
  have hcoupled_det : ((1 : Matrix (Fin N) (Fin N) ℂ) - coupledBargmann P ρ θ).det = ∏ j : Fin N, (1
    - z j) := by
    rw [show (1 : Matrix (Fin N) (Fin N) ℂ) - coupledBargmann P ρ θ = P * ((1 : Matrix (Fin N) (Fin
      N) ℂ) - bargmannDiag ρ θ) * P⁻¹ by
      rw [coupledBargmann, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv _ hP],
      det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', mul_right_comm,
      mul_inv_cancel₀ hP.ne_zero, one_mul, show (1 : Matrix (Fin N) (Fin N) ℂ) - bargmannDiag ρ θ =
        diagonal fun j => 1 - z j from Matrix.ext fun i j => (eq_or_ne i j).elim (fun h => h ▸
        by simp [bargmannDiag, z]) (fun h => by simp [bargmannDiag, h]),
      det_diagonal]
  refine ⟨hsum_norm, (norm_tsum_le_tsum_norm hsum_norm).trans
    (by rw [tsum_congr fun k => norm_modeEigenval (fun j => (hρ0 j).le) θ k, htsum_real]),
    isUnit_iff_ne_zero.mpr (hcoupled_det ▸ Finset.prod_ne_zero_iff.mpr fun j _ hzero => by
      have hn : ‖z j‖ = 1 := by rw [(sub_eq_zero.mp hzero).symm, norm_one]
      linarith [hz j]), ?_⟩
  rw [hcoupled_det, ← Finset.prod_inv_distrib]
  exact hhas.tsum_eq.symm
private theorem toBlocks_symm_parts {α β : Type*} {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : M.IsSymm) :
    M.toBlocks₁₁.IsSymm ∧ M.toBlocks₂₂.IsSymm ∧ (M.toBlocks₁₂)ᵀ = M.toBlocks₂₁ ∧ (M.toBlocks₂₁)ᵀ =
    M.toBlocks₁₂ := ⟨funext fun i => funext fun j => hM.apply (Sum.inl i) (Sum.inl j), funext fun i
    => funext fun j => hM.apply (Sum.inr i) (Sum.inr j), funext fun i => funext fun j => hM.apply
    (Sum.inr i) (Sum.inl j), funext fun i => funext fun j => hM.apply (Sum.inl i) (Sum.inr j)⟩
/-- Schur complement of the bottom-right block of any Siegel matrix stays in $\mathfrak{S}$. -/
theorem isSiegelUpper_schur₂₂ {α β : Type*} [Finite α] [Fintype β] [DecidableEq β] {M : Matrix (α ⊕
    β) (α ⊕ β) ℂ} (hM : IsSiegelUpper M) : IsUnit M.toBlocks₂₂.det ∧ IsSiegelUpper (M.toBlocks₁₁ -
    M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁) := by
  cases nonempty_fintype α
  obtain ⟨hSymm₁₁, hSymm₂₂, htr₁₂, htr₂₁⟩ := toBlocks_symm_parts hM.1
  have hIm₂₂ : (siegelImag M.toBlocks₂₂).PosDef := show ((siegelImag M).submatrix Sum.inr
    Sum.inr).PosDef from hM.2.submatrix Sum.inr_injective
  have hdet₂₂ : IsUnit M.toBlocks₂₂.det := (isSiegelUpper_units_det ⟨hSymm₂₂, hIm₂₂⟩).1
  set S := M.toBlocks₁₁ - M.toBlocks₁₂ * M.toBlocks₂₂⁻¹ * M.toBlocks₂₁
  have hSymmS : S.IsSymm := by
    dsimp only [S]
    rw [Matrix.IsSymm, transpose_sub, hSymm₁₁.eq, transpose_mul, transpose_mul,
      transpose_nonsing_inv, hSymm₂₂.eq, htr₁₂, htr₂₁, Matrix.mul_assoc]
  refine ⟨hdet₂₂, hSymmS, PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j =>
    by simpa [siegelImag] using congrArg Complex.im (hSymmS.apply i j)) fun w hw => ?_⟩
  set wC := realToComplex w
  set uC := -(M.toBlocks₂₂⁻¹ *ᵥ (M.toBlocks₂₁ *ᵥ wC))
  set ζ : (α ⊕ β) → ℂ := Sum.elim wC uC
  have hζ_ne : ζ ≠ 0 := fun h0 => hw <| funext fun i => by
    simpa [ζ, wC, realToComplex] using congrArg Complex.re (congr_fun h0 (Sum.inl i))
  have hMζ : M *ᵥ ζ = Sum.elim (S *ᵥ wC) 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [fromBlocks_mulVec]
    dsimp only [ζ, Sum.elim_comp_inl, Sum.elim_comp_inr, uC, S]
    rw [mulVec_neg, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_eq_add_neg, mulVec_neg,
      mulVec_mulVec, mul_nonsing_inv _ hdet₂₂, one_mulVec, add_neg_cancel]
  have hdot : star ζ ⬝ᵥ (M *ᵥ ζ) = wC ⬝ᵥ (S *ᵥ wC) := by
    simp [hMζ, ζ, dotProduct, Fintype.sum_sum_type, wC, realToComplex]
  have hpos := pos_of_posDef_re_im hM.2 hζ_ne
  rw [← im_star_dot_siegel hM.1 ζ, hdot, im_realToComplex_mulVec S w] at hpos
  rwa [star_trivial]
/-- Interior pivot block $Z_{1,22} + Z_{2,11}$ governing Gaussian kernel composition. -/
def howePivot {ι : Type*} (Z₁ Z₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : Matrix ι ι ℂ := Z₁.toBlocks₂₂ +
    Z₂.toBlocks₁₁
/-- Howe's Schur-complement star product $Z_1 \diamond Z_2$ on $2 \times 2$ block matrices. -/
noncomputable def howeStar {ι : Type*} [Fintype ι] [DecidableEq ι] (Z₁ Z₂ : Matrix (ι ⊕ ι) (ι ⊕ ι)
    ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := fromBlocks (Z₁.toBlocks₁₁ - Z₁.toBlocks₁₂ * (howePivot Z₁ Z₂)⁻¹
    * Z₁.toBlocks₂₁) (-(Z₁.toBlocks₁₂ * (howePivot Z₁ Z₂)⁻¹ * Z₂.toBlocks₁₂)) (-(Z₂.toBlocks₂₁ *
    (howePivot Z₁ Z₂)⁻¹ * Z₁.toBlocks₂₁)) (Z₂.toBlocks₂₂ - Z₂.toBlocks₂₁ * (howePivot Z₁ Z₂)⁻¹ *
    Z₂.toBlocks₁₂)
/-- Symmetry of Howe's star product $(Z_1 \diamond Z_2)^T = Z_1 \diamond Z_2$. -/
theorem howeStar_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι] {Z₁ Z₂ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ}
    (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) : (howeStar Z₁ Z₂).IsSymm := by
  obtain ⟨h11, h1_22, h12_1, h21_1⟩ := toBlocks_symm_parts hZ₁
  obtain ⟨h2_11, h22, h12_2, h21_2⟩ := toBlocks_symm_parts hZ₂
  have hPivSymm : (howePivot Z₁ Z₂).IsSymm := h1_22.add h2_11
  rw [Matrix.IsSymm, howeStar, fromBlocks_transpose]
  simp only [transpose_sub, transpose_neg, transpose_mul, transpose_nonsing_inv, h11.eq, h22.eq,
    hPivSymm.eq, h12_1, h21_1, h12_2, h21_2, Matrix.mul_assoc]
/-- Closure of the Siegel upper half-space under Howe's star product $Z_1 \diamond Z_2$. -/
theorem isSiegelUpper_howeStar {ι : Type*} [Fintype ι] [DecidableEq ι] {Z₁ Z₂ : Matrix (ι ⊕ ι) (ι ⊕
    ι) ℂ} (hZ₁ : IsSiegelUpper Z₁) (hZ₂ : IsSiegelUpper Z₂) : IsSiegelUpper (howePivot Z₁ Z₂) ∧
    IsUnit (howePivot Z₁ Z₂).det ∧ IsSiegelUpper (howeStar Z₁ Z₂) := by
  obtain ⟨h11, h1_22, h12_1, _⟩ := toBlocks_symm_parts hZ₁.1
  obtain ⟨h2_11, h22, _, h21_2⟩ := toBlocks_symm_parts hZ₂.1
  have hPivSymm : (howePivot Z₁ Z₂).IsSymm := h1_22.add h2_11
  let B₁₂ : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun p k => Sum.casesOn p (fun i => Z₁.toBlocks₁₂ i k)
    (fun j => Z₂.toBlocks₂₁ j k)
  let M₃ : Matrix ((ι ⊕ ι) ⊕ ι) ((ι ⊕ ι) ⊕ ι) ℂ := fromBlocks (fromBlocks Z₁.toBlocks₁₁ 0 0
    Z₂.toBlocks₂₂) B₁₂ B₁₂ᵀ (howePivot Z₁ Z₂)
  have hM₃_symm : M₃.IsSymm := by
    rw [Matrix.IsSymm, fromBlocks_transpose, fromBlocks_transpose, transpose_zero,
      transpose_transpose, h11.eq, h22.eq, hPivSymm.eq]
  have hM₃_pos : (siegelImag M₃).PosDef := PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun a b =>
    by simpa [siegelImag] using congrArg Complex.im (hM₃_symm.apply a b)) fun v hv => by
      let x : ι → ℝ := fun i => v (Sum.inl (Sum.inl i))
      let y : ι → ℝ := fun j => v (Sum.inl (Sum.inr j))
      let u : ι → ℝ := fun k => v (Sum.inr k)
      rw [star_trivial, show v ⬝ᵥ (siegelImag M₃ *ᵥ v) = Sum.elim x u ⬝ᵥ (siegelImag Z₁ *ᵥ Sum.elim
        x u) + Sum.elim u y ⬝ᵥ (siegelImag Z₂ *ᵥ Sum.elim u y) by
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, siegelImag,
          M₃, B₁₂, howePivot, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
          fromBlocks_apply₂₂, Matrix.map_apply, Matrix.of_apply, transpose_apply, Matrix.add_apply,
          Matrix.zero_apply, add_im, zero_im, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, x, y,
          u, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        simp_rw [fun i k => congrArg Complex.im (hZ₁.1.apply (Sum.inl i) (Sum.inr k)), fun j k =>
          congrArg Complex.im (hZ₂.1.apply (Sum.inr j) (Sum.inl k)), add_mul,
          Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        abel]
      exact (eq_or_ne (Sum.elim x u) 0).elim (fun hxu => add_pos_of_nonneg_of_pos
        (by simpa using hZ₁.2.posSemidef.dotProduct_mulVec_nonneg _)
        (by simpa using hZ₂.2.dotProduct_mulVec_pos (fun huy => hv <| funext fun p =>
            Sum.casesOn p (fun q => Sum.casesOn q (fun i => congr_fun hxu (Sum.inl i)) (fun j =>
              congr_fun huy (Sum.inr j))) (fun k => congr_fun hxu (Sum.inr k))))) (fun hxu =>
              add_pos_of_pos_of_nonneg (by simpa using hZ₁.2.dotProduct_mulVec_pos hxu)
              (by simpa using hZ₂.2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨hdetPiv, hSchur⟩ := isSiegelUpper_schur₂₂ ⟨hM₃_symm, hM₃_pos⟩
  have hEqStar : M₃.toBlocks₁₁ - M₃.toBlocks₁₂ * M₃.toBlocks₂₂⁻¹ * M₃.toBlocks₂₁ = howeStar Z₁ Z₂ :=
    Matrix.ext fun p q => Sum.casesOn p (fun _ => Sum.casesOn q (fun _ =>
    by simp [howeStar, ← h12_1, M₃, B₁₂, Matrix.mul_apply]) (fun _ =>
    by simp [howeStar, ← h21_2, M₃, B₁₂, Matrix.mul_apply])) (fun _ => Sum.casesOn q (fun _ =>
    by simp [howeStar, ← h12_1, M₃, B₁₂, Matrix.mul_apply]) (fun _ =>
    by simp [howeStar, ← h21_2, M₃, B₁₂, Matrix.mul_apply]))
  exact ⟨⟨hPivSymm, show ((siegelImag M₃).submatrix Sum.inr Sum.inr).PosDef from hM₃_pos.submatrix
    Sum.inr_injective⟩, hdetPiv, hEqStar ▸ hSchur⟩
/-- Shifted $N$-dimensional complex Siegel quadratic Gaussian integral. -/
noncomputable def siegelQuadInt {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (w : Fin N → ℂ) : ℂ := ∫ u :
    Fin N → ℝ, Complex.exp (π * I * (realToComplex u ⬝ᵥ (M *ᵥ realToComplex u) + 2 * (w ⬝ᵥ
    realToComplex u)))
/-- Metaplectic cocycle scalar $\gamma(Z_1, Z_2) = \text{siegelQuadInt}(Z_{1,22} + Z_{2,11}, 0)$. -/
noncomputable def howeCocycle {N : ℕ} (Z₁ Z₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : ℂ :=
    siegelQuadInt (howePivot Z₁ Z₂) 0
private theorem integrable_siegelQuadIntegrand {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM :
    IsSiegelUpper M) (w : Fin N → ℂ) : Integrable (fun u : Fin N → ℝ => Complex.exp (π * I *
    (realToComplex u ⬝ᵥ (M *ᵥ realToComplex u) + 2 * (w ⬝ᵥ realToComplex u)))) volume := by
  have hcont : Continuous (fun u : Fin N → ℝ => Complex.exp (π * I * (realToComplex u ⬝ᵥ (M *ᵥ
    realToComplex u) + 2 * (w ⬝ᵥ realToComplex u)))) := by
    simp only [dotProduct, mulVec, realToComplex]
    fun_prop
  cases N with
  | zero => exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  | succ n =>
    obtain ⟨hc_pos, hc_le⟩ := spectralFloor_pos_and_le hM.2
    let bVec : Fin (n + 1) → ℂ := fun _ => ((π * spectralFloor hM.2 : ℝ) : ℂ)
    let cVec : Fin (n + 1) → ℂ := fun j => ((-2 * π * (w j).im : ℝ) : ℂ)
    refine (GaussianFourier.integrable_cexp_neg_sum_mul_add (b := bVec) (fun _ =>
      by simpa [bVec] using mul_pos pi_pos hc_pos) cVec).norm.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    rw [norm_exp, norm_exp]
    apply Real.exp_le_exp.mpr
    have hre1 : (π * I * (realToComplex u ⬝ᵥ (M *ᵥ realToComplex u) + 2 * (w ⬝ᵥ realToComplex
      u))).re = -π * (u ⬝ᵥ (siegelImag M *ᵥ u)) + ∑ j, (-2 * π * (w j).im) * u j := by
      rw [show (π * I * (realToComplex u ⬝ᵥ (M *ᵥ realToComplex u) + 2 * (w ⬝ᵥ realToComplex u))).re
        = -π * ((realToComplex u ⬝ᵥ (M *ᵥ realToComplex u)).im + 2 * (w ⬝ᵥ realToComplex u).im) by
          simp only [mul_assoc, mul_re, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat,
            im_ofNat]
          ring,
        im_realToComplex_mulVec M u, show (w ⬝ᵥ realToComplex u).im = ∑ j, (w j).im * u j
          by simp [realToComplex, dotProduct,
            im_sum], mul_add, ← mul_assoc, Finset.mul_sum]
      exact congrArg (-π * (u ⬝ᵥ (siegelImag M *ᵥ u)) + ·) (Finset.sum_congr rfl fun j _ => by ring)
    have hre2 : (-∑ j, bVec j * (u j : ℂ) ^ 2 + ∑ j, cVec j * (u j : ℂ)).re = -(π * spectralFloor
      hM.2) * (u ⬝ᵥ u) + ∑ j, (-2 * π * (w j).im) * u j := by
      simp only [bVec, cVec, dotProduct, Finset.mul_sum, add_re, neg_re, re_sum]
      exact congrArg₂ (· + ·) (by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp [sq])
        (Finset.sum_congr rfl fun j _ => by simp)
    rw [hre1, hre2]
    nlinarith [hc_le u, pi_pos]
private theorem finCons_quad_expand {N : ℕ} {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hSymm :
    M.IsSymm) (z₀ : ℂ) (z' : Fin N → ℂ) : Fin.cons z₀ z' ⬝ᵥ (M *ᵥ Fin.cons z₀ z') = M 0 0 * z₀ ^ 2 +
    2 * ((fun j => M j.succ 0) ⬝ᵥ z') * z₀ + z' ⬝ᵥ (M.submatrix Fin.succ Fin.succ *ᵥ z') := by
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, submatrix_apply]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [show (∑ j : Fin N, M 0 j.succ * z' j) = ∑ j : Fin N, M j.succ 0 * z' j from Finset.sum_congr
    rfl fun j _ => by rw [hSymm.apply j.succ 0],
    show (∑ j : Fin N, z' j * (M j.succ 0 * z₀)) = (∑ j : Fin N, M j.succ 0 * z' j) * z₀ by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring]
  ring
/-- Evaluation and nonvanishing of the $N$-D Siegel Gaussian integral (Folland 1989, App. A). -/
theorem siegelQuadInt_eq_and_ne_zero : ∀ {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}, IsSiegelUpper M →
    siegelQuadInt M 0 ≠ 0 ∧ ∀ w : Fin N → ℂ, siegelQuadInt M w = siegelQuadInt M 0 * Complex.exp (-π
    * I * (w ⬝ᵥ (M⁻¹ *ᵥ w)))
  | 0, M, _ => by
    have hval w : siegelQuadInt M w = 1 := by simp [siegelQuadInt, Measure.volume_pi_eq_dirac 0]
    exact ⟨ne_of_eq_of_ne (hval 0) one_ne_zero, fun w => by simp [hval]⟩
  | N + 1, M, hM => by
    set m₀ : ℂ := M 0 0
    let r : Fin N → ℂ := fun j => M j.succ 0
    let M' : Matrix (Fin N) (Fin N) ℂ := M.submatrix Fin.succ Fin.succ
    set M'' : Matrix (Fin N) (Fin N) ℂ := M' - m₀⁻¹ • vecMulVec r r
    have hm₀_im : 0 < m₀.im := hM.2.diag_pos
    have hm₀_ne : m₀ ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by rwa [h0, zero_im] at hm₀_im)
    have hSymm'' : M''.IsSymm := Matrix.ext fun i j => by
      simp only [M'', M', r, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, submatrix_apply,
        vecMulVec_apply, smul_eq_mul, hM.1.apply i.succ j.succ]
      ring
    have hM'' : IsSiegelUpper M'' := ⟨hSymm'', PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j
      => by simpa [siegelImag] using congrArg Complex.im (hSymm''.apply i j)) fun w hw => by
        let wC := realToComplex w
        let ζ : Fin (N + 1) → ℂ := Fin.cons (-m₀⁻¹ * (r ⬝ᵥ wC)) wC
        have hζ_ne : ζ ≠ 0 := fun h0 => hw <| funext fun i => by
          simpa [ζ, wC, realToComplex] using congrArg Complex.re (congr_fun h0 i.succ)
        have hMζ : M *ᵥ ζ = Fin.cons 0 (M'' *ᵥ wC) := funext fun k => Fin.cases (by
            simp only [mulVec, dotProduct, Fin.sum_univ_succ, ζ, Fin.cons_zero, Fin.cons_succ]
            rw [show (∑ j : Fin N, M 0 j.succ * wC j) = ∑ j : Fin N, r j * wC j from
              Finset.sum_congr rfl fun j _ => by rw [hM.1.apply j.succ 0], show M 0 0 = m₀ from rfl]
            field_simp [hm₀_ne]
            ring)
          (fun j => by
            simp only [mulVec, dotProduct, Fin.sum_univ_succ, ζ, Fin.cons_zero, Fin.cons_succ, M'',
              M', r, sub_mulVec, smul_mulVec, vecMulVec_mulVec, submatrix_apply, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
            ring) k
        have hpos := pos_of_posDef_re_im hM.2 hζ_ne
        rw [← im_star_dot_siegel hM.1 ζ, show star ζ ⬝ᵥ (M *ᵥ ζ) = wC ⬝ᵥ (M'' *ᵥ wC) by
          rw [hMζ]
          simp [ζ, dotProduct, Fin.sum_univ_succ, wC, realToComplex],
          im_realToComplex_mulVec M'' w] at hpos
        rwa [star_trivial]⟩
    obtain ⟨hZ0_ne, hIH⟩ := siegelQuadInt_eq_and_ne_zero hM''
    set b := (π : ℂ) * I * m₀
    have hb_re : b.re < 0 := by
      nlinarith [pi_pos, hm₀_im, show b.re = -π * m₀.im by simp [b, mul_assoc, mul_re]]
    set pref := ((π : ℂ) / -b) ^ (1 / 2 : ℂ)
    have hpref_ne : pref ≠ 0 := by
      dsimp only [pref]
      rw [cpow_def_of_ne_zero (div_ne_zero (ofReal_ne_zero.mpr pi_ne_zero) (fun h0 => lt_irrefl (0 :
        ℝ) (by rwa [neg_eq_zero.mp h0, zero_re] at hb_re)))]
      exact Complex.exp_ne_zero _
    have hquadM'' (z' : Fin N → ℂ) : z' ⬝ᵥ (M'' *ᵥ z') = z' ⬝ᵥ (M' *ᵥ z') - m₀⁻¹ * (r ⬝ᵥ z') ^ 2 :=
      by
      simp only [M'', sub_mulVec, dotProduct_sub, smul_mulVec, vecMulVec_mulVec, dotProduct_smul,
        smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [dotProduct_comm z' r]
      ring
    have hEval (w : Fin (N + 1) → ℂ) : siegelQuadInt M w = (pref * siegelQuadInt M'' 0) *
      Complex.exp (-π * I * (w ⬝ᵥ (M⁻¹ *ᵥ w))) := by
      let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) 0).symm
      have hSplitPres : MeasurePreserving eSplit volume volume := (measurePreserving_piFinSuccAbove
        (fun _ : Fin (N + 1) => (volume : Measure ℝ)) 0).symm
      have hintProd : Integrable (fun p : ℝ × (Fin N → ℝ) => Complex.exp (π * I * (realToComplex
        (eSplit p) ⬝ᵥ (M *ᵥ realToComplex (eSplit p)) + 2 * (w ⬝ᵥ realToComplex (eSplit p)))))
        (volume.prod volume) := (hSplitPres.integrable_comp_emb eSplit.measurableEmbedding).mpr
        (integrable_siegelQuadIntegrand hM w)
      let w'' : Fin N → ℂ := fun j => w j.succ - m₀⁻¹ * w 0 * r j
      let rTC := @realToComplex (Fin N)
      let qExp (u' : Fin N → ℝ) (u₀ : ℝ) : ℂ := Complex.exp (b * (u₀ : ℂ) ^ 2 + (2 * (π : ℂ) * I *
        (r ⬝ᵥ rTC u' + w 0)) * (u₀ : ℂ) + (π : ℂ) * I * (rTC u' ⬝ᵥ (M' *ᵥ rTC u') + 2 * (Fin.tail w
        ⬝ᵥ rTC u')))
      have hFubini : siegelQuadInt M w = ∫ u' : Fin N → ℝ, ∫ u₀ : ℝ, qExp u' u₀ := by
        rw [siegelQuadInt, ← hSplitPres.integral_comp eSplit.measurableEmbedding]
        change (∫ p : ℝ × (Fin N → ℝ), _ ∂volume.prod volume) = _
        rw [integral_prod_symm _ hintProd]
        refine integral_congr_ae (ae_of_all _ fun u' => integral_congr_ae (ae_of_all _ fun u₀ =>
          ?_))
        dsimp only [Function.comp_def, qExp]
        rw [show realToComplex (eSplit (u₀, u')) = Fin.cons (u₀ : ℂ) (rTC u') from funext fun k =>
          Fin.cases rfl (fun _ => rfl) k, finCons_quad_expand hM.1, show w ⬝ᵥ Fin.cons (u₀ : ℂ) (rTC
          u') = w 0 * (u₀ : ℂ) + Fin.tail w ⬝ᵥ rTC u' by
            simp [dotProduct, Fin.sum_univ_succ, Fin.tail]]
        dsimp only [b, m₀, r, M']
        exact congrArg Complex.exp (by ring)
      have hInner (u' : Fin N → ℝ) : (∫ u₀ : ℝ, qExp u' u₀) = (pref * Complex.exp (-π * I * (m₀⁻¹ *
        (w 0) ^ 2))) * Complex.exp (π * I * (rTC u' ⬝ᵥ (M'' *ᵥ rTC u') + 2 * (w'' ⬝ᵥ rTC u'))) := by
        rw [integral_cexp_quadratic hb_re, mul_assoc pref, ← Complex.exp_add]
        congr 2
        rw [hquadM'', show w'' ⬝ᵥ rTC u' = Fin.tail w ⬝ᵥ rTC u' - m₀⁻¹ * w 0 * (r ⬝ᵥ rTC u') by
          simp only [w'', Fin.tail, dotProduct, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          exact congrArg (Fin.tail w ⬝ᵥ rTC u' - ·) (Finset.sum_congr rfl fun j _ => by ring)]
        have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
        simp only [b]
        field_simp [hpi, I_ne_zero, hm₀_ne]
        ring
      rw [hFubini]
      simp_rw [hInner]
      rw [integral_const_mul]
      change (pref * Complex.exp (-π * I * (m₀⁻¹ * (w 0) ^ 2))) * siegelQuadInt M'' w'' = _
      rw [hIH w'']
      have hInvForm : w ⬝ᵥ (M⁻¹ *ᵥ w) = m₀⁻¹ * (w 0) ^ 2 + w'' ⬝ᵥ (M''⁻¹ *ᵥ w'') := by
        set u' := M''⁻¹ *ᵥ w''
        set u₀ := m₀⁻¹ * (w 0 - r ⬝ᵥ u')
        set u : Fin (N + 1) → ℂ := Fin.cons u₀ u'
        have hM''u : M'' *ᵥ u' = w'' := by
          rw [mulVec_mulVec, mul_nonsing_inv _ (isSiegelUpper_units_det hM'').1, one_mulVec]
        have hMu : M *ᵥ u = w := funext fun k => Fin.cases (by
            simp only [mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
            rw [show (∑ j : Fin N, M 0 j.succ * u' j) = r ⬝ᵥ u' from Finset.sum_congr rfl fun j _ =>
              by rw [hM.1.apply j.succ 0], show M 0 0 = m₀ from rfl]
            simp only [u₀]
            field_simp [hm₀_ne]
            ring)
          (fun j => by
            rw [show (M *ᵥ u) j.succ = r j * u₀ + (M' *ᵥ u') j by
                simp [mulVec, dotProduct, Fin.sum_univ_succ, u, r, M'],
              show (M' *ᵥ u') j = (M'' *ᵥ u') j + m₀⁻¹ * (r ⬝ᵥ u') * r j by
                simp only [M'', sub_mulVec, smul_mulVec, vecMulVec_mulVec, Pi.sub_apply,
                  Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
                ring, hM''u]
            dsimp only [u₀, w'']
            ring) k
        rw [show w ⬝ᵥ (M⁻¹ *ᵥ w) = u ⬝ᵥ (M *ᵥ u) by
            rw [← hMu, mulVec_mulVec, nonsing_inv_mul _ (isSiegelUpper_units_det hM).1, one_mulVec,
              dotProduct_comm],
          show w'' ⬝ᵥ (M''⁻¹ *ᵥ w'') = u' ⬝ᵥ (M'' *ᵥ u') from (dotProduct_comm w'' u').trans
            (congrArg (u' ⬝ᵥ ·) hM''u.symm), finCons_quad_expand hM.1, show M 0 0 = m₀ from rfl,
            show (fun j => M j.succ 0) = r from rfl, show M.submatrix Fin.succ Fin.succ = M' from
            rfl, hquadM'' u']
        dsimp only [u₀]
        field_simp [hm₀_ne]
        ring
      rw [hInvForm, mul_add, Complex.exp_add]
      ring
    have hZ0_eq : siegelQuadInt M 0 = pref * siegelQuadInt M'' 0 := by
      simpa only [zero_dotProduct, mul_zero, Complex.exp_zero, mul_one] using hEval 0
    exact ⟨hZ0_eq ▸ mul_ne_zero hpref_ne hZ0_ne, fun w => hZ0_eq ▸ hEval w⟩
/-- Block expansion of `quadPairForm` for a symmetric $2 \times 2$ block matrix. -/
theorem quadPairForm_of_isSymm {N : ℕ} {Z : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hZ :
    Z.IsSymm) (a b : Fin N → ℝ) : quadPairForm Z a b = realToComplex a ⬝ᵥ (Z.toBlocks₁₁ *ᵥ
    realToComplex a) + realToComplex b ⬝ᵥ (Z.toBlocks₂₂ *ᵥ realToComplex b) + 2 * ((Z.toBlocks₂₁ *ᵥ
    realToComplex a) ⬝ᵥ realToComplex b) := by
  obtain ⟨_, _, htr₁₂, _⟩ := toBlocks_symm_parts hZ
  rw [quadPairForm, show realToComplex (Sum.elim a b) = Sum.elim (realToComplex a) (realToComplex b)
    from funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)]
  conv_lhs => rw [← fromBlocks_toBlocks Z]
  rw [fromBlocks_mulVec]
  set aC := realToComplex a
  set bC := realToComplex b
  change Sum.elim aC bC ⬝ᵥ Sum.elim (Z.toBlocks₁₁ *ᵥ aC + Z.toBlocks₁₂ *ᵥ bC) (Z.toBlocks₂₁ *ᵥ aC +
    Z.toBlocks₂₂ *ᵥ bC) = _
  rw [show ∀ p q : Fin N → ℂ, Sum.elim aC bC ⬝ᵥ Sum.elim p q = aC ⬝ᵥ p + bC ⬝ᵥ q from fun _ _ =>
    by simp [dotProduct, Fintype.sum_sum_type], dotProduct_add, dotProduct_add,
    show aC ⬝ᵥ (Z.toBlocks₁₂ *ᵥ bC) = (Z.toBlocks₂₁ *ᵥ aC) ⬝ᵥ bC by
      rw [dotProduct_mulVec, ← mulVec_transpose, htr₁₂],
    dotProduct_comm bC (Z.toBlocks₂₁ *ᵥ aC)]
  ring
/-- Howe's $N$-D Gaussian kernel composition theorem (Howe 1988, Thm. 5.1, Folland, Thm. 5.15). -/
theorem integral_oscillatorKernel_mul {N : ℕ} {Z₁ Z₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hZ₁ : Z₁.IsSymm) (hZ₂ : Z₂.IsSymm) (hPiv : IsSiegelUpper (howePivot Z₁ Z₂)) (x y : Fin N → ℝ) :
    howeCocycle Z₁ Z₂ ≠ 0 ∧ Integrable (fun u : Fin N → ℝ => oscillatorKernel Z₁ x u *
    oscillatorKernel Z₂ u y) volume ∧ (∫ u : Fin N → ℝ, oscillatorKernel Z₁ x u * oscillatorKernel
    Z₂ u y) = howeCocycle Z₁ Z₂ * oscillatorKernel (howeStar Z₁ Z₂) x y := by
  obtain ⟨hcocycle_ne, hQuadEval⟩ := siegelQuadInt_eq_and_ne_zero hPiv
  obtain ⟨_, _, _, htr₁'⟩ := toBlocks_symm_parts hZ₁
  obtain ⟨_, _, htr₂', htr₂⟩ := toBlocks_symm_parts hZ₂
  set xC := realToComplex x
  set yC := realToComplex y
  set w : Fin N → ℂ := Z₁.toBlocks₂₁ *ᵥ xC + Z₂.toBlocks₁₂ *ᵥ yC
  set cOut : ℂ := xC ⬝ᵥ (Z₁.toBlocks₁₁ *ᵥ xC) + yC ⬝ᵥ (Z₂.toBlocks₂₂ *ᵥ yC)
  let rTC := @realToComplex (Fin N)
  have hSplitExp (u : Fin N → ℝ) : oscillatorKernel Z₁ x u * oscillatorKernel Z₂ u y = Complex.exp
    (π * I * cOut) * Complex.exp (π * I * (rTC u ⬝ᵥ (howePivot Z₁ Z₂ *ᵥ rTC u) + 2 * (w ⬝ᵥ rTC u)))
    := by
    rw [oscillatorKernel, oscillatorKernel, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [quadPairForm_of_isSymm hZ₁ x u, quadPairForm_of_isSymm hZ₂ u y, show (Z₂.toBlocks₂₁ *ᵥ rTC
      u) ⬝ᵥ yC = (Z₂.toBlocks₁₂ *ᵥ yC) ⬝ᵥ rTC u by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, htr₂, dotProduct_comm]]
    simp only [xC, yC, cOut, w, rTC, howePivot, add_mulVec, dotProduct_add, add_dotProduct]
    ring
  refine ⟨hcocycle_ne, by
    simp_rw [hSplitExp]
    exact (integrable_siegelQuadIntegrand hPiv w).const_mul _, ?_⟩
  simp_rw [hSplitExp]
  rw [integral_const_mul]
  change Complex.exp (π * I * cOut) * siegelQuadInt (howePivot Z₁ Z₂) w = _
  rw [hQuadEval w]
  have hStarForm : cOut - w ⬝ᵥ ((howePivot Z₁ Z₂)⁻¹ *ᵥ w) = quadPairForm (howeStar Z₁ Z₂) x y := by
    rw [quadPairForm, show realToComplex (Sum.elim x y) = Sum.elim xC yC from funext fun k =>
      Sum.casesOn k (fun _ => rfl) (fun _ => rfl), howeStar, fromBlocks_mulVec, show ∀ p q : Fin N →
      ℂ, Sum.elim xC yC ⬝ᵥ Sum.elim p q = xC ⬝ᵥ p + yC ⬝ᵥ q from fun _ _ =>
      by simp [dotProduct, Fintype.sum_sum_type]]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, cOut, w, add_dotProduct, dotProduct_add,
      mulVec_add, sub_mulVec, neg_mulVec, dotProduct_sub, dotProduct_neg, ← mulVec_mulVec]
    have htr_dot (A : Matrix (Fin N) (Fin N) ℂ) (a v : Fin N → ℂ) : (A *ᵥ a) ⬝ᵥ v = a ⬝ᵥ (Aᵀ *ᵥ v)
      := (dotProduct_comm _ _).trans ((dotProduct_mulVec v A a).trans
      (by rw [← mulVec_transpose, dotProduct_comm]))
    rw [htr_dot Z₁.toBlocks₂₁ xC, htr_dot Z₁.toBlocks₂₁ xC, htr_dot Z₂.toBlocks₁₂ yC, htr_dot
      Z₂.toBlocks₁₂ yC, htr₁', htr₂']
    ring
  rw [← howeCocycle, mul_left_comm (Complex.exp (π * I * cOut)), ← Complex.exp_add,
    oscillatorKernel, ← hStarForm]
  exact congrArg (howeCocycle Z₁ Z₂ * Complex.exp ·) (by ring)
/-- One-dimensional scalar oscillator Gaussian kernel $\exp(\pi i z x^2)$ on $\mathbb{R}$. -/
noncomputable def scalarKernel (z : ℂ) (x : ℝ) : ℂ := Complex.exp (π * I * z * (x : ℂ) ^ 2)
/-- One-dimensional scalar Gaussian kernel convolution with harmonic parallel-sum law. -/
theorem integral_scalarKernel_mul {z₁ z₂ : ℂ} (him : 0 < (z₁ + z₂).im) (x y : ℝ) : ((π : ℂ) / -(π *
    I * (z₁ + z₂))) ^ (1 / 2 : ℂ) ≠ 0 ∧ (∫ u : ℝ, scalarKernel z₁ (x - u) * scalarKernel z₂ (u - y))
    = ((π : ℂ) / -(π * I * (z₁ + z₂))) ^ (1 / 2 : ℂ) * scalarKernel (z₁ * z₂ / (z₁ + z₂)) (x - y) :=
    by
  set b : ℂ := π * I * (z₁ + z₂)
  have hb_re : b.re < 0 := by
    have hcalc : b.re = -π * (z₁ + z₂).im := by
      simp only [b, mul_assoc, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    nlinarith [pi_pos, him, hcalc]
  have hz_ne : z₁ + z₂ ≠ 0 := fun h0 => lt_irrefl (0 : ℝ) (by rwa [h0, zero_im] at him)
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hpref_ne : ((π : ℂ) / -b) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [cpow_def_of_ne_zero (div_ne_zero hpi (fun h0 => lt_irrefl (0 : ℝ)
      (by rwa [neg_eq_zero.mp h0, zero_re] at hb_re)))]
    exact Complex.exp_ne_zero _
  refine ⟨hpref_ne, ?_⟩
  have hexp (u : ℝ) : scalarKernel z₁ (x - u) * scalarKernel z₂ (u - y) = Complex.exp (b * (u : ℂ) ^
    2 + (-2 * π * I * (z₁ * x + z₂ * y)) * (u : ℂ) + π * I * (z₁ * (x : ℂ) ^ 2 + z₂ * (y : ℂ) ^ 2))
    := by
    rw [scalarKernel, scalarKernel, ← Complex.exp_add]
    push_cast
    dsimp only [b]
    exact congrArg Complex.exp (by ring)
  simp_rw [hexp]
  rw [integral_cexp_quadratic hb_re]
  refine congrArg (((π : ℂ) / -b) ^ (1 / 2 : ℂ) * ·) ?_
  rw [scalarKernel]
  push_cast
  dsimp only [b]
  refine congrArg Complex.exp ?_
  field_simp [hpi, I_ne_zero, hz_ne]
  ring
/-- Uniqueness of the symmetric complex matrix parameterizing an oscillator Gaussian kernel. -/
theorem eq_of_oscillatorKernel_eq {N : ℕ} {W₁ W₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hW₁ :
    W₁.IsSymm) (hW₂ : W₂.IsSymm) (hK : ∀ x y : Fin N → ℝ, oscillatorKernel W₁ x y = oscillatorKernel
    W₂ x y) : W₁ = W₂ := by
  have hquad (x y : Fin N → ℝ) : quadPairForm W₁ x y = quadPairForm W₂ x y := by
    have hsc (W : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (t : ℝ) : oscillatorKernel W (t • x) (t
      • y) = Complex.exp ((π * I * quadPairForm W x y) * (t : ℂ) ^ 2) := by
      rw [oscillatorKernel, quadPairForm, show realToComplex (Sum.elim (t • x) (t • y)) = (t : ℂ) •
        realToComplex (Sum.elim x y) from funext fun k => Sum.casesOn k (fun _ =>
        by simp [realToComplex]) (fun _ => by simp [realToComplex]), mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, ← quadPairForm]
      exact congrArg Complex.exp (by ring)
    have hfeq : (fun t : ℝ => Complex.exp ((π * I * quadPairForm W₁ x y) * (t : ℂ) ^ 2)) = fun t : ℝ
      => Complex.exp ((π * I * quadPairForm W₂ x y) * (t : ℂ) ^ 2) := funext fun t =>
      by rw [← hsc W₁ t, ← hsc W₂ t, hK]
    have hd (q : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((π * I * q) * (t : ℂ) ^ 2)) (Complex.exp
      (π * I * q) * ((π * I * q) * 2)) 1 := by
      simpa using (((ofRealCLM.hasDerivAt (x := (1 : ℝ))).pow 2).const_mul (π * I * q)).cexp
    have heq := (hfeq ▸ hd (quadPairForm W₁ x y)).unique (hd (quadPairForm W₂ x y))
    rw [← oscillatorKernel, ← oscillatorKernel, hK x y] at heq
    exact mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.mpr pi_ne_zero) I_ne_zero)
      (mul_right_cancel₀ two_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) heq))
  have hvec (w : (Fin N ⊕ Fin N) → ℝ) : realToComplex w ⬝ᵥ (W₁ *ᵥ realToComplex w) = realToComplex w
    ⬝ᵥ (W₂ *ᵥ realToComplex w) := by
    simpa [quadPairForm, show Sum.elim (fun i => w (Sum.inl i)) (fun j => w (Sum.inr j)) = w from
      funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl)] using hquad (fun i => w (Sum.inl
      i)) (fun j => w (Sum.inr j))
  have hsingle (W : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (a b : Fin N ⊕ Fin N) : realToComplex
    (Pi.single a 1) ⬝ᵥ (W *ᵥ realToComplex (Pi.single b 1)) = W a b := by
    have hs (c : Fin N ⊕ Fin N) : realToComplex (Pi.single c (1 : ℝ)) = Pi.single c (1 : ℂ) :=
      funext fun k => by simp [realToComplex, Pi.single_apply, apply_ite ofReal]
    simp [hs a, hs b, mulVec_single]
  ext a b
  have hsumAB := hvec (Pi.single a 1 + Pi.single b 1)
  rw [show realToComplex (Pi.single a (1 : ℝ) + Pi.single b 1) = realToComplex (Pi.single a 1) +
    realToComplex (Pi.single b 1) from funext fun _ => by simp [realToComplex]] at hsumAB
  simp only [mulVec_add, add_dotProduct, dotProduct_add, hsingle] at hsumAB
  rw [hW₁.apply a b, hW₂.apply a b, show W₁ a a = W₂ a a
    by simpa [hsingle] using hvec (Pi.single a 1),
    show W₁ b b = W₂ b b by simpa [hsingle] using hvec (Pi.single b 1)] at hsumAB
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hsumAB)
/-- Projective associativity of $\mathcal{H}^0$ and the metaplectic 2-cocycle law. -/
theorem howeStar_assoc_and_cocycle {N : ℕ} {Z₁ Z₂ Z₃ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hZ₁ : IsSiegelUpper Z₁) (hZ₂ : IsSiegelUpper Z₂) (hZ₃ : IsSiegelUpper Z₃) : howeCocycle Z₁ Z₂ *
    howeCocycle (howeStar Z₁ Z₂) Z₃ = howeCocycle Z₂ Z₃ * howeCocycle Z₁ (howeStar Z₂ Z₃) ∧ howeStar
    (howeStar Z₁ Z₂) Z₃ = howeStar Z₁ (howeStar Z₂ Z₃) := by
  obtain ⟨hPiv12, _, hS12⟩ := isSiegelUpper_howeStar hZ₁ hZ₂
  obtain ⟨hPiv23, _, hS23⟩ := isSiegelUpper_howeStar hZ₂ hZ₃
  obtain ⟨hPiv12_3, _, hS12_3⟩ := isSiegelUpper_howeStar hS12 hZ₃
  obtain ⟨hPiv1_23, _, hS1_23⟩ := isSiegelUpper_howeStar hZ₁ hS23
  let K := @oscillatorKernel (Fin N) _
  have hTriple (x y : Fin N → ℝ) : (howeCocycle Z₁ Z₂ * howeCocycle (howeStar Z₁ Z₂) Z₃) * K
    (howeStar (howeStar Z₁ Z₂) Z₃) x y = (howeCocycle Z₂ Z₃ * howeCocycle Z₁ (howeStar Z₂ Z₃)) * K
    (howeStar Z₁ (howeStar Z₂ Z₃)) x y := by
    let F : (Fin N → ℝ) × (Fin N → ℝ) → ℂ := fun p => K Z₁ x p.1 * K Z₂ p.1 p.2 * K Z₃ p.2 y
    have hF_cont : Continuous F := (((continuous_oscillatorKernel Z₁).comp (continuous_const.prodMk
      continuous_fst)).mul (continuous_oscillatorKernel Z₂)).mul ((continuous_oscillatorKernel
      Z₃).comp (continuous_snd.prodMk continuous_const))
    have hF_int : Integrable F (volume.prod volume) := by
      cases N with
      | zero => exact hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      | succ n =>
        have hneSum : Nonempty (Fin (n + 1) ⊕ Fin (n + 1)) := ⟨Sum.inl 0⟩
        obtain ⟨hc₁, hle₁⟩ := spectralFloor_pos_and_le hZ₁.2
        obtain ⟨hc₃, hle₃⟩ := spectralFloor_pos_and_le hZ₃.2
        refine ((integrable_real_gaussian_vec (α := Fin (n + 1)) (mul_pos pi_pos hc₁)).mul_prod
          (integrable_real_gaussian_vec (α := Fin (n + 1)) (mul_pos pi_pos hc₃))).mono'
          hF_cont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
        dsimp only [F]
        rw [norm_mul, norm_mul]
        have hx_nn : 0 ≤ (π * spectralFloor hZ₁.2) * (x ⬝ᵥ x) := mul_nonneg (mul_pos pi_pos hc₁).le
          (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
        have hy_nn : 0 ≤ (π * spectralFloor hZ₃.2) * (y ⬝ᵥ y) := mul_nonneg (mul_pos pi_pos hc₃).le
          (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
        have hb2 : ‖K Z₂ p.1 p.2‖ ≤ 1 := (norm_oscillatorKernel Z₂ p.1 p.2) ▸
          Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ Sum.elim p.1 p.2 ⬝ᵥ (siegelImag Z₂ *ᵥ Sum.elim p.1 p.2) := by
              simpa using hZ₂.2.posSemidef.dotProduct_mulVec_nonneg _
            nlinarith [pi_pos])
        simpa only [mul_one] using mul_le_mul (mul_le_mul ((norm_oscillatorKernel_le _ hle₁ x
          p.1).trans (Real.exp_le_exp.mpr (by linarith))) hb2 (norm_nonneg _) (Real.exp_nonneg _))
          ((norm_oscillatorKernel_le _ hle₃ p.2 y).trans (Real.exp_le_exp.mpr (by linarith)))
          (norm_nonneg _) (mul_nonneg (Real.exp_nonneg _) zero_le_one)
    exact (show (∫ p, F p ∂volume.prod volume) = _ by
        rw [integral_prod_symm _ hF_int]
        simp_rw [show ∀ v, (∫ u, F (u, v)) = howeCocycle Z₁ Z₂ * (K (howeStar Z₁ Z₂) x v * K Z₃ v y)
          from fun v => by
            dsimp only [F, K]
            rw [integral_mul_const, (integral_oscillatorKernel_mul hZ₁.1 hZ₂.1 hPiv12 x v).2.2,
              mul_assoc]]
        rw [integral_const_mul, (integral_oscillatorKernel_mul hS12.1 hZ₃.1 hPiv12_3 x y).2.2,
          mul_assoc]).symm.trans (by
        rw [integral_prod _ hF_int]
        simp_rw [show ∀ u, (∫ v, F (u, v)) = howeCocycle Z₂ Z₃ * (K Z₁ x u * K (howeStar Z₂ Z₃) u y)
          from fun u => by
            dsimp only [F, K]
            simp_rw [mul_assoc]
            rw [integral_const_mul, (integral_oscillatorKernel_mul hZ₂.1 hZ₃.1 hPiv23 u y).2.2]
            ring]
        rw [integral_const_mul, (integral_oscillatorKernel_mul hZ₁.1 hS23.1 hPiv1_23 x y).2.2,
          mul_assoc])
  have hCocycle : howeCocycle Z₁ Z₂ * howeCocycle (howeStar Z₁ Z₂) Z₃ = howeCocycle Z₂ Z₃ *
    howeCocycle Z₁ (howeStar Z₂ Z₃) := by
    simpa only [K, oscillatorKernel_zero_zero, mul_one] using hTriple 0 0
  exact ⟨hCocycle, eq_of_oscillatorKernel_eq hS12_3.1 hS1_23.1 fun x y => mul_left_cancel₀
    (mul_ne_zero (integral_oscillatorKernel_mul hZ₁.1 hZ₂.1 hPiv12 0 0).1
    (integral_oscillatorKernel_mul hS12.1 hZ₃.1 hPiv12_3 0 0).1) (hCocycle.symm ▸ hTriple x y)⟩
/-- Block-diagonal congruence action of a group $G$ on $\mathrm{Mat}_{2N}(\mathbb{C})$. -/
def siegelAct {G : Type*} [Group G] {N : ℕ} (ρ : G →* (Matrix (Fin N) (Fin N) ℝ)ˣ) (g : G) (Z :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
    fromBlocks ((Units.val (ρ g)).map ofReal) 0 0 ((Units.val (ρ g)).map ofReal) * Z * fromBlocks
    ((Units.val (ρ g)).map ofReal)ᵀ 0 0 ((Units.val (ρ g)).map ofReal)ᵀ
/-- Group action law and orthogonal equivariance of Howe's star product under `siegelAct`. -/
theorem siegelAct_mul_and_howeStar {G : Type*} [Group G] {N : ℕ} (ρ : G →* (Matrix (Fin N) (Fin N)
    ℝ)ˣ) (g₁ g₂ : G) (Z₁ Z₂ : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (horth : (Units.val (ρ g₁))ᵀ
    * Units.val (ρ g₁) = 1) : siegelAct ρ 1 Z₁ = Z₁ ∧ siegelAct ρ (g₁ * g₂) Z₁ = siegelAct ρ g₁
    (siegelAct ρ g₂ Z₁) ∧ howeStar (siegelAct ρ g₁ Z₁) (siegelAct ρ g₁ Z₂) = siegelAct ρ g₁
    (howeStar Z₁ Z₂) := by
  have hmap1 : ((1 : Matrix (Fin N) (Fin N) ℝ).map ofReal) = 1 := Matrix.ext fun i j => (eq_or_ne i
    j).elim (fun h => h ▸ by simp) (fun h => by simp [h])
  have hmap_mul (A B : Matrix (Fin N) (Fin N) ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal
    := Matrix.ext fun i j => by simp [Matrix.mul_apply]
  refine ⟨by simp [siegelAct, map_one, hmap1, fromBlocks_one], ?_, ?_⟩
  · let U₁ := (Units.val (ρ g₁)).map ofReal
    let U₂ := (Units.val (ρ g₂)).map ofReal
    rw [siegelAct, map_mul, Units.val_mul, hmap_mul, transpose_mul, show fromBlocks (U₁ * U₂) 0 0
      (U₁ * U₂) = fromBlocks U₁ 0 0 U₁ * fromBlocks U₂ 0 0 U₂ by simp [fromBlocks_multiply],
      show fromBlocks (U₂ᵀ * U₁ᵀ) 0 0 (U₂ᵀ * U₁ᵀ) = fromBlocks U₂ᵀ 0 0 U₂ᵀ * fromBlocks U₁ᵀ 0 0 U₁ᵀ
        by
        simp [fromBlocks_multiply]]
    simp only [siegelAct, U₁, U₂, Matrix.mul_assoc]
  · set U : Matrix (Fin N) (Fin N) ℂ := (Units.val (ρ g₁)).map ofReal
    have hUtU : Uᵀ * U = 1 := by
      rw [show Uᵀ = ((Units.val (ρ g₁))ᵀ).map ofReal from Matrix.ext fun _ _ => by simp [U],
        ← hmap_mul, horth, hmap1]
    have hBlocks (Z : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) : siegelAct ρ g₁ Z = fromBlocks (U *
      Z.toBlocks₁₁ * Uᵀ) (U * Z.toBlocks₁₂ * Uᵀ) (U * Z.toBlocks₂₁ * Uᵀ) (U * Z.toBlocks₂₂ * Uᵀ) :=
      by
      rw [siegelAct]
      conv_lhs => rw [← fromBlocks_toBlocks Z]
      simp [U, fromBlocks_multiply]
    have hPivInv : (howePivot (siegelAct ρ g₁ Z₁) (siegelAct ρ g₁ Z₂))⁻¹ = U * (howePivot Z₁ Z₂)⁻¹ *
      Uᵀ := by
      rw [howePivot, hBlocks Z₁, hBlocks Z₂, toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₁, ←
        Matrix.add_mul, ← Matrix.mul_add, ← howePivot, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
        inv_eq_right_inv (mul_eq_one_comm.mpr hUtU), inv_eq_right_inv hUtU, Matrix.mul_assoc]
    rw [howeStar, hPivInv, hBlocks Z₁, hBlocks Z₂, hBlocks (howeStar Z₁ Z₂)]
    simp only [howeStar, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂]
    have hCancel (A B : Matrix (Fin N) (Fin N) ℂ) : (U * A * Uᵀ) * (U * (howePivot Z₁ Z₂)⁻¹ * Uᵀ) *
      (U * B * Uᵀ) = U * (A * (howePivot Z₁ Z₂)⁻¹ * B) * Uᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, ← Matrix.mul_assoc Uᵀ U, hUtU,
        Matrix.one_mul]
    rw [hCancel, hCancel, hCancel, hCancel]
    exact Matrix.ext fun p q => Sum.casesOn p (fun _ => Sum.casesOn q (fun _ =>
      by simp [Matrix.mul_sub, Matrix.sub_mul]) (fun _ => by simp)) (fun _ => Sum.casesOn q (fun _
      => by simp) (fun _ => by simp [Matrix.mul_sub, Matrix.sub_mul]))
/-- Pure-data Siegel kernel carrier for dual-pair ranks $(m, r)$ and $2N \times 2N$ blocks. -/
structure SiegelDisk where
  /-- Orthogonal-type rank parameter $m$ of the reductive dual pair. -/
  mRank : ℕ
  /-- Symplectic-type rank parameter $r$ of the reductive dual pair. -/
  rRank : ℕ
  /-- Real symmetric block matrix $X$ of the Gaussian oscillator kernel. -/
  realBlock : Matrix (Fin (2 * mRank * rRank) ⊕ Fin (2 * mRank * rRank)) (Fin (2 * mRank * rRank) ⊕
    Fin (2 * mRank * rRank)) ℝ
  /-- Imaginary damping block matrix $Y$ of the Gaussian oscillator kernel. -/
  imagBlock : Matrix (Fin (2 * mRank * rRank) ⊕ Fin (2 * mRank * rRank)) (Fin (2 * mRank * rRank) ⊕
    Fin (2 * mRank * rRank)) ℝ
  /-- Uniform positive quadratic damping floor $c$ for the imaginary part. -/
  dampingFloor : ℝ
/-- Half-phase-space dimension $N = 2 m r$ of a `SiegelDisk`. -/
def SiegelDisk.halfDim (S : SiegelDisk) : ℕ := dualPairDim S.mRank S.rRank
/-- Assembled complex matrix $X + i Y$ of a `SiegelDisk`. -/
def SiegelDisk.siegelPoint (S : SiegelDisk) : Matrix (Fin (2 * S.mRank * S.rRank) ⊕ Fin (2 *
    S.mRank * S.rRank)) (Fin (2 * S.mRank * S.rRank) ⊕ Fin (2 * S.mRank * S.rRank)) ℂ := siegelMat
    S.realBlock S.imagBlock
/-- Cayley contraction matrix $C(X + i Y)$ attached to a `SiegelDisk`. -/
noncomputable def SiegelDisk.cayleyPoint (S : SiegelDisk) : Matrix (Fin (2 * S.mRank * S.rRank) ⊕
    Fin (2 * S.mRank * S.rRank)) (Fin (2 * S.mRank * S.rRank) ⊕ Fin (2 * S.mRank * S.rRank)) ℂ :=
    siegelCayley S.siegelPoint
/-- Strictly dissipative dual-pair Siegel kernel predicate on `SiegelDisk`. -/
def IsDissipativeKernel (S : SiegelDisk) : Prop := 1 ≤ S.mRank ∧ 2 ≤ S.rRank ∧ S.siegelPoint.IsSymm
    ∧ 0 < S.dampingFloor ∧ ∀ w : (Fin (2 * S.mRank * S.rRank) ⊕ Fin (2 * S.mRank * S.rRank)) → ℝ,
    S.dampingFloor * (w ⬝ᵥ w) ≤ w ⬝ᵥ (S.imagBlock *ᵥ w)
/-- Every dissipative `SiegelDisk` lies in $\mathfrak{S}_{2N}$ with $N \ge 4$. -/
theorem SiegelDisk.isSiegel_and_dims {S : SiegelDisk} (hS : IsDissipativeKernel S) : 4 ≤ S.halfDim
    ∧ S.realBlock.IsSymm ∧ S.imagBlock.PosDef ∧ IsSiegelUpper S.siegelPoint := by
  obtain ⟨hm, hr, hZsymm, hfloor, hcoerc⟩ := hS
  have hreSymm : S.realBlock.IsSymm := Matrix.ext fun i j => by
    simpa [SiegelDisk.siegelPoint, siegelMat] using congrArg Complex.re (congr_fun (congr_fun
      hZsymm i) j)
  have himPos : S.imagBlock.PosDef := PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => by
      simpa [SiegelDisk.siegelPoint, siegelMat] using congrArg Complex.im (hZsymm.apply i j))
    fun w hw => by
      obtain ⟨p, hp⟩ := Function.ne_iff.mp hw
      have hwnz : 0 < w ⬝ᵥ w := Finset.sum_pos' (fun q _ => mul_self_nonneg (w q)) ⟨p,
        Finset.mem_univ p, mul_self_pos.mpr hp⟩
      rw [star_trivial]
      nlinarith [hcoerc w]
  exact ⟨four_le_dualPairDim hm hr, hreSymm, himPos, (isSiegelUpper_siegelMat_iff S.realBlock
    S.imagBlock).mpr ⟨hreSymm, himPos⟩⟩
/-- Phase-space dimension, Cayley symmetry, and kernel decay for dissipative `SiegelDisk`. -/
theorem SiegelDisk.decay_and_cayley {S : SiegelDisk} (hS : IsDissipativeKernel S) : 8 ≤ 2 *
    S.halfDim ∧ 0 < S.dampingFloor ∧ (S.cayleyPoint).IsSymm ∧ ∀ x y : Fin (2 * S.mRank * S.rRank) →
    ℝ, ‖oscillatorKernel S.siegelPoint x y‖ ≤ Real.exp (-π * S.dampingFloor * ((x ⬝ᵥ x) + (y ⬝ᵥ y)))
    := by
  have hdim : 4 ≤ S.halfDim := (S.isSiegel_and_dims hS).1
  exact ⟨by omega, hS.2.2.2.1, siegelCayley_isSymm hS.2.2.1
    (isSiegelUpper_units_det (S.isSiegel_and_dims hS).2.2.2).2, fun x y => norm_oscillatorKernel_le
      S.dampingFloor (fun w => by simpa [SiegelDisk.siegelPoint] using hS.2.2.2.2 w) x y⟩
private theorem coercive_coupled_blocks {N : ℕ} {a b : Fin N → ℝ} {c : ℝ} (ha : ∀ i, c + 1 ≤ a i)
    (hb : ∀ i, c + 1 ≤ b i) (w : (Fin N ⊕ Fin N) → ℝ) : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ (fromBlocks (diagonal a)
    1 1 (diagonal b) *ᵥ w) := by
  let x : Fin N → ℝ := fun i => w (Sum.inl i)
  let y : Fin N → ℝ := fun i => w (Sum.inr i)
  rw [show w = Sum.elim x y from funext fun k => Sum.casesOn k (fun _ => rfl) (fun _ => rfl),
    fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, dotProduct, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Pi.add_apply, mulVec_diagonal, mul_add, Finset.mul_sum, ←
    Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [ha i, hb i, sq_nonneg (x i + y i), sq_nonneg (x i), sq_nonneg (y i)]
/-- Positive ground `SiegelDisk` at ranks $(m, r) = (1, 2)$ ($N = 4$) with coupled blocks. -/
noncomputable def siegelOneTwo : SiegelDisk where
  mRank := 1
  rRank := 2
  realBlock := fromBlocks (diagonal fun i : Fin 4 => (i.val : ℝ) - 1) 1 1 (diagonal fun j : Fin 4 =>
    -((j.val : ℝ) + 2))
  imagBlock := fromBlocks (diagonal fun i : Fin 4 => (i.val : ℝ) + 2) 1 1 (diagonal fun j : Fin 4 =>
    (j.val : ℝ) + 3)
  dampingFloor := 1 / 2
/-- Positive ground `SiegelDisk` at ranks $(m, r) = (2, 3)$ ($N = 12$) with coupled blocks. -/
noncomputable def siegelTwoThree : SiegelDisk where
  mRank := 2
  rRank := 3
  realBlock := fromBlocks (diagonal fun i : Fin 12 => 2 * (i.val : ℝ) - 3) 1 1 (diagonal fun j : Fin
    12 => -((j.val : ℝ) + 4))
  imagBlock := fromBlocks (diagonal fun i : Fin 12 => (i.val : ℝ) + 3) 1 1 (diagonal fun j : Fin 12
    => 2 * (j.val : ℝ) + 4)
  dampingFloor := 3 / 4
/-- Negative boundary-pole `SiegelDisk` with a single $-i$ mode at $(0, 0)$ ($N = 4$). -/
def siegelPoleOctet : SiegelDisk where
  mRank := 1
  rRank := 2
  realBlock := diagonal (Sum.elim (fun i : Fin 4 => if i = 0 then 0 else (i.val : ℝ) + 1) (fun j :
    Fin 4 => (j.val : ℝ) + 2))
  imagBlock := diagonal (Sum.elim (fun i : Fin 4 => if i = 0 then -1 else 1) (fun j : Fin 4 =>
    (j.val : ℝ) + 1))
  dampingFloor := -1
/-- Ground verification theorem for `siegelOneTwo` ($N = 4$). -/
theorem siegelOneTwo_ground : siegelOneTwo.halfDim = 4 ∧ IsDissipativeKernel siegelOneTwo ∧
    IsSiegelUpper siegelOneTwo.siegelPoint ∧ (siegelOneTwo.cayleyPoint).IsSymm := by
  have hD : IsDissipativeKernel siegelOneTwo := by
    dsimp only [IsDissipativeKernel, SiegelDisk.siegelPoint, siegelOneTwo]
    exact ⟨by decide, by decide, by simp [Matrix.IsSymm, fromBlocks_transpose], by norm_num,
      coercive_coupled_blocks (fun i => by linarith [show (0 : ℝ) ≤ i.val by positivity]) (fun j =>
        by linarith [show (0 : ℝ) ≤ j.val by positivity])⟩
  exact ⟨rfl, hD, (siegelOneTwo.isSiegel_and_dims hD).2.2.2, (siegelOneTwo.decay_and_cayley
    hD).2.2.1⟩
/-- Ground verification theorem for `siegelTwoThree` ($N = 12$). -/
theorem siegelTwoThree_ground : siegelTwoThree.halfDim = 12 ∧ IsDissipativeKernel siegelTwoThree ∧
    IsSiegelUpper siegelTwoThree.siegelPoint ∧ (siegelTwoThree.cayleyPoint).IsSymm := by
  have hD : IsDissipativeKernel siegelTwoThree := by
    dsimp only [IsDissipativeKernel, SiegelDisk.siegelPoint, siegelTwoThree]
    exact ⟨by decide, by decide, by simp [Matrix.IsSymm, fromBlocks_transpose], by norm_num,
      coercive_coupled_blocks (fun i => by linarith [show (0 : ℝ) ≤ i.val by positivity]) (fun j =>
        by linarith [show (0 : ℝ) ≤ j.val by positivity])⟩
  exact ⟨rfl, hD, (siegelTwoThree.isSiegel_and_dims hD).2.2.2, (siegelTwoThree.decay_and_cayley
    hD).2.2.1⟩
/-- Negative ground & Cayley-pole theorem for `siegelPoleOctet` ($\det(Z + i I) = 0$). -/
theorem siegelPoleOctet_pole_and_neg : ¬ IsDissipativeKernel siegelPoleOctet ∧
    (siegelPoleOctet.siegelPoint + I • 1).det = 0 ∧ ¬ IsUnit (siegelPoleOctet.siegelPoint + I •
    1).det ∧ ¬ IsSiegelUpper siegelPoleOctet.siegelPoint := by
  let dR : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun i : Fin 4 => if i = 0 then 0 else (i.val : ℝ) + 1)
    (fun j : Fin 4 => (j.val : ℝ) + 2)
  let dI : Fin 4 ⊕ Fin 4 → ℝ := Sum.elim (fun i : Fin 4 => if i = 0 then -1 else 1) (fun j : Fin 4
    => (j.val : ℝ) + 1)
  have hdet0 : (siegelPoleOctet.siegelPoint + I • 1).det = 0 := by
    change (siegelMat (diagonal dR) (diagonal dI) + I • 1).det = 0
    rw [show siegelMat (diagonal dR) (diagonal dI) + I • 1 = diagonal (fun k : Fin 4 ⊕ Fin 4 => (dR
      k : ℂ) + I * (dI k : ℂ) + I) from Matrix.ext fun p q => (eq_or_ne p q).elim (fun h => h ▸
      by simp [siegelMat]) (fun h => by simp [siegelMat, h]), det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl (0 : Fin 4))) (by simp [dR, dI])
  exact ⟨fun hD => by linarith [show (0 : ℝ) < -1 from hD.2.2.2.1], hdet0,
    fun hu => hu.ne_zero hdet0, fun hS => (isSiegelUpper_units_det hS).2.ne_zero hdet0⟩
/-- Pure-data Bargmann--Howe contraction carrier for ranks $(m, r)$, rates, phases, coupling. -/
structure BargmannTube where
  /-- Orthogonal-type rank parameter $m$ of the Bargmann contraction space. -/
  mRank : ℕ
  /-- Symplectic-type rank parameter $r$ of the Bargmann contraction space. -/
  rRank : ℕ
  /-- Per-mode Bargmann contraction modulus profile $\rho_j$ on $\mathrm{Fin}(2mr)$. -/
  modeRate : Fin (2 * mRank * rRank) → ℝ
  /-- Per-mode Bargmann harmonic phase angle profile $\theta_j$ on $\mathrm{Fin}(2mr)$. -/
  phaseAngle : Fin (2 * mRank * rRank) → ℝ
  /-- Invertible complex similarity matrix $P$ coupling the Bargmann modes. -/
  couplingMat : Matrix (Fin (2 * mRank * rRank)) (Fin (2 * mRank * rRank)) ℂ
/-- Similarity-coupled Bargmann contraction matrix of a `BargmannTube`. -/
noncomputable def BargmannTube.operatorMat (B : BargmannTube) : Matrix (Fin (2 * B.mRank *
    B.rRank)) (Fin (2 * B.mRank * B.rRank)) ℂ := coupledBargmann B.couplingMat B.modeRate
    B.phaseAngle
/-- Multi-mode trace-class nuclear norm bound $\prod_j (1 - \rho_j)^{-1}$. -/
noncomputable def BargmannTube.nuclearBound (B : BargmannTube) : ℝ := ∏ j : Fin (2 * B.mRank *
    B.rRank), (1 - B.modeRate j)⁻¹
/-- Strict multi-mode Bargmann contraction predicate on `BargmannTube`. -/
def IsStrictBargmann (B : BargmannTube) : Prop := 1 ≤ B.mRank ∧ 2 ≤ B.rRank ∧ (∀ j, 0 < B.modeRate
    j) ∧ (∀ j, B.modeRate j < 1) ∧ IsUnit B.couplingMat.det
/-- Trace-class nuclearity and determinant-trace formula for strict `BargmannTube`. -/
theorem BargmannTube.trace_and_det {B : BargmannTube} (hB : IsStrictBargmann B) : 4 ≤ dualPairDim
    B.mRank B.rRank ∧ Summable (fun k => ‖modeEigenval B.modeRate B.phaseAngle k‖) ∧ ‖∑' k,
    modeEigenval B.modeRate B.phaseAngle k‖ ≤ B.nuclearBound ∧ ((1 - B.operatorMat).det)⁻¹ = ∑' k,
    modeEigenval B.modeRate B.phaseAngle k := by
  obtain ⟨hsum, hbound, _, hdet⟩ := bargmann_nuclear_trace_and_det hB.2.2.1 hB.2.2.2.1 B.phaseAngle
    hB.2.2.2.2
  exact ⟨four_le_dualPairDim hB.1 hB.2.1, hsum, hbound, hdet⟩
private theorem one_lt_prod_fin : ∀ {n : ℕ}, 0 < n → ∀ f : Fin n → ℝ, (∀ j, 1 < f j) → 1 < ∏ j, f j
  | 1, _, f, hf => by simpa [Fin.prod_univ_one] using hf 0
  | n + 2, _, f, hf => by
    rw [Fin.prod_univ_succ]
    nlinarith [hf 0, one_lt_prod_fin (Nat.succ_pos n) (fun j => f j.succ) fun j => hf j.succ]
/-- Phase-space dimension, strict excess $1 < \text{nuclearBound}$, and resolvent invertibility. -/
theorem BargmannTube.resolvent_pos {B : BargmannTube} (hB : IsStrictBargmann B) : 8 ≤ 2 *
    dualPairDim B.mRank B.rRank ∧ 1 < B.nuclearBound ∧ IsUnit B.couplingMat.det ∧ IsUnit (1 -
    B.operatorMat).det := by
  obtain ⟨hm, hr, hpos, hlt, hdetU⟩ := hB
  have hdim : 4 ≤ dualPairDim B.mRank B.rRank := four_le_dualPairDim hm hr
  exact ⟨by omega, one_lt_prod_fin (by linarith [dualPairDim_eq B.mRank B.rRank]) _ fun j =>
      one_lt_inv_iff₀.mpr ⟨sub_pos.mpr (hlt j), by linarith [hpos j]⟩, hdetU,
        (bargmann_nuclear_trace_and_det hpos hlt B.phaseAngle hdetU).2.2.1⟩
private theorem isUnit_det_unitriangular {N : ℕ} (c : Fin N → Fin N → ℂ) : IsUnit (Matrix.of fun i j
    : Fin N => if i = j then 1 else if i < j then c i j else 0).det := by
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => if i = j then 1 else if i < j then c i j
    else 0
  have htri : M.BlockTriangular id := fun i j hji => (eq_or_ne i j).elim (fun h1 => absurd h1
    (ne_of_gt hji)) fun h1 => (lt_or_ge i j).elim (fun h2 => absurd h2 (not_lt_of_gt hji)) fun h2 =>
    by simp [M, h1, not_lt.mpr h2]
  have hdet : M.det = 1 := (det_of_isUpperTriangular htri).trans (Finset.prod_eq_one fun i _ =>
    by simp [M])
  exact (hdet ▸ isUnit_one : IsUnit M.det)
/-- Positive ground `BargmannTube` at ranks $(m, r) = (1, 2)$ ($N = 4$). -/
noncomputable def bargmannOneTwo : BargmannTube where
  mRank := 1
  rRank := 2
  modeRate := fun j => ((j.val : ℝ) + 1) / ((j.val : ℝ) + 3)
  phaseAngle := fun j => ((j.val : ℝ) + 2) / 7
  couplingMat := Matrix.of fun i j => if i = j then 1 else if i < j then ((i.val : ℂ) + 1 + I *
    ((j.val : ℂ) + 1)) else 0
/-- Positive ground `BargmannTube` at ranks $(m, r) = (2, 3)$ ($N = 12$). -/
noncomputable def bargmannTwoThree : BargmannTube where
  mRank := 2
  rRank := 3
  modeRate := fun j => ((j.val : ℝ) + 2) / ((j.val : ℝ) + 5)
  phaseAngle := fun j => ((j.val : ℝ) + 3) / 11
  couplingMat := Matrix.of fun i j => if i = j then 1 else if i < j then (2 * (i.val : ℂ) + 1 - I *
    ((j.val : ℂ) + 2)) else 0
/-- Negative critical `BargmannTube` ($N = 4$) with critical mode $\rho_0 = 1$. -/
noncomputable def bargmannCritical : BargmannTube where
  mRank := 1
  rRank := 2
  modeRate := fun j => 1 + (j.val : ℝ) / 4
  phaseAngle := fun j => ((j.val : ℝ) + 1) / 5
  couplingMat := Matrix.of fun i j => if i = j then 1 else if i < j then ((i.val : ℂ) + 2 + I *
    ((j.val : ℂ) + 1)) else 0
/-- Ground verification theorem for `bargmannOneTwo` ($N = 4$). -/
theorem bargmannOneTwo_ground : ((1 - bargmannOneTwo.operatorMat).det)⁻¹ =
    (∑' k, modeEigenval bargmannOneTwo.modeRate bargmannOneTwo.phaseAngle k) ∧
    IsStrictBargmann bargmannOneTwo ∧ 1 < bargmannOneTwo.nuclearBound ∧
    IsUnit (1 - bargmannOneTwo.operatorMat).det := by
  have hB : IsStrictBargmann bargmannOneTwo :=
    ⟨by decide, by decide, fun j => div_pos (by positivity) (by positivity),
      fun j => (div_lt_one (by positivity)).mpr (by linarith), isUnit_det_unitriangular _⟩
  exact ⟨(bargmannOneTwo.trace_and_det hB).2.2.2, hB, (bargmannOneTwo.resolvent_pos hB).2.1,
    (bargmannOneTwo.resolvent_pos hB).2.2.2⟩
/-- Ground verification theorem for `bargmannTwoThree` ($N = 12$). -/
theorem bargmannTwoThree_ground : ((1 - bargmannTwoThree.operatorMat).det)⁻¹ =
    (∑' k, modeEigenval bargmannTwoThree.modeRate bargmannTwoThree.phaseAngle k) ∧
    IsStrictBargmann bargmannTwoThree ∧ 1 < bargmannTwoThree.nuclearBound ∧
    IsUnit (1 - bargmannTwoThree.operatorMat).det := by
  have hB : IsStrictBargmann bargmannTwoThree :=
    ⟨by decide, by decide, fun j => div_pos (by positivity) (by positivity),
      fun j => (div_lt_one (by positivity)).mpr (by linarith), isUnit_det_unitriangular _⟩
  exact ⟨(bargmannTwoThree.trace_and_det hB).2.2.2, hB, (bargmannTwoThree.resolvent_pos hB).2.1,
    (bargmannTwoThree.resolvent_pos hB).2.2.2⟩
/-- Negative ground theorem for `bargmannCritical`: mode $\rho_0 = 1$ causes divergence. -/
theorem bargmannCritical_diverges : ¬ IsStrictBargmann bargmannCritical ∧ ¬ Summable (fun k =>
    ‖modeEigenval bargmannCritical.modeRate bargmannCritical.phaseAngle k‖) := by
  refine ⟨fun hB => by simpa [bargmannCritical] using hB.2.2.2.1 (0 : Fin 4), fun hsum => ?_⟩
  let emb : ℕ → (Fin 4 → ℕ) := fun m => Pi.single (0 : Fin 4) m
  have hval (m : ℕ) : ‖modeEigenval bargmannCritical.modeRate bargmannCritical.phaseAngle (emb m)‖ =
    1 := by
    let rC : Fin 4 → ℝ := fun j => 1 + (j.val : ℝ) / 4
    change ‖modeEigenval rC (fun j => ((j.val : ℝ) + 1) / 5) (emb m)‖ = 1
    rw [norm_modeEigenval (fun j => add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _)
      (by norm_num))), modeWeight]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = 0
    · subst hj
      simp [emb]
    · simp [emb, hj]
  have hsub : Summable (fun m : ℕ => ‖modeEigenval bargmannCritical.modeRate
    bargmannCritical.phaseAngle (emb m)‖) := hsum.comp_injective fun a b hab =>
    by simpa [emb] using congr_fun hab (0 : Fin 4)
  have htend := hsub.tendsto_atTop_zero
  simp_rw [hval] at htend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds htend)
/-- Sharpness 1: `scalarKernel z` is integrable on $\mathbb{R}$ iff $\mathrm{Im}(z) > 0$. -/
theorem integrable_scalarKernel_iff (z : ℂ) : (z.im ≤ 0 → ¬ Integrable (scalarKernel z) volume) ∧
    (Integrable (scalarKernel z) volume ↔ 0 < z.im) := by
  have hcont : Continuous (scalarKernel z) := by
    unfold scalarKernel
    fun_prop
  have hiff : Integrable (scalarKernel z) volume ↔ 0 < z.im := by
    rw [← integrable_norm_iff hcont.aestronglyMeasurable, show (fun x : ℝ => ‖scalarKernel z x‖) =
      fun x : ℝ => Real.exp (-(π * z.im) * x ^ 2) from funext fun x => (norm_exp _).trans (congrArg
      Real.exp (by simp [sq, mul_assoc, mul_re, mul_im])), integrable_exp_neg_mul_sq_iff]
    exact ⟨fun h => pos_of_mul_pos_right h pi_pos.le, mul_pos pi_pos⟩
  exact ⟨fun hz hint => not_lt_of_ge hz (hiff.mp hint), hiff⟩
/-- Sharpness 2: On the real symmetric boundary $\mathrm{Im}(Z) = 0$, $C(X)$ is unitary. -/
theorem siegelCayley_boundary_unitary {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℝ} (hX
    : X.IsSymm) : IsUnit (siegelMat X 0 + I • (1 : Matrix n n ℂ)).det ∧ siegelCayley (siegelMat X 0)
    ∈ Matrix.unitaryGroup n ℂ ∧ ∀ v : n → ℂ, ‖WithLp.toLp 2 (siegelCayley (siegelMat X 0) *ᵥ v)‖ =
    ‖WithLp.toLp 2 v‖ ∧ ¬ (‖WithLp.toLp 2 (siegelCayley (siegelMat X 0) *ᵥ v)‖ < ‖WithLp.toLp 2 v‖)
    := by
  have hZsymm : (siegelMat X 0).IsSymm := by simp [Matrix.IsSymm, hX.eq]
  have hdet : IsUnit (siegelMat X 0 + I • (1 : Matrix n n ℂ)).det := isUnit_det_add_I_of_posSemidef
    hZsymm ((siegelImag_siegelMat X 0).symm ▸ PosSemidef.zero)
  have hdef := cayleyDefect_eq hZsymm hdet
  rw [siegelImag_siegelMat X 0, show ((0 : Matrix n n ℝ).map ofReal) = 0 from Matrix.ext fun _ _ =>
    by simp,
    Matrix.mul_zero, Matrix.zero_mul, smul_zero] at hdef
  have hCtC : (siegelCayley (siegelMat X 0))ᴴ * siegelCayley (siegelMat X 0) = 1 := (sub_eq_zero.mp
    hdef).symm
  refine ⟨hdet, mem_unitaryGroup_iff'.mpr hCtC, fun v => ?_⟩
  have heq : ‖WithLp.toLp 2 (siegelCayley (siegelMat X 0) *ᵥ v)‖ = ‖WithLp.toLp 2 v‖ := (sq_eq_sq₀
    (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [euclidean_norm_sq_eq, euclidean_norm_sq_eq, dotProduct_mulVec, star_mulVec, vecMul_vecMul,
        hCtC, vecMul_one])
  exact ⟨heq, heq ▸ lt_irrefl _⟩
/-- Left symmetric boundary $4 \times 4$ block matrix with interior block $2 I_2$. -/
def leftPivotMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks 1 1 1 2
/-- Right symmetric boundary $4 \times 4$ block matrix with interior block $-2 I_2$. -/
def rightPivotMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks (-2) 1 1 3
/-- Symmetry of the boundary block matrices `leftPivotMat` and `rightPivotMat`. -/
theorem pivotMats_isSymm : leftPivotMat.IsSymm ∧ rightPivotMat.IsSymm :=
    ⟨by simp [leftPivotMat, Matrix.IsSymm, fromBlocks_transpose],
   by simp [rightPivotMat, Matrix.IsSymm, fromBlocks_transpose]⟩
/-- Sharpness 3: Degenerate pivot $Z_{1,22} + Z_{2,11} = 0$ destroys kernel integrability. -/
theorem degeneratePivot_nonintegrable : howePivot leftPivotMat rightPivotMat = 0 ∧ ¬ IsUnit
    (howePivot leftPivotMat rightPivotMat).det ∧ ¬ Integrable (fun u : Fin 2 → ℝ => oscillatorKernel
    leftPivotMat 0 u * oscillatorKernel rightPivotMat u 0) volume := by
  have hpiv : howePivot leftPivotMat rightPivotMat = 0 := by
    simp [howePivot, leftPivotMat, rightPivotMat]
  refine ⟨hpiv, fun hu => hu.ne_zero (by simp [hpiv]), fun hint => ?_⟩
  let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.piFinTwo (fun _ => ℝ)).symm
  obtain ⟨t₀, ht₀⟩ := (((volume_preserving_piFinTwo fun _ => ℝ).symm.integrable_comp_emb
    e2.measurableEmbedding).mpr hint).prod_right_ae.exists
  have hnorm := ht₀.norm
  dsimp only [Function.comp_def] at hnorm
  rw [show (fun s : ℝ => ‖oscillatorKernel leftPivotMat 0 (e2 (t₀, s)) * oscillatorKernel
    rightPivotMat (e2 (t₀, s)) 0‖) = fun s : ℝ => Real.exp (-(0 : ℝ) * s ^ 2) from funext fun s =>
    by
    rw [oscillatorKernel, oscillatorKernel, ← Complex.exp_add]
    have hq : quadPairForm leftPivotMat 0 (e2 (t₀, s)) + quadPairForm rightPivotMat (e2 (t₀, s)) 0 =
      0 := by
      simp [leftPivotMat, rightPivotMat, quadPairForm, realToComplex, dotProduct, mulVec,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
      ring
    simp [← mul_add, hq], integrable_exp_neg_mul_sq_iff] at hnorm
  exact lt_irrefl (0 : ℝ) hnorm
end RepresentationTheory.RealReductive.OscillatorSemigroupKernel

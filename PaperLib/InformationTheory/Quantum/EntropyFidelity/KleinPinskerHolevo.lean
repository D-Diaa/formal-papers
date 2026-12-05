module
public import PaperLib.Analysis.Matrix.SchattenNorm
public import PaperLib.Combinatorics.SpectralGraph.QuantumColoring.Pinching
public import PaperLib.InformationTheory.QuantumEntropy.Holevo
public import PaperLib.InformationTheory.QuantumEntropy.ProjectiveSteering
import PaperLib.InformationTheory.KullbackLeibler.RefinedPinsker
import PaperLib.InformationTheory.QuantumEntropy.Bipartite
import PaperLib.InformationTheory.QuantumEntropy.QuantumChannel
import PaperLib.LinearAlgebra.TraceNorm.DaySo
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum
/-!
# Klein's Trace Inequality, Quantum Pinsker, Projective Pinching, Holevo, and Fuchs–van de Graaf
Finite-dimensional quantum entropy, divergence, pinching, and fidelity inequalities on
`Matrix m m 𝕜` (`[RCLike 𝕜]`) for `Matrix.IsDensityMatrix`, under standard Lean axioms.
Main declarations: `quantumTraceDist`, `uhlmannRootFidelity`, `uhlmannFidelity`,
`klein_trace_inequality`, `klein_trace_inequality_eq_zero_iff`, `gibbs_inequality`,
`IsProjectiveMeasurement`, `pinchingMap`, `relativeEntropy_pinchingMap_le`,
`relativeEntropy_pinchingMap_eq_sub`, `vonNeumannEntropy_le_pinchingMap`,
`quantumRelEntropy_kleinPinsker`, `vonNeumannEntropy_kronecker`, `vonNeumannEntropy_subadditivity`,
`arakiLieb_triangle`, `holevoQuantity`, `uhlmannFidelity_fuchsVanDeGraaf`, and five qubit witnesses.
-/
public section
noncomputable section
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder BigOperators Kronecker
namespace Optimization.SelfConcordantISSQuantum
section TraceDistanceAndFidelity
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
/-- Quantum trace distance `T(ρ, σ) = (1 / 2) ‖ρ - σ‖₁`. -/
def quantumTraceDist (ρ σ : Matrix m m 𝕜) : ℝ := (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ)

/-- Definitional equality for `quantumTraceDist`. -/
theorem quantumTraceDist_def : (quantumTraceDist (𝕜 := 𝕜) (m := m)) =
    fun ρ σ ↦ (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) := by rfl

/-- Applied formula for `quantumTraceDist`. -/
@[simp, grind =] theorem quantumTraceDist_apply (ρ σ : Matrix m m 𝕜) :
    quantumTraceDist ρ σ = (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) := by rfl

/-- Nonnegativity of `quantumTraceDist`. -/
theorem quantumTraceDist_nonneg (ρ σ : Matrix m m 𝕜) : 0 ≤ quantumTraceDist ρ σ :=
  mul_nonneg (by norm_num) (Matrix.schattenNorm_nonneg 1 (ρ - σ))

/-- Uhlmann–Jozsa root fidelity `√F(ρ, σ) = ‖√ρ √σ‖₁ = Tr √(√ρ σ √ρ)`. -/
def uhlmannRootFidelity (ρ σ : Matrix m m 𝕜) : ℝ := Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ)

/-- Definitional equality for `uhlmannRootFidelity`. -/
theorem uhlmannRootFidelity_def : (uhlmannRootFidelity (𝕜 := 𝕜) (m := m)) =
    fun ρ σ ↦ Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) := by rfl

/-- Applied formula for `uhlmannRootFidelity`. -/
@[simp, grind =] theorem uhlmannRootFidelity_apply (ρ σ : Matrix m m 𝕜) :
    uhlmannRootFidelity ρ σ = Matrix.schattenNorm 1 (CFC.sqrt ρ * CFC.sqrt σ) := by rfl

/-- Nonnegativity of `uhlmannRootFidelity`. -/
theorem uhlmannRootFidelity_nonneg (ρ σ : Matrix m m 𝕜) : 0 ≤ uhlmannRootFidelity ρ σ :=
  Matrix.schattenNorm_nonneg 1 (CFC.sqrt ρ * CFC.sqrt σ)

/-- Squared Uhlmann–Jozsa quantum fidelity `F(ρ, σ) = (√F(ρ, σ))²`. -/
def uhlmannFidelity (ρ σ : Matrix m m 𝕜) : ℝ := uhlmannRootFidelity ρ σ ^ 2

/-- Definitional equality for `uhlmannFidelity`. -/
theorem uhlmannFidelity_def :
    (uhlmannFidelity (𝕜 := 𝕜) (m := m)) = fun ρ σ ↦ uhlmannRootFidelity ρ σ ^ 2 := by rfl

/-- Applied formula for `uhlmannFidelity`. -/
@[simp, grind =] theorem uhlmannFidelity_apply (ρ σ : Matrix m m 𝕜) :
    uhlmannFidelity ρ σ = uhlmannRootFidelity ρ σ ^ 2 := by rfl

/-- Nonnegativity of `uhlmannFidelity`. -/
theorem uhlmannFidelity_nonneg (ρ σ : Matrix m m 𝕜) : 0 ≤ uhlmannFidelity ρ σ := sq_nonneg _

/-- Square root of `uhlmannFidelity` recovers `uhlmannRootFidelity`. -/
theorem sqrt_uhlmannFidelity (ρ σ : Matrix m m 𝕜) :
    Real.sqrt (uhlmannFidelity ρ σ) = uhlmannRootFidelity ρ σ :=
  Real.sqrt_sq (uhlmannRootFidelity_nonneg ρ σ)

private lemma schattenNorm_one_eq_traceNorm (A : Matrix m m 𝕜) :
    Matrix.schattenNorm 1 A = A.traceNorm := by
  rw [Matrix.schattenNorm_one, Matrix.traceNorm_eq_sum_singularValues]

private lemma exists_unitary_re_trace_mul_eq_schattenNorm_one (A : Matrix m m 𝕜) :
    ∃ W : Matrix.unitaryGroup m 𝕜,
      RCLike.re (A * (W : Matrix m m 𝕜)).trace = Matrix.schattenNorm 1 A := by
  obtain ⟨P, hP, hPA⟩ := Matrix.exists_unitary_mul_posSemidef A
  exact ⟨⟨P, hP⟩, by rw [Matrix.trace_mul_comm, ← hPA.traceNorm_eq_re_trace,
    Matrix.traceNorm_unitary_mul ⟨P, hP⟩ A, schattenNorm_one_eq_traceNorm]⟩

private lemma cfc_diagonal_ofReal (f : ℝ → ℝ) (d : m → ℝ) :
    cfc f (Matrix.diagonal fun i : m ↦ (d i : 𝕜)) = Matrix.diagonal fun i : m ↦ (f (d i) : 𝕜) := by
  set D : Matrix m m 𝕜 := Matrix.diagonal fun i : m ↦ (d i : 𝕜)
  have hD : D.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  let e := (EuclideanSpace.basisFun m 𝕜).toBasis
  have hdiag : ∀ (g : m → ℝ) (j : m), Matrix.toEuclideanLin
      (Matrix.diagonal fun i : m ↦ (g i : 𝕜)) (e j) = (g j : 𝕜) • e j := fun g j ↦ by
    ext k; by_cases h : k = j <;> simp [e, Matrix.mulVec_diagonal, h, RCLike.real_smul_eq_coe_mul]
  apply Matrix.toEuclideanLin.injective; apply e.ext; intro j
  rw [hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (hdiag d j), hdiag (fun i ↦ f (d i)) j]

private lemma cfc_sqrt_diagonal_ofReal {d : m → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal fun i : m ↦ (d i : 𝕜)) =
      Matrix.diagonal fun i : m ↦ (Real.sqrt (d i) : 𝕜) := by
  rw [CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_diagonal_iff.mpr
      fun i ↦ RCLike.ofReal_nonneg.mpr (hd i))) (Matrix.nonneg_iff_posSemidef.mpr
      (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg _)))]
  ext i j; by_cases hij : i = j
  · subst hij; simp [← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]
  · simp [hij]

private lemma schattenNorm_one_mul_conjTranspose_le (X Y : Matrix m m 𝕜) :
    Matrix.schattenNorm 1 (X * Yᴴ) ≤ Matrix.schattenNorm 2 X * Matrix.schattenNorm 2 Y := by
  obtain ⟨W, hW⟩ := exists_unitary_re_trace_mul_eq_schattenNorm_one (X * Yᴴ)
  let B : Matrix m m 𝕜 := (W⁻¹ : Matrix.unitaryGroup m 𝕜) * Y
  rw [← hW, Matrix.mul_assoc X Yᴴ,
    show Yᴴ * (W : Matrix m m 𝕜) = Bᴴ by simp [B, Matrix.star_eq_conjTranspose],
    Matrix.trace_mul_comm]
  have h2 : ∀ M : Matrix m m 𝕜,
      Real.sqrt (∑ p : m × m, ‖M p.1 p.2‖ ^ 2) = Matrix.schattenNorm 2 M := fun M ↦ by
    rw [Fintype.sum_prod_type]; dsimp only
    rw [← Matrix.re_trace_mul_conjTranspose_self, Matrix.trace_mul_comm,
      ← Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
      Real.sqrt_sq (Matrix.schattenNorm_nonneg 2 M)]
  calc RCLike.re (Bᴴ * X).trace ≤ ∑ p : m × m, ‖B p.1 p.2‖ * ‖X p.1 p.2‖ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp only [Matrix.trace, Matrix.diag_apply,
          map_sum, Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
          (RCLike.re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    _ ≤ Real.sqrt (∑ p : m × m, ‖B p.1 p.2‖ ^ 2) * Real.sqrt (∑ p : m × m, ‖X p.1 p.2‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = Matrix.schattenNorm 2 X * Matrix.schattenNorm 2 Y := by
        rw [h2 B, h2 X, Matrix.schattenNorm_unitary_mul 2 W⁻¹ Y, mul_comm]

/-- For density matrices `ρ` and `σ`, `T(ρ, σ) ≤ 1`. -/
theorem quantumTraceDist_le_one {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : quantumTraceDist ρ σ ≤ 1 := by
  rw [quantumTraceDist_apply, schattenNorm_one_eq_traceNorm]
  have htri : (ρ - σ).traceNorm ≤ ρ.traceNorm + σ.traceNorm := by
    simpa [sub_eq_add_neg, Matrix.traceNorm_neg] using Matrix.traceNorm_add_le ρ (-σ)
  rw [hρ.posSemidef.traceNorm_eq_re_trace, hσ.posSemidef.traceNorm_eq_re_trace,
    hρ.re_trace, hσ.re_trace] at htri; linarith

/-- For density matrices `ρ` and `σ`, `√F(ρ, σ) ≤ 1`. -/
theorem uhlmannRootFidelity_le_one {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : uhlmannRootFidelity ρ σ ≤ 1 := by
  have h2 : ∀ {τ : Matrix m m 𝕜}, τ.IsDensityMatrix → Matrix.schattenNorm 2 (CFC.sqrt τ) = 1 :=
    fun {τ} hτ ↦ by
      have hsq : Matrix.schattenNorm 2 (CFC.sqrt τ) ^ 2 = 1 := by
        rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
          (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg τ)).isHermitian.eq,
          CFC.sqrt_mul_sqrt_self τ (Matrix.nonneg_iff_posSemidef.mpr hτ.posSemidef), hτ.re_trace]
      nlinarith [Matrix.schattenNorm_nonneg 2 (CFC.sqrt τ)]
  have hcs := schattenNorm_one_mul_conjTranspose_le (CFC.sqrt ρ) (CFC.sqrt σ)
  rw [uhlmannRootFidelity_apply]
  rwa [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)).isHermitian.eq,
    h2 hρ, h2 hσ, mul_one] at hcs

/-- For density matrices `ρ` and `σ`, `F(ρ, σ) ≤ 1`. -/
theorem uhlmannFidelity_le_one {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : uhlmannFidelity ρ σ ≤ 1 := by
  rw [uhlmannFidelity_apply]
  nlinarith [uhlmannRootFidelity_nonneg ρ σ, uhlmannRootFidelity_le_one hρ hσ]
end TraceDistanceAndFidelity
section KleinTraceInequality
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
private lemma convexOn_bregman_nonneg {s : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ s f)
    (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    0 ≤ f x - f y - (x - y) * f' y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hcomp : HasDerivAt (fun t : ℝ ↦ f (y + t * (x - y))) ((x - y) * f' y) 0 := by
      rw [mul_comm]
      exact (by simpa using hderiv y hy : HasDerivAt f (f' y) (y + (0 : ℝ) * (x - y))).comp 0
        (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - y)).const_add y)
    have htend0 : Filter.Tendsto (fun t : ℝ ↦ (f (y + t * (x - y)) - f y) / t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((x - y) * f' y)) := by
      simpa [slope_def_field, sub_zero, div_eq_inv_mul] using hcomp.tendsto_slope_zero
    have htend : Filter.Tendsto (fun t : ℝ ↦ (f (y + t * (x - y)) - f y) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x - y) * f' y)) :=
      htend0.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
        (f (y + t * (x - y)) - f y) / t ≤ f x - f y := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hc := hf.2 hy hx (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      rw [show (1 - t) • y + t • x = y + t * (x - y) by simp; ring] at hc
      simp only [smul_eq_mul] at hc; rw [div_le_iff₀ ht.1]; linarith
    linarith [le_of_tendsto htend hev]

private lemma strictConvexOn_bregman_pos {s : Set ℝ} {f f' : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    0 < f x - f y - (x - y) * f' y := by
  let mid : ℝ := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • x
  have hstrict : f mid < (1 / 2 : ℝ) * f y + (1 / 2 : ℝ) * f x := by
    simpa [mid, smul_eq_mul] using
      hf.2 hy hx (Ne.symm hxy) (by norm_num) (by norm_num) (by norm_num)
  have hmid : mid ∈ s := hf.1 hy hx (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by norm_num)
  have hconv := convexOn_bregman_nonneg hf.convexOn hderiv hmid hy
  rw [show (mid - y) * f' y = (1 / 2 : ℝ) * ((x - y) * f' y) by
    simp only [mid, smul_eq_mul]; ring] at hconv; linarith

/-- Spectral doubly-stochastic representation of the Klein Bregman trace functional. -/
theorem klein_trace_eq_sum {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f f' : ℝ → ℝ) : RCLike.re (cfc f A - cfc f B - (A - B) * cfc f' B).trace =
      ∑ i : m, ∑ j : m, ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
        (f (hA.eigenvalues i) - f (hB.eigenvalues j) -
          (hA.eigenvalues i - hB.eigenvalues j) * f' (hB.eigenvalues j)) := by
  rw [show cfc f A - cfc f B - (A - B) * cfc f' B =
      cfc f A - cfc f B - A * cfc f' B + B * cfc f' B by rw [sub_mul]; abel,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, map_add, map_sub, map_sub]
  have htr : ∀ {M : Matrix m m 𝕜} (hM : M.IsHermitian) (g : ℝ → ℝ),
      RCLike.re (cfc g M).trace = ∑ i : m, g (hM.eigenvalues i) := fun hM g ↦ by
    rw [hM.trace_cfc g, map_sum]; simp [RCLike.ofReal_re]
  have htrAB : RCLike.re (A * cfc f' B).trace = ∑ i : m, ∑ j : m, hA.eigenvalues i *
      f' (hB.eigenvalues j) * ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 := by
    have h := hA.re_trace_cfc_mul_cfc hB id f'; rwa [cfc_id ℝ A hA.isSelfAdjoint] at h
  have hrow : ∀ i : m, ∑ j : m, ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1 :=
    fun i ↦ by
      simpa [(fun j ↦ by rw [← inner_conj_symm, RCLike.norm_conj] : ∀ j : m,
        ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ =
          ‖⟪hB.eigenvectorBasis j, hA.eigenvectorBasis i⟫_𝕜‖), hA.eigenvectorBasis.orthonormal.1 i]
        using hB.eigenvectorBasis.sum_sq_norm_inner_right (hA.eigenvectorBasis i)
  have hcol : ∀ g : m → ℝ, ∑ j : m, g j = ∑ i : m, ∑ j : m,
      ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 * g j := fun g ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, show ∑ i : m, ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 = 1
      by simpa [hB.eigenvectorBasis.orthonormal.1 j] using
        hA.eigenvectorBasis.sum_sq_norm_inner_right (hB.eigenvectorBasis j), one_mul]
  rw [htr hA f, htr hB f, htrAB, hB.mul_cfc f', htr hB (fun x ↦ x * f' x),
    Finset.sum_congr rfl (fun i _ ↦ by rw [← Finset.sum_mul, hrow i, one_mul] :
      ∀ i ∈ Finset.univ, f (hA.eigenvalues i) = ∑ j : m,
        ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 * f (hA.eigenvalues i)),
    hcol (fun j ↦ f (hB.eigenvalues j)), hcol (fun j ↦ hB.eigenvalues j * f' (hB.eigenvalues j))]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Klein's trace inequality**: `0 ≤ Re Tr(f(A) - f(B) - (A - B) f'(B))`. -/
theorem klein_trace_inequality {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {s : Set ℝ} {f f' : ℝ → ℝ} (hf : ConvexOn ℝ s f) (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hAs : ∀ i, hA.eigenvalues i ∈ s) (hBs : ∀ j, hB.eigenvalues j ∈ s) :
    0 ≤ RCLike.re (cfc f A - cfc f B - (A - B) * cfc f' B).trace := by
  rw [klein_trace_eq_sum hA hB f f']
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg _) (convexOn_bregman_nonneg hf hderiv (hAs i) (hBs j))

/-- **Equality characterization in Klein's trace inequality** for strictly convex `f`. -/
theorem klein_trace_inequality_eq_zero_iff {A B : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {s : Set ℝ} {f f' : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (hderiv : ∀ x ∈ s, HasDerivAt f (f' x) x) (hAs : ∀ i, hA.eigenvalues i ∈ s)
    (hBs : ∀ j, hB.eigenvalues j ∈ s) :
    RCLike.re (cfc f A - cfc f B - (A - B) * cfc f' B).trace = 0 ↔ A = B := by
  refine ⟨fun hzero ↦ ?_, by rintro rfl; simp⟩
  rw [klein_trace_eq_sum hA hB f f'] at hzero
  have hnn : ∀ i j : m, 0 ≤ ‖⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜‖ ^ 2 *
      (f (hA.eigenvalues i) - f (hB.eigenvalues j) -
        (hA.eigenvalues i - hB.eigenvalues j) * f' (hB.eigenvalues j)) :=
    fun i j ↦ mul_nonneg (sq_nonneg _) (convexOn_bregman_nonneg hf.convexOn hderiv (hAs i) (hBs j))
  have heig : ∀ i j : m, ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 ≠ 0 →
      hA.eigenvalues i = hB.eigenvalues j := fun i j hne ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hnn i' j').mp hzero i (Finset.mem_univ i)
    have hbreg := (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      hnn i j').mp hi j (Finset.mem_univ j))).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    by_contra hne_eig; linarith [strictConvexOn_bregman_pos hf hderiv (hAs i) (hBs j) hne_eig]
  have hlin : (A - B).toEuclideanLin = 0 := by
    apply hB.eigenvectorBasis.toBasis.ext; intro j
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply]
    apply hA.eigenvectorBasis.repr.injective; ext i
    rw [hA.eigenvectorBasis.repr_apply_apply, map_zero, PiLp.zero_apply, map_sub,
      LinearMap.sub_apply, inner_sub_right, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) _ _,
      hA.toEuclideanLin_eigenvectorBasis i, inner_smul_left, RCLike.conj_ofReal,
      hB.toEuclideanLin_eigenvectorBasis j, inner_smul_right]
    by_cases hinner : ⟪hA.eigenvectorBasis i, hB.eigenvectorBasis j⟫_𝕜 = 0
    · simp [hinner]
    · rw [heig i j hinner, sub_self]
  exact sub_eq_zero.mp (Matrix.toEuclideanLin.injective (by simpa using hlin))

private lemma klein_mul_log_trace_eq_re_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hσ_pd : σ.PosDef) :
    RCLike.re (cfc (fun x : ℝ ↦ x * Real.log x) ρ - cfc (fun x : ℝ ↦ x * Real.log x) σ -
        (ρ - σ) * cfc (fun x : ℝ ↦ Real.log x + 1) σ).trace =
      RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
  have h0 : (0 : ℝ) ∉ spectrum ℝ σ := by
    rw [spectrum.mem_iff]; simp only [map_zero, zero_sub, not_not]; exact hσ_pd.isUnit.neg
  have hlog1 : cfc (fun x : ℝ ↦ Real.log x + 1) σ = cfc Real.log σ + 1 := by
    rw [cfc_add σ Real.log (fun _ : ℝ ↦ (1 : ℝ))
      (fun x hx ↦ (Real.continuousAt_log fun hx0 ↦ h0 (hx0 ▸ hx)).continuousWithinAt)
      continuousOn_const, cfc_const (1 : ℝ) σ]; simp
  rw [(hρ.isHermitian.mul_cfc Real.log).symm, (hσ.isHermitian.mul_cfc Real.log).symm, hlog1,
    show ρ * cfc Real.log ρ - σ * cfc Real.log σ - (ρ - σ) * (cfc Real.log σ + 1) =
      ρ * (cfc Real.log ρ - cfc Real.log σ) - (ρ - σ) by
        simp only [mul_add, sub_mul, mul_sub, mul_one]; abel,
    Matrix.trace_sub, Matrix.trace_sub, hρ.trace, hσ.trace, sub_self, sub_zero]

private lemma hasDerivAt_mul_log_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  convert (hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne') using 1
  · rfl
  · simp [mul_inv_cancel₀ hx.ne']

/-- **Gibbs' inequality for positive-definite density matrices** via Klein's trace inequality. -/
theorem gibbs_inequality_of_posDef {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hρ_pd : ρ.PosDef) (hσ_pd : σ.PosDef) :
    0 ≤ Matrix.relativeEntropy ρ σ := by
  rw [Matrix.relativeEntropy_of_posDef hσ_pd, ← EReal.coe_zero, EReal.coe_le_coe_iff,
    ← klein_mul_log_trace_eq_re_relativeEntropy hρ hσ hσ_pd]
  exact klein_trace_inequality hρ.isHermitian hσ.isHermitian
    (Real.strictConvexOn_mul_log.convexOn.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    (fun _ hx ↦ hasDerivAt_mul_log_of_pos hx) (fun i ↦ hρ_pd.eigenvalues_pos i)
    (fun j ↦ hσ_pd.eigenvalues_pos j)

/-- **Equality in Gibbs' inequality for positive-definite density matrices**. -/
theorem gibbs_inequality_eq_zero_iff_of_posDef {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hρ_pd : ρ.PosDef) (hσ_pd : σ.PosDef) :
    Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ := by
  rw [Matrix.relativeEntropy_of_posDef hσ_pd, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    ← klein_mul_log_trace_eq_re_relativeEntropy hρ hσ hσ_pd]
  exact klein_trace_inequality_eq_zero_iff hρ.isHermitian hσ.isHermitian
    (Real.strictConvexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    (fun _ hx ↦ hasDerivAt_mul_log_of_pos hx) (fun i ↦ hρ_pd.eigenvalues_pos i)
    (fun j ↦ hσ_pd.eigenvalues_pos j)

/-- **Gibbs' inequality**: quantum relative entropy between density matrices is nonnegative. -/
theorem gibbs_inequality {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    0 ≤ Matrix.relativeEntropy ρ σ := hρ.relativeEntropy_nonneg hσ

/-- **Equality in Gibbs' inequality**: `D(ρ ‖ σ) = 0 ↔ ρ = σ` for density matrices. -/
theorem gibbs_inequality_eq_zero_iff {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : Matrix.relativeEntropy ρ σ = 0 ↔ ρ = σ :=
  hρ.relativeEntropy_eq_zero_iff hσ
end KleinTraceInequality
section ProjectivePinching
variable {𝕜 m ι : Type*} [RCLike 𝕜]
private lemma isHermitian_spectral_eq [Fintype m] [DecidableEq m] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) : A = (hA.eigenvectorUnitary : Matrix m m 𝕜) *
      (Matrix.diagonal fun i ↦ (hA.eigenvalues i : 𝕜)) *
      (hA.eigenvectorUnitary : Matrix m m 𝕜)ᴴ := by
  simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply, Function.comp_def] using
    hA.spectral_theorem

private lemma unitary_mul_conjTranspose [Fintype m] [DecidableEq m] (U : Matrix.unitaryGroup m 𝕜) :
    (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2

private lemma isQuantumChannel_krausSum {n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [Fintype ι] {K : ι → Matrix n m ℂ} (hK : ∑ i : ι, (K i)ᴴ * K i = 1) :
    QuantumInformation.IsQuantumChannel (∑ i : ι, QuantumInformation.krausConjLinearMap (K i)) :=
  QuantumInformation.isQuantumChannel_iff.mpr
    ⟨QuantumInformation.isCPMap_sum Finset.univ _ fun _ _ ↦ QuantumInformation.isCPMap_conj _,
     fun X ↦ by
      simp only [LinearMap.coe_sum, Finset.sum_apply, QuantumInformation.krausConjLinearMap_apply,
        Matrix.trace_sum]
      rw [Finset.sum_congr rfl fun i _ ↦ (by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc] :
        (K i * X * (K i)ᴴ).trace = ((K i)ᴴ * K i * X).trace),
        ← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]⟩

private def rclikeToComplex : 𝕜 →+* ℂ :=
  ⟨⟨⟨fun x ↦ ⟨RCLike.re x, RCLike.im x⟩, Complex.ext (by simp) (by simp)⟩,
    fun _ _ ↦ Complex.ext (by simp [RCLike.mul_re]) (by simp [RCLike.mul_im])⟩,
    Complex.ext (by simp) (by simp), fun _ _ ↦ Complex.ext (by simp) (by simp)⟩

private def matToComplex (A : Matrix m m 𝕜) : Matrix m m ℂ := A.map rclikeToComplex

private lemma matToComplex_mul [Fintype m] (A B : Matrix m m 𝕜) :
    matToComplex (A * B) = matToComplex A * matToComplex B := by
  ext i j; simp [matToComplex, Matrix.mul_apply, map_sum, map_mul]

private lemma matToComplex_conjTranspose (A : Matrix m m 𝕜) :
    matToComplex Aᴴ = (matToComplex A)ᴴ := by
  ext i j; exact Complex.ext (by simp [matToComplex, rclikeToComplex, RCLike.star_def])
    (by simp [matToComplex, rclikeToComplex, RCLike.star_def])

private lemma matToComplex_one [DecidableEq m] : matToComplex (1 : Matrix m m 𝕜) = 1 := by
  ext i j; by_cases hij : i = j <;> simp [matToComplex, Matrix.one_apply, hij]

private lemma rclikeToComplex_ofReal (r : ℝ) : rclikeToComplex (r : 𝕜) = algebraMap ℝ ℂ r :=
  Complex.ext (by simp [rclikeToComplex]) (by simp [rclikeToComplex])

private lemma matToComplex_posSemidef [Finite m] {A : Matrix m m 𝕜} (hA : A.PosSemidef) :
    (matToComplex A).PosSemidef := by
  have := Fintype.ofFinite m; classical
  rw [← (show (CFC.sqrt A)ᴴ * CFC.sqrt A = A by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.mpr hA)]),
    matToComplex_mul, matToComplex_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self (matToComplex (CFC.sqrt A))

private lemma isDensityMatrix_matToComplex [Fintype m] {τ : Matrix m m 𝕜}
    (hτ : τ.IsDensityMatrix) : (matToComplex τ).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨matToComplex_posSemidef hτ.posSemidef, by
    simpa [matToComplex, Matrix.trace, Matrix.diag_apply, map_sum] using
      congrArg rclikeToComplex hτ.trace⟩

private lemma matToComplex_cfc_of_map_zero [Fintype m] [DecidableEq m] {A : Matrix m m 𝕜}
    (hA : A.IsHermitian) {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    matToComplex (cfc f A) = cfc f (matToComplex A) := by
  let U : Matrix m m 𝕜 := (hA.eigenvectorUnitary : Matrix m m 𝕜)
  let D : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ (hA.eigenvalues i : 𝕜)
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
  have hUℂ : (matToComplex U)ᴴ * matToComplex U = 1 := by
    rw [← matToComplex_conjTranspose, ← matToComplex_mul, hU, matToComplex_one]
  have hspec : A = U * D * Uᴴ := isHermitian_spectral_eq hA
  have hDℂ : matToComplex D = Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (hA.eigenvalues i) := by
    ext i j; by_cases hij : i = j <;> simp [matToComplex, D, hij, rclikeToComplex_ofReal]
  rw [show matToComplex A = matToComplex U * matToComplex D * (matToComplex U)ᴴ by
      rw [hspec, matToComplex_mul, matToComplex_mul, matToComplex_conjTranspose],
    Matrix.cfc_conj_of_conjTranspose_mul_self hUℂ hf0, hDℂ, cfc_diagonal_ofReal]
  conv_lhs => rw [hspec]
  rw [Matrix.cfc_conj_of_conjTranspose_mul_self hU hf0, cfc_diagonal_ofReal,
    matToComplex_mul, matToComplex_mul, matToComplex_conjTranspose]
  congr 2; ext i j; by_cases hij : i = j <;> simp [matToComplex, hij, rclikeToComplex_ofReal]

private lemma ker_matToComplex_le_iff [Fintype m] (ρ σ : Matrix m m 𝕜) :
    LinearMap.ker (matToComplex σ).mulVecLin ≤ LinearMap.ker (matToComplex ρ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  have hinj : Function.Injective (rclikeToComplex (𝕜 := 𝕜)) :=
    fun _ _ h ↦ RCLike.ext (congrArg Complex.re h) (congrArg Complex.im h)
  have hmul : ∀ (A : Matrix m m 𝕜) (v : m → 𝕜),
      (matToComplex A) *ᵥ (rclikeToComplex ∘ v) = rclikeToComplex ∘ (A *ᵥ v) := fun A v ↦ by
    ext i; simp [matToComplex, Matrix.mulVec, dotProduct, map_sum, map_mul]
  refine ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hρℂ := h (show (matToComplex σ) *ᵥ (rclikeToComplex ∘ v) = 0 by rw [hmul, hv]; ext i; simp)
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hmul] at hρℂ
    ext i; exact hinj (by simpa using congrFun hρℂ i)
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
    · have him0 : ∀ z : 𝕜, RCLike.im z = 0 := fun z ↦ by
        simpa [hI] using (congrArg RCLike.im (RCLike.re_add_im z)).symm
      have hre_id : ∀ z : 𝕜, (RCLike.re z : 𝕜) = z := fun z ↦ by
        simpa [hI] using RCLike.re_add_im z
      have hcomp : ∀ (A : Matrix m m 𝕜) (i : m), ((matToComplex A) *ᵥ w) i =
          ⟨RCLike.re ((A *ᵥ fun j ↦ ((w j).re : 𝕜)) i),
           RCLike.re ((A *ᵥ fun j ↦ ((w j).im : 𝕜)) i)⟩ := fun A i ↦ by
        apply Complex.ext <;> simp only [matToComplex, Matrix.mulVec, dotProduct, Matrix.map_apply,
          Complex.re_sum, Complex.im_sum, map_sum, Complex.mul_re, Complex.mul_im, rclikeToComplex,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, him0, zero_mul, sub_zero, add_zero] <;>
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_comm (A i j), RCLike.re_ofReal_mul, mul_comm]
      have hpart : ∀ (f : ℂ → ℝ), (∀ i, f (((matToComplex σ) *ᵥ w) i) =
          RCLike.re ((σ *ᵥ fun j ↦ (f (w j) : 𝕜)) i)) → f 0 = 0 →
          ρ *ᵥ (fun j ↦ (f (w j) : 𝕜)) = 0 := fun f hf hf0 ↦ h (by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i; rw [← hre_id ((σ *ᵥ _) i), ← hf i]
        simpa [hf0] using congrArg f (congrFun hw i))
      ext i; rw [hcomp, hpart Complex.re (fun i ↦ by rw [hcomp]) rfl,
        hpart Complex.im (fun i ↦ by rw [hcomp]) rfl]; simp [Complex.ext_iff]
    · have hreI : RCLike.re (RCLike.I : 𝕜) = 0 := by
        have hc := congrArg RCLike.re (RCLike.conj_I (K := 𝕜)); rw [RCLike.conj_re, map_neg] at hc
        linarith
      let v : m → 𝕜 := fun j ↦ ((w j).re : 𝕜) + ((w j).im : 𝕜) * RCLike.I
      have hw_eq : rclikeToComplex ∘ v = w := by
        funext j; apply Complex.ext <;> simp [v, rclikeToComplex, hreI, hI]
      rw [← hw_eq, hmul] at hw ⊢
      rw [show ρ *ᵥ v = 0 from h (by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i
        exact hinj (by simpa using congrFun hw i))]; ext i; simp

private lemma relativeEntropy_matToComplex [Fintype m] [DecidableEq m]
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Matrix.relativeEntropy (matToComplex ρ) (matToComplex σ) = Matrix.relativeEntropy ρ σ := by
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [Matrix.relativeEntropy_of_ker_le ((ker_matToComplex_le_iff ρ σ).mpr hker),
      Matrix.relativeEntropy_of_ker_le hker]; congr 1
    rw [← matToComplex_cfc_of_map_zero hρ Real.log_zero,
      ← matToComplex_cfc_of_map_zero hσ Real.log_zero,
      show matToComplex (cfc Real.log ρ) - matToComplex (cfc Real.log σ) =
        matToComplex (cfc Real.log ρ - cfc Real.log σ) by ext i j; simp [matToComplex],
      ← matToComplex_mul]
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  · rw [Matrix.relativeEntropy_of_not_ker_le (by rwa [ker_matToComplex_le_iff]),
      Matrix.relativeEntropy_of_not_ker_le hker]

private lemma vonNeumannEntropy_matToComplex [Fintype m] [DecidableEq m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsHermitian) : (matToComplex ρ).vonNeumannEntropy = ρ.vonNeumannEntropy := by
  rw [Matrix.vonNeumannEntropy_def, Matrix.vonNeumannEntropy_def,
    ← matToComplex_cfc_of_map_zero hρ Real.negMulLog_zero]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
variable [Fintype m]
/-- Projective (von Neumann) measurement: mutually orthogonal Hermitian idempotents summing to 1. -/
def IsProjectiveMeasurement [DecidableEq m] [Fintype ι] (P : ι → Matrix m m 𝕜) : Prop :=
  (∀ i, (P i).IsHermitian) ∧ (∀ i, P i * P i = P i) ∧
    (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i : ι, P i = 1

/-- Definitional unfolding of `IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_def [DecidableEq m] [Fintype ι] (P : ι → Matrix m m 𝕜) :
    IsProjectiveMeasurement P = ((∀ i, (P i).IsHermitian) ∧ (∀ i, P i * P i = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i : ι, P i = 1) := by rfl

/-- Characterization of `IsProjectiveMeasurement`. -/
@[simp, grind =] theorem isProjectiveMeasurement_iff [DecidableEq m] [Fintype ι]
    {P : ι → Matrix m m 𝕜} : IsProjectiveMeasurement P ↔ (∀ i, (P i).IsHermitian) ∧
      (∀ i, P i * P i = P i) ∧ (∀ i j, i ≠ j → P i * P j = 0) ∧ ∑ i : ι, P i = 1 := by rfl

/-- Bidirectional equivalence between `IsProjectiveMeasurement` over `ℂ` and
`Matrix.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_iff_matrix [DecidableEq m] [Fintype ι] [DecidableEq ι]
    {P : ι → Matrix m m ℂ} :
    IsProjectiveMeasurement P ↔ Matrix.IsProjectiveMeasurement P := by
  rw [isProjectiveMeasurement_iff, Matrix.isProjectiveMeasurement_iff]
  refine ⟨fun ⟨hH, hI, hO, hS⟩ ↦ ⟨hH, fun a b ↦ by split_ifs with h; exacts [h ▸ hI a, hO a b h],
    hS⟩, fun ⟨hH, hM, hS⟩ ↦ ⟨hH, fun a ↦ by simpa using hM a a,
      fun a b h ↦ by simpa [h] using hM a b, hS⟩⟩

/-- Projective pinching channel `ρ ↦ ∑ i, P i * ρ * P i`. -/
def pinchingMap [Fintype ι] (P : ι → Matrix m m 𝕜) (ρ : Matrix m m 𝕜) : Matrix m m 𝕜 :=
  Matrix.pinching P ρ

/-- Definitional equality for `pinchingMap`. -/
theorem pinchingMap_def [Fintype ι] (P : ι → Matrix m m 𝕜) :
    pinchingMap P = fun ρ ↦ ∑ i : ι, P i * ρ * P i := funext fun ρ ↦ Matrix.pinching_def P ρ

/-- Definitional agreement between `pinchingMap` and `Matrix.pinching`. -/
theorem pinchingMap_eq_pinching [Fintype ι] (P : ι → Matrix m m 𝕜) (ρ : Matrix m m 𝕜) :
    pinchingMap P ρ = Matrix.pinching P ρ := by rfl

/-- Applied formula for `pinchingMap`. -/
@[simp, grind =] theorem pinchingMap_apply [Fintype ι] (P : ι → Matrix m m 𝕜) (ρ : Matrix m m 𝕜) :
    pinchingMap P ρ = ∑ i : ι, P i * ρ * P i := Matrix.pinching_def P ρ

/-- Additivity of `pinchingMap`. -/
theorem pinchingMap_add [Fintype ι] (P : ι → Matrix m m 𝕜) (A B : Matrix m m 𝕜) :
    pinchingMap P (A + B) = pinchingMap P A + pinchingMap P B := Matrix.pinching_add P A B

/-- Real scalar homogeneity of `pinchingMap`. -/
theorem pinchingMap_smul [Fintype ι] (P : ι → Matrix m m 𝕜) (c : ℝ) (A : Matrix m m 𝕜) :
    pinchingMap P (c • A) = c • pinchingMap P A := by
  simp only [pinchingMap_apply, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Finite-sum linearity of `pinchingMap`. -/
theorem pinchingMap_sum [Fintype ι] {α : Type*} (P : ι → Matrix m m 𝕜) (s : Finset α)
    (f : α → Matrix m m 𝕜) : pinchingMap P (∑ a ∈ s, f a) = ∑ a ∈ s, pinchingMap P (f a) :=
  Matrix.pinching_sum P s f

/-- Pinching preserves Hermiticity. -/
theorem pinchingMap_isHermitian [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsHermitian) :
    (pinchingMap P ρ).IsHermitian :=
  hρ.pinching fun i ↦ ⟨hP.2.1 i, hP.1 i⟩

/-- Pinching preserves positive semidefiniteness. -/
theorem pinchingMap_posSemidef [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    (pinchingMap P ρ).PosSemidef := by
  rw [pinchingMap_apply]; refine Finset.sum_induction _ (fun X : Matrix m m 𝕜 ↦ X.PosSemidef)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.PosSemidef.zero fun i _ ↦ ?_
  have h := hρ.mul_mul_conjTranspose_same (P i); rwa [(hP.1 i).eq] at h

/-- Pinching is trace-preserving. -/
theorem pinchingMap_trace [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) (ρ : Matrix m m 𝕜) : (pinchingMap P ρ).trace = ρ.trace := by
  rw [pinchingMap_apply, Matrix.trace_sum, Finset.sum_congr rfl fun i _ ↦ (by
      rw [Matrix.trace_mul_cycle, hP.2.1 i] : (P i * ρ * P i).trace = (P i * ρ).trace),
    ← Matrix.trace_sum, ← Finset.sum_mul, hP.2.2.2, Matrix.one_mul]

/-- Pinching preserves density matrices. -/
theorem pinchingMap_isDensityMatrix [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    (pinchingMap P ρ).IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
    ⟨pinchingMap_posSemidef hP hρ.posSemidef, (pinchingMap_trace hP ρ).trans hρ.trace⟩

/-- Pinching is idempotent: `P(P(ρ)) = P(ρ)`. -/
theorem pinchingMap_idempotent [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) (ρ : Matrix m m 𝕜) :
    pinchingMap P (pinchingMap P ρ) = pinchingMap P ρ := by
  rw [pinchingMap_eq_pinching, pinchingMap_eq_pinching, Matrix.pinching_def P (Matrix.pinching P ρ)]
  conv_rhs => rw [Matrix.pinching_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_pinching_of_pairwise hP.2.1 hP.2.2.1 i ρ, Matrix.mul_assoc (P i * ρ), hP.2.1 i]

/-- **Data-processing inequality for projective pinching**: `D(P(ρ) ‖ P(σ)) ≤ D(ρ ‖ σ)`. -/
theorem relativeEntropy_pinchingMap_le [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ σ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    Matrix.relativeEntropy (pinchingMap P ρ) (pinchingMap P σ) ≤ Matrix.relativeEntropy ρ σ := by
  let Λ : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ :=
    ∑ i : ι, QuantumInformation.krausConjLinearMap (matToComplex (P i))
  have hPℂ_sum : ∑ i : ι, (matToComplex (P i))ᴴ * matToComplex (P i) = 1 := by
    simp only [fun i ↦ (by rw [← matToComplex_conjTranspose, (hP.1 i).eq, ← matToComplex_mul,
      hP.2.1 i] : (matToComplex (P i))ᴴ * matToComplex (P i) = matToComplex (P i))]
    rw [← matToComplex_one (𝕜 := 𝕜)]; ext a b
    simpa [matToComplex, Matrix.sum_apply, map_sum] using
      congrArg rclikeToComplex (congrFun (congrFun hP.2.2.2 a) b)
  have hΛ : QuantumInformation.IsQuantumChannel Λ := isQuantumChannel_krausSum hPℂ_sum
  have hΛ_eq : ∀ X : Matrix m m 𝕜, Λ (matToComplex X) = matToComplex (pinchingMap P X) := fun X ↦ by
    simp only [Λ, LinearMap.coe_sum, Finset.sum_apply, QuantumInformation.krausConjLinearMap_apply]
    calc ∑ i : ι, matToComplex (P i) * matToComplex X * (matToComplex (P i))ᴴ
        = ∑ i : ι, matToComplex (P i * X * P i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [← matToComplex_conjTranspose, (hP.1 i).eq, ← matToComplex_mul, ← matToComplex_mul]
      _ = matToComplex (pinchingMap P X) := by
          ext a b; simp only [pinchingMap_apply, matToComplex, Matrix.sum_apply,
            Matrix.map_apply, map_sum]
  have hdpi := hΛ.relativeEntropy_le (matToComplex_posSemidef hρ) (matToComplex_posSemidef hσ)
  rwa [hΛ_eq ρ, hΛ_eq σ, relativeEntropy_matToComplex (pinchingMap_isHermitian hP hρ.isHermitian)
      (pinchingMap_isHermitian hP hσ.isHermitian),
    relativeEntropy_matToComplex hρ.isHermitian hσ.isHermitian] at hdpi

private lemma mulVec_eq_zero_of_dotProduct_mulVec_eq_zero {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef)
    {v : m → 𝕜} (hdot : star v ⬝ᵥ ρ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  classical
  have hS_sq : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)
  have hSh : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hnorm0 : ∑ i : m, ‖(CFC.sqrt ρ *ᵥ v) i‖ ^ 2 = 0 := by
    have hre := congrArg RCLike.re hdot
    rw [← hS_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hSh, ← Matrix.star_mulVec,
      hSh, dotProduct, map_sum, map_zero] at hre
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm.trans hre
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hSv0 : CFC.sqrt ρ *ᵥ v = 0 := by
    ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hnorm0 i (Finset.mem_univ i)))
  rw [← hS_sq, ← Matrix.mulVec_mulVec, hSv0, Matrix.mulVec_zero]

private lemma ker_pinchingMap_le [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.PosSemidef) :
    LinearMap.ker (pinchingMap P ρ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hexp : star v ⬝ᵥ (pinchingMap P ρ) *ᵥ v =
      ∑ i : ι, star ((P i) *ᵥ v) ⬝ᵥ ρ *ᵥ ((P i) *ᵥ v) := by
    simp only [pinchingMap_apply, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.star_mulVec, (hP.1 i).eq]
  have hsum_re : ∑ i : ι, RCLike.re (star ((P i) *ᵥ v) ⬝ᵥ ρ *ᵥ ((P i) *ᵥ v)) = 0 := by
    have h := congrArg RCLike.re hexp.symm; rwa [hv, dotProduct_zero, map_zero, map_sum] at h
  have hPiv : ∀ i : ι, ρ *ᵥ ((P i) *ᵥ v) = 0 := fun i ↦
    mulVec_eq_zero_of_dotProduct_mulVec_eq_zero hρ (RCLike.ext
      (by rw [map_zero]; exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            (RCLike.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ((P j) *ᵥ v))).1).mp
            hsum_re i (Finset.mem_univ i))
      (by rw [map_zero]; exact (RCLike.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg ((P i) *ᵥ v))).2))
  rw [← Matrix.one_mulVec v, ← hP.2.2.2, Matrix.sum_mulVec, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun i _ ↦ hPiv i

private lemma pinchingMap_comm_proj [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) (ρ : Matrix m m 𝕜) (i : ι) :
    pinchingMap P ρ * P i = P i * pinchingMap P ρ := by
  rw [pinchingMap_eq_pinching, Matrix.pinching_mul_of_pairwise hP.2.1 hP.2.2.1 i ρ,
    Matrix.mul_pinching_of_pairwise hP.2.1 hP.2.2.1 i ρ]

/-- **Pinching Pythagorean identity**: `D(ρ ‖ P(ρ)) = S(P(ρ)) - S(ρ)`. -/
theorem relativeEntropy_pinchingMap_eq_sub [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    Matrix.relativeEntropy ρ (pinchingMap P ρ) =
      (((pinchingMap P ρ).vonNeumannEntropy - ρ.vonNeumannEntropy : ℝ) : EReal) := by
  set σ : Matrix m m 𝕜 := pinchingMap P ρ
  have hσ_herm : σ.IsHermitian := pinchingMap_isHermitian hP hρ.isHermitian
  rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
    (ker_pinchingMap_le hP hρ.posSemidef)]
  have htr : (σ * cfc Real.log σ).trace = (ρ * cfc Real.log σ).trace := by
    calc (σ * cfc Real.log σ).trace = ∑ i : ι, (P i * ρ * P i * cfc Real.log σ).trace := by
            rw [show σ = ∑ i : ι, P i * ρ * P i from pinchingMap_apply P ρ,
              Finset.sum_mul, Matrix.trace_sum]
      _ = ∑ i : ι, (ρ * (P i * cfc Real.log σ * P i)).trace := Finset.sum_congr rfl fun i _ ↦ by
            rw [Matrix.mul_assoc (P i), Matrix.mul_assoc (P i), Matrix.trace_mul_comm (P i),
              Matrix.mul_assoc ρ, Matrix.mul_assoc ρ]
      _ = ∑ i : ι, (ρ * (P i * cfc Real.log σ)).trace := Finset.sum_congr rfl fun i _ ↦ by
            have hcomm := hσ_herm.cfc_mul_eq_mul_cfc hσ_herm (pinchingMap_comm_proj hP ρ i) Real.log
            rw [Matrix.mul_assoc (P i), hcomm, ← Matrix.mul_assoc (P i), hP.2.1 i]
      _ = (ρ * cfc Real.log σ).trace := by
            rw [← Matrix.trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, hP.2.2.2, Matrix.one_mul]
  rw [← htr, hσ_herm.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; congr 1; ring

/-- **Schur concavity of von Neumann entropy under projective pinching**: `S(ρ) ≤ S(P(ρ))`. -/
theorem vonNeumannEntropy_le_pinchingMap [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (pinchingMap P ρ).vonNeumannEntropy := by
  have h := gibbs_inequality hρ (pinchingMap_isDensityMatrix hP hρ)
  rw [relativeEntropy_pinchingMap_eq_sub hP hρ, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  linarith

/-- Equality in Schur concavity holds if and only if `ρ = P(ρ)`. -/
theorem vonNeumannEntropy_eq_pinchingMap_iff [DecidableEq m] [Fintype ι] {P : ι → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy = (pinchingMap P ρ).vonNeumannEntropy ↔ ρ = pinchingMap P ρ := by
  have hiff := gibbs_inequality_eq_zero_iff hρ (pinchingMap_isDensityMatrix hP hρ)
  rwa [relativeEntropy_pinchingMap_eq_sub hP hρ, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
    sub_eq_zero, eq_comm] at hiff

private lemma isProjectiveMeasurement_single [DecidableEq m] :
    IsProjectiveMeasurement (fun i : m ↦ Matrix.single i i (1 : 𝕜)) := by
  refine ⟨fun i ↦ by
      ext a b; by_cases ha : i = a <;> by_cases hb : i = b <;>
        simp [Matrix.conjTranspose_apply, Matrix.single_apply, ha, hb],
    fun i ↦ by
      ext a b; simp only [Matrix.mul_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
      by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb],
    fun i j hij ↦ by
      ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun k _ ↦ by by_cases hki : i = k <;> simp_all [Ne.symm],
    by
      ext a b; simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; rw [Finset.sum_eq_single a] <;> simp_all
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
        exact Finset.sum_eq_zero fun k _ ↦ by by_cases hka : k = a <;> simp [hka, hab]⟩

private lemma pinchingMap_single_eq_diagonal [DecidableEq m] (ρ : Matrix m m 𝕜) :
    pinchingMap (fun i : m ↦ Matrix.single i i (1 : 𝕜)) ρ = Matrix.diagonal (Matrix.diag ρ) := by
  ext a b; simp only [pinchingMap_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.diagonal_apply, Matrix.diag_apply]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h]) (by simp),
      Finset.sum_eq_single a] <;> simp_all [Ne.symm]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hib : i = b <;> simp [hib, Ne.symm hab]

/-- **Diagonal pinching inequality**: `S(ρ) ≤ S(diag(ρ))`. -/
theorem vonNeumannEntropy_le_diagonal [DecidableEq m] {ρ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ (Matrix.diagonal (Matrix.diag ρ)).vonNeumannEntropy := by
  rw [← pinchingMap_single_eq_diagonal ρ]
  exact vonNeumannEntropy_le_pinchingMap (isProjectiveMeasurement_single (𝕜 := 𝕜) (m := m)) hρ

/-- **Hadamard–Schur diagonal entropy bound**: `S(ρ) ≤ ∑ i, -Re(ρ i i) log Re(ρ i i)`. -/
theorem vonNeumannEntropy_le_sum_negMulLog_diag [DecidableEq m] {ρ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤ ∑ i : m, Real.negMulLog (RCLike.re (ρ i i)) := by
  have hdiag : Matrix.diagonal (Matrix.diag ρ) =
      Matrix.diagonal fun i : m ↦ (RCLike.re (ρ i i) : 𝕜) := by
    congr 1; ext i; exact (RCLike.conj_eq_iff_re.mp (by
      simpa using congrFun (congrFun hρ.isHermitian.eq i) i)).symm
  refine (vonNeumannEntropy_le_diagonal hρ).trans_eq ?_
  rw [hdiag, Matrix.vonNeumannEntropy_def, cfc_diagonal_ofReal, Matrix.trace_diagonal, map_sum]
  simp [RCLike.ofReal_re]
end ProjectivePinching
section QuantumPinsker
private lemma binary_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : q = 0 → p = 0) (h1 : q = 1 → p = 1) :
    2 * (p - q) ^ 2 ≤
      p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos; · rw [h0 rfl]; simp
  rcases eq_or_lt_of_le hq1 with rfl | hq_lt1; · rw [h1 rfl]; simp
  have hle := (InformationTheory.two_mul_sq_sub_le_massartKLBound ⟨hp0, hp1⟩ ⟨hq0, hq1⟩).trans
    (InformationTheory.massartKLBound_le_binaryKLDiv ⟨hp0, hp1⟩ ⟨hq_pos, hq_lt1⟩)
  rw [InformationTheory.binaryKLDiv_def] at hle
  have ht1 : p * Real.log (p / q) = p * (Real.log p - Real.log q) :=
    (eq_or_lt_of_le hp0).elim (by rintro rfl; simp) fun h ↦ by rw [Real.log_div h.ne' hq_pos.ne']
  have ht2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) := (eq_or_lt_of_le hp1).elim
    (by rintro rfl; simp) fun h ↦ by rw [Real.log_div (sub_pos.mpr h).ne' (sub_pos.mpr hq_lt1).ne']
  rwa [ht1, ht2] at hle
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
/-- Relation between the Schatten-1 distance and the quantum trace distance. -/
theorem schattenNorm_one_sub_eq_two_mul_traceDist (ρ σ : Matrix m m 𝕜) :
    Matrix.schattenNorm 1 (ρ - σ) = 2 * quantumTraceDist ρ σ := by rw [quantumTraceDist_apply]; ring

/-- **Quantum Pinsker inequality**: `(1 / 2) ‖ρ - σ‖₁² ≤ D(ρ ‖ σ)`. -/
theorem quantumRelEntropy_kleinPinsker {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) :
    ((1 / 2 * Matrix.schattenNorm 1 (ρ - σ) ^ 2 : ℝ) : EReal) ≤ Matrix.relativeEntropy ρ σ := by
  set A : Matrix m m 𝕜 := ρ - σ; have hA : A.IsHermitian := hρ.isHermitian.sub hσ.isHermitian
  let U : Matrix m m ℂ := matToComplex (hA.eigenvectorUnitary : Matrix m m 𝕜)
  have hU : Uᴴ * U = 1 := by
    rw [← matToComplex_conjTranspose, ← matToComplex_mul, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2, matToComplex_one]
  have hU' : U * Uᴴ = 1 := by
    rw [← matToComplex_conjTranspose, ← matToComplex_mul,
      unitary_mul_conjTranspose hA.eigenvectorUnitary, matToComplex_one]
  let f : m → Fin 2 := fun i ↦ if 0 ≤ hA.eigenvalues i then 0 else 1
  let K : m → Matrix (Fin 2) m ℂ := fun i ↦ Matrix.single (f i) i (1 : ℂ) * Uᴴ
  let Λ : Matrix m m ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
    ∑ i : m, QuantumInformation.krausConjLinearMap (K i)
  have hK_sum : ∑ i : m, (K i)ᴴ * K i = 1 := by
    have h1 : ∀ i : m, (K i)ᴴ * K i = U * Matrix.single i i (1 : ℂ) * Uᴴ := fun i ↦ by
      simp only [K, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 1; rw [← Matrix.mul_assoc]; congr 1; ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
        Fin.sum_univ_two]
      generalize f i = c; fin_cases c <;> by_cases ha : i = a <;> by_cases hb : i = b <;>
        simp [ha, hb]
    simp only [h1, ← Finset.mul_sum, ← Finset.sum_mul,
      (isProjectiveMeasurement_single (𝕜 := ℂ) (m := m)).2.2.2, Matrix.mul_one, hU']
  have hΛ : QuantumInformation.IsQuantumChannel Λ := isQuantumChannel_krausSum hK_sum
  let s : Finset m := Finset.univ.filter fun i ↦ 0 ≤ hA.eigenvalues i
  let ρ' : Matrix m m ℂ := Uᴴ * matToComplex ρ * U; let σ' : Matrix m m ℂ := Uᴴ * matToComplex σ * U
  let p : ℝ := ∑ i ∈ s, (ρ' i i).re; let q : ℝ := ∑ i ∈ s, (σ' i i).re
  have hdm_diag : ∀ {τ : Matrix m m 𝕜} (hτ : τ.IsDensityMatrix),
      let τ' := Uᴴ * matToComplex τ * U; let r := ∑ i ∈ s, (τ' i i).re
      0 ≤ r ∧ r ≤ 1 ∧ Λ (matToComplex τ) = Matrix.diagonal fun k : Fin 2 ↦
        algebraMap ℝ ℂ (![r, 1 - r] k) := fun {τ} hτ ↦ by
    intro τ' r
    have hτ'_psd := (matToComplex_posSemidef hτ.posSemidef).conjTranspose_mul_mul_same U
    have hdiag_nn : ∀ i : m, 0 ≤ (τ' i i).re := fun i ↦ (RCLike.nonneg_iff.mp hτ'_psd.diag_nonneg).1
    have hdiag_im : ∀ i : m, (τ' i i).im = 0 := fun i ↦ (RCLike.nonneg_iff.mp hτ'_psd.diag_nonneg).2
    have hsum1 : ∑ i : m, (τ' i i).re = 1 := by
      have htr : τ'.trace = 1 := by
        rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
        simpa [matToComplex, Matrix.trace, Matrix.diag_apply, map_sum] using
          congrArg rclikeToComplex hτ.trace
      simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using congrArg Complex.re htr
    have hcompl : ∑ i ∈ sᶜ, (τ' i i).re = 1 - r := by
      linarith [Finset.sum_add_sum_compl s fun i ↦ (τ' i i).re]
    refine ⟨Finset.sum_nonneg fun i _ ↦ hdiag_nn i,
      by linarith [Finset.sum_nonneg (s := sᶜ) fun i _ ↦ hdiag_nn i], ?_⟩
    have hterm : ∀ i : m, ∀ a b : Fin 2, (K i * matToComplex τ * (K i)ᴴ) a b =
        if a = f i ∧ b = f i then τ' i i else 0 := fun i a b ↦ by
      rw [show K i * matToComplex τ * (K i)ᴴ =
          Matrix.single (f i) i (1 : ℂ) * τ' * (Matrix.single (f i) i (1 : ℂ))ᴴ by
        simp [K, τ', Matrix.mul_assoc]]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp),
        Finset.sum_eq_single i (fun _ _ h ↦ by simp [Ne.symm h]) (by simp)]
      by_cases ha : f i = a <;> by_cases hb : f i = b <;> simp_all [eq_comm]
    ext a b; simp only [Λ, LinearMap.coe_sum, Finset.sum_apply,
      QuantumInformation.krausConjLinearMap_apply, Matrix.sum_apply, hterm, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; fin_cases a <;> apply Complex.ext
      · simp only [Complex.re_sum, ↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_re]
        change _ = r; simp only [r, Finset.sum_filter, s, f]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : 0 ≤ hA.eigenvalues i <;> simp [h]
      · simp only [Complex.im_sum, ↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_im]
        exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp [hdiag_im i]
      · simp only [Complex.re_sum, ↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_re]
        change _ = 1 - r
        rw [← hcompl, show sᶜ = Finset.univ.filter fun i ↦ ¬0 ≤ hA.eigenvalues i by
          ext i; simp [s], Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : 0 ≤ hA.eigenvalues i <;> simp [f, h]
      · simp only [Complex.im_sum, ↓reduceIte, Complex.coe_algebraMap, Complex.ofReal_im]
        exact Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp [hdiag_im i]
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h.1.trans h.2.symm) hab
  obtain ⟨hp0, hp1, hΛρ⟩ := hdm_diag hρ; obtain ⟨hq0, hq1, hΛσ⟩ := hdm_diag hσ
  have hdiff_diag : ρ' - σ' = Matrix.diagonal fun i : m ↦ algebraMap ℝ ℂ (hA.eigenvalues i) := by
    have hspec : matToComplex A =
        U * (Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (hA.eigenvalues i)) * Uᴴ := by
      conv_lhs => rw [isHermitian_spectral_eq hA]
      rw [matToComplex_mul, matToComplex_mul, matToComplex_conjTranspose]
      congr 2; ext i j; by_cases hij : i = j <;> simp [matToComplex, hij, rclikeToComplex_ofReal]
    rw [show ρ' - σ' = Uᴴ * matToComplex A * U by
        ext i j; simp [ρ', σ', A, matToComplex, Matrix.mul_apply, mul_sub, sub_mul,
          Finset.sum_sub_distrib], hspec]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, Matrix.mul_one]
  have htr0 : ∑ i : m, hA.eigenvalues i = 0 := by
    have h := congrArg RCLike.re (hA.trace_cfc id)
    rw [cfc_id ℝ A hA.isSelfAdjoint, Matrix.trace_sub, map_sub, hρ.re_trace, hσ.re_trace,
      sub_self, map_sum] at h; simpa [RCLike.ofReal_re] using h.symm
  have hsn : Matrix.schattenNorm 1 A = 2 * (p - q) := by
    have hpq : p - q = ∑ i ∈ s, hA.eigenvalues i := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simpa [Complex.sub_re] using congrArg Complex.re (congrFun (congrFun hdiff_diag i) i)
    rw [schattenNorm_one_eq_traceNorm, hA.traceNorm_eq_sum_abs_eigenvalues,
      ← Finset.sum_add_sum_compl s fun i ↦ |hA.eigenvalues i|,
      Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2,
      Finset.sum_congr rfl fun i hi ↦ abs_of_neg (not_le.mp (by simpa [s] using hi)),
      Finset.sum_neg_distrib]; linarith [Finset.sum_add_sum_compl s hA.eigenvalues]
  let Dp := Matrix.diagonal fun k : Fin 2 ↦ algebraMap ℝ ℂ (![p, 1 - p] k)
  let Dq := Matrix.diagonal fun k : Fin 2 ↦ algebraMap ℝ ℂ (![q, 1 - q] k)
  have hdpi : Matrix.relativeEntropy Dp Dq ≤ Matrix.relativeEntropy ρ σ := by
    dsimp only [Dp, Dq, p, q, ρ', σ']
    rw [← hΛρ, ← hΛσ, ← relativeEntropy_matToComplex hρ.isHermitian hσ.isHermitian]
    exact hΛ.relativeEntropy_le (matToComplex_posSemidef hρ.posSemidef)
      (matToComplex_posSemidef hσ.posSemidef)
  by_cases habs : (q = 0 → p = 0) ∧ (q = 1 → p = 1)
  · have hker : LinearMap.ker Dq.mulVecLin ≤ LinearMap.ker Dp.mulVecLin := fun v hv ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢; ext k
      have hk := congrFun hv k; simp only [Dq, Dp, Matrix.mulVec_diagonal, Pi.zero_apply] at hk ⊢
      fin_cases k
      · simp only [Complex.coe_algebraMap, mul_eq_zero, Complex.ofReal_eq_zero] at hk ⊢
        exact hk.elim (fun h ↦ Or.inl (habs.1 h)) Or.inr
      · simp only [Complex.coe_algebraMap, mul_eq_zero, Complex.ofReal_eq_zero] at hk ⊢
        exact hk.elim (fun h ↦ Or.inl (by
          change 1 - q = 0 at h; change 1 - p = 0; linarith [habs.2 (by linarith)])) Or.inr
    have hkl : Matrix.relativeEntropy Dp Dq = ((p * (Real.log p - Real.log q) +
        (1 - p) * (Real.log (1 - p) - Real.log (1 - q)) : ℝ) : EReal) := by
      rw [Matrix.relativeEntropy_of_ker_le hker, cfc_diagonal_ofReal, cfc_diagonal_ofReal]; congr 1
      simp [Dp, Matrix.trace, Fin.sum_univ_two]
    calc ((1 / 2 * Matrix.schattenNorm 1 A ^ 2 : ℝ) : EReal)
        = ((2 * (p - q) ^ 2 : ℝ) : EReal) := by rw [hsn]; congr 1; ring
      _ ≤ ((p * (Real.log p - Real.log q) + (1 - p) * (Real.log (1 - p) -
          Real.log (1 - q)) : ℝ) : EReal) :=
            EReal.coe_le_coe_iff.mpr (binary_pinsker hp0 hp1 hq0 hq1 habs.1 habs.2)
      _ = _ := hkl.symm
      _ ≤ Matrix.relativeEntropy ρ σ := hdpi
  · have hnotker : ¬LinearMap.ker Dq.mulVecLin ≤ LinearMap.ker Dp.mulVecLin := by
      intro h; apply habs; refine ⟨fun hq0' ↦ ?_, fun hq1' ↦ ?_⟩
      · simpa [Dp, Matrix.mulVec_diagonal] using congrFun (h (show Pi.single (0 : Fin 2) (1 : ℂ) ∈ _
          by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i; fin_cases i <;>
               simp [Dq, hq0', Matrix.mulVec_diagonal])) 0
      · have h1 : (1 : ℂ) - (p : ℂ) = 0 := by
          simpa [Dp, Matrix.mulVec_diagonal] using
            congrFun (h (show Pi.single (1 : Fin 2) (1 : ℂ) ∈ _ by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext i; fin_cases i <;>
                simp [Dq, hq1', Matrix.mulVec_diagonal])) 1
        linarith [Complex.ofReal_eq_zero.mp (show ((1 - p : ℝ) : ℂ) = 0 by simpa using h1)]
    rw [Matrix.relativeEntropy_of_not_ker_le hnotker, top_le_iff] at hdpi; rw [hdpi]; exact le_top

/-- **Quantum Pinsker inequality** in trace-distance form: `2 T(ρ, σ)² ≤ D(ρ ‖ σ)`. -/
theorem two_mul_sq_traceDist_le_relativeEntropy {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) :
    ((2 * quantumTraceDist ρ σ ^ 2 : ℝ) : EReal) ≤ Matrix.relativeEntropy ρ σ := by
  have h := quantumRelEntropy_kleinPinsker hρ hσ
  rwa [show 1 / 2 * Matrix.schattenNorm 1 (ρ - σ) ^ 2 = 2 * quantumTraceDist ρ σ ^ 2 by
    rw [schattenNorm_one_sub_eq_two_mul_traceDist]; ring] at h

/-- Real-valued finite-support form of quantum Pinsker: `2 T(ρ, σ)² ≤ D(ρ ‖ σ).toReal`. -/
theorem two_mul_sq_traceDist_le_toReal_relativeEntropy {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) (hfin : Matrix.relativeEntropy ρ σ ≠ ⊤) :
    2 * quantumTraceDist ρ σ ^ 2 ≤ (Matrix.relativeEntropy ρ σ).toReal := by
  have h := two_mul_sq_traceDist_le_relativeEntropy hρ hσ
  have hbot : Matrix.relativeEntropy ρ σ ≠ ⊥ := fun hb ↦
    not_le_of_gt (EReal.bot_lt_coe (0 : ℝ)) (hb ▸ gibbs_inequality hρ hσ)
  rwa [← EReal.coe_toReal hfin hbot, EReal.coe_le_coe_iff] at h

/-- Square-root Schatten-1 form of quantum Pinsker when `D(ρ ‖ σ) ≠ ⊤`. -/
theorem schattenNorm_one_sub_le_sqrt_two_mul_relativeEntropy {ρ σ : Matrix m m 𝕜}
    (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) (hfin : Matrix.relativeEntropy ρ σ ≠ ⊤) :
    Matrix.schattenNorm 1 (ρ - σ) ≤ Real.sqrt (2 * (Matrix.relativeEntropy ρ σ).toReal) := by
  have h := two_mul_sq_traceDist_le_toReal_relativeEntropy hρ hσ hfin
  exact (Real.sqrt_sq (Matrix.schattenNorm_nonneg 1 (ρ - σ))).symm.trans_le (Real.sqrt_le_sqrt
    (by rw [schattenNorm_one_sub_eq_two_mul_traceDist]; linarith))
end QuantumPinsker
private lemma ker_sum_smul_le_of_pos {ι m 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hρ : ∀ i ∈ s, (ρ i).PosSemidef) {i : ι} (hi : i ∈ s) (hpi : 0 < p i) :
    LinearMap.ker (∑ j ∈ s, p j • ρ j).mulVecLin ≤ LinearMap.ker (ρ i).mulVecLin := by
  intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
  have hsum_re : ∑ j ∈ s, p j * RCLike.re (star v ⬝ᵥ (ρ j) *ᵥ v) = 0 := by
    have hre := congrArg RCLike.re (show star v ⬝ᵥ (∑ j ∈ s, p j • ρ j) *ᵥ v = 0 by
      rw [hv, dotProduct_zero])
    rw [Matrix.sum_mulVec, dotProduct_sum, map_sum, map_zero] at hre
    simpa [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re] using hre
  have hterm_re : p i * RCLike.re (star v ⬝ᵥ (ρ i) *ᵥ v) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦
      mul_nonneg (hp j hj) (RCLike.nonneg_iff.mp ((hρ j hj).dotProduct_mulVec_nonneg v)).1).mp
      hsum_re i hi
  exact mulVec_eq_zero_of_dotProduct_mulVec_eq_zero (hρ i hi) (RCLike.ext
    (by rw [map_zero]; exact (mul_eq_zero.mp hterm_re).resolve_left hpi.ne')
    (by rw [map_zero]; exact (RCLike.nonneg_iff.mp ((hρ i hi).dotProduct_mulVec_nonneg v)).2))
section AdditivitySubadditivityHolevo
variable {𝕜 m n ι : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
/-- **Product additivity of von Neumann entropy**: `S(ρ ⊗ σ) = S(ρ) + S(σ)`. -/
theorem vonNeumannEntropy_kronecker [Fintype n] [DecidableEq n]
    {ρ : Matrix m m 𝕜} {σ : Matrix n n 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsDensityMatrix) :
    (Matrix.kroneckerMap (· * ·) ρ σ).vonNeumannEntropy =
      ρ.vonNeumannEntropy + σ.vonNeumannEntropy := by
  have hkr : matToComplex (ρ ⊗ₖ σ) = matToComplex ρ ⊗ₖ matToComplex σ := by
    ext ⟨_, _⟩ ⟨_, _⟩; simp [matToComplex]
  have hherm : (ρ ⊗ₖ σ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hρ.isHermitian.eq, hσ.isHermitian.eq]
  change (ρ ⊗ₖ σ).vonNeumannEntropy = _
  rw [← vonNeumannEntropy_matToComplex hherm, ← vonNeumannEntropy_matToComplex hρ.isHermitian,
    ← vonNeumannEntropy_matToComplex hσ.isHermitian, hkr]
  exact QuantumInformation.vonNeumannEntropy_kronecker_of_isDensityMatrix
    (isDensityMatrix_matToComplex hρ) (isDensityMatrix_matToComplex hσ)

/-- **Bipartite subadditivity of von Neumann entropy**: `S(ρ_AB) ≤ S(ρ_A) + S(ρ_B)`. -/
theorem vonNeumannEntropy_subadditivity [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.IsDensityMatrix) :
    ρ.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy := by
  have hmi := hρ.quantumMutualInfo_nonneg; rw [Matrix.quantumMutualInfo_def] at hmi; linarith

private lemma arakiLieb_one_side [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) : ρ.partialTraceRight.vonNeumannEntropy ≤
      ρ.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy := by
  let U : Matrix (m × n) (m × n) 𝕜 := (hρ.isHermitian.eigenvectorUnitary : Matrix _ _ 𝕜)
  let lam : m × n → ℝ := hρ.isHermitian.eigenvalues
  let ψ : (m × n) × (m × n) → 𝕜 := fun pk ↦ ((Real.sqrt (lam pk.2) : ℝ) : 𝕜) * U pk.1 pk.2
  have hU_col : ∀ k : m × n, ∑ p : m × n, ‖U p k‖ ^ 2 = 1 := fun k ↦ by
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hρ.isHermitian.eigenvectorUnitary.2
    have hre := congrArg RCLike.re (show (Uᴴ * U) k k = 1 by rw [hUU, Matrix.one_apply_eq])
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, RCLike.one_re] at hre
    refine (Finset.sum_congr rfl fun p _ ↦ ?_).symm.trans hre
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hψ_norm : ∑ pk : (m × n) × (m × n), ‖ψ pk‖ ^ 2 = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ k : m × n, ∑ p : m × n, ‖ψ (p, k)‖ ^ 2 = lam k := fun k ↦ by
      simp only [ψ, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        ← Finset.mul_sum, hU_col k, mul_one]
      exact Real.sq_sqrt (hρ.posSemidef.eigenvalues_nonneg k)
    simp only [hrow]
    have hre := congrArg RCLike.re (by
      simpa [cfc_id' ℝ ρ hρ.isHermitian.isSelfAdjoint] using hρ.isHermitian.trace_cfc id)
    rw [hρ.re_trace, map_sum] at hre; simpa [lam, RCLike.ofReal_re] using hre.symm
  have hABE_R : (Matrix.pureVecDensity ψ).partialTraceRight = ρ := by
    ext p q; rw [congrFun (congrFun (isHermitian_spectral_eq hρ.isHermitian) p) q]
    simp only [Matrix.partialTraceRight_apply, Matrix.pureVecDensity_apply, ψ, U, lam,
      Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, RCLike.star_def, map_mul, RCLike.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : ((Real.sqrt (lam k) : ℝ) : 𝕜) * ((Real.sqrt (lam k) : ℝ) : 𝕜) = (lam k : 𝕜) := by
      rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hρ.posSemidef.eigenvalues_nonneg k)]
    linear_combination U p k * (starRingEnd 𝕜) (U q k) * hsq
  let φ : m × (n × (m × n)) → 𝕜 := fun p ↦ ψ ((p.1, p.2.1), p.2.2)
  have hσ_dm : (Matrix.pureVecDensity φ).IsDensityMatrix := Matrix.isDensityMatrix_pureVecDensity
    (by simpa [φ] using ((Equiv.prodAssoc m n (m × n)).symm.sum_comp
      (fun pk ↦ ‖ψ pk‖ ^ 2)).trans hψ_norm)
  have hσ_R : (Matrix.pureVecDensity φ).partialTraceRight = ρ.partialTraceRight := by
    ext i₁ i₂; simp only [Matrix.partialTraceRight_apply, Matrix.pureVecDensity_apply, φ,
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simpa [Matrix.partialTraceRight_apply, Matrix.pureVecDensity_apply, Fintype.sum_prod_type]
        using congrFun (congrFun hABE_R (i₁, j)) (i₂, j)
  have hBE_R :
      (Matrix.pureVecDensity φ).partialTraceLeft.partialTraceRight = ρ.partialTraceLeft := by
    ext j₁ j₂; simp only [Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply,
      Matrix.pureVecDensity_apply, φ]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa [Matrix.partialTraceRight_apply, Matrix.pureVecDensity_apply] using
        congrFun (congrFun hABE_R (i, j₁)) (i, j₂)
  have hBE_L : (Matrix.pureVecDensity φ).partialTraceLeft.partialTraceLeft =
      (Matrix.pureVecDensity ψ).partialTraceLeft := by
    ext k₁ k₂; simp only [Matrix.partialTraceLeft_apply, Matrix.pureVecDensity_apply, φ,
      Fintype.sum_prod_type]; exact Finset.sum_comm
  have hsub := vonNeumannEntropy_subadditivity hσ_dm.partialTraceLeft
  rw [← Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity φ, hσ_R, hBE_R, hBE_L,
    ← Matrix.vonNeumannEntropy_partialTraceRight_pureVecDensity ψ, hABE_R] at hsub; linarith

/-- **Araki–Lieb triangle inequality**: `|S(ρ_A) - S(ρ_B)| ≤ S(ρ_AB)`. -/
theorem arakiLieb_triangle [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.IsDensityMatrix) :
    |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| ≤
      ρ.vonNeumannEntropy := by
  have h1 := arakiLieb_one_side hρ; let e : n × m ≃ m × n := Equiv.prodComm n m
  have h2 := arakiLieb_one_side ((Matrix.isDensityMatrix_submatrix_equiv e).mpr hρ)
  have hR' : (ρ.submatrix e e).partialTraceRight = ρ.partialTraceLeft := by
    ext j₁ j₂; simp [e, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  have hL' : (ρ.submatrix e e).partialTraceLeft = ρ.partialTraceRight := by
    ext i₁ i₂; simp [e, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  rw [Matrix.vonNeumannEntropy_submatrix_equiv e ρ, hR', hL'] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Holevo quantity** `χ({p_i, ρ_i}) = S(∑ i ∈ s, p_i ρ_i) - ∑ i ∈ s, p_i S(ρ_i)`. -/
def holevoQuantity (s : Finset ι) (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) : ℝ :=
  (∑ i ∈ s, p i • ρ i).vonNeumannEntropy - ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy

/-- Definitional equality for `holevoQuantity`. -/
theorem holevoQuantity_def (s : Finset ι) (p : ι → ℝ) :
    holevoQuantity (m := m) (𝕜 := 𝕜) s p = fun ρ ↦
      (∑ i ∈ s, p i • ρ i).vonNeumannEntropy - ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy := by rfl

/-- Applied formula for `holevoQuantity`. -/
@[simp, grind =] theorem holevoQuantity_apply (s : Finset ι) (p : ι → ℝ) (ρ : ι → Matrix m m 𝕜) :
    holevoQuantity s p ρ =
      (∑ i ∈ s, p i • ρ i).vonNeumannEntropy - ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy := by rfl

/-- Agreement between `holevoQuantity Finset.univ` over `ℂ` and `QuantumInformation.holevoQuantity`.
-/
theorem holevoQuantity_univ_eq_quantumInformation [Fintype ι] (p : ι → ℝ) (ρ : ι → Matrix m m ℂ) :
    holevoQuantity Finset.univ p ρ = QuantumInformation.holevoQuantity p ρ := by
  rw [holevoQuantity_apply, QuantumInformation.holevoQuantity_def]

/-- **Donald's identity** for the Holevo quantity. -/
theorem holevoQuantity_eq_sum_toReal_relativeEntropy {s : Finset ι} {p : ι → ℝ}
    {ρ : ι → Matrix m m 𝕜} (hp : ∀ i ∈ s, 0 ≤ p i) (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoQuantity s p ρ =
      ∑ i ∈ s, p i * (Matrix.relativeEntropy (ρ i) (∑ j ∈ s, p j • ρ j)).toReal := by
  set ρbar : Matrix m m 𝕜 := ∑ j ∈ s, p j • ρ j
  have hρbar_herm : ρbar.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [Matrix.conjTranspose_smul, star_trivial, (hρ j hj).isHermitian.eq]
  rw [Finset.sum_congr rfl fun i hi ↦ show p i * (Matrix.relativeEntropy (ρ i) ρbar).toReal =
      p i * (-(ρ i).vonNeumannEntropy - RCLike.re (ρ i * cfc Real.log ρbar).trace) by
    rcases eq_or_lt_of_le (hp i hi) with hpi0 | hpi_pos
    · rw [← hpi0, zero_mul, zero_mul]
    · rw [(hρ i hi).isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub
        (ker_sum_smul_le_of_pos hp (fun j hj ↦ (hρ j hj).posSemidef) hi hpi_pos), EReal.toReal_coe]]
  have htr : ∑ i ∈ s, p i * RCLike.re (ρ i * cfc Real.log ρbar).trace =
      RCLike.re (ρbar * cfc Real.log ρbar).trace := by
    simp [ρbar, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_smul, RCLike.smul_re]
  simp only [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [htr, holevoQuantity_apply, hρbar_herm.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log]; ring

/-- **Nonnegativity of the Holevo quantity** (concavity of von Neumann entropy). -/
theorem holevoQuantity_nonneg {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    0 ≤ holevoQuantity s p ρ := sub_nonneg.mpr (Matrix.sum_mul_vonNeumannEntropy_le s hp hp1 hρ)

/-- **Shannon entropy upper bound on the Holevo quantity**: `χ({p_i, ρ_i}) ≤ H(p)`. -/
theorem holevoQuantity_le_shannonEntropy {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoQuantity s p ρ ≤ ∑ i ∈ s, Real.negMulLog (p i) := by
  have hle := Matrix.vonNeumannEntropy_sum_smul_le s hp (fun i hi ↦ (hρ i hi).posSemidef)
  rw [Finset.sum_add_distrib, show ∑ i ∈ s, Real.negMulLog (p i) * RCLike.re (ρ i).trace =
    ∑ i ∈ s, Real.negMulLog (p i) from
      Finset.sum_congr rfl fun i hi ↦ by rw [(hρ i hi).re_trace, mul_one]] at hle
  rw [holevoQuantity_apply]; linarith

/-- **Data processing of the Holevo quantity under right partial trace**. -/
theorem holevoQuantity_partialTraceRight_le [Fintype n] [DecidableEq n]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix (m × n) (m × n) ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoQuantity s p (fun i ↦ (ρ i).partialTraceRight) ≤ holevoQuantity s p ρ := by
  let Λ : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ := ∑ b : n,
    QuantumInformation.krausConjLinearMap (Matrix.of fun i q ↦ if q = (i, b) then (1 : ℂ) else 0)
  have hΛ_eq : ∀ X : Matrix (m × n) (m × n) ℂ, Λ X = X.partialTraceRight := fun X ↦ by
    ext i j; simp only [Λ, LinearMap.coe_sum, Finset.sum_apply,
      QuantumInformation.krausConjLinearMap_apply, Matrix.sum_apply, Matrix.partialTraceRight_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [Finset.sum_eq_single (j, b), Finset.sum_eq_single (i, b)] <;> simp_all
  have hΛ : QuantumInformation.IsQuantumChannel Λ := QuantumInformation.isQuantumChannel_iff.mpr
    ⟨QuantumInformation.isCPMap_sum Finset.univ _ fun _ _ ↦ QuantumInformation.isCPMap_conj _,
     fun X ↦ by rw [hΛ_eq X, Matrix.trace_partialTraceRight]⟩
  have h := hΛ.holevoQuantity_le (Ω := s) (p := fun x : s ↦ p x.1) (ρ := fun x : s ↦ ρ x.1)
    (fun x ↦ hp x.1 x.2) (by rwa [Finset.sum_coe_sort s p]) (fun x ↦ hρ x.1 x.2)
  simp only [QuantumInformation.holevoQuantity_def, hΛ_eq] at h
  rwa [Finset.sum_coe_sort s (fun i ↦ p i • (ρ i).partialTraceRight),
    Finset.sum_coe_sort s (fun i ↦ p i * (ρ i).partialTraceRight.vonNeumannEntropy),
    Finset.sum_coe_sort s (fun i ↦ p i • ρ i),
    Finset.sum_coe_sort s (fun i ↦ p i * (ρ i).vonNeumannEntropy)] at h

/-- **Data processing of the Holevo quantity under left partial trace**. -/
theorem holevoQuantity_partialTraceLeft_le [Fintype n] [DecidableEq n]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix (m × n) (m × n) ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoQuantity s p (fun i ↦ (ρ i).partialTraceLeft) ≤ holevoQuantity s p ρ := by
  let e : n × m ≃ m × n := Equiv.prodComm n m
  have h := holevoQuantity_partialTraceRight_le hp hp1 (ρ := fun i ↦ (ρ i).submatrix e e)
    (fun i hi ↦ (Matrix.isDensityMatrix_submatrix_equiv e).mpr (hρ i hi))
  have hR : ∀ i, ((ρ i).submatrix e e).partialTraceRight = (ρ i).partialTraceLeft := fun i ↦ by
    ext j₁ j₂; simp [e, Matrix.partialTraceRight_apply, Matrix.partialTraceLeft_apply]
  have hsum : ∑ i ∈ s, p i • (ρ i).submatrix e e = (∑ i ∈ s, p i • ρ i).submatrix e e := by
    ext a b; simp [Matrix.sum_apply, Matrix.submatrix_apply]
  simpa only [holevoQuantity_apply, hR, hsum, Matrix.vonNeumannEntropy_submatrix_equiv] using h

/-- **Data processing of the Holevo quantity under projective pinching**. -/
theorem holevoQuantity_pinchingMap_le {κ : Type*} [Fintype κ] {P : κ → Matrix m m 𝕜}
    (hP : IsProjectiveMeasurement P) {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix m m 𝕜}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoQuantity s p (fun i ↦ pinchingMap P (ρ i)) ≤ holevoQuantity s p ρ := by
  have hPρ : ∀ i ∈ s, (pinchingMap P (ρ i)).IsDensityMatrix :=
    fun i hi ↦ pinchingMap_isDensityMatrix hP (hρ i hi)
  rw [holevoQuantity_eq_sum_toReal_relativeEntropy hp hPρ,
    holevoQuantity_eq_sum_toReal_relativeEntropy hp hρ]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases eq_or_lt_of_le (hp i hi) with hpi0 | hpi_pos
  · rw [← hpi0, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hpi_pos.le
    set ρbar : Matrix m m 𝕜 := ∑ j ∈ s, p j • ρ j
    have hρbar_dm : ρbar.IsDensityMatrix := Matrix.isDensityMatrix_iff.mpr
      ⟨Finset.sum_induction (fun j ↦ p j • ρ j) (fun X : Matrix m m 𝕜 ↦ X.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j hj ↦
        (hρ j hj).posSemidef.smul (hp j hj), by
        simp only [ρbar, Matrix.trace_sum, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul]
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [(hρ j hj).trace, mul_one], ← map_sum, hp1,
          map_one]⟩
    rw [show ∑ j ∈ s, p j • pinchingMap P (ρ j) = pinchingMap P ρbar by
      rw [pinchingMap_sum]; exact Finset.sum_congr rfl fun j _ ↦ (pinchingMap_smul P _ _).symm]
    exact EReal.toReal_le_toReal
      (relativeEntropy_pinchingMap_le hP (hρ i hi).posSemidef hρbar_dm.posSemidef)
      (fun h ↦ not_le_of_gt (EReal.bot_lt_coe (0 : ℝ))
        (h ▸ gibbs_inequality (hPρ i hi) (pinchingMap_isDensityMatrix hP hρbar_dm)))
      (by rw [ne_eq, Matrix.relativeEntropy_eq_top_iff, not_not]
          exact ker_sum_smul_le_of_pos hp (fun j hj ↦ (hρ j hj).posSemidef) hi hpi_pos)
end AdditivitySubadditivityHolevo
section FuchsVanDeGraaf
variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
private lemma powers_stormer {P Q : Matrix m m 𝕜} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    Matrix.schattenNorm 2 (P - Q) ^ 2 ≤ Matrix.schattenNorm 1 (P * P - Q * Q) := by
  have hX : (P - Q).IsHermitian := hP.isHermitian.sub hQ.isHermitian
  let U : Matrix.unitaryGroup m 𝕜 := hX.eigenvectorUnitary
  have hU : (U : Matrix m m 𝕜)ᴴ * (U : Matrix m m 𝕜) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hU' : (U : Matrix m m 𝕜) * (U : Matrix m m 𝕜)ᴴ = 1 := unitary_mul_conjTranspose U
  let P' : Matrix m m 𝕜 := (U : Matrix m m 𝕜)ᴴ * P * (U : Matrix m m 𝕜)
  let Q' : Matrix m m 𝕜 := (U : Matrix m m 𝕜)ᴴ * Q * (U : Matrix m m 𝕜)
  let μ : m → ℝ := hX.eigenvalues; let D : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ (μ i : 𝕜)
  let S_mat : Matrix m m 𝕜 := Matrix.diagonal fun i ↦ (((if 0 ≤ μ i then (1 : ℝ) else -1) : ℝ) : 𝕜)
  let S : Matrix.unitaryGroup m 𝕜 := ⟨S_mat, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply,
        RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul]
      by_cases h : 0 ≤ μ i <;> simp [h]
    · simp [hij]⟩
  have hD_eq : P' - Q' = D := by
    rw [show P' - Q' = (U : Matrix m m 𝕜)ᴴ * (P - Q) * (U : Matrix m m 𝕜) by
      simp only [P', Q', mul_sub, sub_mul], isHermitian_spectral_eq hX]
    simp only [U, D, μ, Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix m m 𝕜)ᴴ (U : Matrix m m 𝕜),
      hU, Matrix.one_mul, Matrix.mul_one]
  have hSD : S_mat * D = Matrix.diagonal fun i ↦ ((|μ i| : ℝ) : 𝕜) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, ← RCLike.ofReal_mul]
      by_cases h : 0 ≤ μ i <;> simp [h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
    · simp [hij]
  have htr_id : (S_mat * (P' * P' - Q' * Q')).trace = (S_mat * D * (P' + Q')).trace := by
    have hS_comm : S_mat * D = D * S_mat := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; ext i; ring
    have hdiff : (2 : 𝕜) • (P' * P' - Q' * Q') = D * (P' + Q') + (P' + Q') * D := by
      rw [← hD_eq]; simp only [mul_add, add_mul, sub_mul, mul_sub, two_smul]; abel
    exact mul_left_cancel₀ two_ne_zero (by
      rw [← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul, hdiff, mul_add, Matrix.trace_add,
        ← Matrix.mul_assoc S_mat D, ← Matrix.mul_assoc S_mat (P' + Q'),
        Matrix.trace_mul_cycle S_mat (P' + Q') D, ← hS_comm, two_mul])
  have hsn2 : Matrix.schattenNorm 2 (P - Q) ^ 2 = ∑ i : m, |μ i| * |μ i| := by
    rw [show Matrix.schattenNorm 2 (P - Q) = Matrix.schattenNorm 2 D by
        rw [← hD_eq, show P' - Q' = ((U⁻¹ : Matrix.unitaryGroup m 𝕜) : Matrix m m 𝕜) * (P - Q) *
          (U : Matrix m m 𝕜) by simp [P', Q', mul_sub, sub_mul, Matrix.star_eq_conjTranspose],
          Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul],
      Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul]; simp [D]
  have hsn1 : Matrix.schattenNorm 1 (P' * P' - Q' * Q') =
      Matrix.schattenNorm 1 (P * P - Q * Q) := by
    have hsq : ∀ M : Matrix m m 𝕜, ((U : Matrix m m 𝕜)ᴴ * M * (U : Matrix m m 𝕜)) *
        ((U : Matrix m m 𝕜)ᴴ * M * (U : Matrix m m 𝕜)) =
        (U : Matrix m m 𝕜)ᴴ * (M * M) * (U : Matrix m m 𝕜) := fun M ↦ by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U : Matrix m m 𝕜) (U : Matrix m m 𝕜)ᴴ, hU',
        Matrix.one_mul]
    rw [show P' * P' - Q' * Q' = ((U⁻¹ : Matrix.unitaryGroup m 𝕜) : Matrix m m 𝕜) *
        (P * P - Q * Q) * (U : Matrix m m 𝕜) by
          simp only [P', Q', hsq P, hsq Q, mul_sub, sub_mul]; rfl,
      Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]
  calc Matrix.schattenNorm 2 (P - Q) ^ 2 = ∑ i : m, |μ i| * |μ i| := hsn2
    _ ≤ ∑ i : m, |μ i| * (RCLike.re (P' i i) + RCLike.re (Q' i i)) := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hdiff_i : RCLike.re (P' i i) - RCLike.re (Q' i i) = μ i := by
          simpa [D, RCLike.ofReal_re] using congrArg RCLike.re (congrFun (congrFun hD_eq i) i)
        have hp_nn : 0 ≤ RCLike.re (P' i i) :=
          (RCLike.nonneg_iff.mp ((hP.conjTranspose_mul_mul_same (U : Matrix m m 𝕜)).diag_nonneg)).1
        have hq_nn : 0 ≤ RCLike.re (Q' i i) :=
          (RCLike.nonneg_iff.mp ((hQ.conjTranspose_mul_mul_same (U : Matrix m m 𝕜)).diag_nonneg)).1
        rw [← hdiff_i]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = RCLike.re (S_mat * (P' * P' - Q' * Q')).trace := by rw [htr_id, hSD]; simp [Matrix.trace]
    _ ≤ Matrix.schattenNorm 1 ((S : Matrix m m 𝕜) * (P' * P' - Q' * Q')) := by
        rw [schattenNorm_one_eq_traceNorm]; exact Matrix.re_trace_le_traceNorm _
    _ = Matrix.schattenNorm 1 (P * P - Q * Q) := by rw [Matrix.schattenNorm_unitary_mul 1 S, hsn1]

/-- **Fuchs–van de Graaf two-sided inequalities**:
`1 - √F(ρ, σ) ≤ (1 / 2) ‖ρ - σ‖₁ ≤ √(1 - √F(ρ, σ)²)`. -/
theorem uhlmannFidelity_fuchsVanDeGraaf {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) :
    1 - uhlmannRootFidelity ρ σ ≤ (1 / 2) * Matrix.schattenNorm 1 (ρ - σ) ∧
      (1 / 2) * Matrix.schattenNorm 1 (ρ - σ) ≤ Real.sqrt (1 - uhlmannRootFidelity ρ σ ^ 2) := by
  set P : Matrix m m 𝕜 := CFC.sqrt ρ; set Q : Matrix m m 𝕜 := CFC.sqrt σ
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg σ)
  have hP_sq : P * P = ρ :=
    CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ.posSemidef)
  have hQ_sq : Q * Q = σ :=
    CFC.sqrt_mul_sqrt_self σ (Matrix.nonneg_iff_posSemidef.mpr hσ.posSemidef)
  constructor
  · have hps := powers_stormer hP_psd hQ_psd; rw [hP_sq, hQ_sq] at hps
    have h2 : Matrix.schattenNorm 2 (P - Q) ^ 2 = 2 - 2 * RCLike.re (P * Q).trace := by
      rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_sub,
        hP_psd.isHermitian.eq, hQ_psd.isHermitian.eq,
        show (P - Q) * (P - Q) = P * P + Q * Q - P * Q - Q * P by simp [sub_mul, mul_sub]; abel,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, hP_sq, hQ_sq,
        Matrix.trace_mul_comm Q P, map_sub, map_sub, map_add, hρ.re_trace, hσ.re_trace]; ring
    have hre : RCLike.re (P * Q).trace ≤ uhlmannRootFidelity ρ σ := by
      rw [uhlmannRootFidelity_apply, schattenNorm_one_eq_traceNorm]
      exact Matrix.re_trace_le_traceNorm _
    linarith
  · obtain ⟨U, hU⟩ := exists_unitary_re_trace_mul_eq_schattenNorm_one (P * Q)
    let A : Matrix m m 𝕜 := P; let B : Matrix m m 𝕜 := Q * (U : Matrix m m 𝕜)
    have hAA : A * Aᴴ = ρ := by rw [hP_psd.isHermitian.eq, hP_sq]
    have hBB : B * Bᴴ = σ := by
      simp only [B, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (U : Matrix m m 𝕜) (U : Matrix m m 𝕜)ᴴ,
        unitary_mul_conjTranspose U, Matrix.one_mul, hQ_psd.isHermitian.eq, hQ_sq]
    have htr_re : RCLike.re (Aᴴ * B).trace = uhlmannRootFidelity ρ σ := by
      simpa [A, B, hP_psd.isHermitian.eq, Matrix.mul_assoc, uhlmannRootFidelity_apply] using hU
    have htr_re' : RCLike.re (Bᴴ * A).trace = uhlmannRootFidelity ρ σ := by
      rw [show (Bᴴ * A).trace = star (Aᴴ * B).trace by
        rw [← Matrix.trace_conjTranspose (Aᴴ * B)]; congr 1; simp [Matrix.conjTranspose_mul],
        RCLike.star_def, RCLike.conj_re, htr_re]
    have hA_tr : RCLike.re (Aᴴ * A).trace = 1 := by rw [Matrix.trace_mul_comm, hAA, hρ.re_trace]
    have hB_tr : RCLike.re (Bᴴ * B).trace = 1 := by rw [Matrix.trace_mul_comm, hBB, hσ.re_trace]
    have hnorm_sub : Matrix.schattenNorm 2 (A - B) ^ 2 = 2 * (1 - uhlmannRootFidelity ρ σ) := by
      rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_sub,
        show (Aᴴ - Bᴴ) * (A - B) = Aᴴ * A + Bᴴ * B - Aᴴ * B - Bᴴ * A by
          simp [sub_mul, mul_sub]; abel, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
        map_sub, map_sub, map_add, hA_tr, hB_tr, htr_re, htr_re']; ring
    have hnorm_add : Matrix.schattenNorm 2 (A + B) ^ 2 = 2 * (1 + uhlmannRootFidelity ρ σ) := by
      rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_add,
        show (Aᴴ + Bᴴ) * (A + B) = Aᴴ * A + Bᴴ * B + Aᴴ * B + Bᴴ * A by
          simp [add_mul, mul_add]; abel, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        map_add, map_add, map_add, hA_tr, hB_tr, htr_re, htr_re']; ring
    have hbound : 2 * Matrix.schattenNorm 1 (ρ - σ) ≤
        2 * (Matrix.schattenNorm 2 (A - B) * Matrix.schattenNorm 2 (A + B)) := by
      rw [show 2 * Matrix.schattenNorm 1 (ρ - σ) = Matrix.schattenNorm 1 ((2 : 𝕜) • (ρ - σ)) by
          rw [Matrix.schattenNorm_smul (by norm_num : (0 : ℝ) < 1)]; norm_num,
        show (2 : 𝕜) • (ρ - σ) = (A - B) * (A + B)ᴴ + (A + B) * (A - B)ᴴ by
          rw [← hAA, ← hBB, Matrix.conjTranspose_add, Matrix.conjTranspose_sub]
          simp [sub_mul, add_mul, mul_add, mul_sub, two_smul]; abel]
      linarith [Matrix.schattenNorm_add_le (by norm_num : (1 : ℝ) ≤ 1)
          ((A - B) * (A + B)ᴴ) ((A + B) * (A - B)ᴴ),
        schattenNorm_one_mul_conjTranspose_le (A - B) (A + B),
        schattenNorm_one_mul_conjTranspose_le (A + B) (A - B)]
    have hprod : Matrix.schattenNorm 2 (A - B) * Matrix.schattenNorm 2 (A + B) =
        2 * Real.sqrt (1 - uhlmannRootFidelity ρ σ ^ 2) := by
      rw [← Real.sqrt_sq (mul_nonneg (Matrix.schattenNorm_nonneg 2 _)
          (Matrix.schattenNorm_nonneg 2 _)),
        show (Matrix.schattenNorm 2 (A - B) * Matrix.schattenNorm 2 (A + B)) ^ 2 =
          2 ^ 2 * (1 - uhlmannRootFidelity ρ σ ^ 2) by rw [mul_pow, hnorm_sub, hnorm_add]; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    linarith

/-- **Fuchs–van de Graaf inequalities** in trace-distance and root-fidelity form. -/
theorem traceDist_fuchsVanDeGraaf {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : 1 - uhlmannRootFidelity ρ σ ≤ quantumTraceDist ρ σ ∧
      quantumTraceDist ρ σ ≤ Real.sqrt (1 - uhlmannRootFidelity ρ σ ^ 2) := by
  simpa [quantumTraceDist_apply] using uhlmannFidelity_fuchsVanDeGraaf hρ hσ

/-- **Fuchs–van de Graaf inequalities**: `1 - √F(ρ, σ) ≤ T(ρ, σ) ≤ √(1 - F(ρ, σ))`. -/
theorem quantumFidelity_fuchsVanDeGraaf {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : 1 - Real.sqrt (uhlmannFidelity ρ σ) ≤ quantumTraceDist ρ σ ∧
      quantumTraceDist ρ σ ≤ Real.sqrt (1 - uhlmannFidelity ρ σ) := by
  rw [sqrt_uhlmannFidelity, uhlmannFidelity_apply]; exact traceDist_fuchsVanDeGraaf hρ hσ

/-- Equivalent squared-fidelity sandwich `(1 - T(ρ, σ))² ≤ F(ρ, σ) ≤ 1 - T(ρ, σ)²`. -/
theorem quantumFidelity_bounds_of_traceDist {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix)
    (hσ : σ.IsDensityMatrix) : (1 - quantumTraceDist ρ σ) ^ 2 ≤ uhlmannFidelity ρ σ ∧
      uhlmannFidelity ρ σ ≤ 1 - quantumTraceDist ρ σ ^ 2 := by
  obtain ⟨hlow, hhigh⟩ := traceDist_fuchsVanDeGraaf hρ hσ
  have htd1 := quantumTraceDist_le_one hρ hσ; have htd0 := quantumTraceDist_nonneg ρ σ
  have hf1 := uhlmannFidelity_le_one hρ hσ
  refine ⟨by rw [uhlmannFidelity_apply]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2, ?_⟩
  have h := pow_le_pow_left₀ htd0 hhigh 2
  rw [Real.sq_sqrt (by rw [← uhlmannFidelity_apply]; linarith)] at h
  rw [uhlmannFidelity_apply]; linarith
end FuchsVanDeGraaf
section QubitWitnesses
private lemma diagDM2 {p q : ℝ} (h0 : 0 ≤ p) (h1 : 0 ≤ q) (hsum : p + q = 1) :
    (Matrix.diagonal fun i : Fin 2 ↦ algebraMap ℝ ℂ (![p, q] i)).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦
    RCLike.ofReal_nonneg.mpr (by fin_cases i <;> simpa), by
    simp [Matrix.trace_diagonal, Fin.sum_univ_two, ← Complex.ofReal_add, hsum]⟩

private lemma plusState_isDensityMatrix_and_entropy :
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
    ρ.IsDensityMatrix ∧ ρ.vonNeumannEntropy = 0 := by
  intro ρ; let W : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hsqC : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using congrArg (fun r : ℝ ↦ (r : ℂ)) h2
  have hW : Wᴴ * W = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [W, Matrix.mul_apply, Matrix.conjTranspose_apply, hsqC]
  have hρ_eq : ρ = W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ, W, Matrix.mul_apply, hsqC]
  exact ⟨hρ_eq ▸ (Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
      ).conj_of_conjTranspose_mul_self hW,
    by rw [hρ_eq, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
      Matrix.vonNeumannEntropy_one]⟩

/-- Concrete non-commuting `Fin 2` witness with strictly positive Klein Bregman trace. -/
theorem exists_strict_noncomm_klein_trace_witness_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.IsHermitian ∧ B.IsHermitian ∧ A * B ≠ B * A ∧
      0 < RCLike.re (cfc (fun x : ℝ ↦ x ^ 2) A - cfc (fun x : ℝ ↦ x ^ 2) B -
        (A - B) * cfc (fun x : ℝ ↦ 2 * x) B).trace := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 1, 2]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 1]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨A, B, hA, hB, fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01, ?_⟩
  rw [cfc_pow_id (R := ℝ) A 2, cfc_pow_id (R := ℝ) B 2, show cfc (fun x : ℝ ↦ 2 * x) B = (2 : ℝ) • B
    by rw [show (fun x : ℝ ↦ 2 * x) = fun x : ℝ ↦ (2 : ℝ) • x from rfl,
      cfc_smul (2 : ℝ) (fun x : ℝ ↦ x) B, cfc_id' ℝ B hB.isSelfAdjoint]]
  have : RCLike.re (A ^ 2 - B ^ 2 - (A - B) * ((2 : ℝ) • B)).trace = 3 := by
    simp [sq, A, B, Matrix.trace, Fin.sum_univ_two]; norm_num
  linarith

/-- Concrete non-commuting `Fin 2` witness exhibiting strict quantum Pinsker separation. -/
theorem exists_strict_quantumPinsker_witness_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧ ρ * σ ≠ σ * ρ ∧
      (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) ^ 2 = 5 / 8 ∧
      Matrix.relativeEntropy ρ σ = ((2 * Real.log 2 - 1 / 2 * Real.log 3 : ℝ) : EReal) ∧
      ((1 / 2 * Matrix.schattenNorm 1 (ρ - σ) ^ 2 : ℝ) : EReal) < Matrix.relativeEntropy ρ σ := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  let d : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (d i)
  obtain ⟨hρ_dm, hS_ρ⟩ := plusState_isDensityMatrix_and_entropy
  have hσ_dm : σ.IsDensityMatrix := diagDM2 (by norm_num) (by norm_num) (by norm_num)
  have hsn : (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) ^ 2 = 5 / 8 := by
    have hA : (ρ - σ).IsHermitian := hρ_dm.isHermitian.sub hσ_dm.isHermitian
    have hsum0 : hA.eigenvalues 0 + hA.eigenvalues 1 = 0 := by
      have h := congrArg RCLike.re (hA.trace_cfc id)
      rw [cfc_id ℝ (ρ - σ) hA.isSelfAdjoint, Matrix.trace_sub, map_sub, hρ_dm.re_trace,
        hσ_dm.re_trace, sub_self, map_sum, Fin.sum_univ_two] at h
      simpa [RCLike.ofReal_re] using h.symm
    have hsq58 : hA.eigenvalues 0 ^ 2 + hA.eigenvalues 1 ^ 2 = 5 / 8 := by
      have h := congrArg RCLike.re (hA.trace_cfc fun x : ℝ ↦ x ^ 2)
      rw [cfc_pow_id (R := ℝ) (ρ - σ) 2, map_sum, Fin.sum_univ_two] at h
      have htr : RCLike.re ((ρ - σ) ^ 2).trace = 5 / 8 := by
        simp [sq, ρ, σ, d, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
      simpa [htr, ← Complex.ofReal_pow] using h.symm
    have h1 : hA.eigenvalues 1 = -hA.eigenvalues 0 := by linarith
    rw [h1, neg_sq] at hsq58; rw [schattenNorm_one_eq_traceNorm,
      hA.traceNorm_eq_sum_abs_eigenvalues, Fin.sum_univ_two, h1, abs_neg]
    have habs : |hA.eigenvalues 0| ^ 2 = 5 / 16 := by rw [sq_abs]; linarith
    linarith [show (1 / 2 : ℝ) * (|hA.eigenvalues 0| + |hA.eigenvalues 0|) ^ 2 =
      2 * |hA.eigenvalues 0| ^ 2 by ring]
  have hrel : Matrix.relativeEntropy ρ σ = ((2 * Real.log 2 - 1 / 2 * Real.log 3 : ℝ) : EReal) := by
    have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := fun v hv ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      have hv0 : v = 0 := by
        ext i; have hi := congrFun hv i; fin_cases i <;>
        · simp only [σ, d, Matrix.mulVec_diagonal, Pi.zero_apply, Complex.coe_algebraMap] at hi
          exact (mul_eq_zero.mp hi).resolve_left (by norm_num)
      rw [hv0, Matrix.mulVec_zero]
    rw [hρ_dm.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hS_ρ, neg_zero,
      zero_sub]; dsimp only [σ]; rw [cfc_diagonal_ofReal]; congr 1
    have htr : RCLike.re (ρ * Matrix.diagonal fun i : Fin 2 ↦
        algebraMap ℝ ℂ (Real.log (d i))).trace =
        (1 / 2 : ℝ) * (Real.log (3 / 4) + Real.log (1 / 4)) := by
      simp only [ρ, d, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, add_zero,
        zero_add, Complex.coe_algebraMap, RCLike.re_to_complex, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]; norm_num; ring
    rw [htr, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  refine ⟨ρ, σ, hρ_dm, hσ_dm, fun h ↦ by
      have h01 := congrFun (congrFun h 0) 1
      simp [ρ, σ, d, Matrix.mul_apply, Fin.sum_univ_two] at h01; norm_num at h01, hsn, hrel, ?_⟩
  rw [hsn, hrel, EReal.coe_lt_coe_iff]
  have hlog3 : Real.log 3 < 2 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith [Real.log_two_gt_d9]

/-- Concrete `Fin 2` witness exhibiting strict pinching entropy increase on `|+⟩⟨+|`. -/
theorem exists_strict_pinching_entropy_increase_fin_two :
    ∃ (ρ : Matrix (Fin 2) (Fin 2) ℂ) (P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      ρ.IsDensityMatrix ∧ IsProjectiveMeasurement P ∧ ρ.vonNeumannEntropy = 0 ∧
      (pinchingMap P ρ).vonNeumannEntropy = Real.log 2 ∧
      ρ.vonNeumannEntropy < (pinchingMap P ρ).vonNeumannEntropy ∧
      Matrix.relativeEntropy ρ (pinchingMap P ρ) = (Real.log 2 : EReal) := by
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2⁻¹ : ℂ)
  let P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ Matrix.single i i (1 : ℂ)
  obtain ⟨hρ_dm, hS_ρ⟩ := plusState_isDensityMatrix_and_entropy
  have hP : IsProjectiveMeasurement P := isProjectiveMeasurement_single (𝕜 := ℂ) (m := Fin 2)
  have hS_Pρ : (pinchingMap P ρ).vonNeumannEntropy = Real.log 2 := by
    rw [show pinchingMap P ρ = (Fintype.card (Fin 2) : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
        rw [pinchingMap_single_eq_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [ρ],
      Matrix.vonNeumannEntropy_inv_card_smul_one]; norm_num
  exact ⟨ρ, P, hρ_dm, hP, hS_ρ, hS_Pρ, by rw [hS_ρ, hS_Pρ]; exact Real.log_pos one_lt_two,
    by rw [relativeEntropy_pinchingMap_eq_sub hP hρ_dm, hS_Pρ, hS_ρ, sub_zero]⟩

/-- Concrete mixed-state `Fin 2` witness exhibiting strict Fuchs–van de Graaf bounds. -/
theorem exists_strict_fuchsVanDeGraaf_witness_fin_two :
    ∃ ρ σ : Matrix (Fin 2) (Fin 2) ℂ, ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
      uhlmannRootFidelity ρ σ = Real.sqrt 2 / 2 ∧ uhlmannFidelity ρ σ = 1 / 2 ∧
      quantumTraceDist ρ σ = 1 / 2 ∧
      1 - uhlmannRootFidelity ρ σ < (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) ∧
      (1 / 2 : ℝ) * Matrix.schattenNorm 1 (ρ - σ) <
        Real.sqrt (1 - uhlmannRootFidelity ρ σ ^ 2) := by
  let a : Fin 2 → ℝ := ![1, 0]; let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (a i)
  let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ algebraMap ℝ ℂ (b i)
  have hrf : uhlmannRootFidelity ρ σ = Real.sqrt 2 / 2 := by
    rw [uhlmannRootFidelity_apply, schattenNorm_one_eq_traceNorm]; dsimp only [ρ, σ]
    rw [cfc_sqrt_diagonal_ofReal (fun i ↦ by fin_cases i <;> simp [a]),
      cfc_sqrt_diagonal_ofReal (fun i ↦ by fin_cases i <;> simp [b]),
      Matrix.diagonal_mul_diagonal, Matrix.traceNorm_diagonal, Fin.sum_univ_two]
    simp [a, b, Real.sqrt_one, Real.sqrt_zero, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_div_self']
  have hqf : uhlmannFidelity ρ σ = 1 / 2 := by
    rw [uhlmannFidelity_apply, hrf, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have htd : quantumTraceDist ρ σ = 1 / 2 := by
    rw [quantumTraceDist_apply, schattenNorm_one_eq_traceNorm,
      show ρ - σ = Matrix.diagonal fun i : Fin 2 ↦ ((a i - b i : ℝ) : ℂ) by
        ext i j; by_cases hij : i = j <;> simp [ρ, σ, hij],
      Matrix.traceNorm_diagonal, Fin.sum_univ_two]; simp [a, b]; norm_num
  refine ⟨ρ, σ, diagDM2 (by norm_num) (by norm_num) (by norm_num),
    diagDM2 (by norm_num) (by norm_num) (by norm_num), hrf, hqf, htd,
    by rw [← quantumTraceDist_apply, htd, hrf]
       nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2],
    by rw [← quantumTraceDist_apply, htd, ← uhlmannFidelity_apply, hqf]
       exact (Real.sqrt_sq (by norm_num)).symm.trans_lt
         (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))⟩

/-- Concrete two-qubit Bell-state witness saturating the Araki–Lieb triangle inequality. -/
theorem exists_bell_arakiLieb_eq_witness_fin_two :
    ∃ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, ρ.IsDensityMatrix ∧ ρ.vonNeumannEntropy = 0 ∧
      ρ.partialTraceRight.vonNeumannEntropy = Real.log 2 ∧
      ρ.partialTraceLeft.vonNeumannEntropy = Real.log 2 ∧
      |ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy| =
        ρ.vonNeumannEntropy := by
  have hS := Matrix.vonNeumannEntropy_pureVecDensity Matrix.sum_norm_sq_bellState
  have hSR := Matrix.vonNeumannEntropy_partialTraceRight_bellState
  have hSL := (congrArg Matrix.vonNeumannEntropy
    (Matrix.partialTraceLeft_pureVecDensity_bellState.trans
      Matrix.partialTraceRight_pureVecDensity_bellState.symm)).trans hSR
  exact ⟨_, Matrix.isDensityMatrix_pureVecDensity_bellState, hS, hSR, hSL, by simp [hSR, hSL, hS]⟩
end QubitWitnesses
end Optimization.SelfConcordantISSQuantum

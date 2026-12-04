module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs

import PaperLib.Analysis.Matrix.LiebConcavity
import PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity
import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg
import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Vec
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Kronecker
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Topology.Instances.Matrix

/-!
# Quantum Relative Entropy Data Processing, Conditional Mutual Information, and Holevo Information

For finite-dimensional complex matrix algebras, this module establishes reindexing and
tensor-product invariance of Umegaki relative entropy, joint convexity of relative entropy on the
full positive semidefinite cone, monotonicity of relative entropy under partial trace via discrete
Weyl–Heisenberg unitary twirling and a two-step spectral regularization limit, nonnegativity of
quantum conditional mutual information (via Lieb–Ruskai strong subadditivity from
`PaperLib.InformationTheory.QuantumEntropy.StrongSubadditivity`), nonnegativity and
partial-trace monotonicity of Holevo information, and an explicit tripartite qubit Bell witness
achieving strictly positive quantum conditional mutual information.

## Main declarations

- `Matrix.relativeEntropy_submatrix_equiv`,
  `Matrix.relativeEntropy_kronecker_right_of_isDensityMatrix`,
  `Matrix.relativeEntropy_kronecker_left_of_isDensityMatrix`.
- `Matrix.PosSemidef.jointConvex_relativeEntropy`.
- `Matrix.PosSemidef.relativeEntropy_partialTraceRight_le`,
  `Matrix.PosSemidef.relativeEntropy_partialTraceLeft_le`.
- `Matrix.quantumCondMutualInfo`, `Matrix.quantumCondMutualInfo_def`,
  `Matrix.PosSemidef.quantumCondMutualInfo_nonneg`.
- `Matrix.holevoInfo`, `Matrix.holevoInfo_def`, `Matrix.holevoInfo_nonneg`,
  `Matrix.holevoInfo_partialTraceRight_le`, `Matrix.holevoInfo_partialTraceLeft_le`.
- `Matrix.exists_strong_subadditivity_strict_witness`.

tex`,
Section `\label{sec:qe-data-processing}` (following E. H. Lieb and M. B. Ruskai, *J. Math. Phys.*
14 (1973), 1938–1941; G. Lindblad, *Commun. Math. Phys.* 40 (1975), 147–151; and M. M. Wilde,
*Quantum Information Theory*, 2nd ed., Cambridge University Press (2017), Chapter 11):
- `\label{prop:qe-relent-invariance}`: `Matrix.relativeEntropy_submatrix_equiv`,
  `Matrix.relativeEntropy_kronecker_right_of_isDensityMatrix`,
  `Matrix.relativeEntropy_kronecker_left_of_isDensityMatrix`.
- `\label{thm:qe-relent-joint-convex}`: `Matrix.PosSemidef.jointConvex_relativeEntropy`.
- `\label{thm:qe-relent-partial-trace}`:
  `Matrix.PosSemidef.relativeEntropy_partialTraceRight_le`,
  `Matrix.PosSemidef.relativeEntropy_partialTraceLeft_le`.
- `\label{thm:qe-strong-subadditivity}`:
  `Matrix.quantumCondMutualInfo`, `Matrix.quantumCondMutualInfo_def`,
  `Matrix.PosSemidef.quantumCondMutualInfo_nonneg`.
- `\label{thm:qe-holevo-dpi}`: `Matrix.holevoInfo`, `Matrix.holevoInfo_nonneg`,
  `Matrix.holevoInfo_partialTraceRight_le`, `Matrix.holevoInfo_partialTraceLeft_le`.
- `\label{prop:qe-ssa-strict-witness}`: `Matrix.exists_strong_subadditivity_strict_witness`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

/-! ### Section 1: Reindexing Invariance of Relative Entropy -/

section ReindexingInvariance

/-- Reindexing rows and columns along an equivalence `e : n ≃ m` preserves Umegaki relative
entropy. -/
private theorem relativeEntropy_submatrix_equiv {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : n ≃ m) (ρ σ : Matrix m m 𝕜) :
    (ρ.submatrix e e).relativeEntropy (σ.submatrix e e) = ρ.relativeEntropy σ := by
  let W : Matrix n m 𝕜 := (1 : Matrix m m 𝕜).submatrix e id
  have hsub (X : Matrix m m 𝕜) : X.submatrix e e = W * X * Wᴴ := by
    ext i j; simp [W, Matrix.mul_apply, Matrix.one_apply]
  have hW : Wᴴ * W = 1 := by
    ext i j
    simp only [W, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk; simp [show e k ≠ i from fun h ↦ hk (e.injective (by simpa using h))]
  rw [hsub ρ, hsub σ, relativeEntropy_conj_of_conjTranspose_mul_self hW]

end ReindexingInvariance

/-! ### Section 2: Tensor-Product Invariance of Relative Entropy -/

section KroneckerInvariance

private lemma mul_col_eq_mulVec {R p q r : Type*} [Semiring R] [Fintype q]
    (B : Matrix p q R) (M : Matrix q r R) (j : r) :
    (fun i ↦ (B * M) i j) = B *ᵥ fun l ↦ M l j := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma ker_kronecker_right_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (ρ σ : Matrix m m ℂ) {τ : Matrix n n ℂ} (hτ : τ ≠ 0) :
    LinearMap.ker (σ ⊗ₖ τ).mulVecLin ≤ LinearMap.ker (ρ ⊗ₖ τ).mulVecLin ↔
      LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
  classical
  refine ⟨fun h u hu ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    obtain ⟨j₀, k₀, hjk⟩ : ∃ j k : n, τ j k ≠ 0 := by
      by_contra hall; exact hτ (Matrix.ext fun j k ↦ by_contra fun hne ↦ hall ⟨j, k, hne⟩)
    let w : n → ℂ := Pi.single k₀ 1
    have hw : (τ *ᵥ w) j₀ ≠ 0 := by simpa [w, mulVec_single] using hjk
    have hz : (σ ⊗ₖ τ) *ᵥ (fun pq : m × n ↦ u pq.1 * w pq.2) = 0 := by
      rw [kronecker_mulVec_mul, hu]; ext; simp
    have hρz : (ρ ⊗ₖ τ) *ᵥ (fun pq : m × n ↦ u pq.1 * w pq.2) = 0 :=
      LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hz))
    rw [kronecker_mulVec_mul] at hρz
    ext i; exact (mul_eq_zero.mp (congr_fun hρz (i, j₀))).resolve_right hw
  · rw [LinearMap.mem_ker, mulVecLin_apply] at hz ⊢
    let Z : Matrix n m ℂ := Matrix.of fun l k ↦ z (k, l)
    have hZ : Z.vec = z := rfl
    rw [← hZ, kronecker_mulVec_vec] at hz ⊢
    have htr : σ * (Zᵀ * τᵀ) = 0 := by
      simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose (vec_eq_zero_iff.mp hz)
    have hρtr : ρ * (Zᵀ * τᵀ) = 0 := by
      ext i l
      have hcol : σ *ᵥ (fun k ↦ (Zᵀ * τᵀ) k l) = 0 := by rw [← mul_col_eq_mulVec, htr]; rfl
      have hρcol : ρ *ᵥ (fun k ↦ (Zᵀ * τᵀ) k l) = 0 :=
        LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr hcol))
      simpa [← mul_col_eq_mulVec] using congr_fun hρcol i
    have hρmat : τ * Z * ρᵀ = 0 := by
      simpa [transpose_mul, Matrix.mul_assoc] using congrArg transpose hρtr
    rw [hρmat, vec_zero]

private lemma cfc_mulVec_of_mulVec_eq_smul {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {μ : ℝ} {v : m → ℂ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    cfc f A *ᵥ v = (f μ : ℂ) • v := by
  let x : EuclideanSpace ℂ m := WithLp.toLp 2 v
  have hx : toEuclideanLin A x = (μ : ℂ) • x := by
    ext i; simpa [x, toLpLin_apply] using congr_fun hv i
  have hfx := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f hx
  ext i; simpa [x, toLpLin_apply] using congrArg (fun y ↦ y.ofLp i) hfx

private lemma kronecker_mul_cfc_log_kronecker {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A B : Matrix m m ℂ} {τ : Matrix n n ℂ}
    (hB : B.IsHermitian) (hτ : τ.IsHermitian)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    (A ⊗ₖ τ) * cfc Real.log (B ⊗ₖ τ) =
      (A ⊗ₖ τ) * (cfc Real.log B ⊗ₖ (1 : Matrix n n ℂ) +
        (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log τ) := by
  set U : Matrix m m ℂ := (hB.eigenvectorUnitary : Matrix m m ℂ)
  set V : Matrix n n ℂ := (hτ.eigenvectorUnitary : Matrix n n ℂ)
  set W : Matrix (m × n) (m × n) ℂ := U ⊗ₖ V
  have hW_unit : W * Wᴴ = 1 := by
    rw [show Wᴴ = Uᴴ ⊗ₖ Vᴴ from conjTranspose_kronecker U V, ← mul_kronecker_mul,
      show U * Uᴴ = 1 from Unitary.coe_mul_star_self _,
      show V * Vᴴ = 1 from Unitary.coe_mul_star_self _, one_kronecker_one]
  set M₁ := (A ⊗ₖ τ) * cfc Real.log (B ⊗ₖ τ)
  set M₂ := (A ⊗ₖ τ) * (cfc Real.log B ⊗ₖ (1 : Matrix n n ℂ) +
    (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log τ)
  suffices hMW : M₁ * W = M₂ * W by
    calc M₁ = (M₁ * W) * Wᴴ := by rw [Matrix.mul_assoc, hW_unit, Matrix.mul_one]
      _ = M₂ := by rw [hMW, Matrix.mul_assoc, hW_unit, Matrix.mul_one]
  let w (i : m) (j : n) : m × n → ℂ :=
    fun q ↦ ⇑(hB.eigenvectorBasis i) q.1 * ⇑(hτ.eigenvectorBasis j) q.2
  have hcol (M : Matrix (m × n) (m × n) ℂ) (p : m × n) (i : m) (j : n) :
      (M * W) p (i, j) = (M *ᵥ w i j) p := by
    dsimp only [W, U, V, w]
    simp only [Matrix.mul_apply, mulVec, dotProduct, kroneckerMap_apply,
      hB.eigenvectorUnitary_apply, hτ.eigenvectorUnitary_apply]
  ext p ⟨i, j⟩; rw [hcol, hcol]; refine congr_fun ?_ p
  set b := hB.eigenvalues i; set t := hτ.eigenvalues j
  have hub : B *ᵥ ⇑(hB.eigenvectorBasis i) = (b : ℂ) • ⇑(hB.eigenvectorBasis i) := by
    ext q; simpa [b, Complex.real_smul] using congr_fun (hB.mulVec_eigenvectorBasis i) q
  have hvt : τ *ᵥ ⇑(hτ.eigenvectorBasis j) = (t : ℂ) • ⇑(hτ.eigenvectorBasis j) := by
    ext q; simpa [t, Complex.real_smul] using congr_fun (hτ.mulVec_eigenvectorBasis j) q
  have hw_eig : (B ⊗ₖ τ) *ᵥ w i j = ((b * t : ℝ) : ℂ) • w i j := by
    simpa only [Complex.ofReal_mul] using kronecker_mulVec_mul_of_mulVec_eq_smul hub hvt
  have hM₁ : M₁ *ᵥ w i j = (Real.log (b * t) : ℂ) • ((A ⊗ₖ τ) *ᵥ w i j) := by
    dsimp only [M₁]
    rw [← mulVec_mulVec, cfc_mulVec_of_mulVec_eq_smul (hB.kronecker hτ) Real.log hw_eig,
      mulVec_smul]
  have hM₂ : M₂ *ᵥ w i j = ((Real.log b + Real.log t : ℝ) : ℂ) • ((A ⊗ₖ τ) *ᵥ w i j) := by
    dsimp only [M₂]
    have h1 : (cfc Real.log B ⊗ₖ (1 : Matrix n n ℂ)) *ᵥ w i j = (Real.log b : ℂ) • w i j := by
      simpa only [mul_one] using kronecker_mulVec_mul_of_mulVec_eq_smul
        (cfc_mulVec_of_mulVec_eq_smul hB Real.log hub)
        (by simp : (1 : Matrix n n ℂ) *ᵥ ⇑(hτ.eigenvectorBasis j) =
          (1 : ℂ) • ⇑(hτ.eigenvectorBasis j))
    have h2 : ((1 : Matrix m m ℂ) ⊗ₖ cfc Real.log τ) *ᵥ w i j = (Real.log t : ℂ) • w i j := by
      simpa only [one_mul] using kronecker_mulVec_mul_of_mulVec_eq_smul
        (by simp : (1 : Matrix m m ℂ) *ᵥ ⇑(hB.eigenvectorBasis i) =
          (1 : ℂ) • ⇑(hB.eigenvectorBasis i))
        (cfc_mulVec_of_mulVec_eq_smul hτ Real.log hvt)
    rw [← mulVec_mulVec, add_mulVec, h1, h2, ← add_smul, ← Complex.ofReal_add, mulVec_smul]
  rw [hM₁, hM₂]
  by_cases hb : b = 0
  · have hAu : A *ᵥ ⇑(hB.eigenvectorBasis i) = 0 :=
      LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr
        (by rw [mulVecLin_apply, hub, hb, Complex.ofReal_zero, zero_smul])))
    rw [show (A ⊗ₖ τ) *ᵥ w i j = 0 by rw [kronecker_mulVec_mul, hAu]; ext; simp,
      smul_zero, smul_zero]
  · by_cases ht : t = 0
    · have hτv : τ *ᵥ ⇑(hτ.eigenvectorBasis j) = 0 := by
        rw [hvt, ht, Complex.ofReal_zero, zero_smul]
      rw [show (A ⊗ₖ τ) *ᵥ w i j = 0 by rw [kronecker_mulVec_mul, hτv]; ext; simp,
        smul_zero, smul_zero]
    · rw [Real.log_mul hb ht]

/-- Tensoring on the right with a density matrix `τ` leaves Umegaki relative entropy unchanged. -/
theorem relativeEntropy_kronecker_right_of_isDensityMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {τ : Matrix n n ℂ} (hτ : τ.IsDensityMatrix) :
    (ρ ⊗ₖ τ).relativeEntropy (σ ⊗ₖ τ) = ρ.relativeEntropy σ := by
  have hτ_ne : τ ≠ 0 := fun h0 ↦ by have h := hτ.trace; simp [h0] at h
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · rw [relativeEntropy_of_ker_le ((ker_kronecker_right_le_iff ρ σ hτ_ne).mpr hker),
      relativeEntropy_of_ker_le hker, mul_sub,
      kronecker_mul_cfc_log_kronecker hρ.isHermitian hτ.isHermitian le_rfl,
      kronecker_mul_cfc_log_kronecker hσ.isHermitian hτ.isHermitian hker]
    have halg :
        (ρ ⊗ₖ τ) * (cfc Real.log ρ ⊗ₖ (1 : Matrix n n ℂ) + (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log τ) -
          (ρ ⊗ₖ τ) * (cfc Real.log σ ⊗ₖ (1 : Matrix n n ℂ) +
            (1 : Matrix m m ℂ) ⊗ₖ cfc Real.log τ) =
          (ρ * (cfc Real.log ρ - cfc Real.log σ)) ⊗ₖ τ := by
      rw [mul_add, mul_add, add_sub_add_right_eq_sub, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.mul_one]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp [Matrix.mul_sub, sub_mul]
    rw [halg, trace_kronecker, hτ.trace, mul_one]
  · rw [relativeEntropy_of_not_ker_le (mt (ker_kronecker_right_le_iff ρ σ hτ_ne).mp hker),
      relativeEntropy_of_not_ker_le hker]

/-- Tensoring on the left with a density matrix `τ` leaves Umegaki relative entropy unchanged. -/
theorem relativeEntropy_kronecker_left_of_isDensityMatrix {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix m m ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {τ : Matrix n n ℂ} (hτ : τ.IsDensityMatrix) :
    (τ ⊗ₖ ρ).relativeEntropy (τ ⊗ₖ σ) = ρ.relativeEntropy σ := by
  rw [← submatrix_prodComm_kronecker ρ τ, ← submatrix_prodComm_kronecker σ τ,
    relativeEntropy_submatrix_equiv, relativeEntropy_kronecker_right_of_isDensityMatrix hρ hσ hτ]

end KroneckerInvariance

/-! ### Section 3: Regularization Limits and Joint Convexity of Relative Entropy -/

section JointConvexity

private lemma le_of_tendsto_nhds_zero {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto f (𝓝 0) (𝓝 a)) (hg : Tendsto g (𝓝 0) (𝓝 b))
    (hle : ∀ x : ℝ, 0 < x → f x ≤ g x) : a ≤ b :=
  le_of_tendsto_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hg.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (eventually_nhdsWithin_of_forall hle)

private lemma tendsto_vonNeumannEntropy_comp {α n : Type*} [TopologicalSpace α]
    [Fintype n] [DecidableEq n] {f : α → Matrix n n ℂ} {x : α}
    (hf : Continuous f) (hH : ∀ y, (f y).IsHermitian) :
    Tendsto (fun y ↦ (f y).vonNeumannEntropy) (𝓝 x) (𝓝 (f x).vonNeumannEntropy) :=
  (continuousOn_univ.mp (continuousOn_vonNeumannEntropy.comp hf.continuousOn
    fun y _ ↦ hH y)).tendsto x

private lemma isHermitian_add_smul_one {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix n n ℂ)).IsHermitian :=
  hA.add (isHermitian_one.smul (IsSelfAdjoint.all c))

private lemma posDef_add_smul_one {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 < c) :
    (A + c • (1 : Matrix n n ℂ)).PosDef := by
  simpa only [add_comm] using (PosDef.one.smul hc).add_posSemidef hA

private lemma relEntReal_eq_neg_vonNeumannEntropy_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (B : Matrix n n ℂ) :
    RCLike.re (A * (cfc Real.log A - cfc Real.log B)).trace =
      -A.vonNeumannEntropy - RCLike.re (A * cfc Real.log B).trace := by
  rw [mul_sub, trace_sub, map_sub, hA.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, neg_neg]

private lemma tendsto_relEntReal_add_smul_one_left {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (B : Matrix n n ℂ) :
    Tendsto (fun δ : ℝ ↦ RCLike.re
        ((A + δ • (1 : Matrix n n ℂ)) *
          (cfc Real.log (A + δ • (1 : Matrix n n ℂ)) - cfc Real.log B)).trace)
      (𝓝 0) (𝓝 (-A.vonNeumannEntropy - RCLike.re (A * cfc Real.log B).trace)) := by
  simp_rw [fun δ : ℝ ↦ relEntReal_eq_neg_vonNeumannEntropy_sub (isHermitian_add_smul_one hA δ) B]
  have hS := tendsto_vonNeumannEntropy_comp (f := fun δ : ℝ ↦ A + δ • (1 : Matrix n n ℂ)) (x := 0)
    (by fun_prop) (isHermitian_add_smul_one hA)
  have hL : Tendsto (fun δ : ℝ ↦ RCLike.re ((A + δ • (1 : Matrix n n ℂ)) * cfc Real.log B).trace)
      (𝓝 0) (𝓝 (RCLike.re (A * cfc Real.log B).trace)) := by
    simpa using (show Continuous (fun δ : ℝ ↦
      RCLike.re ((A + δ • (1 : Matrix n n ℂ)) * cfc Real.log B).trace) by fun_prop).tendsto 0
  simpa using hS.neg.sub hL

private lemma tendsto_re_trace_mul_cfc_log_add_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
    Tendsto (fun c : ℝ ↦ RCLike.re (A * cfc Real.log (B + c • (1 : Matrix n n ℂ))).trace)
      (𝓝 0) (𝓝 (RCLike.re (A * cfc Real.log B).trace)) := by
  have hexp (c : ℝ) :
      RCLike.re (A * cfc Real.log (B + c • (1 : Matrix n n ℂ))).trace =
        ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j + c) *
          ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    have hBc : B + c • (1 : Matrix n n ℂ) = cfc (fun x : ℝ ↦ x + c) B := by
      rw [cfc_add B (fun x : ℝ ↦ x) (fun _ : ℝ ↦ c)
          (B.finite_real_spectrum.continuousOn _) (B.finite_real_spectrum.continuousOn _),
        cfc_id' ℝ B hB.1.isSelfAdjoint, cfc_const c B hB.1.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    have hcfc : cfc Real.log (B + c • (1 : Matrix n n ℂ)) =
        cfc (fun x : ℝ ↦ Real.log (x + c)) B := by
      rw [hBc, ← cfc_comp' Real.log (fun x : ℝ ↦ x + c) B
        ((B.finite_real_spectrum.image (fun x : ℝ ↦ x + c)).continuousOn _)
        (B.finite_real_spectrum.continuousOn _) hB.1.isSelfAdjoint]
    rw [hcfc, show A * cfc (fun x : ℝ ↦ Real.log (x + c)) B =
        cfc (fun x : ℝ ↦ x) A * cfc (fun x : ℝ ↦ Real.log (x + c)) B by
      rw [cfc_id' ℝ A hA.1.isSelfAdjoint]]
    exact IsHermitian.re_trace_cfc_mul_cfc hA.1 hB.1 _ _
  have hexp0 : RCLike.re (A * cfc Real.log B).trace =
      ∑ i, ∑ j, hA.1.eigenvalues i * Real.log (hB.1.eigenvalues j) *
        ‖⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ‖ ^ 2 := by
    simpa only [zero_smul, add_zero] using hexp 0
  simp_rw [hexp, hexp0]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hij : ⟪hA.1.eigenvectorBasis i, hB.1.eigenvectorBasis j⟫_ℂ = 0
  · simp [hij]
  · by_cases hbj : hB.1.eigenvalues j = 0
    · simp [hA.1.eigenvalues_eq_zero_of_inner_ne_zero hB.1 hker hij hbj]
    · have hadd : Tendsto (fun c : ℝ ↦ hB.1.eigenvalues j + c) (𝓝 0) (𝓝 (hB.1.eigenvalues j)) := by
        simpa only [add_zero] using
          (show Continuous (fun c : ℝ ↦ hB.1.eigenvalues j + c) by fun_prop).tendsto 0
      exact (((Real.continuousAt_log hbj).tendsto.comp hadd).const_mul
        (hA.1.eigenvalues i)).mul_const _

/-- **Joint convexity of Umegaki relative entropy** on positive semidefinite matrices: for
`ρ₁, ρ₂, σ₁, σ₂ ≥ 0` and weights `a, b ≥ 0` with `a + b = 1`,
`D(a ρ₁ + b ρ₂ ‖ a σ₁ + b σ₂) ≤ a D(ρ₁ ‖ σ₁) + b D(ρ₂ ‖ σ₂)` in `EReal`. -/
theorem PosSemidef.jointConvex_relativeEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {ρ₁ ρ₂ σ₁ σ₂ : Matrix n n ℂ}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef) (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a • ρ₁ + b • ρ₂).relativeEntropy (a • σ₁ + b • σ₂) ≤
      (a : EReal) * ρ₁.relativeEntropy σ₁ + (b : EReal) * ρ₂.relativeEntropy σ₂ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  by_cases hker₁ : LinearMap.ker σ₁.mulVecLin ≤ LinearMap.ker ρ₁.mulVecLin
  · by_cases hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
    · set ρ := a • ρ₁ + b • ρ₂
      set σ := a • σ₁ + b • σ₂
      have hρ : ρ.PosSemidef := (hρ₁.smul ha_pos.le).add (hρ₂.smul hb_pos.le)
      have hσ : σ.PosSemidef := (hσ₁.smul ha_pos.le).add (hσ₂.smul hb_pos.le)
      have hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
        intro v hv
        rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
        have hv₁ := (hσ₁.smul ha_pos.le).mulVec_eq_zero_of_posSemidef_sub
          (by simpa [σ] using hσ₂.smul hb_pos.le) hv
        have hv₂ := (hσ₂.smul hb_pos.le).mulVec_eq_zero_of_posSemidef_sub
          (by simpa [σ] using hσ₁.smul ha_pos.le) hv
        rw [smul_mulVec, smul_eq_zero] at hv₁ hv₂
        have hρv₁ : ρ₁ *ᵥ v = 0 :=
          LinearMap.mem_ker.mp (hker₁ (LinearMap.mem_ker.mpr (hv₁.resolve_left ha_pos.ne')))
        have hρv₂ : ρ₂ *ᵥ v = 0 :=
          LinearMap.mem_ker.mp (hker₂ (LinearMap.mem_ker.mpr (hv₂.resolve_left hb_pos.ne')))
        simp [ρ, add_mulVec, smul_mulVec, hρv₁, hρv₂]
      rw [hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
        hρ₁.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₁,
        hρ₂.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker₂,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_tendsto_nhds_zero
        (tendsto_const_nhds.sub (tendsto_re_trace_mul_cfc_log_add_smul_one hρ hσ hker))
        (((tendsto_const_nhds.sub
            (tendsto_re_trace_mul_cfc_log_add_smul_one hρ₁ hσ₁ hker₁)).const_mul a).add
          ((tendsto_const_nhds.sub
            (tendsto_re_trace_mul_cfc_log_add_smul_one hρ₂ hσ₂ hker₂)).const_mul b))
        fun ε hε ↦ ?_
      refine le_of_tendsto_nhds_zero
        (tendsto_relEntReal_add_smul_one_left hρ.isHermitian (σ + ε • 1))
        (((tendsto_relEntReal_add_smul_one_left hρ₁.isHermitian (σ₁ + ε • 1)).const_mul a).add
          ((tendsto_relEntReal_add_smul_one_left hρ₂.isHermitian (σ₂ + ε • 1)).const_mul b))
        fun δ hδ ↦ ?_
      have hcomb_ρ : a • (ρ₁ + δ • (1 : Matrix n n ℂ)) + b • (ρ₂ + δ • 1) = ρ + δ • 1 := by
        dsimp only [ρ]; rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      have hcomb_σ : a • (σ₁ + ε • (1 : Matrix n n ℂ)) + b • (σ₂ + ε • 1) = σ + ε • 1 := by
        dsimp only [σ]; rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      simpa only [hcomb_ρ, hcomb_σ] using
        jointConvex_re_relativeEntropy_posDef
          (posDef_add_smul_one hρ₁ hδ) (posDef_add_smul_one hρ₂ hδ)
          (posDef_add_smul_one hσ₁ hε) (posDef_add_smul_one hσ₂ hε) ha_pos.le hb_pos.le hab
    · rw [relativeEntropy_of_ker_le hker₁, ← EReal.coe_mul, relativeEntropy_of_not_ker_le hker₂,
        EReal.coe_mul_top_of_pos hb_pos, EReal.coe_add_top]
      exact le_top
  · rw [relativeEntropy_of_not_ker_le hker₁, EReal.coe_mul_top_of_pos ha_pos]
    by_cases hker₂ : LinearMap.ker σ₂.mulVecLin ≤ LinearMap.ker ρ₂.mulVecLin
    · rw [relativeEntropy_of_ker_le hker₂, ← EReal.coe_mul, EReal.top_add_coe]
      exact le_top
    · rw [relativeEntropy_of_not_ker_le hker₂, EReal.coe_mul_top_of_pos hb_pos, EReal.top_add_top]
      exact le_top

end JointConvexity

/-! ### Section 4: Weyl–Heisenberg Twirling and Monotonicity under Partial Trace -/

section PartialTraceMonotonicity

private lemma sum_weylHeisenberg_conj {d : ℕ} [NeZero d] (X : Matrix (ZMod d) (ZMod d) ℂ) :
    ∑ uv : ZMod d × ZMod d,
        weylHeisenberg uv.1 uv.2 * X * (weylHeisenberg uv.1 uv.2)ᴴ =
      ((d : ℂ) * X.trace) • (1 : Matrix (ZMod d) (ZMod d) ℂ) := by
  have hterm (u v y₁ y₂ : ZMod d) :
      (weylHeisenberg u v * X * (weylHeisenberg u v)ᴴ) y₁ y₂ =
        X (y₁ - u) (y₂ - u) * WeylHeisenberg.rootOfUnity ((y₁ - y₂) * v) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (y₂ - u)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (y₁ - u)]
      · simp only [conjTranspose_apply, weylHeisenberg_apply, sub_add_cancel, ↓reduceIte,
          WeylHeisenberg.rootOfUnity_star]
        calc (WeylHeisenberg.rootOfUnity (v * (y₁ - u)) * X (y₁ - u) (y₂ - u)) *
              WeylHeisenberg.rootOfUnity (-(v * (y₂ - u)))
            = X (y₁ - u) (y₂ - u) *
                (WeylHeisenberg.rootOfUnity (v * (y₁ - u)) *
                  WeylHeisenberg.rootOfUnity (-(v * (y₂ - u)))) := by ring
          _ = X (y₁ - u) (y₂ - u) * WeylHeisenberg.rootOfUnity ((y₁ - y₂) * v) := by
            rw [← WeylHeisenberg.rootOfUnity_add]; congr 2; ring
      · intro x₁ _ hx₁
        simp [weylHeisenberg_apply, show y₁ ≠ x₁ + u from fun h ↦ hx₁ (by linear_combination -h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x₂ _ hx₂
      simp [weylHeisenberg_apply, show y₂ ≠ x₂ + u from fun h ↦ hx₂ (by linear_combination -h)]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hroot_sum (w : ZMod d) :
      ∑ v : ZMod d, WeylHeisenberg.rootOfUnity (w * v) = if w = 0 then (d : ℂ) else 0 := by
    simpa [Matrix.trace, weylHeisenberg_apply] using trace_weylHeisenberg (p := d) 0 w
  ext y₁ y₂
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, hterm, ← Finset.mul_sum,
    hroot_sum (y₁ - y₂), Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [sub_self, ↓reduceIte, mul_one, ← Finset.sum_mul]
    rw [Fintype.sum_equiv (Equiv.subLeft y₁)
      (fun u ↦ X (y₁ - u) (y₁ - u)) (fun z ↦ X z z) fun _ ↦ rfl, mul_comm, Matrix.trace]
    rfl
  · simp [sub_ne_zero.mpr hy, hy]

private lemma sum_one_kronecker_weylHeisenberg_conj {m : Type*} [Fintype m] [DecidableEq m]
    {d : ℕ} [NeZero d] (M : Matrix (m × ZMod d) (m × ZMod d) ℂ) :
    ∑ uv : ZMod d × ZMod d,
        ((d ^ 2 : ℝ)⁻¹) •
          (((1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg uv.1 uv.2) * M *
            ((1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg uv.1 uv.2)ᴴ) =
      M.partialTraceRight ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (ZMod d) (ZMod d) ℂ)) := by
  have hblock (u v : ZMod d) (i j : m) (y₁ y₂ : ZMod d) :
      (((1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg u v) * M *
          ((1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg u v)ᴴ) (i, y₁) (j, y₂) =
        (weylHeisenberg u v * M.submatrix (i, ·) (j, ·) * (weylHeisenberg u v)ᴴ) y₁ y₂ := by
    have hleft (a : m) (x₁ : ZMod d) (b : m) (x₂ : ZMod d) :
        (((1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg u v) * M) (a, x₁) (b, x₂) =
          ∑ z : ZMod d, weylHeisenberg u v x₁ z * M (a, z) (b, x₂) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hleft, conjTranspose_apply,
      kronecker_apply, Matrix.one_apply, submatrix_apply]
    rw [Finset.sum_eq_single j]
    · simp [Finset.sum_mul, mul_assoc]
    · intro c _ hcj; simp [hcj.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ext ⟨i, y₁⟩ ⟨j, y₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, hblock, ← Finset.smul_sum]
  have hsum_ij := congr_fun₂ (sum_weylHeisenberg_conj (M.submatrix (i, ·) (j, ·))) y₁ y₂
  simp only [Matrix.sum_apply] at hsum_ij
  have htr_ij : (M.submatrix (i, ·) (j, ·)).trace = M.partialTraceRight i j := by
    simp [Matrix.trace, partialTraceRight_apply]
  rw [hsum_ij, htr_ij]
  simp only [kronecker_apply, Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
  by_cases hy : y₁ = y₂
  · subst hy
    simp only [↓reduceIte, mul_one, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
    have hscalar (z : ℂ) : ((d : ℂ) ^ 2)⁻¹ * ((d : ℂ) * z) = z * (d : ℂ)⁻¹ := by
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      field_simp [hdC]
    exact hscalar (M.partialTraceRight i j)
  · simp [hy]

private lemma posDef_conj_of_mul_conjTranspose_self {k : Type*} [Fintype k] [DecidableEq k]
    {U : Matrix k k ℂ} (hU : U * Uᴴ = 1) {M : Matrix k k ℂ} (hM : M.PosDef) :
    (U * M * Uᴴ).PosDef := by
  have hHerm : (U * M * Uᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hM.isHermitian.eq,
      Matrix.mul_assoc]
  refine PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hx' : Uᴴ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
    simpa [mulVec_mulVec, hU, one_mulVec] using congrArg (U *ᵥ ·) h0
  have hvec : star x ᵥ* U = star (Uᴴ *ᵥ x) := by
    ext i; simp [vecMul, dotProduct, mulVec, conjTranspose_apply, star_sum, mul_comm]
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvec]
  exact hM.dotProduct_mulVec_pos hx'

private lemma posDef_partialTraceRight {m n : Type*} [Finite m]
    [Fintype n] [Nonempty n] {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosDef) :
    M.partialTraceRight.PosDef := by
  classical
  cases nonempty_fintype m
  have hblock (y : n) : (M.submatrix (·, y) (·, y)).PosDef :=
    hM.submatrix fun a b hab ↦ (Prod.ext_iff.mp hab).1
  rw [show M.partialTraceRight = ∑ y : n, M.submatrix (·, y) (·, y) from by
    ext i j; simp [partialTraceRight_apply, Matrix.sum_apply]]
  refine PosDef.of_dotProduct_mulVec_pos (by
      rw [IsHermitian, conjTranspose_sum]
      exact Finset.sum_congr rfl fun y _ ↦ (hblock y).isHermitian.eq) fun x hx ↦ ?_
  simp only [sum_mulVec, dotProduct_sum]
  exact Finset.sum_pos (fun y _ ↦ (hblock y).dotProduct_mulVec_pos hx) Finset.univ_nonempty

private lemma relativeEntropy_partialTraceRight_le_of_posDef {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosDef) (hσ : σ.PosDef) :
    ρ.partialTraceRight.relativeEntropy σ.partialTraceRight ≤ ρ.relativeEntropy σ := by
  set d := Fintype.card n
  have hd_ne : d ≠ 0 := Fintype.card_ne_zero
  let instNeZero : NeZero d := ⟨hd_ne⟩
  let eN : n ≃ ZMod d := Fintype.equivOfCardEq (ZMod.card d).symm
  let eMN : m × n ≃ m × ZMod d := (Equiv.refl m).prodCongr eN
  set ρZ : Matrix (m × ZMod d) (m × ZMod d) ℂ := ρ.submatrix eMN.symm eMN.symm
  set σZ : Matrix (m × ZMod d) (m × ZMod d) ℂ := σ.submatrix eMN.symm eMN.symm
  have hpt_eq (M : Matrix (m × n) (m × n) ℂ) :
      (M.submatrix eMN.symm eMN.symm).partialTraceRight = M.partialTraceRight := by
    ext i j
    simp only [partialTraceRight_apply, submatrix_apply, eMN, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply]
    exact Equiv.sum_comp eN.symm fun y ↦ M (i, y) (j, y)
  set U : ZMod d × ZMod d → Matrix (m × ZMod d) (m × ZMod d) ℂ :=
    fun uv ↦ (1 : Matrix m m ℂ) ⊗ₖ weylHeisenberg uv.1 uv.2
  have hU_left (uv : ZMod d × ZMod d) : (U uv)ᴴ * U uv = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      weylHeisenberg_conjTranspose_mul_self, one_kronecker_one]
  have hU_right (uv : ZMod d × ZMod d) : U uv * (U uv)ᴴ = 1 := by
    dsimp only [U]
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one,
      weylHeisenberg_mul_conjTranspose_self, one_kronecker_one]
  let w : ZMod d × ZMod d → ℝ := fun _ ↦ (d ^ 2 : ℝ)⁻¹
  have hw0 : ∀ uv ∈ (Finset.univ : Finset (ZMod d × ZMod d)), 0 ≤ w uv :=
    fun _ _ ↦ by dsimp [w]; positivity
  have hw1 : ∑ uv ∈ (Finset.univ : Finset (ZMod d × ZMod d)), w uv = 1 := by
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; rw [← sq]; exact mul_inv_cancel₀ (pow_ne_zero 2 hdR)
  set τ : Matrix (ZMod d) (ZMod d) ℂ := (d : ℝ)⁻¹ • (1 : Matrix (ZMod d) (ZMod d) ℂ)
  have hτ_dens : τ.IsDensityMatrix := by
    simpa [τ, ZMod.card d] using (isDensityMatrix_inv_card_smul_one (𝕜 := ℂ) (m := ZMod d))
  have hτ_pd : τ.PosDef := by
    simpa [τ, ZMod.card d] using (posDef_inv_card_smul_one (𝕜 := ℂ) (m := ZMod d))
  let p : ZMod d × ZMod d →
      Matrix (m × ZMod d) (m × ZMod d) ℂ × Matrix (m × ZMod d) (m × ZMod d) ℂ :=
    fun uv ↦ (U uv * ρZ * (U uv)ᴴ, U uv * σZ * (U uv)ᴴ)
  have hjensen := (convexOn_re_relativeEntropy_posDef (𝕜 := ℂ) (n := m × ZMod d)).map_sum_le
    (p := p) hw0 hw1 fun uv _ ↦
      ⟨posDef_conj_of_mul_conjTranspose_self (hU_right uv) (hρ.submatrix eMN.symm.injective),
        posDef_conj_of_mul_conjTranspose_self (hU_right uv) (hσ.submatrix eMN.symm.injective)⟩
  have hfst : (∑ uv : ZMod d × ZMod d, w uv • p uv).1 = ρ.partialTraceRight ⊗ₖ τ := by
    rw [Prod.fst_sum]; dsimp [w, p, U, τ]
    rw [sum_one_kronecker_weylHeisenberg_conj, hpt_eq ρ]
  have hsnd : (∑ uv : ZMod d × ZMod d, w uv • p uv).2 = σ.partialTraceRight ⊗ₖ τ := by
    rw [Prod.snd_sum]; dsimp [w, p, U, τ]
    rw [sum_one_kronecker_weylHeisenberg_conj, hpt_eq σ]
  rw [hfst, hsnd] at hjensen
  have hterm_eq (uv : ZMod d × ZMod d) :
      RCLike.re ((p uv).1 * (cfc Real.log (p uv).1 - cfc Real.log (p uv).2)).trace =
        RCLike.re (ρ * (cfc Real.log ρ - cfc Real.log σ)).trace := by
    have hrel : (p uv).1.relativeEntropy (p uv).2 = ρ.relativeEntropy σ := by
      dsimp only [p]
      rw [relativeEntropy_conj_of_conjTranspose_mul_self (hU_left uv),
        relativeEntropy_submatrix_equiv]
    rwa [relativeEntropy_of_posDef (posDef_conj_of_mul_conjTranspose_self (hU_right uv)
        (hσ.submatrix eMN.symm.injective)),
      relativeEntropy_of_posDef hσ, EReal.coe_eq_coe_iff] at hrel
  simp_rw [hterm_eq, smul_eq_mul, ← Finset.sum_mul, hw1, one_mul] at hjensen
  rw [← relativeEntropy_kronecker_right_of_isDensityMatrix
      hρ.posSemidef.partialTraceRight hσ.posSemidef.partialTraceRight hτ_dens,
    relativeEntropy_of_posDef ((posDef_partialTraceRight hσ).kronecker hτ_pd),
    relativeEntropy_of_posDef hσ, EReal.coe_le_coe_iff]
  exact hjensen

private lemma ker_partialTraceRight_le {m n : Type*} [Fintype m] [Fintype n]
    {ρ σ : Matrix (m × n) (m × n) ℂ} (hσ : σ.PosSemidef)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin) :
    LinearMap.ker σ.partialTraceRight.mulVecLin ≤
      LinearMap.ker ρ.partialTraceRight.mulVecLin := by
  classical
  intro x hx
  rw [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
  let v (y : n) : m × n → ℂ := fun pq ↦ if pq.2 = y then x pq.1 else 0
  have hquad_sum : ∑ y : n, RCLike.re (star (v y) ⬝ᵥ σ *ᵥ v y) =
      RCLike.re (star x ⬝ᵥ σ.partialTraceRight *ᵥ x) := by
    rw [← map_sum]; congr 1
    have hterm (y : n) : star (v y) ⬝ᵥ σ *ᵥ v y =
        ∑ i : m, star (x i) * ∑ j : m, σ (i, y) (j, y) * x j := by
      simp only [v, dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, apply_ite star,
        star_zero, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    simp_rw [hterm]; rw [Finset.sum_comm]
    simp only [dotProduct, mulVec, partialTraceRight_apply, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [hx, dotProduct_zero, map_zero] at hquad_sum
  have hv_zero (y : n) : σ *ᵥ v y = 0 := by
    have hre0 := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦ hσ.re_dotProduct_nonneg (v y')).mp
      hquad_sum y (Finset.mem_univ y)
    exact hσ.dotProduct_mulVec_zero_iff.mp
      (Complex.ext hre0 (hσ.1.im_star_dotProduct_mulVec_self (v y)))
  have hρv_zero (y : n) : ρ *ᵥ v y = 0 := by
    simpa only [LinearMap.mem_ker, mulVecLin_apply] using
      hker (by simpa only [LinearMap.mem_ker, mulVecLin_apply] using hv_zero y)
  ext i
  have hrow (y : n) : ∑ j : m, ρ (i, y) (j, y) * x j = (ρ *ᵥ v y) (i, y) := by
    simp only [v, mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [mulVec, dotProduct, partialTraceRight_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp_rw [hrow, hρv_zero, Pi.zero_apply, Finset.sum_const_zero]

/-- **Data Processing Inequality for Umegaki relative entropy under `partialTraceRight`**: for
positive semidefinite bipartite matrices `ρ, σ : Matrix (m × n) (m × n) ℂ`,
`D(Tr₂ ρ ‖ Tr₂ σ) ≤ D(ρ ‖ σ)`. -/
private theorem PosSemidef.relativeEntropy_partialTraceRight_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ρ.partialTraceRight.relativeEntropy σ.partialTraceRight ≤ ρ.relativeEntropy σ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim ρ 0, Subsingleton.elim σ 0]; simp
  by_cases hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker ρ.mulVecLin
  · have hker_pt := ker_partialTraceRight_le hσ hker
    rw [hρ.partialTraceRight.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker_pt,
      hρ.isHermitian.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, EReal.coe_le_coe_iff]
    set cN : ℝ := (Fintype.card n : ℝ)
    have hcN_pos : 0 < cN := Nat.cast_pos.mpr Fintype.card_pos
    have hpt_shift (M : Matrix (m × n) (m × n) ℂ) (t : ℝ) :
        (M + t • (1 : Matrix (m × n) (m × n) ℂ)).partialTraceRight =
          M.partialTraceRight + (cN * t) • (1 : Matrix m m ℂ) := by
      rw [partialTraceRight_add, partialTraceRight_smul, partialTraceRight_one]
      ext i j; simp [cN, Complex.real_smul]; ring
    have hscale : Continuous (fun s : ℝ ↦ cN * s) := by fun_prop
    refine le_of_tendsto_nhds_zero
      (tendsto_const_nhds.sub ((tendsto_re_trace_mul_cfc_log_add_smul_one hρ.partialTraceRight
        hσ.partialTraceRight hker_pt).comp (by simpa using hscale.tendsto 0)))
      (tendsto_const_nhds.sub (tendsto_re_trace_mul_cfc_log_add_smul_one hρ hσ hker))
      fun ε hε ↦ ?_
    refine le_of_tendsto_nhds_zero
      ((tendsto_relEntReal_add_smul_one_left hρ.partialTraceRight.isHermitian
        (σ.partialTraceRight + (cN * ε) • 1)).comp (by simpa using hscale.tendsto 0))
      (tendsto_relEntReal_add_smul_one_left hρ.isHermitian (σ + ε • 1))
      fun δ hδ ↦ ?_
    have hpd := relativeEntropy_partialTraceRight_le_of_posDef
      (posDef_add_smul_one hρ hδ) (posDef_add_smul_one hσ hε)
    rwa [hpt_shift ρ δ, hpt_shift σ ε,
      relativeEntropy_of_posDef (posDef_add_smul_one hσ.partialTraceRight (mul_pos hcN_pos hε)),
      relativeEntropy_of_posDef (posDef_add_smul_one hσ hε), EReal.coe_le_coe_iff] at hpd
  · rw [relativeEntropy_of_not_ker_le hker]; exact le_top

private lemma partialTraceLeft_eq_partialTraceRight_submatrix {R m n : Type*} [AddCommMonoid R]
    [Fintype m] (Y : Matrix (m × n) (m × n) R) :
    Y.partialTraceLeft =
      (Y.submatrix (Equiv.prodComm n m) (Equiv.prodComm n m)).partialTraceRight := by
  ext i j; simp [partialTraceLeft_apply, partialTraceRight_apply]

/-- **Data Processing Inequality for Umegaki relative entropy under `partialTraceLeft`**: for
positive semidefinite bipartite matrices `ρ, σ : Matrix (m × n) (m × n) ℂ`,
`D(Tr₁ ρ ‖ Tr₁ σ) ≤ D(ρ ‖ σ)`. -/
private theorem PosSemidef.relativeEntropy_partialTraceLeft_le {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {ρ σ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ρ.partialTraceLeft.relativeEntropy σ.partialTraceLeft ≤ ρ.relativeEntropy σ := by
  rw [partialTraceLeft_eq_partialTraceRight_submatrix ρ,
    partialTraceLeft_eq_partialTraceRight_submatrix σ]
  exact ((hρ.submatrix (Equiv.prodComm n m)).relativeEntropy_partialTraceRight_le
    (hσ.submatrix (Equiv.prodComm n m))).trans_eq
    (relativeEntropy_submatrix_equiv (Equiv.prodComm n m) ρ σ)

end PartialTraceMonotonicity

/-! ### Section 5: Quantum Conditional Mutual Information -/

section ConditionalMutualInfo

/-- The **quantum conditional mutual information**
`I(A : C | B)_ρ = S(AB) + S(BC) - S(ABC) - S(B)` of a tripartite matrix
`ρ : Matrix (m × n × k) (m × n × k) ℂ`. -/
def quantumCondMutualInfo {m n k : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (ρ : Matrix (m × n × k) (m × n × k) ℂ) : ℝ :=
  (ρ.submatrix (Equiv.prodAssoc m n k)
      (Equiv.prodAssoc m n k)).partialTraceRight.vonNeumannEntropy +
    ρ.partialTraceLeft.vonNeumannEntropy -
    ρ.vonNeumannEntropy -
    ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy

/-- Definitional expansion of `Matrix.quantumCondMutualInfo`. -/
theorem quantumCondMutualInfo_def {m n k : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (ρ : Matrix (m × n × k) (m × n × k) ℂ) :
    quantumCondMutualInfo ρ =
      (ρ.submatrix (Equiv.prodAssoc m n k)
          (Equiv.prodAssoc m n k)).partialTraceRight.vonNeumannEntropy +
        ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy -
        ρ.partialTraceLeft.partialTraceRight.vonNeumannEntropy := by rfl

/-- Quantum conditional mutual information `I(A : C | B)_ρ` is nonnegative for every positive
semidefinite tripartite matrix `ρ`. -/
theorem PosSemidef.quantumCondMutualInfo_nonneg {m n k : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (m × n × k) (m × n × k) ℂ} (hρ : ρ.PosSemidef) :
    0 ≤ ρ.quantumCondMutualInfo := by
  rw [quantumCondMutualInfo_def]
  linarith [hρ.strongSubadditivity]

end ConditionalMutualInfo

/-! ### Section 6: Holevo Information and Data Processing -/

section HolevoInformation

/-- The **Holevo information** `χ({p_i, ρ_i}_{i ∈ s}) = S(∑_{i ∈ s} p_i ρ_i) - ∑_{i ∈ s} p_i S(ρ_i)`
of a finite ensemble of matrices `ρ : ι → Matrix m m ℂ` with real weights `p : ι → ℝ`. -/
def holevoInfo {ι m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) (p : ι → ℝ) (ρ : ι → Matrix m m ℂ) : ℝ :=
  (∑ i ∈ s, p i • ρ i).vonNeumannEntropy - ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy

/-- Definitional expansion of `Matrix.holevoInfo`. -/
theorem holevoInfo_def {ι m : Type*} [Fintype m] [DecidableEq m]
    (s : Finset ι) (p : ι → ℝ) (ρ : ι → Matrix m m ℂ) :
    holevoInfo s p ρ =
      (∑ i ∈ s, p i • ρ i).vonNeumannEntropy - ∑ i ∈ s, p i * (ρ i).vonNeumannEntropy := by rfl

/-- Nonnegativity of `Matrix.holevoInfo` for nonnegative weights summing to `1` and positive
semidefinite states. -/
theorem holevoInfo_nonneg {ι m : Type*} [Fintype m] [DecidableEq m]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix m m ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1) (hρ : ∀ i ∈ s, (ρ i).PosSemidef) :
    0 ≤ holevoInfo s p ρ := by
  rw [holevoInfo_def, sub_nonneg]
  exact sum_mul_vonNeumannEntropy_le s hp hp1 hρ

private lemma ker_sum_smul_le_of_pos {ι m : Type*} [Fintype m]
    {s : Finset ι} {p : ι → ℝ} {σ : ι → Matrix m m ℂ}
    (hp : ∀ j ∈ s, 0 ≤ p j) (hσ : ∀ j ∈ s, (σ j).PosSemidef)
    {i : ι} (hi : i ∈ s) (hpi : 0 < p i) :
    LinearMap.ker (∑ j ∈ s, p j • σ j).mulVecLin ≤ LinearMap.ker (σ i).mulVecLin := by
  classical
  intro v hv
  rw [LinearMap.mem_ker, mulVecLin_apply] at hv ⊢
  have hrest : ((∑ j ∈ s, p j • σ j) - p i • σ i).PosSemidef := by
    rw [← eq_sub_of_add_eq' (Finset.add_sum_erase s (fun j ↦ p j • σ j) hi)]
    exact posSemidef_sum _ fun j hj ↦
      (hσ j (Finset.mem_of_mem_erase hj)).smul (hp j (Finset.mem_of_mem_erase hj))
  have hsmul := ((hσ i hi).smul hpi.le).mulVec_eq_zero_of_posSemidef_sub hrest hv
  rw [smul_mulVec, smul_eq_zero] at hsmul
  exact hsmul.resolve_left hpi.ne'

private lemma sum_filter_pos_smul {ι M : Type*} [AddCommMonoid M] [Module ℝ M]
    {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (f : ι → M) :
    ∑ i ∈ s.filter (fun i ↦ 0 < p i), p i • f i = ∑ i ∈ s, p i • f i := by
  have hzero : ∑ i ∈ s.filter (fun i ↦ ¬ 0 < p i), p i • f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [le_antisymm (not_lt.mp (Finset.mem_filter.mp hi).2)
        (hp i (Finset.mem_filter.mp hi).1), zero_smul]
  conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ 0 < p i), hzero, add_zero]

private lemma holevoInfo_eq_sum_filter_pos_relEnt {ι m : Type*} [Fintype m] [DecidableEq m]
    {s : Finset ι} {p : ι → ℝ} {σ : ι → Matrix m m ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hσ : ∀ i ∈ s, (σ i).PosSemidef) :
    holevoInfo s p σ =
      ∑ i ∈ s.filter (fun i ↦ 0 < p i),
        p i * RCLike.re ((σ i) *
          (cfc Real.log (σ i) - cfc Real.log (∑ j ∈ s, p j • σ j))).trace := by
  set avg := ∑ j ∈ s, p j • σ j
  have havg : avg.PosSemidef := posSemidef_sum s fun j hj ↦ (hσ j hj).smul (hp j hj)
  have hterm (i : ι) (hi : i ∈ s.filter (fun i ↦ 0 < p i)) :
      p i * RCLike.re ((σ i) * (cfc Real.log (σ i) - cfc Real.log avg)).trace =
        -RCLike.re ((p i • σ i) * cfc Real.log avg).trace - p i * (σ i).vonNeumannEntropy := by
    rw [relEntReal_eq_neg_vonNeumannEntropy_sub (hσ i (Finset.mem_filter.mp hi).1).isHermitian avg,
      smul_mul_assoc, trace_smul, RCLike.smul_re]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    show ∑ i ∈ s.filter (fun i ↦ 0 < p i), p i * (σ i).vonNeumannEntropy =
      ∑ i ∈ s, p i * (σ i).vonNeumannEntropy by
      simpa only [smul_eq_mul] using sum_filter_pos_smul hp fun i ↦ (σ i).vonNeumannEntropy,
    Finset.sum_neg_distrib, ← map_sum, ← trace_sum, ← Finset.sum_mul, sum_filter_pos_smul hp σ,
    ← havg.isHermitian.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, holevoInfo_def]

/-- **Data Processing Inequality for Holevo information under `partialTraceRight`**: discarding the
second subsystem cannot increase the Holevo information of a density-matrix ensemble. -/
theorem holevoInfo_partialTraceRight_le {ι m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix (m × n) (m × n) ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoInfo s p (fun i ↦ (ρ i).partialTraceRight) ≤ holevoInfo s p ρ := by
  obtain ⟨i₀, hi₀, _⟩ : ∃ i ∈ s, 0 < p i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i ∈ s, p i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ le_antisymm (hall i hi) (hp i hi)
    exact zero_ne_one (h0.symm.trans hp1)
  have _ : Nonempty (m × n) := (hρ i₀ hi₀).nonempty
  have hρ_psd : ∀ i ∈ s, (ρ i).PosSemidef := fun i hi ↦ (hρ i hi).posSemidef
  have hpt_psd : ∀ i ∈ s, (ρ i).partialTraceRight.PosSemidef :=
    fun i hi ↦ (hρ_psd i hi).partialTraceRight
  have hpt_sum : ∑ j ∈ s, p j • (ρ j).partialTraceRight =
      (∑ j ∈ s, p j • ρ j).partialTraceRight := by
    ext a b
    simp only [partialTraceRight_apply, Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum]
    exact Finset.sum_comm
  rw [holevoInfo_eq_sum_filter_pos_relEnt hp hpt_psd,
    holevoInfo_eq_sum_filter_pos_relEnt hp hρ_psd]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  obtain ⟨his, hpi⟩ := Finset.mem_filter.mp hi
  have havg_psd : (∑ j ∈ s, p j • ρ j).PosSemidef :=
    posSemidef_sum s fun j hj ↦ (hρ_psd j hj).smul (hp j hj)
  have hdpi := (hρ_psd i his).relativeEntropy_partialTraceRight_le havg_psd
  rw [← hpt_sum, relativeEntropy_of_ker_le (ker_sum_smul_le_of_pos hp hpt_psd his hpi),
    relativeEntropy_of_ker_le (ker_sum_smul_le_of_pos hp hρ_psd his hpi),
    EReal.coe_le_coe_iff] at hdpi
  exact mul_le_mul_of_nonneg_left hdpi hpi.le

/-- **Data Processing Inequality for Holevo information under `partialTraceLeft`**: discarding the
first subsystem cannot increase the Holevo information of a density-matrix ensemble. -/
theorem holevoInfo_partialTraceLeft_le {ι m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {s : Finset ι} {p : ι → ℝ} {ρ : ι → Matrix (m × n) (m × n) ℂ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, (ρ i).IsDensityMatrix) :
    holevoInfo s p (fun i ↦ (ρ i).partialTraceLeft) ≤ holevoInfo s p ρ := by
  let e := Equiv.prodComm n m
  let ρ' : ι → Matrix (n × m) (n × m) ℂ := fun i ↦ (ρ i).submatrix e e
  have hρ' : ∀ i ∈ s, (ρ' i).IsDensityMatrix :=
    fun i hi ↦ (isDensityMatrix_submatrix_equiv e).mpr (hρ i hi)
  have hpt : (fun i ↦ (ρ i).partialTraceLeft) = fun i ↦ (ρ' i).partialTraceRight :=
    funext fun i ↦ partialTraceLeft_eq_partialTraceRight_submatrix (ρ i)
  have hsum_sub : ∑ i ∈ s, p i • ρ' i = (∑ i ∈ s, p i • ρ i).submatrix e e := by
    ext a b; simp [ρ', Matrix.sum_apply]
  have hrhs : holevoInfo s p ρ' = holevoInfo s p ρ := by
    simp only [holevoInfo_def, hsum_sub, vonNeumannEntropy_submatrix_equiv]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [ρ']; rw [vonNeumannEntropy_submatrix_equiv]
  rw [hpt, ← hrhs]
  exact holevoInfo_partialTraceRight_le hp hp1 hρ'

end HolevoInformation

/-! ### Section 7: Explicit Tripartite Qubit Strict Witness -/

section Witness

private lemma vonNeumannEntropy_eq_zero_of_mul_self_eq {m : Type*} [Fintype m] [DecidableEq m]
    {P : Matrix m m ℂ} (hP : P.IsHermitian) (hidem : P * P = P) :
    P.vonNeumannEntropy = 0 := by
  rw [hP.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set u : m → ℂ := ⇑(hP.eigenvectorBasis i)
  set lam : ℝ := hP.eigenvalues i
  have hu : P *ᵥ u = (lam : ℂ) • u := by
    ext j; simpa [u, lam, Complex.real_smul] using congr_fun (hP.mulVec_eigenvectorBasis i) j
  have hu2 : (P * P) *ᵥ u = ((lam ^ 2 : ℝ) : ℂ) • u := by
    rw [← mulVec_mulVec, hu, mulVec_smul, hu, smul_smul, sq, Complex.ofReal_mul]
  rw [hidem, hu] at hu2
  have hu_ne : u ≠ 0 := fun h0 ↦
    hP.eigenvectorBasis.orthonormal.ne_zero i (by ext j; exact congr_fun h0 j)
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := Function.ne_iff.mp hu_ne
  have hlam_j := congr_fun hu2 j
  simp only [Pi.smul_apply, smul_eq_mul] at hlam_j
  have hsub : lam * (lam - 1) = 0 := by
    have hr : lam ^ 2 = lam := Complex.ofReal_injective (mul_right_cancel₀ hj hlam_j.symm)
    linarith
  rcases mul_eq_zero.mp hsub with h0 | h1
  · simp [h0]
  · simp [sub_eq_zero.mp h1]

private lemma vonNeumannEntropy_eq_log_two_of_two_smul_idem {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix m m ℂ} (hQ : Q.IsHermitian) (htr : Q.trace = 1)
    (hidem : ((2 : ℝ) • Q) * ((2 : ℝ) • Q) = (2 : ℝ) • Q) :
    Q.vonNeumannEntropy = Real.log 2 := by
  have h2Q : ((2 : ℝ) • Q).IsHermitian := hQ.smul (IsSelfAdjoint.all 2)
  have h0 : ((2 : ℝ) • Q).vonNeumannEntropy = 0 :=
    vonNeumannEntropy_eq_zero_of_mul_self_eq h2Q hidem
  rw [hQ.vonNeumannEntropy_smul 2, htr, RCLike.one_re, mul_one, Real.negMulLog] at h0
  linarith

/-- **Strict strong-subadditivity witness on three qubits**: placing a maximally entangled Bell
state across the first and third qubits tensored with `|0⟩⟨0|` on the middle qubit yields a
density matrix `ρ` on `Fin 2 × Fin 2 × Fin 2` with `I(A : C | B)_ρ = 2 log 2 > 0`. -/
theorem exists_strong_subadditivity_strict_witness :
    ∃ ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      ρ.IsDensityMatrix ∧ 0 < quantumCondMutualInfo ρ := by
  let v : Fin 2 × Fin 2 × Fin 2 → ℂ := fun p ↦ if p.2.1 = 0 ∧ p.1 = p.2.2 then 1 else 0
  let ρ : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
    (2⁻¹ : ℝ) • Matrix.vecMulVec v (star v)
  have hρ_psd : ρ.PosSemidef :=
    (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hρ_tr : ρ.trace = 1 := by
    rw [show ρ.trace = (2⁻¹ : ℝ) • (Matrix.vecMulVec v (star v)).trace from trace_smul _ _]
    norm_num [v, Matrix.trace, Fintype.sum_prod_type, vecMulVec_apply, Complex.real_smul]
  have hρ_dens : ρ.IsDensityMatrix := isDensityMatrix_iff.mpr ⟨hρ_psd, hρ_tr⟩
  have hρ_idem : ρ * ρ = ρ := by
    ext ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases c₁ <;>
      fin_cases a₂ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [ρ, v, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec_apply,
        Complex.real_smul] <;> norm_num
  have hS_ABC : ρ.vonNeumannEntropy = 0 :=
    vonNeumannEntropy_eq_zero_of_mul_self_eq hρ_psd.isHermitian hρ_idem
  set ρBC := ρ.partialTraceLeft
  set ρB := ρBC.partialTraceRight
  set ρAB := (ρ.submatrix (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))
    (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))).partialTraceRight
  have hρB_eq : ρB = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρB, ρBC, ρ, v, partialTraceRight_apply, partialTraceLeft_apply,
        vecMulVec_apply, Complex.real_smul]
  have hS_B : ρB.vonNeumannEntropy = 0 := by
    refine vonNeumannEntropy_eq_zero_of_mul_self_eq hρ_psd.partialTraceLeft.partialTraceRight.1 ?_
    rw [hρB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hρBC_eq : ρBC = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      if p.1 = 0 ∧ q.1 = 0 ∧ p.2 = q.2 then (2⁻¹ : ℂ) else 0 := by
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [ρBC, ρ, v, partialTraceLeft_apply, vecMulVec_apply, Complex.real_smul]
  have hS_BC : ρBC.vonNeumannEntropy = Real.log 2 := by
    refine vonNeumannEntropy_eq_log_two_of_two_smul_idem hρ_psd.partialTraceLeft.isHermitian
      (by rw [trace_partialTraceLeft, hρ_tr]) ?_
    rw [hρBC_eq]
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    fin_cases b₁ <;> fin_cases c₁ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]
  have hρAB_eq : ρAB = Matrix.of fun p q : Fin 2 × Fin 2 ↦
      if p.2 = 0 ∧ q.2 = 0 ∧ p.1 = q.1 then (2⁻¹ : ℂ) else 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [ρAB, ρ, v, partialTraceRight_apply, vecMulVec_apply, Complex.real_smul]
  have hS_AB : ρAB.vonNeumannEntropy = Real.log 2 := by
    have hAB_psd : ρAB.PosSemidef :=
      (hρ_psd.submatrix (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin 2))).partialTraceRight
    have hAB_tr : ρAB.trace = 1 := by
      rw [hρAB_eq]; simp [trace, Fintype.sum_prod_type]
    refine vonNeumannEntropy_eq_log_two_of_two_smul_idem hAB_psd.isHermitian hAB_tr ?_
    rw [hρAB_eq]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]
  refine ⟨ρ, hρ_dens, ?_⟩
  rw [quantumCondMutualInfo_def]
  change 0 < ρAB.vonNeumannEntropy + ρBC.vonNeumannEntropy - ρ.vonNeumannEntropy -
    ρB.vonNeumannEntropy
  rw [hS_AB, hS_BC, hS_ABC, hS_B]
  linarith [Real.log_pos one_lt_two]

end Witness

end Matrix

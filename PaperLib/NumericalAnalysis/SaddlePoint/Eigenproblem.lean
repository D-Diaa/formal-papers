module

public import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Generalized Saddle-Point Eigenproblems, Shift-and-Invert Reduction, and Relaxed Picard Iteration

Reusable finite-dimensional theory for generalized saddle-point eigenvalue problems with degenerate
block-diagonal mass matrices, discrete divergence-free (solenoidal) subspace reduction, spectral
stability criteria, shift-and-invert spectral transformations, and relaxed Picard fixed-point
iteration:

1. **Degenerate saddle-point mass matrix and generalized eigenpairs** (`Matrix.saddleMassMatrix`,
   `Matrix.IsSaddleGeneralizedEigenpair`):
   block evaluation and matrix-vector action of `diag(M, 0)`, singularity whenever the constraint
   space is nonempty over a nontrivial ring (`not_isUnit_saddleMassMatrix`), equivalence with the
   `2 × 2` block generalized eigenproblem
   `fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p = lam • (saddleMassMatrix M m *ᵥ Sum.elim u p)`
   for `u ≠ 0`, exact characterization of zero-velocity spurious modes via `ker(Bᵀ)` (and their
   absence under `B.HasFullRowRank`), discrete solenoidal reduction onto `ker(B)` where the
   multiplier `p` drops out, real-part Rayleigh quotient formula and viscous stability criterion,
   complex-conjugate symmetry of real saddle eigenpairs, and pressure uniqueness under
   `B.HasFullRowRank`.
2. **Shift-and-invert spectral transformation** (`Matrix.shiftInvertMatrix`):
   exact equivalence between `K *ᵥ z = lam • (M *ᵥ z)` and
   `((K - σ • M)⁻¹ * M) *ᵥ z = (lam - σ)⁻¹ • z` over any field when `K - σ • M` is invertible and
   `lam ≠ σ`, bridge to `Module.End.HasEigenvector` and `spectrum`, and specialization to the
   saddle-point block pencil showing that finite eigenvalues `lam ≠ σ` map to `(lam - σ)⁻¹ ≠ 0`
   while constraint-only vectors `(0, p)` lie in the `0`-eigenspace.
3. **Saddle-point spectrum and linear spectral stability** (`Matrix.saddleSpectrum`,
   `Matrix.IsSpectrallyStable`, `Matrix.IsSpectrallyUnstable`, `Matrix.IsNeutrallyStable`):
   membership and stability predicates, `Finset.sup'` dominant-real-part characterization
   `IsSpectrallyStable (S : Set ℂ) ↔ S.sup' hne Complex.re < 0`, complex-conjugate invariance of
   `saddleSpectrum`, and finiteness of `saddleSpectrum` for real `(A, M, B)` with `M.PosDef` and
   `B.HasFullRowRank` via reduction to the spectrum of a finite-dimensional endomorphism on
   `ker(B)`.
4. **Damped Picard / under-relaxation iteration** (`SaddlePoint.relaxedStep`):
   evaluation, endpoint identities (`ω = 0`, `ω = 1`), fixed-point equivalence for `ω ≠ 0`,
   preservation of convex sets (`ω ∈ [0, 1]`), affine subspaces, and linear subspaces, Banach
   contraction preservation with factor `(1 - ω) + ω * K < 1` and global convergence to the unique
   fixed point of `T`, and stabilization of expansive negative-scaling maps `T x = -α • x`
   (`α > 1`) for `0 < ω < 2 / (1 + α)`.
5. **Non-vacuity and sharpness witnesses**:
   concrete `Fin 2`/`Fin 1` stable saddle eigenproblem, `Fin 3`/`Fin 1` unstable Hopf
   complex-conjugate pair, spurious zero-velocity pressure mode when `¬ B.HasFullRowRank`, and
   relaxation stabilization of `x ↦ -2 • x` at `ω = 1 / 2`.

## Main declarations

- Degenerate mass matrix & saddle eigenpairs: `Matrix.saddleMassMatrix`,
  `Matrix.saddleMassMatrix_def`, `Matrix.saddleMassMatrix_mulVec_sumElim`,
  `Matrix.not_isUnit_saddleMassMatrix`, `Matrix.IsSaddleGeneralizedEigenpair`,
  `Matrix.isSaddleGeneralizedEigenpair_def`, `Matrix.isSaddleGeneralizedEigenpair_iff`,
  `Matrix.IsSaddleGeneralizedEigenpair.ne_zero`,
  `Matrix.IsSaddleGeneralizedEigenpair.momentum_eq`,
  `Matrix.IsSaddleGeneralizedEigenpair.constraint_eq`,
  `Matrix.IsSaddleGeneralizedEigenpair.smul_of_isUnit`,
  `Matrix.IsSaddleGeneralizedEigenpair.smul`,
  `Matrix.isSaddleGeneralizedEigenpair_iff_block_mulVec`,
  `Matrix.block_mulVec_sumElim_zero_iff`,
  `Matrix.HasFullRowRank.eq_zero_of_block_mulVec_sumElim_zero`,
  `Matrix.IsSaddleGeneralizedEigenpair.mem_ker`,
  `Matrix.IsSaddleGeneralizedEigenpair.solenoidal_pairing`,
  `Matrix.IsSaddleGeneralizedEigenpair.star_solenoidal_pairing`,
  `Matrix.IsSaddleGeneralizedEigenpair.re_eq_div_complexQuadForm`,
  `Matrix.IsSaddleGeneralizedEigenpair.re_lt_zero_of_quadForm_neg_on_ker`,
  `Matrix.IsSaddleGeneralizedEigenpair.conj`,
  `Matrix.IsSaddleGeneralizedEigenpair.pressure_eq`,
  `Matrix.IsSaddleGeneralizedEigenpair.pressure_unique`.
- Shift-and-invert transformation: `Matrix.shiftInvertMatrix`, `Matrix.shiftInvertMatrix_def`,
  `Matrix.mulVec_eq_smul_iff_shiftInvert`, `Matrix.hasEigenvector_shiftInvert_iff`,
  `Matrix.mem_spectrum_shiftInvert_of_mulVec_eq_smul`,
  `Matrix.IsSaddleGeneralizedEigenpair.shiftInvert_mulVec`,
  `Matrix.shiftInvert_saddle_zero_velocity_mulVec`.
- Saddle spectrum & linear spectral stability: `Matrix.saddleSpectrum`, `Matrix.saddleSpectrum_def`,
  `Matrix.mem_saddleSpectrum_iff`, `Matrix.IsSpectrallyStable`, `Matrix.isSpectrallyStable_def`,
  `Matrix.isSpectrallyStable_iff`, `Matrix.IsSpectrallyUnstable`,
  `Matrix.isSpectrallyUnstable_def`, `Matrix.isSpectrallyUnstable_iff`,
  `Matrix.IsNeutrallyStable`, `Matrix.isNeutrallyStable_def`, `Matrix.isNeutrallyStable_iff`,
  `Matrix.isSpectrallyStable_finset_iff_sup'_re_lt_zero`,
  `Matrix.star_mem_saddleSpectrum_of_mem`,
  `Matrix.isSpectrallyStable_saddleSpectrum_of_quadForm_neg`,
  `Matrix.finite_saddleSpectrum`.
- Relaxed Picard iteration: `SaddlePoint.relaxedStep`, `SaddlePoint.relaxedStep_def`,
  `SaddlePoint.relaxedStep_apply`, `SaddlePoint.relaxedStep_zero`, `SaddlePoint.relaxedStep_one`,
  `SaddlePoint.relaxedStep_eq_self_iff`, `SaddlePoint.mapsTo_relaxedStep_of_convex`,
  `SaddlePoint.relaxedStep_mem_affineSubspace`, `SaddlePoint.relaxedStep_mem_submodule`,
  `SaddlePoint.contractingWith_relaxedStep`, `SaddlePoint.tendsto_iterate_relaxedStep`,
  `SaddlePoint.contractingWith_relaxedStep_neg_smul`.
- Witnesses: `Matrix.exists_stable_saddleEigenpair_fin_two`,
  `Matrix.exists_hopf_conjugate_pair_fin_three`,
  `Matrix.exists_spurious_pressure_mode_fin_two`,
  `SaddlePoint.exists_relaxedStep_stabilizes_neg_two`.
-/

public section

open Filter
open scoped NNReal

namespace Matrix

/-! ### 1. Degenerate Saddle-Point Mass Matrix and Generalized Eigenpairs -/

section SaddleMassMatrix

variable {n m R : Type*}

/-- Degenerate saddle-point block-diagonal mass matrix `diag(M, 0)` on `n ⊕ m`, where the
constraint block carries zero inertia. -/
def saddleMassMatrix [Zero R] (M : Matrix n n R) (m : Type*) : Matrix (n ⊕ m) (n ⊕ m) R :=
  fromBlocks M 0 0 0

/-- Definitional expansion of `Matrix.saddleMassMatrix`. -/
theorem saddleMassMatrix_def [Zero R] (M : Matrix n n R) (m : Type*) :
    saddleMassMatrix M m = fromBlocks M 0 0 0 := by rfl

@[simp, grind =]
theorem saddleMassMatrix_apply_inl_inl [Zero R] (M : Matrix n n R) (i j : n) :
    saddleMassMatrix M m (Sum.inl i) (Sum.inl j) = M i j := by rfl

@[simp, grind =]
theorem saddleMassMatrix_apply_inl_inr [Zero R] (M : Matrix n n R) (i : n) (j : m) :
    saddleMassMatrix M m (Sum.inl i) (Sum.inr j) = 0 := by rfl

@[simp, grind =]
theorem saddleMassMatrix_apply_inr_inl [Zero R] (M : Matrix n n R) (i : m) (j : n) :
    saddleMassMatrix M m (Sum.inr i) (Sum.inl j) = 0 := by rfl

@[simp, grind =]
theorem saddleMassMatrix_apply_inr_inr [Zero R] (M : Matrix n n R) (i j : m) :
    saddleMassMatrix M m (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- Action of `saddleMassMatrix M m` on a partitioned vector `Sum.elim u p`. -/
@[simp, grind =]
theorem saddleMassMatrix_mulVec_sumElim [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (M : Matrix n n R) (u : n → R) (p : m → R) :
    saddleMassMatrix M m *ᵥ Sum.elim u p = Sum.elim (M *ᵥ u) 0 := by
  rw [saddleMassMatrix_def, fromBlocks_mulVec]
  ext (i | j) <;> simp

/-- Entrywise mapping commutes with `Matrix.saddleMassMatrix` for zero-preserving maps. -/
theorem saddleMassMatrix_map {S : Type*} [Zero R] [Zero S] (M : Matrix n n R) (f : R → S)
    (hf : f 0 = 0) :
    (saddleMassMatrix M m).map f = saddleMassMatrix (M.map f) m := by
  ext (i | i) (j | j) <;> simp [saddleMassMatrix_def, hf]

/-- **Singularity of the degenerate saddle-point mass matrix**: whenever the constraint index set
`m` is nonempty and `R` is nontrivial, `saddleMassMatrix M m` is not invertible. -/
theorem not_isUnit_saddleMassMatrix [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing R] [Nontrivial R] [Nonempty m] (M : Matrix n n R) :
    ¬ IsUnit (saddleMassMatrix M m) := by
  rw [saddleMassMatrix_def, isUnit_fromBlocks_zero₁₂]
  rintro ⟨_, h0⟩
  have hdet : IsUnit (0 : Matrix m m R).det := (isUnit_iff_isUnit_det _).mp h0
  rw [det_zero] at hdet
  exact not_isUnit_zero hdet

end SaddleMassMatrix

section SaddleEigenpairBasic

variable {n m R : Type*} [Semiring R] [Fintype n] [Fintype m]

/-- A generalized saddle-point eigenpair `(lam, u, p)` for the block pencil
`(fromBlocks A Bᵀ B 0, diag(M, 0))`: `u ≠ 0`, `A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u)`, and
`B *ᵥ u = 0`. -/
def IsSaddleGeneralizedEigenpair (A M : Matrix n n R) (B : Matrix m n R) (lam : R)
    (u : n → R) (p : m → R) : Prop :=
  u ≠ 0 ∧ A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u) ∧ B *ᵥ u = 0

/-- Definitional expansion of `Matrix.IsSaddleGeneralizedEigenpair`. -/
theorem isSaddleGeneralizedEigenpair_def (A M : Matrix n n R) (B : Matrix m n R) (lam : R)
    (u : n → R) (p : m → R) :
    IsSaddleGeneralizedEigenpair A M B lam u p ↔
      u ≠ 0 ∧ A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u) ∧ B *ᵥ u = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSaddleGeneralizedEigenpair_iff (A M : Matrix n n R) (B : Matrix m n R) (lam : R)
    (u : n → R) (p : m → R) :
    IsSaddleGeneralizedEigenpair A M B lam u p ↔
      u ≠ 0 ∧ A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u) ∧ B *ᵥ u = 0 :=
  Iff.rfl

/-- The primal (velocity) component of a saddle generalized eigenpair is nonzero. -/
theorem IsSaddleGeneralizedEigenpair.ne_zero {A M : Matrix n n R} {B : Matrix m n R} {lam : R}
    {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p) : u ≠ 0 :=
  h.1

/-- Momentum equation `A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u)` of a saddle generalized eigenpair. -/
theorem IsSaddleGeneralizedEigenpair.momentum_eq {A M : Matrix n n R} {B : Matrix m n R} {lam : R}
    {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p) :
    A *ᵥ u + Bᵀ *ᵥ p = lam • (M *ᵥ u) :=
  h.2.1

/-- Constraint equation `B *ᵥ u = 0` of a saddle generalized eigenpair. -/
theorem IsSaddleGeneralizedEigenpair.constraint_eq {A M : Matrix n n R} {B : Matrix m n R} {lam : R}
    {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p) :
    B *ᵥ u = 0 :=
  h.2.2

/-- Equivalence with the `2 × 2` block generalized eigenproblem
`fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p = lam • (saddleMassMatrix M m *ᵥ Sum.elim u p)` when `u ≠ 0`.
-/
theorem isSaddleGeneralizedEigenpair_iff_block_mulVec (A M : Matrix n n R) (B : Matrix m n R)
    (lam : R) (u : n → R) (p : m → R) :
    IsSaddleGeneralizedEigenpair A M B lam u p ↔
      u ≠ 0 ∧
        fromBlocks A Bᵀ B 0 *ᵥ Sum.elim u p = lam • (saddleMassMatrix M m *ᵥ Sum.elim u p) := by
  rw [isSaddleGeneralizedEigenpair_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [fromBlocks_mulVec, saddleMassMatrix_mulVec_sumElim]
  constructor
  · rintro ⟨h1, h2⟩
    ext (i | j)
    · simpa using congrFun h1 i
    · simpa using congrFun h2 j
  · intro h
    refine ⟨?_, ?_⟩
    · ext i; simpa using congrFun h (Sum.inl i)
    · ext j; simpa using congrFun h (Sum.inr j)

/-- **Spurious zero-velocity mode characterization**: for a zero-velocity block vector
`Sum.elim 0 p`, the block generalized eigenvalue equation holds at `lam` if and only if
`Bᵀ *ᵥ p = 0` (independently of `lam`). -/
theorem block_mulVec_sumElim_zero_iff (A M : Matrix n n R) (B : Matrix m n R) (lam : R)
    (p : m → R) :
    fromBlocks A Bᵀ B 0 *ᵥ Sum.elim (0 : n → R) p =
        lam • (saddleMassMatrix M m *ᵥ Sum.elim (0 : n → R) p) ↔
      Bᵀ *ᵥ p = 0 := by
  rw [fromBlocks_mulVec, saddleMassMatrix_mulVec_sumElim]
  constructor
  · intro h
    ext i
    simpa using congrFun h (Sum.inl i)
  · intro h
    ext (i | j)
    · simpa using congrFun h i
    · simp

/-- An injective ring homomorphism lifts saddle generalized eigenpairs entrywise. -/
theorem IsSaddleGeneralizedEigenpair.map_ringHom {R' : Type*} [Semiring R'] (f : R →+* R')
    (hf : Function.Injective f) {A M : Matrix n n R} {B : Matrix m n R} {lam : R}
    {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p) :
    IsSaddleGeneralizedEigenpair (A.map f) (M.map f) (B.map f) (f lam) (f ∘ u) (f ∘ p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu0
    apply h.ne_zero
    ext i
    exact hf (by simpa [Function.comp_def, map_zero] using congrFun hu0 i)
  · ext i
    have h1 := congrArg f (congrFun h.momentum_eq i)
    have hBt : (B.map f)ᵀ = Bᵀ.map f := rfl
    rw [hBt]
    simpa [Function.comp_def, f.map_mulVec, map_add, map_mul] using h1
  · ext j
    have h2 := congrArg f (congrFun h.constraint_eq j)
    simpa [Function.comp_def, f.map_mulVec, map_zero] using h2

end SaddleEigenpairBasic

section SaddleEigenpairCommSemiring

variable {n m R : Type*} [CommSemiring R] [Fintype n] [Fintype m]

/-- Scaling `(u, p)` by a unit scalar preserves `IsSaddleGeneralizedEigenpair`. -/
theorem IsSaddleGeneralizedEigenpair.smul_of_isUnit {A M : Matrix n n R} {B : Matrix m n R}
    {lam c : R} {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p)
    (hc : IsUnit c) :
    IsSaddleGeneralizedEigenpair A M B lam (c • u) (c • p) := by
  obtain ⟨u₀, rfl⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · intro hcu
    apply h.ne_zero
    have := congrArg ((↑u₀⁻¹ : R) • ·) hcu
    simpa [smul_smul] using this
  · rw [mulVec_smul, mulVec_smul, ← smul_add, h.momentum_eq, mulVec_smul, smul_comm]
  · rw [mulVec_smul, h.constraint_eq, smul_zero]

/-- The primal eigenvector `u` lies in the discrete divergence-free (solenoidal) kernel
`B.mulVecLin.ker`. -/
theorem IsSaddleGeneralizedEigenpair.mem_ker {A M : Matrix n n R} {B : Matrix m n R} {lam : R}
    {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p) :
    u ∈ B.mulVecLin.ker :=
  h.constraint_eq

/-- **Discrete solenoidal subspace reduction (bilinear form)**: testing the momentum equation
against any divergence-free vector `v ∈ B.mulVecLin.ker` eliminates the multiplier `p` completely,
giving `v ⬝ᵥ (A *ᵥ u) = lam * (v ⬝ᵥ (M *ᵥ u))`. -/
theorem IsSaddleGeneralizedEigenpair.solenoidal_pairing {A M : Matrix n n R} {B : Matrix m n R}
    {lam : R} {u : n → R} {p : m → R} (h : IsSaddleGeneralizedEigenpair A M B lam u p)
    {v : n → R} (hv : v ∈ B.mulVecLin.ker) :
    v ⬝ᵥ (A *ᵥ u) = lam * (v ⬝ᵥ (M *ᵥ u)) := by
  have hvB : B *ᵥ v = 0 := hv
  have hp : v ⬝ᵥ (Bᵀ *ᵥ p) = 0 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, hvB, dotProduct_zero]
  have hpair := congrArg (v ⬝ᵥ ·) h.momentum_eq
  rw [dotProduct_add, hp, add_zero, dotProduct_smul, smul_eq_mul] at hpair
  exact hpair

end SaddleEigenpairCommSemiring

section SaddleEigenpairField

variable {n m F : Type*} [Field F] [Fintype n] [Fintype m]

/-- Scaling `(u, p)` by a nonzero field element preserves `IsSaddleGeneralizedEigenpair`. -/
theorem IsSaddleGeneralizedEigenpair.smul {A M : Matrix n n F} {B : Matrix m n F} {lam c : F}
    {u : n → F} {p : m → F} (h : IsSaddleGeneralizedEigenpair A M B lam u p) (hc : c ≠ 0) :
    IsSaddleGeneralizedEigenpair A M B lam (c • u) (c • p) :=
  h.smul_of_isUnit (isUnit_iff_ne_zero.mpr hc)

end SaddleEigenpairField

section SaddleEigenpairRealComplex

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Absence of spurious zero-velocity modes under full row rank**: over `ℝ`, if
`B.HasFullRowRank` then the only zero-velocity solution `Sum.elim 0 p` of the block generalized
eigenproblem at any `lam` is `p = 0`. -/
theorem HasFullRowRank.eq_zero_of_block_mulVec_sumElim_zero {A M : Matrix n n ℝ}
    {B : Matrix m n ℝ} (hB : B.HasFullRowRank) {lam : ℝ} {p : m → ℝ}
    (h : fromBlocks A Bᵀ B 0 *ᵥ Sum.elim (0 : n → ℝ) p =
      lam • (saddleMassMatrix M m *ᵥ Sum.elim (0 : n → ℝ) p)) : p = 0 :=
  hB.transpose_mulVec_eq_zero_iff.mp ((block_mulVec_sumElim_zero_iff A M B lam p).mp h)

/-- **Hermitian discrete solenoidal pairing over `ℂ`**: for a real coupling matrix `B` lifted to
`ℂ`, testing against any `v ∈ (B.map Complex.ofReal).mulVecLin.ker` eliminates `p`, yielding
`star v ⬝ᵥ (A *ᵥ u) = lam * (star v ⬝ᵥ (M *ᵥ u))`. -/
theorem IsSaddleGeneralizedEigenpair.star_solenoidal_pairing {A M : Matrix n n ℂ}
    {B : Matrix m n ℝ} {lam : ℂ} {u : n → ℂ} {p : m → ℂ}
    (h : IsSaddleGeneralizedEigenpair A M (B.map Complex.ofReal) lam u p) {v : n → ℂ}
    (hv : v ∈ (B.map Complex.ofReal).mulVecLin.ker) :
    star v ⬝ᵥ (A *ᵥ u) = lam * (star v ⬝ᵥ (M *ᵥ u)) := by
  have hv_star : (B.map Complex.ofReal) *ᵥ star v = 0 := by
    have hv0 : (B.map Complex.ofReal) *ᵥ v = 0 := hv
    ext j
    have hconj := congrArg star (congrFun hv0 j)
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, Pi.zero_apply, star_zero,
      Complex.star_def, Complex.conj_ofReal] at hconj ⊢
    exact hconj
  exact h.solenoidal_pairing hv_star

private lemma complexQuadForm_eq_re_im_sum_general (A : Matrix n n ℝ) (u : n → ℂ) :
    let xr : n → ℝ := fun i ↦ (u i).re
    let xi : n → ℝ := fun i ↦ (u i).im
    complexQuadForm A u = xr ⬝ᵥ (A *ᵥ xr) + xi ⬝ᵥ (A *ᵥ xi) := by
  intro xr xi
  have hu : u = (Complex.ofReal ∘ xr) + Complex.I • (Complex.ofReal ∘ xi) := by
    funext i; apply Complex.ext <;> simp [xr, xi]
  have hstar : star u = (Complex.ofReal ∘ xr) - Complex.I • (Complex.ofReal ∘ xi) := by
    funext i; apply Complex.ext <;> simp [xr, xi]
  have hmap : ∀ y : n → ℝ, (A.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ y) =
      Complex.ofReal ∘ (A *ᵥ y) := fun y ↦ by
    ext i; exact (Complex.ofRealHom.map_mulVec A y i).symm
  have hdot : ∀ a b : n → ℝ, (Complex.ofReal ∘ a) ⬝ᵥ (Complex.ofReal ∘ b) = ((a ⬝ᵥ b : ℝ) : ℂ) :=
    fun a b ↦ (Complex.ofRealHom.map_dotProduct a b).symm
  rw [complexQuadForm_def, hstar, hu, mulVec_add, mulVec_smul, hmap xr, hmap xi, sub_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, hdot, hdot, hdot, hdot]
  simp [Complex.mul_re, Complex.mul_im]

/-- **Real-part Rayleigh quotient identity**: for a complex saddle generalized eigenpair of real
matrices `(A, M, B)` with `M.PosDef`, the real part of the eigenvalue is the ratio of complex
quadratic forms `complexQuadForm A u / complexQuadForm M u`. -/
theorem IsSaddleGeneralizedEigenpair.re_eq_div_complexQuadForm {A M : Matrix n n ℝ}
    {B : Matrix m n ℝ} {lam : ℂ} {u : n → ℂ} {p : m → ℂ} (hM : M.PosDef)
    (h : IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) lam u p) :
    lam.re = complexQuadForm A u / complexQuadForm M u := by
  have hpair := h.star_solenoidal_pairing h.mem_ker
  have hMreal := hM.isHermitian.isSymm.star_dotProduct_map_ofReal_mulVec_eq_ofReal u
  have hMpos : 0 < complexQuadForm M u := hM.complexQuadForm_pos h.ne_zero
  have hre : complexQuadForm A u = lam.re * complexQuadForm M u := by
    rw [complexQuadForm_def, hpair, hMreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  exact (eq_div_iff hMpos.ne').mpr hre.symm

/-- **Energy / viscous stability criterion on `ker(B)`**: if `M` is positive definite and
`x ⬝ᵥ (A *ᵥ x) < 0` for every nonzero real solenoidal vector `x ∈ B.mulVecLin.ker`, then every
complex saddle generalized eigenvalue has strictly negative real part (`lam.re < 0`). -/
theorem IsSaddleGeneralizedEigenpair.re_lt_zero_of_quadForm_neg_on_ker {A M : Matrix n n ℝ}
    {B : Matrix m n ℝ} {lam : ℂ} {u : n → ℂ} {p : m → ℂ} (hM : M.PosDef)
    (hA : ∀ x : n → ℝ, x ≠ 0 → B *ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) < 0)
    (h : IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) lam u p) :
    lam.re < 0 := by
  let xr : n → ℝ := fun i ↦ (u i).re
  let xi : n → ℝ := fun i ↦ (u i).im
  have hBu : (B.map Complex.ofReal) *ᵥ u = 0 := h.constraint_eq
  have hBxr : B *ᵥ xr = 0 := by
    ext j
    have hre := congrArg Complex.re (congrFun hBu j)
    simpa [xr, mulVec, dotProduct, Complex.re_sum] using hre
  have hBxi : B *ᵥ xi = 0 := by
    ext j
    have him := congrArg Complex.im (congrFun hBu j)
    simpa [xi, mulVec, dotProduct, Complex.im_sum] using him
  have hxr_le : xr ⬝ᵥ (A *ᵥ xr) ≤ 0 := by
    by_cases h0 : xr = 0
    · simp [h0]
    · exact (hA xr h0 hBxr).le
  have hxi_le : xi ⬝ᵥ (A *ᵥ xi) ≤ 0 := by
    by_cases h0 : xi = 0
    · simp [h0]
    · exact (hA xi h0 hBxi).le
  have hne : xr ≠ 0 ∨ xi ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact h.ne_zero (funext fun i ↦ Complex.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
  have hAneg : complexQuadForm A u < 0 := by
    rw [complexQuadForm_eq_re_im_sum_general A u]
    rcases hne with hxr0 | hxi0
    · exact add_neg_of_neg_of_nonpos (hA xr hxr0 hBxr) hxi_le
    · exact add_neg_of_nonpos_of_neg hxr_le (hA xi hxi0 hBxi)
  rw [h.re_eq_div_complexQuadForm hM]
  exact div_neg_of_neg_of_pos hAneg (hM.complexQuadForm_pos h.ne_zero)

/-- **Complex-conjugate symmetry of real saddle eigenpairs**: if `(lam, u, p)` is a complex saddle
generalized eigenpair of real matrices `(A, M, B)`, then `(star lam, star u, star p)` is also a
saddle generalized eigenpair. -/
theorem IsSaddleGeneralizedEigenpair.conj {A M : Matrix n n ℝ} {B : Matrix m n ℝ} {lam : ℂ}
    {u : n → ℂ} {p : m → ℂ}
    (h : IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) lam u p) :
    IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) (star lam) (star u) (star p) := by
  have hconj := h.map_ringHom (starRingEnd ℂ) (starRingEnd ℂ).injective
  have hA : (A.map Complex.ofReal).map (starRingEnd ℂ) = A.map Complex.ofReal := by
    ext i j; simp
  have hM : (M.map Complex.ofReal).map (starRingEnd ℂ) = M.map Complex.ofReal := by
    ext i j; simp
  have hB : (B.map Complex.ofReal).map (starRingEnd ℂ) = B.map Complex.ofReal := by
    ext i j; simp
  have hu : (starRingEnd ℂ) ∘ u = star u := rfl
  have hp : (starRingEnd ℂ) ∘ p = star p := rfl
  rw [hA, hM, hB, hu, hp] at hconj
  exact hconj

/-- **Explicit pressure reconstruction under full row rank**: when `B` is a real matrix with
`B.HasFullRowRank`, the complex multiplier `p` of any saddle generalized eigenpair `(lam, u, p)` is
given explicitly by `(B * Bᵀ)⁻¹ *ᵥ (B *ᵥ (lam • (M *ᵥ u) - A *ᵥ u))` (lifted to `ℂ`). -/
theorem IsSaddleGeneralizedEigenpair.pressure_eq [DecidableEq m] {A M : Matrix n n ℂ}
    {B : Matrix m n ℝ} {lam : ℂ} {u : n → ℂ} {p : m → ℂ} (hB : B.HasFullRowRank)
    (h : IsSaddleGeneralizedEigenpair A M (B.map Complex.ofReal) lam u p) :
    p = ((B * Bᵀ).map Complex.ofReal)⁻¹ *ᵥ
      ((B.map Complex.ofReal) *ᵥ (lam • (M *ᵥ u) - A *ᵥ u)) := by
  have hgram : IsUnit ((B * Bᵀ).map Complex.ofReal) := hB.posDef_mul_transpose.isUnit_map_ofReal
  have hdet : IsUnit ((B * Bᵀ).map Complex.ofReal).det := (isUnit_iff_isUnit_det _).mp hgram
  have hBBt : (B * Bᵀ).map Complex.ofReal = (B.map Complex.ofReal) * (B.map Complex.ofReal)ᵀ := by
    ext i j
    simp [Matrix.mul_apply]
  have hBp : (B.map Complex.ofReal)ᵀ *ᵥ p = lam • (M *ᵥ u) - A *ᵥ u :=
    eq_sub_of_add_eq' h.momentum_eq
  rw [← hBp, mulVec_mulVec p (B.map Complex.ofReal), ← hBBt, mulVec_mulVec, nonsing_inv_mul _ hdet,
    one_mulVec]

/-- **Pressure uniqueness under full row rank**: when `B` is a real matrix with `B.HasFullRowRank`,
two saddle generalized eigenpairs sharing `(lam, u)` have identical pressure components. -/
theorem IsSaddleGeneralizedEigenpair.pressure_unique {A M : Matrix n n ℂ} {B : Matrix m n ℝ}
    {lam : ℂ} {u : n → ℂ} {p₁ p₂ : m → ℂ} (hB : B.HasFullRowRank)
    (h₁ : IsSaddleGeneralizedEigenpair A M (B.map Complex.ofReal) lam u p₁)
    (h₂ : IsSaddleGeneralizedEigenpair A M (B.map Complex.ofReal) lam u p₂) : p₁ = p₂ := by
  classical
  rw [h₁.pressure_eq hB, h₂.pressure_eq hB]

end SaddleEigenpairRealComplex

/-! ### 2. Shift-and-Invert Spectral Transformation -/

section ShiftInvert

variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]

/-- The shift-and-invert spectral transformation operator `(K - σ • M)⁻¹ * M` for the generalized
eigenvalue problem `K *ᵥ z = lam • (M *ᵥ z)` with shift `σ`. -/
noncomputable def shiftInvertMatrix (K M : Matrix I I F) (σ : F) : Matrix I I F :=
  (K - σ • M)⁻¹ * M

/-- Definitional expansion of `Matrix.shiftInvertMatrix`. -/
theorem shiftInvertMatrix_def (K M : Matrix I I F) (σ : F) :
    shiftInvertMatrix K M σ = (K - σ • M)⁻¹ * M := by rfl

/-- **Shift-and-invert eigenvector equivalence**: when `K - σ • M` is invertible and `lam ≠ σ`,
`K *ᵥ z = lam • (M *ᵥ z)` holds if and only if
`shiftInvertMatrix K M σ *ᵥ z = (lam - σ)⁻¹ • z`. -/
theorem mulVec_eq_smul_iff_shiftInvert {K M : Matrix I I F} {σ lam : F} {z : I → F}
    (hshift : IsUnit (K - σ • M)) (hne : lam ≠ σ) :
    K *ᵥ z = lam • (M *ᵥ z) ↔ shiftInvertMatrix K M σ *ᵥ z = (lam - σ)⁻¹ • z := by
  have hdet : IsUnit (K - σ • M).det := (isUnit_iff_isUnit_det _).mp hshift
  have hsub_ne : lam - σ ≠ 0 := sub_ne_zero.mpr hne
  rw [shiftInvertMatrix_def]
  constructor
  · intro hKz
    have h1 : (K - σ • M) *ᵥ z = (lam - σ) • (M *ᵥ z) := by
      rw [sub_mulVec, smul_mulVec, hKz, sub_smul]
    have h2 := congrArg ((K - σ • M)⁻¹ *ᵥ ·) h1
    rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul, mulVec_mulVec] at h2
    have h3 := congrArg ((lam - σ)⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ hsub_ne, one_smul] at h3
    exact h3.symm
  · intro hSI
    have h1 := congrArg ((K - σ • M) *ᵥ ·) hSI
    rw [mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
      mulVec_smul] at h1
    have h2 := congrArg ((lam - σ) • ·) h1
    rw [smul_smul, mul_inv_cancel₀ hsub_ne, one_smul, sub_mulVec, smul_mulVec, sub_smul] at h2
    exact sub_left_inj.mp h2.symm

/-- Bridge between the generalized eigenproblem `K *ᵥ z = lam • (M *ᵥ z)` (`z ≠ 0`) and
`Module.End.HasEigenvector` for `Matrix.toLin' (shiftInvertMatrix K M σ)`. -/
theorem hasEigenvector_shiftInvert_iff {K M : Matrix I I F} {σ lam : F} {z : I → F}
    (hshift : IsUnit (K - σ • M)) (hne : lam ≠ σ) :
    (z ≠ 0 ∧ K *ᵥ z = lam • (M *ᵥ z)) ↔
      Module.End.HasEigenvector (Matrix.toLin' (shiftInvertMatrix K M σ)) (lam - σ)⁻¹ z := by
  rw [mulVec_eq_smul_iff_shiftInvert hshift hne, Module.End.hasEigenvector_iff,
    Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact and_comm

/-- Every generalized eigenvalue `lam ≠ σ` maps to `(lam - σ)⁻¹` in
`spectrum F (shiftInvertMatrix K M σ)`. -/
theorem mem_spectrum_shiftInvert_of_mulVec_eq_smul {K M : Matrix I I F} {σ lam : F} {z : I → F}
    (hshift : IsUnit (K - σ • M)) (hne : lam ≠ σ) (hz : z ≠ 0) (hKz : K *ᵥ z = lam • (M *ᵥ z)) :
    (lam - σ)⁻¹ ∈ spectrum F (shiftInvertMatrix K M σ) :=
  mem_spectrum_iff_exists_mulVec_eq_smul.mpr
    ⟨z, hz, (mulVec_eq_smul_iff_shiftInvert hshift hne).mp hKz⟩

end ShiftInvert

section SaddleShiftInvert

variable {n m F : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Field F]

/-- **Saddle-point shift-and-invert finite-eigenvalue action**: a saddle generalized eigenpair
`(lam, u, p)` with `lam ≠ σ` produces a nonzero eigenvector `Sum.elim u p` of the saddle-point
shift-and-invert operator with nonzero transformed eigenvalue `(lam - σ)⁻¹`. -/
theorem IsSaddleGeneralizedEigenpair.shiftInvert_mulVec {A M : Matrix n n F} {B : Matrix m n F}
    {σ lam : F} {u : n → F} {p : m → F}
    (hshift : IsUnit (fromBlocks A Bᵀ B 0 - σ • saddleMassMatrix M m)) (hne : lam ≠ σ)
    (h : IsSaddleGeneralizedEigenpair A M B lam u p) :
    shiftInvertMatrix (fromBlocks A Bᵀ B 0) (saddleMassMatrix M m) σ *ᵥ Sum.elim u p =
      (lam - σ)⁻¹ • Sum.elim u p :=
  (mulVec_eq_smul_iff_shiftInvert hshift hne).mp
    ((isSaddleGeneralizedEigenpair_iff_block_mulVec A M B lam u p).mp h).2

/-- **Saddle-point shift-and-invert infinite-mode deflation**: every constraint-only vector
`Sum.elim 0 p` is annihilated by the saddle-point shift-and-invert operator (mapped to eigenvalue
`0`), separating infinite constraint modes from finite eigenvalues `(lam - σ)⁻¹ ≠ 0`. -/
theorem shiftInvert_saddle_zero_velocity_mulVec (A M : Matrix n n F) (B : Matrix m n F) (σ : F)
    (p : m → F) :
    shiftInvertMatrix (fromBlocks A Bᵀ B 0) (saddleMassMatrix M m) σ *ᵥ Sum.elim (0 : n → F) p =
      0 := by
  rw [shiftInvertMatrix_def, ← mulVec_mulVec, saddleMassMatrix_mulVec_sumElim, mulVec_zero]
  have hzero : Sum.elim (0 : n → F) (0 : m → F) = 0 := by ext (i | j) <;> rfl
  rw [hzero, mulVec_zero]

end SaddleShiftInvert

/-! ### 3. Saddle-Point Spectrum, Linear Spectral Stability, and Finiteness -/

section SaddleSpectrum

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The finite generalized spectrum of the saddle-point pencil `(fromBlocks A Bᵀ B 0, diag(M, 0))`
over `ℂ`: the set of complex scalars `lam` admitting a saddle generalized eigenpair `(lam, u, p)`
with `u ≠ 0`. -/
def saddleSpectrum (A M : Matrix n n ℂ) (B : Matrix m n ℂ) : Set ℂ :=
  {lam : ℂ | ∃ (u : n → ℂ) (p : m → ℂ), IsSaddleGeneralizedEigenpair A M B lam u p}

/-- Definitional expansion of `Matrix.saddleSpectrum`. -/
theorem saddleSpectrum_def (A M : Matrix n n ℂ) (B : Matrix m n ℂ) :
    saddleSpectrum A M B =
      {lam : ℂ | ∃ (u : n → ℂ) (p : m → ℂ), IsSaddleGeneralizedEigenpair A M B lam u p} := by
  rfl

@[simp, grind =]
theorem mem_saddleSpectrum_iff {A M : Matrix n n ℂ} {B : Matrix m n ℂ} {lam : ℂ} :
    lam ∈ saddleSpectrum A M B ↔
      ∃ (u : n → ℂ) (p : m → ℂ), IsSaddleGeneralizedEigenpair A M B lam u p :=
  Iff.rfl

/-- Linear spectral stability of a set `S ⊆ ℂ` of eigenvalues: every eigenvalue has strictly
negative real part (`∀ lam ∈ S, lam.re < 0`). -/
def IsSpectrallyStable (S : Set ℂ) : Prop :=
  ∀ lam ∈ S, lam.re < 0

/-- Definitional expansion of `Matrix.IsSpectrallyStable`. -/
theorem isSpectrallyStable_def (S : Set ℂ) :
    IsSpectrallyStable S ↔ ∀ lam ∈ S, lam.re < 0 :=
  Iff.rfl

@[simp, grind =]
theorem isSpectrallyStable_iff {S : Set ℂ} :
    IsSpectrallyStable S ↔ ∀ lam ∈ S, lam.re < 0 :=
  Iff.rfl

/-- Linear spectral instability of a set `S ⊆ ℂ`: some eigenvalue has strictly positive real part.
-/
def IsSpectrallyUnstable (S : Set ℂ) : Prop :=
  ∃ lam ∈ S, 0 < lam.re

/-- Definitional expansion of `Matrix.IsSpectrallyUnstable`. -/
theorem isSpectrallyUnstable_def (S : Set ℂ) :
    IsSpectrallyUnstable S ↔ ∃ lam ∈ S, 0 < lam.re :=
  Iff.rfl

@[simp, grind =]
theorem isSpectrallyUnstable_iff {S : Set ℂ} :
    IsSpectrallyUnstable S ↔ ∃ lam ∈ S, 0 < lam.re :=
  Iff.rfl

/-- Neutral (marginal) spectral stability of a set `S ⊆ ℂ`: all eigenvalues satisfy `lam.re ≤ 0`,
and at least one eigenvalue lies on the imaginary axis (`lam.re = 0`). -/
def IsNeutrallyStable (S : Set ℂ) : Prop :=
  (∀ lam ∈ S, lam.re ≤ 0) ∧ ∃ lam ∈ S, lam.re = 0

/-- Definitional expansion of `Matrix.IsNeutrallyStable`. -/
theorem isNeutrallyStable_def (S : Set ℂ) :
    IsNeutrallyStable S ↔ (∀ lam ∈ S, lam.re ≤ 0) ∧ ∃ lam ∈ S, lam.re = 0 :=
  Iff.rfl

@[simp, grind =]
theorem isNeutrallyStable_iff {S : Set ℂ} :
    IsNeutrallyStable S ↔ (∀ lam ∈ S, lam.re ≤ 0) ∧ ∃ lam ∈ S, lam.re = 0 :=
  Iff.rfl

/-- **Dominant-eigenvalue stability criterion**: a finite nonempty spectrum `S : Finset ℂ` is
spectrally stable if and only if its maximum real part `S.sup' hne Complex.re` is strictly
negative. -/
theorem isSpectrallyStable_finset_iff_sup'_re_lt_zero (S : Finset ℂ) (hne : S.Nonempty) :
    IsSpectrallyStable (S : Set ℂ) ↔ S.sup' hne Complex.re < 0 := by
  rw [isSpectrallyStable_iff, Finset.sup'_lt_iff]
  rfl

/-- Complex-conjugate symmetry of `saddleSpectrum` for real matrices `(A, M, B)`. -/
theorem star_mem_saddleSpectrum_of_mem {A M : Matrix n n ℝ} {B : Matrix m n ℝ} {lam : ℂ}
    (h : lam ∈ saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal)) :
    star lam ∈ saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) :=
  let ⟨u, p, hup⟩ := h
  ⟨star u, star p, hup.conj⟩

/-- Unconditional spectral stability of `saddleSpectrum` when `M` is positive definite and `A` has
strictly negative real quadratic form on nonzero real solenoidal vectors. -/
theorem isSpectrallyStable_saddleSpectrum_of_quadForm_neg {A M : Matrix n n ℝ} {B : Matrix m n ℝ}
    (hM : M.PosDef) (hA : ∀ x : n → ℝ, x ≠ 0 → B *ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) < 0) :
    IsSpectrallyStable
      (saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal) (B.map Complex.ofReal)) :=
  fun _ ⟨_, _, hup⟩ ↦ hup.re_lt_zero_of_quadForm_neg_on_ker hM hA

/-- **Finiteness of the saddle-point spectrum**: for real matrices `(A, M, B)` with `M.PosDef` and
`B.HasFullRowRank`, the complex saddle-point spectrum is finite. The proof eliminates the pressure
multiplier via the Schur projection `P = I - M⁻¹ Bᵀ (B M⁻¹ Bᵀ)⁻¹ B` and embeds `saddleSpectrum`
into the finite spectrum of the reduced operator `M⁻¹ (I - Bᵀ (B M⁻¹ Bᵀ)⁻¹ B M⁻¹) A` on `ℂⁿ`. -/
theorem finite_saddleSpectrum {A M : Matrix n n ℝ} {B : Matrix m n ℝ} (hM : M.PosDef)
    (hB : B.HasFullRowRank) :
    (saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal)).Finite := by
  classical
  let AC : Matrix n n ℂ := A.map Complex.ofReal
  let MC : Matrix n n ℂ := M.map Complex.ofReal
  let BC : Matrix m n ℂ := B.map Complex.ofReal
  let S : Matrix m m ℝ := schurComplement1 M B
  have hS : S.PosDef := hM.posDef_schurComplement1 hB
  let SC : Matrix m m ℂ := S.map Complex.ofReal
  have hMC_det : IsUnit MC.det := hM.isUnit_det_map_ofReal
  have hSC_det : IsUnit SC.det := hS.isUnit_det_map_ofReal
  have hSC_eq : SC = BC * MC⁻¹ * BCᵀ := by
    have hMinv : MC⁻¹ = M⁻¹.map Complex.ofReal := inv_map_ofReal hM.isUnit
    have hSdef : S = B * M⁻¹ * Bᵀ := schurComplement1_def M B
    rw [show SC = S.map Complex.ofReal from rfl, hSdef, hMinv]
    ext i j
    simp [BC, Matrix.mul_apply]
  let T : Matrix n n ℂ := MC⁻¹ * (1 - BCᵀ * SC⁻¹ * BC * MC⁻¹) * AC
  have hsub : saddleSpectrum AC MC BC ⊆ spectrum ℂ T := by
    rintro lam ⟨u, p, hup⟩
    refine mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hup.ne_zero, ?_⟩
    have h1 : MC⁻¹ *ᵥ (AC *ᵥ u) + MC⁻¹ *ᵥ (BCᵀ *ᵥ p) = lam • u := by
      have hm := congrArg (MC⁻¹ *ᵥ ·) hup.momentum_eq
      rw [mulVec_add, mulVec_smul, mulVec_mulVec u MC⁻¹ MC, nonsing_inv_mul _ hMC_det,
        one_mulVec] at hm
      exact hm
    have hBp : SC *ᵥ p = -(BC *ᵥ (MC⁻¹ *ᵥ (AC *ᵥ u))) := by
      have hm := congrArg (BC *ᵥ ·) h1
      rw [mulVec_add, mulVec_smul, hup.constraint_eq, smul_zero,
        mulVec_mulVec (BCᵀ *ᵥ p) BC MC⁻¹, mulVec_mulVec p (BC * MC⁻¹) BCᵀ, ← hSC_eq] at hm
      exact eq_neg_of_add_eq_zero_right hm
    have hp : p = -(SC⁻¹ *ᵥ (BC *ᵥ (MC⁻¹ *ᵥ (AC *ᵥ u)))) := by
      have hm := congrArg (SC⁻¹ *ᵥ ·) hBp
      rw [mulVec_mulVec p SC⁻¹ SC, nonsing_inv_mul _ hSC_det, one_mulVec, mulVec_neg] at hm
      exact hm
    have hTu : T *ᵥ u = MC⁻¹ *ᵥ (AC *ᵥ u) + MC⁻¹ *ᵥ (BCᵀ *ᵥ p) := by
      have hT_exp : T = MC⁻¹ * AC - MC⁻¹ * (BCᵀ * (SC⁻¹ * (BC * (MC⁻¹ * AC)))) := by
        simp only [T, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [hT_exp, sub_mulVec, hp, mulVec_neg, mulVec_neg, sub_eq_add_neg]
      simp only [← mulVec_mulVec]
    rw [hTu, h1]
  have hfin : (spectrum ℂ T).Finite := by
    have hsub_roots : spectrum ℂ T ⊆ (T.charpoly.roots.toFinset : Set ℂ) := by
      intro lam hlam
      have hroot : T.charpoly.IsRoot lam := mem_spectrum_iff_isRoot_charpoly.mp hlam
      simpa [Polynomial.mem_roots (charpoly_monic T).ne_zero] using hroot
    exact (T.charpoly.roots.toFinset.finite_toSet).subset hsub_roots
  exact hfin.subset hsub

end SaddleSpectrum

end Matrix

/-! ### 4. Damped Picard / Under-Relaxation Iteration -/

namespace SaddlePoint

section RelaxedStepVectorSpace

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- One damped Picard / under-relaxation step `ω • T x + (1 - ω) • x` for a fixed-point map
`T : X → X` with relaxation parameter `ω : ℝ`. -/
def relaxedStep (T : X → X) (ω : ℝ) (x : X) : X :=
  ω • T x + (1 - ω) • x

/-- Definitional expansion of `SaddlePoint.relaxedStep`. -/
theorem relaxedStep_def (T : X → X) (ω : ℝ) (x : X) :
    relaxedStep T ω x = ω • T x + (1 - ω) • x := by rfl

@[simp, grind =]
theorem relaxedStep_apply (T : X → X) (ω : ℝ) (x : X) :
    relaxedStep T ω x = ω • T x + (1 - ω) • x := by rfl

/-- At relaxation parameter `ω = 0`, `relaxedStep T 0` is the identity map. -/
@[grind =]
theorem relaxedStep_zero (T : X → X) (x : X) : relaxedStep T 0 x = x := by
  simp

/-- At relaxation parameter `ω = 1`, `relaxedStep T 1` coincides with unrelaxed Picard `T`. -/
@[grind =]
theorem relaxedStep_one (T : X → X) (x : X) : relaxedStep T 1 x = T x := by
  simp

/-- **Fixed-point preservation**: for any nonzero relaxation parameter `ω ≠ 0`, `x` is a fixed
point of `relaxedStep T ω` if and only if `x` is a fixed point of `T`. -/
theorem relaxedStep_eq_self_iff {T : X → X} {ω : ℝ} (hω : ω ≠ 0) (x : X) :
    relaxedStep T ω x = x ↔ T x = x := by
  rw [relaxedStep_def]
  constructor
  · intro h
    have hsub : ω • (T x - x) = 0 := by
      have h1 : ω • T x + (1 - ω) • x - x = 0 := sub_eq_zero.mpr h
      have h2 : ω • T x + (1 - ω) • x - x = ω • (T x - x) := by module
      rwa [h2] at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hω)
  · intro h
    rw [h, ← add_smul, add_sub_cancel, one_smul]

/-- **Convex invariance**: if `C` is convex, `T` maps `C` into `C`, and `ω ∈ [0, 1]`, then
`relaxedStep T ω` maps `C` into `C`. -/
theorem mapsTo_relaxedStep_of_convex {C : Set X} (hC : Convex ℝ C) {T : X → X}
    (hT : Set.MapsTo T C C) {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    Set.MapsTo (relaxedStep T ω) C C :=
  fun _ hx ↦ hC (hT hx) hx hω.1 (sub_nonneg.mpr hω.2) (add_sub_cancel ω 1)

/-- **Affine-subspace preservation**: for every relaxation parameter `ω : ℝ`, if `x` and `T x` lie
in an affine subspace `S` (such as an inhomogeneous Dirichlet boundary manifold), then
`relaxedStep T ω x ∈ S`. -/
theorem relaxedStep_mem_affineSubspace {S : AffineSubspace ℝ X} {T : X → X} {x : X}
    (hx : x ∈ S) (hTx : T x ∈ S) (ω : ℝ) :
    relaxedStep T ω x ∈ S := by
  have hmem : AffineMap.lineMap x (T x) ω ∈ S := AffineMap.lineMap_mem ω hx hTx
  have heq : AffineMap.lineMap x (T x) ω = relaxedStep T ω x := by
    rw [AffineMap.lineMap_apply_module, relaxedStep_def, add_comm]
  rwa [heq] at hmem

/-- **Linear-subspace preservation**: for every relaxation parameter `ω : ℝ`, if `x` and `T x` lie
in a submodule `W` (such as zero-mean pressures or divergence-free velocities), then
`relaxedStep T ω x ∈ W`. -/
theorem relaxedStep_mem_submodule {W : Submodule ℝ X} {T : X → X} {x : X}
    (hx : x ∈ W) (hTx : T x ∈ W) (ω : ℝ) :
    relaxedStep T ω x ∈ W :=
  W.add_mem (W.smul_mem ω hTx) (W.smul_mem (1 - ω) hx)

end RelaxedStepVectorSpace

section RelaxedStepNormed

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Contraction preservation under under-relaxation**: if `T` is a `K`-contraction on a real
normed space and `0 < ω ≤ 1`, then `relaxedStep T ω` is a contraction with Lipschitz factor
`(1 - ω) + ω * K < 1`. -/
theorem contractingWith_relaxedStep {K : ℝ≥0} {T : X → X} (hT : ContractingWith K T)
    {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) :
    ContractingWith (⟨(1 - ω) + ω * (K : ℝ), by
        have hK : (0 : ℝ) ≤ K := K.coe_nonneg
        nlinarith⟩ : ℝ≥0) (relaxedStep T ω) := by
  have hKlt : (K : ℝ) < 1 := hT.1
  refine ⟨?_, ?_⟩
  · change (1 - ω) + ω * (K : ℝ) < 1
    nlinarith
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : relaxedStep T ω x - relaxedStep T ω y =
        (1 - ω) • (x - y) + ω • (T x - T y) := by
      simp only [relaxedStep_def]; module
    have hlip : ‖T x - T y‖ ≤ (K : ℝ) * ‖x - y‖ := by
      simpa only [dist_eq_norm] using hT.dist_le_mul x y
    calc ‖relaxedStep T ω x - relaxedStep T ω y‖
        = ‖(1 - ω) • (x - y) + ω • (T x - T y)‖ := by rw [hdiff]
      _ ≤ ‖(1 - ω) • (x - y)‖ + ‖ω • (T x - T y)‖ := norm_add_le _ _
      _ = (1 - ω) * ‖x - y‖ + ω * ‖T x - T y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hω₁),
            Real.norm_of_nonneg hω₀.le]
      _ ≤ (1 - ω) * ‖x - y‖ + ω * ((K : ℝ) * ‖x - y‖) := by
          gcongr
      _ = ((1 - ω) + ω * (K : ℝ)) * ‖x - y‖ := by ring

/-- **Convergence of damped Picard iteration for contractions**: on a complete real normed space, if
`T` is a `K`-contraction and `0 < ω ≤ 1`, then from every initial guess `x₀`, the relaxed iterates
`(relaxedStep T ω)^[k] x₀` converge to the unique fixed point of `T`. -/
theorem tendsto_iterate_relaxedStep [CompleteSpace X] {K : ℝ≥0} {T : X → X}
    (hT : ContractingWith K T) {ω : ℝ} (hω₀ : 0 < ω) (hω₁ : ω ≤ 1) (x₀ : X) :
    Tendsto (fun k : ℕ ↦ (relaxedStep T ω)^[k] x₀) atTop (nhds (hT.fixedPoint T)) := by
  have hrel := contractingWith_relaxedStep hT hω₀ hω₁
  have hfp_eq : hrel.fixedPoint (relaxedStep T ω) = hT.fixedPoint T := by
    have hfix : Function.IsFixedPt (relaxedStep T ω) (hT.fixedPoint T) :=
      (relaxedStep_eq_self_iff hω₀.ne' (hT.fixedPoint T)).mpr (hT.fixedPoint_isFixedPt)
    exact (hrel.fixedPoint_unique hfix).symm
  simpa only [hfp_eq] using hrel.tendsto_iterate_fixedPoint x₀

/-- **Stabilization of expansive negative-scaling maps by under-relaxation**: for the expansive
linear map `T x = (-α) • x` with `α > 1` (whose unrelaxed Picard iteration diverges), choosing
`0 < ω < 2 / (1 + α)` renders `relaxedStep T ω` a strict contraction with factor
`|1 - ω * (1 + α)| < 1`. -/
theorem contractingWith_relaxedStep_neg_smul {α ω : ℝ} (hα : 1 < α) (hω₀ : 0 < ω)
    (hω_hi : ω < 2 / (1 + α)) :
    ContractingWith (⟨|1 - ω * (1 + α)|, abs_nonneg _⟩ : ℝ≥0)
      (relaxedStep (fun x : X ↦ (-α) • x) ω) := by
  have h1α : 0 < 1 + α := by linarith
  have hprod : ω * (1 + α) < 2 := (lt_div_iff₀ h1α).mp hω_hi
  have hpos : 0 < ω * (1 + α) := mul_pos hω₀ h1α
  refine ⟨?_, ?_⟩
  · change |1 - ω * (1 + α)| < 1
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : relaxedStep (fun z : X ↦ (-α) • z) ω x -
        relaxedStep (fun z : X ↦ (-α) • z) ω y = (1 - ω * (1 + α)) • (x - y) := by
      simp only [relaxedStep_def]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
    exact le_rfl

end RelaxedStepNormed

end SaddlePoint

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace Matrix

/-- **Stable saddle-point eigenproblem witness on `Fin 2` / `Fin 1`**: with `A = -2 • 1`,
`M = 1` (SPD), and `B = [[1, -1]]` (full row rank), `u = (1, 1)` is solenoidal,
`(-2, (1, 1), 0)` is a saddle generalized eigenpair, `saddleMassMatrix M (Fin 1)` is singular,
and the entire saddle-point spectrum is spectrally stable (`IsSpectrallyStable`). -/
theorem exists_stable_saddleEigenpair_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
    M.PosDef ∧ B.HasFullRowRank ∧ ¬ IsUnit (saddleMassMatrix M (Fin 1)) ∧
      IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
        (B.map Complex.ofReal) (-2 : ℂ) ![1, 1] ![0] ∧
      IsSpectrallyStable
        (saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal) (B.map Complex.ofReal)) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  have hM : M.PosDef := PosDef.one
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![y 0, 0], ?_⟩
    ext i
    fin_cases i
    simp [B, mulVec, dotProduct, Fin.sum_univ_two]
  have hAneg : ∀ x : Fin 2 → ℝ, x ≠ 0 → B *ᵥ x = 0 → x ⬝ᵥ (A *ᵥ x) < 0 := by
    intro x hx _
    have hpos : 0 < x ⬝ᵥ x := by
      have := hM.dotProduct_mulVec_pos hx
      simpa [M] using this
    have hAx : x ⬝ᵥ (A *ᵥ x) = (-2 : ℝ) * (x ⬝ᵥ x) := by
      rw [show A = (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl, smul_mulVec, one_mulVec,
        dotProduct_smul, smul_eq_mul]
    rw [hAx]
    linarith
  refine ⟨hM, hB, not_isUnit_saddleMassMatrix M, ?_,
    isSpectrallyStable_saddleSpectrum_of_quadForm_neg hM hAneg⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp at h
  · ext i
    fin_cases i <;>
      simp [A, M, B, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  · ext j
    fin_cases j
    simp [B, mulVec, dotProduct, Fin.sum_univ_two]

/-- **Unstable Hopf complex-conjugate pair witness on `Fin 3` / `Fin 1`**: with
`A = [[1, -2, 0], [2, 1, 0], [0, 0, -1]]`, `M = 1` (SPD), and `B = [[0, 0, 1]]` (full row rank),
the solenoidal subspace `ker(B)` is spanned by `e₀, e₁` and carries the genuinely non-real
conjugate pair `1 + 2 i` and `1 - 2 i` (both with real part `1 > 0`), witnessing
`IsSpectrallyUnstable` and `lam.im ≠ 0`. -/
theorem exists_hopf_conjugate_pair_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, -2, 0], ![2, 1, 0], ![0, 0, -1]]
    let M : Matrix (Fin 3) (Fin 3) ℝ := 1
    let B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
    let lam : ℂ := 1 + 2 * Complex.I
    let u : Fin 3 → ℂ := ![1, -Complex.I, 0]
    M.PosDef ∧ B.HasFullRowRank ∧ lam.im ≠ 0 ∧ 0 < lam.re ∧
      IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
        (B.map Complex.ofReal) lam u ![0] ∧
      IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
        (B.map Complex.ofReal) (star lam) (star u) (star ![0]) ∧
      IsSpectrallyUnstable
        (saddleSpectrum (A.map Complex.ofReal) (M.map Complex.ofReal) (B.map Complex.ofReal)) := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -2, 0], ![2, 1, 0], ![0, 0, -1]]
  set M : Matrix (Fin 3) (Fin 3) ℝ := 1
  set B : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ if j = 2 then 1 else 0
  set lam : ℂ := 1 + 2 * Complex.I
  set u : Fin 3 → ℂ := ![1, -Complex.I, 0]
  have hM : M.PosDef := PosDef.one
  have hB : B.HasFullRowRank := by
    rw [hasFullRowRank_iff_surjective_mulVec]
    intro y
    refine ⟨![0, 0, y 0], ?_⟩
    ext i
    fin_cases i
    simp [B, mulVec, dotProduct]
  have heig : IsSaddleGeneralizedEigenpair (A.map Complex.ofReal) (M.map Complex.ofReal)
      (B.map Complex.ofReal) lam u ![0] := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h := congrFun h0 0
      simp [u] at h
    · ext i
      fin_cases i
      · simp [A, M, B, lam, u, mulVec, dotProduct, Fin.sum_univ_three]
      · simp [A, M, B, lam, u, mulVec, dotProduct, Fin.sum_univ_three]
        ring_nf
        simp [Complex.I_sq]
        ring
      · simp [A, M, B, lam, u, mulVec, dotProduct, Fin.sum_univ_three]
    · ext j
      fin_cases j
      simp [B, u, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨hM, hB, ?_, ?_, heig, heig.conj, ⟨lam, ⟨u, ![0], heig⟩, ?_⟩⟩
  · simp [lam]
  · simp [lam]
  · simp [lam]

/-- **Spurious pressure mode witness when `¬ B.HasFullRowRank`**: for `B = 0` on `Fin 1 × Fin 2`,
`B` fails full row rank, and the nonzero pressure vector `p = ![1]` satisfies the zero-velocity
block generalized eigenproblem for every `lam : ℝ`. -/
theorem exists_spurious_pressure_mode_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 1) (Fin 2) ℝ := 0
    let p : Fin 1 → ℝ := ![1]
    ¬ B.HasFullRowRank ∧ p ≠ 0 ∧
      ∀ lam : ℝ,
        fromBlocks A Bᵀ B 0 *ᵥ Sum.elim (0 : Fin 2 → ℝ) p =
          lam • (saddleMassMatrix M (Fin 1) *ᵥ Sum.elim (0 : Fin 2 → ℝ) p) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set M : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 1) (Fin 2) ℝ := 0
  set p : Fin 1 → ℝ := ![1]
  refine ⟨?_, ?_, fun lam ↦ ?_⟩
  · intro hB
    obtain ⟨x, hx⟩ := hB.surjective_mulVec ![1]
    have h0 := congrFun hx 0
    simp [B] at h0
  · intro hp0
    have h0 := congrFun hp0 0
    simp [p] at h0
  · rw [block_mulVec_sumElim_zero_iff]
    simp [B]

end Matrix

namespace SaddlePoint

/-- **Relaxation stabilizes divergent Picard witness**: for `T x = (-2 : ℝ) • x` on `ℝ`, unrelaxed
Picard expands distances by a factor of `2` (so `¬ ContractingWith K T` for every `K : ℝ≥0`),
whereas under-relaxation with `ω = 1 / 2` makes `relaxedStep T (1 / 2)` a strict contraction with
factor `1 / 2` whose iterates converge to the unique fixed point `0`. -/
theorem exists_relaxedStep_stabilizes_neg_two :
    let T : ℝ → ℝ := fun x ↦ (-2 : ℝ) • x
    (∀ K : ℝ≥0, ¬ ContractingWith K T) ∧
      ContractingWith (1 / 2 : ℝ≥0) (relaxedStep T (1 / 2)) ∧
      ∀ x₀ : ℝ, Tendsto (fun k : ℕ ↦ (relaxedStep T (1 / 2))^[k] x₀) atTop (nhds 0) := by
  dsimp only
  set T : ℝ → ℝ := fun x ↦ (-2 : ℝ) • x
  have hdiv : ∀ K : ℝ≥0, ¬ ContractingWith K T := by
    intro K hK
    have hdist := hK.dist_le_mul (1 : ℝ) 0
    have hKlt : (K : ℝ) < 1 := hK.1
    simp only [T, smul_eq_mul, mul_one, mul_zero, Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_one, mul_one] at hdist
    linarith
  have hcon_raw :=
    contractingWith_relaxedStep_neg_smul (X := ℝ) (α := 2) (ω := 1 / 2) (by norm_num)
      (by norm_num) (by norm_num)
  have hKeq : (⟨|(1 : ℝ) - (1 / 2) * (1 + 2)|, abs_nonneg _⟩ : ℝ≥0) = 1 / 2 := by
    apply NNReal.eq
    change |(1 : ℝ) - (1 / 2) * (1 + 2)| = ((1 / 2 : ℝ≥0) : ℝ)
    push_cast
    norm_num
  have hcon : ContractingWith (1 / 2 : ℝ≥0) (relaxedStep T (1 / 2)) := by
    rw [hKeq] at hcon_raw
    exact hcon_raw
  refine ⟨hdiv, hcon, fun x₀ ↦ ?_⟩
  have hfp : hcon.fixedPoint (relaxedStep T (1 / 2)) = 0 := by
    have h0 : Function.IsFixedPt (relaxedStep T (1 / 2)) 0 := by
      simp [Function.IsFixedPt, T]
    exact (hcon.fixedPoint_unique h0).symm
  simpa only [hfp] using hcon.tendsto_iterate_fixedPoint x₀

end SaddlePoint

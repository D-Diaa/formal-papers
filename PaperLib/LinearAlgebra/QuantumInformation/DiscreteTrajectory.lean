module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Discrete Quantum Trajectories, Kraus Word Products, and Cylinder Born Probabilities

This module develops discrete-time quantum trajectory products and Born-rule path statistics over
finite-dimensional matrix algebras `Matrix n n 𝕜` and Hilbert spaces `EuclideanSpace 𝕜 n`,
using standard Lean axioms:

1. **Discrete Kraus products and block coarse-graining** (`QuantumInformation.krausProd`,
   `QuantumInformation.krausWord`, `QuantumInformation.blockKraus`): path-indexed and finite-word
   Kraus operator products, shift-additivity via `TauCeti.Probability.shift`, block decomposition,
   and completeness preservation `∑ w : Fin k → ι, (krausWord M w)ᴴ * krausWord M w = 1`.
2. **Instrument trajectory superoperators** (`QuantumInformation.instrumentTrajOp`): sequential
   composition of quantum instrument channels along a trajectory with shift-additivity.
3. **Trajectory Born probabilities and conditioned states** (`QuantumInformation.trajBornProb`,
   `QuantumInformation.trajState`, `QuantumInformation.trajPureVec`,
   `QuantumInformation.trajPureVecWord`): nonnegativity, zero-probability annihilation,
   preservation of `Matrix.IsDensityMatrix` along positive-probability branches, and pure-state
   vector evolution on `EuclideanSpace 𝕜 n`.
4. **Cylinder sets and Born cylinder probabilities** (`QuantumInformation.cylinderSet`,
   `QuantumInformation.bornCylinderProb`): measurability of finite-prefix cylinder sets on path
   space via `TauCeti.Probability.measurable_prefixProj`, nonnegativity, and normalization to `1`
   on `Finset.univ`.
5. **Concrete `Fin 2` witnesses** (`QuantumInformation.exists_fin_two_trajWitness_pos`,
   `QuantumInformation.exists_fin_two_trajWitness_zero`): projective measurement witnesses on `ℂ`
   for both positive-probability coherent trajectories and zero-probability orthogonal branches.

## Main declarations

- `QuantumInformation.krausProd`, `QuantumInformation.krausProd_zero`,
  `QuantumInformation.krausProd_succ`, `QuantumInformation.krausProd_add`.
- `QuantumInformation.krausWord`, `QuantumInformation.krausWord_zero`,
  `QuantumInformation.krausWord_succ`, `QuantumInformation.krausWord_eq_krausProd`,
  `QuantumInformation.sum_krausWord_mul_conjTranspose_eq_one`.
- `QuantumInformation.blockKraus`, `QuantumInformation.blockKraus_def`,
  `QuantumInformation.blockKraus_zero`, `QuantumInformation.blockKraus_one`,
  `QuantumInformation.krausProd_mul_eq_blockKraus`.
- `QuantumInformation.instrumentTrajOp`, `QuantumInformation.instrumentTrajOp_zero`,
  `QuantumInformation.instrumentTrajOp_succ`, `QuantumInformation.instrumentTrajOp_add`.
- `QuantumInformation.trajBornProb`, `QuantumInformation.trajBornProb_def`,
  `QuantumInformation.krausProd_mul_conjTranspose_posSemidef`,
  `QuantumInformation.trajBornProb_nonneg`.
- `QuantumInformation.trajState`, `QuantumInformation.trajState_def`,
  `QuantumInformation.trajState_eq_zero_of_prob_eq_zero`,
  `QuantumInformation.trajState_posSemidef`, `QuantumInformation.trajState_trace_eq_one`,
  `QuantumInformation.trajState_isDensityMatrix`.
- `QuantumInformation.trajPureVec`, `QuantumInformation.trajPureVec_def`,
  `QuantumInformation.trajPureVec_norm_eq_one`, `QuantumInformation.trajPureVecWord`,
  `QuantumInformation.trajPureVecWord_def`, `QuantumInformation.trajPureVecWord_norm_eq_one`,
  `QuantumInformation.trajPureVecWord_eq_trajPureVec`.
- `QuantumInformation.cylinderSet`, `QuantumInformation.cylinderSet_def`,
  `QuantumInformation.mem_cylinderSet`, `QuantumInformation.measurableSet_cylinderSet`.
- `QuantumInformation.bornCylinderProb`, `QuantumInformation.bornCylinderProb_def`,
  `QuantumInformation.bornCylinderProb_nonneg`, `QuantumInformation.bornCylinderProb_univ`.
- `QuantumInformation.exists_fin_two_trajWitness_pos`,
  `QuantumInformation.exists_fin_two_trajWitness_zero`.

## Scope notes

None.
-/

public section

open scoped ComplexOrder Matrix InnerProductSpace

namespace QuantumInformation

section KrausProducts

/-- Discrete-time Kraus operator product along a measurement outcome sequence `b : ℕ → ι` up to
step `k`, ordered so `M (b 0)` acts first on the right and `M (b (k - 1))` acts last on the
left. -/
def krausProd {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) : ℕ → Matrix n n 𝕜
  | 0 => 1
  | step + 1 => M (b step) * krausProd M b step

/-- Base case of `krausProd`: the empty trajectory product is the identity matrix. -/
@[simp]
theorem krausProd_zero {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) :
    krausProd M b 0 = 1 := by rfl

/-- Step recurrence of `krausProd`: appending outcome `b step` multiplies on the left by
`M (b step)`. -/
@[simp]
theorem krausProd_succ {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (step : ℕ) :
    krausProd M b (step + 1) = M (b step) * krausProd M b step := by rfl

/-- Semigroup shift-additivity of `krausProd`: splitting `m + k` steps separates the tail block of
length `m` along the `k`-shifted sequence `(TauCeti.Probability.shift ι)^[k] b` from the initial
prefix product of length `k`. -/
theorem krausProd_add {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (m k : ℕ) :
    krausProd M b (m + k) =
      krausProd M ((TauCeti.Probability.shift ι)^[k] b) m * krausProd M b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, krausProd_succ, krausProd_succ, ih, Matrix.mul_assoc,
      TauCeti.Probability.shift_iterate_apply]

/-- Kraus operator product indexed by a finite outcome word `w : Fin k → ι`. -/
def krausWord {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) : ∀ {k : ℕ}, (Fin k → ι) → Matrix n n 𝕜
  | 0, _ => 1
  | k + 1, w => M (w (Fin.last k)) * krausWord M (Fin.init w)

/-- Base case of `krausWord`: the empty word yields the identity matrix. -/
@[simp]
theorem krausWord_zero {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (w : Fin 0 → ι) :
    krausWord M w = 1 := by rfl

/-- Inductive step of `krausWord`: peeling off the last coordinate `Fin.last k` multiplies on the
left by `M (w (Fin.last k))`. -/
@[simp]
theorem krausWord_succ {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) {k : ℕ} (w : Fin (k + 1) → ι) :
    krausWord M w = M (w (Fin.last k)) * krausWord M (Fin.init w) := by rfl

/-- Evaluating `krausWord` on the length-`k` prefix of an infinite sequence `b : ℕ → ι` recovers
`krausProd M b k`. -/
@[simp]
theorem krausWord_eq_krausProd {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (k : ℕ) :
    krausWord M (fun i : Fin k ↦ b i.1) = krausProd M b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [krausWord_succ, krausProd_succ]
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ b i.1) = fun i : Fin k ↦ b i.1 := rfl
    rw [hinit, ih]
    rfl

/-- Coarse-grained block Kraus operator of block length `c` starting at block index `m` along
`b : ℕ → ι`. -/
def blockKraus {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (c m : ℕ) : Matrix n n 𝕜 :=
  krausProd M ((TauCeti.Probability.shift ι)^[m * c] b) c

/-- Definitional expansion of `blockKraus`. -/
theorem blockKraus_def {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (c m : ℕ) :
    blockKraus M b c m = krausProd M ((TauCeti.Probability.shift ι)^[m * c] b) c := by rfl

/-- A block of length zero is the identity matrix. -/
@[simp]
theorem blockKraus_zero {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (m : ℕ) :
    blockKraus M b 0 m = 1 := by
  simp [blockKraus_def]

/-- A block of length one equals the single Kraus operator `M (b m)`. -/
@[simp]
theorem blockKraus_one {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (m : ℕ) :
    blockKraus M b 1 m = M (b m) := by
  simp [blockKraus_def]

/-- Blocking identity: a trajectory product of length `m * c` equals the `m`-step product of
length-`c` block Kraus operators `blockKraus M b c`. -/
theorem krausProd_mul_eq_blockKraus {ι n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Semiring 𝕜]
    (M : ι → Matrix n n 𝕜) (b : ℕ → ι) (c m : ℕ) :
    krausProd M b (m * c) = krausProd (blockKraus M b c) id m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m * c) c, krausProd_add, ← blockKraus_def, ih,
      krausProd_succ, id_eq]

/-- Completeness preservation for Kraus word products: if `∑ i, (M i)ᴴ * M i = 1`, then the
length-`k` Kraus words satisfy `∑ w : Fin k → ι, (krausWord M w)ᴴ * krausWord M w = 1`. -/
theorem sum_krausWord_mul_conjTranspose_eq_one {ι n 𝕜 : Type*} [Fintype ι] [Fintype n]
    [DecidableEq n] [Semiring 𝕜] [StarRing 𝕜] {M : ι → Matrix n n 𝕜}
    (hM : ∑ i : ι, (M i)ᴴ * M i = 1) (k : ℕ) :
    ∑ w : Fin k → ι, (krausWord M w)ᴴ * krausWord M w = 1 := by
  induction k with
  | zero =>
    have : Unique (Fin 0 → ι) := inferInstance
    rw [Fintype.sum_unique]
    simp
  | succ k ih =>
    let e := Fin.snocEquiv (fun _ : Fin (k + 1) ↦ ι)
    rw [← Fintype.sum_equiv e (fun p ↦ (krausWord M (e p))ᴴ * krausWord M (e p))
      (fun w ↦ (krausWord M w)ᴴ * krausWord M w) fun _ ↦ rfl]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (i : ι) (w : Fin k → ι),
        (krausWord M (e (i, w)))ᴴ * krausWord M (e (i, w)) =
          (krausWord M w)ᴴ * ((M i)ᴴ * M i) * krausWord M w := by
      intro i w
      have he : e (i, w) = Fin.snoc w i := by rfl
      rw [he, krausWord_succ, Fin.snoc_last, Fin.init_snoc, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm]
    have hinner : ∀ w : Fin k → ι,
        (∑ i : ι, (krausWord M w)ᴴ * ((M i)ᴴ * M i) * krausWord M w) =
          (krausWord M w)ᴴ * krausWord M w := by
      intro w
      rw [← Finset.sum_mul, ← Finset.mul_sum, hM, Matrix.mul_one]
    simp_rw [hinner, ih]

end KrausProducts

section InstrumentSuperoperators

/-- Sequential composition of quantum instrument superoperators
`ℰ : ι → Module.End 𝕜 (Matrix n n 𝕜)` along an outcome trajectory `b : ℕ → ι`. -/
def instrumentTrajOp {ι n 𝕜 : Type*} [Semiring 𝕜]
    (ℰ : ι → Module.End 𝕜 (Matrix n n 𝕜)) (b : ℕ → ι) :
    ℕ → Module.End 𝕜 (Matrix n n 𝕜)
  | 0 => 1
  | step + 1 => ℰ (b step) * instrumentTrajOp ℰ b step

/-- Base case of `instrumentTrajOp`: at step `0`, the trajectory superoperator is the identity. -/
@[simp]
theorem instrumentTrajOp_zero {ι n 𝕜 : Type*} [Semiring 𝕜]
    (ℰ : ι → Module.End 𝕜 (Matrix n n 𝕜)) (b : ℕ → ι) :
    instrumentTrajOp ℰ b 0 = 1 := by rfl

/-- Step recurrence of `instrumentTrajOp`: advancing by one step composes on the left with
`ℰ (b step)`. -/
@[simp]
theorem instrumentTrajOp_succ {ι n 𝕜 : Type*} [Semiring 𝕜]
    (ℰ : ι → Module.End 𝕜 (Matrix n n 𝕜)) (b : ℕ → ι) (step : ℕ) :
    instrumentTrajOp ℰ b (step + 1) = ℰ (b step) * instrumentTrajOp ℰ b step := by rfl

/-- Semigroup shift-additivity of `instrumentTrajOp`. -/
theorem instrumentTrajOp_add {ι n 𝕜 : Type*} [Semiring 𝕜]
    (ℰ : ι → Module.End 𝕜 (Matrix n n 𝕜)) (b : ℕ → ι) (m k : ℕ) :
    instrumentTrajOp ℰ b (m + k) =
      instrumentTrajOp ℰ ((TauCeti.Probability.shift ι)^[k] b) m * instrumentTrajOp ℰ b k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, instrumentTrajOp_succ, instrumentTrajOp_succ, ih, mul_assoc,
      TauCeti.Probability.shift_iterate_apply]

end InstrumentSuperoperators

section TrajectoryStates

/-- Born-rule probability of observing the length-`k` prefix of outcome sequence `b` starting from
initial matrix `ρ₀`. -/
noncomputable def trajBornProb {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (b : ℕ → ι) (k : ℕ) : ℝ :=
  RCLike.re (krausProd M b k * ρ₀ * (krausProd M b k)ᴴ).trace

/-- Definitional expansion of `trajBornProb`. -/
theorem trajBornProb_def {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (b : ℕ → ι) (k : ℕ) :
    trajBornProb M ρ₀ b k =
      RCLike.re (krausProd M b k * ρ₀ * (krausProd M b k)ᴴ).trace := by rfl

/-- Conjugating a positive semidefinite matrix `ρ₀` by `krausProd M b k` yields a positive
semidefinite matrix. -/
theorem krausProd_mul_conjTranspose_posSemidef {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (M : ι → Matrix n n 𝕜) {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef)
    (b : ℕ → ι) (k : ℕ) :
    (krausProd M b k * ρ₀ * (krausProd M b k)ᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same (krausProd M b k)

private lemma re_trace_nonneg_of_posSemidef {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  classical
  rw [hA.1.trace_eq_sum_eigenvalues, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i

private lemma trace_eq_ofReal_re_of_posSemidef {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.trace = (RCLike.re A.trace : 𝕜) := by
  classical
  rw [hA.1.trace_eq_sum_eigenvalues, map_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Every trajectory Born probability from a positive semidefinite initial matrix is
nonnegative. -/
theorem trajBornProb_nonneg {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef)
    (b : ℕ → ι) (k : ℕ) :
    0 ≤ trajBornProb M ρ₀ b k :=
  re_trace_nonneg_of_posSemidef (krausProd_mul_conjTranspose_posSemidef M hρ b k)

/-- Conditioned quantum state after observing the first `k` outcomes of `b` starting from `ρ₀`
(returning `0` on zero-probability branches via `0⁻¹ = 0`). -/
noncomputable def trajState {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (b : ℕ → ι) (k : ℕ) : Matrix n n 𝕜 :=
  (trajBornProb M ρ₀ b k)⁻¹ • (krausProd M b k * ρ₀ * (krausProd M b k)ᴴ)

/-- Definitional expansion of `trajState`. -/
theorem trajState_def {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (b : ℕ → ι) (k : ℕ) :
    trajState M ρ₀ b k =
      (trajBornProb M ρ₀ b k)⁻¹ • (krausProd M b k * ρ₀ * (krausProd M b k)ᴴ) := by rfl

/-- On any zero-probability branch, `trajState` vanishes. -/
theorem trajState_eq_zero_of_prob_eq_zero {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} {ρ₀ : Matrix n n 𝕜} {b : ℕ → ι} {k : ℕ}
    (hp : trajBornProb M ρ₀ b k = 0) :
    trajState M ρ₀ b k = 0 := by
  rw [trajState_def, hp, inv_zero, zero_smul]

/-- The conditioned trajectory state from a positive semidefinite initial matrix is positive
semidefinite. -/
theorem trajState_posSemidef {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef)
    (b : ℕ → ι) (k : ℕ) :
    (trajState M ρ₀ b k).PosSemidef :=
  (krausProd_mul_conjTranspose_posSemidef M hρ b k).smul
    (inv_nonneg.mpr (trajBornProb_nonneg M hρ b k))

/-- Along any positive-probability trajectory branch (`trajBornProb ≠ 0`), `trajState` has unit
trace. -/
theorem trajState_trace_eq_one {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef) {b : ℕ → ι} {k : ℕ}
    (hp : trajBornProb M ρ₀ b k ≠ 0) :
    (trajState M ρ₀ b k).trace = 1 := by
  have hA := krausProd_mul_conjTranspose_posSemidef M hρ b k
  rw [trajState_def, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
    trace_eq_ofReal_re_of_posSemidef hA, ← trajBornProb_def, ← RCLike.ofReal_mul,
    inv_mul_cancel₀ hp, RCLike.ofReal_one]

/-- Along any positive-probability trajectory branch (`trajBornProb ≠ 0`) from a positive
semidefinite initial matrix, `trajState` is a density matrix (`Matrix.IsDensityMatrix`). -/
theorem trajState_isDensityMatrix {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef) {b : ℕ → ι} {k : ℕ}
    (hp : trajBornProb M ρ₀ b k ≠ 0) :
    (trajState M ρ₀ b k).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨trajState_posSemidef M hρ b k, trajState_trace_eq_one hρ hp⟩

/-- Normalized conditioned pure-state vector in `EuclideanSpace 𝕜 n` along outcome path `b` up to
step `k`. -/
noncomputable def trajPureVec {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ψ₀ : EuclideanSpace 𝕜 n) (b : ℕ → ι) (k : ℕ) :
    EuclideanSpace 𝕜 n :=
  ‖(krausProd M b k).toEuclideanLin ψ₀‖⁻¹ • (krausProd M b k).toEuclideanLin ψ₀

/-- Definitional expansion of `trajPureVec`. -/
theorem trajPureVec_def {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ψ₀ : EuclideanSpace 𝕜 n) (b : ℕ → ι) (k : ℕ) :
    trajPureVec M ψ₀ b k =
      ‖(krausProd M b k).toEuclideanLin ψ₀‖⁻¹ • (krausProd M b k).toEuclideanLin ψ₀ := by rfl

/-- Whenever the unnormalized evolved vector `(krausProd M b k).toEuclideanLin ψ₀` is nonzero,
`trajPureVec M ψ₀ b k` has unit norm. -/
theorem trajPureVec_norm_eq_one {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} {ψ₀ : EuclideanSpace 𝕜 n} {b : ℕ → ι} {k : ℕ}
    (h : (krausProd M b k).toEuclideanLin ψ₀ ≠ 0) :
    ‖trajPureVec M ψ₀ b k‖ = 1 := by
  rw [trajPureVec_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Normalized conditioned pure-state vector in `EuclideanSpace 𝕜 n` indexed by a finite outcome
word `w : Fin k → ι`. -/
noncomputable def trajPureVecWord {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ψ₀ : EuclideanSpace 𝕜 n) {k : ℕ} (w : Fin k → ι) :
    EuclideanSpace 𝕜 n :=
  ‖(krausWord M w).toEuclideanLin ψ₀‖⁻¹ • (krausWord M w).toEuclideanLin ψ₀

/-- Definitional expansion of `trajPureVecWord`. -/
theorem trajPureVecWord_def {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ψ₀ : EuclideanSpace 𝕜 n) {k : ℕ} (w : Fin k → ι) :
    trajPureVecWord M ψ₀ w =
      ‖(krausWord M w).toEuclideanLin ψ₀‖⁻¹ • (krausWord M w).toEuclideanLin ψ₀ := by rfl

/-- Whenever the unnormalized evolved vector `(krausWord M w).toEuclideanLin ψ₀` is nonzero,
`trajPureVecWord M ψ₀ w` has unit norm. -/
theorem trajPureVecWord_norm_eq_one {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} {ψ₀ : EuclideanSpace 𝕜 n} {k : ℕ} {w : Fin k → ι}
    (h : (krausWord M w).toEuclideanLin ψ₀ ≠ 0) :
    ‖trajPureVecWord M ψ₀ w‖ = 1 := by
  rw [trajPureVecWord_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Evaluating `trajPureVecWord` on the length-`k` prefix of an infinite sequence `b` agrees with
`trajPureVec`. -/
theorem trajPureVecWord_eq_trajPureVec {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ψ₀ : EuclideanSpace 𝕜 n) (b : ℕ → ι) (k : ℕ) :
    trajPureVecWord M ψ₀ (fun i : Fin k ↦ b i.1) = trajPureVec M ψ₀ b k := by
  rw [trajPureVecWord_def, trajPureVec_def, krausWord_eq_krausProd]

end TrajectoryStates

section CylinderProbability

/-- Finite-prefix cylinder set in path space `ℕ → ι` determined by a base set `B ⊆ (Fin k → ι)`.
-/
def cylinderSet {ι : Type*} (k : ℕ) (B : Set (Fin k → ι)) : Set (ℕ → ι) :=
  { b | (fun i : Fin k ↦ b i.1) ∈ B }

/-- Definitional expansion of `cylinderSet`. -/
theorem cylinderSet_def {ι : Type*} (k : ℕ) (B : Set (Fin k → ι)) :
    cylinderSet k B = { b | (fun i : Fin k ↦ b i.1) ∈ B } := by rfl

/-- Membership characterization for `cylinderSet`. -/
@[simp, grind =]
theorem mem_cylinderSet {ι : Type*} {k : ℕ} {B : Set (Fin k → ι)} {b : ℕ → ι} :
    b ∈ cylinderSet k B ↔ (fun i : Fin k ↦ b i.1) ∈ B := by rfl

/-- Every cylinder set with a measurable base `B : Set (Fin k → ι)` is measurable in path space
`ℕ → ι`. -/
theorem measurableSet_cylinderSet {ι : Type*} [MeasurableSpace ι] (k : ℕ)
    {B : Set (Fin k → ι)} (hB : MeasurableSet B) :
    MeasurableSet (cylinderSet k B) :=
  hB.preimage (TauCeti.Probability.measurable_prefixProj k)

/-- Total Born probability assigned to a finite set of length-`k` outcome words `B`. -/
noncomputable def bornCylinderProb {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (k : ℕ) (B : Finset (Fin k → ι)) : ℝ :=
  ∑ w ∈ B, RCLike.re (krausWord M w * ρ₀ * (krausWord M w)ᴴ).trace

/-- Definitional expansion of `bornCylinderProb`. -/
theorem bornCylinderProb_def {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) (ρ₀ : Matrix n n 𝕜) (k : ℕ) (B : Finset (Fin k → ι)) :
    bornCylinderProb M ρ₀ k B =
      ∑ w ∈ B, RCLike.re (krausWord M w * ρ₀ * (krausWord M w)ᴴ).trace := by rfl

/-- Born cylinder probabilities from any positive semidefinite matrix `ρ₀` are nonnegative. -/
theorem bornCylinderProb_nonneg {ι n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (M : ι → Matrix n n 𝕜) {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.PosSemidef) (k : ℕ)
    (B : Finset (Fin k → ι)) :
    0 ≤ bornCylinderProb M ρ₀ k B := by
  rw [bornCylinderProb_def]
  exact Finset.sum_nonneg fun w _ ↦
    re_trace_nonneg_of_posSemidef (hρ.mul_mul_conjTranspose_same (krausWord M w))

/-- Normalization of Born cylinder probabilities: if `M` is Kraus-complete
(`∑ i, (M i)ᴴ * M i = 1`) and `ρ₀` is a density matrix, then `bornCylinderProb M ρ₀ k Finset.univ`
equals `1`. -/
theorem bornCylinderProb_univ {ι n 𝕜 : Type*} [Fintype ι] [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : ι → Matrix n n 𝕜} (hM : ∑ i : ι, (M i)ᴴ * M i = 1)
    {ρ₀ : Matrix n n 𝕜} (hρ : ρ₀.IsDensityMatrix) (k : ℕ) :
    bornCylinderProb M ρ₀ k Finset.univ = 1 := by
  rw [bornCylinderProb_def]
  have hcyc : ∀ w : Fin k → ι,
      (krausWord M w * ρ₀ * (krausWord M w)ᴴ).trace =
        ((krausWord M w)ᴴ * krausWord M w * ρ₀).trace := fun w ↦ by
    rw [Matrix.trace_mul_cycle]
  simp_rw [hcyc]
  rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
    sum_krausWord_mul_conjTranspose_eq_one hM k, Matrix.one_mul, hρ.re_trace]

end CylinderProbability

section FinTwoWitnesses

private lemma krausProd_const_zero_proj {k : ℕ} (hk : 1 ≤ k) :
    krausProd (fun i : Fin 2 ↦ match i with
      | 0 => Matrix.diagonal ![(1 : ℂ), 0]
      | 1 => Matrix.diagonal ![0, (1 : ℂ)]) (fun _ ↦ 0) k =
      Matrix.diagonal ![(1 : ℂ), 0] := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp [krausProd_succ]
  | succ m ih =>
    rw [Nat.add_assoc, krausProd_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete `Fin 2` positive witness: for the computational-basis projective measurement
`M 0 = |0⟩⟨0|`, `M 1 = |1⟩⟨1|` and a mixed coherent density matrix `ρ₀` (`ρ₀ 0 1 ≠ 0`) along the
constant `0` outcome path `b`, every finite prefix has strictly positive Born probability,
`trajState M ρ₀ b k` is a density matrix, and `bornCylinderProb M ρ₀ k Finset.univ = 1`. -/
theorem exists_fin_two_trajWitness_pos :
    ∃ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (b : ℕ → Fin 2),
      (∑ i : Fin 2, (M i)ᴴ * M i = 1) ∧ ρ₀.IsDensityMatrix ∧ ρ₀ 0 1 ≠ 0 ∧ ρ₀ * ρ₀ ≠ ρ₀ ∧
        (∀ k, 0 < trajBornProb M ρ₀ b k) ∧
        (∀ k, (trajState M ρ₀ b k).IsDensityMatrix) ∧
        (∀ k, bornCylinderProb M ρ₀ k Finset.univ = 1) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ match i with
    | 0 => Matrix.diagonal ![1, 0]
    | 1 => Matrix.diagonal ![0, 1]
  let v : Fin 2 → ℂ := fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let ρplus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec v (star v)
  let ρmix : Matrix (Fin 2) (Fin 2) ℂ := (Fintype.card (Fin 2) : ℝ)⁻¹ • 1
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℝ) • ρplus + (2⁻¹ : ℝ) • ρmix
  let b : ℕ → Fin 2 := fun _ ↦ 0
  have hM : ∑ i : Fin 2, (M i)ᴴ * M i = 1 := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hρplus : ρplus.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star v, ?_⟩
    simp only [ρplus, v, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, one_div_mul_one_div,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Fin.sum_univ_two]
    norm_num
  have hρmix : ρmix.IsDensityMatrix := Matrix.isDensityMatrix_inv_card_smul_one
  have hρ₀ : ρ₀.IsDensityMatrix :=
    Matrix.convex_setOf_isDensityMatrix hρplus hρmix (by norm_num) (by norm_num) (by norm_num)
  have hv_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h01 : ρ₀ 0 1 = (1 / 4 : ℂ) := by
    simp only [ρ₀, ρplus, ρmix, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, v, Complex.star_def, Complex.conj_ofReal, hv_sq, Matrix.one_apply,
      Fin.isValue, zero_ne_one, ↓reduceIte, smul_zero, add_zero, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    norm_num
  have hcoh : ρ₀ 0 1 ≠ 0 := by rw [h01]; norm_num
  have h00 : ρ₀ 0 0 = (1 / 2 : ℂ) := by
    simp only [ρ₀, ρplus, ρmix, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, v, Complex.star_def, Complex.conj_ofReal, hv_sq, Matrix.one_apply_eq,
      Fintype.card_fin, Nat.cast_ofNat, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_ofNat]
    norm_num
  have h10 : ρ₀ 1 0 = (1 / 4 : ℂ) := by
    simp only [ρ₀, ρplus, ρmix, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, v, Complex.star_def, Complex.conj_ofReal, hv_sq, Matrix.one_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, smul_zero, add_zero, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    norm_num
  have hmix : ρ₀ * ρ₀ ≠ ρ₀ := fun h ↦ by
    have hmul00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10] at hmul00
    norm_num at hmul00
  have hprob : ∀ k, 0 < trajBornProb M ρ₀ b k := by
    intro k
    rcases k with _ | k
    · rw [trajBornProb_def, krausProd_zero, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one, hρ₀.re_trace]
      exact zero_lt_one
    · have hk : krausProd M b (k + 1) = M 0 := krausProd_const_zero_proj (Nat.succ_pos k)
      have hval : trajBornProb M ρ₀ b (k + 1) = 1 / 2 := by
        rw [trajBornProb_def, hk]
        have htr : (M 0 * ρ₀ * (M 0)ᴴ).trace = ρ₀ 0 0 := by
          simp [M, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
        rw [htr, h00]
        norm_num
      rw [hval]
      norm_num
  refine ⟨M, ρ₀, b, hM, hρ₀, hcoh, hmix, hprob, ?_, ?_⟩
  · exact fun k ↦ trajState_isDensityMatrix hρ₀.posSemidef (hprob k).ne'
  · exact fun k ↦ bornCylinderProb_univ hM hρ₀ k

/-- Concrete `Fin 2` zero-probability branch witness: for `M 0 = |0⟩⟨0|`, `M 1 = |1⟩⟨1|` and the
orthogonal pure state `ρ₀ = |1⟩⟨1|`, every trajectory starting with `b 0 = 0` has
`trajBornProb M ρ₀ b k = 0` and `trajState M ρ₀ b k = 0` for all `k ≥ 1`. -/
theorem exists_fin_two_trajWitness_zero :
    ∃ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (b : ℕ → Fin 2),
      (∑ i : Fin 2, (M i)ᴴ * M i = 1) ∧ ρ₀.IsDensityMatrix ∧ b 0 = 0 ∧
        (∀ k ≥ 1, trajBornProb M ρ₀ b k = 0 ∧ trajState M ρ₀ b k = 0) := by
  let M : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ match i with
    | 0 => Matrix.diagonal ![1, 0]
    | 1 => Matrix.diagonal ![0, 1]
  let e₁ : Fin 2 → ℂ := fun i ↦ if i = 1 then 1 else 0
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec e₁ (star e₁)
  let b : ℕ → Fin 2 := fun _ ↦ 0
  have hM : ∑ i : Fin 2, (M i)ᴴ * M i = 1 := by
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  have hρ₀ : ρ₀.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star e₁, ?_⟩
    simp [ρ₀, e₁, Matrix.trace, Matrix.vecMulVec_apply]
  refine ⟨M, ρ₀, b, hM, hρ₀, rfl, fun k hk ↦ ?_⟩
  have hkp : krausProd M b k = M 0 := krausProd_const_zero_proj hk
  have hzero : krausProd M b k * ρ₀ * (krausProd M b k)ᴴ = 0 := by
    rw [hkp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, ρ₀, e₁, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hp0 : trajBornProb M ρ₀ b k = 0 := by
    rw [trajBornProb_def, hzero, Matrix.trace_zero, map_zero]
  exact ⟨hp0, trajState_eq_zero_of_prob_eq_zero hp0⟩

end FinTwoWitnesses

end QuantumInformation

module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SubmatrixNorms
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Subsystem Haar Twirling on Product Spaces and Finite Quantum Spin Configurations

Normalized Haar probability twirling on a factor of a matrix Kronecker product and on a subsystem
`X ⊆ Λ` of a finite quantum spin configuration algebra `Matrix (Λ → S) (Λ → S) ℂ`, with exact
partial-trace and conditional-expectation formulas, commutativity, disjoint-region composition, and
`ℓ²` operator-norm commutator estimates.

## Main declarations
* `Matrix.kroneckerHaarTwirlRight`, `Matrix.kroneckerHaarTwirlLeft`,
  `Matrix.kroneckerHaarTwirlRight_eq_partialTraceRight_kronecker`,
  `Matrix.kroneckerHaarTwirlLeft_eq_kronecker_partialTraceLeft`, `Matrix.subsystemHaarTwirl`,
  `Matrix.subsystemHaarTwirl_eq_inclusion_expectation`,
  `Matrix.commute_subsystemHaarTwirl_inclusion`, `Matrix.subsystemHaarTwirl_union_eq`,
  `Matrix.l2_opNorm_inclusion_le`, `Matrix.l2_opNorm_inclusion`,
  `Matrix.l2_opNorm_subsystemHaarTwirl_le`, `Matrix.l2_opNorm_sub_subsystemHaarTwirl_le`,
  `Matrix.commutator_inclusion_l2_opNorm_le_of_subsystemHaarTwirl`,
  `Matrix.commutator_l2_opNorm_le_of_subsystemHaarTwirl`,
  `Matrix.l2_opNorm_sub_subsystemHaarTwirl_le_sum_singleton`.
-/

public section
noncomputable section

open MeasureTheory
open scoped Kronecker Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Private continuous-linear-map and integral helpers -/

section Helpers

private def applyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by change ‖M i j‖ ≤ 1 * ‖M‖; rw [one_mul]; exact norm_apply_le_l2_opNorm M i j

private lemma integral_apply_eq {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := ((applyCLM i j).integral_comp_comm hf).symm

private lemma conjTranspose_integral_eq {α m : Type*} [MeasurableSpace α] [Fintype m]
    [DecidableEq m] {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ)ᴴ = ∫ x, (f x)ᴴ ∂μ :=
  (LinearMap.mkContinuous
    ({ toFun := conjTranspose, map_add' := conjTranspose_add,
       map_smul' := fun (r : ℝ) _ ↦ by simp } : Matrix m m ℂ →ₗ[ℝ] Matrix m m ℂ)
    1 (fun X ↦ by change ‖Xᴴ‖ ≤ 1 * ‖X‖; rw [one_mul, l2_opNorm_conjTranspose])
      |>.integral_comp_comm hf).symm

private lemma trace_integral_eq {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) :
    (∫ x, f x ∂μ).trace = ∫ x, (f x).trace ∂μ :=
  (LinearMap.mkContinuous (traceLinearMap m ℂ ℂ) (Fintype.card m)
    norm_trace_le_card_mul_l2_opNorm |>.integral_comp_comm hf).symm

private lemma integral_unitary_conj_one {G m : Type*} [MeasurableSpace G] {μ : Measure G}
    [IsProbabilityMeasure μ] [Fintype m] [DecidableEq m] {u : G → Matrix m m ℂ}
    (hu : ∀ g, u g ∈ Matrix.unitaryGroup m ℂ) : (∫ g, u g * 1 * (u g)ᴴ ∂μ) = 1 := by
  rw [show (fun g ↦ u g * 1 * (u g)ᴴ) = fun _ ↦ 1 from funext fun g ↦ by
    rw [Matrix.mul_one, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem (hu g)],
    integral_const, probReal_univ, one_smul]

private lemma trace_integral_unitary_conj {G m : Type*} [MeasurableSpace G] {μ : Measure G}
    [IsProbabilityMeasure μ] [Fintype m] [DecidableEq m] {u : G → Matrix m m ℂ}
    (hu : ∀ g, u g ∈ Matrix.unitaryGroup m ℂ) (M : Matrix m m ℂ)
    (hint : Integrable (fun g ↦ u g * M * (u g)ᴴ) μ) :
    (∫ g, u g * M * (u g)ᴴ ∂μ).trace = M.trace := by
  rw [trace_integral_eq hint, show (fun g ↦ (u g * M * (u g)ᴴ).trace) = fun _ ↦ M.trace from
    funext fun g ↦ by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
        Unitary.star_mul_self_of_mem (hu g), Matrix.one_mul],
    integral_const, probReal_univ, one_smul]

private lemma posSemidef_integral_of {G m : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype m] [DecidableEq m] {f : G → Matrix m m ℂ}
    (hcont : Continuous f) (hpsd : ∀ g : G, (f g).PosSemidef) :
    (∫ g, f g ∂TauCeti.haarProb G).PosSemidef := by
  have hf : Integrable f (TauCeti.haarProb G) := TauCeti.integrable_continuousMap G ⟨f, hcont⟩
  have hherm : (∫ g, f g ∂TauCeti.haarProb G).IsHermitian := by
    rw [IsHermitian, conjTranspose_integral_eq hf]
    exact congrArg (∫ g, · g ∂TauCeti.haarProb G) (funext fun g ↦ (hpsd g).isHermitian.eq)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x ↦ ?_
  let qCLM : Matrix m m ℂ →L[ℂ] ℂ := ∑ i : m, ∑ j : m, (star (x i) * x j) • applyCLM i j
  have hq (M : Matrix m m ℂ) : qCLM M = star x ⬝ᵥ (M *ᵥ x) := by
    have hev (i j : m) : applyCLM i j M = M i j := rfl
    simp only [qCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, hev,
      smul_eq_mul, dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : star x ⬝ᵥ ((∫ g, f g ∂TauCeti.haarProb G) *ᵥ x) =
      ∫ g, star x ⬝ᵥ (f g *ᵥ x) ∂TauCeti.haarProb G := by
    simpa only [hq] using (qCLM.integral_comp_comm hf).symm
  have hqint : Integrable (fun g : G ↦ star x ⬝ᵥ (f g *ᵥ x)) (TauCeti.haarProb G) :=
    TauCeti.integrable_continuousMap G ⟨_, by
      simp only [dotProduct, mulVec]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul <|
        continuous_finsetSum _ fun j _ ↦ (hcont.matrix_elem i j).mul continuous_const⟩
  have hqnn (g : G) : 0 ≤ star x ⬝ᵥ (f g *ᵥ x) := (hpsd g).dotProduct_mulVec_nonneg x
  rw [hquad, Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hqint]
    exact integral_nonneg fun g ↦ (Complex.nonneg_iff.mp (hqnn g)).1
  · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hqint]
    rw [show (fun g : G ↦ Complex.imCLM (star x ⬝ᵥ (f g *ᵥ x))) = 0 from
      funext fun g ↦ ((Complex.nonneg_iff.mp (hqnn g)).2).symm, Pi.zero_def, integral_zero]

end Helpers

/-! ### 2. Kronecker-factor Haar twirls and partial-trace formulas -/

section KroneckerTwirl

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma integrable_kroneckerRight_conj (M : Matrix (m × n) (m × n) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup n ℂ ↦
      ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * M *
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ)
      (TauCeti.haarProb (Matrix.unitaryGroup n ℂ)) :=
  TauCeti.integrable_continuousMap _ ⟨_,
    ((continuous_const.matrix_kronecker continuous_subtype_val).mul continuous_const).mul
      (continuous_const.matrix_kronecker continuous_subtype_val).matrix_conjTranspose⟩

private lemma integrable_kroneckerLeft_conj (M : Matrix (m × n) (m × n) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup m ℂ ↦
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ)
      (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) :=
  TauCeti.integrable_continuousMap _ ⟨_,
    ((continuous_subtype_val.matrix_kronecker continuous_const).mul continuous_const).mul
      (continuous_subtype_val.matrix_kronecker continuous_const).matrix_conjTranspose⟩

private lemma one_kronecker_mem_unitaryGroup (U : Matrix.unitaryGroup n ℂ) :
    ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2,
    one_kronecker_one]

private lemma kronecker_one_mem_unitaryGroup (U : Matrix.unitaryGroup m ℂ) :
    ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2,
    one_kronecker_one]

omit [DecidableEq n] in
private lemma kroneckerRight_conj_apply (A : Matrix n n ℂ) (M : Matrix (m × n) (m × n) ℂ)
    (i j : m) (a b : n) :
    (((1 : Matrix m m ℂ) ⊗ₖ A) * M * ((1 : Matrix m m ℂ) ⊗ₖ A)ᴴ) (i, a) (j, b) =
      (A * M.submatrix (i, ·) (j, ·) * Aᴴ) a b := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, submatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    apply_ite star, star_zero]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · intro k _ hkj; simp [hkj.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- First-moment Haar twirl on the right factor of `M : Matrix (m × n) (m × n) ℂ`. -/
def kroneckerHaarTwirlRight (M : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  ∫ U : Matrix.unitaryGroup n ℂ, ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * M *
    ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ ∂TauCeti.haarProb (Matrix.unitaryGroup n ℂ)

/-- Definitional expansion of `Matrix.kroneckerHaarTwirlRight`. -/
theorem kroneckerHaarTwirlRight_def (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlRight M = ∫ U : Matrix.unitaryGroup n ℂ,
      ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * M *
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup n ℂ) := by rfl

/-- Right-factor Haar twirl of `0` is `0`. -/
@[simp] theorem kroneckerHaarTwirlRight_zero :
    kroneckerHaarTwirlRight (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  simp [kroneckerHaarTwirlRight_def]

/-- Right-factor Haar twirl fixes `1`. -/
@[simp] theorem kroneckerHaarTwirlRight_one :
    kroneckerHaarTwirlRight (1 : Matrix (m × n) (m × n) ℂ) = 1 :=
  integral_unitary_conj_one (m := m × n) one_kronecker_mem_unitaryGroup

/-- Right-factor Haar twirling is additive. -/
theorem kroneckerHaarTwirlRight_add (M₁ M₂ : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlRight (M₁ + M₂) =
      kroneckerHaarTwirlRight M₁ + kroneckerHaarTwirlRight M₂ := by
  simp only [kroneckerHaarTwirlRight_def, mul_add, add_mul]
  exact integral_add (integrable_kroneckerRight_conj M₁) (integrable_kroneckerRight_conj M₂)

/-- Right-factor Haar twirling is `ℂ`-homogeneous. -/
theorem kroneckerHaarTwirlRight_smul (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlRight (c • M) = c • kroneckerHaarTwirlRight M := by
  simp only [kroneckerHaarTwirlRight_def, mul_smul_comm, smul_mul_assoc, integral_smul]

/-- Right-factor Haar twirling commutes with conjugate transposition. -/
@[simp] theorem kroneckerHaarTwirlRight_conjTranspose (M : Matrix (m × n) (m × n) ℂ) :
    (kroneckerHaarTwirlRight M)ᴴ = kroneckerHaarTwirlRight Mᴴ := by
  rw [kroneckerHaarTwirlRight_def, kroneckerHaarTwirlRight_def,
    conjTranspose_integral_eq (integrable_kroneckerRight_conj M)]
  congr 1; funext U; simp [Matrix.mul_assoc]

/-- Right-factor Haar twirling preserves matrix trace. -/
@[simp] theorem trace_kroneckerHaarTwirlRight (M : Matrix (m × n) (m × n) ℂ) :
    (kroneckerHaarTwirlRight M).trace = M.trace :=
  trace_integral_unitary_conj one_kronecker_mem_unitaryGroup M (integrable_kroneckerRight_conj M)

/-- **Right-factor Kronecker Haar depolarization formula:** over a nonempty finite right factor `n`,
twirling `M : Matrix (m × n) (m × n) ℂ` by `1 ⊗ₖ U` yields `M.partialTraceRight ⊗ₖ (|n|⁻¹ • 1)`. -/
theorem kroneckerHaarTwirlRight_eq_partialTraceRight_kronecker [Nonempty n]
    (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlRight M =
      M.partialTraceRight ⊗ₖ ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [kroneckerHaarTwirlRight_def,
    integral_apply_eq (integrable_kroneckerRight_conj M) (i, a) (j, b),
    show (fun U : Matrix.unitaryGroup n ℂ ↦ (((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ)) * M *
        ((1 : Matrix m m ℂ) ⊗ₖ (U : Matrix n n ℂ))ᴴ) (i, a) (j, b)) =
      fun U : Matrix.unitaryGroup n ℂ ↦
        ((U : Matrix n n ℂ) * M.submatrix (i, ·) (j, ·) * (U : Matrix n n ℂ)ᴴ) a b from
      funext fun U ↦ kroneckerRight_conj_apply (U : Matrix n n ℂ) M i j a b,
    ← integral_apply_eq (integrable_unitaryGroup_conj (M.submatrix (i, ·) (j, ·))) a b,
    ← haarTwirl_def, haarTwirl_eq_trace_smul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, partialTraceRight_apply,
    Matrix.trace, Matrix.diag_apply, submatrix_apply, div_eq_mul_inv, mul_assoc]

/-- First-moment Haar twirl on the left factor of `M : Matrix (m × n) (m × n) ℂ`. -/
def kroneckerHaarTwirlLeft (M : Matrix (m × n) (m × n) ℂ) : Matrix (m × n) (m × n) ℂ :=
  ∫ U : Matrix.unitaryGroup m ℂ, ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
    ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)

/-- Definitional expansion of `Matrix.kroneckerHaarTwirlLeft`. -/
theorem kroneckerHaarTwirlLeft_def (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlLeft M = ∫ U : Matrix.unitaryGroup m ℂ,
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ) := by rfl

/-- Left-factor Haar twirl of `0` is `0`. -/
@[simp] theorem kroneckerHaarTwirlLeft_zero :
    kroneckerHaarTwirlLeft (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  simp [kroneckerHaarTwirlLeft_def]

/-- Left-factor Haar twirl fixes `1`. -/
@[simp] theorem kroneckerHaarTwirlLeft_one :
    kroneckerHaarTwirlLeft (1 : Matrix (m × n) (m × n) ℂ) = 1 :=
  integral_unitary_conj_one (m := m × n) kronecker_one_mem_unitaryGroup

/-- Left-factor Haar twirling is additive. -/
theorem kroneckerHaarTwirlLeft_add (M₁ M₂ : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlLeft (M₁ + M₂) = kroneckerHaarTwirlLeft M₁ + kroneckerHaarTwirlLeft M₂ := by
  simp only [kroneckerHaarTwirlLeft_def, mul_add, add_mul]
  exact integral_add (integrable_kroneckerLeft_conj M₁) (integrable_kroneckerLeft_conj M₂)

/-- Left-factor Haar twirling is `ℂ`-homogeneous. -/
theorem kroneckerHaarTwirlLeft_smul (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlLeft (c • M) = c • kroneckerHaarTwirlLeft M := by
  simp only [kroneckerHaarTwirlLeft_def, mul_smul_comm, smul_mul_assoc, integral_smul]

/-- Left-factor Haar twirling commutes with conjugate transposition. -/
@[simp] theorem kroneckerHaarTwirlLeft_conjTranspose (M : Matrix (m × n) (m × n) ℂ) :
    (kroneckerHaarTwirlLeft M)ᴴ = kroneckerHaarTwirlLeft Mᴴ := by
  rw [kroneckerHaarTwirlLeft_def, kroneckerHaarTwirlLeft_def,
    conjTranspose_integral_eq (integrable_kroneckerLeft_conj M)]
  congr 1; funext U; simp [Matrix.mul_assoc]

/-- Left-factor Haar twirling preserves matrix trace. -/
@[simp] theorem trace_kroneckerHaarTwirlLeft (M : Matrix (m × n) (m × n) ℂ) :
    (kroneckerHaarTwirlLeft M).trace = M.trace :=
  trace_integral_unitary_conj kronecker_one_mem_unitaryGroup M (integrable_kroneckerLeft_conj M)

omit [DecidableEq m] in
private lemma kroneckerLeft_conj_apply (A : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ)
    (i j : m) (a b : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) * M * (A ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (i, a) (j, b) =
      (A * M.submatrix (·, a) (·, b) * Aᴴ) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, submatrix_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    apply_ite star, star_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · simp only [↓reduceIte]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  · intro c _ hcb; simp [hcb.symm]
  · exact fun hb ↦ (hb (Finset.mem_univ b)).elim

/-- **Left-factor Kronecker Haar depolarization formula:** over a nonempty finite left factor `m`,
twirling `M : Matrix (m × n) (m × n) ℂ` by `U ⊗ₖ 1` yields `(|m|⁻¹ • 1) ⊗ₖ M.partialTraceLeft`. -/
theorem kroneckerHaarTwirlLeft_eq_kronecker_partialTraceLeft [Nonempty m]
    (M : Matrix (m × n) (m × n) ℂ) :
    kroneckerHaarTwirlLeft M =
      ((Fintype.card m : ℂ)⁻¹ • (1 : Matrix m m ℂ)) ⊗ₖ M.partialTraceLeft := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [kroneckerHaarTwirlLeft_def,
    integral_apply_eq (integrable_kroneckerLeft_conj M) (i, a) (j, b),
    show (fun U : Matrix.unitaryGroup m ℂ ↦ (((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (i, a) (j, b)) =
      fun U : Matrix.unitaryGroup m ℂ ↦
        ((U : Matrix m m ℂ) * M.submatrix (·, a) (·, b) * (U : Matrix m m ℂ)ᴴ) i j from
      funext fun U ↦ kroneckerLeft_conj_apply (U : Matrix m m ℂ) M i j a b,
    ← integral_apply_eq (integrable_unitaryGroup_conj (M.submatrix (·, a) (·, b))) i j,
    ← haarTwirl_def, haarTwirl_eq_trace_smul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply, partialTraceLeft_apply,
    Matrix.trace, Matrix.diag_apply, submatrix_apply, div_eq_mul_inv]
  ring

end KroneckerTwirl

/-! ### 3. Subsystem Haar twirl on finite quantum spin configurations -/

section SubsystemTwirl

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma continuous_subsystemHaarTwirl_conj {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ) := by
  have hinc : Continuous (TauCeti.QuantumSpin.inclusion (R := ℂ) (S := S) h) := by
    refine continuous_matrix fun σ τ ↦ ?_
    simp only [TauCeti.QuantumSpin.inclusion_apply]
    split_ifs <;> [exact continuous_id.matrix_elem _ _; exact continuous_const]
  have hc : Continuous (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ)) :=
    hinc.comp continuous_subtype_val
  exact (hc.mul continuous_const).mul hc.matrix_conjTranspose

private lemma integrable_subsystemHaarTwirl_conj {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ)
      (TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ)) :=
  TauCeti.integrable_continuousMap _ ⟨_, continuous_subsystemHaarTwirl_conj h O⟩

private lemma inclusion_mem_unitaryGroup {X Λ : Finset L} (h : X ⊆ Λ)
    (U : Matrix.unitaryGroup (X → S) ℂ) :
    TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) ∈
      Matrix.unitaryGroup (Λ → S) ℂ := by
  rw [mem_unitaryGroup_iff', ← map_star, ← map_mul, Unitary.star_mul_self_of_mem U.2, map_one]

/-- Localized Haar twirl of `O : Matrix (Λ → S) (Λ → S) ℂ` over a subsystem `X ⊆ Λ`. -/
def subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  ∫ U : Matrix.unitaryGroup (X → S) ℂ,
    TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
      (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ
        ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ)

/-- Definitional expansion of `Matrix.subsystemHaarTwirl`. -/
theorem subsystemHaarTwirl_def {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h O = ∫ U : Matrix.unitaryGroup (X → S) ℂ,
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ) := by rfl

/-- Subsystem Haar twirl of `0` is `0`. -/
@[simp] theorem subsystemHaarTwirl_zero {X Λ : Finset L} (h : X ⊆ Λ) :
    subsystemHaarTwirl h (0 : Matrix (Λ → S) (Λ → S) ℂ) = 0 := by simp [subsystemHaarTwirl_def]

/-- Subsystem Haar twirl fixes `1`. -/
@[simp] theorem subsystemHaarTwirl_one {X Λ : Finset L} (h : X ⊆ Λ) :
    subsystemHaarTwirl h (1 : Matrix (Λ → S) (Λ → S) ℂ) = 1 :=
  integral_unitary_conj_one (m := Λ → S) (inclusion_mem_unitaryGroup h)

/-- Subsystem Haar twirling is additive. -/
theorem subsystemHaarTwirl_add {X Λ : Finset L} (h : X ⊆ Λ)
    (O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h (O₁ + O₂) = subsystemHaarTwirl h O₁ + subsystemHaarTwirl h O₂ := by
  simp only [subsystemHaarTwirl_def, mul_add, add_mul]
  exact integral_add (integrable_subsystemHaarTwirl_conj h O₁)
    (integrable_subsystemHaarTwirl_conj h O₂)

/-- Subsystem Haar twirling distributes over subtraction. -/
theorem subsystemHaarTwirl_sub {X Λ : Finset L} (h : X ⊆ Λ)
    (O₁ O₂ : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h (O₁ - O₂) = subsystemHaarTwirl h O₁ - subsystemHaarTwirl h O₂ := by
  simp only [subsystemHaarTwirl_def, mul_sub, sub_mul]
  exact integral_sub (integrable_subsystemHaarTwirl_conj h O₁)
    (integrable_subsystemHaarTwirl_conj h O₂)

/-- Subsystem Haar twirling is `ℂ`-homogeneous. -/
theorem subsystemHaarTwirl_smul {X Λ : Finset L} (h : X ⊆ Λ) (c : ℂ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h (c • O) = c • subsystemHaarTwirl h O := by
  simp only [subsystemHaarTwirl_def, mul_smul_comm, smul_mul_assoc, integral_smul]

/-- Subsystem Haar twirling commutes with conjugate transposition. -/
@[simp] theorem subsystemHaarTwirl_conjTranspose {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    (subsystemHaarTwirl h O)ᴴ = subsystemHaarTwirl h Oᴴ := by
  rw [subsystemHaarTwirl_def, subsystemHaarTwirl_def,
    conjTranspose_integral_eq (integrable_subsystemHaarTwirl_conj h O)]
  congr 1; funext U; simp [Matrix.mul_assoc]

/-- Subsystem Haar twirling preserves matrix trace. -/
@[simp] theorem trace_subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    (subsystemHaarTwirl h O).trace = O.trace :=
  trace_integral_unitary_conj (inclusion_mem_unitaryGroup h) O
    (integrable_subsystemHaarTwirl_conj h O)

/-- Subsystem Haar twirling preserves Hermiticity. -/
theorem IsHermitian.subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ)
    {O : Matrix (Λ → S) (Λ → S) ℂ} (hO : O.IsHermitian) :
    (Matrix.subsystemHaarTwirl h O).IsHermitian := by
  rw [IsHermitian, subsystemHaarTwirl_conjTranspose, hO.eq]

/-- Subsystem Haar twirling preserves positive semidefiniteness. -/
theorem PosSemidef.subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ)
    {O : Matrix (Λ → S) (Λ → S) ℂ} (hO : O.PosSemidef) :
    (Matrix.subsystemHaarTwirl h O).PosSemidef :=
  posSemidef_integral_of (continuous_subsystemHaarTwirl_conj h O)
    fun _ ↦ hO.mul_mul_conjTranspose_same _

/-- Twirling over `Λ ⊆ Λ` coincides with `Matrix.haarTwirl`. -/
@[simp] theorem subsystemHaarTwirl_self (Λ : Finset L) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl (subset_refl Λ) O = haarTwirl O := by
  simp [subsystemHaarTwirl_def, haarTwirl_def]

/-- Twirling over `∅ ⊆ Λ` acts as the identity channel. -/
@[simp] theorem subsystemHaarTwirl_empty (Λ : Finset L) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl (Finset.empty_subset Λ) O = O := by
  let f₀ : ↥(∅ : Finset L) → S := fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have hsub : ∀ x : ↥(∅ : Finset L) → S, x = f₀ :=
    fun _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  rw [subsystemHaarTwirl_def, show (fun U : Matrix.unitaryGroup (↥(∅ : Finset L) → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion (Finset.empty_subset Λ) (U : Matrix _ _ ℂ) * O *
        (TauCeti.QuantumSpin.inclusion (Finset.empty_subset Λ) (U : Matrix _ _ ℂ))ᴴ) =
      fun _ ↦ O from funext fun U ↦ by
    have hU : (U : Matrix (↥(∅ : Finset L) → S) (↥(∅ : Finset L) → S) ℂ) =
        (U : Matrix _ _ ℂ) f₀ f₀ • 1 := by
      ext x y; rw [hsub x, hsub y, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hm := Unitary.star_mul_self_of_mem U.2
    rw [hU, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hm
    have hc : star ((U : Matrix _ _ ℂ) f₀ f₀) * (U : Matrix _ _ ℂ) f₀ f₀ = 1 := by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        congr_fun₂ hm f₀ f₀
    rw [hU, map_smul, map_one, smul_mul_assoc, Matrix.one_mul, conjTranspose_smul,
      conjTranspose_one, Matrix.mul_smul, Matrix.mul_one, smul_smul, hc, one_smul],
    integral_const, probReal_univ, one_smul]

private def glueConfig {X Λ : Finset L} (σ : Λ → S) (x : X → S) : Λ → S :=
  fun i ↦ if hi : (i : L) ∈ X then x ⟨i.1, hi⟩ else σ i

omit [Fintype S] [DecidableEq S] in
private lemma configurationEquiv_symm_glue {X Λ : Finset L} (h : X ⊆ Λ)
    (σ : Λ → S) (x : X → S) :
    (TauCeti.QuantumSpin.configurationEquiv h).symm
        (x, (TauCeti.QuantumSpin.configurationEquiv h σ).2) = glueConfig σ x := by
  ext i; by_cases hi : (i : L) ∈ X
  · simp [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ hi, glueConfig, hi]
  · simp [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hi, glueConfig, hi]

private lemma subsystemHaarTwirl_apply_of_nonempty [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) (σ τ : Λ → S) :
    subsystemHaarTwirl h O σ τ = if ∀ i : Λ, (i : L) ∈ X → σ i = τ i then
      (Fintype.card (X → S) : ℂ)⁻¹ * ∑ x : X → S, O (glueConfig σ x) (glueConfig τ x) else 0 := by
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  have hsub : (subsystemHaarTwirl h O).submatrix e.symm e.symm =
      kroneckerHaarTwirlLeft (O.submatrix e.symm e.symm) := by
    ext p q
    rw [submatrix_apply, subsystemHaarTwirl_def, kroneckerHaarTwirlLeft_def,
      integral_apply_eq (integrable_subsystemHaarTwirl_conj h O) (e.symm p) (e.symm q),
      integral_apply_eq (integrable_kroneckerLeft_conj (O.submatrix e.symm e.symm)) p q]
    congr 1; funext U
    have hconj : ((TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ).submatrix
          e.symm e.symm) =
        ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ)) *
          O.submatrix e.symm e.symm * ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ
            (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ))ᴴ := by
      rw [← submatrix_mul_equiv _ _ _ e.symm, ← submatrix_mul_equiv _ _ _ e.symm,
        ← conjTranspose_submatrix, TauCeti.QuantumSpin.submatrix_inclusion h,
        conjTranspose_kronecker, conjTranspose_one]
    exact congr_fun₂ hconj p q
  have hentry : subsystemHaarTwirl h O σ τ =
      kroneckerHaarTwirlLeft (O.submatrix e.symm e.symm) (e σ) (e τ) := by
    simpa [submatrix_apply, Equiv.symm_apply_apply] using congr_fun₂ hsub (e σ) (e τ)
  rw [hentry, kroneckerHaarTwirlLeft_eq_kronecker_partialTraceLeft]
  simp only [kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, partialTraceLeft_apply,
    submatrix_apply]
  simp_rw [show ∀ ρ x, e.symm (x, (e ρ).2) = glueConfig ρ x from configurationEquiv_symm_glue h]
  by_cases hagree : ∀ i : Λ, (i : L) ∈ X → σ i = τ i
  · have he1 : (e σ).1 = (e τ).1 := funext fun i ↦ by simp [e, hagree ⟨i.1, h i.2⟩ i.2]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hagree), he1, Matrix.one_apply_eq, mul_one]
  · have he1 : (e σ).1 ≠ (e τ).1 := fun heq ↦ hagree fun i hi ↦ by
      have := congr_fun heq ⟨i.1, hi⟩; simpa [e] using this
    rw [ite_eq_right_of_eq_false _ _ (eq_false hagree), Matrix.one_apply_ne he1, mul_zero, zero_mul]

private def sdiffComplementEquiv {X Λ : Finset L} (h : X ⊆ Λ) :
    ↥X ≃ {i : Λ // (i : L) ∉ Λ \ X} where
  toFun i := ⟨⟨i.1, h i.2⟩, fun hi ↦ (Finset.mem_sdiff.mp hi).2 i.2⟩
  invFun i := ⟨i.1.1, by have hmem := i.1.2; have hn := i.2; simp_all⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Subsystem Haar depolarization formula:** when `S` is nonempty, twirling `O` over `X ⊆ Λ`
equals the inclusion from `Λ \ X` of the normalized conditional expectation onto `Λ \ X`. -/
theorem subsystemHaarTwirl_eq_inclusion_expectation [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h O =
      TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset (s := Λ) (t := X))
        (TauCeti.QuantumSpin.expectation (Finset.sdiff_subset (s := Λ) (t := X)) O) := by
  let hs : Λ \ X ⊆ Λ := Finset.sdiff_subset
  let c := TauCeti.QuantumSpin.configurationEquiv (S := S) hs
  let eComp : (X → S) ≃ ({i : Λ // (i : L) ∉ Λ \ X} → S) :=
    Equiv.arrowCongr (sdiffComplementEquiv h) (Equiv.refl S)
  ext σ τ
  rw [subsystemHaarTwirl_apply_of_nonempty h, TauCeti.QuantumSpin.inclusion_apply,
    TauCeti.QuantumSpin.expectation_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.QuantumSpin.partialTrace_apply]
  have hagree : (∀ i : Λ, (i : L) ∈ X → σ i = τ i) ↔
      (∀ i : Λ, (i : L) ∉ Λ \ X → σ i = τ i) := forall_congr' fun i ↦ by simp [i.2]
  have hglue (ρ : Λ → S) (x : X → S) :
      glueConfig ρ x = c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs ρ, eComp x) := by
    ext i; by_cases hi : (i : L) ∈ X
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _
        fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi]
      simp [glueConfig, hi, eComp, sdiffComplementEquiv]
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _
        (Finset.mem_sdiff.mpr ⟨i.2, hi⟩)]; simp [glueConfig, hi]
  refine if_congr hagree ?_ rfl
  rw [Fintype.card_congr eComp]; congr 1; simp_rw [hglue]
  exact eComp.sum_comp fun ζ ↦ O (c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs σ, ζ))
    (c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs τ, ζ))

omit [DecidableEq S] in
private lemma commute_of_isEmpty_state (hS : IsEmpty S) (Λ : Finset L)
    (A B : Matrix (Λ → S) (Λ → S) ℂ) : Commute A B := by
  have hsub : Subsingleton (Λ → S) := ⟨fun f _ ↦ funext fun i ↦ isEmptyElim (f i)⟩
  ext σ τ
  simp only [Matrix.mul_apply, Fintype.sum_subsingleton _ σ, Subsingleton.elim τ σ, mul_comm]

/-- For every `O` and every observable `A` supported in `X ⊆ Λ`, `subsystemHaarTwirl h O`
commutes with `TauCeti.QuantumSpin.inclusion h A`. -/
theorem commute_subsystemHaarTwirl_inclusion {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) (A : Matrix (X → S) (X → S) ℂ) :
    Commute (subsystemHaarTwirl h O) (TauCeti.QuantumSpin.inclusion h A) := by
  rcases isEmpty_or_nonempty S with hS | _
  · exact commute_of_isEmpty_state hS Λ _ _
  · rw [subsystemHaarTwirl_eq_inclusion_expectation h O]
    exact TauCeti.QuantumSpin.commute_inclusion_inclusion
      (Finset.sdiff_subset (s := Λ) (t := X)) h disjoint_sdiff_self_left _ _

/-- Subsystem Haar twirling is idempotent. -/
@[simp] theorem subsystemHaarTwirl_idem {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl h (subsystemHaarTwirl h O) = subsystemHaarTwirl h O := by
  conv_lhs => rw [subsystemHaarTwirl_def]
  rw [show (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * subsystemHaarTwirl h O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ) =
      fun _ ↦ subsystemHaarTwirl h O from funext fun U ↦ by
    rw [← (commute_subsystemHaarTwirl_inclusion h O (U : Matrix (X → S) (X → S) ℂ)).eq,
      Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem (inclusion_mem_unitaryGroup h U), Matrix.mul_one],
    integral_const, probReal_univ, one_smul]

private def unionConfigEquiv {X Y : Finset L} (hd : Disjoint X Y) :
    (↥(X ∪ Y) → S) ≃ (X → S) × (Y → S) where
  toFun z := (fun i ↦ z ⟨i.1, Finset.mem_union_left Y i.2⟩,
    fun i ↦ z ⟨i.1, Finset.mem_union_right X i.2⟩)
  invFun p i := if hi : (i : L) ∈ X then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩
  left_inv z := by ext i; by_cases hi : (i : L) ∈ X <;> simp [hi]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [Finset.disjoint_right.mp hd i.2]

private lemma subsystemHaarTwirl_congr {X Y Λ : Finset L} (hXY : X = Y) (hX : X ⊆ Λ)
    (hY : Y ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl hX O = subsystemHaarTwirl hY O := by subst hXY; rfl

/-- Twirling over a disjoint union `X ∪ Y ⊆ Λ` factors as sequential twirling over `Y` followed
by `X`. -/
theorem subsystemHaarTwirl_union_eq {X Y Λ : Finset L} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (hd : Disjoint X Y) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    subsystemHaarTwirl (Finset.union_subset hX hY) O =
      subsystemHaarTwirl hX (subsystemHaarTwirl hY O) := by
  rcases isEmpty_or_nonempty S with hS | _
  · rcases Λ.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have hXe := Finset.subset_empty.mp hX; have hYe := Finset.subset_empty.mp hY
      rw [subsystemHaarTwirl_congr (by simp [hXe, hYe]) (Finset.union_subset hX hY)
          (Finset.empty_subset ∅), subsystemHaarTwirl_empty,
        subsystemHaarTwirl_congr hXe hX (Finset.empty_subset ∅), subsystemHaarTwirl_empty,
        subsystemHaarTwirl_congr hYe hY (Finset.empty_subset ∅), subsystemHaarTwirl_empty]
    · have : IsEmpty (Λ → S) := ⟨fun f ↦ isEmptyElim (f ⟨a, ha⟩)⟩; exact Subsingleton.elim _ _
  ext σ τ
  rw [subsystemHaarTwirl_apply_of_nonempty (Finset.union_subset hX hY),
    subsystemHaarTwirl_apply_of_nonempty hX]
  have hsubY (x : X → S) : (∀ i : Λ, (i : L) ∈ Y → glueConfig σ x i = glueConfig τ x i) ↔
      ∀ i : Λ, (i : L) ∈ Y → σ i = τ i :=
    forall_congr' fun i ↦ forall_congr' fun hiY ↦ by
      simp [glueConfig, Finset.disjoint_right.mp hd hiY]
  by_cases hXY : ∀ i : Λ, (i : L) ∈ X ∪ Y → σ i = τ i
  · have hX' : ∀ i : Λ, (i : L) ∈ X → σ i = τ i := fun i hi ↦ hXY i (Finset.mem_union_left Y hi)
    have hY' : ∀ i : Λ, (i : L) ∈ Y → σ i = τ i := fun i hi ↦ hXY i (Finset.mem_union_right X hi)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hXY), ite_eq_left_of_eq_true _ _ (eq_true hX')]
    simp_rw [subsystemHaarTwirl_apply_of_nonempty hY, hsubY,
      ite_eq_left_of_eq_true _ _ (eq_true hY'), ← Finset.mul_sum, ← mul_assoc]
    rw [show (Fintype.card (↥(X ∪ Y) → S) : ℂ) =
        (Fintype.card (X → S) : ℂ) * (Fintype.card (Y → S) : ℂ) by
      rw [Fintype.card_congr (unionConfigEquiv hd), Fintype.card_prod, Nat.cast_mul], mul_inv]
    congr 1
    have hglue (ρ : Λ → S) (z : ↥(X ∪ Y) → S) : glueConfig ρ z =
        glueConfig (glueConfig ρ (unionConfigEquiv hd z).1) (unionConfigEquiv hd z).2 := by
      ext i; by_cases hiY : (i : L) ∈ Y
      · simp [glueConfig, hiY, Finset.mem_union_right X hiY, unionConfigEquiv]
      · by_cases hiX : (i : L) ∈ X
        · simp [glueConfig, hiY, hiX, Finset.mem_union_left Y hiX, unionConfigEquiv]
        · simp [glueConfig, hiY, hiX]
    simp_rw [hglue σ, hglue τ]; rw [← Fintype.sum_prod_type']
    exact (unionConfigEquiv hd).sum_comp fun p : (X → S) × (Y → S) ↦
      O (glueConfig (glueConfig σ p.1) p.2) (glueConfig (glueConfig τ p.1) p.2)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hXY)]
    by_cases hX' : ∀ i : Λ, (i : L) ∈ X → σ i = τ i
    · have hnY : ¬ ∀ i : Λ, (i : L) ∈ Y → σ i = τ i := fun hY' ↦ hXY fun i hi ↦
        (Finset.mem_union.mp hi).elim (hX' i) (hY' i)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hX')]
      simp_rw [subsystemHaarTwirl_apply_of_nonempty hY, hsubY,
        ite_eq_right_of_eq_false _ _ (eq_false hnY), Finset.sum_const_zero, mul_zero]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hX')]

end SubsystemTwirl

/-! ### 4. Spectral operator-norm bounds and commutator estimates -/

section NormsAndCommutators

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

private lemma l2_opNorm_inclusion_eq_mul {𝕜 : Type*} [RCLike 𝕜] {X Λ : Finset L} (h : X ⊆ Λ)
    (A : Matrix (X → S) (X → S) 𝕜) :
    ‖TauCeti.QuantumSpin.inclusion h A‖ =
      ‖A‖ * ‖(1 : Matrix ({i : Λ // (i : L) ∉ X} → S) ({i : Λ // (i : L) ∉ X} → S) 𝕜)‖ := by
  rw [← l2_opNorm_submatrix_equiv _ (TauCeti.QuantumSpin.configurationEquiv h).symm
    (TauCeti.QuantumSpin.configurationEquiv h).symm,
    TauCeti.QuantumSpin.submatrix_inclusion, l2_opNorm_kronecker]

/-- Inclusion of local observables does not increase the `ℓ²` operator norm over `[RCLike 𝕜]`. -/
theorem l2_opNorm_inclusion_le {𝕜 : Type*} [RCLike 𝕜] {X Λ : Finset L} (h : X ⊆ Λ)
    (A : Matrix (X → S) (X → S) 𝕜) : ‖TauCeti.QuantumSpin.inclusion h A‖ ≤ ‖A‖ := by
  rw [l2_opNorm_inclusion_eq_mul]
  exact (mul_le_mul_of_nonneg_left l2_opNorm_one_le (norm_nonneg A)).trans_eq (mul_one _)

/-- When `S` is nonempty, inclusion preserves the `ℓ²` operator norm over `[RCLike 𝕜]`. -/
theorem l2_opNorm_inclusion {𝕜 : Type*} [RCLike 𝕜] [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ)
    (A : Matrix (X → S) (X → S) 𝕜) : ‖TauCeti.QuantumSpin.inclusion h A‖ = ‖A‖ := by
  rw [l2_opNorm_inclusion_eq_mul, l2_opNorm_one, mul_one]

/-- Subsystem Haar twirling is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_subsystemHaarTwirl_le {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) : ‖subsystemHaarTwirl h O‖ ≤ ‖O‖ := by
  rw [subsystemHaarTwirl_def]
  exact (MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun U ↦
    (l2_opNorm_unitary_conj ⟨_, inclusion_mem_unitaryGroup h U⟩ O).le)).trans_eq
    (by rw [probReal_univ, mul_one])

/-- **Approximate invariance implies closeness to the subsystem Haar twirl:** if `O` commutes
with every unitary supported in `X ⊆ Λ` up to error `δ`, then `‖O - subsystemHaarTwirl h O‖ ≤ δ`. -/
theorem l2_opNorm_sub_subsystemHaarTwirl_le {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) {δ : ℝ}
    (hcomm : ∀ U : Matrix.unitaryGroup (X → S) ℂ,
      ‖O * TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) -
        TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O‖ ≤ δ) :
    ‖O - subsystemHaarTwirl h O‖ ≤ δ := by
  rw [show O - subsystemHaarTwirl h O =
      (∫ _ : Matrix.unitaryGroup (X → S) ℂ, O ∂TauCeti.haarProb _) - subsystemHaarTwirl h O by
    rw [integral_const, probReal_univ, one_smul], subsystemHaarTwirl_def,
    ← integral_sub (integrable_const O) (integrable_subsystemHaarTwirl_conj h O)]
  refine (MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun U ↦ ?_))
    |>.trans_eq (by rw [probReal_univ, mul_one])
  let V : Matrix.unitaryGroup (Λ → S) ℂ := ⟨_, inclusion_mem_unitaryGroup h U⟩
  have hid : O - (V : Matrix (Λ → S) (Λ → S) ℂ) * O * (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ =
      (O * (V : Matrix (Λ → S) (Λ → S) ℂ) - (V : Matrix (Λ → S) (Λ → S) ℂ) * O) *
        (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ := by
    rw [sub_mul, Matrix.mul_assoc O, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem V.2,
      Matrix.mul_one]
  have hVs : (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ =
      ((star V : Matrix.unitaryGroup (Λ → S) ℂ) : Matrix (Λ → S) (Λ → S) ℂ) := rfl
  change ‖O - (V : Matrix (Λ → S) (Λ → S) ℂ) * O * (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ‖ ≤ δ
  rw [hid, hVs, l2_opNorm_mul_unitary]
  exact hcomm U

/-- **Commutator bound via subsystem Haar twirl (inclusion norm form):** for any `A` supported in
`X ⊆ Λ`, `‖[O, ι A]‖ ≤ 2 * ‖ι A‖ * ‖O - subsystemHaarTwirl h O‖`. -/
theorem commutator_inclusion_l2_opNorm_le_of_subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) (A : Matrix (X → S) (X → S) ℂ) :
    ‖O * TauCeti.QuantumSpin.inclusion h A - TauCeti.QuantumSpin.inclusion h A * O‖ ≤
      2 * ‖TauCeti.QuantumSpin.inclusion h A‖ * ‖O - subsystemHaarTwirl h O‖ := by
  let B := TauCeti.QuantumSpin.inclusion h A; let T := subsystemHaarTwirl h O
  have hcomm : T * B = B * T := (commute_subsystemHaarTwirl_inclusion h O A).eq
  rw [show O * B - B * O = (O - T) * B - B * (O - T) by rw [sub_mul, mul_sub, hcomm]; abel]
  exact ((norm_sub_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))).trans_eq
    (by ring)

/-- **Commutator bound via subsystem Haar twirl:** for any `A` supported in `X ⊆ Λ`,
`‖[O, ι A]‖ ≤ 2 * ‖A‖ * ‖O - subsystemHaarTwirl h O‖`. -/
theorem commutator_l2_opNorm_le_of_subsystemHaarTwirl {X Λ : Finset L} (h : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) (A : Matrix (X → S) (X → S) ℂ) :
    ‖O * TauCeti.QuantumSpin.inclusion h A - TauCeti.QuantumSpin.inclusion h A * O‖ ≤
      2 * ‖A‖ * ‖O - subsystemHaarTwirl h O‖ :=
  (commutator_inclusion_l2_opNorm_le_of_subsystemHaarTwirl h O A).trans
    (by gcongr; exact l2_opNorm_inclusion_le h A)

/-- **Single-site iterated twirl error accumulation:** if `O` commutes with every single-site
unitary supported on `{i}` (`i ∈ X`) up to error `δ i`, then
`‖O - subsystemHaarTwirl hX O‖ ≤ ∑ i ∈ X, δ i`. -/
theorem l2_opNorm_sub_subsystemHaarTwirl_le_sum_singleton {X Λ : Finset L} (hX : X ⊆ Λ)
    (O : Matrix (Λ → S) (Λ → S) ℂ) (δ : L → ℝ)
    (hcomm : ∀ i (hi : i ∈ X) (U : Matrix.unitaryGroup (({i} : Finset L) → S) ℂ),
      ‖O * TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr (hX hi))
            (U : Matrix (({i} : Finset L) → S) (({i} : Finset L) → S) ℂ) -
        TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr (hX hi))
            (U : Matrix (({i} : Finset L) → S) (({i} : Finset L) → S) ℂ) * O‖ ≤ δ i) :
    ‖O - subsystemHaarTwirl hX O‖ ≤ ∑ i ∈ X, δ i := by
  induction X using Finset.induction_on with
  | empty => rw [subsystemHaarTwirl_empty, sub_self, norm_zero, Finset.sum_empty]
  | @insert a s has ih =>
    have hs : s ⊆ Λ := (Finset.subset_insert a s).trans hX
    have ha : ({a} : Finset L) ⊆ Λ :=
      Finset.singleton_subset_iff.mpr (hX (Finset.mem_insert_self a s))
    have hsplit : subsystemHaarTwirl hX O = subsystemHaarTwirl hs (subsystemHaarTwirl ha O) := by
      rw [subsystemHaarTwirl_congr (by rw [Finset.insert_eq, Finset.union_comm]) hX
          (Finset.union_subset hs ha),
        subsystemHaarTwirl_union_eq hs ha (Finset.disjoint_singleton_right.mpr has)]
    have hstep1 := ih hs fun i hi U ↦ hcomm i (Finset.mem_insert_of_mem hi) U
    have hstep2 := l2_opNorm_sub_subsystemHaarTwirl_le ha O
      fun U ↦ hcomm a (Finset.mem_insert_self a s) U
    rw [show O - subsystemHaarTwirl hX O = (O - subsystemHaarTwirl hs O) +
        subsystemHaarTwirl hs (O - subsystemHaarTwirl ha O) by
      rw [hsplit, subsystemHaarTwirl_sub]; abel, Finset.sum_insert has, add_comm (δ a)]
    exact (norm_add_le _ _).trans (add_le_add hstep1
      ((l2_opNorm_subsystemHaarTwirl_le hs _).trans hstep2))

end NormsAndCommutators

end Matrix

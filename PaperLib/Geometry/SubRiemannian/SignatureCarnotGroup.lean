module

public import PaperLib.LinearAlgebra.TensorAlgebra.InnerProduct
public import PaperLib.LinearAlgebra.TensorAlgebra.ReeTheorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.Lie.Subgroup.Embedded

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signature Carnot Lie Group, Embedded Shuffle Subgroup, and Carnot Dilations

This module equips the unit group `(TruncatedTensor ℝ ι N)ˣ` of the $N$-truncated coordinate
tensor algebra with its smooth manifold and Lie group structure, promotes Ree's shuffle-relation
subgroup `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` to a closed embedded Lie subgroup with Lie
algebra `TruncatedTensor.freeNilpotentLie ℝ ι N` via Cartan's closed-subgroup theorem, and
develops Carnot dilations `TruncatedTensor.carnotDilate` and homogeneous level projections
`TruncatedTensor.levelPart`:

1. **Neumann inverse polynomial and smooth unit Lie group `(TruncatedTensor ℝ ι N)ˣ`**:
   defines `TruncatedTensor.invPoly`, characterizes invertibility by
   `TruncatedTensor.isUnit_iff_levelZero_ne_zero`, proves smoothness of `invPoly` on
   `{ X | X.levelZero ≠ 0 }` (`TruncatedTensor.contDiffOn_invPoly`) and the open topological
   embedding `TruncatedTensor.isOpenEmbedding_unitsVal`, and installs diamond-free `ChartedSpace`,
   `IsManifold`, and `LieGroup` instances on `(TruncatedTensor ℝ ι N)ˣ`.
2. **Embedded shuffle Lie subgroup and homeomorphisms**:
   proves `TruncatedTensor.isClosed_shuffleUnitsSubgroup` and applies Cartan's closed-subgroup
   theorem (`TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed`) to obtain
   `TruncatedTensor.isEmbeddedLieSubgroup_shuffleUnitsSubgroup`, establishes topological and
   multiplicative equivalences between `shuffleSubmonoid ℝ ι N`, `shuffleUnitsSubgroup ℝ ι N`,
   and `freeNilpotentLie ℝ ι N`, and characterizes `shuffleUnitsSubgroup ℝ ι N` via
   `IsNilpotent.exp` from `freeNilpotentLie ℝ ι N`.
3. **Lie-group exponential and Lie subalgebra identification**:
   computes `TauCeti.Lie.mulInvariantVectorField` and `TauCeti.Lie.mulInvariantExp` explicitly on
   `(TruncatedTensor ℝ ι N)ˣ` and proves that `TauCeti.Lie.lieSubalgebraOfSubgroup
   (shuffleUnitsSubgroup ℝ ι N)` corresponds exactly to `freeNilpotentLie ℝ ι N`.
4. **Carnot dilations and homogeneous level projections**:
   defines `TruncatedTensor.carnotDilate`, `TruncatedTensor.levelPart`, and
   `TruncatedTensor.carnotBoxGauge`, proving full algebra, exponential/logarithm, shuffle,
   Tucker-congruence, and Frobenius norm scaling APIs.

## Main declarations

- `TruncatedTensor.invPoly`, `TruncatedTensor.isUnit_iff_levelZero_ne_zero`,
  `TruncatedTensor.contDiffOn_invPoly`, `TruncatedTensor.isOpenEmbedding_unitsVal`,
  `TruncatedTensor.instChartedSpaceUnits`, `TruncatedTensor.instIsManifoldUnits`,
  `TruncatedTensor.instLieGroupUnits`.
- `TruncatedTensor.isClosed_shuffleUnitsSubgroup`,
  `TruncatedTensor.isEmbeddedLieSubgroup_shuffleUnitsSubgroup`,
  `TruncatedTensor.shuffleSubmonoidMulEquivShuffleUnitsSubgroup`,
  `TruncatedTensor.shuffleSubmonoidHomeomorphShuffleUnitsSubgroup`,
  `TruncatedTensor.freeNilpotentLieExpHomeomorph`,
  `TruncatedTensor.mem_shuffleUnitsSubgroup_iff_exp_mem_freeNilpotentLie`.
- `TruncatedTensor.mulInvariantVectorField_units_apply`,
  `TruncatedTensor.mulInvariantExp_units_smul_eq`,
  `TruncatedTensor.mulInvariantExp_units_eq_exp_of_mem_augIdeal`,
  `TruncatedTensor.mem_lieSubalgebraOfSubgroup_shuffleUnitsSubgroup_iff`.
- `TruncatedTensor.carnotDilate`, `TruncatedTensor.carnotDilateAlgHom`,
  `TruncatedTensor.carnotDilate_eq_tuckerCongr`, `TruncatedTensor.carnotDilate_exp`,
  `TruncatedTensor.carnotDilate_log`, `TruncatedTensor.carnotDilate_inclEuclideanCLM`,
  `TruncatedTensor.carnotDilate_hasShuffleRelations`, `TruncatedTensor.norm_carnotDilate_le`,
  `TruncatedTensor.levelPart`, `TruncatedTensor.carnotBoxGauge`.
-/

@[expose] public section

namespace TruncatedTensor

open scoped ContDiff InnerProductSpace Manifold Topology

/-! ### 1. Neumann inverse polynomial and smooth Lie group `(TruncatedTensor ℝ ι N)ˣ` -/

section InvPoly

variable {R ι : Type*} {N : ℕ}

/-- Explicit finite Neumann-series inverse polynomial on `TruncatedTensor R ι N` over a field `R`:
`invPoly X := (X.levelZero)⁻¹ • ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j`. -/
noncomputable def invPoly [Field R] (X : TruncatedTensor R ι N) : TruncatedTensor R ι N :=
  (X.levelZero)⁻¹ • ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j

/-- Definitional unfolding of `TruncatedTensor.invPoly X`. -/
lemma invPoly_def [Field R] (X : TruncatedTensor R ι N) :
    invPoly X = (X.levelZero)⁻¹ • ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j :=
  rfl

/-- `TruncatedTensor.invPoly 1 = 1` over any field `R`. -/
@[simp]
theorem invPoly_one [Field R] : invPoly (1 : TruncatedTensor R ι N) = 1 := by
  rw [invPoly_def, levelZero_one, inv_one, one_smul, one_smul, sub_self,
    Finset.sum_range_succ']
  simp

private lemma one_sub_mul_geom_sum {A : Type*} [Ring A] (Z : A) (n : ℕ) :
    (1 - Z) * ∑ j ∈ Finset.range n, Z ^ j = 1 - Z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ', sub_mul, one_mul]
    abel

private lemma geom_sum_mul_one_sub {A : Type*} [Ring A] (Z : A) (n : ℕ) :
    (∑ j ∈ Finset.range n, Z ^ j) * (1 - Z) = 1 - Z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ, mul_sub, mul_one]
    abel

private lemma one_sub_inv_smul_mem_augIdeal [Field R] {X : TruncatedTensor R ι N}
    (hX : X.levelZero ≠ 0) :
    1 - (X.levelZero)⁻¹ • X ∈ augIdeal R ι N := by
  rw [mem_augIdeal_iff, levelZero_sub, levelZero_one, levelZero_smul, smul_eq_mul,
    inv_mul_cancel₀ hX, sub_self]

/-- Right inverse identity `X * invPoly X = 1` whenever `X.levelZero ≠ 0`. -/
theorem mul_invPoly_eq_one [Field R] {X : TruncatedTensor R ι N} (hX : X.levelZero ≠ 0) :
    X * invPoly X = 1 := by
  set S : TruncatedTensor R ι N := ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j
  set Y : TruncatedTensor R ι N := (X.levelZero)⁻¹ • X
  have hpow : (1 - Y) ^ (N + 1) = 0 :=
    pow_succ_eq_zero_of_mem_augIdeal (one_sub_inv_smul_mem_augIdeal hX)
  have hY : Y = 1 - (1 - Y) := by abel
  calc
    X * invPoly X = X * ((X.levelZero)⁻¹ • S) := rfl
    _ = ((X.levelZero)⁻¹ • X) * S := by rw [Algebra.mul_smul_comm, smul_mul_assoc]
    _ = (1 - (1 - Y)) * S := by rw [← hY]
    _ = 1 - (1 - Y) ^ (N + 1) := one_sub_mul_geom_sum (1 - Y) (N + 1)
    _ = 1 := by rw [hpow, sub_zero]

/-- Left inverse identity `invPoly X * X = 1` whenever `X.levelZero ≠ 0`. -/
theorem invPoly_mul_eq_one [Field R] {X : TruncatedTensor R ι N} (hX : X.levelZero ≠ 0) :
    invPoly X * X = 1 := by
  set S : TruncatedTensor R ι N := ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j
  set Y : TruncatedTensor R ι N := (X.levelZero)⁻¹ • X
  have hpow : (1 - Y) ^ (N + 1) = 0 :=
    pow_succ_eq_zero_of_mem_augIdeal (one_sub_inv_smul_mem_augIdeal hX)
  have hY : Y = 1 - (1 - Y) := by abel
  calc
    invPoly X * X = ((X.levelZero)⁻¹ • S) * X := rfl
    _ = S * ((X.levelZero)⁻¹ • X) := by rw [smul_mul_assoc, Algebra.mul_smul_comm]
    _ = S * (1 - (1 - Y)) := by rw [← hY]
    _ = 1 - (1 - Y) ^ (N + 1) := geom_sum_mul_one_sub (1 - Y) (N + 1)
    _ = 1 := by rw [hpow, sub_zero]

/-- Over a field `R`, a truncated tensor `X : TruncatedTensor R ι N` is a multiplicative unit if
and only if its level-`0` scalar coordinate `X.levelZero` is nonzero. -/
theorem isUnit_iff_levelZero_ne_zero [Field R] {X : TruncatedTensor R ι N} :
    IsUnit X ↔ X.levelZero ≠ 0 := by
  constructor
  · intro hX
    exact (hX.map (levelZeroRingHom : TruncatedTensor R ι N →+* R)).ne_zero
  · intro hX
    exact ⟨⟨X, invPoly X, mul_invPoly_eq_one hX, invPoly_mul_eq_one hX⟩, rfl⟩

/-- The underlying truncated tensor of the multiplicative inverse `u⁻¹` of any unit
`u : (TruncatedTensor R ι N)ˣ` equals `TruncatedTensor.invPoly (u : TruncatedTensor R ι N)`. -/
@[simp]
theorem val_inv_eq_invPoly [Field R] (u : (TruncatedTensor R ι N)ˣ) :
    ((u⁻¹ : (TruncatedTensor R ι N)ˣ) : TruncatedTensor R ι N) =
      invPoly (u : TruncatedTensor R ι N) := by
  have hu : (u : TruncatedTensor R ι N).levelZero ≠ 0 :=
    isUnit_iff_levelZero_ne_zero.mp u.isUnit
  calc
    ((u⁻¹ : (TruncatedTensor R ι N)ˣ) : TruncatedTensor R ι N)
        = ((u⁻¹ : (TruncatedTensor R ι N)ˣ) : TruncatedTensor R ι N) *
            ((u : TruncatedTensor R ι N) * invPoly (u : TruncatedTensor R ι N)) := by
          rw [mul_invPoly_eq_one hu, mul_one]
    _ = (((u⁻¹ * u : (TruncatedTensor R ι N)ˣ) : TruncatedTensor R ι N)) *
          invPoly (u : TruncatedTensor R ι N) := by
          rw [← mul_assoc, Units.val_mul]
    _ = invPoly (u : TruncatedTensor R ι N) := by simp

end InvPoly

section SmoothUnitsAndLieGroup

/-- Scalar augmentation `X ↦ X.levelZero` bundled as a continuous linear functional on
`TruncatedTensor ℝ ι N`. -/
noncomputable def levelZeroCLM (ι : Type*) [Fintype ι] (N : ℕ) :
    TruncatedTensor ℝ ι N →L[ℝ] ℝ :=
  (levelZeroAlgHom.toLinearMap).mkContinuous 1 fun X ↦ by
    simpa [levelZero_def, one_mul] using abs_coeff_le_norm X ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0

/-- Definitional unfolding of `TruncatedTensor.levelZeroCLM ι N`. -/
lemma levelZeroCLM_def (ι : Type*) [Fintype ι] (N : ℕ) :
    levelZeroCLM ι N =
      (levelZeroAlgHom.toLinearMap).mkContinuous 1 fun X ↦ by
        simpa [levelZero_def, one_mul] using
          abs_coeff_le_norm X ⟨0, Nat.zero_lt_succ N⟩ Fin.elim0 := rfl

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Evaluating `TruncatedTensor.levelZeroCLM ι N` at `X` yields `X.levelZero`. -/
@[simp, grind =]
lemma levelZeroCLM_apply (X : TruncatedTensor ℝ ι N) :
    levelZeroCLM ι N X = X.levelZero := rfl

private lemma contDiff_levelZero :
    ContDiff ℝ ⊤ (fun X : TruncatedTensor ℝ ι N ↦ X.levelZero) :=
  (levelZeroCLM ι N).contDiff

/-- The finite Neumann inverse polynomial `TruncatedTensor.invPoly` is real-analytic
(`ContDiff ℝ ⊤`) on the open locus `{ X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 }`. -/
theorem contDiffOn_invPoly :
    ContDiffOn ℝ ⊤ (invPoly : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } := by
  have hinv0 : ContDiffOn ℝ ⊤ (fun X : TruncatedTensor ℝ ι N ↦ (X.levelZero)⁻¹)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } :=
    contDiff_levelZero.contDiffOn.inv fun _ hX ↦ hX
  have hY : ContDiffOn ℝ ⊤ (fun X : TruncatedTensor ℝ ι N ↦ (X.levelZero)⁻¹ • X)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } :=
    hinv0.smul contDiff_id.contDiffOn
  have hZ : ContDiffOn ℝ ⊤ (fun X : TruncatedTensor ℝ ι N ↦ 1 - (X.levelZero)⁻¹ • X)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } :=
    contDiffOn_const.sub hY
  have hpow : ∀ j : ℕ, ContDiffOn ℝ ⊤
      (fun X : TruncatedTensor ℝ ι N ↦ (1 - (X.levelZero)⁻¹ • X) ^ j)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero]
      exact contDiffOn_const
    | succ j ih =>
      simp_rw [pow_succ]
      exact contDiff_mul.comp_contDiffOn (ih.prodMk hZ)
  have hsum : ContDiffOn ℝ ⊤
      (fun X : TruncatedTensor ℝ ι N ↦
        ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j)
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } :=
    ContDiffOn.sum fun j _ ↦ hpow j
  change ContDiffOn ℝ ⊤
    (fun X : TruncatedTensor ℝ ι N ↦
      (X.levelZero)⁻¹ • ∑ j ∈ Finset.range (N + 1), (1 - (X.levelZero)⁻¹ • X) ^ j)
    { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 }
  exact hinv0.smul hsum

/-- `TruncatedTensor.invPoly` is continuous on `{ X : TruncatedTensor ℝ ι N | IsUnit X }`. -/
theorem continuousOn_invPoly :
    ContinuousOn (invPoly : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N)
      { X : TruncatedTensor ℝ ι N | IsUnit X } := by
  have hset : { X : TruncatedTensor ℝ ι N | IsUnit X } =
      { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } := by
    ext X
    exact isUnit_iff_levelZero_ne_zero
  rw [hset]
  exact contDiffOn_invPoly.continuousOn

/-- The locus `{ X : TruncatedTensor ℝ ι N | IsUnit X }` of multiplicative units is open in
`TruncatedTensor ℝ ι N`. -/
theorem isOpen_isUnit : IsOpen { X : TruncatedTensor ℝ ι N | IsUnit X } := by
  have hset : { X : TruncatedTensor ℝ ι N | IsUnit X } =
      (fun X : TruncatedTensor ℝ ι N ↦ X.levelZero) ⁻¹' {0}ᶜ := by
    ext X
    simp [isUnit_iff_levelZero_ne_zero]
  rw [hset]
  exact isOpen_compl_singleton.preimage continuous_levelZero

private lemma range_unitsVal {ι : Type*} {N : ℕ} :
    Set.range (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) =
      { X : TruncatedTensor ℝ ι N | IsUnit X } := by
  ext X
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.isUnit, fun ⟨u, hu⟩ ↦ ⟨u, hu⟩⟩

/-- The canonical coercion `Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N` is an
open topological embedding. -/
theorem isOpenEmbedding_unitsVal :
    Topology.IsOpenEmbedding (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) where
  toIsEmbedding := Units.isEmbedding_val_mk' continuousOn_invPoly
    fun u ↦ (val_inv_eq_invPoly u).symm
  isOpen_range := by
    rw [range_unitsVal]
    exact isOpen_isUnit

/-- Charted-space structure on `(TruncatedTensor ℝ ι N)ˣ` induced by the open embedding
`Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N`. -/
noncomputable instance instChartedSpaceUnits :
    ChartedSpace (TruncatedTensor ℝ ι N) (TruncatedTensor ℝ ι N)ˣ :=
  isOpenEmbedding_unitsVal.singletonChartedSpace

/-- Smooth manifold structure of regularity `n` on `(TruncatedTensor ℝ ι N)ˣ` over
`𝓘(ℝ, TruncatedTensor ℝ ι N)`. -/
instance instIsManifoldUnits {n : ℕ∞ω} :
    IsManifold 𝓘(ℝ, TruncatedTensor ℝ ι N) n (TruncatedTensor ℝ ι N)ˣ :=
  isOpenEmbedding_unitsVal.isManifold_singleton

/-- The unit embedding `Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N` is `C^n`
for every `n : ℕ∞ω`. -/
theorem contMDiff_unitsVal {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, TruncatedTensor ℝ ι N) 𝓘(ℝ, TruncatedTensor ℝ ι N) n
      (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_unitsVal

/-- Real Lie group structure on `(TruncatedTensor ℝ ι N)ˣ` modeled on
`𝓘(ℝ, TruncatedTensor ℝ ι N)`. -/
instance instLieGroupUnits {n : ℕ∞ω} :
    LieGroup 𝓘(ℝ, TruncatedTensor ℝ ι N) n (TruncatedTensor ℝ ι N)ˣ where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_unitsVal
    have hcomp :
        (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) ∘
            (fun p : (TruncatedTensor ℝ ι N)ˣ × (TruncatedTensor ℝ ι N)ˣ ↦ p.1 * p.2) =
          (fun p : TruncatedTensor ℝ ι N × TruncatedTensor ℝ ι N ↦ p.1 * p.2) ∘
            (fun p : (TruncatedTensor ℝ ι N)ˣ × (TruncatedTensor ℝ ι N)ˣ ↦
              ((p.1 : TruncatedTensor ℝ ι N), (p.2 : TruncatedTensor ℝ ι N))) := by
      ext p j w
      simp
    rw [hcomp]
    have hpair :
        ContMDiff (𝓘(ℝ, TruncatedTensor ℝ ι N).prod 𝓘(ℝ, TruncatedTensor ℝ ι N))
          𝓘(ℝ, TruncatedTensor ℝ ι N × TruncatedTensor ℝ ι N) n
          (fun p : (TruncatedTensor ℝ ι N)ˣ × (TruncatedTensor ℝ ι N)ˣ ↦
            ((p.1 : TruncatedTensor ℝ ι N), (p.2 : TruncatedTensor ℝ ι N))) :=
      (contMDiff_unitsVal.comp contMDiff_fst).prodMk_space
        (contMDiff_unitsVal.comp contMDiff_snd)
    refine ContMDiff.comp ?_ hpair
    rw [contMDiff_iff_contDiff]
    exact contDiff_mul.of_le le_top
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_unitsVal
    have hcomp :
        (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) ∘
            (fun u : (TruncatedTensor ℝ ι N)ˣ ↦ u⁻¹) =
          invPoly ∘ (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) := by
      ext u j w
      simp
    rw [hcomp]
    intro u
    have hu : (u : TruncatedTensor ℝ ι N).levelZero ≠ 0 :=
      isUnit_iff_levelZero_ne_zero.mp u.isUnit
    have hopen : IsOpen { X : TruncatedTensor ℝ ι N | X.levelZero ≠ 0 } :=
      isOpen_compl_singleton.preimage continuous_levelZero
    have hdiff : ContDiffAt ℝ n (invPoly : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N)
        (u : TruncatedTensor ℝ ι N) :=
      ((contDiffOn_invPoly.contDiffAt (hopen.mem_nhds hu)).of_le le_top)
    exact hdiff.contMDiffAt.comp u (contMDiff_unitsVal u)

end SmoothUnitsAndLieGroup

/-! ### 2. Embedded shuffle Lie subgroup and homeomorphisms -/

section EmbeddedShuffleSubgroup

section AlgebraicEquivs

variable {ι : Type*} {N : ℕ}

/-- Multiplicative isomorphism identifying `shuffleSubmonoid ℝ ι N` with
`shuffleUnitsSubgroup ℝ ι N`. -/
def shuffleSubmonoidMulEquivShuffleUnitsSubgroup (ι : Type*) (N : ℕ) :
    shuffleSubmonoid ℝ ι N ≃* shuffleUnitsSubgroup ℝ ι N where
  toFun S := S.2.toShuffleUnits
  invFun u := ⟨(u.1 : TruncatedTensor ℝ ι N), u.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

/-- Definitional unfolding of `TruncatedTensor.shuffleSubmonoidMulEquivShuffleUnitsSubgroup`. -/
lemma shuffleSubmonoidMulEquivShuffleUnitsSubgroup_def (ι : Type*) (N : ℕ) :
    shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N =
      { toFun := fun S ↦ S.2.toShuffleUnits
        invFun := fun u ↦ ⟨(u.1 : TruncatedTensor ℝ ι N), u.2⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Units.ext rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Units.ext rfl) } := rfl

/-- Underlying truncated tensor of `shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N S` is `S`. -/
@[simp, grind =]
lemma shuffleSubmonoidMulEquivShuffleUnitsSubgroup_apply_coe (S : shuffleSubmonoid ℝ ι N) :
    ((shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N S : (TruncatedTensor ℝ ι N)ˣ) :
      TruncatedTensor ℝ ι N) = (S : TruncatedTensor ℝ ι N) :=
  rfl

/-- Underlying truncated tensor of `(shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N).symm u` is
`(u : TruncatedTensor ℝ ι N)`. -/
@[simp, grind =]
lemma shuffleSubmonoidMulEquivShuffleUnitsSubgroup_symm_apply_coe
    (u : shuffleUnitsSubgroup ℝ ι N) :
    ((shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N).symm u : TruncatedTensor ℝ ι N) =
      ((u : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N) :=
  rfl

/-- Membership in `shuffleUnitsSubgroup ℝ ι N` characterized by exponentiation from
`freeNilpotentLie ℝ ι N`. -/
theorem mem_shuffleUnitsSubgroup_iff_exp_mem_freeNilpotentLie [Finite ι]
    {u : (TruncatedTensor ℝ ι N)ˣ} :
    u ∈ shuffleUnitsSubgroup ℝ ι N ↔
      ∃ X ∈ freeNilpotentLie ℝ ι N,
        (u : TruncatedTensor ℝ ι N) = IsNilpotent.exp X := by
  constructor
  · intro hu
    refine ⟨IsNilpotent.log (u : TruncatedTensor ℝ ι N),
      log_mem_freeNilpotentLie_of_mem_shuffleUnitsSubgroup hu, ?_⟩
    exact (exp_log_of_levelZero_eq_one hu.1).symm
  · rintro ⟨X, hX, hval⟩
    rw [mem_shuffleUnitsSubgroup_iff, hval]
    exact hasShuffleRelations_exp_of_mem_freeNilpotentLie hX

end AlgebraicEquivs

section TopologicalEquivs

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Ree's shuffle-relation subgroup `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` is closed in
`(TruncatedTensor ℝ ι N)ˣ`. -/
theorem isClosed_shuffleUnitsSubgroup :
    IsClosed (shuffleUnitsSubgroup ℝ ι N : Set (TruncatedTensor ℝ ι N)ˣ) := by
  have hset : (shuffleUnitsSubgroup ℝ ι N : Set (TruncatedTensor ℝ ι N)ˣ) =
      Units.val ⁻¹' { S : TruncatedTensor ℝ ι N | S.HasShuffleRelations } := by
    ext u
    simp
  rw [hset]
  exact isClosed_hasShuffleRelations.preimage Units.continuous_val

/-- By Cartan's closed-subgroup theorem (`TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed`),
`TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` is an embedded Lie subgroup of
`(TruncatedTensor ℝ ι N)ˣ`. -/
theorem isEmbeddedLieSubgroup_shuffleUnitsSubgroup :
    TauCeti.Lie.IsEmbeddedLieSubgroup (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
      (shuffleUnitsSubgroup ℝ ι N) :=
  TauCeti.Lie.isEmbeddedLieSubgroup_of_isClosed isClosed_shuffleUnitsSubgroup

/-- Embedded-Lie-subgroup data for `TruncatedTensor.shuffleUnitsSubgroup ℝ ι N` modeled on its
Lie algebra `TauCeti.Lie.lieSubalgebraOfSubgroup`. -/
theorem nonempty_embeddedLieSubgroupData_shuffleUnitsSubgroup :
    Nonempty
      (TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, TruncatedTensor ℝ ι N)
        (shuffleUnitsSubgroup ℝ ι N)
        (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
          (shuffleUnitsSubgroup ℝ ι N)).toSubmodule) :=
  TauCeti.Lie.nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    isClosed_shuffleUnitsSubgroup

/-- The inclusion `shuffleSubmonoid ℝ ι N → TruncatedTensor ℝ ι N` is a closed embedding. -/
theorem isClosedEmbedding_shuffleSubmonoidVal :
    Topology.IsClosedEmbedding (Subtype.val : shuffleSubmonoid ℝ ι N → TruncatedTensor ℝ ι N) :=
  ⟨Topology.IsEmbedding.subtypeVal, by
    rw [Subtype.range_coe_subtype]
    exact isClosed_hasShuffleRelations⟩

/-- The inclusion `shuffleUnitsSubgroup ℝ ι N → (TruncatedTensor ℝ ι N)ˣ` is a closed embedding. -/
theorem isClosedEmbedding_shuffleUnitsSubgroupVal :
    Topology.IsClosedEmbedding
      (Subtype.val : shuffleUnitsSubgroup ℝ ι N → (TruncatedTensor ℝ ι N)ˣ) :=
  ⟨Topology.IsEmbedding.subtypeVal, by
    rw [Subtype.range_coe_subtype]
    exact isClosed_shuffleUnitsSubgroup⟩

end TopologicalEquivs

/-- Homeomorphism between `shuffleSubmonoid ℝ ι N` and `shuffleUnitsSubgroup ℝ ι N`. -/
def shuffleSubmonoidHomeomorphShuffleUnitsSubgroup (ι : Type*) [Fintype ι] (N : ℕ) :
    shuffleSubmonoid ℝ ι N ≃ₜ shuffleUnitsSubgroup ℝ ι N where
  toEquiv := (shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N).toEquiv
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [isOpenEmbedding_unitsVal.isEmbedding.continuous_iff]
    exact continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Units.continuous_val.comp continuous_subtype_val

/-- Definitional unfolding of `shuffleSubmonoidHomeomorphShuffleUnitsSubgroup`. -/
lemma shuffleSubmonoidHomeomorphShuffleUnitsSubgroup_def (ι : Type*) [Fintype ι] (N : ℕ) :
    shuffleSubmonoidHomeomorphShuffleUnitsSubgroup ι N =
      { toEquiv := (shuffleSubmonoidMulEquivShuffleUnitsSubgroup ι N).toEquiv
        continuous_toFun := (shuffleSubmonoidHomeomorphShuffleUnitsSubgroup ι N).continuous_toFun
        continuous_invFun :=
          (shuffleSubmonoidHomeomorphShuffleUnitsSubgroup ι N).continuous_invFun } := rfl

/-- Evaluating `shuffleSubmonoidHomeomorphShuffleUnitsSubgroup` recovers `toShuffleUnits`. -/
@[simp, grind =]
lemma shuffleSubmonoidHomeomorphShuffleUnitsSubgroup_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (S : shuffleSubmonoid ℝ ι N) :
    shuffleSubmonoidHomeomorphShuffleUnitsSubgroup ι N S = S.2.toShuffleUnits := rfl

/-- Evaluating `(shuffleSubmonoidHomeomorphShuffleUnitsSubgroup).symm` recovers the ambient
`shuffleSubmonoid` element. -/
@[simp, grind =]
lemma shuffleSubmonoidHomeomorphShuffleUnitsSubgroup_symm_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (u : shuffleUnitsSubgroup ℝ ι N) :
    (shuffleSubmonoidHomeomorphShuffleUnitsSubgroup ι N).symm u =
      ⟨(u.1 : TruncatedTensor ℝ ι N), u.2⟩ := rfl

/-- Ree's exponential/logarithm bijection upgraded to a homeomorphism
`freeNilpotentLie ℝ ι N ≃ₜ shuffleUnitsSubgroup ℝ ι N`. -/
noncomputable def freeNilpotentLieExpHomeomorph (ι : Type*) [Fintype ι] (N : ℕ) :
    freeNilpotentLie ℝ ι N ≃ₜ shuffleUnitsSubgroup ℝ ι N where
  toEquiv := freeNilpotentLieExpEquiv ℝ ι N
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [isOpenEmbedding_unitsVal.isEmbedding.continuous_iff]
    change Continuous fun X : freeNilpotentLie ℝ ι N ↦
      IsNilpotent.exp (X : TruncatedTensor ℝ ι N)
    have hfun :
        (fun X : freeNilpotentLie ℝ ι N ↦ IsNilpotent.exp (X : TruncatedTensor ℝ ι N)) =
          expPoly ∘ Subtype.val := by
      ext X j w
      rw [Function.comp_apply,
        expPoly_eq_exp_of_mem_augIdeal (mem_augIdeal_of_mem_freeNilpotentLie X.2)]
    rw [hfun]
    exact continuous_expPoly.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun u : shuffleUnitsSubgroup ℝ ι N ↦
      IsNilpotent.log ((u : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)
    have hfun :
        (fun u : shuffleUnitsSubgroup ℝ ι N ↦
          IsNilpotent.log ((u : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)) =
          logPoly ∘ (fun u : shuffleUnitsSubgroup ℝ ι N ↦
            ((u : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N)) := by
      ext u j w
      rw [Function.comp_apply, logPoly_eq_log_of_levelZero_eq_one u.2.1]
    rw [hfun]
    exact continuous_logPoly.comp (Units.continuous_val.comp continuous_subtype_val)

/-- Evaluating `freeNilpotentLieExpHomeomorph` yields `freeNilpotentLieExpEquiv`. -/
@[simp, grind =]
lemma freeNilpotentLieExpHomeomorph_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (X : freeNilpotentLie ℝ ι N) :
    freeNilpotentLieExpHomeomorph ι N X = freeNilpotentLieExpEquiv ℝ ι N X := rfl

/-- Evaluating `(freeNilpotentLieExpHomeomorph).symm` yields `(freeNilpotentLieExpEquiv).symm`. -/
@[simp, grind =]
lemma freeNilpotentLieExpHomeomorph_symm_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (u : shuffleUnitsSubgroup ℝ ι N) :
    (freeNilpotentLieExpHomeomorph ι N).symm u = (freeNilpotentLieExpEquiv ℝ ι N).symm u := rfl

end EmbeddedShuffleSubgroup

/-! ### 3. Lie-group exponential and Lie subalgebra identification -/

section LieSubalgebraIdentification

open Manifold
open scoped LieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] {N : ℕ}

private lemma extChartAt_units_eq (g x : (TruncatedTensor ℝ ι N)ˣ) :
    extChartAt 𝓘(ℝ, TruncatedTensor ℝ ι N) g x = (x : TruncatedTensor ℝ ι N) := by
  rw [extChartAt_coe, Function.comp_apply, modelWithCornersSelf_coe, id_eq]
  exact congrFun
    (Topology.IsOpenEmbedding.singletonChartedSpace_chartAt_eq
      (isOpenEmbedding_unitsVal (ι := ι) (N := N))) x

private lemma extChartAt_units_symm_mem_val (g : (TruncatedTensor ℝ ι N)ˣ)
    {X : TruncatedTensor ℝ ι N} (hX : IsUnit X) :
    (((extChartAt 𝓘(ℝ, TruncatedTensor ℝ ι N) g).symm X : (TruncatedTensor ℝ ι N)ˣ) :
      TruncatedTensor ℝ ι N) = X := by
  have hmem : X ∈ Set.range (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) :=
    range_unitsVal ▸ hX
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm,
    Function.comp_apply, id_eq]
  exact (isOpenEmbedding_unitsVal (ι := ι) (N := N)).toOpenPartialHomeomorph_right_inv Units.val
    hmem

/-- Left-invariant vector field of `v : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N)
(TruncatedTensor ℝ ι N)ˣ` at `g` equals `(g : TruncatedTensor ℝ ι N) * v`. -/
theorem mulInvariantVectorField_units_apply
    (v : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N) (TruncatedTensor ℝ ι N)ˣ)
    (g : (TruncatedTensor ℝ ι N)ˣ) :
    (show TruncatedTensor ℝ ι N from
      mulInvariantVectorField (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ) v g) =
      (g : TruncatedTensor ℝ ι N) * (show TruncatedTensor ℝ ι N from v) := by
  have hnhds : Set.range (Units.val : (TruncatedTensor ℝ ι N)ˣ → TruncatedTensor ℝ ι N) ∈
      𝓝 ((1 : TruncatedTensor ℝ ι N)) := by
    rw [range_unitsVal]
    exact isOpen_isUnit.mem_nhds isUnit_one
  have heq :
      writtenInExtChartAt 𝓘(ℝ, TruncatedTensor ℝ ι N) 𝓘(ℝ, TruncatedTensor ℝ ι N)
          (1 : (TruncatedTensor ℝ ι N)ˣ) (fun x : (TruncatedTensor ℝ ι N)ˣ ↦ g * x) =ᶠ[
          𝓝 (1 : TruncatedTensor ℝ ι N)]
        (leftMulCLM (g : TruncatedTensor ℝ ι N)) := by
    filter_upwards [hnhds] with X hX
    have hXu : IsUnit X := by rwa [range_unitsVal] at hX
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_units_eq, Units.val_mul,
      extChartAt_units_symm_mem_val 1 hXu, leftMulCLM_apply]
  have hcont : ContinuousAt (fun x : (TruncatedTensor ℝ ι N)ˣ ↦ g * x) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, TruncatedTensor ℝ ι N)) (n := ∞)
      (a := g)).continuous.continuousAt
  have hbase : extChartAt 𝓘(ℝ, TruncatedTensor ℝ ι N) (1 : (TruncatedTensor ℝ ι N)ˣ) 1 =
      (1 : TruncatedTensor ℝ ι N) :=
    extChartAt_units_eq 1 1
  have hf : HasFDerivAt
      (writtenInExtChartAt 𝓘(ℝ, TruncatedTensor ℝ ι N) 𝓘(ℝ, TruncatedTensor ℝ ι N)
        (1 : (TruncatedTensor ℝ ι N)ˣ) (fun x : (TruncatedTensor ℝ ι N)ˣ ↦ g * x))
      (leftMulCLM (g : TruncatedTensor ℝ ι N)) (1 : TruncatedTensor ℝ ι N) :=
    ((leftMulCLM (g : TruncatedTensor ℝ ι N)).hasFDerivAt
      (x := (1 : TruncatedTensor ℝ ι N))).congr_of_eventuallyEq heq
  have hmf : HasMFDerivAt 𝓘(ℝ, TruncatedTensor ℝ ι N) 𝓘(ℝ, TruncatedTensor ℝ ι N)
      (fun x : (TruncatedTensor ℝ ι N)ˣ ↦ g * x) 1
      (show TangentSpace 𝓘(ℝ, TruncatedTensor ℝ ι N) (1 : (TruncatedTensor ℝ ι N)ˣ) →L[ℝ]
        TangentSpace 𝓘(ℝ, TruncatedTensor ℝ ι N) (g * 1) from
        leftMulCLM (g : TruncatedTensor ℝ ι N)) :=
    ⟨hcont, by rw [hbase]; exact hf.hasFDerivWithinAt⟩
  exact congrArg (fun L ↦ L v) hmf.mfderiv

private lemma hasDerivAt_exp_smul_augIdeal {X : TruncatedTensor ℝ ι N} (hX : X ∈ augIdeal ℝ ι N)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ IsNilpotent.exp (s • X)) (IsNilpotent.exp (t • X) * X) t := by
  have hfun : (fun s : ℝ ↦ IsNilpotent.exp (s • X)) =
      fun s : ℝ ↦ ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ • (s ^ j • X ^ j) := by
    funext s
    rw [← expPoly_eq_exp_of_mem_augIdeal (smul_mem_truncTailIdeal s hX), expPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_pow]
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      HasDerivAt (fun s : ℝ ↦ (j.factorial : ℝ)⁻¹ • (s ^ j • X ^ j))
        ((j.factorial : ℝ)⁻¹ • (((j : ℝ) * t ^ (j - 1)) • X ^ j)) t := fun j _ ↦
    HasDerivAt.const_smul ((j.factorial : ℝ)⁻¹) ((hasDerivAt_pow j t).smul_const (X ^ j))
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ • (s ^ j • X ^ j))
      (∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ • (((j : ℝ) * t ^ (j - 1)) • X ^ j)) t :=
    HasDerivAt.fun_sum hterm
  have hderiv_eq :
      ∑ j ∈ Finset.range (N + 1), (j.factorial : ℝ)⁻¹ • (((j : ℝ) * t ^ (j - 1)) • X ^ j) =
        IsNilpotent.exp (t • X) * X := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_smul, smul_zero, add_zero]
    have hshift :
        (∑ m ∈ Finset.range N, ((m + 1).factorial : ℝ)⁻¹ •
            ((((m + 1 : ℕ) : ℝ) * t ^ ((m + 1) - 1)) • X ^ (m + 1))) =
          (∑ m ∈ Finset.range N, (m.factorial : ℝ)⁻¹ • (t ^ m • X ^ m)) * X := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv,
        smul_smul, smul_smul, smul_mul_assoc, pow_succ]
      congr 1
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hshift]
    have hexp : IsNilpotent.exp (t • X) * X =
        (∑ m ∈ Finset.range (N + 1), (m.factorial : ℝ)⁻¹ • (t ^ m • X ^ m)) * X :=
      congrArg (· * X) (congrFun hfun t)
    rw [hexp, Finset.sum_range_succ, add_mul, smul_mul_assoc, smul_mul_assoc, ← pow_succ,
      pow_succ_eq_zero_of_mem_augIdeal hX, smul_zero, smul_zero, add_zero]
  rwa [hderiv_eq] at hsum

private noncomputable def unitsExpCurve (X : TruncatedTensor ℝ ι N) (t : ℝ) :
    (TruncatedTensor ℝ ι N)ˣ :=
  let c := X.levelZero
  let Y := X - c • (1 : TruncatedTensor ℝ ι N)
  { val := Real.exp (t * c) • IsNilpotent.exp (t • Y)
    inv := Real.exp (-(t * c)) • IsNilpotent.exp (-(t • Y))
    val_inv := by
      have hY0 : Y ∈ augIdeal ℝ ι N := by simp [Y, c]
      have hY : t • Y ∈ augIdeal ℝ ι N := smul_mem_truncTailIdeal t hY0
      rw [smul_mul_smul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
        exp_mul_exp_neg hY]
    inv_val := by
      have hY0 : Y ∈ augIdeal ℝ ι N := by simp [Y, c]
      have hY : t • Y ∈ augIdeal ℝ ι N := smul_mem_truncTailIdeal t hY0
      rw [smul_mul_smul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
        exp_neg_mul_exp hY] }

private lemma hasDerivAt_unitsExpCurve_val (X : TruncatedTensor ℝ ι N) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (unitsExpCurve X s : TruncatedTensor ℝ ι N))
      ((unitsExpCurve X t : TruncatedTensor ℝ ι N) * X) t := by
  let c := X.levelZero
  let Y := X - c • (1 : TruncatedTensor ℝ ι N)
  have hY : Y ∈ augIdeal ℝ ι N := by simp [Y, c]
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * c)) (Real.exp (t * c) * c) t := by
    simpa using ((hasDerivAt_id t).mul_const c).exp
  have h2 : HasDerivAt (fun s : ℝ ↦ IsNilpotent.exp (s • Y)) (IsNilpotent.exp (t • Y) * Y) t :=
    hasDerivAt_exp_smul_augIdeal hY t
  have hprod := h1.smul h2
  have heq :
      Real.exp (t * c) • (IsNilpotent.exp (t • Y) * Y) +
          (Real.exp (t * c) * c) • IsNilpotent.exp (t • Y) =
        (unitsExpCurve X t : TruncatedTensor ℝ ι N) * X := by
    change Real.exp (t * c) • (IsNilpotent.exp (t • Y) * Y) +
        (Real.exp (t * c) * c) • IsNilpotent.exp (t • Y) =
      (Real.exp (t * c) • IsNilpotent.exp (t • Y)) * X
    have hX : X = c • (1 : TruncatedTensor ℝ ι N) + Y := by simp [Y]
    conv_rhs => rw [hX]
    rw [mul_add, Algebra.mul_smul_comm, mul_one, smul_mul_assoc, smul_smul,
      mul_comm c (Real.exp (t * c)), add_comm]
  rw [heq] at hprod
  exact hprod

private lemma continuous_unitsExpCurve (X : TruncatedTensor ℝ ι N) :
    Continuous (unitsExpCurve X) := by
  rw [Units.continuous_iff]
  refine ⟨continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_unitsExpCurve_val X s).continuousAt,
    ?_⟩
  have hY : X - X.levelZero • (1 : TruncatedTensor ℝ ι N) ∈ augIdeal ℝ ι N := by simp
  have heq : (fun r : ℝ ↦ ((unitsExpCurve X r)⁻¹ : (TruncatedTensor ℝ ι N)ˣ).val) =
      fun r : ℝ ↦ Real.exp (-(r * X.levelZero)) •
        expPoly (-(r • (X - X.levelZero • 1))) := by
    funext r
    change Real.exp (-(r * X.levelZero)) •
        IsNilpotent.exp (-(r • (X - X.levelZero • 1))) = _
    rw [expPoly_eq_exp_of_mem_augIdeal
      ((augIdeal ℝ ι N).neg_mem (smul_mem_truncTailIdeal r hY))]
  change Continuous (fun r : ℝ ↦ ((unitsExpCurve X r)⁻¹ : (TruncatedTensor ℝ ι N)ˣ).val)
  rw [heq]
  exact (Real.continuous_exp.comp (by fun_prop)).smul
    (continuous_expPoly.comp (Continuous.neg (continuous_id.smul continuous_const)))

/-- Exact formula for `mulInvariantExp` on `(TruncatedTensor ℝ ι N)ˣ`: for any
`X : TruncatedTensor ℝ ι N`, `(mulInvariantExp (t • X) : TruncatedTensor ℝ ι N)` equals
`Real.exp (t * X.levelZero) • IsNilpotent.exp (t • (X - X.levelZero • 1))`. -/
theorem mulInvariantExp_units_smul_eq (X : TruncatedTensor ℝ ι N) (t : ℝ) :
    ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ)
        (t • (X : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N)
          (TruncatedTensor ℝ ι N)ˣ)) : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N) =
      Real.exp (t * X.levelZero) • IsNilpotent.exp (t • (X - X.levelZero • 1)) := by
  let _ : CompleteSpace (TruncatedTensor ℝ ι N) := FiniteDimensional.completeSpace ℝ _
  let v : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N) (TruncatedTensor ℝ ι N)ˣ := X
  have h0 : unitsExpCurve X 0 = 1 := by
    apply Units.ext
    simp [unitsExpCurve]
  have hcurve : IsMIntegralCurve (unitsExpCurve X)
      (mulInvariantVectorField (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ) v) := by
    intro s
    have hcont : ContinuousAt (unitsExpCurve X) s :=
      (continuous_unitsExpCurve X).continuousAt
    have hv := hasDerivAt_unitsExpCurve_val X s
    have hchart :
        writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TruncatedTensor ℝ ι N) s (unitsExpCurve X) =
          fun r : ℝ ↦ (unitsExpCurve X r : TruncatedTensor ℝ ι N) := by
      funext r
      simp [writtenInExtChartAt]
    have hhas := hv.hasFDerivAt.hasFDerivWithinAt (s := Set.range (𝓘(ℝ, ℝ)))
    rw [← hchart] at hhas
    have hbase : (extChartAt 𝓘(ℝ, ℝ) s) s = s := by simp
    let f' : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ]
        TangentSpace 𝓘(ℝ, TruncatedTensor ℝ ι N) (unitsExpCurve X s) :=
      (1 : ℝ →L[ℝ] ℝ).smulRight ((unitsExpCurve X s : TruncatedTensor ℝ ι N) * X)
    have hderiv_eq :
        ((tangentSpaceCastModel 𝓘(ℝ, TruncatedTensor ℝ ι N) (unitsExpCurve X s)) ∘L
          f' ∘L (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm) =
          ContinuousLinearMap.toSpanSingleton ℝ
            ((unitsExpCurve X s : TruncatedTensor ℝ ι N) * X) := by
      apply ContinuousLinearMap.ext_ring
      simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
      have h1 : ∀ z, tangentSpaceCastModel 𝓘(ℝ, TruncatedTensor ℝ ι N) (unitsExpCurve X s) z = z :=
        fun _ ↦ rfl
      have h2 : ∀ z, (tangentSpaceCastModel 𝓘(ℝ, ℝ) s).symm z = z := fun _ ↦ rfl
      rw [h1, h2]
      rfl
    have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TruncatedTensor ℝ ι N) (unitsExpCurve X) s f' := by
      refine ⟨hcont, ?_⟩
      rw [hbase, hderiv_eq]
      exact hhas
    have heq_vec :
        f' = (1 : ℝ →L[ℝ] ℝ).smulRight
          (mulInvariantVectorField (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
            (G := (TruncatedTensor ℝ ι N)ˣ) v (unitsExpCurve X s)) := by
      apply ContinuousLinearMap.ext
      intro (u : ℝ)
      change u • ((unitsExpCurve X s : TruncatedTensor ℝ ι N) * X) =
        u • (show TruncatedTensor ℝ ι N from
          mulInvariantVectorField (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
            (G := (TruncatedTensor ℝ ι N)ˣ) v (unitsExpCurve X s))
      rw [mulInvariantVectorField_units_apply]
    rw [heq_vec] at hmf
    exact hmf
  have heq := eq_mulInvariantIntegralCurve
    (I := 𝓘(ℝ, TruncatedTensor ℝ ι N)) (G := (TruncatedTensor ℝ ι N)ˣ) v 1 h0 hcurve
  have ht := congrArg (fun γ : ℝ → (TruncatedTensor ℝ ι N)ˣ ↦ (γ t : TruncatedTensor ℝ ι N)) heq
  change ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
      (G := (TruncatedTensor ℝ ι N)ˣ) (t • v) : (TruncatedTensor ℝ ι N)ˣ) :
      TruncatedTensor ℝ ι N) = _
  rw [mulInvariantExp_smul]
  exact ht.symm

/-- On `augIdeal ℝ ι N`, the Lie-group exponential on `(TruncatedTensor ℝ ι N)ˣ` coincides with
`IsNilpotent.exp`. -/
theorem mulInvariantExp_units_eq_exp_of_mem_augIdeal {X : TruncatedTensor ℝ ι N}
    (hX : X ∈ augIdeal ℝ ι N) :
    ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ)
        (X : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N)
          (TruncatedTensor ℝ ι N)ˣ) : (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N) =
      IsNilpotent.exp X := by
  have h := mulInvariantExp_units_smul_eq X 1
  simpa [mem_augIdeal_iff.mp hX] using h

/-- Membership of a left-invariant derivation on `(TruncatedTensor ℝ ι N)ˣ` in the Lie subalgebra
of `shuffleUnitsSubgroup ℝ ι N` is equivalent to membership of its identity value in
`freeNilpotentLie ℝ ι N`. -/
theorem mem_lieSubalgebraOfSubgroup_shuffleUnitsSubgroup_iff
    (X : LeftInvariantDerivation 𝓘(ℝ, TruncatedTensor ℝ ι N) (TruncatedTensor ℝ ι N)ˣ) :
    X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (shuffleUnitsSubgroup ℝ ι N) ↔
      (show TruncatedTensor ℝ ι N from
        leftInvariantDerivationEquivGroupLieAlgebra
          (I := 𝓘(ℝ, TruncatedTensor ℝ ι N)) (G := (TruncatedTensor ℝ ι N)ˣ)
          BoundarylessManifold.isInteriorPoint X) ∈
        freeNilpotentLie ℝ ι N := by
  let _ : T2Space (TruncatedTensor ℝ ι N)ˣ := inferInstance
  let e := leftInvariantDerivationEquivGroupLieAlgebra
    (I := 𝓘(ℝ, TruncatedTensor ℝ ι N)) (G := (TruncatedTensor ℝ ι N)ˣ)
    BoundarylessManifold.isInteriorPoint
  let vT : TruncatedTensor ℝ ι N := e X
  rw [TauCeti.Lie.mem_lieSubalgebraOfSubgroup isClosed_shuffleUnitsSubgroup]
  simp_rw [lieExp_eq_mulInvariantExp, map_smul, mem_shuffleUnitsSubgroup_iff]
  constructor
  · intro h
    have h1 : ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ) (e X) : (TruncatedTensor ℝ ι N)ˣ) :
        TruncatedTensor ℝ ι N).HasShuffleRelations := by
      simpa only [one_smul] using h 1
    have h0 : Real.exp (1 * vT.levelZero) = 1 := by
      have hval := congrArg TruncatedTensor.levelZero (mulInvariantExp_units_smul_eq vT 1)
      have h1_eq : (mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
          (G := (TruncatedTensor ℝ ι N)ˣ)
          ((1 : ℝ) • (vT : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N)
            (TruncatedTensor ℝ ι N)ˣ)) : (TruncatedTensor ℝ ι N)ˣ) =
          mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
            (G := (TruncatedTensor ℝ ι N)ˣ) (e X) := by
        rw [one_smul]
      rw [h1_eq, h1.1] at hval
      have haug : (1 : ℝ) • (vT - vT.levelZero • 1) ∈ augIdeal ℝ ι N :=
        smul_mem_truncTailIdeal 1 (by rw [← augIdeal_def, mem_augIdeal_iff]; simp)
      rw [levelZero_smul, smul_eq_mul, levelZero_exp haug, mul_one] at hval
      exact hval.symm
    have hzero : vT.levelZero = 0 := by
      have hmul : 1 * vT.levelZero = 0 := Real.exp_injective (h0.trans Real.exp_zero.symm)
      simpa using hmul
    have haug : vT ∈ augIdeal ℝ ι N := mem_augIdeal_iff.mpr hzero
    have h1' : ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
        (G := (TruncatedTensor ℝ ι N)ˣ)
        (vT : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N) (TruncatedTensor ℝ ι N)ˣ) :
        (TruncatedTensor ℝ ι N)ˣ) : TruncatedTensor ℝ ι N).HasShuffleRelations := h1
    rw [mulInvariantExp_units_eq_exp_of_mem_augIdeal haug] at h1'
    exact (hasShuffleRelations_exp_iff_mem_freeNilpotentLie haug).mp h1'
  · intro hmem t
    have haug : vT ∈ augIdeal ℝ ι N := mem_augIdeal_of_mem_freeNilpotentLie hmem
    have h_eq :
        ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
            (G := (TruncatedTensor ℝ ι N)ˣ) (t • e X) : (TruncatedTensor ℝ ι N)ˣ) :
            TruncatedTensor ℝ ι N) =
          ((mulInvariantExp (I := 𝓘(ℝ, TruncatedTensor ℝ ι N))
            (G := (TruncatedTensor ℝ ι N)ˣ)
            (t • (vT : GroupLieAlgebra 𝓘(ℝ, TruncatedTensor ℝ ι N)
              (TruncatedTensor ℝ ι N)ˣ)) : (TruncatedTensor ℝ ι N)ˣ) :
            TruncatedTensor ℝ ι N) := rfl
    rw [h_eq, mulInvariantExp_units_smul_eq vT t, mem_augIdeal_iff.mp haug, mul_zero,
      Real.exp_zero, one_smul, zero_smul, sub_zero]
    exact hasShuffleRelations_exp_of_mem_freeNilpotentLie
      ((freeNilpotentLie ℝ ι N).smul_mem t hmem)

end LieSubalgebraIdentification

/-! ### 4. Carnot dilations and homogeneous level projections -/

section CarnotDilateAndLevelPart

section GeneralAlphabet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type*} {N : ℕ}

/-- Anisotropic Carnot dilation `δ_r` on `TruncatedTensor ℝ ι N`, multiplying every level-`j`
coordinate by `r ^ j`. -/
def carnotDilate (r : ℝ) (X : TruncatedTensor ℝ ι N) : TruncatedTensor ℝ ι N :=
  ⟨fun j w ↦ r ^ j.val * X.coeff j w⟩

/-- Definitional unfolding of `TruncatedTensor.carnotDilate r X`. -/
lemma carnotDilate_def (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilate r X = ⟨fun j w ↦ r ^ j.val * X.coeff j w⟩ := rfl

/-- Level-`j` coordinate of `TruncatedTensor.carnotDilate r X` equals `r ^ j.val * X.coeff j w`. -/
@[simp, grind =]
lemma coeff_carnotDilate (r : ℝ) (X : TruncatedTensor ℝ ι N) (j : Fin (N + 1)) (w : Fin j.val → ι) :
    (carnotDilate r X).coeff j w = r ^ j.val * X.coeff j w := rfl

/-- Carnot dilation at parameter `1` is the identity. -/
@[simp]
theorem carnotDilate_one (X : TruncatedTensor ℝ ι N) : carnotDilate 1 X = X := by
  ext j w; simp

/-- Composition law `carnotDilate (r * s) X = carnotDilate r (carnotDilate s X)`. -/
theorem carnotDilate_mul_param (r s : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilate (r * s) X = carnotDilate r (carnotDilate s X) := by
  ext j w
  simp only [coeff_carnotDilate, mul_pow, mul_assoc]

/-- Carnot dilation fixes the zero tensor. -/
@[simp]
theorem carnotDilate_zero_tensor (r : ℝ) : carnotDilate r (0 : TruncatedTensor ℝ ι N) = 0 := by
  ext j w; simp

/-- Carnot dilation fixes the multiplicative identity `1`. -/
@[simp]
theorem carnotDilate_one_tensor (r : ℝ) : carnotDilate r (1 : TruncatedTensor ℝ ι N) = 1 := by
  ext j w
  by_cases hj : j.val = 0 <;> simp [hj]

/-- Carnot dilation preserves addition. -/
theorem carnotDilate_add (r : ℝ) (X Y : TruncatedTensor ℝ ι N) :
    carnotDilate r (X + Y) = carnotDilate r X + carnotDilate r Y := by
  ext j w; simp [mul_add]

/-- Carnot dilation commutes with scalar multiplication. -/
theorem carnotDilate_smul (r c : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilate r (c • X) = c • carnotDilate r X := by
  ext j w; simp only [coeff_carnotDilate, coeff_smul, smul_eq_mul]; ring

/-- Carnot dilation preserves negation. -/
theorem carnotDilate_neg (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilate r (-X) = -carnotDilate r X := by
  ext j w; simp

/-- Carnot dilation preserves subtraction. -/
theorem carnotDilate_sub (r : ℝ) (X Y : TruncatedTensor ℝ ι N) :
    carnotDilate r (X - Y) = carnotDilate r X - carnotDilate r Y := by
  ext j w; simp [mul_sub]

/-- Carnot dilation respects truncated tensor multiplication:
`carnotDilate r (X * Y) = carnotDilate r X * carnotDilate r Y`. -/
theorem carnotDilate_mul (r : ℝ) (X Y : TruncatedTensor ℝ ι N) :
    carnotDilate r (X * Y) = carnotDilate r X * carnotDilate r Y := by
  ext j w
  simp only [coeff_carnotDilate, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.val + (j.val - a.val) = j.val :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)
  have hpow : r ^ j.val = r ^ a.val * r ^ (j.val - a.val) := by
    rw [← pow_add, ha]
  rw [hpow]
  ring

/-- Carnot dilation preserves the level-`0` scalar augmentation. -/
@[simp, grind =]
theorem levelZero_carnotDilate (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    (carnotDilate r X).levelZero = X.levelZero := by
  simp only [levelZero_def, coeff_carnotDilate, pow_zero, one_mul]

/-- Carnot dilation bundled as a unital `ℝ`-algebra endomorphism on `TruncatedTensor ℝ ι N`. -/
def carnotDilateAlgHom (r : ℝ) (ι : Type*) (N : ℕ) :
    TruncatedTensor ℝ ι N →ₐ[ℝ] TruncatedTensor ℝ ι N where
  toFun := carnotDilate r
  map_one' := carnotDilate_one_tensor r
  map_mul' := carnotDilate_mul r
  map_zero' := carnotDilate_zero_tensor r
  map_add' := carnotDilate_add r
  commutes' c := by
    ext j w
    by_cases hj : j.val = 0 <;> simp [hj]

/-- Evaluating `TruncatedTensor.carnotDilateAlgHom r ι N` at `X` gives `carnotDilate r X`. -/
@[simp, grind =]
lemma carnotDilateAlgHom_apply (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilateAlgHom r ι N X = carnotDilate r X := rfl

/-- Carnot dilation preserves every truncation tail ideal `truncTailIdeal ℝ ι N m`. -/
theorem carnotDilate_mem_truncTailIdeal (r : ℝ) {m : ℕ} {X : TruncatedTensor ℝ ι N}
    (hX : X ∈ truncTailIdeal ℝ ι N m) :
    carnotDilate r X ∈ truncTailIdeal ℝ ι N m := by
  intro j hj
  ext w
  rw [coeff_carnotDilate, coeff_eq_zero_of_mem_truncTailIdeal hX hj w, mul_zero, Pi.zero_apply]

/-- Carnot dilation preserves the augmentation ideal `augIdeal ℝ ι N`. -/
theorem carnotDilate_mem_augIdeal (r : ℝ) {X : TruncatedTensor ℝ ι N}
    (hX : X ∈ augIdeal ℝ ι N) :
    carnotDilate r X ∈ augIdeal ℝ ι N :=
  carnotDilate_mem_truncTailIdeal r hX

/-- Carnot dilation commutes with `IsNilpotent.exp` on `augIdeal ℝ ι N`. -/
theorem carnotDilate_exp (r : ℝ) {X : TruncatedTensor ℝ ι N} (hX : X ∈ augIdeal ℝ ι N) :
    carnotDilate r (IsNilpotent.exp X) = IsNilpotent.exp (carnotDilate r X) :=
  IsNilpotent.map_exp (isNilpotent_of_mem_augIdeal hX) (carnotDilateAlgHom r ι N)

/-- Carnot dilation commutes with `IsNilpotent.log` whenever `S.levelZero = 1`. -/
theorem carnotDilate_log (r : ℝ) {S : TruncatedTensor ℝ ι N} (hS : S.levelZero = 1) :
    carnotDilate r (IsNilpotent.log S) = IsNilpotent.log (carnotDilate r S) :=
  IsNilpotent.map_log (isNilpotent_sub_one_of_levelZero_eq_one hS) (carnotDilateAlgHom r ι N)

/-- On level-`1` coordinate vectors, `carnotDilate r` acts by scalar multiplication by `r`. -/
@[simp]
theorem carnotDilate_inclLinearMap (r : ℝ) (v : ι → ℝ) :
    carnotDilate r (inclLinearMap ℝ ι N v) = inclLinearMap ℝ ι N (r • v) := by
  ext j w
  by_cases hj : j.val = 1 <;> simp [hj]

/-- Word evaluation of `carnotDilate r S` scales level-`w.length` words by `r ^ w.length`. -/
theorem evalWord_carnotDilate (r : ℝ) (S : TruncatedTensor ℝ ι N) (w : List ι) :
    (carnotDilate r S).evalWord w = r ^ w.length * S.evalWord w := by
  by_cases hw : w.length ≤ N
  · simp [evalWord_of_length_le _ hw]
  · simp [evalWord_of_lt_length _ (Nat.lt_of_not_ge hw)]

/-- Carnot dilation preserves Ree's shuffle relations. -/
theorem carnotDilate_hasShuffleRelations (r : ℝ) {S : TruncatedTensor ℝ ι N}
    (hS : S.HasShuffleRelations) :
    (carnotDilate r S).HasShuffleRelations := by
  rw [hasShuffleRelations_iff_evalWord] at hS ⊢
  refine ⟨by simpa [evalWord_carnotDilate] using hS.1, fun u v huv ↦ ?_⟩
  rw [evalWord_carnotDilate, evalWord_carnotDilate]
  have hshuf :
      List.shufSum (carnotDilate r S).evalWord u v =
        r ^ (u.length + v.length) * List.shufSum S.evalWord u v := by
    rw [List.shufSum_def, List.shufSum_def]
    have hmap : (List.shuffleWords u v).map (carnotDilate r S).evalWord =
        (List.shuffleWords u v).map (fun z ↦ r ^ (u.length + v.length) * S.evalWord z) := by
      refine List.map_congr_left fun z hz ↦ ?_
      rw [evalWord_carnotDilate, List.length_mem_shuffleWords hz]
    rw [hmap]
    clear hmap huv
    induction List.shuffleWords u v with
    | nil => simp
    | cons z zs ih => simp [ih, mul_add]
  rw [hshuf, ← hS.2 u v huv, pow_add]
  ring

/-- Carnot dilation preserves `freeNilpotentLie ℝ ι N`. -/
theorem carnotDilate_mem_freeNilpotentLie (r : ℝ) {X : TruncatedTensor ℝ ι N}
    (hX : X ∈ freeNilpotentLie ℝ ι N) :
    carnotDilate r X ∈ freeNilpotentLie ℝ ι N := by
  induction hX using freeNilpotentLie_induction with
  | incl v =>
    rw [carnotDilate_inclLinearMap]
    exact inclLinearMap_mem_freeNilpotentLie _
  | zero => simp
  | add x y _ _ hx hy => rw [carnotDilate_add]; exact add_mem hx hy
  | smul c x _ hx => rw [carnotDilate_smul]; exact (freeNilpotentLie ℝ ι N).smul_mem c hx
  | lie x y _ _ hx hy =>
    rw [LieRing.of_associative_ring_bracket, carnotDilate_sub, carnotDilate_mul, carnotDilate_mul,
      ← LieRing.of_associative_ring_bracket]
    exact (freeNilpotentLie ℝ ι N).lie_mem hx hy

/-- Homogeneous degree-`m` projection `levelPart m X` of a truncated tensor `X`. -/
def levelPart (m : ℕ) (X : TruncatedTensor ℝ ι N) : TruncatedTensor ℝ ι N :=
  ⟨fun j w ↦ if j.val = m then X.coeff j w else 0⟩

/-- Level-`j` coordinate of `TruncatedTensor.levelPart m X`. -/
@[simp, grind =]
lemma coeff_levelPart (m : ℕ) (X : TruncatedTensor ℝ ι N) (j : Fin (N + 1))
    (w : Fin j.val → ι) :
    (levelPart m X).coeff j w = if j.val = m then X.coeff j w else 0 := rfl

/-- `TruncatedTensor.levelPart m` is additive. -/
lemma levelPart_add (m : ℕ) (X Y : TruncatedTensor ℝ ι N) :
    levelPart m (X + Y) = levelPart m X + levelPart m Y := by
  ext j w; by_cases hj : j.val = m <;> simp [hj]

/-- `TruncatedTensor.levelPart m` commutes with scalar multiplication. -/
lemma levelPart_smul (m : ℕ) (c : ℝ) (X : TruncatedTensor ℝ ι N) :
    levelPart m (c • X) = c • levelPart m X := by
  ext j w; by_cases hj : j.val = m <;> simp [hj]

/-- `TruncatedTensor.levelPart m` intertwines `carnotDilate r` with scalar multiplication by
`r ^ m`. -/
theorem levelPart_carnotDilate (m : ℕ) (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    levelPart m (carnotDilate r X) = r ^ m • levelPart m X := by
  ext j w
  by_cases hj : j.val = m
  · subst hj; simp
  · simp [hj]

/-- For `X ∈ augIdeal ℝ ι N`, `X` decomposes as `∑ m ∈ Finset.Icc 1 N, levelPart m X`. -/
theorem sum_levelPart_eq {X : TruncatedTensor ℝ ι N} (hX : X ∈ augIdeal ℝ ι N) :
    ∑ m ∈ Finset.Icc 1 N, levelPart m X = X := by
  ext j w
  rw [coeff_sum]
  by_cases hj0 : j.val = 0
  · have hj0' : j = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hj0
    subst hj0'
    have hw0 : w = Fin.elim0 := funext fun k ↦ (Nat.not_lt_zero k.val k.isLt).elim
    subst hw0
    rw [← levelZero_def, mem_augIdeal_iff.mp hX]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [coeff_levelPart, ite_eq_right (by simp; omega)]
  · have hj_mem : j.val ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp j.isLt⟩
    rw [Finset.sum_eq_single j.val]
    · simp
    · intro m _ hm
      simp [Ne.symm hm]
    · intro h; exact absurd hj_mem h

end GeneralAlphabet

section FiniteAlphabetCarnot

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- Over a finite alphabet `ι` with decidable equality, `carnotDilate r` coincides with
multi-mode Tucker congruence `tuckerCongr (r • (1 : Matrix ι ι ℝ))`. -/
theorem carnotDilate_eq_tuckerCongr [DecidableEq ι] (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotDilate r X = tuckerCongr (r • (1 : Matrix ι ι ℝ)) X := by
  ext j w
  rw [coeff_carnotDilate, coeff_tuckerCongr, LevelTensor.tuckerCongr_smul_matrix,
    LevelTensor.tuckerCongr_one]
  rfl

/-- Carnot dilation acts on `inclEuclideanCLM ι N v` as scalar multiplication by `r` on `v`. -/
theorem carnotDilate_inclEuclideanCLM (r : ℝ) (v : EuclideanSpace ℝ ι) :
    carnotDilate r (inclEuclideanCLM ι N v) = inclEuclideanCLM ι N (r • v) := by
  ext j w
  by_cases hj : j.val = 1 <;> simp [hj]

/-- Frobenius norm bound `‖carnotDilate r X‖ ≤ (max 1 |r|) ^ N * ‖X‖`. -/
theorem norm_carnotDilate_le (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    ‖carnotDilate r X‖ ≤ (max 1 |r|) ^ N * ‖X‖ := by
  have hsq : ‖carnotDilate r X‖ ^ 2 ≤ ((max 1 |r|) ^ N * ‖X‖) ^ 2 := by
    rw [norm_sq_eq_sum_levels (carnotDilate r X), mul_pow, norm_sq_eq_sum_levels X,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [coeff_carnotDilate, mul_pow]
    have hpow : (r ^ j.val) ^ 2 ≤ ((max 1 |r|) ^ N) ^ 2 := by
      have h1 : |r ^ j.val| ≤ (max 1 |r|) ^ N := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg r) (le_max_right 1 |r|) j.val).trans
          (pow_le_pow_right₀ (le_max_left 1 |r|) (Nat.lt_succ_iff.mp j.isLt))
      rw [← sq_abs (r ^ j.val)]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (by simpa [sq_abs] using h1)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- For `|r| ≤ 1`, Carnot dilation is Frobenius norm non-expansive: `‖carnotDilate r X‖ ≤ ‖X‖`. -/
theorem norm_carnotDilate_le_of_abs_le_one {r : ℝ} (hr : |r| ≤ 1) (X : TruncatedTensor ℝ ι N) :
    ‖carnotDilate r X‖ ≤ ‖X‖ := by
  have hmax : max 1 |r| = 1 := max_eq_left hr
  simpa [hmax] using norm_carnotDilate_le r X

/-- For `X ∈ augIdeal ℝ ι N`, `‖carnotDilate r X‖ ≤ |r| * (max 1 |r|) ^ (N - 1) * ‖X‖`. -/
theorem norm_carnotDilate_le_of_mem_augIdeal {r : ℝ} {X : TruncatedTensor ℝ ι N}
    (hX : X ∈ augIdeal ℝ ι N) :
    ‖carnotDilate r X‖ ≤ |r| * (max 1 |r|) ^ (N - 1) * ‖X‖ := by
  have hsq : ‖carnotDilate r X‖ ^ 2 ≤ (|r| * (max 1 |r|) ^ (N - 1) * ‖X‖) ^ 2 := by
    rw [norm_sq_eq_sum_levels (carnotDilate r X), mul_pow, norm_sq_eq_sum_levels X,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    rw [coeff_carnotDilate, mul_pow]
    by_cases hj0 : j.val = 0
    · have hj0' : j = 0 := Fin.ext hj0
      subst hj0'
      have hw0 : w = Fin.elim0 := funext fun k ↦ (Nat.not_lt_zero k.val k.isLt).elim
      subst hw0
      have hcz : X.coeff 0 Fin.elim0 = 0 := mem_augIdeal_iff.mp hX
      simp [hcz]
    · have h1 : |r ^ j.val| ≤ |r| * (max 1 |r|) ^ (N - 1) := by
        rw [abs_pow]
        have hjpos : 1 ≤ j.val := by omega
        have hsub : j.val = 1 + (j.val - 1) := by omega
        rw [hsub, pow_add, pow_one]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
        exact (pow_le_pow_left₀ (abs_nonneg r) (le_max_right 1 |r|) (j.val - 1)).trans
          (pow_le_pow_right₀ (le_max_left 1 |r|) (by omega))
      have hpow : (r ^ j.val) ^ 2 ≤ (|r| * (max 1 |r|) ^ (N - 1)) ^ 2 := by
        rw [← sq_abs (r ^ j.val)]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h1
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Carnot dilation `carnotDilate r` is continuous on `TruncatedTensor ℝ ι N`. -/
theorem continuous_carnotDilate (r : ℝ) :
    Continuous (carnotDilate r : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N) := by
  have hlin : IsLinearMap ℝ (carnotDilate r : TruncatedTensor ℝ ι N → TruncatedTensor ℝ ι N) :=
    { map_add := carnotDilate_add r
      map_smul := carnotDilate_smul r }
  exact hlin.mk'.continuous_of_finiteDimensional

/-- Orthogonal projection `levelPart m` does not increase the Frobenius norm. -/
theorem norm_levelPart_le (m : ℕ) (X : TruncatedTensor ℝ ι N) :
    ‖levelPart m X‖ ≤ ‖X‖ := by
  have hsq : ‖levelPart m X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_eq_sum_levels (levelPart m X), norm_sq_eq_sum_levels X]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
    by_cases hj : j.val = m
    · simp [hj]
    · simp [hj, sq_nonneg]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm-squared decomposition by levels `1 ≤ m ≤ N` on `augIdeal ℝ ι N`. -/
theorem norm_sq_eq_sum_levelPart {X : TruncatedTensor ℝ ι N} (hX : X ∈ augIdeal ℝ ι N) :
    ‖X‖ ^ 2 = ∑ m ∈ Finset.Icc 1 N, ‖levelPart m X‖ ^ 2 := by
  rw [norm_sq_eq_sum_levels, Fin.sum_univ_succ]
  have h0 : ∑ w : Fin (0 : Fin (N + 1)).val → ι, X.coeff 0 w ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hw0 : w = Fin.elim0 := funext fun k ↦ (Nat.not_lt_zero k.val k.isLt).elim
    subst hw0
    have hcz : X.coeff 0 Fin.elim0 = 0 := mem_augIdeal_iff.mp hX
    simp [hcz]
  rw [h0, zero_add]
  have hterm : ∀ m : Fin N,
      ‖levelPart (m.val + 1) X‖ ^ 2 = ∑ w : Fin m.succ.val → ι, X.coeff m.succ w ^ 2 := by
    intro m
    rw [norm_sq_eq_sum_levels, Finset.sum_eq_single m.succ]
    · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hjne : j.val ≠ m.val + 1 := fun hval ↦ hj (Fin.ext (by simpa using hval))
      simp [hjne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hIcc : ∑ m ∈ Finset.Icc 1 N, ‖levelPart m X‖ ^ 2 =
      ∑ m : Fin N, ‖levelPart (m.val + 1) X‖ ^ 2 := by
    let e : Fin N ≃ { m : ℕ // m ∈ Finset.Icc 1 N } :=
      { toFun := fun m ↦ ⟨m.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        invFun := fun m ↦ ⟨m.1 - 1, by have := Finset.mem_Icc.mp m.2; omega⟩
        left_inv := fun m ↦ Fin.ext (by simp)
        right_inv := fun m ↦ Subtype.ext (by have := Finset.mem_Icc.mp m.2; dsimp; omega) }
    rw [← Finset.sum_coe_sort (Finset.Icc 1 N), ← e.sum_comp]
    rfl
  rw [hIcc]
  exact Finset.sum_congr rfl fun m _ ↦ (hterm m).symm

/-- Homogeneous Carnot box gauge `max_{1 ≤ m ≤ N} ‖levelPart m X‖ ^ (1 / m)` on
`TruncatedTensor ℝ ι N`. -/
noncomputable def carnotBoxGauge (X : TruncatedTensor ℝ ι N) : ℝ :=
  ((Finset.Icc 1 N).sup (fun m ↦ Real.toNNReal (‖levelPart m X‖ ^ ((1 : ℝ) / m))) : NNReal)

/-- Definitional unfolding of `TruncatedTensor.carnotBoxGauge X`. -/
lemma carnotBoxGauge_def (X : TruncatedTensor ℝ ι N) :
    carnotBoxGauge X =
      ((Finset.Icc 1 N).sup (fun m ↦ Real.toNNReal (‖levelPart m X‖ ^ ((1 : ℝ) / m))) : NNReal) :=
  rfl

/-- Nonnegativity of `TruncatedTensor.carnotBoxGauge`. -/
theorem carnotBoxGauge_nonneg (X : TruncatedTensor ℝ ι N) : 0 ≤ carnotBoxGauge X :=
  NNReal.coe_nonneg _

/-- Levelwise bound `‖levelPart m X‖ ^ (1 / m) ≤ carnotBoxGauge X` for `1 ≤ m ≤ N`. -/
theorem rpow_norm_levelPart_le_carnotBoxGauge (X : TruncatedTensor ℝ ι N) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ‖levelPart m X‖ ^ ((1 : ℝ) / m) ≤ carnotBoxGauge X := by
  have hm : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
  have hle : Real.toNNReal (‖levelPart m X‖ ^ ((1 : ℝ) / m)) ≤
      (Finset.Icc 1 N).sup (fun k ↦ Real.toNNReal (‖levelPart k X‖ ^ ((1 : ℝ) / k))) :=
    Finset.le_sup (f := fun k ↦ Real.toNNReal (‖levelPart k X‖ ^ ((1 : ℝ) / k))) hm
  have hcoe : (Real.toNNReal (‖levelPart m X‖ ^ ((1 : ℝ) / m)) : ℝ) ≤ carnotBoxGauge X :=
    NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal _ (by positivity)] at hcoe

private lemma nnreal_mul_sup {α : Type*} (s : Finset α) (c : NNReal) (f : α → NNReal) :
    c * s.sup f = s.sup (fun a ↦ c * f a) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul]
    exact le_antisymm bot_le (Finset.sup_le fun _ _ ↦ le_rfl)
  · apply le_antisymm
    · rw [← le_inv_mul_iff₀ (pos_iff_ne_zero.mpr hc)]
      refine Finset.sup_le fun a ha ↦ ?_
      rw [le_inv_mul_iff₀ (pos_iff_ne_zero.mpr hc)]
      exact Finset.le_sup (f := fun x ↦ c * f x) ha
    · exact Finset.sup_le fun a ha ↦
        mul_le_mul_of_nonneg_left (Finset.le_sup (f := f) ha) bot_le

/-- Degree-`1` homogeneity of `carnotBoxGauge` under Carnot dilations:
`carnotBoxGauge (carnotDilate r X) = |r| * carnotBoxGauge X`. -/
@[simp]
theorem carnotBoxGauge_carnotDilate (r : ℝ) (X : TruncatedTensor ℝ ι N) :
    carnotBoxGauge (carnotDilate r X) = |r| * carnotBoxGauge X := by
  rw [carnotBoxGauge_def, carnotBoxGauge_def, ← Real.coe_toNNReal |r| (abs_nonneg r),
    ← NNReal.coe_mul]
  congr 1
  symm
  rw [nnreal_mul_sup]
  refine Finset.sup_congr rfl fun m hm ↦ ?_
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [levelPart_carnotDilate, norm_smul, Real.norm_eq_abs, abs_pow,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (abs_nonneg r),
    mul_one_div_cancel hmpos, Real.rpow_one, Real.toNNReal_mul (abs_nonneg r)]

/-- When `1 ≤ N` and `‖X‖ ≤ 1`, `carnotBoxGauge X ≤ ‖X‖ ^ ((1 : ℝ) / N)`. -/
theorem carnotBoxGauge_le_rpow_of_norm_le_one (hN : 1 ≤ N) {X : TruncatedTensor ℝ ι N}
    (hX : ‖X‖ ≤ 1) :
    carnotBoxGauge X ≤ ‖X‖ ^ ((1 : ℝ) / N) := by
  rw [carnotBoxGauge_def, ← Real.coe_toNNReal (‖X‖ ^ ((1 : ℝ) / N)) (by positivity)]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun m hm ↦ ?_)
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
  refine Real.toNNReal_le_toNNReal ?_
  have hnm : ‖levelPart m X‖ ≤ ‖X‖ := norm_levelPart_le m X
  have h1 : ‖levelPart m X‖ ^ ((1 : ℝ) / m) ≤ ‖X‖ ^ ((1 : ℝ) / m) :=
    Real.rpow_le_rpow (norm_nonneg _) hnm (by positivity)
  refine h1.trans ?_
  by_cases hX0 : ‖X‖ = 0
  · rw [hX0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
  · have hpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hX0)
    exact Real.rpow_le_rpow_of_exponent_ge hpos hX (by gcongr)

end FiniteAlphabetCarnot

end CarnotDilateAndLevelPart

end TruncatedTensor

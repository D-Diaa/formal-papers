module

public import PaperLib.Analysis.CStarAlgebra.MatrixRepresentation
public import PaperLib.Analysis.CStarAlgebra.RepresentationDecomposition
public import PaperLib.Analysis.CStarAlgebra.Stinespring
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Matrix-Valued Completely Positive Maps, Weak* Pairing, and Minimal Dilations

This module develops matrix-valued completely positive maps `A →CP CStarMatrix (Fin k) (Fin k) ℂ`
on a unital complex $C^*$-algebra `A` in the entrywise weak* space `WeakMatrixMap A k`, covering:

* `CStarAlgebra.WeakMatrixMap`, `CStarAlgebra.cpCone`, `CStarAlgebra.ucpSpace` (weak* topology,
  uniformity, closedness, convexity, compactness);
* `CStarAlgebra.matrixPairing`, `CStarAlgebra.matrixPairingLinearEquiv`,
  `CStarAlgebra.matrixPairingHomeo`, `CStarAlgebra.matrixPairingUniformEquiv`, and
  `CStarAlgebra.posFunctionalCone` (the pairing `B(A, M_k(ℂ)) ≃ M_k(A)*` identifying `cpCone A k`
  with the positive functional cone);
* `CStarAlgebra.repTypeCP`, `CStarAlgebra.repType`, `CStarAlgebra.dilation_matrix_dilation`, and
  `CStarAlgebra.minDilationRep` / `CStarAlgebra.minDilation_unique` (representation types,
  canonical minimal Stinespring dilations, and uniqueness up to unitary equivalence).

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.WeakMatrixMap`, `CStarAlgebra.toWeakMatrixMap`, `CStarAlgebra.ofWeakMatrixMap`,
  `CStarAlgebra.weakMatrixMapEval`: the entrywise weak* space of matrix-valued maps
  `A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ`.
* `CStarAlgebra.cpCone`, `CStarAlgebra.ucpSpace`: the completely positive cone and unital
  completely positive space `Σ_k(A)`.
* `CStarAlgebra.matrixPairing`, `CStarAlgebra.matrixPairingLinearEquiv`,
  `CStarAlgebra.matrixPairingHomeo`, `CStarAlgebra.matrixPairingUniformEquiv`,
  `CStarAlgebra.posFunctionalCone`: the linear, topological, and uniform pairing equivalence
  `B(A, M_k(ℂ)) ≃ M_k(A)*`.
* `CStarAlgebra.repTypeCP`, `CStarAlgebra.repType`, `CStarAlgebra.pairingPosLinearMap`,
  `CStarAlgebra.dilation_matrix_dilation`: representation types and GNS equivalence for cyclic
  tuples.
* `CStarAlgebra.matrixPairingHomeo_image_cpCone`, `CStarAlgebra.isClosed_cpCone`,
  `CStarAlgebra.convex_cpCone`, `CStarAlgebra.convex_ucpSpace`, `CStarAlgebra.isClosed_ucpSpace`,
  `CStarAlgebra.isCompact_ucpSpace`: convexity, weak* closedness, and compactness of `Σ_k(A)`.
* `CStarAlgebra.matrixCPToOperatorCP`, `CStarAlgebra.minDilationSpace`,
  `CStarAlgebra.minDilationRep`, `CStarAlgebra.minDilationTuple`,
  `CStarAlgebra.repType_minDilation`, `CStarAlgebra.isCyclicSet_minDilation`,
  `CStarAlgebra.separableSpace_minDilationSpace`, `CStarAlgebra.minDilation_unique`: canonical
  minimal Stinespring dilations and uniqueness up to unitary equivalence.
-/

open scoped ComplexOrder InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u v

/-! ### Section 1: Weak* Space of Matrix-Valued Maps -/

/-- The space of bounded linear maps `A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ` endowed with the
entrywise pointwise weak* uniformity and topology. -/
structure WeakMatrixMap (A : Type u) (k : ℕ) [NormedAddCommGroup A] [NormedSpace ℂ A] :
    Type u where
  /-- The underlying bounded linear map `A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ`. -/
  toCLM : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ

section WeakMatrixMap

variable {A : Type u} [NormedAddCommGroup A] [NormedSpace ℂ A]

noncomputable instance instAddCommGroupWeakMatrixMap (k : ℕ) :
    AddCommGroup (WeakMatrixMap A k) where
  zero := ⟨0⟩; add φ ψ := ⟨φ.toCLM + ψ.toCLM⟩; neg φ := ⟨-φ.toCLM⟩; sub φ ψ := ⟨φ.toCLM - ψ.toCLM⟩
  nsmul n φ := ⟨n • φ.toCLM⟩; zsmul n φ := ⟨n • φ.toCLM⟩
  add_assoc _ _ _ := congrArg WeakMatrixMap.mk (add_assoc _ _ _)
  zero_add _ := congrArg WeakMatrixMap.mk (zero_add _)
  add_zero _ := congrArg WeakMatrixMap.mk (add_zero _)
  add_comm _ _ := congrArg WeakMatrixMap.mk (add_comm _ _)
  neg_add_cancel _ := congrArg WeakMatrixMap.mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg WeakMatrixMap.mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg WeakMatrixMap.mk (zero_nsmul _)
  nsmul_succ _ _ := congrArg WeakMatrixMap.mk (succ_nsmul _ _)
  zsmul_zero' _ := congrArg WeakMatrixMap.mk (zero_zsmul _)
  zsmul_succ' n _ := congrArg WeakMatrixMap.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg WeakMatrixMap.mk (SubNegMonoid.zsmul_neg' n _)

noncomputable instance instModuleComplexWeakMatrixMap (k : ℕ) : Module ℂ (WeakMatrixMap A k) where
  smul c φ := ⟨c • φ.toCLM⟩
  one_smul _ := congrArg WeakMatrixMap.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg WeakMatrixMap.mk (mul_smul _ _ _)
  smul_zero _ := congrArg WeakMatrixMap.mk (smul_zero _)
  smul_add _ _ _ := congrArg WeakMatrixMap.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg WeakMatrixMap.mk (add_smul _ _ _)
  zero_smul _ := congrArg WeakMatrixMap.mk (zero_smul _ _)

noncomputable instance instModuleRealWeakMatrixMap (k : ℕ) : Module ℝ (WeakMatrixMap A k) where
  smul r φ := ⟨r • φ.toCLM⟩
  one_smul _ := congrArg WeakMatrixMap.mk (one_smul _ _)
  mul_smul _ _ _ := congrArg WeakMatrixMap.mk (mul_smul _ _ _)
  smul_zero _ := congrArg WeakMatrixMap.mk (smul_zero _)
  smul_add _ _ _ := congrArg WeakMatrixMap.mk (smul_add _ _ _)
  add_smul _ _ _ := congrArg WeakMatrixMap.mk (add_smul _ _ _)
  zero_smul _ := congrArg WeakMatrixMap.mk (zero_smul _ _)

instance instIsScalarTowerRealComplexWeakMatrixMap (k : ℕ) :
    IsScalarTower ℝ ℂ (WeakMatrixMap A k) where
  smul_assoc r c _ := congrArg WeakMatrixMap.mk (smul_assoc r c _)

/-- The canonical linear equivalence into `WeakMatrixMap A k`. -/
@[expose] noncomputable def toWeakMatrixMap {k : ℕ} :
    (A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) ≃ₗ[ℂ] WeakMatrixMap A k where
  toFun := WeakMatrixMap.mk; invFun := WeakMatrixMap.toCLM
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- The canonical linear equivalence out of `WeakMatrixMap A k`. -/
@[expose] noncomputable def ofWeakMatrixMap {k : ℕ} :
    WeakMatrixMap A k ≃ₗ[ℂ] (A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) := toWeakMatrixMap.symm

theorem toWeakMatrixMap_def {k : ℕ} (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    toWeakMatrixMap φ = ⟨φ⟩ := by rfl

theorem ofWeakMatrixMap_def {k : ℕ} (φ : WeakMatrixMap A k) :
    ofWeakMatrixMap φ = φ.toCLM := by rfl

@[simp] theorem ofWeakMatrixMap_toWeakMatrixMap {k : ℕ}
    (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    ofWeakMatrixMap (toWeakMatrixMap φ) = φ := by rfl

@[simp] theorem toWeakMatrixMap_ofWeakMatrixMap {k : ℕ} (φ : WeakMatrixMap A k) :
    toWeakMatrixMap (ofWeakMatrixMap φ) = φ := by rfl

@[simp] theorem toWeakMatrixMap_symm {k : ℕ} :
    (toWeakMatrixMap (A := A) (k := k)).symm = ofWeakMatrixMap := by rfl

@[simp] theorem ofWeakMatrixMap_symm {k : ℕ} :
    (ofWeakMatrixMap (A := A) (k := k)).symm = toWeakMatrixMap := by rfl

theorem toWeakMatrixMap_injective {k : ℕ} :
    Function.Injective (toWeakMatrixMap (A := A) (k := k)) := toWeakMatrixMap.injective

theorem ofWeakMatrixMap_injective {k : ℕ} :
    Function.Injective (ofWeakMatrixMap (A := A) (k := k)) := ofWeakMatrixMap.injective

@[simp] theorem ofWeakMatrixMap_real_smul {k : ℕ} (r : ℝ) (φ : WeakMatrixMap A k) :
    ofWeakMatrixMap (r • φ) = r • ofWeakMatrixMap φ := by rfl

@[simp] theorem toWeakMatrixMap_real_smul {k : ℕ} (r : ℝ)
    (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    toWeakMatrixMap (r • φ) = r • toWeakMatrixMap φ := by rfl

/-- Entrywise evaluation of `φ : WeakMatrixMap A k` at `a : A` and indices `(i, j)`. -/
noncomputable def weakMatrixMapEval {k : ℕ} (φ : WeakMatrixMap A k) (a : A) (i j : Fin k) : ℂ :=
  (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j

theorem weakMatrixMapEval_def {k : ℕ} (φ : WeakMatrixMap A k) :
    weakMatrixMapEval φ = fun a i j ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j := by
  rfl

@[simp] theorem weakMatrixMap_apply {k : ℕ} (φ : WeakMatrixMap A k) (a : A) (i j : Fin k) :
    weakMatrixMapEval φ a i j = (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j := by rfl

@[ext] theorem weakMatrixMap_ext {k : ℕ} {φ ψ : WeakMatrixMap A k}
    (h : ∀ (a : A) (i j : Fin k),
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j =
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ψ a)) i j) : φ = ψ := by
  apply ofWeakMatrixMap_injective; ext a i j; exact h a i j

private noncomputable def weakMatrixMapCoordHom (k : ℕ) :
    WeakMatrixMap A k →+ (A × Fin k × Fin k → ℂ) where
  toFun φ p := (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2
  map_zero' := by ext p; simp
  map_add' _ _ := by ext p; simp

private theorem weakMatrixMapCoordHom_injective (k : ℕ) :
    Function.Injective (weakMatrixMapCoordHom (A := A) k) :=
  fun _ _ h ↦ weakMatrixMap_ext fun a i j ↦ congr_fun h (a, i, j)

noncomputable instance instUniformSpaceWeakMatrixMap (k : ℕ) : UniformSpace (WeakMatrixMap A k) :=
  UniformSpace.comap (fun φ (p : A × Fin k × Fin k) ↦
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2) inferInstance

theorem uniformSpace_weakMatrixMap_def (k : ℕ) :
    (inferInstance : UniformSpace (WeakMatrixMap A k)) =
      UniformSpace.comap (fun φ (p : A × Fin k × Fin k) ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2) inferInstance := by rfl

instance instIsUniformAddGroupWeakMatrixMap (k : ℕ) : IsUniformAddGroup (WeakMatrixMap A k) where
  uniformContinuous_sub := by
    refine uniformContinuous_comap'
      (f := fun φ : WeakMatrixMap A k ↦ fun p : A × Fin k × Fin k ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2) ?_
    have huc : UniformContinuous (weakMatrixMapCoordHom (A := A) k) := uniformContinuous_comap
    have hfun : ((fun φ (p : A × Fin k × Fin k) ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2) ∘
        fun p : WeakMatrixMap A k × WeakMatrixMap A k ↦ p.1 - p.2) =
        fun p ↦ weakMatrixMapCoordHom (A := A) k p.1 - weakMatrixMapCoordHom (A := A) k p.2 := by
      ext p q; exact congr_fun ((weakMatrixMapCoordHom (A := A) k).map_sub p.1 p.2) q
    rw [hfun]; exact (huc.comp uniformContinuous_fst).sub (huc.comp uniformContinuous_snd)

theorem weakMatrixMap_continuous_iff {k : ℕ} {X : Type*} [TopologicalSpace X]
    {g : X → WeakMatrixMap A k} :
    Continuous g ↔ ∀ (a : A) (i j : Fin k),
      Continuous (fun x ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (g x) a)) i j) := by
  rw [continuous_induced_rng, continuous_pi_iff]
  exact ⟨fun h a i j ↦ h (a, i, j), fun h ⟨a, i, j⟩ ↦ h a i j⟩

theorem weakMatrixMap_tendsto_iff {k : ℕ} {ι : Type*} {l : Filter ι}
    {f : ι → WeakMatrixMap A k} {φ : WeakMatrixMap A k} :
    Filter.Tendsto f l (nhds φ) ↔ ∀ (a : A) (i j : Fin k),
      Filter.Tendsto (fun t ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (f t) a)) i j)
        l (nhds ((CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j)) := by
  rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  exact ⟨fun h a i j ↦ h (a, i, j), fun h ⟨a, i, j⟩ ↦ h a i j⟩

theorem weakMatrixMap_uniformContinuousOn_iff {k : ℕ} {X : Type*} [UniformSpace X]
    {s : Set X} {g : X → WeakMatrixMap A k} :
    UniformContinuousOn g s ↔ ∀ (a : A) (i j : Fin k),
      UniformContinuousOn
        (fun x ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (g x) a)) i j) s := by
  rw [uniformContinuousOn_iff_restrict]
  refine ⟨fun hg a i j ↦ uniformContinuousOn_iff_restrict.mpr
      ((Pi.uniformContinuous_proj _ (a, i, j)).comp
        ((uniformContinuous_comap (f := weakMatrixMapCoordHom (A := A) k)).comp hg)),
    fun h ↦ uniformContinuous_comap'
      (f := fun φ : WeakMatrixMap A k ↦ fun p : A × Fin k × Fin k ↦
        (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ p.1)) p.2.1 p.2.2)
      (uniformContinuous_pi.mpr fun ⟨a, i, j⟩ ↦ uniformContinuousOn_iff_restrict.mp (h a i j))⟩

instance instContinuousSMulComplexWeakMatrixMap (k : ℕ) :
    ContinuousSMul ℂ (WeakMatrixMap A k) := by
  constructor; rw [weakMatrixMap_continuous_iff]; intro a i j
  have hfun : (fun q : ℂ × WeakMatrixMap A k ↦
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (q.1 • q.2) a)) i j) =
      fun q ↦ q.1 * (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap q.2 a)) i j := by
    ext q; exact CStarMatrix.smul_apply q.1 (ofWeakMatrixMap q.2 a) i j
  rw [hfun]
  exact continuous_fst.mul (((weakMatrixMap_continuous_iff.mp continuous_id) a i j).comp
    continuous_snd)

instance instContinuousSMulRealWeakMatrixMap (k : ℕ) :
    ContinuousSMul ℝ (WeakMatrixMap A k) := by
  constructor
  have hfun : (fun q : ℝ × WeakMatrixMap A k ↦ q.1 • q.2) = fun q ↦ (q.1 : ℂ) • q.2 := by
    funext q; exact (algebraMap_smul ℂ q.1 q.2).symm
  rw [hfun]; exact (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd

instance instT2SpaceWeakMatrixMap (k : ℕ) : T2Space (WeakMatrixMap A k) :=
  (Topology.IsEmbedding.mk (f := weakMatrixMapCoordHom (A := A) k) ⟨rfl⟩
    (weakMatrixMapCoordHom_injective k)).t2Space

end WeakMatrixMap

section Cones

variable (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The cone of matrix-valued completely positive maps `A →CP CStarMatrix (Fin k) (Fin k) ℂ`
inside `WeakMatrixMap A k`. -/
noncomputable def cpCone (k : ℕ) : Set (WeakMatrixMap A k) :=
  Set.range fun φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ ↦
    toWeakMatrixMap φ.toContinuousLinearMap

theorem cpCone_def (k : ℕ) :
    cpCone A k = Set.range fun φ : A →CP CStarMatrix (Fin k) (Fin k) ℂ ↦
      toWeakMatrixMap φ.toContinuousLinearMap := by rfl

/-- The set `Σ_k(A)` of unital matrix-valued completely positive maps inside
`WeakMatrixMap A k`. -/
noncomputable def ucpSpace (k : ℕ) : Set (WeakMatrixMap A k) :=
  {φ ∈ cpCone A k | ofWeakMatrixMap φ 1 = 1}

theorem ucpSpace_def (k : ℕ) :
    ucpSpace A k = {φ ∈ cpCone A k | ofWeakMatrixMap φ 1 = 1} := by rfl

variable {A}

@[simp] theorem mem_cpCone_iff {k : ℕ} {φ : WeakMatrixMap A k} :
    φ ∈ cpCone A k ↔
      ∃ ψ : A →CP CStarMatrix (Fin k) (Fin k) ℂ,
        toWeakMatrixMap ψ.toContinuousLinearMap = φ := by
  rfl

@[simp] theorem mem_ucpSpace_iff {k : ℕ} {φ : WeakMatrixMap A k} :
    φ ∈ ucpSpace A k ↔ φ ∈ cpCone A k ∧ ofWeakMatrixMap φ 1 = 1 := by rfl

end Cones

/-! ### Section 2: Pairing Isomorphism `B(A, M_k(ℂ)) ≃ M_k(A)*` -/

section Pairing

variable {A : Type u} [CStarAlgebra A]

private noncomputable def cstarMatrixEntryCLM {B : Type*} [NonUnitalCStarAlgebra B] (k : ℕ)
    (i j : Fin k) : CStarMatrix (Fin k) (Fin k) B →L[ℂ] B :=
  { toLinearMap := ⟨⟨fun M ↦ CStarMatrix.ofMatrixL.symm M i j, fun _ _ ↦ by simp⟩,
      fun _ _ ↦ by simp⟩
    cont := (((continuous_apply j).comp (continuous_apply i) :
        Continuous (fun M : Matrix (Fin k) (Fin k) B ↦ M i j)).comp
      (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := B)).symm.continuous) }

private lemma cstarMatrixEntryCLM_apply {B : Type*} [NonUnitalCStarAlgebra B] (k : ℕ)
    (i j : Fin k) (M : CStarMatrix (Fin k) (Fin k) B) :
    cstarMatrixEntryCLM k i j M = CStarMatrix.ofMatrix.symm M i j := by
  have h : CStarMatrix.ofMatrixL.symm M = CStarMatrix.ofMatrix.symm M :=
    (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := B)).injective <| by
      rw [ContinuousLinearEquiv.apply_symm_apply, ← CStarMatrix.ofMatrix_eq_ofMatrixL,
        Equiv.apply_symm_apply]
  exact congrArg (fun N : Matrix (Fin k) (Fin k) B ↦ N i j) h

private noncomputable def matrixSingleCLM (k : ℕ) (i j : Fin k) :
    A →L[ℂ] Matrix (Fin k) (Fin k) A where
  toFun a := Matrix.single i j a
  map_add' _ _ := by
    ext r s
    by_cases h : i = r ∧ j = s <;> simp [h]
  map_smul' _ _ := by
    ext r s
    by_cases h : i = r ∧ j = s <;> simp [h]
  cont := continuous_pi fun r ↦ continuous_pi fun s ↦ by
    by_cases h : i = r ∧ j = s
    · convert continuous_id (X := A) using 1; ext a; simp [h]
    · convert continuous_const (y := (0 : A)) using 1; ext a; simp [h]

private noncomputable def cstarMatrixSingleCLM (k : ℕ) (i j : Fin k) :
    A →L[ℂ] CStarMatrix (Fin k) (Fin k) A :=
  (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := A)).toContinuousLinearMap.comp
    (matrixSingleCLM k i j)

private lemma cstarMatrixSingleCLM_apply (k : ℕ) (i j : Fin k) (a : A) :
    cstarMatrixSingleCLM k i j a = CStarMatrix.ofMatrix (Matrix.single i j a) := by
  simp only [cstarMatrixSingleCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← CStarMatrix.ofMatrix_eq_ofMatrixL]
  rfl

/-- The canonical pairing map `B(A, M_k(ℂ)) → M_k(A)*` sending `φ` to the continuous linear
functional `a ↦ k⁻¹ ∑_{i,j} (φ(a_{ij}))_{ij}`. -/
noncomputable def matrixPairing (k : ℕ) (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A) :=
  ((k : ℂ)⁻¹) • ∑ i : Fin k, ∑ j : Fin k,
    ((cstarMatrixEntryCLM k i j).comp (φ.comp (cstarMatrixEntryCLM k i j)))

theorem matrixPairing_def (k : ℕ) (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    (matrixPairing k φ : CStarMatrix (Fin k) (Fin k) A → ℂ) =
      fun a ↦ ((k : ℂ)⁻¹) * ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix.symm a i j))) i j := by
  ext a; simp [matrixPairing, cstarMatrixEntryCLM_apply]

@[simp] theorem matrixPairing_apply (k : ℕ) (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairing k φ a = ((k : ℂ)⁻¹) * ∑ i : Fin k, ∑ j : Fin k,
      (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix.symm a i j))) i j := by
  simp [matrixPairing, cstarMatrixEntryCLM_apply]

private noncomputable def matrixPairingInvAux (k : ℕ)
    (ω : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)) :
    A →L[ℂ] Matrix (Fin k) (Fin k) ℂ where
  toFun a := Matrix.of fun i j ↦ (k : ℂ) * ω (cstarMatrixSingleCLM k i j a)
  map_add' _ _ := by ext i j; simp [mul_add]
  map_smul' c a := by
    ext i j; simp only [Matrix.of_apply, map_smul, smul_eq_mul, Matrix.smul_apply,
      RingHom.id_apply]
    exact mul_left_comm (k : ℂ) c _
  cont := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_const.mul (ω.continuous.comp (cstarMatrixSingleCLM k i j).continuous)

private noncomputable def matrixPairingInv (k : ℕ)
    (ω : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)) :
    A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ :=
  (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := ℂ)).toContinuousLinearMap.comp
    (matrixPairingInvAux k ω)

private lemma matrixPairingInv_apply_entry (k : ℕ)
    (ω : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (matrixPairingInv k ω a)) i j =
      (k : ℂ) * ω (CStarMatrix.ofMatrix (Matrix.single i j a)) := by
  have h1 : matrixPairingInv k ω a =
      CStarMatrix.ofMatrix (Matrix.of fun r s ↦ (k : ℂ) * ω (cstarMatrixSingleCLM k r s a)) := by
    simp only [matrixPairingInv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ← CStarMatrix.ofMatrix_eq_ofMatrixL]
    rfl
  rw [h1, Equiv.symm_apply_apply, Matrix.of_apply, cstarMatrixSingleCLM_apply]

private lemma cstarMatrix_eq_sum_single (k : ℕ) (a : CStarMatrix (Fin k) (Fin k) A) :
    a = ∑ i : Fin k, ∑ j : Fin k,
      CStarMatrix.ofMatrix (Matrix.single i j (CStarMatrix.ofMatrix.symm a i j)) := by
  ext r s
  have hsum : (∑ i : Fin k, ∑ j : Fin k,
      CStarMatrix.ofMatrix (Matrix.single i j (CStarMatrix.ofMatrix.symm a i j))) r s =
      ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix (Matrix.single i j (CStarMatrix.ofMatrix.symm a i j))) r s := by
    change (CStarMatrix.ofMatrixₗ (R := ℂ)).symm (∑ i : Fin k, ∑ j : Fin k, _) r s = _
    simp only [map_sum, Matrix.sum_apply]; rfl
  rw [hsum]; symm; rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj; simp [hj]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- For `k > 0`, the pairing `matrixPairing k` is a `ℂ`-linear equivalence
`(A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) ≃ₗ[ℂ] StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)`. -/
noncomputable def matrixPairingLinearEquiv {k : ℕ} (hk : 0 < k) :
    (A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) ≃ₗ[ℂ]
      StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A) where
  toFun := matrixPairing k
  map_add' _ _ := by ext a; simp [Finset.sum_add_distrib, mul_add]
  map_smul' c φ := by
    ext a; simp only [matrixPairing_apply, RingHom.id_apply]
    have hsmul : ∀ i j : Fin k,
        (CStarMatrix.ofMatrix.symm ((c • φ) (CStarMatrix.ofMatrix.symm a i j))) i j =
          c * (CStarMatrix.ofMatrix.symm (φ (CStarMatrix.ofMatrix.symm a i j))) i j :=
      fun i j ↦ CStarMatrix.smul_apply c (φ (CStarMatrix.ofMatrix.symm a i j)) i j
    simp_rw [hsmul, ← Finset.mul_sum]; rw [smul_apply, smul_eq_mul, matrixPairing_apply]; ring
  invFun := matrixPairingInv k
  left_inv φ := by
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    ext a i j
    change (CStarMatrix.ofMatrix.symm (matrixPairingInv k (matrixPairing k φ) a)) i j =
      (CStarMatrix.ofMatrix.symm (φ a)) i j
    rw [matrixPairingInv_apply_entry, matrixPairing_apply]
    have hsum : ∑ r : Fin k, ∑ s : Fin k,
        (CStarMatrix.ofMatrix.symm
          (φ (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (Matrix.single i j a)) r s))) r s =
        (CStarMatrix.ofMatrix.symm (φ a)) i j := by
      simp only [Equiv.symm_apply_apply]; rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro s _ hs; simp [hs.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
  right_inv ω := by
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    ext a; rw [matrixPairing_apply]
    simp_rw [matrixPairingInv_apply_entry, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ hk0, one_mul]; simp_rw [← map_sum]
    exact congrArg ω (cstarMatrix_eq_sum_single k a).symm

theorem matrixPairingLinearEquiv_def {k : ℕ} (hk : 0 < k) :
    (matrixPairingLinearEquiv (A := A) hk : (A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) →
      StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)) = matrixPairing k := by rfl

@[simp] theorem matrixPairingLinearEquiv_apply {k : ℕ} (hk : 0 < k)
    (φ : A →L[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) :
    matrixPairingLinearEquiv hk φ = matrixPairing k φ := by rfl

@[simp] theorem matrixPairingLinearEquiv_symm_apply_entry {k : ℕ} (hk : 0 < k)
    (ω : StrongDual ℂ (CStarMatrix (Fin k) (Fin k) A)) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm ((matrixPairingLinearEquiv hk).symm ω a)) i j =
      (k : ℂ) * ω (CStarMatrix.ofMatrix (Matrix.single i j a)) :=
  matrixPairingInv_apply_entry k ω a i j

private lemma continuous_sum_finset {X ι M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (f : ι → X → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For `k > 0`, the weak* homeomorphism
`WeakMatrixMap A k ≃ₜ WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)`
induced by `matrixPairingLinearEquiv`. -/
noncomputable def matrixPairingHomeo {k : ℕ} (hk : 0 < k) :
    WeakMatrixMap A k ≃ₜ WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A) where
  toEquiv := ((ofWeakMatrixMap (A := A) (k := k)).trans
    ((matrixPairingLinearEquiv hk).trans StrongDual.toWeakDual)).toEquiv
  continuous_toFun := by
    apply WeakDual.continuous_of_continuous_eval; intro a
    have hfun : (fun φ : WeakMatrixMap A k ↦
        (StrongDual.toWeakDual (matrixPairingLinearEquiv hk (ofWeakMatrixMap φ))) a) =
        fun φ ↦ ((k : ℂ)⁻¹) * ∑ i : Fin k, ∑ j : Fin k,
          (CStarMatrix.ofMatrix.symm
            (ofWeakMatrixMap φ (CStarMatrix.ofMatrix.symm a i j))) i j := by
      ext φ; simp [StrongDual.toWeakDual_apply, matrixPairing_apply]
    change Continuous (fun φ : WeakMatrixMap A k ↦
      (StrongDual.toWeakDual (matrixPairingLinearEquiv hk (ofWeakMatrixMap φ))) a)
    rw [hfun]
    have hcoord := weakMatrixMap_continuous_iff.mp (continuous_id (X := WeakMatrixMap A k))
    exact continuous_const.mul (continuous_sum_finset Finset.univ _ fun i _ ↦
      continuous_sum_finset Finset.univ _ fun j _ ↦ hcoord _ i j)
  continuous_invFun := by
    rw [weakMatrixMap_continuous_iff]; intro a i j
    have hfun : (fun ω : WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A) ↦
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap (toWeakMatrixMap ((matrixPairingLinearEquiv hk).symm
            (WeakDual.toStrongDual ω))) a)) i j) =
        fun ω ↦ (k : ℂ) * ω (CStarMatrix.ofMatrix (Matrix.single i j a)) := by
      ext ω; simp [WeakDual.toStrongDual_apply]
    change Continuous (fun ω : WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A) ↦
      (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap (toWeakMatrixMap ((matrixPairingLinearEquiv hk).symm
          (WeakDual.toStrongDual ω))) a)) i j)
    rw [hfun]; exact continuous_const.mul (WeakDual.eval_continuous _)

theorem matrixPairingHomeo_def {k : ℕ} (hk : 0 < k) (φ : WeakMatrixMap A k) :
    matrixPairingHomeo hk φ = StrongDual.toWeakDual (matrixPairing k (ofWeakMatrixMap φ)) := by
  rfl

@[simp] theorem matrixPairingHomeo_apply {k : ℕ} (hk : 0 < k) (φ : WeakMatrixMap A k)
    (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairingHomeo hk φ a = matrixPairing k (ofWeakMatrixMap φ) a := by rfl

@[simp] theorem matrixPairingHomeo_symm_apply_entry {k : ℕ} (hk : 0 < k)
    (ω : WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap ((matrixPairingHomeo hk).symm ω) a)) i j =
      (k : ℂ) * ω (CStarMatrix.ofMatrix (Matrix.single i j a)) := by
  have h : ofWeakMatrixMap ((matrixPairingHomeo hk).symm ω) =
      (matrixPairingLinearEquiv hk).symm (WeakDual.toStrongDual ω) := rfl
  rw [h, matrixPairingLinearEquiv_symm_apply_entry, WeakDual.toStrongDual_apply]

private lemma weakDual_ext {B : Type*} [AddCommMonoid B] [Module ℂ B] [TopologicalSpace B]
    {ω₁ ω₂ : WeakDual ℂ B} (h : ∀ b : B, ω₁ b = ω₂ b) : ω₁ = ω₂ :=
  WeakDual.toStrongDual.injective (by ext b; exact h b)

theorem matrixPairingHomeo_zero {k : ℕ} (hk : 0 < k) : matrixPairingHomeo (A := A) hk 0 = 0 :=
  weakDual_ext fun a ↦ by
    change matrixPairing k (ofWeakMatrixMap (0 : WeakMatrixMap A k)) a = 0; simp

theorem matrixPairingHomeo_add {k : ℕ} (hk : 0 < k) (φ ψ : WeakMatrixMap A k) :
    matrixPairingHomeo hk (φ + ψ) = matrixPairingHomeo hk φ + matrixPairingHomeo hk ψ :=
  weakDual_ext fun a ↦ by simp [Finset.sum_add_distrib, mul_add]

theorem matrixPairingHomeo_smul {k : ℕ} (hk : 0 < k) (c : ℂ) (φ : WeakMatrixMap A k) :
    matrixPairingHomeo hk (c • φ) = c • matrixPairingHomeo hk φ := by
  apply weakDual_ext; intro a
  have h1 : (c • matrixPairingHomeo hk φ) a = c * matrixPairingHomeo hk φ a := rfl
  rw [h1, matrixPairingHomeo_apply, matrixPairingHomeo_apply, matrixPairing_apply,
    matrixPairing_apply]
  have hsmul : ∀ i j : Fin k,
      (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap (c • φ) (CStarMatrix.ofMatrix.symm a i j))) i j =
        c * (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap φ (CStarMatrix.ofMatrix.symm a i j))) i j :=
    fun i j ↦ CStarMatrix.smul_apply c (ofWeakMatrixMap φ (CStarMatrix.ofMatrix.symm a i j)) i j
  simp_rw [hsmul, ← Finset.mul_sum]; ring

theorem matrixPairingHomeo_real_smul {k : ℕ} (hk : 0 < k) (r : ℝ) (φ : WeakMatrixMap A k) :
    matrixPairingHomeo hk (r • φ) = r • matrixPairingHomeo hk φ := by
  rw [← algebraMap_smul ℂ r φ, matrixPairingHomeo_smul, algebraMap_smul]

/-- For `k > 0`, the pairing `matrixPairingHomeo hk` is a uniform equivalence between
`WeakMatrixMap A k` and `WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)` equipped with its canonical
additive uniformity. -/
noncomputable def matrixPairingUniformEquiv {k : ℕ} (hk : 0 < k) :
    @UniformEquiv (WeakMatrixMap A k) (WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A))
      inferInstance (IsTopologicalAddGroup.rightUniformSpace _) := by
  let _ : UniformSpace (WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)) :=
    isUniformAddGroup_of_addCommGroup
  let f : WeakMatrixMap A k →+ WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A) :=
    ⟨⟨matrixPairingHomeo hk, matrixPairingHomeo_zero hk⟩, matrixPairingHomeo_add hk⟩
  let g : WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A) →+ WeakMatrixMap A k :=
    ⟨⟨(matrixPairingHomeo hk).symm,
        (matrixPairingHomeo hk).injective (by simp [matrixPairingHomeo_zero])⟩,
      fun _ _ ↦ (matrixPairingHomeo hk).injective (by simp [matrixPairingHomeo_add])⟩
  exact ⟨(matrixPairingHomeo hk).toEquiv,
    f.uniformContinuous_of_continuousAt_zero (matrixPairingHomeo hk).continuous.continuousAt,
    g.uniformContinuous_of_continuousAt_zero (matrixPairingHomeo hk).symm.continuous.continuousAt⟩

theorem matrixPairingUniformEquiv_def {k : ℕ} (hk : 0 < k) :
    @UniformEquiv.toEquiv _ _ _ (IsTopologicalAddGroup.rightUniformSpace _)
      (matrixPairingUniformEquiv (A := A) hk) = (matrixPairingHomeo hk).toEquiv := by rfl

@[simp] theorem matrixPairingUniformEquiv_apply {k : ℕ} (hk : 0 < k) (φ : WeakMatrixMap A k) :
    (@UniformEquiv.toEquiv _ _ _ (IsTopologicalAddGroup.rightUniformSpace _)
      (matrixPairingUniformEquiv (A := A) hk)) φ = matrixPairingHomeo hk φ := by rfl

@[simp] theorem matrixPairingUniformEquiv_symm_apply {k : ℕ} (hk : 0 < k)
    (ω : WeakDual ℂ (CStarMatrix (Fin k) (Fin k) A)) :
    (@UniformEquiv.toEquiv _ _ _ (IsTopologicalAddGroup.rightUniformSpace _)
      (matrixPairingUniformEquiv (A := A) hk)).symm ω = (matrixPairingHomeo hk).symm ω := by rfl

/-- The weak* cone of positive continuous linear functionals on a unital $C^*$-algebra `B`. -/
def posFunctionalCone (B : Type u) [CStarAlgebra B] [PartialOrder B] :
    Set (WeakDual ℂ B) := {ω | ∀ b : B, 0 ≤ b → 0 ≤ ω b}

theorem posFunctionalCone_def (B : Type u) [CStarAlgebra B] [PartialOrder B] :
    posFunctionalCone B = {ω : WeakDual ℂ B | ∀ b : B, 0 ≤ b → 0 ≤ ω b} := by rfl

@[simp] theorem mem_posFunctionalCone_iff {B : Type u} [CStarAlgebra B] [PartialOrder B]
    {ω : WeakDual ℂ B} :
    ω ∈ posFunctionalCone B ↔ ∀ b : B, 0 ≤ b → 0 ≤ ω b := by rfl

theorem isClosed_posFunctionalCone (B : Type u) [CStarAlgebra B] [PartialOrder B] :
    IsClosed (posFunctionalCone B) := WeakDual.isClosed_setOf_map_nonneg

theorem convex_posFunctionalCone (B : Type u) [CStarAlgebra B] [PartialOrder B] :
    Convex ℝ (posFunctionalCone B) := by
  intro ω₁ hω₁ ω₂ hω₂ a b ha hb _ c hc
  have h1 : (a • ω₁ + b • ω₂) c = (a : ℂ) * ω₁ c + (b : ℂ) * ω₂ c := by simp
  rw [h1]
  exact add_nonneg (mul_nonneg (by exact_mod_cast ha) (hω₁ c hc))
    (mul_nonneg (by exact_mod_cast hb) (hω₂ c hc))

end Pairing

/-! ### Section 3: Representation Type Maps, Pairing Positivity, and Minimal Dilations -/

section RepType

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma euclideanSpace_eq_sum_single {k : ℕ} (ξ : EuclideanSpace ℂ (Fin k)) :
    ξ = ∑ j : Fin k, ξ j • EuclideanSpace.single j (1 : ℂ) := by
  ext r; rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · simp [EuclideanSpace.single]
  · intro j _ hj; simp [EuclideanSpace.single, hj.symm]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private noncomputable def tupleOp {k : ℕ} (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    EuclideanSpace ℂ (Fin k) →L[ℂ] H :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun x ↦ ∑ j : Fin k, x j • v j,
        fun _ _ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
        Finset.smul_sum]⟩

omit [CompleteSpace H] in
private lemma tupleOp_single {k : ℕ} (v : PiLp 2 (fun _ : Fin k ↦ H)) (j : Fin k) :
    tupleOp v (EuclideanSpace.single j (1 : ℂ)) = v j := by
  change ∑ r : Fin k, (EuclideanSpace.single j (1 : ℂ) r) • v r = v j
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro r _ hr; simp [EuclideanSpace.single, hr]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private noncomputable def cstarMatrixToEuclideanCLM (k : ℕ) :
    CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)).symm.trans
    (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ))

private lemma inner_single_toEuclideanCLM_single {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      M i j := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · have hmul : (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M
        (EuclideanSpace.single j (1 : ℂ))) i =
        (M *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp) i :=
      congr_fun (Matrix.ofLp_toEuclideanCLM M (EuclideanSpace.single j (1 : ℂ))) i
    have h1 : (EuclideanSpace.single i (1 : ℂ)) i = 1 := by simp [EuclideanSpace.single]
    rw [RCLike.inner_apply, h1, map_one, mul_one, hmul, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro r _ hr; simp [EuclideanSpace.single, hr]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro r _ hr; simp [EuclideanSpace.single, hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma cstarMatrixToEuclideanCLM_symm_entry {k : ℕ}
    (T : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm ((cstarMatrixToEuclideanCLM k).symm T)) i j =
      ⟪EuclideanSpace.single i (1 : ℂ), T (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
  let M : Matrix (Fin k) (Fin k) ℂ :=
    CStarMatrix.ofMatrix.symm ((cstarMatrixToEuclideanCLM k).symm T)
  have hsymm : (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)).symm
      ((cstarMatrixToEuclideanCLM k).symm T) = M :=
    (CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)).injective <| by
      change CStarMatrix.ofMatrixStarAlgEquiv
        ((CStarMatrix.ofMatrixStarAlgEquiv (n := Fin k) (A := ℂ)).symm _) =
        CStarMatrix.ofMatrixStarAlgEquiv M
      rw [StarAlgEquiv.apply_symm_apply, ← CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv,
        Equiv.apply_symm_apply]
  have hMT : Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) M = T := by
    rw [← hsymm]; exact (cstarMatrixToEuclideanCLM k).apply_symm_apply T
  exact (inner_single_toEuclideanCLM_single M i j).symm.trans
    (congrArg (fun S ↦ ⟪EuclideanSpace.single i (1 : ℂ), S (EuclideanSpace.single j (1 : ℂ))⟫_ℂ)
      hMT)

private noncomputable def compStarAlgHomCP {B₁ B₂ B₃ : Type*} [NonUnitalCStarAlgebra B₁]
    [PartialOrder B₁] [StarOrderedRing B₁] [NonUnitalCStarAlgebra B₂] [PartialOrder B₂]
    [StarOrderedRing B₂] [NonUnitalCStarAlgebra B₃] [PartialOrder B₃] [StarOrderedRing B₃]
    (e : B₂ →⋆ₙₐ[ℂ] B₃) (φ : B₁ →CP B₂) : B₁ →CP B₃ where
  toLinearMap := ⟨⟨fun x ↦ e (φ x), fun _ _ ↦ by rw [map_add, map_add]⟩, fun _ _ ↦ by simp⟩
  map_cstarMatrix_nonneg' n M hM := by
    have h2 : 0 ≤ (M.map φ).map e :=
      CompletelyPositiveMapClass.map_cstarMatrix_nonneg' e n (M.map φ)
        (φ.map_cstarMatrix_nonneg M hM)
    have hmap : M.map (fun x ↦ e (φ x)) = (M.map φ).map e := by ext i j; rfl
    change 0 ≤ M.map (fun x ↦ e (φ x)); rwa [hmap]

/-- The matrix-valued completely positive map `Φ^π_v : A →CP M_k(ℂ)` associated to a unital
$\ast$-representation `π` and a `k`-tuple `v`, with `(i, j)`-entry `⟪v i, π a (v j)⟫_ℂ`. -/
noncomputable def repTypeCP {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
  compStarAlgHomCP (cstarMatrixToEuclideanCLM k).symm.toStarAlgHom.toNonUnitalStarAlgHom
    (compressionCP π.toNonUnitalStarAlgHom (tupleOp v))

@[simp] theorem repTypeCP_apply_entry {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (repTypeCP π v a)) i j = ⟪v i, π a (v j)⟫_ℂ := by
  change (CStarMatrix.ofMatrix.symm ((cstarMatrixToEuclideanCLM k).symm
    (compressionCP π.toNonUnitalStarAlgHom (tupleOp v) a))) i j = _
  rw [cstarMatrixToEuclideanCLM_symm_entry, compressionCP_apply_apply,
    ContinuousLinearMap.adjoint_inner_right, tupleOp_single, tupleOp_single]; rfl

theorem repTypeCP_def {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (a : A) :
    repTypeCP π v a = CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟪v i, π a (v j)⟫_ℂ) := by
  apply CStarMatrix.ofMatrix.symm.injective; ext i j
  rw [Equiv.symm_apply_apply, Matrix.of_apply]; exact repTypeCP_apply_entry π v a i j

/-- The weak* representation type map `Φ^π_v ∈ WeakMatrixMap A k` associated to a representation
`π` and a `k`-tuple `v`. -/
noncomputable def repType {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) : WeakMatrixMap A k :=
  toWeakMatrixMap (repTypeCP π v).toContinuousLinearMap

theorem repType_def {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    repType π v = toWeakMatrixMap (repTypeCP π v).toContinuousLinearMap := by rfl

@[simp] theorem repType_apply_entry {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : A) (i j : Fin k) :
    (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) a)) i j = ⟪v i, π a (v j)⟫_ℂ := by
  rw [repType_def, ofWeakMatrixMap_toWeakMatrixMap,
    CompletelyPositiveMap.toContinuousLinearMap_apply, repTypeCP_apply_entry]

theorem repType_mem_cpCone {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) : repType π v ∈ cpCone A k := ⟨repTypeCP π v, rfl⟩

theorem matrixPairing_repType {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairing k (ofWeakMatrixMap (repType π v)) a =
      ((k : ℂ)⁻¹) * ⟪v, π.matrixRep k a v⟫_ℂ := by
  rw [matrixPairing_apply]; congr 1; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [StarAlgHom.matrixRep_apply, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦
    repType_apply_entry π v (CStarMatrix.ofMatrix.symm a i j) i j

theorem matrixPairing_repType_eq_inner_scaled {k : ℕ} (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (a : CStarMatrix (Fin k) (Fin k) A) :
    matrixPairing k (ofWeakMatrixMap (repType π v)) a =
      ⟪((Real.sqrt k : ℂ)⁻¹) • v, π.matrixRep k a (((Real.sqrt k : ℂ)⁻¹) • v)⟫_ℂ := by
  rw [matrixPairing_repType, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]; congr 1
  have hconj : starRingEnd ℂ ((Real.sqrt k : ℂ)⁻¹) = (Real.sqrt k : ℂ)⁻¹ := by
    rw [map_inv₀, Complex.conj_ofReal]
  rw [hconj, ← mul_inv]; congr 1
  exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg k)).symm

private lemma diag_nonneg_of_cstarMatrix_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] {k : ℕ} {a : CStarMatrix (Fin k) (Fin k) B} (ha : 0 ≤ a) (i : Fin k) :
    0 ≤ CStarMatrix.ofMatrix.symm a i i := by
  let x : Fin k → B := Pi.single (M := fun _ : Fin k ↦ B) i (1 : B)
  have h0 := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha) x
  have heq : ∑ r : Fin k, ∑ s : Fin k, star (x r) * a r s * x s = a i i := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp [x]
      · intro s _ hs; simp [x, Pi.single_eq_of_ne hs]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro r _ hr; exact Finset.sum_eq_zero fun s _ ↦ by simp [x, Pi.single_eq_of_ne hr]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [heq] at h0

private lemma cstarMatrix_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → CStarMatrix (Fin k) (Fin k) ℂ) (r c : Fin k) :
    (∑ x ∈ s, f x) r c = ∑ x ∈ s, (f x) r c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, CStarMatrix.add_apply, ih]

private lemma matrixPairing_nonneg_of_cp {k : ℕ} (hk : 0 < k)
    (ψ : A →CP CStarMatrix (Fin k) (Fin k) ℂ) {a : CStarMatrix (Fin k) (Fin k) A} (ha : 0 ≤ a) :
    0 ≤ matrixPairing k ψ.toContinuousLinearMap a := by
  let i0 : Fin k := ⟨0, hk⟩
  let u : Fin k → CStarMatrix (Fin k) (Fin k) ℂ :=
    fun j ↦ CStarMatrix.ofMatrix (Matrix.single j i0 (1 : ℂ))
  have hentry_nonneg :
      0 ≤ (∑ i : Fin k, ∑ j : Fin k, star (u i) * (a.map ψ i j) * u j) i0 i0 :=
    diag_nonneg_of_cstarMatrix_nonneg
      ((CStarMatrix.nonneg_iff_forall_sum_nonneg.mp (ψ.map_cstarMatrix_nonneg a ha)) u) i0
  have hterm : ∀ i j : Fin k,
      (star (u i) * (a.map ψ i j) * u j) i0 i0 =
        (CStarMatrix.ofMatrix.symm (ψ (CStarMatrix.ofMatrix.symm a i j))) i j := fun i j ↦ by
    rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
      · have h1 : (star (u i)) i0 i = 1 := by rw [CStarMatrix.star_apply]; simp [u, Matrix.single]
        have h2 : (u j) j i0 = 1 := by simp [u, Matrix.single]
        rw [h1, h2, one_mul, mul_one]; rfl
      · intro r _ hr; simp [CStarMatrix.star_apply, u, Matrix.single, hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro s _ hs; simp [u, Matrix.single, hs.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hsum_eq : (∑ i : Fin k, ∑ j : Fin k, star (u i) * (a.map ψ i j) * u j) i0 i0 =
      ∑ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm (ψ (CStarMatrix.ofMatrix.symm a i j))) i j := by
    rw [cstarMatrix_sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [cstarMatrix_sum_apply]; exact Finset.sum_congr rfl fun j _ ↦ hterm i j
  rw [hsum_eq] at hentry_nonneg; rw [matrixPairing_apply]
  simpa [CompletelyPositiveMap.toContinuousLinearMap_apply] using
    mul_nonneg (by simp : (0 : ℂ) ≤ ((k : ℂ)⁻¹)) hentry_nonneg

/-- The positive linear functional `CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ` associated to
`φ ∈ cpCone A k` (`k > 0`) via `matrixPairing k`. -/
noncomputable def pairingPosLinearMap {k : ℕ} (hk : 0 < k) {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ where
  toLinearMap := (matrixPairing k (ofWeakMatrixMap φ)).toLinearMap
  monotone' a b hab := by
    rcases hφ with ⟨ψ, rfl⟩; rw [ofWeakMatrixMap_toWeakMatrixMap]
    have hpos := matrixPairing_nonneg_of_cp hk ψ (sub_nonneg.mpr hab)
    rw [map_sub] at hpos; exact sub_nonneg.mp hpos

theorem pairingPosLinearMap_def {k : ℕ} (hk : 0 < k) {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) :
    (pairingPosLinearMap hk hφ).toLinearMap =
      (matrixPairing k (ofWeakMatrixMap φ)).toLinearMap := by rfl

@[simp] theorem pairingPosLinearMap_apply {k : ℕ} (hk : 0 < k) {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (a : CStarMatrix (Fin k) (Fin k) A) :
    pairingPosLinearMap hk hφ a = matrixPairing k (ofWeakMatrixMap φ) a := by rfl

private lemma denseRange_apply_of_isCyclicSet_singleton {B : Type*} [CStarAlgebra B]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (κ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (w : K) (hcyc : κ.IsCyclicSet {w}) :
    DenseRange (fun b : B ↦ κ b w) := by
  rw [StarAlgHom.isCyclicSet_iff] at hcyc
  have hset : (Submodule.span ℂ (⋃ b : B, κ b '' {w}) : Set K) =
      Set.range (fun b : B ↦ κ b w) := by
    let f : B →ₗ[ℂ] K := ⟨⟨fun b ↦ κ b w, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩
    change _ = (LinearMap.range f : Set K); apply le_antisymm
    · rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨b, z, hz, rfl⟩
      rcases Set.mem_singleton_iff.mp hz with rfl; exact ⟨b, rfl⟩
    · rintro y ⟨b, rfl⟩
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨b, w, Set.mem_singleton w, rfl⟩)
  rwa [DenseRange, ← hset]

private lemma isCyclicSet_matrixRep_of_isCyclicSet {k : ℕ} (hk : 0 < k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcyc : π.IsCyclicSet (Set.range v.ofLp)) :
    (π.matrixRep k).IsCyclicSet {((Real.sqrt k : ℂ)⁻¹) • v} := by
  rw [StarAlgHom.isCyclicSet_iff_forall_invariant]; intro M hMc hMinv hwM
  have hsqrt_ne : (Real.sqrt k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
  have hvM : v ∈ M := by
    have h1 := M.smul_mem (Real.sqrt k : ℂ) (hwM (Set.mem_singleton _))
    rwa [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul] at h1
  have hsingle_mem : ∀ (i : Fin k) (x : H), PiLp.single 2 i x ∈ M := by
    intro i
    let f : H →ₗ[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
      ⟨⟨fun x ↦ PiLp.single 2 i x, fun _ _ ↦ PiLp.single_add 2 i⟩,
        fun _ _ ↦ by ext r; simp [smul_ite]⟩
    let incl : H →L[ℂ] PiLp 2 (fun _ : Fin k ↦ H) :=
      LinearMap.mkContinuous f 1 fun x ↦ by
        change ‖(PiLp.single 2 i x : PiLp 2 (fun _ : Fin k ↦ H))‖ ≤ 1 * ‖x‖
        rw [one_mul, PiLp.norm_single]
    let N : Submodule ℂ H := M.comap incl.toLinearMap
    have hNinv : π.IsInvariant N := by
      rw [StarAlgHom.isInvariant_iff]; intro a x hx; change PiLp.single 2 i (π a x) ∈ M
      have heq : PiLp.single 2 i (π a x) =
          π.matrixRep k (CStarMatrix.ofMatrix (Matrix.single i i a)) (PiLp.single 2 i x) := by
        ext r; rw [StarAlgHom.matrixRep_apply, Finset.sum_eq_single i]
        · by_cases h : i = r
          · subst h; simp [Matrix.single]
          · simp [Matrix.single, h, Ne.symm h]
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [heq]; exact hMinv.apply _ hx
    have hvN : Set.range v.ofLp ⊆ (N : Set H) := by
      rintro _ ⟨j, rfl⟩; change PiLp.single 2 i (v j) ∈ M
      have heq : PiLp.single 2 i (v j) =
          π.matrixRep k (CStarMatrix.ofMatrix (Matrix.single i j 1)) v := by
        ext r; rw [StarAlgHom.matrixRep_apply, Finset.sum_eq_single j]
        · by_cases h : i = r
          · subst h; simp [Matrix.single]
          · simp [Matrix.single, h, Ne.symm h]
        · intro s _ hs; simp [Matrix.single, hs.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [heq]; exact hMinv.apply _ hvM
    have hNtop : N = ⊤ := (StarAlgHom.isCyclicSet_iff_forall_invariant π _).mp hcyc N
      (hMc.preimage incl.continuous) hNinv hvN
    intro x; have hxN : x ∈ N := by rw [hNtop]; trivial
    exact hxN
  rw [eq_top_iff]; intro x _
  have hxsum : x = ∑ i : Fin k, PiLp.single 2 i (x i) := by ext r; simp
  rw [hxsum]; exact M.sum_mem fun i _ ↦ hsingle_mem i (x i)

/-- If `v` has cyclic range for `π` (`k > 0`), then `w := (√k)⁻¹ • v` is cyclic for the matrix
amplification `π.matrixRep k`, realizes `matrixPairing k (repType π v)` as a vector state, and
the GNS representation of the paired positive functional is unitarily equivalent to
`π.matrixRep k`. -/
theorem dilation_matrix_dilation {k : ℕ} (hk : 0 < k) (π : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) (hcyc : π.IsCyclicSet (Set.range v.ofLp)) :
    let w : PiLp 2 (fun _ : Fin k ↦ H) := ((Real.sqrt k : ℂ)⁻¹) • v
    (π.matrixRep k).IsCyclicSet {w} ∧
      (∀ a : CStarMatrix (Fin k) (Fin k) A,
        matrixPairing k (ofWeakMatrixMap (repType π v)) a = ⟪w, π.matrixRep k a w⟫_ℂ) ∧
      StarAlgHom.RepEquiv
        (pairingPosLinearMap hk (repType_mem_cpCone π v)).gnsStarAlgHom
        (π.matrixRep k) := by
  intro w
  have hwcyc := isCyclicSet_matrixRep_of_isCyclicSet hk π v hcyc
  have hpair := fun a ↦ matrixPairing_repType_eq_inner_scaled π v a
  refine ⟨hwcyc, hpair, ?_⟩
  rw [StarAlgHom.repEquiv_iff]
  let ω := pairingPosLinearMap hk (repType_mem_cpCone π v)
  have hdense := denseRange_apply_of_isCyclicSet_singleton (π.matrixRep k) w hwcyc
  exact ⟨ω.gnsEquiv (π.matrixRep k).toNonUnitalStarAlgHom w hdense (fun a ↦ (hpair a).symm),
    fun a x ↦ ω.gnsEquiv_intertwines_unital (π.matrixRep k) w hdense (fun a ↦ (hpair a).symm) a x⟩

/-- For `k > 0`, the pairing homeomorphism `matrixPairingHomeo hk` maps the completely positive
cone `cpCone A k` onto `posFunctionalCone (CStarMatrix (Fin k) (Fin k) A)`. -/
theorem matrixPairingHomeo_image_cpCone {k : ℕ} (hk : 0 < k) :
    matrixPairingHomeo (A := A) hk '' cpCone A k =
      posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
  ext ω; constructor
  · rintro ⟨φ, ⟨ψ, rfl⟩, rfl⟩ a ha
    rw [matrixPairingHomeo_apply, ofWeakMatrixMap_toWeakMatrixMap]
    exact matrixPairing_nonneg_of_cp hk ψ ha
  · intro hω
    let ωp : CStarMatrix (Fin k) (Fin k) A →ₚ[ℂ] ℂ :=
      { toLinearMap := (WeakDual.toStrongDual ω).toLinearMap
        monotone' := fun a b hab ↦ by
          have hpos : 0 ≤ ω (b - a) := hω (b - a) (sub_nonneg.mpr hab)
          have hlin : ω (b - a) = ω b - ω a := map_sub (WeakDual.toStrongDual ω) b a
          rw [hlin] at hpos; exact sub_nonneg.mp hpos }
    rcases StarAlgHom.exists_repEquiv_matrixRep hk ωp.gnsStarAlgHom with ⟨H₀, _, π, _, hEquiv⟩
    rw [StarAlgHom.repEquiv_iff] at hEquiv; rcases hEquiv with ⟨U, hU⟩
    let c : ℂ := (Real.sqrt k : ℝ)
    let v : PiLp 2 (fun _ : Fin k ↦ H₀) := c • (U ωp.gnsVector)
    refine ⟨repType π v, repType_mem_cpCone π v, weakDual_ext fun a ↦ ?_⟩
    rw [matrixPairingHomeo_apply, matrixPairing_repType_eq_inner_scaled]
    have hsqrt_ne : c ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
    have hscaled : c⁻¹ • v = U ωp.gnsVector := by
      dsimp only [v]; rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
    change ⟪c⁻¹ • v, π.matrixRep k a (c⁻¹ • v)⟫_ℂ = ω a
    rw [hscaled, ← hU a ωp.gnsVector, U.inner_map_map]
    have hgns := ωp.inner_gnsStarAlgHom_gnsVector 1 a
    rwa [map_one, one_apply_eq_self, star_one, one_mul] at hgns

theorem isClosed_cpCone {k : ℕ} (hk : 0 < k) : IsClosed (cpCone A k) := by
  have hpre : cpCone A k = (matrixPairingHomeo (A := A) hk) ⁻¹'
      posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
    rw [← matrixPairingHomeo_image_cpCone hk,
      Set.preimage_image_eq _ (matrixPairingHomeo hk).injective]
  rw [hpre]
  exact (isClosed_posFunctionalCone (CStarMatrix (Fin k) (Fin k) A)).preimage
    (matrixPairingHomeo hk).continuous

theorem convex_cpCone (k : ℕ) : Convex ℝ (cpCone A k) := by
  rintro _ ⟨ψ₁, rfl⟩ _ ⟨ψ₂, rfl⟩ a b ha hb _
  let ψ : A →CP CStarMatrix (Fin k) (Fin k) ℂ :=
    { toLinearMap := (a : ℂ) • ψ₁.toLinearMap + (b : ℂ) • ψ₂.toLinearMap
      map_cstarMatrix_nonneg' := fun n M hM ↦ by
        have heq : M.map ((a : ℂ) • ψ₁.toLinearMap + (b : ℂ) • ψ₂.toLinearMap) =
            (a : ℂ) • (M.map ψ₁) + (b : ℂ) • (M.map ψ₂) := by ext i j; rfl
        rw [heq]
        have hsmul : ∀ (r : ℝ) (_ : 0 ≤ r) (X : CStarMatrix (Fin n) (Fin n)
            (CStarMatrix (Fin k) (Fin k) ℂ)), 0 ≤ X → 0 ≤ (r : ℂ) • X := fun r hr X hX ↦ by
          rw [CStarMatrix.nonneg_iff_forall_sum_nonneg] at hX ⊢; intro x
          have hsum : ∑ i, ∑ j, star (x i) * ((r : ℂ) • X) i j * x j =
              r • ∑ i, ∑ j, star (x i) * X i j * x j := by
            simp only [CStarMatrix.smul_apply, ← Complex.coe_algebraMap, algebraMap_smul,
              mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
          rw [hsum]; exact smul_nonneg hr (hX x)
        exact add_nonneg (hsmul a ha _ (ψ₁.map_cstarMatrix_nonneg M hM))
          (hsmul b hb _ (ψ₂.map_cstarMatrix_nonneg M hM)) }
  refine ⟨ψ, weakMatrixMap_ext fun x i j ↦ ?_⟩
  have h2 : ofWeakMatrixMap (a • toWeakMatrixMap ψ₁.toContinuousLinearMap +
      b • toWeakMatrixMap ψ₂.toContinuousLinearMap) x = (a : ℂ) • ψ₁ x + (b : ℂ) • ψ₂ x := by
    rw [map_add, ofWeakMatrixMap_real_smul, ofWeakMatrixMap_real_smul]
    simp only [ofWeakMatrixMap_toWeakMatrixMap, add_apply, FunLike.coe_smul, Pi.smul_apply,
      CompletelyPositiveMap.toContinuousLinearMap_apply, ← Complex.coe_algebraMap,
      algebraMap_smul]
  exact congrArg (fun M : CStarMatrix (Fin k) (Fin k) ℂ ↦ CStarMatrix.ofMatrix.symm M i j) h2.symm

theorem convex_ucpSpace (k : ℕ) : Convex ℝ (ucpSpace A k) := by
  intro φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab
  refine ⟨convex_cpCone k hφ₁.1 hφ₂.1 ha hb hab, ?_⟩
  rw [map_add, ofWeakMatrixMap_real_smul, ofWeakMatrixMap_real_smul]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, hφ₁.2, hφ₂.2, ← add_smul, hab, one_smul]

theorem isClosed_ucpSpace {k : ℕ} (hk : 0 < k) : IsClosed (ucpSpace A k) := by
  have heq : ucpSpace A k = cpCone A k ∩ ⋂ i : Fin k, ⋂ j : Fin k,
      (fun φ : WeakMatrixMap A k ↦ (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ 1)) i j) ⁻¹'
        {(CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) ℂ)) i j} := by
    ext φ; simp only [mem_ucpSpace_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hcp, h1⟩ ↦ ⟨hcp, fun i j ↦ by rw [h1]⟩,
      fun ⟨hcp, he⟩ ↦ ⟨hcp, by ext i j; exact he i j⟩⟩
  rw [heq]
  exact (isClosed_cpCone hk).inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_singleton.preimage ((weakMatrixMap_continuous_iff.mp continuous_id) 1 i j))

theorem isCompact_ucpSpace {k : ℕ} (hk : 0 < k) : IsCompact (ucpSpace A k) := by
  have hsub : matrixPairingHomeo (A := A) hk '' ucpSpace A k ⊆
      TauCeti.stateSpace (CStarMatrix (Fin k) (Fin k) A) := by
    rintro _ ⟨φ, hφ, rfl⟩; rw [TauCeti.mem_stateSpace_iff_map_one]
    have hpos : matrixPairingHomeo hk φ ∈ posFunctionalCone (CStarMatrix (Fin k) (Fin k) A) := by
      rw [← matrixPairingHomeo_image_cpCone hk]; exact ⟨φ, hφ.1, rfl⟩
    refine ⟨mem_posFunctionalCone_iff.mp hpos, ?_⟩
    rw [matrixPairingHomeo_apply, matrixPairing_apply]
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hdiag : ∀ i : Fin k, ∑ j : Fin k,
        (CStarMatrix.ofMatrix.symm
          (ofWeakMatrixMap φ ((1 : CStarMatrix (Fin k) (Fin k) A) i j))) i j = 1 := by
      intro i; rw [Finset.sum_eq_single i]
      · rw [CStarMatrix.one_apply_eq i, hφ.2]; exact CStarMatrix.one_apply_eq i
      · intro j _ hj; rw [CStarMatrix.one_apply_ne hj.symm, map_zero]
        exact CStarMatrix.zero_apply i j
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum : ∑ i : Fin k, ∑ j : Fin k, (CStarMatrix.ofMatrix.symm
        (ofWeakMatrixMap φ (CStarMatrix.ofMatrix.symm
          (1 : CStarMatrix (Fin k) (Fin k) A) i j))) i j = k :=
      (Finset.sum_congr rfl fun i _ ↦ hdiag i).trans (by simp)
    rw [hsum, inv_mul_cancel₀ hk0]
  have hcomp_img : IsCompact (matrixPairingHomeo (A := A) hk '' ucpSpace A k) :=
    (TauCeti.isCompact_stateSpace (A := CStarMatrix (Fin k) (Fin k) A)).of_isClosed_subset
      ((matrixPairingHomeo hk).isClosed_image.mpr (isClosed_ucpSpace hk)) hsub
  have hpre : ucpSpace A k = (matrixPairingHomeo (A := A) hk).symm ''
      (matrixPairingHomeo (A := A) hk '' ucpSpace A k) := by rw [← Set.image_comp]; simp
  rw [hpre]; exact hcomp_img.image (matrixPairingHomeo hk).symm.continuous

/-! #### Canonical Minimal Dilation -/

/-- The operator-valued completely positive map `A →CP B(ℂ^k)` corresponding to
`φ ∈ cpCone A k`. -/
noncomputable def matrixCPToOperatorCP {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    A →CP (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)) :=
  compStarAlgHomCP (cstarMatrixToEuclideanCLM k).toStarAlgHom.toNonUnitalStarAlgHom hφ.choose

theorem matrixCPToOperatorCP_def {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) (a : A) :
    matrixCPToOperatorCP hφ a = Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ)
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) := by
  have h1 : matrixCPToOperatorCP hφ a = cstarMatrixToEuclideanCLM k (hφ.choose a) := rfl
  have h2 : hφ.choose a = ofWeakMatrixMap φ a := by
    have hc := congrArg (fun ψ : WeakMatrixMap A k ↦ ofWeakMatrixMap ψ a) hφ.choose_spec
    simpa [CompletelyPositiveMap.toContinuousLinearMap_apply] using hc
  rw [h1, h2]; simp only [cstarMatrixToEuclideanCLM, StarAlgEquiv.trans_apply]; congr 1

@[simp] theorem matrixCPToOperatorCP_apply_entry {k : ℕ} {φ : WeakMatrixMap A k}
    (hφ : φ ∈ cpCone A k) (a : A) (i j : Fin k) :
    ⟪EuclideanSpace.single i (1 : ℂ),
      matrixCPToOperatorCP hφ a (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j := by
  rw [matrixCPToOperatorCP_def, inner_single_toEuclideanCLM_single]

/-- The canonical minimal dilation Hilbert space of `φ ∈ cpCone A k`, built via Stinespring
dilation of `matrixCPToOperatorCP hφ`. -/
abbrev minDilationSpace {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) : Type u :=
  (matrixCPToOperatorCP hφ).StinespringSpace

/-- The canonical minimal dilation $\ast$-representation of `φ ∈ cpCone A k`. -/
noncomputable def minDilationRep {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    A →⋆ₐ[ℂ] (minDilationSpace hφ →L[ℂ] minDilationSpace hφ) :=
  (matrixCPToOperatorCP hφ).stinespringRep

/-- The canonical minimal dilation `k`-tuple of vectors for `φ ∈ cpCone A k`. -/
noncomputable def minDilationTuple {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    PiLp 2 (fun _ : Fin k ↦ minDilationSpace hφ) :=
  WithLp.toLp 2 fun i : Fin k ↦
    (matrixCPToOperatorCP hφ).stinespringOp (EuclideanSpace.single i 1)

/-- Definitional unfolding of `CStarAlgebra.minDilationTuple`. -/
theorem minDilationTuple_def {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    minDilationTuple hφ = WithLp.toLp 2 fun i : Fin k ↦
      (matrixCPToOperatorCP hφ).stinespringOp (EuclideanSpace.single i 1) := by rfl

theorem minDilationRep_def {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    minDilationRep hφ = (matrixCPToOperatorCP hφ).stinespringRep := by rfl

@[simp] theorem minDilationTuple_apply {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    (i : Fin k) :
    minDilationTuple hφ i =
      (matrixCPToOperatorCP hφ).stinespringOp (EuclideanSpace.single i 1) := by rfl

theorem repType_minDilation {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    repType (minDilationRep hφ) (minDilationTuple hφ) = φ := by
  apply weakMatrixMap_ext; intro a i j
  rw [repType_apply_entry, minDilationTuple_apply, minDilationTuple_apply, minDilationRep_def,
    ← ContinuousLinearMap.adjoint_inner_right]
  have h1 : (matrixCPToOperatorCP hφ).stinespringOp.adjoint
      ((matrixCPToOperatorCP hφ).stinespringRep a
        ((matrixCPToOperatorCP hφ).stinespringOp (EuclideanSpace.single j 1))) =
      matrixCPToOperatorCP hφ a (EuclideanSpace.single j 1) :=
    DFunLike.congr_fun
      ((matrixCPToOperatorCP hφ).stinespringOp_adjoint_comp_stinespringRep_comp_stinespringOp a)
      (EuclideanSpace.single j 1)
  rw [h1, matrixCPToOperatorCP_apply_entry]

theorem isCyclicSet_minDilation {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    (minDilationRep hφ).IsCyclicSet (Set.range (minDilationTuple hφ).ofLp) := by
  rw [StarAlgHom.isCyclicSet_iff]
  have hsub : Set.range (matrixCPToOperatorCP hφ).toStinespringSpace ⊆
      (Submodule.span ℂ (⋃ a : A, minDilationRep hφ a ''
        Set.range (minDilationTuple hφ).ofLp) : Set (minDilationSpace hφ)) := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul a ξ =>
      rw [euclideanSpace_eq_sum_single ξ, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, map_smul]
      refine Submodule.smul_mem _ (ξ j) ?_
      rw [← (matrixCPToOperatorCP hφ).stinespringRep_apply_stinespringOp]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨a, minDilationTuple hφ j, ⟨j, rfl⟩, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  exact (matrixCPToOperatorCP hφ).denseRange_toStinespringSpace.mono hsub

theorem separableSpace_minDilationSpace [TopologicalSpace.SeparableSpace A]
    {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k) :
    TopologicalSpace.SeparableSpace (minDilationSpace hφ) := by
  let evalMap : (Fin k → A) → minDilationSpace hφ :=
    fun f ↦ ∑ j : Fin k, minDilationRep hφ (f j) (minDilationTuple hφ j)
  have hcont : Continuous evalMap :=
    continuous_sum_finset Finset.univ _ fun j _ ↦
      ((ContinuousLinearMap.apply ℂ (minDilationSpace hφ) (minDilationTuple hφ j)).continuous.comp
        (NonUnitalStarAlgHom.toContinuousLinearMap
          (minDilationRep hφ).toNonUnitalStarAlgHom).continuous).comp (continuous_apply j)
  have hdense : DenseRange evalMap := by
    have hsub : Set.range (matrixCPToOperatorCP hφ).toStinespringSpace ⊆ Set.range evalMap := by
      rintro _ ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul a ξ =>
        refine ⟨fun j ↦ ξ j • a, ?_⟩
        conv_rhs => rw [euclideanSpace_eq_sum_single ξ, TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← TensorProduct.smul_tmul,
          ← (matrixCPToOperatorCP hφ).stinespringRep_apply_stinespringOp]; rfl
      | add x y hx hy =>
        rcases hx with ⟨fx, hfx⟩; rcases hy with ⟨fy, hfy⟩
        exact ⟨fx + fy, by simp only [evalMap, Pi.add_apply, map_add, add_apply,
          Finset.sum_add_distrib, hfx, hfy]⟩
    exact (matrixCPToOperatorCP hφ).denseRange_toStinespringSpace.mono hsub
  exact hdense.separableSpace hcont

omit [PartialOrder A] [StarOrderedRing A] in
private lemma stinespringIsMinimal_of_isCyclicSet {k : ℕ}
    {Φ : A →ₗ[ℂ] (EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))}
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hcomp : ∀ a : A, (tupleOp v).adjoint.comp ((π a).comp (tupleOp v)) = Φ a)
    (hcyc : π.IsCyclicSet (Set.range v.ofLp)) :
    (⟨H, π, tupleOp v, hcomp⟩ : StinespringDilation.{v} Φ).IsMinimal := by
  rw [StinespringDilation.isMinimal_iff]; rw [StarAlgHom.isCyclicSet_iff] at hcyc
  have hsub : Submodule.span ℂ (⋃ a : A, π a '' Set.range v.ofLp) ≤
      Submodule.span ℂ {η : H | ∃ (a : A) (ξ : EuclideanSpace ℂ (Fin k)),
        π a (tupleOp v ξ) = η} := by
    rw [Submodule.span_le]; rintro η hη
    rcases Set.mem_iUnion.mp hη with ⟨a, _, ⟨j, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a, EuclideanSpace.single j (1 : ℂ), by rw [tupleOp_single]⟩
  exact hcyc.mono hsub

/-- Uniqueness of minimal dilations up to unitary equivalence intertwining the representation and
sending the canonical cyclic `k`-tuple to `v`. -/
theorem minDilation_unique {k : ℕ} {φ : WeakMatrixMap A k} (hφ : φ ∈ cpCone A k)
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (hrep : repType π v = φ) (hcyc : π.IsCyclicSet (Set.range v.ofLp)) :
    ∃ U : minDilationSpace hφ ≃ₗᵢ[ℂ] H,
      (∀ (a : A) (x : minDilationSpace hφ), U (minDilationRep hφ a x) = π a (U x)) ∧
        (∀ i : Fin k, U (minDilationTuple hφ i) = v i) := by
  let Φ := matrixCPToOperatorCP hφ
  have hcomp₂ : ∀ a : A, (tupleOp v).adjoint.comp ((π a).comp (tupleOp v)) = Φ.toLinearMap a := by
    intro a; refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [euclideanSpace_eq_sum_single y, euclideanSpace_eq_sum_single x, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum, inner_sum, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, inner_smul_left, inner_smul_right]; congr 2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, tupleOp_single, tupleOp_single]
    have h1 : (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ a)) i j = ⟪v i, π a (v j)⟫_ℂ := by
      rw [← hrep, repType_apply_entry]
    rw [← h1]; exact (matrixCPToOperatorCP_apply_entry hφ a i j).symm
  let D₁ : StinespringDilation.{u} Φ.toLinearMap := Φ.stinespringDilation
  let D₂ : StinespringDilation.{v} Φ.toLinearMap := ⟨H, π, tupleOp v, hcomp₂⟩
  have hD₁ : D₁.IsMinimal := by
    rw [StinespringDilation.isMinimal_iff_denseRange_evalTensor]
    have heq : D₁.evalTensor = Φ.toStinespringSpace := by
      apply TensorProduct.ext'; intro a ξ
      rw [StinespringDilation.evalTensor_tmul]; exact Φ.stinespringRep_apply_stinespringOp a ξ
    rw [heq]; exact Φ.denseRange_toStinespringSpace
  have hD₂ : D₂.IsMinimal := stinespringIsMinimal_of_isCyclicSet π v hcomp₂ hcyc
  refine ⟨StinespringDilation.minimalEquiv hD₁ hD₂,
    fun a x ↦ StinespringDilation.minimalEquiv_apply_rep hD₁ hD₂ a x, fun i ↦ ?_⟩
  rw [minDilationTuple_apply]
  exact (StinespringDilation.minimalEquiv_apply_op hD₁ hD₂
    (EuclideanSpace.single i (1 : ℂ))).trans (tupleOp_single v i)

end RepType

end CStarAlgebra

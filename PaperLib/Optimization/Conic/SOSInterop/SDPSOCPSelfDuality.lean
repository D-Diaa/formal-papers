module

public import TauCeti.Analysis.Convex.Cone.PositiveDual
public import TauCeti.Analysis.Convex.Cone.InfDist
public import TauCeti.Analysis.Convex.Cone.StrictInward
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.LorentzJordan
public import PaperLib.Optimization.Conic.Duality
public import PaperLib.Optimization.Conic.DualityGap

/-!
# Semidefinite and Lorentz Conic Self-Duality, Order, and Slater Duality Bridges

This module bridges `PaperLib`'s symmetric-matrix semidefinite cone (`ProperCone.psdCone`),
Lorentz/second-order cones (`ProperCone.secondOrderCone`, `ProperCone.lorentzCone`), and conic
duality framework (`ProperCone.Duality`, `ProperCone.DualityGap`) with `TauCeti`'s ordered
topological vector space and cone-geometry libraries (`TauCeti.Analysis.Convex.Cone.PositiveDual`,
`TauCeti.Analysis.Convex.Cone.InfDist`, `TauCeti.Analysis.Convex.Cone.StrictInward`).

## Main declarations

- `Optimization.Conic.SOSInterop.LoewnerSymm`: the Loewner-ordered real Hilbert space of
  symmetric matrices, equipping `Matrix.SymmFrobenius n` with the closed PSD cone partial order
  without declaring orphan instances on upstream types.
- `Optimization.Conic.SOSInterop.loewnerSymm_le_iff_forall_psd_inner_le` and
  `Optimization.Conic.SOSInterop.loewnerSymm_tendsto_iff_forall_psd_inner`: order and convergence
  characterizations via `TauCeti.le_iff_forall_monotone_dual_le` and
  `TauCeti.tendsto_iff_forall_monotone_dual`.
- `Optimization.Conic.SOSInterop.psdCone_selfDual_tauCetiPositiveDual`: unified Frobenius
  self-duality, positive-definite interior, `TauCeti.strictInwardCone`, `TauCeti.PositiveDual`,
  and Fejér trace-orthogonality bridge for `ProperCone.psdCone`.
- `Optimization.Conic.SOSInterop.socArrowSymm`, `Optimization.Conic.SOSInterop.socArrowSymmCLM`,
  and `Optimization.Conic.SOSInterop.lorentzCone_selfDual_and_sdpEmbedding`: Euclidean self-duality
  and canonical arrow-matrix Schur-complement embedding `𝒦₂ⁿ⁺¹ ↪ 𝕊₊ⁿ⁺¹`.
- `Optimization.Conic.SOSInterop.dotProduct_eq_zero_iff_socJordanMul_eq_zero`: Lorentz-cone
  Euclidean–Jordan complementary slackness.
- `Optimization.Conic.SOSInterop.sdp_slater_zeroDualityGap_complementarySlackness`: zero-gap
  primal–dual SDP strong duality and Fejér matrix complementary slackness under strict interior
  (Slater) feasibility, together with explicit 2×2 attainment and 3×3 gap witnesses.
-/

public section

open Filter Topology Metric

namespace Optimization.Conic.SOSInterop

/-! ### 1. Loewner-ordered symmetric matrices and `TauCeti.PositiveDual` bridge -/

/-- The space of real symmetric `n × n` matrices equipped with the Frobenius inner product and
the closed Loewner partial order `A ≤ B ↔ B - A ∈ ProperCone.psdCone n`. -/
structure LoewnerSymm (n : Type*) where
  /-- The underlying Frobenius-normed real symmetric matrix. -/
  toSymm : Matrix.SymmFrobenius n

namespace LoewnerSymm

section Algebra
variable {n : Type*}

@[ext] theorem ext {A B : LoewnerSymm n} (h : A.toSymm = B.toSymm) : A = B := by
  cases A; cases B; simpa using h

lemma toSymm_injective : Function.Injective (toSymm (n := n)) := fun _ _ h ↦ ext h

/-- Wrap a `Matrix.SymmFrobenius n` element into the Loewner-ordered space `LoewnerSymm n`. -/
@[expose] def ofSymm (X : Matrix.SymmFrobenius n) : LoewnerSymm n := ⟨X⟩

lemma ofSymm_def (X : Matrix.SymmFrobenius n) : ofSymm X = ⟨X⟩ := rfl

@[simp, grind =] lemma toSymm_ofSymm (X : Matrix.SymmFrobenius n) : (ofSymm X).toSymm = X := rfl

@[simp, grind =] lemma ofSymm_toSymm (A : LoewnerSymm n) : ofSymm A.toSymm = A := rfl

instance instZero : Zero (LoewnerSymm n) := ⟨⟨0⟩⟩

instance instAdd : Add (LoewnerSymm n) := ⟨fun A B ↦ ⟨A.toSymm + B.toSymm⟩⟩

instance instNeg : Neg (LoewnerSymm n) := ⟨fun A ↦ ⟨-A.toSymm⟩⟩

instance instSub : Sub (LoewnerSymm n) := ⟨fun A B ↦ ⟨A.toSymm - B.toSymm⟩⟩

instance instSMulNat : SMul ℕ (LoewnerSymm n) := ⟨fun k A ↦ ⟨k • A.toSymm⟩⟩

instance instSMulInt : SMul ℤ (LoewnerSymm n) := ⟨fun k A ↦ ⟨k • A.toSymm⟩⟩

instance instSMulReal : SMul ℝ (LoewnerSymm n) := ⟨fun c A ↦ ⟨c • A.toSymm⟩⟩

@[simp, grind =] lemma toSymm_zero : (0 : LoewnerSymm n).toSymm = 0 := rfl

@[simp, grind =] lemma toSymm_add (A B : LoewnerSymm n) :
    (A + B).toSymm = A.toSymm + B.toSymm := rfl

@[simp, grind =] lemma toSymm_neg (A : LoewnerSymm n) : (-A).toSymm = -A.toSymm := rfl

@[simp, grind =] lemma toSymm_sub (A B : LoewnerSymm n) :
    (A - B).toSymm = A.toSymm - B.toSymm := rfl

@[simp, grind =] lemma toSymm_smul (c : ℝ) (A : LoewnerSymm n) :
    (c • A).toSymm = c • A.toSymm := rfl

instance instAddCommGroup : AddCommGroup (LoewnerSymm n) :=
  toSymm_injective.addCommGroup toSymm rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ (LoewnerSymm n) :=
  toSymm_injective.module ℝ
    { toFun := toSymm, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Canonical linear equivalence `LoewnerSymm n ≃ₗ[ℝ] Matrix.SymmFrobenius n`. -/
@[expose] def linearEquiv (n : Type*) : LoewnerSymm n ≃ₗ[ℝ] Matrix.SymmFrobenius n where
  toFun := toSymm
  invFun := ofSymm
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma linearEquiv_apply (A : LoewnerSymm n) : linearEquiv n A = A.toSymm := rfl

@[simp] lemma linearEquiv_symm_apply (X : Matrix.SymmFrobenius n) :
    (linearEquiv n).symm X = ofSymm X := rfl

instance instFiniteDimensional [Finite n] : FiniteDimensional ℝ (LoewnerSymm n) :=
  (linearEquiv n).symm.finiteDimensional

end Algebra

section InnerOrder
variable {n : Type*} [Fintype n]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LoewnerSymm n) :=
  NormedAddCommGroup.induced (LoewnerSymm n) (Matrix.SymmFrobenius n)
    (linearEquiv n).toAddMonoidHom toSymm_injective

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (LoewnerSymm n) where
  norm_smul_le r A := norm_smul_le r A.toSymm
  inner A B := inner ℝ A.toSymm B.toSymm
  norm_sq_eq_re_inner A := InnerProductSpace.norm_sq_eq_re_inner A.toSymm
  conj_inner_symm A B := InnerProductSpace.conj_inner_symm A.toSymm B.toSymm
  add_left A B C := InnerProductSpace.add_left A.toSymm B.toSymm C.toSymm
  smul_left A B r := real_inner_smul_left A.toSymm B.toSymm r

@[simp, grind =] lemma inner_eq (A B : LoewnerSymm n) :
    inner ℝ A B = inner ℝ A.toSymm B.toSymm := rfl

@[simp, grind =] lemma norm_eq (A : LoewnerSymm n) : ‖A‖ = ‖A.toSymm‖ := rfl

end InnerOrder

/-- Canonical linear isometry equivalence `LoewnerSymm n ≃ₗᵢ[ℝ] Matrix.SymmFrobenius n`. -/
@[expose] def toSymmLI (n : Type*) [Fintype n] :
    LoewnerSymm n ≃ₗᵢ[ℝ] Matrix.SymmFrobenius n where
  toLinearEquiv := linearEquiv n
  norm_map' _ := rfl

@[simp] lemma toSymmLI_apply {n : Type*} [Fintype n] (A : LoewnerSymm n) :
    toSymmLI n A = A.toSymm := rfl

@[simp] lemma toSymmLI_symm_apply {n : Type*} [Fintype n] (X : Matrix.SymmFrobenius n) :
    (toSymmLI n).symm X = ofSymm X := rfl

lemma continuous_toSymm {n : Type*} [Fintype n] : Continuous (toSymm (n := n)) :=
  (toSymmLI n).continuous

lemma continuous_ofSymm {n : Type*} [Fintype n] : Continuous (ofSymm (n := n)) :=
  (toSymmLI n).symm.continuous

section LoewnerOrder
variable {n : Type*} [Fintype n]

instance instPartialOrder : PartialOrder (LoewnerSymm n) where
  le A B := B.toSymm - A.toSymm ∈ ProperCone.psdCone n
  le_refl A := by simp
  le_trans A B C hAB hBC := by
    have hsum : (C.toSymm - B.toSymm) + (B.toSymm - A.toSymm) ∈ ProperCone.psdCone n :=
      (ProperCone.psdCone n).add_mem hBC hAB
    simpa [sub_add_sub_cancel] using hsum
  le_antisymm A B hAB hBA := by
    have hneg : -(B.toSymm - A.toSymm) ∈ ProperCone.psdCone n := by
      simpa [neg_sub] using hBA
    have h0 : B.toSymm - A.toSymm = 0 := ProperCone.isSalient_psdCone n hAB hneg
    exact ext (sub_eq_zero.mp h0).symm

lemma le_def (A B : LoewnerSymm n) :
    (A ≤ B) = (B.toSymm - A.toSymm ∈ ProperCone.psdCone n) := rfl

@[simp, grind =] lemma le_iff {A B : LoewnerSymm n} :
    A ≤ B ↔ B.toSymm - A.toSymm ∈ ProperCone.psdCone n := .rfl

@[grind =] lemma nonneg_iff {A : LoewnerSymm n} :
    0 ≤ A ↔ A.toSymm ∈ ProperCone.psdCone n := by
  simp [le_iff]

lemma le_iff_posSemidef {A B : LoewnerSymm n} :
    A ≤ B ↔ (B.toSymm - A.toSymm).toMatrix.PosSemidef := by
  rw [le_iff, ProperCone.mem_psdCone_iff]

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (LoewnerSymm n) where
  add_le_add_left A B hAB C := by
    simpa [le_iff, add_sub_add_left_eq_sub] using hAB

instance instPosSMulMono : PosSMulMono ℝ (LoewnerSymm n) where
  smul_le_smul_of_nonneg_left c hc A B hAB := by
    have hmem : c • (B.toSymm - A.toSymm) ∈ ProperCone.psdCone n := by
      rw [ProperCone.mem_psdCone_iff, map_smul]
      exact (ProperCone.mem_psdCone_iff.mp hAB).smul hc
    simpa [le_iff, smul_sub] using hmem

instance instOrderClosedTopology : OrderClosedTopology (LoewnerSymm n) where
  isClosed_le' := by
    have hcont : Continuous (fun p : LoewnerSymm n × LoewnerSymm n ↦ p.2.toSymm - p.1.toSymm) :=
      (continuous_toSymm.comp continuous_snd).sub (continuous_toSymm.comp continuous_fst)
    exact (ProperCone.psdCone n).isClosed.preimage hcont

end LoewnerOrder
end LoewnerSymm

section PositiveDualBridge
variable {n : Type*} [Fintype n]

/-- A continuous linear functional on `Matrix.SymmFrobenius n` is nonnegative on
`ProperCone.psdCone n` if and only if its Riesz representative belongs to `ProperCone.psdCone n`. -/
theorem strongDual_nonneg_psdCone_iff_riesz_mem
    {φ : StrongDual ℝ (Matrix.SymmFrobenius n)} :
    (∀ X ∈ ProperCone.psdCone n, 0 ≤ φ X) ↔
      (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n)).symm φ ∈ ProperCone.psdCone n := by
  let C : Matrix.SymmFrobenius n := (InnerProductSpace.toDual ℝ (Matrix.SymmFrobenius n)).symm φ
  have hφ : ∀ X, φ X = inner ℝ C X := fun X ↦ by simp [C]
  rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
  refine ⟨fun h X hX ↦ ?_, fun h X hX ↦ ?_⟩
  · simpa [hφ X] using h X hX
  · simpa [hφ X] using h X hX

/-- A continuous linear functional on `LoewnerSymm n` is monotone for the Loewner order if and
only if its Riesz representative has underlying matrix in `ProperCone.psdCone n`. -/
theorem monotone_strongDual_loewnerSymm_iff {φ : StrongDual ℝ (LoewnerSymm n)} :
    Monotone φ ↔
      ((InnerProductSpace.toDual ℝ (LoewnerSymm n)).symm φ).toSymm ∈ ProperCone.psdCone n := by
  let C : LoewnerSymm n := (InnerProductSpace.toDual ℝ (LoewnerSymm n)).symm φ
  have hφ : ∀ A, φ A = inner ℝ C.toSymm A.toSymm := fun A ↦ by
    simp [C, ← LoewnerSymm.inner_eq]
  rw [monotone_iff_map_nonneg φ, ProperCone.mem_psdCone_iff_forall_inner_nonneg]
  refine ⟨fun h X hX ↦ ?_, fun h A hA ↦ ?_⟩
  · have h0 : (0 : LoewnerSymm n) ≤ LoewnerSymm.ofSymm X := LoewnerSymm.nonneg_iff.mpr hX
    simpa [hφ] using h (LoewnerSymm.ofSymm X) h0
  · simpa [hφ] using h A.toSymm (LoewnerSymm.nonneg_iff.mp hA)

/-- Loewner order characterization via `TauCeti.le_iff_forall_monotone_dual_le` and Frobenius
self-duality: `A ≤ B` iff `⟨C, A⟩ ≤ ⟨C, B⟩` for all `C ∈ ProperCone.psdCone n`. -/
theorem loewnerSymm_le_iff_forall_psd_inner_le {A B : LoewnerSymm n} :
    A ≤ B ↔ ∀ C ∈ ProperCone.psdCone n, inner ℝ C A.toSymm ≤ inner ℝ C B.toSymm := by
  rw [TauCeti.le_iff_forall_monotone_dual_le]
  refine ⟨fun h C hC ↦ ?_, fun h φ hφ ↦ ?_⟩
  · let φ : StrongDual ℝ (LoewnerSymm n) :=
      InnerProductSpace.toDual ℝ (LoewnerSymm n) (LoewnerSymm.ofSymm C)
    have hmon : Monotone φ := monotone_strongDual_loewnerSymm_iff.mpr (by simpa [φ] using hC)
    simpa [φ] using h φ hmon
  · let C := (InnerProductSpace.toDual ℝ (LoewnerSymm n)).symm φ
    have hC : C.toSymm ∈ ProperCone.psdCone n := monotone_strongDual_loewnerSymm_iff.mp hφ
    have hφ_eq : ∀ Z, φ Z = inner ℝ C.toSymm Z.toSymm := fun Z ↦ by
      simp [C, ← LoewnerSymm.inner_eq]
    rw [hφ_eq A, hφ_eq B]
    exact h C.toSymm hC

/-- Convergence in the finite-dimensional Loewner space `LoewnerSymm n` is detected by Frobenius
inner products with all PSD matrices, via `TauCeti.tendsto_iff_forall_monotone_dual`. -/
theorem loewnerSymm_tendsto_iff_forall_psd_inner {α : Type*} {l : Filter α}
    {f : α → LoewnerSymm n} {c : LoewnerSymm n} :
    Tendsto f l (𝓝 c) ↔
      ∀ C ∈ ProperCone.psdCone n,
        Tendsto (fun a ↦ inner ℝ C (f a).toSymm) l (𝓝 (inner ℝ C c.toSymm)) := by
  rw [TauCeti.tendsto_iff_forall_monotone_dual]
  refine ⟨fun h C hC ↦ ?_, fun h φ hφ ↦ ?_⟩
  · let φ : StrongDual ℝ (LoewnerSymm n) :=
      InnerProductSpace.toDual ℝ (LoewnerSymm n) (LoewnerSymm.ofSymm C)
    have hmon : Monotone φ := monotone_strongDual_loewnerSymm_iff.mpr (by simpa [φ] using hC)
    simpa [φ] using h φ hmon
  · let C := (InnerProductSpace.toDual ℝ (LoewnerSymm n)).symm φ
    have hC : C.toSymm ∈ ProperCone.psdCone n := monotone_strongDual_loewnerSymm_iff.mp hφ
    have hφ_eq : ∀ Z, φ Z = inner ℝ C.toSymm Z.toSymm := fun Z ↦ by
      simp [C, ← LoewnerSymm.inner_eq]
    simpa only [hφ_eq] using h C.toSymm hC

end PositiveDualBridge

/-! ### 2. `TauCeti.StrictInward`, `TauCeti.InfDist`, Fejér trace theorem, and PSD bridge -/

section PSDStrictInwardInfDist
variable {n : Type*} [Fintype n]

/-- For `X ∈ ProperCone.psdCone n`, `V` belongs to `TauCeti.strictInwardCone (psdCone n) X` if
and only if `X + t • V` is positive definite for some `t > 0`. -/
theorem mem_strictInwardCone_psdCone_iff {X V : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) :
    V ∈ TauCeti.strictInwardCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) X ↔
      ∃ t : ℝ, 0 < t ∧ (X + t • V).toMatrix.PosDef := by
  rw [(ProperCone.psdCone n).convex.mem_strictInwardCone_iff hX]
  simp only [ProperCone.mem_interior_psdCone_iff]

/-- `0` lies in `TauCeti.strictInwardCone (psdCone n) X` if and only if `X` is positive definite. -/
theorem zero_mem_strictInwardCone_psdCone_iff {X : Matrix.SymmFrobenius n} :
    (0 : Matrix.SymmFrobenius n) ∈
      TauCeti.strictInwardCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) X ↔
        X.toMatrix.PosDef := by
  rw [TauCeti.zero_mem_strictInwardCone_iff, ProperCone.mem_interior_psdCone_iff]

/-- The strict inward cone of `ProperCone.psdCone n` at the origin coincides with its interior
(the open positive-definite cone). -/
theorem strictInwardCone_psdCone_zero :
    TauCeti.strictInwardCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) 0 =
      interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
  ext V
  rw [mem_strictInwardCone_psdCone_iff (ProperCone.psdCone n).zero_mem,
    ProperCone.mem_interior_psdCone_iff]
  refine ⟨fun ⟨t, ht, hpos⟩ ↦ ?_, fun hV ↦ ⟨1, one_pos, by simpa using hV⟩⟩
  have h1 : (t • V).toMatrix.PosDef := by simpa using hpos
  have h2 : t⁻¹ • (t • V) ∈ interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) := by
    rw [ProperCone.mem_interior_psdCone_iff, map_smul]
    exact h1.smul (inv_pos.mpr ht)
  simpa [inv_smul_smul₀ ht.ne', ProperCone.mem_interior_psdCone_iff] using h2

/-- The Frobenius metric distance from `A` to `ProperCone.psdCone n` equals `‖A.negPart‖`. -/
theorem infDist_psdCone_eq_norm_negPart (A : Matrix.SymmFrobenius n) :
    infDist A (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) = ‖A.negPart‖ := by
  rw [← ProperCone.norm_sub_psdCone_proj A, ProperCone.norm_sub_proj_eq_iInf,
    Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]

/-- Subadditivity of distance to the PSD cone via `AddSubmonoidClass.infDist_add_le`. -/
theorem infDist_psdCone_add_le (A B : Matrix.SymmFrobenius n) :
    infDist (A + B) (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ≤
      infDist A (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) +
      infDist B (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
  AddSubmonoidClass.infDist_add_le (ProperCone.psdCone n).toPointedCone A B

/-- Positive homogeneity of distance to the PSD cone via `PointedCone.infDist_smul`. -/
theorem infDist_psdCone_smul {c : ℝ} (hc : 0 ≤ c) (A : Matrix.SymmFrobenius n) :
    infDist (c • A) (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) =
      c * infDist A (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) :=
  PointedCone.infDist_smul (C := (ProperCone.psdCone n).toPointedCone) hc A

/-- **Fejér Trace Theorem**: for PSD matrices `X, S ∈ ProperCone.psdCone n`, vanishing of the
Frobenius inner product `⟨X, S⟩ = tr(X S)` is equivalent to simultaneous matrix annihilation
`X S = 0` and `S X = 0`. -/
theorem fejer_trace_eq_zero_iff {X S : Matrix.SymmFrobenius n}
    (hX : X ∈ ProperCone.psdCone n) (hS : S ∈ ProperCone.psdCone n) :
    inner ℝ X S = 0 ↔ X.toMatrix * S.toMatrix = 0 ∧ S.toMatrix * X.toMatrix = 0 := by
  rw [ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS,
    Matrix.SymmFrobenius.toMatrix_mul_eq_zero_comm X S, and_self]

end PSDStrictInwardInfDist

/-- **PSD Self-Duality, `TauCeti.PositiveDual`, `StrictInward`, and Fejér Trace Bridge**:
unifies Frobenius self-duality `𝕊₊ⁿ* = 𝕊₊ⁿ`, positive-definite interior characterization,
`TauCeti.strictInwardCone` strict-feasibility characterization, `TauCeti.PositiveDual` monotone
functional order determination on `LoewnerSymm n`, and Fejér trace complementarity. -/
theorem psdCone_selfDual_tauCetiPositiveDual (n : Type*) [Fintype n] :
    ProperCone.innerDual (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) =
        ProperCone.psdCone n ∧
    (∀ X : Matrix.SymmFrobenius n,
      X ∈ interior (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) ↔ X.toMatrix.PosDef) ∧
    (∀ X : Matrix.SymmFrobenius n,
      (0 : Matrix.SymmFrobenius n) ∈
        TauCeti.strictInwardCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) X ↔
          X.toMatrix.PosDef) ∧
    (∀ A B : LoewnerSymm n,
      A ≤ B ↔ ∀ φ : StrongDual ℝ (LoewnerSymm n), Monotone φ → φ A ≤ φ B) ∧
    (∀ X S : Matrix.SymmFrobenius n,
      X ∈ ProperCone.psdCone n → S ∈ ProperCone.psdCone n →
        (inner ℝ X S = 0 ↔ X.toMatrix * S.toMatrix = 0)) :=
  ⟨ProperCone.innerDual_psdCone n,
   fun _ ↦ ProperCone.mem_interior_psdCone_iff,
   fun _ ↦ zero_mem_strictInwardCone_psdCone_iff,
   fun _ _ ↦ TauCeti.le_iff_forall_monotone_dual_le,
   fun _ _ hX hS ↦ ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hX hS⟩

/-! ### 3. Lorentz/SOCP self-duality, `StrictInward`/`InfDist`, and arrow-matrix SDP embedding -/

section LorentzArrowEmbedding

/-- Canonical index equivalence `Unit ⊕ Fin n ≃ Fin (n + 1)` mapping `inl () ↦ 0` and
`inr i ↦ i.succ`. -/
@[expose] def socIndexEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun s := s.elim (fun _ ↦ 0) Fin.succ
  invFun i := Fin.cases (Sum.inl ()) Sum.inr i
  left_inv s := by cases s with | inl u => cases u; rfl | inr i => rfl
  right_inv i := Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =] lemma socIndexEquiv_inl (n : ℕ) : socIndexEquiv n (Sum.inl ()) = 0 := rfl

@[simp, grind =] lemma socIndexEquiv_inr (n : ℕ) (i : Fin n) :
    socIndexEquiv n (Sum.inr i) = i.succ := rfl

@[simp, grind =] lemma socIndexEquiv_symm_zero (n : ℕ) :
    (socIndexEquiv n).symm 0 = Sum.inl () := rfl

@[simp, grind =] lemma socIndexEquiv_symm_succ (n : ℕ) (i : Fin n) :
    (socIndexEquiv n).symm i.succ = Sum.inr i := rfl

/-- Symmetric Frobenius wrapper around the Lorentz arrow-head matrix `Matrix.socArrow x`. -/
@[expose] def socArrowSymm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Matrix.SymmFrobenius (Fin (n + 1)) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.socArrow x) (Matrix.socArrow_transpose x)

lemma socArrowSymm_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    socArrowSymm x =
      Matrix.SymmFrobenius.ofIsSymm (Matrix.socArrow x) (Matrix.socArrow_transpose x) := rfl

@[simp, grind =] lemma toMatrix_socArrowSymm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (socArrowSymm x).toMatrix = Matrix.socArrow x := rfl

lemma socArrow_apply_zero_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Matrix.socArrow x 0 0 = x 0 := by
  simp [Matrix.socArrow_def, Matrix.vecMulVec_apply]

lemma socArrow_apply_zero_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    Matrix.socArrow x 0 j.succ = x j.succ := by
  simp [Matrix.socArrow_def, Matrix.vecMulVec_apply]

lemma socArrow_apply_succ_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    Matrix.socArrow x i.succ 0 = x i.succ := by
  simp [Matrix.socArrow_def, Matrix.vecMulVec_apply]

lemma socArrow_apply_succ_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i j : Fin n) :
    Matrix.socArrow x i.succ j.succ = if i = j then x 0 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [Matrix.socArrow_def, Matrix.vecMulVec_apply]
  · simp [Matrix.socArrow_def, Matrix.lorentzSignature_def, Matrix.vecMulVec_apply, hij]

/-- Under `socIndexEquiv n : Unit ⊕ Fin n ≃ Fin (n + 1)`, the Lorentz arrow-head matrix
`Matrix.socArrow x` coincides entrywise with `Matrix.arrowSymm (x 0) (socTail x)`. -/
theorem socArrow_submatrix_socIndexEquiv {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (Matrix.socArrow x).submatrix (socIndexEquiv n) (socIndexEquiv n) =
      (Matrix.arrowSymm (x 0) (WithLp.toLp 2 (ProperCone.socTail x))).toMatrix := by
  ext a b
  cases a with
  | inl u =>
    cases u
    cases b with
    | inl v =>
      cases v
      simp [socArrow_apply_zero_zero]
    | inr j =>
      simp [socArrow_apply_zero_succ]
  | inr i =>
    cases b with
    | inl v =>
      cases v
      simp [socArrow_apply_succ_zero]
    | inr j =>
      simp [socArrow_apply_succ_succ, Matrix.toMatrix_arrowSymm_inr_inr]

@[simp] lemma socArrowSymm_zero (n : ℕ) : socArrowSymm (0 : Fin (n + 1) → ℝ) = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [socArrow_apply_zero_zero]
  · simp [socArrow_apply_zero_succ]
  · simp [socArrow_apply_succ_zero]
  · simp [socArrow_apply_succ_succ]

lemma socArrowSymm_add {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    socArrowSymm (x + y) = socArrowSymm x + socArrowSymm y := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [socArrow_apply_zero_zero]
  · simp [socArrow_apply_zero_succ]
  · simp [socArrow_apply_succ_zero]
  · by_cases h : i' = j' <;> simp [socArrow_apply_succ_succ, h]

lemma socArrowSymm_smul {n : ℕ} (c : ℝ) (x : Fin (n + 1) → ℝ) :
    socArrowSymm (c • x) = c • socArrowSymm x := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [socArrow_apply_zero_zero]
  · simp [socArrow_apply_zero_succ]
  · simp [socArrow_apply_succ_zero]
  · by_cases h : i' = j' <;> simp [socArrow_apply_succ_succ, h]

theorem socArrowSymm_injective (n : ℕ) : Function.Injective (socArrowSymm (n := n)) := by
  intro x y hxy
  have hmat : Matrix.socArrow x = Matrix.socArrow y :=
    congrArg Matrix.SymmFrobenius.toMatrix hxy
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · have h0 := congrFun (congrFun hmat 0) 0
    simpa [socArrow_apply_zero_zero] using h0
  · have hi := congrFun (congrFun hmat 0) i'.succ
    simpa [socArrow_apply_zero_succ] using hi

/-- The canonical linear arrow-matrix embedding
`(Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix.SymmFrobenius (Fin (n + 1))`. -/
@[expose] def socArrowSymmLinearMap (n : ℕ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] Matrix.SymmFrobenius (Fin (n + 1)) where
  toFun := socArrowSymm
  map_add' := socArrowSymm_add
  map_smul' := socArrowSymm_smul

lemma socArrowSymmLinearMap_def (n : ℕ) : ⇑(socArrowSymmLinearMap n) = socArrowSymm := rfl

@[simp, grind =] lemma socArrowSymmLinearMap_apply (n : ℕ) (x : Fin (n + 1) → ℝ) :
    socArrowSymmLinearMap n x = socArrowSymm x := rfl

theorem socArrowSymmLinearMap_injective (n : ℕ) :
    Function.Injective (socArrowSymmLinearMap n) := socArrowSymm_injective n

/-- Continuous linear arrow-matrix embedding
`EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] Matrix.SymmFrobenius (Fin (n + 1))`. -/
@[expose] noncomputable def socArrowSymmCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] Matrix.SymmFrobenius (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ socArrowSymm (WithLp.ofLp x)
      map_add' := fun x y ↦ socArrowSymm_add (WithLp.ofLp x) (WithLp.ofLp y)
      map_smul' := fun c x ↦ socArrowSymm_smul c (WithLp.ofLp x) }

@[simp, grind =] lemma socArrowSymmCLM_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    socArrowSymmCLM n x = socArrowSymm (WithLp.ofLp x) := rfl

theorem socArrowSymmCLM_injective (n : ℕ) : Function.Injective (socArrowSymmCLM n) := by
  intro x y hxy
  exact (WithLp.equiv 2 (Fin (n + 1) → ℝ)).injective (socArrowSymm_injective n hxy)

/-- **Schur-Complement Arrow-Matrix Embedding for PSD**: `socArrow x` is positive semidefinite
if and only if `x` lies in the coordinate Lorentz cone `ProperCone.lorentzCone n`. -/
theorem posSemidef_socArrow_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    (Matrix.socArrow x).PosSemidef ↔ x ∈ ProperCone.lorentzCone n := by
  have hsub : (Matrix.socArrow x).PosSemidef ↔
      ((Matrix.socArrow x).submatrix (socIndexEquiv n) (socIndexEquiv n)).PosSemidef := by
    constructor
    · intro h
      exact h.submatrix (socIndexEquiv n)
    · intro h
      have hback := h.submatrix (socIndexEquiv n).symm
      have heq : ((Matrix.socArrow x).submatrix (socIndexEquiv n) (socIndexEquiv n)).submatrix
          (socIndexEquiv n).symm (socIndexEquiv n).symm = Matrix.socArrow x := by
        ext i j; simp
      rwa [heq] at hback
  rw [hsub, socArrow_submatrix_socIndexEquiv, Matrix.posSemidef_toMatrix_arrowSymm_iff,
    ProperCone.mem_lorentzCone_iff]

/-- Cone-membership version of the canonical Lorentz-to-SDP arrow-matrix embedding. -/
theorem socArrowSymm_mem_psdCone_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    socArrowSymm x ∈ ProperCone.psdCone (Fin (n + 1)) ↔ x ∈ ProperCone.lorentzCone n := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_socArrowSymm, posSemidef_socArrow_iff]

/-- **Schur-Complement Arrow-Matrix Embedding for PD**: `socArrow x` is positive definite
if and only if `x` lies in `ProperCone.lorentzConeInterior n`. -/
theorem posDef_socArrow_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    (Matrix.socArrow x).PosDef ↔ x ∈ ProperCone.lorentzConeInterior n := by
  have hsub : (Matrix.socArrow x).PosDef ↔
      ((Matrix.socArrow x).submatrix (socIndexEquiv n) (socIndexEquiv n)).PosDef := by
    constructor
    · intro h
      exact h.submatrix (socIndexEquiv n).injective
    · intro h
      have hback := h.submatrix (socIndexEquiv n).symm.injective
      have heq : ((Matrix.socArrow x).submatrix (socIndexEquiv n) (socIndexEquiv n)).submatrix
          (socIndexEquiv n).symm (socIndexEquiv n).symm = Matrix.socArrow x := by
        ext i j; simp
      rwa [heq] at hback
  rw [hsub, socArrow_submatrix_socIndexEquiv, Matrix.posDef_toMatrix_arrowSymm_iff,
    ProperCone.mem_lorentzConeInterior_iff]

/-- Interior-membership version of the canonical Lorentz-to-SDP arrow-matrix embedding. -/
theorem socArrowSymm_mem_interior_psdCone_iff {n : ℕ} {x : Fin (n + 1) → ℝ} :
    socArrowSymm x ∈ interior (ProperCone.psdCone (Fin (n + 1)) : Set _) ↔
      x ∈ ProperCone.lorentzConeInterior n := by
  rw [ProperCone.mem_interior_psdCone_iff, toMatrix_socArrowSymm, posDef_socArrow_iff]

/-- `Matrix.arrowSymmCLM` embeds `ProperCone.secondOrderCone` into `ProperCone.psdCone`. -/
theorem arrowSymmCLM_mem_psdCone_iff {n : Type*} [Fintype n]
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ n)} :
    Matrix.arrowSymmCLM n z ∈ ProperCone.psdCone (Unit ⊕ n) ↔
      z ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ n) := by
  rw [Matrix.arrowSymmCLM_apply, Matrix.arrowSymm_mem_psdCone_iff,
    ProperCone.mem_secondOrderCone_iff]

/-- `TauCeti.strictInwardCone` characterization for `ProperCone.secondOrderCone E`. -/
theorem mem_strictInwardCone_secondOrderCone_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z v : WithLp 2 (ℝ × E)}
    (hz : z ∈ ProperCone.secondOrderCone E) :
    v ∈ TauCeti.strictInwardCone (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) z ↔
      ∃ t : ℝ, 0 < t ∧ ‖(z + t • v).snd‖ < (z + t • v).fst := by
  rw [(ProperCone.secondOrderCone E).convex.mem_strictInwardCone_iff hz]
  simp only [ProperCone.mem_interior_secondOrderCone_iff]

/-- `0 ∈ TauCeti.strictInwardCone (secondOrderCone E) z` iff `z` lies in the open Lorentz cone. -/
theorem zero_mem_strictInwardCone_secondOrderCone_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : WithLp 2 (ℝ × E)} :
    (0 : WithLp 2 (ℝ × E)) ∈
      TauCeti.strictInwardCone (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) z ↔
        ‖z.snd‖ < z.fst := by
  rw [TauCeti.zero_mem_strictInwardCone_iff, ProperCone.mem_interior_secondOrderCone_iff]

/-- Subadditivity of distance to the second-order cone via `AddSubmonoidClass.infDist_add_le`. -/
theorem infDist_secondOrderCone_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : WithLp 2 (ℝ × E)) :
    infDist (x + y) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) ≤
      infDist x (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) +
      infDist y (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
  AddSubmonoidClass.infDist_add_le (ProperCone.secondOrderCone E).toPointedCone x y

/-- Positive homogeneity of distance to the second-order cone via `PointedCone.infDist_smul`. -/
theorem infDist_secondOrderCone_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 ≤ c) (x : WithLp 2 (ℝ × E)) :
    infDist (c • x) (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) =
      c * infDist x (ProperCone.secondOrderCone E : Set (WithLp 2 (ℝ × E))) :=
  PointedCone.infDist_smul (C := (ProperCone.secondOrderCone E).toPointedCone) hc x

/-- **Lorentz Euclidean–Jordan Complementary Slackness**: for `x, s ∈ ProperCone.lorentzCone n`,
Euclidean orthogonality `x · s = 0` is equivalent to vanishing of the Jordan product
`x ∘ s = 0`. -/
theorem dotProduct_eq_zero_iff_socJordanMul_eq_zero {n : ℕ} {x s : Fin (n + 1) → ℝ}
    (hx : x ∈ ProperCone.lorentzCone n) (hs : s ∈ ProperCone.lorentzCone n) :
    x ⬝ᵥ s = 0 ↔ ProperCone.socJordanMul x s = 0 := by
  constructor
  · intro hdot
    have hx' : ‖WithLp.toLp 2 (ProperCone.socTail x)‖ ≤ x 0 :=
      ProperCone.mem_lorentzCone_iff.mp hx
    have hs' : ‖WithLp.toLp 2 (ProperCone.socTail s)‖ ≤ s 0 :=
      ProperCone.mem_lorentzCone_iff.mp hs
    have hx0 : 0 ≤ x 0 := (norm_nonneg _).trans hx'
    have hs0 : 0 ≤ s 0 := (norm_nonneg _).trans hs'
    let tx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ProperCone.socTail x)
    let ts : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (ProperCone.socTail s)
    have hinner : inner ℝ tx ts = ProperCone.socTail x ⬝ᵥ ProperCone.socTail s := by
      rw [PiLp.inner_apply]; simp [tx, ts, dotProduct, mul_comm]
    have hdot_split : x 0 * s 0 + inner ℝ tx ts = 0 := by
      rw [hinner, ← ProperCone.dotProduct_eq_head_add_socTail, hdot]
    have hnorm_sq : ‖x 0 • ts + s 0 • tx‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hx0,
        Real.norm_of_nonneg hs0, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm tx ts]
      have hsqx : ‖tx‖ ^ 2 ≤ x 0 ^ 2 := by
        nlinarith [norm_nonneg tx, hx']
      have hsqs : ‖ts‖ ^ 2 ≤ s 0 ^ 2 := by
        nlinarith [norm_nonneg ts, hs']
      have h1 : (x 0 * ‖ts‖) ^ 2 ≤ x 0 ^ 2 * s 0 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsqs (sq_nonneg _)
      have h2 : (s 0 * ‖tx‖) ^ 2 ≤ s 0 ^ 2 * x 0 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hsqx (sq_nonneg _)
      have h3 : inner ℝ tx ts = -(x 0 * s 0) := by linarith
      rw [h3]; linarith
    have hvec : x 0 • ts + s 0 • tx = 0 := by
      have h0 : ‖x 0 • ts + s 0 • tx‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))
      exact norm_eq_zero.mp h0
    ext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · simp [hdot]
    · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i') hvec
      simpa [tx, ts, ProperCone.socJordanMul_succ] using hi
  · intro hj
    have h0 := congrFun hj 0
    simpa [ProperCone.socJordanMul_zero] using h0

/-- **Lorentz Cone Self-Duality and Canonical Arrow-Matrix SDP Embedding**:
combines Euclidean self-duality of `ProperCone.secondOrderCone` and `ProperCone.lorentzCone n`
with injectivity and cone/interior faithfulness of the Schur-complement arrow-matrix embedding
`𝒦₂ⁿ⁺¹ ↪ 𝕊₊ⁿ⁺¹`. -/
theorem lorentzCone_selfDual_and_sdpEmbedding (n : ℕ) :
    ProperCone.innerDual
        (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) :
          Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))) =
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin n)) ∧
    {z : Fin (n + 1) → ℝ | ∀ x ∈ ProperCone.lorentzCone n, 0 ≤ x ⬝ᵥ z} =
        ProperCone.lorentzCone n ∧
    Function.Injective (socArrowSymmLinearMap n) ∧
    (∀ x : Fin (n + 1) → ℝ,
      socArrowSymm x ∈ ProperCone.psdCone (Fin (n + 1)) ↔ x ∈ ProperCone.lorentzCone n) ∧
    (∀ x : Fin (n + 1) → ℝ,
      socArrowSymm x ∈ interior (ProperCone.psdCone (Fin (n + 1)) : Set _) ↔
        x ∈ ProperCone.lorentzConeInterior n) :=
  ⟨ProperCone.innerDual_secondOrderCone,
   ProperCone.lorentzCone_dual_eq n,
   socArrowSymmLinearMap_injective n,
   fun _ ↦ socArrowSymm_mem_psdCone_iff,
   fun _ ↦ socArrowSymm_mem_interior_psdCone_iff⟩

end LorentzArrowEmbedding

/-! ### 4. SDP Slater strong duality, complementary slackness, and concrete witnesses -/

section SDPStrongDuality
variable {n F : Type*} [Fintype n] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Primal Slater feasibility for an SDP over `ProperCone.psdCone n` is equivalent to the
existence of a positive-definite primal feasible matrix `X ≻ 0` with `A X = b`. -/
theorem sdp_hasPrimalSlater_iff_posDef (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) :
    (ProperCone.psdCone n).HasPrimalSlater A b ↔
      ∃ X : Matrix.SymmFrobenius n, X.toMatrix.PosDef ∧ A X = b := by
  simp [ProperCone.hasPrimalSlater_iff, ProperCone.mem_interior_psdCone_iff]

/-- Primal Slater feasibility for an SDP is equivalent to `0 ∈ TauCeti.strictInwardCone` at some
primal feasible matrix. -/
theorem sdp_hasPrimalSlater_iff_strictInward (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) :
    (ProperCone.psdCone n).HasPrimalSlater A b ↔
      ∃ X : Matrix.SymmFrobenius n,
        (0 : Matrix.SymmFrobenius n) ∈
          TauCeti.strictInwardCone (ProperCone.psdCone n : Set (Matrix.SymmFrobenius n)) X ∧
        A X = b := by
  simp [ProperCone.hasPrimalSlater_iff, TauCeti.zero_mem_strictInwardCone_iff]

/-- Dual Slater feasibility for an SDP over `ProperCone.psdCone n` is equivalent to the
existence of `y` with strictly positive-definite dual slack `C - A* y ≻ 0`. -/
theorem sdp_hasDualSlater_iff_posDef [FiniteDimensional ℝ F]
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (C : Matrix.SymmFrobenius n) :
    (ProperCone.psdCone n).HasDualSlater A C ↔
      ∃ y : F, (C - A.adjoint y).toMatrix.PosDef := by
  simp [ProperCone.hasDualSlater_iff, ProperCone.innerDual_psdCone,
    ProperCone.mem_interior_psdCone_iff]

/-- **SDP Strong Duality and Fejér Matrix Complementary Slackness under Strict Interior
(Slater) Feasibility**: when both primal and dual Slater conditions hold for an SDP over
`ProperCone.psdCone n`, primal and dual optimal values are finite and equal, attained by a
primal–dual optimal pair `(X, y)` satisfying `X (C - A* y) = 0` and `(C - A* y) X = 0`. -/
theorem sdp_slater_zeroDualityGap_complementarySlackness [FiniteDimensional ℝ F]
    (A : Matrix.SymmFrobenius n →L[ℝ] F) (b : F) (C : Matrix.SymmFrobenius n)
    (hP : (ProperCone.psdCone n).HasPrimalSlater A b)
    (hD : (ProperCone.psdCone n).HasDualSlater A C) :
    ⊥ < (ProperCone.psdCone n).dualOptVal A b C ∧
    (ProperCone.psdCone n).dualOptVal A b C = (ProperCone.psdCone n).primalOptVal A b C ∧
    (ProperCone.psdCone n).primalOptVal A b C < ⊤ ∧
    ∃ (X : Matrix.SymmFrobenius n) (y : F),
      (ProperCone.psdCone n).IsPrimalOptimal A b C X ∧
      (ProperCone.psdCone n).IsDualOptimal A b C y ∧
      inner ℝ C X = inner ℝ b y ∧
      X.toMatrix * (C - A.adjoint y).toMatrix = 0 ∧
      (C - A.adjoint y).toMatrix * X.toMatrix = 0 := by
  obtain ⟨hbot, heq, htop, X, y, hXopt, hyopt, hcomp⟩ :=
    ProperCone.exists_kkt_of_hasPrimalSlater_of_hasDualSlater hP hD
  have hXmem : X ∈ ProperCone.psdCone n := hXopt.1.1
  have hSmem : C - A.adjoint y ∈ ProperCone.psdCone n := by
    have hdu := hyopt.1
    rwa [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone] at hdu
  have hmul : X.toMatrix * (C - A.adjoint y).toMatrix = 0 ∧
      (C - A.adjoint y).toMatrix * X.toMatrix = 0 :=
    (fejer_trace_eq_zero_iff hXmem hSmem).mp hcomp
  have hval : inner ℝ C X = inner ℝ b y := by
    have hsub := ProperCone.sub_inner_eq_inner_dualSlack (K := ProperCone.psdCone n)
      (A := A) (b := b) (c := C) (y := y) hXopt.1
    linarith [hsub, hcomp]
  exact ⟨hbot, heq, htop, X, y, hXopt, hyopt, hval, hmul.1, hmul.2⟩

end SDPStrongDuality

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `LoewnerSymm (Fin 2)` witness showing strict Loewner positivity and existence of
incomparable symmetric matrices. -/
theorem exists_loewnerSymm_strict_and_incomparable_fin_two :
    ∃ A B : LoewnerSymm (Fin 2), (0 : LoewnerSymm (Fin 2)) < A ∧ ¬ A ≤ B ∧ ¬ B ≤ A := by
  let A : LoewnerSymm (Fin 2) :=
    LoewnerSymm.ofSymm (Matrix.SymmFrobenius.symmSingle 0 0)
  let B : LoewnerSymm (Fin 2) :=
    LoewnerSymm.ofSymm (Matrix.SymmFrobenius.symmSingle 1 1)
  have hA0 : (0 : LoewnerSymm (Fin 2)) ≤ A := by
    rw [LoewnerSymm.nonneg_iff]
    exact ProperCone.symmSingle_self_mem_psdCone 0
  have hAne : (0 : LoewnerSymm (Fin 2)) ≠ A := fun h ↦
    Matrix.SymmFrobenius.symmSingle_ne_zero (0 : Fin 2) 0 (congrArg LoewnerSymm.toSymm h).symm
  have hnotAB : ¬ A ≤ B := by
    intro hle
    have hnonneg : 0 ≤ inner ℝ (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0)
        (B.toSymm - A.toSymm) :=
      ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone 0) hle
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left] at hnonneg
    simp [A, B, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hnonneg
    norm_num at hnonneg
  have hnotBA : ¬ B ≤ A := by
    intro hle
    have hnonneg : 0 ≤ inner ℝ (Matrix.SymmFrobenius.symmSingle (1 : Fin 2) 1)
        (A.toSymm - B.toSymm) :=
      ProperCone.inner_nonneg_of_mem_psdCone (ProperCone.symmSingle_self_mem_psdCone 1) hle
    rw [Matrix.SymmFrobenius.inner_symmSingle_self_left] at hnonneg
    simp [A, B, Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at hnonneg
    norm_num at hnonneg
  exact ⟨A, B, lt_of_le_of_ne hA0 hAne, hnotAB, hnotBA⟩

/-- Concrete `Fin 3` Lorentz arrow-matrix witness exhibiting exterior, boundary, and interior
membership under `socArrowSymm`. -/
theorem exists_socArrowSymm_trichotomy_fin_three :
    ∃ xOut xBdry xInt : Fin 3 → ℝ,
      socArrowSymm xOut ∉ ProperCone.psdCone (Fin 3) ∧
      socArrowSymm xBdry ∈ ProperCone.psdCone (Fin 3) ∧
      socArrowSymm xBdry ∉ interior (ProperCone.psdCone (Fin 3) : Set _) ∧
      socArrowSymm xInt ∈ interior (ProperCone.psdCone (Fin 3) : Set _) := by
  refine ⟨![4, 3, 4], ![5, 3, 4], ![6, 3, 4], ?_, ?_, ?_, ?_⟩
  · rw [socArrowSymm_mem_psdCone_iff, ProperCone.mem_lorentzCone_iff_lorentzQuadForm,
      ProperCone.lorentzQuadForm_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  · rw [socArrowSymm_mem_psdCone_iff, ProperCone.mem_lorentzCone_iff_lorentzQuadForm,
      ProperCone.lorentzQuadForm_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  · rw [socArrowSymm_mem_interior_psdCone_iff,
      ProperCone.mem_lorentzConeInterior_iff_lorentzQuadForm, ProperCone.lorentzQuadForm_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  · rw [socArrowSymm_mem_interior_psdCone_iff,
      ProperCone.mem_lorentzConeInterior_iff_lorentzQuadForm, ProperCone.lorentzQuadForm_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- Concrete 2×2 SDP trace-minimization witness with both primal and dual Slater feasibility,
zero duality gap, attained optimal value `1`, and nonzero complementary primal–dual matrices. -/
theorem exists_sdp_slater_attained_fin_two :
    ∃ (A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ) (b : ℝ) (C : Matrix.SymmFrobenius (Fin 2)),
      (ProperCone.psdCone (Fin 2)).HasPrimalSlater A b ∧
      (ProperCone.psdCone (Fin 2)).HasDualSlater A C ∧
      (ProperCone.psdCone (Fin 2)).primalOptVal A b C = (1 : ℝ) ∧
      (ProperCone.psdCone (Fin 2)).dualOptVal A b C = (1 : ℝ) := by
  let I₂ : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 0 0 + Matrix.SymmFrobenius.symmSingle 1 1
  let C : Matrix.SymmFrobenius (Fin 2) :=
    Matrix.SymmFrobenius.symmSingle 0 0 + (2 : ℝ) • Matrix.SymmFrobenius.symmSingle 1 1
  let A : Matrix.SymmFrobenius (Fin 2) →L[ℝ] ℝ := innerSL ℝ I₂
  have hI₂_pos : I₂.toMatrix.PosDef := by
    rw [Matrix.SymmFrobenius.posDef_toMatrix_iff]
    intro v hv
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp, real_inner_comm]
    simp only [I₂, inner_add_left, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hnorm
    simpa [sq] using hnorm
  have hC_pos : C.toMatrix.PosDef := by
    rw [Matrix.SymmFrobenius.posDef_toMatrix_iff]
    intro v hv
    rw [← Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp, real_inner_comm]
    simp only [C, inner_add_left, real_inner_smul_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hnorm
    simp only [Real.norm_eq_abs, sq_abs] at hnorm
    nlinarith [sq_nonneg (v.ofLp 0), sq_nonneg (v.ofLp 1)]
  have hAI₂ : A I₂ = 2 := by
    simp only [A, innerSL_apply_apply, I₂, inner_add_left, inner_add_right,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hP : (ProperCone.psdCone (Fin 2)).HasPrimalSlater A 1 := by
    rw [sdp_hasPrimalSlater_iff_posDef]
    refine ⟨(2⁻¹ : ℝ) • I₂, ?_, by rw [map_smul, hAI₂]; norm_num⟩
    rw [map_smul]
    exact hI₂_pos.smul (by norm_num)
  have hD : (ProperCone.psdCone (Fin 2)).HasDualSlater A C := by
    rw [sdp_hasDualSlater_iff_posDef]
    exact ⟨0, by simpa using hC_pos⟩
  have hXfeas : Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0 ∈
      (ProperCone.psdCone (Fin 2)).primalFeasible A 1 := by
    rw [ProperCone.mem_primalFeasible_iff]
    refine ⟨ProperCone.symmSingle_self_mem_psdCone 0, ?_⟩
    simp only [A, innerSL_apply_apply, I₂, inner_add_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hyfeas : (1 : ℝ) ∈ (ProperCone.psdCone (Fin 2)).dualFeasible A C := by
    rw [ProperCone.mem_dualFeasible_iff, ProperCone.innerDual_psdCone]
    have hadj : A.adjoint (1 : ℝ) = I₂ := by
      apply ext_inner_left ℝ
      intro X
      rw [ContinuousLinearMap.adjoint_inner_right]
      simp [A, real_inner_comm]
    have hsub : C - A.adjoint (1 : ℝ) = Matrix.SymmFrobenius.symmSingle 1 1 := by
      rw [hadj]
      simp only [C, I₂]
      module
    rw [hsub]
    exact ProperCone.symmSingle_self_mem_psdCone 1
  have hCX : inner ℝ C (Matrix.SymmFrobenius.symmSingle (0 : Fin 2) 0) = 1 := by
    simp only [C, inner_add_left, real_inner_smul_left,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hby : inner ℝ (1 : ℝ) (1 : ℝ) = 1 := by simp
  have hle1 : (ProperCone.psdCone (Fin 2)).primalOptVal A 1 C ≤ ((1 : ℝ) : EReal) := by
    have h := ProperCone.primalOptVal_le_of_mem (c := C) hXfeas
    rwa [hCX] at h
  have hge1 : ((1 : ℝ) : EReal) ≤ (ProperCone.psdCone (Fin 2)).dualOptVal A 1 C := by
    have h := ProperCone.le_dualOptVal_of_mem (b := (1 : ℝ)) hyfeas
    rwa [hby] at h
  have hweak := ProperCone.dualOptVal_le_primalOptVal (ProperCone.psdCone (Fin 2)) A 1 C
  exact ⟨A, 1, C, hP, hD, le_antisymm hle1 (hge1.trans hweak),
    le_antisymm (hweak.trans hle1) hge1⟩

/-- Contrast sharpness witness bridging `ProperCone.DualityGap`: without Slater's condition, a
3×3 SDP can be both primal and dual feasible yet exhibit a strict duality gap. -/
theorem exists_sdp_strictDualityGap_without_slater :
    ((ProperCone.psdCone (Fin 3)).primalFeasible
      ProperCone.sdpGapOp ProperCone.sdpGapRhs).Nonempty ∧
    ((ProperCone.psdCone (Fin 3)).dualFeasible
      ProperCone.sdpGapOp ProperCone.sdpGapCost).Nonempty ∧
    ¬ (ProperCone.psdCone (Fin 3)).HasPrimalSlater
      ProperCone.sdpGapOp ProperCone.sdpGapRhs ∧
    ¬ (ProperCone.psdCone (Fin 3)).HasDualSlater
      ProperCone.sdpGapOp ProperCone.sdpGapCost ∧
    (ProperCone.psdCone (Fin 3)).dualOptVal ProperCone.sdpGapOp ProperCone.sdpGapRhs
        ProperCone.sdpGapCost <
      (ProperCone.psdCone (Fin 3)).primalOptVal ProperCone.sdpGapOp ProperCone.sdpGapRhs
        ProperCone.sdpGapCost := by
  rcases ProperCone.sdpGap_strict_duality_gap with ⟨h1, h2, h3, h4, _, _, _, _, _, _, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end Witnesses

end Optimization.Conic.SOSInterop

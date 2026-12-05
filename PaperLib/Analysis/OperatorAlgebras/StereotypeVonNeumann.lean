module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Sets.Compacts

/-!
# Bi-Compact Seminorms and Strong-Star Locally Convex Operator Spaces on Hilbert Spaces

For a complex Hilbert space `H` and every compact subset `K : TopologicalSpace.Compacts H`, the
**bi-compact operator seminorm**
`‖φ‖_K = max (sup_{x ∈ K} ‖φ x‖) (sup_{x ∈ K} ‖φ† x‖)`
measures uniform convergence of both `φ` and its Hilbert-space adjoint `φ†` on `K`. Varying `K` over
all compact subsets of `H` equips `H →L[ℂ] H` with a Hausdorff locally convex `⋆`-compatible
topology (`OperatorTheory.BiCompactOperatorSpace H`).

## Main declarations

* `OperatorTheory.compactOrbitSup`, `OperatorTheory.compactOrbitSeminorm`,
  `OperatorTheory.adjointCompactOrbitSeminorm`, `OperatorTheory.biCompactSeminorm`: compact-orbit
  supremum and the bi-compact seminorm `‖φ‖_K` on `H →L[ℂ] H`.
* `OperatorTheory.biCompactSeminorm_adjoint`, `OperatorTheory.biCompactSeminorm_singleton`,
  `OperatorTheory.forall_biCompactSeminorm_eq_zero_iff`,
  `OperatorTheory.biCompactSeminorm_le_opNorm_mul`: adjoint symmetry, singleton evaluation, point
  separation, and operator-norm bound `‖φ‖_K ≤ ‖φ‖ * R`.
* `OperatorTheory.BiCompactOperatorSpace`,
  `OperatorTheory.BiCompactOperatorSpace.withSeminorms`,
  `OperatorTheory.BiCompactOperatorSpace.instLocallyConvexSpace`,
  `OperatorTheory.BiCompactOperatorSpace.instT2Space`,
  `OperatorTheory.BiCompactOperatorSpace.instContinuousStar`: the space `W(H)` of bounded operators
  under the bi-compact seminorm family, proved locally convex, Hausdorff, and `⋆`-continuous.
-/

public section

universe u

namespace OperatorTheory

section Seminorms

section ForwardSeminorm

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Supremum `sup_{x ∈ K} ‖φ x‖` of `‖φ ·‖` over a compact subset `K` of `H` (equal to `0` when `K`
is empty). -/
noncomputable def compactOrbitSup (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) : ℝ :=
  by
    classical
    exact if (K : Set H).Nonempty then sSup ((fun x : H ↦ ‖φ x‖) '' (K : Set H)) else 0

private lemma bddAbove_norm_image (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    BddAbove ((fun x : H ↦ ‖φ x‖) '' (K : Set H)) :=
  (K.isCompact.image (continuous_norm.comp φ.continuous)).bddAbove

/-- `compactOrbitSup K φ` is always non-negative. -/
theorem compactOrbitSup_nonneg (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    0 ≤ compactOrbitSup K φ := by
  classical
  dsimp [compactOrbitSup]
  split_ifs with hne
  · obtain ⟨x, hx⟩ := hne
    exact (norm_nonneg (φ x)).trans (le_csSup (bddAbove_norm_image K φ) ⟨x, hx, rfl⟩)
  · exact le_rfl

/-- Pointwise bound `‖φ x‖ ≤ compactOrbitSup K φ` for every `x ∈ K`. -/
theorem norm_apply_le_compactOrbitSup (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H)
    {x : H} (hx : x ∈ K) : ‖φ x‖ ≤ compactOrbitSup K φ := by
  classical
  have hne : (K : Set H).Nonempty := ⟨x, hx⟩
  simp only [compactOrbitSup, hne, ↓reduceIte]
  exact le_csSup (bddAbove_norm_image K φ) ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `compactOrbitSup K φ` for `0 ≤ C`. -/
theorem compactOrbitSup_le_iff (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H)
    {C : ℝ} (hC : 0 ≤ C) :
    compactOrbitSup K φ ≤ C ↔ ∀ x ∈ K, ‖φ x‖ ≤ C := by
  classical
  refine ⟨fun h x hx ↦ (norm_apply_le_compactOrbitSup K φ hx).trans h, fun h ↦ ?_⟩
  dsimp [compactOrbitSup]
  split_ifs with hne
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  · exact hC

/-- Forward compact-orbit seminorm `φ ↦ sup_{x ∈ K} ‖φ x‖` on `H →L[ℂ] H`. -/
noncomputable def compactOrbitSeminorm (K : TopologicalSpace.Compacts H) :
    Seminorm ℂ (H →L[ℂ] H) where
  toFun := compactOrbitSup K
  map_zero' := by
    apply le_antisymm
    · rw [compactOrbitSup_le_iff K 0 le_rfl]; simp
    · exact compactOrbitSup_nonneg K 0
  add_le' φ ψ := by
    rw [compactOrbitSup_le_iff K (φ + ψ)
      (add_nonneg (compactOrbitSup_nonneg K φ) (compactOrbitSup_nonneg K ψ))]
    intro x hx
    exact (norm_add_le (φ x) (ψ x)).trans
      (add_le_add (norm_apply_le_compactOrbitSup K φ hx) (norm_apply_le_compactOrbitSup K ψ hx))
  neg' φ := by
    apply le_antisymm
    · rw [compactOrbitSup_le_iff K (-φ) (compactOrbitSup_nonneg K φ)]
      intro x hx; simpa using norm_apply_le_compactOrbitSup K φ hx
    · rw [compactOrbitSup_le_iff K φ (compactOrbitSup_nonneg K (-φ))]
      intro x hx
      simpa using norm_apply_le_compactOrbitSup K (-φ) hx
  smul' c φ := by
    apply le_antisymm
    · rw [compactOrbitSup_le_iff K (c • φ)
        (mul_nonneg (norm_nonneg c) (compactOrbitSup_nonneg K φ))]
      intro x hx
      rw [smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_apply_le_compactOrbitSup K φ hx) (norm_nonneg c)
    · by_cases hc : c = 0
      · subst hc; simp [compactOrbitSup_nonneg]
      · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        rw [← le_div_iff₀' hpos,
          compactOrbitSup_le_iff K φ (div_nonneg (compactOrbitSup_nonneg K (c • φ)) hpos.le)]
        intro x hx
        rw [le_div_iff₀' hpos, ← norm_smul, ← smul_apply]
        exact norm_apply_le_compactOrbitSup K (c • φ) hx

@[simp]
theorem compactOrbitSeminorm_apply (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    compactOrbitSeminorm K φ = compactOrbitSup K φ := by rfl

end ForwardSeminorm

section AdjointAndBiCompact

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Adjoint compact-orbit seminorm `φ ↦ sup_{x ∈ K} ‖φ† x‖` on `H →L[ℂ] H`. -/
noncomputable def adjointCompactOrbitSeminorm (K : TopologicalSpace.Compacts H) :
    Seminorm ℂ (H →L[ℂ] H) where
  toFun φ := compactOrbitSeminorm K (ContinuousLinearMap.adjoint φ)
  map_zero' := by rw [map_zero, map_zero]
  add_le' φ ψ := by
    simpa [map_add] using map_add_le_add (compactOrbitSeminorm K)
      (ContinuousLinearMap.adjoint φ) (ContinuousLinearMap.adjoint ψ)
  neg' φ := by rw [map_neg, map_neg_eq_map]
  smul' c φ := by
    calc
      compactOrbitSeminorm K (ContinuousLinearMap.adjoint (c • φ))
        = compactOrbitSeminorm K ((starRingEnd ℂ c) • ContinuousLinearMap.adjoint φ) := by
          rw [map_smulₛₗ ContinuousLinearMap.adjoint]
      _ = ‖starRingEnd ℂ c‖ * compactOrbitSeminorm K (ContinuousLinearMap.adjoint φ) :=
        map_smul_eq_mul (compactOrbitSeminorm K) (starRingEnd ℂ c) _
      _ = ‖c‖ * compactOrbitSeminorm K (ContinuousLinearMap.adjoint φ) := by
        rw [RingHomIsometric.norm_map]

@[simp]
theorem adjointCompactOrbitSeminorm_apply (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    adjointCompactOrbitSeminorm K φ = compactOrbitSup K (ContinuousLinearMap.adjoint φ) := by rfl

/-- The **bi-compact operator seminorm**
`‖φ‖_K = max (sup_{x ∈ K} ‖φ x‖) (sup_{x ∈ K} ‖φ† x‖)` on `H →L[ℂ] H`. -/
noncomputable def biCompactSeminorm (K : TopologicalSpace.Compacts H) :
    Seminorm ℂ (H →L[ℂ] H) :=
  compactOrbitSeminorm K ⊔ adjointCompactOrbitSeminorm K

@[simp]
theorem biCompactSeminorm_apply (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    biCompactSeminorm K φ =
      max (compactOrbitSup K φ) (compactOrbitSup K (ContinuousLinearMap.adjoint φ)) := by rfl

/-- **Adjoint symmetry** `‖φ†‖_K = ‖φ‖_K`. -/
theorem biCompactSeminorm_adjoint (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H) :
    biCompactSeminorm K (ContinuousLinearMap.adjoint φ) = biCompactSeminorm K φ := by
  simp [max_comm]

/-- On a singleton compact `{x}`, `‖φ‖_{x} = max ‖φ x‖ ‖φ† x‖`. -/
theorem biCompactSeminorm_singleton (x : H) (φ : H →L[ℂ] H) :
    biCompactSeminorm ⟨{x}, isCompact_singleton⟩ φ =
      max ‖φ x‖ ‖ContinuousLinearMap.adjoint φ x‖ := by
  have hsup : ∀ ψ : H →L[ℂ] H, compactOrbitSup ⟨{x}, isCompact_singleton⟩ ψ = ‖ψ x‖ := by
    intro ψ
    apply le_antisymm
    · rw [compactOrbitSup_le_iff _ ψ (norm_nonneg (ψ x))]
      rintro y rfl; exact le_rfl
    · exact norm_apply_le_compactOrbitSup ⟨{x}, isCompact_singleton⟩ ψ rfl
  simp [hsup]

/-- **Point separation**: `‖φ‖_K = 0` for all compact `K ⊆ H` if and only if `φ = 0`. -/
theorem forall_biCompactSeminorm_eq_zero_iff (φ : H →L[ℂ] H) :
    (∀ K : TopologicalSpace.Compacts H, biCompactSeminorm K φ = 0) ↔ φ = 0 := by
  refine ⟨fun h ↦ ?_, fun h K ↦ by subst h; exact map_zero (biCompactSeminorm K)⟩
  ext x
  have hx := h ⟨{x}, isCompact_singleton⟩
  rw [biCompactSeminorm_singleton] at hx
  have hle : ‖φ x‖ ≤ 0 := (le_max_left _ _).trans hx.le
  exact norm_le_zero_iff.mp hle

/-- **Operator-norm bound**: if every `x ∈ K` satisfies `‖x‖ ≤ R` (`0 ≤ R`), then
`‖φ‖_K ≤ ‖φ‖ * R`. -/
theorem biCompactSeminorm_le_opNorm_mul (K : TopologicalSpace.Compacts H) (φ : H →L[ℂ] H)
    {R : ℝ} (hR : 0 ≤ R) (hK : ∀ x ∈ K, ‖x‖ ≤ R) :
    biCompactSeminorm K φ ≤ ‖φ‖ * R := by
  have hbound : ∀ ψ : H →L[ℂ] H, compactOrbitSup K ψ ≤ ‖ψ‖ * R := fun ψ ↦ by
    rw [compactOrbitSup_le_iff K ψ (mul_nonneg (norm_nonneg ψ) hR)]
    intro x hx
    exact (ψ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hK x hx) (norm_nonneg ψ))
  rw [biCompactSeminorm_apply]
  refine max_le (hbound φ) ?_
  simpa [ContinuousLinearMap.adjoint.norm_map φ] using hbound (ContinuousLinearMap.adjoint φ)

end AdjointAndBiCompact

end Seminorms

section OperatorSpace

/-- The **bi-compact operator space** `W(H)` consisting of bounded linear operators `H →L[ℂ] H`
equipped with the locally convex topology generated by `biCompactSeminorm K` as `K` ranges over
compact subsets of `H`. -/
structure BiCompactOperatorSpace (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- Construct an element of `BiCompactOperatorSpace H` from a bounded linear operator. -/
  ofCLM ::
  /-- Underlying bounded linear operator `H →L[ℂ] H`. -/
  toCLM : H →L[ℂ] H

namespace BiCompactOperatorSpace

section AlgebraicStructure

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

@[ext]
theorem ext {φ ψ : BiCompactOperatorSpace H} (h : ∀ x : H, φ.toCLM x = ψ.toCLM x) : φ = ψ := by
  cases φ; cases ψ; congr 1; ext x; exact h x

instance instZero : Zero (BiCompactOperatorSpace H) := ⟨⟨0⟩⟩

instance instOne : One (BiCompactOperatorSpace H) := ⟨⟨1⟩⟩

instance instAdd : Add (BiCompactOperatorSpace H) := ⟨fun a b ↦ ⟨a.toCLM + b.toCLM⟩⟩

instance instNeg : Neg (BiCompactOperatorSpace H) := ⟨fun a ↦ ⟨-a.toCLM⟩⟩

instance instSub : Sub (BiCompactOperatorSpace H) := ⟨fun a b ↦ ⟨a.toCLM - b.toCLM⟩⟩

instance instMul : Mul (BiCompactOperatorSpace H) := ⟨fun a b ↦ ⟨a.toCLM * b.toCLM⟩⟩

instance instSMulComplex : SMul ℂ (BiCompactOperatorSpace H) := ⟨fun c a ↦ ⟨c • a.toCLM⟩⟩

noncomputable instance instSMulReal : SMul ℝ (BiCompactOperatorSpace H) :=
  ⟨fun r a ↦ ⟨r • a.toCLM⟩⟩

@[simp] theorem toCLM_zero : (0 : BiCompactOperatorSpace H).toCLM = 0 := by rfl

@[simp] theorem toCLM_one : (1 : BiCompactOperatorSpace H).toCLM = 1 := by rfl

@[simp] theorem toCLM_add (a b : BiCompactOperatorSpace H) :
    (a + b).toCLM = a.toCLM + b.toCLM := by rfl

@[simp] theorem toCLM_neg (a : BiCompactOperatorSpace H) : (-a).toCLM = -a.toCLM := by rfl

@[simp] theorem toCLM_sub (a b : BiCompactOperatorSpace H) :
    (a - b).toCLM = a.toCLM - b.toCLM := by rfl

@[simp] theorem toCLM_mul (a b : BiCompactOperatorSpace H) :
    (a * b).toCLM = a.toCLM * b.toCLM := by rfl

@[simp] theorem toCLM_smul_complex (c : ℂ) (a : BiCompactOperatorSpace H) :
    (c • a).toCLM = c • a.toCLM := by rfl

@[simp] theorem toCLM_smul_real (r : ℝ) (a : BiCompactOperatorSpace H) :
    (r • a).toCLM = r • a.toCLM := by rfl

instance instRing : Ring (BiCompactOperatorSpace H) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext x; exact map_add a.toCLM (b.toCLM x) (c.toCLM x)
  right_distrib _ _ _ := by ext; rfl
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  mul_assoc _ _ _ := by ext; rfl
  one_mul _ := by ext; rfl
  mul_one _ := by ext; rfl

instance instAlgebraComplex : Algebra ℂ (BiCompactOperatorSpace H) where
  algebraMap :=
    { toFun := fun c ↦ ⟨algebraMap ℂ (H →L[ℂ] H) c⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp }
  commutes' c a := by ext x; simp [Algebra.algebraMap_eq_smul_one]
  smul_def' c a := by ext x; simp [Algebra.algebraMap_eq_smul_one]

noncomputable instance instModuleReal : Module ℝ (BiCompactOperatorSpace H) where
  one_smul a := by ext x; exact one_smul ℝ (a.toCLM x)
  mul_smul r s a := by ext x; exact mul_smul r s (a.toCLM x)
  smul_zero r := by ext x; exact smul_zero r
  smul_add r a b := by ext x; exact smul_add r (a.toCLM x) (b.toCLM x)
  add_smul r s a := by ext x; exact add_smul r s (a.toCLM x)
  zero_smul a := by ext x; exact zero_smul ℝ (a.toCLM x)

instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (BiCompactOperatorSpace H) :=
  ⟨fun r c a ↦ by ext x; exact smul_assoc r c (a.toCLM x)⟩

/-- Underlying linear equivalence `BiCompactOperatorSpace H ≃ₗ[ℂ] (H →L[ℂ] H)`. -/
def toCLMLinearEquiv : BiCompactOperatorSpace H ≃ₗ[ℂ] (H →L[ℂ] H) where
  toFun := toCLM
  invFun := ofCLM
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

end AlgebraicStructure

section StarAndTopology

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable instance instStar : Star (BiCompactOperatorSpace H) :=
  ⟨fun a ↦ ⟨ContinuousLinearMap.adjoint a.toCLM⟩⟩

@[simp]
theorem toCLM_star (a : BiCompactOperatorSpace H) :
    (star a).toCLM = ContinuousLinearMap.adjoint a.toCLM := by rfl

noncomputable instance instStarRing : StarRing (BiCompactOperatorSpace H) where
  star_involutive _ := by ext; simp
  star_mul _ _ := by ext; simp [ContinuousLinearMap.mul_def]
  star_add _ _ := by ext; simp

noncomputable instance instStarModule : StarModule ℂ (BiCompactOperatorSpace H) where
  star_smul _ _ := by ext; simp [map_smulₛₗ ContinuousLinearMap.adjoint]

variable (H) in
/-- The bi-compact seminorm family pulled back to `BiCompactOperatorSpace H`. -/
noncomputable def seminormFamily :
    SeminormFamily ℂ (BiCompactOperatorSpace H) (TopologicalSpace.Compacts H) :=
  fun K ↦ (biCompactSeminorm K).comp toCLMLinearEquiv.toLinearMap

@[simp]
theorem seminormFamily_apply (K : TopologicalSpace.Compacts H) (a : BiCompactOperatorSpace H) :
    seminormFamily H K a = biCompactSeminorm K a.toCLM := by rfl

/-- Locally convex topology on `BiCompactOperatorSpace H` generated by `seminormFamily H`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (BiCompactOperatorSpace H) :=
  (seminormFamily H).moduleFilterBasis.topology

variable (H) in
/-- `BiCompactOperatorSpace H` is generated by its bi-compact seminorm family. -/
theorem withSeminorms : WithSeminorms (seminormFamily H) :=
  WithSeminorms.mk rfl

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (BiCompactOperatorSpace H) :=
  (withSeminorms H).isTopologicalAddGroup

instance instContinuousSMulComplex : ContinuousSMul ℂ (BiCompactOperatorSpace H) :=
  (withSeminorms H).continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (BiCompactOperatorSpace H) :=
  IsScalarTower.continuousSMul ℂ

/-- `BiCompactOperatorSpace H` is locally convex over `ℝ`. -/
instance instLocallyConvexSpace : LocallyConvexSpace ℝ (BiCompactOperatorSpace H) :=
  (withSeminorms H).toLocallyConvexSpace

/-- `BiCompactOperatorSpace H` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (BiCompactOperatorSpace H) := by
  have _ : T1Space (BiCompactOperatorSpace H) :=
    (withSeminorms H).T1_of_separating fun a ha ↦ by
      by_contra! hall
      have h0 : a.toCLM = 0 := (forall_biCompactSeminorm_eq_zero_iff a.toCLM).mp hall
      exact ha (by ext x; simp [h0])
  infer_instance

/-- Involution `a ↦ star a` (`φ ↦ φ†`) is continuous on `BiCompactOperatorSpace H`. -/
instance instContinuousStar : ContinuousStar (BiCompactOperatorSpace H) where
  continuous_star := by
    let starSL : BiCompactOperatorSpace H →ₛₗ[starRingEnd ℂ] BiCompactOperatorSpace H :=
      { toFun := star
        map_add' := star_add
        map_smul' := star_smul }
    exact (withSeminorms H).continuous_of_isBounded (withSeminorms H) starSL
      fun K ↦ ⟨{K}, 1, fun a ↦ by simp [starSL, max_comm]⟩

end StarAndTopology

end BiCompactOperatorSpace

end OperatorSpace

end OperatorTheory

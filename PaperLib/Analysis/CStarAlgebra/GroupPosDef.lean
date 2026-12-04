module

public import PaperLib.Analysis.CStarAlgebra.RepresentationTypes
public import PaperLib.Analysis.CStarModelTheory.ReducedGroupAlgebra
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Positive Definite Functions on Discrete Groups and Full Group $C^*$-Algebras

This module establishes the canonical dictionary between matrix-valued completely positive maps on
the full group $C^*$-algebra `GroupCStarAlgebra Γ` ($C^*(\Gamma)$) of a discrete group $\Gamma$ and
matrix-valued positive definite functions on $\Gamma$, together with canonical realizations via the
left regular and quasi-regular unitary representations:

* `CStarAlgebra.unitaryMatrixRep` and `CStarAlgebra.groupCPToMatrixPosDef`: restricting a
  representation type $\Phi^\pi_v$ or weak* matrix map $\varphi \in \mathrm{WM}_k(C^*(\Gamma))$ to
  canonical group generators $\delta_g \in C^*(\Gamma)$ (`GroupCStarAlgebra.ofGroup Γ g`).
* `CStarAlgebra.isMatrixPosDef_groupCPToMatrixPosDef`,
  `CStarAlgebra.isUnitalMatrixPosDef_groupCPToMatrixPosDef`,
  `CStarAlgebra.continuous_groupCPToMatrixPosDef`, and
  `CStarAlgebra.groupCPToMatrixPosDef_injective`: positivity, unitality, weak*-to-pointwise
  continuity, and injectivity of restriction to $\Gamma$.
* `CStarAlgebra.isTracialFunctional_iff_isGroupCharacter`: a bounded linear functional on
  $C^*(\Gamma)$ is tracial if and only if its restriction to $\Gamma$ is conjugation-invariant.
* `CStarAlgebra.exists_unitaryMatrixRep_eq_of_isMatrixPosDef`,
  `CStarAlgebra.matrixPosDefToGroupCP`, `CStarAlgebra.cpGroupEquivMatrixPosDef`,
  `CStarAlgebra.ucpGroupEquivUnitalMatrixPosDef`, and
  `CStarAlgebra.ucpGroupHomeoUnitalMatrixPosDef`: GNS/Stinespring realization of matrix-valued
  positive definite functions and canonical equivalence/homeomorphism with $\Sigma_k(C^*(\Gamma))$.
* `CStarAlgebra.unitaryMatrixRep_leftRegularHom`, `CStarAlgebra.leftRegularHom_isTracialVector`,
  `CStarAlgebra.unitaryMatrixRep_leftRegularHom_finInflation`, `CStarAlgebra.quasiRegularEquiv`,
  `CStarAlgebra.quasiRegularUnitary`, `CStarAlgebra.quasiRegularHom`,
  `CStarAlgebra.unitaryMatrixRep_quasiRegularHom`,
  `CStarAlgebra.unitaryMatrixRep_quasiRegularHom_finInflation`,
  `CStarAlgebra.quasiRegularHom_isTracialVector_iff`, and explicit `Equiv.Perm (Fin 3)` witnesses.

All results are proved under standard Lean axioms.

## Main declarations

* `CStarAlgebra.unitaryMatrixRep`, `CStarAlgebra.groupCPToMatrixPosDef`,
  `CStarAlgebra.groupCPToMatrixPosDef_repType`: restriction of representation types and weak*
  matrix maps on `GroupCStarAlgebra Γ` to $\Gamma$.
* `CStarAlgebra.isMatrixPosDef_unitaryMatrixRep`,
  `CStarAlgebra.isMatrixPosDef_groupCPToMatrixPosDef`,
  `CStarAlgebra.isUnitalMatrixPosDef_groupCPToMatrixPosDef`,
  `CStarAlgebra.continuous_groupCPToMatrixPosDef`,
  `CStarAlgebra.groupCPToMatrixPosDef_injective`: positive definiteness, continuity, and
  injectivity of the restriction map.
* `CStarAlgebra.isTracialFunctional_iff_isGroupCharacter`: traciality of bounded linear
  functionals on $C^*(\Gamma)$ via group characters.
* `CStarAlgebra.exists_unitaryMatrixRep_eq_of_isMatrixPosDef`,
  `CStarAlgebra.exists_unitaryMatrixRep_eq_of_isUnitalMatrixPosDef`,
  `CStarAlgebra.exists_cp_groupCPToMatrixPosDef_eq`,
  `CStarAlgebra.exists_ucp_groupCPToMatrixPosDef_eq`, `CStarAlgebra.matrixPosDefToGroupCP`,
  `CStarAlgebra.cpGroupEquivMatrixPosDef`, `CStarAlgebra.ucpGroupEquivUnitalMatrixPosDef`,
  `CStarAlgebra.ucpGroupHomeoUnitalMatrixPosDef`: GNS/Stinespring realization and canonical
  bijection/homeomorphism with $\Sigma_k(C^*(\Gamma))$.
* `CStarAlgebra.unitaryMatrixRep_leftRegularHom`, `CStarAlgebra.leftRegularHom_isTracialVector`,
  `CStarAlgebra.unitaryMatrixRep_leftRegularHom_finInflation`: left regular realization of
  $\mathbf{1}_e \otimes I_k$ and traciality of $\delta_1$.
* `CStarAlgebra.quasiRegularEquiv`, `CStarAlgebra.quasiRegularUnitary`,
  `CStarAlgebra.quasiRegularHom`, `CStarAlgebra.unitaryMatrixRep_quasiRegularHom`,
  `CStarAlgebra.unitaryMatrixRep_quasiRegularHom_finInflation`,
  `CStarAlgebra.quasiRegularHom_isTracialVector_iff`,
  `CStarAlgebra.not_isGroupCharacter_subgroupIndicator_swapFin3`,
  `CStarAlgebra.isGroupCharacter_subgroupIndicator_bot_permFin3`,
  `CStarAlgebra.isGroupCharacter_subgroupIndicator_top_permFin3`: quasi-regular representation,
  realization of $\mathbf{1}_H \otimes I_k$, traciality-normality equivalence, and $S_3$ witnesses.
-/

open scoped ComplexOrder ENNReal InnerProductSpace Matrix

public section

namespace CStarAlgebra

universe u v

/-! ### Section 1: Restriction of Representation Types and CP Maps to a Discrete Group -/

section GroupRestriction

variable {Γ : Type u} [Group Γ]

/-- The matrix-valued function `g ↦ [⟪v i, π(δ_g) v j⟫]` on `Γ` obtained by restricting
`repType π v` to canonical group generators `GroupCStarAlgebra.ofGroup Γ g`. -/
@[expose] noncomputable def unitaryMatrixRep {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    Γ → Matrix (Fin k) (Fin k) ℂ :=
  fun g ↦ Matrix.of fun i j ↦ ⟪v i, π (GroupCStarAlgebra.ofGroup Γ g) (v j)⟫_ℂ

/-- Definitional unfolding of `CStarAlgebra.unitaryMatrixRep`. -/
theorem unitaryMatrixRep_def {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    unitaryMatrixRep π v =
      fun g ↦ Matrix.of fun i j ↦ ⟪v i, π (GroupCStarAlgebra.ofGroup Γ g) (v j)⟫_ℂ := by rfl

/-- Entrywise evaluation of `CStarAlgebra.unitaryMatrixRep`. -/
@[simp] theorem unitaryMatrixRep_apply_entry {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H))
    (g : Γ) (i j : Fin k) :
    unitaryMatrixRep π v g i j = ⟪v i, π (GroupCStarAlgebra.ofGroup Γ g) (v j)⟫_ℂ := by rfl

/-- Restriction of `φ : WeakMatrixMap (GroupCStarAlgebra Γ) k` to the canonical group generators
`GroupCStarAlgebra.ofGroup Γ g`. -/
@[expose] noncomputable def groupCPToMatrixPosDef {k : ℕ}
    (φ : WeakMatrixMap (GroupCStarAlgebra Γ) k) : Γ → Matrix (Fin k) (Fin k) ℂ :=
  fun g ↦ CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroup Γ g))

/-- Definitional unfolding of `CStarAlgebra.groupCPToMatrixPosDef`. -/
theorem groupCPToMatrixPosDef_def {k : ℕ} (φ : WeakMatrixMap (GroupCStarAlgebra Γ) k) :
    groupCPToMatrixPosDef φ =
      fun g ↦ CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroup Γ g)) := by
  rfl

/-- Group-element evaluation of `CStarAlgebra.groupCPToMatrixPosDef`. -/
@[simp] theorem groupCPToMatrixPosDef_apply {k : ℕ} (φ : WeakMatrixMap (GroupCStarAlgebra Γ) k)
    (g : Γ) :
    groupCPToMatrixPosDef φ g =
      CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroup Γ g)) := by rfl

/-- Entrywise evaluation of `CStarAlgebra.groupCPToMatrixPosDef`. -/
@[simp] theorem groupCPToMatrixPosDef_apply_entry {k : ℕ}
    (φ : WeakMatrixMap (GroupCStarAlgebra Γ) k) (g : Γ) (i j : Fin k) :
    groupCPToMatrixPosDef φ g i j =
      (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroup Γ g))) i j := by rfl

/-- Restricting a representation type `repType π v` to `Γ` recovers `unitaryMatrixRep π v`. -/
theorem groupCPToMatrixPosDef_repType {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    groupCPToMatrixPosDef (repType π v) = unitaryMatrixRep π v := by
  ext g i j; exact repType_apply_entry π v (GroupCStarAlgebra.ofGroup Γ g) i j

private lemma ofGroup_inv_mul (h g : Γ) :
    (GroupCStarAlgebra.ofGroup Γ (h⁻¹ * g) : GroupCStarAlgebra Γ) =
      star (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ) *
        (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) := by
  rw [map_mul, map_inv, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]

/-- Every matrix-valued group function `unitaryMatrixRep π v` is positive definite. -/
theorem isMatrixPosDef_unitaryMatrixRep {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {k : ℕ}
    (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)) :
    IsMatrixPosDef k (unitaryMatrixRep π v) := by
  rw [isMatrixPosDef_iff]; intro s c
  let w : H := ∑ j : Fin k, ∑ g ∈ s, c j g • π (GroupCStarAlgebra.ofGroup Γ g) (v j)
  have hterm : ∀ (i j : Fin k) (h g : Γ),
      ⟪c i h • π (GroupCStarAlgebra.ofGroup Γ h) (v i),
        c j g • π (GroupCStarAlgebra.ofGroup Γ g) (v j)⟫_ℂ =
      star (c i h) * c j g * unitaryMatrixRep π v (h⁻¹ * g) i j := fun i j h g ↦ by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, unitaryMatrixRep_apply_entry]
    congr 1
    rw [ofGroup_inv_mul, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  have hinner : ⟪w, w⟫_ℂ =
      ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s,
        star (c i h) * c j g * unitaryMatrixRep π v (h⁻¹ * g) i j := by
    change ⟪∑ i : Fin k, ∑ h ∈ s, c i h • π (GroupCStarAlgebra.ofGroup Γ h) (v i),
      ∑ j : Fin k, ∑ g ∈ s, c j g • π (GroupCStarAlgebra.ofGroup Γ g) (v j)⟫_ℂ = _
    simp_rw [sum_inner, inner_sum, hterm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [← hinner]
  exact Complex.nonneg_iff.mpr
    ⟨inner_self_nonneg (𝕜 := ℂ) (x := w), (inner_self_im (𝕜 := ℂ) w).symm⟩

/-- Every completely positive map `φ ∈ cpCone (GroupCStarAlgebra Γ) k` restricts to a
matrix-valued positive definite function on `Γ`. -/
theorem isMatrixPosDef_groupCPToMatrixPosDef {k : ℕ}
    {φ : WeakMatrixMap (GroupCStarAlgebra Γ) k}
    (hφ : φ ∈ cpCone (GroupCStarAlgebra Γ) k) :
    IsMatrixPosDef k (groupCPToMatrixPosDef φ) := by
  rw [← repType_minDilation hφ, groupCPToMatrixPosDef_repType]
  exact isMatrixPosDef_unitaryMatrixRep (minDilationRep hφ) (minDilationTuple hφ)

/-- Every unital completely positive map `φ ∈ ucpSpace (GroupCStarAlgebra Γ) k` restricts to a
unital matrix-valued positive definite function on `Γ`. -/
theorem isUnitalMatrixPosDef_groupCPToMatrixPosDef {k : ℕ}
    {φ : WeakMatrixMap (GroupCStarAlgebra Γ) k}
    (hφ : φ ∈ ucpSpace (GroupCStarAlgebra Γ) k) :
    IsUnitalMatrixPosDef k (groupCPToMatrixPosDef φ) := by
  rw [isUnitalMatrixPosDef_iff]
  refine ⟨isMatrixPosDef_groupCPToMatrixPosDef (mem_ucpSpace_iff.mp hφ).1, ?_⟩
  rw [groupCPToMatrixPosDef_apply, map_one, Submonoid.coe_one, (mem_ucpSpace_iff.mp hφ).2]
  ext i j
  rw [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply, Matrix.one_apply]

/-- A bounded linear functional on `GroupCStarAlgebra Γ` is tracial if and only if its restriction
to canonical group elements is a group character (conjugation-invariant class function). -/
theorem isTracialFunctional_iff_isGroupCharacter (τ : GroupCStarAlgebra Γ →L[ℂ] ℂ) :
    IsTracialFunctional τ.toLinearMap ↔
      IsGroupCharacter (fun g : Γ ↦ τ (GroupCStarAlgebra.ofGroup Γ g)) := by
  rw [isTracialFunctional_iff, isGroupCharacter_iff]
  constructor
  · intro hτ g h
    have hmul : (GroupCStarAlgebra.ofGroup Γ (g⁻¹ * h * g) : GroupCStarAlgebra Γ) =
        ((GroupCStarAlgebra.ofGroup Γ g⁻¹ : GroupCStarAlgebra Γ) *
          (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ)) *
          (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) := by simp [map_mul]
    have hback : (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) *
        ((GroupCStarAlgebra.ofGroup Γ g⁻¹ : GroupCStarAlgebra Γ) *
          (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ)) =
        (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ) := by
      rw [← Submonoid.coe_mul, ← Submonoid.coe_mul, ← map_mul, ← map_mul, mul_inv_cancel_left]
    change τ.toLinearMap (GroupCStarAlgebra.ofGroup Γ (g⁻¹ * h * g)) =
      τ.toLinearMap (GroupCStarAlgebra.ofGroup Γ h)
    rw [hmul, hτ, hback]
  · intro hchar
    have hgroup : ∀ g h : Γ,
        τ ((GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) *
            (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ)) =
          τ ((GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ) *
            (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ)) := fun g h ↦ by
      have h1 : (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) *
          (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ) =
          GroupCStarAlgebra.ofGroup Γ (g * h) := by simp [map_mul]
      have h2 : (GroupCStarAlgebra.ofGroup Γ h : GroupCStarAlgebra Γ) *
          (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) =
          GroupCStarAlgebra.ofGroup Γ (g⁻¹ * (g * h) * g) := by simp [map_mul]
      rw [h1, h2]; exact (hchar g (g * h)).symm
    have halg : ∀ x y : GroupAlgebra Γ,
        τ (GroupCStarAlgebra.ofGroupAlgebra Γ x * GroupCStarAlgebra.ofGroupAlgebra Γ y) =
          τ (GroupCStarAlgebra.ofGroupAlgebra Γ y * GroupCStarAlgebra.ofGroupAlgebra Γ x) := by
      intro x; induction x using GroupAlgebra.induction_linear with
      | zero => intro y; simp
      | add x₁ x₂ hx₁ hx₂ => intro y; simp only [map_add, add_mul, mul_add, hx₁ y, hx₂ y]
      | single_case g c =>
        intro y; induction y using GroupAlgebra.induction_linear with
        | zero => simp
        | add y₁ y₂ hy₁ hy₂ => simp only [map_add, mul_add, add_mul, hy₁, hy₂]
        | single_case h d =>
          have hx : GroupAlgebra.single g c = c • GroupAlgebra.single g 1 := by
            rw [GroupAlgebra.smul_single, mul_one]
          have hy : GroupAlgebra.single h d = d • GroupAlgebra.single h 1 := by
            rw [GroupAlgebra.smul_single, mul_one]
          rw [hx, hy, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            mul_smul_comm, map_smul, map_smul, map_smul, map_smul, ← GroupCStarAlgebra.coe_ofGroup,
            ← GroupCStarAlgebra.coe_ofGroup, hgroup g h, smul_comm]
    have hright : ∀ (x : GroupAlgebra Γ) (b : GroupCStarAlgebra Γ),
        τ (GroupCStarAlgebra.ofGroupAlgebra Γ x * b) =
          τ (b * GroupCStarAlgebra.ofGroupAlgebra Γ x) := fun x b ↦
      GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on b
        (isClosed_eq (τ.continuous.comp (continuous_const.mul continuous_id))
          (τ.continuous.comp (continuous_id.mul continuous_const))) fun y ↦ halg x y
    intro a b; change τ (a * b) = τ (b * a)
    refine GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on a
      (isClosed_eq (τ.continuous.comp (continuous_id.mul continuous_const))
        (τ.continuous.comp (continuous_const.mul continuous_id))) fun x ↦ hright x b

/-- The restriction map `groupCPToMatrixPosDef` is continuous from the weak* topology on
`WeakMatrixMap (GroupCStarAlgebra Γ) k` to pointwise convergence on `Γ →
  Matrix (Fin k) (Fin k) ℂ`. -/
theorem continuous_groupCPToMatrixPosDef (k : ℕ) :
    Continuous (groupCPToMatrixPosDef (Γ := Γ) (k := k)) :=
  continuous_pi fun g ↦ continuous_pi fun i ↦ continuous_pi fun j ↦
    (weakMatrixMap_continuous_iff.mp continuous_id)
      (GroupCStarAlgebra.ofGroup Γ g : GroupCStarAlgebra Γ) i j

/-- Two weak* matrix maps on `GroupCStarAlgebra Γ` coincide if they agree on all canonical group
generators `GroupCStarAlgebra.ofGroup Γ g`. -/
theorem groupCPToMatrixPosDef_injective (k : ℕ) :
    Function.Injective (groupCPToMatrixPosDef (Γ := Γ) (k := k)) := by
  intro φ ψ h
  have hgroup : ∀ g : Γ,
      ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroup Γ g) =
        ofWeakMatrixMap ψ (GroupCStarAlgebra.ofGroup Γ g) := fun g ↦
    CStarMatrix.ofMatrix.symm.injective (congr_fun h g)
  have halg : ∀ f : GroupAlgebra Γ,
      ofWeakMatrixMap φ (GroupCStarAlgebra.ofGroupAlgebra Γ f) =
        ofWeakMatrixMap ψ (GroupCStarAlgebra.ofGroupAlgebra Γ f) := by
    intro f; induction f using GroupAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single_case g c =>
      have hsingle : GroupAlgebra.single g c = c • GroupAlgebra.single g 1 := by
        rw [GroupAlgebra.smul_single, mul_one]
      rw [hsingle, map_smul, map_smul, map_smul, ← GroupCStarAlgebra.coe_ofGroup, hgroup g]
  apply ofWeakMatrixMap_injective; refine ContinuousLinearMap.ext fun a ↦ ?_
  refine GroupCStarAlgebra.denseRange_ofGroupAlgebra.induction_on a
    (isClosed_eq (ofWeakMatrixMap φ).continuous (ofWeakMatrixMap ψ).continuous) halg

end GroupRestriction

/-! ### Section 2: GNS/Stinespring Realization of Matrix-Valued Positive Definite Functions -/

section PosDefGNS

variable {Γ : Type u} [Group Γ]

private noncomputable def posDefForm {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (x y : (Fin k × Γ) →₀ ℂ) : ℂ :=
  x.sum fun p c ↦ y.sum fun q d ↦ star c * d * φ (p.2⁻¹ * q.2) p.1 q.1

private lemma posDefForm_add_left {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (x₁ x₂ y : (Fin k × Γ) →₀ ℂ) :
    posDefForm φ (x₁ + x₂) y = posDefForm φ x₁ y + posDefForm φ x₂ y := by
  unfold posDefForm
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) fun p c₁ c₂ ↦ by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun q _ ↦ by simp [star_add, add_mul]]

private lemma posDefForm_add_right {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (x y₁ y₂ : (Fin k × Γ) →₀ ℂ) :
    posDefForm φ x (y₁ + y₂) = posDefForm φ x y₁ + posDefForm φ x y₂ := by
  unfold posDefForm; rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun p _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by ring

private lemma posDefForm_smul_left {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (r : ℂ) (x y : (Fin k × Γ) →₀ ℂ) :
    posDefForm φ (r • x) y = star r * posDefForm φ x y := by
  unfold posDefForm
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun q _ ↦ by rw [smul_eq_mul, star_mul']; ring

private lemma posDefForm_smul_right {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (r : ℂ) (x y : (Fin k × Γ) →₀ ℂ) :
    posDefForm φ x (r • y) = r * posDefForm φ x y := by
  unfold posDefForm; rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun q _ ↦ by ring

private lemma posDefForm_single {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) (h g : Γ) (c d : ℂ) :
    posDefForm φ (Finsupp.single (i, h) c) (Finsupp.single (j, g) d) =
      star c * d * φ (h⁻¹ * g) i j := by
  unfold posDefForm
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

private lemma posDefForm_self_nonneg {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (x : (Fin k × Γ) →₀ ℂ) : 0 ≤ posDefForm φ x x := by
  classical
  let s : Finset Γ := x.support.image Prod.snd
  let c : Fin k → Γ → ℂ := fun i g ↦ x (i, g)
  have hsub : x.support ⊆ (Finset.univ : Finset (Fin k)) ×ˢ s := fun p hp ↦
    Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image_of_mem Prod.snd hp⟩
  have heq : posDefForm φ x x =
      ∑ i : Fin k, ∑ j : Fin k, ∑ g ∈ s, ∑ h ∈ s,
        star (c i h) * c j g * φ (h⁻¹ * g) i j := by
    unfold posDefForm Finsupp.sum
    have hinner : ∀ p : Fin k × Γ,
        ∑ q ∈ x.support, star (x p) * x q * φ (p.2⁻¹ * q.2) p.1 q.1 =
          ∑ q ∈ (Finset.univ : Finset (Fin k)) ×ˢ s,
            star (x p) * x q * φ (p.2⁻¹ * q.2) p.1 q.1 := fun p ↦
      Finset.sum_subset hsub fun q _ hq ↦ by simp [Finsupp.notMem_support_iff.mp hq]
    simp_rw [hinner]
    rw [Finset.sum_subset hsub fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [Finsupp.notMem_support_iff.mp hp]]
    simp_rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [heq]; exact (isMatrixPosDef_iff.mp hφ) s c

private lemma posDefForm_self_star {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (z : (Fin k × Γ) →₀ ℂ) :
    star (posDefForm φ z z) = posDefForm φ z z := by
  have him : (posDefForm φ z z).im = 0 :=
    (Complex.nonneg_iff.mp (posDefForm_self_nonneg hφ z)).2.symm
  exact Complex.ext (by simp) (by simp [him])

private lemma posDefForm_conj_symm {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (x y : (Fin k × Γ) →₀ ℂ) :
    star (posDefForm φ y x) = posDefForm φ x y := by
  have hx := posDefForm_self_star hφ x
  have hy := posDefForm_self_star hφ y
  have h1 := posDefForm_self_star hφ (x + y)
  simp only [posDefForm_add_left, posDefForm_add_right, star_add, hx, hy] at h1
  have hstarI : star Complex.I = -Complex.I := by simp
  have hstarNegI : star (-Complex.I) = Complex.I := by simp
  have h2 := posDefForm_self_star hφ (x + Complex.I • y)
  simp only [posDefForm_add_left, posDefForm_add_right, posDefForm_smul_left,
    posDefForm_smul_right, star_add, star_mul', hx, hy, hstarI, hstarNegI] at h2
  have h3 : (star (posDefForm φ x y) + star (posDefForm φ y x)) -
      (posDefForm φ x y + posDefForm φ y x) = 0 := by linear_combination h1
  have h4 : (-Complex.I * star (posDefForm φ x y) + Complex.I * star (posDefForm φ y x)) -
      (Complex.I * posDefForm φ x y - Complex.I * posDefForm φ y x) = 0 := by
    linear_combination h2
  have h5 : (star (posDefForm φ y x) - star (posDefForm φ x y)) -
      (posDefForm φ x y - posDefForm φ y x) = 0 := by
    calc (star (posDefForm φ y x) - star (posDefForm φ x y)) -
          (posDefForm φ x y - posDefForm φ y x)
        = (-Complex.I) * ((-Complex.I * star (posDefForm φ x y) +
            Complex.I * star (posDefForm φ y x)) -
            (Complex.I * posDefForm φ x y - Complex.I * posDefForm φ y x)) := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = 0 := by rw [h4, mul_zero]
  have h6 : (2 : ℂ) * (star (posDefForm φ y x) - posDefForm φ x y) = 0 := by
    linear_combination h3 + h5
  exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (by norm_num))

private lemma posDefForm_equivMapDomain_mulLeft {k : ℕ} (φ : Γ → Matrix (Fin k) (Fin k) ℂ)
    (g : Γ) (x y : (Fin k × Γ) →₀ ℂ) :
    let e : Fin k × Γ ≃ Fin k × Γ := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft g)
    posDefForm φ (Finsupp.equivMapDomain e x) (Finsupp.equivMapDomain e y) = posDefForm φ x y := by
  intro e; unfold posDefForm
  rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index_inj e.injective]
  refine Finsupp.sum_congr fun p _ ↦ ?_
  rw [Finsupp.sum_mapDomain_index_inj e.injective]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  have hgrp : (g * p.2)⁻¹ * (g * q.2) = p.2⁻¹ * q.2 := by group
  change star (x p) * y q * φ ((g * p.2)⁻¹ * (g * q.2)) p.1 q.1 = _
  rw [hgrp]

@[nolint unusedArguments]
private def PrePosDefSpace {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (_hφ : IsMatrixPosDef k φ) : Type u := (Fin k × Γ) →₀ ℂ

private noncomputable instance instAddCommGroupPrePosDefSpace {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    AddCommGroup (PrePosDefSpace hφ) :=
  inferInstanceAs (AddCommGroup ((Fin k × Γ) →₀ ℂ))

private noncomputable instance instModulePrePosDefSpace {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    Module ℂ (PrePosDefSpace hφ) :=
  inferInstanceAs (Module ℂ ((Fin k × Γ) →₀ ℂ))

@[instance_reducible]
private noncomputable def prePosDefCore {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) : PreInnerProductSpace.Core ℂ (PrePosDefSpace hφ) where
  inner x y := posDefForm φ x y
  conj_inner_symm x y := posDefForm_conj_symm hφ x y
  re_inner_nonneg x := (Complex.nonneg_iff.mp (posDefForm_self_nonneg hφ x)).1
  add_left x y z := posDefForm_add_left φ x y z
  smul_left x y r := posDefForm_smul_left φ r x y

private noncomputable instance instSeminormedAddCommGroupPrePosDefSpace {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    SeminormedAddCommGroup (PrePosDefSpace hφ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := prePosDefCore hφ)

private noncomputable instance instInnerProductSpacePrePosDefSpace {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    InnerProductSpace ℂ (PrePosDefSpace hφ) :=
  InnerProductSpace.ofCore (prePosDefCore hφ)

private lemma equivMapDomain_add' {α : Type*} (e : α ≃ α) (x y : α →₀ ℂ) :
    Finsupp.equivMapDomain e (x + y) = Finsupp.equivMapDomain e x + Finsupp.equivMapDomain e y := by
  ext p; simp [Finsupp.equivMapDomain_apply]

private lemma equivMapDomain_smul' {α : Type*} (e : α ≃ α) (c : ℂ) (x : α →₀ ℂ) :
    Finsupp.equivMapDomain e (c • x) = c • Finsupp.equivMapDomain e x := by
  ext p; simp [Finsupp.equivMapDomain_apply]

private lemma equivMapDomain_symm_self' {α : Type*} (e : α ≃ α) (x : α →₀ ℂ) :
    Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e x) = x := by
  ext p; simp [Finsupp.equivMapDomain_apply]

private lemma equivMapDomain_self_symm' {α : Type*} (e : α ≃ α) (x : α →₀ ℂ) :
    Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm x) = x := by
  ext p; simp [Finsupp.equivMapDomain_apply]

private lemma equivMapDomain_refl' {α : Type*} (x : α →₀ ℂ) :
    Finsupp.equivMapDomain (Equiv.refl α) x = x := by
  ext p; simp

private lemma equivMapDomain_trans' {α : Type*} (e₁ e₂ : α ≃ α) (x : α →₀ ℂ) :
    Finsupp.equivMapDomain (e₂.trans e₁) x =
      Finsupp.equivMapDomain e₁ (Finsupp.equivMapDomain e₂ x) := by
  ext p; simp [Finsupp.equivMapDomain_apply]

private noncomputable def leftTranslatePre {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (g : Γ) : PrePosDefSpace hφ ≃ₗᵢ[ℂ] PrePosDefSpace hφ :=
  let e : Fin k × Γ ≃ Fin k × Γ := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft g)
  { toFun := fun x ↦ Finsupp.equivMapDomain e x
    invFun := fun x ↦ Finsupp.equivMapDomain e.symm x
    map_add' := fun x y ↦ equivMapDomain_add' e x y
    map_smul' := fun c x ↦ equivMapDomain_smul' e c x
    left_inv := fun x ↦ equivMapDomain_symm_self' e x
    right_inv := fun x ↦ equivMapDomain_self_symm' e x
    norm_map' := fun x ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
      exact congrArg Complex.re (posDefForm_equivMapDomain_mulLeft φ g x x) }

private lemma leftTranslatePre_single {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (g h : Γ) (i : Fin k) (c : ℂ) :
    leftTranslatePre hφ g (Finsupp.single (i, h) c : PrePosDefSpace hφ) =
      (Finsupp.single (i, g * h) c : PrePosDefSpace hφ) := by
  change Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft g))
    (Finsupp.single (i, h) c) = Finsupp.single (i, g * h) c
  rw [Finsupp.equivMapDomain_single]; rfl

private noncomputable def leftTranslatePreCLM {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (g : Γ) : PrePosDefSpace hφ →L[ℂ] PrePosDefSpace hφ :=
  (leftTranslatePre hφ g).toLinearIsometry.toContinuousLinearMap

private noncomputable def leftTranslateCompl {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) (g : Γ) :
    UniformSpace.Completion (PrePosDefSpace hφ) ≃ₗᵢ[ℂ]
      UniformSpace.Completion (PrePosDefSpace hφ) :=
  let f : UniformSpace.Completion (PrePosDefSpace hφ) →L[ℂ]
      UniformSpace.Completion (PrePosDefSpace hφ) :=
    ContinuousLinearMap.completion (leftTranslatePreCLM hφ g)
  let fInv : UniformSpace.Completion (PrePosDefSpace hφ) →L[ℂ]
      UniformSpace.Completion (PrePosDefSpace hφ) :=
    ContinuousLinearMap.completion
      (leftTranslatePre hφ g).symm.toLinearIsometry.toContinuousLinearMap
  { toFun := f, invFun := fInv, map_add' := map_add f, map_smul' := map_smul f
    left_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (fInv.continuous.comp f.continuous) continuous_id) fun x ↦ by
        simp only [f, fInv, ContinuousLinearMap.completion_apply_coe]
        exact congrArg _ ((leftTranslatePre hφ g).symm_apply_apply x)
    right_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (f.continuous.comp fInv.continuous) continuous_id) fun x ↦ by
        simp only [f, fInv, ContinuousLinearMap.completion_apply_coe]
        exact congrArg _ ((leftTranslatePre hφ g).apply_symm_apply x)
    norm_map' := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq (continuous_norm.comp f.continuous) continuous_norm) fun x ↦ by
        change ‖f x‖ = ‖(x : UniformSpace.Completion (PrePosDefSpace hφ))‖
        simp only [f, ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe]
        exact (leftTranslatePre hφ g).norm_map x }

private noncomputable def posDefUnitaryRep {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) :
    Γ →* unitary (UniformSpace.Completion (PrePosDefSpace hφ) →L[ℂ]
      UniformSpace.Completion (PrePosDefSpace hφ)) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := leftTranslateCompl hφ
      map_one' := by
        ext z; refine UniformSpace.Completion.induction_on z
          (isClosed_eq (leftTranslateCompl hφ 1).continuous continuous_id) fun x ↦ ?_
        change (ContinuousLinearMap.completion (leftTranslatePreCLM hφ 1)) x = x
        rw [ContinuousLinearMap.completion_apply_coe]
        congr 1
        let e1 := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft (1 : Γ))
        have he1 : e1 = Equiv.refl (Fin k × Γ) := by ext q <;> simp [e1]
        have hx : Finsupp.equivMapDomain e1 (x : (Fin k × Γ) →₀ ℂ) = x := by
          rw [he1]; exact equivMapDomain_refl' x
        exact hx
      map_mul' := fun g₁ g₂ ↦ by
        ext z; refine UniformSpace.Completion.induction_on z
          (isClosed_eq (leftTranslateCompl hφ (g₁ * g₂)).continuous
            ((leftTranslateCompl hφ g₁).continuous.comp (leftTranslateCompl hφ g₂).continuous))
          fun x ↦ ?_
        change (ContinuousLinearMap.completion (leftTranslatePreCLM hφ (g₁ * g₂))) x =
          (ContinuousLinearMap.completion (leftTranslatePreCLM hφ g₁))
            ((ContinuousLinearMap.completion (leftTranslatePreCLM hφ g₂)) x)
        simp only [ContinuousLinearMap.completion_apply_coe]
        congr 1
        let e12 := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft (g₁ * g₂))
        let e1 := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft g₁)
        let e2 := Equiv.prodCongr (Equiv.refl (Fin k)) (Equiv.mulLeft g₂)
        have he : e12 = e2.trans e1 := by ext q <;> simp [e12, e1, e2, mul_assoc]
        have hx : Finsupp.equivMapDomain e12 (x : (Fin k × Γ) →₀ ℂ) =
            Finsupp.equivMapDomain e1 (Finsupp.equivMapDomain e2 (x : (Fin k × Γ) →₀ ℂ)) := by
          rw [he]; exact equivMapDomain_trans' e1 e2 x
        exact hx }

/-- GNS/Stinespring realization: every matrix-valued positive definite function on `Γ` arises as
`unitaryMatrixRep π v` for a unital `*`-representation `π` of `GroupCStarAlgebra Γ` on a Hilbert
space `H : Type u` and a `k`-tuple `v : PiLp 2 (fun _ : Fin k ↦ H)`. -/
theorem exists_unitaryMatrixRep_eq_of_isMatrixPosDef {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)),
      unitaryMatrixRep π v = φ := by
  let H := UniformSpace.Completion (PrePosDefSpace hφ)
  let π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H) := GroupCStarAlgebra.lift (posDefUnitaryRep hφ)
  let e : Fin k → PrePosDefSpace hφ := fun i ↦ Finsupp.single (i, (1 : Γ)) (1 : ℂ)
  let v : PiLp 2 (fun _ : Fin k ↦ H) :=
    WithLp.toLp 2 fun i : Fin k ↦ (e i : UniformSpace.Completion (PrePosDefSpace hφ))
  refine ⟨H, inferInstance, inferInstance, inferInstance, π, v, ?_⟩
  ext g i j; rw [unitaryMatrixRep_apply_entry]
  dsimp only [π, v]; rw [GroupCStarAlgebra.lift_ofGroup]
  change ⟪(e i : UniformSpace.Completion (PrePosDefSpace hφ)),
    (ContinuousLinearMap.completion (leftTranslatePreCLM hφ g)) (e j)⟫_ℂ = φ g i j
  rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.inner_coe]
  change posDefForm φ (Finsupp.single (i, (1 : Γ)) (1 : ℂ))
    (leftTranslatePre hφ g (Finsupp.single (j, (1 : Γ)) (1 : ℂ))) = φ g i j
  rw [leftTranslatePre_single, posDefForm_single]; simp

/-- Unital GNS/Stinespring realization: every unital matrix-valued positive definite function on
`Γ` arises as `unitaryMatrixRep π v` for an orthonormal `k`-tuple `v`. -/
theorem exists_unitaryMatrixRep_eq_of_isUnitalMatrixPosDef {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsUnitalMatrixPosDef k φ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : PiLp 2 (fun _ : Fin k ↦ H)),
      Orthonormal ℂ v.ofLp ∧ unitaryMatrixRep π v = φ := by
  have hφ' := isUnitalMatrixPosDef_iff.mp hφ
  rcases exists_unitaryMatrixRep_eq_of_isMatrixPosDef hφ'.1 with ⟨H, _, _, _, π, v, hrep⟩
  refine ⟨H, inferInstance, inferInstance, inferInstance, π, v, ?_, hrep⟩
  rw [← repType_eq_one_iff_orthonormal π v]; ext i j
  change (CStarMatrix.ofMatrix.symm (ofWeakMatrixMap (repType π v) 1)) i j =
    (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) ℂ)) i j
  have h1 : (1 : GroupCStarAlgebra Γ) = GroupCStarAlgebra.ofGroup Γ 1 := by
    rw [map_one, Submonoid.coe_one]
  rw [h1, ← groupCPToMatrixPosDef_apply_entry, groupCPToMatrixPosDef_repType, hrep, hφ'.2,
    CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply, Matrix.one_apply]

/-- Every matrix-valued positive definite function on `Γ` extends to a completely positive map
`ψ ∈ cpCone (GroupCStarAlgebra Γ) k`. -/
theorem exists_cp_groupCPToMatrixPosDef_eq {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    ∃ ψ ∈ cpCone (GroupCStarAlgebra Γ) k, groupCPToMatrixPosDef ψ = φ := by
  rcases exists_unitaryMatrixRep_eq_of_isMatrixPosDef hφ with ⟨H, _, _, _, π, v, hrep⟩
  exact ⟨repType π v, repType_mem_cpCone π v, (groupCPToMatrixPosDef_repType π v).trans hrep⟩

/-- Every unital matrix-valued positive definite function on `Γ` extends to a unital completely
positive map `ψ ∈ ucpSpace (GroupCStarAlgebra Γ) k`. -/
theorem exists_ucp_groupCPToMatrixPosDef_eq {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsUnitalMatrixPosDef k φ) :
    ∃ ψ ∈ ucpSpace (GroupCStarAlgebra Γ) k, groupCPToMatrixPosDef ψ = φ := by
  rcases exists_unitaryMatrixRep_eq_of_isUnitalMatrixPosDef hφ with ⟨H, _, _, _, π, v, hv, hrep⟩
  exact ⟨repType π v,
    mem_ucpSpace_iff.mpr ⟨repType_mem_cpCone π v, (repType_eq_one_iff_orthonormal π v).mpr hv⟩,
    (groupCPToMatrixPosDef_repType π v).trans hrep⟩

/-- The unique completely positive extension `WeakMatrixMap (GroupCStarAlgebra Γ) k` of a
matrix-valued positive definite function `φ` on `Γ`. -/
@[expose] noncomputable def matrixPosDefToGroupCP {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    WeakMatrixMap (GroupCStarAlgebra Γ) k :=
  (exists_cp_groupCPToMatrixPosDef_eq hφ).choose

/-- Definitional unfolding of `CStarAlgebra.matrixPosDefToGroupCP`. -/
theorem matrixPosDefToGroupCP_def {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) :
    matrixPosDefToGroupCP hφ = (exists_cp_groupCPToMatrixPosDef_eq hφ).choose := by rfl

/-- `matrixPosDefToGroupCP hφ` lies in `cpCone (GroupCStarAlgebra Γ) k`. -/
theorem matrixPosDefToGroupCP_mem_cpCone {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsMatrixPosDef k φ) :
    matrixPosDefToGroupCP hφ ∈ cpCone (GroupCStarAlgebra Γ) k :=
  (exists_cp_groupCPToMatrixPosDef_eq hφ).choose_spec.1

/-- Restricting `matrixPosDefToGroupCP hφ` back to `Γ` recovers `φ`. -/
@[simp] theorem groupCPToMatrixPosDef_matrixPosDefToGroupCP {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) :
    groupCPToMatrixPosDef (matrixPosDefToGroupCP hφ) = φ :=
  (exists_cp_groupCPToMatrixPosDef_eq hφ).choose_spec.2

/-- Evaluating `matrixPosDefToGroupCP hφ` on a canonical group generator `ofGroup Γ g`. -/
@[simp] theorem matrixPosDefToGroupCP_apply_ofGroup {k : ℕ}
    {φ : Γ → Matrix (Fin k) (Fin k) ℂ} (hφ : IsMatrixPosDef k φ) (g : Γ) :
    ofWeakMatrixMap (matrixPosDefToGroupCP hφ) (GroupCStarAlgebra.ofGroup Γ g) =
      CStarMatrix.ofMatrix (φ g) := by
  apply CStarMatrix.ofMatrix.symm.injective
  rw [Equiv.symm_apply_apply, ← groupCPToMatrixPosDef_apply,
    groupCPToMatrixPosDef_matrixPosDefToGroupCP]

/-- Applying `matrixPosDefToGroupCP` to the restriction of `ψ ∈ cpCone` recovers `ψ`. -/
@[simp] theorem matrixPosDefToGroupCP_groupCPToMatrixPosDef {k : ℕ}
    {ψ : WeakMatrixMap (GroupCStarAlgebra Γ) k}
    (hψ : ψ ∈ cpCone (GroupCStarAlgebra Γ) k) :
    matrixPosDefToGroupCP (isMatrixPosDef_groupCPToMatrixPosDef hψ) = ψ :=
  groupCPToMatrixPosDef_injective k (groupCPToMatrixPosDef_matrixPosDefToGroupCP _)

/-- If `φ` is unital positive definite, then `matrixPosDefToGroupCP hφ.1 ∈ ucpSpace`. -/
theorem matrixPosDefToGroupCP_mem_ucpSpace {k : ℕ} {φ : Γ → Matrix (Fin k) (Fin k) ℂ}
    (hφ : IsUnitalMatrixPosDef k φ) :
    matrixPosDefToGroupCP (isUnitalMatrixPosDef_iff.mp hφ).1 ∈
      ucpSpace (GroupCStarAlgebra Γ) k := by
  have hφ' := isUnitalMatrixPosDef_iff.mp hφ
  refine mem_ucpSpace_iff.mpr ⟨matrixPosDefToGroupCP_mem_cpCone hφ'.1, ?_⟩
  have h1 : (1 : GroupCStarAlgebra Γ) = GroupCStarAlgebra.ofGroup Γ 1 := by
    rw [map_one, Submonoid.coe_one]
  rw [h1, matrixPosDefToGroupCP_apply_ofGroup, hφ'.2]; ext i j
  change (CStarMatrix.ofMatrix.symm (CStarMatrix.ofMatrix (1 : Matrix (Fin k) (Fin k) ℂ))) i j =
    (CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) ℂ)) i j
  rw [Equiv.symm_apply_apply, CStarMatrix.ofMatrix_symm_apply, CStarMatrix.one_apply,
    Matrix.one_apply]

end PosDefGNS

section PosDefEquiv

/-- Canonical bijection between `cpCone (GroupCStarAlgebra Γ) k` and matrix-valued positive
definite functions on `Γ`. -/
@[expose] noncomputable def cpGroupEquivMatrixPosDef (Γ : Type u) [Group Γ] (k : ℕ) :
    cpCone (GroupCStarAlgebra Γ) k ≃
      {φ : Γ → Matrix (Fin k) (Fin k) ℂ // IsMatrixPosDef k φ} where
  toFun ψ := ⟨groupCPToMatrixPosDef ψ.1, isMatrixPosDef_groupCPToMatrixPosDef ψ.2⟩
  invFun φ := ⟨matrixPosDefToGroupCP φ.2, matrixPosDefToGroupCP_mem_cpCone φ.2⟩
  left_inv ψ := Subtype.ext (matrixPosDefToGroupCP_groupCPToMatrixPosDef ψ.2)
  right_inv φ := Subtype.ext (groupCPToMatrixPosDef_matrixPosDefToGroupCP φ.2)

/-- Definitional unfolding of `CStarAlgebra.cpGroupEquivMatrixPosDef`. -/
theorem cpGroupEquivMatrixPosDef_def (Γ : Type u) [Group Γ] (k : ℕ)
    (ψ : cpCone (GroupCStarAlgebra Γ) k) :
    cpGroupEquivMatrixPosDef Γ k ψ =
      ⟨groupCPToMatrixPosDef ψ.1, isMatrixPosDef_groupCPToMatrixPosDef ψ.2⟩ := by rfl

/-- Evaluation of `CStarAlgebra.cpGroupEquivMatrixPosDef`. -/
@[simp] theorem cpGroupEquivMatrixPosDef_apply (Γ : Type u) [Group Γ] (k : ℕ)
    (ψ : cpCone (GroupCStarAlgebra Γ) k) :
    (cpGroupEquivMatrixPosDef Γ k ψ).1 = groupCPToMatrixPosDef ψ.1 := by rfl

/-- Inverse evaluation of `CStarAlgebra.cpGroupEquivMatrixPosDef`. -/
@[simp] theorem cpGroupEquivMatrixPosDef_symm_apply (Γ : Type u) [Group Γ] (k : ℕ)
    (φ : {φ : Γ → Matrix (Fin k) (Fin k) ℂ // IsMatrixPosDef k φ}) :
    ((cpGroupEquivMatrixPosDef Γ k).symm φ).1 = matrixPosDefToGroupCP φ.2 := by rfl

/-- Canonical bijection between `ucpSpace (GroupCStarAlgebra Γ) k` and unital matrix-valued
positive definite functions on `Γ`. -/
@[expose] noncomputable def ucpGroupEquivUnitalMatrixPosDef (Γ : Type u) [Group Γ] (k : ℕ) :
    ucpSpace (GroupCStarAlgebra Γ) k ≃
      {φ : Γ → Matrix (Fin k) (Fin k) ℂ // IsUnitalMatrixPosDef k φ} where
  toFun ψ := ⟨groupCPToMatrixPosDef ψ.1, isUnitalMatrixPosDef_groupCPToMatrixPosDef ψ.2⟩
  invFun φ :=
    ⟨matrixPosDefToGroupCP (isUnitalMatrixPosDef_iff.mp φ.2).1,
      matrixPosDefToGroupCP_mem_ucpSpace φ.2⟩
  left_inv ψ :=
    Subtype.ext (matrixPosDefToGroupCP_groupCPToMatrixPosDef (mem_ucpSpace_iff.mp ψ.2).1)
  right_inv φ :=
    Subtype.ext (groupCPToMatrixPosDef_matrixPosDefToGroupCP (isUnitalMatrixPosDef_iff.mp φ.2).1)

/-- Definitional unfolding of `CStarAlgebra.ucpGroupEquivUnitalMatrixPosDef`. -/
theorem ucpGroupEquivUnitalMatrixPosDef_def (Γ : Type u) [Group Γ] (k : ℕ)
    (ψ : ucpSpace (GroupCStarAlgebra Γ) k) :
    ucpGroupEquivUnitalMatrixPosDef Γ k ψ =
      ⟨groupCPToMatrixPosDef ψ.1, isUnitalMatrixPosDef_groupCPToMatrixPosDef ψ.2⟩ := by rfl

/-- Evaluation of `CStarAlgebra.ucpGroupEquivUnitalMatrixPosDef`. -/
@[simp] theorem ucpGroupEquivUnitalMatrixPosDef_apply (Γ : Type u) [Group Γ] (k : ℕ)
    (ψ : ucpSpace (GroupCStarAlgebra Γ) k) :
    (ucpGroupEquivUnitalMatrixPosDef Γ k ψ).1 = groupCPToMatrixPosDef ψ.1 := by rfl

/-- Inverse evaluation of `CStarAlgebra.ucpGroupEquivUnitalMatrixPosDef`. -/
@[simp] theorem ucpGroupEquivUnitalMatrixPosDef_symm_apply (Γ : Type u) [Group Γ] (k : ℕ)
    (φ : {φ : Γ → Matrix (Fin k) (Fin k) ℂ // IsUnitalMatrixPosDef k φ}) :
    ((ucpGroupEquivUnitalMatrixPosDef Γ k).symm φ).1 =
      matrixPosDefToGroupCP (isUnitalMatrixPosDef_iff.mp φ.2).1 := by rfl

/-- For `k > 0`, `ucpGroupEquivUnitalMatrixPosDef` is a homeomorphism between
`ucpSpace (GroupCStarAlgebra Γ) k` (weak* topology) and unital matrix-valued positive definite
functions on `Γ` (pointwise convergence). -/
@[expose] noncomputable def ucpGroupHomeoUnitalMatrixPosDef (Γ : Type u) [Group Γ] {k : ℕ}
    (hk : 0 < k) :
    ucpSpace (GroupCStarAlgebra Γ) k ≃ₜ
      {φ : Γ → Matrix (Fin k) (Fin k) ℂ // IsUnitalMatrixPosDef k φ} :=
  let _ : CompactSpace (ucpSpace (GroupCStarAlgebra Γ) k) :=
    isCompact_iff_compactSpace.mp (isCompact_ucpSpace hk)
  Continuous.homeoOfEquivCompactToT2 (f := ucpGroupEquivUnitalMatrixPosDef Γ k)
    (((continuous_groupCPToMatrixPosDef k).comp continuous_subtype_val).subtype_mk _)

/-- Definitional unfolding of `CStarAlgebra.ucpGroupHomeoUnitalMatrixPosDef`. -/
theorem ucpGroupHomeoUnitalMatrixPosDef_def (Γ : Type u) [Group Γ] {k : ℕ} (hk : 0 < k) :
    (ucpGroupHomeoUnitalMatrixPosDef Γ hk).toEquiv = ucpGroupEquivUnitalMatrixPosDef Γ k := by rfl

/-- Evaluation of `CStarAlgebra.ucpGroupHomeoUnitalMatrixPosDef`. -/
@[simp] theorem ucpGroupHomeoUnitalMatrixPosDef_apply (Γ : Type u) [Group Γ] {k : ℕ} (hk : 0 < k)
    (ψ : ucpSpace (GroupCStarAlgebra Γ) k) :
    (ucpGroupHomeoUnitalMatrixPosDef Γ hk ψ).1 = groupCPToMatrixPosDef ψ.1 := by rfl

end PosDefEquiv

/-! ### Section 3: Left Regular Representation and Traciality of `δ_1` -/

section LeftRegularExample

variable {Γ : Type u} [Group Γ]

private lemma lp_inner_single_one {ι : Type u} [DecidableEq ι] (a : ι)
    (f : lp (fun _ : ι ↦ ℂ) 2) : ⟪lp.single 2 a (1 : ℂ), f⟫_ℂ = f a := by
  rw [lp.inner_single_left]; simp

private lemma unitaryMatrixRep_finInflation_single {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (π : GroupCStarAlgebra Γ →⋆ₐ[ℂ] (H →L[ℂ] H))
    (ξ : H) (k : ℕ) (g : Γ) (i j : Fin k) :
    unitaryMatrixRep (π.finInflation k)
        (WithLp.toLp 2 fun r : Fin k ↦ PiLp.single 2 r ξ) g i j =
      if i = j then ⟪ξ, π (GroupCStarAlgebra.ofGroup Γ g) ξ⟫_ℂ else 0 := by
  rw [unitaryMatrixRep_apply_entry]
  change ⟪PiLp.single 2 i ξ,
    π.finInflation k (GroupCStarAlgebra.ofGroup Γ g) (PiLp.single 2 j ξ)⟫_ℂ = _
  have hact : π.finInflation k (GroupCStarAlgebra.ofGroup Γ g) (PiLp.single 2 j ξ) =
      PiLp.single 2 j (π (GroupCStarAlgebra.ofGroup Γ g) ξ) := by
    ext r; rw [StarAlgHom.finInflation_apply, PiLp.single_apply, PiLp.single_apply]
    split_ifs <;> simp
  rw [hact, PiLp.inner_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro r _ hr; simp [hr]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- For `k = 1`, the representation type of `leftRegularHom Γ` at `δ_1 = lp.single 2 1 1` restricts
to `regularMatrixPosDef Γ 1`. -/
theorem unitaryMatrixRep_leftRegularHom [DecidableEq Γ] :
    unitaryMatrixRep (leftRegularHom Γ)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ lp.single 2 (1 : Γ) (1 : ℂ)) =
      regularMatrixPosDef Γ 1 := by
  ext g i j; rw [unitaryMatrixRep_apply_entry]
  change ⟪lp.single 2 (1 : Γ) (1 : ℂ),
    leftRegularHom Γ (GroupCStarAlgebra.ofGroup Γ g) (lp.single 2 (1 : Γ) (1 : ℂ))⟫_ℂ = _
  rw [lp_inner_single_one, leftRegularHom_ofGroup, leftRegularUnitary_apply_apply, mul_one,
    lp.single_apply]
  have hi : i = 0 := Subsingleton.elim i 0; have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  by_cases hg : g = 1
  · subst hg; simp [regularMatrixPosDef_apply_one]
  · have hginv : g⁻¹ ≠ 1 := by simpa using hg
    simp [Pi.single_eq_of_ne hginv, regularMatrixPosDef_apply_ne_one 1 hg]

/-- The point mass `δ_1 = lp.single 2 (1 : Γ) (1 : ℂ)` is a tracial vector for
`leftRegularHom Γ`. -/
theorem leftRegularHom_isTracialVector [DecidableEq Γ] :
    IsTracialVector (leftRegularHom Γ) (lp.single 2 (1 : Γ) (1 : ℂ)) := by
  let δ : L2Group Γ := lp.single 2 (1 : Γ) (1 : ℂ)
  let τ : GroupCStarAlgebra Γ →L[ℂ] ℂ :=
    (innerSL ℂ δ).comp ((ContinuousLinearMap.apply ℂ (L2Group Γ) δ).comp
      (NonUnitalStarAlgHom.toContinuousLinearMap (leftRegularHom Γ).toNonUnitalStarAlgHom))
  have hchar : IsGroupCharacter (fun g : Γ ↦ τ (GroupCStarAlgebra.ofGroup Γ g)) := by
    rw [isGroupCharacter_iff]; intro g h
    have heq : ∀ x : Γ, τ (GroupCStarAlgebra.ofGroup Γ x) = regularMatrixPosDef Γ 1 x 0 0 := by
      intro x; rw [← unitaryMatrixRep_leftRegularHom, unitaryMatrixRep_apply_entry]; rfl
    rw [heq, heq]
    exact congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (isGroupCharacter_iff.mp (isGroupCharacter_regularMatrixPosDef Γ 1) g h)
  exact isTracialVector_iff.mpr
    (isTracialFunctional_iff.mp ((isTracialFunctional_iff_isGroupCharacter τ).mpr hchar))

/-- For general `k : ℕ`, the `k`-fold inflation `(leftRegularHom Γ).finInflation k` with the
orthonormal basis `i ↦ PiLp.single 2 i δ_1` realizes `regularMatrixPosDef Γ k`. -/
theorem unitaryMatrixRep_leftRegularHom_finInflation [DecidableEq Γ] (k : ℕ) :
    unitaryMatrixRep ((leftRegularHom Γ).finInflation k)
        (WithLp.toLp 2 fun i : Fin k ↦ PiLp.single 2 i (lp.single 2 (1 : Γ) (1 : ℂ))) =
      regularMatrixPosDef Γ k := by
  ext g i j
  rw [unitaryMatrixRep_finInflation_single, lp_inner_single_one, leftRegularHom_ofGroup,
    leftRegularUnitary_apply_apply, mul_one, lp.single_apply]
  by_cases hg : g = 1
  · subst hg; simp [regularMatrixPosDef_apply_one, Matrix.one_apply]
  · have hginv : g⁻¹ ≠ 1 := by simpa using hg
    simp [Pi.single_eq_of_ne hginv, regularMatrixPosDef_apply_ne_one k hg]

end LeftRegularExample

/-! ### Section 4: Quasi-Regular Representation for a Subgroup and `S_3` Witnesses -/

section QuasiRegularExample

variable {Γ : Type u} [Group Γ]

/-- Left translation by `g : Γ` on $\ell^2(\Gamma / H)$ as a linear isometric equivalence,
acting by `(quasiRegularEquiv H g f) q = f (g⁻¹ • q)`. -/
@[expose] noncomputable def quasiRegularEquiv (H : Subgroup Γ) (g : Γ) :
    lp (fun _ : Γ ⧸ H ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2 where
  toFun f := ⟨fun q ↦ f (g⁻¹ • q), by
    change Memℓp (fun q : Γ ⧸ H ↦ f (g⁻¹ • q)) 2
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    rw [memℓp_gen_iff hp]
    exact (MulAction.toPerm g⁻¹ : Equiv.Perm (Γ ⧸ H)).summable_iff.mpr ((lp.memℓp f).summable hp)⟩
  map_add' _ _ := by ext q; rfl
  map_smul' _ _ := by ext q; rfl
  invFun f := ⟨fun q ↦ f (g • q), by
    change Memℓp (fun q : Γ ⧸ H ↦ f (g • q)) 2
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    rw [memℓp_gen_iff hp]
    exact (MulAction.toPerm g : Equiv.Perm (Γ ⧸ H)).summable_iff.mpr ((lp.memℓp f).summable hp)⟩
  left_inv f := by ext q; simp
  right_inv f := by ext q; simp
  norm_map' f := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    exact (MulAction.toPerm g⁻¹ : Equiv.Perm (Γ ⧸ H)).tsum_eq
      (fun q : Γ ⧸ H ↦ ‖f q‖ ^ (2 : ℝ≥0∞).toReal)

/-- Definitional unfolding of `CStarAlgebra.quasiRegularEquiv`. -/
theorem quasiRegularEquiv_def (H : Subgroup Γ) (g : Γ) (f : lp (fun _ : Γ ⧸ H ↦ ℂ) 2) :
    (quasiRegularEquiv H g f : Γ ⧸ H → ℂ) = fun q ↦ f (g⁻¹ • q) := by rfl

/-- Pointwise evaluation of `CStarAlgebra.quasiRegularEquiv`. -/
@[simp] theorem quasiRegularEquiv_apply (H : Subgroup Γ) (g : Γ)
    (f : lp (fun _ : Γ ⧸ H ↦ ℂ) 2) (q : Γ ⧸ H) :
    quasiRegularEquiv H g f q = f (g⁻¹ • q) := by rfl

/-- The quasi-regular unitary representation of `Γ` on $\ell^2(\Gamma / H)$. -/
@[expose] noncomputable def quasiRegularUnitary (H : Subgroup Γ) :
    Γ →* unitary (lp (fun _ : Γ ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := quasiRegularEquiv H
      map_one' := by ext f q; simp
      map_mul' := fun g k ↦ by ext f q; simp [mul_smul] }

/-- Definitional unfolding of `CStarAlgebra.quasiRegularUnitary`. -/
theorem quasiRegularUnitary_def (H : Subgroup Γ) (g : Γ) :
    (quasiRegularUnitary H g : lp (fun _ : Γ ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2) =
      (quasiRegularEquiv H g : lp (fun _ : Γ ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2) := by
  rfl

/-- Pointwise evaluation of `CStarAlgebra.quasiRegularUnitary`. -/
@[simp] theorem quasiRegularUnitary_apply_apply (H : Subgroup Γ) (g : Γ)
    (f : lp (fun _ : Γ ⧸ H ↦ ℂ) 2) (q : Γ ⧸ H) :
    (quasiRegularUnitary H g : lp (fun _ : Γ ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2) f q =
      f (g⁻¹ • q) := by rfl

/-- The unital `*`-representation `GroupCStarAlgebra Γ →⋆ₐ[ℂ] B(ℓ²(Γ / H))` induced by the
quasi-regular unitary representation on cosets `Γ ⧸ H`. -/
@[expose] noncomputable def quasiRegularHom (H : Subgroup Γ) :
    GroupCStarAlgebra Γ →⋆ₐ[ℂ]
      (lp (fun _ : Γ ⧸ H ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ ⧸ H ↦ ℂ) 2) :=
  GroupCStarAlgebra.lift (quasiRegularUnitary H)

/-- Definitional unfolding of `CStarAlgebra.quasiRegularHom`. -/
theorem quasiRegularHom_def (H : Subgroup Γ) :
    quasiRegularHom H = GroupCStarAlgebra.lift (quasiRegularUnitary H) := by rfl

/-- Action of `quasiRegularHom H` on canonical group generators `GroupCStarAlgebra.ofGroup Γ g`. -/
@[simp] theorem quasiRegularHom_ofGroup (H : Subgroup Γ) (g : Γ) :
    quasiRegularHom H (GroupCStarAlgebra.ofGroup Γ g) = quasiRegularUnitary H g := by
  rw [quasiRegularHom, GroupCStarAlgebra.lift_ofGroup]

/-- Pointwise evaluation of `quasiRegularHom H` on group generators. -/
theorem quasiRegularHom_ofGroup_apply_apply (H : Subgroup Γ) (g : Γ)
    (f : lp (fun _ : Γ ⧸ H ↦ ℂ) 2) (q : Γ ⧸ H) :
    quasiRegularHom H (GroupCStarAlgebra.ofGroup Γ g) f q = f (g⁻¹ • q) := by
  rw [quasiRegularHom_ofGroup, quasiRegularUnitary_apply_apply]

private lemma inv_smul_one_eq_one_iff (H : Subgroup Γ) (g : Γ) :
    g⁻¹ • (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) = QuotientGroup.mk (1 : Γ) ↔ g ∈ H := by
  have hsmul : g⁻¹ • (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) = QuotientGroup.mk g⁻¹ := by
    change QuotientGroup.mk (g⁻¹ * 1) = QuotientGroup.mk g⁻¹; rw [mul_one]
  rw [hsmul, QuotientGroup.eq, inv_inv, mul_one]

/-- For `k = 1`, the representation type of `quasiRegularHom H` at `δ_{1H}` restricts to the
`1 × 1` matrix function with entry `subgroupIndicator H`. -/
theorem unitaryMatrixRep_quasiRegularHom (H : Subgroup Γ) [DecidableEq (Γ ⧸ H)] :
    unitaryMatrixRep (quasiRegularHom H)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ)) =
      fun g ↦ Matrix.of fun _ _ ↦ subgroupIndicator H g := by
  ext g i j; rw [unitaryMatrixRep_apply_entry, Matrix.of_apply]
  change ⟪lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ),
    quasiRegularHom H (GroupCStarAlgebra.ofGroup Γ g)
      (lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ))⟫_ℂ = _
  rw [lp_inner_single_one, quasiRegularHom_ofGroup_apply_apply, lp.single_apply]
  by_cases hg : g ∈ H
  · rw [subgroupIndicator_apply_of_mem H hg, (inv_smul_one_eq_one_iff H g).mpr hg,
      Pi.single_eq_same]
  · have hne : g⁻¹ • (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) ≠ QuotientGroup.mk (1 : Γ) :=
      mt (inv_smul_one_eq_one_iff H g).mp hg
    rw [subgroupIndicator_apply_of_not_mem H hg, Pi.single_eq_of_ne hne]

/-- For general `k : ℕ`, the `k`-fold inflation `(quasiRegularHom H).finInflation k` with the
orthonormal basis `i ↦ PiLp.single 2 i δ_{1H}` realizes `subgroupIndicatorMatrix H k`. -/
theorem unitaryMatrixRep_quasiRegularHom_finInflation (H : Subgroup Γ) [DecidableEq (Γ ⧸ H)]
    (k : ℕ) :
    unitaryMatrixRep ((quasiRegularHom H).finInflation k)
        (WithLp.toLp 2 fun i : Fin k ↦
          PiLp.single 2 i (lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ))) =
      subgroupIndicatorMatrix H k := by
  ext g i j
  rw [unitaryMatrixRep_finInflation_single, lp_inner_single_one,
    quasiRegularHom_ofGroup_apply_apply, lp.single_apply]
  by_cases hg : g ∈ H
  · rw [subgroupIndicatorMatrix_apply_of_mem H k hg, (inv_smul_one_eq_one_iff H g).mpr hg,
      Pi.single_eq_same, Matrix.one_apply]
  · have hne : g⁻¹ • (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) ≠ QuotientGroup.mk (1 : Γ) :=
      mt (inv_smul_one_eq_one_iff H g).mp hg
    rw [subgroupIndicatorMatrix_apply_of_not_mem H k hg, Pi.single_eq_of_ne hne]; simp

/-- The coset point mass `δ_{1H}` is a tracial vector for `quasiRegularHom H` if and only if
`H` is a normal subgroup of `Γ`. -/
theorem quasiRegularHom_isTracialVector_iff (H : Subgroup Γ) [DecidableEq (Γ ⧸ H)] :
    IsTracialVector (quasiRegularHom H) (lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ)) ↔
      H.Normal := by
  let δ : lp (fun _ : Γ ⧸ H ↦ ℂ) 2 := lp.single 2 (QuotientGroup.mk (1 : Γ) : Γ ⧸ H) (1 : ℂ)
  let τ : GroupCStarAlgebra Γ →L[ℂ] ℂ :=
    (innerSL ℂ δ).comp ((ContinuousLinearMap.apply ℂ (lp (fun _ : Γ ⧸ H ↦ ℂ) 2) δ).comp
      (NonUnitalStarAlgHom.toContinuousLinearMap (quasiRegularHom H).toNonUnitalStarAlgHom))
  have hfun : (fun g : Γ ↦ τ (GroupCStarAlgebra.ofGroup Γ g)) = subgroupIndicator H := by
    ext g
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
      (congr_fun (unitaryMatrixRep_quasiRegularHom H) g)
    simpa [τ, δ] using h1
  rw [isTracialVector_iff, ← isGroupCharacter_subgroupIndicator_iff H, ← hfun,
    ← isTracialFunctional_iff_isGroupCharacter τ, isTracialFunctional_iff]
  rfl

/-- Non-vacuity witness on non-abelian `Equiv.Perm (Fin 3)`: the transposition subgroup generated
by `Equiv.swap 0 1` is not normal, so its indicator is not a group character. -/
theorem not_isGroupCharacter_subgroupIndicator_swapFin3 :
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    ¬ H.Normal ∧ ¬ IsGroupCharacter (subgroupIndicator H) := by
  intro H
  have hnotN : ¬ H.Normal := by
    intro hN
    have hle : H ≤ MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
      rw [Subgroup.zpowers_le]; change Equiv.swap (0 : Fin 3) 1 2 = 2; decide
    have hconj : Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹ ∈ H :=
      hN.conj_mem _ (Subgroup.mem_zpowers _) (Equiv.swap (1 : Fin 3) 2)
    have hfix : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 *
        (Equiv.swap (1 : Fin 3) 2)⁻¹) (2 : Fin 3) = 2 := hle hconj
    exact absurd hfix (by decide)
  exact ⟨hnotN, mt (isGroupCharacter_subgroupIndicator_iff H).mp hnotN⟩

/-- Normal-subgroup witness on `Equiv.Perm (Fin 3)`: the trivial subgroup `⊥` is normal and its
indicator is a group character. -/
theorem isGroupCharacter_subgroupIndicator_bot_permFin3 :
    (⊥ : Subgroup (Equiv.Perm (Fin 3))).Normal ∧
      IsGroupCharacter (subgroupIndicator (⊥ : Subgroup (Equiv.Perm (Fin 3)))) :=
  ⟨inferInstance, (isGroupCharacter_subgroupIndicator_iff _).mpr inferInstance⟩

/-- Normal-subgroup witness on `Equiv.Perm (Fin 3)`: the full subgroup `⊤` is normal and its
indicator is a group character. -/
theorem isGroupCharacter_subgroupIndicator_top_permFin3 :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).Normal ∧
      IsGroupCharacter (subgroupIndicator (⊤ : Subgroup (Equiv.Perm (Fin 3)))) :=
  ⟨inferInstance, (isGroupCharacter_subgroupIndicator_iff _).mpr inferInstance⟩

end QuasiRegularExample

end CStarAlgebra

module

public import PaperLib.Topology.ApproachSpace.RegularFunctions
public import PaperLib.Topology.LawvereMetric.Completeness
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Metric Completeness of Regular Functions, Metric Approach Spaces, and Compactness Index

This module develops four central bridges between approach spaces and Lawvere metric spaces:

1. Metric completeness and cocompleteness of the bundled lower regular functions `LowerRegular X`
   and upper regular functions `UpperRegular X`, together with explicit tensors, cotensors,
   meets, and joins under `lowerDist` and `upperDist`.
2. Metric approach spaces `ApproachSpace.ofLawvereMetric`, characterizing their lower and upper
   regular functions in terms of Lawvere weights and bounded coweights.
3. Topological characterizations of lower and upper regular functions on `omega X` via
   semicontinuity, and compatibility of `omega` with subspaces (`subspace (omega X) A = omega A`).
4. Lowen's index of compactness (`lowenCompactnessIndex`), its filter and ideal
   representations (including the inhabited lower-ideal formula), and the topological compactness
   equivalence `lowenCompactnessIndex (omega X) = 0 ↔ CompactSpace X`, together with concrete
   witnesses on `ℝ` and `[0, 1]`.

## Main declarations

- `ApproachSpace.lowerDist`, `ApproachSpace.upperDist`,
  `ApproachSpace.isLawvereMetric_lowerDist`, `ApproachSpace.isSeparated_lowerDist`,
  `ApproachSpace.isComplete_lowerDist`, `ApproachSpace.isCocomplete_lowerDist`,
  `ApproachSpace.isLawvereMetric_upperDist`, `ApproachSpace.isSeparated_upperDist`,
  `ApproachSpace.isCocomplete_upperDist`, `ApproachSpace.isComplete_upperDist`:
  Lawvere metrics on `LowerRegular X` and `UpperRegular X` and their completeness.
- `ApproachSpace.isTensor_lowerDist`, `ApproachSpace.isCotensor_lowerDist`,
  `ApproachSpace.lowerDist_sSup_right`,
  `ApproachSpace.isGLB_specializationPreorder_lowerDist_sSup`,
  `ApproachSpace.isTensor_upperDist`, `ApproachSpace.isCotensor_upperDist`,
  `ApproachSpace.upperDist_sInf_left`,
  `ApproachSpace.isLUB_specializationPreorder_upperDist_sInf`,
  `ApproachSpace.isGLB_specializationPreorder_upperDist_sup`:
  explicit tensors, cotensors, meets, and joins in `LowerRegular X` and `UpperRegular X`.
- `ApproachSpace.ofLawvereMetric`, `ApproachSpace.ofLawvereMetric_appDist_def`,
  `ApproachSpace.ofLawvereMetric_appDist_of_nonempty`,
  `ApproachSpace.ofLawvereMetric_appDist_empty`,
  `ApproachSpace.ofLawvereMetric_appDist_singleton`,
  `ApproachSpace.specMetric_ofLawvereMetric`,
  `ApproachSpace.isLowerRegular_ofLawvereMetric_iff`,
  `ApproachSpace.isUpperRegular_ofLawvereMetric_iff`:
  approach spaces induced by Lawvere metrics and their regular functions.
- `ApproachSpace.isLowerRegular_omega_iff`, `ApproachSpace.isUpperRegular_omega_iff`,
  `ApproachSpace.subspace_omega_eq`:
  semicontinuity and subspace compatibility for `ApproachSpace.omega`.
- `ApproachSpace.lowenCompactnessIndex`, `ApproachSpace.lowenCompactnessIndex_eq_iSup_filter`,
  `ApproachSpace.IsInhabitedLowerIdeal`, `ApproachSpace.lowenCompactnessIndex_eq_iSup_ideal`,
  `ApproachSpace.lowenCompactnessIndex_omega_eq_zero_iff`,
  `ApproachSpace.lowenCompactnessIndex_omega_eq_top_iff`:
  Lowen's compactness index, ideal duality, and topological compactness characterization.
- `ApproachSpace.absRealDist`, `ApproachSpace.isLawvereMetric_absRealDist`,
  `ApproachSpace.isSymmetric_absRealDist`, `ApproachSpace.isSeparated_absRealDist`,
  `ApproachSpace.isLowerRegular_absRealDist_abs`,
  `ApproachSpace.not_isLowerRegular_two_mul_absRealDist_abs`,
  `ApproachSpace.isUpperRegular_absRealDist_one_sub_abs`,
  `ApproachSpace.not_isUpperRegular_absRealDist_abs`,
  `ApproachSpace.lowenCompactnessIndex_omega_unitInterval`,
  `ApproachSpace.lowenCompactnessIndex_omega_real`:
  concrete metric, regularity, and compactness-index witnesses on `ℝ` and `[0, 1]`.
-/

@[expose] public section

open Set Topology
open scoped ENNReal NNReal

namespace Topology.ApproachSpace

section MetricCompletenessOfRegularFunctions

private lemma iSup_equiv_comp {A B : Type*} (e : A ≃ B) (f : B → ℝ≥0∞) :
    (⨆ a : A, f (e a)) = ⨆ b : B, f b := by
  refine le_antisymm (iSup_le fun a ↦ le_iSup f (e a)) (iSup_le fun b ↦ ?_)
  calc
    f b = f (e (e.symm b)) := by rw [e.apply_symm_apply]
    _ ≤ ⨆ a : A, f (e a) := le_iSup (fun a : A ↦ f (e a)) (e.symm b)

private lemma isCocomplete_of_equiv_isometry {A B : Type*} {dA : A → A → ℝ≥0∞}
    {dB : B → B → ℝ≥0∞} (e : A ≃ B) (he : ∀ a₁ a₂ : A, dB (e a₁) (e a₂) = dA a₁ a₂)
    (hc : LawvereMetric.IsCocomplete dA) : LawvereMetric.IsCocomplete dB := by
  rw [LawvereMetric.isCocomplete_iff]
  intro φ hφ
  have hφe : LawvereMetric.IsWeight dA (φ ∘ e) := by
    rw [LawvereMetric.isWeight_iff]
    intro a₁ a₂
    rw [Function.comp_apply, Function.comp_apply, ← he a₁ a₂]
    exact hφ.le_add (e a₁) (e a₂)
  obtain ⟨a, ha⟩ := (LawvereMetric.isCocomplete_iff.mp hc) (φ ∘ e) hφe
  refine ⟨e a, LawvereMetric.isColimit_iff.mpr fun b ↦ ?_⟩
  have hcol := (LawvereMetric.isColimit_iff.mp ha) (e.symm b)
  rw [← e.apply_symm_apply b, he a (e.symm b), hcol, LawvereMetric.rhoDist_def,
    LawvereMetric.rhoDist_def]
  simpa only [Function.comp_apply, ← he _ (e.symm b), e.apply_symm_apply] using
    iSup_equiv_comp e (fun w : B ↦ dB w b - φ w)

private lemma isComplete_of_equiv_isometry {A B : Type*} {dA : A → A → ℝ≥0∞}
    {dB : B → B → ℝ≥0∞} (e : A ≃ B) (he : ∀ a₁ a₂ : A, dB (e a₁) (e a₂) = dA a₁ a₂)
    (hc : LawvereMetric.IsComplete dA) : LawvereMetric.IsComplete dB := by
  rw [LawvereMetric.isComplete_iff_isCocomplete_lawvereOp] at hc ⊢
  refine isCocomplete_of_equiv_isometry e (fun a₁ a₂ ↦ ?_) hc
  simp only [LawvereMetric.lawvereOp_apply, he a₂ a₁]

/-- The canonical Lawvere distance on `LowerRegular X` induced by `LawvereMetric.rhoDist X`. -/
noncomputable def lowerDist {X : Type*} [ApproachSpace X] (φ ψ : LowerRegular X) : ℝ≥0∞ :=
  LawvereMetric.rhoDist X φ ψ

lemma lowerDist_def {X : Type*} [ApproachSpace X] :
    (lowerDist : LowerRegular X → LowerRegular X → ℝ≥0∞) =
      fun φ ψ : LowerRegular X ↦ LawvereMetric.rhoDist X φ ψ := rfl

@[simp, grind =]
lemma lowerDist_apply {X : Type*} [ApproachSpace X] (φ ψ : LowerRegular X) :
    lowerDist φ ψ = LawvereMetric.rhoDist X φ ψ := rfl

lemma lowerDist_eq_zero_iff {X : Type*} [ApproachSpace X] {φ ψ : LowerRegular X} :
    lowerDist φ ψ = 0 ↔ ψ ≤ φ := by
  rw [lowerDist_apply, LawvereMetric.rhoDist_eq_zero_iff, LowerRegular.le_def]

/-- `ApproachSpace.lowerDist` is a Lawvere metric on `LowerRegular X`. -/
theorem isLawvereMetric_lowerDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsLawvereMetric (lowerDist (X := X)) where
  self φ := LawvereMetric.rhoDist_self X φ
  triangle φ ψ χ := LawvereMetric.rhoDist_triangle X φ ψ χ

/-- `ApproachSpace.lowerDist` is separated on `LowerRegular X`. -/
theorem isSeparated_lowerDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsSeparated (lowerDist (X := X)) := fun _ _ h1 h2 ↦
  LowerRegular.coe_inj (LawvereMetric.isSeparated_rhoDist X h1 h2)

/-- The canonical Lawvere distance on `UpperRegular X` induced by `LawvereMetric.rhoDist X`. -/
noncomputable def upperDist {X : Type*} [ApproachSpace X] (lam μ : UpperRegular X) : ℝ≥0∞ :=
  LawvereMetric.rhoDist X lam μ

lemma upperDist_def {X : Type*} [ApproachSpace X] :
    (upperDist : UpperRegular X → UpperRegular X → ℝ≥0∞) =
      fun lam μ : UpperRegular X ↦ LawvereMetric.rhoDist X lam μ := rfl

@[simp, grind =]
lemma upperDist_apply {X : Type*} [ApproachSpace X] (lam μ : UpperRegular X) :
    upperDist lam μ = LawvereMetric.rhoDist X lam μ := rfl

lemma upperDist_eq_zero_iff {X : Type*} [ApproachSpace X] {lam μ : UpperRegular X} :
    upperDist lam μ = 0 ↔ μ ≤ lam := by
  rw [upperDist_apply, LawvereMetric.rhoDist_eq_zero_iff, UpperRegular.le_def]

/-- `ApproachSpace.upperDist` is a Lawvere metric on `UpperRegular X`. -/
theorem isLawvereMetric_upperDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsLawvereMetric (upperDist (X := X)) where
  self lam := LawvereMetric.rhoDist_self X lam
  triangle lam μ ν := LawvereMetric.rhoDist_triangle X lam μ ν

/-- `ApproachSpace.upperDist` is separated on `UpperRegular X`. -/
theorem isSeparated_upperDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsSeparated (upperDist (X := X)) := fun _ _ h1 h2 ↦
  UpperRegular.coe_inj (LawvereMetric.isSeparated_rhoDist X h1 h2)

/-- `(LowerRegular X, lowerDist)` is a complete Lawvere metric space. -/
theorem isComplete_lowerDist {X : Type*} [δ : ApproachSpace X] :
    LawvereMetric.IsComplete (lowerDist (X := X)) := by
  have hsub : LawvereMetric.IsComplete
      (fun a b : { φ : X → ℝ≥0∞ // IsLowerRegular δ φ } ↦ LawvereMetric.rhoDist X a.1 b.1) :=
    LawvereMetric.isComplete_subtype_rhoDist_of_sSup
      (fun S hS ↦ isLowerRegular_iSup_apply fun f ↦ hS f.1 f.2)
      (fun φ r hφ ↦ hφ.sub_const r)
  let e : { φ : X → ℝ≥0∞ // IsLowerRegular δ φ } ≃ LowerRegular X :=
    { toFun := fun φ ↦ LowerRegular.mk φ.1 φ.2
      invFun := fun φ ↦ ⟨φ, φ.isLowerRegular⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun φ ↦ LowerRegular.mk_coe φ }
  exact isComplete_of_equiv_isometry e (fun φ ψ ↦ by rw [lowerDist_apply]; rfl) hsub

/-- `(LowerRegular X, lowerDist)` is a cocomplete Lawvere metric space. -/
theorem isCocomplete_lowerDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsCocomplete (lowerDist (X := X)) :=
  isComplete_lowerDist.isCocomplete isLawvereMetric_lowerDist

/-- `(UpperRegular X, upperDist)` is a cocomplete Lawvere metric space. -/
theorem isCocomplete_upperDist {X : Type*} [δ : ApproachSpace X] :
    LawvereMetric.IsCocomplete (upperDist (X := X)) := by
  have hsub : LawvereMetric.IsCocomplete
      (fun a b : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam } ↦ LawvereMetric.rhoDist X a.1 b.1) :=
    LawvereMetric.isCocomplete_subtype_rhoDist_of_sInf
      (fun S hS ↦ isUpperRegular_iInf_apply fun f ↦ hS f.1 f.2)
      (fun lam r hlam ↦ hlam.const_add r)
  let e : { lam : X → ℝ≥0∞ // IsUpperRegular δ lam } ≃ UpperRegular X :=
    { toFun := fun lam ↦ UpperRegular.mk lam.1 lam.2
      invFun := fun lam ↦ ⟨lam, lam.isUpperRegular⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun lam ↦ UpperRegular.mk_coe lam }
  exact isCocomplete_of_equiv_isometry e (fun lam μ ↦ by rw [upperDist_apply]; rfl) hsub

/-- `(UpperRegular X, upperDist)` is a complete Lawvere metric space. -/
theorem isComplete_upperDist {X : Type*} [ApproachSpace X] :
    LawvereMetric.IsComplete (upperDist (X := X)) :=
  isCocomplete_upperDist.isComplete isLawvereMetric_upperDist

/-- In `(LowerRegular X, lowerDist)`, `φ.addConst r` is the tensor of `r` with `φ`. -/
theorem isTensor_lowerDist {X : Type*} [ApproachSpace X] (r : ℝ≥0∞) (φ : LowerRegular X) :
    LawvereMetric.IsTensor (lowerDist (X := X)) r φ (φ.addConst r) := by
  rw [LawvereMetric.isTensor_iff]
  intro ψ
  have hfn : ((φ.addConst r : LowerRegular X) : X → ℝ≥0∞) = fun x ↦ r + φ x :=
    funext fun x ↦ by rw [LowerRegular.addConst_apply, add_comm]
  rw [lowerDist_apply, lowerDist_apply, hfn, LawvereMetric.rhoDist_const_add_left]

/-- In `(LowerRegular X, lowerDist)`, `φ.subConst r` is the cotensor of `r` with `φ`. -/
theorem isCotensor_lowerDist {X : Type*} [ApproachSpace X] (r : ℝ≥0∞) (φ : LowerRegular X) :
    LawvereMetric.IsCotensor (lowerDist (X := X)) r φ (φ.subConst r) := by
  rw [LawvereMetric.isCotensor_iff]
  intro ψ
  have hfn : ((φ.subConst r : LowerRegular X) : X → ℝ≥0∞) = fun x ↦ φ x - r :=
    funext fun x ↦ LowerRegular.subConst_apply φ r x
  rw [lowerDist_apply, lowerDist_apply, hfn, LawvereMetric.rhoDist_sub_const_right]

/-- Pointwise `sSup` in `LowerRegular X` pulls out of the right argument of `lowerDist`. -/
theorem lowerDist_sSup_right {X : Type*} [ApproachSpace X] (ψ : LowerRegular X)
    (S : Set (LowerRegular X)) :
    lowerDist ψ (sSup S) = ⨆ φ : S, lowerDist ψ φ.1 := by
  have hfn : ((sSup S : LowerRegular X) : X → ℝ≥0∞) = fun x ↦ ⨆ φ : S, φ.1 x :=
    funext fun x ↦ LowerRegular.sSup_apply S x
  rw [lowerDist_apply, hfn, LawvereMetric.rhoDist_def]
  simp only [ENNReal.iSup_sub]
  rw [iSup_comm]
  simp only [lowerDist_apply, LawvereMetric.rhoDist_def]

/-- `sSup S` is the greatest lower bound of `S` in the specialization preorder of `lowerDist`. -/
theorem isGLB_specializationPreorder_lowerDist_sSup {X : Type*} [ApproachSpace X]
    (S : Set (LowerRegular X)) :
    @IsGLB (LowerRegular X) (LawvereMetric.specializationPreorder lowerDist
      isLawvereMetric_lowerDist).toLE S (sSup S) :=
  LawvereMetric.isGLB_specializationPreorder_of_dist_eq_iSup isLawvereMetric_lowerDist
    (fun ψ ↦ lowerDist_sSup_right ψ S)

/-- In `(UpperRegular X, upperDist)`, `lam.addConst r` is the tensor of `r` with `lam`. -/
theorem isTensor_upperDist {X : Type*} [ApproachSpace X] (r : ℝ≥0∞) (lam : UpperRegular X) :
    LawvereMetric.IsTensor (upperDist (X := X)) r lam (lam.addConst r) := by
  rw [LawvereMetric.isTensor_iff]
  intro μ
  have hfn : ((lam.addConst r : UpperRegular X) : X → ℝ≥0∞) = fun x ↦ r + lam x :=
    funext fun x ↦ by rw [UpperRegular.addConst_apply, add_comm]
  rw [upperDist_apply, upperDist_apply, hfn, LawvereMetric.rhoDist_const_add_left]

/-- In `(UpperRegular X, upperDist)`, `lam.subConst r` is the cotensor of `r` with `lam`. -/
theorem isCotensor_upperDist {X : Type*} [ApproachSpace X] (r : ℝ≥0∞) (lam : UpperRegular X) :
    LawvereMetric.IsCotensor (upperDist (X := X)) r lam (lam.subConst r) := by
  rw [LawvereMetric.isCotensor_iff]
  intro μ
  have hfn : ((lam.subConst r : UpperRegular X) : X → ℝ≥0∞) = fun x ↦ lam x - r :=
    funext fun x ↦ UpperRegular.subConst_apply lam r x
  rw [upperDist_apply, upperDist_apply, hfn, LawvereMetric.rhoDist_sub_const_right]

/-- Pointwise `sInf` in `UpperRegular X` pulls out of the left argument of `upperDist`. -/
theorem upperDist_sInf_left {X : Type*} [ApproachSpace X] (S : Set (UpperRegular X))
    (μ : UpperRegular X) :
    upperDist (sInf S) μ = ⨆ lam : S, upperDist lam.1 μ := by
  have hfn : ((sInf S : UpperRegular X) : X → ℝ≥0∞) = fun x ↦ ⨅ lam : S, lam.1 x :=
    funext fun x ↦ UpperRegular.sInf_apply S x
  rw [upperDist_apply, hfn, LawvereMetric.rhoDist_def]
  simp only [ENNReal.sub_iInf]
  rw [iSup_comm]
  simp only [upperDist_apply, LawvereMetric.rhoDist_def]

/-- `sInf S` is the least upper bound of `S` in the specialization preorder of `upperDist`. -/
theorem isLUB_specializationPreorder_upperDist_sInf {X : Type*} [ApproachSpace X]
    (S : Set (UpperRegular X)) :
    @IsLUB (UpperRegular X) (LawvereMetric.specializationPreorder upperDist
      isLawvereMetric_upperDist).toLE S (sInf S) :=
  LawvereMetric.isLUB_specializationPreorder_of_dist_eq_iSup isLawvereMetric_upperDist
    (fun μ ↦ upperDist_sInf_left S μ)

/-- `lam₁ ⊔ lam₂` is the greatest lower bound of `{lam₁, lam₂}` in the specialization preorder
of `upperDist`. -/
theorem isGLB_specializationPreorder_upperDist_sup {X : Type*} [ApproachSpace X]
    (lam₁ lam₂ : UpperRegular X) :
    @IsGLB (UpperRegular X) (LawvereMetric.specializationPreorder upperDist
      isLawvereMetric_upperDist).toLE {lam₁, lam₂} (lam₁ ⊔ lam₂) := by
  refine ⟨?_, ?_⟩
  · rintro μ (rfl | rfl)
    · rw [LawvereMetric.specializationPreorder_le, upperDist_eq_zero_iff]
      exact le_sup_left
    · rw [LawvereMetric.specializationPreorder_le, upperDist_eq_zero_iff]
      exact le_sup_right
  · intro ν hν
    rw [LawvereMetric.specializationPreorder_le, upperDist_eq_zero_iff]
    have h1 : lam₁ ≤ ν := by
      simpa only [LawvereMetric.specializationPreorder_le, upperDist_eq_zero_iff] using
        hν (Set.mem_insert lam₁ {lam₂})
    have h2 : lam₂ ≤ ν := by
      simpa only [LawvereMetric.specializationPreorder_le, upperDist_eq_zero_iff] using
        hν (Set.mem_insert_of_mem lam₁ (Set.mem_singleton lam₂))
    exact sup_le h1 h2

end MetricCompletenessOfRegularFunctions

section MetricApproachSpaces

/-- The metric approach space $\Gamma(d)$ associated with a Lawvere metric $d$ on $X$:
$\delta(x, A) = \inf_{a \in A} d(x, a)$ for nonempty $A \subseteq X$, and $\infty$ for
$A = \varnothing$. -/
@[instance_reducible]
noncomputable def ofLawvereMetric {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) : ApproachSpace X where
  appDist x A := @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (⨅ a : A, d x a.1) ⊤
  appDist_singleton x := by
    rw [ite_eq_left (Set.singleton_nonempty x)]
    refine le_antisymm ((iInf_le (fun a : ({x} : Set X) ↦ d x a.1) ⟨x, rfl⟩).trans_eq (hd.self x))
      zero_le
  appDist_empty x := ite_eq_right Set.not_nonempty_empty
  appDist_union x A B := by
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · rw [ite_eq_left hA.inl, ite_eq_left hA, ite_eq_left hB]
      refine le_antisymm
        (le_min
          (le_iInf fun a ↦
            iInf_le (fun c : (A ∪ B : Set X) ↦ d x c.1) ⟨a.1, Set.mem_union_left B a.2⟩)
          (le_iInf fun b ↦
            iInf_le (fun c : (A ∪ B : Set X) ↦ d x c.1) ⟨b.1, Set.mem_union_right A b.2⟩))
        (le_iInf fun c ↦ ?_)
      rcases c.2 with hc | hc
      · exact (min_le_left _ _).trans (iInf_le (fun a : A ↦ d x a.1) ⟨c.1, hc⟩)
      · exact (min_le_right _ _).trans (iInf_le (fun b : B ↦ d x b.1) ⟨c.1, hc⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hB; subst hB
      rw [Set.union_empty, ite_eq_left hA, ite_eq_right Set.not_nonempty_empty, min_top_right]
    · rw [Set.not_nonempty_iff_eq_empty] at hA; subst hA
      rw [Set.empty_union, ite_eq_left hB, ite_eq_right Set.not_nonempty_empty, min_top_left]
    · rw [Set.not_nonempty_iff_eq_empty] at hA hB; subst hA hB
      rw [Set.empty_union, ite_eq_right Set.not_nonempty_empty, min_self]
  appDist_triangle x A B := by
    by_cases hB : B.Nonempty
    · by_cases hA : A.Nonempty
      · rw [ite_eq_left hA, ite_eq_left hB, ENNReal.add_iInf]
        refine le_iInf fun b ↦ ?_
        have hle : (⨅ a : A, d b.1 a.1) ≤
            ⨆ b' ∈ B, @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (⨅ a : A, d b' a.1) ⊤ :=
          le_iSup_of_le b.1 (le_iSup_of_le b.2 (by rw [ite_eq_left hA]))
        refine le_trans ?_ (add_le_add hle le_rfl)
        rw [ENNReal.iInf_add]
        refine le_iInf fun a ↦ (iInf_le (fun a' : A ↦ d x a'.1) a).trans ?_
        exact (hd.triangle x b.1 a.1).trans_eq (add_comm _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hA; subst hA
        obtain ⟨b₀, hb₀⟩ := hB
        have htop : (⊤ : ℝ≥0∞) ≤
            ⨆ b ∈ B, @ite ℝ≥0∞ (∅ : Set X).Nonempty (Classical.propDecidable _)
              (⨅ a : (∅ : Set X), d b a.1) ⊤ :=
          le_iSup_of_le b₀ (le_iSup_of_le hb₀ (by rw [ite_eq_right Set.not_nonempty_empty]))
        rw [ite_eq_right Set.not_nonempty_empty, top_le_iff.mp htop, top_add]
    · rw [Set.not_nonempty_iff_eq_empty] at hB; subst hB
      rw [ite_eq_right Set.not_nonempty_empty, add_top]; exact le_top

lemma ofLawvereMetric_appDist_def {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) (x : X) (A : Set X) :
    (ofLawvereMetric d hd).appDist x A =
      @ite ℝ≥0∞ A.Nonempty (Classical.propDecidable _) (⨅ a : A, d x a.1) ⊤ := rfl

@[simp]
lemma ofLawvereMetric_appDist_of_nonempty {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) (x : X) {A : Set X} (hA : A.Nonempty) :
    (ofLawvereMetric d hd).appDist x A = ⨅ a : A, d x a.1 :=
  ite_eq_left hA

lemma ofLawvereMetric_appDist_empty {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) (x : X) :
    (ofLawvereMetric d hd).appDist x ∅ = ⊤ :=
  ite_eq_right Set.not_nonempty_empty

@[simp 1100]
lemma ofLawvereMetric_appDist_singleton {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) (x y : X) :
    (ofLawvereMetric d hd).appDist x {y} = d x y := by
  rw [ofLawvereMetric_appDist_of_nonempty d hd x (Set.singleton_nonempty y)]
  exact le_antisymm (iInf_le (fun a : ({y} : Set X) ↦ d x a.1) ⟨y, rfl⟩)
    (le_iInf fun a ↦ by rw [Set.mem_singleton_iff.mp a.2])

/-- The specialization Lawvere metric of `ofLawvereMetric d hd` recovers `d`. -/
theorem specMetric_ofLawvereMetric {X : Type*} (d : X → X → ℝ≥0∞)
    (hd : LawvereMetric.IsLawvereMetric d) :
    specMetric (ofLawvereMetric d hd) = d := funext fun x ↦ funext fun y ↦ by
  rw [specMetric_apply, ofLawvereMetric_appDist_singleton]

/-- A function `φ : X → ℝ≥0∞` is lower regular for `ofLawvereMetric d hd` if and only if it is
a weight of `(X, d)`. -/
theorem isLowerRegular_ofLawvereMetric_iff {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : LawvereMetric.IsLawvereMetric d) {φ : X → ℝ≥0∞} :
    IsLowerRegular (ofLawvereMetric d hd) φ ↔ LawvereMetric.IsWeight d φ := by
  constructor
  · intro hφ
    simpa only [specMetric_ofLawvereMetric] using hφ.isWeight_specMetric
  · intro hφ
    rw [isLowerRegular_iff_le_add]
    intro x A hA
    rw [ofLawvereMetric_appDist_of_nonempty d hd x hA, ENNReal.iInf_add]
    refine le_iInf fun a ↦ (hφ.le_add x a.1).trans ?_
    rw [add_comm]
    exact add_le_add le_rfl (le_sSup (Set.mem_image_of_mem φ a.2))

/-- A function `lam : X → ℝ≥0∞` is upper regular for `ofLawvereMetric d hd` if and only if
either `lam = fun _ ↦ ⊤` or `lam` is bounded above by some `b : ℝ≥0` and is a coweight of
`(X, d)`. -/
theorem isUpperRegular_ofLawvereMetric_iff {X : Type*} {d : X → X → ℝ≥0∞}
    (hd : LawvereMetric.IsLawvereMetric d) {lam : X → ℝ≥0∞} :
    IsUpperRegular (ofLawvereMetric d hd) lam ↔
      lam = (fun _ ↦ ⊤) ∨ ∃ b : ℝ≥0, (∀ x : X, lam x ≤ b) ∧ LawvereMetric.IsCoweight d lam := by
  constructor
  · intro hlam
    rcases isUpperRegular_iff.mp hlam with rfl | ⟨b, hb, _⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨b, hb, ?_⟩
      simpa only [specMetric_ofLawvereMetric] using hlam.isCoweight_specMetric
  · rintro (rfl | ⟨b, hb, hcw⟩)
    · exact isUpperRegular_top (ofLawvereMetric d hd)
    · refine isUpperRegular_iff.mpr (Or.inr ⟨b, hb, fun r ↦ ?_⟩)
      exact (isLowerRegular_ofLawvereMetric_iff hd).mpr (hcw.const_sub_isWeight r)

end MetricApproachSpaces

section OmegaCharacterizations

/-- A function `φ : X → ℝ≥0∞` is lower regular for `omega X` if and only if it is lower
semicontinuous. -/
theorem isLowerRegular_omega_iff {X : Type*} [TopologicalSpace X] {φ : X → ℝ≥0∞} :
    IsLowerRegular (omega X) φ ↔ LowerSemicontinuous φ := by
  constructor
  · intro hφ
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro r
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hA : (φ ⁻¹' Set.Iic r).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, closure_empty] at hx
      exact hx
    have hle := hφ.le_add_sSup x hA
    rw [omega_appDist_of_mem hx, zero_add] at hle
    have hs : sSup (φ '' (φ ⁻¹' Set.Iic r)) ≤ r := sSup_le (by rintro _ ⟨a, ha, rfl⟩; exact ha)
    exact hle.trans hs
  · intro hφ
    rw [isLowerRegular_iff_le_add]
    intro x A _
    by_cases hx : x ∈ closure A
    · rw [omega_appDist_of_mem hx, zero_add]
      have hsub : A ⊆ φ ⁻¹' Set.Iic (sSup (φ '' A)) := fun a ha ↦
        le_sSup (Set.mem_image_of_mem φ ha)
      exact closure_minimal hsub (hφ.isClosed_preimage _) hx
    · rw [omega_appDist_of_notMem hx, top_add]; exact le_top

/-- A function `lam : X → ℝ≥0∞` is upper regular for `omega X` if and only if either
`lam = fun _ ↦ ⊤` or `lam` is bounded above by some `b : ℝ≥0` and is upper semicontinuous. -/
theorem isUpperRegular_omega_iff {X : Type*} [TopologicalSpace X] {lam : X → ℝ≥0∞} :
    IsUpperRegular (omega X) lam ↔
      lam = (fun _ ↦ ⊤) ∨ ∃ b : ℝ≥0, (∀ x : X, lam x ≤ b) ∧ UpperSemicontinuous lam := by
  constructor
  · intro hlam
    rcases isUpperRegular_iff.mp hlam with rfl | ⟨b, hb, hr⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨b, hb, upperSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_⟩
      rcases lt_or_ge (b : ℝ≥0∞) y with hy | hy
      · have huniv : lam ⁻¹' Set.Iio y = Set.univ :=
          Set.eq_univ_of_forall fun x ↦ (hb x).trans_lt hy
        rw [huniv]; exact isOpen_univ
      · have hopen := (isLowerRegular_omega_iff.mp (hr b)).isOpen_preimage ((b : ℝ≥0∞) - y)
        have heq : lam ⁻¹' Set.Iio y =
            (fun x ↦ (b : ℝ≥0∞) - lam x) ⁻¹' Set.Ioi ((b : ℝ≥0∞) - y) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, ← not_le]
          exact not_congr (ENNReal.sub_le_sub_iff_left hy ENNReal.coe_ne_top).symm
        rwa [heq]
  · rintro (rfl | ⟨b, hb, husc⟩)
    · exact isUpperRegular_top (omega X)
    · refine isUpperRegular_iff.mpr (Or.inr ⟨b, hb, fun r ↦ isLowerRegular_omega_iff.mpr ?_⟩)
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro y
      by_cases hr : r = ⊤
      · subst hr
        have htop : (fun x ↦ (⊤ : ℝ≥0∞) - lam x) = fun _ ↦ ⊤ := funext fun x ↦
          ENNReal.top_sub ((hb x).trans_lt ENNReal.coe_lt_top).ne
        rw [htop]
        by_cases hy : y < ⊤
        · have huniv : (fun _ : X ↦ (⊤ : ℝ≥0∞)) ⁻¹' Set.Ioi y = Set.univ :=
            Set.eq_univ_of_forall fun _ ↦ hy
          rw [huniv]; exact isOpen_univ
        · have hempty : (fun _ : X ↦ (⊤ : ℝ≥0∞)) ⁻¹' Set.Ioi y = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ hx ↦ hy hx
          rw [hempty]; exact isOpen_empty
      · rcases le_or_gt r y with hry | hyr
        · have hempty : (fun x ↦ r - lam x) ⁻¹' Set.Ioi y = ∅ :=
            Set.eq_empty_of_forall_notMem fun x hx ↦ (tsub_le_self.trans hry).not_gt hx
          rw [hempty]; exact isOpen_empty
        · have heq : (fun x ↦ r - lam x) ⁻¹' Set.Ioi y = lam ⁻¹' Set.Iio (r - y) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, ← not_le]
            refine not_congr ?_
            have hle : r - lam x ≤ y ↔ r - lam x ≤ r - (r - y) := by
              rw [ENNReal.sub_sub_cancel hr hyr.le]
            exact hle.trans (ENNReal.sub_le_sub_iff_left tsub_le_self hr)
          rw [heq]; exact husc.isOpen_preimage (r - y)

/-- Subspace restriction commutes with the topological approach-space functor `omega`. -/
theorem subspace_omega_eq {X : Type*} [TopologicalSpace X] (A : Set X) :
    subspace (omega X) A = omega A := by
  ext a B
  rw [subspace_appDist]
  have hcl : a ∈ closure B ↔ a.1 ∈ closure (Subtype.val '' B) := by
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image B]; rfl
  by_cases ha : a ∈ closure B
  · rw [omega_appDist_of_mem ha, omega_appDist_of_mem (hcl.mp ha)]
  · rw [omega_appDist_of_notMem ha, omega_appDist_of_notMem (mt hcl.mpr ha)]

end OmegaCharacterizations

section LowenCompactnessIndex

/-- Lowen's index of compactness of an approach space $(X, \delta)$, defined via ultrafilters as
$\sup_{\mathcal{U}} \inf_{x \in X} \sup_{U \in \mathcal{U}} \delta(x, U)$. -/
noncomputable def lowenCompactnessIndex {X : Type*} (δ : ApproachSpace X) : ℝ≥0∞ :=
  ⨆ 𝒰 : Ultrafilter X, ⨅ x : X, ⨆ U : { U : Set X // U ∈ 𝒰 }, δ.appDist x U.1

lemma lowenCompactnessIndex_def {X : Type*} (δ : ApproachSpace X) :
    lowenCompactnessIndex δ =
      ⨆ 𝒰 : Ultrafilter X, ⨅ x : X, ⨆ U : { U : Set X // U ∈ 𝒰 }, δ.appDist x U.1 := rfl

/-- Proper-filter formulation of Lowen's index of compactness. -/
theorem lowenCompactnessIndex_eq_iSup_filter {X : Type*} (δ : ApproachSpace X) :
    lowenCompactnessIndex δ =
      ⨆ ℱ : { ℱ : Filter X // ℱ.NeBot }, ⨅ x : X,
        ⨆ F : { F : Set X // F ∈ ℱ.1 }, δ.appDist x F.1 := by
  refine le_antisymm ?_ ?_
  · rw [lowenCompactnessIndex_def]
    refine iSup_le fun 𝒰 ↦ ?_
    exact le_iSup (fun ℱ : { ℱ : Filter X // ℱ.NeBot } ↦
      ⨅ x : X, ⨆ F : { F : Set X // F ∈ ℱ.1 }, δ.appDist x F.1) ⟨(𝒰 : Filter X), 𝒰.neBot⟩
  · refine iSup_le fun ℱ ↦ ?_
    have : ℱ.1.NeBot := ℱ.2
    obtain ⟨𝒰, h𝒰⟩ := Filter.exists_ultrafilter_le ℱ.1
    refine (iInf_mono fun x ↦ iSup_le fun F ↦ ?_).trans
      (le_iSup_of_le 𝒰 le_rfl)
    exact le_iSup (fun U : { U : Set X // U ∈ 𝒰 } ↦ δ.appDist x U.1) ⟨F.1, h𝒰 F.2⟩

/-- A subset $J$ of `LowerRegular X` is an *inhabited lower ideal* if it is a nonempty directed
lower set in `LowerRegular X` consisting of inhabited functions. -/
def IsInhabitedLowerIdeal {X : Type*} (δ : ApproachSpace X)
    (J : Set (@LowerRegular X δ)) : Prop :=
  J.Nonempty ∧ IsLowerSet J ∧ DirectedOn (· ≤ ·) J ∧
    ∀ φ ∈ J, LawvereMetric.IsInhabitedWeight (φ : X → ℝ≥0∞)

lemma isInhabitedLowerIdeal_def {X : Type*} (δ : ApproachSpace X)
    (J : Set (@LowerRegular X δ)) :
    IsInhabitedLowerIdeal δ J =
      (J.Nonempty ∧ IsLowerSet J ∧ DirectedOn (· ≤ ·) J ∧
        ∀ φ ∈ J, LawvereMetric.IsInhabitedWeight (φ : X → ℝ≥0∞)) := rfl

@[simp, grind =]
lemma isInhabitedLowerIdeal_iff {X : Type*} {δ : ApproachSpace X}
    {J : Set (@LowerRegular X δ)} :
    IsInhabitedLowerIdeal δ J ↔
      J.Nonempty ∧ IsLowerSet J ∧ DirectedOn (· ≤ ·) J ∧
        ∀ φ ∈ J, LawvereMetric.IsInhabitedWeight (φ : X → ℝ≥0∞) := Iff.rfl

private lemma directedOn_finset_upper_bound {α : Type*} [Preorder α] {J : Set α}
    (hJne : J.Nonempty) (hJdir : DirectedOn (· ≤ ·) J) {ι : Type*} (s : Finset ι)
    (f : ι → α) (hf : ∀ i ∈ s, f i ∈ J) :
    ∃ ψ ∈ J, ∀ i ∈ s, f i ≤ ψ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨ψ, hψ⟩ := hJne
    exact ⟨ψ, hψ, fun _ hi ↦ (Finset.notMem_empty _ hi).elim⟩
  | @insert a s _ ih =>
    obtain ⟨ψ₀, hψ₀, hs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha : f a ∈ J := hf a (Finset.mem_insert_self a s)
    obtain ⟨ψ, hψ, hfa, hψ₀ψ⟩ := hJdir (f a) ha ψ₀ hψ₀
    refine ⟨ψ, hψ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hfa
    · exact (hs i his).trans hψ₀ψ

private lemma lowenCompactnessIndex_eq_iSup_ideal_aux {X : Type*} [δ : ApproachSpace X] :
    lowenCompactnessIndex δ =
      ⨆ J : { J : Set (LowerRegular X) // IsInhabitedLowerIdeal δ J },
        ⨅ x : X, ⨆ φ : J.1, φ.1 x := by
  refine le_antisymm ?_ ?_
  · rw [lowenCompactnessIndex_def]
    refine iSup_le fun 𝒰 ↦ ?_
    let J : Set (LowerRegular X) :=
      { φ : LowerRegular X | ∃ U ∈ 𝒰, ∀ u ∈ U, φ u = 0 }
    have hJ : IsInhabitedLowerIdeal δ J := by
      refine ⟨⟨⊥, Set.univ, 𝒰.univ_mem, fun _ _ ↦ rfl⟩, ?_, ?_, ?_⟩
      · rintro φ₁ φ₂ hle ⟨U, hU, h0⟩
        exact ⟨U, hU, fun u hu ↦ nonpos_iff_eq_zero.mp ((hle u).trans_eq (h0 u hu))⟩
      · rintro φ₁ ⟨U₁, hU₁, h0₁⟩ φ₂ ⟨U₂, hU₂, h0₂⟩
        refine ⟨φ₁ ⊔ φ₂, ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun u ⟨hu₁, hu₂⟩ ↦ ?_⟩,
          le_sup_left, le_sup_right⟩
        rw [LowerRegular.sup_apply, h0₁ u hu₁, h0₂ u hu₂, max_self]
      · rintro φ ⟨U, hU, h0⟩
        obtain ⟨u, hu⟩ := 𝒰.nonempty_of_mem hU
        rw [LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero, ← nonpos_iff_eq_zero]
        exact (iInf_le (fun x ↦ φ x) u).trans_eq (h0 u hu)
    refine le_trans (iInf_mono fun x ↦ iSup_le fun U ↦ ?_) (le_iSup_of_le ⟨J, hJ⟩ le_rfl)
    let φU : LowerRegular X := LowerRegular.mk (fun y ↦ δ.appDist y U.1)
      (isLowerRegular_appDist_set δ U.1)
    have hφU : φU ∈ J := ⟨U.1, U.2, fun u hu ↦ δ.appDist_eq_zero_of_mem hu⟩
    exact le_iSup (fun φ : J ↦ φ.1 x) ⟨φU, hφU⟩
  · refine iSup_le fun J ↦ ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let S : Set (Set X) := { U : Set X | ∃ φ ∈ J.1, U = { u : X | φ u < (ε : ℝ≥0∞) } }
    have hcond : ∀ T : Finset (Set X), (↑T : Set (Set X)) ⊆ S →
        (⋂₀ (↑T : Set (Set X))).Nonempty := by
      intro T hTS
      have hex : ∀ U ∈ T, ∃ φ ∈ J.1, U = { u : X | φ u < (ε : ℝ≥0∞) } :=
        fun U hU ↦ hTS hU
      choose f hfJ hfU using hex
      obtain ⟨ψ, hψJ, hψ_ub⟩ :=
        directedOn_finset_upper_bound J.2.1 J.2.2.2.1 T.attach
          (fun p ↦ f p.1 p.2) (fun p _ ↦ hfJ p.1 p.2)
      have hinf0 : (⨅ u : X, ψ u) = 0 :=
        LawvereMetric.isInhabitedWeight_iff_iInf_eq_zero.mp (J.2.2.2.2 ψ hψJ)
      have hlt : (⨅ u : X, ψ u) < (ε : ℝ≥0∞) := by rw [hinf0]; exact ENNReal.coe_pos.mpr hε
      obtain ⟨u₀, hu₀⟩ := iInf_lt_iff.mp hlt
      refine ⟨u₀, Set.mem_sInter.mpr fun U hUT ↦ ?_⟩
      have hUmem : U ∈ T := hUT
      have hUeq : U = { u : X | f U hUmem u < (ε : ℝ≥0∞) } := hfU U hUmem
      rw [hUeq, Set.mem_ofPred_eq]
      exact (hψ_ub ⟨U, hUmem⟩ (Finset.mem_attach T _) u₀).trans_lt hu₀
    obtain ⟨𝒰, hS𝒰⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty S hcond
    have hpt : ∀ x : X, (⨆ φ : J.1, φ.1 x) ≤
        (⨆ U : { U : Set X // U ∈ 𝒰 }, δ.appDist x U.1) + (ε : ℝ≥0∞) := by
      intro x
      refine iSup_le fun φ ↦ ?_
      let U : Set X := { u : X | φ.1 u < (ε : ℝ≥0∞) }
      have hUmem : U ∈ 𝒰 := hS𝒰 ⟨φ.1, φ.2, rfl⟩
      have hUne : U.Nonempty := 𝒰.nonempty_of_mem hUmem
      refine (φ.1.isLowerRegular.le_add_sSup x hUne).trans (add_le_add ?_ ?_)
      · exact le_iSup (fun V : { V : Set X // V ∈ 𝒰 } ↦ δ.appDist x V.1) ⟨U, hUmem⟩
      · refine sSup_le ?_
        rintro _ ⟨u, hu, rfl⟩
        exact hu.le
    calc
      (⨅ x : X, ⨆ φ : J.1, φ.1 x)
          ≤ ⨅ x : X, ((⨆ U : { U : Set X // U ∈ 𝒰 }, δ.appDist x U.1) + (ε : ℝ≥0∞)) :=
        iInf_mono hpt
      _ = (⨅ x : X, ⨆ U : { U : Set X // U ∈ 𝒰 }, δ.appDist x U.1) + (ε : ℝ≥0∞) :=
        ENNReal.iInf_add.symm
      _ ≤ lowenCompactnessIndex δ + (ε : ℝ≥0∞) := by
        gcongr
        rw [lowenCompactnessIndex_def]
        exact le_iSup (fun 𝒰' : Ultrafilter X ↦
          ⨅ x : X, ⨆ U : { U : Set X // U ∈ 𝒰' }, δ.appDist x U.1) 𝒰

/-- **Lowen's Ideal Formula for the Index of Compactness**:
`lowenCompactnessIndex δ` equals the supremum of `⨅ x, ⨆ φ ∈ J, φ x` over all inhabited
lower ideals `J` of `LowerRegular X`. -/
theorem lowenCompactnessIndex_eq_iSup_ideal {X : Type*} (δ : ApproachSpace X) :
    lowenCompactnessIndex δ =
      ⨆ J : { J : Set (@LowerRegular X δ) // IsInhabitedLowerIdeal δ J },
        ⨅ x : X, ⨆ φ : J.1, φ.1 x :=
  @lowenCompactnessIndex_eq_iSup_ideal_aux X δ

private lemma ultrafilter_le_nhds_iff_forall_mem_closure {X : Type*} [TopologicalSpace X]
    (𝒰 : Ultrafilter X) (x : X) :
    (𝒰 : Filter X) ≤ nhds x ↔ ∀ U ∈ 𝒰, x ∈ closure U := by
  constructor
  · intro hU U hUmem
    rw [mem_closure_iff_nhds]
    intro V hV
    exact 𝒰.nonempty_of_mem (Filter.inter_mem (hU hV) hUmem)
  · intro hcl V hV
    rcases Ultrafilter.mem_or_compl_mem 𝒰 V with hmem | hcompl
    · exact hmem
    · exfalso
      have hne := mem_closure_iff_nhds.mp (hcl Vᶜ hcompl) V hV
      rcases hne with ⟨y, hyV, hyVc⟩
      exact hyVc hyV

private lemma omega_iSup_appDist_eq_zero_iff {X : Type*} [TopologicalSpace X]
    (𝒰 : Ultrafilter X) (x : X) :
    (⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist x U.1) = 0 ↔ (𝒰 : Filter X) ≤ nhds x := by
  rw [ENNReal.iSup_eq_zero, ultrafilter_le_nhds_iff_forall_mem_closure]
  refine ⟨fun h U hU ↦ omega_appDist_eq_zero_iff.mp (h ⟨U, hU⟩), fun h ⟨U, hU⟩ ↦ ?_⟩
  exact omega_appDist_of_mem (h U hU)

private lemma omega_iSup_appDist_eq_top_of_not_le {X : Type*} [TopologicalSpace X]
    (𝒰 : Ultrafilter X) (x : X) (h : ¬ (𝒰 : Filter X) ≤ nhds x) :
    (⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist x U.1) = ⊤ := by
  rw [ultrafilter_le_nhds_iff_forall_mem_closure] at h
  push Not at h
  obtain ⟨U, hUmem, hUcl⟩ := h
  refine top_le_iff.mp (le_iSup_of_le ⟨U, hUmem⟩ ?_)
  rw [omega_appDist_of_notMem hUcl]

/-- **Lowen's Compactness Characterization for `omega`**: a topological space $X$ is compact
if and only if `lowenCompactnessIndex (omega X) = 0`. -/
theorem lowenCompactnessIndex_omega_eq_zero_iff {X : Type*} [TopologicalSpace X] :
    lowenCompactnessIndex (omega X) = 0 ↔ CompactSpace X := by
  rw [lowenCompactnessIndex_def, ENNReal.iSup_eq_zero, ← isCompact_univ_iff,
    isCompact_iff_ultrafilter_le_nhds]
  refine forall_congr' fun 𝒰 ↦ ?_
  constructor
  · intro hinf _
    have hlt : (⨅ x : X, ⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist x U.1) < ⊤ := by
      rw [hinf]; exact ENNReal.zero_lt_top
    obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
    refine ⟨x, Set.mem_univ x, ?_⟩
    by_contra hnot
    rw [omega_iSup_appDist_eq_top_of_not_le 𝒰 x hnot] at hx
    exact lt_irrefl (⊤ : ℝ≥0∞) hx
  · intro hle
    obtain ⟨x, _, hx⟩ := hle (by simp)
    rw [← nonpos_iff_eq_zero]
    exact (iInf_le (fun y ↦ ⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist y U.1) x).trans_eq
      ((omega_iSup_appDist_eq_zero_iff 𝒰 x).mpr hx)

/-- On any topological space, `lowenCompactnessIndex (omega X) = ⊤` if and only if $X$ is not
compact. -/
theorem lowenCompactnessIndex_omega_eq_top_iff {X : Type*} [TopologicalSpace X] :
    lowenCompactnessIndex (omega X) = ⊤ ↔ ¬ CompactSpace X := by
  constructor
  · intro htop hc
    rw [lowenCompactnessIndex_omega_eq_zero_iff.mpr hc] at htop
    exact ENNReal.zero_ne_top htop
  · intro hnc
    have hne0 : lowenCompactnessIndex (omega X) ≠ 0 :=
      fun h0 ↦ hnc (lowenCompactnessIndex_omega_eq_zero_iff.mp h0)
    rw [lowenCompactnessIndex_def] at hne0 ⊢
    have hpos : 0 < ⨆ 𝒰 : Ultrafilter X, ⨅ x : X,
        ⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist x U.1 := pos_iff_ne_zero.mpr hne0
    obtain ⟨𝒰, h𝒰⟩ := lt_iSup_iff.mp hpos
    refine top_le_iff.mp (le_iSup_of_le 𝒰 (le_iInf fun x ↦ ?_))
    have hxpos : 0 < ⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist x U.1 :=
      h𝒰.trans_le (iInf_le (fun y ↦ ⨆ U : { U : Set X // U ∈ 𝒰 }, (omega X).appDist y U.1) x)
    have hnot : ¬ (𝒰 : Filter X) ≤ nhds x :=
      fun hle ↦ hxpos.ne' ((omega_iSup_appDist_eq_zero_iff 𝒰 x).mpr hle)
    exact (omega_iSup_appDist_eq_top_of_not_le 𝒰 x hnot).ge

end LowenCompactnessIndex

section Witnesses

/-- Standard absolute-value metric on `ℝ` valued in `ℝ≥0∞`:
`absRealDist x y = ENNReal.ofReal |x - y|`. -/
noncomputable def absRealDist (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal |x - y|

lemma absRealDist_def (x y : ℝ) : absRealDist x y = ENNReal.ofReal |x - y| := rfl

@[simp, grind =]
lemma absRealDist_apply (x y : ℝ) : absRealDist x y = ENNReal.ofReal |x - y| := rfl

/-- `absRealDist` is a Lawvere metric on `ℝ`. -/
theorem isLawvereMetric_absRealDist : LawvereMetric.IsLawvereMetric absRealDist where
  self x := by simp only [absRealDist_apply, sub_self, abs_zero, ENNReal.ofReal_zero]
  triangle x y z := by
    simp only [absRealDist_apply]
    refine (ENNReal.ofReal_le_ofReal (abs_sub_le x y z)).trans_eq ?_
    exact ENNReal.ofReal_add (abs_nonneg (x - y)) (abs_nonneg (y - z))

/-- `absRealDist` is symmetric on `ℝ`. -/
theorem isSymmetric_absRealDist : LawvereMetric.IsSymmetric absRealDist := fun x y ↦ by
  simp only [absRealDist_apply, abs_sub_comm]

/-- `absRealDist` is separated on `ℝ`. -/
theorem isSeparated_absRealDist : LawvereMetric.IsSeparated absRealDist := fun x y hxy _ ↦ by
  rw [absRealDist_apply, ENNReal.ofReal_eq_zero] at hxy
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hxy (abs_nonneg (x - y))))

/-- Positive lower-regularity witness on `ofLawvereMetric absRealDist`: `x ↦ ENNReal.ofReal |x|`
is lower regular. -/
theorem isLowerRegular_absRealDist_abs :
    IsLowerRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
      (fun x : ℝ ↦ ENNReal.ofReal |x|) := by
  rw [isLowerRegular_ofLawvereMetric_iff isLawvereMetric_absRealDist, LawvereMetric.isWeight_iff]
  intro x y
  simp only [absRealDist_apply]
  have hle : |x| ≤ |y| + |x - y| := by
    calc
      |x| = |y + (x - y)| := by ring_nf
      _ ≤ |y| + |x - y| := abs_add_le y (x - y)
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_add (abs_nonneg y) (abs_nonneg _))

/-- Negative lower-regularity witness on `ofLawvereMetric absRealDist`:
`x ↦ 2 * ENNReal.ofReal |x|` is not lower regular. -/
theorem not_isLowerRegular_two_mul_absRealDist_abs :
    ¬ IsLowerRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
      (fun x : ℝ ↦ 2 * ENNReal.ofReal |x|) := by
  intro h
  rw [isLowerRegular_ofLawvereMetric_iff isLawvereMetric_absRealDist, LawvereMetric.isWeight_iff]
    at h
  have h10 := h 1 0
  simp only [absRealDist_apply, abs_one, ENNReal.ofReal_one, abs_zero, ENNReal.ofReal_zero,
    mul_zero, sub_zero, zero_add, mul_one] at h10
  norm_num at h10

/-- Positive upper-regularity witness on `ofLawvereMetric absRealDist`:
`x ↦ 1 - ENNReal.ofReal |x|` is upper regular. -/
theorem isUpperRegular_absRealDist_one_sub_abs :
    IsUpperRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
      (fun x : ℝ ↦ 1 - ENNReal.ofReal |x|) :=
  isLowerRegular_absRealDist_abs.const_sub_isUpperRegular ENNReal.one_ne_top

/-- Negative upper-regularity witness on `ofLawvereMetric absRealDist`:
`x ↦ ENNReal.ofReal |x|` is neither constant `⊤` nor bounded above, hence not upper regular. -/
theorem not_isUpperRegular_absRealDist_abs :
    ¬ IsUpperRegular (ofLawvereMetric absRealDist isLawvereMetric_absRealDist)
      (fun x : ℝ ↦ ENNReal.ofReal |x|) := by
  intro h
  rw [isUpperRegular_ofLawvereMetric_iff isLawvereMetric_absRealDist] at h
  rcases h with htop | ⟨b, hb, _⟩
  · have h0 := congrFun htop 0
    simp at h0
  · have h1 := hb ((b : ℝ) + 1)
    have hnonneg : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
    rw [abs_of_nonneg hnonneg, ← ENNReal.ofReal_coe_nnreal (p := b)] at h1
    have hle : (b : ℝ) + 1 ≤ (b : ℝ) := (ENNReal.ofReal_le_ofReal_iff b.coe_nonneg).mp h1
    linarith

/-- Compactness-index witness for the unit interval `[0, 1]`:
`lowenCompactnessIndex (omega (Set.Icc (0 : ℝ) 1)) = 0`. -/
theorem lowenCompactnessIndex_omega_unitInterval :
    lowenCompactnessIndex (omega (Set.Icc (0 : ℝ) 1)) = 0 :=
  lowenCompactnessIndex_omega_eq_zero_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)

/-- Compactness-index witness for `ℝ`: `lowenCompactnessIndex (omega ℝ) = ⊤`. -/
theorem lowenCompactnessIndex_omega_real :
    lowenCompactnessIndex (omega ℝ) = ⊤ := by
  rw [lowenCompactnessIndex_eq_iSup_filter]
  refine top_le_iff.mp (le_iSup_of_le ⟨Filter.atTop, Filter.atTop_neBot⟩
    (le_iInf fun x ↦ ?_))
  have hmem : Set.Ioi (x + 1) ∈ (Filter.atTop : Filter ℝ) := Filter.Ioi_mem_atTop (x + 1)
  refine le_iSup_of_le
    (f := fun F : { F : Set ℝ // F ∈ (Filter.atTop : Filter ℝ) } ↦ (omega ℝ).appDist x F.1)
    ⟨Set.Ioi (x + 1), hmem⟩ ?_
  have hnot : x ∉ closure (Set.Ioi (x + 1)) := by
    rw [closure_Ioi, Set.mem_Ici]
    linarith
  rw [omega_appDist_of_notMem hnot]

end Witnesses

end Topology.ApproachSpace

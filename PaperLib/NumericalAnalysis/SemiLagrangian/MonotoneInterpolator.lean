module

public import PaperLib.NumericalAnalysis.TimeIntegration.Patankar
public import PaperLib.NumericalAnalysis.Interpolation.TensorHat
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Euclidean MPE Bridge and Monotone Quadratic-Accurate Spatial Interpolators

This module bridges the Modified Patankar–Euler (MPE) time-marching operator from
`PaperLib.NumericalAnalysis.TimeIntegration.Patankar` onto `EuclideanSpace ℝ ι`, develops compact
positively invariant subsimplex (`NumericalAnalysis.subsimplex`) and hypercube
(`NumericalAnalysis.omegaBox`) domains with Euclidean norm and $O(\Delta t^2)$ local consistency
bounds, and establishes monotone quadratic-accurate spatial interpolation
(`NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn`) together with a general barycentric
convex-combination constructor and two concrete multi-dimensional realizations:

1. **Multilinear $\mathbb{Q}_1$ box interpolation** (`NumericalAnalysis.multilinearBoxInterp`) on
   `omegaBox ι M` built over `PaperLib.NumericalAnalysis.Interpolation.TensorHat`.
2. **Kuhn–Freudenthal simplicial $\mathbb{P}_1$ interpolation**
   (`NumericalAnalysis.kuhnSimplexInterp`) on `subsimplex ι M`, where every grid node
   `simplexGridNode ι M m k` remains inside `subsimplex ι M`.

## Main declarations

- **Euclidean MPE bridge & invariant domains**: `NumericalAnalysis.subsimplex`,
  `NumericalAnalysis.omegaBox`, `NumericalAnalysis.subsimplex_subset_omegaBox`,
  `NumericalAnalysis.zero_mem_subsimplex`, `NumericalAnalysis.norm_le_sum_abs`,
  `NumericalAnalysis.norm_le_of_mem_subsimplex`, `NumericalAnalysis.isCompact_omegaBox`,
  `NumericalAnalysis.isCompact_subsimplex`, `NumericalAnalysis.abs_le_mul_abs_coord_of_subsimplex`,
  `NumericalAnalysis.eucMpeStep`, `NumericalAnalysis.eucMpeStep_nonneg`,
  `NumericalAnalysis.eucMpeStep_pos`, `NumericalAnalysis.sum_eucMpeStep`,
  `NumericalAnalysis.eucMpeStep_mem_subsimplex`, `NumericalAnalysis.eucMpeStep_mem_omegaBox`,
  `NumericalAnalysis.continuousOn_eucMpeStep_param`,
  `NumericalAnalysis.norm_eucMpeStep_sub_euler_le`.
- **Monotone quadratic interpolators & concrete realizations**:
  `NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn`,
  `NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_of_barycentric`,
  `NumericalAnalysis.abs_barycentric_sub_le_of_lipschitzOnWith`,
  `NumericalAnalysis.boxGridNode`, `NumericalAnalysis.multilinearBoxInterp`,
  `NumericalAnalysis.continuous_multilinearBoxInterp`,
  `NumericalAnalysis.continuousOn_multilinearBoxInterp`,
  `NumericalAnalysis.multilinearBoxInterp_boxGridNode`,
  `NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_multilinearBoxInterp`,
  `NumericalAnalysis.SimplexGridIndex`, `NumericalAnalysis.simplexGridNode`,
  `NumericalAnalysis.simplexGridNode_mem_subsimplex`, `NumericalAnalysis.simplexGridWeight`,
  `NumericalAnalysis.kuhnSimplexInterp`, `NumericalAnalysis.continuous_kuhnSimplexInterp`,
  `NumericalAnalysis.continuousOn_kuhnSimplexInterp`,
  `NumericalAnalysis.kuhnSimplexInterp_simplexGridNode`,
  `NumericalAnalysis.isMonotoneQuadraticInterpolatorOn_kuhnSimplexInterp`.
-/

@[expose] public section

open PaperLib.NumericalAnalysis
open scoped Matrix InnerProductSpace

namespace NumericalAnalysis

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {κ : Type*} (s : Finset κ) (f : κ → α → β)
    (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun a ↦ ∑ k ∈ s, f k a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma euc_sum_smul_apply {ι κ : Type*} (s : Finset κ)
    (c : κ → ℝ) (v : κ → EuclideanSpace ℝ ι) (j : ι) :
    (∑ k ∈ s, c k • v k) j = ∑ k ∈ s, c k * v k j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      ih]

/-! ### 1. Euclidean MPE bridge, subsimplex, and invariant box -/

section EuclideanBridge

/-- Closed nonnegative subsimplex `{x : EuclideanSpace ℝ ι | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ M}`. -/
def subsimplex (ι : Type*) [Fintype ι] (M : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ M}

/-- Definitional expansion of `NumericalAnalysis.subsimplex`. -/
theorem subsimplex_def (ι : Type*) [Fintype ι] (M : ℝ) :
    subsimplex ι M = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ M} := rfl

/-- Membership characterization for `NumericalAnalysis.subsimplex`. -/
@[simp, grind =]
theorem mem_subsimplex_iff {ι : Type*} [Fintype ι] {M : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ subsimplex ι M ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ M := Iff.rfl

/-- Closed coordinate hypercube `{x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i ∧ x i ≤ M}`. -/
def omegaBox (ι : Type*) (M : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ M}

/-- Definitional expansion of `NumericalAnalysis.omegaBox`. -/
theorem omegaBox_def (ι : Type*) (M : ℝ) :
    omegaBox ι M = {x | ∀ i, 0 ≤ x i ∧ x i ≤ M} := rfl

/-- Membership characterization for `NumericalAnalysis.omegaBox`. -/
@[simp, grind =]
theorem mem_omegaBox_iff {ι : Type*} {M : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ omegaBox ι M ↔ ∀ i, 0 ≤ x i ∧ x i ≤ M := Iff.rfl

/-- Every point of `subsimplex ι M` lies in `omegaBox ι M`. -/
theorem subsimplex_subset_omegaBox (ι : Type*) [Fintype ι] (M : ℝ) :
    subsimplex ι M ⊆ omegaBox ι M := fun _ hx i ↦
  ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

/-- For `0 ≤ M`, the origin belongs to `subsimplex ι M`. -/
theorem zero_mem_subsimplex {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 ≤ M) :
    (0 : EuclideanSpace ℝ ι) ∈ subsimplex ι M := by simp [hM]

/-- The Euclidean $\ell^2$ norm on `EuclideanSpace ℝ ι` is bounded by `∑ i, |v i|`. -/
theorem norm_le_sum_abs {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    ‖v‖ ≤ ∑ i, |v i| := by
  have hsum_nonneg : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hsq : ‖v‖ ^ 2 ≤ (∑ i, |v i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle : ∀ s : Finset ι, ∑ i ∈ s, ‖v i‖ ^ 2 ≤ (∑ i ∈ s, |v i|) ^ 2 := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Real.norm_eq_abs, sq_abs]
        have h1 : 0 ≤ |v a| := abs_nonneg _
        have h2 : 0 ≤ ∑ i ∈ s, |v i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        nlinarith [sq_abs (v a)]
    exact hle Finset.univ
  nlinarith [norm_nonneg v]

/-- On `subsimplex ι M`, the Euclidean norm satisfies `‖x‖ ≤ M`. -/
theorem norm_le_of_mem_subsimplex {ι : Type*} [Fintype ι] {M : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ subsimplex ι M) : ‖x‖ ≤ M :=
  (norm_le_sum_abs x).trans <| (Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx.1 i)).trans_le hx.2

/-- Compactness of `omegaBox ι M`. -/
theorem isCompact_omegaBox (ι : Type*) (M : ℝ) : IsCompact (omegaBox ι M) := by
  have hEq : omegaBox ι M = WithLp.toLp 2 '' Set.pi Set.univ (fun _ : ι ↦ Set.Icc 0 M) := by
    ext x
    exact ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩,
      fun ⟨y, hy, hEq⟩ i ↦ hEq ▸ hy i (Set.mem_univ i)⟩
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- Compactness of `subsimplex ι M` for finite `ι`. -/
theorem isCompact_subsimplex (ι : Type*) [Fintype ι] (M : ℝ) : IsCompact (subsimplex ι M) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} := by
    have hEq : {x : EuclideanSpace ℝ ι | ∀ i, 0 ≤ x i} =
        ⋂ i : ι, {x : EuclideanSpace ℝ ι | 0 ≤ x i} := by ext x; simp
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hsum_cont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, x i) :=
    continuous_sum_finset Finset.univ (fun i (x : EuclideanSpace ℝ ι) ↦ x i)
      fun i _ ↦ PiLp.continuous_apply 2 _ i
  exact (isCompact_omegaBox ι M).of_isClosed_subset
    (h1.inter (isClosed_le hsum_cont continuous_const)) (subsimplex_subset_omegaBox ι M)

/-- On `subsimplex ι M`, any function vanishing on `{x | x j = 0}` and `L`-Lipschitz on
`subsimplex ι M` satisfies `|g x| ≤ L * |x j|`. -/
theorem abs_le_mul_abs_coord_of_subsimplex {ι : Type*} [Fintype ι] {M L : ℝ}
    {g : EuclideanSpace ℝ ι → ℝ} (j : ι)
    (hzero : ∀ y ∈ subsimplex ι M, y j = 0 → g y = 0)
    (hlip : ∀ x ∈ subsimplex ι M, ∀ y ∈ subsimplex ι M, |g x - g y| ≤ L * ‖x - y‖)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ subsimplex ι M) : |g x| ≤ L * |x j| := by
  classical
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (Function.update x.ofLp j 0)
  have hy : y ∈ subsimplex ι M := by
    refine ⟨fun i ↦ ?_, (Finset.sum_le_sum fun i _ ↦ ?_).trans hx.2⟩
    · change 0 ≤ Function.update x.ofLp j 0 i
      by_cases hij : i = j <;> simp [hij, hx.1 i]
    · change Function.update x.ofLp j 0 i ≤ x i
      by_cases hij : i = j
      · subst hij; simp [hx.1 i]
      · simp [hij]
  have hyj : y j = 0 := by change Function.update x.ofLp j 0 j = 0; simp
  have hnorm : ‖x - y‖ = |x j| := by
    have hsq : ‖x - y‖ ^ 2 = |x j| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]
      · change ‖x j - Function.update x.ofLp j 0 j‖ ^ 2 = |x j| ^ 2; simp [Real.norm_eq_abs]
      · intro i _ hij; change ‖x i - Function.update x.ofLp j 0 i‖ ^ 2 = 0; simp [hij]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    nlinarith [norm_nonneg (x - y), abs_nonneg (x j)]
  calc |g x| = |g x - g y| := by rw [hzero y hy hyj, sub_zero]
    _ ≤ L * ‖x - y‖ := hlip x hx y hy
    _ = L * |x j| := by rw [hnorm]

section EucMPE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean Modified Patankar–Euler one-step operator `WithLp.toLp 2 (mpeStep Δt P D x.ofLp)`. -/
noncomputable def eucMpeStep (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 (mpeStep Δt P D x.ofLp)

/-- Definitional expansion of `NumericalAnalysis.eucMpeStep`. -/
theorem eucMpeStep_def (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    eucMpeStep Δt P D x = WithLp.toLp 2 (mpeStep Δt P D x.ofLp) := rfl

/-- Coordinatewise evaluation of `NumericalAnalysis.eucMpeStep`. -/
@[simp, grind =]
theorem eucMpeStep_apply (Δt : ℝ) (P D : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    eucMpeStep Δt P D x i = mpeStep Δt P D x.ofLp i := rfl

/-- At `Δt = 0`, `eucMpeStep` is the identity on `EuclideanSpace ℝ ι`. -/
@[simp, grind =]
theorem eucMpeStep_zero (P D : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    eucMpeStep 0 P D x = x := by ext i; simp

/-- Unconditional coordinatewise nonnegativity of `eucMpeStep`. -/
theorem eucMpeStep_nonneg {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ eucMpeStep Δt P D x i :=
  mpeStep_nonneg hΔt hP hbal hx i

/-- Unconditional strict positivity preservation of `eucMpeStep`. -/
theorem eucMpeStep_pos {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) (i : ι) : 0 < eucMpeStep Δt P D x i :=
  mpeStep_pos hΔt hP hbal hx i

/-- Exact discrete mass conservation for `eucMpeStep`. -/
theorem sum_eucMpeStep {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) :
    ∑ i, eucMpeStep Δt P D x i = ∑ i, x i := sum_mpeStep hΔt hP hbal hx

/-- Positive invariance of `subsimplex ι M` under `eucMpeStep`. -/
theorem eucMpeStep_mem_subsimplex {Δt M : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ subsimplex ι M) :
    eucMpeStep Δt P D x ∈ subsimplex ι M :=
  ⟨eucMpeStep_nonneg hΔt hP hbal hx.1, (sum_eucMpeStep hΔt hP hbal hx.1).le.trans hx.2⟩

/-- Positive invariance of `omegaBox ι M` for initial states in `subsimplex ι M`. -/
theorem eucMpeStep_mem_omegaBox {Δt M : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ subsimplex ι M) :
    eucMpeStep Δt P D x ∈ omegaBox ι M :=
  subsimplex_subset_omegaBox ι M (eucMpeStep_mem_subsimplex hΔt hP hbal hx)

/-- Parameter continuity of `a ↦ eucMpeStep Δt (P a) (D a) x` on `S`, valid even at boundary states
`x` with zero coordinates. -/
theorem continuousOn_eucMpeStep_param {α : Type*} [TopologicalSpace α] {S : Set α}
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : α → Matrix ι ι ℝ} {x : EuclideanSpace ℝ ι}
    (hx : ∀ i, 0 ≤ x i) (hP_cont : ContinuousOn P S) (hD_cont : ContinuousOn D S)
    (hP : ∀ a ∈ S, (P a).IsEntrywiseNonneg)
    (hbal : ∀ a ∈ S, ∀ j, (∑ i, P a i j) = (D a *ᵥ 1) j) :
    ContinuousOn (fun a ↦ eucMpeStep Δt (P a) (D a) x) S :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).comp_continuousOn
    (continuousOn_mpeStep_param hΔt hx hP_cont hD_cont hP hbal)

/-- **Euclidean $O(\Delta t^2)$ local consistency bound**: the Euclidean norm of the local residual
between `eucMpeStep Δt P D x` and `x + Δt • toLp (pdsFlux P D)` is bounded by
`2 * card ι * K * Δt * ∑ i, |Δt * pdsFlux P D i|`. -/
theorem norm_eucMpeStep_sub_euler_le {Δt : ℝ} (hΔt : 0 ≤ Δt) {P D : Matrix ι ι ℝ}
    (hP : P.IsEntrywiseNonneg) (hbal : ∀ j, (∑ i, P i j) = (D *ᵥ 1) j)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 ≤ x i) (hPdiag : ∀ i, P i i = 0) {K : ℝ} (hK : 0 ≤ K)
    (hPbnd : ∀ i j, |P i j| ≤ K * |x j|) (hDbnd : ∀ i j, |D i j| ≤ K * |x i|) :
    ‖eucMpeStep Δt P D x - (x + Δt • WithLp.toLp 2 (pdsFlux P D))‖ ≤
      2 * (Fintype.card ι : ℝ) * K * Δt * ∑ i, |Δt * pdsFlux P D i| :=
  (norm_le_sum_abs _).trans <|
    (Finset.sum_congr rfl fun _ _ ↦ rfl).trans_le
      (sum_abs_mpeStep_sub_euler_le hΔt hP hbal hx hPdiag hK hPbnd hDbnd)

end EucMPE

end EuclideanBridge

/-! ### 2. Monotone quadratic-accurate interpolators, barycentric constructor, and realizations -/

section Interpolation

section GeneralInterpolator

variable {ι κ : Type*} [Fintype ι]

/-- Predicate characterizing a monotone, affine-homogeneous, quadratic-accurate spatial
interpolation operator `interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ` on a domain `D` with nodes
`nodes : κ → EuclideanSpace ℝ ι`, mesh size `Δx`, and error constant `C_I`. -/
def IsMonotoneQuadraticInterpolatorOn (D : Set (EuclideanSpace ℝ ι))
    (nodes : κ → EuclideanSpace ℝ ι) (Δx C_I : ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 ≤ C_I ∧
    (∀ i, nodes i ∈ D) ∧
    (∀ ⦃W₁ W₂ : κ → ℝ⦄, (∀ i, W₁ i ≤ W₂ i) → ∀ z ∈ D, interp W₁ z ≤ interp W₂ z) ∧
    (∀ (a b : ℝ) (W : κ → ℝ), ∀ z ∈ D,
      interp (fun i ↦ a * W i + b) z = a * interp W z + b) ∧
    (∀ (y : EuclideanSpace ℝ ι), ∀ z ∈ D,
      |interp (fun i ↦ ‖nodes i - y‖ ^ 2) z - ‖z - y‖ ^ 2| ≤ C_I * Δx ^ 2)

/-- Definitional expansion of `NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn`. -/
theorem isMonotoneQuadraticInterpolatorOn_def (D : Set (EuclideanSpace ℝ ι))
    (nodes : κ → EuclideanSpace ℝ ι) (Δx C_I : ℝ)
    (interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ) :
    IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp =
      (0 ≤ C_I ∧ (∀ i, nodes i ∈ D) ∧
        (∀ ⦃W₁ W₂ : κ → ℝ⦄, (∀ i, W₁ i ≤ W₂ i) → ∀ z ∈ D, interp W₁ z ≤ interp W₂ z) ∧
        (∀ (a b : ℝ) (W : κ → ℝ), ∀ z ∈ D,
          interp (fun i ↦ a * W i + b) z = a * interp W z + b) ∧
        (∀ (y : EuclideanSpace ℝ ι), ∀ z ∈ D,
          |interp (fun i ↦ ‖nodes i - y‖ ^ 2) z - ‖z - y‖ ^ 2| ≤ C_I * Δx ^ 2)) := rfl

/-- Characterization of `NumericalAnalysis.IsMonotoneQuadraticInterpolatorOn`. -/
@[simp, grind =]
theorem isMonotoneQuadraticInterpolatorOn_iff {D : Set (EuclideanSpace ℝ ι)}
    {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ} :
    IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp ↔
      0 ≤ C_I ∧ (∀ i, nodes i ∈ D) ∧
        (∀ ⦃W₁ W₂ : κ → ℝ⦄, (∀ i, W₁ i ≤ W₂ i) → ∀ z ∈ D, interp W₁ z ≤ interp W₂ z) ∧
        (∀ (a b : ℝ) (W : κ → ℝ), ∀ z ∈ D,
          interp (fun i ↦ a * W i + b) z = a * interp W z + b) ∧
        (∀ (y : EuclideanSpace ℝ ι), ∀ z ∈ D,
          |interp (fun i ↦ ‖nodes i - y‖ ^ 2) z - ‖z - y‖ ^ 2| ≤ C_I * Δx ^ 2) := Iff.rfl

/-- Constant grid functions are reproduced identically on `D`. -/
theorem IsMonotoneQuadraticInterpolatorOn.interp_const
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    (c : ℝ) {z : EuclideanSpace ℝ ι} (hz : z ∈ D) : interp (fun _ ↦ c) z = c := by
  simpa using hI.2.2.2.1 0 c (fun _ ↦ 0) z hz

/-- Constant-shift additivity `interp (W + c) z = interp W z + c` on `D`. -/
theorem IsMonotoneQuadraticInterpolatorOn.interp_add_const
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    (W : κ → ℝ) (c : ℝ) {z : EuclideanSpace ℝ ι} (hz : z ∈ D) :
    interp (fun i ↦ W i + c) z = interp W z + c := by
  simpa using hI.2.2.2.1 1 c W z hz

/-- Constant-shift subtraction `interp (W - c) z = interp W z - c` on `D`. -/
theorem IsMonotoneQuadraticInterpolatorOn.interp_sub_const
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    (W : κ → ℝ) (c : ℝ) {z : EuclideanSpace ℝ ι} (hz : z ∈ D) :
    interp (fun i ↦ W i - c) z = interp W z - c := by
  simpa [sub_eq_add_neg] using hI.2.2.2.1 1 (-c) W z hz

/-- Scaled quadratic error bound for `‖nodes i - y‖ ^ 2 / (2 * ε)` on `D` when `0 < ε`. -/
theorem IsMonotoneQuadraticInterpolatorOn.abs_interp_sq_div_sub_le
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    {ε : ℝ} (hε : 0 < ε) (y : EuclideanSpace ℝ ι) {z : EuclideanSpace ℝ ι} (hz : z ∈ D) :
    |interp (fun i ↦ ‖nodes i - y‖ ^ 2 / (2 * ε)) z - ‖z - y‖ ^ 2 / (2 * ε)| ≤
      C_I * Δx ^ 2 / (2 * ε) := by
  have h2ε : 0 < 2 * ε := mul_pos two_pos hε
  have hfun : (fun i ↦ ‖nodes i - y‖ ^ 2 / (2 * ε)) =
      fun i ↦ (2 * ε)⁻¹ * ‖nodes i - y‖ ^ 2 + 0 := by ext i; ring
  rw [hfun, hI.2.2.2.1 ((2 * ε)⁻¹) 0 (fun i ↦ ‖nodes i - y‖ ^ 2) z hz, add_zero]
  have hsub : (2 * ε)⁻¹ * interp (fun i ↦ ‖nodes i - y‖ ^ 2) z - ‖z - y‖ ^ 2 / (2 * ε) =
      (interp (fun i ↦ ‖nodes i - y‖ ^ 2) z - ‖z - y‖ ^ 2) / (2 * ε) := by ring
  rw [hsub, abs_div, abs_of_pos h2ε]
  exact div_le_div_of_nonneg_right (hI.2.2.2.2 y z hz) h2ε.le

/-- Uniform $\ell^\infty$ bound `|interp W z| ≤ B` on `D` whenever `∀ i, |W i| ≤ B`. -/
theorem IsMonotoneQuadraticInterpolatorOn.abs_interp_le
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx C_I B : ℝ}
    {interp : (κ → ℝ) → EuclideanSpace ℝ ι → ℝ}
    (hI : IsMonotoneQuadraticInterpolatorOn D nodes Δx C_I interp)
    {W : κ → ℝ} (hW : ∀ i, |W i| ≤ B) {z : EuclideanSpace ℝ ι} (hz : z ∈ D) :
    |interp W z| ≤ B :=
  abs_le.mpr
    ⟨(hI.interp_const (-B) hz).symm.trans_le (hI.2.2.1 (fun i ↦ (abs_le.mp (hW i)).1) z hz),
      (hI.2.2.1 (fun i ↦ (abs_le.mp (hW i)).2) z hz).trans_eq (hI.interp_const B hz)⟩

/-- **Barycentric convex-combination constructor**: any finite-stencil convex combination
reproducing `z` with support radius `κ₀ * Δx` satisfies
`IsMonotoneQuadraticInterpolatorOn D nodes Δx (κ₀ ^ 2)`. -/
theorem isMonotoneQuadraticInterpolatorOn_of_barycentric
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx κ₀ : ℝ}
    (hnodes : ∀ i, nodes i ∈ D)
    (s : EuclideanSpace ℝ ι → Finset κ) (weight : EuclideanSpace ℝ ι → κ → ℝ)
    (hbary : ∀ z ∈ D, (∀ i ∈ s z, 0 ≤ weight z i) ∧ (∑ i ∈ s z, weight z i = 1) ∧
      (∑ i ∈ s z, weight z i • nodes i = z) ∧
      (∀ i ∈ s z, weight z i ≠ 0 → ‖nodes i - z‖ ≤ κ₀ * Δx)) :
    IsMonotoneQuadraticInterpolatorOn D nodes Δx (κ₀ ^ 2)
      (fun W z ↦ ∑ i ∈ s z, weight z i * W i) := by
  refine ⟨sq_nonneg κ₀, hnodes,
    fun W₁ W₂ hW z hz ↦ Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (hW i) ((hbary z hz).1 i hi),
    fun a b W z hz ↦ ?_, fun y z hz ↦ ?_⟩
  · have hsum1 := (hbary z hz).2.1
    calc ∑ i ∈ s z, weight z i * (a * W i + b)
        = a * (∑ i ∈ s z, weight z i * W i) + (∑ i ∈ s z, weight z i) * b := by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          exact congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ by ring)
      _ = a * (∑ i ∈ s z, weight z i * W i) + b := by rw [hsum1, one_mul]
  · obtain ⟨hw0, hw1, hw_rep, hw_supp⟩ := hbary z hz
    have hzero : ∑ i ∈ s z, weight z i • (nodes i - z) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hw_rep, ← Finset.sum_smul, hw1, one_smul, sub_self]
    have hlin : ∑ i ∈ s z, weight z i * ⟪nodes i - z, z - y⟫_ℝ = 0 := by
      calc ∑ i ∈ s z, weight z i * ⟪nodes i - z, z - y⟫_ℝ
          = ⟪∑ i ∈ s z, weight z i • (nodes i - z), z - y⟫_ℝ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        _ = 0 := by rw [hzero, inner_zero_left]
    have hexp : ∀ i : κ, ‖nodes i - y‖ ^ 2 =
        ‖nodes i - z‖ ^ 2 + 2 * ⟪nodes i - z, z - y⟫_ℝ + ‖z - y‖ ^ 2 := fun i ↦ by
      rw [show nodes i - y = (nodes i - z) + (z - y) by abel, norm_add_sq_real]
    have hdiff : (∑ i ∈ s z, weight z i * ‖nodes i - y‖ ^ 2) - ‖z - y‖ ^ 2 =
        ∑ i ∈ s z, weight z i * ‖nodes i - z‖ ^ 2 := by
      simp_rw [hexp, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hmid : ∑ i ∈ s z, weight z i * (2 * ⟪nodes i - z, z - y⟫_ℝ) = 0 := by
        rw [show (∑ i ∈ s z, weight z i * (2 * ⟪nodes i - z, z - y⟫_ℝ)) =
          2 * ∑ i ∈ s z, weight z i * ⟪nodes i - z, z - y⟫_ℝ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, hlin, mul_zero]
      rw [hmid, hw1]; ring
    rw [hdiff, abs_of_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw0 i hi) (sq_nonneg _))]
    calc ∑ i ∈ s z, weight z i * ‖nodes i - z‖ ^ 2
        ≤ ∑ i ∈ s z, weight z i * (κ₀ * Δx) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          by_cases hwi : weight z i = 0
          · simp [hwi]
          · exact mul_le_mul_of_nonneg_left
              (by nlinarith [hw_supp i hi hwi, norm_nonneg (nodes i - z)]) (hw0 i hi)
      _ = κ₀ ^ 2 * Δx ^ 2 := by rw [← Finset.sum_mul, hw1]; ring

/-- First-order Lipschitz approximation bound for any barycentric convex-combination operator. -/
theorem abs_barycentric_sub_le_of_lipschitzOnWith
    {D : Set (EuclideanSpace ℝ ι)} {nodes : κ → EuclideanSpace ℝ ι} {Δx κ₀ L : ℝ}
    (hL : 0 ≤ L) (hnodes : ∀ i, nodes i ∈ D)
    (s : EuclideanSpace ℝ ι → Finset κ) (weight : EuclideanSpace ℝ ι → κ → ℝ)
    (hbary : ∀ z ∈ D, (∀ i ∈ s z, 0 ≤ weight z i) ∧ (∑ i ∈ s z, weight z i = 1) ∧
      (∀ i ∈ s z, weight z i ≠ 0 → ‖nodes i - z‖ ≤ κ₀ * Δx))
    {w : EuclideanSpace ℝ ι → ℝ} (hw : ∀ x ∈ D, ∀ y ∈ D, |w x - w y| ≤ L * ‖x - y‖)
    {z : EuclideanSpace ℝ ι} (hz : z ∈ D) :
    |(∑ i ∈ s z, weight z i * w (nodes i)) - w z| ≤ L * κ₀ * Δx := by
  obtain ⟨hw0, hw1, hw_supp⟩ := hbary z hz
  have hdiff : (∑ i ∈ s z, weight z i * w (nodes i)) - w z =
      ∑ i ∈ s z, weight z i * (w (nodes i) - w z) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [hdiff]
  calc |∑ i ∈ s z, weight z i * (w (nodes i) - w z)|
      ≤ ∑ i ∈ s z, weight z i * |w (nodes i) - w z| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i hi ↦ by
          rw [abs_mul, abs_of_nonneg (hw0 i hi)]
    _ ≤ ∑ i ∈ s z, weight z i * (L * κ₀ * Δx) := Finset.sum_le_sum fun i hi ↦ by
        by_cases hwi : weight z i = 0
        · simp [hwi]
        · exact mul_le_mul_of_nonneg_left
            ((hw (nodes i) (hnodes i) z hz).trans
              (by linarith [mul_le_mul_of_nonneg_left (hw_supp i hi hwi) hL])) (hw0 i hi)
    _ = L * κ₀ * Δx := by rw [← Finset.sum_mul, hw1, one_mul]

end GeneralInterpolator

/-! #### Multilinear $\mathbb{Q}_1$ box interpolator on `omegaBox ι M` -/

section BoxInterpolator

/-- Regular hypercube grid node `(j ↦ (k j : ℝ) * (M / m))` in `omegaBox ι M`. -/
noncomputable def boxGridNode (ι : Type*) (M : ℝ) (m : ℕ) (k : ι → Fin (m + 1)) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ ((k j : ℕ) : ℝ) * (M / (m : ℝ)))

/-- Definitional expansion of `NumericalAnalysis.boxGridNode`. -/
theorem boxGridNode_def (ι : Type*) (M : ℝ) (m : ℕ) (k : ι → Fin (m + 1)) :
    boxGridNode ι M m k = WithLp.toLp 2 (fun j ↦ ((k j : ℕ) : ℝ) * (M / (m : ℝ))) := rfl

/-- Coordinatewise evaluation of `NumericalAnalysis.boxGridNode`. -/
@[simp, grind =]
theorem boxGridNode_apply {ι : Type*} (M : ℝ) (m : ℕ) (k : ι → Fin (m + 1)) (j : ι) :
    boxGridNode ι M m k j = ((k j : ℕ) : ℝ) * (M / (m : ℝ)) := rfl

/-- For `0 ≤ M`, every `boxGridNode ι M m k` belongs to `omegaBox ι M`. -/
theorem boxGridNode_mem_omegaBox {ι : Type*} {M : ℝ} (hM : 0 ≤ M) (m : ℕ)
    (k : ι → Fin (m + 1)) : boxGridNode ι M m k ∈ omegaBox ι M := by
  intro j; simp only [boxGridNode_apply]
  by_cases hm : m = 0
  · subst hm; simp [hM]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hkj : ((k j : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (k j).isLt)
    exact ⟨by positivity,
      (mul_le_mul_of_nonneg_right hkj (by positivity)).trans_eq (mul_div_cancel₀ M hm_pos.ne')⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear $\mathbb{Q}_1$ tensor-product hat interpolator on `omegaBox ι M`. -/
noncomputable def multilinearBoxInterp (M : ℝ) (m : ℕ)
    (W : (ι → Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k : ι → Fin (m + 1),
    gridTensorHat (M / (m : ℝ)) (fun j ↦ ((k j : ℕ) : ℤ)) x.ofLp * W k

/-- Definitional expansion of `NumericalAnalysis.multilinearBoxInterp`. -/
theorem multilinearBoxInterp_def (M : ℝ) (m : ℕ)
    (W : (ι → Fin (m + 1)) → ℝ) (x : EuclideanSpace ℝ ι) :
    multilinearBoxInterp M m W x = ∑ k : ι → Fin (m + 1),
      gridTensorHat (M / (m : ℝ)) (fun j ↦ ((k j : ℕ) : ℤ)) x.ofLp * W k := rfl

/-- Global continuity of `multilinearBoxInterp M m W` on `EuclideanSpace ℝ ι`. -/
theorem continuous_multilinearBoxInterp (M : ℝ) (m : ℕ) (W : (ι → Fin (m + 1)) → ℝ) :
    Continuous (multilinearBoxInterp M m W) := by
  unfold multilinearBoxInterp
  exact continuous_sum_finset Finset.univ _ fun k _ ↦
    ((continuous_gridTensorHat _ _).comp (PiLp.continuous_ofLp 2 _)).mul continuous_const

/-- Continuity of `multilinearBoxInterp M m W` on `omegaBox ι M`. -/
theorem continuousOn_multilinearBoxInterp (M : ℝ) (m : ℕ) (W : (ι → Fin (m + 1)) → ℝ) :
    ContinuousOn (multilinearBoxInterp M m W) (omegaBox ι M) :=
  (continuous_multilinearBoxInterp M m W).continuousOn

/-- Nodal exactness of `multilinearBoxInterp` at every grid vertex `boxGridNode ι M m k`. -/
theorem multilinearBoxInterp_boxGridNode {M : ℝ} {m : ℕ} (hM : 0 < M) (hm : 1 ≤ m)
    (W : (ι → Fin (m + 1)) → ℝ) (k : ι → Fin (m + 1)) :
    multilinearBoxInterp M m W (boxGridNode ι M m k) = W k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔx : M / (m : ℝ) ≠ 0 := div_ne_zero hM.ne' hm_pos.ne'
  have hnode : (boxGridNode ι M m k).ofLp =
      gridNode (M / (m : ℝ)) (fun j ↦ ((k j : ℕ) : ℤ)) := by
    ext j; simp [boxGridNode_def, gridNode_apply]
  rw [multilinearBoxInterp_def, hnode, Finset.sum_eq_single k]
  · rw [gridTensorHat_gridNode_self, one_mul]
  · intro k' _ hk'
    have hne : (fun j ↦ ((k' j : ℕ) : ℤ)) ≠ (fun j ↦ ((k j : ℕ) : ℤ)) := fun hEq ↦
      hk' (funext fun j ↦ Fin.ext (Int.ofNat_inj.mp (congrFun hEq j)))
    rw [gridTensorHat_gridNode_of_ne hΔx hne, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

/-- `multilinearBoxInterp M m` satisfies `IsMonotoneQuadraticInterpolatorOn` on `omegaBox ι M`
with mesh step `M / m` and error constant `Fintype.card ι`. -/
theorem isMonotoneQuadraticInterpolatorOn_multilinearBoxInterp {M : ℝ} {m : ℕ}
    (hM : 0 < M) (hm : 1 ≤ m) :
    IsMonotoneQuadraticInterpolatorOn (omegaBox ι M) (boxGridNode ι M m)
      (M / (m : ℝ)) (Fintype.card ι : ℝ) (multilinearBoxInterp M m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔx : 0 < M / (m : ℝ) := div_pos hM hm_pos
  let toInt : (ι → Fin (m + 1)) ↪ (ι → ℤ) :=
    ⟨fun k j ↦ ((k j : ℕ) : ℤ), fun _ _ h ↦
      funext fun j ↦ Fin.ext (Int.ofNat_inj.mp (congrFun h j))⟩
  have hcard_sq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [← hcard_sq]
  refine isMonotoneQuadraticInterpolatorOn_of_barycentric (Δx := M / (m : ℝ))
    (boxGridNode_mem_omegaBox hM.le m) (fun _ ↦ Finset.univ)
    (fun z k ↦ gridTensorHat (M / (m : ℝ)) (toInt k) z.ofLp) fun z hz ↦ ?_
  have hsupp_fin : ∀ {w : ι → ℤ}, gridTensorHat (M / (m : ℝ)) w z.ofLp ≠ 0 →
      ∀ j, 0 ≤ w j ∧ w j ≤ (m : ℤ) := fun {w} hne j ↦ by
    have hpos := lt_of_le_of_ne (gridTensorHat_nonneg _ w z.ofLp) (Ne.symm hne)
    have hj := (gridTensorHat_pos_iff hΔx w z.ofLp).mp hpos j
    have hdiv_le : z j / (M / (m : ℝ)) ≤ (m : ℝ) :=
      (div_le_iff₀ hΔx).mpr <| (hz j).2.trans_eq (mul_div_cancel₀ M hm_pos.ne').symm
    have hdiv_nonneg : 0 ≤ z j / (M / (m : ℝ)) := div_nonneg (hz j).1 hΔx.le
    have habs : |z j / (M / (m : ℝ)) - (w j : ℝ)| < 1 := by
      have h1 : |(z j - (w j : ℝ) * (M / (m : ℝ))) / (M / (m : ℝ))| < 1 := by
        rw [abs_div, abs_of_pos hΔx, div_lt_one hΔx]; exact hj
      rwa [sub_div, mul_div_cancel_right₀ _ hΔx.ne'] at h1
    rw [abs_lt] at habs
    have hgt' : (-1 : ℤ) < w j := by exact_mod_cast (show (-1 : ℝ) < (w j : ℝ) by linarith)
    have hlt' : w j < (m : ℤ) + 1 := by
      exact_mod_cast (show (w j : ℝ) < ((m : ℤ) : ℝ) + 1 by push_cast; linarith)
    omega
  let S : Finset (ι → ℤ) := Finset.univ.map toInt ∪ activeGridCell (M / (m : ℝ)) z.ofLp
  have hvanish : ∀ w ∈ S, w ∉ Finset.univ.map toInt →
      gridTensorHat (M / (m : ℝ)) w z.ofLp = 0 := fun w _ hw_not ↦ by
    by_contra hne; apply hw_not; rw [Finset.mem_map]
    refine ⟨fun j ↦ ⟨(w j).toNat, by have hb := hsupp_fin hne j; omega⟩, Finset.mem_univ _,
      funext fun j ↦ Int.toNat_of_nonneg (hsupp_fin hne j).1⟩
  have hsum1 : ∑ k : ι → Fin (m + 1), gridTensorHat (M / (m : ℝ)) (toInt k) z.ofLp = 1 :=
    (Finset.sum_map Finset.univ toInt (fun w ↦ gridTensorHat (M / (m : ℝ)) w z.ofLp)).symm.trans <|
      (Finset.sum_subset Finset.subset_union_left hvanish).trans
        (sum_gridTensorHat_of_subset hΔx Finset.subset_union_right)
  have hrep : ∑ k : ι → Fin (m + 1),
      gridTensorHat (M / (m : ℝ)) (toInt k) z.ofLp • boxGridNode ι M m k = z := by
    ext j; rw [euc_sum_smul_apply]; simp only [boxGridNode_apply]
    calc ∑ k : ι → Fin (m + 1),
          gridTensorHat (M / (m : ℝ)) (toInt k) z.ofLp * (((k j : ℕ) : ℝ) * (M / (m : ℝ)))
        = ∑ w ∈ Finset.univ.map toInt,
            gridTensorHat (M / (m : ℝ)) w z.ofLp * ((w j : ℝ) * (M / (m : ℝ))) :=
          (Finset.sum_map Finset.univ toInt
            (fun w ↦ gridTensorHat (M / (m : ℝ)) w z.ofLp * ((w j : ℝ) * (M / (m : ℝ))))).symm
      _ = ∑ w ∈ S, gridTensorHat (M / (m : ℝ)) w z.ofLp * ((w j : ℝ) * (M / (m : ℝ))) :=
          Finset.sum_subset Finset.subset_union_left fun w hw hw_not ↦ by
            rw [hvanish w hw hw_not, zero_mul]
      _ = ∑ w ∈ activeGridCell (M / (m : ℝ)) z.ofLp,
            gridTensorHat (M / (m : ℝ)) w z.ofLp * ((w j : ℝ) * (M / (m : ℝ))) :=
          (Finset.sum_subset Finset.subset_union_right fun w _ hw_not ↦ by
            rw [gridTensorHat_eq_zero_of_not_mem_activeGridCell hΔx hw_not, zero_mul]).symm
      _ = z j := sum_activeGridCell_gridTensorHat_mul_coord hΔx z.ofLp j
  refine ⟨fun k _ ↦ gridTensorHat_nonneg _ _ _, hsum1, hrep, fun k _ hne ↦ ?_⟩
  have hpos := lt_of_le_of_ne (gridTensorHat_nonneg _ (toInt k) z.ofLp) (Ne.symm hne)
  have hsq : ‖boxGridNode ι M m k - z‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ι : ℝ) * (M / (m : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hcard_sq]
    calc ∑ j : ι, ‖(boxGridNode ι M m k - z) j‖ ^ 2
        ≤ ∑ _j : ι, (M / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hj := (gridTensorHat_pos_iff hΔx (toInt k) z.ofLp).mp hpos j
          change |z j - ((k j : ℕ) : ℝ) * (M / (m : ℝ))| < M / (m : ℝ) at hj
          rw [Real.norm_eq_abs, PiLp.sub_apply, boxGridNode_apply, abs_sub_comm]
          nlinarith [hj, abs_nonneg (z j - ((k j : ℕ) : ℝ) * (M / (m : ℝ)))]
      _ = (Fintype.card ι : ℝ) * (M / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg (boxGridNode ι M m k - z),
    show 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * (M / (m : ℝ)) by positivity]

end BoxInterpolator

/-! #### Kuhn simplicial $\mathbb{P}_1$ interpolator on `subsimplex ι M` -/

section KuhnSimplexInterpolator

/-- Simplicial grid multi-indices `{k : ι → Fin (m + 1) // ∑ j, (k j : ℕ) ≤ m}` tiling
`subsimplex ι M` with every vertex inside `subsimplex ι M`. -/
abbrev SimplexGridIndex (ι : Type*) [Fintype ι] (m : ℕ) : Type _ :=
  {k : ι → Fin (m + 1) // ∑ j, (k j : ℕ) ≤ m}

/-- Simplicial lattice vertex `(j ↦ (k.1 j : ℝ) * (M / m))` in `subsimplex ι M`. -/
noncomputable def simplexGridNode (ι : Type*) [Fintype ι] (M : ℝ) (m : ℕ)
    (k : SimplexGridIndex ι m) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ ((k.1 j : ℕ) : ℝ) * (M / (m : ℝ)))

/-- Definitional expansion of `NumericalAnalysis.simplexGridNode`. -/
theorem simplexGridNode_def (ι : Type*) [Fintype ι] (M : ℝ) (m : ℕ)
    (k : SimplexGridIndex ι m) :
    simplexGridNode ι M m k = WithLp.toLp 2 (fun j ↦ ((k.1 j : ℕ) : ℝ) * (M / (m : ℝ))) := rfl

/-- Coordinatewise evaluation of `NumericalAnalysis.simplexGridNode`. -/
@[simp, grind =]
theorem simplexGridNode_apply {ι : Type*} [Fintype ι] (M : ℝ) (m : ℕ)
    (k : SimplexGridIndex ι m) (j : ι) :
    simplexGridNode ι M m k j = ((k.1 j : ℕ) : ℝ) * (M / (m : ℝ)) := rfl

/-- For `0 ≤ M`, every vertex `simplexGridNode ι M m k` belongs to `subsimplex ι M`. -/
theorem simplexGridNode_mem_subsimplex {ι : Type*} [Fintype ι] {M : ℝ} (hM : 0 ≤ M) (m : ℕ)
    (k : SimplexGridIndex ι m) : simplexGridNode ι M m k ∈ subsimplex ι M := by
  rw [mem_subsimplex_iff]
  by_cases hm : m = 0
  · subst hm; simp [hM]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    refine ⟨fun i ↦ by simp only [simplexGridNode_apply]; positivity, ?_⟩
    simp_rw [simplexGridNode_apply, ← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast k.2) (by positivity)).trans_eq
      (mul_div_cancel₀ M hm_pos.ne')

private def finPrefSum {d : ℕ} {G : Type*} [AddCommGroup G] (f : Fin d → G)
    (t : Fin (d + 1)) : G :=
  ∑ q ∈ Finset.univ.filter (fun q : Fin d ↦ (q : ℕ) < (t : ℕ)), f q

private lemma finPrefSum_succ_sub {d : ℕ} {G : Type*} [AddCommGroup G] (f : Fin d → G)
    (r : Fin d) : finPrefSum f r.succ - finPrefSum f r.castSucc = f r := by
  have hset : Finset.univ.filter (fun q : Fin d ↦ (q : ℕ) < (r.succ : ℕ)) =
      insert r (Finset.univ.filter (fun q : Fin d ↦ (q : ℕ) < (r.castSucc : ℕ))) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  have hnot : r ∉ Finset.univ.filter (fun q : Fin d ↦ (q : ℕ) < (r.castSucc : ℕ)) := by
    simp [Fin.val_castSucc]
  simp only [finPrefSum, hset, Finset.sum_insert hnot, add_sub_cancel_right]

private lemma finPrefSum_tele {d : ℕ} {G : Type*} [AddCommGroup G] (Z : Fin (d + 1) → G)
    (hZ0 : Z 0 = 0) (t : Fin (d + 1)) :
    finPrefSum (fun r : Fin d ↦ Z r.succ - Z r.castSucc) t = Z t := by
  rcases t with ⟨tv, htv⟩
  induction tv with
  | zero => simpa [finPrefSum] using hZ0.symm
  | succ p ih =>
    have hstep := finPrefSum_succ_sub (fun r : Fin d ↦ Z r.succ - Z r.castSucc) ⟨p, by omega⟩
    have h1 : (⟨p, by omega⟩ : Fin d).succ = ⟨p + 1, htv⟩ := rfl
    have h2 : (⟨p, by omega⟩ : Fin d).castSucc = ⟨p, by omega⟩ := rfl
    rw [h1, h2] at hstep
    exact (eq_add_of_sub_eq hstep).trans (by rw [ih (by omega)]; abel)

/-- Kuhn–Freudenthal simplicial $\mathbb{P}_1$ barycentric weight associated with vertex `k` at
`x`, defined via cumulative-sum threshold interval overlap on `[0, 1]`. -/
noncomputable def simplexGridWeight {ι : Type*} [Fintype ι] (M : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ ι) (k : SimplexGridIndex ι m) : ℝ :=
  let e := Fintype.equivFin ι
  let Δx := M / (m : ℝ)
  let c : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
      x (e.symm q) / Δx
  let p : Fin (Fintype.card ι + 1) → ℤ := fun t ↦
    ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
      ((k.1 (e.symm q) : ℕ) : ℤ)
  let α := Finset.univ.sup' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
    c t - (p t : ℝ)
  let β := Finset.univ.inf' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
    c t + 1 - (p t : ℝ)
  max 0 (β - α)

/-- Definitional expansion of `NumericalAnalysis.simplexGridWeight`. -/
theorem simplexGridWeight_def {ι : Type*} [Fintype ι] (M : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ ι) (k : SimplexGridIndex ι m) :
    simplexGridWeight M m x k =
      let e := Fintype.equivFin ι
      let Δx := M / (m : ℝ)
      let c : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
        ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
          x (e.symm q) / Δx
      let p : Fin (Fintype.card ι + 1) → ℤ := fun t ↦
        ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
          ((k.1 (e.symm q) : ℕ) : ℤ)
      let α := Finset.univ.sup' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
        c t - (p t : ℝ)
      let β := Finset.univ.inf' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
        c t + 1 - (p t : ℝ)
      max 0 (β - α) := rfl

/-- Nonnegativity of `NumericalAnalysis.simplexGridWeight`. -/
theorem simplexGridWeight_nonneg {ι : Type*} [Fintype ι] (M : ℝ) (m : ℕ)
    (x : EuclideanSpace ℝ ι) (k : SimplexGridIndex ι m) :
    0 ≤ simplexGridWeight M m x k := le_max_left 0 _

/-- Coordinatewise support bound: any active Kuhn–Freudenthal simplex vertex
`k : SimplexGridIndex ι m` (`simplexGridWeight M m x k ≠ 0`) satisfies
`|((k.1 j : ℕ) : ℝ) - x j / (M / m)| < 1` at every coordinate `j : ι`. -/
theorem abs_sub_div_lt_one_of_simplexGridWeight_ne_zero {ι : Type*} [Fintype ι]
    {M : ℝ} {m : ℕ} {x : EuclideanSpace ℝ ι} {k : SimplexGridIndex ι m}
    (hk : simplexGridWeight M m x k ≠ 0) (j : ι) :
    |((k.1 j : ℕ) : ℝ) - x j / (M / (m : ℝ))| < 1 := by
  let e := Fintype.equivFin ι
  let Δx := M / (m : ℝ)
  let c : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
    finPrefSum (fun q ↦ x (e.symm q) / Δx) t
  let p : Fin (Fintype.card ι + 1) → ℤ := fun t ↦
    finPrefSum (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ)) t
  let α := Finset.univ.sup' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
    c t - (p t : ℝ)
  let β := Finset.univ.inf' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
    c t + 1 - (p t : ℝ)
  have hlt : α < β := by
    by_contra hge
    push Not at hge
    exact hk (max_eq_left (sub_nonpos.mpr hge))
  have hc_sub : x j / Δx = c (e j).succ - c (e j).castSucc := by
    have h := finPrefSum_succ_sub (fun q ↦ x (e.symm q) / Δx) (e j)
    rw [e.symm_apply_apply] at h
    exact h.symm
  have hk_sub : ((k.1 j : ℕ) : ℝ) = (p (e j).succ : ℝ) - (p (e j).castSucc : ℝ) := by
    have h := finPrefSum_succ_sub (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ)) (e j)
    rw [e.symm_apply_apply] at h
    exact_mod_cast h.symm
  have hα_succ : c (e j).succ - (p (e j).succ : ℝ) ≤ α :=
    Finset.le_sup' (fun t : Fin (Fintype.card ι + 1) ↦ c t - (p t : ℝ)) (Finset.mem_univ _)
  have hα_cast : c (e j).castSucc - (p (e j).castSucc : ℝ) ≤ α :=
    Finset.le_sup' (fun t : Fin (Fintype.card ι + 1) ↦ c t - (p t : ℝ)) (Finset.mem_univ _)
  have hβ_succ : β ≤ c (e j).succ + 1 - (p (e j).succ : ℝ) :=
    Finset.inf'_le (fun t : Fin (Fintype.card ι + 1) ↦ c t + 1 - (p t : ℝ)) (Finset.mem_univ _)
  have hβ_cast : β ≤ c (e j).castSucc + 1 - (p (e j).castSucc : ℝ) :=
    Finset.inf'_le (fun t : Fin (Fintype.card ι + 1) ↦ c t + 1 - (p t : ℝ)) (Finset.mem_univ _)
  rw [hk_sub, ← show Δx = M / (m : ℝ) from rfl, hc_sub, abs_lt]
  exact ⟨by linarith, by linarith⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Concrete multidimensional Kuhn–Freudenthal simplicial $\mathbb{P}_1$ interpolator on
`subsimplex ι M` over `SimplexGridIndex ι m`. -/
noncomputable def kuhnSimplexInterp (M : ℝ) (m : ℕ)
    (W : SimplexGridIndex ι m → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ k : SimplexGridIndex ι m, simplexGridWeight M m x k * W k

/-- Definitional expansion of `NumericalAnalysis.kuhnSimplexInterp`. -/
theorem kuhnSimplexInterp_def (M : ℝ) (m : ℕ)
    (W : SimplexGridIndex ι m → ℝ) (x : EuclideanSpace ℝ ι) :
    kuhnSimplexInterp M m W x =
      ∑ k : SimplexGridIndex ι m, simplexGridWeight M m x k * W k := rfl

/-- Global continuity of `kuhnSimplexInterp M m W` on `EuclideanSpace ℝ ι`. -/
theorem continuous_kuhnSimplexInterp (M : ℝ) (m : ℕ) (W : SimplexGridIndex ι m → ℝ) :
    Continuous (kuhnSimplexInterp M m W) := by
  unfold kuhnSimplexInterp
  refine continuous_sum_finset Finset.univ _ fun k _ ↦ ?_
  unfold simplexGridWeight
  let e := Fintype.equivFin ι
  let p : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
    ((finPrefSum (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ)) t : ℤ) : ℝ)
  have hc : ∀ t : Fin (Fintype.card ι + 1),
      Continuous (fun x : EuclideanSpace ℝ ι ↦
        finPrefSum (fun q ↦ x (e.symm q) / (M / (m : ℝ))) t) := fun t ↦
    continuous_sum_finset _ _ fun q _ ↦
      (PiLp.continuous_apply 2 _ (e.symm q)).div_const _
  have hα : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Finset.univ.sup' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
        finPrefSum (fun q ↦ x (e.symm q) / (M / (m : ℝ))) t - p t) :=
    Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
      fun t _ ↦ (hc t).sub continuous_const
  have hβ : Continuous (fun x : EuclideanSpace ℝ ι ↦
      Finset.univ.inf' Finset.univ_nonempty fun t : Fin (Fintype.card ι + 1) ↦
        finPrefSum (fun q ↦ x (e.symm q) / (M / (m : ℝ))) t + 1 - p t) :=
    Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
      fun t _ ↦ ((hc t).add continuous_const).sub continuous_const
  exact (continuous_const.max (hβ.sub hα)).mul continuous_const

/-- Continuity of `kuhnSimplexInterp M m W` on `subsimplex ι M`. -/
theorem continuousOn_kuhnSimplexInterp (M : ℝ) (m : ℕ) (W : SimplexGridIndex ι m → ℝ) :
    ContinuousOn (kuhnSimplexInterp M m W) (subsimplex ι M) :=
  (continuous_kuhnSimplexInterp M m W).continuousOn

/-- Nodal exactness of `kuhnSimplexInterp` at every vertex `simplexGridNode ι M m k`. -/
theorem kuhnSimplexInterp_simplexGridNode {M : ℝ} {m : ℕ}
    (hM : 0 < M) (hm : 1 ≤ m) (W : SimplexGridIndex ι m → ℝ) (k : SimplexGridIndex ι m) :
    kuhnSimplexInterp M m W (simplexGridNode ι M m k) = W k := by
  rw [kuhnSimplexInterp_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔx : (M / (m : ℝ)) ≠ 0 := div_ne_zero hM.ne' hm_pos.ne'
  let e := Fintype.equivFin ι
  let p : SimplexGridIndex ι m → Fin (Fintype.card ι + 1) → ℤ :=
    fun k' ↦ finPrefSum (fun q ↦ ((k'.1 (e.symm q) : ℕ) : ℤ))
  have hc : ∀ t, finPrefSum (fun q ↦ simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ))) t =
      (p k t : ℝ) := fun t ↦ by
    change ∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
        simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ)) =
      ((∑ q ∈ Finset.univ.filter (fun q : Fin (Fintype.card ι) ↦ (q : ℕ) < (t : ℕ)),
        ((k.1 (e.symm q) : ℕ) : ℤ) : ℤ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun q _ ↦ by rw [simplexGridNode_apply, mul_div_cancel_right₀ _ hΔx]
  rw [Finset.sum_eq_single k]
  · let fα : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
      finPrefSum (fun q ↦ simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ))) t - (p k t : ℝ)
    let fβ : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
      finPrefSum (fun q ↦ simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ))) t + 1 - (p k t : ℝ)
    have hα : Finset.univ.sup' Finset.univ_nonempty fα = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun t _ ↦ by change _ - _ ≤ 0; rw [hc t, sub_self])
        (by have h0 := Finset.le_sup' fα (Finset.mem_univ 0); change _ - _ ≤ _ at h0
            rwa [hc 0, sub_self] at h0)
    have hβ : Finset.univ.inf' Finset.univ_nonempty fβ = 1 :=
      le_antisymm (by have h0 := Finset.inf'_le fβ (Finset.mem_univ 0); change _ ≤ _ + 1 - _ at h0
                      rw [hc 0] at h0; linarith)
        (Finset.le_inf' _ _ fun t _ ↦ by change 1 ≤ _ + 1 - _; rw [hc t]; linarith)
    change max 0 (Finset.univ.inf' Finset.univ_nonempty fβ -
      Finset.univ.sup' Finset.univ_nonempty fα) * W k = W k
    rw [hα, hβ]; norm_num
  · intro k' _ hk'
    have ⟨t, ht⟩ : ∃ t, p k' t ≠ p k t := by
      by_contra hall; push Not at hall; apply hk'; apply Subtype.ext; ext j
      have h1 := finPrefSum_succ_sub (fun q ↦ ((k'.1 (e.symm q) : ℕ) : ℤ)) (e j)
      have h2 := finPrefSum_succ_sub (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ)) (e j)
      change p k' (e j).succ - p k' (e j).castSucc = _ at h1
      change p k (e j).succ - p k (e j).castSucc = _ at h2
      rw [hall _, hall _] at h1
      exact Int.ofNat_inj.mp (by rw [← e.symm_apply_apply j]; linarith)
    let fα : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
      finPrefSum (fun q ↦ simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ))) t - (p k' t : ℝ)
    let fβ : Fin (Fintype.card ι + 1) → ℝ := fun t ↦
      finPrefSum (fun q ↦ simplexGridNode ι M m k (e.symm q) / (M / (m : ℝ))) t + 1 - (p k' t : ℝ)
    have hw0 : max 0 (Finset.univ.inf' Finset.univ_nonempty fβ -
        Finset.univ.sup' Finset.univ_nonempty fα) = 0 := by
      rw [max_eq_left_iff]
      have hpk0 : p k 0 = 0 := by simp [p, finPrefSum]
      have hpk'0 : p k' 0 = 0 := by simp [p, finPrefSum]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · have hle1 : (p k' t : ℝ) + 1 ≤ (p k t : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        have h1 := Finset.le_sup' fα (Finset.mem_univ t)
        have h2 := Finset.inf'_le fβ (Finset.mem_univ 0)
        change _ - _ ≤ _ at h1; change _ ≤ _ + 1 - _ at h2
        rw [hc t] at h1; rw [hc 0, hpk0, hpk'0] at h2; push_cast at h2; linarith
      · have hge1 : (p k t : ℝ) + 1 ≤ (p k' t : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        have h1 := Finset.le_sup' fα (Finset.mem_univ 0)
        have h2 := Finset.inf'_le fβ (Finset.mem_univ t)
        change _ - _ ≤ _ at h1; change _ ≤ _ + 1 - _ at h2
        rw [hc 0, hpk0, hpk'0] at h1; rw [hc t] at h2; push_cast at h1; linarith
    change max 0 (Finset.univ.inf' Finset.univ_nonempty fβ -
      Finset.univ.sup' Finset.univ_nonempty fα) * W k' = 0
    rw [hw0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ k) hnot

private lemma integral_indicator_Ioc_sub {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (c : ℝ) :
    (∫ v in Set.Ioc (0 : ℝ) 1, (Set.Ioc a b).indicator (fun _ ↦ c) v) = max 0 (b - a) * c := by
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply measurableSet_Ioc]
  have hsub : Set.Ioc a b ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc a b :=
    Set.inter_eq_left.mpr fun v hv ↦ ⟨lt_of_le_of_lt ha hv.1, hv.2.trans hb⟩
  rw [hsub, Real.volume_Ioc, ENNReal.toReal_ofReal', smul_eq_mul, max_comm]

private lemma integral_floor_add_one_sub (s : ℝ) :
    (∫ v in Set.Ioc (0 : ℝ) 1, (⌊s + (1 - v)⌋ : ℝ)) = s := by
  let b : ℤ := ⌊s⌋
  let τ : ℝ := s - (b : ℝ)
  have hτ0 : 0 ≤ τ := sub_nonneg.mpr (Int.floor_le s)
  have hτ1 : τ ≤ 1 := by linarith [Int.lt_floor_add_one s]
  have heq : Set.EqOn (fun v ↦ (⌊s + (1 - v)⌋ : ℝ))
      (fun v ↦ (b : ℝ) + (Set.Ioc 0 τ).indicator (fun _ ↦ (1 : ℝ)) v) (Set.Ioc 0 1) := by
    intro v hv; dsimp only
    by_cases hvt : v ≤ τ
    · have hfl : ⌊s + (1 - v)⌋ = b + 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith, by push_cast; linarith [hv.1, Int.lt_floor_add_one s]⟩
      rw [hfl, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hvt⟩)]; push_cast; ring
    · push Not at hvt
      have hfl : ⌊s + (1 - v)⌋ = b := Int.floor_eq_iff.mpr
        ⟨by linarith [hv.2, Int.floor_le s], by linarith⟩
      rw [hfl, Set.indicator_of_notMem (fun hm ↦ by linarith [hm.2]), add_zero]
  have hfin : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
    MeasureTheory.integral_add (MeasureTheory.integrableOn_const (hs := hfin))
      ((MeasureTheory.integrableOn_const (hs := hfin)).indicator measurableSet_Ioc),
    integral_indicator_Ioc_sub le_rfl hτ1 1, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, max_eq_right (by linarith)]
  dsimp [τ]; ring

/-- `kuhnSimplexInterp M m` satisfies `IsMonotoneQuadraticInterpolatorOn` on `subsimplex ι M`
with mesh step `M / m` and error constant `Fintype.card ι`. -/
theorem isMonotoneQuadraticInterpolatorOn_kuhnSimplexInterp {M : ℝ} {m : ℕ}
    (hM : 0 < M) (hm : 1 ≤ m) :
    IsMonotoneQuadraticInterpolatorOn (subsimplex ι M) (simplexGridNode ι M m)
      (M / (m : ℝ)) (Fintype.card ι : ℝ) (kuhnSimplexInterp M m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔx : 0 < M / (m : ℝ) := div_pos hM hm_pos
  have hcard_sq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [← hcard_sq]
  refine isMonotoneQuadraticInterpolatorOn_of_barycentric (Δx := M / (m : ℝ))
    (simplexGridNode_mem_subsimplex hM.le m) (fun _ ↦ Finset.univ)
    (simplexGridWeight M m) fun z hz ↦ ?_
  let e := Fintype.equivFin ι
  let c : Fin (Fintype.card ι + 1) → ℝ := finPrefSum (fun q ↦ z (e.symm q) / (M / (m : ℝ)))
  let p : SimplexGridIndex ι m → Fin (Fintype.card ι + 1) → ℤ :=
    fun k ↦ finPrefSum (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ))
  let α : SimplexGridIndex ι m → ℝ := fun k ↦
    Finset.univ.sup' Finset.univ_nonempty fun t ↦ c t - (p k t : ℝ)
  let β : SimplexGridIndex ι m → ℝ := fun k ↦
    Finset.univ.inf' Finset.univ_nonempty fun t ↦ c t + 1 - (p k t : ℝ)
  have hw_eq : ∀ k, simplexGridWeight M m z k = max 0 (β k - α k) := fun _ ↦ rfl
  have hc0 : c 0 = 0 := by simp [c, finPrefSum]
  have hp0 : ∀ k, p k 0 = 0 := fun _ ↦ by simp [p, finPrefSum]
  have hα0 : ∀ k, 0 ≤ α k := fun k ↦ by
    simpa [hc0, hp0] using Finset.le_sup' (fun t ↦ c t - (p k t : ℝ)) (Finset.mem_univ 0)
  have hβ1 : ∀ k, β k ≤ 1 := fun k ↦ by
    simpa [hc0, hp0] using Finset.inf'_le (fun t ↦ c t + 1 - (p k t : ℝ)) (Finset.mem_univ 0)
  have hc_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → c t₁ ≤ c t₂ := fun {t₁ t₂} hle ↦
    Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ q, lt_of_lt_of_le (Finset.mem_filter.mp hq).2 hle⟩)
      fun q _ _ ↦ div_nonneg (hz.1 _) hΔx.le
  have hc_last : c (Fin.last _) ≤ (m : ℝ) := by
    rw [show c (Fin.last _) = ∑ q : Fin (Fintype.card ι), z (e.symm q) / (M / (m : ℝ)) by
      simp [c, finPrefSum], ← Finset.sum_div, e.symm.sum_comp (fun j ↦ z j)]
    exact (div_le_div_of_nonneg_right hz.2 hΔx.le).trans_eq (div_div_cancel₀ hM.ne')
  have hidx : ∀ {v : ℝ}, v ∈ Set.Ioc (0 : ℝ) 1 →
      ∃ k : SimplexGridIndex ι m, ∀ t, p k t = ⌊c t + (1 - v)⌋ := fun {v} hv ↦ by
    let Z : Fin (Fintype.card ι + 1) → ℤ := fun t ↦ ⌊c t + (1 - v)⌋
    have hZ0 : Z 0 = 0 := by
      dsimp [Z]; rw [hc0, zero_add]
      exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hv.2], by push_cast; linarith [hv.1]⟩
    have hZ_last : Z (Fin.last _) ≤ (m : ℤ) := by
      have hlt : c (Fin.last _) + (1 - v) < ((m : ℤ) : ℝ) + 1 := by
        push_cast; linarith [hv.1, hc_last]
      by_contra hge; push Not at hge
      have hge' : ((m : ℤ) + 1 : ℝ) ≤ (Z (Fin.last _) : ℝ) := by exact_mod_cast hge
      linarith [Int.floor_le (c (Fin.last _) + (1 - v))]
    let dZ : Fin (Fintype.card ι) → ℤ := fun r ↦ Z r.succ - Z r.castSucc
    have hdZ0 : ∀ r, 0 ≤ dZ r := fun r ↦ sub_nonneg.mpr <| Int.floor_mono <| by
      linarith [hc_mono (show r.castSucc ≤ r.succ by rw [Fin.le_def]; simp)]
    have hsum_le : ∑ j : ι, (dZ (e j)).toNat ≤ m := by
      have hcast : ((∑ j : ι, (dZ (e j)).toNat : ℕ) : ℤ) ≤ (m : ℤ) := by
        push_cast
        have h1 : (∑ j : ι, ((dZ (e j)).toNat : ℤ)) = ∑ j : ι, dZ (e j) :=
          Finset.sum_congr rfl fun j _ ↦ Int.toNat_of_nonneg (hdZ0 (e j))
        have hlast : finPrefSum dZ (Fin.last _) = ∑ q, dZ q := by simp [finPrefSum]
        rw [h1, e.sum_comp dZ, ← hlast, finPrefSum_tele Z hZ0]; exact hZ_last
      exact_mod_cast hcast
    refine ⟨⟨fun j ↦ ⟨(dZ (e j)).toNat, Nat.lt_succ_of_le <|
      (Finset.single_le_sum (f := fun i : ι ↦ (dZ (e i)).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hsum_le⟩, hsum_le⟩, fun t ↦ ?_⟩
    have hterm : (fun q ↦ (((dZ (e (e.symm q))).toNat : ℕ) : ℤ)) = dZ :=
      funext fun q ↦ by rw [e.apply_symm_apply, Int.toNat_of_nonneg (hdZ0 q)]
    change finPrefSum (fun q ↦ (((dZ (e (e.symm q))).toNat : ℕ) : ℤ)) t = Z t
    rw [hterm]; exact finPrefSum_tele Z hZ0 t
  have hp_inj : Function.Injective p := fun k₁ k₂ hEq ↦ by
    apply Subtype.ext; ext j
    have h1 := finPrefSum_succ_sub (fun q ↦ ((k₁.1 (e.symm q) : ℕ) : ℤ)) (e j)
    have h2 := finPrefSum_succ_sub (fun q ↦ ((k₂.1 (e.symm q) : ℕ) : ℤ)) (e j)
    change p k₁ (e j).succ - p k₁ (e j).castSucc = _ at h1
    change p k₂ (e j).succ - p k₂ (e j).castSucc = _ at h2
    rw [hEq] at h1
    exact Int.ofNat_inj.mp (by rw [← e.symm_apply_apply j]; linarith)
  have hmem_iff : ∀ {v : ℝ}, v ∈ Set.Ioc (0 : ℝ) 1 → ∀ k : SimplexGridIndex ι m,
      v ∈ Set.Ioc (α k) (β k) ↔ ∀ t, p k t = ⌊c t + (1 - v)⌋ := fun {v} _ k ↦ by
    rw [Set.mem_Ioc]
    simp only [α, β, Finset.sup'_lt_iff, Finset.le_inf'_iff, Finset.mem_univ, forall_true_left,
      ← forall_and]
    refine forall_congr' fun t ↦ ?_
    rw [eq_comm, Int.floor_eq_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hweight_int : ∀ (g : SimplexGridIndex ι m → ℝ) (h : ℝ → ℝ),
      (∀ v ∈ Set.Ioc (0 : ℝ) 1, ∀ k, (∀ t, p k t = ⌊c t + (1 - v)⌋) → g k = h v) →
      (∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k * g k) =
        ∫ v in Set.Ioc (0 : ℝ) 1, h v := fun g h hgh ↦ by
    have hfin : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hint : ∀ k ∈ (Finset.univ : Finset (SimplexGridIndex ι m)),
        IntervalIntegrable ((Set.Ioc (α k) (β k)).indicator (fun _ ↦ g k))
          MeasureTheory.volume 0 1 := fun k _ ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        ((MeasureTheory.integrableOn_const (hs := hfin)).indicator measurableSet_Ioc)
    calc ∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k * g k
        = ∑ k : SimplexGridIndex ι m,
            ∫ v in (0 : ℝ)..1, (Set.Ioc (α k) (β k)).indicator (fun _ ↦ g k) v :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [hw_eq k, intervalIntegral.integral_of_le zero_le_one,
              integral_indicator_Ioc_sub (hα0 k) (hβ1 k)]
      _ = ∫ v in (0 : ℝ)..1,
            ∑ k : SimplexGridIndex ι m, (Set.Ioc (α k) (β k)).indicator (fun _ ↦ g k) v :=
          (intervalIntegral.integral_finsetSum hint).symm
      _ = ∫ v in Set.Ioc (0 : ℝ) 1, h v := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
          obtain ⟨k₀, hk₀⟩ := hidx hv
          rw [Finset.sum_eq_single k₀]
          · rw [Set.indicator_of_mem ((hmem_iff hv k₀).mpr hk₀), hgh v hv k₀ hk₀]
          · intro k _ hk; exact Set.indicator_of_notMem
              (fun hmk ↦ hk (hp_inj (funext fun t ↦
                ((hmem_iff hv k).mp hmk t).trans (hk₀ t).symm))) _
          · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
  have hsum1 : ∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k = 1 := by
    simpa [← intervalIntegral.integral_of_le zero_le_one] using
      hweight_int (fun _ ↦ 1) (fun _ ↦ 1) (fun _ _ _ _ ↦ rfl)
  have hpref_rep : ∀ t : Fin (Fintype.card ι + 1),
      (∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k * (p k t : ℝ)) = c t := fun t ↦
    (hweight_int (fun k ↦ (p k t : ℝ)) (fun v ↦ (⌊c t + (1 - v)⌋ : ℝ))
      fun _ _ k hk ↦ by rw [hk t]).trans (integral_floor_add_one_sub (c t))
  have hk_diff : ∀ (k : SimplexGridIndex ι m) (j : ι),
      ((k.1 j : ℕ) : ℝ) = (p k (e j).succ : ℝ) - (p k (e j).castSucc : ℝ) := fun k j ↦ by
    have h := finPrefSum_succ_sub (fun q ↦ ((k.1 (e.symm q) : ℕ) : ℤ)) (e j)
    rw [e.symm_apply_apply] at h; exact_mod_cast h.symm
  have hz_diff : ∀ j : ι, z j / (M / (m : ℝ)) = c (e j).succ - c (e j).castSucc := fun j ↦ by
    have h := finPrefSum_succ_sub (fun q ↦ z (e.symm q) / (M / (m : ℝ))) (e j)
    rw [e.symm_apply_apply] at h; exact h.symm
  have hrep : ∑ k : SimplexGridIndex ι m,
      simplexGridWeight M m z k • simplexGridNode ι M m k = z := by
    ext j; rw [euc_sum_smul_apply]; simp only [simplexGridNode_apply]
    calc ∑ k : SimplexGridIndex ι m,
          simplexGridWeight M m z k * (((k.1 j : ℕ) : ℝ) * (M / (m : ℝ)))
        = ((∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k * (p k (e j).succ : ℝ)) -
            (∑ k : SimplexGridIndex ι m, simplexGridWeight M m z k * (p k (e j).castSucc : ℝ))) *
            (M / (m : ℝ)) := by
          simp_rw [hk_diff, ← Finset.sum_sub_distrib, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (z j / (M / (m : ℝ))) * (M / (m : ℝ)) := by rw [hpref_rep, hpref_rep, hz_diff]
      _ = z j := div_mul_cancel₀ _ hΔx.ne'
  refine ⟨fun k _ ↦ by rw [hw_eq]; exact le_max_left _ _, hsum1, hrep, fun k _ hne ↦ ?_⟩
  have hpos : 0 < max 0 (β k - α k) :=
    lt_of_le_of_ne (le_max_left _ _) (Ne.symm (by rwa [← hw_eq k]))
  have hlt : α k < β k := by
    by_contra hge; push Not at hge; rw [max_eq_left (by linarith)] at hpos; linarith
  let v := (α k + β k) / 2
  have hv_mem : v ∈ Set.Ioc (α k) (β k) := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hv01 : v ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt (hα0 k) hv_mem.1, hv_mem.2.trans (hβ1 k)⟩
  have hp_fl := (hmem_iff hv01 k).mp hv_mem
  have hsq : ‖simplexGridNode ι M m k - z‖ ^ 2 ≤
      (Real.sqrt (Fintype.card ι : ℝ) * (M / (m : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, hcard_sq]
    calc ∑ j : ι, ‖(simplexGridNode ι M m k - z) j‖ ^ 2
        ≤ ∑ _j : ι, (M / (m : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hin : ∀ t, v - 1 ≤ c t - (p k t : ℝ) ∧ c t - (p k t : ℝ) < v := fun t ↦ by
            have h1 := Int.floor_le (c t + (1 - v))
            have h2 := Int.lt_floor_add_one (c t + (1 - v))
            rw [← hp_fl t] at h1 h2; exact ⟨by linarith, by linarith⟩
          have hunit : |((k.1 j : ℕ) : ℝ) - z j / (M / (m : ℝ))| ≤ 1 := by
            rw [hk_diff, hz_diff, abs_le]
            exact ⟨by linarith [(hin (e j).succ).2, (hin (e j).castSucc).1],
              by linarith [(hin (e j).succ).1, (hin (e j).castSucc).2]⟩
          have hcoord : |simplexGridNode ι M m k j - z j| ≤ M / (m : ℝ) := by
            rw [simplexGridNode_apply, show ((k.1 j : ℕ) : ℝ) * (M / (m : ℝ)) - z j =
              (((k.1 j : ℕ) : ℝ) - z j / (M / (m : ℝ))) * (M / (m : ℝ)) by
                rw [sub_mul, div_mul_cancel₀ _ hΔx.ne'], abs_mul, abs_of_pos hΔx]
            simpa using mul_le_mul_of_nonneg_right hunit hΔx.le
          rw [Real.norm_eq_abs, PiLp.sub_apply]
          nlinarith [hcoord, abs_nonneg (simplexGridNode ι M m k j - z j)]
      _ = (Fintype.card ι : ℝ) * (M / (m : ℝ)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  nlinarith [norm_nonneg (simplexGridNode ι M m k - z),
    show 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * (M / (m : ℝ)) by positivity]

end KuhnSimplexInterpolator

end Interpolation

end NumericalAnalysis

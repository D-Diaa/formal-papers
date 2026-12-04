module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.SymmetricCone
public import PaperLib.Optimization.Conic.Duality

import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Conic Feasibility Statuses, Non-Slater Alternatives, and Symmetric-Cone Scaling

This module develops conic feasibility status certificates, exact non-Slater characterizations,
subspace Stiemke alternatives, and bounded spectral-norm reductions over symmetric cones:

1. **Conic feasibility status certificates (`namespace ProperCone`)**: improving rays
   (`ProperCone.IsImprovingRayDual`, `ProperCone.IsImprovingRayPrimal`), strong infeasibility
   (`ProperCone.IsStronglyInfeasiblePrimal`, `ProperCone.IsStronglyInfeasibleDual`), reducing
   directions (`ProperCone.IsReducingDirPrimal`, `ProperCone.IsReducingDirDual`), and weak
   feasibility statuses (`ProperCone.IsWeakStatusPrimal`, `ProperCone.IsWeakStatusDual`), together
   with infeasibility, unboundedness (`EReal` optimal values `⊤` and `⊥`), and Slater failure
   consequences.
2. **Exact non-Slater characterizations (`namespace ProperCone`)**:
   - `ProperCone.not_hasPrimalSlater_iff`: unconditional finite-dimensional characterization of
     primal Slater failure without surjectivity hypotheses on `A`, repairing the classical
     surjective formulation (`ProperCone.not_hasPrimalSlater_iff_of_surjective`);
   - `ProperCone.exists_not_hasPrimalSlater_and_adjoint_eq_zero`: concrete `ℝ¹`
     nonnegative-orthant counterexample showing that surjectivity cannot be omitted from the naive
     condition `A.adjoint y ≠ 0`;
   - `ProperCone.not_hasDualSlater_iff`: exact finite-dimensional characterization of dual Slater
     failure for salient proper cones;
   - decomposition of non-Slater failures into strong infeasibility or weak status
     (`ProperCone.not_hasPrimalSlater_iff_isStronglyInfeasible_or_isWeakStatus` and
     `ProperCone.not_hasDualSlater_iff_isStronglyInfeasible_or_isWeakStatus`).
3. **Subspace feasibility, Stiemke alternative, and `S_∞`-bounded equivalence**:
   - `ProperCone.FP`, `ProperCone.stiemke_alternative_subspace`, and
     `ProperCone.stiemke_alternative_selfDual` relating strict subspace–cone intersection
     `L ∩ interior K` to nonzero dual feasibility in `Lᗮ`;
   - `CommJordan.fpSInf`, `CommJordan.fp_iff_fpSInf_of_smul_pos`, and
     `CommJordan.fp_submodule_interior_iff_fpSInf` reducing conic feasibility over positive-cone
     intersections (and in particular `L ∩ interior (symmetricCone J)`) to the spectral-radius
     unit ball `{x : J | maxAbsSpectralVal x ≤ 1}`.

## Main declarations

- `ProperCone.IsImprovingRayDual`, `ProperCone.IsImprovingRayPrimal`,
  `ProperCone.IsStronglyInfeasiblePrimal`, `ProperCone.IsStronglyInfeasibleDual`,
  `ProperCone.IsReducingDirPrimal`, `ProperCone.IsReducingDirDual`,
  `ProperCone.IsWeakStatusPrimal`, `ProperCone.IsWeakStatusDual`.
- `ProperCone.IsStronglyInfeasiblePrimal.primalFeasible_eq_empty`,
  `ProperCone.IsStronglyInfeasibleDual.dualFeasible_eq_empty`,
  `ProperCone.IsImprovingRayDual.dualOptVal_eq_top`,
  `ProperCone.IsImprovingRayPrimal.primalOptVal_eq_bot`,
  `ProperCone.IsStronglyInfeasiblePrimal.not_hasPrimalSlater`,
  `ProperCone.IsStronglyInfeasibleDual.not_hasDualSlater`.
- `ProperCone.not_hasPrimalSlater_iff`, `ProperCone.not_hasPrimalSlater_iff_of_surjective`,
  `ProperCone.exists_not_hasPrimalSlater_and_adjoint_eq_zero`,
  `ProperCone.not_hasDualSlater_iff`,
  `ProperCone.not_hasPrimalSlater_iff_isStronglyInfeasible_or_isWeakStatus`,
  `ProperCone.not_hasDualSlater_iff_isStronglyInfeasible_or_isWeakStatus`.
- `ProperCone.FP`, `ProperCone.stiemke_alternative_subspace`,
  `ProperCone.stiemke_alternative_selfDual`, `CommJordan.fpSInf`,
  `CommJordan.fp_iff_fpSInf_of_smul_pos`, `CommJordan.fp_submodule_interior_iff_fpSInf`.
-/

public section

open scoped Pointwise

namespace ProperCone

/-! ### Private analytic helpers -/

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  have hb1 : 0 < |b| + 1 := by positivity
  let t : ℝ := (-a / 2) / (|b| + 1)
  have ht : 0 < t := div_pos (by linarith) hb1
  have hle : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht.le
  have hlt : t * (|b| + 1) = -a / 2 := div_mul_cancel₀ (-a / 2) hb1.ne'
  nlinarith [h t ht, abs_nonneg b]

private lemma add_smul_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ProperCone ℝ E} {x u : E} (hx : x ∈ K) (hu : u ∈ interior (K : Set E))
    {t : ℝ} (ht : 0 < t) : x + t • u ∈ interior (K : Set E) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  rw [mem_interior_iff_mem_nhds]
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (x + t • u) (mul_pos ht hr)) fun z hz ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hz' : t⁻¹ • (z - x) ∈ K := hball (by
    have heq : t⁻¹ • (z - x) - u = t⁻¹ • (z - (x + t • u)) := by
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ ht.ne', sub_add_eq_sub_sub]
    rw [Metric.mem_ball, dist_eq_norm, heq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_lt_iff₀ ht]
    exact hz)
  have hsum : x + t • (t⁻¹ • (z - x)) ∈ K := K.add_mem hx (K.smul_mem hz' ht.le)
  rwa [smul_inv_smul₀ ht.ne', add_sub_cancel] at hsum

/-! ### 1. Conic feasibility status certificates and consequences -/

section FeasibilityStatusesPrimalRay
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An *improving ray* for the primal program `(K, A, c)` is a receding ray direction `x ∈ K` in
the kernel of `A` along which the primal objective `inner ℝ c x` is strictly negative. -/
def IsImprovingRayPrimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c x : E) : Prop :=
  x ∈ K ∧ A x = 0 ∧ inner ℝ c x < 0

/-- Definitional equality for `ProperCone.IsImprovingRayPrimal`. -/
lemma isImprovingRayPrimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c x : E) :
    K.IsImprovingRayPrimal A c x = (x ∈ K ∧ A x = 0 ∧ inner ℝ c x < 0) := by rfl

/-- Characterization of `ProperCone.IsImprovingRayPrimal`: `x ∈ K`, `A x = 0`, and
`inner ℝ c x < 0`. -/
@[simp, grind =] lemma isImprovingRayPrimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {c x : E} : K.IsImprovingRayPrimal A c x ↔ x ∈ K ∧ A x = 0 ∧ inner ℝ c x < 0 := by rfl

/-- The dual conic problem `(K, A, c)` is *strongly infeasible* when there exists a primal
improving ray `x`. -/
def IsStronglyInfeasibleDual (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) : Prop :=
  ∃ x : E, K.IsImprovingRayPrimal A c x

/-- Definitional equality for `ProperCone.IsStronglyInfeasibleDual`. -/
lemma isStronglyInfeasibleDual_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    K.IsStronglyInfeasibleDual A c = (∃ x : E, K.IsImprovingRayPrimal A c x) := by rfl

/-- Characterization of `ProperCone.IsStronglyInfeasibleDual` as existence of a primal improving
ray. -/
@[simp, grind =] lemma isStronglyInfeasibleDual_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {c : E} : K.IsStronglyInfeasibleDual A c ↔ ∃ x : E, K.IsImprovingRayPrimal A c x := by rfl

/-- A *dual reducing direction* (certificate of dual weak feasibility/non-Slater status) is a
nonzero cone vector `x ∈ K` with `A x = 0` and `inner ℝ c x = 0`. -/
def IsReducingDirDual (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c x : E) : Prop :=
  x ∈ K ∧ x ≠ 0 ∧ A x = 0 ∧ inner ℝ c x = 0

/-- Definitional equality for `ProperCone.IsReducingDirDual`. -/
lemma isReducingDirDual_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c x : E) :
    K.IsReducingDirDual A c x = (x ∈ K ∧ x ≠ 0 ∧ A x = 0 ∧ inner ℝ c x = 0) := by rfl

/-- Characterization of `ProperCone.IsReducingDirDual`: `x ∈ K`, `x ≠ 0`, `A x = 0`, and
`inner ℝ c x = 0`. -/
@[simp, grind =] lemma isReducingDirDual_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c x : E} :
    K.IsReducingDirDual A c x ↔ x ∈ K ∧ x ≠ 0 ∧ A x = 0 ∧ inner ℝ c x = 0 := by rfl

/-- The dual conic problem `(K, A, c)` has *weak status* if there exists a dual reducing direction
`x`. -/
def IsWeakStatusDual (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) : Prop :=
  ∃ x : E, K.IsReducingDirDual A c x

/-- Definitional equality for `ProperCone.IsWeakStatusDual`. -/
lemma isWeakStatusDual_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (c : E) :
    K.IsWeakStatusDual A c = (∃ x : E, K.IsReducingDirDual A c x) := by rfl

/-- Characterization of `ProperCone.IsWeakStatusDual` as existence of a dual reducing
direction. -/
@[simp, grind =] lemma isWeakStatusDual_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {c : E} :
    K.IsWeakStatusDual A c ↔ ∃ x : E, K.IsReducingDirDual A c x := by rfl

/-- A primal improving ray drives the primal optimal value to `⊥` (`-∞`) whenever the primal
feasible set is nonempty. -/
theorem IsImprovingRayPrimal.primalOptVal_eq_bot {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c x : E} (hx : K.IsImprovingRayPrimal A c x)
    (hP : (K.primalFeasible A b).Nonempty) : K.primalOptVal A b c = ⊥ := by
  obtain ⟨hxK, hAx, hcx⟩ := isImprovingRayPrimal_iff.mp hx
  obtain ⟨x₀, hx₀⟩ := hP
  have hmem (t : ℝ) (ht : 0 ≤ t) : x₀ + t • x ∈ K.primalFeasible A b := by
    refine mem_primalFeasible_iff.mpr ⟨K.add_mem hx₀.1 (K.smul_mem hxK ht), ?_⟩
    rw [map_add, map_smul, hx₀.2, hAx, smul_zero, add_zero]
  by_contra hne
  have htop : K.primalOptVal A b c < ⊤ := primalOptVal_lt_top_of_nonempty ⟨x₀, hx₀⟩
  let m : ℝ := (K.primalOptVal A b c).toReal
  have hm : K.primalOptVal A b c = (m : EReal) := (EReal.coe_toReal htop.ne hne).symm
  let t : ℝ := max 0 ((m - 1 - inner ℝ c x₀) / inner ℝ c x)
  have ht0 : 0 ≤ t := le_max_left _ _
  have hle : K.primalOptVal A b c ≤ (inner ℝ c (x₀ + t • x) : EReal) :=
    primalOptVal_le_of_mem (hmem t ht0)
  rw [hm, EReal.coe_le_coe_iff, inner_add_right, inner_smul_right] at hle
  have ht1 : (m - 1 - inner ℝ c x₀) / inner ℝ c x ≤ t := le_max_right _ _
  have hmul : t * inner ℝ c x ≤ m - 1 - inner ℝ c x₀ := by
    have hmul' := mul_le_mul_of_nonpos_right ht1 hcx.le
    rwa [div_mul_cancel₀ _ hcx.ne] at hmul'
  linarith

end FeasibilityStatusesPrimalRay

section FeasibilityStatusesDualRay
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- An *improving ray* for the dual program `(K, A, b)` is a vector `y : F` with
`-A.adjoint y ∈ ProperCone.innerDual (K : Set E)` and `0 < inner ℝ b y`. -/
def IsImprovingRayDual (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b y : F) : Prop :=
  -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ 0 < inner ℝ b y

/-- Definitional equality for `ProperCone.IsImprovingRayDual`. -/
lemma isImprovingRayDual_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b y : F) :
    K.IsImprovingRayDual A b y =
      (-A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ 0 < inner ℝ b y) := by rfl

/-- Characterization of `ProperCone.IsImprovingRayDual`: `-A.adjoint y ∈ innerDual K` and
`0 < inner ℝ b y`. -/
@[simp, grind =] lemma isImprovingRayDual_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b y : F} :
    K.IsImprovingRayDual A b y ↔
      -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ 0 < inner ℝ b y := by rfl

/-- The primal conic problem `(K, A, b)` is *strongly infeasible* when there exists a dual
improving ray `y`. -/
def IsStronglyInfeasiblePrimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) : Prop :=
  ∃ y : F, K.IsImprovingRayDual A b y

/-- Definitional equality for `ProperCone.IsStronglyInfeasiblePrimal`. -/
lemma isStronglyInfeasiblePrimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    K.IsStronglyInfeasiblePrimal A b = (∃ y : F, K.IsImprovingRayDual A b y) := by rfl

/-- Characterization of `ProperCone.IsStronglyInfeasiblePrimal` as existence of a dual improving
ray. -/
@[simp, grind =] lemma isStronglyInfeasiblePrimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} : K.IsStronglyInfeasiblePrimal A b ↔ ∃ y : F, K.IsImprovingRayDual A b y := by rfl

/-- A *primal reducing direction* (certificate of primal weak feasibility/non-Slater status) is a
vector `y : F` with `-A.adjoint y ∈ ProperCone.innerDual (K : Set E)`, `A.adjoint y ≠ 0`, and
`inner ℝ b y = 0`. -/
def IsReducingDirPrimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b y : F) : Prop :=
  -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧ A.adjoint y ≠ 0 ∧ inner ℝ b y = 0

/-- Definitional equality for `ProperCone.IsReducingDirPrimal`. -/
lemma isReducingDirPrimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b y : F) :
    K.IsReducingDirPrimal A b y =
      (-A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧
        A.adjoint y ≠ 0 ∧ inner ℝ b y = 0) := by rfl

/-- Characterization of `ProperCone.IsReducingDirPrimal`. -/
@[simp, grind =] lemma isReducingDirPrimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b y : F} :
    K.IsReducingDirPrimal A b y ↔
      -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧
        A.adjoint y ≠ 0 ∧ inner ℝ b y = 0 := by rfl

/-- The primal conic problem `(K, A, b)` has *weak status* if there exists a primal reducing
direction `y`. -/
def IsWeakStatusPrimal (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) : Prop :=
  ∃ y : F, K.IsReducingDirPrimal A b y

/-- Definitional equality for `ProperCone.IsWeakStatusPrimal`. -/
lemma isWeakStatusPrimal_def (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) :
    K.IsWeakStatusPrimal A b = (∃ y : F, K.IsReducingDirPrimal A b y) := by rfl

/-- Characterization of `ProperCone.IsWeakStatusPrimal` as existence of a primal reducing
direction. -/
@[simp, grind =] lemma isWeakStatusPrimal_iff {K : ProperCone ℝ E} {A : E →L[ℝ] F} {b : F} :
    K.IsWeakStatusPrimal A b ↔ ∃ y : F, K.IsReducingDirPrimal A b y := by rfl

/-- Strong primal infeasibility certifies that the primal feasible set is empty. -/
theorem IsStronglyInfeasiblePrimal.primalFeasible_eq_empty {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} (h : K.IsStronglyInfeasiblePrimal A b) : K.primalFeasible A b = ∅ := by
  obtain ⟨y, hy⟩ := isStronglyInfeasiblePrimal_iff.mp h
  obtain ⟨hy_dual, hby_pos⟩ := isImprovingRayDual_iff.mp hy
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hnonneg : 0 ≤ inner ℝ x (-A.adjoint y) := hy_dual hx.1
  rw [inner_neg_right, A.adjoint_inner_right, hx.2] at hnonneg
  linarith

/-- Strong dual infeasibility certifies that the dual feasible set is empty. -/
theorem IsStronglyInfeasibleDual.dualFeasible_eq_empty {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {c : E} (h : K.IsStronglyInfeasibleDual A c) : K.dualFeasible A c = ∅ := by
  obtain ⟨x, hx⟩ := isStronglyInfeasibleDual_iff.mp h
  obtain ⟨hxK, hAx, hcx_neg⟩ := isImprovingRayPrimal_iff.mp hx
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have hnonneg : 0 ≤ inner ℝ x (c - A.adjoint y) := hy hxK
  rw [inner_sub_right, A.adjoint_inner_right, hAx, inner_zero_left, sub_zero,
    real_inner_comm] at hnonneg
  linarith

/-- A dual improving ray drives the dual optimal value to `⊤` (`+∞`) whenever the dual feasible
set is nonempty. -/
theorem IsImprovingRayDual.dualOptVal_eq_top {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} {c : E} {y : F} (hy : K.IsImprovingRayDual A b y)
    (hD : (K.dualFeasible A c).Nonempty) : K.dualOptVal A b c = ⊤ := by
  obtain ⟨hy_dual, hby⟩ := isImprovingRayDual_iff.mp hy
  obtain ⟨y₀, hy₀⟩ := hD
  have hmem (t : ℝ) (ht : 0 ≤ t) : y₀ + t • y ∈ K.dualFeasible A c := by
    rw [mem_dualFeasible_iff]
    have heq : c - A.adjoint (y₀ + t • y) = (c - A.adjoint y₀) + t • (-A.adjoint y) := by
      rw [map_add, map_smul, smul_neg]; abel
    rw [heq]
    exact (ProperCone.innerDual (K : Set E)).add_mem hy₀
      ((ProperCone.innerDual (K : Set E)).smul_mem hy_dual ht)
  by_contra hne
  have hbot : ⊥ < K.dualOptVal A b c := bot_lt_dualOptVal_of_nonempty ⟨y₀, hy₀⟩
  let M : ℝ := (K.dualOptVal A b c).toReal
  have hM : K.dualOptVal A b c = (M : EReal) := (EReal.coe_toReal hne hbot.ne').symm
  let t : ℝ := max 0 ((M + 1 - inner ℝ b y₀) / inner ℝ b y)
  have ht0 : 0 ≤ t := le_max_left _ _
  have hle : (inner ℝ b (y₀ + t • y) : EReal) ≤ K.dualOptVal A b c :=
    le_dualOptVal_of_mem (hmem t ht0)
  rw [hM, EReal.coe_le_coe_iff, inner_add_right, inner_smul_right] at hle
  have ht1 : (M + 1 - inner ℝ b y₀) / inner ℝ b y ≤ t := le_max_right _ _
  have hmul : M + 1 - inner ℝ b y₀ ≤ t * inner ℝ b y := by
    have hmul' := mul_le_mul_of_nonneg_right ht1 hby.le
    rwa [div_mul_cancel₀ _ hby.ne'] at hmul'
  linarith

/-- Strong primal infeasibility certifies primal Slater failure. -/
theorem IsStronglyInfeasiblePrimal.not_hasPrimalSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} (h : K.IsStronglyInfeasiblePrimal A b) : ¬ K.HasPrimalSlater A b :=
  fun hS ↦ hS.primalFeasible_nonempty.ne_empty h.primalFeasible_eq_empty

/-- Strong dual infeasibility certifies dual Slater failure. -/
theorem IsStronglyInfeasibleDual.not_hasDualSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {c : E} (h : K.IsStronglyInfeasibleDual A c) : ¬ K.HasDualSlater A c :=
  fun hS ↦ hS.dualFeasible_nonempty.ne_empty h.dualFeasible_eq_empty

/-- A primal reducing direction certifies primal Slater failure. -/
theorem IsWeakStatusPrimal.not_hasPrimalSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {b : F} (h : K.IsWeakStatusPrimal A b) : ¬ K.HasPrimalSlater A b := by
  obtain ⟨y, hy⟩ := isWeakStatusPrimal_iff.mp h
  obtain ⟨hy_dual, hadj_ne, hby0⟩ := isReducingDirPrimal_iff.mp hy
  rintro ⟨x, hx_int, hAx⟩
  have hpos := inner_pos_of_mem_interior_of_mem_innerDual hx_int hy_dual (neg_ne_zero.mpr hadj_ne)
  rw [inner_neg_right, A.adjoint_inner_right, hAx, hby0, neg_zero] at hpos
  exact lt_irrefl 0 hpos

/-- A dual reducing direction certifies dual Slater failure. -/
theorem IsWeakStatusDual.not_hasDualSlater {K : ProperCone ℝ E} {A : E →L[ℝ] F}
    {c : E} (h : K.IsWeakStatusDual A c) : ¬ K.HasDualSlater A c := by
  obtain ⟨x, hx⟩ := isWeakStatusDual_iff.mp h
  obtain ⟨hxK, hx_ne, hAx, hcx0⟩ := isReducingDirDual_iff.mp hx
  rintro ⟨y, hy_int⟩
  have hx_dd : x ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
    rwa [K.innerDual_innerDual]
  have hpos := inner_pos_of_mem_interior_of_mem_innerDual hy_int hx_dd hx_ne
  rw [inner_sub_left, real_inner_comm x (A.adjoint y), A.adjoint_inner_right, hAx,
    inner_zero_left, hcx0, sub_zero] at hpos
  exact lt_irrefl 0 hpos

end FeasibilityStatusesDualRay

/-! ### 2. Exact non-Slater characterizations and concrete counterexample -/

section NonSlaterPrimal
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Sharp unconditional non-Slater characterization (primal)**: when `K` is solid and `F` is
finite-dimensional (without surjectivity hypotheses on `A`), `¬ K.HasPrimalSlater A b` holds if
and only if there exists `y : F` with `-A.adjoint y ∈ ProperCone.innerDual (K : Set E)`,
`A.adjoint y ≠ 0 ∨ 0 < inner ℝ b y`, and `0 ≤ inner ℝ b y`. -/
theorem not_hasPrimalSlater_iff {K : ProperCone ℝ E} (hK : K.IsSolid)
    {A : E →L[ℝ] F} {b : F} :
    ¬ K.HasPrimalSlater A b ↔
      ∃ y : F, -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧
        (A.adjoint y ≠ 0 ∨ 0 < inner ℝ b y) ∧ 0 ≤ inner ℝ b y := by
  refine ⟨fun hns ↦ ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := hK.interior_nonempty
    let F₀ : Submodule ℝ F := Submodule.span ℝ (insert b (LinearMap.range A.toLinearMap : Set F))
    let phi (x : E) : F₀ :=
      ⟨A x - b, sub_mem (Submodule.subset_span (Set.mem_insert_of_mem b ⟨x, rfl⟩))
        (Submodule.subset_span (Set.mem_insert b _))⟩
    let W : Set F₀ := phi '' interior (K : Set E)
    have hW_conv : Convex ℝ W := by
      rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ u v hu hv huv
      refine ⟨u • x₁ + v • x₂, K.convex.interior hx₁ hx₂ hu hv huv, Subtype.ext ?_⟩
      change A (u • x₁ + v • x₂) - b = u • (A x₁ - b) + v • (A x₂ - b)
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub]
      calc u • A x₁ + v • A x₂ - b
          = u • A x₁ + v • A x₂ - (u + v) • b := by rw [huv, one_smul]
        _ = u • A x₁ - u • b + (v • A x₂ - v • b) := by rw [add_smul]; abel
    have hW_ne : W.Nonempty := ⟨phi u₀, u₀, hu₀, rfl⟩
    have h0_not_mem : (0 : F₀) ∉ W := by
      rintro ⟨x, hx_int, hx0⟩
      exact hns ⟨x, hx_int, sub_eq_zero.mp (congrArg Subtype.val hx0)⟩
    obtain ⟨v₀, hv₀_ne, hv₀⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
    let y : F := -(v₀ : F)
    have hsep {x : E} (hx : x ∈ interior (K : Set E)) :
        0 ≤ inner ℝ b y + inner ℝ x (-A.adjoint y) := by
      have hle := hv₀ _ ⟨x, hx, rfl⟩
      change 0 ≤ inner ℝ (v₀ : F) (A x - b) at hle
      have heq : inner ℝ (v₀ : F) (A x - b) = inner ℝ b y + inner ℝ x (-A.adjoint y) := by
        dsimp [y]
        rw [inner_sub_right, inner_neg_right, map_neg, neg_neg,
          A.adjoint_inner_right, real_inner_comm b (v₀ : F), real_inner_comm (v₀ : F) (A x)]
        ring
      rwa [heq] at hle
    have hy_dual : -A.adjoint y ∈ ProperCone.innerDual (K : Set E) := by
      rw [mem_innerDual]; intro x hx
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ b y + inner ℝ u₀ (-A.adjoint y))
        fun t ht ↦ ?_
      have hx_int : t⁻¹ • x + u₀ ∈ interior (K : Set E) := by
        simpa only [one_smul] using
          add_smul_mem_interior (K.smul_mem hx (inv_nonneg.mpr ht.le)) hu₀ zero_lt_one
      have hle := mul_nonneg ht.le (hsep hx_int)
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real] at hle
      have hmul :
          t * (inner ℝ b y + (t⁻¹ * inner ℝ x (-A.adjoint y) + inner ℝ u₀ (-A.adjoint y))) =
            inner ℝ x (-A.adjoint y) + t * (inner ℝ b y + inner ℝ u₀ (-A.adjoint y)) := by
        field_simp; ring
      rwa [hmul] at hle
    have hby_nonneg : 0 ≤ inner ℝ b y := by
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ u₀ (-A.adjoint y)) fun t ht ↦ ?_
      have ht_int : t • u₀ ∈ interior (K : Set E) := by
        simpa using add_smul_mem_interior K.zero_mem hu₀ ht
      have hle := hsep ht_int
      rw [inner_smul_left, RCLike.conj_to_real] at hle
      linarith
    refine ⟨y, hy_dual, ?_, hby_nonneg⟩
    by_contra hnot; push Not at hnot
    have hadj0 : A.adjoint y = 0 := hnot.1
    have hby0 : inner ℝ b y = 0 := le_antisymm hnot.2 hby_nonneg
    have hle_ker : F₀ ≤ LinearMap.ker ((innerₗ F) (v₀ : F)) := by
      refine Submodule.span_le.mpr fun w hw ↦ ?_
      change inner ℝ (v₀ : F) w = 0
      rcases hw with hwb | ⟨x, rfl⟩
      · rw [hwb]
        have : inner ℝ y b = 0 := by rw [real_inner_comm]; exact hby0
        simpa [y] using this
      · have : inner ℝ y (A x) = 0 := by
          rw [real_inner_comm, ← A.adjoint_inner_right, hadj0, inner_zero_right]
        simpa [y] using this
    have hsq : inner ℝ (v₀ : F) (v₀ : F) = 0 := hle_ker v₀.2
    exact hv₀_ne (Subtype.ext (real_inner_self_nonpos.mp hsq.le))
  · rintro ⟨y, hy_dual, hor, hby_nonneg⟩ ⟨x, hx_int, hAx⟩
    rcases hor with hadj_ne | hby_pos
    · have hpos :=
        inner_pos_of_mem_interior_of_mem_innerDual hx_int hy_dual (neg_ne_zero.mpr hadj_ne)
      rw [inner_neg_right, A.adjoint_inner_right, hAx] at hpos
      linarith
    · have hnonneg : 0 ≤ inner ℝ x (-A.adjoint y) := hy_dual (interior_subset hx_int)
      rw [inner_neg_right, A.adjoint_inner_right, hAx] at hnonneg
      linarith

/-- Under surjectivity of `A`, primal Slater failure simplifies to the existence of `y : F` with
`-A.adjoint y ∈ ProperCone.innerDual (K : Set E)`, `A.adjoint y ≠ 0`, and `0 ≤ inner ℝ b y`. -/
theorem not_hasPrimalSlater_iff_of_surjective {K : ProperCone ℝ E} (hK : K.IsSolid)
    {A : E →L[ℝ] F} (hA : Function.Surjective A) {b : F} :
    ¬ K.HasPrimalSlater A b ↔
      ∃ y : F, -A.adjoint y ∈ ProperCone.innerDual (K : Set E) ∧
        A.adjoint y ≠ 0 ∧ 0 ≤ inner ℝ b y := by
  rw [not_hasPrimalSlater_iff hK]
  refine ⟨fun ⟨y, hy_dual, hor, hby⟩ ↦ ⟨y, hy_dual, ?_, hby⟩,
    fun ⟨y, hy_dual, hne, hby⟩ ↦ ⟨y, hy_dual, Or.inl hne, hby⟩⟩
  rcases hor with hne | hpos
  · exact hne
  · intro hadj0
    obtain ⟨x, rfl⟩ := hA y
    have hsq : inner ℝ (A x) (A x) = 0 := by
      rw [← A.adjoint_inner_right, hadj0, inner_zero_right]
    have hy0 : A x = 0 := real_inner_self_nonpos.mp hsq.le
    rw [hy0, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos

/-- With `K` solid and `F` finite-dimensional, primal Slater failure decomposes unconditionally
into strong primal infeasibility or primal weak status. -/
theorem not_hasPrimalSlater_iff_isStronglyInfeasible_or_isWeakStatus {K : ProperCone ℝ E}
    (hK : K.IsSolid) {A : E →L[ℝ] F} {b : F} :
    ¬ K.HasPrimalSlater A b ↔ K.IsStronglyInfeasiblePrimal A b ∨ K.IsWeakStatusPrimal A b := by
  refine ⟨fun hns ↦ ?_, ?_⟩
  · obtain ⟨y, hy_dual, hor, hby⟩ := (not_hasPrimalSlater_iff hK).mp hns
    rcases lt_or_eq_of_le hby with hpos | heq
    · exact Or.inl (isStronglyInfeasiblePrimal_iff.mpr
        ⟨y, isImprovingRayDual_iff.mpr ⟨hy_dual, hpos⟩⟩)
    · have hadj_ne : A.adjoint y ≠ 0 := by
        rcases hor with hne | hpos
        · exact hne
        · linarith
      exact Or.inr (isWeakStatusPrimal_iff.mpr
        ⟨y, isReducingDirPrimal_iff.mpr ⟨hy_dual, hadj_ne, heq.symm⟩⟩)
  · rintro (h | h)
    · exact h.not_hasPrimalSlater
    · exact h.not_hasPrimalSlater

end NonSlaterPrimal

/-- **Surjectivity counterexample**: on `E = EuclideanSpace ℝ (Fin 1)` with
`K = ProperCone.nonnegOrthant (Fin 1)`, `A = 0`, and `b = !₂[1]`, `K` is solid and primal Slater
fails, yet `A.adjoint y = 0` for every `y`. -/
theorem exists_not_hasPrimalSlater_and_adjoint_eq_zero :
    ∃ (K : ProperCone ℝ (EuclideanSpace ℝ (Fin 1)))
      (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : EuclideanSpace ℝ (Fin 1)),
      K.IsSolid ∧ ¬ K.HasPrimalSlater A b ∧ ∀ y : EuclideanSpace ℝ (Fin 1), A.adjoint y = 0 := by
  refine ⟨nonnegOrthant (Fin 1), 0, !₂[1], (isRegular_nonnegOrthant (Fin 1)).isSolid, ?_,
    fun y ↦ by simp⟩
  rintro ⟨x, _, hx⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hx
  simp at h0

section NonSlaterDual
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Exact non-Slater characterization (dual)**: when `E` is finite-dimensional, `F` is a
complete real inner product space, and `K` is salient, `¬ K.HasDualSlater A c` holds if and only
if there exists `x ∈ K` with `x ≠ 0`, `A x = 0`, and `inner ℝ c x ≤ 0`. -/
theorem not_hasDualSlater_iff {K : ProperCone ℝ E} (hK : K.IsSalient)
    {A : E →L[ℝ] F} {c : E} :
    ¬ K.HasDualSlater A c ↔ ∃ x ∈ K, x ≠ 0 ∧ A x = 0 ∧ inner ℝ c x ≤ 0 := by
  refine ⟨fun hns ↦ ?_, ?_⟩
  · have hKd : (ProperCone.innerDual (K : Set E)).IsSolid :=
      isSolid_innerDual_iff_isSalient.mpr hK
    obtain ⟨s₀, hs₀⟩ := hKd.interior_nonempty
    let W : Set E :=
      {w : E | ∃ z ∈ interior (ProperCone.innerDual (K : Set E) : Set E),
        ∃ y : F, w = z - (c - A.adjoint y)}
    have hW_conv : Convex ℝ W := by
      rintro _ ⟨z₁, hz₁, y₁, rfl⟩ _ ⟨z₂, hz₂, y₂, rfl⟩ a b ha hb huv
      refine ⟨a • z₁ + b • z₂,
        (ProperCone.innerDual (K : Set E)).convex.interior hz₁ hz₂ ha hb huv, a • y₁ + b • y₂,
        ?_⟩
      rw [map_add, map_smul, map_smul, smul_sub, smul_sub, smul_sub, smul_sub]
      calc a • z₁ - (a • c - a • A.adjoint y₁) + (b • z₂ - (b • c - b • A.adjoint y₂))
          = a • z₁ + b • z₂ - ((a + b) • c - (a • A.adjoint y₁ + b • A.adjoint y₂)) := by
              rw [add_smul]; abel
        _ = a • z₁ + b • z₂ - (c - (a • A.adjoint y₁ + b • A.adjoint y₂)) := by
              rw [huv, one_smul]
    have hW_ne : W.Nonempty := ⟨s₀ - (c - A.adjoint 0), s₀, hs₀, 0, rfl⟩
    have h0_not_mem : (0 : E) ∉ W := by
      rintro ⟨z, hz, y, hzeq⟩
      have heq : c - A.adjoint y = z := (sub_eq_zero.mp hzeq.symm).symm
      exact hns ⟨y, heq ▸ hz⟩
    obtain ⟨x, hx_ne, hx_sep⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
    have hsep {z : E} (hz : z ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) (y : F) :
        0 ≤ inner ℝ x z - inner ℝ c x + inner ℝ (A x) y := by
      have hle := hx_sep _ ⟨z, hz, y, rfl⟩
      have heq : inner ℝ x (z - (c - A.adjoint y)) =
          inner ℝ x z - inner ℝ c x + inner ℝ (A x) y := by
        rw [inner_sub_right, inner_sub_right, A.adjoint_inner_right, real_inner_comm x c]
        ring
      rwa [heq] at hle
    have hAx : A x = 0 := by
      by_contra hAx_ne
      have hnorm : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hAx_ne)
      let B : ℝ := inner ℝ x s₀ - inner ℝ c x
      let t : ℝ := (|B| + 1) / ‖A x‖ ^ 2
      have hle := hsep hs₀ ((-t) • A x)
      rw [inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hcancel : (-t) * ‖A x‖ ^ 2 = -(|B| + 1) := by
        have := hnorm.ne'; dsimp [t]; field_simp
      linarith [le_abs_self B]
    have hx_sep' {z : E} (hz : z ∈ interior (ProperCone.innerDual (K : Set E) : Set E)) :
        inner ℝ c x ≤ inner ℝ x z := by
      have hle := hsep hz 0
      rw [inner_zero_right, add_zero] at hle
      linarith
    have hxK : x ∈ K := by
      rw [← K.innerDual_innerDual, mem_innerDual]
      intro u hu; rw [real_inner_comm]
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ x s₀ - inner ℝ c x) fun t ht ↦ ?_
      have hmem : t⁻¹ • u + s₀ ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := by
        simpa only [one_smul] using
          add_smul_mem_interior
            ((ProperCone.innerDual (K : Set E)).smul_mem hu (inv_nonneg.mpr ht.le))
            hs₀ zero_lt_one
      have hle := mul_nonneg ht.le (sub_nonneg.mpr (hx_sep' hmem))
      rw [inner_add_right, inner_smul_right] at hle
      have hmul : t * (t⁻¹ * inner ℝ x u + inner ℝ x s₀ - inner ℝ c x) =
          inner ℝ x u + t * (inner ℝ x s₀ - inner ℝ c x) := by
        field_simp; ring
      rwa [hmul] at hle
    have hcx : inner ℝ c x ≤ 0 := by
      rw [← neg_nonneg]
      refine nonneg_of_forall_pos_add_mul_nonneg (b := inner ℝ x s₀) fun t ht ↦ ?_
      have ht_int : t • s₀ ∈ interior (ProperCone.innerDual (K : Set E) : Set E) := by
        simpa using add_smul_mem_interior (ProperCone.innerDual (K : Set E)).zero_mem hs₀ ht
      have hle := hx_sep' ht_int
      rw [inner_smul_right] at hle
      linarith
    exact ⟨x, hxK, hx_ne, hAx, hcx⟩
  · rintro ⟨x, hxK, hx_ne, hAx, hcx⟩ ⟨y, hy_int⟩
    have hx_dd : x ∈ ProperCone.innerDual (ProperCone.innerDual (K : Set E) : Set E) := by
      rwa [K.innerDual_innerDual]
    have hpos := inner_pos_of_mem_interior_of_mem_innerDual hy_int hx_dd hx_ne
    rw [inner_sub_left, real_inner_comm x (A.adjoint y), A.adjoint_inner_right, hAx,
      inner_zero_left, sub_zero] at hpos
    linarith

/-- When `E` is finite-dimensional, `F` is a complete real inner product space, and `K` is
salient, dual Slater failure decomposes into strong dual infeasibility or dual weak status. -/
theorem not_hasDualSlater_iff_isStronglyInfeasible_or_isWeakStatus {K : ProperCone ℝ E}
    (hK : K.IsSalient) {A : E →L[ℝ] F} {c : E} :
    ¬ K.HasDualSlater A c ↔ K.IsStronglyInfeasibleDual A c ∨ K.IsWeakStatusDual A c := by
  refine ⟨fun hns ↦ ?_, ?_⟩
  · obtain ⟨x, hxK, hx_ne, hAx, hcx⟩ := (not_hasDualSlater_iff hK).mp hns
    rcases lt_or_eq_of_le hcx with hneg | heq
    · exact Or.inl (isStronglyInfeasibleDual_iff.mpr
        ⟨x, isImprovingRayPrimal_iff.mpr ⟨hxK, hAx, hneg⟩⟩)
    · exact Or.inr (isWeakStatusDual_iff.mpr
        ⟨x, isReducingDirDual_iff.mpr ⟨hxK, hx_ne, hAx, heq⟩⟩)
  · rintro (h | h)
    · exact h.not_hasDualSlater
    · exact h.not_hasDualSlater

end NonSlaterDual

/-! ### 3. Subspace feasibility and conic Stiemke alternative -/

section SubspaceFeasibility

/-- Feasibility of the intersection `C₁ ∩ C₂`. -/
def FP {E : Type*} (C₁ C₂ : Set E) : Prop := (C₁ ∩ C₂).Nonempty

/-- Definitional equality for `ProperCone.FP`. -/
lemma FP_def {E : Type*} (C₁ C₂ : Set E) : FP C₁ C₂ = (C₁ ∩ C₂).Nonempty := by rfl

/-- Characterization of `ProperCone.FP`: `C₁ ∩ C₂` is nonempty. -/
@[simp, grind =] lemma fp_iff {E : Type*} {C₁ C₂ : Set E} :
    FP C₁ C₂ ↔ (C₁ ∩ C₂).Nonempty := by rfl

/-- Symmetry of `ProperCone.FP`. -/
theorem fp_comm {E : Type*} (C₁ C₂ : Set E) : FP C₁ C₂ ↔ FP C₂ C₁ := by
  simp only [fp_iff, Set.inter_comm]

/-- **Conic Stiemke subspace alternative**: in a finite-dimensional real inner product space `E`,
for a solid proper cone `K` and a linear subspace `L`, strict feasibility `L ∩ interior K ≠ ∅`
fails if and only if `Lᗮ` intersects `(ProperCone.innerDual (K : Set E) : Set E) \ {0}`. -/
theorem stiemke_alternative_subspace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSolid)
    (L : Submodule ℝ E) :
    ¬ FP (L : Set E) (interior (K : Set E)) ↔
      FP (Lᗮ : Set E) ((ProperCone.innerDual (K : Set E) : Set E) \ {0}) := by
  let P : E →L[ℝ] E := Lᗮ.starProjection
  have hP_adj : P.adjoint = P := by
    apply ContinuousLinearMap.ext; intro y
    apply ext_inner_left ℝ; intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact Submodule.starProjection_isSymmetric (K := Lᗮ) x y
  have hst := not_congr (hK.exists_mem_interior_apply_eq_zero_iff P)
  rw [not_not] at hst
  refine Iff.trans ?_ (hst.trans ?_)
  · constructor
    · rintro h ⟨x, hx_int, hPx⟩
      have hxL : x ∈ L := by
        have hx_orth : x ∈ (Lᗮ)ᗮ := by
          rw [← Submodule.ker_starProjection Lᗮ]
          exact LinearMap.mem_ker.mpr hPx
        rwa [Submodule.orthogonal_orthogonal] at hx_orth
      exact h ⟨x, hxL, hx_int⟩
    · rintro h ⟨x, hxL, hx_int⟩
      exact h ⟨x, hx_int, Submodule.starProjection_orthogonal_apply_eq_zero hxL⟩
  · constructor
    · rintro ⟨y, hy_dual, hy_ne⟩
      rw [hP_adj] at hy_dual hy_ne
      exact ⟨P y, Submodule.starProjection_apply_mem Lᗮ y, hy_dual, hy_ne⟩
    · rintro ⟨z, hz_orth, hz_dual, hz_ne⟩
      refine ⟨z, ?_, ?_⟩
      · rwa [hP_adj, Submodule.starProjection_eq_self_iff.mpr hz_orth]
      · rwa [hP_adj, Submodule.starProjection_eq_self_iff.mpr hz_orth]

/-- **Self-dual conic Stiemke subspace alternative**: when `K` is self-dual in a
finite-dimensional real inner product space `E`, `L ∩ interior K = ∅` if and only if
`Lᗮ ∩ (K \ {0}) ≠ ∅`. -/
theorem stiemke_alternative_selfDual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSelfDual)
    (L : Submodule ℝ E) :
    ¬ FP (L : Set E) (interior (K : Set E)) ↔ FP (Lᗮ : Set E) ((K : Set E) \ {0}) := by
  simpa [hK.innerDual_eq] using stiemke_alternative_subspace hK.isSolid L

end SubspaceFeasibility

end ProperCone

/-! ### 4. Bounded spectral-norm `S_∞` feasibility equivalence over Euclidean Jordan algebras -/

namespace CommJordan

section SpectralBoundedFeasibility
variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- Spectral-radius bounded feasibility `C₁ ∩ C₂ ∩ {x : J | maxAbsSpectralVal x ≤ 1}` in a
finite-dimensional Euclidean Jordan algebra. -/
noncomputable def fpSInf (C₁ C₂ : Set J) : Prop :=
  (C₁ ∩ C₂ ∩ {x : J | maxAbsSpectralVal x ≤ 1}).Nonempty

/-- Definitional equality for `CommJordan.fpSInf`. -/
lemma fpSInf_def (C₁ C₂ : Set J) :
    fpSInf C₁ C₂ = (C₁ ∩ C₂ ∩ {x : J | maxAbsSpectralVal x ≤ 1}).Nonempty := by rfl

/-- Characterization of `CommJordan.fpSInf`. -/
@[simp, grind =] lemma fpSInf_iff {C₁ C₂ : Set J} :
    fpSInf C₁ C₂ ↔ (C₁ ∩ C₂ ∩ {x : J | maxAbsSpectralVal x ≤ 1}).Nonempty := by rfl

/-- **Positive-scaling `S_∞` equivalence**: if both `S` and `C` are closed under positive scalar
multiplication, then `ProperCone.FP S C` is equivalent to `fpSInf S C`. -/
theorem fp_iff_fpSInf_of_smul_pos {S C : Set J}
    (hS : ∀ ⦃x : J⦄, ∀ ⦃t : ℝ⦄, x ∈ S → 0 < t → t • x ∈ S)
    (hC : ∀ ⦃x : J⦄, ∀ ⦃t : ℝ⦄, x ∈ C → 0 < t → t • x ∈ C) :
    ProperCone.FP S C ↔ fpSInf S C := by
  refine ⟨fun ⟨x, hxS, hxC⟩ ↦ ?_, fun ⟨x, ⟨hxS, hxC⟩, _⟩ ↦ ⟨x, hxS, hxC⟩⟩
  rcases eq_or_lt_of_le (maxAbsSpectralVal_nonneg x) with h0 | hpos
  · exact ⟨x, ⟨hxS, hxC⟩, by simp [← h0]⟩
  · let t : ℝ := (maxAbsSpectralVal x)⁻¹
    have ht : 0 < t := inv_pos.mpr hpos
    refine ⟨t • x, ⟨hS hxS ht, hC hxC ht⟩, ?_⟩
    rw [Set.mem_ofPred_eq, maxAbsSpectralVal_smul, abs_of_pos ht, inv_mul_cancel₀ hpos.ne']

/-- For any linear subspace `L` of a finite-dimensional Euclidean Jordan algebra `J`, strict
symmetric-cone feasibility `L ∩ interior (symmetricCone J) ≠ ∅` is equivalent to its
unit-spectral-ball restriction `fpSInf (L : Set J) (interior (symmetricCone J : Set J))`. -/
theorem fp_submodule_interior_iff_fpSInf (L : Submodule ℝ J) :
    ProperCone.FP (L : Set J) (interior (symmetricCone J : Set J)) ↔
      fpSInf (L : Set J) (interior (symmetricCone J : Set J)) := by
  refine fp_iff_fpSInf_of_smul_pos (fun _ _ hx _ ↦ L.smul_mem _ hx) fun x t hx ht ↦ ?_
  have hsub : t • (symmetricCone J : Set J) ⊆ (symmetricCone J : Set J) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (symmetricCone J).smul_mem ht.le hy
  have hx_smul : t • x ∈ interior (t • (symmetricCone J : Set J)) := by
    rw [interior_smul₀ ht.ne']
    exact ⟨x, hx, rfl⟩
  exact interior_mono hsub hx_smul

end SpectralBoundedFeasibility

end CommJordan

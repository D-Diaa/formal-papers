module

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.Matrix.WeightedNorm

/-!
# ODE Reachability, Reachtubes, Interval Matrix Enclosures, and Bloating Primitives

This module develops domain-agnostic reachability, reachtube composition, interval-matrix
enclosure, $\delta$-decision bloating verification, and metric-switching primitives for ordinary
differential equations on top of `PaperLib.Analysis.Matrix.ContinuumStrain` and
`PaperLib.Analysis.Matrix.WeightedNorm`:

1. **Flow reach sets and semigroups**: point-time reach sets `ODE.reachSetAt`, interval reach sets
   `ODE.reachSetInterval`, autonomous semigroup flows `ODE.IsFlowSemigroup`, and monotonicity,
   union, and time-shift laws (`ODE.reachSetAt_zero`, `ODE.reachSetAt_add`,
   `ODE.reachSetInterval_mono`, `ODE.reachSetInterval_union`, `ODE.reachSetInterval_shift`).
2. **Enclosures, interval matrices, and reachtubes**: set enclosures `ODE.IsReachSetEnclosure`,
   Euclidean Jacobian enclosures `ODE.IsGradientEnclosure` (via `Matrix.deformationMatrix` and
   weighted-ball MVT propagation via `Matrix.weightedClosedBall` and `Matrix.stretchingFactor`),
   entrywise interval matrix enclosures `ODE.IsMatrixIntervalEnclosure`, midpoint
   `ODE.matrixIntervalMid`, and radius `ODE.matrixIntervalRad` with perturbation and two-pass
   operator-norm bounds (`ODE.sub_matrixIntervalMid_abs_le`,
   `ODE.l2_opNorm_le_matrixIntervalMid_add_rad`), multi-step
   autonomous reachtube composition `ODE.isReachtube_of_step_enclosure`, and non-autonomous
   trajectory-family reachtubes `ODE.IsTrajectoryReachtube`.
3. **$\delta$-decision bloating verification and step-halving**: abstract violation, UNSAT, and
   $\varepsilon$-SAT predicates (`ODE.ExceedsBloatingBound`, `ODE.IsUnsatBloating`,
   `ODE.IsEpsSatBloating`), UNSAT/$\varepsilon$-SAT dichotomy, multiplicative bloating
   termination (`ODE.exists_isUnsatBloating_of_bounded`), and step-size halving termination
   (`ODE.halvedStep`, `ODE.exists_halvedStep_lt`) bridging to `Matrix.IsWithinIstThreshold`.
4. **Metric-switching selection and witnesses**: `ODE.selectMetric` with `min` cost law
   `ODE.selectMetric_cost_le`, `PosDef`/factorization preservation, and non-vacuity and
   non-tautology witnesses over `[Nontrivial E]` spaces and `Fin 2`.

## Main declarations

- `ODE.reachSetAt`, `ODE.reachSetInterval`, `ODE.IsFlowSemigroup`, `ODE.reachSetAt_zero`,
  `ODE.reachSetAt_add`, `ODE.reachSetInterval_mono`, `ODE.reachSetInterval_union`,
  `ODE.reachSetInterval_shift`, `ODE.reachSetInterval_Icc_eq_shift`.
- `ODE.IsReachSetEnclosure`, `ODE.IsGradientEnclosure`,
  `ODE.reachSetAt_subset_weightedClosedBall_of_isGradientEnclosure`,
  `ODE.IsMatrixIntervalEnclosure`, `ODE.matrixIntervalMid`, `ODE.matrixIntervalRad`,
  `ODE.sub_matrixIntervalMid_abs_le`, `ODE.l2_opNorm_le_of_abs_le`,
  `ODE.stretchingFactor_le_matrixIntervalMid_add_rad`.
- `ODE.IsReachtube`, `ODE.reachSetAt_subset_of_step_enclosure`,
  `ODE.isReachtube_of_step_enclosure`, `ODE.IsReachtube.reachSetInterval_subset_iUnion`,
  `ODE.reachSetInterval_subset_iUnion_of_step_enclosure`, `ODE.IsTrajectoryReachtube`,
  `ODE.isTrajectoryReachtube_of_step_confinement`,
  `ODE.IsTrajectoryReachtube.mem_iUnion_of_mem_Icc`.
- `ODE.ExceedsBloatingBound`, `ODE.IsUnsatBloating`, `ODE.IsEpsSatBloating`,
  `ODE.isUnsatBloating_iff`, `ODE.isUnsatBloating_or_isEpsSatBloating`,
  `ODE.exists_isUnsatBloating_of_bounded`, `ODE.exists_isUnsatBloating_family_of_bounded`,
  `ODE.halvedStep`, `ODE.exists_halvedStep_lt`, `ODE.exists_isWithinIstThreshold_halvedStep`.
- `ODE.selectMetric`, `ODE.selectMetric_cost_le`, `ODE.transpose_mul_self_selectMetric`,
  `ODE.isUnit_selectMetric`, `ODE.posDef_selectMetric`.
- `ODE.exists_isFlowSemigroup_nontrivial`, `ODE.exists_not_isFlowSemigroup_nontrivial`,
  `ODE.exists_isReachSetEnclosure_nontrivial`, `ODE.exists_not_isReachSetEnclosure_nontrivial`,
  `ODE.exists_isReachtube_nontrivial`, `ODE.exists_not_isReachtube_nontrivial`,
  `ODE.exists_isUnsatBloating_and_not_isUnsatBloating`,
  `ODE.exists_isEpsSatBloating_and_overlap`, `ODE.reachtube_weightedBall_witness_fin_two`.
-/

@[expose] public section

open Set

namespace ODE

/-! ## Flow Reach Sets and Semigroups -/

section FlowReachSets

variable {E : Type*}

/-- The point-time reachable set `φ t '' X₀` from initial set `X₀` under flow map `φ`. -/
def reachSetAt (φ : ℝ → E → E) (t : ℝ) (X₀ : Set E) : Set E := φ t '' X₀

/-- Defining equality for `reachSetAt`. -/
theorem reachSetAt_def (φ : ℝ → E → E) (t : ℝ) (X₀ : Set E) :
    reachSetAt φ t X₀ = φ t '' X₀ := rfl

/-- Membership characterization for `reachSetAt φ t X₀`. -/
@[grind =]
theorem mem_reachSetAt_iff {φ : ℝ → E → E} {t : ℝ} {X₀ : Set E} {y : E} :
    y ∈ reachSetAt φ t X₀ ↔ ∃ x ∈ X₀, φ t x = y := Iff.rfl

/-- The point-time reachable set from the empty initial set is empty. -/
@[simp, grind =]
theorem reachSetAt_empty (φ : ℝ → E → E) (t : ℝ) : reachSetAt φ t ∅ = ∅ := by
  simp [reachSetAt_def]

/-- The point-time reachable set from a singleton `{x}` equals `{φ t x}`. -/
@[simp, grind =]
theorem reachSetAt_singleton (φ : ℝ → E → E) (t : ℝ) (x : E) :
    reachSetAt φ t {x} = {φ t x} := by simp [reachSetAt_def]

/-- Monotonicity of `reachSetAt` in the initial set `X₀`. -/
theorem reachSetAt_mono {φ : ℝ → E → E} {t : ℝ} {X₀ Y₀ : Set E} (hXY : X₀ ⊆ Y₀) :
    reachSetAt φ t X₀ ⊆ reachSetAt φ t Y₀ := image_mono hXY

/-- Additivity of `reachSetAt` over initial-set unions. -/
theorem reachSetAt_union (φ : ℝ → E → E) (t : ℝ) (X₀ Y₀ : Set E) :
    reachSetAt φ t (X₀ ∪ Y₀) = reachSetAt φ t X₀ ∪ reachSetAt φ t Y₀ := image_union (φ t) X₀ Y₀

/-- The interval reachable set `⋃ t ∈ I, reachSetAt φ t X₀` over time set `I` from `X₀`. -/
def reachSetInterval (φ : ℝ → E → E) (I : Set ℝ) (X₀ : Set E) : Set E :=
  ⋃ t ∈ I, reachSetAt φ t X₀

/-- Defining equality for `reachSetInterval`. -/
theorem reachSetInterval_def (φ : ℝ → E → E) (I : Set ℝ) (X₀ : Set E) :
    reachSetInterval φ I X₀ = ⋃ t ∈ I, reachSetAt φ t X₀ := rfl

/-- Membership characterization for `reachSetInterval φ I X₀`. -/
@[grind =]
theorem mem_reachSetInterval_iff {φ : ℝ → E → E} {I : Set ℝ} {X₀ : Set E} {y : E} :
    y ∈ reachSetInterval φ I X₀ ↔ ∃ t ∈ I, ∃ x ∈ X₀, φ t x = y := by
  simp [reachSetInterval_def, mem_reachSetAt_iff]

/-- The interval reachable set over an empty time set is empty. -/
@[simp, grind =]
theorem reachSetInterval_empty (φ : ℝ → E → E) (X₀ : Set E) :
    reachSetInterval φ ∅ X₀ = ∅ := by simp [reachSetInterval_def]

/-- The interval reachable set from an empty initial set is empty. -/
@[simp, grind =]
theorem reachSetInterval_empty_set (φ : ℝ → E → E) (I : Set ℝ) :
    reachSetInterval φ I ∅ = ∅ := by simp [reachSetInterval_def]

/-- The interval reachable set over a singleton time `{t}` equals `reachSetAt φ t X₀`. -/
@[simp, grind =]
theorem reachSetInterval_singleton (φ : ℝ → E → E) (t : ℝ) (X₀ : Set E) :
    reachSetInterval φ {t} X₀ = reachSetAt φ t X₀ := by simp [reachSetInterval_def]

/-- Every point-time reach set at `t ∈ I` is contained in `reachSetInterval φ I X₀`. -/
theorem reachSetAt_subset_reachSetInterval {φ : ℝ → E → E} {I : Set ℝ} {t : ℝ} (ht : t ∈ I)
    (X₀ : Set E) : reachSetAt φ t X₀ ⊆ reachSetInterval φ I X₀ :=
  subset_biUnion_of_mem (u := fun s ↦ reachSetAt φ s X₀) ht

/-- Monotonicity of `reachSetInterval` in both the time set `I` and initial set `X₀`. -/
theorem reachSetInterval_mono {φ : ℝ → E → E} {I J : Set ℝ} {X₀ Y₀ : Set E}
    (hIJ : I ⊆ J) (hXY : X₀ ⊆ Y₀) :
    reachSetInterval φ I X₀ ⊆ reachSetInterval φ J Y₀ := fun _ hy ↦ by
  rcases mem_reachSetInterval_iff.mp hy with ⟨t, ht, x, hx, rfl⟩
  exact mem_reachSetInterval_iff.mpr ⟨t, hIJ ht, x, hXY hx, rfl⟩

/-- Union decomposition of `reachSetInterval` over time intervals. -/
theorem reachSetInterval_union (φ : ℝ → E → E) (I J : Set ℝ) (X₀ : Set E) :
    reachSetInterval φ (I ∪ J) X₀ = reachSetInterval φ I X₀ ∪ reachSetInterval φ J X₀ := by
  ext y; simp only [mem_reachSetInterval_iff, mem_union]
  exact ⟨fun ⟨t, ht, x, hx, h⟩ ↦ ht.imp (fun hI ↦ ⟨t, hI, x, hx, h⟩) (fun hJ ↦ ⟨t, hJ, x, hx, h⟩),
    fun h ↦ h.elim (fun ⟨t, ht, x, hx, hy⟩ ↦ ⟨t, Or.inl ht, x, hx, hy⟩)
      (fun ⟨t, ht, x, hx, hy⟩ ↦ ⟨t, Or.inr ht, x, hx, hy⟩)⟩

/-- Indexed union decomposition of `reachSetInterval`. -/
theorem reachSetInterval_iUnion {ι : Type*} (φ : ℝ → E → E) (I : ι → Set ℝ) (X₀ : Set E) :
    reachSetInterval φ (⋃ i, I i) X₀ = ⋃ i, reachSetInterval φ (I i) X₀ := by
  ext y; simp only [mem_reachSetInterval_iff, mem_iUnion]
  exact ⟨fun ⟨t, ⟨i, hi⟩, x, hx, h⟩ ↦ ⟨i, t, hi, x, hx, h⟩,
    fun ⟨i, t, hi, x, hx, h⟩ ↦ ⟨t, ⟨i, hi⟩, x, hx, h⟩⟩

/-- Predicate asserting that `φ : ℝ → E → E` is an autonomous additive flow semigroup:
`φ 0 = id` and `φ (s + t) x = φ t (φ s x)`. -/
def IsFlowSemigroup (φ : ℝ → E → E) : Prop :=
  (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ t (φ s x))

/-- Defining equality for `IsFlowSemigroup`. -/
theorem isFlowSemigroup_def (φ : ℝ → E → E) :
    IsFlowSemigroup φ = ((∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ t (φ s x))) := rfl

/-- Characterization of `IsFlowSemigroup φ` by identity at `0` and additivity in time. -/
@[grind =]
theorem isFlowSemigroup_iff {φ : ℝ → E → E} :
    IsFlowSemigroup φ ↔ (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ t (φ s x)) := Iff.rfl

/-- A flow semigroup fixes every state at time `0`. -/
theorem IsFlowSemigroup.zero {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (x : E) :
    φ 0 x = x := hφ.1 x

/-- Semigroup time-addition law `φ (s + t) x = φ t (φ s x)` for `IsFlowSemigroup φ`. -/
theorem IsFlowSemigroup.add {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (s t : ℝ) (x : E) :
    φ (s + t) x = φ t (φ s x) := hφ.2 s t x

/-- Under `IsFlowSemigroup φ`, the point-time reach set at `t = 0` equals `X₀`. -/
theorem reachSetAt_zero {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (X₀ : Set E) :
    reachSetAt φ 0 X₀ = X₀ := by ext y; simp [mem_reachSetAt_iff, hφ.zero]

/-- Under `IsFlowSemigroup φ`, point-time reach sets satisfy the semigroup composition law
`reachSetAt φ (s + t) X₀ = reachSetAt φ t (reachSetAt φ s X₀)`. -/
theorem reachSetAt_add {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (s t : ℝ) (X₀ : Set E) :
    reachSetAt φ (s + t) X₀ = reachSetAt φ t (reachSetAt φ s X₀) := by
  ext y; simp only [mem_reachSetAt_iff]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨φ s x, ⟨x, hx, rfl⟩, h ▸ (hφ.add s t x).symm⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h ▸ hφ.add s t x⟩⟩

/-- Under `IsFlowSemigroup φ`, shifting any time set `I` by `t₀` shifts the initial set to
`reachSetAt φ t₀ X₀`. -/
theorem reachSetInterval_image_add_left {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (t₀ : ℝ)
    (I : Set ℝ) (X₀ : Set E) :
    reachSetInterval φ ((t₀ + ·) '' I) X₀ = reachSetInterval φ I (reachSetAt φ t₀ X₀) := by
  ext y; simp only [mem_reachSetInterval_iff, mem_image, mem_reachSetAt_iff]
  exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, x, hx, h⟩ ↦ ⟨s, hs, φ t₀ x, ⟨x, hx, rfl⟩, h ▸ (hφ.add t₀ s x).symm⟩,
    fun ⟨s, hs, _, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨t₀ + s, ⟨s, hs, rfl⟩, x, hx, h ▸ hφ.add t₀ s x⟩⟩

/-- Time-shift identity for closed intervals under `IsFlowSemigroup`:
`reachSetInterval φ (Icc t₀ (t₀ + h)) X₀ = reachSetInterval φ (Icc 0 h) (reachSetAt φ t₀ X₀)`. -/
theorem reachSetInterval_shift {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (t₀ h : ℝ) (X₀ : Set E) :
    reachSetInterval φ (Icc t₀ (t₀ + h)) X₀ =
      reachSetInterval φ (Icc 0 h) (reachSetAt φ t₀ X₀) := by
  rw [← reachSetInterval_image_add_left hφ t₀ (Icc 0 h) X₀, image_const_add_Icc, add_zero]

/-- Arbitrary-endpoint closed-interval shift identity under `IsFlowSemigroup`:
`reachSetInterval φ (Icc t₁ t₂) X₀ = reachSetInterval φ (Icc 0 (t₂ - t₁)) (reachSetAt φ t₁ X₀)`. -/
theorem reachSetInterval_Icc_eq_shift {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (t₁ t₂ : ℝ)
    (X₀ : Set E) :
    reachSetInterval φ (Icc t₁ t₂) X₀ =
      reachSetInterval φ (Icc 0 (t₂ - t₁)) (reachSetAt φ t₁ X₀) := by
  simpa only [add_sub_cancel] using reachSetInterval_shift hφ t₁ (t₂ - t₁) X₀

end FlowReachSets

/-! ## Reach Set Enclosures, Gradient Enclosures, and Interval Matrices -/

section ReachEnclosures

variable {E : Type*}

/-- Predicate asserting that `R` encloses the interval reachable set of `φ` on `I` from `X₀`. -/
def IsReachSetEnclosure (φ : ℝ → E → E) (I : Set ℝ) (X₀ R : Set E) : Prop :=
  reachSetInterval φ I X₀ ⊆ R

/-- Defining equality for `IsReachSetEnclosure`. -/
theorem isReachSetEnclosure_def (φ : ℝ → E → E) (I : Set ℝ) (X₀ R : Set E) :
    IsReachSetEnclosure φ I X₀ R = (reachSetInterval φ I X₀ ⊆ R) := rfl

/-- Characterization of `IsReachSetEnclosure` as interval reach-set inclusion. -/
@[simp, grind =]
theorem isReachSetEnclosure_iff {φ : ℝ → E → E} {I : Set ℝ} {X₀ R : Set E} :
    IsReachSetEnclosure φ I X₀ R ↔ reachSetInterval φ I X₀ ⊆ R := Iff.rfl

/-- Monotonicity of `IsReachSetEnclosure` (antitone in `I` and `X₀`, monotone in `R`). -/
theorem IsReachSetEnclosure.mono {φ : ℝ → E → E} {I₁ I₂ : Set ℝ} {X₁ X₂ R₁ R₂ : Set E}
    (h : IsReachSetEnclosure φ I₂ X₂ R₂) (hI : I₁ ⊆ I₂) (hX : X₁ ⊆ X₂) (hR : R₂ ⊆ R₁) :
    IsReachSetEnclosure φ I₁ X₁ R₁ := (reachSetInterval_mono hI hX).trans (h.trans hR)

/-- Every trajectory point `φ t x` with `t ∈ I` and `x ∈ X₀` belongs to an enclosure `R`. -/
theorem IsReachSetEnclosure.mem {φ : ℝ → E → E} {I : Set ℝ} {X₀ R : Set E}
    (h : IsReachSetEnclosure φ I X₀ R) {t : ℝ} (ht : t ∈ I) {x : E} (hx : x ∈ X₀) :
    φ t x ∈ R := h (mem_reachSetInterval_iff.mpr ⟨t, ht, x, hx, rfl⟩)

/-- Every point-time reach set at `t ∈ I` is contained in an interval enclosure `R`. -/
theorem IsReachSetEnclosure.reachSetAt_subset {φ : ℝ → E → E} {I : Set ℝ} {X₀ R : Set E}
    (h : IsReachSetEnclosure φ I X₀ R) {t : ℝ} (ht : t ∈ I) :
    reachSetAt φ t X₀ ⊆ R := (reachSetAt_subset_reachSetInterval ht X₀).trans h

/-- The union of interval enclosures over `I₁` and `I₂` encloses `I₁ ∪ I₂`. -/
theorem IsReachSetEnclosure.union {φ : ℝ → E → E} {I₁ I₂ : Set ℝ} {X₀ R₁ R₂ : Set E}
    (h₁ : IsReachSetEnclosure φ I₁ X₀ R₁) (h₂ : IsReachSetEnclosure φ I₂ X₀ R₂) :
    IsReachSetEnclosure φ (I₁ ∪ I₂) X₀ (R₁ ∪ R₂) := by
  rw [isReachSetEnclosure_iff, reachSetInterval_union]; exact union_subset_union h₁ h₂

/-- Shift equivalence for `IsReachSetEnclosure` under `IsFlowSemigroup`. -/
theorem isReachSetEnclosure_shift {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ) (t₀ h : ℝ)
    (X₀ R : Set E) :
    IsReachSetEnclosure φ (Icc t₀ (t₀ + h)) X₀ R ↔
      IsReachSetEnclosure φ (Icc 0 h) (reachSetAt φ t₀ X₀) R := by
  rw [isReachSetEnclosure_iff, isReachSetEnclosure_iff, reachSetInterval_shift hφ]

end ReachEnclosures

section IntervalMatrices

variable {m n : Type*}

/-- Entrywise interval matrix enclosure: every `M ∈ S` lies entrywise in `[L, U]`. -/
def IsMatrixIntervalEnclosure (L U : Matrix m n ℝ) (S : Set (Matrix m n ℝ)) : Prop :=
  ∀ M ∈ S, ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j

/-- Defining equality for `IsMatrixIntervalEnclosure`. -/
theorem isMatrixIntervalEnclosure_def (L U : Matrix m n ℝ) (S : Set (Matrix m n ℝ)) :
    IsMatrixIntervalEnclosure L U S = (∀ M ∈ S, ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j) := rfl

/-- Entrywise characterization of `IsMatrixIntervalEnclosure L U S`. -/
@[grind =]
theorem isMatrixIntervalEnclosure_iff {L U : Matrix m n ℝ} {S : Set (Matrix m n ℝ)} :
    IsMatrixIntervalEnclosure L U S ↔ ∀ M ∈ S, ∀ i j, L i j ≤ M i j ∧ M i j ≤ U i j := Iff.rfl

/-- Monotonicity of `IsMatrixIntervalEnclosure` under box widening and set shrinking. -/
theorem IsMatrixIntervalEnclosure.mono {L₁ L₂ U₁ U₂ : Matrix m n ℝ} {S₁ S₂ : Set (Matrix m n ℝ)}
    (h : IsMatrixIntervalEnclosure L₁ U₁ S₁) (hS : S₂ ⊆ S₁)
    (hL : ∀ i j, L₂ i j ≤ L₁ i j) (hU : ∀ i j, U₁ i j ≤ U₂ i j) :
    IsMatrixIntervalEnclosure L₂ U₂ S₂ := fun M hM i j ↦
  ⟨(hL i j).trans (h M (hS hM) i j).1, (h M (hS hM) i j).2.trans (hU i j)⟩

/-- Entrywise midpoint `(1 / 2 : ℝ) • (L + U)` of an interval matrix `[L, U]`. -/
noncomputable def matrixIntervalMid (L U : Matrix m n ℝ) : Matrix m n ℝ :=
  (1 / 2 : ℝ) • (L + U)

/-- Defining equality for `matrixIntervalMid`. -/
theorem matrixIntervalMid_def (L U : Matrix m n ℝ) :
    matrixIntervalMid L U = (1 / 2 : ℝ) • (L + U) := rfl

/-- Entrywise formula for `matrixIntervalMid L U`. -/
@[simp, grind =]
theorem matrixIntervalMid_apply (L U : Matrix m n ℝ) (i : m) (j : n) :
    matrixIntervalMid L U i j = (1 / 2 : ℝ) * (L i j + U i j) := rfl

/-- The midpoint of a degenerate interval matrix `[A, A]` equals `A`. -/
@[simp, grind =]
theorem matrixIntervalMid_self (A : Matrix m n ℝ) : matrixIntervalMid A A = A := by
  ext i j; simp only [matrixIntervalMid_apply]; ring

/-- Entrywise radius `(1 / 2 : ℝ) • (U - L)` of an interval matrix `[L, U]`. -/
noncomputable def matrixIntervalRad (L U : Matrix m n ℝ) : Matrix m n ℝ :=
  (1 / 2 : ℝ) • (U - L)

/-- Defining equality for `matrixIntervalRad`. -/
theorem matrixIntervalRad_def (L U : Matrix m n ℝ) :
    matrixIntervalRad L U = (1 / 2 : ℝ) • (U - L) := rfl

/-- Entrywise formula for `matrixIntervalRad L U`. -/
@[simp, grind =]
theorem matrixIntervalRad_apply (L U : Matrix m n ℝ) (i : m) (j : n) :
    matrixIntervalRad L U i j = (1 / 2 : ℝ) * (U i j - L i j) := rfl

/-- Adding the midpoint and radius of `[L, U]` recovers the upper bound `U`. -/
@[simp, grind =]
theorem matrixIntervalMid_add_matrixIntervalRad (L U : Matrix m n ℝ) :
    matrixIntervalMid L U + matrixIntervalRad L U = U := by
  ext i j; simp only [Matrix.add_apply, matrixIntervalMid_apply, matrixIntervalRad_apply]; ring

/-- Subtracting the radius from the midpoint of `[L, U]` recovers the lower bound `L`. -/
@[simp, grind =]
theorem matrixIntervalMid_sub_matrixIntervalRad (L U : Matrix m n ℝ) :
    matrixIntervalMid L U - matrixIntervalRad L U = L := by
  ext i j; simp only [Matrix.sub_apply, matrixIntervalMid_apply, matrixIntervalRad_apply]; ring

/-- When `L ≤ U` entrywise, `matrixIntervalMid L U` lies entrywise inside `[L, U]`. -/
theorem matrixIntervalMid_mem_of_le {L U : Matrix m n ℝ} (h : ∀ i j, L i j ≤ U i j) (i : m)
    (j : n) : L i j ≤ matrixIntervalMid L U i j ∧ matrixIntervalMid L U i j ≤ U i j := by
  rw [matrixIntervalMid_apply]; have hij := h i j; constructor <;> linarith

/-- When `L ≤ U` entrywise, `matrixIntervalRad L U` has nonnegative entries. -/
theorem matrixIntervalRad_nonneg {L U : Matrix m n ℝ} (h : ∀ i j, L i j ≤ U i j) (i : m) (j : n) :
    0 ≤ matrixIntervalRad L U i j := by rw [matrixIntervalRad_apply]; linarith [h i j]

/-- Entrywise perturbation bound: for `M ∈ S` under `IsMatrixIntervalEnclosure L U S`,
`|M i j - matrixIntervalMid L U i j| ≤ matrixIntervalRad L U i j`. -/
theorem sub_matrixIntervalMid_abs_le {L U : Matrix m n ℝ} {S : Set (Matrix m n ℝ)}
    (hS : IsMatrixIntervalEnclosure L U S) {M : Matrix m n ℝ} (hM : M ∈ S) (i : m) (j : n) :
    |M i j - matrixIntervalMid L U i j| ≤ matrixIntervalRad L U i j := by
  rcases hS M hM i j with ⟨hlo, hhi⟩
  rw [matrixIntervalMid_apply, matrixIntervalRad_apply, abs_le]
  constructor <;> linarith

end IntervalMatrices

section MatrixOpNormAndGradientEnclosure

open scoped Matrix Matrix.Norms.L2Operator

/-- Entrywise-absolute dominance implies Euclidean `ℓ₂` operator-norm dominance:
if `∀ i j, |A i j| ≤ B i j`, then `‖A‖ ≤ ‖B‖`. -/
theorem l2_opNorm_le_of_abs_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n ℝ} (hAB : ∀ i j, |A i j| ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  let absX : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ |x j|)
  have habsX : ‖absX‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp only [absX, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, abs_abs]
  have hsq : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap A) x‖ ^ 2 ≤
      ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap B) absX‖ ^ 2 := by
    simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hA_i : ((Matrix.toEuclideanLin A) x).ofLp i = (A *ᵥ x.ofLp) i :=
      congrArg (fun y : EuclideanSpace ℝ m ↦ y i) (Matrix.toLpLin_apply (p := 2) (q := 2) A x)
    have hB_i : ((Matrix.toEuclideanLin B) absX).ofLp i = (B *ᵥ absX.ofLp) i :=
      congrArg (fun y : EuclideanSpace ℝ m ↦ y i) (Matrix.toLpLin_apply (p := 2) (q := 2) B absX)
    have hrow : |(A *ᵥ x.ofLp) i| ≤ (B *ᵥ absX.ofLp) i := by
      calc |(A *ᵥ x.ofLp) i|
          = |∑ j : n, A i j * x j| := by rw [Matrix.mulVec_apply_eq_sum]
        _ ≤ ∑ j : n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |A i j| * |x j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j : n, B i j * |x j| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
        _ = (B *ᵥ absX.ofLp) i := by rw [Matrix.mulVec_apply_eq_sum]
    rw [hA_i, hB_i, ← sq_abs ((A *ᵥ x.ofLp) i)]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hrow)).mpr hrow
  calc ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap A) x‖
      ≤ ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap B) absX‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    _ ≤ ‖B‖ * ‖absX‖ := by rw [Matrix.l2_opNorm_def B]; exact ContinuousLinearMap.le_opNorm _ absX
    _ = ‖B‖ * ‖x‖ := by rw [habsX]

/-- Operator-norm bound on the midpoint perturbation `M - matrixIntervalMid L U` for `M ∈ S`
enclosed by `[L, U]`. -/
theorem l2_opNorm_sub_matrixIntervalMid_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {L U : Matrix m n ℝ} {S : Set (Matrix m n ℝ)} (hS : IsMatrixIntervalEnclosure L U S)
    {M : Matrix m n ℝ} (hM : M ∈ S) :
    ‖M - matrixIntervalMid L U‖ ≤ ‖matrixIntervalRad L U‖ :=
  l2_opNorm_le_of_abs_le fun i j ↦ by
    simpa only [Matrix.sub_apply] using sub_matrixIntervalMid_abs_le hS hM i j

/-- Two-pass operator-norm enclosure bound `‖M‖ ≤ ‖matrixIntervalMid L U‖ + ‖matrixIntervalRad L U‖`
for any `M ∈ S` enclosed by `[L, U]`. -/
theorem l2_opNorm_le_matrixIntervalMid_add_rad {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {L U : Matrix m n ℝ} {S : Set (Matrix m n ℝ)} (hS : IsMatrixIntervalEnclosure L U S)
    {M : Matrix m n ℝ} (hM : M ∈ S) :
    ‖M‖ ≤ ‖matrixIntervalMid L U‖ + ‖matrixIntervalRad L U‖ := by
  have hdec : M = matrixIntervalMid L U + (M - matrixIntervalMid L U) :=
    (add_sub_cancel _ _).symm
  have htri : ‖M‖ ≤ ‖matrixIntervalMid L U‖ + ‖M - matrixIntervalMid L U‖ := by
    conv_lhs => rw [hdec]
    exact norm_add_le _ _
  exact htri.trans (add_le_add_right (l2_opNorm_sub_matrixIntervalMid_le hS hM) _)

/-- Subadditivity of `Matrix.stretchingFactor` in the deformation gradient argument. -/
theorem stretchingFactor_add_le {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A₁ F₀ ΔF : Matrix n n ℝ) :
    Matrix.stretchingFactor A₀ A₁ (F₀ + ΔF) ≤
      Matrix.stretchingFactor A₀ A₁ F₀ + Matrix.stretchingFactor A₀ A₁ ΔF := by
  rw [Matrix.stretchingFactor_def, Matrix.stretchingFactor_def, Matrix.stretchingFactor_def,
    Matrix.mul_add, Matrix.add_mul]
  exact norm_add_le _ _

/-- Two-pass midpoint-plus-perturbation bound for `Matrix.stretchingFactor` over an interval matrix
enclosure `[L, U]`. -/
theorem stretchingFactor_le_matrixIntervalMid_add_rad {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A₁ : Matrix n n ℝ) {L U : Matrix n n ℝ} {S : Set (Matrix n n ℝ)}
    (hS : IsMatrixIntervalEnclosure L U S) {F : Matrix n n ℝ} (hF : F ∈ S) :
    Matrix.stretchingFactor A₀ A₁ F ≤
      Matrix.stretchingFactor A₀ A₁ (matrixIntervalMid L U) +
        ‖A₁‖ * ‖matrixIntervalRad L U‖ * ‖A₀⁻¹‖ := by
  have hdec : F = matrixIntervalMid L U + (F - matrixIntervalMid L U) :=
    (add_sub_cancel _ _).symm
  have hpert : Matrix.stretchingFactor A₀ A₁ (F - matrixIntervalMid L U) ≤
      ‖A₁‖ * ‖matrixIntervalRad L U‖ * ‖A₀⁻¹‖ := by
    rw [Matrix.stretchingFactor_def]
    calc ‖A₁ * (F - matrixIntervalMid L U) * A₀⁻¹‖
        ≤ ‖A₁ * (F - matrixIntervalMid L U)‖ * ‖A₀⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖A₁‖ * ‖F - matrixIntervalMid L U‖) * ‖A₀⁻¹‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ‖A₁‖ * ‖matrixIntervalRad L U‖ * ‖A₀⁻¹‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (l2_opNorm_sub_matrixIntervalMid_le hS hF) (norm_nonneg _))
            (norm_nonneg _)
  have htri : Matrix.stretchingFactor A₀ A₁ F ≤
      Matrix.stretchingFactor A₀ A₁ (matrixIntervalMid L U) +
        Matrix.stretchingFactor A₀ A₁ (F - matrixIntervalMid L U) := by
    conv_lhs => rw [hdec]
    exact stretchingFactor_add_le _ _ _ _
  linarith

/-- Predicate asserting that `S` encloses the Euclidean deformation matrix
`Matrix.deformationMatrix χ x` for every `x ∈ X`. -/
def IsGradientEnclosure {n : Type*} [Fintype n] [DecidableEq n]
    (χ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (X : Set (EuclideanSpace ℝ n))
    (S : Set (Matrix n n ℝ)) : Prop :=
  ∀ x ∈ X, Matrix.deformationMatrix χ x ∈ S

/-- Defining equality for `IsGradientEnclosure`. -/
theorem isGradientEnclosure_def {n : Type*} [Fintype n] [DecidableEq n]
    (χ : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (X : Set (EuclideanSpace ℝ n))
    (S : Set (Matrix n n ℝ)) :
    IsGradientEnclosure χ X S = (∀ x ∈ X, Matrix.deformationMatrix χ x ∈ S) := rfl

/-- Pointwise characterization of `IsGradientEnclosure χ X S`. -/
@[grind =]
theorem isGradientEnclosure_iff {n : Type*} [Fintype n] [DecidableEq n]
    {χ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {X : Set (EuclideanSpace ℝ n)}
    {S : Set (Matrix n n ℝ)} :
    IsGradientEnclosure χ X S ↔ ∀ x ∈ X, Matrix.deformationMatrix χ x ∈ S := Iff.rfl

/-- Monotonicity of `IsGradientEnclosure` (antitone in `X`, monotone in `S`). -/
theorem IsGradientEnclosure.mono {n : Type*} [Fintype n] [DecidableEq n]
    {χ : EuclideanSpace ℝ n → EuclideanSpace ℝ n} {X₁ X₂ : Set (EuclideanSpace ℝ n)}
    {S₁ S₂ : Set (Matrix n n ℝ)} (h : IsGradientEnclosure χ X₂ S₂)
    (hX : X₁ ⊆ X₂) (hS : S₂ ⊆ S₁) : IsGradientEnclosure χ X₁ S₁ :=
  fun x hx ↦ hS (h x (hX hx))

/-- Weighted-ball discrete-time reachability enclosure from `IsGradientEnclosure` and a
stretching-factor bound on `S`. -/
theorem reachSetAt_subset_weightedClosedBall_of_isGradientEnclosure
    {n : Type*} [Fintype n] [DecidableEq n]
    {M₀ M₁ A₀ A₁ : Matrix n n ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁)
    (hA₀ : IsUnit A₀) (φ : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t : ℝ)
    {x₀ : EuclideanSpace ℝ n} {δ₀ Λ : ℝ} {S : Set (Matrix n n ℝ)}
    (hΛ : 0 ≤ Λ) (hDiff : DifferentiableOn ℝ (φ t) (Matrix.weightedClosedBall M₀ x₀ δ₀))
    (hGrad : IsGradientEnclosure (φ t) (Matrix.weightedClosedBall M₀ x₀ δ₀) S)
    (hBound : ∀ F ∈ S, Matrix.stretchingFactor A₀ A₁ F ≤ Λ) :
    reachSetAt φ t (Matrix.weightedClosedBall M₀ x₀ δ₀) ⊆
      Matrix.weightedClosedBall M₁ (φ t x₀) (Λ * δ₀) := by
  rintro _ ⟨x, hx, rfl⟩
  refine Matrix.mem_weightedClosedBall_of_gradientEnclosure hM₀ hM₁ hA₀ hΛ hDiff (fun z hz ↦ ?_)
    hBound hx
  rw [← Matrix.deformationMatrix_def]
  exact hGrad z hz

end MatrixOpNormAndGradientEnclosure

/-! ## Multi-Step Reachtubes and Trajectory-Family Enclosures -/

section Reachtubes

variable {E : Type*}

/-- Predicate asserting that `(t, R)` is an `N`-step reachtube for `φ` starting from `X₀`:
for every `k < N`, `reachSetInterval φ (Icc (t k) (t (k + 1))) X₀ ⊆ R k`. -/
def IsReachtube (φ : ℝ → E → E) (X₀ : Set E) (t : ℕ → ℝ) (R : ℕ → Set E) (N : ℕ) : Prop :=
  ∀ k < N, reachSetInterval φ (Icc (t k) (t (k + 1))) X₀ ⊆ R k

/-- Defining equality for `IsReachtube`. -/
theorem isReachtube_def (φ : ℝ → E → E) (X₀ : Set E) (t : ℕ → ℝ) (R : ℕ → Set E) (N : ℕ) :
    IsReachtube φ X₀ t R N =
      (∀ k < N, reachSetInterval φ (Icc (t k) (t (k + 1))) X₀ ⊆ R k) := rfl

/-- Stepwise characterization of `IsReachtube φ X₀ t R N`. -/
@[grind =]
theorem isReachtube_iff {φ : ℝ → E → E} {X₀ : Set E} {t : ℕ → ℝ} {R : ℕ → Set E} {N : ℕ} :
    IsReachtube φ X₀ t R N ↔ ∀ k < N, reachSetInterval φ (Icc (t k) (t (k + 1))) X₀ ⊆ R k :=
  Iff.rfl

/-- Every time grid `t` and tube family `R` form a `0`-step reachtube vacuously. -/
theorem isReachtube_zero (φ : ℝ → E → E) (X₀ : Set E) (t : ℕ → ℝ) (R : ℕ → Set E) :
    IsReachtube φ X₀ t R 0 := by simp [isReachtube_iff]

/-- Shrinking the initial set preserves `IsReachtube`. -/
theorem IsReachtube.mono_init {φ : ℝ → E → E} {X₀ Y₀ : Set E} {t : ℕ → ℝ} {R : ℕ → Set E}
    {N : ℕ} (h : IsReachtube φ X₀ t R N) (hYX : Y₀ ⊆ X₀) : IsReachtube φ Y₀ t R N :=
  fun k hk ↦ (reachSetInterval_mono Subset.rfl hYX).trans (h k hk)

/-- Enlarging the step enclosure sets preserves `IsReachtube`. -/
theorem IsReachtube.mono_sets {φ : ℝ → E → E} {X₀ : Set E} {t : ℕ → ℝ} {R R' : ℕ → Set E}
    {N : ℕ} (h : IsReachtube φ X₀ t R N) (hRR' : ∀ k < N, R k ⊆ R' k) :
    IsReachtube φ X₀ t R' N := fun k hk ↦ (h k hk).trans (hRR' k hk)

/-- Truncating an `N`-step reachtube to `M ≤ N` steps yields an `M`-step reachtube. -/
theorem IsReachtube.truncate {φ : ℝ → E → E} {X₀ : Set E} {t : ℕ → ℝ} {R : ℕ → Set E}
    {M N : ℕ} (h : IsReachtube φ X₀ t R N) (hMN : M ≤ N) : IsReachtube φ X₀ t R M :=
  fun k hk ↦ h k (lt_of_lt_of_le hk hMN)

private lemma exists_mem_Icc_of_monotone_grid :
    ∀ {N : ℕ}, 0 < N → ∀ {t : ℕ → ℝ}, (∀ k < N, t k ≤ t (k + 1)) →
      ∀ {τ : ℝ}, τ ∈ Icc (t 0) (t N) → ∃ k < N, τ ∈ Icc (t k) (t (k + 1))
  | 0, hN, _, _, _, _ => absurd hN (Nat.lt_irrefl 0)
  | m + 1, _, t, hmono, τ, hτ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, zero_lt_one, hτ⟩
    · rcases le_or_gt τ (t m) with hle | hgt
      · obtain ⟨k, hk, hmem⟩ := exists_mem_Icc_of_monotone_grid hm
          (fun k hk ↦ hmono k (Nat.lt_succ_of_lt hk)) ⟨hτ.1, hle⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, hmem⟩
      · exact ⟨m, Nat.lt_succ_self m, ⟨hgt.le, hτ.2⟩⟩

/-- Global horizon coverage: if `0 < N` and the time grid `t` is nondecreasing on `0..N`, any
`N`-step reachtube covers `reachSetInterval φ (Icc (t 0) (t N)) X₀`. -/
theorem IsReachtube.reachSetInterval_subset_iUnion {φ : ℝ → E → E} {X₀ : Set E} {t : ℕ → ℝ}
    {R : ℕ → Set E} {N : ℕ} (hrt : IsReachtube φ X₀ t R N) (hN : 0 < N)
    (hmono : ∀ k < N, t k ≤ t (k + 1)) :
    reachSetInterval φ (Icc (t 0) (t N)) X₀ ⊆ ⋃ k < N, R k := by
  rintro y hy
  rcases mem_reachSetInterval_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
  obtain ⟨k, hk, hτk⟩ := exists_mem_Icc_of_monotone_grid hN hmono hτ
  exact mem_iUnion₂.mpr ⟨k, hk, hrt k hk (mem_reachSetInterval_iff.mpr ⟨τ, hτk, x, hx, rfl⟩)⟩

/-- Inductive discrete-time invariant propagation under `IsFlowSemigroup`:
if `t 0 = 0`, `X₀ ⊆ S 0`, and `reachSetAt φ (t (k + 1) - t k) (S k) ⊆ S (k + 1)` for `k < N`,
then `reachSetAt φ (t k) X₀ ⊆ S k` for all `k ≤ N`. -/
theorem reachSetAt_subset_of_step_enclosure {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ)
    {X₀ : Set E} {t : ℕ → ℝ} {S : ℕ → Set E} {N : ℕ} (ht0 : t 0 = 0) (hinit : X₀ ⊆ S 0)
    (hend : ∀ k < N, reachSetAt φ (t (k + 1) - t k) (S k) ⊆ S (k + 1)) :
    ∀ k ≤ N, reachSetAt φ (t k) X₀ ⊆ S k := by
  intro k hk
  induction k with
  | zero => rw [ht0, reachSetAt_zero hφ]; exact hinit
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    rw [show t (k + 1) = t k + (t (k + 1) - t k) by ring, reachSetAt_add hφ]
    exact (reachSetAt_mono (ih (Nat.le_of_lt hklt))).trans (hend k hklt)

/-- **Multi-step reachtube composition theorem**: under `IsFlowSemigroup φ`, `t 0 = 0`,
`X₀ ⊆ S 0`, step enclosures `reachSetInterval φ (Icc 0 (t (k + 1) - t k)) (S k) ⊆ R k`, and
discrete end-of-step enclosures `reachSetAt φ (t (k + 1) - t k) (S k) ⊆ S (k + 1)`, `(t, R)` is
an `N`-step reachtube for `φ` from `X₀`. -/
theorem isReachtube_of_step_enclosure {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ)
    {X₀ : Set E} {t : ℕ → ℝ} {S R : ℕ → Set E} {N : ℕ} (ht0 : t 0 = 0) (hinit : X₀ ⊆ S 0)
    (hstep : ∀ k < N, reachSetInterval φ (Icc 0 (t (k + 1) - t k)) (S k) ⊆ R k)
    (hend : ∀ k < N, reachSetAt φ (t (k + 1) - t k) (S k) ⊆ S (k + 1)) :
    IsReachtube φ X₀ t R N := fun k hk ↦ by
  have hSk := reachSetAt_subset_of_step_enclosure hφ ht0 hinit hend k (Nat.le_of_lt hk)
  rw [reachSetInterval_Icc_eq_shift hφ]
  exact (reachSetInterval_mono Subset.rfl hSk).trans (hstep k hk)

/-- Horizon union inclusion for multi-step composed reachtubes when `0 < N` and `t` is monotone. -/
theorem reachSetInterval_subset_iUnion_of_step_enclosure {φ : ℝ → E → E} (hφ : IsFlowSemigroup φ)
    {X₀ : Set E} {t : ℕ → ℝ} {S R : ℕ → Set E} {N : ℕ} (hN : 0 < N) (ht0 : t 0 = 0)
    (hmono : ∀ k < N, t k ≤ t (k + 1)) (hinit : X₀ ⊆ S 0)
    (hstep : ∀ k < N, reachSetInterval φ (Icc 0 (t (k + 1) - t k)) (S k) ⊆ R k)
    (hend : ∀ k < N, reachSetAt φ (t (k + 1) - t k) (S k) ⊆ S (k + 1)) :
    reachSetInterval φ (Icc 0 (t N)) X₀ ⊆ ⋃ k < N, R k := by
  rw [← ht0]
  exact (isReachtube_of_step_enclosure hφ ht0 hinit hstep hend).reachSetInterval_subset_iUnion
    hN hmono

/-- Trajectory-level reachtube predicate for non-autonomous solution curves `γ : ℝ → E`:
on every step `k < N`, `γ τ ∈ R k` for all `τ ∈ Icc (t k) (t (k + 1))`. -/
def IsTrajectoryReachtube (γ : ℝ → E) (t : ℕ → ℝ) (R : ℕ → Set E) (N : ℕ) : Prop :=
  ∀ k < N, ∀ τ ∈ Icc (t k) (t (k + 1)), γ τ ∈ R k

/-- Defining equality for `IsTrajectoryReachtube`. -/
theorem isTrajectoryReachtube_def (γ : ℝ → E) (t : ℕ → ℝ) (R : ℕ → Set E) (N : ℕ) :
    IsTrajectoryReachtube γ t R N =
      (∀ k < N, ∀ τ ∈ Icc (t k) (t (k + 1)), γ τ ∈ R k) := rfl

/-- Stepwise characterization of `IsTrajectoryReachtube γ t R N`. -/
@[grind =]
theorem isTrajectoryReachtube_iff {γ : ℝ → E} {t : ℕ → ℝ} {R : ℕ → Set E} {N : ℕ} :
    IsTrajectoryReachtube γ t R N ↔ ∀ k < N, ∀ τ ∈ Icc (t k) (t (k + 1)), γ τ ∈ R k := Iff.rfl

/-- Every time grid `t` and tube family `R` form a `0`-step trajectory reachtube vacuously. -/
theorem isTrajectoryReachtube_zero (γ : ℝ → E) (t : ℕ → ℝ) (R : ℕ → Set E) :
    IsTrajectoryReachtube γ t R 0 := by simp [isTrajectoryReachtube_iff]

/-- Equivalence between `IsReachtube` for a flow `φ` and pointwise `IsTrajectoryReachtube` over
all initial states `x₀ ∈ X₀`. -/
theorem isReachtube_iff_forall_isTrajectoryReachtube {φ : ℝ → E → E} {X₀ : Set E}
    {t : ℕ → ℝ} {R : ℕ → Set E} {N : ℕ} :
    IsReachtube φ X₀ t R N ↔ ∀ x₀ ∈ X₀, IsTrajectoryReachtube (fun τ ↦ φ τ x₀) t R N :=
  ⟨fun h x₀ hx₀ k hk τ hτ ↦ h k hk (mem_reachSetInterval_iff.mpr ⟨τ, hτ, x₀, hx₀, rfl⟩),
    fun h k hk _ hy ↦ by
      rcases mem_reachSetInterval_iff.mp hy with ⟨τ, hτ, x₀, hx₀, rfl⟩
      exact h x₀ hx₀ k hk τ hτ⟩

/-- Horizon union coverage for a trajectory reachtube when `0 < N` and `t` is nondecreasing. -/
theorem IsTrajectoryReachtube.mem_iUnion_of_mem_Icc {γ : ℝ → E} {t : ℕ → ℝ} {R : ℕ → Set E}
    {N : ℕ} (hγ : IsTrajectoryReachtube γ t R N) (hN : 0 < N)
    (hmono : ∀ k < N, t k ≤ t (k + 1)) {τ : ℝ} (hτ : τ ∈ Icc (t 0) (t N)) :
    γ τ ∈ ⋃ k < N, R k := by
  obtain ⟨k, hk, hτk⟩ := exists_mem_Icc_of_monotone_grid hN hmono hτ
  exact mem_iUnion₂.mpr ⟨k, hk, hγ k hk τ hτk⟩

/-- Inductive discrete-time checkpoint membership for an arbitrary trajectory `γ : ℝ → E`. -/
theorem mem_step_of_step_confinement {γ : ℝ → E} {X₀ : Set E} {t : ℕ → ℝ} {S R : ℕ → Set E}
    {N : ℕ} (hinit : γ (t 0) ∈ X₀) (hX₀ : X₀ ⊆ S 0)
    (hstep : ∀ k < N, γ (t k) ∈ S k →
      (∀ τ ∈ Icc (t k) (t (k + 1)), γ τ ∈ R k) ∧ γ (t (k + 1)) ∈ S (k + 1)) :
    ∀ k ≤ N, γ (t k) ∈ S k := by
  intro k hk
  induction k with
  | zero => exact hX₀ hinit
  | succ k ih =>
    have hklt : k < N := Nat.lt_of_succ_le hk
    exact (hstep k hklt (ih (Nat.le_of_lt hklt))).2

/-- Non-autonomous trajectory-family composition theorem: step-by-step confinement yields
`IsTrajectoryReachtube γ t R N`. -/
theorem isTrajectoryReachtube_of_step_confinement {γ : ℝ → E} {X₀ : Set E} {t : ℕ → ℝ}
    {S R : ℕ → Set E} {N : ℕ} (hinit : γ (t 0) ∈ X₀) (hX₀ : X₀ ⊆ S 0)
    (hstep : ∀ k < N, γ (t k) ∈ S k →
      (∀ τ ∈ Icc (t k) (t (k + 1)), γ τ ∈ R k) ∧ γ (t (k + 1)) ∈ S (k + 1)) :
    IsTrajectoryReachtube γ t R N := fun k hk ↦
  (hstep k hk (mem_step_of_step_confinement hinit hX₀ hstep k (Nat.le_of_lt hk))).1

end Reachtubes

/-! ## $\delta$-Decision Bloating Verification and Step-Halving Termination -/

section BloatingVerification

variable {E : Type*}

/-- Predicate asserting that `ρ x` strictly exceeds `bound` at some `x ∈ B`. -/
def ExceedsBloatingBound (ρ : E → ℝ) (B : Set E) (bound : ℝ) : Prop :=
  ∃ x ∈ B, bound < ρ x

/-- Defining equality for `ExceedsBloatingBound`. -/
theorem exceedsBloatingBound_def (ρ : E → ℝ) (B : Set E) (bound : ℝ) :
    ExceedsBloatingBound ρ B bound = ∃ x ∈ B, bound < ρ x := rfl

/-- Existential characterization of `ExceedsBloatingBound ρ B bound`. -/
@[grind =]
theorem exceedsBloatingBound_iff {ρ : E → ℝ} {B : Set E} {bound : ℝ} :
    ExceedsBloatingBound ρ B bound ↔ ∃ x ∈ B, bound < ρ x := Iff.rfl

/-- UNSAT bloating predicate: no point `x ∈ B` witnesses `bound < ρ x`. -/
def IsUnsatBloating (ρ : E → ℝ) (B : Set E) (bound : ℝ) : Prop :=
  ¬ ExceedsBloatingBound ρ B bound

/-- Defining equality for `IsUnsatBloating`. -/
theorem isUnsatBloating_def (ρ : E → ℝ) (B : Set E) (bound : ℝ) :
    IsUnsatBloating ρ B bound = ¬ ExceedsBloatingBound ρ B bound := rfl

/-- Universal-bound characterization of `IsUnsatBloating ρ B bound`. -/
@[grind =]
theorem isUnsatBloating_iff {ρ : E → ℝ} {B : Set E} {bound : ℝ} :
    IsUnsatBloating ρ B bound ↔ ∀ x ∈ B, ρ x ≤ bound := by
  simp [isUnsatBloating_def, exceedsBloatingBound_iff]

/-- Pointwise upper bound `ρ x ≤ bound` for `x ∈ B` from `IsUnsatBloating ρ B bound`. -/
theorem IsUnsatBloating.le {ρ : E → ℝ} {B : Set E} {bound : ℝ}
    (h : IsUnsatBloating ρ B bound) {x : E} (hx : x ∈ B) : ρ x ≤ bound :=
  (isUnsatBloating_iff.mp h) x hx

/-- Monotonicity of `IsUnsatBloating` with respect to increasing the bound. -/
theorem IsUnsatBloating.mono_bound {ρ : E → ℝ} {B : Set E} {b₁ b₂ : ℝ}
    (h : IsUnsatBloating ρ B b₁) (hb : b₁ ≤ b₂) : IsUnsatBloating ρ B b₂ :=
  isUnsatBloating_iff.mpr fun _ hx ↦ (h.le hx).trans hb

/-- Antitonicity of `IsUnsatBloating` with respect to shrinking the domain set. -/
theorem IsUnsatBloating.mono_set {ρ : E → ℝ} {B₁ B₂ : Set E} {bound : ℝ}
    (h : IsUnsatBloating ρ B₂ bound) (hB : B₁ ⊆ B₂) : IsUnsatBloating ρ B₁ bound :=
  isUnsatBloating_iff.mpr fun _ hx ↦ h.le (hB hx)

/-- $\varepsilon$-SAT bloating predicate: there exists `x ∈ B` with `bound - ε < ρ x`. -/
def IsEpsSatBloating (ρ : E → ℝ) (B : Set E) (bound ε : ℝ) : Prop :=
  ∃ x ∈ B, bound - ε < ρ x

/-- Defining equality for `IsEpsSatBloating`. -/
theorem isEpsSatBloating_def (ρ : E → ℝ) (B : Set E) (bound ε : ℝ) :
    IsEpsSatBloating ρ B bound ε = ∃ x ∈ B, bound - ε < ρ x := rfl

/-- Existential characterization of `IsEpsSatBloating ρ B bound ε`. -/
@[grind =]
theorem isEpsSatBloating_iff {ρ : E → ℝ} {B : Set E} {bound ε : ℝ} :
    IsEpsSatBloating ρ B bound ε ↔ ∃ x ∈ B, bound - ε < ρ x := Iff.rfl

/-- Exact $\delta$-decision dichotomy for `0 < ε`: either `IsUnsatBloating ρ B bound` holds, or
there exists `x ∈ B` with `bound < ρ x`, hence `IsEpsSatBloating ρ B bound ε`. -/
theorem isUnsatBloating_or_isEpsSatBloating (ρ : E → ℝ) (B : Set E) (bound : ℝ) {ε : ℝ}
    (hε : 0 < ε) : IsUnsatBloating ρ B bound ∨ IsEpsSatBloating ρ B bound ε := by
  by_cases h : IsUnsatBloating ρ B bound
  · exact Or.inl h
  · rw [isUnsatBloating_iff] at h; push Not at h
    rcases h with ⟨x, hx, hlt⟩
    exact Or.inr ⟨x, hx, by linarith⟩

/-- Soundness of UNSAT from refuting $\varepsilon$-SAT when `0 ≤ ε`. -/
theorem isUnsatBloating_of_not_isEpsSatBloating {ρ : E → ℝ} {B : Set E} {bound ε : ℝ}
    (hε : 0 ≤ ε) (h : ¬ IsEpsSatBloating ρ B bound ε) : IsUnsatBloating ρ B bound := by
  rw [isUnsatBloating_iff]
  intro x hx
  have hle : ρ x ≤ bound - ε := by
    by_contra hlt; exact h ⟨x, hx, lt_of_not_ge hlt⟩
  linarith

/-- Weighted-norm specialization of `IsUnsatBloating` on
`Matrix.weightedClosedBall M x₀ Δ₀ ×ˢ Icc 0 h`. -/
theorem isUnsatBloating_weightedNorm_iff {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (f : ℝ → EuclideanSpace ℝ n → EuclideanSpace ℝ n) (t₀ h : ℝ)
    (x₀ : EuclideanSpace ℝ n) (δ₀ Δ₀ : ℝ) :
    IsUnsatBloating (fun p : EuclideanSpace ℝ n × ℝ ↦
        Matrix.weightedNorm M (h • f (t₀ + p.2) p.1))
      (Matrix.weightedClosedBall M x₀ Δ₀ ×ˢ Icc 0 h) (Δ₀ - δ₀) ↔
      ∀ x ∈ Matrix.weightedClosedBall M x₀ Δ₀, ∀ s ∈ Icc 0 h,
        Matrix.weightedNorm M (h • f (t₀ + s) x) ≤ Δ₀ - δ₀ := by
  simp only [isUnsatBloating_iff, mem_prod, and_imp, Prod.forall]
  exact ⟨fun h x hx s hs ↦ h x s hx hs, fun h x s hx hs ↦ h x hx s hs⟩

/-- Termination of multiplicative bloating on a fixed set `B` whenever `ρ` is bounded above on
`B`, `0 < Δ₀`, and `1 < α`. -/
theorem exists_isUnsatBloating_of_bounded {ρ : E → ℝ} {B : Set E} {Δ₀ α : ℝ}
    (hΔ₀ : 0 < Δ₀) (hα : 1 < α) (hbdd : ∃ M, ∀ x ∈ B, ρ x ≤ M) :
    ∃ k : ℕ, IsUnsatBloating ρ B (α ^ k * Δ₀) := by
  rcases hbdd with ⟨M, hM⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / Δ₀) hα
  exact ⟨k, isUnsatBloating_iff.mpr fun x hx ↦ (hM x hx).trans ((div_lt_iff₀ hΔ₀).mp hk).le⟩

/-- Radius-aware multiplicative bloating termination on a ball/region family `r ↦ B r` when `ρ`
is uniformly bounded along the bloated sequence `rₖ = δ₀ + α ^ k * Δ₀`. -/
theorem exists_isUnsatBloating_family_of_bounded {ρ : E → ℝ} {B : ℝ → Set E} {δ₀ Δ₀ α : ℝ}
    (hΔ₀ : 0 < Δ₀) (hα : 1 < α)
    (hbdd : ∃ M, ∀ k : ℕ, ∀ x ∈ B (δ₀ + α ^ k * Δ₀), ρ x ≤ M) :
    ∃ k : ℕ, IsUnsatBloating ρ (B (δ₀ + α ^ k * Δ₀)) (α ^ k * Δ₀) := by
  rcases hbdd with ⟨M, hM⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (M / Δ₀) hα
  exact ⟨k, isUnsatBloating_iff.mpr fun x hx ↦ (hM k x hx).trans ((div_lt_iff₀ hΔ₀).mp hk).le⟩

/-- Repeated step-size halving sequence `h / 2 ^ k`. -/
noncomputable def halvedStep (h : ℝ) (k : ℕ) : ℝ := h / (2 : ℝ) ^ k

/-- Defining equality for `halvedStep`. -/
theorem halvedStep_def (h : ℝ) (k : ℕ) : halvedStep h k = h / (2 : ℝ) ^ k := rfl

/-- Zero-step value `halvedStep h 0 = h`. -/
@[simp, grind =]
theorem halvedStep_zero (h : ℝ) : halvedStep h 0 = h := by simp [halvedStep_def]

/-- Recurrence `halvedStep h (k + 1) = halvedStep h k / 2`. -/
@[simp, grind =]
theorem halvedStep_succ (h : ℝ) (k : ℕ) : halvedStep h (k + 1) = halvedStep h k / 2 := by
  simp [halvedStep_def, pow_succ, div_div]

/-- Positivity of `halvedStep h k` when `0 < h`. -/
theorem halvedStep_pos {h : ℝ} (hh : 0 < h) (k : ℕ) : 0 < halvedStep h k :=
  div_pos hh (by positivity)

/-- Nonnegativity of `halvedStep h k` when `0 ≤ h`. -/
theorem halvedStep_nonneg {h : ℝ} (hh : 0 ≤ h) (k : ℕ) : 0 ≤ halvedStep h k :=
  div_nonneg hh (by positivity)

/-- Antitonicity of `halvedStep h` in the halving index when `0 ≤ h`. -/
theorem halvedStep_antitone {h : ℝ} (hh : 0 ≤ h) : Antitone (halvedStep h) :=
  fun _ _ hmn ↦ div_le_div_of_nonneg_left hh (by positivity)
    (pow_le_pow_right₀ (by norm_num) hmn)

/-- Termination of step-size halving: for any `h : ℝ` and `ε > 0`,
`∃ k : ℕ, halvedStep h k < ε`. -/
theorem exists_halvedStep_lt (h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, halvedStep h k < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (h / ε) one_lt_two
  refine ⟨k, ?_⟩
  rw [halvedStep_def, div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  have hmul : h < (2 : ℝ) ^ k * ε := (div_lt_iff₀ hε).mp hk
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Step-halving termination for `Matrix.IsWithinIstThreshold`: if `‖H h'‖ ≤ L * h'` for all
`h' > 0` with `0 ≤ L`, then for `h₀ > 0` and `ε > 0`, there exists `k` such that
`Matrix.IsWithinIstThreshold (H (halvedStep h₀ k)) ε`. -/
theorem exists_isWithinIstThreshold_halvedStep {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℝ → Matrix n n ℝ} {L h₀ ε : ℝ} (hL : 0 ≤ L) (hh₀ : 0 < h₀) (hε : 0 < ε)
    (hH : ∀ h' > 0, ‖H h'‖ ≤ L * h') :
    ∃ k : ℕ, Matrix.IsWithinIstThreshold (H (halvedStep h₀ k)) ε := by
  obtain ⟨k, hk⟩ := exists_halvedStep_lt h₀ (div_pos hε (by linarith : 0 < L + 1))
  refine ⟨k, Matrix.isWithinIstThreshold_iff.mpr ?_⟩
  have hpos := halvedStep_pos hh₀ k
  have h1 := hH (halvedStep h₀ k) hpos
  have h2 : L * halvedStep h₀ k < (L + 1) * halvedStep h₀ k := by nlinarith
  have h3 : halvedStep h₀ k * (L + 1) < ε := (lt_div_iff₀ (by linarith : 0 < L + 1)).mp hk
  linarith

end BloatingVerification

/-! ## Metric-Switching Selection Helper -/

section MetricSwitching

open scoped Matrix

/-- Metric-switching selector choosing `M₀` when `c₀ ≤ c₁` and `M₁` otherwise. -/
noncomputable def selectMetric {α : Type*} (c₀ c₁ : ℝ) (M₀ M₁ : α) : α :=
  if c₀ ≤ c₁ then M₀ else M₁

/-- Defining equality for `selectMetric`. -/
theorem selectMetric_def {α : Type*} (c₀ c₁ : ℝ) (M₀ M₁ : α) :
    selectMetric c₀ c₁ M₀ M₁ = if c₀ ≤ c₁ then M₀ else M₁ := rfl

/-- `selectMetric c₀ c₁ M₀ M₁` evaluates to `M₀` when `c₀ ≤ c₁`. -/
@[simp]
theorem selectMetric_of_le {α : Type*} {c₀ c₁ : ℝ} (h : c₀ ≤ c₁) (M₀ M₁ : α) :
    selectMetric c₀ c₁ M₀ M₁ = M₀ := by simp [selectMetric_def, h]

/-- `selectMetric c₀ c₁ M₀ M₁` evaluates to `M₁` when `c₁ < c₀`. -/
@[simp]
theorem selectMetric_of_lt {α : Type*} {c₀ c₁ : ℝ} (h : c₁ < c₀) (M₀ M₁ : α) :
    selectMetric c₀ c₁ M₀ M₁ = M₁ := by simp [selectMetric_def, not_le.mpr h]

/-- Selecting between two identical candidates `M` returns `M`. -/
@[simp, grind =]
theorem selectMetric_self {α : Type*} (c₀ c₁ : ℝ) (M : α) :
    selectMetric c₀ c₁ M M = M := by rw [selectMetric_def, ite_self]

/-- Selecting between costs `c₀` and `c₁` attains `min c₀ c₁`. -/
theorem selectMetric_cost_le (c₀ c₁ : ℝ) : selectMetric c₀ c₁ c₀ c₁ = min c₀ c₁ := by
  rw [selectMetric_def, min_def]

/-- Gram-factorization compatibility of `selectMetric`. -/
theorem transpose_mul_self_selectMetric {n : Type*} [Fintype n] (c₀ c₁ : ℝ)
    {A₀ A₁ M₀ M₁ : Matrix n n ℝ} (hM₀ : A₀ᵀ * A₀ = M₀) (hM₁ : A₁ᵀ * A₁ = M₁) :
    (selectMetric c₀ c₁ A₀ A₁)ᵀ * selectMetric c₀ c₁ A₀ A₁ = selectMetric c₀ c₁ M₀ M₁ := by
  by_cases h : c₀ ≤ c₁
  · simp [h, hM₀]
  · simp [lt_of_not_ge h, hM₁]

/-- Invertibility preservation for `selectMetric`. -/
theorem isUnit_selectMetric {n : Type*} [Fintype n] [DecidableEq n] (c₀ c₁ : ℝ)
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : IsUnit A₀) (hA₁ : IsUnit A₁) :
    IsUnit (selectMetric c₀ c₁ A₀ A₁) := by
  by_cases h : c₀ ≤ c₁
  · simpa [h] using hA₀
  · simpa [lt_of_not_ge h] using hA₁

/-- Positive-definiteness preservation for `selectMetric`. -/
theorem posDef_selectMetric {n : Type*} (c₀ c₁ : ℝ)
    {M₀ M₁ : Matrix n n ℝ} (hM₀ : M₀.PosDef) (hM₁ : M₁.PosDef) :
    (selectMetric c₀ c₁ M₀ M₁).PosDef := by
  by_cases h : c₀ ≤ c₁
  · simpa [h] using hM₀
  · simpa [lt_of_not_ge h] using hM₁

/-- Single-metric stretching minimization for `selectMetric` between `A₀` and `A₁`. -/
theorem singleMetricStretching_selectMetric {n : Type*} [Fintype n] [DecidableEq n]
    (A₀ A₁ F : Matrix n n ℝ) :
    Matrix.singleMetricStretching
        (selectMetric (Matrix.singleMetricStretching A₀ F)
          (Matrix.singleMetricStretching A₁ F) A₀ A₁) F =
      min (Matrix.singleMetricStretching A₀ F) (Matrix.singleMetricStretching A₁ F) := by
  by_cases h : Matrix.singleMetricStretching A₀ F ≤ Matrix.singleMetricStretching A₁ F
  · simp [h]
  · simp [lt_of_not_ge h, min_eq_right (le_of_not_ge h)]

end MetricSwitching

/-! ## Non-Vacuity, Non-Tautology, and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness for `IsFlowSemigroup` on any nontrivial real normed space `E`. -/
theorem exists_isFlowSemigroup_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ φ : ℝ → E → E, IsFlowSemigroup φ ∧ φ 1 0 ≠ φ 0 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t x ↦ x + t • v, ⟨fun x ↦ by simp, fun s t x ↦ ?_⟩, ?_⟩
  · dsimp only; rw [add_smul, add_assoc]
  · simpa using hv

/-- Non-tautology witness for `IsFlowSemigroup` on any nontrivial real normed space `E`:
`φ t x = x + (t ^ 2) • v` satisfies `∀ x, φ 0 x = x` yet fails `φ (1 + 1) x = φ 1 (φ 1 x)`. -/
theorem exists_not_isFlowSemigroup_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ φ : ℝ → E → E, (∀ x, φ 0 x = x) ∧ ¬ IsFlowSemigroup φ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t x ↦ x + (t ^ 2) • v, fun x ↦ by simp, fun h ↦ ?_⟩
  have hadd := h.add 1 1 0
  have h2 : (4 : ℝ) • v = (2 : ℝ) • v := by
    simpa [show ((1 + 1 : ℝ) ^ 2) = 4 by norm_num, two_smul] using hadd
  have hsub : (2 : ℝ) • v = 0 := by
    calc (2 : ℝ) • v = (4 : ℝ) • v - (2 : ℝ) • v := by rw [← sub_smul]; norm_num
      _ = 0 := by rw [h2, sub_self]
  rcases smul_eq_zero.mp hsub with hzero | hv0
  · norm_num at hzero
  · exact hv hv0

/-- Non-vacuity witness for `IsReachSetEnclosure` on any nontrivial real normed space `E`. -/
theorem exists_isReachSetEnclosure_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (φ : ℝ → E → E) (X₀ R : Set E),
      X₀.Nonempty ∧ IsReachSetEnclosure φ (Icc 0 1) X₀ R ∧ R ≠ univ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t x ↦ x + t • v, {0}, Metric.closedBall 0 ‖v‖, ⟨0, rfl⟩, ?_, ?_⟩
  · intro y hy
    rcases mem_reachSetInterval_iff.mp hy with ⟨t, ht, x, hx, rfl⟩
    rw [mem_singleton_iff.mp hx, zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  · intro huniv
    have hmem : (2 : ℝ) • v ∈ Metric.closedBall (0 : E) ‖v‖ := by rw [huniv]; exact mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]
      at hmem
    have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    linarith

/-- Non-tautology witness for `IsReachSetEnclosure` on any nontrivial real normed space `E`. -/
theorem exists_not_isReachSetEnclosure_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (φ : ℝ → E → E) (X₀ R : Set E), ¬ IsReachSetEnclosure φ (Icc 0 2) X₀ R := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t x ↦ x + t • v, {0}, Metric.closedBall 0 ‖v‖, fun h ↦ ?_⟩
  have hmem := h.mem (t := 2) ⟨by norm_num, le_rfl⟩ (x := 0) rfl
  rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num)] at hmem
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

/-- Non-vacuity witness for `IsReachtube` and `IsTrajectoryReachtube` on any nontrivial real
normed space `E`. -/
theorem exists_isReachtube_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (φ : ℝ → E → E) (X₀ : Set E) (t : ℕ → ℝ) (R : ℕ → Set E),
      X₀.Nonempty ∧ IsFlowSemigroup φ ∧ IsReachtube φ X₀ t R 2 ∧
        IsTrajectoryReachtube (fun τ ↦ φ τ 0) t R 2 := by
  obtain ⟨v, _⟩ := exists_ne (0 : E)
  let φ : ℝ → E → E := fun τ x ↦ x + τ • v
  let t : ℕ → ℝ := fun k ↦ k
  let R : ℕ → Set E := fun k ↦ Metric.closedBall ((k : ℝ) • v) ‖v‖
  have hφ : IsFlowSemigroup φ := ⟨fun x ↦ by simp [φ], fun s t x ↦ by simp [φ, add_smul, add_assoc]⟩
  have hrt : IsReachtube φ {0} t R 2 := by
    intro k _ y hy
    rcases mem_reachSetInterval_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
    rw [mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_eq_norm,
      show φ τ 0 - (k : ℝ) • v = (τ - (k : ℝ)) • v by simp [φ, sub_smul],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
    have hle : τ - (k : ℝ) ≤ 1 := by
      have hk1 : t (k + 1) = (k : ℝ) + 1 := by simp [t]
      linarith [hτ.2, hk1]
    exact mul_le_of_le_one_left (norm_nonneg v) hle
  exact ⟨φ, {0}, t, R, ⟨0, rfl⟩, hφ, hrt,
    (isReachtube_iff_forall_isTrajectoryReachtube.mp hrt) 0 rfl⟩

/-- Non-tautology witness for `IsReachtube` and `IsTrajectoryReachtube` on any nontrivial real
normed space `E`. -/
theorem exists_not_isReachtube_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (φ : ℝ → E → E) (X₀ : Set E) (t : ℕ → ℝ) (R : ℕ → Set E),
      ¬ IsReachtube φ X₀ t R 2 ∧ ¬ IsTrajectoryReachtube (fun τ ↦ φ τ 0) t R 2 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let φ : ℝ → E → E := fun τ x ↦ x + τ • v
  let t : ℕ → ℝ := fun k ↦ k
  let R : ℕ → Set E := fun _ ↦ {0}
  refine ⟨φ, {0}, t, R, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : φ 1 0 ∈ R 0 := h 0 (by norm_num) (mem_reachSetInterval_iff.mpr
      ⟨1, ⟨by simp [t], by simp [t]⟩, 0, rfl, rfl⟩)
    simp only [R, φ, zero_add, one_smul, mem_singleton_iff] at hmem; exact hv hmem
  · have hmem : φ 1 0 ∈ R 0 := h 0 (by norm_num) 1 ⟨by simp [t], by simp [t]⟩
    simp only [R, φ, zero_add, one_smul, mem_singleton_iff] at hmem; exact hv hmem

/-- Sharpness witness for `0 < N` in `IsReachtube.reachSetInterval_subset_iUnion`: when `N = 0`,
`IsReachtube` holds vacuously yet the horizon union `⋃ k < 0, R k` is empty. -/
theorem reachtube_horizon_zero_counterexample :
    let φ : ℝ → ℝ → ℝ := fun _ x ↦ x
    let t : ℕ → ℝ := fun _ ↦ 0
    let R : ℕ → Set ℝ := fun _ ↦ ∅
    IsReachtube φ {0} t R 0 ∧
      ¬ reachSetInterval φ (Icc (t 0) (t 0)) {0} ⊆ ⋃ k < 0, R k := by
  refine ⟨isReachtube_zero _ _ _ _, fun h ↦ ?_⟩
  have hmem : (0 : ℝ) ∈ ⋃ k < 0, (∅ : Set ℝ) :=
    h (mem_reachSetInterval_iff.mpr ⟨0, ⟨le_rfl, le_rfl⟩, 0, rfl, rfl⟩)
  simp at hmem

/-- Positive and negative witnesses for `IsUnsatBloating` on a nontrivial real normed space `E`. -/
theorem exists_isUnsatBloating_and_not_isUnsatBloating {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    IsUnsatBloating (norm : E → ℝ) (Metric.closedBall 0 1) 1 ∧
      ¬ IsUnsatBloating (norm : E → ℝ) (Metric.closedBall 0 1) (1 / 2) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (‖u‖)⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']
  refine ⟨isUnsatBloating_iff.mpr fun _ hx ↦ by simpa [Metric.mem_closedBall] using hx, fun h ↦ ?_⟩
  have hle := h.le (show v ∈ Metric.closedBall (0 : E) 1 by
    rw [Metric.mem_closedBall, dist_zero_right, hv_norm])
  linarith

/-- Positive, negative, and $\delta$-decision overlap witnesses for `IsEpsSatBloating` on any
nontrivial real normed space `E`. -/
theorem exists_isEpsSatBloating_and_overlap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    (IsUnsatBloating (norm : E → ℝ) (Metric.closedBall 0 1) 1 ∧
        IsEpsSatBloating (norm : E → ℝ) (Metric.closedBall 0 1) 1 (1 / 2)) ∧
      ¬ IsEpsSatBloating (norm : E → ℝ) (Metric.closedBall 0 1) 2 (1 / 2) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (‖u‖)⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']
  refine ⟨⟨exists_isUnsatBloating_and_not_isUnsatBloating.1, ⟨v, ?_, ?_⟩⟩, fun h ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, hv_norm]
  · rw [hv_norm]; norm_num
  · rcases h with ⟨x, hx, hlt⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith

/-- Active `Fin 2` witness combining `IsMatrixIntervalEnclosure`, `IsGradientEnclosure`,
`Matrix.weightedClosedBall`, and `isReachtube_of_step_enclosure` on a scaling-contraction flow. -/
theorem reachtube_weightedBall_witness_fin_two :
    let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 2]
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun t x ↦ Real.exp (-t) • x
    let t : ℕ → ℝ := fun k ↦ k
    let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
      fun k ↦ Matrix.weightedClosedBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((1 / 2 : ℝ) ^ k)
    IsMatrixIntervalEnclosure L U {M} ∧
      ¬ IsMatrixIntervalEnclosure L U {Matrix.diagonal ![2, 1]} ∧
      IsGradientEnclosure (φ 1) univ {Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)} ∧
      IsFlowSemigroup φ ∧ IsReachtube φ (S 0) t S 2 := by
  dsimp only
  set L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 4]
  set U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1]
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 2]
  set φ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦ Real.exp (-t) • x
  set t : ℕ → ℝ := fun k ↦ k
  set S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ Matrix.weightedClosedBall (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ((1 / 2 : ℝ) ^ k)
  have hφ : IsFlowSemigroup φ := ⟨fun x ↦ by simp [φ], fun s r x ↦ by
    simp only [φ, neg_add, Real.exp_add, smul_smul]; ring_nf⟩
  have hrt : IsReachtube φ (S 0) t S 2 := by
    refine isReachtube_of_step_enclosure hφ (by simp [t]) Subset.rfl ?_ ?_
    · intro k _ y hy
      rcases mem_reachSetInterval_iff.mp hy with ⟨τ, hτ, x, hx, rfl⟩
      rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_one, dist_zero_left] at hx ⊢
      rw [show φ τ x = Real.exp (-τ) • x from rfl, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg x)
        (Real.exp_le_one_iff.mpr (by linarith [hτ.1]))).trans hx
    · intro k _ y hy
      rcases mem_reachSetAt_iff.mp hy with ⟨x, hx, rfl⟩
      rw [show t (k + 1) - t k = 1 by simp [t]]
      rw [Matrix.mem_weightedClosedBall_iff, Matrix.weightedDist_one, dist_zero_left] at hx ⊢
      rw [show φ 1 x = Real.exp (-1) • x from rfl, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, pow_succ']
      have hexp : Real.exp (-1) ≤ 1 / 2 := by
        have h := Real.add_one_le_exp (1 : ℝ)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by linarith)
      exact (mul_le_mul_of_nonneg_right hexp (norm_nonneg x)).trans
        (mul_le_mul_of_nonneg_left hx (by norm_num))
  refine ⟨?_, ?_, ?_, hφ, hrt⟩
  · intro N hN i j; rw [mem_singleton_iff.mp hN]
    fin_cases i <;> fin_cases j <;> simp [L, U, M] <;> norm_num
  · intro h; have h0 := (h _ rfl 0 0).2; simp [U] at h0
  · intro x _
    rw [mem_singleton_iff]
    have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-1) • y) =
        fun y ↦ (Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin y + 0 := by
      ext y i
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (Matrix.toLpLin_apply (p := 2) (q := 2)
          (Real.exp (-1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) y)
      simp [Matrix.smul_mulVec] at h1 ⊢
    rw [hlin]
    exact Matrix.deformationMatrix_affine _ 0 x

end Witnesses

end ODE


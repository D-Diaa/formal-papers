module

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Graphical Derivatives, Protodifferentiability, Composition Calculus, and MFCQ

First-order graphical differentiation of set-valued maps on real normed spaces built on
`posTangentConeAt` and `SetValuedMap`: graphical derivatives, derivability and
protodifferentiability, the Aubin property and semidifferentiability, directional semi-compactness
and Li–Meng–Penot composition calculus, inner calmness and Benko's continuous linear image tangent
cone theorem, finite inequality constraints under MFCQ and partial MFCQ, and witnesses on `ℝ`.

## Main declarations

- `VariationalAnalysis.graphicalDeriv`, `VariationalAnalysis.graph_graphicalDeriv`,
  `VariationalAnalysis.isClosed_graphicalDeriv`, `VariationalAnalysis.smul_mem_graphicalDeriv`,
  `VariationalAnalysis.zero_mem_graphicalDeriv_zero_of_mem_graph`,
  `VariationalAnalysis.IsDerivableAt`, `VariationalAnalysis.IsProtodifferentiableAt`,
  `VariationalAnalysis.posTangentConeAt_prod_eq_of_isDerivableAt_left`,
  `VariationalAnalysis.posTangentConeAt_prod_eq_of_isDerivableAt_right`,
  `VariationalAnalysis.HasAubinPropertyAt`,
  `VariationalAnalysis.hasAubinPropertyAt_iff_subset_add_closedBall`,
  `VariationalAnalysis.IsSemidifferentiableAt`,
  `VariationalAnalysis.IsSemidifferentiableAt.isProtodifferentiableAt`,
  `VariationalAnalysis.isSemidifferentiableAt_of_isProtodifferentiableAt_hasAubinPropertyAt`.
- `VariationalAnalysis.setValuedComp`, `VariationalAnalysis.convex_graph_setValuedComp`,
  `VariationalAnalysis.graphicalDeriv_comp_subset_closure_of_convex`,
  `VariationalAnalysis.IsDirectionallySemiCompactAt`,
  `VariationalAnalysis.isDirectionallySemiCompactAt_of_subset_isCompact`,
  `VariationalAnalysis.graphicalDeriv_comp_subset_of_isDirectionallySemiCompactAt`,
  `VariationalAnalysis.graphicalDeriv_inter_zero_subset`,
  `VariationalAnalysis.graphicalDeriv_inter_zero_eq_singleton_zero`,
  `VariationalAnalysis.IsInnerCalmAt`,
  `VariationalAnalysis.posTangentConeAt_image_linear_eq_of_isInnerCalmAt`.
- `VariationalAnalysis.constraintSet`, `VariationalAnalysis.activeConstraintSet`,
  `VariationalAnalysis.linearizedConstraintCone`, `VariationalAnalysis.HasInequalityMFCQ`,
  `VariationalAnalysis.posTangentConeAt_subset_linearizedConstraintCone`,
  `VariationalAnalysis.posTangentConeAt_eq_linearizedConstraintCone_of_hasInequalityMFCQ`,
  `VariationalAnalysis.isDerivableAt_of_hasInequalityMFCQ`,
  `VariationalAnalysis.hasAubinPropertyAt_of_partialMFCQ`,
  `VariationalAnalysis.isSemidifferentiableAt_of_partialMFCQ`.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise

namespace VariationalAnalysis

private lemma add_smul_inv_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (x y : E) : x + t • (t⁻¹ • (y - x)) = y := by
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]

private lemma inv_smul_add_smul_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t : ℝ} (ht : t ≠ 0) (x v : E) : t⁻¹ • (x + t • v - x) = v := by
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]

private lemma tendsto_add_smul_nhds {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {α : Type*} {l : Filter α}
    {t : α → ℝ} {w : α → E} {x v : E} (ht : Tendsto t l (𝓝 (0 : ℝ))) (hw : Tendsto w l (𝓝 v)) :
    Tendsto (fun a ↦ x + t a • w a) l (𝓝 x) := by
  simpa using tendsto_const_nhds (x := x) |>.add (ht.smul hw)

private lemma tendsto_nhdsGT_of_pos {h : ℕ → ℝ} (hp : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 (0 : ℝ))) : Tendsto h atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h h0 (Eventually.of_forall hp)

/-! ### Graphical derivative, derivability, and protodifferentiability -/

section Derivability
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- A set `S` is derivable (geometrically derivable) at `x` if every Bouligand tangent vector
`v ∈ posTangentConeAt S x` is the right-hand secant limit of a curve in `S` on `[0, ε)`. -/
def IsDerivableAt (S : Set E) (x : E) : Prop :=
  ∀ v ∈ posTangentConeAt S x, ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧
    (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧ Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v)

lemma isDerivableAt_def (S : Set E) (x : E) : IsDerivableAt S x =
    (∀ v ∈ posTangentConeAt S x, ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧
      (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧
      Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v)) := rfl

@[simp, grind =] lemma isDerivableAt_iff {S : Set E} {x : E} : IsDerivableAt S x ↔
    ∀ v ∈ posTangentConeAt S x, ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧
      (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧
      Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v) := Iff.rfl
end Derivability

section GraphicalDerivative
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- The graphical derivative `DF(x | y)(u)` of `F : X → Set Y` at `(x, y)` in direction `u`. -/
def graphicalDeriv (F : X → Set Y) (x : X) (y : Y) (u : X) : Set Y :=
  {v | (u, v) ∈ posTangentConeAt (SetValuedMap.graph F) (x, y)}

lemma graphicalDeriv_def (F : X → Set Y) (x : X) (y : Y) (u : X) :
    graphicalDeriv F x y u = {v | (u, v) ∈ posTangentConeAt (SetValuedMap.graph F) (x, y)} := rfl

@[simp, grind =] lemma mem_graphicalDeriv_iff {F : X → Set Y} {x u : X} {y v : Y} :
    v ∈ graphicalDeriv F x y u ↔ (u, v) ∈ posTangentConeAt (SetValuedMap.graph F) (x, y) := Iff.rfl

/-- The graph of `graphicalDeriv F x y` equals `posTangentConeAt (SetValuedMap.graph F) (x, y)`. -/
theorem graph_graphicalDeriv (F : X → Set Y) (x : X) (y : Y) :
    SetValuedMap.graph (graphicalDeriv F x y) = posTangentConeAt (SetValuedMap.graph F) (x, y) := by
  ext ⟨u, v⟩; rfl

/-- Every value `graphicalDeriv F x y u` is a closed subset of `Y`. -/
theorem isClosed_graphicalDeriv (F : X → Set Y) (x : X) (y : Y) (u : X) :
    IsClosed (graphicalDeriv F x y u) :=
  (isClosed_posTangentConeAt (SetValuedMap.graph F) (x, y)).preimage
    (continuous_const.prodMk continuous_id)

/-- The graphical derivative is positively homogeneous in `(u, v)`. -/
theorem smul_mem_graphicalDeriv [ContinuousConstSMul ℝ X] [ContinuousConstSMul ℝ Y]
    {F : X → Set Y} {x u : X} {y v : Y} (hv : v ∈ graphicalDeriv F x y u) {c : ℝ} (hc : 0 ≤ c) :
    c • v ∈ graphicalDeriv F x y (c • u) := smul_mem_posTangentConeAt hv hc

/-- At any graph point `(x, y)` of `F`, `0` belongs to `graphicalDeriv F x y 0`. -/
theorem zero_mem_graphicalDeriv_zero_of_mem_graph [ContinuousAdd X] [ContinuousAdd Y]
    {F : X → Set Y} {x : X} {y : Y} (hxy : (x, y) ∈ SetValuedMap.graph F) :
    (0 : Y) ∈ graphicalDeriv F x y 0 := zero_mem_posTangentConeAt_of_mem hxy

/-- A set-valued map `F : X → Set Y` is protodifferentiable at `(x, y)` if `(x, y)` lies in its
graph and `SetValuedMap.graph F` is derivable at `(x, y)`. -/
def IsProtodifferentiableAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ IsDerivableAt (SetValuedMap.graph F) (x, y)

lemma isProtodifferentiableAt_def (F : X → Set Y) (x : X) (y : Y) : IsProtodifferentiableAt F x y =
    ((x, y) ∈ SetValuedMap.graph F ∧ IsDerivableAt (SetValuedMap.graph F) (x, y)) := rfl

@[simp, grind =] lemma isProtodifferentiableAt_iff {F : X → Set Y} {x : X} {y : Y} :
    IsProtodifferentiableAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ IsDerivableAt (SetValuedMap.graph F) (x, y) := Iff.rfl
end GraphicalDerivative

section DerivabilityProd
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- If `A` is derivable at `x`, then `posTangentConeAt (A ×ˢ B) (x, y)` splits as a product. -/
theorem posTangentConeAt_prod_eq_of_isDerivableAt_left {A : Set E} {B : Set F} {x : E} {y : F}
    (hA : IsDerivableAt A x) :
    posTangentConeAt (A ×ˢ B) (x, y) = posTangentConeAt A x ×ˢ posTangentConeAt B y := by
  refine Subset.antisymm (posTangentConeAt_prod_subset A B x y) fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_
  rcases hA u hu with ⟨ε, hε, ξ, -, hξA, hξ_lim⟩
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hhpos, hh₀, hw, hB⟩
  have hh_gt := tendsto_nhdsGT_of_pos hhpos hh₀
  exact mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
    ⟨h, fun n ↦ ((h n)⁻¹ • (ξ (h n) - x), w n), hhpos, hh₀, (hξ_lim.comp hh_gt).prodMk_nhds hw,
      (hh_gt.eventually (Ioo_mem_nhdsGT hε)).mono fun n hn ↦
        ⟨by simpa [add_smul_inv_smul_sub (hhpos n).ne'] using hξA (h n) ⟨hn.1.le, hn.2⟩, hB n⟩⟩

/-- If `B` is derivable at `y`, then `posTangentConeAt (A ×ˢ B) (x, y)` splits as a product. -/
theorem posTangentConeAt_prod_eq_of_isDerivableAt_right {A : Set E} {B : Set F} {x : E} {y : F}
    (hB : IsDerivableAt B y) :
    posTangentConeAt (A ×ˢ B) (x, y) = posTangentConeAt A x ×ˢ posTangentConeAt B y := by
  refine Subset.antisymm (posTangentConeAt_prod_subset A B x y) fun ⟨u, v⟩ ⟨hu, hv⟩ ↦ ?_
  rcases hB v hv with ⟨ε, hε, ξ, -, hξB, hξ_lim⟩
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hu with ⟨h, w, hhpos, hh₀, hw, hA⟩
  have hh_gt := tendsto_nhdsGT_of_pos hhpos hh₀
  exact mem_posTangentConeAt_iff_exists_seq_pos_eventually.mpr
    ⟨h, fun n ↦ (w n, (h n)⁻¹ • (ξ (h n) - y)), hhpos, hh₀, hw.prodMk_nhds (hξ_lim.comp hh_gt),
      (hh_gt.eventually (Ioo_mem_nhdsGT hε)).mono fun n hn ↦
        ⟨hA n, by simpa [add_smul_inv_smul_sub (hhpos n).ne'] using hξB (h n) ⟨hn.1.le, hn.2⟩⟩⟩
end DerivabilityProd

/-! ### Aubin property and semidifferentiability -/

section Aubin
variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- A set-valued map `F : X → Set Y` has the Aubin (Lipschitz-like) property at `(x, y)` if
`(x, y) ∈ SetValuedMap.graph F`, its graph is locally closed around `(x, y)`, and locally around
`(x, y)` every `y₁ ∈ F x₁ ∩ V` has some `y₂ ∈ F x₂` with `‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖`. -/
def HasAubinPropertyAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ (∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) ∧
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ L : ℝ, 0 ≤ L ∧
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∃ y₂ ∈ F x₂, ‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖

lemma hasAubinPropertyAt_def (F : X → Set Y) (x : X) (y : Y) : HasAubinPropertyAt F x y =
    ((x, y) ∈ SetValuedMap.graph F ∧ (∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) ∧
      ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∃ y₂ ∈ F x₂, ‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖) := rfl

@[simp, grind =] lemma hasAubinPropertyAt_iff {F : X → Set Y} {x : X} {y : Y} :
    HasAubinPropertyAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ (∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) ∧
      ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ L : ℝ, 0 ≤ L ∧
        ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ y₁ ∈ F x₁ ∩ V, ∃ y₂ ∈ F x₂, ‖y₁ - y₂‖ ≤ L * ‖x₁ - x₂‖ := Iff.rfl
end Aubin

/-- Equivalent Minkowski closed-ball-addition formulation of `HasAubinPropertyAt`:
`F x₁ ∩ V ⊆ F x₂ + (L * ‖x₁ - x₂‖) • Metric.closedBall 0 1`. -/
theorem hasAubinPropertyAt_iff_subset_add_closedBall {X Y : Type*} [SeminormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Set Y} {x : X} {y : Y} :
    HasAubinPropertyAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ (∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W)) ∧
      ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ ∈ U, ∀ x₂ ∈ U,
        F x₁ ∩ V ⊆ F x₂ + (L * ‖x₁ - x₂‖) • Metric.closedBall (0 : Y) 1 := by
  simp only [hasAubinPropertyAt_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun U ↦
    and_congr_right fun _ ↦ exists_congr fun V ↦ and_congr_right fun _ ↦ exists_congr fun L ↦
      and_congr_right fun hL ↦ forall₂_congr fun x₁ _ ↦ forall₂_congr fun x₂ _ ↦ ?_
  set r : ℝ := L * ‖x₁ - x₂‖; have hr : 0 ≤ r := mul_nonneg hL (norm_nonneg _)
  refine ⟨fun h y₁ hy₁ ↦ ?_, fun h y₁ hy₁ ↦ ?_⟩
  · rcases h y₁ hy₁ with ⟨y₂, hy₂, hdist⟩
    rcases eq_or_lt_of_le hr with hr0 | hrpos
    · exact ⟨y₂, hy₂, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero r⟩,
        by simp [sub_eq_zero.mp (norm_le_zero_iff.mp (hr0 ▸ hdist))]⟩
    · exact ⟨y₂, hy₂, y₁ - y₂, ⟨r⁻¹ • (y₁ - y₂), by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hrpos.le)]
          exact (inv_mul_le_iff₀ hrpos).mpr (by simpa [mul_one] using hdist),
        by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]⟩, add_sub_cancel y₂ y₁⟩
  · rcases h hy₁ with ⟨y₂, hy₂, _, ⟨z, hz, rfl⟩, hy⟩
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact ⟨y₂, hy₂, by rw [show y₁ - y₂ = r • z by rw [← hy, add_sub_cancel_left], norm_smul,
      Real.norm_of_nonneg hr]; nlinarith⟩

section Semidiff
variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A set-valued map `F : X → Set Y` is semidifferentiable at `(x, y)` if `(x, y)` lies in its
graph, `graphicalDeriv F x y` has full effective domain `Set.univ`, and every `(u, v)` with
`v ∈ graphicalDeriv F x y u` is approached along all `h n ↓ 0` and `uSeq n → u`. -/
def IsSemidifferentiableAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ SetValuedMap.dom (graphicalDeriv F x y) = Set.univ ∧
    ∀ (u : X) (v : Y), v ∈ graphicalDeriv F x y u →
      ∀ (h : ℕ → ℝ) (uSeq : ℕ → X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto uSeq atTop (𝓝 u) → ∃ vSeq : ℕ → Y, Tendsto vSeq atTop (𝓝 v) ∧
          ∀ᶠ n in atTop, y + h n • vSeq n ∈ F (x + h n • uSeq n)

lemma isSemidifferentiableAt_def (F : X → Set Y) (x : X) (y : Y) : IsSemidifferentiableAt F x y =
    ((x, y) ∈ SetValuedMap.graph F ∧ SetValuedMap.dom (graphicalDeriv F x y) = Set.univ ∧
      ∀ (u : X) (v : Y), v ∈ graphicalDeriv F x y u →
        ∀ (h : ℕ → ℝ) (uSeq : ℕ → X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
          Tendsto uSeq atTop (𝓝 u) → ∃ vSeq : ℕ → Y, Tendsto vSeq atTop (𝓝 v) ∧
            ∀ᶠ n in atTop, y + h n • vSeq n ∈ F (x + h n • uSeq n)) := rfl

@[simp, grind =] lemma isSemidifferentiableAt_iff {F : X → Set Y} {x : X} {y : Y} :
    IsSemidifferentiableAt F x y ↔
      (x, y) ∈ SetValuedMap.graph F ∧ SetValuedMap.dom (graphicalDeriv F x y) = Set.univ ∧
      ∀ (u : X) (v : Y), v ∈ graphicalDeriv F x y u →
        ∀ (h : ℕ → ℝ) (uSeq : ℕ → X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
          Tendsto uSeq atTop (𝓝 u) → ∃ vSeq : ℕ → Y, Tendsto vSeq atTop (𝓝 v) ∧
            ∀ᶠ n in atTop, y + h n • vSeq n ∈ F (x + h n • uSeq n) := Iff.rfl

private lemma exists_curve_of_forall_pos_eventually
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x v : E} (hx : x ∈ S)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < ε) :
    ∃ ε > (0 : ℝ), ∃ ξ : ℝ → E, ξ 0 = x ∧ (∀ t ∈ Set.Ico (0 : ℝ) ε, ξ t ∈ S) ∧
      Tendsto (fun t ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v) := by
  classical
  have hr_ex : ∀ k : ℕ, ∃ r > (0 : ℝ),
      ∀ t ∈ Set.Ioo (0 : ℝ) r, ∃ y ∈ S, ‖t⁻¹ • (y - x) - v‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    rcases (Metric.eventually_nhds_iff.mp <| eventually_nhdsWithin_iff.mp <|
      h (1 / ((k : ℝ) + 1)) (by positivity)) with ⟨r, hr, hrt⟩
    exact ⟨r, hr, fun t ht ↦ hrt (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1⟩
  choose r hr_pos hr using hr_ex
  let δ : ℕ → ℝ := Nat.rec (min (r 0) 1) (fun k prev ↦ min (r (k + 1)) (prev / 2))
  have hδ_pos : ∀ k, 0 < δ k :=
    Nat.rec (lt_min (hr_pos 0) one_pos) fun _ ih ↦ lt_min (hr_pos _) (half_pos ih)
  have hδ_anti : Antitone δ :=
    antitone_nat_of_succ_le fun k ↦ (min_le_right _ _).trans (by linarith [hδ_pos k])
  have hδ_le : ∀ k : ℕ, δ k ≤ (1 / 2 : ℝ) ^ k :=
    Nat.rec (by simp [δ]) fun k ih ↦
      (min_le_right _ (δ k / 2)).trans (by rw [pow_succ]; linarith)
  have hδ_lim : Tendsto δ atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun k ↦ (hδ_pos k).le) hδ_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hchoice : ∀ t : ℝ, ∃ y : E, (t = 0 → y = x) ∧ (t ∈ Set.Ico (0 : ℝ) (δ 0) → y ∈ S) ∧
      (∀ K : ℕ, t ∈ Set.Ioo (0 : ℝ) (δ K) → ‖t⁻¹ • (y - x) - v‖ < 1 / ((K : ℝ) + 1)) := fun t ↦ by
    rcases em (t ∈ Set.Ioo (0 : ℝ) (δ 0)) with ht | ht
    · have hex_m : ∃ m : ℕ, δ m ≤ t :=
        let ⟨m, hm⟩ := (hδ_lim.eventually (Iio_mem_nhds ht.1)).exists; ⟨m, hm.le⟩
      let m := @Nat.find (fun m ↦ δ m ≤ t) (Classical.decPred _) hex_m
      have hm_spec : δ m ≤ t := @Nat.find_spec (fun m ↦ δ m ≤ t) (Classical.decPred _) hex_m
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ not_lt_of_ge (h0 ▸ hm_spec) ht.2
      have hlt : t < δ (m - 1) := lt_of_not_ge (@Nat.find_min (fun m ↦ δ m ≤ t)
        (Classical.decPred _) hex_m (m - 1) (Nat.sub_lt hm_pos Nat.one_pos))
      have hδr : δ (m - 1) ≤ r (m - 1) := by cases m - 1 <;> exact min_le_left _ _
      rcases hr (m - 1) t ⟨ht.1, hlt.trans_le hδr⟩ with ⟨y, hyS, hy_err⟩
      refine ⟨y, fun h0 ↦ absurd h0 ht.1.ne', fun _ ↦ hyS, fun K hK ↦
        hy_err.trans_le (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (not_lt.mp fun hgt ↦ not_lt_of_ge
            (((Nat.sub_add_cancel hm_pos).symm ▸ hm_spec).trans'
              (hδ_anti (Nat.succ_le_of_lt hgt))) hK.2) 1))⟩
    · exact ⟨x, fun _ ↦ rfl, fun _ ↦ hx, fun K hK ↦
        absurd ⟨hK.1, hK.2.trans_le (hδ_anti (Nat.zero_le K))⟩ ht⟩
  choose ξ hξ0 hξS hξ_err using hchoice
  refine ⟨δ 0, hδ_pos 0, ξ, hξ0 0 rfl, hξS, Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  rcases exists_nat_one_div_lt hη with ⟨K, hK⟩
  filter_upwards [Ioo_mem_nhdsGT (hδ_pos K)] with t ht
  rw [dist_eq_norm]
  exact (hξ_err t K ht).trans hK

/-- Every semidifferentiable set-valued map at `(x, y)` is protodifferentiable at `(x, y)`. -/
theorem IsSemidifferentiableAt.isProtodifferentiableAt {F : X → Set Y} {x : X} {y : Y}
    (hF : IsSemidifferentiableAt F x y) : IsProtodifferentiableAt F x y := by
  refine ⟨hF.1, fun ⟨u, v⟩ huv ↦ exists_curve_of_forall_pos_eventually hF.1 fun ε hε ↦ ?_⟩
  have h_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y' ∈ F (x + t • u), ‖t⁻¹ • (y' - y) - v‖ < ε := by
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ t ∈ Set.Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)),
        ¬ ∃ y' ∈ F (x + t • u), ‖t⁻¹ • (y' - y) - v‖ < ε := fun n ↦ by
      by_contra hall; push Not at hall
      exact hnot (Filter.mem_of_superset (Ioo_mem_nhdsGT (by positivity)) hall)
    choose h hh_mem hh_bad using hex
    have hh_pos : ∀ n, 0 < h n := fun n ↦ (hh_mem n).1
    have hh_lim : Tendsto h atTop (𝓝 (0 : ℝ)) := squeeze_zero (fun n ↦ (hh_pos n).le)
      (fun n ↦ (hh_mem n).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    rcases hF.2.2 u v huv h (fun _ ↦ u) hh_pos hh_lim tendsto_const_nhds with ⟨vSeq, hvSeq, hv_mem⟩
    rcases (hv_mem.and ((tendsto_iff_norm_sub_tendsto_zero.mp hvSeq).eventually
      (Iio_mem_nhds hε))).exists with ⟨n, hn_mem, hn_close⟩
    exact hh_bad n ⟨y + h n • vSeq n, hn_mem, by rwa [inv_smul_add_smul_sub (hh_pos n).ne']⟩
  filter_upwards [h_ev, self_mem_nhdsWithin] with t ⟨y', hy', hy'_lt⟩ (ht : 0 < t)
  exact ⟨(x + t • u, y'), hy', by
    change ‖(t⁻¹ • (x + t • u - x) - u, t⁻¹ • (y' - y) - v)‖ < ε
    rw [Prod.norm_def, inv_smul_add_smul_sub ht.ne', sub_self, norm_zero]; exact max_lt hε hy'_lt⟩

/-- In a proper codomain `Y`, protodifferentiability combined with the Aubin property at `(x, y)`
implies semidifferentiability at `(x, y)`. -/
theorem isSemidifferentiableAt_of_isProtodifferentiableAt_hasAubinPropertyAt [ProperSpace Y]
    {F : X → Set Y} {x : X} {y : Y}
    (hproto : IsProtodifferentiableAt F x y) (haubin : HasAubinPropertyAt F x y) :
    IsSemidifferentiableAt F x y := by
  rcases haubin with ⟨hxy, -, U, hU, V, hV, L, hL, hLip⟩
  refine ⟨hxy, Set.eq_univ_of_forall fun u ↦ ?_, fun u v hv h uSeq hh_pos hh_lim hu_lim ↦ ?_⟩
  · let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hh_pos : ∀ n, 0 < h n := fun _ ↦ by positivity
    rcases eventually_atTop.mp ((tendsto_add_smul_nhds tendsto_one_div_add_atTop_nhds_zero_nat
        (tendsto_const_nhds (x := u))).eventually hU) with ⟨N, hN⟩
    choose ySeq hySeq_mem hySeq_le using fun n : ℕ ↦ hLip x (mem_of_mem_nhds hU)
      (x + h (n + N) • u) (hN (n + N) (Nat.le_add_left N n)) y ⟨hxy, mem_of_mem_nhds hV⟩
    let vSeq : ℕ → Y := fun n ↦ (h (n + N))⁻¹ • (ySeq n - y)
    have hv_ball : ∀ n, vSeq n ∈ Metric.closedBall (0 : Y) (L * ‖u‖) := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; have hhn := hh_pos (n + N)
      have hle : ‖y - ySeq n‖ ≤ L * (h (n + N) * ‖u‖) := by
        simpa [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hhn.le]
          using hySeq_le n
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hhn.le)).trans_eq
        (by field_simp [hhn.ne'])
    rcases (isCompact_closedBall (0 : Y) (L * ‖u‖)).isSeqCompact hv_ball with ⟨v, -, φ, hφ, hv_lim⟩
    have hshift := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
    exact ⟨v, mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun n ↦ h (φ n + N),
      fun n ↦ (u, vSeq (φ n)), fun n ↦ hh_pos (φ n + N),
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hshift,
      tendsto_const_nhds.prodMk_nhds hv_lim, fun n ↦ by
        simpa [vSeq, add_smul_inv_smul_sub (hh_pos (φ n + N)).ne'] using hySeq_mem (φ n)⟩⟩
  · rcases hproto.2 (u, v) hv with ⟨ε, hε, ξ, -, hξ_mem, hξ_lim⟩
    have hh_gt := tendsto_nhdsGT_of_pos hh_pos hh_lim
    have hsec₁ := (continuous_fst.tendsto (u, v)).comp (hξ_lim.comp hh_gt)
    have hsec₂ := (continuous_snd.tendsto (u, v)).comp (hξ_lim.comp hh_gt)
    have hgood := ((hh_gt.eventually (Ioo_mem_nhdsGT hε)).mono fun _ hn ↦ hn.2).and
      ((((tendsto_add_smul_nhds hh_lim hsec₁).congr fun n ↦
          add_smul_inv_smul_sub (hh_pos n).ne' _ _).eventually hU).and
        ((((tendsto_add_smul_nhds hh_lim hsec₂).congr fun n ↦
          add_smul_inv_smul_sub (hh_pos n).ne' _ _).eventually hV).and
        ((tendsto_add_smul_nhds hh_lim hu_lim).eventually hU)))
    rcases eventually_atTop.mp hgood with ⟨N, hN⟩
    choose y' hy'_mem hy'_le using fun n : ℕ ↦
      have hn := hN (n + N) (Nat.le_add_left N n)
      hLip (ξ (h (n + N))).1 hn.2.1 (x + h (n + N) • uSeq (n + N)) hn.2.2.2 (ξ (h (n + N))).2
        ⟨hξ_mem _ ⟨(hh_pos _).le, hn.1⟩, hn.2.2.1⟩
    let ySeq : ℕ → Y := fun n ↦ if n < N then y else y' (n - N)
    let vSeq : ℕ → Y := fun n ↦ (h n)⁻¹ • (ySeq n - y)
    refine ⟨vSeq, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hsec₂).add
          (tendsto_const_nhds (x := L) |>.mul (tendsto_zero_iff_norm_tendsto_zero.mp
            (by simpa using hsec₁.sub hu_lim))))),
      eventually_atTop.mpr ⟨N, fun n hn ↦ by
        have hlt : ¬ n < N := not_lt.mpr hn
        simpa [vSeq, ySeq, hlt, Nat.sub_add_cancel hn, add_smul_inv_smul_sub (hh_pos n).ne']
          using hy'_mem (n - N)⟩⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    have hhn := hh_pos n; have hlt : ¬ n < N := not_lt.mpr hn
    have hle : ‖(ξ (h n)).2 - ySeq n‖ ≤ L * ‖(ξ (h n)).1 - (x + h n • uSeq n)‖ := by
      simpa [ySeq, hlt, Nat.sub_add_cancel hn] using hy'_le (n - N)
    have hdx : (h n)⁻¹ * ‖(ξ (h n)).1 - (x + h n • uSeq n)‖ =
        ‖(h n)⁻¹ • ((ξ (h n)).1 - x) - uSeq n‖ := by
      conv_lhs => rw [← Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), ← norm_smul]
      congr 1; rw [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ hhn.ne', one_smul]
    have htri : ‖vSeq n - v‖ ≤
        ‖(h n)⁻¹ • ((ξ (h n)).2 - y) - v‖ + (h n)⁻¹ * ‖(ξ (h n)).2 - ySeq n‖ := by
      rw [show vSeq n - v = ((h n)⁻¹ • ((ξ (h n)).2 - y) - v) +
        (h n)⁻¹ • (ySeq n - (ξ (h n)).2) by
        dsimp only [vSeq]; rw [sub_add_eq_add_sub, ← smul_add, sub_add_sub_cancel']]
      simpa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), norm_sub_rev (ySeq n)]
        using norm_add_le ((h n)⁻¹ • ((ξ (h n)).2 - y) - v) ((h n)⁻¹ • (ySeq n - (ξ (h n)).2))
    have hlip_s : (h n)⁻¹ * ‖(ξ (h n)).2 - ySeq n‖ ≤
        L * ‖(h n)⁻¹ • ((ξ (h n)).1 - x) - uSeq n‖ := by
      rw [← hdx, mul_left_comm]; exact mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hhn.le)
    linarith
end Semidiff

/-! ### Directional semi-compactness and composition calculus -/

section Composition
/-- Composition `(G ∘ F)(x) = ⋃ q ∈ F x, G q` of `F : X → Set Q` and `G : Q → Set Y`. -/
def setValuedComp {X Q Y : Type*} (G : Q → Set Y) (F : X → Set Q) : X → Set Y :=
  fun x ↦ SetValuedMap.image G (F x)

lemma setValuedComp_def {X Q Y : Type*} (G : Q → Set Y) (F : X → Set Q) :
    setValuedComp G F = fun x ↦ SetValuedMap.image G (F x) := rfl

@[simp, grind =] lemma mem_setValuedComp_iff {X Q Y : Type*} {G : Q → Set Y} {F : X → Set Q}
    {x : X} {y : Y} : y ∈ setValuedComp G F x ↔ ∃ q ∈ F x, y ∈ G q := SetValuedMap.mem_image_iff

section ConvexComp
variable {X Q Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup Y] [Module ℝ Y]

/-- If `F : X → Set Q` and `G : Q → Set Y` have convex graphs, then `setValuedComp G F` also has a
convex graph. -/
theorem convex_graph_setValuedComp {F : X → Set Q} {G : Q → Set Y}
    (hF : Convex ℝ (SetValuedMap.graph F)) (hG : Convex ℝ (SetValuedMap.graph G)) :
    Convex ℝ (SetValuedMap.graph (setValuedComp G F)) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ a b ha hb hab
  rcases mem_setValuedComp_iff.mp (SetValuedMap.mem_graph_iff.mp hp₁) with ⟨q₁, hq₁F, hq₁G⟩
  rcases mem_setValuedComp_iff.mp (SetValuedMap.mem_graph_iff.mp hp₂) with ⟨q₂, hq₂F, hq₂G⟩
  have hqF : (a • x₁ + b • x₂, a • q₁ + b • q₂) ∈ SetValuedMap.graph F :=
    hF (x := (x₁, q₁)) hq₁F (y := (x₂, q₂)) hq₂F ha hb hab
  have hqG : (a • q₁ + b • q₂, a • y₁ + b • y₂) ∈ SetValuedMap.graph G :=
    hG (x := (q₁, y₁)) hq₁G (y := (q₂, y₂)) hq₂G ha hb hab
  exact SetValuedMap.mem_graph_iff.mpr (mem_setValuedComp_iff.mpr
    ⟨a • q₁ + b • q₂, SetValuedMap.mem_graph_iff.mp hqF, SetValuedMap.mem_graph_iff.mp hqG⟩)

/-- Convex graphical-derivative composition upper bound: if `F : X → Set Q` and `G : Q → Set Y`
have convex graphs and `(x, q) ∈ SetValuedMap.graph F`, `(q, y) ∈ SetValuedMap.graph G`, then the
graph of `graphicalDeriv (setValuedComp G F) x y` is contained in the closure of the graph of
`setValuedComp (graphicalDeriv G q y) (graphicalDeriv F x q)`. -/
theorem graphicalDeriv_comp_subset_closure_of_convex
    [TopologicalSpace X] [ContinuousSMul ℝ X] [TopologicalSpace Q] [ContinuousSMul ℝ Q]
    [TopologicalSpace Y] [ContinuousSMul ℝ Y]
    {F : X → Set Q} {G : Q → Set Y} {x : X} {q : Q} {y : Y}
    (hF : Convex ℝ (SetValuedMap.graph F)) (hG : Convex ℝ (SetValuedMap.graph G))
    (hxq : (x, q) ∈ SetValuedMap.graph F) (hqy : (q, y) ∈ SetValuedMap.graph G) :
    SetValuedMap.graph (graphicalDeriv (setValuedComp G F) x y) ⊆
      closure (SetValuedMap.graph
        (setValuedComp (graphicalDeriv G q y) (graphicalDeriv F x q))) := by
  have hconv : Convex ℝ (SetValuedMap.graph (setValuedComp G F)) := convex_graph_setValuedComp hF hG
  have hxy : (x, y) ∈ SetValuedMap.graph (setValuedComp G F) :=
    SetValuedMap.mem_graph_iff.mpr (mem_setValuedComp_iff.mpr
      ⟨q, SetValuedMap.mem_graph_iff.mp hxq, SetValuedMap.mem_graph_iff.mp hqy⟩)
  rw [graph_graphicalDeriv, posTangentConeAt_eq_closure_cone_of_convex hconv hxy]
  refine closure_mono ?_
  rintro _ ⟨t, ht, ⟨x', y'⟩, hxy', rfl⟩
  rcases mem_setValuedComp_iff.mp (SetValuedMap.mem_graph_iff.mp hxy') with ⟨q', hq'F, hq'G⟩
  have hdF : q' - q ∈ graphicalDeriv F x q (x' - x) :=
    mem_graphicalDeriv_iff.mpr
      (sub_mem_posTangentConeAt_of_convex hF hxq (y := (x', q')) hq'F)
  have hdG : y' - y ∈ graphicalDeriv G q y (q' - q) :=
    mem_graphicalDeriv_iff.mpr
      (sub_mem_posTangentConeAt_of_convex hG hqy (y := (q', y')) hq'G)
  exact SetValuedMap.mem_graph_iff.mpr (mem_setValuedComp_iff.mpr
    ⟨t • (q' - q), smul_mem_graphicalDeriv hdF ht, smul_mem_graphicalDeriv hdG ht⟩)
end ConvexComp

section SemiCompact
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [TopologicalSpace Y]

/-- Directional semi-compactness of `F : X → Set Y` at `x`. -/
def IsDirectionallySemiCompactAt (F : X → Set Y) (x : X) : Prop :=
  x ∈ closure (SetValuedMap.dom F) ∧
    ∀ (h : ℕ → ℝ) (uSeq : ℕ → X) (u : X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
      Tendsto uSeq atTop (𝓝 u) → (∀ n, x + h n • uSeq n ∈ SetValuedMap.dom F) →
        ∃ (ySeq : ℕ → Y) (y₀ : Y) (φ : ℕ → ℕ), (∀ n, ySeq n ∈ F (x + h n • uSeq n)) ∧
          StrictMono φ ∧ Tendsto (ySeq ∘ φ) atTop (𝓝 y₀)

lemma isDirectionallySemiCompactAt_def (F : X → Set Y) (x : X) : IsDirectionallySemiCompactAt F x =
    (x ∈ closure (SetValuedMap.dom F) ∧
      ∀ (h : ℕ → ℝ) (uSeq : ℕ → X) (u : X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto uSeq atTop (𝓝 u) → (∀ n, x + h n • uSeq n ∈ SetValuedMap.dom F) →
          ∃ (ySeq : ℕ → Y) (y₀ : Y) (φ : ℕ → ℕ), (∀ n, ySeq n ∈ F (x + h n • uSeq n)) ∧
            StrictMono φ ∧ Tendsto (ySeq ∘ φ) atTop (𝓝 y₀)) := rfl

@[simp, grind =] lemma isDirectionallySemiCompactAt_iff {F : X → Set Y} {x : X} :
    IsDirectionallySemiCompactAt F x ↔ x ∈ closure (SetValuedMap.dom F) ∧
      ∀ (h : ℕ → ℝ) (uSeq : ℕ → X) (u : X), (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto uSeq atTop (𝓝 u) → (∀ n, x + h n • uSeq n ∈ SetValuedMap.dom F) →
          ∃ (ySeq : ℕ → Y) (y₀ : Y) (φ : ℕ → ℕ), (∀ n, ySeq n ∈ F (x + h n • uSeq n)) ∧
            StrictMono φ ∧ Tendsto (ySeq ∘ φ) atTop (𝓝 y₀) := Iff.rfl

/-- Compact-range sufficient condition for directional semi-compactness. -/
theorem isDirectionallySemiCompactAt_of_subset_isCompact [FirstCountableTopology Y]
    {F : X → Set Y} {x : X} (hx : x ∈ closure (SetValuedMap.dom F))
    (hK : ∃ K : Set Y, IsCompact K ∧ ∀ z, F z ⊆ K) : IsDirectionallySemiCompactAt F x := by
  rcases hK with ⟨K, hK_comp, hFK⟩
  refine ⟨hx, fun h uSeq _ _ _ _ hdom ↦ ?_⟩
  choose ySeq hySeq using fun n ↦ hdom n
  rcases hK_comp.isSeqCompact (fun n ↦ hFK _ (hySeq n)) with ⟨y₀, -, φ, hφ, hlim⟩
  exact ⟨ySeq, y₀, φ, hySeq, hφ, hlim⟩
end SemiCompact

/-- Upper estimate for the graphical derivative of `setValuedComp G F` under closed graphs,
directional semi-compactness of `Ξ (x', y') = F x' ∩ SetValuedMap.inv G y'`, and
`graphicalDeriv Ξ (x, y) q (0, 0) = {0}` for all `q ∈ Ξ (x, y)`. -/
theorem graphicalDeriv_comp_subset_of_isDirectionallySemiCompactAt
    {X Q Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [ProperSpace Q]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Set Q} {G : Q → Set Y} {x : X} {y : Y}
    (hF : IsClosed (SetValuedMap.graph F)) (hG : IsClosed (SetValuedMap.graph G))
    (hDSC : IsDirectionallySemiCompactAt (fun p : X × Y ↦ F p.1 ∩ SetValuedMap.inv G p.2) (x, y))
    (hqual : ∀ q ∈ F x ∩ SetValuedMap.inv G y,
      graphicalDeriv (fun p : X × Y ↦ F p.1 ∩ SetValuedMap.inv G p.2) (x, y) q (0, 0) = {0})
    (u : X) :
    graphicalDeriv (setValuedComp G F) x y u ⊆
      ⋃ q ∈ F x ∩ SetValuedMap.inv G y,
        setValuedComp (graphicalDeriv G q y) (graphicalDeriv F x q) u := fun v hv ↦ by
  let Ξ : X × Y → Set Q := fun p ↦ F p.1 ∩ SetValuedMap.inv G p.2
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
  rcases hDSC.2 h w (u, v) hh_pos hh_lim hw_lim (fun n ↦
      let ⟨q, hqF, hqG⟩ := mem_setValuedComp_iff.mp (hmem n); ⟨q, hqF, hqG⟩) with
    ⟨qSeq, q₀, φ, hqSeq, hφ, hq_lim⟩
  let t := fun n ↦ h (φ n); let uSeq := fun n ↦ (w (φ n)).1
  let vSeq := fun n ↦ (w (φ n)).2; let q' := fun n ↦ qSeq (φ n)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ hh_pos (φ n)
  have ht_lim : Tendsto t atTop (𝓝 (0 : ℝ)) := hh_lim.comp hφ.tendsto_atTop
  have hu_lim := (continuous_fst.tendsto (u, v)).comp (hw_lim.comp hφ.tendsto_atTop)
  have hv_lim := (continuous_snd.tendsto (u, v)).comp (hw_lim.comp hφ.tendsto_atTop)
  have hq₀ : q₀ ∈ F x ∩ SetValuedMap.inv G y :=
    ⟨hF.mem_of_tendsto ((tendsto_add_smul_nhds ht_lim hu_lim).prodMk_nhds hq_lim)
        (Eventually.of_forall fun n ↦ (hqSeq (φ n)).1),
      hG.mem_of_tendsto (hq_lim.prodMk_nhds (tendsto_add_smul_nhds ht_lim hv_lim))
        (Eventually.of_forall fun n ↦ (hqSeq (φ n)).2)⟩
  let d : ℕ → Q := fun n ↦ (t n)⁻¹ • (q' n - q₀)
  by_cases hbdd : ∃ M : ℝ, ∃ᶠ n in atTop, ‖d n‖ ≤ M
  · rcases hbdd with ⟨M, hfreq⟩
    rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ, hψ_le⟩
    rcases (isCompact_closedBall (0 : Q) M).isSeqCompact
        (fun k ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hψ_le k) with
      ⟨dq, -, ρ, hρ, hdq_lim⟩
    let idx := fun k ↦ ψ (ρ k); have hidx := (hψ.comp hρ).tendsto_atTop
    exact mem_biUnion hq₀ (mem_setValuedComp_iff.mpr ⟨dq,
      mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun k ↦ t (idx k),
        fun k ↦ (uSeq (idx k), d (idx k)), fun k ↦ ht_pos (idx k), ht_lim.comp hidx,
        (hu_lim.comp hidx).prodMk_nhds hdq_lim, fun k ↦ by
          simpa [d, add_smul_inv_smul_sub (ht_pos (idx k)).ne'] using (hqSeq (φ (idx k))).1⟩,
      mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun k ↦ t (idx k),
        fun k ↦ (d (idx k), vSeq (idx k)), fun k ↦ ht_pos (idx k), ht_lim.comp hidx,
        hdq_lim.prodMk_nhds (hv_lim.comp hidx), fun k ↦ by
          simpa [d, add_smul_inv_smul_sub (ht_pos (idx k)).ne'] using (hqSeq (φ (idx k))).2⟩⟩)
  · exfalso; push Not at hbdd
    have hdn_top : Tendsto (fun n ↦ ‖d n‖) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ (hbdd M).mono fun _ hn ↦ hn.le
    have hdn_eq : ∀ n, ‖d n‖ = (t n)⁻¹ * ‖q' n - q₀‖ := fun n ↦ by
      simp [d, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le)]
    rcases eventually_atTop.mp ((hdn_top.eventually (Ioi_mem_atTop 0)).mono fun n hn ↦
        pos_of_mul_pos_right (hdn_eq n ▸ hn) (inv_nonneg.mpr (ht_pos n).le)) with ⟨N, hN⟩
    let s : ℕ → ℝ := fun n ↦ ‖q' (n + N) - q₀‖
    have hs_pos : ∀ n, 0 < s n := fun n ↦ hN (n + N) (Nat.le_add_left N n)
    have hratio : Tendsto (fun n ↦ t (n + N) / s n) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_inv_atTop_zero.comp (hdn_top.comp (tendsto_add_atTop_nat N))).congr fun n ↦ by
        dsimp only [Function.comp_def]; rw [hdn_eq (n + N), mul_inv, inv_inv, div_eq_mul_inv]
    let z : ℕ → Q := fun n ↦ (s n)⁻¹ • (q' (n + N) - q₀)
    have hz_norm : ∀ n, ‖z n‖ = 1 := fun n ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hs_pos n).le),
        inv_mul_cancel₀ (hs_pos n).ne']
    rcases (isCompact_closedBall (0 : Q) 1).isSeqCompact
        (fun n ↦ by rw [Metric.mem_closedBall, dist_zero_right, hz_norm n]) with
      ⟨z₀, -, ψ, hψ, hz_lim⟩
    have hz₀_norm : ‖z₀‖ = 1 := tendsto_nhds_unique hz_lim.norm (by simp [hz_norm])
    have hshift := (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
    have hz₀_mem : z₀ ∈ graphicalDeriv Ξ (x, y) q₀ (0, 0) :=
      mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨fun k ↦ s (ψ k), fun k ↦ (((t (ψ k + N) / s (ψ k)) • uSeq (ψ k + N),
            (t (ψ k + N) / s (ψ k)) • vSeq (ψ k + N)), z (ψ k)), fun k ↦ hs_pos (ψ k),
          (tendsto_iff_norm_sub_tendsto_zero.mp hq_lim).comp hshift,
          ((by simpa using (hratio.comp hψ.tendsto_atTop).smul (hu_lim.comp hshift) :
              Tendsto _ atTop (𝓝 (0 : X))).prodMk_nhds
            (by simpa using (hratio.comp hψ.tendsto_atTop).smul (hv_lim.comp hshift) :
              Tendsto _ atTop (𝓝 (0 : Y)))).prodMk_nhds hz_lim, fun k ↦ by
            have hs_ne : s (ψ k) ≠ 0 := (hs_pos (ψ k)).ne'
            have hq_eq : q₀ + s (ψ k) • z (ψ k) = qSeq (φ (ψ k + N)) :=
              add_smul_inv_smul_sub hs_ne q₀ (qSeq (φ (ψ k + N)))
            have hu_eq : x + s (ψ k) • ((t (ψ k + N) / s (ψ k)) • uSeq (ψ k + N)) =
                x + h (φ (ψ k + N)) • (w (φ (ψ k + N))).1 := by
              rw [smul_smul, mul_div_cancel₀ _ hs_ne]
            have hv_eq : y + s (ψ k) • ((t (ψ k + N) / s (ψ k)) • vSeq (ψ k + N)) =
                y + h (φ (ψ k + N)) • (w (φ (ψ k + N))).2 := by
              rw [smul_smul, mul_div_cancel₀ _ hs_ne]
            change (q₀ + s (ψ k) • z (ψ k)) ∈ F (x + s (ψ k) • ((t (ψ k + N) / s (ψ k)) •
                uSeq (ψ k + N))) ∧ y + s (ψ k) • ((t (ψ k + N) / s (ψ k)) • vSeq (ψ k + N)) ∈
                G (q₀ + s (ψ k) • z (ψ k))
            rw [hq_eq, hu_eq, hv_eq]
            exact hqSeq (φ (ψ k + N))⟩
    rw [hqual q₀ hq₀, mem_singleton_iff] at hz₀_mem
    rw [hz₀_mem, norm_zero] at hz₀_norm; norm_num at hz₀_norm

section InterZero
variable {X Q Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Upper bound on the vertical graphical derivative of
`Ξ (x', y') = F x' ∩ SetValuedMap.inv G y'` via the graphical derivatives of `F` and `G`. -/
theorem graphicalDeriv_inter_zero_subset (F : X → Set Q) (G : Q → Set Y) (x : X) (y : Y) (q : Q) :
    graphicalDeriv (fun p : X × Y ↦ F p.1 ∩ SetValuedMap.inv G p.2) (x, y) q (0, 0) ⊆
      graphicalDeriv F x q 0 ∩ {dq | (0 : Y) ∈ graphicalDeriv G q y dq} := fun dq hdq ↦ by
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hdq with ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
  have hu := (continuous_fst.comp continuous_fst |>.tendsto ((0, 0), dq)).comp hw_lim
  have hv := (continuous_snd.comp continuous_fst |>.tendsto ((0, 0), dq)).comp hw_lim
  have hdq' := (continuous_snd.tendsto ((0, 0), dq)).comp hw_lim
  exact ⟨mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨h, fun n ↦ ((w n).1.1, (w n).2),
      hh_pos, hh_lim, hu.prodMk_nhds hdq', fun n ↦ (hmem n).1⟩,
    mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨h, fun n ↦ ((w n).2, (w n).1.2),
      hh_pos, hh_lim, hdq'.prodMk_nhds hv, fun n ↦ (hmem n).2⟩⟩

/-- Sufficient qualification condition for `graphicalDeriv Ξ (x, y) q (0, 0) = {0}`. -/
theorem graphicalDeriv_inter_zero_eq_singleton_zero {F : X → Set Q} {G : Q → Set Y}
    {x : X} {y : Y} {q : Q} (hq : q ∈ F x ∩ SetValuedMap.inv G y)
    (hsub : graphicalDeriv F x q 0 ∩ {dq | (0 : Y) ∈ graphicalDeriv G q y dq} ⊆ {0}) :
    graphicalDeriv (fun p : X × Y ↦ F p.1 ∩ SetValuedMap.inv G p.2) (x, y) q (0, 0) = {0} :=
  Subset.antisymm ((graphicalDeriv_inter_zero_subset F G x y q).trans hsub)
    (singleton_subset_iff.mpr (zero_mem_graphicalDeriv_zero_of_mem_graph hq))
end InterZero
end Composition

/-! ### Inner calmness and continuous linear image tangent cones -/

section InnerCalmness
variable {X Y : Type*} [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]

/-- A set-valued map `F : X → Set Y` is inner calm at `(x, y)` if `(x, y) ∈ SetValuedMap.graph F`
and some `κ > 0` controls selections `ySeq n ∈ F (xSeq n)` along every `xSeq n → x` in `dom F`. -/
def IsInnerCalmAt (F : X → Set Y) (x : X) (y : Y) : Prop :=
  (x, y) ∈ SetValuedMap.graph F ∧ ∃ κ > (0 : ℝ), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
    (∀ n, xSeq n ∈ SetValuedMap.dom F) →
      ∃ ySeq : ℕ → Y, ∀ᶠ n in atTop, ySeq n ∈ F (xSeq n) ∧ ‖ySeq n - y‖ ≤ κ * ‖xSeq n - x‖

lemma isInnerCalmAt_def (F : X → Set Y) (x : X) (y : Y) : IsInnerCalmAt F x y =
    ((x, y) ∈ SetValuedMap.graph F ∧ ∃ κ > (0 : ℝ), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      (∀ n, xSeq n ∈ SetValuedMap.dom F) →
        ∃ ySeq : ℕ → Y, ∀ᶠ n in atTop, ySeq n ∈ F (xSeq n) ∧ ‖ySeq n - y‖ ≤ κ * ‖xSeq n - x‖) := rfl

@[simp, grind =] lemma isInnerCalmAt_iff {F : X → Set Y} {x : X} {y : Y} : IsInnerCalmAt F x y ↔
    (x, y) ∈ SetValuedMap.graph F ∧ ∃ κ > (0 : ℝ), ∀ xSeq : ℕ → X, Tendsto xSeq atTop (𝓝 x) →
      (∀ n, xSeq n ∈ SetValuedMap.dom F) →
        ∃ ySeq : ℕ → Y, ∀ᶠ n in atTop, ySeq n ∈ F (xSeq n) ∧ ‖ySeq n - y‖ ≤ κ * ‖xSeq n - x‖ :=
  Iff.rfl
end InnerCalmness

/-- If `z ↦ L ⁻¹' {z} ∩ S` is inner calm at `(L p, p)` and `E` is proper, then the positive
tangent cone of `L '' S` at `L p` equals `L '' posTangentConeAt S p`. -/
theorem posTangentConeAt_image_linear_eq_of_isInnerCalmAt
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {S : Set E} {p : E}
    (hcalm : IsInnerCalmAt (fun z : F ↦ L ⁻¹' {z} ∩ S) (L p) p) :
    posTangentConeAt (L '' S) (L p) = L '' posTangentConeAt S p := by
  refine Subset.antisymm (fun w hw ↦ ?_) (image_posTangentConeAt_subset L S p)
  rcases hcalm with ⟨-, κ, hκ, hcalm_seq⟩
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hw with ⟨h, wSeq, hh_pos, hh_lim, hw_lim, hmem⟩
  let zSeq : ℕ → F := fun n ↦ L p + h n • wSeq n
  rcases hcalm_seq zSeq (tendsto_add_smul_nhds hh_lim hw_lim)
      (fun n ↦ let ⟨q, hqS, hLq⟩ := hmem n; ⟨q, hLq, hqS⟩) with ⟨pSeq, hp_ev⟩
  rcases eventually_atTop.mp
      (hp_ev.and (hw_lim.norm.eventually (ge_mem_nhds (lt_add_one ‖w‖)))) with ⟨N, hN⟩
  let vSeq : ℕ → E := fun n ↦ (h (n + N))⁻¹ • (pSeq (n + N) - p)
  have hv_ball : ∀ n, vSeq n ∈ Metric.closedBall (0 : E) (κ * (‖w‖ + 1)) := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; have hhn := hh_pos (n + N)
    rcases hN (n + N) (Nat.le_add_left N n) with ⟨⟨-, hle⟩, hwn⟩
    have hle' : ‖pSeq (n + N) - p‖ ≤ κ * (h (n + N) * ‖wSeq (n + N)‖) := by
      simpa [zSeq, norm_smul, Real.norm_of_nonneg hhn.le] using hle
    calc ‖vSeq n‖ = (h (n + N))⁻¹ * ‖pSeq (n + N) - p‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le)]
      _ ≤ (h (n + N))⁻¹ * (κ * (h (n + N) * ‖wSeq (n + N)‖)) := by gcongr
      _ = κ * ‖wSeq (n + N)‖ := by field_simp [hhn.ne']
      _ ≤ κ * (‖w‖ + 1) := by gcongr
  rcases (isCompact_closedBall (0 : E) (κ * (‖w‖ + 1))).isSeqCompact hv_ball with
    ⟨v, -, φ, hφ, hv_lim⟩
  have hshift := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  exact ⟨v, mem_posTangentConeAt_iff_exists_seq_pos.mpr ⟨fun n ↦ h (φ n + N), fun n ↦ vSeq (φ n),
      fun n ↦ hh_pos (φ n + N), hh_lim.comp hshift, hv_lim, fun n ↦ by
        rw [add_smul_inv_smul_sub (hh_pos (φ n + N)).ne']
        exact (hN (φ n + N) (Nat.le_add_left N (φ n))).1.1.2⟩,
    tendsto_nhds_unique ((L.continuous.tendsto v).comp hv_lim)
      ((hw_lim.comp hshift).congr fun n ↦ by
        have hLp : L (pSeq (φ n + N)) = zSeq (φ n + N) :=
          (hN (φ n + N) (Nat.le_add_left N (φ n))).1.1.1
        simp only [vSeq, L.map_smul, L.map_sub, hLp, zSeq,
          inv_smul_add_smul_sub (hh_pos (φ n + N)).ne', Function.comp_def])⟩

/-! ### Finite inequality constraints, MFCQ, derivability, and partial-MFCQ Aubin property -/

section InequalityConstraints
/-- The constraint set `{z ∈ B | ∀ i, g i z ≤ 0}` cut out of `B` by inequality functions `g`. -/
def constraintSet {ι E : Type*} (B : Set E) (g : ι → E → ℝ) : Set E := {z ∈ B | ∀ i, g i z ≤ 0}

lemma constraintSet_def {ι E : Type*} (B : Set E) (g : ι → E → ℝ) :
    constraintSet B g = {z ∈ B | ∀ i, g i z ≤ 0} := rfl

@[simp, grind =] lemma mem_constraintSet_iff {ι E : Type*} {B : Set E} {g : ι → E → ℝ} {z : E} :
    z ∈ constraintSet B g ↔ z ∈ B ∧ ∀ i, g i z ≤ 0 := Iff.rfl

/-- The active index set `{i | g i z = 0}` of an inequality family `g` at `z`. -/
def activeConstraintSet {ι E : Type*} (g : ι → E → ℝ) (z : E) : Set ι := {i | g i z = 0}

lemma activeConstraintSet_def {ι E : Type*} (g : ι → E → ℝ) (z : E) :
    activeConstraintSet g z = {i | g i z = 0} := rfl

@[simp, grind =] lemma mem_activeConstraintSet_iff {ι E : Type*} {g : ι → E → ℝ} {z : E} {i : ι} :
    i ∈ activeConstraintSet g z ↔ g i z = 0 := Iff.rfl

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linearized constraint cone `{v ∈ posTangentConeAt B z | ∀ i active, D(g i)(z) v ≤ 0}`. -/
def linearizedConstraintCone (B : Set E) (g : ι → E → ℝ) (z : E) : Set E :=
  {v ∈ posTangentConeAt B z | ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v ≤ 0}

lemma linearizedConstraintCone_def (B : Set E) (g : ι → E → ℝ) (z : E) :
    linearizedConstraintCone B g z =
      {v ∈ posTangentConeAt B z | ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v ≤ 0} := rfl

@[simp, grind =] lemma mem_linearizedConstraintCone_iff {B : Set E} {g : ι → E → ℝ} {z v : E} :
    v ∈ linearizedConstraintCone B g z ↔
      v ∈ posTangentConeAt B z ∧ ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v ≤ 0 := Iff.rfl

/-- Mangasarian–Fromovitz constraint qualification (MFCQ) for `g i z ≤ 0` inside `B` at `z`. -/
def HasInequalityMFCQ (B : Set E) (g : ι → E → ℝ) (z : E) : Prop :=
  ∃ v ∈ interior (posTangentConeAt B z), ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v < 0

lemma hasInequalityMFCQ_def (B : Set E) (g : ι → E → ℝ) (z : E) : HasInequalityMFCQ B g z =
    (∃ v ∈ interior (posTangentConeAt B z),
      ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v < 0) := rfl

@[simp, grind =] lemma hasInequalityMFCQ_iff {B : Set E} {g : ι → E → ℝ} {z : E} :
    HasInequalityMFCQ B g z ↔ ∃ v ∈ interior (posTangentConeAt B z),
      ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v < 0 := Iff.rfl

/-- The positive tangent cone of `constraintSet B g` at `z` is contained in the linearized
constraint cone when active constraints are Fréchet differentiable at `z`. -/
theorem posTangentConeAt_subset_linearizedConstraintCone {B : Set E} {g : ι → E → ℝ} {z : E}
    (hdiff : ∀ i ∈ activeConstraintSet g z, DifferentiableAt ℝ (g i) z) :
    posTangentConeAt (constraintSet B g) z ⊆ linearizedConstraintCone B g z := fun v hv ↦ by
  refine ⟨tangentConeAt_mono (fun _ h ↦ (mem_constraintSet_iff.mp h).1) hv, fun i hi ↦ ?_⟩
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hh_pos, hh_lim, hw_lim, hmem⟩
  have hlo := (hdiff i hi).hasFDerivAt.isLittleO.comp_tendsto (tendsto_add_smul_nhds hh_lim hw_lim)
  have hbig : (fun n ↦ z + h n • w n - z) =O[atTop] h :=
    Asymptotics.isBigO_iff.mpr ⟨‖v‖ + 1,
      (hw_lim.norm.eventually (ge_mem_nhds (lt_add_one ‖v‖))).mono fun n hn ↦ by
        rw [add_sub_cancel_left, norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)⟩
  have hsec : Tendsto (fun n ↦ (h n)⁻¹ * (g i (z + h n • w n) - g i z)) atTop
      (𝓝 (fderiv ℝ (g i) z v)) := by
    have hsum := (hlo.trans_isBigO hbig).tendsto_div_nhds_zero.add
      (((fderiv ℝ (g i) z).continuous.tendsto v).comp hw_lim)
    rw [zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    rw [add_sub_cancel_left, map_smul, smul_eq_mul]
    field_simp [(hh_pos n).ne']
    ring
  exact isClosed_Iic.mem_of_tendsto hsec (Eventually.of_forall fun n ↦
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hh_pos n).le)
      (by rw [mem_activeConstraintSet_iff.mp hi, sub_zero]; exact (hmem n).2 i))

private lemma eventually_add_smul_pert_mem_constraintSet [Finite ι] {B : Set E} {g : ι → E → ℝ}
    {z v v₀ : E} {c : ℝ} (hz : z ∈ constraintSet B g)
    (hB_cone : Convex ℝ (posTangentConeAt B z))
    (hB_step : ∀ w ∈ interior (posTangentConeAt B z), ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • w ∈ B)
    (hcont : ∀ i, ContinuousAt (g i) z)
    (hdiff : ∀ i ∈ activeConstraintSet g z, DifferentiableAt ℝ (g i) z)
    (hv : v ∈ linearizedConstraintCone B g z)
    (hv₀_int : v₀ ∈ interior (posTangentConeAt B z))
    (hv₀_neg : ∀ i ∈ activeConstraintSet g z, fderiv ℝ (g i) z v₀ < 0) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • (v + c • v₀) ∈ constraintSet B g := by
  have hw_int : v + c • v₀ ∈ interior (posTangentConeAt B z) := by
    rcases Metric.isOpen_iff.mp isOpen_interior v₀ hv₀_int with ⟨r, hr, hball⟩
    refine mem_interior.mpr ⟨Metric.ball (v + c • v₀) (c * r), fun y hy ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos hc hr)⟩
    let u : E := v₀ + c⁻¹ • (y - (v + c • v₀))
    have hu : u ∈ posTangentConeAt B z := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_lt_iff₀ hc]
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    have h1c : 1 + c ≠ 0 := by positivity
    rw [show y = (1 + c) • ((1 / (1 + c)) • v + (c / (1 + c)) • u) by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1c, mul_div_cancel₀ _ h1c, one_smul]
      simp only [u, smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]; abel]
    exact smul_mem_posTangentConeAt (hB_cone hv.1 hu (by positivity) (by positivity)
      (by field_simp [h1c])) (by positivity)
  refine (hB_step _ hw_int).and (Filter.eventually_all.mpr fun i ↦ ?_)
  by_cases hi : i ∈ activeConstraintSet g z
  · have hray : HasDerivAt (fun t : ℝ ↦ z + t • (v + c • v₀)) (v + c • v₀) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v + c • v₀)).const_add z
    have hfd : HasFDerivAt (g i) (fderiv ℝ (g i) z) (z + (0 : ℝ) • (v + c • v₀)) := by
      simpa using (hdiff i hi).hasFDerivAt
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hfd.comp_hasDerivAt 0 hray)).mono_left
      (nhdsGT_le_nhdsNE (0 : ℝ))
    have hneg : fderiv ℝ (g i) z (v + c • v₀) < 0 := by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [hv.2 i hi, mul_neg_of_pos_of_neg hc (hv₀_neg i hi)]
    filter_upwards [hsl.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin] with t ht (htp : 0 < t)
    have hgt : t⁻¹ * g i (z + t • (v + c • v₀)) < 0 := by
      simpa [slope_def_field, div_eq_inv_mul, mem_activeConstraintSet_iff.mp hi] using ht
    have hmul := mul_neg_of_pos_of_neg htp hgt
    rw [← mul_assoc, mul_inv_cancel₀ htp.ne', one_mul] at hmul; exact hmul.le
  · exact (((hcont i).tendsto.comp (tendsto_add_smul_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds (x := v + c • v₀)))).eventually
      (Iio_mem_nhds (lt_of_le_of_ne (hz.2 i) hi))).mono fun _ ht ↦ ht.le

/-- Under MFCQ, `posTangentConeAt (constraintSet B g) z = linearizedConstraintCone B g z`. -/
theorem posTangentConeAt_eq_linearizedConstraintCone_of_hasInequalityMFCQ [Finite ι]
    {B : Set E} {g : ι → E → ℝ} {z : E} (hz : z ∈ constraintSet B g)
    (hB_cone : Convex ℝ (posTangentConeAt B z))
    (hB_step : ∀ v ∈ interior (posTangentConeAt B z), ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ B)
    (hcont : ∀ i, ContinuousAt (g i) z)
    (hdiff : ∀ i ∈ activeConstraintSet g z, DifferentiableAt ℝ (g i) z)
    (hmfcq : HasInequalityMFCQ B g z) :
    posTangentConeAt (constraintSet B g) z = linearizedConstraintCone B g z := by
  refine Subset.antisymm (posTangentConeAt_subset_linearizedConstraintCone hdiff) fun v hv ↦ ?_
  rcases hmfcq with ⟨v₀, hv₀_int, hv₀_neg⟩
  refine (isClosed_posTangentConeAt (constraintSet B g) z).mem_of_tendsto
    (tendsto_add_smul_nhds tendsto_one_div_add_atTop_nhds_zero_nat (tendsto_const_nhds (x := v₀)))
    (Eventually.of_forall fun n ↦ mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t ↦ z + t • (v + (1 / ((n : ℝ) + 1)) • v₀))
      (eventually_add_smul_pert_mem_constraintSet hz hB_cone hB_step hcont hdiff hv
        hv₀_int hv₀_neg (by positivity))
      (tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦
        (inv_smul_add_smul_sub ht.ne' z _).symm)))

/-- Under MFCQ, `constraintSet B g` is geometrically derivable at `z`. -/
theorem isDerivableAt_of_hasInequalityMFCQ [Finite ι]
    {B : Set E} {g : ι → E → ℝ} {z : E} (hz : z ∈ constraintSet B g)
    (hB_cone : Convex ℝ (posTangentConeAt B z))
    (hB_step : ∀ v ∈ interior (posTangentConeAt B z), ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ B)
    (hcont : ∀ i, ContinuousAt (g i) z)
    (hdiff : ∀ i ∈ activeConstraintSet g z, DifferentiableAt ℝ (g i) z)
    (hmfcq : HasInequalityMFCQ B g z) : IsDerivableAt (constraintSet B g) z := fun v hv ↦ by
  rcases hmfcq with ⟨v₀, hv₀_int, hv₀_neg⟩
  refine exists_curve_of_forall_pos_eventually hz fun ε hε ↦ ?_
  let c : ℝ := ε / (‖v₀‖ + 1); have hc : 0 < c := by positivity
  filter_upwards [eventually_add_smul_pert_mem_constraintSet hz hB_cone hB_step hcont hdiff
      (posTangentConeAt_subset_linearizedConstraintCone hdiff hv) hv₀_int hv₀_neg hc,
      self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
  refine ⟨z + t • (v + c • v₀), ht, ?_⟩
  rw [inv_smul_add_smul_sub ht_pos.ne', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le]
  calc c * ‖v₀‖ < c * (‖v₀‖ + 1) := by gcongr; linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)
end InequalityConstraints

section PartialMFCQ
variable {ι X Y : Type*} [Finite ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_partialMFCQ_ball {B_X : Set X} {B_Y : Set Y} {g : ι → X × Y → ℝ}
    {x : X} {y : Y} {v : Y} (hxy : (x, y) ∈ constraintSet (B_X ×ˢ B_Y) g)
    (hB_nhds : B_X ×ˢ B_Y ∈ 𝓝 (x, y)) (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, y))
    (hv_neg : ∀ i ∈ activeConstraintSet g (x, y), fderiv ℝ (g i) (x, y) (0, v) < 0) :
    ∃ c > (0 : ℝ), ∃ M > (0 : ℝ), ∃ R > (0 : ℝ), ∀ p ∈ Metric.ball (x, y) R,
      p ∈ B_X ×ˢ B_Y ∧ ∀ i : ι, DifferentiableAt ℝ (g i) p ∧ ‖fderiv ℝ (g i) p‖ ≤ M ∧
        (i ∈ activeConstraintSet g (x, y) → fderiv ℝ (g i) p (0, v) ≤ -c) ∧
        (i ∉ activeConstraintSet g (x, y) → g i p ≤ 0) := by
  classical
  have := Fintype.ofFinite ι
  let val : ι → ℝ := fun i ↦ if i ∈ activeConstraintSet g (x, y) then
    -(fderiv ℝ (g i) (x, y) (0, v)) else 1
  have hval_pos : ∀ i : ι, 0 < val i := fun i ↦ by
    dsimp only [val]
    split_ifs with hi
    · exact neg_pos.mpr (hv_neg i hi)
    · exact one_pos
  let S : Finset ℝ := insert 1 (Finset.univ.image val)
  have hS_ne : S.Nonempty := Finset.insert_nonempty 1 (Finset.univ.image val)
  let m : ℝ := S.inf' hS_ne id
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hS_ne).mpr fun r hr ↦ by
    dsimp only [id]
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact one_pos
    · rcases Finset.mem_image.mp hr with ⟨i, -, rfl⟩
      exact hval_pos i
  let c : ℝ := m / 2
  have hc_pos : 0 < c := half_pos hm_pos
  have hc_lt : ∀ i ∈ activeConstraintSet g (x, y), fderiv ℝ (g i) (x, y) (0, v) < -c :=
      fun i hi ↦ by
    have hm_le : m ≤ val i := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem val (Finset.mem_univ i)))
    have hval_eq : val i = -(fderiv ℝ (g i) (x, y) (0, v)) := by
      dsimp only [val]
      split_ifs
      rfl
    linarith [show c < m from half_lt_self hm_pos]
  let M : ℝ := 1 + ∑ i : ι, ‖fderiv ℝ (g i) (x, y)‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hM_gt : ∀ i : ι, ‖fderiv ℝ (g i) (x, y)‖ < M := fun i ↦ by
    linarith [Finset.single_le_sum (f := fun j ↦ ‖fderiv ℝ (g j) (x, y)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)]
  have hloc : ∀ i : ι, ∀ᶠ p in 𝓝 (x, y), DifferentiableAt ℝ (g i) p ∧ ‖fderiv ℝ (g i) p‖ ≤ M ∧
      (i ∈ activeConstraintSet g (x, y) → fderiv ℝ (g i) p (0, v) ≤ -c) ∧
      (i ∉ activeConstraintSet g (x, y) → g i p ≤ 0) := fun i ↦ by
    rcases (hg i).contDiffOn (m := 1) le_rfl (by simp) with ⟨U_i, hU_i, hcd_i⟩
    rcases mem_nhds_iff.mp hU_i with ⟨O, hO_sub, hO_open, hpO⟩
    have hfc := ((hcd_i.mono hO_sub).continuousOn_fderiv_of_isOpen hO_open le_rfl).continuousAt
      (hO_open.mem_nhds hpO)
    refine (Filter.Eventually.mono (hO_open.mem_nhds hpO) fun p hp ↦
        ((hcd_i.mono hO_sub).differentiableOn one_ne_zero p hp).differentiableAt
          (hO_open.mem_nhds hp)).and
      (((hfc.norm.eventually (Iio_mem_nhds (hM_gt i))).mono fun _ hp ↦ hp.le).and ?_)
    by_cases hi : i ∈ activeConstraintSet g (x, y)
    · exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : X), v)).continuous.continuousAt.comp
        hfc).eventually (Iio_mem_nhds (hc_lt i hi))).mono fun _ hp ↦
          ⟨fun _ ↦ hp.le, fun h' ↦ absurd hi h'⟩
    · exact ((hg i).continuousAt.eventually
        (Iio_mem_nhds (lt_of_le_of_ne (hxy.2 i) hi))).mono fun _ hp ↦
          ⟨fun h' ↦ absurd h' hi, fun _ ↦ hp.le⟩
  rcases Metric.eventually_nhds_iff.mp (Filter.inter_mem hB_nhds
      (Filter.eventually_all.mpr hloc)) with ⟨R, hR_pos, hR⟩
  exact ⟨c, hc_pos, M, hM_pos, R, hR_pos, fun p hp ↦ hR (Metric.mem_ball.mp hp)⟩

/-- For a finite $C^1$ inequality constraint system `S = constraintSet (B_X ×ˢ B_Y) g`, if `(x, y)`
lies in `S` with `x ∈ interior B_X`, `y ∈ interior B_Y`, and partial MFCQ holds in `Y`, then the
implicit feasible-set map `x' ↦ {y' | (x', y') ∈ S}` has the Aubin property at `(x, y)`. -/
theorem hasAubinPropertyAt_of_partialMFCQ {B_X : Set X} {B_Y : Set Y} {g : ι → X × Y → ℝ}
    {x : X} {y : Y} (hxy : (x, y) ∈ constraintSet (B_X ×ˢ B_Y) g)
    (hx_int : x ∈ interior B_X) (hy_int : y ∈ interior B_Y)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, y))
    (hpmfcq : ∃ v : Y, ∀ i ∈ activeConstraintSet g (x, y), fderiv ℝ (g i) (x, y) (0, v) < 0) :
    HasAubinPropertyAt (fun x' ↦ {y' | (x', y') ∈ constraintSet (B_X ×ˢ B_Y) g}) x y := by
  let S : Set (X × Y) := constraintSet (B_X ×ˢ B_Y) g
  let F : X → Set Y := fun x' ↦ {y' | (x', y') ∈ S}
  rcases hpmfcq with ⟨v, hv_neg⟩
  have hB_nhds : B_X ×ˢ B_Y ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (mem_interior_iff_mem_nhds.mp hx_int)
      (mem_interior_iff_mem_nhds.mp hy_int)
  rcases exists_partialMFCQ_ball hxy hB_nhds hg hv_neg with ⟨c, hc_pos, M, hM_pos, R, hR_pos, hR⟩
  have hclosed : ∃ W ∈ 𝓝 (x, y), IsClosed (SetValuedMap.graph F ∩ W) := by
    let W : Set (X × Y) := Metric.closedBall (x, y) (R / 2)
    have hW_sub : W ⊆ Metric.ball (x, y) R := Metric.closedBall_subset_ball (half_lt_self hR_pos)
    refine ⟨W, Metric.closedBall_mem_nhds (x, y) (half_pos hR_pos), ?_⟩
    rw [show SetValuedMap.graph F ∩ W = W ∩ ⋂ i : ι, (W ∩ g i ⁻¹' Set.Iic 0) from by
      ext p; simp only [SetValuedMap.mem_graph_iff, F, S, mem_inter_iff, mem_constraintSet_iff,
        mem_iInter, mem_preimage, mem_Iic, mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hgp⟩, hpW⟩ ↦ ⟨hpW, fun i ↦ ⟨hpW, hgp i⟩⟩,
        fun ⟨hpW, h⟩ ↦ ⟨⟨(hR p (hW_sub hpW)).1, fun i ↦ (h i).2⟩, hpW⟩⟩]
    exact Metric.isClosed_closedBall.inter (isClosed_iInter fun i ↦
      ContinuousOn.preimage_isClosed_of_isClosed
        (fun p hp ↦ ((hR p (hW_sub hp)).2 i).1.continuousAt.continuousWithinAt)
        Metric.isClosed_closedBall isClosed_Iic)
  let L : ℝ := (M / c) * ‖v‖; let δ : ℝ := R / (2 + 4 * L)
  have hL_nn : 0 ≤ L := mul_nonneg (div_nonneg hM_pos.le hc_pos.le) (norm_nonneg v)
  have hδ_pos : 0 < δ := div_pos hR_pos (by linarith)
  have hδ_lt : δ < R := div_lt_self hR_pos (by linarith)
  have hδ_bnd : δ + 2 * L * δ < R := by
    have : δ + 2 * L * δ = R / 2 := by
      dsimp only [δ]; field_simp [show (2 + 4 * L : ℝ) ≠ 0 by linarith]; ring
    linarith
  refine ⟨hxy, hclosed, Metric.ball x δ, Metric.ball_mem_nhds x hδ_pos, Metric.ball y δ,
    Metric.ball_mem_nhds y hδ_pos, L, hL_nn, fun x₁ hx₁ x₂ hx₂ y₁ ⟨hy₁F, hy₁V⟩ ↦ ?_⟩
  let t : ℝ := (M / c) * ‖x₁ - x₂‖; let y₂ : Y := y₁ + t • v
  have ht_nn : 0 ≤ t := mul_nonneg (div_nonneg hM_pos.le hc_pos.le) (norm_nonneg _)
  rw [Metric.mem_ball, dist_eq_norm] at hx₁ hx₂ hy₁V
  have hdx_le : ‖x₁ - x₂‖ ≤ 2 * δ := by
    have := norm_sub_le (x₁ - x) (x₂ - x); rw [sub_sub_sub_cancel_right] at this; linarith
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) t, (x₂, y₁ + s • v) ∈ Metric.ball (x, y) R := fun s hs ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖(x₂ - x, y₁ + s • v - y)‖ < R
    rw [Prod.norm_def]; refine max_lt (hx₂.trans hδ_lt) ?_
    have htri : ‖y₁ + s • v - y‖ ≤ ‖y₁ - y‖ + s * ‖v‖ := by
      rw [show y₁ + s • v - y = (y₁ - y) + s • v by abel]
      simpa [norm_smul, Real.norm_of_nonneg hs.1] using norm_add_le (y₁ - y) (s • v)
    have hst : s * ‖v‖ ≤ L * ‖x₁ - x₂‖ :=
      (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)).trans_eq (by dsimp only [t, L]; ring)
    nlinarith
  refine ⟨y₂, ⟨(hR _ (hseg t ⟨ht_nn, le_rfl⟩)).1, fun i ↦ ?_⟩, by
    rw [show y₁ - y₂ = -(t • v) by simp [y₂], norm_neg, norm_smul, Real.norm_of_nonneg ht_nn]
    dsimp only [t, L]; ring_nf; exact le_rfl⟩
  by_cases hi : i ∈ activeConstraintSet g (x, y)
  · rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
    · have hx_eq : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (by
        have : 0 < M / c := div_pos hM_pos hc_pos; nlinarith [norm_nonneg (x₁ - x₂)]))
      rw [show y₂ = y₁ by simp [y₂, ← ht0], ← hx_eq]; exact hy₁F.2 i
    · have hgi_start : g i (x₂, y₁) ≤ M * ‖x₁ - x₂‖ := by
        have hp₁_ball : (x₁, y₁) ∈ Metric.ball (x, y) R := by
          rw [Metric.mem_ball, dist_eq_norm]
          change ‖(x₁ - x, y₁ - y)‖ < R
          rw [Prod.norm_def]; exact max_lt (hx₁.trans hδ_lt) (hy₁V.trans hδ_lt)
        have hbd := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun p hp ↦ ((hR p hp).2 i).1) (fun p hp ↦ ((hR p hp).2 i).2.1) (convex_ball (x, y) R)
          hp₁_ball (by simpa using hseg 0 ⟨le_rfl, ht_nn⟩)
        have hnp : ‖(x₂, y₁) - (x₁, y₁)‖ = ‖x₁ - x₂‖ := by
          change ‖(x₂ - x₁, y₁ - y₁)‖ = ‖x₁ - x₂‖
          rw [Prod.norm_def, sub_self, norm_zero, max_eq_left (norm_nonneg _), norm_sub_rev]
        rw [hnp, Real.norm_eq_abs] at hbd; linarith [(abs_le.mp hbd).2, hy₁F.2 i]
      let φ : ℝ → ℝ := fun s ↦ g i (x₂, y₁ + s • v)
      have hφd : ∀ s ∈ Set.Icc (0 : ℝ) t,
          HasDerivAt φ (fderiv ℝ (g i) (x₂, y₁ + s • v) (0, v)) s := fun s hs ↦
        ((hR _ (hseg s hs)).2 i).1.hasFDerivAt.comp_hasDerivAt s (by
          simpa only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] using
            ((hasDerivAt_id' s).smul_const ((0 : X), v)).const_add (x₂, y₁))
      rcases exists_hasDerivAt_eq_slope φ (fun s ↦ fderiv ℝ (g i) (x₂, y₁ + s • v) (0, v))
          ht_pos (fun s hs ↦ (hφd s hs).continuousAt.continuousWithinAt)
          (fun s hs ↦ hφd s (Ioo_subset_Icc_self hs)) with ⟨s, hs, hslope⟩
      have h1 : (φ t - φ 0) / t ≤ -c := by
        simpa [sub_zero, hslope] using ((hR _ (hseg s (Ioo_subset_Icc_self hs))).2 i).2.2.1 hi
      have hdrop : φ t - φ 0 ≤ -c * t := by
        simpa [div_mul_cancel₀ _ ht_pos.ne'] using mul_le_mul_of_nonneg_right h1 ht_pos.le
      have hct : c * t = M * ‖x₁ - x₂‖ := by dsimp only [t]; field_simp [hc_pos.ne']
      linarith [show φ 0 = g i (x₂, y₁) by simp [φ], show φ t = g i (x₂, y₂) from rfl]
  · exact ((hR _ (hseg t ⟨ht_nn, le_rfl⟩)).2 i).2.2.2 hi

/-- Under the hypotheses of `hasAubinPropertyAt_of_partialMFCQ` in a proper codomain `Y`, the
implicit feasible-set map is semidifferentiable at `(x, y)`. -/
theorem isSemidifferentiableAt_of_partialMFCQ [ProperSpace Y]
    {B_X : Set X} {B_Y : Set Y} {g : ι → X × Y → ℝ} {x : X} {y : Y}
    (hxy : (x, y) ∈ constraintSet (B_X ×ˢ B_Y) g)
    (hx_int : x ∈ interior B_X) (hy_int : y ∈ interior B_Y)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) (x, y))
    (hpmfcq : ∃ v : Y, ∀ i ∈ activeConstraintSet g (x, y), fderiv ℝ (g i) (x, y) (0, v) < 0) :
    IsSemidifferentiableAt (fun x' ↦ {y' | (x', y') ∈ constraintSet (B_X ×ˢ B_Y) g}) x y := by
  have hB_nhds : B_X ×ˢ B_Y ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod (mem_interior_iff_mem_nhds.mp hx_int)
      (mem_interior_iff_mem_nhds.mp hy_int)
  have hstep : ∀ w : X × Y, ∀ᶠ t in 𝓝[>] (0 : ℝ), (x, y) + t • w ∈ B_X ×ˢ B_Y := fun w ↦
    (tendsto_add_smul_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds (x := w))).eventually hB_nhds
  have hcone_univ : posTangentConeAt (B_X ×ˢ B_Y) (x, y) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
      (ξ := fun t ↦ (x, y) + t • w) (hstep w) (tendsto_const_nhds.congr'
        (Filter.Eventually.mono self_mem_nhdsWithin fun _ (ht : 0 < _) ↦
          (inv_smul_add_smul_sub ht.ne' (x, y) w).symm))
  rcases hpmfcq with ⟨v, hv⟩
  exact isSemidifferentiableAt_of_isProtodifferentiableAt_hasAubinPropertyAt
    ⟨hxy, isDerivableAt_of_hasInequalityMFCQ hxy (hcone_univ ▸ convex_univ) (fun w _ ↦ hstep w)
      (fun i ↦ (hg i).continuousAt) (fun i _ ↦ (hg i).differentiableAt one_ne_zero)
      ⟨(0, v), by simp [hcone_univ], hv⟩⟩
    (hasAubinPropertyAt_of_partialMFCQ hxy hx_int hy_int hg ⟨v, hv⟩)
end PartialMFCQ

/-! ### Nontrivial positive and negative witnesses on `ℝ` -/

section Witnesses
/-- Positive witness: `Set.Ici : ℝ → Set ℝ` has graphical derivative `Set.Ici u` at `(0, 0)`. -/
theorem graphicalDeriv_Ici_zero (u : ℝ) : graphicalDeriv Set.Ici (0 : ℝ) 0 u = Set.Ici u := by
  ext v; simp only [mem_graphicalDeriv_iff, mem_posTangentConeAt_iff_exists_seq_pos, mem_Ici]
  constructor
  · rintro ⟨h, w, hh_pos, -, hw_lim, hmem⟩
    have hnn : 0 ≤ v - u := isClosed_Ici.mem_of_tendsto (((continuous_snd.tendsto (u, v)).comp
      hw_lim).sub ((continuous_fst.tendsto (u, v)).comp hw_lim)) (Eventually.of_forall fun n ↦ by
        have h1 : h n * (w n).1 ≤ h n * (w n).2 := by simpa using hmem n
        exact nonneg_of_mul_nonneg_right (by dsimp only [Function.comp_def]; linarith) (hh_pos n))
    linarith
  · intro huv
    exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ (u, v), fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
      fun n ↦ by simpa [SetValuedMap.mem_graph_iff] using
        mul_le_mul_of_nonneg_left huv (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1))⟩

/-- Positive witness: `Set.Ici : ℝ → Set ℝ` is protodifferentiable at `(0, 0)`. -/
theorem isProtodifferentiableAt_Ici_zero : IsProtodifferentiableAt Set.Ici (0 : ℝ) 0 := by
  refine ⟨le_rfl, fun ⟨u, v⟩ huv ↦ ?_⟩
  have huv_le : u ≤ v := by
    have hv : v ∈ graphicalDeriv Set.Ici (0 : ℝ) 0 u := huv
    rwa [graphicalDeriv_Ici_zero u, mem_Ici] at hv
  exact ⟨1, one_pos, fun t ↦ (t * u, t * v), by simp, fun t ht ↦ by
      simpa [SetValuedMap.mem_graph_iff] using mul_le_mul_of_nonneg_left huv_le ht.1,
    tendsto_const_nhds.congr' (Filter.Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
      simp [Prod.smul_mk, ← mul_assoc, inv_mul_cancel₀ ht.ne'])⟩

/-- Positive witness: `Set.Ici : ℝ → Set ℝ` has the Aubin property at `(0, 0)`. -/
theorem hasAubinPropertyAt_Ici_zero : HasAubinPropertyAt Set.Ici (0 : ℝ) 0 := by
  refine ⟨le_rfl, ⟨Set.univ, Filter.univ_mem, by
      rw [inter_univ]; exact isClosed_le continuous_fst continuous_snd⟩,
    Set.univ, Filter.univ_mem, Set.univ, Filter.univ_mem, 1, zero_le_one,
    fun x₁ _ x₂ _ y₁ ⟨hy₁, _⟩ ↦ ⟨max y₁ x₂, le_max_right y₁ x₂, ?_⟩⟩
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total y₁ x₂ with hle | hle
  · rw [max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h1 : x₁ ≤ y₁ := hy₁
    exact (by linarith : x₂ - y₁ ≤ x₂ - x₁).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · rw [max_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _

/-- Positive witness: `Set.Ici : ℝ → Set ℝ` is semidifferentiable at `(0, 0)`. -/
theorem isSemidifferentiableAt_Ici_zero : IsSemidifferentiableAt Set.Ici (0 : ℝ) 0 :=
  isSemidifferentiableAt_of_isProtodifferentiableAt_hasAubinPropertyAt
    isProtodifferentiableAt_Ici_zero hasAubinPropertyAt_Ici_zero

/-- Negative witness: `x ↦ {y | x = 0 ∧ y = 0}` on `ℝ` fails the Aubin property at `(0, 0)`. -/
theorem not_hasAubinPropertyAt_origin_singleton :
    ¬ HasAubinPropertyAt (fun x : ℝ ↦ {y : ℝ | x = 0 ∧ y = 0}) 0 0 := by
  rintro ⟨-, -, U, hU, V, hV, L, -, hLip⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hrU⟩
  rcases hLip 0 (mem_of_mem_nhds hU) (r / 2) (hrU (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]
      exact half_lt_self hr))
    0 ⟨⟨rfl, rfl⟩, mem_of_mem_nhds hV⟩ with ⟨_, ⟨hr0, -⟩, -⟩; linarith

/-- Negative witness: `x ↦ {y | x = 0 ∧ y = 0}` on `ℝ` fails semidifferentiability at `(0, 0)`. -/
theorem not_isSemidifferentiableAt_origin_singleton :
    ¬ IsSemidifferentiableAt (fun x : ℝ ↦ {y : ℝ | x = 0 ∧ y = 0}) 0 0 := by
  rintro ⟨-, hdom, -⟩
  rcases (show (1 : ℝ) ∈ SetValuedMap.dom
      (graphicalDeriv (fun x : ℝ ↦ {y : ℝ | x = 0 ∧ y = 0}) 0 0) by rw [hdom]; trivial) with
    ⟨v, hv⟩
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hh_pos, -, hw_lim, hmem⟩
  have hw1 : (Prod.fst ∘ w) = fun _ ↦ (0 : ℝ) := funext fun n ↦
    (mul_eq_zero.mp (by simpa using (hmem n).1)).resolve_left (hh_pos n).ne'
  exact one_ne_zero (tendsto_nhds_unique ((continuous_fst.tendsto (1, v)).comp hw_lim)
    (hw1 ▸ tendsto_const_nhds))
end Witnesses

end VariationalAnalysis

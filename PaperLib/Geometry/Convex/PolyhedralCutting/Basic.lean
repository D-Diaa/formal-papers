module

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import PaperLib.Topology.MetricSpace.HausdorffLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.Cover
public import Mathlib.Topology.MetricSpace.MetricSeparated

import PaperLib.Geometry.Metric.BusemannSpace
import Mathlib.Topology.MetricSpace.CoveringNumbers
import TauCeti.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Support Halfspaces, Polyhedral Cutting Sequences, and Boundary Packing

Core geometric foundations for polyhedral cutting approximations and boundary/deviation packing:

1. **Support values, supporting halfspaces, radii, and cutting sequences (`namespace Convex`)**:
   `Convex.supportVal`, `Convex.supportHalfspace`, `Convex.closedInradius`,
   `Convex.closedCircumradius`, `Convex.IsCuttingSequence`, `Convex.IsHSequence`,
   `Convex.isCompactPolyhedron_of_isCuttingSequence`,
   `Convex.hausdorffDist_eq_directedHausdorffDist`, and `Convex.antitone_hausdorffDist`.
2. **Sphere and boundary packing (`namespace Convex`)**:
   `Convex.exists_finset_isCover_sphere_euclidean`,
   `Convex.exists_finset_isCover_deviation_euclidean`, `Convex.card_isSeparated_frontier_le`,
   `Convex.card_isSeparated_deviation_le`, and `Convex.exists_euclideanEquiv_bounds`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Support values, supporting halfspaces, radii, and cutting sequences -/

section Support

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]

/-- Support value $s_A(f) = \sup \{ f(x) \mid x \in A \}$ of $A \subseteq E$ along $f \in E^*$. -/
noncomputable def supportVal (A : Set E) (f : StrongDual ℝ E) : ℝ := sSup (f '' A)

/-- Definitional unfolding of `Convex.supportVal`. -/
theorem supportVal_def (A : Set E) (f : StrongDual ℝ E) : supportVal A f = sSup (f '' A) := rfl

/-- Supporting halfspace $H(A, f) = \{ x \in E \mid f(x) \le s_A(f) \}$. -/
noncomputable def supportHalfspace (A : Set E) (f : StrongDual ℝ E) : Set E :=
  f.supportingHalfspace (supportVal A f)

/-- Definitional unfolding of `Convex.supportHalfspace`. -/
theorem supportHalfspace_def (A : Set E) (f : StrongDual ℝ E) :
    supportHalfspace A f = f.supportingHalfspace (supportVal A f) := rfl

/-- Membership criterion for `Convex.supportHalfspace`. -/
@[simp, grind =]
theorem mem_supportHalfspace_iff {A : Set E} {f : StrongDual ℝ E} {x : E} :
    x ∈ supportHalfspace A f ↔ f x ≤ supportVal A f := by
  rw [supportHalfspace_def, ContinuousLinearMap.mem_supportingHalfspace_iff]

/-- Every supporting halfspace `supportHalfspace A f` is closed. -/
theorem isClosed_supportHalfspace (A : Set E) (f : StrongDual ℝ E) :
    IsClosed (supportHalfspace A f) := by
  rw [supportHalfspace_def]; exact ContinuousLinearMap.isClosed_supportingHalfspace f _

/-- Every supporting halfspace `supportHalfspace A f` is convex over `ℝ`. -/
theorem convex_supportHalfspace (A : Set E) (f : StrongDual ℝ E) :
    Convex ℝ (supportHalfspace A f) := by
  rw [supportHalfspace_def]; exact ContinuousLinearMap.convex_supportingHalfspace f _

/-- Every point of a compact set $A$ satisfies $f(x) \le s_A(f)$. -/
theorem apply_le_supportVal_of_isCompact {A : Set E} (hA : IsCompact A) (f : StrongDual ℝ E)
    {x : E} (hx : x ∈ A) : f x ≤ supportVal A f :=
  le_csSup (hA.image f.continuous).bddAbove ⟨x, hx, rfl⟩

/-- Every compact set $A$ is contained in `supportHalfspace A f`. -/
theorem subset_supportHalfspace_of_isCompact {A : Set E} (hA : IsCompact A)
    (f : StrongDual ℝ E) : A ⊆ supportHalfspace A f := fun _ hx ↦
  mem_supportHalfspace_iff.mpr (apply_le_supportVal_of_isCompact hA f hx)

/-- Every continuous linear functional attains its support value on a nonempty compact set. -/
theorem exists_mem_eq_supportVal {A : Set E} (hAne : A.Nonempty) (hA : IsCompact A)
    (f : StrongDual ℝ E) : ∃ x ∈ A, f x = supportVal A f := by
  obtain ⟨x, hx, hmax⟩ := hA.exists_isMaxOn hAne f.continuous.continuousOn
  exact ⟨x, hx, le_antisymm (apply_le_supportVal_of_isCompact hA f hx)
    (csSup_le (hAne.image f) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy))⟩

/-- The origin belongs to `supportHalfspace ∅ f` under the totalized `sSup ∅ = 0` default. -/
theorem zero_mem_supportHalfspace_empty (f : StrongDual ℝ E) :
    (0 : E) ∈ supportHalfspace ∅ f := by simp [supportVal_def]

end Support

section PolyhedronHalfspace

/-- Every supporting halfspace `supportHalfspace A f` is a `TauCeti.IsConvexPolyhedron`. -/
theorem isConvexPolyhedron_supportHalfspace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (A : Set E) (f : StrongDual ℝ E) :
    TauCeti.IsConvexPolyhedron (supportHalfspace A f) := by
  let g : E →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ f x - supportVal A f
      linear := f.toLinearMap
      map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
      cont := f.continuous.sub continuous_const }
  rw [show supportHalfspace A f = {x : E | g x ≤ 0} from by ext x; simp [g]]
  exact TauCeti.isConvexPolyhedron_setOf_le g

end PolyhedronHalfspace

section NormedSupport

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a bounded set $A$ and $f \in E^*$, $f(A)$ is bounded above. -/
theorem bddAbove_image_of_isBounded {A : Set E} (hA : Bornology.IsBounded A)
    (f : StrongDual ℝ E) : BddAbove (f '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | _
  · simp
  · obtain ⟨R, hR⟩ := hA.subset_closedBall (0 : E)
    refine ⟨‖f‖ * R, ?_⟩; rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self (f x)).trans ((f.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hR hx)) (norm_nonneg f)))

/-- Every point of a bounded set $A$ satisfies $f(x) \le s_A(f)$. -/
theorem apply_le_supportVal {A : Set E} (hA : Bornology.IsBounded A) (f : StrongDual ℝ E)
    {x : E} (hx : x ∈ A) : f x ≤ supportVal A f :=
  le_csSup (bddAbove_image_of_isBounded hA f) ⟨x, hx, rfl⟩

/-- Every bounded set $A$ is contained in `supportHalfspace A f`. -/
theorem subset_supportHalfspace {A : Set E} (hA : Bornology.IsBounded A) (f : StrongDual ℝ E) :
    A ⊆ supportHalfspace A f := fun _ hx ↦
  mem_supportHalfspace_iff.mpr (apply_le_supportVal hA f hx)

/-- Characterization of `supportVal A f ≤ c` on nonempty bounded sets. -/
theorem supportVal_le_iff {A : Set E} (hAne : A.Nonempty) (hA : Bornology.IsBounded A)
    {f : StrongDual ℝ E} {c : ℝ} : supportVal A f ≤ c ↔ ∀ x ∈ A, f x ≤ c := by
  rw [supportVal_def, csSup_le_iff (bddAbove_image_of_isBounded hA f) (hAne.image f)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Monotonicity of `supportVal` under set inclusion on nonempty bounded sets. -/
theorem supportVal_mono {A B : Set E} (hAne : A.Nonempty) (hB : Bornology.IsBounded B)
    (hAB : A ⊆ B) (f : StrongDual ℝ E) : supportVal A f ≤ supportVal B f :=
  (supportVal_le_iff hAne (hB.subset hAB)).mpr fun _ hx ↦ apply_le_supportVal hB f (hAB hx)

/-- Monotonicity of `supportHalfspace` under set inclusion on nonempty bounded sets. -/
theorem supportHalfspace_mono {A B : Set E} (hAne : A.Nonempty) (hB : Bornology.IsBounded B)
    (hAB : A ⊆ B) (f : StrongDual ℝ E) : supportHalfspace A f ⊆ supportHalfspace B f :=
  fun _ hx ↦ mem_supportHalfspace_iff.mpr
    ((mem_supportHalfspace_iff.mp hx).trans (supportVal_mono hAne hB hAB f))

/-- Positive homogeneity of `supportVal` on nonempty bounded sets. -/
theorem supportVal_smul_of_nonneg {A : Set E} (hAne : A.Nonempty) (hA : Bornology.IsBounded A)
    {c : ℝ} (hc : 0 ≤ c) (f : StrongDual ℝ E) :
    supportVal A (c • f) = c * supportVal A f := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · obtain ⟨x₀, hx₀⟩ := hAne
    have himg : ((0 : StrongDual ℝ E) '' A) = {(0 : ℝ)} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨x₀, hx₀, h.symm⟩⟩
    rw [zero_smul, zero_mul, supportVal_def, himg, csSup_singleton]
  · refine le_antisymm ((supportVal_le_iff hAne hA).mpr fun x hx ↦
      mul_le_mul_of_nonneg_left (apply_le_supportVal hA f hx) hc_pos.le) ?_
    rw [← le_div_iff₀' hc_pos, supportVal_le_iff hAne hA]
    intro x hx; rw [le_div_iff₀' hc_pos]
    simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using apply_le_supportVal hA (c • f) hx

/-- Positive scaling of $f$ leaves `supportHalfspace A f` unchanged on nonempty bounded sets. -/
theorem supportHalfspace_smul_pos {A : Set E} (hAne : A.Nonempty) (hA : Bornology.IsBounded A)
    {c : ℝ} (hc : 0 < c) (f : StrongDual ℝ E) :
    supportHalfspace A (c • f) = supportHalfspace A f := by
  ext x
  simp only [mem_supportHalfspace_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    supportVal_smul_of_nonneg hAne hA hc.le f]
  exact mul_le_mul_iff_right₀ hc

end NormedSupport

section Radii

/-- The **closed inradius** of a set $A$ in a pseudometric space. -/
noncomputable def closedInradius {E : Type*} [PseudoMetricSpace E] (A : Set E) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∃ c ∈ A, Metric.closedBall c r ⊆ A}

/-- Definitional unfolding of `Convex.closedInradius`. -/
theorem closedInradius_def {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    closedInradius A = sSup {r : ℝ | 0 < r ∧ ∃ c ∈ A, Metric.closedBall c r ⊆ A} := rfl

/-- The closed inradius is always nonnegative. -/
theorem closedInradius_nonneg {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    0 ≤ closedInradius A := Real.sSup_nonneg fun _ h ↦ h.1.le

/-- Any nonnegative radius `< closedInradius A` is realized by an inscribed closed ball in $A$. -/
theorem exists_closedBall_subset_of_lt_closedInradius {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {r : ℝ} (hr0 : 0 ≤ r) (hr : r < closedInradius A) :
    ∃ c ∈ A, Metric.closedBall c r ⊆ A := by
  let S : Set ℝ := {s : ℝ | 0 < s ∧ ∃ c ∈ A, Metric.closedBall c s ⊆ A}
  have hS_pos : 0 < sSup S := hr0.trans_lt hr
  have hS_ne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hS_pos
  obtain ⟨r', hr'S, hrr'⟩ := exists_lt_of_lt_csSup hS_ne hr
  exact ⟨hr'S.2.choose, hr'S.2.choose_spec.1,
    (Metric.closedBall_subset_closedBall hrr'.le).trans hr'S.2.choose_spec.2⟩

/-- In a nontrivial real normed space, bounded sets with nonempty interior have positive
inradius. -/
theorem closedInradius_pos_of_nonempty_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {A : Set E} (hAbdd : Bornology.IsBounded A)
    (hAint : (interior A).Nonempty) : 0 < closedInradius A := by
  obtain ⟨c, hcint⟩ := hAint
  obtain ⟨ε, hεpos, hεball⟩ := Metric.isOpen_iff.mp isOpen_interior c hcint
  have hsub :=
    (Metric.closedBall_subset_ball (half_lt_self hεpos)).trans (hεball.trans interior_subset)
  let S : Set ℝ := {s : ℝ | 0 < s ∧ ∃ c₀ ∈ A, Metric.closedBall c₀ s ⊆ A}
  have hbdd : BddAbove S := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨R, hR⟩ := hAbdd.subset_closedBall (0 : E)
    refine ⟨max R 0 + max R 0, fun r ⟨hrpos, c₀, hc₀A, hc₀sub⟩ ↦ ?_⟩
    let x := c₀ + (r / ‖v‖) • v
    have hx_ball : x ∈ Metric.closedBall c₀ r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg hrpos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    have hnorm : r = ‖x - c₀‖ := by
      rw [show x - c₀ = (r / ‖v‖) • v from add_sub_cancel_left c₀ _, norm_smul,
        Real.norm_of_nonneg (div_nonneg hrpos.le hv_pos.le), div_mul_cancel₀ _ hv_pos.ne']
    have hc₀R := mem_closedBall_zero_iff.mp (hR hc₀A)
    have hxR := mem_closedBall_zero_iff.mp (hR (hc₀sub hx_ball))
    calc r = ‖x - c₀‖ := hnorm
      _ ≤ ‖x‖ + ‖c₀‖ := norm_sub_le x c₀
      _ ≤ max R 0 + max R 0 := by linarith [le_max_left R 0]
  exact (half_pos hεpos).trans_le (le_csSup hbdd ⟨half_pos hεpos, c, interior_subset hcint, hsub⟩)

/-- The **closed circumradius** of a set $A$ in a pseudometric space. -/
noncomputable def closedCircumradius {E : Type*} [PseudoMetricSpace E] (A : Set E) : ℝ :=
  sInf {R : ℝ | 0 < R ∧ ∃ c : E, A ⊆ Metric.closedBall c R}

/-- Definitional unfolding of `Convex.closedCircumradius`. -/
theorem closedCircumradius_def {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    closedCircumradius A = sInf {R : ℝ | 0 < R ∧ ∃ c : E, A ⊆ Metric.closedBall c R} := rfl

/-- The closed circumradius is always nonnegative. -/
theorem closedCircumradius_nonneg {E : Type*} [PseudoMetricSpace E] (A : Set E) :
    0 ≤ closedCircumradius A := Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any positive radius of a closed ball containing $A$ bounds `closedCircumradius A` from above. -/
theorem closedCircumradius_le_of_subset_closedBall {E : Type*} [PseudoMetricSpace E]
    {A : Set E} {c : E} {R : ℝ} (hR : 0 < R) (hA : A ⊆ Metric.closedBall c R) :
    closedCircumradius A ≤ R := csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hR, c, hA⟩

/-- Any radius `> closedCircumradius A` on a bounded set is achieved by a closed ball. -/
theorem exists_subset_closedBall_of_closedCircumradius_lt {E : Type*} [PseudoMetricSpace E]
    [Nonempty E] {A : Set E} (hAbdd : Bornology.IsBounded A) {R : ℝ}
    (hR : closedCircumradius A < R) : ∃ c : E, A ⊆ Metric.closedBall c R := by
  let S : Set ℝ := {s : ℝ | 0 < s ∧ ∃ c : E, A ⊆ Metric.closedBall c s}
  have hS_ne : S.Nonempty := by
    obtain ⟨c₀⟩ := ‹Nonempty E›; obtain ⟨R₀, hR₀⟩ := hAbdd.subset_closedBall c₀
    exact ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), c₀,
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))⟩
  obtain ⟨R', hR'S, hR'lt⟩ := exists_lt_of_csInf_lt hS_ne hR
  exact ⟨hR'S.2.choose, hR'S.2.choose_spec.trans (Metric.closedBall_subset_closedBall hR'lt.le)⟩

/-- In a metric space, any bounded set with two distinct points has positive closed circumradius. -/
theorem closedCircumradius_pos_of_nontrivial {E : Type*} [MetricSpace E]
    {A : Set E} (hAbdd : Bornology.IsBounded A) {x y : E} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) : 0 < closedCircumradius A := by
  obtain ⟨R₀, hR₀⟩ := hAbdd.subset_closedBall x
  have hS_ne : ({R : ℝ | 0 < R ∧ ∃ c : E, A ⊆ Metric.closedBall c R}).Nonempty :=
    ⟨max R₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1), x,
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))⟩
  have hle : dist x y / 2 ≤ closedCircumradius A := le_csInf hS_ne fun R ⟨_, c, hc⟩ ↦ by
    have h1 := dist_triangle x c y; have h2 : dist x c ≤ R := hc hx
    have h3 : dist c y ≤ R := by rw [dist_comm]; exact hc hy
    linarith
  exact (half_pos (dist_pos.mpr hxy)).trans_le hle

end Radii

section DirectedHausdorffBridge

/-- When $A \subseteq B$ with $A$ nonempty and $B$ compact in a metric space, `hausdorffDist B A`
coincides with `Metric.directedHausdorffDist B A`. -/
theorem hausdorffDist_eq_directedHausdorffDist {E : Type*} [MetricSpace E] {A B : Set E}
    (hAne : A.Nonempty) (hBcpt : IsCompact B) (hAB : A ⊆ B) :
    Metric.hausdorffDist B A = Metric.directedHausdorffDist B A := by
  have hcl_cpt := hBcpt.of_isClosed_subset isClosed_closure
    (hBcpt.isClosed.closure_subset_iff.mpr hAB)
  have hBne := hAne.mono hAB
  rw [← Metric.hausdorffDist_closure₂, ← Metric.directedHausdorffDist_closure_right,
    ← Metric.max_directedHausdorffDist_eq_hausdorffDist hBcpt hBne hcl_cpt hAne.closure,
    (Metric.directedHausdorffDist_eq_zero_iff_subset hcl_cpt hBcpt.isClosed hBne).mpr
      (hBcpt.isClosed.closure_subset_iff.mpr hAB), max_eq_left Metric.directedHausdorffDist_nonneg]

end DirectedHausdorffBridge

section CuttingSequence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A **polyhedral cutting sequence** around $A \subseteq E$. -/
def IsCuttingSequence (A : Set E) (P : ℕ → Set E) : Prop :=
  IsCompactPolyhedron (P 0) ∧
    (∃ (I : ℕ) (ω : Fin I → StrongDual ℝ E), 0 < I ∧ (∀ i, ‖ω i‖ = 1) ∧
      P 0 = ⋂ i, supportHalfspace A (ω i)) ∧
    A ⊆ P 0 ∧
    ∀ k : ℕ, A ⊆ P k ∧ ∃ w : StrongDual ℝ E, ‖w‖ = 1 ∧ P (k + 1) = P k ∩ supportHalfspace A w

/-- Definitional unfolding of `Convex.IsCuttingSequence`. -/
theorem isCuttingSequence_def (A : Set E) (P : ℕ → Set E) :
    IsCuttingSequence A P = (IsCompactPolyhedron (P 0) ∧
      (∃ (I : ℕ) (ω : Fin I → StrongDual ℝ E), 0 < I ∧ (∀ i, ‖ω i‖ = 1) ∧
        P 0 = ⋂ i, supportHalfspace A (ω i)) ∧
      A ⊆ P 0 ∧
      ∀ k : ℕ, A ⊆ P k ∧ ∃ w : StrongDual ℝ E, ‖w‖ = 1 ∧
        P (k + 1) = P k ∩ supportHalfspace A w) := rfl

/-- A cutting sequence is antitone. -/
theorem IsCuttingSequence.antitone {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) : Antitone P :=
  antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨_, w, _, hsucc⟩ := hP.2.2.2 k; rw [hsucc]; exact Set.inter_subset_left

/-- Every iterate $P_k$ in a cutting sequence around $A$ contains $A$. -/
theorem IsCuttingSequence.subset {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (k : ℕ) : A ⊆ P k := (hP.2.2.2 k).1

/-- Every iterate $P_k$ of a polyhedral cutting sequence is a compact convex polyhedron. -/
theorem isCompactPolyhedron_of_isCuttingSequence {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (k : ℕ) : IsCompactPolyhedron (P k) := by
  have h0_mem : A = ∅ → ∀ j : ℕ, (0 : E) ∈ P j := by
    rintro rfl j; induction j with
    | zero =>
      obtain ⟨I, ω, _, _, hP0⟩ := hP.2.1
      rw [hP0, mem_iInter]; exact fun i ↦ zero_mem_supportHalfspace_empty (ω i)
    | succ j ih =>
      obtain ⟨_, w, _, hsucc⟩ := hP.2.2.2 j
      rw [hsucc]; exact ⟨ih, zero_mem_supportHalfspace_empty w⟩
  induction k with
  | zero => exact hP.1
  | succ k ih =>
    obtain ⟨_, w, _, hsucc⟩ := hP.2.2.2 k
    rw [isCompactPolyhedron_iff]
    have hne : (P (k + 1)).Nonempty := by
      rcases A.eq_empty_or_nonempty with hA | hAne
      · exact ⟨0, h0_mem hA (k + 1)⟩
      · exact hAne.mono (hP.subset (k + 1))
    have hpoly : TauCeti.IsConvexPolyhedron (P (k + 1)) := by
      rw [hsucc]; exact ih.isConvexPolyhedron.inter (isConvexPolyhedron_supportHalfspace A w)
    exact ⟨hne, hP.1.isCompact.of_isClosed_subset hpoly.isClosed (hP.antitone (Nat.zero_le _)),
      hpoly⟩

alias IsCuttingSequence.isCompactPolyhedron := isCompactPolyhedron_of_isCuttingSequence

/-- Every iterate $P_k$ of a cutting sequence is compact. -/
theorem IsCuttingSequence.isCompact {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (k : ℕ) : IsCompact (P k) :=
  (isCompactPolyhedron_of_isCuttingSequence hP k).isCompact

/-- Every iterate $P_k$ of a cutting sequence is nonempty. -/
theorem IsCuttingSequence.nonempty {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (k : ℕ) : (P k).Nonempty :=
  (isCompactPolyhedron_of_isCuttingSequence hP k).nonempty

/-- The Hausdorff errors `Metric.hausdorffDist (P k) A` are nonincreasing when `A` is nonempty. -/
theorem antitone_hausdorffDist {A : Set E} {P : ℕ → Set E}
    (hP : IsCuttingSequence A P) (hAne : A.Nonempty) :
    Antitone (fun k ↦ Metric.hausdorffDist (P k) A) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [hausdorffDist_eq_directedHausdorffDist hAne (hP.isCompact k) (hP.subset k),
      hausdorffDist_eq_directedHausdorffDist hAne (hP.isCompact (k + 1)) (hP.subset (k + 1))]
    exact Metric.directedHausdorffDist_mono_left (hP.isCompact k).isBounded
      (hP.antitone (Nat.le_succ k))

/-- An **$H(r, A)$-sequence**: a polyhedral cutting sequence $(P_k)$ around $A$ satisfying
$r \cdot d_{\mathrm{H}}(P_k, A) \le d_{\mathrm{H}}(P_k, P_{k+1})$ for all $k \in \mathbb{N}$. -/
def IsHSequence (A : Set E) (P : ℕ → Set E) (r : ℝ) : Prop :=
  0 < r ∧ IsCuttingSequence A P ∧
    ∀ k : ℕ, r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1))

/-- Definitional unfolding of `Convex.IsHSequence`. -/
theorem isHSequence_def (A : Set E) (P : ℕ → Set E) (r : ℝ) :
    IsHSequence A P r = (0 < r ∧ IsCuttingSequence A P ∧
      ∀ k : ℕ, r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1))) := rfl

/-- Strict positivity of $r$ in `Convex.IsHSequence`. -/
theorem IsHSequence.pos {A : Set E} {P : ℕ → Set E} {r : ℝ} (h : IsHSequence A P r) : 0 < r := h.1

/-- Underlying cutting sequence of `Convex.IsHSequence`. -/
theorem IsHSequence.isCuttingSequence {A : Set E} {P : ℕ → Set E} {r : ℝ}
    (h : IsHSequence A P r) : IsCuttingSequence A P := h.2.1

/-- Step progress inequality in `Convex.IsHSequence`. -/
theorem IsHSequence.step_le {A : Set E} {P : ℕ → Set E} {r : ℝ}
    (h : IsHSequence A P r) (k : ℕ) :
    r * Metric.hausdorffDist (P k) A ≤ Metric.hausdorffDist (P k) (P (k + 1)) := h.2.2 k

end CuttingSequence

/-! ### 2. Sphere and boundary packing -/

section SpherePacking

private noncomputable def facetInsert (m : ℕ) (i : Fin (m + 1)) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (i.insertNth s (WithLp.ofLp u))

private lemma isometry_facetInsert (m : ℕ) (i : Fin (m + 1)) (s : ℝ) :
    Isometry (facetInsert m i s) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
  rw [Fin.sum_univ_succAbove _ i]
  simp only [facetInsert, WithLp.ofLp_toLp, Fin.insertNth_apply_same, dist_self, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.insertNth_apply_succAbove]

private lemma one_le_norm_facetInsert (m : ℕ) (i : Fin (m + 1)) {s : ℝ} (hs : |s| = 1)
    (u : EuclideanSpace ℝ (Fin m)) : 1 ≤ ‖facetInsert m i s u‖ := by
  calc (1 : ℝ) = |s| := hs.symm
    _ = ‖facetInsert m i s u i‖ := by simp [facetInsert, Real.norm_eq_abs]
    _ ≤ ‖facetInsert m i s u‖ := PiLp.norm_apply_le (facetInsert m i s u) i

private lemma dist_radialNormalize_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    dist (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≤ 2 * dist u v := by
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  have hdiff : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
    rw [show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) from by field_simp [hu0.ne', hv0.ne'],
      abs_div, abs_of_pos (mul_pos hu0 hv0)]; field_simp [hu0.ne', hv0.ne']
  rw [dist_eq_norm, dist_eq_norm, show ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
    ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v by rw [smul_sub, sub_smul]; abel]
  calc ‖‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖v‖ - ‖u‖| / ‖u‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0),
        hdiff]
    _ ≤ 1 * ‖u - v‖ + ‖u - v‖ / 1 := by
      gcongr
      · exact inv_le_one_of_one_le₀ hu
      · rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    _ = 2 * ‖u - v‖ := by ring

/-- Elementary covering of `Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1` (`1 ≤ q`) by at most
`2 * q * (1 + 2 * √(q - 1) / δ) ^ (q - 1)` closed balls of radius `2 * δ` centered on the
sphere. -/
theorem exists_finset_isCover_sphere_euclidean {q : ℕ} (hq : 1 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin q)),
      (M : Set (EuclideanSpace ℝ (Fin q))) ⊆ Metric.sphere 0 1 ∧
      Metric.IsCover (Real.toNNReal (2 * δ))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1) (M : Set _) ∧
      (M.card : ℝ) ≤ (2 * (q : ℝ)) * (1 + 2 * Real.sqrt ((q - 1 : ℕ) : ℝ) / δ) ^ (q - 1) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  let Binf : Set (EuclideanSpace ℝ (Fin m)) := {u | ∀ j : Fin m, |u j| ≤ 1}
  have hBinf_sub : Binf ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (Real.sqrt m) := by
    intro u hu; rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin m, ‖u j‖ ^ 2 = ∑ j : Fin m, |u j| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by nlinarith [abs_nonneg (u j), hu j]
      _ = (m : ℝ) := by simp
  let δnn := Real.toNNReal δ; let rnn := Real.toNNReal (Real.sqrt m)
  obtain ⟨N, _, hN_cov, hN_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
    (by simp [δnn, hδ] : δnn ≠ 0) (show Binf ⊆ Metric.closedBall 0 (rnn : ℝ) by
      simpa [rnn, Real.coe_toNNReal _ (Real.sqrt_nonneg m)] using hBinf_sub)
  have hN_card' : (N.card : ℝ) ≤ (1 + 2 * Real.sqrt m / δ) ^ m := by
    simpa [finrank_euclideanSpace_fin, δnn, rnn, Real.coe_toNNReal _ hδ.le,
      Real.coe_toNNReal _ (Real.sqrt_nonneg m)] using hN_card
  let faceMap : Fin (m + 1) × Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1)) := fun p u ↦
    let y := facetInsert m p.1 (if p.2 then 1 else -1) u; ‖y‖⁻¹ • y
  let M : Finset (EuclideanSpace ℝ (Fin (m + 1))) :=
    Finset.univ.biUnion fun p ↦ N.image (faceMap p)
  refine ⟨M, ?_, ?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image,
      true_and, M] at hz
    obtain ⟨p, u, _, rfl⟩ := hz
    have hy_ge := one_le_norm_facetInsert m p.1 (s := if p.2 then 1 else -1)
      (by cases p.2 <;> norm_num) u
    rw [Metric.mem_sphere, dist_zero_right]; dsimp only [faceMap]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one hy_ge).ne']
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x hx; rw [Metric.mem_sphere, dist_zero_right] at hx
    have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
    obtain ⟨i, _, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
      (fun j ↦ |x j|) ⟨0, Finset.mem_univ 0⟩
    have hμ_pos : 0 < |x i| := by
      by_contra hle; push Not at hle; apply hx_ne; ext j
      exact abs_nonpos_iff.mp (le_trans (himax j (Finset.mem_univ j)) hle)
    let μ := |x i|; let y : EuclideanSpace ℝ (Fin (m + 1)) := μ⁻¹ • x; let b := decide (0 ≤ x i)
    have hxi_ne : x i ≠ 0 := fun h ↦ by simp [h] at hμ_pos
    have hy_i : y i = if b then 1 else -1 := by
      simp only [y, PiLp.smul_apply, smul_eq_mul, b, μ]
      by_cases hxi : 0 ≤ x i
      · simp only [hxi, decide_true, ↓reduceIte, abs_of_nonneg hxi, inv_mul_cancel₀ hxi_ne]
      · push Not at hxi
        simp only [hxi.not_ge, decide_false, Bool.false_eq_true, ↓reduceIte, abs_of_neg hxi,
          inv_neg, neg_mul, inv_mul_cancel₀ hxi.ne]
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun j ↦ y (i.succAbove j))
    have hu_Binf : u ∈ Binf := fun j ↦ by
      rw [show u j = y (i.succAbove j) from rfl, PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hμ_pos), inv_mul_le_iff₀ hμ_pos, mul_one]
      exact himax _ (Finset.mem_univ _)
    have hfacet_y : facetInsert m i (if b then 1 else -1) u = y := by
      ext k; dsimp only [facetInsert, u]
      by_cases hk : k = i
      · subst hk; simp [Fin.insertNth_apply_same, hy_i]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk; simp [Fin.insertNth_apply_succAbove]
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hN_cov
    have hu_mem := hN_cov hu_Binf
    simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hu_mem
    obtain ⟨u', hu'N, hu'dist⟩ := hu_mem
    refine Set.mem_iUnion₂.mpr ⟨faceMap (i, b) u', Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨(i, b), Finset.mem_univ _, Finset.mem_image_of_mem _ hu'N⟩), ?_⟩
    have hx_norm_y : ‖y‖⁻¹ • y = x := by
      rw [show ‖y‖ = μ⁻¹ from by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le),
        hx, mul_one], inv_inv, smul_smul, mul_inv_cancel₀ hμ_pos.ne', one_smul]
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ (by positivity)]
    calc dist x (faceMap (i, b) u') = dist (‖y‖⁻¹ • y) (faceMap (i, b) u') := by rw [hx_norm_y]
      _ ≤ 2 * dist y (facetInsert m i (if b then 1 else -1) u') := dist_radialNormalize_le
          (hfacet_y ▸ one_le_norm_facetInsert m i (by cases b <;> simp) u)
          (one_le_norm_facetInsert m i (by cases b <;> simp) u')
      _ = 2 * dist u u' := by rw [← hfacet_y, (isometry_facetInsert m i _).dist_eq]
      _ ≤ 2 * δ := mul_le_mul_of_nonneg_left
          (by simpa [δnn, Real.coe_toNNReal δ hδ.le] using hu'dist) zero_le_two
  · have hm_card : M.card ≤ (2 * (m + 1)) * N.card :=
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)).trans_eq
        (by simp [Fintype.card_prod, mul_comm])
    calc (M.card : ℝ) ≤ ((2 * (m + 1) : ℕ) : ℝ) * (N.card : ℝ) := by exact_mod_cast hm_card
      _ ≤ _ := by push_cast; simpa using mul_le_mul_of_nonneg_left hN_card' (by positivity)

end SpherePacking

section BoundaryAndDeviationPacking

/-- Euclidean coordinate equivalence with positive norm-equivalence constants $0 < c_1 \le c_2$
on any finite-dimensional real normed space of dimension at least $1$. -/
theorem exists_euclideanEquiv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hq : 1 ≤ Module.finrank ℝ E) :
    ∃ (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (c₁ c₂ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧ (∀ x, c₁ * ‖x‖ ≤ ‖e x‖) ∧ (∀ x, ‖e x‖ ≤ c₂ * ‖x‖) := by
  let q := Module.finrank ℝ E
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let nE : ℝ := ‖(e : E →L[ℝ] EuclideanSpace ℝ (Fin q))‖
  let nS : ℝ := ‖(e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E)‖
  have : Nontrivial E := Module.finrank_pos_iff.mp hq
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hnS : 0 < nS := (norm_nonneg _).lt_of_ne' fun h0 ↦ hv₀ (by
    have he0 : (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E) = 0 := norm_eq_zero.mp h0
    simpa using congrArg (fun f : EuclideanSpace ℝ (Fin q) →L[ℝ] E ↦ f (e v₀)) he0)
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hle : ‖v₀‖ ≤ (nE * nS) * ‖v₀‖ := calc
    ‖v₀‖ = ‖e.symm (e v₀)‖ := by simp
    _ ≤ nS * ‖e v₀‖ := (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E).le_opNorm (e v₀)
    _ ≤ nS * (nE * ‖v₀‖) :=
      mul_le_mul_of_nonneg_left ((e : E →L[ℝ] EuclideanSpace ℝ (Fin q)).le_opNorm v₀) hnS.le
    _ = (nE * nS) * ‖v₀‖ := by ring
  have h1 : 1 ≤ nE * nS := by rw [← div_self hv₀_pos.ne', div_le_iff₀ hv₀_pos]; exact hle
  refine ⟨e, nS⁻¹, nE, inv_pos.mpr hnS, by rw [inv_eq_one_div, div_le_iff₀ hnS]; exact h1,
    fun x ↦ ?_, fun x ↦ (e : E →L[ℝ] EuclideanSpace ℝ (Fin q)).le_opNorm x⟩
  rw [inv_mul_le_iff₀ hnS]
  simpa using (e.symm : EuclideanSpace ℝ (Fin q) →L[ℝ] E).le_opNorm (e x)

private lemma exists_unit_outward_normal_of_mem_frontier {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} (hAne : A.Nonempty)
    (hAcl : IsClosed A) (hAconv : Convex ℝ A) {x : E} (hx : x ∈ frontier A) :
    ∃ w : E, ‖w‖ = 1 ∧ ∀ u ∈ A, ⟪w, u - x⟫ ≤ 0 := by
  have hxA : x ∈ A := hAcl.closure_eq ▸ hx.1
  have hex_seq : ∀ n : ℕ, ∃ z : E, dist z x < 1 / ((n : ℝ) + 1) ∧ z ∉ A := fun n ↦ by
    by_contra hnone; push Not at hnone
    exact hx.2 (interior_maximal (fun z hz ↦ hnone z hz)
      Metric.isOpen_ball (Metric.mem_ball_self (by positivity)))
  choose xseq hxdist hxnotA using hex_seq
  have hproj (n : ℕ) : ∃ y ∈ VariationalAnalysis.nearestPts A (xseq n), True := by
    obtain ⟨y, hy, _⟩ :=
      VariationalAnalysis.existsUnique_mem_nearestPts_of_isClosed_convex hAne hAcl hAconv (xseq n)
    exact ⟨y, hy, trivial⟩
  choose yseq hyseq _ using hproj
  have hyn_to_x : Tendsto yseq atTop (𝓝 x) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    rw [eventually_atTop]; refine ⟨N, fun n hn ↦ ?_⟩
    have hdist_n := (hxdist n).trans ((Nat.one_div_le_one_div hn).trans_lt hN)
    have hyn_dist := (VariationalAnalysis.mem_nearestPts_iff.mp (hyseq n)).2 x hxA
    calc dist (yseq n) x ≤ dist (yseq n) (xseq n) + dist (xseq n) x := dist_triangle _ _ _
      _ = dist (xseq n) (yseq n) + dist (xseq n) x := by rw [dist_comm (yseq n) (xseq n)]
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  let wseq : ℕ → E := fun n ↦ ‖xseq n - yseq n‖⁻¹ • (xseq n - yseq n)
  obtain ⟨w, hw_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : E) 1).isSeqCompact
    (fun n ↦ show wseq n ∈ Metric.sphere (0 : E) 1 by
      have hne : xseq n - yseq n ≠ 0 := sub_ne_zero.mpr fun heq ↦
        hxnotA n (by rw [heq]; exact (VariationalAnalysis.mem_nearestPts_iff.mp (hyseq n)).1)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)])
  refine ⟨w, by simpa [Metric.mem_sphere, dist_zero_right] using hw_mem, fun u huA ↦ ?_⟩
  refine le_of_tendsto (hφ_lim.inner (tendsto_const_nhds.sub (hyn_to_x.comp hφ_mono.tendsto_atTop)))
    (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_def, wseq]; rw [inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
    ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hAconv).mp
      (hyseq (φ k)) |>.2 u huA)

private lemma norm_sub_norm_le_of_subadd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : E → ℝ} (hN_add : ∀ x y, N (x + y) ≤ N x + N y)
    (hN_smul : ∀ (t : ℝ) x, N (t • x) = |t| * N x) (x y : E) : |N x - N y| ≤ N (x - y) := by
  have hneg : ∀ z : E, N (-z) = N z := fun z ↦ by
    simpa [abs_neg, abs_one, one_mul] using hN_smul (-1 : ℝ) z
  have h1 := hN_add (x - y) y; rw [sub_add_cancel] at h1
  have h2 := hN_add (y - x) x; rw [sub_add_cancel, ← neg_sub x y, hneg] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- General norm-equivalent covering bound for outward-offset sets
$\{y + \eta w \mid y \in A,\ N(w) = 1,\ \forall u \in A,\ \langle w, u - y\rangle \le 0\}$ in
$\mathbb{R}^q$ ($1 \le q$). -/
theorem exists_finset_isCover_deviation_euclidean {q : ℕ} (hq : 1 ≤ q)
    {N : EuclideanSpace ℝ (Fin q) → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hN_lb : ∀ x, c₁ * ‖x‖ ≤ N x) (hN_ub : ∀ x, N x ≤ c₂ * ‖x‖)
    (hN_add : ∀ x y, N (x + y) ≤ N x + N y) (hN_smul : ∀ (t : ℝ) x, N (t • x) = |t| * N x)
    {A : Set (EuclideanSpace ℝ (Fin q))} (hAne : A.Nonempty) (hAcl : IsClosed A)
    (hAconv : Convex ℝ A) {c : EuclideanSpace ℝ (Fin q)} {R₂ η ρ : ℝ}
    (_hR₂ : 0 ≤ R₂) (hA_sub : A ⊆ Metric.closedBall c R₂) (hη : 0 ≤ η)
    (hRη : 0 < R₂ + η) (hρ0 : 0 < ρ) (hρ : ρ ≤ R₂ + η) :
    ∃ M : Finset (EuclideanSpace ℝ (Fin q)),
      Metric.IsCover (Real.toNNReal ρ)
        {α : EuclideanSpace ℝ (Fin q) | ∃ y ∈ A, ∃ w : EuclideanSpace ℝ (Fin q),
          N w = 1 ∧ (∀ u ∈ A, ⟪w, u - y⟫ ≤ 0) ∧ α = y + η • w} (M : Set _) ∧
      (M.card : ℝ) ≤ (2 * (q : ℝ)) *
        (1 + 8 * (1 + c₁⁻¹ + c₂ / c₁ ^ 2) * Real.sqrt ((q - 1 : ℕ) : ℝ)) ^ (q - 1) *
        ((R₂ + η) / ρ) ^ (q - 1) := by
  classical
  obtain ⟨proj, hproj⟩ :=
    VariationalAnalysis.exists_isMetricProj_of_isClosed_convex hAne hAcl hAconv
  let R' : ℝ := 2 * (R₂ + η); have hR'_pos : 0 < R' := mul_pos two_pos hRη
  let L : ℝ := 1 + c₁⁻¹ + c₂ / c₁ ^ 2
  have hc₂ : 0 < c₂ := by
    let v0 : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun _ ↦ 1)
    have hnorm_pos : 0 < ‖v0‖ := norm_pos_iff.mpr fun h0 ↦ by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) ↦ v ⟨0, hq⟩) h0; simp [v0] at h
    have h1 := hN_lb v0; have h2 := hN_ub v0; nlinarith
  have hL_pos : 0 < L := by positivity
  let Ψ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) := fun z ↦
    proj z + (η / N (z - proj z)) • (z - proj z)
  have hres_lb : ∀ z ∈ Metric.sphere c R', R₂ + 2 * η ≤ ‖z - proj z‖ := fun z hz ↦ by
    have hzc : ‖z - c‖ = R' := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hpc : ‖proj z - c‖ ≤ R₂ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hA_sub (hproj.apply_mem z)
    have htri : ‖z - c‖ ≤ ‖z - proj z‖ + ‖proj z - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - proj z) (proj z - c)
    dsimp only [R'] at hzc; linarith
  have hΨ_lip : ∀ z₁ ∈ Metric.sphere c R', ∀ z₂ ∈ Metric.sphere c R',
      ‖Ψ z₁ - Ψ z₂‖ ≤ L * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    let u₁ := z₁ - proj z₁; let u₂ := z₂ - proj z₂
    have hden_pos : 0 < R₂ + 2 * η := by linarith
    have hN₁_ge : c₁ * (R₂ + 2 * η) ≤ N u₁ :=
      (mul_le_mul_of_nonneg_left (hres_lb z₁ hz₁) hc₁.le).trans (hN_lb u₁)
    have hN₂_ge : c₁ * (R₂ + 2 * η) ≤ N u₂ :=
      (mul_le_mul_of_nonneg_left (hres_lb z₂ hz₂) hc₁.le).trans (hN_lb u₂)
    have hN₁_pos := lt_of_lt_of_le (mul_pos hc₁ hden_pos) hN₁_ge
    have hN₂_pos := lt_of_lt_of_le (mul_pos hc₁ hden_pos) hN₂_ge
    have hproj_dist : ‖proj z₁ - proj z₂‖ ≤ ‖z₁ - z₂‖ := by
      simpa [dist_eq_norm] using (hproj.lipschitzWith_one_of_convex hAconv).dist_le_mul z₁ z₂
    have hu_diff : ‖u₁ - u₂‖ ≤ 2 * ‖z₁ - z₂‖ := by
      rw [show u₁ - u₂ = (z₁ - z₂) - (proj z₁ - proj z₂) by dsimp [u₁, u₂]; abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hunit_diff : ‖(N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂‖ ≤
        ((c₁⁻¹ + c₂ / c₁ ^ 2) / (R₂ + 2 * η)) * ‖u₁ - u₂‖ := by
      have hscal : (N u₁)⁻¹ - (N u₂)⁻¹ = (N u₂ - N u₁) / (N u₁ * N u₂) := by
        field_simp [hN₁_pos.ne', hN₂_pos.ne']
      rw [show (N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂ =
          (N u₁)⁻¹ • (u₁ - u₂) + ((N u₂ - N u₁) / (N u₁ * N u₂)) • u₂ by
        rw [← hscal]; module]
      have hterm1 : ‖(N u₁)⁻¹ • (u₁ - u₂)‖ ≤ (c₁ * (R₂ + 2 * η))⁻¹ * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN₁_pos.le)]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hc₁ hden_pos) hN₁_ge) (norm_nonneg _)
      have hterm2 : ‖((N u₂ - N u₁) / (N u₁ * N u₂)) • u₂‖ ≤
          (c₂ / (c₁ ^ 2 * (R₂ + 2 * η))) * ‖u₁ - u₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hN₁_pos hN₂_pos)]
        have hNdiff := (norm_sub_norm_le_of_subadd_smul hN_add hN_smul u₂ u₁).trans
          ((hN_ub (u₂ - u₁)).trans_eq (by rw [norm_sub_rev]))
        have hu₂_le : ‖u₂‖ / N u₂ ≤ c₁⁻¹ := (div_le_iff₀ hN₂_pos).mpr <| by
          rw [mul_comm c₁⁻¹, le_mul_inv_iff₀ hc₁, mul_comm]; exact hN_lb u₂
        calc |N u₂ - N u₁| / (N u₁ * N u₂) * ‖u₂‖
            = (|N u₂ - N u₁| / N u₁) * (‖u₂‖ / N u₂) := by ring
          _ ≤ ((c₂ * ‖u₁ - u₂‖) / (c₁ * (R₂ + 2 * η))) * c₁⁻¹ := by gcongr
          _ = (c₂ / (c₁ ^ 2 * (R₂ + 2 * η))) * ‖u₁ - u₂‖ := by
              field_simp [hc₁.ne', hden_pos.ne']
      refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      field_simp [hc₁.ne', hden_pos.ne']
    have hη_ratio : η / (R₂ + 2 * η) ≤ 1 / 2 := by rw [div_le_div_iff₀ hden_pos two_pos]; linarith
    rw [show Ψ z₁ - Ψ z₂ = (proj z₁ - proj z₂) + η • ((N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂) by
      dsimp only [Ψ, u₁, u₂]; rw [div_eq_mul_inv, div_eq_mul_inv]; module]
    calc ‖(proj z₁ - proj z₂) + η • ((N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂)‖
        ≤ ‖proj z₁ - proj z₂‖ + ‖η • ((N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂)‖ := norm_add_le _ _
      _ = ‖proj z₁ - proj z₂‖ + η * ‖(N u₁)⁻¹ • u₁ - (N u₂)⁻¹ • u₂‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη]
      _ ≤ ‖z₁ - z₂‖ + (η / (R₂ + 2 * η)) * (c₁⁻¹ + c₂ / c₁ ^ 2) * ‖u₁ - u₂‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hunit_diff hη,
            show η * (((c₁⁻¹ + c₂ / c₁ ^ 2) / (R₂ + 2 * η)) * ‖u₁ - u₂‖) =
              (η / (R₂ + 2 * η)) * (c₁⁻¹ + c₂ / c₁ ^ 2) * ‖u₁ - u₂‖ by ring]
      _ ≤ ‖z₁ - z₂‖ + (1 / 2) * (c₁⁻¹ + c₂ / c₁ ^ 2) * (2 * ‖z₁ - z₂‖) := by gcongr
      _ = L * ‖z₁ - z₂‖ := by dsimp only [L]; ring
  have hΨ_surj : {α : EuclideanSpace ℝ (Fin q) | ∃ y ∈ A, ∃ w : EuclideanSpace ℝ (Fin q),
      N w = 1 ∧ (∀ u ∈ A, ⟪w, u - y⟫ ≤ 0) ∧ α = y + η • w} ⊆ Ψ '' Metric.sphere c R' := by
    rintro α ⟨y, hyA, w, hwN, hw_norm, rfl⟩
    have hw_ne_zero : 0 < ‖w‖ := by
      by_contra hle; push Not at hle
      have h1 := hN_ub w; rw [le_antisymm hle (norm_nonneg w), mul_zero, hwN] at h1; linarith
    let g : ℝ → ℝ := fun t ↦ ‖(y - c) + t • w‖
    have hg0 : g 0 < R' := by
      have hyc : ‖y - c‖ ≤ R₂ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hA_sub hyA
      have : R₂ < R' := by dsimp only [R']; linarith
      simpa [g] using hyc.trans_lt this
    let t₁ : ℝ := (R' + ‖y - c‖) / ‖w‖; have ht₁_pos : 0 < t₁ := div_pos (by positivity) hw_ne_zero
    have hg1 : R' ≤ g t₁ := by
      have htri : ‖t₁ • w‖ ≤ ‖(y - c) + t₁ • w‖ + ‖y - c‖ := by
        simpa [add_sub_cancel_left] using norm_sub_le ((y - c) + t₁ • w) (y - c)
      have htw : ‖t₁ • w‖ = R' + ‖y - c‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le, div_mul_cancel₀ _ hw_ne_zero.ne']
      dsimp only [g]; linarith
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc ht₁_pos.le
      (by fun_prop : Continuous g).continuousOn ⟨hg0.le, hg1⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht_mem.1 fun h0 ↦ by
      rw [← h0] at hgt; exact hg0.ne hgt
    let z : EuclideanSpace ℝ (Fin q) := y + t • w
    have hproj_z : proj z = y :=
      VariationalAnalysis.subsingleton_nearestPts_of_convex hAconv z (hproj z)
        ((VariationalAnalysis.mem_nearestPts_iff_inner_le_zero_of_convex hAconv).mpr
          ⟨hyA, fun u huA ↦ by
            rw [show z - y = t • w from by dsimp [z]; abel, inner_smul_left]
            exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hw_norm u huA)⟩)
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm, show z - c = (y - c) + t • w by dsimp [z]; abel]
      exact hgt
    · simp only [Ψ, hproj_z, show z - y = t • w from by dsimp [z]; abel,
        hN_smul t w, abs_of_pos ht_pos, hwN, mul_one, smul_smul]; rw [div_mul_cancel₀ _ ht_pos.ne']
  let δ : ℝ := ρ / (4 * L * (R₂ + η))
  obtain ⟨S, hS_sub, hS_cov, hS_card⟩ :=
    exists_finset_isCover_sphere_euclidean hq (by positivity : 0 < δ)
  let f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin q) := fun u ↦ Ψ (c + R' • u)
  refine ⟨S.image f, ?_, ?_⟩
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro α hα; obtain ⟨z, hz_sph, rfl⟩ := hΨ_surj hα
    let u : EuclideanSpace ℝ (Fin q) := R'⁻¹ • (z - c)
    have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin q)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hR'_pos.le),
        show ‖z - c‖ = R' from by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph,
        inv_mul_cancel₀ hR'_pos.ne']
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hS_cov
    have hu_mem := hS_cov hu_sph
    simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hu_mem
    obtain ⟨u', hu'S, hu'dist⟩ := hu_mem
    refine Set.mem_iUnion₂.mpr ⟨f u', Finset.mem_coe.mpr (Finset.mem_image_of_mem f hu'S), ?_⟩
    rw [Metric.mem_closedBall, Real.coe_toNNReal _ hρ0.le, dist_eq_norm,
      show Ψ z = f u from congrArg Ψ (by simp [u, smul_smul, mul_inv_cancel₀ hR'_pos.ne'])]
    calc ‖Ψ (c + R' • u) - Ψ (c + R' • u')‖ ≤ L * ‖(c + R' • u) - (c + R' • u')‖ :=
          hΨ_lip _ (by simpa [u, smul_smul, mul_inv_cancel₀ hR'_pos.ne', one_smul] using hz_sph) _
            (by
              rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hR'_pos.le,
                show ‖u'‖ = 1 from by
                  simpa [Metric.mem_sphere, dist_zero_right] using hS_sub hu'S, mul_one])
      _ = L * (R' * dist u u') := by
          rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hR'_pos.le,
            dist_eq_norm]
      _ ≤ L * (R' * (2 * δ)) := by
          gcongr; simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * δ)] using hu'dist
      _ = ρ := by dsimp only [R', δ]; field_simp [hL_pos.ne', hRη.ne']; norm_num
  · have hratio_le : 1 + 2 * Real.sqrt ((q - 1 : ℕ) : ℝ) / δ ≤
        (1 + 8 * L * Real.sqrt ((q - 1 : ℕ) : ℝ)) * ((R₂ + η) / ρ) := by
      rw [show 1 + 2 * Real.sqrt ((q - 1 : ℕ) : ℝ) / δ =
          1 + 8 * L * Real.sqrt ((q - 1 : ℕ) : ℝ) * ((R₂ + η) / ρ) by
        dsimp only [δ]; field_simp [hL_pos.ne', hRη.ne', hρ0.ne']; ring, add_mul, one_mul]
      linarith [(one_le_div hρ0).mpr hρ]
    calc ((S.image f).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (2 * (q : ℝ)) * (1 + 2 * Real.sqrt ((q - 1 : ℕ) : ℝ) / δ) ^ (q - 1) := hS_card
      _ ≤ (2 * (q : ℝ)) *
          ((1 + 8 * L * Real.sqrt ((q - 1 : ℕ) : ℝ)) * ((R₂ + η) / ρ)) ^ (q - 1) := by gcongr
      _ = _ := by dsimp only [L]; rw [mul_pow]; ring

private lemma card_le_of_isSeparated_of_isCover {E : Type*} [PseudoMetricSpace E]
    {T : Set E} {s M : Finset E} {ε : ℝ} (hε : 0 < ε) (hsT : (s : Set E) ⊆ T)
    (hs : Metric.IsSeparated (ENNReal.ofReal ε) (s : Set E))
    (hM : Metric.IsCover (Real.toNNReal (ε / 2)) T (M : Set E)) : s.card ≤ M.card := by
  have h1 : ((s.card : ℕ∞) : ℝ≥0∞) ≤ (M.card : ℝ≥0∞) := by
    have h2 : (Real.toNNReal ε : ℝ≥0) = 2 * Real.toNNReal (ε / 2) := by
      ext; simp [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (half_pos hε).le]; ring
    have hcomp := Metric.packingNumber_two_mul_le_externalCoveringNumber (Real.toNNReal (ε / 2)) T
    rw [← h2] at hcomp
    simpa [Set.encard_coe_eq_coe_finsetCard] using
      (hs.encard_le_packingNumber hsT).trans (hcomp.trans hM.externalCoveringNumber_le_encard)
  exact_mod_cast (by exact_mod_cast h1 : (s.card : ℕ∞) ≤ (M.card : ℕ∞))

/-- **Frontier packing bound in arbitrary finite-dimensional real normed spaces**. -/
theorem card_isSeparated_frontier_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hq : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ {A : Set E} {c : E} {R ε : ℝ} {s : Finset E},
      A.Nonempty → IsClosed A → Convex ℝ A → 0 < R → A ⊆ Metric.closedBall c R →
      0 < ε → ε ≤ 2 * R → (s : Set E) ⊆ frontier A →
      Metric.IsSeparated (ENNReal.ofReal ε) (s : Set E) →
      (s.card : ℝ) ≤ C * (R / ε) ^ (Module.finrank ℝ E - 1) := by
  let q := Module.finrank ℝ E
  obtain ⟨e, c₁, c₂, hc₁, hc₁_le, he_lb, he_ub⟩ := exists_euclideanEquiv_bounds hq
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁_le
  let C₂ : ℝ := (2 * (q : ℝ)) * (1 + 8 * 3 * Real.sqrt ((q - 1 : ℕ) : ℝ)) ^ (q - 1) *
    (2 * c₂ / c₁) ^ (q - 1)
  refine ⟨C₂, by positivity, ?_⟩
  intro A c R ε s hAne hAcl hAconv hR hA_sub hε hε_le hs_fr hs_sep
  let A₂ : Set (EuclideanSpace ℝ (Fin q)) := e '' A
  have hA₂_ne : A₂.Nonempty := hAne.image e
  have hA₂_cl : IsClosed A₂ := e.toHomeomorph.isClosed_image.mpr hAcl
  have hA₂_conv : Convex ℝ A₂ := hAconv.linear_image e.toLinearMap
  have hA₂_sub : A₂ ⊆ Metric.closedBall (e c) (c₂ * R) := by
    rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    refine (he_ub (x - c)).trans (mul_le_mul_of_nonneg_left ?_ hc₂.le)
    rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp (hA_sub hx)
  have hε₂_pos : 0 < c₁ * ε := mul_pos hc₁ hε
  obtain ⟨M, hM_cov, hM_card⟩ := exists_finset_isCover_deviation_euclidean hq (N := norm)
    (c₁ := 1) (c₂ := 1) zero_lt_one (fun _ ↦ by rw [one_mul]) (fun _ ↦ by rw [one_mul])
    norm_add_le (fun t x ↦ by rw [norm_smul, Real.norm_eq_abs]) hA₂_ne hA₂_cl hA₂_conv
    (c := e c) (R₂ := c₂ * R) (η := 0) (ρ := (c₁ * ε) / 2) (by positivity) hA₂_sub le_rfl
    (by positivity) (half_pos hε₂_pos) (by
      rw [add_zero]; calc (c₁ * ε) / 2 ≤ (c₂ * (2 * R)) / 2 := by gcongr
        _ = c₂ * R := by ring)
  have hs₂_sub : ((s.image e : Finset _) : Set (EuclideanSpace ℝ (Fin q))) ⊆
      {α | ∃ y ∈ A₂, ∃ w : EuclideanSpace ℝ (Fin q),
        ‖w‖ = 1 ∧ (∀ u ∈ A₂, ⟪w, u - y⟫ ≤ 0) ∧ α = y + (0 : ℝ) • w} := by
    intro _ hmem; simp only [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨x, hx, rfl⟩ := hmem
    have hx_fr : e x ∈ frontier A₂ := by
      change e.toHomeomorph x ∈ frontier (e.toHomeomorph '' A)
      rw [← Homeomorph.image_frontier]; exact ⟨x, hs_fr hx, rfl⟩
    obtain ⟨w, hw_norm, hw_out⟩ :=
      exists_unit_outward_normal_of_mem_frontier hA₂_ne hA₂_cl hA₂_conv hx_fr
    exact ⟨e x, hA₂_cl.closure_eq ▸ hx_fr.1, w, hw_norm, hw_out, by simp⟩
  have hs₂_sep : Metric.IsSeparated (ENNReal.ofReal (c₁ * ε))
      ((s.image e : Finset _) : Set (EuclideanSpace ℝ (Fin q))) := by
    intro _ hxmem _ hymem hne; simp only [Finset.mem_coe, Finset.mem_image] at hxmem hymem
    obtain ⟨x, hx, rfl⟩ := hxmem; obtain ⟨y, hy, rfl⟩ := hymem
    have hsep : ENNReal.ofReal ε < edist x y := hs_sep hx hy fun h ↦ hne (congrArg e h)
    rw [edist_dist] at hsep ⊢
    have hlt : ε < dist x y := by
      by_contra hle; push Not at hle; exact hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hlt' : c₁ * ε < dist (e x) (e y) := lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hc₁)
      (by rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact he_lb (x - y))
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (mul_pos hc₁ hε) hlt')).mpr hlt'
  have hle_M := Finset.card_image_of_injective s e.injective ▸
    card_le_of_isSeparated_of_isCover hε₂_pos hs₂_sub hs₂_sep hM_cov
  rw [show (1 : ℝ) + (1 : ℝ)⁻¹ + (1 : ℝ) / (1 : ℝ) ^ 2 = 3 by norm_num,
    show (c₂ * R + 0) / ((c₁ * ε) / 2) = (2 * c₂ / c₁) * (R / ε) by
      field_simp [hc₁.ne', hε.ne']; ring, mul_pow] at hM_card
  exact (by exact_mod_cast hle_M : (s.card : ℝ) ≤ (M.card : ℝ)).trans
    (by simpa [C₂, mul_assoc] using hM_card)

private lemma norm_toLp_le_norm_one {q : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Fin q → ℝ) :
    ‖WithLp.toLp r x‖ ≤ ‖WithLp.toLp 1 x‖ := by
  have hnorm1 : ‖WithLp.toLp 1 x‖ = ∑ i : Fin q, |x i| := by
    simp [PiLp.norm_eq_of_L1, Real.norm_eq_abs]
  rcases r.trichotomy with rfl | rfl | hr
  · exact absurd (Fact.out : (1 : ℝ≥0∞) ≤ 0) (by simp)
  · rw [PiLp.norm_eq_ciSup, hnorm1]
    rcases Nat.eq_zero_or_pos q with rfl | hq_pos
    · simp
    · have : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
      exact ciSup_le fun i ↦ by
        simpa [Real.norm_eq_abs] using
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
  · have hr_pos : 0 < r.toReal := hr
    have h1_le : 1 ≤ r.toReal := by
      have hne_top : r ≠ ⊤ := by rintro rfl; simp at hr
      simpa using ENNReal.toReal_mono hne_top (Fact.out : 1 ≤ r)
    rw [PiLp.norm_eq_sum hr_pos, hnorm1]
    have hsum_le : ∑ i : Fin q, ‖x i‖ ^ r.toReal ≤ (∑ i : Fin q, |x i|) ^ r.toReal := by
      calc ∑ i : Fin q, ‖x i‖ ^ r.toReal
          ≤ ∑ i : Fin q, |x i| * (∑ j : Fin q, |x j|) ^ (r.toReal - 1) :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs]; rcases eq_or_ne |x i| 0 with h0 | hne
              · rw [h0, Real.zero_rpow hr_pos.ne', zero_mul]
              · have hpos := (abs_nonneg (x i)).lt_of_ne' hne
                calc |x i| ^ r.toReal = |x i| * |x i| ^ (r.toReal - 1) := by
                      conv_lhs => rw [show r.toReal = 1 + (r.toReal - 1) by ring]
                      rw [Real.rpow_add hpos, Real.rpow_one]
                  _ ≤ |x i| * (∑ j : Fin q, |x j|) ^ (r.toReal - 1) := mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow hpos.le (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j))
                        (Finset.mem_univ i)) (sub_nonneg.mpr h1_le)) hpos.le
        _ = (∑ i : Fin q, |x i|) * (∑ j : Fin q, |x j|) ^ (r.toReal - 1) := by rw [← Finset.sum_mul]
        _ = (∑ i : Fin q, |x i|) ^ r.toReal := by
            rcases eq_or_ne (∑ i : Fin q, |x i|) 0 with hs0 | hsne
            · rw [hs0, Real.zero_rpow hr_pos.ne', zero_mul]
            · have hs_pos := (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)).lt_of_ne' hsne
              rw [← Real.rpow_one_add' hs_pos.le (by linarith : 1 + (r.toReal - 1) ≠ 0),
                add_sub_cancel]
    calc (∑ i : Fin q, ‖x i‖ ^ r.toReal) ^ (1 / r.toReal)
        ≤ ((∑ i : Fin q, |x i|) ^ r.toReal) ^ (1 / r.toReal) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hr_pos.le)
      _ = ∑ i : Fin q, |x i| := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
            mul_one_div_cancel hr_pos.ne', Real.rpow_one]

private lemma norm_toLp_le_sqrt_mul_norm_two {q : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Fin q → ℝ) :
    ‖WithLp.toLp r x‖ ≤ Real.sqrt q * ‖WithLp.toLp 2 x‖ :=
  (norm_toLp_le_norm_one x).trans (by
    simpa [PiLp.norm_eq_of_L1, Real.norm_eq_abs] using
      PiLp.sum_norm_le_sqrt_card_mul_norm (WithLp.toLp 2 x))

private lemma norm_two_le_sqrt_mul_norm_toLp {q : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : Fin q → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt q * ‖WithLp.toLp r x‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum_const : ∑ _i : Fin q, ‖WithLp.toLp r x‖ ^ 2 = (q : ℝ) * ‖WithLp.toLp r x‖ ^ 2 := by
    simp
  have hle : ∑ i : Fin q, ‖x i‖ ^ 2 ≤ (q : ℝ) * ‖WithLp.toLp r x‖ ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (PiLp.norm_apply_le (WithLp.toLp r x) i) 2).trans_eq hsum_const
  calc Real.sqrt (∑ i : Fin q, ‖(WithLp.toLp 2 x) i‖ ^ 2)
      ≤ Real.sqrt ((q : ℝ) * ‖WithLp.toLp r x‖ ^ 2) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt q * ‖WithLp.toLp r x‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg q), Real.sqrt_sq (norm_nonneg _)]

/-- **Dual-offset deviation packing bound in `PiLp`**. -/
theorem card_isSeparated_deviation_le {q : ℕ} (hq : 1 ≤ q) {p pDual : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ pDual)] :
    ∃ C > 0, ∀ {A : Set (PiLp p (fun _ : Fin q ↦ ℝ))} {c : PiLp p (fun _ : Fin q ↦ ℝ)}
      {R η ε : ℝ} {s : Finset (PiLp p (fun _ : Fin q ↦ ℝ))},
      A.Nonempty → IsClosed A → Convex ℝ A → 0 < R → A ⊆ Metric.closedBall c R →
      0 ≤ η → 0 < ε → ε ≤ 2 * (R + η) →
      (∀ α ∈ s, ∃ y ∈ A, ∃ w : Fin q → ℝ, ‖WithLp.toLp pDual w‖ = 1 ∧
        (∀ u ∈ A, 0 ≤ ∑ j : Fin q, w j * (u j - y j)) ∧ α = y - η • WithLp.toLp p w) →
      Metric.IsSeparated (ENNReal.ofReal ε) (s : Set (PiLp p (fun _ : Fin q ↦ ℝ))) →
      (s.card : ℝ) ≤ C * ((R + η) / ε) ^ (q - 1) := by
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  let L : ℝ := 1 + Real.sqrt q + Real.sqrt q * q
  let C : ℝ := (2 * (q : ℝ)) * (1 + 8 * L * Real.sqrt ((q - 1 : ℕ) : ℝ)) ^ (q - 1) *
    (2 * (q : ℝ)) ^ (q - 1)
  refine ⟨C, by positivity, ?_⟩
  intro A c R η ε s hAne hAcl hAconv hR hA_sub hη hε hε_le hs_dev hs_sep
  let toEuc : PiLp p (fun _ : Fin q ↦ ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin q) :=
    (WithLp.linearEquiv p ℝ (Fin q → ℝ)).toContinuousLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toContinuousLinearEquiv.symm
  let A₂ : Set (EuclideanSpace ℝ (Fin q)) := toEuc '' A
  have hA₂_ne : A₂.Nonempty := hAne.image toEuc
  have hA₂_cl : IsClosed A₂ := toEuc.toHomeomorph.isClosed_image.mpr hAcl
  have hA₂_conv : Convex ℝ A₂ := hAconv.linear_image toEuc.toLinearMap
  let R₂ : ℝ := Real.sqrt q * R
  have hA₂_sub : A₂ ⊆ Metric.closedBall (toEuc c) R₂ := by
    rintro _ ⟨x, hx, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
    refine (norm_two_le_sqrt_mul_norm_toLp (r := p) (fun j ↦ x j - c j)).trans
      (mul_le_mul_of_nonneg_left ?_ hsq_pos.le)
    rw [show WithLp.toLp p (fun j ↦ x j - c j) = x - c from rfl, ← dist_eq_norm]
    exact Metric.mem_closedBall.mp (hA_sub hx)
  let N : EuclideanSpace ℝ (Fin q) → ℝ := fun x ↦ ‖WithLp.toLp pDual (WithLp.ofLp x)‖
  have h1_le_sq : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hε₂_pos : 0 < ε / Real.sqrt q := div_pos hε hsq_pos
  obtain ⟨M, hM_cov, hM_card⟩ := exists_finset_isCover_deviation_euclidean hq (N := N)
    (c₁ := (Real.sqrt q)⁻¹) (c₂ := Real.sqrt q) (inv_pos.mpr hsq_pos)
    (fun x ↦ (inv_mul_le_iff₀ hsq_pos).mpr
      (norm_two_le_sqrt_mul_norm_toLp (r := pDual) (WithLp.ofLp x)))
    (fun x ↦ norm_toLp_le_sqrt_mul_norm_two (r := pDual) (WithLp.ofLp x))
    (fun x y ↦ norm_add_le (WithLp.toLp pDual (WithLp.ofLp x)) (WithLp.toLp pDual (WithLp.ofLp y)))
    (fun t x ↦ by simpa [N, Real.norm_eq_abs] using norm_smul t (WithLp.toLp pDual (WithLp.ofLp x)))
    hA₂_ne hA₂_cl hA₂_conv (c := toEuc c) (R₂ := R₂) (η := η) (ρ := (ε / Real.sqrt q) / 2)
    (by positivity) hA₂_sub hη (by positivity) (half_pos hε₂_pos)
    (calc (ε / Real.sqrt q) / 2 ≤ ε / 2 := by gcongr; exact div_le_self hε.le h1_le_sq
      _ ≤ (2 * (R + η)) / 2 := by gcongr
      _ = R + η := by ring
      _ ≤ R₂ + η := by linarith [le_mul_of_one_le_left hR.le h1_le_sq])
  have hs₂_sub : ((s.image toEuc : Finset _) : Set (EuclideanSpace ℝ (Fin q))) ⊆
      {α | ∃ y ∈ A₂, ∃ w : EuclideanSpace ℝ (Fin q),
        N w = 1 ∧ (∀ u ∈ A₂, ⟪w, u - y⟫ ≤ 0) ∧ α = y + η • w} := by
    intro _ hmem; simp only [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨α, hαs, rfl⟩ := hmem; obtain ⟨y, hyA, w, hw_norm, hw_var, rfl⟩ := hs_dev α hαs
    let wNeg : EuclideanSpace ℝ (Fin q) := -WithLp.toLp 2 w
    refine ⟨toEuc y, ⟨y, hyA, rfl⟩, wNeg, ?_, ?_, ?_⟩
    · dsimp only [N, wNeg]
      rw [WithLp.ofLp_neg, WithLp.ofLp_toLp,
        show WithLp.toLp pDual (-w) = -WithLp.toLp pDual w from rfl, norm_neg, hw_norm]
    · rintro _ ⟨u, huA, rfl⟩
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, wNeg,
        PiLp.neg_apply]
      rw [show (∑ i : Fin q, (toEuc u i - toEuc y i) * -w i) =
          -(∑ j : Fin q, w j * (u j - y j)) from by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          change (u j - y j) * -w j = -(w j * (u j - y j)); ring]
      exact neg_nonpos.mpr (hw_var u huA)
    · ext j; change y j - η * w j = y j + η * (-w j); ring
  have hs₂_sep : Metric.IsSeparated (ENNReal.ofReal (ε / Real.sqrt q))
      ((s.image toEuc : Finset _) : Set (EuclideanSpace ℝ (Fin q))) := by
    intro _ hxmem _ hymem hne; simp only [Finset.mem_coe, Finset.mem_image] at hxmem hymem
    obtain ⟨x, hx, rfl⟩ := hxmem; obtain ⟨y, hy, rfl⟩ := hymem
    have hsep : ENNReal.ofReal ε < edist x y := hs_sep hx hy fun h ↦ hne (congrArg toEuc h)
    rw [edist_dist] at hsep ⊢
    have hlt : ε < dist x y := by
      by_contra hle; push Not at hle; exact hsep.not_ge (ENNReal.ofReal_le_ofReal hle)
    have hlt' : ε / Real.sqrt q < dist (toEuc x) (toEuc y) := (div_lt_iff₀' hsq_pos).mpr <| by
      rw [dist_eq_norm] at hlt; rw [dist_eq_norm]
      exact hlt.trans_le (norm_toLp_le_sqrt_mul_norm_two (r := p) (fun j ↦ x j - y j))
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hε₂_pos hlt')).mpr hlt'
  have hle_M := Finset.card_image_of_injective s toEuc.injective ▸
    card_le_of_isSeparated_of_isCover hε₂_pos hs₂_sub hs₂_sep hM_cov
  have hsq_sq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg q)
  have hL_eq : 1 + (Real.sqrt q)⁻¹⁻¹ + Real.sqrt q / (Real.sqrt q)⁻¹ ^ 2 = L := by
    rw [inv_inv, div_eq_mul_inv, inv_pow, inv_inv, Real.sq_sqrt (Nat.cast_nonneg q)]
  have hratio_le : (R₂ + η) / ((ε / Real.sqrt q) / 2) ≤ (2 * (q : ℝ)) * ((R + η) / ε) := by
    rw [show (R₂ + η) / ((ε / Real.sqrt q) / 2) = 2 * (Real.sqrt q * R₂ + Real.sqrt q * η) / ε by
      field_simp [hsq_pos.ne', hε.ne'], div_le_iff₀ hε]
    have hsq_le_q : Real.sqrt q ≤ (q : ℝ) := by nlinarith [h1_le_sq, hsq_sq]
    have hnum : Real.sqrt q * R₂ + Real.sqrt q * η ≤ (q : ℝ) * (R + η) := by
      dsimp only [R₂]; rw [← mul_assoc, hsq_sq]; nlinarith
    calc 2 * (Real.sqrt q * R₂ + Real.sqrt q * η) ≤ 2 * ((q : ℝ) * (R + η)) := by gcongr
      _ = 2 * (q : ℝ) * ((R + η) / ε) * ε := by field_simp [hε.ne']
  rw [hL_eq] at hM_card
  exact (by exact_mod_cast hle_M : (s.card : ℝ) ≤ (M.card : ℝ)).trans (hM_card.trans (by
    calc _ ≤ (2 * (q : ℝ)) * (1 + 8 * L * Real.sqrt ((q - 1 : ℕ) : ℝ)) ^ (q - 1) *
        ((2 * (q : ℝ)) * ((R + η) / ε)) ^ (q - 1) := by gcongr
      _ = C * ((R + η) / ε) ^ (q - 1) := by rw [mul_pow]; dsimp only [C]; ring))

end BoundaryAndDeviationPacking

end Convex

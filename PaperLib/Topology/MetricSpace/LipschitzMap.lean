module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Metric Spaces of Bounded-Constant Lipschitz Mappings

For pseudometric spaces `α` and `β` and a nonnegative constant `K : ℝ≥0`, this module studies the
bundled space `LipschitzWithMap K α β` of `K`-Lipschitz mappings `f : α → β`. When `α` is a
bounded metric space, `LipschitzWithMap K α β` carries the uniform supremum metric
`dist f g = sSup (Set.range fun x ↦ dist (f x) (g x))`. Completeness of `β` passes to
`LipschitzWithMap K α β` (hence yielding a Baire space automatically), and when `α` is compact and
`β` is separable, the isometric embedding into `C(α, β)` yields separability of
`LipschitzWithMap K α β`. For unbounded subsets `Q` of a pointed pseudometric (in particular,
normed) space `X`, the module also constructs the complete exhaustion metric
`exhaustionMetricSpace` weighted over closed balls of radius `n + 1`.

## Main declarations

- `LipschitzWithMap`: bundled `K`-Lipschitz maps between pseudometric spaces, with `FunLike`,
  `ContinuousMapClass`, and `toContinuousMap`.
- `LipschitzWithMap.const`, `LipschitzWithMap.instZero`, `LipschitzWithMap.instInhabited`,
  `LipschitzWithMap.addConst`, `LipschitzWithMap.subConst`,
  `LipschitzWithMap.smulToOneOfNonneg`, `LipschitzWithMap.ofMono`: basic constructors and
  operations preserving Lipschitz bounds.
- `LipschitzWithMap.bddAbove_range_dist`, `LipschitzWithMap.instPseudoMetricSpace`,
  `LipschitzWithMap.instMetricSpace`, `LipschitzWithMap.dist_eq_sSup_range`,
  `LipschitzWithMap.dist_apply_le_dist`, `LipschitzWithMap.dist_le_iff`,
  `LipschitzWithMap.dist_lt_of_le_of_lt`, `LipschitzWithMap.dist_addConst`,
  `LipschitzWithMap.dist_subConst`: bounded-domain supremum metric and its distance API.
- `LipschitzWithMap.norm_apply_le_mul_diam_of_zero_mem_range`,
  `LipschitzWithMap.norm_apply_le_mul_diam_set_of_zero_mem_range`: diameter bounds for Lipschitz
  mappings attaining zero.
- `LipschitzWithMap.instCompleteSpace`, `LipschitzWithMap.isometry_toContinuousMap`,
  `LipschitzWithMap.instSecondCountableTopology`, `LipschitzWithMap.instSeparableSpace`:
  completeness, isometric embedding into `C(α, β)`, and compact-domain separability.
- `LipschitzWithMap.exhaustionDist`, `LipschitzWithMap.exhaustionMetricSpace`,
  `LipschitzWithMap.exhaustionCompleteSpace`: complete exhaustion metric for unbounded domains.
- `LipschitzWithMap.instNontrivial`, `LipschitzWithMap.dist_zero_const_one_Icc_zero_one`,
  `LipschitzWithMap.witnesses_Icc_zero_one`,
  `LipschitzWithMap.exhaustionDist_zero_const_one_univ_real`: concrete nontriviality, completeness,
  Baire, and separability witnesses.
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped NNReal Topology

/-- A bundled `K`-Lipschitz mapping between pseudometric spaces (`K : ℝ≥0`). -/
@[ext]
structure LipschitzWithMap (K : ℝ≥0) (α β : Type*) [PseudoMetricSpace α]
    [PseudoMetricSpace β] where
  /-- The underlying function of a `K`-Lipschitz mapping. -/
  toFun : α → β
  /-- Proof that the underlying function is `K`-Lipschitz. -/
  lipschitzWith : LipschitzWith K toFun

namespace LipschitzWithMap

/-! ### Core Coercions, Constructors, and Operations -/

section Basic

variable {K K₁ K₂ : ℝ≥0} {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Coercion of a bundled `K`-Lipschitz map to its underlying function. -/
instance instFunLike : FunLike (LipschitzWithMap K α β) α β where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every bundled `K`-Lipschitz map is continuous. -/
instance instContinuousMapClass : ContinuousMapClass (LipschitzWithMap K α β) α β where
  map_continuous f := f.lipschitzWith.continuous

@[simp]
theorem toFun_eq_coe {f : LipschitzWithMap K α β} : f.toFun = f := rfl

theorem coe_mk (f : α → β) (hf : LipschitzWith K f) : ⇑(LipschitzWithMap.mk f hf) = f := rfl

@[simp, grind =]
theorem mk_apply (f : α → β) (hf : LipschitzWith K f) (x : α) :
    LipschitzWithMap.mk f hf x = f x := rfl

/-- Pointwise Lipschitz distance bound for a bundled `K`-Lipschitz mapping. -/
protected theorem dist_le_mul (f : LipschitzWithMap K α β) (x y : α) :
    dist (f x) (f y) ≤ K * dist x y :=
  f.lipschitzWith.dist_le_mul x y

/-- The underlying continuous map `C(α, β)` of a bundled `K`-Lipschitz mapping. -/
def toContinuousMap (f : LipschitzWithMap K α β) : C(α, β) :=
  ⟨f, f.lipschitzWith.continuous⟩

theorem toContinuousMap_def (f : LipschitzWithMap K α β) :
    f.toContinuousMap = ⟨f, f.lipschitzWith.continuous⟩ := rfl

@[simp, grind =]
theorem toContinuousMap_apply (f : LipschitzWithMap K α β) (x : α) :
    f.toContinuousMap x = f x := rfl

/-- Coercion of `K`-Lipschitz maps to `ContinuousMap` is injective. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap (K := K) (α := α) (β := β)) := fun _ _ h ↦
  DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x

/-- The constant mapping with value `b : β`, viewed as a `K`-Lipschitz mapping. -/
def const (K : ℝ≥0) (b : β) : LipschitzWithMap K α β where
  toFun _ := b
  lipschitzWith := (LipschitzWith.const b).weaken zero_le

theorem const_def (K : ℝ≥0) (b : β) :
    (const K b : LipschitzWithMap K α β) =
      ⟨fun _ ↦ b, (LipschitzWith.const b).weaken zero_le⟩ := rfl

@[simp, grind =]
theorem const_apply (K : ℝ≥0) (b : β) (x : α) : (const K b : LipschitzWithMap K α β) x = b := rfl

/-- The zero constant `K`-Lipschitz mapping when the codomain has a zero element. -/
instance instZero [Zero β] : Zero (LipschitzWithMap K α β) :=
  ⟨const K 0⟩

/-- Inhabited instance given by the zero constant `K`-Lipschitz mapping. -/
instance instInhabited [Zero β] : Inhabited (LipschitzWithMap K α β) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply [Zero β] (x : α) : (0 : LipschitzWithMap K α β) x = 0 := rfl

/-- Monotonicity in the Lipschitz constant: every `K₁`-Lipschitz map is `K₂`-Lipschitz for
`K₁ ≤ K₂`. -/
def ofMono {K₁ K₂ : ℝ≥0} (h : K₁ ≤ K₂) (f : LipschitzWithMap K₁ α β) :
    LipschitzWithMap K₂ α β where
  toFun := f
  lipschitzWith := f.lipschitzWith.weaken h

theorem ofMono_def (h : K₁ ≤ K₂) (f : LipschitzWithMap K₁ α β) :
    ofMono h f = ⟨f, f.lipschitzWith.weaken h⟩ := rfl

@[simp, grind =]
theorem ofMono_apply (h : K₁ ≤ K₂) (f : LipschitzWithMap K₁ α β) (x : α) :
    ofMono h f x = f x := rfl

/-- Whenever the domain is nonempty and the codomain is nontrivial, `LipschitzWithMap K α β` is
nontrivial (witnessed by distinct constant maps). -/
instance instNontrivial [Nonempty α] [Nontrivial β] : Nontrivial (LipschitzWithMap K α β) := by
  obtain ⟨b₁, b₂, hne⟩ := exists_pair_ne β
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨const K b₁, const K b₂, fun h ↦ hne (by simpa using DFunLike.congr_fun h a)⟩⟩

end Basic

section NormedOps

variable {K : ℝ≥0} {α β : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup β]

/-- Translate the values of a `K`-Lipschitz map by a constant `c : β`. -/
def addConst (f : LipschitzWithMap K α β) (c : β) : LipschitzWithMap K α β where
  toFun x := f x + c
  lipschitzWith := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_add_right] using f.dist_le_mul x y

theorem addConst_def (f : LipschitzWithMap K α β) (c : β) :
    f.addConst c = ⟨fun x ↦ f x + c, (f.addConst c).lipschitzWith⟩ := rfl

@[simp, grind =]
theorem addConst_apply (f : LipschitzWithMap K α β) (c : β) (x : α) :
    f.addConst c x = f x + c := rfl

/-- Subtract a constant `c : β` from the values of a `K`-Lipschitz map. -/
def subConst (f : LipschitzWithMap K α β) (c : β) : LipschitzWithMap K α β where
  toFun x := f x - c
  lipschitzWith := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_sub_right] using f.dist_le_mul x y

theorem subConst_def (f : LipschitzWithMap K α β) (c : β) :
    f.subConst c = ⟨fun x ↦ f x - c, (f.subConst c).lipschitzWith⟩ := rfl

@[simp, grind =]
theorem subConst_apply (f : LipschitzWithMap K α β) (c : β) (x : α) :
    f.subConst c x = f x - c := rfl

/-- Scale a `K`-Lipschitz map into a real seminormed space by a nonnegative scalar `c` satisfying
`c * K ≤ 1` to obtain a `1`-Lipschitz map. -/
def smulToOneOfNonneg [NormedSpace ℝ β] (f : LipschitzWithMap K α β) {c : ℝ} (hc : 0 ≤ c)
    (hcK : c * K ≤ 1) : LipschitzWithMap 1 α β where
  toFun x := c • f x
  lipschitzWith := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (c • f x) (c • f y)
        = ‖c‖ * dist (f x) (f y) := dist_smul₀ c (f x) (f y)
      _ = c * dist (f x) (f y) := by rw [Real.norm_of_nonneg hc]
      _ ≤ c * (K * dist x y) := mul_le_mul_of_nonneg_left (f.dist_le_mul x y) hc
      _ = (c * K) * dist x y := (mul_assoc c (K : ℝ) _).symm
      _ ≤ 1 * dist x y := mul_le_mul_of_nonneg_right hcK dist_nonneg
      _ = (1 : ℝ≥0) * dist x y := by simp

theorem smulToOneOfNonneg_def [NormedSpace ℝ β] (f : LipschitzWithMap K α β) {c : ℝ}
    (hc : 0 ≤ c) (hcK : c * K ≤ 1) :
    f.smulToOneOfNonneg hc hcK = ⟨fun x ↦ c • f x, (f.smulToOneOfNonneg hc hcK).lipschitzWith⟩ :=
  rfl

@[simp, grind =]
theorem smulToOneOfNonneg_apply [NormedSpace ℝ β] (f : LipschitzWithMap K α β) {c : ℝ}
    (hc : 0 ≤ c) (hcK : c * K ≤ 1) (x : α) :
    f.smulToOneOfNonneg hc hcK x = c • f x := rfl

/-- Diameter bound on a bounded subset: if a `K`-Lipschitz map `f : Q → β` attains `0`, then
`‖f z‖ ≤ K * diam Q` for every `z : Q`. -/
theorem norm_apply_le_mul_diam_set_of_zero_mem_range {Q : Set α} (f : LipschitzWithMap K Q β)
    (hQ : Bornology.IsBounded Q) (hf0 : (0 : β) ∈ range f) (z : Q) :
    ‖f z‖ ≤ K * diam Q := by
  obtain ⟨z₀, hz₀⟩ := hf0
  calc ‖f z‖ = dist (f z) (f z₀) := by rw [hz₀, dist_zero_right]
    _ ≤ K * dist z z₀ := f.dist_le_mul z z₀
    _ ≤ K * diam Q :=
      mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hQ z.2 z₀.2) (NNReal.coe_nonneg K)

end NormedOps

/-! ### Bounded-Domain Supremum Metric -/

section BoundedPseudoMetric

variable {K : ℝ≥0} {α β : Type*} [PseudoMetricSpace α] [BoundedSpace α] [PseudoMetricSpace β]

/-- On a bounded pseudometric domain, the pointwise distances between two `K`-Lipschitz maps are
bounded above. -/
theorem bddAbove_range_dist (f g : LipschitzWithMap K α β) :
    BddAbove (range fun x ↦ dist (f x) (g x)) := by
  by_cases hα : Nonempty α
  · obtain ⟨x₀⟩ := hα
    refine ⟨dist (f x₀) (g x₀) + 2 * K * diam (univ : Set α), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hdiam : dist x x₀ ≤ diam (univ : Set α) :=
      dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) (mem_univ x) (mem_univ x₀)
    have h1 : dist (f x) (f x₀) ≤ K * diam (univ : Set α) :=
      (f.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left hdiam (NNReal.coe_nonneg K))
    have h2 : dist (g x₀) (g x) ≤ K * diam (univ : Set α) := by
      rw [dist_comm]
      exact (g.dist_le_mul x x₀).trans (mul_le_mul_of_nonneg_left hdiam (NNReal.coe_nonneg K))
    calc dist (f x) (g x)
        ≤ dist (f x) (f x₀) + dist (f x₀) (g x₀) + dist (g x₀) (g x) := dist_triangle4 _ _ _ _
      _ ≤ K * diam (univ : Set α) + dist (f x₀) (g x₀) + K * diam (univ : Set α) := by linarith
      _ = dist (f x₀) (g x₀) + 2 * K * diam (univ : Set α) := by ring
  · rw [range_eq_empty_iff.mpr (not_nonempty_iff.mp hα)]
    exact bddAbove_empty

/-- Uniform supremum pseudometric structure on `LipschitzWithMap K α β` for bounded `α`. -/
noncomputable instance instPseudoMetricSpace :
    PseudoMetricSpace (LipschitzWithMap K α β) where
  dist f g := sSup (range fun x ↦ dist (f x) (g x))
  dist_self f := by
    refine le_antisymm ?_ (Real.sSup_nonneg <| forall_mem_range.mpr fun _ ↦ dist_nonneg)
    exact Real.sSup_le (forall_mem_range.mpr fun _ ↦ by simp) le_rfl
  dist_comm f g := by
    simp_rw [dist_comm (f _) (g _)]
  dist_triangle f g h := by
    have hfg_nn : 0 ≤ sSup (range fun x ↦ dist (f x) (g x)) :=
      Real.sSup_nonneg <| forall_mem_range.mpr fun _ ↦ dist_nonneg
    have hgh_nn : 0 ≤ sSup (range fun x ↦ dist (g x) (h x)) :=
      Real.sSup_nonneg <| forall_mem_range.mpr fun _ ↦ dist_nonneg
    refine Real.sSup_le ?_ (add_nonneg hfg_nn hgh_nn)
    rintro _ ⟨x, rfl⟩
    exact (dist_triangle (f x) (g x) (h x)).trans <|
      add_le_add (le_csSup (bddAbove_range_dist f g) ⟨x, rfl⟩)
        (le_csSup (bddAbove_range_dist g h) ⟨x, rfl⟩)

/-- Definitional formula for the uniform supremum distance on `LipschitzWithMap K α β`. -/
theorem dist_eq_sSup_range (f g : LipschitzWithMap K α β) :
    dist f g = sSup (range fun x ↦ dist (f x) (g x)) := rfl

/-- Pointwise distance is bounded by the uniform distance on `LipschitzWithMap K α β`. -/
theorem dist_apply_le_dist (f g : LipschitzWithMap K α β) (x : α) :
    dist (f x) (g x) ≤ dist f g :=
  le_csSup (bddAbove_range_dist f g) ⟨x, rfl⟩

/-- Uniform distance bound characterization for nonnegative thresholds `C`. -/
theorem dist_le_iff {f g : LipschitzWithMap K α β} {C : ℝ} (hC : 0 ≤ C) :
    dist f g ≤ C ↔ ∀ x : α, dist (f x) (g x) ≤ C :=
  ⟨fun h x ↦ (dist_apply_le_dist f g x).trans h,
    fun h ↦ Real.sSup_le (forall_mem_range.mpr h) hC⟩

/-- Strict uniform distance bound from a uniform pointwise bound `≤ C < r` with `0 ≤ C`. -/
theorem dist_lt_of_le_of_lt {f g : LipschitzWithMap K α β} {C r : ℝ} (hC : 0 ≤ C) (hCr : C < r)
    (h : ∀ x : α, dist (f x) (g x) ≤ C) : dist f g < r :=
  ((dist_le_iff hC).mpr h).trans_lt hCr

end BoundedPseudoMetric

section BoundedMetric

variable {K : ℝ≥0} {α β : Type*} [PseudoMetricSpace α] [BoundedSpace α]

/-- Uniform supremum metric structure on `LipschitzWithMap K α β` when `β` is a metric space. -/
noncomputable instance instMetricSpace [MetricSpace β] :
    MetricSpace (LipschitzWithMap K α β) where
  eq_of_dist_eq_zero hfg := by
    ext x
    exact eq_of_dist_eq_zero (le_antisymm (hfg ▸ dist_apply_le_dist _ _ x) dist_nonneg)

/-- Translation by a constant preserves the uniform distance on `LipschitzWithMap K α β`. -/
@[simp]
theorem dist_addConst [SeminormedAddCommGroup β] (f g : LipschitzWithMap K α β) (c : β) :
    dist (f.addConst c) (g.addConst c) = dist f g := by
  simp only [dist_eq_sSup_range, addConst_apply, dist_add_right]

/-- Subtracting a constant preserves the uniform distance on `LipschitzWithMap K α β`. -/
@[simp]
theorem dist_subConst [SeminormedAddCommGroup β] (f g : LipschitzWithMap K α β) (c : β) :
    dist (f.subConst c) (g.subConst c) = dist f g := by
  simp only [dist_eq_sSup_range, subConst_apply, dist_sub_right]

/-- Diameter bound on a bounded domain: if a `K`-Lipschitz map `f : α → β` attains `0`, then
`‖f z‖ ≤ K * diam (univ : Set α)` for every `z : α`. -/
theorem norm_apply_le_mul_diam_of_zero_mem_range [SeminormedAddCommGroup β]
    (f : LipschitzWithMap K α β) (hf0 : (0 : β) ∈ range f) (z : α) :
    ‖f z‖ ≤ K * diam (univ : Set α) := by
  obtain ⟨z₀, hz₀⟩ := hf0
  calc ‖f z‖ = dist (f z) (f z₀) := by rw [hz₀, dist_zero_right]
    _ ≤ K * dist z z₀ := f.dist_le_mul z z₀
    _ ≤ K * diam (univ : Set α) :=
      mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem (Bornology.isBounded_univ.mpr inferInstance) (mem_univ z)
          (mem_univ z₀))
        (NNReal.coe_nonneg K)

end BoundedMetric

/-! ### Completeness and Compact-Domain Separability -/

section CompleteAndSeparable

variable {K : ℝ≥0} {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]

/-- Completeness of `LipschitzWithMap K α β` for bounded `α` and complete `β` (which also
automatically supplies `BaireSpace (LipschitzWithMap K α β)`). -/
instance instCompleteSpace [BoundedSpace α] [CompleteSpace β] :
    CompleteSpace (LipschitzWithMap K α β) :=
  complete_of_cauchySeq_tendsto fun u hu ↦ by
    rcases cauchySeq_iff_le_tendsto_0.1 hu with ⟨b, hb0, hb_bound, hb_lim⟩
    have h_bdd : ∀ x n m N, N ≤ n → N ≤ m → dist (u n x) (u m x) ≤ b N :=
      fun x n m N hn hm ↦ (dist_apply_le_dist (u n) (u m) x).trans (hb_bound n m N hn hm)
    have h_cau : ∀ x : α, CauchySeq fun n ↦ u n x :=
      fun x ↦ cauchySeq_iff_le_tendsto_0.2 ⟨b, hb0, h_bdd x, hb_lim⟩
    choose F hF using fun x ↦ cauchySeq_tendsto_of_complete (h_cau x)
    have hF_lip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun x y ↦
      le_of_tendsto' ((hF x).dist (hF y)) fun n ↦ (u n).dist_le_mul x y
    have huF : ∀ x N, dist (u N x) (F x) ≤ b N := fun x N ↦
      le_of_tendsto (tendsto_const_nhds.dist (hF x))
        (eventually_atTop.2 ⟨N, fun n hn ↦ h_bdd x N n N le_rfl hn⟩)
    refine ⟨⟨F, hF_lip⟩, tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (dist_le_iff (hb0 N)).2 fun x ↦ huF x N) hb_lim⟩

/-- On a compact domain `α`, the forgetful map `toContinuousMap : LipschitzWithMap K α β → C(α, β)`
is an isometry. -/
theorem isometry_toContinuousMap [CompactSpace α] :
    Isometry (toContinuousMap (K := K) (α := α) (β := β)) :=
  Isometry.of_dist_eq fun f g ↦ by
    rw [ContinuousMap.dist_eq_iSup, dist_eq_sSup_range]
    rfl

/-- Second-countability of `LipschitzWithMap K α β` for compact `α` and separable `β`. -/
instance instSecondCountableTopology [CompactSpace α] [SeparableSpace β] :
    SecondCountableTopology (LipschitzWithMap K α β) := by
  have : SecondCountableTopology β := UniformSpace.secondCountable_of_separable β
  exact (isometry_toContinuousMap (K := K) (α := α) (β := β)).isUniformInducing.isInducing
    |>.secondCountableTopology

/-- Separability of `LipschitzWithMap K α β` for compact `α` and separable `β`. -/
instance instSeparableSpace [CompactSpace α] [SeparableSpace β] :
    SeparableSpace (LipschitzWithMap K α β) :=
  inferInstance

end CompleteAndSeparable

/-! ### Unbounded-Domain Exhaustion Metric -/

section ExhaustionPseudoMetric

variable {K : ℝ≥0} {X Y : Type*} [PseudoMetricSpace X] [Zero X] [PseudoMetricSpace Y]
  {Q : Set X}

private noncomputable abbrev ballSup (f g : LipschitzWithMap K Q Y) (n : ℕ) : ℝ :=
  sSup ((fun z : Q ↦ dist (f z) (g z)) '' {z : Q | z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1)})

private lemma bddAbove_ball_dist (f g : LipschitzWithMap K Q Y) (n : ℕ) :
    BddAbove ((fun z : Q ↦ dist (f z) (g z)) ''
      {z : Q | z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1)}) := by
  by_cases hne : ({z : Q | z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1)}).Nonempty
  · obtain ⟨z₀, hz₀⟩ := hne
    refine ⟨dist (f z₀) (g z₀) + 2 * K * (2 * ((n : ℝ) + 1)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hdist : dist z z₀ ≤ 2 * ((n : ℝ) + 1) := by
      have h1 : dist z.1 (0 : X) ≤ (n : ℝ) + 1 := mem_closedBall.mp hz
      have h2 : dist (0 : X) z₀.1 ≤ (n : ℝ) + 1 := by rw [dist_comm]; exact mem_closedBall.mp hz₀
      exact (dist_triangle z.1 (0 : X) z₀.1).trans (by linarith)
    have hf : dist (f z) (f z₀) ≤ K * (2 * ((n : ℝ) + 1)) :=
      (f.dist_le_mul z z₀).trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K))
    have hg : dist (g z₀) (g z) ≤ K * (2 * ((n : ℝ) + 1)) := by
      rw [dist_comm]
      exact (g.dist_le_mul z z₀).trans (mul_le_mul_of_nonneg_left hdist (NNReal.coe_nonneg K))
    calc dist (f z) (g z)
        ≤ dist (f z) (f z₀) + dist (f z₀) (g z₀) + dist (g z₀) (g z) := dist_triangle4 _ _ _ _
      _ ≤ K * (2 * ((n : ℝ) + 1)) + dist (f z₀) (g z₀) + K * (2 * ((n : ℝ) + 1)) := by linarith
      _ = dist (f z₀) (g z₀) + 2 * K * (2 * ((n : ℝ) + 1)) := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, image_empty]
    exact bddAbove_empty

private lemma ballSup_nonneg (f g : LipschitzWithMap K Q Y) (n : ℕ) : 0 ≤ ballSup f g n :=
  Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg

private lemma summable_half_pow_succ : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) := by
  simpa [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_succ : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
  calc ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)
      = ∑' n : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by simp [pow_succ']
    _ = (1 / 2 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = (1 / 2 : ℝ) * 2 := by rw [tsum_geometric_two]
    _ = 1 := by norm_num

private lemma summable_exhaustion_term (f g : LipschitzWithMap K Q Y) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup f g n) :=
  Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (by positivity) (le_min zero_le_one (ballSup_nonneg f g n)))
    (fun n ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _))
    summable_half_pow_succ

/-- Exhaustion distance on `LipschitzWithMap K Q Y` for an arbitrary (possibly unbounded) subset
`Q ⊆ X`, defined by weighting truncated uniform distances over `Q ∩ closedBall 0 (n + 1)` by
`2⁻¹ ^ (n + 1)`. -/
noncomputable def exhaustionDist (f g : LipschitzWithMap K Q Y) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    min 1 (sSup ((fun z : Q ↦ dist (f z) (g z)) ''
      {z : Q | z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1)}))

theorem exhaustionDist_def (f g : LipschitzWithMap K Q Y) :
    exhaustionDist f g =
      ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
        min 1 (sSup ((fun z : Q ↦ dist (f z) (g z)) ''
          {z : Q | z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1)})) := rfl

private lemma exhaustionDist_eq_tsum_ballSup (f g : LipschitzWithMap K Q Y) :
    exhaustionDist f g = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup f g n) := rfl

/-- The exhaustion distance `exhaustionDist f g` is nonnegative. -/
theorem exhaustionDist_nonneg (f g : LipschitzWithMap K Q Y) : 0 ≤ exhaustionDist f g :=
  tsum_nonneg fun n ↦ mul_nonneg (by positivity) (le_min zero_le_one (ballSup_nonneg f g n))

/-- The exhaustion distance `exhaustionDist f g` is bounded above by `1`. -/
theorem exhaustionDist_le_one (f g : LipschitzWithMap K Q Y) : exhaustionDist f g ≤ 1 := by
  rw [← tsum_half_pow_succ]
  exact (summable_exhaustion_term f g).tsum_le_tsum
    (fun n ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) summable_half_pow_succ

/-- The exhaustion distance from a map to itself is `0`. -/
theorem exhaustionDist_self (f : LipschitzWithMap K Q Y) : exhaustionDist f f = 0 := by
  rw [exhaustionDist_eq_tsum_ballSup]
  convert tsum_zero with n
  have hs : ballSup f f n = 0 :=
    le_antisymm (Real.sSup_le (fun _ ⟨_, _, h⟩ ↦ h ▸ by simp) le_rfl) (ballSup_nonneg f f n)
  rw [hs, min_eq_right zero_le_one, mul_zero]

/-- The exhaustion distance is symmetric. -/
theorem exhaustionDist_comm (f g : LipschitzWithMap K Q Y) :
    exhaustionDist f g = exhaustionDist g f := by
  rw [exhaustionDist_def, exhaustionDist_def]
  congr 1; ext n; simp_rw [dist_comm (f _) (g _)]

private lemma min_one_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) :
    min 1 c ≤ min 1 a + min 1 b := by
  by_cases ha1 : 1 ≤ a
  · rw [min_eq_left ha1]
    exact (min_le_left 1 c).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  · by_cases hb1 : 1 ≤ b
    · rw [min_eq_left hb1]
      exact (min_le_left 1 c).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
    · rw [min_eq_right (le_of_not_ge ha1), min_eq_right (le_of_not_ge hb1)]
      exact (min_le_right 1 c).trans h

/-- The exhaustion distance satisfies the triangle inequality. -/
theorem exhaustionDist_triangle (f g h : LipschitzWithMap K Q Y) :
    exhaustionDist f h ≤ exhaustionDist f g + exhaustionDist g h := by
  rw [exhaustionDist_def, exhaustionDist_def, exhaustionDist_def,
    ← (summable_exhaustion_term f g).tsum_add (summable_exhaustion_term g h)]
  refine (summable_exhaustion_term f h).tsum_le_tsum (fun n ↦ ?_)
    ((summable_exhaustion_term f g).add (summable_exhaustion_term g h))
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine min_one_le_add (ballSup_nonneg f g n) (ballSup_nonneg g h n) ?_
  refine Real.sSup_le ?_ (add_nonneg (ballSup_nonneg f g n) (ballSup_nonneg g h n))
  rintro _ ⟨z, hz, rfl⟩
  exact (dist_triangle (f z) (g z) (h z)).trans <|
    add_le_add (le_csSup (bddAbove_ball_dist f g n) ⟨z, hz, rfl⟩)
      (le_csSup (bddAbove_ball_dist g h n) ⟨z, hz, rfl⟩)

private lemma ballSup_lt_of_exhaustionDist_lt {f g : LipschitzWithMap K Q Y} {n : ℕ} {ε : ℝ}
    (hε1 : ε ≤ 1) (h : exhaustionDist f g < (1 / 2 : ℝ) ^ (n + 1) * ε) :
    ballSup f g n < ε := by
  have hterm : (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup f g n) ≤ exhaustionDist f g :=
    (summable_exhaustion_term f g).le_tsum n fun m _ ↦
      mul_nonneg (by positivity) (le_min zero_le_one (ballSup_nonneg f g m))
  have hmin : min 1 (ballSup f g n) < ε :=
    lt_of_mul_lt_mul_left (hterm.trans_lt h) (by positivity)
  exact (min_lt_iff.mp hmin).resolve_left (not_lt_of_ge hε1)

end ExhaustionPseudoMetric

section ExhaustionMetricSpace

variable {K : ℝ≥0} {X Y : Type*} [PseudoMetricSpace X] [Zero X] [MetricSpace Y] {Q : Set X}

/-- Non-instance metric structure on `LipschitzWithMap K Q Y` induced by `exhaustionDist` for an
arbitrary (possibly unbounded) subset `Q ⊆ X` and metric space `Y`. -/
@[instance_reducible]
noncomputable def exhaustionMetricSpace : MetricSpace (LipschitzWithMap K Q Y) where
  dist := exhaustionDist
  dist_self := exhaustionDist_self
  dist_comm := exhaustionDist_comm
  dist_triangle := exhaustionDist_triangle
  eq_of_dist_eq_zero {f g} hfg := by
    ext z
    let n : ℕ := ⌈dist z.1 (0 : X)⌉₊
    have hz : z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1) :=
      mem_closedBall.mpr <| (Nat.le_ceil (dist z.1 (0 : X))).trans (by linarith)
    have hzero : ∀ ε > 0, dist (f z) (g z) < ε := fun ε hε ↦ by
      have hmin_le : min (1 / 2) ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hpos : 0 < (1 / 2 : ℝ) ^ (n + 1) * min (1 / 2) ε :=
        mul_pos (by positivity) (lt_min (by norm_num) hε)
      have hsup := ballSup_lt_of_exhaustionDist_lt hmin_le (hfg.symm ▸ hpos)
      exact ((le_csSup (bddAbove_ball_dist f g n) ⟨z, hz, rfl⟩).trans_lt hsup).trans_le
        (min_le_right _ _)
    exact eq_of_dist_eq_zero <| le_antisymm
      (le_of_forall_pos_le_add fun ε hε ↦ by simpa using (hzero ε hε).le) dist_nonneg

theorem exhaustionMetricSpace_dist (f g : LipschitzWithMap K Q Y) :
    @dist _ (exhaustionMetricSpace (K := K) (Q := Q) (Y := Y)).toDist f g = exhaustionDist f g :=
  rfl

/-- Completeness of `LipschitzWithMap K Q Y` under the unbounded-domain exhaustion metric
`exhaustionMetricSpace` whenever `Y` is a complete metric space. -/
theorem exhaustionCompleteSpace [CompleteSpace Y] :
    @CompleteSpace (LipschitzWithMap K Q Y)
      (exhaustionMetricSpace (K := K) (Q := Q) (Y := Y)).toUniformSpace := by
  let _ : MetricSpace (LipschitzWithMap K Q Y) := exhaustionMetricSpace
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_cau : ∀ z : Q, CauchySeq fun k ↦ u k z := fun z ↦ by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    let n : ℕ := ⌈dist z.1 (0 : X)⌉₊
    have hz : z.1 ∈ closedBall (0 : X) ((n : ℝ) + 1) :=
      mem_closedBall.mpr <| (Nat.le_ceil (dist z.1 (0 : X))).trans (by linarith)
    let η : ℝ := min (1 / 2) ε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (n + 1) * η)
      (mul_pos (by positivity) (lt_min (by norm_num) hε))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    have hsup := ballSup_lt_of_exhaustionDist_lt ((min_le_left _ _).trans (by norm_num))
      (hN i hi j hj)
    exact ((le_csSup (bddAbove_ball_dist (u i) (u j) n) ⟨z, hz, rfl⟩).trans_lt hsup).trans_le
      (min_le_right _ _)
  choose F hF using fun z ↦ cauchySeq_tendsto_of_complete (h_cau z)
  have hF_lip : LipschitzWith K F := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦
    le_of_tendsto' ((hF z₁).dist (hF z₂)) fun k ↦ (u k).dist_le_mul z₁ z₂
  let fLim : LipschitzWithMap K Q Y := ⟨F, hF_lip⟩
  refine ⟨fLim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨M, hM⟩ := ((tendsto_order.1 hpow_lim).2 (ε / 2) (half_pos hε)).exists
  let η : ℝ := min (1 / 2) (ε / 2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ (M + 1) * η)
    (mul_pos (by positivity) (lt_min (by norm_num) (half_pos hε)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpt : ∀ z : Q, z.1 ∈ closedBall (0 : X) ((M : ℝ) + 1) →
      dist (u k z) (fLim z) ≤ ε / 2 := fun z hz ↦ by
    refine le_of_tendsto (tendsto_const_nhds.dist (hF z)) (eventually_atTop.2 ⟨N, fun j hj ↦ ?_⟩)
    have hsup := ballSup_lt_of_exhaustionDist_lt ((min_le_left _ _).trans (by norm_num))
      (hN k hk j hj)
    exact ((le_csSup (bddAbove_ball_dist (u k) (u j) M) ⟨z, hz, rfl⟩).trans_lt hsup).le.trans
      (min_le_right _ _)
  have hsplit : exhaustionDist (u k) fLim =
      (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup (u k) fLim n)) +
      ∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1) * min 1 (ballSup (u k) fLim (M + m)) := by
    simpa [exhaustionDist_eq_tsum_ballSup, Nat.add_assoc, Nat.add_comm] using
      ((summable_exhaustion_term (u k) fLim).sum_add_tsum_nat_add M).symm
  have hhead :
      (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup (u k) fLim n)) ≤ ε / 2 := by
    calc ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * min 1 (ballSup (u k) fLim n)
        ≤ ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1) * (ε / 2) := by
          refine Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (min_le_right 1 _).trans (Real.sSup_le ?_ (half_pos hε).le)
          rintro _ ⟨z, hz, rfl⟩
          have hnM : (n : ℝ) + 1 ≤ (M : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt (Finset.mem_range.mp hn))
          exact hpt z (closedBall_subset_closedBall hnM hz)
      _ = (∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1)) * (ε / 2) := (Finset.sum_mul ..).symm
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (half_pos hε).le
          calc ∑ n ∈ Finset.range M, (1 / 2 : ℝ) ^ (n + 1)
              ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
                summable_half_pow_succ.sum_le_tsum (Finset.range M) fun _ _ ↦ by positivity
            _ = 1 := tsum_half_pow_succ
      _ = ε / 2 := one_mul _
  have htail_sum : Summable fun m : ℕ ↦ (1 / 2 : ℝ) ^ (M + m + 1) := by
    simpa [pow_add, mul_assoc] using summable_half_pow_succ.mul_left ((1 / 2 : ℝ) ^ M)
  have htail :
      (∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1) * min 1 (ballSup (u k) fLim (M + m))) < ε / 2 := by
    have hle : (∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1) * min 1 (ballSup (u k) fLim (M + m))) ≤
        ∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1) :=
      ((summable_exhaustion_term (u k) fLim).comp_injective (add_right_injective M)).tsum_le_tsum
        (fun m ↦ mul_le_of_le_one_right (by positivity) (min_le_left _ _)) htail_sum
    have htsum_eq : ∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1) = (1 / 2 : ℝ) ^ M := by
      calc ∑' m : ℕ, (1 / 2 : ℝ) ^ (M + m + 1)
          = ∑' m : ℕ, (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (m + 1) := by
            congr 1; ext m; rw [Nat.add_assoc, pow_add]
        _ = (1 / 2 : ℝ) ^ M * ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 1) := tsum_mul_left
        _ = (1 / 2 : ℝ) ^ M := by rw [tsum_half_pow_succ, mul_one]
    exact hle.trans_lt (htsum_eq.symm ▸ hM)
  change exhaustionDist (u k) fLim < ε
  linarith

end ExhaustionMetricSpace

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Concrete distance witness on `LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ`: the zero map and the
constant-`1` map lie at uniform distance `1`. -/
theorem dist_zero_const_one_Icc_zero_one :
    dist (0 : LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) (const 1 1) = 1 := by
  refine le_antisymm ((dist_le_iff zero_le_one).mpr fun _ ↦ by simp) ?_
  simpa using dist_apply_le_dist (0 : LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) (const 1 1)
    ⟨0, left_mem_Icc.mpr zero_le_one⟩

/-- Concrete nontriviality, completeness, Baire, and separability witnesses on
`LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ`. -/
theorem witnesses_Icc_zero_one :
    Nontrivial (LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) ∧
    CompleteSpace (LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) ∧
    BaireSpace (LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) ∧
    SeparableSpace (LipschitzWithMap 1 (Icc (0 : ℝ) 1) ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Concrete unbounded-domain exhaustion distance witness on `LipschitzWithMap 1 (univ : Set ℝ) ℝ`:
the zero map and the constant-`1` map lie at exhaustion distance `1`. -/
theorem exhaustionDist_zero_const_one_univ_real :
    exhaustionDist (0 : LipschitzWithMap 1 (univ : Set ℝ) ℝ) (const 1 1) = 1 := by
  calc exhaustionDist (0 : LipschitzWithMap 1 (univ : Set ℝ) ℝ) (const 1 1)
      = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) := by
        rw [exhaustionDist_eq_tsum_ballSup]
        congr 1; ext n
        have hs : ballSup (0 : LipschitzWithMap 1 (univ : Set ℝ) ℝ) (const 1 1) n = 1 := by
          refine le_antisymm (Real.sSup_le (fun _ ⟨_, _, h⟩ ↦ h ▸ by simp) zero_le_one) ?_
          refine le_csSup
            (bddAbove_ball_dist (0 : LipschitzWithMap 1 (univ : Set ℝ) ℝ) (const 1 1) n)
            ⟨⟨0, mem_univ 0⟩, ?_, by simp⟩
          simp only [mem_ofPred_eq, mem_closedBall, dist_self]
          positivity
        rw [hs, min_self, mul_one]
    _ = 1 := tsum_half_pow_succ

end Witnesses

end LipschitzWithMap

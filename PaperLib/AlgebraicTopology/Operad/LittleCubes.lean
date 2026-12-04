/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Operad.Basic
public import PaperLib.AlgebraicTopology.ConfigurationSpace.Unordered

/-!
# Boardman–Vogt Little `d`-Cubes Operads, Center Evaluation, and Stabilization

This module develops Boardman–Vogt's and May's topological symmetric operad of little `d`-cubes
$\mathscr{C}_d$ (`PaperLib.Topology.littleCubesOperad`) in coordinate-free form indexed by
arbitrary finite input sets `{I : Type} [Finite I]`, together with its $\Sigma$-freeness,
contractibility in unary arity, equivariant center-evaluation maps to open-cube and Euclidean
ordered configuration spaces, and dimensional stabilization operad morphisms
$\mathscr{C}_{d_1} \to \mathscr{C}_{d_2}$ for $d_1 \le d_2$. All constructions and results are
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Topology.LittleInterval`, `PaperLib.Topology.LittleInterval.id`,
  `PaperLib.Topology.LittleInterval.comp`, `PaperLib.Topology.LittleInterval.interiorSet`,
  `PaperLib.Topology.LittleInterval.center`: nondegenerate oriented affine subintervals
  $[a, b] \subseteq [0, 1]$ ($0 \le a < b \le 1$) with subspace topology, associative unital affine
  composition, open interior $(a, b)$, and midpoint in $(0, 1)$.
* `PaperLib.Topology.LittleCube`, `PaperLib.Topology.LittleCube.id`,
  `PaperLib.Topology.LittleCube.comp`, `PaperLib.Topology.LittleCube.interiorSet`,
  `PaperLib.Topology.LittleCube.centerOpenCube`, `PaperLib.Topology.LittleCube.centerEuclidean`,
  `PaperLib.Topology.LittleCube.stabilizeLe`: little `d`-cubes in $[0, 1]^d$, open interiors,
  open-cube and Euclidean centers, and coordinate-padding stabilization.
* `PaperLib.Topology.LittleCubesSpace`, `PaperLib.Topology.LittleCubesSpace.reindexHomeomorph`,
  `PaperLib.Topology.LittleCubesSpace.instMulActionPerm`,
  `PaperLib.Topology.LittleCubesSpace.unit`, `PaperLib.Topology.LittleCubesSpace.comp`,
  `PaperLib.Topology.LittleCubesSpace.evalOpenCubeCenter`,
  `PaperLib.Topology.LittleCubesSpace.evalCenter`,
  `PaperLib.Topology.LittleCubesSpace.stdGridConfig`,
  `PaperLib.Topology.LittleCubesSpace.stabilizeLe`: configuration spaces of pairwise
  interior-disjoint little `d`-cubes, equivariant center-evaluation maps into ordered configuration
  spaces, and uniform-grid configurations.
* `PaperLib.Topology.littleCubesSetOperad`, `PaperLib.Topology.littleCubesOperad`,
  `PaperLib.Topology.littleCubesStabilizeLe`, `PaperLib.Topology.littleCubesStabilize`:
  coordinate-free topological symmetric operad $\mathscr{C}_d$ and dimensional stabilization
  morphisms in `PaperLib.CategoryTheory.TopOperad.{0}`.

## Main results

* `PaperLib.Topology.LittleInterval.id_comp`, `PaperLib.Topology.LittleInterval.comp_id`,
  `PaperLib.Topology.LittleInterval.comp_assoc`,
  `PaperLib.Topology.LittleInterval.comp_interiorSet_subset`,
  `PaperLib.Topology.LittleInterval.disjoint_comp_interiorSet`: monoidal and interior-disjointness
  laws for affine substitution on little intervals.
* `PaperLib.Topology.LittleCube.nonempty_interiorSet`,
  `PaperLib.Topology.LittleCube.comp_interiorSet_subset`,
  `PaperLib.Topology.LittleCube.disjoint_comp_interiorSet`,
  `PaperLib.Topology.LittleCube.disjoint_stabilizeLe`: open-interior nonemptiness, substitution,
  and stabilization invariance for little `d`-cubes.
* `PaperLib.Topology.LittleCubesSpace.instIsCancelSMulPerm`,
  `PaperLib.Topology.LittleCubesSpace.instContractibleSpaceOfUnique`,
  `PaperLib.Topology.LittleCubesSpace.instNonemptyOfPos`,
  `PaperLib.Topology.LittleCubesSpace.instIsEmptyZeroOfNontrivial`,
  `PaperLib.Topology.LittleCubesSpace.evalOpenCubeCenter_smul`,
  `PaperLib.Topology.LittleCubesSpace.evalCenter_smul`: free symmetric group actions, unary
  contractibility, positive-dimensional nonemptiness vs. dimension-zero emptiness, and equivariance
  of center evaluation.
* `PaperLib.Topology.isFreeSymmetric_littleCubesOperad`,
  `PaperLib.Topology.littleCubesStabilizeLe_refl`,
  `PaperLib.Topology.littleCubesStabilizeLe_comp`: unconditional $\Sigma$-freeness of
  $\mathscr{C}_d$ and functoriality of dimensional stabilization.

## References

* J. M. Boardman and R. M. Vogt, *Homotopy Invariant Algebraic Structures on Topological Spaces*,
  Lecture Notes in Mathematics **347**, Springer-Verlag, Berlin–New York, 1973.
* J. P. May, *The Geometry of Iterated Loop Spaces*, Lecture Notes in Mathematics **271**,
  Springer-Verlag, Berlin–New York, 1972.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge: Cambridge University Press,
  Ch. 0 and Ch. 4, ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

operad, little cubes, configuration space, stabilization, Boardman-Vogt, May
-/

public section

open CategoryTheory ContinuousMap Topology PaperLib.CategoryTheory

namespace PaperLib.Topology

/-! ### 1. Affine Little Intervals in `[0, 1]` -/

/-- A nondegenerate oriented affine subinterval $[a, b] \subseteq [0, 1]$ with $0 \le a < b \le 1$,
representing a unary little `1`-cube embedding $t \mapsto a + (b - a) t$. -/
@[ext]
structure LittleInterval : Type where
  /-- Left endpoint $a \in [0, 1)$. -/
  lower : ℝ
  /-- Right endpoint $b \in (0, 1]$. -/
  upper : ℝ
  /-- Nonnegativity $0 \le a$. -/
  zero_le_lower : 0 ≤ lower
  /-- Strict orientation $a < b$. -/
  lower_lt_upper : lower < upper
  /-- Upper bound $b \le 1$. -/
  upper_le_one : upper ≤ 1

namespace LittleInterval

/-- Subspace topology on `LittleInterval` induced from its endpoint pair in `ℝ × ℝ`. -/
instance instTopologicalSpace : TopologicalSpace LittleInterval :=
  TopologicalSpace.induced (fun c ↦ (c.lower, c.upper)) inferInstance

/-- Endpoint embedding `LittleInterval → ℝ × ℝ` is a topological inducing map. -/
theorem isInducing_endpoints :
    IsInducing (fun c : LittleInterval ↦ (c.lower, c.upper)) := ⟨rfl⟩

/-- Endpoint embedding `LittleInterval → ℝ × ℝ` is a topological embedding. -/
theorem isEmbedding_endpoints :
    IsEmbedding (fun c : LittleInterval ↦ (c.lower, c.upper)) :=
  ⟨isInducing_endpoints,
    fun _ _ h ↦ LittleInterval.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2⟩

/-- `LittleInterval` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space : T2Space LittleInterval :=
  isEmbedding_endpoints.t2Space

/-- Continuity of the left endpoint `LittleInterval.lower`. -/
@[continuity, fun_prop]
theorem continuous_lower : Continuous lower :=
  continuous_fst.comp isInducing_endpoints.continuous

/-- Continuity of the right endpoint `LittleInterval.upper`. -/
@[continuity, fun_prop]
theorem continuous_upper : Continuous upper :=
  continuous_snd.comp isInducing_endpoints.continuous

/-- Continuity of a map into `LittleInterval` is equivalent to continuity of both endpoints. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → LittleInterval} :
    Continuous f ↔ Continuous (fun x ↦ (f x).lower) ∧ Continuous (fun x ↦ (f x).upper) := by
  rw [isInducing_endpoints.continuous_iff, continuous_prodMk]
  exact Iff.rfl

/-- Strict upper bound `c.lower < 1` on the left endpoint of a little interval. -/
theorem lower_lt_one (c : LittleInterval) : c.lower < 1 :=
  c.lower_lt_upper.trans_le c.upper_le_one

/-- Strict positivity `0 < c.upper` of the right endpoint of a little interval. -/
theorem zero_lt_upper (c : LittleInterval) : 0 < c.upper :=
  c.zero_le_lower.trans_lt c.lower_lt_upper

/-- Positive length `0 < c.upper - c.lower` of a little interval. -/
theorem length_pos (c : LittleInterval) : 0 < c.upper - c.lower :=
  sub_pos.mpr c.lower_lt_upper

/-- Length bound `c.upper - c.lower ≤ 1` for a little interval in `[0, 1]`. -/
theorem length_le_one (c : LittleInterval) : c.upper - c.lower ≤ 1 := by
  linarith [c.zero_le_lower, c.upper_le_one]

/-- Identity little interval $[0, 1]$. -/
@[expose] noncomputable def id : LittleInterval where
  lower := 0
  upper := 1
  zero_le_lower := le_rfl
  lower_lt_upper := zero_lt_one
  upper_le_one := le_rfl

/-- Left endpoint of `LittleInterval.id` is `0`. -/
@[simp, grind =] lemma id_lower : id.lower = 0 := rfl

/-- Right endpoint of `LittleInterval.id` is `1`. -/
@[simp, grind =] lemma id_upper : id.upper = 1 := rfl

noncomputable instance instInhabited : Inhabited LittleInterval := ⟨id⟩

/-- Affine operadic substitution `c₁.comp c₂` embedding `c₂` inside `c₁` via
$t \mapsto c_1.\mathrm{lower} + (c_1.\mathrm{upper} - c_1.\mathrm{lower})\, t$. -/
@[expose] noncomputable def comp (c₁ c₂ : LittleInterval) : LittleInterval where
  lower := c₁.lower + (c₁.upper - c₁.lower) * c₂.lower
  upper := c₁.lower + (c₁.upper - c₁.lower) * c₂.upper
  zero_le_lower := add_nonneg c₁.zero_le_lower (mul_nonneg c₁.length_pos.le c₂.zero_le_lower)
  lower_lt_upper := by
    have hlt := mul_lt_mul_of_pos_left c₂.lower_lt_upper c₁.length_pos
    linarith
  upper_le_one := by
    have hle := mul_le_mul_of_nonneg_left c₂.upper_le_one c₁.length_pos.le
    linarith [c₁.upper_le_one]

/-- Left endpoint of `c₁.comp c₂`. -/
@[simp, grind =] lemma comp_lower (c₁ c₂ : LittleInterval) :
    (c₁.comp c₂).lower = c₁.lower + (c₁.upper - c₁.lower) * c₂.lower := rfl

/-- Right endpoint of `c₁.comp c₂`. -/
@[simp, grind =] lemma comp_upper (c₁ c₂ : LittleInterval) :
    (c₁.comp c₂).upper = c₁.lower + (c₁.upper - c₁.lower) * c₂.upper := rfl

/-- Joint continuity of `LittleInterval.comp`. -/
@[continuity, fun_prop]
theorem continuous_comp : Continuous (fun p : LittleInterval × LittleInterval ↦ p.1.comp p.2) :=
  continuous_iff.mpr
    ⟨by simp only [comp_lower]; fun_prop, by simp only [comp_upper]; fun_prop⟩

/-- Left unitality `id.comp c = c` of `LittleInterval.comp`. -/
@[simp, grind =] theorem id_comp (c : LittleInterval) : id.comp c = c := by
  ext <;> simp

/-- Right unitality `c.comp id = c` of `LittleInterval.comp`. -/
@[simp, grind =] theorem comp_id (c : LittleInterval) : c.comp id = c := by
  ext <;> simp

/-- Associativity `(c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃)` of `LittleInterval.comp`. -/
theorem comp_assoc (c₁ c₂ c₃ : LittleInterval) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  ext <;> simp <;> ring

/-- Open interior `(c.lower, c.upper) ⊆ ℝ` of a little interval. -/
@[expose] def interiorSet (c : LittleInterval) : Set ℝ :=
  Set.Ioo c.lower c.upper

/-- Characterization of `LittleInterval.interiorSet` as `Set.Ioo c.lower c.upper`. -/
lemma interiorSet_def (c : LittleInterval) :
    c.interiorSet = Set.Ioo c.lower c.upper := rfl

/-- Membership in `c.interiorSet` means `c.lower < t ∧ t < c.upper`. -/
@[grind =] lemma mem_interiorSet_iff (c : LittleInterval) (t : ℝ) :
    t ∈ c.interiorSet ↔ c.lower < t ∧ t < c.upper := Iff.rfl

/-- The interior `c.interiorSet` of a little interval is open in `ℝ`. -/
@[simp] theorem isOpen_interiorSet (c : LittleInterval) : IsOpen c.interiorSet :=
  isOpen_Ioo

/-- Midpoint `(c.lower + c.upper) / 2` of a little interval as an element of `OpenUnitInterval`. -/
@[expose] noncomputable def center (c : LittleInterval) : OpenUnitInterval :=
  ⟨(c.lower + c.upper) / 2,
    by linarith [c.zero_le_lower, c.lower_lt_upper],
    by linarith [c.lower_lt_upper, c.upper_le_one]⟩

/-- Real coordinate of `c.center` is `(c.lower + c.upper) / 2`. -/
@[simp, grind =] lemma center_coe (c : LittleInterval) :
    (c.center : ℝ) = (c.lower + c.upper) / 2 := rfl

/-- Continuity of `LittleInterval.center : LittleInterval → OpenUnitInterval`. -/
@[continuity, fun_prop]
theorem continuous_center : Continuous center :=
  Continuous.subtype_mk ((continuous_lower.add continuous_upper).div_const 2) _

/-- The midpoint `c.center` lies in the open interior `c.interiorSet`. -/
theorem center_mem_interiorSet (c : LittleInterval) : (c.center : ℝ) ∈ c.interiorSet :=
  ⟨by rw [center_coe]; linarith [c.lower_lt_upper],
   by rw [center_coe]; linarith [c.lower_lt_upper]⟩

/-- Open interior inclusion `(c₁.comp c₂).interiorSet ⊆ c₁.interiorSet`. -/
theorem comp_interiorSet_subset (c₁ c₂ : LittleInterval) :
    (c₁.comp c₂).interiorSet ⊆ c₁.interiorSet := by
  intro t ht
  rw [mem_interiorSet_iff] at ht ⊢
  have hlen := c₁.length_pos
  have hlo : c₁.lower ≤ (c₁.comp c₂).lower := by
    simp only [comp_lower]
    linarith [mul_nonneg hlen.le c₂.zero_le_lower]
  have hhi : (c₁.comp c₂).upper ≤ c₁.upper := by
    simp only [comp_upper]
    nlinarith [c₂.upper_le_one]
  exact ⟨lt_of_le_of_lt hlo ht.1, lt_of_lt_of_le ht.2 hhi⟩

/-- Inverse affine rescaling sends points of `(c₁.comp c₂).interiorSet` into `c₂.interiorSet`. -/
private lemma mem_interiorSet_div_of_mem_comp {c₁ c₂ : LittleInterval} {y : ℝ}
    (hy : y ∈ (c₁.comp c₂).interiorSet) :
    (y - c₁.lower) / (c₁.upper - c₁.lower) ∈ c₂.interiorSet := by
  rw [mem_interiorSet_iff] at hy ⊢
  simp only [comp_lower, comp_upper] at hy
  exact ⟨(lt_div_iff₀ c₁.length_pos).mpr (by linarith),
    (div_lt_iff₀ c₁.length_pos).mpr (by linarith)⟩

/-- Affine substitution into `c₁` preserves disjointness of open interiors. -/
theorem disjoint_comp_interiorSet (c₁ : LittleInterval) {c₂ c₂' : LittleInterval}
    (hd : Disjoint c₂.interiorSet c₂'.interiorSet) :
    Disjoint (c₁.comp c₂).interiorSet (c₁.comp c₂').interiorSet := by
  rw [Set.disjoint_left] at hd ⊢
  intro y hy₁ hy₂
  exact hd (mem_interiorSet_div_of_mem_comp hy₁) (mem_interiorSet_div_of_mem_comp hy₂)

end LittleInterval

/-! ### 2. Little `d`-Cubes in `[0, 1]^d` -/

/-- A little `d`-cube in `[0, 1]^d`, represented as a `d`-tuple of `LittleInterval`s. -/
abbrev LittleCube (d : ℕ) : Type :=
  Fin d → LittleInterval

namespace LittleCube

/-- The identity little `d`-cube $[0, 1]^d$. -/
@[expose] noncomputable def id (d : ℕ) : LittleCube d :=
  fun _ ↦ LittleInterval.id

/-- Coordinate evaluation of `LittleCube.id`. -/
@[simp, grind =] lemma id_apply (d : ℕ) (k : Fin d) : id d k = LittleInterval.id := rfl

/-- Coordinatewise affine substitution `c₁.comp c₂` of little `d`-cubes. -/
@[expose] noncomputable def comp {d : ℕ} (c₁ c₂ : LittleCube d) : LittleCube d :=
  fun k ↦ (c₁ k).comp (c₂ k)

/-- Coordinate evaluation of `LittleCube.comp`. -/
@[simp, grind =] lemma comp_apply {d : ℕ} (c₁ c₂ : LittleCube d) (k : Fin d) :
    comp c₁ c₂ k = (c₁ k).comp (c₂ k) := rfl

/-- Joint continuity of `LittleCube.comp`. -/
@[continuity, fun_prop]
theorem continuous_comp (d : ℕ) :
    Continuous (fun p : LittleCube d × LittleCube d ↦ comp p.1 p.2) :=
  continuous_pi fun k ↦
    (LittleInterval.continuous_comp.comp
      (((continuous_apply k).comp continuous_fst).prodMk
        ((continuous_apply k).comp continuous_snd))).congr fun _ ↦ rfl

/-- Left unitality `comp (id d) c = c` for little `d`-cubes. -/
@[simp, grind =] theorem id_comp {d : ℕ} (c : LittleCube d) : comp (id d) c = c :=
  funext fun k ↦ LittleInterval.id_comp (c k)

/-- Right unitality `comp c (id d) = c` for little `d`-cubes. -/
@[simp, grind =] theorem comp_id {d : ℕ} (c : LittleCube d) : comp c (id d) = c :=
  funext fun k ↦ LittleInterval.comp_id (c k)

/-- Associativity of coordinatewise affine substitution of little `d`-cubes. -/
theorem comp_assoc {d : ℕ} (c₁ c₂ c₃ : LittleCube d) :
    comp (comp c₁ c₂) c₃ = comp c₁ (comp c₂ c₃) :=
  funext fun k ↦ LittleInterval.comp_assoc (c₁ k) (c₂ k) (c₃ k)

/-- Open interior $\prod_{k=0}^{d-1} (a_k, b_k) \subseteq \mathbb{R}^d$ of a little `d`-cube. -/
@[expose] def interiorSet {d : ℕ} (c : LittleCube d) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦ (c k).interiorSet

/-- Characterization of `LittleCube.interiorSet` as a product box `Set.pi Set.univ`. -/
lemma interiorSet_def {d : ℕ} (c : LittleCube d) :
    c.interiorSet = Set.pi Set.univ fun k ↦ (c k).interiorSet := rfl

/-- Membership in `LittleCube.interiorSet` is coordinatewise membership in open intervals. -/
@[grind =] lemma mem_interiorSet_iff {d : ℕ} (c : LittleCube d) (x : Fin d → ℝ) :
    x ∈ c.interiorSet ↔ ∀ k : Fin d, x k ∈ (c k).interiorSet := by
  simp [interiorSet]

/-- The open interior `c.interiorSet` of a little `d`-cube is open in `Fin d → ℝ`. -/
@[simp] theorem isOpen_interiorSet {d : ℕ} (c : LittleCube d) : IsOpen c.interiorSet :=
  isOpen_set_pi Set.finite_univ fun k _ ↦ (c k).isOpen_interiorSet

/-- Center of a little `d`-cube in the open unit cube `(0, 1)^d`. -/
@[expose] noncomputable def centerOpenCube {d : ℕ} (c : LittleCube d) : Fin d → OpenUnitInterval :=
  fun k ↦ (c k).center

/-- Coordinate evaluation of `LittleCube.centerOpenCube`. -/
@[simp, grind =] lemma centerOpenCube_apply {d : ℕ} (c : LittleCube d) (k : Fin d) :
    c.centerOpenCube k = (c k).center := rfl

/-- Continuity of `LittleCube.centerOpenCube`. -/
@[continuity, fun_prop]
theorem continuous_centerOpenCube (d : ℕ) :
    Continuous (centerOpenCube (d := d)) :=
  continuous_pi fun k ↦ LittleInterval.continuous_center.comp (continuous_apply k)

/-- Center of a little `d`-cube in `EuclideanSpace ℝ (Fin d)` with coordinates
`((c k).lower + (c k).upper) / 2`. -/
@[expose] noncomputable def centerEuclidean {d : ℕ} (c : LittleCube d) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ ((c k).center : ℝ)

/-- Coordinate evaluation of `LittleCube.centerEuclidean`. -/
@[simp, grind =] lemma centerEuclidean_apply {d : ℕ} (c : LittleCube d) (k : Fin d) :
    c.centerEuclidean k = ((c k).lower + (c k).upper) / 2 := rfl

/-- Continuity of `LittleCube.centerEuclidean`. -/
@[continuity, fun_prop]
theorem continuous_centerEuclidean (d : ℕ) :
    Continuous (centerEuclidean (d := d)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp <|
    continuous_pi fun k ↦
      continuous_subtype_val.comp (LittleInterval.continuous_center.comp (continuous_apply k))

/-- The underlying coordinate vector of `c.centerEuclidean` lies in `c.interiorSet`. -/
theorem ofLp_centerEuclidean_mem_interiorSet {d : ℕ} (c : LittleCube d) :
    WithLp.ofLp c.centerEuclidean ∈ c.interiorSet :=
  (mem_interiorSet_iff c _).mpr fun k ↦ (c k).center_mem_interiorSet

/-- Every little `d`-cube (including `d = 0`) has nonempty open interior. -/
theorem nonempty_interiorSet {d : ℕ} (c : LittleCube d) : c.interiorSet.Nonempty :=
  ⟨WithLp.ofLp c.centerEuclidean, ofLp_centerEuclidean_mem_interiorSet c⟩

/-- Open interior monotonicity `(comp c₁ c₂).interiorSet ⊆ c₁.interiorSet`. -/
theorem comp_interiorSet_subset {d : ℕ} (c₁ c₂ : LittleCube d) :
    (comp c₁ c₂).interiorSet ⊆ c₁.interiorSet := fun x hx ↦
  (mem_interiorSet_iff c₁ x).mpr fun k ↦
    (c₁ k).comp_interiorSet_subset (c₂ k) ((mem_interiorSet_iff _ x).mp hx k)

/-- Coordinatewise inverse affine rescaling sends `(comp c₁ c₂).interiorSet` into
`c₂.interiorSet`. -/
private lemma mem_interiorSet_pullback_of_mem_comp {d : ℕ} {c₁ c₂ : LittleCube d}
    {y : Fin d → ℝ} (hy : y ∈ (comp c₁ c₂).interiorSet) :
    (fun k ↦ (y k - (c₁ k).lower) / ((c₁ k).upper - (c₁ k).lower)) ∈ c₂.interiorSet :=
  (mem_interiorSet_iff c₂ _).mpr fun k ↦
    LittleInterval.mem_interiorSet_div_of_mem_comp ((mem_interiorSet_iff _ y).mp hy k)

/-- Coordinatewise substitution inside `c₁` preserves disjointness of open interiors. -/
theorem disjoint_comp_interiorSet {d : ℕ} (c₁ : LittleCube d) {c₂ c₂' : LittleCube d}
    (hd : Disjoint c₂.interiorSet c₂'.interiorSet) :
    Disjoint (comp c₁ c₂).interiorSet (comp c₁ c₂').interiorSet := by
  rw [Set.disjoint_left] at hd ⊢
  intro y hy₁ hy₂
  exact hd (mem_interiorSet_pullback_of_mem_comp hy₁) (mem_interiorSet_pullback_of_mem_comp hy₂)

/-- Dimensional stabilization of a little `d₁`-cube to a little `d₂`-cube (`d₁ ≤ d₂`) by
padding coordinates `k ≥ d₁` with the unit interval `[0, 1]`. -/
@[expose] noncomputable def stabilizeLe {d₁ d₂ : ℕ} (_h : d₁ ≤ d₂) (c : LittleCube d₁) :
    LittleCube d₂ :=
  fun k ↦ if hk : (k : ℕ) < d₁ then c ⟨k, hk⟩ else LittleInterval.id

/-- Coordinate evaluation of `LittleCube.stabilizeLe`. -/
@[simp, grind =] lemma stabilizeLe_apply {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (c : LittleCube d₁)
    (k : Fin d₂) :
    stabilizeLe h c k = if hk : (k : ℕ) < d₁ then c ⟨k, hk⟩ else LittleInterval.id := rfl

/-- Continuity of `LittleCube.stabilizeLe`. -/
@[continuity, fun_prop]
theorem continuous_stabilizeLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    Continuous (stabilizeLe h) :=
  continuous_pi fun k ↦ by
    by_cases hk : (k : ℕ) < d₁
    · simpa only [stabilizeLe_apply, hk, ↓reduceDIte] using continuous_apply (⟨k, hk⟩ : Fin d₁)
    · simpa only [stabilizeLe_apply, hk, ↓reduceDIte] using continuous_const

/-- Stabilization preserves the identity little `d`-cube. -/
@[simp, grind =] theorem stabilizeLe_id {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stabilizeLe h (id d₁) = id d₂ := by
  funext k
  simp [stabilizeLe_apply]

/-- Stabilization respects affine substitution of little cubes. -/
theorem stabilizeLe_comp_cube {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (c₁ c₂ : LittleCube d₁) :
    stabilizeLe h (comp c₁ c₂) = comp (stabilizeLe h c₁) (stabilizeLe h c₂) := by
  funext k
  simp only [stabilizeLe_apply, comp_apply]
  split_ifs <;> simp

/-- Projecting an interior point of `stabilizeLe h c` onto the first `d₁` coordinates lands in
`c.interiorSet`. -/
private lemma mem_interiorSet_castLE_of_mem_stabilizeLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    {c : LittleCube d₁} {y : Fin d₂ → ℝ} (hy : y ∈ (stabilizeLe h c).interiorSet) :
    (fun j : Fin d₁ ↦ y (Fin.castLE h j)) ∈ c.interiorSet :=
  (mem_interiorSet_iff c _).mpr fun j ↦ by
    simpa [stabilizeLe_apply, j.is_lt] using (mem_interiorSet_iff _ y).mp hy (Fin.castLE h j)

/-- Stabilization preserves disjointness of open interiors. -/
theorem disjoint_stabilizeLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {c₁ c₂ : LittleCube d₁}
    (hd : Disjoint c₁.interiorSet c₂.interiorSet) :
    Disjoint (stabilizeLe h c₁).interiorSet (stabilizeLe h c₂).interiorSet := by
  rw [Set.disjoint_left] at hd ⊢
  intro y hy₁ hy₂
  exact hd (mem_interiorSet_castLE_of_mem_stabilizeLe h hy₁)
    (mem_interiorSet_castLE_of_mem_stabilizeLe h hy₂)

end LittleCube

/-! ### 3. Configuration Spaces of Pairwise Interior-Disjoint Little `d`-Cubes -/

/-- Coordinate-free configuration space $\mathscr{C}_d(I)$ of `I`-indexed pairwise
interior-disjoint little `d`-cubes in `[0, 1]^d`. -/
structure LittleCubesSpace (d : ℕ) (I : Type*) : Type _ where
  /-- The underlying `I`-tuple of little `d`-cubes. -/
  toFun : I → LittleCube d
  /-- Pairwise disjointness of open cube interiors for distinct indices. -/
  pairwise_disjoint' : Pairwise fun i j ↦ Disjoint (toFun i).interiorSet (toFun j).interiorSet

namespace LittleCubesSpace

section Basic

variable {d : ℕ} {I I' : Type*}

instance instFunLike : FunLike (LittleCubesSpace d I) I (LittleCube d) :=
  ⟨toFun, fun p q h ↦ by cases p; cases q; congr⟩

/-- Extensionality for configurations of little `d`-cubes. -/
@[ext]
theorem ext {p q : LittleCubesSpace d I} (h : ∀ i, p i = q i) : p = q :=
  DFunLike.ext p q h

/-- Evaluation of a constructed `LittleCubesSpace` at index `i`. -/
@[simp, grind =] lemma mk_apply (f : I → LittleCube d)
    (hf : Pairwise fun i j ↦ Disjoint (f i).interiorSet (f j).interiorSet) (i : I) :
    (⟨f, hf⟩ : LittleCubesSpace d I) i = f i := rfl

/-- Pairwise disjointness of open interiors of cubes in a configuration. -/
theorem pairwise_disjoint (p : LittleCubesSpace d I) :
    Pairwise fun i j ↦ Disjoint (p i).interiorSet (p j).interiorSet :=
  p.pairwise_disjoint'

/-- Disjointness of open interiors for distinct indices `i ≠ j`. -/
theorem disjoint_of_ne (p : LittleCubesSpace d I) {i j : I} (h : i ≠ j) :
    Disjoint (p i).interiorSet (p j).interiorSet :=
  p.pairwise_disjoint h

/-- Every configuration of little `d`-cubes is an injective map `I → LittleCube d`. -/
theorem injective (p : LittleCubesSpace d I) : Function.Injective p := by
  intro i j hij
  by_contra hne
  obtain ⟨x, hx⟩ := (p i).nonempty_interiorSet
  exact Set.disjoint_left.mp (p.disjoint_of_ne hne) hx (hij ▸ hx)

/-- Subspace topology on `LittleCubesSpace d I` induced from `I → LittleCube d`. -/
instance instTopologicalSpace : TopologicalSpace (LittleCubesSpace d I) :=
  TopologicalSpace.induced (⇑·) inferInstance

/-- Coercion `LittleCubesSpace d I → (I → LittleCube d)` is a topological inducing map. -/
theorem isInducing_coe : IsInducing (fun p : LittleCubesSpace d I ↦ (p : I → LittleCube d)) :=
  ⟨rfl⟩

/-- Coercion `LittleCubesSpace d I → (I → LittleCube d)` is a topological embedding. -/
theorem isEmbedding_coe : IsEmbedding (fun p : LittleCubesSpace d I ↦ (p : I → LittleCube d)) :=
  ⟨isInducing_coe, DFunLike.coe_injective⟩

/-- `LittleCubesSpace d I` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space : T2Space (LittleCubesSpace d I) :=
  isEmbedding_coe.t2Space

/-- Continuity of the coercion `LittleCubesSpace d I → (I → LittleCube d)`. -/
@[continuity, fun_prop]
theorem continuous_coe : Continuous (fun p : LittleCubesSpace d I ↦ (p : I → LittleCube d)) :=
  isInducing_coe.continuous

/-- Continuity of coordinate evaluation `p ↦ p i` on `LittleCubesSpace d I`. -/
@[continuity, fun_prop]
theorem continuous_eval (i : I) : Continuous (fun p : LittleCubesSpace d I ↦ p i) :=
  (continuous_apply i).comp continuous_coe

/-- Continuity of a map into `LittleCubesSpace d I` in terms of endpoint coordinates. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → LittleCubesSpace d I} :
    Continuous f ↔ ∀ i (k : Fin d),
      Continuous (fun z ↦ (f z i k).lower) ∧ Continuous (fun z ↦ (f z i k).upper) := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [continuous_pi_iff]
  exact forall_congr' fun k ↦ LittleInterval.continuous_iff

/-- Contravariant reindexing along a bijection `e : I' ≃ I`. -/
@[expose] def reindex (e : I' ≃ I) (p : LittleCubesSpace d I) : LittleCubesSpace d I' :=
  ⟨p ∘ e, fun _ _ hne ↦ p.disjoint_of_ne (e.injective.ne hne)⟩

/-- Evaluation of a reindexed configuration at `i' : I'`. -/
@[simp, grind =] lemma reindex_apply (e : I' ≃ I) (p : LittleCubesSpace d I) (i' : I') :
    p.reindex e i' = p (e i') := rfl

/-- Reindexing along `Equiv.refl I` is the identity. -/
@[simp, grind =] theorem reindex_refl (p : LittleCubesSpace d I) :
    p.reindex (Equiv.refl I) = p :=
  ext fun _ ↦ rfl

/-- Contravariant composition law for `LittleCubesSpace.reindex`. -/
theorem reindex_trans {I₁ I₂ I₃ : Type*} (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃)
    (p : LittleCubesSpace d I₃) :
    p.reindex (e₁.trans e₂) = (p.reindex e₂).reindex e₁ :=
  ext fun _ ↦ rfl

/-- Reindexing along `e` followed by `e.symm` recovers the original configuration. -/
@[simp, grind =] theorem reindex_symm_reindex (e : I' ≃ I) (p : LittleCubesSpace d I) :
    (p.reindex e).reindex e.symm = p :=
  ext fun i ↦ congrArg p (e.apply_symm_apply i)

/-- Reindexing along `e : I' ≃ I` as a homeomorphism between `LittleCubesSpace`s. -/
@[expose] def reindexHomeomorph (e : I' ≃ I) : LittleCubesSpace d I ≃ₜ LittleCubesSpace d I' where
  toEquiv := ⟨reindex e, reindex e.symm, reindex_symm_reindex e, reindex_symm_reindex e.symm⟩
  continuous_toFun := isInducing_coe.continuous_iff.mpr <|
    continuous_pi fun i' ↦ continuous_eval (e i')
  continuous_invFun := isInducing_coe.continuous_iff.mpr <|
    continuous_pi fun i ↦ continuous_eval (e.symm i)

/-- Forward action of `LittleCubesSpace.reindexHomeomorph`. -/
@[simp, grind =] lemma reindexHomeomorph_apply (e : I' ≃ I) (p : LittleCubesSpace d I) :
    reindexHomeomorph e p = p.reindex e := rfl

/-- Inverse of `LittleCubesSpace.reindexHomeomorph e` is `reindexHomeomorph e.symm`. -/
@[simp, grind =] lemma reindexHomeomorph_symm (e : I' ≃ I) :
    (reindexHomeomorph (d := d) e).symm = reindexHomeomorph e.symm := rfl

/-- Freeness of contravariant permutation reindexing: `p.reindex σ = p ↔ σ = 1`. -/
@[simp] theorem reindex_eq_self_iff (σ : Equiv.Perm I) (p : LittleCubesSpace d I) :
    p.reindex σ = p ↔ σ = 1 :=
  ⟨fun h ↦ Equiv.Perm.ext fun i ↦ p.injective (by simpa using DFunLike.congr_fun h i),
    fun h ↦ h ▸ p.reindex_refl⟩

/-- Left action of `Equiv.Perm I` on `LittleCubesSpace d I` by `(σ • p) i = p (σ⁻¹ i)`. -/
instance instSMulPerm : SMul (Equiv.Perm I) (LittleCubesSpace d I) :=
  ⟨fun σ p ↦ p.reindex σ⁻¹⟩

/-- Relation between left `Equiv.Perm I`-action and contravariant reindexing. -/
lemma perm_smul_def (σ : Equiv.Perm I) (p : LittleCubesSpace d I) :
    σ • p = p.reindex σ⁻¹ := rfl

/-- Evaluation of `σ • p` at index `i`. -/
@[simp, grind =] lemma perm_smul_apply (σ : Equiv.Perm I) (p : LittleCubesSpace d I) (i : I) :
    (σ • p) i = p (σ⁻¹ i) := rfl

/-- Multiplicative left `Equiv.Perm I`-action on `LittleCubesSpace d I`. -/
instance instMulActionPerm : MulAction (Equiv.Perm I) (LittleCubesSpace d I) where
  one_smul p := by rw [perm_smul_def, inv_one]; exact p.reindex_refl
  mul_smul σ τ p := ext fun i ↦ by simp [mul_inv_rev]

/-- Continuity of the left `Equiv.Perm I`-action on `LittleCubesSpace d I`. -/
instance instContinuousConstSMulPerm : ContinuousConstSMul (Equiv.Perm I) (LittleCubesSpace d I) :=
  ⟨fun σ ↦ (reindexHomeomorph σ⁻¹).continuous⟩

/-- Freeness of the left `Equiv.Perm I`-action: `σ • p = p ↔ σ = 1`. -/
@[simp] theorem perm_smul_eq_self_iff (σ : Equiv.Perm I) (p : LittleCubesSpace d I) :
    σ • p = p ↔ σ = 1 := by
  rw [perm_smul_def, reindex_eq_self_iff, inv_eq_one]

/-- The left `Equiv.Perm I`-action on `LittleCubesSpace d I` is free (`IsCancelSMul`). -/
instance instIsCancelSMulPerm : IsCancelSMul (Equiv.Perm I) (LittleCubesSpace d I) where
  right_cancel' σ τ p h := inv_injective <| by
    ext i
    exact p.injective (by simpa only [perm_smul_apply] using DFunLike.congr_fun h i)

/-- On an empty index type `I`, `LittleCubesSpace d I` is a unique singleton. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (LittleCubesSpace d I) :=
  ⟨⟨⟨isEmptyElim, fun i ↦ isEmptyElim i⟩⟩, fun _ ↦ ext fun i ↦ isEmptyElim i⟩

/-- In dimension `d = 0`, no nontrivial configuration of interior-disjoint little `0`-cubes exists
because `[0, 1]^0` is a single point. -/
instance instIsEmptyZeroOfNontrivial [Nontrivial I] : IsEmpty (LittleCubesSpace 0 I) :=
  ⟨fun p ↦ by
    obtain ⟨i, j, hij⟩ := exists_pair_ne I
    have hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ (p i).interiorSet :=
      (LittleCube.mem_interiorSet_iff _ _).mpr fun k ↦ k.elim0
    have hmem' : (Fin.elim0 : Fin 0 → ℝ) ∈ (p j).interiorSet :=
      (LittleCube.mem_interiorSet_iff _ _).mpr fun k ↦ k.elim0
    exact Set.disjoint_left.mp (p.disjoint_of_ne hij) hmem hmem'⟩

/-- Unary operation `unit` in `LittleCubesSpace d PUnit` sending `PUnit.unit` to `[0, 1]^d`. -/
@[expose] noncomputable def unit (d : ℕ) : LittleCubesSpace d PUnit :=
  ⟨fun _ ↦ LittleCube.id d, fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _))⟩

/-- Evaluation of `LittleCubesSpace.unit d`. -/
@[simp, grind =] lemma unit_apply (d : ℕ) (u : PUnit) : unit d u = LittleCube.id d := rfl

/-- Simultaneous operadic substitution of little `d`-cube configurations. -/
@[expose] noncomputable def comp {J : I → Type*} (θ : LittleCubesSpace d I)
    (φ : ∀ i, LittleCubesSpace d (J i)) : LittleCubesSpace d (Σ i, J i) where
  toFun p := LittleCube.comp (θ p.1) (φ p.1 p.2)
  pairwise_disjoint' := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne ↦ by
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h ↦ hne (congrArg (Sigma.mk i₁) h)
      exact LittleCube.disjoint_comp_interiorSet (θ i₁) ((φ i₁).disjoint_of_ne hj)
    · exact Disjoint.mono (LittleCube.comp_interiorSet_subset (θ i₁) (φ i₁ j₁))
        (LittleCube.comp_interiorSet_subset (θ i₂) (φ i₂ j₂)) (θ.disjoint_of_ne hi)

/-- Coordinate evaluation of simultaneous operadic substitution on `LittleCubesSpace`. -/
@[simp, grind =] lemma comp_apply {J : I → Type*} (θ : LittleCubesSpace d I)
    (φ : ∀ i, LittleCubesSpace d (J i)) (p : Σ i, J i) :
    comp θ φ p = LittleCube.comp (θ p.1) (φ p.1 p.2) := rfl

/-- Joint continuity of simultaneous operadic substitution on `LittleCubesSpace`. -/
@[continuity, fun_prop]
theorem continuous_comp {J : I → Type*} :
    Continuous (fun p : LittleCubesSpace d I × (∀ i, LittleCubesSpace d (J i)) ↦ comp p.1 p.2) := by
  refine isInducing_coe.continuous_iff.mpr (continuous_pi fun ⟨i, j⟩ ↦ ?_)
  exact (LittleCube.continuous_comp d).comp
    (((continuous_eval i).comp continuous_fst).prodMk
      ((continuous_eval j).comp ((continuous_apply i).comp continuous_snd)))

end Basic

section UnaryContractibility

/-- On any singleton index type `I` (`[Unique I]`), `LittleCubesSpace d I` is homeomorphic to
`LittleCube d`. -/
@[expose] def uniqueHomeomorph (d : ℕ) (I : Type*) [Unique I] :
    LittleCubesSpace d I ≃ₜ LittleCube d where
  toFun p := p default
  invFun c := ⟨fun _ ↦ c, fun i j hne ↦ False.elim (hne (Subsingleton.elim i j))⟩
  left_inv p := ext fun i ↦ congrArg p (Subsingleton.elim default i)
  right_inv _ := rfl
  continuous_toFun := continuous_eval default
  continuous_invFun := isInducing_coe.continuous_iff.mpr (continuous_pi fun _ ↦ continuous_id)

/-- Forward evaluation of `LittleCubesSpace.uniqueHomeomorph`. -/
@[simp, grind =] lemma uniqueHomeomorph_apply (d : ℕ) {I : Type*} [Unique I]
    (p : LittleCubesSpace d I) : uniqueHomeomorph d I p = p default := rfl

/-- Inverse evaluation of `LittleCubesSpace.uniqueHomeomorph`. -/
@[simp, grind =] lemma uniqueHomeomorph_symm_apply (d : ℕ) {I : Type*} [Unique I]
    (c : LittleCube d) (i : I) : (uniqueHomeomorph d I).symm c i = c := rfl

/-- Convex straight-line interpolation `(1 - t) * c + t * [0, 1]` on a little interval. -/
private noncomputable def convexIntervalInterp (t : unitInterval) (c : LittleInterval) :
    LittleInterval where
  lower := (1 - (t : ℝ)) * c.lower
  upper := (1 - (t : ℝ)) * c.upper + (t : ℝ)
  zero_le_lower := mul_nonneg (sub_nonneg.mpr t.2.2) c.zero_le_lower
  lower_lt_upper := by
    by_cases h1 : (t : ℝ) = 1
    · rw [h1]; norm_num
    · have ht1 : 0 < 1 - (t : ℝ) := sub_pos.mpr (lt_of_le_of_ne t.2.2 h1)
      have hlt := mul_lt_mul_of_pos_left c.lower_lt_upper ht1
      linarith [t.2.1]
  upper_le_one := by
    nlinarith [t.2.1, t.2.2, c.upper_le_one]

/-- Continuity of `convexIntervalInterp` in `(t, c)`. -/
private lemma continuous_convexIntervalInterp :
    Continuous (fun p : unitInterval × LittleInterval ↦ convexIntervalInterp p.1 p.2) :=
  LittleInterval.continuous_iff.mpr
    ⟨by simp only [convexIntervalInterp]; fun_prop,
      by simp only [convexIntervalInterp]; fun_prop⟩

/-- Straight-line convex homotopy contracting `LittleCubesSpace d I` (`[Unique I]`) to the constant
identity cube `LittleCube.id d`. -/
noncomputable def retractToIdHomotopy (d : ℕ) (I : Type*) [Unique I] :
    Homotopy (ContinuousMap.id (LittleCubesSpace d I))
      (ContinuousMap.const (LittleCubesSpace d I) ((uniqueHomeomorph d I).symm (LittleCube.id d)))
    where
  toFun tp := ⟨fun i k ↦ convexIntervalInterp tp.1 (tp.2 i k),
    fun a b hne ↦ False.elim (hne (Subsingleton.elim a b))⟩
  continuous_toFun := isInducing_coe.continuous_iff.mpr <| continuous_pi fun i ↦
    continuous_pi fun k ↦ continuous_convexIntervalInterp.comp <|
      continuous_fst.prodMk ((continuous_apply k).comp ((continuous_eval i).comp continuous_snd))
  map_zero_left p := ext fun i ↦ funext fun k ↦ by
    ext <;> simp [convexIntervalInterp]
  map_one_left p := ext fun i ↦ funext fun k ↦ by
    ext <;> simp [convexIntervalInterp]

/-- In unary arity (`[Unique I]`), `LittleCubesSpace d I` is contractible for every `d ≥ 0`. -/
instance instContractibleSpaceOfUnique (d : ℕ) (I : Type*) [Unique I] :
    ContractibleSpace (LittleCubesSpace d I) :=
  (contractible_iff_id_nullhomotopic (LittleCubesSpace d I)).mpr
    ⟨(uniqueHomeomorph d I).symm (LittleCube.id d), ⟨retractToIdHomotopy d I⟩⟩

end UnaryContractibility

section CenterEvaluationAndWitnesses

/-- Distinct indices in a little-cubes configuration have distinct Euclidean centers. -/
theorem centerEuclidean_injective {d : ℕ} {I : Type*} (p : LittleCubesSpace d I) :
    Function.Injective fun i ↦ (p i).centerEuclidean := by
  intro i j heq
  by_contra hne
  have hm₁ : WithLp.ofLp (p i).centerEuclidean ∈ (p i).interiorSet :=
    (p i).ofLp_centerEuclidean_mem_interiorSet
  have hm₂ : WithLp.ofLp (p i).centerEuclidean ∈ (p j).interiorSet :=
    congrArg WithLp.ofLp heq ▸ (p j).ofLp_centerEuclidean_mem_interiorSet
  exact Set.disjoint_left.mp (p.disjoint_of_ne hne) hm₁ hm₂

/-- Distinct indices in a little-cubes configuration have distinct open-cube centers. -/
theorem centerOpenCube_injective {d : ℕ} {I : Type*} (p : LittleCubesSpace d I) :
    Function.Injective fun i ↦ (p i).centerOpenCube := by
  intro i j heq
  refine p.centerEuclidean_injective ?_
  ext k
  exact congrArg Subtype.val (congrFun heq k)

/-- Continuous map `LittleCubesSpace d I → OrderedConfigurationSpace (Fin d → OpenUnitInterval) I`
evaluating each little `d`-cube at its center in `(0, 1)^d`. -/
@[expose] noncomputable def evalOpenCubeCenter (d : ℕ) (I : Type*) :
    C(LittleCubesSpace d I, OrderedConfigurationSpace (Fin d → OpenUnitInterval) I) where
  toFun p := ⟨fun i ↦ (p i).centerOpenCube, fun _ _ hij ↦ p.centerOpenCube_injective hij⟩
  continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
    (LittleCube.continuous_centerOpenCube d).comp (continuous_eval i)

/-- Evaluation of `evalOpenCubeCenter` at index `i`. -/
@[simp, grind =] lemma evalOpenCubeCenter_apply (d : ℕ) {I : Type*} (p : LittleCubesSpace d I)
    (i : I) : evalOpenCubeCenter d I p i = (p i).centerOpenCube := rfl

/-- `evalOpenCubeCenter` commutes with contravariant index bijections. -/
theorem evalOpenCubeCenter_reindex (d : ℕ) {I I' : Type*} (e : I' ≃ I)
    (p : LittleCubesSpace d I) :
    evalOpenCubeCenter d I' (p.reindex e) =
      (evalOpenCubeCenter d I p).reindex e :=
  OrderedConfigurationSpace.ext fun _ ↦ by simp

/-- `evalOpenCubeCenter` is `Equiv.Perm I`-equivariant for the left symmetric group actions. -/
theorem evalOpenCubeCenter_smul (d : ℕ) {I : Type*} (σ : Equiv.Perm I)
    (p : LittleCubesSpace d I) :
    evalOpenCubeCenter d I (σ • p) = σ • evalOpenCubeCenter d I p :=
  evalOpenCubeCenter_reindex d σ⁻¹ p

/-- Continuous $\Sigma_I$-equivariant center-evaluation map
`LittleCubesSpace d I → OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) I` sending each cube
to its midpoint in $[0, 1]^d \subseteq \mathbb{R}^d$. -/
@[expose] noncomputable def evalCenter (d : ℕ) (I : Type*) :
    C(LittleCubesSpace d I, OrderedConfigurationSpace (EuclideanSpace ℝ (Fin d)) I) where
  toFun p := ⟨fun i ↦ (p i).centerEuclidean, fun _ _ hij ↦ p.centerEuclidean_injective hij⟩
  continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
    (LittleCube.continuous_centerEuclidean d).comp (continuous_eval i)

/-- Evaluation of `evalCenter` at index `i`. -/
@[simp, grind =] lemma evalCenter_apply (d : ℕ) {I : Type*} (p : LittleCubesSpace d I) (i : I) :
    evalCenter d I p i = (p i).centerEuclidean := rfl

/-- `evalCenter` commutes with contravariant index bijections. -/
theorem evalCenter_reindex (d : ℕ) {I I' : Type*} (e : I' ≃ I) (p : LittleCubesSpace d I) :
    evalCenter d I' (p.reindex e) = (evalCenter d I p).reindex e :=
  OrderedConfigurationSpace.ext fun _ ↦ by simp

/-- `evalCenter` is `Equiv.Perm I`-equivariant for the left symmetric group actions. -/
theorem evalCenter_smul (d : ℕ) {I : Type*} (σ : Equiv.Perm I) (p : LittleCubesSpace d I) :
    evalCenter d I (σ • p) = σ • evalCenter d I p :=
  evalCenter_reindex d σ⁻¹ p

/-- The `i`-th little `(d + 1)`-cube in the standard uniform grid of arity `n`, subdividing axis `0`
into `[i / n, (i + 1) / n]` and keeping `[0, 1]` on all remaining axes. -/
@[expose] noncomputable def stdGridCube (d n : ℕ) (i : Fin n) : LittleCube (d + 1) :=
  Fin.cases
    { lower := (i : ℝ) / (n : ℝ)
      upper := ((i : ℝ) + 1) / (n : ℝ)
      zero_le_lower := div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n)
      lower_lt_upper := by
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.is_lt)
        exact (div_lt_div_iff_of_pos_right hn).mpr (by linarith)
      upper_le_one := by
        have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.is_lt)
        exact (div_le_one hn).mpr (by exact_mod_cast Nat.succ_le_of_lt i.is_lt) }
    (fun _ ↦ LittleInterval.id)

/-- Left endpoint of `stdGridCube d n i` along axis `0`. -/
@[simp, grind =] lemma stdGridCube_zero_lower (d n : ℕ) (i : Fin n) :
    (stdGridCube d n i 0).lower = (i : ℝ) / (n : ℝ) := rfl

/-- Right endpoint of `stdGridCube d n i` along axis `0`. -/
@[simp, grind =] lemma stdGridCube_zero_upper (d n : ℕ) (i : Fin n) :
    (stdGridCube d n i 0).upper = ((i : ℝ) + 1) / (n : ℝ) := rfl

/-- Tail axes of `stdGridCube d n i` are the full unit interval `[0, 1]`. -/
@[simp, grind =] lemma stdGridCube_succ (d n : ℕ) (i : Fin n) (k : Fin d) :
    stdGridCube d n i k.succ = LittleInterval.id := rfl

/-- Standard uniform-grid configuration in `LittleCubesSpace (d + 1) (Fin n)` subdividing the first
coordinate into `n` intervals `[i / n, (i + 1) / n]` and keeping `[0, 1]` on remaining axes. -/
@[expose] noncomputable def stdGridConfig (d n : ℕ) : LittleCubesSpace (d + 1) (Fin n) where
  toFun := stdGridCube d n
  pairwise_disjoint' := fun i j hij ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm hx₂ hx₁ (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.is_lt)
    have h0₁ := (LittleCube.mem_interiorSet_iff (stdGridCube d n i) x).mp hx₁ 0
    have h0₂ := (LittleCube.mem_interiorSet_iff (stdGridCube d n j) x).mp hx₂ 0
    simp only [LittleInterval.mem_interiorSet_iff, stdGridCube_zero_lower,
      stdGridCube_zero_upper] at h0₁ h0₂
    have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmid : ((i : ℝ) + 1) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hij_le hn.le
    linarith

/-- Evaluation of `stdGridConfig d n` at index `i : Fin n`. -/
@[simp, grind =] lemma stdGridConfig_apply (d n : ℕ) (i : Fin n) :
    stdGridConfig d n i = stdGridCube d n i := rfl

/-- For every positive dimension `d ≥ 1` and finite index set `I`, `LittleCubesSpace d I` is
nonempty. -/
instance instNonemptyOfPos {d : ℕ} [NeZero d] (I : Type*) [Finite I] :
    Nonempty (LittleCubesSpace d I) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨(stdGridConfig m n).reindex e⟩

end CenterEvaluationAndWitnesses

end LittleCubesSpace

/-! ### 4. The Coordinate-Free Topological Operad $\mathscr{C}_d$ and Stabilization -/

section OperadAndStabilization

/-- Underlying coordinate-free symmetric set-operad of little `d`-cubes in `Type`. -/
noncomputable abbrev littleCubesSetOperad (d : ℕ) : Operad.{0} where
  Op I _ := LittleCubesSpace d I
  unit := LittleCubesSpace.unit d
  reindex e θ := θ.reindex e
  comp θ φ := LittleCubesSpace.comp θ φ
  reindex_refl θ := θ.reindex_refl
  reindex_trans e₁ e₂ θ := θ.reindex_trans e₁ e₂
  comp_assoc θ φ ψ := LittleCubesSpace.ext fun ⟨⟨i, j⟩, k⟩ ↦
    LittleCube.comp_assoc (θ i) (φ i j) (ψ i j k)
  unit_comp φ := LittleCubesSpace.ext fun j ↦ LittleCube.id_comp (φ j)
  comp_unit θ := LittleCubesSpace.ext fun i ↦ LittleCube.comp_id (θ i)
  reindex_comp := fun {_ _ _ _} _ {_ _} _ _ ↦ LittleCubesSpace.ext fun _ ↦ rfl
  comp_reindex _ _ _ := LittleCubesSpace.ext fun _ ↦ rfl

/-- Boardman–Vogt's coordinate-free topological symmetric operad $\mathscr{C}_d$ of little
`d`-cubes in `[0, 1]^d`. -/
noncomputable abbrev littleCubesOperad (d : ℕ) : TopOperad.{0} where
  toOperad := littleCubesSetOperad d
  topOp _ _ := LittleCubesSpace.instTopologicalSpace
  continuous_reindex e := (LittleCubesSpace.reindexHomeomorph e).continuous
  continuous_comp := LittleCubesSpace.continuous_comp

/-- Definitional unfolding of the arity space `(littleCubesOperad d).Op I`. -/
lemma littleCubesOperad_op (d : ℕ) (I : Type) [Finite I] :
    (littleCubesOperad d).Op I = LittleCubesSpace d I := rfl

/-- Unary identity operation of `littleCubesOperad d`. -/
@[grind =] lemma littleCubesOperad_unit (d : ℕ) :
    (littleCubesOperad d).unit = LittleCubesSpace.unit d := rfl

/-- Contravariant reindexing in `littleCubesOperad d`. -/
@[grind =] lemma littleCubesOperad_reindex (d : ℕ) {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (θ : LittleCubesSpace d I) :
    (littleCubesOperad d).reindex e θ = θ.reindex e := rfl

/-- Simultaneous operadic composition in `littleCubesOperad d`. -/
@[grind =] lemma littleCubesOperad_comp (d : ℕ) {I : Type} [Finite I]
    {J : I → Type} [∀ i, Finite (J i)]
    (θ : LittleCubesSpace d I) (φ : ∀ i, LittleCubesSpace d (J i)) :
    (littleCubesOperad d).comp θ φ = LittleCubesSpace.comp θ φ := rfl

/-- Every little `d`-cubes operad $\mathscr{C}_d$ is unconditionally $\Sigma$-free
(`PaperLib.CategoryTheory.TopOperad.IsFreeSymmetric`). -/
theorem isFreeSymmetric_littleCubesOperad (d : ℕ) :
    (littleCubesOperad d).IsFreeSymmetric where
  eq_one_of_reindex_eq σ θ h := (LittleCubesSpace.reindex_eq_self_iff σ θ).mp h

/-- Dimensional stabilization map on `LittleCubesSpace` for `d₁ ≤ d₂`. -/
@[expose] noncomputable def LittleCubesSpace.stabilizeLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) {I : Type*}
    (θ : LittleCubesSpace d₁ I) : LittleCubesSpace d₂ I :=
  ⟨fun i ↦ LittleCube.stabilizeLe h (θ i),
    fun _ _ hne ↦ LittleCube.disjoint_stabilizeLe h (θ.disjoint_of_ne hne)⟩

/-- Coordinate evaluation of `LittleCubesSpace.stabilizeLe`. -/
@[simp, grind =] lemma LittleCubesSpace.stabilizeLe_apply {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    {I : Type*} (θ : LittleCubesSpace d₁ I) (i : I) :
    LittleCubesSpace.stabilizeLe h θ i = LittleCube.stabilizeLe h (θ i) := rfl

/-- Dimensional stabilization morphism $\mathscr{C}_{d_1} \longrightarrow \mathscr{C}_{d_2}$
in `PaperLib.CategoryTheory.TopOperad.{0}` for `d₁ ≤ d₂`, padding extra coordinates by `[0, 1]`. -/
@[expose] noncomputable def littleCubesStabilizeLe {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    littleCubesOperad d₁ ⟶ littleCubesOperad d₂ where
  app {_} _ θ := LittleCubesSpace.stabilizeLe h θ
  map_unit := LittleCubesSpace.ext fun _ ↦ LittleCube.stabilizeLe_id h
  map_reindex _ _ := LittleCubesSpace.ext fun _ ↦ rfl
  map_comp θ φ := LittleCubesSpace.ext fun ⟨i, j⟩ ↦ LittleCube.stabilizeLe_comp_cube h (θ i) (φ i j)
  continuous_app {_} _ := LittleCubesSpace.isInducing_coe.continuous_iff.mpr <|
    continuous_pi fun i ↦ (LittleCube.continuous_stabilizeLe h).comp
      (LittleCubesSpace.continuous_eval i)

/-- Action of `littleCubesStabilizeLe` on an operation `θ`. -/
@[simp, grind =] lemma littleCubesStabilizeLe_app {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    {I : Type} [Finite I] (θ : LittleCubesSpace d₁ I) :
    (littleCubesStabilizeLe h).app θ = LittleCubesSpace.stabilizeLe h θ := rfl

/-- Single-step dimensional stabilization morphism $\mathscr{C}_d \longrightarrow \mathscr{C}_{d+1}$
in `PaperLib.CategoryTheory.TopOperad.{0}`. -/
@[expose]
noncomputable def littleCubesStabilize (d : ℕ) : littleCubesOperad d ⟶ littleCubesOperad (d + 1) :=
  littleCubesStabilizeLe (Nat.le_succ d)

/-- Action of `littleCubesStabilize` on an operation `θ`. -/
@[simp, grind =] lemma littleCubesStabilize_app (d : ℕ) {I : Type} [Finite I]
    (θ : LittleCubesSpace d I) :
    (littleCubesStabilize d).app θ = LittleCubesSpace.stabilizeLe (Nat.le_succ d) θ := rfl

/-- Reflexivity `littleCubesStabilizeLe le_rfl = 𝟙 (littleCubesOperad d)`. -/
@[simp, grind =] theorem littleCubesStabilizeLe_refl (d : ℕ) :
    littleCubesStabilizeLe (le_rfl : d ≤ d) = 𝟙 (littleCubesOperad d) := by
  refine TopOperad.hom_ext fun {I} _ θ ↦ LittleCubesSpace.ext fun i ↦ funext fun k ↦ ?_
  change LittleCube.stabilizeLe le_rfl (θ i) k = θ i k
  simp [LittleCube.stabilizeLe_apply, k.is_lt]

/-- Functoriality of `littleCubesStabilizeLe` under composition of dimension inequalities. -/
theorem littleCubesStabilizeLe_comp {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    littleCubesStabilizeLe (h₁₂.trans h₂₃) =
      littleCubesStabilizeLe h₁₂ ≫ littleCubesStabilizeLe h₂₃ := by
  refine TopOperad.hom_ext fun {I} _ θ ↦ LittleCubesSpace.ext fun i ↦ funext fun k ↦ ?_
  change LittleCube.stabilizeLe (h₁₂.trans h₂₃) (θ i) k =
    LittleCube.stabilizeLe h₂₃ (LittleCube.stabilizeLe h₁₂ (θ i)) k
  simp only [LittleCube.stabilizeLe_apply]
  by_cases hk₁ : (k : ℕ) < d₁
  · have hk₂ : (k : ℕ) < d₂ := lt_of_lt_of_le hk₁ h₁₂
    simp [hk₁, hk₂]
  · by_cases hk₂ : (k : ℕ) < d₂ <;> simp [hk₁, hk₂]

end OperadAndStabilization

end PaperLib.Topology

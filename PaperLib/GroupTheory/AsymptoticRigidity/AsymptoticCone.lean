module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.MeasureTheory.Constructions.HyperfiniteInternal
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Sequential Asymptotic Cones of Groups, Metric Structure, and Internal Projections

This module constructs the sequential asymptotic cone `Group.AsymptoticCone S hS g N hN` of an
arbitrary group `G` in universe `u` with respect to a finite symmetric generating set `S`
containing `1`, an observation center `g : Hyperext G`, and an infinite scale `N : Hypernat`
along `Filter.hyperfilter ℕ`, and establishes hyperfinite Cayley ball geometry, generator and
scale invariance of the infinitesimal equivalence relation, the quotient metric space structure,
and closed-ball and internal-projection representations.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Hyperfinite Cayley geometry: `Group.hyperCayleyDist`, `Group.hyperWordProd`,
  `Group.isLeast_hyperCayleyDist`, `Group.hyperCayleyBall`, `Group.hyperCayleyOpenBall`,
  `Group.hyperCayleySphere`, `Group.isHyperfinite_hyperCayleyBall`,
  `Group.internalCard_hyperCayleyBall`, `Group.hyperNatFloor`,
  `Group.setOf_hyperCayleyDist_toHyperreal_le_mul`.
- Word-metric bi-Lipschitz comparison and infinitesimal relation:
  `Group.exists_cayleyWordDist_le_mul`, `Group.AsymptoticConeRel`,
  `Group.equivalence_asymptoticConeRel`, `Group.asymptoticConeSetoid`,
  `Group.asymptoticConeRel_iff_of_isFiniteSymmGenSet`, `Group.asymptoticConeRel_iff_of_scale`,
  `Group.isInfinitesimal_abs_sub_div_of_asymptoticConeRel`,
  `Group.asymptoticConeRel_iff_exists_mem_hyperCayleyBall`.
- Asymptotic cone metric space, balls, and internal projections:
  `Group.IsFiniteScaledDist`, `Group.AsymptoticCone`, `Group.AsymptoticCone.basepoint`,
  `Group.AsymptoticCone.instMetricSpace`, `Group.AsymptoticCone.projSet`,
  `Group.AsymptoticCone.preimageSet`, `Group.AsymptoticCone.closedBall_mk_eq_projSet`,
  `Group.AsymptoticCone.ball_eq_iUnion_closedBall`,
  `Group.AsymptoticCone.isClosed_projSet_of_isInternal`,
  `Group.AsymptoticCone.preimageSet_projSet_inter_hyperCayleyBall`.
- Non-vacuity and separation witness on `Multiplicative ℤ`:
  `Group.AsymptoticCone.int_unit_distance_and_infinitesimal_witness`.
-/

public section

open Filter MeasureTheory.HyperfiniteLoeb Set
open scoped NNReal Pointwise Topology

namespace Group

/-! ### Internal Hyperreal and Hyperext Helpers -/

section HyperrealHelpers

private lemma mk_nonneg_iff_not_isInfinite {x : ℝ*} :
    0 ≤ ArchimedeanClass.mk x ↔ ¬ Hyperreal.IsInfinite x := by
  rw [Hyperreal.isInfinite_iff_mk_neg, not_lt]

private lemma not_isInfinite_add {x y : ℝ*}
    (hx : ¬ Hyperreal.IsInfinite x) (hy : ¬ Hyperreal.IsInfinite y) :
    ¬ Hyperreal.IsInfinite (x + y) := by
  intro hxy
  rw [Hyperreal.isInfinite_def] at hx hy hxy
  push Not at hx hy
  rcases hx with ⟨rx, hrx⟩
  rcases hy with ⟨ry, hry⟩
  have hle : |x + y| ≤ ((rx + ry : ℝ) : ℝ*) := by
    rw [Hyperreal.coe_add]
    exact (abs_add_le x y).trans (add_le_add hrx hry)
  exact (hxy (rx + ry)).not_ge hle

private lemma not_isInfinite_mul {x y : ℝ*}
    (hx : ¬ Hyperreal.IsInfinite x) (hy : ¬ Hyperreal.IsInfinite y) :
    ¬ Hyperreal.IsInfinite (x * y) := by
  rw [← mk_nonneg_iff_not_isInfinite] at hx hy ⊢
  rw [ArchimedeanClass.mk_mul]
  exact add_nonneg hx hy

private lemma not_isInfinite_of_isInfinitesimal {x : ℝ*} (hx : Hyperreal.IsInfinitesimal x) :
    ¬ Hyperreal.IsInfinite x := by
  rw [Hyperreal.isInfinitesimal_def] at hx
  exact Hyperreal.not_isInfinite_of_le_coe (hx 1 zero_lt_one).le

private lemma stdPart_abs_of_not_isInfinite {x : ℝ*} :
    ArchimedeanClass.stdPart |x| = |ArchimedeanClass.stdPart x| := by
  rcases le_or_gt 0 x with hnonneg | hneg
  · rw [abs_of_nonneg hnonneg, abs_of_nonneg (ArchimedeanClass.stdPart_nonneg hnonneg)]
  · rw [abs_of_neg hneg, ArchimedeanClass.stdPart_neg,
      abs_of_nonpos (ArchimedeanClass.stdPart_nonpos hneg.le)]

private lemma toHyperreal_pos_of_isInfinite {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    (0 : ℝ*) < N.toHyperreal := by
  rw [Hypernat.toHyperreal_pos_iff]
  simpa using (Hypernat.isInfinite_def N).mp hN 0

private lemma ofSeq_mul {X : Type*} [Mul X] (f g : ℕ → X) :
    Hyperext.ofSeq f * Hyperext.ofSeq g = Hyperext.ofSeq (fun n ↦ f n * g n) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

private lemma ofSeq_inv {X : Type*} [Inv X] (f : ℕ → X) :
    (Hyperext.ofSeq f)⁻¹ = Hyperext.ofSeq (fun n ↦ (f n)⁻¹) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

private lemma germMap_ofSeq {X Y : Type*} (h : X → Y) (f : ℕ → X) :
    Filter.Germ.map h (Hyperext.ofSeq f) = Hyperext.ofSeq (fun n ↦ h (f n)) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

private lemma hypernat_ofSeq_zero : (Hyperext.ofSeq (fun _ ↦ 0) : Hypernat) = 0 := by
  rw [Hyperext.ofSeq_def]
  rfl

private lemma hypernat_ofSeq_natCast (k : ℕ) :
    (Hyperext.ofSeq (fun _ ↦ k) : Hypernat) = (k : Hypernat) := by
  rw [Hyperext.ofSeq_def]
  rfl

private lemma hypernat_ofSeq_add (f g : ℕ → ℕ) :
    (Hyperext.ofSeq f : Hypernat) + Hyperext.ofSeq g = Hyperext.ofSeq (fun n ↦ f n + g n) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

private lemma hypernat_ofSeq_mul (f g : ℕ → ℕ) :
    (Hyperext.ofSeq f : Hypernat) * Hyperext.ofSeq g = Hyperext.ofSeq (fun n ↦ f n * g n) := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

private lemma hypernat_ofSeq_le {f g : ℕ → ℕ} :
    (Hyperext.ofSeq f : Hypernat) ≤ Hyperext.ofSeq g ↔
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ≤ g n := by
  rw [Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le]; rfl

private lemma hypernat_zero_le (N : Hypernat) : (0 : Hypernat) ≤ N := by
  rcases Hyperext.ofSeq_surjective N with ⟨f, rfl⟩
  rw [← hypernat_ofSeq_zero, hypernat_ofSeq_le]
  exact Filter.Eventually.of_forall fun n ↦ Nat.zero_le (f n)

end HyperrealHelpers

/-! ### Hyperfinite Cayley Word Distance, Word Products, and Balls -/

section HyperCayleyGeometry

variable {G : Type*} [Group G]

/-- Nonstandard left-invariant Cayley word distance on `Hyperext G` valued in `Hypernat`. -/
noncomputable def hyperCayleyDist (S : Set G) (x y : Hyperext G) : Hypernat :=
  Filter.Germ.map₂ (cayleyWordDist S) x y

/-- Unfolding identity for `Group.hyperCayleyDist`. -/
theorem hyperCayleyDist_def (S : Set G) (x y : Hyperext G) :
    hyperCayleyDist S x y = Filter.Germ.map₂ (cayleyWordDist S) x y := by
  unfold hyperCayleyDist; rfl

/-- Evaluation of `Group.hyperCayleyDist` on sequence representatives. -/
@[simp, grind =]
theorem hyperCayleyDist_ofSeq (S : Set G) (f g : ℕ → G) :
    hyperCayleyDist S (Hyperext.ofSeq f) (Hyperext.ofSeq g) =
      Hyperext.ofSeq (fun n ↦ cayleyWordDist S (f n) (g n)) := by
  rw [hyperCayleyDist_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  rfl

/-- The hyperfinite Cayley distance from any element to itself is `0`. -/
@[simp, grind =]
theorem hyperCayleyDist_self (S : Set G) (x : Hyperext G) :
    hyperCayleyDist S x x = 0 := by
  rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
  rw [hyperCayleyDist_ofSeq, ← hypernat_ofSeq_zero]
  simp only [cayleyWordDist_self]

/-- Left-translation invariance of `Group.hyperCayleyDist` on `Hyperext G`. -/
@[simp, grind =]
theorem hyperCayleyDist_mul_left (S : Set G) (a x y : Hyperext G) :
    hyperCayleyDist S (a * x) (a * y) = hyperCayleyDist S x y := by
  rcases Hyperext.ofSeq_surjective a with ⟨fa, rfl⟩
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  rw [ofSeq_mul, ofSeq_mul, hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq]
  simp only [cayleyWordDist_mul_left]

/-- Symmetry of `Group.hyperCayleyDist` for a finite symmetric generating set containing `1`. -/
theorem hyperCayleyDist_comm {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : Hyperext G) :
    hyperCayleyDist S x y = hyperCayleyDist S y x := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  simp only [hyperCayleyDist_ofSeq, hS.cayleyWordDist_comm]

/-- Nondegeneracy `hyperCayleyDist S x y = 0 ↔ x = y` for `IsFiniteSymmGenSet S`. -/
theorem hyperCayleyDist_eq_zero_iff {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : Hyperext G) :
    hyperCayleyDist S x y = 0 ↔ x = y := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  rw [hyperCayleyDist_ofSeq, ← hypernat_ofSeq_zero, Hyperext.ofSeq_eq_ofSeq,
    Hyperext.ofSeq_eq_ofSeq]
  simp only [hS.cayleyWordDist_eq_zero_iff]

/-- Triangle inequality for `Group.hyperCayleyDist` under `IsFiniteSymmGenSet S`. -/
theorem hyperCayleyDist_triangle {S : Set G} (hS : IsFiniteSymmGenSet S)
    (x y z : Hyperext G) :
    hyperCayleyDist S x z ≤ hyperCayleyDist S x y + hyperCayleyDist S y z := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  rcases Hyperext.ofSeq_surjective z with ⟨fz, rfl⟩
  rw [hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq,
    hypernat_ofSeq_add, hypernat_ofSeq_le]
  exact Filter.Eventually.of_forall fun n ↦ hS.cayleyWordDist_triangle (fx n) (fy n) (fz n)

/-- Coordinatewise list product lifted to hyperfinite word sequences `Hyperext (List G)`. -/
noncomputable def hyperWordProd (w : Hyperext (List G)) : Hyperext G :=
  Filter.Germ.map List.prod w

/-- Unfolding identity for `Group.hyperWordProd`. -/
theorem hyperWordProd_def (w : Hyperext (List G)) :
    hyperWordProd w = Filter.Germ.map List.prod w := by
  unfold hyperWordProd; rfl

/-- Evaluation of `Group.hyperWordProd` on sequence representatives. -/
@[simp, grind =]
theorem hyperWordProd_ofSeq (f : ℕ → List G) :
    hyperWordProd (Hyperext.ofSeq f) = Hyperext.ofSeq (fun n ↦ (f n).prod) := by
  rw [hyperWordProd_def, germMap_ofSeq]

private lemma exists_word_of_mem_cayleyBall {S : Set G} :
    ∀ {n : ℕ} {g : G}, g ∈ cayleyBall S n →
      ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = n ∧ l.prod = g
  | 0, _, hg => by
    rw [cayleyBall_zero, Set.mem_singleton_iff] at hg
    exact ⟨[], by simp, rfl, hg.symm⟩
  | n + 1, _, hg => by
    rw [cayleyBall_succ] at hg
    rcases hg with ⟨a, ha, s, hs, rfl⟩
    obtain ⟨l, hlS, hlen, hprod⟩ := exists_word_of_mem_cayleyBall ha
    refine ⟨l ++ [s], ?_, by simp [hlen], by simp [hprod]⟩
    intro x hx
    rcases List.mem_append.mp hx with hxl | hxs
    · exact hlS x hxl
    · rwa [List.mem_singleton.mp hxs]

private lemma prod_mem_cayleyBall_of_forall_mem {S : Set G} :
    ∀ {l : List G}, (∀ s ∈ l, s ∈ S) → l.prod ∈ cayleyBall S l.length
  | [], _ => by simp
  | s :: l, hl => by
    have hs : s ∈ S := hl s List.mem_cons_self
    have hrest : l.prod ∈ cayleyBall S l.length :=
      prod_mem_cayleyBall_of_forall_mem (fun a ha ↦ hl a (List.mem_cons_of_mem s ha))
    have hmul : s * l.prod ∈ S * cayleyBall S l.length := Set.mul_mem_mul hs hrest
    rw [cayleyBall_def, ← pow_succ'] at hmul
    simpa [cayleyBall_def, Nat.add_comm] using hmul

private lemma exists_word_of_cayleyWordDist {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : G) :
    ∃ l : List G, (∀ s ∈ l, s ∈ S) ∧ l.length = cayleyWordDist S x y ∧ l.prod = x⁻¹ * y :=
  exists_word_of_mem_cayleyBall (cayleyWordDist_def S x y ▸ hS.mem_cayleyBall_cayleyWordLength _)

private lemma cayleyWordDist_le_of_word {S : Set G} {x y : G} {l : List G}
    (hlS : ∀ s ∈ l, s ∈ S) (hprod : x⁻¹ * y = l.prod) :
    cayleyWordDist S x y ≤ l.length :=
  cayleyWordLength_le_of_mem (hprod.symm ▸ prod_mem_cayleyBall_of_forall_mem hlS)

/-- Transfer characterization of `Group.hyperCayleyDist`: for `IsFiniteSymmGenSet S`,
`hyperCayleyDist S x y` is the least `N : Hypernat` realized as the lifted length of an internal
`S`-word `w` with `x⁻¹ * y = hyperWordProd w`. -/
theorem isLeast_hyperCayleyDist {S : Set G} (hS : IsFiniteSymmGenSet S) (x y : Hyperext G) :
    IsLeast
      {N : Hypernat |
        ∃ w ∈ Hyperext.internalSet (fun _ ↦ {l : List G | ∀ s ∈ l, s ∈ S}),
          Filter.Germ.map List.length w = N ∧ x⁻¹ * y = hyperWordProd w}
      (hyperCayleyDist S x y) := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  refine ⟨?_, ?_⟩
  · choose fw hfwS hfw_len hfw_prod using fun n ↦ exists_word_of_cayleyWordDist hS (fx n) (fy n)
    refine ⟨Hyperext.ofSeq fw, ?_, ?_, ?_⟩
    · rw [Hyperext.mem_internalSet_ofSeq]
      exact Filter.Eventually.of_forall hfwS
    · rw [germMap_ofSeq, hyperCayleyDist_ofSeq, Hyperext.ofSeq_eq_ofSeq]
      exact Filter.Eventually.of_forall hfw_len
    · rw [ofSeq_inv, ofSeq_mul, hyperWordProd_ofSeq, Hyperext.ofSeq_eq_ofSeq]
      exact Filter.Eventually.of_forall fun n ↦ (hfw_prod n).symm
  · rintro N ⟨w, hwS, rfl, hprod⟩
    rcases Hyperext.ofSeq_surjective w with ⟨fw, rfl⟩
    rw [Hyperext.mem_internalSet_ofSeq] at hwS
    rw [ofSeq_inv, ofSeq_mul, hyperWordProd_ofSeq, Hyperext.ofSeq_eq_ofSeq] at hprod
    rw [hyperCayleyDist_ofSeq, germMap_ofSeq, hypernat_ofSeq_le]
    exact (hwS.and hprod).mono fun n ⟨hnS, hnP⟩ ↦ cayleyWordDist_le_of_word hnS hnP

/-- Closed hyperfinite Cayley ball `{x : Hyperext G | hyperCayleyDist S g x ≤ N}`. -/
def hyperCayleyBall (S : Set G) (g : Hyperext G) (N : Hypernat) : Set (Hyperext G) :=
  {x | hyperCayleyDist S g x ≤ N}

/-- Unfolding identity for `Group.hyperCayleyBall`. -/
theorem hyperCayleyBall_def (S : Set G) (g : Hyperext G) (N : Hypernat) :
    hyperCayleyBall S g N = {x | hyperCayleyDist S g x ≤ N} := by
  unfold hyperCayleyBall; rfl

/-- Membership characterization for `Group.hyperCayleyBall`. -/
@[simp, grind =]
theorem mem_hyperCayleyBall_iff {S : Set G} {g x : Hyperext G} {N : Hypernat} :
    x ∈ hyperCayleyBall S g N ↔ hyperCayleyDist S g x ≤ N := by
  unfold hyperCayleyBall; rfl

/-- Open hyperfinite Cayley ball `{x : Hyperext G | hyperCayleyDist S g x < N}`. -/
def hyperCayleyOpenBall (S : Set G) (g : Hyperext G) (N : Hypernat) : Set (Hyperext G) :=
  {x | hyperCayleyDist S g x < N}

/-- Unfolding identity for `Group.hyperCayleyOpenBall`. -/
theorem hyperCayleyOpenBall_def (S : Set G) (g : Hyperext G) (N : Hypernat) :
    hyperCayleyOpenBall S g N = {x | hyperCayleyDist S g x < N} := by
  unfold hyperCayleyOpenBall; rfl

/-- Membership characterization for `Group.hyperCayleyOpenBall`. -/
@[simp, grind =]
theorem mem_hyperCayleyOpenBall_iff {S : Set G} {g x : Hyperext G} {N : Hypernat} :
    x ∈ hyperCayleyOpenBall S g N ↔ hyperCayleyDist S g x < N := by
  unfold hyperCayleyOpenBall; rfl

/-- Hyperfinite Cayley sphere `{x : Hyperext G | hyperCayleyDist S g x = N}`. -/
def hyperCayleySphere (S : Set G) (g : Hyperext G) (N : Hypernat) : Set (Hyperext G) :=
  {x | hyperCayleyDist S g x = N}

/-- Unfolding identity for `Group.hyperCayleySphere`. -/
theorem hyperCayleySphere_def (S : Set G) (g : Hyperext G) (N : Hypernat) :
    hyperCayleySphere S g N = {x | hyperCayleyDist S g x = N} := by
  unfold hyperCayleySphere; rfl

/-- Membership characterization for `Group.hyperCayleySphere`. -/
@[simp, grind =]
theorem mem_hyperCayleySphere_iff {S : Set G} {g x : Hyperext G} {N : Hypernat} :
    x ∈ hyperCayleySphere S g N ↔ hyperCayleyDist S g x = N := by
  unfold hyperCayleySphere; rfl

/-- The center `g` belongs to `hyperCayleyBall S g N` for every radius `N`. -/
theorem self_mem_hyperCayleyBall (S : Set G) (g : Hyperext G) (N : Hypernat) :
    g ∈ hyperCayleyBall S g N := by
  rw [mem_hyperCayleyBall_iff, hyperCayleyDist_self]
  exact hypernat_zero_le N

/-- Every closed hyperfinite Cayley ball `hyperCayleyBall S g N` is nonempty. -/
theorem nonempty_hyperCayleyBall (S : Set G) (g : Hyperext G) (N : Hypernat) :
    (hyperCayleyBall S g N).Nonempty :=
  ⟨g, self_mem_hyperCayleyBall S g N⟩

private lemma setOf_cayleyWordDist_le_eq_image {S : Set G} (hS : IsFiniteSymmGenSet S)
    (a : G) (n : ℕ) :
    {b : G | cayleyWordDist S a b ≤ n} = (a * ·) '' cayleyBall S n := by
  ext b
  simp only [Set.mem_ofPred_eq, Set.mem_image, cayleyWordDist_def, hS.cayleyWordLength_le_iff]
  exact ⟨fun h ↦ ⟨a⁻¹ * b, h, mul_inv_cancel_left a b⟩,
    fun ⟨c, hc, hcb⟩ ↦ hcb ▸ (inv_mul_cancel_left a c).symm ▸ hc⟩

private lemma hyperCayleyBall_ofSeq_eq_hyperfiniteSet {S : Set G} (hS : IsFiniteSymmGenSet S)
    (fg : ℕ → G) (fN : ℕ → ℕ) :
    ∃ F : ℕ → Finset G,
      (∀ n, (F n : Set G) = (fg n * ·) '' cayleyBall S (fN n)) ∧
      (∀ n, (F n).card = cayleyGrowth S (fN n)) ∧
      hyperCayleyBall S (Hyperext.ofSeq fg) (Hyperext.ofSeq fN) = Hyperext.hyperfiniteSet F := by
  classical
  have hfin : ∀ n, ((fg n * ·) '' cayleyBall S (fN n)).Finite :=
    fun n ↦ (finite_cayleyBall hS.finite (fN n)).image _
  refine ⟨fun n ↦ (hfin n).toFinset, fun n ↦ (hfin n).coe_toFinset, fun n ↦ ?_, ?_⟩
  · rw [← Set.ncard_coe_finset, (hfin n).coe_toFinset,
      Set.ncard_image_of_injective _ (mul_right_injective (fg n)),
      cayleyGrowth_def, cayleyBall_def]
  · ext x
    rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
    rw [mem_hyperCayleyBall_iff, hyperCayleyDist_ofSeq, Hyperext.mem_hyperfiniteSet_ofSeq,
      hypernat_ofSeq_le]
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [← Finset.mem_coe, (hfin n).coe_toFinset, ← setOf_cayleyWordDist_le_eq_image hS]
    rfl

/-- Every closed hyperfinite Cayley ball over `IsFiniteSymmGenSet S` is hyperfinite. -/
theorem isHyperfinite_hyperCayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) :
    Hyperext.IsHyperfinite (hyperCayleyBall S g N) := by
  rcases Hyperext.ofSeq_surjective g with ⟨fg, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨fN, rfl⟩
  obtain ⟨F, -, -, hEq⟩ := hyperCayleyBall_ofSeq_eq_hyperfiniteSet hS fg fN
  rw [hEq]
  exact Hyperext.isHyperfinite_hyperfiniteSet F

/-- The internal cardinality of `hyperCayleyBall S g N` equals the nonstandard extension of
`cayleyGrowth S` applied to `N`. -/
theorem internalCard_hyperCayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) :
    Hyperext.internalCard (isHyperfinite_hyperCayleyBall hS g N) =
      Filter.Germ.map (cayleyGrowth S) N := by
  rcases Hyperext.ofSeq_surjective g with ⟨fg, rfl⟩
  rcases Hyperext.ofSeq_surjective N with ⟨fN, rfl⟩
  obtain ⟨F, -, hcard, hEq⟩ := hyperCayleyBall_ofSeq_eq_hyperfiniteSet hS fg fN
  rw [Hyperext.internalCard_eq_ofSeq _ hEq, germMap_ofSeq]
  simp only [hcard]

/-- Nonstandard natural floor `ℝ* → Hypernat` induced coordinatewise by `Nat.floor`. -/
noncomputable def hyperNatFloor (R : ℝ*) : Hypernat :=
  Filter.Germ.map (fun r : ℝ ↦ ⌊r⌋₊) R

/-- Unfolding identity for `Group.hyperNatFloor`. -/
theorem hyperNatFloor_def (R : ℝ*) :
    hyperNatFloor R = Filter.Germ.map (fun r : ℝ ↦ ⌊r⌋₊) R := by
  unfold hyperNatFloor; rfl

/-- Evaluation of `Group.hyperNatFloor` on sequence representatives. -/
@[simp, grind =]
theorem hyperNatFloor_ofSeq (f : ℕ → ℝ) :
    hyperNatFloor (Hyperreal.ofSeq f) = Hyperext.ofSeq (fun n ↦ ⌊f n⌋₊) := by
  rw [hyperNatFloor_def, Hyperext.ofSeq_def]
  rfl

private lemma toHyperreal_hyperNatFloor_le {R : ℝ*} (hR : 0 ≤ R) :
    (hyperNatFloor R).toHyperreal ≤ R := by
  rcases Hyperreal.ofSeq_surjective R with ⟨f, rfl⟩
  rw [hyperNatFloor_ofSeq, Hypernat.toHyperreal_ofSeq, Hyperreal.ofSeq_le_ofSeq]
  exact (Hyperreal.ofSeq_le_ofSeq.mp hR).mono fun n hn ↦ Nat.floor_le hn

private lemma setOf_hyperCayleyDist_toHyperreal_le_of_nonneg (S : Set G) (g : Hyperext G)
    {R : ℝ*} (hR : 0 ≤ R) :
    {x : Hyperext G | (hyperCayleyDist S g x).toHyperreal ≤ R} =
      hyperCayleyBall S g (hyperNatFloor R) := by
  rcases Hyperext.ofSeq_surjective g with ⟨fg, rfl⟩
  rcases Hyperreal.ofSeq_surjective R with ⟨fR, rfl⟩
  have hfR : ∀ᶠ n in hyperfilter ℕ, 0 ≤ fR n := Hyperreal.ofSeq_le_ofSeq.mp hR
  ext x
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rw [Set.mem_ofPred_eq, mem_hyperCayleyBall_iff, hyperCayleyDist_ofSeq,
    Hypernat.toHyperreal_ofSeq, hyperNatFloor_ofSeq, Hyperreal.ofSeq_le_ofSeq,
    hypernat_ofSeq_le]
  exact Filter.eventually_congr (hfR.mono fun n hn ↦ (Nat.le_floor_iff hn).symm)

/-- Real-scaled hyperfinite Cayley ball identity: for `0 ≤ r`, bounding the hyperreal word distance
by `(r : ℝ*) * N.toHyperreal` coincides with `hyperCayleyBall S g` of radius
`hyperNatFloor ((r : ℝ*) * N.toHyperreal)`. -/
theorem setOf_hyperCayleyDist_toHyperreal_le_mul (S : Set G) (g : Hyperext G) (N : Hypernat)
    {r : ℝ} (hr : 0 ≤ r) :
    {x : Hyperext G | (hyperCayleyDist S g x).toHyperreal ≤ (r : ℝ*) * N.toHyperreal} =
      hyperCayleyBall S g (hyperNatFloor ((r : ℝ*) * N.toHyperreal)) :=
  setOf_hyperCayleyDist_toHyperreal_le_of_nonneg S g
    (mul_nonneg (Hyperreal.coe_nonneg.mpr hr) N.toHyperreal_nonneg)

end HyperCayleyGeometry

/-! ### Word-Metric Bi-Lipschitz Comparison and Infinitesimal Equivalence `~_N` -/

section AsymptoticConeRelation

variable {G : Type*} [Group G]

/-- Bi-Lipschitz comparison of Cayley word distances across finite symmetric generating sets
containing `1`. -/
theorem exists_cayleyWordDist_le_mul {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x y : G, cayleyWordDist S₂ x y ≤ K * cayleyWordDist S₁ x y := by
  obtain ⟨K, hK, hsub⟩ := hS₂.exists_subset_cayleyBall_of_finite hS₁.finite
  refine ⟨K, hK, fun x y ↦ ?_⟩
  have hmem : x⁻¹ * y ∈ cayleyBall S₁ (cayleyWordDist S₁ x y) := by
    rw [cayleyWordDist_def]
    exact hS₁.mem_cayleyBall_cayleyWordLength (x⁻¹ * y)
  exact cayleyWordLength_le_of_mem (cayleyBall_subset_mul_of_subset hsub _ hmem)

private lemma hyperCayleyDist_le_mul_of_le {S₁ S₂ : Set G} {K : ℕ}
    (hle : ∀ x y : G, cayleyWordDist S₂ x y ≤ K * cayleyWordDist S₁ x y)
    (x y : Hyperext G) :
    hyperCayleyDist S₂ x y ≤ (K : Hypernat) * hyperCayleyDist S₁ x y := by
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
  rw [hyperCayleyDist_ofSeq, hyperCayleyDist_ofSeq, ← hypernat_ofSeq_natCast K,
    hypernat_ofSeq_mul, hypernat_ofSeq_le]
  exact Filter.Eventually.of_forall fun n ↦ hle (fx n) (fy n)

/-- Infinitesimal word-metric equivalence relation `x ~_N y` at scale `N : Hypernat`. -/
def AsymptoticConeRel (S : Set G) (N : Hypernat) (x y : Hyperext G) : Prop :=
  Hyperreal.IsInfinitesimal ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal)

/-- Unfolding identity for `Group.AsymptoticConeRel`. -/
theorem asymptoticConeRel_def (S : Set G) (N : Hypernat) (x y : Hyperext G) :
    AsymptoticConeRel S N x y =
      Hyperreal.IsInfinitesimal ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) := by
  unfold AsymptoticConeRel; rfl

/-- Membership/iff characterization for `Group.AsymptoticConeRel`. -/
@[simp, grind =]
theorem asymptoticConeRel_iff {S : Set G} {N : Hypernat} {x y : Hyperext G} :
    AsymptoticConeRel S N x y ↔
      Hyperreal.IsInfinitesimal ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) := by
  unfold AsymptoticConeRel; rfl

/-- `Group.AsymptoticConeRel S N` is an equivalence relation on `Hyperext G` whenever
`IsFiniteSymmGenSet S` and `Hypernat.IsInfinite N`. -/
theorem equivalence_asymptoticConeRel {S : Set G} (hS : IsFiniteSymmGenSet S)
    {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    Equivalence (AsymptoticConeRel S N) where
  refl x := by
    rw [asymptoticConeRel_iff, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
    exact hN.inv_toHyperreal_infinitesimal.of_abs_le (by simp)
  symm hxy := by
    rwa [asymptoticConeRel_iff, hyperCayleyDist_comm hS]
  trans {x y z} hxy hyz := by
    rw [asymptoticConeRel_iff] at hxy hyz ⊢
    have htri : (hyperCayleyDist S x z).toHyperreal / N.toHyperreal ≤
        (hyperCayleyDist S x y).toHyperreal / N.toHyperreal +
          (hyperCayleyDist S y z).toHyperreal / N.toHyperreal := by
      rw [← add_div, ← Hypernat.toHyperreal_add]
      exact div_le_div_of_nonneg_right
        (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS x y z))
        N.toHyperreal_nonneg
    have hnn_xz : 0 ≤ (hyperCayleyDist S x z).toHyperreal / N.toHyperreal :=
      div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg
    refine (hxy.add hyz).of_abs_le ?_
    rw [abs_of_nonneg hnn_xz]
    exact htri.trans (le_abs_self _)

/-- Setoid on `Hyperext G` induced by `Group.AsymptoticConeRel S N`. -/
def asymptoticConeSetoid (S : Set G) (hS : IsFiniteSymmGenSet S)
    (N : Hypernat) (hN : Hypernat.IsInfinite N) : Setoid (Hyperext G) :=
  ⟨AsymptoticConeRel S N, equivalence_asymptoticConeRel hS hN⟩

/-- Unfolding identity for `Group.asymptoticConeSetoid`. -/
theorem asymptoticConeSetoid_def (S : Set G) (hS : IsFiniteSymmGenSet S)
    (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    asymptoticConeSetoid S hS N hN =
      ⟨AsymptoticConeRel S N, equivalence_asymptoticConeRel hS hN⟩ := by
  unfold asymptoticConeSetoid; rfl

/-- Setoid relation characterization for `Group.asymptoticConeSetoid`. -/
theorem asymptoticConeSetoid_rel (S : Set G) (hS : IsFiniteSymmGenSet S)
    (N : Hypernat) (hN : Hypernat.IsInfinite N) (x y : Hyperext G) :
    (asymptoticConeSetoid S hS N hN).r x y ↔ AsymptoticConeRel S N x y := by
  unfold asymptoticConeSetoid; rfl

/-- Generator invariance of `Group.AsymptoticConeRel` across finite symmetric generating sets
containing `1`. -/
theorem asymptoticConeRel_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (N : Hypernat) (x y : Hyperext G) :
    AsymptoticConeRel S₁ N x y ↔ AsymptoticConeRel S₂ N x y := by
  have imp_of : ∀ {A B : Set G}, IsFiniteSymmGenSet A → IsFiniteSymmGenSet B →
      AsymptoticConeRel A N x y → AsymptoticConeRel B N x y := by
    intro A B hA hB hrel
    rw [asymptoticConeRel_iff] at hrel ⊢
    obtain ⟨K, _, hle⟩ := exists_cayleyWordDist_le_mul hA hB
    have hhyp := Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_le_mul_of_le hle x y)
    rw [Hypernat.toHyperreal_mul, Hypernat.toHyperreal_natCast] at hhyp
    have hdiv : (hyperCayleyDist B x y).toHyperreal / N.toHyperreal ≤
        ((hyperCayleyDist A x y).toHyperreal / N.toHyperreal) * (K : ℝ*) := by
      calc (hyperCayleyDist B x y).toHyperreal / N.toHyperreal
          ≤ ((K : ℝ*) * (hyperCayleyDist A x y).toHyperreal) / N.toHyperreal :=
            div_le_div_of_nonneg_right hhyp N.toHyperreal_nonneg
        _ = ((hyperCayleyDist A x y).toHyperreal / N.toHyperreal) * (K : ℝ*) := by ring
    have hKfin : ¬ Hyperreal.IsInfinite ((K : ℝ) : ℝ*) := Hyperreal.not_isInfinite_coe K
    have hKcast : ((K : ℝ) : ℝ*) = (K : ℝ*) := map_natCast Hyperreal.coeRingHom K
    rw [hKcast] at hKfin
    refine (hrel.mul_of_not_isInfinite hKfin).of_abs_le ?_
    rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
    exact hdiv.trans (le_abs_self _)
  exact ⟨imp_of hS₁ hS₂, imp_of hS₂ hS₁⟩

/-- Scale-class invariance of `Group.AsymptoticConeRel`: two scales `M, N : Hypernat` whose ratio
`M / N` is neither infinite nor infinitesimal induce the same asymptotic cone equivalence. -/
theorem asymptoticConeRel_iff_of_scale (S : Set G) {M N : Hypernat}
    (hfin : ¬ Hyperreal.IsInfinite (M.toHyperreal / N.toHyperreal))
    (hninf : ¬ Hyperreal.IsInfinitesimal (M.toHyperreal / N.toHyperreal))
    (x y : Hyperext G) :
    AsymptoticConeRel S M x y ↔ AsymptoticConeRel S N x y := by
  have hne : M.toHyperreal / N.toHyperreal ≠ 0 :=
    fun h0 ↦ hninf (h0 ▸ Hyperreal.isInfinitesimal_zero)
  have hM0 : M.toHyperreal ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hN0 : N.toHyperreal ≠ 0 := fun h0 ↦ hne (by simp [h0])
  have hmk0 : ArchimedeanClass.mk (M.toHyperreal / N.toHyperreal) = 0 := by
    have hge := mk_nonneg_iff_not_isInfinite.mpr hfin
    have hle : ArchimedeanClass.mk (M.toHyperreal / N.toHyperreal) ≤ 0 := by
      rwa [Hyperreal.isInfinitesimal_iff_mk_pos, not_lt] at hninf
    exact le_antisymm hle hge
  have hfin_inv : ¬ Hyperreal.IsInfinite (N.toHyperreal / M.toHyperreal) := by
    rw [← mk_nonneg_iff_not_isInfinite, ← inv_div, ArchimedeanClass.mk_inv, hmk0, neg_zero]
  constructor
  · intro hM
    rw [asymptoticConeRel_iff] at hM ⊢
    have heq : (hyperCayleyDist S x y).toHyperreal / N.toHyperreal =
        ((hyperCayleyDist S x y).toHyperreal / M.toHyperreal) *
          (M.toHyperreal / N.toHyperreal) := by
      field_simp [hM0, hN0]
    rw [heq]
    exact hM.mul_of_not_isInfinite hfin
  · intro hN
    rw [asymptoticConeRel_iff] at hN ⊢
    have heq : (hyperCayleyDist S x y).toHyperreal / M.toHyperreal =
        ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) *
          (N.toHyperreal / M.toHyperreal) := by
      field_simp [hM0, hN0]
    rw [heq]
    exact hN.mul_of_not_isInfinite hfin_inv

/-- Distance-difference stability: if `AsymptoticConeRel S N x y`, then for every `z : Hyperext G`,
`|(hyperCayleyDist S x z).toHyperreal - (hyperCayleyDist S y z).toHyperreal| / N.toHyperreal`
is infinitesimal. -/
theorem isInfinitesimal_abs_sub_div_of_asymptoticConeRel {S : Set G} (hS : IsFiniteSymmGenSet S)
    {N : Hypernat} {x y : Hyperext G} (hxy : AsymptoticConeRel S N x y) (z : Hyperext G) :
    Hyperreal.IsInfinitesimal
      (|(hyperCayleyDist S x z).toHyperreal - (hyperCayleyDist S y z).toHyperreal| /
        N.toHyperreal) := by
  rw [asymptoticConeRel_iff] at hxy
  have h1 : (hyperCayleyDist S x z).toHyperreal ≤
      (hyperCayleyDist S x y).toHyperreal + (hyperCayleyDist S y z).toHyperreal := by
    rw [← Hypernat.toHyperreal_add]
    exact Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS x y z)
  have h2 : (hyperCayleyDist S y z).toHyperreal ≤
      (hyperCayleyDist S x y).toHyperreal + (hyperCayleyDist S x z).toHyperreal := by
    rw [hyperCayleyDist_comm hS x y, ← Hypernat.toHyperreal_add]
    exact Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS y x z)
  have habs : |(hyperCayleyDist S x z).toHyperreal - (hyperCayleyDist S y z).toHyperreal| ≤
      (hyperCayleyDist S x y).toHyperreal :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine hxy.of_abs_le ?_
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) N.toHyperreal_nonneg),
    abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  exact div_le_div_of_nonneg_right habs N.toHyperreal_nonneg

/-- Ball characterization of `Group.AsymptoticConeRel`: `x ~_N y` iff `y` belongs to a hyperfinite
Cayley ball around `x` of radius `M` with `M / N` infinitesimal. -/
theorem asymptoticConeRel_iff_exists_mem_hyperCayleyBall (S : Set G) (N : Hypernat)
    (x y : Hyperext G) :
    AsymptoticConeRel S N x y ↔
      ∃ M : Hypernat, Hyperreal.IsInfinitesimal (M.toHyperreal / N.toHyperreal) ∧
        y ∈ hyperCayleyBall S x M := by
  refine ⟨fun h ↦ ⟨hyperCayleyDist S x y, (asymptoticConeRel_iff.mp h),
      mem_hyperCayleyBall_iff.mpr le_rfl⟩, ?_⟩
  rintro ⟨M, hM, hy⟩
  rw [asymptoticConeRel_iff]
  rw [mem_hyperCayleyBall_iff] at hy
  refine hM.of_abs_le ?_
  rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg),
    abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  exact div_le_div_of_nonneg_right (Hypernat.toHyperreal_le_iff.mpr hy) N.toHyperreal_nonneg

end AsymptoticConeRelation

/-! ### Asymptotic Cone Metric Space, Balls, and Internal Projections -/

section AsymptoticConeMetric

variable {G : Type*} [Group G]

/-- Predicate on `x : Hyperext G` asserting that its scaled word distance from the observation
center `g` at scale `N` is not infinite in `ℝ*`. -/
def IsFiniteScaledDist (S : Set G) (g : Hyperext G) (N : Hypernat) (x : Hyperext G) : Prop :=
  ¬ Hyperreal.IsInfinite ((hyperCayleyDist S x g).toHyperreal / N.toHyperreal)

/-- Unfolding identity for `Group.IsFiniteScaledDist`. -/
theorem isFiniteScaledDist_def (S : Set G) (g : Hyperext G) (N : Hypernat) (x : Hyperext G) :
    IsFiniteScaledDist S g N x =
      ¬ Hyperreal.IsInfinite ((hyperCayleyDist S x g).toHyperreal / N.toHyperreal) := by
  unfold IsFiniteScaledDist; rfl

/-- Characterization of `Group.IsFiniteScaledDist`. -/
@[simp, grind =]
theorem isFiniteScaledDist_iff {S : Set G} {g : Hyperext G} {N : Hypernat} {x : Hyperext G} :
    IsFiniteScaledDist S g N x ↔
      ¬ Hyperreal.IsInfinite ((hyperCayleyDist S x g).toHyperreal / N.toHyperreal) := by
  unfold IsFiniteScaledDist; rfl

/-- The observation center `g` has finite scaled distance from itself. -/
theorem isFiniteScaledDist_self (S : Set G) (g : Hyperext G) (N : Hypernat) :
    IsFiniteScaledDist S g N g := by
  rw [isFiniteScaledDist_iff, hyperCayleyDist_self, Hypernat.toHyperreal_zero, zero_div]
  exact Hyperreal.not_isInfinite_coe 0

/-- `Group.IsFiniteScaledDist` is preserved along `Group.AsymptoticConeRel`. -/
theorem IsFiniteScaledDist.of_asymptoticConeRel {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {N : Hypernat} {x y : Hyperext G}
    (hxy : AsymptoticConeRel S N x y) (hx : IsFiniteScaledDist S g N x) :
    IsFiniteScaledDist S g N y := by
  rw [asymptoticConeRel_iff] at hxy
  rw [isFiniteScaledDist_iff] at hx ⊢
  have htri : (hyperCayleyDist S y g).toHyperreal / N.toHyperreal ≤
      (hyperCayleyDist S y x).toHyperreal / N.toHyperreal +
        (hyperCayleyDist S x g).toHyperreal / N.toHyperreal := by
    rw [← add_div, ← Hypernat.toHyperreal_add]
    exact div_le_div_of_nonneg_right
      (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS y x g))
      N.toHyperreal_nonneg
  have hyx : Hyperreal.IsInfinitesimal ((hyperCayleyDist S y x).toHyperreal / N.toHyperreal) := by
    rwa [hyperCayleyDist_comm hS]
  have hsum := not_isInfinite_add (not_isInfinite_of_isInfinitesimal hyx) hx
  intro hy_inf
  rw [Hyperreal.isInfinite_def] at hsum hy_inf
  push Not at hsum
  rcases hsum with ⟨r, hr⟩
  have hle : |(hyperCayleyDist S y g).toHyperreal / N.toHyperreal| ≤ (r : ℝ*) := by
    rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
    exact htri.trans ((le_abs_self _).trans hr)
  exact (hy_inf r).not_ge hle

/-- Invariance of `Group.IsFiniteScaledDist` under `Group.AsymptoticConeRel`. -/
theorem isFiniteScaledDist_iff_of_asymptoticConeRel {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {N : Hypernat} {x y : Hyperext G} (hxy : AsymptoticConeRel S N x y) :
    IsFiniteScaledDist S g N x ↔ IsFiniteScaledDist S g N y :=
  ⟨fun hx ↦ hx.of_asymptoticConeRel hS hxy,
    fun hy ↦ hy.of_asymptoticConeRel hS (by
      rw [asymptoticConeRel_iff] at hxy ⊢
      rwa [hyperCayleyDist_comm hS])⟩

/-- Generator independence of `Group.IsFiniteScaledDist` across `IsFiniteSymmGenSet`. -/
theorem isFiniteScaledDist_iff_of_isFiniteSymmGenSet {S₁ S₂ : Set G}
    (hS₁ : IsFiniteSymmGenSet S₁) (hS₂ : IsFiniteSymmGenSet S₂)
    (g : Hyperext G) (N : Hypernat) (x : Hyperext G) :
    IsFiniteScaledDist S₁ g N x ↔ IsFiniteScaledDist S₂ g N x := by
  have imp_of : ∀ {A B : Set G}, IsFiniteSymmGenSet A → IsFiniteSymmGenSet B →
      IsFiniteScaledDist A g N x → IsFiniteScaledDist B g N x := by
    intro A B hA hB hfin
    rw [isFiniteScaledDist_iff] at hfin ⊢
    obtain ⟨K, _, hle⟩ := exists_cayleyWordDist_le_mul hA hB
    have hhyp := Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_le_mul_of_le hle x g)
    rw [Hypernat.toHyperreal_mul, Hypernat.toHyperreal_natCast] at hhyp
    have hKcast : ((K : ℝ) : ℝ*) = (K : ℝ*) := map_natCast Hyperreal.coeRingHom K
    have hdiv : (hyperCayleyDist B x g).toHyperreal / N.toHyperreal ≤
        ((K : ℝ) : ℝ*) * ((hyperCayleyDist A x g).toHyperreal / N.toHyperreal) := by
      rw [hKcast, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hhyp N.toHyperreal_nonneg
    have hprod := not_isInfinite_mul (Hyperreal.not_isInfinite_coe K) hfin
    intro hBinf
    rw [Hyperreal.isInfinite_def] at hprod hBinf
    push Not at hprod
    rcases hprod with ⟨r, hr⟩
    have hle_r : |(hyperCayleyDist B x g).toHyperreal / N.toHyperreal| ≤ (r : ℝ*) := by
      rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
      exact hdiv.trans ((le_abs_self _).trans hr)
    exact (hBinf r).not_ge hle_r
  exact ⟨imp_of hS₁ hS₂, imp_of hS₂ hS₁⟩

/-- Every element of `hyperCayleyBall S g M` has finite scaled distance at scale `N` whenever
`M / N` is not infinite. -/
theorem isFiniteScaledDist_of_mem_hyperCayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {M N : Hypernat}
    (hMN : ¬ Hyperreal.IsInfinite (M.toHyperreal / N.toHyperreal))
    {x : Hyperext G} (hx : x ∈ hyperCayleyBall S g M) :
    IsFiniteScaledDist S g N x := by
  rw [mem_hyperCayleyBall_iff] at hx
  rw [isFiniteScaledDist_iff, hyperCayleyDist_comm hS]
  rw [Hyperreal.isInfinite_def] at hMN
  push Not at hMN
  rcases hMN with ⟨r, hr⟩
  refine Hyperreal.not_isInfinite_of_le_coe (r := r) ?_
  rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  exact (div_le_div_of_nonneg_right (Hypernat.toHyperreal_le_iff.mpr hx)
    N.toHyperreal_nonneg).trans ((le_abs_self _).trans hr)

private lemma not_isInfinite_pair_dist {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {N : Hypernat}
    {x y : Hyperext G} (hx : IsFiniteScaledDist S g N x) (hy : IsFiniteScaledDist S g N y) :
    ¬ Hyperreal.IsInfinite ((hyperCayleyDist S x y).toHyperreal / N.toHyperreal) := by
  rw [isFiniteScaledDist_iff] at hx hy
  have htri : (hyperCayleyDist S x y).toHyperreal / N.toHyperreal ≤
      (hyperCayleyDist S x g).toHyperreal / N.toHyperreal +
        (hyperCayleyDist S y g).toHyperreal / N.toHyperreal := by
    rw [hyperCayleyDist_comm hS y g, ← add_div, ← Hypernat.toHyperreal_add]
    exact div_le_div_of_nonneg_right
      (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS x g y))
      N.toHyperreal_nonneg
  have hsum := not_isInfinite_add hx hy
  rw [Hyperreal.isInfinite_def] at hsum
  push Not at hsum
  rcases hsum with ⟨r, hr⟩
  refine Hyperreal.not_isInfinite_of_le_coe (r := r) ?_
  rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
  exact htri.trans ((le_abs_self _).trans hr)

/-- Setoid on `{x : Hyperext G // IsFiniteScaledDist S g N x}` induced by
`Group.AsymptoticConeRel S N`. -/
def asymptoticConeSubSetoid (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    Setoid {x : Hyperext G // IsFiniteScaledDist S g N x} :=
  (asymptoticConeSetoid S hS N hN).comap Subtype.val

/-- Equivalence characterization for `Group.asymptoticConeSubSetoid`. -/
theorem asymptoticConeSubSetoid_equiv (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (x y : {x : Hyperext G // IsFiniteScaledDist S g N x}) :
    @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (asymptoticConeSubSetoid S hS g N hN)) x y ↔
      AsymptoticConeRel S N x.1 y.1 := by
  unfold asymptoticConeSubSetoid asymptoticConeSetoid; rfl

end AsymptoticConeMetric

/-- The sequential asymptotic cone $\mathrm{Cone}_\omega(G, (g_i), (n_i))$ of `G` with respect to
finite symmetric generating set `S`, observation center `g : Hyperext G`, and infinite scale
`N : Hypernat` along `Filter.hyperfilter ℕ`. -/
structure AsymptoticCone.{u} {G : Type u} [Group G] (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) : Type u where
  /-- Construct an element of `AsymptoticCone` from its quotient class. -/
  ofQuot ::
  /-- Underlying quotient element of `AsymptoticCone`. -/
  toQuot : Quotient (asymptoticConeSubSetoid S hS g N hN)

namespace AsymptoticCone

section ConeAPI

/-- Quotient projection onto `Group.AsymptoticCone S hS g N hN`. -/
def mk.{u} {G : Type u} [Group G] {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    (x : {x : Hyperext G // IsFiniteScaledDist S g N x}) :
    AsymptoticCone S hS g N hN :=
  ⟨Quotient.mk (asymptoticConeSubSetoid S hS g N hN) x⟩

/-- Underlying quotient evaluation of `AsymptoticCone.mk`. -/
@[simp, grind =]
theorem toQuot_mk.{u} {G : Type u} [Group G] {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    (x : {x : Hyperext G // IsFiniteScaledDist S g N x}) :
    (mk (hS := hS) (hN := hN) x).toQuot =
      Quotient.mk (asymptoticConeSubSetoid S hS g N hN) x := by
  unfold mk; rfl

section WithGroup
variable {G : Type*} [Group G]

/-- Surjectivity of `AsymptoticCone.mk`. -/
theorem surjective_mk {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N} :
    Function.Surjective (mk (S := S) (hS := hS) (g := g) (N := N) (hN := hN)) := by
  unfold mk
  rintro ⟨q⟩
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  exact ⟨x, rfl⟩

/-- Quotient induction principle for `Group.AsymptoticCone`. -/
theorem ind {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    {P : AsymptoticCone S hS g N hN → Prop}
    (h : ∀ x : {x : Hyperext G // IsFiniteScaledDist S g N x}, P (mk x))
    (p : AsymptoticCone S hS g N hN) : P p := by
  unfold mk at h
  rcases p with ⟨q⟩
  exact @Quotient.ind _ _ (fun q ↦ P ⟨q⟩) h q

/-- Equality of classes in `Group.AsymptoticCone` iff `Group.AsymptoticConeRel S N`. -/
@[simp, grind =]
theorem mk_eq_mk_iff {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    {x y : {x : Hyperext G // IsFiniteScaledDist S g N x}} :
    mk (hS := hS) (hN := hN) x = mk y ↔ AsymptoticConeRel S N x.1 y.1 := by
  unfold mk
  rw [ofQuot.injEq, Quotient.eq]
  exact asymptoticConeSubSetoid_equiv S hS g N hN x y

/-- Canonical basepoint `[g]` of `Group.AsymptoticCone S hS g N hN`. -/
def basepoint (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    AsymptoticCone S hS g N hN :=
  mk ⟨g, isFiniteScaledDist_self S g N⟩

/-- Unfolding identity for `Group.AsymptoticCone.basepoint`. -/
theorem basepoint_def (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    basepoint S hS g N hN = mk ⟨g, isFiniteScaledDist_self S g N⟩ := by
  unfold basepoint; rfl

/-- `Group.AsymptoticCone` is inhabited by `AsymptoticCone.basepoint`. -/
instance instInhabited (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    Inhabited (AsymptoticCone S hS g N hN) :=
  ⟨basepoint S hS g N hN⟩

/-- Standard part of scaled Cayley distance is invariant under `Group.AsymptoticConeRel`. -/
theorem stdPart_hyperCayleyDist_div_congr {S : Set G} (hS : IsFiniteSymmGenSet S)
    {g : Hyperext G} {N : Hypernat}
    {x x' y y' : {x : Hyperext G // IsFiniteScaledDist S g N x}}
    (hx : AsymptoticConeRel S N x.1 x'.1) (hy : AsymptoticConeRel S N y.1 y'.1) :
    ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal) =
      ArchimedeanClass.stdPart ((hyperCayleyDist S x'.1 y'.1).toHyperreal / N.toHyperreal) := by
  have hfin1 := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS x.2 y.2)
  have hfin2 := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS x'.2 y'.2)
  have hdiff1 := isInfinitesimal_abs_sub_div_of_asymptoticConeRel hS hx y.1
  have hdiff2 := isInfinitesimal_abs_sub_div_of_asymptoticConeRel hS hy x'.1
  have hcomm1 : hyperCayleyDist S x'.1 y.1 = hyperCayleyDist S y.1 x'.1 :=
    hyperCayleyDist_comm hS _ _
  have hcomm2 : hyperCayleyDist S x'.1 y'.1 = hyperCayleyDist S y'.1 x'.1 :=
    hyperCayleyDist_comm hS _ _
  have hinf : Hyperreal.IsInfinitesimal
      ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal -
        (hyperCayleyDist S x'.1 y'.1).toHyperreal / N.toHyperreal) := by
    refine (hdiff1.add hdiff2).of_abs_le ?_
    have hle : |(hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal -
          (hyperCayleyDist S x'.1 y'.1).toHyperreal / N.toHyperreal| ≤
        |(hyperCayleyDist S x.1 y.1).toHyperreal -
            (hyperCayleyDist S x'.1 y.1).toHyperreal| / N.toHyperreal +
          |(hyperCayleyDist S y.1 x'.1).toHyperreal -
              (hyperCayleyDist S y'.1 x'.1).toHyperreal| / N.toHyperreal := by
      rw [← add_div, ← sub_div, abs_div, abs_of_nonneg N.toHyperreal_nonneg, hcomm1, hcomm2]
      exact div_le_div_of_nonneg_right
        (abs_sub_le (hyperCayleyDist S x.1 y.1).toHyperreal
          (hyperCayleyDist S y.1 x'.1).toHyperreal
          (hyperCayleyDist S y'.1 x'.1).toHyperreal)
        N.toHyperreal_nonneg
    exact hle.trans (le_abs_self _)
  have hzero := Hyperreal.stdPart_eq_zero_of_isInfinitesimal hinf
  rw [ArchimedeanClass.stdPart_sub hfin1 hfin2, sub_eq_zero] at hzero
  exact hzero

/-- Canonical `MetricSpace` structure on `Group.AsymptoticCone S hS g N hN` with distance
$\mathrm{st}(d_S(x, y) / N)$. -/
noncomputable instance instMetricSpace (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N) :
    MetricSpace (AsymptoticCone S hS g N hN) where
  dist p q := Quotient.lift₂
    (fun x y : {x : Hyperext G // IsFiniteScaledDist S g N x} ↦
      ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal))
    (fun _ _ _ _ hx hy ↦ stdPart_hyperCayleyDist_div_congr hS
      ((asymptoticConeSubSetoid_equiv S hS g N hN _ _).mp hx)
      ((asymptoticConeSubSetoid_equiv S hS g N hN _ _).mp hy))
    p.toQuot q.toQuot
  dist_self p := by
    rcases p with ⟨p⟩
    induction p using Quotient.ind with | _ x =>
    change ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 x.1).toHyperreal / N.toHyperreal) = 0
    simp
  dist_comm p q := by
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    induction p using Quotient.ind with | _ x =>
    induction q using Quotient.ind with | _ y =>
    change ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal) =
      ArchimedeanClass.stdPart ((hyperCayleyDist S y.1 x.1).toHyperreal / N.toHyperreal)
    rw [hyperCayleyDist_comm hS]
  dist_triangle p q r := by
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rcases r with ⟨r⟩
    induction p using Quotient.ind with | _ x =>
    induction q using Quotient.ind with | _ y =>
    induction r using Quotient.ind with | _ z =>
    change ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 z.1).toHyperreal / N.toHyperreal) ≤
      ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal) +
        ArchimedeanClass.stdPart ((hyperCayleyDist S y.1 z.1).toHyperreal / N.toHyperreal)
    have hxz := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS x.2 z.2)
    have hxy := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS x.2 y.2)
    have hyz := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS y.2 z.2)
    have hsum := mk_nonneg_iff_not_isInfinite.mpr
      (not_isInfinite_add (not_isInfinite_pair_dist hS x.2 y.2)
        (not_isInfinite_pair_dist hS y.2 z.2))
    have htri : (hyperCayleyDist S x.1 z.1).toHyperreal / N.toHyperreal ≤
        (hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal +
          (hyperCayleyDist S y.1 z.1).toHyperreal / N.toHyperreal := by
      rw [← add_div, ← Hypernat.toHyperreal_add]
      exact div_le_div_of_nonneg_right
        (Hypernat.toHyperreal_le_iff.mpr (hyperCayleyDist_triangle hS x.1 y.1 z.1))
        N.toHyperreal_nonneg
    rw [← ArchimedeanClass.stdPart_add hxy hyz]
    exact ArchimedeanClass.stdPart_monotoneOn hxz hsum htri
  eq_of_dist_eq_zero {p q} h0 := by
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    induction p using Quotient.ind with | _ x =>
    induction q using Quotient.ind with | _ y =>
    have hfin := not_isInfinite_pair_dist hS x.2 y.2
    have hinf : Hyperreal.IsInfinitesimal
        ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal) :=
      (Hyperreal.isInfinitesimal_iff_stdPart_eq_zero hfin).mpr h0
    congr 1
    exact Quotient.sound ((asymptoticConeSubSetoid_equiv S hS g N hN _ _).mpr
      (asymptoticConeRel_iff.mpr hinf))

/-- Distance formula on quotient representatives in `Group.AsymptoticCone`. -/
@[simp, grind =]
theorem dist_mk {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    (x y : {x : Hyperext G // IsFiniteScaledDist S g N x}) :
    dist (mk (hS := hS) (hN := hN) x) (mk y) =
      ArchimedeanClass.stdPart ((hyperCayleyDist S x.1 y.1).toHyperreal / N.toHyperreal) := by
  unfold instMetricSpace mk
  rfl

/-- Set projection from `Set (Hyperext G)` into `Set (AsymptoticCone S hS g N hN)`. -/
def projSet (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (E : Set (Hyperext G)) : Set (AsymptoticCone S hS g N hN) :=
  {p | ∃ (x : Hyperext G) (hx : IsFiniteScaledDist S g N x), x ∈ E ∧ mk ⟨x, hx⟩ = p}

/-- Unfolding identity for `Group.AsymptoticCone.projSet`. -/
theorem projSet_def (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (E : Set (Hyperext G)) :
    projSet S hS g N hN E =
      {p | ∃ (x : Hyperext G) (hx : IsFiniteScaledDist S g N x), x ∈ E ∧ mk ⟨x, hx⟩ = p} := by
  unfold projSet; rfl

/-- Membership characterization for `Group.AsymptoticCone.projSet`. -/
@[simp, grind =]
theorem mem_projSet_iff {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    {E : Set (Hyperext G)} {p : AsymptoticCone S hS g N hN} :
    p ∈ projSet S hS g N hN E ↔
      ∃ (x : Hyperext G) (hx : IsFiniteScaledDist S g N x), x ∈ E ∧ mk ⟨x, hx⟩ = p := by
  unfold projSet; rfl

/-- Set preimage from `Set (AsymptoticCone S hS g N hN)` into `Set (Hyperext G)`. -/
def preimageSet (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (A : Set (AsymptoticCone S hS g N hN)) : Set (Hyperext G) :=
  {x | ∃ hx : IsFiniteScaledDist S g N x, mk ⟨x, hx⟩ ∈ A}

/-- Unfolding identity for `Group.AsymptoticCone.preimageSet`. -/
theorem preimageSet_def (S : Set G) (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    (A : Set (AsymptoticCone S hS g N hN)) :
    preimageSet S hS g N hN A = {x | ∃ hx : IsFiniteScaledDist S g N x, mk ⟨x, hx⟩ ∈ A} := by
  unfold preimageSet; rfl

/-- Membership characterization for `Group.AsymptoticCone.preimageSet`. -/
@[simp, grind =]
theorem mem_preimageSet_iff {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    {A : Set (AsymptoticCone S hS g N hN)} {x : Hyperext G} :
    x ∈ preimageSet S hS g N hN A ↔
      ∃ hx : IsFiniteScaledDist S g N x, mk ⟨x, hx⟩ ∈ A := by
  unfold preimageSet; rfl

/-- **Closed-Ball Representation in the Asymptotic Cone**: for any `x : Hyperext G` with finite
scaled distance and any `r : ℝ` with `0 ≤ r`, the closed ball around `mk ⟨x, hx⟩` of radius `r` is
the projection of `hyperCayleyBall S x (hyperNatFloor ((r : ℝ*) * N.toHyperreal))`. -/
theorem closedBall_mk_eq_projSet {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    {x : Hyperext G} (hx : IsFiniteScaledDist S g N x) {r : ℝ} (hr : 0 ≤ r) :
    Metric.closedBall (mk (hS := hS) (hN := hN) ⟨x, hx⟩) r =
      projSet S hS g N hN (hyperCayleyBall S x (hyperNatFloor ((r : ℝ*) * N.toHyperreal))) := by
  let M : Hypernat := hyperNatFloor ((r : ℝ*) * N.toHyperreal)
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hM_le : M.toHyperreal ≤ (r : ℝ*) * N.toHyperreal :=
    toHyperreal_hyperNatFloor_le (mul_nonneg (Hyperreal.coe_nonneg.mpr hr) N.toHyperreal_nonneg)
  ext p
  constructor
  · intro hp
    rcases surjective_mk p with ⟨⟨y, hy⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_comm, dist_mk] at hp
    rcases Hyperext.ofSeq_surjective x with ⟨fx, hfx⟩
    rcases Hyperext.ofSeq_surjective y with ⟨fy, hfy⟩
    rcases Hyperext.ofSeq_surjective N with ⟨fN, hfN⟩
    choose fw hfwS hfw_len hfw_prod using fun i ↦ exists_word_of_cayleyWordDist hS (fx i) (fy i)
    let k : ℕ → ℕ := fun i ↦ min (cayleyWordDist S (fx i) (fy i)) ⌊r * (fN i : ℝ)⌋₊
    let fy' : ℕ → G := fun i ↦ fx i * ((fw i).take (k i)).prod
    let y' : Hyperext G := Hyperext.ofSeq fy'
    have hy'_ball : y' ∈ hyperCayleyBall S x M := by
      subst hfx hfN
      have hM_eq : M = Hyperext.ofSeq (fun i ↦ ⌊r * (fN i : ℝ)⌋₊) := by
        change hyperNatFloor ((r : ℝ*) * Hypernat.toHyperreal (Hyperext.ofSeq fN)) = _
        have hmul : (r : ℝ*) * Hypernat.toHyperreal (Hyperext.ofSeq fN) =
            Hyperreal.ofSeq (fun i ↦ r * (fN i : ℝ)) := by
          rw [Hypernat.toHyperreal_ofSeq]
          rfl
        rw [hmul, hyperNatFloor_ofSeq]
      rw [hM_eq, mem_hyperCayleyBall_iff, hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
      refine Filter.Eventually.of_forall fun i ↦ ?_
      have htakeS : ∀ s ∈ (fw i).take (k i), s ∈ S :=
        fun s hs ↦ hfwS i s (List.mem_of_mem_take hs)
      have hprod_i : (fx i)⁻¹ * fy' i = ((fw i).take (k i)).prod := inv_mul_cancel_left _ _
      exact (cayleyWordDist_le_of_word htakeS hprod_i).trans
        ((List.length_take).le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hrel_y'y : AsymptoticConeRel S N y' y := by
      rw [asymptoticConeRel_iff, Hyperreal.isInfinitesimal_def]
      intro δ hδ
      have hfin_xy := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS hx hy)
      have hlt_xy : (hyperCayleyDist S x y).toHyperreal / N.toHyperreal <
          ((r + δ / 2 : ℝ) : ℝ*) :=
        ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hfin_xy (by linarith)
      have hlt_inv : |N.toHyperreal⁻¹| < ((δ / 2 : ℝ) : ℝ*) :=
        (Hyperreal.isInfinitesimal_def _).mp hN.inv_toHyperreal_infinitesimal (δ / 2) (half_pos hδ)
      rw [abs_of_pos (inv_pos.mpr hNpos)] at hlt_inv
      have hN0 : (0 : Hypernat) < N := by simpa using (Hypernat.isInfinite_def N).mp hN 0
      subst hfx hfy hfN
      rw [hyperCayleyDist_ofSeq, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq] at hlt_xy ⊢
      rw [Hypernat.toHyperreal_ofSeq] at hlt_inv
      have hdiv_ev : ∀ᶠ i in hyperfilter ℕ,
          (cayleyWordDist S (fx i) (fy i) : ℝ) / (fN i : ℝ) < r + δ / 2 :=
        Hyperreal.ofSeq_lt_ofSeq.mp hlt_xy
      have hinv_ev : ∀ᶠ i in hyperfilter ℕ, (fN i : ℝ)⁻¹ < δ / 2 :=
        Hyperreal.ofSeq_lt_ofSeq.mp hlt_inv
      have hpos_ev : ∀ᶠ i in hyperfilter ℕ, 0 < fN i := by
        rw [← hypernat_ofSeq_zero, Hyperext.ofSeq_def, Hyperext.ofSeq_def,
          Filter.Germ.coe_lt] at hN0
        exact hN0
      rw [abs_of_nonneg (div_nonneg (Hyperreal.ofSeq_le_ofSeq.mpr
        (Filter.Eventually.of_forall fun i ↦ Nat.cast_nonneg _))
        (Hyperreal.ofSeq_le_ofSeq.mpr
          (Filter.Eventually.of_forall fun i ↦ Nat.cast_nonneg _)))]
      refine Hyperreal.ofSeq_lt_ofSeq.mpr
        (((hdiv_ev.and hinv_ev).and hpos_ev).mono fun i ⟨⟨hdi, hini⟩, hpi⟩ ↦ ?_)
      have hfNi_pos : (0 : ℝ) < (fN i : ℝ) := Nat.cast_pos.mpr hpi
      have hdrop_dist : cayleyWordDist S (fy' i) (fy i) ≤
          cayleyWordDist S (fx i) (fy i) - k i := by
        have hdropS : ∀ s ∈ (fw i).drop (k i), s ∈ S :=
          fun s hs ↦ hfwS i s (List.mem_of_mem_drop hs)
        have hsplit : ((fw i).take (k i)).prod * ((fw i).drop (k i)).prod = (fx i)⁻¹ * fy i := by
          rw [← List.prod_append, List.take_append_drop, hfw_prod i]
        have hprod_drop : (fy' i)⁻¹ * fy i = ((fw i).drop (k i)).prod := by
          have hfy_eq : fy i = fx i * (((fw i).take (k i)).prod * ((fw i).drop (k i)).prod) :=
            eq_mul_of_inv_mul_eq hsplit.symm
          dsimp only [fy']
          rw [hfy_eq]
          group
        refine (cayleyWordDist_le_of_word hdropS hprod_drop).trans ?_
        rw [List.length_drop, hfw_len i]
      by_cases hle_k : cayleyWordDist S (fx i) (fy i) ≤ ⌊r * (fN i : ℝ)⌋₊
      · have hk_eq : k i = cayleyWordDist S (fx i) (fy i) := min_eq_left hle_k
        have hd0 : cayleyWordDist S (fy' i) (fy i) = 0 := by omega
        simp [hd0, hδ]
      · push Not at hle_k
        have hk_eq : k i = ⌊r * (fN i : ℝ)⌋₊ := min_eq_right hle_k.le
        have hfl : r * (fN i : ℝ) - 1 < (k i : ℝ) := by
          rw [hk_eq]
          linarith [Nat.lt_floor_add_one (r * (fN i : ℝ))]
        have hnum : (cayleyWordDist S (fy' i) (fy i) : ℝ) ≤
            (cayleyWordDist S (fx i) (fy i) : ℝ) - r * (fN i : ℝ) + 1 := by
          have hcast : ((cayleyWordDist S (fx i) (fy i) - k i : ℕ) : ℝ) =
              (cayleyWordDist S (fx i) (fy i) : ℝ) - (k i : ℝ) := Nat.cast_sub (min_le_left _ _)
          have hle_cast : (cayleyWordDist S (fy' i) (fy i) : ℝ) ≤
              ((cayleyWordDist S (fx i) (fy i) - k i : ℕ) : ℝ) := by exact_mod_cast hdrop_dist
          linarith
        calc (cayleyWordDist S (fy' i) (fy i) : ℝ) / (fN i : ℝ)
            ≤ ((cayleyWordDist S (fx i) (fy i) : ℝ) - r * (fN i : ℝ) + 1) / (fN i : ℝ) :=
              div_le_div_of_nonneg_right hnum hfNi_pos.le
          _ = (cayleyWordDist S (fx i) (fy i) : ℝ) / (fN i : ℝ) - r + (fN i : ℝ)⁻¹ := by
              field_simp [hfNi_pos.ne']
          _ < (r + δ / 2) - r + δ / 2 := by linarith
          _ = δ := by ring
    have hy'_fin : IsFiniteScaledDist S g N y' :=
      hy.of_asymptoticConeRel hS ((equivalence_asymptoticConeRel hS hN).symm hrel_y'y)
    exact ⟨y', hy'_fin, hy'_ball, mk_eq_mk_iff.mpr hrel_y'y⟩
  · rintro ⟨y, hy, hyM, rfl⟩
    rw [mem_hyperCayleyBall_iff] at hyM
    rw [Metric.mem_closedBall, dist_comm, dist_mk]
    have hfin := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS hx hy)
    have hle : (hyperCayleyDist S x y).toHyperreal / N.toHyperreal ≤ (r : ℝ*) := by
      rw [div_le_iff₀ hNpos]
      exact (Hypernat.toHyperreal_le_iff.mpr hyM).trans hM_le
    exact ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom hfin hle

/-- **Open-Ball Exhaustion by Closed Balls**: for `0 < r`, every open ball in `AsymptoticCone` is
the countable increasing union of closed balls of radii `(1 - 1 / (n + 1)) * r`. -/
theorem ball_eq_iUnion_closedBall {S : Set G} {hS : IsFiniteSymmGenSet S}
    {g : Hyperext G} {N : Hypernat} {hN : Hypernat.IsInfinite N}
    (p : AsymptoticCone S hS g N hN) {r : ℝ} (hr : 0 < r) :
    Metric.ball p r = ⋃ n : ℕ, Metric.closedBall p ((1 - 1 / (n + 1 : ℝ)) * r) := by
  ext q
  simp only [Metric.mem_ball, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · intro hlt
    obtain ⟨n, hn⟩ := exists_nat_ge (r / (r - dist q p))
    refine ⟨n, ?_⟩
    have hpos_n : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hpos_sub : 0 < r - dist q p := sub_pos.mpr hlt
    have hdiv : r / (n + 1 : ℝ) ≤ r - dist q p := by
      rw [div_le_iff₀ hpos_n]
      nlinarith [(div_le_iff₀ hpos_sub).mp hn]
    have heq : (1 - 1 / (n + 1 : ℝ)) * r = r - r / (n + 1 : ℝ) := by ring
    linarith
  · rintro ⟨n, hle⟩
    have hlt_one : 1 - 1 / (n + 1 : ℝ) < 1 := by
      have : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    exact hle.trans_lt (by simpa using mul_lt_mul_of_pos_right hlt_one hr)

private lemma exists_least_dist_of_isInternal {S : Set G}
    {E : Set (Hyperext G)} (hE : Hyperext.IsInternal E) (hne : E.Nonempty) (x : Hyperext G) :
    ∃ y₀ ∈ E, ∀ y ∈ E, hyperCayleyDist S x y₀ ≤ hyperCayleyDist S x y := by
  obtain ⟨SE, rfl⟩ := Hyperext.isInternal_def E |>.mp hE
  rcases Hyperext.ofSeq_surjective x with ⟨fx, rfl⟩
  let D : Set Hypernat := {M : Hypernat | ∃ y ∈ Hyperext.internalSet SE,
    hyperCayleyDist S (Hyperext.ofSeq fx) y ≤ M}
  have hD_int : Hyperext.IsInternal D := by
    refine Hyperext.isInternal_def D |>.mpr
      ⟨fun i ↦ {m : ℕ | ∃ b ∈ SE i, cayleyWordDist S (fx i) b ≤ m}, ?_⟩
    ext M
    rcases Hyperext.ofSeq_surjective M with ⟨fM, rfl⟩
    rw [Hyperext.mem_internalSet_ofSeq]
    constructor
    · rintro ⟨y, hyE, hle⟩
      rcases Hyperext.ofSeq_surjective y with ⟨fy, rfl⟩
      rw [Hyperext.mem_internalSet_ofSeq] at hyE
      rw [hyperCayleyDist_ofSeq, hypernat_ofSeq_le] at hle
      exact (hyE.and hle).mono fun i ⟨hiE, hiM⟩ ↦ ⟨fy i, hiE, hiM⟩
    · intro hev
      classical
      let fy : ℕ → G := fun i ↦
        if h : ∃ b ∈ SE i, cayleyWordDist S (fx i) b ≤ fM i then Classical.choose h else 1
      refine ⟨Hyperext.ofSeq fy, ?_, ?_⟩
      · rw [Hyperext.mem_internalSet_ofSeq]
        refine hev.mono fun i hi ↦ ?_
        have hi' : ∃ b ∈ SE i, cayleyWordDist S (fx i) b ≤ fM i := hi
        dsimp only [fy]
        split_ifs
        exact (Classical.choose_spec hi').1
      · rw [hyperCayleyDist_ofSeq, hypernat_ofSeq_le]
        refine hev.mono fun i hi ↦ ?_
        have hi' : ∃ b ∈ SE i, cayleyWordDist S (fx i) b ≤ fM i := hi
        dsimp only [fy]
        split_ifs
        exact (Classical.choose_spec hi').2
  rcases hne with ⟨y₁, hy₁⟩
  obtain ⟨M₀, ⟨y₀, hy₀E, hy₀M⟩, hleast⟩ :=
    Hypernat.exists_isLeast_of_isInternal hD_int ⟨hyperCayleyDist S _ y₁, y₁, hy₁, le_rfl⟩
  exact ⟨y₀, hy₀E, fun y hy ↦ hy₀M.trans (hleast ⟨y, hy, le_rfl⟩)⟩

/-- **Closedness of Bounded Internal Projections**: for any internal subset
`E ⊆ hyperCayleyBall S g K` with `K / N` non-infinite, `projSet S hS g N hN E` is closed in
`AsymptoticCone S hS g N hN`. -/
theorem isClosed_projSet_of_isInternal {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    {K : Hypernat} (hKN : ¬ Hyperreal.IsInfinite (K.toHyperreal / N.toHyperreal))
    {E : Set (Hyperext G)} (hE : Hyperext.IsInternal E) (hsub : E ⊆ hyperCayleyBall S g K) :
    IsClosed (projSet S hS g N hN E) := by
  by_cases hne : E.Nonempty
  · rw [← closure_subset_iff_isClosed]
    intro p hp
    rcases surjective_mk p with ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨y₀, hy₀E, hmin⟩ := exists_least_dist_of_isInternal (S := S) hE hne x
    have hy₀_fin : IsFiniteScaledDist S g N y₀ :=
      isFiniteScaledDist_of_mem_hyperCayleyBall hS hKN (hsub hy₀E)
    have hrel : AsymptoticConeRel S N x y₀ := by
      rw [asymptoticConeRel_iff, Hyperreal.isInfinitesimal_def]
      intro δ hδ
      obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
      have hk_lt : 1 / (k + 1 : ℝ) < δ := by
        have hpos_k : (0 : ℝ) < (k + 1 : ℝ) := by positivity
        rw [div_lt_iff₀ hpos_k]
        have h1 : δ⁻¹ < (k + 1 : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
        have h2 := mul_lt_mul_of_pos_left h1 hδ
        rw [mul_inv_cancel₀ hδ.ne'] at h2
        exact h2
      obtain ⟨q, hqE, hdq⟩ := Metric.mem_closure_iff.mp hp (1 / (k + 1 : ℝ)) (by positivity)
      rcases hqE with ⟨yk, hyk_fin, hykE, rfl⟩
      rw [dist_mk] at hdq
      have hfin_k := mk_nonneg_iff_not_isInfinite.mpr (not_isInfinite_pair_dist hS hx hyk_fin)
      have hlt_k : (hyperCayleyDist S x yk).toHyperreal / N.toHyperreal <
          ((1 / (k + 1 : ℝ) : ℝ) : ℝ*) :=
        ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom hfin_k hdq
      rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
      exact (div_le_div_of_nonneg_right (Hypernat.toHyperreal_le_iff.mpr (hmin yk hykE))
        N.toHyperreal_nonneg).trans_lt (hlt_k.trans (Hyperreal.coe_lt_coe.mpr hk_lt))
    exact ⟨y₀, hy₀_fin, hy₀E, mk_eq_mk_iff.mpr ((equivalence_asymptoticConeRel hS hN).symm hrel)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    have hempty : projSet S hS g N hN ∅ = ∅ := by ext p; simp
    rw [hempty]
    exact isClosed_empty

/-- Countable internal intersection formula for the preimage of `projSet S hS g N hN E` inside
`hyperCayleyBall S g N` when `E ⊆ hyperCayleyBall S g K` is internal and `K / N` is finite. -/
theorem preimageSet_projSet_inter_hyperCayleyBall {S : Set G} (hS : IsFiniteSymmGenSet S)
    (g : Hyperext G) (N : Hypernat) (hN : Hypernat.IsInfinite N)
    {K : Hypernat} (hKN : ¬ Hyperreal.IsInfinite (K.toHyperreal / N.toHyperreal))
    {E : Set (Hyperext G)} (hE : Hyperext.IsInternal E) (hsub : E ⊆ hyperCayleyBall S g K) :
    preimageSet S hS g N hN (projSet S hS g N hN E) ∩ hyperCayleyBall S g N =
      ⋂ k : ℕ,
        {x ∈ hyperCayleyBall S g N |
          ∃ y ∈ E,
            hyperCayleyDist S x y ≤ hyperNatFloor ((1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal)} := by
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  ext x
  simp only [Set.mem_inter_iff, mem_preimageSet_iff, mem_projSet_iff, Set.mem_iInter,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, y, hy, hyE, heq⟩, hxN⟩ k
    refine ⟨hxN, y, hyE, ?_⟩
    have hrel : AsymptoticConeRel S N x y :=
      (equivalence_asymptoticConeRel hS hN).symm (mk_eq_mk_iff.mp heq)
    rw [asymptoticConeRel_iff, Hyperreal.isInfinitesimal_def] at hrel
    have hlt := hrel (1 / (k + 1 : ℝ)) (by positivity)
    rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg),
      div_lt_iff₀ hNpos] at hlt
    have hcast_k : ((1 / (k + 1 : ℝ) : ℝ) : ℝ*) = (1 / (k + 1 : ℝ) : ℝ*) := by
      push_cast; rfl
    rw [hcast_k] at hlt
    have hnonneg_k : (0 : ℝ*) ≤ (1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal := by
      rw [← hcast_k]
      exact mul_nonneg (Hyperreal.coe_nonneg.mpr (by positivity)) N.toHyperreal_nonneg
    have hmem : y ∈ {z : Hyperext G |
        (hyperCayleyDist S x z).toHyperreal ≤ (1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal} := hlt.le
    rw [setOf_hyperCayleyDist_toHyperreal_le_of_nonneg S x hnonneg_k,
      mem_hyperCayleyBall_iff] at hmem
    exact hmem
  · intro hforall
    obtain ⟨hxN, y_zero, hy_zero, -⟩ := hforall 0
    have hNN : ¬ Hyperreal.IsInfinite (N.toHyperreal / N.toHyperreal) := by
      rw [div_self hNpos.ne']
      exact Hyperreal.not_isInfinite_coe 1
    have hx_fin : IsFiniteScaledDist S g N x :=
      isFiniteScaledDist_of_mem_hyperCayleyBall hS hNN hxN
    obtain ⟨y₀, hy₀E, hmin⟩ := exists_least_dist_of_isInternal (S := S) hE ⟨y_zero, hy_zero⟩ x
    have hy₀_fin : IsFiniteScaledDist S g N y₀ :=
      isFiniteScaledDist_of_mem_hyperCayleyBall hS hKN (hsub hy₀E)
    refine ⟨⟨hx_fin, y₀, hy₀_fin, hy₀E, mk_eq_mk_iff.mpr ?_⟩, hxN⟩
    apply (equivalence_asymptoticConeRel hS hN).symm
    rw [asymptoticConeRel_iff, Hyperreal.isInfinitesimal_def]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt δ⁻¹
    have hk_lt : 1 / (k + 1 : ℝ) < δ := by
      have hpos_k : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [div_lt_iff₀ hpos_k]
      have h1 : δ⁻¹ < (k + 1 : ℝ) := hk.trans (by exact_mod_cast Nat.lt_succ_self k)
      have h2 := mul_lt_mul_of_pos_left h1 hδ
      rw [mul_inv_cancel₀ hδ.ne'] at h2
      exact h2
    obtain ⟨-, yk, hykE, hyk_le⟩ := hforall k
    have hcast_k : ((1 / (k + 1 : ℝ) : ℝ) : ℝ*) = (1 / (k + 1 : ℝ) : ℝ*) := by
      push_cast; rfl
    have hnonneg_k : (0 : ℝ*) ≤ (1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal := by
      rw [← hcast_k]
      exact mul_nonneg (Hyperreal.coe_nonneg.mpr (by positivity)) N.toHyperreal_nonneg
    have hle_fl : (hyperNatFloor ((1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal)).toHyperreal ≤
        (1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal :=
      toHyperreal_hyperNatFloor_le hnonneg_k
    have hle_y₀ : (hyperCayleyDist S x y₀).toHyperreal ≤
        (1 / (k + 1 : ℝ) : ℝ*) * N.toHyperreal :=
      (Hypernat.toHyperreal_le_iff.mpr ((hmin yk hykE).trans hyk_le)).trans hle_fl
    rw [abs_of_nonneg (div_nonneg (Hypernat.toHyperreal_nonneg _) N.toHyperreal_nonneg)]
    have hdiv_le : (hyperCayleyDist S x y₀).toHyperreal / N.toHyperreal ≤
        ((1 / (k + 1 : ℝ) : ℝ) : ℝ*) := by
      rw [hcast_k, div_le_iff₀ hNpos]
      exact hle_y₀
    exact hdiv_le.trans_lt (Hyperreal.coe_lt_coe.mpr hk_lt)

/-! ### Non-Vacuity and Separation Witness on `Multiplicative ℤ` -/

private lemma cayleyWordDist_intSymmGenSet_nat (n : ℕ) :
    cayleyWordDist intSymmGenSet 1 (Multiplicative.ofAdd (n : ℤ)) = n := by
  rw [cayleyWordDist_def, inv_one, one_mul]
  refine le_antisymm ?_ ?_
  · apply cayleyWordLength_le_of_mem
    have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ n = Multiplicative.ofAdd (n : ℤ) :=
      Multiplicative.toAdd.injective (by simp)
    exact hpow ▸ Set.pow_mem_pow (mem_intSymmGenSet_iff.mpr (Or.inl rfl))
  · have hmem := isFiniteSymmGenSet_intSymmGenSet.mem_cayleyBall_cayleyWordLength
      (Multiplicative.ofAdd (n : ℤ))
    have hbd : ∀ k : ℕ, ∀ x : Multiplicative ℤ,
        x ∈ cayleyBall intSymmGenSet k → x.toAdd ≤ (k : ℤ) := by
      intro k x hx
      induction k generalizing x with
      | zero => rw [cayleyBall_zero, Set.mem_singleton_iff] at hx; subst hx; simp
      | succ k ih =>
        rw [cayleyBall_succ] at hx
        rcases hx with ⟨y, hy, s, hs, rfl⟩
        have hy_le := ih y hy
        have hs_le : s.toAdd ≤ 1 := by
          rcases mem_intSymmGenSet_iff.mp hs with rfl | rfl | rfl <;> simp
        rw [toAdd_mul, Nat.cast_add, Nat.cast_one]
        omega
    exact Int.ofNat_le.mp (hbd _ _ hmem)

/-- Non-vacuity and separation witness on `Multiplicative ℤ` at diagonal infinite scale
`N = Hyperext.ofSeq id`: there exist a distinct infinitesimally close representative `y ≠ 1`
projecting to `basepoint` and a diagonal representative `x` at exact cone distance `1` from
`basepoint`. -/
theorem int_unit_distance_and_infinitesimal_witness :
    let N : Hypernat := Hyperext.ofSeq id
    let hN : Hypernat.IsInfinite N := Hypernat.isInfinite_ofSeq_id
    ∃ x y : {z : Hyperext (Multiplicative ℤ) // IsFiniteScaledDist intSymmGenSet 1 N z},
      y.1 ≠ 1 ∧
      AsymptoticConeRel intSymmGenSet N 1 y.1 ∧
      mk (hS := isFiniteSymmGenSet_intSymmGenSet) (hN := hN) y =
        basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN ∧
      dist (basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN)
        (mk (hS := isFiniteSymmGenSet_intSymmGenSet) (hN := hN) x) = 1 ∧
      mk (hS := isFiniteSymmGenSet_intSymmGenSet) (hN := hN) x ∈
        Metric.closedBall (basepoint intSymmGenSet isFiniteSymmGenSet_intSymmGenSet 1 N hN) 1 := by
  intro N hN
  have h1_seq : (1 : Hyperext (Multiplicative ℤ)) = Hyperext.ofSeq (fun _ ↦ 1) := by
    rw [Hyperext.ofSeq_def]; rfl
  let y₀ : Hyperext (Multiplicative ℤ) :=
    Hyperext.ofSeq (fun _ ↦ Multiplicative.ofAdd ((1 : ℕ) : ℤ))
  let x₀ : Hyperext (Multiplicative ℤ) := Hyperext.ofSeq (fun n ↦ Multiplicative.ofAdd (n : ℤ))
  have hdy : hyperCayleyDist intSymmGenSet 1 y₀ = ((1 : ℕ) : Hypernat) := by
    rw [h1_seq, hyperCayleyDist_ofSeq, ← hypernat_ofSeq_natCast 1]
    simp only [cayleyWordDist_intSymmGenSet_nat 1]
  have hdx : hyperCayleyDist intSymmGenSet 1 x₀ = N := by
    rw [h1_seq, hyperCayleyDist_ofSeq]
    simp only [cayleyWordDist_intSymmGenSet_nat]
    rfl
  have hNpos : (0 : ℝ*) < N.toHyperreal := toHyperreal_pos_of_isInfinite hN
  have hy_rel : AsymptoticConeRel intSymmGenSet N 1 y₀ := by
    rw [asymptoticConeRel_iff, hdy, Hypernat.toHyperreal_natCast 1, Nat.cast_one, one_div]
    exact hN.inv_toHyperreal_infinitesimal
  have hy_fin : IsFiniteScaledDist intSymmGenSet 1 N y₀ :=
    (isFiniteScaledDist_self intSymmGenSet 1 N).of_asymptoticConeRel
      isFiniteSymmGenSet_intSymmGenSet hy_rel
  have hx_fin : IsFiniteScaledDist intSymmGenSet 1 N x₀ := by
    rw [isFiniteScaledDist_iff, hyperCayleyDist_comm isFiniteSymmGenSet_intSymmGenSet, hdx,
      div_self hNpos.ne']
    exact Hyperreal.not_isInfinite_coe 1
  refine ⟨⟨x₀, hx_fin⟩, ⟨y₀, hy_fin⟩, ?_, hy_rel, ?_, ?_, ?_⟩
  · intro heq
    change y₀ = 1 at heq
    rw [h1_seq, Hyperext.ofSeq_eq_ofSeq] at heq
    exact Filter.empty_notMem _ (heq.mono fun _ h ↦ by
      have := congrArg Multiplicative.toAdd h
      norm_num at this)
  · rw [basepoint_def, mk_eq_mk_iff]
    exact (equivalence_asymptoticConeRel isFiniteSymmGenSet_intSymmGenSet hN).symm hy_rel
  · rw [basepoint_def, dist_mk, hdx, div_self hNpos.ne']
    simp
  · rw [Metric.mem_closedBall, dist_comm, basepoint_def, dist_mk, hdx, div_self hNpos.ne']
    have h1 : ArchimedeanClass.stdPart (1 : ℝ*) = 1 := by simp
    linarith

end WithGroup

end ConeAPI

end AsymptoticCone

end Group

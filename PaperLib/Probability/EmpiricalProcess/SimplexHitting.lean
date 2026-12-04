module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Data.Rat.Init
import Mathlib.MeasureTheory.Measure.Real

/-!
# Coordinate Boxes, Simplex Hitting Sets, and Unconditional Rational Box Approximation

Core geometric infrastructure for empirical and population simplicial depth
$\mathrm{SD}_d(x; P) = P^{\otimes (d+1)}\{y \in E^{d+1} : x \in \mathrm{conv}\{y_0, \dots, y_d\}\}$
on $E = \mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):

1. **Coordinate boxes and simplex-hitting classes**: closed $\ell_\infty$ boxes
   `linftyCoordBox c r`, simplex-hitting families `simplexHittingSet d A` on $(d + 1)$-tuples,
   countable rational approximations `rationalSimplexBoxHits d`, full nonnegative-radius box hits
   `simplexAllBoxHits d`, U-statistic empirical simplicial depth `uSimplexDepth`, and population
   simplicial depth `popSimplexDepth`.
2. **Closedness and Borel measurability**: compactness of `linftyCoordBox c r` and projection of the
   compact standard $d$-simplex parameterizing `convexHull ℝ (Set.range y)` establish that every
   `simplexHittingSet d (linftyCoordBox c r)` is closed and hence Borel measurable.
3. **Unconditional countable dense reduction**: for **every** Borel probability measure $P$ on
   `EuclideanSpace ℝ (Fin d)` (with no atomlessness or continuity hypothesis), any finite sample
   of simplices $Z : \kappa \to (\mathrm{Fin}(d + 1) \to \mathbb{R}^d)$, any query point
   $x \in \mathbb{R}^d$, and any tolerance $\varepsilon > 0$, some member of
   `rationalSimplexBoxHits d` agrees identically with
   `simplexHittingSet d (linftyCoordBox x.ofLp 0)` on every $Z_i$ and approximates its
   $P^{\otimes (d+1)}$-measure within $\varepsilon$.

## Main declarations

- `ProbabilityTheory.linftyCoordBox`, `ProbabilityTheory.simplexHittingSet`,
  `ProbabilityTheory.rationalSimplexBoxHits`, `ProbabilityTheory.simplexAllBoxHits`,
  `ProbabilityTheory.uSimplexDepth`, `ProbabilityTheory.popSimplexDepth`: coordinate boxes,
  simplex-hitting families, countable rational reduction class, and empirical/population
  simplicial depth.
- `ProbabilityTheory.isClosed_simplexHittingSet_linftyCoordBox`,
  `ProbabilityTheory.measurableSet_of_mem_simplexAllBoxHits`,
  `ProbabilityTheory.measurableSet_of_mem_rationalSimplexBoxHits`: closedness and Borel
  measurability of simplex box-hitting sets.
- `ProbabilityTheory.exists_rationalSimplexBox_sample_and_measure_approx`: unconditional
  sample-and-measure approximation by `rationalSimplexBoxHits d`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Coordinate Boxes, Simplex Hitting Sets, and Simplicial Depth -/

section Definitions

/-- Closed $\ell_\infty$ coordinate box $\{z \in \mathbb{R}^d : \forall m,\, |z_m - c_m| \le r\}$
in `EuclideanSpace ℝ (Fin d)`. -/
def linftyCoordBox {d : ℕ} (c : Fin d → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | ∀ m : Fin d, |z.ofLp m - c m| ≤ r}

/-- Definitional expansion of `linftyCoordBox`. -/
lemma linftyCoordBox_def {d : ℕ} (c : Fin d → ℝ) (r : ℝ) :
    linftyCoordBox c r = {z : EuclideanSpace ℝ (Fin d) | ∀ m : Fin d, |z.ofLp m - c m| ≤ r} := rfl

/-- Membership characterization for `linftyCoordBox`. -/
@[simp, grind =] theorem mem_linftyCoordBox_iff {d : ℕ} {c : Fin d → ℝ} {r : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ linftyCoordBox c r ↔ ∀ m : Fin d, |z.ofLp m - c m| ≤ r := Iff.rfl

/-- `linftyCoordBox c 0` is the singleton `{WithLp.toLp 2 c}`. -/
@[simp] theorem linftyCoordBox_zero_eq_singleton {d : ℕ} (c : Fin d → ℝ) :
    linftyCoordBox c 0 = {WithLp.toLp 2 c} := by
  ext z
  simp only [mem_linftyCoordBox_iff, mem_singleton_iff]
  constructor
  · intro hz; ext m
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hz m))
  · intro hz m; subst hz; simp

/-- Monotonicity of `linftyCoordBox` in the radius parameter. -/
theorem linftyCoordBox_mono {d : ℕ} (c : Fin d → ℝ) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    linftyCoordBox c r₁ ⊆ linftyCoordBox c r₂ :=
  fun _ hz m ↦ (hz m).trans hr

/-- `linftyCoordBox c r` is convex. -/
theorem convex_linftyCoordBox {d : ℕ} (c : Fin d → ℝ) (r : ℝ) : Convex ℝ (linftyCoordBox c r) := by
  intro x hx y hy a b ha hb hab m
  have hdiff : ((a • x + b • y).ofLp m - c m) =
      a * (x.ofLp m - c m) + b * (y.ofLp m - c m) := by
    change a * x.ofLp m + b * y.ofLp m - c m = _
    calc a * x.ofLp m + b * y.ofLp m - c m
        = a * x.ofLp m + b * y.ofLp m - (a + b) * c m := by rw [hab, one_mul]
      _ = a * (x.ofLp m - c m) + b * (y.ofLp m - c m) := by ring
  rw [hdiff]
  calc |a * (x.ofLp m - c m) + b * (y.ofLp m - c m)|
      ≤ |a * (x.ofLp m - c m)| + |b * (y.ofLp m - c m)| := abs_add_le _ _
    _ = a * |x.ofLp m - c m| + b * |y.ofLp m - c m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * r + b * r := add_le_add (mul_le_mul_of_nonneg_left (hx m) ha)
        (mul_le_mul_of_nonneg_left (hy m) hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- `linftyCoordBox c r` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_linftyCoordBox {d : ℕ} (c : Fin d →
    ℝ) (r : ℝ) : IsClosed (linftyCoordBox c r) := by
  have hset : linftyCoordBox c r =
      ⋂ m : Fin d, {z : EuclideanSpace ℝ (Fin d) | |z.ofLp m - c m| ≤ r} := by
    ext z; simp
  rw [hset]
  exact isClosed_iInter fun m ↦ isClosed_le
    (((continuous_apply m).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).sub
      continuous_const).abs
    continuous_const

/-- Euclidean distance from any point `z ∈ linftyCoordBox c r` to the center `WithLp.toLp 2 c` is
bounded by `√d * max r 0`. -/
theorem norm_sub_toLp_le_of_mem_linftyCoordBox {d : ℕ} {c : Fin d → ℝ} {r : ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ∈ linftyCoordBox c r) :
    ‖z - WithLp.toLp 2 c‖ ≤ √(d : ℝ) * max r 0 := by
  have hsq : ‖z - WithLp.toLp 2 c‖ ^ 2 ≤ (√(d : ℝ) * max r 0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ m : Fin d, ‖(z - WithLp.toLp 2 c) m‖ ^ 2
        = ∑ m : Fin d, |z.ofLp m - c m| ^ 2 := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Real.norm_eq_abs]
          change |(z - WithLp.toLp 2 c).ofLp m| ^ 2 = |z.ofLp m - c m| ^ 2
          rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_toLp]
      _ ≤ ∑ _m : Fin d, (max r 0) ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (abs_nonneg _)
            ((hz m).trans (le_max_left _ _)) 2
      _ = (d : ℝ) * (max r 0) ^ 2 := by simp
      _ = (√(d : ℝ) * max r 0) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- `linftyCoordBox c r` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_linftyCoordBox {d : ℕ} (c : Fin d → ℝ) (r : ℝ) : IsCompact (linftyCoordBox c r) :=
  IsCompact.of_isClosed_subset
    (isCompact_closedBall (WithLp.toLp 2 c) (√(d : ℝ) * max r 0))
    (isClosed_linftyCoordBox c r)
    fun _ hz ↦ Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le
      (norm_sub_toLp_le_of_mem_linftyCoordBox hz))

/-- Simplex hitting set of $A \subseteq \mathbb{R}^d$: tuples
$y : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$ whose closed convex hull intersects $A$. -/
def simplexHittingSet (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
  {y | (convexHull ℝ (Set.range y) ∩ A).Nonempty}

/-- Definitional expansion of `simplexHittingSet`. -/
lemma simplexHittingSet_def (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) :
    simplexHittingSet d A =
      {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | (convexHull ℝ (Set.range y) ∩ A).Nonempty} :=
  rfl

/-- Membership characterization for `simplexHittingSet`. -/
@[simp, grind =] theorem mem_simplexHittingSet_iff {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    y ∈ simplexHittingSet d A ↔ (convexHull ℝ (Set.range y) ∩ A).Nonempty := Iff.rfl

/-- `simplexHittingSet` is monotone in $A$. -/
theorem simplexHittingSet_mono {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))} (hAB : A ⊆ B) :
    simplexHittingSet d A ⊆ simplexHittingSet d B :=
  fun _ ⟨w, hwC, hwA⟩ ↦ ⟨w, hwC, hAB hwA⟩

/-- Hitting `linftyCoordBox x.ofLp 0` is equivalent to $x \in \mathrm{conv}(\mathrm{range}\, y)$. -/
theorem mem_simplexHittingSet_linftyCoordBox_zero_iff {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} :
    y ∈ simplexHittingSet d (linftyCoordBox x.ofLp 0) ↔ x ∈ convexHull ℝ (Set.range y) := by
  simp [mem_simplexHittingSet_iff, linftyCoordBox_zero_eq_singleton]

/-- Countable family of simplex hitting sets for rational-center positive-rational boxes. -/
def rationalSimplexBoxHits (d : ℕ) : Set (Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))) :=
  {H | ∃ (c : Fin d → ℚ) (r : ℚ), 0 < r ∧
    H = simplexHittingSet d (linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ))}

/-- Definitional expansion of `rationalSimplexBoxHits`. -/
lemma rationalSimplexBoxHits_def (d : ℕ) :
    rationalSimplexBoxHits d =
      {H | ∃ (c : Fin d → ℚ) (r : ℚ), 0 < r ∧
        H = simplexHittingSet d (linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ))} := rfl

/-- Membership characterization for `rationalSimplexBoxHits`. -/
@[simp, grind =] theorem mem_rationalSimplexBoxHits_iff {d : ℕ}
    {H : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))} :
    H ∈ rationalSimplexBoxHits d ↔
      ∃ (c : Fin d → ℚ) (r : ℚ), 0 < r ∧
        H = simplexHittingSet d (linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ)) := Iff.rfl

/-- Family of simplex hitting sets for all nonnegative-radius coordinate boxes. -/
def simplexAllBoxHits (d : ℕ) : Set (Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))) :=
  {H | ∃ (c : Fin d → ℝ) (r : ℝ), 0 ≤ r ∧ H = simplexHittingSet d (linftyCoordBox c r)}

/-- Definitional expansion of `simplexAllBoxHits`. -/
lemma simplexAllBoxHits_def (d : ℕ) :
    simplexAllBoxHits d =
      {H | ∃ (c : Fin d → ℝ) (r : ℝ), 0 ≤ r ∧ H = simplexHittingSet d (linftyCoordBox c r)} := rfl

/-- Membership characterization for `simplexAllBoxHits`. -/
@[simp, grind =] theorem mem_simplexAllBoxHits_iff {d : ℕ}
    {H : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))} :
    H ∈ simplexAllBoxHits d ↔
      ∃ (c : Fin d → ℝ) (r : ℝ), 0 ≤ r ∧ H = simplexHittingSet d (linftyCoordBox c r) := Iff.rfl

/-- Every rational box hit lies in `simplexAllBoxHits d`. -/
theorem rationalSimplexBoxHits_subset_simplexAllBoxHits (d : ℕ) :
    rationalSimplexBoxHits d ⊆ simplexAllBoxHits d := by
  rintro H ⟨c, r, hr, rfl⟩
  exact ⟨fun m ↦ (c m : ℝ), (r : ℝ), by exact_mod_cast hr.le, rfl⟩

/-- `rationalSimplexBoxHits d` is countable. -/
theorem countable_rationalSimplexBoxHits (d : ℕ) : (rationalSimplexBoxHits d).Countable := by
  refine ((Set.countable_univ (α := (Fin d → ℚ) × ℚ)).image
    fun p : (Fin d → ℚ) × ℚ ↦
      simplexHittingSet d (linftyCoordBox (fun m ↦ (p.1 m : ℝ)) (p.2 : ℝ))).mono ?_
  rintro H ⟨c, r, _, rfl⟩
  exact ⟨(c, r), Set.mem_univ _, rfl⟩

/-- `rationalSimplexBoxHits d` is nonempty (witnessed by center `0`, radius `1`). -/
theorem rationalSimplexBoxHits_nonempty (d : ℕ) : (rationalSimplexBoxHits d).Nonempty :=
  ⟨simplexHittingSet d (linftyCoordBox 0 1), 0, 1, zero_lt_one, by simp [Pi.zero_def]⟩

/-- `simplexAllBoxHits d` is nonempty. -/
theorem simplexAllBoxHits_nonempty (d : ℕ) : (simplexAllBoxHits d).Nonempty :=
  (rationalSimplexBoxHits_nonempty d).mono (rationalSimplexBoxHits_subset_simplexAllBoxHits d)

/-- U-statistic empirical simplicial depth of $x$ relative to a sample
$X : \mathrm{Fin}\, n \to \mathbb{R}^d$. -/
def uSimplexDepth (d : ℕ) {n : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Nat.choose n (d + 1) : ℝ)⁻¹ *
    ({s : Finset (Fin n) | s.card = d + 1 ∧ x ∈ convexHull ℝ (X '' (s : Set (Fin n)))}.ncard : ℝ)

/-- Definitional expansion of `uSimplexDepth`. -/
lemma uSimplexDepth_def (d : ℕ) {n : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    uSimplexDepth d x X = (Nat.choose n (d + 1) : ℝ)⁻¹ *
      ({s : Finset (Fin n) |
        s.card = d + 1 ∧ x ∈ convexHull ℝ (X '' (s : Set (Fin n)))}.ncard : ℝ) := rfl

/-- When `n < d + 1`, `uSimplexDepth d x X = 0`. -/
@[simp] theorem uSimplexDepth_eq_zero_of_lt {d n : ℕ} (h : n < d + 1)
    (x : EuclideanSpace ℝ (Fin d)) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    uSimplexDepth d x X = 0 := by
  rw [uSimplexDepth_def, Nat.choose_eq_zero_of_lt h]; simp

/-- Population simplicial depth $\mathrm{SD}_d(x; P)$ on `EuclideanSpace ℝ (Fin d)`. -/
def popSimplexDepth (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (Measure.pi fun _ : Fin (d + 1) ↦ P).real
    {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range y)}

/-- Definitional expansion of `popSimplexDepth`. -/
lemma popSimplexDepth_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (P : Measure (EuclideanSpace ℝ (Fin d))) :
    popSimplexDepth d x P =
      (Measure.pi fun _ : Fin (d + 1) ↦ P).real
        {y : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | x ∈ convexHull ℝ (Set.range y)} := rfl

end Definitions

/-! ### 2. Closedness, Measurability, and Unconditional Countable Dense Reduction -/

section RationalReduction

private lemma mem_convexHull_range_iff_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d : ℕ} {y : Fin (d + 1) → E} {w : E} :
    w ∈ convexHull ℝ (Set.range y) ↔
      ∃ lam : Fin (d + 1) → ℝ,
        (∀ a, 0 ≤ lam a) ∧ (∑ a : Fin (d + 1), lam a = 1) ∧ ∑ a : Fin (d + 1), lam a • y a = w := by
  classical
  let Kset : Set E :=
    {u | ∃ lam : Fin (d + 1) → ℝ, (∀ a, 0 ≤ lam a) ∧ (∑ a, lam a = 1) ∧ ∑ a, lam a • y a = u}
  refine ⟨fun hw ↦ convexHull_min (t := Kset) ?_ ?_ hw, fun ⟨lam, h0, h1, hw⟩ ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨Pi.single a 1, fun j ↦ ?_, by simp, by simp⟩
    obtain rfl | hja := eq_or_ne j a <;> simp [*]
  · intro u ⟨lam₁, h0₁, h1₁, hu⟩ v ⟨lam₂, h0₂, h1₂, hv⟩ a b ha hb hab
    refine ⟨fun j ↦ a * lam₁ j + b * lam₂ j, fun j ↦ add_nonneg (mul_nonneg ha (h0₁ j))
      (mul_nonneg hb (h0₂ j)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1₁, h1₂, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hu, hv]
  · have hcm : Finset.univ.centerMass lam y = w := by
      rw [Finset.centerMass_eq_of_sum_1 _ y h1, hw]
    exact hcm ▸ Finset.univ.centerMass_mem_convexHull (fun a _ ↦ h0 a) (h1 ▸ zero_lt_one)
      fun a _ ↦ Set.mem_range_self a

/-- For every center $c$ and radius $r$, `simplexHittingSet d (linftyCoordBox c r)` is closed in
`Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_simplexHittingSet_linftyCoordBox (d : ℕ) (c : Fin d → ℝ) (r : ℝ) :
    IsClosed (simplexHittingSet d (linftyCoordBox c r)) := by
  let K : Set (Fin (d + 1) → ℝ) := {lam | (∀ a, 0 ≤ lam a) ∧ ∑ a : Fin (d + 1), lam a = 1}
  have hK_eq : K =
      (⋂ a : Fin (d + 1), {lam : Fin (d + 1) → ℝ | 0 ≤ lam a}) ∩
        {lam : Fin (d + 1) → ℝ | ∑ a : Fin (d + 1), lam a = 1} := by
    ext lam; simp [K]
  have hK_cl : IsClosed K := by
    rw [hK_eq]
    exact (isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (f := fun lam : Fin (d + 1) → ℝ ↦ ∑ a, lam a) (by fun_prop) continuous_const)
  have hK_comp : IsCompact K := IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : Fin (d + 1) ↦ isCompact_Icc) hK_cl fun lam ⟨h0, h1⟩ a _ ↦
      ⟨h0 a, (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ a)).trans_eq h1⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let G : Set ((Fin (d + 1) → EuclideanSpace ℝ (Fin d)) × K) :=
    {q | ∀ m : Fin d, |(∑ a : Fin (d + 1), q.2.1 a • q.1 a).ofLp m - c m| ≤ r}
  have hG_eq : G = ⋂ m : Fin d,
      {q : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) × K |
        |(∑ a : Fin (d + 1), q.2.1 a • q.1 a).ofLp m - c m| ≤ r} := by
    ext q; simp [G]
  have hG : IsClosed G := by
    rw [hG_eq]
    refine isClosed_iInter fun m ↦ isClosed_le ?_ continuous_const
    have hcont : Continuous fun q : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) × K ↦
        (∑ a : Fin (d + 1), q.2.1 a • q.1 a).ofLp m - c m := by
      have hcoord : (fun q : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) × K ↦
          (∑ a : Fin (d + 1), q.2.1 a • q.1 a).ofLp m - c m) =
          fun q ↦ (∑ a : Fin (d + 1), q.2.1 a * (q.1 a).ofLp m) - c m := by
        ext q
        rw [WithLp.ofLp_sum]
        simp [Finset.sum_apply, WithLp.ofLp_smul]
      rw [hcoord]
      exact (continuous_finsetSum Finset.univ fun a _ ↦
        ((continuous_apply a).comp (continuous_subtype_val.comp continuous_snd)).mul
          (((continuous_apply m).comp (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ))).comp
            ((continuous_apply a).comp continuous_fst))).sub continuous_const
    exact hcont.abs
  have himg : Prod.fst '' G = simplexHittingSet d (linftyCoordBox c r) := by
    ext y
    constructor
    · rintro ⟨⟨y', ⟨lam, h0, h1⟩⟩, hbox, rfl⟩
      exact ⟨∑ a, lam a • y' a,
        mem_convexHull_range_iff_weights.mpr ⟨lam, h0, h1, rfl⟩,
        fun m ↦ hbox m⟩
    · rintro ⟨w, hw_conv, hw_box⟩
      obtain ⟨lam, h0, h1, rfl⟩ := mem_convexHull_range_iff_weights.mp hw_conv
      exact ⟨(y, ⟨lam, h0, h1⟩), hw_box, rfl⟩
  exact himg ▸ isClosedMap_fst_of_compactSpace G hG

/-- Every set in `simplexAllBoxHits d` (hence every set in `rationalSimplexBoxHits d`) is Borel
measurable on `Fin (d + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_of_mem_simplexAllBoxHits {d : ℕ}
    {H : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))} (hH : H ∈ simplexAllBoxHits d) :
    MeasurableSet H := by
  obtain ⟨c, r, _, rfl⟩ := hH
  exact (isClosed_simplexHittingSet_linftyCoordBox d c r).measurableSet

/-- Every set in `rationalSimplexBoxHits d` is Borel measurable. -/
theorem measurableSet_of_mem_rationalSimplexBoxHits {d : ℕ}
    {H : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))} (hH : H ∈ rationalSimplexBoxHits d) :
    MeasurableSet H :=
  measurableSet_of_mem_simplexAllBoxHits (rationalSimplexBoxHits_subset_simplexAllBoxHits d hH)

private lemma linftyCoordBox_iInter_eq_singleton (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (⋂ j : ℕ, simplexHittingSet d (linftyCoordBox x.ofLp (1 / ((j : ℝ) + 1)))) =
      simplexHittingSet d (linftyCoordBox x.ofLp 0) := by
  ext y
  constructor
  · intro hy
    simp only [mem_iInter, mem_simplexHittingSet_iff] at hy
    choose w hw_conv hw_box using hy
    have hw_tend : Tendsto w atTop (𝓝 x) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      refine squeeze_zero (g := fun j : ℕ ↦ √(d : ℝ) * (1 / ((j : ℝ) + 1)))
        (fun j ↦ norm_nonneg _) (fun j ↦ ?_) ?_
      · have hle := norm_sub_toLp_le_of_mem_linftyCoordBox (hw_box j)
        rw [WithLp.toLp_ofLp, max_eq_left (by positivity : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1))] at hle
        exact hle
      · simpa only [mul_zero] using
          tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hx_conv : x ∈ convexHull ℝ (Set.range y) :=
      ((Set.finite_range y).isCompact_convexHull ℝ).isClosed.mem_of_tendsto hw_tend
        (Eventually.of_forall hw_conv)
    exact mem_simplexHittingSet_linftyCoordBox_zero_iff.mpr hx_conv
  · intro hy
    refine mem_iInter.mpr fun j ↦ simplexHittingSet_mono ?_ hy
    exact linftyCoordBox_mono x.ofLp (by positivity)

private lemma exists_pos_radius_measure_approx {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, (Measure.pi fun _ : Fin (d + 1) ↦ P).real
        (simplexHittingSet d (linftyCoordBox x.ofLp ρ)) ≤
      (Measure.pi fun _ : Fin (d + 1) ↦ P).real
        (simplexHittingSet d (linftyCoordBox x.ofLp 0)) + ε := by
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  let A : ℕ → Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := fun j ↦
    simplexHittingSet d (linftyCoordBox x.ofLp (1 / ((j : ℝ) + 1)))
  have hmeas : ∀ j : ℕ, NullMeasurableSet (A j) Q := fun j ↦
    (isClosed_simplexHittingSet_linftyCoordBox d x.ofLp _).measurableSet.nullMeasurableSet
  have hanti : Antitone A := fun i j hij ↦
    simplexHittingSet_mono (linftyCoordBox_mono x.ofLp (by gcongr))
  have ht_enn : Tendsto (fun j ↦ Q (A j)) atTop (𝓝 (Q (⋂ j, A j))) :=
    tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top Q (A 0)⟩
  have hfin : Q (⋂ j, A j) ≠ ⊤ := measure_ne_top Q _
  have ht_real : Tendsto (fun j ↦ Q.real (A j)) atTop (𝓝 (Q.real (⋂ j, A j))) :=
    ((ENNReal.continuousAt_toReal hfin).tendsto.comp ht_enn).congr fun _ ↦ rfl
  rw [linftyCoordBox_iInter_eq_singleton d x] at ht_real
  obtain ⟨j, hj⟩ := ((tendsto_order.mp ht_real).2 _ (lt_add_of_pos_right _ hε)).exists
  exact ⟨1 / ((j : ℝ) + 1), by positivity, hj.le⟩

private lemma exists_pos_radius_sample_separation {d : ℕ} {κ : Type*} [Finite κ]
    (Z : κ → Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ ρ > 0, ∀ i : κ,
      Z i ∈ simplexHittingSet d (linftyCoordBox x.ofLp ρ) →
        Z i ∈ simplexHittingSet d (linftyCoordBox x.ofLp 0) := by
  classical
  cases nonempty_fintype κ
  let I : Finset κ := Finset.univ.filter fun i ↦ x ∉ convexHull ℝ (Set.range (Z i))
  have hball : ∀ i ∈ I, ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.closedBall x δ) (convexHull ℝ (Set.range (Z i))) := fun i hi ↦ by
    have hnot : x ∉ convexHull ℝ (Set.range (Z i)) := (Finset.mem_filter.mp hi).2
    have hopen : IsOpen (convexHull ℝ (Set.range (Z i)))ᶜ :=
      ((Set.finite_range (Z i)).isCompact_convexHull ℝ).isClosed.isOpen_compl
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x hnot
    refine ⟨δ / 2, half_pos hδ_pos, Set.disjoint_left.mpr fun w hw_cb hw_conv ↦ ?_⟩
    have hw_lt : dist w x < δ :=
      (Metric.mem_closedBall.mp hw_cb).trans_lt (half_lt_self hδ_pos)
    exact hδ_sub hw_lt hw_conv
  let deltaOf : κ → ℝ := fun i ↦ if hi : i ∈ I then (hball i hi).choose else 1
  have hdelta_pos : ∀ i : κ, 0 < deltaOf i := fun i ↦ by
    by_cases hi : i ∈ I
    · simpa [deltaOf, hi] using (hball i hi).choose_spec.1
    · simp [deltaOf, hi]
  let δ_min : ℝ := if hI : I.Nonempty then I.inf' hI deltaOf else 1
  have hδ_pos : 0 < δ_min := by
    by_cases hI : I.Nonempty
    · simp only [δ_min, hI, ↓reduceDIte, Finset.lt_inf'_iff]
      exact fun i _ ↦ hdelta_pos i
    · simp [δ_min, hI]
  let ρ : ℝ := δ_min / (2 * ((d : ℝ) + 1))
  have hρ_pos : 0 < ρ := by positivity
  refine ⟨ρ, hρ_pos, fun i hi_hit ↦ ?_⟩
  rw [mem_simplexHittingSet_linftyCoordBox_zero_iff]
  by_contra hnot
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩
  have hI : I.Nonempty := ⟨i, hiI⟩
  have hδ_le : δ_min ≤ deltaOf i := by
    simp only [δ_min, hI, ↓reduceDIte]
    exact Finset.inf'_le deltaOf hiI
  obtain ⟨w, hw_conv, hw_box⟩ := hi_hit
  have hw_norm : ‖w - x‖ ≤ √(d : ℝ) * ρ := by
    simpa [WithLp.toLp_ofLp, max_eq_left hρ_pos.le] using
      norm_sub_toLp_le_of_mem_linftyCoordBox hw_box
  have hw_dist : dist w x ≤ deltaOf i := by
    rw [dist_eq_norm]
    have hsqrt : √(d : ℝ) ≤ (d : ℝ) + 1 := by
      have hsq : √(d : ℝ) ^ 2 ≤ ((d : ℝ) + 1) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    calc ‖w - x‖ ≤ √(d : ℝ) * ρ := hw_norm
      _ ≤ ((d : ℝ) + 1) * (δ_min / (2 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hsqrt hρ_pos.le
      _ = δ_min / 2 := by field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ δ_min := half_le_self hδ_pos.le
      _ ≤ deltaOf i := hδ_le
  have hdisj : Disjoint (Metric.closedBall x (deltaOf i)) (convexHull ℝ (Set.range (Z i))) := by
    simpa [deltaOf, hiI] using (hball i hiI).choose_spec.2
  exact Set.disjoint_left.mp hdisj hw_dist hw_conv

/-- **Unconditional rational box approximation** for simplex hitting sets on
`EuclideanSpace ℝ (Fin d)`: for any Borel probability measure $P$, finite sample
$Z : \kappa \to (\mathrm{Fin}(d+1) \to \mathbb{R}^d)$ of simplices, query point
$x \in \mathbb{R}^d$, and $\varepsilon > 0$, there exists
$H' \in \mathrm{rationalSimplexBoxHits}\,d$ matching
$\{y \mid x \in \mathrm{conv}(\mathrm{range}\, y)\}$ on every $Z_i$ and approximating its
$P^{\otimes (d+1)}$-probability within $\varepsilon$. -/
theorem exists_rationalSimplexBox_sample_and_measure_approx {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {κ : Type*} [Finite κ] (Z : κ → Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H' ∈ rationalSimplexBoxHits d,
      (∀ i : κ, Z i ∈ H' ↔ x ∈ convexHull ℝ (Set.range (Z i))) ∧
      |(Measure.pi fun _ : Fin (d + 1) ↦ P).real H' -
        (Measure.pi fun _ : Fin (d + 1) ↦ P).real (simplexHittingSet d (linftyCoordBox x.ofLp 0))| ≤
          ε := by
  let Q : Measure (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ ↦ P
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_meas⟩ := exists_pos_radius_measure_approx P x hε
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sep⟩ := exists_pos_radius_sample_separation Z x
  let ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (by linarith : ρ / 4 < ρ / 2)
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast (lt_trans (by positivity) hr1 : (0 : ℝ) < r)
  have hcoord : ∀ m : Fin d, ∃ q : ℚ, |x.ofLp m - (q : ℝ)| < (r : ℝ) / 2 := fun m ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (by linarith : x.ofLp m - (r : ℝ) / 2 < x.ofLp m + (r : ℝ) / 2)
    exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose c hc using hcoord
  let H' : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
    simplexHittingSet d (linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ))
  have hbox_sub : linftyCoordBox x.ofLp 0 ⊆ linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ) :=
    fun z hz m ↦ by
    have hzx : z.ofLp m = x.ofLp m := sub_eq_zero.mp (abs_nonpos_iff.mp (hz m))
    rw [hzx]
    exact (hc m).le.trans (half_le_self (by positivity))
  have hbox_sup : linftyCoordBox (fun m ↦ (c m : ℝ)) (r : ℝ) ⊆ linftyCoordBox x.ofLp ρ :=
    fun z hz m ↦ by
    have h1 : |z.ofLp m - x.ofLp m| ≤ |z.ofLp m - (c m : ℝ)| + |x.ofLp m - (c m : ℝ)| := by
      have hid :
          z.ofLp m - x.ofLp m = (z.ofLp m - (c m : ℝ)) - (x.ofLp m - (c m : ℝ)) := by ring
      rw [hid]; exact abs_sub _ _
    linarith [hz m, hc m, hr2]
  have hH'_super : simplexHittingSet d (linftyCoordBox x.ofLp 0) ⊆ H' :=
    simplexHittingSet_mono hbox_sub
  have hH'_sub : H' ⊆ simplexHittingSet d (linftyCoordBox x.ofLp ρ) :=
    simplexHittingSet_mono hbox_sup
  have hH'_sub1 : H' ⊆ simplexHittingSet d (linftyCoordBox x.ofLp ρ₁) :=
    hH'_sub.trans (simplexHittingSet_mono (linftyCoordBox_mono x.ofLp (min_le_left ρ₁ ρ₂)))
  have hH'_sub2 : H' ⊆ simplexHittingSet d (linftyCoordBox x.ofLp ρ₂) :=
    hH'_sub.trans (simplexHittingSet_mono (linftyCoordBox_mono x.ofLp (min_le_right ρ₁ ρ₂)))
  refine ⟨H', ⟨c, r, hr_pos, rfl⟩, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩, ?_⟩
  · exact mem_simplexHittingSet_linftyCoordBox_zero_iff.mp (hρ₂_sep i (hH'_sub2 hi))
  · exact hH'_super (mem_simplexHittingSet_linftyCoordBox_zero_iff.mpr hi)
  · have hm_low : Q.real (simplexHittingSet d (linftyCoordBox x.ofLp 0)) ≤ Q.real H' :=
      measureReal_mono hH'_super
    have hm_up : Q.real H' ≤ Q.real (simplexHittingSet d (linftyCoordBox x.ofLp ρ₁)) :=
      measureReal_mono hH'_sub1
    exact abs_sub_le_iff.mpr ⟨by linarith [hρ₁_meas], by linarith⟩

end RationalReduction

end ProbabilityTheory

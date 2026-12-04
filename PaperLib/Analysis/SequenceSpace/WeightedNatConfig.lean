module

public import PaperLib.Analysis.SequenceSpace.WeightedLp
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Weighted Integer Configuration Spaces and Arzelà–Ascoli Relative Compactness

Given an index set `ι` of spatial sites and a strictly positive site weight `w : ι → (0, ∞)`, this
module defines `SequenceSpace.WeightedNatConfig w hw`, the metric space of countably-typed
nonnegative integer particle configurations `ξ : ι → ℕ → ℕ` satisfying
`∑' i, w i * (∑' k, (ξ i k : ℝ)) < ∞`, endowed with the weighted $\ell^1(\iota; \ell^1(\mathbb{N}))$
distance:

1. **Carrier, isometric Banach embedding, and completeness**: `WeightedNatConfig.toWeightedLp`
   embeds `WeightedNatConfig w hw` isometrically onto the closed integer-coordinate cone inside the
   Banach space `SequenceSpace.WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)`, yielding `MetricSpace`,
   `CompleteSpace`, `AddCommMonoid`, single-particle configurations `WeightedNatConfig.single`, and
   boundedness/continuity of site and coordinate evaluations.
2. **Separability and Polishness on countable site sets**: when `[Countable ι]`, finite sums of
   single-particle configurations form a countable dense subset, giving `SeparableSpace`,
   `SecondCountableTopology`, and `PolishSpace`.
3. **Exact relative-compactness characterization**: on an arbitrary site set `ι`, a subset
   `K : Set (WeightedNatConfig w hw)` has compact closure if and only if it is weighted-norm
   bounded, has uniformly small spatial tails outside finite subsets of `ι`, and has sitewise
   uniformly bounded active type indices.

## Main declarations

- `SequenceSpace.WeightedNatConfig`, `SequenceSpace.WeightedNatConfig.siteL1`,
  `SequenceSpace.WeightedNatConfig.toWeightedLp`,
  `SequenceSpace.WeightedNatConfig.instMetricSpace`,
  `SequenceSpace.WeightedNatConfig.isometry_toWeightedLp`,
  `SequenceSpace.WeightedNatConfig.weightNorm`,
  `SequenceSpace.WeightedNatConfig.dist_eq_tsum`,
  `SequenceSpace.WeightedNatConfig.instAddCommMonoid`,
  `SequenceSpace.WeightedNatConfig.single`:
  weighted integer configuration carrier, isometric embedding, norm/distance formulas, additive
  monoid, and single-particle configurations.
- `SequenceSpace.WeightedNatConfig.isClosed_range_toWeightedLp`,
  `SequenceSpace.WeightedNatConfig.isClosedEmbedding_toWeightedLp`,
  `SequenceSpace.WeightedNatConfig.instCompleteSpace`,
  `SequenceSpace.WeightedNatConfig.instSeparableSpace`,
  `SequenceSpace.WeightedNatConfig.instPolishSpace`:
  closedness in `WeightedLp`, completeness, separability, and Polishness.
- `SequenceSpace.WeightedNatConfig.isCompact_closure_iff`:
  three-condition characterization of relative compactness in `WeightedNatConfig w hw`.
- `SequenceSpace.WeightedNatConfig.polishSpace_int_quadraticWeight`,
  `SequenceSpace.WeightedNatConfig.not_isCompact_closure_unitTypeSweep`:
  concrete Polishness and sharpness examples on `ℤ`.
-/

public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology

namespace SequenceSpace

/-- Countably-typed nonnegative integer particle configurations `ξ : ι → ℕ → ℕ` over a spatial site
set `ι` with strictly positive weight `w : ι → ℝ`, satisfying finite sitewise particle counts and
finite weighted total mass `∑' i, w i * ∑' k, (ξ i k : ℝ) < ∞`. -/
structure WeightedNatConfig {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 < w i) : Type _ where
  /-- Number of particles of type `k : ℕ` at site `i : ι`. -/
  toFun : ι → ℕ → ℕ
  /-- At every site `i`, the total number of particles across all types `k : ℕ` is summable. -/
  summable_site' : ∀ i : ι, Summable fun k : ℕ ↦ (toFun i k : ℝ)
  /-- Across sites `i : ι`, the `w`-weighted site masses are summable. -/
  summable_weighted' : Summable fun i : ι ↦ w i * ∑' k : ℕ, (toFun i k : ℝ)

namespace WeightedNatConfig

section Core

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

/-- Coercion viewing `ξ : WeightedNatConfig w hw` as `ι → ℕ → ℕ`. -/
instance instCoeFun : CoeFun (WeightedNatConfig w hw) (fun _ ↦ ι → ℕ → ℕ) :=
  ⟨toFun⟩

@[simp]
theorem mk_apply (f : ι → ℕ → ℕ) (hs : ∀ i, Summable fun k ↦ (f i k : ℝ))
    (hw_sum : Summable fun i ↦ w i * ∑' k, (f i k : ℝ)) (i : ι) (k : ℕ) :
    (⟨f, hs, hw_sum⟩ : WeightedNatConfig w hw) i k = f i k := by
  rfl

/-- Extensionality of configurations at every site `i` and type `k`. -/
@[ext]
theorem ext {ζ ξ : WeightedNatConfig w hw} (h : ∀ i k, ζ i k = ξ i k) : ζ = ξ := by
  cases ζ
  cases ξ
  congr 1
  ext i k
  exact h i k

/-- Summability of `(ξ i k : ℝ)` over `k : ℕ` at site `i`. -/
theorem summable_site (ξ : WeightedNatConfig w hw) (i : ι) :
    Summable fun k : ℕ ↦ (ξ i k : ℝ) :=
  ξ.summable_site' i

/-- Since `ξ i k : ℕ` and `(ξ i k : ℝ)` is summable in `k`, every site carries finitely many
particles (`ξ i k = 0` eventually in `k`). -/
theorem eventually_eq_zero_at_site (ξ : WeightedNatConfig w hw) (i : ι) :
    ∀ᶠ k : ℕ in atTop, ξ i k = 0 := by
  have hlim : Tendsto (fun k : ℕ ↦ (ξ i k : ℝ)) atTop (𝓝 0) :=
    (ξ.summable_site i).tendsto_atTop_zero
  filter_upwards [(Metric.tendsto_nhds.mp hlim) (1 / 2) (by positivity)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)] at hk
  by_contra hne
  have h1 : (1 : ℝ) ≤ (ξ i k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  linarith

/-- Summability of `w i * ∑' k, (ξ i k : ℝ)` over `i : ι`. -/
theorem summable_weighted (ξ : WeightedNatConfig w hw) :
    Summable fun i : ι ↦ w i * ∑' k : ℕ, (ξ i k : ℝ) :=
  ξ.summable_weighted'

/-- Site profile `(ξ i k)_{k : ℕ}` as an element of `lp (fun _ : ℕ ↦ ℝ) 1`. -/
def siteL1 (ξ : WeightedNatConfig w hw) (i : ι) : lp (fun _ : ℕ ↦ ℝ) 1 :=
  ⟨fun k ↦ (ξ i k : ℝ), memℓp_gen (by
    simpa [Real.norm_of_nonneg (Nat.cast_nonneg _)] using ξ.summable_site i)⟩

@[simp, grind =]
theorem siteL1_apply (ξ : WeightedNatConfig w hw) (i : ι) (k : ℕ) :
    ξ.siteL1 i k = (ξ i k : ℝ) := by
  rfl

/-- The $\ell^1$-norm of `ξ.siteL1 i` equals the total particle count `∑' k, (ξ i k : ℝ)` at `i`. -/
theorem norm_siteL1 (ξ : WeightedNatConfig w hw) (i : ι) :
    ‖ξ.siteL1 i‖ = ∑' k : ℕ, (ξ i k : ℝ) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

/-- Canonical embedding of `WeightedNatConfig w hw` into the Banach space
`WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
def toWeightedLp (ξ : WeightedNatConfig w hw) :
    WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1) :=
  WeightedLp.ofSummableOne ξ.siteL1 (by
    simpa only [norm_siteL1] using ξ.summable_weighted)

@[simp, grind =]
theorem toWeightedLp_apply (ξ : WeightedNatConfig w hw) (i : ι) :
    ξ.toWeightedLp i = ξ.siteL1 i := by
  rfl

theorem toWeightedLp_injective :
    Injective
      (toWeightedLp : WeightedNatConfig w hw → WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro ζ ξ h
  ext i k
  have hik : (ζ.toWeightedLp i) k = (ξ.toWeightedLp i) k := by rw [h]
  exact Nat.cast_injective (R := ℝ) hik

/-- Metric space structure on `WeightedNatConfig w hw` induced by `toWeightedLp`. -/
instance instMetricSpace : MetricSpace (WeightedNatConfig w hw) :=
  MetricSpace.induced toWeightedLp toWeightedLp_injective inferInstance

/-- `toWeightedLp` is an isometry into `WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem isometry_toWeightedLp :
    Isometry
      (toWeightedLp : WeightedNatConfig w hw → WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)) := by
  intro _ _
  rfl

theorem dist_eq_norm_sub (ζ ξ : WeightedNatConfig w hw) :
    dist ζ ξ = ‖ζ.toWeightedLp - ξ.toWeightedLp‖ :=
  dist_eq_norm ζ.toWeightedLp ξ.toWeightedLp

/-- Explicit double-series formula for the metric on `WeightedNatConfig w hw`. -/
theorem dist_eq_tsum (ζ ξ : WeightedNatConfig w hw) :
    dist ζ ξ = ∑' i : ι, w i * ∑' k : ℕ, |(ζ i k : ℝ) - (ξ i k : ℝ)| := by
  rw [dist_eq_norm_sub, WeightedLp.norm_eq_tsum_mul_norm_one]
  refine tsum_congr fun i ↦ congrArg (w i * ·) ?_
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [WeightedLp.sub_apply]

/-- Empty configuration `0 : WeightedNatConfig w hw`. -/
instance instZero : Zero (WeightedNatConfig w hw) :=
  ⟨⟨fun _ _ ↦ 0, fun _ ↦ by simp, by simp⟩⟩

instance instInhabited : Inhabited (WeightedNatConfig w hw) :=
  ⟨0⟩

@[simp, grind =]
theorem zero_apply (i : ι) (k : ℕ) : (0 : WeightedNatConfig w hw) i k = 0 := by
  rfl

@[simp]
theorem toWeightedLp_zero : (0 : WeightedNatConfig w hw).toWeightedLp = 0 := by
  ext i k
  simp [WeightedLp.zero_apply]

/-- Pointwise addition of configurations in `WeightedNatConfig w hw`. -/
instance instAdd : Add (WeightedNatConfig w hw) :=
  ⟨fun ζ ξ ↦
    { toFun := fun i k ↦ ζ i k + ξ i k
      summable_site' := fun i ↦ by
        simpa [Nat.cast_add] using (ζ.summable_site i).add (ξ.summable_site i)
      summable_weighted' := by
        have hsite : ∀ i : ι,
            (∑' k : ℕ, ((ζ i k + ξ i k : ℕ) : ℝ)) =
              (∑' k : ℕ, (ζ i k : ℝ)) + ∑' k : ℕ, (ξ i k : ℝ) := fun i ↦ by
          simp_rw [Nat.cast_add]
          exact (ζ.summable_site i).tsum_add (ξ.summable_site i)
        simp_rw [hsite, mul_add]
        exact ζ.summable_weighted.add ξ.summable_weighted }⟩

@[simp, grind =]
theorem add_apply (ζ ξ : WeightedNatConfig w hw) (i : ι) (k : ℕ) :
    (ζ + ξ) i k = ζ i k + ξ i k := by
  rfl

@[simp]
theorem toWeightedLp_add (ζ ξ : WeightedNatConfig w hw) :
    (ζ + ξ).toWeightedLp = ζ.toWeightedLp + ξ.toWeightedLp := by
  ext i k
  simp [WeightedLp.add_apply]

/-- Natural-number scalar multiplication on `WeightedNatConfig w hw`. -/
instance instSMulNat : SMul ℕ (WeightedNatConfig w hw) :=
  ⟨fun n ξ ↦
    { toFun := fun i k ↦ n * ξ i k
      summable_site' := fun i ↦ by
        simpa [Nat.cast_mul] using (ξ.summable_site i).mul_left (n : ℝ)
      summable_weighted' := by
        have hsite : ∀ i : ι,
            (∑' k : ℕ, ((n * ξ i k : ℕ) : ℝ)) = (n : ℝ) * ∑' k : ℕ, (ξ i k : ℝ) := fun i ↦ by
          simp_rw [Nat.cast_mul]
          exact tsum_mul_left
        have heq : (fun i : ι ↦ w i * ∑' k : ℕ, ((n * ξ i k : ℕ) : ℝ)) =
            fun i : ι ↦ (n : ℝ) * (w i * ∑' k : ℕ, (ξ i k : ℝ)) := by
          ext i
          rw [hsite i]
          ring
        rw [heq]
        exact ξ.summable_weighted.mul_left (n : ℝ) }⟩

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (ξ : WeightedNatConfig w hw) (i : ι) (k : ℕ) :
    (n • ξ) i k = n * ξ i k := by
  rfl

/-- Additive commutative monoid structure on `WeightedNatConfig w hw`. -/
instance instAddCommMonoid : AddCommMonoid (WeightedNatConfig w hw) where
  add_assoc a b c := by ext i k; exact Nat.add_assoc _ _ _
  zero_add a := by ext i k; exact Nat.zero_add _
  add_zero a := by ext i k; exact Nat.add_zero _
  nsmul n a := n • a
  nsmul_zero a := by ext i k; exact Nat.zero_mul _
  nsmul_succ n a := by ext i k; change (n + 1) * a i k = n * a i k + a i k; ring
  add_comm a b := by ext i k; exact Nat.add_comm _ _

/-- Weighted total norm `|||ξ|||_w = dist ξ 0 = ∑' i, w i * ∑' k, (ξ i k : ℝ)`. -/
def weightNorm (ξ : WeightedNatConfig w hw) : ℝ :=
  ‖ξ.toWeightedLp‖

theorem weightNorm_def (ξ : WeightedNatConfig w hw) :
    ξ.weightNorm = ‖ξ.toWeightedLp‖ := by
  rfl

theorem weightNorm_eq_dist_zero (ξ : WeightedNatConfig w hw) :
    ξ.weightNorm = dist ξ 0 := by
  rw [weightNorm_def, dist_eq_norm_sub, toWeightedLp_zero, sub_zero]

/-- Explicit double-series formula for `WeightedNatConfig.weightNorm`. -/
theorem weightNorm_eq_tsum (ξ : WeightedNatConfig w hw) :
    ξ.weightNorm = ∑' i : ι, w i * ∑' k : ℕ, (ξ i k : ℝ) := by
  rw [weightNorm_eq_dist_zero, dist_eq_tsum]
  refine tsum_congr fun i ↦ congrArg (w i * ·) (tsum_congr fun k ↦ ?_)
  rw [zero_apply, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ξ i k))]

theorem weightNorm_nonneg (ξ : WeightedNatConfig w hw) : 0 ≤ ξ.weightNorm :=
  norm_nonneg _

@[simp]
theorem weightNorm_zero : (0 : WeightedNatConfig w hw).weightNorm = 0 := by
  simp [weightNorm_def]

theorem weightNorm_add (ζ ξ : WeightedNatConfig w hw) :
    (ζ + ξ).weightNorm = ζ.weightNorm + ξ.weightNorm := by
  rw [weightNorm_eq_tsum, weightNorm_eq_tsum, weightNorm_eq_tsum,
    ← ζ.summable_weighted.tsum_add ξ.summable_weighted]
  refine tsum_congr fun i ↦ ?_
  rw [← mul_add, ← (ζ.summable_site i).tsum_add (ξ.summable_site i)]
  congr 1
  exact tsum_congr fun k ↦ by simp

/-- Weighted site mass bound `w i * ∑' k, (ξ i k : ℝ) ≤ ξ.weightNorm`. -/
theorem mul_siteMass_le_weightNorm (ξ : WeightedNatConfig w hw) (i : ι) :
    w i * ∑' k : ℕ, (ξ i k : ℝ) ≤ ξ.weightNorm := by
  rw [← norm_siteL1, weightNorm_def]
  exact WeightedLp.norm_mul_apply_le_norm one_ne_zero ξ.toWeightedLp i

/-- Single-coordinate difference bound `w i * |(ζ i k : ℝ) - (ξ i k : ℝ)| ≤ dist ζ ξ`. -/
theorem mul_abs_sub_le_dist (ζ ξ : WeightedNatConfig w hw) (i : ι) (k : ℕ) :
    w i * |(ζ i k : ℝ) - (ξ i k : ℝ)| ≤ dist ζ ξ := by
  have h1 : |(ζ i k : ℝ) - (ξ i k : ℝ)| ≤ ‖(ζ.toWeightedLp - ξ.toWeightedLp) i‖ := by
    simpa [WeightedLp.sub_apply] using
      lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero ((ζ.toWeightedLp - ξ.toWeightedLp) i) k
  calc w i * |(ζ i k : ℝ) - (ξ i k : ℝ)|
      ≤ w i * ‖(ζ.toWeightedLp - ξ.toWeightedLp) i‖ :=
        mul_le_mul_of_nonneg_left h1 (hw i).le
    _ ≤ ‖ζ.toWeightedLp - ξ.toWeightedLp‖ :=
        WeightedLp.norm_mul_apply_le_norm one_ne_zero (ζ.toWeightedLp - ξ.toWeightedLp) i
    _ = dist ζ ξ := (dist_eq_norm_sub ζ ξ).symm

private lemma one_le_abs_cast_sub_of_ne {a b : ℕ} (hne : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Coordinate evaluation `ξ ↦ ξ i k` is continuous into `ℕ` (with the discrete topology). -/
theorem continuous_eval (i : ι) (k : ℕ) :
    Continuous (fun ξ : WeightedNatConfig w hw ↦ ξ i k) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  rw [ContinuousAt]
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Metric.ball_mem_nhds ξ (half_pos (hw i))] with ζ hζ
  rw [Metric.mem_ball] at hζ
  have hle := (mul_abs_sub_le_dist ζ ξ i k).trans_lt hζ
  have habs : |(ζ i k : ℝ) - (ξ i k : ℝ)| < 1 / 2 := by
    have hmul : w i * |(ζ i k : ℝ) - (ξ i k : ℝ)| < w i * (1 / 2) := by linarith
    exact (mul_lt_mul_iff_right₀ (hw i)).mp hmul
  by_contra hne
  linarith [one_le_abs_cast_sub_of_ne hne]

/-- Single-particle configuration at site `i : ι` with type `k : ℕ`. -/
def single (w : ι → ℝ) (hw : ∀ i, 0 < w i) (i₀ : ι) (k₀ : ℕ) : WeightedNatConfig w hw where
  toFun i k := by
    classical
    exact if i = i₀ ∧ k = k₀ then 1 else 0
  summable_site' i := by
    classical
    refine summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ ?_
    have hk' : k ≠ k₀ := Finset.mem_singleton.not.mp hk
    simp [hk']
  summable_weighted' := by
    classical
    refine summable_of_ne_finset_zero (s := {i₀}) fun i hi ↦ ?_
    have hi' : i ≠ i₀ := Finset.mem_singleton.not.mp hi
    simp [hi']

theorem single_apply_self (i : ι) (k : ℕ) :
    single w hw i k i k = 1 := by
  classical
  simp [single]

theorem single_apply_of_ne {i₀ i : ι} {k₀ k : ℕ} (h : ¬ (i = i₀ ∧ k = k₀)) :
    single w hw i₀ k₀ i k = 0 := by
  classical
  simp [single, h]

/-- The weighted norm of `single w hw i k` equals `w i`. -/
@[simp]
theorem weightNorm_single (i₀ : ι) (k₀ : ℕ) :
    (single w hw i₀ k₀).weightNorm = w i₀ := by
  classical
  rw [weightNorm_eq_tsum, tsum_eq_single i₀]
  · rw [tsum_eq_single k₀]
    · simp [single_apply_self]
    · intro k hk
      have : single w hw i₀ k₀ i₀ k = 0 := single_apply_of_ne (by simp [hk])
      simp [this]
  · intro i hi
    have h0 : ∀ k, single w hw i₀ k₀ i k = 0 := fun k ↦ single_apply_of_ne (by simp [hi])
    simp [h0]

end Core

/-! ### Closedness, Completeness, Separability, and Polishness -/

section Polish

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

private lemma isClosed_range_natCast_real : IsClosed (range ((↑) : ℕ → ℝ)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (1 / 2) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := hu N
  have hx' : Tendsto u atTop (𝓝 (n₀ : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    obtain ⟨nm, hnm⟩ := hu m
    have hdist := hN m hm N le_rfl
    rw [← hnm, ← hn₀, Real.dist_eq] at hdist
    have h_eq : nm = n₀ := by
      by_contra hne
      linarith [one_le_abs_cast_sub_of_ne hne]
    rw [← hnm, h_eq]
  exact ⟨n₀, tendsto_nhds_unique hx' hx⟩

/-- The image of `toWeightedLp` is closed in `WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem isClosed_range_toWeightedLp :
    IsClosed (range (toWeightedLp :
      WeightedNatConfig w hw → WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1))) := by
  have heq : range (toWeightedLp (w := w) (hw := hw)) =
      ⋂ (i : ι) (k : ℕ),
        {F : WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1) | (F i) k ∈ range ((↑) : ℕ → ℝ)} := by
    ext F
    simp only [mem_range, mem_iInter, mem_ofPred_eq]
    refine ⟨?_, fun hF ↦ ?_⟩
    · rintro ⟨ξ, rfl⟩ i k
      exact ⟨ξ i k, rfl⟩
    · let c : ι → ℕ → ℕ := fun i k ↦ (hF i k).choose
      have hc : ∀ i k, (c i k : ℝ) = F i k := fun i k ↦ (hF i k).choose_spec
      have hsite : ∀ i, Summable fun k : ℕ ↦ (c i k : ℝ) := fun i ↦ by
        have hmem : Memℓp (F i : ℕ → ℝ) 1 := (F i).2
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hmem
        refine Summable.congr hmem fun k ↦ ?_
        rw [← hc i k, Real.norm_of_nonneg (Nat.cast_nonneg _), ENNReal.toReal_one, Real.rpow_one]
      have hnorm_i : ∀ i, ‖F i‖ = ∑' k : ℕ, (c i k : ℝ) := fun i ↦ by
        rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
        simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one]
        refine tsum_congr fun k ↦ ?_
        rw [← hc i k, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hw_sum : Summable fun i : ι ↦ w i * ∑' k : ℕ, (c i k : ℝ) := by
        simpa only [← hnorm_i] using WeightedLp.summable_mul_norm_one F
      refine ⟨⟨c, hsite, hw_sum⟩, ?_⟩
      ext i k
      exact hc i k
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun k ↦ ?_
  have h1 : Continuous (fun g : lp (fun _ : ℕ ↦ ℝ) 1 ↦ g k) :=
    Metric.continuous_iff.mpr fun g ε hε ↦ ⟨ε, hε, fun h hgh ↦
      lt_of_le_of_lt (by
        simpa [Real.dist_eq, dist_eq_norm] using
          lp.norm_apply_le_norm (p := (1 : ℝ≥0∞)) one_ne_zero (h - g) k) hgh⟩
  exact isClosed_range_natCast_real.preimage (h1.comp (WeightedLp.evalCLM ℝ i).continuous)

/-- `toWeightedLp` is a closed topological embedding into
`WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)`. -/
theorem isClosedEmbedding_toWeightedLp :
    Topology.IsClosedEmbedding
      (toWeightedLp : WeightedNatConfig w hw → WeightedLp 1 w hw (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  ⟨isometry_toWeightedLp.isEmbedding, isClosed_range_toWeightedLp⟩

/-- `WeightedNatConfig w hw` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (WeightedNatConfig w hw) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu' : CauchySeq (fun n ↦ (u n).toWeightedLp) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa [isometry_toWeightedLp.dist_eq] using hN m hm n hn⟩
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hu'
  have hmem : F ∈ range (toWeightedLp (w := w) (hw := hw)) :=
    isClosed_range_toWeightedLp.mem_of_tendsto hF (Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  obtain ⟨ξ, rfl⟩ := hmem
  refine ⟨ξ, ?_⟩
  rw [Metric.tendsto_atTop] at hF ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hF ε hε
  exact ⟨N, fun n hn ↦ by simpa [isometry_toWeightedLp.dist_eq] using hN n hn⟩

private lemma list_sum_map_flatMap {α β γ : Type*} [AddCommMonoid γ] (xs : List α)
    (g : α → List β) (h : β → γ) :
    ((xs.flatMap g).map h).sum = (xs.map fun a ↦ ((g a).map h).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_sum_map_toList {α β : Type*} [AddCommMonoid β] (F : Finset α) (g : α → β) :
    (F.toList.map g).sum = ∑ x ∈ F, g x :=
  Finset.sum_map_toList F g

private lemma list_sum_map_range {β : Type*} [AddCommMonoid β] (n : ℕ) (g : ℕ → β) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- On any countable site set `ι`, `WeightedNatConfig w hw` is separable (spanned by finite sums of
single-particle configurations). -/
instance instSeparableSpace [Countable ι] : SeparableSpace (WeightedNatConfig w hw) := by
  classical
  let D : Set (WeightedNatConfig w hw) :=
    range fun L : List (ι × ℕ) ↦ (L.map fun p ↦ single w hw p.1 p.2).sum
  refine ⟨⟨D, countable_range _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro ξ ε hε
  obtain ⟨F, hF⟩ :=
    (tendsto_tsum_compl_atTop_zero (fun i : ι ↦ w i * ∑' k : ℕ, (ξ i k : ℝ))).eventually
      (Metric.ball_mem_nhds 0 hε) |>.exists
  have hnn_F : 0 ≤ ∑' a : {x // x ∉ F}, w a.1 * ∑' k : ℕ, (ξ a.1 k : ℝ) :=
    tsum_nonneg fun b ↦ mul_nonneg (hw b.1).le (tsum_nonneg fun _ ↦ Nat.cast_nonneg _)
  change dist _ 0 < ε at hF
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnn_F] at hF
  have hJ : ∀ i : ι, ∃ J : ℕ, ∀ k ≥ J, ξ i k = 0 := fun i ↦
    eventually_atTop.mp (ξ.eventually_eq_zero_at_site i)
  choose J hJ using hJ
  let L : List (ι × ℕ) :=
    F.toList.flatMap fun i ↦
      (List.range (J i)).flatMap fun k ↦ List.replicate (ξ i k) (i, k)
  let ζ : WeightedNatConfig w hw := (L.map fun p ↦ single w hw p.1 p.2).sum
  have hζ_eq : ζ = ∑ i ∈ F, ∑ k ∈ Finset.range (J i), ξ i k • single w hw i k := by
    dsimp only [ζ, L]
    rw [list_sum_map_flatMap, list_sum_map_toList]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [list_sum_map_flatMap, list_sum_map_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [List.map_replicate, List.sum_replicate]
  have hval_i : ∀ (A : Finset ι) (g : ι → WeightedNatConfig w hw) (j : ι) (m : ℕ),
      (∑ a ∈ A, g a) j m = ∑ a ∈ A, g a j m := fun A g j m ↦ by
    induction A using Finset.induction with
    | empty => simp
    | insert a A ha ih => simp [Finset.sum_insert ha, ih]
  have hval_nat : ∀ (B : Finset ℕ) (g : ℕ → WeightedNatConfig w hw) (j : ι) (m : ℕ),
      (∑ b ∈ B, g b) j m = ∑ b ∈ B, g b j m := fun B g j m ↦ by
    induction B using Finset.induction with
    | empty => simp
    | insert b B hb ih => simp [Finset.sum_insert hb, ih]
  have hζ_coord_in : ∀ {i : ι}, i ∈ F → ∀ k : ℕ, ζ i k = ξ i k := by
    intro i hi k
    rw [hζ_eq, hval_i, Finset.sum_eq_single i]
    · rw [hval_nat]
      by_cases hk : k < J i
      · rw [Finset.sum_eq_single k]
        · simp [single_apply_self]
        · intro m _ hmk
          rw [nsmul_apply, single_apply_of_ne (fun h ↦ hmk h.2.symm), mul_zero]
        · intro hk_not
          exact absurd (Finset.mem_range.mpr hk) hk_not
      · rw [Finset.sum_eq_zero, hJ i k (le_of_not_gt hk)]
        intro m hm
        have hmk : m ≠ k := ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) (le_of_not_gt hk))
        rw [nsmul_apply, single_apply_of_ne (fun h ↦ hmk h.2.symm), mul_zero]
    · intro j _ hji
      rw [hval_nat, Finset.sum_eq_zero]
      intro m _
      rw [nsmul_apply, single_apply_of_ne (fun h ↦ hji h.1.symm), mul_zero]
    · intro hi_not
      exact absurd hi hi_not
  have hζ_coord_out : ∀ {i : ι}, i ∉ F → ∀ k : ℕ, ζ i k = 0 := by
    intro i hi k
    rw [hζ_eq, hval_i, Finset.sum_eq_zero]
    intro j hj
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [hval_nat, Finset.sum_eq_zero]
    intro m _
    rw [nsmul_apply, single_apply_of_ne (fun h ↦ hij h.1), mul_zero]
  refine ⟨ζ, ⟨ ?_, ⟨L, rfl⟩⟩⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_tsum]
  have hterm : (fun i : ι ↦ w i * ∑' k : ℕ, |(ξ i k : ℝ) - (ζ i k : ℝ)|) =
      fun i : ι ↦ if i ∈ F then 0 else w i * ∑' k : ℕ, (ξ i k : ℝ) := by
    ext i
    by_cases hi : i ∈ F
    · simp [hi, hζ_coord_in hi]
    · simp only [hi, ↓reduceIte, hζ_coord_out hi, Nat.cast_zero, sub_zero]
      congr 1
      exact tsum_congr fun k ↦ abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ξ i k))
  rw [hterm]
  have hcompl : (∑' i : ι, if i ∈ F then (0 : ℝ) else w i * ∑' k : ℕ, (ξ i k : ℝ)) =
      ∑' i : {x // x ∉ F}, w i.1 * ∑' k : ℕ, (ξ i.1 k : ℝ) := by
    refine (tsum_congr fun i ↦ ?_).trans
      (tsum_subtype {x : ι | x ∉ F} (fun i : ι ↦ w i * ∑' k : ℕ, (ξ i k : ℝ))).symm
    by_cases hi : i ∈ F <;> simp [hi]
  rw [hcompl]
  exact hF

/-- On any countable site set `ι`, `WeightedNatConfig w hw` is a Polish space. -/
theorem instPolishSpace [Countable ι] : PolishSpace (WeightedNatConfig w hw) :=
  inferInstance

end Polish

/-! ### Exact Arzelà–Ascoli / Fréchet Relative-Compactness Characterization -/

section Compactness

variable {ι : Type*} {w : ι → ℝ} {hw : ∀ i, 0 < w i}

/-- **Relative-compactness characterization in `WeightedNatConfig w hw`**: a subset `K` of
`WeightedNatConfig w hw` has compact closure if and only if:
(1) `K` is bounded in `weightNorm`;
(2) `K` has uniformly small spatial tails outside finite subsets of `ι`; and
(3) at each site `i : ι`, there is a uniform cutoff `J` above which `ξ i k = 0` for all `ξ ∈ K`. -/
theorem isCompact_closure_iff (K : Set (WeightedNatConfig w hw)) :
    IsCompact (closure K) ↔
      (∃ M ≥ 0, ∀ ξ ∈ K, ξ.weightNorm ≤ M) ∧
      (∀ ε > 0, ∃ F : Finset ι, ∀ ξ ∈ K,
        (∑' i : ↥(Fᶜ : Set ι), w i.1 * ∑' k : ℕ, (ξ i.1 k : ℝ)) ≤ ε) ∧
      (∀ i : ι, ∃ J : ℕ, ∀ ξ ∈ K, ∀ k ≥ J, ξ i k = 0) := by
  classical
  have htb_cl : TotallyBounded (closure K) ↔ TotallyBounded K :=
    ⟨fun h ↦ h.subset subset_closure, fun h ↦ h.closure⟩
  rw [isCompact_iff_totallyBounded_isComplete,
    and_iff_left isClosed_closure.isComplete, htb_cl]
  refine ⟨fun htb ↦ ?_, fun ⟨⟨M, hM0, hM⟩, htail, hcut⟩ ↦ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · obtain ⟨M, hM⟩ := htb.isBounded.subset_closedBall (0 : WeightedNatConfig w hw)
      refine ⟨max M 0, le_max_right M 0, fun ξ hξ ↦ ?_⟩
      rw [weightNorm_eq_dist_zero]
      exact (Metric.mem_closedBall.mp (hM hξ)).trans (le_max_left M 0)
    · intro ε hε
      obtain ⟨t, ht_fin, hK_sub⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
      have h_each : ∀ ζ : t, ∃ F : Finset ι,
          (∑' i : ↥(Fᶜ : Set ι), w i.1 * ∑' k : ℕ, (ζ.1 i.1 k : ℝ)) ≤ ε / 2 := fun ζ ↦ by
        obtain ⟨F, hF⟩ :=
          (tendsto_tsum_compl_atTop_zero (fun i : ι ↦ w i * ∑' k : ℕ, (ζ.1 i k : ℝ))).eventually
            (Metric.closedBall_mem_nhds 0 (half_pos hε)) |>.exists
        have hnn : 0 ≤ ∑' a : {x // x ∉ F}, w a.1 * ∑' k : ℕ, (ζ.1 a.1 k : ℝ) :=
          tsum_nonneg fun b ↦ mul_nonneg (hw b.1).le (tsum_nonneg fun _ ↦ Nat.cast_nonneg _)
        change dist _ 0 ≤ ε / 2 at hF
        rw [Real.dist_0_eq_abs, abs_of_nonneg hnn] at hF
        exact ⟨F, hF⟩
      choose Fζ hFζ using h_each
      let _ : Fintype t := ht_fin.fintype
      let F : Finset ι := Finset.univ.biUnion Fζ
      refine ⟨F, fun ξ hξ ↦ ?_⟩
      rcases mem_iUnion₂.mp (hK_sub hξ) with ⟨ζ, hζt, hdist⟩
      rw [Metric.mem_ball] at hdist
      let z : t := ⟨ζ, hζt⟩
      have hsub : Fζ z ⊆ F := Finset.subset_biUnion_of_mem Fζ (Finset.mem_univ z)
      have hζ_tail : (∑' i : ↥(Fᶜ : Set ι), w i.1 * ∑' k : ℕ, (ζ i.1 k : ℝ)) ≤ ε / 2 := by
        have h1 : (∑' i : ↥(Fᶜ : Set ι), w i.1 * ∑' k : ℕ, (ζ i.1 k : ℝ)) =
            ∑' i : ι, (Fᶜ : Set ι).indicator (fun j ↦ w j * ∑' k : ℕ, (ζ j k : ℝ)) i :=
          tsum_subtype (Fᶜ : Set ι) (fun j ↦ w j * ∑' k : ℕ, (ζ j k : ℝ))
        have h2 : (∑' i : ↥((Fζ z)ᶜ : Set ι), w i.1 * ∑' k : ℕ, (ζ i.1 k : ℝ)) =
            ∑' i : ι, ((Fζ z)ᶜ : Set ι).indicator (fun j ↦ w j * ∑' k : ℕ, (ζ j k : ℝ)) i :=
          tsum_subtype ((Fζ z)ᶜ : Set ι) (fun j ↦ w j * ∑' k : ℕ, (ζ j k : ℝ))
        rw [h1]
        refine (Summable.tsum_le_tsum (fun i ↦ ?_)
          (ζ.summable_weighted.indicator _) (ζ.summable_weighted.indicator _)).trans
          (h2 ▸ hFζ z)
        by_cases hi : i ∈ F
        · by_cases hz : i ∈ Fζ z
          · simp [hi, hz]
          · simp only [mem_compl_iff, Finset.mem_coe, hi, not_true_eq_false,
              indicator_of_notMem, hz, not_false_eq_true, indicator_of_mem]
            exact mul_nonneg (hw i).le (tsum_nonneg fun _ ↦ Nat.cast_nonneg _)
        · have hz : i ∉ Fζ z := fun h ↦ hi (hsub h)
          simp [hi, hz]
      have hs_diff_full : Summable fun i : ι ↦ w i * ∑' k : ℕ, |(ξ i k : ℝ) - (ζ i k : ℝ)| := by
        have heq : (fun i : ι ↦ w i * ∑' k : ℕ, |(ξ i k : ℝ) - (ζ i k : ℝ)|) =
            fun i : ι ↦ w i * ‖(ξ.toWeightedLp - ζ.toWeightedLp) i‖ := by
          ext i
          congr 1
          rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
          simp [WeightedLp.sub_apply]
        rw [heq]
        exact WeightedLp.summable_mul_norm_one (ξ.toWeightedLp - ζ.toWeightedLp)
      have hdiff_tail :
          (∑' i : ↥(Fᶜ : Set ι), w i.1 * ∑' k : ℕ, |(ξ i.1 k : ℝ) - (ζ i.1 k : ℝ)|) ≤
            dist ξ ζ := by
        rw [dist_eq_tsum,
          tsum_subtype (Fᶜ : Set ι) (fun j : ι ↦ w j * ∑' k : ℕ, |(ξ j k : ℝ) - (ζ j k : ℝ)|)]
        refine Summable.tsum_le_tsum (fun i ↦ ?_) (hs_diff_full.indicator _) hs_diff_full
        by_cases hi : i ∈ F
        · rw [indicator_of_notMem (by simp [hi])]
          exact mul_nonneg (hw i).le (tsum_nonneg fun _ ↦ abs_nonneg _)
        · rw [indicator_of_mem (by simp [hi])]
      have hpt : ∀ b : ↥(Fᶜ : Set ι),
          w b.1 * ∑' k : ℕ, (ξ b.1 k : ℝ) ≤
            (w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - (ζ b.1 k : ℝ)|) +
              (w b.1 * ∑' k : ℕ, (ζ b.1 k : ℝ)) := fun b ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hw b.1).le
        have hs_abs : Summable fun k : ℕ ↦ |(ξ b.1 k : ℝ) - (ζ b.1 k : ℝ)| :=
          ((ξ.summable_site b.1).sub (ζ.summable_site b.1)).abs
        rw [← hs_abs.tsum_add (ζ.summable_site b.1)]
        exact (ξ.summable_site b.1).tsum_le_tsum
          (fun k ↦ by linarith [le_abs_self ((ξ b.1 k : ℝ) - (ζ b.1 k : ℝ))])
          (hs_abs.add (ζ.summable_site b.1))
      have hs_ξ_sub : Summable fun b : ↥(Fᶜ : Set ι) ↦ w b.1 * ∑' k : ℕ, (ξ b.1 k : ℝ) :=
        ξ.summable_weighted.subtype _
      have hs_ζ_sub : Summable fun b : ↥(Fᶜ : Set ι) ↦ w b.1 * ∑' k : ℕ, (ζ b.1 k : ℝ) :=
        ζ.summable_weighted.subtype _
      have hs_d_sub :
          Summable fun b : ↥(Fᶜ : Set ι) ↦ w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - (ζ b.1 k : ℝ)| :=
        hs_diff_full.subtype _
      calc (∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, (ξ b.1 k : ℝ))
          ≤ ∑' b : ↥(Fᶜ : Set ι),
              ((w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - (ζ b.1 k : ℝ)|) +
                (w b.1 * ∑' k : ℕ, (ζ b.1 k : ℝ))) :=
            hs_ξ_sub.tsum_le_tsum hpt (hs_d_sub.add hs_ζ_sub)
        _ = (∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - (ζ b.1 k : ℝ)|) +
              ∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, (ζ b.1 k : ℝ) :=
            hs_d_sub.tsum_add hs_ζ_sub
        _ ≤ dist ξ ζ + ε / 2 := add_le_add hdiff_tail hζ_tail
        _ ≤ ε / 2 + ε / 2 := add_le_add hdist.le le_rfl
        _ = ε := add_halves ε
    · intro i
      obtain ⟨t, ht_fin, hK_sub⟩ := Metric.totallyBounded_iff.mp htb (w i / 2) (half_pos (hw i))
      have hJζ : ∀ ζ : t, ∃ J : ℕ, ∀ k ≥ J, ζ.1 i k = 0 := fun ζ ↦
        eventually_atTop.mp (ζ.1.eventually_eq_zero_at_site i)
      choose Jζ hJζ using hJζ
      let _ : Fintype t := ht_fin.fintype
      let J : ℕ := Finset.univ.sup Jζ
      refine ⟨J, fun ξ hξ k hk ↦ ?_⟩
      rcases mem_iUnion₂.mp (hK_sub hξ) with ⟨ζ, hζt, hdist⟩
      rw [Metric.mem_ball] at hdist
      let z : t := ⟨ζ, hζt⟩
      have hζ0 : ζ i k = 0 :=
        hJζ z k ((Finset.le_sup (f := Jζ) (Finset.mem_univ z)).trans hk)
      have hle := (mul_abs_sub_le_dist ξ ζ i k).trans_lt hdist
      rw [hζ0, Nat.cast_zero, sub_zero,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ξ i k))] at hle
      have hlt : (ξ i k : ℝ) < 1 / 2 := by
        have hmul : w i * (ξ i k : ℝ) < w i * (1 / 2) := by linarith
        exact (mul_lt_mul_iff_right₀ (hw i)).mp hmul
      by_contra hne
      have h1 : (1 : ℝ) ≤ (ξ i k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
      linarith
  · rw [Metric.totallyBounded_iff]
    intro ε hε
    obtain ⟨F, hF⟩ := htail (ε / 3) (by positivity)
    choose J hJ using hcut
    let B : ι → ℕ := fun i ↦ ⌊M / w i⌋₊
    have hcoord_le : ∀ {ξ : WeightedNatConfig w hw}, ξ ∈ K → ∀ (i : ι) (k : ℕ), ξ i k ≤ B i := by
      intro ξ hξ i k
      have hk_le : (ξ i k : ℝ) ≤ ∑' m : ℕ, (ξ i m : ℝ) :=
        (ξ.summable_site i).le_tsum k fun _ _ ↦ Nat.cast_nonneg _
      have hmul_le : w i * (ξ i k : ℝ) ≤ M :=
        (mul_le_mul_of_nonneg_left hk_le (hw i).le).trans
          ((ξ.mul_siteMass_le_weightNorm i).trans (hM ξ hξ))
      have hdiv : (ξ i k : ℝ) ≤ M / w i := (le_div_iff₀ (hw i)).mpr (by linarith)
      exact Nat.le_floor hdiv
    let Table : Type _ := ∀ i : F, Fin (J i.1) → Fin (B i.1 + 1)
    let code : K → Table := fun ξ i k ↦
      ⟨ξ.1 i.1 k.1, Nat.lt_succ_of_le (hcoord_le ξ.2 i.1 k.1)⟩
    let Active : Set Table := range code
    have hActive_fin : Active.Finite := Set.toFinite Active
    have hrep : ∀ τ : Active, ∃ ξ : K, code ξ = τ.1 := fun τ ↦ τ.2
    choose rep hrep using hrep
    refine ⟨range (fun τ : Active ↦ (rep τ).1), ?_, fun ξ hξ ↦ ?_⟩
    · have _ : Finite Active := hActive_fin
      exact Set.finite_range _
    · let ξK : K := ⟨ξ, hξ⟩
      let τ : Active := ⟨code ξK, ⟨ξK, rfl⟩⟩
      refine mem_iUnion₂.mpr ⟨(rep τ).1, ⟨τ, rfl⟩, ?_⟩
      rw [Metric.mem_ball]
      have hagree_F : ∀ {i : ι}, i ∈ F → ∀ k : ℕ, ξ i k = (rep τ).1 i k := by
        intro i hi k
        by_cases hk : k < J i
        · have hfun := congrFun (congrFun (hrep τ) ⟨i, hi⟩) ⟨k, hk⟩
          exact (Fin.mk.inj_iff.mp hfun).symm
        · rw [hJ i ξ hξ k (le_of_not_gt hk), hJ i (rep τ).1 (rep τ).2 k (le_of_not_gt hk)]
      rw [dist_eq_tsum]
      have hterm_eq :
          (fun i : ι ↦ w i * ∑' k : ℕ, |(ξ i k : ℝ) - ((rep τ).1 i k : ℝ)|) =
            (Fᶜ : Set ι).indicator
              (fun i : ι ↦ w i * ∑' k : ℕ, |(ξ i k : ℝ) - ((rep τ).1 i k : ℝ)|) := by
        ext i
        by_cases hi : i ∈ F
        · simp [hi, hagree_F hi]
        · simp [hi]
      rw [hterm_eq, ← tsum_subtype (Fᶜ : Set ι)]
      have hs_ξ : Summable fun b : ↥(Fᶜ : Set ι) ↦ w b.1 * ∑' k : ℕ, (ξ b.1 k : ℝ) :=
        ξ.summable_weighted.subtype _
      have hs_r : Summable fun b : ↥(Fᶜ : Set ι) ↦ w b.1 * ∑' k : ℕ, ((rep τ).1 b.1 k : ℝ) :=
        (rep τ).1.summable_weighted.subtype _
      have hpt_le : ∀ (b : ↥(Fᶜ : Set ι)) (k : ℕ),
          |(ξ b.1 k : ℝ) - ((rep τ).1 b.1 k : ℝ)| ≤
            (ξ b.1 k : ℝ) + ((rep τ).1 b.1 k : ℝ) := fun b k ↦
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (ξ b.1 k)),
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) ((rep τ).1 b.1 k))])
      have hs_d :
          Summable fun b : ↥(Fᶜ : Set ι) ↦
            w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - ((rep τ).1 b.1 k : ℝ)| := by
        refine Summable.of_nonneg_of_le
          (fun b ↦ mul_nonneg (hw b.1).le (tsum_nonneg fun _ ↦ abs_nonneg _))
          (fun b ↦ ?_) (hs_ξ.add hs_r)
        rw [← mul_add, ← (ξ.summable_site b.1).tsum_add ((rep τ).1.summable_site b.1)]
        refine mul_le_mul_of_nonneg_left ?_ (hw b.1).le
        exact (((ξ.summable_site b.1).sub ((rep τ).1.summable_site b.1)).abs).tsum_le_tsum
          (hpt_le b) ((ξ.summable_site b.1).add ((rep τ).1.summable_site b.1))
      have hle_sum :
          (∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - ((rep τ).1 b.1 k : ℝ)|) ≤
            (∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, (ξ b.1 k : ℝ)) +
              ∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, ((rep τ).1 b.1 k : ℝ) := by
        rw [← hs_ξ.tsum_add hs_r]
        refine hs_d.tsum_le_tsum (fun b ↦ ?_) (hs_ξ.add hs_r)
        rw [← mul_add, ← (ξ.summable_site b.1).tsum_add ((rep τ).1.summable_site b.1)]
        refine mul_le_mul_of_nonneg_left ?_ (hw b.1).le
        exact (((ξ.summable_site b.1).sub ((rep τ).1.summable_site b.1)).abs).tsum_le_tsum
          (hpt_le b) ((ξ.summable_site b.1).add ((rep τ).1.summable_site b.1))
      calc (∑' b : ↥(Fᶜ : Set ι), w b.1 * ∑' k : ℕ, |(ξ b.1 k : ℝ) - ((rep τ).1 b.1 k : ℝ)|)
          ≤ ε / 3 + ε / 3 := hle_sum.trans (add_le_add (hF ξ hξ) (hF (rep τ).1 (rep τ).2))
        _ < ε := by linarith

end Compactness

/-! ### Concrete Examples on `ℤ` -/

section Witnesses

/-- On `ℤ` with quadratic decay weight `1 / (1 + |i|)^2`, `WeightedNatConfig` is Polish. -/
theorem polishSpace_int_quadraticWeight :
    PolishSpace (WeightedNatConfig (fun i : ℤ ↦ 1 / (1 + |(i : ℝ)|) ^ 2)
      (fun i ↦ by positivity)) :=
  inferInstance

/-- Condition (3) of `isCompact_closure_iff` is necessary: the bounded, spatially
supported family `{single 0 k | k : ℕ}` at site `0 : ℤ` fails to have compact closure because
active type indices are unbounded. -/
theorem not_isCompact_closure_unitTypeSweep :
    ¬ IsCompact (closure (range fun k : ℕ ↦
      single (fun i : ℤ ↦ 1 / (1 + |(i : ℝ)|) ^ 2) (fun i ↦ by positivity) 0 k)) := by
  rw [isCompact_closure_iff]
  rintro ⟨_, _, hcut⟩
  obtain ⟨J, hJ⟩ := hcut 0
  have h1 := hJ (single (fun i : ℤ ↦ 1 / (1 + |(i : ℝ)|) ^ 2) (fun i ↦ by positivity) 0 J)
    ⟨J, rfl⟩ J le_rfl
  rw [single_apply_self] at h1
  exact one_ne_zero h1

end Witnesses

end WeightedNatConfig

end SequenceSpace

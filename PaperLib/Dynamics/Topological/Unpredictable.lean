/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Poisson Stability and Unpredictability in Discrete and Continuous Time

This module develops discrete-time and continuous-time Poisson stability and unpredictability
for sequences `s : ℤ → X` and functions `f : ℝ → X` valued in pseudometric and seminormed spaces:

1. **Discrete-time theory** (`[PseudoMetricSpace X]`): `IsPoissonStableSeqAlong`,
   `IsPoissonStableSeq`, `HasUnpredictabilityPropertySeqAlong`, `IsUnpredictableSeq`, reindexing,
   isometry, `ContinuousLinearEquiv`, and nonzero scalar-multiple invariance.
2. **Canonical 2-adic binary witness**: `unpredictableBoolSeq` and `unpredictableZeroOneSeq` via
   parity of `padicValNat 2 n.natAbs`, shift-invariance modulo `2 ^ (2 * k)`, and unpredictability.
3. **Continuous-time theory** (`[PseudoMetricSpace X]`, `[SeminormedAddCommGroup E]`):
   `IsPoissonStableAlong`, `IsPoissonStable`, `HasUnpredictabilityPropertyAlong`, `IsUnpredictable`,
   compact-interval characterization, reindexing, time-shift, uniformly continuous/Lipschitz and
   algebraic closure, `ContinuousLinearEquiv` invariance, and non-unpredictability of periodic maps.
4. **Periodic-perturbation invariance**: uniform continuity and boundedness of continuous periodic
   functions (`uniformContinuous_of_continuous_periodic`,
   `isBounded_range_of_continuous_periodic`) and `IsUnpredictable (f + g) ↔ IsUnpredictable f`
   (`IsUnpredictable.add_periodic`, `isUnpredictable_add_periodic_iff`).
5. **Continuous and `[Nontrivial]` witnesses**: `piecewiseLinearOfSeq`, continuity, boundedness,
   unpredictability for `unpredictableZeroOneSeq`, and nontrivial existence/nonexistence witnesses.

## Main declarations

* `Dynamics.IsPoissonStableSeqAlong`, `Dynamics.IsPoissonStableSeq`,
  `Dynamics.HasUnpredictabilityPropertySeqAlong`, `Dynamics.IsUnpredictableSeq` (`_def`/`_iff`),
  and invariance lemmas (`comp_tendsto`, `comp`, `comp_isometry`, `comp_continuousLinearEquiv`,
  `smul_const`, `not_isUnpredictableSeq_const`).
* `Dynamics.unpredictableBoolSeq`, `Dynamics.unpredictableZeroOneSeq` (`_def`),
  `Dynamics.unpredictableBoolSeq_add_pow_four_eq`, `Dynamics.unpredictableBoolSeq_pow_four`,
  `Dynamics.unpredictableBoolSeq_two_mul_pow_four`, and
  `Dynamics.isUnpredictableSeq_unpredictableZeroOneSeq`.
* `Dynamics.IsPoissonStableAlong`, `Dynamics.IsPoissonStable`,
  `Dynamics.HasUnpredictabilityPropertyAlong`, `Dynamics.IsUnpredictable` (`_def`/`_iff`),
  `Dynamics.isPoissonStableAlong_iff_forall_Icc`, closure/invariance lemmas (`comp_tendsto`,
  `comp`, `comp_add_right`, `comp_uniformContinuous`, `comp_lipschitzWith`, `neg`, `add`, `sub`,
  `smul`, `isUnpredictable_smul_const`, `*_comp_continuousLinearEquiv_iff`), and
  `Dynamics.not_isUnpredictable_of_periodic`.
* `Dynamics.uniformContinuous_of_continuous_periodic`,
  `Dynamics.isBounded_range_of_continuous_periodic`, `Dynamics.IsUnpredictable.add_periodic`,
  `Dynamics.isUnpredictable_add_periodic_iff`.
* `Dynamics.piecewiseLinearOfSeq` (`_def`/`_int`/`_add_int`),
  `Dynamics.continuous_piecewiseLinearOfSeq`, `Dynamics.piecewiseLinearOfSeq_mem_Icc`,
  `Dynamics.isUnpredictable_piecewiseLinearOfSeq_unpredictableZeroOneSeq`,
  `Dynamics.exists_isUnpredictable_continuous_bdd`,
  `Dynamics.exists_not_isUnpredictable_continuous_bdd`.
-/

public section

namespace Dynamics

open Filter Set
open scoped Topology

private lemma periodic_abs {X : Type*} {g : ℝ → X} {T : ℝ} (hg : Function.Periodic g T) :
    Function.Periodic g |T| := by
  rcases le_or_gt 0 T with hT | hT
  · simpa only [abs_of_nonneg hT] using hg
  · simpa only [abs_of_neg hT] using hg.neg

private lemma fracPart_mem_Ico {P : ℝ} (hP : 0 < P) (x : ℝ) :
    x - (⌊x / P⌋ : ℝ) * P ∈ Set.Ico 0 P :=
  ⟨by linarith [(le_div_iff₀ hP).mp (Int.floor_le (x / P))],
   by linarith [(div_lt_iff₀ hP).mp (Int.lt_floor_add_one (x / P))]⟩

private lemma dist_smul_const {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : ℝ) (v : G) : dist (a • v) (b • v) = dist a b * ‖v‖ := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, ← Real.dist_eq]

private lemma lt_two_pow_two_mul (k : ℕ) : k < 2 ^ (2 * k) :=
  (Nat.le_mul_of_pos_left k (by decide)).trans_lt Nat.lt_two_pow_self

/-! ### Discrete-Time Poisson Stability and Unpredictability -/

section DiscreteDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- `s : ℤ → X` is Poisson stable along `t : ℕ → ℤ` if `t → +∞` and `s (i + t n) → s i`. -/
def IsPoissonStableSeqAlong (s : ℤ → X) (t : ℕ → ℤ) : Prop :=
  Tendsto t atTop atTop ∧ ∀ i : ℤ, Tendsto (fun n ↦ s (i + t n)) atTop (𝓝 (s i))

/-- Definitional unfolding of `Dynamics.IsPoissonStableSeqAlong`. -/
theorem isPoissonStableSeqAlong_def (s : ℤ → X) (t : ℕ → ℤ) :
    IsPoissonStableSeqAlong s t =
      (Tendsto t atTop atTop ∧ ∀ i : ℤ, Tendsto (fun n ↦ s (i + t n)) atTop (𝓝 (s i))) := by rfl

/-- Characterization of `Dynamics.IsPoissonStableSeqAlong`. -/
@[grind =] theorem isPoissonStableSeqAlong_iff {s : ℤ → X} {t : ℕ → ℤ} :
    IsPoissonStableSeqAlong s t ↔
      Tendsto t atTop atTop ∧ ∀ i : ℤ, Tendsto (fun n ↦ s (i + t n)) atTop (𝓝 (s i)) := by rfl

/-- `s : ℤ → X` is Poisson stable if it is Poisson stable along some `t : ℕ → ℤ`. -/
def IsPoissonStableSeq (s : ℤ → X) : Prop := ∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t

/-- Definitional unfolding of `Dynamics.IsPoissonStableSeq`. -/
theorem isPoissonStableSeq_def (s : ℤ → X) :
    IsPoissonStableSeq s = (∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t) := by rfl

/-- Characterization of `Dynamics.IsPoissonStableSeq`. -/
@[grind =] theorem isPoissonStableSeq_iff {s : ℤ → X} :
    IsPoissonStableSeq s ↔ ∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t := by rfl

/-- `s : ℤ → X` has the unpredictability separation property along `t : ℕ → ℤ` if there exist
`ε > 0` and `r : ℕ → ℤ` diverging to `+∞` with `ε ≤ dist (s (r n + t n)) (s (r n))` for all `n`. -/
def HasUnpredictabilityPropertySeqAlong (s : ℤ → X) (t : ℕ → ℤ) : Prop :=
  ∃ ε > 0, ∃ r : ℕ → ℤ, Tendsto r atTop atTop ∧ ∀ n : ℕ, ε ≤ dist (s (r n + t n)) (s (r n))

/-- Definitional unfolding of `Dynamics.HasUnpredictabilityPropertySeqAlong`. -/
theorem hasUnpredictabilityPropertySeqAlong_def (s : ℤ → X) (t : ℕ → ℤ) :
    HasUnpredictabilityPropertySeqAlong s t =
      (∃ ε > 0, ∃ r : ℕ → ℤ,
        Tendsto r atTop atTop ∧ ∀ n : ℕ, ε ≤ dist (s (r n + t n)) (s (r n))) := by rfl

/-- Characterization of `Dynamics.HasUnpredictabilityPropertySeqAlong`. -/
@[grind =] theorem hasUnpredictabilityPropertySeqAlong_iff {s : ℤ → X} {t : ℕ → ℤ} :
    HasUnpredictabilityPropertySeqAlong s t ↔
      ∃ ε > 0, ∃ r : ℕ → ℤ,
        Tendsto r atTop atTop ∧ ∀ n : ℕ, ε ≤ dist (s (r n + t n)) (s (r n)) := by rfl

/-- `s : ℤ → X` is unpredictable if it is Poisson stable and unpredictable along some `t`. -/
def IsUnpredictableSeq (s : ℤ → X) : Prop :=
  ∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t ∧ HasUnpredictabilityPropertySeqAlong s t

/-- Definitional unfolding of `Dynamics.IsUnpredictableSeq`. -/
theorem isUnpredictableSeq_def (s : ℤ → X) :
    IsUnpredictableSeq s =
      (∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t ∧ HasUnpredictabilityPropertySeqAlong s t) := by rfl

/-- Characterization of `Dynamics.IsUnpredictableSeq`. -/
@[grind =] theorem isUnpredictableSeq_iff {s : ℤ → X} :
    IsUnpredictableSeq s ↔
      ∃ t : ℕ → ℤ, IsPoissonStableSeqAlong s t ∧ HasUnpredictabilityPropertySeqAlong s t := by rfl

/-- Every unpredictable sequence is Poisson stable. -/
theorem IsUnpredictableSeq.isPoissonStableSeq {s : ℤ → X} (hs : IsUnpredictableSeq s) :
    IsPoissonStableSeq s := let ⟨t, hps, _⟩ := hs; ⟨t, hps⟩

/-- Discrete Poisson stability along `t` is preserved under reindexing by `φ → ∞`. -/
theorem IsPoissonStableSeqAlong.comp_tendsto {s : ℤ → X} {t : ℕ → ℤ}
    (hs : IsPoissonStableSeqAlong s t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsPoissonStableSeqAlong s (t ∘ φ) := ⟨hs.1.comp hφ, fun i ↦ (hs.2 i).comp hφ⟩

/-- The discrete unpredictability separation property along `t` is preserved under reindexing by
`φ → ∞`. -/
theorem HasUnpredictabilityPropertySeqAlong.comp_tendsto {s : ℤ → X} {t : ℕ → ℤ}
    (hs : HasUnpredictabilityPropertySeqAlong s t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasUnpredictabilityPropertySeqAlong s (t ∘ φ) :=
  let ⟨ε, hε, r, hr_tend, hr⟩ := hs; ⟨ε, hε, r ∘ φ, hr_tend.comp hφ, fun n ↦ hr (φ n)⟩

/-- Post-composition with an isometry preserves discrete unpredictability. -/
theorem IsUnpredictableSeq.comp_isometry {Y : Type*} [PseudoMetricSpace Y] {s : ℤ → X}
    {g : X → Y} (hs : IsUnpredictableSeq s) (hg : Isometry g) : IsUnpredictableSeq (g ∘ s) := by
  obtain ⟨t, ⟨ht, hps⟩, ε, hε, r, hr_tend, hr⟩ := hs
  refine ⟨t, ⟨ht, fun i ↦ (hg.continuous.tendsto (s i)).comp (hps i)⟩,
    ε, hε, r, hr_tend, fun n ↦ ?_⟩
  simpa only [Function.comp_apply, hg.dist_eq] using hr n

/-- A constant sequence is never unpredictable. -/
theorem not_isUnpredictableSeq_const (c : X) : ¬ IsUnpredictableSeq (fun _ : ℤ ↦ c) := by
  rintro ⟨_, _, ε, hε, _, _, hr⟩
  linarith [show ε ≤ 0 by simpa only [dist_self] using hr 0]

end DiscreteDefinitions

section DiscreteNormed

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma dist_le_opNorm_symm_mul (L : E ≃L[ℝ] F) (x y : E) :
    dist x y ≤ ‖(L.symm : F →L[ℝ] E)‖ * dist (L x) (L y) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using
    (L.symm : F →L[ℝ] E).le_opNorm (L (x - y))

private lemma norm_symm_pos_of_lower_bound (L : E ≃L[ℝ] F) {x y : E} {ε : ℝ}
    (hε : 0 < ε) (hxy : ε ≤ dist x y) : 0 < ‖(L.symm : F →L[ℝ] E)‖ := by
  have hle := hxy.trans (dist_le_opNorm_symm_mul L x y)
  rcases (norm_nonneg (L.symm : F →L[ℝ] E)).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul] at hle; linarith
  · exact hpos

/-- Post-composition with a continuous linear equivalence preserves discrete unpredictability. -/
theorem IsUnpredictableSeq.comp_continuousLinearEquiv {s : ℤ → E} (hs : IsUnpredictableSeq s)
    (L : E ≃L[ℝ] F) : IsUnpredictableSeq (L ∘ s) := by
  obtain ⟨t, ⟨ht, hps⟩, ε, hε, r, hr_tend, hr⟩ := hs
  have hC := norm_symm_pos_of_lower_bound L hε (hr 0)
  refine ⟨t, ⟨ht, fun i ↦ (L.continuous.tendsto (s i)).comp (hps i)⟩,
    ε / ‖(L.symm : F →L[ℝ] E)‖, div_pos hε hC, r, hr_tend, fun n ↦ ?_⟩
  exact (div_le_iff₀' hC).mpr ((hr n).trans (dist_le_opNorm_symm_mul L _ _))

/-- Scaling an unpredictable real sequence by a nonzero vector produces an unpredictable
sequence. -/
theorem IsUnpredictableSeq.smul_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : ℤ → ℝ} (hs : IsUnpredictableSeq s) {v : G} (hv : v ≠ 0) :
    IsUnpredictableSeq (fun n ↦ s n • v) := by
  obtain ⟨t, ⟨ht, hps⟩, ε, hε, r, hr_tend, hr⟩ := hs
  refine ⟨t, ⟨ht, fun i ↦ (hps i).smul_const v⟩,
    ε * ‖v‖, mul_pos hε (norm_pos_iff.mpr hv), r, hr_tend, fun n ↦ ?_⟩
  rw [dist_smul_const]; exact mul_le_mul_of_nonneg_right (hr n) (norm_nonneg v)

end DiscreteNormed

/-! ### Canonical 2-Adic Unpredictable Binary Sequence -/

section TwoAdicSequence

/-- Canonical 2-adic Boolean sequence: `true` iff `padicValNat 2 n.natAbs` is even. -/
def unpredictableBoolSeq (n : ℤ) : Bool := decide (Even (padicValNat 2 n.natAbs))

/-- Definitional unfolding of `Dynamics.unpredictableBoolSeq`. -/
theorem unpredictableBoolSeq_def (n : ℤ) :
    unpredictableBoolSeq n = decide (Even (padicValNat 2 n.natAbs)) := by rfl

/-- Canonical 2-adic `{0, 1}`-valued real sequence. -/
def unpredictableZeroOneSeq (n : ℤ) : ℝ := if unpredictableBoolSeq n then 1 else 0

/-- Definitional unfolding of `Dynamics.unpredictableZeroOneSeq`. -/
theorem unpredictableZeroOneSeq_def (n : ℤ) :
    unpredictableZeroOneSeq n = if unpredictableBoolSeq n then 1 else 0 := by rfl

private lemma unpredictableZeroOneSeq_mem_Icc (n : ℤ) :
    unpredictableZeroOneSeq n ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unpredictableZeroOneSeq_def]; split_ifs <;> norm_num

private lemma padicValNat_two_pow_mul_odd (a q : ℕ) (hq : ¬ 2 ∣ q) :
    padicValNat 2 (2 ^ a * q) = a := by
  have hq0 : q ≠ 0 := fun h ↦ hq (h ▸ dvd_zero 2)
  rw [Nat.padicValNat_def, multiplicity_base_pow_mul (by decide) hq0,
    multiplicity_eq_zero_of_not_dvd hq, zero_add]

private lemma padicValNat_two_pow_int (e : ℕ) : padicValNat 2 ((2 : ℤ) ^ e).natAbs = e := by
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl, Nat.padicValNat_def,
    multiplicity_base_pow (by decide : 1 < 2)]

/-- Shifting by `2 ^ (2 * k)` preserves `Dynamics.unpredictableBoolSeq` on `|i| < 2 ^ (2 * k)`. -/
theorem unpredictableBoolSeq_add_pow_four_eq {k : ℕ} {i : ℤ}
    (hi : |i| < (2 : ℤ) ^ (2 * k)) :
    unpredictableBoolSeq (i + (2 : ℤ) ^ (2 * k)) = unpredictableBoolSeq i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [zero_add, unpredictableBoolSeq_def, unpredictableBoolSeq_def, padicValNat_two_pow_int,
      Int.natAbs_zero, Nat.padicValNat_def, multiplicity_zero_right]
    simp only [even_two, Even.mul_right, Even.zero, decide_true]
  · set m : ℕ := i.natAbs; have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hi0
    have hm_lt : m < 2 ^ (2 * k) := by
      exact_mod_cast (by simpa [m, Int.natCast_natAbs] using hi : (m : ℤ) < (2 : ℤ) ^ (2 * k))
    set a : ℕ := padicValNat 2 m; set q : ℕ := m.divMaxPow 2
    have hmul : 2 ^ a * q = m := by rw [mul_comm]; exact Nat.divMaxPow_mul_pow_padicValNat 2 m
    have hq_odd : ¬ 2 ∣ q := Nat.not_dvd_divMaxPow (by decide) hm0
    have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h ↦ hq_odd (h ▸ dvd_zero 2)
    have ha_lt : a < 2 * k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
      ((Nat.le_mul_of_pos_right _ hq_pos).trans_eq hmul).trans_lt hm_lt
    set d : ℕ := 2 * k - a
    have h2pow : 2 ^ (2 * k) = 2 ^ a * 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le ha_lt.le]
    have hdvd_d : 2 ∣ 2 ^ d := dvd_pow_self 2 (Nat.sub_pos_of_lt ha_lt).ne'
    have hval : padicValNat 2 (i + (2 : ℤ) ^ (2 * k)).natAbs = a := by
      rcases le_or_gt 0 i with hi_nn | hi_neg
      · have hnat : (i + (2 : ℤ) ^ (2 * k)).natAbs = 2 ^ a * (q + 2 ^ d) := by
          rw [(Int.natAbs_of_nonneg hi_nn).symm,
            show (2 : ℤ) ^ (2 * k) = ((2 ^ (2 * k) : ℕ) : ℤ) by norm_cast,
            ← Int.natCast_add, Int.natAbs_natCast, show i.natAbs = m from rfl,
            ← hmul, h2pow, ← mul_add]
        rw [hnat]
        exact padicValNat_two_pow_mul_odd a _ fun h ↦ hq_odd ((Nat.dvd_add_left hdvd_d).mp h)
      · have hi_eq : i = -(m : ℤ) := by have := Int.ofNat_natAbs_of_nonpos hi_neg.le; omega
        have hnat : (i + (2 : ℤ) ^ (2 * k)).natAbs = 2 ^ a * (2 ^ d - q) := by
          rw [show i + (2 : ℤ) ^ (2 * k) = ((2 ^ (2 * k) - m : ℕ) : ℤ) by
            rw [hi_eq, Nat.cast_sub hm_lt.le]; push_cast; ring,
            Int.natAbs_natCast, h2pow, ← hmul, ← Nat.mul_sub]
        have hq_le : q ≤ 2 ^ d := by
          have : 2 ^ a * q < 2 ^ a * 2 ^ d := by rw [hmul, ← h2pow]; exact hm_lt
          exact ((Nat.mul_lt_mul_left (by positivity)).mp this).le
        rw [hnat]
        exact padicValNat_two_pow_mul_odd a _ fun h ↦
          hq_odd ((Nat.dvd_add_right h).mp (by rwa [Nat.sub_add_cancel hq_le]))
    simp only [unpredictableBoolSeq_def, hval, a, m]

/-- `Dynamics.unpredictableBoolSeq` evaluates to `true` at every even power of `2`. -/
theorem unpredictableBoolSeq_pow_four (k : ℕ) :
    unpredictableBoolSeq ((2 : ℤ) ^ (2 * k)) = true := by
  rw [unpredictableBoolSeq_def, padicValNat_two_pow_int]
  simp only [even_two, Even.mul_right, decide_true]

/-- `Dynamics.unpredictableBoolSeq` evaluates to `false` at `2 ^ (2 * k) + 2 ^ (2 * k)`. -/
theorem unpredictableBoolSeq_two_mul_pow_four (k : ℕ) :
    unpredictableBoolSeq ((2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (2 * k)) = false := by
  rw [show (2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (2 * k + 1) by ring,
    unpredictableBoolSeq_def, padicValNat_two_pow_int, decide_eq_false_iff_not,
    Nat.not_even_iff_odd]
  exact ⟨k, rfl⟩

/-- `Dynamics.unpredictableZeroOneSeq` is Poisson stable along `k ↦ 2 ^ (2 * k)`. -/
theorem isPoissonStableSeqAlong_unpredictableZeroOneSeq :
    IsPoissonStableSeqAlong unpredictableZeroOneSeq (fun k ↦ (2 : ℤ) ^ (2 * k)) := by
  refine ⟨tendsto_atTop_atTop.mpr fun b ↦ ⟨b.natAbs, fun k hk ↦ ?_⟩, fun i ↦ ?_⟩
  · have h1 : (b.natAbs : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have h2 : (k : ℤ) ≤ (2 : ℤ) ^ (2 * k) := by exact_mod_cast (lt_two_pow_two_mul k).le
    linarith [Int.le_natAbs (a := b)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i.natAbs] with k hk
    have hlt : |i| < (2 : ℤ) ^ (2 * k) := by
      simpa [Int.natCast_natAbs] using
        (by exact_mod_cast hk.trans_lt (lt_two_pow_two_mul k) : (i.natAbs : ℤ) < (2 : ℤ) ^ (2 * k))
    simp only [unpredictableZeroOneSeq_def, unpredictableBoolSeq_add_pow_four_eq hlt]

/-- `Dynamics.unpredictableZeroOneSeq` has the unpredictability separation property along
`k ↦ 2 ^ (2 * k)`. -/
theorem hasUnpredictabilityPropertySeqAlong_unpredictableZeroOneSeq :
    HasUnpredictabilityPropertySeqAlong unpredictableZeroOneSeq (fun k ↦ (2 : ℤ) ^ (2 * k)) := by
  refine ⟨1, one_pos, fun k ↦ (2 : ℤ) ^ (2 * k),
    isPoissonStableSeqAlong_unpredictableZeroOneSeq.1, fun k ↦ ?_⟩
  simp only [unpredictableZeroOneSeq_def, unpredictableBoolSeq_two_mul_pow_four,
    unpredictableBoolSeq_pow_four, Bool.false_eq_true, ↓reduceIte, Real.dist_eq, zero_sub,
    abs_neg, abs_one, le_refl]

/-- `Dynamics.unpredictableZeroOneSeq` is an unpredictable real sequence. -/
theorem isUnpredictableSeq_unpredictableZeroOneSeq :
    IsUnpredictableSeq unpredictableZeroOneSeq :=
  ⟨fun k ↦ (2 : ℤ) ^ (2 * k), isPoissonStableSeqAlong_unpredictableZeroOneSeq,
    hasUnpredictabilityPropertySeqAlong_unpredictableZeroOneSeq⟩

end TwoAdicSequence

/-! ### Continuous-Time Poisson Stability and Unpredictability -/

section ContinuousDefinitions

variable {X : Type*} [PseudoMetricSpace X]

/-- `f : ℝ → X` is Poisson stable along `t : ℕ → ℝ` if `t → +∞` and `f (· + t n) → f` uniformly on
every compact `K ⊆ ℝ`. -/
def IsPoissonStableAlong (f : ℝ → X) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧
    ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s ↦ f (s + t n)) f atTop K

/-- Definitional unfolding of `Dynamics.IsPoissonStableAlong`. -/
theorem isPoissonStableAlong_def (f : ℝ → X) (t : ℕ → ℝ) :
    IsPoissonStableAlong f t =
      (Tendsto t atTop atTop ∧
        ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s ↦ f (s + t n)) f atTop K) := by rfl

/-- Characterization of `Dynamics.IsPoissonStableAlong`. -/
@[grind =] theorem isPoissonStableAlong_iff {f : ℝ → X} {t : ℕ → ℝ} :
    IsPoissonStableAlong f t ↔
      Tendsto t atTop atTop ∧
        ∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s ↦ f (s + t n)) f atTop K := by rfl

/-- `f : ℝ → X` is Poisson stable if it is Poisson stable along some `t : ℕ → ℝ`. -/
def IsPoissonStable (f : ℝ → X) : Prop := ∃ t : ℕ → ℝ, IsPoissonStableAlong f t

/-- Definitional unfolding of `Dynamics.IsPoissonStable`. -/
theorem isPoissonStable_def (f : ℝ → X) :
    IsPoissonStable f = (∃ t : ℕ → ℝ, IsPoissonStableAlong f t) := by rfl

/-- Characterization of `Dynamics.IsPoissonStable`. -/
@[grind =] theorem isPoissonStable_iff {f : ℝ → X} :
    IsPoissonStable f ↔ ∃ t : ℕ → ℝ, IsPoissonStableAlong f t := by rfl

/-- `f : ℝ → X` has the unpredictability separation property along `t : ℕ → ℝ` if there exist
`ε > 0`, `δ > 0`, and `s : ℕ → ℝ` diverging to `+∞` with `ε ≤ dist (f (r + t n)) (f r)` on
`[s n - δ, s n + δ]`. -/
def HasUnpredictabilityPropertyAlong (f : ℝ → X) (t : ℕ → ℝ) : Prop :=
  ∃ ε > 0, ∃ δ > 0, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
    ∀ n : ℕ, ∀ r ∈ Set.Icc (s n - δ) (s n + δ), ε ≤ dist (f (r + t n)) (f r)

/-- Definitional unfolding of `Dynamics.HasUnpredictabilityPropertyAlong`. -/
theorem hasUnpredictabilityPropertyAlong_def (f : ℝ → X) (t : ℕ → ℝ) :
    HasUnpredictabilityPropertyAlong f t =
      (∃ ε > 0, ∃ δ > 0, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        ∀ n : ℕ, ∀ r ∈ Set.Icc (s n - δ) (s n + δ), ε ≤ dist (f (r + t n)) (f r)) := by rfl

/-- Characterization of `Dynamics.HasUnpredictabilityPropertyAlong`. -/
@[grind =] theorem hasUnpredictabilityPropertyAlong_iff {f : ℝ → X} {t : ℕ → ℝ} :
    HasUnpredictabilityPropertyAlong f t ↔
      ∃ ε > 0, ∃ δ > 0, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        ∀ n : ℕ, ∀ r ∈ Set.Icc (s n - δ) (s n + δ), ε ≤ dist (f (r + t n)) (f r) := by rfl

/-- Equivalent open-interval formulation of `Dynamics.HasUnpredictabilityPropertyAlong`. -/
theorem hasUnpredictabilityPropertyAlong_iff_Ioo {f : ℝ → X} {t : ℕ → ℝ} :
    HasUnpredictabilityPropertyAlong f t ↔
      ∃ ε > 0, ∃ δ > 0, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧
        ∀ n : ℕ, ∀ r ∈ Set.Ioo (s n - δ) (s n + δ), ε ≤ dist (f (r + t n)) (f r) := by
  refine ⟨fun ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ ↦
      ⟨ε, hε, δ, hδ, s, hs_tend, fun n r hr ↦ hs n r ⟨hr.1.le, hr.2.le⟩⟩,
    fun ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ ↦
      ⟨ε, hε, δ / 2, half_pos hδ, s, hs_tend,
        fun n r hr ↦ hs n r ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩⟩

/-- `f : ℝ → X` is unpredictable if it is Poisson stable and unpredictable along some `t`. -/
def IsUnpredictable (f : ℝ → X) : Prop :=
  ∃ t : ℕ → ℝ, IsPoissonStableAlong f t ∧ HasUnpredictabilityPropertyAlong f t

/-- Definitional unfolding of `Dynamics.IsUnpredictable`. -/
theorem isUnpredictable_def (f : ℝ → X) :
    IsUnpredictable f =
      (∃ t : ℕ → ℝ, IsPoissonStableAlong f t ∧ HasUnpredictabilityPropertyAlong f t) := by rfl

/-- Characterization of `Dynamics.IsUnpredictable`. -/
@[grind =] theorem isUnpredictable_iff {f : ℝ → X} :
    IsUnpredictable f ↔
      ∃ t : ℕ → ℝ, IsPoissonStableAlong f t ∧ HasUnpredictabilityPropertyAlong f t := by rfl

/-- Every unpredictable function is Poisson stable. -/
theorem IsUnpredictable.isPoissonStable {f : ℝ → X} (hf : IsUnpredictable f) :
    IsPoissonStable f := let ⟨t, hps, _⟩ := hf; ⟨t, hps⟩

/-- Continuous-time Poisson stability along `t` is equivalent to `t → +∞` together with uniform
convergence on every closed bounded interval `[a, b]`. -/
theorem isPoissonStableAlong_iff_forall_Icc {f : ℝ → X} {t : ℕ → ℝ} :
    IsPoissonStableAlong f t ↔
      Tendsto t atTop atTop ∧
        ∀ a b : ℝ, TendstoUniformlyOn (fun n s ↦ f (s + t n)) f atTop (Set.Icc a b) := by
  refine ⟨fun ⟨ht, hps⟩ ↦ ⟨ht, fun a b ↦ hps _ isCompact_Icc⟩, fun ⟨ht, hIcc⟩ ↦ ⟨ht, fun K hK ↦ ?_⟩⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  exact (hIcc (-R) R).mono fun x hx ↦
    abs_le.mp (by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx)

/-- Continuous-time Poisson stability along `t` is preserved under reindexing by `φ → ∞`. -/
theorem IsPoissonStableAlong.comp_tendsto {f : ℝ → X} {t : ℕ → ℝ}
    (hf : IsPoissonStableAlong f t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    IsPoissonStableAlong f (t ∘ φ) :=
  ⟨hf.1.comp hφ, fun K hK u hu ↦ hφ.eventually (hf.2 K hK u hu)⟩

/-- The continuous-time unpredictability separation property along `t` is preserved under
reindexing by `φ → ∞`. -/
theorem HasUnpredictabilityPropertyAlong.comp_tendsto {f : ℝ → X} {t : ℕ → ℝ}
    (hf : HasUnpredictabilityPropertyAlong f t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    HasUnpredictabilityPropertyAlong f (t ∘ φ) :=
  let ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ := hf
  ⟨ε, hε, δ, hδ, s ∘ φ, hs_tend.comp hφ, fun n r hr ↦ hs (φ n) r hr⟩

/-- Time-shifting preserves Poisson stability along `t`. -/
theorem IsPoissonStableAlong.comp_add_right {f : ℝ → X} {t : ℕ → ℝ}
    (hf : IsPoissonStableAlong f t) (c : ℝ) : IsPoissonStableAlong (fun s ↦ f (s + c)) t := by
  refine ⟨hf.1, fun K hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (hf.2 _ (hK.image (continuous_id.add continuous_const))) ε hε] with n hn x hx
  simpa only [add_right_comm] using hn (x + c) ⟨x, hx, rfl⟩

/-- Time-shifting preserves the unpredictability separation property along `t`. -/
theorem HasUnpredictabilityPropertyAlong.comp_add_right {f : ℝ → X} {t : ℕ → ℝ}
    (hf : HasUnpredictabilityPropertyAlong f t) (c : ℝ) :
    HasUnpredictabilityPropertyAlong (fun s ↦ f (s + c)) t := by
  obtain ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ := hf
  refine ⟨ε, hε, δ, hδ, fun n ↦ s n - c,
    tendsto_atTop_add_const_right atTop (-c) hs_tend, fun n r hr ↦ ?_⟩
  simpa only [add_right_comm] using hs n (r + c) ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- Time-shifting preserves unpredictability. -/
theorem IsUnpredictable.comp_add_right {f : ℝ → X} (hf : IsUnpredictable f) (c : ℝ) :
    IsUnpredictable (fun s ↦ f (s + c)) :=
  let ⟨t, hps, hunp⟩ := hf; ⟨t, hps.comp_add_right c, hunp.comp_add_right c⟩

/-- Post-composition with a uniformly continuous map preserves Poisson stability along `t`. -/
theorem IsPoissonStableAlong.comp_uniformContinuous {Y : Type*} [PseudoMetricSpace Y] {f : ℝ → X}
    {t : ℕ → ℝ} {g : X → Y} (hf : IsPoissonStableAlong f t) (hg : UniformContinuous g) :
    IsPoissonStableAlong (g ∘ f) t := ⟨hf.1, fun K hK ↦ hg.comp_tendstoUniformlyOn (hf.2 K hK)⟩

/-- Post-composition with a Lipschitz map preserves Poisson stability along `t`. -/
theorem IsPoissonStableAlong.comp_lipschitzWith {Y : Type*} [PseudoMetricSpace Y] {K : NNReal}
    {f : ℝ → X} {t : ℕ → ℝ} {g : X → Y} (hf : IsPoissonStableAlong f t)
    (hg : LipschitzWith K g) : IsPoissonStableAlong (g ∘ f) t :=
  hf.comp_uniformContinuous hg.uniformContinuous

/-- A periodic function with a nonzero period is never unpredictable. -/
theorem not_isUnpredictable_of_periodic {g : ℝ → X} {T : ℝ} (hT : T ≠ 0)
    (hg : Function.Periodic g T) : ¬ IsUnpredictable g := by
  rintro ⟨t, hps, ε, hε, δ, hδ, s, _, hs⟩
  set P : ℝ := |T|; have hP : 0 < P := abs_pos.mpr hT
  have hgP : Function.Periodic g P := periodic_abs hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (hps.2 (Set.Icc 0 P) isCompact_Icc) ε hε)
  set r : ℝ := s N; set q : ℤ := ⌊r / P⌋; set x : ℝ := r - (q : ℝ) * P
  have hclose := hN N le_rfl x (let h := fracPart_mem_Ico hP r; ⟨h.1, h.2.le⟩)
  have hgxt : g (x + t N) = g (r + t N) := by
    rw [show x + t N = (r + t N) - (q : ℝ) * P by simp only [x]; ring]
    exact hgP.sub_int_mul_eq q
  rw [hgP.sub_int_mul_eq q, hgxt, dist_comm] at hclose
  linarith [hs N r ⟨by linarith, by linarith⟩]

/-- A constant function is never unpredictable. -/
theorem not_isUnpredictable_const (c : X) : ¬ IsUnpredictable (fun _ : ℝ ↦ c) :=
  not_isUnpredictable_of_periodic one_ne_zero fun _ ↦ rfl

end ContinuousDefinitions

section ContinuousSeminormed

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Negation preserves Poisson stability along `t`. -/
theorem IsPoissonStableAlong.neg {f : ℝ → E} {t : ℕ → ℝ} (hf : IsPoissonStableAlong f t) :
    IsPoissonStableAlong (-f) t := hf.comp_uniformContinuous uniformContinuous_neg

/-- Sum of two functions Poisson stable along `t` is Poisson stable along `t`. -/
theorem IsPoissonStableAlong.add {f g : ℝ → E} {t : ℕ → ℝ}
    (hf : IsPoissonStableAlong f t) (hg : IsPoissonStableAlong g t) :
    IsPoissonStableAlong (f + g) t := by
  refine ⟨hf.1, fun K hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hf.2 K hK) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hg.2 K hK) (ε / 2) (half_pos hε)] with n hfn hgn x hx
  dsimp only [Pi.add_apply]
  linarith [dist_add_add_le (f x) (g x) (f (x + t n)) (g (x + t n)), hfn x hx, hgn x hx]

/-- Difference of two functions Poisson stable along `t` is Poisson stable along `t`. -/
theorem IsPoissonStableAlong.sub {f g : ℝ → E} {t : ℕ → ℝ}
    (hf : IsPoissonStableAlong f t) (hg : IsPoissonStableAlong g t) :
    IsPoissonStableAlong (f - g) t := by simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Constant real scalar multiplication preserves Poisson stability along `t`. -/
theorem IsPoissonStableAlong.smul [NormedSpace ℝ E] {f : ℝ → E} {t : ℕ → ℝ}
    (hf : IsPoissonStableAlong f t) (c : ℝ) : IsPoissonStableAlong (c • f) t :=
  hf.comp_uniformContinuous (uniformContinuous_const_smul c)

/-- Negation preserves unpredictability. -/
theorem IsUnpredictable.neg {f : ℝ → E} (hf : IsUnpredictable f) : IsUnpredictable (-f) := by
  obtain ⟨t, hps, ε, hε, δ, hδ, s, hs_tend, hs⟩ := hf
  refine ⟨t, hps.neg, ε, hε, δ, hδ, s, hs_tend, fun n r hr ↦ ?_⟩
  simpa only [Pi.neg_apply, dist_neg_neg] using hs n r hr

/-- Scaling a real function by a nonzero vector preserves unpredictability iff the scalar function
is unpredictable. -/
theorem isUnpredictable_smul_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → ℝ} {v : G} (hv : v ≠ 0) :
    IsUnpredictable (fun r ↦ f r • v) ↔ IsUnpredictable f := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have huc : UniformContinuous fun r : ℝ ↦ r • v :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).uniformContinuous
  refine ⟨?_, fun ⟨t, hps, ε, hε, δ, hδ, s, hs_tend, hs⟩ ↦
    ⟨t, hps.comp_uniformContinuous huc, ε * ‖v‖, mul_pos hε hv_pos, δ, hδ, s, hs_tend,
      fun n r hr ↦ by
        rw [dist_smul_const]; exact mul_le_mul_of_nonneg_right (hs n r hr) (norm_nonneg v)⟩⟩
  rintro ⟨t, ⟨ht, hps⟩, ε, hε, δ, hδ, s, hs_tend, hs⟩
  refine ⟨t, ⟨ht, fun K hK ↦ Metric.tendstoUniformlyOn_iff.mpr fun η hη ↦ ?_⟩,
    ε / ‖v‖, div_pos hε hv_pos, δ, hδ, s, hs_tend, fun n r hr ↦ ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hps K hK) (η * ‖v‖) (mul_pos hη hv_pos)]
      with n hn x hx
    exact (mul_lt_mul_iff_left₀ hv_pos).mp (by simpa only [dist_smul_const] using hn x hx)
  · rw [div_le_iff₀ hv_pos, ← dist_smul_const]; exact hs n r hr

/-- Continuous-time Poisson stability along `t` is invariant under `ContinuousLinearEquiv`. -/
theorem isPoissonStableAlong_comp_continuousLinearEquiv_iff [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : ℝ → E} {t : ℕ → ℝ} (L : E ≃L[ℝ] F) :
    IsPoissonStableAlong (L ∘ f) t ↔ IsPoissonStableAlong f t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_uniformContinuous (L : E →L[ℝ] F).uniformContinuous⟩
  have heq : (L.symm ∘ (L ∘ f)) = f := funext fun x ↦ L.symm_apply_apply (f x)
  exact heq ▸ h.comp_uniformContinuous (L.symm : F →L[ℝ] E).uniformContinuous

private lemma hasUnpredictabilityPropertyAlong_comp_continuousLinearEquiv [NormedSpace ℝ E]
    [NormedSpace ℝ F] {f : ℝ → E} {t : ℕ → ℝ} (L : E ≃L[ℝ] F)
    (hf : HasUnpredictabilityPropertyAlong f t) : HasUnpredictabilityPropertyAlong (L ∘ f) t := by
  obtain ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ := hf
  have hC := norm_symm_pos_of_lower_bound L hε (hs 0 (s 0) ⟨by linarith, by linarith⟩)
  refine ⟨ε / ‖(L.symm : F →L[ℝ] E)‖, div_pos hε hC, δ, hδ, s, hs_tend, fun n r hr ↦ ?_⟩
  exact (div_le_iff₀' hC).mpr ((hs n r hr).trans (dist_le_opNorm_symm_mul L _ _))

/-- The unpredictability separation property along `t` is invariant under
`ContinuousLinearEquiv`. -/
theorem hasUnpredictabilityPropertyAlong_comp_continuousLinearEquiv_iff [NormedSpace ℝ E]
    [NormedSpace ℝ F] {f : ℝ → E} {t : ℕ → ℝ} (L : E ≃L[ℝ] F) :
    HasUnpredictabilityPropertyAlong (L ∘ f) t ↔ HasUnpredictabilityPropertyAlong f t := by
  refine ⟨fun h ↦ ?_, hasUnpredictabilityPropertyAlong_comp_continuousLinearEquiv L⟩
  have heq : (L.symm ∘ (L ∘ f)) = f := funext fun x ↦ L.symm_apply_apply (f x)
  exact heq ▸ hasUnpredictabilityPropertyAlong_comp_continuousLinearEquiv L.symm h

/-- Continuous-time unpredictability is invariant under `ContinuousLinearEquiv`. -/
theorem isUnpredictable_comp_continuousLinearEquiv_iff [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : ℝ → E} (L : E ≃L[ℝ] F) : IsUnpredictable (L ∘ f) ↔ IsUnpredictable f := by
  simp only [isUnpredictable_iff, isPoissonStableAlong_comp_continuousLinearEquiv_iff,
    hasUnpredictabilityPropertyAlong_comp_continuousLinearEquiv_iff]

end ContinuousSeminormed

/-! ### Periodic-Perturbation Invariance -/

section PeriodicPerturbation

/-- Every continuous periodic function on `ℝ` with a nonzero period is uniformly continuous. -/
theorem uniformContinuous_of_continuous_periodic {X : Type*} [PseudoMetricSpace X] {g : ℝ → X}
    {T : ℝ} (hT : T ≠ 0) (hg_cont : Continuous g) (hg_per : Function.Periodic g T) :
    UniformContinuous g := by
  set P : ℝ := |T|; have hP : 0 < P := abs_pos.mpr hT
  have hgP : Function.Periodic g P := periodic_abs hg_per
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc 0 (2 * P))
    hg_cont.continuousOn
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ₀ P, lt_min hδ₀ hP, fun {a b} hab ↦ ?_⟩
  set m : ℝ := min a b; set q : ℤ := ⌊m / P⌋; have hm := fracPart_mem_Ico hP m
  have hab_lt : |a - b| < P := by simpa only [Real.dist_eq] using hab.trans_le (min_le_right δ₀ P)
  have hmem : ∀ x y : ℝ, m = min x y → |x - y| < P → x - (q : ℝ) * P ∈ Set.Icc 0 (2 * P) := by
    intro x y hxy hlt
    have hx : x - m ≤ |x - y| := by
      rcases le_total x y with h | h
      · rw [hxy, min_eq_left h, sub_self]; exact abs_nonneg _
      · rw [hxy, min_eq_right h]; exact le_abs_self _
    exact ⟨by linarith [hxy ▸ min_le_left x y, hm.1], by linarith [hm.2]⟩
  have hdist : dist (a - (q : ℝ) * P) (b - (q : ℝ) * P) < δ₀ := by
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hab.trans_le (min_le_left δ₀ P)
  rw [← hgP.sub_int_mul_eq q (x := a), ← hgP.sub_int_mul_eq q (x := b)]
  exact hδ₀_spec _ (hmem a b rfl hab_lt) _
    (hmem b a (min_comm a b) (by rwa [abs_sub_comm])) hdist

/-- Every continuous periodic function on `ℝ` with a nonzero period has bounded range. -/
theorem isBounded_range_of_continuous_periodic {X : Type*} [PseudoMetricSpace X] {g : ℝ → X}
    {T : ℝ} (hT : T ≠ 0) (hg_cont : Continuous g) (hg_per : Function.Periodic g T) :
    Bornology.IsBounded (Set.range g) := by
  set P : ℝ := |T|; have hP : 0 < P := abs_pos.mpr hT
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := P)).image hg_cont).isBounded.subset ?_
  rintro _ ⟨r, rfl⟩
  have h := fracPart_mem_Ico hP r
  exact ⟨r - (⌊r / P⌋ : ℝ) * P, ⟨h.1, h.2.le⟩, (periodic_abs hg_per).sub_int_mul_eq ⌊r / P⌋⟩

private lemma exists_nat_mul_sub_int_mul_le {P : ℝ} (hP : 0 < P) (τ : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ m : ℤ, |(d : ℝ) * τ - (m : ℝ) * P| ≤ P / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let y : Fin (N + 1) → ℝ := fun i ↦ ((i : ℕ) : ℝ) * τ - (⌊((i : ℕ) : ℝ) * τ / P⌋ : ℝ) * P
  have hy : ∀ i, y i ∈ Set.Ico 0 P := fun i ↦ fracPart_mem_Ico hP _
  have hy_nn : ∀ i, 0 ≤ y i / P * (N : ℝ) := fun i ↦
    mul_nonneg (div_nonneg (hy i).1 hP.le) hN_pos.le
  let bin : Fin (N + 1) → Fin N := fun i ↦
    ⟨⌊y i / P * (N : ℝ)⌋₊, (Nat.floor_lt (hy_nn i)).mpr <| by
      linarith [mul_lt_mul_of_pos_right ((div_lt_one hP).mpr (hy i).2) hN_pos]⟩
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin
    (by simp only [Fintype.card_fin, Nat.lt_succ_self])
  obtain ⟨a, b, hab, hbin_eq⟩ : ∃ a b : Fin (N + 1), (a : ℕ) < (b : ℕ) ∧ bin a = bin b :=
    (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (fun h ↦ ⟨i, j, h, hbin⟩)
      fun h ↦ ⟨j, i, h, hbin.symm⟩
  refine ⟨(b : ℕ) - (a : ℕ), Nat.sub_pos_of_lt hab,
    ⌊((b : ℕ) : ℝ) * τ / P⌋ - ⌊((a : ℕ) : ℝ) * τ / P⌋, ?_⟩
  rw [show (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) * τ -
      ((⌊((b : ℕ) : ℝ) * τ / P⌋ - ⌊((a : ℕ) : ℝ) * τ / P⌋ : ℤ) : ℝ) * P = y b - y a by
    rw [Nat.cast_sub hab.le]; push_cast; simp only [y]; ring]
  set c : ℕ := ⌊y a / P * (N : ℝ)⌋₊
  have hc_eq : ⌊y b / P * (N : ℝ)⌋₊ = c := congrArg Fin.val hbin_eq.symm
  have hdiff : |y b - y a| / P * (N : ℝ) ≤ 1 := by
    rw [← abs_of_pos hP, ← abs_div, ← abs_of_pos hN_pos, ← abs_mul, sub_div, sub_mul, abs_le]
    have hb1 : (c : ℝ) ≤ y b / P * (N : ℝ) := hc_eq ▸ Nat.floor_le (hy_nn b)
    have hb2 : y b / P * (N : ℝ) < (c : ℝ) + 1 := hc_eq ▸ Nat.lt_floor_add_one _
    exact ⟨by linarith [Nat.lt_floor_add_one (y a / P * (N : ℝ))],
      by linarith [Nat.floor_le (hy_nn a)]⟩
  refine (le_div_iff₀ hN_pos).mpr ?_
  have h1 := mul_le_mul_of_nonneg_right hdiff hP.le
  have h2 : |y b - y a| / P * (N : ℝ) * P = |y b - y a| * (N : ℝ) := by field_simp
  linarith

private lemma exists_shift_approx_step {E : Type*} [SeminormedAddCommGroup E] {f : ℝ → E}
    {t : ℕ → ℝ} {P τ : ℝ} (ht_ps : IsPoissonStableAlong f t)
    (ht_frac : Tendsto (fun n ↦ t n - (⌊t n / P⌋ : ℝ) * P) atTop (𝓝 τ))
    {K : Set ℝ} (hK : IsCompact K) (B : ℝ) {η ρ : ℝ} (hη : 0 < η) (hρ : 0 < ρ)
    {s : ℕ → ℝ} (hs_tend : Tendsto s atTop atTop) (Bs : ℝ) :
    ∃ j : ℕ, B ≤ t j ∧ Bs ≤ s j ∧ (∀ x ∈ K, dist (f (x + t j)) (f x) < η) ∧
      |(t j - (⌊t j / P⌋ : ℝ) * P) - τ| < ρ := by
  have h1 : ∀ᶠ j in atTop, B ≤ t j := (tendsto_atTop.mp ht_ps.1) B
  have h1s : ∀ᶠ j in atTop, Bs ≤ s j := (tendsto_atTop.mp hs_tend) Bs
  have h2 := Metric.tendstoUniformlyOn_iff.mp (ht_ps.2 K hK) η hη
  have h3 := eventually_atTop.mpr (Metric.tendsto_atTop.mp ht_frac ρ hρ)
  obtain ⟨j, hj1, hj1s, hj2, hj3⟩ := (h1.and (h1s.and (h2.and h3))).exists
  exact ⟨j, hj1, hj1s, fun x hx ↦ dist_comm (f x) _ ▸ hj2 x hx,
    by simpa only [Real.dist_eq] using hj3⟩

private lemma exists_periodic_perturbation_block {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {t : ℕ → ℝ} {P τ ε δ : ℝ} {s : ℕ → ℝ} (hP : 0 < P) (hε : 0 < ε)
    (ht_ps : IsPoissonStableAlong f t)
    (ht_frac : Tendsto (fun n ↦ t n - (⌊t n / P⌋ : ℝ) * P) atTop (𝓝 τ))
    (hs_tend : Tendsto s atTop atTop)
    (hs : ∀ n : ℕ, ∀ r ∈ Set.Icc (s n - δ) (s n + δ), ε ≤ dist (f (r + t n)) (f r)) (n : ℕ) :
    ∃ u s' : ℝ, ∃ q : ℤ, (n : ℝ) ≤ u ∧ (n : ℝ) ≤ s' ∧
      (∀ x ∈ Set.Icc (-(n : ℝ)) n, dist (f (x + u)) (f x) ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ r ∈ Set.Icc (s' - δ) (s' + δ), ε / 2 ≤ dist (f (r + u)) (f r)) ∧
      |u - (q : ℝ) * P| ≤ 2 * P / ((n : ℝ) + 1) := by
  set N : ℕ := n + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨d, hd, m, hm⟩ := exists_nat_mul_sub_int_mul_le hP τ N (Nat.succ_pos n)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set η : ℝ := min (1 / (N : ℝ)) (ε / 2) / (d : ℝ)
  have hη : 0 < η := div_pos (lt_min (div_pos one_pos hN_pos) (half_pos hε)) hd_pos
  set ρ : ℝ := P / ((N : ℝ) * (d : ℝ))
  have hρ : 0 < ρ := div_pos hP (mul_pos hN_pos hd_pos)
  obtain ⟨j₀, hj₀_ge, hj₀_s, hj₀_ps, hj₀_frac⟩ := exists_shift_approx_step ht_ps ht_frac
    (K := Set.Icc (-(n : ℝ)) n) isCompact_Icc (n : ℝ) hη hρ hs_tend (n : ℝ)
  set K₀ : Set ℝ := Set.Icc (-(n : ℝ)) n ∪ Set.Icc (s j₀ - δ) (s j₀ + δ)
  have hK₀ : IsCompact K₀ := isCompact_Icc.union isCompact_Icc
  have hind : ∀ k : ℕ, ∃ w : ℝ, ∃ q' : ℤ, (n : ℝ) ≤ w ∧
      (∀ x ∈ Set.Icc (-(n : ℝ)) n, dist (f (x + w)) (f x) ≤ ((k + 1 : ℕ) : ℝ) * η) ∧
      (∀ r ∈ Set.Icc (s j₀ - δ) (s j₀ + δ), dist (f (r + w)) (f (r + t j₀)) ≤ (k : ℝ) * η) ∧
      |(w - (q' : ℝ) * P) - ((k + 1 : ℕ) : ℝ) * τ| ≤ ((k + 1 : ℕ) : ℝ) * ρ := by
    intro k; induction k with
    | zero =>
      exact ⟨t j₀, ⌊t j₀ / P⌋, hj₀_ge,
        fun x hx ↦ by simpa only [zero_add, Nat.cast_one, one_mul] using (hj₀_ps x hx).le,
        fun _ _ ↦ by simp only [dist_self, Nat.cast_zero, zero_mul, le_refl],
        by simpa only [zero_add, Nat.cast_one, one_mul] using hj₀_frac.le⟩
    | succ k ih =>
      obtain ⟨w, q', hw_ge, hw_ps, hw_unp, hw_frac⟩ := ih
      obtain ⟨j, hj_ge, _, hj_ps, hj_frac⟩ := exists_shift_approx_step ht_ps ht_frac
        (hK₀.image (continuous_id.add continuous_const)) 0 hη hρ hs_tend 0
      refine ⟨w + t j, q' + ⌊t j / P⌋, by linarith, fun x hx ↦ ?_, fun r hr ↦ ?_, ?_⟩
      · have hstep := (hj_ps (x + w) ⟨x, Or.inl hx, rfl⟩).le
        have htri := dist_triangle (f ((x + w) + t j)) (f (x + w)) (f x)
        have hpx := hw_ps x hx; rw [← add_assoc]; push_cast at hpx ⊢; linarith
      · have hstep := (hj_ps (r + w) ⟨r, Or.inr hr, rfl⟩).le
        have htri := dist_triangle (f ((r + w) + t j)) (f (r + w)) (f (r + t j₀))
        rw [← add_assoc]; push_cast; linarith [hw_unp r hr]
      · rw [show (w + t j - ((q' + ⌊t j / P⌋ : ℤ) : ℝ) * P) - ((k + 1 + 1 : ℕ) : ℝ) * τ =
            ((w - (q' : ℝ) * P) - ((k + 1 : ℕ) : ℝ) * τ) +
              ((t j - (⌊t j / P⌋ : ℝ) * P) - τ) by push_cast; ring]
        calc _ ≤ |(w - (q' : ℝ) * P) - ((k + 1 : ℕ) : ℝ) * τ| +
              |(t j - (⌊t j / P⌋ : ℝ) * P) - τ| := abs_add_le _ _
          _ ≤ ((k + 1 : ℕ) : ℝ) * ρ + ρ := add_le_add hw_frac hj_frac.le
          _ = ((k + 1 + 1 : ℕ) : ℝ) * ρ := by push_cast; ring
  obtain ⟨w, q', hw_ge, hw_ps, hw_unp, hw_frac⟩ := hind (d - 1)
  rw [Nat.sub_add_cancel hd] at hw_ps hw_frac
  have hd_eta : (d : ℝ) * η = min (1 / (N : ℝ)) (ε / 2) := mul_div_cancel₀ _ hd_pos.ne'
  have hd_rho : (d : ℝ) * ρ = P / (N : ℝ) := by simp only [ρ]; field_simp
  have hN_cast : (N : ℝ) = (n : ℝ) + 1 := by simp only [N]; push_cast; rfl
  refine ⟨w, s j₀, q' + m, hw_ge, hj₀_s, fun x hx ↦ ?_, fun r hr ↦ ?_, ?_⟩
  · exact (hw_ps x hx).trans (hd_eta ▸ hN_cast ▸ min_le_left _ _)
  · have hclose : dist (f (r + w)) (f (r + t j₀)) ≤ ε / 2 :=
      (hw_unp r hr).trans ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.sub_le d 1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ)) hη.le).trans
        (hd_eta ▸ min_le_right _ _))
    have htri := dist_triangle (f (r + t j₀)) (f (r + w)) (f r)
    rw [dist_comm (f (r + t j₀)) (f (r + w))] at htri
    linarith [hs j₀ r hr]
  · rw [show w - ((q' + m : ℤ) : ℝ) * P =
        ((w - (q' : ℝ) * P) - (d : ℝ) * τ) + ((d : ℝ) * τ - (m : ℝ) * P) by push_cast; ring]
    calc _ ≤ |(w - (q' : ℝ) * P) - (d : ℝ) * τ| + |(d : ℝ) * τ - (m : ℝ) * P| := abs_add_le _ _
      _ ≤ (d : ℝ) * ρ + P / (N : ℝ) := add_le_add hw_frac hm
      _ = 2 * P / ((n : ℝ) + 1) := by rw [hd_rho, hN_cast]; ring

/-- Adding a continuous periodic function with nonzero period preserves unpredictability in any
seminormed additive commutative group. -/
theorem IsUnpredictable.add_periodic {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E}
    {T : ℝ} (hT : T ≠ 0) (hg_cont : Continuous g) (hg_per : Function.Periodic g T)
    (hf : IsUnpredictable f) : IsUnpredictable (f + g) := by
  set P : ℝ := |T|; have hP : 0 < P := abs_pos.mpr hT
  have hgP : Function.Periodic g P := periodic_abs hg_per
  have hg_uc := uniformContinuous_of_continuous_periodic hT hg_cont hg_per
  obtain ⟨t₀, ht₀_ps, ht₀_unp⟩ := hf
  obtain ⟨τ, _, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq fun n ↦
    let h := fracPart_mem_Ico hP (t₀ n); ⟨h.1, h.2.le⟩
  obtain ⟨ε, hε, δ, hδ, s, hs_tend, hs⟩ := ht₀_unp.comp_tendsto hφ_mono.tendsto_atTop
  choose u s' q hu_ge hs'_ge hu_ps hu_unp hu_mod using fun n ↦
    exists_periodic_perturbation_block hP hε (ht₀_ps.comp_tendsto hφ_mono.tendsto_atTop)
      hφ_tend hs_tend hs n
  have hu_tend : Tendsto u atTop atTop := tendsto_atTop_mono hu_ge tendsto_natCast_atTop_atTop
  have hs'_tend : Tendsto s' atTop atTop := tendsto_atTop_mono hs'_ge tendsto_natCast_atTop_atTop
  have hfu_ps : IsPoissonStableAlong f u := by
    rw [isPoissonStableAlong_iff_forall_Icc]
    refine ⟨hu_tend, fun a b ↦ Metric.tendstoUniformlyOn_iff.mpr fun γ hγ ↦ ?_⟩
    obtain ⟨M, hM⟩ := exists_nat_ge (max |a| |b|); obtain ⟨M', hM'⟩ := exists_nat_gt (1 / γ)
    refine eventually_atTop.mpr ⟨max M M', fun n hn x hx ↦ ?_⟩
    have hnM : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_left hn
    have hnM' : (M' : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
    have hx_mem : x ∈ Set.Icc (-(n : ℝ)) n :=
      ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
    rw [dist_comm]
    exact (hu_ps n x hx_mem).trans_lt <| (div_lt_iff₀ (by positivity)).mpr <| by
      linarith [(div_lt_iff₀ hγ).mp (by linarith : 1 / γ < (n : ℝ) + 1)]
  have hgu_unif : ∀ γ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : ℝ, dist (g (x + u n)) (g x) < γ := by
    intro γ hγ
    obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuous_iff.mp hg_uc γ hγ
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * P / η)
    refine ⟨N₀, fun n hn x ↦ ?_⟩
    have hge : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmod_lt : |u n - (q n : ℝ) * P| < η := (hu_mod n).trans_lt <|
      (div_lt_iff₀ (by positivity)).mpr <| by
        linarith [(div_lt_iff₀ hη).mp (by linarith : 2 * P / η < (n : ℝ) + 1)]
    rw [show g (x + u n) = g (x + (u n - (q n : ℝ) * P)) by
      rw [show x + (u n - (q n : ℝ) * P) = (x + u n) - (q n : ℝ) * P by ring,
        hgP.sub_int_mul_eq (q n)]]
    exact hη_spec (by simpa only [Real.dist_eq, add_sub_cancel_left] using hmod_lt)
  have hgu_ps : IsPoissonStableAlong g u :=
    ⟨hu_tend, fun _ _ ↦ Metric.tendstoUniformlyOn_iff.mpr fun γ hγ ↦
      let ⟨N₀, hN₀⟩ := hgu_unif γ hγ
      eventually_atTop.mpr ⟨N₀, fun n hn x _ ↦ dist_comm (g x) _ ▸ hN₀ n hn x⟩⟩
  obtain ⟨N₀, hN₀⟩ := hgu_unif (ε / 4) (by linarith)
  refine ⟨fun n ↦ u (n + N₀), (hfu_ps.add hgu_ps).comp_tendsto (tendsto_add_atTop_nat N₀),
    ε / 4, by linarith, δ, hδ, fun n ↦ s' (n + N₀),
    hs'_tend.comp (tendsto_add_atTop_nat N₀), fun n r hr ↦ ?_⟩
  have hnorm : dist (f (r + u (n + N₀))) (f r) ≤
      dist ((f + g) (r + u (n + N₀))) ((f + g) r) + dist (g (r + u (n + N₀))) (g r) := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, Pi.add_apply, Pi.add_apply,
      show f (r + u (n + N₀)) - f r =
        (f (r + u (n + N₀)) + g (r + u (n + N₀)) - (f r + g r)) -
          (g (r + u (n + N₀)) - g r) by abel]
    exact norm_sub_le _ _
  linarith [hu_unp (n + N₀) r hr, (hN₀ (n + N₀) (Nat.le_add_left N₀ n) r).le]

/-- `f + g` is unpredictable iff `f` is unpredictable, for continuous periodic `g` (`T ≠ 0`). -/
theorem isUnpredictable_add_periodic_iff {E : Type*} [SeminormedAddCommGroup E] {f g : ℝ → E}
    {T : ℝ} (hT : T ≠ 0) (hg_cont : Continuous g) (hg_per : Function.Periodic g T) :
    IsUnpredictable (f + g) ↔ IsUnpredictable f :=
  ⟨fun hfg ↦ by
    simpa only [add_neg_cancel_right] using
      hfg.add_periodic hT hg_cont.neg (fun x ↦ by simp only [Pi.neg_apply, hg_per x]),
   fun hf ↦ hf.add_periodic hT hg_cont hg_per⟩

end PeriodicPerturbation

/-! ### Continuous Piecewise-Linear Witness and Nontrivial Witnesses -/

section Witnesses

/-- Piecewise-linear interpolation of `s : ℤ → ℝ` on each unit interval `[n, n + 1]`. -/
noncomputable def piecewiseLinearOfSeq (s : ℤ → ℝ) (t : ℝ) : ℝ :=
  (1 - (t - (⌊t⌋ : ℝ))) * s ⌊t⌋ + (t - (⌊t⌋ : ℝ)) * s (⌊t⌋ + 1)

/-- Definitional unfolding of `Dynamics.piecewiseLinearOfSeq`. -/
theorem piecewiseLinearOfSeq_def (s : ℤ → ℝ) (t : ℝ) :
    piecewiseLinearOfSeq s t =
      (1 - (t - (⌊t⌋ : ℝ))) * s ⌊t⌋ + (t - (⌊t⌋ : ℝ)) * s (⌊t⌋ + 1) := by rfl

/-- `Dynamics.piecewiseLinearOfSeq` agrees with `s` at every integer point. -/
@[simp] theorem piecewiseLinearOfSeq_int (s : ℤ → ℝ) (n : ℤ) :
    piecewiseLinearOfSeq s (n : ℝ) = s n := by
  simp only [piecewiseLinearOfSeq_def, Int.floor_intCast, sub_self, sub_zero, one_mul, zero_mul,
    add_zero]

/-- Shifting the argument of `Dynamics.piecewiseLinearOfSeq` by an integer `m` shifts `s`. -/
theorem piecewiseLinearOfSeq_add_int (s : ℤ → ℝ) (t : ℝ) (m : ℤ) :
    piecewiseLinearOfSeq s (t + (m : ℝ)) = piecewiseLinearOfSeq (fun n ↦ s (n + m)) t := by
  simp only [piecewiseLinearOfSeq_def, Int.floor_add_intCast,
    show t + (m : ℝ) - ((⌊t⌋ + m : ℤ) : ℝ) = t - (⌊t⌋ : ℝ) by push_cast; ring,
    show ⌊t⌋ + m + 1 = ⌊t⌋ + 1 + m by ring]

private lemma piecewiseLinearOfSeq_eq_on_Icc (s : ℤ → ℝ) (n : ℤ) {t : ℝ}
    (ht : t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)) :
    piecewiseLinearOfSeq s t = (1 - (t - (n : ℝ))) * s n + (t - (n : ℝ)) * s (n + 1) := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; rfl, piecewiseLinearOfSeq_int]
    push_cast; ring
  · simp only [piecewiseLinearOfSeq_def, Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩]

/-- `Dynamics.piecewiseLinearOfSeq s` is continuous for every sequence `s : ℤ → ℝ`. -/
theorem continuous_piecewiseLinearOfSeq (s : ℤ → ℝ) : Continuous (piecewiseLinearOfSeq s) := by
  have hIcc : ∀ n : ℤ, ContinuousOn (piecewiseLinearOfSeq s) (Set.Icc (n : ℝ) ((n : ℝ) + 1)) :=
    fun n ↦ (by fun_prop : Continuous fun t : ℝ ↦
      (1 - (t - (n : ℝ))) * s n + (t - (n : ℝ)) * s (n + 1)).continuousOn.congr
      fun _ ht ↦ piecewiseLinearOfSeq_eq_on_Icc s n ht
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  set n : ℤ := ⌊x⌋
  have hU := (hIcc (n - 1)).union_of_isClosed (hIcc n) isClosed_Icc isClosed_Icc
  have hmem : Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) ⊆
      Set.Icc ((n - 1 : ℤ) : ℝ) (((n - 1 : ℤ) : ℝ) + 1) ∪ Set.Icc (n : ℝ) ((n : ℝ) + 1) :=
    fun t ht ↦ (le_or_gt t (n : ℝ)).elim
      (fun hle ↦ Or.inl ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩)
      fun hgt ↦ Or.inr ⟨hgt.le, ht.2⟩
  exact (hU.mono hmem).continuousAt
    (Icc_mem_nhds (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x))

/-- If `s : ℤ → ℝ` takes values in `[a, b]`, so does `Dynamics.piecewiseLinearOfSeq s`. -/
theorem piecewiseLinearOfSeq_mem_Icc {s : ℤ → ℝ} {a b : ℝ}
    (hs : ∀ n : ℤ, s n ∈ Set.Icc a b) (t : ℝ) : piecewiseLinearOfSeq s t ∈ Set.Icc a b := by
  set θ : ℝ := t - (⌊t⌋ : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le t)
  have h1θ : 0 ≤ 1 - θ := by linarith [Int.lt_floor_add_one t]
  rw [piecewiseLinearOfSeq_def]
  exact ⟨by nlinarith [(hs ⌊t⌋).1, (hs (⌊t⌋ + 1)).1],
    by nlinarith [(hs ⌊t⌋).2, (hs (⌊t⌋ + 1)).2]⟩

private lemma piecewiseLinearOfSeq_sub_lt {s : ℤ → ℝ}
    (hs : ∀ n : ℤ, s n ∈ Set.Icc (0 : ℝ) 1) {m : ℤ} {r : ℝ}
    (hr : r ∈ Set.Ioo ((m : ℝ) - 1 / 4) ((m : ℝ) + 1 / 4)) :
    |piecewiseLinearOfSeq s r - s m| < 1 / 4 := by
  rcases lt_or_ge r (m : ℝ) with hlt | hge
  · rw [piecewiseLinearOfSeq_eq_on_Icc s (m - 1)
      (by push_cast; exact ⟨by linarith [hr.1], by linarith⟩), sub_add_cancel]
    have h0 := hs (m - 1); have hm := hs m
    rw [abs_lt]; push_cast; constructor <;> nlinarith [hr.1, hlt, h0.1, h0.2, hm.1, hm.2]
  · rw [piecewiseLinearOfSeq_eq_on_Icc s m ⟨hge, by linarith [hr.2]⟩]
    have h1 := hs (m + 1); have hm := hs m
    rw [abs_lt]; constructor <;> nlinarith [hge, hr.2, h1.1, h1.2, hm.1, hm.2]

/-- The piecewise-linear interpolation of `Dynamics.unpredictableZeroOneSeq` is unpredictable. -/
theorem isUnpredictable_piecewiseLinearOfSeq_unpredictableZeroOneSeq :
    IsUnpredictable (piecewiseLinearOfSeq unpredictableZeroOneSeq) := by
  refine ⟨fun k ↦ Int.cast ((2 : ℤ) ^ (2 * k)), ?_, ?_⟩
  · rw [isPoissonStableAlong_iff_forall_Icc]
    refine ⟨tendsto_atTop_atTop.mpr fun c ↦ ?_,
      fun a b ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
    · obtain ⟨M, hM⟩ := exists_nat_ge c
      refine ⟨M, fun k hk ↦ ?_⟩
      have h1 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 : (k : ℝ) ≤ Int.cast ((2 : ℤ) ^ (2 * k)) := by
        exact_mod_cast (lt_two_pow_two_mul k).le
      linarith
    · obtain ⟨M, hM⟩ := exists_nat_ge (max |a| |b| + 2)
      refine eventually_atTop.mpr ⟨M, fun k hk x hx ↦ ?_⟩
      rw [piecewiseLinearOfSeq_add_int]
      have hbound : ∀ z : ℤ, |(z : ℝ)| ≤ (M : ℝ) →
          unpredictableZeroOneSeq (z + (2 : ℤ) ^ (2 * k)) = unpredictableZeroOneSeq z := by
        intro z hz
        have hlt : |z| < (2 : ℤ) ^ (2 * k) := by
          have hk_le : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          have hpow : (k : ℝ) < (((2 : ℤ) ^ (2 * k)) : ℝ) := by
            exact_mod_cast lt_two_pow_two_mul k
          exact_mod_cast (by linarith : |(z : ℝ)| < (((2 : ℤ) ^ (2 * k)) : ℝ))
        simp only [unpredictableZeroOneSeq_def, unpredictableBoolSeq_add_pow_four_eq hlt]
      have hx_abs : |x| ≤ max |a| |b| := abs_le.mpr
        ⟨by linarith [hx.1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [hx.2, le_abs_self b, le_max_right |a| |b|]⟩
      have hfl : |(⌊x⌋ : ℝ)| ≤ (M : ℝ) := abs_le.mpr
        ⟨by linarith [Int.lt_floor_add_one x, (abs_le.mp hx_abs).1],
         by linarith [Int.floor_le x, (abs_le.mp hx_abs).2]⟩
      have hfl1 : |((⌊x⌋ + 1 : ℤ) : ℝ)| ≤ (M : ℝ) := by
        push_cast; exact abs_le.mpr
          ⟨by linarith [Int.lt_floor_add_one x, (abs_le.mp hx_abs).1],
           by linarith [Int.floor_le x, (abs_le.mp hx_abs).2]⟩
      have heq : piecewiseLinearOfSeq (fun n ↦ unpredictableZeroOneSeq (n + (2 : ℤ) ^ (2 * k))) x =
          piecewiseLinearOfSeq unpredictableZeroOneSeq x := by
        simp only [piecewiseLinearOfSeq_def, hbound ⌊x⌋ hfl, hbound (⌊x⌋ + 1) hfl1]
      simpa only [heq, dist_self] using hε
  · have htend : Tendsto (fun k : ℕ ↦ (Int.cast ((2 : ℤ) ^ (2 * k)) : ℝ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun c ↦ by
        obtain ⟨M, hM⟩ := exists_nat_ge c
        refine ⟨M, fun k hk ↦ ?_⟩
        have h1 : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have h2 : (k : ℝ) ≤ Int.cast ((2 : ℤ) ^ (2 * k)) := by
          exact_mod_cast (lt_two_pow_two_mul k).le
        linarith
    refine ⟨1 / 2, by norm_num, 1 / 8, by norm_num, fun k ↦ Int.cast ((2 : ℤ) ^ (2 * k)),
      htend, fun k r hr ↦ ?_⟩
    have h1 : unpredictableZeroOneSeq ((2 : ℤ) ^ (2 * k)) = 1 := by
      simp only [unpredictableZeroOneSeq_def, unpredictableBoolSeq_pow_four, ↓reduceIte]
    have h0 : unpredictableZeroOneSeq ((2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (2 * k)) = 0 := by
      simp only [unpredictableZeroOneSeq_def, unpredictableBoolSeq_two_mul_pow_four,
        Bool.false_eq_true, ↓reduceIte]
    have hr_oo : r ∈ Set.Ioo (Int.cast ((2 : ℤ) ^ (2 * k)) - 1 / 4)
        (Int.cast ((2 : ℤ) ^ (2 * k)) + 1 / 4) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hfr := piecewiseLinearOfSeq_sub_lt unpredictableZeroOneSeq_mem_Icc hr_oo
    have hr' : r + Int.cast ((2 : ℤ) ^ (2 * k)) ∈
        Set.Ioo (Int.cast ((2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (2 * k)) - 1 / 4)
          (Int.cast ((2 : ℤ) ^ (2 * k) + (2 : ℤ) ^ (2 * k)) + 1 / 4) := by
      rw [Int.cast_add]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hfrt := piecewiseLinearOfSeq_sub_lt unpredictableZeroOneSeq_mem_Icc hr'
    rw [h1, abs_lt] at hfr; rw [h0, sub_zero, abs_lt] at hfrt
    rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

/-- On every nontrivial real normed space, there exists a continuous bounded unpredictable
function `ℝ → E`. -/
theorem exists_isUnpredictable_continuous_bdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ f : ℝ → E, Continuous f ∧ Bornology.IsBounded (Set.range f) ∧ IsUnpredictable f := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨fun t ↦ piecewiseLinearOfSeq unpredictableZeroOneSeq t • v,
    (continuous_piecewiseLinearOfSeq unpredictableZeroOneSeq).smul continuous_const, ?_,
    (isUnpredictable_smul_const hv).mpr
      isUnpredictable_piecewiseLinearOfSeq_unpredictableZeroOneSeq⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : E)]
  refine ⟨‖v‖, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht := piecewiseLinearOfSeq_mem_Icc unpredictableZeroOneSeq_mem_Icc t
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg v) ht.2

/-- On every seminormed additive group, there exists a continuous bounded function `ℝ → E`
that is not unpredictable. -/
theorem exists_not_isUnpredictable_continuous_bdd {E : Type*} [SeminormedAddCommGroup E] :
    ∃ f : ℝ → E, Continuous f ∧ Bornology.IsBounded (Set.range f) ∧ ¬ IsUnpredictable f :=
  ⟨fun _ ↦ (0 : E), continuous_const,
    (Bornology.isBounded_singleton (x := (0 : E))).subset (by rintro _ ⟨_, rfl⟩; rfl),
    not_isUnpredictable_const 0⟩

end Witnesses

end Dynamics

module

public import PaperLib.MeasureTheory.Group.TranslationOverlap
public import PaperLib.Probability.RandomWalk.SymmetricLazyWalk
public import PaperLib.Probability.Renewal.SpreadOut

import PaperLib.Probability.Coupling.MaximalCoupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Mineka Coupling and the Lindvall–Rogers Zero–Two Law

Constructs Mineka's one-step and pathwise coalescent couplings for additive random walks on an
arbitrary measurable abelian group `E`, proves the non-asymptotic $O((q(n + 1))^{-1/2})$
total-variation decay bound from any positive translation overlap
`q = (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ > 0`, lifts uniform closed-ball overlap on a
convolution power to global affine $O((1 + ‖x - y‖) / \sqrt{n})$ bounds in real normed spaces, and
establishes the five-way Lindvall–Rogers zero–two law on `EuclideanSpace ℝ (Fin d)` for all `d`.

## Main declarations

- **One-step Mineka coupling**: `ProbabilityTheory.minekaStepTriple`,
  `ProbabilityTheory.minekaStepTriple_fst`, `ProbabilityTheory.minekaStepTriple_map_shift`,
  `ProbabilityTheory.minekaStepTriple_snd`, `ProbabilityTheory.minekaStepCoupling`,
  `ProbabilityTheory.minekaStepCoupling_eq_map_triple`, `ProbabilityTheory.minekaStepCoupling_fst`,
  `ProbabilityTheory.minekaStepCoupling_snd`,
  `ProbabilityTheory.isProbabilityMeasure_minekaStepCoupling`.
- **Pathwise coalescent Mineka walks and $O(1/\sqrt{qn})$ decay**:
  `ProbabilityTheory.minekaPathMeasure`, `ProbabilityTheory.minekaCouplingTime`,
  `ProbabilityTheory.minekaWalkFst`, `ProbabilityTheory.minekaWalkSnd`,
  `ProbabilityTheory.hasLaw_minekaWalkFst`, `ProbabilityTheory.hasLaw_minekaWalkSnd`,
  `ProbabilityTheory.measureReal_coe_lt_minekaCouplingTime_le`,
  `ProbabilityTheory.ae_minekaCouplingTime_lt_top`,
  `ProbabilityTheory.ae_eventually_minekaWalkFst_eq_minekaWalkSnd`,
  `ProbabilityTheory.tvDist_dirac_conv_convolutionPower_le_of_mineka`,
  `ProbabilityTheory.tvDist_dirac_conv_convolutionPower_le_of_mineka_pos`,
  `ProbabilityTheory.tvDist_dirac_conv_convolutionPower_le_of_mineka_of_le`,
  `ProbabilityTheory.tvDist_dirac_conv_convolutionPower_le_of_mineka_pos_of_le`.
- **Spread-out measures, coupling property, affine bounds, and zero–two law**:
  `MeasureTheory.Measure.IsSpreadOutWrt`,
  `MeasureTheory.Measure.isSpreadOutWrt_iff_exists_absPart_ne_zero`,
  `MeasureTheory.Measure.isSpreadOut_iff_isSpreadOutWrt_volume`,
  `ProbabilityTheory.HasRandomWalkCoupling`,
  `ProbabilityTheory.HasRandomWalkCoupling.tendsto_tvDist_dirac_conv`,
  `ProbabilityTheory.exists_pos_forall_tvDist_convolutionPower_le_affine_of_closedBall_overlap`,
  `ProbabilityTheory.exists_pos_forall_tvDist_convolutionPower_le_affine_of_power_overlap`,
  `ProbabilityTheory.hasRandomWalkCoupling_tfae`,
  `ProbabilityTheory.hasRandomWalkCoupling_iff_isSpreadOutWrt_volume`,
  `ProbabilityTheory.isSpreadOutWrt_volume_iff_forall_exists_overlap_pos`,
  `ProbabilityTheory.exists_pos_forall_tvDist_convolutionPower_le_affine_of_hasRandomWalkCoupling`.
- **Witnesses**: `ProbabilityTheory.isSpreadOutWrt_volume_uniformClosedBall`,
  `ProbabilityTheory.hasRandomWalkCoupling_uniformClosedBall`,
  `ProbabilityTheory.not_isSpreadOutWrt_volume_dirac_zero`,
  `ProbabilityTheory.not_hasRandomWalkCoupling_dirac_zero`,
  `ProbabilityTheory.exists_isProbabilityMeasure_hasRandomWalkCoupling`,
  `ProbabilityTheory.exists_isProbabilityMeasure_not_hasRandomWalkCoupling`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal MeasureTheory Topology

/-! ### 1. One-step Mineka coupling on measurable abelian groups -/

namespace ProbabilityTheory

section MinekaStepDefs

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E]

/-- **One-step Mineka step-and-sign measure** on `E × ℤ`: pairs an increment `ξ ~ μ` with a sign
step `V ∈ {-1, 0, 1}` so that `ξ + V • a ~ μ` and `V` follows the symmetric lazy step law with
activity `q = (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ`. -/
def minekaStepTriple (μ : Measure E) (a : E) : Measure (E × ℤ) :=
  (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (fun x ↦ (x, (1 : ℤ))) +
    (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac a ∗ μ)).map (fun x ↦ (x, (-1 : ℤ))) +
    (μ - (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) +
      (μ ⊓ (Measure.dirac a ∗ μ)))).map (fun x ↦ (x, (0 : ℤ)))

theorem minekaStepTriple_def (μ : Measure E) (a : E) :
    minekaStepTriple μ a =
      (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (fun x ↦ (x, (1 : ℤ))) +
        (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac a ∗ μ)).map (fun x ↦ (x, (-1 : ℤ))) +
        (μ - (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) +
          (μ ⊓ (Measure.dirac a ∗ μ)))).map (fun x ↦ (x, (0 : ℤ))) := by
  rfl

/-- **One-step Mineka coupling** of `μ` with itself along shift `a : E`: couples `(ξ, ξ')` with
marginal laws `μ` so that `ξ' - ξ ∈ {-a, 0, a}` with weights `q / 2`, `1 - q`, and `q / 2`. -/
def minekaStepCoupling (μ : Measure E) (a : E) : Measure (E × E) :=
  (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (fun x ↦ (x, x + a)) +
    (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac a ∗ μ)).map (fun x ↦ (x, x - a)) +
    (μ - (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) +
      (μ ⊓ (Measure.dirac a ∗ μ)))).map (fun x ↦ (x, x))

theorem minekaStepCoupling_def (μ : Measure E) (a : E) :
    minekaStepCoupling μ a =
      (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (fun x ↦ (x, x + a)) +
        (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac a ∗ μ)).map (fun x ↦ (x, x - a)) +
        (μ - (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) +
          (μ ⊓ (Measure.dirac a ∗ μ)))).map (fun x ↦ (x, x)) := by
  rfl

private lemma half_smul_overlap_add_le (μ : Measure E) (a : E) :
    (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) + (μ ⊓ (Measure.dirac a ∗ μ))) ≤ μ := by
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [smul_apply, add_apply, smul_eq_mul]
  calc (1 / 2 : ℝ≥0∞) * ((μ ⊓ (Measure.dirac (-a) ∗ μ)) A + (μ ⊓ (Measure.dirac a ∗ μ)) A)
      ≤ (1 / 2 : ℝ≥0∞) * (μ A + μ A) :=
        mul_le_mul_right (add_le_add (Measure.measure_mono_left inf_le_left A)
          (Measure.measure_mono_left inf_le_left A)) _
    _ = ((1 / 2 : ℝ≥0∞) * 2) * μ A := by rw [← two_mul, mul_assoc]
    _ = μ A := by rw [one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma map_minekaStepTriple {β : Type*} [MeasurableSpace β] (μ : Measure E) (a : E)
    {f : E × ℤ → β} (hf : Measurable f) :
    (minekaStepTriple μ a).map f =
      (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (fun x ↦ f (x, 1)) +
        (1 / 2 : ℝ≥0∞) • (μ ⊓ (Measure.dirac a ∗ μ)).map (fun x ↦ f (x, -1)) +
        (μ - (1 / 2 : ℝ≥0∞) • ((μ ⊓ (Measure.dirac (-a) ∗ μ)) +
          (μ ⊓ (Measure.dirac a ∗ μ)))).map (fun x ↦ f (x, 0)) := by
  have hm (c : ℤ) : Measurable fun x : E ↦ (x, c) := measurable_id'.prodMk measurable_const
  rw [minekaStepTriple, Measure.map_add _ _ hf, Measure.map_add _ _ hf,
    Measure.map_smul _ hf.aemeasurable, Measure.map_smul _ hf.aemeasurable,
    Measure.map_map hf (hm 1), Measure.map_map hf (hm (-1)), Measure.map_map hf (hm 0)]
  rfl

/-- The first marginal of `minekaStepTriple μ a` equals `μ` for every finite measure `μ`. -/
theorem minekaStepTriple_fst (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    (minekaStepTriple μ a).fst = μ := by
  have hle := half_smul_overlap_add_le μ a
  have := isFiniteMeasure_of_le μ hle
  rw [Measure.fst, map_minekaStepTriple μ a measurable_fst]
  simp only [Measure.map_id', ← smul_add]
  rw [add_comm, Measure.sub_add_cancel_of_le hle]

/-- `minekaStepTriple μ a` is a finite measure whenever `μ` is finite. -/
instance instIsFiniteMeasureMinekaStepTriple (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    IsFiniteMeasure (minekaStepTriple μ a) :=
  ⟨by rw [← Measure.fst_univ, minekaStepTriple_fst]; exact measure_lt_top μ univ⟩

/-- `minekaStepTriple μ a` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureMinekaStepTriple (μ : Measure E) [IsProbabilityMeasure μ]
    (a : E) : IsProbabilityMeasure (minekaStepTriple μ a) :=
  ⟨by rw [← Measure.fst_univ, minekaStepTriple_fst, measure_univ]⟩

end MinekaStepDefs

section MinekaStepAdd

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

private lemma measurable_shift_step (a : E) : Measurable fun p : E × ℤ ↦ p.1 + p.2 • a :=
  measurable_fst.add ((measurable_of_countable fun k : ℤ ↦ k • a).comp measurable_snd)

/-- Pushing `minekaStepTriple μ a` forward along `(ξ, V) ↦ ξ + V • a` recovers `μ`. -/
theorem minekaStepTriple_map_shift (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    (minekaStepTriple μ a).map (fun p ↦ p.1 + p.2 • a) = μ := by
  have hle := half_smul_overlap_add_le μ a
  have := isFiniteMeasure_of_le μ hle
  have : IsFiniteMeasure (μ ⊓ (Measure.dirac (-a) ∗ μ)) := isFiniteMeasure_of_le μ inf_le_left
  have : IsFiniteMeasure (μ ⊓ (Measure.dirac a ∗ μ)) := isFiniteMeasure_of_le μ inf_le_left
  rw [map_minekaStepTriple μ a (measurable_shift_step a)]
  have h1 : (fun x : E ↦ x + (1 : ℤ) • a) = fun x ↦ a + x := funext fun x ↦ by simp [add_comm]
  have h2 : (fun x : E ↦ x + (-1 : ℤ) • a) = fun x ↦ -a + x := funext fun x ↦ by simp [add_comm]
  have h3 : (fun x : E ↦ x + (0 : ℤ) • a) = id := funext fun x ↦ by simp
  rw [h1, h2, h3, Measure.map_id, ← Measure.dirac_conv, ← Measure.dirac_conv,
    Measure.dirac_conv_inf_dirac_neg_conv, Measure.dirac_neg_conv_inf_dirac_conv,
    ← smul_add, add_comm (μ ⊓ _), add_comm, Measure.sub_add_cancel_of_le hle]

/-- The `ℤ`-marginal of `minekaStepTriple μ a` is exactly `lazyWalkStepMeasure q` where
`q = (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ`. -/
theorem minekaStepTriple_snd (μ : Measure E) [IsProbabilityMeasure μ] (a : E) :
    (minekaStepTriple μ a).snd = lazyWalkStepMeasure ((μ ⊓ (Measure.dirac a ∗ μ)).real univ) := by
  let μp := μ ⊓ (Measure.dirac (-a) ∗ μ)
  let μm := μ ⊓ (Measure.dirac a ∗ μ)
  let q : ℝ := μm.real univ
  have hle : (1 / 2 : ℝ≥0∞) • (μp + μm) ≤ μ := half_smul_overlap_add_le μ a
  have : IsFiniteMeasure μm := isFiniteMeasure_of_le μ inf_le_left
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • (μp + μm)) := isFiniteMeasure_of_le μ hle
  have hcomm : μp univ = μm univ := Measure.inf_dirac_conv_comm μ a
  have hq_enn : μm univ = ENNReal.ofReal q := (ofReal_measureReal (s := univ)).symm
  have hhalf_q : (1 / 2 : ℝ≥0∞) * μm univ = ENNReal.ofReal (q / 2) := by
    rw [hq_enn, one_div, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos zero_lt_two,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  have hres : (μ - (1 / 2 : ℝ≥0∞) • (μp + μm)) univ = ENNReal.ofReal (1 - q) := by
    rw [Measure.sub_apply MeasurableSet.univ hle, smul_apply, add_apply, smul_eq_mul, hcomm,
      ← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_mul, measure_univ, hq_enn, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 measureReal_nonneg]
  rw [Measure.snd, map_minekaStepTriple μ a measurable_snd, Measure.map_const, Measure.map_const,
    Measure.map_const, smul_smul, smul_smul, hcomm, hhalf_q, hres, lazyWalkStepMeasure_def]
  ac_rfl

/-- `minekaStepCoupling μ a` is the pushforward of `minekaStepTriple μ a` along
`(ξ, V) ↦ (ξ, ξ + V • a)`. -/
theorem minekaStepCoupling_eq_map_triple (μ : Measure E) (a : E) :
    minekaStepCoupling μ a = (minekaStepTriple μ a).map (fun p ↦ (p.1, p.1 + p.2 • a)) := by
  rw [map_minekaStepTriple μ a (measurable_fst.prodMk (measurable_shift_step a)),
    minekaStepCoupling]
  congr 2 <;> congr 1 <;> ext x <;> simp [sub_eq_add_neg]

/-- The first marginal of `minekaStepCoupling μ a` equals `μ` for every finite measure `μ`. -/
theorem minekaStepCoupling_fst (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    (minekaStepCoupling μ a).fst = μ := by
  rw [minekaStepCoupling_eq_map_triple, Measure.fst,
    Measure.map_map measurable_fst (measurable_fst.prodMk (measurable_shift_step a))]
  exact minekaStepTriple_fst μ a

/-- The second marginal of `minekaStepCoupling μ a` equals `μ` for every finite measure `μ`. -/
theorem minekaStepCoupling_snd (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    (minekaStepCoupling μ a).snd = μ := by
  rw [minekaStepCoupling_eq_map_triple, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk (measurable_shift_step a))]
  exact minekaStepTriple_map_shift μ a

/-- `minekaStepCoupling μ a` is a finite measure whenever `μ` is finite. -/
instance instIsFiniteMeasureMinekaStepCoupling (μ : Measure E) [IsFiniteMeasure μ] (a : E) :
    IsFiniteMeasure (minekaStepCoupling μ a) :=
  ⟨by rw [← Measure.fst_univ, minekaStepCoupling_fst]; exact measure_lt_top μ univ⟩

/-- `minekaStepCoupling μ a` is a probability measure whenever `μ` is a probability measure. -/
theorem isProbabilityMeasure_minekaStepCoupling (μ : Measure E) [IsProbabilityMeasure μ] (a : E) :
    IsProbabilityMeasure (minekaStepCoupling μ a) :=
  ⟨by rw [← Measure.fst_univ, minekaStepCoupling_fst, measure_univ]⟩

end MinekaStepAdd

/-! ### 2. Pathwise Mineka coupling, coalescent walks, and `O((q n)^{-1/2})` decay -/

section MinekaCouplingTime

variable {E : Type*}

/-- **Mineka coupling time** `τ(ω) ∈ ℕ∞`: the first index `m : ℕ` at which the lazy sign walk
`∑ i < m, (ω i).2` hits level `1` (or `⊤` if it never hits `1`). -/
def minekaCouplingTime (ω : ℕ → E × ℤ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ ∑ i ∈ Finset.range m, (ω i).2 = 1}

theorem minekaCouplingTime_def (ω : ℕ → E × ℤ) :
    minekaCouplingTime ω =
      sInf {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ ∑ i ∈ Finset.range m, (ω i).2 = 1} := by rfl

/-- `minekaCouplingTime ω ≤ n` iff the sign partial sum hits `1` at some time `m ≤ n`. -/
theorem minekaCouplingTime_le_coe_iff (ω : ℕ → E × ℤ) (n : ℕ) :
    minekaCouplingTime ω ≤ (n : ℕ∞) ↔ ∃ m ≤ n, ∑ i ∈ Finset.range m, (ω i).2 = 1 := by
  let S : Set ℕ∞ := {k : ℕ∞ | ∃ m : ℕ, k = (m : ℕ∞) ∧ ∑ i ∈ Finset.range m, (ω i).2 = 1}
  constructor
  · intro hle
    have hle' : sInf S ≤ (n : ℕ∞) := hle
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, sInf_empty] at hle'
      exact (WithTop.coe_lt_top n).not_ge hle'
    obtain ⟨m, hm_eq, hm_sum⟩ := csInf_mem hne
    exact ⟨m, Nat.cast_le.1 (hm_eq ▸ hle'), hm_sum⟩
  · rintro ⟨m, hmn, hm_sum⟩
    exact (csInf_le (OrderBot.bddBelow S) ⟨m, rfl, hm_sum⟩).trans (Nat.cast_le.2 hmn)

/-- `(n : ℕ∞) < minekaCouplingTime ω` iff the sign partial sum avoids `1` up to time `n`. -/
theorem coe_lt_minekaCouplingTime_iff (ω : ℕ → E × ℤ) (n : ℕ) :
    (n : ℕ∞) < minekaCouplingTime ω ↔ ∀ m ≤ n, ∑ i ∈ Finset.range m, (ω i).2 ≠ 1 := by
  rw [← not_le, minekaCouplingTime_le_coe_iff]; push Not; rfl

/-- `minekaCouplingTime ω = m` iff `m` is the first index where the sign sum hits `1`. -/
theorem minekaCouplingTime_eq_coe_iff (ω : ℕ → E × ℤ) (m : ℕ) :
    minekaCouplingTime ω = (m : ℕ∞) ↔
      (∑ i ∈ Finset.range m, (ω i).2 = 1) ∧ ∀ k < m, ∑ i ∈ Finset.range k, (ω i).2 ≠ 1 := by
  constructor
  · intro heq
    obtain ⟨j, hjm, hjsum⟩ := (minekaCouplingTime_le_coe_iff ω m).1 heq.le
    have hmin : ∀ k < m, ∑ i ∈ Finset.range k, (ω i).2 ≠ 1 := fun k hkm hksum ↦ by
      have hle := (minekaCouplingTime_le_coe_iff ω k).2 ⟨k, le_rfl, hksum⟩
      rw [heq, Nat.cast_le] at hle; omega
    have hjeq : j = m := by by_contra hne; exact hmin j (lt_of_le_of_ne hjm hne) hjsum
    exact ⟨hjeq ▸ hjsum, hmin⟩
  · rintro ⟨hmsum, hmin⟩
    refine le_antisymm ((minekaCouplingTime_le_coe_iff ω m).2 ⟨m, le_rfl, hmsum⟩)
      (le_csInf ⟨(m : ℕ∞), m, rfl, hmsum⟩ ?_)
    rintro _ ⟨k, rfl, hksum⟩
    by_contra hlt; push Not at hlt; exact hmin k (Nat.cast_lt.1 hlt) hksum

/-- The Mineka coupling time is never `0`. -/
theorem minekaCouplingTime_ne_zero (ω : ℕ → E × ℤ) : minekaCouplingTime ω ≠ 0 := by
  intro h0
  have h := (minekaCouplingTime_eq_coe_iff ω 0).1 (by simpa using h0)
  simp at h

end MinekaCouplingTime

section MinekaWalkDefs

variable {E : Type*} [AddCommGroup E]

/-- First coalescent Mineka random walk started at `x : E`:
`minekaWalkFst x ω n = x + ∑ i < n, (ω i).1`. -/
def minekaWalkFst (x : E) (ω : ℕ → E × ℤ) (n : ℕ) : E :=
  x + ∑ i ∈ Finset.range n, (ω i).1

theorem minekaWalkFst_def (x : E) (ω : ℕ → E × ℤ) (n : ℕ) :
    minekaWalkFst x ω n = x + ∑ i ∈ Finset.range n, (ω i).1 := by rfl

/-- Second coalescent Mineka random walk started at `y : E`: follows the shifted increments
`(ω i).1 + (ω i).2 • (x - y)` strictly before `minekaCouplingTime ω` and coalesces with
`minekaWalkFst x ω n` at and after `minekaCouplingTime ω`. -/
def minekaWalkSnd (x y : E) (ω : ℕ → E × ℤ) (n : ℕ) : E :=
  if minekaCouplingTime ω ≤ (n : ℕ∞) then
    x + ∑ i ∈ Finset.range n, (ω i).1
  else
    y + ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2 • (x - y))

theorem minekaWalkSnd_def (x y : E) (ω : ℕ → E × ℤ) (n : ℕ) :
    minekaWalkSnd x y ω n =
      if minekaCouplingTime ω ≤ (n : ℕ∞) then
        x + ∑ i ∈ Finset.range n, (ω i).1
      else
        y + ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2 • (x - y)) := by rfl

/-- Once `minekaCouplingTime ω ≤ n`, the two coupled Mineka walks agree. -/
theorem minekaWalkSnd_eq_minekaWalkFst_of_le (x y : E) {ω : ℕ → E × ℤ} {n : ℕ}
    (h : minekaCouplingTime ω ≤ (n : ℕ∞)) :
    minekaWalkSnd x y ω n = minekaWalkFst x ω n := by
  simp [minekaWalkSnd, minekaWalkFst, h]

end MinekaWalkDefs

section MinekaPathDef

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E]

/-- **Canonical Mineka path measure** on `ℕ → E × ℤ`: the infinite i.i.d. product of
`minekaStepTriple μ a`. -/
def minekaPathMeasure (μ : Measure E) (a : E) : Measure (ℕ → E × ℤ) :=
  Measure.infinitePi fun _ : ℕ ↦ minekaStepTriple μ a

theorem minekaPathMeasure_def (μ : Measure E) (a : E) :
    minekaPathMeasure μ a = Measure.infinitePi fun _ : ℕ ↦ minekaStepTriple μ a := by rfl

/-- `minekaPathMeasure μ a` is a probability measure. -/
instance instIsProbabilityMeasureMinekaPathMeasure (μ : Measure E) [IsProbabilityMeasure μ]
    (a : E) : IsProbabilityMeasure (minekaPathMeasure μ a) := by
  unfold minekaPathMeasure; infer_instance

end MinekaPathDef

section MinekaPathMeas

variable {E : Type*} [MeasurableSpace E]

private lemma measurable_mineka_sign_sum (k : ℕ) :
    Measurable fun ω : ℕ → E × ℤ ↦ ∑ i ∈ Finset.range k, (ω i).2 :=
  Finset.measurable_sum _ fun i _ ↦ measurable_snd.comp (measurable_pi_apply i)

private lemma measurableSet_minekaCouplingTime_le (n : ℕ) :
    MeasurableSet {ω : ℕ → E × ℤ | minekaCouplingTime ω ≤ (n : ℕ∞)} := by
  have heq : {ω : ℕ → E × ℤ | minekaCouplingTime ω ≤ (n : ℕ∞)} =
      ⋃ m ∈ Finset.range (n + 1), {ω : ℕ → E × ℤ | ∑ i ∈ Finset.range m, (ω i).2 = 1} := by
    ext ω; simp [minekaCouplingTime_le_coe_iff]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun m _ ↦
    measurableSet_eq_fun (measurable_mineka_sign_sum m) measurable_const

private lemma measurableSet_minekaCouplingTime_eq (m : ℕ) :
    MeasurableSet {ω : ℕ → E × ℤ | minekaCouplingTime ω = (m : ℕ∞)} := by
  have heq : {ω : ℕ → E × ℤ | minekaCouplingTime ω = (m : ℕ∞)} =
      {ω : ℕ → E × ℤ | ∑ i ∈ Finset.range m, (ω i).2 = 1} ∩
        ⋂ k ∈ Finset.range m, {ω : ℕ → E × ℤ | ∑ i ∈ Finset.range k, (ω i).2 ≠ 1} := by
    ext ω; simp [minekaCouplingTime_eq_coe_iff]
  rw [heq]
  exact (measurableSet_eq_fun (measurable_mineka_sign_sum m) measurable_const).inter
    (Finset.measurableSet_biInter _ fun k _ ↦
      (measurableSet_eq_fun (measurable_mineka_sign_sum k) measurable_const).compl)

end MinekaPathMeas

section MinekaPathTheorems

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

private lemma measurable_minekaWalkFst (x : E) (n : ℕ) :
    Measurable fun ω : ℕ → E × ℤ ↦ minekaWalkFst x ω n :=
  measurable_const.add <| Finset.measurable_sum _ fun i _ ↦
    measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_minekaWalkSnd (x y : E) (n : ℕ) :
    Measurable fun ω : ℕ → E × ℤ ↦ minekaWalkSnd x y ω n :=
  Measurable.ite (measurableSet_minekaCouplingTime_le n) (measurable_minekaWalkFst x n)
    (measurable_const.add <| Finset.measurable_sum _ fun i _ ↦
      (measurable_shift_step (x - y)).comp (measurable_pi_apply i))

private lemma hasLaw_sum_coord (μ : Measure E) [IsProbabilityMeasure μ] (a : E)
    {f : E × ℤ → E} (hf : Measurable f) (hlaw_step : (minekaStepTriple μ a).map f = μ)
    (s : Finset ℕ) :
    HasLaw (fun ω : ℕ → E × ℤ ↦ ∑ i ∈ s, f (ω i))
      (μ.convolutionPower s.card) (minekaPathMeasure μ a) := by
  have hindep : iIndepFun (fun i (ω : ℕ → E × ℤ) ↦ f (ω i)) (minekaPathMeasure μ a) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ minekaStepTriple μ a) (X := fun _ ↦ f) (fun _ ↦ hf)
  have hlaw : ∀ i : ℕ, HasLaw (fun ω : ℕ → E × ℤ ↦ f (ω i)) μ (minekaPathMeasure μ a) := fun i ↦ by
    refine ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    change (Measure.infinitePi fun _ : ℕ ↦ minekaStepTriple μ a).map (f ∘ fun ω ↦ ω i) = μ
    rw [← Measure.map_map hf (measurable_pi_apply i), Measure.infinitePi_map_eval, hlaw_step]
  simpa only [Finset.sum_fn] using hindep.hasLaw_finset_sum_convolutionPower hlaw s

private lemma hasLaw_add_sum_coord (μ : Measure E) [IsProbabilityMeasure μ] (a x : E)
    {f : E × ℤ → E} (hf : Measurable f) (hlaw_step : (minekaStepTriple μ a).map f = μ) (n : ℕ) :
    HasLaw (fun ω : ℕ → E × ℤ ↦ x + ∑ i ∈ Finset.range n, f (ω i))
      (Measure.dirac x ∗ μ.convolutionPower n) (minekaPathMeasure μ a) := by
  have hsum := hasLaw_sum_coord μ a hf hlaw_step (Finset.range n)
  rw [Finset.card_range] at hsum
  have hm : Measurable fun ω : ℕ → E × ℤ ↦ ∑ i ∈ Finset.range n, f (ω i) :=
    Finset.measurable_sum _ fun i _ ↦ hf.comp (measurable_pi_apply i)
  refine ⟨(measurable_const.add hm).aemeasurable, ?_⟩
  rw [Measure.dirac_conv, ← hsum.map_eq, Measure.map_map (measurable_const_add x) hm]
  rfl

/-- At every time `n : ℕ`, `minekaWalkFst x · n` has law `Measure.dirac x ∗ μ.convolutionPower n`
under `minekaPathMeasure μ a`. -/
theorem hasLaw_minekaWalkFst (μ : Measure E) [IsProbabilityMeasure μ] (a x : E) (n : ℕ) :
    HasLaw (fun ω ↦ minekaWalkFst x ω n) (Measure.dirac x ∗ μ.convolutionPower n)
      (minekaPathMeasure μ a) :=
  hasLaw_add_sum_coord μ a x measurable_fst (minekaStepTriple_fst μ a) n

private lemma mineka_suffix_exchange (μ : Measure E) [IsProbabilityMeasure μ] (x y : E)
    {m n : ℕ} (hmn : m ≤ n) {A : Set E} (hA : MeasurableSet A) :
    minekaPathMeasure μ (x - y)
        ({ω | minekaCouplingTime ω = (m : ℕ∞)} ∩
          {ω | x + ∑ i ∈ Finset.range n, (ω i).1 ∈ A}) =
      minekaPathMeasure μ (x - y)
        ({ω | minekaCouplingTime ω = (m : ℕ∞)} ∩
          {ω | y + ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2 • (x - y)) ∈ A}) := by
  let P := minekaPathMeasure μ (x - y)
  let pre : (ℕ → E × ℤ) → (Finset.range m → E × ℤ) := fun ω i ↦ ω i.1
  let suf1 : (ℕ → E × ℤ) → E := fun ω ↦ ∑ i ∈ Finset.Ico m n, (ω i).1
  let suf2 : (ℕ → E × ℤ) → E := fun ω ↦ ∑ i ∈ Finset.Ico m n, ((ω i).1 + (ω i).2 • (x - y))
  have hpre_meas : Measurable pre := measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  have hsuf1_meas : Measurable suf1 :=
    Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  have hsuf2_meas : Measurable suf2 :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_shift_step (x - y)).comp (measurable_pi_apply i)
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) :=
    Finset.disjoint_left.2 fun _ h1 h2 ↦
      not_lt_of_ge (Finset.mem_Ico.1 h2).1 (Finset.mem_range.1 h1)
  have hblock := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ minekaStepTriple μ (x - y))
    (X := fun _ p ↦ p) (fun _ ↦ measurable_id)).indepFun_finset (Finset.range m) (Finset.Ico m n)
    hdisj (fun i ↦ measurable_pi_apply i)
  have hsuf1_eq : suf1 = (fun f : Finset.Ico m n → E × ℤ ↦ ∑ i, (f i).1) ∘
      fun ω (i : Finset.Ico m n) ↦ ω i.1 :=
    funext fun ω ↦ (Finset.sum_attach (Finset.Ico m n) fun i ↦ (ω i).1).symm
  have hsuf2_eq : suf2 = (fun f : Finset.Ico m n → E × ℤ ↦
      ∑ i, ((f i).1 + (f i).2 • (x - y))) ∘ fun ω (i : Finset.Ico m n) ↦ ω i.1 :=
    funext fun ω ↦ (Finset.sum_attach (Finset.Ico m n) fun i ↦ (ω i).1 + (ω i).2 • (x - y)).symm
  have hind1 : IndepFun pre suf1 P := hsuf1_eq ▸ hblock.comp measurable_id
    (Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i))
  have hind2 : IndepFun pre suf2 P := hsuf2_eq ▸ hblock.comp measurable_id
    (Finset.measurable_sum _ fun i _ ↦ (measurable_shift_step (x - y)).comp (measurable_pi_apply i))
  have hmap_eq : P.map (fun ω ↦ (pre ω, suf1 ω)) = P.map (fun ω ↦ (pre ω, suf2 ω)) := by
    rw [hind1.map_prod_eq_prod_map_map hpre_meas.aemeasurable hsuf1_meas.aemeasurable,
      hind2.map_prod_eq_prod_map_map hpre_meas.aemeasurable hsuf2_meas.aemeasurable,
      (hasLaw_sum_coord μ (x - y) measurable_fst (minekaStepTriple_fst μ (x - y)) _).map_eq,
      (hasLaw_sum_coord μ (x - y) (measurable_shift_step (x - y))
        (minekaStepTriple_map_shift μ (x - y)) _).map_eq]
  let B : Set ((Finset.range m → E × ℤ) × E) :=
    {p | ((∑ i : Finset.range m, (p.1 i).2 = 1) ∧
      ∀ k < m, ∑ i : Finset.range m, (if i.1 < k then (p.1 i).2 else 0) ≠ 1) ∧
      x + (∑ i : Finset.range m, (p.1 i).1) + p.2 ∈ A}
  have hB_meas : MeasurableSet B := by
    have hm1 : MeasurableSet {p : (Finset.range m → E × ℤ) × E |
        ∑ i : Finset.range m, (p.1 i).2 = 1} :=
      measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦
        measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)) measurable_const
    have hm2 : MeasurableSet {p : (Finset.range m → E × ℤ) × E |
        ∀ k < m, ∑ i : Finset.range m, (if i.1 < k then (p.1 i).2 else 0) ≠ 1} := by
      rw [show {p : (Finset.range m → E × ℤ) × E |
          ∀ k < m, ∑ i : Finset.range m, (if i.1 < k then (p.1 i).2 else 0) ≠ 1} =
          ⋂ k ∈ Finset.range m, {p |
            ∑ i : Finset.range m, (if i.1 < k then (p.1 i).2 else 0) ≠ 1} by ext p; simp]
      refine Finset.measurableSet_biInter _ fun k _ ↦
        (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ ?_) measurable_const).compl
      by_cases hik : i.1 < k
      · simp only [hik, ↓reduceIte]
        exact measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
      · simp only [hik, ↓reduceIte]; exact measurable_const
    exact (hm1.inter hm2).inter (((measurable_const.add (Finset.measurable_sum _ fun i _ ↦
      measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst))).add measurable_snd) hA)
  have hsum1 (ω : ℕ → E × ℤ) : ∑ i : Finset.range m, (pre ω i).1 = ∑ i ∈ Finset.range m, (ω i).1 :=
    Finset.sum_attach (Finset.range m) fun i ↦ (ω i).1
  have hsum2 (ω : ℕ → E × ℤ) : ∑ i : Finset.range m, (pre ω i).2 = ∑ i ∈ Finset.range m, (ω i).2 :=
    Finset.sum_attach (Finset.range m) fun i ↦ (ω i).2
  have hpre_tau (ω : ℕ → E × ℤ) :
      minekaCouplingTime ω = (m : ℕ∞) ↔
        (∑ i : Finset.range m, (pre ω i).2 = 1) ∧
          ∀ k < m, ∑ i : Finset.range m, (if i.1 < k then (pre ω i).2 else 0) ≠ 1 := by
    rw [minekaCouplingTime_eq_coe_iff, hsum2]
    refine and_congr_right fun _ ↦ forall_congr' fun k ↦ imp_congr_right fun hkm ↦ ?_
    have hk : ∑ i : Finset.range m, (if i.1 < k then (pre ω i).2 else 0) =
        ∑ i ∈ Finset.range k, (ω i).2 := by
      change ∑ i ∈ (Finset.range m).attach, (if i.1 < k then (ω i.1).2 else 0) = _
      rw [Finset.sum_attach (Finset.range m) (fun i ↦ if i < k then (ω i).2 else 0),
        ← Finset.sum_filter]
      congr 1; ext i; simp [Finset.mem_range]; omega
    rw [hk]
  have hset1 : {ω | minekaCouplingTime ω = (m : ℕ∞)} ∩
        {ω | x + ∑ i ∈ Finset.range n, (ω i).1 ∈ A} = (fun ω ↦ (pre ω, suf1 ω)) ⁻¹' B := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B, hpre_tau]
    exact and_congr_right fun _ ↦ by
      rw [hsum1, add_assoc, Finset.sum_range_add_sum_Ico (fun i ↦ (ω i).1) hmn]
  have hset2 : {ω | minekaCouplingTime ω = (m : ℕ∞)} ∩
        {ω | y + ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2 • (x - y)) ∈ A} =
      (fun ω ↦ (pre ω, suf2 ω)) ⁻¹' B := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, B, hpre_tau]
    refine and_congr_right fun hhit ↦ ?_
    rw [← Finset.sum_range_add_sum_Ico (fun i ↦ (ω i).1 + (ω i).2 • (x - y)) hmn, ← add_assoc,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← hsum2, hhit.1, one_zsmul, hsum1,
      show y + (∑ i ∈ Finset.range m, (ω i).1 + (x - y)) =
        x + ∑ i ∈ Finset.range m, (ω i).1 by abel]
  change P _ = P _
  rw [hset1, hset2, ← Measure.map_apply (hpre_meas.prodMk hsuf1_meas) hB_meas,
    ← Measure.map_apply (hpre_meas.prodMk hsuf2_meas) hB_meas, hmap_eq]

/-- At every time `n : ℕ`, `minekaWalkSnd x y · n` has law `Measure.dirac y ∗ μ.convolutionPower n`
under `minekaPathMeasure μ (x - y)`. -/
theorem hasLaw_minekaWalkSnd (μ : Measure E) [IsProbabilityMeasure μ] (x y : E) (n : ℕ) :
    HasLaw (fun ω ↦ minekaWalkSnd x y ω n) (Measure.dirac y ∗ μ.convolutionPower n)
      (minekaPathMeasure μ (x - y)) := by
  let P := minekaPathMeasure μ (x - y)
  let Y' : (ℕ → E × ℤ) → E := fun ω ↦ y + ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2 • (x - y))
  have hY'_meas : Measurable Y' :=
    measurable_const.add <| Finset.measurable_sum _ fun i _ ↦
      (measurable_shift_step (x - y)).comp (measurable_pi_apply i)
  have hY'_law : P.map Y' = Measure.dirac y ∗ μ.convolutionPower n :=
    (hasLaw_add_sum_coord μ (x - y) y (measurable_shift_step (x - y))
      (minekaStepTriple_map_shift μ (x - y)) n).map_eq
  refine ⟨(measurable_minekaWalkSnd x y n).aemeasurable, ?_⟩
  rw [← hY'_law]; ext A hA
  rw [Measure.map_apply (measurable_minekaWalkSnd x y n) hA, Measure.map_apply hY'_meas hA]
  let H : Set (ℕ → E × ℤ) := {ω | minekaCouplingTime ω ≤ (n : ℕ∞)}
  have hH_meas : MeasurableSet H := measurableSet_minekaCouplingTime_le n
  rw [← measure_inter_add_sdiff _ hH_meas, ← measure_inter_add_sdiff (Y' ⁻¹' A) hH_meas]
  have hdiff_eq : (fun ω ↦ minekaWalkSnd x y ω n) ⁻¹' A \ H = Y' ⁻¹' A \ H := by
    ext ω; simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_ofPred_eq, H]
    refine and_congr_left fun hnot ↦ ?_; simp [minekaWalkSnd, Y', hnot]
  have hpart (S : Set (ℕ → E × ℤ)) (hS : MeasurableSet S) :
      P (S ∩ H) = ∑ m ∈ Finset.range (n + 1), P ({ω | minekaCouplingTime ω = (m : ℕ∞)} ∩ S) := by
    have hunion : S ∩ H =
        ⋃ m ∈ Finset.range (n + 1), ({ω | minekaCouplingTime ω = (m : ℕ∞)} ∩ S) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff,
        Set.mem_ofPred_eq, H]
      exact ⟨fun ⟨hωS, hle⟩ ↦ by
          rcases WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle) with
            ⟨m, hm⟩
          exact ⟨m, Nat.cast_le.1 (hm ▸ hle), hm.symm, hωS⟩,
        fun ⟨m, hmn, hm, hωS⟩ ↦ ⟨hωS, hm ▸ Nat.cast_le.2 hmn⟩⟩
    rw [hunion, measure_biUnion_finset]
    · exact fun _ _ _ _ hij ↦ Set.disjoint_left.2 fun _ h1 h2 ↦
        hij (Nat.cast_injective (h1.1.symm.trans h2.1))
    · exact fun m _ ↦ (measurableSet_minekaCouplingTime_eq m).inter hS
  rw [hdiff_eq, hpart _ ((measurable_minekaWalkSnd x y n) hA), hpart _ (hY'_meas hA)]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hleft : {ω | minekaCouplingTime ω = (m : ℕ∞)} ∩
      ((fun ω ↦ minekaWalkSnd x y ω n) ⁻¹' A) =
      {ω | minekaCouplingTime ω = (m : ℕ∞)} ∩ {ω | x + ∑ i ∈ Finset.range n, (ω i).1 ∈ A} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    exact and_congr_right fun hmeq ↦ by simp [minekaWalkSnd, hmeq ▸ Nat.cast_le.2 hmn]
  rw [hleft]; exact mineka_suffix_exchange μ x y hmn hA

/-- **Mineka coupling-time survival bound**: if `q = (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ > 0`,
then `(minekaPathMeasure μ a).real {ω | n < minekaCouplingTime ω} ≤ 2 / Real.sqrt (q * (n + 1))`. -/
theorem measureReal_coe_lt_minekaCouplingTime_le (μ : Measure E) [IsProbabilityMeasure μ] (a : E)
    (hq : 0 < (μ ⊓ (Measure.dirac a ∗ μ)).real univ) (n : ℕ) :
    (minekaPathMeasure μ a).real {ω | (n : ℕ∞) < minekaCouplingTime ω} ≤
      2 / Real.sqrt ((μ ⊓ (Measure.dirac a ∗ μ)).real univ * (n + 1)) := by
  let P := minekaPathMeasure μ a
  let q : ℝ := (μ ⊓ (Measure.dirac a ∗ μ)).real univ
  have hq1 : q ≤ 1 := by
    rw [show q = ((μ ⊓ (Measure.dirac a ∗ μ)) univ).toReal from rfl, ← ENNReal.toReal_one,
      ← measure_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top μ univ) (Measure.measure_mono_left inf_le_left univ)
  have hIndep : iIndepFun (fun i (ω : ℕ → E × ℤ) ↦ (ω i).2) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ minekaStepTriple μ a)
      (X := fun _ p ↦ p.2) (fun _ ↦ measurable_snd)
  have hLaw : ∀ i : ℕ, HasLaw (fun ω : ℕ → E × ℤ ↦ (ω i).2) (lazyWalkStepMeasure q) P := fun i ↦ by
    refine ⟨(measurable_snd.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    change (Measure.infinitePi fun _ : ℕ ↦ minekaStepTriple μ a).map (Prod.snd ∘ fun ω ↦ ω i) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply i), Measure.infinitePi_map_eval]
    exact minekaStepTriple_snd μ a
  have hstep_ae : ∀ i : ℕ, ∀ᵐ ω ∂P, (ω i).2 ≤ 1 := fun i ↦ by
    rw [ae_iff]
    have hm : Measurable fun ω : ℕ → E × ℤ ↦ (ω i).2 := measurable_snd.comp (measurable_pi_apply i)
    have hpre : P {ω : ℕ → E × ℤ | ¬ (ω i).2 ≤ 1} = lazyWalkStepMeasure q {k : ℤ | ¬ k ≤ 1} := by
      rw [← (hLaw i).map_eq, Measure.map_apply hm MeasurableSet.of_discrete]; rfl
    rw [hpre, ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.of_discrete]
    refine tsum_eq_zero_iff.2 fun k ↦ ?_
    by_cases hk : ¬ k ≤ 1
    · rw [Set.indicator_of_mem hk, lazyWalkStepMeasure_singleton_of_not_mem (by omega)
        (by omega) (by omega)]
    · exact Set.indicator_of_notMem hk _
  have hle_meas : P {ω | (n : ℕ∞) < minekaCouplingTime ω} ≤
      P {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, (ω i).2 < 1} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_all_iff.2 hstep_ae] with ω hω hlt k hkn
    have hne := (coe_lt_minekaCouplingTime_iff ω n).1 hlt
    induction k with
    | zero => simp
    | succ j ih =>
      have := ih (by omega); have := hω j; have := hne (j + 1) hkn
      rw [Finset.sum_range_succ] at *; omega
  exact (ENNReal.toReal_mono (measure_ne_top P _) hle_meas).trans
    (measureReal_forall_le_sum_lt_one_le_of_lazyWalk hq hq1 hIndep hLaw n)

/-- Whenever `0 < (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ`, the Mineka coupling time is
almost surely finite. -/
theorem ae_minekaCouplingTime_lt_top (μ : Measure E) [IsProbabilityMeasure μ] (a : E)
    (hq : 0 < (μ ⊓ (Measure.dirac a ∗ μ)).real univ) :
    ∀ᵐ ω ∂(minekaPathMeasure μ a), minekaCouplingTime ω < ⊤ := by
  let P := minekaPathMeasure μ a
  let q : ℝ := (μ ⊓ (Measure.dirac a ∗ μ)).real univ
  rw [ae_iff]
  have hzero_real : P.real {ω | ¬ minekaCouplingTime ω < ⊤} = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (q * ((n : ℝ) + 1))) atTop atTop :=
      (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun _ hx ↦ Real.le_sqrt_of_sq_le hx⟩).comp
        (Filter.Tendsto.const_mul_atTop hq
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine ge_of_tendsto ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hsqrt)
      (Eventually.of_forall fun n ↦ ?_)
    have hsub : {ω : ℕ → E × ℤ | ¬ minekaCouplingTime ω < ⊤} ⊆
        {ω | (n : ℕ∞) < minekaCouplingTime ω} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, not_lt, top_le_iff] at hω; simp [hω]
    exact (measureReal_mono hsub).trans (measureReal_coe_lt_minekaCouplingTime_le μ a hq n)
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hzero_real
  exact hzero_real.resolve_right (measure_ne_top P _)

/-- Whenever `0 < (μ ⊓ (Measure.dirac (x - y) ∗ μ)).real Set.univ`, the two Mineka coupled random
walks coalesce almost surely in finite time. -/
theorem ae_eventually_minekaWalkFst_eq_minekaWalkSnd (μ : Measure E) [IsProbabilityMeasure μ]
    (x y : E) (hq : 0 < (μ ⊓ (Measure.dirac (x - y) ∗ μ)).real univ) :
    ∀ᵐ ω ∂(minekaPathMeasure μ (x - y)),
      ∃ N : ℕ, ∀ n ≥ N, minekaWalkFst x ω n = minekaWalkSnd x y ω n := by
  filter_upwards [ae_minekaCouplingTime_lt_top μ (x - y) hq] with ω hlt
  obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.1 hlt.ne
  exact ⟨N, fun n hn ↦ (minekaWalkSnd_eq_minekaWalkFst_of_le x y (hN ▸ Nat.cast_le.2 hn)).symm⟩

/-- **Mineka total-variation bound (general `n : ℕ`)**: for any probability measure `μ` on a
measurable abelian group `E` and any shift `a : E` with positive overlap
`q = (μ ⊓ (Measure.dirac a ∗ μ)).real Set.univ > 0`,
`tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤ 4 / √(q (n + 1))`. -/
theorem tvDist_dirac_conv_convolutionPower_le_of_mineka (μ : Measure E) [IsProbabilityMeasure μ]
    (a : E) (hq : 0 < (μ ⊓ (Measure.dirac a ∗ μ)).real univ) (n : ℕ) :
    tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      4 / Real.sqrt ((μ ⊓ (Measure.dirac a ∗ μ)).real univ * (n + 1)) := by
  let P := minekaPathMeasure μ a
  have h1 := hasLaw_minekaWalkFst μ a a n
  have h2 : HasLaw (fun ω ↦ minekaWalkSnd a 0 ω n) (μ.convolutionPower n) P := by
    simpa [P, sub_zero, Measure.dirac_zero_conv] using hasLaw_minekaWalkSnd μ a 0 n
  have hetv : etvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      2 * P {ω | (n : ℕ∞) < minekaCouplingTime ω} := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    rw [← h1.map_eq, ← h2.map_eq,
      Measure.map_apply (measurable_minekaWalkFst a n) hA,
      Measure.map_apply (measurable_minekaWalkSnd a 0 n) hA]
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hle : minekaCouplingTime ω ≤ (n : ℕ∞)
    · exact Or.inl (by simpa [minekaWalkSnd_eq_minekaWalkFst_of_le a 0 hle] using hω)
    · exact Or.inr (lt_of_not_ge hle)
  have htv : tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      2 * P.real {ω | (n : ℕ∞) < minekaCouplingTime ω} := by
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P _)) hetv
    rwa [← tvDist, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← measureReal_def] at hto
  calc tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n)
      ≤ 2 * P.real {ω | (n : ℕ∞) < minekaCouplingTime ω} := htv
    _ ≤ 2 * (2 / Real.sqrt ((μ ⊓ (Measure.dirac a ∗ μ)).real univ * (n + 1))) :=
        mul_le_mul_of_nonneg_left (measureReal_coe_lt_minekaCouplingTime_le μ a hq n) (by norm_num)
    _ = 4 / Real.sqrt ((μ ⊓ (Measure.dirac a ∗ μ)).real univ * (n + 1)) := by ring

/-- Positive-horizon form of `tvDist_dirac_conv_convolutionPower_le_of_mineka`. -/
theorem tvDist_dirac_conv_convolutionPower_le_of_mineka_pos (μ : Measure E)
    [IsProbabilityMeasure μ] (a : E) (hq : 0 < (μ ⊓ (Measure.dirac a ∗ μ)).real univ)
    {n : ℕ} (hn : 1 ≤ n) :
    tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      4 / Real.sqrt ((μ ⊓ (Measure.dirac a ∗ μ)).real univ * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (tvDist_dirac_conv_convolutionPower_le_of_mineka μ a hq n).trans <|
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (mul_pos hq hn_pos))
      (Real.sqrt_le_sqrt (by nlinarith))

/-- Monotone-lower-bound form of `tvDist_dirac_conv_convolutionPower_le_of_mineka`. -/
theorem tvDist_dirac_conv_convolutionPower_le_of_mineka_of_le (μ : Measure E)
    [IsProbabilityMeasure μ] (a : E) {η : ℝ} (hη : 0 < η)
    (hle : η ≤ (μ ⊓ (Measure.dirac a ∗ μ)).real univ) (n : ℕ) :
    tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      4 / Real.sqrt (η * (n + 1)) :=
  (tvDist_dirac_conv_convolutionPower_le_of_mineka μ a (hη.trans_le hle) n).trans <|
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle (by positivity)))

/-- Positive-horizon monotone form of `tvDist_dirac_conv_convolutionPower_le_of_mineka`. -/
theorem tvDist_dirac_conv_convolutionPower_le_of_mineka_pos_of_le (μ : Measure E)
    [IsProbabilityMeasure μ] (a : E) {η : ℝ} (hη : 0 < η)
    (hle : η ≤ (μ ⊓ (Measure.dirac a ∗ μ)).real univ) {n : ℕ} (hn : 1 ≤ n) :
    tvDist (Measure.dirac a ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      4 / Real.sqrt (η * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  exact (tvDist_dirac_conv_convolutionPower_le_of_mineka_pos μ a (hη.trans_le hle) hn).trans <|
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (mul_pos hη hn_pos))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hn_pos.le))

end MinekaPathTheorems

end ProbabilityTheory

/-! ### 3. Spread-out measures and the random-walk coupling property -/

namespace MeasureTheory.Measure

section SpreadOutWrt

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- A measure `μ` on an additive monoid `E` is **spread-out with respect to a reference measure
`ρ`** if some positive convolution power `μ.convolutionPower n` (`n ≥ 1`) is not mutually singular
with respect to `ρ`. -/
def IsSpreadOutWrt (μ ρ : Measure E) : Prop :=
  ∃ n ≥ 1, ¬ Measure.MutuallySingular (μ.convolutionPower n) ρ

@[simp, grind =]
theorem isSpreadOutWrt_iff {μ ρ : Measure E} :
    μ.IsSpreadOutWrt ρ ↔ ∃ n ≥ 1, ¬ Measure.MutuallySingular (μ.convolutionPower n) ρ :=
  Iff.rfl

/-- For an `s`-finite measure `μ` and a `σ`-finite reference measure `ρ`, `μ.IsSpreadOutWrt ρ`
iff some positive convolution power has a nonzero `ρ`-absolutely continuous part. -/
theorem isSpreadOutWrt_iff_exists_absPart_ne_zero {μ ρ : Measure E} [SFinite μ] [SigmaFinite ρ] :
    μ.IsSpreadOutWrt ρ ↔ ∃ n ≥ 1, (μ.convolutionPower n).absPart ρ ≠ 0 := by
  simp only [isSpreadOutWrt_iff]
  exact exists_congr fun n ↦ and_congr_right fun _ ↦
    (Measure.absPart_ne_zero_iff_not_mutuallySingular (μ.convolutionPower n) ρ).symm

/-- An `s`-finite measure not mutually singular with `ρ` is spread-out with respect to `ρ`. -/
theorem isSpreadOutWrt_of_not_mutuallySingular [MeasurableAdd₂ E] {μ ρ : Measure E} [SFinite μ]
    (h : ¬ Measure.MutuallySingular μ ρ) : μ.IsSpreadOutWrt ρ :=
  ⟨1, le_rfl, by rwa [Measure.convolutionPower_one]⟩

/-- On `ℝ`, `MeasureTheory.Measure.IsSpreadOut` agrees with `IsSpreadOutWrt volume`. -/
theorem isSpreadOut_iff_isSpreadOutWrt_volume {μ : Measure ℝ} :
    μ.IsSpreadOut ↔ μ.IsSpreadOutWrt volume := by
  rw [Measure.isSpreadOut_iff, Measure.isSpreadOutWrt_iff]

end SpreadOutWrt

end MeasureTheory.Measure

namespace ProbabilityTheory

section RandomWalkCouplingProp

variable {E : Type*} [MeasurableSpace E] [AddMonoid E]

/-- A measure `μ` on an additive monoid `E` has the **random-walk coupling property** if for every
shift `x : E`, `tvDist (Measure.dirac x ∗ μ.convolutionPower n) (μ.convolutionPower n) → 0`. -/
def HasRandomWalkCoupling (μ : Measure E) : Prop :=
  ∀ x : E, Tendsto (fun n : ℕ ↦ tvDist (Measure.dirac x ∗ μ.convolutionPower n)
    (μ.convolutionPower n)) atTop (𝓝 0)

theorem hasRandomWalkCoupling_def (μ : Measure E) :
    HasRandomWalkCoupling μ =
      (∀ x : E, Tendsto (fun n : ℕ ↦ tvDist (Measure.dirac x ∗ μ.convolutionPower n)
        (μ.convolutionPower n)) atTop (𝓝 0)) := by rfl

@[simp, grind =]
theorem hasRandomWalkCoupling_iff {μ : Measure E} :
    HasRandomWalkCoupling μ ↔
      ∀ x : E, Tendsto (fun n : ℕ ↦ tvDist (Measure.dirac x ∗ μ.convolutionPower n)
        (μ.convolutionPower n)) atTop (𝓝 0) :=
  Iff.rfl

end RandomWalkCouplingProp

/-- On a measurable abelian group, `HasRandomWalkCoupling μ` implies convergence to `0` of
`tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n)` for
all `x, y : E`. -/
theorem HasRandomWalkCoupling.tendsto_tvDist_dirac_conv {E : Type*} [MeasurableSpace E]
    [AddCommGroup E] [MeasurableAdd₂ E] {μ : Measure E} [SFinite μ]
    (h : HasRandomWalkCoupling μ) (x y : E) :
    Tendsto (fun n : ℕ ↦ tvDist (Measure.dirac x ∗ μ.convolutionPower n)
      (Measure.dirac y ∗ μ.convolutionPower n)) atTop (𝓝 0) := by
  simpa only [tvDist_dirac_conv_dirac_conv] using h (x - y)

/-! ### 4. Closed-ball overlap to global affine `O((1 + ‖x - y‖) / √n)` bounds -/

section ClosedBallHelpers

variable {E : Type*} [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]

private lemma tvDist_dirac_nsmul_conv_le (μ : Measure E) [IsFiniteMeasure μ] (a : E) (k : ℕ) :
    tvDist (Measure.dirac (k • a) ∗ μ) μ ≤ (k : ℝ) * tvDist (Measure.dirac a ∗ μ) μ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have htri := tvDist_triangle (Measure.dirac ((m + 1) • a) ∗ μ)
      (Measure.dirac (m • a) ∗ μ) μ
    have hdiff : (m + 1) • a - m • a = a := by rw [succ_nsmul, add_sub_cancel_left]
    rw [tvDist_dirac_conv_dirac_conv, hdiff] at htri
    push_cast; linarith

private lemma convolutionPower_mul (μ : Measure E) [SFinite μ] (l m : ℕ) :
    (μ.convolutionPower l).convolutionPower m = μ.convolutionPower (l * m) := by
  induction m with
  | zero => simp
  | succ k ih => rw [Measure.convolutionPower_succ, ih, Nat.mul_succ, Measure.convolutionPower_add]

end ClosedBallHelpers

section ClosedBallAffine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [MeasurableAdd₂ E]

/-- **Closed-ball overlap to global affine `O((1 + ‖x - y‖) / √n)` bound**: if a probability
measure `μ` on a real normed space has uniform positive translation overlap on some closed ball
`Metric.closedBall 0 δ` (`δ > 0`), then there exists `C > 0` such that for all `x, y : E` and
`n ≥ 1`, `tvDist (dirac x ∗ μ^{*n}) (dirac y ∗ μ^{*n}) ≤ C * (1 + ‖x - y‖) / √n`. -/
theorem exists_pos_forall_tvDist_convolutionPower_le_affine_of_closedBall_overlap
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hover : ∃ δ > 0, ∃ η > 0, ∀ a ∈ Metric.closedBall (0 : E) δ,
      η ≤ (μ ⊓ (Measure.dirac a ∗ μ)).real univ) :
    ∃ C > 0, ∀ x y : E, ∀ n ≥ 1,
      tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n) ≤
        C * (1 + ‖x - y‖) / Real.sqrt n := by
  obtain ⟨δ, hδ, η, hη, hbound⟩ := hover
  let C : ℝ := 4 * max 1 (1 / δ) / Real.sqrt η
  have hmax_pos : 0 < max 1 (1 / δ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_pos : 0 < C := div_pos (mul_pos (by norm_num) hmax_pos) (Real.sqrt_pos.2 hη)
  refine ⟨C, hC_pos, fun x y n hn ↦ ?_⟩
  let k : ℕ := Nat.floor (‖x - y‖ / δ) + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_le : (k : ℝ) ≤ 1 + ‖x - y‖ / δ := by
    have hfl : (Nat.floor (‖x - y‖ / δ) : ℝ) ≤ ‖x - y‖ / δ := Nat.floor_le (by positivity)
    dsimp only [k]; push_cast; linarith
  have hk_gt : ‖x - y‖ / δ < (k : ℝ) := by
    dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  let step : E := ((k : ℝ)⁻¹) • (x - y)
  have hstep_mem : step ∈ Metric.closedBall (0 : E) δ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simp only [step, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk_pos)]
    rw [inv_mul_le_iff₀ hk_pos]
    linarith [((div_lt_iff₀ hδ).1 hk_gt).le]
  have hk_step : k • step = x - y := by
    rw [← Nat.cast_smul_eq_nsmul ℝ k step]; simp [step, smul_smul, hk_pos.ne']
  have hstep_tv : tvDist (Measure.dirac step ∗ μ.convolutionPower n) (μ.convolutionPower n) ≤
      4 / Real.sqrt (η * n) :=
    tvDist_dirac_conv_convolutionPower_le_of_mineka_pos_of_le μ step hη (hbound step hstep_mem) hn
  have hk_aff : (k : ℝ) ≤ max 1 (1 / δ) * (1 + ‖x - y‖) := by
    calc (k : ℝ) ≤ 1 * 1 + (1 / δ) * ‖x - y‖ := by
          rw [one_mul, one_div_mul_eq_div]; exact hk_le
      _ ≤ max 1 (1 / δ) * 1 + max 1 (1 / δ) * ‖x - y‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le_one)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max 1 (1 / δ) * (1 + ‖x - y‖) := by ring
  calc tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n)
      = tvDist (Measure.dirac (k • step) ∗ μ.convolutionPower n) (μ.convolutionPower n) := by
        rw [tvDist_dirac_conv_dirac_conv, hk_step]
    _ ≤ (k : ℝ) * tvDist (Measure.dirac step ∗ μ.convolutionPower n) (μ.convolutionPower n) :=
        tvDist_dirac_nsmul_conv_le (μ.convolutionPower n) step k
    _ ≤ (k : ℝ) * (4 / Real.sqrt (η * n)) := mul_le_mul_of_nonneg_left hstep_tv hk_pos.le
    _ ≤ (max 1 (1 / δ) * (1 + ‖x - y‖)) * (4 / Real.sqrt (η * n)) :=
        mul_le_mul_of_nonneg_right hk_aff (by positivity)
    _ = C * (1 + ‖x - y‖) / Real.sqrt n := by
        dsimp only [C]; rw [Real.sqrt_mul hη.le]; ring

/-- **Multi-step closed-ball overlap to global affine `O((1 + ‖x - y‖) / √n)` bound**: if some
positive convolution power `μ.convolutionPower l` (`l ≥ 1`) satisfies uniform closed-ball overlap,
then `μ` itself obeys the global affine `O((1 + ‖x - y‖) / √n)` bound for all `n ≥ 1`. -/
theorem exists_pos_forall_tvDist_convolutionPower_le_affine_of_power_overlap
    (μ : Measure E) [IsProbabilityMeasure μ] {l : ℕ} (hl : 1 ≤ l)
    (hover : ∃ δ > 0, ∃ η > 0, ∀ a ∈ Metric.closedBall (0 : E) δ,
      η ≤ ((μ.convolutionPower l) ⊓ (Measure.dirac a ∗ μ.convolutionPower l)).real univ) :
    ∃ C > 0, ∀ x y : E, ∀ n ≥ 1,
      tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n) ≤
        C * (1 + ‖x - y‖) / Real.sqrt n := by
  obtain ⟨C₀, hC₀, hbound₀⟩ :=
    exists_pos_forall_tvDist_convolutionPower_le_affine_of_closedBall_overlap
      (μ.convolutionPower l) hover
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl
  let C : ℝ := max (C₀ * Real.sqrt (2 * l)) (2 * Real.sqrt l)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos zero_lt_two (Real.sqrt_pos.2 hl_pos)) (le_max_right _ _)
  refine ⟨C, hC_pos, fun x y n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hnl : l ≤ n
  · let m : ℕ := n / l
    have hm : 1 ≤ m := Nat.div_pos hnl hl
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hdiv : n = l * m + n % l := (Nat.div_add_mod n l).symm
    have hsplit (z : E) : Measure.dirac z ∗ μ.convolutionPower n =
        (Measure.dirac z ∗ (μ.convolutionPower l).convolutionPower m) ∗
          μ.convolutionPower (n % l) := by
      conv_lhs => rw [hdiv]
      rw [Measure.convolutionPower_add, ← convolutionPower_mul, Measure.conv_assoc]
    have hstep1 : tvDist (Measure.dirac x ∗ μ.convolutionPower n)
        (Measure.dirac y ∗ μ.convolutionPower n) ≤ C₀ * (1 + ‖x - y‖) / Real.sqrt m := by
      rw [hsplit x, hsplit y]; exact (tvDist_conv_right_le _ _ _).trans (hbound₀ x y m hm)
    have hn_le_2lm : (n : ℝ) ≤ 2 * (l : ℝ) * (m : ℝ) := by
      have hr_lt : n % l < l := Nat.mod_lt n hl
      have hnat : n ≤ 2 * l * m :=
        calc n = l * m + n % l := hdiv
          _ ≤ l * m + l := by omega
          _ = l * (m + 1) := by ring
          _ ≤ l * (2 * m) := Nat.mul_le_mul_left l (by omega)
          _ = 2 * l * m := by ring
      exact_mod_cast hnat
    have hinv_le : 1 / Real.sqrt m ≤ Real.sqrt (2 * l) / Real.sqrt n := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.2 hm_pos) (Real.sqrt_pos.2 hn_pos), one_mul,
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hn_le_2lm
    calc tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n)
        ≤ (C₀ * (1 + ‖x - y‖)) * (1 / Real.sqrt m) := by simpa [div_eq_mul_inv] using hstep1
      _ ≤ (C₀ * (1 + ‖x - y‖)) * (Real.sqrt (2 * l) / Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = (C₀ * Real.sqrt (2 * l)) * (1 + ‖x - y‖) / Real.sqrt n := by ring
      _ ≤ C * (1 + ‖x - y‖) / Real.sqrt n :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.sqrt_nonneg _)
  · have htv_le_two : tvDist (Measure.dirac x ∗ μ.convolutionPower n)
        (Measure.dirac y ∗ μ.convolutionPower n) ≤ 2 := by
      have hid := two_mul_inf_real_univ_add_tvDist
        (μ := Measure.dirac x ∗ μ.convolutionPower n)
        (ν := Measure.dirac y ∗ μ.convolutionPower n)
      have hx1 : (Measure.dirac x ∗ μ.convolutionPower n).real univ = 1 := probReal_univ
      have hy1 : (Measure.dirac y ∗ μ.convolutionPower n).real univ = 1 := probReal_univ
      rw [hx1, hy1] at hid
      linarith [measureReal_nonneg
        (μ := (Measure.dirac x ∗ μ.convolutionPower n) ⊓
          (Measure.dirac y ∗ μ.convolutionPower n)) (s := univ)]
    have hsqrt_le : Real.sqrt n ≤ Real.sqrt l :=
      Real.sqrt_le_sqrt (by exact_mod_cast (le_of_not_ge hnl))
    have h1_le : 1 ≤ 1 + ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    calc tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n)
        ≤ 2 := htv_le_two
      _ = 2 * Real.sqrt n / Real.sqrt n := by
          rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hn_pos).ne']
      _ ≤ (2 * Real.sqrt l) * 1 / Real.sqrt n := by
          rw [mul_one]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)) (Real.sqrt_nonneg _)
      _ ≤ C * (1 + ‖x - y‖) / Real.sqrt n :=
          div_le_div_of_nonneg_right
            (mul_le_mul (le_max_right _ _) h1_le zero_le_one hC_pos.le) (Real.sqrt_nonneg _)

end ClosedBallAffine

/-! ### 5. Lindvall–Rogers zero–two law on `EuclideanSpace ℝ (Fin d)` -/

section LindvallRogersZeroTwo

private lemma isSpreadOutWrt_volume_of_forall_exists_overlap_pos {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (h : ∀ x : EuclideanSpace ℝ (Fin d), ∃ n ≥ 1,
      0 < ((μ.convolutionPower n) ⊓ (Measure.dirac x ∗ μ.convolutionPower n)).real univ) :
    μ.IsSpreadOutWrt volume := by
  by_contra hnot
  rw [Measure.isSpreadOutWrt_iff] at hnot; push Not at hnot
  have hchoose : ∀ n : ℕ, ∃ A : Set (EuclideanSpace ℝ (Fin d)),
      MeasurableSet A ∧ volume A = 0 ∧ (1 ≤ n → (μ.convolutionPower n) Aᶜ = 0) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · obtain ⟨S, hS, hμS, hvolSc⟩ := hnot n hn
      exact ⟨Sᶜ, hS.compl, hvolSc, fun _ ↦ by simpa [compl_compl] using hμS⟩
    · exact ⟨∅, MeasurableSet.empty, measure_empty, fun h1 ↦ (hn h1).elim⟩
  choose A hA_meas hA_vol hA_μ using hchoose
  let B : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : ℕ, A n
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hA_meas
  have hB_vol : volume B = 0 := measure_iUnion_null hA_vol
  have hB_μ (n : ℕ) (hn : 1 ≤ n) : (μ.convolutionPower n) Bᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 (Set.subset_iUnion A n)) (hA_μ n hn)
  have hae_n (n : ℕ) : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (Measure.dirac x ∗ μ.convolutionPower n) B = 0 := by
    have hfun_eq (x : EuclideanSpace ℝ (Fin d)) :
        (Measure.dirac x ∗ μ.convolutionPower n) B =
          ∫⁻ y, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y)
            ∂(μ.convolutionPower n) := by
      rw [Measure.dirac_conv, Measure.map_apply (measurable_const_add x) hB_meas,
        ← lintegral_indicator_one (measurable_const_add x hB_meas)]
      exact lintegral_congr fun y ↦ by by_cases hy : x + y ∈ B <;> simp [hy]
    have hmeas2 : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (p.1 + p.2) :=
      (measurable_one.indicator hB_meas).comp measurable_add
    have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        (Measure.dirac x ∗ μ.convolutionPower n) B := by
      simp_rw [hfun_eq]; exact hmeas2.lintegral_prod_right'
    have hzero : ∫⁻ x, (Measure.dirac x ∗ μ.convolutionPower n) B ∂volume = 0 := by
      simp_rw [hfun_eq]
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      have hinner (y : EuclideanSpace ℝ (Fin d)) :
          ∫⁻ x, B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y) ∂volume = 0 := by
        rw [lintegral_add_right_eq_self
          (fun z ↦ B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) z) y,
          lintegral_indicator_one hB_meas, hB_vol]
      simp [hinner]
    exact (lintegral_eq_zero_iff hmeas).1 hzero
  have hae_all := ae_all_iff.2 hae_n
  have hex : ∃ x : EuclideanSpace ℝ (Fin d),
      ∀ n : ℕ, (Measure.dirac x ∗ μ.convolutionPower n) B = 0 := by
    by_contra hnone; push Not at hnone
    rw [ae_iff] at hae_all
    have huniv : {x : EuclideanSpace ℝ (Fin d) |
        ¬ ∀ n : ℕ, (Measure.dirac x ∗ μ.convolutionPower n) B = 0} = univ :=
      Set.eq_univ_iff_forall.2 fun x ↦ by obtain ⟨n, hn⟩ := hnone x; exact fun hall ↦ hn (hall n)
    rw [huniv] at hae_all
    exact (isOpen_univ.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ⟨0, mem_univ 0⟩).ne' hae_all
  obtain ⟨x, hx⟩ := hex
  obtain ⟨n, hn, hpos⟩ := h x
  let ρ := (μ.convolutionPower n) ⊓ (Measure.dirac x ∗ μ.convolutionPower n)
  have hρ_zero : ρ univ = 0 := by
    rw [← measure_add_measure_compl hB_meas]
    have h1 : ρ B = 0 := nonpos_iff_eq_zero.1
      ((Measure.measure_mono_left inf_le_right B).trans_eq (hx n))
    have h2 : ρ Bᶜ = 0 := nonpos_iff_eq_zero.1
      ((Measure.measure_mono_left inf_le_left Bᶜ).trans_eq (hB_μ n hn))
    simp [h1, h2]
  exact hpos.ne' (by simpa [Measure.real] using congrArg ENNReal.toReal hρ_zero)

/-- **Lindvall–Rogers zero–two law on `EuclideanSpace ℝ (Fin d)`**: for every dimension `d : ℕ`
and every Borel probability measure `μ` on `EuclideanSpace ℝ (Fin d)`, the following five
properties are equivalent:
1. `HasRandomWalkCoupling μ`;
2. `μ.IsSpreadOutWrt volume`;
3. some positive convolution power has uniform positive overlap on a closed ball around `0`;
4. for every shift `x`, some positive convolution power has positive translation overlap along `x`;
5. `μ` obeys a global affine `O((1 + ‖x - y‖) / √n)` total-variation decay bound. -/
theorem hasRandomWalkCoupling_tfae {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] :
    [HasRandomWalkCoupling μ,
      μ.IsSpreadOutWrt volume,
      ∃ l ≥ 1, ∃ δ > 0, ∃ η > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
        η ≤ ((μ.convolutionPower l) ⊓ (Measure.dirac x ∗ μ.convolutionPower l)).real univ,
      ∀ x : EuclideanSpace ℝ (Fin d), ∃ n ≥ 1,
        0 < ((μ.convolutionPower n) ⊓ (Measure.dirac x ∗ μ.convolutionPower n)).real univ,
      ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin d), ∀ n ≥ 1,
        tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n) ≤
          C * (1 + ‖x - y‖) / Real.sqrt n].TFAE := by
  tfae_have 5 → 1 := by
    rintro ⟨C, _, hbound⟩ x
    have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
      (Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b ^ 2, fun _ ht ↦ Real.le_sqrt_of_sq_le ht⟩).comp
        tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x := C * (1 + ‖x‖))).div_atTop hsqrt)
      (Eventually.of_forall fun _ ↦ tvDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simpa [sub_zero, Measure.dirac_zero_conv] using hbound x 0 n hn
  tfae_have 1 → 4 := by
    intro hcoupl x
    obtain ⟨n, hn_ge, htv⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      ((hcoupl x).eventually (Iio_mem_nhds zero_lt_two))).exists
    exact ⟨n, hn_ge, (Measure.inf_dirac_conv_real_univ_pos_iff_tvDist_lt
      (μ.convolutionPower n) x).2 htv⟩
  tfae_have 4 → 2 := isSpreadOutWrt_volume_of_forall_exists_overlap_pos μ
  tfae_have 2 → 3 := by
    rw [Measure.isSpreadOutWrt_iff_exists_absPart_ne_zero]
    rintro ⟨l, hl, habs⟩
    exact ⟨l, hl, exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero
      (μ.convolutionPower l) habs⟩
  tfae_have 3 → 5 := by
    rintro ⟨l, hl, hover⟩
    exact exists_pos_forall_tvDist_convolutionPower_le_affine_of_power_overlap μ hl hover
  tfae_finish

/-- A Borel probability measure on `EuclideanSpace ℝ (Fin d)` satisfies `HasRandomWalkCoupling`
if and only if it is spread-out with respect to Lebesgue measure. -/
theorem hasRandomWalkCoupling_iff_isSpreadOutWrt_volume {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    HasRandomWalkCoupling μ ↔ μ.IsSpreadOutWrt volume :=
  (hasRandomWalkCoupling_tfae μ).out 1 2

/-- A Borel probability measure on `EuclideanSpace ℝ (Fin d)` is spread-out with respect to Lebesgue
measure iff every shift admits some positive convolution power with positive translation overlap. -/
theorem isSpreadOutWrt_volume_iff_forall_exists_overlap_pos {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    μ.IsSpreadOutWrt volume ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∃ n ≥ 1,
        0 < ((μ.convolutionPower n) ⊓ (Measure.dirac x ∗ μ.convolutionPower n)).real univ :=
  (hasRandomWalkCoupling_tfae μ).out 2 4

/-- Every Borel probability measure on `EuclideanSpace ℝ (Fin d)` satisfying
`HasRandomWalkCoupling μ` obeys a global affine `O((1 + ‖x - y‖) / √n)` decay bound. -/
theorem exists_pos_forall_tvDist_convolutionPower_le_affine_of_hasRandomWalkCoupling {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    (h : HasRandomWalkCoupling μ) :
    ∃ C > 0, ∀ x y : EuclideanSpace ℝ (Fin d), ∀ n ≥ 1,
      tvDist (Measure.dirac x ∗ μ.convolutionPower n) (Measure.dirac y ∗ μ.convolutionPower n) ≤
        C * (1 + ‖x - y‖) / Real.sqrt n :=
  ((hasRandomWalkCoupling_tfae μ).out 1 5).1 h

end LindvallRogersZeroTwo

/-! ### 6. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- **Positive witness on `EuclideanSpace ℝ (Fin 1)`**: the normalized uniform probability measure
on the closed unit ball is spread-out with respect to `volume`. -/
theorem isSpreadOutWrt_volume_uniformClosedBall :
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume B)⁻¹ • volume.restrict B
    IsProbabilityMeasure μ ∧ μ.IsSpreadOutWrt volume := by
  intro B μ
  have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 1))) B :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hne_top : (volume : Measure (EuclideanSpace ℝ (Fin 1))) B ≠ ∞ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top.ne
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' hne_top⟩
  have hac : μ ≪ volume := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  exact ⟨hprob, Measure.isSpreadOutWrt_of_not_mutuallySingular fun hsing ↦
    NeZero.ne μ (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular hac hsing)⟩

/-- **Positive coupling witness on `EuclideanSpace ℝ (Fin 1)`**: the normalized uniform probability
measure on the closed unit ball satisfies `HasRandomWalkCoupling`. -/
theorem hasRandomWalkCoupling_uniformClosedBall :
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) := (volume B)⁻¹ • volume.restrict B
    IsProbabilityMeasure μ ∧ HasRandomWalkCoupling μ := by
  intro B μ
  obtain ⟨hprob, hspread⟩ := isSpreadOutWrt_volume_uniformClosedBall
  exact ⟨hprob, (hasRandomWalkCoupling_iff_isSpreadOutWrt_volume μ).2 hspread⟩

/-- **Negative spread-out witness on `EuclideanSpace ℝ (Fin 1)`**: `Measure.dirac 0` is not
spread-out with respect to `volume`. -/
theorem not_isSpreadOutWrt_volume_dirac_zero :
    ¬ (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))).IsSpreadOutWrt volume := by
  rw [Measure.isSpreadOutWrt_iff]
  rintro ⟨n, -, hnsing⟩
  rw [Measure.convolutionPower_dirac_zero] at hnsing
  exact hnsing ⟨{(0 : EuclideanSpace ℝ (Fin 1))}ᶜ, (measurableSet_singleton 0).compl, by simp, by
    simp [measure_singleton]⟩

/-- **Negative coupling witness on `EuclideanSpace ℝ (Fin 1)`**: `Measure.dirac 0` fails
`HasRandomWalkCoupling`. -/
theorem not_hasRandomWalkCoupling_dirac_zero :
    ¬ HasRandomWalkCoupling (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) := by
  rw [hasRandomWalkCoupling_iff_isSpreadOutWrt_volume]
  exact not_isSpreadOutWrt_volume_dirac_zero

/-- Non-vacuity witness: there exists a Borel probability measure on `EuclideanSpace ℝ (Fin 1)`
satisfying `HasRandomWalkCoupling` and `IsSpreadOutWrt volume`. -/
theorem exists_isProbabilityMeasure_hasRandomWalkCoupling :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ μ.IsSpreadOutWrt volume ∧ HasRandomWalkCoupling μ := by
  obtain ⟨hprob, hspread⟩ := isSpreadOutWrt_volume_uniformClosedBall
  exact ⟨_, hprob, hspread, (hasRandomWalkCoupling_iff_isSpreadOutWrt_volume _).2 hspread⟩

/-- Non-tautology witness: there exists a Borel probability measure on `EuclideanSpace ℝ (Fin 1)`
failing both `IsSpreadOutWrt volume` and `HasRandomWalkCoupling`. -/
theorem exists_isProbabilityMeasure_not_hasRandomWalkCoupling :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure μ ∧ ¬ μ.IsSpreadOutWrt volume ∧ ¬ HasRandomWalkCoupling μ :=
  ⟨Measure.dirac 0, inferInstance, not_isSpreadOutWrt_volume_dirac_zero,
    not_hasRandomWalkCoupling_dirac_zero⟩

end Witnesses

end ProbabilityTheory

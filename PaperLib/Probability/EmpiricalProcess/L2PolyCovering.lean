module

public import PaperLib.Probability.EmpiricalProcess.SubgraphCovering
public import Mathlib.Analysis.BoundedVariation

import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Measure-Free Polynomial $L^2(Q)$ Covering Calculus and Weighted Empirical Rescaling

Reusable empirical-process machinery extending
`PaperLib.Probability.EmpiricalProcess.SubgraphCovering`:

1. **Polynomial $L^2(Q)$ covering calculus**: `HasL2PolyCovering`, transferring
   `HasPolynomialTraceGrowth` via Pollard's Lemma II.25 and proving closure under monotonicity in
   the uniform envelope, zero-insertion, negation, scalar multiplication, addition, subtraction,
   bounded pointwise multiplication, bounded singletons, and bounded constant functions.
2. **Jordan decomposition on $[a, \infty)$**: `boundedVariationOn_Ici_sub_monotone` decomposes any
   bounded function of bounded variation on $[a, \infty)$ into the difference of two bounded
   globally nondecreasing functions.
3. **Weighted empirical rescaling**: `weightedEmpiricalMeasure`,
   `isProbabilityMeasure_weightedEmpiricalMeasure`, exact $L^2$ rescaling
   `empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure`, and
   `coveringNumber_toEmpiricalL2_mul_le_of_hasL2PolyCovering`.

## Main declarations

- `ProbabilityTheory.HasL2PolyCovering`,
  `ProbabilityTheory.hasL2PolyCovering_def`,
  `ProbabilityTheory.hasL2PolyCovering_iff`,
  `ProbabilityTheory.HasL2PolyCovering.mono_bound`,
  `ProbabilityTheory.HasL2PolyCovering.insert_zero`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.hasL2PolyCovering`,
  `ProbabilityTheory.hasL2PolyCovering_singleton`,
  `ProbabilityTheory.hasL2PolyCovering_boundedIntervalConsts`,
  `ProbabilityTheory.HasL2PolyCovering.neg`,
  `ProbabilityTheory.HasL2PolyCovering.smul`,
  `ProbabilityTheory.HasL2PolyCovering.add`,
  `ProbabilityTheory.HasL2PolyCovering.sub`,
  `ProbabilityTheory.HasL2PolyCovering.mul`.
- `ProbabilityTheory.boundedVariationOn_Ici_sub_monotone`.
- `ProbabilityTheory.weightedEmpiricalMeasure`,
  `ProbabilityTheory.weightedEmpiricalMeasure_def`,
  `ProbabilityTheory.isProbabilityMeasure_weightedEmpiricalMeasure`,
  `ProbabilityTheory.empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure`,
  `ProbabilityTheory.coveringNumber_toEmpiricalL2_mul_le_of_hasL2PolyCovering`.
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Polynomial $L^2(Q)$ Covering Calculus -/

section PolyCoveringCalculus
variable {α : Type*} [MeasurableSpace α]

/-- Measure-free polynomial $L^2(Q)$ internal covering bound: $\mathcal{F}$ is uniformly
bounded by $B \ge 0$, every $f \in \mathcal{F}$ is measurable, and for every probability measure
$Q$ on $\alpha$ and every $\varepsilon > 0$ (when $\mathcal{F}$ is nonempty), $\mathcal{F}$
admits a finite internal $L^2(Q)$-$\varepsilon$-net of cardinality at most
$K (1 + \varepsilon^{-1})^p$. -/
@[expose] def HasL2PolyCovering (ℱ : Set (α → ℝ)) (B K : ℝ) (p : ℕ) : Prop :=
  0 ≤ B ∧ 1 ≤ K ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ a, |f a| ≤ B) ∧
    ∀ (Q : Measure α) [IsProbabilityMeasure Q] {ε : ℝ}, 0 < ε → ℱ.Nonempty →
      ∃ 𝒢 : Finset (α → ℝ), 𝒢.Nonempty ∧ (∀ g ∈ 𝒢, g ∈ ℱ) ∧
        (𝒢.card : ℝ) ≤ K * (1 + ε⁻¹) ^ p ∧ ∀ f ∈ ℱ, ∃ g ∈ 𝒢, l2Norm Q (f - g) ≤ ε

/-- Definitional expansion of `HasL2PolyCovering`. -/
lemma hasL2PolyCovering_def (ℱ : Set (α → ℝ)) (B K : ℝ) (p : ℕ) :
    HasL2PolyCovering ℱ B K p =
      (0 ≤ B ∧ 1 ≤ K ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ a, |f a| ≤ B) ∧
        ∀ (Q : Measure α) [IsProbabilityMeasure Q] {ε : ℝ}, 0 < ε → ℱ.Nonempty →
          ∃ 𝒢 : Finset (α → ℝ), 𝒢.Nonempty ∧ (∀ g ∈ 𝒢, g ∈ ℱ) ∧
            (𝒢.card : ℝ) ≤ K * (1 + ε⁻¹) ^ p ∧ ∀ f ∈ ℱ, ∃ g ∈ 𝒢, l2Norm Q (f - g) ≤ ε) :=
  rfl

/-- Characterization of `HasL2PolyCovering`. -/
theorem hasL2PolyCovering_iff {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ} :
    HasL2PolyCovering ℱ B K p ↔
      0 ≤ B ∧ 1 ≤ K ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ a, |f a| ≤ B) ∧
        ∀ (Q : Measure α) [IsProbabilityMeasure Q] {ε : ℝ}, 0 < ε → ℱ.Nonempty →
          ∃ 𝒢 : Finset (α → ℝ), 𝒢.Nonempty ∧ (∀ g ∈ 𝒢, g ∈ ℱ) ∧
            (𝒢.card : ℝ) ≤ K * (1 + ε⁻¹) ^ p ∧ ∀ f ∈ ℱ, ∃ g ∈ 𝒢, l2Norm Q (f - g) ≤ ε :=
  Iff.rfl

/-- Increasing the uniform envelope preserves `HasL2PolyCovering`. -/
theorem HasL2PolyCovering.mono_bound {ℱ : Set (α → ℝ)} {B B' K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) (hB : B ≤ B') : HasL2PolyCovering ℱ B' K p :=
  ⟨h.1.trans hB, h.2.1, h.2.2.1, fun f hf a ↦ (h.2.2.2.1 f hf a).trans hB, h.2.2.2.2⟩

/-- Inserting the zero function preserves `HasL2PolyCovering` with covering constant `K + 1`. -/
theorem HasL2PolyCovering.insert_zero {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) : HasL2PolyCovering (insert (0 : α → ℝ) ℱ) B (K + 1) p := by
  classical
  refine ⟨h.1, by linarith [h.2.1], ?_, ?_, fun Q _ ε hε _ ↦ ?_⟩
  · rintro f (rfl | hf) <;> [exact measurable_const; exact h.2.2.1 f hf]
  · rintro f (rfl | hf) a <;> [simp [h.1]; exact h.2.2.2.1 f hf a]
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · refine ⟨{0}, Finset.singleton_nonempty 0, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le (by linarith [h.2.1])
        (one_le_pow₀ (by linarith [inv_pos.mpr hε]))
    · rintro f (rfl | hf) <;> [exact ⟨0, by simp, by simp [hε.le]⟩; exact hf.elim]
  obtain ⟨𝒢, _, hsub, hcard, hcov⟩ := h.2.2.2.2 Q hε hne
  refine ⟨insert 0 𝒢, Finset.insert_nonempty 0 𝒢, fun g hg ↦ ?_, ?_, fun f hf ↦ ?_⟩
  · rcases Finset.mem_insert.mp hg with rfl | hg <;>
      [exact Set.mem_insert 0 ℱ; exact Set.mem_insert_of_mem 0 (hsub g hg)]
  · have hc : ((insert 0 𝒢).card : ℝ) ≤ (𝒢.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le 0 𝒢
    linarith [one_le_pow₀ (by linarith [inv_pos.mpr hε] : (1 : ℝ) ≤ 1 + ε⁻¹) (n := p)]
  · rcases hf with rfl | hf
    · exact ⟨0, Finset.mem_insert_self 0 𝒢, by simp [hε.le]⟩
    · obtain ⟨g, hg, hfg⟩ := hcov f hf; exact ⟨g, Finset.mem_insert_of_mem hg, hfg⟩

/-- Every uniformly bounded measurable class with polynomial subgraph growth satisfies
`HasL2PolyCovering` via Pollard's Lemma II.25. -/
theorem HasPolynomialTraceGrowth.hasL2PolyCovering {ℱ : Set (α → ℝ)} {C : ℝ} {d : ℕ}
    (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) (hm : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) (hC : 1 ≤ C) :
    HasL2PolyCovering ℱ B
      ((max 1 C) ^ (max 1 (2 * d)) * ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2) ^ (2 * d))
      (4 * d) := by
  refine ⟨hB, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_left 1 C))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (one_le_pow₀ (le_max_left 1 (2 * B))))), hm, hbdd, fun Q _ ε hε hℱ ↦ ?_⟩
  obtain ⟨𝒢, hne, hsub, hcard, hcov⟩ :=
    exists_finset_l2Covering_of_hasPolynomialTraceGrowth Q hℱ hm hB hbdd hC htrace hε
  refine ⟨𝒢, hne, hsub, hcard.trans_eq ?_, hcov⟩
  rw [mul_pow, ← pow_mul, mul_assoc]; congr 2; ring

/-- Any measurable bounded singleton $\{f\}$ satisfies `HasL2PolyCovering {f} B 1 0`. -/
theorem hasL2PolyCovering_singleton {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B)
    (hbdd : ∀ a, |f a| ≤ B) : HasL2PolyCovering ({f} : Set (α → ℝ)) B 1 0 := by
  classical
  refine ⟨hB, le_rfl, fun g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hf,
    fun g hg ↦ (Set.mem_singleton_iff.mp hg) ▸ hbdd, fun Q _ ε hε _ ↦
      ⟨{f}, Finset.singleton_nonempty f, fun g hg ↦ Finset.mem_singleton.mp hg, by simp,
        fun g hg ↦ ⟨f, Finset.mem_singleton_self f,
          by rw [Set.mem_singleton_iff.mp hg, sub_self, l2Norm_zero]; exact hε.le⟩⟩⟩

/-- Constant functions taking values in $[-B, B]$ satisfy `HasL2PolyCovering` with
exponent $1$. -/
theorem hasL2PolyCovering_boundedIntervalConsts {B : ℝ} (hB : 0 ≤ B) :
    HasL2PolyCovering {f : α → ℝ | ∃ c ∈ Set.Icc (-B) B, f = fun _ ↦ c} B (max 1 (2 * B)) 1 := by
  classical
  refine ⟨hB, le_max_left 1 (2 * B), by rintro _ ⟨_, _, rfl⟩; exact measurable_const,
    by rintro _ ⟨_, hc, rfl⟩ _; exact abs_le.mpr hc, fun Q _ ε hε _ ↦ ?_⟩
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · refine ⟨{fun _ ↦ 0}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · intro g hg; rw [Finset.mem_singleton.mp hg]; exact ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩
    · simp only [Finset.card_singleton, Nat.cast_one, mul_zero, max_eq_left zero_le_one,
        pow_one, one_mul]; linarith [inv_pos.mpr hε]
    · rintro _ ⟨c, ⟨hc1, hc2⟩, rfl⟩
      have hc0 : c = 0 := le_antisymm hc2 (by linarith); subst hc0
      exact ⟨_, Finset.mem_singleton_self _, by rw [sub_self, l2Norm_zero]; exact hε.le⟩
  let N : ℕ := Nat.floor (B / ε) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let grid : Fin N → α → ℝ := fun k _ ↦ -B + (2 * (k : ℝ) + 1) / (N : ℝ) * B
  refine ⟨Finset.univ.image grid,
    ⟨grid ⟨0, hN_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, ?_, ?_, ?_⟩
  · intro g hg; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hg
    have hk : 2 * (k : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.2
      linarith
    have hnn : 0 ≤ (2 * (k : ℝ) + 1) / (N : ℝ) * B := by positivity
    exact ⟨_, ⟨by linarith, by nlinarith [(div_le_iff₀ hN_rpos).mpr hk]⟩, rfl⟩
  · have hcard : ((Finset.univ.image grid).card : ℝ) ≤ N := by
      exact_mod_cast Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
    have hN_le : (N : ℝ) ≤ B * ε⁻¹ + 1 := by
      have hf := Nat.floor_le (div_nonneg hB hε.le)
      push_cast [N]; rw [← div_eq_mul_inv]; linarith
    refine hcard.trans (hN_le.trans (by
      rw [pow_one]
      nlinarith [le_max_left (1 : ℝ) (2 * B), le_max_right (1 : ℝ) (2 * B), inv_pos.mpr hε]))
  · rintro _ ⟨c, ⟨hc1, hc2⟩, rfl⟩
    let u := (c + B) / (2 * B) * (N : ℝ); let idx : ℕ := min (N - 1) (Nat.floor u)
    have hidx_lt : idx < N :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN_pos zero_lt_one)
    refine ⟨grid ⟨idx, hidx_lt⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    change l2Norm Q (fun _ ↦ c - (-B + (2 * (idx : ℝ) + 1) / (N : ℝ) * B)) ≤ ε
    rw [l2Norm_const]
    have hu_nn : 0 ≤ u := mul_nonneg (div_nonneg (by linarith) (by positivity)) hN_rpos.le
    have hu_le : u ≤ N := by
      nlinarith [(div_le_one (by positivity : (0 : ℝ) < 2 * B)).mpr (by linarith : c + B ≤ 2 * B)]
    have hidx_b : (idx : ℝ) ≤ u ∧ u ≤ (idx : ℝ) + 1 := by
      by_cases htop : Nat.floor u ≤ N - 1
      · rw [show idx = Nat.floor u from min_eq_right htop]
        exact ⟨Nat.floor_le hu_nn, (Nat.lt_floor_add_one _).le⟩
      · have heq : u = N :=
          le_antisymm hu_le ((Nat.cast_le.mpr (by omega)).trans (Nat.floor_le hu_nn))
        have hcs : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (Nat.succ_le_of_lt hN_pos)
        rw [show idx = N - 1 from min_eq_left (not_le.mp htop).le, hcs, heq]
        exact ⟨by linarith, by linarith⟩
    have hdiff : c - (-B + (2 * (idx : ℝ) + 1) / (N : ℝ) * B) =
        (2 * (u - (idx : ℝ)) - 1) * (B / (N : ℝ)) := by
      dsimp [u]; field_simp [hBpos.ne', hN_rpos.ne']; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hBpos hN_rpos)]
    have h1 : |2 * (u - (idx : ℝ)) - 1| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hidx_b.1], by linarith [hidx_b.2]⟩
    have hN_gt : B / ε < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one (B / ε)
    have hBN_le : B / (N : ℝ) ≤ ε :=
      (div_le_iff₀ hN_rpos).mpr (by linarith [(div_lt_iff₀ hε).mp hN_gt])
    exact (by nlinarith [div_pos hBpos hN_rpos] : _ ≤ B / (N : ℝ)).trans hBN_le

/-- Negation closure of `HasL2PolyCovering`. -/
theorem HasL2PolyCovering.neg {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) : HasL2PolyCovering ((-·) '' ℱ) B K p := by
  classical
  refine ⟨h.1, h.2.1, by rintro _ ⟨f, hf, rfl⟩; exact (h.2.2.1 f hf).neg,
    by rintro _ ⟨f, hf, rfl⟩ a; simp [h.2.2.2.1 f hf a], fun Q _ ε hε ⟨_, f₀, hf₀, rfl⟩ ↦ ?_⟩
  obtain ⟨𝒢, h𝒢_ne, h𝒢_sub, h𝒢_card, h𝒢_cov⟩ := h.2.2.2.2 Q hε ⟨f₀, hf₀⟩
  refine ⟨𝒢.image (-·), h𝒢_ne.image _, fun g hg ↦ ?_,
    (Nat.cast_le.mpr Finset.card_image_le).trans h𝒢_card, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg; exact ⟨u, h𝒢_sub u hu, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩; obtain ⟨g, hg, hfg⟩ := h𝒢_cov f hf
    refine ⟨-g, Finset.mem_image_of_mem _ hg, ?_⟩
    rw [show -f - -g = -(f - g) by ext a; simp; ring, l2Norm_neg]; exact hfg

/-- Scalar multiplication closure of `HasL2PolyCovering`. -/
theorem HasL2PolyCovering.smul {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) (c : ℝ) :
    HasL2PolyCovering ((c • ·) '' ℱ) (|c| * B) (K * (max 1 |c|) ^ p) p := by
  classical
  have hB := h.1; have hK := h.2.1
  refine ⟨by positivity, one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (le_max_left 1 |c|)),
    by rintro _ ⟨f, hf, rfl⟩; exact (h.2.2.1 f hf).const_smul c,
    by rintro _ ⟨f, hf, rfl⟩ a; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
       exact mul_le_mul_of_nonneg_left (h.2.2.2.1 f hf a) (abs_nonneg c),
    fun Q _ ε hε hne ↦ ?_⟩
  obtain ⟨_, f₀, hf₀, rfl⟩ := hne
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨{0}, Finset.singleton_nonempty 0, ?_, ?_, ?_⟩
    · intro g hg; rw [Finset.mem_singleton.mp hg]; exact ⟨f₀, hf₀, zero_smul ℝ f₀⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (le_max_left 1 |0|)))
        (one_le_pow₀ (by linarith [inv_pos.mpr hε]))
    · rintro _ ⟨_, _, rfl⟩; exact ⟨0, Finset.mem_singleton_self 0, by simp [hε.le]⟩
  have hcpos : 0 < |c| := abs_pos.mpr hc
  obtain ⟨𝒢, h𝒢_ne, h𝒢_sub, h𝒢_card, h𝒢_cov⟩ := h.2.2.2.2 Q (div_pos hε hcpos) ⟨f₀, hf₀⟩
  refine ⟨𝒢.image (c • ·), h𝒢_ne.image _, fun g hg ↦ ?_, ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hg; exact ⟨u, h𝒢_sub u hu, rfl⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (h𝒢_card.trans ?_)
    rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ p
    rw [show (ε / |c|)⁻¹ = |c| * ε⁻¹ by field_simp [hε.ne', hcpos.ne']]
    nlinarith [le_max_left (1 : ℝ) |c|, le_max_right (1 : ℝ) |c|, inv_pos.mpr hε]
  · rintro _ ⟨f, hf, rfl⟩; obtain ⟨g, hg, hfg⟩ := h𝒢_cov f hf
    refine ⟨c • g, Finset.mem_image_of_mem _ hg, ?_⟩
    rw [← smul_sub, l2Norm_smul]
    exact (mul_le_mul_of_nonneg_left hfg hcpos.le).trans_eq (mul_div_cancel₀ ε hcpos.ne')

private lemma memLp_two_of_bdd (Q : Measure α) [IsProbabilityMeasure Q] {u : α → ℝ}
    (hu : Measurable u) (C : ℝ) (hb : ∀ a, |u a| ≤ C) : MemLp u 2 Q :=
  MemLp.of_bound hu.aestronglyMeasurable C
    (ae_of_all Q fun a ↦ (Real.norm_eq_abs _).trans_le (hb a))

omit [MeasurableSpace α] in
private lemma abs_sub_le_two_mul {f g : α → ℝ} {B : ℝ}
    (hf : ∀ a, |f a| ≤ B) (hg : ∀ a, |g a| ≤ B) (a : α) : |(f - g) a| ≤ 2 * B := by
  rw [Pi.sub_apply]; linarith [abs_sub (f a) (g a), hf a, hg a]

private lemma l2Norm_mul_le_of_bdd (Q : Measure α) [IsProbabilityMeasure Q] {u v : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) {Cu M : ℝ} (hCu : 0 ≤ Cu) (hM : 0 ≤ M)
    (hbu : ∀ a, |u a| ≤ Cu) (hbv : ∀ a, |v a| ≤ M) : l2Norm Q (u * v) ≤ M * l2Norm Q u := by
  have hlp_uv := memLp_two_of_bdd Q (hu.mul hv) (Cu * M) fun a ↦ by
    rw [Pi.mul_apply, abs_mul]; exact mul_le_mul (hbu a) (hbv a) (abs_nonneg _) hCu
  refine (sq_le_sq₀ (l2Norm_nonneg _ _) (mul_nonneg hM (l2Norm_nonneg _ _))).mp ?_
  rw [l2Norm_sq, mul_pow, l2Norm_sq, ← integral_const_mul]
  refine integral_mono hlp_uv.integrable_sq
    ((memLp_two_of_bdd Q hu Cu hbu).integrable_sq.const_mul (M ^ 2)) fun a ↦ ?_
  simp only [Pi.mul_apply, mul_pow]
  have hsq : v a ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbv a) 2
  nlinarith [sq_nonneg (u a)]

/-- Pointwise addition closure of `HasL2PolyCovering`. -/
theorem HasL2PolyCovering.add {ℱ₁ ℱ₂ : Set (α → ℝ)} {B₁ B₂ K₁ K₂ : ℝ} {p₁ p₂ : ℕ}
    (h₁ : HasL2PolyCovering ℱ₁ B₁ K₁ p₁) (h₂ : HasL2PolyCovering ℱ₂ B₂ K₂ p₂) :
    HasL2PolyCovering (ℱ₁ + ℱ₂) (B₁ + B₂) (K₁ * K₂ * 2 ^ (p₁ + p₂)) (p₁ + p₂) := by
  classical
  have hB₁ := h₁.1; have hB₂ := h₂.1; have hK₁ := h₁.2.1; have hK₂ := h₂.2.1
  refine ⟨by positivity, one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK₁ hK₂) (one_le_pow₀ (by norm_num)),
    by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩; exact (h₁.2.2.1 f₁ hf₁).add (h₂.2.2.1 f₂ hf₂),
    by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ a
       exact (abs_add_le _ _).trans (add_le_add (h₁.2.2.2.1 f₁ hf₁ a) (h₂.2.2.2.1 f₂ hf₂ a)),
    fun Q _ ε hε ⟨_, f₁₀, hf₁₀, f₂₀, hf₂₀, rfl⟩ ↦ ?_⟩
  obtain ⟨𝒢₁, hne₁, hsub₁, hcard₁, hcov₁⟩ := h₁.2.2.2.2 Q (half_pos hε) ⟨f₁₀, hf₁₀⟩
  obtain ⟨𝒢₂, hne₂, hsub₂, hcard₂, hcov₂⟩ := h₂.2.2.2.2 Q (half_pos hε) ⟨f₂₀, hf₂₀⟩
  let 𝒢 := (𝒢₁ ×ˢ 𝒢₂).image fun p ↦ p.1 + p.2
  refine ⟨𝒢, (hne₁.product hne₂).image _, fun g hg ↦ ?_, ?_, ?_⟩
  · obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    exact Set.add_mem_add (hsub₁ u₁ (Finset.mem_product.mp hp).1)
      (hsub₂ u₂ (Finset.mem_product.mp hp).2)
  · have hhalf : 1 + (ε / 2)⁻¹ ≤ 2 * (1 + ε⁻¹) := by
      rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by field_simp [hε.ne']]; linarith
    calc (𝒢.card : ℝ) ≤ (𝒢₁.card : ℝ) * (𝒢₂.card : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_product _ _)
      _ ≤ (K₁ * (1 + (ε / 2)⁻¹) ^ p₁) * (K₂ * (1 + (ε / 2)⁻¹) ^ p₂) :=
          mul_le_mul hcard₁ hcard₂ (Nat.cast_nonneg _) (by positivity)
      _ ≤ (K₁ * (2 * (1 + ε⁻¹)) ^ p₁) * (K₂ * (2 * (1 + ε⁻¹)) ^ p₂) := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf p₁) (by linarith))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf p₂) (by linarith))
          (by positivity) (by positivity)
      _ = (K₁ * K₂ * 2 ^ (p₁ + p₂)) * (1 + ε⁻¹) ^ (p₁ + p₂) := by
          rw [mul_pow, mul_pow, pow_add, pow_add]; ring
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    obtain ⟨g₁, hg₁, hd₁⟩ := hcov₁ f₁ hf₁; obtain ⟨g₂, hg₂, hd₂⟩ := hcov₂ f₂ hf₂
    refine ⟨g₁ + g₂, Finset.mem_image.mpr ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, rfl⟩, ?_⟩
    have hlp₁ := memLp_two_of_bdd Q ((h₁.2.2.1 f₁ hf₁).sub (h₁.2.2.1 g₁ (hsub₁ g₁ hg₁)))
      (2 * B₁) (abs_sub_le_two_mul (h₁.2.2.2.1 f₁ hf₁) (h₁.2.2.2.1 g₁ (hsub₁ g₁ hg₁)))
    have hlp₂ := memLp_two_of_bdd Q ((h₂.2.2.1 f₂ hf₂).sub (h₂.2.2.1 g₂ (hsub₂ g₂ hg₂)))
      (2 * B₂) (abs_sub_le_two_mul (h₂.2.2.2.1 f₂ hf₂) (h₂.2.2.2.1 g₂ (hsub₂ g₂ hg₂)))
    rw [show (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by ext a; simp; ring]
    exact (l2Norm_add_le hlp₁ hlp₂).trans (by linarith)

/-- Pointwise subtraction closure of `HasL2PolyCovering`. -/
theorem HasL2PolyCovering.sub {ℱ₁ ℱ₂ : Set (α → ℝ)} {B₁ B₂ K₁ K₂ : ℝ} {p₁ p₂ : ℕ}
    (h₁ : HasL2PolyCovering ℱ₁ B₁ K₁ p₁) (h₂ : HasL2PolyCovering ℱ₂ B₂ K₂ p₂) :
    HasL2PolyCovering (ℱ₁ - ℱ₂) (B₁ + B₂) (K₁ * K₂ * 2 ^ (p₁ + p₂)) (p₁ + p₂) := by
  have heq : ℱ₁ - ℱ₂ = ℱ₁ + (-·) '' ℱ₂ := by
    ext f; simp only [Set.mem_sub, Set.mem_add, Set.mem_image]; constructor
    · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩; exact ⟨f₁, hf₁, -f₂, ⟨f₂, hf₂, rfl⟩, sub_eq_add_neg _ _⟩
    · rintro ⟨f₁, hf₁, _, ⟨f₂, hf₂, rfl⟩, rfl⟩
      exact ⟨f₁, hf₁, f₂, hf₂, (sub_eq_add_neg _ _).symm⟩
  exact heq ▸ h₁.add h₂.neg

/-- Pointwise multiplication closure of uniformly bounded `HasL2PolyCovering` classes. -/
theorem HasL2PolyCovering.mul {ℱ₁ ℱ₂ : Set (α → ℝ)} {B₁ B₂ K₁ K₂ : ℝ} {p₁ p₂ : ℕ}
    (h₁ : HasL2PolyCovering ℱ₁ B₁ K₁ p₁) (h₂ : HasL2PolyCovering ℱ₂ B₂ K₂ p₂) :
    HasL2PolyCovering (Set.image2 (· * ·) ℱ₁ ℱ₂) (B₁ * B₂)
      (K₁ * K₂ * (2 * max 1 B₂) ^ p₁ * (2 * max 1 B₁) ^ p₂) (p₁ + p₂) := by
  classical
  have hB₁ := h₁.1; have hB₂ := h₂.1; have hK₁ := h₁.2.1; have hK₂ := h₂.2.1
  let M₁ := max 1 B₁; let M₂ := max 1 B₂
  have hM₁ : 1 ≤ M₁ := le_max_left 1 B₁; have hM₂ : 1 ≤ M₂ := le_max_left 1 B₂
  have hM₁_pos : 0 < M₁ := zero_lt_one.trans_le hM₁
  have hM₂_pos : 0 < M₂ := zero_lt_one.trans_le hM₂
  refine ⟨by positivity, one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hK₁ hK₂) (one_le_pow₀ (by linarith)))
    (one_le_pow₀ (by linarith)),
    by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩; exact (h₁.2.2.1 f₁ hf₁).mul (h₂.2.2.1 f₂ hf₂),
    by rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩ a; simp only [Pi.mul_apply, abs_mul]
       exact mul_le_mul (h₁.2.2.2.1 f₁ hf₁ a) (h₂.2.2.2.1 f₂ hf₂ a) (abs_nonneg _) hB₁,
    fun Q _ ε hε ⟨_, f₁₀, hf₁₀, f₂₀, hf₂₀, rfl⟩ ↦ ?_⟩
  let ε₁ := ε / (2 * M₂); let ε₂ := ε / (2 * M₁)
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hε (by positivity)
  obtain ⟨𝒢₁, hne₁, hsub₁, hcard₁, hcov₁⟩ := h₁.2.2.2.2 Q hε₁ ⟨f₁₀, hf₁₀⟩
  obtain ⟨𝒢₂, hne₂, hsub₂, hcard₂, hcov₂⟩ := h₂.2.2.2.2 Q hε₂ ⟨f₂₀, hf₂₀⟩
  let 𝒢 := (𝒢₁ ×ˢ 𝒢₂).image fun p ↦ p.1 * p.2
  refine ⟨𝒢, (hne₁.product hne₂).image _, fun g hg ↦ ?_, ?_, ?_⟩
  · obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨u₁, hsub₁ u₁ (Finset.mem_product.mp hp).1,
      u₂, hsub₂ u₂ (Finset.mem_product.mp hp).2, rfl⟩
  · have hb₁ : 1 + ε₁⁻¹ ≤ (2 * M₂) * (1 + ε⁻¹) := by
      rw [show ε₁⁻¹ = 2 * M₂ * ε⁻¹ by dsimp [ε₁]; field_simp [hε.ne', hM₂_pos.ne']]; nlinarith
    have hb₂ : 1 + ε₂⁻¹ ≤ (2 * M₁) * (1 + ε⁻¹) := by
      rw [show ε₂⁻¹ = 2 * M₁ * ε⁻¹ by dsimp [ε₂]; field_simp [hε.ne', hM₁_pos.ne']]; nlinarith
    calc (𝒢.card : ℝ) ≤ (𝒢₁.card : ℝ) * (𝒢₂.card : ℝ) := by
          exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_product _ _)
      _ ≤ (K₁ * (1 + ε₁⁻¹) ^ p₁) * (K₂ * (1 + ε₂⁻¹) ^ p₂) :=
          mul_le_mul hcard₁ hcard₂ (Nat.cast_nonneg _) (by positivity)
      _ ≤ (K₁ * ((2 * M₂) * (1 + ε⁻¹)) ^ p₁) * (K₂ * ((2 * M₁) * (1 + ε⁻¹)) ^ p₂) := mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₁ p₁) (by linarith))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb₂ p₂) (by linarith))
          (by positivity) (by positivity)
      _ = (K₁ * K₂ * (2 * M₂) ^ p₁ * (2 * M₁) ^ p₂) * (1 + ε⁻¹) ^ (p₁ + p₂) := by
          rw [mul_pow (2 * M₂), mul_pow (2 * M₁), pow_add]; ring
  · rintro _ ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    obtain ⟨g₁, hg₁, hd₁⟩ := hcov₁ f₁ hf₁; obtain ⟨g₂, hg₂, hd₂⟩ := hcov₂ f₂ hf₂
    refine ⟨g₁ * g₂, Finset.mem_image.mpr ⟨(g₁, g₂), Finset.mem_product.mpr ⟨hg₁, hg₂⟩, rfl⟩, ?_⟩
    have hm_f₁ := h₁.2.2.1 f₁ hf₁; have hm_g₁ := h₁.2.2.1 g₁ (hsub₁ g₁ hg₁)
    have hm_f₂ := h₂.2.2.1 f₂ hf₂; have hm_g₂ := h₂.2.2.1 g₂ (hsub₂ g₂ hg₂)
    have hb_d₁ := abs_sub_le_two_mul (h₁.2.2.2.1 f₁ hf₁) (h₁.2.2.2.1 g₁ (hsub₁ g₁ hg₁))
    have hb_d₂ := abs_sub_le_two_mul (h₂.2.2.2.1 f₂ hf₂) (h₂.2.2.2.1 g₂ (hsub₂ g₂ hg₂))
    have hnorm₁ := l2Norm_mul_le_of_bdd Q (hm_f₁.sub hm_g₁) hm_f₂ (by positivity) hM₂_pos.le hb_d₁
      fun a ↦ (h₂.2.2.2.1 f₂ hf₂ a).trans (le_max_right 1 B₂)
    have hnorm₂ : l2Norm Q (g₁ * (f₂ - g₂)) ≤ M₁ * l2Norm Q (f₂ - g₂) := by
      rw [mul_comm g₁]
      exact l2Norm_mul_le_of_bdd Q (hm_f₂.sub hm_g₂) hm_g₁ (by positivity) hM₁_pos.le hb_d₂
        fun a ↦ (h₁.2.2.2.1 g₁ (hsub₁ g₁ hg₁) a).trans (le_max_right 1 B₁)
    rw [show f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) by ext a; simp; ring]
    exact (l2Norm_add_le
      (memLp_two_of_bdd Q ((hm_f₁.sub hm_g₁).mul hm_f₂) (2 * B₁ * B₂) fun a ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (hb_d₁ a) (h₂.2.2.2.1 f₂ hf₂ a) (abs_nonneg _) (by positivity))
      (memLp_two_of_bdd Q (hm_g₁.mul (hm_f₂.sub hm_g₂)) (B₁ * (2 * B₂)) fun a ↦ by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (h₁.2.2.2.1 g₁ (hsub₁ g₁ hg₁) a) (hb_d₂ a) (abs_nonneg _) hB₁)).trans
      ((add_le_add hnorm₁ hnorm₂).trans ((add_le_add (mul_le_mul_of_nonneg_left hd₁ hM₂_pos.le)
        (mul_le_mul_of_nonneg_left hd₂ hM₁_pos.le)).trans_eq (by
          dsimp [ε₁, ε₂]; field_simp [hM₁_pos.ne', hM₂_pos.ne']; ring)))

end PolyCoveringCalculus

/-! ### 2. Jordan Decomposition on Half-Lines -/

section JordanHalfLine

/-- **Jordan decomposition on $[a, \infty)$**: any function $u : \mathbb{R} \to \mathbb{R}$
bounded by $M$ on $[a, \infty)$ with `BoundedVariationOn u (Set.Ici a)` decomposes globally as
$u_1 - u_2$ on $[a, \infty)$ for bounded global `Monotone` functions
$u_1, u_2 : \mathbb{R} \to \mathbb{R}$. -/
theorem boundedVariationOn_Ici_sub_monotone {a M : ℝ} {u : ℝ → ℝ}
    (hbv : BoundedVariationOn u (Set.Ici a)) (hbdd : ∀ t ≥ a, |u t| ≤ M) :
    ∃ (u₁ u₂ : ℝ → ℝ) (B : ℝ), 0 ≤ B ∧ Monotone u₁ ∧ Monotone u₂ ∧
      (∀ t, |u₁ t| ≤ B) ∧ (∀ t, |u₂ t| ≤ B) ∧ ∀ t ≥ a, u t = u₁ t - u₂ t := by
  have hM : 0 ≤ M := (abs_nonneg (u a)).trans (hbdd a le_rfl)
  let V : ℝ := (eVariationOn u (Set.Ici a)).toReal; have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hloc := hbv.locallyBoundedVariationOn
  have ha_mem : a ∈ Set.Ici a := Set.mem_Ici.mpr le_rfl
  let p : ℝ → ℝ := fun t ↦
    if a ≤ t then (variationOnFromTo u (Set.Ici a) a t + u t) / 2 else u a / 2
  let q : ℝ → ℝ := fun t ↦
    if a ≤ t then (variationOnFromTo u (Set.Ici a) a t - u t) / 2 else -u a / 2
  have hp_mono : Monotone p := fun x y hxy ↦ by
    by_cases hx : a ≤ x
    · simp only [p, hx, hx.trans hxy, ↓reduceIte]; exact div_le_div_of_nonneg_right
        (variationOnFromTo.add_self_monotoneOn hloc ha_mem hx (hx.trans hxy) hxy) zero_le_two
    · by_cases hy : a ≤ y
      · have hle := div_le_div_of_nonneg_right
          (variationOnFromTo.add_self_monotoneOn hloc ha_mem ha_mem hy hy) zero_le_two
        simp only [Pi.add_apply, variationOnFromTo.self, zero_add] at hle
        simp only [p, hx, hy, ↓reduceIte]; exact hle
      · simp [p, hx, hy]
  have hq_mono : Monotone q := fun x y hxy ↦ by
    by_cases hx : a ≤ x
    · simp only [q, hx, hx.trans hxy, ↓reduceIte]; exact div_le_div_of_nonneg_right
        (variationOnFromTo.sub_self_monotoneOn hloc ha_mem hx (hx.trans hxy) hxy) zero_le_two
    · by_cases hy : a ≤ y
      · have hle := div_le_div_of_nonneg_right
          (variationOnFromTo.sub_self_monotoneOn hloc ha_mem ha_mem hy hy) zero_le_two
        simp only [Pi.sub_apply, variationOnFromTo.self, zero_sub] at hle
        simp only [q, hx, hy, ↓reduceIte]; linarith
      · simp [q, hx, hy]
  refine ⟨p, q, (V + M) / 2, by positivity, hp_mono, hq_mono, fun t ↦ ?_, fun t ↦ ?_,
    fun t ht ↦ by simp [p, q, ht]; ring⟩
  · by_cases ht : a ≤ t <;> simp only [p, ht, ↓reduceIte]
    · have hv := abs_le.mp (variationOnFromTo.abs_le_eVariationOn hbv (a := a) (b := t))
      have hu := abs_le.mp (hbdd t ht); exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hua := abs_le.mp (hbdd a le_rfl); exact abs_le.mpr ⟨by linarith, by linarith⟩
  · by_cases ht : a ≤ t <;> simp only [q, ht, ↓reduceIte]
    · have hv := abs_le.mp (variationOnFromTo.abs_le_eVariationOn hbv (a := a) (b := t))
      have hu := abs_le.mp (hbdd t ht); exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hua := abs_le.mp (hbdd a le_rfl); exact abs_le.mpr ⟨by linarith, by linarith⟩

end JordanHalfLine

/-! ### 3. Weighted Empirical Measure and Weighted $L^2$ Covering -/

section WeightedEmpiricalMeasure
variable {α κ : Type*} [MeasurableSpace α] [Fintype κ] [Nonempty κ]

/-- Empirical probability measure on $\alpha$ weighted by squared sample values $w(x_i)^2$,
falling back to the uniform empirical measure when $\sum_i w(x_i)^2 = 0$. -/
@[expose] def weightedEmpiricalMeasure (w : α → ℝ) (x : κ → α) : Measure α :=
  let S : ℝ := ∑ i : κ, w (x i) ^ 2
  if S = 0 then (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  else ∑ i : κ, ENNReal.ofReal (w (x i) ^ 2 / S) • Measure.dirac (x i)

/-- Definitional expansion of `weightedEmpiricalMeasure`. -/
lemma weightedEmpiricalMeasure_def (w : α → ℝ) (x : κ → α) :
    weightedEmpiricalMeasure w x =
      let S : ℝ := ∑ i : κ, w (x i) ^ 2
      if S = 0 then (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
      else ∑ i : κ, ENNReal.ofReal (w (x i) ^ 2 / S) • Measure.dirac (x i) :=
  rfl

private lemma integral_sum_smul_dirac {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (x : ι → α) {φ : α → ℝ} (hφ : StronglyMeasurable φ) :
    ∫ a, φ a ∂(∑ i ∈ s, ENNReal.ofReal (c i) • Measure.dirac (x i)) =
      ∑ i ∈ s, c i * φ (x i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_smul_measure, integral_dirac' φ (x i) hφ, smul_eq_mul,
      ENNReal.toReal_ofReal (hc i hi)]
  · intro i _; exact (integrable_dirac' hφ (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- `weightedEmpiricalMeasure w x` is always a probability measure (without needing
`MeasurableSingletonClass α`). -/
instance isProbabilityMeasure_weightedEmpiricalMeasure (w : α → ℝ) (x : κ → α) :
    IsProbabilityMeasure (weightedEmpiricalMeasure w x) := by
  classical
  dsimp [weightedEmpiricalMeasure]; split_ifs with hS
  · infer_instance
  · have hS_pos : 0 < ∑ i : κ, w (x i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
    refine ⟨?_⟩
    have hsum_univ : ∀ s : Finset κ,
        (∑ i ∈ s, ENNReal.ofReal (w (x i) ^ 2 / ∑ j : κ, w (x j) ^ 2) •
          Measure.dirac (x i)) Set.univ =
        ∑ i ∈ s, ENNReal.ofReal (w (x i) ^ 2 / ∑ j : κ, w (x j) ^ 2) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha iht =>
        rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, smul_apply,
          Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
          Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_insert ha, iht]
    rw [hsum_univ Finset.univ,
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (sq_nonneg _) hS_pos.le)]
    simp only [← Finset.sum_div, div_self hS_pos.ne', ENNReal.ofReal_one]

/-- Exact $L^2$ rescaling identity: for measurable $f, g$, the empirical $L^2$ distance between
$w \cdot f$ and $w \cdot g$ equals $\sqrt{\hat{P}_x(w^2)}$ times the $L^2$ norm of $f - g$ under
`weightedEmpiricalMeasure w x`. -/
theorem empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure (w : α → ℝ) (x : κ → α)
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    empiricalL2Dist x (w * f) (w * g) =
      √(empiricalExpectation x (fun a ↦ w a ^ 2)) *
        l2Norm (weightedEmpiricalMeasure w x) (f - g) := by
  rw [empiricalL2Dist_def, l2Norm_def,
    ← Real.sqrt_mul (by rw [empiricalExpectation_def]; positivity)]
  congr 1; dsimp [weightedEmpiricalMeasure]; split_ifs with hS
  · have hw0 : ∀ i : κ, w (x i) = 0 := fun i ↦ sq_eq_zero_iff.mp (le_antisymm
      ((Finset.single_le_sum (f := fun j : κ ↦ w (x j) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i)).trans_eq hS) (sq_nonneg _))
    rw [show empiricalExpectation x (fun a ↦ w a ^ 2) = 0 by
      rw [empiricalExpectation_def]; simp [hS], zero_mul, empiricalExpectation_def]
    simp [hw0]
  · have hS_pos : 0 < ∑ i : κ, w (x i) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS)
    rw [integral_sum_smul_dirac Finset.univ _ (fun i _ ↦ div_nonneg (sq_nonneg _) hS_pos.le) x
      (φ := fun a ↦ (f a - g a) ^ 2) ((hf.sub hg).pow_const 2).stronglyMeasurable,
      empiricalExpectation_def, empiricalExpectation_def, mul_assoc]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hS_pos.ne']

private lemma coveringNumber_toEmpiricalL2_mul_exists_le {ℱ : Set (α → ℝ)} {B K : ℝ} {p : ℕ}
    (h : HasL2PolyCovering ℱ B K p) (w : α → ℝ) (x : κ → α) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ)) ≤ m ∧
      (m : ℝ) ≤ K * (1 + √(empiricalExpectation x (fun a ↦ w a ^ 2)) / ε) ^ p := by
  classical
  have hK := (hasL2PolyCovering_iff.mp h).2.1; have hm := (hasL2PolyCovering_iff.mp h).2.2.1
  let W : ℝ := √(empiricalExpectation x (fun a ↦ w a ^ 2))
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · refine ⟨0, by simp, ?_⟩; rw [Nat.cast_zero]
    exact mul_nonneg (zero_le_one.trans hK)
      (pow_nonneg (add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) hε.le)) p)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (empiricalExpectation x (fun a ↦ w a ^ 2))) with
      hW0 | hW_pos
  · obtain ⟨f₀, hf₀⟩ := hℱ
    have hG_cov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ))
        {toEmpiricalL2 x (w * f₀)} := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      refine ⟨toEmpiricalL2 x (w * f₀), Set.mem_singleton _, ?_⟩
      change edist (toEmpiricalL2 x (w * f)) (toEmpiricalL2 x (w * f₀)) ≤ Real.toNNReal ε
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change empiricalL2Dist x (w * f) (w * f₀) ≤ ε
      rw [empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure w x (hm f hf) (hm f₀ hf₀),
        ← hW0, zero_mul]
      exact hε.le
    have hcov1 :
        Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ)) ≤ 1 := by
      simpa using (hG_cov.coveringNumber_le_encard fun u hu ↦ (Set.mem_singleton_iff.mp hu) ▸
        ⟨w * f₀, ⟨f₀, hf₀, rfl⟩, rfl⟩).trans_eq (Set.encard_singleton _)
    refine ⟨1, hcov1, ?_⟩; rw [Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hK
      (one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (Real.sqrt_nonneg _) hε.le)))
  · obtain ⟨𝒢, _, hsub, hcard, hcov⟩ :=
      (hasL2PolyCovering_iff.mp h).2.2.2.2 (weightedEmpiricalMeasure w x) (div_pos hε hW_pos) hℱ
    let G : Set (EmpiricalL2 x) := toEmpiricalL2 x '' ((w * ·) '' (𝒢 : Set (α → ℝ)))
    have hG_cov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ((w * ·) '' ℱ)) G := by
      rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      obtain ⟨g, hg, hfg⟩ := hcov f hf
      refine ⟨toEmpiricalL2 x (w * g), ⟨w * g, ⟨g, hg, rfl⟩, rfl⟩, ?_⟩
      change edist (toEmpiricalL2 x (w * f)) (toEmpiricalL2 x (w * g)) ≤ Real.toNNReal ε
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
      refine ENNReal.ofReal_le_ofReal ?_
      change empiricalL2Dist x (w * f) (w * g) ≤ ε
      rw [empiricalL2Dist_mul_eq_mul_l2Norm_weightedEmpiricalMeasure w x
        (hm f hf) (hm g (hsub g hg))]
      exact (mul_le_mul_of_nonneg_left hfg hW_pos.le).trans_eq (mul_div_cancel₀ ε hW_pos.ne')
    exact ⟨𝒢.card, (hG_cov.coveringNumber_le_encard (Set.image_mono (Set.image_mono hsub))).trans
      (((Set.encard_image_le _ _).trans (Set.encard_image_le _ _)).trans_eq
        (Set.encard_coe_eq_coe_finsetCard 𝒢)),
      hcard.trans_eq (by rw [show (ε / W)⁻¹ = W / ε by field_simp [hε.ne', hW_pos.ne']])⟩

/-- **Weighted $L^2$ covering bound**: if $\mathcal{F}$ satisfies `HasL2PolyCovering ℱ B K p`,
then for any weight $w : \alpha \to \mathbb{R}$ and sample $x : \kappa \to \alpha$, the empirical
$L^2$ covering number of $\{w \cdot f : f \in \mathcal{F}\}$ at scale $\varepsilon > 0$ is
bounded by $K \bigl(1 + \sqrt{\hat{P}_x(w^2)} / \varepsilon\bigr)^p$. -/
theorem coveringNumber_toEmpiricalL2_mul_le_of_hasL2PolyCovering {ℱ : Set (α → ℝ)} {B K : ℝ}
    {p : ℕ} (h : HasL2PolyCovering ℱ B K p) (w : α → ℝ) (x : κ → α) {ε : ℝ} (hε : 0 < ε) :
    ((Metric.coveringNumber (Real.toNNReal ε)
      (toEmpiricalL2 x '' ((w * ·) '' ℱ))).toNat : ℝ) ≤
      K * (1 + √(empiricalExpectation x (fun a ↦ w a ^ 2)) / ε) ^ p := by
  obtain ⟨m, hm1, hm2⟩ := coveringNumber_toEmpiricalL2_mul_exists_le h w x hε
  exact (Nat.cast_le.mpr (ENat.toNat_le_of_le_natCast hm1)).trans hm2

end WeightedEmpiricalMeasure

end ProbabilityTheory

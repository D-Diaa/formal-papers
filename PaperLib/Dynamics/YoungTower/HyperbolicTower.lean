module

public import PaperLib.Dynamics.YoungTower.GibbsMarkov
public import PaperLib.Dynamics.YoungTower.LocalLDP
public import Mathlib.Dynamics.BirkhoffSum.Basic

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hyperbolic Young Towers, Semiconjugacy, Return-Time Tails, and Leaf Synchronization

Foundations under standard Lean axioms for hyperbolic Young towers over full-branch Gibbs–Markov
quotient maps: the `IsHyperbolicYoungTower` predicate, tower projection and modeled invariant
measure, quotient roof and quotient tower factor, semiconjugacy and Birkhoff-sum identities, exact
and polynomial return-time tail equivalences, full-measure lift from base to tower, base-projection
measure lower bound, and orbit synchronization along stable and unstable leaves.

## Main declarations

- Hyperbolic Young tower carrier & derived maps: `Dynamics.towerProj`,
  `Dynamics.towerModeledMeasure`, `Dynamics.IsHyperbolicYoungTower`,
  `Dynamics.IsHyperbolicYoungTower.quotRoof`, `Dynamics.IsHyperbolicYoungTower.quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.towerMap`, `Dynamics.IsHyperbolicYoungTower.quotTowerMap`.
- Semiconjugacy, quotient factor, and measure preservation:
  `Dynamics.measurable_towerProj`, `Dynamics.IsHyperbolicYoungTower.semiconj_towerProj`,
  `Dynamics.IsHyperbolicYoungTower.isProbabilityMeasure_towerMeasure`,
  `Dynamics.IsHyperbolicYoungTower.measurePreserving_towerMap`,
  `Dynamics.IsHyperbolicYoungTower.isProbabilityMeasure_towerModeledMeasure`,
  `Dynamics.IsHyperbolicYoungTower.measurePreserving_towerProj`,
  `Dynamics.IsHyperbolicYoungTower.measurePreserving_modeled_T`,
  `Dynamics.IsHyperbolicYoungTower.measurable_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.semiconj_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.surjective_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.measurePreserving_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.isProbabilityMeasure_quotTowerMeasure`,
  `Dynamics.IsHyperbolicYoungTower.measurePreserving_quotTowerMap`,
  `Dynamics.IsHyperbolicYoungTower.birkhoffSum_towerProj_eq`.
- Return-time tails, full-measure lift, and base-projection lower bound:
  `Dynamics.measure_tower_roof_gt_eq`, `Dynamics.measureReal_tower_roof_gt_eq`,
  `Dynamics.base_tail_le_of_tower_tail`, `Dynamics.base_poly_tail_of_tower_poly_tail`,
  `Dynamics.tower_poly_tail_of_base_poly_tail`,
  `Dynamics.IsHyperbolicYoungTower.quotTower_tail_eq_tower_tail`,
  `Dynamics.ae_tower_of_ae_base`, `Dynamics.baseProj_measureReal_image_ge`.
- Orbit synchronization along stable and unstable leaves:
  `Dynamics.IsHyperbolicYoungTower.returnCount_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.level_map_iterate_quotTowerProj`,
  `Dynamics.IsHyperbolicYoungTower.stable_returnCount_eq`,
  `Dynamics.IsHyperbolicYoungTower.stable_level_eq`,
  `Dynamics.IsHyperbolicYoungTower.dist_towerProj_map_iterate_stable_le`,
  `Dynamics.IsHyperbolicYoungTower.roof_iterate_eq_of_le_separationTime`,
  `Dynamics.IsHyperbolicYoungTower.dist_towerProj_map_iterate_unstable_le`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal

open PaperLib.Dynamics

namespace Dynamics

/-! ### Tower Projection and Modeled Measure -/

section TowerProj

variable {M : Type*}

/-- Canonical tower projection `π : YoungTower R → M`, sending `(x, ℓ)` to `T^[ℓ] x`. -/
def towerProj (T : M → M) {Λ : Set M} {R : Λ → ℕ} (p : YoungTower R) : M :=
  T^[p.level] (p.baseProj : M)

lemma towerProj_def (T : M → M) {Λ : Set M} {R : Λ → ℕ} (p : YoungTower R) :
    towerProj T p = T^[p.level] (p.baseProj : M) := rfl

@[simp] lemma towerProj_mk (T : M → M) {Λ : Set M} {R : Λ → ℕ} (x : Λ) (ℓ : ℕ) (hℓ : ℓ < R x) :
    towerProj T (⟨x, ℓ, hℓ⟩ : YoungTower R) = T^[ℓ] (x : M) := rfl

@[simp] lemma towerProj_baseIncl (T : M → M) {Λ : Set M} {R : Λ → ℕ} (hR : ∀ x, 1 ≤ R x) (x : Λ) :
    towerProj T (YoungTower.baseIncl hR x) = (x : M) := rfl

/-- Borel measurability of `towerProj T` whenever `T` is measurable. -/
@[fun_prop] theorem measurable_towerProj [MeasurableSpace M] {T : M → M} (hT : Measurable T)
    {Λ : Set M} {R : Λ → ℕ} : Measurable (towerProj T (R := R)) := by
  intro U hU
  have hpre : towerProj T (R := R) ⁻¹' U =
      ⋃ k : ℕ, { p : YoungTower R | p.level = k } ∩
        ((fun p : YoungTower R ↦ (p.baseProj : M)) ⁻¹' (T^[k] ⁻¹' U)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      towerProj_def]
    exact ⟨fun hp ↦ ⟨p.level, rfl, hp⟩, fun ⟨k, hk, hp⟩ ↦ hk ▸ hp⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (YoungTower.measurable_level (measurableSet_singleton k)).inter
      ((measurable_subtype_coe.comp YoungTower.measurable_baseProj) ((hT.iterate k) hU))

/-- Modeled invariant measure `μ = (towerProj T)_* (YoungTower.measure ν R)` on `M`. -/
noncomputable def towerModeledMeasure [MeasurableSpace M] (T : M → M) {Λ : Set M} {R : Λ → ℕ}
    (ν : Measure Λ) : Measure M :=
  (YoungTower.measure ν R).map (towerProj T)

lemma towerModeledMeasure_def [MeasurableSpace M] (T : M → M) {Λ : Set M} {R : Λ → ℕ}
    (ν : Measure Λ) :
    towerModeledMeasure T (R := R) ν = (YoungTower.measure ν R).map (towerProj T) := rfl

end TowerProj

/-! ### Return-Time Tail Equivalences, Full-Measure Lift, and Base-Projection Bound -/

section TowerTails

variable {X : Type*} [MeasurableSpace X]

private lemma lintegral_roof_eq_ofReal {ν : Measure X} {R : X → ℕ}
    (hInt : Integrable (fun x ↦ (R x : ℝ)) ν) :
    ∫⁻ x, (R x : ℝ≥0∞) ∂ν = ENNReal.ofReal (∫ x, (R x : ℝ) ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  simp [ENNReal.ofReal_natCast]

private lemma integral_roof_pos {ν : Measure X} [IsProbabilityMeasure ν] {R : X → ℕ}
    (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) ν) :
    0 < ∫ x, (R x : ℝ) ∂ν :=
  lt_of_lt_of_le zero_lt_one <| (by simp : (1 : ℝ) = ∫ _x, (1 : ℝ) ∂ν).trans_le
    (integral_mono (integrable_const 1) hInt fun x ↦ by exact_mod_cast hR x)

private lemma setLIntegral_roof_eq_tsum {ν : Measure X} {R : X → ℕ} (hRm : Measurable R) (n : ℕ) :
    ∫⁻ x in { x : X | n < R x }, (R x : ℝ≥0∞) ∂ν =
      ∑' k : ℕ, ν { x : X | k < R x ∧ n < R x } := by
  have hnm : MeasurableSet { x : X | n < R x } := measurableSet_lt measurable_const hRm
  have hind : (fun x : X ↦ ({ y : X | n < R y }).indicator (fun y ↦ (R y : ℝ≥0∞)) x) =
      fun x ↦ ∑' k : ℕ, ({ y : X | k < R y ∧ n < R y }).indicator (1 : X → ℝ≥0∞) x := by
    ext x
    by_cases hnx : n < R x
    · rw [Set.indicator_of_mem hnx]
      have hsum : ∑ k ∈ Finset.range (R x),
          ({ y : X | k < R y ∧ n < R y }).indicator (1 : X → ℝ≥0∞) x = (R x : ℝ≥0∞) := by
        rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) fun k hk ↦ by
          have hk' : k < R x := Finset.mem_range.mp hk
          simp [hk', hnx]]
        simp
      rw [← hsum, tsum_eq_sum (s := Finset.range (R x)) fun k hk ↦ by
        have hk' : ¬ k < R x := by simpa [Finset.mem_range] using hk
        simp [hk']]
    · rw [Set.indicator_of_notMem hnx, tsum_eq_zero_iff.mpr fun k ↦ by simp [hnx]]
  have hm : ∀ k : ℕ, MeasurableSet { y : X | k < R y ∧ n < R y } := fun k ↦
    (measurableSet_lt measurable_const hRm).inter hnm
  rw [← lintegral_indicator hnm, hind,
    lintegral_tsum (f := fun k x ↦ ({ y : X | k < R y ∧ n < R y }).indicator (1 : X → ℝ≥0∞) x)
      fun k ↦ (measurable_const.indicator (hm k)).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  rw [lintegral_indicator (hm k)]; simp

/-- Exact `ℝ≥0∞` tower return-time tail formula:
`YoungTower.measure ν R { p | n < R p.baseProj } =
  (∫⁻ x, (R x : ℝ≥0∞) ∂ν)⁻¹ * ∫⁻ x in { x | n < R x }, (R x : ℝ≥0∞) ∂ν`. -/
theorem measure_tower_roof_gt_eq {ν : Measure X} {R : X → ℕ} (hRm : Measurable R) (n : ℕ) :
    YoungTower.measure ν R { p : YoungTower R | n < R p.baseProj } =
      (∫⁻ x, (R x : ℝ≥0∞) ∂ν)⁻¹ * ∫⁻ x in { x : X | n < R x }, (R x : ℝ≥0∞) ∂ν := by
  have hm : MeasurableSet { p : YoungTower R | n < R p.baseProj } :=
    measurableSet_lt measurable_const (hRm.comp YoungTower.measurable_baseProj)
  rw [YoungTower.measure_def, smul_apply, smul_eq_mul, YoungTower.rawMeasure_apply hRm hm,
    setLIntegral_roof_eq_tsum hRm n]
  refine congrArg _ (tsum_congr fun k ↦ congrArg ν (Set.ext fun x ↦ ?_))
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hk, hn⟩ ↦ ⟨hk, hn⟩, fun ⟨hk, hn⟩ ↦ ⟨hk, hn⟩⟩

/-- Exact real-valued tower return-time tail formula:
`(YoungTower.measure ν R).real { p | n < R p.baseProj } =
  (∫ x, (R x : ℝ) ∂ν)⁻¹ * ∫ x in { x | n < R x }, (R x : ℝ) ∂ν`. -/
theorem measureReal_tower_roof_gt_eq {ν : Measure X} {R : X → ℕ} (hRm : Measurable R)
    (hInt : Integrable (fun x ↦ (R x : ℝ)) ν) (n : ℕ) :
    (YoungTower.measure ν R).real { p : YoungTower R | n < R p.baseProj } =
      (∫ x, (R x : ℝ) ∂ν)⁻¹ * ∫ x in { x : X | n < R x }, (R x : ℝ) ∂ν := by
  have hlin_set : ∫⁻ x in { x : X | n < R x }, (R x : ℝ≥0∞) ∂ν =
      ENNReal.ofReal (∫ x in { x : X | n < R x }, (R x : ℝ) ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt.integrableOn
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
    simp [ENNReal.ofReal_natCast]
  rw [measureReal_def, measure_tower_roof_gt_eq hRm n, ENNReal.toReal_mul, ENNReal.toReal_inv,
    lintegral_roof_eq_ofReal hInt, hlin_set,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg (measurableSet_lt measurable_const hRm)
      fun _ _ ↦ Nat.cast_nonneg _)]

/-- Lower comparison between base and tower return-time tails:
`((n + 1) / ∫ R dν) * ν.real { R > n } ≤ (YoungTower.measure ν R).real { R > n }`. -/
theorem base_tail_le_of_tower_tail {ν : Measure X} [IsProbabilityMeasure ν] {R : X → ℕ}
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) ν) (n : ℕ) :
    (((n : ℝ) + 1) / ∫ x, (R x : ℝ) ∂ν) * ν.real { x : X | n < R x } ≤
      (YoungTower.measure ν R).real { p : YoungTower R | n < R p.baseProj } := by
  have hnm : MeasurableSet { x : X | n < R x } := measurableSet_lt measurable_const hRm
  have hIpos : 0 < ∫ x, (R x : ℝ) ∂ν := integral_roof_pos hR hInt
  have hlow : ((n : ℝ) + 1) * ν.real { x : X | n < R x } ≤
      ∫ x in { x : X | n < R x }, (R x : ℝ) ∂ν := by
    have hconst : ∫ _x in { x : X | n < R x }, ((n : ℝ) + 1) ∂ν =
        ((n : ℝ) + 1) * ν.real { x : X | n < R x } := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top ν _)) hInt.integrableOn
      hnm fun x (hx : n < R x) ↦ ?_
    exact_mod_cast Nat.succ_le_of_lt hx
  rw [measureReal_tower_roof_gt_eq hRm hInt n,
    show (((n : ℝ) + 1) / ∫ x, (R x : ℝ) ∂ν) * ν.real { x : X | n < R x } =
      (∫ x, (R x : ℝ) ∂ν)⁻¹ * (((n : ℝ) + 1) * ν.real { x : X | n < R x }) by ring]
  exact mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hIpos.le)

/-- Polynomial tower return-time tails imply one-degree-faster polynomial base tails:
if `(YoungTower.measure ν R).real { R > n } ≤ C * n ^ (-β)` for all `n ≥ 1`, then
`ν.real { R > n } ≤ (∫ R dν) * C * n ^ (-(β + 1))` for all `n ≥ 1`. -/
theorem base_poly_tail_of_tower_poly_tail {ν : Measure X} [IsProbabilityMeasure ν] {R : X → ℕ}
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) ν)
    {C β : ℝ}
    (htail : ∀ n : ℕ, 1 ≤ n →
      (YoungTower.measure ν R).real { p : YoungTower R | n < R p.baseProj } ≤
        C * (n : ℝ) ^ (-β)) :
    ∀ n : ℕ, 1 ≤ n →
      ν.real { x : X | n < R x } ≤ (∫ x, (R x : ℝ) ∂ν) * C * (n : ℝ) ^ (-(β + 1)) := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hIpos : 0 < ∫ x, (R x : ℝ) ∂ν := integral_roof_pos hR hInt
  have h1 := (base_tail_le_of_tower_tail hRm hR hInt n).trans (htail n hn)
  have h2 : ((n : ℝ) / ∫ x, (R x : ℝ) ∂ν) * ν.real { x : X | n < R x } ≤ C * (n : ℝ) ^ (-β) :=
    le_trans (by gcongr; linarith) h1
  have hmul : (n : ℝ) * ν.real { x : X | n < R x } ≤
      (∫ x, (R x : ℝ) ∂ν) * (C * (n : ℝ) ^ (-β)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hIpos] at h2; linarith
  have hdiv : ν.real { x : X | n < R x } ≤
      ((∫ x, (R x : ℝ) ∂ν) * C * (n : ℝ) ^ (-β)) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]; linarith
  refine hdiv.trans_eq ?_
  rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
  congr 2; ring

private lemma rpow_succ_le_sub_div {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) ^ (-(β + 1)) ≤ ((k : ℝ) ^ (-β) - ((k : ℝ) + 1) ^ (-β)) / β := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-β)) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := fun t ht ↦
    (Real.hasDerivAt_rpow_const
      (Or.inl (lt_of_lt_of_le hk_pos ht.1).ne')).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
      HasDerivAt (fun s : ℝ ↦ s ^ (-β)) ((-β) * t ^ (-β - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (hk_pos.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ s ^ (-β))
    (fun t ↦ (-β) * t ^ (-β - 1)) (by linarith : (k : ℝ) < (k : ℝ) + 1) hcont hderiv
  have hdiff : ((k : ℝ) + 1) ^ (-β) - (k : ℝ) ^ (-β) = (-β) * c ^ (-β - 1) := by
    rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, div_one] at hslope; exact hslope.symm
  have hmono : ((k : ℝ) + 1) ^ (-(β + 1)) ≤ c ^ (-(β + 1)) :=
    Real.rpow_le_rpow_of_nonpos (hk_pos.trans hc.1) hc.2.le (by linarith)
  rw [le_div_iff₀ hβ, mul_comm, show (k : ℝ) ^ (-β) - ((k : ℝ) + 1) ^ (-β) =
    β * c ^ (-(β + 1)) by rw [show -(β + 1) = -β - 1 by ring]; linarith]
  exact mul_le_mul_of_nonneg_left hmono hβ.le

private lemma sum_range_rpow_tail_le {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 1 ≤ n) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1)) ≤ (n : ℝ) ^ (-β) / β := by
  have htele : ∑ j ∈ Finset.range N,
      ((((n + j : ℕ) : ℝ) ^ (-β) - ((n + j + 1 : ℕ) : ℝ) ^ (-β)) / β) =
      ((n : ℝ) ^ (-β) - ((n + N : ℕ) : ℝ) ^ (-β)) / β := by
    rw [← Finset.sum_div]
    congr 1
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, show n + (N + 1) = n + N + 1 by omega]
      ring
  calc ∑ j ∈ Finset.range N, ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1))
      ≤ ∑ j ∈ Finset.range N,
          ((((n + j : ℕ) : ℝ) ^ (-β) - ((n + j + 1 : ℕ) : ℝ) ^ (-β)) / β) :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa [Nat.cast_add, Nat.cast_one] using
            rpow_succ_le_sub_div hβ (k := n + j) (by omega)
    _ = ((n : ℝ) ^ (-β) - ((n + N : ℕ) : ℝ) ^ (-β)) / β := htele
    _ ≤ (n : ℝ) ^ (-β) / β := by
        gcongr
        linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (n + N)) (-β)]

/-- Converse polynomial tail equivalence: if `0 < β` and
`ν.real { R > n } ≤ C₀ * n ^ (-(β + 1))` for all `n ≥ 1`, then there exists `C₁ > 0` such that
`(YoungTower.measure ν R).real { R > n } ≤ C₁ * n ^ (-β)` for all `n ≥ 1`. -/
theorem tower_poly_tail_of_base_poly_tail {ν : Measure X} [IsProbabilityMeasure ν] {R : X → ℕ}
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) ν)
    {C₀ β : ℝ} (hC₀ : 0 < C₀) (hβ : 0 < β)
    (htail : ∀ n : ℕ, 1 ≤ n → ν.real { x : X | n < R x } ≤ C₀ * (n : ℝ) ^ (-(β + 1))) :
    ∃ C₁ > 0, ∀ n : ℕ, 1 ≤ n →
      (YoungTower.measure ν R).real { p : YoungTower R | n < R p.baseProj } ≤
        C₁ * (n : ℝ) ^ (-β) := by
  have hIpos : 0 < ∫ x, (R x : ℝ) ∂ν := integral_roof_pos hR hInt
  refine ⟨(∫ x, (R x : ℝ) ∂ν)⁻¹ * C₀ * (2 + β⁻¹), by positivity, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsplit : ∑' k : ℕ, ν { x : X | k < R x ∧ n < R x } =
      (((n + 1 : ℕ) : ℝ≥0∞) * ν { x : X | n < R x }) +
        ∑' j : ℕ, ν { x : X | n + j + 1 < R x } := by
    rw [← Summable.sum_add_tsum_nat_add' (k := n + 1) CompleteLattice.summable]
    have hfirst : ∑ k ∈ Finset.range (n + 1), ν { x : X | k < R x ∧ n < R x } =
        ((n + 1 : ℕ) : ℝ≥0∞) * ν { x : X | n < R x } := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ ν { x : X | n < R x }) fun k hk ↦ by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact congrArg ν (Set.ext fun x ↦ by
          simp only [Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_lt hkn h, h⟩⟩)]
      simp [nsmul_eq_mul]
    have hrest : ∑' j : ℕ, ν { x : X | j + (n + 1) < R x ∧ n < R x } =
        ∑' j : ℕ, ν { x : X | n + j + 1 < R x } :=
      tsum_congr fun j ↦ congrArg ν (Set.ext fun x ↦ by
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h ↦ by omega, fun h ↦ ⟨by omega, by omega⟩⟩)
    rw [hfirst, hrest]
  have htail_bound : ∑' j : ℕ, ν { x : X | n + j + 1 < R x } ≤
      ENNReal.ofReal (C₀ * ((n : ℝ) ^ (-β) / β)) := by
    have hbase : Summable fun j : ℕ ↦ ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1)) :=
      summable_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (sum_range_rpow_tail_le hβ hn)
    have htsum_le : ∑' j : ℕ, ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1)) ≤ (n : ℝ) ^ (-β) / β :=
      Real.tsum_le_of_sum_range_le (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (sum_range_rpow_tail_le hβ hn)
    calc ∑' j : ℕ, ν { x : X | n + j + 1 < R x }
        ≤ ∑' j : ℕ, ENNReal.ofReal (C₀ * ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1))) := by
          refine tsum_le_tsum fun j ↦ ?_
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (htail (n + j + 1) (by omega))
      _ = ENNReal.ofReal (∑' j : ℕ, C₀ * ((n + j + 1 : ℕ) : ℝ) ^ (-(β + 1))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hbase.mul_left C₀)).symm
      _ ≤ ENNReal.ofReal (C₀ * ((n : ℝ) ^ (-β) / β)) := by
          rw [tsum_mul_left]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htsum_le hC₀.le)
  have hfirst_bound : (((n + 1 : ℕ) : ℝ≥0∞) * ν { x : X | n < R x }) ≤
      ENNReal.ofReal (2 * C₀ * (n : ℝ) ^ (-β)) := by
    rw [← ofReal_measureReal, ← ENNReal.ofReal_natCast (n + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    calc ((n + 1 : ℕ) : ℝ) * ν.real { x : X | n < R x }
        ≤ (2 * (n : ℝ)) * (C₀ * (n : ℝ) ^ (-(β + 1))) :=
          mul_le_mul hn1 (htail n hn) measureReal_nonneg (by positivity)
      _ = 2 * C₀ * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(β + 1))) := by
          rw [Real.rpow_one]; ring
      _ = 2 * C₀ * (n : ℝ) ^ (-β) := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hset_le : ∫⁻ x in { x : X | n < R x }, (R x : ℝ≥0∞) ∂ν ≤
      ENNReal.ofReal (C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := by
    rw [setLIntegral_roof_eq_tsum hRm n, hsplit]
    calc (((n + 1 : ℕ) : ℝ≥0∞) * ν { x : X | n < R x }) +
            ∑' j : ℕ, ν { x : X | n + j + 1 < R x }
        ≤ ENNReal.ofReal (2 * C₀ * (n : ℝ) ^ (-β)) +
            ENNReal.ofReal (C₀ * ((n : ℝ) ^ (-β) / β)) := add_le_add hfirst_bound htail_bound
      _ = ENNReal.ofReal (2 * C₀ * (n : ℝ) ^ (-β) + C₀ * ((n : ℝ) ^ (-β) / β)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ = ENNReal.ofReal (C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := by congr 1; ring
  have hmeas_le : YoungTower.measure ν R { p : YoungTower R | n < R p.baseProj } ≤
      ENNReal.ofReal ((∫ x, (R x : ℝ) ∂ν)⁻¹ * C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := by
    rw [measure_tower_roof_gt_eq hRm n, lintegral_roof_eq_ofReal hInt]
    calc (ENNReal.ofReal (∫ x, (R x : ℝ) ∂ν))⁻¹ *
            ∫⁻ x in { x : X | n < R x }, (R x : ℝ≥0∞) ∂ν
        ≤ (ENNReal.ofReal (∫ x, (R x : ℝ) ∂ν))⁻¹ *
            ENNReal.ofReal (C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := mul_le_mul_right hset_le _
      _ = ENNReal.ofReal ((∫ x, (R x : ℝ) ∂ν)⁻¹) *
            ENNReal.ofReal (C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := by
          rw [ENNReal.ofReal_inv_of_pos hIpos]
      _ = ENNReal.ofReal ((∫ x, (R x : ℝ) ∂ν)⁻¹ * C₀ * (2 + β⁻¹) * (n : ℝ) ^ (-β)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hIpos.le)]
          congr 1; ring
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Full-measure lift from base `(X, ν)` to `(YoungTower R, YoungTower.measure ν R)`:
if `P x` holds for `ν`-a.e. `x`, then `P p.baseProj` holds for `YoungTower.measure ν R`-a.e. `p`. -/
theorem ae_tower_of_ae_base {ν : Measure X} {R : X → ℕ} (hRm : Measurable R)
    {P : X → Prop} (hP : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ p ∂(YoungTower.measure ν R), P p.baseProj := by
  let N : Set X := toMeasurable ν { x : X | ¬ P x }
  have hN0 : ν N = 0 := by rw [measure_toMeasurable, ae_iff.mp hP]
  rw [ae_iff]
  refine measure_mono_null (t := YoungTower.baseProj ⁻¹' N)
    (fun p hp ↦ subset_toMeasurable ν _ hp) ?_
  rw [YoungTower.measure_def, smul_apply, smul_eq_mul,
    YoungTower.rawMeasure_apply hRm
      (YoungTower.measurable_baseProj (measurableSet_toMeasurable ν _))]
  have htsum : ∑' k : ℕ, ν { x : X | ∃ h : k < R x, (⟨x, k, h⟩ : YoungTower R) ∈
      YoungTower.baseProj ⁻¹' N } = 0 :=
    tsum_eq_zero_iff.mpr fun k ↦ measure_mono_null (fun _ ⟨_, hx⟩ ↦ hx) hN0
  rw [htsum, mul_zero]

/-- Base-projection measure lower bound: if `D ⊆ YoungTower R` is measurable, `S ⊆ X` contains
`YoungTower.baseProj '' D`, and `1 ≤ M`, then
`((∫ x, (R x : ℝ) ∂ν) * ((YoungTower.measure ν R).real D -
  (YoungTower.measure ν R).real { p | M < R p.baseProj })) / M ≤ ν.real S`. -/
theorem baseProj_measureReal_image_ge {ν : Measure X} [IsProbabilityMeasure ν] {R : X → ℕ}
    (hRm : Measurable R) (hR : ∀ x, 1 ≤ R x) (hInt : Integrable (fun x ↦ (R x : ℝ)) ν)
    {D : Set (YoungTower R)} (hD : MeasurableSet D) {S : Set X}
    (hsub : YoungTower.baseProj '' D ⊆ S) {M : ℕ} (hM : 1 ≤ M) :
    ((∫ x, (R x : ℝ) ∂ν) *
      ((YoungTower.measure ν R).real D -
        (YoungTower.measure ν R).real { p : YoungTower R | M < R p.baseProj })) / (M : ℝ) ≤
      ν.real S := by
  have hIpos : 0 < ∫ x, (R x : ℝ) ∂ν := integral_roof_pos hR hInt
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htop_raw : YoungTower.rawMeasure ν R Set.univ ≠ ⊤ := by
    rw [YoungTower.rawMeasure_univ hRm, lintegral_roof_eq_ofReal hInt]; exact ENNReal.ofReal_ne_top
  let A : Set (YoungTower R) := D ∩ { p : YoungTower R | R p.baseProj ≤ M }
  let B : Set (YoungTower R) := { p : YoungTower R | M < R p.baseProj }
  have hAm : MeasurableSet A :=
    hD.inter (measurableSet_le (hRm.comp YoungTower.measurable_baseProj) measurable_const)
  have hraw_split : YoungTower.rawMeasure ν R D ≤
      YoungTower.rawMeasure ν R A + YoungTower.rawMeasure ν R B :=
    (measure_mono fun p hp ↦ by
      by_cases hle : R p.baseProj ≤ M
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr (not_le.mp hle)).trans (measure_union_le A B)
  have hraw_A : YoungTower.rawMeasure ν R A ≤ (M : ℝ≥0∞) * ν S := by
    rw [YoungTower.rawMeasure_apply hRm hAm, tsum_eq_sum (s := Finset.range M) fun k hk ↦ by
      have hkM : M ≤ k := by simpa [Finset.mem_range] using hk
      refine (congrArg ν (Set.ext fun x ↦ ?_)).trans measure_empty
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      rintro hkRx ⟨_, hRxM⟩; change R x ≤ M at hRxM; omega]
    calc ∑ k ∈ Finset.range M, ν { x : X | ∃ h : k < R x, (⟨x, k, h⟩ : YoungTower R) ∈ A }
        ≤ ∑ _k ∈ Finset.range M, ν S :=
          Finset.sum_le_sum fun k _ ↦ measure_mono fun x ⟨hk, hpD, _⟩ ↦
            hsub ⟨⟨x, k, hk⟩, hpD, rfl⟩
      _ = (M : ℝ≥0∞) * ν S := by simp [nsmul_eq_mul]
  have hBne : YoungTower.rawMeasure ν R B ≠ ⊤ :=
    ne_of_lt ((measure_mono (Set.subset_univ B)).trans_lt (lt_top_iff_ne_top.mpr htop_raw))
  have hMSne : (M : ℝ≥0∞) * ν S ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top M) (measure_ne_top ν S)
  have hreal_D : (YoungTower.rawMeasure ν R).real D ≤
      (M : ℝ) * ν.real S + (YoungTower.rawMeasure ν R).real B := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMSne, hBne⟩)
      (hraw_split.trans (add_le_add_left hraw_A _))
    rwa [ENNReal.toReal_add hMSne hBne, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  have hscale : ∀ E : Set (YoungTower R),
      (∫ x, (R x : ℝ) ∂ν) * (YoungTower.measure ν R).real E =
        (YoungTower.rawMeasure ν R).real E := fun E ↦ by
    rw [measureReal_def, measureReal_def, YoungTower.measure_def, smul_apply, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, lintegral_roof_eq_ofReal hInt,
      ENNReal.toReal_ofReal hIpos.le, mul_inv_cancel_left₀ hIpos.ne']
  rw [div_le_iff₀ hMpos, mul_sub, hscale D, hscale B]; linarith

end TowerTails

/-! ### Hyperbolic Young Towers and Derived Quotient Tower Objects -/

section HyperbolicYoungTower

/-- Hyperbolic Young tower over a complete separable Borel metric space `(M, d_M)` with
transformation `T`, base `Λ ⊆ M`, stable/unstable product leaves `Ws, Wu`, return time `R`,
induced base map `f`, base probability measure `ν`, and full-branch Gibbs–Markov quotient
`(πbar, fbar, m, νbar, P, β₁)` with hyperbolicity constant `K ≥ 1`. -/
structure IsHyperbolicYoungTower
    {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
    [MeasurableSpace M] [BorelSpace M]
    [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    [Countable J] [Nonempty J]
    (T : M → M) (Λ : Set M) (Ws Wu : Λ → Set Λ)
    (R : Λ → ℕ) (f : Λ → Λ) (ν : Measure Λ)
    (πbar : Λ → Q) (fbar : Q → Q) (m νbar : Measure Q) (P : J → Set Q)
    (β₁ K : ℝ) : Prop where
  /-- Borel measurability of the ambient map `T`. -/
  measurable_T : Measurable T
  /-- Nonemptiness of the reference base `Λ`. -/
  nonempty_base : Λ.Nonempty
  /-- Borel measurability of the reference base `Λ`. -/
  measurableSet_base : MeasurableSet Λ
  /-- Reflexivity of the stable-leaf equivalence relation `Ws`. -/
  ws_refl : ∀ x, x ∈ Ws x
  /-- Symmetry of the stable-leaf equivalence relation `Ws`. -/
  ws_symm : ∀ {x y}, y ∈ Ws x → x ∈ Ws y
  /-- Transitivity of the stable-leaf equivalence relation `Ws`. -/
  ws_trans : ∀ {x y z}, y ∈ Ws x → z ∈ Ws y → z ∈ Ws x
  /-- Reflexivity of the unstable-leaf equivalence relation `Wu`. -/
  wu_refl : ∀ x, x ∈ Wu x
  /-- Symmetry of the unstable-leaf equivalence relation `Wu`. -/
  wu_symm : ∀ {x y}, y ∈ Wu x → x ∈ Wu y
  /-- Transitivity of the unstable-leaf equivalence relation `Wu`. -/
  wu_trans : ∀ {x y z}, y ∈ Wu x → z ∈ Wu y → z ∈ Wu x
  /-- Unique hyperbolic product intersection `Ws x ∩ Wu y`. -/
  product_structure : ∀ x y : Λ, ∃! z : Λ, z ∈ Ws x ∧ z ∈ Wu y
  /-- Full-branch Gibbs–Markov quotient dynamics on `Q`. -/
  gibbsMarkov : IsFullBranchGibbsMarkov fbar m νbar P β₁
  /-- Borel measurability of the quotient projection `πbar`. -/
  measurable_πbar : Measurable πbar
  /-- Surjectivity of the quotient projection `πbar`. -/
  surjective_πbar : Function.Surjective πbar
  /-- Fibers of `πbar` coincide with stable leaves `Ws`. -/
  πbar_eq_iff : ∀ x y : Λ, πbar x = πbar y ↔ y ∈ Ws x
  /-- Semiconjugacy `πbar ∘ f = fbar ∘ πbar`. -/
  semiconj_πbar : Function.Semiconj πbar f fbar
  /-- Borel measurability of the return-time function `R`. -/
  measurable_R : Measurable R
  /-- Positivity `1 ≤ R x` of the return-time function. -/
  one_le_R : ∀ x, 1 ≤ R x
  /-- Induced return-map identity `(f x : M) = T^[R x] (x : M)`. -/
  f_eq_iterate : ∀ x : Λ, (f x : M) = T^[R x] (x : M)
  /-- Integrability of `R` with respect to `ν`. -/
  integrable_R : Integrable (fun x ↦ (R x : ℝ)) ν
  /-- `ν` is a probability measure on `Λ`. -/
  isProbabilityMeasure_ν : IsProbabilityMeasure ν
  /-- `f` preserves the base probability measure `ν`. -/
  measurePreserving_f : MeasurePreserving f ν ν
  /-- Pushforward identity `ν.map πbar = νbar`. -/
  map_πbar_ν : ν.map πbar = νbar
  /-- Piece-constancy and arithmetic mixing (`gcd = 1`) of return times on `P`. -/
  exists_piece_return : ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧
    (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧
    (∀ j (x : Λ), πbar x ∈ P j → R x = Rj j)
  /-- Lower bound `1 ≤ K` on the hyperbolicity constant. -/
  one_le_K : 1 ≤ K
  /-- Forward uniform contraction along stable leaves `Ws`. -/
  stable_contract : ∀ {x z : Λ}, z ∈ Ws x → ∀ n : ℕ,
    dist ((f^[n] z : Λ) : M) ((f^[n] x : Λ) : M) ≤ K * β₁ ^ n
  /-- Backward contraction along unstable leaves `Wu` controlled by symbolic separation time. -/
  unstable_contract : ∀ {x z : Λ}, z ∈ Wu x → ∀ n k : ℕ,
    ((n + k : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar x) (πbar z) →
    dist ((f^[n] z : Λ) : M) ((f^[n] x : Λ) : M) ≤ K * β₁ ^ k
  /-- Excursion Lipschitz regularity along tower columns up to `min (R x) (R z)`. -/
  excursion_lip : ∀ (x z : Λ) (ℓ : ℕ), ℓ ≤ min (R x) (R z) →
    dist (T^[ℓ] (x : M)) (T^[ℓ] (z : M)) ≤
      K * (dist (x : M) (z : M) + dist ((f x : Λ) : M) ((f z : Λ) : M))

namespace IsHyperbolicYoungTower

variable {M Q J : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace.SeparableSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MetricSpace Q] [CompleteSpace Q] [MeasurableSpace Q] [BorelSpace Q]
  [Countable J] [Nonempty J]
  {T : M → M} {Λ : Set M} {Ws Wu : Λ → Set Λ}
  {R : Λ → ℕ} {f : Λ → Λ} {ν : Measure Λ}
  {πbar : Λ → Q} {fbar : Q → Q} {m νbar : Measure Q} {P : J → Set Q}
  {β₁ K : ℝ}

/-- The quotient roof function `Rbar : Q → ℕ`, uniquely determined by `Rbar (πbar x) = R x`. -/
noncomputable def quotRoof
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (y : Q) : ℕ :=
  R (Function.surjInv h.surjective_πbar y)

lemma quotRoof_def (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (y : Q) :
    h.quotRoof y = R (Function.surjInv h.surjective_πbar y) := rfl

lemma roof_eq_of_πbar_eq (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {x y : Λ} (hxy : πbar x = πbar y) : R x = R y := by
  rcases h.exists_piece_return with ⟨Rj, _, _, hRj⟩
  rcases Set.mem_iUnion.mp (h.gibbsMarkov.iUnion_piece ▸ Set.mem_univ (πbar x)) with ⟨j, hj⟩
  rw [hRj j x hj, hRj j y (hxy ▸ hj)]

lemma quotRoof_apply
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (x : Λ) :
    h.quotRoof (πbar x) = R x :=
  h.roof_eq_of_πbar_eq (Function.surjInv_eq h.surjective_πbar (πbar x))

lemma one_le_quotRoof (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (y : Q) : 1 ≤ h.quotRoof y := h.one_le_R _

lemma exists_piece_quotRoof
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    ∃ Rj : J → ℕ, (∀ j, 1 ≤ Rj j) ∧ (∀ d : ℕ, (∀ j, d ∣ Rj j) → d = 1) ∧
      (∀ j y, y ∈ P j → h.quotRoof y = Rj j) := by
  rcases h.exists_piece_return with ⟨Rj, h1, hgcd, hRj⟩
  exact ⟨Rj, h1, hgcd, fun j y hy ↦ by
    rcases h.surjective_πbar y with ⟨x, rfl⟩; rw [h.quotRoof_apply, hRj j x hy]⟩

@[fun_prop] lemma measurable_quotRoof
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Measurable h.quotRoof := by
  classical
  rcases h.exists_piece_quotRoof with ⟨Rj, _, _, hRj⟩
  intro U _
  have hpre : h.quotRoof ⁻¹' U = ⋃ j : J, if Rj j ∈ U then P j else ∅ := by
    ext y; simp only [Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun hy ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rcases Set.mem_iUnion.mp (h.gibbsMarkov.iUnion_piece ▸ Set.mem_univ y) with ⟨j, hj⟩
      refine ⟨j, ?_⟩; rw [hRj j y hj] at hy; simp [hy, hj]
    · by_cases hU : Rj j ∈ U
      · simp only [hU, ↓reduceIte] at hj; rwa [hRj j y hj]
      · simp [hU] at hj
  rw [hpre]
  refine MeasurableSet.iUnion fun j ↦ ?_
  by_cases hU : Rj j ∈ U <;> simp [hU, h.gibbsMarkov.measurableSet_piece j]

lemma integrable_quotRoof (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Integrable (fun y ↦ (h.quotRoof y : ℝ)) νbar := by
  have hmp : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
  have hsm : AEStronglyMeasurable (fun y ↦ (h.quotRoof y : ℝ)) νbar :=
    (measurable_from_top.comp h.measurable_quotRoof).aestronglyMeasurable
  rw [← hmp.integrable_comp hsm]
  simpa only [Function.comp_def, h.quotRoof_apply] using h.integrable_R

lemma lintegral_quotRoof_eq
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    ∫⁻ y, (h.quotRoof y : ℝ≥0∞) ∂νbar = ∫⁻ x, (R x : ℝ≥0∞) ∂ν := by
  have hmp : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
  have hlin := hmp.lintegral_comp
    (show Measurable fun y : Q ↦ (h.quotRoof y : ℝ≥0∞) from
      measurable_from_top.comp h.measurable_quotRoof)
  simpa only [Function.comp_def, h.quotRoof_apply] using hlin.symm

/-- The tower dynamics `F : YoungTower R → YoungTower R` of a hyperbolic Young tower. -/
def towerMap (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    YoungTower R → YoungTower R := YoungTower.map f h.one_le_R

lemma towerMap_def (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    h.towerMap = YoungTower.map f h.one_le_R := rfl

/-- The quotient tower dynamics `Fbar : YoungTower h.quotRoof → YoungTower h.quotRoof`. -/
noncomputable def quotTowerMap
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    YoungTower h.quotRoof → YoungTower h.quotRoof := YoungTower.map fbar h.one_le_quotRoof

lemma quotTowerMap_def (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    h.quotTowerMap = YoungTower.map fbar h.one_le_quotRoof := rfl

/-- The quotient tower projection `πbar_Δ : YoungTower R → YoungTower h.quotRoof`,
sending `(x, ℓ)` to `(πbar x, ℓ)`. -/
noncomputable def quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (p : YoungTower R) : YoungTower h.quotRoof :=
  ⟨πbar p.baseProj, p.level, by simp [h.quotRoof_apply]⟩

@[simp] lemma baseProj_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (p : YoungTower R) :
    (h.quotTowerProj p).baseProj = πbar p.baseProj := rfl

@[simp] lemma level_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (p : YoungTower R) :
    (h.quotTowerProj p).level = p.level := rfl

/-! ### Semiconjugacy, Quotient Factor, and Measure Preservation -/

/-- Semiconjugacy `towerProj T ∘ h.towerMap = T ∘ towerProj T`. -/
theorem semiconj_towerProj (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Function.Semiconj (towerProj T (R := R)) h.towerMap T := fun p ↦ by
  rw [towerMap_def]
  by_cases hlt : p.level + 1 < R p.baseProj
  · rw [YoungTower.map_of_lt f h.one_le_R hlt, towerProj_mk, towerProj_def,
      Function.iterate_succ_apply']
  · have heq : p.level + 1 = R p.baseProj := by have := p.level_lt; omega
    rw [YoungTower.map_of_not_lt f h.one_le_R hlt, towerProj_baseIncl, towerProj_def,
      h.f_eq_iterate, ← heq, Function.iterate_succ_apply']

/-- The normalized tower measure `YoungTower.measure ν R` is a probability measure. -/
theorem isProbabilityMeasure_towerMeasure
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    IsProbabilityMeasure (YoungTower.measure ν R) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_ν
  exact YoungTower.isProbabilityMeasure_measure h.measurable_R h.one_le_R h.integrable_R

/-- The tower map `h.towerMap` preserves `YoungTower.measure ν R`. -/
theorem measurePreserving_towerMap
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    MeasurePreserving h.towerMap (YoungTower.measure ν R) (YoungTower.measure ν R) :=
  YoungTower.measurePreserving_map h.measurePreserving_f h.measurable_R h.one_le_R

/-- The modeled measure `towerModeledMeasure T ν` on `M` is a probability measure. -/
theorem isProbabilityMeasure_towerModeledMeasure
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    IsProbabilityMeasure (towerModeledMeasure T (R := R) ν) := by
  have : IsProbabilityMeasure (YoungTower.measure ν R) := h.isProbabilityMeasure_towerMeasure
  refine ⟨?_⟩
  rw [towerModeledMeasure_def,
    Measure.map_apply (measurable_towerProj h.measurable_T) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- `towerProj T` pushes `YoungTower.measure ν R` forward to `towerModeledMeasure T ν`. -/
theorem measurePreserving_towerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    MeasurePreserving (towerProj T (R := R)) (YoungTower.measure ν R)
      (towerModeledMeasure T (R := R) ν) := ⟨measurable_towerProj h.measurable_T, rfl⟩

/-- The ambient map `T` preserves the modeled invariant probability measure
`towerModeledMeasure T ν`. -/
theorem measurePreserving_modeled_T
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    MeasurePreserving T (towerModeledMeasure T (R := R) ν)
      (towerModeledMeasure T (R := R) ν) := by
  refine ⟨h.measurable_T, ?_⟩
  rw [towerModeledMeasure_def, Measure.map_map h.measurable_T (measurable_towerProj h.measurable_T),
    show T ∘ towerProj T (R := R) = towerProj T (R := R) ∘ h.towerMap from
      funext fun p ↦ (h.semiconj_towerProj p).symm,
    ← Measure.map_map (measurable_towerProj h.measurable_T)
      h.measurePreserving_towerMap.measurable, h.measurePreserving_towerMap.map_eq]

/-- Borel measurability of `h.quotTowerProj`. -/
@[fun_prop] theorem measurable_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Measurable h.quotTowerProj :=
  YoungTower.measurable_mk (h.measurable_πbar.comp YoungTower.measurable_baseProj)
    YoungTower.measurable_level _

/-- Semiconjugacy `h.quotTowerProj ∘ h.towerMap = h.quotTowerMap ∘ h.quotTowerProj`. -/
theorem semiconj_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Function.Semiconj h.quotTowerProj h.towerMap h.quotTowerMap := fun p ↦ by
  rw [towerMap_def, quotTowerMap_def]
  by_cases hlt : p.level + 1 < R p.baseProj
  · have hlt' : (h.quotTowerProj p).level + 1 < h.quotRoof (h.quotTowerProj p).baseProj := by
      simpa [h.quotRoof_apply] using hlt
    rw [YoungTower.map_of_lt f h.one_le_R hlt, YoungTower.map_of_lt fbar h.one_le_quotRoof hlt']
    exact YoungTower.ext rfl rfl
  · have hlt' : ¬ (h.quotTowerProj p).level + 1 < h.quotRoof (h.quotTowerProj p).baseProj := by
      simpa [h.quotRoof_apply] using hlt
    rw [YoungTower.map_of_not_lt f h.one_le_R hlt,
      YoungTower.map_of_not_lt fbar h.one_le_quotRoof hlt']
    exact YoungTower.ext (h.semiconj_πbar p.baseProj) rfl

/-- Surjectivity of the quotient tower projection `h.quotTowerProj`. -/
theorem surjective_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    Function.Surjective h.quotTowerProj := fun q ↦ by
  rcases h.surjective_πbar q.baseProj with ⟨x, hx⟩
  exact ⟨⟨x, q.level, by have := q.level_lt; rwa [← hx, h.quotRoof_apply] at this⟩,
    YoungTower.ext hx rfl⟩

/-- `h.quotTowerProj` preserves measures from `YoungTower.measure ν R` to
`YoungTower.measure νbar h.quotRoof`. -/
theorem measurePreserving_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    MeasurePreserving h.quotTowerProj (YoungTower.measure ν R)
      (YoungTower.measure νbar h.quotRoof) := by
  refine ⟨h.measurable_quotTowerProj, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply h.measurable_quotTowerProj hS, YoungTower.measure_def,
    YoungTower.measure_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    h.lintegral_quotRoof_eq]
  congr 1
  rw [YoungTower.rawMeasure_apply h.measurable_R (h.measurable_quotTowerProj hS),
    YoungTower.rawMeasure_apply h.measurable_quotRoof hS]
  have hmp : MeasurePreserving πbar ν νbar := ⟨h.measurable_πbar, h.map_πbar_ν⟩
  refine tsum_congr fun k ↦ ?_
  have hslice : MeasurableSet { y : Q | ∃ hk : k < h.quotRoof y,
      (⟨y, k, hk⟩ : YoungTower h.quotRoof) ∈ S } := by
    let inc : { y : Q // k < h.quotRoof y } → YoungTower h.quotRoof := fun y ↦ ⟨y.1, k, y.2⟩
    have hinc : Measurable inc :=
      YoungTower.measurable_mk measurable_subtype_coe measurable_const (fun y ↦ y.2)
    have heq : { y : Q | ∃ hk : k < h.quotRoof y, (⟨y, k, hk⟩ : YoungTower h.quotRoof) ∈ S } =
        ((↑) : { y : Q // k < h.quotRoof y } → Q) '' (inc ⁻¹' S) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Subtype.exists, inc]
      exact ⟨fun ⟨hk, hyS⟩ ↦ ⟨y, hk, hyS, rfl⟩, fun ⟨z, hz, hzS, hzy⟩ ↦ ⟨hzy ▸ hz, hzy ▸ hzS⟩⟩
    exact heq ▸ (MeasurableEmbedding.subtype_coe
      (measurableSet_lt measurable_const h.measurable_quotRoof)).measurableSet_image' (hinc hS)
  rw [← hmp.measure_preimage hslice.nullMeasurableSet]
  refine congrArg ν (Set.ext fun x ↦ ?_)
  change (∃ hk : k < R x, h.quotTowerProj ⟨x, k, hk⟩ ∈ S) ↔
    ∃ hk : k < h.quotRoof (πbar x), (⟨πbar x, k, hk⟩ : YoungTower h.quotRoof) ∈ S
  exact ⟨fun ⟨hk, hxS⟩ ↦ ⟨by rwa [h.quotRoof_apply], hxS⟩,
    fun ⟨hk, hxS⟩ ↦ ⟨by rwa [h.quotRoof_apply] at hk, hxS⟩⟩

/-- The quotient tower measure `YoungTower.measure νbar h.quotRoof` is a probability measure. -/
theorem isProbabilityMeasure_quotTowerMeasure
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    IsProbabilityMeasure (YoungTower.measure νbar h.quotRoof) := by
  have : IsProbabilityMeasure νbar := h.gibbsMarkov.isProbabilityMeasure_inv
  exact YoungTower.isProbabilityMeasure_measure h.measurable_quotRoof h.one_le_quotRoof
    h.integrable_quotRoof

/-- The quotient tower map `h.quotTowerMap` preserves `YoungTower.measure νbar h.quotRoof`. -/
theorem measurePreserving_quotTowerMap
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) :
    MeasurePreserving h.quotTowerMap (YoungTower.measure νbar h.quotRoof)
      (YoungTower.measure νbar h.quotRoof) :=
  YoungTower.measurePreserving_map h.gibbsMarkov.measurePreserving_inv h.measurable_quotRoof
    h.one_le_quotRoof

/-- Birkhoff-sum compatibility along the tower projection `towerProj T`. -/
theorem birkhoffSum_towerProj_eq
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (φ : M → ℝ) (L m₀ : ℕ) (p : YoungTower R) :
    birkhoffSum h.towerMap (φ ∘ towerProj T (R := R)) L (h.towerMap^[m₀] p) =
      birkhoffSum T φ L (T^[m₀] (towerProj T (R := R) p)) := by
  rw [h.semiconj_towerProj.birkhoffSum_comp_apply, (h.semiconj_towerProj.iterate_right m₀) p]

/-- Exact equality of return-time tails on the quotient tower and the full hyperbolic tower. -/
theorem quotTower_tail_eq_tower_tail
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K) (j : ℕ) :
    (YoungTower.measure νbar h.quotRoof).real { q : YoungTower h.quotRoof |
        j < h.quotRoof q.baseProj } =
      (YoungTower.measure ν R).real { p : YoungTower R | j < R p.baseProj } := by
  have hm : MeasurableSet { q : YoungTower h.quotRoof | j < h.quotRoof q.baseProj } :=
    measurableSet_lt measurable_const (h.measurable_quotRoof.comp YoungTower.measurable_baseProj)
  have hpre : h.quotTowerProj ⁻¹' { q : YoungTower h.quotRoof | j < h.quotRoof q.baseProj } =
      { p : YoungTower R | j < R p.baseProj } := Set.ext fun p ↦ by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, h.baseProj_quotTowerProj, h.quotRoof_apply]
  rw [← hpre]
  exact (h.measurePreserving_quotTowerProj.measureReal_preimage hm.nullMeasurableSet).symm

/-! ### Orbit Synchronization Along Stable and Unstable Leaves -/

/-- The quotient tower projection preserves the tower level at every iterate `k`. -/
theorem level_map_iterate_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (k : ℕ) (p : YoungTower R) :
    (h.quotTowerMap^[k] (h.quotTowerProj p)).level = (h.towerMap^[k] p).level := by
  rw [← (h.semiconj_quotTowerProj.iterate_right k) p, h.level_quotTowerProj]

/-- The base-return counter `YoungTower.returnCount` depends only on `h.quotTowerProj p`. -/
theorem returnCount_quotTowerProj
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    (k : ℕ) (p : YoungTower R) :
    YoungTower.returnCount fbar h.one_le_quotRoof k (h.quotTowerProj p) =
      YoungTower.returnCount f h.one_le_R k p := by
  rw [YoungTower.returnCount_def, YoungTower.returnCount_def]
  congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_range]
  have hlv := h.level_map_iterate_quotTowerProj (r + 1) p
  rw [towerMap_def, quotTowerMap_def] at hlv; rw [hlv]

/-- Points on the same stable leaf and same level have identical base-return counts at all times.
-/
theorem stable_returnCount_eq
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {p p' : YoungTower R} (hl : p.level = p'.level) (hws : p'.baseProj ∈ Ws p.baseProj) (k : ℕ) :
    YoungTower.returnCount f h.one_le_R k p = YoungTower.returnCount f h.one_le_R k p' := by
  have hq : h.quotTowerProj p = h.quotTowerProj p' :=
    YoungTower.ext ((h.πbar_eq_iff p.baseProj p'.baseProj).mpr hws) hl
  rw [← h.returnCount_quotTowerProj k p, ← h.returnCount_quotTowerProj k p', hq]

/-- Points on the same stable leaf and same level have identical tower levels at all times. -/
theorem stable_level_eq
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {p p' : YoungTower R} (hl : p.level = p'.level) (hws : p'.baseProj ∈ Ws p.baseProj) (k : ℕ) :
    (h.towerMap^[k] p).level = (h.towerMap^[k] p').level := by
  have hq : h.quotTowerProj p = h.quotTowerProj p' :=
    YoungTower.ext ((h.πbar_eq_iff p.baseProj p'.baseProj).mpr hws) hl
  rw [← h.level_map_iterate_quotTowerProj k p, ← h.level_map_iterate_quotTowerProj k p', hq]

/-- Stable-leaf contraction along projected tower orbits: if `p.level = p'.level` and
`p'.baseProj ∈ Ws p.baseProj`, then
`dist (towerProj T (h.towerMap^[k] p)) (towerProj T (h.towerMap^[k] p')) ≤
  K ^ 2 * (1 + β₁) * β₁ ^ (YoungTower.returnCount f h.one_le_R k p)`. -/
theorem dist_towerProj_map_iterate_stable_le
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {p p' : YoungTower R} (hl : p.level = p'.level) (hws : p'.baseProj ∈ Ws p.baseProj) (k : ℕ) :
    dist (towerProj T (h.towerMap^[k] p)) (towerProj T (h.towerMap^[k] p')) ≤
      K ^ 2 * (1 + β₁) * β₁ ^ (YoungTower.returnCount f h.one_le_R k p) := by
  set i := YoungTower.returnCount f h.one_le_R k p
  have hi' : YoungTower.returnCount f h.one_le_R k p' = i := (h.stable_returnCount_eq hl hws k).symm
  have hlv : (h.towerMap^[k] p').level = (h.towerMap^[k] p).level :=
    (h.stable_level_eq hl hws k).symm
  have hbp : (h.towerMap^[k] p).baseProj = f^[i] p.baseProj :=
    YoungTower.baseProj_map_iterate f h.one_le_R k p
  have hbp' : (h.towerMap^[k] p').baseProj = f^[i] p'.baseProj := by
    rw [towerMap_def, YoungTower.baseProj_map_iterate, hi']
  have hℓle : (h.towerMap^[k] p).level ≤ min (R (f^[i] p.baseProj)) (R (f^[i] p'.baseProj)) :=
    le_min (hbp ▸ (h.towerMap^[k] p).level_lt).le (hlv ▸ hbp' ▸ (h.towerMap^[k] p').level_lt).le
  have h1 : dist ((f^[i] p.baseProj : Λ) : M) ((f^[i] p'.baseProj : Λ) : M) ≤ K * β₁ ^ i := by
    rw [dist_comm]; exact h.stable_contract hws i
  have h2 : dist ((f (f^[i] p.baseProj) : Λ) : M) ((f (f^[i] p'.baseProj) : Λ) : M) ≤
      K * β₁ ^ (i + 1) := by
    rw [← Function.iterate_succ_apply' f i p.baseProj,
      ← Function.iterate_succ_apply' f i p'.baseProj, dist_comm]
    exact h.stable_contract hws (i + 1)
  rw [towerProj_def, towerProj_def, hlv, hbp, hbp']
  calc dist (T^[(h.towerMap^[k] p).level] ((f^[i] p.baseProj : Λ) : M))
          (T^[(h.towerMap^[k] p).level] ((f^[i] p'.baseProj : Λ) : M))
      ≤ K * (dist ((f^[i] p.baseProj : Λ) : M) ((f^[i] p'.baseProj : Λ) : M) +
          dist ((f (f^[i] p.baseProj) : Λ) : M) ((f (f^[i] p'.baseProj) : Λ) : M)) :=
        h.excursion_lip (f^[i] p.baseProj) (f^[i] p'.baseProj) _ hℓle
    _ ≤ K * (K * β₁ ^ i + K * β₁ ^ (i + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith [h.one_le_K])
    _ = K ^ 2 * (1 + β₁) * β₁ ^ i := by rw [pow_succ]; ring

/-- If `(N + 1 : ℕ∞) ≤ separationTime fbar P (πbar z) (πbar y)`, then `R (f^[i] z) = R (f^[i] y)`
for all `i ≤ N`. -/
theorem roof_iterate_eq_of_le_separationTime
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {z y : Λ} {N : ℕ}
    (hsep : ((N + 1 : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar z) (πbar y)) :
    ∀ i ≤ N, R (f^[i] z) = R (f^[i] y) := by
  rcases h.exists_piece_return with ⟨Rj, _, _, hRj⟩
  intro i hi
  rcases (natCast_le_separationTime_iff.mp hsep) i (Nat.lt_succ_of_le hi) with ⟨j, hjz, hjy⟩
  rw [← (h.semiconj_πbar.iterate_right i) z] at hjz
  rw [← (h.semiconj_πbar.iterate_right i) y] at hjy
  rw [hRj j (f^[i] z) hjz, hRj j (f^[i] y) hjy]

private lemma sync_returnCount_and_level_of_roof_eq
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {z y : Λ} {ℓ N : ℕ} (hℓz : ℓ < R z) (hℓy : ℓ < R y)
    (hReq : ∀ i ≤ N, R (f^[i] z) = R (f^[i] y)) :
    ∀ k ≤ N,
      YoungTower.returnCount f h.one_le_R k ⟨z, ℓ, hℓz⟩ =
        YoungTower.returnCount f h.one_le_R k ⟨y, ℓ, hℓy⟩ ∧
      (h.towerMap^[k] ⟨z, ℓ, hℓz⟩).level = (h.towerMap^[k] ⟨y, ℓ, hℓy⟩).level := by
  intro k; induction k with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hkN
    rcases ih (Nat.le_of_succ_le hkN) with ⟨hrc, hlv⟩
    set pz : YoungTower R := h.towerMap^[k] ⟨z, ℓ, hℓz⟩
    set py : YoungTower R := h.towerMap^[k] ⟨y, ℓ, hℓy⟩
    have hRz_eq : R pz.baseProj = R py.baseProj := by
      rw [show pz.baseProj = f^[YoungTower.returnCount f h.one_le_R k ⟨z, ℓ, hℓz⟩] z from
          YoungTower.baseProj_map_iterate f h.one_le_R k ⟨z, ℓ, hℓz⟩,
        show py.baseProj = f^[YoungTower.returnCount f h.one_le_R k ⟨y, ℓ, hℓy⟩] y from
          YoungTower.baseProj_map_iterate f h.one_le_R k ⟨y, ℓ, hℓy⟩, hrc]
      exact hReq _ ((YoungTower.returnCount_le f h.one_le_R k _).trans (Nat.le_of_succ_le hkN))
    have hlv_succ : (h.towerMap^[k + 1] ⟨z, ℓ, hℓz⟩).level =
        (h.towerMap^[k + 1] ⟨y, ℓ, hℓy⟩).level := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (h.towerMap pz).level = (h.towerMap py).level; rw [towerMap_def]
      by_cases hlt : pz.level + 1 < R pz.baseProj
      · have hlt' : py.level + 1 < R py.baseProj := by rwa [← hlv, ← hRz_eq]
        rw [YoungTower.map_of_lt f h.one_le_R hlt, YoungTower.map_of_lt f h.one_le_R hlt']
        simp [hlv]
      · have hlt' : ¬ py.level + 1 < R py.baseProj := by rwa [← hlv, ← hRz_eq]
        rw [YoungTower.map_of_not_lt f h.one_le_R hlt, YoungTower.map_of_not_lt f h.one_le_R hlt']
        rfl
    refine ⟨?_, hlv_succ⟩
    rw [YoungTower.returnCount_succ, YoungTower.returnCount_succ, hrc]
    rw [towerMap_def] at hlv_succ; rw [hlv_succ]

/-- Unstable-leaf orbit synchronization: if `z ∈ Wu y`, `ℓ < R y`, `1 ≤ s`, and
`((N + s + 1 : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar z) (πbar y)`, then `ℓ < R z` and for every
`k ≤ N`,
`dist (towerProj T (h.towerMap^[k] ⟨z, ℓ, hℓz⟩)) (towerProj T (h.towerMap^[k] ⟨y, ℓ, hℓy⟩)) ≤
  K ^ 2 * (1 + β₁⁻¹) * β₁ ^ s`. -/
theorem dist_towerProj_map_iterate_unstable_le
    (h : IsHyperbolicYoungTower T Λ Ws Wu R f ν πbar fbar m νbar P β₁ K)
    {z y : Λ} {ℓ N s : ℕ} (hwu : z ∈ Wu y) (hℓy : ℓ < R y) (hs : 1 ≤ s)
    (hsep : ((N + s + 1 : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar z) (πbar y))
    (hℓz : ℓ < R z := by
      have h0 := h.roof_iterate_eq_of_le_separationTime
        ((Nat.cast_le.mpr (by omega : N + 1 ≤ N + s + 1)).trans hsep) 0 (Nat.zero_le N)
      simpa [h0] using hℓy) :
    ∀ k ≤ N,
      dist (towerProj T (h.towerMap^[k] ⟨z, ℓ, hℓz⟩))
          (towerProj T (h.towerMap^[k] ⟨y, ℓ, hℓy⟩)) ≤
        K ^ 2 * (1 + β₁⁻¹) * β₁ ^ s := by
  have hReq : ∀ i ≤ N, R (f^[i] z) = R (f^[i] y) :=
    h.roof_iterate_eq_of_le_separationTime
      ((Nat.cast_le.mpr (by omega : N + 1 ≤ N + s + 1)).trans hsep)
  have hsep_symm : ((N + s + 1 : ℕ) : ℕ∞) ≤ separationTime fbar P (πbar y) (πbar z) := by
    rwa [separationTime_symm]
  intro k hkN
  rcases h.sync_returnCount_and_level_of_roof_eq hℓz hℓy hReq k hkN with ⟨hrc, hlv⟩
  set i := YoungTower.returnCount f h.one_le_R k ⟨y, ℓ, hℓy⟩
  have hiN : i ≤ N := (YoungTower.returnCount_le f h.one_le_R k _).trans hkN
  have hbz : (h.towerMap^[k] ⟨z, ℓ, hℓz⟩).baseProj = f^[i] z := by
    rw [towerMap_def, YoungTower.baseProj_map_iterate, hrc]
  have hby : (h.towerMap^[k] ⟨y, ℓ, hℓy⟩).baseProj = f^[i] y :=
    YoungTower.baseProj_map_iterate f h.one_le_R k ⟨y, ℓ, hℓy⟩
  have hℓle : (h.towerMap^[k] ⟨y, ℓ, hℓy⟩).level ≤ min (R (f^[i] z)) (R (f^[i] y)) :=
    le_min (hlv ▸ hbz ▸ (h.towerMap^[k] ⟨z, ℓ, hℓz⟩).level_lt).le
      (hby ▸ (h.towerMap^[k] ⟨y, ℓ, hℓy⟩).level_lt).le
  have h1 : dist ((f^[i] z : Λ) : M) ((f^[i] y : Λ) : M) ≤ K * β₁ ^ s :=
    h.unstable_contract hwu i s
      ((Nat.cast_le.mpr (by omega : i + s ≤ N + s + 1)).trans hsep_symm)
  have h2 : dist ((f (f^[i] z) : Λ) : M) ((f (f^[i] y) : Λ) : M) ≤ K * β₁ ^ (s - 1) := by
    rw [← Function.iterate_succ_apply' f i z, ← Function.iterate_succ_apply' f i y]
    exact h.unstable_contract hwu (i + 1) (s - 1)
      ((Nat.cast_le.mpr (by omega : (i + 1) + (s - 1) ≤ N + s + 1)).trans hsep_symm)
  have hpow : β₁ ^ (s - 1) = β₁⁻¹ * β₁ ^ s := by
    have hβ0 : β₁ ≠ 0 := h.gibbsMarkov.beta_pos.ne'
    calc β₁ ^ (s - 1) = β₁⁻¹ * (β₁ * β₁ ^ (s - 1)) := by field_simp [hβ0]
      _ = β₁⁻¹ * β₁ ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  rw [towerProj_def, towerProj_def, hlv, hbz, hby]
  calc dist (T^[(h.towerMap^[k] ⟨y, ℓ, hℓy⟩).level] ((f^[i] z : Λ) : M))
          (T^[(h.towerMap^[k] ⟨y, ℓ, hℓy⟩).level] ((f^[i] y : Λ) : M))
      ≤ K * (dist ((f^[i] z : Λ) : M) ((f^[i] y : Λ) : M) +
          dist ((f (f^[i] z) : Λ) : M) ((f (f^[i] y) : Λ) : M)) :=
        h.excursion_lip (f^[i] z) (f^[i] y) _ hℓle
    _ ≤ K * (K * β₁ ^ s + K * β₁ ^ (s - 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by linarith [h.one_le_K])
    _ = K ^ 2 * (1 + β₁⁻¹) * β₁ ^ s := by rw [hpow]; ring

end IsHyperbolicYoungTower

end HyperbolicYoungTower

end Dynamics

end

module

public import PaperLib.Probability.RandomWalk.GraphHeatKernel.KilledGreenResistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Probability.RandomWalk.ElectricalNetwork.CutSetLaws
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reversible Graph Heat Kernels, Bipartite-Safe Nash Energy Drop, and Polynomial Decay

Following T. Kumagai and J. Misumi (*J. Theoret. Probab.* **21**, 2008, 910–935, Proposition 3.2)
and M. T. Barlow, T. Coulhon, and T. Kumagai (*Comm. Pure Appl. Math.* **58**, 2005, 1649–1677),
this module develops the discrete-time simple random walk heat kernel `graphHeatKernel` on a
locally finite simple graph `H : SimpleGraph α`, proves the Khaśminskii survival lower bound and
Cauchy–Schwarz return-probability lower bound, and proves the quenched polynomial heat-kernel upper
bound via bipartite-safe `(q_s + q_{s+1}) / 2` Dirichlet energy decrease and Nash–resistance
convexity telescoping:

1. **Unkilled graph heat kernel, light-cone balls, Khaśminskii survival, and Cauchy–Schwarz lower
   bound**: `PaperLib.ProbabilityTheory.graphHeatKernel`,
   `PaperLib.ProbabilityTheory.walkBall`, `killedExitTime_survival_lower_bound`,
   `graphHeatKernel_even_pos`, `killedGraphProb_le_graphHeatKernel`, and
   `graphHeatKernel_two_mul_ge_of_killed`.
2. **Bipartite-safe `(q_s + q_{s+1}) / 2` Dirichlet energy decrease and Nash–resistance convexity
   telescope**: `graphHeatKernel_two_mul_upper_of_growth`.
-/

public section
noncomputable section

open Filter ProbabilityTheory SimpleGraph Topology
open scoped BigOperators ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section DefinitionsAndProducers

/-- `t`-step transition probability of the simple random walk on a locally finite simple graph `H`
(staying in place at isolated vertices). -/
@[expose] def graphHeatKernel {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] : ℕ → α → α → ℝ
  | 0, x, y => if x = y then 1 else 0
  | t + 1, x, y =>
      let N := H.neighborFinset x
      if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel H t z y
      else if x = y then 1 else 0

/-- Initial value of `graphHeatKernel` at `t = 0`. -/
@[simp]
theorem graphHeatKernel_zero {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (x y : α) :
    graphHeatKernel H 0 x y = if x = y then 1 else 0 := rfl

/-- One-step recursion for `graphHeatKernel` at `t + 1`. -/
theorem graphHeatKernel_succ {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (t : ℕ) (x y : α) :
    graphHeatKernel H (t + 1) x y =
      if (H.neighborFinset x).Nonempty then
        ((H.neighborFinset x).card : ℝ)⁻¹ * ∑ z ∈ H.neighborFinset x, graphHeatKernel H t z y
      else if x = y then 1 else 0 := rfl

/-- Combinatorial `t`-step light-cone finset around `x₀` in `H`. -/
@[expose] def walkBall {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (x₀ : α) : ℕ → Finset α
  | 0 => {x₀}
  | t + 1 => walkBall H x₀ t ∪ (walkBall H x₀ t).biUnion (fun x ↦ H.neighborFinset x)

/-- Initial `0`-step light-cone finset around `x₀`. -/
@[simp]
theorem walkBall_zero {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (x₀ : α) : walkBall H x₀ 0 = {x₀} := rfl

/-- One-step recursion for `walkBall`. -/
theorem walkBall_succ {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    [∀ x, Fintype (H.neighborSet x)] (x₀ : α) (t : ℕ) :
    walkBall H x₀ (t + 1) =
      walkBall H x₀ t ∪ (walkBall H x₀ t).biUnion (fun x ↦ H.neighborFinset x) := rfl

/-- On `⊤ : SimpleGraph (Fin 2)`, even-time return probabilities equal `1` and odd-time return
probabilities vanish. -/
theorem graphHeatKernel_top_fin_two_even (t : ℕ) :
    graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * t) 0 0 = 1 ∧
      graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * t + 1) 0 0 = 0 := by
  have hsub0 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_singleton]
    fin_cases z
    · simp
    · simp
  have hsub1 : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0} := by
    ext z
    rw [mem_neighborFinset, Finset.mem_singleton]
    fin_cases z
    · simp
    · simp
  have hne0 : ((⊤ : SimpleGraph (Fin 2)).neighborFinset 0).Nonempty :=
    hsub0 ▸ Finset.singleton_nonempty 1
  have hne1 : ((⊤ : SimpleGraph (Fin 2)).neighborFinset 1).Nonempty :=
    hsub1 ▸ Finset.singleton_nonempty 0
  have hpair : ∀ k : ℕ,
      (graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * k) 0 0 = 1 ∧
        graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * k) 1 0 = 0) ∧
      (graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * k + 1) 0 0 = 0 ∧
        graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * k + 1) 1 0 = 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨by simp [graphHeatKernel], by simp [graphHeatKernel]⟩, ⟨?_, ?_⟩⟩
      · change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 0
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ 0 z 0
          else if (0 : Fin 2) = 0 then 1 else 0) = 0
        rw [ite_eq_left hne0, hsub0, Finset.sum_singleton]
        simp [graphHeatKernel]
      · change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 1
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ 0 z 0
          else if (1 : Fin 2) = 0 then 1 else 0) = 1
        rw [ite_eq_left hne1, hsub1, Finset.sum_singleton]
        simp [graphHeatKernel]
    | succ k ih =>
      have h2k2_0 : graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * (k + 1)) 0 0 = 1 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 0
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ (2 * k + 1) z 0
          else if (0 : Fin 2) = 0 then 1 else 0) = 1
        rw [ite_eq_left hne0, hsub0, Finset.sum_singleton, ih.2.2]
        simp
      have h2k2_1 : graphHeatKernel (⊤ : SimpleGraph (Fin 2)) (2 * (k + 1)) 1 0 = 0 := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 1
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ (2 * k + 1) z 0
          else if (1 : Fin 2) = 0 then 1 else 0) = 0
        rw [ite_eq_left hne1, hsub1, Finset.sum_singleton, ih.2.1, mul_zero]
      refine ⟨⟨h2k2_0, h2k2_1⟩, ⟨?_, ?_⟩⟩
      · change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 0
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ (2 * (k + 1)) z 0
          else if (0 : Fin 2) = 0 then 1 else 0) = 0
        rw [ite_eq_left hne0, hsub0, Finset.sum_singleton, h2k2_1, mul_zero]
      · change (let N := (⊤ : SimpleGraph (Fin 2)).neighborFinset 1
          if N.Nonempty then (N.card : ℝ)⁻¹ * ∑ z ∈ N, graphHeatKernel ⊤ (2 * (k + 1)) z 0
          else if (1 : Fin 2) = 0 then 1 else 0) = 1
        rw [ite_eq_left hne1, hsub1, Finset.sum_singleton, h2k2_0]
        simp
  exact ⟨(hpair t).1.1, (hpair t).2.1⟩

/-- On `⊤ : SimpleGraph (Fin 2)`, the `1`-step light cone around `0` covers `Finset.univ`. -/
theorem walkBall_top_fin_two_one :
    walkBall (⊤ : SimpleGraph (Fin 2)) 0 1 = Finset.univ := by
  ext z
  simp only [walkBall, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
    mem_neighborFinset, Finset.mem_univ, iff_true]
  fin_cases z
  · exact Or.inl rfl
  · refine Or.inr ⟨0, rfl, ?_⟩
    change (0 : Fin 2) ≠ 1
    norm_num

end DefinitionsAndProducers

section LightConeAndLowerBound

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

/-- **Khaśminskii survival lower bound**: if every `z ∈ C₀ ∩ S` has point-to-point resistance at
most `R_p2p` from `x₀` in some induced finite box `S'' ⊇ S'`, then for all `t : ℕ`,
`(killedExitTime H S x₀).toReal - t ≤ 2 * D * |C₀ ∩ S| * (R_p2p + R_box(x₀)) * p_surv(t, x₀)`. -/
theorem killedExitTime_survival_lower_bound {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    {S S' : Finset α} (hSS' : S ⊆ S')
    (hstep : ∀ u ∈ S, H.Reachable x₀ u → ∀ w, H.Adj u w → w ∈ S')
    (hx₀S : x₀ ∈ S) {R_p2p : ℝ}
    (hp2p : ∀ (z : α) (hzS : z ∈ S), H.Reachable x₀ z →
      ∃ (S'' : Finset α) (hS'S'' : S' ⊆ S''),
        (H.induce (S'' : Set α)).Reachable ⟨x₀, hS'S'' (hSS' hx₀S)⟩
          ⟨z, hS'S'' (hSS' hzS)⟩ ∧
        effectiveResistance (H.induce (S'' : Set α)).unitConductance
          ⟨x₀, hS'S'' (hSS' hx₀S)⟩ ⟨z, hS'S'' (hSS' hzS)⟩ ≤ R_p2p)
    (t : ℕ) :
    (killedExitTime H S x₀).toReal - (t : ℝ) ≤
      (2 * (D : ℝ) * (({w : α | H.Reachable x₀ w} ∩ (S : Set α)).ncard : ℝ) *
        (R_p2p + (effectiveConductance (H.induce (S' : Set α)).unitConductance
          {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹)) *
        (∑ y ∈ S, killedGraphProb H S t x₀ y) := by
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  set R_box : ℝ := (effectiveConductance (H.induce (S' : Set α)).unitConductance
    {⟨x₀, hSS' hx₀S⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹
  let p_surv : ℕ → α → ℝ := fun s z ↦ ∑ y ∈ S, killedGraphProb H S s z y
  have hsum_x₀ := summable_sum_killedGraphProb H hD hinf hdeg S x₀ hx₀R
  have hnn_x₀ : ∀ s : ℕ, 0 ≤ p_surv s x₀ :=
    fun s ↦ Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S s x₀ y
  have hexit_eq : (killedExitTime H S x₀).toReal =
      (∑ r ∈ Finset.range t, p_surv r x₀) + ∑' s : ℕ, p_surv (s + t) x₀ := by
    rw [killedExitTime_def, ← ENNReal.ofReal_tsum_of_nonneg hnn_x₀ hsum_x₀,
      ENNReal.toReal_ofReal (tsum_nonneg hnn_x₀),
      ← hsum_x₀.sum_add_tsum_nat_add t]
  have hhead_le : ∑ r ∈ Finset.range t, p_surv r x₀ ≤ (t : ℝ) := by
    calc ∑ r ∈ Finset.range t, p_surv r x₀
        ≤ ∑ _r ∈ Finset.range t, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ sum_killedGraphProb_le_one H S r x₀
      _ = (t : ℝ) := by simp
  have htail_eq : ∑' s : ℕ, p_surv (s + t) x₀ =
      ∑ z ∈ S, killedGraphProb H S t x₀ z * (∑' s : ℕ, p_surv s z) := by
    have hterm : (fun s : ℕ ↦ p_surv (s + t) x₀) =
        fun s ↦ ∑ z ∈ S, killedGraphProb H S t x₀ z * p_surv s z := by
      ext s
      rw [Nat.add_comm s t]
      dsimp [p_surv]
      simp_rw [killedGraphProb_add H S t s x₀, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hterm, Summable.tsum_finsetSum]
    · exact Finset.sum_congr rfl fun _ _ ↦ tsum_mul_left
    · intro z _
      by_cases hzR : H.Reachable x₀ z
      · exact (summable_sum_killedGraphProb H hD hinf hdeg S z hzR).mul_left _
      · have hz0 : (fun s : ℕ ↦ killedGraphProb H S t x₀ z * p_surv s z) = fun _ ↦ 0 :=
          funext fun s ↦ by rw [killedGraphProb_eq_zero_of_not_reachable H hx₀R hzR, zero_mul]
        rw [hz0]
        exact summable_zero
  let M_cap : ℝ := 2 * (D : ℝ) * (({w : α | H.Reachable x₀ w} ∩ (S : Set α)).ncard : ℝ) *
    (R_p2p + R_box)
  have htail_le : ∑ z ∈ S, killedGraphProb H S t x₀ z * (∑' s : ℕ, p_surv s z) ≤
      M_cap * p_surv t x₀ := by
    calc ∑ z ∈ S, killedGraphProb H S t x₀ z * (∑' s : ℕ, p_surv s z)
        ≤ ∑ z ∈ S, killedGraphProb H S t x₀ z * M_cap := by
          refine Finset.sum_le_sum fun z hzS ↦ ?_
          by_cases hzR : H.Reachable x₀ z
          · obtain ⟨S'', hS'S'', hreach'', hres_le⟩ := hp2p z hzS hzR
            have hsum_z := summable_sum_killedGraphProb H hD hinf hdeg S z hzR
            have hnn_z : ∀ s : ℕ, 0 ≤ p_surv s z :=
              fun s ↦ Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S s z y
            have htoReal_z : ∑' s : ℕ, p_surv s z = (killedExitTime H S z).toReal := by
              rw [killedExitTime_def, ← ENNReal.ofReal_tsum_of_nonneg hnn_z hsum_z,
                ENNReal.toReal_ofReal (tsum_nonneg hnn_z)]
            have hex_le := killedExitTime_toReal_le_mul_inv_conductance
              H hD hinf hdeg hSS' hstep hzS hzR
            have hRz₀ := inv_conductance_le_two_mul_add H hD hinf hdeg hSS' hS'S'' hstep
              hx₀S hzS hzR hreach''
            have hRz : (effectiveConductance (H.induce (S' : Set α)).unitConductance
                {⟨z, hSS' hzS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ ≤ 2 * (R_p2p + R_box) :=
              hRz₀.trans (by gcongr)
            have hcomb_z : ∑' s : ℕ, p_surv s z ≤ M_cap := by
              rw [htoReal_z]
              calc (killedExitTime H S z).toReal
                  ≤ (D : ℝ) * (({w : α | H.Reachable x₀ w} ∩ (S : Set α)).ncard : ℝ) *
                      (effectiveConductance (H.induce (S' : Set α)).unitConductance
                        {⟨z, hSS' hzS⟩} {v : ↥(S' : Set α) | v.1 ∉ S})⁻¹ := hex_le
                _ ≤ (D : ℝ) * (({w : α | H.Reachable x₀ w} ∩ (S : Set α)).ncard : ℝ) *
                      (2 * (R_p2p + R_box)) :=
                    mul_le_mul_of_nonneg_left hRz (by positivity)
                _ = M_cap := by ring
            exact mul_le_mul_of_nonneg_left hcomb_z (killedGraphProb_nonneg H S t x₀ z)
          · rw [killedGraphProb_eq_zero_of_not_reachable H hx₀R hzR, zero_mul, zero_mul]
      _ = M_cap * p_surv t x₀ := by rw [← Finset.sum_mul, mul_comm]
  linarith

/-- Nonnegativity of `graphHeatKernel`. -/
theorem graphHeatKernel_nonneg (t : ℕ) (x y : α) : 0 ≤ graphHeatKernel H t x y := by
  induction t generalizing x with
  | zero =>
    dsimp [graphHeatKernel]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ t ih =>
    dsimp [graphHeatKernel]
    split_ifs with hne hxy
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ ih z)
    · exact zero_le_one
    · exact le_rfl

private theorem mem_walkBall_self (x₀ : α) (t : ℕ) : x₀ ∈ walkBall H x₀ t := by
  induction t with
  | zero => exact Finset.mem_singleton_self x₀
  | succ t ih => exact Finset.mem_union_left _ ih

private theorem walkBall_mono (x₀ : α) {s t : ℕ} (hst : s ≤ t) :
    walkBall H x₀ s ⊆ walkBall H x₀ t :=
  Nat.le_induction (Finset.Subset.refl _) (fun _ _ ih ↦ ih.trans Finset.subset_union_left) t hst

private theorem neighbor_mem_walkBall_succ {x₀ x y : α} {t : ℕ}
    (hx : x ∈ walkBall H x₀ t) (hadj : H.Adj x y) :
    y ∈ walkBall H x₀ (t + 1) :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, (mem_neighborFinset H x y).mpr hadj⟩)

private theorem reachable_of_mem_walkBall {x₀ x : α} {t : ℕ} (hx : x ∈ walkBall H x₀ t) :
    H.Reachable x₀ x := by
  induction t generalizing x with
  | zero =>
    rcases Finset.mem_singleton.mp hx with rfl
    exact Reachable.refl x
  | succ t ih =>
    rw [walkBall, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx0 | ⟨z, hz, hadj⟩
    · exact ih hx0
    · exact (ih hz).trans ((mem_neighborFinset H z x).mp hadj).reachable

private theorem graphHeatKernel_eq_zero_of_notMem_walkBall {x₀ : α} :
    ∀ (t s : ℕ) {x y : α}, x ∈ walkBall H x₀ s → y ∉ walkBall H x₀ (s + t) →
      graphHeatKernel H t x y = 0 := by
  intro t
  induction t with
  | zero =>
    intro s x y hx hy
    rw [Nat.add_zero] at hy
    dsimp [graphHeatKernel]
    exact ite_eq_right fun hxy : x = y ↦ hy (hxy ▸ hx)
  | succ t ih =>
    intro s x y hx hy
    dsimp [graphHeatKernel]
    split_ifs with hne hxy
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz ↦ ?_)
      have hz_mem : z ∈ walkBall H x₀ (s + 1) :=
        neighbor_mem_walkBall_succ H hx ((mem_neighborFinset H x z).mp hz)
      have hy_not : y ∉ walkBall H x₀ ((s + 1) + t) := by
        rwa [show (s + 1) + t = s + (t + 1) by omega]
      exact ih (s + 1) hz_mem hy_not
    · subst hxy
      exact absurd (walkBall_mono H x₀ (Nat.le_add_right s (t + 1)) hx) hy
    · rfl

private theorem graphHeatKernel_eq_zero_of_not_reachable {x₀ x y : α}
    (hx : H.Reachable x₀ x) (hy : ¬ H.Reachable x₀ y) (t : ℕ) :
    graphHeatKernel H t x y = 0 := by
  induction t generalizing x with
  | zero =>
    dsimp [graphHeatKernel]
    exact ite_eq_right fun hxy : x = y ↦ hy (hxy ▸ hx)
  | succ t ih =>
    dsimp [graphHeatKernel]
    split_ifs with hne hxy
    · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun z hz ↦ ?_)
      exact ih (hx.trans ((mem_neighborFinset H x z).mp hz).reachable)
    · exact absurd (hxy ▸ hx) hy
    · rfl

private theorem graphHeatKernel_of_not_nonempty {x : α}
    (hne : ¬ (H.neighborFinset x).Nonempty) (t : ℕ) (y : α) :
    graphHeatKernel H t x y = if x = y then 1 else 0 := by
  induction t with
  | zero => rfl
  | succ t _ =>
    dsimp [graphHeatKernel]
    exact ite_eq_right hne

private theorem graphHeatKernel_add_on_finset {x₀ : α} (t s : ℕ) {x y : α}
    {r : ℕ} (hx : x ∈ walkBall H x₀ r) {W : Finset α}
    (hW : walkBall H x₀ (r + t) ⊆ W) :
    graphHeatKernel H (t + s) x y =
      ∑ z ∈ W, graphHeatKernel H t x z * graphHeatKernel H s z y := by
  induction t generalizing x r with
  | zero =>
    rw [zero_add]
    have hxW : x ∈ W := hW (by simpa using hx)
    rw [Finset.sum_eq_single x]
    · dsimp [graphHeatKernel]
      rw [ite_eq_left rfl, one_mul]
    · intro z _ hzx
      dsimp [graphHeatKernel]
      rw [ite_eq_right hzx.symm, zero_mul]
    · intro hxW'
      exact absurd hxW hxW'
  | succ t ih =>
    rw [Nat.succ_add]
    by_cases hne : (H.neighborFinset x).Nonempty
    · have hlhs : graphHeatKernel H (t + s + 1) x y =
          ((H.neighborFinset x).card : ℝ)⁻¹ *
            ∑ u ∈ H.neighborFinset x, graphHeatKernel H (t + s) u y := by
        dsimp [graphHeatKernel]
        exact ite_eq_left hne
      have hrhs_step : ∀ u ∈ H.neighborFinset x,
          graphHeatKernel H (t + s) u y =
            ∑ z ∈ W, graphHeatKernel H t u z * graphHeatKernel H s z y := by
        intro u hu
        have hu_ball : u ∈ walkBall H x₀ (r + 1) :=
          neighbor_mem_walkBall_succ H hx ((mem_neighborFinset H x u).mp hu)
        have hW' : walkBall H x₀ ((r + 1) + t) ⊆ W := by
          rwa [show (r + 1) + t = r + (t + 1) by omega]
        exact ih hu_ball hW'
      rw [hlhs, Finset.sum_congr rfl hrhs_step]
      have hcomm : ∑ u ∈ H.neighborFinset x, ∑ z ∈ W,
          graphHeatKernel H t u z * graphHeatKernel H s z y =
          ∑ z ∈ W, (∑ u ∈ H.neighborFinset x, graphHeatKernel H t u z) *
            graphHeatKernel H s z y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp [graphHeatKernel]
      rw [ite_eq_left hne, mul_assoc]
    · have hxW : x ∈ W := hW (walkBall_mono H x₀ (Nat.le_add_right r (t + 1)) hx)
      rw [Finset.sum_eq_single x]
      · rw [graphHeatKernel_of_not_nonempty H hne, graphHeatKernel_of_not_nonempty H hne,
          ite_eq_left rfl, one_mul, graphHeatKernel_of_not_nonempty H hne]
      · intro z _ hzx
        rw [graphHeatKernel_of_not_nonempty H hne, ite_eq_right hzx.symm, zero_mul]
      · intro hxW'
        exact absurd hxW hxW'

private theorem graphHeatKernel_detailed_balance {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (t : ℕ)
    {x y : α} (hx : H.Reachable x₀ x) (hy : H.Reachable x₀ y) :
    (H.degree x : ℝ) * graphHeatKernel H t x y =
      (H.degree y : ℝ) * graphHeatKernel H t y x := by
  have hone : ∀ {u v : α}, H.Reachable x₀ u → H.Reachable x₀ v →
      (H.degree u : ℝ) * graphHeatKernel H 1 u v =
        (H.degree v : ℝ) * graphHeatKernel H 1 v u := by
    intro u v hu hv
    have hdu : 1 ≤ H.degree u := degree_pos_of_reachable_infinite H hinf hu
    have hdv : 1 ≤ H.degree v := degree_pos_of_reachable_infinite H hinf hv
    have hneu : (H.neighborFinset u).Nonempty :=
      Finset.card_pos.mp ((card_neighborFinset_eq_degree H u).symm ▸ hdu)
    have hnev : (H.neighborFinset v).Nonempty :=
      Finset.card_pos.mp ((card_neighborFinset_eq_degree H v).symm ▸ hdv)
    have hdu_ne : (H.degree u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdv_ne : (H.degree v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [graphHeatKernel]
    rw [ite_eq_left hneu, ite_eq_left hnev,
      ← mul_assoc, mul_inv_cancel₀ hdu_ne, one_mul,
      ← mul_assoc, mul_inv_cancel₀ hdv_ne, one_mul]
    by_cases hadj : H.Adj u v
    · have huv : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr hadj
      have hvu : u ∈ H.neighborFinset v := (mem_neighborFinset H v u).mpr hadj.symm
      rw [Finset.sum_eq_single v, Finset.sum_eq_single u]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
      · intro z _ hzu
        exact ite_eq_right hzu
      · intro hu'
        exact absurd hvu hu'
      · intro z _ hzv
        exact ite_eq_right hzv
      · intro hv'
        exact absurd huv hv'
    · have huv : v ∉ H.neighborFinset u := fun h ↦ hadj ((mem_neighborFinset H u v).mp h)
      have hvu : u ∉ H.neighborFinset v :=
        fun h ↦ hadj ((mem_neighborFinset H v u).mp h).symm
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro z hz
        exact ite_eq_right fun hzu : z = u ↦ hvu (hzu ▸ hz)
      · intro z hz
        exact ite_eq_right fun hzv : z = v ↦ huv (hzv ▸ hz)
  induction t generalizing x y with
  | zero =>
    dsimp [graphHeatKernel]
    by_cases hxy : x = y
    · subst hxy
      rfl
    · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), mul_zero, mul_zero]
  | succ t ih =>
    let W : Finset α := walkBall H x (t + 1) ∪ walkBall H y (t + 1)
    have hxW : walkBall H x (0 + t) ⊆ W :=
      (walkBall_mono H x (by omega)).trans Finset.subset_union_left
    have hyW : walkBall H y (0 + 1) ⊆ W :=
      (walkBall_mono H y (by omega)).trans Finset.subset_union_right
    have hlhs := graphHeatKernel_add_on_finset H t 1 (mem_walkBall_self H x 0) hxW (y := y)
    have hrhs : graphHeatKernel H (t + 1) y x =
        ∑ z ∈ W, graphHeatKernel H 1 y z * graphHeatKernel H t z x := by
      rw [Nat.add_comm t 1]
      exact graphHeatKernel_add_on_finset H 1 t (mem_walkBall_self H y 0) hyW (y := x)
    rw [hlhs, hrhs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : H.Reachable x₀ z
    · calc (H.degree x : ℝ) * (graphHeatKernel H t x z * graphHeatKernel H 1 z y)
          = ((H.degree x : ℝ) * graphHeatKernel H t x z) * graphHeatKernel H 1 z y := by ring
        _ = ((H.degree z : ℝ) * graphHeatKernel H t z x) * graphHeatKernel H 1 z y := by
            rw [ih hx hz]
        _ = graphHeatKernel H t z x * ((H.degree z : ℝ) * graphHeatKernel H 1 z y) := by ring
        _ = graphHeatKernel H t z x * ((H.degree y : ℝ) * graphHeatKernel H 1 y z) := by
            rw [hone hz hy]
        _ = (H.degree y : ℝ) * (graphHeatKernel H 1 y z * graphHeatKernel H t z x) := by ring
    · rw [graphHeatKernel_eq_zero_of_not_reachable H hx hz,
        graphHeatKernel_eq_zero_of_not_reachable H hy hz]
      ring

private theorem sum_walkBall_graphHeatKernel_eq_one (x₀ : α) (t : ℕ) :
    ∑ y ∈ walkBall H x₀ t, graphHeatKernel H t x₀ y = 1 := by
  induction t with
  | zero =>
    rw [walkBall, Finset.sum_singleton]
    dsimp [graphHeatKernel]
    exact ite_eq_left rfl
  | succ t ih =>
    have hsub0 : walkBall H x₀ (0 + t) ⊆ walkBall H x₀ t := by rw [zero_add]
    rw [Finset.sum_congr rfl fun y _ ↦
        graphHeatKernel_add_on_finset H t 1 (mem_walkBall_self H x₀ 0) hsub0 (y := y),
      Finset.sum_comm]
    have hinner : ∀ z ∈ walkBall H x₀ t,
        ∑ y ∈ walkBall H x₀ (t + 1), graphHeatKernel H t x₀ z * graphHeatKernel H 1 z y =
          graphHeatKernel H t x₀ z := by
      intro z hz
      rw [← Finset.mul_sum]
      have h1 : ∑ y ∈ walkBall H x₀ (t + 1), graphHeatKernel H 1 z y = 1 := by
        dsimp [graphHeatKernel]
        by_cases hne : (H.neighborFinset z).Nonempty
        · simp_rw [ite_eq_left hne]
          rw [← Finset.mul_sum]
          have hsub : H.neighborFinset z ⊆ walkBall H x₀ (t + 1) :=
            fun y hy ↦ neighbor_mem_walkBall_succ H hz ((mem_neighborFinset H z y).mp hy)
          rw [← Finset.sum_subset hsub]
          · have hunit : ∀ y ∈ H.neighborFinset z,
                (∑ u ∈ H.neighborFinset z, if u = y then (1 : ℝ) else 0) = 1 := fun y hy ↦ by
              rw [Finset.sum_ite_eq', ite_eq_left hy]
            rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_neighborFinset_eq_degree H z, inv_mul_cancel₀
                (Nat.cast_ne_zero.mpr ((card_neighborFinset_eq_degree H z) ▸ hne.card_pos.ne'))]
          · intro y _ hy_not
            exact Finset.sum_eq_zero fun u hu ↦ ite_eq_right fun huy : u = y ↦ hy_not (huy ▸ hu)
        · simp_rw [ite_eq_right hne]
          have hz' : z ∈ walkBall H x₀ (t + 1) := walkBall_mono H x₀ (Nat.le_succ t) hz
          rw [Finset.sum_eq_single z]
          · exact ite_eq_left rfl
          · intro y _ hyz
            exact ite_eq_right hyz.symm
          · intro hz''
            exact absurd hz' hz''
      rw [h1, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact ih

/-- Strict positivity `0 < graphHeatKernel H (2 * t) x₀ x₀` on an infinite connected component. -/
theorem graphHeatKernel_even_pos {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (t : ℕ) :
    0 < graphHeatKernel H (2 * t) x₀ x₀ := by
  induction t with
  | zero =>
    dsimp [graphHeatKernel]
    rw [ite_eq_left rfl]
    exact zero_lt_one
  | succ t ih =>
    have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
    have hdx₀ : 1 ≤ H.degree x₀ := degree_pos_of_reachable_infinite H hinf hx₀R
    have hne₀ : (H.neighborFinset x₀).Nonempty :=
      Finset.card_pos.mp ((card_neighborFinset_eq_degree H x₀).symm ▸ hdx₀)
    have ⟨y, hyN⟩ := hne₀
    have hadj : H.Adj x₀ y := (mem_neighborFinset H x₀ y).mp hyN
    have hyR : H.Reachable x₀ y := hadj.reachable
    have hdy : 1 ≤ H.degree y := degree_pos_of_reachable_infinite H hinf hyR
    have hney : (H.neighborFinset y).Nonempty :=
      Finset.card_pos.mp ((card_neighborFinset_eq_degree H y).symm ▸ hdy)
    have hx₀Ny : x₀ ∈ H.neighborFinset y := (mem_neighborFinset H y x₀).mpr hadj.symm
    have hstep1 : 0 < graphHeatKernel H (2 * t + 1) y x₀ := by
      dsimp [graphHeatKernel]
      rw [ite_eq_left hney]
      exact mul_pos (by positivity) (lt_of_lt_of_le ih
        (Finset.single_le_sum (fun z _ ↦ graphHeatKernel_nonneg H (2 * t) z x₀) hx₀Ny))
    rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega]
    dsimp [graphHeatKernel]
    rw [ite_eq_left hne₀]
    exact mul_pos (by positivity) (lt_of_lt_of_le hstep1
      (Finset.single_le_sum (fun z _ ↦ graphHeatKernel_nonneg H (2 * t + 1) z x₀) hyN))

/-- Pointwise domination `killedGraphProb H S t x y ≤ graphHeatKernel H t x y`. -/
theorem killedGraphProb_le_graphHeatKernel (S : Finset α) (t : ℕ) (x y : α) :
    killedGraphProb H S t x y ≤ graphHeatKernel H t x y := by
  induction t generalizing x with
  | zero =>
    rw [killedGraphProb_zero, graphHeatKernel_zero]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd h1.2 h2
    · exact zero_le_one
    · exact le_rfl
  | succ t ih =>
    by_cases hxS : x ∈ S
    · rw [killedGraphProb_succ, graphHeatKernel_succ, ite_eq_left hxS]
      split_ifs with hne hxy
      · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ih z) (by positivity)
      · exact le_rfl
      · exact le_rfl
    · rw [killedGraphProb_succ, ite_eq_right hxS]
      exact graphHeatKernel_nonneg H (t + 1) x y

/-- **Cauchy–Schwarz heat-kernel lower bound from killed survival probability**:
`(∑ y ∈ S, killedGraphProb H S t x₀ y) ^ 2 ≤ D * |C₀ ∩ S| * graphHeatKernel H (2 * t) x₀ x₀`. -/
theorem graphHeatKernel_two_mul_ge_of_killed {x₀ : α} {D : ℕ}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (S : Finset α) (t : ℕ) :
    (∑ y ∈ S, killedGraphProb H S t x₀ y) ^ 2 ≤
      (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) *
        graphHeatKernel H (2 * t) x₀ x₀ := by
  classical
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  have hdx₀_pos : (0 : ℝ) < (H.degree x₀ : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hx₀R)
  have hdx₀_ge : (1 : ℝ) ≤ (H.degree x₀ : ℝ) :=
    Nat.one_le_cast.mpr (degree_pos_of_reachable_infinite H hinf hx₀R)
  let S₀ : Finset α := S.filter (fun y ↦ H.Reachable x₀ y)
  have hsurv_le : ∑ y ∈ S, killedGraphProb H S t x₀ y ≤
      ∑ y ∈ S₀, graphHeatKernel H t x₀ y := by
    have hfilt : ∑ y ∈ S, killedGraphProb H S t x₀ y =
        ∑ y ∈ S₀, killedGraphProb H S t x₀ y := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyR : H.Reachable x₀ y
      · exact (ite_eq_left hyR).symm
      · rw [ite_eq_right hyR]
        exact killedGraphProb_eq_zero_of_not_reachable H hx₀R hyR S t
    rw [hfilt]
    exact Finset.sum_le_sum fun y _ ↦ killedGraphProb_le_graphHeatKernel H S t x₀ y
  let f : α → ℝ := fun y ↦ Real.sqrt (H.degree y : ℝ)
  let g : α → ℝ := fun y ↦ graphHeatKernel H t x₀ y / Real.sqrt (H.degree y : ℝ)
  have hfg : ∀ y ∈ S₀, f y * g y = graphHeatKernel H t x₀ y := fun y hy ↦ by
    have hyR : H.Reachable x₀ y := (Finset.mem_filter.mp hy).2
    have hdy_pos : (0 : ℝ) < (H.degree y : ℝ) :=
      Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hyR)
    exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hdy_pos)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S₀ f g
  rw [Finset.sum_congr rfl hfg] at hcs
  have hf_sq : ∑ y ∈ S₀, (f y) ^ 2 ≤
      (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) := by
    have h1 : ∀ y ∈ S₀, (f y) ^ 2 ≤ (D : ℝ) := fun y hy ↦ by
      dsimp [f]
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact_mod_cast hdeg y (Finset.mem_filter.mp hy).2
    have hncard : (S₀.card : ℝ) = (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) := by
      have hcoe : (S₀ : Set α) = {z : α | H.Reachable x₀ z} ∩ (S : Set α) := by
        ext z
        simp [S₀, Set.mem_inter_iff, and_comm]
      rw [← hcoe, Set.ncard_coe_finset]
    calc ∑ y ∈ S₀, (f y) ^ 2
        ≤ ∑ _y ∈ S₀, (D : ℝ) := Finset.sum_le_sum h1
      _ = (S₀.card : ℝ) * (D : ℝ) := by simp
      _ = (D : ℝ) * (({z : α | H.Reachable x₀ z} ∩ (S : Set α)).ncard : ℝ) := by
          rw [hncard, mul_comm]
  have hg_sq : ∑ y ∈ S₀, (g y) ^ 2 ≤ graphHeatKernel H (2 * t) x₀ x₀ := by
    let W : Finset α := S₀ ∪ walkBall H x₀ t
    have hballW : walkBall H x₀ (0 + t) ⊆ W := by simpa using Finset.subset_union_right
    have hck := graphHeatKernel_add_on_finset H t t (mem_walkBall_self H x₀ 0) hballW (y := x₀)
    rw [show t + t = 2 * t by omega] at hck
    have hterm_eq : ∀ y ∈ S₀, (g y) ^ 2 ≤
        graphHeatKernel H t x₀ y * graphHeatKernel H t y x₀ := fun y hy ↦ by
      have hyR : H.Reachable x₀ y := (Finset.mem_filter.mp hy).2
      have hdy_pos : (0 : ℝ) < (H.degree y : ℝ) :=
        Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hyR)
      have hdb := graphHeatKernel_detailed_balance H hinf t hx₀R hyR
      dsimp [g]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have heq_db : (graphHeatKernel H t x₀ y) ^ 2 / (H.degree y : ℝ) =
          (graphHeatKernel H t x₀ y * graphHeatKernel H t y x₀) / (H.degree x₀ : ℝ) := by
        rw [div_eq_div_iff hdy_pos.ne' hdx₀_pos.ne']
        calc (graphHeatKernel H t x₀ y) ^ 2 * (H.degree x₀ : ℝ)
            = graphHeatKernel H t x₀ y * ((H.degree x₀ : ℝ) * graphHeatKernel H t x₀ y) := by ring
          _ = graphHeatKernel H t x₀ y * ((H.degree y : ℝ) * graphHeatKernel H t y x₀) := by
              rw [hdb]
          _ = graphHeatKernel H t x₀ y * graphHeatKernel H t y x₀ * (H.degree y : ℝ) := by ring
      rw [heq_db]
      exact div_le_self
        (mul_nonneg (graphHeatKernel_nonneg H t x₀ y) (graphHeatKernel_nonneg H t y x₀)) hdx₀_ge
    calc ∑ y ∈ S₀, (g y) ^ 2
        ≤ ∑ y ∈ S₀, graphHeatKernel H t x₀ y * graphHeatKernel H t y x₀ :=
          Finset.sum_le_sum hterm_eq
      _ ≤ ∑ y ∈ W, graphHeatKernel H t x₀ y * graphHeatKernel H t y x₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun y _ _ ↦ mul_nonneg (graphHeatKernel_nonneg H t x₀ y)
              (graphHeatKernel_nonneg H t y x₀))
      _ = graphHeatKernel H (2 * t) x₀ x₀ := hck.symm
  have hsurv_nn : 0 ≤ ∑ y ∈ S, killedGraphProb H S t x₀ y :=
    Finset.sum_nonneg fun y _ ↦ killedGraphProb_nonneg H S t x₀ y
  have hsq_le : (∑ y ∈ S, killedGraphProb H S t x₀ y) ^ 2 ≤
      (∑ y ∈ S₀, graphHeatKernel H t x₀ y) ^ 2 :=
    pow_le_pow_left₀ hsurv_nn hsurv_le 2
  have hsum_g_nn : 0 ≤ ∑ y ∈ S₀, (g y) ^ 2 := Finset.sum_nonneg fun y _ ↦ sq_nonneg (g y)
  exact hsq_le.trans (hcs.trans (mul_le_mul hf_sq hg_sq hsum_g_nn (by positivity)))

end LightConeAndLowerBound

section NashTelescopeUpperBound

private theorem rpow_neg_sub_ge_of_le {a b p : ℝ} (hb : 0 < b) (hba : b ≤ a) (hp : 0 < p) :
    p * a ^ (-p - 1) * (a - b) ≤ b ^ (-p) - a ^ (-p) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let t : ℝ := b / a
  have ht_pos : 0 < t := div_pos hb ha
  let x : ℝ := -Real.log t
  have hexp_neg : Real.exp (-x) = t := by
    dsimp [x]
    rw [neg_neg]
    exact Real.exp_log ht_pos
  have hexp_px : Real.exp (p * x) = t ^ (-p) := by
    rw [Real.rpow_def_of_pos ht_pos]
    dsimp [x]
    congr 1
    ring
  have h1 : 1 - t ≤ x := by linarith [Real.add_one_le_exp (-x), hexp_neg]
  have h2 : p * x ≤ t ^ (-p) - 1 := by linarith [Real.add_one_le_exp (p * x), hexp_px]
  have h3 : p * (1 - t) ≤ t ^ (-p) - 1 := (mul_le_mul_of_nonneg_left h1 hp.le).trans h2
  have hap_pos : 0 < a ^ (-p) := Real.rpow_pos_of_pos ha (-p)
  have hm := mul_le_mul_of_nonneg_left h3 hap_pos.le
  have hL : a ^ (-p) * (p * (1 - t)) = p * a ^ (-p - 1) * (a - b) := by
    have hpow1 : a ^ (-p - 1) * a = a ^ (-p) := by
      have h := Real.rpow_add_one ha.ne' (-p - 1)
      rw [show -p - 1 + 1 = -p by ring] at h
      exact h.symm
    dsimp [t]
    calc a ^ (-p) * (p * (1 - b / a))
        = p * (a ^ (-p - 1) * a) * ((a - b) / a) := by
          rw [hpow1, one_sub_div ha.ne']
          ring
      _ = p * a ^ (-p - 1) * (a * ((a - b) / a)) := by ring
      _ = p * a ^ (-p - 1) * (a - b) := by rw [mul_div_cancel₀ _ ha.ne']
  have hR : a ^ (-p) * (t ^ (-p) - 1) = b ^ (-p) - a ^ (-p) := by
    dsimp [t]
    rw [mul_sub, mul_one, Real.div_rpow hb.le ha.le, mul_div_cancel₀ _ hap_pos.ne']
  linarith

variable {α : Type*} [DecidableEq α] (H : SimpleGraph α) [∀ x, Fintype (H.neighborSet x)]

private def normHeat (x₀ : α) (s : ℕ) (z : α) : ℝ := by
  classical
  exact if H.Reachable x₀ z then graphHeatKernel H s x₀ z / (H.degree z : ℝ) else 0

private theorem normHeat_nonneg (x₀ : α) (s : ℕ) (z : α) : 0 ≤ normHeat H x₀ s z := by
  classical
  dsimp [normHeat]
  split_ifs
  · exact div_nonneg (graphHeatKernel_nonneg H s x₀ z) (Nat.cast_nonneg _)
  · exact le_rfl

private theorem normHeat_eq_zero_of_notMem_walkBall {x₀ : α} {s : ℕ} {z : α}
    (hz : z ∉ walkBall H x₀ s) : normHeat H x₀ s z = 0 := by
  classical
  dsimp [normHeat]
  split_ifs with hzR
  · have h0 := graphHeatKernel_eq_zero_of_notMem_walkBall H s 0
      (mem_walkBall_self H x₀ 0) (by simpa using hz)
    rw [h0, zero_div]
  · rfl

private theorem sum_neighbors_normHeat {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (s : ℕ) {z : α} (hzR : H.Reachable x₀ z) :
    ∑ w ∈ H.neighborFinset z, normHeat H x₀ s w =
      (H.degree z : ℝ) * normHeat H x₀ (s + 1) z := by
  classical
  have hdz_pos : 1 ≤ H.degree z := degree_pos_of_reachable_infinite H hinf hzR
  have hnez : (H.neighborFinset z).Nonempty :=
    Finset.card_pos.mp ((card_neighborFinset_eq_degree H z).symm ▸ hdz_pos)
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  have hdx₀_pos : 1 ≤ H.degree x₀ := degree_pos_of_reachable_infinite H hinf hx₀R
  have hdx₀_ne : (H.degree x₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdz_ne : (H.degree z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrhs : (H.degree z : ℝ) * normHeat H x₀ (s + 1) z =
      ((H.degree z : ℝ) * graphHeatKernel H (s + 1) z x₀) / (H.degree x₀ : ℝ) := by
    dsimp [normHeat]
    rw [ite_eq_left hzR, mul_div_cancel₀ _ hdz_ne, eq_div_iff hdx₀_ne]
    linarith [graphHeatKernel_detailed_balance H hinf (s + 1) hx₀R hzR]
  have hstep_z : (H.degree z : ℝ) * graphHeatKernel H (s + 1) z x₀ =
      ∑ w ∈ H.neighborFinset z, graphHeatKernel H s w x₀ := by
    dsimp [graphHeatKernel]
    rw [ite_eq_left hnez, mul_inv_cancel_left₀ hdz_ne]
  rw [hrhs, hstep_z, Finset.sum_div]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hwR : H.Reachable x₀ w := hzR.trans ((mem_neighborFinset H z w).mp hw).reachable
  have hdw_pos : 1 ≤ H.degree w := degree_pos_of_reachable_infinite H hinf hwR
  have hdw_ne : (H.degree w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp [normHeat]
  rw [ite_eq_left hwR, div_eq_div_iff hdw_ne hdx₀_ne]
  linarith [graphHeatKernel_detailed_balance H hinf s hx₀R hwR]

private theorem sum_deg_normHeat_eq_one {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (s : ℕ) {W : Finset α}
    (hW : walkBall H x₀ s ⊆ W) :
    ∑ z ∈ W, (H.degree z : ℝ) * normHeat H x₀ s z = 1 := by
  classical
  rw [← Finset.sum_subset hW]
  · rw [← sum_walkBall_graphHeatKernel_eq_one H x₀ s]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzR : H.Reachable x₀ z := reachable_of_mem_walkBall H hz
    have hdz_pos : 1 ≤ H.degree z := degree_pos_of_reachable_infinite H hinf hzR
    have hdz_ne : (H.degree z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [normHeat]
    rw [ite_eq_left hzR, mul_div_cancel₀ _ hdz_ne]
  · intro z _ hz_not
    rw [normHeat_eq_zero_of_notMem_walkBall H hz_not, mul_zero]

private theorem normHeat_inner_eq {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (s r : ℕ) {W : Finset α}
    (hW : walkBall H x₀ s ⊆ W) :
    ∑ z ∈ W, (H.degree z : ℝ) * normHeat H x₀ s z * normHeat H x₀ r z =
      normHeat H x₀ (s + r) x₀ := by
  classical
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  have hdx₀_pos : 1 ≤ H.degree x₀ := degree_pos_of_reachable_infinite H hinf hx₀R
  have hdx₀_ne : (H.degree x₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hck := graphHeatKernel_add_on_finset H s r (mem_walkBall_self H x₀ 0)
    (by simpa using hW) (y := x₀)
  dsimp [normHeat]
  rw [ite_eq_left hx₀R, hck, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hzR : H.Reachable x₀ z
  · have hdz_pos : 1 ≤ H.degree z := degree_pos_of_reachable_infinite H hinf hzR
    have hdz_ne : (H.degree z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdb := graphHeatKernel_detailed_balance H hinf r hx₀R hzR
    rw [ite_eq_left hzR, ite_eq_left hzR]
    field_simp [hdz_ne, hdx₀_ne]
    linear_combination graphHeatKernel H s x₀ z * hdb
  · rw [ite_eq_right hzR, mul_zero, zero_mul,
      graphHeatKernel_eq_zero_of_not_reachable H hx₀R hzR s, zero_mul, zero_div]

private theorem normHeat_two_mul_anti {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (s : ℕ) :
    normHeat H x₀ (2 * s + 2) x₀ ≤ normHeat H x₀ (2 * s) x₀ := by
  classical
  let W₁ : Finset α := walkBall H x₀ (s + 1)
  let U : Finset α := walkBall H x₀ (s + 2)
  have hsU : walkBall H x₀ s ⊆ U := walkBall_mono H x₀ (by omega)
  have hlhs := (normHeat_inner_eq H hinf (s + 1) (s + 1) (Finset.Subset.refl W₁)).symm
  have hrhs := (normHeat_inner_eq H hinf s s hsU).symm
  rw [show (s + 1) + (s + 1) = 2 * s + 2 by omega] at hlhs
  rw [show s + s = 2 * s by omega] at hrhs
  rw [hlhs, hrhs]
  have hpt : ∀ z ∈ W₁,
      (H.degree z : ℝ) * normHeat H x₀ (s + 1) z * normHeat H x₀ (s + 1) z ≤
        ∑ w ∈ U, if H.Adj z w then normHeat H x₀ s w ^ 2 else 0 := by
    intro z hzW₁
    have hzR : H.Reachable x₀ z := reachable_of_mem_walkBall H hzW₁
    have hdz_pos : (0 : ℝ) < (H.degree z : ℝ) :=
      Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hzR)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (H.neighborFinset z)
      (fun _ ↦ (1 : ℝ)) (fun w ↦ normHeat H x₀ s w)
    simp only [one_mul, one_pow, Finset.sum_const, card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_one, sum_neighbors_normHeat H hinf s hzR] at hcs
    have h1 : (H.degree z : ℝ) * normHeat H x₀ (s + 1) z * normHeat H x₀ (s + 1) z ≤
        ∑ w ∈ H.neighborFinset z, normHeat H x₀ s w ^ 2 := by
      have hmul : (H.degree z : ℝ) *
          ((H.degree z : ℝ) * normHeat H x₀ (s + 1) z * normHeat H x₀ (s + 1) z) ≤
          (H.degree z : ℝ) * ∑ w ∈ H.neighborFinset z, normHeat H x₀ s w ^ 2 := by
        calc (H.degree z : ℝ) *
              ((H.degree z : ℝ) * normHeat H x₀ (s + 1) z * normHeat H x₀ (s + 1) z)
            = ((H.degree z : ℝ) * normHeat H x₀ (s + 1) z) ^ 2 := by ring
          _ ≤ (H.degree z : ℝ) * ∑ w ∈ H.neighborFinset z, normHeat H x₀ s w ^ 2 := hcs
      exact le_of_mul_le_mul_left hmul hdz_pos
    have h2 : ∑ w ∈ H.neighborFinset z, normHeat H x₀ s w ^ 2 =
        ∑ w ∈ U, if H.Adj z w then normHeat H x₀ s w ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      have hfilt : U.filter (fun w ↦ H.Adj z w) = H.neighborFinset z := by
        ext w
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨neighbor_mem_walkBall_succ H hzW₁ hadj, hadj⟩⟩
      rw [hfilt]
    exact h2 ▸ h1
  calc ∑ z ∈ W₁, (H.degree z : ℝ) * normHeat H x₀ (s + 1) z * normHeat H x₀ (s + 1) z
      ≤ ∑ z ∈ W₁, ∑ w ∈ U, (if H.Adj z w then normHeat H x₀ s w ^ 2 else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ w ∈ U, (∑ z ∈ W₁, if H.Adj z w then (1 : ℝ) else 0) * normHeat H x₀ s w ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        split_ifs
        · ring
        · ring
    _ ≤ ∑ w ∈ U, (H.degree w : ℝ) * normHeat H x₀ s w * normHeat H x₀ s w := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        by_cases hw_s : w ∈ walkBall H x₀ s
        · have hcnt : (∑ z ∈ W₁, if H.Adj z w then (1 : ℝ) else 0) = (H.degree w : ℝ) := by
            rw [← Finset.sum_filter]
            have hfilt : W₁.filter (fun z ↦ H.Adj z w) = H.neighborFinset w := by
              ext z
              simp only [Finset.mem_filter, mem_neighborFinset]
              exact ⟨fun h ↦ h.2.symm,
                fun hadj ↦ ⟨neighbor_mem_walkBall_succ H hw_s hadj, hadj.symm⟩⟩
            rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
          rw [hcnt]
          exact le_of_eq (by ring)
        · rw [normHeat_eq_zero_of_notMem_walkBall H hw_s]
          norm_num

private theorem networkEnergy_supported_walkBall {x₀ : α} (s : ℕ) {M : Finset α}
    (hM : walkBall H x₀ (s + 2) ⊆ M) {g : α → ℝ}
    (hg : ∀ z, z ∉ walkBall H x₀ (s + 1) → g z = 0) :
    networkEnergy (H.induce (M : Set α)).unitConductance (g ∘ Subtype.val) =
      ∑ x ∈ walkBall H x₀ (s + 2),
        ((H.degree x : ℝ) * g x ^ 2 - g x * ∑ y ∈ H.neighborFinset x, g y) := by
  classical
  let U := walkBall H x₀ (s + 2)
  set G_M : SimpleGraph ↥(M : Set α) := H.induce (M : Set α)
  let emb : ↥(M : Set α) ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  -- Step 1: reduce networkEnergy on M to double sum over x ∈ M, y ∈ M
  have h1 : networkEnergy G_M.unitConductance (g ∘ Subtype.val) =
      (1 / 2 : ℝ) * ∑ x ∈ M, ∑ y ∈ M, (if H.Adj x y then (g x - g y) ^ 2 else 0) := by
    have hmap : Finset.univ.map emb = M := by
      ext z
      simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ v.2, fun hz ↦ ⟨⟨z, hz⟩, rfl⟩⟩
    have h1a : ∑ u : ↥(M : Set α), ∑ v : ↥(M : Set α),
        (G_M.unitConductance u v : ℝ) * ((g ∘ Subtype.val) u - (g ∘ Subtype.val) v) ^ 2 =
        ∑ x ∈ Finset.univ.map emb, ∑ y ∈ Finset.univ.map emb,
          (if H.Adj x y then (g x - g y) ^ 2 else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp [emb]
      by_cases hadj : H.Adj u.1 v.1
      · rw [unitConductance_of_adj (induce_adj.mpr hadj), NNReal.coe_one, one_mul,
          ite_eq_left hadj]
      · rw [unitConductance_of_not_adj (fun h' ↦ hadj (induce_adj.mp h')), NNReal.coe_zero,
          zero_mul, ite_eq_right hadj]
    rw [networkEnergy_eq_half_sum_sq, h1a, hmap]
  -- Step 2: restrict x ∈ M, y ∈ M to x ∈ U, y ∈ H.neighborFinset x
  have h2 : ∑ x ∈ M, ∑ y ∈ M, (if H.Adj x y then (g x - g y) ^ 2 else 0) =
      ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 := by
    rw [← Finset.sum_subset hM]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      by_cases hx1 : x ∈ walkBall H x₀ (s + 1)
      · have hfilt : M.filter (fun y ↦ H.Adj x y) = H.neighborFinset x := by
          ext y
          simp only [Finset.mem_filter, mem_neighborFinset]
          exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨hM (neighbor_mem_walkBall_succ H hx1 hadj), hadj⟩⟩
        rw [hfilt]
      · rw [hg x hx1]
        have hsub_N : (M.filter fun y ↦ H.Adj x y) ⊆ H.neighborFinset x := by
          intro y hy
          exact (mem_neighborFinset H x y).mpr (Finset.mem_filter.mp hy).2
        rw [Finset.sum_subset hsub_N]
        intro y hyN hy_not
        have hy_not1 : y ∉ walkBall H x₀ (s + 1) := by
          intro hy1
          exact hy_not (Finset.mem_filter.mpr
            ⟨hM (walkBall_mono H x₀ (Nat.le_succ (s + 1)) hy1), (mem_neighborFinset H x y).mp hyN⟩)
        rw [hg y hy_not1, sub_self, sq, mul_zero]
    · intro x _ hx_notU
      have hx_not1 : x ∉ walkBall H x₀ (s + 1) :=
        fun hx1 ↦ hx_notU (walkBall_mono H x₀ (Nat.le_succ (s + 1)) hx1)
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hadj
      · have hy_not1 : y ∉ walkBall H x₀ (s + 1) :=
          fun hy1 ↦ hx_notU (neighbor_mem_walkBall_succ H hy1 hadj.symm)
        rw [hg x hx_not1, hg y hy_not1, sub_self, sq, mul_zero]
      · rfl
  -- Step 3: expand `(g x - g y)^2` and match neighbor-squared sum with `∑ y ∈ U, deg y * g y ^ 2`
  have hsymm_sq : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, g y ^ 2 =
      ∑ y ∈ U, (H.degree y : ℝ) * g y ^ 2 := by
    have hexp : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, g y ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, (if H.Adj x y then g y ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      have hsub_f : (U.filter fun y ↦ H.Adj x y) ⊆ H.neighborFinset x :=
        fun y hy ↦ (mem_neighborFinset H x y).mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_subset hsub_f]
      intro y _ hy_not
      have hy_not1 : y ∉ walkBall H x₀ (s + 1) := fun hy1 ↦
        hy_not (Finset.mem_filter.mpr
          ⟨walkBall_mono H x₀ (Nat.le_succ (s + 1)) hy1, (mem_neighborFinset H x y).mp ‹_›⟩)
      rw [hg y hy_not1, sq, mul_zero]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy1 : y ∈ walkBall H x₀ (s + 1)
    · rw [← Finset.sum_filter]
      have hfilt : U.filter (fun x ↦ H.Adj x y) = H.neighborFinset y := by
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2.symm, fun hadj ↦ ⟨neighbor_mem_walkBall_succ H hy1 hadj, hadj.symm⟩⟩
      rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    · rw [hg y hy1]
      simp
  rw [h1, h2]
  have hsplit_sq : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 =
      (∑ x ∈ U, (H.degree x : ℝ) * g x ^ 2 -
        2 * ∑ x ∈ U, g x * ∑ y ∈ H.neighborFinset x, g y) +
        ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, g y ^ 2 := by
    have hrow : ∀ x ∈ U, ∑ y ∈ H.neighborFinset x, (g x - g y) ^ 2 =
        ((H.degree x : ℝ) * g x ^ 2 - 2 * (g x * ∑ y ∈ H.neighborFinset x, g y)) +
          ∑ y ∈ H.neighborFinset x, g y ^ 2 := fun x _ ↦ by
      have hex : ∀ y ∈ H.neighborFinset x,
          (g x - g y) ^ 2 = (g x ^ 2 - 2 * (g x * g y)) + g y ^ 2 := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hex, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hsplit_sq, hsymm_sq, Finset.sum_sub_distrib]
  ring

private theorem two_mul_networkEnergy_avg_le {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (s : ℕ) {M : Finset α}
    (hM : walkBall H x₀ (s + 2) ⊆ M) :
    2 * networkEnergy (H.induce (M : Set α)).unitConductance
      (fun v : ↥(M : Set α) ↦ (normHeat H x₀ s v.1 + normHeat H x₀ (s + 1) v.1) / 2) ≤
      normHeat H x₀ (2 * s) x₀ - normHeat H x₀ (2 * s + 2) x₀ := by
  classical
  let U := walkBall H x₀ (s + 2)
  let u : α → ℝ := fun z ↦ (normHeat H x₀ s z + normHeat H x₀ (s + 1) z) / 2
  let d : α → ℝ := fun z ↦ normHeat H x₀ s z - normHeat H x₀ (s + 1) z
  have hu_supp : ∀ z, z ∉ walkBall H x₀ (s + 1) → u z = 0 := fun z hz ↦ by
    have hz0 : z ∉ walkBall H x₀ s := fun hs ↦ hz (walkBall_mono H x₀ (Nat.le_succ s) hs)
    dsimp [u]
    rw [normHeat_eq_zero_of_notMem_walkBall H hz0, normHeat_eq_zero_of_notMem_walkBall H hz]
    norm_num
  have hd_supp : ∀ z, z ∉ walkBall H x₀ (s + 1) → d z = 0 := fun z hz ↦ by
    have hz0 : z ∉ walkBall H x₀ s := fun hs ↦ hz (walkBall_mono H x₀ (Nat.le_succ s) hs)
    dsimp [d]
    rw [normHeat_eq_zero_of_notMem_walkBall H hz0, normHeat_eq_zero_of_notMem_walkBall H hz,
      sub_self]
  -- Evaluate `4 * E(u)`
  have hEu := networkEnergy_supported_walkBall H s hM hu_supp
  -- Plus-energy nonnegativity for `d`
  have hsymm_d : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, d y ^ 2 =
      ∑ y ∈ U, (H.degree y : ℝ) * d y ^ 2 := by
    -- Identical symmetry as in `networkEnergy_supported_walkBall` via `E(d)`:
    -- `(d x + d y)^2 + (d x - d y)^2 = 2 (d x ^ 2 + d y ^ 2)`!
    -- Even better: we don't even need `hsymm_d` if we compare `(d x + d y)^2` directly!
    have hexp : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, d y ^ 2 =
        ∑ x ∈ U, ∑ y ∈ U, (if H.Adj x y then d y ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_filter]
      have hsub_f : (U.filter fun y ↦ H.Adj x y) ⊆ H.neighborFinset x :=
        fun y hy ↦ (mem_neighborFinset H x y).mpr (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_subset hsub_f]
      intro y hyN hy_not
      have hy_not1 : y ∉ walkBall H x₀ (s + 1) := fun hy1 ↦
        hy_not (Finset.mem_filter.mpr
          ⟨walkBall_mono H x₀ (Nat.le_succ (s + 1)) hy1, (mem_neighborFinset H x y).mp hyN⟩)
      rw [hd_supp y hy_not1, sq, mul_zero]
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy1 : y ∈ walkBall H x₀ (s + 1)
    · rw [← Finset.sum_filter]
      have hfilt : U.filter (fun x ↦ H.Adj x y) = H.neighborFinset y := by
        ext x
        simp only [Finset.mem_filter, mem_neighborFinset]
        exact ⟨fun h ↦ h.2.symm, fun hadj ↦ ⟨neighbor_mem_walkBall_succ H hy1 hadj, hadj.symm⟩⟩
      rw [hfilt, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    · rw [hd_supp y hy1]
      simp
  have hplus_nn : 0 ≤ ∑ x ∈ U, ((H.degree x : ℝ) * d x ^ 2 +
      d x * ∑ y ∈ H.neighborFinset x, d y) := by
    have hsq_nn : 0 ≤ ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, (d x + d y) ^ 2 :=
      Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ sq_nonneg _
    have hsplit_d : ∑ x ∈ U, ∑ y ∈ H.neighborFinset x, (d x + d y) ^ 2 =
        2 * ∑ x ∈ U, ((H.degree x : ℝ) * d x ^ 2 + d x * ∑ y ∈ H.neighborFinset x, d y) := by
      have hrow : ∀ x ∈ U, ∑ y ∈ H.neighborFinset x, (d x + d y) ^ 2 =
          ((H.degree x : ℝ) * d x ^ 2 + 2 * (d x * ∑ y ∈ H.neighborFinset x, d y)) +
            ∑ y ∈ H.neighborFinset x, d y ^ 2 := fun x _ ↦ by
        have hex : ∀ y ∈ H.neighborFinset x,
            (d x + d y) ^ 2 = (d x ^ 2 + 2 * (d x * d y)) + d y ^ 2 := fun _ _ ↦ by ring
        rw [Finset.sum_congr rfl hex, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, hsymm_d]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    linarith
  have hident : 4 * ∑ x ∈ U, ((H.degree x : ℝ) * u x ^ 2 - u x * ∑ y ∈ H.neighborFinset x, u y) +
      ∑ x ∈ U, ((H.degree x : ℝ) * d x ^ 2 + d x * ∑ y ∈ H.neighborFinset x, d y) =
      2 * (∑ x ∈ U, (H.degree x : ℝ) * normHeat H x₀ s x * normHeat H x₀ s x -
        ∑ x ∈ U, (H.degree x : ℝ) * normHeat H x₀ s x * normHeat H x₀ (s + 2) x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hxU ↦ ?_
    have hxR : H.Reachable x₀ x := reachable_of_mem_walkBall H hxU
    have hsum_u : ∑ y ∈ H.neighborFinset x, u y =
        (H.degree x : ℝ) * (normHeat H x₀ (s + 1) x + normHeat H x₀ (s + 2) x) / 2 := by
      dsimp [u]
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_neighbors_normHeat H hinf s hxR, sum_neighbors_normHeat H hinf (s + 1) hxR]
      ring
    have hsum_d : ∑ y ∈ H.neighborFinset x, d y =
        (H.degree x : ℝ) * (normHeat H x₀ (s + 1) x - normHeat H x₀ (s + 2) x) := by
      dsimp [d]
      rw [Finset.sum_sub_distrib,
        sum_neighbors_normHeat H hinf s hxR, sum_neighbors_normHeat H hinf (s + 1) hxR]
      ring
    rw [hsum_u, hsum_d]
    dsimp [u, d]
    ring
  have hsU : walkBall H x₀ s ⊆ U := walkBall_mono H x₀ (by omega)
  have hinner_ss := normHeat_inner_eq H hinf s s hsU
  have hinner_ss2 := normHeat_inner_eq H hinf s (s + 2) hsU
  rw [show s + s = 2 * s by omega] at hinner_ss
  rw [show s + (s + 2) = 2 * s + 2 by omega] at hinner_ss2
  change 2 * networkEnergy (H.induce (M : Set α)).unitConductance (u ∘ Subtype.val) ≤ _
  linarith

private theorem nash_one_step_drop {x₀ : α}
    (hinf : {z : α | H.Reachable x₀ z}.Infinite) (k : ℕ)
    {S_m : Finset α} {R : ℝ} (hR_pos : 0 < R)
    (hvol_gt : 8 < normHeat H x₀ (4 * k) x₀ *
      (({z : α | H.Reachable x₀ z} ∩ (S_m : Set α)).ncard : ℝ))
    (hp2p : ∀ (y : α), y ∈ S_m → H.Reachable x₀ y →
      ∃ (M_y : Finset α) (hx₀ : x₀ ∈ M_y) (hy : y ∈ M_y),
        (H.induce (M_y : Set α)).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ ∧
        effectiveResistance (H.induce (M_y : Set α)).unitConductance ⟨x₀, hx₀⟩ ⟨y, hy⟩ ≤ R) :
    (normHeat H x₀ (4 * k) x₀) ^ 2 / (8 * R) ≤
      normHeat H x₀ (4 * k) x₀ - normHeat H x₀ (4 * (k + 1)) x₀ := by
  classical
  let ϕ_k : ℝ := normHeat H x₀ (4 * k) x₀
  let u : α → ℝ := fun z ↦ (normHeat H x₀ (2 * k) z + normHeat H x₀ (2 * k + 1) z) / 2
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  have hdx₀_pos : (0 : ℝ) < (H.degree x₀ : ℝ) :=
    Nat.cast_pos.mpr (degree_pos_of_reachable_infinite H hinf hx₀R)
  have hϕ_pos : 0 < ϕ_k := by
    dsimp [ϕ_k, normHeat]
    rw [ite_eq_left hx₀R]
    have hp4 : 0 < graphHeatKernel H (4 * k) x₀ x₀ := by
      rw [show 4 * k = 2 * (2 * k) by omega]
      exact graphHeatKernel_even_pos H hinf (2 * k)
    exact div_pos hp4 hdx₀_pos
  -- Step 1: u x₀ ≥ ϕ_k / 2 since normHeat (2*k) x₀ ≥ normHeat (4*k) x₀
  have h2k_ge_4k : ϕ_k ≤ normHeat H x₀ (2 * k) x₀ := by
    have hchain : ∀ d : ℕ, normHeat H x₀ (2 * k + 2 * d) x₀ ≤ normHeat H x₀ (2 * k) x₀ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hstep := normHeat_two_mul_anti H hinf (k + d)
        rw [show 2 * (k + d) + 2 = 2 * k + 2 * (d + 1) by omega,
          show 2 * (k + d) = 2 * k + 2 * d by omega] at hstep
        exact hstep.trans ih
    have hk4 := hchain k
    rwa [show 2 * k + 2 * k = 4 * k by omega] at hk4
  have hux₀_ge : ϕ_k / 2 ≤ u x₀ := by
    dsimp [u]
    linarith [normHeat_nonneg H x₀ (2 * k + 1) x₀]
  -- Step 2: Find y ∈ S_m with Reachable x₀ y and u y < u x₀ / 2
  let F : Finset α := S_m.filter (fun y ↦ H.Reachable x₀ y)
  have hF_card : (F.card : ℝ) = (({z : α | H.Reachable x₀ z} ∩ (S_m : Set α)).ncard : ℝ) := by
    have hcoe : (F : Set α) = {z : α | H.Reachable x₀ z} ∩ (S_m : Set α) := by
      ext z
      simp [F, Set.mem_inter_iff, and_comm]
    rw [← hcoe, Set.ncard_coe_finset]
  have hex_y : ∃ y ∈ F, u y < u x₀ / 2 := by
    by_contra hall
    push Not at hall
    let W : Finset α := F ∪ walkBall H x₀ (2 * k + 1)
    have hsum_W : ∑ z ∈ W, (H.degree z : ℝ) * u z = 1 := by
      have hrewrite : ∀ z ∈ W, (H.degree z : ℝ) * u z =
          ((H.degree z : ℝ) * normHeat H x₀ (2 * k) z +
            (H.degree z : ℝ) * normHeat H x₀ (2 * k + 1) z) / 2 := fun _ _ ↦ by
        dsimp [u]
        ring
      rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_div, Finset.sum_add_distrib]
      have hw0 : walkBall H x₀ (2 * k) ⊆ W :=
        (walkBall_mono H x₀ (Nat.le_succ (2 * k))).trans Finset.subset_union_right
      have hw1 : walkBall H x₀ (2 * k + 1) ⊆ W := Finset.subset_union_right
      rw [sum_deg_normHeat_eq_one H hinf (2 * k) hw0,
        sum_deg_normHeat_eq_one H hinf (2 * k + 1) hw1]
      norm_num
    have hF_le_W : ∑ y ∈ F, (H.degree y : ℝ) * u y ≤ 1 := by
      rw [← hsum_W]
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun z _ _ ↦ ?_
      have hu_nn : 0 ≤ u z := by
        dsimp [u]
        linarith [normHeat_nonneg H x₀ (2 * k) z, normHeat_nonneg H x₀ (2 * k + 1) z]
      exact mul_nonneg (Nat.cast_nonneg _) hu_nn
    have hF_ge : (F.card : ℝ) * (ϕ_k / 4) ≤ ∑ y ∈ F, (H.degree y : ℝ) * u y := by
      calc (F.card : ℝ) * (ϕ_k / 4)
          = ∑ _y ∈ F, (ϕ_k / 4) := by simp
        _ ≤ ∑ y ∈ F, (H.degree y : ℝ) * u y := by
            refine Finset.sum_le_sum fun y hyF ↦ ?_
            have hyR : H.Reachable x₀ y := (Finset.mem_filter.mp hyF).2
            have hdy : (1 : ℝ) ≤ (H.degree y : ℝ) :=
              Nat.one_le_cast.mpr (degree_pos_of_reachable_infinite H hinf hyR)
            have huy_ge : ϕ_k / 4 ≤ u y := by linarith [hall y hyF]
            calc ϕ_k / 4 = 1 * (ϕ_k / 4) := (one_mul _).symm
              _ ≤ (H.degree y : ℝ) * u y :=
                  mul_le_mul hdy huy_ge (by positivity) (Nat.cast_nonneg _)
    rw [hF_card] at hF_ge
    linarith
  obtain ⟨y, hyF, huy_lt⟩ := hex_y
  obtain ⟨hySm, hyR⟩ := Finset.mem_filter.mp hyF
  obtain ⟨M_y, hx₀M, hyM, hreach_My, hres_My⟩ := hp2p y hySm hyR
  -- Step 3: Enlarge M_y to M := M_y ∪ walkBall H x₀ (2*k + 2)
  let M : Finset α := M_y ∪ walkBall H x₀ (2 * k + 2)
  have hsub_My : (M_y : Set α) ⊆ (M : Set α) := Finset.coe_subset.mpr Finset.subset_union_left
  have hball_M : walkBall H x₀ (2 * k + 2) ⊆ M := Finset.subset_union_right
  have hxy_ne : (⟨x₀, hx₀M⟩ : ↥(M_y : Set α)) ≠ ⟨y, hyM⟩ := by
    intro heq
    have hxy_val : x₀ = y := congrArg Subtype.val heq
    subst hxy_val
    linarith
  have hceff_pos : 0 < effectiveConductance (H.induce (M_y : Set α)).unitConductance
      {⟨x₀, hx₀M⟩} {⟨y, hyM⟩} :=
    effectiveConductance_singleton_pos_of_reachable _ hreach_My hxy_ne
  have hres_M_le : effectiveResistance (H.induce (M : Set α)).unitConductance
      ⟨x₀, hsub_My hx₀M⟩ ⟨y, hsub_My hyM⟩ ≤ R :=
    (effectiveResistance_induce_anti H hsub_My hceff_pos).trans hres_My
  have hreach_M : (H.induce (M : Set α)).Reachable ⟨x₀, hsub_My hx₀M⟩ ⟨y, hsub_My hyM⟩ :=
    let ⟨w⟩ := hreach_My
    ⟨(w.map (H.induceHomOfLE hsub_My).toHom :
      (H.induce (M : Set α)).Walk ⟨x₀, hsub_My hx₀M⟩ ⟨y, hsub_My hyM⟩)⟩
  have hdrop := sq_sub_le_networkEnergy_mul_effectiveResistance
    (H.induce (M : Set α)) hreach_M (u ∘ Subtype.val)
  have hdiff_ge : ϕ_k / 4 ≤ u x₀ - u y := by linarith
  have hsq_ge : (ϕ_k / 4) ^ 2 ≤ (u x₀ - u y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiff_ge 2
  have hE_le := two_mul_networkEnergy_avg_le H hinf (2 * k) hball_M
  change 2 * networkEnergy (H.induce (M : Set α)).unitConductance (u ∘ Subtype.val) ≤
    normHeat H x₀ (2 * (2 * k)) x₀ - normHeat H x₀ (2 * (2 * k) + 2) x₀ at hE_le
  have h4k_mono : normHeat H x₀ (4 * (k + 1)) x₀ ≤ normHeat H x₀ (2 * (2 * k) + 2) x₀ := by
    have hm := normHeat_two_mul_anti H hinf (2 * k + 1)
    rwa [show 2 * (2 * k + 1) + 2 = 4 * (k + 1) by omega,
      show 2 * (2 * k + 1) = 2 * (2 * k) + 2 by omega] at hm
  have hER_le : networkEnergy (H.induce (M : Set α)).unitConductance (u ∘ Subtype.val) *
      effectiveResistance (H.induce (M : Set α)).unitConductance
        ⟨x₀, hsub_My hx₀M⟩ ⟨y, hsub_My hyM⟩ ≤
      ((ϕ_k - normHeat H x₀ (4 * (k + 1)) x₀) / 2) * R := by
    have hE_half : networkEnergy (H.induce (M : Set α)).unitConductance (u ∘ Subtype.val) ≤
        (ϕ_k - normHeat H x₀ (4 * (k + 1)) x₀) / 2 := by
      have h22 : 2 * (2 * k) = 4 * k := by omega
      rw [h22] at hE_le h4k_mono
      dsimp only [ϕ_k]
      linarith
    exact mul_le_mul hE_half hres_M_le (effectiveResistance_nonneg _ _ _)
      (by linarith [networkEnergy_nonneg (H.induce (M : Set α)).unitConductance (u ∘ Subtype.val)])
  have hcomb : (ϕ_k / 4) ^ 2 ≤ ((ϕ_k - normHeat H x₀ (4 * (k + 1)) x₀) / 2) * R :=
    hsq_ge.trans (hdrop.trans hER_le)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * R)]
  nlinarith

/-- **Quenched polynomial heat-kernel upper bound via Nash–resistance convexity telescoping**:
if for all `m ≥ N₀`, `|C₀ ∩ B m| ≥ m ^ v` and every `y ∈ C₀ ∩ B m` has point-to-point resistance at
most `2 * m ^ b` from `x₀` in some finite induced box, then there exists `C > 0` such that
`graphHeatKernel H (2 * t) x₀ x₀ ≤ C * t ^ (-v / (v + b))` for all `t ≥ 1`. -/
theorem graphHeatKernel_two_mul_upper_of_growth {x₀ : α} {D : ℕ} (hD : 1 ≤ D)
    (hinf : {z : α | H.Reachable x₀ z}.Infinite)
    (hdeg : ∀ z, H.Reachable x₀ z → H.degree z ≤ D)
    (B : ℕ → Finset α) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {v b : ℝ} (hv : 0 < v) (hb : 0 < b)
    (hvol : ∀ m : ℕ, N₀ ≤ m →
      (m : ℝ) ^ v ≤ (({z : α | H.Reachable x₀ z} ∩ (B m : Set α)).ncard : ℝ))
    (hp2p : ∀ m : ℕ, N₀ ≤ m → ∀ (y : α), y ∈ B m → H.Reachable x₀ y →
      ∃ (M_y : Finset α) (hx₀ : x₀ ∈ M_y) (hy : y ∈ M_y),
        (H.induce (M_y : Set α)).Reachable ⟨x₀, hx₀⟩ ⟨y, hy⟩ ∧
        effectiveResistance (H.induce (M_y : Set α)).unitConductance ⟨x₀, hx₀⟩ ⟨y, hy⟩ ≤
          2 * (m : ℝ) ^ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t →
      graphHeatKernel H (2 * t) x₀ x₀ ≤ C * (t : ℝ) ^ (-v / (v + b)) := by
  classical
  have hx₀R : H.Reachable x₀ x₀ := Reachable.refl x₀
  have hdx₀_ge : (1 : ℝ) ≤ (H.degree x₀ : ℝ) :=
    Nat.one_le_cast.mpr (degree_pos_of_reachable_infinite H hinf hx₀R)
  have hdx₀_pos : (0 : ℝ) < (H.degree x₀ : ℝ) := by linarith
  let ϕ : ℕ → ℝ := fun k ↦ normHeat H x₀ (4 * k) x₀
  have hϕ_pos : ∀ k : ℕ, 0 < ϕ k := fun k ↦ by
    dsimp [ϕ, normHeat]
    rw [ite_eq_left hx₀R]
    have hp4 : 0 < graphHeatKernel H (4 * k) x₀ x₀ := by
      rw [show 4 * k = 2 * (2 * k) by omega]
      exact graphHeatKernel_even_pos H hinf (2 * k)
    exact div_pos hp4 hdx₀_pos
  have hϕ_anti : ∀ k : ℕ, ϕ (k + 1) ≤ ϕ k := fun k ↦ by
    have h1 := normHeat_two_mul_anti H hinf (2 * k + 1)
    have h2 := normHeat_two_mul_anti H hinf (2 * k)
    rw [show 2 * (2 * k + 1) + 2 = 4 * (k + 1) by omega,
      show 2 * (2 * k + 1) = 4 * k + 2 by omega] at h1
    rw [show 2 * (2 * k) + 2 = 4 * k + 2 by omega,
      show 2 * (2 * k) = 4 * k by omega] at h2
    exact h1.trans h2
  have hϕ0_le_one : ϕ 0 ≤ 1 := by
    dsimp [ϕ, normHeat]
    rw [ite_eq_left hx₀R, ite_eq_left rfl]
    exact div_le_one_of_le₀ hdx₀_ge hdx₀_pos.le
  have hϕ_le_one : ∀ k : ℕ, ϕ k ≤ 1 := by
    intro k
    induction k with
    | zero => exact hϕ0_le_one
    | succ k ih => exact (hϕ_anti k).trans ih
  let p : ℝ := (v + b) / v
  have hp_pos : 0 < p := by positivity
  let A : ℝ := ((N₀ : ℝ) + 2) * (9 : ℝ) ^ (1 / v)
  have hA_pos : 0 < A := by positivity
  let K_R : ℝ := 2 * A ^ b
  let c_step : ℝ := (8 * K_R)⁻¹
  -- Prove `p * c_step ≤ ϕ (k + 1) ^ (-p) - ϕ k ^ (-p)` for every `k : ℕ`
  have hstep_inv : ∀ k : ℕ, p * c_step ≤ (ϕ (k + 1)) ^ (-p) - (ϕ k) ^ (-p) := by
    intro k
    have hϕk_pos : 0 < ϕ k := hϕ_pos k
    let q_scale : ℝ := (9 / ϕ k) ^ (1 / v)
    have h9_ge : 9 ≤ 9 / ϕ k := by
      rw [le_div_iff₀ hϕk_pos]
      linarith [hϕ_le_one k]
    have hq_ge_one : 1 ≤ q_scale :=
      Real.one_le_rpow (by linarith) (by positivity)
    let m : ℕ := max N₀ (Nat.ceil q_scale)
    have hm_ge_N₀ : N₀ ≤ m := le_max_left _ _
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hN₀.trans hm_ge_N₀)
    have hq_le_m : q_scale ≤ (m : ℝ) :=
      (Nat.le_ceil q_scale).trans (Nat.cast_le.mpr (le_max_right N₀ _))
    have hm_le_q : (m : ℝ) ≤ A * (ϕ k) ^ (-1 / v) := by
      have hceil_lt : (Nat.ceil q_scale : ℝ) ≤ q_scale + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hm_le_sum : (m : ℝ) ≤ (N₀ : ℝ) + q_scale + 1 := by
        rcases le_total N₀ (Nat.ceil q_scale) with hle | hle
        · have hm_eq : m = Nat.ceil q_scale := max_eq_right hle
          rw [hm_eq]
          linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
        · have hm_eq : m = N₀ := max_eq_left hle
          rw [hm_eq]
          linarith [hq_ge_one]
      have hq_split : q_scale = (9 : ℝ) ^ (1 / v) * (ϕ k) ^ (-1 / v) := by
        dsimp [q_scale]
        rw [Real.div_rpow (by norm_num) (hϕ_pos k).le, div_eq_mul_inv,
          ← Real.rpow_neg (hϕ_pos k).le, neg_div]
      calc (m : ℝ) ≤ (N₀ : ℝ) + q_scale + 1 := hm_le_sum
        _ ≤ ((N₀ : ℝ) + 1) * q_scale + q_scale := by
            rw [ hq_split ]
            nlinarith [ (Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀) ]
        _ = ((N₀ : ℝ) + 2) * ((9 : ℝ) ^ (1 / v) * (ϕ k) ^ (-1 / v)) := by
            rw [hq_split]
            ring
        _ = A * (ϕ k) ^ (-1 / v) := by
            dsimp [A]
            ring
    have hvol_m : 8 < ϕ k * (({z : α | H.Reachable x₀ z} ∩ (B m : Set α)).ncard : ℝ) := by
      have hv1 : 9 / ϕ k ≤ (m : ℝ) ^ v := by
        have hrpow := Real.rpow_le_rpow (by positivity) hq_le_m hv.le
        dsimp [q_scale] at hrpow
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hv.ne', Real.rpow_one] at hrpow
      have hv2 := hv1.trans (hvol m hm_ge_N₀)
      have hm := mul_le_mul_of_nonneg_left hv2 (hϕ_pos k).le
      rw [mul_div_cancel₀ _ (hϕ_pos k).ne'] at hm
      linarith
    let R : ℝ := 2 * (m : ℝ) ^ b
    have hR_pos : 0 < R := by positivity
    have hR_le : R ≤ K_R * (ϕ k) ^ (-b / v) := by
      have hrpow_b := Real.rpow_le_rpow hm_pos.le hm_le_q hb.le
      rw [Real.mul_rpow hA_pos.le (by positivity),
        ← Real.rpow_mul (hϕ_pos k).le, show (-1 / v) * b = -b / v by ring] at hrpow_b
      dsimp [R, K_R]
      linarith
    have hdrop := nash_one_step_drop H hinf k hR_pos hvol_m (hp2p m hm_ge_N₀)
    have hdrop2 : c_step * (ϕ k) ^ (p + 1) ≤ ϕ k - ϕ (k + 1) := by
      have hdiv_ge : (ϕ k) ^ 2 / (8 * K_R * (ϕ k) ^ (-b / v)) ≤ (ϕ k) ^ 2 / (8 * R) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith)
      have halg : (ϕ k) ^ 2 / (8 * K_R * (ϕ k) ^ (-b / v)) = c_step * (ϕ k) ^ (p + 1) := by
        have hexp_eq : p + 1 = 2 + b / v := by
          dsimp [p]
          field_simp [hv.ne']
          ring
        rw [hexp_eq, Real.rpow_add (hϕ_pos k), Real.rpow_two, div_eq_mul_inv, mul_inv,
          ← Real.rpow_neg (hϕ_pos k).le, show -(-b / v) = b / v by ring]
        dsimp [c_step]
        ring
      exact (halg ▸ hdiv_ge).trans hdrop
    have hconv := rpow_neg_sub_ge_of_le (hϕ_pos (k + 1)) (hϕ_anti k) hp_pos
    have hmul := mul_le_mul_of_nonneg_left hdrop2
      (mul_nonneg hp_pos.le (Real.rpow_nonneg (hϕ_pos k).le (-p - 1)))
    have hcancel : p * (ϕ k) ^ (-p - 1) * (c_step * (ϕ k) ^ (p + 1)) = p * c_step := by
      have hrp : (ϕ k) ^ (-p - 1) * (ϕ k) ^ (p + 1) = 1 := by
        rw [← Real.rpow_add (hϕ_pos k), show -p - 1 + (p + 1) = 0 by ring, Real.rpow_zero]
      calc p * (ϕ k) ^ (-p - 1) * (c_step * (ϕ k) ^ (p + 1))
          = p * c_step * ((ϕ k) ^ (-p - 1) * (ϕ k) ^ (p + 1)) := by ring
        _ = p * c_step := by rw [hrp, mul_one]
    linarith
  have htel : ∀ K : ℕ, 1 + (p * c_step) * (K : ℝ) ≤ (ϕ K) ^ (-p) := by
    intro K
    induction K with
    | zero =>
      rw [Nat.cast_zero, mul_zero, add_zero]
      rw [Real.rpow_neg (hϕ_pos 0).le]
      exact one_le_inv₀ (Real.rpow_pos_of_pos (hϕ_pos 0) p) |>.mpr
        (Real.rpow_le_one (hϕ_pos 0).le hϕ0_le_one hp_pos.le)
    | succ K ih =>
      have hs := hstep_inv K
      rw [Nat.cast_succ]
      linarith
  let c₀ : ℝ := min (1 / 2) (p * c_step / 3)
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  let C : ℝ := (D : ℝ) * c₀ ^ (-v / (v + b))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  let K : ℕ := t / 2
  have hc₀_le : c₀ * (t : ℝ) ≤ 1 + (p * c_step) * (K : ℝ) := by
    by_cases hK0 : K = 0
    · have ht1 : t = 1 := by omega
      subst ht1
      rw [hK0, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one, mul_one]
      exact (min_le_left _ _).trans (by norm_num)
    · have ht_le : (t : ℝ) ≤ 3 * (K : ℝ) := by
        have hnat : t ≤ 3 * K := by omega
        exact_mod_cast hnat
      have hc_le : c₀ ≤ p * c_step / 3 := min_le_right _ _
      have hm1 : c₀ * (t : ℝ) ≤ (p * c_step / 3) * (3 * (K : ℝ)) :=
        mul_le_mul hc_le ht_le (Nat.cast_nonneg _) (by positivity)
      linarith
  have hinv_ge : c₀ * (t : ℝ) ≤ (ϕ K) ^ (-p) := hc₀_le.trans (htel K)
  have hϕK_le : ϕ K ≤ c₀ ^ (-v / (v + b)) * (t : ℝ) ^ (-v / (v + b)) := by
    have hpos_lhs : 0 < c₀ * (t : ℝ) := mul_pos hc₀_pos (Nat.cast_pos.mpr ht)
    have hpos_exp : 0 ≤ v / (v + b) := div_nonneg hv.le (add_pos hv hb).le
    have hrp := Real.rpow_le_rpow hpos_lhs.le hinv_ge hpos_exp
    have hpow_ϕ : ((ϕ K) ^ (-p)) ^ (v / (v + b)) = (ϕ K)⁻¹ := by
      rw [← Real.rpow_mul (hϕ_pos K).le]
      have hm : (-p) * (v / (v + b)) = -1 := by
        dsimp [p]
        have hvb_ne : v + b ≠ 0 := (add_pos hv hb).ne'
        field_simp [hv.ne', hvb_ne]
      rw [hm, Real.rpow_neg_one]
    rw [hpow_ϕ, Real.mul_rpow hc₀_pos.le (Nat.cast_nonneg t)] at hrp
    have hinv_le := inv_anti₀ (by positivity) hrp
    rwa [inv_inv, mul_inv, ← Real.rpow_neg hc₀_pos.le, ← Real.rpow_neg (Nat.cast_nonneg t),
      ← neg_div] at hinv_le
  have h2t_le_ϕK : normHeat H x₀ (2 * t) x₀ ≤ ϕ K := by
    have hrem : t = 2 * K ∨ t = 2 * K + 1 := by omega
    rcases hrem with h_even | h_odd
    · rw [h_even, show 2 * (2 * K) = 4 * K by omega]
    · rw [h_odd, show 2 * (2 * K + 1) = 2 * (2 * K) + 2 by omega]
      simpa [ϕ, show 2 * (2 * K) = 4 * K by omega] using normHeat_two_mul_anti H hinf (2 * K)
  have hp2t_eq : graphHeatKernel H (2 * t) x₀ x₀ =
      (H.degree x₀ : ℝ) * normHeat H x₀ (2 * t) x₀ := by
    dsimp [normHeat]
    rw [ite_eq_left hx₀R, mul_div_cancel₀ _ hdx₀_pos.ne']
  have hdeg_x₀_le : (H.degree x₀ : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (hdeg x₀ hx₀R)
  rw [hp2t_eq]
  calc (H.degree x₀ : ℝ) * normHeat H x₀ (2 * t) x₀
      ≤ (D : ℝ) * ϕ K :=
        mul_le_mul hdeg_x₀_le h2t_le_ϕK (normHeat_nonneg H x₀ (2 * t) x₀) (Nat.cast_nonneg _)
    _ ≤ (D : ℝ) * (c₀ ^ (-v / (v + b)) * (t : ℝ) ^ (-v / (v + b))) :=
        mul_le_mul_of_nonneg_left hϕK_le (Nat.cast_nonneg _)
    _ = C * (t : ℝ) ^ (-v / (v + b)) := by
        dsimp [C]
        ring

end NashTelescopeUpperBound

end PaperLib.ProbabilityTheory

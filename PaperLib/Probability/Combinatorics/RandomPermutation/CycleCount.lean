module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
public import PaperLib.RepresentationTheory.SymmetricGroup.CharacterPolynomial
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Cycle Counts, Short-Cycle Avoidance Probabilities, and Poisson Prefix Comparison

This module builds on the cycle-length multiplicity vector `Equiv.Perm.cycleCount` (from
`PaperLib.RepresentationTheory.SymmetricGroup.CharacterPolynomial`) to develop short-cycle
avoidance counts and probabilities (`Equiv.Perm.avoidCyclesCount`, `Equiv.Perm.avoidCyclesProb`),
the cycle-contraction recurrence for short-cycle avoidance, and the exact joint cycle-prefix law
with comparison to independent Poisson marginals for a uniformly distributed random permutation
$\sigma \in \mathfrak{S}_n = \mathrm{Perm}(\mathrm{Fin}\ n)$:

1. **Cycle counts and orbit/point-length bridges**: fixed-point count identification
   `Equiv.Perm.cycleCount_one_eq_fixedPointCount`, vanishing above `|α|`, identity and inversion
   laws, `Equiv.permCongr` relabelling invariance, and exact bridges to cycle orbits (`cycleOrbit`),
   point cycle lengths (`cycleLength`), `|α|`, and `totalCycleCount`.
2. **Short-cycle avoidance counts and recurrence**: `Equiv.Perm.avoidCyclesCount α k` and
   `Equiv.Perm.avoidCyclesProb n k` for permutations having no cycles of length $1 \le j \le k$,
   boundary evaluations at $n = 0$ and $k = 0$, vanishing for $1 \le n \le k$, and the combinatorial
   cycle-contraction recurrence
   $m \cdot \mathrm{avoidCyclesProb}\ m\ k = \sum_{r=0}^{m-k-1} \mathrm{avoidCyclesProb}\ r\ k$
   for $m \ge 1$ via `Equiv.Perm.cycleLengthSuccEquiv`.
3. **Exact joint cycle-prefix distribution and Poisson comparison**: exact formula for
   $\mathbb{P}_n(\forall i < k,\, N_{i+1}(\sigma) = c_i)$ in terms of $\prod_{i<k} ((i+1)^{c_i}
   c_i!)^{-1}$ and `avoidCyclesProb (n - ∑ i, (i + 1) * c i) k` via symmetric-group centralizer
   weights `TauCeti.zPart`, together with the product Poisson singleton mass and multiplicative
   comparison `uniformMeasure_real_cycleCount_fin_eq_poissonMeasure`.
4. **Concrete witnesses on `Fin 3` and `Fin 4`**: cycle-count separation on `Fin 3` and the exact
   evaluation `avoidCyclesProb 4 1 = 3 / 8`.

## Main declarations

- `Equiv.Perm.cycleCount_one_eq_fixedPointCount`,
  `Equiv.Perm.cycleCount_of_card_lt`, `Equiv.Perm.cycleCount_one_perm`,
  `Equiv.Perm.cycleCount_inv`, `Equiv.Perm.cycleCount_permCongr`,
  `Equiv.Perm.cycleCount_eq_card_filter_cycleOrbit`,
  `Equiv.Perm.mul_cycleCount_eq_card_filter_cycleLength`,
  `Equiv.Perm.sum_mul_cycleCount_eq_card`, `Equiv.Perm.sum_cycleCount_eq_totalCycleCount`,
  `Equiv.Perm.sum_cycleCount_le_card`, `Equiv.Perm.sum_mul_cycleCount_le_card`.
- `Equiv.Perm.avoidCyclesCount`, `Equiv.Perm.avoidCyclesCount_def`,
  `Equiv.Perm.avoidCyclesProb`, `Equiv.Perm.avoidCyclesProb_def`,
  `Equiv.Perm.avoidCyclesCount_zero_card`, `Equiv.Perm.avoidCyclesCount_zero_cutoff`,
  `Equiv.Perm.avoidCyclesProb_zero`, `Equiv.Perm.avoidCyclesProb_zero_cutoff`,
  `Equiv.Perm.avoidCyclesProb_eq_avoidCyclesCount`, `Equiv.Perm.avoidCyclesProb_of_card_eq`,
  `Equiv.Perm.avoidCyclesProb_nonneg`, `Equiv.Perm.avoidCyclesProb_le_one`,
  `Equiv.Perm.avoidCyclesProb_eq_zero_of_pos_of_le`, `Equiv.Perm.nat_mul_avoidCyclesProb`.
- `Equiv.Perm.uniformMeasure_real_cycleCount_fin_eq`,
  `Equiv.Perm.poissonCycleProduct_real_singleton`,
  `Equiv.Perm.uniformMeasure_real_cycleCount_fin_eq_poissonMeasure`.
- `Equiv.Perm.exists_cycleCount_ne_fin_three`, `Equiv.Perm.avoidCyclesProb_four_one`,
  `Equiv.Perm.exists_measurableSpace_perm_fin_four_cycleCount`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

namespace Equiv.Perm

section CycleCountAPI

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The number of $1$-cycles of $\sigma$ equals its fixed-point count `σ.fixedPointCount`. -/
theorem cycleCount_one_eq_fixedPointCount (σ : Perm α) : σ.cycleCount 1 = σ.fixedPointCount := by
  rw [cycleCount_one, ← fixedPointCount_eq_card_sub_card_support]

/-- No permutation on $\alpha$ has cycles of length strictly exceeding $|\alpha|$. -/
theorem cycleCount_of_card_lt (σ : Perm α) {k : ℕ} (hk : Fintype.card α < k) :
    σ.cycleCount k = 0 := by
  rw [cycleCount_eq_count_parts_partition, Multiset.count_eq_zero]
  intro hmem
  have hle : k ≤ σ.partition.parts.sum := Multiset.le_sum_of_mem hmem
  rw [σ.partition.parts_sum] at hle
  omega

/-- The identity permutation $1 \in \mathrm{Perm}(\alpha)$ has $|\alpha|$ cycles of length $1$
and no cycles of any other length. -/
@[simp]
theorem cycleCount_one_perm (k : ℕ) :
    (1 : Perm α).cycleCount k = if k = 1 then Fintype.card α else 0 := by
  rw [cycleCount_eq_count_parts_partition, parts_partition]
  simp [Multiset.count_replicate, eq_comm]

/-- Group inversion preserves all cycle counts. -/
@[simp]
theorem cycleCount_inv (σ : Perm α) (k : ℕ) : σ⁻¹.cycleCount k = σ.cycleCount k := by
  rw [cycleCount_eq_count_parts_partition, cycleCount_eq_count_parts_partition, parts_partition,
    parts_partition, cycleType_inv, support_inv]

end CycleCountAPI

section OrbitAndCycleLengthBridges

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `σ.cycleCount k` equals the number of distinct cycle orbits of $\sigma$ of cardinality $k$. -/
theorem cycleCount_eq_card_filter_cycleOrbit (σ : Perm α) (k : ℕ) :
    σ.cycleCount k = #((Finset.univ.image σ.cycleOrbit).filter fun O ↦ #O = k) := by
  rcases k with _ | _ | k
  · rw [cycleCount_zero, eq_comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro O hO
    obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hO
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hmem
    rw [card_cycleOrbit] at hcard
    exact (σ.cycleLength_pos x).ne' hcard
  · rw [cycleCount_one_eq_fixedPointCount, fixedPointCount_def]
    refine Finset.card_bij (fun x _ ↦ σ.cycleOrbit x) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      (fun O hO ↦ ?_)
    · rw [Finset.mem_filter, Finset.mem_image, card_cycleOrbit, cycleLength_eq_one_iff]
      exact ⟨⟨x, Finset.mem_univ x, rfl⟩, mem_fixedPointFinset_iff.mp hx⟩
    · exact (cycleOrbit_eq_iff_sameCycle.mp hxy).eq_of_left (mem_fixedPointFinset_iff.mp hx)
    · obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hO
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hmem
      rw [card_cycleOrbit, cycleLength_eq_one_iff] at hcard
      exact ⟨x, mem_fixedPointFinset_iff.mpr hcard, rfl⟩
  · rw [cycleCount_of_two_le σ (by omega), CycleType.count_def]
    have hcard_eq :
        Fintype.card {c : σ.cycleFactorsFinset // #(c : Perm α).support = k + 2} =
          #(σ.cycleFactorsFinset.filter fun c : Perm α ↦ #c.support = k + 2) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun c ↦ ⟨c.1.1, Finset.mem_filter.mpr ⟨c.1.2, c.2⟩⟩
          invFun := fun c ↦ ⟨⟨c.1, (Finset.mem_filter.mp c.2).1⟩, (Finset.mem_filter.mp c.2).2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [hcard_eq]
    refine Finset.card_bij (fun c _ ↦ c.support) (fun c hc ↦ ?_)
      (fun c₁ hc₁ c₂ hc₂ hsup ↦ ?_) (fun O hO ↦ ?_)
    · obtain ⟨hc_mem, hcard⟩ := Finset.mem_filter.mp hc
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have ha_supp : a ∈ σ.support := mem_cycleFactorsFinset_support_le hc_mem ha
      have hcyc : σ.cycleOf a = c := (cycle_is_cycleOf ha hc_mem).symm
      have horb : c.support = σ.cycleOrbit a := by
        ext y
        rw [← hcyc, mem_support_cycleOf_iff' (mem_support.mp ha_supp), mem_cycleOrbit_iff]
      rw [Finset.mem_filter, Finset.mem_image, horb]
      exact ⟨⟨a, Finset.mem_univ a, rfl⟩, horb ▸ hcard⟩
    · obtain ⟨hc₁_mem, hcard₁⟩ := Finset.mem_filter.mp hc₁
      have hc₂_mem := (Finset.mem_filter.mp hc₂).1
      obtain ⟨a, ha₁⟩ := Finset.card_pos.mp (by omega : 0 < c₁.support.card)
      have ha₂ : a ∈ c₂.support := hsup ▸ ha₁
      exact (cycle_is_cycleOf ha₁ hc₁_mem).trans (cycle_is_cycleOf ha₂ hc₂_mem).symm
    · obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hO
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hmem
      rw [card_cycleOrbit] at hcard
      have ha_ne : σ a ≠ a := fun hfix ↦ by
        have h1 := (cycleLength_eq_one_iff σ a).mpr hfix
        omega
      have hc_mem : σ.cycleOf a ∈ σ.cycleFactorsFinset :=
        cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr ha_ne)
      have hsup : (σ.cycleOf a).support = σ.cycleOrbit a := by
        ext y
        rw [mem_support_cycleOf_iff' ha_ne, mem_cycleOrbit_iff]
      refine ⟨σ.cycleOf a, Finset.mem_filter.mpr ⟨hc_mem, ?_⟩, hsup⟩
      rw [hsup, card_cycleOrbit, hcard]

/-- Counting points by cycle length: $k \cdot \sigma.\mathrm{cycleCount}\ k$ equals the number of
elements $x \in \alpha$ whose cycle under $\sigma$ has length $k$. -/
theorem mul_cycleCount_eq_card_filter_cycleLength (σ : Perm α) (k : ℕ) :
    k * σ.cycleCount k = #(Finset.univ.filter fun x : α ↦ σ.cycleLength x = k) := by
  let S : Finset α := Finset.univ.filter fun x : α ↦ σ.cycleLength x = k
  let T : Finset (Finset α) := (Finset.univ.image σ.cycleOrbit).filter fun O ↦ #O = k
  have hmaps : _root_.Set.MapsTo σ.cycleOrbit S T := by
    intro x hx
    have hlen : σ.cycleLength x = k := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image, card_cycleOrbit, hlen]
    exact ⟨⟨x, Finset.mem_univ x, rfl⟩, rfl⟩
  rw [cycleCount_eq_card_filter_cycleOrbit, Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ O ∈ T, #(S.filter fun x ↦ σ.cycleOrbit x = O) = k := fun O hO ↦ by
    obtain ⟨hmem, hcard⟩ := Finset.mem_filter.mp hO
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hmem
    have hlen_a : σ.cycleLength a = k := by rwa [← card_cycleOrbit]
    have hfilt : S.filter (fun x ↦ σ.cycleOrbit x = σ.cycleOrbit a) = σ.cycleOrbit a := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, mem_cycleOrbit_iff,
        cycleOrbit_eq_iff_sameCycle]
      refine ⟨fun h ↦ h.2.symm, fun h ↦ ?_⟩
      exact ⟨(h.cycleLength_eq.symm.trans hlen_a), h.symm⟩
    rw [hfilt, hcard]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Partitioning $\alpha$ by cycle lengths yields
$\sum_{k=1}^{|\alpha|} k \cdot \sigma.\mathrm{cycleCount}\ k = |\alpha|$. -/
theorem sum_mul_cycleCount_eq_card (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), k * σ.cycleCount k = Fintype.card α := by
  simp_rw [mul_cycleCount_eq_card_filter_cycleLength]
  have hmaps : _root_.Set.MapsTo σ.cycleLength (Finset.univ : Finset α)
      (Finset.Icc 1 (Fintype.card α)) :=
    fun x _ ↦ Finset.mem_Icc.mpr ⟨σ.one_le_cycleLength x, σ.cycleLength_le_card x⟩
  simpa using (Finset.card_eq_sum_card_fiberwise hmaps).symm

/-- Grouping cycle orbits by cardinality yields
$\sum_{k=1}^{|\alpha|} \sigma.\mathrm{cycleCount}\ k = \sigma.\mathrm{totalCycleCount}$. -/
theorem sum_cycleCount_eq_totalCycleCount (σ : Perm α) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card α), σ.cycleCount k = σ.totalCycleCount := by
  simp_rw [cycleCount_eq_card_filter_cycleOrbit]
  rw [totalCycleCount_def]
  refine (Finset.card_eq_sum_card_fiberwise (f := Finset.card)
    (s := Finset.univ.image σ.cycleOrbit) (t := Finset.Icc 1 (Fintype.card α)) ?_).symm
  intro O hO
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hO)
  rw [Finset.mem_coe, Finset.mem_Icc, card_cycleOrbit]
  exact ⟨σ.one_le_cycleLength x, σ.cycleLength_le_card x⟩

/-- Any initial cycle-length sum of weighted cycle counts is at most $|\alpha|$. -/
theorem sum_mul_cycleCount_le_card (σ : Perm α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, k * σ.cycleCount k ≤ Fintype.card α := by
  have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 (max m (Fintype.card α)) :=
    Finset.Icc_subset_Icc_right (le_max_left _ _)
  have hle : ∑ k ∈ Finset.Icc 1 m, k * σ.cycleCount k ≤
      ∑ k ∈ Finset.Icc 1 (max m (Fintype.card α)), k * σ.cycleCount k :=
    Finset.sum_le_sum_of_subset hsub
  have heq : ∑ k ∈ Finset.Icc 1 (max m (Fintype.card α)), k * σ.cycleCount k =
      ∑ k ∈ Finset.Icc 1 (Fintype.card α), k * σ.cycleCount k := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) ?_).symm
    intro k hk hnot
    have hk' := Finset.mem_Icc.mp hk
    have hlt : Fintype.card α < k := by
      by_contra hle'
      exact hnot (Finset.mem_Icc.mpr ⟨hk'.1, not_lt.mp hle'⟩)
    rw [σ.cycleCount_of_card_lt hlt, mul_zero]
  rw [heq, sum_mul_cycleCount_eq_card] at hle
  exact hle

/-- Any initial sum of cycle counts $\sum_{k=1}^m \sigma.\mathrm{cycleCount}\ k$ is at most
$|\alpha|$. -/
theorem sum_cycleCount_le_card (σ : Perm α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, σ.cycleCount k ≤ Fintype.card α := by
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (σ.sum_mul_cycleCount_le_card m)
  exact Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp hk).1

/-- Relabelling a finite type along a bijection preserves all cycle counts. -/
@[simp]
theorem cycleCount_permCongr {β : Type*} [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Perm α) (k : ℕ) : (e.permCongr σ).cycleCount k = σ.cycleCount k := by
  rcases k with _ | k
  · simp
  · have hlen (x : α) : (e.permCongr σ).cycleLength (e x) = σ.cycleLength x := by
      have hiff (m : ℕ) : (e.permCongr σ).cycleLength (e x) ∣ m ↔ σ.cycleLength x ∣ m := by
        rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd]
        have hpow : ∀ n : ℕ, ((e.permCongr σ) ^ n) (e x) = e ((σ ^ n) x) := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ih => simp [pow_succ', ih]
        rw [hpow, e.injective.eq_iff]
      exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)
    have hlen' (y : β) : (e.permCongr σ).cycleLength y = σ.cycleLength (e.symm y) := by
      simpa using hlen (e.symm y)
    have hcard :
        #(Finset.univ.filter fun y : β ↦ (e.permCongr σ).cycleLength y = k + 1) =
          #(Finset.univ.filter fun x : α ↦ σ.cycleLength x = k + 1) := by
      refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ e.symm.injective h) (fun x hx ↦ ?_)
      · rw [Finset.mem_filter] at hy ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hlen' y]
        exact hy.2
      · rw [Finset.mem_filter] at hx
        refine ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply x⟩
        rw [hlen x, hx.2]
    have hmul : (k + 1) * (e.permCongr σ).cycleCount (k + 1) = (k + 1) * σ.cycleCount (k + 1) := by
      rw [mul_cycleCount_eq_card_filter_cycleLength, mul_cycleCount_eq_card_filter_cycleLength,
        hcard]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

end OrbitAndCycleLengthBridges

section AvoidCycles

/-- The number of permutations in $\mathrm{Perm}(\alpha)$ having no cycles of length
$1 \le j \le k$. -/
def avoidCyclesCount (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : ℕ :=
  #((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0)

/-- Definitional unfolding of `Equiv.Perm.avoidCyclesCount`. -/
theorem avoidCyclesCount_def (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    avoidCyclesCount α k =
      #((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) :=
  rfl

/-- The probability under the uniform measure on $\mathrm{Perm}(\mathrm{Fin}\ n)$ (equipped with
the discrete $\sigma$-algebra `⊤`) that a random permutation has no cycles of length
$1 \le j \le k$. -/
noncomputable def avoidCyclesProb (n k : ℕ) : ℝ :=
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0}

/-- Definitional unfolding of `Equiv.Perm.avoidCyclesProb`. -/
theorem avoidCyclesProb_def (n k : ℕ) :
    avoidCyclesProb n k =
      let _ : MeasurableSpace (Perm (Fin n)) := ⊤
      (uniformMeasure (Fin n)).real
        {σ : Perm (Fin n) | ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0} :=
  rfl

/-- On an empty type $\alpha$, the unique permutation trivially avoids all cycles of length
$1 \le j \le k$, so `avoidCyclesCount α k = 1`. -/
@[simp]
theorem avoidCyclesCount_zero_card {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (k : ℕ) : avoidCyclesCount α k = 1 := by
  rw [avoidCyclesCount_def]
  have huniv :
      ((Finset.univ : Finset (Perm α)).filter fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) =
        {1} := by
    ext σ
    simp [Subsingleton.elim σ 1]
  rw [huniv, Finset.card_singleton]

/-- With cutoff $k = 0$, every permutation in $\mathrm{Perm}(\alpha)$ vacuously avoids all cycles of
length $1 \le j \le 0$. -/
@[simp]
theorem avoidCyclesCount_zero_cutoff (α : Type*) [Fintype α] [DecidableEq α] :
    avoidCyclesCount α 0 = (Fintype.card α).factorial := by
  rw [avoidCyclesCount_def]
  simp [Fintype.card_perm]

private lemma avoidCyclesCount_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (k : ℕ) :
    avoidCyclesCount α k = avoidCyclesCount β k := by
  rw [avoidCyclesCount_def, avoidCyclesCount_def]
  refine Finset.card_bij (fun σ _ ↦ e.permCongr σ) (fun σ hσ ↦ ?_)
    (fun σ₁ _ σ₂ _ h ↦ e.permCongr.injective h) (fun τ hτ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro j hj
    rw [cycleCount_permCongr]
    exact hσ j hj
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨e.symm.permCongr τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩, ?_⟩
    · rw [cycleCount_permCongr]
      exact hτ j hj
    · ext x
      simp

/-- Expressing `avoidCyclesProb n k` as the ratio `avoidCyclesCount (Fin n) k / n!`. -/
theorem avoidCyclesProb_eq_avoidCyclesCount (n k : ℕ) :
    avoidCyclesProb n k = (avoidCyclesCount (Fin n) k : ℝ) / (n.factorial : ℝ) := by
  let _ : MeasurableSpace (Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  rw [avoidCyclesProb_def, uniformMeasure_real_setOf, avoidCyclesCount_def, Fintype.card_fin]

/-- For any finite type $\alpha$ with $|\alpha| = n$ and any discrete-singleton measurable space
on $\mathrm{Perm}(\alpha)$, the uniform-measure probability of avoiding cycles of length
$1 \le j \le k$ equals `avoidCyclesProb n k`. -/
theorem avoidCyclesProb_of_card_eq (α : Type*) [Fintype α] [DecidableEq α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] {n : ℕ}
    (hα : Fintype.card α = n) (k : ℕ) :
    (uniformMeasure α).real {σ : Perm α | ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0} =
      avoidCyclesProb n k := by
  rw [uniformMeasure_real_setOf, ← avoidCyclesCount_def, hα, avoidCyclesProb_eq_avoidCyclesCount]
  congr 2
  exact avoidCyclesCount_congr (Fintype.equivFinOfCardEq hα) k

/-- For $n = 0$, the avoidance probability equals $1$. -/
@[simp]
theorem avoidCyclesProb_zero (k : ℕ) : avoidCyclesProb 0 k = 1 := by
  rw [avoidCyclesProb_eq_avoidCyclesCount, avoidCyclesCount_zero_card]
  norm_num

/-- For cutoff $k = 0$, the avoidance probability equals $1$. -/
@[simp]
theorem avoidCyclesProb_zero_cutoff (n : ℕ) : avoidCyclesProb n 0 = 1 := by
  rw [avoidCyclesProb_eq_avoidCyclesCount, avoidCyclesCount_zero_cutoff, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Every short-cycle avoidance probability is nonnegative. -/
theorem avoidCyclesProb_nonneg (n k : ℕ) : 0 ≤ avoidCyclesProb n k := by
  rw [avoidCyclesProb_eq_avoidCyclesCount]
  positivity

/-- Every short-cycle avoidance probability is at most $1$. -/
theorem avoidCyclesProb_le_one (n k : ℕ) : avoidCyclesProb n k ≤ 1 := by
  rw [avoidCyclesProb_eq_avoidCyclesCount, avoidCyclesCount_def]
  have hle :
      #((Finset.univ : Finset (Perm (Fin n))).filter
          fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) ≤
        n.factorial := by
    calc
      #((Finset.univ : Finset (Perm (Fin n))).filter
            fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0)
          ≤ #(Finset.univ : Finset (Perm (Fin n))) := Finset.card_filter_le _ _
      _ = n.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_one hpos]
  exact_mod_cast hle

private lemma forall_cycleCount_eq_zero_iff_forall_lt_cycleLength {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Perm α) (k : ℕ) :
    (∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) ↔ ∀ x : α, k < σ.cycleLength x := by
  refine ⟨fun h x ↦ ?_, fun h j hj ↦ ?_⟩
  · by_contra hle
    have hmem : σ.cycleLength x ∈ Finset.Icc 1 k :=
      Finset.mem_Icc.mpr ⟨σ.one_le_cycleLength x, not_lt.mp hle⟩
    have hzero := h _ hmem
    have hcard :
        0 < #(Finset.univ.filter fun y : α ↦ σ.cycleLength y = σ.cycleLength x) :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩
    rw [← mul_cycleCount_eq_card_filter_cycleLength, hzero, mul_zero] at hcard
    omega
  · have hj' := Finset.mem_Icc.mp hj
    have hemp : Finset.univ.filter (fun x : α ↦ σ.cycleLength x = j) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hlt := h x
      have heq := (Finset.mem_filter.mp hx).2
      omega
    have hmul := mul_cycleCount_eq_card_filter_cycleLength σ j
    rw [hemp, Finset.card_empty] at hmul
    exact (Nat.mul_eq_zero.mp hmul).resolve_left (by omega)

/-- When $1 \le n \le k$, no permutation on $\mathrm{Fin}\ n$ can avoid all cycles of length
$1 \le j \le k$, so `avoidCyclesProb n k = 0`. -/
theorem avoidCyclesProb_eq_zero_of_pos_of_le {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    avoidCyclesProb n k = 0 := by
  rw [avoidCyclesProb_eq_avoidCyclesCount, avoidCyclesCount_def]
  have hemp :
      ((Finset.univ : Finset (Perm (Fin n))).filter
          fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) =
        ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro σ hσ
    have hlt := (forall_cycleCount_eq_zero_iff_forall_lt_cycleLength σ k).mp
      (Finset.mem_filter.mp hσ).2 ⟨0, by omega⟩
    have hle : σ.cycleLength ⟨0, by omega⟩ ≤ n := by
      simpa using σ.cycleLength_le_card ⟨0, by omega⟩
    omega
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

private lemma cycleLength_subtypePerm {α : Type*} {p : α → Prop} {σ : Perm α}
    (h : ∀ z, p (σ z) ↔ p z) (y : {z : α // p z}) :
    (σ.subtypePerm h).cycleLength y = σ.cycleLength y.1 := by
  have hiff (m : ℕ) : (σ.subtypePerm h).cycleLength y ∣ m ↔ σ.cycleLength y.1 ∣ m := by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd,
      Subtype.ext_iff, subtypePerm_pow, subtypePerm_apply]
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

private lemma pow_swap_ofSubtype_apply_lt {α : Type*} [DecidableEq α] {x : α}
    {y : {z : α // z ≠ x}} {τ : Perm {z : α // z ≠ x}} {k : ℕ} (hk : 1 ≤ k)
    (hτ : τ.cycleLength y = k) :
    ∀ m < k, ((Equiv.swap x y.1 * ofSubtype τ) ^ (m + 1)) x = ((τ ^ m) y).1 := by
  have hmin := ((cycleLength_eq_iff hk).mp hτ).2
  intro m hm
  induction m with
  | zero =>
    rw [zero_add, pow_one, pow_zero, one_apply, mul_apply,
      ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ (not_not.mpr rfl), Equiv.swap_apply_left]
  | succ m ih =>
    have ih' := ih (Nat.lt_of_succ_lt hm)
    rw [pow_succ' _ (m + 1), mul_apply, ih', mul_apply,
      ofSubtype_apply_of_mem (p := (· ≠ x)) τ ((τ ^ m) y).2,
      show (τ ((τ ^ m) y)).1 = ((τ ^ (m + 1)) y).1 by rw [← mul_apply, ← pow_succ']]
    exact Equiv.swap_apply_of_ne_of_ne ((τ ^ (m + 1)) y).2
      (Subtype.coe_ne_coe.mpr (hmin (m + 1) (Nat.succ_pos m) hm))

private lemma pow_swap_ofSubtype_apply_of_not_sameCycle {α : Type*} [DecidableEq α] {x : α}
    {y : {z : α // z ≠ x}} {τ : Perm {z : α // z ≠ x}} {u : {z : α // z ≠ x}}
    (hnot : ¬ τ.SameCycle y u) :
    ∀ m : ℕ, ((Equiv.swap x y.1 * ofSubtype τ) ^ m) u.1 = ((τ ^ m) u).1 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply, ih, mul_apply,
      ofSubtype_apply_of_mem (p := (· ≠ x)) τ ((τ ^ m) u).2,
      show (τ ((τ ^ m) u)).1 = ((τ ^ (m + 1)) u).1 by rw [← mul_apply, ← pow_succ']]
    have hne_y : ((τ ^ (m + 1)) u).1 ≠ y.1 := fun heq ↦
      hnot (SameCycle.symm ⟨(m + 1 : ℕ), Subtype.ext heq⟩)
    exact Equiv.swap_apply_of_ne_of_ne ((τ ^ (m + 1)) u).2 hne_y

private lemma sameCycle_swap_ofSubtype_iff {α : Type*} [Finite α] [DecidableEq α] {x : α}
    {y : {z : α // z ≠ x}} {τ : Perm {z : α // z ≠ x}} {k : ℕ} (hk : 1 ≤ k)
    (hτ : τ.cycleLength y = k) (u : {z : α // z ≠ x}) :
    (Equiv.swap x y.1 * ofSubtype τ).SameCycle x u.1 ↔ τ.SameCycle y u := by
  let _ : Fintype α := Fintype.ofFinite α
  constructor
  · intro h
    by_contra hnot
    obtain ⟨i, _, _, hi⟩ := h.symm.exists_pow_eq (Equiv.swap x y.1 * ofSubtype τ)
    have heq := pow_swap_ofSubtype_apply_of_not_sameCycle hnot i
    rw [hi] at heq
    exact ((τ ^ i) u).2 heq.symm
  · intro ⟨a, ha⟩
    have hpos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk
    let r : ℕ := (a % (k : ℤ)).toNat
    have hr_lt : r < k := by
      have hmod := Int.emod_lt_of_pos a hpos
      omega
    have ha_eq : a = (r : ℤ) + (k : ℤ) * (a / (k : ℤ)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg a hpos.ne')]
      exact (Int.emod_add_mul_ediv a (k : ℤ)).symm
    have hper : (τ ^ ((k : ℤ) * (a / (k : ℤ)))) y = y := by
      rw [zpow_mul, zpow_natCast, ← hτ]
      exact Function.IsFixedPt.perm_zpow (pow_cycleLength_apply τ y) _
    have hpow_u : (τ ^ r) y = u := by
      rw [← ha, ha_eq, zpow_add, mul_apply, hper, zpow_natCast]
    refine ⟨(r + 1 : ℕ), ?_⟩
    rw [zpow_natCast, pow_swap_ofSubtype_apply_lt hk hτ r hr_lt, hpow_u]

private lemma cycleLength_swap_ofSubtype_of_not_sameCycle {α : Type*} [DecidableEq α] {x : α}
    {y : {z : α // z ≠ x}} {τ : Perm {z : α // z ≠ x}} {u : {z : α // z ≠ x}}
    (hnot : ¬ τ.SameCycle y u) :
    (Equiv.swap x y.1 * ofSubtype τ).cycleLength u.1 = τ.cycleLength u := by
  have hiff (m : ℕ) :
      (Equiv.swap x y.1 * ofSubtype τ).cycleLength u.1 ∣ m ↔ τ.cycleLength u ∣ m := by
    rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd,
      pow_swap_ofSubtype_apply_of_not_sameCycle hnot m, Subtype.coe_inj]
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

private lemma card_filter_cycleLength_eq_and_avoid_compl
    {α : Type*} [Fintype α] [DecidableEq α] (x : α) (k : ℕ) :
    ∀ (m : ℕ) (_hm : m + 1 ≤ Fintype.card α),
      #(Finset.univ.filter fun σ : Perm α ↦
          σ.cycleLength x = m + 1 ∧ ∀ z : α, ¬ σ.SameCycle x z → k < σ.cycleLength z) =
        (Fintype.card α - 1).descFactorial m *
          avoidCyclesCount (Fin (Fintype.card α - (m + 1))) k := by
  intro m hm
  induction m generalizing α with
  | zero =>
    rw [Nat.descFactorial_zero, one_mul, ← Fintype.card_subtype]
    let eSub : {z : α // z ≠ x} ≃ Fin (Fintype.card α - 1) :=
      Fintype.equivFinOfCardEq (by
        rw [Fintype.card_of_subtype ({x}ᶜ : Finset α) (by simp), Finset.card_compl,
          Finset.card_singleton])
    have heq_count :
        avoidCyclesCount (Fin (Fintype.card α - 1)) k =
          avoidCyclesCount {z : α // z ≠ x} k :=
      avoidCyclesCount_congr eSub.symm k
    rw [heq_count, avoidCyclesCount_def, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun σ ↦
          have hfix : σ.1 x = x := (cycleLength_eq_one_iff σ.1 x).mp σ.2.1
          have hmem : ∀ z : α, σ.1 z ≠ x ↔ z ≠ x :=
            fun z ↦ ⟨fun hz hzx ↦ hz (hzx ▸ hfix),
              fun hz htz ↦ hz (σ.1.injective (htz.trans hfix.symm))⟩
          ⟨σ.1.subtypePerm hmem, fun j hj ↦ ?_⟩
        invFun := fun τ ↦ ⟨ofSubtype τ.1, ?_⟩
        left_inv := fun σ ↦ Subtype.ext <| by
          ext z
          by_cases hz : z = x
          · subst hz
            have hfix : σ.1 z = z := (cycleLength_eq_one_iff σ.1 z).mp σ.2.1
            simp [ofSubtype_apply_of_not_mem (p := (· ≠ z)) _ (not_not.mpr rfl), hfix]
          · simp [ofSubtype_apply_of_mem (p := (· ≠ x)) _ hz]
        right_inv := fun τ ↦ Subtype.ext <| by
          ext ⟨z, hz⟩
          simp }
    · have hforall : ∀ u : {z : α // z ≠ x}, k < (σ.1.subtypePerm hmem).cycleLength u := by
        intro u
        rw [cycleLength_subtypePerm]
        refine σ.2.2 u.1 fun hsame ↦ u.2 (hsame.eq_of_left hfix).symm
      exact (forall_cycleCount_eq_zero_iff_forall_lt_cycleLength _ k).mpr hforall j hj
    · have hfix : (ofSubtype τ.1) x = x :=
        ofSubtype_apply_of_not_mem (p := (· ≠ x)) τ.1 (not_not.mpr rfl)
      refine ⟨(cycleLength_eq_one_iff _ x).mpr hfix, fun z hz ↦ ?_⟩
      have hne : z ≠ x := fun hzx ↦ by subst hzx; exact hz (SameCycle.refl _ z)
      have hlt := (forall_cycleCount_eq_zero_iff_forall_lt_cycleLength τ.1 k).mp τ.2 ⟨z, hne⟩
      have hcl : (ofSubtype τ.1).cycleLength z = τ.1.cycleLength ⟨z, hne⟩ := by
        have hpow (r : ℕ) : ((ofSubtype τ.1) ^ r) z = ((τ.1 ^ r) ⟨z, hne⟩).1 := by
          induction r with
          | zero => rfl
          | succ r ih => simp [pow_succ', ih]
        have hiff (r : ℕ) : (ofSubtype τ.1).cycleLength z ∣ r ↔ τ.1.cycleLength ⟨z, hne⟩ ∣ r := by
          rw [← pow_apply_eq_self_iff_cycleLength_dvd, ← pow_apply_eq_self_iff_cycleLength_dvd,
            hpow r]
          exact Subtype.ext_iff (a2 := ⟨z, hne⟩).symm
        exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)
      rwa [hcl]
  | succ m ih =>
    rw [← Fintype.card_subtype]
    have hcard_ne : Fintype.card {z : α // z ≠ x} = Fintype.card α - 1 := by
      rw [Fintype.card_of_subtype ({x}ᶜ : Finset α) (by simp), Finset.card_compl,
        Finset.card_singleton]
    let e := cycleLengthSuccEquiv x (Nat.succ_pos m)
    have hpred_iff (σ : {σ : Perm α // σ.cycleLength x = (m + 1) + 1}) :
        (∀ z : α, ¬ σ.1.SameCycle x z → k < σ.1.cycleLength z) ↔
          (∀ u : {z : α // z ≠ x}, ¬ (e σ).2.1.SameCycle (e σ).1 u →
            k < (e σ).2.1.cycleLength u) := by
      have hσ_eq : σ.1 = Equiv.swap x (e σ).1.1 * ofSubtype (e σ).2.1 := by
        have hsymm := congrArg
          (fun q : {σ : Perm α // σ.cycleLength x = (m + 1) + 1} ↦ (q : Perm α))
          (e.symm_apply_apply σ)
        rw [cycleLengthSuccEquiv_symm_apply_coe] at hsymm
        exact hsymm.symm
      rw [hσ_eq]
      constructor
      · intro h u hnot
        have hnot' : ¬ (Equiv.swap x (e σ).1.1 * ofSubtype (e σ).2.1).SameCycle x u.1 :=
          fun hs ↦ hnot ((sameCycle_swap_ofSubtype_iff (Nat.succ_pos m) (e σ).2.2 u).mp hs)
        have hlt := h u.1 hnot'
        rwa [cycleLength_swap_ofSubtype_of_not_sameCycle hnot] at hlt
      · intro h z hnot
        by_cases hzx : z = x
        · subst hzx
          exact False.elim (hnot (SameCycle.refl _ z))
        · have hnot' : ¬ (e σ).2.1.SameCycle (e σ).1 ⟨z, hzx⟩ :=
            fun hs ↦ hnot ((sameCycle_swap_ofSubtype_iff (Nat.succ_pos m) (e σ).2.2 ⟨z, hzx⟩).mpr
              hs)
          rw [cycleLength_swap_ofSubtype_of_not_sameCycle hnot']
          exact h ⟨z, hzx⟩ hnot'
    let P : Perm α → Prop := fun σ ↦ ∀ z : α, ¬ σ.SameCycle x z → k < σ.cycleLength z
    let Q : (y : {z : α // z ≠ x}) → Perm {z : α // z ≠ x} → Prop :=
      fun y τ ↦ ∀ u : {z : α // z ≠ x}, ¬ τ.SameCycle y u → k < τ.cycleLength u
    have hcongr :
        {σ : Perm α // σ.cycleLength x = (m + 1) + 1 ∧ P σ} ≃
          (y : {z : α // z ≠ x}) × {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = m + 1 ∧ Q y τ} :=
      ({ toFun := fun σ ↦ ⟨⟨σ.1, σ.2.1⟩, σ.2.2⟩
         invFun := fun s ↦ ⟨s.1.1, s.1.2, s.2⟩
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl } :
          {σ : Perm α // σ.cycleLength x = (m + 1) + 1 ∧ P σ} ≃
            {s : {σ : Perm α // σ.cycleLength x = m.succ + 1} // P s.1}).trans
        ((Equiv.subtypeEquiv e fun s ↦ hpred_iff s).trans
          ({ toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2.1, p.1.2.2, p.2⟩⟩
             invFun := fun q ↦ ⟨⟨q.1, ⟨q.2.1, q.2.2.1⟩⟩, q.2.2.2⟩
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl } :
              {p : (y : {z : α // z ≠ x}) ×
                  {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = m.succ} // Q p.1 p.2.1} ≃
                (y : {z : α // z ≠ x}) ×
                  {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = m + 1 ∧ Q y τ}))
    rw [Fintype.card_congr hcongr, Fintype.card_sigma]
    have hstep (y : {z : α // z ≠ x}) :
        Fintype.card {τ : Perm {z : α // z ≠ x} // τ.cycleLength y = m + 1 ∧ Q y τ} =
          (Fintype.card α - 2).descFactorial m *
            avoidCyclesCount (Fin (Fintype.card α - ((m + 1) + 1))) k := by
      rw [Fintype.card_subtype, ih y (by omega), hcard_ne, Nat.sub_sub, Nat.sub_sub,
        show (1 + 1 : ℕ) = 2 by rfl, show 1 + (m + 1) = (m + 1) + 1 by omega]
    simp_rw [hstep, Finset.sum_const, Finset.card_univ, hcard_ne, smul_eq_mul, ← mul_assoc]
    congr 1
    have hpred : Fintype.card α - 1 = (Fintype.card α - 2) + 1 := by omega
    rw [hpred, Nat.succ_descFactorial_succ]

/-- Combinatorial cycle-contraction recurrence for short-cycle avoidance: for $m \ge 1$ and
$k \in \mathbb{N}$, $m \cdot \mathrm{avoidCyclesProb}\ m\ k$ equals
$\sum_{r = 0}^{m - k - 1} \mathrm{avoidCyclesProb}\ r\ k$. -/
theorem nat_mul_avoidCyclesProb {m k : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * avoidCyclesProb m k = ∑ r ∈ Finset.range (m - k), avoidCyclesProb r k := by
  rcases le_or_gt m k with hmk | hkm
  · rw [avoidCyclesProb_eq_zero_of_pos_of_le hm hmk, mul_zero, Nat.sub_eq_zero_of_le hmk,
      Finset.range_zero, Finset.sum_empty]
  · let x : Fin m := ⟨0, hm⟩
    let S :=
      (Finset.univ : Finset (Perm (Fin m))).filter
        fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0
    have hmaps : _root_.Set.MapsTo (fun σ : Perm (Fin m) ↦ σ.cycleLength x) S (Finset.Ioc k m) := by
      intro σ hσ
      have hσ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
      have hlt := (forall_cycleCount_eq_zero_iff_forall_lt_cycleLength σ k).mp hσ' x
      have hle : σ.cycleLength x ≤ m := by simpa using σ.cycleLength_le_card x
      exact Finset.mem_Ioc.mpr ⟨hlt, hle⟩
    have hcount :
        avoidCyclesCount (Fin m) k =
          ∑ l ∈ Finset.Ioc k m,
            (m - 1).descFactorial (l - 1) * avoidCyclesCount (Fin (m - l)) k := by
      rw [avoidCyclesCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      obtain ⟨hlk, hlm⟩ := Finset.mem_Ioc.mp hl
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ l by omega)
      have hfilt :
          S.filter (fun σ : Perm (Fin m) ↦ σ.cycleLength x = r + 1) =
            Finset.univ.filter fun σ : Perm (Fin m) ↦
              σ.cycleLength x = r + 1 ∧ ∀ z : Fin m, ¬ σ.SameCycle x z → k < σ.cycleLength z := by
        ext σ
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [forall_cycleCount_eq_zero_iff_forall_lt_cycleLength]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun z _ ↦ h1 z⟩, fun ⟨h1, h2⟩ ↦ ⟨fun z ↦ ?_, h1⟩⟩
        by_cases hsame : σ.SameCycle x z
        · rw [← hsame.cycleLength_eq, h1]
          omega
        · exact h2 z hsame
      have hcard_r := card_filter_cycleLength_eq_and_avoid_compl x k r (by simpa using hlm)
      rw [Fintype.card_fin] at hcard_r
      rw [hfilt, Nat.add_sub_cancel]
      convert hcard_r
    have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [avoidCyclesProb_eq_avoidCyclesCount, hfac_m, ← mul_div_assoc,
      mul_div_mul_left _ _ hm0, hcount, Nat.cast_sum, Finset.sum_div]
    have hsum_ioc :
        ∑ l ∈ Finset.Ioc k m,
            ((Nat.cast ((m - 1).descFactorial (l - 1) *
              avoidCyclesCount (Fin (m - l)) k) : ℝ)) /
              ((m - 1).factorial : ℝ) =
          ∑ l ∈ Finset.Ioc k m, avoidCyclesProb (m - l) k := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      obtain ⟨hlk, hlm⟩ := Finset.mem_Ioc.mp hl
      have hsub_le : l - 1 ≤ m - 1 := by omega
      have hfac :
          ((m - l).factorial : ℝ) * ((m - 1).descFactorial (l - 1) : ℝ) =
            ((m - 1).factorial : ℝ) := by
        have hnat : (m - 1) - (l - 1) = m - l := by omega
        exact_mod_cast hnat ▸ Nat.factorial_mul_descFactorial hsub_le
      have hd_pos : ((m - 1).descFactorial (l - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hsub_le).ne'
      rw [Nat.cast_mul, avoidCyclesProb_eq_avoidCyclesCount, ← hfac,
        mul_comm ((m - l).factorial : ℝ), mul_div_mul_left _ _ hd_pos]
    rw [hsum_ioc]
    refine Finset.sum_bij (fun l _ ↦ m - l) (fun l hl ↦ ?_) (fun l₁ hl₁ l₂ hl₂ h ↦ ?_)
      (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
    · have hl' := Finset.mem_Ioc.mp hl
      exact Finset.mem_range.mpr (by omega)
    · have hl₁' := Finset.mem_Ioc.mp hl₁
      have hl₂' := Finset.mem_Ioc.mp hl₂
      omega
    · have hr' := Finset.mem_range.mp hr
      exact ⟨m - r, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩

end AvoidCycles

section JointCyclePrefixAndPoisson

private lemma sum_replicate_sum_fin {k : ℕ} (c : Fin k → ℕ) :
    (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)).sum = ∑ i : Fin k, (i.1 + 1) * c i := by
  have hom : (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)).sum =
      ∑ i : Fin k, (Multiset.replicate (c i) (i.1 + 1)).sum := by
    change Multiset.sumAddMonoidHom (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)) = _
    exact map_sum Multiset.sumAddMonoidHom _ _
  rw [hom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]

private lemma count_sum_replicate_fin {k : ℕ} (c : Fin k → ℕ) (j : ℕ) :
    (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)).count j =
      if hj : 1 ≤ j ∧ j ≤ k then c ⟨j - 1, by omega⟩ else 0 := by
  have hom : (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)).count j =
      ∑ i : Fin k, (Multiset.replicate (c i) (i.1 + 1)).count j := by
    change Multiset.countAddMonoidHom j (∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)) = _
    exact map_sum (Multiset.countAddMonoidHom j) _ _
  rw [hom]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j - 1, by omega⟩]
    · simp [Nat.sub_add_cancel hj.1]
    · intro i _ hi
      rw [Multiset.count_replicate, ite_eq_right]
      intro heq
      apply hi
      ext
      dsimp only
      omega
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right]
    intro heq
    apply hj
    omega

private noncomputable def partitionPrefixEquiv {n k : ℕ} (c : Fin k → ℕ)
    (hS : ∑ i : Fin k, (i.1 + 1) * c i ≤ n) :
    {μ : n.Partition // ∀ i : Fin k, μ.parts.count (i.1 + 1) = c i} ≃
      {ν : (n - ∑ i : Fin k, (i.1 + 1) * c i).Partition //
        ∀ j ∈ Finset.Icc 1 k, ν.parts.count j = 0} :=
  let pref : Multiset ℕ := ∑ i : Fin k, Multiset.replicate (c i) (i.1 + 1)
  have hpref_sum : pref.sum = ∑ i : Fin k, (i.1 + 1) * c i := sum_replicate_sum_fin c
  have hpref_small (μ : n.Partition) (hμ : ∀ i : Fin k, μ.parts.count (i.1 + 1) = c i) :
      μ.parts.filter (· ≤ k) = pref := by
    rw [Multiset.ext]
    intro j
    rw [count_sum_replicate_fin c j]
    split_ifs with hj
    · rw [Multiset.count_filter, ite_eq_left hj.2]
      simpa [Nat.sub_add_cancel hj.1] using hμ ⟨j - 1, by omega⟩
    · by_cases hjk : j ≤ k
      · have hj0 : j = 0 := by omega
        subst hj0
        rw [Multiset.count_filter, ite_eq_left (Nat.zero_le k), Nat.Partition.count_parts_zero]
      · rw [Multiset.count_filter, ite_eq_right hjk]
  have hpref_filter_gt : pref.filter (k < ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro j hj
    have hc : pref.count j ≠ 0 := (Multiset.count_pos.mpr hj).ne'
    rw [count_sum_replicate_fin c j] at hc
    split_ifs at hc with hjk
    · omega
    · exact False.elim (hc rfl)
  { toFun := fun μ ↦
      have hsplit : pref + μ.1.parts.filter (k < ·) = μ.1.parts := by
        rw [← hpref_small μ.1 μ.2]
        simpa [not_le] using Multiset.filter_add_not (· ≤ k) μ.1.parts
      ⟨⟨μ.1.parts.filter (k < ·),
          fun hi ↦ μ.1.parts_pos (Multiset.mem_of_mem_filter hi),
          by
            have hs := congrArg Multiset.sum hsplit
            rw [Multiset.sum_add, hpref_sum, μ.1.parts_sum] at hs
            omega⟩,
        fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          rw [Multiset.count_filter, ite_eq_right (by omega)]⟩
    invFun := fun ν ↦
      ⟨⟨pref + ν.1.parts,
          fun {j} hj ↦ by
            rcases Multiset.mem_add.mp hj with hj1 | hj2
            · have hc := Multiset.count_pos.mpr hj1
              rw [count_sum_replicate_fin c j] at hc
              split_ifs at hc with hjk
              · omega
              · omega
            · exact ν.1.parts_pos hj2,
          by rw [Multiset.sum_add, hpref_sum, ν.1.parts_sum, add_tsub_cancel_of_le hS]⟩,
        fun i ↦ by
          rw [Multiset.count_add, count_sum_replicate_fin c (i.1 + 1),
            dite_eq_left ⟨Nat.succ_pos _, i.2⟩,
            ν.2 (i.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩), add_zero]
          rfl⟩
    left_inv := fun μ ↦ Subtype.ext <| Nat.Partition.ext <| by
      change pref + μ.1.parts.filter (k < ·) = μ.1.parts
      rw [← hpref_small μ.1 μ.2]
      simpa [not_le] using Multiset.filter_add_not (· ≤ k) μ.1.parts
    right_inv := fun ν ↦ Subtype.ext <| Nat.Partition.ext <| by
      change (pref + ν.1.parts).filter (k < ·) = ν.1.parts
      rw [Multiset.filter_add, hpref_filter_gt, zero_add, Multiset.filter_eq_self]
      intro j hj
      by_contra hle
      have hj_pos : 1 ≤ j := ν.1.parts_pos hj
      have hc := ν.2 j (Finset.mem_Icc.mpr ⟨hj_pos, not_lt.mp hle⟩)
      exact (Multiset.count_pos.mpr hj).ne' hc }

private lemma zPart_partitionPrefixEquiv {n k : ℕ} (c : Fin k → ℕ)
    (hS : ∑ i : Fin k, (i.1 + 1) * c i ≤ n)
    (μ : {μ : n.Partition // ∀ i : Fin k, μ.parts.count (i.1 + 1) = c i}) :
    TauCeti.zPart μ.1 =
      (∏ i : Fin k, (i.1 + 1) ^ c i * (c i).factorial) *
        TauCeti.zPart (partitionPrefixEquiv c hS μ).1 := by
  let ν := (partitionPrefixEquiv c hS μ).1
  let s : Finset ℕ := Finset.Icc 1 k ∪ ν.parts.toFinset
  have hsub : μ.1.parts.toFinset ⊆ s := by
    intro j hj
    rw [Multiset.mem_toFinset] at hj
    rcases le_or_gt j k with hjk | hkj
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨μ.1.parts_pos hj, hjk⟩)
    · refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ?_)
      change j ∈ μ.1.parts.filter (k < ·)
      exact Multiset.mem_filter.mpr ⟨hj, hkj⟩
  have hdisj : _root_.Disjoint (Finset.Icc 1 k) ν.parts.toFinset := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    have hj1' := Finset.mem_Icc.mp hj1
    have hj2' : k < j := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hj2)).2
    omega
  rw [TauCeti.zPart_eq_prod_of_subset μ.1 hsub, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun j hj ↦ ⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun i _ ↦ ?_) (fun j hj ↦ ?_)
    · have hj₁' := Finset.mem_Icc.mp hj₁
      have hj₂' := Finset.mem_Icc.mp hj₂
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · exact ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩, Fin.ext (by simp)⟩
    · have hj' := Finset.mem_Icc.mp hj
      have hcnt : μ.1.parts.count j = c ⟨j - 1, by omega⟩ := by
        simpa [Nat.sub_add_cancel hj'.1] using μ.2 ⟨j - 1, by omega⟩
      simp [hcnt, Nat.sub_add_cancel hj'.1]
  · rw [TauCeti.zPart_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hkj : k < j := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hj)).2
    have hcnt : μ.1.parts.count j = ν.parts.count j := by
      change μ.1.parts.count j = (μ.1.parts.filter (k < ·)).count j
      rw [Multiset.count_filter, ite_eq_left hkj]
    rw [hcnt, TauCeti.partMultiplicity_eq_count]

private lemma card_perm_filter_eq_sum_zPart_inv (n : ℕ) (P : n.Partition → Prop)
    [DecidablePred P] :
    (#(Finset.univ.filter fun σ : Perm (Fin n) ↦
        P ⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
          by rw [σ.partition.parts_sum, Fintype.card_fin]⟩) : ℝ) / (n.factorial : ℝ) =
      ∑ μ ∈ Finset.univ.filter P, (TauCeti.zPart μ : ℝ)⁻¹ := by
  let S : Finset (Perm (Fin n)) :=
    Finset.univ.filter fun σ : Perm (Fin n) ↦
      P ⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
        by rw [σ.partition.parts_sum, Fintype.card_fin]⟩
  let toPart (σ : Perm (Fin n)) : n.Partition :=
    ⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
      by rw [σ.partition.parts_sum, Fintype.card_fin]⟩
  have hmaps : _root_.Set.MapsTo toPart S (Finset.univ.filter P) := fun σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hfib : S.filter (fun σ ↦ toPart σ = μ) =
      Finset.univ.filter (fun σ : Perm (Fin n) ↦ σ.partition.parts = μ.parts) := by
    ext σ
    simp only [S, toPart, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ congrArg Nat.Partition.parts h, fun h ↦ ?_⟩
    have hp : (⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
        by rw [σ.partition.parts_sum, Fintype.card_fin]⟩ : n.Partition) = μ :=
      Nat.Partition.ext h
    exact ⟨hp ▸ (Finset.mem_filter.mp hμ).2, hp⟩
  rw [hfib, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have hmul := TauCeti.card_partition_parts_mul_zPart_fin n μ
  have hmulR : (Nat.card {σ : Perm (Fin n) // σ.partition.parts = μ.parts} : ℝ) *
      (TauCeti.zPart μ : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hmul
  have hz0 : (TauCeti.zPart μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos μ).ne'
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hn0, mul_comm, eq_mul_inv_iff_mul_eq₀ hz0, hmulR]

/-- Exact joint cycle-prefix probability under the uniform measure on
$\mathrm{Perm}(\mathrm{Fin}\ n)$: the probability that the first $k$ cycle counts equal
$c : \mathrm{Fin}\ k \to \mathbb{N}$ vanishes if $\sum_{i < k} (i + 1) c_i > n$, and otherwise
equals $\bigl(\prod_{i < k} ((i + 1)^{c_i} c_i!)^{-1}\bigr) \cdot
\mathrm{avoidCyclesProb}\bigl(n - \sum_{i < k} (i + 1) c_i,\, k\bigr)$. -/
theorem uniformMeasure_real_cycleCount_fin_eq (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (c : Fin k → ℕ) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.1 + 1) = c i} =
      if ∑ i : Fin k, (i.1 + 1) * c i ≤ n then
        (∏ i : Fin k, ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.1 + 1) * c i) k
      else 0 := by
  classical
  rw [uniformMeasure_real_setOf, Fintype.card_fin]
  split_ifs with hS
  · let P : n.Partition → Prop := fun μ ↦ ∀ i : Fin k, μ.parts.count (i.1 + 1) = c i
    let Q : (n - ∑ i : Fin k, (i.1 + 1) * c i).Partition → Prop :=
      fun ν ↦ ∀ j ∈ Finset.Icc 1 k, ν.parts.count j = 0
    have hfilt_eq :
        Finset.univ.filter (fun σ : Perm (Fin n) ↦ ∀ i : Fin k, σ.cycleCount (i.1 + 1) = c i) =
          Finset.univ.filter (fun σ : Perm (Fin n) ↦
            P ⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
              by rw [σ.partition.parts_sum, Fintype.card_fin]⟩) := by
      ext σ
      simp_rw [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [P, cycleCount_eq_count_parts_partition]
    rw [hfilt_eq, card_perm_filter_eq_sum_zPart_inv n P]
    let e := partitionPrefixEquiv c hS
    have hsum_eq :
        ∑ μ ∈ Finset.univ.filter P, (TauCeti.zPart μ : ℝ)⁻¹ =
          ∑ ν ∈ Finset.univ.filter Q,
            ((∏ i : Fin k, ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
              (TauCeti.zPart ν : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun μ hμ ↦ (e ⟨μ, (Finset.mem_filter.mp hμ).2⟩).1)
        (fun μ hμ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (e ⟨μ, (Finset.mem_filter.mp hμ).2⟩).2⟩)
        (fun μ₁ hμ₁ μ₂ hμ₂ h ↦
          congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun ν hν ↦ ?_) (fun μ hμ ↦ ?_)
      · refine ⟨(e.symm ⟨ν, (Finset.mem_filter.mp hν).2⟩).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (e.symm ⟨ν, (Finset.mem_filter.mp hν).2⟩).2⟩, ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨ν, (Finset.mem_filter.mp hν).2⟩)
      · have hz := zPart_partitionPrefixEquiv c hS ⟨μ, (Finset.mem_filter.mp hμ).2⟩
        have hzR : (TauCeti.zPart μ : ℝ) =
            (∏ i : Fin k, (((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ)) *
              (TauCeti.zPart (e ⟨μ, (Finset.mem_filter.mp hμ).2⟩).1 : ℝ) := by
          exact_mod_cast hz
        rw [hzR, mul_inv, Finset.prod_inv_distrib]
    rw [hsum_eq, ← Finset.mul_sum]
    congr 1
    let m := n - ∑ i : Fin k, (i.1 + 1) * c i
    have hfilt_m :
        ((Finset.univ : Finset (Perm (Fin m))).filter
            fun σ ↦ ∀ j ∈ Finset.Icc 1 k, σ.cycleCount j = 0) =
          Finset.univ.filter (fun σ : Perm (Fin m) ↦
            Q ⟨σ.partition.parts, fun {i} ↦ σ.partition.parts_pos,
              by rw [σ.partition.parts_sum, Fintype.card_fin]⟩) := by
      ext σ
      simp_rw [Finset.mem_filter, Finset.mem_univ, true_and]
      simp [Q, cycleCount_eq_count_parts_partition]
    rw [avoidCyclesProb_eq_avoidCyclesCount, avoidCyclesCount_def, hfilt_m,
      card_perm_filter_eq_sum_zPart_inv m Q]
  · have hemp :
        Finset.univ.filter (fun σ : Perm (Fin n) ↦ ∀ i : Fin k, σ.cycleCount (i.1 + 1) = c i) =
          ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      have hc := (Finset.mem_filter.mp hσ).2
      have hle := σ.sum_mul_cycleCount_le_card k
      rw [Fintype.card_fin] at hle
      have hsum : ∑ i : Fin k, (i.1 + 1) * c i = ∑ j ∈ Finset.Icc 1 k, j * σ.cycleCount j := by
        refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
          (fun j hj ↦ ⟨⟨j - 1, by have := Finset.mem_Icc.mp hj; omega⟩,
            Finset.mem_univ _, by have := Finset.mem_Icc.mp hj; dsimp only; omega⟩)
          (fun i _ ↦ by rw [hc i])
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Exact singleton probability under the finite product of independent Poisson measures with
rates $1 / (i + 1)$ for $0 \le i < k$. -/
theorem poissonCycleProduct_real_singleton (k : ℕ) (c : Fin k → ℕ) :
    (Measure.pi fun i : Fin k ↦
        ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩).real {c} =
      Real.exp (-(harmonic k : ℝ)) *
        ∏ i : Fin k, ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹ := by
  have hσ : ∀ i : Fin k, SigmaFinite
      (ProbabilityTheory.poissonMeasure (NNReal.mk ((i.1 : ℝ) + 1)⁻¹ (by positivity))) :=
    fun _ ↦ inferInstance
  have hsing :
      (Measure.pi fun i : Fin k ↦
          ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩) {c} =
        ∏ i : Fin k,
          ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩ {c i} :=
    @Measure.pi_singleton (Fin k) (fun _ ↦ ℕ) _ _
      (fun i : Fin k ↦ ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩)
      hσ c
  rw [measureReal_def, hsing, ENNReal.toReal_prod]
  have hterm (i : Fin k) :
      ((ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩) {c i}).toReal =
        Real.exp (-((i.1 : ℝ) + 1)⁻¹) *
          ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹ := by
    have hpm := ProbabilityTheory.poissonMeasure_real_singleton
      (NNReal.mk ((i.1 : ℝ) + 1)⁻¹ (by positivity)) (c i)
    rw [← measureReal_def]
    refine hpm.trans ?_
    simp [inv_pow, div_eq_mul_inv]
    ring
  simp_rw [hterm, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  have hharm : (harmonic k : ℝ) = ∑ i : Fin k, ((i.1 : ℝ) + 1)⁻¹ := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    refine Finset.sum_bij (fun j hj ↦ ⟨j - 1, by
        have hj' := Finset.mem_Icc.mp hj
        omega⟩) (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun i _ ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.2⟩, Fin.ext (by simp)⟩)
      (fun j hj ↦ ?_)
    · have hj₁' := Finset.mem_Icc.mp hj₁
      have hj₂' := Finset.mem_Icc.mp hj₂
      have hval := congrArg Fin.val h
      dsimp only at hval
      omega
    · have hj' := Finset.mem_Icc.mp hj
      simp only [Rat.cast_inv, Rat.cast_natCast]
      congr 1
      exact_mod_cast (Nat.sub_add_cancel hj'.1).symm
  rw [hharm]

/-- Exact multiplicative Poisson comparison for the joint law of the first $k$ cycle counts of a
uniform random permutation in $\mathrm{Perm}(\mathrm{Fin}\ n)$. -/
theorem uniformMeasure_real_cycleCount_fin_eq_poissonMeasure (n k : ℕ)
    [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))]
    (c : Fin k → ℕ) :
    (uniformMeasure (Fin n)).real {σ : Perm (Fin n) | ∀ i : Fin k, σ.cycleCount (i.1 + 1) = c i} =
      (Measure.pi fun i : Fin k ↦
          ProbabilityTheory.poissonMeasure ⟨((i.1 : ℝ) + 1)⁻¹, by positivity⟩).real {c} *
        (if ∑ i : Fin k, (i.1 + 1) * c i ≤ n then
          Real.exp (harmonic k : ℝ) * avoidCyclesProb (n - ∑ i : Fin k, (i.1 + 1) * c i) k
        else 0) := by
  rw [uniformMeasure_real_cycleCount_fin_eq, poissonCycleProduct_real_singleton]
  split_ifs with hS
  · calc
      (∏ i : Fin k, ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
          avoidCyclesProb (n - ∑ i : Fin k, (i.1 + 1) * c i) k =
        (Real.exp (-(harmonic k : ℝ)) * Real.exp (harmonic k : ℝ)) *
          ((∏ i : Fin k, ((((i.1 : ℝ) + 1) ^ c i) * ((c i).factorial : ℝ))⁻¹) *
            avoidCyclesProb (n - ∑ i : Fin k, (i.1 + 1) * c i) k) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ = _ := by ring
  · rw [mul_zero]

end JointCyclePrefixAndPoisson

section Witnesses

private lemma cycleCount_finRotate_three_eq {k : ℕ} (hk : 1 ≤ k) :
    k * (finRotate 3).cycleCount k = if k = 3 then 3 else 0 := by
  have hlen (x : Fin 3) : (finRotate 3).cycleLength x = 3 := by
    rw [cycleLength_eq_iff (by decide : 0 < 3)]
    refine ⟨?_, fun m hm0 hm3 ↦ ?_⟩
    · fin_cases x <;> decide
    · interval_cases m <;> fin_cases x <;> decide
  rw [mul_cycleCount_eq_card_filter_cycleLength]
  simp_rw [hlen]
  split_ifs with h3
  · subst h3
    simp
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact fun x hx ↦ h3 (Finset.mem_filter.mp hx).2.symm

private lemma cycleCount_swap01_fin_three_eq {k : ℕ} (hk : 1 ≤ k) :
    k * (Equiv.swap (0 : Fin 3) 1).cycleCount k = if k = 1 then 1 else if k = 2 then 2 else 0 := by
  have h0 : (Equiv.swap (0 : Fin 3) 1).cycleLength 0 = 2 := by
    rw [cycleLength_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    have : m = 1 := by omega
    subst this
    decide
  have h1 : (Equiv.swap (0 : Fin 3) 1).cycleLength 1 = 2 := by
    rw [cycleLength_eq_iff (by decide : 0 < 2)]
    refine ⟨by decide, fun m hm0 hm2 ↦ ?_⟩
    have : m = 1 := by omega
    subst this
    decide
  have h2 : (Equiv.swap (0 : Fin 3) 1).cycleLength 2 = 1 := by
    rw [cycleLength_eq_one_iff]
    decide
  have hlen (x : Fin 3) :
      (Equiv.swap (0 : Fin 3) 1).cycleLength x = if x = 2 then 1 else 2 := by
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
  rw [mul_cycleCount_eq_card_filter_cycleLength]
  simp_rw [hlen]
  have heq : (Finset.univ.filter fun x : Fin 3 ↦ (if x = 2 then 1 else 2) = k) =
      if k = 1 then {2} else if k = 2 then {0, 1} else ∅ := by
    split_ifs with h1' h2'
    · subst h1'; ext x; fin_cases x <;> decide
    · subst h2'; ext x; fin_cases x <;> decide
    · ext x; fin_cases x <;> simp [Ne.symm h1', Ne.symm h2']
  rw [heq]
  split_ifs with h1' h2'
  · simp
  · simp [Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)]
  · simp

/-- Concrete cycle-count separation witness on `Fin 3`: `finRotate 3` avoids cycles of length
$1$ and $2$ while having one $3$-cycle, whereas `Equiv.swap 0 1` has one $1$-cycle and one
$2$-cycle and does not avoid cycles of length $1$ and $2$. -/
theorem exists_cycleCount_ne_fin_three :
    ∃ σ τ : Perm (Fin 3),
      (∀ j ∈ Finset.Icc 1 2, σ.cycleCount j = 0) ∧
      σ.cycleCount 3 = 1 ∧
      τ.cycleCount 1 = 1 ∧
      τ.cycleCount 2 = 1 ∧
      ¬ (∀ j ∈ Finset.Icc 1 2, τ.cycleCount j = 0) := by
  have hrot1 : (finRotate 3).cycleCount 1 = 0 := by
    have h := cycleCount_finRotate_three_eq (k := 1) le_rfl
    rw [one_mul] at h
    exact h
  have hrot2 : (finRotate 3).cycleCount 2 = 0 := by
    have h := cycleCount_finRotate_three_eq (k := 2) (by decide)
    rw [ite_eq_right (by decide)] at h
    omega
  have hrot3 : (finRotate 3).cycleCount 3 = 1 := by
    have h := cycleCount_finRotate_three_eq (k := 3) (by decide)
    rw [ite_eq_left rfl] at h
    omega
  have hsw1 : (Equiv.swap (0 : Fin 3) 1).cycleCount 1 = 1 := by
    have h := cycleCount_swap01_fin_three_eq (k := 1) le_rfl
    rw [one_mul] at h
    exact h
  have hsw2 : (Equiv.swap (0 : Fin 3) 1).cycleCount 2 = 1 := by
    have h := cycleCount_swap01_fin_three_eq (k := 2) (by decide)
    rw [ite_eq_right (by decide), ite_eq_left rfl] at h
    omega
  refine ⟨finRotate 3, Equiv.swap 0 1, ?_, hrot3, hsw1, hsw2, ?_⟩
  · intro j hj
    have hj' := Finset.mem_Icc.mp hj
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> assumption
  · intro h
    have h1 := h 1 (Finset.mem_Icc.mpr ⟨by decide, by decide⟩)
    omega

/-- Concrete evaluation on `Fin 4`: the probability of avoiding $1$-cycles (derangements on four
elements) equals `3 / 8`. -/
theorem avoidCyclesProb_four_one : avoidCyclesProb 4 1 = 3 / 8 := by
  have h4 := nat_mul_avoidCyclesProb (m := 4) (k := 1) (by decide)
  have h3 := nat_mul_avoidCyclesProb (m := 3) (k := 1) (by decide)
  have h2 := nat_mul_avoidCyclesProb (m := 2) (k := 1) (by decide)
  have h1 : avoidCyclesProb 1 1 = 0 := avoidCyclesProb_eq_zero_of_pos_of_le le_rfl le_rfl
  rw [show (4 - 1 : ℕ) = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h4
  rw [show (3 - 1 : ℕ) = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at h3
  rw [show (2 - 1 : ℕ) = 1 by decide, Finset.sum_range_one] at h2
  simp only [avoidCyclesProb_zero] at h4 h3 h2
  norm_num at h4 h3 h2
  linarith

/-- Active probability-space witness on `Perm (Fin 4)` equipped with `⊤`, realizing
`avoidCyclesProb 4 1 = 3 / 8` and the exact cycle-prefix law at `c = ![1, 0]`. -/
theorem exists_measurableSpace_perm_fin_four_cycleCount :
    ∃ (m : MeasurableSpace (Perm (Fin 4))),
      @IsProbabilityMeasure (Perm (Fin 4)) m (@uniformMeasure (Fin 4) m) ∧
      (@uniformMeasure (Fin 4) m).real
        {σ : Perm (Fin 4) | ∀ j ∈ Finset.Icc 1 1, σ.cycleCount j = 0} = 3 / 8 ∧
      (@uniformMeasure (Fin 4) m).real
        {σ : Perm (Fin 4) | ∀ i : Fin 2, σ.cycleCount (i.1 + 1) = ![1, 0] i} = 1 / 3 := by
  let _ : MeasurableSpace (Perm (Fin 4)) := ⊤
  have _ : MeasurableSingletonClass (Perm (Fin 4)) := ⟨fun _ ↦ trivial⟩
  refine ⟨⊤, inferInstance, ?_, ?_⟩
  · rw [avoidCyclesProb_of_card_eq (Fin 4) (Fintype.card_fin 4) 1, avoidCyclesProb_four_one]
  · rw [uniformMeasure_real_cycleCount_fin_eq]
    have hS : ∑ i : Fin 2, (i.1 + 1) * ![1, 0] i = 1 := by simp [Fin.sum_univ_two]
    have h3 : avoidCyclesProb 3 2 = 1 / 3 := by
      have h3' := nat_mul_avoidCyclesProb (m := 3) (k := 2) (by decide)
      rw [show (3 - 2 : ℕ) = 1 by decide, Finset.sum_range_one, avoidCyclesProb_zero] at h3'
      norm_num at h3'
      linarith
    rw [hS, ite_eq_left (by decide), show (4 - 1 : ℕ) = 3 by decide, h3]
    simp [Fin.prod_univ_two]

end Witnesses

end Equiv.Perm

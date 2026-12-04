/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PeriodicPts.FiniteFunctionalGraph
public import PaperLib.Dynamics.Topological.FurstenbergRecurrence.Duality

import PaperLib.Dynamics.Topological.RecurrenceSet
import Mathlib.Data.Finset.Interval

/-!
# Furstenberg Return Times on Finite Functional Graphs

This module characterizes return-time sets and recurrence notions for periodic points and finite
functional graphs in terms of Furstenberg families (`furstenbergSyndetic`, `furstenbergInfinite`)
and central cycles (`Dynamics.cycleEntry`, `Dynamics.compCycleFinset`).

## Main results

- **Periodic permutations and syndetic gap bounds**:
  `PaperLib.Dynamics.periodicPerm_iterate_val`,
  `PaperLib.Dynamics.periodicPerm_minimalPeriod_eq`,
  `PaperLib.Dynamics.periodicPerm_minimalPeriod_pos`,
  `PaperLib.Dynamics.periodicPerm_syndeticReturn_gap_le`,
  `PaperLib.Dynamics.periodicPerm_cycleTarget_syndeticReturn_gap_le`,
  `PaperLib.Dynamics.returnTimes_mem_furstenbergSyndetic_of_mem_periodicPts`, and
  `PaperLib.Dynamics.returnTimesL_mem_furstenbergSyndetic_of_mem_periodicPts`.
- **Eventually periodic functional graphs**:
  `PaperLib.Dynamics.iterate_add_cycleEntryTime`,
  `PaperLib.Dynamics.returnTimes_preimage_add_cycleEntryTime`,
  `PaperLib.Dynamics.returnTimes_inter_Ici_cycleEntryTime`,
  `PaperLib.Dynamics.finiteFuncGraph_syndetic_shift_gap_le`,
  `PaperLib.Dynamics.finiteFuncGraph_returnSet_mem_furstenberg`,
  `PaperLib.Dynamics.returnTimes_mem_furstenbergInfinite_iff`,
  `PaperLib.Dynamics.returnTimes_mem_furstenbergSyndetic_iff`,
  `PaperLib.Dynamics.returnTimes_mem_furstenberg_iff_between`, and
  `PaperLib.Dynamics.returnTimes_mem_iff_compCycleFinset_inter_nonempty`.
- **Chromatic and discrete topological recurrence**:
  `PaperLib.Dynamics.chromaticallyRecurrent_periodic_returnTimes`,
  `PaperLib.Dynamics.isTopologicallyLARecurrent_discrete_finite_iff`,
  `PaperLib.Dynamics.isUniformlyRecurrentPt_discrete_finite_iff`, and
  `PaperLib.Dynamics.dense_recurrentSet_discrete_finite_iff`.
- **Concrete evaluations**:
  `PaperLib.Dynamics.finSixFuncGraphMap_returnTimes_four_one_syndetic`,
  `PaperLib.Dynamics.finSixFuncGraphMap_returnTimes_four_one_gap_le`,
  `PaperLib.Dynamics.finSixFuncGraphMap_returnTimes_four_zero_not_infinite`,
  `PaperLib.Dynamics.not_isTopologicallyRecurrent_finSixFuncGraphMap`, and
  `PaperLib.Dynamics.isMultiplyRecurrentSystem_zmod3_shift`.

## References

- H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, M. B. Porter
  Lectures, Princeton University Press, 1981, Chapters 2 and 3.
- E. Akin, *Recurrence in Topological Dynamics: Furstenberg Families and Ellis Actions*,
  University Series in Mathematics, Plenum Press, New York, 1997, Chapters 1–2.
- F. Bergeron, G. Labelle, and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  Encyclopedia of Mathematics and Its Applications 67, Cambridge University Press, 1998, Chapter 3.

## Tags

functional graph, periodic points, return times, syndetic set, Furstenberg recurrence
-/

public section

open Filter Set Function
open scoped Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

section PeriodicPermReturns

/-- Integer-power evaluation of `Dynamics.periodicPerm` agrees with `T^[n]`. -/
@[simp, grind =]
theorem periodicPerm_iterate_val {V : Type*} (T : V → V)
    (z : {v : V // v ∈ Function.periodicPts T}) (n : ℕ) :
    ((periodicPerm T ^ n) z).1 = (T^[n]) z.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, periodicPerm_val, Function.iterate_succ_apply', ih]

/-- The minimal period of `z` under `Dynamics.periodicPerm T` equals `Function.minimalPeriod T z.1`.
-/
@[simp, grind =]
theorem periodicPerm_minimalPeriod_eq {V : Type*} (T : V → V)
    (z : {v : V // v ∈ Function.periodicPts T}) :
    Function.minimalPeriod (⇑(periodicPerm T)) z = Function.minimalPeriod T z.1 := by
  apply Function.minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
  · have hv := congrArg Subtype.val h
    rwa [periodicPerm_iterate_val] at hv
  · rwa [periodicPerm_iterate_val]

/-- Every point of the periodic-point subtype has strictly positive minimal period under
`Dynamics.periodicPerm`. -/
theorem periodicPerm_minimalPeriod_pos {V : Type*} (T : V → V)
    (z : {v : V // v ∈ Function.periodicPts T}) :
    0 < Function.minimalPeriod (⇑(periodicPerm T)) z := by
  rw [periodicPerm_minimalPeriod_eq]
  exact Function.minimalPeriod_pos_of_mem_periodicPts z.2

private lemma exists_gap_lt_add_mod_eq_zero {p : ℕ} (hp : 0 < p) (s : ℕ) :
    ∃ t : ℕ, t ≤ p - 1 ∧ p ∣ (t + s) := by
  by_cases hdiv : p ∣ s
  · exact ⟨0, Nat.zero_le _, by simpa using hdiv⟩
  · have : 0 < s % p := Nat.pos_of_ne_zero fun h0 ↦ hdiv (Nat.dvd_of_mod_eq_zero h0)
    have : s % p < p := Nat.mod_lt s hp
    refine ⟨p - s % p, by omega, ?_⟩
    have := Nat.div_add_mod s p
    refine ⟨s / p + 1, ?_⟩
    rw [mul_add, mul_one]
    omega

/-- **Syndetic return-time gap bound for `Dynamics.periodicPerm`**: for any periodic point
$z \in \mathrm{Per}(T)$ with $z \in U$, every shift $s \in \mathbb{N}$ admits a gap
$t \le p_T(z) - 1$ such that $t + s \in N_T(z, U)$. -/
theorem periodicPerm_syndeticReturn_gap_le {V : Type*} (T : V → V)
    (z : {v : V // v ∈ Function.periodicPts T}) {U : Set V} (hzU : z.1 ∈ U) (s : ℕ) :
    ∃ t ≤ Function.minimalPeriod (⇑(periodicPerm T)) z - 1, t + s ∈ returnTimes T z.1 U := by
  have hp_pos := periodicPerm_minimalPeriod_pos T z
  obtain ⟨t, ht_le, hdvd⟩ := exists_gap_lt_add_mod_eq_zero hp_pos s
  refine ⟨t, ht_le, ?_⟩
  rw [mem_returnTimes_iff]
  have hper : Function.IsPeriodicPt T (t + s) z.1 :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (by rwa [← periodicPerm_minimalPeriod_eq T z])
  rwa [hper.eq]

/-- **Cycle-target syndetic return-time gap bound**: if $(T^{[r]})(z) \in U$ for some $r \in
\mathbb{N}$, then every time $s \in \mathbb{N}$ hits $U$ within bounded gap
$t \le r + (p_T(z) - 1)$. -/
theorem periodicPerm_cycleTarget_syndeticReturn_gap_le {V : Type*} (T : V → V)
    (z : {v : V // v ∈ Function.periodicPts T}) {U : Set V} {r : ℕ}
    (hrU : (T^[r]) z.1 ∈ U) (s : ℕ) :
    ∃ t ≤ r + (Function.minimalPeriod (⇑(periodicPerm T)) z - 1),
      t + s ∈ returnTimes T z.1 U := by
  have hp_pos := periodicPerm_minimalPeriod_pos T z
  by_cases hs : s ≤ r
  · refine ⟨r - s, by omega, ?_⟩
    rw [mem_returnTimes_iff, Nat.sub_add_cancel hs]
    exact hrU
  · obtain ⟨t, ht_le, hdvd⟩ := exists_gap_lt_add_mod_eq_zero hp_pos (s - r)
    refine ⟨t, by omega, ?_⟩
    rw [mem_returnTimes_iff]
    have hsplit : t + s = (t + (s - r)) + r := by omega
    have hper : Function.IsPeriodicPt T (t + (s - r)) z.1 :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr
        (by rwa [← periodicPerm_minimalPeriod_eq T z])
    rw [hsplit, Function.iterate_add_apply, (hper.apply_iterate r).eq]
    exact hrU

/-- Every periodic point $z \in \mathrm{Per}(T)$ has additively syndetic return-time set into any
subset $U$ intersecting its forward orbit. -/
theorem returnTimes_mem_furstenbergSyndetic_of_mem_periodicPts {V : Type*} {T : V → V}
    {z : V} (hz : z ∈ Function.periodicPts T) {U : Set V}
    (horb : ∃ r : ℕ, (T^[r]) z ∈ U) :
    returnTimes T z U ∈ furstenbergSyndetic := by
  obtain ⟨r, hrU⟩ := horb
  rw [mem_furstenbergSyndetic_iff, Set.isAddSyndeticSet_iff]
  let B := r + (Function.minimalPeriod (⇑(periodicPerm T)) ⟨z, hz⟩ - 1)
  refine ⟨Finset.Icc 0 B, fun s ↦ ?_⟩
  obtain ⟨t, ht_le, hret⟩ :=
    periodicPerm_cycleTarget_syndeticReturn_gap_le T ⟨z, hz⟩ hrU s
  exact ⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht_le⟩, hret⟩

/-- Every periodic point $z \in U \cap \mathrm{Per}(T)$ certifies syndeticity of the $\ell$-return
set `Dynamics.returnTimesL` $T$ $\ell$ $U$ for all $\ell \in \mathbb{N}$. -/
theorem returnTimesL_mem_furstenbergSyndetic_of_mem_periodicPts {V : Type*} {T : V → V}
    (ℓ : ℕ) {z : V} (hz : z ∈ Function.periodicPts T) {U : Set V} (hzU : z ∈ U) :
    returnTimesL T ℓ U ∈ furstenbergSyndetic := by
  have hsub : returnTimes T z {z} ⊆ returnTimesL T ℓ U := fun n hn ↦ by
    rw [mem_returnTimesL_iff]
    refine ⟨z, Set.mem_iInter₂.mpr fun j _ ↦ ?_⟩
    rw [Set.mem_preimage]
    have hper : Function.IsPeriodicPt T n z := mem_returnTimes_iff.mp hn
    simpa only [(hper.const_mul j).eq] using hzU
  exact isFurstenbergFamily_furstenbergSyndetic.mono hsub
    (returnTimes_mem_furstenbergSyndetic_of_mem_periodicPts hz ⟨0, rfl⟩)

end PeriodicPermReturns

section FiniteFuncGraphFurstenberg

/-- Shifting time by `Dynamics.cycleEntryTime T v` aligns the forward orbit of $v$ with the
periodic orbit of `Dynamics.cycleEntry T v`. -/
@[simp]
theorem iterate_add_cycleEntryTime {V : Type*} [Finite V] (T : V → V) (v : V) (k : ℕ) :
    (T^[cycleEntryTime T v + k]) v = (T^[k]) (cycleEntry T v) := by
  rw [cycleEntry_def, add_comm, Function.iterate_add_apply]

/-- Shifted return times from `cycleEntryTime T v` recover `returnTimes T (cycleEntry T v) U`. -/
theorem returnTimes_preimage_add_cycleEntryTime {V : Type*} [Finite V] (T : V → V)
    (v : V) (U : Set V) :
    (fun k ↦ cycleEntryTime T v + k) ⁻¹' returnTimes T v U =
      returnTimes T (cycleEntry T v) U := by
  ext k
  simp only [Set.mem_preimage, mem_returnTimes_iff, iterate_add_cycleEntryTime]

/-- Tail return times of any vertex $v$ in a finite functional graph agree with shifted return
times of its cycle entry point `cycleEntry T v`. -/
theorem returnTimes_inter_Ici_cycleEntryTime {V : Type*} [Finite V] (T : V → V)
    (v : V) (U : Set V) :
    returnTimes T v U ∩ Set.Ici (cycleEntryTime T v) =
      (fun k ↦ cycleEntryTime T v + k) '' returnTimes T (cycleEntry T v) U := by
  ext n
  simp only [Set.mem_inter_iff, mem_returnTimes_iff, Set.mem_Ici, Set.mem_image]
  refine ⟨fun ⟨hnU, hge⟩ ↦ ⟨n - cycleEntryTime T v, ?_, Nat.add_sub_cancel' hge⟩,
    fun ⟨k, hk, hkn⟩ ↦ ?_⟩
  · rwa [← iterate_add_cycleEntryTime T v, Nat.add_sub_cancel' hge]
  · subst hkn
    exact ⟨by simpa only [iterate_add_cycleEntryTime] using hk, Nat.le_add_right _ _⟩

/-- Every eventually periodic orbit meeting its central cycle has a bounded syndetic return-time
gap controlled by `cycleEntryTime T v` and `Function.minimalPeriod (⇑(periodicPerm T))`. -/
theorem finiteFuncGraph_syndetic_shift_gap_le {V : Type*} [Finite V] (T : V → V)
    {v : V} {U : Set V} {k : ℕ} (hk : (T^[k]) (cycleEntry T v) ∈ U) (s : ℕ) :
    ∃ t ≤ cycleEntryTime T v + k +
        (Function.minimalPeriod (⇑(periodicPerm T)) ⟨cycleEntry T v,
          cycleEntry_mem_periodicPts T v⟩ - 1),
      t + s ∈ returnTimes T v U := by
  let z : {x : V // x ∈ Function.periodicPts T} :=
    ⟨cycleEntry T v, cycleEntry_mem_periodicPts T v⟩
  let τ := cycleEntryTime T v
  by_cases hs : s ≤ τ + k
  · refine ⟨τ + k - s, by omega, ?_⟩
    rw [mem_returnTimes_iff, Nat.sub_add_cancel hs, iterate_add_cycleEntryTime]
    exact hk
  · obtain ⟨t, ht_le, hret⟩ :=
      periodicPerm_cycleTarget_syndeticReturn_gap_le T z hk (s - τ)
    have ht_le' : t ≤ k + (Function.minimalPeriod (⇑(periodicPerm T))
        ⟨cycleEntry T v, cycleEntry_mem_periodicPts T v⟩ - 1) := ht_le
    refine ⟨t, by omega, ?_⟩
    rw [mem_returnTimes_iff] at hret ⊢
    have hsplit : t + s = τ + (t + (s - τ)) := by omega
    rw [hsplit, iterate_add_cycleEntryTime]
    exact hret

/-- **Finite functional graph Furstenberg return-time theorem**: in any finite functional graph
$(V, T)$, if the central cycle of $v$ intersects $U \subseteq V$, then `returnTimes T v U` belongs
to every family $\mathcal{A}$ containing `furstenbergSyndetic` (in particular,
`furstenbergSyndetic` and `furstenbergInfinite`). -/
theorem finiteFuncGraph_returnSet_mem_furstenberg {V : Type*} [Finite V] (T : V → V)
    {v : V} {U : Set V} {𝒜 : Set (Set ℕ)}
    (hsyn : furstenbergSyndetic ⊆ 𝒜)
    (hcycle : ∃ k : ℕ, (T^[k]) (cycleEntry T v) ∈ U) :
    returnTimes T v U ∈ 𝒜 := by
  obtain ⟨k, hk⟩ := hcycle
  refine hsyn ?_
  rw [mem_furstenbergSyndetic_iff, Set.isAddSyndeticSet_iff]
  let B := cycleEntryTime T v + k +
    (Function.minimalPeriod (⇑(periodicPerm T)) ⟨cycleEntry T v,
      cycleEntry_mem_periodicPts T v⟩ - 1)
  refine ⟨Finset.Icc 0 B, fun s ↦ ?_⟩
  obtain ⟨t, ht_le, hret⟩ := finiteFuncGraph_syndetic_shift_gap_le T hk s
  exact ⟨t, Finset.mem_Icc.mpr ⟨Nat.zero_le t, ht_le⟩, hret⟩

/-- Equivalence for `furstenbergInfinite`: `returnTimes T v U` is infinite iff the central cycle
of `v` meets `U`. -/
theorem returnTimes_mem_furstenbergInfinite_iff {V : Type*} [Finite V] (T : V → V)
    (v : V) (U : Set V) :
    returnTimes T v U ∈ furstenbergInfinite ↔ ∃ k : ℕ, (T^[k]) (cycleEntry T v) ∈ U := by
  refine ⟨fun hinf ↦ ?_, fun hcycle ↦ finiteFuncGraph_returnSet_mem_furstenberg T
    furstenbergSyndetic_subset_furstenbergInfinite hcycle⟩
  rw [mem_furstenbergInfinite_iff] at hinf
  obtain ⟨n, hnU, hn_not⟩ := hinf.exists_notMem_finite (Set.finite_lt_nat (cycleEntryTime T v))
  rw [Set.mem_ofPred_eq, not_lt] at hn_not
  refine ⟨n - cycleEntryTime T v, ?_⟩
  rw [← iterate_add_cycleEntryTime T v, Nat.add_sub_cancel' hn_not]
  exact mem_returnTimes_iff.mp hnU

/-- Equivalence for `furstenbergSyndetic`: `returnTimes T v U` is additively syndetic iff the
central cycle of `v` meets `U`. -/
theorem returnTimes_mem_furstenbergSyndetic_iff {V : Type*} [Finite V] (T : V → V)
    (v : V) (U : Set V) :
    returnTimes T v U ∈ furstenbergSyndetic ↔ ∃ k : ℕ, (T^[k]) (cycleEntry T v) ∈ U := by
  refine ⟨fun hsyn ↦ ?_, fun hcycle ↦ finiteFuncGraph_returnSet_mem_furstenberg T
    Set.Subset.rfl hcycle⟩
  exact (returnTimes_mem_furstenbergInfinite_iff T v U).mp
    (furstenbergSyndetic_subset_furstenbergInfinite hsyn)

/-- Unified characterization for any family $\mathcal{A}$ sandwiched between
$\mathcal{A}_{\mathrm{sy}}$ and $\mathcal{A}_{\infty}$. -/
theorem returnTimes_mem_furstenberg_iff_between {V : Type*} [Finite V] (T : V → V)
    (v : V) (U : Set V) {𝒜 : Set (Set ℕ)}
    (hsyn : furstenbergSyndetic ⊆ 𝒜)
    (hinf : 𝒜 ⊆ furstenbergInfinite) :
    returnTimes T v U ∈ 𝒜 ↔ ∃ k : ℕ, (T^[k]) (cycleEntry T v) ∈ U :=
  ⟨fun h ↦ (returnTimes_mem_furstenbergInfinite_iff T v U).mp (hinf h),
   fun h ↦ finiteFuncGraph_returnSet_mem_furstenberg T hsyn h⟩

/-- Identification of central-cycle return with `Dynamics.compCycleFinset`: on a finite vertex
type, `returnTimes T v U` is additively syndetic iff `U` meets the central cycle
`compCycleFinset T [v]` of the functional graph component of `v`. -/
theorem returnTimes_mem_iff_compCycleFinset_inter_nonempty {V : Type*} [Fintype V] (T : V → V)
    (v : V) (U : Set V) :
    returnTimes T v U ∈ furstenbergSyndetic ↔
      ((compCycleFinset T (Quotient.mk (funcGraphSetoid T) v) : Set V) ∩ U).Nonempty := by
  rw [returnTimes_mem_furstenbergSyndetic_iff]
  let C := Quotient.mk (funcGraphSetoid T) v
  have hz_mem : cycleEntry T v ∈ compCycleFinset T C := by
    rw [mem_compCycleFinset_iff]
    refine ⟨?_, cycleEntry_mem_periodicFinset T v⟩
    rw [cycleEntry_def, mem_compFinset_iff]
    have hcomp : v ∈ compFinset T C := mem_compFinset_iff.mpr rfl
    exact mem_compFinset_iff.mp ((iterate_mem_compFinset_iff (cycleEntryTime T v)).mpr hcomp)
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨(T^[k]) (cycleEntry T v), ?_, hk⟩, fun ⟨y, hyC, hyU⟩ ↦ ?_⟩
  · exact Finset.mem_coe.mpr (mem_compCycleFinset_iff.mpr
      ⟨(iterate_mem_compFinset_iff k).mpr (compCycleFinset_subset_compFinset T C hz_mem),
        mem_periodicFinset_iff.mpr ((Function.Commute.iterate_self T k).mapsTo_periodicPts
          (cycleEntry_mem_periodicPts T v))⟩)
  · exact exists_iterate_eq_of_mem_compCycleFinset hz_mem (Finset.mem_coe.mp hyC)
      |>.elim fun k hk ↦ ⟨k, hk ▸ hyU⟩

private lemma isTopRecurrenceSet_periodic_returnTimes_private {V : Type*} (T : V → V)
    {v : V} (hv : v ∈ Function.periodicPts T) {U : Set V} (hvU : v ∈ U) :
    IsTopRecurrenceSet.{0} (returnTimes T v U) := by
  rw [isTopRecurrenceSet_iff_isChromaticallyRecurrent, isChromaticallyRecurrent_iff]
  intro r _ c
  let p := Function.minimalPeriod T v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hv
  have hnot : ¬ Function.Injective (fun q : ℕ ↦ c (q * p)) := fun hinj ↦ by
    have hle : ∀ N : ℕ, N ≤ r := fun N ↦ by
      simpa using Fintype.card_le_of_injective (fun j : Fin N ↦ c (j.1 * p))
        (fun a b hab ↦ Fin.ext (hinj hab))
    exact absurd (hle (r + 1)) (by omega)
  obtain ⟨q₁, q₂, hcq, hne⟩ := Function.not_injective_iff.mp hnot
  wlog hlt : q₁ < q₂ generalizing q₁ q₂
  · exact this q₂ q₁ hcq.symm hne.symm (hne.lt_or_gt.resolve_left hlt)
  refine ⟨q₁ * p, (q₂ - q₁) * p, ?_, Nat.mul_pos (Nat.sub_pos_of_lt hlt) hp, ?_⟩
  · rw [mem_returnTimes_iff]
    have hper : Function.IsPeriodicPt T ((q₂ - q₁) * p) v :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_left p (q₂ - q₁))
    rwa [hper.eq]
  · rwa [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]

/-- Every return-time set of a periodic point $v \in U$ is chromatically recurrent: every finite
coloring of $\mathbb{N}$ admits monochromatic points differing by a positive element of
`returnTimes T v U`. -/
theorem chromaticallyRecurrent_periodic_returnTimes {V : Type*} (T : V → V)
    {v : V} (hv : v ∈ Function.periodicPts T) {U : Set V} (hvU : v ∈ U)
    (r : ℕ) (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∃ x : ℕ, ∃ d ∈ returnTimes T v U, 0 < d ∧ c x = c (x + d) :=
  (isChromaticallyRecurrent_iff.mp
    (isTopRecurrenceSet_iff_isChromaticallyRecurrent.mp
      (isTopRecurrenceSet_periodic_returnTimes_private T hv hvU))) r hr c

/-- **Discrete finite recurrence classification**: for a map $T : V \to V$ on a finite discrete
topological space and any $\ell \ge 1$ and family $\mathcal{A}$ with
$\mathcal{A}_{\mathrm{sy}} \subseteq \mathcal{A} \subseteq \mathcal{A}_{\infty}$, topological
$(\ell, \mathcal{A})$-recurrence is equivalent to bijectivity of $T$. -/
theorem isTopologicallyLARecurrent_discrete_finite_iff {V : Type*} [Finite V]
    [TopologicalSpace V] [DiscreteTopology V] (T : V → V) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {𝒜 : Set (Set ℕ)} (hsyn : furstenbergSyndetic ⊆ 𝒜)
    (hinf : 𝒜 ⊆ furstenbergInfinite) :
    IsTopologicallyLARecurrent T ℓ 𝒜 ↔ Function.Bijective T := by
  refine ⟨fun hrec ↦ ?_, fun hbij U _ ⟨v, hvU⟩ ↦ ?_⟩
  · have hper : ∀ v : V, v ∈ Function.periodicPts T := fun v ↦ by
      have hret := hinf (hrec {v} (isOpen_discrete _) (Set.singleton_nonempty v))
      rw [mem_furstenbergInfinite_iff] at hret
      obtain ⟨n, hn, hne0⟩ := hret.exists_notMem_finite (Set.finite_singleton 0)
      have hn_pos : 0 < n := Nat.pos_of_ne_zero (by simpa using hne0)
      obtain ⟨x, hx⟩ := mem_returnTimesL_iff.mp hn
      have hx0 : x = v := by
        simpa using Set.mem_iInter₂.mp hx 0 (Nat.zero_le ℓ)
      have hx1 : (T^[n]) x = v := by
        simpa using Set.mem_iInter₂.mp hx 1 hℓ
      exact ⟨n, hn_pos, by rwa [hx0] at hx1⟩
    exact (Finite.injective_iff_bijective.mp
      ((Function.injective_iff_periodicPts_eq_univ).mpr (Set.eq_univ_iff_forall.mpr hper)))
  · have hv_per : v ∈ Function.periodicPts T :=
      (Set.eq_univ_iff_forall.mp (Function.injective_iff_periodicPts_eq_univ.mp hbij.injective)) v
    exact hsyn (returnTimesL_mem_furstenbergSyndetic_of_mem_periodicPts ℓ hv_per hvU)

/-- On a finite discrete space, a point $v \in V$ is uniformly recurrent (`IsUniformlyRecurrentPt`)
if and only if it belongs to `Function.periodicPts T`. -/
theorem isUniformlyRecurrentPt_discrete_finite_iff {V : Type*} [Finite V]
    [TopologicalSpace V] [DiscreteTopology V] (T : V → V) (v : V) :
    IsUniformlyRecurrentPt T v ↔ v ∈ Function.periodicPts T := by
  refine ⟨fun hur ↦ ?_, fun hv ↦ isUniformlyRecurrentPt_of_isPeriodicPt
    (Function.minimalPeriod_pos_of_mem_periodicPts hv) (Function.isPeriodicPt_minimalPeriod T v)⟩
  have hsyn : returnTimes T v {v} ∈ furstenbergSyndetic :=
    hur {v} ((isOpen_discrete _).mem_nhds rfl)
  obtain ⟨k, hk⟩ := (returnTimes_mem_furstenbergSyndetic_iff T v {v}).mp hsyn
  rw [Set.mem_singleton_iff] at hk
  rw [← hk]
  exact (Function.Commute.iterate_self T k).mapsTo_periodicPts (cycleEntry_mem_periodicPts T v)

/-- On a finite discrete space, density of the recurrent set `Dynamics.recurrentSet T` coincides
with bijectivity of $T$. -/
theorem dense_recurrentSet_discrete_finite_iff {V : Type*} [Finite V]
    [TopologicalSpace V] [DiscreteTopology V] (T : V → V) :
    Dense (recurrentSet T) ↔ Function.Bijective T := by
  refine ⟨fun hrec ↦ ?_, fun hbij ↦ ?_⟩
  · have hper : Function.periodicPts T = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true]
      obtain ⟨w, hw_eq, hw_rec⟩ :=
        hrec.inter_open_nonempty {v} (isOpen_discrete _) (Set.singleton_nonempty v)
      rw [Set.mem_singleton_iff] at hw_eq
      have hv : IsRecurrentPt T v := mem_recurrentSet_iff.mp (hw_eq ▸ hw_rec)
      obtain ⟨n, _, hret⟩ :=
        isRecurrentPt_iff_isOpen.mp hv {v} (isOpen_discrete _) rfl (cycleEntryTime T v)
      rw [Set.mem_singleton_iff] at hret
      rw [← hret, show n = cycleEntryTime T v + (n - cycleEntryTime T v) by omega,
        iterate_add_cycleEntryTime]
      exact (Function.Commute.iterate_self T _).mapsTo_periodicPts
        (cycleEntry_mem_periodicPts T v)
    exact Finite.injective_iff_bijective.mp
      (Function.injective_iff_periodicPts_eq_univ.mpr hper)
  · have huniv : recurrentSet T = Set.univ := by
      ext v
      simp only [mem_recurrentSet_iff, Set.mem_univ, iff_true]
      have hv_per : v ∈ Function.periodicPts T :=
        (Set.eq_univ_iff_forall.mp
          (Function.injective_iff_periodicPts_eq_univ.mp hbij.injective)) v
      exact ((isUniformlyRecurrentPt_discrete_finite_iff T v).mpr hv_per).isRecurrentPt
    rw [huniv]
    exact dense_univ

end FiniteFuncGraphFurstenberg

section ConcreteEvaluations

private lemma cycleEntry_finSixFuncGraphMap_four :
    cycleEntry finSixFuncGraphMap 4 = 1 := by
  have h := cycleEntry_finSixFuncGraphMap
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2.2.1

private lemma cycleEntryTime_finSixFuncGraphMap_four :
    cycleEntryTime finSixFuncGraphMap 4 = 2 := by
  have h := cycleEntryTime_finSixFuncGraphMap
  simp only [Prod.mk.injEq] at h
  exact h.2.2.2.2.1

private lemma finSixFuncGraphMap_iterate_one_mem_cycle (k : ℕ) :
    (finSixFuncGraphMap^[k]) 1 ∈
      compCycleFinset finSixFuncGraphMap
        (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) (0 : Fin 6)) := by
  have hper1 : (1 : Fin 6) ∈ Function.periodicPts finSixFuncGraphMap := by
    rw [← mem_periodicFinset_iff, periodicFinset_finSixFuncGraphMap]
    decide
  have h1_mem : (1 : Fin 6) ∈ compCycleFinset finSixFuncGraphMap
      (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) (0 : Fin 6)) := by
    rw [compCycleFinset_finSixFuncGraphMap]
    decide
  exact mem_compCycleFinset_iff.mpr
    ⟨(iterate_mem_compFinset_iff k).mpr (compCycleFinset_subset_compFinset _ _ h1_mem),
      mem_periodicFinset_iff.mpr
        ((Function.Commute.iterate_self finSixFuncGraphMap k).mapsTo_periodicPts hper1)⟩

/-- On `Dynamics.finSixFuncGraphMap`, transient vertex `4` enters the 3-cycle `{1, 2, 3}` at `1`,
so its return times into `{1}` are additively syndetic. -/
theorem finSixFuncGraphMap_returnTimes_four_one_syndetic :
    returnTimes finSixFuncGraphMap 4 {1} ∈ furstenbergSyndetic :=
  finiteFuncGraph_returnSet_mem_furstenberg finSixFuncGraphMap
    Set.Subset.rfl ⟨0, by simp [cycleEntry_finSixFuncGraphMap_four]⟩

/-- On `Dynamics.finSixFuncGraphMap`, every shift `s : ℕ` hits `{1}` from vertex `4` within
uniform gap `t ≤ 4`. -/
theorem finSixFuncGraphMap_returnTimes_four_one_gap_le (s : ℕ) :
    ∃ t ≤ 4, t + s ∈ returnTimes finSixFuncGraphMap 4 {1} := by
  let C₀ := Quotient.mk (funcGraphSetoid finSixFuncGraphMap) (0 : Fin 6)
  have hcycle : compCycleFinset finSixFuncGraphMap C₀ = {1, 2, 3} :=
    compCycleFinset_finSixFuncGraphMap
  have hp_le3 : Function.minimalPeriod finSixFuncGraphMap 1 ≤ 3 := by
    have hinj :=
      Function.iterate_injOn_Iio_minimalPeriod (f := finSixFuncGraphMap) (x := (1 : Fin 6))
    let f_fin : Fin (Function.minimalPeriod finSixFuncGraphMap 1) →
        {x : Fin 6 // x ∈ compCycleFinset finSixFuncGraphMap C₀} :=
      fun i ↦ ⟨(finSixFuncGraphMap^[i.1]) 1, finSixFuncGraphMap_iterate_one_mem_cycle i.1⟩
    have hf_inj : Function.Injective f_fin := fun a b hab ↦
      Fin.ext (hinj a.isLt b.isLt (congrArg Subtype.val hab))
    have hcard := Fintype.card_le_of_injective f_fin hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe, hcycle] at hcard
    exact hcard.trans (by decide)
  obtain ⟨t, ht_le, hret⟩ := finiteFuncGraph_syndetic_shift_gap_le finSixFuncGraphMap (v := 4)
    (U := {1}) (k := 0) (by simp [cycleEntry_finSixFuncGraphMap_four]) s
  rw [periodicPerm_minimalPeriod_eq] at ht_le
  have hp_eq : Function.minimalPeriod finSixFuncGraphMap
      (cycleEntry finSixFuncGraphMap 4) = Function.minimalPeriod finSixFuncGraphMap 1 := by
    congr 1
    exact cycleEntry_finSixFuncGraphMap_four
  rw [cycleEntryTime_finSixFuncGraphMap_four, hp_eq] at ht_le
  exact ⟨t, by omega, hret⟩

/-- On `Dynamics.finSixFuncGraphMap`, `{0}` lies outside the central cycle `{1, 2, 3}`, so return
times from vertex `4` to `{0}` are not infinite (and hence not syndetic). -/
theorem finSixFuncGraphMap_returnTimes_four_zero_not_infinite :
    returnTimes finSixFuncGraphMap 4 {0} ∉ furstenbergInfinite := by
  rw [returnTimes_mem_furstenbergInfinite_iff]
  rintro ⟨k, hk⟩
  rw [Set.mem_singleton_iff, cycleEntry_finSixFuncGraphMap_four] at hk
  have h0_mem : (0 : Fin 6) ∈ compCycleFinset finSixFuncGraphMap
      (Quotient.mk (funcGraphSetoid finSixFuncGraphMap) (0 : Fin 6)) :=
    hk ▸ finSixFuncGraphMap_iterate_one_mem_cycle k
  rw [compCycleFinset_finSixFuncGraphMap] at h0_mem
  exact absurd h0_mem (by decide)

/-- `Dynamics.finSixFuncGraphMap` is not topologically recurrent because it is not bijective. -/
theorem not_isTopologicallyRecurrent_finSixFuncGraphMap :
    ¬ IsTopologicallyRecurrent finSixFuncGraphMap := by
  intro hrec
  have hbij : Function.Bijective finSixFuncGraphMap :=
    (isTopologicallyLARecurrent_discrete_finite_iff finSixFuncGraphMap le_rfl
      furstenbergSyndetic_subset_furstenbergInfinite Set.Subset.rfl).mp
      ((isTopologicallyRecurrent_iff_one_infinite continuous_of_discreteTopology).mp hrec)
  have hper : Function.periodicPts finSixFuncGraphMap = Set.univ :=
    Function.injective_iff_periodicPts_eq_univ.mp hbij.injective
  have h0_per : (0 : Fin 6) ∈ periodicFinset finSixFuncGraphMap :=
    mem_periodicFinset_iff.mpr (hper ▸ trivial)
  rw [periodicFinset_finSixFuncGraphMap] at h0_per
  exact absurd h0_per (by decide)

/-- The cyclic translation `fun x : ZMod 3 ↦ x + 1` on the discrete 3-element ring is a multiply
recurrent topological dynamical system. -/
theorem isMultiplyRecurrentSystem_zmod3_shift :
    IsMultiplyRecurrentSystem (fun x : ZMod 3 ↦ x + 1) := by
  rw [isMultiplyRecurrentSystem_iff_forall_infinite continuous_of_discreteTopology]
  intro ℓ hℓ
  exact (isTopologicallyLARecurrent_discrete_finite_iff (fun x : ZMod 3 ↦ x + 1) hℓ
    furstenbergSyndetic_subset_furstenbergInfinite
    Set.Subset.rfl).mpr (Equiv.addRight (1 : ZMod 3)).bijective

end ConcreteEvaluations

end PaperLib.Dynamics

end

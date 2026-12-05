module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Pathwise Theory of Lebesgue Partitions and Level Crossings

Pathwise foundations of bi-infinite space partitions of `ℝ`, Lebesgue stopping times `T_n(P, w)`,
upcrossings `U_{s, t}(ε, w)`, downcrossings `D_{s, t}(ε, w)`, modified upcrossings
`Ū_{s, t}(ε, w)`, and uniform `ε`-level crossings `K_{s, t}(ε, w)` for continuous real-valued
paths.

## Main declarations

* `ProbabilityTheory.SpacePartition`, `ProbabilityTheory.SpacePartition.endpoints`,
  `ProbabilityTheory.SpacePartition.HasMeshLe`, `ProbabilityTheory.uniformPartition`,
  `ProbabilityTheory.shiftedUniformPartition`: bi-infinite space partitions and mesh bounds.
* `ProbabilityTheory.lebesgueNextTime`, `ProbabilityTheory.lebesgueTime`,
  `ProbabilityTheory.lebesgueTime_strictMono_of_ne_top`,
  `ProbabilityTheory.lebesgueTime_mem_endpoints`,
  `ProbabilityTheory.lebesgueTime_uniformPartition_step_abs_eq`,
  `ProbabilityTheory.lebesgueTime_uniformPartition_one_abs_le`,
  `ProbabilityTheory.finite_lebesgueTime_le_of_continuous`: Lebesgue stopping times.
* `ProbabilityTheory.upcrossingSet`, `ProbabilityTheory.upcrossings`,
  `ProbabilityTheory.downcrossings`, `ProbabilityTheory.upcrossingsBar`,
  `ProbabilityTheory.abs_sub_upcrossings_downcrossings_le_one`,
  `ProbabilityTheory.upcrossings_mono_Icc`, `ProbabilityTheory.upcrossings_mono_time`,
  `ProbabilityTheory.upcrossings_add_le`, `ProbabilityTheory.upcrossingsBar_le_add`:
  excursion counts, alternation, monotonicity, and super- and subadditivity.
* `ProbabilityTheory.levelCrossings`, `ProbabilityTheory.tsum_lebesgueTime_rpow_eq`,
  `ProbabilityTheory.levelCrossings_eq_tsum_upcrossings_add_downcrossings`,
  `ProbabilityTheory.levelCrossings_add_le`, `ProbabilityTheory.levelCrossings_le_add_one`,
  `ProbabilityTheory.levelCrossings_mul_le_of_osc`,
  `ProbabilityTheory.levelCrossings_le_of_holder`: uniform `ε`-level crossings.
-/

@[expose] public section

open Filter Set Topology

namespace ProbabilityTheory

private lemma finite_of_gap {ι : Type*} {s : Set ι} {f : ι → ℝ} {a b δ : ℝ} (hδ : 0 < δ)
    (hbdd : ∀ i ∈ s, f i ∈ Set.Icc a b) (hgap : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    s.Finite := by
  let g : s → Fin (Nat.floor ((b - a) / δ) + 1) := fun i ↦
    ⟨Nat.floor ((f i.1 - a) / δ), Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (hbdd i.1 i.2).2 a) hδ.le))⟩
  have haux : ∀ i j : s, δ ≤ f j.1 - f i.1 →
      Nat.floor ((f i.1 - a) / δ) + 1 ≤ Nat.floor ((f j.1 - a) / δ) := fun i j h ↦ by
    have hnn : 0 ≤ (f i.1 - a) / δ := div_nonneg (sub_nonneg.mpr (hbdd i.1 i.2).1) hδ.le
    rw [← Nat.floor_add_one hnn, div_add_one hδ.ne']
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  exact Set.finite_coe_iff.mp (Finite.of_injective g fun i j hij ↦ by_contra fun hne ↦ by
    have hfl : Nat.floor ((f i.1 - a) / δ) = Nat.floor ((f j.1 - a) / δ) := congrArg Fin.val hij
    have hg := hgap i.1 i.2 j.1 j.2 (fun h ↦ hne (Subtype.ext h))
    rcases le_total (f i.1) (f j.1) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hg; have := haux i j hg; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hg; have := haux j i hg; omega)

/-! ### Space partitions of `ℝ` -/

section SpacePartition

/-- A bi-infinite strictly increasing partition of `ℝ` into closed cells `[pts n, pts (n + 1)]`. -/
@[ext] structure SpacePartition where
  /-- Strictly increasing grid points indexed by `ℤ`. -/
  pts : ℤ → ℝ
  /-- Strict monotonicity of the grid points. -/
  strictMono : StrictMono pts
  /-- Divergence to `-∞` at `-∞`. -/
  tendsto_atBot : Tendsto pts atBot atBot
  /-- Divergence to `+∞` at `+∞`. -/
  tendsto_atTop : Tendsto pts atTop atTop

/-- The set `Λ(P)` of all endpoints of intervals in a space partition `P`. -/
def SpacePartition.endpoints (P : SpacePartition) : Set ℝ := Set.range P.pts

lemma SpacePartition.endpoints_def (P : SpacePartition) : P.endpoints = Set.range P.pts := rfl

@[simp, grind =] lemma SpacePartition.mem_endpoints_iff (P : SpacePartition) (y : ℝ) :
    y ∈ P.endpoints ↔ ∃ n : ℤ, P.pts n = y := Iff.rfl

lemma SpacePartition.pts_mem_endpoints (P : SpacePartition) (n : ℤ) : P.pts n ∈ P.endpoints :=
  ⟨n, rfl⟩

lemma SpacePartition.pts_lt_pts_succ (P : SpacePartition) (n : ℤ) : P.pts n < P.pts (n + 1) :=
  P.strictMono (lt_add_one n)

lemma SpacePartition.sub_pts_pos (P : SpacePartition) (n : ℤ) : 0 < P.pts (n + 1) - P.pts n :=
  sub_pos.mpr (P.pts_lt_pts_succ n)

/-- Every real number `x` lies in a unique half-open cell `(P.pts n, P.pts (n + 1)]`. -/
theorem SpacePartition.existsUnique_mem_Ioc (P : SpacePartition) (x : ℝ) :
    ∃! n : ℤ, x ∈ Set.Ioc (P.pts n) (P.pts (n + 1)) := by
  obtain ⟨b, hb⟩ := (P.tendsto_atTop.eventually (eventually_ge_atTop x)).exists
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd
    ⟨b, fun _ hm ↦ by_contra fun h ↦ (hb.trans (P.strictMono (not_le.mp h)).le).not_gt hm⟩
    (P.tendsto_atBot.eventually (eventually_lt_atBot x)).exists
  have hnx : x ≤ P.pts (n + 1) := by_contra fun h ↦ by have := hmax (n + 1) (not_le.mp h); omega
  exact ⟨n, ⟨hn, hnx⟩, fun _ hm ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (hm.2.trans (P.strictMono.monotone (Int.add_one_le_iff.mpr h))).not_gt hn)
    (fun h ↦ (hnx.trans (P.strictMono.monotone (Int.add_one_le_iff.mpr h))).not_gt hm.1)⟩

/-- Every real number `x` lies in a unique half-open cell `[P.pts n, P.pts (n + 1))`. -/
theorem SpacePartition.existsUnique_mem_Ico (P : SpacePartition) (x : ℝ) :
    ∃! n : ℤ, x ∈ Set.Ico (P.pts n) (P.pts (n + 1)) := by
  obtain ⟨b, hb⟩ := (P.tendsto_atTop.eventually (eventually_gt_atTop x)).exists
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd
    ⟨b, fun _ hm ↦ by_contra fun h ↦ (hb.trans_le (P.strictMono (not_le.mp h)).le).not_ge hm⟩
    (P.tendsto_atBot.eventually (eventually_le_atBot x)).exists
  have hnx : x < P.pts (n + 1) := by_contra fun h ↦ by have := hmax (n + 1) (not_lt.mp h); omega
  exact ⟨n, ⟨hn, hnx⟩, fun _ hm ↦ by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (hm.2.trans_le (P.strictMono.monotone (Int.add_one_le_iff.mpr h))).not_ge hn)
    (fun h ↦ (hnx.trans_le (P.strictMono.monotone (Int.add_one_le_iff.mpr h))).not_ge hm.1)⟩

/-- Removing any single point from `P.endpoints` leaves a closed set in `ℝ`. -/
theorem SpacePartition.isClosed_endpoints_sdiff_singleton (P : SpacePartition) (y : ℝ) :
    IsClosed (P.endpoints \ {y}) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  obtain ⟨n, hxn, _⟩ := P.existsUnique_mem_Ico x
  by_cases hxeq : x = P.pts n
  · refine ⟨Set.Ioo (P.pts (n - 1)) (P.pts (n + 1)), ?_, isOpen_Ioo,
      hxeq ▸ ⟨P.strictMono (by omega), P.pts_lt_pts_succ n⟩⟩
    rintro z hz ⟨⟨m, hmz⟩, hzy⟩
    have := P.strictMono.lt_iff_lt.mp (hmz.symm ▸ hz.1)
    have := P.strictMono.lt_iff_lt.mp (hmz.symm ▸ hz.2)
    exact hx ⟨⟨n, hxeq.symm⟩, by simpa [hxeq, ← (by omega : m = n), hmz] using hzy⟩
  · refine ⟨Set.Ioo (P.pts n) (P.pts (n + 1)), ?_, isOpen_Ioo,
      ⟨lt_of_le_of_ne hxn.1 (Ne.symm hxeq), hxn.2⟩⟩
    rintro z hz ⟨⟨m, hmz⟩, _⟩
    have := P.strictMono.lt_iff_lt.mp (hmz.symm ▸ hz.1)
    have := P.strictMono.lt_iff_lt.mp (hmz.symm ▸ hz.2); omega

/-- The set of endpoints of a space partition is closed in `ℝ`. -/
theorem SpacePartition.isClosed_endpoints (P : SpacePartition) : IsClosed P.endpoints := by
  have hnot : (P.pts 0 + P.pts 1) / 2 ∉ P.endpoints := fun ⟨m, hm⟩ ↦ by
    have h01 : P.pts 0 < P.pts 1 := P.pts_lt_pts_succ 0
    have := P.strictMono.lt_iff_lt.mp (show P.pts 0 < P.pts m by linarith)
    have := P.strictMono.lt_iff_lt.mp (show P.pts m < P.pts 1 by linarith); omega
  simpa [Set.sdiff_singleton_eq_self hnot] using
    P.isClosed_endpoints_sdiff_singleton ((P.pts 0 + P.pts 1) / 2)

/-- Predicate asserting that every cell `[P.pts n, P.pts (n + 1)]` has length at most `ε`. -/
def SpacePartition.HasMeshLe (P : SpacePartition) (ε : ℝ) : Prop :=
  ∀ n : ℤ, P.pts (n + 1) - P.pts n ≤ ε

@[simp, grind =] lemma SpacePartition.hasMeshLe_iff (P : SpacePartition) (ε : ℝ) :
    P.HasMeshLe ε ↔ ∀ n : ℤ, P.pts (n + 1) - P.pts n ≤ ε := Iff.rfl

/-- The uniform space partition `P^ε` with grid points `ε * n` (`n ∈ ℤ`). -/
noncomputable def uniformPartition (ε : ℝ) (hε : 0 < ε) : SpacePartition where
  pts n := ε * (n : ℝ)
  strictMono _ _ h := mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) hε
  tendsto_atBot := (tendsto_atBot_atBot.mpr fun b ↦
    ⟨Int.floor b, fun _ h ↦ (Int.cast_le.mpr h).trans (Int.floor_le b)⟩).const_mul_atBot hε
  tendsto_atTop := (tendsto_intCast_atTop_atTop (R := ℝ)).const_mul_atTop hε

@[simp, grind =] lemma uniformPartition_pts (ε : ℝ) (hε : 0 < ε) (n : ℤ) :
    (uniformPartition ε hε).pts n = ε * (n : ℝ) := rfl

lemma uniformPartition_hasMeshLe (ε : ℝ) (hε : 0 < ε) :
    (uniformPartition ε hε).HasMeshLe ε := fun n ↦ by
  simp only [uniformPartition_pts, Int.cast_add, Int.cast_one]; linarith

lemma mem_endpoints_uniformPartition_iff (ε : ℝ) (hε : 0 < ε) (y : ℝ) :
    y ∈ (uniformPartition ε hε).endpoints ↔ ∃ n : ℤ, ε * (n : ℝ) = y := Iff.rfl

/-- The shifted uniform space partition with grid points `ε * n - ρ` (`n ∈ ℤ`). -/
noncomputable def shiftedUniformPartition (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) : SpacePartition where
  pts n := ε * (n : ℝ) - ρ
  strictMono _ _ h := sub_lt_sub_right (mul_lt_mul_of_pos_left (Int.cast_lt.mpr h) hε) ρ
  tendsto_atBot := by simpa [sub_eq_add_neg] using
    ((uniformPartition ε hε).tendsto_atBot).atBot_add tendsto_const_nhds
  tendsto_atTop := by simpa [sub_eq_add_neg] using
    ((uniformPartition ε hε).tendsto_atTop).atTop_add tendsto_const_nhds

@[simp, grind =] lemma shiftedUniformPartition_pts (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) (n : ℤ) :
    (shiftedUniformPartition ε hε ρ).pts n = ε * (n : ℝ) - ρ := rfl

lemma shiftedUniformPartition_hasMeshLe (ε : ℝ) (hε : 0 < ε) (ρ : ℝ) :
    (shiftedUniformPartition ε hε ρ).HasMeshLe ε := fun n ↦ by
  simp only [shiftedUniformPartition_pts, Int.cast_add, Int.cast_one]; linarith

end SpacePartition

/-! ### Lebesgue stopping times -/

section LebesgueTime

/-- One-step transition of Lebesgue stopping times from `τ`, returning `⊤` if `w` never later
reaches a partition endpoint distinct from `w τ`. -/
noncomputable def lebesgueNextTime (P : SpacePartition) (w : ℝ → ℝ) : WithTop ℝ → WithTop ℝ
  | ⊤ => ⊤
  | (τ : ℝ) => by
    classical
    exact if ∃ t > τ, w t ∈ P.endpoints ∧ w t ≠ w τ then
      ((sInf {t : ℝ | τ < t ∧ w t ∈ P.endpoints ∧ w t ≠ w τ} : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ)

lemma lebesgueNextTime_top (P : SpacePartition) (w : ℝ → ℝ) : lebesgueNextTime P w ⊤ = ⊤ := rfl

lemma lebesgueNextTime_coe (P : SpacePartition) (w : ℝ → ℝ) (τ : ℝ) :
    lebesgueNextTime P w (τ : ℝ) = by
      classical
      exact if ∃ t > τ, w t ∈ P.endpoints ∧ w t ≠ w τ then
        ((sInf {t : ℝ | τ < t ∧ w t ∈ P.endpoints ∧ w t ≠ w τ} : ℝ) : WithTop ℝ)
      else (⊤ : WithTop ℝ) := rfl

/-- The `n`-th Lebesgue stopping time `T_n(P, w)` starting from `T_0(P, w) = 0`. -/
noncomputable def lebesgueTime (P : SpacePartition) (w : ℝ → ℝ) : ℕ → WithTop ℝ
  | 0 => (0 : ℝ)
  | n + 1 => lebesgueNextTime P w (lebesgueTime P w n)

@[simp] lemma lebesgueTime_zero (P : SpacePartition) (w : ℝ → ℝ) :
    lebesgueTime P w 0 = (0 : ℝ) := rfl

lemma lebesgueTime_succ (P : SpacePartition) (w : ℝ → ℝ) (n : ℕ) :
    lebesgueTime P w (n + 1) = lebesgueNextTime P w (lebesgueTime P w n) := rfl

lemma lebesgueTime_succ_top (P : SpacePartition) (w : ℝ → ℝ) {n : ℕ}
    (h : lebesgueTime P w n = ⊤) : lebesgueTime P w (n + 1) = ⊤ := by
  rw [lebesgueTime_succ, h, lebesgueNextTime_top]

lemma lebesgueTime_succ_coe (P : SpacePartition) (w : ℝ → ℝ) {n : ℕ} {τ : ℝ}
    (h : lebesgueTime P w n = (τ : ℝ)) :
    lebesgueTime P w (n + 1) = lebesgueNextTime P w (τ : ℝ) := by rw [lebesgueTime_succ, h]

lemma lebesgueTime_mono (P : SpacePartition) (w : ℝ → ℝ) : Monotone (lebesgueTime P w) := by
  classical
  refine monotone_nat_of_le_succ fun n ↦ ?_
  cases h : lebesgueTime P w n with
  | top => simp [lebesgueTime_succ_top P w h]
  | coe τ =>
    rw [lebesgueTime_succ_coe P w h, lebesgueNextTime_coe]
    split_ifs with hex
    · exact WithTop.coe_le_coe.mpr (le_csInf hex fun _ ht ↦ ht.1.le)
    · exact le_top

lemma lebesgueTime_nonneg (P : SpacePartition) (w : ℝ → ℝ) (n : ℕ) :
    ((0 : ℝ) : WithTop ℝ) ≤ lebesgueTime P w n := lebesgueTime_mono P w (Nat.zero_le n)

lemma lebesgueTime_ne_top_of_le (P : SpacePartition) (w : ℝ → ℝ) {m n : ℕ} (hmn : m ≤ n)
    (hn : lebesgueTime P w n ≠ ⊤) : lebesgueTime P w m ≠ ⊤ := fun hm ↦
  hn (top_le_iff.mp (hm ▸ lebesgueTime_mono P w hmn))

/-- For continuous `w`, a finite transition `τ₁ ↦ τ₂ = lebesgueNextTime P w τ₁` satisfies
`τ₁ < τ₂`, `w τ₂ ∈ P.endpoints`, `w τ₂ ≠ w τ₁`, and avoids `P.endpoints \ {w τ₁}` on `(τ₁, τ₂)`. -/
theorem lebesgueNextTime_spec {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {τ₁ τ₂ : ℝ} (h : lebesgueNextTime P w (τ₁ : ℝ) = (τ₂ : ℝ)) :
    τ₁ < τ₂ ∧ w τ₂ ∈ P.endpoints ∧ w τ₂ ≠ w τ₁ ∧
      ∀ r ∈ Set.Ioo τ₁ τ₂, w r ∉ P.endpoints \ {w τ₁} := by
  classical
  rw [lebesgueNextTime_coe] at h; split_ifs at h with hex
  · set S : Set ℝ := {t : ℝ | τ₁ < t ∧ w t ∈ P.endpoints ∧ w t ≠ w τ₁}
    have hτ₂ : τ₂ = sInf S := WithTop.coe_injective h.symm
    have hbdd : BddBelow S := ⟨τ₁, fun _ ht ↦ ht.1.le⟩
    have hmem : τ₂ ∈ closure S := hτ₂ ▸ csInf_mem_closure (show S.Nonempty from hex) hbdd
    have hwτ₂ : w τ₂ ∈ P.endpoints \ {w τ₁} :=
      ((P.isClosed_endpoints_sdiff_singleton (w τ₁)).preimage hw).closure_subset_iff.mpr
        (fun _ (ht : _ ∈ S) ↦ ⟨ht.2.1, ht.2.2⟩) hmem
    exact ⟨lt_of_le_of_ne (hτ₂ ▸ le_csInf hex fun _ ht ↦ ht.1.le) fun e ↦ hwτ₂.2 (by simp [e]),
      hwτ₂.1, hwτ₂.2, fun _ hr hwr ↦ (csInf_le hbdd ⟨hr.1, hwr.1, hwr.2⟩).not_gt (hτ₂ ▸ hr.2)⟩
  · simp at h

theorem lebesgueTime_step_spec {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {n : ℕ} {τ₁ τ₂ : ℝ} (h₁ : lebesgueTime P w n = (τ₁ : ℝ))
    (h₂ : lebesgueTime P w (n + 1) = (τ₂ : ℝ)) :
    τ₁ < τ₂ ∧ w τ₂ ∈ P.endpoints ∧ w τ₂ ≠ w τ₁ ∧
      ∀ r ∈ Set.Ioo τ₁ τ₂, w r ∉ P.endpoints \ {w τ₁} :=
  lebesgueNextTime_spec hw (by rwa [← h₁, ← lebesgueTime_succ])

theorem lebesgueTime_lt_succ_of_ne_top {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {n : ℕ} (h : lebesgueTime P w (n + 1) ≠ ⊤) :
    lebesgueTime P w n < lebesgueTime P w (n + 1) := by
  obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp (lebesgueTime_ne_top_of_le P w (Nat.le_succ n) h)
  obtain ⟨τ₂, h₂⟩ := WithTop.ne_top_iff_exists.mp h
  rw [← h₁, ← h₂]; exact WithTop.coe_lt_coe.mpr (lebesgueTime_step_spec hw h₁.symm h₂.symm).1

theorem lebesgueTime_strictMono_of_ne_top {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {m n : ℕ} (hmn : m < n) (hn : lebesgueTime P w n ≠ ⊤) :
    lebesgueTime P w m < lebesgueTime P w n := by
  induction n with
  | zero => omega
  | succ k ih =>
    have hlt := lebesgueTime_lt_succ_of_ne_top hw hn
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hmk | rfl
    · exact (ih hmk (lebesgueTime_ne_top_of_le P w (Nat.le_succ k) hn)).trans hlt
    · exact hlt

theorem lebesgueTime_mem_endpoints {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {n : ℕ} (hn : 1 ≤ n) {τ : ℝ} (h : lebesgueTime P w n = (τ : ℝ)) : w τ ∈ P.endpoints := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp
    (lebesgueTime_ne_top_of_le P w (Nat.le_succ m) (by simp [h]))
  exact (lebesgueTime_step_spec hw h₁.symm h).2.1

private lemma not_mem_Ioo_endpoints_of_avoid {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {τ₁ τ₂ y : ℝ} (hlt : τ₁ < τ₂) (havoid : ∀ r ∈ Set.Ioo τ₁ τ₂, w r ∉ P.endpoints \ {w τ₁})
    (hyP : y ∈ P.endpoints) (hy : (w τ₁ < y ∧ y < w τ₂) ∨ (w τ₂ < y ∧ y < w τ₁)) : False := by
  rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨r, hr, hwr⟩ := intermediate_value_Icc hlt.le hw.continuousOn ⟨h1.le, h2.le⟩
    exact havoid r ⟨lt_of_le_of_ne hr.1 fun e ↦ by rw [← e] at hwr; exact h1.ne hwr,
      lt_of_le_of_ne hr.2 fun e ↦ by rw [e] at hwr; exact h2.ne' hwr⟩
      ⟨hwr ▸ hyP, by rw [hwr]; exact h1.ne'⟩
  · obtain ⟨r, hr, hwr⟩ := intermediate_value_Icc' hlt.le hw.continuousOn ⟨h1.le, h2.le⟩
    exact havoid r ⟨lt_of_le_of_ne hr.1 fun e ↦ by rw [← e] at hwr; exact h2.ne' hwr,
      lt_of_le_of_ne hr.2 fun e ↦ by rw [e] at hwr; exact h1.ne hwr⟩
      ⟨hwr ▸ hyP, by rw [hwr]; exact h2.ne⟩

/-- Stepping from a grid point `P.pts k` lands at an adjacent grid point `P.pts (k ± 1)`. -/
theorem lebesgueTime_adj_pts {P : SpacePartition} {w : ℝ → ℝ} (hw : Continuous w)
    {n : ℕ} {τ₁ τ₂ : ℝ} {k : ℤ} (h₁ : lebesgueTime P w n = (τ₁ : ℝ))
    (h₂ : lebesgueTime P w (n + 1) = (τ₂ : ℝ)) (hk : w τ₁ = P.pts k) :
    w τ₂ = P.pts (k + 1) ∨ w τ₂ = P.pts (k - 1) := by
  obtain ⟨hlt, ⟨m, hm⟩, hne, havoid⟩ := lebesgueTime_step_spec hw h₁ h₂
  have hmk : m ≠ k := fun h ↦ hne (by rw [← hm, h, hk])
  by_cases hgt : k < m
  · left; by_contra hne1; have : m ≠ k + 1 := fun h ↦ hne1 (by rw [← hm, h])
    exact not_mem_Ioo_endpoints_of_avoid hw hlt havoid (P.pts_mem_endpoints (k + 1))
      (Or.inl ⟨hk ▸ P.pts_lt_pts_succ k, hm ▸ P.strictMono (by omega)⟩)
  · right; by_contra hne1; have : m ≠ k - 1 := fun h ↦ hne1 (by rw [← hm, h])
    exact not_mem_Ioo_endpoints_of_avoid hw hlt havoid (P.pts_mem_endpoints (k - 1))
      (Or.inr ⟨hm ▸ P.strictMono (by omega), hk ▸ P.strictMono (by omega)⟩)

/-- On `P^ε`, every Lebesgue step starting from a grid point changes `w` by exactly `ε`. -/
theorem lebesgueTime_uniformPartition_step_abs_eq {w : ℝ → ℝ} (hw : Continuous w)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} {τ₁ τ₂ : ℝ}
    (h₁ : lebesgueTime (uniformPartition ε hε) w n = (τ₁ : ℝ))
    (h₂ : lebesgueTime (uniformPartition ε hε) w (n + 1) = (τ₂ : ℝ))
    (hmem : w τ₁ ∈ (uniformPartition ε hε).endpoints) : |w τ₂ - w τ₁| = ε := by
  obtain ⟨k, hk⟩ := hmem
  rcases lebesgueTime_adj_pts hw h₁ h₂ hk.symm with hup | hdn
  · rw [hup, ← hk, uniformPartition_pts, uniformPartition_pts,
      show ε * ((k + 1 : ℤ) : ℝ) - ε * (k : ℝ) = ε by push_cast; ring, abs_of_pos hε]
  · rw [hdn, ← hk, uniformPartition_pts, uniformPartition_pts,
      show ε * ((k - 1 : ℤ) : ℝ) - ε * (k : ℝ) = -ε by push_cast; ring, abs_neg, abs_of_pos hε]

/-- On `P^ε`, the first Lebesgue increment `|w(T_1) - w(0)|` is at most `ε`. -/
theorem lebesgueTime_uniformPartition_one_abs_le {w : ℝ → ℝ} (hw : Continuous w)
    {ε : ℝ} (hε : 0 < ε) {τ₁ : ℝ}
    (h₁ : lebesgueTime (uniformPartition ε hε) w 1 = (τ₁ : ℝ)) : |w τ₁ - w 0| ≤ ε := by
  set P := uniformPartition ε hε
  by_cases hmem : w 0 ∈ P.endpoints
  · exact (lebesgueTime_uniformPartition_step_abs_eq hw hε (lebesgueTime_zero _ _) h₁ hmem).le
  obtain ⟨k, hk, _⟩ := P.existsUnique_mem_Ico (w 0)
  have hk_lt : P.pts k < w 0 := lt_of_le_of_ne hk.1 fun h ↦ hmem ⟨k, h⟩
  obtain ⟨hlt, ⟨m, hm⟩, _, havoid⟩ := lebesgueTime_step_spec hw (lebesgueTime_zero _ _) h₁
  have hm_cases : m = k ∨ m = k + 1 := by_contra fun hnot ↦ by
    push Not at hnot
    exact (lt_or_gt_of_ne hnot.1).elim
      (fun h ↦ not_mem_Ioo_endpoints_of_avoid hw hlt havoid (P.pts_mem_endpoints k)
        (Or.inr ⟨hm ▸ P.strictMono h, hk_lt⟩))
      (fun h ↦ not_mem_Ioo_endpoints_of_avoid hw hlt havoid (P.pts_mem_endpoints (k + 1))
        (Or.inl ⟨hk.2, hm ▸ P.strictMono (by omega)⟩))
  have hdiff : P.pts (k + 1) - P.pts k = ε := by
    simp only [P, uniformPartition_pts, Int.cast_add, Int.cast_one]; ring
  rcases hm_cases with rfl | rfl
  · rw [← hm, abs_sub_comm, abs_of_pos (sub_pos.mpr hk_lt)]; linarith [hk.2, hdiff]
  · rw [← hm, abs_of_pos (sub_pos.mpr hk.2)]; linarith [hk_lt, hdiff]

/-- For any continuous path `w`, space partition `P`, and horizon `t`, only finitely many
Lebesgue stopping times satisfy `T_n(P, w) ≤ t`. -/
theorem finite_lebesgueTime_le_of_continuous (P : SpacePartition) {w : ℝ → ℝ}
    (hw : Continuous w) (t : ℝ) : {n : ℕ | lebesgueTime P w n ≤ (t : WithTop ℝ)}.Finite := by
  by_cases ht : t < 0
  · exact Set.finite_empty.subset fun n hn ↦
      (WithTop.coe_le_coe.mp ((lebesgueTime_nonneg P w n).trans hn)).not_gt ht
  push Not at ht
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := t)).image hw).isBounded.subset_closedBall 0
  have hbound : ∀ r ∈ Set.Icc 0 t, |w r| ≤ M := fun r hr ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨r, hr, rfl⟩
  obtain ⟨a, ha⟩ := (P.tendsto_atBot.eventually (eventually_lt_atBot (-M))).exists
  obtain ⟨b, hb⟩ := (P.tendsto_atTop.eventually (eventually_gt_atTop M)).exists
  have h0M : 0 ≤ M := (abs_nonneg (w 0)).trans (hbound 0 ⟨le_rfl, ht⟩)
  let I : Finset ℤ := Finset.Ico a b
  have hIne : I.Nonempty := ⟨a, Finset.mem_Ico.mpr
    ⟨le_rfl, P.strictMono.lt_iff_lt.mp (by linarith)⟩⟩
  let η : ℝ := I.inf' hIne fun k ↦ P.pts (k + 1) - P.pts k
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := t)).uniformContinuousOn_of_continuous hw.continuousOn) η
    ((Finset.lt_inf'_iff hIne).mpr fun k _ ↦ P.sub_pts_pos k)
  have hmemI : ∀ k : ℤ, |P.pts k| ≤ M → k ∈ I := fun k hk ↦ Finset.mem_Ico.mpr
    ⟨(P.strictMono.lt_iff_lt.mp (ha.trans_le (neg_le_of_abs_le hk))).le,
     P.strictMono.lt_iff_lt.mp ((le_of_abs_le hk).trans_lt hb)⟩
  have hpos : {n : ℕ | 1 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)}.Finite := by
    refine finite_of_gap (f := fun n ↦ (lebesgueTime P w n).untopD 0) (a := 0) (b := t) hδ
      (fun n hn ↦ ?_) (fun i hi j hj hne ↦ ?_)
    · obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn.2)
      rw [← hτ, WithTop.untopD_coe]
      exact ⟨WithTop.coe_le_coe.mp (hτ ▸ lebesgueTime_nonneg P w n),
        WithTop.coe_le_coe.mp (hτ ▸ hn.2)⟩
    · wlog hlt : i < j generalizing i j
      · rw [abs_sub_comm]; exact this j hj i hi hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
      obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hi.2)
      obtain ⟨τ₂, h₂⟩ := WithTop.ne_top_iff_exists.mp (lebesgueTime_ne_top_of_le P w
        (Nat.add_one_le_iff.mpr hlt) (ne_top_of_le_ne_top WithTop.coe_ne_top hj.2))
      obtain ⟨τ₃, h₃⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hj.2)
      obtain ⟨h12, ⟨k₂, hk₂⟩, hne12, _⟩ := lebesgueTime_step_spec hw h₁.symm h₂.symm
      have h23 : τ₂ ≤ τ₃ := WithTop.coe_le_coe.mp
        (h₂ ▸ h₃ ▸ lebesgueTime_mono P w (Nat.add_one_le_iff.mpr hlt))
      have hτ₁ : τ₁ ∈ Set.Icc 0 t :=
        ⟨WithTop.coe_le_coe.mp (h₁ ▸ lebesgueTime_nonneg P w i), WithTop.coe_le_coe.mp (h₁ ▸ hi.2)⟩
      have hτ₂ : τ₂ ∈ Set.Icc 0 t :=
        ⟨hτ₁.1.trans h12.le, h23.trans (WithTop.coe_le_coe.mp (h₃ ▸ hj.2))⟩
      obtain ⟨k₁, hk₁⟩ := lebesgueTime_mem_endpoints hw hi.1 h₁.symm
      have hsep : ∀ {u v : ℤ}, u < v → |P.pts u| ≤ M → η ≤ P.pts v - P.pts u := fun huv hu ↦ by
        have := Finset.inf'_le (f := fun k ↦ P.pts (k + 1) - P.pts k) (hmemI _ hu)
        linarith [P.strictMono.monotone (Int.add_one_le_iff.mpr huv)]
      have hη_le : η ≤ |w τ₂ - w τ₁| := by
        have hk_ne : k₁ ≠ k₂ := fun e ↦ hne12 (by rw [← hk₁, ← hk₂, e])
        rcases lt_or_gt_of_ne hk_ne with h | h
        · rw [← hk₁, ← hk₂, abs_of_pos (sub_pos.mpr (P.strictMono h))]
          exact hsep h (hk₁.symm ▸ hbound τ₁ hτ₁)
        · rw [← hk₁, ← hk₂, abs_sub_comm, abs_of_pos (sub_pos.mpr (P.strictMono h))]
          exact hsep h (hk₂.symm ▸ hbound τ₂ hτ₂)
      have hstep : δ ≤ τ₂ - τ₁ := by_contra fun hlt_δ ↦ by
        have := hδw τ₂ hτ₂ τ₁ hτ₁
          (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h12)]; exact not_le.mp hlt_δ)
        rw [Real.dist_eq] at this; linarith
      rw [← h₁, ← h₃, WithTop.untopD_coe, WithTop.untopD_coe, abs_sub_comm,
        abs_of_pos (sub_pos.mpr (h12.trans_le h23))]; linarith
  exact (hpos.insert 0).subset fun n hn ↦ (Nat.eq_zero_or_pos n).elim Or.inl fun h ↦ Or.inr ⟨h, hn⟩

end LebesgueTime

/-! ### Upcrossings, downcrossings, and modified upcrossings -/

section Upcrossings

/-- The set of excursion pairs `(u, v) ∈ [s, t]²` along which `w` upcrosses `[0, ε]`. -/
def upcrossingSet (s t ε : ℝ) (w : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t ∧ w p.1 = 0 ∧ w p.2 = ε ∧
    ∀ r ∈ Set.Ioo p.1 p.2, w r ∈ Set.Ioo 0 ε}

lemma mem_upcrossingSet_iff {s t ε : ℝ} {w : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ upcrossingSet s t ε w ↔ s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t ∧ w p.1 = 0 ∧ w p.2 = ε ∧
      ∀ r ∈ Set.Ioo p.1 p.2, w r ∈ Set.Ioo 0 ε := Iff.rfl

/-- The number `U_{s, t}(ε, w)` of upcrossings of `[0, ε]` by `w` on `[s, t]`. -/
noncomputable def upcrossings (s t ε : ℝ) (w : ℝ → ℝ) : ℕ := (upcrossingSet s t ε w).ncard

lemma upcrossings_def (s t ε : ℝ) (w : ℝ → ℝ) :
    upcrossings s t ε w = (upcrossingSet s t ε w).ncard := rfl

/-- The number `D_{s, t}(ε, w) = U_{s, t}(ε, ε - w)` of downcrossings of `[0, ε]` on `[s, t]`. -/
noncomputable def downcrossings (s t ε : ℝ) (w : ℝ → ℝ) : ℕ :=
  upcrossings s t ε (fun r ↦ ε - w r)

lemma downcrossings_def (s t ε : ℝ) (w : ℝ → ℝ) :
    downcrossings s t ε w = upcrossings s t ε (fun r ↦ ε - w r) := rfl

/-- The modified upcrossing count `Ū_{s, t}(ε, w) = U_{s, t}(ε, w) + 1_{w s ∈ (0, ε)}`. -/
noncomputable def upcrossingsBar (s t ε : ℝ) (w : ℝ → ℝ) : ℕ :=
  by classical exact upcrossings s t ε w + if w s ∈ Set.Ioo 0 ε then 1 else 0

lemma upcrossingsBar_def (s t ε : ℝ) (w : ℝ → ℝ) :
    upcrossingsBar s t ε w =
      by classical exact upcrossings s t ε w + if w s ∈ Set.Ioo 0 ε then 1 else 0 := rfl

lemma mem_upcrossingSet_sub_iff {s t ε : ℝ} {w : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ upcrossingSet s t ε (fun r ↦ ε - w r) ↔
      s ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t ∧ w p.1 = ε ∧ w p.2 = 0 ∧
        ∀ r ∈ Set.Ioo p.1 p.2, w r ∈ Set.Ioo 0 ε := by
  simp only [mem_upcrossingSet_iff, Set.mem_Ioo, sub_eq_zero, sub_eq_self]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    exact ⟨h1, h2, h3, h4.symm, h5, fun r hr ↦
      ⟨by linarith [(h6 r hr).2], by linarith [(h6 r hr).1]⟩⟩

lemma upcrossingSet_eq_empty_of_le {s t ε : ℝ} (hst : t ≤ s) (w : ℝ → ℝ) :
    upcrossingSet s t ε w = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ by linarith [h.1, h.2.1, h.2.2.1]

lemma upcrossings_of_le {s t ε : ℝ} (hst : t ≤ s) (w : ℝ → ℝ) : upcrossings s t ε w = 0 := by
  simp [upcrossings_def, upcrossingSet_eq_empty_of_le hst]

lemma downcrossings_of_le {s t ε : ℝ} (hst : t ≤ s) (w : ℝ → ℝ) : downcrossings s t ε w = 0 :=
  upcrossings_of_le hst _

lemma upcrossingSet_eq_empty_of_eps_nonpos {s t ε : ℝ} (hε : ε ≤ 0) (w : ℝ → ℝ) :
    upcrossingSet s t ε w = ∅ := Set.eq_empty_of_forall_notMem fun p h ↦ by
  have hm := h.2.2.2.2.2 ((p.1 + p.2) / 2) ⟨by linarith [h.2.1], by linarith [h.2.1]⟩
  linarith [hm.1, hm.2]

lemma upcrossings_of_eps_nonpos {s t ε : ℝ} (hε : ε ≤ 0) (w : ℝ → ℝ) : upcrossings s t ε w = 0 := by
  simp [upcrossings_def, upcrossingSet_eq_empty_of_eps_nonpos hε]

lemma downcrossings_of_eps_nonpos {s t ε : ℝ} (hε : ε ≤ 0) (w : ℝ → ℝ) :
    downcrossings s t ε w = 0 := upcrossings_of_eps_nonpos hε _

lemma downcrossings_sub_self (s t ε : ℝ) (w : ℝ → ℝ) :
    downcrossings s t ε (fun r ↦ ε - w r) = upcrossings s t ε w := by simp [downcrossings_def]

private lemma crossing_intervals_disjoint {a₁ b₁ a₂ b₂ ε : ℝ} {w : ℝ → ℝ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂)
    (he1 : (w a₁ = 0 ∨ w a₁ = ε) ∧ (w b₁ = 0 ∨ w b₁ = ε))
    (he2 : (w a₂ = 0 ∨ w a₂ = ε) ∧ (w b₂ = 0 ∨ w b₂ = ε))
    (hi1 : ∀ r ∈ Set.Ioo a₁ b₁, w r ∈ Set.Ioo 0 ε) (hi2 : ∀ r ∈ Set.Ioo a₂ b₂, w r ∈ Set.Ioo 0 ε)
    (hne : (a₁, b₁) ≠ (a₂, b₂)) : b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra hnot; push Not at hnot
  have ha : a₁ = a₂ := by_contra fun h ↦ by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hm := hi1 a₂ ⟨hlt, hnot.1⟩; rcases he2.1 with h0 | hε <;> linarith [hm.1, hm.2]
    · have hm := hi2 a₁ ⟨hgt, hnot.2⟩; rcases he1.1 with h0 | hε <;> linarith [hm.1, hm.2]
  have hb : b₁ = b₂ := by_contra fun h ↦ by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have hm := hi2 b₁ ⟨ha ▸ h1, hlt⟩; rcases he1.2 with h0 | hε <;> linarith [hm.1, hm.2]
    · have hm := hi1 b₂ ⟨ha.symm ▸ h2, hgt⟩; rcases he2.2 with h0 | hε <;> linarith [hm.1, hm.2]
  exact hne (Prod.ext ha hb)

lemma upcrossingSet_disjoint {s t ε : ℝ} {w : ℝ → ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ upcrossingSet s t ε w) (hq : q ∈ upcrossingSet s t ε w) (hne : p ≠ q) :
    p.2 ≤ q.1 ∨ q.2 ≤ p.1 :=
  crossing_intervals_disjoint hp.2.1 hq.2.1
    ⟨Or.inl hp.2.2.2.1, Or.inr hp.2.2.2.2.1⟩ ⟨Or.inl hq.2.2.2.1, Or.inr hq.2.2.2.2.1⟩
    hp.2.2.2.2.2 hq.2.2.2.2.2 hne

lemma upcrossingSet_finite {s t ε : ℝ} {w : ℝ → ℝ} (hw : Continuous w) :
    (upcrossingSet s t ε w).Finite := by
  by_cases hst : t ≤ s; · rw [upcrossingSet_eq_empty_of_le hst]; exact Set.finite_empty
  by_cases hε : ε ≤ 0; · rw [upcrossingSet_eq_empty_of_eps_nonpos hε]; exact Set.finite_empty
  push Not at hst hε
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous hw.continuousOn) ε hε
  have hgap : ∀ p ∈ upcrossingSet s t ε w, δ ≤ p.2 - p.1 := fun p hp ↦ by_contra fun hlt ↦ by
    have := hδw p.2 ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩ p.1 ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩
      (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hp.2.1)]; exact not_le.mp hlt)
    rw [Real.dist_eq, hp.2.2.2.2.1, hp.2.2.2.1, sub_zero, abs_of_pos hε] at this
    exact lt_irrefl _ this
  refine finite_of_gap (f := Prod.fst) (a := s) (b := t) hδ
    (fun p hp ↦ ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩) fun p hp q hq hne ↦ ?_
  rcases upcrossingSet_disjoint hp hq hne with hle | hle
  · rw [abs_sub_comm, abs_of_nonneg (by linarith [hp.2.1])]; linarith [hgap p hp]
  · rw [abs_of_nonneg (by linarith [hq.2.1])]; linarith [hgap q hq]

/-- Intermediate-value extraction of a minimal upcrossing excursion inside `[a, b]`. -/
theorem exists_upcrossing_of_le_of_ge {w : ℝ → ℝ} (hw : Continuous w) {a b ε : ℝ}
    (hab : a < b) (hε : 0 < ε) (ha : w a ≤ 0) (hb : ε ≤ w b) :
    ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ w u = 0 ∧ w v = ε ∧
      ∀ r ∈ Set.Ioo u v, w r ∈ Set.Ioo 0 ε := by
  set Sv : Set ℝ := {r ∈ Set.Icc a b | w r = ε}
  obtain ⟨r₀, hr₀, hwr₀⟩ := intermediate_value_Icc hab.le hw.continuousOn ⟨ha.trans hε.le, hb⟩
  have hSv_bdd : BddBelow Sv := ⟨a, fun _ hr ↦ hr.1.1⟩; set v : ℝ := sInf Sv
  have hv : v ∈ Sv :=
    (isClosed_Icc.inter (isClosed_singleton.preimage hw)).csInf_mem ⟨r₀, hr₀, hwr₀⟩ hSv_bdd
  have hav : a < v := lt_of_le_of_ne hv.1.1 fun e ↦ by rw [← e] at hv; linarith [hv.2]
  set Su : Set ℝ := {r ∈ Set.Icc a v | w r = 0}
  obtain ⟨r₁, hr₁, hwr₁⟩ := intermediate_value_Icc hav.le hw.continuousOn ⟨ha, hv.2 ▸ hε.le⟩
  have hSu_bdd : BddAbove Su := ⟨v, fun _ hr ↦ hr.1.2⟩; set u : ℝ := sSup Su
  have hu : u ∈ Su :=
    (isClosed_Icc.inter (isClosed_singleton.preimage hw)).csSup_mem ⟨r₁, hr₁, hwr₁⟩ hSu_bdd
  refine ⟨u, v, hu.1.1, lt_of_le_of_ne hu.1.2 fun e ↦ by rw [e] at hu; linarith [hu.2, hv.2],
    hv.1.2, hu.2, hv.2, fun r hr ↦ ⟨by_contra fun hle0 ↦ ?_, by_contra fun hge ↦ ?_⟩⟩
  · obtain ⟨r', hr', hwr'⟩ :=
      intermediate_value_Icc hr.2.le hw.continuousOn ⟨not_lt.mp hle0, hv.2 ▸ hε.le⟩
    exact (le_csSup hSu_bdd ⟨⟨hu.1.1.trans (hr.1.le.trans hr'.1), hr'.2⟩, hwr'⟩).not_gt
      (hr.1.trans_le hr'.1)
  · obtain ⟨r', hr', hwr'⟩ :=
      intermediate_value_Icc (hu.1.1.trans hr.1.le) hw.continuousOn ⟨ha.trans hε.le, not_lt.mp hge⟩
    exact (csInf_le hSv_bdd ⟨⟨hr'.1, hr'.2.trans (hr.2.le.trans hv.1.2)⟩, hwr'⟩).not_gt
      (hr'.2.trans_lt hr.2)

private noncomputable def hitNonpos (a t : ℝ) (w : ℝ → ℝ) : ℝ := by
  classical
  exact if ∃ r ∈ Set.Icc a t, w r ≤ 0 then sInf {r ∈ Set.Icc a t | w r ≤ 0} else t + 1

private lemma hitNonpos_of_gt {a t : ℝ} (h : t < a) (w : ℝ → ℝ) : hitNonpos a t w = t + 1 := by
  classical exact ite_eq_right_iff.mpr fun ⟨_, hr, _⟩ ↦ by linarith [hr.1, hr.2]

private lemma hitNonpos_le_iff {w : ℝ → ℝ} (hw : Continuous w) {a t c : ℝ} (hct : c ≤ t) :
    hitNonpos a t w ≤ c ↔ ∃ r ∈ Set.Icc a c, w r ≤ 0 := by
  classical
  dsimp only [hitNonpos]; split_ifs with hex
  · have hbdd : BddBelow {r ∈ Set.Icc a t | w r ≤ 0} := ⟨a, fun _ hr ↦ hr.1.1⟩
    have hmem := (isClosed_Icc.inter (isClosed_Iic.preimage hw)).csInf_mem hex hbdd
    exact ⟨fun hle ↦ ⟨_, ⟨hmem.1.1, hle⟩, hmem.2⟩,
      fun ⟨r, hr, hwr⟩ ↦ (csInf_le hbdd ⟨⟨hr.1, hr.2.trans hct⟩, hwr⟩).trans hr.2⟩
  · exact ⟨fun h ↦ by linarith, fun ⟨r, hr, hwr⟩ ↦ (hex ⟨r, ⟨hr.1, hr.2.trans hct⟩, hwr⟩).elim⟩

private lemma hitNonpos_spec {w : ℝ → ℝ} (hw : Continuous w) {a t : ℝ} (h : hitNonpos a t w ≤ t) :
    a ≤ hitNonpos a t w ∧ w (hitNonpos a t w) ≤ 0 ∧
      ∀ r ∈ Set.Ico a (hitNonpos a t w), 0 < w r := by
  classical
  dsimp only [hitNonpos] at h ⊢; split_ifs at h ⊢ with hex
  · have hbdd : BddBelow {r ∈ Set.Icc a t | w r ≤ 0} := ⟨a, fun _ hr ↦ hr.1.1⟩
    have hmem := (isClosed_Icc.inter (isClosed_Iic.preimage hw)).csInf_mem hex hbdd
    exact ⟨hmem.1.1, hmem.2, fun r hr ↦ by_contra fun hle ↦
      (csInf_le hbdd ⟨⟨hr.1, hr.2.le.trans h⟩, not_lt.mp hle⟩).not_gt hr.2⟩
  · linarith

private noncomputable def upcrossingTime (s t ε : ℝ) (w : ℝ → ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => hitNonpos (hitNonpos (upcrossingTime s t ε w k) t w) t (fun r ↦ ε - w r)

private lemma upcrossingTime_step_eq {w : ℝ → ℝ} (hw : Continuous w) {s t ε : ℝ} (hε : 0 < ε) :
    let τ₁ := upcrossingTime s t ε w 1
    (τ₁ ≤ t → upcrossings s t ε w = 1 + upcrossings τ₁ t ε w) ∧
    (t < τ₁ → upcrossings s t ε w = 0) := by
  have hw' : Continuous (fun r ↦ ε - w r) := by fun_prop
  set σ₀ := hitNonpos s t w; set τ₁ := hitNonpos σ₀ t (fun r ↦ ε - w r)
  have hge : ∀ p ∈ upcrossingSet s t ε w, σ₀ ≤ p.1 ∧ τ₁ ≤ p.2 := fun p hp ↦ by
    have hσ : σ₀ ≤ p.1 := (hitNonpos_le_iff hw (hp.2.1.le.trans hp.2.2.1)).mpr
      ⟨p.1, ⟨hp.1, le_rfl⟩, hp.2.2.2.1.le⟩
    exact ⟨hσ, (hitNonpos_le_iff hw' hp.2.2.1).mpr
      ⟨p.2, ⟨hσ.trans hp.2.1.le, le_rfl⟩, by linarith [hp.2.2.2.2.1]⟩⟩
  refine ⟨fun hτ₁ ↦ ?_, fun hτ₁ ↦ by
    simp [upcrossings_def, Set.eq_empty_of_forall_notMem fun p hp ↦
      hτ₁.not_ge ((hge p hp).2.trans hp.2.2.1)]⟩
  change τ₁ ≤ t at hτ₁; change upcrossings s t ε w = 1 + upcrossings τ₁ t ε w
  obtain ⟨hστ, hεw, _⟩ := hitNonpos_spec hw' hτ₁
  obtain ⟨hsσ, hwσ, _⟩ := hitNonpos_spec hw (hστ.trans hτ₁)
  have hστ' : σ₀ ≤ τ₁ := hστ; have hεw' : ε - w τ₁ ≤ 0 := hεw; have hwσ' : w σ₀ ≤ 0 := hwσ
  obtain ⟨u₁, v₁, hσu₁, hu₁v₁, hv₁τ₁, hwu₁, hwv₁, hmid⟩ := exists_upcrossing_of_le_of_ge hw
    (lt_of_le_of_ne hστ' fun e ↦ by rw [e] at hwσ'; linarith) hε hwσ' (by linarith)
  have hv₁_eq : v₁ = τ₁ := le_antisymm hv₁τ₁ <|
    (hitNonpos_le_iff hw' (hv₁τ₁.trans hτ₁)).mpr ⟨v₁, ⟨hσu₁.trans hu₁v₁.le, le_rfl⟩, by linarith⟩
  have hp₁ : (u₁, τ₁) ∈ upcrossingSet s t ε w :=
    ⟨hsσ.trans hσu₁, hv₁_eq ▸ hu₁v₁, hτ₁, hwu₁, hv₁_eq ▸ hwv₁, hv₁_eq ▸ hmid⟩
  have hset : upcrossingSet s t ε w = insert (u₁, τ₁) (upcrossingSet τ₁ t ε w) := by
    ext p; simp only [Set.mem_insert_iff]
    refine ⟨fun hp ↦ if heq : p = (u₁, τ₁) then Or.inl heq else Or.inr ?_,
      fun h ↦ h.elim (fun e ↦ e ▸ hp₁) fun hp ↦
        ⟨(hsσ.trans hστ').trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩⟩
    rcases upcrossingSet_disjoint hp hp₁ heq with hle | hle
    · linarith [(hge p hp).2, hv₁_eq ▸ hu₁v₁]
    · exact ⟨hle, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hnot : (u₁, τ₁) ∉ upcrossingSet τ₁ t ε w := fun h ↦ (hv₁_eq ▸ hu₁v₁).not_ge h.1
  rw [upcrossings_def, upcrossings_def, hset,
    Set.ncard_insert_of_notMem hnot (upcrossingSet_finite hw)]; omega

/-- Spatial interval-inclusion monotonicity of upcrossings. -/
theorem upcrossings_mono_Icc {w : ℝ → ℝ} (hw : Continuous w) {s t x₁ x₂ ε₁ ε₂ : ℝ}
    (hε₂ : 0 < ε₂) (hlo : x₁ ≤ x₂) (hhi : x₂ + ε₂ ≤ x₁ + ε₁) :
    upcrossings s t ε₁ (fun r ↦ w r - x₁) ≤ upcrossings s t ε₂ (fun r ↦ w r - x₂) := by
  classical
  have hwc : Continuous (fun r ↦ w r - x₂) := by fun_prop
  have hex : ∀ p : upcrossingSet s t ε₁ (fun r ↦ w r - x₁),
      ∃ q ∈ upcrossingSet s t ε₂ (fun r ↦ w r - x₂), p.1.1 ≤ q.1 ∧ q.2 ≤ p.1.2 := fun p ↦ by
    obtain ⟨u, v, hau, huv, hvb, hwu, hwv, hmid⟩ := exists_upcrossing_of_le_of_ge hwc p.2.2.1 hε₂
      (by linarith [p.2.2.2.2.1]) (by linarith [p.2.2.2.2.2.1])
    exact ⟨(u, v), ⟨p.2.1.trans hau, huv, hvb.trans p.2.2.2.1, hwu, hwv, hmid⟩, hau, hvb⟩
  choose g hg_mem hg_lo hg_hi using hex
  refine Set.ncard_le_ncard_of_injOn
    (fun p ↦ if h : p ∈ upcrossingSet s t ε₁ (fun r ↦ w r - x₁) then g ⟨p, h⟩ else (0, 0))
    (fun p hp ↦ by simpa [hp] using hg_mem ⟨p, hp⟩) ?_ (upcrossingSet_finite hwc)
  intro p hp q hq hpq; by_contra hne; simp only [hp, hq, ↓reduceDIte] at hpq
  rcases upcrossingSet_disjoint hp hq hne with hle | hle
  · have h1 := hg_hi ⟨p, hp⟩; have h2 := hg_lo ⟨q, hq⟩; have h3 := (hg_mem ⟨p, hp⟩).2.1
    rw [hpq] at h1 h3; linarith
  · have h1 := hg_hi ⟨q, hq⟩; have h2 := hg_lo ⟨p, hp⟩; have h3 := (hg_mem ⟨q, hq⟩).2.1
    rw [← hpq] at h1 h3; linarith

/-- Time-interval monotonicity of upcrossings. -/
theorem upcrossings_mono_time {w : ℝ → ℝ} (hw : Continuous w) {s₁ s₂ t₁ t₂ ε : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₂ ≤ t₁) : upcrossings s₂ t₂ ε w ≤ upcrossings s₁ t₁ ε w :=
  Set.ncard_le_ncard (fun _ hp ↦ ⟨hs.trans hp.1, hp.2.1, hp.2.2.1.trans ht, hp.2.2.2⟩)
    (upcrossingSet_finite hw)

/-- Time-interval monotonicity of downcrossings. -/
theorem downcrossings_mono_time {w : ℝ → ℝ} (hw : Continuous w) {s₁ s₂ t₁ t₂ ε : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₂ ≤ t₁) : downcrossings s₂ t₂ ε w ≤ downcrossings s₁ t₁ ε w :=
  upcrossings_mono_time (continuous_const.sub hw) hs ht

theorem exists_eq_of_pos_upcrossings {s t ε a : ℝ} {w : ℝ → ℝ}
    (h : 0 < upcrossings s t ε (fun r ↦ w r - a)) : ∃ r ∈ Set.Icc s t, w r = a := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact ⟨p.1, ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, sub_eq_zero.mp hp.2.2.2.1⟩

theorem exists_eq_add_of_pos_upcrossings {s t ε a : ℝ} {w : ℝ → ℝ}
    (h : 0 < upcrossings s t ε (fun r ↦ w r - a)) : ∃ r ∈ Set.Icc s t, w r = a + ε := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h.ne'
  exact ⟨p.2, ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩, by linarith [hp.2.2.2.2.1]⟩

theorem exists_eq_of_pos_downcrossings {s t ε a : ℝ} {w : ℝ → ℝ}
    (h : 0 < downcrossings s t ε (fun r ↦ w r - a)) :
    (∃ r ∈ Set.Icc s t, w r = a) ∧ (∃ r ∈ Set.Icc s t, w r = a + ε) := by
  obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h.ne'; rw [mem_upcrossingSet_sub_iff] at hp
  exact ⟨⟨p.2, ⟨hp.1.trans hp.2.1.le, hp.2.2.1⟩, sub_eq_zero.mp hp.2.2.2.2.1⟩,
    ⟨p.1, ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, by linarith [hp.2.2.2.1]⟩⟩

theorem upcrossings_eq_zero_of_abs_gt {s t ε a : ℝ} {w : ℝ → ℝ}
    (h : ∀ r ∈ Set.Icc s t, |w r| < |a|) : upcrossings s t ε (fun r ↦ w r - a) = 0 :=
  by_contra fun hne ↦ by
    obtain ⟨r, hr, hwr⟩ := exists_eq_of_pos_upcrossings (Nat.pos_of_ne_zero hne)
    exact (h r hr).ne (congrArg abs hwr)

theorem downcrossings_eq_zero_of_abs_gt {s t ε a : ℝ} {w : ℝ → ℝ}
    (h : ∀ r ∈ Set.Icc s t, |w r| < |a|) : downcrossings s t ε (fun r ↦ w r - a) = 0 :=
  by_contra fun hne ↦ by
    obtain ⟨⟨r, hr, hwr⟩, _⟩ := exists_eq_of_pos_downcrossings (Nat.pos_of_ne_zero hne)
    exact (h r hr).ne (congrArg abs hwr)

private lemma upcrossings_affine {s t ε lam c b : ℝ} (hlam : 0 < lam) (hc : 0 < c) (w : ℝ → ℝ) :
    upcrossings s t ε w =
      upcrossings (c * s + b) (c * t + b) (lam * ε) (fun r ↦ lam * w ((r - b) / c)) := by
  let e : ℝ × ℝ ≃ ℝ × ℝ := ⟨fun p ↦ (c * p.1 + b, c * p.2 + b),
    fun p ↦ ((p.1 - b) / c, (p.2 - b) / c),
    fun _ ↦ Prod.ext (by simp [hc.ne']) (by simp [hc.ne']),
    fun _ ↦ Prod.ext (by dsimp only; rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel])
      (by dsimp only; rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel])⟩
  have himg : e '' upcrossingSet s t ε w =
      upcrossingSet (c * s + b) (c * t + b) (lam * ε) (fun r ↦ lam * w ((r - b) / c)) := by
    ext ⟨u, v⟩; simp only [Set.mem_image, mem_upcrossingSet_iff, e, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨u', v'⟩, ⟨h1, h2, h3, h4, h5, h6⟩, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨by linarith [mul_le_mul_of_nonneg_left h1 hc.le],
        by linarith [mul_lt_mul_of_pos_left h2 hc],
        by linarith [mul_le_mul_of_nonneg_left h3 hc.le],
        by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne', h4, mul_zero],
        by rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne', h5], fun r hr ↦ ?_⟩
      have hm := h6 ((r - b) / c) ⟨(lt_div_iff₀ hc).mpr (by linarith [hr.1]),
        (div_lt_iff₀ hc).mpr (by linarith [hr.2])⟩
      exact ⟨mul_pos hlam hm.1, mul_lt_mul_of_pos_left hm.2 hlam⟩
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨((u - b) / c, (v - b) / c), ⟨(le_div_iff₀ hc).mpr (by linarith),
        div_lt_div_of_pos_right (by linarith) hc, (div_le_iff₀ hc).mpr (by linarith),
        (mul_eq_zero.mp h4).resolve_left hlam.ne', mul_left_cancel₀ hlam.ne' h5, fun r hr ↦ ?_⟩,
        Prod.ext (by dsimp only; rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel])
          (by dsimp only; rw [mul_div_cancel₀ _ hc.ne', sub_add_cancel])⟩
      have hm := h6 (c * r + b)
        ⟨by linarith [(div_lt_iff₀ hc).mp hr.1], by linarith [(lt_div_iff₀ hc).mp hr.2]⟩
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hc.ne'] at hm
      exact ⟨pos_of_mul_pos_right hm.1 hlam.le, lt_of_mul_lt_mul_left hm.2 hlam.le⟩
  rw [upcrossings_def, upcrossings_def, ← himg, Set.ncard_image_of_injective _ e.injective]

/-- Time-shift invariance of `upcrossings`. -/
theorem upcrossings_shift (s t ε : ℝ) (w : ℝ → ℝ) :
    upcrossings s t ε w = upcrossings 0 (t - s) ε (fun r ↦ w (s + r)) := by
  simpa [sub_eq_add_neg, add_comm] using
    upcrossings_affine one_pos one_pos (b := -s) w (s := s) (t := t) (ε := ε)

/-- Pathwise scaling identity for `upcrossings`. -/
theorem upcrossings_scaling {s t ε lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) (w : ℝ → ℝ) :
    upcrossings s t ε w = upcrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c)) := by
  simpa using upcrossings_affine hlam hc (b := 0) w (s := s) (t := t) (ε := ε)

private lemma upcrossings_split_exact {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    upcrossings r t ε w = upcrossings r s ε w + upcrossings s t ε w +
      ({p ∈ upcrossingSet r t ε w | p.1 < s ∧ s < p.2}).ncard ∧
      ({p ∈ upcrossingSet r t ε w | p.1 < s ∧ s < p.2}).ncard ≤
        (by classical exact if w s ∈ Set.Ioo 0 ε then 1 else 0) := by
  classical
  set A := upcrossingSet r s ε w; set B := upcrossingSet s t ε w
  set C := {p ∈ upcrossingSet r t ε w | p.1 < s ∧ s < p.2}
  have hfinA := upcrossingSet_finite hw (s := r) (t := s) (ε := ε)
  have hfinB := upcrossingSet_finite hw (s := s) (t := t) (ε := ε)
  have hfinC : C.Finite := (upcrossingSet_finite hw).subset fun _ hp ↦ hp.1
  have hunion : upcrossingSet r t ε w = A ∪ B ∪ C := by
    ext p; simp only [Set.mem_union, A, B, C, Set.mem_ofPred_eq, mem_upcrossingSet_iff]
    refine ⟨fun hp ↦ if h1 : p.2 ≤ s then Or.inl (Or.inl ⟨hp.1, hp.2.1, h1, hp.2.2.2⟩)
      else if h2 : s ≤ p.1 then Or.inl (Or.inr ⟨h2, hp.2.1, hp.2.2.1, hp.2.2.2⟩)
      else Or.inr ⟨hp, not_le.mp h2, not_le.mp h1⟩, ?_⟩
    rintro ((⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) | ⟨hp, _⟩)
    · exact ⟨h1, h2, h3.trans hst, h4⟩
    · exact ⟨hrs.trans h1, h2, h3, h4⟩
    · exact hp
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun _ a b ↦ by linarith [a.2.1, a.2.2.1, b.1]
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun _ a c ↦ by linarith [a.2.2.1, c.2.2]
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun _ b c ↦ by linarith [b.1, c.2.1]
  refine ⟨by rw [upcrossings_def, upcrossings_def, upcrossings_def, hunion,
      Set.ncard_union_eq (hAC.union_left hBC) (hfinA.union hfinB) hfinC,
      Set.ncard_union_eq hAB hfinA hfinB], ?_⟩
  split_ifs with hws
  · exact (Set.ncard_le_one hfinC).mpr fun p hp q hq ↦ by_contra fun hne ↦ by
      rcases upcrossingSet_disjoint hp.1 hq.1 hne with hle | hle <;>
        linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2]
  · simp [Set.eq_empty_of_forall_notMem fun p (hp : p ∈ C) ↦
      hws (hp.1.2.2.2.2.2 s ⟨hp.2.1, hp.2.2⟩)]

/-- Superadditivity of `upcrossings`. -/
theorem upcrossings_add_le {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    upcrossings r s ε w + upcrossings s t ε w ≤ upcrossings r t ε w := by
  have := (upcrossings_split_exact hw hrs hst (ε := ε)).1; omega

/-- Subadditivity of `upcrossingsBar`. -/
theorem upcrossingsBar_le_add {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    upcrossingsBar r t ε w ≤ upcrossingsBar r s ε w + upcrossingsBar s t ε w := by
  classical obtain ⟨heq, hle⟩ := upcrossings_split_exact hw hrs hst (ε := ε)
  simp only [upcrossingsBar_def]; omega

/-- For a continuous path, the counts of upcrossings and downcrossings differ by at most `1`. -/
theorem abs_sub_upcrossings_downcrossings_le_one {w : ℝ → ℝ} (hw : Continuous w) (s t ε : ℝ) :
    |(upcrossings s t ε w : ℤ) - (downcrossings s t ε w : ℤ)| ≤ 1 := by
  suffices h : ∀ n : ℕ, ∀ s : ℝ, ∀ f : ℝ → ℝ, Continuous f →
      upcrossings s t ε f = n → n ≤ downcrossings s t ε f + 1 by
    have h1 := h _ s w hw rfl
    have h2 : downcrossings s t ε w ≤ upcrossings s t ε w + 1 := by
      rw [downcrossings_def]
      simpa [downcrossings_sub_self] using h _ s (fun r ↦ ε - w r) (by fun_prop) rfl
    rw [abs_le]; omega
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s f hf hU
    by_cases hε : ε ≤ 0; · rw [upcrossings_of_eps_nonpos hε] at hU; omega
    push Not at hε; by_cases hn1 : n ≤ 1; · omega
    have hf' : Continuous (fun r ↦ ε - f r) := by fun_prop
    obtain ⟨hstep, hzero⟩ := upcrossingTime_step_eq hf hε (s := s) (t := t)
    set τ₁ := upcrossingTime s t ε f 1
    have hτ₁ : τ₁ ≤ t := by_contra fun hgt ↦ by have := hzero (not_le.mp hgt); omega
    have hU1 : upcrossings s t ε f = 1 + upcrossings τ₁ t ε f := hstep hτ₁
    obtain ⟨hστ, hεf, _⟩ := hitNonpos_spec hf' hτ₁
    obtain ⟨hsσ, _, _⟩ := hitNonpos_spec hf (hστ.trans hτ₁)
    have hsτ₁ : s ≤ τ₁ := hsσ.trans hστ; have hfτ₁ : ε - f τ₁ ≤ 0 := hεf
    set σ₁ := hitNonpos τ₁ t f
    obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero (by omega : upcrossings τ₁ t ε f ≠ 0)
    have hσ₁ : σ₁ ≤ t := (hitNonpos_le_iff hf le_rfl).mpr
      ⟨p.1, ⟨hp.1, hp.2.1.le.trans hp.2.2.1⟩, hp.2.2.2.1.le⟩
    obtain ⟨hτσ₁, hfσ₁, hpos_f⟩ := hitNonpos_spec hf hσ₁
    have hτσ₁' : τ₁ ≤ σ₁ := hτσ₁; have hfσ₁' : f σ₁ ≤ 0 := hfσ₁
    obtain ⟨u, v, h1, huv, h2, hwu, hwv, hmid⟩ := exists_upcrossing_of_le_of_ge hf'
      (lt_of_le_of_ne hτσ₁' fun e ↦ by rw [e] at hfτ₁; linarith) hε hfτ₁ (by linarith)
    have hD1 : 1 ≤ downcrossings τ₁ σ₁ ε f :=
      (Set.ncard_pos (upcrossingSet_finite hf')).mpr ⟨(u, v), ⟨h1, huv, h2, hwu, hwv, hmid⟩⟩
    have hUeq : upcrossings τ₁ t ε f = upcrossings σ₁ t ε f := by
      rw [upcrossings_def, upcrossings_def]; congr 1; ext q
      refine ⟨fun hq ↦ ⟨by_contra fun hltq ↦ ?_, hq.2.1, hq.2.2.1, hq.2.2.2⟩,
        fun hq ↦ ⟨hτσ₁'.trans hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩⟩
      linarith [hpos_f q.1 ⟨hq.1, not_le.mp hltq⟩, hq.2.2.2.1]
    have hIH := ih (upcrossings σ₁ t ε f) (by omega) σ₁ f hf rfl
    have hDadd := upcrossings_add_le hf' hτσ₁' hσ₁ (ε := ε)
    have hDmono := downcrossings_mono_time hf hsτ₁ le_rfl (t₁ := t) (ε := ε)
    simp only [downcrossings_def] at hD1 hDmono hIH ⊢; omega

end Upcrossings

/-! ### Uniform level crossings, exact decomposition, and Hölder bound -/

section LevelCrossings

/-- The uniform `ε`-level crossing count `K_{s, t}(ε, w)` of `w` over `[s, t]`, returning `0`
when `t ≤ s` or `ε ≤ 0`. -/
noncomputable def levelCrossings (s t ε : ℝ) (w : ℝ → ℝ) : ℕ := by
  classical
  exact if h : s < t ∧ 0 < ε then
    let P := uniformPartition ε h.2; let w' : ℝ → ℝ := fun r ↦ w (s + r)
    ({n : ℕ | 2 ≤ n ∧ lebesgueTime P w' n ≤ ((t - s : ℝ) : WithTop ℝ)}).ncard +
      if w s ∈ P.endpoints ∧ lebesgueTime P w' 1 ≤ ((t - s : ℝ) : WithTop ℝ) then 1 else 0 else 0

lemma levelCrossings_def (s t ε : ℝ) (w : ℝ → ℝ) :
    levelCrossings s t ε w = by
      classical
      exact if h : s < t ∧ 0 < ε then
        let P := uniformPartition ε h.2; let w' : ℝ → ℝ := fun r ↦ w (s + r)
        ({n : ℕ | 2 ≤ n ∧ lebesgueTime P w' n ≤ ((t - s : ℝ) : WithTop ℝ)}).ncard +
          if w s ∈ P.endpoints ∧ lebesgueTime P w' 1 ≤ ((t - s : ℝ) : WithTop ℝ) then 1 else 0
      else 0 := rfl

lemma levelCrossings_of_le {s t ε : ℝ} (hst : t ≤ s) (w : ℝ → ℝ) : levelCrossings s t ε w = 0 := by
  classical rw [levelCrossings_def, dite_eq_right_iff]; rintro ⟨h1, _⟩; exact (h1.not_ge hst).elim

lemma levelCrossings_of_eps_nonpos {s t ε : ℝ} (hε : ε ≤ 0) (w : ℝ → ℝ) :
    levelCrossings s t ε w = 0 := by
  classical rw [levelCrossings_def, dite_eq_right_iff]; rintro ⟨_, h2⟩; exact (h2.not_ge hε).elim

/-- Time-shift invariance `K_{s, t}(ε, w) = K_{0, t - s}(ε, w(s + ·))`. -/
theorem levelCrossings_shift (s t ε : ℝ) (w : ℝ → ℝ) :
    levelCrossings s t ε w = levelCrossings 0 (t - s) ε (fun r ↦ w (s + r)) := by
  classical simp only [levelCrossings_def, sub_pos, sub_zero, add_zero, zero_add]

private lemma mem_endpoints_add_int_mul {ε : ℝ} (hε : 0 < ε) (k : ℤ) (y : ℝ) :
    y + k * ε ∈ (uniformPartition ε hε).endpoints ↔ y ∈ (uniformPartition ε hε).endpoints := by
  simp only [mem_endpoints_uniformPartition_iff]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by push_cast; linarith⟩,
    fun ⟨m, hm⟩ ↦ ⟨m + k, by push_cast; linarith⟩⟩

/-- Grid-shift periodicity `K_{s, t}(ε, w + k * ε) = K_{s, t}(ε, w)` for `k : ℤ`. -/
theorem levelCrossings_add_int_mul (s t ε : ℝ) (w : ℝ → ℝ) (k : ℤ) :
    levelCrossings s t ε (fun r ↦ w r + k * ε) = levelCrossings s t ε w := by
  classical
  by_cases h : s < t ∧ 0 < ε
  · have hT : ∀ n, lebesgueTime (uniformPartition ε h.2) (fun r ↦ w (s + r) + k * ε) n =
        lebesgueTime (uniformPartition ε h.2) (fun r ↦ w (s + r)) n := fun n ↦ by
      induction n with
      | zero => rfl
      | succ m ih =>
        rw [lebesgueTime_succ, lebesgueTime_succ, ih]
        cases lebesgueTime (uniformPartition ε h.2) (fun r ↦ w (s + r)) m with
        | top => rfl
        | coe τ =>
          simp only [lebesgueNextTime_coe, mem_endpoints_add_int_mul h.2 k, ne_eq, add_left_inj]
    simp only [levelCrossings_def, h, and_self, ↓reduceDIte, mem_endpoints_add_int_mul h.2 k, hT]
  · simp [levelCrossings_def, h]

/-- Exact `p`-th variation identity along a uniform Lebesgue partition. -/
theorem tsum_lebesgueTime_rpow_eq {w : ℝ → ℝ} (hw : Continuous w) {ε t : ℝ} (hε : 0 < ε)
    (_ht : 0 ≤ t) (p : ℝ) :
    ∑' n : ℕ, (by
        classical
        exact if 1 ≤ n ∧ lebesgueTime (uniformPartition ε hε) w n ≤ (t : WithTop ℝ) then
          |w ((lebesgueTime (uniformPartition ε hε) w n).untopD 0) -
            w ((lebesgueTime (uniformPartition ε hε) w (n - 1)).untopD 0)| ^ p else 0) =
      ε ^ p * (levelCrossings 0 t ε w : ℝ) + (by
        classical
        exact if w 0 ∉ (uniformPartition ε hε).endpoints ∧
            lebesgueTime (uniformPartition ε hε) w 1 ≤ (t : WithTop ℝ) then
          |w ((lebesgueTime (uniformPartition ε hε) w 1).untopD 0) - w 0| ^ p else 0) := by
  classical
  set P := uniformPartition ε hε
  by_cases hT1 : lebesgueTime P w 1 ≤ (t : WithTop ℝ)
  · obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hT1)
    have htpos : 0 < t := (lebesgueTime_step_spec hw (lebesgueTime_zero P w) h₁.symm).1.trans_le
      (WithTop.coe_le_coe.mp (h₁ ▸ hT1))
    set S1 : Set ℕ := {n : ℕ | 1 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)}
    set S2 : Set ℕ := {n : ℕ | 2 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)}
    have hfin1 : S1.Finite := (finite_lebesgueTime_le_of_continuous P hw t).subset fun _ h ↦ h.2
    have hfin2 : S2.Finite := (finite_lebesgueTime_le_of_continuous P hw t).subset fun _ h ↦ h.2
    have hsum1 : ∑' n : ℕ, (if 1 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ) then
          |w ((lebesgueTime P w n).untopD 0) - w ((lebesgueTime P w (n - 1)).untopD 0)| ^ p
        else 0) =
        ∑ n ∈ hfin1.toFinset,
          |w ((lebesgueTime P w n).untopD 0) - w ((lebesgueTime P w (n - 1)).untopD 0)| ^ p := by
      have hne0 : ∀ n ∉ hfin1.toFinset,
          (if 1 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ) then
            |w ((lebesgueTime P w n).untopD 0) - w ((lebesgueTime P w (n - 1)).untopD 0)| ^ p
          else 0) = 0 := fun _ hn ↦
        ite_eq_right_iff.mpr fun h ↦ (hn (hfin1.mem_toFinset.mpr h)).elim
      rw [tsum_eq_sum hne0]
      exact Finset.sum_congr rfl fun n hn ↦
        ite_eq_left_iff.mpr fun h ↦ (h (hfin1.mem_toFinset.mp hn)).elim
    have hS1_eq : hfin1.toFinset = insert 1 hfin2.toFinset := by
      ext n; simp only [Set.Finite.mem_toFinset, Finset.mem_insert, S1, S2, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hn1, hle⟩
        exact (eq_or_lt_of_le hn1).imp Eq.symm fun h ↦ ⟨h, hle⟩
      · rintro (rfl | ⟨h2, hle⟩)
        · exact ⟨le_rfl, hT1⟩
        · exact ⟨by omega, hle⟩
    have hstep2 : ∀ n ∈ hfin2.toFinset, |w ((lebesgueTime P w n).untopD 0) -
        w ((lebesgueTime P w (n - 1)).untopD 0)| ^ p = ε ^ p := fun n hn ↦ by
      obtain ⟨hn2, hle⟩ := hfin2.mem_toFinset.mp hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨τ₂, h₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
      obtain ⟨τ₀, h₀⟩ := WithTop.ne_top_iff_exists.mp
        (lebesgueTime_ne_top_of_le P w (Nat.le_succ m) (by simp [← h₂]))
      simp only [Nat.add_sub_cancel, ← h₀, ← h₂, WithTop.untopD_coe]
      rw [lebesgueTime_uniformPartition_step_abs_eq hw hε h₀.symm h₂.symm
        (lebesgueTime_mem_endpoints hw (by omega) h₀.symm)]
    have hK : (levelCrossings 0 t ε w : ℝ) = (hfin2.toFinset.card : ℝ) +
        if w 0 ∈ P.endpoints then 1 else 0 := by
      simp only [levelCrossings_def, htpos, hε, and_self, ↓reduceDIte, zero_add, sub_zero]
      change ((S2.ncard + if w 0 ∈ P.endpoints ∧ lebesgueTime P w 1 ≤ (t : WithTop ℝ)
          then 1 else 0 : ℕ) : ℝ) = _
      rw [Set.ncard_eq_toFinset_card S2 hfin2, Nat.cast_add]; simp only [hT1, and_true]
      split_ifs <;> simp
    rw [hsum1, hS1_eq, Finset.sum_insert (by simp [S2]), Finset.sum_congr rfl hstep2,
      Finset.sum_const, nsmul_eq_mul, mul_comm (hfin2.toFinset.card : ℝ) (ε ^ p), hK]
    have hτ₁t : τ₁ ≤ t := WithTop.coe_le_coe.mp (h₁ ▸ hT1)
    simp only [Nat.sub_self, lebesgueTime_zero, ← h₁, WithTop.untopD_coe]
    by_cases hmem : w 0 ∈ P.endpoints
    · rw [lebesgueTime_uniformPartition_step_abs_eq hw hε (lebesgueTime_zero P w) h₁.symm hmem]
      simp [hmem]; ring
    · simp [hmem, hτ₁t]; ring
  · have h0 : ∀ n, ¬ (1 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)) := fun n ⟨hn1, hle⟩ ↦
      hT1 ((lebesgueTime_mono P w hn1).trans hle)
    have hK0 : levelCrossings 0 t ε w = 0 := by
      by_cases ht0 : t ≤ 0; · exact levelCrossings_of_le ht0 w
      simp only [levelCrossings_def, not_le.mp ht0, hε, and_self, ↓reduceDIte, zero_add, sub_zero]
      have hS2e : {n : ℕ | 2 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)} = ∅ :=
        Set.eq_empty_of_forall_notMem fun n ⟨hn2, hle⟩ ↦ h0 n ⟨by omega, hle⟩
      change {n : ℕ | 2 ≤ n ∧ lebesgueTime P w n ≤ (t : WithTop ℝ)}.ncard +
        (if w 0 ∈ P.endpoints ∧ lebesgueTime P w 1 ≤ (t : WithTop ℝ) then 1 else 0) = 0
      rw [hS2e, Set.ncard_empty, ite_eq_right_iff.mpr fun h ↦ (hT1 h.2).elim]
    simp [h0, hK0, hT1]

/-- Finite support of the spatial shift index `k : ℤ` in the decomposition of `K_{s, t}(ε, w)`. -/
theorem finite_support_upcrossings_add_downcrossings {w : ℝ → ℝ} (hw : Continuous w)
    {s t ε : ℝ} (hε : 0 < ε) :
    {k : ℤ | upcrossings s t ε (fun r ↦ w r - k * ε) +
        downcrossings s t ε (fun r ↦ w r - k * ε) ≠ 0}.Finite := by
  by_cases hst : t ≤ s
  · exact Set.finite_empty.subset fun k hk ↦ by
      simp [upcrossings_of_le hst, downcrossings_of_le hst] at hk
  push Not at hst
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := s) (b := t)).image hw).isBounded.subset_closedBall 0
  have hbound : ∀ r ∈ Set.Icc s t, |w r| ≤ M := fun r hr ↦ by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨r, hr, rfl⟩
  let K : ℤ := Int.ceil (M / ε) + 1
  refine (Set.finite_Icc (-K) K).subset fun k hk ↦ ?_
  have hpos : 0 < upcrossings s t ε (fun r ↦ w r - k * ε) ∨
      0 < downcrossings s t ε (fun r ↦ w r - k * ε) := by
    change upcrossings s t ε (fun r ↦ w r - k * ε) +
      downcrossings s t ε (fun r ↦ w r - k * ε) ≠ 0 at hk; omega
  obtain ⟨r, hr, hwr⟩ :=
    hpos.elim exists_eq_of_pos_upcrossings fun h ↦ (exists_eq_of_pos_downcrossings h).1
  have habs : |(k : ℝ)| * ε ≤ M := by
    rw [← abs_of_pos hε, ← abs_mul, ← hwr]; exact hbound r hr
  have hkle : |(k : ℝ)| < (K : ℝ) :=
    ((le_div_iff₀ hε).mpr habs).trans_lt (by dsimp [K]; push_cast; linarith [Int.le_ceil (M / ε)])
  rw [abs_lt] at hkle; exact ⟨by exact_mod_cast hkle.1.le, by exact_mod_cast hkle.2.le⟩

private lemma image_Ioo_subset_of_avoid_uniform {v : ℝ → ℝ} (hv : Continuous v) {ε u τ₂ : ℝ}
    (hε : 0 < ε) (hlt : u < τ₂) (k : ℤ)
    (havoid : ∀ r ∈ Set.Ioo u τ₂, v r ∉ (uniformPartition ε hε).endpoints)
    (he : (v u = k * ε ∧ v τ₂ = (k + 1 : ℤ) * ε) ∨ (v u = (k + 1 : ℤ) * ε ∧ v τ₂ = k * ε)) :
    ∀ r ∈ Set.Ioo u τ₂, v r - k * ε ∈ Set.Ioo 0 ε := by
  have hstep : ((k + 1 : ℤ) : ℝ) * ε = k * ε + ε := by push_cast; ring
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u', v', hu', huv', hv', hwu', hwv', hmid⟩ := exists_upcrossing_of_le_of_ge
      (by fun_prop : Continuous fun r ↦ v r - k * ε) hlt hε (by linarith) (by linarith)
    have hequ : u' = u := eq_of_le_of_not_lt' hu' fun h ↦
      havoid u' ⟨h, huv'.trans_le hv'⟩ ⟨k, by rw [uniformPartition_pts]; linarith⟩
    have heqv : v' = τ₂ := eq_of_le_of_not_lt hv' fun h ↦
      havoid v' ⟨hu'.trans_lt huv', h⟩ ⟨k + 1, by rw [uniformPartition_pts]; push_cast; linarith⟩
    simpa [hequ, heqv] using hmid
  · obtain ⟨u', v', hu', huv', hv', hwu', hwv', hmid⟩ := exists_upcrossing_of_le_of_ge
      (by fun_prop : Continuous fun r ↦ ε - (v r - k * ε)) hlt hε (by linarith) (by linarith)
    have hequ : u' = u := eq_of_le_of_not_lt' hu' fun h ↦
      havoid u' ⟨h, huv'.trans_le hv'⟩ ⟨k + 1, by rw [uniformPartition_pts]; push_cast; linarith⟩
    have heqv : v' = τ₂ := eq_of_le_of_not_lt hv' fun h ↦
      havoid v' ⟨hu'.trans_lt huv', h⟩ ⟨k, by rw [uniformPartition_pts]; linarith⟩
    intro r hr; have := hmid r (by simpa [hequ, heqv] using hr)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩

private lemma lebesgueTime_succ_le_of_mem {P : SpacePartition} {v : ℝ → ℝ} {m : ℕ} {τ₁ r : ℝ}
    (h₁ : lebesgueTime P v m = (τ₁ : ℝ)) (hlt : τ₁ < r) (hP : v r ∈ P.endpoints)
    (hne : v r ≠ v τ₁) : lebesgueTime P v (m + 1) ≤ (r : WithTop ℝ) := by
  classical
  rw [lebesgueTime_succ_coe P v h₁, lebesgueNextTime_coe,
    ite_eq_left_iff.mpr fun h ↦ (h ⟨r, hlt, hP, hne⟩).elim]
  have hbdd : BddBelow {t : ℝ | τ₁ < t ∧ v t ∈ P.endpoints ∧ v t ≠ v τ₁} := ⟨τ₁, fun _ h ↦ h.1.le⟩
  exact WithTop.coe_le_coe.mpr (csInf_le hbdd ⟨hlt, hP, hne⟩)

/-- Exact decomposition of uniform `ε`-level crossings into shifted upcrossings and downcrossings
for any continuous path `w` and `ε > 0`. -/
theorem levelCrossings_eq_tsum_upcrossings_add_downcrossings {w : ℝ → ℝ} (hw : Continuous w)
    {s t ε : ℝ} (hε : 0 < ε) :
    levelCrossings s t ε w =
      ∑' k : ℤ, (upcrossings s t ε (fun r ↦ w r - k * ε) +
        downcrossings s t ε (fun r ↦ w r - k * ε)) := by
  classical
  by_cases hst : t ≤ s
  · simp [levelCrossings_of_le hst, upcrossings_of_le hst, downcrossings_of_le hst]
  push Not at hst; rw [levelCrossings_shift]
  have hsh : ∀ k : ℤ, upcrossings s t ε (fun r ↦ w r - k * ε) +
      downcrossings s t ε (fun r ↦ w r - k * ε) =
      upcrossings 0 (t - s) ε (fun r ↦ w (s + r) - k * ε) +
      downcrossings 0 (t - s) ε (fun r ↦ w (s + r) - k * ε) := fun k ↦ by
    rw [upcrossings_shift s t, downcrossings_def, upcrossings_shift s t, downcrossings_def]
  simp_rw [hsh]
  set v : ℝ → ℝ := fun r ↦ w (s + r); have hv : Continuous v := by fun_prop
  set T : ℝ := t - s; have hT : 0 < T := sub_pos.mpr hst; set P := uniformPartition ε hε
  set Nset : Set ℕ :=
    {n : ℕ | (2 ≤ n ∨ (n = 1 ∧ v 0 ∈ P.endpoints)) ∧ lebesgueTime P v n ≤ (T : WithTop ℝ)}
  have hK_eq : levelCrossings 0 T ε v = Nset.ncard := by
    simp only [levelCrossings_def, hT, hε, and_self, ↓reduceDIte, zero_add, sub_zero]
    set S2 : Set ℕ := {n : ℕ | 2 ≤ n ∧ lebesgueTime P v n ≤ (T : WithTop ℝ)}
    have hS2fin : S2.Finite := (finite_lebesgueTime_le_of_continuous P hv T).subset fun _ h ↦ h.2
    by_cases h1 : v 0 ∈ P.endpoints ∧ lebesgueTime P v 1 ≤ (T : WithTop ℝ)
    · have hN : Nset = insert 1 S2 := by
        ext n; simp only [Nset, S2, Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · rintro ⟨h2 | ⟨rfl, _⟩, hle⟩
          · exact Or.inr ⟨h2, hle⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨h2, hle⟩)
          · exact ⟨Or.inr ⟨rfl, h1.1⟩, h1.2⟩
          · exact ⟨Or.inl h2, hle⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim), hN,
        Set.ncard_insert_of_notMem (by simp [S2] : (1 : ℕ) ∉ S2) hS2fin]
    · have hN : Nset = S2 := by
        ext n; simp only [Nset, S2, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h2 | ⟨rfl, hv0⟩, hle⟩
          · exact ⟨h2, hle⟩
          · exact (h1 ⟨hv0, hle⟩).elim
        · rintro ⟨h2, hle⟩; exact ⟨Or.inl h2, hle⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), add_zero, hN]
  let cellSet : ℤ → Set (ℝ × ℝ) := fun k ↦
    upcrossingSet 0 T ε (fun r ↦ v r - k * ε) ∪ upcrossingSet 0 T ε (fun r ↦ ε - (v r - k * ε))
  set Cset : Set (ℝ × ℝ) := ⋃ k : ℤ, cellSet k
  have hno_mid : ∀ (k : ℤ) (u r₂ : ℝ), (∀ r ∈ Set.Ioo u r₂, v r - k * ε ∈ Set.Ioo 0 ε) →
      ∀ r ∈ Set.Ioo u r₂, v r ∉ P.endpoints := fun k u r₂ hmid r hr ⟨m, hm⟩ ↦ by
    have hm' := hmid r hr; rw [uniformPartition_pts] at hm
    have h1 : (k : ℝ) * ε < (m : ℝ) * ε := by linarith [hm'.1]
    have h2 : (m : ℝ) * ε < ((k + 1 : ℤ) : ℝ) * ε := by push_cast; linarith [hm'.2]
    have := Int.cast_lt.mp (lt_of_mul_lt_mul_right h1 hε.le)
    have := Int.cast_lt.mp (lt_of_mul_lt_mul_right h2 hε.le); omega
  have hc_props : ∀ p ∈ Cset, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ T ∧ v p.1 ∈ P.endpoints ∧
      v p.2 ∈ P.endpoints ∧ v p.2 ≠ v p.1 ∧ ∀ r ∈ Set.Ioo p.1 p.2, v r ∉ P.endpoints := by
    rintro ⟨u, r₂⟩ hp; rcases Set.mem_iUnion.mp hp with ⟨k, hup | hdn⟩
    · exact ⟨hup.1, hup.2.1, hup.2.2.1, ⟨k, by rw [uniformPartition_pts]; linarith [hup.2.2.2.1]⟩,
        ⟨k + 1, by rw [uniformPartition_pts]; push_cast; linarith [hup.2.2.2.2.1]⟩,
        by linarith [hup.2.2.2.1, hup.2.2.2.2.1], hno_mid k u r₂ hup.2.2.2.2.2⟩
    · rw [mem_upcrossingSet_sub_iff] at hdn
      exact ⟨hdn.1, hdn.2.1, hdn.2.2.1,
        ⟨k + 1, by rw [uniformPartition_pts]; push_cast; linarith [hdn.2.2.2.1]⟩,
        ⟨k, by rw [uniformPartition_pts]; linarith [hdn.2.2.2.2.1]⟩,
        by linarith [hdn.2.2.2.1, hdn.2.2.2.2.1], hno_mid k u r₂ hdn.2.2.2.2.2⟩
  have himg_eq : Prod.snd '' Cset = (fun n ↦ (lebesgueTime P v n).untopD 0) '' Nset := by
    ext r₂; constructor
    · rintro ⟨⟨u, r₂'⟩, hp, rfl⟩
      obtain ⟨hu0, hur₂, hr₂T, hvuP, hvr₂P, hne_v, hno_end⟩ := hc_props _ hp
      have hMu_fin := finite_lebesgueTime_le_of_continuous P hv u
      set m : ℕ := hMu_fin.toFinset.max'
        (hMu_fin.toFinset_nonempty.mpr ⟨0, WithTop.coe_le_coe.mpr hu0⟩)
      have hm_le : lebesgueTime P v m ≤ (u : WithTop ℝ) :=
        hMu_fin.mem_toFinset.mp (Finset.max'_mem _ _)
      have hm_max : ∀ j, lebesgueTime P v j ≤ (u : WithTop ℝ) → j ≤ m := fun j hj ↦
        Finset.le_max' _ _ (hMu_fin.mem_toFinset.mpr hj)
      obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hm_le)
      have hτ₁u : τ₁ ≤ u := WithTop.coe_le_coe.mp (h₁.symm ▸ hm_le)
      have hvm : v τ₁ = v u := by_contra fun hne ↦ by
        have := hm_max (m + 1) (lebesgueTime_succ_le_of_mem h₁.symm
          (lt_of_le_of_ne hτ₁u fun e ↦ hne (congrArg v e)) hvuP (Ne.symm hne)); omega
      have hsucc_eq : lebesgueTime P v (m + 1) = (r₂' : WithTop ℝ) := by
        have hle := lebesgueTime_succ_le_of_mem h₁.symm (hτ₁u.trans_lt hur₂) hvr₂P (hvm ▸ hne_v)
        obtain ⟨τ₂, h₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
        rw [← h₂]; congr 1
        refine le_antisymm (WithTop.coe_le_coe.mp (h₂ ▸ hle)) (by_contra fun h ↦ ?_)
        by_cases hru : τ₂ ≤ u
        · have := hm_max (m + 1) (h₂ ▸ WithTop.coe_le_coe.mpr hru); omega
        · exact hno_end τ₂ ⟨not_le.mp hru, not_le.mp h⟩
            (lebesgueTime_mem_endpoints hv (by omega) h₂.symm)
      refine ⟨m + 1, ⟨?_, hsucc_eq ▸ WithTop.coe_le_coe.mpr hr₂T⟩, by simp [hsucc_eq]⟩
      by_cases hm0 : m = 0
      · exact Or.inr ⟨by omega,
          WithTop.coe_injective ((hm0 ▸ h₁).trans (lebesgueTime_zero P v)) ▸ hvm ▸ hvuP⟩
      · exact Or.inl (by omega)
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rcases hn.1 with h | ⟨rfl, _⟩ <;> omega⟩
      obtain ⟨τ₂, h₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn.2)
      obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp
        (lebesgueTime_ne_top_of_le P v (Nat.le_succ m) (by simp [← h₂]))
      obtain ⟨k, hk⟩ : v τ₁ ∈ P.endpoints := by
        rcases hn.1 with h2 | ⟨hm0, hv0⟩
        · exact lebesgueTime_mem_endpoints hv (by omega) h₁.symm
        · have hm' : m = 0 := by omega
          subst hm'; simpa [WithTop.coe_injective (h₁.trans (lebesgueTime_zero P v))] using hv0
      obtain ⟨hlt, _, hne, havoid⟩ := lebesgueTime_step_spec hv h₁.symm h₂.symm
      set Su : Set ℝ := {r ∈ Set.Icc τ₁ τ₂ | v r = v τ₁}
      have hSu_bdd : BddAbove Su := ⟨τ₂, fun _ hr ↦ hr.1.2⟩; set u : ℝ := sSup Su
      have hu : u ∈ Su := (isClosed_Icc.inter (isClosed_singleton.preimage hv)).csSup_mem
        ⟨τ₁, ⟨le_rfl, hlt.le⟩, rfl⟩ hSu_bdd
      have hu_lt : u < τ₂ := lt_of_le_of_ne hu.1.2 fun e ↦ hne (e ▸ hu.2)
      have hno_end : ∀ r ∈ Set.Ioo u τ₂, v r ∉ P.endpoints := fun r hr hwr ↦ by
        by_cases hveq : v r = v τ₁
        · exact (le_csSup hSu_bdd ⟨⟨hu.1.1.trans hr.1.le, hr.2.le⟩, hveq⟩).not_gt hr.1
        · exact havoid r ⟨hu.1.1.trans_lt hr.1, hr.2⟩ ⟨hwr, hveq⟩
      have hu0 : 0 ≤ u := (WithTop.coe_le_coe.mp (h₁.symm ▸ lebesgueTime_nonneg P v m)).trans hu.1.1
      have hτ₂T : τ₂ ≤ T := WithTop.coe_le_coe.mp (h₂.symm ▸ hn.2)
      dsimp only; rw [← h₂, WithTop.untopD_coe]
      rcases lebesgueTime_adj_pts hv h₁.symm h₂.symm hk.symm with hup | hdn
      · have hvu : v u = (k : ℝ) * ε := by rw [hu.2, ← hk, uniformPartition_pts]; ring
        have hvτ₂ : v τ₂ = ((k + 1 : ℤ) : ℝ) * ε := by rw [hup, uniformPartition_pts]; ring
        exact ⟨(u, τ₂), Set.mem_iUnion.mpr ⟨k, Or.inl ⟨hu0, hu_lt, hτ₂T, by linarith,
          by push_cast at hvτ₂; linarith,
          image_Ioo_subset_of_avoid_uniform hv hε hu_lt k hno_end (Or.inl ⟨hvu, hvτ₂⟩)⟩⟩, rfl⟩
      · have hvu : v u = (((k - 1) + 1 : ℤ) : ℝ) * ε := by
          rw [sub_add_cancel, hu.2, ← hk, uniformPartition_pts]; ring
        have hvτ₂ : v τ₂ = ((k - 1 : ℤ) : ℝ) * ε := by rw [hdn, uniformPartition_pts]; ring
        exact ⟨(u, τ₂), Set.mem_iUnion.mpr ⟨k - 1, Or.inr ((mem_upcrossingSet_sub_iff).mpr
          ⟨hu0, hu_lt, hτ₂T, by push_cast at hvu ⊢; linarith, by linarith,
            image_Ioo_subset_of_avoid_uniform hv hε hu_lt (k - 1) hno_end
              (Or.inr ⟨hvu, hvτ₂⟩)⟩)⟩, rfl⟩
  have hinjC : Set.InjOn Prod.snd Cset := by
    rintro ⟨u₁, r₁⟩ hp ⟨u₂, r₂⟩ hq hreq; dsimp only at hreq; subst hreq
    obtain ⟨_, h1lt, _, h1uP, _, _, h1no⟩ := hc_props _ hp
    obtain ⟨_, h2lt, _, h2uP, _, _, h2no⟩ := hc_props _ hq
    have hu : u₁ = u₂ := by_contra fun hne ↦
      (lt_or_gt_of_ne hne).elim (fun h ↦ h1no u₂ ⟨h, h2lt⟩ h2uP) (fun h ↦ h2no u₁ ⟨h, h1lt⟩ h1uP)
    subst hu; rfl
  have hinjN : Set.InjOn (fun n ↦ (lebesgueTime P v n).untopD 0) Nset := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    obtain ⟨τ₁, hτ₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn₁.2)
    obtain ⟨τ₂, hτ₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hn₂.2)
    dsimp only at heq; rw [← hτ₁, ← hτ₂, WithTop.untopD_coe, WithTop.untopD_coe] at heq
    by_contra hne_n
    rcases lt_or_gt_of_ne hne_n with hlt | hgt
    · have hlt' := lebesgueTime_strictMono_of_ne_top (P := P) hv hlt (by simp [← hτ₂])
      rw [← hτ₁, ← hτ₂, heq] at hlt'; exact lt_irrefl _ hlt'
    · have hlt' := lebesgueTime_strictMono_of_ne_top (P := P) hv hgt (by simp [← hτ₁])
      rw [← hτ₁, ← hτ₂, heq] at hlt'; exact lt_irrefl _ hlt'
  have hncard_eq : Nset.ncard = Cset.ncard := by
    rw [← hinjN.ncard_image, ← himg_eq, hinjC.ncard_image]
  have hsupp := finite_support_upcrossings_add_downcrossings hv hε (s := 0) (t := T)
  have hcell_fin : ∀ k : ℤ, (cellSet k).Finite := fun k ↦
    (upcrossingSet_finite (by fun_prop)).union (upcrossingSet_finite (by fun_prop))
  have hC_eq : Cset = (hsupp.toFinset.biUnion fun k ↦ (hcell_fin k).toFinset : Finset (ℝ × ℝ)) := by
    ext p; simp only [Cset, Set.mem_iUnion, Finset.mem_coe, Finset.mem_biUnion,
      Set.Finite.mem_toFinset]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_, hk⟩, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
    change upcrossings 0 T ε (fun r ↦ v r - k * ε) + downcrossings 0 T ε (fun r ↦ v r - k * ε) ≠ 0
    rcases hk with hp | hp
    · have : 0 < upcrossings 0 T ε (fun r ↦ v r - k * ε) :=
        (Set.ncard_pos (upcrossingSet_finite (by fun_prop))).mpr ⟨p, hp⟩; omega
    · have : 0 < downcrossings 0 T ε (fun r ↦ v r - k * ε) :=
        (Set.ncard_pos (upcrossingSet_finite (by fun_prop))).mpr ⟨p, hp⟩; omega
  have hdisj : (hsupp.toFinset : Set ℤ).PairwiseDisjoint fun k ↦ (hcell_fin k).toFinset :=
    fun k₁ _ k₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦
      hne <| Int.cast_injective <| mul_right_cancel₀ hε.ne' <| by
        have hmin : ∀ k, p ∈ cellSet k → min (v p.1) (v p.2) = k * ε := fun k hk ↦ by
          rcases hk with hup | hdn
          · rw [sub_eq_zero.mp hup.2.2.2.1, show v p.2 = k * ε + ε by linarith [hup.2.2.2.2.1],
              min_eq_left (by linarith)]
          · rw [mem_upcrossingSet_sub_iff] at hdn
            rw [show v p.1 = k * ε + ε by linarith [hdn.2.2.2.1], sub_eq_zero.mp hdn.2.2.2.2.1,
              min_eq_right (by linarith)]
        rw [← hmin k₁ ((hcell_fin k₁).mem_toFinset.mp h1),
          hmin k₂ ((hcell_fin k₂).mem_toFinset.mp h2)]
  rw [hK_eq, hncard_eq, hC_eq, Set.ncard_coe_finset, Finset.card_biUnion hdisj,
    tsum_eq_sum (s := hsupp.toFinset) fun k hk ↦ by_contra fun h ↦ hk (hsupp.mem_toFinset.mpr h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Set.ncard_eq_toFinset_card _ (hcell_fin k)]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr fun p h1 h2 ↦ ?_)
    (upcrossingSet_finite (by fun_prop)) (upcrossingSet_finite (by fun_prop))
  rw [mem_upcrossingSet_sub_iff] at h2; linarith [h1.2.2.2.1, h2.2.2.2.1]

/-- Pathwise scaling of `levelCrossings`. -/
theorem levelCrossings_scaling {w : ℝ → ℝ} (hw : Continuous w) {s t ε lam c : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) (hc : 0 < c) :
    levelCrossings s t ε w =
      levelCrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c)) := by
  rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε,
    levelCrossings_eq_tsum_upcrossings_add_downcrossings (by fun_prop) (mul_pos hlam hε)]
  refine tsum_congr fun k ↦ ?_
  have hU : upcrossings s t ε (fun r ↦ w r - k * ε) =
      upcrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c) - k * (lam * ε)) := by
    rw [upcrossings_scaling hlam hc]; congr 1; ext r; ring
  have hD : downcrossings s t ε (fun r ↦ w r - k * ε) =
      downcrossings (c * s) (c * t) (lam * ε) (fun r ↦ lam * w (r / c) - k * (lam * ε)) := by
    rw [downcrossings_def, downcrossings_def, upcrossings_scaling hlam hc]; congr 1; ext r; ring
  rw [hU, hD]

private lemma summable_upcrossings_add_downcrossings {w : ℝ → ℝ} (hw : Continuous w)
    {s t ε : ℝ} (hε : 0 < ε) :
    Summable (fun k : ℤ ↦ upcrossings s t ε (fun r ↦ w r - k * ε) +
      downcrossings s t ε (fun r ↦ w r - k * ε)) :=
  summable_of_ne_finset_zero (s := (finite_support_upcrossings_add_downcrossings hw hε).toFinset)
    fun _ hk ↦ by_contra fun h ↦ hk (Set.Finite.mem_toFinset _ |>.mpr h)

theorem upcrossings_le_levelCrossings {w : ℝ → ℝ} (hw : Continuous w) {s t ε : ℝ} (hε : 0 < ε) :
    upcrossings s t ε w ≤ levelCrossings s t ε w := by
  rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
  simpa using (Nat.le_add_right _ _).trans
    ((summable_upcrossings_add_downcrossings hw hε).le_tsum (0 : ℤ) fun _ _ ↦ Nat.zero_le _)

theorem downcrossings_le_levelCrossings {w : ℝ → ℝ} (hw : Continuous w) {s t ε : ℝ} (hε : 0 < ε) :
    downcrossings s t ε w ≤ levelCrossings s t ε w := by
  rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
  simpa using (Nat.le_add_left _ _).trans
    ((summable_upcrossings_add_downcrossings hw hε).le_tsum (0 : ℤ) fun _ _ ↦ Nat.zero_le _)

private lemma levelCrossings_split_finset {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hε : 0 < ε) : ∃ F : Finset ℤ,
      levelCrossings r s ε w = ∑ k ∈ F, (upcrossings r s ε (fun x ↦ w x - k * ε) +
        downcrossings r s ε (fun x ↦ w x - k * ε)) ∧
      levelCrossings s t ε w = ∑ k ∈ F, (upcrossings s t ε (fun x ↦ w x - k * ε) +
        downcrossings s t ε (fun x ↦ w x - k * ε)) ∧
      levelCrossings r t ε w = ∑ k ∈ F, (upcrossings r t ε (fun x ↦ w x - k * ε) +
        downcrossings r t ε (fun x ↦ w x - k * ε)) := by
  have h1 := finite_support_upcrossings_add_downcrossings hw hε (s := r) (t := s)
  have h2 := finite_support_upcrossings_add_downcrossings hw hε (s := s) (t := t)
  have h3 := finite_support_upcrossings_add_downcrossings hw hε (s := r) (t := t)
  refine ⟨h1.toFinset ∪ h2.toFinset ∪ h3.toFinset, ?_, ?_, ?_⟩
  · rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
    exact tsum_eq_sum fun _ hk ↦ by_contra fun h ↦
      hk (Finset.mem_union_left _ (Finset.mem_union_left _ (h1.mem_toFinset.mpr h)))
  · rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
    exact tsum_eq_sum fun _ hk ↦ by_contra fun h ↦
      hk (Finset.mem_union_left _ (Finset.mem_union_right _ (h2.mem_toFinset.mpr h)))
  · rw [levelCrossings_eq_tsum_upcrossings_add_downcrossings hw hε]
    exact tsum_eq_sum fun _ hk ↦ by_contra fun h ↦
      hk (Finset.mem_union_right _ (h3.mem_toFinset.mpr h))

/-- Superadditivity of `levelCrossings`. -/
theorem levelCrossings_add_le {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    levelCrossings r s ε w + levelCrossings s t ε w ≤ levelCrossings r t ε w := by
  by_cases hε : ε ≤ 0; · simp [levelCrossings_of_eps_nonpos hε]
  push Not at hε
  obtain ⟨F, h1, h2, h3⟩ := levelCrossings_split_finset hw hε (r := r) (s := s) (t := t)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have := upcrossings_add_le (by fun_prop : Continuous fun x ↦ w x - k * ε) hrs hst (ε := ε)
  have := upcrossings_add_le (by fun_prop : Continuous fun x ↦ ε - (w x - k * ε)) hrs hst (ε := ε)
  simp only [downcrossings_def]; omega

/-- Almost-subadditivity of `levelCrossings`. -/
theorem levelCrossings_le_add_one {w : ℝ → ℝ} (hw : Continuous w) {r s t ε : ℝ}
    (hrs : r ≤ s) (hst : s ≤ t) :
    levelCrossings r t ε w ≤ levelCrossings r s ε w + levelCrossings s t ε w + 1 := by
  classical
  by_cases hε : ε ≤ 0; · simp [levelCrossings_of_eps_nonpos hε]
  push Not at hε
  obtain ⟨F, h1, h2, h3⟩ := levelCrossings_split_finset hw hε (r := r) (s := s) (t := t)
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  have hper_k : ∀ k : ℤ,
      upcrossings r t ε (fun x ↦ w x - k * ε) + downcrossings r t ε (fun x ↦ w x - k * ε) ≤
        ((upcrossings r s ε (fun x ↦ w x - k * ε) + downcrossings r s ε (fun x ↦ w x - k * ε)) +
        (upcrossings s t ε (fun x ↦ w x - k * ε) + downcrossings s t ε (fun x ↦ w x - k * ε))) +
        if w s - k * ε ∈ Set.Ioo 0 ε then 1 else 0 := fun k ↦ by
    set v : ℝ → ℝ := fun x ↦ w x - k * ε; have hv : Continuous v := by fun_prop
    obtain ⟨hUeq, hUle⟩ := upcrossings_split_exact hv hrs hst (ε := ε)
    obtain ⟨hDeq, hDle⟩ := upcrossings_split_exact (by fun_prop : Continuous fun x ↦ ε - v x)
      hrs hst (ε := ε)
    have hDle' : ({p ∈ upcrossingSet r t ε (fun x ↦ ε - v x) | p.1 < s ∧ s < p.2}).ncard ≤
        if v s ∈ Set.Ioo 0 ε then 1 else 0 := hDle.trans <| le_of_eq <| by
      have hiff : (ε - v s ∈ Set.Ioo 0 ε) ↔ (v s ∈ Set.Ioo 0 ε) :=
        ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
      by_cases h : v s ∈ Set.Ioo 0 ε <;> simp [h, hiff.mpr, hiff.not.mpr]
    have hnot_both : ({p ∈ upcrossingSet r t ε v | p.1 < s ∧ s < p.2}).ncard = 0 ∨
        ({p ∈ upcrossingSet r t ε (fun x ↦ ε - v x) | p.1 < s ∧ s < p.2}).ncard = 0 := by
      by_contra h; push Not at h
      obtain ⟨p, hp, hp1, hp2⟩ := Set.nonempty_of_ncard_ne_zero h.1
      obtain ⟨q, hq, hq1, hq2⟩ := Set.nonempty_of_ncard_ne_zero h.2
      rw [mem_upcrossingSet_sub_iff] at hq
      have hne : p ≠ q := fun e ↦ by
        linarith [hp.2.2.2.1, hq.2.2.2.1, congrArg (fun x : ℝ × ℝ ↦ v x.1) e]
      rcases crossing_intervals_disjoint hp.2.1 hq.2.1
        ⟨Or.inl hp.2.2.2.1, Or.inr hp.2.2.2.2.1⟩ ⟨Or.inr hq.2.2.2.1, Or.inl hq.2.2.2.2.1⟩
        hp.2.2.2.2.2 hq.2.2.2.2.2 hne with hle | hle <;> linarith
    simp only [downcrossings_def]
    change upcrossings r t ε v + upcrossings r t ε (fun x ↦ ε - v x) ≤
      ((upcrossings r s ε v + upcrossings r s ε (fun x ↦ ε - v x)) +
      (upcrossings s t ε v + upcrossings s t ε (fun x ↦ ε - v x))) +
      if v s ∈ Set.Ioo 0 ε then 1 else 0
    rcases hnot_both with h0 | h0 <;> omega
  have hsum_le := (Finset.sum_le_sum fun k (_ : k ∈ F) ↦ hper_k k).trans_eq (Finset.sum_add_distrib)
  have hind_le : ∑ k ∈ F, (if w s - k * ε ∈ Set.Ioo 0 ε then (1 : ℕ) else 0) ≤ 1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    have h1 := (Finset.mem_filter.mp hk₁).2; have h2 := (Finset.mem_filter.mp hk₂).2
    have hlt1 : (k₁ : ℝ) * ε < ((k₂ + 1 : ℤ) : ℝ) * ε := by push_cast; linarith [h1.1, h2.2]
    have hlt2 : (k₂ : ℝ) * ε < ((k₁ + 1 : ℤ) : ℝ) * ε := by push_cast; linarith [h2.1, h1.2]
    have := Int.cast_lt.mp (lt_of_mul_lt_mul_right hlt1 hε.le)
    have := Int.cast_lt.mp (lt_of_mul_lt_mul_right hlt2 hε.le); omega
  exact hsum_le.trans (Nat.add_le_add_left hind_le _)

/-- If every increment of magnitude `ε` of `v` on `[s, t]` requires time at least `δ`, then
`K_{s, t}(ε, v) * δ ≤ t - s`. -/
theorem levelCrossings_mul_le_of_osc {v : ℝ → ℝ} (hv : Continuous v) {s t ε δ : ℝ}
    (hst : s < t) (hε : 0 < ε)
    (hosc : ∀ x ∈ Set.Icc s t, ∀ y ∈ Set.Icc s t, x < y → |v y - v x| = ε → δ ≤ y - x) :
    (levelCrossings s t ε v : ℝ) * δ ≤ t - s := by
  classical
  set P := uniformPartition ε hε
  set w' : ℝ → ℝ := fun r ↦ v (s + r); have hw' : Continuous w' := by fun_prop
  set K : ℕ := levelCrossings s t ε v
  by_cases hK0 : K = 0; · simp [hK0, sub_nonneg.mpr hst.le]
  set S2 : Set ℕ := {n : ℕ | 2 ≤ n ∧ lebesgueTime P w' n ≤ ((t - s : ℝ) : WithTop ℝ)}
  have hK_eq : K = S2.ncard +
      if v s ∈ P.endpoints ∧ lebesgueTime P w' 1 ≤ ((t - s : ℝ) : WithTop ℝ) then 1 else 0 := by
    simp only [K, levelCrossings_def, hst, hε, and_self, ↓reduceDIte, P, w', S2]
  have hT1 : lebesgueTime P w' 1 ≤ ((t - s : ℝ) : WithTop ℝ) := by_contra fun hnot ↦ by
    have hS2e : S2 = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦
      hnot ((lebesgueTime_mono P w' (by have := hn.1; omega)).trans hn.2)
    rw [hS2e, Set.ncard_empty, zero_add,
      ite_eq_right_iff.mpr fun h ↦ (hnot h.2).elim] at hK_eq
    exact hK0 hK_eq
  set k₀ : ℕ := if v s ∈ P.endpoints then 0 else 1
  have hK_le : lebesgueTime P w' (K + k₀) ≤ ((t - s : ℝ) : WithTop ℝ) := by_contra fun hnot ↦ by
    have hsub : S2 ⊆ Set.Ico 2 (K + k₀) := fun n hn ↦ ⟨hn.1, by_contra fun hge ↦
      hnot ((lebesgueTime_mono P w' (not_lt.mp hge)).trans hn.2)⟩
    have hcard : S2.ncard ≤ K + k₀ - 2 := (Set.ncard_le_ncard hsub (Set.finite_Ico 2 _)).trans_eq
      (by rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico])
    by_cases hw0 : v s ∈ P.endpoints
    · by_cases hK1 : K = 1
      · exact hnot (by simpa [k₀, hw0, hK1] using hT1)
      · simp only [k₀, hw0, hT1, and_self, ↓reduceIte, add_zero] at hK_eq hcard; omega
    · simp only [k₀, hw0, false_and, ↓reduceIte, add_zero] at hK_eq hcard; omega
  have hind : ∀ j : ℕ, j ≤ K → ∀ τ : ℝ, lebesgueTime P w' (k₀ + j) = (τ : ℝ) → (j : ℝ) * δ ≤ τ := by
    intro j; induction j with
    | zero => intro _ _ hτ; simpa using WithTop.coe_le_coe.mp (hτ ▸ lebesgueTime_nonneg P w' k₀)
    | succ j ih =>
      intro hjm τ₂ h₂
      have hle2 : lebesgueTime P w' (k₀ + j + 1) ≤ ((t - s : ℝ) : WithTop ℝ) :=
        (lebesgueTime_mono P w' (by omega)).trans hK_le
      obtain ⟨τ₁, h₁⟩ := WithTop.ne_top_iff_exists.mp
        (lebesgueTime_ne_top_of_le P w' (Nat.le_succ (k₀ + j))
          (ne_top_of_le_ne_top WithTop.coe_ne_top hle2))
      have hprev := ih (by omega) τ₁ h₁.symm
      have hmem : w' τ₁ ∈ P.endpoints := by
        by_cases hkj : k₀ + j = 0
        · have hw0 : v s ∈ P.endpoints := by_contra fun h ↦ by simp [k₀, h] at hkj
          have hτ0 : τ₁ = 0 := WithTop.coe_injective ((hkj ▸ h₁).trans (lebesgueTime_zero P w'))
          simpa [w', hτ0] using hw0
        · exact lebesgueTime_mem_endpoints hw' (by omega) h₁.symm
      have h₂' : lebesgueTime P w' (k₀ + j + 1) = (τ₂ : ℝ) := by rwa [← Nat.add_assoc] at h₂
      have habs := lebesgueTime_uniformPartition_step_abs_eq hw' hε h₁.symm h₂' hmem
      have hlt := (lebesgueTime_step_spec hw' h₁.symm h₂').1
      have hτ₁0 : 0 ≤ τ₁ := WithTop.coe_le_coe.mp (h₁ ▸ lebesgueTime_nonneg P w' (k₀ + j))
      have hτ₂T : τ₂ ≤ t - s := WithTop.coe_le_coe.mp (h₂' ▸ hle2)
      have hgap : δ ≤ τ₂ - τ₁ := by
        simpa [add_sub_add_left_eq_sub] using hosc (s + τ₁) ⟨by linarith, by linarith⟩
          (s + τ₂) ⟨by linarith, by linarith⟩ (by linarith) habs
      push_cast; linarith
  obtain ⟨τ, hτ⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hK_le)
  exact (hind K le_rfl τ (Nat.add_comm K k₀ ▸ hτ.symm)).trans (WithTop.coe_le_coe.mp (hτ ▸ hK_le))

/-- Hölder bound on uniform level crossings. -/
theorem levelCrossings_le_of_holder {w : ℝ → ℝ} (hw : Continuous w) {s t ε M α : ℝ}
    (hst : s ≤ t) (hε : 0 < ε) (hM : 0 ≤ M) (hα : 0 < α)
    (hhold : ∀ x ∈ Set.Icc s t, ∀ y ∈ Set.Icc s t, |w y - w x| ≤ M * |y - x| ^ α) (ρ : ℝ) :
    (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) ≤
      (t - s) * ε ^ (-(1 / α)) * (1 + M) ^ (1 / α) := by
  rcases eq_or_lt_of_le hst with rfl | hst_lt; · simp [levelCrossings_of_le le_rfl]
  set δ : ℝ := ε ^ (1 / α) * (1 + M) ^ (-(1 / α))
  have hδ : 0 < δ := mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos (by linarith) _)
  have hMδα : M * δ ^ α < ε := by
    have hδα : δ ^ α = ε * (1 + M)⁻¹ := by
      dsimp [δ]; rw [Real.mul_rpow (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (by linarith) _),
        ← Real.rpow_mul hε.le, ← Real.rpow_mul (by linarith), one_div_mul_cancel hα.ne',
        neg_mul, one_div_mul_cancel hα.ne', Real.rpow_one, Real.rpow_neg_one]
    have hlt1 : M * (1 + M)⁻¹ < 1 := (mul_inv_lt_iff₀ (by linarith)).mpr (by linarith)
    rw [hδα, ← mul_assoc, mul_comm M ε, mul_assoc]; linarith [mul_lt_mul_of_pos_left hlt1 hε]
  have hKδ := levelCrossings_mul_le_of_osc (by fun_prop : Continuous fun r ↦ w r + ρ) hst_lt hε
    (δ := δ) fun x hx y hy hxy habs ↦ by_contra fun hlt ↦ by
      have hb := hhold x hx y hy; rw [abs_of_pos (sub_pos.mpr hxy)] at hb
      have hpow := Real.rpow_le_rpow (sub_nonneg.mpr hxy.le) (not_le.mp hlt).le hα.le
      rw [add_sub_add_right_eq_sub] at habs
      linarith [hb.trans (mul_le_mul_of_nonneg_left hpow hM)]
  have hinv : δ⁻¹ = ε ^ (-(1 / α)) * (1 + M) ^ (1 / α) := by
    dsimp [δ]; rw [mul_inv, ← Real.rpow_neg hε.le, ← Real.rpow_neg (by linarith), neg_neg]
  calc (levelCrossings s t ε (fun r ↦ w r + ρ) : ℝ) ≤ (t - s) / δ := (le_div_iff₀ hδ).mpr hKδ
    _ = (t - s) * ε ^ (-(1 / α)) * (1 + M) ^ (1 / α) := by rw [div_eq_mul_inv, hinv, mul_assoc]

end LevelCrossings

end ProbabilityTheory

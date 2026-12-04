module

public import PaperLib.Probability.Combinatorics.MoserTardos.TableCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The Moser–Tardos Resampling Algorithm and LLL-Distribution Bounds

This module proves the main probabilistic bounds for the randomized Moser–Tardos resampling
algorithm (Moser–Tardos, 2010) and the LLL-distribution inequality for local probe events
(Haeupler–Saha–Srinivasan, 2011), by combining the resampling-table coupling of
`PaperLib.Probability.Combinatorics.MoserTardos.TableCoupling` with backward witness-layer
extraction and the witness-tree bounds of
`PaperLib.Probability.Combinatorics.MoserTardos.WitnessTree`, under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.MoserTardos.mtExpectedSteps_le`:
  expected number of resampling steps bounded by $\sum_{i \in I} \mu_i$.
- `ProbabilityTheory.MoserTardos.tendsto_mtNotHaltedProb_zero`:
  almost-sure termination of the Moser–Tardos algorithm under the asymmetric LLL condition.
- `ProbabilityTheory.MoserTardos.exists_forall_not_bad_of_mt`:
  existence of an assignment avoiding all bad events.
- `ProbabilityTheory.MoserTardos.mtOutputPMF_probe_le`:
  Haeupler–Saha–Srinivasan LLL-distribution upper bound for local probe events.
- `ProbabilityTheory.MoserTardos.exists_nontrivial_mt_execution`:
  non-degenerate witness inhabiting the asymmetric LLL condition and halting output mass.
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory.MoserTardos

universe u v w

/-! ### Section 1: Unified Backward Depth Assignment to `WitnessLayers` -/

section BackwardLayers

variable {V : Type u} {α : V → Type v} {I : Type w}

private theorem priorCount_eq_card_filter [DecidableEq V] (scope : I → Finset V) (log : List I)
    {m : ℕ} (hm : m ≤ log.length) (k : ℕ) (hk : k ≤ m) (v : V) :
    priorCount scope log k v =
      (Finset.univ.filter fun s : Fin m ↦
        s.1 < k ∧ v ∈ scope (log[s.1]'(lt_of_lt_of_le s.2 hm))).card := by
  induction k with
  | zero => simp [priorCount_def]
  | succ k ih =>
      have hk' : k < m := by omega
      have hkl : k < log.length := lt_of_lt_of_le hk' hm
      have htake : log.take (k + 1) = log.take k ++ [log[k]'hkl] :=
        List.take_succ_eq_append_getElem hkl
      have hleft : priorCount scope log (k + 1) v =
          priorCount scope log k v + if v ∈ scope (log[k]'hkl) then 1 else 0 := by
        simp only [priorCount_def, htake, List.countP_append, List.countP_cons, List.countP_nil]
        by_cases hv : v ∈ scope (log[k]'hkl) <;> simp [hv]
      rw [hleft, ih (le_of_lt hk')]
      let kFin : Fin m := ⟨k, hk'⟩
      by_cases hv : v ∈ scope (log[k]'hkl)
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hv).elim]
        have heq : (Finset.univ.filter fun s : Fin m ↦
              s.1 < k + 1 ∧ v ∈ scope (log[s.1]'(lt_of_lt_of_le s.2 hm))) =
            insert kFin (Finset.univ.filter fun s : Fin m ↦
              s.1 < k ∧ v ∈ scope (log[s.1]'(lt_of_lt_of_le s.2 hm))) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kFin]
          refine ⟨fun ⟨hlt, hvs⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hlt).elim
              (fun h1 ↦ Or.inr ⟨h1, hvs⟩) Or.inl, fun h ↦ ?_⟩
          rcases h with h2 | ⟨hlt, hvs⟩
          · exact ⟨by omega, h2 ▸ hv⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hvs⟩
        rw [heq, Finset.card_insert_of_notMem (by simp [kFin])]
      · rw [ite_eq_right_iff.mpr fun hp ↦ (hv hp).elim, add_zero]
        congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hlt, hvs⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hvs⟩,
          fun ⟨hlt, hvs⟩ ↦ ⟨(Nat.lt_succ_iff_lt_or_eq.mp hlt).elim id
            fun heq ↦ (hv (heq ▸ hvs)).elim, hvs⟩⟩

variable [DecidableEq V] [Fintype I] [DecidableEq I]

/-- General backward layer assignment indexed by distance `d = m - 1 - s` from the end of a
length-`m` event sequence `f : Fin m → I`, seeded at layer `0` by `seed : Fin m → Bool`. -/
private def layerRev (scope : I → Finset V) {m : ℕ} (f : Fin m → I) (seed : Fin m → Bool) :
    ℕ → Option ℕ
  | d =>
      if hd : d < m then
        let s : Fin m := ⟨m - 1 - d, by omega⟩
        let vals : Finset ℕ := (Finset.univ : Finset (Fin d)).biUnion fun d' ↦
          match layerRev scope f seed d'.1 with
          | none => ∅
          | some r => if f s ∈ inclNbr scope (f ⟨m - 1 - d'.1, by omega⟩) then {r} else ∅
        if hne : vals.Nonempty then some (vals.max' hne + 1)
        else if seed s then some 0
        else none
      else none
termination_by d => d
decreasing_by exact d'.2

private def layerOf (scope : I → Finset V) {m : ℕ} (f : Fin m → I) (seed : Fin m → Bool)
    (s : Fin m) : Option ℕ :=
  layerRev scope f seed (m - 1 - s.1)

private theorem layerRev_le (scope : I → Finset V) {m : ℕ} (f : Fin m → I) (seed : Fin m → Bool) :
    ∀ d r, layerRev scope f seed d = some r → r ≤ d ∧ d < m := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      intro r hr
      rw [layerRev] at hr
      by_cases hd : d < m
      · simp only [hd, ↓reduceDIte] at hr
        set vals : Finset ℕ := (Finset.univ : Finset (Fin d)).biUnion fun d' ↦
          match layerRev scope f seed d'.1 with
          | none => ∅
          | some r =>
              if f ⟨m - 1 - d, by omega⟩ ∈ inclNbr scope (f ⟨m - 1 - d'.1, by omega⟩)
              then {r} else ∅
        by_cases hne : vals.Nonempty
        · simp only [hne, ↓reduceDIte] at hr
          have hreq : vals.max' hne + 1 = r := Option.some.inj hr
          have hmem := Finset.max'_mem vals hne
          rw [Finset.mem_biUnion] at hmem
          rcases hmem with ⟨d', _, hd'⟩
          cases hopt : layerRev scope f seed d'.1 with
          | none => simp [hopt] at hd'
          | some r' =>
              simp only [hopt] at hd'
              split_ifs at hd' with hnbr
              · rw [Finset.mem_singleton] at hd'
                have hle := (ih d'.1 d'.2 r' hopt).1
                omega
              · simp at hd'
        · simp only [hne, ↓reduceDIte] at hr
          split_ifs at hr with hs
          cases hr; exact ⟨Nat.zero_le d, hd⟩
      · simp only [hd, ↓reduceDIte] at hr
        cases hr

private theorem layerOf_lt_m (scope : I → Finset V) {m : ℕ} (f : Fin m → I) (seed : Fin m → Bool)
    (s : Fin m) {r : ℕ} (h : layerOf scope f seed s = some r) : r < m := by
  have hle := layerRev_le scope f seed (m - 1 - s.1) r h
  omega

private theorem layerOf_zero_seed (scope : I → Finset V) {m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) (s : Fin m) (h : layerOf scope f seed s = some 0) :
    seed s = true := by
  rw [layerOf, layerRev] at h
  have hd : m - 1 - s.1 < m := by omega
  have hs_eq : (⟨m - 1 - (m - 1 - s.1), by omega⟩ : Fin m) = s := Fin.ext (by dsimp only; omega)
  simp only [hd, ↓reduceDIte] at h
  set vals : Finset ℕ := (Finset.univ : Finset (Fin (m - 1 - s.1))).biUnion fun d' ↦
    match layerRev scope f seed d'.1 with
    | none => ∅
    | some r =>
        if f ⟨m - 1 - (m - 1 - s.1), by omega⟩ ∈ inclNbr scope (f ⟨m - 1 - d'.1, by omega⟩)
        then {r} else ∅
  by_cases hne : vals.Nonempty
  · simp only [hne, ↓reduceDIte] at h; cases h
  · simp only [hne, ↓reduceDIte] at h
    split_ifs at h with hs
    exact hs_eq ▸ hs

private theorem layerOf_some_of_seed (scope : I → Finset V) {m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) (s : Fin m) (hs : seed s = true) :
    ∃ r, layerOf scope f seed s = some r := by
  rw [layerOf, layerRev]
  have hd : m - 1 - s.1 < m := by omega
  have hs_eq : (⟨m - 1 - (m - 1 - s.1), by omega⟩ : Fin m) = s := Fin.ext (by dsimp only; omega)
  simp only [hd, ↓reduceDIte]
  split_ifs with hne hs'
  · exact ⟨_, rfl⟩
  · exact ⟨0, rfl⟩
  · rw [hs_eq] at hs'; exact (hs' hs).elim

private theorem layerOf_lt_of_lt (scope : I → Finset V) {m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) {s₁ s₂ : Fin m} (hlt : s₁ < s₂) {r₂ : ℕ}
    (h₂ : layerOf scope f seed s₂ = some r₂) (hnbr : f s₁ ∈ inclNbr scope (f s₂)) :
    ∃ r₁, layerOf scope f seed s₁ = some r₁ ∧ r₂ < r₁ := by
  let d := m - 1 - s₁.1
  have hd : d < m := by omega
  let d' : Fin d := ⟨m - 1 - s₂.1, by omega⟩
  have hs1_eq : (⟨m - 1 - d, by omega⟩ : Fin m) = s₁ := Fin.ext (by dsimp only [d]; omega)
  have hs2_eq : (⟨m - 1 - d'.1, by omega⟩ : Fin m) = s₂ := Fin.ext (by dsimp only [d']; omega)
  set vals : Finset ℕ := (Finset.univ : Finset (Fin d)).biUnion fun d'' ↦
    match layerRev scope f seed d''.1 with
    | none => ∅
    | some r =>
        if f ⟨m - 1 - d, by omega⟩ ∈ inclNbr scope (f ⟨m - 1 - d''.1, by omega⟩)
        then {r} else ∅
  have hmem : r₂ ∈ vals := by
    rw [Finset.mem_biUnion]
    refine ⟨d', Finset.mem_univ _, ?_⟩
    have hopt : layerRev scope f seed d'.1 = some r₂ := h₂
    rw [hopt, hs1_eq, hs2_eq]
    dsimp only
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn hnbr).elim]
    exact Finset.mem_singleton_self r₂
  have hne : vals.Nonempty := ⟨r₂, hmem⟩
  refine ⟨vals.max' hne + 1, ?_, Nat.lt_succ_of_le (Finset.le_max' vals r₂ hmem)⟩
  change layerRev scope f seed d = some (vals.max' hne + 1)
  rw [layerRev]
  simp only [hd, ↓reduceDIte]
  split_ifs with h'
  · rfl
  · exact (h' hne).elim

private theorem layerOf_succ_exists_parent (scope : I → Finset V) {m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) {s : Fin m} {r : ℕ} (h : layerOf scope f seed s = some (r + 1)) :
    ∃ s' : Fin m, s < s' ∧ layerOf scope f seed s' = some r ∧
      f s ∈ inclNbr scope (f s') := by
  let d := m - 1 - s.1
  have hd : d < m := by omega
  change layerRev scope f seed d = some (r + 1) at h
  rw [layerRev] at h
  simp only [hd, ↓reduceDIte] at h
  set vals : Finset ℕ := (Finset.univ : Finset (Fin d)).biUnion fun d' ↦
    match layerRev scope f seed d'.1 with
    | none => ∅
    | some r =>
        if f ⟨m - 1 - d, by omega⟩ ∈ inclNbr scope (f ⟨m - 1 - d'.1, by omega⟩)
        then {r} else ∅
  by_cases hne : vals.Nonempty
  · simp only [hne, ↓reduceDIte] at h
    have hmax : vals.max' hne = r := Nat.succ.inj (Option.some.inj h)
    have hmem := Finset.max'_mem vals hne
    rw [hmax, Finset.mem_biUnion] at hmem
    rcases hmem with ⟨d', _, hd'⟩
    cases hopt : layerRev scope f seed d'.1 with
    | none => simp [hopt] at hd'
    | some r' =>
        simp only [hopt] at hd'
        split_ifs at hd' with hnbr
        · rw [Finset.mem_singleton] at hd'
          subst hd'
          let s' : Fin m := ⟨m - 1 - d'.1, by omega⟩
          have hs_eq : (⟨m - 1 - d, by omega⟩ : Fin m) = s := Fin.ext (by dsimp only [d]; omega)
          have hmd : m - 1 - s'.1 = d'.1 := by dsimp [s']; omega
          refine ⟨s', ?_, ?_, hs_eq ▸ hnbr⟩
          · change s.1 < s'.1; dsimp [s', d]; omega
          · rw [layerOf, hmd, hopt]
        · simp at hd'
  · simp only [hne, ↓reduceDIte] at h
    split_ifs at h; cases h

private def buildLayers (scope : I → Finset V) {T m : ℕ} (f : Fin m → I) (seed : Fin m → Bool) :
    WitnessLayers I T :=
  fun r ↦ ((Finset.univ : Finset (Fin m)).filter
    fun s ↦ layerOf scope f seed s = some r.1).image f

private theorem buildLayers_disjoint (scope : I → Finset V) {T m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) :
    ∀ r : Fin T, ∀ i ∈ buildLayers scope (T := T) f seed r,
      ∀ j ∈ buildLayers scope (T := T) f seed r, i ≠ j → j ∉ inclNbr scope i := by
  intro r i hi j hj hij hnbr
  simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  rcases hi with ⟨s₁, hs₁, rfl⟩
  rcases hj with ⟨s₂, hs₂, rfl⟩
  have hsne : s₁ ≠ s₂ := fun h ↦ hij (congrArg f h)
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · obtain ⟨r₁, hr₁, hlt'⟩ := layerOf_lt_of_lt scope f seed hlt hs₂ ((inclNbr_symm scope).mp hnbr)
    rw [hs₁] at hr₁; cases hr₁; omega
  · obtain ⟨r₂, hr₂, hlt'⟩ := layerOf_lt_of_lt scope f seed hgt hs₁ hnbr
    rw [hs₂] at hr₂; cases hr₂; omega

private theorem buildLayers_parent (scope : I → Finset V) {T m : ℕ} (f : Fin m → I)
    (seed : Fin m → Bool) (r : Fin T) (hr : r.1 + 1 < T)
    (j : I) (hj : j ∈ buildLayers scope (T := T) f seed ⟨r.1 + 1, hr⟩) :
    ∃ i ∈ buildLayers scope (T := T) f seed r, j ∈ inclNbr scope i := by
  simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases hj with ⟨s, hs, rfl⟩
  obtain ⟨s', _, hs', hnbr⟩ := layerOf_succ_exists_parent scope f seed hs
  refine ⟨f s', ?_, hnbr⟩
  simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨s', hs', rfl⟩

private theorem buildLayers_consistent (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    {T : ℕ} (sel : Fin T → Equiv.Perm I) (R : ResamplingTable V α T)
    {m : ℕ} (hm : m ≤ (runMTTable scope bad T sel R).2.length)
    (seed : Fin m → Bool) :
    let log := (runMTTable scope bad T sel R).2
    let f : Fin m → I := fun s ↦ log[s.1]'(lt_of_lt_of_le s.2 hm)
    layersConsistent scope bad (buildLayers scope (T := T) f seed) R := by
  intro log f
  rw [layersConsistent_iff]
  intro r i hi
  have hlog_le : log.length ≤ T := runMTTable_length_le scope bad T sel R
  have hm_le : m ≤ T := le_trans hm hlog_le
  let L := buildLayers scope (T := T) f seed
  have hdisj := buildLayers_disjoint scope (T := T) f seed
  simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with ⟨s, hs, rfl⟩
  have hbad := runMTTable_log_bad scope bad T sel R s.1 (lt_of_lt_of_le s.2 hm)
  refine (hdep (f s) _ _ fun v hv ↦ ?_).mp hbad
  congr 1; ext; dsimp only
  rw [varDepthFin_val_of_disjoint scope hdisj r.1 v, varDepth_def,
    priorCount_eq_card_filter scope log hm s.1 (le_of_lt s.2) v]
  let A := Finset.univ.filter fun s' : Fin m ↦ s'.1 < s.1 ∧ v ∈ scope (f s')
  let B := (Finset.univ.filter fun r' : Fin T ↦ r.1 < r'.1).sigma
    fun r' ↦ (L r').filter fun j ↦ v ∈ scope j
  rw [← Finset.card_sigma]
  have hex_r : ∀ s' ∈ A, ∃ r' : Fin T, layerOf scope f seed s' = some r'.1 ∧ r.1 < r'.1 := by
    intro s' hs'
    rcases (Finset.mem_filter.mp hs').2 with ⟨hlt, hvs'⟩
    have hnbr : f s' ∈ inclNbr scope (f s) :=
      (mem_inclNbr_iff scope _ _).mpr (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hv, hvs'⟩))
    obtain ⟨r', hr', hgt⟩ := layerOf_lt_of_lt scope f seed hlt hs hnbr
    exact ⟨⟨r', lt_of_lt_of_le (layerOf_lt_m scope f seed s' hr') hm_le⟩, hr', hgt⟩
  refine Finset.card_bij (fun s' hs' ↦ ⟨(hex_r s' hs').choose, f s'⟩) ?_ ?_ ?_
  · intro s' hs'
    have hspec := (hex_r s' hs').choose_spec
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, hspec.2⟩, ?_, (Finset.mem_filter.mp hs').2.2⟩
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s', hspec.1, rfl⟩
  · intro s₁ h₁ s₂ h₂ heq
    have hs₁ := (hex_r s₁ h₁).choose_spec
    have hs₂ := (hex_r s₂ h₂).choose_spec
    have hreq : (hex_r s₁ h₁).choose = (hex_r s₂ h₂).choose := congrArg Sigma.fst heq
    have hv₁ := (Finset.mem_filter.mp h₁).2.2
    have hv₂ := (Finset.mem_filter.mp h₂).2.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnbr : f s₁ ∈ inclNbr scope (f s₂) :=
        (mem_inclNbr_iff scope _ _).mpr (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hv₂, hv₁⟩))
      obtain ⟨r₁, hr₁, _⟩ := layerOf_lt_of_lt scope f seed hlt hs₂.1 hnbr
      rw [hs₁.1, hreq] at hr₁; cases hr₁; omega
    · have hnbr : f s₂ ∈ inclNbr scope (f s₁) :=
        (mem_inclNbr_iff scope _ _).mpr (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩))
      obtain ⟨r₂, hr₂, _⟩ := layerOf_lt_of_lt scope f seed hgt hs₁.1 hnbr
      rw [hs₂.1, ← hreq] at hr₂; cases hr₂; omega
  · intro b hb
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter] at hb
    rcases hb with ⟨⟨_, hgt⟩, hjL, hvb⟩
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hjL
    rcases hjL with ⟨s', hs', hfs'⟩
    have hs'_lt : s'.1 < s.1 := by
      rcases lt_trichotomy s' s with hlt | rfl | hgt'
      · exact hlt
      · rw [hs] at hs'; have := Option.some.inj hs'; omega
      · have hnbr : f s ∈ inclNbr scope (f s') :=
          (mem_inclNbr_iff scope _ _).mpr
            (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hfs'.symm ▸ hvb, hv⟩))
        obtain ⟨r₁, hr₁, _⟩ := layerOf_lt_of_lt scope f seed hgt' hs' hnbr
        rw [hs] at hr₁; cases hr₁; omega
    have hs'A : s' ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'_lt, hfs'.symm ▸ hvb⟩
    refine ⟨s', hs'A, ?_⟩
    have hspec := (hex_r s' hs'A).choose_spec
    have hreq : (hex_r s' hs'A).choose = b.1 := by
      ext; exact Option.some.inj (hspec.1.symm.trans hs')
    cases b with | mk r' j =>
      dsimp only at hreq hfs'; subst hreq; subst hfs'; rfl

private def badSeed (k : ℕ) : Fin (k + 1) → Bool := fun s ↦ decide (s.1 = k)

private theorem badSeed_last (scope : I → Finset V) {k : ℕ} (f : Fin (k + 1) → I) :
    layerOf scope f (badSeed k) ⟨k, Nat.lt_succ_self k⟩ = some 0 := by
  have hd : k + 1 - 1 - k = 0 := by omega
  rw [layerOf, hd, layerRev]
  simp only [Nat.succ_pos, ↓reduceDIte]
  have hemp : ((Finset.univ : Finset (Fin 0)).biUnion fun d' ↦
      match layerRev scope f (badSeed k) d'.1 with
      | none => ∅
      | some r =>
          if f ⟨k + 1 - 1 - 0, by omega⟩ ∈ inclNbr scope (f ⟨k + 1 - 1 - d'.1, by omega⟩)
          then {r} else ∅) = ∅ := by simp
  rw [hemp]
  simp [badSeed]

private theorem isProperWitnessLayers_buildLayers (scope : I → Finset V) {d k : ℕ}
    (f : Fin (k + 1) → I) :
    IsProperWitnessLayers scope (T := d) (f ⟨k, Nat.lt_succ_self k⟩)
      (buildLayers scope (T := d + 1) f (badSeed k)) := by
  rw [isProperWitnessLayers_iff]
  refine ⟨?_, buildLayers_disjoint scope (T := d + 1) f (badSeed k), fun r j hj ↦ ?_⟩
  · ext i
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    simp only [Fin.val_zero]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hsk : s.1 = k := of_decide_eq_true (layerOf_zero_seed scope f (badSeed k) s hs)
      have hseq : s = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hsk
      rw [hseq]
    · rintro rfl
      exact ⟨⟨k, Nat.lt_succ_self k⟩, badSeed_last scope f, rfl⟩
  · exact buildLayers_parent scope (T := d + 1) f (badSeed k) r.castSucc
      (by have := r.2; simp) j hj

private theorem card_layers_containing_root (scope : I → Finset V) {d k : ℕ} (hk : k ≤ d)
    (f : Fin (k + 1) → I) :
    let i₀ := f ⟨k, Nat.lt_succ_self k⟩
    (Finset.univ.filter fun r : Fin (d + 1) ↦
      i₀ ∈ buildLayers scope (T := d + 1) f (badSeed k) r).card =
    (Finset.univ.filter fun s : Fin (k + 1) ↦ f s = i₀).card := by
  intro i₀
  let D := Finset.univ.filter fun s : Fin (k + 1) ↦ f s = i₀
  have hex : ∀ s ∈ D, ∃ r : Fin (d + 1), layerOf scope f (badSeed k) s = some r.1 := by
    intro s hs
    have hfs : f s = i₀ := (Finset.mem_filter.mp hs).2
    by_cases hsk : s = ⟨k, Nat.lt_succ_self k⟩
    · subst hsk; exact ⟨0, badSeed_last scope f⟩
    · have hlt : s < ⟨k, Nat.lt_succ_self k⟩ :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2) fun heq ↦ hsk heq
      have hnbr : f s ∈ inclNbr scope i₀ := by rw [hfs]; exact mem_inclNbr_self scope i₀
      obtain ⟨r, hr, _⟩ := layerOf_lt_of_lt scope f (badSeed k) hlt (badSeed_last scope f) hnbr
      have hrlt := layerOf_lt_m scope f (badSeed k) s hr
      exact ⟨⟨r, by omega⟩, hr⟩
  symm
  refine Finset.card_bij (fun s hs ↦ (hex s hs).choose) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, (hex s hs).choose_spec, (Finset.mem_filter.mp hs).2⟩
  · intro s₁ h₁ s₂ h₂ heq
    have hfs₁ := (Finset.mem_filter.mp h₁).2
    have hfs₂ := (Finset.mem_filter.mp h₂).2
    have hs₁ := (hex s₁ h₁).choose_spec
    have hs₂ := (hex s₂ h₂).choose_spec
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnbr : f s₁ ∈ inclNbr scope (f s₂) := by
        rw [hfs₁, hfs₂]; exact mem_inclNbr_self scope i₀
      obtain ⟨r₁, hr₁, _⟩ := layerOf_lt_of_lt scope f (badSeed k) hlt hs₂ hnbr
      rw [hs₁, heq] at hr₁; cases hr₁; omega
    · have hnbr : f s₂ ∈ inclNbr scope (f s₁) := by
        rw [hfs₁, hfs₂]; exact mem_inclNbr_self scope i₀
      obtain ⟨r₂, hr₂, _⟩ := layerOf_lt_of_lt scope f (badSeed k) hgt hs₁ hnbr
      rw [hs₂, ← heq] at hr₂; cases hr₂; omega
  · intro r hr
    have hmem := (Finset.mem_filter.mp hr).2
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨s, hs, hfs⟩
    have hsD : s ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfs⟩
    refine ⟨s, hsD, ?_⟩
    ext; have hsp := (hex s hsD).choose_spec; exact Option.some.inj (hsp.symm.trans hs)

private theorem badBuildLayers_injOn (scope : I → Finset V) {d : ℕ} (log : List I)
    (hlog : log.length ≤ d + 1) (i₀ : I) :
    Set.InjOn
      (fun k : Fin log.length ↦
        buildLayers scope (T := d + 1)
          (fun s : Fin (k.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) k.2))
          (badSeed k.1))
      ((Finset.univ.filter fun k : Fin log.length ↦ log[k.1]'k.2 = i₀) : Set (Fin log.length)) := by
  intro k₁ hk₁ k₂ hk₂ heq
  rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
  by_contra hne
  have hlt_case : ∀ a b : Fin log.length, a < b → log[a.1]'a.2 = i₀ → log[b.1]'b.2 = i₀ →
      buildLayers scope (T := d + 1)
        (fun s : Fin (a.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) a.2))
        (badSeed a.1) ≠
      buildLayers scope (T := d + 1)
        (fun s : Fin (b.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) b.2))
        (badSeed b.1) := by
    intro a b hab ha hb hL
    have hc1 := card_layers_containing_root scope (d := d) (by omega : a.1 ≤ d)
      (fun s : Fin (a.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) a.2))
    have hc2 := card_layers_containing_root scope (d := d) (by omega : b.1 ≤ d)
      (fun s : Fin (b.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) b.2))
    dsimp only at hc1 hc2; rw [ha] at hc1; rw [hb] at hc2; rw [hL] at hc1
    have hcard_eq := hc1.symm.trans hc2
    let emb : Fin (a.1 + 1) ↪ Fin (b.1 + 1) :=
      ⟨fun s ↦ ⟨s.1, by omega⟩, fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hss : (Finset.univ.filter fun s : Fin (a.1 + 1) ↦
          log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) a.2) = i₀).map emb ⊂
        (Finset.univ.filter fun s : Fin (b.1 + 1) ↦
          log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) b.2) = i₀) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨⟨b.1, Nat.lt_succ_self b.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, ?_⟩
        rw [Finset.mem_map]; rintro ⟨s, _, hs⟩
        have : s.1 = b.1 := congrArg Fin.val hs
        have : a.1 < b.1 := hab
        omega
      · intro s hs
        rcases Finset.mem_map.mp hs with ⟨s', hs', rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2⟩
    have hlt_card := Finset.card_lt_card hss
    rw [Finset.card_map] at hlt_card; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case k₁ k₂ hlt hk₁.2 hk₂.2 heq
  · exact hlt_case k₂ k₁ hgt hk₂.2 hk₁.2 heq.symm

private def probeSeed (scopeE : Finset V) (scope : I → Finset V) {m : ℕ}
    (f : Fin m → I) : Fin m → Bool :=
  fun s ↦ decide (¬ Disjoint scopeE (scope (f s)))

private theorem isProperProbeLayers_buildLayers (scopeE : Finset V) (scope : I → Finset V)
    {T m : ℕ} (f : Fin m → I) :
    IsProperProbeLayers scopeE scope (T := T)
      (buildLayers scope (T := T) f (probeSeed scopeE scope f)) := by
  rw [isProperProbeLayers_iff]
  refine ⟨?_, buildLayers_disjoint scope (T := T) f (probeSeed scopeE scope f),
    buildLayers_parent scope (T := T) f (probeSeed scopeE scope f)⟩
  intro h0 j hj
  simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  rcases hj with ⟨s, hs, rfl⟩
  exact (mem_probeNbr_iff scopeE scope (f s)).mpr <|
    of_decide_eq_true (layerOf_zero_seed scope f (probeSeed scopeE scope f) s hs)

private theorem probeBuildLayers_consistent (scopeE : Finset V) (scope : I → Finset V)
    (E : (∀ v : V, α v) → Prop)
    (hdepE : ∀ x y, (∀ v ∈ scopeE, x v = y v) → (E x ↔ E y))
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    {T : ℕ} (sel : Fin T → Equiv.Perm I) (R : ResamplingTable V α T)
    (hE : E (runMTTable scope bad T sel R).1) :
    let log := (runMTTable scope bad T sel R).2
    let f : Fin log.length → I := fun s ↦ log[s.1]'s.2
    probeConsistent scope E bad (buildLayers scope (T := T) f (probeSeed scopeE scope f)) R := by
  intro log f
  rw [probeConsistent_iff]
  refine ⟨?_, buildLayers_consistent scope bad hdep sel R le_rfl (probeSeed scopeE scope f)⟩
  have hlog_le : log.length ≤ T := runMTTable_length_le scope bad T sel R
  let seed := probeSeed scopeE scope f
  let L := buildLayers scope (T := T) f seed
  have hdisj := buildLayers_disjoint scope (T := T) f seed
  rw [runMTTable_finalState scope bad T sel R] at hE
  refine (hdepE _ _ fun v hv ↦ ?_).mp hE
  congr 1; ext; dsimp only
  rw [varDepthProbeFin_val_of_disjoint scope hdisj v, varDepthProbe_def,
    priorCount_eq_card_filter scope log le_rfl log.length le_rfl v]
  let A := Finset.univ.filter fun s : Fin log.length ↦ s.1 < log.length ∧ v ∈ scope (f s)
  let B := (Finset.univ : Finset (Fin T)).sigma fun r ↦ (L r).filter fun j ↦ v ∈ scope j
  rw [← Finset.card_sigma]
  have hex_r : ∀ s ∈ A, ∃ r : Fin T, layerOf scope f seed s = some r.1 := by
    intro s hs
    have hvs : v ∈ scope (f s) := (Finset.mem_filter.mp hs).2.2
    have hseed : seed s = true := decide_eq_true (Finset.not_disjoint_iff.mpr ⟨v, hv, hvs⟩)
    obtain ⟨r, hr⟩ := layerOf_some_of_seed scope f seed s hseed
    exact ⟨⟨r, lt_of_lt_of_le (layerOf_lt_m scope f seed s hr) hlog_le⟩, hr⟩
  refine Finset.card_bij (fun s hs ↦ ⟨(hex_r s hs).choose, f s⟩) ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_sigma, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hs).2.2⟩
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨s, (hex_r s hs).choose_spec, rfl⟩
  · intro s₁ h₁ s₂ h₂ heq
    have hs₁ := (hex_r s₁ h₁).choose_spec
    have hs₂ := (hex_r s₂ h₂).choose_spec
    have hreq : (hex_r s₁ h₁).choose = (hex_r s₂ h₂).choose := congrArg Sigma.fst heq
    have hv₁ := (Finset.mem_filter.mp h₁).2.2
    have hv₂ := (Finset.mem_filter.mp h₂).2.2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnbr : f s₁ ∈ inclNbr scope (f s₂) :=
        (mem_inclNbr_iff scope _ _).mpr (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hv₂, hv₁⟩))
      obtain ⟨r₁, hr₁, _⟩ := layerOf_lt_of_lt scope f seed hlt hs₂ hnbr
      rw [hs₁, hreq] at hr₁; cases hr₁; omega
    · have hnbr : f s₂ ∈ inclNbr scope (f s₁) :=
        (mem_inclNbr_iff scope _ _).mpr (Or.inr (Finset.not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩))
      obtain ⟨r₂, hr₂, _⟩ := layerOf_lt_of_lt scope f seed hgt hs₁ hnbr
      rw [hs₂, ← hreq] at hr₂; cases hr₂; omega
  · intro b hb
    rw [Finset.mem_sigma, Finset.mem_filter] at hb
    rcases hb with ⟨_, hjL, hvb⟩
    simp only [buildLayers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hjL
    rcases hjL with ⟨s, hs, hfs⟩
    have hsA : s ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hfs.symm ▸ hvb⟩
    refine ⟨s, hsA, ?_⟩
    have hspec := (hex_r s hsA).choose_spec
    have hreq : (hex_r s hsA).choose = b.1 := by
      ext; exact Option.some.inj (hspec.symm.trans hs)
    cases b with | mk r' j =>
      dsimp only at hreq hfs; subst hreq; subst hfs; rfl

end BackwardLayers

/-! ### Section 2: Main Public Theorems -/

section MainTheorems

variable {V : Type u} {α : V → Type v} {I : Type w}

private theorem avg_log_length_le_sum_mu [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i)
    (T : ℕ) (sel : Fin T → Equiv.Perm I) :
    (∑ R : ResamplingTable V α T,
      (tablePMF ν T).toProbDist R * ((runMTTable scope bad T sel R).2.length : ℝ)) ≤
      ∑ i : I, μ i := by
  cases T with
  | zero =>
      simp only [runMTTable_zero, List.length_nil, Nat.cast_zero, mul_zero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun i _ ↦ hμ i
  | succ d =>
      have hpt : ∀ R : ResamplingTable V α (d + 1),
          ((runMTTable scope bad (d + 1) sel R).2.length : ℝ) ≤
            ∑ i₀ : I, ∑ L ∈ Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀),
              if layersConsistent scope bad L R then (1 : ℝ) else 0 := by
        intro R
        let log := (runMTTable scope bad (d + 1) sel R).2
        have hlog_le : log.length ≤ d + 1 := runMTTable_length_le scope bad (d + 1) sel R
        have hpart : (log.length : ℝ) =
            ∑ i₀ : I,
              ((Finset.univ.filter fun k : Fin log.length ↦ log[k.1]'k.2 = i₀).card : ℝ) := by
          norm_cast
          rw [← Finset.card_biUnion]
          · have huniv : (Finset.univ : Finset I).biUnion
                (fun i₀ ↦ Finset.univ.filter fun k : Fin log.length ↦ log[k.1]'k.2 = i₀) =
                Finset.univ := by ext k; simp
            rw [huniv, Finset.card_univ, Fintype.card_fin]
          · intro i₁ _ i₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro k h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        refine Finset.sum_le_sum fun i₀ _ ↦ ?_
        let K := Finset.univ.filter fun k : Fin log.length ↦ log[k.1]'k.2 = i₀
        let φ : Fin log.length → WitnessLayers I (d + 1) := fun k ↦
          buildLayers scope (T := d + 1)
            (fun s : Fin (k.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) k.2))
            (badSeed k.1)
        have hsub : K.image φ ⊆
            (Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀)).filter
              (fun L ↦ layersConsistent scope bad L R) := by
          intro L hL
          rcases Finset.mem_image.mp hL with ⟨k, hk, rfl⟩
          have hki₀ : log[k.1]'k.2 = i₀ := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩,
            buildLayers_consistent scope bad hdep sel R (Nat.succ_le_of_lt k.2) (badSeed k.1)⟩
          have hpr := isProperWitnessLayers_buildLayers scope (d := d)
            (fun s : Fin (k.1 + 1) ↦ log[s.1]'(Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp s.2) k.2))
          simpa only [hki₀] using hpr
        have hcard : K.card ≤
            ((Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀)).filter
              (fun L ↦ layersConsistent scope bad L R)).card := by
          rw [← Finset.card_image_of_injOn (badBuildLayers_injOn scope (d := d) log hlog_le i₀)]
          exact Finset.card_le_card hsub
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard
      calc _ ≤ ∑ R : ResamplingTable V α (d + 1),
              (tablePMF ν (d + 1)).toProbDist R *
                ∑ i₀ : I, ∑ L ∈ Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀),
                  if layersConsistent scope bad L R then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun R _ ↦
              mul_le_mul_of_nonneg_left (hpt R) ((tablePMF ν (d + 1)).toProbDist_nonneg R)
        _ = ∑ i₀ : I, ∑ L ∈ Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀),
              ∑ R ∈ Finset.univ.filter (layersConsistent scope bad L),
                (tablePMF ν (d + 1)).toProbDist R := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
        _ = ∑ i₀ : I, ∑ L ∈ Finset.univ.filter (IsProperWitnessLayers scope (T := d) i₀),
              ∏ r : Fin (d + 1), ∏ j ∈ L r, eventProb ν (bad j) := by
            refine Finset.sum_congr rfl fun i₀ _ ↦ Finset.sum_congr rfl fun L hL ↦ ?_
            have hpr := (isProperWitnessLayers_iff scope i₀ L).mp (Finset.mem_filter.mp hL).2
            exact sum_tablePMF_layersConsistent ν scope bad hdep L hpr.2.1
        _ ≤ ∑ i₀ : I, witnessWeightRec scope (fun i ↦ eventProb ν (bad i)) (d + 1) i₀ :=
            Finset.sum_le_sum fun i₀ _ ↦
              sum_properWitnessLayers_weight_le scope (fun i ↦ eventProb ν (bad i))
                (fun i ↦ eventProb_nonneg ν (bad i)) i₀
        _ ≤ ∑ i₀ : I, μ i₀ :=
            Finset.sum_le_sum fun i₀ _ ↦
              witnessWeightRec_le_mu scope (fun i ↦ eventProb ν (bad i)) μ
                (fun i ↦ eventProb_nonneg ν (bad i)) hμ hlll (d + 1) i₀

/-- **Moser–Tardos Constructive Lovász Local Lemma (Expected Resampling Bound)**: under the
asymmetric LLL condition $p_i \prod_{j \in \Gamma^+(i)} (1 + \mu_j) \le \mu_i$, the expected
number of resampling steps of the randomized Moser–Tardos algorithm is at most
$\sum_{i \in I} \mu_i$. -/
theorem mtExpectedSteps_le [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i) :
    mtExpectedSteps ν scope bad ≤ ENNReal.ofReal (∑ i : I, μ i) := by
  rw [mtExpectedSteps_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T ↦ ?_
  rw [(Fin.sum_univ_eq_sum_range _ T).symm, sum_mtNotHaltedProb_eq_avg_log_length]
  have hsel : ∀ sel : Fin T → Equiv.Perm I,
      (∑ R : ResamplingTable V α T,
        tablePMF ν T R * ((runMTTable scope bad T sel R).2.length : ℝ≥0∞)) ≤
      ENNReal.ofReal (∑ i : I, μ i) := by
    intro sel
    have hsum_eq : (∑ R : ResamplingTable V α T,
        tablePMF ν T R * ((runMTTable scope bad T sel R).2.length : ℝ≥0∞)) =
        ENNReal.ofReal (∑ R : ResamplingTable V α T,
          (tablePMF ν T).toProbDist R * ((runMTTable scope bad T sel R).2.length : ℝ)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun R _ ↦
        mul_nonneg ((tablePMF ν T).toProbDist_nonneg R) (Nat.cast_nonneg _))]
      exact Finset.sum_congr rfl fun R _ ↦ by
        rw [ENNReal.ofReal_mul ((tablePMF ν T).toProbDist_nonneg R),
          (tablePMF ν T).toProbDist_apply R,
          ENNReal.ofReal_toReal ((tablePMF ν T).apply_ne_top R), ENNReal.ofReal_natCast]
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal (avg_log_length_le_sum_mu ν scope bad hdep μ hμ hlll T sel)
  calc _ ≤ ∑ sel : Fin T → Equiv.Perm I, schedPMF T sel * ENNReal.ofReal (∑ i : I, μ i) :=
        Finset.sum_le_sum fun sel _ ↦ mul_le_mul_right (hsel sel) _
    _ = (∑ sel : Fin T → Equiv.Perm I, schedPMF T sel) * ENNReal.ofReal (∑ i : I, μ i) :=
        (Finset.sum_mul _ _ _).symm
    _ = ENNReal.ofReal (∑ i : I, μ i) := by rw [pmf_sum_eq_one, one_mul]

/-- **Almost-Sure Termination of Moser–Tardos**: under the asymmetric LLL condition, the
probability that the Moser–Tardos algorithm has not halted by step `t` converges to `0`. -/
theorem tendsto_mtNotHaltedProb_zero [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i) :
    Filter.Tendsto (mtNotHaltedProb ν scope bad) Filter.atTop (nhds 0) := by
  have hle := mtExpectedSteps_le ν scope bad hdep μ hμ hlll
  rw [mtExpectedSteps_def] at hle
  have hfin : (∑' t : ℕ, mtNotHaltedProb ν scope bad t) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have htend_ofReal : Filter.Tendsto
      (fun t : ℕ ↦ ENNReal.ofReal (mtNotHaltedProb ν scope bad t).toReal)
      Filter.atTop (nhds (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp (ENNReal.summable_toReal hfin).tendsto_atTop_zero
  rw [ENNReal.ofReal_zero] at htend_ofReal
  exact htend_ofReal.congr fun t ↦
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top hfin (le_tsum (mtNotHaltedProb ν scope bad) t))

/-- **Constructive Lovász Local Lemma (Avoidance)**: under the asymmetric LLL condition, there
exists an assignment avoiding every bad event `bad i`. -/
theorem exists_forall_not_bad_of_mt [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i) :
    ∃ x : ∀ v : V, α v, ∀ i : I, ¬ bad i x := by
  have hlim := tendsto_mtNotHaltedProb_zero ν scope bad hdep μ hμ hlll
  obtain ⟨x, hx⟩ := (mtOutputPMF ν scope bad hlim).support_nonempty
  have hemp := mtOutputPMF_support_subset_halted ν scope bad hlim x hx
  refine ⟨x, fun i hbi ↦ ?_⟩
  have hmem : i ∈ violatedEvents bad x := (mem_violatedEvents_iff bad x i).mpr hbi
  rw [hemp] at hmem; exact Finset.notMem_empty i hmem

/-- **Haeupler–Saha–Srinivasan LLL-Distribution Bound**: under the asymmetric LLL condition, for
any local probe event `E` depending only on `scopeE`, the probability of `E` under the limiting
Moser–Tardos output distribution `mtOutputPMF` is bounded above by
$\mathbb{P}_\nu(E) \prod_{j \in \Gamma(E)} (1 + \mu_j)$. -/
theorem mtOutputPMF_probe_le [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    [Fintype I] [DecidableEq I]
    (ν : ∀ v : V, PMF (α v)) (scope : I → Finset V)
    (bad : I → (∀ v : V, α v) → Prop) [∀ i, DecidablePred (bad i)]
    (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
    (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i)
    (scopeE : Finset V) (E : (∀ v : V, α v) → Prop) [DecidablePred E]
    (hdepE : ∀ x y, (∀ v ∈ scopeE, x v = y v) → (E x ↔ E y)) :
    ∑ x ∈ Finset.univ.filter E,
        (mtOutputPMF ν scope bad
          (tendsto_mtNotHaltedProb_zero ν scope bad hdep μ hμ hlll) x).toReal ≤
      eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j) := by
  have hlim := tendsto_mtNotHaltedProb_zero ν scope bad hdep μ hμ hlll
  have hT : ∀ T : ℕ,
      (∑ x ∈ Finset.univ.filter E, (mtDist ν scope bad T x).toReal) ≤
        eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j) := by
    intro T
    rw [sum_mtDist_filter_eq_avg_table]
    have hsel : ∀ sel : Fin T → Equiv.Perm I,
        (∑ R : ResamplingTable V α T,
          if E (runMTTable scope bad T sel R).1 then (tablePMF ν T).toProbDist R else 0) ≤
        eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j) := by
      intro sel
      have hpt : ∀ R : ResamplingTable V α T,
          (if E (runMTTable scope bad T sel R).1 then (1 : ℝ) else 0) ≤
            ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
              if probeConsistent scope E bad L R then (1 : ℝ) else 0 := by
        intro R
        split_ifs with hE
        · let log := (runMTTable scope bad T sel R).2
          let f : Fin log.length → I := fun s ↦ log[s.1]'s.2
          let L₀ := buildLayers scope (T := T) f (probeSeed scopeE scope f)
          have hmem : L₀ ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              isProperProbeLayers_buildLayers scopeE scope (T := T) f⟩
          have hcons : probeConsistent scope E bad L₀ R :=
            probeBuildLayers_consistent scopeE scope E hdepE bad hdep sel R hE
          calc (1 : ℝ) = if probeConsistent scope E bad L₀ R then 1 else 0 :=
                (ite_eq_left_iff.mpr fun hn ↦ (hn hcons).elim).symm
            _ ≤ ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
                  if probeConsistent scope E bad L R then (1 : ℝ) else 0 :=
                Finset.single_le_sum
                  (f := fun L ↦ if probeConsistent scope E bad L R then (1 : ℝ) else 0)
                  (fun L _ ↦ by split_ifs <;> norm_num) hmem
        · exact Finset.sum_nonneg fun L _ ↦ by split_ifs <;> norm_num
      have hprod_le : (∏ j ∈ probeNbr scopeE scope,
            (1 + witnessWeightRec scope (fun i ↦ eventProb ν (bad i)) T j)) ≤
          ∏ j ∈ probeNbr scopeE scope, (1 + μ j) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · have hw := witnessWeightRec_nonneg scope
            (fun i ↦ eventProb_nonneg ν (bad i)) T j
          linarith
        · have hw := witnessWeightRec_le_mu scope
            (fun i ↦ eventProb ν (bad i)) μ (fun i ↦ eventProb_nonneg ν (bad i)) hμ hlll T j
          linarith
      calc _ = ∑ R : ResamplingTable V α T,
              (tablePMF ν T).toProbDist R *
                (if E (runMTTable scope bad T sel R).1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
        _ ≤ ∑ R : ResamplingTable V α T,
              (tablePMF ν T).toProbDist R *
                ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
                  if probeConsistent scope E bad L R then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun R _ ↦
              mul_le_mul_of_nonneg_left (hpt R) ((tablePMF ν T).toProbDist_nonneg R)
        _ = ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
              ∑ R ∈ Finset.univ.filter (probeConsistent scope E bad L),
                (tablePMF ν T).toProbDist R := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L _ ↦ ?_
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun R _ ↦ by split_ifs <;> simp
        _ = ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
              eventProb ν E * ∏ r : Fin T, ∏ j ∈ L r, eventProb ν (bad j) := by
            refine Finset.sum_congr rfl fun L hL ↦ ?_
            have hpr := (isProperProbeLayers_iff scopeE scope L).mp (Finset.mem_filter.mp hL).2
            exact sum_tablePMF_probeConsistent ν scopeE scope E hdepE bad hdep L hpr.2.1
        _ = eventProb ν E *
              ∑ L ∈ Finset.univ.filter (IsProperProbeLayers scopeE scope (T := T)),
                ∏ r : Fin T, ∏ j ∈ L r, eventProb ν (bad j) := (Finset.mul_sum _ _ _).symm
        _ ≤ eventProb ν E *
              ∏ j ∈ probeNbr scopeE scope,
                (1 + witnessWeightRec scope (fun i ↦ eventProb ν (bad i)) T j) :=
            mul_le_mul_of_nonneg_left
              (sum_properProbeLayers_weight_le scopeE scope (fun i ↦ eventProb ν (bad i))
                (fun i ↦ eventProb_nonneg ν (bad i)) T)
              (eventProb_nonneg ν E)
        _ ≤ eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j) :=
            mul_le_mul_of_nonneg_left hprod_le (eventProb_nonneg ν E)
    calc _ ≤ ∑ sel : Fin T → Equiv.Perm I, (schedPMF T).toProbDist sel *
            (eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j)) :=
          Finset.sum_le_sum fun sel _ ↦
            mul_le_mul_of_nonneg_left (hsel sel) ((schedPMF T).toProbDist_nonneg sel)
      _ = (∑ sel : Fin T → Equiv.Perm I, (schedPMF T).toProbDist sel) *
            (eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j)) :=
          (Finset.sum_mul _ _ _).symm
      _ = eventProb ν E * ∏ j ∈ probeNbr scopeE scope, (1 + μ j) := by
          rw [(schedPMF T).isProbDist_toProbDist.sum_eq_one, one_mul]
  have htend : Filter.Tendsto
      (fun T : ℕ ↦ ∑ x ∈ Finset.univ.filter E, (mtDist ν scope bad T x).toReal)
      Filter.atTop
      (nhds (∑ x ∈ Finset.univ.filter E, (mtOutputPMF ν scope bad hlim x).toReal)) := by
    refine tendsto_finset_sum_aux _ fun x _ ↦ ?_
    by_cases hne : (violatedEvents bad x).Nonempty
    · rw [mtOutputPMF_apply_of_not_halted ν scope bad hlim hne, ENNReal.toReal_zero]
      have ht0 : Filter.Tendsto (fun T ↦ mtDist ν scope bad T x) Filter.atTop (nhds 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
          (fun _ ↦ bot_le) fun T ↦ by
            rw [mtNotHaltedProb_def]
            exact Finset.single_le_sum (fun _ _ ↦ bot_le)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      have hcont := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto
      rw [ENNReal.toReal_zero] at hcont
      exact hcont.comp ht0
    · have hemp : violatedEvents bad x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [mtOutputPMF_apply_of_halted ν scope bad hlim hemp]
      have htsup := tendsto_atTop_iSup (mtDist_halted_monotone ν scope bad hemp)
      have hne_top : (⨆ T : ℕ, mtDist ν scope bad T x) ≠ ⊤ := by
        rw [← mtOutputPMF_apply_of_halted ν scope bad hlim hemp]
        exact (mtOutputPMF ν scope bad hlim).apply_ne_top x
      exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp htsup
  exact le_of_tendsto htend (Filter.Eventually.of_forall hT)

/-- Non-degenerate witness inhabiting the asymmetric LLL hypotheses, the expected-step bound,
and strictly positive halting output mass on two overlapping events over `Fin 2`. -/
theorem exists_nontrivial_mt_execution :
    ∃ (ν : ∀ _ : Fin 2, PMF Bool) (scope : Fin 2 → Finset (Fin 2))
      (bad : Fin 2 → (Fin 2 → Bool) → Prop) (_ : ∀ i, DecidablePred (bad i))
      (μ : Fin 2 → ℝ) (hμ : ∀ i, 0 ≤ μ i)
      (hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y))
      (hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i),
      ¬ Disjoint (scope 0) (scope 1) ∧
      mtExpectedSteps ν scope bad ≤ ENNReal.ofReal (∑ i : Fin 2, μ i) ∧
      ∃ x : Fin 2 → Bool, violatedEvents bad x = ∅ ∧
        0 < mtOutputPMF ν scope bad
          (tendsto_mtNotHaltedProb_zero ν scope bad hdep μ hμ hlll) x := by
  let ν : ∀ _ : Fin 2, PMF Bool := fun _ ↦ PMF.uniformFintype Bool
  let scope : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let bad : Fin 2 → (Fin 2 → Bool) → Prop := fun i x ↦
    if i = 0 then x 0 = true ∧ x 1 = true else x 0 = false ∧ x 1 = false
  let hdec : ∀ i, DecidablePred (bad i) := fun i x ↦ by dsimp only [bad]; infer_instance
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  have hμ : ∀ i, 0 ≤ μ i := fun _ ↦ zero_le_one
  have hdep : ∀ i x y, (∀ v ∈ scope i, x v = y v) → (bad i x ↔ bad i y) := by
    intro i x y hxy
    have h0 : x 0 = y 0 := hxy 0 (Finset.mem_univ 0)
    have h1 : x 1 = y 1 := hxy 1 (Finset.mem_univ 1)
    dsimp only [bad]; rw [h0, h1]
  have hprod_val : ∀ x : Fin 2 → Bool, (prodPMF ν).toProbDist x = (1 : ℝ) / 4 := by
    intro x
    rw [prodPMF_toProbDist_apply, Fin.prod_univ_two]
    have hbool : ∀ b : Bool, (PMF.uniformFintype Bool).toProbDist b = (1 : ℝ) / 2 := fun b ↦ by
      rw [PMF.toProbDist_apply, PMF.uniformFintype_apply]; norm_num
    simp only [ν, hbool]; norm_num
  have hprob : ∀ i : Fin 2, eventProb ν (bad i) = (1 : ℝ) / 4 := by
    intro i
    rw [eventProb_def]
    fin_cases i
    · have huniq : Finset.univ.filter (bad 0) = {fun _ : Fin 2 ↦ true} := by
        ext x; simp [bad, funext_iff, Fin.forall_fin_two]
      change (∑ x ∈ Finset.univ.filter (bad 0), (prodPMF ν).toProbDist x) = 1 / 4
      rw [huniq, Finset.sum_singleton, hprod_val]
    · have huniq : Finset.univ.filter (bad 1) = {fun _ : Fin 2 ↦ false} := by
        ext x; simp [bad, funext_iff, Fin.forall_fin_two]
      change (∑ x ∈ Finset.univ.filter (bad 1), (prodPMF ν).toProbDist x) = 1 / 4
      rw [huniq, Finset.sum_singleton, hprod_val]
  have hlll : ∀ i, eventProb ν (bad i) * ∏ j ∈ inclNbr scope i, (1 + μ j) ≤ μ i := by
    intro i
    have hnbr : inclNbr scope i = Finset.univ := by
      ext j; simp only [mem_inclNbr_iff, Finset.mem_univ, iff_true]
      exact Or.inr (Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ 0, Finset.mem_univ 0⟩)
    rw [hprob i, hnbr, Fin.prod_univ_two]; norm_num [μ]
  refine ⟨ν, scope, bad, hdec, μ, hμ, hdep, hlll, ?_, ?_, ?_⟩
  · exact Finset.not_disjoint_iff.mpr ⟨0, Finset.mem_univ 0, Finset.mem_univ 0⟩
  · exact mtExpectedSteps_le ν scope bad hdep μ hμ hlll
  · let x₀ : Fin 2 → Bool := fun v ↦ decide (v = 0)
    have hemp : violatedEvents bad x₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi; rw [mem_violatedEvents_iff] at hi
      fin_cases i <;> simp [bad, x₀] at hi
    refine ⟨x₀, hemp, ?_⟩
    rw [mtOutputPMF_apply_of_halted ν scope bad _ hemp]
    have h0 : (0 : ℝ≥0∞) < mtDist ν scope bad 0 x₀ := by
      rw [mtDist_zero, prodPMF_apply, Fin.prod_univ_two]
      simp [ν, PMF.uniformFintype_apply]
    exact lt_of_lt_of_le h0 (le_iSup (fun t ↦ mtDist ν scope bad t x₀) 0)

end MainTheorems

end ProbabilityTheory.MoserTardos

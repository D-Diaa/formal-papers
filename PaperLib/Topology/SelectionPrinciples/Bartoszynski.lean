module

public import PaperLib.Topology.SelectionPrinciples.ContinuumCardinals

import Mathlib.Data.Nat.Nth
import TauCeti.Topology.Instances.CantorSpace

/-!
# Bartoszyński's Eventually-Different Characterization of $\mathrm{cov}(\mathcal{M})$

This module proves Bartoszyński's combinatorial characterization of the covering number of the
meager ideal $\mathrm{cov}(\mathcal{M})$ (`Cardinal.covMeager`) as the minimum cardinality of an
eventually-different family in Baire space $\mathbb{N} \to \mathbb{N}$
(`Topology.IsEventuallyDifferentFamily`), together with its consequences for the Cichoń-diagram
inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$, infinitely-often guessing below
$\mathrm{cov}(\mathcal{M})$, and joint strict separation above $\aleph_1$ under
$\mathrm{MA} + \neg\mathrm{CH}$:

1. **Eventually-different families (`Topology.IsEventuallyDifferentFamily`)**:
   families $F \subseteq \mathbb{N}^{\mathbb{N}}$ such that for each $g \in \mathbb{N}^{\mathbb{N}}$
   some $f \in F$ satisfies $f(n) \ne g(n)$ for all sufficiently large $n$, upward monotonicity,
   and implication from `Topology.IsDominatingSeq`.
2. **Bartoszyński's theorem (`Cardinal.covMeager_eq_sInf_isEventuallyDifferentFamily`)**:
   proved unconditionally via meager sets $\{g : \forall^\infty n,\; f(n) \ne g(n)\}$ in Baire
   space for the lower bound and two applications of Blass's interval-dominance lemma combined with
   an `Encodable`-packet greedy pigeonhole slalom on Cantor space $\mathbb{N} \to \mathrm{Bool}$
   for the upper bound.
3. **Consequences and joint consistency / non-vacuity under $\mathrm{MA} + \neg\mathrm{CH}$**:
   $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$ (`Cardinal.covMeager_le_dominatingNumber`),
   infinitely-often coincidence witness `Cardinal.exists_frequently_eq_of_card_lt_covMeager`,
   attainment `Cardinal.exists_isEventuallyDifferentFamily_card_eq_covMeager`, and joint strict
   uncountability $\aleph_1 < \mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$ with
   $\mathrm{MA}({<}\mathfrak{d})$ under `Cardinal.MartinsAxiomFull` and
   `¬ Cardinal.ContinuumHypothesis`.

## Main declarations

- `Topology.IsEventuallyDifferentFamily`, `Topology.isEventuallyDifferentFamily_def`,
  `Topology.isEventuallyDifferentFamily_iff`, `Topology.not_isEventuallyDifferentFamily_iff`,
  `Topology.IsEventuallyDifferentFamily.mono`,
  `Topology.IsDominatingSeq.isEventuallyDifferentFamily`,
  `Topology.isEventuallyDifferentFamily_univ`
- `Cardinal.bddBelow_setOf_card_isEventuallyDifferentFamily`,
  `Cardinal.nonempty_setOf_card_isEventuallyDifferentFamily`,
  `Cardinal.covMeager_eq_sInf_isEventuallyDifferentFamily`,
  `Cardinal.covMeager_le_of_isEventuallyDifferentFamily`,
  `Cardinal.exists_isEventuallyDifferentFamily_card_eq_covMeager`,
  `Cardinal.lt_covMeager_iff_not_isEventuallyDifferentFamily`,
  `Cardinal.not_isEventuallyDifferentFamily_of_card_lt_covMeager`,
  `Cardinal.exists_frequently_eq_of_card_lt_covMeager`,
  `Cardinal.covMeager_le_dominatingNumber`,
  `Cardinal.MartinsAxiom.lt_dominatingNumber`,
  `Cardinal.MartinsAxiomFull.aleph_one_lt_covMeager_and_dominatingNumber`
-/

public section

open Filter Set
open scoped Cardinal Topology

/-! ### Eventually-different families in Baire space -/

namespace Topology

/-- A family `F ⊆ (ℕ → ℕ)` is an *eventually-different family* if for every `g : ℕ → ℕ` there
exists `f ∈ F` that disagrees with `g` at all sufficiently large coordinates. -/
def IsEventuallyDifferentFamily (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, ∀ᶠ n in atTop, f n ≠ g n

theorem isEventuallyDifferentFamily_def (F : Set (ℕ → ℕ)) :
    IsEventuallyDifferentFamily F = (∀ g : ℕ → ℕ, ∃ f ∈ F, ∀ᶠ n in atTop, f n ≠ g n) := by rfl

@[simp, grind =]
theorem isEventuallyDifferentFamily_iff {F : Set (ℕ → ℕ)} :
    IsEventuallyDifferentFamily F ↔ ∀ g : ℕ → ℕ, ∃ f ∈ F, ∀ᶠ n in atTop, f n ≠ g n := by rfl

/-- Negation characterization of `Topology.IsEventuallyDifferentFamily`: `F` fails to be an
eventually-different family iff a single sequence `g : ℕ → ℕ` agrees infinitely often with every
`f ∈ F`. -/
theorem not_isEventuallyDifferentFamily_iff {F : Set (ℕ → ℕ)} :
    ¬ IsEventuallyDifferentFamily F ↔ ∃ g : ℕ → ℕ, ∀ f ∈ F, ∃ᶠ n in atTop, f n = g n := by
  rw [isEventuallyDifferentFamily_iff]
  push Not
  rfl

/-- `Topology.IsEventuallyDifferentFamily` is upward-closed under set inclusion. -/
theorem IsEventuallyDifferentFamily.mono {F G : Set (ℕ → ℕ)}
    (hF : IsEventuallyDifferentFamily F) (hFG : F ⊆ G) : IsEventuallyDifferentFamily G :=
  fun g ↦ let ⟨f, hfF, hfg⟩ := hF g; ⟨f, hFG hfF, hfg⟩

/-- Every dominating family in `ℕ → ℕ` is an eventually-different family. -/
theorem IsDominatingSeq.isEventuallyDifferentFamily {F : Set (ℕ → ℕ)}
    (hF : IsDominatingSeq F) : IsEventuallyDifferentFamily F := by
  intro g
  obtain ⟨f, hfF, hfg⟩ := isDominatingSeq_iff.mp hF g
  exact ⟨f, hfF, hfg.mono fun _ hn ↦ ne_of_gt hn⟩

/-- The full Baire space `Set.univ : Set (ℕ → ℕ)` is an eventually-different family. -/
theorem isEventuallyDifferentFamily_univ : IsEventuallyDifferentFamily Set.univ :=
  isDominatingSeq_univ_nat.isEventuallyDifferentFamily

end Topology

/-! ### Bartoszyński's theorem and Cichoń-diagram consequences -/

namespace Cardinal

section BartoszynskiHelpers

/-- Meagerness in Baire space `ℕ → ℕ` of the set of sequences eventually different from a fixed
sequence `f : ℕ → ℕ`. -/
private lemma isMeagre_eventually_ne_baire (f : ℕ → ℕ) :
    IsMeagre {g : ℕ → ℕ | ∀ᶠ n in atTop, f n ≠ g n} := by
  let E : ℕ → Set (ℕ → ℕ) := fun m ↦ {g : ℕ → ℕ | ∀ n ≥ m, f n ≠ g n}
  have hsub : {g : ℕ → ℕ | ∀ᶠ n in atTop, f n ≠ g n} ⊆ ⋃ m : ℕ, E m := by
    intro g hg
    obtain ⟨m, hm⟩ := eventually_atTop.mp hg
    exact mem_iUnion.mpr ⟨m, hm⟩
  refine (isMeagre_iUnion fun m ↦ ?_).mono hsub
  have hEo_compl : IsOpen (E m)ᶜ := by
    have heq : (E m)ᶜ = ⋃ n : {n : ℕ // m ≤ n}, {g : ℕ → ℕ | g n.1 = f n.1} := by
      ext g
      simp only [E, mem_compl_iff, mem_ofPred_eq, mem_iUnion, Subtype.exists]
      push Not
      refine ⟨fun ⟨n, hn, hfg⟩ ↦ ⟨n, hn, hfg.symm⟩, fun ⟨n, hn, hgf⟩ ↦ ⟨n, hn, hgf.symm⟩⟩
    rw [heq]
    refine isOpen_iUnion fun n ↦ ?_
    exact (isOpen_discrete ({f n.1} : Set ℕ)).preimage
      (continuous_apply (A := fun _ : ℕ ↦ ℕ) n.1)
  have hEd_compl : Dense (E m)ᶜ := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨h, hhU⟩
    obtain ⟨I, t, ht, hsubU⟩ := isOpen_pi_iff.mp hUo h hhU
    let N : ℕ := max m (I.sup id + 1)
    let g : ℕ → ℕ := fun i ↦ if i = N then f N else h i
    have hgU : g ∈ U := hsubU fun i hi ↦ by
      have hiN : i ≠ N := ne_of_lt (Nat.lt_of_lt_of_le
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _))
      simpa [g, hiN] using (ht i hi).2
    have hgEc : g ∈ (E m)ᶜ := by
      rw [mem_compl_iff]
      intro hgE
      exact hgE N (le_max_left _ _) (by simp [g])
    exact ⟨g, hgU, hgEc⟩
  have hEnd : IsNowhereDense (E m) := by
    have hnd := (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hEo_compl, hEd_compl⟩).2
    rwa [compl_compl] at hnd
  exact hEnd.isMeagre

/-- All binary words of a prescribed length `K : ℕ`. -/
private def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | K + 1 => (allBoolWords K).map (false :: ·) ++ (allBoolWords K).map (true :: ·)

private lemma mem_allBoolWords_of_length {K : ℕ} {p : List Bool} (hp : p.length = K) :
    p ∈ allBoolWords K := by
  induction K generalizing p with
  | zero =>
    cases p with
    | nil => simp [allBoolWords]
    | cons _ _ => simp at hp
  | succ K ih =>
    cases p with
    | nil => simp at hp
    | cons b p' =>
      have hp' : p'.length = K := by simpa using hp
      cases b <;> simp [allBoolWords, ih hp']

private lemma exists_ext_disjoint_closed_nowhereDense {C : Set (ℕ → Bool)} (hCc : IsClosed C)
    (hCnd : IsNowhereDense C) (p : List Bool) :
    ∃ u : List Bool, Disjoint (PiNat.wordCylinder (p ++ u)) C := by
  obtain ⟨hCo, hCd⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨hCc, hCnd⟩
  obtain ⟨x, hxp, hxC⟩ := hCd.inter_open_nonempty (PiNat.wordCylinder p)
    (PiNat.isOpen_wordCylinder p) (PiNat.wordCylinder_nonempty p)
  obtain ⟨I, v, hv, hsub⟩ := isOpen_pi_iff.mp hCo x hxC
  let L : ℕ := max (I.sup id + 1) p.length
  let q : List Bool := (PiNat.res x L).reverse
  have hsub_cyl : PiNat.wordCylinder q ⊆ Cᶜ := by
    rw [PiNat.wordCylinder_reverse_res]
    intro z hz
    refine hsub fun i hi ↦ ?_
    have hiL : i < L := Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_left _ _)
    rw [PiNat.mem_cylinder_iff.mp hz i hiL]
    exact (hv i hi).2
  have hpq : p <+: q := by
    rw [← PiNat.wordCylinder_subset_wordCylinder_iff, PiNat.wordCylinder_reverse_res,
      ← PiNat.cylinder_eq_wordCylinder hxp]
    exact PiNat.cylinder_anti x (le_max_right _ _)
  obtain ⟨u, hu⟩ := hpq
  rw [← hu] at hsub_cyl
  exact ⟨u, subset_compl_iff_disjoint_right.mp hsub_cyl⟩

/-- Uniform interval-avoidance word: for any closed nowhere-dense set `C ⊆ (ℕ → Bool)` and start
index `K : ℕ`, there exists a nonempty word `w : List Bool` such that every `x : ℕ → Bool` matching
`w` on `[K, K + w.length)` avoids `C`. -/
private lemma exists_word_avoiding_closed_nowhereDense {C : Set (ℕ → Bool)} (hCc : IsClosed C)
    (hCnd : IsNowhereDense C) (K : ℕ) :
    ∃ w : List Bool, 0 < w.length ∧
      ∀ x : ℕ → Bool, (∀ j : Fin w.length, x (K + j.1) = w[j]) → x ∉ C := by
  have hlist : ∀ ps : List (List Bool),
      ∃ w : List Bool, 0 < w.length ∧ ∀ p ∈ ps, Disjoint (PiNat.wordCylinder (p ++ w)) C := by
    intro ps
    induction ps with
    | nil => exact ⟨[false], by simp, by simp⟩
    | cons p ps ih =>
      obtain ⟨w', hw'pos, hw'⟩ := ih
      obtain ⟨u, hu⟩ := exists_ext_disjoint_closed_nowhereDense hCc hCnd (p ++ w')
      refine ⟨w' ++ u, by simp; omega, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqps
      · simpa [List.append_assoc] using hu
      · have hpref : q ++ w' <+: q ++ (w' ++ u) := by
          rw [← List.append_assoc]
          exact List.prefix_append _ _
        exact (hw' q hqps).mono_left hpref.wordCylinder_subset
  obtain ⟨w, hwpos, hw⟩ := hlist (allBoolWords K)
  refine ⟨w, hwpos, fun x hx hxC ↦ ?_⟩
  let p : List Bool := List.ofFn (fun i : Fin K ↦ x i.1)
  have hp_mem : p ∈ allBoolWords K := mem_allBoolWords_of_length (by simp [p])
  have hx_cyl : x ∈ PiNat.wordCylinder (p ++ w) := by
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    rcases lt_or_ge i K with hlt | hge
    · have hltp : i < p.length := by simpa [p] using hlt
      rw [List.getElem_append_left hltp]
      simp [p]
    · have hplen : p.length = K := by simp [p]
      have hgep : p.length ≤ i := hplen ▸ hge
      have hiw : i - K < w.length := by simp [p] at hi; omega
      rw [List.getElem_append_right hgep]
      simpa [hplen, Nat.add_sub_cancel' hge] using hx ⟨i - K, hiw⟩
  exact Set.disjoint_left.mp (hw p hp_mem) hx_cyl hxC

/-- Unique interval index `a` satisfying `u a ≤ n < u (a + 1)` for strictly increasing `u` with
`u 0 = 0`. -/
private noncomputable def intervalIdx (u : ℕ → ℕ) (hu : StrictMono u) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hu.id_le _)⟩ : ∃ a, n < u (a + 1))

private lemma intervalIdx_spec (u : ℕ → ℕ) (hu : StrictMono u) (hu0 : u 0 = 0) (n : ℕ) :
    u (intervalIdx u hu n) ≤ n ∧ n < u (intervalIdx u hu n + 1) := by
  classical
  have hex : ∃ a, n < u (a + 1) := ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hu.id_le _)⟩
  have hlt : n < u (intervalIdx u hu n + 1) := Nat.find_spec hex
  refine ⟨?_, hlt⟩
  rcases eq_or_ne (intervalIdx u hu n) 0 with h0 | h0
  · rw [h0, hu0]
    exact Nat.zero_le n
  · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin := Nat.find_min hex (ha ▸ Nat.lt_succ_self a)
    rw [ha]
    exact le_of_not_gt hmin

private lemma intervalIdx_eq_iff (u : ℕ → ℕ) (hu : StrictMono u) (hu0 : u 0 = 0) {n a : ℕ} :
    intervalIdx u hu n = a ↔ u a ≤ n ∧ n < u (a + 1) := by
  refine ⟨fun h ↦ h ▸ intervalIdx_spec u hu hu0 n, fun ⟨hle, hlt⟩ ↦ ?_⟩
  obtain ⟨hle', hlt'⟩ := intervalIdx_spec u hu hu0 n
  rcases lt_trichotomy (intervalIdx u hu n) a with h1 | h1 | h1
  · exact False.elim (not_le_of_gt hlt' ((hu.monotone (Nat.succ_le_of_lt h1)).trans hle))
  · exact h1
  · exact False.elim (not_le_of_gt hlt ((hu.monotone (Nat.succ_le_of_lt h1)).trans hle'))

/-- Interval-avoidance witness `(k, y)` for a single meager subset `M ⊆ (ℕ → Bool)`. -/
private lemma exists_interval_avoiding_cantor {M : Set (ℕ → Bool)} (hM : IsMeagre M) :
    ∃ (k : ℕ → ℕ) (y : ℕ → Bool), StrictMono k ∧ k 0 = 0 ∧
      ∀ x : ℕ → Bool,
        (∃ᶠ m in atTop, ∀ n ∈ Ico (k m) (k (m + 1)), x n = y n) → x ∉ M := by
  classical
  obtain ⟨S, hSnd, hScnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  have hex_tower : ∃ C : ℕ → Set (ℕ → Bool),
      (∀ m, IsClosed (C m) ∧ IsNowhereDense (C m)) ∧ Monotone C ∧ M ⊆ ⋃ m, C m := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, monotone_const, ?_⟩
      simpa using hsub
    · obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hne
      let C : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ j ∈ Finset.range (m + 1), closure (g j)
      refine ⟨C, fun m ↦ ⟨(Finset.range (m + 1)).finite_toSet.isClosed_biUnion fun j _ ↦
          isClosed_closure,
        IsNowhereDense.biUnion fun j _ ↦ (hSnd _ ⟨j, rfl⟩).closure⟩,
        fun m₁ m₂ hm ↦ biUnion_mono (Finset.range_mono (Nat.succ_le_succ hm)) fun _ _ ↦ Subset.rfl,
        fun x hx ↦ ?_⟩
      obtain ⟨_, ⟨j, rfl⟩, hxj⟩ := mem_sUnion.mp (hsub hx)
      exact mem_iUnion.mpr ⟨j, mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self j))
        (subset_closure hxj)⟩
  obtain ⟨C, hC, hC_mono, hMC⟩ := hex_tower
  choose w hw_pos hw_avoid using fun m K ↦
    exists_word_avoiding_closed_nowhereDense (hC m).1 (hC m).2 K
  let k : ℕ → ℕ := Nat.rec 0 (fun m km ↦ km + (w m km).length)
  have hk0 : k 0 = 0 := rfl
  have hk_succ : ∀ m, k (m + 1) = k m + (w m (k m)).length := fun _ ↦ rfl
  have hk_strict : StrictMono k := strictMono_nat_of_lt_succ fun m ↦ by
    rw [hk_succ]
    exact Nat.lt_add_of_pos_right (hw_pos m (k m))
  let y : ℕ → Bool := fun n ↦
    let m := intervalIdx k hk_strict n
    if h : n - k m < (w m (k m)).length then (w m (k m))[n - k m] else false
  refine ⟨k, y, hk_strict, hk0, fun x hfreq hxM ↦ ?_⟩
  obtain ⟨m₀, hxm₀⟩ := mem_iUnion.mp (hMC hxM)
  obtain ⟨m, hm₀, hx_eq⟩ := (frequently_atTop.mp hfreq) m₀
  have hx_not_Cm : x ∉ C m := hw_avoid m (k m) x fun j ↦ by
    have hn_mem : k m + j.1 ∈ Ico (k m) (k (m + 1)) := by
      rw [mem_Ico, hk_succ]
      exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left j.2 _⟩
    have hm_idx : intervalIdx k hk_strict (k m + j.1) = m :=
      (intervalIdx_eq_iff k hk_strict hk0).mpr hn_mem
    rw [hx_eq (k m + j.1) hn_mem]
    dsimp only [y]
    rw [hm_idx]
    have hsub_eq : k m + j.1 - k m = j.1 := Nat.add_sub_cancel_left (k m) j.1
    simp [hsub_eq, j.2]
  exact hx_not_Cm (hC_mono hm₀ hxm₀)

/-- Greedy pigeonhole slalom state on block `t` after `r` steps: `(claimed_indices, word_map)`. -/
private noncomputable def slalomState (G : ℕ → ℕ) (t : ℕ) : ℕ → Finset ℕ × (ℕ → List Bool)
  | 0 => (∅, fun _ ↦ [])
  | r + 1 =>
    let st := slalomState G t r
    match Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) with
    | some (t', L) =>
      if h : t' = t ∧ ∃ p ∈ L, p.1 ∉ st.1 then
        let p := h.2.choose
        (insert p.1 st.1, Function.update st.2 p.1 p.2)
      else st
    | none => st

private lemma card_slalomState_le (G : ℕ → ℕ) (t r : ℕ) :
    (slalomState G t r).1.card ≤ r := by
  induction r with
  | zero => simp [slalomState]
  | succ r ih =>
    dsimp only [slalomState]
    cases Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) with
    | none => exact ih.trans (Nat.le_succ r)
    | some val =>
      rcases val with ⟨t', L⟩
      dsimp only
      split_ifs with h
      · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
      · exact ih.trans (Nat.le_succ r)

private lemma subset_slalomState_succ (G : ℕ → ℕ) (t r : ℕ) :
    (slalomState G t r).1 ⊆ (slalomState G t (r + 1)).1 := by
  dsimp only [slalomState]
  cases Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) with
  | none => exact Subset.rfl
  | some val =>
    rcases val with ⟨t', L⟩
    dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Subset.rfl

private lemma subset_slalomState_of_le (G : ℕ → ℕ) (t : ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    (slalomState G t r₁).1 ⊆ (slalomState G t r₂).1 := by
  induction r₂, hle using Nat.le_induction with
  | base => exact Subset.rfl
  | succ r _ ih => exact ih.trans (subset_slalomState_succ G t r)

private lemma slalomState_snd_eq_of_mem (G : ℕ → ℕ) (t : ℕ) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) {a : ℕ}
    (ha : a ∈ (slalomState G t r₁).1) :
    (slalomState G t r₂).2 a = (slalomState G t r₁).2 a := by
  induction r₂, hle using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    have har : a ∈ (slalomState G t r).1 := subset_slalomState_of_le G t hr ha
    dsimp only [slalomState]
    cases Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) with
    | none => exact ih
    | some val =>
      rcases val with ⟨t', L⟩
      dsimp only
      split_ifs with h
      · have hne : h.2.choose.1 ≠ a := fun heq ↦ h.2.choose_spec.2 (heq ▸ har)
        dsimp only
        rw [Function.update_of_ne hne.symm]
        exact ih
      · exact ih

private lemma slalomState_hit (G : ℕ → ℕ) {t r : ℕ} {L : List (ℕ × List Bool)}
    (hrt : r ≤ t) (hlen : t + 1 ≤ L.length) (hnodup : (L.map Prod.fst).Nodup)
    (hdec : Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) = some (t, L)) :
    ∃ p ∈ L, (slalomState G t (t + 1)).2 p.1 = p.2 := by
  have hex : ∃ p ∈ L, p.1 ∉ (slalomState G t r).1 := by
    by_contra! hall
    have hsub : (L.map Prod.fst).toFinset ⊆ (slalomState G t r).1 := by
      intro a ha
      obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact hall p hpL
    have hcard1 : (L.map Prod.fst).toFinset.card = L.length := by
      rw [List.toFinset_card_of_nodup hnodup, List.length_map]
    have hcard2 : (L.map Prod.fst).toFinset.card ≤ r :=
      (Finset.card_le_card hsub).trans (card_slalomState_le G t r)
    omega
  have hcond : t = t ∧ ∃ p ∈ L, p.1 ∉ (slalomState G t r).1 := ⟨rfl, hex⟩
  let p := hcond.2.choose
  have hpL : p ∈ L := hcond.2.choose_spec.1
  have hstep : slalomState G t (r + 1) =
      (insert p.1 (slalomState G t r).1, Function.update (slalomState G t r).2 p.1 p.2) := by
    simp [slalomState, hdec, hex, p]
  have hp_mem : p.1 ∈ (slalomState G t (r + 1)).1 := by
    rw [hstep]; exact Finset.mem_insert_self _ _
  have hp_val : (slalomState G t (r + 1)).2 p.1 = p.2 := by
    rw [hstep]; simp
  refine ⟨p, hpL, ?_⟩
  rw [slalomState_snd_eq_of_mem G t (Nat.succ_le_succ hrt) hp_mem, hp_val]

end BartoszynskiHelpers

section BartoszynskiMain

/-- The set of cardinalities of eventually-different families in `ℕ → ℕ` is bounded below. -/
theorem bddBelow_setOf_card_isEventuallyDifferentFamily :
    BddBelow {#F | (F : Set (ℕ → ℕ)) (_ : Topology.IsEventuallyDifferentFamily F)} :=
  OrderBot.bddBelow _

/-- The set of cardinalities of eventually-different families in `ℕ → ℕ` is nonempty (witnessed by
`Set.univ`). -/
theorem nonempty_setOf_card_isEventuallyDifferentFamily :
    ({#F | (F : Set (ℕ → ℕ)) (_ : Topology.IsEventuallyDifferentFamily F)} :
      Set Cardinal.{0}).Nonempty :=
  ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, Topology.isEventuallyDifferentFamily_univ, rfl⟩

/-- **Bartoszyński's Theorem (1987)**: the covering number of the meager ideal
$\mathrm{cov}(\mathcal{M})$ equals the minimum cardinality of an eventually-different family in
Baire space $\mathbb{N} \to \mathbb{N}$. -/
theorem covMeager_eq_sInf_isEventuallyDifferentFamily :
    covMeager = sInf {#F | (F : Set (ℕ → ℕ)) (_ : Topology.IsEventuallyDifferentFamily F)} := by
  let S : Set Cardinal.{0} :=
    {#F | (F : Set (ℕ → ℕ)) (_ : Topology.IsEventuallyDifferentFamily F)}
  let κ : Cardinal.{0} := sInf S
  have hκ_le_dom : κ ≤ dominatingNumber := by
    obtain ⟨D, hD, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
    exact (csInf_le (OrderBot.bddBelow S) ⟨D, hD.isEventuallyDifferentFamily, rfl⟩).trans_eq hcard
  refine le_antisymm ?_ ?_
  · refine le_csInf nonempty_setOf_card_isEventuallyDifferentFamily ?_
    rintro _ ⟨F, hF, rfl⟩
    by_contra! hlt
    let φ : (ℕ → ℕ) → Set (ℕ → ℕ) := fun f ↦ {g : ℕ → ℕ | ∀ᶠ n in atTop, f n ≠ g n}
    have hne_univ : ⋃₀ (φ '' F) ≠ Set.univ :=
      (lt_covMeager_iff_baire.mp (mk_image_le.trans_lt hlt)) (φ '' F) le_rfl
        (by rintro _ ⟨f, -, rfl⟩; exact isMeagre_eventually_ne_baire f)
    refine hne_univ (eq_univ_of_forall fun g ↦ ?_)
    obtain ⟨f, hfF, hfg⟩ := Topology.isEventuallyDifferentFamily_iff.mp hF g
    exact mem_sUnion.mpr ⟨φ f, ⟨f, hfF, rfl⟩, hfg⟩
  · by_contra! hlt
    obtain ⟨𝒰, hM, hcov⟩ : ∃ 𝒰 : Set (Set (ℕ → Bool)),
        #𝒰 < κ ∧ (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ := by
      by_contra! hall
      have hcov_lt : covMeager < covMeager := lt_covMeager_iff_cantor.mpr fun 𝒰 hle hM hcov ↦
        hall 𝒰 (hle.trans_lt hlt) hM hcov
      exact lt_irrefl _ hcov_lt
    rcases hcov with ⟨hM, hcov⟩
    rename_i h𝒰_lt
    classical
    let I : Type := 𝒰
    have hI_lt_κ : #I < κ := h𝒰_lt
    have hI_lt_dom : #I < dominatingNumber := hI_lt_κ.trans_le hκ_le_dom
    choose k y hk_strict hk0 hy_avoid using fun i : I ↦
      exists_interval_avoiding_cantor (hM i.1 i.2)
    let f₁ : I → ℕ → ℕ := fun i n ↦
      let hex : ∃ m, n ≤ k i m := ⟨n, (hk_strict i).id_le n⟩
      k i (Nat.find hex + 1)
    obtain ⟨u, hu_strict, hu0, hu_dom⟩ :=
      exists_strictMono_interval_dominating (ℱ := range f₁) (mk_range_le.trans_lt hI_lt_dom)
    let J : I → Set ℕ := fun i ↦ {a : ℕ | ∃ m : ℕ, u a ≤ k i m ∧ k i (m + 1) ≤ u (a + 1)}
    have hJ_freq : ∀ i : I, ∃ᶠ a in atTop, a ∈ J i := by
      intro i
      refine (hu_dom (f₁ i) ⟨i, rfl⟩).mono fun a ha ↦ ?_
      have hex : ∃ m, u a ≤ k i m := ⟨u a, (hk_strict i).id_le (u a)⟩
      exact ⟨Nat.find hex, Nat.find_spec hex, ha⟩
    have hJ_inf : ∀ i : I, (Set.ofPred (· ∈ J i)).Infinite := by
      intro i
      rw [Set.infinite_iff_exists_gt]
      intro m
      obtain ⟨a, ha_ge, haJ⟩ := (frequently_atTop.mp (hJ_freq i)) (m + 1)
      exact ⟨a, haJ, ha_ge⟩
    let f₂ : I → ℕ → ℕ := fun i n ↦ Nat.nth (· ∈ J i) (2 * n + 1) + 1
    obtain ⟨b, hb_strict, hb0, hb_dom⟩ :=
      exists_strictMono_interval_dominating (ℱ := range f₂) (mk_range_le.trans_lt hI_lt_dom)
    let K : I → Set ℕ := fun i ↦ {t : ℕ | Nat.nth (· ∈ J i) (2 * b t + 1) + 1 ≤ b (t + 1)}
    have hK_ex : ∀ (i : I) (r : ℕ), ∃ t, r ≤ t ∧ t ∈ K i := fun i r ↦
      (frequently_atTop.mp (hb_dom (f₂ i) ⟨i, rfl⟩)) r
    let wordAt : I → ℕ → List Bool := fun i a ↦
      List.ofFn (fun l : Fin (u (a + 1) - u a) ↦ y i (u a + l.1))
    let pkt : I → ℕ → ℕ × List (ℕ × List Bool) := fun i r ↦
      let t := Nat.find (hK_ex i r)
      (t, List.ofFn (fun j : Fin (t + 1) ↦
        let a := Nat.nth (· ∈ J i) (b t + j.1)
        (a, wordAt i a)))
    let F : I → ℕ → ℕ := fun i r ↦ Encodable.encode (pkt i r)
    have hnot_ed : ¬ Topology.IsEventuallyDifferentFamily (range F) := by
      intro hed
      exact not_le_of_gt (mk_range_le.trans_lt hI_lt_κ)
        (csInf_le (OrderBot.bddBelow S) ⟨range F, hed, rfl⟩)
    obtain ⟨G, hG⟩ := Topology.not_isEventuallyDifferentFamily_iff.mp hnot_ed
    let x : ℕ → Bool := fun n ↦
      let a := intervalIdx u hu_strict n
      let t := intervalIdx b hb_strict a
      let w := (slalomState G t (t + 1)).2 a
      if h : n - u a < w.length then w[n - u a] else false
    have hx_not_mem : ∀ i : I, x ∉ i.1 := by
      intro i
      refine hy_avoid i x ?_
      rw [frequently_atTop]
      intro m₀
      obtain ⟨r, hr_ge, hFG⟩ :=
        (frequently_atTop.mp (hG (F i) ⟨i, rfl⟩)) (k i m₀ + 1)
      let t := Nat.find (hK_ex i r)
      have hspec_t : r ≤ t ∧ t ∈ K i := Nat.find_spec (hK_ex i r)
      have hrt : r ≤ t := hspec_t.1
      have htK : Nat.nth (· ∈ J i) (2 * b t + 1) + 1 ≤ b (t + 1) := hspec_t.2
      let L : List (ℕ × List Bool) := List.ofFn (fun j : Fin (t + 1) ↦
        let a := Nat.nth (· ∈ J i) (b t + j.1)
        (a, wordAt i a))
      have hdec : Encodable.decode (α := ℕ × List (ℕ × List Bool)) (G r) = some (t, L) := by
        rw [← hFG]
        exact Encodable.encodek (pkt i r)
      have hnodup : (L.map Prod.fst).Nodup := by
        have hmap : L.map Prod.fst =
            List.ofFn (fun j : Fin (t + 1) ↦ Nat.nth (· ∈ J i) (b t + j.1)) := by
          simp only [L, List.map_ofFn]
          rfl
        rw [hmap, List.nodup_ofFn]
        intro j₁ j₂ h_eq
        have hinj := (Nat.nth_strictMono (hJ_inf i)).injective h_eq
        ext
        omega
      obtain ⟨p, hpL, hslot⟩ := slalomState_hit G hrt (by simp [L]) hnodup hdec
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hpL
      let a := Nat.nth (· ∈ J i) (b t + j.1)
      change (slalomState G t (t + 1)).2 a = wordAt i a at hslot
      have haJ : a ∈ J i := Nat.nth_mem_of_infinite (hJ_inf i) (b t + j.1)
      have ha_ge_bt : b t ≤ a :=
        (Nat.le_add_right (b t) j.1).trans ((Nat.nth_strictMono (hJ_inf i)).id_le _)
      have ha_lt_bt1 : a < b (t + 1) := by
        have hj_le : j.1 ≤ b t := (Nat.lt_succ_iff.mp j.2).trans (hb_strict.id_le t)
        have hnth_lt : a < Nat.nth (· ∈ J i) (2 * b t + 1) :=
          Nat.nth_strictMono (hJ_inf i) (by omega)
        omega
      have ht_idx : intervalIdx b hb_strict a = t :=
        (intervalIdx_eq_iff b hb_strict hb0).mpr ⟨ha_ge_bt, ha_lt_bt1⟩
      obtain ⟨m, hua_km, hkm1_ua1⟩ := haJ
      have hm_ge : m₀ ≤ m := by
        have hgt : k i m₀ < k i m :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hr_ge
            ((hrt.trans (hb_strict.id_le t)).trans (ha_ge_bt.trans (hu_strict.id_le a)))) hua_km
        exact le_of_lt ((hk_strict i).lt_iff_lt.mp hgt)
      refine ⟨m, hm_ge, fun n hn ↦ ?_⟩
      have hn_u : n ∈ Ico (u a) (u (a + 1)) :=
        ⟨hua_km.trans hn.1, hn.2.trans_le hkm1_ua1⟩
      have ha_idx : intervalIdx u hu_strict n = a :=
        (intervalIdx_eq_iff u hu_strict hu0).mpr hn_u
      have hlen_lt : n - u a < u (a + 1) - u a := by
        have h1 : u a ≤ n := hn_u.1
        have h2 : n < u (a + 1) := hn_u.2
        omega
      dsimp only [x]
      rw [ha_idx, ht_idx, hslot]
      simp [wordAt, hlen_lt, Nat.add_sub_cancel' hn_u.1]
    obtain ⟨M₀, hM₀𝒰, hxM₀⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x)
    exact hx_not_mem ⟨M₀, hM₀𝒰⟩ hxM₀

/-- Every eventually-different family `F ⊆ (ℕ → ℕ)` has cardinality at least `covMeager`. -/
theorem covMeager_le_of_isEventuallyDifferentFamily {F : Set (ℕ → ℕ)}
    (hF : Topology.IsEventuallyDifferentFamily F) : covMeager ≤ #F := by
  rw [covMeager_eq_sInf_isEventuallyDifferentFamily]
  exact csInf_le bddBelow_setOf_card_isEventuallyDifferentFamily ⟨F, hF, rfl⟩

/-- Attainment of Bartoszyński's characterization: there exists an eventually-different family
`F ⊆ (ℕ → ℕ)` of cardinality `#F = covMeager`. -/
theorem exists_isEventuallyDifferentFamily_card_eq_covMeager :
    ∃ F : Set (ℕ → ℕ), Topology.IsEventuallyDifferentFamily F ∧ #F = covMeager := by
  obtain ⟨F, hF, hcard⟩ := csInf_mem nonempty_setOf_card_isEventuallyDifferentFamily
  exact ⟨F, hF, hcard.trans covMeager_eq_sInf_isEventuallyDifferentFamily.symm⟩

/-- Threshold characterization of `covMeager` via eventually-different families: `κ < covMeager`
if and only if no subset `F ⊆ (ℕ → ℕ)` with `#F ≤ κ` is an eventually-different family. -/
theorem lt_covMeager_iff_not_isEventuallyDifferentFamily {κ : Cardinal.{0}} :
    κ < covMeager ↔ ∀ F : Set (ℕ → ℕ), #F ≤ κ → ¬ Topology.IsEventuallyDifferentFamily F := by
  refine ⟨fun hlt F hle hF ↦
    not_le_of_gt hlt ((covMeager_le_of_isEventuallyDifferentFamily hF).trans hle), fun h ↦ ?_⟩
  by_contra! hle
  obtain ⟨F, hF, hcard⟩ := exists_isEventuallyDifferentFamily_card_eq_covMeager
  exact h F (hcard ▸ hle) hF

/-- Any family `F ⊆ (ℕ → ℕ)` with `#F < covMeager` fails to be an eventually-different family. -/
theorem not_isEventuallyDifferentFamily_of_card_lt_covMeager {F : Set (ℕ → ℕ)}
    (hF : #F < covMeager) : ¬ Topology.IsEventuallyDifferentFamily F :=
  (lt_covMeager_iff_not_isEventuallyDifferentFamily.mp hF) F le_rfl

/-- **Guessing below $\mathrm{cov}(\mathcal{M})$**: for every family `F ⊆ (ℕ → ℕ)` with
`#F < covMeager`, there exists a single sequence `g : ℕ → ℕ` agreeing infinitely often with every
`f ∈ F`. -/
theorem exists_frequently_eq_of_card_lt_covMeager {F : Set (ℕ → ℕ)} (hF : #F < covMeager) :
    ∃ g : ℕ → ℕ, ∀ f ∈ F, ∃ᶠ n in atTop, f n = g n :=
  Topology.not_isEventuallyDifferentFamily_iff.mp
    (not_isEventuallyDifferentFamily_of_card_lt_covMeager hF)

/-- **Cichoń-diagram inequality $\mathrm{cov}(\mathcal{M}) \le \mathfrak{d}$**: the covering number
of the meager ideal is bounded above by the dominating number. -/
theorem covMeager_le_dominatingNumber : covMeager ≤ dominatingNumber := by
  obtain ⟨D, hD, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
  exact (covMeager_le_of_isEventuallyDifferentFamily hD.isEventuallyDifferentFamily).trans_eq hcard

/-- Joint consistency and non-vacuity corollary under `Cardinal.MartinsAxiomFull.{0}` and
`¬ Cardinal.ContinuumHypothesis`: both `covMeager` and `dominatingNumber` strictly exceed `ℵ₁`,
`covMeager ≤ dominatingNumber`, and `MartinsAxiomBelow dominatingNumber` holds. -/
theorem MartinsAxiomFull.aleph_one_lt_covMeager_and_dominatingNumber
    (hma : MartinsAxiomFull.{0}) (hnc : ¬ ContinuumHypothesis) :
    Cardinal.aleph 1 < covMeager ∧
      covMeager ≤ dominatingNumber ∧
      Cardinal.aleph 1 < dominatingNumber ∧
      MartinsAxiomBelow dominatingNumber := by
  have hma1 : MartinsAxiom (Cardinal.aleph 1 : Cardinal.{0}) :=
    hma.martinsAxiom_aleph_one_of_not_continuumHypothesis hnc
  exact ⟨hma1.lt_covMeager, covMeager_le_dominatingNumber,
    hma1.aleph_one_lt_dominatingNumber, hma.martinsAxiomBelow_dominatingNumber⟩

end BartoszynskiMain
end Cardinal
end

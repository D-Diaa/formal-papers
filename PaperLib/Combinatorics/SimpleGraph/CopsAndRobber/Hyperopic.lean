module

public import PaperLib.Combinatorics.SimpleGraph.CopsAndRobber.Basic

/-!
# Hyperopic Cops and Robber, Guardability, Complete Graphs, and Trees

This module develops the imperfect-information pursuit-evasion game of **Hyperopic Cops and Robber**
on undirected simple graphs `SimpleGraph V`, introduced by Bonato, Clarke, Cox, Finbow, Mc Inerney,
and Messinger (2018), with all results proved under standard Lean axioms:

1. **Common neighborhoods and hyperopic belief transitions**:
   `PaperLib.SimpleGraph.commonNeighborSet` (the visibility-obstruction set $\bigcap_i N_G(c_i)$ of
   a cop placement `c`) and `PaperLib.SimpleGraph.hyperopicStepBelief` (updated invisible belief
   after a cop transition `c → c'`).
2. **Hyperopic capture, strategies, and hyperopic cop number**:
   `PaperLib.SimpleGraph.HyperopicCapturesFrom`, `PaperLib.SimpleGraph.IsHyperopicCopWin`,
   `PaperLib.SimpleGraph.hyperopicCopNumber` ($c_H(G)$), bounded-round capture
   `PaperLib.SimpleGraph.HyperopicCapturesIn`, observation-history strategies
   `PaperLib.SimpleGraph.HyperopicCopStrategy`, evasion invariants, and
   `PaperLib.SimpleGraph.classicalCopNumber_le_hyperopicCopNumber` ($c(G) \le c_H(G)$).
3. **Hyperopic guardability**: `PaperLib.SimpleGraph.IsHyperopicGuardingSet`,
   `PaperLib.SimpleGraph.HyperopicReachesGuard`, and `PaperLib.SimpleGraph.IsHyperopicGuardable`,
   bridging to hyperopic winning strategies and classical guardability.
4. **Complete graphs, cycles, and trees (Bonato et al. 2018)**: exact formula
   `PaperLib.SimpleGraph.hyperopicCopNumber_top` ($c_H(K_n) = \lceil n / 2 \rceil$), cycle lower
   bound `PaperLib.SimpleGraph.two_le_hyperopicCopNumber_of_not_isAcyclic`, and tree
   characterization `PaperLib.SimpleGraph.hyperopicCopNumber_eq_one_iff_isTree` ($c_H(G) = 1 \iff G$
   is a tree for finite nonempty $G$).

## Main definitions

- `PaperLib.SimpleGraph.commonNeighborSet`, `PaperLib.SimpleGraph.hyperopicStepBelief`
- `PaperLib.SimpleGraph.HyperopicCapturesFrom`, `PaperLib.SimpleGraph.IsHyperopicCopWin`,
  `PaperLib.SimpleGraph.hyperopicCopNumber`, `PaperLib.SimpleGraph.HyperopicCapturesIn`,
  `PaperLib.SimpleGraph.HyperopicCopStrategy`, `PaperLib.SimpleGraph.HyperopicCopStrategy.Wins`
- `PaperLib.SimpleGraph.IsHyperopicGuardingSet`, `PaperLib.SimpleGraph.HyperopicReachesGuard`,
  `PaperLib.SimpleGraph.IsHyperopicGuardable`

## Main results

- `PaperLib.SimpleGraph.classicalCopNumber_le_hyperopicCopNumber`,
  `PaperLib.SimpleGraph.lt_hyperopicCopNumber_of_invariant`
- `PaperLib.SimpleGraph.IsHyperopicCopWin.exists_winning_strategy`,
  `PaperLib.SimpleGraph.IsHyperopicGuardable.isHyperopicCopWin_of_univ`,
  `PaperLib.SimpleGraph.not_isHyperopicGuardable_of_invariant`
- `PaperLib.SimpleGraph.hyperopicCopNumber_top`,
  `PaperLib.SimpleGraph.hyperopicCopNumber_completeGraph`,
  `PaperLib.SimpleGraph.two_le_hyperopicCopNumber_of_not_isAcyclic`,
  `PaperLib.SimpleGraph.IsTree.hyperopicCopNumber_eq_one`,
  `PaperLib.SimpleGraph.hyperopicCopNumber_eq_one_iff_isTree`,
  `PaperLib.SimpleGraph.hyperopicCopNumber_pathGraph`

## References

- M. Aigner and M. Fromme, *A game of cops and robbers*, Discrete Appl. Math. **8** (1984), no. 1,
  1–12, doi:10.1016/0166-218x(84)90073-8.
- A. Bonato and R. Nowakowski, *The Game of Cops and Robbers on Graphs*, Student Mathematical
  Library, vol. 61, American Mathematical Society, 2011, doi:10.1090/stml/061.
- A. Bonato, N. E. Clarke, D. Cox, S. Finbow, F. Mc Inerney, and M.-E. Messinger, *Hyperopic Cops
  and Robbers*, Theoret. Comput. Sci. **794** (2018), 59–68, doi:10.1016/j.tcs.2018.10.004.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Common Neighborhoods and Hyperopic Belief Transitions -/

section BeliefModel
variable {V W : Type*}

/-- The common open neighborhood $\bigcap_{i < k} N_G(c(i))$ of a `k`-cop placement `c` in `G`:
a robber at `r ∉ Set.range c` is invisible to the cops if and only if `r ∈ commonNeighborSet G c`.
When `k = 0`, the empty intersection is `Set.univ`. -/
@[expose] def commonNeighborSet (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) : Set V :=
  {r : V | ∀ i : Fin k, G.Adj (c i) r}

/-- Definitional unfolding of `PaperLib.SimpleGraph.commonNeighborSet`. -/
lemma commonNeighborSet_def (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) :
    commonNeighborSet G c = {r : V | ∀ i : Fin k, G.Adj (c i) r} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.commonNeighborSet`. -/
@[grind =]
theorem mem_commonNeighborSet_iff {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V} :
    r ∈ commonNeighborSet G c ↔ ∀ i : Fin k, G.Adj (c i) r := .rfl

/-- Zero cops see no vertex: their common neighborhood is all of `Set.univ`. -/
@[simp]
theorem commonNeighborSet_zero (G : SimpleGraph V) (c : Fin 0 → V) :
    commonNeighborSet G c = Set.univ := by
  ext r
  simp only [mem_commonNeighborSet_iff, Set.mem_univ, IsEmpty.forall_iff]

/-- Every vertex in `commonNeighborSet G c` lies outside `Set.range c` by irreflexivity. -/
theorem commonNeighborSet_disjoint_range (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) :
    Disjoint (commonNeighborSet G c) (Set.range c) := by
  rw [Set.disjoint_left]
  rintro r hr ⟨i, rfl⟩
  exact G.loopless.irrefl (c i) (hr i)

/-- A vertex occupied by a cop cannot lie in the common open neighborhood. -/
theorem notMem_commonNeighborSet_of_mem_range {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {r : V}
    (hr : r ∈ Set.range c) : r ∉ commonNeighborSet G c :=
  (commonNeighborSet_disjoint_range G c).notMem_of_mem_right hr

/-- The common neighborhood of `c` is a subset of each cop's open neighborhood. -/
theorem commonNeighborSet_subset_neighborSet (G : SimpleGraph V) {k : ℕ} (c : Fin k → V)
    (i : Fin k) : commonNeighborSet G c ⊆ G.neighborSet (c i) :=
  fun _ hr ↦ hr i

/-- Enlarging the set of occupied vertices shrinks the common neighborhood. -/
theorem commonNeighborSet_anti_range {G : SimpleGraph V} {k₁ k₂ : ℕ}
    {c₁ : Fin k₁ → V} {c₂ : Fin k₂ → V} (hsub : Set.range c₁ ⊆ Set.range c₂) :
    commonNeighborSet G c₂ ⊆ commonNeighborSet G c₁ := by
  intro r hr i
  obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩
  exact hj ▸ hr j

/-- Graph isomorphisms map common neighborhoods equivariantly. -/
@[simp]
theorem Iso.image_commonNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    (c : Fin k → V) : φ '' commonNeighborSet G c = commonNeighborSet H (φ ∘ c) := by
  ext w
  obtain ⟨r, rfl⟩ := φ.surjective w
  simp only [Set.mem_image, PaperLib.SimpleGraph.mem_commonNeighborSet_iff, φ.injective.eq_iff,
    exists_eq_right, Function.comp_apply, φ.map_rel_iff]

/-- Graph isomorphisms preserve and reflect membership in
`PaperLib.SimpleGraph.commonNeighborSet`. -/
theorem Iso.mem_commonNeighborSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    {c : Fin k → V} {r : V} :
    φ r ∈ commonNeighborSet H (φ ∘ c) ↔ r ∈ commonNeighborSet G c := by
  rw [PaperLib.SimpleGraph.mem_commonNeighborSet_iff,
    PaperLib.SimpleGraph.mem_commonNeighborSet_iff]
  exact forall_congr' fun i ↦ φ.map_rel_iff

/-- Updated invisible belief set after the cops move to `c'` from prior belief set `B`: the set of
vertices `r' ∈ commonNeighborSet G c'` reachable by one legal robber move from some surviving
vertex `r ∈ B \ Set.range c'`. -/
@[expose] def hyperopicStepBelief (G : SimpleGraph V) {k : ℕ} (c' : Fin k → V) (B : Set V) :
    Set V :=
  {r' : V | r' ∈ commonNeighborSet G c' ∧ ∃ r ∈ B \ Set.range c', IsLegalMove G r r'}

/-- Definitional unfolding of `PaperLib.SimpleGraph.hyperopicStepBelief`. -/
lemma hyperopicStepBelief_def (G : SimpleGraph V) {k : ℕ} (c' : Fin k → V) (B : Set V) :
    hyperopicStepBelief G c' B =
      {r' : V | r' ∈ commonNeighborSet G c' ∧ ∃ r ∈ B \ Set.range c', IsLegalMove G r r'} := rfl

/-- Membership characterization for `PaperLib.SimpleGraph.hyperopicStepBelief`. -/
@[grind =]
theorem mem_hyperopicStepBelief_iff {G : SimpleGraph V} {k : ℕ} {c' : Fin k → V} {B : Set V}
    {r' : V} :
    r' ∈ hyperopicStepBelief G c' B ↔
      r' ∈ commonNeighborSet G c' ∧ ∃ r ∈ B \ Set.range c', IsLegalMove G r r' := .rfl

/-- An empty prior belief produces an empty updated invisible belief. -/
@[simp]
theorem hyperopicStepBelief_empty (G : SimpleGraph V) {k : ℕ} (c' : Fin k → V) :
    hyperopicStepBelief G c' ∅ = ∅ := by
  ext r'
  simp only [mem_hyperopicStepBelief_iff, Set.empty_sdiff, Set.mem_empty_iff_false, false_and,
    exists_false, and_false]

/-- The updated invisible belief is monotone in the prior belief set `B`. -/
theorem hyperopicStepBelief_mono {G : SimpleGraph V} {k : ℕ} (c' : Fin k → V) {B₁ B₂ : Set V}
    (hsub : B₁ ⊆ B₂) : hyperopicStepBelief G c' B₁ ⊆ hyperopicStepBelief G c' B₂ := by
  rintro r' ⟨hcn, r, ⟨hrB, hrc⟩, hrm⟩
  exact ⟨hcn, r, ⟨hsub hrB, hrc⟩, hrm⟩

/-- Every vertex in `hyperopicStepBelief G c' B` lies in `commonNeighborSet G c'`. -/
theorem hyperopicStepBelief_subset_commonNeighborSet (G : SimpleGraph V) {k : ℕ} (c' : Fin k → V)
    (B : Set V) : hyperopicStepBelief G c' B ⊆ commonNeighborSet G c' :=
  fun _ h ↦ h.1

/-- Graph isomorphisms map `PaperLib.SimpleGraph.hyperopicStepBelief` equivariantly. -/
@[simp]
theorem Iso.image_hyperopicStepBelief {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ}
    (c' : Fin k → V) (B : Set V) :
    φ '' hyperopicStepBelief G c' B = hyperopicStepBelief H (φ ∘ c') (φ '' B) := by
  ext w
  obtain ⟨r', rfl⟩ := φ.surjective w
  simp only [Set.mem_image, mem_hyperopicStepBelief_iff, φ.injective.eq_iff, exists_eq_right,
    Iso.mem_commonNeighborSet_iff φ, Set.mem_sdiff, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨hcn, r, ⟨hrB, hrc⟩, hrm⟩
    exact ⟨hcn, φ r, ⟨⟨r, hrB, rfl⟩, fun ⟨i, hi⟩ ↦ hrc ⟨i, φ.injective hi⟩⟩,
      (Iso.isLegalMove_iff φ).mpr hrm⟩
  · rintro ⟨hcn, w', ⟨⟨r, hrB, rfl⟩, hrc⟩, hrm⟩
    exact ⟨hcn, r, ⟨hrB, fun ⟨i, hi⟩ ↦ hrc ⟨i, congrArg φ hi⟩⟩, (Iso.isLegalMove_iff φ).mp hrm⟩

end BeliefModel

/-! ### Section 2: Hyperopic Capture, Strategies, and Hyperopic Cop Number -/

section HyperopicGame
variable {V W : Type*}

/-- Inductive belief-state capture relation for Hyperopic Cops and Robber on `G`:
from cop placement `c` and possible robber set `B`, `k` cops force capture if there is a legal
cop transition `c → c'` such that every uncaptured robber move `r → r'` (`r ∈ B \ Set.range c'`)
either becomes visible at `c'` (yielding capture from `{r'}`) or stays invisible (entering
`hyperopicStepBelief G c' B`, from which the cops also capture). -/
inductive HyperopicCapturesFrom (G : SimpleGraph V) {k : ℕ} : (Fin k → V) → Set V → Prop
  | step {c : Fin k → V} {B : Set V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hvis : ∀ r ∈ B \ Set.range c', ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c' → r' ∉ commonNeighborSet G c' →
        HyperopicCapturesFrom G c' {r'})
      (hinv : (hyperopicStepBelief G c' B).Nonempty →
        HyperopicCapturesFrom G c' (hyperopicStepBelief G c' B)) :
      HyperopicCapturesFrom G c B

/-- If a legal cop move `c → c'` covers the entire belief set `B`, capture succeeds immediately. -/
theorem HyperopicCapturesFrom.of_subset_range {G : SimpleGraph V} {k : ℕ} {c c' : Fin k → V}
    {B : Set V} (hmove : IsLegalCopMove G c c') (hsub : B ⊆ Set.range c') :
    HyperopicCapturesFrom G c B := by
  refine .step c' hmove ?_ ?_
  · intro r hr
    exact (hr.2 (hsub hr.1)).elim
  · rintro ⟨r', _, r, hr, _⟩
    exact (hr.2 (hsub hr.1)).elim

/-- If the current belief set `B` is already covered by `Set.range c`, the cops capture by staying
put. -/
theorem HyperopicCapturesFrom.of_subset_range_self {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {B : Set V} (hsub : B ⊆ Set.range c) : HyperopicCapturesFrom G c B :=
  .of_subset_range (IsLegalCopMove.refl G c) hsub

/-- An empty belief set is trivially captured. -/
theorem HyperopicCapturesFrom.of_empty (G : SimpleGraph V) {k : ℕ} (c : Fin k → V) :
    HyperopicCapturesFrom G c ∅ :=
  .of_subset_range_self (Set.empty_subset _)

/-- A hyperopic capture strategy from belief `B₂` also captures from any smaller belief
`B₁ ⊆ B₂`. -/
theorem HyperopicCapturesFrom.mono_belief {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {B₁ B₂ : Set V} (hsub : B₁ ⊆ B₂) (h : HyperopicCapturesFrom G c B₂) :
    HyperopicCapturesFrom G c B₁ := by
  induction h generalizing B₁ with
  | @step c B₂ c' hmove _ _ ih_vis ih_inv =>
    refine .step c' hmove ?_ ?_
    · intro r hr r' hrm hr' hr'cn
      exact ih_vis r ⟨hsub hr.1, hr.2⟩ r' hrm hr' hr'cn Set.Subset.rfl
    · intro hne
      obtain ⟨w, hw⟩ := hne
      have hw₂ : w ∈ hyperopicStepBelief G c' B₂ := hyperopicStepBelief_mono c' hsub hw
      exact ih_inv ⟨w, hw₂⟩ (hyperopicStepBelief_mono c' hsub)

/-- Adding stationary extra cops preserves `PaperLib.SimpleGraph.HyperopicCapturesFrom`. -/
theorem HyperopicCapturesFrom.of_prefix {G : SimpleGraph V} {k k' : ℕ} (hle : k ≤ k')
    {c : Fin k → V} {c₁ : Fin k' → V} {B : Set V}
    (hpre : ∀ i : Fin k, c₁ (Fin.castLE hle i) = c i) (h : HyperopicCapturesFrom G c B) :
    HyperopicCapturesFrom G c₁ B := by
  classical
  induction h generalizing c₁ with
  | @step c B c' hmove _ _ ih_vis ih_inv =>
    let c₁' : Fin k' → V := fun j ↦ if hj : j.val < k then c' ⟨j.val, hj⟩ else c₁ j
    have hpre' : ∀ i : Fin k, c₁' (Fin.castLE hle i) = c' i := fun i ↦ by simp [c₁', i.isLt]
    have hmove₁ : IsLegalCopMove G c₁ c₁' := fun j ↦ by
      by_cases hj : j.val < k
      · have hcj : c₁ j = c ⟨j.val, hj⟩ := hpre ⟨j.val, hj⟩
        simpa [c₁', hj, hcj] using hmove ⟨j.val, hj⟩
      · simp [c₁', hj]
    have hsub : Set.range c' ⊆ Set.range c₁' := fun _ ⟨i, hi⟩ ↦ ⟨Fin.castLE hle i, hi ▸ hpre' i⟩
    have hcn : commonNeighborSet G c₁' ⊆ commonNeighborSet G c' :=
      commonNeighborSet_anti_range hsub
    refine .step c₁' hmove₁ ?_ ?_
    · intro r hr r' hrm hr' _
      have hr_old : r ∈ B \ Set.range c' := ⟨hr.1, fun hmem ↦ hr.2 (hsub hmem)⟩
      by_cases hr'old : r' ∈ commonNeighborSet G c'
      · have hbel : r' ∈ hyperopicStepBelief G c' B := ⟨hr'old, r, hr_old, hrm⟩
        exact (ih_inv ⟨r', hbel⟩ hpre').mono_belief (Set.singleton_subset_iff.mpr hbel)
      · have hr'not : r' ∉ Set.range c' := fun hmem ↦ hr' (hsub hmem)
        exact ih_vis r hr_old r' hrm hr'not hr'old hpre'
    · intro hne
      obtain ⟨w, hw⟩ := hne
      have hw' : w ∈ hyperopicStepBelief G c' B := by
        obtain ⟨hwcn, r, ⟨hrB, hrc⟩, hrm⟩ := hw
        exact ⟨hcn hwcn, r, ⟨hrB, fun hmem ↦ hrc (hsub hmem)⟩, hrm⟩
      have hbel_sub : hyperopicStepBelief G c₁' B ⊆ hyperopicStepBelief G c' B := by
        intro z ⟨hzcn, r, ⟨hrB, hrc⟩, hrm⟩
        exact ⟨hcn hzcn, r, ⟨hrB, fun hmem ↦ hrc (hsub hmem)⟩, hrm⟩
      exact (ih_inv ⟨w, hw'⟩ hpre').mono_belief hbel_sub

private lemma hyperopicCapturesFrom_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c : Fin k → V} {B : Set V} (h : HyperopicCapturesFrom G c B) :
    HyperopicCapturesFrom H (φ ∘ c) (φ '' B) := by
  induction h with
  | @step c B c' hmove _ _ ih_vis ih_inv =>
    refine .step (φ ∘ c') ((Iso.isLegalCopMove_iff φ).mpr hmove) ?_ ?_
    · rintro w ⟨⟨r, hrB, rfl⟩, hrc⟩ w' hwm hw' hw'cn
      obtain ⟨r', rfl⟩ := φ.surjective w'
      have hr_not : r ∉ Set.range c' := fun ⟨i, hi⟩ ↦ hrc ⟨i, congrArg φ hi⟩
      have hr'_not : r' ∉ Set.range c' := fun ⟨i, hi⟩ ↦ hw' ⟨i, congrArg φ hi⟩
      have hr'_ncn : r' ∉ commonNeighborSet G c' :=
        fun h ↦ hw'cn ((Iso.mem_commonNeighborSet_iff φ).mpr h)
      simpa only [Set.image_singleton] using
        ih_vis r ⟨hrB, hr_not⟩ r' ((Iso.isLegalMove_iff φ).mp hwm) hr'_not hr'_ncn
    · intro hne
      rw [← Iso.image_hyperopicStepBelief φ c' B] at hne ⊢
      obtain ⟨w, r, hr_bel, rfl⟩ := hne
      exact ih_inv ⟨r, hr_bel⟩

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HyperopicCapturesFrom`. -/
theorem Iso.hyperopicCapturesFrom_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {k : ℕ} {c : Fin k → V} {B : Set V} :
    HyperopicCapturesFrom H (φ ∘ c) (φ '' B) ↔ HyperopicCapturesFrom G c B := by
  refine ⟨fun h ↦ ?_, hyperopicCapturesFrom_map_iso φ⟩
  have h' := hyperopicCapturesFrom_map_iso φ.symm h
  have hc : φ.symm ∘ (φ ∘ c) = c := by ext i; exact φ.symm_apply_apply (c i)
  have hB : φ.symm '' (φ '' B) = B := by
    ext x; simp only [Set.mem_image, exists_exists_and_eq_and, φ.symm_apply_apply, exists_eq_right]
  rwa [hc, hB] at h'

/-- Any hyperopic winning strategy from `(c, B)` induces a classical perfect-information winning
strategy from `(c, r)` for every `r ∈ B`. -/
theorem HyperopicCapturesFrom.to_copCapturesFrom {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {B : Set V} (h : HyperopicCapturesFrom G c B) :
    ∀ r ∈ B, CopCapturesFrom G c r := by
  induction h with
  | @step c B c' hmove _ _ ih_vis ih_inv =>
    intro r hrB
    refine .step c' hmove fun hnot r' hrm ↦ ?_
    by_cases hr'range : r' ∈ Set.range c'
    · exact .of_mem_range hr'range
    · by_cases hr'cn : r' ∈ commonNeighborSet G c'
      · have hbel : r' ∈ hyperopicStepBelief G c' B := ⟨hr'cn, r, ⟨hrB, hnot⟩, hrm⟩
        exact ih_inv ⟨r', hbel⟩ r' hbel
      · exact ih_vis r ⟨hrB, hnot⟩ r' hrm hr'range hr'cn r' rfl

/-- Belief-state robber evasion invariant refuting `HyperopicCapturesFrom G c B`. -/
theorem not_hyperopicCapturesFrom_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → Set V → Prop)
    (hstep : ∀ c B, I c B → ∀ c', IsLegalCopMove G c c' →
      (B \ Set.range c').Nonempty ∧
      ((∃ r ∈ B \ Set.range c', ∃ r' : V, IsLegalMove G r r' ∧
          r' ∉ Set.range c' ∧ r' ∉ commonNeighborSet G c' ∧ I c' {r'}) ∨
       ((hyperopicStepBelief G c' B).Nonempty ∧ I c' (hyperopicStepBelief G c' B))))
    {c : Fin k → V} {B : Set V} (hI : I c B) : ¬ HyperopicCapturesFrom G c B := by
  intro hcap
  induction hcap with
  | @step c B c' hmove _ _ ih_vis ih_inv =>
    obtain ⟨_, hbranch⟩ := hstep c B hI c' hmove
    rcases hbranch with ⟨r, hr, r', hrm, hr', hr'cn, hI'⟩ | ⟨hne, hI'⟩
    · exact ih_vis r hr r' hrm hr' hr'cn hI'
    · exact ih_inv hne hI'

/-- `IsHyperopicCopWin G k` holds when `k` hyperopic cops have an initial placement `c₀` winning
against both an initially invisible robber (`B₀ = commonNeighborSet G c₀`) and every initially
visible robber `r₀`. -/
@[expose] def IsHyperopicCopWin (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c₀ : Fin k → V,
    HyperopicCapturesFrom G c₀ (commonNeighborSet G c₀) ∧
    ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
      HyperopicCapturesFrom G c₀ {r₀}

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsHyperopicCopWin`. -/
lemma isHyperopicCopWin_def (G : SimpleGraph V) (k : ℕ) :
    IsHyperopicCopWin G k = (∃ c₀ : Fin k → V,
      HyperopicCapturesFrom G c₀ (commonNeighborSet G c₀) ∧
      ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
        HyperopicCapturesFrom G c₀ {r₀}) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsHyperopicCopWin`. -/
@[grind =]
theorem isHyperopicCopWin_iff {G : SimpleGraph V} {k : ℕ} :
    IsHyperopicCopWin G k ↔ ∃ c₀ : Fin k → V,
      HyperopicCapturesFrom G c₀ (commonNeighborSet G c₀) ∧
      ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
        HyperopicCapturesFrom G c₀ {r₀} := .rfl

/-- Adding stationary extra cops preserves `PaperLib.SimpleGraph.IsHyperopicCopWin` on any nonempty
vertex type. -/
theorem IsHyperopicCopWin.mono_cops [Nonempty V] {G : SimpleGraph V} {k k' : ℕ}
    (hle : k ≤ k') (h : IsHyperopicCopWin G k) : IsHyperopicCopWin G k' := by
  obtain ⟨c₀, hinv, hvis⟩ := h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let c₁ : Fin k' → V := fun j ↦ if hj : j.val < k then c₀ ⟨j.val, hj⟩ else v₀
  have hpre : ∀ i : Fin k, c₁ (Fin.castLE hle i) = c₀ i := fun i ↦ by simp [c₁, i.isLt]
  have hsub : Set.range c₀ ⊆ Set.range c₁ := fun _ ⟨i, hi⟩ ↦ ⟨Fin.castLE hle i, hi ▸ hpre i⟩
  have hcn : commonNeighborSet G c₁ ⊆ commonNeighborSet G c₀ := commonNeighborSet_anti_range hsub
  refine ⟨c₁, (hinv.mono_belief hcn).of_prefix hle hpre, fun r₀ hr₀_rng _ ↦ ?_⟩
  by_cases hr₀_old : r₀ ∈ commonNeighborSet G c₀
  · exact (hinv.mono_belief (Set.singleton_subset_iff.mpr hr₀_old)).of_prefix hle hpre
  · exact (hvis r₀ (fun hmem ↦ hr₀_rng (hsub hmem)) hr₀_old).of_prefix hle hpre

/-- Any hyperopic `k`-cop winning strategy yields a classical `k`-cop winning strategy. -/
theorem IsHyperopicCopWin.isClassicalCopWin {G : SimpleGraph V} {k : ℕ}
    (h : IsHyperopicCopWin G k) : IsClassicalCopWin G k := by
  obtain ⟨c₀, hinv, hvis⟩ := h
  refine ⟨c₀, fun r₀ ↦ ?_⟩
  by_cases hr₀_rng : r₀ ∈ Set.range c₀
  · exact .of_mem_range hr₀_rng
  · by_cases hr₀_cn : r₀ ∈ commonNeighborSet G c₀
    · exact hinv.to_copCapturesFrom r₀ hr₀_cn
    · exact (hvis r₀ hr₀_rng hr₀_cn).to_copCapturesFrom r₀ rfl

/-- On any finite vertex type `V`, `Nat.card V` hyperopic cops win by occupying every vertex. -/
theorem isHyperopicCopWin_natCard [Finite V] (G : SimpleGraph V) :
    IsHyperopicCopWin G (Nat.card V) := by
  classical
  have := Fintype.ofFinite V
  let e : Fin (Nat.card V) ≃ V :=
    (Fin.castOrderIso (Nat.card_eq_fintype_card (α := V))).toEquiv.trans (Fintype.equivFin V).symm
  refine ⟨e, ?_, fun r₀ hr₀ ↦ (hr₀ ⟨e.symm r₀, e.apply_symm_apply r₀⟩).elim⟩
  exact .of_subset_range_self fun v _ ↦ ⟨e.symm v, e.apply_symm_apply v⟩

/-- On a nonempty vertex type, zero hyperopic cops never win. -/
theorem not_isHyperopicCopWin_zero [Nonempty V] (G : SimpleGraph V) :
    ¬ IsHyperopicCopWin G 0 :=
  fun h ↦ not_isClassicalCopWin_zero G h.isClassicalCopWin

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsHyperopicCopWin`. -/
theorem Iso.isHyperopicCopWin_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {k : ℕ} :
    IsHyperopicCopWin G k ↔ IsHyperopicCopWin H k := by
  constructor
  · rintro ⟨c₀, hinv, hvis⟩
    refine ⟨φ ∘ c₀, ?_, fun w hw_rng hw_ncn ↦ ?_⟩
    · rw [← Iso.image_commonNeighborSet φ c₀]
      exact (Iso.hyperopicCapturesFrom_iff φ).mpr hinv
    · obtain ⟨r₀, rfl⟩ := φ.surjective w
      have hr₀_rng : r₀ ∉ Set.range c₀ := fun ⟨i, hi⟩ ↦ hw_rng ⟨i, congrArg φ hi⟩
      have hr₀_ncn : r₀ ∉ commonNeighborSet G c₀ :=
        fun h ↦ hw_ncn ((Iso.mem_commonNeighborSet_iff φ).mpr h)
      simpa only [Set.image_singleton] using
        (Iso.hyperopicCapturesFrom_iff φ).mpr (hvis r₀ hr₀_rng hr₀_ncn)
  · rintro ⟨c₀, hinv, hvis⟩
    refine ⟨φ.symm ∘ c₀, ?_, fun r₀ hr₀_rng hr₀_ncn ↦ ?_⟩
    · rw [← Iso.image_commonNeighborSet φ.symm c₀]
      exact (Iso.hyperopicCapturesFrom_iff φ.symm).mpr hinv
    · have hw_rng : φ r₀ ∉ Set.range c₀ := fun ⟨i, hi⟩ ↦
        hr₀_rng ⟨i, by rw [Function.comp_apply, hi, φ.symm_apply_apply]⟩
      have hw_ncn : φ r₀ ∉ commonNeighborSet H c₀ := by
        intro h
        apply hr₀_ncn
        have := (Iso.mem_commonNeighborSet_iff φ.symm).mpr h
        simpa only [φ.symm_apply_apply] using this
      have h' := (Iso.hyperopicCapturesFrom_iff φ.symm).mpr (hvis (φ r₀) hw_rng hw_ncn)
      simpa only [Set.image_singleton, φ.symm_apply_apply] using h'

/-- Robber evasion invariant refuting `IsHyperopicCopWin G k`. -/
theorem not_isHyperopicCopWin_of_invariant {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → Set V → Prop)
    (hinit : ∀ c₀ : Fin k → V,
      ((commonNeighborSet G c₀).Nonempty ∧ I c₀ (commonNeighborSet G c₀)) ∨
      (∃ r₀ : V, r₀ ∉ Set.range c₀ ∧ r₀ ∉ commonNeighborSet G c₀ ∧ I c₀ {r₀}))
    (hstep : ∀ c B, I c B → ∀ c', IsLegalCopMove G c c' →
      (B \ Set.range c').Nonempty ∧
      ((∃ r ∈ B \ Set.range c', ∃ r' : V, IsLegalMove G r r' ∧
          r' ∉ Set.range c' ∧ r' ∉ commonNeighborSet G c' ∧ I c' {r'}) ∨
       ((hyperopicStepBelief G c' B).Nonempty ∧ I c' (hyperopicStepBelief G c' B)))) :
    ¬ IsHyperopicCopWin G k := by
  rintro ⟨c₀, hinv, hvis⟩
  rcases hinit c₀ with ⟨_, hI⟩ | ⟨r₀, hr₀_rng, hr₀_ncn, hI⟩
  · exact not_hyperopicCapturesFrom_of_invariant I hstep hI hinv
  · exact not_hyperopicCapturesFrom_of_invariant I hstep hI (hvis r₀ hr₀_rng hr₀_ncn)

/-- The hyperopic cop number `c_H(G)` of a finite simple graph `G`, defined as the least number
of cops with a winning strategy in Hyperopic Cops and Robber. -/
noncomputable def hyperopicCopNumber [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := Fintype.ofFinite V
  sInf {k : ℕ | k ≤ Fintype.card V ∧ IsHyperopicCopWin G k}

/-- Definitional unfolding of `PaperLib.SimpleGraph.hyperopicCopNumber`. -/
lemma hyperopicCopNumber_def [Finite V] (G : SimpleGraph V) :
    hyperopicCopNumber G = sInf {k : ℕ | IsHyperopicCopWin G k} := by
  let _ := Fintype.ofFinite V
  have hnat : IsHyperopicCopWin G (Fintype.card V) := by
    simpa only [Nat.card_eq_fintype_card] using isHyperopicCopWin_natCard G
  unfold hyperopicCopNumber
  refine le_antisymm ?_ ?_
  · exact Nat.sInf_le ⟨Nat.sInf_le hnat, Nat.sInf_mem (s := {k : ℕ | IsHyperopicCopWin G k})
      ⟨Fintype.card V, hnat⟩⟩
  · exact Nat.sInf_le (Nat.sInf_mem
      (s := {k : ℕ | k ≤ Fintype.card V ∧ IsHyperopicCopWin G k})
      ⟨Fintype.card V, le_rfl, hnat⟩).2

/-- On any finite vertex type, `hyperopicCopNumber G` cops have a hyperopic winning strategy. -/
theorem isHyperopicCopWin_hyperopicCopNumber [Finite V] (G : SimpleGraph V) :
    IsHyperopicCopWin G (hyperopicCopNumber G) := by
  rw [hyperopicCopNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | IsHyperopicCopWin G k})
    ⟨Nat.card V, isHyperopicCopWin_natCard G⟩

/-- If `k` hyperopic cops win on `G`, then `hyperopicCopNumber G ≤ k`. -/
theorem hyperopicCopNumber_le_of_isHyperopicCopWin [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsHyperopicCopWin G k) : hyperopicCopNumber G ≤ k := by
  rw [hyperopicCopNumber_def]
  exact Nat.sInf_le h

/-- On a finite nonempty vertex type, `hyperopicCopNumber G ≤ k` if and only if
`IsHyperopicCopWin G k`. -/
@[simp, grind =]
theorem hyperopicCopNumber_le_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ} :
    hyperopicCopNumber G ≤ k ↔ IsHyperopicCopWin G k :=
  ⟨fun hle ↦ (isHyperopicCopWin_hyperopicCopNumber G).mono_cops hle,
    hyperopicCopNumber_le_of_isHyperopicCopWin⟩

/-- On a finite nonempty vertex type, at least one hyperopic cop is always required. -/
theorem one_le_hyperopicCopNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ hyperopicCopNumber G := by
  by_contra hlt
  have h0 : hyperopicCopNumber G = 0 := by omega
  have hwin := isHyperopicCopWin_hyperopicCopNumber G
  rw [h0] at hwin
  exact not_isHyperopicCopWin_zero G hwin

/-- On an empty vertex type, the hyperopic cop number is `0`. -/
theorem hyperopicCopNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    hyperopicCopNumber G = 0 := by
  have hempty : commonNeighborSet G (Fin.elim0 : Fin 0 → V) = ∅ := Set.eq_empty_of_isEmpty _
  exact Nat.le_zero.mp (hyperopicCopNumber_le_of_isHyperopicCopWin
    ⟨Fin.elim0, hempty ▸ .of_empty G _, fun r ↦ isEmptyElim r⟩)

/-- On any finite vertex type, `hyperopicCopNumber G ≤ Nat.card V`. -/
theorem hyperopicCopNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    hyperopicCopNumber G ≤ Nat.card V :=
  hyperopicCopNumber_le_of_isHyperopicCopWin (isHyperopicCopWin_natCard G)

/-- Graph isomorphisms preserve `PaperLib.SimpleGraph.hyperopicCopNumber`. -/
theorem Iso.hyperopicCopNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : hyperopicCopNumber G = hyperopicCopNumber H := by
  simp only [hyperopicCopNumber_def, Iso.isHyperopicCopWin_iff φ]

/-- The classical cop number is at most the hyperopic cop number: `c(G) ≤ c_H(G)`. -/
theorem classicalCopNumber_le_hyperopicCopNumber [Finite V] (G : SimpleGraph V) :
    classicalCopNumber G ≤ hyperopicCopNumber G :=
  classicalCopNumber_le_of_isClassicalCopWin
    (isHyperopicCopWin_hyperopicCopNumber G).isClassicalCopWin

/-- Hyperopic robber evasion lower bound: a belief-state evasion invariant on `k` cops proves
`k < hyperopicCopNumber G` on any finite nonempty vertex type. -/
theorem lt_hyperopicCopNumber_of_invariant [Finite V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (I : (Fin k → V) → Set V → Prop)
    (hinit : ∀ c₀ : Fin k → V,
      ((commonNeighborSet G c₀).Nonempty ∧ I c₀ (commonNeighborSet G c₀)) ∨
      (∃ r₀ : V, r₀ ∉ Set.range c₀ ∧ r₀ ∉ commonNeighborSet G c₀ ∧ I c₀ {r₀}))
    (hstep : ∀ c B, I c B → ∀ c', IsLegalCopMove G c c' →
      (B \ Set.range c').Nonempty ∧
      ((∃ r ∈ B \ Set.range c', ∃ r' : V, IsLegalMove G r r' ∧
          r' ∉ Set.range c' ∧ r' ∉ commonNeighborSet G c' ∧ I c' {r'}) ∨
       ((hyperopicStepBelief G c' B).Nonempty ∧ I c' (hyperopicStepBelief G c' B)))) :
    k < hyperopicCopNumber G := by
  by_contra hle
  exact not_isHyperopicCopWin_of_invariant I hinit hstep
    (hyperopicCopNumber_le_iff.mp (Nat.not_lt.mp hle))

end HyperopicGame

/-! ### Section 3: Explicit Observation-History Hyperopic Strategies -/

section HyperopicStrategy
variable {V W : Type*}

/-- Bounded-round hyperopic capture in at most `n` cop moves from `(c, B)`. -/
inductive HyperopicCapturesIn (G : SimpleGraph V) {k : ℕ} : ℕ → (Fin k → V) → Set V → Prop
  | zero {c : Fin k → V} : HyperopicCapturesIn G 0 c ∅
  | step {n : ℕ} {c : Fin k → V} {B : Set V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hvis : ∀ r ∈ B \ Set.range c', ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c' → r' ∉ commonNeighborSet G c' →
        HyperopicCapturesIn G n c' {r'})
      (hinv : (hyperopicStepBelief G c' B).Nonempty →
        HyperopicCapturesIn G n c' (hyperopicStepBelief G c' B)) :
      HyperopicCapturesIn G (n + 1) c B

/-- Zero-round hyperopic capture holds if and only if the belief set is empty. -/
@[simp]
theorem hyperopicCapturesIn_zero_iff {G : SimpleGraph V} {k : ℕ} {c : Fin k → V} {B : Set V} :
    HyperopicCapturesIn G 0 c B ↔ B = ∅ := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .zero

/-- Bounded-round capture is monotone in the round bound `n`. -/
theorem HyperopicCapturesIn.mono {G : SimpleGraph V} {k m n : ℕ} (hmn : m ≤ n)
    {c : Fin k → V} {B : Set V} (h : HyperopicCapturesIn G m c B) :
    HyperopicCapturesIn G n c B := by
  induction h generalizing n with
  | zero =>
    cases n with
    | zero => exact .zero
    | succ n' =>
      exact .step _ (IsLegalCopMove.refl G _) (fun _ h ↦ h.1.elim) (fun ⟨_, h⟩ ↦ by simp at h)
  | @step m c B c' hmove _ _ ih_vis ih_inv =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hmn
    have hm_le : m ≤ n' + m := Nat.le_add_left m n'
    rw [show n' + (m + 1) = (n' + m) + 1 by omega]
    exact .step c' hmove
      (fun r hr r' hrm hr' hr'cn ↦ ih_vis r hr r' hrm hr' hr'cn hm_le)
      (fun hne ↦ ih_inv hne hm_le)

/-- Bounded-round capture implies inductive `HyperopicCapturesFrom`. -/
theorem HyperopicCapturesIn.to_hyperopicCapturesFrom {G : SimpleGraph V} {k n : ℕ}
    {c : Fin k → V} {B : Set V} (h : HyperopicCapturesIn G n c B) :
    HyperopicCapturesFrom G c B := by
  induction h with
  | zero => exact .of_empty G _
  | @step _ c B c' hmove _ _ ih_vis ih_inv => exact .step c' hmove ih_vis ih_inv

/-- If a belief set is already covered by `Set.range c`, $1$-round hyperopic capture holds. -/
theorem HyperopicCapturesIn.of_subset_range_self {G : SimpleGraph V} {k : ℕ} {c : Fin k → V}
    {B : Set V} (hsub : B ⊆ Set.range c) : HyperopicCapturesIn G 1 c B :=
  .step c (IsLegalCopMove.refl G c)
    (fun _ hr ↦ (hr.2 (hsub hr.1)).elim)
    (fun ⟨_, _, _, hr, _⟩ ↦ (hr.2 (hsub hr.1)).elim)

/-- On any finite graph, inductive `HyperopicCapturesFrom` admits a uniform finite round bound. -/
theorem HyperopicCapturesFrom.exists_hyperopicCapturesIn [Finite V] {G : SimpleGraph V} {k : ℕ}
    {c : Fin k → V} {B : Set V} (h : HyperopicCapturesFrom G c B) :
    ∃ n : ℕ, HyperopicCapturesIn G n c B := by
  classical
  have := Fintype.ofFinite V
  induction h with
  | @step c B c' hmove _ _ ih_vis ih_inv =>
    choose f_vis hf_vis using ih_vis
    let f_sup : V → ℕ := fun r' ↦
      if h : ∃ r ∈ B \ Set.range c', IsLegalMove G r r' ∧ r' ∉ Set.range c' ∧
          r' ∉ commonNeighborSet G c' then
        f_vis h.choose h.choose_spec.1 r' h.choose_spec.2.1 h.choose_spec.2.2.1
          h.choose_spec.2.2.2
      else 0
    let M_vis : ℕ := Finset.univ.sup f_sup
    have hM_vis : ∀ r ∈ B \ Set.range c', ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c' → r' ∉ commonNeighborSet G c' →
        HyperopicCapturesIn G M_vis c' {r'} := by
      intro r hr r' hrm hr' hr'cn
      have hex : ∃ r₀ ∈ B \ Set.range c', IsLegalMove G r₀ r' ∧ r' ∉ Set.range c' ∧
          r' ∉ commonNeighborSet G c' := ⟨r, hr, hrm, hr', hr'cn⟩
      have hle : f_sup r' ≤ M_vis := Finset.le_sup (f := f_sup) (Finset.mem_univ r')
      simp only [f_sup, hex, ↓reduceDIte] at hle
      exact (hf_vis hex.choose hex.choose_spec.1 r' hex.choose_spec.2.1
        hex.choose_spec.2.2.1 hex.choose_spec.2.2.2).mono hle
    by_cases hne : (hyperopicStepBelief G c' B).Nonempty
    · obtain ⟨n_inv, hn_inv⟩ := ih_inv hne
      let M := max M_vis n_inv
      refine ⟨M + 1, .step c' hmove ?_ ?_⟩
      · intro r hr r' hrm hr' hr'cn
        exact (hM_vis r hr r' hrm hr' hr'cn).mono (le_max_left _ _)
      · intro _
        exact hn_inv.mono (le_max_right _ _)
    · refine ⟨M_vis + 1, .step c' hmove hM_vis fun h ↦ (hne h).elim⟩

/-- An explicit deterministic hyperopic strategy for `k` cops on `G` with initial placement `init`,
updating its belief set purely from the round-by-round observation (`{r}` if visible,
`hyperopicStepBelief` if invisible) and choosing the next cop placement from `(c, B)`. -/
@[ext]
structure HyperopicCopStrategy (G : SimpleGraph V) (k : ℕ) where
  /-- Initial placement of the `k` cops. -/
  init : Fin k → V
  /-- Next cop placement as a function of current cop placement and current belief set. -/
  step : (Fin k → V) → Set V → Fin k → V

/-- Cop-belief state produced by playing strategy `σ` for `t` rounds against a robber sequence `r`
(when not yet captured). At round `0`, the belief is `{r 0}` if `r 0` is visible and
`commonNeighborSet G σ.init` otherwise. -/
@[expose] noncomputable def HyperopicCopStrategy.stateAt {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) (r : ℕ → V) : ℕ → (Fin k → V) × Set V
  | 0 => by
    classical
    exact (σ.init,
      if r 0 ∈ commonNeighborSet G σ.init then commonNeighborSet G σ.init else {r 0})
  | t + 1 => by
    classical
    let p := σ.stateAt r t
    let c' := σ.step p.1 p.2
    exact (c', if r (t + 1) ∈ commonNeighborSet G c' then hyperopicStepBelief G c' p.2
      else {r (t + 1)})

/-- Round-`0` state when `r 0` is initially invisible. -/
@[simp]
theorem HyperopicCopStrategy.stateAt_zero_of_mem {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) {r : ℕ → V} (h : r 0 ∈ commonNeighborSet G σ.init) :
    σ.stateAt r 0 = (σ.init, commonNeighborSet G σ.init) := by
  classical simp [HyperopicCopStrategy.stateAt, h]

/-- Round-`0` state when `r 0` is initially visible. -/
@[simp]
theorem HyperopicCopStrategy.stateAt_zero_of_notMem {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) {r : ℕ → V} (h : r 0 ∉ commonNeighborSet G σ.init) :
    σ.stateAt r 0 = (σ.init, {r 0}) := by
  classical simp [HyperopicCopStrategy.stateAt, h]

/-- Successor-round state when `r (t + 1)` is invisible at `σ.step c B`. -/
@[simp]
theorem HyperopicCopStrategy.stateAt_succ_of_mem {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) {r : ℕ → V} {t : ℕ}
    (h : r (t + 1) ∈ commonNeighborSet G (σ.step (σ.stateAt r t).1 (σ.stateAt r t).2)) :
    σ.stateAt r (t + 1) =
      (σ.step (σ.stateAt r t).1 (σ.stateAt r t).2,
        hyperopicStepBelief G (σ.step (σ.stateAt r t).1 (σ.stateAt r t).2)
          (σ.stateAt r t).2) := by
  classical simp [HyperopicCopStrategy.stateAt, h]

/-- Successor-round state when `r (t + 1)` is visible at `σ.step c B`. -/
@[simp]
theorem HyperopicCopStrategy.stateAt_succ_of_notMem {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) {r : ℕ → V} {t : ℕ}
    (h : r (t + 1) ∉ commonNeighborSet G (σ.step (σ.stateAt r t).1 (σ.stateAt r t).2)) :
    σ.stateAt r (t + 1) = (σ.step (σ.stateAt r t).1 (σ.stateAt r t).2, {r (t + 1)}) := by
  classical simp [HyperopicCopStrategy.stateAt, h]

/-- `σ.Wins` holds when every step of `σ` along any legal robber walk `r : ℕ → V` is a legal cop
move and `r` is captured at some round `t`. -/
@[expose] def HyperopicCopStrategy.Wins {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) : Prop :=
  ∀ r : ℕ → V, (∀ t, IsLegalMove G (r t) (r (t + 1))) →
    ∃ t : ℕ,
      let (c, B) := σ.stateAt r t
      IsLegalCopMove G c (σ.step c B) ∧
        (r t ∈ Set.range c ∨ r t ∈ Set.range (σ.step c B) ∨ r (t + 1) ∈ Set.range (σ.step c B)) ∧
        (∀ s < t,
          IsLegalCopMove G (σ.stateAt r s).1 (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2))

/-- Definitional unfolding of `PaperLib.SimpleGraph.HyperopicCopStrategy.Wins`. -/
lemma HyperopicCopStrategy.wins_def {G : SimpleGraph V} {k : ℕ}
    (σ : HyperopicCopStrategy G k) :
    σ.Wins = (∀ r : ℕ → V, (∀ t, IsLegalMove G (r t) (r (t + 1))) →
      ∃ t : ℕ,
        let (c, B) := σ.stateAt r t
        IsLegalCopMove G c (σ.step c B) ∧
          (r t ∈ Set.range c ∨ r t ∈ Set.range (σ.step c B) ∨
            r (t + 1) ∈ Set.range (σ.step c B)) ∧
          (∀ s < t,
            IsLegalCopMove G (σ.stateAt r s).1
              (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2))) := rfl

/-- Characterization of `PaperLib.SimpleGraph.HyperopicCopStrategy.Wins`. -/
@[grind =]
theorem HyperopicCopStrategy.wins_iff {G : SimpleGraph V} {k : ℕ}
    {σ : HyperopicCopStrategy G k} :
    σ.Wins ↔ ∀ r : ℕ → V, (∀ t, IsLegalMove G (r t) (r (t + 1))) →
      ∃ t : ℕ,
        let (c, B) := σ.stateAt r t
        IsLegalCopMove G c (σ.step c B) ∧
          (r t ∈ Set.range c ∨ r t ∈ Set.range (σ.step c B) ∨
            r (t + 1) ∈ Set.range (σ.step c B)) ∧
          (∀ s < t,
            IsLegalCopMove G (σ.stateAt r s).1
              (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2)) :=
  .rfl

private def IsWinningHyperopicStep (G : SimpleGraph V) {k : ℕ} (n : ℕ)
    (c : Fin k → V) (B : Set V) (c' : Fin k → V) : Prop :=
  IsLegalCopMove G c c' ∧
    (∀ r ∈ B \ Set.range c', ∀ r' : V, IsLegalMove G r r' →
      r' ∉ Set.range c' → r' ∉ commonNeighborSet G c' →
      HyperopicCapturesIn G n c' {r'}) ∧
    ((hyperopicStepBelief G c' B).Nonempty →
      HyperopicCapturesIn G n c' (hyperopicStepBelief G c' B))

private lemma exists_isWinningHyperopicStep_of_capturesIn {G : SimpleGraph V} {k n : ℕ}
    {c : Fin k → V} {B : Set V} (h : HyperopicCapturesIn G (n + 1) c B) :
    ∃ c' : Fin k → V, IsWinningHyperopicStep G n c B c' := by
  cases h with
  | step c' hmove hvis hinv => exact ⟨c', hmove, hvis, hinv⟩

/-- Every finite-graph `IsHyperopicCopWin G k` produces an explicit observation-history winning
strategy `HyperopicCopStrategy` capturing every legal robber walk within uniformly bounded
rounds. -/
theorem IsHyperopicCopWin.exists_winning_strategy [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : IsHyperopicCopWin G k) : ∃ σ : HyperopicCopStrategy G k, σ.Wins := by
  classical
  obtain ⟨c₀, hinv, hvis⟩ := h
  let stepFn : (Fin k → V) → Set V → Fin k → V := fun c B ↦
    if hex : ∃ n : ℕ, ∃ c' : Fin k → V, IsWinningHyperopicStep G n c B c' then
      Classical.choose (Nat.find_spec hex)
    else c
  have hstep_spec : ∀ {n : ℕ} {c : Fin k → V} {B : Set V},
      HyperopicCapturesIn G (n + 1) c B → IsWinningHyperopicStep G n c B (stepFn c B) := by
    intro n c B hcap
    obtain ⟨c'_w, hc'_w⟩ := exists_isWinningHyperopicStep_of_capturesIn hcap
    have hex : ∃ m : ℕ, ∃ c' : Fin k → V, IsWinningHyperopicStep G m c B c' := ⟨n, c'_w, hc'_w⟩
    have hm_le : Nat.find hex ≤ n := Nat.find_le ⟨c'_w, hc'_w⟩
    have hm_spec := Classical.choose_spec (Nat.find_spec hex)
    have hfn_eq : stepFn c B = Classical.choose (Nat.find_spec hex) := by
      simp only [stepFn, hex, ↓reduceDIte]
    rw [hfn_eq]
    exact ⟨hm_spec.1, fun r hr r' hrm hr' hr'cn ↦ (hm_spec.2.1 r hr r' hrm hr' hr'cn).mono hm_le,
      fun hne ↦ (hm_spec.2.2 hne).mono hm_le⟩
  let σ : HyperopicCopStrategy G k := ⟨c₀, stepFn⟩
  have hind : ∀ (n t : ℕ) (r : ℕ → V),
      (∀ s, IsLegalMove G (r s) (r (s + 1))) →
      r t ∈ (σ.stateAt r t).2 →
      HyperopicCapturesIn G (n + 1) (σ.stateAt r t).1 (σ.stateAt r t).2 →
      (∀ s < t,
        IsLegalCopMove G (σ.stateAt r s).1 (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2)) →
      ∃ t' ≥ t,
        let (c, B) := σ.stateAt r t'
        IsLegalCopMove G c (σ.step c B) ∧
          (r t' ∈ Set.range c ∨ r t' ∈ Set.range (σ.step c B) ∨
            r (t' + 1) ∈ Set.range (σ.step c B)) ∧
          (∀ s < t',
            IsLegalCopMove G (σ.stateAt r s).1 (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2)) := by
    intro n
    induction n with
    | zero =>
      intro t r hr_walk hrt hcap hprev
      have hspec := hstep_spec hcap
      set c := (σ.stateAt r t).1
      set B := (σ.stateAt r t).2
      have hmove : IsLegalCopMove G c (σ.step c B) := hspec.1
      by_cases hrt_rng : r t ∈ Set.range (σ.step c B)
      · exact ⟨t, le_rfl, hmove, .inr (.inl hrt_rng), hprev⟩
      · by_cases hrt1_rng : r (t + 1) ∈ Set.range (σ.step c B)
        · exact ⟨t, le_rfl, hmove, .inr (.inr hrt1_rng), hprev⟩
        · by_cases hrt1_cn : r (t + 1) ∈ commonNeighborSet G (σ.step c B)
          · have hne : (hyperopicStepBelief G (σ.step c B) B).Nonempty :=
              ⟨r (t + 1), hrt1_cn, r t, ⟨hrt, hrt_rng⟩, hr_walk t⟩
            have h0 := hyperopicCapturesIn_zero_iff.mp (hspec.2.2 hne)
            have hne' := hne
            rw [h0] at hne'
            exact (Set.not_nonempty_empty hne').elim
          · have h0 := hyperopicCapturesIn_zero_iff.mp
              (hspec.2.1 (r t) ⟨hrt, hrt_rng⟩ (r (t + 1)) (hr_walk t) hrt1_rng hrt1_cn)
            exact (Set.singleton_ne_empty (r (t + 1)) h0).elim
    | succ n ih =>
      intro t r hr_walk hrt hcap hprev
      have hspec := hstep_spec hcap
      set c := (σ.stateAt r t).1
      set B := (σ.stateAt r t).2
      have hmove : IsLegalCopMove G c (σ.step c B) := hspec.1
      by_cases hrt_rng : r t ∈ Set.range (σ.step c B)
      · exact ⟨t, le_rfl, hmove, .inr (.inl hrt_rng), hprev⟩
      · by_cases hrt1_rng : r (t + 1) ∈ Set.range (σ.step c B)
        · exact ⟨t, le_rfl, hmove, .inr (.inr hrt1_rng), hprev⟩
        · have hprev' : ∀ s < t + 1, IsLegalCopMove G (σ.stateAt r s).1
              (σ.step (σ.stateAt r s).1 (σ.stateAt r s).2) := fun s hs ↦
            (Nat.lt_succ_iff_lt_or_eq.mp hs).elim (hprev s) (fun h ↦ h ▸ hmove)
          by_cases hrt1_cn : r (t + 1) ∈ commonNeighborSet G (σ.step c B)
          · have hbel_mem : r (t + 1) ∈ hyperopicStepBelief G (σ.step c B) B :=
              ⟨hrt1_cn, r t, ⟨hrt, hrt_rng⟩, hr_walk t⟩
            have hnext_cap := hspec.2.2 ⟨r (t + 1), hbel_mem⟩
            have hst := σ.stateAt_succ_of_mem hrt1_cn
            change σ.stateAt r (t + 1) = (σ.step c B, hyperopicStepBelief G (σ.step c B) B) at hst
            have hst1 : (σ.stateAt r (t + 1)).1 = σ.step c B := congrArg Prod.fst hst
            have hst2 : (σ.stateAt r (t + 1)).2 = hyperopicStepBelief G (σ.step c B) B :=
              congrArg Prod.snd hst
            have hmem1 : r (t + 1) ∈ (σ.stateAt r (t + 1)).2 := hst2 ▸ hbel_mem
            have hcap1 : HyperopicCapturesIn G (n + 1)
                (σ.stateAt r (t + 1)).1 (σ.stateAt r (t + 1)).2 :=
              hst1 ▸ hst2 ▸ hnext_cap
            obtain ⟨t', ht', hwin⟩ := ih (t + 1) r hr_walk hmem1 hcap1 hprev'
            exact ⟨t', le_trans (Nat.le_succ t) ht', hwin⟩
          · have hnext_cap :=
              hspec.2.1 (r t) ⟨hrt, hrt_rng⟩ (r (t + 1)) (hr_walk t) hrt1_rng hrt1_cn
            have hst := σ.stateAt_succ_of_notMem hrt1_cn
            change σ.stateAt r (t + 1) = (σ.step c B, {r (t + 1)}) at hst
            have hst1 : (σ.stateAt r (t + 1)).1 = σ.step c B := congrArg Prod.fst hst
            have hst2 : (σ.stateAt r (t + 1)).2 = {r (t + 1)} := congrArg Prod.snd hst
            have hmem1 : r (t + 1) ∈ (σ.stateAt r (t + 1)).2 := hst2 ▸ rfl
            have hcap1 : HyperopicCapturesIn G (n + 1)
                (σ.stateAt r (t + 1)).1 (σ.stateAt r (t + 1)).2 :=
              hst1 ▸ hst2 ▸ hnext_cap
            obtain ⟨t', ht', hwin⟩ := ih (t + 1) r hr_walk hmem1 hcap1 hprev'
            exact ⟨t', le_trans (Nat.le_succ t) ht', hwin⟩
  refine ⟨σ, fun r hr_walk ↦ ?_⟩
  by_cases hr0_cn : r 0 ∈ commonNeighborSet G c₀
  · obtain ⟨m, hm⟩ := hinv.exists_hyperopicCapturesIn
    cases m with
    | zero => exact False.elim ((hyperopicCapturesIn_zero_iff.mp hm ▸ hr0_cn : r 0 ∈ (∅ : Set V)))
    | succ n =>
      have hst := σ.stateAt_zero_of_mem hr0_cn
      have hst1 : (σ.stateAt r 0).1 = c₀ := congrArg Prod.fst hst
      have hst2 : (σ.stateAt r 0).2 = commonNeighborSet G c₀ := congrArg Prod.snd hst
      obtain ⟨t', _, hwin⟩ := hind n 0 r hr_walk (hst2 ▸ hr0_cn) (hst1 ▸ hst2 ▸ hm)
        (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      exact ⟨t', hwin⟩
  · have hst := σ.stateAt_zero_of_notMem hr0_cn
    have hst1 : (σ.stateAt r 0).1 = c₀ := congrArg Prod.fst hst
    have hst2 : (σ.stateAt r 0).2 = {r 0} := congrArg Prod.snd hst
    by_cases hr0_rng : r 0 ∈ Set.range c₀
    · have hm : HyperopicCapturesIn G 1 (σ.stateAt r 0).1 (σ.stateAt r 0).2 :=
        hst1 ▸ hst2 ▸ .of_subset_range_self (Set.singleton_subset_iff.mpr hr0_rng)
      obtain ⟨t', _, hwin⟩ := hind 0 0 r hr_walk (hst2 ▸ rfl) hm
        (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
      exact ⟨t', hwin⟩
    · obtain ⟨m, hm⟩ := (hvis (r 0) hr0_rng hr0_cn).exists_hyperopicCapturesIn
      cases m with
      | zero => exact (Set.singleton_ne_empty (r 0) (hyperopicCapturesIn_zero_iff.mp hm)).elim
      | succ n =>
        obtain ⟨t', _, hwin⟩ := hind n 0 r hr_walk (hst2 ▸ rfl) (hst1 ▸ hst2 ▸ hm)
          (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
        exact ⟨t', hwin⟩

end HyperopicStrategy

/-! ### Section 4: Hyperopic Guarding Sets and Guardability -/

section HyperopicGuarding
variable {V W : Type*}

/-- A belief-state invariant `Inv : (Fin k → V) → Set V → Prop` is a hyperopic guarding
invariant for `H : Set V` if from any post-cop-move state `(c, B)` satisfying `Inv c B`:
- for any surviving robber `r ∈ B \ Set.range c` making a visible move `r → r'`
  (`r' ∉ Set.range c`, `r' ∉ commonNeighborSet G c`), there is a legal cop transition `c → c'`
  capturing `r'` whenever `r' ∈ H` and maintaining `Inv c' {r'}` if `r' ∉ Set.range c'`;
- whenever `hyperopicStepBelief G c B` is nonempty, there is a single legal cop transition
  `c → c'` covering every vertex of `(hyperopicStepBelief G c B) ∩ H` and maintaining
  `Inv c' (hyperopicStepBelief G c B \ Set.range c')` whenever it stays nonempty. -/
@[expose] def IsHyperopicGuardingSet (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → Set V → Prop) : Prop :=
  ∀ c B, Inv c B →
    (∀ r ∈ B \ Set.range c, ∀ r' : V, IsLegalMove G r r' →
      r' ∉ Set.range c → r' ∉ commonNeighborSet G c →
      ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧
        (r' ∉ Set.range c' → Inv c' {r'})) ∧
    ((hyperopicStepBelief G c B).Nonempty →
      ∃ c', IsLegalCopMove G c c' ∧
        (∀ r' ∈ hyperopicStepBelief G c B, r' ∈ H → r' ∈ Set.range c') ∧
        ((hyperopicStepBelief G c B \ Set.range c').Nonempty →
          Inv c' (hyperopicStepBelief G c B \ Set.range c')))

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsHyperopicGuardingSet`. -/
lemma isHyperopicGuardingSet_def (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → Set V → Prop) :
    IsHyperopicGuardingSet G H Inv = (∀ c B, Inv c B →
      (∀ r ∈ B \ Set.range c, ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c → r' ∉ commonNeighborSet G c →
        ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧
          (r' ∉ Set.range c' → Inv c' {r'})) ∧
      ((hyperopicStepBelief G c B).Nonempty →
        ∃ c', IsLegalCopMove G c c' ∧
          (∀ r' ∈ hyperopicStepBelief G c B, r' ∈ H → r' ∈ Set.range c') ∧
          ((hyperopicStepBelief G c B \ Set.range c').Nonempty →
            Inv c' (hyperopicStepBelief G c B \ Set.range c')))) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsHyperopicGuardingSet`. -/
@[grind =]
theorem isHyperopicGuardingSet_iff {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → Set V → Prop} :
    IsHyperopicGuardingSet G H Inv ↔ ∀ c B, Inv c B →
      (∀ r ∈ B \ Set.range c, ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c → r' ∉ commonNeighborSet G c →
        ∃ c', IsLegalCopMove G c c' ∧ (r' ∈ H → r' ∈ Set.range c') ∧
          (r' ∉ Set.range c' → Inv c' {r'})) ∧
      ((hyperopicStepBelief G c B).Nonempty →
        ∃ c', IsLegalCopMove G c c' ∧
          (∀ r' ∈ hyperopicStepBelief G c B, r' ∈ H → r' ∈ Set.range c') ∧
          ((hyperopicStepBelief G c B \ Set.range c').Nonempty →
            Inv c' (hyperopicStepBelief G c B \ Set.range c'))) :=
  .rfl

/-- `HyperopicReachesGuard G H Inv c B` holds when `k` hyperopic cops at `(c, B)` can force the
game into a post-cop-move guarding state satisfying `Inv` (or capture the robber beforehand). -/
inductive HyperopicReachesGuard (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → Set V → Prop) : (Fin k → V) → Set V → Prop
  | cop_hit {c : Fin k → V} {B : Set V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hinv : (B \ Set.range c').Nonempty → Inv c' (B \ Set.range c')) :
      HyperopicReachesGuard G H Inv c B
  | step {c : Fin k → V} {B : Set V} (c' : Fin k → V) (hmove : IsLegalCopMove G c c')
      (hvis : ∀ r ∈ B \ Set.range c', ∀ r' : V, IsLegalMove G r r' →
        r' ∉ Set.range c' → r' ∉ commonNeighborSet G c' →
        HyperopicReachesGuard G H Inv c' {r'})
      (hinv : (hyperopicStepBelief G c' B).Nonempty →
        HyperopicReachesGuard G H Inv c' (hyperopicStepBelief G c' B)) :
      HyperopicReachesGuard G H Inv c B

/-- If `c → c'` already covers `B`, `HyperopicReachesGuard` holds immediately. -/
theorem HyperopicReachesGuard.of_subset_range {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → Set V → Prop} {c c' : Fin k → V} {B : Set V}
    (hmove : IsLegalCopMove G c c') (hsub : B ⊆ Set.range c') :
    HyperopicReachesGuard G H Inv c B :=
  .cop_hit c' hmove fun ⟨_r, hr⟩ ↦ (hr.2 (hsub hr.1)).elim

/-- If `B` is already covered by `Set.range c`, `HyperopicReachesGuard` holds by staying put. -/
theorem HyperopicReachesGuard.of_subset_range_self {G : SimpleGraph V} {H : Set V} {k : ℕ}
    {Inv : (Fin k → V) → Set V → Prop} {c : Fin k → V} {B : Set V}
    (hsub : B ⊆ Set.range c) : HyperopicReachesGuard G H Inv c B :=
  .of_subset_range (IsLegalCopMove.refl G c) hsub

/-- An empty belief set satisfies `HyperopicReachesGuard`. -/
theorem HyperopicReachesGuard.of_empty (G : SimpleGraph V) (H : Set V) {k : ℕ}
    (Inv : (Fin k → V) → Set V → Prop) (c : Fin k → V) :
    HyperopicReachesGuard G H Inv c ∅ :=
  .of_subset_range_self (Set.empty_subset _)

/-- A vertex subset `H : Set V` is hyperopically `k`-guardable in `G` if there exist a guarding
invariant `Inv` and an initial `k`-cop placement `c₀` reaching `Inv` from both invisible and
visible initial robber placements. -/
@[expose] def IsHyperopicGuardable (G : SimpleGraph V) (k : ℕ) (H : Set V) : Prop :=
  ∃ Inv, IsHyperopicGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V,
    HyperopicReachesGuard G H Inv c₀ (commonNeighborSet G c₀) ∧
    ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
      HyperopicReachesGuard G H Inv c₀ {r₀}

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsHyperopicGuardable`. -/
lemma isHyperopicGuardable_def (G : SimpleGraph V) (k : ℕ) (H : Set V) :
    IsHyperopicGuardable G k H = (∃ Inv, IsHyperopicGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V,
      HyperopicReachesGuard G H Inv c₀ (commonNeighborSet G c₀) ∧
      ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
        HyperopicReachesGuard G H Inv c₀ {r₀}) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsHyperopicGuardable`. -/
@[grind =]
theorem isHyperopicGuardable_iff {G : SimpleGraph V} {k : ℕ} {H : Set V} :
    IsHyperopicGuardable G k H ↔ ∃ Inv, IsHyperopicGuardingSet G H Inv ∧ ∃ c₀ : Fin k → V,
      HyperopicReachesGuard G H Inv c₀ (commonNeighborSet G c₀) ∧
      ∀ r₀ : V, r₀ ∉ Set.range c₀ → r₀ ∉ commonNeighborSet G c₀ →
        HyperopicReachesGuard G H Inv c₀ {r₀} :=
  .rfl

/-- Hyperopic guardability is antitone in the guarded subset `H`. -/
theorem IsHyperopicGuardable.mono_subset {G : SimpleGraph V} {k : ℕ} {H₁ H₂ : Set V}
    (hsub : H₁ ⊆ H₂) (h : IsHyperopicGuardable G k H₂) : IsHyperopicGuardable G k H₁ := by
  obtain ⟨Inv, hguard, c₀, hinv, hvis⟩ := h
  have hreach_mono : ∀ {c : Fin k → V} {B : Set V},
      HyperopicReachesGuard G H₂ Inv c B → HyperopicReachesGuard G H₁ Inv c B := by
    intro c B hr
    induction hr with
    | cop_hit c' hmove hI => exact .cop_hit c' hmove hI
    | step c' hmove _ _ ih_v ih_i => exact .step c' hmove ih_v ih_i
  refine ⟨Inv, fun c B hI ↦ ?_, c₀, hreach_mono hinv, fun r₀ h1 h2 ↦ hreach_mono (hvis r₀ h1 h2)⟩
  obtain ⟨hv, hi⟩ := hguard c B hI
  refine ⟨fun r hr r' hrm hr' hr'cn ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨c', hmove, hcap, hpost⟩ := hv r hr r' hrm hr' hr'cn
    exact ⟨c', hmove, fun hr'H ↦ hcap (hsub hr'H), hpost⟩
  · obtain ⟨c', hmove, hcap, hpost⟩ := hi hne
    exact ⟨c', hmove, fun r' hr'B hr'H ↦ hcap r' hr'B (hsub hr'H), hpost⟩

/-- Guarding the entire vertex set `Set.univ` implies a hyperopic winning strategy. -/
theorem IsHyperopicGuardable.isHyperopicCopWin_of_univ {G : SimpleGraph V} {k : ℕ}
    (h : IsHyperopicGuardable G k Set.univ) : IsHyperopicCopWin G k := by
  obtain ⟨Inv, hguard, c₀, hreach_inv, hreach_vis⟩ := h
  have hcap : ∀ {c : Fin k → V} {B : Set V},
      HyperopicReachesGuard G Set.univ Inv c B → HyperopicCapturesFrom G c B := by
    intro c B hreach
    induction hreach with
    | @cop_hit c B c' hmove hinv =>
      refine .step c' hmove ?_ ?_
      · intro r hr r' hrm hr' hr'cn
        have hI : Inv c' (B \ Set.range c') := hinv ⟨r, hr⟩
        have hr_diff : r ∈ (B \ Set.range c') \ Set.range c' := ⟨hr, hr.2⟩
        obtain ⟨c'', hmove'', hcap'', _⟩ :=
          (hguard c' (B \ Set.range c') hI).1 r hr_diff r' hrm hr' hr'cn
        exact .of_subset_range hmove'' (Set.singleton_subset_iff.mpr (hcap'' trivial))
      · rintro ⟨w, hwcn, r, hr, hrm⟩
        have hI : Inv c' (B \ Set.range c') := hinv ⟨r, hr⟩
        have hw_diff : w ∈ hyperopicStepBelief G c' (B \ Set.range c') :=
          ⟨hwcn, r, ⟨hr, hr.2⟩, hrm⟩
        obtain ⟨c'', hmove'', hcap'', _⟩ := (hguard c' (B \ Set.range c') hI).2 ⟨w, hw_diff⟩
        refine .of_subset_range hmove'' fun z hz ↦ ?_
        obtain ⟨hzcn, u, hu, hum⟩ := hz
        exact hcap'' z ⟨hzcn, u, ⟨hu, hu.2⟩, hum⟩ trivial
    | step c' hmove _ _ ih_vis ih_inv =>
      exact .step c' hmove ih_vis ih_inv
  exact ⟨c₀, hcap hreach_inv, fun r₀ hr₀_rng hr₀_ncn ↦ hcap (hreach_vis r₀ hr₀_rng hr₀_ncn)⟩

/-- Evasion criterion refuting `IsHyperopicGuardable G k H`: if an invariant `E c B` survives every
cop transition `c → c'` either via visible or invisible continuation while refuting every
`IsHyperopicGuardingSet` at `B \ Set.range c'`, then `H` is not hyperopically `k`-guardable. -/
theorem not_isHyperopicGuardable_of_invariant {G : SimpleGraph V} {k : ℕ} {H : Set V}
    (E : (Fin k → V) → Set V → Prop)
    (hinit : ∀ c₀ : Fin k → V,
      E c₀ (commonNeighborSet G c₀) ∨
      ∃ r₀ : V, r₀ ∉ Set.range c₀ ∧ r₀ ∉ commonNeighborSet G c₀ ∧ E c₀ {r₀})
    (hstep_hit : ∀ c B, E c B → ∀ c', IsLegalCopMove G c c' →
      (B \ Set.range c').Nonempty ∧
      ∀ Inv, IsHyperopicGuardingSet G H Inv → ¬ Inv c' (B \ Set.range c'))
    (hstep_cont : ∀ c B, E c B → ∀ c', IsLegalCopMove G c c' →
      (∃ r ∈ B \ Set.range c', ∃ r' : V, IsLegalMove G r r' ∧
        r' ∉ Set.range c' ∧ r' ∉ commonNeighborSet G c' ∧ E c' {r'}) ∨
      ((hyperopicStepBelief G c' B).Nonempty ∧ E c' (hyperopicStepBelief G c' B))) :
    ¬ IsHyperopicGuardable G k H := by
  rintro ⟨Inv, hguard, c₀, hreach_inv, hreach_vis⟩
  have hno_reach : ∀ {c : Fin k → V} {B : Set V},
      E c B → ¬ HyperopicReachesGuard G H Inv c B := by
    intro c B hE hreach
    induction hreach with
    | cop_hit c' hmove hinv =>
      obtain ⟨hne, hnoInv⟩ := hstep_hit _ _ hE c' hmove
      exact hnoInv Inv hguard (hinv hne)
    | step c' hmove _ _ ih_vis ih_inv =>
      rcases hstep_cont _ _ hE c' hmove with
        ⟨r, hr, r', hrm, hr', hr'cn, hE'⟩ | ⟨hne, hE'⟩
      · exact ih_vis r hr r' hrm hr' hr'cn hE'
      · exact ih_inv hne hE'
  rcases hinit c₀ with hE | ⟨r₀, hr₀_rng, hr₀_ncn, hE⟩
  · exact hno_reach hE hreach_inv
  · exact hno_reach hE (hreach_vis r₀ hr₀_rng hr₀_ncn)

end HyperopicGuarding

/-! ### Section 5: Complete Graphs, Cycles, and Trees (Bonato et al. 2018) -/

section BonatoCompleteCyclesTrees
variable {V : Type*}

/-- Every finite nonempty complete graph `⊤` has hyperopic cop number `⌈|V| / 2⌉`
(written `(Nat.card V + 1) / 2`). -/
theorem hyperopicCopNumber_top [Finite V] [Nonempty V] :
    hyperopicCopNumber (⊤ : SimpleGraph V) = (Nat.card V + 1) / 2 := by
  classical
  have := Fintype.ofFinite V
  let n := Nat.card V
  let k := (n + 1) / 2
  have hn_pos : 0 < n := Nat.card_pos
  have hk_pos : 0 < k := by omega
  have hle_n : k ≤ n := by omega
  refine le_antisymm ?_ ?_
  · refine hyperopicCopNumber_le_of_isHyperopicCopWin ?_
    let e : Fin n ≃ V :=
      (Fin.castOrderIso (Nat.card_eq_fintype_card (α := V))).toEquiv.trans
        (Fintype.equivFin V).symm
    let c₀ : Fin k → V := fun i ↦ e ⟨i.val, lt_of_lt_of_le i.isLt hle_n⟩
    let c' : Fin k → V := fun i ↦
      if h : k + i.val < n then e ⟨k + i.val, h⟩ else c₀ i
    have hmove : IsLegalCopMove (⊤ : SimpleGraph V) c₀ c' := fun i ↦ by
      by_cases hne : c₀ i = c' i <;> [exact .inl hne; exact .inr hne]
    refine ⟨c₀, .of_subset_range hmove ?_, fun r₀ hr₀_rng hr₀_ncn ↦ ?_⟩
    · intro r hr_cn
      obtain ⟨j, rfl⟩ := e.surjective r
      have hjk : k ≤ j.val := by
        by_contra hlt
        exact notMem_commonNeighborSet_of_mem_range ⟨⟨j.val, Nat.lt_of_not_ge hlt⟩, rfl⟩ hr_cn
      have hsum : k + (j.val - k) = j.val := Nat.add_sub_cancel' hjk
      have hj_lt_n : k + (j.val - k) < n := by have := j.isLt; omega
      refine ⟨⟨j.val - k, by omega⟩, ?_⟩
      simp only [c', hj_lt_n, ↓reduceDIte]
      exact congrArg e (Fin.ext hsum)
    · exact (hr₀_ncn fun i heq ↦ hr₀_rng ⟨i, heq⟩).elim
  · by_contra hlt
    have hm_lt : hyperopicCopNumber (⊤ : SimpleGraph V) < k := Nat.lt_of_not_ge hlt
    let m := hyperopicCopNumber (⊤ : SimpleGraph V)
    have h2m_lt_n : 2 * m < n := by omega
    have hlt_win : ¬ IsHyperopicCopWin (⊤ : SimpleGraph V) m := by
      refine not_isHyperopicCopWin_of_invariant
        (fun (c : Fin m → V) B ↦ commonNeighborSet (⊤ : SimpleGraph V) c ⊆ B) ?_ ?_
      · intro c₀
        have hcard : (Finset.univ.image c₀).card < Fintype.card V := by
          refine lt_of_le_of_lt Finset.card_image_le ?_
          rw [Finset.card_univ, Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
        obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        refine .inl ⟨⟨v, fun i hveq ↦ hv ?_⟩, Set.Subset.rfl⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hveq⟩
      · intro c B hI c' _
        have hcard2 : (Finset.univ.image c ∪ Finset.univ.image c').card < Fintype.card V := by
          refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
          have h1 : (Finset.univ.image c).card ≤ m := Finset.card_image_le.trans (by simp)
          have h2 : (Finset.univ.image c').card ≤ m := Finset.card_image_le.trans (by simp)
          rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard2
        have hr₀_not_c : r₀ ∉ Set.range c := fun ⟨i, hi⟩ ↦
          hr₀ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
        have hr₀_not_c' : r₀ ∉ Set.range c' := fun ⟨i, hi⟩ ↦
          hr₀ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩))
        have hr₀_surv : r₀ ∈ B \ Set.range c' :=
          ⟨hI fun i heq ↦ hr₀_not_c ⟨i, heq⟩, hr₀_not_c'⟩
        have hsub' : commonNeighborSet (⊤ : SimpleGraph V) c' ⊆
            hyperopicStepBelief (⊤ : SimpleGraph V) c' B := fun r' hr' ↦ by
          refine ⟨hr', r₀, hr₀_surv, ?_⟩
          by_cases heq : r₀ = r' <;> [exact .inl heq; exact .inr heq]
        have hcard' : (Finset.univ.image c').card < Fintype.card V := by
          refine lt_of_le_of_lt Finset.card_image_le ?_
          rw [Finset.card_univ, Fintype.card_fin, ← Nat.card_eq_fintype_card]; omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard'
        have hw_cn : w ∈ commonNeighborSet (⊤ : SimpleGraph V) c' :=
          fun i hweq ↦ hw (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hweq⟩)
        exact ⟨⟨r₀, hr₀_surv⟩, .inr ⟨⟨w, hsub' hw_cn⟩, hsub'⟩⟩
    exact hlt_win (isHyperopicCopWin_hyperopicCopNumber (⊤ : SimpleGraph V))

/-- Every nonempty finite complete graph `completeGraph (Fin n)` has hyperopic cop number
`⌈n / 2⌉` (`(n + 1) / 2`). -/
theorem hyperopicCopNumber_completeGraph (n : ℕ) [NeZero n] :
    hyperopicCopNumber (completeGraph (Fin n)) = (n + 1) / 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  simpa only [completeGraph_eq_top, Nat.card_eq_fintype_card, Fintype.card_fin] using
    (hyperopicCopNumber_top (V := Fin n))

/-- Every nonempty finite disconnected graph has hyperopic cop number at least `2`. -/
theorem two_le_hyperopicCopNumber_of_not_connected [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : ¬ G.Connected) : 2 ≤ hyperopicCopNumber G :=
  le_trans (two_le_classicalCopNumber_of_not_connected hG)
    (classicalCopNumber_le_hyperopicCopNumber G)

private lemma cycle_getVert_injective {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) : Function.Injective (fun i : Fin p.length ↦ p.getVert i.val) := by
  intro i j hij
  have hnodup := hp.nodup_dropLast_support
  have hdl_len : p.support.dropLast.length = p.length := by
    rw [List.length_dropLast, p.length_support, Nat.add_sub_cancel]
  have hi_dl : i.val < p.support.dropLast.length := by rw [hdl_len]; exact i.isLt
  have hj_dl : j.val < p.support.dropLast.length := by rw [hdl_len]; exact j.isLt
  have hi_sp : i.val < p.support.length := by rw [p.length_support]; exact Nat.lt_succ_of_lt i.isLt
  have hj_sp : j.val < p.support.length := by rw [p.length_support]; exact Nat.lt_succ_of_lt j.isLt
  have heq : p.support.dropLast[i.val]'hi_dl = p.support.dropLast[j.val]'hj_dl := by
    rw [List.getElem_dropLast, List.getElem_dropLast,
      p.support_getElem_eq_getVert hi_sp, p.support_getElem_eq_getVert hj_sp]
    exact hij
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hfin : (⟨i.val, hi_dl⟩ : Fin p.support.dropLast.length) = ⟨j.val, hj_dl⟩ := hinj heq
  exact Fin.ext (congrArg (fun k : Fin p.support.dropLast.length ↦ k.val) hfin)

private lemma cycle_two_distinct_neighbors {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (i : Fin p.length) :
    ∃ a b : Fin p.length, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
      G.Adj (p.getVert i.val) (p.getVert a.val) ∧
      G.Adj (p.getVert i.val) (p.getVert b.val) := by
  have hm : 3 ≤ p.length := hp.isCircuit.three_le_length
  have hp_len : p.getVert p.length = u := p.getVert_length
  let a : Fin p.length := ⟨(i.val + 1) % p.length, Nat.mod_lt _ (by omega)⟩
  let b : Fin p.length := ⟨(i.val + p.length - 1) % p.length, Nat.mod_lt _ (by omega)⟩
  have hia : i ≠ a := by
    intro h; have hv := congrArg Fin.val h
    change i.val = (i.val + 1) % p.length at hv
    by_cases hlast : i.val + 1 < p.length
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.val + 1 = p.length := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hib : i ≠ b := by
    intro h; have hv := congrArg Fin.val h
    change i.val = (i.val + p.length - 1) % p.length at hv
    by_cases hz : i.val = 0
    · rw [hz, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have heq : i.val + p.length - 1 = (i.val - 1) + p.length := by omega
      have hsub_lt : i.val - 1 < p.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hv; omega
  have hab : a ≠ b := by
    intro h; have hv := congrArg Fin.val h
    change (i.val + 1) % p.length = (i.val + p.length - 1) % p.length at hv
    by_cases hz : i.val = 0
    · rw [hz, Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < p.length),
        Nat.mod_eq_of_lt (by omega : p.length - 1 < p.length)] at hv
      omega
    · have heq : i.val + p.length - 1 = (i.val - 1) + p.length := by omega
      have hsub_lt : i.val - 1 < p.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hv
      by_cases hlast : i.val + 1 < p.length
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have hi1 : i.val + 1 = p.length := by omega
        rw [hi1, Nat.mod_self] at hv; omega
  have hadj_a : G.Adj (p.getVert i.val) (p.getVert a.val) := by
    by_cases hlast : i.val + 1 < p.length
    · rw [show a.val = i.val + 1 from Nat.mod_eq_of_lt hlast]
      exact p.adj_getVert_succ i.isLt
    · have hi1 : i.val + 1 = p.length := by omega
      have ha_eq : a.val = 0 := by simp [a, hi1]
      have hadj := p.adj_getVert_succ i.isLt
      rw [hi1, hp_len] at hadj
      rw [ha_eq, p.getVert_zero]
      exact hadj
  have hadj_b : G.Adj (p.getVert i.val) (p.getVert b.val) := by
    by_cases hz : i.val = 0
    · have hb_eq : b.val = p.length - 1 := by
        simp only [b, hz, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      have hadj := p.adj_getVert_succ (by omega : p.length - 1 < p.length)
      rw [show (p.length - 1) + 1 = p.length by omega, hp_len] at hadj
      rw [hz, p.getVert_zero, hb_eq]
      exact hadj.symm
    · have hb_eq : b.val = i.val - 1 := by
        simp only [b]
        rw [show i.val + p.length - 1 = (i.val - 1) + p.length by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hb_eq]
      have hadj := p.adj_getVert_succ (by omega : i.val - 1 < p.length)
      rw [show (i.val - 1) + 1 = i.val by omega] at hadj
      exact hadj.symm
  exact ⟨a, b, hia, hib, hab, hadj_a, hadj_b⟩

private lemma cycle_step_from_vertex {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (hinj : Function.Injective (fun i : Fin p.length ↦ p.getVert i.val))
    {B : Set V} {c' : Fin 1 → V} (w : Fin p.length)
    (hw_surv : p.getVert w.val ∈ B \ Set.range c') :
    (∃ r ∈ B \ Set.range c', ∃ r' : V, IsLegalMove G r r' ∧
        r' ∉ Set.range c' ∧ r' ∉ commonNeighborSet G c' ∧
        ((∃ i : Fin p.length, p.getVert i.val ∈ ({r'} : Set V) ∧
            p.getVert i.val ≠ c' 0 ∧ ¬ G.Adj (c' 0) (p.getVert i.val)) ∨
          (∃ i j : Fin p.length, i ≠ j ∧
            p.getVert i.val ∈ ({r'} : Set V) ∧ p.getVert j.val ∈ ({r'} : Set V)))) ∨
      ((hyperopicStepBelief G c' B).Nonempty ∧
        ((∃ i : Fin p.length, p.getVert i.val ∈ hyperopicStepBelief G c' B ∧
            p.getVert i.val ≠ c' 0 ∧ ¬ G.Adj (c' 0) (p.getVert i.val)) ∨
          (∃ i j : Fin p.length, i ≠ j ∧
            p.getVert i.val ∈ hyperopicStepBelief G c' B ∧
            p.getVert j.val ∈ hyperopicStepBelief G c' B))) := by
  let f : Fin p.length → V := fun i ↦ p.getVert i.val
  change f w ∈ B \ Set.range c' at hw_surv
  have hw_ne : f w ≠ c' 0 := fun h ↦ hw_surv.2 ⟨0, h.symm⟩
  obtain ⟨a, b, hwa, hwb, hab, hadj_a, hadj_b⟩ := cycle_two_distinct_neighbors hp w
  by_cases hvis_w : ¬ G.Adj (c' 0) (f w)
  · exact .inl ⟨f w, hw_surv, f w, IsLegalMove.refl G (f w),
      fun ⟨k, hk⟩ ↦ hw_ne (hk ▸ Fin.eq_zero k ▸ rfl),
      fun hcn ↦ hvis_w (hcn 0), .inl ⟨w, rfl, hw_ne, hvis_w⟩⟩
  · push Not at hvis_w
    by_cases hvis_a : f a ≠ c' 0 ∧ ¬ G.Adj (c' 0) (f a)
    · exact .inl ⟨f w, hw_surv, f a, .inr hadj_a,
        fun ⟨k, hk⟩ ↦ hvis_a.1 (hk ▸ Fin.eq_zero k ▸ rfl),
        fun hcn ↦ hvis_a.2 (hcn 0), .inl ⟨a, rfl, hvis_a.1, hvis_a.2⟩⟩
    · by_cases hvis_b : f b ≠ c' 0 ∧ ¬ G.Adj (c' 0) (f b)
      · exact .inl ⟨f w, hw_surv, f b, .inr hadj_b,
          fun ⟨k, hk⟩ ↦ hvis_b.1 (hk ▸ Fin.eq_zero k ▸ rfl),
          fun hcn ↦ hvis_b.2 (hcn 0), .inl ⟨b, rfl, hvis_b.1, hvis_b.2⟩⟩
      · have hw_bel : f w ∈ hyperopicStepBelief G c' B :=
          ⟨fun k ↦ Fin.eq_zero k ▸ hvis_w, f w, hw_surv, IsLegalMove.refl G (f w)⟩
        by_cases hax : f a = c' 0
        · have hbx : f b ≠ c' 0 := fun h ↦ hab (hinj (hax.trans h.symm))
          have hb_adj : G.Adj (c' 0) (f b) := by_contra fun h ↦ hvis_b ⟨hbx, h⟩
          have hb_bel : f b ∈ hyperopicStepBelief G c' B :=
            ⟨fun k ↦ Fin.eq_zero k ▸ hb_adj, f w, hw_surv, .inr hadj_b⟩
          exact .inr ⟨⟨f w, hw_bel⟩, .inr ⟨w, b, hwb, hw_bel, hb_bel⟩⟩
        · have ha_adj : G.Adj (c' 0) (f a) := by_contra fun h ↦ hvis_a ⟨hax, h⟩
          have ha_bel : f a ∈ hyperopicStepBelief G c' B :=
            ⟨fun k ↦ Fin.eq_zero k ▸ ha_adj, f w, hw_surv, .inr hadj_a⟩
          exact .inr ⟨⟨f w, hw_bel⟩, .inr ⟨w, a, hwa, hw_bel, ha_bel⟩⟩

/-- Every finite nonempty simple graph containing a cycle has hyperopic cop number at least `2`. -/
theorem two_le_hyperopicCopNumber_of_not_isAcyclic [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : ¬ G.IsAcyclic) : 2 ≤ hyperopicCopNumber G := by
  classical
  simp only [IsAcyclic, not_forall, Classical.not_not] at h
  obtain ⟨u, p, hp⟩ := h
  have hinj := cycle_getVert_injective hp
  have hm : 3 ≤ p.length := hp.isCircuit.three_le_length
  let f : Fin p.length → V := fun i ↦ p.getVert i.val
  have hlt : 1 < hyperopicCopNumber G := by
    refine lt_hyperopicCopNumber_of_invariant
      (fun (c : Fin 1 → V) B ↦
        (∃ i : Fin p.length, f i ∈ B ∧ f i ≠ c 0 ∧ ¬ G.Adj (c 0) (f i)) ∨
        (∃ i j : Fin p.length, i ≠ j ∧ f i ∈ B ∧ f j ∈ B)) ?_ ?_
    · intro c₀
      by_cases hex : ∃ i : Fin p.length, f i ≠ c₀ 0 ∧ ¬ G.Adj (c₀ 0) (f i)
      · obtain ⟨i, hne, hnadj⟩ := hex
        refine .inr ⟨f i, fun ⟨k, hk⟩ ↦ hne (hk ▸ Fin.eq_zero k ▸ rfl),
          fun hcn ↦ hnadj (hcn 0), .inl ⟨i, rfl, hne, hnadj⟩⟩
      · push Not at hex
        let s : Finset (Fin p.length) := Finset.univ.filter (fun i ↦ f i ≠ c₀ 0)
        have hs_card : 2 ≤ s.card := by
          have huniv : Finset.univ ⊆ s ∪ (Finset.univ.filter (fun i ↦ f i = c₀ 0)) := by
            intro i _
            by_cases hi : f i = c₀ 0 <;> simp [s, hi]
          have hsub_le := (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
          have hbad_le : (Finset.univ.filter (fun i : Fin p.length ↦ f i = c₀ 0)).card ≤ 1 :=
            Finset.card_le_one.mpr fun i hi j hj ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              exact hinj (hi.trans hj.symm)
          rw [Finset.card_univ, Fintype.card_fin] at hsub_le
          omega
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
        have hi_ne : f i ≠ c₀ 0 := (Finset.mem_filter.mp hi).2
        have hj_ne : f j ≠ c₀ 0 := (Finset.mem_filter.mp hj).2
        have hi_cn : f i ∈ commonNeighborSet G c₀ := fun k ↦ Fin.eq_zero k ▸ hex i hi_ne
        have hj_cn : f j ∈ commonNeighborSet G c₀ := fun k ↦ Fin.eq_zero k ▸ hex j hj_ne
        exact .inl ⟨⟨f i, hi_cn⟩, .inr ⟨i, j, hij, hi_cn, hj_cn⟩⟩
    · intro c B hI c' hmove
      have hc' : IsLegalMove G (c 0) (c' 0) := hmove 0
      rcases hI with ⟨i, hiB, hine, hinadj⟩ | ⟨i, j, hij, hiB, hjB⟩
      · have hi_ne_x : f i ≠ c' 0 := by
          rcases hc' with heq | hadj
          · exact heq ▸ hine
          · exact fun h ↦ hinadj (h ▸ hadj)
        have hi_surv : f i ∈ B \ Set.range c' :=
          ⟨hiB, fun ⟨k, hk⟩ ↦ hi_ne_x (hk ▸ Fin.eq_zero k ▸ rfl)⟩
        exact ⟨⟨f i, hi_surv⟩, cycle_step_from_vertex hp hinj i hi_surv⟩
      · have hne_one : ∃ w : Fin p.length, w ∈ ({i, j} : Set (Fin p.length)) ∧ f w ≠ c' 0 := by
          by_cases hix : f i = c' 0
          · exact ⟨j, .inr rfl, fun hjx ↦ hij (hinj (hix.trans hjx.symm))⟩
          · exact ⟨i, .inl rfl, hix⟩
        obtain ⟨w, hw_mem, hw_ne⟩ := hne_one
        have hwB : f w ∈ B := by rcases hw_mem with rfl | rfl <;> assumption
        have hw_surv : f w ∈ B \ Set.range c' :=
          ⟨hwB, fun ⟨k, hk⟩ ↦ hw_ne (hk ▸ Fin.eq_zero k ▸ rfl)⟩
        exact ⟨⟨f w, hw_surv⟩, cycle_step_from_vertex hp hinj w hw_surv⟩
  omega

/-- Every cycle graph `cycleGraph n` with `n ≥ 3` has hyperopic cop number at least `2`. -/
theorem two_le_hyperopicCopNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ hyperopicCopNumber (cycleGraph n) := by
  by_cases hn3 : n = 3
  · subst hn3
    rw [cycleGraph_three_eq_top, hyperopicCopNumber_top]
    simp
  · exact le_trans (two_le_classicalCopNumber_cycleGraph (by omega))
      (classicalCopNumber_le_hyperopicCopNumber (cycleGraph n))

private lemma path_second_vert_from_adj_and_legal {T : SimpleGraph V} {x w r : V}
    (hxw : T.Adj x w) (hrx : r ≠ x) (hrm : IsLegalMove T r w) :
    ∃ p : T.Path x r, p.1.getVert 1 = w := by
  rcases hrm with rfl | hrw
  · exact ⟨⟨.cons hxw .nil, by simp [Walk.isPath_def, hxw.ne]⟩,
      by simp only [Walk.getVert_cons_succ, Walk.getVert_zero]⟩
  · refine ⟨⟨.cons hxw (.cons hrw.symm .nil), by
        simp [Walk.isPath_def, hxw.ne, hrx.symm, hrw.ne.symm]⟩,
      by simp only [Walk.getVert_cons_succ, Walk.getVert_zero]⟩

private lemma tree_hyperopicStepBelief_subsingleton {T : SimpleGraph V} (hT : T.IsTree)
    (c' : Fin 1 → V) (r : V) : (hyperopicStepBelief T c' {r}).Subsingleton := by
  intro w₁ hw₁ w₂ hw₂
  obtain ⟨hw₁_cn, u₁, ⟨hu₁_eq, hu₁_rng⟩, hrm₁⟩ := hw₁
  obtain ⟨hw₂_cn, u₂, ⟨hu₂_eq, _⟩, hrm₂⟩ := hw₂
  rw [Set.mem_singleton_iff] at hu₁_eq hu₂_eq
  have hr_ne_x : r ≠ c' 0 := fun heq ↦ hu₁_rng ⟨0, heq.symm.trans hu₁_eq.symm⟩
  obtain ⟨p₁, hp₁⟩ := path_second_vert_from_adj_and_legal (hw₁_cn 0) hr_ne_x (hu₁_eq ▸ hrm₁)
  obtain ⟨p₂, hp₂⟩ := path_second_vert_from_adj_and_legal (hw₂_cn 0) hr_ne_x (hu₂_eq ▸ hrm₂)
  have hp_eq : p₁ = p₂ :=
    @Subsingleton.elim _ (hT.isAcyclic.subsingleton_path (c' 0) r) p₁ p₂
  rw [← hp₁, ← hp₂, hp_eq]

private lemma tree_copCapturesFrom_to_hyperopic {T : SimpleGraph V} (hT : T.IsTree)
    {c : Fin 1 → V} {r : V} (hcap : CopCapturesFrom T c r) :
    HyperopicCapturesFrom T c {r} := by
  induction hcap with
  | @step c r c' hmove _ ih =>
    refine .step c' hmove ?_ ?_
    · rintro r₀ ⟨rfl, hrnot⟩ r' hrm _ _
      exact ih hrnot r' hrm
    · intro hne
      obtain ⟨w, hw⟩ := hne
      have hbel_eq : hyperopicStepBelief T c' {r} = {w} :=
        Set.Subsingleton.eq_singleton_of_mem (tree_hyperopicStepBelief_subsingleton hT c' r) hw
      rw [hbel_eq]
      obtain ⟨_, u, ⟨rfl, hu_rng⟩, hrm⟩ := hw
      exact ih hu_rng w hrm

/-- Every nonempty finite tree has hyperopic cop number `1`. -/
theorem IsTree.hyperopicCopNumber_eq_one [Finite V] [Nonempty V] {T : SimpleGraph V}
    (hT : T.IsTree) : hyperopicCopNumber T = 1 := by
  classical
  have := Fintype.ofFinite V
  refine le_antisymm (hyperopicCopNumber_le_of_isHyperopicCopWin ?_) (one_le_hyperopicCopNumber T)
  by_cases hsub : Subsingleton V
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨fun _ ↦ v₀, .of_subset_range_self fun x _ ↦ ⟨0, Subsingleton.elim v₀ x⟩,
      fun r₀ hr₀ ↦ (hr₀ ⟨0, Subsingleton.elim v₀ r₀⟩).elim⟩
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀_deg⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hv₀_card : (T.neighborFinset v₀).card = 1 := by
      rwa [T.card_neighborFinset_eq_degree]
    obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hv₀_card
    obtain ⟨c₁, hc₁⟩ := classicalCopNumber_le_iff.mp (IsTree.classicalCopNumber_eq_one hT).le
    let c₀ : Fin 1 → V := fun _ ↦ v₀
    have hc₀_win : ∀ r₀ : V, CopCapturesFrom T c₀ r₀ := fun r₀ ↦
      CopCapturesFrom.of_walk_phase (B := ∅) (fun _ hb ↦ hb.elim)
        (fun _ ↦ hT.connected _ _) (fun r' _ ↦ hc₁ r')
    have hcn_eq : commonNeighborSet T c₀ = {u₀} := by
      ext x
      simp only [mem_commonNeighborSet_iff, Set.mem_singleton_iff, c₀]
      constructor
      · intro hx
        have hx_mem : x ∈ T.neighborFinset v₀ := (T.mem_neighborFinset v₀ x).mpr (hx 0)
        rwa [hu₀_eq, Finset.mem_singleton] at hx_mem
      · intro hx _
        rw [hx]
        exact (T.mem_neighborFinset v₀ u₀).mp (hu₀_eq ▸ Finset.mem_singleton_self u₀)
    refine ⟨c₀, ?_, fun r₀ _ _ ↦ tree_copCapturesFrom_to_hyperopic hT (hc₀_win r₀)⟩
    rw [hcn_eq]
    exact tree_copCapturesFrom_to_hyperopic hT (hc₀_win u₀)

/-- A finite nonempty simple graph has hyperopic cop number `1` if and only if it is a tree. -/
theorem hyperopicCopNumber_eq_one_iff_isTree [Finite V] [Nonempty V] {G : SimpleGraph V} :
    hyperopicCopNumber G = 1 ↔ G.IsTree := by
  constructor
  · intro h1
    refine ⟨?_, ?_⟩
    · by_contra hnc; have h2 := two_le_hyperopicCopNumber_of_not_connected hnc; omega
    · by_contra hna; have h2 := two_le_hyperopicCopNumber_of_not_isAcyclic hna; omega
  · exact IsTree.hyperopicCopNumber_eq_one

/-- Every nonempty finite path graph `pathGraph n` has hyperopic cop number `1`. -/
theorem hyperopicCopNumber_pathGraph (n : ℕ) [NeZero n] : hyperopicCopNumber (pathGraph n) = 1 :=
  IsTree.hyperopicCopNumber_eq_one (isTree_pathGraph.mpr (NeZero.ne n))

end BonatoCompleteCyclesTrees

end PaperLib.SimpleGraph

module

public import PaperLib.NumberTheory.DiophantineApproximation.CantorRealBase.Parry
public import PaperLib.Dynamics.SymbolicDynamics.Sofic
public import Mathlib.Computability.NFA

/-!
# Greedy `β`-Shift and the Greedy Automaton `𝒜_β` for Alternate Bases

This module defines the greedy shift sets `Δ_β = ⋃ n, D_{β^{(n)}}` and `Σ_β = closure Δ_β`,
the finite prefix and factor languages `Pref(L)` and `Fac(L)` of languages of infinite words
`L ⊆ ℕ → ℕ`, and the finite automaton `𝒜_β` of Charlier–Cisternino (2021, Theorem 48) for an
alternate base `β` whose shifted quasi-greedy expansions `d_{β^{(i)}}^*(1)` are ultimately
periodic, proving that the language accepted from each initial state `q_{i, i, 0}` is precisely
`Pref(D_{β^{(i)}})`.

## Main definitions

* `PaperLib.CantorRealBase.factorSet`: `Fac(L)` for `L ⊆ ℕ → ℕ`.
* `PaperLib.CantorRealBase.greedyDelta`, `PaperLib.CantorRealBase.greedyShift`: `Δ_β` and
  `Σ_β = closure Δ_β`.
* `PaperLib.CantorRealBase.AutomatonState`: finite state type
  `{q_{i, j, k} | i, j < p, k < m i + n i}`.
* `PaperLib.CantorRealBase.greedyAutomaton`: the partial deterministic automaton `𝒜_β` encoded as a
  Mathlib `NFA ℕ (AutomatonState p m n)`.

## Main results

* `PaperLib.CantorRealBase.greedyAutomaton_accessible_iff`: accessibility characterization
  `j ≡ i + k [MOD p]` when `p ∣ n i`.
* `PaperLib.CantorRealBase.greedyAutomaton_acceptsFrom_init`: `𝒜_β` accepts `Pref(D_{β^{(i)}})`
  from `q_{i, i, 0}` (Charlier–Cisternino Theorem 48, forward part).

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences*, Cambridge University Press, 2003,
  `doi:10.1017/cbo9780511546563`.
* É. Charlier and C. Cisternino, *Expansions in Cantor real bases*, Monatsh. Math. **195** (2021),
  585–610, `doi:10.1007/s00605-021-01598-6`.
-/

public section

open Filter Finset Topology Set

namespace PaperLib.CantorRealBase

/-! ### Prefix and factor languages of infinite-word sets -/

section Languages

/-- Elementwise characterization of `w ∈ SymbolicDynamics.FullShift.prefixLanguage L`. -/
private theorem mem_prefixLanguage_iff_forall {L : Set (ℕ → ℕ)} {w : List ℕ} :
    w ∈ SymbolicDynamics.FullShift.prefixLanguage L ↔
      ∃ a ∈ L, ∀ (k : ℕ) (hk : k < w.length), a k = w[k] := by
  simp [SymbolicDynamics.FullShift.mem_prefixLanguage_iff,
    SymbolicDynamics.FullShift.prefixWord_eq_iff]

/-- The set `Fac(L)` of all finite contiguous factors of infinite words in `L ⊆ ℕ → ℕ`. -/
def factorSet (L : Set (ℕ → ℕ)) : Set (List ℕ) :=
  {w : List ℕ | ∃ a ∈ L, ∃ m : ℕ,
    SymbolicDynamics.FullShift.prefixWord (SymbolicDynamics.FullShift.shift m a) w.length = w}

/-- Definitional unfolding of `factorSet`. -/
theorem factorSet_def (L : Set (ℕ → ℕ)) :
    factorSet L =
      {w : List ℕ | ∃ a ∈ L, ∃ m : ℕ,
        SymbolicDynamics.FullShift.prefixWord
          (SymbolicDynamics.FullShift.shift m a) w.length = w} := by rfl

@[grind =]
theorem mem_factorSet_iff {L : Set (ℕ → ℕ)} {w : List ℕ} :
    w ∈ factorSet L ↔
      ∃ a ∈ L, ∃ m : ℕ,
        SymbolicDynamics.FullShift.prefixWord
          (SymbolicDynamics.FullShift.shift m a) w.length = w :=
  Iff.rfl

/-- Elementwise characterization of `w ∈ factorSet L`. -/
theorem mem_factorSet_iff_forall {L : Set (ℕ → ℕ)} {w : List ℕ} :
    w ∈ factorSet L ↔
      ∃ a ∈ L, ∃ m : ℕ, ∀ (k : ℕ) (hk : k < w.length), a (m + k) = w[k] := by
  simp [factorSet, SymbolicDynamics.FullShift.prefixWord_eq_iff,
    SymbolicDynamics.FullShift.shift_apply]

/-- `factorSet` is monotone. -/
theorem factorSet_mono {L₁ L₂ : Set (ℕ → ℕ)} (h : L₁ ⊆ L₂) : factorSet L₁ ⊆ factorSet L₂ := by
  rintro w ⟨a, ha, m, hw⟩
  exact ⟨a, h ha, m, hw⟩

/-- Every prefix of a word in `L` is a factor of `L`. -/
theorem prefixLanguage_subset_factorSet (L : Set (ℕ → ℕ)) :
    SymbolicDynamics.FullShift.prefixLanguage L ⊆ factorSet L := by
  rintro w ⟨a, ha, hw⟩
  exact ⟨a, ha, 0, by simpa using hw⟩

/-- For a shift-invariant set `L`, `Fac(L) = Pref(L)`. -/
theorem factorSet_eq_prefixLanguage_of_shift_invariant {L : Set (ℕ → ℕ)}
    (hL : ∀ a ∈ L, SymbolicDynamics.FullShift.shift 1 a ∈ L) :
    factorSet L = SymbolicDynamics.FullShift.prefixLanguage L := by
  ext w
  exact (SymbolicDynamics.FullShift.mem_prefixLanguage_iff_exists_shift_of_mapsTo hL).symm

/-- Taking the topological closure in `ℕ → ℕ` (with discrete `ℕ`) does not change `Pref(L)`. -/
theorem prefixLanguage_closure (L : Set (ℕ → ℕ)) :
    SymbolicDynamics.FullShift.prefixLanguage (closure L) =
      SymbolicDynamics.FullShift.prefixLanguage L := by
  refine Subset.antisymm ?_ (SymbolicDynamics.FullShift.prefixLanguage_mono subset_closure)
  rintro w ⟨a, ha, hw⟩
  let U : Set (ℕ → ℕ) := {b : ℕ → ℕ | ∀ k < w.length, b k = a k}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ k ∈ Finset.range w.length, (fun b : ℕ → ℕ ↦ b k) ⁻¹' {a k} := by
      ext b; simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun k _ ↦ ?_
    exact (isOpen_discrete {a k}).preimage (continuous_apply k)
  obtain ⟨b, hbU, hbL⟩ := mem_closure_iff.mp ha U hU_open (fun _ _ ↦ rfl)
  refine ⟨b, hbL, ?_⟩
  rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hw ⊢
  refine ⟨hw.1, fun k hk ↦ (hbU k hk).trans (hw.2 k hk)⟩

/-- Taking the topological closure in `ℕ → ℕ` (with discrete `ℕ`) does not change `Fac(L)`. -/
theorem factorSet_closure (L : Set (ℕ → ℕ)) : factorSet (closure L) = factorSet L := by
  refine Subset.antisymm ?_ (factorSet_mono subset_closure)
  rintro w ⟨a, ha, m, hw⟩
  let U : Set (ℕ → ℕ) := {b : ℕ → ℕ | ∀ k < m + w.length, b k = a k}
  have hU_open : IsOpen U := by
    have heq : U = ⋂ k ∈ Finset.range (m + w.length), (fun b : ℕ → ℕ ↦ b k) ⁻¹' {a k} := by
      ext b; simp [U]
    rw [heq]
    refine isOpen_biInter_finset fun k _ ↦ ?_
    exact (isOpen_discrete {a k}).preimage (continuous_apply k)
  obtain ⟨b, hbU, hbL⟩ := mem_closure_iff.mp ha U hU_open (fun _ _ ↦ rfl)
  refine ⟨b, hbL, m, ?_⟩
  rw [SymbolicDynamics.FullShift.prefixWord_eq_iff] at hw ⊢
  refine ⟨hw.1, fun k hk ↦ ?_⟩
  rw [SymbolicDynamics.FullShift.shift_apply, hbU (m + k) (by omega)]
  exact hw.2 k hk

/-- `SymbolicDynamics.FullShift.prefixLanguage` commutes with indexed unions. -/
theorem prefixLanguage_iUnion {ι : Type*} (f : ι → Set (ℕ → ℕ)) :
    SymbolicDynamics.FullShift.prefixLanguage (⋃ i, f i) =
      ⋃ i, SymbolicDynamics.FullShift.prefixLanguage (f i) := by
  ext w
  constructor
  · rintro ⟨a, ha, hw⟩
    rw [mem_iUnion] at ha
    rcases ha with ⟨i, hai⟩
    exact mem_iUnion.mpr ⟨i, a, hai, hw⟩
  · intro hw
    rw [mem_iUnion] at hw
    rcases hw with ⟨i, a, hai, hw⟩
    exact ⟨a, mem_iUnion.mpr ⟨i, hai⟩, hw⟩

end Languages

/-! ### Greedy shift `Δ_β` and `Σ_β` -/

section GreedyShift

variable (β : CantorRealBase)

/-- The union `Δ_β = ⋃_{n ∈ ℕ} D_{β^{(n)}}`. -/
noncomputable def greedyDelta : Set (ℕ → ℕ) := ⋃ n : ℕ, (β.shift n).greedySet

/-- Definitional unfolding of `greedyDelta`. -/
theorem greedyDelta_def : β.greedyDelta = ⋃ n : ℕ, (β.shift n).greedySet := by rfl

/-- The greedy `β`-shift `Σ_β = closure Δ_β`. -/
noncomputable def greedyShift : Set (ℕ → ℕ) := closure β.greedyDelta

/-- Definitional unfolding of `greedyShift`. -/
theorem greedyShift_def : β.greedyShift = closure β.greedyDelta := by rfl

end GreedyShift

/-! ### Finite state space and greedy automaton `𝒜_β` for alternate bases -/

section Automaton

/-- State `q_{i, j, k}` of the automata `𝒜_β` and `𝒜'_β` for an alternate base of length `p`,
with `i, j : Fin p` and `k : Fin (m i + n i)`. -/
@[ext]
structure AutomatonState (p : ℕ) (m n : Fin p → ℕ) where
  /-- Component index `i ∈ {0, ..., p - 1}` of the quasi-expansion being followed. -/
  i : Fin p
  /-- Phase index `j ∈ {0, ..., p - 1}` modulo `p`. -/
  j : Fin p
  /-- Position index `k ∈ {0, ..., m i + n i - 1}` along the periodic representation. -/
  k : Fin (m i + n i)
  deriving DecidableEq

/-- `AutomatonState p m n` is finite for every `p, m, n`. -/
instance instFiniteAutomatonState (p : ℕ) (m n : Fin p → ℕ) :
    Finite (AutomatonState p m n) := by
  let e : AutomatonState p m n ≃ Σ i : Fin p, Fin p × Fin (m i + n i) :=
    { toFun := fun q ↦ ⟨q.i, q.j, q.k⟩
      invFun := fun s ↦ ⟨s.1, s.2.1, s.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact Finite.of_equiv _ e.symm

/-- Construct the initial state `q_{i, i, 0}` when `0 < m i + n i`. -/
def AutomatonState.init {p : ℕ} {m n : Fin p → ℕ} (hpos : ∀ i : Fin p, 0 < m i + n i)
    (i : Fin p) : AutomatonState p m n :=
  ⟨i, i, ⟨0, hpos i⟩⟩

/-- Next index `(j + 1) mod p` in `Fin p`. -/
def finNext {p : ℕ} (j : Fin p) : Fin p :=
  ⟨(j.1 + 1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos j).ne')⟩

@[simp, grind =]
theorem finNext_val {p : ℕ} (j : Fin p) : (finNext j).1 = (j.1 + 1) % p := by rfl

/-- Advance the position index `k` along an ultimately periodic representation `(m_i, n_i)`:
`k + 1` if `k + 1 < m_i + n_i`, otherwise wrap back to `m_i`. -/
def nextPos {m n : ℕ} (hn : 0 < n) (k : Fin (m + n)) : Fin (m + n) :=
  if h : k.1 + 1 < m + n then ⟨k.1 + 1, h⟩ else ⟨m, by omega⟩

/-- The deterministic partial transition function `δ` of the greedy automaton `𝒜_β`,
represented as a Mathlib `NFA ℕ (AutomatonState p m n)`. -/
noncomputable def greedyAutomaton (β : CantorRealBase) {p : ℕ} (m n : Fin p → ℕ)
    (hn : ∀ i : Fin p, 0 < n i) : NFA ℕ (AutomatonState p m n) where
  step q a :=
    let t := (β.shift q.i.1).quasiGreedy q.k.1
    if a = t then
      {⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩}
    else if a < t then
      {AutomatonState.init (fun r ↦ by have := hn r; omega) (finNext q.j)}
    else
      ∅
  start := {q | q.i = q.j ∧ q.k.1 = 0}
  accept := Set.univ

/-- Definitional unfolding of `greedyAutomaton`. -/
theorem greedyAutomaton_def (β : CantorRealBase) {p : ℕ} (m n : Fin p → ℕ)
    (hn : ∀ i : Fin p, 0 < n i) :
    greedyAutomaton β m n hn =
      { step := fun q a ↦
          let t := (β.shift q.i.1).quasiGreedy q.k.1
          if a = t then {⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩}
          else if a < t then
            {AutomatonState.init (fun r ↦ by have := hn r; omega) (finNext q.j)}
          else ∅
        start := {q | q.i = q.j ∧ q.k.1 = 0}
        accept := Set.univ } := by rfl

/-- Transition characterization for `greedyAutomaton`. -/
theorem mem_greedyAutomaton_step_iff {β : CantorRealBase} {p : ℕ} {m n : Fin p → ℕ}
    {hn : ∀ i : Fin p, 0 < n i} {q q' : AutomatonState p m n} {a : ℕ} :
    q' ∈ (greedyAutomaton β m n hn).step q a ↔
      (a = (β.shift q.i.1).quasiGreedy q.k.1 ∧
        q' = ⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩) ∨
      (a < (β.shift q.i.1).quasiGreedy q.k.1 ∧
        q' = AutomatonState.init (fun r ↦ by have := hn r; omega) (finNext q.j)) := by
  simp only [greedyAutomaton]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

/-- A state `q` of `greedyAutomaton` is **phase-consistent** if `(q.i + q.k) % p = q.j`. -/
def AutomatonState.IsPhaseConsistent {p : ℕ} {m n : Fin p → ℕ}
    (q : AutomatonState p m n) : Prop :=
  (q.i.1 + q.k.1) % p = q.j.1

/-- Modular arithmetic helper: `(a % p + b) % p = (a + b) % p`. -/
private theorem add_mod_left_cancel (a b p : ℕ) : (a % p + b) % p = (a + b) % p := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `greedyAutomaton` preserves phase consistency when `p ∣ n i` for all `i`. -/
theorem greedyAutomaton_step_phaseConsistent {β : CantorRealBase} {p : ℕ} {m n : Fin p → ℕ}
    {hn : ∀ i : Fin p, 0 < n i} (hdvd : ∀ i : Fin p, p ∣ n i)
    {q q' : AutomatonState p m n} {a : ℕ}
    (hq : q.IsPhaseConsistent) (hstep : q' ∈ (greedyAutomaton β m n hn).step q a) :
    q'.IsPhaseConsistent := by
  rw [mem_greedyAutomaton_step_iff] at hstep
  rcases hstep with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp only [AutomatonState.IsPhaseConsistent, finNext_val, nextPos]
    split_ifs with hlt
    · simp only
      rw [← hq, add_mod_left_cancel, Nat.add_assoc]
    · simp only
      have hk_eq : q.k.1 + 1 = m q.i + n q.i := by omega
      obtain ⟨c, hc⟩ := hdvd q.i
      have h1 : (q.i.1 + m q.i) % p = (q.i.1 + (m q.i + n q.i)) % p := by
        have hadd : q.i.1 + (m q.i + n q.i) = (q.i.1 + m q.i) + p * c := by omega
        rw [hadd, Nat.add_mul_mod_self_left]
      rw [h1, ← hk_eq, ← hq, add_mod_left_cancel, Nat.add_assoc]
  · simp [AutomatonState.IsPhaseConsistent, AutomatonState.init]

/-- Accessibility characterization for `𝒜_β`:
if `p ∣ n i` for all `i`, then a state `q` is reachable from `𝒜_β.start` if and only if
`(q.i + q.k) % p = q.j`. -/
theorem greedyAutomaton_accessible_iff {β : CantorRealBase} {p : ℕ} {m n : Fin p → ℕ}
    (hn : ∀ i : Fin p, 0 < n i) (hdvd : ∀ i : Fin p, p ∣ n i)
    (q : AutomatonState p m n) :
    (∃ w : List ℕ, q ∈ (greedyAutomaton β m n hn).evalFrom (greedyAutomaton β m n hn).start w) ↔
      q.IsPhaseConsistent := by
  constructor
  · rintro ⟨w, hw⟩
    rw [NFA.mem_evalFrom_iff_exists] at hw
    rcases hw with ⟨q₀, hq₀, hrun⟩
    have hq₀_pc : q₀.IsPhaseConsistent := by
      rcases hq₀ with ⟨hij, hk0⟩
      simp [AutomatonState.IsPhaseConsistent, hij, hk0, Nat.mod_eq_of_lt q₀.j.2]
    clear hq₀
    induction w generalizing q₀ with
    | nil =>
      simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at hrun
      exact hrun ▸ hq₀_pc
    | cons a w ih =>
      simp only [NFA.evalFrom_cons, NFA.stepSet_singleton] at hrun
      rw [NFA.mem_evalFrom_iff_exists] at hrun
      rcases hrun with ⟨q₁, hstep, hrest⟩
      exact ih q₁ hrest (greedyAutomaton_step_phaseConsistent hdvd hq₀_pc hstep)
  · intro hq
    have hpos : ∀ r : Fin p, 0 < m r + n r := fun r ↦ by have := hn r; omega
    have hreach : ∀ k : ℕ, (hk : k < m q.i + n q.i) →
        ∃ w : List ℕ,
          (⟨q.i, ⟨(q.i.1 + k) % p, Nat.mod_lt _ (Fin.pos q.i)⟩, ⟨k, hk⟩⟩ :
            AutomatonState p m n) ∈
            (greedyAutomaton β m n hn).evalFrom
              {AutomatonState.init hpos q.i} w := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨[], ?_⟩
        simp [AutomatonState.init, Nat.mod_eq_of_lt q.i.2]
      | succ k ih =>
        obtain ⟨w, hw⟩ := ih (by omega)
        let qk : AutomatonState p m n :=
          ⟨q.i, ⟨(q.i.1 + k) % p, Nat.mod_lt _ (Fin.pos q.i)⟩, ⟨k, by omega⟩⟩
        refine ⟨w ++ [(β.shift q.i.1).quasiGreedy k], ?_⟩
        rw [NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
        refine ⟨qk, hw, ?_⟩
        rw [mem_greedyAutomaton_step_iff]
        left
        refine ⟨rfl, ?_⟩
        have hj : (⟨(q.i.1 + (k + 1)) % p, Nat.mod_lt _ (Fin.pos q.i)⟩ : Fin p) = finNext qk.j := by
          ext
          simp only [finNext_val, qk]
          rw [add_mod_left_cancel, Nat.add_assoc]
        have hk' : (⟨k + 1, hk⟩ : Fin (m q.i + n q.i)) = nextPos (hn q.i) qk.k := by
          ext
          simp [nextPos, hk, qk]
        exact congrArg₂ (AutomatonState.mk q.i) hj hk'
    obtain ⟨w, hw⟩ := hreach q.k.1 q.k.2
    have hq_eq : (⟨q.i, ⟨(q.i.1 + q.k.1) % p, Nat.mod_lt _ (Fin.pos q.i)⟩, ⟨q.k.1, q.k.2⟩⟩ :
        AutomatonState p m n) = q := by
      ext
      · rfl
      · exact hq
      · rfl
    rw [hq_eq] at hw
    refine ⟨w, ?_⟩
    rw [NFA.mem_evalFrom_iff_exists]
    exact ⟨AutomatonState.init hpos q.i, ⟨rfl, rfl⟩, hw⟩

/-- Relating `nextPos` iteration to the underlying periodic position of `d_{β^{(i)}}^*(1)`. -/
private theorem quasiGreedy_nextPos {β : CantorRealBase} {p : ℕ} {m n : Fin p → ℕ}
    {hn : ∀ i : Fin p, 0 < n i}
    (hper : ∀ i : Fin p, ∀ k ≥ m i,
      (β.shift i.1).quasiGreedy (k + n i) = (β.shift i.1).quasiGreedy k)
    (i : Fin p) (k : Fin (m i + n i)) (r : ℕ) :
    (β.shift i.1).quasiGreedy ((nextPos (hn i) k).1 + r) =
      (β.shift i.1).quasiGreedy (k.1 + (r + 1)) := by
  simp only [nextPos]
  split_ifs with hlt
  · simp only; congr 1; omega
  · simp only
    have heq1 : k.1 + (r + 1) = (m i + r) + n i := by omega
    rw [heq1, hper i (m i + r) (by omega)]

/-- Factor out the equivalence between `w ∈ Pref(D_{β^{(j)}})` and the block-split condition
at index `j`. -/
private theorem mem_prefixLanguage_greedySet_iff_split {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (j : ℕ) (w : List ℕ) :
    w ∈ SymbolicDynamics.FullShift.prefixLanguage (β.shift j).greedySet ↔
      (∀ (r : ℕ) (hr : r < w.length), w[r] = (β.shift j).quasiGreedy r) ∨
      ∃ (r : ℕ) (hr : r < w.length),
        (∀ (s : ℕ) (hs : s < r), w[s]'(by omega) = (β.shift j).quasiGreedy s) ∧
        w[r] < (β.shift j).quasiGreedy r ∧
        w.drop (r + 1) ∈
          SymbolicDynamics.FullShift.prefixLanguage (β.shift ((j + r + 1) % p)).greedySet := by
  constructor
  · intro hw
    rw [mem_prefixLanguage_iff_forall] at hw
    rcases hw with ⟨b, hbD, hb_pref⟩
    obtain ⟨n₀, w₀, c, hw₀_block, hcD, rfl⟩ :=
      (β.shift j).mem_greedySet_iff_exists_greedyBlockSet.mp hbD
    obtain ⟨hn₀, hw₀_len, hw₀_pref, hw₀_lt⟩ := mem_greedyBlockSet_iff.mp hw₀_block
    by_cases hwle : w.length ≤ n₀ - 1
    · left
      intro s hs
      have h1 := hb_pref s hs
      rw [PiNat.prependWord_apply_of_lt (by omega)] at h1
      exact h1.symm.trans (hw₀_pref s (by omega))
    · push Not at hwle
      right
      refine ⟨n₀ - 1, by omega, fun s hs ↦ ?_, ?_, ?_⟩
      · have h1 := hb_pref s (by omega)
        rw [PiNat.prependWord_apply_of_lt (by omega)] at h1
        exact h1.symm.trans (hw₀_pref s hs)
      · have h1 := hb_pref (n₀ - 1) (by omega)
        rw [PiNat.prependWord_apply_of_lt (by omega)] at h1
        exact h1 ▸ hw₀_lt
      · rw [mem_prefixLanguage_iff_forall]
        have hcD' : c ∈ (β.shift ((j + (n₀ - 1) + 1) % p)).greedySet := by
          have hshift_eq : (β.shift j).shift n₀ = β.shift ((j + (n₀ - 1) + 1) % p) := by
            rw [shift_shift, hβ.shift_mod]; congr 1; omega
          rwa [hshift_eq] at hcD
        refine ⟨c, hcD', fun s hs ↦ ?_⟩
        simp only [List.getElem_drop]
        have hidx : n₀ - 1 + 1 + s < w.length := by simp at hs; omega
        have h1 := hb_pref (n₀ - 1 + 1 + s) hidx
        rw [PiNat.prependWord_apply_of_le (by omega)] at h1
        have hsub : n₀ - 1 + 1 + s - w₀.length = s := by omega
        rwa [hsub] at h1
  · rintro (hmatch | ⟨r, hr, hpref, hlt, hdrop⟩)
    · rw [mem_prefixLanguage_iff_forall]
      obtain ⟨b, hbD, hb_pref⟩ := (β.shift j).exists_mem_greedySet_prefix_quasiGreedy w.length
      exact ⟨b, hbD, fun s hs ↦ (hb_pref s hs).trans (hmatch s hs).symm⟩
    · rw [mem_prefixLanguage_iff_forall] at hdrop ⊢
      rcases hdrop with ⟨b, hbD, hb_pref⟩
      let w₀ : List ℕ := w.take (r + 1)
      have hw₀_len : w₀.length = r + 1 := by simp [w₀]; omega
      have hw₀_block : w₀ ∈ (β.shift j).greedyBlockSet (r + 1) := by
        rw [mem_greedyBlockSet_iff]
        refine ⟨Nat.succ_pos r, hw₀_len, fun s hs ↦ ?_, ?_⟩
        · simpa [w₀, List.getElem_take] using hpref s (by omega)
        · simpa [w₀, List.getElem_take] using hlt
      have hbD' : b ∈ ((β.shift j).shift (r + 1)).greedySet := by
        have hshift_eq : (β.shift j).shift (r + 1) = β.shift ((j + r + 1) % p) := by
          rw [shift_shift, ← hβ.shift_mod, Nat.add_assoc]
        rwa [hshift_eq]
      refine ⟨PiNat.prependWord w₀ b,
        (β.shift j).mem_greedySet_iff_exists_greedyBlockSet.mpr
          ⟨r + 1, w₀, b, hw₀_block, hbD', rfl⟩, fun s hs ↦ ?_⟩
      by_cases hs' : s < r + 1
      · rw [PiNat.prependWord_apply_of_lt (by omega)]; simp [w₀]
      · rw [PiNat.prependWord_apply_of_le (by omega), hw₀_len]
        have h1 := hb_pref (s - (r + 1)) (by simp; omega)
        simp only [List.getElem_drop] at h1
        have hadd : r + 1 + (s - (r + 1)) = s := by omega
        exact h1.trans (by congr 1)

/-- Helper: following a word `w` from state `q` in `𝒜_β` matches a prefix of `a ∈ D_{β^{(j)}}`
that begins by matching `d_{β^{(i)}}^*(1)` from position `k` until the first drop below it. -/
private theorem greedyAutomaton_evalFrom_spec {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {m n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i)
    (hdvd : ∀ i : Fin p, p ∣ n i)
    (hper : ∀ i : Fin p, ∀ k ≥ m i,
      (β.shift i.1).quasiGreedy (k + n i) = (β.shift i.1).quasiGreedy k) :
    ∀ (w : List ℕ) (q : AutomatonState p m n), q.IsPhaseConsistent →
      ((∃ q', q' ∈ (greedyAutomaton β m n hn).evalFrom {q} w) ↔
        (∀ (r : ℕ) (hr : r < w.length),
          w[r] = (β.shift q.i.1).quasiGreedy (q.k.1 + r)) ∨
        ∃ (r : ℕ) (hr : r < w.length),
          (∀ (s : ℕ) (hs : s < r), w[s]'(by omega) = (β.shift q.i.1).quasiGreedy (q.k.1 + s)) ∧
          w[r] < (β.shift q.i.1).quasiGreedy (q.k.1 + r) ∧
          w.drop (r + 1) ∈
            SymbolicDynamics.FullShift.prefixLanguage
              (β.shift ((q.j.1 + r + 1) % p)).greedySet) := by
  intro w
  induction w with
  | nil =>
    intro q _
    constructor
    · intro _; left; intro r hr; exact absurd hr (Nat.not_lt_zero r)
    · intro _; exact ⟨q, by simp⟩
  | cons a v ih =>
    intro q hq
    have hpos : ∀ r : Fin p, 0 < m r + n r := fun r ↦ by have := hn r; omega
    simp only [NFA.evalFrom_cons, NFA.stepSet_singleton]
    have hstep_iff : (∃ q', q' ∈ (greedyAutomaton β m n hn).evalFrom
          ((greedyAutomaton β m n hn).step q a) v) ↔
        ∃ q₁ ∈ (greedyAutomaton β m n hn).step q a,
          ∃ q', q' ∈ (greedyAutomaton β m n hn).evalFrom {q₁} v := by
      constructor
      · rintro ⟨q', hq'⟩
        rw [NFA.mem_evalFrom_iff_exists] at hq'
        rcases hq' with ⟨q₁, hq₁, hrun⟩
        exact ⟨q₁, hq₁, q', hrun⟩
      · rintro ⟨q₁, hq₁, q', hrun⟩
        exact ⟨q', NFA.mem_evalFrom_iff_exists.mpr ⟨q₁, hq₁, hrun⟩⟩
    rw [hstep_iff]
    set t := (β.shift q.i.1).quasiGreedy q.k.1
    constructor
    · rintro ⟨q₁, hstep, hrun⟩
      have hq₁_pc := greedyAutomaton_step_phaseConsistent hdvd hq hstep
      rw [mem_greedyAutomaton_step_iff] at hstep
      rcases hstep with ⟨ha_eq, rfl⟩ | ⟨ha_lt, rfl⟩
      · have hv_iff := (ih ⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩ hq₁_pc).mp hrun
        rcases hv_iff with hmatch | ⟨r, hr, hpref, hlt, hdrop⟩
        · left
          intro r hr
          cases r with
          | zero => simpa using ha_eq
          | succ r =>
            have hr' : r < v.length := by simpa using hr
            have hm := hmatch r hr'
            rwa [quasiGreedy_nextPos hper q.i q.k r] at hm
        · right
          refine ⟨r + 1, by simpa using Nat.succ_lt_succ hr, ?_, ?_, ?_⟩
          · intro s hs
            cases s with
            | zero => simpa using ha_eq
            | succ s =>
              have hs' : s < r := Nat.lt_of_succ_lt_succ hs
              have hp := hpref s hs'
              rwa [quasiGreedy_nextPos hper q.i q.k s] at hp
          · have hm := hlt
            rwa [quasiGreedy_nextPos hper q.i q.k r] at hm
          · have hmod : ((finNext q.j).1 + r + 1) % p = (q.j.1 + (r + 1) + 1) % p := by
              simp only [finNext_val]
              rw [Nat.add_assoc, add_mod_left_cancel]
              congr 1; omega
            change v.drop (r + 1) ∈
              SymbolicDynamics.FullShift.prefixLanguage
                (β.shift ((q.j.1 + (r + 1) + 1) % p)).greedySet
            rwa [← hmod]
      · right
        refine ⟨0, by simp, fun s hs ↦ absurd hs (Nat.not_lt_zero s), by simpa using ha_lt, ?_⟩
        have hv_iff := (ih (AutomatonState.init hpos (finNext q.j)) hq₁_pc).mp hrun
        simp only [AutomatonState.init, zero_add] at hv_iff
        change v ∈
          SymbolicDynamics.FullShift.prefixLanguage (β.shift ((q.j.1 + 0 + 1) % p)).greedySet
        have hmod : (q.j.1 + 0 + 1) % p = (finNext q.j).1 := by simp
        rw [hmod]
        exact (mem_prefixLanguage_greedySet_iff_split hβ (finNext q.j).1 v).mpr hv_iff
    · intro hcond
      rcases hcond with hmatch | ⟨r, hr, hpref, hlt, hdrop⟩
      · have ha_eq : a = t := by
          have h0 := hmatch 0 (by simp)
          simpa [t] using h0
        let q₁ : AutomatonState p m n := ⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩
        have hstep : q₁ ∈ (greedyAutomaton β m n hn).step q a := by
          rw [mem_greedyAutomaton_step_iff]
          exact Or.inl ⟨ha_eq, rfl⟩
        have hq₁_pc := greedyAutomaton_step_phaseConsistent hdvd hq hstep
        refine ⟨q₁, hstep, (ih q₁ hq₁_pc).mpr (Or.inl fun s hs ↦ ?_)⟩
        have hm := hmatch (s + 1) (by simpa using Nat.succ_lt_succ hs)
        simpa [q₁, quasiGreedy_nextPos hper q.i q.k s] using hm
      · cases r with
        | zero =>
          have ha_lt : a < t := by simpa [t] using hlt
          let q₁ : AutomatonState p m n := AutomatonState.init hpos (finNext q.j)
          have hstep : q₁ ∈ (greedyAutomaton β m n hn).step q a := by
            rw [mem_greedyAutomaton_step_iff]
            exact Or.inr ⟨ha_lt, rfl⟩
          have hq₁_pc := greedyAutomaton_step_phaseConsistent hdvd hq hstep
          refine ⟨q₁, hstep, (ih q₁ hq₁_pc).mpr ?_⟩
          have hmod : (q.j.1 + 0 + 1) % p = (finNext q.j).1 := by simp
          rw [hmod] at hdrop
          simp only [List.drop_succ_cons, List.drop_zero] at hdrop
          simpa [q₁, AutomatonState.init] using
            (mem_prefixLanguage_greedySet_iff_split hβ (finNext q.j).1 v).mp hdrop
        | succ r =>
          have ha_eq : a = t := by
            have h0 := hpref 0 (Nat.succ_pos r)
            simpa [t] using h0
          let q₁ : AutomatonState p m n := ⟨q.i, finNext q.j, nextPos (hn q.i) q.k⟩
          have hstep : q₁ ∈ (greedyAutomaton β m n hn).step q a := by
            rw [mem_greedyAutomaton_step_iff]
            exact Or.inl ⟨ha_eq, rfl⟩
          have hq₁_pc := greedyAutomaton_step_phaseConsistent hdvd hq hstep
          refine ⟨q₁, hstep, (ih q₁ hq₁_pc).mpr (Or.inr ⟨r, by simpa using hr,
            fun s hs ↦ ?_, ?_, ?_⟩)⟩
          · have hp := hpref (s + 1) (Nat.succ_lt_succ hs)
            simpa [q₁, quasiGreedy_nextPos hper q.i q.k s] using hp
          · simpa [q₁, quasiGreedy_nextPos hper q.i q.k r] using hlt
          · have hmod : ((finNext q.j).1 + r + 1) % p = (q.j.1 + (r + 1) + 1) % p := by
              simp only [finNext_val]
              rw [Nat.add_assoc, add_mod_left_cancel]
              congr 1; omega
            change v.drop (r + 1) ∈
              SymbolicDynamics.FullShift.prefixLanguage
                (β.shift (((finNext q.j).1 + r + 1) % p)).greedySet
            rw [hmod]
            exact hdrop

/-- **Language of the greedy automaton `𝒜_β`**:
for an alternate base `β` of length `p` whose shifted quasi-greedy expansions `d_{β^{(i)}}^*(1)`
are ultimately periodic with preperiods `m i` and periods `n i > 0` divisible by `p`, the language
accepted in `𝒜_β` from the initial state `q_{i, i, 0}` equals `Pref(D_{β^{(i)}})`. -/
theorem greedyAutomaton_acceptsFrom_init {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) {m n : Fin p → ℕ} (hn : ∀ i : Fin p, 0 < n i)
    (hdvd : ∀ i : Fin p, p ∣ n i)
    (hper : ∀ i : Fin p, ∀ k ≥ m i,
      (β.shift i.1).quasiGreedy (k + n i) = (β.shift i.1).quasiGreedy k)
    (i : Fin p) (w : List ℕ) :
    w ∈ (greedyAutomaton β m n hn).acceptsFrom
        {AutomatonState.init (fun r ↦ by have := hn r; omega) i} ↔
      w ∈ SymbolicDynamics.FullShift.prefixLanguage (β.shift i.1).greedySet := by
  have hpos : ∀ r : Fin p, 0 < m r + n r := fun r ↦ by have := hn r; omega
  let q₀ : AutomatonState p m n := AutomatonState.init hpos i
  have hq₀_pc : q₀.IsPhaseConsistent := by
    simp [q₀, AutomatonState.IsPhaseConsistent, AutomatonState.init, Nat.mod_eq_of_lt i.2]
  have hacc : w ∈ (greedyAutomaton β m n hn).acceptsFrom {q₀} ↔
      ∃ q', q' ∈ (greedyAutomaton β m n hn).evalFrom {q₀} w := by
    simp [NFA.mem_acceptsFrom, greedyAutomaton]
  rw [hacc, greedyAutomaton_evalFrom_spec hβ hn hdvd hper w q₀ hq₀_pc]
  simp only [q₀, AutomatonState.init, zero_add]
  exact (mem_prefixLanguage_greedySet_iff_split hβ i.1 w).symm

end Automaton

end PaperLib.CantorRealBase

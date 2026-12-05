module

public import PaperLib.Computability.Complexity.BlumShubSmale.Basic

import PaperLib.Computability.Complexity.BlumShubSmale.Simulation
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blum–Shub–Smale Machines: Boolean Closure Properties and Post's Theorem

This module proves the fundamental Boolean closure properties for Blum–Shub–Smale (BSS)
decidable and semidecidable sets over an arbitrary ordered ring `R`, built on
`PaperLib.Computability.Complexity.BlumShubSmale.Basic` and
`PaperLib.Computability.Complexity.BlumShubSmale.Simulation`:

- **Complement and normal forms**: complementation of BSS-decidable sets (`IsBSSDecidable.compl`),
  unique-output normal form for BSS-semidecidable sets (`isBSSSemidecidable_iff_unique_output`),
  and embedding of BSS-decidable sets into BSS-semidecidable sets
  (`IsBSSDecidable.isBSSSemidecidable`).
- **Four-track dovetailing machine**: simultaneous lockstep simulation of two BSS machines `M₁`
  and `M₂` on a four-track interleaved tape (`combineMachine`) with head-position markers,
  proving Post's theorem (`IsBSSDecidable.of_semidecidable_and_compl`).
- **Union and intersection closure**: `IsBSSSemidecidable.union`, `IsBSSSemidecidable.inter`,
  `IsBSSDecidable.union`, and `IsBSSDecidable.inter`.

## Main results

- `PaperLib.Computability.IsBSSDecidable.compl`: closure of `IsBSSDecidable` under complementation.
- `PaperLib.Computability.isBSSSemidecidable_iff_unique_output`: unique halting `.output` node
  normal form.
- `PaperLib.Computability.IsBSSDecidable.isBSSSemidecidable`: every BSS-decidable set is
  BSS-semidecidable.
- `PaperLib.Computability.IsBSSDecidable.of_semidecidable_and_compl`: Post's characterization of
  BSS-decidability via semidecidability of a set and its complement.
- `PaperLib.Computability.IsBSSSemidecidable.union`,
  `PaperLib.Computability.IsBSSSemidecidable.inter`, `PaperLib.Computability.IsBSSDecidable.union`,
  `PaperLib.Computability.IsBSSDecidable.inter`: closure of BSS-semidecidable and BSS-decidable
  sets under union and intersection.

## References

- L. Blum, M. Shub, and S. Smale, *On a theory of computation and complexity over the real
  numbers: NP-completeness, recursive functions and universal machines*, Bulletin of the American
  Mathematical Society 21 (1989), no. 1, 1–46, doi:10.1090/s0273-0979-1989-15750-9.
- L. Blum, F. Cucker, M. Shub, and S. Smale, *Complexity and Real Computation*, Springer-Verlag,
  1998, ISBN 978-0-387-98281-6, doi:10.1007/978-1-4612-0701-6.
- E. L. Post, *Recursively enumerable sets of positive integers and their decision problems*,
  Bulletin of the American Mathematical Society 50 (1944), 284–316,
  doi:10.1090/s0002-9904-1944-08111-1.
-/

public section

namespace PaperLib.Computability

section ClosureProperties

private abbrev ComplState (n : ℕ) : Type := Fin n ⊕ Fin 2

private noncomputable def complNode {R : Type*} [Ring R] {N : ℕ} (M : BSSMachine R N 1)
    (s : ComplState M.numNodes) : GraphNode R (ComplState M.numNodes) :=
  match s with
  | .inl q => liftNode M Sum.inl (fun _ ↦ .compute (.const 1 1) (.inr 0)) q
  | .inr ⟨0, _⟩ => .compute (.sub 0 1 0) (.inr 1)
  | .inr ⟨1, _⟩ => .output

/-- The complement of a BSS-decidable subset of `Fin N → R` is BSS-decidable. -/
theorem IsBSSDecidable.compl {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A : Set (Fin N → R)} (hA : IsBSSDecidable A) : IsBSSDecidable Aᶜ := by
  rw [isBSSDecidable_iff_exists_eval] at hA ⊢; obtain ⟨M, h1, h0⟩ := hA
  let M' : BSSMachine R N 1 := mkGraphMachine (.inl M.start) (complNode M)
  let Rel : BSSConfig R M.numNodes → BSSConfig R M'.numNodes → Prop :=
    fun cfg cfg' ↦ cfg' = mkGraphConfig (σ := ComplState M.numNodes) (.inl cfg.node) cfg.head
      cfg.tape
  have hsim := simulation_runFrom M M' Rel (fun out out' ↦ ∀ j : Fin 1, out' j = 1 - out j) (by
    intro cfg cfg' hrel; subst hrel; refine ⟨fun out hs ↦ ?_, fun cfg₁ hs ↦ ?_⟩
    · obtain ⟨hnode, rfl⟩ := (step_eq_inl_iff M cfg out).mp hs
      let t₁ := (BSSOp.const 1 (1 : R)).apply cfg.head cfg.tape
      let t₂ := (BSSOp.sub 0 1 0 : BSSOp R).apply cfg.head t₁
      have hc0 : complNode M (.inl cfg.node) = .compute (.const 1 1) (.inr 0) := by
        simp [complNode, hnode]
      have hc1 : complNode M (.inr 0) = .compute (.sub 0 1 0) (.inr 1) := by simp [complNode]
      have hout : complNode M (.inr 1) = .output := by simp [complNode]
      refine ⟨3, fun j : Fin 1 ↦ t₂ (cfg.head + (j.1 : ℤ)), ?_, fun j ↦ ?_⟩
      · rw [M'.runFrom_succ_of_step_inr 2 (step_mkGraphMachine_of_compute hc0),
          M'.runFrom_succ_of_step_inr 1 (step_mkGraphMachine_of_compute hc1),
          M'.runFrom_succ_of_step_inl 0 (step_mkGraphMachine_of_output hout)]
      · fin_cases j
        have h1' : t₁ (cfg.head + 1) = 1 :=
          BSSOp.apply_self cfg.head (BSSOp.const 1 (1 : R)) cfg.tape
        have h0' : t₁ (cfg.head + 0) = cfg.tape cfg.head := by
          dsimp only [t₁]
          rw [BSSOp.apply_of_ne cfg.head (BSSOp.const 1 (1 : R)) cfg.tape (by simp), add_zero]
        have h2' : t₂ (cfg.head + 0) = t₁ (cfg.head + 1) - t₁ (cfg.head + 0) :=
          BSSOp.apply_self cfg.head (BSSOp.sub 0 1 0 : BSSOp R) t₁
        dsimp only; rw [Nat.cast_zero, h2', h1', h0', add_zero]
    · exact ⟨1, mkGraphConfig (σ := ComplState M.numNodes) (.inl cfg₁.node) cfg₁.head cfg₁.tape,
        le_refl 1, reachesIn_one M' (step_mkGraphMachine_liftNode (σ := ComplState M.numNodes)
          (nodes := complNode M) M Sum.inl (fun _ ↦ .compute (.const 1 1) (.inr 0))
          (fun _ ↦ rfl) hs), rfl⟩)
  refine ⟨M', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (M.mem_eval_iff x _).mp (h0 x hx)
    obtain ⟨m, out', hm, hout⟩ := (hsim (M.initConfig x) (M'.initConfig x) rfl).1 n _ hn
    have hout' : out' = fun _ : Fin 1 ↦ 1 := by ext j; rw [hout j]; simp
    exact (M'.mem_eval_iff x _).mpr ⟨m, hout' ▸ hm⟩
  · rw [Set.notMem_compl_iff] at hx
    obtain ⟨n, hn⟩ := (M.mem_eval_iff x _).mp (h1 x hx)
    obtain ⟨m, out', hm, hout⟩ := (hsim (M.initConfig x) (M'.initConfig x) rfl).1 n _ hn
    have hout' : out' = fun _ : Fin 1 ↦ 0 := by ext j; rw [hout j]; simp
    exact (M'.mem_eval_iff x _).mpr ⟨m, hout' ▸ hm⟩

private abbrev UniqueOutState (n : ℕ) : Type := Fin n ⊕ Unit

private noncomputable def uniqueOutNode {R : Type*} {N : ℕ} (M : BSSMachine R N 0)
    (s : UniqueOutState M.numNodes) : GraphNode R (UniqueOutState M.numNodes) :=
  match s with
  | .inl q => liftNode M Sum.inl (fun _ ↦ .input (.inr ())) q
  | .inr () => .output

/-- A subset `A : Set (Fin N → R)` is BSS-semidecidable iff it is the halting domain of a BSS
machine `M : BSSMachine R N 1` having a unique `.output` node. -/
theorem isBSSSemidecidable_iff_unique_output {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (A : Set (Fin N → R)) :
    IsBSSSemidecidable A ↔
      ∃ M : BSSMachine R N 1, (∃! q, M.nodes q = .output) ∧ ∀ x, (M.eval x).Dom ↔ x ∈ A := by
  constructor
  · rintro ⟨M, hM⟩
    let M' : BSSMachine R N 1 := mkGraphMachine (.inl M.start) (uniqueOutNode M)
    let e := Fintype.equivFin (UniqueOutState M.numNodes)
    have huniq : ∃! q, M'.nodes q = .output := by
      refine ⟨e (.inr ()), ?_, fun q hq ↦ ?_⟩
      · dsimp only [M', e]; rw [mkGraphMachine_nodes_equivFin]; rfl
      · rcases hs : e.symm q with q₀ | ⟨⟩
        · have hq' : q = e (.inl q₀) := e.symm_apply_eq.mp hs
          rw [hq'] at hq; dsimp only [M', e] at hq; rw [mkGraphMachine_nodes_equivFin] at hq
          dsimp only [uniqueOutNode] at hq
          cases hnode : M.nodes q₀ with
          | input nxt => rw [liftNode_of_input _ _ _ hnode] at hq; simp at hq
          | compute op nxt => rw [liftNode_of_compute _ _ _ hnode] at hq; simp at hq
          | branch src l e' g => rw [liftNode_of_branch _ _ _ hnode] at hq; simp at hq
          | shift dir nxt => rw [liftNode_of_shift _ _ _ hnode] at hq; simp at hq
          | output => rw [liftNode_of_output _ _ _ hnode] at hq; simp at hq
        · exact e.symm.injective (by simp [hs])
    let Rel : BSSConfig R M.numNodes → BSSConfig R M'.numNodes → Prop :=
      fun cfg cfg' ↦ cfg' = mkGraphConfig (σ := UniqueOutState M.numNodes) (.inl cfg.node) cfg.head
        cfg.tape
    have hsim := simulation_runFrom M M' Rel (fun _ _ ↦ True) (by
      intro cfg cfg' hrel; subst hrel; refine ⟨fun out hs ↦ ?_, fun cfg₁ hs ↦ ?_⟩
      · obtain ⟨hnode, rfl⟩ := (step_eq_inl_iff M cfg out).mp hs
        have hin : uniqueOutNode M (.inl cfg.node) = .input (.inr ()) := by
          simp [uniqueOutNode, hnode]
        have hout : uniqueOutNode M (.inr ()) = .output := by simp [uniqueOutNode]
        exact ⟨2, _, by
          rw [M'.runFrom_succ_of_step_inr 1 (step_mkGraphMachine_of_input hin),
            M'.runFrom_succ_of_step_inl 0 (step_mkGraphMachine_of_output hout)], trivial⟩
      · exact ⟨1, mkGraphConfig (σ := UniqueOutState M.numNodes) (.inl cfg₁.node) cfg₁.head
            cfg₁.tape, le_refl 1,
          reachesIn_one M' (step_mkGraphMachine_liftNode (σ := UniqueOutState M.numNodes)
            (nodes := uniqueOutNode M) M Sum.inl (fun _ ↦ .input (.inr ())) (fun _ ↦ rfl) hs),
          rfl⟩)
    refine ⟨M', huniq, fun x ↦ ?_⟩
    rw [← hM x, M'.dom_eval_iff, M.dom_eval_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ let ⟨out', ho⟩ := Option.isSome_iff_exists.mp hm
        let ⟨n, out, hn, _⟩ := (hsim (M.initConfig x) (M'.initConfig x) rfl).2 m out' ho
        ⟨n, by rw [BSSMachine.runSteps_def, hn]; rfl⟩,
      fun ⟨n, hn⟩ ↦ let ⟨out, ho⟩ := Option.isSome_iff_exists.mp hn
        let ⟨m, out', hm, _⟩ := (hsim (M.initConfig x) (M'.initConfig x) rfl).1 n out ho
        ⟨m, by rw [BSSMachine.runSteps_def, hm]; rfl⟩⟩
  · rintro ⟨M, _, hM⟩
    let M₀ : BSSMachine R N 0 := ⟨M.numNodes, M.start, M.nodes⟩
    refine ⟨M₀, fun x ↦ ?_⟩
    rw [← hM x, M₀.dom_eval_iff, M.dom_eval_iff]
    suffices ∀ n (cfg : BSSConfig R M.numNodes),
        (M.runFrom n cfg).isSome ↔ (M₀.runFrom n cfg).isSome by
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, (this n (M.initConfig x)).mpr hn⟩,
        fun ⟨n, hn⟩ ↦ ⟨n, (this n (M.initConfig x)).mp hn⟩⟩
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro cfg; rw [M.runFrom_succ, M₀.runFrom_succ]
      cases hs : M.step cfg with
      | inl out =>
        obtain ⟨hnode, _⟩ := (step_eq_inl_iff M cfg out).mp hs
        simp [M₀.step_of_output cfg hnode]
      | inr cfg' =>
        have hs₀ : M₀.step cfg = .inr cfg' := by
          cases hnd : M.nodes cfg.node with
          | input nxt =>
            rw [M.step_of_input cfg hnd] at hs; cases Sum.inr.inj hs
            exact M₀.step_of_input cfg hnd
          | compute op nxt =>
            rw [M.step_of_compute cfg hnd] at hs; cases Sum.inr.inj hs
            exact M₀.step_of_compute cfg hnd
          | branch src l e g =>
            rcases lt_trichotomy (cfg.tape (cfg.head + src)) 0 with hv | hv | hv
            · rw [M.step_of_branch_lt cfg hnd hv] at hs; cases Sum.inr.inj hs
              exact M₀.step_of_branch_lt cfg hnd hv
            · rw [M.step_of_branch_eq cfg hnd hv] at hs; cases Sum.inr.inj hs
              exact M₀.step_of_branch_eq cfg hnd hv
            · rw [M.step_of_branch_gt cfg hnd hv] at hs; cases Sum.inr.inj hs
              exact M₀.step_of_branch_gt cfg hnd hv
          | shift dir nxt =>
            rw [M.step_of_shift cfg hnd] at hs; cases Sum.inr.inj hs
            exact M₀.step_of_shift cfg hnd
          | output => rw [M.step_of_output cfg hnd] at hs; simp at hs
        rw [hs₀]; exact ih cfg'

private abbrev SemiOfDecState (n : ℕ) : Type := Fin n ⊕ Fin 2

private noncomputable def semiOfDecNode {R : Type*} {N : ℕ} (M : BSSMachine R N 1)
    (s : SemiOfDecState M.numNodes) : GraphNode R (SemiOfDecState M.numNodes) :=
  match s with
  | .inl q => liftNode M Sum.inl (fun _ ↦ .branch 0 (.inr 0) (.inr 1) (.inr 0)) q
  | .inr ⟨0, _⟩ => .output
  | .inr ⟨1, _⟩ => .input (.inr 1)

/-- Every BSS-decidable subset of `Fin N → R` is BSS-semidecidable. -/
theorem IsBSSDecidable.isBSSSemidecidable {R : Type*} [Ring R] [LinearOrder R]
    {N : ℕ} {A : Set (Fin N → R)} (hA : IsBSSDecidable A) : IsBSSSemidecidable A := by
  by_cases h01 : (0 : R) = 1
  · exact (subsingleton_decidable_and_semidecidable h01 A).2
  have hnt : Nontrivial R := ⟨⟨0, 1, h01⟩⟩
  rw [isBSSDecidable_iff_exists_eval] at hA; obtain ⟨M, h1, h0⟩ := hA
  let M' : BSSMachine R N 0 := mkGraphMachine (.inl M.start) (semiOfDecNode M)
  have hloop : ∀ (k : ℕ) (h : ℤ) (t : ℤ → R),
      BSSReachesIn M' k (mkGraphConfig (σ := SemiOfDecState M.numNodes) (.inr 1) h t)
        (mkGraphConfig (σ := SemiOfDecState M.numNodes) (.inr 1) h t) := by
    intro k h t; induction k with
    | zero => rfl
    | succ k ih => exact ⟨_, step_mkGraphMachine_of_input (by simp [semiOfDecNode]), ih⟩
  have hsim : ∀ m (cfg : BSSConfig R M.numNodes) (out : Fin 1 → R), M.runFrom m cfg = some out →
      (out 0 = 1 →
        ∃ k, (M'.runFrom k (mkGraphConfig (σ := SemiOfDecState M.numNodes) (.inl cfg.node)
          cfg.head cfg.tape)).isSome) ∧
      (out 0 = 0 →
        ∀ k, M'.runFrom k (mkGraphConfig (σ := SemiOfDecState M.numNodes) (.inl cfg.node)
          cfg.head cfg.tape) = none) := by
    intro m; induction m with
    | zero => intro cfg out h; simp at h
    | succ m ih =>
      intro cfg out hm; rw [M.runFrom_succ] at hm
      cases hs : M.step cfg with
      | inl out' =>
        rw [hs] at hm; cases Option.some.inj hm
        obtain ⟨hnode, rfl⟩ := (step_eq_inl_iff M cfg out).mp hs
        refine ⟨fun ho1 ↦ ?_, fun ho0 k ↦ ?_⟩
        · have hv : cfg.tape (cfg.head + 0) ≠ 0 := fun h ↦
            h01 (by rw [← ho1]; simpa using h.symm)
          have hbr : semiOfDecNode M (.inl cfg.node) = .branch 0 (.inr 0) (.inr 1) (.inr 0) := by
            simp [semiOfDecNode, hnode]
          have hout : semiOfDecNode M (.inr 0) = .output := by simp [semiOfDecNode]
          refine ⟨2, ?_⟩; rcases lt_or_gt_of_ne hv with hlt | hgt
          · rw [M'.runFrom_succ_of_step_inr 1 (step_mkGraphMachine_of_branch_lt hbr hlt),
              M'.runFrom_succ_of_step_inl 0 (step_mkGraphMachine_of_output hout)]; simp
          · rw [M'.runFrom_succ_of_step_inr 1 (step_mkGraphMachine_of_branch_gt hbr hgt),
              M'.runFrom_succ_of_step_inl 0 (step_mkGraphMachine_of_output hout)]; simp
        · cases k with
          | zero => rfl
          | succ k =>
            have hbr : semiOfDecNode M (.inl cfg.node) = .branch 0 (.inr 0) (.inr 1) (.inr 0) := by
              simp [semiOfDecNode, hnode]
            rw [M'.runFrom_succ_of_step_inr k
              (step_mkGraphMachine_of_branch_eq hbr (by simpa using ho0))]
            exact reachesIn_runFrom_none_of_le M' (hloop k cfg.head cfg.tape) (le_refl k)
      | inr cfg₁ =>
        rw [hs] at hm
        have hstep := step_mkGraphMachine_liftNode (σ := SemiOfDecState M.numNodes)
          (N := N) (N' := N) (K := 1) (K' := 0) (start := .inl M.start)
          (nodes := semiOfDecNode M) M Sum.inl
          (fun _ ↦ .branch 0 (.inr 0) (.inr 1) (.inr 0)) (fun _ ↦ rfl) hs
        refine ⟨fun ho1 ↦ let ⟨k, hk⟩ := (ih cfg₁ out hm).1 ho1
            ⟨k + 1, by rw [M'.runFrom_succ_of_step_inr k hstep]; exact hk⟩,
          fun ho0 k ↦ ?_⟩
        cases k with
        | zero => rfl
        | succ k => rw [M'.runFrom_succ_of_step_inr k hstep]; exact (ih cfg₁ out hm).2 ho0 k
  refine ⟨M', fun x ↦ ?_⟩; rw [M'.dom_eval_iff]
  by_cases hx : x ∈ A
  · obtain ⟨n, hn⟩ := (M.mem_eval_iff x _).mp (h1 x hx)
    exact ⟨fun _ ↦ hx, fun _ ↦ (hsim n (M.initConfig x) _ hn).1 rfl⟩
  · obtain ⟨n, hn⟩ := (M.mem_eval_iff x _).mp (h0 x hx)
    exact ⟨fun ⟨k, hk⟩ ↦ by
        rw [BSSMachine.runSteps_def] at hk
        dsimp only [M'] at hk
        rw [mkGraphMachine_initConfig] at hk
        change (M'.runFrom k (mkGraphConfig (σ := SemiOfDecState M.numNodes)
          (.inl (M.initConfig x).node) (M.initConfig x).head (M.initConfig x).tape)).isSome at hk
        rw [(hsim n (M.initConfig x) _ hn).2 rfl k] at hk
        simp at hk,
      fun hx' ↦ absurd hx' hx⟩

private def copyFourFromNegPass {R : Type*} (N : ℕ) : List (BSSOp R) :=
  natPass N (fun k ↦ BSSOp.copy (4 * (k : ℤ)) (-((k : ℤ) + 1))) ++
    natPass N (fun k ↦ BSSOp.copy (4 * (k : ℤ) + 2) (-((k : ℤ) + 1)))

private def fourTrackInitOps {R : Type*} [Ring R] (N : ℕ) : List (BSSOp R) :=
  saveNegPass N ++ zeroRangePass 0 (4 * N) ++ copyFourFromNegPass N ++
    zeroRangePass (-(N : ℤ)) N ++ [BSSOp.const 1 1, BSSOp.const 3 1]

private def ValidFourTrackTape {R : Type*} [Zero R] [One R]
    (h₁ h₂ : ℤ) (t₁ t₂ tape : ℤ → R) : Prop :=
  ∀ k : ℤ, tape (4 * k) = t₁ k ∧ tape (4 * k + 1) = (if k = h₁ then 1 else 0) ∧
    tape (4 * k + 2) = t₂ k ∧ tape (4 * k + 3) = (if k = h₂ then 1 else 0)

private lemma validFourTrackTape_init {R : Type*} [Ring R] {N : ℕ} (x : Fin N → R) :
    ValidFourTrackTape 0 0 (initTape x) (initTape x)
      (foldOps 0 (fourTrackInitOps N) (initTape x)) := by
  intro k
  let t₁ := foldOps 0 (saveNegPass N) (initTape x)
  let t₂ := foldOps 0 (zeroRangePass 0 (4 * N)) t₁
  let t₃ := foldOps 0 (copyFourFromNegPass N) t₂
  let t₄ := foldOps 0 (zeroRangePass (-(N : ℤ)) N) t₃
  have ht₂_eq : ∀ i : ℤ,
      t₂ i = if -(N : ℤ) ≤ i ∧ i < 0 then initTape x ((-i - 1).toNat : ℤ) else 0 := by
    intro i; dsimp only [t₂, t₁]; rw [foldOps_zeroRangePass, zero_add]
    by_cases h0 : 0 ≤ i ∧ i < ((4 * N : ℕ) : ℤ)
    · rw [ite_eq_left h0, ite_eq_right (by omega)]
    · rw [ite_eq_right h0, foldOps_saveNegPass]
      by_cases hneg : -(N : ℤ) ≤ i ∧ i < 0
      · rw [ite_eq_left hneg, ite_eq_left hneg]
      · rw [ite_eq_right hneg, ite_eq_right hneg]
        rcases lt_or_ge i 0 with hi0 | hiN
        · exact initTape_of_lt_zero x hi0
        · exact initTape_of_ge x (by omega)
  have ht₃_ne : ∀ i : ℤ, (∀ j < N, 4 * (j : ℤ) ≠ i ∧ 4 * (j : ℤ) + 2 ≠ i) → t₃ i = t₂ i := by
    intro i hi; dsimp only [t₃, copyFourFromNegPass]; rw [foldOps_append]
    rw [foldOps_natPass_of_ne N _ _ i (fun a ha hdst ↦ (hi a ha).2 (by simp at hdst; omega)),
      foldOps_natPass_of_ne N _ t₂ i (fun a ha hdst ↦ (hi a ha).1 (by simp at hdst; omega))]
  have ht₄_track : ∀ r : ℤ, (r = 0 ∨ r = 2) → t₄ (4 * k + r) = initTape x k := by
    intro r hr; dsimp only [t₄]; rw [foldOps_zeroRangePass]
    by_cases hk0 : 0 ≤ k
    · rw [ite_eq_right (by omega)]
      by_cases hkN : k < (N : ℤ)
      · have hlt : k.toNat < N := by omega
        dsimp only [t₃, copyFourFromNegPass]; rw [foldOps_append]
        rcases hr with rfl | rfl
        · rw [foldOps_natPass_of_ne N _ _ (4 * k + 0)
              (fun a _ha hdst ↦ by simp at hdst; omega),
            foldOps_natPass_of_eq N _ (fun j ↦ j < 0) t₂ (4 * k + 0)
              (fun a _ b _ hab ↦ by simp at hab; omega) (fun a _ ↦ by simp)
              (fun a _ ↦ by simp; omega) (k := k.toNat) hlt (by simp; omega)]
          simp only [BSSOp.value_copy, zero_add]
          rw [ht₂_eq, ite_eq_left (by omega)]
          congr 1; omega
        · rw [foldOps_natPass_of_eq N _ (fun j ↦ j < 0) _ (4 * k + 2)
              (fun a _ b _ hab ↦ by simp at hab; omega) (fun a _ ↦ by simp; omega)
              (fun a _ ↦ by simp; omega) (k := k.toNat) hlt (by simp; omega)]
          simp only [BSSOp.value_copy, zero_add]
          rw [foldOps_natPass_of_ne N _ t₂ (-((k.toNat : ℤ) + 1))
              (fun a _ha hdst ↦ by simp at hdst; omega),
            ht₂_eq, ite_eq_left (by omega)]
          congr 1; omega
      · rw [ht₃_ne _ (fun j _hj ↦ by rcases hr with rfl | rfl <;> constructor <;> omega),
          ht₂_eq, ite_eq_right (by omega), initTape_of_ge x (by omega)]
    · rw [initTape_of_lt_zero x (not_le.mp hk0)]
      by_cases hneg : -(N : ℤ) ≤ 4 * k + r ∧ 4 * k + r < -(N : ℤ) + (N : ℤ)
      · exact ite_eq_left hneg
      · rw [ite_eq_right hneg,
          ht₃_ne _ (fun j _hj ↦ by rcases hr with rfl | rfl <;> constructor <;> omega),
          ht₂_eq, ite_eq_right (by omega)]
  have ht₄_odd : ∀ r : ℤ, (r = 1 ∨ r = 3) → t₄ (4 * k + r) = 0 := by
    intro r hr; dsimp only [t₄]; rw [foldOps_zeroRangePass]
    by_cases hneg : -(N : ℤ) ≤ 4 * k + r ∧ 4 * k + r < -(N : ℤ) + (N : ℤ)
    · exact ite_eq_left hneg
    · rw [ite_eq_right hneg,
        ht₃_ne _ (fun j _hj ↦ by rcases hr with rfl | rfl <;> constructor <;> omega),
        ht₂_eq, ite_eq_right (by omega)]
  have hfold : foldOps 0 (fourTrackInitOps N) (initTape x) =
      (BSSOp.const 3 1).apply 0 ((BSSOp.const 1 1).apply 0 t₄) := by
    simp [fourTrackInitOps, foldOps_append, t₄, t₃, t₂, t₁]
  rw [hfold]; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
      BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega)]
    simpa using ht₄_track 0 (Or.inl rfl)
  · rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega)]; by_cases hk : k = 0
    · subst hk; rw [ite_eq_left rfl, show (4 : ℤ) * 0 + 1 = 0 + (BSSOp.const 1 (1 : R)).dst by rfl,
        BSSOp.apply_self]; rfl
    · rw [BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega), ite_eq_right hk,
        ht₄_odd 1 (Or.inl rfl)]
  · rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
      BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega), ht₄_track 2 (Or.inr rfl)]
  · by_cases hk : k = 0
    · subst hk; rw [ite_eq_left rfl, show (4 : ℤ) * 0 + 3 = 0 + (BSSOp.const 3 (1 : R)).dst by rfl,
        BSSOp.apply_self]; rfl
    · rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega),
        ite_eq_right hk, ht₄_odd 3 (Or.inr rfl)]

private def scaleOp {R : Type*} (r : ℤ) : BSSOp R → BSSOp R
  | .const d c => .const (4 * d + r) c
  | .copy d s => .copy (4 * d + r) (4 * s + r)
  | .add d s₁ s₂ => .add (4 * d + r) (4 * s₁ + r) (4 * s₂ + r)
  | .sub d s₁ s₂ => .sub (4 * d + r) (4 * s₁ + r) (4 * s₂ + r)
  | .mul d s₁ s₂ => .mul (4 * d + r) (4 * s₁ + r) (4 * s₂ + r)

private lemma dst_scaleOp {R : Type*} (r : ℤ) (op : BSSOp R) :
    (scaleOp r op).dst = 4 * op.dst + r := by cases op <;> rfl

private lemma apply_scaleOp_same {R : Type*} [Ring R] (r head : ℤ) (op : BSSOp R)
    {tape tape' : ℤ → R} (h : ∀ k, tape (4 * k + r) = tape' k) (k : ℤ) :
    ((scaleOp r op).apply (4 * head) tape) (4 * k + r) = op.apply head tape' k := by
  have hval : (scaleOp r op).value (4 * head) tape = op.value head tape' := by
    cases op <;> simp [scaleOp, ← h, mul_add, add_assoc]
  by_cases hk : k = head + op.dst
  · subst hk
    rw [show 4 * (head + op.dst) + r = 4 * head + (scaleOp r op).dst by rw [dst_scaleOp]; ring,
      BSSOp.apply_self, hval, BSSOp.apply_self]
  · rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega), h k, BSSOp.apply_of_ne _ _ _ hk]

private lemma validFourTrackTape_scaleOp0 {R : Type*} [Ring R] {h₁ h₂ : ℤ} {t₁ t₂ tape : ℤ → R}
    (hv : ValidFourTrackTape h₁ h₂ t₁ t₂ tape) (op : BSSOp R) :
    ValidFourTrackTape h₁ h₂ (op.apply h₁ t₁) t₂ ((scaleOp 0 op).apply (4 * h₁) tape) := fun k ↦
  ⟨by simpa using apply_scaleOp_same 0 h₁ op (fun j ↦ by simpa using (hv j).1) k,
    by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).2.1,
    by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).2.2.1,
    by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).2.2.2⟩

private lemma validFourTrackTape_scaleOp2 {R : Type*} [Ring R] {h₁ h₂ : ℤ} {t₁ t₂ tape : ℤ → R}
    (hv : ValidFourTrackTape h₁ h₂ t₁ t₂ tape) (op : BSSOp R) :
    ValidFourTrackTape h₁ h₂ t₁ (op.apply h₂ t₂) ((scaleOp 2 op).apply (4 * h₂) tape) := fun k ↦
  ⟨by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).1,
    by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).2.1,
    apply_scaleOp_same 2 h₂ op (fun j ↦ (hv j).2.2.1) k,
    by rw [BSSOp.apply_of_ne _ _ _ (by rw [dst_scaleOp]; omega)]; exact (hv k).2.2.2⟩

private lemma validFourTrackTape_move1 {R : Type*} [Ring R] {h₁ h₂ : ℤ} {t₁ t₂ tape : ℤ → R}
    (hv : ValidFourTrackTape h₁ h₂ t₁ t₂ tape) (d : BSSShiftDir) :
    ValidFourTrackTape (h₁ + d.delta) h₂ t₁ t₂
      ((BSSOp.const 1 (1 : R)).apply (4 * (h₁ + d.delta))
        ((BSSOp.const 1 (0 : R)).apply (4 * h₁) tape)) := by
  intro k
  refine ⟨by rw [BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 1 0) _ (by simp; omega)]; exact (hv k).1,
    ?_,
    by rw [BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 1 0) _ (by simp; omega)]; exact (hv k).2.2.1,
    by rw [BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 1 0) _ (by simp; omega)]; exact (hv k).2.2.2⟩
  by_cases hk : k = h₁ + d.delta
  · rw [hk, ite_eq_left rfl,
      show 4 * (h₁ + d.delta) + 1 = 4 * (h₁ + d.delta) + (BSSOp.const 1 (1 : R)).dst by rfl,
      BSSOp.apply_self]; rfl
  · rw [ite_eq_right hk, BSSOp.apply_of_ne _ (BSSOp.const 1 1) _ (by simp; omega)]
    by_cases hk1 : k = h₁
    · rw [hk1, show 4 * h₁ + 1 = 4 * h₁ + (BSSOp.const 1 (0 : R)).dst by rfl, BSSOp.apply_self]
      rfl
    · rw [BSSOp.apply_of_ne _ (BSSOp.const 1 0) _ (by simp; omega), (hv k).2.1, ite_eq_right hk1]

private lemma validFourTrackTape_move2 {R : Type*} [Ring R] {h₁ h₂ : ℤ} {t₁ t₂ tape : ℤ → R}
    (hv : ValidFourTrackTape h₁ h₂ t₁ t₂ tape) (d : BSSShiftDir) :
    ValidFourTrackTape h₁ (h₂ + d.delta) t₁ t₂
      ((BSSOp.const 3 (1 : R)).apply (4 * (h₂ + d.delta))
        ((BSSOp.const 3 (0 : R)).apply (4 * h₂) tape)) := by
  intro k
  refine ⟨by rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 3 0) _ (by simp; omega)]; exact (hv k).1,
    by rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 3 0) _ (by simp; omega)]; exact (hv k).2.1,
    by rw [BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega),
        BSSOp.apply_of_ne _ (BSSOp.const 3 0) _ (by simp; omega)]; exact (hv k).2.2.1, ?_⟩
  by_cases hk : k = h₂ + d.delta
  · rw [hk, ite_eq_left rfl,
      show 4 * (h₂ + d.delta) + 3 = 4 * (h₂ + d.delta) + (BSSOp.const 3 (1 : R)).dst by rfl,
      BSSOp.apply_self]; rfl
  · rw [ite_eq_right hk, BSSOp.apply_of_ne _ (BSSOp.const 3 1) _ (by simp; omega)]
    by_cases hk2 : k = h₂
    · rw [hk2, show 4 * h₂ + 3 = 4 * h₂ + (BSSOp.const 3 (0 : R)).dst by rfl, BSSOp.apply_self]
      rfl
    · rw [BSSOp.apply_of_ne _ (BSSOp.const 3 0) _ (by simp; omega), (hv k).2.2.2, ite_eq_right hk2]

private def StrictDir (dir : Fin 3) (h₁ h₂ : ℤ) : Prop :=
  match dir.1 with | 0 => h₁ < h₂ | 1 => h₁ = h₂ | _ => h₂ < h₁

private def WeakDir (dir : Fin 3) (h₁ h₂ : ℤ) : Prop :=
  match dir.1 with | 0 => h₁ ≤ h₂ | 1 => h₁ = h₂ | _ => h₂ ≤ h₁

private lemma weakDir_of_strictDir (dir : Fin 3) {h₁ h₂ : ℤ} (h : StrictDir dir h₁ h₂) :
    WeakDir dir h₁ h₂ := by fin_cases dir <;> simp [StrictDir, WeakDir] at h ⊢ <;> omega

private def dirAfterShift1 (dir : Fin 3) (d₁ : BSSShiftDir) : Fin 3 :=
  match dir.1, d₁ with | 0, _ => 0 | 1, .left => 0 | 1, .right => 2 | _, _ => 2

private def dirAfterShift2 (dir : Fin 3) (d₂ : BSSShiftDir) : Fin 3 :=
  match dir.1, d₂ with | 0, _ => 0 | 1, .left => 2 | 1, .right => 0 | _, _ => 2

private lemma weakDir_dirAfterShift1 (dir : Fin 3) (d₁ : BSSShiftDir) {h₁ h₂ : ℤ}
    (h : StrictDir dir h₁ h₂) : WeakDir (dirAfterShift1 dir d₁) (h₁ + d₁.delta) h₂ := by
  fin_cases dir <;> cases d₁ <;> simp [StrictDir, WeakDir, dirAfterShift1] at h ⊢ <;> omega

private lemma weakDir_dirAfterShift2 (dir : Fin 3) (d₂ : BSSShiftDir) {h₁ h₂ : ℤ}
    (h : StrictDir dir h₁ h₂) : WeakDir (dirAfterShift2 dir d₂) h₁ (h₂ + d₂.delta) := by
  fin_cases dir <;> cases d₂ <;> simp [StrictDir, WeakDir, dirAfterShift2] at h ⊢ <;> omega

private inductive CombineMode : Type | complDecide | unionSemi | interSemi deriving DecidableEq

private abbrev CombineMode.outputDim : CombineMode → ℕ | .complDecide => 1 | _ => 0

private abbrev CombineBodyState (n₁ n₂ : ℕ) : Type :=
  (Fin 8 × Fin n₁ × Fin n₂ × Fin 3) ⊕ (Bool × Fin 4 × Bool × Bool × Fin n₁ × Fin n₂ × Fin 3) ⊕
    Fin 4

private abbrev csStep1 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (0, q₁, q₂, dir)

private abbrev csMark1 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (1, q₁, q₂, dir)

private abbrev csFind2 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (2, q₁, q₂, dir)

private abbrev csFind2Walk {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (3, q₁, q₂, dir)

private abbrev csStep2 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (4, q₁, q₂, dir)

private abbrev csMark2 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (5, q₁, q₂, dir)

private abbrev csFind1 {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (6, q₁, q₂, dir)

private abbrev csFind1Walk {n₁ n₂ : ℕ} (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) :
    CombineBodyState n₁ n₂ := .inl (7, q₁, q₂, dir)

private abbrev csShift4 {n₁ n₂ : ℕ} (goRight : Bool) (k : Fin 4) (side isMark : Bool)
    (q₁ : Fin n₁) (q₂ : Fin n₂) (dir : Fin 3) : CombineBodyState n₁ n₂ :=
  .inr (.inl (goRight, k, side, isMark, q₁, q₂, dir))

private abbrev csHaltOne {n₁ n₂ : ℕ} : CombineBodyState n₁ n₂ := .inr (.inr 0)

private abbrev csHaltZero {n₁ n₂ : ℕ} : CombineBodyState n₁ n₂ := .inr (.inr 1)

private abbrev csHaltOut {n₁ n₂ : ℕ} : CombineBodyState n₁ n₂ := .inr (.inr 2)

private abbrev csLoop {n₁ n₂ : ℕ} : CombineBodyState n₁ n₂ := .inr (.inr 3)

private noncomputable def combineBody {R : Type*} [Ring R] {N : ℕ} (M₁ M₂ : BSSMachine R N 0)
    (mode : CombineMode) : CombineBodyState M₁.numNodes M₂.numNodes →
    GraphNode R (CombineBodyState M₁.numNodes M₂.numNodes)
  | .inl (tag, q₁, q₂, dir) =>
    match tag.1 with
    | 0 => match M₁.nodes q₁ with
      | .input nxt₁ => .input (csFind2 nxt₁ q₂ dir)
      | .compute op₁ nxt₁ => .compute (scaleOp 0 op₁) (csFind2 nxt₁ q₂ dir)
      | .branch src l e g =>
        .branch (4 * src) (csFind2 l q₂ dir) (csFind2 e q₂ dir) (csFind2 g q₂ dir)
      | .shift d₁ nxt₁ =>
        .compute (.const 1 0)
          (csShift4 (decide (d₁ = .right)) 0 false true nxt₁ q₂ (dirAfterShift1 dir d₁))
      | .output => match mode with
        | .complDecide => .input csHaltOne
        | .unionSemi => .input csHaltOut
        | .interSemi => .input (csFind2 q₁ q₂ dir)
    | 1 => .compute (.const 1 1) (csFind2 q₁ q₂ dir)
    | 2 => if dir = 1 then .branch 3 (csStep2 q₁ q₂ 1) csLoop (csStep2 q₁ q₂ 1)
      else .branch 3 (csStep2 q₁ q₂ 1) (csShift4 (decide (dir = 0)) 0 true false q₁ q₂ dir)
        (csStep2 q₁ q₂ 1)
    | 3 => if dir = 1 then .input csLoop
      else .branch 3 (csStep2 q₁ q₂ dir) (csShift4 (decide (dir = 0)) 0 true false q₁ q₂ dir)
        (csStep2 q₁ q₂ dir)
    | 4 => match M₂.nodes q₂ with
      | .input nxt₂ => .input (csFind1 q₁ nxt₂ dir)
      | .compute op₂ nxt₂ => .compute (scaleOp 2 op₂) (csFind1 q₁ nxt₂ dir)
      | .branch src l e g =>
        .branch (4 * src + 2) (csFind1 q₁ l dir) (csFind1 q₁ e dir) (csFind1 q₁ g dir)
      | .shift d₂ nxt₂ =>
        .compute (.const 3 0)
          (csShift4 (decide (d₂ = .right)) 0 true true q₁ nxt₂ (dirAfterShift2 dir d₂))
      | .output => match mode with
        | .complDecide => .input csHaltZero
        | .unionSemi => .input csHaltOut
        | .interSemi => match M₁.nodes q₁ with
          | .output => .input csHaltOut
          | _ => .input (csFind1 q₁ q₂ dir)
    | 5 => .compute (.const 3 1) (csFind1 q₁ q₂ dir)
    | 6 => if dir = 1 then .branch 1 (csStep1 q₁ q₂ 1) csLoop (csStep1 q₁ q₂ 1)
      else .branch 1 (csStep1 q₁ q₂ 1) (csShift4 (decide (dir = 2)) 0 false false q₁ q₂ dir)
        (csStep1 q₁ q₂ 1)
    | _ => if dir = 1 then .input csLoop
      else .branch 1 (csStep1 q₁ q₂ dir) (csShift4 (decide (dir = 2)) 0 false false q₁ q₂ dir)
        (csStep1 q₁ q₂ dir)
  | .inr (.inl (goRight, k, side, isMark, q₁, q₂, dir)) =>
    let d := if goRight then BSSShiftDir.right else BSSShiftDir.left
    if hk : k.1 < 3 then
      .shift d (csShift4 goRight ⟨k.1 + 1, Nat.succ_lt_succ hk⟩ side isMark q₁ q₂ dir)
    else .shift d (match side, isMark with
      | false, true => csMark1 q₁ q₂ dir
      | true, true => csMark2 q₁ q₂ dir
      | true, false => csFind2Walk q₁ q₂ dir
      | false, false => csFind1Walk q₁ q₂ dir)
  | .inr (.inr tag) => match tag.1 with
    | 0 => .compute (.const 0 1) csHaltOut
    | 1 => .compute (.const 0 0) csHaltOut
    | 2 => .output
    | _ => .input csLoop

private noncomputable def combineMachine {R : Type*} [Ring R] {N : ℕ} (M₁ M₂ : BSSMachine R N 0)
    (mode : CombineMode) : BSSMachine R N mode.outputDim :=
  mkGraphMachine (.inl ⟨0, Nat.zero_lt_succ _⟩)
    (prefixNode (fourTrackInitOps N) (csStep1 M₁.start M₂.start 1) (combineBody M₁ M₂ mode))

private noncomputable def mkCombCfg {R : Type*} [Ring R] {N : ℕ} {M₁ M₂ : BSSMachine R N 0}
    (mode : CombineMode)
    (s : PrefixState (fourTrackInitOps (R := R) N).length
      (CombineBodyState M₁.numNodes M₂.numNodes))
    (h : ℤ) (t : ℤ → R) : BSSConfig R (combineMachine M₁ M₂ mode).numNodes :=
  mkGraphConfig (σ := PrefixState (fourTrackInitOps (R := R) N).length
    (CombineBodyState M₁.numNodes M₂.numNodes)) s h t

private lemma shift4_reaches {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (mode : CombineMode) (goRight side isMark : Bool)
    (q₁ : Fin M₁.numNodes) (q₂ : Fin M₂.numNodes) (dir : Fin 3) (h : ℤ) (t : ℤ → R) :
    BSSReachesIn (combineMachine M₁ M₂ mode) 4
      (mkCombCfg mode (.inr (csShift4 goRight 0 side isMark q₁ q₂ dir)) h t)
      (mkCombCfg mode (.inr (match side, isMark with
        | false, true => csMark1 q₁ q₂ dir
        | true, true => csMark2 q₁ q₂ dir
        | true, false => csFind2Walk q₁ q₂ dir
        | false, false => csFind1Walk q₁ q₂ dir))
        (h + 4 * (if goRight then BSSShiftDir.right else BSSShiftDir.left).delta) t) := by
  let d := if goRight then BSSShiftDir.right else BSSShiftDir.left
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ mode)
  have hs0 := step_mkGraphMachine_of_shift (N := N) (K := mode.outputDim)
    (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
    (s := .inr (csShift4 goRight 0 side isMark q₁ q₂ dir)) (h := h) (t := t)
    (by simp [nodes, combineBody]; constructor <;> rfl)
  have hs1 := step_mkGraphMachine_of_shift (N := N) (K := mode.outputDim)
    (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
    (s := .inr (csShift4 goRight 1 side isMark q₁ q₂ dir)) (h := h + d.delta) (t := t)
    (by simp [nodes, combineBody]; constructor <;> rfl)
  have hs2 := step_mkGraphMachine_of_shift (N := N) (K := mode.outputDim)
    (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
    (s := .inr (csShift4 goRight 2 side isMark q₁ q₂ dir)) (h := h + d.delta + d.delta) (t := t)
    (by simp [nodes, combineBody]; constructor <;> rfl)
  have hs3 := step_mkGraphMachine_of_shift (N := N) (K := mode.outputDim)
    (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
    (s := .inr (csShift4 goRight 3 side isMark q₁ q₂ dir))
    (h := h + d.delta + d.delta + d.delta) (t := t)
    (by simp [nodes, combineBody]; constructor <;> rfl)
  dsimp only [combineMachine, mkCombCfg]
  rw [← show h + d.delta + d.delta + d.delta + d.delta = h + 4 * d.delta by ring]
  exact ⟨_, hs0, _, hs1, _, hs2, reachesIn_one _ hs3⟩

private def findState {n₁ n₂ : ℕ} (side walking : Bool) (q₁ : Fin n₁) (q₂ : Fin n₂)
    (dir : Fin 3) : CombineBodyState n₁ n₂ :=
  if side then (if walking then csFind2Walk q₁ q₂ dir else csFind2 q₁ q₂ dir)
  else (if walking then csFind1Walk q₁ q₂ dir else csFind1 q₁ q₂ dir)

private def stepState {n₁ n₂ : ℕ} (side : Bool) (q₁ : Fin n₁) (q₂ : Fin n₂)
    (dir : Fin 3) : CombineBodyState n₁ n₂ :=
  if side then csStep2 q₁ q₂ dir else csStep1 q₁ q₂ dir

private def startHead (side : Bool) (h₁ h₂ : ℤ) : ℤ := if side then h₁ else h₂

private def targetHead (side : Bool) (h₁ h₂ : ℤ) : ℤ := if side then h₂ else h₁

private def findTrack (side : Bool) : ℤ := if side then 3 else 1

private def findGoRight (side : Bool) (dir : Fin 3) : Bool :=
  if side then decide (dir = 0) else decide (dir = 2)

private def findDelta (side : Bool) (dir : Fin 3) : ℤ := if findGoRight side dir then 1 else -1

private lemma combine_find {R : Type*} [Ring R] [LinearOrder R] (hnt : Nontrivial R) {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (mode : CombineMode) (side : Bool) (q₁ : Fin M₁.numNodes)
    (q₂ : Fin M₂.numNodes) (dir : Fin 3) {h₁ h₂ : ℤ} {t₁ t₂ tape : ℤ → R}
    (hv : ValidFourTrackTape h₁ h₂ t₁ t₂ tape) (hw : WeakDir dir h₁ h₂) :
    ∃ k dir', 1 ≤ k ∧ StrictDir dir' h₁ h₂ ∧
      BSSReachesIn (combineMachine M₁ M₂ mode) k
        (mkCombCfg mode (.inr (findState side false q₁ q₂ dir)) (4 * startHead side h₁ h₂) tape)
        (mkCombCfg mode (.inr (stepState side q₁ q₂ dir')) (4 * targetHead side h₁ h₂) tape) := by
  let M := combineMachine M₁ M₂ mode
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ mode)
  have h10 : (1 : R) ≠ 0 := fun h ↦
    let ⟨a, b, hab⟩ := hnt.exists_pair_ne
    hab (by rw [← mul_one a, ← mul_one b, h, mul_zero, mul_zero])
  have hbranch_ne : ∀ {s' l' e' : CombineBodyState M₁.numNodes M₂.numNodes},
      nodes (.inr s') = .branch (findTrack side) (.inr l') (.inr e') (.inr l') →
      M.step (mkCombCfg mode (.inr s') (4 * targetHead side h₁ h₂) tape) =
        Sum.inr (mkCombCfg mode (.inr l') (4 * targetHead side h₁ h₂) tape) := by
    intro s' l' e' hbr
    have hv_ne : tape (4 * targetHead side h₁ h₂ + findTrack side) ≠ 0 := by
      cases side <;>
        simp [findTrack, targetHead, (hv _).2.1, (hv _).2.2.2, h10]
    dsimp only [M, combineMachine, mkCombCfg]
    rcases lt_or_gt_of_ne hv_ne with hlt | hgt
    · exact step_mkGraphMachine_of_branch_lt (N := N) (K := CombineMode.outputDim mode)
        hbr hlt
    · exact step_mkGraphMachine_of_branch_gt (N := N) (K := CombineMode.outputDim mode)
        hbr hgt
  have hhit : ∀ (walking : Bool) (hc : ℤ), walking = false ∨ dir ≠ 1 → hc = targetHead side h₁ h₂ →
      M.step (mkCombCfg mode (.inr (findState side walking q₁ q₂ dir)) (4 * hc) tape) =
        Sum.inr (mkCombCfg mode (.inr (stepState side q₁ q₂ (if walking then dir else 1)))
          (4 * targetHead side h₁ h₂) tape) := by
    intro walking hc hw_ok hch; subst hch
    cases side <;> cases walking <;> by_cases hdir1 : dir = 1
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
    · rcases hw_ok with h | hne; · cases h
      exact absurd hdir1 hne
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
    · rcases hw_ok with h | hne; · cases h
      exact absurd hdir1 hne
    · exact hbranch_ne (by simp [nodes, combineBody, findState, stepState, findTrack, hdir1]; rfl)
  by_cases heq : startHead side h₁ h₂ = targetHead side h₁ h₂
  · refine ⟨1, 1, le_refl 1, ?_, reachesIn_one M ?_⟩
    · cases side
      · exact heq.symm
      · exact heq
    · rw [heq]; exact hhit false (targetHead side h₁ h₂) (Or.inl rfl) rfl
  · have hdir1 : dir ≠ 1 := by
      intro h1; subst h1
      cases side
      · exact heq hw.symm
      · exact heq hw
    have hstep5 : ∀ (walking : Bool) (hc : ℤ), hc ≠ targetHead side h₁ h₂ →
        BSSReachesIn M 5 (mkCombCfg mode (.inr (findState side walking q₁ q₂ dir)) (4 * hc) tape)
          (mkCombCfg mode (.inr (findState side true q₁ q₂ dir))
            (4 * (hc + findDelta side dir)) tape) := by
      intro walking hc hne
      have h0 : tape (4 * hc + findTrack side) = 0 := by
        cases side
        · rw [findTrack, ite_eq_right Bool.false_ne_true, (hv hc).2.1]
          exact ite_eq_right hne
        · rw [findTrack, ite_eq_left rfl, (hv hc).2.2.2]
          exact ite_eq_right hne
      have hbr : nodes (.inr (findState side walking q₁ q₂ dir)) =
          .branch (findTrack side) (.inr (stepState side q₁ q₂ (if walking then dir else 1)))
            (.inr (csShift4 (findGoRight side dir) 0 side false q₁ q₂ dir))
            (.inr (stepState side q₁ q₂ (if walking then dir else 1))) := by
        cases side <;> cases walking <;>
          simp [nodes, combineBody, findState, stepState, findTrack, findGoRight, hdir1]
      have h4 : 4 * hc +
          4 * (if findGoRight side dir then BSSShiftDir.right else BSSShiftDir.left).delta =
          4 * (hc + findDelta side dir) := by
        cases hgr : findGoRight side dir <;> simp [findDelta, hgr] <;> ring
      have hsh : BSSReachesIn (combineMachine M₁ M₂ mode) 4
          (mkCombCfg mode (.inr (csShift4 (findGoRight side dir) 0 side false q₁ q₂ dir))
            (4 * hc) tape)
          (mkCombCfg mode (.inr (findState side true q₁ q₂ dir))
            (4 * (hc + findDelta side dir)) tape) := by
        have hraw := shift4_reaches M₁ M₂ mode (findGoRight side dir) side false q₁ q₂ dir
          (4 * hc) tape
        cases side <;> simpa [findState, h4] using hraw
      dsimp only [M, combineMachine, mkCombCfg]
      exact ⟨_, step_mkGraphMachine_of_branch_eq (N := N) (K := CombineMode.outputDim mode)
        hbr h0, hsh⟩
    have hstrict : StrictDir dir h₁ h₂ := by
      cases side <;> fin_cases dir <;>
        simp [StrictDir, WeakDir, startHead, targetHead] at hw heq hdir1 ⊢ <;> omega
    let diff := targetHead side h₁ h₂ - (startHead side h₁ h₂ + findDelta side dir)
    let d := diff.natAbs
    have hd_eq : (startHead side h₁ h₂ + findDelta side dir) + (d : ℤ) * findDelta side dir =
        targetHead side h₁ h₂ := by
      rw [show (d : ℤ) = |diff| from Int.natCast_natAbs diff]; dsimp only [diff]
      rcases le_or_gt 0 (targetHead side h₁ h₂ - (startHead side h₁ h₂ + findDelta side dir))
        with hle | hgt
      · rw [abs_of_nonneg hle]
        cases side <;> fin_cases dir <;>
          simp [StrictDir, startHead, targetHead, findDelta, findGoRight]
            at hstrict hle hdir1 ⊢ <;> omega
      · rw [abs_of_neg hgt]
        cases side <;> fin_cases dir <;>
          simp [StrictDir, startHead, targetHead, findDelta, findGoRight]
            at hstrict hgt hdir1 ⊢ <;> omega
    obtain ⟨kw, _, hwalk⟩ := walk_steps_reaches M 5
      (fun hc ↦ mkCombCfg mode (.inr (findState side true q₁ q₂ dir)) (4 * hc) tape)
      (mkCombCfg mode (.inr (stepState side q₁ q₂ dir)) (4 * targetHead side h₁ h₂) tape)
      (findDelta side dir) (targetHead side h₁ h₂)
      (by simpa [stepState] using hhit true (targetHead side h₁ h₂) (Or.inr hdir1) rfl)
      (fun hc hne ↦ hstep5 true hc hne) d (startHead side h₁ h₂ + findDelta side dir) hd_eq
    exact ⟨5 + kw, dir, by omega, hstrict,
      reachesIn_trans M (hstep5 false (startHead side h₁ h₂) heq) hwalk⟩

private noncomputable def stutterStep {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (cfg : BSSConfig R M.numNodes) : BSSConfig R M.numNodes :=
  match M.step cfg with | .inl _ => cfg | .inr cfg' => cfg'

private lemma stutterStep_of_output {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {cfg : BSSConfig R M.numNodes} (h : M.nodes cfg.node = .output) :
    stutterStep M cfg = cfg := by simp [stutterStep, M.step_of_output cfg h]

private lemma iter_stutterStep_of_runFrom {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) {n : ℕ} {cfg : BSSConfig R M.numNodes} {out : Fin K → R}
    (h : M.runFrom n cfg = some out) : M.nodes ((stutterStep M)^[n] cfg).node = .output := by
  induction n generalizing cfg with
  | zero => simp at h
  | succ n ih =>
    rw [M.runFrom_succ] at h; cases hs : M.step cfg with
    | inl out' =>
      obtain ⟨hnode, _⟩ := (step_eq_inl_iff M cfg out').mp hs
      have hfix : ∀ m, (stutterStep M)^[m] cfg = cfg := fun m ↦ by
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', ihm, stutterStep_of_output M hnode]
      rw [hfix (n + 1)]; exact hnode
    | inr cfg' =>
      rw [hs] at h
      rw [Function.iterate_succ_apply, show stutterStep M cfg = cfg' by simp [stutterStep, hs]]
      exact ih h

private lemma runFrom_of_iter_stutterStep {R : Type*} [Ring R] [LinearOrder R] {N K : ℕ}
    (M : BSSMachine R N K) (n : ℕ) (cfg : BSSConfig R M.numNodes)
    (h : M.nodes ((stutterStep M)^[n] cfg).node = .output) :
    ∃ out, M.runFrom (n + 1) cfg = some out := by
  induction n generalizing cfg with
  | zero => exact ⟨_, M.runFrom_succ_of_step_inl 0 (M.step_of_output cfg h)⟩
  | succ n ih =>
    cases hs : M.step cfg with
    | inl out => exact ⟨out, M.runFrom_succ_of_step_inl (n + 1) hs⟩
    | inr cfg' =>
      rw [Function.iterate_succ_apply, show stutterStep M cfg = cfg' by simp [stutterStep, hs]] at h
      obtain ⟨out, hout⟩ := ih cfg' h
      exact ⟨out, by rw [M.runFrom_succ_of_step_inr (n + 1) hs]; exact hout⟩

private lemma combine_step1 {R : Type*} [Ring R] [LinearOrder R] (hnt : Nontrivial R) {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (mode : CombineMode) (cfg₁ : BSSConfig R M₁.numNodes)
    (cfg₂ : BSSConfig R M₂.numNodes) (dir : Fin 3) {tape : ℤ → R}
    (hv : ValidFourTrackTape cfg₁.head cfg₂.head cfg₁.tape cfg₂.tape tape)
    (hdir : StrictDir dir cfg₁.head cfg₂.head)
    (hnot : ¬ (mode ≠ .interSemi ∧ M₁.nodes cfg₁.node = .output)) :
    ∃ k dir' tape₁, 1 ≤ k ∧
      ValidFourTrackTape (stutterStep M₁ cfg₁).head cfg₂.head (stutterStep M₁ cfg₁).tape
        cfg₂.tape tape₁ ∧
      StrictDir dir' (stutterStep M₁ cfg₁).head cfg₂.head ∧
      BSSReachesIn (combineMachine M₁ M₂ mode) k
        (mkCombCfg mode (.inr (csStep1 cfg₁.node cfg₂.node dir)) (4 * cfg₁.head) tape)
        (mkCombCfg mode (.inr (csStep2 (stutterStep M₁ cfg₁).node cfg₂.node dir'))
          (4 * cfg₂.head) tape₁) := by
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ mode)
  suffices ∃ k₁ dir₁ tape₁, 1 ≤ k₁ ∧
      ValidFourTrackTape (stutterStep M₁ cfg₁).head cfg₂.head (stutterStep M₁ cfg₁).tape
        cfg₂.tape tape₁ ∧
      WeakDir dir₁ (stutterStep M₁ cfg₁).head cfg₂.head ∧
      BSSReachesIn (combineMachine M₁ M₂ mode) k₁
        (mkCombCfg mode (.inr (csStep1 cfg₁.node cfg₂.node dir)) (4 * cfg₁.head) tape)
        (mkCombCfg mode (.inr (csFind2 (stutterStep M₁ cfg₁).node cfg₂.node dir₁))
          (4 * (stutterStep M₁ cfg₁).head) tape₁) by
    obtain ⟨k₁, dir₁, tape₁, hk1, hv₁, hw₁, hr₁⟩ := this
    obtain ⟨kf, dir', hkf, hstr, hfind⟩ :=
      combine_find hnt M₁ M₂ mode true (stutterStep M₁ cfg₁).node cfg₂.node dir₁ hv₁ hw₁
    exact ⟨k₁ + kf, dir', tape₁, by omega, hv₁, hstr, reachesIn_trans _ hr₁ hfind⟩
  cases hnode : M₁.nodes cfg₁.node with
  | input nxt₁ =>
    rw [show stutterStep M₁ cfg₁ = ⟨nxt₁, cfg₁.head, cfg₁.tape⟩ by
      simp [stutterStep, M₁.step_of_input cfg₁ hnode]]
    exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
      reachesIn_one _ (step_mkGraphMachine_of_input (by simp [combineBody, hnode]))⟩
  | compute op₁ nxt₁ =>
    rw [show stutterStep M₁ cfg₁ = ⟨nxt₁, cfg₁.head, op₁.apply cfg₁.head cfg₁.tape⟩ by
      simp [stutterStep, M₁.step_of_compute cfg₁ hnode]]
    exact ⟨1, dir, _, le_refl 1, validFourTrackTape_scaleOp0 hv op₁, weakDir_of_strictDir dir hdir,
      reachesIn_one _ (step_mkGraphMachine_of_compute (by simp [combineBody, hnode]))⟩
  | branch src l e g =>
    have hval : tape (4 * cfg₁.head + 4 * src) = cfg₁.tape (cfg₁.head + src) := by
      rw [← mul_add]; exact (hv _).1
    rcases lt_trichotomy (cfg₁.tape (cfg₁.head + src)) 0 with hlt | heq | hgt
    · rw [show stutterStep M₁ cfg₁ = ⟨l, cfg₁.head, cfg₁.tape⟩ by
        simp [stutterStep, M₁.step_of_branch_lt cfg₁ hnode hlt]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_lt
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ hlt))⟩
    · rw [show stutterStep M₁ cfg₁ = ⟨e, cfg₁.head, cfg₁.tape⟩ by
        simp [stutterStep, M₁.step_of_branch_eq cfg₁ hnode heq]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_eq
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ heq))⟩
    · rw [show stutterStep M₁ cfg₁ = ⟨g, cfg₁.head, cfg₁.tape⟩ by
        simp [stutterStep, M₁.step_of_branch_gt cfg₁ hnode hgt]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_gt
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ hgt))⟩
  | shift d₁ nxt₁ =>
    rw [show stutterStep M₁ cfg₁ = ⟨nxt₁, cfg₁.head + d₁.delta, cfg₁.tape⟩ by
      simp [stutterStep, M₁.step_of_shift cfg₁ hnode]]
    let dir₁ := dirAfterShift1 dir d₁
    let t_clear := (BSSOp.const 1 (0 : R)).apply (4 * cfg₁.head) tape
    have hs0 := step_mkGraphMachine_of_compute (N := N) (K := mode.outputDim)
      (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
      (s := .inr (csStep1 cfg₁.node cfg₂.node dir)) (h := 4 * cfg₁.head) (t := tape)
      (by simp [nodes, combineBody, hnode]; constructor <;> rfl)
    have hsh := shift4_reaches M₁ M₂ mode (decide (d₁ = .right)) false true nxt₁ cfg₂.node dir₁
      (4 * cfg₁.head) t_clear
    have h4 : 4 * cfg₁.head +
        4 * (if decide (d₁ = .right) then BSSShiftDir.right else BSSShiftDir.left).delta =
        4 * (cfg₁.head + d₁.delta) := by
      cases d₁ <;> simp <;> ring
    rw [h4] at hsh
    have hs_mark := step_mkGraphMachine_of_compute (N := N) (K := mode.outputDim)
      (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
      (s := .inr (csMark1 nxt₁ cfg₂.node dir₁)) (h := 4 * (cfg₁.head + d₁.delta)) (t := t_clear)
      (by simp [nodes, combineBody]; constructor <;> rfl)
    exact ⟨6, dir₁, _, by omega, validFourTrackTape_move1 hv d₁, weakDir_dirAfterShift1 dir d₁ hdir,
      ⟨_, hs0, reachesIn_trans _ hsh (reachesIn_one _ hs_mark)⟩⟩
  | output =>
    have hmode : mode = .interSemi := by cases mode <;> simp_all
    subst hmode; rw [stutterStep_of_output M₁ hnode]
    exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
      reachesIn_one _ (step_mkGraphMachine_of_input (by simp [combineBody, hnode]))⟩

private lemma combine_step2 {R : Type*} [Ring R] [LinearOrder R] (hnt : Nontrivial R) {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (mode : CombineMode) (cfg₁' : BSSConfig R M₁.numNodes)
    (cfg₂ : BSSConfig R M₂.numNodes) (dir : Fin 3) {tape : ℤ → R}
    (hv : ValidFourTrackTape cfg₁'.head cfg₂.head cfg₁'.tape cfg₂.tape tape)
    (hdir : StrictDir dir cfg₁'.head cfg₂.head)
    (hnot : ¬ (M₂.nodes cfg₂.node = .output ∧
      (mode ≠ .interSemi ∨ M₁.nodes cfg₁'.node = .output))) :
    ∃ k dir' tape₂, 1 ≤ k ∧
      ValidFourTrackTape cfg₁'.head (stutterStep M₂ cfg₂).head cfg₁'.tape
        (stutterStep M₂ cfg₂).tape tape₂ ∧
      StrictDir dir' cfg₁'.head (stutterStep M₂ cfg₂).head ∧
      BSSReachesIn (combineMachine M₁ M₂ mode) k
        (mkCombCfg mode (.inr (csStep2 cfg₁'.node cfg₂.node dir)) (4 * cfg₂.head) tape)
        (mkCombCfg mode (.inr (csStep1 cfg₁'.node (stutterStep M₂ cfg₂).node dir'))
          (4 * cfg₁'.head) tape₂) := by
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ mode)
  suffices ∃ k₂ dir₂ tape₂, 1 ≤ k₂ ∧
      ValidFourTrackTape cfg₁'.head (stutterStep M₂ cfg₂).head cfg₁'.tape
        (stutterStep M₂ cfg₂).tape tape₂ ∧
      WeakDir dir₂ cfg₁'.head (stutterStep M₂ cfg₂).head ∧
      BSSReachesIn (combineMachine M₁ M₂ mode) k₂
        (mkCombCfg mode (.inr (csStep2 cfg₁'.node cfg₂.node dir)) (4 * cfg₂.head) tape)
        (mkCombCfg mode (.inr (csFind1 cfg₁'.node (stutterStep M₂ cfg₂).node dir₂))
          (4 * (stutterStep M₂ cfg₂).head) tape₂) by
    obtain ⟨k₂, dir₂, tape₂, hk2, hv₂, hw₂, hr₂⟩ := this
    obtain ⟨kf, dir', hkf, hstr, hfind⟩ :=
      combine_find hnt M₁ M₂ mode false cfg₁'.node (stutterStep M₂ cfg₂).node dir₂ hv₂ hw₂
    exact ⟨k₂ + kf, dir', tape₂, by omega, hv₂, hstr, reachesIn_trans _ hr₂ hfind⟩
  cases hnode : M₂.nodes cfg₂.node with
  | input nxt₂ =>
    rw [show stutterStep M₂ cfg₂ = ⟨nxt₂, cfg₂.head, cfg₂.tape⟩ by
      simp [stutterStep, M₂.step_of_input cfg₂ hnode]]
    exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
      reachesIn_one _ (step_mkGraphMachine_of_input (by simp [combineBody, hnode]))⟩
  | compute op₂ nxt₂ =>
    rw [show stutterStep M₂ cfg₂ = ⟨nxt₂, cfg₂.head, op₂.apply cfg₂.head cfg₂.tape⟩ by
      simp [stutterStep, M₂.step_of_compute cfg₂ hnode]]
    exact ⟨1, dir, _, le_refl 1, validFourTrackTape_scaleOp2 hv op₂, weakDir_of_strictDir dir hdir,
      reachesIn_one _ (step_mkGraphMachine_of_compute (by simp [combineBody, hnode]))⟩
  | branch src l e g =>
    have hval : tape (4 * cfg₂.head + (4 * src + 2)) = cfg₂.tape (cfg₂.head + src) := by
      rw [show 4 * cfg₂.head + (4 * src + 2) = 4 * (cfg₂.head + src) + 2 by ring]
      exact (hv _).2.2.1
    rcases lt_trichotomy (cfg₂.tape (cfg₂.head + src)) 0 with hlt | heq | hgt
    · rw [show stutterStep M₂ cfg₂ = ⟨l, cfg₂.head, cfg₂.tape⟩ by
        simp [stutterStep, M₂.step_of_branch_lt cfg₂ hnode hlt]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_lt
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ hlt))⟩
    · rw [show stutterStep M₂ cfg₂ = ⟨e, cfg₂.head, cfg₂.tape⟩ by
        simp [stutterStep, M₂.step_of_branch_eq cfg₂ hnode heq]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_eq
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ heq))⟩
    · rw [show stutterStep M₂ cfg₂ = ⟨g, cfg₂.head, cfg₂.tape⟩ by
        simp [stutterStep, M₂.step_of_branch_gt cfg₂ hnode hgt]]
      exact ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir,
        reachesIn_one _ (step_mkGraphMachine_of_branch_gt
          (by simp [combineBody, hnode]; constructor <;> rfl) (hval.symm ▸ hgt))⟩
  | shift d₂ nxt₂ =>
    rw [show stutterStep M₂ cfg₂ = ⟨nxt₂, cfg₂.head + d₂.delta, cfg₂.tape⟩ by
      simp [stutterStep, M₂.step_of_shift cfg₂ hnode]]
    let dir₂ := dirAfterShift2 dir d₂
    let t_clear := (BSSOp.const 3 (0 : R)).apply (4 * cfg₂.head) tape
    have hs0 := step_mkGraphMachine_of_compute (N := N) (K := mode.outputDim)
      (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
      (s := .inr (csStep2 cfg₁'.node cfg₂.node dir)) (h := 4 * cfg₂.head) (t := tape)
      (by simp [nodes, combineBody, hnode]; constructor <;> rfl)
    have hsh := shift4_reaches M₁ M₂ mode (decide (d₂ = .right)) true true cfg₁'.node nxt₂ dir₂
      (4 * cfg₂.head) t_clear
    have h4 : 4 * cfg₂.head +
        4 * (if decide (d₂ = .right) then BSSShiftDir.right else BSSShiftDir.left).delta =
        4 * (cfg₂.head + d₂.delta) := by
      cases d₂ <;> simp <;> ring
    rw [h4] at hsh
    have hs_mark := step_mkGraphMachine_of_compute (N := N) (K := mode.outputDim)
      (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
      (s := .inr (csMark2 cfg₁'.node nxt₂ dir₂)) (h := 4 * (cfg₂.head + d₂.delta)) (t := t_clear)
      (by simp [nodes, combineBody]; constructor <;> rfl)
    exact ⟨6, dir₂, _, by omega, validFourTrackTape_move2 hv d₂, weakDir_dirAfterShift2 dir d₂ hdir,
      ⟨_, hs0, reachesIn_trans _ hsh (reachesIn_one _ hs_mark)⟩⟩
  | output =>
    have hmode : mode = .interSemi := by cases mode <;> simp_all
    have h1not : M₁.nodes cfg₁'.node ≠ .output := by simp_all
    subst hmode; rw [stutterStep_of_output M₂ hnode]
    refine ⟨1, dir, tape, le_refl 1, hv, weakDir_of_strictDir dir hdir, reachesIn_one _ ?_⟩
    cases hq₁ : M₁.nodes cfg₁'.node with
    | output => exact absurd hq₁ h1not
    | _ => exact step_mkGraphMachine_of_input (by simp [combineBody, hnode, hq₁])

private def stopAt1 {R : Type*} {N : ℕ} (mode : CombineMode) (M₁ : BSSMachine R N 0)
    (cfg₁ : BSSConfig R M₁.numNodes) : Prop :=
  mode ≠ .interSemi ∧ M₁.nodes cfg₁.node = .output

private def stopAt2 {R : Type*} [Ring R] [LinearOrder R] {N : ℕ} (mode : CombineMode)
    (M₁ M₂ : BSSMachine R N 0) (cfg₁ : BSSConfig R M₁.numNodes)
    (cfg₂ : BSSConfig R M₂.numNodes) : Prop :=
  M₂.nodes cfg₂.node = .output ∧ (mode ≠ .interSemi ∨ M₁.nodes (stutterStep M₁ cfg₁).node = .output)

private lemma combine_compl_steps {R : Type*} [Ring R] [LinearOrder R] (hnt : Nontrivial R) {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (x : Fin N → R) :
    ∀ k, (∃ s dir tape,
        ValidFourTrackTape ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head
          ((stutterStep M₁)^[k] (M₁.initConfig x)).tape
          ((stutterStep M₂)^[k] (M₂.initConfig x)).tape tape ∧
        StrictDir dir ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head ∧
        BSSReachesIn (combineMachine M₁ M₂ .complDecide) s
          ((combineMachine M₁ M₂ .complDecide).initConfig x)
          (mkCombCfg .complDecide (.inr (csStep1 ((stutterStep M₁)^[k] (M₁.initConfig x)).node
            ((stutterStep M₂)^[k] (M₂.initConfig x)).node dir))
            (4 * ((stutterStep M₁)^[k] (M₁.initConfig x)).head) tape)) ∨
      (∃ m c, (combineMachine M₁ M₂ .complDecide).runSteps m x = some (fun _ : Fin 1 ↦ c) ∧
        ((c = 1 ∧ ∃ k, M₁.nodes ((stutterStep M₁)^[k] (M₁.initConfig x)).node = .output) ∨
         (c = 0 ∧ ∃ k, M₂.nodes ((stutterStep M₂)^[k] (M₂.initConfig x)).node = .output))) := by
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ .complDecide)
  intro k; induction k with
  | zero =>
    have hzero : BSSReachesIn (combineMachine M₁ M₂ .complDecide)
        ((fourTrackInitOps (R := R) N).length + 1)
        ((combineMachine M₁ M₂ .complDecide).initConfig x)
        (mkCombCfg .complDecide (.inr (csStep1 ((stutterStep M₁)^[0] (M₁.initConfig x)).node
          ((stutterStep M₂)^[0] (M₂.initConfig x)).node 1))
          (4 * ((stutterStep M₁)^[0] (M₁.initConfig x)).head)
          (foldOps 0 (fourTrackInitOps N) (initTape x))) := by
      dsimp only [combineMachine, mkCombCfg]; rw [mkGraphMachine_initConfig]
      exact prefix_run_reaches (R := R) (N := N) (K := 1)
        (fourTrackInitOps N) (csStep1 M₁.start M₂.start 1) (combineBody M₁ M₂ .complDecide)
        (initTape x)
    exact Or.inl ⟨_, 1, _, validFourTrackTape_init x, rfl, hzero⟩
  | succ k ih =>
    rcases ih with ⟨s, dir, tape, hv, hdir, hreach⟩ | hhalt
    · set c₁ := (stutterStep M₁)^[k] (M₁.initConfig x)
      set c₂ := (stutterStep M₂)^[k] (M₂.initConfig x)
      by_cases h1 : M₁.nodes c₁.node = .output
      · right; let t₁ := (BSSOp.const 0 (1 : R)).apply (4 * c₁.head) tape
        have hs0 := step_mkGraphMachine_of_input (N := N) (K := 1)
          (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
          (s := .inr (csStep1 c₁.node c₂.node dir)) (h := 4 * c₁.head) (t := tape)
          (by simp [nodes, combineBody, h1]; rfl)
        have hs1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
          (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
          (s := .inr csHaltOne) (h := 4 * c₁.head) (t := tape)
          (by simp [nodes, combineBody]; constructor <;> rfl)
        have hs2 := step_mkGraphMachine_of_output (N := N) (K := 1)
          (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
          (s := .inr csHaltOut) (h := 4 * c₁.head) (t := t₁) (by simp [nodes, combineBody])
        have hout : (fun j : Fin 1 ↦ t₁ (4 * c₁.head + (j.1 : ℤ))) = fun _ : Fin 1 ↦ 1 := by
          ext j; fin_cases j; simp [t₁, BSSOp.apply_def]
        refine ⟨s + 3, 1, ?_, Or.inl ⟨rfl, k, h1⟩⟩
        rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ hreach 3]
        dsimp only [combineMachine, mkCombCfg]
        rw [BSSMachine.runFrom_succ_of_step_inr _ 2 hs0,
          BSSMachine.runFrom_succ_of_step_inr _ 1 hs1,
          BSSMachine.runFrom_succ_of_step_inl _ 0 hs2, hout]
      · obtain ⟨k₁, dir_m, tape₁, _, hv₁, hdir₁, hr₁⟩ :=
          combine_step1 hnt M₁ M₂ .complDecide c₁ c₂ dir hv hdir (fun h ↦ h1 h.2)
        by_cases h2 : M₂.nodes c₂.node = .output
        · right; let t₀ := (BSSOp.const 0 (0 : R)).apply (4 * c₂.head) tape₁
          have hs0 := step_mkGraphMachine_of_input (N := N) (K := 1)
            (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
            (s := .inr (csStep2 (stutterStep M₁ c₁).node c₂.node dir_m)) (h := 4 * c₂.head)
            (t := tape₁) (by simp [nodes, combineBody, h2]; rfl)
          have hs1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
            (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
            (s := .inr csHaltZero) (h := 4 * c₂.head) (t := tape₁)
            (by simp [nodes, combineBody]; constructor <;> rfl)
          have hs2 := step_mkGraphMachine_of_output (N := N) (K := 1)
            (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
            (s := .inr csHaltOut) (h := 4 * c₂.head) (t := t₀) (by simp [nodes, combineBody])
          have hout : (fun j : Fin 1 ↦ t₀ (4 * c₂.head + (j.1 : ℤ))) = fun _ : Fin 1 ↦ 0 := by
            ext j; fin_cases j; simp [t₀, BSSOp.apply_def]
          refine ⟨s + k₁ + 3, 0, ?_, Or.inr ⟨rfl, k, h2⟩⟩
          rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ (reachesIn_trans _ hreach hr₁) 3]
          dsimp only [combineMachine, mkCombCfg]
          rw [BSSMachine.runFrom_succ_of_step_inr _ 2 hs0,
            BSSMachine.runFrom_succ_of_step_inr _ 1 hs1,
            BSSMachine.runFrom_succ_of_step_inl _ 0 hs2, hout]
        · left; obtain ⟨k₂, dir', tape₂, _, hv₂, hdir₂, hr₂⟩ :=
            combine_step2 hnt M₁ M₂ .complDecide (stutterStep M₁ c₁) c₂ dir_m hv₁ hdir₁
              (fun h ↦ h2 h.1)
          exact ⟨s + k₁ + k₂, dir', tape₂,
            by simpa only [Function.iterate_succ_apply'] using hv₂,
            by simpa only [Function.iterate_succ_apply'] using hdir₂,
            by simpa only [Function.iterate_succ_apply'] using
              reachesIn_trans _ (reachesIn_trans _ hreach hr₁) hr₂⟩
    · exact Or.inr hhalt

/-- Post's theorem for BSS machines: if both `A` and `Aᶜ` are BSS-semidecidable, then `A` is
BSS-decidable. -/
theorem IsBSSDecidable.of_semidecidable_and_compl {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A : Set (Fin N → R)} (hA : IsBSSSemidecidable A) (hAc : IsBSSSemidecidable Aᶜ) :
    IsBSSDecidable A := by
  by_cases h01 : (0 : R) = 1
  · exact (subsingleton_decidable_and_semidecidable h01 A).1
  have hnt : Nontrivial R := ⟨⟨0, 1, h01⟩⟩
  obtain ⟨M₁, hM₁⟩ := hA; obtain ⟨M₂, hM₂⟩ := hAc
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ .complDecide)
  rw [isBSSDecidable_iff_exists_eval]
  refine ⟨combineMachine M₁ M₂ .complDecide, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, hn⟩ := (M₁.dom_eval_iff x).mp ((hM₁ x).mpr hx)
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hn
    have hk := iter_stutterStep_of_runFrom M₁ hout
    have hno2 : ∀ j, M₂.nodes ((stutterStep M₂)^[j] (M₂.initConfig x)).node ≠ .output :=
      fun j hj ↦ by
        obtain ⟨o₂, ho₂⟩ := runFrom_of_iter_stutterStep M₂ j _ hj
        exact ((hM₂ x).mp
          ((M₂.dom_eval_iff x).mpr ⟨j + 1, by simp [BSSMachine.runSteps_def, ho₂]⟩)) hx
    rcases combine_compl_steps hnt M₁ M₂ x (n + 1) with
      ⟨s, dir, tape, _, _, hreach⟩ | ⟨m, c, hm, hc⟩
    · have hk1 : M₁.nodes ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).node = .output := by
        rw [Function.iterate_succ_apply', stutterStep_of_output M₁ hk]; exact hk
      let t₁ := (BSSOp.const 0 (1 : R)).apply
        (4 * ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).head) tape
      have hs0 := step_mkGraphMachine_of_input (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (next := .inr csHaltOne) (nodes := nodes)
        (s := .inr (csStep1 ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).node
          ((stutterStep M₂)^[n + 1] (M₂.initConfig x)).node dir))
        (h := 4 * ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).head) (t := tape)
        (by simp only [nodes, prefixNode_inr, combineBody]; rw [hk1]; simp)
      have hs1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
        (s := .inr csHaltOne) (h := 4 * ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).head)
        (t := tape) (by simp [nodes, combineBody]; constructor <;> rfl)
      have hs2 := step_mkGraphMachine_of_output (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
        (s := .inr csHaltOut) (h := 4 * ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).head)
        (t := t₁) (by simp [nodes, combineBody])
      have hout' : (fun j : Fin 1 ↦
          t₁ (4 * ((stutterStep M₁)^[n + 1] (M₁.initConfig x)).head + (j.1 : ℤ))) =
          fun _ : Fin 1 ↦ 1 := by
        ext j; fin_cases j; simp [t₁, BSSOp.apply_def]
      exact ((combineMachine M₁ M₂ .complDecide).mem_eval_iff x _).mpr ⟨s + 3, by
        rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ hreach 3]
        dsimp only [combineMachine, mkCombCfg]
        rw [BSSMachine.runFrom_succ_of_step_inr _ 2 hs0,
          BSSMachine.runFrom_succ_of_step_inr _ 1 hs1,
          BSSMachine.runFrom_succ_of_step_inl _ 0 hs2, hout']⟩
    · rcases hc with ⟨rfl, _⟩ | ⟨rfl, j, hj⟩
      · exact ((combineMachine M₁ M₂ .complDecide).mem_eval_iff x _).mpr ⟨m, hm⟩
      · exact absurd hj (hno2 j)
  · obtain ⟨n, hn⟩ := (M₂.dom_eval_iff x).mp ((hM₂ x).mpr hx)
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hn
    have hk := iter_stutterStep_of_runFrom M₂ hout
    have hno1 : ∀ j, M₁.nodes ((stutterStep M₁)^[j] (M₁.initConfig x)).node ≠ .output :=
      fun j hj ↦ by
        obtain ⟨o₁, ho₁⟩ := runFrom_of_iter_stutterStep M₁ j _ hj
        exact hx ((hM₁ x).mp
          ((M₁.dom_eval_iff x).mpr ⟨j + 1, by simp [BSSMachine.runSteps_def, ho₁]⟩))
    rcases combine_compl_steps hnt M₁ M₂ x n with ⟨s, dir, tape, hv, hdir, hreach⟩ | ⟨m, c, hm, hc⟩
    · obtain ⟨k₁, dir_m, tape₁, _, _, _, hr₁⟩ :=
        combine_step1 hnt M₁ M₂ .complDecide _ _ dir hv hdir (fun h ↦ hno1 n h.2)
      let t₀ := (BSSOp.const 0 (0 : R)).apply
        (4 * ((stutterStep M₂)^[n] (M₂.initConfig x)).head) tape₁
      have hs0 := step_mkGraphMachine_of_input (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (next := .inr csHaltZero) (nodes := nodes)
        (s := .inr (csStep2 (stutterStep M₁ ((stutterStep M₁)^[n] (M₁.initConfig x))).node
          ((stutterStep M₂)^[n] (M₂.initConfig x)).node dir_m))
        (h := 4 * ((stutterStep M₂)^[n] (M₂.initConfig x)).head) (t := tape₁)
        (by simp [nodes, combineBody, hk])
      have hs1 := step_mkGraphMachine_of_compute (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
        (s := .inr csHaltZero) (h := 4 * ((stutterStep M₂)^[n] (M₂.initConfig x)).head)
        (t := tape₁) (by simp [nodes, combineBody]; constructor <;> rfl)
      have hs2 := step_mkGraphMachine_of_output (N := N) (K := 1)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes)
        (s := .inr csHaltOut) (h := 4 * ((stutterStep M₂)^[n] (M₂.initConfig x)).head)
        (t := t₀) (by simp [nodes, combineBody])
      have hout' : (fun j : Fin 1 ↦
          t₀ (4 * ((stutterStep M₂)^[n] (M₂.initConfig x)).head + (j.1 : ℤ))) =
          fun _ : Fin 1 ↦ 0 := by
        ext j; fin_cases j; simp [t₀, BSSOp.apply_def]
      exact ((combineMachine M₁ M₂ .complDecide).mem_eval_iff x _).mpr ⟨s + k₁ + 3, by
        rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ (reachesIn_trans _ hreach hr₁) 3]
        dsimp only [combineMachine, mkCombCfg]
        rw [BSSMachine.runFrom_succ_of_step_inr _ 2 hs0,
          BSSMachine.runFrom_succ_of_step_inr _ 1 hs1,
          BSSMachine.runFrom_succ_of_step_inl _ 0 hs2, hout']⟩
    · rcases hc with ⟨rfl, j, hj⟩ | ⟨rfl, _⟩
      · exact absurd hj (hno1 j)
      · exact ((combineMachine M₁ M₂ .complDecide).mem_eval_iff x _).mpr ⟨m, hm⟩

private lemma combine_semi_iff {R : Type*} [Ring R] [LinearOrder R] (hnt : Nontrivial R) {N : ℕ}
    (M₁ M₂ : BSSMachine R N 0) (mode : CombineMode)
    (hmode : mode = .unionSemi ∨ mode = .interSemi) (x : Fin N → R) :
    ((combineMachine M₁ M₂ mode).eval x).Dom ↔
      ∃ k, stopAt1 mode M₁ ((stutterStep M₁)^[k] (M₁.initConfig x)) ∨
        stopAt2 mode M₁ M₂ ((stutterStep M₁)^[k] (M₁.initConfig x))
          ((stutterStep M₂)^[k] (M₂.initConfig x)) := by
  let nodes := prefixNode (fourTrackInitOps (R := R) N) (csStep1 M₁.start M₂.start 1)
    (combineBody M₁ M₂ mode)
  have hhalt1 : ∀ {q₁ q₂ dir h tape}, stopAt1 mode M₁ ⟨q₁, h, tape⟩ →
      ∃ out, (combineMachine M₁ M₂ mode).runFrom 2
        (mkCombCfg mode (.inr (csStep1 q₁ q₂ dir)) (4 * h) tape) = some out := by
    intro q₁ q₂ dir h tape ⟨hm, hq⟩
    have hs0 : (combineMachine M₁ M₂ mode).step
        (mkCombCfg mode (.inr (csStep1 q₁ q₂ dir)) (4 * h) tape) =
        Sum.inr (mkCombCfg mode (.inr csHaltOut) (4 * h) tape) := by
      rcases hmode with rfl | rfl
      · exact step_mkGraphMachine_of_input (N := N) (K := CombineMode.outputDim .unionSemi)
          (by simp [combineBody, hq])
      · exact absurd rfl hm
    have hs1 : (combineMachine M₁ M₂ mode).step
        (mkCombCfg mode (.inr csHaltOut) (4 * h) tape) =
        Sum.inl (fun j : Fin (CombineMode.outputDim mode) ↦ tape (4 * h + (j.1 : ℤ))) :=
      step_mkGraphMachine_of_output (N := N) (K := CombineMode.outputDim mode)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes) (s := .inr csHaltOut)
        (h := 4 * h) (t := tape) (by simp [nodes, combineBody])
    exact ⟨_, by
      rw [BSSMachine.runFrom_succ_of_step_inr _ 1 hs0,
        BSSMachine.runFrom_succ_of_step_inl _ 0 hs1]⟩
  have hhalt2 : ∀ {c₁ : BSSConfig R M₁.numNodes} {q₂ dir h tape},
      stopAt2 mode M₁ M₂ c₁ ⟨q₂, h, tape⟩ →
      ∃ out, (combineMachine M₁ M₂ mode).runFrom 2
        (mkCombCfg mode (.inr (csStep2 (stutterStep M₁ c₁).node q₂ dir)) (4 * h) tape) =
        some out := by
    intro c₁ q₂ dir h tape ⟨hq2, hm⟩
    have hs0 : (combineMachine M₁ M₂ mode).step
        (mkCombCfg mode (.inr (csStep2 (stutterStep M₁ c₁).node q₂ dir)) (4 * h) tape) =
        Sum.inr (mkCombCfg mode (.inr csHaltOut) (4 * h) tape) := by
      rcases hmode with rfl | rfl
      · exact step_mkGraphMachine_of_input (N := N) (K := CombineMode.outputDim .unionSemi)
          (by simp [combineBody, hq2])
      · exact step_mkGraphMachine_of_input (N := N) (K := CombineMode.outputDim .interSemi)
          (by simp [combineBody, hq2, hm.resolve_left (by simp)])
    have hs1 : (combineMachine M₁ M₂ mode).step
        (mkCombCfg mode (.inr csHaltOut) (4 * h) tape) =
        Sum.inl (fun j : Fin (CombineMode.outputDim mode) ↦ tape (4 * h + (j.1 : ℤ))) :=
      step_mkGraphMachine_of_output (N := N) (K := CombineMode.outputDim mode)
        (start := .inl ⟨0, Nat.zero_lt_succ _⟩) (nodes := nodes) (s := .inr csHaltOut)
        (h := 4 * h) (t := tape) (by simp [nodes, combineBody])
    exact ⟨_, by
      rw [BSSMachine.runFrom_succ_of_step_inr _ 1 hs0,
        BSSMachine.runFrom_succ_of_step_inl _ 0 hs1]⟩
  rw [(combineMachine M₁ M₂ mode).dom_eval_iff]; constructor
  · rintro ⟨m, hm⟩; obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp hm
    rw [BSSMachine.runSteps_def] at hout
    have hpre : BSSReachesIn (combineMachine M₁ M₂ mode)
        ((fourTrackInitOps (R := R) N).length + 1)
        ((combineMachine M₁ M₂ mode).initConfig x)
        (mkCombCfg mode (.inr (csStep1 M₁.start M₂.start 1)) 0
          (foldOps 0 (fourTrackInitOps N) (initTape x))) := by
      dsimp only [combineMachine, mkCombCfg]; rw [mkGraphMachine_initConfig]
      exact prefix_run_reaches (R := R) (N := N) (K := CombineMode.outputDim mode)
        (fourTrackInitOps N) (csStep1 M₁.start M₂.start 1) (combineBody M₁ M₂ mode) (initTape x)
    obtain ⟨_, hrem⟩ := (reachesIn_runFrom_some_iff (combineMachine M₁ M₂ mode) hpre m out).mp hout
    suffices ∀ m' k dir tape,
        ValidFourTrackTape ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head
          ((stutterStep M₁)^[k] (M₁.initConfig x)).tape
          ((stutterStep M₂)^[k] (M₂.initConfig x)).tape tape →
        StrictDir dir ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head →
        (combineMachine M₁ M₂ mode).runFrom m'
          (mkCombCfg mode (.inr (csStep1 ((stutterStep M₁)^[k] (M₁.initConfig x)).node
            ((stutterStep M₂)^[k] (M₂.initConfig x)).node dir))
            (4 * ((stutterStep M₁)^[k] (M₁.initConfig x)).head) tape) = some out →
        ∃ j, stopAt1 mode M₁ ((stutterStep M₁)^[j] (M₁.initConfig x)) ∨
          stopAt2 mode M₁ M₂ ((stutterStep M₁)^[j] (M₁.initConfig x))
            ((stutterStep M₂)^[j] (M₂.initConfig x)) from
      this (m - ((fourTrackInitOps N).length + 1)) 0 1 _ (validFourTrackTape_init x) rfl hrem
    intro m'; induction m' using Nat.strong_induction_on with
    | ind m' ih =>
      intro k dir tape hv hdir hm'
      set c₁ := (stutterStep M₁)^[k] (M₁.initConfig x)
      set c₂ := (stutterStep M₂)^[k] (M₂.initConfig x)
      by_cases hs1 : stopAt1 mode M₁ c₁
      · exact ⟨k, Or.inl hs1⟩
      · obtain ⟨k₁, dir_m, tape₁, hk1, hv₁, hdir₁, hr₁⟩ :=
          combine_step1 hnt M₁ M₂ mode c₁ c₂ dir hv hdir hs1
        obtain ⟨hlt1, hm1⟩ := (reachesIn_runFrom_some_iff _ hr₁ m' out).mp hm'
        by_cases hs2 : stopAt2 mode M₁ M₂ c₁ c₂
        · exact ⟨k, Or.inr hs2⟩
        · obtain ⟨k₂, dir', tape₂, hk2, hv₂, hdir₂, hr₂⟩ :=
            combine_step2 hnt M₁ M₂ mode (stutterStep M₁ c₁) c₂ dir_m hv₁ hdir₁ hs2
          obtain ⟨_, hm2⟩ := (reachesIn_runFrom_some_iff _ hr₂ (m' - k₁) out).mp hm1
          exact ih (m' - k₁ - k₂) (by omega) (k + 1) dir' tape₂
            (by simpa only [Function.iterate_succ_apply'] using hv₂)
            (by simpa only [Function.iterate_succ_apply'] using hdir₂)
            (by simpa only [Function.iterate_succ_apply'] using hm2)
  · rintro ⟨n, hn⟩
    have hinv : ∀ k, (∃ s dir tape,
        ValidFourTrackTape ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head
          ((stutterStep M₁)^[k] (M₁.initConfig x)).tape
          ((stutterStep M₂)^[k] (M₂.initConfig x)).tape tape ∧
        StrictDir dir ((stutterStep M₁)^[k] (M₁.initConfig x)).head
          ((stutterStep M₂)^[k] (M₂.initConfig x)).head ∧
        BSSReachesIn (combineMachine M₁ M₂ mode) s ((combineMachine M₁ M₂ mode).initConfig x)
          (mkCombCfg mode (.inr (csStep1 ((stutterStep M₁)^[k] (M₁.initConfig x)).node
            ((stutterStep M₂)^[k] (M₂.initConfig x)).node dir))
            (4 * ((stutterStep M₁)^[k] (M₁.initConfig x)).head) tape)) ∨
        ∃ m, ((combineMachine M₁ M₂ mode).runSteps m x).isSome := by
      intro k; induction k with
      | zero =>
        have hzero : BSSReachesIn (combineMachine M₁ M₂ mode)
            ((fourTrackInitOps (R := R) N).length + 1)
            ((combineMachine M₁ M₂ mode).initConfig x)
            (mkCombCfg mode (.inr (csStep1 ((stutterStep M₁)^[0] (M₁.initConfig x)).node
              ((stutterStep M₂)^[0] (M₂.initConfig x)).node 1))
              (4 * ((stutterStep M₁)^[0] (M₁.initConfig x)).head)
              (foldOps 0 (fourTrackInitOps N) (initTape x))) := by
          dsimp only [combineMachine, mkCombCfg]; rw [mkGraphMachine_initConfig]
          exact prefix_run_reaches (R := R) (N := N) (K := CombineMode.outputDim mode)
            (fourTrackInitOps N) (csStep1 M₁.start M₂.start 1) (combineBody M₁ M₂ mode)
            (initTape x)
        exact Or.inl ⟨_, 1, _, validFourTrackTape_init x, rfl, hzero⟩
      | succ k ih =>
        rcases ih with ⟨s, dir, tape, hv, hdir, hreach⟩ | hh
        · set c₁ := (stutterStep M₁)^[k] (M₁.initConfig x)
          set c₂ := (stutterStep M₂)^[k] (M₂.initConfig x)
          by_cases hs1 : stopAt1 mode M₁ c₁
          · right
            obtain ⟨out, hout⟩ := hhalt1 (q₂ := c₂.node) (dir := dir) (tape := tape) hs1
            exact ⟨s + 2, by
              rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ hreach 2, hout]; simp⟩
          · obtain ⟨k₁, dir_m, tape₁, _, hv₁, hdir₁, hr₁⟩ :=
              combine_step1 hnt M₁ M₂ mode c₁ c₂ dir hv hdir hs1
            by_cases hs2 : stopAt2 mode M₁ M₂ c₁ c₂
            · right
              obtain ⟨out, hout⟩ := hhalt2 (q₂ := c₂.node) (dir := dir_m) (tape := tape₁) hs2
              exact ⟨s + k₁ + 2, by
                rw [BSSMachine.runSteps_def,
                  reachesIn_runFrom_add _ (reachesIn_trans _ hreach hr₁) 2, hout]; simp⟩
            · left; obtain ⟨k₂, dir', tape₂, _, hv₂, hdir₂, hr₂⟩ :=
                combine_step2 hnt M₁ M₂ mode (stutterStep M₁ c₁) c₂ dir_m hv₁ hdir₁ hs2
              exact ⟨s + k₁ + k₂, dir', tape₂,
                by simpa only [Function.iterate_succ_apply'] using hv₂,
                by simpa only [Function.iterate_succ_apply'] using hdir₂,
                by simpa only [Function.iterate_succ_apply'] using
                  reachesIn_trans _ (reachesIn_trans _ hreach hr₁) hr₂⟩
        · exact Or.inr hh
    rcases hinv n with ⟨s, dir, tape, hv, hdir, hreach⟩ | hh
    · rcases hn with hs1 | hs2
      · obtain ⟨out, hout⟩ :=
          hhalt1 (q₂ := ((stutterStep M₂)^[n] (M₂.initConfig x)).node) (dir := dir) (tape := tape)
            hs1
        exact ⟨s + 2, by rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ hreach 2, hout]; simp⟩
      · by_cases hs1 : stopAt1 mode M₁ ((stutterStep M₁)^[n] (M₁.initConfig x))
        · obtain ⟨out, hout⟩ :=
            hhalt1 (q₂ := ((stutterStep M₂)^[n] (M₂.initConfig x)).node) (dir := dir)
              (tape := tape) hs1
          exact ⟨s + 2, by
            rw [BSSMachine.runSteps_def, reachesIn_runFrom_add _ hreach 2, hout]; simp⟩
        · obtain ⟨k₁, dir_m, tape₁, _, _, _, hr₁⟩ :=
            combine_step1 hnt M₁ M₂ mode _ _ dir hv hdir hs1
          obtain ⟨out, hout⟩ :=
            hhalt2 (q₂ := ((stutterStep M₂)^[n] (M₂.initConfig x)).node) (dir := dir_m)
              (tape := tape₁) hs2
          exact ⟨s + k₁ + 2, by
            rw [BSSMachine.runSteps_def,
              reachesIn_runFrom_add _ (reachesIn_trans _ hreach hr₁) 2, hout]; simp⟩
    · exact hh

/-- The union of two BSS-semidecidable subsets of `Fin N → R` is BSS-semidecidable. -/
theorem IsBSSSemidecidable.union {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A B : Set (Fin N → R)} (hA : IsBSSSemidecidable A) (hB : IsBSSSemidecidable B) :
    IsBSSSemidecidable (A ∪ B) := by
  by_cases h01 : (0 : R) = 1
  · exact (subsingleton_decidable_and_semidecidable h01 (A ∪ B)).2
  have hnt : Nontrivial R := ⟨⟨0, 1, h01⟩⟩; obtain ⟨M₁, hM₁⟩ := hA; obtain ⟨M₂, hM₂⟩ := hB
  refine ⟨combineMachine M₁ M₂ .unionSemi, fun x ↦ ?_⟩
  rw [combine_semi_iff hnt M₁ M₂ .unionSemi (Or.inl rfl) x, Set.mem_union, ← hM₁ x, ← hM₂ x,
    M₁.dom_eval_iff, M₂.dom_eval_iff]
  suffices (∃ k, M₁.nodes ((stutterStep M₁)^[k] (M₁.initConfig x)).node = .output ∨
      M₂.nodes ((stutterStep M₂)^[k] (M₂.initConfig x)).node = .output) ↔
      (∃ n, (M₁.runSteps n x).isSome) ∨ (∃ n, (M₂.runSteps n x).isSome) by
    simpa [stopAt1, stopAt2] using this
  exact ⟨fun ⟨k, h⟩ ↦ h.elim
      (fun h1 ↦ let ⟨_, ho⟩ := runFrom_of_iter_stutterStep M₁ k _ h1
        Or.inl ⟨k + 1, by simp [BSSMachine.runSteps_def, ho]⟩)
      (fun h2 ↦ let ⟨_, ho⟩ := runFrom_of_iter_stutterStep M₂ k _ h2
        Or.inr ⟨k + 1, by simp [BSSMachine.runSteps_def, ho]⟩),
    fun h ↦ h.elim
      (fun ⟨n, hn⟩ ↦ let ⟨_, ho⟩ := Option.isSome_iff_exists.mp hn
        ⟨n, Or.inl (iter_stutterStep_of_runFrom M₁ ho)⟩)
      (fun ⟨n, hn⟩ ↦ let ⟨_, ho⟩ := Option.isSome_iff_exists.mp hn
        ⟨n, Or.inr (iter_stutterStep_of_runFrom M₂ ho)⟩)⟩

/-- The intersection of two BSS-semidecidable subsets of `Fin N → R` is BSS-semidecidable. -/
theorem IsBSSSemidecidable.inter {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A B : Set (Fin N → R)} (hA : IsBSSSemidecidable A) (hB : IsBSSSemidecidable B) :
    IsBSSSemidecidable (A ∩ B) := by
  by_cases h01 : (0 : R) = 1
  · exact (subsingleton_decidable_and_semidecidable h01 (A ∩ B)).2
  have hnt : Nontrivial R := ⟨⟨0, 1, h01⟩⟩; obtain ⟨M₁, hM₁⟩ := hA; obtain ⟨M₂, hM₂⟩ := hB
  refine ⟨combineMachine M₁ M₂ .interSemi, fun x ↦ ?_⟩
  rw [combine_semi_iff hnt M₁ M₂ .interSemi (Or.inr rfl) x, Set.mem_inter_iff, ← hM₁ x, ← hM₂ x,
    M₁.dom_eval_iff, M₂.dom_eval_iff]
  simp only [stopAt1, stopAt2, ne_eq, not_true_eq_false, false_and, false_or]
  have hmono : ∀ {M : BSSMachine R N 0} {cfg : BSSConfig R M.numNodes} {a b : ℕ},
      a ≤ b → M.nodes ((stutterStep M)^[a] cfg).node = .output →
      M.nodes ((stutterStep M)^[b] cfg).node = .output := by
    intro M cfg a b hab ha; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      rw [← add_assoc, Function.iterate_succ_apply', stutterStep_of_output M ih]; exact ih
  exact ⟨fun ⟨k, h2, h1⟩ ↦
      let ⟨o₁, ho₁⟩ := runFrom_of_iter_stutterStep M₁ (k + 1) (M₁.initConfig x)
        (by simpa [Function.iterate_succ_apply'] using h1)
      let ⟨o₂, ho₂⟩ := runFrom_of_iter_stutterStep M₂ k (M₂.initConfig x) h2
      ⟨⟨k + 2, by rw [BSSMachine.runSteps_def, ho₁]; rfl⟩,
        ⟨k + 1, by rw [BSSMachine.runSteps_def, ho₂]; rfl⟩⟩,
    fun ⟨⟨n₁, hn₁⟩, ⟨n₂, hn₂⟩⟩ ↦
      have hmax1 : M₁.nodes (stutterStep M₁ ((stutterStep M₁)^[max n₁ n₂]
          (M₁.initConfig x))).node = .output := by
        simpa [Function.iterate_succ_apply'] using
          hmono (le_trans (le_max_left n₁ n₂) (Nat.le_succ _))
            (iter_stutterStep_of_runFrom M₁ (Option.isSome_iff_exists.mp hn₁).choose_spec)
      ⟨max n₁ n₂,
        hmono (le_max_right n₁ n₂)
          (iter_stutterStep_of_runFrom M₂ (Option.isSome_iff_exists.mp hn₂).choose_spec),
        hmax1⟩⟩

/-- The union of two BSS-decidable subsets of `Fin N → R` is BSS-decidable. -/
theorem IsBSSDecidable.union {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A B : Set (Fin N → R)} (hA : IsBSSDecidable A) (hB : IsBSSDecidable B) :
    IsBSSDecidable (A ∪ B) :=
  IsBSSDecidable.of_semidecidable_and_compl (hA.isBSSSemidecidable.union hB.isBSSSemidecidable)
    (by rw [Set.compl_union]; exact hA.compl.isBSSSemidecidable.inter hB.compl.isBSSSemidecidable)

/-- The intersection of two BSS-decidable subsets of `Fin N → R` is BSS-decidable. -/
theorem IsBSSDecidable.inter {R : Type*} [Ring R] [LinearOrder R] {N : ℕ}
    {A B : Set (Fin N → R)} (hA : IsBSSDecidable A) (hB : IsBSSDecidable B) :
    IsBSSDecidable (A ∩ B) :=
  IsBSSDecidable.of_semidecidable_and_compl (hA.isBSSSemidecidable.inter hB.isBSSSemidecidable)
    (by rw [Set.compl_inter]; exact hA.compl.isBSSSemidecidable.union hB.compl.isBSSSemidecidable)

end ClosureProperties

end PaperLib.Computability

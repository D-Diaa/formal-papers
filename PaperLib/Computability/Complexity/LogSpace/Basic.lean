/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Nat.Log
public import PaperLib.Computability.Complexity.LogSpace.ReadOnlyTM2
public import PaperLib.Computability.Complexity.PolynomialHierarchy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Complexity.LogSpace.Simulation

/-!
# Logarithmic-Space Complexity (`InL`), Configuration Counting, and Inclusion in `P`

This module defines read-only-input bounded-workspace decision complexity
(`PaperLib.Computability.InReadOnlyDSPACE`) and logarithmic-space decidability
(`PaperLib.Computability.InL`), proves the configuration-counting time bound
`PaperLib.Turing.ReadOnlyTM2OutputsInSpace.to_outputsInTimeSpace` (every halting space-$S$
computation of a `ReadOnlyFinTM2` terminates within at most
$(|\Lambda|+1) \cdot |\sigma| \cdot (|w|+1) \cdot (\sum_k |\Gamma_k| + 1)^S$ steps), deduces
the standard complexity inclusions $\mathrm{L} \subseteq \mathrm{P} \subseteq \mathrm{NP} \cap
\mathrm{coNP} \subseteq \mathrm{PSPACE}$ (`PaperLib.Computability.InL.inP`, `.inNP`, `.inCoNP`,
`.inPSPACE`), proves Boolean closure laws for `InL` (`empty`, `univ`, `compl`, `union`,
`inter`), and exhibits non-vacuity and separation witnesses
(`PaperLib.Computability.inL_even_encodeNat`,
`PaperLib.Computability.not_inL_diagonalHalting_encodeNat`,
`PaperLib.Computability.exists_inL_and_not_inL`). All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.Computability.InReadOnlyDSPACE`: read-only-input workspace-$S$ decision class.
- `PaperLib.Computability.InL`: deterministic logarithmic-space decision class.

## Main results

- `PaperLib.Turing.ReadOnlyTM2OutputsInSpace.to_outputsInTimeSpace`: configuration-counting
  shortest-path bound converting `ReadOnlyTM2OutputsInSpace` to `ReadOnlyTM2OutputsInTimeSpace`.
- `PaperLib.Computability.InReadOnlyDSPACE.inDSPACE`, `PaperLib.Computability.InL.inP`,
  `PaperLib.Computability.InL.inNP`, `PaperLib.Computability.InL.inCoNP`,
  `PaperLib.Computability.InL.inPSPACE`: space-simulation and polynomial-time inclusions
  ($\mathrm{L} \subseteq \mathrm{P} \subseteq \mathrm{NP}, \mathrm{coNP}, \mathrm{PSPACE}$).
- `PaperLib.Computability.InL.empty`, `PaperLib.Computability.InL.univ`,
  `PaperLib.Computability.InL.compl`, `PaperLib.Computability.InL.union`,
  `PaperLib.Computability.InL.inter`: Boolean algebra closure of `InL`.
- `PaperLib.Computability.inL_even_encodeNat`,
  `PaperLib.Computability.not_inL_diagonalHalting_encodeNat`,
  `PaperLib.Computability.exists_inL_and_not_inL`: parity in `InL` and diagonal halting outside
  `InL`.

## References

- R. E. Stearns, J. Hartmanis, and P. M. Lewis, *Hierarchies of memory limited computations*
  (1965), 6th Annual Symposium on Switching Circuit Theory and Logical Design (SWCT 1965),
  179–190, Zbl 0229.02033.
- W. J. Savitch, *Relationships between nondeterministic and deterministic tape complexities*
  (1970), J. Comput. System Sci. 4(2), 177–192, doi:10.1016/S0022-0000(70)80006-X,
  Zbl 0188.33502.
- C. H. Papadimitriou, *Computational Complexity* (1994), Addison-Wesley,
  ISBN 0-201-53082-1, Zbl 0833.68049.
- M. Sipser, *Introduction to the Theory of Computation* (2006), 2nd ed., Thomson Course
  Technology, ISBN 978-0-619-21764-8, Zbl 1191.68311.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (2009), Cambridge
  University Press, doi:10.1017/CBO9780511804090, ISBN 978-0-521-42426-4, Zbl 1193.68112.

## Tags

computational complexity, logarithmic space, configuration counting, read-only Turing machine,
Boolean closure
-/

public section

open Turing Computability StateTransition

namespace PaperLib.Turing

private lemma iter_bind_none {τ : Type*} (f : τ → Option τ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma iter_bind_some_step {τ : Type*} (f : τ → Option τ) (n : ℕ) {c c' : τ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

private lemma iter_bind_some_none {τ : Type*} (f : τ → Option τ) (n : ℕ) {c : τ}
    (h : f c = none) : (flip bind f)^[n + 1] (some c) = none := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h, iter_bind_none]

private lemma iter_bind_some_of_add {τ : Type*} (f : τ → Option τ) {a b : ℕ}
    {c₀ c₁ : τ} (h : (flip bind f)^[a + b] (some c₀) = some c₁) :
    ∃ cmid : τ, (flip bind f)^[b] (some c₀) = some cmid ∧
      (flip bind f)^[a] (some cmid) = some c₁ := by
  rw [Function.iterate_add_apply] at h
  rcases hmid : (flip bind f)^[b] (some c₀) with _ | cmid
  · rw [hmid, iter_bind_none] at h; cases h
  · rw [hmid] at h; exact ⟨cmid, rfl, h⟩

private lemma shortest_path_pigeonhole {τ α : Type*} [Fintype α] (step : τ → Option τ)
    (P : τ → Prop) (key : τ → α) (hinj : ∀ x y, P x → P y → key x = key y → x = y)
    {c₀ c₁ : τ} (steps : ℕ) (hev : (flip bind step)^[steps] (some c₀) = some c₁)
    (hP : ∀ j ≤ steps, ∀ c, (flip bind step)^[j] (some c₀) = some c → P c) :
    ∃ steps' ≤ Fintype.card α, (flip bind step)^[steps'] (some c₀) = some c₁ ∧
      ∀ j ≤ steps', ∀ c, (flip bind step)^[j] (some c₀) = some c → P c := by
  induction steps using Nat.strong_induction_on with
  | ind steps ih =>
    by_cases hle : steps ≤ Fintype.card α
    · exact ⟨steps, hle, hev, hP⟩
    · have hlt : Fintype.card α < steps + 1 := by omega
      have hstate : ∀ j : Fin (steps + 1),
          ∃ cj : τ, (flip bind step)^[j.1] (some c₀) = some cj := fun j ↦ by
        rcases iter_bind_some_of_add step
            (show (flip bind step)^[(steps - j.1) + j.1] (some c₀) = some c₁ by
              rw [show steps - j.1 + j.1 = steps by omega]; exact hev) with
          ⟨cj, hcj, _⟩
        exact ⟨cj, hcj⟩
      choose st hst using hstate
      have hcard : Fintype.card α < Fintype.card (Fin (steps + 1)) := by
        simpa [Fintype.card_fin] using hlt
      obtain ⟨i₁, i₂, hne, hkey⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ key (st j)) hcard
      have hor : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      have aux : ∀ a b : Fin (steps + 1), a.1 < b.1 → key (st a) = key (st b) →
          ∃ steps' ≤ Fintype.card α, (flip bind step)^[steps'] (some c₀) = some c₁ ∧
            ∀ j ≤ steps', ∀ c, (flip bind step)^[j] (some c₀) = some c → P c := by
        intro a b hab hkab
        have haP : P (st a) := hP a.1 (Nat.lt_succ_iff.mp a.2) (st a) (hst a)
        have hbP : P (st b) := hP b.1 (Nat.lt_succ_iff.mp b.2) (st b) (hst b)
        have heq : st a = st b := hinj (st a) (st b) haP hbP hkab
        have hdrop : steps - b.1 + a.1 < steps := by
          have : b.1 ≤ steps := Nat.lt_succ_iff.mp b.2
          omega
        have hev' : (flip bind step)^[steps - b.1 + a.1] (some c₀) = some c₁ := by
          rw [Function.iterate_add_apply, hst a, heq, ← hst b, ← Function.iterate_add_apply,
            show steps - b.1 + b.1 = steps by have := Nat.lt_succ_iff.mp b.2; omega]
          exact hev
        have hP' : ∀ j ≤ steps - b.1 + a.1, ∀ c,
            (flip bind step)^[j] (some c₀) = some c → P c := by
          intro j hj c hc
          by_cases hja : j ≤ a.1
          · exact hP j (by omega) c hc
          · have hj_eq : j = (j - a.1) + a.1 := by omega
            rw [hj_eq, Function.iterate_add_apply, hst a, heq, ← hst b,
              ← Function.iterate_add_apply] at hc
            exact hP ((j - a.1) + b.1) (by omega) c hc
        exact ih (steps - b.1 + a.1) hdrop hev' hP'
      rcases hor with hlt_ab | hlt_ba
      · exact aux i₁ i₂ hlt_ab hkey
      · exact aux i₂ i₁ hlt_ba hkey.symm

private noncomputable def flattenStk (tm : ReadOnlyFinTM2) (stk : ∀ k : tm.K, List (tm.Γ k)) :
    List (Σ k : tm.K, tm.Γ k) :=
  (List.finRange (Fintype.card tm.K)).flatMap fun i ↦
    (stk ((Fintype.equivFin tm.K).symm i)).map fun x ↦ ⟨(Fintype.equivFin tm.K).symm i, x⟩

private lemma flattenStk_length (tm : ReadOnlyFinTM2) (stk : ∀ k : tm.K, List (tm.Γ k)) :
    (flattenStk tm stk).length = ∑ k : tm.K, (stk k).length := by
  let _ := tm.kFin
  simp only [flattenStk, List.length_flatMap, List.length_map]
  rw [← Fin.sum_univ_def]
  exact Fintype.sum_equiv (Fintype.equivFin tm.K).symm _ _ fun _ ↦ rfl

private def extractStk {K : Type} [DecidableEq K] {Γ : K → Type} (k₀ : K) :
    List (Σ k : K, Γ k) → List (Γ k₀)
  | [] => []
  | p :: ps =>
    if h : p.1 = k₀ then (h ▸ p.2) :: extractStk k₀ ps else extractStk k₀ ps

private lemma extractStk_append {K : Type} [DecidableEq K] {Γ : K → Type} (k₀ : K)
    (xs ys : List (Σ k : K, Γ k)) :
    extractStk k₀ (xs ++ ys) = extractStk k₀ xs ++ extractStk k₀ ys := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, extractStk]
    split_ifs <;> simp [ih]

private lemma extractStk_map_eq {K : Type} [DecidableEq K] {Γ : K → Type} (k₀ : K)
    (L : List (Γ k₀)) :
    extractStk k₀ (L.map fun x ↦ (⟨k₀, x⟩ : Σ k : K, Γ k)) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [extractStk, ih]

private lemma extractStk_map_ne {K : Type} [DecidableEq K] {Γ : K → Type} {k₀ k₁ : K}
    (hne : k₁ ≠ k₀) (L : List (Γ k₁)) :
    extractStk k₀ (L.map fun x ↦ (⟨k₁, x⟩ : Σ k : K, Γ k)) = [] := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp [extractStk, hne, ih]

private lemma extractStk_flatMap_finRange {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    (e : Fin (Fintype.card K) ≃ K) (stk : ∀ k : K, List (Γ k)) (k₀ : K)
    (is : List (Fin (Fintype.card K))) (hnd : is.Nodup) :
    extractStk k₀ (is.flatMap fun i ↦ (stk (e i)).map fun x ↦ ⟨e i, x⟩) =
      if e.symm k₀ ∈ is then stk k₀ else [] := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.nodup_cons] at hnd
    rw [List.flatMap_cons, extractStk_append, ih hnd.2]
    by_cases hi : e i = k₀
    · have heq : e.symm k₀ = i := by simp [← hi]
      have hcast : ∀ a : K, a = e i →
          extractStk a ((stk (e i)).map fun x ↦ ⟨e i, x⟩) = stk a := by
        intro a ha; subst ha; exact extractStk_map_eq _ _
      rw [hcast k₀ hi.symm]
      have hmem : e.symm k₀ ∈ i :: is := by simp [heq]
      have hnot : e.symm k₀ ∉ is := heq ▸ hnd.1
      simp [hmem, hnot]
    · have hne : e.symm k₀ ≠ i := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
      rw [extractStk_map_ne hi]
      simp [hne]

private lemma extractStk_flattenStk (tm : ReadOnlyFinTM2) (stk : ∀ k : tm.K, List (tm.Γ k))
    (k₀ : tm.K) :
    extractStk k₀ (flattenStk tm stk) = stk k₀ := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  rw [flattenStk, extractStk_flatMap_finRange (Fintype.equivFin tm.K).symm stk k₀
    (List.finRange _) (List.nodup_finRange _)]
  simp [List.mem_finRange]

private lemma list_eq_of_getElem?_eq_fin {α : Type*} {S : ℕ} {u v : List α}
    (hu : u.length ≤ S) (hv : v.length ≤ S)
    (h : (fun j : Fin S ↦ u[j.1]?) = (fun j : Fin S ↦ v[j.1]?)) : u = v := by
  refine List.ext_getElem? fun j ↦ ?_
  by_cases hj : j < S
  · exact congr_fun h ⟨j, hj⟩
  · have h1 : u.length ≤ j := hu.trans (Nat.not_lt.mp hj)
    have h2 : v.length ≤ j := hv.trans (Nat.not_lt.mp hj)
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

private lemma ro_tape_inv_of_step {tm : ReadOnlyFinTM2} {L : List tm.αΓ} {t : ℕ}
    {c : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ}
    (h : (flip bind (ReadOnlyTM2.step tm.m))^[t] (some (tm.initList L)) = some c) :
    c.inLeft.reverse ++ c.inRight = L := by
  let _ := tm.kDecidableEq
  have ht : ∀ s c₀ c₁, (flip bind (ReadOnlyTM2.step tm.m))^[s] (some c₀) = some c₁ →
      c₁.inLeft.reverse ++ c₁.inRight = c₀.inLeft.reverse ++ c₀.inRight := fun s ↦ by
    induction s with
    | zero => intro c₀ c₁ hc; obtain rfl := Option.some.inj hc; rfl
    | succ s ih =>
      intro c₀ c₁ hc
      rcases hs : ReadOnlyTM2.step tm.m c₀ with _ | cmid
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (ReadOnlyTM2.step tm.m))^[s] (ReadOnlyTM2.step tm.m c₀) = some c₁ at hc
        rw [hs, iter_bind_none] at hc; cases hc
      · rw [Function.iterate_succ_apply] at hc
        change (flip bind (ReadOnlyTM2.step tm.m))^[s] (ReadOnlyTM2.step tm.m c₀) = some c₁ at hc
        rw [hs] at hc
        exact (ih cmid c₁ hc).trans (ReadOnlyTM2.step_tape_eq hs)
  simpa [ReadOnlyFinTM2.initList_inLeft, ReadOnlyFinTM2.initList_inRight] using
    ht t (tm.initList L) c h

/-- Configuration-counting time bound: every `ReadOnlyTM2OutputsInSpace tm L b S` computation
also terminates within `(Fintype.card tm.Λ + 1) * Fintype.card tm.σ * (L.length + 1) *
(∑ k : tm.K, Fintype.card (tm.Γ k) + 1) ^ S` steps while preserving workspace `S`. -/
theorem ReadOnlyTM2OutputsInSpace.to_outputsInTimeSpace {tm : ReadOnlyFinTM2}
    {L : List tm.αΓ} {b : Bool} {S : ℕ} (h : ReadOnlyTM2OutputsInSpace tm L b S) :
    ReadOnlyTM2OutputsInTimeSpace tm L b
      ((Fintype.card tm.Λ + 1) * Fintype.card tm.σ * (L.length + 1) *
        (∑ k : tm.K, Fintype.card (tm.Γ k) + 1) ^ S) S := by
  let _ := tm.kDecidableEq
  let _ := tm.kFin
  let _ := tm.ΓFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  rw [readOnlyTM2OutputsInSpace_def] at h
  rcases h with ⟨steps, c, hev, hl, hacc, hsp⟩
  -- Step 1: define the finite configuration key (label, register, head position, stacks).
  let α := Option tm.Λ × tm.σ × Fin (L.length + 1) × (Fin S → Option (Σ k : tm.K, tm.Γ k))
  let P : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ → Prop :=
    fun c' ↦ c'.inLeft.reverse ++ c'.inRight = L ∧ c'.workSpace ≤ S
  let key : ReadOnlyTM2.Cfg tm.αΓ tm.Γ tm.Λ tm.σ → α := fun c' ↦
    (c'.l, c'.var,
      ⟨min c'.inLeft.length L.length, Nat.lt_succ_of_le (min_le_right _ _)⟩,
      fun j ↦ (flattenStk tm c'.stk)[j.1]?)
  -- Step 2: prove `key` is injective on configurations satisfying `P`.
  have hinj : ∀ x y, P x → P y → key x = key y → x = y := by
    intro x y ⟨hxT, hxS⟩ ⟨hyT, hyS⟩ hxy
    have hl' : x.l = y.l := congrArg Prod.fst hxy
    have h2 : (key x).2 = (key y).2 := congrArg Prod.snd hxy
    have hvar : x.var = y.var := congrArg Prod.fst h2
    have h3 : (key x).2.2 = (key y).2.2 := congrArg Prod.snd h2
    have hlen_min : min x.inLeft.length L.length = min y.inLeft.length L.length :=
      congrArg Fin.val (congrArg Prod.fst h3)
    have hxl_le : x.inLeft.length ≤ L.length := by
      have := congrArg List.length hxT
      simp only [List.length_append, List.length_reverse] at this
      omega
    have hyl_le : y.inLeft.length ≤ L.length := by
      have := congrArg List.length hyT
      simp only [List.length_append, List.length_reverse] at this
      omega
    have hlen : x.inLeft.length = y.inLeft.length := by
      simpa [min_eq_left hxl_le, min_eq_left hyl_le] using hlen_min
    have hcomb : x.inLeft.reverse ++ x.inRight = y.inLeft.reverse ++ y.inRight :=
      hxT.trans hyT.symm
    have hrev_len : x.inLeft.reverse.length = y.inLeft.reverse.length := by
      simpa using hlen
    have hrev_eq : x.inLeft.reverse = y.inLeft.reverse := by
      have h1 := congrArg (List.take x.inLeft.reverse.length) hcomb
      rwa [List.take_left, hrev_len, List.take_left] at h1
    have hinLeft : x.inLeft = y.inLeft := List.reverse_injective hrev_eq
    have hinRight : x.inRight = y.inRight := by
      have h1 := congrArg (List.drop x.inLeft.reverse.length) hcomb
      rwa [List.drop_left, hrev_len, List.drop_left] at h1
    have hflat_idx : (fun j : Fin S ↦ (flattenStk tm x.stk)[j.1]?) =
        (fun j : Fin S ↦ (flattenStk tm y.stk)[j.1]?) := congrArg Prod.snd h3
    have hfx_len : (flattenStk tm x.stk).length ≤ S := by
      rw [flattenStk_length, ← ReadOnlyTM2.Cfg.workSpace_def]; exact hxS
    have hfy_len : (flattenStk tm y.stk).length ≤ S := by
      rw [flattenStk_length, ← ReadOnlyTM2.Cfg.workSpace_def]; exact hyS
    have hflat : flattenStk tm x.stk = flattenStk tm y.stk :=
      list_eq_of_getElem?_eq_fin hfx_len hfy_len hflat_idx
    have hstk : ∀ k, x.stk k = y.stk k := fun k ↦ by
      rw [← extractStk_flattenStk tm x.stk k, ← extractStk_flattenStk tm y.stk k, hflat]
    exact ReadOnlyTM2.Cfg.ext hl' hvar hinLeft hinRight hstk
  -- Step 3: excise repeated configurations by pigeonhole and compute `Fintype.card α`.
  have hP : ∀ j ≤ steps, ∀ c',
      (flip bind (ReadOnlyTM2.step tm.m))^[j] (some (tm.initList L)) = some c' → P c' :=
    fun j hj c' hc' ↦ ⟨ro_tape_inv_of_step hc', hsp j hj c' hc'⟩
  obtain ⟨steps', hle_card, hev', hP'⟩ :=
    shortest_path_pigeonhole (ReadOnlyTM2.step tm.m) P key hinj steps hev hP
  have hcard : Fintype.card α =
      (Fintype.card tm.Λ + 1) * Fintype.card tm.σ * (L.length + 1) *
        (∑ k : tm.K, Fintype.card (tm.Γ k) + 1) ^ S := by
    simp only [α, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_sigma, mul_assoc]
  rw [readOnlyTM2OutputsInTimeSpace_def]
  exact ⟨steps', c, hcard ▸ hle_card, hev', hl, hacc, fun j hj c' hc' ↦ (hP' j hj c' hc').2⟩

end PaperLib.Turing

namespace PaperLib.Computability

open PaperLib.Turing

/-- Read-only-input deterministic space-$S$ decision class
($\mathrm{DSPACE}^{\mathrm{ro}}_{e_\alpha}(S)$): `L : Set α` is decided by a `ReadOnlyFinTM2` using
workspace at most `S (ea x).length`. -/
def InReadOnlyDSPACE {α αΓ : Type} (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) : Prop :=
  ∃ (d : α → Bool) (tm : ReadOnlyFinTM2) (e : tm.αΓ ≃ αΓ),
    (∀ x, x ∈ L ↔ d x = true) ∧
      ∀ x : α, ReadOnlyTM2OutputsInSpace tm ((ea x).map e.invFun) (d x) (S (ea x).length)

/-- Definitional unfolding of `PaperLib.Computability.InReadOnlyDSPACE`. -/
lemma inReadOnlyDSPACE_def {α αΓ : Type} (ea : α → List αΓ) (S : ℕ → ℕ) (L : Set α) :
    InReadOnlyDSPACE ea S L =
      (∃ (d : α → Bool) (tm : ReadOnlyFinTM2) (e : tm.αΓ ≃ αΓ),
        (∀ x, x ∈ L ↔ d x = true) ∧
          ∀ x : α, ReadOnlyTM2OutputsInSpace tm ((ea x).map e.invFun) (d x) (S (ea x).length)) :=
  by rfl

/-- Equivalence characterization of `PaperLib.Computability.InReadOnlyDSPACE`. -/
@[grind =]
lemma inReadOnlyDSPACE_iff {α αΓ : Type} {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α} :
    InReadOnlyDSPACE ea S L ↔
      ∃ (d : α → Bool) (tm : ReadOnlyFinTM2) (e : tm.αΓ ≃ αΓ),
        (∀ x, x ∈ L ↔ d x = true) ∧
          ∀ x : α, ReadOnlyTM2OutputsInSpace tm ((ea x).map e.invFun) (d x) (S (ea x).length) :=
  by exact Iff.rfl

/-- Monotone weakening of workspace bounds for `InReadOnlyDSPACE`. -/
theorem InReadOnlyDSPACE.mono {α αΓ : Type} {ea : α → List αΓ} {S₁ S₂ : ℕ → ℕ} {L : Set α}
    (h : InReadOnlyDSPACE ea S₁ L) (hS : ∀ n, S₁ n ≤ S₂ n) :
    InReadOnlyDSPACE ea S₂ L := by
  rcases h with ⟨d, tm, e, hdL, hdS⟩
  exact ⟨d, tm, e, hdL, fun x ↦ (hdS x).mono (hS (ea x).length)⟩

/-- Every read-only space-$S$ decision problem belongs to standard multi-stack
`InDSPACE ea (fun n ↦ n + S n + 1) L`. -/
theorem InReadOnlyDSPACE.inDSPACE {α αΓ : Type} {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (hL : InReadOnlyDSPACE ea S L) : InDSPACE ea (fun n ↦ n + S n + 1) L := by
  rcases hL with ⟨d, tm, e, hdL, hdS⟩
  rw [inDSPACE_iff]
  refine ⟨d, hdL, computableInSpace_iff.mpr ⟨tm.toFinTM2, e, Equiv.refl Bool, fun x ↦ ?_⟩⟩
  have hsp := (hdS x).toTM2OutputsInSpace
  have hmap : List.map (Equiv.refl Bool).invFun (encodeBool (d x)) = encodeBool (d x) := by simp
  simpa only [hmap, ReadOnlyFinTM2.toFinTM2_k₀, ReadOnlyFinTM2.toFinTM2_k₁,
    ReadOnlyFinTM2.toFinTM2_Γ, List.length_map] using hsp

/-- Deterministic logarithmic-space decision class ($\mathrm{L}_{e_\alpha}$ /
$\mathrm{LOGSPACE}_{e_\alpha}$): `L : Set α` is decided by a `ReadOnlyFinTM2` using at most
`C * Nat.log 2 (n + 2)` workspace on inputs of length `n`. -/
def InL {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ C : ℕ, InReadOnlyDSPACE ea (fun n ↦ C * Nat.log 2 (n + 2)) L

/-- Definitional unfolding of `PaperLib.Computability.InL`. -/
lemma inL_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    InL ea L = (∃ C : ℕ, InReadOnlyDSPACE ea (fun n ↦ C * Nat.log 2 (n + 2)) L) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.InL`. -/
@[grind =]
lemma inL_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InL ea L ↔ ∃ C : ℕ, InReadOnlyDSPACE ea (fun n ↦ C * Nat.log 2 (n + 2)) L := by exact Iff.rfl

/-- Constructing `InL` from any `InReadOnlyDSPACE` bound dominated by `C * Nat.log 2 (n + 2)`. -/
theorem InL.of_readOnlyDSPACE_le {α αΓ : Type} {ea : α → List αΓ} {S : ℕ → ℕ} {L : Set α}
    (h : InReadOnlyDSPACE ea S L) (C : ℕ) (hC : ∀ n, S n ≤ C * Nat.log 2 (n + 2)) :
    InL ea L := by
  exact ⟨C, h.mono hC⟩

/-- Constructing `InL` from an affine logarithmic workspace bound `C₀ * Nat.log 2 (n + 2) + C₁`. -/
theorem InL.of_affine_log {α αΓ : Type} {ea : α → List αΓ} {C₀ C₁ : ℕ} {L : Set α}
    (h : InReadOnlyDSPACE ea (fun n ↦ C₀ * Nat.log 2 (n + 2) + C₁) L) :
    InL ea L := by
  refine ⟨C₀ + C₁, h.mono fun n ↦ ?_⟩
  have hlog : 1 ≤ Nat.log 2 (n + 2) := by
    rw [Nat.le_log_iff_pow_le (by omega) (by omega)]
    omega
  rw [Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right C₁ hlog) _

private lemma pow_le_two_pow_self (B : ℕ) : B ≤ 2 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
    rw [pow_succ']
    omega

/-- Fundamental inclusion $\mathrm{L} \subseteq \mathrm{P}$ via configuration counting and
`FinTM2` simulation. -/
theorem InL.inP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InL ea L) :
    InP ea L := by
  rcases hL with ⟨C, d, tm, e, hdL, hdS⟩
  let _ := tm.kFin
  let _ := tm.ΓFin
  let _ := tm.ΛFin
  let _ := tm.σFin
  let C₀ := (Fintype.card tm.Λ + 1) * Fintype.card tm.σ
  let B := ∑ k : tm.K, Fintype.card (tm.Γ k) + 1
  let p : Polynomial ℕ :=
    Polynomial.C C₀ * (Polynomial.X + 1) * (Polynomial.X + 2) ^ (B * C) +
      Polynomial.X + Polynomial.C C * (Polynomial.X + 2) +
      Polynomial.C (Fintype.card tm.K + 5)
  rw [inP_iff]
  refine ⟨d, hdL, computableInPolyTime_iff_exists_poly.mpr ⟨p, computableInTime_iff.mpr ?_⟩⟩
  refine ⟨⟨⟨tm.toFinTM2, e, Equiv.refl Bool⟩, fun n ↦ p.eval n, fun x ↦ ?_⟩, fun _ ↦ le_rfl⟩
  let Lx := (ea x).map e.invFun
  have hts := PaperLib.Turing.ReadOnlyTM2OutputsInSpace.to_outputsInTimeSpace (hdS x)
  have htm2 := hts.toTM2OutputsInTime
  have hlen : Lx.length = (ea x).length := List.length_map _
  have hpow : B ^ (C * Nat.log 2 ((ea x).length + 2)) ≤ ((ea x).length + 2) ^ (B * C) := by
    have hB : B ≤ 2 ^ B := pow_le_two_pow_self B
    calc
      B ^ (C * Nat.log 2 ((ea x).length + 2))
          ≤ (2 ^ B) ^ (C * Nat.log 2 ((ea x).length + 2)) :=
        Nat.pow_le_pow_left hB _
      _ = (2 ^ Nat.log 2 ((ea x).length + 2)) ^ (B * C) := by
        rw [← pow_mul, ← pow_mul]; congr 1; ac_rfl
      _ ≤ ((ea x).length + 2) ^ (B * C) :=
        Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
  have hlog : Nat.log 2 ((ea x).length + 2) ≤ (ea x).length + 2 := Nat.log_le_self _ _
  have hbd : C₀ * (Lx.length + 1) * B ^ (C * Nat.log 2 ((ea x).length + 2)) +
      Lx.length + C * Nat.log 2 ((ea x).length + 2) + Fintype.card tm.K + 5 ≤
      p.eval (ea x).length := by
    rw [hlen]
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    have hmul1 : C₀ * ((ea x).length + 1) * B ^ (C * Nat.log 2 ((ea x).length + 2)) ≤
        C₀ * ((ea x).length + 1) * ((ea x).length + 2) ^ (B * C) :=
      Nat.mul_le_mul_left _ hpow
    have hmul2 : C * Nat.log 2 ((ea x).length + 2) ≤ C * ((ea x).length + 2) :=
      Nat.mul_le_mul_left C hlog
    omega
  have hmap : List.map (Equiv.refl Bool).invFun (encodeBool (d x)) = encodeBool (d x) := by simp
  simpa only [hmap, ReadOnlyFinTM2.toFinTM2_k₀, ReadOnlyFinTM2.toFinTM2_k₁,
    ReadOnlyFinTM2.toFinTM2_Γ] using htm2.mono hbd

/-- Every logarithmic-space decision problem belongs to `InNP`. -/
theorem InL.inNP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InL ea L) : InNP ea L :=
  hL.inP.inNP

/-- Every logarithmic-space decision problem belongs to `InCoNP`. -/
theorem InL.inCoNP {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InL ea L) :
    InCoNP ea L :=
  hL.inP.inCoNP

/-- Every logarithmic-space decision problem belongs to `InPSPACE`. -/
theorem InL.inPSPACE {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InL ea L) :
    InPSPACE ea L :=
  hL.inP.inPSPACE

private abbrev constReadOnlyTM2 (αΓ : Type) [Fintype αΓ] (b₀ : Bool) : ReadOnlyFinTM2 where
  αΓ := αΓ
  K := Empty
  Γ := Empty.elim
  ΓFin := fun k ↦ k.elim
  Λ := Unit
  main := ()
  σ := Unit
  initialState := ()
  accept := fun _ ↦ b₀
  αΓFin := inferInstance
  m := fun _ ↦ .halt

private lemma constReadOnlyTM2_outputs {αΓ : Type} [Fintype αΓ] (b₀ : Bool) (L : List αΓ) :
    ReadOnlyTM2OutputsInSpace (constReadOnlyTM2 αΓ b₀) L b₀ 0 := by
  rw [readOnlyTM2OutputsInSpace_def]
  have hst : ReadOnlyTM2.step (constReadOnlyTM2 αΓ b₀).m
      ((constReadOnlyTM2 αΓ b₀).initList L) =
      some ⟨none, (), [], L, fun k ↦ Empty.elim k⟩ := by
    rw [ReadOnlyFinTM2.initList_def, ReadOnlyTM2.step_some]
    dsimp only [constReadOnlyTM2]
    rw [ReadOnlyTM2.stepAux_halt]
    exact congrArg some (ReadOnlyTM2.Cfg.ext rfl rfl rfl rfl fun k ↦ Empty.elim k)
  refine ⟨1, ⟨none, (), [], L, fun k ↦ Empty.elim k⟩, ?_, rfl, rfl, fun j hj c' hc' ↦ ?_⟩
  · rw [Function.iterate_one]; exact hst
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc'
      rw [ReadOnlyTM2.Cfg.workSpace_def]
      simp [ReadOnlyFinTM2.initList_stk]
    · rw [Function.iterate_one] at hc'
      change ReadOnlyTM2.step (constReadOnlyTM2 αΓ b₀).m
        ((constReadOnlyTM2 αΓ b₀).initList L) = some c' at hc'
      rw [hst] at hc'; obtain rfl := Option.some.inj hc'
      simp [ReadOnlyTM2.Cfg.workSpace_def]

/-- The empty set belongs to `InL ea` over any finite alphabet `αΓ`. -/
theorem InL.empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InL ea (∅ : Set α) := by
  let _ := Fintype.ofFinite αΓ
  refine ⟨0, fun _ ↦ false, constReadOnlyTM2 αΓ false, Equiv.refl αΓ,
    fun _ ↦ by simp, fun x ↦ (constReadOnlyTM2_outputs false _).mono (Nat.zero_le _)⟩

/-- The universal set belongs to `InL ea` over any finite alphabet `αΓ`. -/
theorem InL.univ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) : InL ea (Set.univ : Set α) := by
  let _ := Fintype.ofFinite αΓ
  refine ⟨0, fun _ ↦ true, constReadOnlyTM2 αΓ true, Equiv.refl αΓ,
    fun _ ↦ by simp, fun x ↦ (constReadOnlyTM2_outputs true _).mono (Nat.zero_le _)⟩

/-- Closure of `InL` under set complement. -/
theorem InL.compl {α αΓ : Type} {ea : α → List αΓ} {L : Set α} (hL : InL ea L) :
    InL ea Lᶜ := by
  rcases hL with ⟨C, d, tm, e, hdL, hdS⟩
  let tm' : ReadOnlyFinTM2 := { tm with accept := fun v ↦ !tm.accept v }
  refine ⟨C, Bool.not ∘ d, tm', e, fun x ↦ by simp [Set.mem_compl_iff, hdL x], fun x ↦ ?_⟩
  have hx := hdS x
  rw [readOnlyTM2OutputsInSpace_def] at hx ⊢
  rcases hx with ⟨steps, c, hev, hl, hacc, hsp⟩
  exact ⟨steps, c, hev, hl, by simp [tm', hacc], hsp⟩

private abbrev seqΓ {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) : K₁ ⊕ K₂ → Type :=
  Sum.rec Γ₁ Γ₂

private def seqLiftStmt₂ {αΓ₁ αΓ₂ K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ₂ σ₁ σ₂ : Type} (e₁₂ : αΓ₁ ≃ αΓ₂) :
    ReadOnlyTM2.Stmt αΓ₂ Γ₂ Λ₂ σ₂ →
      ReadOnlyTM2.Stmt αΓ₁ (seqΓ Γ₁ Γ₂) (Λ₁ ⊕ Unit ⊕ Λ₂) (σ₁ × σ₂ × Bool × Bool)
  | .push k f q =>
    .push (.inr k) (fun s ↦ f s.2.1) (seqLiftStmt₂ e₁₂ q)
  | .peek k f q =>
    .peek (.inr k) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (seqLiftStmt₂ e₁₂ q)
  | .pop k f q =>
    .pop (.inr k) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (seqLiftStmt₂ e₁₂ q)
  | .readInput f q =>
    .readInput (fun s o ↦ (s.1, f s.2.1 (o.map e₁₂), s.2.2)) (seqLiftStmt₂ e₁₂ q)
  | .atInputStart f q =>
    .atInputStart (fun s b ↦ (s.1, f s.2.1 b, s.2.2)) (seqLiftStmt₂ e₁₂ q)
  | .moveInput d q => .moveInput d (seqLiftStmt₂ e₁₂ q)
  | .load a q => .load (fun s ↦ (s.1, a s.2.1, s.2.2)) (seqLiftStmt₂ e₁₂ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c s.2.1) (seqLiftStmt₂ e₁₂ q₁) (seqLiftStmt₂ e₁₂ q₂)
  | .goto l => .goto fun s ↦ .inr (.inr (l s.2.1))
  | .halt => .halt

private def seqStk₂ {K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, List (seqΓ Γ₁ Γ₂ k)
  | .inl k => S₁ k
  | .inr k => S₂ k

private lemma seqStk₂_update_inr {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) (u : List (Γ₂ k)) :
    Function.update (seqStk₂ S₁ S₂) (.inr k) u = seqStk₂ S₁ (Function.update S₂ k u) := by
  funext j; rcases j with j | j
  · rfl
  · by_cases hk : j = k
    · subst hk; simp [seqStk₂]
    · rw [Function.update_of_ne (fun h ↦ hk (Sum.inr.inj h))]
      dsimp only [seqStk₂]; rw [Function.update_of_ne hk]

private lemma seqStk₂_update_inl {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) (u : List (Γ₁ k)) :
    Function.update (seqStk₂ S₁ S₂) (.inl k) u = seqStk₂ (Function.update S₁ k u) S₂ := by
  funext j; rcases j with j | j
  · by_cases hk : j = k
    · subst hk; simp [seqStk₂]
    · rw [Function.update_of_ne (fun h ↦ hk (Sum.inl.inj h))]
      dsimp only [seqStk₂]; rw [Function.update_of_ne hk]
  · rfl

private def seqCfg₂ {αΓ₁ αΓ₂ K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ₂ σ₁ σ₂ : Type} (e₁₂ : αΓ₁ ≃ αΓ₂) (v₁ : σ₁) (flags : Bool × Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (c₂ : ReadOnlyTM2.Cfg αΓ₂ Γ₂ Λ₂ σ₂) :
    ReadOnlyTM2.Cfg αΓ₁ (seqΓ Γ₁ Γ₂) (Λ₁ ⊕ Unit ⊕ Λ₂) (σ₁ × σ₂ × Bool × Bool) :=
  ⟨c₂.l.map (fun l ↦ .inr (.inr l)), (v₁, c₂.var, flags),
    c₂.inLeft.map e₁₂.symm, c₂.inRight.map e₁₂.symm, seqStk₂ S₁ c₂.stk⟩

private lemma stepAux_seqLiftStmt₂ {αΓ₁ αΓ₂ K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} (Λ₁ : Type) {Λ₂ σ₁ σ₂ : Type}
    (e₁₂ : αΓ₁ ≃ αΓ₂) (v₁ : σ₁) (flags : Bool × Bool) (S₁ : ∀ k, List (Γ₁ k))
    (q : ReadOnlyTM2.Stmt αΓ₂ Γ₂ Λ₂ σ₂) (v₂ : σ₂) (lft₂ rgt₂ : List αΓ₂)
    (S₂ : ∀ k, List (Γ₂ k)) :
    ReadOnlyTM2.stepAux (seqLiftStmt₂ (Λ₁ := Λ₁) (σ₁ := σ₁) e₁₂ q) (v₁, v₂, flags)
        (lft₂.map e₁₂.symm) (rgt₂.map e₁₂.symm) (seqStk₂ S₁ S₂) =
      seqCfg₂ e₁₂ v₁ flags S₁ (ReadOnlyTM2.stepAux q v₂ lft₂ rgt₂ S₂) := by
  induction q generalizing v₂ lft₂ rgt₂ S₂ with
  | push k f q ih =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_push, ReadOnlyTM2.stepAux_push]
    dsimp only [seqStk₂]; rw [seqStk₂_update_inr]; exact ih v₂ lft₂ rgt₂ _
  | peek k f q ih =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_peek, ReadOnlyTM2.stepAux_peek]
    exact ih _ lft₂ rgt₂ S₂
  | pop k f q ih =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_pop, ReadOnlyTM2.stepAux_pop]
    dsimp only [seqStk₂]; rw [seqStk₂_update_inr]; exact ih _ lft₂ rgt₂ _
  | readInput f q ih =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_readInput, ReadOnlyTM2.stepAux_readInput]
    cases rgt₂ with
    | nil => exact ih _ lft₂ [] S₂
    | cons x xs =>
      simp only [List.map_cons, List.head?_cons, Option.map_some, Equiv.apply_symm_apply]
      exact ih _ lft₂ (x :: xs) S₂
  | atInputStart f q ih =>
    dsimp only [seqLiftStmt₂]
    rw [ReadOnlyTM2.stepAux_atInputStart, ReadOnlyTM2.stepAux_atInputStart]
    cases lft₂ <;> exact ih _ _ rgt₂ S₂
  | moveInput d q ih =>
    cases d
    · cases lft₂ with
      | nil =>
        dsimp only [seqLiftStmt₂]; rw [List.map_nil]
        rw [ReadOnlyTM2.stepAux_moveInput_left_nil, ReadOnlyTM2.stepAux_moveInput_left_nil]
        exact ih v₂ [] rgt₂ S₂
      | cons x xs =>
        dsimp only [seqLiftStmt₂]; rw [List.map_cons]
        rw [ReadOnlyTM2.stepAux_moveInput_left_cons, ReadOnlyTM2.stepAux_moveInput_left_cons]
        exact ih v₂ xs (x :: rgt₂) S₂
    · cases rgt₂ with
      | nil =>
        dsimp only [seqLiftStmt₂]; rw [List.map_nil]
        rw [ReadOnlyTM2.stepAux_moveInput_right_nil, ReadOnlyTM2.stepAux_moveInput_right_nil]
        exact ih v₂ lft₂ [] S₂
      | cons x xs =>
        dsimp only [seqLiftStmt₂]; rw [List.map_cons]
        rw [ReadOnlyTM2.stepAux_moveInput_right_cons, ReadOnlyTM2.stepAux_moveInput_right_cons]
        exact ih v₂ (x :: lft₂) xs S₂
  | load a q ih =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_load, ReadOnlyTM2.stepAux_load]
    exact ih _ lft₂ rgt₂ S₂
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_branch, ReadOnlyTM2.stepAux_branch]
    cases c v₂ <;> [exact ih₂ v₂ lft₂ rgt₂ S₂; exact ih₁ v₂ lft₂ rgt₂ S₂]
  | goto l =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_goto, ReadOnlyTM2.stepAux_goto]; rfl
  | halt =>
    dsimp only [seqLiftStmt₂]; rw [ReadOnlyTM2.stepAux_halt, ReadOnlyTM2.stepAux_halt]; rfl

private def seqLiftStmt₁ {αΓ₁ K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ₂ σ₁ σ₂ : Type} (acc₁ : σ₁ → Bool) (shortVal : Bool) :
    ReadOnlyTM2.Stmt αΓ₁ Γ₁ Λ₁ σ₁ →
      ReadOnlyTM2.Stmt αΓ₁ (seqΓ Γ₁ Γ₂) (Λ₁ ⊕ Unit ⊕ Λ₂) (σ₁ × σ₂ × Bool × Bool)
  | .push k f q =>
    .push (.inl k) (fun s ↦ f s.1) (seqLiftStmt₁ acc₁ shortVal q)
  | .peek k f q =>
    .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (seqLiftStmt₁ acc₁ shortVal q)
  | .pop k f q =>
    .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (seqLiftStmt₁ acc₁ shortVal q)
  | .readInput f q =>
    .readInput (fun s o ↦ (f s.1 o, s.2)) (seqLiftStmt₁ acc₁ shortVal q)
  | .atInputStart f q =>
    .atInputStart (fun s b ↦ (f s.1 b, s.2)) (seqLiftStmt₁ acc₁ shortVal q)
  | .moveInput d q => .moveInput d (seqLiftStmt₁ acc₁ shortVal q)
  | .load a q => .load (fun s ↦ (a s.1, s.2)) (seqLiftStmt₁ acc₁ shortVal q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c s.1) (seqLiftStmt₁ acc₁ shortVal q₁) (seqLiftStmt₁ acc₁ shortVal q₂)
  | .goto l => .goto fun s ↦ .inl (l s.1)
  | .halt =>
    .branch (fun s ↦ (acc₁ s.1 == shortVal))
      (.load (fun s ↦ (s.1, s.2.1, true, s.2.2.2)) .halt)
      (.goto fun _ ↦ .inr (.inl ()))

private def seqCfg₁ {αΓ₁ K₁ K₂ : Type} {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type}
    {Λ₁ Λ₂ σ₁ σ₂ : Type} (acc₁ : σ₁ → Bool) (shortVal : Bool) (v₂ : σ₂) (flag₂ : Bool)
    (c₁ : ReadOnlyTM2.Cfg αΓ₁ Γ₁ Λ₁ σ₁) :
    ReadOnlyTM2.Cfg αΓ₁ (seqΓ Γ₁ Γ₂) (Λ₁ ⊕ Unit ⊕ Λ₂) (σ₁ × σ₂ × Bool × Bool) :=
  ⟨match c₁.l with
    | some l => some (.inl l)
    | none => if (acc₁ c₁.var == shortVal) then none else some (.inr (.inl ())),
   (c₁.var, v₂, !c₁.l.isSome && (acc₁ c₁.var == shortVal), flag₂),
   c₁.inLeft, c₁.inRight, seqStk₂ c₁.stk (fun _ ↦ [])⟩

private lemma stepAux_seqLiftStmt₁ {αΓ₁ K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ : Type} (Λ₂ : Type) {σ₁ σ₂ : Type}
    (acc₁ : σ₁ → Bool) (shortVal : Bool) (v₂ : σ₂) (flag₂ : Bool)
    (q : ReadOnlyTM2.Stmt αΓ₁ Γ₁ Λ₁ σ₁) (v₁ : σ₁) (lft rgt : List αΓ₁)
    (S₁ : ∀ k, List (Γ₁ k)) :
    ReadOnlyTM2.stepAux (seqLiftStmt₁ (K₂ := K₂) (Γ₂ := Γ₂) (Λ₂ := Λ₂) acc₁ shortVal q)
        (v₁, v₂, false, flag₂) lft rgt (seqStk₂ S₁ (fun _ ↦ [])) =
      seqCfg₁ acc₁ shortVal v₂ flag₂ (ReadOnlyTM2.stepAux q v₁ lft rgt S₁) := by
  induction q generalizing v₁ lft rgt S₁ with
  | push k f q ih =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_push, ReadOnlyTM2.stepAux_push]
    dsimp only [seqStk₂]; rw [seqStk₂_update_inl]; exact ih v₁ lft rgt _
  | peek k f q ih =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_peek, ReadOnlyTM2.stepAux_peek]
    exact ih _ lft rgt S₁
  | pop k f q ih =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_pop, ReadOnlyTM2.stepAux_pop]
    dsimp only [seqStk₂]; rw [seqStk₂_update_inl]; exact ih _ lft rgt _
  | readInput f q ih =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_readInput, ReadOnlyTM2.stepAux_readInput]
    exact ih _ lft rgt S₁
  | atInputStart f q ih =>
    dsimp only [seqLiftStmt₁]
    rw [ReadOnlyTM2.stepAux_atInputStart, ReadOnlyTM2.stepAux_atInputStart]
    cases lft <;> exact ih _ _ rgt S₁
  | moveInput d q ih =>
    cases d
    · cases lft with
      | nil =>
        dsimp only [seqLiftStmt₁]
        rw [ReadOnlyTM2.stepAux_moveInput_left_nil, ReadOnlyTM2.stepAux_moveInput_left_nil]
        exact ih v₁ [] rgt S₁
      | cons x xs =>
        dsimp only [seqLiftStmt₁]
        rw [ReadOnlyTM2.stepAux_moveInput_left_cons, ReadOnlyTM2.stepAux_moveInput_left_cons]
        exact ih v₁ xs (x :: rgt) S₁
    · cases rgt with
      | nil =>
        dsimp only [seqLiftStmt₁]
        rw [ReadOnlyTM2.stepAux_moveInput_right_nil, ReadOnlyTM2.stepAux_moveInput_right_nil]
        exact ih v₁ lft [] S₁
      | cons x xs =>
        dsimp only [seqLiftStmt₁]
        rw [ReadOnlyTM2.stepAux_moveInput_right_cons, ReadOnlyTM2.stepAux_moveInput_right_cons]
        exact ih v₁ (x :: lft) xs S₁
  | load a q ih =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_load, ReadOnlyTM2.stepAux_load]
    exact ih _ lft rgt S₁
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_branch, ReadOnlyTM2.stepAux_branch]
    cases c v₁ <;> [exact ih₂ v₁ lft rgt S₁; exact ih₁ v₁ lft rgt S₁]
  | goto l =>
    dsimp only [seqLiftStmt₁]; rw [ReadOnlyTM2.stepAux_goto, ReadOnlyTM2.stepAux_goto]
    simp [seqCfg₁]
  | halt =>
    dsimp only [seqLiftStmt₁]
    rw [ReadOnlyTM2.stepAux_branch, ReadOnlyTM2.stepAux_halt]
    cases hbeq : (acc₁ v₁ == shortVal)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ReadOnlyTM2.stepAux_goto]; simp [seqCfg₁, hbeq]
    · simp only [↓reduceIte]
      rw [ReadOnlyTM2.stepAux_load, ReadOnlyTM2.stepAux_halt]
      simp [seqCfg₁, hbeq]

private def seqCombineProg (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) :
    (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) →
      ReadOnlyTM2.Stmt tm₁.αΓ (seqΓ tm₁.Γ tm₂.Γ)
        (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ × Bool × Bool)
  | .inl l => seqLiftStmt₁ tm₁.accept shortVal (tm₁.m l)
  | .inr (.inl ()) =>
    .atInputStart (fun s b ↦ (s.1, s.2.1, false, b))
      (.branch (fun s ↦ s.2.2.2)
        (.load (fun s ↦ (s.1, s.2.1, false, false)) (.goto fun _ ↦ .inr (.inr tm₂.main)))
        (.moveInput .left (.goto fun _ ↦ .inr (.inl ()))))
  | .inr (.inr l) => seqLiftStmt₂ e₁₂ (tm₂.m l)

private abbrev seqCombineTM2 (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) : ReadOnlyFinTM2 where
  αΓ := tm₁.αΓ
  K := tm₁.K ⊕ tm₂.K
  Γ := seqΓ tm₁.Γ tm₂.Γ
  Λ := tm₁.Λ ⊕ Unit ⊕ tm₂.Λ
  main := .inl tm₁.main
  σ := tm₁.σ × tm₂.σ × Bool × Bool
  initialState := (tm₁.initialState, tm₂.initialState, false, false)
  accept := fun s ↦ if s.2.2.1 then shortVal else tm₂.accept s.2.1
  αΓFin := tm₁.αΓFin
  kDecidableEq := inferInstance
  kFin := inferInstance
  ΓFin := fun k ↦ match k with
    | .inl k => tm₁.ΓFin k
    | .inr k => tm₂.ΓFin k
  ΛFin := inferInstance
  σFin := inferInstance
  m := seqCombineProg tm₁ tm₂ e₁₂ shortVal

private lemma workSpace_seqCfg₁ {αΓ₁ K₁ K₂ : Type} [Fintype K₁] [Fintype K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (acc₁ : σ₁ → Bool) (shortVal : Bool) (v₂ : σ₂) (flag₂ : Bool)
    (c₁ : ReadOnlyTM2.Cfg αΓ₁ Γ₁ Λ₁ σ₁) :
    (seqCfg₁ (K₂ := K₂) (Γ₂ := Γ₂) (Λ₂ := Λ₂) acc₁ shortVal v₂ flag₂ c₁).workSpace =
      c₁.workSpace := by
  rw [ReadOnlyTM2.Cfg.workSpace_def, Fintype.sum_sum_type, ReadOnlyTM2.Cfg.workSpace_def]
  change (∑ k : K₁, (c₁.stk k).length) + ∑ _ : K₂, ([] : List _).length =
    ∑ k : K₁, (c₁.stk k).length
  simp

private lemma workSpace_seqCfg₂ {αΓ₁ αΓ₂ K₁ K₂ : Type} [Fintype K₁] [Fintype K₂]
    {Γ₁ : K₁ → Type} {Γ₂ : K₂ → Type} {Λ₁ Λ₂ σ₁ σ₂ : Type}
    (e₁₂ : αΓ₁ ≃ αΓ₂) (v₁ : σ₁) (flags : Bool × Bool)
    (S₁ : ∀ k, List (Γ₁ k)) (c₂ : ReadOnlyTM2.Cfg αΓ₂ Γ₂ Λ₂ σ₂) :
    (seqCfg₂ (Λ₁ := Λ₁) e₁₂ v₁ flags S₁ c₂).workSpace =
      (∑ k : K₁, (S₁ k).length) + c₂.workSpace := by
  rw [ReadOnlyTM2.Cfg.workSpace_def, Fintype.sum_sum_type, ReadOnlyTM2.Cfg.workSpace_def]
  rfl

private lemma seqCombine_trace₁ (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) (t : ℕ)
    (c₀ c' : ReadOnlyTM2.Cfg tm₁.αΓ tm₁.Γ tm₁.Λ tm₁.σ)
    (hc : (flip bind (ReadOnlyTM2.step tm₁.m))^[t] (some c₀) = some c')
    (hl : c₀.l.isSome) :
    (flip bind (ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m))^[t]
      (some (seqCfg₁ tm₁.accept shortVal tm₂.initialState false c₀)) =
      some (seqCfg₁ tm₁.accept shortVal tm₂.initialState false c') := by
  let _ := tm₁.kDecidableEq; let _ := tm₂.kDecidableEq
  induction t generalizing c₀ with
  | zero => obtain rfl := Option.some.inj hc; rfl
  | succ t ih =>
    rcases c₀ with ⟨_ | l₀, v₀, lft₀, rgt₀, S₀⟩
    · rw [iter_bind_some_none _ _ (ReadOnlyTM2.step_none _ _ _ _ _)] at hc; cases hc
    · have hst₁ : ReadOnlyTM2.step tm₁.m ⟨some l₀, v₀, lft₀, rgt₀, S₀⟩ =
          some (ReadOnlyTM2.stepAux (tm₁.m l₀) v₀ lft₀ rgt₀ S₀) :=
        ReadOnlyTM2.step_some _ _ _ _ _ _
      have hstC : ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m
            (seqCfg₁ tm₁.accept shortVal tm₂.initialState false ⟨some l₀, v₀, lft₀, rgt₀, S₀⟩) =
          some (seqCfg₁ tm₁.accept shortVal tm₂.initialState false
            (ReadOnlyTM2.stepAux (tm₁.m l₀) v₀ lft₀ rgt₀ S₀)) := by
        dsimp only [seqCfg₁]
        rw [ReadOnlyTM2.step_some]
        dsimp only [seqCombineTM2, seqCombineProg]
        exact congrArg some (stepAux_seqLiftStmt₁ tm₂.Λ tm₁.accept shortVal tm₂.initialState false
          (tm₁.m l₀) v₀ lft₀ rgt₀ S₀)
      rw [iter_bind_some_step _ _ hst₁] at hc
      rw [iter_bind_some_step _ _ hstC]
      cases t with
      | zero => obtain rfl := Option.some.inj hc; rfl
      | succ t' =>
        rcases hne : (ReadOnlyTM2.stepAux (tm₁.m l₀) v₀ lft₀ rgt₀ S₀).l with _ | lnext
        · have hst_n : ReadOnlyTM2.step tm₁.m
              (ReadOnlyTM2.stepAux (tm₁.m l₀) v₀ lft₀ rgt₀ S₀) = none := by
            cases hres : ReadOnlyTM2.stepAux (tm₁.m l₀) v₀ lft₀ rgt₀ S₀
            rw [hres] at hne; dsimp only at hne; subst hne; rfl
          rw [iter_bind_some_none _ _ hst_n] at hc; cases hc
        · exact ih _ hc (by rw [hne]; rfl)

private lemma seqCombine_rewind (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) (L : List tm₁.αΓ)
    (c₁ : ReadOnlyTM2.Cfg tm₁.αΓ tm₁.Γ tm₁.Λ tm₁.σ) (S₁ : ℕ)
    (hc₁_ws : c₁.workSpace ≤ S₁) (lft rgt : List tm₁.αΓ) (hlft : lft.reverse ++ rgt = L) :
    ∃ k, (flip bind (ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m))^[k]
      (some (⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
        lft, rgt, seqStk₂ c₁.stk (fun _ ↦ [])⟩ :
          ReadOnlyTM2.Cfg tm₁.αΓ (seqΓ tm₁.Γ tm₂.Γ)
            (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ × Bool × Bool))) =
      some (seqCfg₂ e₁₂ c₁.var (false, false) c₁.stk (tm₂.initList (L.map e₁₂))) ∧
      ∀ j ≤ k, ∀ c',
        (flip bind (ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m))^[j]
          (some (⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
            lft, rgt, seqStk₂ c₁.stk (fun _ ↦ [])⟩ :
              ReadOnlyTM2.Cfg tm₁.αΓ (seqΓ tm₁.Γ tm₂.Γ)
                (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ × Bool × Bool))) = some c' →
        c'.workSpace ≤ S₁ := by
  let _ := tm₁.kFin; let _ := tm₂.kFin
  let tmC := seqCombineTM2 tm₁ tm₂ e₁₂ shortVal
  have hws₀ : ∀ (lft' rgt' : List tm₁.αΓ),
      (⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
        lft', rgt', seqStk₂ c₁.stk (fun _ ↦ [])⟩ :
          ReadOnlyTM2.Cfg tm₁.αΓ (seqΓ tm₁.Γ tm₂.Γ)
            (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ × Bool × Bool)).workSpace ≤ S₁ := by
    intro lft' rgt'
    rw [ReadOnlyTM2.Cfg.workSpace_def]
    dsimp only [seqCombineTM2]
    rw [Fintype.sum_sum_type]
    simp only [seqStk₂, List.length_nil, Finset.sum_const_zero, Nat.add_zero]
    simpa [ReadOnlyTM2.Cfg.workSpace_def] using hc₁_ws
  induction lft generalizing rgt with
  | nil =>
    have hrgt_eq : rgt = L := by simpa using hlft
    subst rgt
    have hst : ReadOnlyTM2.step tmC.m
        ⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
          [], L, seqStk₂ c₁.stk (fun _ ↦ [])⟩ =
        some (seqCfg₂ e₁₂ c₁.var (false, false) c₁.stk (tm₂.initList (L.map e₁₂))) := by
      rw [ReadOnlyTM2.step_some, ReadOnlyFinTM2.initList_def]
      dsimp only [tmC, seqCombineTM2, seqCombineProg]
      rw [ReadOnlyTM2.stepAux_atInputStart]
      simp only [List.isEmpty_nil]
      rw [ReadOnlyTM2.stepAux_branch]
      simp only [↓reduceIte]
      rw [ReadOnlyTM2.stepAux_load, ReadOnlyTM2.stepAux_goto]
      refine congrArg some (ReadOnlyTM2.Cfg.ext rfl rfl rfl ?_ fun k ↦ ?_)
      · simp [seqCfg₂, List.map_map]
      · cases k <;> rfl
    refine ⟨1, by rw [Function.iterate_one]; exact hst, fun j hj c' hc' ↦ ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc'; exact hws₀ [] L
    · rw [iter_bind_some_step _ 0 hst, Function.iterate_zero_apply] at hc'
      obtain rfl := Option.some.inj hc'
      rw [workSpace_seqCfg₂, ReadOnlyTM2.Cfg.workSpace_def]
      simp only [ReadOnlyFinTM2.initList_stk, List.length_nil, Finset.sum_const_zero, Nat.add_zero]
      simpa [ReadOnlyTM2.Cfg.workSpace_def] using hc₁_ws
  | cons x xs ih =>
    have hrgt' : xs.reverse ++ (x :: rgt) = L := by simpa using hlft
    have hst : ReadOnlyTM2.step tmC.m
        ⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
          x :: xs, rgt, seqStk₂ c₁.stk (fun _ ↦ [])⟩ =
        some ⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
          xs, x :: rgt, seqStk₂ c₁.stk (fun _ ↦ [])⟩ := by
      rw [ReadOnlyTM2.step_some]
      dsimp only [tmC, seqCombineTM2, seqCombineProg]
      rw [ReadOnlyTM2.stepAux_atInputStart]
      simp only [List.isEmpty_cons]
      rw [ReadOnlyTM2.stepAux_branch]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ReadOnlyTM2.stepAux_moveInput_left_cons, ReadOnlyTM2.stepAux_goto]
    rcases ih (x :: rgt) hrgt' with ⟨k, hev_k, hsp_k⟩
    refine ⟨k + 1, ?_, fun j hj c' hc' ↦ ?_⟩
    · rw [iter_bind_some_step _ _ hst]; exact hev_k
    · cases j with
      | zero => obtain rfl := Option.some.inj hc'; exact hws₀ (x :: xs) rgt
      | succ j =>
        rw [iter_bind_some_step _ _ hst] at hc'
        exact hsp_k j (Nat.le_of_succ_le_succ hj) c' hc'

private lemma seqCombine_trace₂ (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) (v₁ : tm₁.σ) (S₁ : ∀ k, List (tm₁.Γ k)) (t : ℕ)
    (c₀ c' : ReadOnlyTM2.Cfg tm₂.αΓ tm₂.Γ tm₂.Λ tm₂.σ)
    (hc : (flip bind (ReadOnlyTM2.step tm₂.m))^[t] (some c₀) = some c') :
    (flip bind (ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m))^[t]
      (some (seqCfg₂ e₁₂ v₁ (false, false) S₁ c₀)) =
      some (seqCfg₂ e₁₂ v₁ (false, false) S₁ c') := by
  let _ := tm₁.kDecidableEq; let _ := tm₂.kDecidableEq
  induction t generalizing c₀ with
  | zero => obtain rfl := Option.some.inj hc; rfl
  | succ t ih =>
    rcases c₀ with ⟨_ | l₀, v₀, lft₀, rgt₀, S₀⟩
    · rw [iter_bind_some_none _ _ (ReadOnlyTM2.step_none _ _ _ _ _)] at hc; cases hc
    · have hst₂ : ReadOnlyTM2.step tm₂.m ⟨some l₀, v₀, lft₀, rgt₀, S₀⟩ =
          some (ReadOnlyTM2.stepAux (tm₂.m l₀) v₀ lft₀ rgt₀ S₀) :=
        ReadOnlyTM2.step_some _ _ _ _ _ _
      have hstC : ReadOnlyTM2.step (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal).m
            (seqCfg₂ e₁₂ v₁ (false, false) S₁ ⟨some l₀, v₀, lft₀, rgt₀, S₀⟩) =
          some (seqCfg₂ e₁₂ v₁ (false, false) S₁
            (ReadOnlyTM2.stepAux (tm₂.m l₀) v₀ lft₀ rgt₀ S₀)) := by
        dsimp only [seqCfg₂, Option.map_some]
        rw [ReadOnlyTM2.step_some]
        dsimp only [seqCombineTM2, seqCombineProg]
        exact congrArg some (stepAux_seqLiftStmt₂ tm₁.Λ e₁₂ v₁ (false, false) S₁
          (tm₂.m l₀) v₀ lft₀ rgt₀ S₀)
      rw [iter_bind_some_step _ _ hst₂] at hc
      rw [iter_bind_some_step _ _ hstC]
      exact ih _ hc

private lemma seqCombine_outputs (tm₁ tm₂ : ReadOnlyFinTM2) (e₁₂ : tm₁.αΓ ≃ tm₂.αΓ)
    (shortVal : Bool) (L : List tm₁.αΓ) (b₁ b₂ : Bool) (S₁ S₂ : ℕ)
    (h₁ : ReadOnlyTM2OutputsInSpace tm₁ L b₁ S₁)
    (h₂ : ReadOnlyTM2OutputsInSpace tm₂ (L.map e₁₂) b₂ S₂) :
    ReadOnlyTM2OutputsInSpace (seqCombineTM2 tm₁ tm₂ e₁₂ shortVal) L
      (if b₁ == shortVal then shortVal else b₂) (S₁ + S₂) := by
  let _ := tm₁.kFin; let _ := tm₂.kFin
  let tmC := seqCombineTM2 tm₁ tm₂ e₁₂ shortVal
  rw [readOnlyTM2OutputsInSpace_def] at h₁ h₂
  change ReadOnlyTM2OutputsInSpace tmC L (if b₁ == shortVal then shortVal else b₂) (S₁ + S₂)
  rw [readOnlyTM2OutputsInSpace_def]
  rcases h₁ with ⟨t₁, c₁, hev₁, hl₁, hacc₁, hsp₁⟩
  rcases h₂ with ⟨t₂, c₂, hev₂, hl₂, hacc₂, hsp₂⟩
  -- Step 1: simulate phase 1 (`tm₁`) inside `tmC` and bound workspace during phase 1.
  have hinit₁ : seqCfg₁ tm₁.accept shortVal tm₂.initialState false (tm₁.initList L) =
      tmC.initList L := by
    refine ReadOnlyTM2.Cfg.ext ?_ ?_ ?_ ?_ fun k ↦ ?_
    · simp [seqCfg₁, tmC, seqCombineTM2, ReadOnlyFinTM2.initList_l]
    · simp [seqCfg₁, tmC, seqCombineTM2, ReadOnlyFinTM2.initList_var, ReadOnlyFinTM2.initList_l]
    · simp [seqCfg₁, ReadOnlyFinTM2.initList_inLeft]
    · simp [seqCfg₁, ReadOnlyFinTM2.initList_inRight]
    · dsimp only [seqCfg₁, seqStk₂]; cases k <;> simp [ReadOnlyFinTM2.initList_stk]
  have hp₁ : (flip bind (ReadOnlyTM2.step tmC.m))^[t₁] (some (tmC.initList L)) =
      some (seqCfg₁ tm₁.accept shortVal tm₂.initialState false c₁) := by
    rw [← hinit₁]
    exact seqCombine_trace₁ tm₁ tm₂ e₁₂ shortVal t₁ (tm₁.initList L) c₁ hev₁ rfl
  have hp₁_sp : ∀ j ≤ t₁, ∀ c',
      (flip bind (ReadOnlyTM2.step tmC.m))^[j] (some (tmC.initList L)) = some c' →
      c'.workSpace ≤ S₁ := by
    intro j hj c' hc'
    rcases iter_bind_some_of_add (ReadOnlyTM2.step tm₁.m)
        (show (flip bind (ReadOnlyTM2.step tm₁.m))^[t₁ - j + j] (some (tm₁.initList L)) =
          some c₁ by rw [show t₁ - j + j = t₁ by omega]; exact hev₁) with ⟨cj, hcj, _⟩
    have hj_eq : (flip bind (ReadOnlyTM2.step tmC.m))^[j] (some (tmC.initList L)) =
        some (seqCfg₁ tm₁.accept shortVal tm₂.initialState false cj) := by
      rw [← hinit₁]
      exact seqCombine_trace₁ tm₁ tm₂ e₁₂ shortVal j (tm₁.initList L) cj hcj rfl
    rw [hj_eq] at hc'; obtain rfl := Option.some.inj hc'
    rw [workSpace_seqCfg₁]
    exact hsp₁ j hj cj hcj
  -- Step 2: branch on whether `b₁ == shortVal` short-circuits; otherwise rewind and run `tm₂`.
  by_cases hshort : (b₁ == shortVal) = true
  · have hbeq : (tm₁.accept c₁.var == shortVal) = true := hacc₁ ▸ hshort
    refine ⟨t₁, seqCfg₁ tm₁.accept shortVal tm₂.initialState false c₁, hp₁, ?_, ?_, ?_⟩
    · simp [seqCfg₁, hl₁, hbeq]
    · simp [tmC, seqCombineTM2, seqCfg₁, hl₁, hbeq, hshort]
    · intro j hj c' hc'; exact (hp₁_sp j hj c' hc').trans (Nat.le_add_right S₁ S₂)
  · have hbeq : (tm₁.accept c₁.var == shortVal) = false :=
      Bool.eq_false_iff.mpr fun h ↦ hshort (hacc₁ ▸ h)
    have hif : (if b₁ == shortVal then shortVal else b₂) = b₂ := by simp [hshort]
    rw [hif]
    have hc₁_ws : c₁.workSpace ≤ S₁ := hsp₁ t₁ le_rfl c₁ hev₁
    have htape₁ : c₁.inLeft.reverse ++ c₁.inRight = L := ro_tape_inv_of_step hev₁
    rcases seqCombine_rewind tm₁ tm₂ e₁₂ shortVal L c₁ S₁ hc₁_ws c₁.inLeft c₁.inRight htape₁ with
      ⟨k_rew, hev_rew, hsp_rew⟩
    -- Step 3: stitch phase 1, input rewind, and phase 2 (`tm₂`) and bound combined workspace.
    have hc₁_eq : seqCfg₁ (K₂ := tm₂.K) (Γ₂ := tm₂.Γ) (Λ₂ := tm₂.Λ)
          tm₁.accept shortVal tm₂.initialState false c₁ =
        (⟨some (.inr (.inl ())), (c₁.var, tm₂.initialState, false, false),
          c₁.inLeft, c₁.inRight, seqStk₂ c₁.stk (fun _ ↦ [])⟩ :
            ReadOnlyTM2.Cfg tm₁.αΓ (seqΓ tm₁.Γ tm₂.Γ)
              (tm₁.Λ ⊕ Unit ⊕ tm₂.Λ) (tm₁.σ × tm₂.σ × Bool × Bool)) := by
      simp [seqCfg₁, hl₁, hbeq]
    refine ⟨t₂ + (k_rew + t₁), seqCfg₂ e₁₂ c₁.var (false, false) c₁.stk c₂, ?_,
      by simp [seqCfg₂, hl₂], by simp [tmC, seqCombineTM2, seqCfg₂, hacc₂], fun j hj c' hc' ↦ ?_⟩
    · rw [Function.iterate_add_apply, Function.iterate_add_apply, hp₁, hc₁_eq, hev_rew]
      exact seqCombine_trace₂ tm₁ tm₂ e₁₂ shortVal c₁.var c₁.stk t₂
        (tm₂.initList (L.map e₁₂)) c₂ hev₂
    · by_cases hj1 : j ≤ t₁
      · exact (hp₁_sp j hj1 c' hc').trans (Nat.le_add_right S₁ S₂)
      · rw [show j = (j - t₁) + t₁ by omega, Function.iterate_add_apply, hp₁, hc₁_eq] at hc'
        by_cases hj2 : j - t₁ ≤ k_rew
        · exact (hsp_rew (j - t₁) hj2 c' hc').trans (Nat.le_add_right S₁ S₂)
        · rw [show j - t₁ = (j - t₁ - k_rew) + k_rew by omega,
            Function.iterate_add_apply, hev_rew] at hc'
          have hj3 : j - t₁ - k_rew ≤ t₂ := by omega
          rcases iter_bind_some_of_add (ReadOnlyTM2.step tm₂.m)
              (show (flip bind (ReadOnlyTM2.step tm₂.m))^[
                  (t₂ - (j - t₁ - k_rew)) + (j - t₁ - k_rew)]
                  (some (tm₂.initList (L.map e₁₂))) = some c₂ by
                rw [show t₂ - (j - t₁ - k_rew) + (j - t₁ - k_rew) = t₂ by omega]
                exact hev₂) with ⟨cj, hcj, _⟩
          rw [seqCombine_trace₂ tm₁ tm₂ e₁₂ shortVal c₁.var c₁.stk
            (j - t₁ - k_rew) (tm₂.initList (L.map e₁₂)) cj hcj] at hc'
          obtain rfl := Option.some.inj hc'
          rw [workSpace_seqCfg₂]
          have hc₁w : ∑ k : tm₁.K, (c₁.stk k).length ≤ S₁ := by
            rw [← ReadOnlyTM2.Cfg.workSpace_def]; exact hc₁_ws
          have hcj_w := hsp₂ (j - t₁ - k_rew) hj3 cj hcj
          omega

private lemma inL_seqCombine {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ L : Set α}
    (shortVal : Bool) (op : Bool → Bool → Bool)
    (hop : ∀ b₁ b₂, (if b₁ == shortVal then shortVal else b₂) = op b₁ b₂)
    (hmem : ∀ d₁ d₂ : α → Bool, (∀ x, x ∈ L₁ ↔ d₁ x = true) →
      (∀ x, x ∈ L₂ ↔ d₂ x = true) → ∀ x, x ∈ L ↔ op (d₁ x) (d₂ x) = true)
    (h₁ : InL ea L₁) (h₂ : InL ea L₂) :
    InL ea L := by
  rcases h₁ with ⟨C₁, d₁, tm₁, e₁, hd₁, hS₁⟩
  rcases h₂ with ⟨C₂, d₂, tm₂, e₂, hd₂, hS₂⟩
  refine ⟨C₁ + C₂, fun x ↦ op (d₁ x) (d₂ x), seqCombineTM2 tm₁ tm₂ (e₁.trans e₂.symm) shortVal, e₁,
    hmem d₁ d₂ hd₁ hd₂, fun x ↦ ?_⟩
  have h1 := hS₁ x
  have h2 : ReadOnlyTM2OutputsInSpace tm₂ (((ea x).map e₁.invFun).map (e₁.trans e₂.symm))
      (d₂ x) (C₂ * Nat.log 2 ((ea x).length + 2)) := by
    simpa [List.map_map, Function.comp_def] using hS₂ x
  have hcomb := seqCombine_outputs tm₁ tm₂ (e₁.trans e₂.symm) shortVal ((ea x).map e₁.invFun)
    (d₁ x) (d₂ x) (C₁ * Nat.log 2 ((ea x).length + 2)) (C₂ * Nat.log 2 ((ea x).length + 2)) h1 h2
  rw [hop, ← Nat.add_mul] at hcomb
  exact hcomb

/-- Closure of `InL` under binary union. -/
theorem InL.union {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InL ea L₁) (h₂ : InL ea L₂) : InL ea (L₁ ∪ L₂) :=
  inL_seqCombine true (· || ·) (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun d₁ d₂ hd₁ hd₂ x ↦ by simp [Set.mem_union, hd₁ x, hd₂ x]) h₁ h₂

/-- Closure of `InL` under binary intersection. -/
theorem InL.inter {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : InL ea L₁) (h₂ : InL ea L₂) : InL ea (L₁ ∩ L₂) :=
  inL_seqCombine false (· && ·) (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun d₁ d₂ hd₁ hd₂ x ↦ by simp [Set.mem_inter_iff, hd₁ x, hd₂ x]) h₁ h₂

private lemma encodePosNum_eq_bits (m : PosNum) : encodePosNum m = (m : ℕ).bits := by
  induction m with
  | one => rfl
  | bit0 m ih =>
    simp only [encodePosNum, ih, PosNum.cast_bit0, ← two_mul]
    exact (Nat.bit0_bits (m : ℕ) (Nat.ne_of_gt (PosNum.cast_pos m))).symm
  | bit1 m ih =>
    simp only [encodePosNum, ih, PosNum.cast_bit1, ← two_mul]
    exact (Nat.bit1_bits (m : ℕ)).symm

private lemma encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  cases n with
  | zero => rfl
  | succ n =>
    change encodeNum (Nat.succ n : Num) = (n + 1).bits
    cases h : (Nat.succ n : Num) with
    | zero => have := congrArg (fun x : Num ↦ (x : ℕ)) h; simp at this
    | pos m =>
      have hm : (m : ℕ) = n + 1 := by simpa using (congrArg (fun x : Num ↦ (x : ℕ)) h).symm
      simpa [encodeNum, hm] using encodePosNum_eq_bits m

private abbrev evenReadOnlyTM2 : ReadOnlyFinTM2 where
  αΓ := Bool
  K := Empty
  Γ := Empty.elim
  ΓFin := fun k ↦ k.elim
  Λ := Unit
  main := ()
  σ := Bool
  initialState := true
  accept := id
  m := fun _ ↦ .readInput (fun _ o ↦ match o with | some true => false | _ => true) .halt

/-- Parity `{n : ℕ | Even n}` belongs to `InL encodingNatBool.encode` (in `O(1)` workspace). -/
theorem inL_even_encodeNat : InL encodingNatBool.encode {n : ℕ | Even n} := by
  refine ⟨0, fun n ↦ decide (Even n), evenReadOnlyTM2, Equiv.refl Bool, fun _ ↦ by simp,
    fun n ↦ ?_⟩
  rw [readOnlyTM2OutputsInSpace_def]
  have henc : List.map (Equiv.refl Bool).invFun (encodingNatBool.encode n) = encodeNat n := by
    simp [encodingNatBool]
  have hhead : (encodeNat n).head? = if n = 0 then none else some (decide (n % 2 = 1)) := by
    rw [encodeNat_eq_bits]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : k ≠ 0 := by omega
        simp [hn, Nat.bit0_bits k hk]
      · simp
  have hacc : (match (encodeNat n).head? with | some true => false | _ => true) =
      decide (Even n) := by
    rw [hhead]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩ <;> simp [hn]
  have hst : ReadOnlyTM2.step evenReadOnlyTM2.m (evenReadOnlyTM2.initList (encodeNat n)) =
      some ⟨none, decide (Even n), [], encodeNat n, fun k ↦ Empty.elim k⟩ := by
    rw [ReadOnlyFinTM2.initList_def, ReadOnlyTM2.step_some]
    dsimp only [evenReadOnlyTM2]
    rw [ReadOnlyTM2.stepAux_readInput, ReadOnlyTM2.stepAux_halt]
    exact congrArg some (ReadOnlyTM2.Cfg.ext rfl hacc rfl rfl fun k ↦ Empty.elim k)
  refine ⟨1, ⟨none, decide (Even n), [], encodeNat n, fun k ↦ Empty.elim k⟩, ?_, rfl, rfl,
    fun j hj c' hc' ↦ ?_⟩
  · rw [henc, Function.iterate_one]; exact hst
  · rw [henc] at hc'
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · obtain rfl := Option.some.inj hc'
      rw [ReadOnlyTM2.Cfg.workSpace_def]
      simp [ReadOnlyFinTM2.initList_stk]
    · rw [iter_bind_some_step _ 0 hst, Function.iterate_zero_apply] at hc'
      obtain rfl := Option.some.inj hc'
      simp [ReadOnlyTM2.Cfg.workSpace_def]

/-- The diagonal halting set `{e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom}`
lies outside `InL encodingNatBool.encode`. -/
theorem not_inL_diagonalHalting_encodeNat :
    ¬ InL encodingNatBool.encode
      {e : ℕ | ((Denumerable.ofNat Nat.Partrec.Code e).eval e).Dom} :=
  fun h ↦ not_inP_diagonalHalting_encodeNat h.inP

/-- Non-vacuity witness for `InL encodingNatBool.encode`: both positive (`{n | Even n}`) and
negative (diagonal halting) subsets of `ℕ` exist. -/
theorem exists_inL_and_not_inL :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InL encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ InL encodingNatBool.encode K :=
  ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦ by
      have h1 : (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) := h ▸ Set.mem_univ 1
      exact Nat.not_even_one h1,
    inL_even_encodeNat⟩,
   _, not_inL_diagonalHalting_encodeNat⟩

end PaperLib.Computability

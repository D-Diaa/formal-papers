module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Reduction
public import PaperLib.Logic.SecondOrder.SNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime

/-!
# Disjoint Unions, Connected Normal Form, and Dichotomy Reduction for GMSNP

This module establishes the structural properties of Guarded Monotone SNP (`GMSNP`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* Connected `GMSNP` sentences with positive-arity relations are closed under disjoint unions.
* Every `GMSNP` sentence with positive-arity relations decomposes into a finite disjunction of
  connected `GMSNP` sentences.
* Bodirsky's disjoint-union characterization: `SAT(Φ)` is closed under disjoint unions iff `Φ` is
  logically equivalent on finite structures to a connected `GMSNP` sentence.
* Bodirsky–Knäuer–Starke dichotomy reduction: the `P` vs `NP`-complete dichotomy holds for all
  `GMSNP` sentences iff it holds for all connected `GMSNP` sentences.

## Main results

* `PaperLib.Logic.SNP.Sentence.realize_disjointUnion`: disjoint-union closure of connected `GMSNP`.
* `PaperLib.Logic.SNP.Sentence.exists_connected_disj_of_gmsnp`: connected disjunctive decomposition.
* `PaperLib.Logic.SNP.Sentence.disjointUnionClosed_iff_exists_connected`: Bodirsky's disjoint-union
  characterization for `GMSNP`.
* `PaperLib.Logic.SNP.Sentence.gmsnp_dichotomy_iff_connected`: the `GMSNP` `P` vs `NP`-complete
  dichotomy reduces to connected `GMSNP` sentences.

## References

* M. Bodirsky, S. Knäuer, and F. Starke, *ASNP: A Tame Fragment of Existential Second-Order
  Logic*, CiE 2020, LNCS 12098, 149–162, Springer, 2020.
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Cambridge University Press, 2021, ISBN 9781107337534.
-/

public section

universe u v w w'

namespace PaperLib.Logic.SNP.Sentence

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Cslib.Logic Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {L : Language.{u, v}}

/-- Connected `GMSNP` sentences with positive-arity relations are closed under disjoint unions. -/
theorem realize_disjointUnion {Φ : Sentence L} (hL : IsPositiveRelational L)
    (hG : Φ.IsGMSNP) (hpos : Φ.HasPositiveArity) (hconn : Φ.IsConnected)
    {A : Type w} {B : Type w'} [L.Structure A] [L.Structure B]
    (hA : Φ.Realize A) (hB : Φ.Realize B) :
    @Sentence.Realize L Φ (A ⊕ B) (@disjointUnionStructure L hL.1 _ _ _ _) := by
  classical
  let _ : L.IsRelational := hL.1
  let _ : L.Structure (A ⊕ B) := disjointUnionStructure
  obtain ⟨RA, hRA⟩ := hA
  obtain ⟨RB, hRB⟩ := hB
  let R : ∀ i, Set (Fin (Φ.arity i) → A ⊕ B) := fun i =>
    {x | (∃ y : Fin (Φ.arity i) → A, x = Sum.inl ∘ y ∧ y ∈ RA i) ∨
         (∃ z : Fin (Φ.arity i) → B, x = Sum.inr ∘ z ∧ z ∈ RB i)}
  refine ⟨R, fun C hC v hv => ?_⟩
  let P : Fin C.width → Prop := fun j => ∃ a : A, v j = Sum.inl a
  have hP_tau : ∀ t ∈ C.tauLits, (∀ i, P (t.atom.args i)) ∨ (∀ i, ¬ P (t.atom.args i)) := by
    intro t ht
    have htp := hG.1 C hC t ht
    have htv := hv.1 t ht
    rw [TauLiteral.holds_iff_of_pos htp] at htv
    rcases htv with ⟨y, hy, _⟩ | ⟨z, hz, _⟩
    · exact .inl fun i => ⟨y i, congrFun hy i⟩
    · refine .inr fun i ⟨a, ha⟩ => ?_
      have := congrFun hz i
      simp only [Function.comp_apply] at this
      rw [ha] at this
      exact Sum.inl_ne_inr this
  have hP_sig : ∀ s ∈ C.sigmaLits, (∀ i, P (s.atom.args i)) ∨ (∀ i, ¬ P (s.atom.args i)) := by
    intro s hs
    cases hsp : s.positive
    · rcases hG.2.2 C hC s hs hsp with ⟨t, ht, _, hcov⟩ | ⟨s', hs', hpos', hcov⟩
      · rcases hP_tau t ht with hAll | hNone
        · exact .inl fun k => let ⟨j, hj⟩ := hcov k; hj ▸ hAll j
        · exact .inr fun k => let ⟨j, hj⟩ := hcov k; hj ▸ hNone j
      · have hsv := hv.2.1 s' hs'
        rw [SigmaLiteral.holds_iff_of_pos hpos'] at hsv
        dsimp only [R, Set.mem_ofPred_eq] at hsv
        rcases hsv with ⟨y, hy, _⟩ | ⟨z, hz, _⟩
        · exact .inl fun k => let ⟨j, hj⟩ := hcov k; ⟨y j, hj ▸ congrFun hy j⟩
        · refine .inr fun k ⟨a, ha⟩ => ?_
          obtain ⟨j, hj⟩ := hcov k
          have := congrFun hz j
          simp only [Function.comp_apply] at this
          rw [hj, ha] at this
          exact Sum.inl_ne_inr this
    · have hsv := hv.2.1 s hs
      rw [SigmaLiteral.holds_iff_of_pos hsp] at hsv
      dsimp only [R, Set.mem_ofPred_eq] at hsv
      rcases hsv with ⟨y, hy, _⟩ | ⟨z, hz, _⟩
      · exact .inl fun i => ⟨y i, congrFun hy i⟩
      · refine .inr fun i ⟨a, ha⟩ => ?_
        have := congrFun hz i
        simp only [Function.comp_apply] at this
        rw [ha] at this
        exact Sum.inl_ne_inr this
  have hP_ineq : ∀ p ∈ C.ineqs, (P p.1 ∧ P p.2) ∨ (¬ P p.1 ∧ ¬ P p.2) := fun p hp => by
    simp [hG.2.1 C hC] at hp
  rcases hconn C hC P hP_tau hP_sig hP_ineq with ⟨hAllT, hAllS, _⟩ | ⟨hNoT, hNoS, _⟩
  · by_cases hA_ne : Nonempty A
    · obtain ⟨a₀⟩ := hA_ne
      let vA : Fin C.width → A := fun j => if h : P j then Classical.choose h else a₀
      have hvA_eq : ∀ j, P j → Sum.inl (vA j) = v j := fun j hj => by
        dsimp only [vA]
        rw [dite_eq_left_of_eq_true (eq_true hj)]
        exact (Classical.choose_spec hj).symm
      refine hRA C hC vA ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hG.2.1 C hC] at hp⟩
      · have htp := hG.1 C hC t ht
        have htv := hv.1 t ht
        rw [TauLiteral.holds_iff_of_pos htp] at htv ⊢
        rcases htv with ⟨y, hy, hry⟩ | ⟨z, hz, _⟩
        · have hy_eq : vA ∘ t.atom.args = y := funext fun i =>
            Sum.inl_injective ((hvA_eq _ (hAllT t ht i)).trans (congrFun hy i))
          rwa [hy_eq]
        · exfalso
          have hne : 0 < t.atom.arity := by
            rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
            · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
            · exact hpos_ar
          obtain ⟨a, ha⟩ := hAllT t ht ⟨0, hne⟩
          have := congrFun hz ⟨0, hne⟩; simp only [Function.comp_apply] at this
          rw [ha] at this; exact Sum.inl_ne_inr this
      · have hsv := hv.2.1 s hs
        have hcomp : Sum.inl ∘ (vA ∘ s.atom.args) = v ∘ s.atom.args :=
          funext fun i => hvA_eq _ (hAllS s hs i)
        cases hsp : s.positive
        · rw [SigmaLiteral.holds_iff_of_neg hsp] at hsv ⊢
          dsimp only [R, Set.mem_ofPred_eq] at hsv ⊢
          exact fun hmem => hsv (.inl ⟨vA ∘ s.atom.args, hcomp.symm, hmem⟩)
        · rw [SigmaLiteral.holds_iff_of_pos hsp] at hsv ⊢
          dsimp only [R, Set.mem_ofPred_eq] at hsv ⊢
          rcases hsv with ⟨y, hy, hry⟩ | ⟨z, hz, _⟩
          · have hy_eq : vA ∘ s.atom.args = y := funext fun i =>
              Sum.inl_injective ((hvA_eq _ (hAllS s hs i)).trans (congrFun hy i))
            rwa [hy_eq]
          · exfalso
            obtain ⟨a, ha⟩ := hAllS s hs ⟨0, hpos s.atom.rel⟩
            have := congrFun hz ⟨0, hpos s.atom.rel⟩; simp only [Function.comp_apply] at this
            rw [ha] at this; exact Sum.inl_ne_inr this
    · have hB_ne : Nonempty B := by
        rcases isEmpty_or_nonempty B with hB_emp | hB_ne
        · exfalso
          by_cases hw : 0 < C.width
          · exact (v ⟨0, hw⟩).elim (fun a => hA_ne ⟨a⟩) (fun b => hB_emp.false b)
          · have hC_tau : C.tauLits = [] := by
              cases h : C.tauLits with
              | nil => rfl
              | cons t _ =>
                exfalso
                have hne : 0 < t.atom.arity := by
                  rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
                  · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
                  · exact hpos_ar
                exact absurd (t.atom.args ⟨0, hne⟩).2 (by omega)
            have hC_sig : C.sigmaLits = [] := by
              cases h : C.sigmaLits with
              | nil => rfl
              | cons s _ => exact absurd (s.atom.args ⟨0, hpos s.atom.rel⟩).2 (by omega)
            exact hRA C hC (fun i => absurd i.2 (by omega)) ⟨by simp [hC_tau], by simp [hC_sig],
              by simp [hG.2.1 C hC]⟩
        · exact hB_ne
      let vB : Fin C.width → B := fun j => (v j).elim (fun a => (hA_ne ⟨a⟩).elim) id
      refine hRB C hC vB ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hG.2.1 C hC] at hp⟩
      · exfalso
        have hne : 0 < t.atom.arity := by
          rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
          · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
          · exact hpos_ar
        obtain ⟨a, _⟩ := hAllT t ht ⟨0, hne⟩; exact hA_ne ⟨a⟩
      · exfalso; obtain ⟨a, _⟩ := hAllS s hs ⟨0, hpos s.atom.rel⟩; exact hA_ne ⟨a⟩
  · by_cases hB_ne : Nonempty B
    · obtain ⟨b₀⟩ := hB_ne
      let vB : Fin C.width → B := fun j => match v j with | .inr b => b | .inl _ => b₀
      have hvB_eq : ∀ j, ¬ P j → Sum.inr (vB j) = v j := fun j hj => by
        cases hvj : v j with
        | inl a => exact (hj ⟨a, hvj⟩).elim
        | inr b => simp [vB, hvj]
      refine hRB C hC vB ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hG.2.1 C hC] at hp⟩
      · have htp := hG.1 C hC t ht
        have htv := hv.1 t ht
        rw [TauLiteral.holds_iff_of_pos htp] at htv ⊢
        rcases htv with ⟨y, hy, _⟩ | ⟨z, hz, hrz⟩
        · exfalso
          have hne : 0 < t.atom.arity := by
            rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
            · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
            · exact hpos_ar
          exact hNoT t ht ⟨0, hne⟩ ⟨y ⟨0, hne⟩, congrFun hy ⟨0, hne⟩⟩
        · have hz_eq : vB ∘ t.atom.args = z := funext fun i =>
            Sum.inr_injective ((hvB_eq _ (hNoT t ht i)).trans (congrFun hz i))
          rwa [hz_eq]
      · have hsv := hv.2.1 s hs
        have hcomp : Sum.inr ∘ (vB ∘ s.atom.args) = v ∘ s.atom.args :=
          funext fun i => hvB_eq _ (hNoS s hs i)
        cases hsp : s.positive
        · rw [SigmaLiteral.holds_iff_of_neg hsp] at hsv ⊢
          dsimp only [R, Set.mem_ofPred_eq] at hsv ⊢
          exact fun hmem => hsv (.inr ⟨vB ∘ s.atom.args, hcomp.symm, hmem⟩)
        · rw [SigmaLiteral.holds_iff_of_pos hsp] at hsv ⊢
          dsimp only [R, Set.mem_ofPred_eq] at hsv ⊢
          rcases hsv with ⟨y, hy, _⟩ | ⟨z, hz, hrz⟩
          · exfalso
            exact hNoS s hs ⟨0, hpos s.atom.rel⟩ ⟨y ⟨0, hpos s.atom.rel⟩,
              congrFun hy ⟨0, hpos s.atom.rel⟩⟩
          · have hz_eq : vB ∘ s.atom.args = z := funext fun i =>
              Sum.inr_injective ((hvB_eq _ (hNoS s hs i)).trans (congrFun hz i))
            rwa [hz_eq]
    · have hA_ne : Nonempty A := by
        rcases isEmpty_or_nonempty A with hA_emp | hA_ne
        · exfalso
          by_cases hw : 0 < C.width
          · exact (v ⟨0, hw⟩).elim (fun a => hA_emp.false a) (fun b => hB_ne ⟨b⟩)
          · have hC_tau : C.tauLits = [] := by
              cases h : C.tauLits with
              | nil => rfl
              | cons t _ =>
                exfalso
                have hne : 0 < t.atom.arity := by
                  rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
                  · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
                  · exact hpos_ar
                exact absurd (t.atom.args ⟨0, hne⟩).2 (by omega)
            have hC_sig : C.sigmaLits = [] := by
              cases h : C.sigmaLits with
              | nil => rfl
              | cons s _ => exact absurd (s.atom.args ⟨0, hpos s.atom.rel⟩).2 (by omega)
            exact hRB C hC (fun i => absurd i.2 (by omega)) ⟨by simp [hC_tau], by simp [hC_sig],
              by simp [hG.2.1 C hC]⟩
        · exact hA_ne
      let vA : Fin C.width → A := fun j => (v j).elim id (fun b => (hB_ne ⟨b⟩).elim)
      refine hRA C hC vA ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hG.2.1 C hC] at hp⟩
      · exfalso
        have hne : 0 < t.atom.arity := by
          rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
          · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
          · exact hpos_ar
        cases hvj : v (t.atom.args ⟨0, hne⟩) with
        | inl a => exact hNoT t ht ⟨0, hne⟩ ⟨a, hvj⟩
        | inr b => exact hB_ne ⟨b⟩
      · exfalso
        cases hvj : v (s.atom.args ⟨0, hpos s.atom.rel⟩) with
        | inl a => exact hNoS s hs ⟨0, hpos s.atom.rel⟩ ⟨a, hvj⟩
        | inr b => exact hB_ne ⟨b⟩

private theorem exists_connected_split_conjunct (hL : IsPositiveRelational L)
    {V : Type} {arity : V → ℕ} (hpos : ∀ i, 0 < arity i)
    (C : NegatedConjunct L arity)
    (hmono : ∀ ℓ ∈ C.tauLits, ℓ.positive = true) (hnoineq : C.ineqs = [])
    (hguard : C.IsGuardedSigma) :
    ∃ (parts : List (NegatedConjunct L arity)),
      (∀ D ∈ parts, D.IsConnected ∧ D.IsGuardedSigma ∧ D.ineqs = [] ∧
        ∀ ℓ ∈ D.tauLits, ℓ.positive = true) ∧
      ∀ (M : Type w) [L.Structure M] (R : ∀ i, Set (Fin (arity i) → M)),
        C.Holds R ↔ ∃ D ∈ parts, D.Holds R := by
  classical
  suffices h : ∀ (n : ℕ) (C : NegatedConjunct L arity),
      C.tauLits.length + C.sigmaLits.length ≤ n →
      (∀ ℓ ∈ C.tauLits, ℓ.positive = true) → C.ineqs = [] → C.IsGuardedSigma →
      ∃ (parts : List (NegatedConjunct L arity)),
        (∀ D ∈ parts, D.IsConnected ∧ D.IsGuardedSigma ∧ D.ineqs = [] ∧
          ∀ ℓ ∈ D.tauLits, ℓ.positive = true) ∧
        ∀ (M : Type w) [L.Structure M] (R : ∀ i, Set (Fin (arity i) → M)),
          C.Holds R ↔ ∃ D ∈ parts, D.Holds R by
    exact h _ C le_rfl hmono hnoineq hguard
  intro n
  induction n with
  | zero =>
    intro C hlen hmono hnoineq hguard
    have htau : C.tauLits = [] := by cases h : C.tauLits <;> simp_all
    have hsig : C.sigmaLits = [] := by cases h : C.sigmaLits <;> simp_all
    refine ⟨[C], fun D hD => ?_, fun M _ R => by simp⟩
    simp only [List.mem_singleton] at hD; subst hD
    exact ⟨fun P _ _ _ => .inl ⟨by simp [htau], by simp [hsig], by simp [hnoineq]⟩,
      hguard, hnoineq, hmono⟩
  | succ n ih =>
    intro C hlen hmono hnoineq hguard
    by_cases hconn : C.IsConnected
    · exact ⟨[C], fun D hD => by
        simp only [List.mem_singleton] at hD; subst hD
        exact ⟨hconn, hguard, hnoineq, hmono⟩, fun M _ R => by simp⟩
    · obtain ⟨P, hP_tau, hP_sig, _, hNotAllP, hNotAllNP⟩ :=
        NegatedConjunct.exists_partition_of_not_isConnected C hconn
      let C₁ : NegatedConjunct L arity :=
        { width := C.width
          tauLits := C.tauLits.filter fun t => decide (∀ i, P (t.atom.args i))
          sigmaLits := C.sigmaLits.filter fun s => decide (∀ i, P (s.atom.args i))
          ineqs := [] }
      let C₂ : NegatedConjunct L arity :=
        { width := C.width
          tauLits := C.tauLits.filter fun t => decide (∀ i, ¬ P (t.atom.args i))
          sigmaLits := C.sigmaLits.filter fun s => decide (∀ i, ¬ P (s.atom.args i))
          ineqs := [] }
      have htau_disj : ∀ t ∈ C.tauLits,
          ¬ ((∀ i, P (t.atom.args i)) ∧ (∀ i, ¬ P (t.atom.args i))) := by
        intro t _ ⟨h1, h2⟩
        have hne : 0 < t.atom.arity := by
          rcases Nat.eq_zero_or_pos t.atom.arity with h0 | hpos_ar
          · exact (hL.2.false (h0 ▸ t.atom.rel)).elim
          · exact hpos_ar
        exact h2 ⟨0, hne⟩ (h1 ⟨0, hne⟩)
      have hsig_disj : ∀ s ∈ C.sigmaLits,
          ¬ ((∀ i, P (s.atom.args i)) ∧ (∀ i, ¬ P (s.atom.args i))) := fun s _ ⟨h1, h2⟩ =>
        h2 ⟨0, hpos s.atom.rel⟩ (h1 ⟨0, hpos s.atom.rel⟩)
      have hC₁_mem_tau : ∀ t ∈ C₁.tauLits, t ∈ C.tauLits := fun t ht => (List.mem_filter.mp ht).1
      have hC₂_mem_tau : ∀ t ∈ C₂.tauLits, t ∈ C.tauLits := fun t ht => (List.mem_filter.mp ht).1
      have hC₁_mem_sig : ∀ s ∈ C₁.sigmaLits, s ∈ C.sigmaLits :=
        fun s hs => (List.mem_filter.mp hs).1
      have hC₂_mem_sig : ∀ s ∈ C₂.sigmaLits, s ∈ C.sigmaLits :=
        fun s hs => (List.mem_filter.mp hs).1
      have hC₂_nonempty : 0 < C₂.tauLits.length + C₂.sigmaLits.length := by
        by_contra h0
        have ht2 : C₂.tauLits = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hs2 : C₂.sigmaLits = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine hNotAllP ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hnoineq] at hp⟩
        · rcases hP_tau t ht with h1 | h2
          · exact h1
          · exfalso; have : t ∈ C₂.tauLits := List.mem_filter.mpr ⟨ht, decide_eq_true h2⟩
            simp [ht2] at this
        · rcases hP_sig s hs with h1 | h2
          · exact h1
          · exfalso; have : s ∈ C₂.sigmaLits := List.mem_filter.mpr ⟨hs, decide_eq_true h2⟩
            simp [hs2] at this
      have hC₁_nonempty : 0 < C₁.tauLits.length + C₁.sigmaLits.length := by
        by_contra h0
        have ht1 : C₁.tauLits = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hs1 : C₁.sigmaLits = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine hNotAllNP ⟨fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hnoineq] at hp⟩
        · rcases hP_tau t ht with h1 | h2
          · exfalso; have : t ∈ C₁.tauLits := List.mem_filter.mpr ⟨ht, decide_eq_true h1⟩
            simp [ht1] at this
          · exact h2
        · rcases hP_sig s hs with h1 | h2
          · exfalso; have : s ∈ C₁.sigmaLits := List.mem_filter.mpr ⟨hs, decide_eq_true h1⟩
            simp [hs1] at this
          · exact h2
      have hsum_tau : C₁.tauLits.length + C₂.tauLits.length = C.tauLits.length := by
        have hpart : ∀ (l : List (TauLiteral L C.width)),
            (∀ t ∈ l, (∀ i, P (t.atom.args i)) ∨ (∀ i, ¬ P (t.atom.args i))) →
            (∀ t ∈ l, ¬ ((∀ i, P (t.atom.args i)) ∧ (∀ i, ¬ P (t.atom.args i)))) →
            (l.filter fun t => decide (∀ i, P (t.atom.args i))).length +
            (l.filter fun t => decide (∀ i, ¬ P (t.atom.args i))).length = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ihL =>
            intro h1 h2
            have ih' := ihL (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
              (fun t ht => h2 t (List.mem_cons_of_mem _ ht))
            rcases h1 a (by simp) with ha | ha
            · have ha2 : ¬ (∀ i, ¬ P (a.atom.args i)) := fun h => h2 a (by simp) ⟨ha, h⟩
              simp only [List.filter_cons, decide_eq_true ha, decide_eq_false ha2,
                ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · have ha1 : ¬ (∀ i, P (a.atom.args i)) := fun h => h2 a (by simp) ⟨h, ha⟩
              simp only [List.filter_cons, decide_eq_false ha1, decide_eq_true ha,
                ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
        exact hpart C.tauLits hP_tau htau_disj
      have hsum_sig : C₁.sigmaLits.length + C₂.sigmaLits.length = C.sigmaLits.length := by
        have hpart : ∀ (l : List (SigmaLiteral arity C.width)),
            (∀ s ∈ l, (∀ i, P (s.atom.args i)) ∨ (∀ i, ¬ P (s.atom.args i))) →
            (∀ s ∈ l, ¬ ((∀ i, P (s.atom.args i)) ∧ (∀ i, ¬ P (s.atom.args i)))) →
            (l.filter fun s => decide (∀ i, P (s.atom.args i))).length +
            (l.filter fun s => decide (∀ i, ¬ P (s.atom.args i))).length = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a rest ihL =>
            intro h1 h2
            have ih' := ihL (fun s hs => h1 s (List.mem_cons_of_mem _ hs))
              (fun s hs => h2 s (List.mem_cons_of_mem _ hs))
            rcases h1 a (by simp) with ha | ha
            · have ha2 : ¬ (∀ i, ¬ P (a.atom.args i)) := fun h => h2 a (by simp) ⟨ha, h⟩
              simp only [List.filter_cons, decide_eq_true ha, decide_eq_false ha2,
                ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · have ha1 : ¬ (∀ i, P (a.atom.args i)) := fun h => h2 a (by simp) ⟨h, ha⟩
              simp only [List.filter_cons, decide_eq_false ha1, decide_eq_true ha,
                ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
        exact hpart C.sigmaLits hP_sig hsig_disj
      have hC₁_guard : C₁.IsGuardedSigma := by
        intro ℓ hℓ hneg
        obtain ⟨hℓC, hℓP⟩ := List.mem_filter.mp hℓ
        have hℓP' : ∀ i, P (ℓ.atom.args i) := of_decide_eq_true hℓP
        rcases hguard ℓ hℓC hneg with ⟨t, ht, hpos_t, hcov⟩ | ⟨s, hs, hpos_s, hcov⟩
        · refine .inl ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩, hpos_t, hcov⟩
          rcases hP_tau t ht with h1 | h2
          · exact h1
          · exfalso; obtain ⟨j, hj⟩ := hcov ⟨0, hpos ℓ.atom.rel⟩
            exact h2 j (hj ▸ hℓP' ⟨0, hpos ℓ.atom.rel⟩)
        · refine .inr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true ?_⟩, hpos_s, hcov⟩
          rcases hP_sig s hs with h1 | h2
          · exact h1
          · exfalso; obtain ⟨j, hj⟩ := hcov ⟨0, hpos ℓ.atom.rel⟩
            exact h2 j (hj ▸ hℓP' ⟨0, hpos ℓ.atom.rel⟩)
      have hC₂_guard : C₂.IsGuardedSigma := by
        intro ℓ hℓ hneg
        obtain ⟨hℓC, hℓNP⟩ := List.mem_filter.mp hℓ
        have hℓNP' : ∀ i, ¬ P (ℓ.atom.args i) := of_decide_eq_true hℓNP
        rcases hguard ℓ hℓC hneg with ⟨t, ht, hpos_t, hcov⟩ | ⟨s, hs, hpos_s, hcov⟩
        · refine .inl ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true ?_⟩, hpos_t, hcov⟩
          rcases hP_tau t ht with h1 | h2
          · exfalso; obtain ⟨j, hj⟩ := hcov ⟨0, hpos ℓ.atom.rel⟩
            exact hℓNP' ⟨0, hpos ℓ.atom.rel⟩ (hj ▸ h1 j)
          · exact h2
        · refine .inr ⟨s, List.mem_filter.mpr ⟨hs, decide_eq_true ?_⟩, hpos_s, hcov⟩
          rcases hP_sig s hs with h1 | h2
          · exfalso; obtain ⟨j, hj⟩ := hcov ⟨0, hpos ℓ.atom.rel⟩
            exact hℓNP' ⟨0, hpos ℓ.atom.rel⟩ (hj ▸ h1 j)
          · exact h2
      obtain ⟨parts₁, hp₁, hiff₁⟩ := ih C₁ (by omega)
        (fun t ht => hmono t (hC₁_mem_tau t ht)) rfl hC₁_guard
      obtain ⟨parts₂, hp₂, hiff₂⟩ := ih C₂ (by omega)
        (fun t ht => hmono t (hC₂_mem_tau t ht)) rfl hC₂_guard
      refine ⟨parts₁ ++ parts₂, fun D hD => ?_, fun M _ R => ?_⟩
      · rcases List.mem_append.mp hD with h | h
        · exact hp₁ D h
        · exact hp₂ D h
      · have hsplit : C.Holds R ↔ C₁.Holds R ∨ C₂.Holds R := by
          rw [← not_iff_not, not_or, NegatedConjunct.not_holds_iff, NegatedConjunct.not_holds_iff,
            NegatedConjunct.not_holds_iff]
          constructor
          · rintro ⟨v, hv⟩
            refine ⟨⟨v, fun t ht => hv.1 t (hC₁_mem_tau t ht),
              fun s hs => hv.2.1 s (hC₁_mem_sig s hs), fun p hp => by cases hp⟩,
              ⟨v, fun t ht => hv.1 t (hC₂_mem_tau t ht),
              fun s hs => hv.2.1 s (hC₂_mem_sig s hs), fun p hp => by cases hp⟩⟩
          · rintro ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
            let v : Fin C.width → M := fun j => if P j then v₁ j else v₂ j
            refine ⟨v, fun t ht => ?_, fun s hs => ?_, fun p hp => by simp [hnoineq] at hp⟩
            · rcases hP_tau t ht with h1 | h2
              · have heq : v ∘ t.atom.args = v₁ ∘ t.atom.args := funext fun i => by simp [v, h1 i]
                have hmem := hv₁.1 t (List.mem_filter.mpr ⟨ht, decide_eq_true h1⟩)
                exact (TauLiteral.holds_congr_val t heq).mpr hmem
              · have heq : v ∘ t.atom.args = v₂ ∘ t.atom.args := funext fun i => by simp [v, h2 i]
                have hmem := hv₂.1 t (List.mem_filter.mpr ⟨ht, decide_eq_true h2⟩)
                exact (TauLiteral.holds_congr_val t heq).mpr hmem
            · rcases hP_sig s hs with h1 | h2
              · have heq : v ∘ s.atom.args = v₁ ∘ s.atom.args := funext fun i => by simp [v, h1 i]
                have hmem := hv₁.2.1 s (List.mem_filter.mpr ⟨hs, decide_eq_true h1⟩)
                exact (SigmaLiteral.holds_congr_val s R heq).mpr hmem
              · have heq : v ∘ s.atom.args = v₂ ∘ s.atom.args := funext fun i => by simp [v, h2 i]
                have hmem := hv₂.2.1 s (List.mem_filter.mpr ⟨hs, decide_eq_true h2⟩)
                exact (SigmaLiteral.holds_congr_val s R heq).mpr hmem
        rw [hsplit, hiff₁ M R, hiff₂ M R]
        simp only [List.mem_append]
        constructor
        · rintro (⟨D, hD, h⟩ | ⟨D, hD, h⟩)
          · exact ⟨D, .inl hD, h⟩
          · exact ⟨D, .inr hD, h⟩
        · rintro ⟨D, hD | hD, h⟩
          · exact .inl ⟨D, hD, h⟩
          · exact .inr ⟨D, hD, h⟩

/-- Every `GMSNP` sentence with positive-arity existential relations is logically equivalent to a
finite disjunction of connected `GMSNP` sentences (preserving `HasPositiveArity`). -/
theorem exists_connected_disj_of_gmsnp (hL : IsPositiveRelational L)
    (Φ : Sentence L) (hG : Φ.IsGMSNP) (hpos : Φ.HasPositiveArity) :
    ∃ (parts : List (Sentence L)),
      (∀ Ψ ∈ parts, Ψ.IsGMSNP ∧ Ψ.IsConnected ∧ Ψ.HasPositiveArity) ∧
      ∀ (M : Type w) [L.Structure M], Φ.Realize M ↔ ∃ Ψ ∈ parts, Ψ.Realize M := by
  suffices h : ∀ (cs : List (NegatedConjunct L Φ.arity)),
      (∀ C ∈ cs, C.IsGuardedSigma ∧ C.ineqs = [] ∧ ∀ ℓ ∈ C.tauLits, ℓ.positive = true) →
      ∃ (css : List (List (NegatedConjunct L Φ.arity))),
        (∀ l ∈ css, ∀ D ∈ l, D.IsConnected ∧ D.IsGuardedSigma ∧ D.ineqs = [] ∧
          ∀ ℓ ∈ D.tauLits, ℓ.positive = true) ∧
        ∀ (M : Type w) [L.Structure M] (R : ∀ i, Set (Fin (Φ.arity i) → M)),
          (∀ C ∈ cs, C.Holds R) ↔ ∃ l ∈ css, ∀ D ∈ l, D.Holds R by
    obtain ⟨css, hcss, hiff⟩ := h Φ.conjuncts fun C hC =>
      ⟨hG.2.2 C hC, hG.2.1 C hC, hG.1 C hC⟩
    let parts : List (Sentence L) := css.map fun l =>
      { Var := Φ.Var, arity := Φ.arity, conjuncts := l }
    refine ⟨parts, fun Ψ hΨ => ?_, fun M _ => ?_⟩
    · simp only [parts, List.mem_map] at hΨ
      obtain ⟨l, hl, rfl⟩ := hΨ
      exact ⟨⟨fun D hD => (hcss l hl D hD).2.2.2, fun D hD => (hcss l hl D hD).2.2.1,
        fun D hD => (hcss l hl D hD).2.1⟩, fun D hD => (hcss l hl D hD).1, hpos⟩
    · constructor
      · rintro ⟨R, hR⟩
        obtain ⟨l, hl, hRl⟩ := (hiff M R).mp hR
        exact ⟨⟨Φ.Var, Φ.arity, l⟩, List.mem_map_of_mem hl, R, hRl⟩
      · rintro ⟨Ψ, hΨ, R, hR⟩
        simp only [parts, List.mem_map] at hΨ
        obtain ⟨l, hl, rfl⟩ := hΨ
        exact ⟨R, (hiff M R).mpr ⟨l, hl, hR⟩⟩
  intro cs
  induction cs with
  | nil => intro _; exact ⟨[ [] ], by simp, fun _ _ _ => by simp⟩
  | cons C rest ih =>
    intro hC
    obtain ⟨pC, hpC, hiffC⟩ := exists_connected_split_conjunct.{u, v, w} hL hpos C
      (hC C (by simp)).2.2 (hC C (by simp)).2.1 (hC C (by simp)).1
    obtain ⟨pRest, hpRest, hiffRest⟩ := ih fun D hD => hC D (List.mem_cons_of_mem _ hD)
    refine ⟨pC.flatMap fun D => pRest.map fun l => D :: l, fun l hl => ?_, fun M _ R => ?_⟩
    · simp only [List.mem_flatMap, List.mem_map] at hl
      obtain ⟨D, hD, l', hl', rfl⟩ := hl
      intro E hE
      rcases List.mem_cons.mp hE with rfl | hE'
      · exact hpC E hD
      · exact hpRest l' hl' E hE'
    · simp only [List.forall_mem_cons, hiffC M R, hiffRest M R, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨⟨D, hD, hRD⟩, ⟨l', hl', hRl'⟩⟩
        exact ⟨D :: l', ⟨D, hD, l', hl', rfl⟩, fun E hE => by
          rcases List.mem_cons.mp hE with rfl | hE'
          · exact hRD
          · exact hRl' E hE'⟩
      · rintro ⟨l, ⟨D, hD, l', hl', rfl⟩, hRl⟩
        exact ⟨⟨D, hD, hRl D (by simp)⟩,
          ⟨l', hl', fun E hE => hRl E (List.mem_cons_of_mem _ hE)⟩⟩

/-- **Bodirsky Disjoint-Union Lemma (2021)** for `GMSNP`: for a positive-arity `GMSNP` sentence `Φ`
over a positive-arity relational language `L`, `SAT(Φ)` is closed under disjoint unions if and only
if `Φ` is logically equivalent on finite structures to a connected `GMSNP` sentence. -/
theorem disjointUnionClosed_iff_exists_connected (hL : IsPositiveRelational L)
    {Φ : Sentence L} (hG : Φ.IsGMSNP) (hpos : Φ.HasPositiveArity) :
    @ClosedUnderDisjointUnion L hL.1 Φ ↔
      ∃ Ψ : Sentence L, Ψ.IsGMSNP ∧ Ψ.IsConnected ∧ Ψ.HasPositiveArity ∧ Φ.Equiv Ψ := by
  let _ : L.IsRelational := hL.1
  constructor
  · intro hdu
    obtain ⟨parts, hparts, hiff⟩ := exists_connected_disj_of_gmsnp.{u, v, 0} hL Φ hG hpos
    by_cases hAllFalse : ∀ (M : Type) [L.Structure M] [Finite M], ¬ Φ.Realize M
    · refine ⟨bot, isGMSNP_bot, isConnected_bot, fun i => i.elim, fun M _ _ => ?_⟩
      exact iff_of_false (hAllFalse M) not_realize_bot
    · by_contra hNone
      have hbad : ∀ Ψ ∈ parts, ∃ (M : Type) (_ : L.Structure M) (_ : Finite M),
          Φ.Realize M ∧ ¬ Ψ.Realize M := by
        intro Ψ hΨ
        by_contra hgood
        push Not at hgood
        have heqv : Φ.Equiv Ψ := fun M _ _ =>
          ⟨fun h => hgood M inferInstance inferInstance h,
           fun h => (hiff M).mpr ⟨Ψ, hΨ, h⟩⟩
        exact hNone ⟨Ψ, (hparts Ψ hΨ).1, (hparts Ψ hΨ).2.1, (hparts Ψ hΨ).2.2, heqv⟩
      have hbuild : ∀ (l : List (Sentence L)),
          (∀ Ψ ∈ l, Ψ.IsGMSNP) →
          (∀ Ψ ∈ l, ∃ (M : Type) (_ : L.Structure M) (_ : Finite M),
            Φ.Realize M ∧ ¬ Ψ.Realize M) →
          ∃ (M : Type) (_ : L.Structure M) (_ : Finite M),
            Φ.Realize M ∧ ∀ Ψ ∈ l, ¬ Ψ.Realize M := by
        intro l
        induction l with
        | nil =>
          intro _ _
          push Not at hAllFalse
          obtain ⟨M, sM, fM, hM⟩ := hAllFalse
          exact ⟨M, sM, fM, hM, by simp⟩
        | cons Ψ rest ihL =>
          intro hGl h
          obtain ⟨M₁, s₁, f₁, hΦ₁, hnotΨ⟩ := h Ψ (by simp)
          obtain ⟨M₂, s₂, f₂, hΦ₂, hnotRest⟩ := ihL
            (fun χ hχ => hGl χ (List.mem_cons_of_mem _ hχ))
            (fun χ hχ => h χ (List.mem_cons_of_mem _ hχ))
          let _ := s₁; let _ := s₂; let _ := f₁; let _ := f₂
          let _ : L.Structure (M₁ ⊕ M₂) := disjointUnionStructure
          refine ⟨M₁ ⊕ M₂, disjointUnionStructure, inferInstance, hdu M₁ M₂ hΦ₁ hΦ₂,
            fun χ hχ => ?_⟩
          rcases List.mem_cons.mp hχ with rfl | hχ'
          · intro hreal
            have hGχ := hGl χ (by simp)
            exact hnotΨ (realize_of_hom hGχ.1 hGχ.2.1 disjointUnionInl hreal)
          · intro hreal
            have hGχ := hGl χ (List.mem_cons_of_mem _ hχ')
            exact hnotRest χ hχ' (realize_of_hom hGχ.1 hGχ.2.1 disjointUnionInr hreal)
      obtain ⟨M, sM, fM, hΦM, hno⟩ := hbuild parts (fun Ψ hΨ => (hparts Ψ hΨ).1) hbad
      let _ := sM; let _ := fM
      obtain ⟨Ψ, hΨ, hΨM⟩ := (hiff M).mp hΦM
      exact hno Ψ hΨ hΨM
  · rintro ⟨Ψ, hΨG, hΨC, hΨpos, heqv⟩ A B _ _ _ _ hA hB
    let _ : L.Structure (A ⊕ B) := disjointUnionStructure
    exact (heqv (A ⊕ B)).mpr (realize_disjointUnion hL hΨG hΨpos hΨC
      ((heqv A).mp hA) ((heqv B).mp hB))

/-! #### Polynomial-time disjoint-union reduction for the GMSNP dichotomy -/

/-- Compute `tupleIndex` of a `Fin k → ℕ` coordinate tuple by recursion on `k`. -/
private def coordsIndex (n : ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, c => c 0 + n * coordsIndex n (fun j => c j.succ)

private theorem coordsIndex_eq_tupleIndex {n : ℕ} :
    ∀ {k : ℕ} (x : Fin k → Fin n), coordsIndex n (fun i => (x i : ℕ)) = tupleIndex x
  | 0, _ => by simp [coordsIndex, tupleIndex_apply]
  | k + 1, x => by
    rw [coordsIndex, coordsIndex_eq_tupleIndex (fun j => x j.succ), tupleIndex_apply,
      tupleIndex_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ]
    ring

private theorem computableInPolyTime_coordsIndex {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ∀ {k : ℕ} {c : γ → Fin k → ℕ},
      (∀ i : Fin k, ComputableInPolyTime (fun x => c x i) encIn encUnary) →
      ComputableInPolyTime (fun x => coordsIndex (n x) (c x)) encIn encUnary
  | 0, _, _ => const 0
  | _ + 1, _, hc =>
    unary_add' (hc 0) (unary_mul' hn (computableInPolyTime_coordsIndex hn (fun j => hc j.succ)))

/-- Fixed finite structure `D` on `Fin d` gives a polynomial-time reduction `A ↦ A ⊎ D` on
encoded structures over a positive-arity relational vocabulary `v`. -/
private theorem polyTimeReducible_disjointUnion_fixed {v : Vocabulary L}
    (hL : IsPositiveRelational L) {d : ℕ} (sD : L.Structure (Fin d))
    {Φ Ψ : Sentence L}
    (hiff : ∀ (M : Type) [L.Structure M] [Finite M],
      Φ.Realize M ↔ @Sentence.Realize L Ψ (M ⊕ Fin d) (@disjointUnionStructure L hL.1 _ _ _ sD)) :
    let _ : L.IsRelational := hL.1
    PolyTimeReducible encStructure encStructure (Φ.sat v) (Ψ.sat v) := by
  classical
  let _ : L.IsRelational := hL.1
  let _ : L.Structure (Fin d) := sD
  -- Define the concrete `EncodedStructure → EncodedStructure` transformation.
  let entryTest (i : Fin v.count) (a : EncodedStructure) (c : Fin (v.arity i) → ℕ) : Bool :=
    if (List.finRange (v.arity i)).all fun j => decide (c j < a.1) then
      (a.2.getD (i : ℕ) []).getD (coordsIndex a.1 c) false
    else if (List.finRange (v.arity i)).all fun j => decide (a.1 ≤ c j) then
      if h : ∀ j : Fin (v.arity i), c j - a.1 < d then
        decide (sD.RelMap (v.symbol i).2 (fun j => ⟨c j - a.1, h j⟩))
      else false
    else false
  let tableOf (i : Fin v.count) (a : EncodedStructure) : List Bool :=
    (List.range ((a.1 + d) ^ v.arity i)).map fun u =>
      entryTest i a (fun j => u / (a.1 + d) ^ (j : ℕ) % (a.1 + d))
  let badEnc : EncodedStructure := (0, List.replicate (v.count + 1) [])
  let red (a : EncodedStructure) : EncodedStructure :=
    if v.checkShape a then
      (a.1 + d, (List.finRange v.count).map fun i => tableOf i a)
    else badEnc
  -- Part 1: `red` is computable in polynomial time.
  have hred_poly : ComputableInPolyTime red encStructure encStructure := by
    have htable : ∀ i : Fin v.count,
        ComputableInPolyTime (tableOf i) encStructure encBits := by
      intro i
      let k := v.arity i
      have hcoord : ∀ j : Fin k, ComputableInPolyTime
          (fun p : EncodedStructure × ℕ => p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d))
          (encPair encStructure encUnary) encUnary := fun j =>
        unary_mod' (unary_div' (snd encStructure encUnary)
          ((unary_pow (j : ℕ)).comp (unary_add' ((fst encUnary (encList encBits)).comp
            (fst encStructure encUnary)) (const d))))
          (unary_add' ((fst encUnary (encList encBits)).comp (fst encStructure encUnary)) (const d))
      have hcond1 : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ =>
            (List.finRange k).all fun j =>
              decide (p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) < p.1.1))
          (encPair encStructure encUnary) encBool :=
        allConst (List.finRange k) fun j _ =>
          unary_lt' (hcoord j) ((fst encUnary (encList encBits)).comp (fst encStructure encUnary))
      have hcond2 : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ =>
            (List.finRange k).all fun j =>
              decide (p.1.1 ≤ p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d)))
          (encPair encStructure encUnary) encBool :=
        allConst (List.finRange k) fun j _ =>
          unary_le' ((fst encUnary (encList encBits)).comp (fst encStructure encUnary)) (hcoord j)
      have hbranch1 : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ =>
            (p.1.2.getD (i : ℕ) []).getD
              (coordsIndex p.1.1 (fun j : Fin k => p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d)))
              false)
          (encPair encStructure encUnary) encBool :=
        bitsGetDWithInput
          (listGetDWithInput ((snd encUnary (encList encBits)).comp (fst encStructure encUnary))
            (const (i : ℕ)) [])
          (computableInPolyTime_coordsIndex
            ((fst encUnary (encList encBits)).comp (fst encStructure encUnary)) hcoord)
          false
      -- Branch 2 depends only on the finite tuple `Fin k → Fin (d + 1)`!
      let b2Table (t : Fin k → Fin (d + 1)) : Bool :=
        if h : ∀ j, (t j : ℕ) < d then
          decide (sD.RelMap (v.symbol i).2 (fun j => ⟨(t j : ℕ), h j⟩))
        else false
      have hbranch2_eq : ∀ p : EncodedStructure × ℕ,
          (if h : ∀ j : Fin k, p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d then
            decide (sD.RelMap (v.symbol i).2
              (fun j => ⟨p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1, h j⟩))
          else false) =
          b2Table (fun j =>
            let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
            if h : val < d then ⟨val, by omega⟩ else ⟨d, by omega⟩) := by
        intro p
        by_cases h : ∀ j : Fin k, p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d
        · simp only [b2Table, h, ↓reduceDIte]
        · have h' : ¬ ∀ j : Fin k,
              (if h' : p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d then
                (⟨p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1, by omega⟩ : Fin (d + 1))
                else (⟨d, by omega⟩ : Fin (d + 1))).val < d := by
            intro hall; apply h; intro j
            have hj := hall j
            by_cases hlt : p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d
            · exact hlt
            · simp [hlt] at hj
          dsimp only [b2Table]
          rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
      have hbranch2 : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ =>
            if h : ∀ j : Fin k, p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d then
              decide (sD.RelMap (v.symbol i).2
                (fun j => ⟨p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1, h j⟩))
            else false)
          (encPair encStructure encUnary) encBool := by
        simp_rw [hbranch2_eq]
        -- Encode `Fin k → Fin (d + 1)` by its bounded natural number `coordsIndex (d + 1)`.
        have hidx : ComputableInPolyTime
            (fun p : EncodedStructure × ℕ =>
              coordsIndex (d + 1) (fun j : Fin k =>
                let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
                if decide (val < d) = true then val else d))
            (encPair encStructure encUnary) encUnary :=
          computableInPolyTime_coordsIndex (const (d + 1)) fun j =>
            ite' (unary_lt' (unary_sub' (hcoord j)
              ((fst encUnary (encList encBits)).comp (fst encStructure encUnary))) (const d))
              (unary_sub' (hcoord j)
                ((fst encUnary (encList encBits)).comp (fst encStructure encUnary)))
              (const d)
        let lookup : List Bool := (List.range ((d + 1) ^ k)).map fun u =>
          b2Table (fun j => finFunctionFinEquiv.symm ⟨u % (d + 1) ^ k,
            Nat.mod_lt _ (Nat.pow_pos (Nat.succ_pos d))⟩ j)
        have hEqLookup : ∀ p : EncodedStructure × ℕ,
            b2Table (fun j =>
              let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
              if h : val < d then ⟨val, by omega⟩ else ⟨d, by omega⟩) =
            lookup.getD (coordsIndex (d + 1) (fun j : Fin k =>
              let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
              if decide (val < d) = true then val else d)) false := by
          intro p
          let t : Fin k → Fin (d + 1) := fun j =>
            let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
            if h : val < d then ⟨val, by omega⟩ else ⟨d, by omega⟩
          have hval : (fun j : Fin k =>
              let val := p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1
              if decide (val < d) = true then val else d) = fun j => (t j : ℕ) := by
            ext j; dsimp only [t]
            by_cases hlt : p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d) - p.1.1 < d <;>
              simp [hlt]
          rw [hval, coordsIndex_eq_tupleIndex]
          have hlt : tupleIndex t < (d + 1) ^ k := tupleIndex_lt t
          dsimp only [lookup]
          rw [List.getD_eq_getElem _ _ (by simp [hlt]), List.getElem_map, List.getElem_range]
          simp only [Nat.mod_eq_of_lt hlt]
          congr 1
          ext j
          have : (⟨tupleIndex t, hlt⟩ : Fin ((d + 1) ^ k)) = finFunctionFinEquiv t := rfl
          rw [this, Equiv.symm_apply_apply]
        simp_rw [hEqLookup]
        exact bitsGetDWithInput (const lookup) hidx false
      have hbody : ComputableInPolyTime
          (fun p : EncodedStructure × ℕ =>
            entryTest i p.1 (fun j : Fin k => p.2 / (p.1.1 + d) ^ (j : ℕ) % (p.1.1 + d)))
          (encPair encStructure encUnary) encBool :=
        ite' hcond1 hbranch1 (ite' hcond2 hbranch2 (const false))
      have hmap : ComputableInPolyTime
          (fun a : EncodedStructure =>
            (List.range ((a.1 + d) ^ k)).map fun u =>
              entryTest i a (fun j : Fin k => u / (a.1 + d) ^ (j : ℕ) % (a.1 + d)))
          encStructure (encList encBool) :=
        mapWithInput (range.comp ((unary_pow k).comp
          (unary_add' (fst encUnary (encList encBits)) (const d)))) hbody
      exact (bits_encList_polyTime encBool).2.comp hmap
    have htables : ComputableInPolyTime
        (fun a : EncodedStructure => (List.finRange v.count).map fun i => tableOf i a)
        encStructure (encList encBits) :=
      mapConst (List.finRange v.count) fun i _ => htable i
    exact ite' v.computableInPolyTime_checkShape
      ((unary_add' (fst encUnary (encList encBits)) (const d)).prod htables)
      (const badEnc)
  -- Part 2: Membership equivalence `a ∈ Φ.sat v ↔ red a ∈ Ψ.sat v`.
  refine ⟨red, hred_poly, fun a => ?_⟩
  simp only [Sentence.mem_sat_iff]
  by_cases hwf : v.WellFormed a
  · have hcheck : v.checkShape a = true := (v.checkShape_eq_true_iff a).mpr hwf
    have hred_eq : red a = (a.1 + d, (List.finRange v.count).map fun i => tableOf i a) := by
      simp [red, hcheck]
    rw [hred_eq]
    have hwf_out : v.WellFormed (a.1 + d, (List.finRange v.count).map fun i => tableOf i a) := by
      refine ⟨by simp, fun i => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp [tableOf, Vocabulary.arity]
    let sA : L.Structure (Fin a.1) := v.decode a
    let sOut : L.Structure (Fin (a.1 + d)) :=
      v.decode (a.1 + d, (List.finRange v.count).map fun i => tableOf i a)
    let sDisj : L.Structure (Fin a.1 ⊕ Fin d) := @disjointUnionStructure L hL.1 _ _ sA sD
    let eDom : Fin a.1 ⊕ Fin d ≃ Fin (a.1 + d) := finSumFinEquiv
    let eIso : @FirstOrder.Language.Equiv L (Fin a.1 ⊕ Fin d) (Fin (a.1 + d)) sDisj sOut :=
      { toEquiv := eDom
        map_fun' := fun f => isEmptyElim f
        map_rel' := fun {n} r x => by
          let idx := v.symbol.symm ⟨n, r⟩
          have hsym : v.symbol idx = ⟨n, r⟩ := v.symbol.apply_symm_apply ⟨n, r⟩
          have har : v.arity idx = n := congrArg Sigma.fst hsym
          have hrel_dec : sOut.RelMap r (eDom ∘ x) ↔
              (tableOf idx a).getD (tupleIndex (eDom ∘ x)) false = true := by
            change (Vocabulary.table v (a.1 + d, (List.finRange v.count).map fun i => tableOf i a)
              ⟨n, r⟩).getD (tupleIndex (eDom ∘ x)) false = true ↔ _
            have hget : ((List.finRange v.count).map fun i => tableOf i a).getD (idx : ℕ) [] =
                tableOf idx a := by
              rw [List.getD_eq_getElem _ _ (by simp)]
              simp only [List.getElem_map, List.getElem_finRange]
              rfl
            change (((List.finRange v.count).map fun i => tableOf i a).getD (idx : ℕ) []).getD
              (tupleIndex (eDom ∘ x)) false = true ↔ _
            rw [hget]
          change sOut.RelMap r (eDom ∘ x) ↔ _
          rw [hrel_dec]
          have hlt : tupleIndex (eDom ∘ x) < (a.1 + d) ^ n := tupleIndex_lt _
          have hlt' : tupleIndex (eDom ∘ x) < (a.1 + d) ^ v.arity idx := by rw [har]; exact hlt
          dsimp only [tableOf]
          rw [List.getD_eq_getElem _ _ (by simp [hlt']), List.getElem_map, List.getElem_range]
          have hcoords : ∀ j : Fin (v.arity idx),
              tupleIndex (eDom ∘ x) / (a.1 + d) ^ (j : ℕ) % (a.1 + d) =
                ((eDom ∘ x) (Fin.cast har j) : ℕ) := by
            intro j
            have hdig := finFunctionFinEquiv_symm_apply_val
              (⟨tupleIndex (eDom ∘ x), hlt⟩ : Fin ((a.1 + d) ^ n)) (Fin.cast har j)
            have hsymm : finFunctionFinEquiv.symm (⟨tupleIndex (eDom ∘ x), hlt⟩ :
                Fin ((a.1 + d) ^ n)) = eDom ∘ x := by
              change finFunctionFinEquiv.symm (finFunctionFinEquiv (eDom ∘ x)) = eDom ∘ x
              exact Equiv.symm_apply_apply _ _
            rw [hsymm] at hdig
            simpa using hdig.symm
          have hfun_c : (fun j : Fin (v.arity idx) =>
              tupleIndex (eDom ∘ x) / (a.1 + d) ^ (j : ℕ) % (a.1 + d)) =
              fun j => ((eDom ∘ x) (Fin.cast har j) : ℕ) := funext hcoords
          rw [hfun_c]
          dsimp only [entryTest]
          have hpos_n : 0 < n := by
            rcases Nat.eq_zero_or_pos n with h0 | hp
            · exact (hL.2.false (h0 ▸ r)).elim
            · exact hp
          by_cases hAllL : ∀ j : Fin n, ∃ y : Fin a.1, x j = Sum.inl y
          · choose y hy using hAllL
            have hcond1 : ((List.finRange (v.arity idx)).all fun j =>
                decide (((eDom ∘ x) (Fin.cast har j) : ℕ) < a.1)) = true := by
              simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
              intro j
              simp only [Function.comp_apply, hy, eDom, finSumFinEquiv_apply_left, Fin.val_castAdd]
              exact (y _).2
            simp only [hcond1, ↓reduceIte]
            have hidx_eq : coordsIndex a.1 (fun j : Fin (v.arity idx) =>
                ((eDom ∘ x) (Fin.cast har j) : ℕ)) = tupleIndex y := by
              have heq : (fun j : Fin (v.arity idx) => ((eDom ∘ x) (Fin.cast har j) : ℕ)) =
                  (fun j : Fin (v.arity idx) => (y (Fin.cast har j) : ℕ)) := by
                ext j; simp [eDom, hy]
              rw [heq, coordsIndex_eq_tupleIndex (fun j => y (Fin.cast har j))]
              exact tupleIndex_comp_cast har y
            rw [hidx_eq]
            have htab : (a.2.getD (idx : ℕ) []).getD (tupleIndex y) false = true ↔
                (v.decode a).RelMap r y := by
              change _ ↔ (v.table a ⟨n, r⟩).getD (tupleIndex y) false = true
              rfl
            rw [htab]
            constructor
            · intro hrel; exact .inl ⟨y, funext hy, hrel⟩
            · rintro (⟨y', hy', hrel⟩ | ⟨z', hz', _⟩)
              · have : y' = y :=
                  funext fun j => Sum.inl_injective ((congrFun hy' j).symm.trans (hy j))
                rwa [← this]
              · exfalso
                have := (congrFun hz' ⟨0, hpos_n⟩).symm.trans (hy ⟨0, hpos_n⟩)
                exact Sum.inr_ne_inl this
          · by_cases hAllR : ∀ j : Fin n, ∃ z : Fin d, x j = Sum.inr z
            · choose z hz using hAllR
              have hcond1 : ((List.finRange (v.arity idx)).all fun j =>
                  decide (((eDom ∘ x) (Fin.cast har j) : ℕ) < a.1)) = false := by
                rw [Bool.eq_false_iff]; intro hall
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
                  true_implies] at hall
                have hlt0 := hall (Fin.cast har.symm ⟨0, hpos_n⟩)
                have hce : Fin.cast har (Fin.cast har.symm ⟨0, hpos_n⟩) = ⟨0, hpos_n⟩ := rfl
                rw [hce] at hlt0
                simp only [Function.comp_apply, hz, eDom, finSumFinEquiv_apply_right,
                  Fin.val_natAdd] at hlt0
                omega
              have hcond2 : ((List.finRange (v.arity idx)).all fun j =>
                  decide (a.1 ≤ ((eDom ∘ x) (Fin.cast har j) : ℕ))) = true := by
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
                intro j
                simp only [Function.comp_apply, hz, eDom, finSumFinEquiv_apply_right,
                  Fin.val_natAdd]
                omega
              simp only [hcond1, Bool.false_eq_true, ↓reduceIte, hcond2]
              have hsub : ∀ j : Fin (v.arity idx),
                  ((eDom ∘ x) (Fin.cast har j) : ℕ) - a.1 < d := fun j => by
                simp only [Function.comp_apply, hz, eDom, finSumFinEquiv_apply_right,
                  Fin.val_natAdd, Nat.add_sub_cancel_left]
                exact (z _).2
              rw [dite_eq_left_of_eq_true (eq_true hsub), decide_eq_true_eq]
              have hrel_cast : sD.RelMap (v.symbol idx).2
                  (fun j => ⟨((eDom ∘ x) (Fin.cast har j) : ℕ) - a.1, hsub j⟩) ↔
                  sD.RelMap r z := by
                have hcast_rel : ∀ (s : Σ k, L.Relations k) (h1 : s.1 = n) (h2 : s = ⟨n, r⟩)
                    (g : Fin s.1 → Fin d), g = z ∘ Fin.cast h1 →
                    (sD.RelMap s.2 g ↔ sD.RelMap r z) := by
                  rintro _ _ rfl g rfl; rfl
                exact hcast_rel (v.symbol idx) har hsym _ (by ext j; simp [eDom, hz]; rfl)
              rw [hrel_cast]
              constructor
              · intro hrel; exact .inr ⟨z, funext hz, hrel⟩
              · rintro (⟨y', hy', _⟩ | ⟨z', hz', hrel⟩)
                · exfalso
                  have := (congrFun hy' ⟨0, hpos_n⟩).symm.trans (hz ⟨0, hpos_n⟩)
                  exact Sum.inl_ne_inr this
                · have : z' = z :=
                    funext fun j => Sum.inr_injective ((congrFun hz' j).symm.trans (hz j))
                  rwa [← this]
            · have hcond1 : ((List.finRange (v.arity idx)).all fun j =>
                  decide (((eDom ∘ x) (Fin.cast har j) : ℕ) < a.1)) = false := by
                rw [Bool.eq_false_iff]; intro hall
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
                  true_implies] at hall
                refine hAllL fun j => ?_
                have hltj := hall (Fin.cast har.symm j)
                have hce : Fin.cast har (Fin.cast har.symm j) = j := rfl
                rw [hce] at hltj
                cases hxj : x j with
                | inl y => exact ⟨y, rfl⟩
                | inr z =>
                  simp only [Function.comp_apply, hxj, eDom, finSumFinEquiv_apply_right,
                    Fin.val_natAdd] at hltj
                  omega
              have hcond2 : ((List.finRange (v.arity idx)).all fun j =>
                  decide (a.1 ≤ ((eDom ∘ x) (Fin.cast har j) : ℕ))) = false := by
                rw [Bool.eq_false_iff]; intro hall
                simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq,
                  true_implies] at hall
                refine hAllR fun j => ?_
                have hgej := hall (Fin.cast har.symm j)
                have hce : Fin.cast har (Fin.cast har.symm j) = j := rfl
                rw [hce] at hgej
                cases hxj : x j with
                | inr z => exact ⟨z, rfl⟩
                | inl y =>
                  simp only [Function.comp_apply, hxj, eDom, finSumFinEquiv_apply_left,
                    Fin.val_castAdd] at hgej
                  omega
              simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte, false_iff]
              rintro (⟨y', hy', _⟩ | ⟨z', hz', _⟩)
              · exact hAllL fun j => ⟨y' j, congrFun hy' j⟩
              · exact hAllR fun j => ⟨z' j, congrFun hz' j⟩ }
    refine ⟨fun ⟨_, hΦ⟩ => ⟨hwf_out, ?_⟩, fun ⟨_, hΨ⟩ => ⟨hwf, ?_⟩⟩
    · have hdisj : @Sentence.Realize L Ψ (Fin a.1 ⊕ Fin d) sDisj := (hiff (Fin a.1)).mp hΦ
      rw [← @Sentence.realize_toESO L Ψ _ sDisj] at hdisj
      exact (@Sentence.realize_toESO L Ψ _ sOut).mp (Ψ.toESO.realize_of_equiv eIso hdisj)
    · have hdisj : @Sentence.Realize L Ψ (Fin a.1 ⊕ Fin d) sDisj := by
        have hΨ' : @Sentence.Realize L Ψ (Fin (a.1 + d)) sOut := hΨ
        rw [← @Sentence.realize_toESO L Ψ _ sOut] at hΨ'
        exact (@Sentence.realize_toESO L Ψ _ sDisj).mp (Ψ.toESO.realize_of_equiv eIso.symm hΨ')
      exact (hiff (Fin a.1)).mpr hdisj
  · have hcheck : v.checkShape a = false := Bool.eq_false_iff.mpr fun h =>
      hwf ((v.checkShape_eq_true_iff a).mp h)
    have hred_eq : red a = badEnc := by simp [red, hcheck]
    rw [hred_eq]
    have hbad : ¬ v.WellFormed badEnc := fun ⟨hlen, _⟩ => by
      simp [badEnc] at hlen
    exact ⟨fun ⟨h, _⟩ => (hwf h).elim, fun ⟨h, _⟩ => (hbad h).elim⟩

/-- **Bodirsky–Knäuer–Starke Dichotomy Reduction (CiE 2020)**: Over a positive-arity relational
vocabulary `v`, the `P` vs `NP`-complete dichotomy holds for all positive-arity `GMSNP` sentences
if and only if it holds for all connected positive-arity `GMSNP` sentences. -/
theorem gmsnp_dichotomy_iff_connected (hL : IsPositiveRelational L) (v : Vocabulary L) :
    let _ : L.IsRelational := hL.1
    (∀ Φ : Sentence L, Φ.IsGMSNP → Φ.HasPositiveArity →
      Φ.sat v ∈ P encStructure ∨ NPComplete encStructure (Φ.sat v)) ↔
    (∀ Φ : Sentence L, Φ.IsGMSNP → Φ.HasPositiveArity → Φ.IsConnected →
      Φ.sat v ∈ P encStructure ∨ NPComplete encStructure (Φ.sat v)) := by
  let _ : L.IsRelational := hL.1
  refine ⟨fun h Φ hG hpos _ => h Φ hG hpos, fun hconn Φ hG hpos => ?_⟩
  obtain ⟨parts, hparts, hiff⟩ := exists_connected_disj_of_gmsnp.{u, v, 0} hL Φ hG hpos
  let Cov (I : List (Sentence L)) : Prop :=
    (∀ Ψ ∈ I, Ψ ∈ parts) ∧
    ∀ (M : Type) [L.Structure M] [Finite M], Φ.Realize M ↔ ∃ Ψ ∈ I, Ψ.Realize M
  have hex : ∃ n, ∃ I : List (Sentence L), I.length = n ∧ Cov I :=
    ⟨parts.length, parts, rfl, fun _ h => h, fun M _ _ => hiff M⟩
  classical
  let n₀ := Nat.find hex
  obtain ⟨I, hI_len, hI_sub, hI_cov⟩ := Nat.find_spec hex
  -- Case split: either all `Ψ ∈ I` are in `P`, or some `Ψ₀ ∈ I` is `NPComplete`.
  by_cases hallP : ∀ Ψ ∈ I, Ψ.sat v ∈ P encStructure
  · left
    -- Finite union of languages in `P` is in `P`.
    have hunion : ∀ (l : List (Sentence L)),
        (∀ Ψ ∈ l, Ψ.sat v ∈ P encStructure) →
        {a : EncodedStructure | ∃ Ψ ∈ l, a ∈ Ψ.sat v} ∈ P encStructure := by
      intro l
      induction l with
      | nil =>
        intro _
        simpa using empty_mem_P (enc := encStructure)
      | cons Ψ rest ih =>
        intro hl
        obtain ⟨f₁, hf₁, hA₁⟩ := mem_P.mp (hl Ψ (by simp))
        obtain ⟨f₂, hf₂, hA₂⟩ := mem_P.mp (ih fun χ hχ => hl χ (List.mem_cons_of_mem _ hχ))
        refine mem_P.mpr ⟨fun a => f₁ a || f₂ a, by fun_prop, fun a => ?_⟩
        simp only [Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Bool.or_eq_true, ← hA₁,
          ← hA₂]
    have heq : Φ.sat v = {a : EncodedStructure | ∃ Ψ ∈ I, a ∈ Ψ.sat v} := by
      ext a
      simp only [Sentence.mem_sat_iff, Set.mem_ofPred_eq]
      constructor
      · intro ⟨hwf, hΦ⟩
        let _ : L.Structure (Fin a.1) := v.decode a
        obtain ⟨Ψ, hΨ, hΨa⟩ := (hI_cov (Fin a.1)).mp hΦ
        exact ⟨Ψ, hΨ, hwf, hΨa⟩
      · rintro ⟨Ψ, hΨ, hwf, hΨa⟩
        let _ : L.Structure (Fin a.1) := v.decode a
        exact ⟨hwf, (hI_cov (Fin a.1)).mpr ⟨Ψ, hΨ, hΨa⟩⟩
    rw [heq]
    exact hunion I hallP
  · right
    push Not at hallP
    obtain ⟨Ψ₀, hΨ₀_mem, hΨ₀_notP⟩ := hallP
    have hΨ₀_parts := hparts Ψ₀ (hI_sub Ψ₀ hΨ₀_mem)
    have hΨ₀_npc : NPComplete encStructure (Ψ₀.sat v) :=
      (hconn Ψ₀ hΨ₀_parts.1 hΨ₀_parts.2.2 hΨ₀_parts.2.1).resolve_left hΨ₀_notP
    -- By minimality of `I.length`, removing `Ψ₀` fails to cover `SAT(Φ)`, so there exists a
    -- finite structure `D` satisfying `Ψ₀` and falsifying all other `χ ∈ I`.
    have hnot_cov_erase : ¬ Cov (I.erase Ψ₀) := by
      intro hcov'
      have hlt : (I.erase Ψ₀).length < n₀ := by
        dsimp only [n₀]
        rw [List.length_erase_of_mem hΨ₀_mem, ← hI_len]
        have := List.length_pos_of_mem hΨ₀_mem
        omega
      exact Nat.find_min hex hlt ⟨I.erase Ψ₀, rfl, hcov'⟩
    have hexD : ∃ (M : Type) (_ : L.Structure M) (_ : Finite M),
        Ψ₀.Realize M ∧ ∀ χ ∈ I.erase Ψ₀, ¬ χ.Realize M := by
      by_contra hnoD
      push Not at hnoD
      refine hnot_cov_erase ⟨fun χ hχ => hI_sub χ (List.mem_of_mem_erase hχ), fun M _ _ => ?_⟩
      rw [hI_cov M]
      constructor
      · rintro ⟨χ, hχ, hχM⟩
        by_cases heq : χ = Ψ₀
        · subst heq; exact hnoD M inferInstance inferInstance hχM
        · exact ⟨χ, (List.mem_erase_of_ne heq).mpr hχ, hχM⟩
      · rintro ⟨χ, hχ, hχM⟩
        exact ⟨χ, List.mem_of_mem_erase hχ, hχM⟩
    obtain ⟨D, sD, fD, hD_Ψ₀, hD_others⟩ := hexD
    let _ := sD; let _ := fD
    let _ : Fintype D := Fintype.ofFinite D
    let d := Fintype.card D
    let eD : D ≃ Fin d := Fintype.equivFin D
    let sD_fin : L.Structure (Fin d) :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun r x => sD.RelMap r (eD.symm ∘ x) }
    let isoD : @FirstOrder.Language.Equiv L D (Fin d) sD sD_fin :=
      { toEquiv := eD
        map_fun' := fun f => isEmptyElim f
        map_rel' := fun r x => by
          change sD.RelMap r (eD.symm ∘ (eD ∘ x)) ↔ _; simp [Function.comp_def] }
    have hDfin_Ψ₀ : @Sentence.Realize L Ψ₀ (Fin d) sD_fin := by
      rw [← @Sentence.realize_toESO L Ψ₀ _ sD] at hD_Ψ₀
      exact (@Sentence.realize_toESO L Ψ₀ _ sD_fin).mp (Ψ₀.toESO.realize_of_equiv isoD hD_Ψ₀)
    have hDfin_others : ∀ χ ∈ I.erase Ψ₀, ¬ @Sentence.Realize L χ (Fin d) sD_fin := by
      intro χ hχ hreal
      rw [← @Sentence.realize_toESO L χ _ sD_fin] at hreal
      exact hD_others χ hχ
        ((@Sentence.realize_toESO L χ _ sD).mp (χ.toESO.realize_of_equiv isoD.symm hreal))
    have hred : PolyTimeReducible encStructure encStructure (Ψ₀.sat v) (Φ.sat v) := by
      refine polyTimeReducible_disjointUnion_fixed hL sD_fin fun M _ _ => ?_
      let _ : L.Structure (Fin d) := sD_fin
      let _ : L.Structure (M ⊕ Fin d) := disjointUnionStructure
      constructor
      · intro hM
        rw [hI_cov (M ⊕ Fin d)]
        exact ⟨Ψ₀, hΨ₀_mem, realize_disjointUnion hL hΨ₀_parts.1 hΨ₀_parts.2.2 hΨ₀_parts.2.1
          hM hDfin_Ψ₀⟩
      · intro hMD
        obtain ⟨χ, hχ, hχMD⟩ := (hI_cov (M ⊕ Fin d)).mp hMD
        have hGχ := (hparts χ (hI_sub χ hχ)).1
        by_cases heq : χ = Ψ₀
        · subst heq
          exact realize_of_hom hGχ.1 hGχ.2.1 disjointUnionInl hχMD
        · exfalso
          exact hDfin_others χ ((List.mem_erase_of_ne heq).mpr hχ)
            (realize_of_hom hGχ.1 hGχ.2.1 disjointUnionInr hχMD)
    exact ⟨Φ.sat_mem_NP v, hΨ₀_npc.2.trans hred⟩

end PaperLib.Logic.SNP.Sentence

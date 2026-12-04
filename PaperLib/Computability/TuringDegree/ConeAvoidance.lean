module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.JumpInversion
public import PaperLib.Computability.TuringDegree.KleenePost
public import Mathlib.Order.UpperLower.Basic
public import TauCeti.Computability.SingleOracle.Evaln

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Countable-Ideal Cone Avoidance and Countable Intersections of Finitely Generated Upper Sets

This module develops Spector-style countable-ideal cone avoidance for Turing degrees and applies it
via König's Lemma to countable intersections of finitely generated upward-closed sets of Turing
degrees (the degree-theoretic core of Bazhenov–Kalimullin–Yamaleev 2016, Theorem 3.1):

- **Countable-ideal cone avoidance (`TuringDegree.exists_isTotal_forall_le_and_not_le`)**: given any
  sequence `(c_i)_{i ∈ ℕ}` of total Turing degrees and any Turing degree `d` not bounded by any
  finite join `⨆ i < n, c_i`, finite-extension diagonalization constructs a total Turing degree `u`
  with `∀ i, c_i ≤ u` and `¬ d ≤ u`.
- **Finitely generated upward-closed sets (`TuringDegree.IsFinitelyGenerated`)**: an upward-closed
  set `Z : Set TuringDegree` is finitely generated if `Z = ⋃ d ∈ X, Set.Ici d` for a finite
  `X : Finset TuringDegree`. When every member of `Z` bounds a total member of `Z`, finite
  generation admits a finite set of total generators.
- **Countable intersections (`TuringDegree.exists_not_isFinitelyGenerated_of_iInter_eq`)**: if
  `(Z_i)_{i ∈ ℕ}` is a countable family of total-witnessed sets whose intersection equals
  `Set.Ici d` (or agrees with `Set.Ici d` on total degrees) while every finite intersection
  `⋂ i < n, Z_i` contains a degree not computing `d`, then some `Z_i` fails to be finitely
  generated.

## Main declarations

- `Set.joinPrefix`, `Set.ofSet_joinPrefix_eq_sup`: finite prefix parity joins and identification
  with finite degree suprema.
- `Set.exists_forall_cantorColumn_turingEquivalent_and_not_turingReducible`,
  `TuringDegree.exists_isTotal_forall_le_and_not_le`,
  `TuringDegree.exists_isTotal_forall_le_and_not_le_of_monotone`: Spector-style countable-ideal
  cone avoidance.
- `TuringDegree.IsGeneratedBy`, `TuringDegree.IsFinitelyGenerated`,
  `TuringDegree.IsFinitelyGenerated.exists_finset_isTotal`: finite generation of upward-closed
  sets of Turing degrees and reduction to total generators.
- `TuringDegree.exists_not_isFinitelyGenerated_of_iInter_eq`,
  `TuringDegree.exists_not_isFinitelyGenerated_of_iInter_inter_isTotal_eq`: König's-Lemma +
  cone-avoidance criteria for non-finitely-generated members of infinite intersections.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace Set

/-- The finite prefix join `⨁_{i < n} C_i := {⟨i, x⟩ | i < n ∧ x ∈ C i}` of a sequence
`C : ℕ → Set ℕ`. -/
def joinPrefix (C : ℕ → Set ℕ) (n : ℕ) : Set ℕ :=
  {z : ℕ | z.unpair.1 < n ∧ z.unpair.2 ∈ C z.unpair.1}

/-- Definitional unfolding of `Set.joinPrefix`. -/
theorem joinPrefix_def (C : ℕ → Set ℕ) (n : ℕ) :
    joinPrefix C n = {z : ℕ | z.unpair.1 < n ∧ z.unpair.2 ∈ C z.unpair.1} := (rfl)

@[simp, grind =]
theorem mem_joinPrefix {C : ℕ → Set ℕ} {n z : ℕ} :
    z ∈ joinPrefix C n ↔ z.unpair.1 < n ∧ z.unpair.2 ∈ C z.unpair.1 := Iff.rfl

@[grind =]
theorem pair_mem_joinPrefix {C : ℕ → Set ℕ} {n i x : ℕ} :
    Nat.pair i x ∈ joinPrefix C n ↔ i < n ∧ x ∈ C i := by simp

@[simp]
theorem joinPrefix_zero (C : ℕ → Set ℕ) : joinPrefix C 0 = ∅ := by
  ext z; simp

theorem oneOneReducible_of_lt_joinPrefix {C : ℕ → Set ℕ} {n i : ℕ} (hi : i < n) :
    OneOneReducible (· ∈ C i) (· ∈ joinPrefix C n) :=
  ⟨Nat.pair i, (Primrec₂.natPair.comp (Primrec.const i) Primrec.id).to_comp,
    fun _ _ h ↦ (Nat.pair_eq_pair.mp h).2, fun x ↦ by simp [hi]⟩

theorem turingReducible_of_lt_joinPrefix {C : ℕ → Set ℕ} {n i : ℕ} (hi : i < n) :
    (C i).oracle ≤ᵀ (joinPrefix C n).oracle :=
  (oneOneReducible_of_lt_joinPrefix hi).to_many_one.turingReducible_oracle

theorem joinPrefix_succ_turingEquivalent (C : ℕ → Set ℕ) (n : ℕ) :
    (joinPrefix C (n + 1)).oracle ≡ᵀ ((joinPrefix C n).turingJoin (C n)).oracle := by
  classical
  refine ⟨?_, ?_⟩
  · rw [turingReducible_iff_computableIn_indicator]
    have hmem : ComputableIn {((joinPrefix C n).turingJoin (C n)).oracle}
        fun z : ℕ ↦
          if z.unpair.1 < n then ((joinPrefix C n).turingJoin (C n)).indicator 1 (2 * z)
          else if z.unpair.1 = n then ((joinPrefix C n).turingJoin (C n)).indicator 1
            (2 * z.unpair.2 + 1)
          else 0 := by
      have hJ := ((joinPrefix C n).turingJoin (C n)).computableIn_indicator
      have h1 : ComputableIn {((joinPrefix C n).turingJoin (C n)).oracle}
          fun z : ℕ ↦ ((joinPrefix C n).turingJoin (C n)).indicator 1 (2 * z) :=
        hJ.comp (Primrec.nat_double.to_comp.computableIn)
      have h2 : ComputableIn {((joinPrefix C n).turingJoin (C n)).oracle}
          fun z : ℕ ↦ ((joinPrefix C n).turingJoin (C n)).indicator 1 (2 * z.unpair.2 + 1) :=
        hJ.comp
          (Primrec.nat_double_succ.comp (Primrec.snd.comp Primrec.unpair)).to_comp.computableIn
      have hb1 : Computable fun z : ℕ ↦ decide (z.unpair.1 < n) :=
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const n)).decide.to_comp
      have hb2 : Computable fun z : ℕ ↦ decide (z.unpair.1 = n) :=
        (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const n)).decide.to_comp
      have hc : ComputableIn {((joinPrefix C n).turingJoin (C n)).oracle}
          fun z : ℕ ↦ bif decide (z.unpair.1 < n) then
            ((joinPrefix C n).turingJoin (C n)).indicator 1 (2 * z)
          else bif decide (z.unpair.1 = n) then
            ((joinPrefix C n).turingJoin (C n)).indicator 1 (2 * z.unpair.2 + 1)
          else 0 :=
        (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
          (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))).computableIn.comp
          (hb1.computableIn.pair (h1.pair (hb2.computableIn.pair h2)))
      refine hc.of_eq fun z ↦ ?_
      by_cases hlt : z.unpair.1 < n <;> by_cases heq : z.unpair.1 = n <;> simp [hlt, heq]
    refine hmem.of_eq fun z ↦ ?_
    rcases lt_trichotomy z.unpair.1 n with hlt | heq | hgt
    · have hne : z.unpair.1 ≠ n := hlt.ne
      by_cases hz : z.unpair.2 ∈ C z.unpair.1 <;>
        simp [hlt, show z.unpair.1 < n + 1 by omega, hz, Set.mem_turingJoin]
    · by_cases hz : z.unpair.2 ∈ C n <;>
        simp [heq, show n < n + 1 by omega, hz]
    · simp [show ¬ z.unpair.1 < n by omega, show z.unpair.1 ≠ n by omega,
        show ¬ z.unpair.1 < n + 1 by omega]
  · refine (Set.oracle_turingJoin_turingReducible_iff.mpr
        ⟨?_, turingReducible_of_lt_joinPrefix (Nat.lt_succ_self n)⟩)
    rw [turingReducible_iff_computableIn_indicator]
    have hJP := (joinPrefix C (n + 1)).computableIn_indicator
    have hb : Computable fun z : ℕ ↦ decide (z.unpair.1 < n) :=
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const n)).decide.to_comp
    have hc : ComputableIn {(joinPrefix C (n + 1)).oracle}
        fun z : ℕ ↦ bif decide (z.unpair.1 < n) then (joinPrefix C (n + 1)).indicator 1 z else 0 :=
      (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).computableIn.comp
        (hb.computableIn.pair (hJP.pair (ComputableIn.const 0)))
    refine hc.of_eq fun z ↦ ?_
    by_cases hlt : z.unpair.1 < n
    · by_cases hz : z.unpair.2 ∈ C z.unpair.1 <;>
        simp [hlt, show z.unpair.1 < n + 1 by omega, hz]
    · simp [hlt]

theorem ofSet_joinPrefix_eq_sup (C : ℕ → Set ℕ) (n : ℕ) :
    TuringDegree.ofSet (joinPrefix C n) =
      (Finset.range n).sup fun i ↦ TuringDegree.ofSet (C i) := by
  induction n with
  | zero => simp [TuringDegree.ofSet_empty]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.sup_insert, sup_comm, ← ih,
      TuringDegree.ofSet_sup_ofSet]
    exact TuringDegree.ofSet_eq_ofSet_iff.mpr (joinPrefix_succ_turingEquivalent C n)

end Set

/-! ### Spector-style countable-ideal cone avoidance -/

namespace TuringDegree.ConeAvoidance

private def isAdmExt (C : ℕ → Set ℕ) (s : ℕ) (σ τ : List Bool) : Prop :=
  σ <+: τ ∧ ∀ z, σ.length ≤ z → z < τ.length → z.unpair.1 < s →
    (τ[z]? = some true ↔ z.unpair.2 ∈ C z.unpair.1)

private def isAdmPrefix (C : ℕ → Set ℕ) (s : ℕ) (σ : List Bool) (X : Set ℕ) : Prop :=
  Set.ExtendsOraclePrefix σ X ∧
    ∀ z, σ.length ≤ z → z.unpair.1 < s → (z ∈ X ↔ z.unpair.2 ∈ C z.unpair.1)

private theorem isAdmExt_of_extends {C : ℕ → Set ℕ} {s : ℕ} {σ : List Bool} {X : Set ℕ}
    (hX : isAdmPrefix C s σ X) {L : ℕ} (hL : σ.length ≤ L) :
    isAdmExt C s σ (X.oraclePrefix L) := by
  refine ⟨hX.1.isPrefix_oraclePrefix hL, fun z hz₁ hz₂ hzs ↦ ?_⟩
  rw [Set.length_oraclePrefix] at hz₂
  rw [List.getElem?_eq_getElem (by simpa using hz₂), Set.getElem_oraclePrefix,
    Option.some.injEq, Set.memBool_eq_true_iff]
  exact hX.2 z hz₁ hzs

private theorem isAdmExt_append_bit {C : ℕ → Set ℕ} (s : ℕ) (τ : List Bool)
    (b : Bool) (hb : τ.length.unpair.1 < s → (b = true ↔ τ.length.unpair.2 ∈ C τ.length.unpair.1))
    {σ : List Bool} (hτ : isAdmExt C s σ τ) :
    isAdmExt C s σ (τ ++ [b]) := by
  refine ⟨hτ.1.trans (List.prefix_append _ _), fun z hz₁ hz₂ hzs ↦ ?_⟩
  rw [List.length_append, List.length_singleton] at hz₂
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hz₂) with hlt | rfl
  · rw [List.getElem?_append_left hlt]
    exact hτ.2 z hz₁ hlt hzs
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq]
    exact hb hzs

private noncomputable def padOneAdm (C : ℕ → Set ℕ) (s : ℕ) (τ : List Bool) : List Bool := by
  classical
  exact τ ++ [decide (τ.length.unpair.1 < s ∧ τ.length.unpair.2 ∈ C τ.length.unpair.1)]

private theorem isAdmExt_padOneAdm (C : ℕ → Set ℕ) (s : ℕ) {σ τ : List Bool}
    (hτ : isAdmExt C s σ τ) : isAdmExt C s σ (padOneAdm C s τ) := by
  classical
  refine isAdmExt_append_bit s τ _ (fun hzs ↦ ?_) hτ
  simp [hzs]

private theorem length_lt_length_padOneAdm (C : ℕ → Set ℕ) (s : ℕ) (τ : List Bool) :
    τ.length < (padOneAdm C s τ).length := by
  simp [padOneAdm]

private theorem computableIn_isAdmExt (C : ℕ → Set ℕ) (s : ℕ) (σ : List Bool) :
    ComputableIn {(Set.joinPrefix C s).oracle}
      (fun τ : List Bool ↦ @decide (isAdmExt C s σ τ) (Classical.propDecidable _)) := by
  classical
  have hpref : Computable fun τ : List Bool ↦ decide (σ <+: τ) := by
    have hp : PrimrecPred (fun τ : List Bool ↦ σ <+: τ) :=
      (Primrec.eq.comp (Primrec.const σ)
        (Primrec.list_take.comp (Primrec.const σ.length) Primrec.id)).of_eq fun τ ↦ by
        simp [List.prefix_iff_eq_take]
    exact hp.decide.to_comp
  let J := Set.joinPrefix C s
  have hJ : ComputableIn {J.oracle} (fun n : ℕ ↦ (List.range n).map (J.indicator (1 : ℕ → ℕ))) :=
    (ComputableIn₂.list_range_map (f := fun (_ : Unit) n ↦ J.indicator (1 : ℕ → ℕ) n)
      (J.computableIn_indicator.comp ComputableIn.snd)).comp
      ((ComputableIn.const ()).pair ComputableIn.id)
  let checkCoord : List Bool → List ℕ → Bool := fun τ js ↦
    (List.range τ.length).all fun z ↦
      !(decide (σ.length ≤ z) && decide (z.unpair.1 < s)) ||
        (τ[z]?.getD false == (js[z]?.getD 0 == 1))
  have hcheck : Primrec₂ checkCoord := by
    have hdom : Primrec₂ fun (_ : List Bool × List ℕ) (z : ℕ) ↦
        decide (σ.length ≤ z) && decide (z.unpair.1 < s) :=
      Primrec.and.comp
        ((Primrec.nat_le.comp (Primrec.const σ.length) Primrec.snd).decide)
        ((Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
          (Primrec.const s)).decide)
    have hbit : Primrec₂ fun (p : List Bool × List ℕ) (z : ℕ) ↦
        (p.1[z]?.getD false == (p.2[z]?.getD 0 == 1)) :=
      Primrec.beq.comp
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
          (Primrec.const false))
        (Primrec.beq.comp
          (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
            (Primrec.const 0))
          (Primrec.const 1))
    have hpred : Primrec₂ fun (p : List Bool × List ℕ) (z : ℕ) ↦
        !(decide (σ.length ≤ z) && decide (z.unpair.1 < s)) ||
          (p.1[z]?.getD false == (p.2[z]?.getD 0 == 1)) :=
      Primrec.or.comp (Primrec.not.comp hdom) hbit
    have hall : Primrec fun q : (List Bool × List ℕ) × List ℕ ↦
        q.2.all (fun z ↦ !(decide (σ.length ≤ z) && decide (z.unpair.1 < s)) ||
          (q.1.1[z]?.getD false == (q.1.2[z]?.getD 0 == 1))) := by
      have hmap : Primrec fun q : (List Bool × List ℕ) × List ℕ ↦
          q.2.map (fun z ↦ !(decide (σ.length ≤ z) && decide (z.unpair.1 < s)) ||
            (q.1.1[z]?.getD false == (q.1.2[z]?.getD 0 == 1))) :=
        Primrec.list_map Primrec.snd (hpred.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact (Primrec.list_foldr hmap (Primrec.const true)
        (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
        ).of_eq fun q ↦ by
          induction q.2 with
          | nil => rfl
          | cons a t ih =>
            simp only [List.map_cons, List.foldr_cons, List.all_cons]
            rw [← ih]
    exact (hall.comp (Primrec.id.pair
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)))).to₂
  have hcomp : ComputableIn {J.oracle} fun τ : List Bool ↦
      decide (σ <+: τ) && checkCoord τ ((List.range τ.length).map (J.indicator (1 : ℕ → ℕ))) :=
    ComputableIn.comp Primrec.and.computableIn
      (hpref.computableIn.pair
        (hcheck.computableIn.comp
          (ComputableIn.id.pair (hJ.comp Primrec.list_length.computableIn))))
  refine hcomp.of_eq fun τ ↦ ?_
  dsimp only
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Bool.and_eq_true, decide_eq_true_iff, checkCoord, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_le, not_lt, beq_iff_eq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h z h1 h2 hzs
    have hz : z < τ.length := h2
    have hget : ((List.range τ.length).map (J.indicator (1 : ℕ → ℕ)))[z]?.getD 0 =
        J.indicator (1 : ℕ → ℕ) z := by
      rw [List.getElem?_map, List.getElem?_range hz]; rfl
    have hτ : τ[z]?.getD false = true ↔ τ[z]? = some true := by
      cases τ[z]? <;> simp
    have hJmem : (J.indicator (1 : ℕ → ℕ) z == 1) = true ↔ z.unpair.2 ∈ C z.unpair.1 := by
      rw [beq_iff_eq]
      by_cases hm : z ∈ J
      · have hm' : z.unpair.2 ∈ C z.unpair.1 := (Set.mem_joinPrefix.mp hm).2
        simp [hm, hm']
      · have hm' : z.unpair.2 ∉ C z.unpair.1 := fun hc ↦ hm ⟨hzs, hc⟩
        simp [hm, hm']
    rcases h z hz with (hlt | hge) | heq
    · exact absurd hlt (not_lt.mpr h1)
    · exact absurd hge (not_le.mpr hzs)
    · rw [← hτ, heq, hget, hJmem]
  · intro h z hz
    by_cases h1 : σ.length ≤ z
    · by_cases h2 : z.unpair.1 < s
      · right
        have hget : ((List.range τ.length).map (J.indicator (1 : ℕ → ℕ)))[z]?.getD 0 =
            J.indicator (1 : ℕ → ℕ) z := by
          rw [List.getElem?_map, List.getElem?_range hz]; rfl
        have hτ : τ[z]?.getD false = true ↔ τ[z]? = some true := by
          cases τ[z]? <;> simp
        have hJmem : (J.indicator (1 : ℕ → ℕ) z == 1) = true ↔ z.unpair.2 ∈ C z.unpair.1 := by
          rw [beq_iff_eq]
          by_cases hm : z ∈ J
          · have hm' : z.unpair.2 ∈ C z.unpair.1 := (Set.mem_joinPrefix.mp hm).2
            simp [hm, hm']
          · have hm' : z.unpair.2 ∉ C z.unpair.1 := fun hc ↦ hm ⟨h2, hc⟩
            simp [hm, hm']
        rw [hget, Bool.eq_iff_iff, hτ, hJmem]
        exact h z h1 hz h2
      · exact Or.inl (Or.inr (not_lt.mp h2))
    · exact Or.inl (Or.inl (not_le.mp h1))

private noncomputable def stageCond (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) (σ : List Bool) :
    Prop :=
  ∃ (x p : ℕ), isAdmExt C s σ (List.ofNatBool p.unpair.1) ∧
    ∃ h, Code.evaln (fun z ↦ ((List.ofNatBool p.unpair.1).map Bool.toNat)[z]?)
      p.unpair.2 (ofNat Code s) x = some h ∧ h.output ∉ g x

private noncomputable def chooseExt (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) (σ : List Bool) :
    List Bool := by
  classical
  exact if hex : stageCond C g s σ then
    List.ofNatBool (Nat.find (Nat.find_spec hex)).unpair.1
  else σ

private theorem isAdmExt_chooseExt (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) (σ : List Bool) :
    isAdmExt C s σ (chooseExt C g s σ) := by
  classical
  dsimp only [chooseExt]
  split_ifs with hex
  · exact (Nat.find_spec (Nat.find_spec hex)).1
  · exact ⟨List.prefix_rfl, fun z h1 h2 ↦ absurd h1 (not_le.mpr h2)⟩

private theorem chooseExt_spec_of_stageCond {C : ℕ → Set ℕ} {g : ℕ →. ℕ} {s : ℕ} {σ : List Bool}
    (hex : stageCond C g s σ) :
    ∃ (x p : ℕ) (h : Code.Halt),
      chooseExt C g s σ = List.ofNatBool p.unpair.1 ∧
        Code.evaln (fun z ↦ ((chooseExt C g s σ).map Bool.toNat)[z]?)
          p.unpair.2 (ofNat Code s) x = some h ∧ h.output ∉ g x := by
  classical
  let x := Nat.find hex
  let p := Nat.find (Nat.find_spec hex)
  obtain ⟨_, h, heval, hnotin⟩ := Nat.find_spec (Nat.find_spec hex)
  have hch : chooseExt C g s σ = List.ofNatBool p.unpair.1 :=
    dite_eq_iff.mpr (Or.inl ⟨hex, rfl⟩)
  exact ⟨x, p, h, hch, by rw [hch]; exact heval, hnotin⟩

private noncomputable def stageAux (C : ℕ → Set ℕ) (g : ℕ →. ℕ) : ℕ → List Bool
  | 0 => []
  | s + 1 => padOneAdm C s (chooseExt C g s (stageAux C g s))

private theorem stageAux_prefix_succ (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) :
    stageAux C g s <+: stageAux C g (s + 1) ∧
      (stageAux C g s).length < (stageAux C g (s + 1)).length ∧
      isAdmExt C s (stageAux C g s) (stageAux C g (s + 1)) := by
  have hch := isAdmExt_chooseExt C g s (stageAux C g s)
  have hpad := isAdmExt_padOneAdm C s hch
  exact ⟨hpad.1, hch.1.length_le.trans_lt (length_lt_length_padOneAdm C s _), hpad⟩

private theorem stageAux_prefix_of_le (C : ℕ → Set ℕ) (g : ℕ →. ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    stageAux C g s₁ <+: stageAux C g s₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact List.prefix_rfl
  | succ d ih => exact ih.trans (stageAux_prefix_succ C g (s₁ + d)).1

private theorem le_length_stageAux (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) :
    s ≤ (stageAux C g s).length := by
  induction s with
  | zero => simp
  | succ s ih => exact Nat.succ_le_of_lt (ih.trans_lt (stageAux_prefix_succ C g s).2.1)

private noncomputable def limitAvoidSet (C : ℕ → Set ℕ) (g : ℕ →. ℕ) : Set ℕ :=
  {z : ℕ | (stageAux C g (z + 1))[z]? = some true}

private theorem getElem?_stageAux_eq_some_true_iff (C : ℕ → Set ℕ) (g : ℕ →. ℕ) {s z : ℕ}
    (hz : z < (stageAux C g s).length) :
    (stageAux C g s)[z]? = some true ↔ z ∈ limitAvoidSet C g := by
  have hz1 : z < (stageAux C g (z + 1)).length := Nat.lt_of_succ_le (le_length_stageAux C g (z + 1))
  simp only [limitAvoidSet, Set.mem_ofPred_eq]
  rcases le_total s (z + 1) with hle | hge
  · have hpref := stageAux_prefix_of_le C g hle
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.getElem?_append_left hz]
  · have hpref := stageAux_prefix_of_le C g hge
    obtain ⟨t, ht⟩ := hpref
    rw [← ht, List.getElem?_append_left hz1]

private theorem isAdmPrefix_stageAux (C : ℕ → Set ℕ) (g : ℕ →. ℕ) (s : ℕ) :
    isAdmPrefix C s (stageAux C g s) (limitAvoidSet C g) := by
  refine ⟨Set.extendsOraclePrefix_iff.mpr fun z hz ↦ ?_, fun z hz hzs ↦ ?_⟩
  · rw [← getElem?_stageAux_eq_some_true_iff C g hz, List.getElem?_eq_getElem hz,
      Option.some.injEq]
  · have hbound : ∀ d, z < (stageAux C g (s + d)).length →
        (z ∈ limitAvoidSet C g ↔ z.unpair.2 ∈ C z.unpair.1) := by
      intro d hd
      induction d with
      | zero => exact absurd hd (not_lt.mpr hz)
      | succ d ih =>
        by_cases hlt : z < (stageAux C g (s + d)).length
        · exact ih hlt
        · have hge : (stageAux C g (s + d)).length ≤ z := not_lt.mp hlt
          have hadm := (stageAux_prefix_succ C g (s + d)).2.2
          rw [← getElem?_stageAux_eq_some_true_iff C g hd]
          exact hadm.2 z hge hd (hzs.trans_le (Nat.le_add_right s d))
    have h1 : z < (stageAux C g (z + 1)).length :=
      Nat.lt_of_succ_le (le_length_stageAux C g (z + 1))
    have hz1 : z < (stageAux C g (s + (z + 1))).length :=
      h1.trans_le (stageAux_prefix_of_le C g (Nat.le_add_left (z + 1) s)).length_le
    exact hbound (z + 1) hz1

private theorem eval_limitAvoidSet_ne (C : ℕ → Set ℕ) (g : ℕ →. ℕ)
    (hnot : ∀ n : ℕ, ¬ g ≤ᵀ (Set.joinPrefix C n).oracle) (s : ℕ) :
    Code.eval (limitAvoidSet C g).oracle (ofNat Code s) ≠ g := by
  classical
  let σ := stageAux C g s
  let c : Code := ofNat Code s
  by_cases hex1 : stageCond C g s σ
  · obtain ⟨x, p, h, _, heval, hnotin⟩ := chooseExt_spec_of_stageCond hex1
    have hpref : chooseExt C g s σ <+: stageAux C g (s + 1) := List.prefix_append _ _
    have hext : Set.ExtendsOraclePrefix (chooseExt C g s σ) (limitAvoidSet C g) :=
      (isAdmPrefix_stageAux C g (s + 1)).1.of_isPrefix hpref
    have hsound : h.output ∈ Code.eval (limitAvoidSet C g).oracle c x :=
      Code.evaln_sound heval fun z _ y hy ↦ hext.mem_oracle_of_getElem?_map hy
    intro heq
    rw [heq] at hsound
    exact hnotin hsound
  · by_cases hex2 : ∃ x : ℕ, (g x).Dom ∧
        ¬ ∃ p : ℕ, isAdmExt C s σ (List.ofNatBool p.unpair.1) ∧
          (Code.evaln (fun z ↦ ((List.ofNatBool p.unpair.1).map Bool.toNat)[z]?)
            p.unpair.2 c x).isSome
    · obtain ⟨x, hxDom, hno⟩ := hex2
      intro heq
      have hmem : (g x).get hxDom ∈ Code.eval (limitAvoidSet C g).oracle c x := by
        rw [heq]; exact Part.get_mem hxDom
      have hU_eq : (limitAvoidSet C g).oracle =
          (((limitAvoidSet C g).indicator 1 : ℕ → ℕ) : ℕ →. ℕ) :=
        funext (limitAvoidSet C g).oracle_apply
      rw [hU_eq] at hmem
      obtain ⟨k, d, hdk, _⟩ := Code.mem_eval_iff_exists_evaln_range_map.mp hmem
      rw [Code.evaln_range_map] at hdk
      let L := max k σ.length
      have hdL : Code.evaln
          (fun z ↦ (((limitAvoidSet C g).oraclePrefix L).map Bool.toNat)[z]?) L c x = some d := by
        rw [Set.map_toNat_oraclePrefix, Code.evaln_range_map]
        exact Code.evaln_mono (le_max_left k σ.length) hdk
      let τ := (limitAvoidSet C g).oraclePrefix L
      have hτadm : isAdmExt C s σ τ := isAdmExt_of_extends (isAdmPrefix_stageAux C g s)
        (le_max_right k σ.length)
      refine hno ⟨Nat.pair (encode τ) L, ?_, ?_⟩
      · simpa [τ] using hτadm
      · simp only [Nat.unpair_pair, List.ofNatBool_encode, τ]
        rw [Option.isSome_iff_exists]
        exact ⟨d, hdL⟩
    · exfalso
      apply hnot s
      let J := Set.joinPrefix C s
      have hadm_comp := computableIn_isAdmExt C s σ
      let test : ℕ × ℕ → Bool := fun (x, p) ↦
        let τ := List.ofNatBool p.unpair.1
        @decide (isAdmExt C s σ τ) (Classical.propDecidable _) &&
          (Code.evaln (fun z ↦ (τ.map Bool.toNat)[z]?) p.unpair.2 c x).isSome
      have htest : ComputableIn {J.oracle} test := by
        have hτ : Primrec (fun q : ℕ × ℕ ↦ List.ofNatBool q.2.unpair.1) :=
          Primrec.list_ofNatBool.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        have heval : Primrec (fun q : ℕ × ℕ ↦
            (Code.evaln (fun z ↦ ((List.ofNatBool q.2.unpair.1).map Bool.toNat)[z]?)
              q.2.unpair.2 c q.1).isSome) := by
          have hlist : Primrec fun q : ℕ × ℕ ↦
              (List.ofNatBool q.2.unpair.1).map Bool.toNat :=
            Primrec.list_map hτ
              ((Primrec.encode.of_eq (g := Bool.toNat) fun b ↦ by cases b <;> rfl).comp
                Primrec.snd).to₂
          exact Primrec.option_isSome.comp <|
            Code.primrec_evaln_list.comp (hlist.pair
              ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
                ((Primrec.const c).pair Primrec.fst)))
        exact ComputableIn.comp Primrec.and.computableIn
          ((hadm_comp.comp hτ.to_comp.computableIn).pair heval.to_comp.computableIn)
      let evalOut : ℕ × ℕ → ℕ := fun (x, p) ↦
        ((Code.evaln (fun z ↦ ((List.ofNatBool p.unpair.1).map Bool.toNat)[z]?)
          p.unpair.2 c x).map Code.Halt.output).getD 0
      have hevalOut : Primrec evalOut := by
        have hτ : Primrec (fun q : ℕ × ℕ ↦ List.ofNatBool q.2.unpair.1) :=
          Primrec.list_ofNatBool.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
        have hlist : Primrec fun q : ℕ × ℕ ↦
            (List.ofNatBool q.2.unpair.1).map Bool.toNat :=
          Primrec.list_map hτ
            ((Primrec.encode.of_eq (g := Bool.toNat) fun b ↦ by cases b <;> rfl).comp
              Primrec.snd).to₂
        have hevaln := Code.primrec_evaln_list.comp (hlist.pair
          ((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
            ((Primrec.const c).pair Primrec.fst)))
        exact Primrec.option_getD.comp
          (Primrec.option_map hevaln (Code.Halt.primrec_output.comp Primrec.snd).to₂)
          (Primrec.const 0)
      let mat : ℕ → ℕ → ℕ := fun x p ↦ cond (test (x, p)) 0 1
      have hmat : ComputableIn₂ {J.oracle} mat :=
        (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
          (htest.comp (ComputableIn.fst.pair ComputableIn.snd))
      have hr : Nat.RecursiveIn {J.oracle}
          (fun x ↦ Nat.rfind fun p ↦ Part.some (test (x, p))) :=
        (ComputableIn₂.iff_nat.mp hmat).rfind.of_eq fun x ↦ by
          congr 1; funext p; simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, mat]
          cases test (x, p) <;> rfl
      have hbuild : Nat.Primrec (fun w : ℕ ↦ evalOut w.unpair) :=
        Primrec.nat_iff.mp (hevalOut.comp Primrec.unpair)
      have hsearch : Nat.RecursiveIn {J.oracle}
          (fun x ↦ (Nat.rfind fun p ↦ Part.some (test (x, p))).map fun p ↦ evalOut (x, p)) :=
        ((Nat.Primrec.id.recursiveIn.pair hr).map_primrec hbuild).of_eq fun x ↦ by
          simp [Seq.seq, Part.map_map, Function.comp_def]
      refine RecursiveIn.iff_nat.2 (hsearch.of_eq fun x ↦ ?_)
      ext y
      rw [Part.mem_map_iff]
      constructor
      · rintro ⟨p, hp_mem, rfl⟩
        obtain ⟨hp_true, _⟩ := Nat.mem_rfind.mp hp_mem
        have hp_eq : test (x, p) = true := (Part.mem_some_iff.mp hp_true).symm
        have htp : isAdmExt C s σ (List.ofNatBool p.unpair.1) ∧
            (Code.evaln (fun z ↦ ((List.ofNatBool p.unpair.1).map Bool.toNat)[z]?)
              p.unpair.2 c x).isSome := by
          simpa [test] using hp_eq
        obtain ⟨h, heval⟩ := Option.isSome_iff_exists.mp htp.2
        have hgx : h.output ∈ g x := by
          by_contra hnotin
          exact hex1 ⟨x, p, htp.1, h, heval, hnotin⟩
        dsimp only [evalOut]
        rw [heval]
        simpa using hgx
      · intro hy
        have hxDom : (g x).Dom := Part.dom_iff_mem.mpr ⟨y, hy⟩
        have hexp : ∃ p : ℕ, test (x, p) = true := by
          by_contra hno
          apply hex2
          refine ⟨x, hxDom, fun ⟨p, hp1, hp2⟩ ↦ hno ⟨p, ?_⟩⟩
          dsimp only [test]
          rw [decide_eq_true hp1, hp2]
          rfl
        let p₀ := Nat.find hexp
        have hp₀ := Nat.find_spec hexp
        refine ⟨p₀, Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr hp₀.symm,
          fun {m} hm ↦ Part.mem_some_iff.mpr
            (Bool.eq_false_iff.mpr (Nat.find_min hexp hm)).symm⟩, ?_⟩
        have htp : isAdmExt C s σ (List.ofNatBool p₀.unpair.1) ∧
            (Code.evaln (fun z ↦ ((List.ofNatBool p₀.unpair.1).map Bool.toNat)[z]?)
              p₀.unpair.2 c x).isSome := by
          dsimp only [p₀]; simpa [test] using hp₀
        obtain ⟨h, heval⟩ := Option.isSome_iff_exists.mp htp.2
        have hgx : h.output ∈ g x := by
          by_contra hnotin
          exact hex1 ⟨x, p₀, htp.1, h, heval, hnotin⟩
        have heq_y : h.output = y := Part.mem_unique hgx hy
        dsimp only [evalOut]
        rw [heval]
        simpa using heq_y

end TuringDegree.ConeAvoidance

namespace Set

/-- **Spector's countable-ideal cone avoidance (set level)**: given `C : ℕ → Set ℕ` and
`g : ℕ →. ℕ` not Turing reducible to any finite prefix join `joinPrefix C n`, there exists
`U : Set ℕ` whose columns are finite variants of `C i` (so `C i ≤ᵀ U`) and `¬ g ≤ᵀ U.oracle`. -/
theorem exists_forall_cantorColumn_turingEquivalent_and_not_turingReducible
    (C : ℕ → Set ℕ) (g : ℕ →. ℕ)
    (hnot : ∀ n : ℕ, ¬ g ≤ᵀ (joinPrefix C n).oracle) :
    ∃ U : Set ℕ, (∀ i : ℕ, (C i).oracle ≡ᵀ (U.cantorColumn i).oracle) ∧
      (∀ i : ℕ, (C i).oracle ≤ᵀ U.oracle) ∧ ¬ g ≤ᵀ U.oracle := by
  refine ⟨TuringDegree.ConeAvoidance.limitAvoidSet C g, ?_, ?_, ?_⟩
  · intro i
    apply Set.turingEquivalent_of_symmDiff_finite
    have hadm := TuringDegree.ConeAvoidance.isAdmPrefix_stageAux C g (i + 1)
    let N := (TuringDegree.ConeAvoidance.stageAux C g (i + 1)).length
    refine (Set.finite_lt_nat N).subset fun x hx ↦ ?_
    by_contra hge
    have hle : N ≤ Nat.pair i x := (not_lt.mp hge).trans (Nat.right_le_pair i x)
    have hiff := hadm.2 (Nat.pair i x) hle (by simp)
    simp only [Nat.unpair_pair, Set.mem_symmDiff, Set.mem_cantorColumn] at hx hiff
    tauto
  · intro i
    have hadm := TuringDegree.ConeAvoidance.isAdmPrefix_stageAux C g (i + 1)
    let N := (TuringDegree.ConeAvoidance.stageAux C g (i + 1)).length
    have heq : (C i).oracle ≡ᵀ
        ((TuringDegree.ConeAvoidance.limitAvoidSet C g).cantorColumn i).oracle := by
      apply Set.turingEquivalent_of_symmDiff_finite
      refine (Set.finite_lt_nat N).subset fun x hx ↦ ?_
      by_contra hge
      have hle : N ≤ Nat.pair i x := (not_lt.mp hge).trans (Nat.right_le_pair i x)
      have hiff := hadm.2 (Nat.pair i x) hle (by simp)
      simp only [Nat.unpair_pair, Set.mem_symmDiff, Set.mem_cantorColumn] at hx hiff
      tauto
    exact heq.1.trans
      ((TuringDegree.ConeAvoidance.limitAvoidSet C g).turingReducible_cantorColumn i)
  · intro hred
    obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hred
    have heval := TuringDegree.ConeAvoidance.eval_limitAvoidSet_ne C g hnot (encode c)
    rw [ofNat_encode] at heval
    exact heval hc

end Set

/-! ### Degree-level cone avoidance and finitely generated upper sets -/

namespace TuringDegree

/-- **Spector's countable-ideal cone avoidance**: given any sequence `c : ℕ → TuringDegree` of
total degrees and any `d : TuringDegree` not bounded by any finite supremum
`(Finset.range n).sup c`, there exists a total degree `u` with `∀ i, c i ≤ u` and `¬ d ≤ u`. -/
theorem exists_isTotal_forall_le_and_not_le (c : ℕ → TuringDegree) (hc : ∀ i, (c i).IsTotal)
    (d : TuringDegree) (hnot : ∀ n : ℕ, ¬ d ≤ (Finset.range n).sup c) :
    ∃ u : TuringDegree, u.IsTotal ∧ (∀ i, c i ≤ u) ∧ ¬ d ≤ u := by
  choose C hC using fun i ↦ (isTotal_iff.mp (hc i))
  induction d using TuringDegree.ind with
  | _ g =>
    have hnot_set : ∀ n : ℕ, ¬ g ≤ᵀ (Set.joinPrefix C n).oracle := by
      intro n hle
      apply hnot n
      have hsup : (Finset.range n).sup c = ofSet (Set.joinPrefix C n) := by
        rw [Set.ofSet_joinPrefix_eq_sup]; congr 1; funext i; exact (hC i).symm
      rw [hsup, ofSet_eq_ofPFun_oracle]
      exact ofPFun_le_ofPFun_iff.mpr hle
    obtain ⟨U, _, hCU, hgU⟩ :=
      Set.exists_forall_cantorColumn_turingEquivalent_and_not_turingReducible C g hnot_set
    refine ⟨ofSet U, isTotal_ofSet U, fun i ↦ ?_, ?_⟩
    · rw [← hC i]; exact ofSet_le_ofSet_iff.mpr (hCU i)
    · rw [ofSet_eq_ofPFun_oracle]
      exact mt ofPFun_le_ofPFun_iff.mp hgU

/-- Monotone countable-chain specialization of Spector's cone avoidance. -/
theorem exists_isTotal_forall_le_and_not_le_of_monotone (c : ℕ → TuringDegree)
    (hc : ∀ i, (c i).IsTotal) (hmono : Monotone c) (d : TuringDegree)
    (hnot : ∀ i : ℕ, ¬ d ≤ c i) :
    ∃ u : TuringDegree, u.IsTotal ∧ (∀ i, c i ≤ u) ∧ ¬ d ≤ u := by
  refine exists_isTotal_forall_le_and_not_le c hc d fun n hle ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Finset.range_zero, Finset.sup_empty] at hle
    exact hnot 0 (hle.trans bot_le)
  · have hsup : (Finset.range n).sup c ≤ c n := Finset.sup_le fun i hi ↦
      hmono (Finset.mem_range.mp hi).le
    exact hnot n (hle.trans hsup)

/-- `Z` is **generated** by `X` if `X ⊆ Z` and `Z = ⋃ d ∈ X, Set.Ici d`. -/
def IsGeneratedBy (Z X : Set TuringDegree) : Prop :=
  X ⊆ Z ∧ Z = ⋃ d ∈ X, Set.Ici d

/-- Definitional unfolding of `TuringDegree.IsGeneratedBy`. -/
theorem isGeneratedBy_def (Z X : Set TuringDegree) :
    IsGeneratedBy Z X = (X ⊆ Z ∧ Z = ⋃ d ∈ X, Set.Ici d) := (rfl)

@[simp, grind =]
theorem isGeneratedBy_iff {Z X : Set TuringDegree} :
    IsGeneratedBy Z X ↔ X ⊆ Z ∧ Z = ⋃ d ∈ X, Set.Ici d := Iff.rfl

/-- An upward-closed set `Z : Set TuringDegree` is **finitely generated** if it is generated by a
finite set `X : Finset TuringDegree`. -/
def IsFinitelyGenerated (Z : Set TuringDegree) : Prop :=
  ∃ X : Finset TuringDegree, IsGeneratedBy Z (X : Set TuringDegree)

/-- Definitional unfolding of `TuringDegree.IsFinitelyGenerated`. -/
theorem isFinitelyGenerated_def (Z : Set TuringDegree) :
    IsFinitelyGenerated Z = ∃ X : Finset TuringDegree, IsGeneratedBy Z (X : Set TuringDegree) :=
  (rfl)

@[simp, grind =]
theorem isFinitelyGenerated_iff {Z : Set TuringDegree} :
    IsFinitelyGenerated Z ↔ ∃ X : Finset TuringDegree, IsGeneratedBy Z (X : Set TuringDegree) :=
  Iff.rfl

/-- Every finitely generated set of Turing degrees is upward-closed. -/
theorem IsFinitelyGenerated.isUpperSet {Z : Set TuringDegree} (hZ : IsFinitelyGenerated Z) :
    IsUpperSet Z := by
  obtain ⟨X, -, rfl⟩ := hZ
  intro a b hab ha
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop] at ha ⊢
  obtain ⟨d, hd, hda⟩ := ha
  exact ⟨d, hd, hda.trans hab⟩

/-- Every principal upper cone `Set.Ici d` is finitely generated. -/
theorem isFinitelyGenerated_Ici (d : TuringDegree) : IsFinitelyGenerated (Set.Ici d) :=
  ⟨{d}, by simp [IsGeneratedBy]⟩

/-- The empty set `∅` is finitely generated (by `∅`). -/
theorem isFinitelyGenerated_empty : IsFinitelyGenerated (∅ : Set TuringDegree) :=
  ⟨∅, by simp [IsGeneratedBy]⟩

/-- Positive witness: `Set.Ici (⊥ : TuringDegree)` is finitely generated. -/
theorem exists_isFinitelyGenerated : ∃ Z : Set TuringDegree, IsFinitelyGenerated Z :=
  ⟨Set.Ici ⊥, isFinitelyGenerated_Ici ⊥⟩

/-- If every element of `Z` bounds a total element of `Z` and `Z` is finitely generated, then `Z`
is generated by a finite set of **total** degrees. -/
theorem IsFinitelyGenerated.exists_finset_isTotal {Z : Set TuringDegree}
    (hZ : IsFinitelyGenerated Z) (htot : ∀ x ∈ Z, ∃ t ∈ Z, t.IsTotal ∧ t ≤ x) :
    ∃ T : Finset TuringDegree, (∀ t ∈ T, t.IsTotal) ∧ IsGeneratedBy Z (T : Set TuringDegree) := by
  classical
  have hup : IsUpperSet Z := IsFinitelyGenerated.isUpperSet hZ
  obtain ⟨X, hXZ, hXeq⟩ := hZ
  have hmin : ∀ x ∈ X, ∃ t ∈ Z, t.IsTotal ∧ t ≤ x := fun x hx ↦ htot x (hXZ hx)
  choose τ hτZ hτtot hτle using fun x : X ↦ hmin x.1 x.2
  let T : Finset TuringDegree := X.attach.image τ
  refine ⟨T, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp ht
    exact hτtot ⟨x, hx⟩
  · intro t ht
    obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    exact hτZ ⟨x, hx⟩
  · apply Set.Subset.antisymm
    · intro y hy
      rw [hXeq] at hy
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop] at hy ⊢
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨τ ⟨x, hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩,
        (hτle ⟨x, hx⟩).trans hxy⟩
    · intro y hy
      simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop] at hy
      obtain ⟨t, ht, hty⟩ := hy
      obtain ⟨⟨x, hx⟩, -, rfl⟩ := Finset.mem_image.mp ht
      exact hup hty (hτZ ⟨x, hx⟩)

/-- Negative witness: the upward closure of the infinite Kleene–Post antichain is not finitely
generated. -/
theorem exists_isUpperSet_not_isFinitelyGenerated :
    ∃ Z : Set TuringDegree, IsUpperSet Z ∧ ¬ IsFinitelyGenerated Z := by
  let Z : Set TuringDegree := ⋃ i : ℕ, Set.Ici (kleenePost i)
  refine ⟨Z, ?_, fun ⟨X, hXZ, hXeq⟩ ↦ ?_⟩
  · intro a b hab ha
    simp only [Z, Set.mem_iUnion, Set.mem_Ici] at ha ⊢
    obtain ⟨i, hi⟩ := ha
    exact ⟨i, hi.trans hab⟩
  · choose idx hidx using fun x : X ↦ show ∃ i, kleenePost i ≤ x.1 by
      simpa [Z] using hXZ x.2
    let F : Finset ℕ := X.attach.image idx
    obtain ⟨m, hm⟩ := Finset.exists_notMem F
    have hmZ : kleenePost m ∈ Z := Set.mem_iUnion.mpr ⟨m, Set.mem_Ici.mpr le_rfl⟩
    rw [hXeq] at hmZ
    simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_Ici, exists_prop] at hmZ
    obtain ⟨x, hx, hmx⟩ := hmZ
    have hix : idx ⟨x, hx⟩ ∈ F := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    have hne : idx ⟨x, hx⟩ ≠ m := fun h ↦ hm (h ▸ hix)
    exact not_kleenePost_le_kleenePost hne ((hidx ⟨x, hx⟩).trans hmx)

/-! ### König's Lemma and countable intersections of finitely generated upper sets -/

private theorem koenig_finset_choice {S : ℕ → Finset TuringDegree} {d : TuringDegree}
    (hfin : ∀ n : ℕ, ∃ f : Fin n → TuringDegree,
      (∀ i : Fin n, f i ∈ S i) ∧ ¬ d ≤ Finset.univ.sup f) :
    ∃ c : ℕ → TuringDegree, (∀ i, c i ∈ S i) ∧
      ∀ n : ℕ, ¬ d ≤ (Finset.range n).sup c := by
  classical
  let Good (n : ℕ) (f : Fin n → TuringDegree) : Prop :=
    (∀ i : Fin n, f i ∈ S i) ∧ ¬ d ≤ Finset.univ.sup f
  have hGood_prefix : ∀ {n m : ℕ} (hnm : n ≤ m) {g : Fin m → TuringDegree},
      Good m g → Good n fun i ↦ g ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ := by
    intro n m hnm g hg
    refine ⟨fun i ↦ hg.1 _, fun hle ↦ hg.2 (hle.trans (Finset.sup_le fun i _ ↦ ?_))⟩
    exact Finset.le_sup (f := g) (Finset.mem_univ (⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ : Fin m))
  let Extendible (n : ℕ) (f : Fin n → TuringDegree) : Prop :=
    ∀ m (hm : n ≤ m), ∃ g : Fin m → TuringDegree,
      Good m g ∧ ∀ i : Fin n, g ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ = f i
  have h0 : Extendible 0 Fin.elim0 := by
    intro m _
    obtain ⟨g, hg⟩ := hfin m
    exact ⟨g, hg, fun i ↦ Fin.elim0 i⟩
  have hstep : ∀ (n : ℕ) (f : Fin n → TuringDegree), Extendible n f →
      ∃ c ∈ S n, Extendible (n + 1) (Fin.snoc f c) := by
    intro n f hf
    let ext (c : TuringDegree) : Set ℕ := {m : ℕ | ∃ (hm : n + 1 ≤ m) (g : Fin m → TuringDegree),
      Good m g ∧ (∀ i : Fin n, g ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hm)⟩ = f i) ∧
        g ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hm⟩ = c}
    have hcover : Set.Ici (n + 1) ⊆ ⋃ c ∈ S n, ext c := by
      intro m hm
      obtain ⟨g, hg, hgf⟩ := hf m (Nat.le_of_succ_le hm)
      refine Set.mem_iUnion₂.mpr ⟨g ⟨n, hm⟩, hg.1 ⟨n, hm⟩, hm, g, hg, hgf, rfl⟩
    have hInf : (⋃ c ∈ S n, ext c).Infinite := by
      refine Set.Infinite.mono hcover ?_
      refine (Set.infinite_univ.sdiff (Set.finite_Iio (n + 1))).mono ?_
      intro m hm
      exact Nat.not_lt.mp hm.2
    have hc_ex : ∃ c ∈ S n, (ext c).Infinite := by
      by_contra hno
      push Not at hno
      exact hInf ((S n).finite_toSet.biUnion fun c hc ↦ hno c hc)
    obtain ⟨c, hcS, hcInf⟩ := hc_ex
    refine ⟨c, hcS, fun m hm ↦ ?_⟩
    obtain ⟨k, hkm, hk⟩ := hcInf.exists_gt m
    obtain ⟨hk_le, g, hg, hgf, hgn⟩ := hkm
    refine ⟨fun i ↦ g ⟨i.1, Nat.lt_of_lt_of_le i.2 hk.le⟩,
      hGood_prefix hk.le hg, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last, hgn]
    · intro j
      simp only [Fin.val_castSucc, Fin.snoc_castSucc]
      exact hgf j
  let path : (n : ℕ) → {f : Fin n → TuringDegree // Extendible n f} :=
    Nat.rec ⟨Fin.elim0, h0⟩ fun n p ↦
      ⟨Fin.snoc p.1 (Classical.choose (hstep n p.1 p.2)),
        (Classical.choose_spec (hstep n p.1 p.2)).2⟩
  have hpath_snoc : ∀ n, (path (n + 1)).1 =
      Fin.snoc (path n).1 (Classical.choose (hstep n (path n).1 (path n).2)) := fun _ ↦ rfl
  have hpath_agree : ∀ {n m : ℕ} (hnm : n ≤ m) (i : Fin n),
      (path m).1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hnm⟩ = (path n).1 i := by
    intro n m hnm i
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ k hnk ih =>
      rw [hpath_snoc k]
      have hcast : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_succ_of_le hnk)⟩ : Fin (k + 1)) =
          (⟨i.1, Nat.lt_of_lt_of_le i.2 hnk⟩ : Fin k).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc, ih]
  let c : ℕ → TuringDegree := fun n ↦ (path (n + 1)).1 (Fin.last n)
  refine ⟨c, fun i ↦ ?_, fun n hle ↦ ?_⟩
  · simpa [c, hpath_snoc i] using (Classical.choose_spec (hstep i (path i).1 (path i).2)).1
  · obtain ⟨g, hg, hgf⟩ := (path n).2 n le_rfl
    have hEq : (Finset.range n).sup c = Finset.univ.sup g := by
      apply le_antisymm
      · refine Finset.sup_le fun i hi ↦ ?_
        have hi' : i < n := Finset.mem_range.mp hi
        have hci : c i = g ⟨i, hi'⟩ :=
          calc
            c i = (path n).1 ⟨i, hi'⟩ :=
              (hpath_agree (Nat.succ_le_of_lt hi') (Fin.last i)).symm
            _ = g ⟨i, hi'⟩ := (hgf ⟨i, hi'⟩).symm
        rw [hci]
        exact Finset.le_sup (f := g) (Finset.mem_univ (⟨i, hi'⟩ : Fin n))
      · refine Finset.sup_le fun i _ ↦ ?_
        have hci : g i = c i.1 :=
          calc
            g i = (path n).1 i := hgf i
            _ = c i.1 := hpath_agree (Nat.succ_le_of_lt i.2) (Fin.last i.1)
        rw [hci]
        exact Finset.le_sup (f := c) (Finset.mem_range.mpr i.2)
    exact hg.2 (hle.trans_eq hEq)

/-- **Bazhenov–Kalimullin–Yamaleev criterion (general form)**: if `(Z_i)_{i ∈ ℕ}` is a sequence of
total-witnessed sets of Turing degrees such that `(⋂ i, Z_i) ∩ {x | x.IsTotal} ⊆ Set.Ici d` while
every finite intersection `⋂ i < n, Z_i` contains a degree not above `d`, then some `Z_i` is not
finitely generated. -/
theorem exists_not_isFinitelyGenerated_of_iInter_inter_isTotal_eq
    (Z : ℕ → Set TuringDegree) (d : TuringDegree)
    (htot : ∀ i, ∀ x ∈ Z i, ∃ t ∈ Z i, t.IsTotal ∧ t ≤ x)
    (hsub : (⋂ i : ℕ, Z i) ∩ {x : TuringDegree | x.IsTotal} ⊆ Set.Ici d)
    (hinf : ∀ n : ℕ, ∃ y ∈ ⋂ i ∈ Finset.range n, Z i, ¬ d ≤ y) :
    ∃ i : ℕ, ¬ IsFinitelyGenerated (Z i) := by
  by_contra hall
  push Not at hall
  choose S hStot hSgen using fun i ↦ (hall i).exists_finset_isTotal (htot i)
  have hfin : ∀ n : ℕ, ∃ f : Fin n → TuringDegree,
      (∀ i : Fin n, f i ∈ S i) ∧ ¬ d ≤ Finset.univ.sup f := by
    intro n
    obtain ⟨y, hy, hndy⟩ := hinf n
    have hyi : ∀ i : Fin n, ∃ c ∈ S i, c ≤ y := by
      intro i
      have hyZ : y ∈ Z i.1 := Set.mem_iInter₂.mp hy i.1 (Finset.mem_range.mpr i.2)
      rw [(hSgen i.1).2] at hyZ
      simpa using hyZ
    choose f hfS hfy using hyi
    exact ⟨f, hfS, fun hle ↦ hndy (hle.trans (Finset.sup_le fun i _ ↦ hfy i))⟩
  obtain ⟨c, hcS, hcnot⟩ := koenig_finset_choice hfin
  have hctot : ∀ i, (c i).IsTotal := fun i ↦ hStot i (c i) (hcS i)
  obtain ⟨u, hutot, hcu, hndu⟩ := exists_isTotal_forall_le_and_not_le c hctot d hcnot
  have hu_inter : u ∈ ⋂ i : ℕ, Z i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    exact (hall i).isUpperSet (hcu i) ((hSgen i).1 (hcS i))
  exact hndu (hsub ⟨hu_inter, hutot⟩)

/-- **Bazhenov–Kalimullin–Yamaleev criterion**: if `(Z_i)_{i ∈ ℕ}` is a sequence of total-witnessed
sets whose countable intersection is `Set.Ici d`, while no finite prefix intersection equals
`Set.Ici d`, then some `Z_i` is not finitely generated. -/
theorem exists_not_isFinitelyGenerated_of_iInter_eq
    (Z : ℕ → Set TuringDegree) (d : TuringDegree)
    (htot : ∀ i, ∀ x ∈ Z i, ∃ t ∈ Z i, t.IsTotal ∧ t ≤ x)
    (hinter : (⋂ i : ℕ, Z i) = Set.Ici d)
    (hinf : ∀ n : ℕ, (⋂ i ∈ Finset.range n, Z i) ≠ Set.Ici d) :
    ∃ i : ℕ, ¬ IsFinitelyGenerated (Z i) := by
  refine exists_not_isFinitelyGenerated_of_iInter_inter_isTotal_eq Z d htot
    (fun x hx ↦ hinter ▸ hx.1) fun n ↦ ?_
  have hsub : Set.Ici d ⊆ ⋂ i ∈ Finset.range n, Z i := by
    intro x hx
    rw [← hinter] at hx
    exact Set.mem_iInter₂.mpr fun i _ ↦ Set.mem_iInter.mp hx i
  by_contra hno
  push Not at hno
  exact hinf n (Set.Subset.antisymm hno hsub)

end TuringDegree

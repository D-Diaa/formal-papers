module

public import PaperLib.Computability.Complexity.RatOrderCSP
public import PaperLib.ModelTheory.Fraisse.GenericCombinationExistence
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Reduction
import PaperLib.Logic.Temporal.NormalForms
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# `NP` Membership for Temporal CSPs and Their Disjoint Combinations

This module proves unconditionally under standard Lean axioms (with no megatheorems) that for any
two finite-signature temporal structures `(L₁, ℚ)` and `(L₂, ℚ)`, the constraint satisfaction
problem of the disjoint union of their complete theories lies in `Cslib.Complexity.NP`, witnessed
by a pair of total preorders on the instance variables with matching equivalence kernels. As a
corollary, every finite-signature temporal CSP lies in `Cslib.Complexity.NP`.

## Main results

* `PaperLib.CSP.theoryCSP_union_temporal_mem_NP`: `TheoryCSP` of the disjoint union of two
  finite-signature temporal complete theories lies in `Cslib.Complexity.NP`.
* `PaperLib.CSP.structureCSP_temporal_mem_NP`: every finite-signature temporal CSP lies in
  `Cslib.Complexity.NP`.

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058).
* M. Bodirsky, *Complexity of Infinite-Domain Constraint Satisfaction*, Lecture Notes in Logic,
  Vol. 52, Cambridge University Press, 2021.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

private theorem temporal_relation_of_order_equiv {k : ℕ} {R : Set (Fin k → ℚ)}
    (hR : IsTemporalRelation R) {x y : Fin k → ℚ}
    (hord : ∀ a b : Fin k, x a ≤ x b ↔ y a ≤ y b) (hx : x ∈ R) : y ∈ R :=
  (isTemporalRelation_iff_orderInvariant R).mp hR hord hx

private theorem preorder_rank_le_iff {m : ℕ} (le : Fin m → Fin m → Bool)
    (htot : ∀ i j, le i j = true ∨ le j i = true)
    (htrans : ∀ i j k, le i j = true → le j k = true → le i k = true)
    (i j : Fin m) :
    ((Finset.univ.filter fun k : Fin m => le k i = true ∧ le i k = false).card : ℚ) ≤
      ((Finset.univ.filter fun k : Fin m => le k j = true ∧ le j k = false).card : ℚ) ↔
      le i j = true := by
  rw [Nat.cast_le]
  let S (a : Fin m) : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m => le k a = true ∧ le a k = false
  change (S i).card ≤ (S j).card ↔ le i j = true
  constructor
  · intro hcard
    by_contra hnot
    have hf : le i j = false := Bool.eq_false_iff.mpr hnot
    have hji : le j i = true := (htot i j).resolve_left hnot
    have hss : S j ⊂ S i := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun k hk => ?_, fun heq => ?_⟩
      · obtain ⟨_, hkj, hjk⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, htrans k j i hkj hji, ?_⟩
        by_contra hik
        have hik_t : le i k = true := Bool.eq_true_of_not_eq_false hik
        exact Bool.false_ne_true (hjk.symm.trans (htrans j i k hji hik_t))
      · have hj_in : j ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hf⟩
        rw [← heq] at hj_in
        have hj_in_j := Finset.mem_filter.mp hj_in
        exact Bool.false_ne_true (hj_in_j.2.2.symm.trans ((htot j j).elim id id))
    exact not_lt_of_ge hcard (Finset.card_lt_card hss)
  · intro hij
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨_, hki, hik⟩ := Finset.mem_filter.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, htrans k i j hki hij, ?_⟩
    by_contra hjk
    have hjk_t : le j k = true := Bool.eq_true_of_not_eq_false hjk
    exact Bool.false_ne_true (hik.symm.trans (htrans i j k hij hjk_t))

@[instance_reducible]
private def permTransportStructure (L : Language.{0, 0}) {M : Type} [L.Structure M]
    (π : Equiv.Perm M) : L.Structure M where
  funMap fn xs := π.symm (Structure.funMap fn (π ∘ xs))
  RelMap r xs := Structure.RelMap r (π ∘ xs)

private def permTransportEquiv (L : Language.{0, 0}) {M : Type} [st : L.Structure M]
    (π : Equiv.Perm M) : @FirstOrder.Language.Equiv L M M (permTransportStructure L π) st :=
  @FirstOrder.Language.Equiv.mk L M M (permTransportStructure L π) st π
    (fun fn xs => by change π (π.symm (Structure.funMap fn (π ∘ xs))) = _; simp)
    (fun _ _ => Iff.rfl)

private theorem model_completeTheory_of_equiv {L : Language.{0, 0}} {M : Type}
    (stA stB : L.Structure M) (e : @FirstOrder.Language.Equiv L M M stA stB) :
    @Theory.Model L M stA (@Language.completeTheory L M stB) := by
  refine (@Theory.model_iff L M stA _).mpr fun φ hφ => ?_
  have heq := @FirstOrder.Language.ElementaryEmbedding.elementarilyEquivalent L M M stA stB
    (@FirstOrder.Language.Equiv.toElementaryEmbedding L M M stA stB e)
  exact (@FirstOrder.Language.ElementarilyEquivalent.realize_sentence L M M stA stB heq φ).mpr hφ

private theorem model_union_permTransport {L₁ L₂ : Language.{0, 0}} {M : Type}
    [st₁ : Language.Structure L₁ M] [st₂ : Language.Structure L₂ M] (π : Equiv.Perm M) :
    @Theory.Model (L₁.sum L₂) M
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ M st₁ (permTransportStructure L₂ π))
      (unionOfTheories (@Language.completeTheory L₁ M st₁)
        (@Language.completeTheory L₂ M st₂)) := by
  let stSum : (L₁.sum L₂).Structure M :=
    @PaperLib.ModelTheory.sumStructure L₁ L₂ M st₁ (permTransportStructure L₂ π)
  have hM1 : @Theory.Model (L₁.sum L₂) M stSum
      ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory (@Language.completeTheory L₁ M st₁)) := by
    have hExp : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M st₁ stSum :=
      @LHom.IsExpansionOn.mk L₁ (L₁.sum L₂) LHom.sumInl M st₁ stSum
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hMod1 : @Theory.Model L₁ M st₁ (@Language.completeTheory L₁ M st₁) :=
      @Theory.model_iff L₁ M st₁ _ |>.mpr fun _ h => h
    exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M st₁ stSum LHom.sumInl hExp _).mpr hMod1
  have hM2 : @Theory.Model (L₁.sum L₂) M stSum
      ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory (@Language.completeTheory L₂ M st₂)) := by
    have hExp : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M
        (permTransportStructure L₂ π) stSum :=
      @LHom.IsExpansionOn.mk L₂ (L₁.sum L₂) LHom.sumInr M (permTransportStructure L₂ π) stSum
        (fun _ _ => rfl) (fun _ _ => rfl)
    have hMod2 := model_completeTheory_of_equiv (permTransportStructure L₂ π) st₂
      (permTransportEquiv L₂ π)
    exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (permTransportStructure L₂ π) stSum
      LHom.sumInr hExp _).mpr hMod2
  exact model_unionOfTheories_iff.mpr ⟨hM1, hM2⟩

/-- **Unconditional `NP` membership for disjoint combinations of temporal CSPs.** If `(L₁, ℚ)`
and `(L₂, ℚ)` are finite-signature temporal structures, then the CSP of their disjoint union theory
lies in `Cslib.Complexity.NP`, proved on standard Lean axioms. -/
theorem theoryCSP_union_temporal_mem_NP (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [htemp₁ : IsTemporalStructure L₁] [htemp₂ : IsTemporalStructure L₂]
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) ∈
      NP (encCSP enc₁₂ encNat) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := by
    let f : AtomSym (L₁.sum L₂) → AtomSym L₁ ⊕ AtomSym L₂ := fun s =>
      match s with
      | .falsum => Sum.inl .falsum
      | .eq => Sum.inl .eq
      | .rel k (Sum.inl r) => Sum.inl (.rel k r)
      | .rel k (Sum.inr r) => Sum.inr (.rel k r)
    refine Finite.of_injective f fun a b hab => ?_
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl | eq => simp [f] at hab
      | rel _ r => rcases r with r | r <;> simp [f] at hab
    | eq =>
      cases b with
      | falsum => simp [f] at hab | eq => rfl
      | rel _ r => rcases r with r | r <;> simp [f] at hab
    | rel _ r1 =>
      cases r1 with
      | inl r1 =>
        cases b with
        | falsum => simp [f] at hab | eq => simp [f] at hab
        | rel _ r2 =>
          cases r2 with
          | inl r2 =>
            simp only [f, Sum.inl.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
          | inr _ => simp [f] at hab
      | inr r1 =>
        cases b with
        | falsum => simp [f] at hab | eq => simp [f] at hab
        | rel _ r2 =>
          cases r2 with
          | inl _ => simp [f] at hab
          | inr r2 =>
            simp only [f, Sum.inr.injEq, AtomSym.rel.injEq] at hab
            rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
  let _ : Countable (Σ l, L₁.Relations l) := by
    have : Finite (Σ l, L₁.Relations l) :=
      Finite.of_injective (fun p : Σ l, L₁.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let _ : Countable (Σ l, L₂.Relations l) := by
    have : Finite (Σ l, L₂.Relations l) :=
      Finite.of_injective (fun p : Σ l, L₂.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        cases a; cases b; simp only [AtomSym.rel.injEq] at h
        rcases h with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
    infer_instance
  let matToBits {k : ℕ} (mat : Fin k → Fin k → Bool) : List Bool :=
    (List.finRange k).flatMap fun a => (List.finRange k).map fun b => mat a b
  let validMats₁ (k : ℕ) (r : L₁.Relations k) : List (List Bool) :=
    ((Finset.univ : Finset (Fin k → Fin k → Bool)).filter fun mat =>
      ∃ x : Fin k → ℚ, Structure.RelMap r x ∧
        ∀ a b : Fin k, decide (x a ≤ x b) = mat a b).val.toList.map matToBits
  let validMats₂ (k : ℕ) (r : L₂.Relations k) : List (List Bool) :=
    ((Finset.univ : Finset (Fin k → Fin k → Bool)).filter fun mat =>
      ∃ x : Fin k → ℚ, Structure.RelMap r x ∧
        ∀ a b : Fin k, decide (x a ≤ x b) = mat a b).val.toList.map matToBits
  let le1 (m : ℕ) (w : List Bool) (i j : ℕ) : Bool := w.getD (i * m + j) false
  let le2 (m : ℕ) (w : List Bool) (i j : ℕ) : Bool := w.getD (m * m + i * m + j) false
  let checkOrder (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (w : List Bool) : Bool :=
    let vs := F.vars
    let m := vs.length
    let is := vs.zipIdx.map Prod.snd
    (is.all fun i => is.all fun j =>
      (le1 m w i j || le1 m w j i) &&
      (le2 m w i j || le2 m w j i) &&
      ((le1 m w i j && le1 m w j i) == (le2 m w i j && le2 m w j i))) &&
    (is.all fun i => is.all fun j => is.all fun k =>
      (!(le1 m w i j && le1 m w j k) || le1 m w i k) &&
      (!(le2 m w i j && le2 m w j k) || le2 m w i k)) &&
    (vs.zipIdx.all fun p => vs.zipIdx.all fun q =>
      !(p.1 == q.1) || (le1 m w p.2 q.2 && le1 m w q.2 p.2))
  let checkConstraint (F : CSP (AtomSym (L₁.sum L₂)) ℕ) (w : List Bool)
      (c : Constraint (AtomSym (L₁.sum L₂)) ℕ) : Bool :=
    let vs := F.vars
    let m := vs.length
    match c.rel with
    | .falsum => false
    | .eq =>
      let i := vs.idxOf (c.scope.getD 0 0)
      let j := vs.idxOf (c.scope.getD 1 0)
      le1 m w i j && le1 m w j i
    | .rel k (Sum.inl r) =>
      let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
        le1 m w (vs.idxOf (c.scope.getD a.1 0)) (vs.idxOf (c.scope.getD b.1 0))
      (validMats₁ k r).any fun target => bits == target
    | .rel k (Sum.inr r) =>
      let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
        le2 m w (vs.idxOf (c.scope.getD a.1 0)) (vs.idxOf (c.scope.getD b.1 0))
      (validMats₂ k r).any fun target => bits == target
  let V (pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) : Bool :=
    CSP.validArity atomArity pw.1 && checkOrder pw.1 pw.2 &&
      pw.1.all (checkConstraint pw.1 pw.2)
  let p : Polynomial ℕ := Polynomial.C 2 * Polynomial.X ^ 2
  have hV_poly : ComputableInPolyTime V (encPair (encCSP enc₁₂ encNat) encBits) encBool := by
    let encIn := encPair (encCSP enc₁₂ encNat) encBits
    let encZ := encPair encNat encUnary
    have hF_in := ComputableInPolyTime.fst (encCSP enc₁₂ encNat) encBits
    have hw_in := ComputableInPolyTime.snd (encCSP enc₁₂ encNat) encBits
    have hvs_in := (computableInPolyTime_cspVars enc₁₂).comp hF_in
    have hm_in : ComputableInPolyTime (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
        pw.1.vars.length) encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hvs_in
    have hzip_in : ComputableInPolyTime (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
        pw.1.vars.zipIdx) encIn (encList encZ) :=
      (ComputableInPolyTime.zipIdx encNat).comp hvs_in
    have his_in : ComputableInPolyTime (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
        pw.1.vars.zipIdx.map Prod.snd) encIn (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (par := fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool => pw)
        (list := fun pw => pw.1.vars.zipIdx)
        (f := fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) × (ℕ × ℕ) => q.2.2)
        ((ComputableInPolyTime.snd encNat encUnary).comp (ComputableInPolyTime.snd encIn encZ))
        ComputableInPolyTime.id' hzip_in
    have hle1_gen : ∀ {γ : Type} {encG : γ ↪ List Bool}
        {m : γ → ℕ} {w : γ → List Bool} {i j : γ → ℕ},
        ComputableInPolyTime m encG encUnary → ComputableInPolyTime w encG encBits →
        ComputableInPolyTime i encG encUnary → ComputableInPolyTime j encG encUnary →
        ComputableInPolyTime (fun x => le1 (m x) (w x) (i x) (j x)) encG encBool :=
      fun hm hw hi hj =>
        ComputableInPolyTime.bitsGetDWithInput hw
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hi hm) hj) false
    have hle2_gen : ∀ {γ : Type} {encG : γ ↪ List Bool}
        {m : γ → ℕ} {w : γ → List Bool} {i j : γ → ℕ},
        ComputableInPolyTime m encG encUnary → ComputableInPolyTime w encG encBits →
        ComputableInPolyTime i encG encUnary → ComputableInPolyTime j encG encUnary →
        ComputableInPolyTime (fun x => le2 (m x) (w x) (i x) (j x)) encG encBool :=
      fun hm hw hi hj =>
        ComputableInPolyTime.bitsGetDWithInput hw
          (ComputableInPolyTime.unary_add'
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hm hm)
              (ComputableInPolyTime.unary_mul' hi hm)) hj) false
    have hord1 : ComputableInPolyTime
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          (pw.1.vars.zipIdx.map Prod.snd).all fun i =>
            (pw.1.vars.zipIdx.map Prod.snd).all fun j =>
              (le1 pw.1.vars.length pw.2 i j || le1 pw.1.vars.length pw.2 j i) &&
              (le2 pw.1.vars.length pw.2 i j || le2 pw.1.vars.length pw.2 j i) &&
              ((le1 pw.1.vars.length pw.2 i j && le1 pw.1.vars.length pw.2 j i) ==
                (le2 pw.1.vars.length pw.2 i j && le2 pw.1.vars.length pw.2 j i)))
        encIn encBool := by
      let enc1 := encPair encIn encUnary
      refine ComputableInPolyTime.allWithInput his_in ?_
      refine ComputableInPolyTime.allWithInput
        (his_in.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
      have hbase := (ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)
      have hm := hm_in.comp hbase
      have hw := hw_in.comp hbase
      have hi := (ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)
      have hj := ComputableInPolyTime.snd enc1 encUnary
      have h1ij := hle1_gen hm hw hi hj
      have h1ji := hle1_gen hm hw hj hi
      have h2ij := hle2_gen hm hw hi hj
      have h2ji := hle2_gen hm hw hj hi
      exact ((h1ij.bool_or' h1ji).bool_and' (h2ij.bool_or' h2ji)).bool_and'
        (ComputableInPolyTime.beq (h1ij.bool_and' h1ji) (h2ij.bool_and' h2ji))
    have hord2 : ComputableInPolyTime
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          (pw.1.vars.zipIdx.map Prod.snd).all fun i =>
            (pw.1.vars.zipIdx.map Prod.snd).all fun j =>
              (pw.1.vars.zipIdx.map Prod.snd).all fun k =>
                (!(le1 pw.1.vars.length pw.2 i j && le1 pw.1.vars.length pw.2 j k) ||
                  le1 pw.1.vars.length pw.2 i k) &&
                (!(le2 pw.1.vars.length pw.2 i j && le2 pw.1.vars.length pw.2 j k) ||
                  le2 pw.1.vars.length pw.2 i k))
        encIn encBool := by
      let enc1 := encPair encIn encUnary
      let enc2 := encPair enc1 encUnary
      refine ComputableInPolyTime.allWithInput his_in ?_
      refine ComputableInPolyTime.allWithInput
        (his_in.comp (ComputableInPolyTime.fst encIn encUnary)) ?_
      refine ComputableInPolyTime.allWithInput
        (his_in.comp ((ComputableInPolyTime.fst encIn encUnary).comp
          (ComputableInPolyTime.fst enc1 encUnary))) ?_
      have hbase := ((ComputableInPolyTime.fst encIn encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)).comp (ComputableInPolyTime.fst enc2 encUnary)
      have hm := hm_in.comp hbase
      have hw := hw_in.comp hbase
      have hi := ((ComputableInPolyTime.snd encIn encUnary).comp
        (ComputableInPolyTime.fst enc1 encUnary)).comp (ComputableInPolyTime.fst enc2 encUnary)
      have hj := (ComputableInPolyTime.snd enc1 encUnary).comp
        (ComputableInPolyTime.fst enc2 encUnary)
      have hk := ComputableInPolyTime.snd enc2 encUnary
      exact ((ComputableInPolyTime.bool_not.comp ((hle1_gen hm hw hi hj).bool_and'
          (hle1_gen hm hw hj hk))).bool_or' (hle1_gen hm hw hi hk)).bool_and'
        ((ComputableInPolyTime.bool_not.comp ((hle2_gen hm hw hi hj).bool_and'
          (hle2_gen hm hw hj hk))).bool_or' (hle2_gen hm hw hi hk))
    have hord3 : ComputableInPolyTime
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          pw.1.vars.zipIdx.all fun p => pw.1.vars.zipIdx.all fun q =>
            !(p.1 == q.1) || (le1 pw.1.vars.length pw.2 p.2 q.2 &&
              le1 pw.1.vars.length pw.2 q.2 p.2))
        encIn encBool := by
      let enc1 := encPair encIn encZ
      refine ComputableInPolyTime.allWithInput hzip_in ?_
      refine ComputableInPolyTime.allWithInput
        (hzip_in.comp (ComputableInPolyTime.fst encIn encZ)) ?_
      have hbase := (ComputableInPolyTime.fst encIn encZ).comp (ComputableInPolyTime.fst enc1 encZ)
      have hm := hm_in.comp hbase
      have hw := hw_in.comp hbase
      have hp := (ComputableInPolyTime.snd encIn encZ).comp (ComputableInPolyTime.fst enc1 encZ)
      have hq := ComputableInPolyTime.snd enc1 encZ
      have hp1 := (ComputableInPolyTime.fst encNat encUnary).comp hp
      have hp2 := (ComputableInPolyTime.snd encNat encUnary).comp hp
      have hq1 := (ComputableInPolyTime.fst encNat encUnary).comp hq
      have hq2 := (ComputableInPolyTime.snd encNat encUnary).comp hq
      exact (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.beq hp1 hq1)).bool_or'
        ((hle1_gen hm hw hp2 hq2).bool_and' (hle1_gen hm hw hq2 hp2))
    have hcheckAll : ComputableInPolyTime
        (fun pw : CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool =>
          pw.1.all (checkConstraint pw.1 pw.2)) encIn encBool := by
      refine ComputableInPolyTime.allWithInput hF_in ?_
      let encC := encConstraint enc₁₂ encNat
      let encP := encPair encIn encC
      have htag := encConstraint_rel_polyTime (ComputableInPolyTime.snd encIn encC)
      have hsc := encConstraint_scope_polyTime (ComputableInPolyTime.snd encIn encC)
      have hvs_p := hvs_in.comp (ComputableInPolyTime.fst encIn encC)
      have hm_p := hm_in.comp (ComputableInPolyTime.fst encIn encC)
      have hw_p := hw_in.comp (ComputableInPolyTime.fst encIn encC)
      have hidxAt : ∀ idx : ℕ, ComputableInPolyTime
          (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
              Constraint (AtomSym (L₁.sum L₂)) ℕ =>
            q.1.1.vars.idxOf (q.2.scope.getD idx 0)) encP encUnary := fun idx =>
        ComputableInPolyTime.idxOfWithInput hvs_p
          (ComputableInPolyTime.listGetDWithInput hsc (ComputableInPolyTime.const idx) 0)
      have hfin := ComputableInPolyTime.finite_cases (output := encBool) htag
        (branch := fun (s : AtomSym (L₁.sum L₂))
          (q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
            Constraint (AtomSym (L₁.sum L₂)) ℕ) =>
          match s with
          | .falsum => false
          | .eq =>
            let i := q.1.1.vars.idxOf (q.2.scope.getD 0 0)
            let j := q.1.1.vars.idxOf (q.2.scope.getD 1 0)
            le1 q.1.1.vars.length q.1.2 i j && le1 q.1.1.vars.length q.1.2 j i
          | .rel k (Sum.inl r) =>
            let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
              le1 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                (q.1.1.vars.idxOf (q.2.scope.getD b.1 0))
            (validMats₁ k r).any fun target => bits == target
          | .rel k (Sum.inr r) =>
            let bits := (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
              le2 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                (q.1.1.vars.idxOf (q.2.scope.getD b.1 0))
            (validMats₂ k r).any fun target => bits == target)
        (fun s => by
          cases s with
          | falsum => exact ComputableInPolyTime.const false
          | eq =>
            exact (hle1_gen hm_p hw_p (hidxAt 0) (hidxAt 1)).bool_and'
              (hle1_gen hm_p hw_p (hidxAt 1) (hidxAt 0))
          | rel k r =>
            rcases r with r | r
            · have hbits : ComputableInPolyTime
                  (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                      Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                    (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
                      le1 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                        (q.1.1.vars.idxOf (q.2.scope.getD b.1 0)))
                  encP (encList encBool) := by
                have hrows : ComputableInPolyTime
                    (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                        Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                      (List.finRange k).map fun a => (List.finRange k).map fun b =>
                        le1 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                          (q.1.1.vars.idxOf (q.2.scope.getD b.1 0)))
                    encP (encList (encList encBool)) :=
                  ComputableInPolyTime.mapConst (List.finRange k) fun a _ =>
                    ComputableInPolyTime.mapConst (List.finRange k) fun b _ =>
                      hle1_gen hm_p hw_p (hidxAt a.1) (hidxAt b.1)
                exact (ComputableInPolyTime.flatMapWithInput (f := fun _ l => l) hrows
                  (ComputableInPolyTime.snd encP (encList encBool))).of_enc_eq fun q => by
                    congr 1; rw [List.flatMap_map]
              exact ComputableInPolyTime.anyConst (validMats₁ k r) fun target _ =>
                ComputableInPolyTime.beq hbits
                  (ComputableInPolyTime.const (encOut := encList encBool) target)
            · have hbits : ComputableInPolyTime
                  (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                      Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                    (List.finRange k).flatMap fun a => (List.finRange k).map fun b =>
                      le2 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                        (q.1.1.vars.idxOf (q.2.scope.getD b.1 0)))
                  encP (encList encBool) := by
                have hrows : ComputableInPolyTime
                    (fun q : (CSP (AtomSym (L₁.sum L₂)) ℕ × List Bool) ×
                        Constraint (AtomSym (L₁.sum L₂)) ℕ =>
                      (List.finRange k).map fun a => (List.finRange k).map fun b =>
                        le2 q.1.1.vars.length q.1.2 (q.1.1.vars.idxOf (q.2.scope.getD a.1 0))
                          (q.1.1.vars.idxOf (q.2.scope.getD b.1 0)))
                    encP (encList (encList encBool)) :=
                  ComputableInPolyTime.mapConst (List.finRange k) fun a _ =>
                    ComputableInPolyTime.mapConst (List.finRange k) fun b _ =>
                      hle2_gen hm_p hw_p (hidxAt a.1) (hidxAt b.1)
                exact (ComputableInPolyTime.flatMapWithInput (f := fun _ l => l) hrows
                  (ComputableInPolyTime.snd encP (encList encBool))).of_enc_eq fun q => by
                    congr 1; rw [List.flatMap_map]
              exact ComputableInPolyTime.anyConst (validMats₂ k r) fun target _ =>
                ComputableInPolyTime.beq hbits
                  (ComputableInPolyTime.const (encOut := encList encBool) target))
      exact hfin.of_enc_eq fun q => rfl
    exact (((CSP.computableInPolyTime_validArity enc₁₂ atomArity).comp hF_in).bool_and'
      ((hord1.bool_and' hord2).bool_and' hord3)).bool_and' hcheckAll
  refine ⟨p, V, hV_poly, IsVerifier.of_padding ?_ ?_⟩
  · intro F w _ hV
    simp only [V, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true] at hV
    obtain ⟨⟨hWF, hord⟩, hck⟩ := hV
    simp only [checkOrder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at hord
    obtain ⟨⟨hord1, hord2⟩, hord3⟩ := hord
    let vs := F.vars
    let m := vs.length
    have hmem_is : ∀ i : Fin m, i.1 ∈ vs.zipIdx.map Prod.snd := fun i => by
      refine List.mem_map.mpr ⟨(vs[i.1], i.1), ?_, rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      simp [List.getElem?_eq_getElem i.2]
    let f1 (i j : Fin m) : Bool := le1 m w i.1 j.1
    let f2 (i j : Fin m) : Bool := le2 m w i.1 j.1
    have htot1 : ∀ i j : Fin m, f1 i j = true ∨ f1 j i = true := fun i j =>
      (hord1 i.1 (hmem_is i) j.1 (hmem_is j)).1.1
    have htot2 : ∀ i j : Fin m, f2 i j = true ∨ f2 j i = true := fun i j =>
      (hord1 i.1 (hmem_is i) j.1 (hmem_is j)).1.2
    have hker12 : ∀ i j : Fin m, (f1 i j && f1 j i) = (f2 i j && f2 j i) := fun i j =>
      (hord1 i.1 (hmem_is i) j.1 (hmem_is j)).2
    have htrans1 : ∀ i j k : Fin m, f1 i j = true → f1 j k = true → f1 i k = true := by
      intro i j k hij hjk
      have h := (hord2 i.1 (hmem_is i) j.1 (hmem_is j) k.1 (hmem_is k)).1
      dsimp only [f1] at hij hjk ⊢
      rcases h with hno | hyes
      · rw [hij, hjk] at hno; cases hno
      · exact hyes
    have htrans2 : ∀ i j k : Fin m, f2 i j = true → f2 j k = true → f2 i k = true := by
      intro i j k hij hjk
      have h := (hord2 i.1 (hmem_is i) j.1 (hmem_is j) k.1 (hmem_is k)).2
      dsimp only [f2] at hij hjk ⊢
      rcases h with hno | hyes
      · rw [hij, hjk] at hno; cases hno
      · exact hyes
    let rank1 (i : Fin m) : ℚ :=
      ((Finset.univ.filter fun k : Fin m => f1 k i = true ∧ f1 i k = false).card : ℚ)
    let rank2 (i : Fin m) : ℚ :=
      ((Finset.univ.filter fun k : Fin m => f2 k i = true ∧ f2 i k = false).card : ℚ)
    have hr1_iff : ∀ i j : Fin m, rank1 i ≤ rank1 j ↔ f1 i j = true :=
      preorder_rank_le_iff f1 htot1 htrans1
    have hr2_iff : ∀ i j : Fin m, rank2 i ≤ rank2 j ↔ f2 i j = true :=
      preorder_rank_le_iff f2 htot2 htrans2
    let σ₁ : ℕ → ℚ := fun v =>
      if h : v ∈ vs then rank1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else 0
    let σ₂ : ℕ → ℚ := fun v =>
      if h : v ∈ vs then rank2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr h⟩ else 0
    have hσ_ker : ∀ u ∈ vs, ∀ v ∈ vs, σ₁ u = σ₁ v ↔ σ₂ u = σ₂ v := by
      intro u hu v hv
      simp only [σ₁, σ₂, hu, hv, ↓reduceDIte]
      have h1 : rank1 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩ =
          rank1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ ↔
          (f1 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
            ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ &&
           f1 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
            ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩) = true := by
        rw [le_antisymm_iff, hr1_iff, hr1_iff, Bool.and_eq_true]
      have h2 : rank2 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩ =
          rank2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ ↔
          (f2 ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩
            ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩ &&
           f2 ⟨vs.idxOf v, List.idxOf_lt_length_iff.mpr hv⟩
            ⟨vs.idxOf u, List.idxOf_lt_length_iff.mpr hu⟩) = true := by
        rw [le_antisymm_iff, hr2_iff, hr2_iff, Bool.and_eq_true]
      rw [h1, h2, hker12]
    have hmat_inj : ∀ {k : ℕ} (m1 m2 : Fin k → Fin k → Bool),
        matToBits m1 = matToBits m2 → m1 = m2 := by
      intro k m1 m2 heq
      ext a b
      have hrow : ∀ (l : List (Fin k)),
          (l.flatMap fun u => (List.finRange k).map fun v => m1 u v) =
          (l.flatMap fun u => (List.finRange k).map fun v => m2 u v) →
          ∀ u ∈ l, ∀ v : Fin k, m1 u v = m2 u v := by
        intro l
        induction l with
        | nil => intro _ _ h; exact nomatch h
        | cons u l ih =>
          intro hfl
          simp only [List.flatMap_cons] at hfl
          have hlen_r : ((List.finRange k).map fun v => m1 u v).length =
              ((List.finRange k).map fun v => m2 u v).length := by simp
          obtain ⟨hhead, htail⟩ := List.append_inj hfl hlen_r
          intro u' hu' v
          rcases List.mem_cons.mp hu' with rfl | hu''
          · have hv := congrArg (·[v.1]?) hhead
            have hv_lt : v.1 < (List.finRange k).length := by simp [v.2]
            rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hv_lt,
              List.getElem_finRange] at hv
            exact Option.some.inj hv
          · exact ih htail u' hu'' v
      exact hrow (List.finRange k) heq a (List.mem_finRange a) b
    have hsat1 : InstanceSatisfied σ₁ (projectLeft F) := by
      intro c hc
      obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have hcc := hck c' hc'
      have hlen' := hWF c' hc'
      cases hr : c'.rel with
      | falsum => simp [checkConstraint, hr] at hcc
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        have hlen2 : c'.scope.length = 2 := by simpa [hr] using hlen'
        have h0 : 0 < c'.scope.length := by omega
        have h1 : 1 < c'.scope.length := by omega
        have hu : c'.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h0⟩
        have hv : c'.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h1⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some] at hcc
        rw [constraintHolds_eq_iff]
        refine ⟨hlen2, ?_⟩
        simp only [σ₁, hu, hv, ↓reduceDIte]
        exact le_antisymm ((hr1_iff _ _).mpr hcc.1) ((hr1_iff _ _).mpr hcc.2)
      | rel k r =>
        rcases r with r | r
        · simp only [hr, Option.some.injEq] at heq; subst heq
          have hlenk : c'.scope.length = k := by rw [hr] at hlen'; exact hlen'
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq] at hcc
          obtain ⟨target, ht_mem, hbits_eq⟩ := hcc
          obtain ⟨mat, hmat_mem, rfl⟩ := List.mem_map.mp ht_mem
          obtain ⟨_, x, hx_rel, hx_mat⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hmat_mem)
          have hmat_eq : (fun a b : Fin k => le1 m w (vs.idxOf (c'.scope.getD a.1 0))
              (vs.idxOf (c'.scope.getD b.1 0))) = mat :=
            hmat_inj _ mat hbits_eq
          rw [constraintHolds_rel_iff]
          refine ⟨hlenk, ?_⟩
          refine temporal_relation_of_order_equiv (htemp₁.definable_rel r) ?_ hx_rel
          intro a b
          have ha_lt : a.1 < c'.scope.length := hlenk ▸ a.2
          have hb_lt : b.1 < c'.scope.length := hlenk ▸ b.2
          have ha_mem : c'.scope[a.1]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem ha_lt⟩
          have hb_mem : c'.scope[b.1]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem hb_lt⟩
          have hle_ab : σ₁ (c'.scope[a.1]'ha_lt) ≤ σ₁ (c'.scope[b.1]'hb_lt) ↔ mat a b = true := by
            simp only [σ₁, ha_mem, hb_mem, ↓reduceDIte, hr1_iff]
            have hm_ab := congrFun (congrFun hmat_eq a) b
            simpa [f1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt] using congrArg (· = true) hm_ab
          rw [hle_ab, ← hx_mat a b, decide_eq_true_eq]
        · simp [hr] at heq
    have hsat2 : InstanceSatisfied σ₂ (projectRight F) := by
      intro c hc
      obtain ⟨c', hc', heq⟩ := List.mem_filterMap.mp hc
      have hcc := hck c' hc'
      have hlen' := hWF c' hc'
      cases hr : c'.rel with
      | falsum => simp [checkConstraint, hr] at hcc
      | eq =>
        simp only [hr, Option.some.injEq] at heq; subst heq
        have hlen2 : c'.scope.length = 2 := by simpa [hr] using hlen'
        have h0 : 0 < c'.scope.length := by omega
        have h1 : 1 < c'.scope.length := by omega
        have hu : c'.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h0⟩
        have hv : c'.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem h1⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some] at hcc
        rw [constraintHolds_eq_iff]
        refine ⟨hlen2, ?_⟩
        rw [← hσ_ker _ hu _ hv]
        simp only [σ₁, hu, hv, ↓reduceDIte]
        exact le_antisymm ((hr1_iff _ _).mpr hcc.1) ((hr1_iff _ _).mpr hcc.2)
      | rel k r =>
        rcases r with r | r
        · simp [hr] at heq
        · simp only [hr, Option.some.injEq] at heq; subst heq
          have hlenk : c'.scope.length = k := by rw [hr] at hlen'; exact hlen'
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq] at hcc
          obtain ⟨target, ht_mem, hbits_eq⟩ := hcc
          obtain ⟨mat, hmat_mem, rfl⟩ := List.mem_map.mp ht_mem
          obtain ⟨_, x, hx_rel, hx_mat⟩ := Finset.mem_filter.mp (Multiset.mem_toList.mp hmat_mem)
          have hmat_eq : (fun a b : Fin k => le2 m w (vs.idxOf (c'.scope.getD a.1 0))
              (vs.idxOf (c'.scope.getD b.1 0))) = mat :=
            hmat_inj _ mat hbits_eq
          rw [constraintHolds_rel_iff]
          refine ⟨hlenk, ?_⟩
          refine temporal_relation_of_order_equiv (htemp₂.definable_rel r) ?_ hx_rel
          intro a b
          have ha_lt : a.1 < c'.scope.length := hlenk ▸ a.2
          have hb_lt : b.1 < c'.scope.length := hlenk ▸ b.2
          have ha_mem : c'.scope[a.1]'ha_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem ha_lt⟩
          have hb_mem : c'.scope[b.1]'hb_lt ∈ vs :=
            List.mem_flatMap.mpr ⟨c', hc', List.getElem_mem hb_lt⟩
          have hle_ab : σ₂ (c'.scope[a.1]'ha_lt) ≤ σ₂ (c'.scope[b.1]'hb_lt) ↔ mat a b = true := by
            simp only [σ₂, ha_mem, hb_mem, ↓reduceDIte, hr2_iff]
            have hm_ab := congrFun (congrFun hmat_eq a) b
            simpa [f2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
              List.getElem?_eq_getElem hb_lt] using congrArg (· = true) hm_ab
          rw [hle_ab, ← hx_mat a b, decide_eq_true_eq]
    let Vset : Finset ℕ := vs.toFinset
    let reps : Finset ℕ := (Vset.image σ₁).image fun q =>
      if h : ∃ v ∈ Vset, σ₁ v = q then h.choose else 0
    have hreps_sub : reps ⊆ Vset := by
      intro v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have hex : ∃ x ∈ Vset, σ₁ x = σ₁ w := ⟨w, hw, rfl⟩
      simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.1
    have hreps_inj1 : Set.InjOn σ₁ reps := by
      intro a ha b hb hab
      obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨qb, hqb, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨wa, hwa, rfl⟩ := Finset.mem_image.mp hqa
      obtain ⟨wb, hwb, rfl⟩ := Finset.mem_image.mp hqb
      have hexa : ∃ x ∈ Vset, σ₁ x = σ₁ wa := ⟨wa, hwa, rfl⟩
      have hexb : ∃ x ∈ Vset, σ₁ x = σ₁ wb := ⟨wb, hwb, rfl⟩
      simp only [hexa, hexb, ↓reduceDIte] at hab ⊢
      have hqeq : σ₁ wa = σ₁ wb :=
        hexa.choose_spec.2.symm.trans (hab.trans hexb.choose_spec.2)
      congr 1; simp [hqeq]
    have hreps_inj2 : Set.InjOn σ₂ reps := fun a ha b hb hab =>
      hreps_inj1 ha hb ((hσ_ker a (List.mem_toFinset.mp (hreps_sub ha))
        b (List.mem_toFinset.mp (hreps_sub hb))).mpr hab)
    obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset reps σ₁ σ₂ hreps_inj1 hreps_inj2
    have hπ_all : ∀ v ∈ vs, π (σ₁ v) = σ₂ v := by
      intro v hv
      have hvV : v ∈ Vset := List.mem_toFinset.mpr hv
      have hex : ∃ x ∈ Vset, σ₁ x = σ₁ v := ⟨v, hvV, rfl⟩
      let r := hex.choose
      have hr_in : r ∈ reps := by
        refine Finset.mem_image.mpr ⟨σ₁ v, Finset.mem_image_of_mem σ₁ hvV, ?_⟩
        simp [hex, r]
      have hr_eq1 : σ₁ r = σ₁ v := hex.choose_spec.2
      have hr_eq2 : σ₂ r = σ₂ v :=
        (hσ_ker r (List.mem_toFinset.mp hex.choose_spec.1) v hv).mp hr_eq1
      rw [← hr_eq1, hπ r hr_in, hr_eq2]
    let stSum : (L₁.sum L₂).Structure ℚ :=
      @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ (permTransportStructure L₂ π)
    have hMun := model_union_permTransport (L₁ := L₁) (L₂ := L₂) (st₁ := st₁) (st₂ := st₂) π
    refine @mem_theoryCSP_of_model (L₁.sum L₂) _ ℚ inferInstance stSum hMun F hWF σ₁ ?_
    rw [instanceSatisfied_sum_iff]
    refine ⟨hsat1, ?_⟩
    change @InstanceSatisfied L₂ ℚ (permTransportStructure L₂ π) σ₁ (projectRight F)
    rw [← @InstanceSatisfied.map_equiv L₂ ℚ ℚ (permTransportStructure L₂ π) st₂
      (permTransportEquiv L₂ π) σ₁ (projectRight F)]
    exact (InstanceSatisfied.congr fun v hv => hπ_all v (mem_vars_of_mem_projectRight hv)).mpr hsat2
  · intro F hFmem
    have hWF := hFmem.1
    have hcat₁ := IsTemporalStructure.isOmegaCategorical L₁
    have hcat₂ := IsTemporalStructure.isOmegaCategorical L₂
    have hna₁ := IsTemporalStructure.hasNoAlgebraicity L₁
    have hna₂ := IsTemporalStructure.hasNoAlgebraicity L₂
    obtain ⟨stB, hgc⟩ :=
      exists_isGenericCombination_of_hasNoAlgebraicity (L₁ := L₁) (L₂ := L₂) (M₁ := ℚ) (M₂ := ℚ)
        hcat₁ hcat₂ hna₁ hna₂
    rw [← @structureCSP_genericCombination_eq_union L₁ L₂ ℚ ℚ ℚ st₁ st₂ stB
      inferInstance inferInstance inferInstance hcat₁ hcat₂ hgc] at hFmem
    obtain ⟨_, σ, hσ⟩ := hFmem
    obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := @IsGenericCombination.reduct_equivs L₁ L₂ ℚ st₁ ℚ st₂ ℚ stB hgc
      hcat₁ hcat₂
    let stB1 : L₁.Structure ℚ := @leftReduct L₁ L₂ ℚ stB
    let stB2 : L₂.Structure ℚ := @rightReduct L₁ L₂ ℚ stB
    rcases (@instanceSatisfied_sum_iff L₁ L₂ ℚ stB σ F).mp hσ with ⟨hB1, hB2⟩
    let σ₁ : ℕ → ℚ := e₁ ∘ σ
    let σ₂ : ℕ → ℚ := e₂ ∘ σ
    have hsat1 : @InstanceSatisfied L₁ ℚ st₁ σ₁ (projectLeft F) :=
      (@InstanceSatisfied.map_equiv L₁ ℚ ℚ stB1 st₁ e₁ σ (projectLeft F)).mpr hB1
    have hsat2 : @InstanceSatisfied L₂ ℚ st₂ σ₂ (projectRight F) :=
      (@InstanceSatisfied.map_equiv L₂ ℚ ℚ stB2 st₂ e₂ σ (projectRight F)).mpr hB2
    let vs := F.vars
    let m := vs.length
    let u1 : List Bool := (List.finRange m).flatMap fun i => (List.finRange m).map fun j =>
      decide (σ₁ vs[i.1] ≤ σ₁ vs[j.1])
    let u2 : List Bool := (List.finRange m).flatMap fun i => (List.finRange m).map fun j =>
      decide (σ₂ vs[i.1] ≤ σ₂ vs[j.1])
    have hu1_len : u1.length = m * m := by
      simp [u1, List.length_flatMap, List.map_const', List.sum_replicate]
    have hu2_len : u2.length = m * m := by
      simp [u2, List.length_flatMap, List.map_const', List.sum_replicate]
    have hu_len : (u1 ++ u2).length ≤ p.eval (encCSP enc₁₂ encNat F).length := by
      have hm_le := length_cspVars_le_length_encCSP enc₁₂ F
      simp only [List.length_append, hu1_len, hu2_len, p, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sq]
      nlinarith
    have hget_flat : ∀ (g : Fin m → Fin m → Bool) (i j : Fin m),
        ((List.finRange m).flatMap fun a => (List.finRange m).map fun b => g a b)[i.1 * m + j.1]? =
          some (g i j) := by
      intro g i j
      have hgen : ∀ (l : List (Fin m)) (k : ℕ) (hk : k < l.length),
          (l.flatMap fun a => (List.finRange m).map fun b => g a b)[k * m + j.1]? =
            some (g l[k] j) := by
        intro l
        induction l with
        | nil => intro _ hk; exact absurd hk (Nat.not_lt_zero _)
        | cons a l ih =>
          intro k hk
          cases k with
          | zero =>
            simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
            have hlt : j.1 < ((List.finRange m).map fun b => g a b).length := by simp [j.2]
            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
            simp
          | succ k =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hlen_a : ((List.finRange m).map fun b => g a b).length = m := by simp
            have hge : ((List.finRange m).map fun b => g a b).length ≤ (k + 1) * m + j.1 := by
              rw [hlen_a]; nlinarith
            rw [List.getElem?_append_right hge, hlen_a]
            have hsub : (k + 1) * m + j.1 - m = k * m + j.1 := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hsub]
            exact ih k (Nat.lt_of_succ_lt_succ hk)
      simpa using hgen (List.finRange m) i.1 (by simp [i.2])
    refine ⟨u1 ++ u2, hu_len, fun pad => ?_⟩
    let w := (u1 ++ u2) ++ List.replicate pad false
    have hle1_val : ∀ i j : Fin m, le1 m w i.1 j.1 = decide (σ₁ vs[i.1] ≤ σ₁ vs[j.1]) := by
      intro i j
      have hlt : i.1 * m + j.1 < u1.length := by rw [hu1_len]; nlinarith [i.2, j.2]
      dsimp only [le1, w]
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left hlt,
        hget_flat _ i j]
      rfl
    have hle2_val : ∀ i j : Fin m, le2 m w i.1 j.1 = decide (σ₂ vs[i.1] ≤ σ₂ vs[j.1]) := by
      intro i j
      have hge : u1.length ≤ m * m + i.1 * m + j.1 := by rw [hu1_len]; omega
      have hlt : i.1 * m + j.1 < u2.length := by rw [hu2_len]; nlinarith [i.2, j.2]
      dsimp only [le2, w]
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right hge, hu1_len]
      have hsub : m * m + i.1 * m + j.1 - m * m = i.1 * m + j.1 := by omega
      rw [hsub, List.getElem?_append_left hlt, hget_flat _ i j]
      rfl
    have hzip_lt : ∀ p ∈ vs.zipIdx, p.2 < m ∧ vs[p.2]? = some p.1 := fun p hp => by
      have hget := (List.mem_zipIdx_iff_getElem? (l := vs)).mp hp
      exact ⟨by rcases hq : vs[p.2]? with _ | val
                · simp [hq] at hget
                · exact (List.getElem?_eq_some_iff.mp hq).1, hget⟩
    have his_lt : ∀ i ∈ vs.zipIdx.map Prod.snd, i < m := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      exact (hzip_lt p hp).1
    simp only [V, Bool.and_eq_true, CSP.validArity_eq_true_iff, List.all_eq_true]
    refine ⟨⟨hWF, ?_⟩, ?_⟩
    · simp only [checkOrder, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨fun i hi j hj => ?_, fun i hi j hj k hk => ?_⟩, fun p hp q hq => ?_⟩
      · let ii : Fin m := ⟨i, his_lt i hi⟩
        let jj : Fin m := ⟨j, his_lt j hj⟩
        rw [hle1_val ii jj, hle1_val jj ii, hle2_val ii jj, hle2_val jj ii]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rcases le_total (σ₁ (vs[ii.1]'ii.2)) (σ₁ (vs[jj.1]'jj.2)) with h | h <;> simp [h]
        · rcases le_total (σ₂ (vs[ii.1]'ii.2)) (σ₂ (vs[jj.1]'jj.2)) with h | h <;> simp [h]
        · rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, ← le_antisymm_iff, σ₁, σ₂,
            Function.comp_apply]
          let f₁ : ℚ ≃ ℚ := @FirstOrder.Language.Equiv.toEquiv L₁ ℚ ℚ stB1 st₁ e₁
          let f₂ : ℚ ≃ ℚ := @FirstOrder.Language.Equiv.toEquiv L₂ ℚ ℚ stB2 st₂ e₂
          exact f₁.injective.eq_iff.trans f₂.injective.eq_iff.symm
      · let ii : Fin m := ⟨i, his_lt i hi⟩
        let jj : Fin m := ⟨j, his_lt j hj⟩
        let kk : Fin m := ⟨k, his_lt k hk⟩
        rw [hle1_val ii jj, hle1_val jj kk, hle1_val ii kk,
          hle2_val ii jj, hle2_val jj kk, hle2_val ii kk]
        constructor
        · by_cases h : σ₁ (vs[ii.1]'ii.2) ≤ σ₁ (vs[jj.1]'jj.2) ∧
              σ₁ (vs[jj.1]'jj.2) ≤ σ₁ (vs[kk.1]'kk.2)
          · right; exact decide_eq_true (h.1.trans h.2)
          · left
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h
        · by_cases h : σ₂ (vs[ii.1]'ii.2) ≤ σ₂ (vs[jj.1]'jj.2) ∧
              σ₂ (vs[jj.1]'jj.2) ≤ σ₂ (vs[kk.1]'kk.2)
          · right; exact decide_eq_true (h.1.trans h.2)
          · left
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            exact not_and_or.mp h
      · obtain ⟨hp_lt, hp_get⟩ := hzip_lt p hp
        obtain ⟨hq_lt, hq_get⟩ := hzip_lt q hq
        by_cases h1 : p.1 = q.1
        · right
          have hp_eq : vs[p.2]'hp_lt = p.1 :=
            Option.some.inj (by simpa [List.getElem?_eq_getElem hp_lt] using hp_get)
          have hq_eq : vs[q.2]'hq_lt = q.1 :=
            Option.some.inj (by simpa [List.getElem?_eq_getElem hq_lt] using hq_get)
          rw [hle1_val ⟨p.2, hp_lt⟩ ⟨q.2, hq_lt⟩, hle1_val ⟨q.2, hq_lt⟩ ⟨p.2, hp_lt⟩]
          simp [hp_eq, hq_eq, h1]
        · left; exact beq_false_of_ne h1
    · intro c hcF
      have hlen_c := hWF c hcF
      cases hr : c.rel with
      | falsum =>
        have hmem : ⟨.falsum, c.scope⟩ ∈ projectLeft F :=
          List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
        exact False.elim (hsat1 _ hmem)
      | eq =>
        have hmem : ⟨.eq, c.scope⟩ ∈ projectLeft F :=
          List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
        have hsat := hsat1 _ hmem
        rw [@constraintHolds_eq_iff _ _ st₁] at hsat
        obtain ⟨hlen2, heq⟩ := hsat
        have h0 : 0 < c.scope.length := by omega
        have h1 : 1 < c.scope.length := by omega
        have hu : c.scope[0]'h0 ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h0⟩
        have hv : c.scope[1]'h1 ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem h1⟩
        let iu : Fin m := ⟨vs.idxOf (c.scope[0]'h0), List.idxOf_lt_length_iff.mpr hu⟩
        let iv : Fin m := ⟨vs.idxOf (c.scope[1]'h1), List.idxOf_lt_length_iff.mpr hv⟩
        simp only [checkConstraint, hr, Bool.and_eq_true, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h0, List.getElem?_eq_getElem h1, Option.getD_some]
        rw [hle1_val iu iv, hle1_val iv iu]
        simp [iu, iv, List.getElem_idxOf, heq]
      | rel k r =>
        rcases r with r | r
        · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectLeft F :=
            List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
          have hsat := hsat1 _ hmem
          rw [@constraintHolds_rel_iff _ _ st₁] at hsat
          obtain ⟨hlenk, hrel⟩ := hsat
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq]
          let mat : Fin k → Fin k → Bool := fun a b =>
            decide (σ₁ (c.scope[a.1]'(hlenk ▸ a.2)) ≤ σ₁ (c.scope[b.1]'(hlenk ▸ b.2)))
          refine ⟨matToBits mat, List.mem_map.mpr ⟨mat, Multiset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hrel, fun _ _ => rfl⟩), rfl⟩, ?_⟩
          congr 1; funext a; congr 1; funext b
          have ha_lt : a.1 < c.scope.length := hlenk ▸ a.2
          have hb_lt : b.1 < c.scope.length := hlenk ▸ b.2
          have ha : c.scope[a.1]'ha_lt ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem ha_lt⟩
          have hb : c.scope[b.1]'hb_lt ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem hb_lt⟩
          let ia : Fin m := ⟨vs.idxOf (c.scope[a.1]'ha_lt), List.idxOf_lt_length_iff.mpr ha⟩
          let ib : Fin m := ⟨vs.idxOf (c.scope[b.1]'hb_lt), List.idxOf_lt_length_iff.mpr hb⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getElem?_eq_getElem hb_lt, Option.getD_some]
          rw [hle1_val ia ib]
          simp [ia, ib, List.getElem_idxOf, mat]
        · have hmem : ⟨.rel k r, c.scope⟩ ∈ projectRight F :=
            List.mem_filterMap.mpr ⟨c, hcF, by simp [hr]⟩
          have hsat := hsat2 _ hmem
          rw [@constraintHolds_rel_iff _ _ st₂] at hsat
          obtain ⟨hlenk, hrel⟩ := hsat
          simp only [checkConstraint, hr, List.any_eq_true, beq_iff_eq]
          let mat : Fin k → Fin k → Bool := fun a b =>
            decide (σ₂ (c.scope[a.1]'(hlenk ▸ a.2)) ≤ σ₂ (c.scope[b.1]'(hlenk ▸ b.2)))
          refine ⟨matToBits mat, List.mem_map.mpr ⟨mat, Multiset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hrel, fun _ _ => rfl⟩), rfl⟩, ?_⟩
          congr 1; funext a; congr 1; funext b
          have ha_lt : a.1 < c.scope.length := hlenk ▸ a.2
          have hb_lt : b.1 < c.scope.length := hlenk ▸ b.2
          have ha : c.scope[a.1]'ha_lt ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem ha_lt⟩
          have hb : c.scope[b.1]'hb_lt ∈ vs := List.mem_flatMap.mpr ⟨c, hcF, List.getElem_mem hb_lt⟩
          let ia : Fin m := ⟨vs.idxOf (c.scope[a.1]'ha_lt), List.idxOf_lt_length_iff.mpr ha⟩
          let ib : Fin m := ⟨vs.idxOf (c.scope[b.1]'hb_lt), List.idxOf_lt_length_iff.mpr hb⟩
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt,
            List.getElem?_eq_getElem hb_lt, Option.getD_some]
          rw [hle2_val ia ib]
          simp [ia, ib, List.getElem_idxOf, mat]

/-- Every finite-signature temporal CSP lies in `Cslib.Complexity.NP`, proved on standard Lean
axioms by reducing to the disjoint union with the empty language. -/
theorem structureCSP_temporal_mem_NP (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [IsTemporalStructure L] (enc : AtomSym L ↪ List Bool) :
    StructureCSP L ℚ ∈ NP (encCSP enc encNat) := by
  let _ : Language.empty.IsRelational := fun _ => Empty.instIsEmpty
  let _ : Language.empty.Structure ℚ :=
    { funMap := fun f => isEmptyElim f, RelMap := fun r => isEmptyElim r }
  let _ : IsTemporalStructure Language.empty := ⟨fun r => isEmptyElim r⟩
  let _ : Finite (AtomSym Language.empty) := by
    let f : AtomSym Language.empty → Bool
      | .falsum => false
      | .eq => true
      | .rel _ r => isEmptyElim r
    refine Finite.of_injective f fun a b hab => ?_
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl
      | eq => simp [f] at hab
      | rel _ r => exact isEmptyElim r
    | eq =>
      cases b with
      | falsum => simp [f] at hab
      | eq => rfl
      | rel _ r => exact isEmptyElim r
    | rel _ r => exact isEmptyElim r
  let toL : AtomSym (L.sum Language.empty) → AtomSym L
    | .falsum => .falsum
    | .eq => .eq
    | .rel k (Sum.inl r) => .rel k r
    | .rel _ (Sum.inr r) => isEmptyElim r
  let fromL : AtomSym L → AtomSym (L.sum Language.empty)
    | .falsum => .falsum
    | .eq => .eq
    | .rel k r => .rel k (Sum.inl r)
  let eqv : AtomSym (L.sum Language.empty) ≃ AtomSym L :=
    { toFun := toL
      invFun := fromL
      left_inv := fun s => by
        cases s with
        | falsum => rfl | eq => rfl
        | rel _ r => cases r with | inl _ => rfl | inr r => exact isEmptyElim r
      right_inv := fun s => by cases s <;> rfl }
  let encSum : AtomSym (L.sum Language.empty) ↪ List Bool := eqv.toEmbedding.trans enc
  have hNP_sum := theoryCSP_union_temporal_mem_NP L Language.empty encSum
  refine PolyTimeReducible.mem_NP ?_ hNP_sum
  refine ⟨embedLeft (L₁ := L) (L₂ := Language.empty), ?_, ?_⟩
  · have hmap : ComputableInPolyTime fromL enc encSum := ComputableInPolyTime.of_finite _
    have hbody : ComputableInPolyTime
        (fun p : CSP (AtomSym L) ℕ × Constraint (AtomSym L) ℕ =>
          (⟨fromL p.2.rel, p.2.scope⟩ : Constraint (AtomSym (L.sum Language.empty)) ℕ))
        (encPair (encCSP enc encNat) (encConstraint enc encNat))
        (encConstraint encSum encNat) :=
      encConstraint_mk_polyTime
        (hmap.comp (encConstraint_rel_polyTime
          (ComputableInPolyTime.snd (encCSP enc encNat) (encConstraint enc encNat))))
        (encConstraint_scope_polyTime
          (ComputableInPolyTime.snd (encCSP enc encNat) (encConstraint enc encNat)))
    exact (ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id'
      ComputableInPolyTime.id').of_enc_eq fun F => by
        congr 1
        induction F with
        | nil => rfl
        | cons c F ih =>
          rcases c with ⟨rel, sc⟩
          cases rel <;> exact congrArg (_ :: ·) ih
  · intro F
    have hproj : projectLeft (embedLeft (L₂ := Language.empty) F) = F := by
      induction F with
      | nil => rfl
      | cons c F ih =>
        rcases c with ⟨rel, sc⟩
        cases rel <;> exact congrArg (_ :: ·) ih
    have hWF_iff : F.WellFormed (atomArity (L := L)) ↔
        (embedLeft (L₂ := Language.empty) F).WellFormed
          (atomArity (L := L.sum Language.empty)) := by
      constructor
      · intro h c hc
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        have h0 := h c₀ hc₀
        rcases c₀ with ⟨rel, sc⟩
        cases rel <;> exact h0
      · intro h c hc
        have h' := h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
        rcases c with ⟨rel, sc⟩
        cases rel <;> exact h'
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      let stSum : (L.sum Language.empty).Structure ℚ :=
        @PaperLib.ModelTheory.sumStructure L Language.empty ℚ inferInstance inferInstance
      have hM1 : @Theory.Model (L.sum Language.empty) ℚ stSum
          ((LHom.sumInl : L →ᴸ L.sum Language.empty).onTheory (L.completeTheory ℚ)) := by
        have : @LHom.IsExpansionOn L (L.sum Language.empty) LHom.sumInl ℚ inferInstance stSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L (L.sum Language.empty) ℚ inferInstance stSum
          LHom.sumInl this _).mpr inferInstance
      have hM2 : @Theory.Model (L.sum Language.empty) ℚ stSum
          ((LHom.sumInr : Language.empty →ᴸ L.sum Language.empty).onTheory
            (Language.empty.completeTheory ℚ)) := by
        have : @LHom.IsExpansionOn Language.empty (L.sum Language.empty) LHom.sumInr ℚ
            inferInstance stSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model Language.empty (L.sum Language.empty) ℚ inferInstance stSum
          LHom.sumInr this _).mpr inferInstance
      have hMun : @Theory.Model (L.sum Language.empty) ℚ stSum
          (unionOfTheories (L.completeTheory ℚ) (Language.empty.completeTheory ℚ)) :=
        model_unionOfTheories_iff.mpr ⟨hM1, hM2⟩
      refine @mem_theoryCSP_of_model (L.sum Language.empty) _ ℚ inferInstance stSum hMun
        (embedLeft F) (hWF_iff.mp hWF) σ ?_
      intro c hc
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
      have h0 := hσ c₀ hc₀
      rcases c₀ with ⟨rel, sc⟩
      cases rel with
      | falsum => exact h0
      | eq => exact h0
      | rel k r => exact h0
    · intro hmem
      obtain ⟨N, hne, hst, hNT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
      have hN1 : @Theory.Model L N (leftReduct L Language.empty N) (L.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn L (L.sum Language.empty) LHom.sumInl N
            (leftReduct L Language.empty N) _ :=
          LHom.isExpansionOn_reduct LHom.sumInl N
        exact (@LHom.onTheory_model L (L.sum Language.empty) N (leftReduct L Language.empty N)
          _ LHom.sumInl _ _).mp (Theory.model_union_iff.mp hNT).1
      have hF1 : @InstanceSatisfied L N (leftReduct L Language.empty N) σ F := by
        rw [← hproj]; exact ((instanceSatisfied_sum_iff σ _).mp hσ).1
      rw [structureCSP_eq_theoryCSP_completeTheory]
      exact @mem_theoryCSP_of_model L (L.completeTheory ℚ) N hne
        (leftReduct L Language.empty N) hN1 F (hWF_iff.mpr hmem.1) σ hF1

end PaperLib.CSP

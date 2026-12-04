module

public import PaperLib.Computability.TuringDegree.Enumeration.AcceptableNumbering
public import PaperLib.Computability.Halting.CreativeProductive
public import PaperLib.Computability.Halting.RiceShapiro

import PaperLib.Computability.Halting.MyhillIsomorphism
import Mathlib.Computability.Halting
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Option.Basic
import Mathlib.Data.Part
import Mathlib.Data.PFun
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.TFAE
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.List
import TauCeti.Computability.RE
import TauCeti.Data.PFun.Basic

/-!
# Kleene's Second Recursion Theorem, Rice–Shapiro Theorem, and Myhill's Isomorphism Theorem

This module develops four central structural theorems of classical computability theory over
arbitrary acceptable unary numberings `φ : ℕ → ℕ →. ℕ` of the partial computable unary functions
$\mathcal{P}^{(1)}$, proved entirely under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers:

1. **Acceptable unary numberings and Kleene's Second Recursion Theorem** (Kleene 1938):
   `IsAcceptableUnary φ` packages unary acceptability via
   `PaperLib.Computability.IsAcceptableNumbering 1`,
   instantiated by `stdUnary` (`Denumerable.ofNat Nat.Partrec.Code`). Using unary and binary
   $s$-$m$-$n$ parameterization, we construct an effective uniform fixed-point operator
   `fix : ℕ → ℕ` (`exists_uniform_kleene_fix`) satisfying
   $\varphi_{\mathrm{fix}(e)}(x) = \varphi_e(\mathrm{fix}(e)) \gg\!= (\lambda y,\, \varphi_y(x))$,
   yielding `kleene_secondRecursion_fixedPoint`, the parametric uniform family theorem
   `kleene_secondRecursion_parametric`, and the `Nat.Partrec.Code` specializations.
2. **Rice's Undecidability Theorem** (Rice 1953):
   For any acceptable unary numbering `φ` and extensional index set `IsExtensionalIndex φ A`,
   `rice_undecidable_of_nontrivial_extensional` deduces directly from
   `kleene_secondRecursion_fixedPoint` that every nontrivial extensional index set is undecidable,
   and `rice_computablePred_iff_empty_or_univ` characterizes decidable extensional index sets.
3. **The Full Rice–Shapiro Theorem** (Rice 1956, Shapiro 1956):
   Representing finite partial functions by association lists `finitePartFun L`, we prove
   monotonicity and finite compactness directly from `kleene_secondRecursion_fixedPoint` and
   step-bounded evaluation `Nat.Partrec.Code.evaln` (`riceShapiro_mono_and_compact`), establish the
   full bidirectional characterization `riceShapiro_ceIndexSet_finiteCompact_iff`, deduce the
   finite-domain formulation and classical non-c.e./c.e. index-set corollaries, and bridge to
   `Nat.Partrec.Code.indexSet`.
4. **Myhill's Creative / One-One Complete Isomorphism Theorem** (Myhill 1955):
   Using parametric Kleene recursion and program padding `Nat.Partrec.Code.pad`, we prove directly
   that every creative set `C : Set ℕ` is one-one complete (`isOneOneComplete_of_isCreative`),
   prove that the diagonal halting index set `haltingIndexSet φ` is creative and one-one complete,
   and combine this with the effective Cantor–Bernstein back-and-forth permutation
   `Equiv.myhillNat` to establish the four-way equivalence
   `myhill_creative_oneOneComplete_isomorphism` and computable isomorphism of any two creative or
   one-one complete subsets of `ℕ`.
-/

public section

namespace PaperLib.Computability.Partrec

open Nat.Partrec (Code)
open Encodable (encode)
open Denumerable (ofNat)

/-! ### Private Computability Helpers -/

private lemma computable_fin1_apply : Computable (fun v : Fin 1 → ℕ ↦ v 0) :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).to_comp

private lemma computable_fin1_const : Computable (fun x : ℕ ↦ (fun _ : Fin 1 ↦ x)) := by
  have h : Primrec (fun x : ℕ ↦ (fun _ : Fin 1 ↦ x)) :=
    Primrec.fin_curry.mpr Primrec.fst
  exact h.to_comp

private lemma computable_fin2_apply (i : Fin 2) : Computable (fun v : Fin 2 → ℕ ↦ v i) :=
  (Primrec.fin_app.comp Primrec.id (Primrec.const i)).to_comp

private lemma fin1_eta (v : Fin 1 → ℕ) : (fun _ : Fin 1 ↦ v 0) = v := by
  funext i
  exact congrArg v (Fin.eq_zero i).symm

private lemma partrec_ofOption {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} (hf : Computable f) : Partrec (fun a ↦ Part.ofOption (f a)) :=
  (Computable.ofOption hf).of_eq fun _ ↦ rfl

private lemma rePred_exists_code {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Code, ∀ a : α, p a ↔ (c.eval (encode a)).Dom := by
  have hmap : Partrec fun a : α ↦ (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ) :=
    hp.map (Computable.const (0 : ℕ)).to₂
  have hf : Partrec fun n : ℕ ↦
      (Encodable.decode (α := α) n : Part α).bind
        fun a ↦ (Part.assert (p a) fun _ ↦ Part.some ()).map fun _ ↦ (0 : ℕ) :=
    Computable.decode.ofOption.bind (hmap.comp Computable.snd).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨c, fun a ↦ ?_⟩
  have h := congrFun hc (encode a)
  rw [h, Encodable.encodek]
  simp [Part.assert]

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∧ q a) :=
  REPred.and hp hq

private lemma rePred_exists_nat {α : Type*} [Primcodable α] {p : α → ℕ → Prop}
    (hp : REPred fun q : α × ℕ ↦ p q.1 q.2) : REPred (fun a ↦ ∃ n : ℕ, p a n) := by
  obtain ⟨c, hc⟩ := rePred_exists_code hp
  have hev : Computable (fun q : α × ℕ ↦
      c.evaln (Nat.unpair q.2).1 (encode (q.1, (Nat.unpair q.2).2))) :=
    Code.primrec_evaln.to_comp.comp
      ((Computable.pair
          (Computable.fst.comp (Computable.unpair.comp Computable.snd))
          (Computable.const c)).pair
        (Computable.encode.comp
          (Computable.pair Computable.fst
            (Computable.snd.comp (Computable.unpair.comp Computable.snd)))))
  have h1 : Computable (fun q : α × ℕ ↦
      (c.evaln (Nat.unpair q.2).1 (encode (q.1, (Nat.unpair q.2).2))).isSome) :=
    Primrec.option_isSome.to_comp.comp hev
  have hdec : ComputablePred (fun q : α × ℕ ↦
      (c.evaln (Nat.unpair q.2).1 (encode (q.1, (Nat.unpair q.2).2))).isSome = true) :=
    ComputablePred.computable_iff.mpr ⟨_, h1, rfl⟩
  refine (ComputablePred.rePred_exists
    (p := fun a m ↦
      (c.evaln (Nat.unpair m).1 (encode (a, (Nat.unpair m).2))).isSome = true) hdec).of_eq
    fun a ↦ ?_
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hm
    refine ⟨(Nat.unpair m).2, (hc (a, (Nat.unpair m).2)).mpr ?_⟩
    exact Part.dom_iff_mem.mpr ⟨y, Code.evaln_sound hy⟩
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc (a, n)).mp hn)
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hy
    refine ⟨Nat.pair k n, ?_⟩
    have hsome : (c.evaln k (encode (a, n))).isSome = true := Option.isSome_iff_exists.mpr ⟨y, hk⟩
    simpa [Nat.unpair_pair] using hsome

private lemma lookup_eq_find_map (L : List (ℕ × ℕ)) (x : ℕ) :
    L.lookup x = (L.find? (fun p ↦ p.1 == x)).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup, List.find?]
    by_cases h : x = a
    · subst h
      simp
    · have h1 : (x == a) = false := beq_false_of_ne h
      have h2 : (a == x) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, ih]

private lemma lookup_map_pair (S : List ℕ) (g : ℕ → ℕ) (x : ℕ) :
    (S.map fun a ↦ (a, g a)).lookup x = if x ∈ S then some (g x) else none := by
  induction S with
  | nil => simp
  | cons a tl ih =>
    by_cases hx : x = a
    · subst hx
      simp
    · have hbeq : (x == a) = false := beq_false_of_ne hx
      simp [List.lookup, hbeq, hx, ih]

private lemma mem_of_lookup_eq_some {L : List (ℕ × ℕ)} {x y : ℕ}
    (h : L.lookup x = some y) : (x, y) ∈ L := by
  induction L with
  | nil => simp at h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.lookup] at h
    by_cases hxa : x = a
    · subst hxa
      have hby : b = y := by simpa using h
      subst hby
      exact List.mem_cons_self
    · have hbeq : (x == a) = false := beq_false_of_ne hxa
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

private lemma primrec₂_list_lookup : Primrec₂ (fun (L : List (ℕ × ℕ)) (x : ℕ) ↦ L.lookup x) := by
  have hfind : Primrec (fun p : List (ℕ × ℕ) × ℕ ↦ p.1.find? (fun q ↦ q.1 == p.2)) :=
    Primrec.list_find? Primrec.fst
      (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  have hmap : Primrec (fun p : List (ℕ × ℕ) × ℕ ↦
      (p.1.find? (fun q ↦ q.1 == p.2)).map Prod.snd) :=
    Primrec.option_map hfind (Primrec.snd.comp Primrec.snd)
  exact hmap.of_eq fun p ↦ (lookup_eq_find_map p.1 p.2).symm

private def subfunCheckPair (cφ : Code) (e k : ℕ) (L : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool :=
  Option.casesOn (L.lookup p.1) true (fun y ↦ decide (cφ.evaln k (Nat.pair e p.1) = some y))

private def subfunCheck (cφ : Code) (q : (ℕ × List (ℕ × ℕ)) × ℕ) : Bool :=
  q.1.2.foldl (fun acc p ↦ acc && subfunCheckPair cφ q.1.1 q.2 q.1.2 p) true

private lemma primrec_subfunCheckPair (cφ : Code) :
    Primrec (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) ↦
      subfunCheckPair cφ z.1.1.1 z.1.2 z.1.1.2 z.2) := by
  have hlook : Primrec (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) ↦ z.1.1.2.lookup z.2.1) :=
    primrec₂_list_lookup.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  have hev : Primrec (fun z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) ↦
      cφ.evaln z.1.2 (Nat.pair z.1.1.1 z.2.1)) :=
    Code.primrec_evaln.comp
      ((Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.const cφ)).pair
        (Primrec₂.natPair.comp
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)))
  have hdec : Primrec₂ (fun (z : ((ℕ × List (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) (y : ℕ) ↦
      decide (cφ.evaln z.1.2 (Nat.pair z.1.1.1 z.2.1) = some y)) :=
    Primrec.to₂ (Primrec.eq.decide.comp (hev.comp Primrec.fst)
      (Primrec.option_some.comp Primrec.snd))
  exact Primrec.option_casesOn hlook (Primrec.const true) hdec

private lemma primrec_subfunCheck (cφ : Code) : Primrec (subfunCheck cφ) := by
  have hf : Primrec (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2) :=
    (Primrec.snd (α := ℕ) (β := List (ℕ × ℕ))).comp (Primrec.fst (α := ℕ × List (ℕ × ℕ)) (β := ℕ))
  have hg : Primrec (fun _ : (ℕ × List (ℕ × ℕ)) × ℕ ↦ true) := Primrec.const true
  have hh : Primrec₂ (fun (q : (ℕ × List (ℕ × ℕ)) × ℕ) (sb : Bool × (ℕ × ℕ)) ↦
      sb.1 && subfunCheckPair cφ q.1.1 q.2 q.1.2 sb.2) := by
    have hfst : Primrec (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × (Bool × (ℕ × ℕ)) ↦ x.1) :=
      Primrec.fst
    have hsnd : Primrec (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × (Bool × (ℕ × ℕ)) ↦ x.2) :=
      Primrec.snd
    have hp1 : Primrec (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × (Bool × (ℕ × ℕ)) ↦ x.2.1) :=
      (Primrec.fst (α := Bool) (β := ℕ × ℕ)).comp hsnd
    have hp2 : Primrec (fun x : ((ℕ × List (ℕ × ℕ)) × ℕ) × (Bool × (ℕ × ℕ)) ↦
        subfunCheckPair cφ x.1.1.1 x.1.2 x.1.1.2 x.2.2) :=
      (primrec_subfunCheckPair cφ).comp
        (Primrec.pair hfst ((Primrec.snd (α := Bool) (β := ℕ × ℕ)).comp hsnd))
    exact Primrec.to₂ (Primrec.and.comp hp1 hp2)
  exact (Primrec.list_foldl (f := fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2)
    (g := fun _ ↦ true)
    (h := fun q sb ↦ sb.1 && subfunCheckPair cφ q.1.1 q.2 q.1.2 sb.2) hf hg hh).of_eq
    fun _ ↦ rfl

/-! ### Section 1: Acceptable Unary Numberings & Uniform Kleene Second Recursion Theorem -/

/-- An acceptable numbering of the unary partial computable functions $\mathcal{P}^{(1)}$,
defined as `PaperLib.Computability.IsAcceptableNumbering 1` on `Fin 1 → ℕ`. -/
abbrev IsAcceptableUnary (φ : ℕ → ℕ →. ℕ) : Prop :=
  PaperLib.Computability.IsAcceptableNumbering 1 (fun e (v : Fin 1 → ℕ) ↦ φ e (v 0))

/-- Definitional unfolding of `IsAcceptableUnary`. -/
theorem isAcceptableUnary_def (φ : ℕ → ℕ →. ℕ) :
    IsAcceptableUnary φ =
      PaperLib.Computability.IsAcceptableNumbering 1 (fun e (v : Fin 1 → ℕ) ↦ φ e (v 0)) :=
  rfl

/-- Characterization of `IsAcceptableUnary` in terms of unary partial computability and effective
translation from every computable numbering of $\mathcal{P}^{(1)}$. -/
theorem isAcceptableUnary_iff {φ : ℕ → ℕ →. ℕ} :
    IsAcceptableUnary φ ↔
      ((∀ e : ℕ, Partrec (φ e)) ∧ (∀ f : ℕ →. ℕ, Partrec f → ∃ e : ℕ, φ e = f) ∧ Partrec₂ φ) ∧
      ∀ ψ : ℕ → ℕ →. ℕ,
        ((∀ e : ℕ, Partrec (ψ e)) ∧ (∀ f : ℕ →. ℕ, Partrec f → ∃ e : ℕ, ψ e = f) ∧ Partrec₂ ψ) →
        ∃ r : ℕ → ℕ, Computable r ∧ ∀ e : ℕ, ψ e = φ (r e) := by
  have hacc := PaperLib.Computability.isAcceptableNumbering_iff (n := 1)
    (φ := fun e (v : Fin 1 → ℕ) ↦ φ e (v 0))
  have hcmp := PaperLib.Computability.isComputableNumbering_iff (n := 1)
    (φ := fun e (v : Fin 1 → ℕ) ↦ φ e (v 0))
  refine (hacc.trans (and_congr_left' hcmp)).trans ?_
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, htrans⟩
    refine ⟨⟨fun e ↦ (h1 e).comp computable_fin1_const, fun f hf ↦ ?_,
      h3.comp Computable.fst (computable_fin1_const.comp Computable.snd)⟩, fun ψ hψ ↦ ?_⟩
    · obtain ⟨e, he⟩ := h2 (fun v ↦ f (v 0)) (hf.comp computable_fin1_apply)
      refine ⟨e, funext fun x ↦ ?_⟩
      exact congrFun he (fun _ ↦ x)
    · have hψ1 :
          PaperLib.Computability.IsComputableNumbering 1 (fun e (v : Fin 1 → ℕ) ↦ ψ e (v 0)) := by
        refine (PaperLib.Computability.isComputableNumbering_iff (n := 1)
          (φ := fun e (v : Fin 1 → ℕ) ↦ ψ e (v 0))).mpr ?_
        refine ⟨fun e ↦ (hψ.1 e).comp computable_fin1_apply, fun f hf ↦ ?_,
          hψ.2.2.comp Computable.fst (computable_fin1_apply.comp Computable.snd)⟩
        obtain ⟨e, he⟩ := hψ.2.1 (fun x ↦ f (fun _ ↦ x)) (hf.comp computable_fin1_const)
        refine ⟨e, funext fun v ↦ ?_⟩
        simpa [fin1_eta v] using congrFun he (v 0)
      obtain ⟨r, hr, hreq⟩ := htrans _ hψ1
      exact ⟨r, hr, fun e ↦ funext fun x ↦ congrFun (hreq e) (fun _ ↦ x)⟩
  · rintro ⟨⟨h1, h2, h3⟩, htrans⟩
    refine ⟨⟨fun e ↦ (h1 e).comp computable_fin1_apply, fun f hf ↦ ?_,
      h3.comp Computable.fst (computable_fin1_apply.comp Computable.snd)⟩, fun ψ hψ ↦ ?_⟩
    · obtain ⟨e, he⟩ := h2 (fun x ↦ f (fun _ ↦ x)) (hf.comp computable_fin1_const)
      refine ⟨e, funext fun v ↦ ?_⟩
      simpa [fin1_eta v] using congrFun he (v 0)
    · have hψ' := (PaperLib.Computability.isComputableNumbering_iff (n := 1) (φ := ψ)).mp hψ
      have hψu : (∀ e : ℕ, Partrec (fun x ↦ ψ e (fun _ ↦ x))) ∧
          (∀ f : ℕ →. ℕ, Partrec f → ∃ e : ℕ, (fun x ↦ ψ e (fun _ ↦ x)) = f) ∧
          Partrec₂ (fun e x ↦ ψ e (fun _ ↦ x)) := by
        refine ⟨fun e ↦ (hψ'.1 e).comp computable_fin1_const, fun f hf ↦ ?_,
          hψ'.2.2.comp Computable.fst (computable_fin1_const.comp Computable.snd)⟩
        obtain ⟨e, he⟩ := hψ'.2.1 (fun v ↦ f (v 0)) (hf.comp computable_fin1_apply)
        exact ⟨e, funext fun x ↦ congrFun he (fun _ ↦ x)⟩
      obtain ⟨r, hr, hreq⟩ := htrans (fun e x ↦ ψ e (fun _ ↦ x)) hψu
      refine ⟨r, hr, fun e ↦ funext fun v ↦ ?_⟩
      simpa [fin1_eta v] using congrFun (hreq e) (v 0)

/-- Each function enumerated by an acceptable unary numbering is partial computable. -/
theorem IsAcceptableUnary.partrec {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) (e : ℕ) :
    Partrec (φ e) :=
  (isAcceptableUnary_iff.mp hφ).1.1 e

/-- Every unary partial computable function appears in any acceptable unary numbering. -/
theorem IsAcceptableUnary.exists_index {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {f : ℕ →. ℕ} (hf : Partrec f) : ∃ e : ℕ, φ e = f :=
  (isAcceptableUnary_iff.mp hφ).1.2.1 f hf

/-- Universal evaluation `(e, x) ↦ φ e x` is partial computable for every acceptable unary
numbering. -/
theorem IsAcceptableUnary.partrec₂ {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    Partrec₂ φ :=
  (isAcceptableUnary_iff.mp hφ).1.2.2

/-- Effective translation between any two acceptable unary numberings. -/
theorem exists_translation_of_isAcceptableUnary {φ ψ : ℕ → ℕ →. ℕ}
    (hφ : IsAcceptableUnary φ) (hψ : IsAcceptableUnary ψ) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ e : ℕ, ψ e = φ (r e) :=
  (isAcceptableUnary_iff.mp hφ).2 ψ (isAcceptableUnary_iff.mp hψ).1

/-- The canonical unary numbering induced by Mathlib's Gödel numbering `Nat.Partrec.Code`. -/
def stdUnary (e : ℕ) : ℕ →. ℕ :=
  fun x ↦ (ofNat Code e).eval x

/-- Evaluation of `stdUnary` at an index and input. -/
@[simp]
theorem stdUnary_apply (e x : ℕ) : stdUnary e x = (ofNat Code e).eval x :=
  (rfl)

/-- Definitional unfolding of `stdUnary`. -/
theorem stdUnary_def : stdUnary = (fun e x ↦ (ofNat Code e).eval x : ℕ → ℕ →. ℕ) :=
  funext fun e ↦ funext fun x ↦ stdUnary_apply e x

/-- Evaluating `stdUnary` at the code encoding `encode c` recovers `c.eval`. -/
@[simp]
theorem stdUnary_encode (c : Code) : stdUnary (encode c) = c.eval := by
  funext x
  simp [stdUnary_apply]

/-- The canonical unary numbering `stdUnary` is acceptable. -/
theorem isAcceptableUnary_stdUnary : IsAcceptableUnary stdUnary := by
  refine isAcceptableUnary_iff.mpr ?_
  refine ⟨⟨fun e ↦ Code.eval_part.comp (Computable.const (ofNat Code e)) Computable.id,
    fun f hf ↦ ?_,
    Code.eval_part.comp ((Computable.ofNat Code).comp Computable.fst) Computable.snd⟩,
    fun ψ hψ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
    exact ⟨encode c, by rw [stdUnary_encode, hc]⟩
  · have hg : Nat.Partrec (fun p : ℕ ↦ ψ (Nat.unpair p).1 (Nat.unpair p).2) :=
      Partrec.nat_iff.mp (hψ.2.2.comp (Computable.fst.comp Computable.unpair)
        (Computable.snd.comp Computable.unpair))
    obtain ⟨c, hc⟩ := Code.exists_code.mp hg
    refine ⟨fun e ↦ encode (c.curry e),
      Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c)
        Computable.id),
      fun e ↦ funext fun x ↦ ?_⟩
    rw [stdUnary_encode, Code.eval_curry, hc]
    simp

/-- Negative witness: the constant-zero numbering is not acceptable. -/
theorem not_isAcceptableUnary_const_zero : ¬ IsAcceptableUnary (fun _ _ ↦ Part.some 0) := by
  intro h
  exact PaperLib.Computability.not_isComputableNumbering_const_zero 1 h.isComputableNumbering

/-- Unary $s$-$m$-$n$ parameterization for any acceptable unary numbering. -/
theorem exists_unary_smn {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {f : ℕ → ℕ →. ℕ} (hf : Partrec₂ f) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ a x : ℕ, φ (s a) x = f a x := by
  have h2 := PaperLib.Computability.isAcceptableNumbering_stdNumbering (1 + 1)
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hφ.exists_smn h2
  let g : (Fin (1 + 1) → ℕ) →. ℕ := fun z ↦ f (z 1) (z 0)
  have hg : Partrec g := hf.comp (computable_fin2_apply 1) (computable_fin2_apply 0)
  obtain ⟨c, hc⟩ := h2.isComputableNumbering.exists_index hg
  refine ⟨fun a ↦ s₀ c (fun _ ↦ a),
    hs₀.comp (Computable.const c) computable_fin1_const, fun a x ↦ ?_⟩
  have h1 := hs₀_eq c (fun _ ↦ a) (fun _ ↦ x)
  have h2' := congrFun hc (Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ a))
  have h0 : Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ a) (0 : Fin 2) = x := rfl
  have h1' : Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ a) (1 : Fin 2) = a := rfl
  rw [h1, h2']
  simp [g, h0, h1']

/-- Binary $s$-$m$-$n$ parameterization for any acceptable unary numbering. -/
theorem exists_binary_smn {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {f : ℕ → ℕ → ℕ →. ℕ} (hf : Partrec fun p : (ℕ × ℕ) × ℕ ↦ f p.1.1 p.1.2 p.2) :
    ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧ ∀ a b x : ℕ, φ (s a b) x = f a b x := by
  have hf' : Partrec₂ (fun p x ↦ f (Nat.unpair p).1 (Nat.unpair p).2 x) :=
    hf.comp (Computable.pair (Computable.unpair.comp Computable.fst) Computable.snd)
  obtain ⟨s, hs, hseq⟩ := exists_unary_smn hφ hf'
  refine ⟨fun a b ↦ s (Nat.pair a b),
    hs.comp Primrec₂.natPair.to_comp, fun a b x ↦ ?_⟩
  simpa [Nat.unpair_pair] using hseq (Nat.pair a b) x

/-- **Effective Uniform Kleene Second Recursion Theorem**: for every acceptable unary numbering
`φ`, there exists a total computable fixed-point operator `fix : ℕ → ℕ` such that
`φ (fix e) x = (φ e (fix e)).bind (fun y ↦ φ y x)` for all `e x : ℕ`. -/
theorem exists_uniform_kleene_fix {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ∃ fix : ℕ → ℕ, Computable fix ∧
      ∀ e x : ℕ, φ (fix e) x = (φ e (fix e)).bind (fun y ↦ φ y x) := by
  have h2 := PaperLib.Computability.isAcceptableNumbering_stdNumbering (1 + 1)
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hφ.exists_smn h2
  let s (u p : ℕ) : ℕ := s₀ u (fun _ ↦ p)
  have hs : Computable₂ s := hs₀.comp Computable.fst (computable_fin1_const.comp Computable.snd)
  let diag (u e : ℕ) : ℕ := s u (Nat.pair e u)
  have hdiag : Computable₂ diag :=
    hs.comp Computable.fst (Primrec₂.natPair.to_comp.comp Computable.snd Computable.fst)
  let F : (Fin (1 + 1) → ℕ) →. ℕ := fun z ↦
    (φ (Nat.unpair (z 1)).1 (diag (Nat.unpair (z 1)).2 (Nat.unpair (z 1)).1)).bind
      (fun y ↦ φ y (z 0))
  have hF : Partrec F := by
    have hz0 : Computable (fun z : Fin (1 + 1) → ℕ ↦ z 0) := computable_fin2_apply 0
    have hz1e : Computable (fun z : Fin (1 + 1) → ℕ ↦ (Nat.unpair (z 1)).1) :=
      Computable.fst.comp (Computable.unpair.comp (computable_fin2_apply 1))
    have hz1u : Computable (fun z : Fin (1 + 1) → ℕ ↦ (Nat.unpair (z 1)).2) :=
      Computable.snd.comp (Computable.unpair.comp (computable_fin2_apply 1))
    have houter : Partrec (fun z : Fin (1 + 1) → ℕ ↦
        φ (Nat.unpair (z 1)).1 (diag (Nat.unpair (z 1)).2 (Nat.unpair (z 1)).1)) :=
      hφ.partrec₂.comp hz1e (hdiag.comp hz1u hz1e)
    exact houter.bind (hφ.partrec₂.comp Computable.snd (hz0.comp Computable.fst))
  obtain ⟨u₀, hu₀⟩ := h2.isComputableNumbering.exists_index hF
  refine ⟨fun e ↦ diag u₀ e, hdiag.comp (Computable.const u₀) Computable.id, fun e x ↦ ?_⟩
  have h1 := hs₀_eq u₀ (fun _ ↦ Nat.pair e u₀) (fun _ ↦ x)
  have h2' := congrFun hu₀ (Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ Nat.pair e u₀))
  have h0 : Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ Nat.pair e u₀) (0 : Fin 2) = x := rfl
  have h1' :
      Fin.append (fun _ : Fin 1 ↦ x) (fun _ : Fin 1 ↦ Nat.pair e u₀) (1 : Fin 2) =
        Nat.pair e u₀ := rfl
  change φ (s₀ u₀ (fun _ ↦ Nat.pair e u₀)) x = _
  rw [h1, h2']
  simp [F, h0, h1', diag, s]

/-- Specialization of `exists_uniform_kleene_fix` whenever `φ e (fix e)` converges to `y`. -/
theorem uniform_kleene_fix_eq_of_mem {φ : ℕ → ℕ →. ℕ} {fix : ℕ → ℕ}
    (hfix : ∀ e x : ℕ, φ (fix e) x = (φ e (fix e)).bind (fun y ↦ φ y x))
    {e y : ℕ} (hy : y ∈ φ e (fix e)) : φ (fix e) = φ y := by
  funext x
  rw [hfix e x, Part.eq_some_iff.mpr hy]
  exact PFun.some_bind (fun z ↦ φ z x) y

/-- **Kleene's Second Recursion Theorem (Fixed-Point Form)**: for any acceptable unary numbering
`φ` and any total computable index transformation `f : ℕ → ℕ`, there exists a fixed-point index
`n : ℕ` with `φ n = φ (f n)`. -/
theorem kleene_secondRecursion_fixedPoint {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {f : ℕ → ℕ} (hf : Computable f) :
    ∃ n : ℕ, φ n = φ (f n) := by
  obtain ⟨fix, _, hfix⟩ := exists_uniform_kleene_fix hφ
  obtain ⟨e, he⟩ := hφ.exists_index (Partrec.some.comp hf)
  refine ⟨fix e, uniform_kleene_fix_eq_of_mem hfix ?_⟩
  rw [he]
  exact Part.mem_some (f (fix e))

/-- **Parametric Kleene Second Recursion Theorem**: for any acceptable unary numbering `φ` and
any binary total computable transformation `F : ℕ → ℕ → ℕ`, there exists a total computable
family `h : ℕ → ℕ` such that `φ (h a) = φ (F a (h a))` for all `a : ℕ`. -/
theorem kleene_secondRecursion_parametric {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {F : ℕ → ℕ → ℕ} (hF : Computable₂ F) :
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ a : ℕ, φ (h a) = φ (F a (h a)) := by
  obtain ⟨fix, hfix_comp, hfix⟩ := exists_uniform_kleene_fix hφ
  obtain ⟨t, ht_comp, ht⟩ := exists_unary_smn hφ (f := fun a x ↦ Part.some (F a x))
    (Partrec.some.comp hF)
  refine ⟨fun a ↦ fix (t a), hfix_comp.comp ht_comp, fun a ↦ ?_⟩
  refine uniform_kleene_fix_eq_of_mem hfix ?_
  rw [ht a (fix (t a))]
  exact Part.mem_some (F a (fix (t a)))

/-- Kleene's Second Recursion Theorem on `Nat.Partrec.Code`. -/
theorem code_kleene_secondRecursion_fixedPoint {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, c.eval = (f c).eval := by
  have hf' : Computable (fun n : ℕ ↦ encode (f (ofNat Code n))) :=
    Computable.encode.comp (hf.comp (Computable.ofNat Code))
  obtain ⟨n, hn⟩ := kleene_secondRecursion_fixedPoint isAcceptableUnary_stdUnary hf'
  refine ⟨ofNat Code n, ?_⟩
  funext x
  have hx := congrFun hn x
  simpa [stdUnary_apply] using hx

/-- Parametric Kleene Second Recursion Theorem on `Nat.Partrec.Code`. -/
theorem code_kleene_secondRecursion_parametric {F : ℕ → Code → Code} (hF : Computable₂ F) :
    ∃ h : ℕ → Code, Computable h ∧ ∀ a : ℕ, (h a).eval = (F a (h a)).eval := by
  have hF' : Computable₂ (fun a n : ℕ ↦ encode (F a (ofNat Code n))) :=
    Computable.encode.comp (hF.comp Computable.fst
      ((Computable.ofNat Code).comp Computable.snd))
  obtain ⟨g, hg_comp, hg⟩ := kleene_secondRecursion_parametric isAcceptableUnary_stdUnary hF'
  refine ⟨fun a ↦ ofNat Code (g a), (Computable.ofNat Code).comp hg_comp, fun a ↦ ?_⟩
  funext x
  have hx := congrFun (hg a) x
  simpa [stdUnary_apply] using hx

/-! ### Section 2: Extensional Index Sets & Rice's Undecidability Theorem -/

/-- A subset `A ⊆ ℕ` is an extensional index set with respect to `φ` if membership in `A`
depends only on the partial function `φ e`. -/
def IsExtensionalIndex (φ : ℕ → ℕ →. ℕ) (A : Set ℕ) : Prop :=
  ∀ ⦃e₁ e₂ : ℕ⦄, φ e₁ = φ e₂ → (e₁ ∈ A ↔ e₂ ∈ A)

/-- Equivalence characterization of `IsExtensionalIndex`. -/
theorem isExtensionalIndex_iff {φ : ℕ → ℕ →. ℕ} {A : Set ℕ} :
    IsExtensionalIndex φ A ↔ ∀ ⦃e₁ e₂ : ℕ⦄, φ e₁ = φ e₂ → (e₁ ∈ A ↔ e₂ ∈ A) :=
  Iff.rfl

/-- Definitional unfolding of `IsExtensionalIndex`. -/
theorem isExtensionalIndex_def (φ : ℕ → ℕ →. ℕ) (A : Set ℕ) :
    IsExtensionalIndex φ A = ∀ ⦃e₁ e₂ : ℕ⦄, φ e₁ = φ e₂ → (e₁ ∈ A ↔ e₂ ∈ A) := by
  unfold IsExtensionalIndex; rfl

/-- Membership transport along extensional equality of enumerated functions. -/
theorem IsExtensionalIndex.mem_iff {φ : ℕ → ℕ →. ℕ} {A : Set ℕ}
    (hA : IsExtensionalIndex φ A) {e₁ e₂ : ℕ} (h : φ e₁ = φ e₂) :
    e₁ ∈ A ↔ e₂ ∈ A :=
  hA h

/-- The complement of an extensional index set is extensional. -/
theorem IsExtensionalIndex.compl {φ : ℕ → ℕ →. ℕ} {A : Set ℕ}
    (hA : IsExtensionalIndex φ A) : IsExtensionalIndex φ Aᶜ :=
  fun _ _ h ↦ not_congr (hA h)

/-- The empty index set is extensional. -/
theorem isExtensionalIndex_empty (φ : ℕ → ℕ →. ℕ) : IsExtensionalIndex φ ∅ :=
  fun _ _ _ ↦ Iff.rfl

/-- The universal index set is extensional. -/
theorem isExtensionalIndex_univ (φ : ℕ → ℕ →. ℕ) : IsExtensionalIndex φ Set.univ :=
  fun _ _ _ ↦ Iff.rfl

/-- Equivalence between `IsExtensionalIndex stdUnary A` and `Nat.Partrec.Code.IsExtensional`
on the preimage of `A` along `Encodable.encode`. -/
theorem isExtensionalIndex_stdUnary_iff {A : Set ℕ} :
    IsExtensionalIndex stdUnary A ↔ Code.IsExtensional (encode ⁻¹' A) := by
  rw [isExtensionalIndex_iff (φ := stdUnary) (A := A), Code.isExtensional_iff]
  constructor
  · intro h c d hcd
    exact h (by simpa [stdUnary_encode] using hcd)
  · intro h e₁ e₂ he
    have hcd : (ofNat Code e₁).eval = (ofNat Code e₂).eval := he
    simpa using h hcd

/-- Bridge to `Nat.Partrec.Code.indexSet`: every `Code.indexSet C` pulls back to an extensional
index set under `stdUnary`. -/
theorem isExtensionalIndex_stdUnary_indexSet (C : Set (ℕ →. ℕ)) :
    IsExtensionalIndex stdUnary (ofNat Code ⁻¹' Code.indexSet C) := by
  intro e₁ e₂ h
  simp only [Set.mem_preimage, Code.mem_indexSet]
  have h' : (ofNat Code e₁).eval = (ofNat Code e₂).eval := h
  rw [h']

/-- **Rice's Undecidability Theorem**: for any acceptable unary numbering `φ`, every nonempty
proper extensional index set `A ⊆ ℕ` is undecidable. Proved directly from
`kleene_secondRecursion_fixedPoint`. -/
theorem rice_undecidable_of_nontrivial_extensional {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {A : Set ℕ} (hExt : IsExtensionalIndex φ A) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ¬ ComputablePred (· ∈ A) := by
  intro hComp
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hAc
  obtain ⟨dec, hdec_comp, hdec_eq⟩ := ComputablePred.computable_iff.mp hComp
  let f (n : ℕ) : ℕ := cond (dec n) b a
  have hf : Computable f :=
    Computable.cond hdec_comp (Computable.const b) (Computable.const a)
  obtain ⟨n, hn⟩ := kleene_secondRecursion_fixedPoint hφ hf
  have hiff : n ∈ A ↔ f n ∈ A := hExt hn
  have hdec_iff : n ∈ A ↔ dec n = true := by
    have := congrFun hdec_eq n
    simpa using this
  by_cases hmem : n ∈ A
  · have hfn : f n = b := by simp [f, hdec_iff.mp hmem]
    exact hb (hfn ▸ hiff.mp hmem)
  · have hfalse : dec n = false := Bool.eq_false_iff.mpr fun ht ↦ hmem (hdec_iff.mpr ht)
    have hfn : f n = a := by simp [f, hfalse]
    exact hmem (hiff.mpr (hfn ▸ ha))

/-- **Rice's Theorem (Decidability Dichotomy)**: an extensional index set for an acceptable unary
numbering is decidable if and only if it is empty or universal. -/
theorem rice_computablePred_iff_empty_or_univ {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {A : Set ℕ} (hExt : IsExtensionalIndex φ A) :
    ComputablePred (· ∈ A) ↔ A = ∅ ∨ A = Set.univ := by
  constructor
  · intro hComp
    by_cases hA : A.Nonempty
    · by_cases hAc : Aᶜ.Nonempty
      · exact False.elim (rice_undecidable_of_nontrivial_extensional hφ hExt hA hAc hComp)
      · right
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hAc
        exact hAc
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hA
  · rintro (rfl | rfl)
    · exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ false, Computable.const false,
        funext fun _ ↦ by simp⟩
    · exact ComputablePred.computable_iff.mpr ⟨fun _ ↦ true, Computable.const true,
        funext fun _ ↦ by simp⟩

/-- Positive witness: every acceptable unary numbering admits a nonempty proper extensional
index set. -/
theorem exists_nontrivial_isExtensionalIndex {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ∃ A : Set ℕ, IsExtensionalIndex φ A ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  refine ⟨{e | (φ e 0).Dom}, fun _ _ h ↦ by simp [h], ?_, ?_⟩
  · obtain ⟨e, he⟩ := hφ.exists_index (Computable.const (0 : ℕ)).partrec
    exact ⟨e, by simp [he]⟩
  · obtain ⟨e, he⟩ := hφ.exists_index (Partrec.none (α := ℕ) (σ := ℕ))
    exact ⟨e, by simp [he]⟩

/-- Negative witness: every acceptable unary numbering admits a non-extensional index set. -/
theorem exists_not_isExtensionalIndex {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ∃ A : Set ℕ, ¬ IsExtensionalIndex φ A := by
  refine ⟨{0}, fun hExt ↦ ?_⟩
  have hdec : ComputablePred (· ∈ ({0} : Set ℕ)) :=
    (Set.finite_singleton (0 : ℕ)).computablePred
  rcases (rice_computablePred_iff_empty_or_univ hφ hExt).mp hdec with h0 | h1
  · exact Set.singleton_ne_empty 0 h0
  · have : (1 : ℕ) ∈ ({0} : Set ℕ) := by rw [h1]; trivial
    simp at this

/-! ### Section 3: Finite Partial Functions & The Full Rice–Shapiro Theorem -/

/-- The finite partial function `ℕ →. ℕ` represented by an association list `L : List (ℕ × ℕ)`,
returning the first value paired with `x` in `L`. -/
def finitePartFun (L : List (ℕ × ℕ)) : ℕ →. ℕ :=
  fun x ↦ Part.ofOption (L.lookup x)

/-- Pointwise evaluation of `finitePartFun`. -/
@[simp]
theorem finitePartFun_apply (L : List (ℕ × ℕ)) (x : ℕ) :
    finitePartFun L x = Part.ofOption (L.lookup x) :=
  (rfl)

/-- Definitional unfolding of `finitePartFun`. -/
theorem finitePartFun_def :
    finitePartFun = fun L x ↦ Part.ofOption (L.lookup x) :=
  funext fun L ↦ funext fun x ↦ finitePartFun_apply L x

/-- The empty association list represents the nowhere-defined partial function. -/
@[simp]
theorem finitePartFun_nil : finitePartFun [] = fun _ ↦ Part.none := by
  funext x
  simp [finitePartFun_apply]

/-- Graph membership characterization for `finitePartFun`. -/
theorem mem_finitePartFun_iff {L : List (ℕ × ℕ)} {x y : ℕ} :
    y ∈ finitePartFun L x ↔ L.lookup x = some y := by
  simp [finitePartFun_apply, Part.mem_ofOption]

/-- Domain characterization for `finitePartFun`. -/
theorem dom_finitePartFun_iff {L : List (ℕ × ℕ)} {x : ℕ} :
    (finitePartFun L x).Dom ↔ (L.lookup x).isSome := by
  simp [finitePartFun_apply, Part.ofOption_dom]

/-- Every association-list partial function has finite domain. -/
theorem finitePartFun_dom_finite (L : List (ℕ × ℕ)) :
    (PFun.Dom (finitePartFun L)).Finite := by
  refine (L.map Prod.fst).finite_toSet.subset fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := (PFun.mem_dom (finitePartFun L) x).mp hx
  have hmem := mem_of_lookup_eq_some (mem_finitePartFun_iff.mp hy)
  exact List.mem_map.mpr ⟨(x, y), hmem, rfl⟩

/-- Every finite-domain partial function `θ : ℕ →. ℕ` is represented by an association list. -/
theorem exists_list_eq_finitePartFun {θ : ℕ →. ℕ} (hθ : θ.Dom.Finite) :
    ∃ L : List (ℕ × ℕ), finitePartFun L = θ := by
  classical
  let S : List ℕ := hθ.toFinset.toList
  let g (x : ℕ) : ℕ := if hx : (θ x).Dom then (θ x).get hx else 0
  refine ⟨S.map fun x ↦ (x, g x), funext fun x ↦ ?_⟩
  rw [finitePartFun_apply, lookup_map_pair]
  have hxS : x ∈ S ↔ (θ x).Dom := by
    simp only [S, Finset.mem_toList, Set.Finite.mem_toFinset]
    exact (PFun.mem_dom θ x).trans Part.dom_iff_mem.symm
  by_cases hdom : (θ x).Dom
  · have hmem : x ∈ S := hxS.mpr hdom
    simp only [hmem, ↓reduceIte, Part.ofOption, g, hdom, ↓reduceDIte]
    exact (Part.eq_some_iff.mpr (Part.get_mem hdom)).symm
  · have hmem : x ∉ S := fun h ↦ hdom (hxS.mp h)
    simp only [hmem, ↓reduceIte, Part.ofOption]
    exact (Part.eq_none_iff'.mpr hdom).symm

/-- Universal evaluation `(L, x) ↦ finitePartFun L x` is partial computable. -/
theorem partrec₂_finitePartFun : Partrec₂ finitePartFun :=
  (partrec_ofOption primrec₂_list_lookup.to_comp).of_eq fun p ↦ (finitePartFun_apply p.1 p.2).symm

/-- Graph inclusion `(finitePartFun L).IsSubfun (φ e)` is computably enumerable in `(e, L)`
for every acceptable unary numbering `φ`. -/
theorem rePred_isSubfun_finitePartFun {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    REPred fun p : ℕ × List (ℕ × ℕ) ↦ PFun.IsSubfun (finitePartFun p.2) (φ p.1) := by
  have hnat : Nat.Partrec (fun n : ℕ ↦ φ (Nat.unpair n).1 (Nat.unpair n).2) :=
    Partrec.nat_iff.mp (hφ.partrec₂.comp (Computable.fst.comp Computable.unpair)
      (Computable.snd.comp Computable.unpair))
  obtain ⟨cφ, hcφ⟩ := Code.exists_code.mp hnat
  have hpred : ComputablePred (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ subfunCheck cφ q = true) :=
    ComputablePred.computable_iff.mpr ⟨subfunCheck cφ, (primrec_subfunCheck cφ).to_comp, rfl⟩
  have hfold_iff : ∀ (L M : List (ℕ × ℕ)) (e k : ℕ) (init : Bool),
      M.foldl (fun acc p ↦ acc && subfunCheckPair cφ e k L p) init = true ↔
      init = true ∧ ∀ p ∈ M, ∀ y, L.lookup p.1 = some y → cφ.evaln k (Nat.pair e p.1) = some y := by
    intro L M e k
    induction M with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      cases hlook : L.lookup hd.1 with
      | none => simp [subfunCheckPair, hlook]
      | some y =>
        simp only [subfunCheckPair, hlook, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨hi, hy⟩, htl⟩
          exact ⟨hi, fun y' hy' ↦ Option.some.inj hy' ▸ hy, htl⟩
        · rintro ⟨hi, hhd, htl⟩
          exact ⟨⟨hi, hhd y rfl⟩, htl⟩
  refine (ComputablePred.rePred_exists (p := fun a k ↦ subfunCheck cφ (a, k) = true) hpred).of_eq
    fun ⟨e, L⟩ ↦ ?_
  constructor
  · rintro ⟨k, hk⟩
    have hforall := ((hfold_iff L L e k true).mp hk).2
    rw [PFun.isSubfun_iff (θ := finitePartFun L) (f := φ e)]
    intro x y hy
    have hlook : L.lookup x = some y := mem_finitePartFun_iff.mp hy
    have hmem : (x, y) ∈ L := mem_of_lookup_eq_some hlook
    have hev : cφ.evaln k (Nat.pair e x) = some y := hforall (x, y) hmem y hlook
    have hsound : y ∈ cφ.eval (Nat.pair e x) := Code.evaln_sound hev
    simpa [hcφ, Nat.unpair_pair] using hsound
  · intro hsub
    have hex : ∀ M : List (ℕ × ℕ),
        ∃ k : ℕ, ∀ p ∈ M, ∀ y, L.lookup p.1 = some y → cφ.evaln k (Nat.pair e p.1) = some y := by
      intro M
      induction M with
      | nil => exact ⟨0, by simp⟩
      | cons hd tl ih =>
        obtain ⟨k₁, hk₁⟩ := ih
        cases hlook : L.lookup hd.1 with
        | none =>
          refine ⟨k₁, fun p hp y hpy ↦ ?_⟩
          rcases List.mem_cons.mp hp with rfl | hptl
          · simp [hlook] at hpy
          · exact hk₁ p hptl y hpy
        | some y₀ =>
          have hy₀ : y₀ ∈ φ e hd.1 :=
            PFun.isSubfun_iff.mp hsub hd.1 y₀ (mem_finitePartFun_iff.mpr hlook)
          have hy₀' : y₀ ∈ cφ.eval (Nat.pair e hd.1) := by
            simpa [hcφ, Nat.unpair_pair] using hy₀
          obtain ⟨k₂, hk₂⟩ := Code.evaln_complete.mp hy₀'
          refine ⟨max k₁ k₂, fun p hp y hpy ↦ ?_⟩
          rcases List.mem_cons.mp hp with rfl | hptl
          · rw [hlook] at hpy
            cases hpy
            exact Code.evaln_mono (le_max_right k₁ k₂) hk₂
          · exact Code.evaln_mono (le_max_left k₁ k₂) (hk₁ p hptl y hpy)
    obtain ⟨k, hk⟩ := hex L
    exact ⟨k, (hfold_iff L L e k true).mpr ⟨rfl, hk⟩⟩

/-- **Rice–Shapiro Monotonicity and Finite Compactness**: for any acceptable unary numbering `φ`
and c.e. extensional index set `A`:
1. (`Monotonicity`) if `e₁ ∈ A` and `φ e₁` is a subfunction of `φ e₂`, then `e₂ ∈ A`;
2. (`Compactness`) if `e ∈ A`, then some finite association-list subfunction `finitePartFun L`
   of `φ e` has all of its indices in `A`.
Both halves are proved directly from `kleene_secondRecursion_fixedPoint` and `Code.evaln`. -/
theorem riceShapiro_mono_and_compact {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {A : Set ℕ} (hExt : IsExtensionalIndex φ A) (hRE : REPred (· ∈ A)) :
    (∀ ⦃e₁ e₂ : ℕ⦄, e₁ ∈ A → (φ e₁).IsSubfun (φ e₂) → e₂ ∈ A) ∧
    (∀ ⦃e : ℕ⦄, e ∈ A →
      ∃ L : List (ℕ × ℕ), PFun.IsSubfun (finitePartFun L) (φ e) ∧
        ∀ c : ℕ, φ c = finitePartFun L → c ∈ A) := by
  obtain ⟨cA, hcA⟩ := rePred_exists_code hRE
  have hcA_iff : ∀ n : ℕ, n ∈ A ↔ (cA.eval n).Dom := fun n ↦ by simpa using hcA n
  constructor
  · intro e₁ e₂ he₁ hsub
    by_contra he₂
    have hf₁ : Partrec (fun p : ℕ × ℕ ↦ φ e₁ p.2) :=
      (hφ.partrec e₁).comp Computable.snd
    have hf₂ : Partrec (fun p : ℕ × ℕ ↦ (cA.eval p.1).bind (fun _ ↦ φ e₂ p.2)) :=
      (Code.eval_part.comp (Computable.const cA) Computable.fst).bind
        ((hφ.partrec e₂).comp (Computable.snd.comp Computable.fst))
    have hcompat : ∀ (p : ℕ × ℕ), ∀ y₁ ∈ φ e₁ p.2,
        ∀ y₂ ∈ (cA.eval p.1).bind (fun _ ↦ φ e₂ p.2), y₁ = y₂ := by
      intro ⟨n, x⟩ y₁ hy₁ y₂ hy₂
      rw [Part.mem_bind_iff] at hy₂
      obtain ⟨_, _, hy₂'⟩ := hy₂
      exact Part.mem_unique (PFun.isSubfun_iff.mp hsub x y₁ hy₁) hy₂'
    obtain ⟨G, hG_part, hG_mem⟩ := Partrec.merge hf₁ hf₂ hcompat
    obtain ⟨s, hs_comp, hs_eq⟩ := exists_unary_smn hφ (f := fun n x ↦ G (n, x)) hG_part
    obtain ⟨n, hn⟩ := kleene_secondRecursion_fixedPoint hφ hs_comp
    by_cases hnA : n ∈ A
    · have hdom : (cA.eval n).Dom := (hcA_iff n).mp hnA
      have hfn : φ n = φ e₂ := by
        funext x
        rw [hn, hs_eq]
        ext y
        rw [hG_mem (n, x) y, Part.mem_bind_iff]
        constructor
        · rintro (hy₁ | ⟨_, _, hy₂⟩)
          · exact PFun.isSubfun_iff.mp hsub x y hy₁
          · exact hy₂
        · intro hy₂
          right
          exact ⟨(cA.eval n).get hdom, Part.get_mem hdom, hy₂⟩
      exact he₂ ((hExt hfn).mp hnA)
    · have hndom : ¬ (cA.eval n).Dom := fun h ↦ hnA ((hcA_iff n).mpr h)
      have hfn : φ n = φ e₁ := by
        funext x
        rw [hn, hs_eq]
        ext y
        rw [hG_mem (n, x) y, Part.mem_bind_iff]
        constructor
        · rintro (hy₁ | ⟨w, hw, _⟩)
          · exact hy₁
          · exact False.elim (hndom (Part.dom_iff_mem.mpr ⟨w, hw⟩))
        · intro hy₁
          exact Or.inl hy₁
      exact hnA ((hExt hfn).mpr he₁)
  · intro e he
    by_contra hno
    push Not at hno
    obtain ⟨ce, hce⟩ := Code.exists_code.mp (Partrec.nat_iff.mp (hφ.partrec e))
    let opt (p : ℕ × ℕ) (k : ℕ) : Option ℕ :=
      cond (cA.evaln k p.1).isSome none (ce.evaln k p.2)
    have hopt_comp : Computable₂ opt := by
      have h1 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ (cA.evaln q.2 q.1.1).isSome) :=
        Primrec.option_isSome.to_comp.comp
          (Code.primrec_evaln.to_comp.comp
            ((Computable.pair Computable.snd (Computable.const cA)).pair
              (Computable.fst.comp Computable.fst)))
      have h2 : Computable (fun q : (ℕ × ℕ) × ℕ ↦ ce.evaln q.2 q.1.2) :=
        Code.primrec_evaln.to_comp.comp
          ((Computable.pair Computable.snd (Computable.const ce)).pair
            (Computable.snd.comp Computable.fst))
      exact Computable.cond h1 (Computable.const none) h2
    have hH_part : Partrec₂ (fun n x : ℕ ↦ Nat.rfindOpt (opt (n, x))) :=
      Partrec.rfindOpt hopt_comp
    obtain ⟨s, hs_comp, hs_eq⟩ := exists_unary_smn hφ hH_part
    obtain ⟨n, hn⟩ := kleene_secondRecursion_fixedPoint hφ hs_comp
    by_cases hnA : n ∈ A
    · obtain ⟨w, hw⟩ := Part.dom_iff_mem.mp ((hcA_iff n).mp hnA)
      obtain ⟨k₀, hk₀⟩ := Code.evaln_complete.mp hw
      have hsub : (φ n).IsSubfun (φ e) := by
        rw [PFun.isSubfun_iff]
        intro x y hy
        rw [hn, hs_eq] at hy
        obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hy
        cases htest : (cA.evaln k n).isSome
        · have hk' : ce.evaln k x = some y := by simpa [opt, htest] using hk
          have hy' : y ∈ ce.eval x := Code.evaln_sound hk'
          simpa [hce] using hy'
        · simp [opt, htest] at hk
      have hdom_sub : (φ n).Dom ⊆ {x : ℕ | x < k₀} := by
        intro x hx
        rw [PFun.mem_dom] at hx
        obtain ⟨y, hy⟩ := hx
        rw [hn, hs_eq] at hy
        obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hy
        cases htest : (cA.evaln k n).isSome
        · have hk' : ce.evaln k x = some y := by simpa [opt, htest] using hk
          have hxk : x < k := Code.evaln_bound hk'
          have hkk₀ : k < k₀ := by
            by_contra hge
            have hmono := Code.evaln_mono (Nat.le_of_not_lt hge) hk₀
            have hsome : (cA.evaln k n).isSome = true := Option.isSome_iff_exists.mpr ⟨w, hmono⟩
            rw [hsome] at htest
            cases htest
          exact lt_trans hxk hkk₀
        · simp [opt, htest] at hk
      have hfin : (φ n).Dom.Finite := (Set.finite_lt_nat k₀).subset hdom_sub
      obtain ⟨L, hL⟩ := exists_list_eq_finitePartFun hfin
      have hLsub : PFun.IsSubfun (finitePartFun L) (φ e) := hL.symm ▸ hsub
      obtain ⟨c, hc_eq, hc_not⟩ := hno L hLsub
      exact hc_not ((hExt (hc_eq.trans hL)).mpr hnA)
    · have hndom : ¬ (cA.eval n).Dom := fun h ↦ hnA ((hcA_iff n).mpr h)
      have hfn : φ n = φ e := by
        funext x
        have he_eq : φ e x = ce.eval x := congrFun hce.symm x
        rw [hn, hs_eq, he_eq, Code.eval_eq_rfindOpt]
        congr 1
        funext k
        have hnone : (cA.evaln k n).isSome = false := by
          cases hk : cA.evaln k n with
          | none => rfl
          | some w => exact False.elim (hndom (Part.dom_iff_mem.mpr ⟨w, Code.evaln_sound hk⟩))
        simp [opt, hnone]
      exact hnA ((hExt hfn).mpr he)

/-- **Full Rice–Shapiro Theorem**: for any acceptable unary numbering `φ` and any extensional
index set `A ⊆ ℕ`, `A` is computably enumerable if and only if there exists a computably
enumerable family `E` of finite association lists such that `e ∈ A` holds precisely when `φ e`
extends `finitePartFun L` for some `L ∈ E`. -/
theorem riceShapiro_ceIndexSet_finiteCompact_iff {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {A : Set ℕ} (hExt : IsExtensionalIndex φ A) :
    REPred (· ∈ A) ↔
      ∃ E : Set (List (ℕ × ℕ)), REPred (· ∈ E) ∧
        ∀ e : ℕ, e ∈ A ↔ ∃ L ∈ E, PFun.IsSubfun (finitePartFun L) (φ e) := by
  constructor
  · intro hRE
    obtain ⟨hmono, hcomp⟩ := riceShapiro_mono_and_compact hφ hExt hRE
    have hfp_nat : Partrec₂ (fun n x : ℕ ↦ finitePartFun (ofNat (List (ℕ × ℕ)) n) x) :=
      partrec₂_finitePartFun.comp ((Computable.ofNat (List (ℕ × ℕ))).comp Computable.fst)
        Computable.snd
    obtain ⟨s, hs_comp, hs_eq⟩ := exists_unary_smn hφ hfp_nat
    let idx (L : List (ℕ × ℕ)) : ℕ := s (encode L)
    have hidx_comp : Computable idx := hs_comp.comp Computable.encode
    have hidx_eq : ∀ L : List (ℕ × ℕ), φ (idx L) = finitePartFun L := fun L ↦ by
      funext x
      simpa [idx] using hs_eq (encode L) x
    let E : Set (List (ℕ × ℕ)) := {L | idx L ∈ A}
    refine ⟨E, hRE.of_manyOneReducible (ManyOneReducible.mk (· ∈ A) hidx_comp), fun e ↦ ?_⟩
    constructor
    · intro he
      obtain ⟨L, hLsub, hLmem⟩ := hcomp he
      exact ⟨L, hLmem (idx L) (hidx_eq L), hLsub⟩
    · rintro ⟨L, hLE, hLsub⟩
      have hsub' : (φ (idx L)).IsSubfun (φ e) := by
        rw [hidx_eq L]
        exact hLsub
      exact hmono hLE hsub'
  · rintro ⟨E, hE, hchar⟩
    have hRE_E : REPred fun p : ℕ × ℕ ↦ ofNat (List (ℕ × ℕ)) p.2 ∈ E :=
      hE.of_manyOneReducible
        (ManyOneReducible.mk (· ∈ E) ((Computable.ofNat (List (ℕ × ℕ))).comp Computable.snd))
    have hRE_sub : REPred fun p : ℕ × ℕ ↦
        PFun.IsSubfun (finitePartFun (ofNat (List (ℕ × ℕ)) p.2)) (φ p.1) := by
      have hpair : Computable (fun p : ℕ × ℕ ↦ (p.1, ofNat (List (ℕ × ℕ)) p.2)) :=
        Computable.pair Computable.fst ((Computable.ofNat (List (ℕ × ℕ))).comp Computable.snd)
      exact (rePred_isSubfun_finitePartFun hφ).of_manyOneReducible
        (ManyOneReducible.mk
          (fun q : ℕ × List (ℕ × ℕ) ↦ PFun.IsSubfun (finitePartFun q.2) (φ q.1)) hpair)
    have hRE_both : REPred fun q : ℕ × ℕ ↦
        ofNat (List (ℕ × ℕ)) q.2 ∈ E ∧
          PFun.IsSubfun (finitePartFun (ofNat (List (ℕ × ℕ)) q.2)) (φ q.1) :=
      rePred_and hRE_E hRE_sub
    refine (rePred_exists_nat
      (p := fun e n ↦
        ofNat (List (ℕ × ℕ)) n ∈ E ∧
          PFun.IsSubfun (finitePartFun (ofNat (List (ℕ × ℕ)) n)) (φ e)) hRE_both).of_eq
      fun e ↦ ?_
    rw [hchar e]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨ofNat (List (ℕ × ℕ)) n, h1, h2⟩
    · rintro ⟨L, h1, h2⟩
      exact ⟨encode L, by simpa using h1, by simpa using h2⟩

/-- Finite-domain partial-function formulation of the Rice–Shapiro theorem. -/
theorem riceShapiro_ceIndexSet_finiteDom_iff {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    {A : Set ℕ} (hExt : IsExtensionalIndex φ A) (hRE : REPred (· ∈ A)) (e : ℕ) :
    e ∈ A ↔ ∃ θ : ℕ →. ℕ, θ.Dom.Finite ∧ θ.IsSubfun (φ e) ∧ ∀ c : ℕ, φ c = θ → c ∈ A := by
  obtain ⟨hmono, hcomp⟩ := riceShapiro_mono_and_compact hφ hExt hRE
  constructor
  · intro he
    obtain ⟨L, hLsub, hLmem⟩ := hcomp he
    exact ⟨finitePartFun L, finitePartFun_dom_finite L, hLsub, hLmem⟩
  · rintro ⟨θ, hfin, hsub, hmem⟩
    obtain ⟨c, hc⟩ := hφ.exists_index (Partrec.nat_iff.mpr (Nat.Partrec.of_dom_finite hfin))
    exact hmono (hmem c hc) (hc.symm ▸ hsub)

/-- Index set of everywhere-divergent functions for a unary numbering `φ`. -/
def emptyDomIndexSet (φ : ℕ → ℕ →. ℕ) : Set ℕ :=
  {e | (φ e).Dom = ∅}

/-- Membership in `emptyDomIndexSet`. -/
@[simp]
theorem mem_emptyDomIndexSet {φ : ℕ → ℕ →. ℕ} {e : ℕ} :
    e ∈ emptyDomIndexSet φ ↔ (φ e).Dom = ∅ :=
  Iff.rfl

/-- Definitional unfolding of `emptyDomIndexSet`. -/
theorem emptyDomIndexSet_def (φ : ℕ → ℕ →. ℕ) :
    emptyDomIndexSet φ = {e | (φ e).Dom = ∅} :=
  Set.ext fun _ ↦ mem_emptyDomIndexSet

/-- `emptyDomIndexSet φ` is extensional. -/
theorem isExtensionalIndex_emptyDomIndexSet (φ : ℕ → ℕ →. ℕ) :
    IsExtensionalIndex φ (emptyDomIndexSet φ) :=
  fun _ _ h ↦ by simp [h]

/-- By Rice–Shapiro monotonicity, `emptyDomIndexSet φ` is not computably enumerable. -/
theorem not_rePred_emptyDomIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ¬ REPred (· ∈ emptyDomIndexSet φ) := by
  intro hRE
  obtain ⟨hmono, _⟩ := riceShapiro_mono_and_compact hφ (isExtensionalIndex_emptyDomIndexSet φ) hRE
  obtain ⟨e₀, he₀⟩ := hφ.exists_index (Partrec.none (α := ℕ) (σ := ℕ))
  obtain ⟨e₁, he₁⟩ := hφ.exists_index (Computable.const (0 : ℕ)).partrec
  have he₀_mem : e₀ ∈ emptyDomIndexSet φ := by
    rw [mem_emptyDomIndexSet, he₀]
    ext x
    simp
  have hsub : (φ e₀).IsSubfun (φ e₁) := by
    rw [he₀]
    exact PFun.none_isSubfun (φ e₁)
  have he₁_mem := hmono he₀_mem hsub
  rw [mem_emptyDomIndexSet] at he₁_mem
  have h0 : (0 : ℕ) ∈ (φ e₁).Dom := by simp [he₁]
  rw [he₁_mem] at h0
  exact h0

/-- Index set of total computable functions for a unary numbering `φ`. -/
def totalIndexSet (φ : ℕ → ℕ →. ℕ) : Set ℕ :=
  {e | ∀ x : ℕ, (φ e x).Dom}

/-- Membership in `totalIndexSet`. -/
@[simp]
theorem mem_totalIndexSet {φ : ℕ → ℕ →. ℕ} {e : ℕ} :
    e ∈ totalIndexSet φ ↔ ∀ x : ℕ, (φ e x).Dom :=
  Iff.rfl

/-- Definitional unfolding of `totalIndexSet`. -/
theorem totalIndexSet_def (φ : ℕ → ℕ →. ℕ) :
    totalIndexSet φ = {e | ∀ x : ℕ, (φ e x).Dom} :=
  Set.ext fun _ ↦ mem_totalIndexSet

/-- `totalIndexSet φ` is extensional. -/
theorem isExtensionalIndex_totalIndexSet (φ : ℕ → ℕ →. ℕ) :
    IsExtensionalIndex φ (totalIndexSet φ) :=
  fun _ _ h ↦ by simp [h]

/-- By Rice–Shapiro compactness, `totalIndexSet φ` is not computably enumerable. -/
theorem not_rePred_totalIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ¬ REPred (· ∈ totalIndexSet φ) := by
  intro hRE
  obtain ⟨_, hcomp⟩ := riceShapiro_mono_and_compact hφ (isExtensionalIndex_totalIndexSet φ) hRE
  obtain ⟨e₁, he₁⟩ := hφ.exists_index (Computable.const (0 : ℕ)).partrec
  have he₁_mem : e₁ ∈ totalIndexSet φ := fun x ↦ by simp [he₁]
  obtain ⟨L, _, hLmem⟩ := hcomp he₁_mem
  obtain ⟨c, hc⟩ := hφ.exists_index
    (Partrec.nat_iff.mpr (Nat.Partrec.of_dom_finite (finitePartFun_dom_finite L)))
  have hc_tot : ∀ x : ℕ, (finitePartFun L x).Dom := by
    have := hLmem c hc
    simpa [hc] using this
  have huniv : PFun.Dom (finitePartFun L) = Set.univ := by
    ext x
    rw [PFun.mem_dom (finitePartFun L) x]
    exact ⟨fun _ ↦ trivial, fun _ ↦ Part.dom_iff_mem.mp (hc_tot x)⟩
  have hfin_univ : (Set.univ : Set ℕ).Finite := huniv ▸ finitePartFun_dom_finite L
  exact Set.infinite_univ hfin_univ

/-- Index set of functions halting on input `0`. -/
def haltingAtZeroIndexSet (φ : ℕ → ℕ →. ℕ) : Set ℕ :=
  {e | (φ e 0).Dom}

/-- Membership in `haltingAtZeroIndexSet`. -/
@[simp]
theorem mem_haltingAtZeroIndexSet {φ : ℕ → ℕ →. ℕ} {e : ℕ} :
    e ∈ haltingAtZeroIndexSet φ ↔ (φ e 0).Dom :=
  Iff.rfl

/-- Definitional unfolding of `haltingAtZeroIndexSet`. -/
theorem haltingAtZeroIndexSet_def (φ : ℕ → ℕ →. ℕ) :
    haltingAtZeroIndexSet φ = {e | (φ e 0).Dom} :=
  Set.ext fun _ ↦ mem_haltingAtZeroIndexSet

/-- `haltingAtZeroIndexSet φ` is extensional. -/
theorem isExtensionalIndex_haltingAtZeroIndexSet (φ : ℕ → ℕ →. ℕ) :
    IsExtensionalIndex φ (haltingAtZeroIndexSet φ) :=
  fun _ _ h ↦ by simp [h]

/-- Positive c.e. witness via the reverse direction of Rice–Shapiro: `haltingAtZeroIndexSet φ`
is computably enumerable. -/
theorem rePred_haltingAtZeroIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    REPred (· ∈ haltingAtZeroIndexSet φ) := by
  rw [riceShapiro_ceIndexSet_finiteCompact_iff hφ (isExtensionalIndex_haltingAtZeroIndexSet φ)]
  let E : Set (List (ℕ × ℕ)) := Set.range (fun y : ℕ ↦ [(0, y)])
  have hE : REPred (· ∈ E) :=
    Computable.rePred_mem_range (f := fun y : ℕ ↦ [(0, y)])
      (Primrec.list_cons.to_comp.comp
        (Computable.pair (Computable.const 0) Computable.id) (Computable.const []))
  refine ⟨E, hE, fun e ↦ ?_⟩
  constructor
  · intro he
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp he
    refine ⟨[(0, y)], ⟨y, rfl⟩, ?_⟩
    rw [PFun.isSubfun_iff (θ := finitePartFun [(0, y)]) (f := φ e)]
    intro x z hz
    rw [mem_finitePartFun_iff] at hz
    by_cases hx : x = 0
    · subst hx
      have hzy : y = z := by simpa using hz
      exact hzy ▸ hy
    · have hbeq : (x == 0) = false := beq_false_of_ne hx
      simp [List.lookup, hbeq] at hz
  · rintro ⟨L, ⟨y, rfl⟩, hsub⟩
    exact Part.dom_iff_mem.mpr ⟨y, PFun.isSubfun_iff.mp hsub 0 y (by simp)⟩

/-- `haltingAtZeroIndexSet φ` is undecidable (by Rice's theorem). -/
theorem not_computablePred_haltingAtZeroIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ¬ ComputablePred (· ∈ haltingAtZeroIndexSet φ) := by
  refine rice_undecidable_of_nontrivial_extensional hφ
    (isExtensionalIndex_haltingAtZeroIndexSet φ) ?_ ?_
  · obtain ⟨e, he⟩ := hφ.exists_index (Computable.const (0 : ℕ)).partrec
    exact ⟨e, by simp [he]⟩
  · obtain ⟨e, he⟩ := hφ.exists_index (Partrec.none (α := ℕ) (σ := ℕ))
    exact ⟨e, by simp [he]⟩

/-- Bridge of `riceShapiro_ceIndexSet_finiteCompact_iff` to `Nat.Partrec.Code.indexSet`. -/
theorem riceShapiro_code_indexSet_finiteCompact_iff (C : Set (ℕ →. ℕ)) :
    REPred (· ∈ Code.indexSet C) ↔
      ∃ E : Set (List (ℕ × ℕ)), REPred (· ∈ E) ∧
        ∀ c : Code, c ∈ Code.indexSet C ↔ ∃ L ∈ E, PFun.IsSubfun (finitePartFun L) c.eval := by
  let A : Set ℕ := ofNat Code ⁻¹' Code.indexSet C
  have hRE_iff : REPred (· ∈ Code.indexSet C) ↔ REPred (· ∈ A) := by
    constructor
    · intro h
      exact h.of_manyOneReducible
        (ManyOneReducible.mk (· ∈ Code.indexSet C) (Computable.ofNat Code))
    · intro h
      exact (h.of_manyOneReducible (ManyOneReducible.mk (· ∈ A) Computable.encode)).of_eq
        fun c ↦ by simp [A]
  rw [hRE_iff, riceShapiro_ceIndexSet_finiteCompact_iff isAcceptableUnary_stdUnary
    (isExtensionalIndex_stdUnary_indexSet C)]
  constructor
  · rintro ⟨E, hE, hchar⟩
    refine ⟨E, hE, fun c ↦ ?_⟩
    simpa [A, stdUnary_encode] using hchar (encode c)
  · rintro ⟨E, hE, hchar⟩
    refine ⟨E, hE, fun e ↦ ?_⟩
    have h := hchar (ofNat Code e)
    have heq : (fun x ↦ (ofNat Code e).eval x) = stdUnary e := by
      funext x
      rfl
    simpa only [A, Set.mem_preimage, Denumerable.encode_ofNat, heq] using h

/-! ### Section 4: Diagonal Halting Index Set & Myhill's Isomorphism Theorem -/

/-- The diagonal halting index set `K_φ = {e | (φ e e).Dom}` for a unary numbering `φ`. -/
def haltingIndexSet (φ : ℕ → ℕ →. ℕ) : Set ℕ :=
  {e | (φ e e).Dom}

/-- Membership characterization for `haltingIndexSet`. -/
@[simp]
theorem mem_haltingIndexSet {φ : ℕ → ℕ →. ℕ} {e : ℕ} :
    e ∈ haltingIndexSet φ ↔ (φ e e).Dom :=
  Iff.rfl

/-- Definitional unfolding of `haltingIndexSet`. -/
theorem haltingIndexSet_def (φ : ℕ → ℕ →. ℕ) :
    haltingIndexSet φ = {e | (φ e e).Dom} :=
  Set.ext fun _ ↦ mem_haltingIndexSet

/-- For every acceptable unary numbering `φ`, `haltingIndexSet φ` is computably enumerable. -/
theorem rePred_haltingIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    REPred (· ∈ haltingIndexSet φ) :=
  (hφ.partrec₂.comp Computable.id Computable.id).dom_re

/-- For every acceptable unary numbering `φ`, the complement `(haltingIndexSet φ)ᶜ` is
productive. -/
theorem isProductive_compl_haltingIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    (haltingIndexSet φ)ᶜ.IsProductive := by
  obtain ⟨r, hr_comp, hr_eq⟩ :=
    exists_translation_of_isAcceptableUnary hφ isAcceptableUnary_stdUnary
  rw [Set.isProductive_iff]
  refine ⟨fun c : Code ↦ r (encode c), ?_⟩
  rw [Set.isProductiveFun_iff]
  refine ⟨hr_comp.comp Computable.encode, fun c hc ↦ ?_⟩
  have hcode : φ (r (encode c)) = c.eval := by
    rw [← hr_eq (encode c), stdUnary_encode]
  have hiff : r (encode c) ∈ c.domSet ↔ r (encode c) ∈ haltingIndexSet φ := by
    simp [hcode]
  have hnot_dom : r (encode c) ∉ c.domSet := fun hmem ↦
    (hc hmem) (hiff.mp hmem)
  exact ⟨fun hmem ↦ hnot_dom (hiff.mpr hmem), hnot_dom⟩

/-- For every acceptable unary numbering `φ`, `haltingIndexSet φ` is creative. -/
theorem isCreative_haltingIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    (haltingIndexSet φ).IsCreative :=
  Set.isCreative_iff.mpr ⟨rePred_haltingIndexSet hφ, isProductive_compl_haltingIndexSet hφ⟩

/-- For every acceptable unary numbering `φ`, `haltingIndexSet φ` is undecidable. -/
theorem not_computablePred_haltingIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    ¬ ComputablePred (· ∈ haltingIndexSet φ) :=
  (isCreative_haltingIndexSet hφ).not_computablePred

/-- **Myhill's Theorem (Creative implies One-One Complete via Kleene Recursion)**: proved directly
using `code_kleene_secondRecursion_parametric`, program padding `Code.pad`, and an injective
productive function for `Cᶜ`. -/
theorem isOneOneComplete_of_isCreative {C : Set ℕ} (hC : C.IsCreative) :
    REPred.IsOneOneComplete (· ∈ C) := by
  rw [REPred.isOneOneComplete_iff]
  refine ⟨hC.rePred, fun p hp ↦ ?_⟩
  obtain ⟨g, hg_inj, hg_prod⟩ := hC.isProductive_compl.exists_injective_isProductiveFun
  have hR : REPred (fun q : (ℕ × Code) × ℕ ↦ p q.1.1 ∧ q.2 = g (Code.pad q.1.2 q.1.1)) := by
    have hp' : REPred (fun q : (ℕ × Code) × ℕ ↦ p q.1.1) :=
      hp.of_manyOneReducible
        (ManyOneReducible.mk p (Computable.fst.comp Computable.fst))
    have heq' : ComputablePred (fun q : (ℕ × Code) × ℕ ↦
        q.2 = g (Code.pad q.1.2 q.1.1)) := by
      have hcmp : Computable (fun q : (ℕ × Code) × ℕ ↦
          q.2 == g (Code.pad q.1.2 q.1.1)) :=
        Primrec.beq.to_comp.comp Computable.snd
          (hg_prod.computable.comp
            (Code.computable₂_pad.comp (Computable.snd.comp Computable.fst)
              (Computable.fst.comp Computable.fst)))
      exact ComputablePred.computable_iff.mpr ⟨_, hcmp, funext fun q ↦ by simp⟩
    exact rePred_and hp' heq'.to_re
  obtain ⟨c₀, hc₀⟩ := rePred_exists_code hR
  have hpart : Partrec (fun q : (ℕ × Code) × ℕ ↦ c₀.eval (encode q)) :=
    Code.eval_part.comp (Computable.const c₀) Computable.encode
  have hnat : Nat.Partrec (fun n : ℕ ↦
      c₀.eval (encode (((Nat.unpair (Nat.unpair n).1).1,
        ofNat Code (Nat.unpair (Nat.unpair n).1).2), (Nat.unpair n).2))) :=
    Partrec.nat_iff.mp (hpart.comp
      (Computable.pair
        (Computable.pair
          (Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))
          ((Computable.ofNat Code).comp
            (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair)))))
        (Computable.snd.comp Computable.unpair)))
  obtain ⟨c₁, hc₁⟩ := Code.exists_code.mp hnat
  let F (x : ℕ) (c : Code) : Code := c₁.curry (Nat.pair x (encode c))
  have hF_comp : Computable₂ F :=
    Code.primrec₂_curry.to_comp.comp (Computable.const c₁)
      (Primrec₂.natPair.to_comp.comp Computable.fst
        (Computable.encode.comp Computable.snd))
  obtain ⟨h, hh_comp, hh_eq⟩ := code_kleene_secondRecursion_parametric hF_comp
  let r (x : ℕ) : Code := Code.pad (h x) x
  have hr_comp : Computable r := Code.computable₂_pad.comp hh_comp Computable.id
  have hr_inj : Function.Injective r := fun x₁ x₂ hrx ↦ (Code.pad_inj.mp hrx).2
  have hdom : ∀ x y : ℕ, y ∈ (r x).domSet ↔ p x ∧ y = g (r x) := by
    intro x y
    rw [Code.mem_domSet, Code.eval_pad, hh_eq x]
    simp only [F, Code.eval_curry, hc₁, Nat.unpair_pair, Denumerable.ofNat_encode]
    exact (hc₀ ((x, h x), y)).symm
  have hred_iff : ∀ x : ℕ, p x ↔ g (r x) ∈ C := by
    intro x
    constructor
    · intro hpx
      by_contra hnotC
      have hsub : (r x).domSet ⊆ Cᶜ := by
        intro y hy
        obtain ⟨_, rfl⟩ := (hdom x y).mp hy
        exact hnotC
      have hprod := hg_prod.mem_diff hsub
      exact hprod.2 ((hdom x (g (r x))).mpr ⟨hpx, rfl⟩)
    · intro hmemC
      by_contra hnpx
      have hsub : (r x).domSet ⊆ Cᶜ := by
        intro y hy
        exact False.elim (hnpx ((hdom x y).mp hy).1)
      exact (hg_prod.mem_diff hsub).1 hmemC
  refine ⟨fun x ↦ g (r x), hg_prod.computable.comp hr_comp, hg_inj.comp hr_inj, ?_⟩
  intro x
  exact hred_iff x

/-- For every acceptable unary numbering `φ`, `haltingIndexSet φ` is one-one complete. -/
theorem isOneOneComplete_haltingIndexSet {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ) :
    REPred.IsOneOneComplete (· ∈ haltingIndexSet φ) :=
  isOneOneComplete_of_isCreative (isCreative_haltingIndexSet hφ)

/-- Effective Cantor–Bernstein computable permutation transporting two one-one equivalent sets
on `ℕ`, constructed directly via `Equiv.myhillNat`. -/
private lemma exists_computable_perm_of_oneOneEquiv {A B : Set ℕ}
    (h : OneOneEquiv (· ∈ A) (· ∈ B)) :
    ∃ σ : ℕ ≃ ℕ, σ.Computable ∧ σ '' A = B := by
  obtain ⟨⟨f, hf_comp, hf_inj, hf_iff⟩, ⟨g, hg_comp, hg_inj, hg_iff⟩⟩ := h
  refine ⟨Equiv.myhillNat hf_inj hg_inj,
    Equiv.computable_myhillNat hf_inj hg_inj hf_comp hg_comp, ?_⟩
  ext y
  rw [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (Equiv.myhillNat_iff hf_inj hg_inj (fun a ↦ hf_iff a)
      (fun b ↦ hg_iff b) x).mp hx
  · intro hy
    refine ⟨(Equiv.myhillNat hf_inj hg_inj).symm y, ?_, Equiv.apply_symm_apply _ y⟩
    have hiff := Equiv.myhillNat_iff hf_inj hg_inj (fun a ↦ hf_iff a)
      (fun b ↦ hg_iff b) ((Equiv.myhillNat hf_inj hg_inj).symm y)
    rw [Equiv.apply_symm_apply] at hiff
    exact hiff.mpr hy

/-- **Myhill's Creative / One-One Complete Isomorphism Theorem**: for any acceptable unary
numbering `φ` and any `C : Set ℕ`, the following four properties are equivalent:
1. `C` is creative;
2. `C` is many-one complete for c.e. predicates;
3. `C` is one-one complete for c.e. predicates;
4. `C` is computably isomorphic to `haltingIndexSet φ` via a computable permutation of `ℕ`. -/
theorem myhill_creative_oneOneComplete_isomorphism {φ : ℕ → ℕ →. ℕ} (hφ : IsAcceptableUnary φ)
    (C : Set ℕ) :
    List.TFAE
      [ C.IsCreative
      , REPred.IsManyOneComplete (· ∈ C)
      , REPred.IsOneOneComplete (· ∈ C)
      , ∃ σ : ℕ ≃ ℕ, σ.Computable ∧ σ '' C = haltingIndexSet φ ] := by
  tfae_have 1 → 3 := isOneOneComplete_of_isCreative
  tfae_have 3 → 4 := fun hC1 ↦
    exists_computable_perm_of_oneOneEquiv
      (hC1.oneOneEquiv (isOneOneComplete_haltingIndexSet hφ))
  tfae_have 4 → 2 := by
    rintro ⟨σ, hσ_comp, hσ_img⟩
    have hiff : ∀ x : ℕ, x ∈ C ↔ σ x ∈ haltingIndexSet φ := fun x ↦ by
      rw [← hσ_img]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ σ.injective hyx ▸ hy⟩
    have hmeq : ManyOneEquiv (· ∈ C) (· ∈ haltingIndexSet φ) :=
      ⟨⟨σ, hσ_comp.1, fun x ↦ hiff x⟩,
        ⟨σ.symm, hσ_comp.symm.1,
          fun y ↦ by simpa [Equiv.apply_symm_apply] using (hiff (σ.symm y)).symm⟩⟩
    exact hmeq.isManyOneComplete_iff.mpr (isOneOneComplete_haltingIndexSet hφ).isManyOneComplete
  tfae_have 2 → 1 := fun hCm ↦ hCm.isCreative
  tfae_finish

/-- **Myhill's Isomorphism for Creative Sets**: any two creative subsets of `ℕ` are related by
a computable permutation `σ : ℕ ≃ ℕ`, constructed via `Equiv.myhillNat`. -/
theorem creative_exists_computable_perm_eq {C₁ C₂ : Set ℕ}
    (h₁ : C₁.IsCreative) (h₂ : C₂.IsCreative) :
    ∃ σ : ℕ ≃ ℕ, σ.Computable ∧ σ '' C₁ = C₂ :=
  exists_computable_perm_of_oneOneEquiv
    ((isOneOneComplete_of_isCreative h₁).oneOneEquiv (isOneOneComplete_of_isCreative h₂))

/-- **Myhill's Isomorphism for One-One Complete Sets**: any two one-one complete subsets of `ℕ`
are related by a computable permutation `σ : ℕ ≃ ℕ`, constructed via `Equiv.myhillNat`. -/
theorem oneOneComplete_exists_computable_perm_eq {C₁ C₂ : Set ℕ}
    (h₁ : REPred.IsOneOneComplete (· ∈ C₁)) (h₂ : REPred.IsOneOneComplete (· ∈ C₂)) :
    ∃ σ : ℕ ≃ ℕ, σ.Computable ∧ σ '' C₁ = C₂ :=
  exists_computable_perm_of_oneOneEquiv (h₁.oneOneEquiv h₂)

/-- Negative witness: `{0}` is computably enumerable (in fact decidable), hence not creative. -/
theorem rePred_singleton_zero_and_not_isCreative :
    REPred (· ∈ ({0} : Set ℕ)) ∧ ¬ ({0} : Set ℕ).IsCreative := by
  have hcomp : ComputablePred (· ∈ ({0} : Set ℕ)) :=
    (Set.finite_singleton (0 : ℕ)).computablePred
  exact ⟨hcomp.to_re, fun hCr ↦ hCr.not_computablePred hcomp⟩

end PaperLib.Computability.Partrec

end

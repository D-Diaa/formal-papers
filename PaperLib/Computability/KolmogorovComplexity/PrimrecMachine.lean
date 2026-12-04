/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Primrec.CodeSerialization
public import PaperLib.Computability.KolmogorovComplexity.SelfDelimitingCode

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Log
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Primitive Recursive Kolmogorov Machines and Uniform Description-Length Bounds

This module compiles `Nat.Primrec.Code` programs into plain and self-delimiting prefix-free
Kolmogorov machines, establishes `μ`-free Kleene code realizations and Kraft inequalities for
self-delimiting wrappers, constructs universal Polish code-tree prefix-free evaluators, and proves
uniform additive-constant description-length bounds across all primitive recursive programs under
standard Lean axioms.

## Main declarations

- `PaperLib.primrecCodePlainMachine`, `PaperLib.isPlainMachine_primrecCodePlainMachine`,
  `PaperLib.exists_isMuFree_evalPlainCode_eq_primrecCodePlainMachine`,
  `PaperLib.not_isPrefixFreeMachine_primrecCodePlainMachine`,
  `PaperLib.primrecCodeCondPlainMachine`: plain-machine compilation of `Nat.Primrec.Code` programs,
  `μ`-free Kleene realization, and non-prefix-freeness of unguarded total machines.
- `PaperLib.prefixWrapMachine`, `PaperLib.primrecCodePrefixWrapper`,
  `PaperLib.exists_evalPrefixCode_eq_primrecCodePrefixWrapper`: self-delimiting prefix-free
  wrapper combinator, agreement between `evalPlainCode` and `evalPrefixCode`, and Kraft bounds on
  halting domains.
- `PaperLib.primrecCodeTreeCondMachine`, `PaperLib.primrecCodeTreeArgMachine`: universal
  conditional and unconditional prefix-free evaluators on Polish-serialized `Nat.Primrec.Code`
  programs.
- `PaperLib.exists_uniform_prefixComplexityNat_primrecCode_le`,
  `PaperLib.exists_uniform_prefixComplexityCond_primrecCode_le`,
  `PaperLib.exists_uniform_prefixComplexityNat_primrecCode_log_le`,
  `PaperLib.exists_uniform_plainComplexityNat_primrecCode_le`: uniform additive-constant
  Kolmogorov complexity bounds across all `c : Nat.Primrec.Code` and `n : ℕ`.
-/

public section

namespace PaperLib

open Computability InformationTheory Encodable
open scoped ENNReal

section PlainMachineCompilation

/-- Total plain binary machine compiled from `c : Nat.Primrec.Code`, evaluating `c.eval` on
`ofBits p` and outputting the unary representation `natAsString (c.eval (ofBits p))`. -/
def primrecCodePlainMachine (c : Nat.Primrec.Code) (p _ : List Bool) : Part (List Bool) :=
  Part.some (natAsString (c.eval (ofBits p)))

/-- Definitional unfolding of `primrecCodePlainMachine`. -/
lemma primrecCodePlainMachine_def (c : Nat.Primrec.Code) (p y : List Bool) :
    primrecCodePlainMachine c p y = Part.some (natAsString (c.eval (ofBits p))) := by rfl

/-- Evaluation equation for `primrecCodePlainMachine` at any `(p, y)`. -/
@[simp, grind =]
lemma primrecCodePlainMachine_apply (c : Nat.Primrec.Code) (p y : List Bool) :
    primrecCodePlainMachine c p y = Part.some (natAsString (c.eval (ofBits p))) := by rfl

/-- On canonical binary inputs `n.bits`, `primrecCodePlainMachine c` outputs
`natAsString (c.eval n)`. -/
lemma primrecCodePlainMachine_bits (c : Nat.Primrec.Code) (n : ℕ) (y : List Bool) :
    primrecCodePlainMachine c n.bits y = Part.some (natAsString (c.eval n)) := by
  simp

/-- Every compiled machine `primrecCodePlainMachine c` is a plain Kolmogorov machine. -/
theorem isPlainMachine_primrecCodePlainMachine (c : Nat.Primrec.Code) :
    IsPlainMachine (primrecCodePlainMachine c) := by
  have hprim_out : Primrec (fun py : List Bool × List Bool ↦
      natAsString (c.eval (ofBits py.1))) :=
    primrec_natAsString.comp ((Nat.Primrec.Code.primrec_eval c).comp
      (primrec_ofBits.comp Primrec.fst))
  exact isPlainMachine_iff.mpr (hprim_out.to_comp.partrec.of_eq fun _ ↦ rfl)

/-- Every compiled machine `primrecCodePlainMachine c` is realized under `evalPlainCode` by a
`μ`-free Kleene code `d : Nat.Partrec.Code`. -/
theorem exists_isMuFree_evalPlainCode_eq_primrecCodePlainMachine (c : Nat.Primrec.Code) :
    ∃ d : Nat.Partrec.Code, d.IsMuFree ∧ evalPlainCode d = primrecCodePlainMachine c := by
  let g : ℕ → ℕ := fun e ↦ Encodable.encode
    (natAsString (c.eval (ofBits ((Encodable.decode (α := List Bool × List Bool) e).getD
      ([], [])).1)))
  have hg : Primrec g :=
    Primrec.encode.comp (primrec_natAsString.comp ((Nat.Primrec.Code.primrec_eval c).comp
      (primrec_ofBits.comp (Primrec.fst.comp (Primrec.option_getD.comp Primrec.decode
        (Primrec.const ([], [])))))))
  obtain ⟨c', hc'⟩ := Nat.Primrec.Code.exists_code_primrec.mp hg
  refine ⟨c'.toPartrecCode, Nat.Primrec.Code.isMuFree_toPartrecCode c',
    funext fun p ↦ funext fun y ↦ ?_⟩
  simp only [evalPlainCode_def, Nat.Primrec.Code.eval_toPartrecCode, hc', g, encodek,
    Option.getD_some, Part.map_some, primrecCodePlainMachine_def]

/-- The unguarded total compilation `primrecCodePlainMachine c` is never a prefix-free machine. -/
theorem not_isPrefixFreeMachine_primrecCodePlainMachine (c : Nat.Primrec.Code) :
    ¬ IsPrefixFreeMachine (primrecCodePlainMachine c) := by
  intro hpf
  have hdom0 : (primrecCodePlainMachine c [] []).Dom := by simp
  have hdom1 : (primrecCodePlainMachine c [false] []).Dom := by simp
  have heq : ([] : List Bool) = [false] :=
    hpf.isPrefixFree_dom [] [] hdom0 [false] hdom1 List.nil_prefix
  simp at heq

/-- Conditional plain machine compiling `c : Nat.Primrec.Code` on the length `y.length` of the
auxiliary input `y`. -/
def primrecCodeCondPlainMachine (c : Nat.Primrec.Code) (_ y : List Bool) : Part (List Bool) :=
  Part.some (natAsString (c.eval y.length))

/-- Definitional unfolding of `primrecCodeCondPlainMachine`. -/
lemma primrecCodeCondPlainMachine_def (c : Nat.Primrec.Code) (p y : List Bool) :
    primrecCodeCondPlainMachine c p y = Part.some (natAsString (c.eval y.length)) := by rfl

/-- Evaluation equation for `primrecCodeCondPlainMachine` at any `(p, y)`. -/
@[simp, grind =]
lemma primrecCodeCondPlainMachine_apply (c : Nat.Primrec.Code) (p y : List Bool) :
    primrecCodeCondPlainMachine c p y = Part.some (natAsString (c.eval y.length)) := by rfl

/-- `primrecCodeCondPlainMachine c` is a plain machine for every `c : Nat.Primrec.Code`. -/
theorem isPlainMachine_primrecCodeCondPlainMachine (c : Nat.Primrec.Code) :
    IsPlainMachine (primrecCodeCondPlainMachine c) :=
  isPlainMachine_iff.mpr
    (primrec_natAsString.comp ((Nat.Primrec.Code.primrec_eval c).comp
      (Primrec.list_length.comp Primrec.snd))).to_comp.partrec

end PlainMachineCompilation

section PrefixFreeWrappers

/-- Self-delimiting wrapper combinator restricting a conditional machine `M` to programs parsed
by `dec : List Bool → Option (List Bool)`. -/
def prefixWrapMachine (dec : List Bool → Option (List Bool))
    (M : List Bool → List Bool → Part (List Bool)) (w y : List Bool) : Part (List Bool) :=
  (Part.ofOption (dec w)).bind fun p ↦ M p y

/-- Definitional unfolding of `prefixWrapMachine`. -/
lemma prefixWrapMachine_def (dec : List Bool → Option (List Bool))
    (M : List Bool → List Bool → Part (List Bool)) (w y : List Bool) :
    prefixWrapMachine dec M w y = (Part.ofOption (dec w)).bind fun p ↦ M p y := by rfl

/-- `prefixWrapMachine dec M` is a plain machine whenever `dec` is primitive recursive and `M` is
plain. -/
theorem isPlainMachine_prefixWrapMachine {dec : List Bool → Option (List Bool)}
    (hdec : Primrec dec) {M : List Bool → List Bool → Part (List Bool)} (hM : IsPlainMachine M) :
    IsPlainMachine (prefixWrapMachine dec M) := by
  refine isPlainMachine_iff.mpr ?_
  have h1 : Partrec (fun wy : List Bool × List Bool ↦ Part.ofOption (dec wy.1)) :=
    (hdec.comp Primrec.fst).to_comp.ofOption
  have h2 : Partrec₂ (fun (wy : List Bool × List Bool) (p : List Bool) ↦ M p wy.2) :=
    (isPlainMachine_iff.mp hM).comp Computable.snd (Computable.snd.comp Computable.fst)
  exact (Partrec.bind h1 h2).of_eq fun ⟨w, y⟩ ↦ by
    ext x
    simp [prefixWrapMachine_def]

/-- `prefixWrapMachine dec M` is a prefix-free machine whenever `dec` is primitive recursive with
prefix-free domain `{w | (dec w).isSome}` and `M` is plain. -/
theorem isPrefixFreeMachine_prefixWrapMachine {dec : List Bool → Option (List Bool)}
    (hdec : Primrec dec) (hpf : IsPrefixFree {w : List Bool | (dec w).isSome = true})
    {M : List Bool → List Bool → Part (List Bool)} (hM : IsPlainMachine M) :
    IsPrefixFreeMachine (prefixWrapMachine dec M) := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_prefixWrapMachine hdec hM, fun y ↦ ?_⟩
  refine hpf.anti fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq, Part.dom_iff_mem] at hw
  rcases hw with ⟨x, hx⟩
  rw [prefixWrapMachine_def, Part.mem_bind_iff] at hx
  rcases hx with ⟨p, hp, _⟩
  rw [Part.mem_ofOption] at hp
  rw [Set.mem_ofPred_eq, hp]
  rfl

/-- Canonical logarithmic-overhead prefix-free wrapper of `primrecCodePlainMachine c`. -/
def primrecCodePrefixWrapper (c : Nat.Primrec.Code) : List Bool → List Bool → Part (List Bool) :=
  prefixWrapMachine decodeLogSelfDelim (primrecCodePlainMachine c)

/-- Definitional unfolding of `primrecCodePrefixWrapper`. -/
lemma primrecCodePrefixWrapper_def (c : Nat.Primrec.Code) (w y : List Bool) :
    primrecCodePrefixWrapper c w y =
      prefixWrapMachine decodeLogSelfDelim (primrecCodePlainMachine c) w y := by rfl

/-- Evaluating `primrecCodePrefixWrapper c` on `logSelfDelim p` recovers
`natAsString (c.eval (ofBits p))`. -/
@[simp, grind =]
lemma primrecCodePrefixWrapper_logSelfDelim (c : Nat.Primrec.Code) (p y : List Bool) :
    primrecCodePrefixWrapper c (logSelfDelim p) y =
      Part.some (natAsString (c.eval (ofBits p))) := by
  simp [primrecCodePrefixWrapper_def, prefixWrapMachine_def]

/-- Evaluating `primrecCodePrefixWrapper c` on `logNatPrefixCode n` recovers
`natAsString (c.eval n)`. -/
@[simp, grind =]
lemma primrecCodePrefixWrapper_logNatPrefixCode (c : Nat.Primrec.Code) (n : ℕ) (y : List Bool) :
    primrecCodePrefixWrapper c (logNatPrefixCode n) y = Part.some (natAsString (c.eval n)) := by
  simp [logNatPrefixCode_def]

/-- Exact halting domain of `primrecCodePrefixWrapper c` on any auxiliary input `y`. -/
theorem dom_primrecCodePrefixWrapper (c : Nat.Primrec.Code) (y : List Bool) :
    {w : List Bool | (primrecCodePrefixWrapper c w y).Dom} = Set.range logSelfDelim := by
  ext w
  simp only [Set.mem_ofPred_eq, primrecCodePrefixWrapper_def, prefixWrapMachine_def,
    Part.dom_iff_mem, Set.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    rw [Part.mem_bind_iff] at hx
    rcases hx with ⟨p, hp, _⟩
    rw [Part.mem_ofOption] at hp
    exact ⟨p, (decodeLogSelfDelim_eq_some_iff.mp hp).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨natAsString (c.eval (ofBits p)), by simp⟩

/-- `primrecCodePrefixWrapper c` is a prefix-free machine for every `c : Nat.Primrec.Code`. -/
theorem isPrefixFreeMachine_primrecCodePrefixWrapper (c : Nat.Primrec.Code) :
    IsPrefixFreeMachine (primrecCodePrefixWrapper c) := by
  have hpf : IsPrefixFree {w : List Bool | (decodeLogSelfDelim w).isSome = true} := by
    refine isPrefixFree_range_logSelfDelim.anti fun w hw ↦ ?_
    rw [Set.mem_ofPred_eq, Option.isSome_iff_exists] at hw
    rcases hw with ⟨s, hs⟩
    exact ⟨s, (decodeLogSelfDelim_eq_some_iff.mp hs).symm⟩
  exact isPrefixFreeMachine_prefixWrapMachine primrec_decodeLogSelfDelim hpf
    (isPlainMachine_primrecCodePlainMachine c)

/-- Every `primrecCodePrefixWrapper c` coincides simultaneously with `evalPlainCode d` and
stage-trimmed `evalPrefixCode d` for some Kleene code `d : Nat.Partrec.Code`. -/
theorem exists_evalPrefixCode_eq_primrecCodePrefixWrapper (c : Nat.Primrec.Code) :
    ∃ d : Nat.Partrec.Code,
      evalPlainCode d = primrecCodePrefixWrapper c ∧
        evalPrefixCode d = primrecCodePrefixWrapper c := by
  have hpfM := isPrefixFreeMachine_primrecCodePrefixWrapper c
  obtain ⟨d, hd⟩ := exists_evalPlainCode_eq hpfM.isPlainMachine
  refine ⟨d, hd, funext fun w ↦ funext fun y ↦ ?_⟩
  have hpf : IsPrefixFree {q : List Bool | (evalPlainCode d q y).Dom} := by
    rw [hd]
    exact hpfM.isPrefixFree_dom y
  rw [evalPrefixCode_eq_evalPlainCode hpf, hd]

/-- Kraft inequality in `ℝ≥0∞` for the halting domain of `primrecCodePrefixWrapper c`. -/
theorem tsum_ennreal_dom_primrecCodePrefixWrapper_le_one (c : Nat.Primrec.Code) (y : List Bool) :
    (∑' w : {w : List Bool | (primrecCodePrefixWrapper c w y).Dom}, (2 : ℝ≥0∞)⁻¹ ^ w.1.length) ≤
      1 :=
  ((isPrefixFreeMachine_primrecCodePrefixWrapper c).isPrefixFree_dom
    y).tsum_ennreal_two_inv_pow_length_le_one

/-- Kraft inequality in `ℝ` for the halting domain of `primrecCodePrefixWrapper c`. -/
theorem tsum_real_dom_primrecCodePrefixWrapper_le_one (c : Nat.Primrec.Code) (y : List Bool) :
    (∑' w : {w : List Bool | (primrecCodePrefixWrapper c w y).Dom}, (2 : ℝ)⁻¹ ^ w.1.length) ≤ 1 :=
  ((isPrefixFreeMachine_primrecCodePrefixWrapper c).isPrefixFree_dom
    y).tsum_two_inv_pow_length_le_one

end PrefixFreeWrappers

section DescriptionLengthBounds

/-- Universal conditional prefix-free machine evaluating `c.eval y.length` on Polish code-tree
programs `codeTreeBits c`. -/
def primrecCodeTreeCondMachine (w y : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeCodeTree w)).map fun c ↦ natAsString (c.eval y.length)

/-- Definitional unfolding of `primrecCodeTreeCondMachine`. -/
lemma primrecCodeTreeCondMachine_def (w y : List Bool) :
    primrecCodeTreeCondMachine w y =
      (Part.ofOption (decodeCodeTree w)).map fun c ↦ natAsString (c.eval y.length) := by rfl

/-- Evaluating `primrecCodeTreeCondMachine` on `codeTreeBits c` and `natAsString n` outputs
`natAsString (c.eval n)`. -/
@[simp, grind =]
lemma primrecCodeTreeCondMachine_codeTreeBits (c : Nat.Primrec.Code) (n : ℕ) :
    primrecCodeTreeCondMachine (codeTreeBits c) (natAsString n) =
      Part.some (natAsString (c.eval n)) := by
  simp [primrecCodeTreeCondMachine_def]

/-- `primrecCodeTreeCondMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_primrecCodeTreeCondMachine :
    IsPrefixFreeMachine primrecCodeTreeCondMachine := by
  have h1 : Partrec (fun wy : List Bool × List Bool ↦ Part.ofOption (decodeCodeTree wy.1)) :=
    (primrec_decodeCodeTree.comp Primrec.fst).to_comp.ofOption
  have h2 : Computable₂ (fun (wy : List Bool × List Bool) (c : Nat.Primrec.Code) ↦
      natAsString (c.eval wy.2.length)) :=
    Computable₂.mk <| primrec_natAsString.to_comp.comp
      (Nat.Primrec.Code.computable₂_eval.comp Computable.snd
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst)))
  have hplain : IsPlainMachine primrecCodeTreeCondMachine :=
    isPlainMachine_iff.mpr ((Partrec.map h1 h2).of_eq fun p ↦
      (primrecCodeTreeCondMachine_def p.1 p.2).symm)
  refine isPrefixFreeMachine_iff.mpr ⟨hplain, fun y ↦ ?_⟩
  refine isPrefixFree_range_codeTreeBits.anti fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq, Part.dom_iff_mem] at hw
  rcases hw with ⟨x, hx⟩
  rw [primrecCodeTreeCondMachine_def, Part.mem_map_iff] at hx
  rcases hx with ⟨c, hc, _⟩
  rw [Part.mem_ofOption] at hc
  exact ⟨c, (decodeCodeTree_eq_some_iff.mp hc).symm⟩

private def decodeCodeTreeAndNat (w : List Bool) : Option (Nat.Primrec.Code × ℕ) :=
  match decodeCodeTreeStep w with
  | none => none
  | some (c, rest) =>
    match decodeLogNatStep rest with
    | some (n, []) => some (c, n)
    | _ => none

private lemma primrec_decodeCodeTreeAndNat : Primrec decodeCodeTreeAndNat := by
  have h2 : Primrec₂ (fun (_ : List Bool) (cr : Nat.Primrec.Code × List Bool) ↦
      (decodeLogNatStep cr.2).bind fun nt ↦ if nt.2 = [] then some (cr.1, nt.1) else none) := by
    refine Primrec₂.mk ?_
    have hstep1 : Primrec (fun p : List Bool × (Nat.Primrec.Code × List Bool) ↦
        decodeLogNatStep p.2.2) :=
      primrec_decodeLogNatStep.comp (Primrec.snd.comp Primrec.snd)
    have hstep2 : Primrec₂ (fun (p : List Bool × (Nat.Primrec.Code × List Bool))
        (nt : ℕ × List Bool) ↦ if nt.2 = [] then some (p.2.1, nt.1) else none) :=
      Primrec₂.mk <| Primrec.ite
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
        (Primrec.option_some.comp
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)))
        (Primrec.const none)
    exact Primrec.option_bind hstep1 hstep2
  refine (Primrec.option_bind primrec_decodeCodeTreeStep h2).of_eq fun w ↦ ?_
  rw [decodeCodeTreeAndNat]
  rcases decodeCodeTreeStep w with _ | ⟨c, rest⟩
  · rfl
  · simp only [Option.bind_some]
    rcases decodeLogNatStep rest with _ | ⟨n, tail⟩
    · simp
    · cases tail <;> simp

/-- Universal unconditional prefix-free machine decoding `(c, n)` from
`codeTreeBits c ++ logNatPrefixCode n` and outputting `natAsString (c.eval n)`. -/
def primrecCodeTreeArgMachine (w _ : List Bool) : Part (List Bool) :=
  (Part.ofOption (decodeCodeTreeAndNat w)).map fun cn ↦ natAsString (cn.1.eval cn.2)

/-- Definitional unfolding of `primrecCodeTreeArgMachine`. -/
lemma primrecCodeTreeArgMachine_def (w y : List Bool) :
    primrecCodeTreeArgMachine w y =
      Part.ofOption (match decodeCodeTreeStep w with
        | none => none
        | some (c, rest) =>
          match decodeLogNatStep rest with
          | some (n, []) => some (natAsString (c.eval n))
          | _ => none) := by
  unfold primrecCodeTreeArgMachine decodeCodeTreeAndNat
  rcases decodeCodeTreeStep w with _ | ⟨c, rest⟩
  · simp
  · dsimp only
    rcases decodeLogNatStep rest with _ | ⟨n, tail⟩
    · simp
    · cases tail <;> simp

/-- Evaluating `primrecCodeTreeArgMachine` on `codeTreeBits c ++ logNatPrefixCode n` outputs
`natAsString (c.eval n)`. -/
@[simp, grind =]
lemma primrecCodeTreeArgMachine_eval (c : Nat.Primrec.Code) (n : ℕ) (y : List Bool) :
    primrecCodeTreeArgMachine (codeTreeBits c ++ logNatPrefixCode n) y =
      Part.some (natAsString (c.eval n)) := by
  have hnat := decodeLogNatStep_append n []
  rw [List.append_nil] at hnat
  simp [primrecCodeTreeArgMachine_def, hnat]

/-- `primrecCodeTreeArgMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_primrecCodeTreeArgMachine :
    IsPrefixFreeMachine primrecCodeTreeArgMachine := by
  have h1 : Partrec (fun wy : List Bool × List Bool ↦ Part.ofOption (decodeCodeTreeAndNat wy.1)) :=
    (primrec_decodeCodeTreeAndNat.comp Primrec.fst).to_comp.ofOption
  have h2 : Computable₂ (fun (_ : List Bool × List Bool) (cn : Nat.Primrec.Code × ℕ) ↦
      natAsString (cn.1.eval cn.2)) :=
    Computable₂.mk <| primrec_natAsString.to_comp.comp
      (Nat.Primrec.Code.computable₂_eval.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
  have hplain : IsPlainMachine primrecCodeTreeArgMachine :=
    isPlainMachine_iff.mpr ((Partrec.map h1 h2).of_eq fun p ↦ by rfl)
  refine isPrefixFreeMachine_iff.mpr ⟨hplain, fun y w₁ hw₁ w₂ hw₂ hpref ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Part.dom_iff_mem, primrecCodeTreeArgMachine_def,
    Part.mem_ofOption] at hw₁ hw₂
  rcases hw₁ with ⟨_, hx₁⟩
  rcases hw₂ with ⟨_, hx₂⟩
  rcases h1a : decodeCodeTreeStep w₁ with _ | ⟨c₁, r₁⟩
  · simp [h1a] at hx₁
  · simp only [h1a] at hx₁
    rcases h1b : decodeLogNatStep r₁ with _ | ⟨n₁, t₁⟩
    · simp [h1b] at hx₁
    · cases t₁ with
      | cons _ _ => simp [h1b] at hx₁
      | nil =>
        rcases h2a : decodeCodeTreeStep w₂ with _ | ⟨c₂, r₂⟩
        · simp [h2a] at hx₂
        · simp only [h2a] at hx₂
          rcases h2b : decodeLogNatStep r₂ with _ | ⟨n₂, t₂⟩
          · simp [h2b] at hx₂
          · cases t₂ with
            | cons _ _ => simp [h2b] at hx₂
            | nil =>
              have hw1_eq : w₁ = codeTreeBits c₁ ++ logNatPrefixCode n₁ := by
                rw [decodeCodeTreeStep_eq_some_iff.mp h1a]
                have := decodeLogNatStep_eq_some_iff.mp h1b
                rw [List.append_nil] at this
                rw [this]
              have hw2_eq : w₂ = codeTreeBits c₂ ++ logNatPrefixCode n₂ := by
                rw [decodeCodeTreeStep_eq_some_iff.mp h2a]
                have := decodeLogNatStep_eq_some_iff.mp h2b
                rw [List.append_nil] at this
                rw [this]
              rcases hpref with ⟨ext, hext⟩
              have hstep1 := congr_arg decodeCodeTreeStep hext
              rw [hw1_eq, List.append_assoc, decodeCodeTreeStep_append, hw2_eq,
                decodeCodeTreeStep_append] at hstep1
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep1
              rcases hstep1 with ⟨rfl, htail⟩
              have hstep2 := congr_arg decodeLogNatStep htail
              rw [decodeLogNatStep_append, ← List.append_nil (logNatPrefixCode n₂),
                decodeLogNatStep_append] at hstep2
              simp only [Option.some.injEq, Prod.mk.injEq] at hstep2
              rcases hstep2 with ⟨rfl, _⟩
              rw [hw1_eq, hw2_eq]

/-- Fixed-code conditional bound: for each `c : Nat.Primrec.Code`, there exists a constant `d`
such that `K(0^{c.eval n} ∣ 0^n) ≤ d` for all `n`. -/
theorem primrecCode_prefixComplexityCond_le_const (c : Nat.Primrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, prefixComplexityCond (natAsString (c.eval n)) (natAsString n) ≤ d := by
  let M : List Bool → List Bool →. List Bool := fun p y ↦
    if p = [] then Part.some (natAsString (c.eval y.length)) else Part.none
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some (natAsString (c.eval py.2.length)) else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.option_some.comp (primrec_natAsString.comp
        ((Nat.Primrec.Code.primrec_eval c).comp (Primrec.list_length.comp Primrec.snd))))
      (Primrec.const none)
  have hM : IsPrefixFreeMachine M := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun y p₁ hp₁ p₂ hp₂ _ ↦ ?_⟩
    · refine hprim.to_comp.ofOption.of_eq fun ⟨p, y⟩ ↦ ?_
      simp only [M]
      split_ifs <;> simp
    · simp only [M, Set.mem_ofPred_eq] at hp₁ hp₂
      split_ifs at hp₁ with h₁ <;> split_ifs at hp₂ with h₂
      · rw [h₁, h₂]
      · simp at hp₂
      · simp at hp₁
      · simp at hp₁
  obtain ⟨d, hd⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨d, fun n ↦ ?_⟩
  have hmem : natAsString (c.eval n) ∈ M [] (natAsString n) := by
    simp [M]
  simpa using hd [] (natAsString (c.eval n)) (natAsString n) hmem

/-- Fixed-code invariance bound: `prefixComplexityNat (c.eval n) ≤ prefixComplexityNat n + d`. -/
theorem primrecCode_prefixComplexityNat_le_add_const (c : Nat.Primrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, prefixComplexityNat (c.eval n) ≤ prefixComplexityNat n + d := by
  have hf : Computable (fun x : List Bool ↦ natAsString (c.eval x.length)) :=
    (primrec_natAsString.comp ((Nat.Primrec.Code.primrec_eval c).comp Primrec.list_length)).to_comp
  obtain ⟨d, hd⟩ := prefixComplexity_map_le hf
  refine ⟨d, fun n ↦ ?_⟩
  simpa [prefixComplexityNat_def] using hd (natAsString n)

/-- Fixed-code logarithmic wrapper bound:
`prefixComplexityNat (c.eval n) ≤ (logNatPrefixCode n).length + d`. -/
theorem primrecCode_prefixComplexityNat_le_logNatPrefixCode_const (c : Nat.Primrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, prefixComplexityNat (c.eval n) ≤ (logNatPrefixCode n).length + d := by
  obtain ⟨d, hd⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    (isPrefixFreeMachine_primrecCodePrefixWrapper c)
  refine ⟨d, fun n ↦ ?_⟩
  have hmem : natAsString (c.eval n) ∈
      primrecCodePrefixWrapper c (logNatPrefixCode n) [] := by simp
  simpa [prefixComplexityNat_def] using hd (logNatPrefixCode n) (natAsString (c.eval n)) hmem

/-- Fixed-code plain invariance bound:
`plainComplexityNat (c.eval n) ≤ plainComplexityNat n + d`. -/
theorem primrecCode_plainComplexityNat_le_add_const (c : Nat.Primrec.Code) :
    ∃ d : ℕ, ∀ n : ℕ, plainComplexityNat (c.eval n) ≤ plainComplexityNat n + d := by
  have hf : Computable (fun x : List Bool ↦ natAsString (c.eval x.length)) :=
    (primrec_natAsString.comp ((Nat.Primrec.Code.primrec_eval c).comp Primrec.list_length)).to_comp
  obtain ⟨d, hd⟩ := plainComplexity_map_le hf
  refine ⟨d, fun n ↦ ?_⟩
  simpa [plainComplexityNat_def] using hd (natAsString n)

/-- Uniform unconditional prefix-free Kolmogorov complexity bound across all
`c : Nat.Primrec.Code` and inputs `n : ℕ`. -/
theorem exists_uniform_prefixComplexityNat_primrecCode_le :
    ∃ C : ℕ, ∀ (c : Nat.Primrec.Code) (n : ℕ),
      prefixComplexityNat (c.eval n) ≤
        (codeTreeBits c).length + (logNatPrefixCode n).length + C := by
  obtain ⟨C, hC⟩ := prefixComplexity_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_primrecCodeTreeArgMachine
  refine ⟨C, fun c n ↦ ?_⟩
  have hmem : natAsString (c.eval n) ∈
      primrecCodeTreeArgMachine (codeTreeBits c ++ logNatPrefixCode n) [] := by simp
  have hle := hC (codeTreeBits c ++ logNatPrefixCode n) (natAsString (c.eval n)) hmem
  rw [List.length_append, prefixComplexityNat_def] at *
  exact hle

/-- Uniform conditional prefix-free Kolmogorov complexity bound across all
`c : Nat.Primrec.Code` and inputs `n : ℕ`. -/
theorem exists_uniform_prefixComplexityCond_primrecCode_le :
    ∃ C : ℕ, ∀ (c : Nat.Primrec.Code) (n : ℕ),
      prefixComplexityCond (natAsString (c.eval n)) (natAsString n) ≤
        (codeTreeBits c).length + C := by
  obtain ⟨C, hC⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine
    isPrefixFreeMachine_primrecCodeTreeCondMachine
  refine ⟨C, fun c n ↦ ?_⟩
  have hmem : natAsString (c.eval n) ∈
      primrecCodeTreeCondMachine (codeTreeBits c) (natAsString n) := by simp
  exact hC (codeTreeBits c) (natAsString (c.eval n)) (natAsString n) hmem

/-- Explicit logarithmic prefix-free description-length bound across all `c : Nat.Primrec.Code`
and `n : ℕ`. -/
theorem exists_uniform_prefixComplexityNat_primrecCode_log_le :
    ∃ C : ℕ, ∀ (c : Nat.Primrec.Code) (n : ℕ),
      prefixComplexityNat (c.eval n) ≤
        3 * codeTreeSize c + Nat.log2 n + 2 * Nat.log2 (Nat.log2 n + 1) + C := by
  obtain ⟨C₀, hC₀⟩ := exists_uniform_prefixComplexityNat_primrecCode_le
  refine ⟨C₀ + 4, fun c n ↦ ?_⟩
  have h1 := hC₀ c n
  have htree : (codeTreeBits c).length = 3 * codeTreeSize c := length_codeTreeBits c
  have hnat := length_logNatPrefixCode_le n
  omega

/-- Uniform plain Kolmogorov complexity bound across all `c : Nat.Primrec.Code` and `n : ℕ`. -/
theorem exists_uniform_plainComplexityNat_primrecCode_le :
    ∃ C : ℕ, ∀ (c : Nat.Primrec.Code) (n : ℕ),
      plainComplexityNat (c.eval n) ≤ 3 * codeTreeSize c + Nat.log2 n + C := by
  let M : List Bool → List Bool →. List Bool := fun w _ ↦
    (Part.ofOption (decodeCodeTreeStep w)).map fun cr ↦ natAsString (cr.1.eval (ofBits cr.2))
  have h1 : Partrec (fun wy : List Bool × List Bool ↦ Part.ofOption (decodeCodeTreeStep wy.1)) :=
    (primrec_decodeCodeTreeStep.comp Primrec.fst).to_comp.ofOption
  have h2 : Computable₂ (fun (_ : List Bool × List Bool) (cr : Nat.Primrec.Code × List Bool) ↦
      natAsString (cr.1.eval (ofBits cr.2))) :=
    Computable₂.mk <| primrec_natAsString.to_comp.comp
      (Nat.Primrec.Code.computable₂_eval.comp (Computable.fst.comp Computable.snd)
        (primrec_ofBits.to_comp.comp (Computable.snd.comp Computable.snd)))
  have hM : IsPlainMachine M :=
    isPlainMachine_iff.mpr ((Partrec.map h1 h2).of_eq fun p ↦ rfl)
  obtain ⟨C₀, hC₀⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨C₀ + 1, fun c n ↦ ?_⟩
  have hmem : natAsString (c.eval n) ∈ M (codeTreeBits c ++ n.bits) [] := by
    simp [M]
  have hle := hC₀ (codeTreeBits c ++ n.bits) (natAsString (c.eval n)) hmem
  rw [List.length_append, length_codeTreeBits] at hle
  rw [plainComplexityNat_def]
  have hbits := length_bits_le_log2_add_one n
  omega

end DescriptionLengthBounds

end PaperLib

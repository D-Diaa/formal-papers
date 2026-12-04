module

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Counting
public import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
public import CslibFrontier.Computability.Complexity.Reduction.CountingTuring

import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition

/-!
# Modular Counting Classes `#_M P`, Transitive Counting Reductions, and `FP^#P`

This module formalizes the modular function-counting complexity classes `#_M P`
(`PaperLib.Complexity.SharpModP`), proves general decoded oracle substitution and transitivity of
polynomial-time counting and functional Turing reductions on `Cslib.Complexity`, establishes
`#_M P`-completeness of modular `#SAT` and `#3SAT` for all moduli `M : ℕ`, and develops the
polynomial-time `#P`-oracle function class `FP^#P` (`PaperLib.Complexity.FPWithSharpPOracle`) with
batch functional Turing reduction combinators and completeness criteria.

## Main definitions

* `PaperLib.Complexity.SharpModP`: modular counting function class `#_M P` (`f x = g x % M` for
  some `g ∈ SharpP enc`).
* `PaperLib.Complexity.SharpModPHard`, `PaperLib.Complexity.SharpModPComplete`: hardness and
  completeness for `#_M P` under `Cslib.Complexity.CountingTuringReducible`.
* `PaperLib.Complexity.AnswersEncodedBits`, `PaperLib.Complexity.encodedBitGraph`,
  `PaperLib.Complexity.PolyTimeFuncTuringReducible`: length-and-bit oracle interface and
  polynomial-time functional Turing reductions between arbitrary encoded types.
* `PaperLib.Complexity.FPWithSharpPOracle`, `PaperLib.Complexity.FPWithSharpPHard`,
  `PaperLib.Complexity.FPWithSharpPComplete`: function class `FP^#P` and its hardness and
  completeness notions.

## Main results

* `PaperLib.Complexity.SharpModP_zero`, `PaperLib.Complexity.mem_SharpModP_one`,
  `PaperLib.Complexity.SharpModP.mod_dvd`: `#_0 P = #P`, `#_1 P = {0}`, and divisor projection
  `d ∣ M`.
* `PaperLib.Complexity.PolyTimeOracleProgram.trans_language`,
  `PaperLib.Complexity.countingTuringReducible_trans`,
  `PaperLib.Complexity.PolyTimeFuncTuringReducible.trans`: general decoded oracle substitution and
  transitivity of counting and functional Turing reductions.
* `PaperLib.Complexity.sharpSAT_mod_sharpModPComplete`,
  `PaperLib.Complexity.sharpThreeSAT_mod_sharpModPComplete`: `#_M SAT` and `#_M 3SAT` are
  `#_M P`-complete for every `M : ℕ`.
* `PaperLib.Complexity.PolyTimeFuncTuringReducible.of_batchQueries`,
  `PaperLib.Complexity.FPWithSharpPOracle.of_funcTuringReducible`,
  `PaperLib.Complexity.FPWithSharpPHard.of_sharpSAT_reducible`: batch functional Turing reduction
  builder, downward closure of `FP^#P`, and `FP^#P`-hardness from `#SAT`.

## References

* L. G. Valiant, *The complexity of computing the permanent*, Theoret. Comput. Sci. 8 (1979),
  189–201.
* C. H. Papadimitriou and S. K. Zachos, *Two remarks on the power of counting*, in Proc. 6th GI
  Conf. Theoretical Computer Science, LNCS 145 (1983), 269–276.
* J. Faben, *The complexity of counting solutions to generalunctive satisfiability problems modulo
  k*, CoRR abs/0809.1836 (2008).
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib Cslib.Complexity Probability Turing.MultiTapeTM

/-! ### 1. Decoded Oracle Substitution and Transitivity of Counting Turing Reductions -/

section OracleSubstitution

private def simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    WordQueryComp Unit (Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :=
  if (machine.pendingQuery cfg).isSome then
    (fun b ↦ machine.receiveBit (cfg, b)) <$> prog (machine.pendingRequest cfg)
  else
    pure (machine.localStep cfg)

private theorem interpret_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg) =
      if (machine.pendingQuery cfg).isSome then
        (fun b ↦ machine.receiveBit (cfg, b)) <$>
          OracleComp.interpret ProbOracleComp.query (prog (machine.pendingRequest cfg))
      else
        pure (machine.localStep cfg) := by
  unfold simStep
  split <;> simp [OracleComp.interpret_map]

private theorem isOraclePPTOn_simStep {k : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool}
    (hprog : IsOraclePPTOn encBits encBool
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (prog w))) :
    IsOraclePPTOn encFiniteConfig encFiniteConfig
      (fun cfg ↦ OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg)) := by
  simp only [interpret_simStep]
  exact IsOraclePPTOn.cond
    ((ComputableInPolyTime.of_finite Option.isSome).comp machine.pendingQuery_pt)
    ((hprog.preprocess machine.pendingRequest_pt).map_with
      (f := fun cfg b ↦ machine.receiveBit (cfg, b)) machine.receiveBit_pt)
    machine.localStep_pt.isOraclePPTOn

private theorem spaceBound_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    (prog : List Bool → WordQueryComp Unit Bool)
    {inputSize steps : ℕ}
    {cfg next : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit}
    (hcfg : Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize steps 1 cfg)
    (hnext : next ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (simStep machine prog cfg))) :
    Turing.MultiTapeMachine.FiniteConfig.SpaceBound inputSize (steps + 1) 1 next := by
  rw [interpret_simStep] at hnext
  split_ifs at hnext with hq
  · obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
    have hstep := machine.spaceBound_answerStep (fun _ ↦ b) hcfg
    rw [machine.answerStep_bit (fun _ ↦ b)] at hstep
    simpa [hq] using hstep
  · rw [OracleComp.eq_of_mem_supportWith_pure hnext]
    have hstep := machine.spaceBound_answerStep (fun _ ↦ false) hcfg
    rw [machine.answerStep_bit (fun _ ↦ false)] at hstep
    simpa [hq] using hstep

private theorem interpret_id_simStep {k : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM k Bool Control Unit)
    {prog : List Bool → WordQueryComp Unit Bool} {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ∀ w, OracleComp.interpret (m := Id) (languageOracle O) (prog w) = g w)
    (cfg : Turing.MultiTapeMachine.FiniteConfig k Bool Control Unit) :
    OracleComp.interpret (m := Id) (languageOracle O) (simStep machine prog cfg) =
      machine.answerStep (fun q ↦ [g q.2]) cfg := by
  rw [machine.answerStep_bit]
  unfold simStep
  split_ifs with hq
  · rw [OracleComp.interpret_map, hg]; rfl
  · rfl

/-- Uniform decoded oracle substitution: if `f : α → γ` (with total polynomial-time decoder
`D : Decoder output`) is computed by a polynomial-time oracle computation relative to a fixed
oracle language `B`, and membership in `B` is computed uniformly across every oracle language
satisfying `Admissible` by a `PolyTimeOracleProgram`, then `f` is computed uniformly across every
`Admissible` oracle language by a `PolyTimeOracleProgram`. -/
theorem PolyTimeOracleProgram.trans_language {α γ : Type}
    {encA : α ↪ List Bool} {output : γ ↪ List Bool} (D : Decoder output)
    {B : Set (List Bool)} {Admissible : Set (List Bool) → Prop} {f : α → γ}
    (hf : ComputableInPolyTimeWithOracle B f encA output)
    (hB : PolyTimeOracleProgram encBits encBool Admissible
      (fun d ↦ ∀ w, d w = @decide (w ∈ B) (Classical.propDecidable _))) :
    PolyTimeOracleProgram encA output Admissible (· = f) := by
  classical
  obtain ⟨progOut, hcertOut, hOut⟩ := hf
  obtain ⟨k, m, machine, c, d, hrun⟩ := hcertOut.exists_fin_run_pure_false
  obtain ⟨progB, hcertB, hspecB⟩ := hB
  obtain ⟨cf, hcf⟩ := length_encFiniteConfig_le (k := k) (State := Fin m) (Oracle := Unit)
  have hcount : ComputableInPolyTime (fun a ↦ c * ((encA a).length + 1) ^ d) encA encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (ComputableInPolyTime.encoding_length encA)).of_enc_eq fun a ↦ by simp
  have hinit : ComputableInPolyTime
      (fun a ↦ Turing.MultiTapeMachine.FiniteConfig.init (k := k) (Oracle := Unit)
        machine.initial (encA a)) encA encFiniteConfig := by
    refine (((ComputableInPolyTime.of_eq fun _ ↦ rfl :
        ComputableInPolyTime encA encA encBits).prod
      (ComputableInPolyTime.const (encOut :=
        encPair (encFinite (Option (Fin m)))
          (encPair encUnary (encPair (encPi (Index := Fin k) (encBiTape encBool)) encBits)))
        (some machine.initial, 1, fun _ ↦ Cslib.Turing.BiTape.nil, []))).prod
      (ComputableInPolyTime.const
        (encOut := encPi (Index := Unit) (encPair encBits (encBiTape encBool)))
        fun _ : Unit ↦ ([], Cslib.Turing.BiTape.nil))).of_enc_eq fun a ↦ ?_
    simp [Turing.MultiTapeMachine.FiniteConfig.init, Turing.FiniteCfg.init]
  have hbound : PolyBounded (fun a ↦ (encA a).length)
      (fun a ↦ cf * ((encA a).length + c * ((encA a).length + 1) ^ d + 1 + 1)) := by growth_poly
  have hit := (IsOraclePPTOn.iterate_spec hcount hinit
    (isOraclePPTOn_simStep machine hcertB)
    (fun a i cfg ↦ Turing.MultiTapeMachine.FiniteConfig.SpaceBound (encA a).length i 1 cfg)
    (fun _ ↦ Turing.MultiTapeMachine.FiniteConfig.spaceBound_init _ _ _)
    (fun _ _ _ _ hinv _ hnext ↦ spaceBound_simStep machine progB hinv hnext)
    hbound
    (fun _ _ _ _ hinv ↦ (hcf _ _ _ _ hinv).trans (Nat.mul_le_mul_left cf (by omega)))).1
  refine ⟨fun a ↦ (fun cfg ↦ D.decode cfg.tapes.output) <$>
    OracleComp.iterate (c * ((encA a).length + 1) ^ d) (simStep machine progB)
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a)), ?_,
    fun A hA ↦ funext fun a ↦ ?_⟩
  · simp only [OracleComp.interpret_map, OracleComp.interpret_iterate]
    exact hit.map (by fun_prop)
  · rw [OracleComp.interpret_map, OracleComp.interpret_id_iterate]
    simp only [interpret_id_simStep machine (hspecB A hA)]
    change D.decode (((machine.answerStep (languageOracle B))^[c * ((encA a).length + 1) ^ d]
      (Turing.MultiTapeMachine.FiniteConfig.init machine.initial (encA a))).tapes.output) = f a
    rw [← machine.interpret_run_pure_false, hrun a (languageOracle B), hOut a, D.decode_enc]

/-- Uniformly deciding `bitGraph encB g` from any oracle answering the bits of `h` whenever
`CountingTuringReducible encB encC g h` and `encB` has a polynomial-time decoder. -/
theorem bitGraph_polyTimeOracleProgram {β γ : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ} (hgh : CountingTuringReducible encB encC g h) :
    PolyTimeOracleProgram encBits encBool (AnswersBits encC h)
      (fun d ↦ ∀ w, d w = @decide (w ∈ bitGraph encB g) (Classical.propDecidable _)) := by
  classical
  let D' := D.pair Decoder.nat
  have hdec : ComputableInPolyTime D'.decode encBits (encPair encB encNat) :=
    D'.computableInPolyTime
  obtain ⟨progG, hcertG, hspecG⟩ := hgh
  let progPair : List Bool → WordQueryComp Unit ℕ := fun w ↦ progG (D'.decode w).1
  have hcertPair : IsOraclePPTOn encBits encNat
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (progPair w)) :=
    hcertG.preprocess ((ComputableInPolyTime.fst _ _).comp hdec)
  have hpost : ComputableInPolyTime
      (fun p : List Bool × ℕ ↦
        decide (encPair encB encNat (D'.decode p.1) = p.1) &&
          p.2.testBit (min p.2.size (D'.decode p.1).2))
      (encPair encBits encNat) encBool := by
    have hsize : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2.size)
        (encPair encBits encNat) encUnary := by
      have hbits := (ComputableInPolyTime.of_eq (encIn := encNat) (encOut := encBits)
        (f := Nat.bits) fun _ ↦ rfl).comp (ComputableInPolyTime.snd encBits encNat)
      simpa only [Function.comp_def, Nat.size_eq_bits_len] using
        ComputableInPolyTime.length_bits_comp hbits
    have hidx : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦ min p.2.size (D'.decode p.1).2)
        (encPair encBits encNat) encUnary :=
      ComputableInPolyTime.binary_min_unary' hsize
        ((ComputableInPolyTime.snd _ _).comp (hdec.comp (ComputableInPolyTime.fst _ _)))
    have hbit := ComputableInPolyTime.binary_testBit (ComputableInPolyTime.snd encBits encNat) hidx
    have hchk : ComputableInPolyTime
        (fun p : List Bool × ℕ ↦ decide (encPair encB encNat (D'.decode p.1) = p.1))
        (encPair encBits encNat) encBool := by
      have hre : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦ encPair encB encNat (D'.decode p.1))
          (encPair encBits encNat) encBits :=
        (hdec.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
      exact ComputableInPolyTime.decide_eq' hre (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (hchk.prod hbit)
  refine ⟨fun w ↦ (fun val ↦ decide (encPair encB encNat (D'.decode w) = w) &&
      val.testBit (min val.size (D'.decode w).2)) <$> progPair w, ?_, fun A hA w ↦ ?_⟩
  · simpa only [OracleComp.interpret_map] using hcertPair.map_with hpost
  · dsimp only
    rw [OracleComp.interpret_map]
    have hval : OracleComp.interpret (m := Id) (languageOracle A) (progPair w) =
        g (D'.decode w).1 := congrFun (hspecG A hA) (D'.decode w).1
    rw [hval]
    change (decide (encPair encB encNat (D'.decode w) = w) &&
        (g (D'.decode w).1).testBit (min (g (D'.decode w).1).size (D'.decode w).2)) =
      decide (w ∈ bitGraph encB g)
    have hmin (n i : ℕ) : n.testBit (min n.size i) = n.testBit i := by
      rcases le_total i n.size with hle | hle
      · rw [min_eq_right hle]
      · rw [min_eq_left hle, Nat.testBit_eq_false_of_lt (Nat.lt_size_self n),
          Nat.testBit_eq_false_of_lt ((Nat.lt_size_self n).trans_le
            (Nat.pow_le_pow_right two_pos hle))]
    rw [hmin]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, bitGraph, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hw, hb⟩ ↦ ⟨D'.decode w, hb, hw⟩,
      fun ⟨x, hb, hw⟩ ↦ by subst hw; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩

/-- **Transitivity of `CountingTuringReducible`**: if `f ≤_T^#P g`, `g ≤_T^#P h`, and `encB`
admits a total polynomial-time decoder, then `f ≤_T^#P h`. -/
theorem countingTuringReducible_trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    (D : Decoder encB) {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (hfg : CountingTuringReducible encA encB f g)
    (hgh : CountingTuringReducible encB encC g h) :
    CountingTuringReducible encA encC f h := by
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encB g)
  exact PolyTimeOracleProgram.trans_language Decoder.nat hf'
    (bitGraph_polyTimeOracleProgram D hgh)

end OracleSubstitution

/-! ### 2. Modular Counting Complexity Classes `#_M P` -/

section SharpModP

/-- The modular counting function class `#_M P` relative to encoding `enc`: functions `f : α → ℕ`
obtained by reducing a `#P` function modulo `M` (`f a = g a % M`). At `M = 0`, Lean's `n % 0 = n`
recovers `SharpP enc`; at `M = 2`, `#_2 P` is the function parity class `⊕P`. -/
@[expose]
def SharpModP {α : Type} (M : ℕ) (enc : α ↪ List Bool) : Set (α → ℕ) :=
  {f | ∃ g ∈ SharpP enc, ∀ a, f a = g a % M}

/-- Membership characterization for `PaperLib.Complexity.SharpModP`. -/
theorem mem_SharpModP_iff {α : Type} {M : ℕ} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP M enc ↔ ∃ g ∈ SharpP enc, ∀ a, f a = g a % M := Iff.rfl

/-- Extensional congruence for `PaperLib.Complexity.SharpModP`. -/
theorem SharpModP.of_eq {α : Type} {M : ℕ} {enc : α ↪ List Bool} {f₁ f₂ : α → ℕ}
    (h : f₁ ∈ SharpModP M enc) (heq : ∀ a, f₁ a = f₂ a) : f₂ ∈ SharpModP M enc :=
  let ⟨g, hg, hmod⟩ := h; ⟨g, hg, fun a ↦ (heq a).symm.trans (hmod a)⟩

/-- Reducing any `#P` function modulo `M` yields a function in `SharpModP M enc`. -/
theorem mod_mem_SharpModP {α : Type} {enc : α ↪ List Bool} {g : α → ℕ}
    (hg : g ∈ SharpP enc) (M : ℕ) : (fun a ↦ g a % M) ∈ SharpModP M enc :=
  ⟨g, hg, fun _ ↦ rfl⟩

/-- Any `#P` function strictly bounded by `M` lies in `SharpModP M enc`. -/
theorem SharpModP.of_mem_SharpP_lt {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : f ∈ SharpP enc) {M : ℕ} (hM : ∀ a, f a < M) : f ∈ SharpModP M enc :=
  ⟨f, hf, fun a ↦ (Nat.mod_eq_of_lt (hM a)).symm⟩

/-- Every function in `SharpModP M enc` with `0 < M` takes values strictly below `M`. -/
theorem SharpModP.lt_of_pos {α : Type} {M : ℕ} (hM : 0 < M) {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : f ∈ SharpModP M enc) (a : α) : f a < M := by
  rcases hf with ⟨g, _, hmod⟩; rw [hmod a]; exact Nat.mod_lt (g a) hM

/-- `#_0 P` coincides with `#P`. -/
@[simp]
theorem SharpModP_zero {α : Type} (enc : α ↪ List Bool) :
    SharpModP 0 enc = SharpP enc := by
  ext f
  refine ⟨fun ⟨g, hg, hmod⟩ ↦ ?_, fun hf ↦ ⟨f, hf, fun _ ↦ by simp⟩⟩
  have hfg : g = f := funext fun a ↦ by simpa using (hmod a).symm
  rwa [← hfg]

/-- `#_1 P` consists solely of the identically zero function. -/
theorem mem_SharpModP_one {α : Type} {enc : α ↪ List Bool} {f : α → ℕ} :
    f ∈ SharpModP 1 enc ↔ f = 0 := by
  refine ⟨fun ⟨_, _, hmod⟩ ↦ funext fun a ↦ by rw [hmod a, Nat.mod_one]; rfl, ?_⟩
  rintro rfl
  exact ⟨0, SharpP.zero_mem, fun _ ↦ by simp⟩

/-- Reduction modulo any divisor `d ∣ M` maps `SharpModP M enc` into `SharpModP d enc`. -/
theorem SharpModP.mod_dvd {α : Type} {M d : ℕ} (hd : d ∣ M) {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : f ∈ SharpModP M enc) : (fun a ↦ f a % d) ∈ SharpModP d enc := by
  rcases hf with ⟨g, hg, hmod⟩
  exact ⟨g, hg, fun a ↦ by dsimp only; rw [hmod a, Nat.mod_mod_of_dvd _ hd]⟩

/-- Precomposition with a polynomial-time function preserves `SharpModP M`. -/
theorem SharpModP.comp_mem {α β : Type} {M : ℕ} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : β → ℕ} {r : α → β} (hf : f ∈ SharpModP M encB)
    (hr : ComputableInPolyTime r encA encB) : (f ∘ r) ∈ SharpModP M encA := by
  rcases hf with ⟨g, hg, hmod⟩
  exact ⟨g ∘ r, SharpP.comp_mem hg hr, fun a ↦ hmod (r a)⟩

/-- A function `g : β → ℕ` is `#_M P`-hard under polynomial-time counting Turing reductions when
every function in `SharpModP M encA` counting-Turing reduces to `g`. -/
@[expose]
def SharpModPHard {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpModP M encA → CountingTuringReducible encA encB f g

/-- A function `g : β → ℕ` is `#_M P`-complete when `g ∈ SharpModP M encB` and `g` is
`#_M P`-hard. -/
@[expose]
def SharpModPComplete {β : Type} (M : ℕ) (encB : β ↪ List Bool) (g : β → ℕ) : Prop :=
  g ∈ SharpModP M encB ∧ SharpModPHard M encB g

/-- At `M = 0`, `SharpModPHard` coincides with `CountingTuringHard`. -/
@[simp]
theorem SharpModPHard_zero_iff {β : Type} {encB : β ↪ List Bool} {g : β → ℕ} :
    SharpModPHard 0 encB g ↔ CountingTuringHard encB g := by
  simp [SharpModPHard, CountingTuringHard]

/-- At `M = 0`, `SharpModPComplete` coincides with `CountingTuringComplete`. -/
@[simp]
theorem SharpModPComplete_zero_iff {β : Type} {encB : β ↪ List Bool} {g : β → ℕ} :
    SharpModPComplete 0 encB g ↔ CountingTuringComplete encB g := by
  simp [SharpModPComplete, CountingTuringComplete]

/-- Transfer `#_M P`-hardness across a counting Turing reduction when `encB` has a decoder. -/
theorem SharpModPHard.trans {β γ : Type} {M : ℕ}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (D : Decoder encB)
    {g : β → ℕ} {h : γ → ℕ}
    (hg : SharpModPHard M encB g) (hgh : CountingTuringReducible encB encC g h) :
    SharpModPHard M encC h := fun _ encA f hf ↦
  countingTuringReducible_trans D (hg encA f hf) hgh

private lemma sharpSAT_size_le (φ : Cslib.Logic.PL.CNF ℕ) :
    (SharpSAT φ).size ≤ φ.vars.length + 1 := by
  have hle : SharpSAT φ ≤ 2 ^ φ.vars.length :=
    (Cslib.Logic.PL.CNF.modelCount_le_two_pow_numVars φ).trans
      (Nat.pow_le_pow_right (by decide) (List.toFinset_card_le φ.vars))
  exact (Nat.size_le_size hle).trans (by rw [Nat.size_pow])

/-- Single-query helper for `CountingTuringReducible`: if `r : α → β` is computable in polynomial
time, `(g (r a)).size ≤ bound a` for a polynomial-time unary `bound`, and `post (a, g (r a)) = f a`
is computable in polynomial time, then `CountingTuringReducible encA encB f g`. -/
theorem countingTuringReducible_of_singleQuery {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (r : α → β) (bound : α → ℕ) (post : α × ℕ → ℕ)
    (hr : ComputableInPolyTime r encA encB)
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hpost : ComputableInPolyTime post (encPair encA encNat) encNat)
    (hsize : ∀ a, (g (r a)).size ≤ bound a)
    (hspec : ∀ a, post (a, g (r a)) = f a) :
    CountingTuringReducible encA encB f g := by
  refine PolyTimeOracleProgram.of_batchNatBits
    (fun a ↦ [r a]) bound (fun p ↦ post (p.1, p.2.headD 0))
    (by fun_prop) hbound ?_
    (fun a b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact hsize a)
    (fun a ↦ by simpa using hspec a)
  exact hpost.comp ((ComputableInPolyTime.fst _ _).prod
    ((ComputableInPolyTime.headD 0).comp (ComputableInPolyTime.snd _ _)))

/-- For every modulus `M : ℕ`, `#_M SAT` (`fun φ ↦ SharpSAT φ % M`) is `#_M P`-complete. -/
theorem sharpSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encCNF (fun φ ↦ SharpSAT φ % M) := by
  refine ⟨mod_mem_SharpModP SharpSAT.mem_SharpP M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := CookLevin.SharpSAT_sharpPHard encA h hh
  have hbound : ComputableInPolyTime (fun a ↦ (r a).vars.length + 1) encA encUnary := by
    have hv := SAT.computableInPolyTime_vars.comp hr
    have hl := (ComputableInPolyTime.length encNat).comp hv
    fun_prop
  refine countingTuringReducible_of_singleQuery r (fun a ↦ (r a).vars.length + 1)
    (fun p ↦ p.2) hr hbound (ComputableInPolyTime.snd _ _)
    (fun a ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (sharpSAT_size_le (r a)))
    (fun a ↦ by dsimp only; rw [← hpar a, ← hmod a])

/-- For every modulus `M : ℕ`, `#_M 3SAT` (`fun φ ↦ SharpThreeSAT φ % M`) is `#_M P`-complete. -/
theorem sharpThreeSAT_mod_sharpModPComplete (M : ℕ) :
    SharpModPComplete M encCNF (fun φ ↦ SharpThreeSAT φ % M) := by
  refine ⟨mod_mem_SharpModP SharpThreeSAT_sharpPComplete.1 M, fun α encA f ⟨h, hh, hmod⟩ ↦ ?_⟩
  obtain ⟨r, hr, hpar⟩ := SharpThreeSAT_sharpPComplete.2 encA h hh
  have hbound : ComputableInPolyTime (fun a ↦ (r a).vars.length + 1) encA encUnary := by
    have hv := SAT.computableInPolyTime_vars.comp hr
    have hl := (ComputableInPolyTime.length encNat).comp hv
    fun_prop
  have hsize3 : ∀ φ, (SharpThreeSAT φ).size ≤ φ.vars.length + 1 := fun φ ↦ by
    unfold SharpThreeSAT
    split_ifs
    · exact sharpSAT_size_le φ
    · simp
  refine countingTuringReducible_of_singleQuery r (fun a ↦ (r a).vars.length + 1)
    (fun p ↦ p.2) hr hbound (ComputableInPolyTime.snd _ _)
    (fun a ↦ (Nat.size_le_size (Nat.mod_le _ _)).trans (hsize3 (r a)))
    (fun a ↦ by dsimp only; rw [← hpar a, ← hmod a])

end SharpModP

/-! ### 3. Functional Turing Reductions and the Oracle Function Class `FP^#P` -/

section FPWithSharpP

/-- An oracle language `A` **answers the encoded bits and length** of `g : β → δ` (under encodings
`encB` and `encδ`) when on `(b, (false, i))` it reports `i < (encδ (g b)).length` and on
`(b, (true, i))` it reports `(encδ (g b)).getD i false`. -/
def AnswersEncodedBits {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) (A : Set (List Bool)) : Prop :=
  ∀ (b : β) (isBit : Bool) (i : ℕ),
    encPair encB (encPair encBool encNat) (b, (isBit, i)) ∈ A ↔
      (if isBit then (encδ (g b)).getD i false else decide (i < (encδ (g b)).length)) = true

/-- Canonical encoded bit-and-length graph of `g : β → δ`. -/
def encodedBitGraph {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Set (List Bool) :=
  encPair encB (encPair encBool encNat) ''
    {q | (if q.2.1 then (encδ (g q.1)).getD q.2.2 false
          else decide (q.2.2 < (encδ (g q.1)).length)) = true}

/-- `encodedBitGraph` satisfies `AnswersEncodedBits`. -/
theorem answersEncodedBits_encodedBitGraph {β δ : Type}
    (encB : β ↪ List Bool) (encδ : δ ↪ List Bool) (g : β → δ) :
    AnswersEncodedBits encB encδ g (encodedBitGraph encB encδ g) := fun _ _ _ ↦
  (encPair encB (encPair encBool encNat)).injective.mem_set_image

/-- Polynomial-time functional Turing reduction from `f : α → γ` to `g : β → δ`. -/
@[expose]
def PolyTimeFuncTuringReducible {α γ β δ : Type}
    (encA : α ↪ List Bool) (encγ : γ ↪ List Bool)
    (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (f : α → γ) (g : β → δ) : Prop :=
  PolyTimeOracleProgram encA encγ (AnswersEncodedBits encB encδ g) (· = f)

private def encodedWordQueries {β : Type} (encB : β ↪ List Bool) (b : β) (K : ℕ) :
    List (List Bool) :=
  ((List.range K).map fun i ↦ encPair encB (encPair encBool encNat) (b, (false, i))) ++
  ((List.range K).map fun i ↦ encPair encB (encPair encBool encNat) (b, (true, i)))

private def batchEncodedQueries {β : Type} (encB : β ↪ List Bool) (qs : List β) (K : ℕ) :
    List (List Bool) :=
  qs.flatMap fun b ↦ encodedWordQueries encB b K

private def reconstructWord (K : ℕ) (chunk : List Bool) : List Bool :=
  let lenFlags := chunk.take K
  let bitVals := (chunk.drop K).take K
  bitVals.take (lenFlags.count true)

private def decodeEncodedBatch {δ : Type} {encδ : δ ↪ List Bool} (Dδ : Decoder encδ)
    (count K : ℕ) (bits : List Bool) : List δ :=
  (List.range count).map fun j ↦
    Dδ.decode (reconstructWord K ((bits.drop (j * (2 * K))).take (2 * K)))

private lemma reconstructWord_spec (w : List Bool) (K : ℕ) (hK : w.length ≤ K) :
    reconstructWord K
      (((List.range K).map fun i ↦ decide (i < w.length)) ++
       ((List.range K).map fun i ↦ w.getD i false)) = w := by
  unfold reconstructWord
  dsimp only
  have hlen1 : ((List.range K).map fun i ↦ decide (i < w.length)).length = K := by simp
  have hlen2 : ((List.range K).map fun i ↦ w.getD i false).length = K := by simp
  rw [List.take_left' hlen1, List.drop_left' hlen1, List.take_of_length_le hlen2.le]
  have hcnt : ((List.range K).map fun i ↦ decide (i < w.length)).count true = w.length := by
    rw [List.count_eq_length_filter, List.filter_map]
    have hfilt : (List.range K).filter ((· == true) ∘ fun i ↦ decide (i < w.length)) =
        List.range w.length := by
      have hsplit : List.range K = List.range w.length ++
          (List.range (K - w.length)).map (w.length + ·) := by
        simpa [Nat.add_sub_of_le hK] using (@List.range_add w.length (K - w.length))
      rw [hsplit, List.filter_append, List.filter_eq_self.mpr (fun i hi ↦ by
          have := List.mem_range.mp hi; simp [this]),
        List.filter_eq_nil_iff.mpr (fun i hi ↦ by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi; simp), List.append_nil]
    rw [hfilt, List.length_map, List.length_range]
  rw [hcnt, ← List.map_take, List.take_range, min_eq_left hK]
  exact List.ext_getElem (by simp) fun i _ hi2 ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi2)]

private lemma computableInPolyTime_encodedWordQueries {β : Type} (encB : β ↪ List Bool) :
    ComputableInPolyTime (fun p : ℕ × β ↦ encodedWordQueries encB p.2 p.1)
      (encPair encUnary encB) (encList encBits) := by
  unfold encodedWordQueries
  have hf : ComputableInPolyTime
      (fun p : ℕ × β ↦ (List.range p.1).map fun i ↦
        encPair encB (encPair encBool encNat) (p.2, (false, i)))
      (encPair encUnary encB) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) <|
      ComputableInPolyTime.encoding_comp <|
        ((ComputableInPolyTime.snd encUnary encB).comp (ComputableInPolyTime.fst _ _)).prod <|
          (ComputableInPolyTime.const false).prod
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  have ht : ComputableInPolyTime
      (fun p : ℕ × β ↦ (List.range p.1).map fun i ↦
        encPair encB (encPair encBool encNat) (p.2, (true, i)))
      (encPair encUnary encB) (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by fun_prop) <|
      ComputableInPolyTime.encoding_comp <|
        ((ComputableInPolyTime.snd encUnary encB).comp (ComputableInPolyTime.fst _ _)).prod <|
          (ComputableInPolyTime.const true).prod
            (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.listAppend encBits).comp (hf.prod ht)

private lemma computableInPolyTime_reconstructWord :
    ComputableInPolyTime (fun p : ℕ × List Bool ↦ reconstructWord p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold reconstructWord
  have hlenFlags : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.2.take p.1)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _)
  have hbitVals : ComputableInPolyTime (fun p : ℕ × List Bool ↦ (p.2.drop p.1).take p.1)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.fst _ _)
  have hcnt : ComputableInPolyTime (fun p : ℕ × List Bool ↦ (p.2.take p.1).count true)
      (encPair encUnary encBits) encUnary := by
    have hfilt : ComputableInPolyTime
        (fun w : List Bool ↦ (w.filter (· == true)).length) encBits encUnary := by
      have hl : ComputableInPolyTime (fun w : List Bool ↦ w) encBits (encList encBool) := by
        fun_prop
      fun_prop
    simpa only [Function.comp_def, List.count_eq_length_filter] using hfilt.comp hlenFlags
  exact ComputableInPolyTime.bitsTakeWithInput hbitVals hcnt

private lemma drop_take_flatMap_two {γ : Type} (l : List γ) (f : γ → List Bool) (M : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = M) {j : ℕ} (hj : j < l.length) :
    ((l.flatMap f).drop (j * M)).take M = f l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simpa using List.take_left' (hlen a (List.mem_cons_self ..))
    | succ j =>
      rw [List.flatMap_cons, show (j + 1) * M = M + j * M by ring, ← List.drop_drop,
        List.drop_left' (hlen a (List.mem_cons_self ..)), List.getElem_cons_succ]
      exact ih (fun x hx ↦ hlen x (List.mem_cons_of_mem _ hx)) (Nat.lt_of_succ_lt_succ hj)

/-- **Batch constructor for `PolyTimeFuncTuringReducible`**: if `queries : α → List β`, unary
encoded-length bound `bound : α → ℕ`, and post-processor `combine : α × List δ → γ` are computable
in polynomial time, `Dδ : Decoder encδ`, and `(encδ (g b)).length ≤ bound a` for every
`b ∈ queries a`, then `combine (a, (queries a).map g) = f a` witnesses
`PolyTimeFuncTuringReducible encA encγ encB encδ f g`. -/
theorem PolyTimeFuncTuringReducible.of_batchQueries {α γ β δ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    (Dδ : Decoder encδ) {f : α → γ} {g : β → δ}
    (queries : α → List β) (bound : α → ℕ) (combine : α × List δ → γ)
    (hqueries : ComputableInPolyTime queries encA (encList encB))
    (hbound : ComputableInPolyTime bound encA encUnary)
    (hcombine : ComputableInPolyTime combine (encPair encA (encList encδ)) encγ)
    (hsize : ∀ a, ∀ b ∈ queries a, (encδ (g b)).length ≤ bound a)
    (hspec : ∀ a, combine (a, (queries a).map g) = f a) :
    PolyTimeFuncTuringReducible encA encγ encB encδ f g := by
  classical
  have hbatchQ : ComputableInPolyTime (fun p : List β × ℕ ↦ batchEncodedQueries encB p.1 p.2)
      (encPair (encList encB) encUnary) (encList encBits) :=
    ComputableInPolyTime.flatMapWith (computableInPolyTime_encodedWordQueries encB)
      (ComputableInPolyTime.snd (encList encB) encUnary)
      (ComputableInPolyTime.fst (encList encB) encUnary)
  have hdecBatch : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool ↦ decodeEncodedBatch Dδ p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encδ) := by
    unfold decodeEncodedBatch
    have hk : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have h2k : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦ 2 * q.1.1.2)
        (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encUnary := by
      have hadd := ComputableInPolyTime.unary_add.comp (hk.prod hk)
      simpa only [Function.comp_def, two_mul] using hadd
    have hchunk : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List Bool) × ℕ ↦
          (q.1.2.drop (q.2 * (2 * q.1.1.2))).take (2 * q.1.1.2))
        (encPair (encPair (encPair encUnary encUnary) encBits) encUnary) encBits :=
      ComputableInPolyTime.bitsTakeWithInput
        (ComputableInPolyTime.bitsDropWithInput
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.snd _ _).prod h2k))) h2k
    exact ComputableInPolyTime.mapWithInput (by fun_prop) <|
      Dδ.computableInPolyTime.comp (computableInPolyTime_reconstructWord.comp (hk.prod hchunk))
  refine ⟨fun a ↦ (fun bits ↦ combine (a,
    decodeEncodedBatch Dδ (queries a).length (bound a) bits)) <$>
      queryWords (batchEncodedQueries encB (queries a) (bound a)), ?_, fun A hA ↦ funext fun a ↦ ?_⟩
  · simp only [OracleComp.interpret_map]
    have hlen := (ComputableInPolyTime.length encB).comp hqueries
    exact (isOraclePPTOn_queryWords.preprocess
      (hbatchQ.comp (hqueries.prod hbound))).map_with <|
      hcombine.comp <| (ComputableInPolyTime.fst _ _).prod <|
        hdecBatch.comp <|
          (((hlen.comp (ComputableInPolyTime.fst _ _)).prod
            (hbound.comp (ComputableInPolyTime.fst _ _)))).prod (ComputableInPolyTime.snd _ _)
  · simp only [OracleComp.interpret_map, interpret_queryWords]
    let perWord (b : β) : List Bool :=
      ((List.range (bound a)).map fun i ↦ decide (i < (encδ (g b)).length)) ++
      ((List.range (bound a)).map fun i ↦ (encδ (g b)).getD i false)
    have hmap : (batchEncodedQueries encB (queries a) (bound a)).map (fun w ↦ decide (w ∈ A)) =
        (queries a).flatMap perWord := by
      rw [batchEncodedQueries, List.map_flatMap]
      refine congrArg List.flatten (List.map_congr_left fun b _ ↦ ?_)
      simp only [encodedWordQueries, List.map_append, List.map_map, perWord]
      congr 1
      · refine List.map_congr_left fun i _ ↦ Bool.eq_iff_iff.mpr ?_
        rw [Function.comp_apply, decide_eq_true_iff, hA b false i]; simp
      · refine List.map_congr_left fun i _ ↦ Bool.eq_iff_iff.mpr ?_
        rw [Function.comp_apply, decide_eq_true_iff, hA b true i]; simp
    change combine (a, decodeEncodedBatch Dδ (queries a).length (bound a) _) = f a
    rw [hmap]
    have hdec_eq : decodeEncodedBatch Dδ (queries a).length (bound a)
        ((queries a).flatMap perWord) = (queries a).map g := by
      refine List.ext_getElem (by simp [decodeEncodedBatch]) fun j _ hj2 ↦ ?_
      have hj' : j < (queries a).length := by simpa using hj2
      simp only [decodeEncodedBatch, List.getElem_map, List.getElem_range]
      rw [drop_take_flatMap_two (queries a) perWord (2 * bound a)
        (fun b _ ↦ by simp [perWord, two_mul]) hj']
      dsimp only [perWord]
      rw [reconstructWord_spec _ _ (hsize a _ (List.getElem_mem hj')), Dδ.decode_enc]
    rw [hdec_eq, hspec a]

private theorem encodedBitGraph_polyTimeOracleProgram {β δ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool} (DB : Decoder encB)
    {Admissible : Set (List Bool) → Prop} {g : β → δ}
    (hg : PolyTimeOracleProgram encB encδ Admissible (· = g)) :
    PolyTimeOracleProgram encBits encBool Admissible
      (fun d ↦ ∀ w,
        d w = @decide (w ∈ encodedBitGraph encB encδ g) (Classical.propDecidable _)) := by
  classical
  let D' := DB.pair (Decoder.bool.pair Decoder.nat)
  have hdec : ComputableInPolyTime D'.decode encBits
      (encPair encB (encPair encBool encNat)) := D'.computableInPolyTime
  obtain ⟨progG, hcertG, hspecG⟩ := hg
  let progVal : List Bool → WordQueryComp Unit δ := fun w ↦ progG (D'.decode w).1
  have hcertVal : IsOraclePPTOn encBits encδ
      (fun w ↦ OracleComp.interpret ProbOracleComp.query (progVal w)) :=
    hcertG.preprocess ((ComputableInPolyTime.fst _ _).comp hdec)
  have hpost : ComputableInPolyTime
      (fun p : List Bool × δ ↦
        decide (encPair encB (encPair encBool encNat) (D'.decode p.1) = p.1) &&
          (if (D'.decode p.1).2.1 then
            (encδ p.2).getD (min (encδ p.2).length (D'.decode p.1).2.2) false
          else decide ((D'.decode p.1).2.2 < (encδ p.2).length)))
      (encPair encBits encδ) encBool := by
    have hwords : ComputableInPolyTime (fun p : List Bool × δ ↦ encδ p.2)
        (encPair encBits encδ) encBits :=
      (ComputableInPolyTime.snd encBits encδ).of_enc_eq fun _ ↦ rfl
    have hlen : ComputableInPolyTime (fun p : List Bool × δ ↦ (encδ p.2).length)
        (encPair encBits encδ) encUnary :=
      ComputableInPolyTime.length_bits_comp hwords
    have hlenBin : ComputableInPolyTime (fun p : List Bool × δ ↦ (encδ p.2).length)
        (encPair encBits encδ) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hlen
    have hd2 : ComputableInPolyTime (fun p : List Bool × δ ↦ (D'.decode p.1).2)
        (encPair encBits encδ) (encPair encBool encNat) :=
      (ComputableInPolyTime.snd _ _).comp (hdec.comp (ComputableInPolyTime.fst _ _))
    have hisBit : ComputableInPolyTime (fun p : List Bool × δ ↦ (D'.decode p.1).2.1)
        (encPair encBits encδ) encBool := (ComputableInPolyTime.fst _ _).comp hd2
    have hidxBin : ComputableInPolyTime (fun p : List Bool × δ ↦ (D'.decode p.1).2.2)
        (encPair encBits encδ) encNat := (ComputableInPolyTime.snd _ _).comp hd2
    have hidxMin : ComputableInPolyTime
        (fun p : List Bool × δ ↦ min (encδ p.2).length (D'.decode p.1).2.2)
        (encPair encBits encδ) encUnary :=
      ComputableInPolyTime.binary_min_unary' hlen hidxBin
    have hgetBit : ComputableInPolyTime
        (fun p : List Bool × δ ↦
          (encδ p.2).getD (min (encδ p.2).length (D'.decode p.1).2.2) false)
        (encPair encBits encδ) encBool :=
      ComputableInPolyTime.bitsGetDWithInput hwords hidxMin false
    have hltChk : ComputableInPolyTime
        (fun p : List Bool × δ ↦ decide ((D'.decode p.1).2.2 < (encδ p.2).length))
        (encPair encBits encδ) encBool :=
      ComputableInPolyTime.binary_lt' hidxBin hlenBin
    have hcond : ComputableInPolyTime
        (fun p : List Bool × δ ↦
          if (D'.decode p.1).2.1 then
            (encδ p.2).getD (min (encδ p.2).length (D'.decode p.1).2.2) false
          else decide ((D'.decode p.1).2.2 < (encδ p.2).length))
        (encPair encBits encδ) encBool :=
      ComputableInPolyTime.ite hisBit hgetBit hltChk
    have hre : ComputableInPolyTime
        (fun p : List Bool × δ ↦ encPair encB (encPair encBool encNat) (D'.decode p.1))
        (encPair encBits encδ) encBits :=
      (hdec.comp (ComputableInPolyTime.fst _ _)).of_enc_eq fun _ ↦ rfl
    have hchk := ComputableInPolyTime.decide_eq' hre (ComputableInPolyTime.fst _ _)
    exact (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      (hchk.prod hcond)
  refine ⟨fun w ↦ (fun val ↦
      decide (encPair encB (encPair encBool encNat) (D'.decode w) = w) &&
        (if (D'.decode w).2.1 then
          (encδ val).getD (min (encδ val).length (D'.decode w).2.2) false
        else decide ((D'.decode w).2.2 < (encδ val).length))) <$> progVal w, ?_,
    fun A hA w ↦ ?_⟩
  · simpa only [OracleComp.interpret_map] using hcertVal.map_with hpost
  · dsimp only
    rw [OracleComp.interpret_map]
    have hval : OracleComp.interpret (m := Id) (languageOracle A) (progVal w) =
        g (D'.decode w).1 := congrFun (hspecG A hA) (D'.decode w).1
    rw [hval]
    change (decide (encPair encB (encPair encBool encNat) (D'.decode w) = w) &&
        (if (D'.decode w).2.1 then
          (encδ (g (D'.decode w).1)).getD
            (min (encδ (g (D'.decode w).1)).length (D'.decode w).2.2) false
        else decide ((D'.decode w).2.2 < (encδ (g (D'.decode w).1)).length))) =
      decide (w ∈ encodedBitGraph encB encδ g)
    have hmin_getD (u : List Bool) (i : ℕ) : u.getD (min u.length i) false = u.getD i false := by
      rcases le_total i u.length with hle | hle
      · rw [min_eq_right hle]
      · rw [min_eq_left hle, List.getD_eq_default u false le_rfl, List.getD_eq_default u false hle]
    rw [hmin_getD]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, encodedBitGraph, Set.mem_image,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hw, hb⟩ ↦ ⟨D'.decode w, hb, hw⟩,
      fun ⟨x, hb, hw⟩ ↦ by subst hw; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩

/-- **Transitivity of `PolyTimeFuncTuringReducible`**: if `f` functionally Turing reduces to `g`
and `g` functionally Turing reduces to `h`, with decoders for `encγ` and `encB`, then `f`
functionally Turing reduces to `h`. -/
theorem PolyTimeFuncTuringReducible.trans {α γ β δ ε ζ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    {encE : ε ↪ List Bool} {encζ : ζ ↪ List Bool}
    (Dγ : Decoder encγ) (DB : Decoder encB)
    {f : α → γ} {g : β → δ} {h : ε → ζ}
    (hfg : PolyTimeFuncTuringReducible encA encγ encB encδ f g)
    (hgh : PolyTimeFuncTuringReducible encB encδ encE encζ g h) :
    PolyTimeFuncTuringReducible encA encγ encE encζ f h := by
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersEncodedBits_encodedBitGraph encB encδ g)
  exact PolyTimeOracleProgram.trans_language Dγ hf'
    (encodedBitGraph_polyTimeOracleProgram DB hgh)

/-- The function complexity class `FP^#P` (`FPWithSharpPOracle encIn encOut`): functions
`h : α → γ` computable by a polynomial-time deterministic oracle program querying the bits of some
`#P` function `f ∈ SharpP encβ`. -/
@[expose]
def FPWithSharpPOracle {α γ : Type} (encIn : α ↪ List Bool) (encOut : γ ↪ List Bool) :
    Set (α → γ) :=
  {h | ∃ (β : Type) (encβ : β ↪ List Bool) (f : β → ℕ), f ∈ SharpP encβ ∧
    PolyTimeOracleProgram encIn encOut (AnswersBits encβ f) (· = h)}

/-- Every plain polynomial-time function (`FP`) lies in `FP^#P`. -/
theorem mem_FPWithSharpPOracle_of_polyTime {α γ : Type}
    {encIn : α ↪ List Bool} {encOut : γ ↪ List Bool} {f : α → γ}
    (hf : ComputableInPolyTime f encIn encOut) : f ∈ FPWithSharpPOracle encIn encOut :=
  ⟨α, encIn, 0, SharpP.zero_mem, .of_polyTime hf fun _ _ ↦ rfl⟩

/-- Every `#P` function lies in `FP^#P` (`#P ⊆ FP^#P`). -/
theorem SharpP_subset_FPWithSharpPOracle {α : Type} (enc : α ↪ List Bool) :
    SharpP enc ⊆ FPWithSharpPOracle enc encNat := by
  intro f hf
  obtain ⟨r, hr, hpar⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
  have hbound : ComputableInPolyTime (fun a ↦ (r a).vars.length + 1) enc encUnary := by
    have hv := SAT.computableInPolyTime_vars.comp hr
    have hl := (ComputableInPolyTime.length encNat).comp hv
    fun_prop
  refine ⟨Cslib.Logic.PL.CNF ℕ, encCNF, SharpSAT, SharpSAT.mem_SharpP, ?_⟩
  exact countingTuringReducible_of_singleQuery r (fun a ↦ (r a).vars.length + 1)
    (fun p ↦ p.2) hr hbound (ComputableInPolyTime.snd _ _)
    (fun a ↦ sharpSAT_size_le (r a)) (fun a ↦ (hpar a).symm)

/-- Downward closure of `FP^#P` under `PolyTimeFuncTuringReducible`. -/
theorem FPWithSharpPOracle.of_funcTuringReducible {α γ β δ : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    (Dγ : Decoder encγ) (DB : Decoder encB)
    {f : α → γ} {g : β → δ}
    (hfg : PolyTimeFuncTuringReducible encA encγ encB encδ f g)
    (hg : g ∈ FPWithSharpPOracle encB encδ) :
    f ∈ FPWithSharpPOracle encA encγ := by
  obtain ⟨ε, encε, h, hh, hprog⟩ := hg
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersEncodedBits_encodedBitGraph encB encδ g)
  exact ⟨ε, encε, h, hh,
    PolyTimeOracleProgram.trans_language Dγ hf'
      (encodedBitGraph_polyTimeOracleProgram DB hprog)⟩

private lemma getD_encNat_eq_testBit (n i : ℕ) : (encNat n).getD i false = n.testBit i := by
  change n.bits.getD i false = n.testBit i
  rw [List.getD_eq_getElem?_getD]
  induction n using Nat.binaryRec' generalizing i with
  | zero => simp
  | bit b m hm ih =>
    rw [Nat.bits_append_bit m b hm]
    cases i with
    | zero => simp
    | succ j => rw [List.getElem?_cons_succ, ih j, Nat.testBit_bit_succ]

/-- Any `PolyTimeOracleProgram` querying `AnswersBits encB g` (with decoders `Dγ` and `DB`) lifts to
a `PolyTimeFuncTuringReducible` querying `AnswersEncodedBits encB encNat g`. -/
theorem PolyTimeFuncTuringReducible.of_answersBits {α γ β : Type}
    {encA : α ↪ List Bool} {encγ : γ ↪ List Bool} {encB : β ↪ List Bool}
    (Dγ : Decoder encγ) (DB : Decoder encB) {f : α → γ} {g : β → ℕ}
    (hfg : PolyTimeOracleProgram encA encγ (AnswersBits encB g) (· = f)) :
    PolyTimeFuncTuringReducible encA encγ encB encNat f g := by
  classical
  obtain ⟨f', hf', rfl⟩ :=
    hfg.exists_computableInPolyTimeWithOracle (answersBits_bitGraph encB g)
  let D' := DB.pair Decoder.nat
  have hdec : ComputableInPolyTime D'.decode encBits (encPair encB encNat) :=
    D'.computableInPolyTime
  have hreq : ComputableInPolyTime
      (fun w ↦ encPair encB (encPair encBool encNat)
        ((D'.decode w).1, (true, (D'.decode w).2)))
      encBits encBits :=
    ComputableInPolyTime.encoding_comp <|
      ((ComputableInPolyTime.fst _ _).comp hdec).prod <|
        (ComputableInPolyTime.const true).prod ((ComputableInPolyTime.snd _ _).comp hdec)
  have hre : ComputableInPolyTime (fun w ↦ encPair encB encNat (D'.decode w)) encBits encBits :=
    hdec.of_enc_eq fun _ ↦ rfl
  have hchk := ComputableInPolyTime.decide_eq' hre ComputableInPolyTime.id'
  have hreqList : ComputableInPolyTime
      (fun w ↦ [encPair encB (encPair encBool encNat)
        ((D'.decode w).1, (true, (D'.decode w).2))])
      encBits (encList encBits) :=
    (ComputableInPolyTime.cons encBits).comp (hreq.prod (ComputableInPolyTime.const []))
  have hpost : ComputableInPolyTime
      (fun p : List Bool × List Bool ↦
        decide (encPair encB encNat (D'.decode p.1) = p.1) && p.2.headD false)
      (encPair encBits encBits) encBool := by
    have hb : ComputableInPolyTime (fun p : List Bool × List Bool ↦ p.2.headD false)
        (encPair encBits encBits) encBool :=
      Decoder.bool.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
    exact (ComputableInPolyTime.of_finite (fun q : Bool × Bool ↦ q.1 && q.2)).comp
      ((hchk.comp (ComputableInPolyTime.fst _ _)).prod hb)
  have hB : PolyTimeOracleProgram encBits encBool (AnswersEncodedBits encB encNat g)
      (fun d ↦ ∀ w, d w = @decide (w ∈ bitGraph encB g) (Classical.propDecidable _)) := by
    refine ⟨fun w ↦ (fun bs ↦ decide (encPair encB encNat (D'.decode w) = w) && bs.headD false) <$>
        queryWords [encPair encB (encPair encBool encNat)
          ((D'.decode w).1, (true, (D'.decode w).2))], ?_, fun A hA w ↦ ?_⟩
    · simpa only [OracleComp.interpret_map] using
        (isOraclePPTOn_queryWords.preprocess hreqList).map_with hpost
    · dsimp only
      rw [OracleComp.interpret_map, interpret_queryWords]
      change (decide (encPair encB encNat (D'.decode w) = w) &&
          (List.map (fun word ↦ decide (word ∈ A))
            [encPair encB (encPair encBool encNat)
              ((D'.decode w).1, (true, (D'.decode w).2))]).headD false) =
        @decide (w ∈ bitGraph encB g) (Classical.propDecidable _)
      simp only [List.map_cons, List.map_nil, List.headD_cons]
      have hbit : decide (encPair encB (encPair encBool encNat)
            ((D'.decode w).1, (true, (D'.decode w).2)) ∈ A) =
          (g (D'.decode w).1).testBit (D'.decode w).2 := by
        refine Bool.eq_iff_iff.mpr ?_
        rw [decide_eq_true_iff, hA _ true _, ite_eq_left rfl, getD_encNat_eq_testBit]
      rw [hbit]
      refine Bool.eq_iff_iff.mpr ?_
      rw [Bool.and_eq_true, decide_eq_true_iff,
        @decide_eq_true_iff (w ∈ bitGraph encB g) (Classical.propDecidable _)]
      simp only [bitGraph, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hw, hb⟩ ↦ ⟨D'.decode w, hb, hw⟩,
        fun ⟨x, hb, hw⟩ ↦ by subst hw; rw [D'.decode_enc]; exact ⟨rfl, hb⟩⟩
  exact PolyTimeOracleProgram.trans_language Dγ hf' hB

/-- Converting `CountingTuringReducible` into `PolyTimeFuncTuringReducible`. -/
theorem PolyTimeFuncTuringReducible.of_countingTuringReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} (DB : Decoder encB)
    {f : α → ℕ} {g : β → ℕ}
    (hfg : CountingTuringReducible encA encB f g) :
    PolyTimeFuncTuringReducible encA encNat encB encNat f g :=
  PolyTimeFuncTuringReducible.of_answersBits Decoder.nat DB hfg

/-- A function `g : β → δ` is `FP^#P`-hard when every function `f ∈ FPWithSharpPOracle encA encγ`
(whose output encoding admits a total polynomial-time decoder) functionally Turing reduces to
`g`. -/
@[expose]
def FPWithSharpPHard {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Prop :=
  ∀ ⦃α γ : Type⦄ (encA : α ↪ List Bool) (encγ : γ ↪ List Bool) (_ : Decoder encγ) (f : α → γ),
    f ∈ FPWithSharpPOracle encA encγ → PolyTimeFuncTuringReducible encA encγ encB encδ f g

/-- A function `g : β → δ` is `FP^#P`-complete when `g ∈ FP^#P` and `g` is `FP^#P`-hard. -/
@[expose]
def FPWithSharpPComplete {β δ : Type} (encB : β ↪ List Bool) (encδ : δ ↪ List Bool)
    (g : β → δ) : Prop :=
  g ∈ FPWithSharpPOracle encB encδ ∧ FPWithSharpPHard encB encδ g

/-- Transfer `FP^#P`-hardness across a functional Turing reduction when `encB` has a decoder. -/
theorem FPWithSharpPHard.trans {β δ ε ζ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool}
    {encE : ε ↪ List Bool} {encζ : ζ ↪ List Bool}
    (DB : Decoder encB) {g : β → δ} {h : ε → ζ}
    (hg : FPWithSharpPHard encB encδ g)
    (hgh : PolyTimeFuncTuringReducible encB encδ encE encζ g h) :
    FPWithSharpPHard encE encζ h := fun _ _ encA encγ Dγ f hf ↦
  (hg encA encγ Dγ f hf).trans Dγ DB hgh

/-- **`#SAT` is `FP^#P`-hard** (and consequently any `g` to which `SharpSAT` functionally Turing
reduces is `FP^#P`-hard). -/
theorem FPWithSharpPHard.of_sharpSAT_reducible {β δ : Type}
    {encB : β ↪ List Bool} {encδ : δ ↪ List Bool} {g : β → δ}
    (hred : PolyTimeFuncTuringReducible encCNF encNat encB encδ SharpSAT g) :
    FPWithSharpPHard encB encδ g := by
  classical
  intro α γ encA encγ Dγ f ⟨β₀, encβ₀, h, ⟨p, V, hV, hh⟩, hprog⟩
  obtain ⟨Vext, hVext_orc, hVext_eq⟩ :=
    (hV.computableInPolyTimeWithOracle ∅).exists_bool_extension
  have hVext : ComputableInPolyTime Vext encBits encBool :=
    hVext_orc.computableInPolyTime empty_mem_P
  let Vraw : List Bool × List Bool → Bool := fun wc ↦ Vext (encPair encBits encBits wc)
  have hVraw : ComputableInPolyTime Vraw (encPair encBits encBits) encBool :=
    hVext.comp (ComputableInPolyTime.encoding_comp
      ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.snd _ _)))
  let hraw : List Bool → ℕ := fun u ↦ acceptCount Vraw u (p.eval u.length)
  have hhraw : hraw ∈ SharpP encBits := ⟨p, Vraw, hVraw, fun _ ↦ rfl⟩
  have hhraw_eq : ∀ b : β₀, hraw (encβ₀ b) = h b := fun b ↦ by
    rw [hh b]
    change acceptCount (fun q : Unit × List Bool ↦ Vraw (encβ₀ b, q.2)) ()
        (p.eval (encβ₀ b).length) =
      acceptCount (fun q : Unit × List Bool ↦ V (b, q.2)) () (p.eval (encβ₀ b).length)
    refine acceptCount_congr (fun cert ↦ ?_) (p.eval (encβ₀ b).length)
    change Vext (encPair encBits encBits (encβ₀ b, cert)) = V (b, cert)
    have henc : encPair encBits encBits (encβ₀ b, cert) = encPair encβ₀ encBits (b, cert) := rfl
    rw [henc, hVext_eq]
  obtain ⟨r, hr, hpar⟩ := CookLevin.SharpSAT_sharpPHard encBits hraw hhraw
  let Dpair := Decoder.bits.pair Decoder.nat
  let A₀ : Set (List Bool) :=
    {w | (SharpSAT (r (Dpair.decode w).1)).testBit (Dpair.decode w).2}
  have hAns₀ : AnswersBits encβ₀ h A₀ := fun b i ↦ by
    change (SharpSAT (r (Dpair.decode (encPair encβ₀ encNat (b, i))).1)).testBit
      (Dpair.decode (encPair encβ₀ encNat (b, i))).2 = true ↔ (h b).testBit i = true
    have henc : encPair encβ₀ encNat (b, i) = encPair encBits encNat (encβ₀ b, i) := rfl
    rw [henc, Dpair.decode_enc, ← hpar (encβ₀ b), hhraw_eq b]
  obtain ⟨f', hf', rfl⟩ := hprog.exists_computableInPolyTimeWithOracle hAns₀
  have hdecPair : ComputableInPolyTime Dpair.decode encBits (encPair encBits encNat) :=
    Dpair.computableInPolyTime
  have hreq : ComputableInPolyTime
      (fun w ↦ encPair encCNF (encPair encBool encNat)
        (r (Dpair.decode w).1, (true, (Dpair.decode w).2)))
      encBits encBits :=
    ComputableInPolyTime.encoding_comp <|
      (hr.comp ((ComputableInPolyTime.fst _ _).comp hdecPair)).prod <|
        (ComputableInPolyTime.const true).prod ((ComputableInPolyTime.snd _ _).comp hdecPair)
  have hA₀ : PolyTimeOracleProgram encBits encBool (AnswersEncodedBits encCNF encNat SharpSAT)
      (fun d ↦ ∀ w, d w = @decide (w ∈ A₀) (Classical.propDecidable (w ∈ A₀))) :=
    PolyTimeOracleProgram.of_query hreq fun A hA w ↦ by
      refine Bool.eq_iff_iff.mpr ?_
      rw [decide_eq_true_iff, @decide_eq_true_iff (w ∈ A₀) (Classical.propDecidable (w ∈ A₀)),
        hA _ true _, ite_eq_left rfl, getD_encNat_eq_testBit]
      rfl
  have hf_sat : PolyTimeFuncTuringReducible encA encγ encCNF encNat f' SharpSAT :=
    PolyTimeOracleProgram.trans_language Dγ hf' hA₀
  exact hf_sat.trans Dγ cnfDecoder hred

end FPWithSharpP

end Complexity

end PaperLib

end

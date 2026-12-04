module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.Schnorr
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.Simple.Hypersimple
public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration

import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Relativized Martin-Löf Randomness, Bi-Immunity, and Pullback Invariance

This module develops relativized Martin-Löf tests and Martin-Löf randomness on binary Cantor space
`ℕ → Bool`, bi-immunity of Martin-Löf random sets, and closure of Martin-Löf randomness under
computable injections and computable bitwise XOR perturbations:

1. **Oracle bridge between `ℕ → Bool`, `Set ℕ`, and `ℕ →. ℕ`**:
   `PaperLib.Computability.seqToSet` and `PaperLib.Computability.setToSeq` establish the canonical
   equivalence
   between binary sequences and sets of natural numbers, and `PaperLib.Computability.seqOracle`
   equips any
   binary oracle `O : ℕ → Bool` with the total partial-function oracle `(seqToSet O).oracle`,
   identifying Turing reducibility `seqOracle O₁ ≤ᵀ seqOracle O₂` with relative computability
   `ComputableIn {seqOracle O₂} O₁` and reducing `fun _ ↦ false` to unrelativized computability.
2. **Relativized Martin-Löf tests and randomness (`PaperLib.Computability.IsMartinLofRandomIn`)**:
   Uniformly `O`-c.e. open sequences (`PaperLib.Computability.IsUniformCEOpenSeqIn`), `O`-Martin-Löf
   tests
   (`PaperLib.Computability.IsMartinLofTestIn`), and `O`-Martin-Löf randomness
   (`PaperLib.Computability.IsMartinLofRandomIn`), together with monotonicity under Turing
   reducibility,
   coincidence with `IsMartinLofRandom` at `fun _ ↦ false`, countability of `O`-tests,
   non-randomness of `O`-computable sequences, full fair-coin measure `1`, and separation
   witnesses showing `IsMartinLofRandom O` does not imply `IsMartinLofRandomIn O O`.
3. **Bi-immunity of Martin-Löf random sequences (`PaperLib.Computability.BiImmune`)**:
   `PaperLib.Computability.BiImmune S` asserts that both `S` and `Sᶜ` are immune (`S.Immune ∧
   Sᶜ.Immune`),
   characterized via infinite computable subsets
   (`PaperLib.Computability.biImmune_iff_forall_computablePred`). Using
   computable principal functions `Nat.nth (· ∈ C)` and finite-coordinate cylinder lists
   (`PaperLib.Computability.constrainedWords`), we prove
   `PaperLib.Computability.IsMartinLofRandom.biImmune`.
4. **Pullback under computable injections and computable XOR**:
   For any injective computable function `h : ℕ → ℕ`, pulling back binary cylinders along `h` via
   `PaperLib.Computability.pullbackWords h` preserves fair-coin product measure and effective test
   enumerability, yielding `PaperLib.Computability.IsMartinLofRandom.comp_injective`. Likewise,
   bitwise XOR
   with any computable sequence `c : ℕ → Bool` preserves fair-coin measure and Martin-Löf randomness
   (`PaperLib.Computability.IsMartinLofRandom.xor_computable`,
   `PaperLib.Computability.isMartinLofRandom_xor_computable_iff`).

## Main declarations

- `PaperLib.Computability.seqToSet`, `PaperLib.Computability.setToSeq`,
  `PaperLib.Computability.seqOracle`,
  `PaperLib.Computability.computablePred_mem_seqToSet_iff`,
  `PaperLib.Computability.seqOracle_const_false`,
  `PaperLib.Computability.turingReducible_seqOracle_iff`: oracle bridge between `ℕ → Bool`, `Set ℕ`,
  and
  `ℕ →. ℕ`.
- `PaperLib.Computability.IsUniformCEOpenSeqIn`, `PaperLib.Computability.IsMartinLofTestIn`,
  `PaperLib.Computability.IsMartinLofRandomIn`,
  `PaperLib.Computability.IsMartinLofRandomIn.of_turingReducible`,
  `PaperLib.Computability.IsMartinLofRandomIn.isMartinLofRandom`,
  `PaperLib.Computability.fairCoinMeasure_isMartinLofRandomIn`,
  `PaperLib.Computability.ae_isMartinLofRandomIn`,
  `PaperLib._root_.Computability.exists_isMartinLofRandomIn`,
  `PaperLib.Computability.not_isMartinLofRandomIn_of_computableIn`: relativized Martin-Löf tests and
  randomness.
- `PaperLib.Computability.BiImmune`, `PaperLib.Computability.biImmune_iff_forall_computablePred`,
  `PaperLib.Computability.BiImmune.not_computablePred`,
  `PaperLib.Computability.BiImmune.compl`, `PaperLib.Computability.constrainedWords`,
  `PaperLib.Computability.IsMartinLofRandom.biImmune`: bi-immune sets and bi-immunity of Martin-Löf
  random
  sequences.
- `PaperLib.Computability.pullbackWords`, `PaperLib.Computability.measurePreserving_comp_injective`,
  `PaperLib.Computability.IsMartinLofRandom.comp_injective`,
  `PaperLib.Computability.IsMartinLofRandom.xor_computable`,
  `PaperLib.Computability.isMartinLofRandom_xor_computable_iff`: invariance of Martin-Löf randomness
  under
  computable injections and computable bitwise XOR.
-/

public section

open scoped Computability ENNReal

open _root_.Computability

namespace PaperLib.Computability

section OracleBridge

/-- The subset `{n | X n = true} : Set ℕ` encoded by a binary sequence `X : ℕ → Bool`. -/
@[expose] def seqToSet (X : ℕ → Bool) : Set ℕ := {n | X n = true}

/-- Definitional equality unfolding `PaperLib.Computability.seqToSet`. -/
lemma seqToSet_def (X : ℕ → Bool) : seqToSet X = {n | X n = true} := rfl

/-- Membership in `PaperLib.Computability.seqToSet X` is equivalent to `X n = true`. -/
@[simp, grind =] lemma mem_seqToSet {X : ℕ → Bool} {n : ℕ} : n ∈ seqToSet X ↔ X n = true :=
  Iff.rfl

/-- The characteristic binary sequence of `S : Set ℕ`, sending `n` to `true` iff `n ∈ S`. -/
@[expose] noncomputable def setToSeq (S : Set ℕ) : ℕ → Bool :=
  fun n ↦ @decide (n ∈ S) (Classical.propDecidable _)

/-- Definitional equality unfolding `PaperLib.Computability.setToSeq`. -/
lemma setToSeq_def (S : Set ℕ) :
    setToSeq S = fun n ↦ @decide (n ∈ S) (Classical.propDecidable _) := rfl

/-- `PaperLib.Computability.setToSeq S n = true` holds if and only if `n ∈ S`. -/
@[simp, grind =] lemma setToSeq_apply_eq_true {S : Set ℕ} {n : ℕ} :
    setToSeq S n = true ↔ n ∈ S := by
  classical
  simp [setToSeq]

/-- `PaperLib.Computability.setToSeq S n = false` holds if and only if `n ∉ S`. -/
@[simp, grind =] lemma setToSeq_apply_eq_false {S : Set ℕ} {n : ℕ} :
    setToSeq S n = false ↔ n ∉ S := by
  classical
  simp [setToSeq]

/-- Converting `seqToSet X` back to a sequence recovers `X`. -/
@[simp, grind =] lemma setToSeq_seqToSet (X : ℕ → Bool) : setToSeq (seqToSet X) = X := by
  ext n; cases h : X n <;> simp [h]

/-- Converting `setToSeq S` back to a set recovers `S`. -/
@[simp, grind =] lemma seqToSet_setToSeq (S : Set ℕ) : seqToSet (setToSeq S) = S := by
  ext n; simp

/-- `PaperLib.Computability.seqToSet` is injective. -/
theorem seqToSet_injective : Function.Injective seqToSet := fun X Y h ↦ by
  simpa using congr_arg setToSeq h

/-- `PaperLib.Computability.setToSeq` is injective. -/
theorem setToSeq_injective : Function.Injective setToSeq := fun S T h ↦ by
  simpa using congr_arg seqToSet h

/-- The identically `false` sequence encodes the empty set `∅`. -/
@[simp] lemma seqToSet_const_false : seqToSet (fun _ ↦ false) = ∅ := by ext n; simp

/-- The identically `true` sequence encodes `Set.univ`. -/
@[simp] lemma seqToSet_const_true : seqToSet (fun _ ↦ true) = Set.univ := by ext n; simp

/-- `PaperLib.Computability.setToSeq ∅` is the identically `false` sequence. -/
@[simp] lemma setToSeq_empty : setToSeq ∅ = fun _ ↦ false := by ext n; simp

/-- `PaperLib.Computability.setToSeq Set.univ` is the identically `true` sequence. -/
@[simp] lemma setToSeq_univ : setToSeq Set.univ = fun _ ↦ true := by ext n; simp

/-- Membership in `seqToSet X` is computable if and only if `X` is computable. -/
theorem computablePred_mem_seqToSet_iff {X : ℕ → Bool} :
    ComputablePred (· ∈ seqToSet X) ↔ Computable X := by
  refine ⟨fun h ↦ ?_, fun h ↦ (Computable.computablePred h).of_eq fun _ ↦ mem_seqToSet.symm⟩
  classical
  refine h.decide.of_eq fun n ↦ ?_
  cases hX : X n <;> simp [hX]

/-- `setToSeq S` is computable if and only if membership in `S` is computable. -/
theorem computable_setToSeq_iff {S : Set ℕ} :
    Computable (setToSeq S) ↔ ComputablePred (· ∈ S) := by
  rw [← computablePred_mem_seqToSet_iff, seqToSet_setToSeq]

/-- The partial-function oracle `(seqToSet O).oracle : ℕ →. ℕ` associated to `O : ℕ → Bool`. -/
@[expose] noncomputable def seqOracle (O : ℕ → Bool) : ℕ →. ℕ := (seqToSet O).oracle

/-- Definitional equality unfolding `PaperLib.Computability.seqOracle`. -/
lemma seqOracle_def (O : ℕ → Bool) : seqOracle O = (seqToSet O).oracle := rfl

/-- Pointwise evaluation of `PaperLib.Computability.seqOracle O` as `Part.some (bif O n then 1 else
0)`. -/
@[simp, grind =] lemma seqOracle_apply (O : ℕ → Bool) (n : ℕ) :
    seqOracle O n = Part.some (bif O n then 1 else 0) := by
  rw [seqOracle_def, Set.oracle_apply]
  cases h : O n <;> simp [h]

/-- The oracle of the identically `false` sequence equals `(∅ : Set ℕ).oracle`. -/
theorem seqOracle_const_false : seqOracle (fun _ ↦ false) = (∅ : Set ℕ).oracle := by
  rw [seqOracle_def, seqToSet_const_false]

/-- `seqOracle O₁ ≤ᵀ seqOracle O₂` holds if and only if `O₁` is computable in `{seqOracle O₂}`. -/
theorem turingReducible_seqOracle_iff {O₁ O₂ : ℕ → Bool} :
    seqOracle O₁ ≤ᵀ seqOracle O₂ ↔ ComputableIn {seqOracle O₂} O₁ := by
  rw [seqOracle_def, ← computablePredIn_singleton_iff_turingReducible_oracle, computablePredIn_iff]
  refine ⟨fun ⟨f, hf, hmem⟩ ↦ ?_, fun hO₁ ↦ ⟨O₁, hO₁, fun _ ↦ mem_seqToSet⟩⟩
  refine hf.of_eq fun n ↦ ?_
  have hn := hmem n
  rw [mem_seqToSet] at hn
  cases h1 : O₁ n <;> cases h2 : f n <;> simp_all

/-- Every binary sequence `O : ℕ → Bool` is computable in its own oracle `{seqOracle O}`. -/
theorem computableIn_self (O : ℕ → Bool) : ComputableIn {seqOracle O} O :=
  turingReducible_seqOracle_iff.mp (TuringReducible.refl (seqOracle O))

/-- Partial functions recursive in `{seqOracle (fun _ ↦ false)}` coincide with `Partrec`. -/
theorem recursiveIn_seqOracle_const_false_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} :
    RecursiveIn {seqOracle (fun _ ↦ false)} f ↔ Partrec f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.recursiveIn⟩
  rw [seqOracle_const_false, Set.oracle_empty] at hf
  exact hf.partrec_of_const

/-- Total functions computable in `{seqOracle (fun _ ↦ false)}` coincide with `Computable`. -/
theorem computableIn_seqOracle_const_false_iff {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} :
    ComputableIn {seqOracle (fun _ ↦ false)} f ↔ Computable f :=
  recursiveIn_seqOracle_const_false_iff

/-- Predicates c.e. in `{seqOracle (fun _ ↦ false)}` coincide with `REPred`. -/
theorem rePredIn_seqOracle_const_false_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    REPredIn {seqOracle (fun _ ↦ false)} p ↔ REPred p := by
  rw [rePredIn_iff]
  exact recursiveIn_seqOracle_const_false_iff

/-- Predicates computable in `{seqOracle (fun _ ↦ false)}` coincide with `ComputablePred`. -/
theorem computablePredIn_seqOracle_const_false_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    ComputablePredIn {seqOracle (fun _ ↦ false)} p ↔ ComputablePred p := by
  rw [computablePredIn_iff]
  refine ⟨fun ⟨f, hf, hfp⟩ ↦ ?_,
    fun hp ↦ computablePredIn_iff.mp (PaperLib.Computability.ComputablePred.computablePredIn hp)⟩
  exact (Computable.computablePred (computableIn_seqOracle_const_false_iff.mp hf)).of_eq
    fun a ↦ (hfp a).symm

/-- Relative computable enumerability transfers upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem rePredIn_of_turingReducible {α : Type*} [Primcodable α] {O₁ O₂ : ℕ → Bool}
    {p : α → Prop} (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hp : REPredIn {seqOracle O₁} p) :
    REPredIn {seqOracle O₂} p := by
  rw [rePredIn_iff] at hp ⊢
  exact hp.subst (by simpa using hred)

/-- Relative computability transfers upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
private theorem computableIn_of_turingReducible {α β : Type*} [Primcodable α] [Primcodable β]
    {O₁ O₂ : ℕ → Bool} {f : α → β} (hred : seqOracle O₁ ≤ᵀ seqOracle O₂)
    (hf : ComputableIn {seqOracle O₁} f) : ComputableIn {seqOracle O₂} f :=
  hf.subst (by simpa using hred)

/-- Relative predicate computability transfers upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem computablePredIn_of_turingReducible {α : Type*} [Primcodable α] {O₁ O₂ : ℕ → Bool}
    {p : α → Prop} (hred : seqOracle O₁ ≤ᵀ seqOracle O₂)
    (hp : ComputablePredIn {seqOracle O₁} p) : ComputablePredIn {seqOracle O₂} p := by
  obtain ⟨f, hf, hfp⟩ := computablePredIn_iff.mp hp
  exact computablePredIn_iff.mpr ⟨f, computableIn_of_turingReducible hred hf, hfp⟩

/-- Extracting finite initial segments `_root_.Computability.prefixWord X` preserves `ComputableIn
G`. -/
theorem computableIn_prefixWord {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {X : ℕ → α} (hX : ComputableIn G X) : ComputableIn G (_root_.Computability.prefixWord X) := by
  have hstep : ComputableIn₂ G (fun (_ : ℕ) (q : ℕ × List α) ↦ q.2 ++ [X q.1]) :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hX.comp (ComputableIn.fst.comp ComputableIn.snd)))
  refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep).of_eq fun n ↦ ?_
  have hrec : Nat.rec (motive := fun _ ↦ List α) [] (fun k acc ↦ acc ++ [X k]) n =
      _root_.Computability.prefixWord X n := by
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only
      rw [ih, prefixWord_succ]
  exact congrArg Part.some hrec

end OracleBridge

section RelativizedMartinLof

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is uniformly `O`-c.e. open if some relation
`R : ℕ × List Bool → Prop` c.e. in `{seqOracle O}` enumerates prefix-cylinder generators for each
`V m`. -/
@[expose] def IsUniformCEOpenSeqIn (O : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) : Prop :=
  ∃ R : ℕ × List Bool → Prop, REPredIn {seqOracle O} R ∧
    ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ

/-- Definitional equality unfolding `PaperLib.Computability.IsUniformCEOpenSeqIn`. -/
lemma isUniformCEOpenSeqIn_def (O : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) :
    IsUniformCEOpenSeqIn O V =
      (∃ R : ℕ × List Bool → Prop, REPredIn {seqOracle O} R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ) := rfl

/-- Logical characterization of `PaperLib.Computability.IsUniformCEOpenSeqIn`. -/
@[grind =] lemma isUniformCEOpenSeqIn_iff {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)} :
    IsUniformCEOpenSeqIn O V ↔
      ∃ R : ℕ × List Bool → Prop, REPredIn {seqOracle O} R ∧
        ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ := Iff.rfl

/-- Every level `V m` of a uniformly `O`-c.e. open sequence is open in `ℕ → Bool`. -/
theorem IsUniformCEOpenSeqIn.isOpen {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeqIn O V) (m : ℕ) : IsOpen (V m) := by
  obtain ⟨R, -, hEq⟩ := hV
  rw [hEq m]; exact isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every level `V m` of a uniformly `O`-c.e. open sequence is measurable in `ℕ → Bool`. -/
theorem IsUniformCEOpenSeqIn.measurableSet {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeqIn O V) (m : ℕ) : MeasurableSet (V m) := by
  obtain ⟨R, -, hEq⟩ := hV
  rw [hEq m]
  exact MeasurableSet.biUnion (Set.to_countable _) fun σ _ ↦ PiNat.measurableSet_wordCylinder σ

/-- Uniform `O`-c.e. openness transfers upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem IsUniformCEOpenSeqIn.mono {O₁ O₂ : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hV : IsUniformCEOpenSeqIn O₁ V) :
    IsUniformCEOpenSeqIn O₂ V :=
  let ⟨R, hR, hEq⟩ := hV; ⟨R, rePredIn_of_turingReducible hred hR, hEq⟩

/-- Every unrelativized uniformly c.e. open sequence is uniformly `O`-c.e. open for every `O`. -/
theorem IsUniformCEOpenSeq.isUniformCEOpenSeqIn (O : ℕ → Bool) {V : ℕ → Set (ℕ → Bool)}
    (hV : IsUniformCEOpenSeq V) : IsUniformCEOpenSeqIn O V := by
  obtain ⟨R, hR, hEq⟩ := isUniformCEOpenSeq_iff.mp hV
  exact isUniformCEOpenSeqIn_iff.mpr ⟨R, PaperLib.Computability.REPred.rePredIn hR, hEq⟩

/-- Relative to `fun _ ↦ false`, `IsUniformCEOpenSeqIn` coincides with `IsUniformCEOpenSeq`. -/
theorem isUniformCEOpenSeqIn_const_false_iff {V : ℕ → Set (ℕ → Bool)} :
    IsUniformCEOpenSeqIn (fun _ ↦ false) V ↔ IsUniformCEOpenSeq V := by
  rw [isUniformCEOpenSeqIn_iff, isUniformCEOpenSeq_iff]
  exact exists_congr fun R ↦ and_congr_left fun _ ↦ rePredIn_seqOracle_const_false_iff

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is an `O`-Martin-Löf test if it is uniformly `O`-c.e. open
and satisfies `fairCoinMeasure (V m) ≤ 2⁻¹ ^ m` for every `m : ℕ`. -/
@[expose] def IsMartinLofTestIn (O : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) : Prop :=
  IsUniformCEOpenSeqIn O V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m

/-- Definitional equality unfolding `PaperLib.Computability.IsMartinLofTestIn`. -/
lemma isMartinLofTestIn_def (O : ℕ → Bool) (V : ℕ → Set (ℕ → Bool)) :
    IsMartinLofTestIn O V =
      (IsUniformCEOpenSeqIn O V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m) := rfl

/-- Logical characterization of `PaperLib.Computability.IsMartinLofTestIn`. -/
@[grind =] lemma isMartinLofTestIn_iff {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)} :
    IsMartinLofTestIn O V ↔
      IsUniformCEOpenSeqIn O V ∧ ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := Iff.rfl

/-- Every `O`-Martin-Löf test is a uniformly `O`-c.e. open sequence. -/
lemma IsMartinLofTestIn.isUniformCEOpenSeqIn {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTestIn O V) : IsUniformCEOpenSeqIn O V := hV.1

/-- Level-`m` dyadic measure bound for an `O`-Martin-Löf test `V`. -/
lemma IsMartinLofTestIn.measure_le {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTestIn O V) (m : ℕ) : fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := hV.2 m

/-- Every level `V m` of an `O`-Martin-Löf test is open in `ℕ → Bool`. -/
lemma IsMartinLofTestIn.isOpen {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTestIn O V) (m : ℕ) : IsOpen (V m) := hV.1.isOpen m

/-- Every level `V m` of an `O`-Martin-Löf test is measurable in `ℕ → Bool`. -/
lemma IsMartinLofTestIn.measurableSet {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTestIn O V) (m : ℕ) : MeasurableSet (V m) := hV.1.measurableSet m

/-- For every `O`-Martin-Löf test `V`, the captured set `⋂ m : ℕ, V m` has fair-coin measure `0`. -/
theorem IsMartinLofTestIn.measure_iInter_eq_zero {O : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTestIn O V) : fairCoinMeasure (⋂ m : ℕ, V m) = 0 := by
  have ht : Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ m) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact nonpos_iff_eq_zero.mp <| ge_of_tendsto' ht fun m ↦
    (MeasureTheory.measure_mono (Set.iInter_subset V m)).trans (hV.measure_le m)

/-- `O`-Martin-Löf tests transfer upward along `seqOracle O₁ ≤ᵀ seqOracle O₂`. -/
theorem IsMartinLofTestIn.mono {O₁ O₂ : ℕ → Bool} {V : ℕ → Set (ℕ → Bool)}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hV : IsMartinLofTestIn O₁ V) :
    IsMartinLofTestIn O₂ V :=
  ⟨hV.1.mono hred, hV.2⟩

/-- Every unrelativized Martin-Löf test is an `O`-Martin-Löf test for every `O`. -/
theorem IsMartinLofTest.isMartinLofTestIn (O : ℕ → Bool) {V : ℕ → Set (ℕ → Bool)}
    (hV : IsMartinLofTest V) : IsMartinLofTestIn O V :=
  ⟨IsUniformCEOpenSeq.isUniformCEOpenSeqIn O hV.isUniformCEOpenSeq, hV.measure_le⟩

/-- Relative to `fun _ ↦ false`, `IsMartinLofTestIn` coincides with `IsMartinLofTest`. -/
theorem isMartinLofTestIn_const_false_iff {V : ℕ → Set (ℕ → Bool)} :
    IsMartinLofTestIn (fun _ ↦ false) V ↔ IsMartinLofTest V := by
  rw [isMartinLofTestIn_iff, isMartinLofTest_iff, isUniformCEOpenSeqIn_const_false_iff]

/-- A binary sequence `X : ℕ → Bool` is Martin-Löf random relative to `O : ℕ → Bool` if it avoids
`⋂ m : ℕ, V m` for every `O`-Martin-Löf test `V`. -/
@[expose] def IsMartinLofRandomIn (O X : ℕ → Bool) : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestIn O V → X ∉ ⋂ m : ℕ, V m

/-- Definitional equality unfolding `PaperLib.Computability.IsMartinLofRandomIn`. -/
lemma isMartinLofRandomIn_def (O X : ℕ → Bool) :
    IsMartinLofRandomIn O X =
      (∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestIn O V → X ∉ ⋂ m : ℕ, V m) := rfl

/-- Logical characterization of `PaperLib.Computability.IsMartinLofRandomIn`. -/
@[grind =] lemma isMartinLofRandomIn_iff {O X : ℕ → Bool} :
    IsMartinLofRandomIn O X ↔
      ∀ V : ℕ → Set (ℕ → Bool), IsMartinLofTestIn O V → X ∉ ⋂ m : ℕ, V m := Iff.rfl

/-- `X` fails to be `O`-Martin-Löf random iff `X ∈ ⋂ m : ℕ, V m` for some `O`-Martin-Löf test. -/
theorem not_isMartinLofRandomIn_iff {O X : ℕ → Bool} :
    ¬ IsMartinLofRandomIn O X ↔
      ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTestIn O V ∧ X ∈ ⋂ m : ℕ, V m := by
  rw [isMartinLofRandomIn_iff]; push Not; rfl

/-- Relative to `fun _ ↦ false`, `IsMartinLofRandomIn` coincides with `IsMartinLofRandom`. -/
theorem isMartinLofRandomIn_const_false_iff {X : ℕ → Bool} :
    IsMartinLofRandomIn (fun _ ↦ false) X ↔ IsMartinLofRandom X := by
  rw [isMartinLofRandomIn_iff, isMartinLofRandom_iff]
  exact forall_congr' fun V ↦ imp_congr_left isMartinLofTestIn_const_false_iff

/-- Relativized Martin-Löf randomness is downward closed under Turing reducibility of oracles: if
`seqOracle O₁ ≤ᵀ seqOracle O₂`, then `IsMartinLofRandomIn O₂ X → IsMartinLofRandomIn O₁ X`. -/
theorem IsMartinLofRandomIn.of_turingReducible {O₁ O₂ X : ℕ → Bool}
    (hred : seqOracle O₁ ≤ᵀ seqOracle O₂) (hX : IsMartinLofRandomIn O₂ X) :
    IsMartinLofRandomIn O₁ X :=
  fun V hV ↦ hX V (hV.mono hred)

/-- Every `O`-Martin-Löf random sequence is Martin-Löf random. -/
theorem IsMartinLofRandomIn.isMartinLofRandom {O X : ℕ → Bool} (hX : IsMartinLofRandomIn O X) :
    IsMartinLofRandom X := by
  have hred : seqOracle (fun _ ↦ false) ≤ᵀ seqOracle O := by
    rw [seqOracle_const_false]
    exact Set.empty_turingReducible (seqOracle O)
  exact isMartinLofRandomIn_const_false_iff.mp (hX.of_turingReducible hred)

/-- For every oracle `O : ℕ → Bool`, the collection of uniformly `O`-c.e. open sequences is
countable. -/
theorem countable_isUniformCEOpenSeqIn (O : ℕ → Bool) :
    {V : ℕ → Set (ℕ → Bool) | IsUniformCEOpenSeqIn O V}.Countable := by
  refine (Set.countable_range (fun (c : TauCeti.Oracle.Single.Code) (m : ℕ) ↦
    ⋃ (σ : List Bool) (_ : (TauCeti.Oracle.Single.Code.eval (seqOracle O) c
      (Encodable.encode (m, σ))).Dom), PiNat.wordCylinder σ)).mono ?_
  rintro V ⟨R, hR, hEq⟩
  obtain ⟨c, hc⟩ := rePredIn_singleton_iff_exists_code.mp hR
  refine ⟨c, funext fun m ↦ ?_⟩
  rw [hEq m]; ext X; simp [hc]

/-- For every oracle `O : ℕ → Bool`, the collection of `O`-Martin-Löf tests is countable. -/
theorem countable_isMartinLofTestIn (O : ℕ → Bool) :
    {V : ℕ → Set (ℕ → Bool) | IsMartinLofTestIn O V}.Countable :=
  (countable_isUniformCEOpenSeqIn O).mono fun _ hV ↦ hV.isUniformCEOpenSeqIn

private lemma setOf_not_isMartinLofRandomIn_eq (O : ℕ → Bool) :
    {X : ℕ → Bool | ¬ IsMartinLofRandomIn O X} =
      ⋃ V ∈ {V : ℕ → Set (ℕ → Bool) | IsMartinLofTestIn O V}, ⋂ m : ℕ, V m := by
  ext X; simp only [Set.mem_ofPred_eq, not_isMartinLofRandomIn_iff, Set.mem_iUnion, exists_prop]

private lemma compl_setOf_isMartinLofRandomIn (O : ℕ → Bool) :
    {X : ℕ → Bool | IsMartinLofRandomIn O X}ᶜ = {X : ℕ → Bool | ¬ IsMartinLofRandomIn O X} := by
  ext X; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- For every oracle `O`, `{X : ℕ → Bool | ¬ IsMartinLofRandomIn O X}` is measurable. -/
theorem measurableSet_not_isMartinLofRandomIn (O : ℕ → Bool) :
    MeasurableSet {X : ℕ → Bool | ¬ IsMartinLofRandomIn O X} := by
  rw [setOf_not_isMartinLofRandomIn_eq]
  exact MeasurableSet.biUnion (countable_isMartinLofTestIn O) fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- For every oracle `O`, `{X : ℕ → Bool | IsMartinLofRandomIn O X}` is measurable. -/
theorem measurableSet_isMartinLofRandomIn (O : ℕ → Bool) :
    MeasurableSet {X : ℕ → Bool | IsMartinLofRandomIn O X} := by
  rw [← compl_compl {X : ℕ → Bool | IsMartinLofRandomIn O X}, compl_setOf_isMartinLofRandomIn]
  exact (measurableSet_not_isMartinLofRandomIn O).compl

/-- For every oracle `O`, `{X : ℕ → Bool | ¬ IsMartinLofRandomIn O X}` has fair-coin measure `0`. -/
theorem fairCoinMeasure_not_isMartinLofRandomIn (O : ℕ → Bool) :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsMartinLofRandomIn O X} = 0 := by
  rw [setOf_not_isMartinLofRandomIn_eq,
    MeasureTheory.measure_biUnion_null_iff (countable_isMartinLofTestIn O)]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- Almost every sequence `X : ℕ → Bool` under `fairCoinMeasure` is `O`-Martin-Löf random. -/
theorem ae_isMartinLofRandomIn (O : ℕ → Bool) :
    ∀ᵐ X ∂fairCoinMeasure, IsMartinLofRandomIn O X :=
  MeasureTheory.mem_ae_iff.mpr
    ((compl_setOf_isMartinLofRandomIn O).symm ▸ fairCoinMeasure_not_isMartinLofRandomIn O)

/-- For every oracle `O`, `{X : ℕ → Bool | IsMartinLofRandomIn O X}` has fair-coin measure `1`. -/
theorem fairCoinMeasure_isMartinLofRandomIn (O : ℕ → Bool) :
    fairCoinMeasure {X : ℕ → Bool | IsMartinLofRandomIn O X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff (measurableSet_isMartinLofRandomIn O)).mp
    ((compl_setOf_isMartinLofRandomIn O).symm ▸ fairCoinMeasure_not_isMartinLofRandomIn O)

/-- Existence witness: for every oracle `O : ℕ → Bool`, there exists an `O`-Martin-Löf random
sequence `X : ℕ → Bool`. -/
theorem exists_isMartinLofRandomIn (O : ℕ → Bool) : ∃ X : ℕ → Bool, IsMartinLofRandomIn O X :=
  (ae_isMartinLofRandomIn O).exists

/-- Non-vacuity witness: for every oracle `O`, there exists an `O`-Martin-Löf test. -/
theorem exists_isMartinLofTestIn (O : ℕ → Bool) :
    ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTestIn O V :=
  let ⟨V, hV⟩ := exists_isMartinLofTest; ⟨V, IsMartinLofTest.isMartinLofTestIn O hV⟩

/-- Non-vacuity witness: for every oracle `O`, there exists a uniformly `O`-c.e. open sequence. -/
theorem exists_isUniformCEOpenSeqIn (O : ℕ → Bool) :
    ∃ V : ℕ → Set (ℕ → Bool), IsUniformCEOpenSeqIn O V :=
  let ⟨V, hV⟩ := exists_isMartinLofTestIn O; ⟨V, hV.isUniformCEOpenSeqIn⟩

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not uniformly `O`-c.e. open. -/
theorem exists_not_isUniformCEOpenSeqIn (O : ℕ → Bool) :
    ∃ V : ℕ → Set (ℕ → Bool), ¬ IsUniformCEOpenSeqIn O V := by
  refine ⟨fun _ ↦ {(fun _ : ℕ ↦ false)}, fun hV ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_prefixWord_wordCylinder_subset (hV.isOpen 0) (Set.mem_singleton _)
  have hY := PiNat.prependWord_mem_wordCylinder (prefixWord (fun _ ↦ false) n) (fun _ ↦ true)
  have hEq : PiNat.prependWord (prefixWord (fun _ ↦ false) n) (fun _ ↦ true) n = false :=
    congr_fun (Set.mem_singleton_iff.mp (hn hY)) n
  rw [PiNat.prependWord_apply_of_le (by simp)] at hEq
  exact Bool.noConfusion hEq

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not an `O`-Martin-Löf test. -/
theorem exists_not_isMartinLofTestIn (O : ℕ → Bool) :
    ∃ V : ℕ → Set (ℕ → Bool), ¬ IsMartinLofTestIn O V := by
  refine ⟨fun _ ↦ Set.univ, fun hV ↦ ?_⟩
  have hle := hV.measure_le 1
  rw [fairCoinMeasure_univ, pow_one] at hle
  norm_num at hle

/-- No sequence `X : ℕ → Bool` computable in `{seqOracle O}` is `O`-Martin-Löf random. -/
theorem not_isMartinLofRandomIn_of_computableIn {O X : ℕ → Bool}
    (hX : ComputableIn {seqOracle O} X) : ¬ IsMartinLofRandomIn O X := by
  let V : ℕ → Set (ℕ → Bool) := fun m ↦ PiNat.wordCylinder (prefixWord X m)
  let R : ℕ × List Bool → Prop := fun p ↦ p.2 = prefixWord X p.1
  have hpred : ComputablePredIn {seqOracle O} R :=
    computablePredIn_iff.mpr ⟨fun p ↦ decide (p.2 = prefixWord X p.1),
      Primrec.eq.decide.computableIn.comp
        (ComputableIn.snd.pair ((computableIn_prefixWord hX).comp ComputableIn.fst)),
      fun _ ↦ decide_eq_true_iff.symm⟩
  have hV : IsMartinLofTestIn O V := by
    refine isMartinLofTestIn_iff.mpr ⟨isUniformCEOpenSeqIn_iff.mpr ⟨R, hpred.rePredIn, fun m ↦ ?_⟩,
      fun m ↦ by simp [V]⟩
    ext Y; simp [V, R, mem_wordCylinder_iff_prefixWord]
  exact not_isMartinLofRandomIn_iff.mpr ⟨V, hV, Set.mem_iInter.mpr fun m ↦ by simp [V]⟩

/-- No oracle `O : ℕ → Bool` is Martin-Löf random relative to itself. -/
theorem not_isMartinLofRandomIn_self (O : ℕ → Bool) : ¬ IsMartinLofRandomIn O O :=
  not_isMartinLofRandomIn_of_computableIn (computableIn_self O)

/-- Non-tautology witness: for every oracle `O`, there exists a sequence not `O`-Martin-Löf
random. -/
theorem exists_not_isMartinLofRandomIn (O : ℕ → Bool) :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandomIn O X :=
  ⟨O, not_isMartinLofRandomIn_self O⟩

/-- Strict separation between unrelativized and relativized Martin-Löf randomness: there exist
`O` and `X` such that `X` is Martin-Löf random yet not `O`-Martin-Löf random. -/
theorem exists_isMartinLofRandom_and_not_isMartinLofRandomIn :
    ∃ O X : ℕ → Bool, IsMartinLofRandom X ∧ ¬ IsMartinLofRandomIn O X :=
  let ⟨O, hO⟩ := exists_isMartinLofRandom; ⟨O, O, hO, not_isMartinLofRandomIn_self O⟩

end RelativizedMartinLof


section BiImmuneSet

/-- A set `S : Set ℕ` is **bi-immune** if both `S` and its complement `Sᶜ` are immune. -/
@[expose] def BiImmune (S : Set ℕ) : Prop := S.Immune ∧ Sᶜ.Immune

/-- Definitional equality unfolding `PaperLib.Computability.BiImmune`. -/
lemma biImmune_def (S : Set ℕ) : BiImmune S = (S.Immune ∧ Sᶜ.Immune) := rfl

/-- Logical characterization of `PaperLib.Computability.BiImmune`. -/
@[simp, grind =] lemma biImmune_iff {S : Set ℕ} : BiImmune S ↔ S.Immune ∧ Sᶜ.Immune := Iff.rfl

/-- A bi-immune set is immune. -/
lemma BiImmune.immune {S : Set ℕ} (hS : BiImmune S) : S.Immune := hS.1

/-- The complement of a bi-immune set is immune. -/
lemma BiImmune.immune_compl {S : Set ℕ} (hS : BiImmune S) : Sᶜ.Immune := hS.2

/-- Every bi-immune set is infinite. -/
lemma BiImmune.infinite {S : Set ℕ} (hS : BiImmune S) : S.Infinite := hS.1.infinite

/-- Every bi-immune set is coinfinite (`Sᶜ.Infinite`). -/
lemma BiImmune.infinite_compl {S : Set ℕ} (hS : BiImmune S) : Sᶜ.Infinite := hS.2.infinite

/-- Characterization of `PaperLib.Computability.BiImmune` in terms of infinite computable subsets:
`S` and `Sᶜ` are
both infinite and neither contains any infinite computable subset. -/
theorem biImmune_iff_forall_computablePred {S : Set ℕ} :
    BiImmune S ↔
      S.Infinite ∧ Sᶜ.Infinite ∧
        (∀ C : Set ℕ, ComputablePred (· ∈ C) → C.Infinite → ¬C ⊆ S) ∧
        (∀ C : Set ℕ, ComputablePred (· ∈ C) → C.Infinite → ¬C ⊆ Sᶜ) := by
  rw [biImmune_iff, Set.immune_iff_forall_computablePred, Set.immune_iff_forall_computablePred]
  tauto

/-- No bi-immune set is computable. -/
theorem BiImmune.not_computablePred {S : Set ℕ} (hS : BiImmune S) :
    ¬ ComputablePred (· ∈ S) :=
  fun h ↦ hS.1.not_rePred h.to_re

/-- The complement of a bi-immune set is bi-immune. -/
theorem BiImmune.compl {S : Set ℕ} (hS : BiImmune S) : BiImmune Sᶜ := by
  refine ⟨hS.2, ?_⟩
  rw [compl_compl]
  exact hS.1

/-- Bi-immunity is invariant under taking complements. -/
theorem biImmune_compl_iff {S : Set ℕ} : BiImmune Sᶜ ↔ BiImmune S :=
  ⟨fun h ↦ by simpa using h.compl, BiImmune.compl⟩

/-- Non-tautology witness: the empty set `∅` is not bi-immune. -/
theorem not_biImmune_empty : ¬ BiImmune (∅ : Set ℕ) := fun h ↦ by
  simpa using h.infinite

/-- Non-tautology witness: there exists a set of natural numbers that is not bi-immune. -/
theorem exists_not_biImmune : ∃ S : Set ℕ, ¬ BiImmune S :=
  ⟨∅, not_biImmune_empty⟩

end BiImmuneSet

section BiImmunity

/-- Strict upper bound `max_{(i, b) ∈ cs} (i + 1)` on the coordinates constrained by
`cs : List (ℕ × Bool)`. -/
@[expose] def constraintBound (cs : List (ℕ × Bool)) : ℕ :=
  cs.foldl (fun acc p ↦ max acc (p.1 + 1)) 0

/-- Definitional equality unfolding `PaperLib.Computability.constraintBound`. -/
lemma constraintBound_def (cs : List (ℕ × Bool)) :
    constraintBound cs = cs.foldl (fun acc p ↦ max acc (p.1 + 1)) 0 := rfl

private lemma le_foldl_constraintBound (cs : List (ℕ × Bool)) (init : ℕ) :
    init ≤ cs.foldl (fun acc p ↦ max acc (p.1 + 1)) init ∧
      ∀ p ∈ cs, p.1 + 1 ≤ cs.foldl (fun acc q ↦ max acc (q.1 + 1)) init := by
  induction cs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨hinit, hmem⟩ := ih (max init (hd.1 + 1))
    refine ⟨(le_max_left init _).trans hinit, fun p hp ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | htl
    · exact (le_max_right init _).trans hinit
    · exact hmem p htl

/-- Every pair `p ∈ cs` satisfies `p.1 + 1 ≤ constraintBound cs`. -/
lemma le_constraintBound_of_mem {cs : List (ℕ × Bool)} {p : ℕ × Bool} (hp : p ∈ cs) :
    p.1 + 1 ≤ constraintBound cs :=
  (le_foldl_constraintBound cs 0).2 p hp

/-- `PaperLib.Computability.constraintBound` is primitive recursive. -/
theorem primrec_constraintBound : Primrec constraintBound := by
  have hstep : Primrec (fun q : List (ℕ × Bool) × (ℕ × (ℕ × Bool)) ↦
      max q.2.1 (q.2.2.1 + 1)) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep.to₂

/-- Duplicate-free list of all binary words of length `constraintBound cs` matching every
coordinate-bit constraint `(i, b) ∈ cs`. -/
@[expose] def constrainedWords (cs : List (ℕ × Bool)) : List (List Bool) :=
  (wordsOfLength (constraintBound cs)).filter
    (fun τ ↦ cs.all (fun p ↦ decide (τ[p.1]? = some p.2)))

/-- Definitional equality unfolding `PaperLib.Computability.constrainedWords`. -/
lemma constrainedWords_def (cs : List (ℕ × Bool)) :
    constrainedWords cs =
      (wordsOfLength (constraintBound cs)).filter
        (fun τ ↦ cs.all (fun p ↦ decide (τ[p.1]? = some p.2))) := rfl

/-- Membership characterization for `PaperLib.Computability.constrainedWords cs`. -/
@[grind =] lemma mem_constrainedWords_iff {cs : List (ℕ × Bool)} {τ : List Bool} :
    τ ∈ constrainedWords cs ↔ τ.length = constraintBound cs ∧ ∀ p ∈ cs, τ[p.1]? = some p.2 := by
  simp [constrainedWords]

/-- `PaperLib.Computability.constrainedWords` is primitive recursive. -/
theorem primrec_constrainedWords : Primrec constrainedWords := by
  have hR₀ : PrimrecRel (fun (p : ℕ × Bool) (τ : List Bool) ↦ τ[p.1]? = some p.2) :=
    Primrec.eq.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.fst))
  have hR : PrimrecRel (fun (τ : List Bool) (cs : List (ℕ × Bool)) ↦
      ∀ p ∈ cs, τ[p.1]? = some p.2) :=
    (PrimrecRel.forall_mem_list hR₀).comp Primrec.snd Primrec.fst
  refine (hR.listFilter.comp
    (primrec_wordsOfLength.comp primrec_constraintBound) Primrec.id).of_eq fun cs ↦ ?_
  exact List.filter_congr fun τ _ ↦ Bool.eq_iff_iff.mpr (by simp)

/-- For every `cs : List (ℕ × Bool)`, `constrainedWords cs` has no duplicate elements. -/
theorem nodup_constrainedWords (cs : List (ℕ × Bool)) : (constrainedWords cs).Nodup :=
  (nodup_wordsOfLength _).filter _

/-- Every word in `constrainedWords cs` has length `constraintBound cs`. -/
lemma length_mem_constrainedWords {cs : List (ℕ × Bool)} {τ : List Bool}
    (hτ : τ ∈ constrainedWords cs) : τ.length = constraintBound cs :=
  (mem_constrainedWords_iff.mp hτ).1

/-- The set of words in `constrainedWords cs` is prefix-free. -/
theorem isPrefixFree_constrainedWords (cs : List (ℕ × Bool)) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ constrainedWords cs} :=
  InformationTheory.IsPrefixFree.of_length_eq _ fun _ h ↦ length_mem_constrainedWords h

/-- The union of prefix cylinders over `constrainedWords cs` equals
`{Y | ∀ p ∈ cs, Y p.1 = p.2}`. -/
theorem biUnion_constrainedWords_wordCylinder (cs : List (ℕ × Bool)) :
    (⋃ τ ∈ constrainedWords cs, PiNat.wordCylinder τ) =
      {Y : ℕ → Bool | ∀ p ∈ cs, Y p.1 = p.2} := by
  ext Y
  simp only [Set.mem_iUnion, exists_prop, mem_constrainedWords_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨τ, ⟨hτlen, hτcs⟩, hYτ⟩ p hp ↦ ?_, fun hY ↦ ?_⟩
  · have hlt : p.1 < τ.length := hτlen ▸ le_constraintBound_of_mem hp
    have hget : τ[p.1] = p.2 := List.getElem?_eq_some_iff.mp (hτcs p hp) |>.2
    rw [← hget]
    exact PiNat.mem_wordCylinder_iff.mp hYτ p.1 hlt
  · refine ⟨prefixWord Y (constraintBound cs), ⟨length_prefixWord _ _, fun p hp ↦ ?_⟩,
      prefixWord_self_mem_wordCylinder _ _⟩
    have hlt : p.1 < (prefixWord Y (constraintBound cs)).length := by
      rw [length_prefixWord]
      exact le_constraintBound_of_mem hp
    rw [List.getElem?_eq_some_iff]
    exact ⟨hlt, by rw [getElem_prefixWord, hY p hp]⟩

private lemma lookup_eq_some_iff_of_nodup {cs : List (ℕ × Bool)}
    (hnodup : (cs.map Prod.fst).Nodup) (i : ℕ) (b : Bool) :
    cs.lookup i = some b ↔ (i, b) ∈ cs := by
  induction cs with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨j, c⟩ := hd
    rw [List.map_cons, List.nodup_cons] at hnodup
    have hnot : ∀ b' : Bool, (j, b') ∉ tl := fun b' hb' ↦
      hnodup.1 (List.mem_map.mpr ⟨(j, b'), hb', rfl⟩)
    dsimp only [List.lookup]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      exact ⟨fun h ↦ Or.inl h.symm, fun h ↦ h.elim Eq.symm fun hmem ↦ absurd hmem (hnot b)⟩
    · have hbeq : (i == j) = false := beq_false_of_ne hij
      simp only [hbeq, ih hnodup.2, List.mem_cons, Prod.mk.injEq, hij, false_and, false_or]

/-- When `(cs.map Prod.fst).Nodup`, the cylinder union over `constrainedWords cs` has fair-coin
measure `2⁻¹ ^ cs.length`. -/
theorem fairCoinMeasure_biUnion_constrainedWords {cs : List (ℕ × Bool)}
    (hnodup : (cs.map Prod.fst).Nodup) :
    fairCoinMeasure (⋃ τ ∈ constrainedWords cs, PiNat.wordCylinder τ) =
      (2 : ℝ≥0∞)⁻¹ ^ cs.length := by
  classical
  let I : Finset ℕ := (cs.map Prod.fst).toFinset
  let t : ℕ → Set Bool := fun i ↦ match cs.lookup i with
    | some b => {b}
    | none => Set.univ
  have hpi : (⋃ τ ∈ constrainedWords cs, PiNat.wordCylinder τ) = Set.pi (I : Set ℕ) t := by
    rw [biUnion_constrainedWords_wordCylinder]
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, I, List.mem_toFinset]
    refine ⟨fun hY i hi ↦ ?_, fun hY ⟨i, b⟩ hib ↦ ?_⟩
    · rcases List.mem_map.mp hi with ⟨⟨i', b⟩, hib, rfl⟩
      have hlu : cs.lookup i' = some b := (lookup_eq_some_iff_of_nodup hnodup i' b).mpr hib
      simp [t, hlu, hY (i', b) hib]
    · have hiI : i ∈ cs.map Prod.fst := List.mem_map.mpr ⟨(i, b), hib, rfl⟩
      have hlu : cs.lookup i = some b := (lookup_eq_some_iff_of_nodup hnodup i b).mpr hib
      have hmem := hY i hiI
      simpa [t, hlu] using hmem
  rw [hpi, fairCoinMeasure_def, MeasureTheory.Measure.infinitePi_pi]
  · have hprod : (∏ i ∈ I, fairCoinBitMeasure (t i)) = ∏ _i ∈ I, (2 : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨⟨j, b⟩, hjb, rfl⟩
      have hlu : cs.lookup j = some b := (lookup_eq_some_iff_of_nodup hnodup j b).mpr hjb
      simp [t, hlu]
    have hcard : I.card = cs.length := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnodup]
    rw [hprod, Finset.prod_const, hcard]
  · exact fun _ _ ↦ MeasurableSet.of_discrete

private lemma computablePred_of_finite {S : Set ℕ} (hS : S.Finite) : ComputablePred (· ∈ S) := by
  classical
  obtain ⟨s, hs⟩ := hS.exists_finset_coe
  have hmem : PrimrecPred (fun p : List ℕ × ℕ ↦ p.2 ∈ p.1) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.fst Primrec.snd).of_eq fun _ ↦ by simp
  refine (hmem.comp ((Primrec.const s.toList).pair Primrec.id)).computablePred.of_eq fun x ↦ ?_
  change x ∈ s.toList ↔ x ∈ S
  rw [Finset.mem_toList, ← Finset.mem_coe, hs]

/-- Every Martin-Löf random sequence `X : ℕ → Bool` encodes an infinite set `seqToSet X`. -/
theorem IsMartinLofRandom.infinite_seqToSet {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    (seqToSet X).Infinite := by
  by_contra hnot
  exact not_isMartinLofRandom_of_computable
    (computablePred_mem_seqToSet_iff.mp (computablePred_of_finite (Set.not_infinite.mp hnot))) hX

/-- Every Martin-Löf random sequence `X : ℕ → Bool` encodes a coinfinite set `seqToSet X`. -/
theorem IsMartinLofRandom.infinite_compl_seqToSet {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    (seqToSet X)ᶜ.Infinite := by
  by_contra hnot
  have hpred : ComputablePred (· ∈ seqToSet X) :=
    ((computablePred_of_finite (Set.not_infinite.mp hnot)).not).of_eq fun _ ↦ not_not
  exact not_isMartinLofRandom_of_computable (computablePred_mem_seqToSet_iff.mp hpred) hX

private lemma not_subset_const_of_isMartinLofRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X)
    {C : Set ℕ} (hC : ComputablePred (· ∈ C)) (hCinf : C.Infinite) (b : Bool)
    (hsub : ∀ n ∈ C, X n = b) : False := by
  let f : ℕ → ℕ := Nat.nth (· ∈ C)
  have hfComp : Computable f := hCinf.computablePred_iff_computable_nth.mp hC
  have hCinf' : (Set.ofPred (· ∈ C)).Infinite := hCinf
  have hfMono : StrictMono f := Nat.nth_strictMono hCinf'
  have hfMem : ∀ i : ℕ, f i ∈ C := fun i ↦ Nat.nth_mem_of_infinite hCinf' i
  let cs : ℕ → List (ℕ × Bool) := fun m ↦
    Nat.rec (motive := fun _ ↦ List (ℕ × Bool)) [] (fun i acc ↦ acc ++ [(f i, b)]) m
  have hcsEq : ∀ m : ℕ, cs m = (List.range m).map (fun i ↦ (f i, b)) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => simp [cs, ih, List.range_succ]
  have hcsComp : Computable cs := by
    have hstep : Computable₂ (fun (_ : ℕ) (q : ℕ × List (ℕ × Bool)) ↦
        q.2 ++ [(f q.1, b)]) :=
      Primrec.list_concat.to_comp.comp
        (Computable.snd.comp Computable.snd)
        ((hfComp.comp (Computable.fst.comp Computable.snd)).pair (Computable.const b))
    exact Computable.nat_rec Computable.id (Computable.const []) hstep
  let V : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ τ ∈ constrainedWords (cs m), PiNat.wordCylinder τ
  let R : ℕ × List Bool → Prop := fun p ↦ p.2 ∈ constrainedWords (cs p.1)
  have hmemPred : PrimrecPred (fun q : List (List Bool) × List Bool ↦ q.2 ∈ q.1) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.fst Primrec.snd).of_eq fun _ ↦ by simp
  have hRcomp : ComputablePred R :=
    Computable.computablePred <|
      hmemPred.decide.to_comp.comp
        ((primrec_constrainedWords.to_comp.comp (hcsComp.comp Computable.fst)).pair
          Computable.snd)
  have hVtest : IsMartinLofTest V := by
    refine isMartinLofTest_iff.mpr ⟨isUniformCEOpenSeq_iff.mpr ⟨R, hRcomp.to_re, fun _ ↦ rfl⟩,
      fun m ↦ ?_⟩
    have hnodup : ((cs m).map Prod.fst).Nodup := by
      rw [hcsEq m, List.map_map]
      exact List.Nodup.map hfMono.injective List.nodup_range
    rw [fairCoinMeasure_biUnion_constrainedWords hnodup, hcsEq m, List.length_map,
      List.length_range]
  refine isMartinLofRandom_iff.mp hX V hVtest (Set.mem_iInter.mpr fun m ↦ ?_)
  dsimp only [V]
  rw [biUnion_constrainedWords_wordCylinder, Set.mem_ofPred_eq]
  rintro ⟨i, c⟩ hic
  rw [hcsEq m, List.mem_map] at hic
  rcases hic with ⟨j, _, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  exact hsub (f j) (hfMem j)

/-- **Bi-immunity of Martin-Löf random sequences**: for every Martin-Löf random sequence
`X : ℕ → Bool`, the set `seqToSet X = {n | X n = true}` is bi-immune. -/
theorem IsMartinLofRandom.biImmune {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    BiImmune (seqToSet X) := by
  refine biImmune_iff_forall_computablePred.mpr
    ⟨IsMartinLofRandom.infinite_seqToSet hX, IsMartinLofRandom.infinite_compl_seqToSet hX,
      fun C hC hCinf hsub ↦ ?_,
      fun C hC hCinf hsub ↦ ?_⟩
  · exact not_subset_const_of_isMartinLofRandom hX hC hCinf true fun n hn ↦
      mem_seqToSet.mp (hsub hn)
  · exact not_subset_const_of_isMartinLofRandom hX hC hCinf false fun n hn ↦
      Bool.eq_false_iff.mpr (mt mem_seqToSet.mpr (hsub hn))

end BiImmunity


section BiImmuneSet

/-- Existence witness: there exists a bi-immune set of natural numbers. -/
theorem exists_biImmune : ∃ S : Set ℕ, BiImmune S :=
  let ⟨X, hX⟩ := _root_.Computability.exists_isMartinLofRandom
  ⟨PaperLib.Computability.seqToSet X, IsMartinLofRandom.biImmune hX⟩

end BiImmuneSet

section PullbackAndXor

/-- Finite list of coordinate-bit constraints `(h i, σ[i])` for `i < σ.length`. -/
@[expose] def pullbackConstraints (h : ℕ → ℕ) (σ : List Bool) : List (ℕ × Bool) :=
  Nat.rec (motive := fun _ ↦ List (ℕ × Bool)) []
    (fun i acc ↦ acc ++ [(h i, σ[i]?.getD false)]) σ.length

/-- Definitional equality unfolding `PaperLib.Computability.pullbackConstraints`. -/
lemma pullbackConstraints_def (h : ℕ → ℕ) (σ : List Bool) :
    pullbackConstraints h σ =
      Nat.rec (motive := fun _ ↦ List (ℕ × Bool)) []
        (fun i acc ↦ acc ++ [(h i, σ[i]?.getD false)]) σ.length := rfl

private lemma pullbackConstraints_eq_ofFn (h : ℕ → ℕ) (σ : List Bool) :
    pullbackConstraints h σ = List.ofFn fun i : Fin σ.length ↦ (h i.1, σ[i.1]) := by
  have hrec : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ List (ℕ × Bool)) []
        (fun i acc ↦ acc ++ [(h i, σ[i]?.getD false)]) k =
        List.ofFn fun i : Fin k ↦ (h i.1, σ[i.1]?.getD false) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      dsimp only
      rw [ih, List.ofFn_succ']
      simp
  rw [pullbackConstraints_def, hrec]
  congr 1
  funext i
  simp

/-- The length of `pullbackConstraints h σ` equals `σ.length`. -/
@[simp, grind =] lemma length_pullbackConstraints (h : ℕ → ℕ) (σ : List Bool) :
    (pullbackConstraints h σ).length = σ.length := by
  rw [pullbackConstraints_eq_ofFn, List.length_ofFn]

/-- Membership characterization for `PaperLib.Computability.pullbackConstraints h σ`. -/
@[grind =] lemma mem_pullbackConstraints_iff {h : ℕ → ℕ} {σ : List Bool} {p : ℕ × Bool} :
    p ∈ pullbackConstraints h σ ↔ ∃ (i : ℕ) (hi : i < σ.length), p = (h i, σ[i]) := by
  rw [pullbackConstraints_eq_ofFn, List.mem_ofFn]
  exact ⟨fun ⟨⟨i, hi⟩, hEq⟩ ↦ ⟨i, hi, hEq.symm⟩, fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, hi⟩, hEq.symm⟩⟩

/-- When `h` is injective, the constrained coordinates `(pullbackConstraints h σ).map Prod.fst`
are duplicate-free. -/
lemma nodup_map_fst_pullbackConstraints {h : ℕ → ℕ} (hinj : Function.Injective h)
    (σ : List Bool) : ((pullbackConstraints h σ).map Prod.fst).Nodup := by
  rw [pullbackConstraints_eq_ofFn, List.map_ofFn]
  exact List.nodup_ofFn.mpr fun i j hij ↦ Fin.ext (hinj hij)

/-- When `h` is injective, `σ.length ≤ constraintBound (pullbackConstraints h σ)`. -/
theorem length_le_constraintBound_pullbackConstraints {h : ℕ → ℕ} (hinj : Function.Injective h)
    (σ : List Bool) : σ.length ≤ constraintBound (pullbackConstraints h σ) := by
  have hnodup := nodup_map_fst_pullbackConstraints hinj σ
  have hsub : ((pullbackConstraints h σ).map Prod.fst).toFinset ⊆
      Finset.range (constraintBound (pullbackConstraints h σ)) := by
    intro x hx
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact Finset.mem_range.mpr (le_constraintBound_of_mem hp)
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnodup, List.length_map, length_pullbackConstraints,
    Finset.card_range] at hcard

/-- If `h : ℕ → ℕ` is computable, then `pullbackConstraints h` is computable. -/
theorem computable_pullbackConstraints {h : ℕ → ℕ} (hh : Computable h) :
    Computable (pullbackConstraints h) := by
  have hstep : Computable₂ (fun (σ : List Bool) (q : ℕ × List (ℕ × Bool)) ↦
      q.2 ++ [(h q.1, σ[q.1]?.getD false)]) :=
    Primrec.list_concat.to_comp.comp
      (Computable.snd.comp Computable.snd)
      ((hh.comp (Computable.fst.comp Computable.snd)).pair
        (Primrec.option_getD_default.to_comp.comp
          (Primrec.list_getElem?.to_comp.comp
            Computable.fst (Computable.fst.comp Computable.snd))))
  exact Computable.nat_rec Primrec.list_length.to_comp (Computable.const []) hstep

/-- Duplicate-free prefix-free list of binary words of length
`constraintBound (pullbackConstraints h σ)` whose cylinders partition
`{Y : ℕ → Bool | Y ∘ h ∈ PiNat.wordCylinder σ}`. -/
@[expose] def pullbackWords (h : ℕ → ℕ) (σ : List Bool) : List (List Bool) :=
  constrainedWords (pullbackConstraints h σ)

/-- Definitional equality unfolding `PaperLib.Computability.pullbackWords`. -/
lemma pullbackWords_def (h : ℕ → ℕ) (σ : List Bool) :
    pullbackWords h σ = constrainedWords (pullbackConstraints h σ) := rfl

/-- Membership characterization for `PaperLib.Computability.pullbackWords h σ`. -/
@[grind =] lemma mem_pullbackWords_iff {h : ℕ → ℕ} {σ τ : List Bool} :
    τ ∈ pullbackWords h σ ↔
      τ.length = constraintBound (pullbackConstraints h σ) ∧
        ∀ (i : ℕ) (hi : i < σ.length), τ[h i]? = some σ[i] := by
  rw [pullbackWords_def, mem_constrainedWords_iff]
  refine and_congr_right fun _ ↦ ⟨fun H i hi ↦ H _ (mem_pullbackConstraints_iff.mpr ⟨i, hi, rfl⟩),
    fun H p hp ↦ ?_⟩
  rcases mem_pullbackConstraints_iff.mp hp with ⟨i, hi, rfl⟩
  exact H i hi

/-- For every `h` and `σ`, `pullbackWords h σ` has no duplicate elements. -/
theorem nodup_pullbackWords (h : ℕ → ℕ) (σ : List Bool) : (pullbackWords h σ).Nodup :=
  nodup_constrainedWords _

/-- The set of words in `pullbackWords h σ` is prefix-free. -/
theorem isPrefixFree_pullbackWords (h : ℕ → ℕ) (σ : List Bool) :
    InformationTheory.IsPrefixFree {τ : List Bool | τ ∈ pullbackWords h σ} :=
  isPrefixFree_constrainedWords _

/-- The union of prefix cylinders over `pullbackWords h σ` equals
`{Y : ℕ → Bool | Y ∘ h ∈ PiNat.wordCylinder σ}`. -/
theorem biUnion_pullbackWords_wordCylinder (h : ℕ → ℕ) (σ : List Bool) :
    (⋃ τ ∈ pullbackWords h σ, PiNat.wordCylinder τ) =
      {Y : ℕ → Bool | Y ∘ h ∈ PiNat.wordCylinder σ} := by
  rw [pullbackWords_def, biUnion_constrainedWords_wordCylinder]
  ext Y
  simp only [Set.mem_ofPred_eq, PiNat.mem_wordCylinder_iff, Function.comp_apply]
  refine ⟨fun H i hi ↦ H _ (mem_pullbackConstraints_iff.mpr ⟨i, hi, rfl⟩), fun H p hp ↦ ?_⟩
  rcases mem_pullbackConstraints_iff.mp hp with ⟨i, hi, rfl⟩
  exact H i hi

/-- When `h` is injective, the cylinder union over `pullbackWords h σ` has fair-coin measure
`2⁻¹ ^ σ.length`. -/
theorem fairCoinMeasure_biUnion_pullbackWords {h : ℕ → ℕ} (hinj : Function.Injective h)
    (σ : List Bool) :
    fairCoinMeasure (⋃ τ ∈ pullbackWords h σ, PiNat.wordCylinder τ) =
      (2 : ℝ≥0∞)⁻¹ ^ σ.length := by
  rw [pullbackWords_def, fairCoinMeasure_biUnion_constrainedWords
    (nodup_map_fst_pullbackConstraints hinj σ), length_pullbackConstraints]

/-- If `h : ℕ → ℕ` is computable, then `pullbackWords h` is computable. -/
theorem computable_pullbackWords {h : ℕ → ℕ} (hh : Computable h) :
    Computable (pullbackWords h) :=
  primrec_constrainedWords.to_comp.comp (computable_pullbackConstraints hh)

/-- Precomposition `Y ↦ Y ∘ h` with an injective function `h : ℕ → ℕ` preserves
`fairCoinMeasure`. -/
theorem measurePreserving_comp_injective {h : ℕ → ℕ} (hinj : Function.Injective h) :
    MeasureTheory.MeasurePreserving
      (fun Y : ℕ → Bool ↦ Y ∘ h) fairCoinMeasure fairCoinMeasure := by
  have hmeas : Measurable (fun Y : ℕ → Bool ↦ Y ∘ h) :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (h n)
  refine ⟨hmeas, ?_⟩
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure) fun s t _ ↦ ?_
  classical
  rw [← fairCoinMeasure_def, MeasureTheory.Measure.map_apply hmeas
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  let u : ℕ → Set Bool := fun j ↦ ⋂ (i ∈ s) (_ : h i = j), t i
  have hu : ∀ i ∈ s, u (h i) = t i := fun i hi ↦ by
    ext b
    simp only [u, Set.mem_iInter]
    exact ⟨fun H ↦ H i hi rfl, fun hb i' _ heq ↦ (hinj heq) ▸ hb⟩
  have hpre : (fun Y : ℕ → Bool ↦ Y ∘ h) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi ((s.image h : Finset ℕ) : Set ℕ) u := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      Function.comp_apply]
    refine ⟨fun H j ⟨i, hi, hij⟩ ↦ hij ▸ (hu i hi).symm ▸ H i hi, fun H i hi ↦ ?_⟩
    have hmem := H (h i) ⟨i, hi, rfl⟩
    rwa [hu i hi] at hmem
  rw [hpre, fairCoinMeasure_def,
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_image (fun i₁ _ i₂ _ heq ↦ hinj heq)]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hu i hi]

private lemma rePred_exists_pullbackWords {h : ℕ → ℕ} (hh : Computable h)
    {R : ℕ × List Bool → Prop} (hR : REPred R) :
    REPred (fun p : ℕ × List Bool ↦ ∃ σ : List Bool, R (p.1, σ) ∧ p.2 ∈ pullbackWords h σ) := by
  let decW : ℕ → List Bool := fun k ↦ (Encodable.decode (α := List Bool) k).getD []
  have hdecW : Primrec decW := Primrec.option_getD_default.comp Primrec.decode
  have hdec : Primrec (fun z : ℕ ↦ (z.unpair.1, decW z.unpair.2)) :=
    (Primrec.fst.comp Primrec.unpair).pair (hdecW.comp (Primrec.snd.comp Primrec.unpair))
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp (hR.comp hdec.to_comp)
  let P (p : ℕ × List Bool) (n : ℕ) : Prop :=
    (c.evaln n.unpair.1 (Nat.pair p.1 n.unpair.2)).isSome = true ∧
      p.2 ∈ pullbackWords h (decW n.unpair.2)
  have hP₁ : ComputablePred (fun q : (ℕ × List Bool) × ℕ ↦
      (c.evaln q.2.unpair.1 (Nat.pair q.1.1 q.2.unpair.2)).isSome = true) :=
    (Primrec.eq.comp
      (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))))
      (Primrec.const true)).computablePred
  have hmemList : PrimrecPred (fun q : List (List Bool) × List Bool ↦ q.2 ∈ q.1) :=
    ((PrimrecRel.exists_mem_list Primrec.eq).comp Primrec.fst Primrec.snd).of_eq fun _ ↦ by simp
  have hP₂ : ComputablePred (fun q : (ℕ × List Bool) × ℕ ↦
      q.1.2 ∈ pullbackWords h (decW q.2.unpair.2)) :=
    ComputablePred.computable_iff.mpr
      ⟨_, hmemList.decide.to_comp.comp
        (((computable_pullbackWords hh).comp
          (hdecW.to_comp.comp
            ((Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd))).pair
          (Computable.snd.comp Computable.fst)),
        funext fun _ ↦ propext decide_eq_true_iff.symm⟩
  refine (ComputablePred.rePred_exists (p := P) (hP₁.and hP₂)).of_eq fun ⟨m, τ⟩ ↦ ?_
  refine ⟨fun ⟨n, hev, hτ⟩ ↦ ?_, fun ⟨σ, hRσ, hτ⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hev
    have hdom : (c.eval (Nat.pair m n.unpair.2)).Dom :=
      Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    have hR' := (hc (Nat.pair m n.unpair.2)).mpr hdom
    rw [Nat.unpair_pair] at hR'
    exact ⟨decW n.unpair.2, hR', hτ⟩
  · have hdecσ : decW (Encodable.encode σ) = σ := by simp [decW]
    have hR' : R ((Nat.pair m (Encodable.encode σ)).unpair.1,
        decW (Nat.pair m (Encodable.encode σ)).unpair.2) := by
      rw [Nat.unpair_pair, hdecσ]; exact hRσ
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc (Nat.pair m (Encodable.encode σ))).mp hR')
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨Nat.pair t (Encodable.encode σ), ?_⟩
    dsimp only [P]
    rw [Nat.unpair_pair, ht, hdecσ]
    exact ⟨rfl, hτ⟩

/-- **Pullback invariance under computable injections**: if `X : ℕ → Bool` is Martin-Löf random
and `h : ℕ → ℕ` is computable and injective, then `X ∘ h` is Martin-Löf random. -/
theorem IsMartinLofRandom.comp_injective {X : ℕ → Bool} {h : ℕ → ℕ}
    (hX : IsMartinLofRandom X) (hh : Computable h) (hinj : Function.Injective h) :
    IsMartinLofRandom (X ∘ h) := by
  by_contra hnot
  obtain ⟨V, hV, hmem⟩ := not_isMartinLofRandom_iff.mp hnot
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  let W : ℕ → Set (ℕ → Bool) := fun m ↦ (fun Y : ℕ → Bool ↦ Y ∘ h) ⁻¹' V m
  have hWce : IsUniformCEOpenSeq W := by
    refine isUniformCEOpenSeq_iff.mpr ⟨_, rePred_exists_pullbackWords hh hR, fun m ↦ ?_⟩
    ext Y
    simp only [W, Set.mem_preimage, hVEq m, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨σ, hRσ, hYσ⟩ ↦ ?_, fun ⟨τ, ⟨σ, hRσ, hτ⟩, hYτ⟩ ↦ ?_⟩
    · have hmemPull : Y ∈ ⋃ τ ∈ pullbackWords h σ, PiNat.wordCylinder τ := by
        rw [biUnion_pullbackWords_wordCylinder]; exact hYσ
      rcases Set.mem_iUnion₂.mp hmemPull with ⟨τ, hτ, hYτ⟩
      exact ⟨τ, ⟨σ, hRσ, hτ⟩, hYτ⟩
    · refine ⟨σ, hRσ, ?_⟩
      have hmemPull : Y ∈ ⋃ τ' ∈ pullbackWords h σ, PiNat.wordCylinder τ' :=
        Set.mem_iUnion₂.mpr ⟨τ, hτ, hYτ⟩
      rwa [biUnion_pullbackWords_wordCylinder] at hmemPull
  have hWmeas : ∀ m : ℕ, fairCoinMeasure (W m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    rw [(measurePreserving_comp_injective hinj).measure_preimage
      (hV.measurableSet m).nullMeasurableSet]
    exact hV.measure_le m
  exact isMartinLofRandom_iff.mp hX W (isMartinLofTest_iff.mpr ⟨hWce, hWmeas⟩)
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem m)

/-- Bitwise XOR of a finite binary word `σ` with an initial segment of `c : ℕ → Bool`. -/
@[expose] def xorWord (c : ℕ → Bool) (σ : List Bool) : List Bool :=
  List.ofFn fun i : Fin σ.length ↦ xor (c i.1) σ[i.1]

/-- Definitional equality unfolding `PaperLib.Computability.xorWord`. -/
lemma xorWord_def (c : ℕ → Bool) (σ : List Bool) :
    xorWord c σ = List.ofFn fun i : Fin σ.length ↦ xor (c i.1) σ[i.1] := rfl

/-- `PaperLib.Computability.xorWord c σ` preserves word length. -/
@[simp, grind =] lemma length_xorWord (c : ℕ → Bool) (σ : List Bool) :
    (xorWord c σ).length = σ.length := by
  rw [xorWord_def, List.length_ofFn]

/-- Coordinate access on `PaperLib.Computability.xorWord c σ`. -/
@[simp, grind =] lemma getElem_xorWord (c : ℕ → Bool) (σ : List Bool) {i : ℕ}
    (hi : i < (xorWord c σ).length) :
    (xorWord c σ)[i] = xor (c i) (σ[i]'(length_xorWord c σ ▸ hi)) := by
  simp [xorWord_def]

/-- `PaperLib.Computability.xorWord c` is an involution on `List Bool`. -/
@[simp, grind =] lemma xorWord_xorWord (c : ℕ → Bool) (σ : List Bool) :
    xorWord c (xorWord c σ) = σ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [getElem_xorWord]
  cases c i <;> cases σ[i] <;> rfl

/-- Preimage of `PiNat.wordCylinder σ` under bitwise XOR with `c` equals
`PiNat.wordCylinder (xorWord c σ)`. -/
@[simp] lemma preimage_xor_wordCylinder (c : ℕ → Bool) (σ : List Bool) :
    (fun Y : ℕ → Bool ↦ fun n ↦ xor (c n) (Y n)) ⁻¹' PiNat.wordCylinder σ =
      PiNat.wordCylinder (xorWord c σ) := by
  ext Y
  simp only [Set.mem_preimage, PiNat.mem_wordCylinder_iff, length_xorWord]
  refine forall₂_congr fun i hi ↦ ?_
  rw [getElem_xorWord c σ (by simp [hi])]
  cases c i <;> cases Y i <;> cases σ[i] <;> decide

private lemma computable_xorWord {c : ℕ → Bool} (hc : Computable c) :
    Computable (xorWord c) := by
  have hxor : Primrec₂ xor :=
    (Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd).of_eq
      fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> rfl
  have hstep : Computable₂ (fun (σ : List Bool) (q : ℕ × List Bool) ↦
      q.2 ++ [xor (c q.1) (σ[q.1]?.getD false)]) :=
    Primrec.list_concat.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hxor.to_comp.comp
        (hc.comp (Computable.fst.comp Computable.snd))
        (Primrec.option_getD_default.to_comp.comp
          (Primrec.list_getElem?.to_comp.comp
            Computable.fst (Computable.fst.comp Computable.snd))))
  refine (Computable.nat_rec Primrec.list_length.to_comp (Computable.const []) hstep).of_eq
    fun σ ↦ ?_
  have hrec : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ List Bool) []
        (fun i acc ↦ acc ++ [xor (c i) (σ[i]?.getD false)]) k =
        List.ofFn fun i : Fin k ↦ xor (c i.1) (σ[i.1]?.getD false) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      dsimp only
      rw [ih, List.ofFn_succ']
      simp
  rw [hrec, xorWord_def]
  congr 1
  funext i
  simp

/-- Pointwise bitwise XOR with any sequence `c : ℕ → Bool` preserves
`fairCoinMeasure`. -/
theorem measurePreserving_xor (c : ℕ → Bool) :
    MeasureTheory.MeasurePreserving (fun Y : ℕ → Bool ↦ fun n ↦ xor (c n) (Y n))
      fairCoinMeasure fairCoinMeasure := by
  have hmeas : Measurable (fun Y : ℕ → Bool ↦ fun n ↦ xor (c n) (Y n)) :=
    measurable_pi_iff.mpr fun n ↦
      (Measurable.of_discrete (f := xor (c n))).comp (measurable_pi_apply n)
  refine ⟨hmeas, ?_⟩
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi (fun _ : ℕ ↦ fairCoinBitMeasure) fun s t _ ↦ ?_
  rw [← fairCoinMeasure_def, MeasureTheory.Measure.map_apply hmeas
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete)]
  have hpre : (fun Y : ℕ → Bool ↦ fun n ↦ xor (c n) (Y n)) ⁻¹' Set.pi (s : Set ℕ) t =
      Set.pi (s : Set ℕ) (fun i ↦ (xor (c i)) ⁻¹' t i) := by
    ext Y; simp
  rw [hpre, fairCoinMeasure_def,
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbit : ∀ b : Bool, fairCoinBitMeasure.map (xor b) = fairCoinBitMeasure := fun b ↦ by
    refine MeasureTheory.Measure.ext_iff_singleton.mpr fun x ↦ ?_
    rw [MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton x)]
    have hsing : (xor b) ⁻¹' {x} = {xor b x} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      cases b <;> cases x <;> cases y <;> decide
    rw [hsing, fairCoinBitMeasure_singleton, fairCoinBitMeasure_singleton]
  rw [← MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    hbit (c i)]

/-- Pointwise bitwise XOR with any computable sequence `c : ℕ → Bool` preserves Martin-Löf
randomness. -/
theorem IsMartinLofRandom.xor_computable {X c : ℕ → Bool} (hX : IsMartinLofRandom X)
    (hc : Computable c) : IsMartinLofRandom (fun n ↦ xor (c n) (X n)) := by
  by_contra hnot
  obtain ⟨V, hV, hmem⟩ := not_isMartinLofRandom_iff.mp hnot
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  let ψ : (ℕ → Bool) → (ℕ → Bool) := fun Y n ↦ xor (c n) (Y n)
  let W : ℕ → Set (ℕ → Bool) := fun m ↦ ψ ⁻¹' V m
  have hQ : REPred (fun p : ℕ × List Bool ↦ R (p.1, xorWord c p.2)) :=
    hR.comp (Computable.fst.pair ((computable_xorWord hc).comp Computable.snd))
  have hWce : IsUniformCEOpenSeq W := by
    refine isUniformCEOpenSeq_iff.mpr ⟨_, hQ, fun m ↦ ?_⟩
    ext Y
    simp only [W, ψ, Set.mem_preimage, hVEq m, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨σ, hRσ, hYσ⟩ ↦ ⟨xorWord c σ, by simpa using hRσ, ?_⟩,
      fun ⟨τ, hRτ, hYτ⟩ ↦ ⟨xorWord c τ, hRτ, ?_⟩⟩
    · have hYσ' : Y ∈ (fun Y n ↦ xor (c n) (Y n)) ⁻¹' PiNat.wordCylinder σ := hYσ
      rwa [preimage_xor_wordCylinder] at hYσ'
    · have hYτ' : Y ∈ (fun Y n ↦ xor (c n) (Y n)) ⁻¹' PiNat.wordCylinder (xorWord c τ) := by
        rw [preimage_xor_wordCylinder, xorWord_xorWord]
        exact hYτ
      exact hYτ'
  have hWmeas : ∀ m : ℕ, fairCoinMeasure (W m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := fun m ↦ by
    rw [(measurePreserving_xor c).measure_preimage (hV.measurableSet m).nullMeasurableSet]
    exact hV.measure_le m
  exact isMartinLofRandom_iff.mp hX W (isMartinLofTest_iff.mpr ⟨hWce, hWmeas⟩)
    (Set.mem_iInter.mpr fun m ↦ Set.mem_iInter.mp hmem m)

/-- Pointwise bitwise XOR with any computable sequence `c : ℕ → Bool` preserves Martin-Löf
randomness in both directions. -/
theorem isMartinLofRandom_xor_computable_iff {X c : ℕ → Bool} (hc : Computable c) :
    IsMartinLofRandom (fun n ↦ xor (c n) (X n)) ↔ IsMartinLofRandom X := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsMartinLofRandom.xor_computable h hc⟩
  have hinv : (fun n ↦ xor (c n) (xor (c n) (X n))) = X := by
    ext n; cases c n <;> cases X n <;> rfl
  simpa [hinv] using IsMartinLofRandom.xor_computable h hc

end PullbackAndXor

end PaperLib.Computability

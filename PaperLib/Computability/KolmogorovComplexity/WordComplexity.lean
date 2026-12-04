module

public import PaperLib.Computability.KolmogorovComplexity.Invariance
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Computability.KolmogorovComplexity.UpperBound
import Mathlib.Computability.Halting

/-!
# Multi-Alphabet Prefix-Free Machines and Word Complexity

This module develops prefix-free Turing machines with binary program words in `List Bool` and
outputs in an arbitrary countable primitive-recursively codable domain `α` (`[Primcodable α]`,
which in Mathlib includes `ℕ`, `Bool`, `Fin m` for all `m : ℕ` via `Primcodable.fin`, products, and
word monoids `List α`), together with universal prefix-free Kolmogorov complexity, computable map
invariance, word concatenation subadditivity, and the sharp base-$m$ block-coding upper bound over
finite alphabets `Fin m` ($m \ge 2$):

- Typed prefix-free machines `PaperLib.Computability.IsTypedPrefixMachine` (`Partrec M` with
  prefix-free halting domain `{σ | (M σ).Dom}`), with nontrivial positive, non-prefix-free partial
  recursive, and non-recursive prefix-free separation witnesses over any nontrivial `Primcodable`
  domain.
- Complete effective enumeration `PaperLib.Computability.evalTypedPrefixMachine` built from
  `Computability.evalPrefixCode`, and the unary-header universal prefix-free machine
  `PaperLib.Computability.univTypedPrefixMachine` ($U_\alpha(1^e 0 \sigma) = M_e(\sigma)$, diverging
  on $1^e$).
- Machine-specific complexity `PaperLib.Computability.typedPrefixComplexityOf` in `ℕ∞` and universal
  prefix-free complexity `PaperLib.Computability.typedPrefixComplexity` in `ℕ`, with optimal
  program attainment, Solomonoff–Kolmogorov–Chaitin optimality, partial and total computable map
  bounds, partial-bijection invariance, $=^+$-equivalence on `List Bool` with
  `Computability.prefixComplexity`, and subadditivity under `Computable₂` operations and `List`
  concatenation.
- Base-$m$ numerical word encoding `PaperLib.Computability.wordToBaseNat` on `List (Fin m)` and the
  sharp block-coding upper bound `PaperLib.Computability.exists_typedPrefixComplexity_list_fin_le`
  proving $K(w) \le |w| \log_2 m + 4 \log_2(|w| + 2) + c$ for all $m \ge 2$ and
  $w \in (\mathrm{Fin}\; m)^*$.

## Main declarations

- `PaperLib.Computability.IsTypedPrefixMachine`, `PaperLib.Computability.evalTypedPrefixMachine`,
  `PaperLib.Computability.univTypedPrefixMachine`: typed prefix-free partial recursive machines,
  complete index enumeration, and the unary-prefix universal prefix-free machine.
- `PaperLib.Computability.typedPrefixComplexityOf`,
  `PaperLib.Computability.typedPrefixComplexity`: machine-specific (`ℕ∞`) and universal (`ℕ`) typed
  prefix-free Kolmogorov complexities.
- `PaperLib.Computability.typedPrefixComplexity_le_of_isTypedPrefixMachine`,
  `PaperLib.Computability.typedPrefixComplexity_partMap_le`,
  `PaperLib.Computability.typedPrefixComplexity_map_le`,
  `PaperLib.Computability.exists_abs_typedPrefixComplexity_sub_le_of_partrec_inv`,
  `PaperLib.Computability.exists_abs_typedPrefixComplexity_sub_prefixComplexity_le`,
  `PaperLib.Computability.typedPrefixComplexity_map₂_le`,
  `PaperLib.Computability.typedPrefixComplexity_append_le`: machine optimality, functorial bounds,
  equivalence with binary prefix-free complexity, and concatenation subadditivity.
- `PaperLib.Computability.wordToBaseNat`,
  `PaperLib.Computability.exists_typedPrefixComplexity_list_fin_le`: base-$m$ word evaluation and
  finite-alphabet block-coding upper bound over `List (Fin m)` ($m \ge 2$).

## References

- Ming Li and Paul M. B. Vitányi (2019), *An Introduction to Kolmogorov Complexity and Its
  Applications*, 4th ed., Springer, ISBN `978-3-030-11297-4`.
- Rodney G. Downey and Denis R. Hirschfeldt (2010), *Algorithmic Randomness and Complexity*,
  Springer, ISBN `978-0-387-95567-4`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, DOI `10.1093/acprof:oso/9780199230761.001.0001`.
-/

open Computability Encodable Denumerable Computable InformationTheory
open scoped KolmogorovComplexity

public section

namespace PaperLib.Computability

section TypedPrefixMachines

private lemma primrec_map_not : Primrec (List.map Bool.not) :=
  Primrec.list_map Primrec.id (Primrec.not.comp Primrec.snd).to₂

private lemma map_not_involutive (u : List Bool) : (u.map Bool.not).map Bool.not = u := by
  simp [List.map_map, Function.comp_def]

private lemma map_not_replicate_true (e : ℕ) :
    (List.replicate e true).map Bool.not = natAsString e := by
  rw [natAsString_def, List.map_replicate]; rfl

private lemma map_not_replicate_true_false_cons (e : ℕ) (σ : List Bool) :
    (List.replicate e true ++ false :: σ).map Bool.not = encodeWithIndex e (σ.map Bool.not) := by
  rw [List.map_append, map_not_replicate_true, List.map_cons, Bool.not_false, encodeWithIndex_def]

/-- A partial map `M : List Bool →. α` into a `Primcodable` domain `α` is a typed prefix-free
machine if `M` is partial recursive and its halting domain `{σ | (M σ).Dom}` is prefix-free. -/
@[expose]
def IsTypedPrefixMachine {α : Type*} [Primcodable α] (M : List Bool →. α) : Prop :=
  Partrec M ∧ IsPrefixFree {σ : List Bool | (M σ).Dom}

/-- Definitional equality unfolding `PaperLib.Computability.IsTypedPrefixMachine`. -/
lemma isTypedPrefixMachine_def {α : Type*} [Primcodable α] (M : List Bool →. α) :
    IsTypedPrefixMachine M = (Partrec M ∧ IsPrefixFree {σ : List Bool | (M σ).Dom}) :=
  rfl

/-- Characterization of `PaperLib.Computability.IsTypedPrefixMachine` by partial recursiveness and
prefix-freeness of the halting domain. -/
@[grind =]
lemma isTypedPrefixMachine_iff {α : Type*} [Primcodable α] {M : List Bool →. α} :
    IsTypedPrefixMachine M ↔ Partrec M ∧ IsPrefixFree {σ : List Bool | (M σ).Dom} :=
  Iff.rfl

/-- Every typed prefix-free machine is partial recursive. -/
lemma IsTypedPrefixMachine.partrec {α : Type*} [Primcodable α] {M : List Bool →. α}
    (hM : IsTypedPrefixMachine M) : Partrec M :=
  hM.1

/-- The halting domain `{σ | (M σ).Dom}` of any typed prefix-free machine `M` is prefix-free. -/
lemma IsTypedPrefixMachine.isPrefixFree_dom {α : Type*} [Primcodable α] {M : List Bool →. α}
    (hM : IsTypedPrefixMachine M) : IsPrefixFree {σ : List Bool | (M σ).Dom} :=
  hM.2

/-- Over any nontrivial `Primcodable` domain `α`, there exists a typed prefix-free machine whose
halting domain and output set are both nontrivial. -/
theorem exists_isTypedPrefixMachine_nontrivial {α : Type*} [Primcodable α] [Nontrivial α] :
    ∃ M : List Bool →. α,
      IsTypedPrefixMachine M ∧ {σ : List Bool | (M σ).Dom}.Nontrivial ∧
        {x : α | ∃ σ : List Bool, x ∈ M σ}.Nontrivial := by
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
  let f : List Bool → Option α := fun σ ↦
    if σ = [false] then some x₀ else if σ = [true] then some x₁ else none
  have hf : Primrec f :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [false])) (Primrec.const (some x₀))
      (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [true])) (Primrec.const (some x₁))
        (Primrec.const none))
  refine ⟨fun σ ↦ Part.ofOption (f σ), ⟨hf.to_comp.ofOption, ?_⟩,
    ⟨[false], by simp [f], [true], by simp [f], by decide⟩,
    ⟨x₀, ⟨[false], by simp [f]⟩, x₁, ⟨[true], by simp [f]⟩, hne⟩⟩
  refine IsPrefixFree.of_length_eq 1 fun σ hσ ↦ ?_
  simp only [f, Set.mem_ofPred_eq, Part.ofOption_dom] at hσ
  split_ifs at hσ with h₀ h₁
  · simp [h₀]
  · simp [h₁]
  · simp at hσ

/-- Over any nontrivial `Primcodable` domain `α`, there exists a partial recursive map
`List Bool →. α` that is not a typed prefix-free machine. -/
theorem exists_partrec_not_isTypedPrefixMachine {α : Type*} [Primcodable α] [Nontrivial α] :
    ∃ M : List Bool →. α, Partrec M ∧ ¬ IsTypedPrefixMachine M := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne α
  refine ⟨fun _ ↦ Part.some x₀, (Computable.const x₀).partrec, fun ⟨_, hpf⟩ ↦ ?_⟩
  have h : ([] : List Bool) = [false] := hpf [] (by simp) [false] (by simp) List.nil_prefix
  revert h; decide

/-- Over any nontrivial `Primcodable` domain `α`, there exists a partial map `List Bool →. α` with
nontrivial prefix-free halting domain that is not a typed prefix-free machine. -/
theorem exists_isPrefixFree_not_isTypedPrefixMachine {α : Type*} [Primcodable α] [Nontrivial α] :
    ∃ M : List Bool →. α,
      {σ : List Bool | (M σ).Dom}.Nontrivial ∧
        IsPrefixFree {σ : List Bool | (M σ).Dom} ∧ ¬ IsTypedPrefixMachine M := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne α
  let P (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom
  let M : List Bool →. α := fun u ↦
    (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
      if ep.2 = [] then
        Part.some (if P (ofNat Nat.Partrec.Code ep.1) then x₁ else x₀)
      else
        Part.none
  have hsub : {σ : List Bool | (M σ).Dom} ⊆ Set.range (fun e ↦ encodeWithIndex e []) := by
    intro u hu
    simp only [M, Set.mem_ofPred_eq, Part.bind_dom, Part.ofOption_dom,
      Option.isSome_iff_exists] at hu
    rcases hu with ⟨⟨⟨e, p⟩, hd⟩, hdom⟩
    simp only [hd, Part.coe_some, Part.get_some] at hdom
    by_cases hp : p = []
    · exact ⟨e, by rw [hp] at hd; exact (decodeWithIndex_eq_some_iff.mp hd).symm⟩
    · simp [hp] at hdom
  refine ⟨M, ⟨encodeWithIndex 0 [], ?_, encodeWithIndex 1 [], ?_, ?_⟩,
    isPrefixFree_range_encodeWithIndex_nil.anti hsub, fun ⟨hpart, _⟩ ↦
      ComputablePred.halting_problem 0 ?_⟩
  · simp [M]
  · simp [M]
  · intro h; exact absurd (encodeWithIndex_nil_injective h) (by decide)
  · have henc : Computable (fun c : Nat.Partrec.Code ↦ encodeWithIndex (encode c) []) :=
      (primrec_encodeWithIndex.comp (Primrec.encode.pair (Primrec.const []))).to_comp
    have htot : Computable (fun c : Nat.Partrec.Code ↦ if P c then x₁ else x₀) :=
      (hpart.comp henc).of_eq_tot fun c ↦ by simp [M]
    rcases Primrec.eq (α := α) with ⟨hdec, hpeq⟩
    have heq : ComputablePred (fun c : Nat.Partrec.Code ↦ (if P c then x₁ else x₀) = x₁) :=
      ⟨fun c ↦ hdec (if P c then x₁ else x₀, x₁),
        hpeq.to_comp.comp (htot.pair (Computable.const x₁))⟩
    refine heq.of_eq fun c ↦ ?_
    by_cases hc : P c
    · simp only [hc, ↓reduceIte, eq_self, true_iff]
      exact hc
    · simp only [hc, ↓reduceIte, hne, false_iff]
      exact hc

/-- Effective enumeration of typed prefix-free machines `List Bool →. α` indexed by `e : ℕ`,
running `Computability.evalPrefixCode (ofNat Nat.Partrec.Code e) σ []` and decoding the output word
length in `α` via `Encodable.decode`. -/
@[expose]
def evalTypedPrefixMachine (α : Type*) [Primcodable α] (e : ℕ) (σ : List Bool) : Part α :=
  (evalPrefixCode (ofNat Nat.Partrec.Code e) σ []).bind fun w ↦
    Part.ofOption (decode (α := α) w.length)

/-- Definitional equality unfolding `PaperLib.Computability.evalTypedPrefixMachine`. -/
lemma evalTypedPrefixMachine_def (α : Type*) [Primcodable α] (e : ℕ) (σ : List Bool) :
    evalTypedPrefixMachine α e σ =
      (evalPrefixCode (ofNat Nat.Partrec.Code e) σ []).bind fun w ↦
        Part.ofOption (decode (α := α) w.length) :=
  rfl

/-- Membership characterization for `PaperLib.Computability.evalTypedPrefixMachine`. -/
@[grind =]
lemma mem_evalTypedPrefixMachine_iff {α : Type*} [Primcodable α] {e : ℕ} {σ : List Bool} {x : α} :
    x ∈ evalTypedPrefixMachine α e σ ↔
      ∃ w ∈ evalPrefixCode (ofNat Nat.Partrec.Code e) σ [], decode (α := α) w.length = some x := by
  simp [evalTypedPrefixMachine]

/-- The indexed evaluator `PaperLib.Computability.evalTypedPrefixMachine α` is partial recursive
jointly in `(e, σ) : ℕ × List Bool`. -/
theorem partrec_evalTypedPrefixMachine (α : Type*) [Primcodable α] :
    Partrec (fun eσ : ℕ × List Bool ↦ evalTypedPrefixMachine α eσ.1 eσ.2) := by
  have hcode : Computable (fun eσ : ℕ × List Bool ↦
      (ofNat Nat.Partrec.Code eσ.1, eσ.2, ([] : List Bool))) :=
    ((Computable.ofNat Nat.Partrec.Code).comp fst).pair (snd.pair (Computable.const []))
  have hdec : Computable₂ (fun (_ : ℕ × List Bool) (w : List Bool) ↦ decode (α := α) w.length) :=
    (Primrec.decode.comp (Primrec.list_length.comp Primrec.snd)).to_comp.to₂
  exact Partrec.bind (partrec_evalPrefixCode.comp hcode) hdec.ofOption

/-- For every index `e : ℕ`, `PaperLib.Computability.evalTypedPrefixMachine α e` is a typed
prefix-free machine. -/
theorem isTypedPrefixMachine_evalTypedPrefixMachine (α : Type*) [Primcodable α] (e : ℕ) :
    IsTypedPrefixMachine (evalTypedPrefixMachine α e) := by
  refine ⟨(partrec_evalTypedPrefixMachine α).comp ((Computable.const e).pair Computable.id), ?_⟩
  refine (isPrefixFree_dom_evalPrefixCode (ofNat Nat.Partrec.Code e) []).anti fun σ hσ ↦ ?_
  simp only [evalTypedPrefixMachine, Set.mem_ofPred_eq, Part.bind_dom] at hσ ⊢
  exact hσ.1

/-- Completeness of `PaperLib.Computability.evalTypedPrefixMachine`: every typed prefix-free
machine `M : List Bool →. α` equals `evalTypedPrefixMachine α e` for some index `e : ℕ`. -/
theorem exists_evalTypedPrefixMachine_eq {α : Type*} [Primcodable α] {M : List Bool →. α}
    (hM : IsTypedPrefixMachine M) : ∃ e : ℕ, evalTypedPrefixMachine α e = M := by
  let M' : List Bool → List Bool →. List Bool := fun σ _ ↦
    (M σ).map fun x ↦ natAsString (encode x)
  have hM' : IsPrefixFreeMachine M' := by
    refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr ?_, fun _ ↦ ?_⟩
    · exact Partrec.map (hM.partrec.comp fst)
        ((primrec_natAsString.comp Primrec.encode).comp Primrec.snd).to_comp.to₂
    · refine hM.isPrefixFree_dom.anti fun σ hσ ↦ ?_
      simpa [M'] using hσ
  obtain ⟨c, hc⟩ := exists_evalPrefixCode_eq hM'
  refine ⟨encode c, funext fun σ ↦ ?_⟩
  ext x
  simp [evalTypedPrefixMachine, hc, M']

/-- Unary-prefix universal typed prefix-free machine $U_\alpha$: parses a program containing at
least one `false` bit at its first `false` bit as `List.replicate e true ++ false :: σ` ($1^e 0
\sigma$) and evaluates `PaperLib.Computability.evalTypedPrefixMachine α e σ`, diverging on
pure-`true` words `List.replicate e true` ($1^e$). -/
@[expose]
def univTypedPrefixMachine (α : Type*) [Primcodable α] : List Bool →. α :=
  fun u ↦ (Part.ofOption (decodeWithIndex (u.map Bool.not))).bind fun eq ↦
    evalTypedPrefixMachine α eq.1 (eq.2.map Bool.not)

/-- Definitional equality unfolding `PaperLib.Computability.univTypedPrefixMachine`. -/
lemma univTypedPrefixMachine_def (α : Type*) [Primcodable α] (u : List Bool) :
    univTypedPrefixMachine α u =
      (Part.ofOption (decodeWithIndex (u.map Bool.not))).bind fun eq ↦
        evalTypedPrefixMachine α eq.1 (eq.2.map Bool.not) :=
  rfl

/-- Evaluating `PaperLib.Computability.univTypedPrefixMachine α` on
`List.replicate e true ++ false :: σ` ($1^e 0 \sigma$) runs
`PaperLib.Computability.evalTypedPrefixMachine α e σ`. -/
@[simp, grind =]
theorem univTypedPrefixMachine_replicate_true_false_cons {α : Type*} [Primcodable α]
    (e : ℕ) (σ : List Bool) :
    univTypedPrefixMachine α (List.replicate e true ++ false :: σ) =
      evalTypedPrefixMachine α e σ := by
  rw [univTypedPrefixMachine_def, map_not_replicate_true_false_cons,
    decodeWithIndex_encodeWithIndex]
  simp only [Part.coe_some, Part.bind_some]
  rw [map_not_involutive]

/-- `PaperLib.Computability.univTypedPrefixMachine α` diverges on `List.replicate e true` ($1^e$)
for every `e : ℕ`. -/
@[simp, grind =]
theorem univTypedPrefixMachine_replicate_true {α : Type*} [Primcodable α] (e : ℕ) :
    univTypedPrefixMachine α (List.replicate e true) = Part.none := by
  have hdrop : (natAsString e).dropWhile (fun b ↦ !b) = [] := by
    induction e with
    | zero => rfl
    | succ _ ih => simpa using ih
  have hd : decodeWithIndex (natAsString e) = none := by
    rw [decodeWithIndex_def, hdrop]
  rw [univTypedPrefixMachine_def, map_not_replicate_true, hd]
  simp

/-- The universal machine `PaperLib.Computability.univTypedPrefixMachine α` is a typed prefix-free
machine. -/
theorem isTypedPrefixMachine_univTypedPrefixMachine (α : Type*) [Primcodable α] :
    IsTypedPrefixMachine (univTypedPrefixMachine α) := by
  have hparse : Primrec (fun u : List Bool ↦ decodeWithIndex (u.map Bool.not)) :=
    primrec_decodeWithIndex.comp primrec_map_not
  have harg : Computable (fun a : List Bool × (ℕ × List Bool) ↦ (a.2.1, a.2.2.map Bool.not)) :=
    (fst.comp snd).pair (primrec_map_not.to_comp.comp (snd.comp snd))
  refine ⟨Partrec.bind hparse.to_comp.ofOption ((partrec_evalTypedPrefixMachine α).comp harg).to₂,
    fun u₁ hu₁ u₂ hu₂ hpref ↦ ?_⟩
  simp only [univTypedPrefixMachine, Set.mem_ofPred_eq, Part.bind_dom, Part.ofOption_dom,
    Option.isSome_iff_exists] at hu₁ hu₂
  rcases hu₁ with ⟨⟨⟨e₁, q₁⟩, hd₁⟩, hdom₁⟩
  rcases hu₂ with ⟨⟨⟨e₂, q₂⟩, hd₂⟩, hdom₂⟩
  simp only [hd₁, Part.coe_some, Part.get_some] at hdom₁
  simp only [hd₂, Part.coe_some, Part.get_some] at hdom₂
  have hu₁_eq := decodeWithIndex_eq_some_iff.mp hd₁
  have hu₂_eq := decodeWithIndex_eq_some_iff.mp hd₂
  have hmap_pref : u₁.map Bool.not <+: u₂.map Bool.not := hpref.map Bool.not
  rw [hu₁_eq, hu₂_eq] at hmap_pref
  rcases encodeWithIndex_isPrefix_iff.mp hmap_pref with ⟨rfl, hq_pref⟩
  have hσ_pref : q₁.map Bool.not <+: q₂.map Bool.not := hq_pref.map Bool.not
  have hσ_eq := (isTypedPrefixMachine_evalTypedPrefixMachine α e₁).isPrefixFree_dom
    (q₁.map Bool.not) hdom₁ (q₂.map Bool.not) hdom₂ hσ_pref
  have hq_eq : q₁ = q₂ := by
    rw [← map_not_involutive q₁, ← map_not_involutive q₂, hσ_eq]
  subst hq_eq
  calc u₁ = (u₁.map Bool.not).map Bool.not := (map_not_involutive u₁).symm
    _ = (u₂.map Bool.not).map Bool.not := by rw [hu₁_eq, hu₂_eq]
    _ = u₂ := map_not_involutive u₂

/-- Universality by prefix adjunction: for every typed prefix-free machine `M : List Bool →. α`,
there exists a prefix `π : List Bool` such that `univTypedPrefixMachine α (π ++ σ) = M σ` for all
`σ : List Bool`. -/
theorem universal_univTypedPrefixMachine {α : Type*} [Primcodable α] {M : List Bool →. α}
    (hM : IsTypedPrefixMachine M) :
    ∃ π : List Bool, ∀ σ : List Bool, univTypedPrefixMachine α (π ++ σ) = M σ := by
  obtain ⟨e, rfl⟩ := exists_evalTypedPrefixMachine_eq hM
  refine ⟨List.replicate e true ++ [false], fun σ ↦ ?_⟩
  rw [List.append_assoc, List.singleton_append, univTypedPrefixMachine_replicate_true_false_cons]

/-- Surjectivity of `PaperLib.Computability.univTypedPrefixMachine`: every `x : α` is produced by
some halting binary program `σ : List Bool`. -/
theorem exists_mem_univTypedPrefixMachine {α : Type*} [Primcodable α] (x : α) :
    ∃ σ : List Bool, x ∈ univTypedPrefixMachine α σ := by
  let Mx : List Bool →. α := fun σ ↦ Part.ofOption (if σ = [] then some x else none)
  have hMx : IsTypedPrefixMachine Mx := by
    have hprim : Primrec (fun σ : List Bool ↦ if σ = [] then some x else none) :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
        (Primrec.const (some x)) (Primrec.const none)
    refine ⟨hprim.to_comp.ofOption, (isPrefixFree_singleton []).anti fun σ hσ ↦ ?_⟩
    simp only [Mx, Set.mem_ofPred_eq, Part.ofOption_dom] at hσ
    split_ifs at hσ with hnil
    · exact Set.mem_singleton_iff.mpr hnil
    · simp at hσ
  obtain ⟨π, hπ⟩ := universal_univTypedPrefixMachine hMx
  refine ⟨π ++ [], ?_⟩
  rw [hπ]
  simp [Mx]

end TypedPrefixMachines

section TypedPrefixComplexity

/-- Prefix complexity $K_M(x) \in \mathbb{N} \cup \{\infty\}$ of `x : α` with respect to an
arbitrary partial machine `M : List Bool →. α`, equal to `⊤` when no program outputs `x`. -/
noncomputable def typedPrefixComplexityOf {α : Type*} (M : List Bool →. α) (x : α) : ℕ∞ :=
  ⨅ (σ : List Bool) (_ : x ∈ M σ), (σ.length : ℕ∞)

/-- Definitional equality unfolding `PaperLib.Computability.typedPrefixComplexityOf`. -/
lemma typedPrefixComplexityOf_def {α : Type*} (M : List Bool →. α) (x : α) :
    typedPrefixComplexityOf M x = ⨅ (σ : List Bool) (_ : x ∈ M σ), (σ.length : ℕ∞) := by
  unfold typedPrefixComplexityOf
  rfl

/-- Every halting run `x ∈ M σ` bounds `typedPrefixComplexityOf M x` above by `σ.length`. -/
lemma typedPrefixComplexityOf_le_of_mem {α : Type*} {M : List Bool →. α} {σ : List Bool} {x : α}
    (h : x ∈ M σ) : typedPrefixComplexityOf M x ≤ σ.length :=
  iInf₂_le σ h

/-- Lower-bound characterization of `PaperLib.Computability.typedPrefixComplexityOf`. -/
lemma le_typedPrefixComplexityOf_iff {α : Type*} {M : List Bool →. α} {x : α} {k : ℕ∞} :
    k ≤ typedPrefixComplexityOf M x ↔ ∀ σ : List Bool, x ∈ M σ → k ≤ σ.length :=
  le_iInf₂_iff

/-- `PaperLib.Computability.typedPrefixComplexityOf M x` equals `⊤` if and only if no binary
program `σ` satisfies `x ∈ M σ`. -/
@[grind =]
theorem typedPrefixComplexityOf_eq_top_iff {α : Type*} {M : List Bool →. α} {x : α} :
    typedPrefixComplexityOf M x = ⊤ ↔ ∀ σ : List Bool, x ∉ M σ := by
  rw [typedPrefixComplexityOf_def, iInf_eq_top]
  simp

/-- For every `x : α` in a `Primcodable` domain, the set of binary program lengths producing `x` on
`PaperLib.Computability.univTypedPrefixMachine α` is nonempty. -/
lemma exists_len_univTypedPrefixMachine {α : Type*} [Primcodable α] (x : α) :
    ∃ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ x ∈ univTypedPrefixMachine α σ := by
  obtain ⟨σ, hσ⟩ := exists_mem_univTypedPrefixMachine x
  exact ⟨σ.length, σ, rfl, hσ⟩

/-- Universal prefix-free Kolmogorov complexity $K(x) \in \mathbb{N}$ of `x : α` in a `Primcodable`
domain `α`, defined as the minimum length of a binary program `σ` with
`x ∈ univTypedPrefixMachine α σ`. -/
noncomputable def typedPrefixComplexity {α : Type*} [Primcodable α] (x : α) : ℕ :=
  @Nat.find (fun n ↦ ∃ σ : List Bool, σ.length = n ∧ x ∈ univTypedPrefixMachine α σ)
    (Classical.decPred _) (exists_len_univTypedPrefixMachine x)

/-- Definitional characterization of `PaperLib.Computability.typedPrefixComplexity` via `Nat.find`.
-/
lemma typedPrefixComplexity_def {α : Type*} [Primcodable α] (x : α) :
    typedPrefixComplexity x =
      @Nat.find (fun n ↦ ∃ σ : List Bool, σ.length = n ∧ x ∈ univTypedPrefixMachine α σ)
        (Classical.decPred _) (exists_len_univTypedPrefixMachine x) := by
  unfold typedPrefixComplexity
  rfl

/-- Program attainment for `PaperLib.Computability.typedPrefixComplexity`: there exists a binary
program `σ` of exact length `typedPrefixComplexity x` producing `x` on
`univTypedPrefixMachine α`. -/
theorem exists_prog_typedPrefixComplexity {α : Type*} [Primcodable α] (x : α) :
    ∃ σ : List Bool, σ.length = typedPrefixComplexity x ∧ x ∈ univTypedPrefixMachine α σ :=
  @Nat.find_spec (fun n ↦ ∃ σ : List Bool, σ.length = n ∧ x ∈ univTypedPrefixMachine α σ)
    (Classical.decPred _) (exists_len_univTypedPrefixMachine x)

/-- Program minimality for `PaperLib.Computability.typedPrefixComplexity`: every program `σ`
producing `x` on `univTypedPrefixMachine α` has length at least `typedPrefixComplexity x`. -/
lemma typedPrefixComplexity_le_of_mem {α : Type*} [Primcodable α] {σ : List Bool} {x : α}
    (h : x ∈ univTypedPrefixMachine α σ) : typedPrefixComplexity x ≤ σ.length :=
  @Nat.find_min' (fun n ↦ ∃ τ : List Bool, τ.length = n ∧ x ∈ univTypedPrefixMachine α τ)
    (Classical.decPred _) (exists_len_univTypedPrefixMachine x) σ.length ⟨σ, rfl, h⟩

/-- `typedPrefixComplexity x ≤ n` holds if and only if some program `σ` of length at most `n`
produces `x` on `univTypedPrefixMachine α`. -/
lemma typedPrefixComplexity_le_iff {α : Type*} [Primcodable α] {x : α} {n : ℕ} :
    typedPrefixComplexity x ≤ n ↔
      ∃ σ : List Bool, σ.length ≤ n ∧ x ∈ univTypedPrefixMachine α σ := by
  refine ⟨fun h ↦ ?_, fun ⟨σ, hlen, hx⟩ ↦ (typedPrefixComplexity_le_of_mem hx).trans hlen⟩
  obtain ⟨σ, hlen, hx⟩ := exists_prog_typedPrefixComplexity x
  exact ⟨σ, hlen.le.trans h, hx⟩

/-- Coercing `PaperLib.Computability.typedPrefixComplexity x` into `ℕ∞` agrees with
`PaperLib.Computability.typedPrefixComplexityOf (univTypedPrefixMachine α) x`. -/
@[simp, grind =]
theorem coe_typedPrefixComplexity_eq_typedPrefixComplexityOf {α : Type*} [Primcodable α] (x : α) :
    (typedPrefixComplexity x : ℕ∞) = typedPrefixComplexityOf (univTypedPrefixMachine α) x := by
  refine le_antisymm ?_ ?_
  · exact le_typedPrefixComplexityOf_iff.mpr fun σ hσ ↦
      Nat.cast_le.mpr (typedPrefixComplexity_le_of_mem hσ)
  · obtain ⟨σ, hlen, hσ⟩ := exists_prog_typedPrefixComplexity x
    exact (typedPrefixComplexityOf_le_of_mem hσ).trans_eq (by rw [hlen])

/-- Solomonoff–Kolmogorov–Chaitin optimality of `PaperLib.Computability.typedPrefixComplexity`:
for every typed prefix-free machine `M : List Bool →. α`, there exists `c : ℕ` such that `x ∈ M σ`
implies `typedPrefixComplexity x ≤ σ.length + c`. -/
theorem typedPrefixComplexity_le_of_isTypedPrefixMachine {α : Type*} [Primcodable α]
    {M : List Bool →. α} (hM : IsTypedPrefixMachine M) :
    ∃ c : ℕ, ∀ (σ : List Bool) (x : α), x ∈ M σ → typedPrefixComplexity x ≤ σ.length + c := by
  obtain ⟨π, hπ⟩ := universal_univTypedPrefixMachine hM
  refine ⟨π.length, fun σ x hx ↦ ?_⟩
  rw [← hπ σ] at hx
  have hle := typedPrefixComplexity_le_of_mem hx
  rw [List.length_append] at hle
  omega

/-- Extended-value Solomonoff–Kolmogorov–Chaitin optimality in `ℕ∞`: for every typed prefix-free
machine `M : List Bool →. α`, there exists `c : ℕ` such that
`(typedPrefixComplexity x : ℕ∞) ≤ typedPrefixComplexityOf M x + c` for all `x : α`. -/
theorem coe_typedPrefixComplexity_le_typedPrefixComplexityOf_add {α : Type*} [Primcodable α]
    {M : List Bool →. α} (hM : IsTypedPrefixMachine M) :
    ∃ c : ℕ, ∀ x : α, (typedPrefixComplexity x : ℕ∞) ≤ typedPrefixComplexityOf M x + c := by
  obtain ⟨c, hc⟩ := typedPrefixComplexity_le_of_isTypedPrefixMachine hM
  refine ⟨c, fun x ↦ ?_⟩
  by_cases hemp : ∀ σ : List Bool, x ∉ M σ
  · rw [typedPrefixComplexityOf_eq_top_iff.mpr hemp, top_add]
    exact le_top
  · push Not at hemp
    have hex : ∃ n : ℕ, ∃ σ : List Bool, σ.length = n ∧ x ∈ M σ :=
      let ⟨σ, hσ⟩ := hemp; ⟨σ.length, σ, rfl, hσ⟩
    classical
    obtain ⟨σ₀, hlen₀, hx₀⟩ := Nat.find_spec hex
    have hinf : typedPrefixComplexityOf M x = (Nat.find hex : ℕ∞) := by
      refine le_antisymm ((typedPrefixComplexityOf_le_of_mem hx₀).trans_eq (by rw [hlen₀])) ?_
      refine le_typedPrefixComplexityOf_iff.mpr fun σ hσ ↦ Nat.cast_le.mpr ?_
      exact Nat.find_min' hex ⟨σ, rfl, hσ⟩
    rw [hinf, ← Nat.cast_add]
    exact Nat.cast_le.mpr (by have h := hc σ₀ x hx₀; omega)

/-- Partial computable map bound: for every partial recursive `f : α →. β` between `Primcodable`
domains, there exists `c : ℕ` such that `b ∈ f a` implies
`typedPrefixComplexity b ≤ typedPrefixComplexity a + c`. -/
theorem typedPrefixComplexity_partMap_le {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α →. β} (hf : Partrec f) :
    ∃ c : ℕ, ∀ (a : α) (b : β),
      b ∈ f a → typedPrefixComplexity b ≤ typedPrefixComplexity a + c := by
  let M : List Bool →. β := fun σ ↦ (univTypedPrefixMachine α σ).bind f
  have hM : IsTypedPrefixMachine M := by
    refine ⟨Partrec.bind (isTypedPrefixMachine_univTypedPrefixMachine α).partrec
      (hf.comp snd).to₂, ?_⟩
    exact (isTypedPrefixMachine_univTypedPrefixMachine α).isPrefixFree_dom.anti
      fun _ hσ ↦ (Part.bind_dom.mp hσ).1
  obtain ⟨c, hc⟩ := typedPrefixComplexity_le_of_isTypedPrefixMachine hM
  refine ⟨c, fun a b hfab ↦ ?_⟩
  obtain ⟨σ, hlen, ha⟩ := exists_prog_typedPrefixComplexity a
  have hb : b ∈ M σ := Part.mem_bind ha hfab
  exact (hc σ b hb).trans (by omega)

/-- Total computable map bound: for every computable `f : α → β` between `Primcodable` domains,
there exists `c : ℕ` such that `typedPrefixComplexity (f a) ≤ typedPrefixComplexity a + c` for all
`a : α`. -/
theorem typedPrefixComplexity_map_le {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) :
    ∃ c : ℕ, ∀ a : α, typedPrefixComplexity (f a) ≤ typedPrefixComplexity a + c := by
  obtain ⟨c, hc⟩ := typedPrefixComplexity_partMap_le hf.partrec
  exact ⟨c, fun a ↦ hc a (f a) (Part.mem_some (f a))⟩

/-- Invariance of `PaperLib.Computability.typedPrefixComplexity` up to an additive constant under
any total computable embedding `g : β → α` possessing a partial recursive left inverse
`f : α →. β` (`∀ b, b ∈ f (g b)`). -/
theorem exists_abs_typedPrefixComplexity_sub_le_of_partrec_inv {α β : Type*}
    [Primcodable α] [Primcodable β] {g : β → α} {f : α →. β}
    (hg : Computable g) (hf : Partrec f) (hinv : ∀ b : β, b ∈ f (g b)) :
    ∃ c : ℕ, ∀ b : β,
      |(typedPrefixComplexity (g b) : ℤ) - (typedPrefixComplexity b : ℤ)| ≤ c := by
  obtain ⟨c₁, hc₁⟩ := typedPrefixComplexity_map_le hg
  obtain ⟨c₂, hc₂⟩ := typedPrefixComplexity_partMap_le hf
  refine ⟨max c₁ c₂, fun b ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := hc₂ (g b) b (hinv b)
    have hm : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
    omega
  · have h := hc₁ b
    have hm : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
    omega

/-- Equivalence of `PaperLib.Computability.typedPrefixComplexity` on `List Bool` with binary
prefix-free Kolmogorov complexity `Computability.prefixComplexity` up to a uniform additive
constant. -/
theorem exists_abs_typedPrefixComplexity_sub_prefixComplexity_le :
    ∃ c : ℕ, ∀ w : List Bool,
      |(typedPrefixComplexity w : ℤ) - (prefixComplexity w : ℤ)| ≤ c := by
  have hM₁ : IsTypedPrefixMachine (fun σ ↦ univPrefixMachine σ []) :=
    ⟨Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
      Computable.id (Computable.const []),
      isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []⟩
  have hM₂ : IsPrefixFreeMachine (fun σ _ ↦ univTypedPrefixMachine (List Bool) σ) :=
    isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        ((isTypedPrefixMachine_univTypedPrefixMachine (List Bool)).partrec.comp fst),
        fun _ ↦ (isTypedPrefixMachine_univTypedPrefixMachine (List Bool)).isPrefixFree_dom⟩
  obtain ⟨c₁, hc₁⟩ := typedPrefixComplexity_le_of_isTypedPrefixMachine hM₁
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_of_isPrefixFreeMachine hM₂
  refine ⟨max c₁ c₂, fun w ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨σ, hlen, hw⟩ := exists_prog_typedPrefixComplexity w
    have hle := hc₂ σ w hw
    have hm : c₂ ≤ max c₁ c₂ := le_max_right c₁ c₂
    omega
  · obtain ⟨σ, hlen, hw⟩ := exists_prog_prefixComplexity w
    have hle := hc₁ σ w hw
    have hm : c₁ ≤ max c₁ c₂ := le_max_left c₁ c₂
    omega

/-- Asymptotic $=^+$-equivalence on `List Bool` between
`PaperLib.Computability.typedPrefixComplexity` and `Computability.prefixComplexity`. -/
theorem asymptoticEq_typedPrefixComplexity_prefixComplexity :
    typedPrefixComplexity (α := List Bool) =⁺ prefixComplexity := by
  obtain ⟨c, hc⟩ := exists_abs_typedPrefixComplexity_sub_prefixComplexity_le
  refine ⟨⟨c, fun w ↦ ?_⟩, ⟨c, fun w ↦ ?_⟩⟩
  · have h := (abs_le.mp (hc w)).2; omega
  · have h := (abs_le.mp (hc w)).1; omega

private def decodePairStrings (u : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex u with
  | none => none
  | some (n, p) => if n ≤ p.length then some (p.take n, p.drop n) else none

private lemma decodePairStrings_pairStrings (x y : List Bool) :
    decodePairStrings (pairStrings x y) = some (x, y) := by
  rw [pairStrings_def]
  simp [decodePairStrings]

private lemma decodePairStrings_eq_some_iff {u x y : List Bool} :
    decodePairStrings u = some (x, y) ↔ u = pairStrings x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ decodePairStrings_pairStrings x y⟩
  simp only [decodePairStrings] at h
  rcases hd : decodeWithIndex u with _ | ⟨n, p⟩
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hlen : (p.take n).length = n := by simp [hle]
    rw [decodeWithIndex_eq_some_iff.mp hd, pairStrings_def, hlen, List.take_append_drop]

private lemma primrec_decodePairStrings : Primrec decodePairStrings := by
  have h1 : Primrec (fun u : List Bool ↦ (decodeWithIndex u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeWithIndex
  have hnp : Primrec (fun u : List Bool ↦ (decodeWithIndex u).getD (0, [])) :=
    Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hn : Primrec (fun u : List Bool ↦ ((decodeWithIndex u).getD (0, [])).1) :=
    Primrec.fst.comp hnp
  have hp : Primrec (fun u : List Bool ↦ ((decodeWithIndex u).getD (0, [])).2) :=
    Primrec.snd.comp hnp
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeWithIndex u).isSome = true ∧
        ((decodeWithIndex u).getD (0, [])).1 ≤ ((decodeWithIndex u).getD (0, [])).2.length) :=
    (Primrec.eq.comp h1 (Primrec.const true)).and
      (Primrec.nat_le.comp hn (Primrec.list_length.comp hp))
  have hout : Primrec (fun u : List Bool ↦
      some (((decodeWithIndex u).getD (0, [])).2.take ((decodeWithIndex u).getD (0, [])).1,
        ((decodeWithIndex u).getD (0, [])).2.drop ((decodeWithIndex u).getD (0, [])).1)) :=
    Primrec.option_some.comp
      ((Primrec.list_take.comp hn hp).pair (Primrec.list_drop.comp hn hp))
  refine (Primrec.ite hcond hout (Primrec.const none)).of_eq fun u ↦ ?_
  simp only [decodePairStrings]
  rcases decodeWithIndex u with _ | ⟨n, p⟩ <;> simp

private lemma pairStrings_isPrefix_iff {x₁ y₁ x₂ y₂ : List Bool} :
    pairStrings x₁ y₁ <+: pairStrings x₂ y₂ ↔ x₁ = x₂ ∧ y₁ <+: y₂ := by
  rw [pairStrings_def, pairStrings_def, encodeWithIndex_isPrefix_iff]
  refine ⟨fun ⟨hlen, r, hr⟩ ↦ ?_, fun ⟨rfl, r, hr⟩ ↦ ⟨rfl, r, by simp [hr]⟩⟩
  rw [List.append_assoc] at hr
  rcases List.append_inj hr hlen with ⟨rfl, hy⟩
  exact ⟨rfl, r, hy⟩

/-- Subadditivity of `PaperLib.Computability.typedPrefixComplexity` under any binary computable
operation `f : α → β → γ` across `Primcodable` domains `α`, `β`, and `γ`. -/
theorem typedPrefixComplexity_map₂_le {α β γ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → β → γ} (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ (a : α) (b : β),
      typedPrefixComplexity (f a b) ≤ typedPrefixComplexity a + typedPrefixComplexity b + c := by
  let encA : α → List Bool := fun a ↦ natAsString (encode a)
  let encB : β → List Bool := fun b ↦ natAsString (encode b)
  let decAB : List Bool → Option γ := fun u ↦
    (decodePairStrings u).bind fun xy ↦
      (decode (α := α) xy.1.length).bind fun a ↦
        (decode (α := β) xy.2.length).map fun b ↦ f a b
  have hencA : Computable encA := (primrec_natAsString.comp Primrec.encode).to_comp
  have hencB : Computable encB := (primrec_natAsString.comp Primrec.encode).to_comp
  have hdecAB : Partrec (fun u : List Bool ↦ Part.ofOption (decAB u)) := by
    have hp1 : Computable (fun u : List Bool ↦ decodePairStrings u) :=
      primrec_decodePairStrings.to_comp
    have hp2 : Partrec (fun uxy : List Bool × (List Bool × List Bool) ↦
        Part.ofOption (decode (α := α) uxy.2.1.length)) :=
      (Primrec.decode.comp
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).to_comp.ofOption
    have hp3 : Partrec (fun a : (List Bool × (List Bool × List Bool)) × α ↦
        (Part.ofOption (decode (α := β) a.1.2.2.length)).map (f a.2)) := by
      have hdecB : Partrec (fun a : (List Bool × (List Bool × List Bool)) × α ↦
          Part.ofOption (decode (α := β) a.1.2.2.length)) :=
        (Primrec.decode.comp (Primrec.list_length.comp
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to_comp.ofOption
      exact Partrec.map hdecB (hf.comp (snd.comp fst) snd).to₂
    refine (Partrec.bind hp1.ofOption (Partrec.bind hp2 hp3.to₂).to₂).of_eq fun u ↦ ?_
    rcases hd : decodePairStrings u with _ | ⟨x, y⟩
    · simp [decAB, hd]
    · rcases ha : decode (α := α) x.length with _ | a
      · simp [decAB, hd, ha]
      · rcases hb : decode (α := β) y.length with _ | b <;> simp [decAB, hd, ha, hb]
  obtain ⟨cA, hcA⟩ := typedPrefixComplexity_map_le hencA
  obtain ⟨cB, hcB⟩ := typedPrefixComplexity_map_le hencB
  obtain ⟨cEq, hcEq⟩ := exists_abs_typedPrefixComplexity_sub_prefixComplexity_le
  obtain ⟨cP, hcP⟩ := prefixComplexity_pairStrings_le
  obtain ⟨cD, hcD⟩ := typedPrefixComplexity_partMap_le hdecAB
  refine ⟨cA + cB + 3 * cEq + cP + cD, fun a b ↦ ?_⟩
  have hmem : f a b ∈ Part.ofOption (decAB (pairStrings (encA a) (encB b))) := by
    simp [decAB, encA, encB, decodePairStrings_pairStrings]
  have h1 := hcD (pairStrings (encA a) (encB b)) (f a b) hmem
  have h2 := (abs_le.mp (hcEq (pairStrings (encA a) (encB b)))).2
  have h3 := hcP (encA a) (encB b)
  have h4 := (abs_le.mp (hcEq (encA a))).1
  have h5 := (abs_le.mp (hcEq (encB b))).1
  have h6 := hcA a
  have h7 := hcB b
  omega

/-- Concatenation subadditivity of `PaperLib.Computability.typedPrefixComplexity` over `List α`
for any `Primcodable` alphabet `α`: there exists `c : ℕ` such that
`typedPrefixComplexity (u ++ v) ≤ typedPrefixComplexity u + typedPrefixComplexity v + c` for all
`u v : List α`. -/
theorem typedPrefixComplexity_append_le (α : Type*) [Primcodable α] :
    ∃ c : ℕ, ∀ u v : List α,
      typedPrefixComplexity (u ++ v) ≤ typedPrefixComplexity u + typedPrefixComplexity v + c :=
  typedPrefixComplexity_map₂_le Primrec.list_append.to_comp

end TypedPrefixComplexity

section AlphabetBlockUpperBound

/-- Base-$m$ least-significant-digit-first numerical evaluation $N_m(w) := \sum_{j=0}^{|w|-1} w_j
m^j$ of a word `w : List (Fin m)`. -/
@[expose]
def wordToBaseNat {m : ℕ} : List (Fin m) → ℕ
  | [] => 0
  | a :: u => a.1 + m * wordToBaseNat u

/-- Pattern-matching characterization of `PaperLib.Computability.wordToBaseNat`. -/
lemma wordToBaseNat_def {m : ℕ} (w : List (Fin m)) :
    wordToBaseNat w =
      match w with
      | [] => 0
      | a :: u => a.1 + m * wordToBaseNat u := by
  cases w <;> rfl

/-- `PaperLib.Computability.wordToBaseNat` on the empty word `[]` equals `0`. -/
@[simp, grind =]
lemma wordToBaseNat_nil {m : ℕ} : wordToBaseNat ([] : List (Fin m)) = 0 :=
  rfl

/-- `PaperLib.Computability.wordToBaseNat` on `a :: u` equals `a.1 + m * wordToBaseNat u`. -/
@[simp, grind =]
lemma wordToBaseNat_cons {m : ℕ} (a : Fin m) (u : List (Fin m)) :
    wordToBaseNat (a :: u) = a.1 + m * wordToBaseNat u :=
  rfl

/-- For every `m : ℕ` and every word `w : List (Fin m)`, `wordToBaseNat w < m ^ w.length`. -/
theorem wordToBaseNat_lt_pow {m : ℕ} (w : List (Fin m)) :
    wordToBaseNat w < m ^ w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [wordToBaseNat_cons, List.length_cons, Nat.pow_succ']
    have ha : a.1 + 1 ≤ m := a.2
    have hu : wordToBaseNat u + 1 ≤ m ^ u.length := ih
    calc a.1 + m * wordToBaseNat u < m + m * wordToBaseNat u := by omega
      _ = m * (wordToBaseNat u + 1) := by ring
      _ ≤ m * m ^ u.length := Nat.mul_le_mul_left m hu

private def decodeBaseStep (m : ℕ) (hm : 0 < m) (lr : List (Fin m) × ℕ) : List (Fin m) × ℕ :=
  (lr.1 ++ [⟨lr.2 % m, Nat.mod_lt lr.2 hm⟩], lr.2 / m)

private lemma iterate_decodeBaseStep (m : ℕ) (hm : 0 < m) :
    ∀ (w : List (Fin m)) (acc : List (Fin m)),
      (decodeBaseStep m hm)^[w.length] (acc, wordToBaseNat w) = (acc ++ w, 0)
  | [], acc => by simp
  | a :: u, acc => by
    rw [List.length_cons, Function.iterate_succ_apply]
    have hmod : (a.1 + m * wordToBaseNat u) % m = a.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
    have hdiv : (a.1 + m * wordToBaseNat u) / m = wordToBaseNat u := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_zero_iff.mpr (Or.inr a.2), zero_add]
    have hstep : decodeBaseStep m hm (acc, wordToBaseNat (a :: u)) =
        (acc ++ [a], wordToBaseNat u) := by
      simp only [decodeBaseStep, wordToBaseNat_cons, Prod.mk.injEq, hdiv, and_true]
      congr 2
      exact Fin.ext hmod
    rw [hstep, iterate_decodeBaseStep m hm u (acc ++ [a]), List.append_assoc, List.singleton_append]

private def decodeBaseWord (m : ℕ) (hm : 0 < m) (nk : ℕ × ℕ) : List (Fin m) :=
  ((decodeBaseStep m hm)^[nk.1] ([], nk.2)).1

private lemma decodeBaseWord_wordToBaseNat (m : ℕ) (hm : 0 < m) (w : List (Fin m)) :
    decodeBaseWord m hm (w.length, wordToBaseNat w) = w := by
  simp [decodeBaseWord, iterate_decodeBaseStep m hm w []]

private lemma primrec_decodeBaseWord (m : ℕ) (hm : 0 < m) : Primrec (decodeBaseWord m hm) := by
  have hmod : Primrec (fun lr : List (Fin m) × ℕ ↦ (⟨lr.2 % m, Nat.mod_lt lr.2 hm⟩ : Fin m)) :=
    Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.snd (Primrec.const m))
  have hstep : Primrec (decodeBaseStep m hm) :=
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_cons.comp hmod (Primrec.const []))).pair
      (Primrec.nat_div.comp Primrec.snd (Primrec.const m))
  have hiter : Primrec (fun nk : ℕ × ℕ ↦ (decodeBaseStep m hm)^[nk.1] ([], nk.2)) :=
    Primrec.nat_iterate Primrec.fst ((Primrec.const []).pair Primrec.snd)
      (hstep.comp Primrec.snd).to₂
  exact Primrec.fst.comp hiter

private def blockDecodeFin (m : ℕ) (hm : 0 < m) (u : List Bool) : Option (List (Fin m)) :=
  (decodePairStrings u).bind fun nv ↦
    (decodePairStrings nv.2).bind fun ls ↦
      if ls.2.length = ofBits ls.1 then
        some (decodeBaseWord m hm (ofBits nv.1, ofBits ls.2))
      else
        none

private lemma blockDecodeFin_encode (m : ℕ) (hm : 0 < m) (w : List (Fin m)) :
    blockDecodeFin m hm
      (pairStrings w.length.bits
        (pairStrings (wordToBaseNat w).bits.length.bits (wordToBaseNat w).bits)) = some w := by
  simp [blockDecodeFin, decodePairStrings_pairStrings, decodeBaseWord_wordToBaseNat]

private lemma isPrefixFree_dom_blockDecodeFin (m : ℕ) (hm : 0 < m) :
    IsPrefixFree {u : List Bool | (Part.ofOption (blockDecodeFin m hm u)).Dom} := by
  intro u₁ hu₁ u₂ hu₂ hpref
  simp only [blockDecodeFin, Set.mem_ofPred_eq, Part.ofOption_dom, Option.isSome_iff_exists,
    Option.bind_eq_some_iff] at hu₁ hu₂
  rcases hu₁ with ⟨_, ⟨⟨nb₁, v₁⟩, hd₁, ⟨lb₁, s₁⟩, hd₁', hs₁⟩⟩
  rcases hu₂ with ⟨_, ⟨⟨nb₂, v₂⟩, hd₂, ⟨lb₂, s₂⟩, hd₂', hs₂⟩⟩
  split_ifs at hs₁ with hlen₁
  split_ifs at hs₂ with hlen₂
  dsimp only at hlen₁ hlen₂
  have hu₁_eq : u₁ = pairStrings nb₁ (pairStrings lb₁ s₁) :=
    (decodePairStrings_eq_some_iff.mp hd₁).trans
      (congr_arg (pairStrings nb₁) (decodePairStrings_eq_some_iff.mp hd₁'))
  have hu₂_eq : u₂ = pairStrings nb₂ (pairStrings lb₂ s₂) :=
    (decodePairStrings_eq_some_iff.mp hd₂).trans
      (congr_arg (pairStrings nb₂) (decodePairStrings_eq_some_iff.mp hd₂'))
  rw [hu₁_eq, hu₂_eq] at hpref ⊢
  rcases pairStrings_isPrefix_iff.mp hpref with ⟨rfl, hv_pref⟩
  rcases pairStrings_isPrefix_iff.mp hv_pref with ⟨rfl, hs_pref⟩
  rcases hs_pref with ⟨r, rfl⟩
  have hr : r = [] := List.eq_nil_of_length_eq_zero <| by
    rw [List.length_append] at hlen₂
    omega
  simp [hr]

private lemma primrec_blockDecodeFin (m : ℕ) (hm : 0 < m) : Primrec (blockDecodeFin m hm) := by
  have hp1 := primrec_decodePairStrings
  have hnv : Primrec (fun u : List Bool ↦ (decodePairStrings u).getD ([], [])) :=
    Primrec.option_getD.comp hp1 (Primrec.const ([], []))
  have hnb : Primrec (fun u : List Bool ↦ ((decodePairStrings u).getD ([], [])).1) :=
    Primrec.fst.comp hnv
  have hv : Primrec (fun u : List Bool ↦ ((decodePairStrings u).getD ([], [])).2) :=
    Primrec.snd.comp hnv
  have hp2 : Primrec (fun u : List Bool ↦
      decodePairStrings ((decodePairStrings u).getD ([], [])).2) :=
    hp1.comp hv
  have hls : Primrec (fun u : List Bool ↦
      (decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])) :=
    Primrec.option_getD.comp hp2 (Primrec.const ([], []))
  have hlb : Primrec (fun u : List Bool ↦
      ((decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])).1) :=
    Primrec.fst.comp hls
  have hs : Primrec (fun u : List Bool ↦
      ((decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])).2) :=
    Primrec.snd.comp hls
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodePairStrings u).isSome = true ∧
        (decodePairStrings ((decodePairStrings u).getD ([], [])).2).isSome = true ∧
        ((decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])).2.length =
          ofBits
            ((decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])).1) :=
    (Primrec.eq.comp (Primrec.option_isSome.comp hp1) (Primrec.const true)).and
      ((Primrec.eq.comp (Primrec.option_isSome.comp hp2) (Primrec.const true)).and
        (Primrec.eq.comp (Primrec.list_length.comp hs) (primrec_ofBits.comp hlb)))
  have hout : Primrec (fun u : List Bool ↦
      some (decodeBaseWord m hm
        (ofBits ((decodePairStrings u).getD ([], [])).1,
          ofBits
            ((decodePairStrings ((decodePairStrings u).getD ([], [])).2).getD ([], [])).2))) :=
    Primrec.option_some.comp ((primrec_decodeBaseWord m hm).comp
      ((primrec_ofBits.comp hnb).pair (primrec_ofBits.comp hs)))
  refine (Primrec.ite hcond hout (Primrec.const none)).of_eq fun u ↦ ?_
  dsimp only [blockDecodeFin]
  rcases decodePairStrings u with _ | ⟨nb, v⟩
  · simp
  · dsimp only [Option.bind]
    rcases h2 : decodePairStrings v with _ | ⟨lb, s⟩ <;> simp [h2]

private lemma two_pow_pred_length_bits_le {k : ℕ} (hk : k ≠ 0) :
    1 ≤ k.bits.length ∧ 2 ^ (k.bits.length - 1) ≤ k := by
  induction k using Nat.binaryRecFromOne with
  | zero => exact absurd rfl hk
  | one => simp
  | bit b q hq ih =>
    rcases ih hq with ⟨hq₁, hq₂⟩
    rw [Nat.bits_append_bit q b (by simp [hq]), List.length_cons, Nat.add_sub_cancel]
    refine ⟨by omega, ?_⟩
    have hbit : 2 * q ≤ Nat.bit b q := by cases b <;> simp [Nat.bit]
    have hpow : 2 ^ q.bits.length = 2 * 2 ^ (q.bits.length - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq₁, Nat.pow_succ']
    calc 2 ^ q.bits.length = 2 * 2 ^ (q.bits.length - 1) := hpow
      _ ≤ 2 * q := Nat.mul_le_mul_left 2 hq₂
      _ ≤ Nat.bit b q := hbit

private lemma length_bits_le_logb_add_one {k : ℕ} {B : ℝ} (hB : 1 ≤ B) (hkB : (k : ℝ) ≤ B) :
    (k.bits.length : ℝ) ≤ Real.logb 2 B + 1 := by
  by_cases hk : k = 0
  · subst hk
    have hnonneg : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hB
    simp; linarith
  · rcases two_pow_pred_length_bits_le hk with ⟨hlen, hpow⟩
    have hpowk : (2 : ℝ) ^ (k.bits.length - 1) ≤ (k : ℝ) := by exact_mod_cast hpow
    have hpowR : (2 : ℝ) ^ (k.bits.length - 1) ≤ B := hpowk.trans hkB
    have hlog : Real.logb 2 ((2 : ℝ) ^ (k.bits.length - 1)) ≤ Real.logb 2 B :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) hpowR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_sub hlen,
      Nat.cast_one] at hlog
    linarith

/-- Finite-alphabet block-coding upper bound over `List (Fin m)` ($m \ge 2$): there exists a
constant `c : ℕ` depending only on `m` such that every word `w : List (Fin m)` satisfies
`typedPrefixComplexity w ≤ |w| * log₂ m + 4 * log₂ (|w| + 2) + c` in `ℝ`. -/
theorem exists_typedPrefixComplexity_list_fin_le (m : ℕ) (hm : 2 ≤ m) :
    ∃ c : ℕ, ∀ w : List (Fin m),
      (typedPrefixComplexity w : ℝ) ≤
        (w.length : ℝ) * Real.logb 2 (m : ℝ) + 4 * Real.logb 2 ((w.length : ℝ) + 2) + (c : ℝ) := by
  have hm_pos : 0 < m := by omega
  have hM : IsTypedPrefixMachine (fun u ↦ Part.ofOption (blockDecodeFin m hm_pos u)) :=
    ⟨(primrec_blockDecodeFin m hm_pos).to_comp.ofOption, isPrefixFree_dom_blockDecodeFin m hm_pos⟩
  obtain ⟨c₀, hc₀⟩ := typedPrefixComplexity_le_of_isTypedPrefixMachine hM
  let d : ℕ := ⌈2 * Real.logb 2 (Real.logb 2 (m : ℝ))⌉₊
  refine ⟨c₀ + d + 7, fun w ↦ ?_⟩
  let n : ℕ := w.length
  let k : ℕ := wordToBaseNat w
  let ℓ : ℕ := k.bits.length
  let π : List Bool := pairStrings n.bits (pairStrings ℓ.bits k.bits)
  have hmem : w ∈ Part.ofOption (blockDecodeFin m hm_pos π) := by
    simp [π, n, k, ℓ, blockDecodeFin_encode]
  have hK_nat : typedPrefixComplexity w ≤ π.length + c₀ := hc₀ π w hmem
  have hπ_len : π.length = ℓ + 2 * n.bits.length + 2 * ℓ.bits.length + 2 := by
    simp only [π, ℓ, length_pairStrings]; omega
  have hK_R : (typedPrefixComplexity w : ℝ) ≤
      (ℓ : ℝ) + 2 * (n.bits.length : ℝ) + 2 * (ℓ.bits.length : ℝ) + 2 + (c₀ : ℝ) := by
    have hle : typedPrefixComplexity w ≤ ℓ + 2 * n.bits.length + 2 * ℓ.bits.length + 2 + c₀ := by
      omega
    exact_mod_cast hle
  have hm_ge_two : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_m_ge_one : 1 ≤ Real.logb 2 (m : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm_ge_two
  have hm_pow_ge_one : 1 ≤ (m : ℝ) ^ n := one_le_pow₀ (by linarith)
  have hk_le_pow : (k : ℝ) ≤ (m : ℝ) ^ n := by
    have hlt : (k : ℝ) < (m : ℝ) ^ n := by exact_mod_cast wordToBaseNat_lt_pow w
    exact hlt.le
  have hℓ_bound : (ℓ : ℝ) ≤ (n : ℝ) * Real.logb 2 (m : ℝ) + 1 := by
    have h := length_bits_le_logb_add_one hm_pow_ge_one hk_le_pow
    rwa [Real.logb_pow] at h
  have hn_bits_bound : (n.bits.length : ℝ) ≤ Real.logb 2 ((n : ℝ) + 2) + 1 :=
    length_bits_le_logb_add_one (by linarith) (by linarith)
  have hB_ge_one : 1 ≤ ((n : ℝ) + 2) * Real.logb 2 (m : ℝ) := by
    nlinarith
  have hℓ_le_B : (ℓ : ℝ) ≤ ((n : ℝ) + 2) * Real.logb 2 (m : ℝ) := by
    nlinarith
  have hℓ_bits_bound : (ℓ.bits.length : ℝ) ≤
      Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (Real.logb 2 (m : ℝ)) + 1 := by
    have h := length_bits_le_logb_add_one hB_ge_one hℓ_le_B
    have hmul : Real.logb 2 (((n : ℝ) + 2) * Real.logb 2 (m : ℝ)) =
        Real.logb 2 ((n : ℝ) + 2) + Real.logb 2 (Real.logb 2 (m : ℝ)) :=
      Real.logb_mul (by positivity) (by linarith)
    linarith
  have hd_bound : 2 * Real.logb 2 (Real.logb 2 (m : ℝ)) ≤ (d : ℝ) := Nat.le_ceil _
  push_cast
  linarith

end AlphabetBlockUpperBound

end PaperLib.Computability

end

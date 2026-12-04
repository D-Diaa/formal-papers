module

public import PaperLib.Computability.KolmogorovComplexity.PrefixCode
public import PaperLib.Computability.KolmogorovComplexity.PrefixMachine

/-!
# Normalized Universal Machines, Kolmogorov Complexity, and Machine Invariance

This module constructs length-normalized optimal universal plain and prefix-free machines over
binary strings `List Bool`, defines conditional and unconditional plain ($C$) and prefix-free ($K$)
Kolmogorov complexities on binary words, natural numbers, and self-delimiting pairs, and proves
well-definedness, attainment, exact constant-free length lower bounds, and
Solomonoff–Kolmogorov–Chaitin machine invariance:

- Auxiliary prefix-free machines `Computability.selfDelimMachine` (decoding
  `Computability.selfDelim`) and `Computability.constNilMachine` (halting only on `[]` with a fixed
  output word), together with raw universal machines `Computability.rawUnivPlain` ($V_C$) and
  `Computability.rawUnivPrefix` ($V_K$) dispatching on `Computability.decodeWithIndex` ($0^e 1 p$).
- Length normalization `Computability.normalizeMachine`, reserving leading bit `false` for unary
  output length $0^{|z|}$ and `true` for direct simulation, yielding the normalized universal
  machines `Computability.univPlainMachine` ($U_C$) and `Computability.univPrefixMachine` ($U_K$)
  together with the chosen Kleene code `Computability.univPrefixCode`.
- Conditional and unconditional plain and prefix-free Kolmogorov complexities
  `Computability.plainComplexityCond`, `Computability.prefixComplexityCond`,
  `Computability.plainComplexity`, and `Computability.prefixComplexity`, their unary natural-number
  and self-delimiting pair specializations (`Computability.plainComplexityNat`,
  `Computability.prefixComplexityNat`, `Computability.plainComplexityNatCond`,
  `Computability.prefixComplexityNatCond`, `Computability.plainComplexityGivenNat`,
  `Computability.prefixComplexityGivenNat`, `Computability.prefixComplexityGivenPair`), and optimal
  program attainment and minimality characterizations.
- Exact zero-constant length lower bounds $C(|x| \mid y) \le C(x \mid y)$ and
  $K(|x| \mid y) \le K(x \mid y)$, Solomonoff–Kolmogorov–Chaitin machine invariance, uniform
  monotonicity under computable total maps, conditioning bounds, $C \le^+ K$, and
  $C(x) \le^+ |x|$.

## Main declarations

- `Computability.selfDelimMachine`, `Computability.constNilMachine`: auxiliary prefix-free machines
  decoding self-delimiting binary words and constant empty-program outputs.
- `Computability.rawUnivPlain`, `Computability.rawUnivPrefix`, `Computability.normalizeMachine`,
  `Computability.univPlainMachine`, `Computability.univPrefixMachine`,
  `Computability.univPrefixCode`: raw and length-normalized universal plain and prefix-free
  machines optimal by prefix adjunction.
- `Computability.plainComplexityCond`, `Computability.prefixComplexityCond`,
  `Computability.plainComplexity`, `Computability.prefixComplexity`,
  `Computability.plainComplexityNat`, `Computability.prefixComplexityNat`,
  `Computability.plainComplexityNatCond`, `Computability.prefixComplexityNatCond`,
  `Computability.plainComplexityGivenNat`, `Computability.prefixComplexityGivenNat`,
  `Computability.prefixComplexityGivenPair`: conditional and unconditional plain and prefix-free
  Kolmogorov complexities on binary words, natural numbers, and self-delimiting pairs.
- `Computability.plainComplexityCond_length_le`, `Computability.prefixComplexityCond_length_le`,
  `Computability.plainComplexityCond_le_of_isPlainMachine`,
  `Computability.prefixComplexityCond_le_of_isPrefixFreeMachine`,
  `Computability.exists_complexity_map_le`,
  `Computability.asymptoticLe_plainComplexity_prefixComplexity`,
  `Computability.asymptoticLe_plainComplexity_length`: exact length lower bounds, machine
  invariance, computable post-composition bounds, and fundamental asymptotic comparisons.
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable InformationTheory

section UniversalMachines

/-- Auxiliary prefix-free decoding machine $M_{\mathrm{sd}}(p, y) := D_{\mathrm{sd}}(p)$ accepting
programs in the range of `Computability.selfDelim` and ignoring the auxiliary input `y`. -/
def selfDelimMachine (p : List Bool) : List Bool →. List Bool :=
  fun _ ↦ Part.ofOption (decodeSelfDelim p)

/-- Definitional characterization of `Computability.selfDelimMachine` via
`Computability.decodeSelfDelim`. -/
lemma selfDelimMachine_def (p y : List Bool) :
    selfDelimMachine p y = Part.ofOption (decodeSelfDelim p) := rfl

/-- Evaluating `Computability.selfDelimMachine` on `Computability.selfDelim s` outputs `s` for
every auxiliary input `y`. -/
@[simp, grind =] lemma selfDelimMachine_selfDelim (s y : List Bool) :
    selfDelimMachine (selfDelim s) y = Part.some s := by simp [selfDelimMachine]

/-- The self-delimiting decoder `Computability.selfDelimMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_selfDelimMachine : IsPrefixFreeMachine selfDelimMachine := by
  refine isPrefixFreeMachine_iff.mpr
    ⟨isPlainMachine_iff.mpr (primrec_decodeSelfDelim.comp Primrec.fst).to_comp.ofOption,
      fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  simp only [selfDelimMachine, Set.mem_ofPred_eq, Part.ofOption_dom,
    Option.isSome_iff_exists] at hp₁ hp₂
  rcases hp₁ with ⟨s₁, hs₁⟩
  rcases hp₂ with ⟨s₂, hs₂⟩
  rw [decodeSelfDelim_eq_some_iff.mp hs₁, decodeSelfDelim_eq_some_iff.mp hs₂] at hpref ⊢
  exact isPrefixFree_range_selfDelim _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hpref

/-- Constant empty-program machine $M_x^\varepsilon$, outputting `x` on `[]` and diverging on every
nonempty program `p ≠ []` regardless of the auxiliary input `y`. -/
def constNilMachine (x p : List Bool) : List Bool →. List Bool :=
  fun _ ↦ Part.ofOption (if p = [] then some x else none)

/-- Definitional characterization of `Computability.constNilMachine`. -/
lemma constNilMachine_def (x p y : List Bool) :
    constNilMachine x p y = Part.ofOption (if p = [] then some x else none) := rfl

/-- `Computability.constNilMachine x` outputs `x` on `[]` for every auxiliary input `y`. -/
@[simp, grind =] lemma constNilMachine_nil (x y : List Bool) :
    constNilMachine x [] y = Part.some x := by simp [constNilMachine]

/-- `Computability.constNilMachine x` diverges on every nonempty program `b :: q`. -/
@[simp, grind =] lemma constNilMachine_cons (x : List Bool) (b : Bool) (q y : List Bool) :
    constNilMachine x (b :: q) y = Part.none := by simp [constNilMachine]

/-- `Computability.constNilMachine x` diverges whenever the program `p` is nonempty (`p ≠ []`). -/
lemma constNilMachine_of_ne_nil {x p : List Bool} (hp : p ≠ []) (y : List Bool) :
    constNilMachine x p y = Part.none := by simp [constNilMachine, hp]

/-- For every binary word `x`, `Computability.constNilMachine x` is a prefix-free machine. -/
theorem isPrefixFreeMachine_constNilMachine (x : List Bool) :
    IsPrefixFreeMachine (constNilMachine x) := by
  have hprim : Primrec (fun py : List Bool × List Bool ↦
      if py.1 = [] then some x else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
      (Primrec.const (some x)) (Primrec.const none)
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_iff.mpr hprim.to_comp.ofOption, fun y ↦ ?_⟩
  have hsub : {p : List Bool | (constNilMachine x p y).Dom} ⊆ {[]} := by
    intro p hp
    simp only [constNilMachine, Set.mem_ofPred_eq, Part.ofOption_dom] at hp
    split_ifs at hp with hp_nil
    · exact Set.mem_singleton_iff.mpr hp_nil
    · simp at hp
  exact (isPrefixFree_singleton []).anti hsub

/-- Raw universal plain machine $V_C$: parses `u` as $0^e 1 p$ via `Computability.decodeWithIndex`
and evaluates `Computability.evalPlainCode (ofNat Nat.Partrec.Code e) p y` (diverging when parsing
fails). -/
def rawUnivPlain : List Bool → List Bool →. List Bool :=
  fun u y ↦ (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
    evalPlainCode (ofNat Nat.Partrec.Code ep.1) ep.2 y

/-- Definitional characterization of `Computability.rawUnivPlain`. -/
lemma rawUnivPlain_def (u y : List Bool) :
    rawUnivPlain u y = (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
      evalPlainCode (ofNat Nat.Partrec.Code ep.1) ep.2 y := rfl

/-- Evaluating `Computability.rawUnivPlain` on `Computability.encodeWithIndex e p` runs the `e`-th
plain Kleene code on `(p, y)`. -/
@[simp, grind =] lemma rawUnivPlain_encodeWithIndex (e : ℕ) (p y : List Bool) :
    rawUnivPlain (encodeWithIndex e p) y = evalPlainCode (ofNat Nat.Partrec.Code e) p y := by
  simp [rawUnivPlain]

/-- `Computability.rawUnivPlain u y` diverges whenever `Computability.decodeWithIndex u = none`. -/
lemma rawUnivPlain_of_decodeWithIndex_eq_none {u : List Bool}
    (hu : decodeWithIndex u = none) (y : List Bool) :
    rawUnivPlain u y = Part.none := by simp [rawUnivPlain, hu]

private lemma isPlainMachine_bind_decodeWithIndex
    {E : Nat.Partrec.Code → List Bool → List Bool →. List Bool}
    (hE : Partrec (fun a : Nat.Partrec.Code × List Bool × List Bool ↦ E a.1 a.2.1 a.2.2)) :
    IsPlainMachine (fun u y ↦ (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
      E (ofNat Nat.Partrec.Code ep.1) ep.2 y) := by
  refine isPlainMachine_iff.mpr
    (Partrec.bind (primrec_decodeWithIndex.to_comp.comp fst).ofOption ?_)
  have harg : Computable (fun a : (List Bool × List Bool) × (ℕ × List Bool) ↦
      (ofNat Nat.Partrec.Code a.2.1, a.2.2, a.1.2)) :=
    ((Computable.ofNat Nat.Partrec.Code).comp (fst.comp snd)).pair
      ((snd.comp snd).pair (snd.comp fst))
  exact (hE.comp harg).to₂

/-- The raw universal machine `Computability.rawUnivPlain` is a plain machine. -/
theorem isPlainMachine_rawUnivPlain : IsPlainMachine rawUnivPlain :=
  isPlainMachine_bind_decodeWithIndex partrec_evalPlainCode

/-- `Computability.rawUnivPlain` is universal by prefix adjunction for all plain machines. -/
theorem universal_rawUnivPlain {M : List Bool → List Bool →. List Bool} (hM : IsPlainMachine M) :
    ∃ π : List Bool, ∀ p y : List Bool, rawUnivPlain (π ++ p) y = M p y := by
  obtain ⟨c, rfl⟩ := exists_evalPlainCode_eq hM
  exact ⟨encodeWithIndex (encode c) [], fun p y ↦ by simp⟩

/-- Raw universal prefix-free machine $V_K$: parses `u` as $0^e 1 p$ via
`Computability.decodeWithIndex` and evaluates
`Computability.evalPrefixCode (ofNat Nat.Partrec.Code e) p y` (diverging when parsing fails). -/
def rawUnivPrefix : List Bool → List Bool →. List Bool :=
  fun u y ↦ (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
    evalPrefixCode (ofNat Nat.Partrec.Code ep.1) ep.2 y

/-- Definitional characterization of `Computability.rawUnivPrefix`. -/
lemma rawUnivPrefix_def (u y : List Bool) :
    rawUnivPrefix u y = (Part.ofOption (decodeWithIndex u)).bind fun ep ↦
      evalPrefixCode (ofNat Nat.Partrec.Code ep.1) ep.2 y := rfl

/-- Evaluating `Computability.rawUnivPrefix` on `Computability.encodeWithIndex e p` runs the `e`-th
prefix-free Kleene code on `(p, y)`. -/
@[simp, grind =] lemma rawUnivPrefix_encodeWithIndex (e : ℕ) (p y : List Bool) :
    rawUnivPrefix (encodeWithIndex e p) y = evalPrefixCode (ofNat Nat.Partrec.Code e) p y := by
  simp [rawUnivPrefix]

/-- `Computability.rawUnivPrefix u y` diverges whenever `Computability.decodeWithIndex u = none`. -/
lemma rawUnivPrefix_of_decodeWithIndex_eq_none {u : List Bool}
    (hu : decodeWithIndex u = none) (y : List Bool) :
    rawUnivPrefix u y = Part.none := by simp [rawUnivPrefix, hu]

/-- The raw universal prefix-free machine `Computability.rawUnivPrefix` is a plain machine. -/
theorem isPlainMachine_rawUnivPrefix : IsPlainMachine rawUnivPrefix :=
  isPlainMachine_bind_decodeWithIndex partrec_evalPrefixCode

/-- The raw universal prefix-free machine `Computability.rawUnivPrefix` is a prefix-free machine. -/
theorem isPrefixFreeMachine_rawUnivPrefix : IsPrefixFreeMachine rawUnivPrefix := by
  refine isPrefixFreeMachine_iff.mpr ⟨isPlainMachine_rawUnivPrefix,
    fun y u₁ hu₁ u₂ hu₂ hpref ↦ ?_⟩
  simp only [rawUnivPrefix, Set.mem_ofPred_eq, Part.bind_dom, Part.ofOption_dom,
    Option.isSome_iff_exists] at hu₁ hu₂
  rcases hu₁ with ⟨⟨⟨e₁, p₁⟩, hd₁⟩, hdom₁⟩
  rcases hu₂ with ⟨⟨⟨e₂, p₂⟩, hd₂⟩, hdom₂⟩
  simp only [hd₁, Part.coe_some, Part.get_some] at hdom₁
  simp only [hd₂, Part.coe_some, Part.get_some] at hdom₂
  rw [decodeWithIndex_eq_some_iff.mp hd₁, decodeWithIndex_eq_some_iff.mp hd₂] at hpref ⊢
  rcases encodeWithIndex_isPrefix_iff.mp hpref with ⟨rfl, hp⟩
  rw [isPrefixFree_dom_evalPrefixCode (ofNat Nat.Partrec.Code e₁) y p₁ hdom₁ p₂ hdom₂ hp]

/-- `Computability.rawUnivPrefix` is universal by prefix adjunction for all prefix-free machines. -/
theorem universal_rawUnivPrefix {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) :
    ∃ π : List Bool, ∀ p y : List Bool, rawUnivPrefix (π ++ p) y = M p y := by
  obtain ⟨c, rfl⟩ := exists_evalPrefixCode_eq hM
  exact ⟨encodeWithIndex (encode c) [], fun p y ↦ by simp⟩

/-- Length normalization $\mathcal{N}(V)$ of a conditional partial machine `V`: diverges on `[]`,
maps `V q y` to its unary output length `natAsString x.length` on `false :: q`, and evaluates
`V q y` directly on `true :: q`. -/
def normalizeMachine (V : List Bool → List Bool →. List Bool) :
    List Bool → List Bool →. List Bool :=
  fun p y ↦ match p with
    | [] => Part.none
    | false :: q => (V q y).map fun x ↦ natAsString x.length
    | true :: q => V q y

/-- Definitional pattern-matching characterization of `Computability.normalizeMachine`. -/
lemma normalizeMachine_def (V : List Bool → List Bool →. List Bool) (p y : List Bool) :
    normalizeMachine V p y =
      match p with
      | [] => Part.none
      | false :: q => (V q y).map fun x ↦ natAsString x.length
      | true :: q => V q y := rfl

/-- `Computability.normalizeMachine V` diverges on the empty program `[]`. -/
@[simp, grind =]
lemma normalizeMachine_nil (V : List Bool → List Bool →. List Bool) (y : List Bool) :
    normalizeMachine V [] y = Part.none := rfl

/-- `Computability.normalizeMachine V` on `false :: q` maps any halting output `x` of `V q y` to
its unary length `Computability.natAsString x.length`. -/
@[simp, grind =]
lemma normalizeMachine_false_cons (V : List Bool → List Bool →. List Bool) (q y : List Bool) :
    normalizeMachine V (false :: q) y = (V q y).map fun x ↦ natAsString x.length := rfl

/-- `Computability.normalizeMachine V` on `true :: q` evaluates `V q y` directly. -/
@[simp, grind =]
lemma normalizeMachine_true_cons (V : List Bool → List Bool →. List Bool) (q y : List Bool) :
    normalizeMachine V (true :: q) y = V q y := rfl

/-- Length normalization `Computability.normalizeMachine` preserves plain machines. -/
theorem IsPlainMachine.normalizeMachine {V : List Bool → List Bool →. List Bool}
    (hV : IsPlainMachine V) : IsPlainMachine (Computability.normalizeMachine V) := by
  have hv : Partrec (fun a : (List Bool × List Bool) × Bool ↦ V a.1.1.tail a.1.2) :=
    Partrec₂.comp (isPlainMachine_iff.mp hV)
      (Primrec.list_tail.to_comp.comp (fst.comp fst)) (snd.comp fst)
  have hout : Computable₂ (fun (a : (List Bool × List Bool) × Bool) (x : List Bool) ↦
      cond a.2 x (natAsString x.length)) :=
    (Computable.cond (snd.comp fst) snd
      (computable_natAsString.comp (Primrec.list_length.to_comp.comp snd))).to₂
  have hmain : Partrec (fun py : List Bool × List Bool ↦
      (Part.ofOption py.1.head?).bind fun b ↦
        (V py.1.tail py.2).map fun x ↦ cond b x (natAsString x.length)) :=
    Partrec.bind (Primrec.list_head?.to_comp.comp fst).ofOption (hv.map hout)
  refine isPlainMachine_iff.mpr (hmain.of_eq fun ⟨p, y⟩ ↦ ?_)
  cases p with
  | nil => simp
  | cons b q => cases b <;> simp [Part.map_id']

/-- Length normalization `Computability.normalizeMachine` preserves prefix-free machines. -/
theorem IsPrefixFreeMachine.normalizeMachine {V : List Bool → List Bool →. List Bool}
    (hV : IsPrefixFreeMachine V) : IsPrefixFreeMachine (Computability.normalizeMachine V) := by
  refine isPrefixFreeMachine_iff.mpr ⟨hV.isPlainMachine.normalizeMachine,
    fun y p₁ hp₁ p₂ hp₂ hpref ↦ ?_⟩
  cases p₁ with
  | nil => simp at hp₁
  | cons b₁ q₁ =>
    cases p₂ with
    | nil => simp at hp₂
    | cons _ q₂ =>
      rcases List.cons_prefix_cons.mp hpref with ⟨rfl, hq⟩
      have hdom₁ : (V q₁ y).Dom := by cases b₁ <;> simpa using hp₁
      have hdom₂ : (V q₂ y).Dom := by cases b₁ <;> simpa using hp₂
      rw [hV.isPrefixFree_dom y q₁ hdom₁ q₂ hdom₂ hq]

/-- Any program `p` on which `Computability.normalizeMachine V p y` halts is nonempty. -/
lemma ne_nil_of_mem_normalizeMachine {V : List Bool → List Bool →. List Bool}
    {p y x : List Bool} (hx : x ∈ normalizeMachine V p y) : p ≠ [] := by
  rintro rfl; simp at hx

/-- Whenever `Computability.normalizeMachine V p y` outputs `x`, replacing the leading bit of `p`
by `false` outputs `Computability.natAsString x.length`. -/
lemma mem_normalizeMachine_false_tail {V : List Bool → List Bool →. List Bool}
    {p y x : List Bool} (hx : x ∈ normalizeMachine V p y) :
    natAsString x.length ∈ normalizeMachine V (false :: p.tail) y := by
  cases p with
  | nil => simp at hx
  | cons b q =>
    cases b
    · simp only [normalizeMachine_false_cons, List.tail_cons, Part.mem_map_iff] at hx ⊢
      rcases hx with ⟨z, hz, rfl⟩; exact ⟨z, hz, by simp⟩
    · simp only [normalizeMachine_true_cons, normalizeMachine_false_cons, List.tail_cons,
        Part.mem_map_iff] at hx ⊢
      exact ⟨x, hx, rfl⟩

/-- Whenever `Computability.normalizeMachine V p y` outputs `x`, replacing the leading bit of `p`
by `false` preserves program length. -/
lemma length_false_cons_tail_of_mem_normalizeMachine {V : List Bool → List Bool →. List Bool}
    {p y x : List Bool} (hx : x ∈ normalizeMachine V p y) :
    (false :: p.tail).length = p.length := by
  cases p with
  | nil => simp at hx
  | cons _ _ => rfl

/-- Normalized universal plain machine $U_C := \mathcal{N}(V_C)$ defining plain Kolmogorov
complexity $C$. -/
def univPlainMachine : List Bool → List Bool →. List Bool :=
  normalizeMachine rawUnivPlain

/-- Definitional characterization of `Computability.univPlainMachine` as
`Computability.normalizeMachine Computability.rawUnivPlain`. -/
lemma univPlainMachine_def (p y : List Bool) :
    univPlainMachine p y = normalizeMachine rawUnivPlain p y := rfl

/-- `Computability.univPlainMachine` diverges on the empty program `[]`. -/
@[simp, grind =] lemma univPlainMachine_nil (y : List Bool) :
    univPlainMachine [] y = Part.none := rfl

/-- `Computability.univPlainMachine` on `false :: q` maps any output `x` of
`Computability.rawUnivPlain q y` to `Computability.natAsString x.length`. -/
@[simp, grind =] lemma univPlainMachine_false_cons (q y : List Bool) :
    univPlainMachine (false :: q) y = (rawUnivPlain q y).map fun x ↦ natAsString x.length := rfl

/-- `Computability.univPlainMachine` on `true :: q` evaluates `Computability.rawUnivPlain q y`. -/
@[simp, grind =] lemma univPlainMachine_true_cons (q y : List Bool) :
    univPlainMachine (true :: q) y = rawUnivPlain q y := rfl

/-- The normalized universal machine `Computability.univPlainMachine` is a plain machine. -/
theorem isPlainMachine_univPlainMachine : IsPlainMachine univPlainMachine :=
  isPlainMachine_rawUnivPlain.normalizeMachine

/-- `Computability.univPlainMachine` is universal by prefix adjunction for all plain machines: for
every plain machine `M`, some prefix `π` satisfies `univPlainMachine (π ++ p) y = M p y` for all
`p` and `y`. -/
theorem universal_univPlainMachine {M : List Bool → List Bool →. List Bool}
    (hM : IsPlainMachine M) :
    ∃ π : List Bool, ∀ p y : List Bool, univPlainMachine (π ++ p) y = M p y := by
  obtain ⟨π, hπ⟩ := universal_rawUnivPlain hM
  exact ⟨true :: π, fun p y ↦ by rw [List.cons_append, univPlainMachine_true_cons, hπ]⟩

/-- Any program `p` on which `Computability.univPlainMachine p y` halts is nonempty. -/
lemma ne_nil_of_mem_univPlainMachine {p y x : List Bool}
    (hx : x ∈ univPlainMachine p y) : p ≠ [] :=
  ne_nil_of_mem_normalizeMachine hx

/-- If `Computability.univPlainMachine p y` outputs `x`, then replacing the first bit of `p` by
`false` outputs `Computability.natAsString x.length`. -/
theorem mem_univPlainMachine_false_tail {p y x : List Bool} (hx : x ∈ univPlainMachine p y) :
    natAsString x.length ∈ univPlainMachine (false :: p.tail) y :=
  mem_normalizeMachine_false_tail hx

/-- If `Computability.univPlainMachine p y` outputs `x`, then replacing the first bit of `p` by
`false` preserves program length. -/
theorem length_false_cons_tail_of_mem_univPlainMachine {p y x : List Bool}
    (hx : x ∈ univPlainMachine p y) : (false :: p.tail).length = p.length :=
  length_false_cons_tail_of_mem_normalizeMachine hx

/-- Normalized universal prefix-free machine $U_K := \mathcal{N}(V_K)$ defining prefix-free
Kolmogorov complexity $K$. -/
def univPrefixMachine : List Bool → List Bool →. List Bool :=
  normalizeMachine rawUnivPrefix

/-- Definitional characterization of `Computability.univPrefixMachine` as
`Computability.normalizeMachine Computability.rawUnivPrefix`. -/
lemma univPrefixMachine_def (p y : List Bool) :
    univPrefixMachine p y = normalizeMachine rawUnivPrefix p y := rfl

/-- `Computability.univPrefixMachine` diverges on the empty program `[]`. -/
@[simp, grind =] lemma univPrefixMachine_nil (y : List Bool) :
    univPrefixMachine [] y = Part.none := rfl

/-- `Computability.univPrefixMachine` on `false :: q` maps any output `x` of
`Computability.rawUnivPrefix q y` to `Computability.natAsString x.length`. -/
@[simp, grind =] lemma univPrefixMachine_false_cons (q y : List Bool) :
    univPrefixMachine (false :: q) y = (rawUnivPrefix q y).map fun x ↦ natAsString x.length := rfl

/-- `Computability.univPrefixMachine` on `true :: q` evaluates
`Computability.rawUnivPrefix q y`. -/
@[simp, grind =] lemma univPrefixMachine_true_cons (q y : List Bool) :
    univPrefixMachine (true :: q) y = rawUnivPrefix q y := rfl

/-- The normalized universal machine `Computability.univPrefixMachine` is a prefix-free machine. -/
theorem isPrefixFreeMachine_univPrefixMachine : IsPrefixFreeMachine univPrefixMachine :=
  isPrefixFreeMachine_rawUnivPrefix.normalizeMachine

/-- The normalized universal prefix-free machine `Computability.univPrefixMachine` is a plain
machine. -/
theorem isPlainMachine_univPrefixMachine : IsPlainMachine univPrefixMachine :=
  isPrefixFreeMachine_univPrefixMachine.isPlainMachine

/-- `Computability.univPrefixMachine` is universal by prefix adjunction for all prefix-free
machines: for every prefix-free machine `M`, some prefix `π` satisfies
`univPrefixMachine (π ++ p) y = M p y` for all `p` and `y`. -/
theorem universal_univPrefixMachine {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) :
    ∃ π : List Bool, ∀ p y : List Bool, univPrefixMachine (π ++ p) y = M p y := by
  obtain ⟨π, hπ⟩ := universal_rawUnivPrefix hM
  exact ⟨true :: π, fun p y ↦ by rw [List.cons_append, univPrefixMachine_true_cons, hπ]⟩

/-- Any program `p` on which `Computability.univPrefixMachine p y` halts is nonempty. -/
lemma ne_nil_of_mem_univPrefixMachine {p y x : List Bool}
    (hx : x ∈ univPrefixMachine p y) : p ≠ [] :=
  ne_nil_of_mem_normalizeMachine hx

/-- If `Computability.univPrefixMachine p y` outputs `x`, then replacing the first bit of `p` by
`false` outputs `Computability.natAsString x.length`. -/
theorem mem_univPrefixMachine_false_tail {p y x : List Bool} (hx : x ∈ univPrefixMachine p y) :
    natAsString x.length ∈ univPrefixMachine (false :: p.tail) y :=
  mem_normalizeMachine_false_tail hx

/-- If `Computability.univPrefixMachine p y` outputs `x`, then replacing the first bit of `p` by
`false` preserves program length. -/
theorem length_false_cons_tail_of_mem_univPrefixMachine {p y x : List Bool}
    (hx : x ∈ univPrefixMachine p y) : (false :: p.tail).length = p.length :=
  length_false_cons_tail_of_mem_normalizeMachine hx

/-- Chosen Kleene code $c_{U_K}$ representing `Computability.univPrefixMachine` under
`Computability.evalPrefixCode`. -/
noncomputable def univPrefixCode : Nat.Partrec.Code :=
  Classical.choose (exists_evalPrefixCode_eq isPrefixFreeMachine_univPrefixMachine)

/-- Evaluating `Computability.evalPrefixCode` at `Computability.univPrefixCode` recovers
`Computability.univPrefixMachine`. -/
@[simp, grind =] theorem evalPrefixCode_univPrefixCode :
    evalPrefixCode univPrefixCode = univPrefixMachine :=
  Classical.choose_spec (exists_evalPrefixCode_eq isPrefixFreeMachine_univPrefixMachine)

end UniversalMachines

section ComplexityDefs

/-- Every binary word `x` is produced by `Computability.univPlainMachine` on some program `p` for
every auxiliary input `y`. -/
lemma exists_univPlainMachine_eq (x y : List Bool) :
    ∃ p : List Bool, x ∈ univPlainMachine p y := by
  obtain ⟨π, hπ⟩ := universal_univPlainMachine isPlainMachine_fst
  refine ⟨π ++ x, ?_⟩
  rw [hπ]; exact Part.mem_some x

/-- For all `x y : List Bool`, the set of program lengths producing `x` from `y` on
`Computability.univPlainMachine` is nonempty. -/
lemma exists_len_univPlainMachine_eq (x y : List Bool) :
    ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ univPlainMachine p y := by
  obtain ⟨p, hp⟩ := exists_univPlainMachine_eq x y
  exact ⟨p.length, p, rfl, hp⟩

/-- Every binary word `x` is produced by `Computability.univPrefixMachine` on some program `p` for
every auxiliary input `y`. -/
lemma exists_univPrefixMachine_eq (x y : List Bool) :
    ∃ p : List Bool, x ∈ univPrefixMachine p y := by
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine (isPrefixFreeMachine_constNilMachine x)
  refine ⟨π ++ [], ?_⟩
  rw [hπ, constNilMachine_nil]; exact Part.mem_some x

/-- For all `x y : List Bool`, the set of program lengths producing `x` from `y` on
`Computability.univPrefixMachine` is nonempty. -/
lemma exists_len_univPrefixMachine_eq (x y : List Bool) :
    ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ x ∈ univPrefixMachine p y := by
  obtain ⟨p, hp⟩ := exists_univPrefixMachine_eq x y
  exact ⟨p.length, p, rfl, hp⟩

/-- Conditional plain Kolmogorov complexity $C(x \mid y)$, the minimum length of a binary program
`p` such that `Computability.univPlainMachine p y` outputs `x`. -/
noncomputable def plainComplexityCond (x y : List Bool) : ℕ :=
  @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPlainMachine p y)
    (Classical.decPred _) (exists_len_univPlainMachine_eq x y)

/-- Definitional characterization of `Computability.plainComplexityCond` via `Nat.find`. -/
lemma plainComplexityCond_def (x y : List Bool) :
    plainComplexityCond x y =
      @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPlainMachine p y)
        (Classical.decPred _) (exists_len_univPlainMachine_eq x y) := rfl

/-- Conditional prefix-free Kolmogorov complexity $K(x \mid y)$, the minimum length of a binary
program `p` such that `Computability.univPrefixMachine p y` outputs `x`. -/
noncomputable def prefixComplexityCond (x y : List Bool) : ℕ :=
  @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPrefixMachine p y)
    (Classical.decPred _) (exists_len_univPrefixMachine_eq x y)

/-- Definitional characterization of `Computability.prefixComplexityCond` via `Nat.find`. -/
lemma prefixComplexityCond_def (x y : List Bool) :
    prefixComplexityCond x y =
      @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPrefixMachine p y)
        (Classical.decPred _) (exists_len_univPrefixMachine_eq x y) := rfl

/-- Unconditional plain Kolmogorov complexity $C(x) := C(x \mid \varepsilon)$. -/
noncomputable def plainComplexity (x : List Bool) : ℕ := plainComplexityCond x []

/-- Definitional characterization of `Computability.plainComplexity` as
`Computability.plainComplexityCond x []`. -/
lemma plainComplexity_def (x : List Bool) : plainComplexity x = plainComplexityCond x [] := rfl

/-- Unconditional prefix-free Kolmogorov complexity $K(x) := K(x \mid \varepsilon)$. -/
noncomputable def prefixComplexity (x : List Bool) : ℕ := prefixComplexityCond x []

/-- Definitional characterization of `Computability.prefixComplexity` as
`Computability.prefixComplexityCond x []`. -/
lemma prefixComplexity_def (x : List Bool) : prefixComplexity x = prefixComplexityCond x [] := rfl

/-- Plain Kolmogorov complexity $C(n) := C(0^n)$ of `n : ℕ` via `Computability.natAsString`. -/
noncomputable def plainComplexityNat (n : ℕ) : ℕ := plainComplexity (natAsString n)

/-- Definitional characterization of `Computability.plainComplexityNat`. -/
lemma plainComplexityNat_def (n : ℕ) : plainComplexityNat n = plainComplexity (natAsString n) := rfl

/-- Prefix-free Kolmogorov complexity $K(n) := K(0^n)$ of `n : ℕ` via
`Computability.natAsString`. -/
noncomputable def prefixComplexityNat (n : ℕ) : ℕ := prefixComplexity (natAsString n)

/-- Definitional characterization of `Computability.prefixComplexityNat`. -/
lemma prefixComplexityNat_def (n : ℕ) :
    prefixComplexityNat n = prefixComplexity (natAsString n) := rfl

/-- Conditional plain Kolmogorov complexity $C(n \mid y) := C(0^n \mid y)$ of `n : ℕ` given `y`. -/
noncomputable def plainComplexityNatCond (n : ℕ) (y : List Bool) : ℕ :=
  plainComplexityCond (natAsString n) y

/-- Definitional characterization of `Computability.plainComplexityNatCond`. -/
lemma plainComplexityNatCond_def (n : ℕ) (y : List Bool) :
    plainComplexityNatCond n y = plainComplexityCond (natAsString n) y := rfl

/-- Conditional prefix-free Kolmogorov complexity $K(n \mid y) := K(0^n \mid y)$ of `n : ℕ` given
`y`. -/
noncomputable def prefixComplexityNatCond (n : ℕ) (y : List Bool) : ℕ :=
  prefixComplexityCond (natAsString n) y

/-- Definitional characterization of `Computability.prefixComplexityNatCond`. -/
lemma prefixComplexityNatCond_def (n : ℕ) (y : List Bool) :
    prefixComplexityNatCond n y = prefixComplexityCond (natAsString n) y := rfl

/-- Conditional plain Kolmogorov complexity $C(x \mid n) := C(x \mid 0^n)$ of `x` given `n : ℕ`. -/
noncomputable def plainComplexityGivenNat (x : List Bool) (n : ℕ) : ℕ :=
  plainComplexityCond x (natAsString n)

/-- Definitional characterization of `Computability.plainComplexityGivenNat`. -/
lemma plainComplexityGivenNat_def (x : List Bool) (n : ℕ) :
    plainComplexityGivenNat x n = plainComplexityCond x (natAsString n) := rfl

/-- Conditional prefix-free Kolmogorov complexity $K(x \mid n) := K(x \mid 0^n)$ of `x` given
`n : ℕ`. -/
noncomputable def prefixComplexityGivenNat (x : List Bool) (n : ℕ) : ℕ :=
  prefixComplexityCond x (natAsString n)

/-- Definitional characterization of `Computability.prefixComplexityGivenNat`. -/
lemma prefixComplexityGivenNat_def (x : List Bool) (n : ℕ) :
    prefixComplexityGivenNat x n = prefixComplexityCond x (natAsString n) := rfl

/-- Conditional prefix-free Kolmogorov complexity
$K(x \mid y, z) := K(x \mid \langle y, z \rangle_{\mathrm{sd}})$ given
`Computability.pairStrings y z`. -/
noncomputable def prefixComplexityGivenPair (x y z : List Bool) : ℕ :=
  prefixComplexityCond x (pairStrings y z)

/-- Definitional characterization of `Computability.prefixComplexityGivenPair`. -/
lemma prefixComplexityGivenPair_def (x y z : List Bool) :
    prefixComplexityGivenPair x y z = prefixComplexityCond x (pairStrings y z) := rfl

/-- Conditioning on `[]` in `Computability.plainComplexityCond` recovers
`Computability.plainComplexity`. -/
@[simp, grind =] lemma plainComplexityCond_nil (x : List Bool) :
    plainComplexityCond x [] = plainComplexity x := rfl

/-- Conditioning on `[]` in `Computability.prefixComplexityCond` recovers
`Computability.prefixComplexity`. -/
@[simp, grind =] lemma prefixComplexityCond_nil (x : List Bool) :
    prefixComplexityCond x [] = prefixComplexity x := rfl

/-- Conditioning on `[]` in `Computability.plainComplexityNatCond` recovers
`Computability.plainComplexityNat`. -/
@[simp, grind =] lemma plainComplexityNatCond_nil (n : ℕ) :
    plainComplexityNatCond n [] = plainComplexityNat n := rfl

/-- Conditioning on `[]` in `Computability.prefixComplexityNatCond` recovers
`Computability.prefixComplexityNat`. -/
@[simp, grind =] lemma prefixComplexityNatCond_nil (n : ℕ) :
    prefixComplexityNatCond n [] = prefixComplexityNat n := rfl

/-- Conditioning on `0` in `Computability.plainComplexityGivenNat` recovers
`Computability.plainComplexity`. -/
@[simp, grind =] lemma plainComplexityGivenNat_zero (x : List Bool) :
    plainComplexityGivenNat x 0 = plainComplexity x := rfl

/-- Conditioning on `0` in `Computability.prefixComplexityGivenNat` recovers
`Computability.prefixComplexity`. -/
@[simp, grind =] lemma prefixComplexityGivenNat_zero (x : List Bool) :
    prefixComplexityGivenNat x 0 = prefixComplexity x := rfl

/-- Attainment of `Computability.plainComplexityCond`: there exists an optimal program `p` of
length `plainComplexityCond x y` producing `x` from `y` on `Computability.univPlainMachine`. -/
lemma exists_prog_plainComplexityCond (x y : List Bool) :
    ∃ p : List Bool, p.length = plainComplexityCond x y ∧ x ∈ univPlainMachine p y :=
  @Nat.find_spec (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPlainMachine p y)
    (Classical.decPred _) (exists_len_univPlainMachine_eq x y)

/-- Attainment of `Computability.plainComplexity`: there exists an optimal program `p` of length
`plainComplexity x` producing `x` from `[]` on `Computability.univPlainMachine`. -/
lemma exists_prog_plainComplexity (x : List Bool) :
    ∃ p : List Bool, p.length = plainComplexity x ∧ x ∈ univPlainMachine p [] :=
  exists_prog_plainComplexityCond x []

/-- Minimality of `Computability.plainComplexityCond`: every program `p` producing `x` from `y` on
`Computability.univPlainMachine` has length at least `plainComplexityCond x y`. -/
lemma plainComplexityCond_le {x y p : List Bool} (h : x ∈ univPlainMachine p y) :
    plainComplexityCond x y ≤ p.length :=
  @Nat.find_min' (fun n ↦ ∃ q : List Bool, q.length = n ∧ x ∈ univPlainMachine q y)
    (Classical.decPred _) (exists_len_univPlainMachine_eq x y) p.length ⟨p, rfl, h⟩

/-- Minimality of `Computability.plainComplexity`: every program `p` producing `x` from `[]` on
`Computability.univPlainMachine` has length at least `plainComplexity x`. -/
lemma plainComplexity_le {x p : List Bool} (h : x ∈ univPlainMachine p []) :
    plainComplexity x ≤ p.length :=
  plainComplexityCond_le h

/-- `Computability.plainComplexityCond x y ≤ n` holds if and only if there exists a program `p` of
length at most `n` producing `x` from `y` on `Computability.univPlainMachine`. -/
lemma plainComplexityCond_le_iff {x y : List Bool} {n : ℕ} :
    plainComplexityCond x y ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ univPlainMachine p y := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hx⟩ ↦ (plainComplexityCond_le hx).trans hp⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x y
  exact ⟨p, hlen.le.trans h, hx⟩

/-- `Computability.plainComplexity x ≤ n` holds if and only if there exists a program `p` of length
at most `n` producing `x` from `[]` on `Computability.univPlainMachine`. -/
lemma plainComplexity_le_iff {x : List Bool} {n : ℕ} :
    plainComplexity x ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ univPlainMachine p [] :=
  plainComplexityCond_le_iff

/-- Attainment of `Computability.prefixComplexityCond`: there exists an optimal program `p` of
length `prefixComplexityCond x y` producing `x` from `y` on `Computability.univPrefixMachine`. -/
lemma exists_prog_prefixComplexityCond (x y : List Bool) :
    ∃ p : List Bool, p.length = prefixComplexityCond x y ∧ x ∈ univPrefixMachine p y :=
  @Nat.find_spec (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univPrefixMachine p y)
    (Classical.decPred _) (exists_len_univPrefixMachine_eq x y)

/-- Attainment of `Computability.prefixComplexity`: there exists an optimal program `p` of length
`prefixComplexity x` producing `x` from `[]` on `Computability.univPrefixMachine`. -/
lemma exists_prog_prefixComplexity (x : List Bool) :
    ∃ p : List Bool, p.length = prefixComplexity x ∧ x ∈ univPrefixMachine p [] :=
  exists_prog_prefixComplexityCond x []

/-- Minimality of `Computability.prefixComplexityCond`: every program `p` producing `x` from `y` on
`Computability.univPrefixMachine` has length at least `prefixComplexityCond x y`. -/
lemma prefixComplexityCond_le {x y p : List Bool} (h : x ∈ univPrefixMachine p y) :
    prefixComplexityCond x y ≤ p.length :=
  @Nat.find_min' (fun n ↦ ∃ q : List Bool, q.length = n ∧ x ∈ univPrefixMachine q y)
    (Classical.decPred _) (exists_len_univPrefixMachine_eq x y) p.length ⟨p, rfl, h⟩

/-- Minimality of `Computability.prefixComplexity`: every program `p` producing `x` from `[]` on
`Computability.univPrefixMachine` has length at least `prefixComplexity x`. -/
lemma prefixComplexity_le {x p : List Bool} (h : x ∈ univPrefixMachine p []) :
    prefixComplexity x ≤ p.length :=
  prefixComplexityCond_le h

/-- `Computability.prefixComplexityCond x y ≤ n` holds if and only if there exists a program `p` of
length at most `n` producing `x` from `y` on `Computability.univPrefixMachine`. -/
lemma prefixComplexityCond_le_iff {x y : List Bool} {n : ℕ} :
    prefixComplexityCond x y ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ univPrefixMachine p y := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp, hx⟩ ↦ (prefixComplexityCond_le hx).trans hp⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  exact ⟨p, hlen.le.trans h, hx⟩

/-- `Computability.prefixComplexity x ≤ n` holds if and only if there exists a program `p` of
length at most `n` producing `x` from `[]` on `Computability.univPrefixMachine`. -/
lemma prefixComplexity_le_iff {x : List Bool} {n : ℕ} :
    prefixComplexity x ≤ n ↔ ∃ p : List Bool, p.length ≤ n ∧ x ∈ univPrefixMachine p [] :=
  prefixComplexityCond_le_iff

end ComplexityDefs

section LengthLowerBoundsAndInvariance

open scoped KolmogorovComplexity

/-- Exact conditional plain length lower bound $C(|x| \mid y) \le C(x \mid y)$ for all binary words
`x` and `y`. -/
theorem plainComplexityCond_length_le (x y : List Bool) :
    plainComplexityNatCond x.length y ≤ plainComplexityCond x y := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x y
  rw [plainComplexityNatCond_def]
  exact (plainComplexityCond_le (mem_univPlainMachine_false_tail hx)).trans
    ((length_false_cons_tail_of_mem_univPlainMachine hx).trans hlen).le

/-- Exact unconditional plain length lower bound $C(|x|) \le C(x)$ for every binary word `x`. -/
theorem plainComplexityNat_le_plainComplexity (x : List Bool) :
    plainComplexityNat x.length ≤ plainComplexity x :=
  plainComplexityCond_length_le x []

/-- Exact conditional prefix-free length lower bound $K(|x| \mid y) \le K(x \mid y)$ for all binary
words `x` and `y`. -/
theorem prefixComplexityCond_length_le (x y : List Bool) :
    prefixComplexityNatCond x.length y ≤ prefixComplexityCond x y := by
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  rw [prefixComplexityNatCond_def]
  exact (prefixComplexityCond_le (mem_univPrefixMachine_false_tail hx)).trans
    ((length_false_cons_tail_of_mem_univPrefixMachine hx).trans hlen).le

/-- Exact unconditional prefix-free length lower bound $K(|x|) \le K(x)$ for every binary word
`x`. -/
theorem prefixComplexityNat_le_prefixComplexity (x : List Bool) :
    prefixComplexityNat x.length ≤ prefixComplexity x :=
  prefixComplexityCond_length_le x []

/-- Solomonoff–Kolmogorov–Chaitin machine invariance for conditional plain Kolmogorov complexity:
for every plain machine `M`, there exists `c : ℕ` such that `x ∈ M p y` implies
`plainComplexityCond x y ≤ p.length + c` for all `p x y : List Bool`. -/
theorem plainComplexityCond_le_of_isPlainMachine
    {M : List Bool → List Bool →. List Bool} (hM : IsPlainMachine M) :
    ∃ c : ℕ, ∀ p x y : List Bool, x ∈ M p y → plainComplexityCond x y ≤ p.length + c := by
  obtain ⟨π, hπ⟩ := universal_univPlainMachine hM
  refine ⟨π.length, fun p x y hx ↦ ?_⟩
  rw [← hπ p y] at hx
  have hle := plainComplexityCond_le hx
  rw [List.length_append] at hle; omega

/-- Machine invariance for unconditional plain Kolmogorov complexity: for every plain machine `M`,
there exists `c : ℕ` such that `x ∈ M p []` implies `plainComplexity x ≤ p.length + c` for all
`p x : List Bool`. -/
theorem plainComplexity_le_of_isPlainMachine
    {M : List Bool → List Bool →. List Bool} (hM : IsPlainMachine M) :
    ∃ c : ℕ, ∀ p x : List Bool, x ∈ M p [] → plainComplexity x ≤ p.length + c := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  exact ⟨c, fun p x hx ↦ hc p x [] hx⟩

/-- Solomonoff–Kolmogorov–Chaitin machine invariance for conditional prefix-free Kolmogorov
complexity: for every prefix-free machine `M`, there exists `c : ℕ` such that `x ∈ M p y` implies
`prefixComplexityCond x y ≤ p.length + c` for all `p x y : List Bool`. -/
theorem prefixComplexityCond_le_of_isPrefixFreeMachine
    {M : List Bool → List Bool →. List Bool} (hM : IsPrefixFreeMachine M) :
    ∃ c : ℕ, ∀ p x y : List Bool, x ∈ M p y → prefixComplexityCond x y ≤ p.length + c := by
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine hM
  refine ⟨π.length, fun p x y hx ↦ ?_⟩
  rw [← hπ p y] at hx
  have hle := prefixComplexityCond_le hx
  rw [List.length_append] at hle; omega

/-- Machine invariance for unconditional prefix-free Kolmogorov complexity: for every prefix-free
machine `M`, there exists `c : ℕ` such that `x ∈ M p []` implies
`prefixComplexity x ≤ p.length + c` for all `p x : List Bool`. -/
theorem prefixComplexity_le_of_isPrefixFreeMachine
    {M : List Bool → List Bool →. List Bool} (hM : IsPrefixFreeMachine M) :
    ∃ c : ℕ, ∀ p x : List Bool, x ∈ M p [] → prefixComplexity x ≤ p.length + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  exact ⟨c, fun p x hx ↦ hc p x [] hx⟩

/-- Applying a computable total function `f : List Bool → List Bool` increases conditional plain
Kolmogorov complexity by at most a uniform additive constant:
`∃ c, ∀ x y, plainComplexityCond (f x) y ≤ plainComplexityCond x y + c`. -/
theorem plainComplexityCond_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexityCond (f x) y ≤ plainComplexityCond x y + c := by
  have hM : IsPlainMachine (fun p y ↦ (univPlainMachine p y).map f) :=
    isPlainMachine_iff.mpr
      (Partrec.map (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        (hf.comp Computable.snd).to₂)
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexityCond x y
  exact (hc p (f x) y (Part.mem_map f hx)).trans (by omega)

/-- Applying a computable total function `f : List Bool → List Bool` increases unconditional plain
Kolmogorov complexity by at most a uniform additive constant:
`∃ c, ∀ x, plainComplexity (f x) ≤ plainComplexity x + c`. -/
theorem plainComplexity_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x : List Bool, plainComplexity (f x) ≤ plainComplexity x + c := by
  obtain ⟨c, hc⟩ := plainComplexityCond_map_le hf
  exact ⟨c, fun x ↦ hc x []⟩

/-- Applying a computable total function `f : List Bool → List Bool` increases conditional
prefix-free Kolmogorov complexity by at most a uniform additive constant:
`∃ c, ∀ x y, prefixComplexityCond (f x) y ≤ prefixComplexityCond x y + c`. -/
theorem prefixComplexityCond_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexityCond (f x) y ≤ prefixComplexityCond x y + c := by
  have hM : IsPrefixFreeMachine (fun p y ↦ (univPrefixMachine p y).map f) :=
    isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        (Partrec.map (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
          (hf.comp Computable.snd).to₂),
        fun y p₁ hp₁ p₂ hp₂ hpref ↦
          isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom y p₁ hp₁ p₂ hp₂ hpref⟩
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  exact (hc p (f x) y (Part.mem_map f hx)).trans (by omega)

/-- Applying a computable total function `f : List Bool → List Bool` increases unconditional
prefix-free Kolmogorov complexity by at most a uniform additive constant:
`∃ c, ∀ x, prefixComplexity (f x) ≤ prefixComplexity x + c`. -/
theorem prefixComplexity_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x : List Bool, prefixComplexity (f x) ≤ prefixComplexity x + c := by
  obtain ⟨c, hc⟩ := prefixComplexityCond_map_le hf
  exact ⟨c, fun x ↦ hc x []⟩

/-- Joint uniform monotonicity of conditional and unconditional plain and prefix-free Kolmogorov
complexities under any computable total map `f : List Bool → List Bool`: a single constant `c : ℕ`
simultaneously bounds $C(f(x) \mid y) \le C(x \mid y) + c$, $C(f(x)) \le C(x) + c$,
$K(f(x) \mid y) \le K(x \mid y) + c$, and $K(f(x)) \le K(x) + c$ for all `x y : List Bool`. -/
theorem exists_complexity_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ x y : List Bool,
      plainComplexityCond (f x) y ≤ plainComplexityCond x y + c ∧
        plainComplexity (f x) ≤ plainComplexity x + c ∧
        prefixComplexityCond (f x) y ≤ prefixComplexityCond x y + c ∧
        prefixComplexity (f x) ≤ prefixComplexity x + c := by
  obtain ⟨c₁, hc₁⟩ := plainComplexityCond_map_le hf
  obtain ⟨c₂, hc₂⟩ := prefixComplexityCond_map_le hf
  refine ⟨max c₁ c₂, fun x y ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hc₁ x y).trans (Nat.add_le_add_left (le_max_left c₁ c₂) _)
  · exact (hc₁ x []).trans (Nat.add_le_add_left (le_max_left c₁ c₂) _)
  · exact (hc₂ x y).trans (Nat.add_le_add_left (le_max_right c₁ c₂) _)
  · exact (hc₂ x []).trans (Nat.add_le_add_left (le_max_right c₁ c₂) _)

/-- Conditional plain Kolmogorov complexity is bounded above by unconditional plain Kolmogorov
complexity up to a uniform additive constant: `∃ c, ∀ x y, C(x ∣ y) ≤ C(x) + c`. -/
theorem plainComplexityCond_le_plainComplexity :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexityCond x y ≤ plainComplexity x + c := by
  have hM : IsPlainMachine (fun p _ ↦ univPlainMachine p []) :=
    isPlainMachine_iff.mpr
      (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPlainMachine)
        Computable.fst (Computable.const []))
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_plainComplexity x
  exact (hc p x y hx).trans (by omega)

/-- Conditional prefix-free Kolmogorov complexity is bounded above by unconditional prefix-free
Kolmogorov complexity up to a uniform additive constant: `∃ c, ∀ x y, K(x ∣ y) ≤ K(x) + c`. -/
theorem prefixComplexityCond_le_prefixComplexity :
    ∃ c : ℕ, ∀ x y : List Bool, prefixComplexityCond x y ≤ prefixComplexity x + c := by
  have hM : IsPrefixFreeMachine (fun p _ ↦ univPrefixMachine p []) :=
    isPrefixFreeMachine_iff.mpr
      ⟨isPlainMachine_iff.mpr
        (Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
          Computable.fst (Computable.const [])),
        fun _ ↦ isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []⟩
  obtain ⟨c, hc⟩ := prefixComplexityCond_le_of_isPrefixFreeMachine hM
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexity x
  exact (hc p x y hx).trans (by omega)

/-- Conditional plain Kolmogorov complexity is bounded above by conditional prefix-free Kolmogorov
complexity up to a uniform additive constant: `∃ c, ∀ x y, C(x ∣ y) ≤ K(x ∣ y) + c`. -/
theorem plainComplexityCond_le_prefixComplexityCond :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexityCond x y ≤ prefixComplexityCond x y + c := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_of_isPlainMachine isPlainMachine_univPrefixMachine
  refine ⟨c, fun x y ↦ ?_⟩
  obtain ⟨p, hlen, hx⟩ := exists_prog_prefixComplexityCond x y
  exact (hc p x y hx).trans (by omega)

/-- Unconditional plain Kolmogorov complexity is bounded above by unconditional prefix-free
Kolmogorov complexity up to a uniform additive constant: `∃ c, ∀ x, C(x) ≤ K(x) + c`. -/
theorem plainComplexity_le_prefixComplexity :
    ∃ c : ℕ, ∀ x : List Bool, plainComplexity x ≤ prefixComplexity x + c := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_prefixComplexityCond
  exact ⟨c, fun x ↦ hc x []⟩

/-- Plain Kolmogorov complexity is asymptotically bounded above by prefix-free Kolmogorov
complexity up to an additive constant ($C \le^+ K$). -/
theorem asymptoticLe_plainComplexity_prefixComplexity :
    plainComplexity ≤⁺ prefixComplexity :=
  asymptoticLe_iff.mpr plainComplexity_le_prefixComplexity

/-- Unconditional plain Kolmogorov complexity is bounded above by word length up to a uniform
additive constant: `∃ c, ∀ x, C(x) ≤ |x| + c`. -/
theorem plainComplexity_le_length :
    ∃ c : ℕ, ∀ x : List Bool, plainComplexity x ≤ x.length + c := by
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine isPlainMachine_fst
  exact ⟨c, fun x ↦ hc x x (Part.mem_some x)⟩

/-- Plain Kolmogorov complexity is asymptotically bounded above by word length up to an additive
constant ($C(x) \le^+ |x|$). -/
theorem asymptoticLe_plainComplexity_length :
    plainComplexity ≤⁺ List.length :=
  asymptoticLe_iff.mpr plainComplexity_le_length

end LengthLowerBoundsAndInvariance

end Computability

end

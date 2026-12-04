module

public import PaperLib.Computability.AlgorithmicRandomness.Basic

import TauCeti.Computability.RE

/-!
# Effective Regular Second-Countable Spaces and Effectively Open Sets

This module develops effective regular second-countable topological spaces and effectively open
(`\Sigma^0_1`) sets in `Computability`, following Lacombe, Weihrauch (*Computable Analysis*, 2000),
Grubba--Schröder--Weihrauch (2007), and Hoyrup--Rojas (2009):

- `Computability.EffectiveRegularSpace`, `Computability.basisInterList`,
  `Computability.secondCountableTopology_of_effectiveRegularSpace`: indexed countable open basis
  with computable intersection, monotone inner shrinking, closed approximations with uniformly c.e.
  complements, computable list intersection, and second-countability.
- `Computability.IsSigma01`, `Computability.IsUniformSigma01`,
  `Computability.isUniformSigma01_finInter_list`,
  `Computability.isUniformSigma01_compl_biUnion_closedApprox`: `\Sigma^0_1` sets and uniform
  families, closure under computable pullbacks, unions, finite list intersections, and complements
  of finite unions of closed approximations.
- `Computability.instEffectiveRegularSpaceBool`, `Computability.instEffectiveRegularSpacePiNat`,
  `Computability.singleCoordBasisCode`: instances on `Bool` and countable products `ℕ → Y`.
- `Computability.isUniformSigma01_iff_isUniformCEOpenSeq`,
  `Computability.isSigma01_iff_exists_rePred_wordCylinder`,
  `Computability.exists_not_isSigma01_cantor`: Cantor-space cylinder equivalence and open
  non-`\Sigma^0_1` witnesses under standard Lean axioms.

## Main declarations

- `Computability.EffectiveRegularSpace`, `Computability.basisInterList`,
  `Computability.secondCountableTopology_of_effectiveRegularSpace`.
- `Computability.IsSigma01`, `Computability.IsUniformSigma01`,
  `Computability.isUniformSigma01_finInter_list`,
  `Computability.isUniformSigma01_compl_biUnion_closedApprox`.
- `Computability.instEffectiveRegularSpaceBool`, `Computability.instEffectiveRegularSpacePiNat`,
  `Computability.singleCoordBasisCode`.
- `Computability.isUniformSigma01_iff_isUniformCEOpenSeq`,
  `Computability.isSigma01_iff_exists_rePred_wordCylinder`,
  `Computability.exists_not_isSigma01_cantor`.
-/

public section

namespace Computability

section ComputableHelpers

private lemma computable_list_foldr {α β σ : Type*}
    [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α → β × σ → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable₂ h) :
    Computable fun a ↦ (f a).foldr (fun b s ↦ h a (b, s)) (g a) := by
  have hrev : Computable fun a ↦ (f a).reverse := Computable.list_reverse.comp hf
  have hstep := Computable.option_casesOn (α := α × (ℕ × σ))
    (Computable.list_getElem?.comp (hrev.comp Computable.fst) (Computable.fst.comp Computable.snd))
    (Computable.snd.comp Computable.snd)
    (hh.comp (Computable.fst.comp Computable.fst)
      (Computable.snd.pair (Computable.snd.comp (Computable.snd.comp Computable.fst)))).to₂
  have hrec := Computable.nat_rec (α := α × ℕ) Computable.snd (hg.comp Computable.fst)
    (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  refine (hrec.comp (Computable.id.pair (Computable.list_length.comp hrev))).of_eq fun a ↦ ?_
  have hfold : ∀ (R : List β) (k : ℕ),
      Nat.rec (motive := fun _ ↦ σ) (g a)
        (fun k ih ↦ Option.rec ih (fun b ↦ h a (b, ih)) R[k]?) k =
      (R.take k).foldl (fun s b ↦ h a (b, s)) (g a) := fun R k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only; rw [ih]
      by_cases hk : k < R.length
      · rw [List.getElem?_eq_getElem hk, List.take_succ_eq_append_getElem hk, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      · have hle : R.length ≤ k := not_lt.mp hk
        rw [List.getElem?_eq_none hle, List.take_of_length_le hle,
          List.take_of_length_le (hle.trans (Nat.le_succ k))]
  dsimp only [id]
  rw [hfold (f a).reverse (f a).reverse.length, List.take_length, List.foldl_reverse]

private lemma computable_list_map {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → β → σ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ (f a).map (g a) :=
  (computable_list_foldr hf (Computable.const ([] : List σ))
    (Computable.list_cons.comp (hg.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun _ ↦ by simp

private lemma computablePred_eq_true {α : Type*} [Primcodable α] {f : α → Bool}
    (hf : Computable f) : ComputablePred fun a ↦ f a = true :=
  Computable.computablePred (p := fun a ↦ f a = true) (hf.of_eq fun a ↦ by simp)

private lemma computablePred_encode_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a ↦ f a = g a :=
  (Computable.computablePred
    (Primrec.eq.decide.to_comp.comp (Computable.encode.comp hf) (Computable.encode.comp hg))).of_eq
    fun _ ↦ Encodable.encode_inj

private lemma computablePred_mem_list {α β : Type*} [Primcodable α] [Primcodable β]
    {x : α → β} {L : α → List β} (hx : Computable x) (hL : Computable L) :
    ComputablePred fun a ↦ x a ∈ L a := by
  have hfold : Computable fun a ↦
      (L a).foldr (fun b acc ↦
        decide (Encodable.encode b = Encodable.encode (x a)) || acc) false :=
    computable_list_foldr hL (Computable.const false)
      (Primrec.or.to_comp.comp
        (Primrec.eq.decide.to_comp.comp
          (Computable.encode.comp (Computable.fst.comp Computable.snd))
          (Computable.encode.comp (hx.comp Computable.fst)))
        (Computable.snd.comp Computable.snd)).to₂
  refine (computablePred_eq_true hfold).of_eq fun a ↦ ?_
  induction L a with
  | nil => simp
  | cons b M ih =>
    simp only [List.foldr_cons, Bool.or_eq_true, decide_eq_true_eq, Encodable.encode_inj, ih,
      List.mem_cons]
    tauto

private lemma exists_code_rePred {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ c : Nat.Partrec.Code, ∀ a : α, p a ↔ (c.eval (Encodable.encode a)).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp
  refine ⟨c, fun a ↦ ?_⟩
  have hev := congr_fun hc (Encodable.encode a)
  simp only [Encodable.encodek] at hev
  rw [hev, Part.dom_iff_mem]; simp

private lemma rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : REPred p) {f : β → α} (hf : Computable f) :
    REPred fun b ↦ p (f b) := hp.comp hf

private lemma dom_assert_unit {P : Prop} :
    (Part.assert P fun _ ↦ Part.some ()).Dom ↔ P := by
  rw [Part.dom_iff_mem]; simp

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∧ q a :=
  (hp.bind (hq.comp Computable.fst).to₂).dom_re.of_eq fun a ↦ by simp [dom_assert_unit]

private lemma rePred_or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred fun a ↦ p a ∨ q a := by
  obtain ⟨k, hk, hdom⟩ := Partrec.merge' hp hq
  exact hk.dom_re.of_eq fun a ↦ by simpa [dom_assert_unit] using (hdom a).2

private lemma rePred_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (hp : REPred p) : REPred fun a ↦ ∃ b : β, p (a, b) := by
  have hstep : Partrec fun x : α × ℕ ↦
      (Part.ofOption (Encodable.decode (α := β) x.2)).bind fun b ↦
        Part.assert (p (x.1, b)) fun _ ↦ Part.some () :=
    (Computable.ofOption (Computable.decode.comp Computable.snd)).bind
      (hp.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).to₂
  obtain ⟨c, hdom⟩ := exists_code_rePred hstep.dom_re
  have hprim : Primrec fun x : α × ℕ ↦
      (c.evaln x.2.unpair.1 (Encodable.encode (x.1, x.2.unpair.2))).isSome :=
    Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair (Primrec.const c)).pair
        (Primrec.encode.comp
          (Primrec.fst.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
  refine (ComputablePred.rePred_exists
    (p := fun (a : α) (m : ℕ) ↦
      (c.evaln m.unpair.1 (Encodable.encode (a, m.unpair.2))).isSome = true)
    (computablePred_eq_true hprim.to_comp)).of_eq fun a ↦ ?_
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
    have hd := (hdom (a, m.unpair.2)).mpr
      (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)
    obtain ⟨hd₁, hd₂⟩ := Part.bind_dom.mp hd
    rw [dom_assert_unit] at hd₂
    exact ⟨(Part.ofOption (Encodable.decode (α := β) m.unpair.2)).get hd₁, hd₂⟩
  · rintro ⟨b, hpb⟩
    have hd : (c.eval (Encodable.encode (a, Encodable.encode b))).Dom := by
      rw [← hdom]
      exact Part.bind_dom.mpr ⟨by simp [Encodable.encodek],
        by simp [Encodable.encodek, dom_assert_unit, hpb]⟩
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    refine ⟨Nat.pair s (Encodable.encode b), ?_⟩
    simp only [Nat.unpair_pair, Option.isSome_iff_exists]
    exact ⟨v, hs⟩

private lemma rePred_forall_mem_list {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    REPred fun L : List α ↦ ∀ a ∈ L, p a := by
  obtain ⟨c, hc_dom⟩ := exists_code_rePred hp
  have hdom : ∀ a : α, p a ↔ ∃ s : ℕ, (c.evaln s (Encodable.encode a)).isSome = true := fun a ↦ by
    rw [hc_dom a, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete, Option.isSome_iff_exists]
    exact ⟨fun ⟨v, s, hs⟩ ↦ ⟨s, v, hs⟩, fun ⟨s, v, hs⟩ ↦ ⟨v, s, hs⟩⟩
  have hstep : Primrec₂ fun (x : List α × ℕ) (a_acc : α × Bool) ↦
      (c.evaln x.2 (Encodable.encode a_acc.1)).isSome && a_acc.2 :=
    (Primrec.and.comp
      (Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
        ((Primrec.snd.comp Primrec.fst).pair (Primrec.const c)).pair
          (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  have hprim : Primrec fun x : List α × ℕ ↦
      x.1.foldr (fun a acc ↦ (c.evaln x.2 (Encodable.encode a)).isSome && acc) true :=
    Primrec.list_foldr Primrec.fst (Primrec.const true) hstep
  refine (ComputablePred.rePred_exists
    (p := fun (L : List α) (s : ℕ) ↦
      L.foldr (fun a acc ↦ (c.evaln s (Encodable.encode a)).isSome && acc) true = true)
    (computablePred_eq_true hprim.to_comp)).of_eq fun L ↦ ?_
  have hfold_iff : ∀ (M : List α) (s : ℕ),
      M.foldr (fun a acc ↦ (c.evaln s (Encodable.encode a)).isSome && acc) true = true ↔
        ∀ a ∈ M, (c.evaln s (Encodable.encode a)).isSome = true := fun M s ↦ by
    induction M with
    | nil => simp
    | cons a M ih => simp [ih]
  simp only [hfold_iff]
  refine ⟨fun ⟨s, hs⟩ a ha ↦ (hdom a).mpr ⟨s, hs a ha⟩, fun h ↦ ?_⟩
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a M ih =>
    obtain ⟨s₁, hs₁⟩ := (hdom a).mp (h a List.mem_cons_self)
    obtain ⟨s₂, hs₂⟩ := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    refine ⟨max s₁ s₂, fun b hb ↦ ?_⟩
    rcases List.mem_cons.mp hb with rfl | hbM
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs₁
      exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_left s₁ s₂) hv⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs₂ b hbM)
      exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_right s₁ s₂) hv⟩

end ComputableHelpers

section EffectiveRegularSpaceClass

/-- An effective regular second-countable topological space equipped with an indexed countable
open basis `basisOpen`, codes for `∅` and `Set.univ`, computable binary intersection `basisInter`,
computable monotone inner shrinking `basisShrink`, and closed sets `closedApprox` sandwiching the
shrunk basic opens inside `basisOpen k` with uniformly c.e. basic-open complements. -/
class EffectiveRegularSpace (X : Type*) [TopologicalSpace X] where
  /-- Indexed countable open basis of `X`. -/
  basisOpen : ℕ → Set X
  /-- The indexed family `basisOpen` forms a topological basis of `X`. -/
  isTopologicalBasis_range_basisOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basisOpen))
  /-- Distinguished code for the empty basic open set. -/
  basisEmpty : ℕ
  /-- `basisOpen basisEmpty` is empty. -/
  basisOpen_basisEmpty : basisOpen basisEmpty = ∅
  /-- Distinguished code for the whole space `Set.univ`. -/
  basisUniv : ℕ
  /-- `basisOpen basisUniv` is the whole space. -/
  basisOpen_basisUniv : basisOpen basisUniv = Set.univ
  /-- Effective binary intersection on basic open codes. -/
  basisInter : ℕ → ℕ → ℕ
  /-- Computability of `basisInter`. -/
  computable_basisInter : Computable₂ basisInter
  /-- `basisInter` represents exact set intersection of basic opens. -/
  basisOpen_basisInter : ∀ i j : ℕ, basisOpen (basisInter i j) = basisOpen i ∩ basisOpen j
  /-- Effective monotone inner shrinking sequence of basic open codes. -/
  basisShrink : ℕ → ℕ → ℕ
  /-- Computability of `basisShrink`. -/
  computable_basisShrink : Computable₂ basisShrink
  /-- Monotonicity of `t ↦ basisOpen (basisShrink k t)`. -/
  monotone_basisOpen_basisShrink : ∀ k : ℕ, Monotone (fun t : ℕ ↦ basisOpen (basisShrink k t))
  /-- Exhaustion of `basisOpen k` by its shrunk basic open subsets. -/
  iUnion_basisOpen_basisShrink : ∀ k : ℕ, (⋃ t : ℕ, basisOpen (basisShrink k t)) = basisOpen k
  /-- Closed sets sandwiching the shrunk basic open subsets inside `basisOpen k`. -/
  closedApprox : ℕ → ℕ → Set X
  /-- Closedness of `closedApprox k t`. -/
  isClosed_closedApprox : ∀ k t : ℕ, IsClosed (closedApprox k t)
  /-- Each shrunk basic open sits inside `closedApprox k t`. -/
  basisOpen_basisShrink_subset_closedApprox :
    ∀ k t : ℕ, basisOpen (basisShrink k t) ⊆ closedApprox k t
  /-- Each `closedApprox k t` sits inside `basisOpen k`. -/
  closedApprox_subset_basisOpen : ∀ k t : ℕ, closedApprox k t ⊆ basisOpen k
  /-- Uniformly c.e. basic-open exhaustion of `(closedApprox k t)ᶜ`. -/
  exists_rePred_compl_closedApprox :
    ∃ R : (ℕ × ℕ) × ℕ → Prop, REPred R ∧
      ∀ k t : ℕ, (closedApprox k t)ᶜ = ⋃ (j : ℕ) (_ : R ((k, t), j)), basisOpen j

attribute [simp] EffectiveRegularSpace.basisOpen_basisEmpty
  EffectiveRegularSpace.basisOpen_basisUniv
  EffectiveRegularSpace.basisOpen_basisInter
  EffectiveRegularSpace.iUnion_basisOpen_basisShrink

/-- Every basic open set `EffectiveRegularSpace.basisOpen k` is open in `X`. -/
theorem isOpen_basisOpen {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X] (k : ℕ) :
    IsOpen (EffectiveRegularSpace.basisOpen (X := X) k) :=
  EffectiveRegularSpace.isTopologicalBasis_range_basisOpen.isOpen ⟨k, rfl⟩

/-- Every basic open set `EffectiveRegularSpace.basisOpen k` is measurable in an
`OpensMeasurableSpace`. -/
theorem measurableSet_basisOpen {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (k : ℕ) :
    MeasurableSet (EffectiveRegularSpace.basisOpen (X := X) k) :=
  (isOpen_basisOpen k).measurableSet

/-- Every closed approximation `EffectiveRegularSpace.closedApprox k t` is closed in `X`. -/
theorem isClosed_closedApprox {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]
    (k t : ℕ) : IsClosed (EffectiveRegularSpace.closedApprox (X := X) k t) :=
  EffectiveRegularSpace.isClosed_closedApprox k t

/-- Every closed approximation `EffectiveRegularSpace.closedApprox k t` is measurable in an
`OpensMeasurableSpace`. -/
theorem measurableSet_closedApprox {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (k t : ℕ) :
    MeasurableSet (EffectiveRegularSpace.closedApprox (X := X) k t) :=
  (isClosed_closedApprox k t).measurableSet

/-- Every `EffectiveRegularSpace` has a second-countable topology. -/
theorem secondCountableTopology_of_effectiveRegularSpace (X : Type*) [TopologicalSpace X]
    [EffectiveRegularSpace X] : SecondCountableTopology X :=
  EffectiveRegularSpace.isTopologicalBasis_range_basisOpen.secondCountableTopology
    (Set.countable_range _)

/-- Finite intersection code for a list of basic open codes in `X`. -/
def basisInterList (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X] (L : List ℕ) : ℕ :=
  L.foldr (EffectiveRegularSpace.basisInter X) (EffectiveRegularSpace.basisUniv X)

/-- Definitional unfolding of `Computability.basisInterList`. -/
lemma basisInterList_def (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X]
    (L : List ℕ) :
    basisInterList X L =
      L.foldr (EffectiveRegularSpace.basisInter X) (EffectiveRegularSpace.basisUniv X) := by rfl

@[simp]
lemma basisInterList_nil (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X] :
    basisInterList X [] = EffectiveRegularSpace.basisUniv X := by rfl

@[simp]
lemma basisInterList_cons (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X]
    (k : ℕ) (L : List ℕ) :
    basisInterList X (k :: L) =
      EffectiveRegularSpace.basisInter X k (basisInterList X L) := by rfl

/-- `Computability.basisInterList` is computable on `List ℕ`. -/
theorem computable_basisInterList (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X] :
    Computable (basisInterList X) :=
  computable_list_foldr Computable.id (Computable.const (EffectiveRegularSpace.basisUniv X))
    ((EffectiveRegularSpace.computable_basisInter (X := X)).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)).to₂

/-- `basisOpen (basisInterList X L)` equals `⋂ k ∈ L, basisOpen k`. -/
@[simp]
theorem basisOpen_basisInterList (X : Type*) [TopologicalSpace X] [EffectiveRegularSpace X]
    (L : List ℕ) :
    EffectiveRegularSpace.basisOpen (X := X) (basisInterList X L) =
      ⋂ k ∈ L, EffectiveRegularSpace.basisOpen (X := X) k := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

end EffectiveRegularSpaceClass

section Sigma01

variable {X : Type*} [TopologicalSpace X] [EffectiveRegularSpace X]

/-- A subset `U : Set X` of an effective regular space is effectively open (`\Sigma^0_1`) if it is
the union of basic open sets over a recursively enumerable set of codes. -/
def IsSigma01 (U : Set X) : Prop :=
  ∃ R : ℕ → Prop, REPred R ∧ U = ⋃ (k : ℕ) (_ : R k), EffectiveRegularSpace.basisOpen k

/-- Definitional unfolding of `Computability.IsSigma01`. -/
lemma isSigma01_def (U : Set X) :
    IsSigma01 U =
      (∃ R : ℕ → Prop, REPred R ∧ U = ⋃ (k : ℕ) (_ : R k), EffectiveRegularSpace.basisOpen k) := by
  rfl

/-- Logical characterization of `Computability.IsSigma01`. -/
@[simp, grind =]
lemma isSigma01_iff {U : Set X} :
    IsSigma01 U ↔
      ∃ R : ℕ → Prop, REPred R ∧ U = ⋃ (k : ℕ) (_ : R k), EffectiveRegularSpace.basisOpen k := by
  rfl

/-- An indexed family `U : ι → Set X` over a `Primcodable` index type `ι` is uniformly `\Sigma^0_1`
if a single `REPred R : ι × ℕ → Prop` enumerates basic open codes for every `U i`. -/
def IsUniformSigma01 {ι : Type*} [Primcodable ι] (U : ι → Set X) : Prop :=
  ∃ R : ι × ℕ → Prop, REPred R ∧
    ∀ i : ι, U i = ⋃ (k : ℕ) (_ : R (i, k)), EffectiveRegularSpace.basisOpen k

/-- Definitional unfolding of `Computability.IsUniformSigma01`. -/
lemma isUniformSigma01_def {ι : Type*} [Primcodable ι] (U : ι → Set X) :
    IsUniformSigma01 U = (∃ R : ι × ℕ → Prop, REPred R ∧
      ∀ i : ι, U i = ⋃ (k : ℕ) (_ : R (i, k)), EffectiveRegularSpace.basisOpen k) := by rfl

/-- Logical characterization of `Computability.IsUniformSigma01`. -/
@[simp, grind =]
lemma isUniformSigma01_iff {ι : Type*} [Primcodable ι] {U : ι → Set X} :
    IsUniformSigma01 U ↔ ∃ R : ι × ℕ → Prop, REPred R ∧
      ∀ i : ι, U i = ⋃ (k : ℕ) (_ : R (i, k)), EffectiveRegularSpace.basisOpen k := by rfl

/-- Every `\Sigma^0_1` subset of `X` is open. -/
theorem IsSigma01.isOpen {U : Set X} (hU : IsSigma01 U) : IsOpen U := by
  obtain ⟨R, -, rfl⟩ := hU; exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ isOpen_basisOpen k

/-- Every `\Sigma^0_1` subset of `X` is measurable in an `OpensMeasurableSpace`. -/
theorem IsSigma01.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} (hU : IsSigma01 U) : MeasurableSet U := hU.isOpen.measurableSet

/-- Each fiber `U i` of a uniformly `\Sigma^0_1` family is `\Sigma^0_1`. -/
theorem IsUniformSigma01.isSigma01 {ι : Type*} [Primcodable ι]
    {U : ι → Set X} (hU : IsUniformSigma01 U) (i : ι) : IsSigma01 (U i) := by
  obtain ⟨R, hR, hEq⟩ := hU
  exact ⟨fun k ↦ R (i, k), rePred_comp hR ((Computable.const i).pair Computable.id), hEq i⟩

/-- Each fiber `U i` of a uniformly `\Sigma^0_1` family is open in `X`. -/
theorem IsUniformSigma01.isOpen {ι : Type*} [Primcodable ι]
    {U : ι → Set X} (hU : IsUniformSigma01 U) (i : ι) : IsOpen (U i) := (hU.isSigma01 i).isOpen

/-- Each fiber `U i` of a uniformly `\Sigma^0_1` family is measurable in an
`OpensMeasurableSpace`. -/
theorem IsUniformSigma01.measurableSet {ι : Type*} [Primcodable ι]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : ι → Set X} (hU : IsUniformSigma01 U) (i : ι) : MeasurableSet (U i) :=
  (hU.isOpen i).measurableSet

/-- The empty subset `∅ : Set X` is `\Sigma^0_1`. -/
theorem isSigma01_empty : IsSigma01 (∅ : Set X) :=
  ⟨fun _ ↦ False,
    (Computable.computablePred (p := fun _ : ℕ ↦ False) (Computable.const false)).to_re, by simp⟩

/-- The whole space `Set.univ : Set X` is `\Sigma^0_1`. -/
theorem isSigma01_univ : IsSigma01 (Set.univ : Set X) :=
  ⟨fun k ↦ k = EffectiveRegularSpace.basisUniv X,
    (computablePred_encode_eq Computable.id
      (Computable.const (EffectiveRegularSpace.basisUniv X))).to_re, by ext x; simp⟩

/-- Every basic open set `EffectiveRegularSpace.basisOpen k` is `\Sigma^0_1`. -/
theorem isSigma01_basisOpen (k : ℕ) : IsSigma01 (EffectiveRegularSpace.basisOpen (X := X) k) :=
  ⟨fun j ↦ j = k, (computablePred_encode_eq Computable.id (Computable.const k)).to_re,
    by ext x; simp⟩

/-- Pulling back a uniformly `\Sigma^0_1` family along a computable map `f : ι' → ι` yields a
uniformly `\Sigma^0_1` family. -/
theorem IsUniformSigma01.comp_computable {ι' ι : Type*} [Primcodable ι'] [Primcodable ι]
    {U : ι → Set X} (hU : IsUniformSigma01 U) {f : ι' → ι} (hf : Computable f) :
    IsUniformSigma01 (fun i' ↦ U (f i')) := by
  obtain ⟨R, hR, hEq⟩ := hU
  exact ⟨fun p ↦ R (f p.1, p.2),
    rePred_comp hR ((hf.comp Computable.fst).pair Computable.snd), fun i' ↦ hEq (f i')⟩

/-- Uniform `\Sigma^0_1` families are closed under binary union. -/
theorem IsUniformSigma01.union {ι : Type*} [Primcodable ι]
    {U V : ι → Set X} (hU : IsUniformSigma01 U) (hV : IsUniformSigma01 V) :
    IsUniformSigma01 (fun i ↦ U i ∪ V i) := by
  obtain ⟨R₁, hR₁, hEq₁⟩ := hU; obtain ⟨R₂, hR₂, hEq₂⟩ := hV
  refine ⟨fun p ↦ R₁ p ∨ R₂ p, rePred_or hR₁ hR₂, fun i ↦ ?_⟩
  change U i ∪ V i = _; rw [hEq₁ i, hEq₂ i]; ext x
  simp [or_and_right, exists_or]

/-- Uniform `\Sigma^0_1` families are closed under binary intersection. -/
theorem IsUniformSigma01.inter {ι : Type*} [Primcodable ι]
    {U V : ι → Set X} (hU : IsUniformSigma01 U) (hV : IsUniformSigma01 V) :
    IsUniformSigma01 (fun i ↦ U i ∩ V i) := by
  obtain ⟨R₁, hR₁, hEq₁⟩ := hU; obtain ⟨R₂, hR₂, hEq₂⟩ := hV
  have heq : ComputablePred fun q : (ι × ℕ) × (ℕ × ℕ) ↦
      EffectiveRegularSpace.basisInter X q.2.1 q.2.2 = q.1.2 :=
    computablePred_encode_eq ((EffectiveRegularSpace.computable_basisInter (X := X)).comp
      (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.fst)
  have hbody : REPred fun q : (ι × ℕ) × (ℕ × ℕ) ↦
      R₁ (q.1.1, q.2.1) ∧ R₂ (q.1.1, q.2.2) ∧
        EffectiveRegularSpace.basisInter X q.2.1 q.2.2 = q.1.2 :=
    rePred_and (rePred_comp hR₁ ((Computable.fst.comp Computable.fst).pair
        (Computable.fst.comp Computable.snd)))
      (rePred_and (rePred_comp hR₂ ((Computable.fst.comp Computable.fst).pair
        (Computable.snd.comp Computable.snd))) heq.to_re)
  refine ⟨_, rePred_exists hbody, fun i ↦ ?_⟩
  change U i ∩ V i = _; rw [hEq₁ i, hEq₂ i]; ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, Prod.exists]
  exact ⟨fun ⟨⟨a, ha, hxa⟩, ⟨b, hb, hxb⟩⟩ ↦
      ⟨EffectiveRegularSpace.basisInter X a b, ⟨a, b, ha, hb, rfl⟩, by simp [hxa, hxb]⟩,
    fun ⟨_, ⟨a, b, ha, hb, rfl⟩, hx⟩ ↦ by
      simp only [EffectiveRegularSpace.basisOpen_basisInter, Set.mem_inter_iff] at hx
      exact ⟨⟨a, ha, hx.1⟩, ⟨b, hb, hx.2⟩⟩⟩

/-- `\Sigma^0_1` sets are closed under binary union. -/
theorem IsSigma01.union {U V : Set X} (hU : IsSigma01 U) (hV : IsSigma01 V) :
    IsSigma01 (U ∪ V) := by
  obtain ⟨R₁, hR₁, hEq₁⟩ := hU; obtain ⟨R₂, hR₂, hEq₂⟩ := hV
  exact (IsUniformSigma01.union (ι := Unit)
    ⟨fun p ↦ R₁ p.2, rePred_comp hR₁ Computable.snd, fun _ ↦ hEq₁⟩
    ⟨fun p ↦ R₂ p.2, rePred_comp hR₂ Computable.snd, fun _ ↦ hEq₂⟩).isSigma01 ()

/-- `\Sigma^0_1` sets are closed under binary intersection. -/
theorem IsSigma01.inter {U V : Set X} (hU : IsSigma01 U) (hV : IsSigma01 V) :
    IsSigma01 (U ∩ V) := by
  obtain ⟨R₁, hR₁, hEq₁⟩ := hU; obtain ⟨R₂, hR₂, hEq₂⟩ := hV
  exact (IsUniformSigma01.inter (ι := Unit)
    ⟨fun p ↦ R₁ p.2, rePred_comp hR₁ Computable.snd, fun _ ↦ hEq₁⟩
    ⟨fun p ↦ R₂ p.2, rePred_comp hR₂ Computable.snd, fun _ ↦ hEq₂⟩).isSigma01 ()

/-- Uniform `\Sigma^0_1` families are closed under countable unions indexed by `ℕ`. -/
theorem IsUniformSigma01.iUnion_nat {ι : Type*} [Primcodable ι]
    {U : ι × ℕ → Set X} (hU : IsUniformSigma01 U) :
    IsUniformSigma01 (fun i ↦ ⋃ n : ℕ, U (i, n)) := by
  obtain ⟨R, hR, hEq⟩ := hU
  have hbody : REPred fun q : (ι × ℕ) × ℕ ↦ R ((q.1.1, q.2), q.1.2) :=
    rePred_comp hR (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))
  refine ⟨fun p ↦ ∃ n : ℕ, R ((p.1, n), p.2), rePred_exists hbody, fun i ↦ ?_⟩
  ext x; simp only [hEq, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨n, k, h, hx⟩ ↦ ⟨k, ⟨n, h⟩, hx⟩, fun ⟨k, ⟨n, h⟩, hx⟩ ↦ ⟨n, k, h, hx⟩⟩

/-- Uniform `\Sigma^0_1` families are closed under bounded unions over a `REPred` predicate. -/
theorem IsUniformSigma01.biUnion_rePred {ι α : Type*} [Primcodable ι] [Primcodable α]
    {U : ι × α → Set X} (hU : IsUniformSigma01 U) {P : ι × α → Prop} (hP : REPred P) :
    IsUniformSigma01 (fun i ↦ ⋃ (a : α) (_ : P (i, a)), U (i, a)) := by
  obtain ⟨R, hR, hEq⟩ := hU
  have hbody : REPred fun q : (ι × ℕ) × α ↦ P (q.1.1, q.2) ∧ R ((q.1.1, q.2), q.1.2) :=
    rePred_and (rePred_comp hP ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (rePred_comp hR (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
        (Computable.snd.comp Computable.fst)))
  refine ⟨fun p ↦ ∃ a : α, P (p.1, a) ∧ R ((p.1, a), p.2), rePred_exists hbody, fun i ↦ ?_⟩
  ext x; simp only [hEq, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨a, hpa, k, hr, hx⟩ ↦ ⟨k, ⟨a, hpa, hr⟩, hx⟩,
    fun ⟨k, ⟨a, hpa, hr⟩, hx⟩ ↦ ⟨a, hpa, k, hr, hx⟩⟩

private lemma biInter_biUnion_eq_biUnion_pairs {α : Type*} (R : α → ℕ → Prop) (M : List α) :
    (⋂ m ∈ M, ⋃ (k : ℕ) (_ : R m k), EffectiveRegularSpace.basisOpen (X := X) k) =
      ⋃ (MKs : List (α × ℕ)) (_ : MKs.map Prod.fst = M ∧ ∀ p ∈ MKs, R p.1 p.2),
        EffectiveRegularSpace.basisOpen (X := X) (basisInterList X (MKs.map Prod.snd)) := by
  induction M with
  | nil =>
    ext x; simp only [List.not_mem_nil, Set.iInter_of_empty, Set.iInter_univ, List.map_eq_nil_iff,
      Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff]
    exact ⟨[], ⟨rfl, by simp⟩, by simp⟩
  | cons m M ih =>
    ext x; simp only [List.mem_cons, Set.iInter_iInter_eq_or_left, ih, Set.mem_inter_iff,
      Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨k, hk, hxk⟩, ⟨MKs, ⟨hfst, hall⟩, hxMKs⟩⟩
      refine ⟨(m, k) :: MKs, ⟨by simp [hfst], fun p hp ↦ ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'; exacts [hk, hall p hp']
      · simp only [List.map_cons, basisInterList_cons, EffectiveRegularSpace.basisOpen_basisInter,
          Set.mem_inter_iff]; exact ⟨hxk, hxMKs⟩
    · rintro ⟨MKs, ⟨hfst, hall⟩, hx⟩
      rcases MKs with _ | ⟨⟨m', k⟩, MKs⟩
      · simp at hfst
      · simp only [List.map_cons, List.cons.injEq] at hfst; rcases hfst with ⟨rfl, hfst⟩
        simp only [List.map_cons, basisInterList_cons, EffectiveRegularSpace.basisOpen_basisInter,
          Set.mem_inter_iff] at hx
        exact ⟨⟨k, hall (m', k) List.mem_cons_self, hx.1⟩,
          ⟨MKs, ⟨hfst, fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)⟩, hx.2⟩⟩

/-- Uniform `\Sigma^0_1` families are closed under finite intersections indexed by a computable
list-valued function `L : ι → List α`. -/
theorem isUniformSigma01_finInter_list {ι α : Type*} [Primcodable ι] [Primcodable α]
    {U : ι × α → Set X} (hU : IsUniformSigma01 U) {L : ι → List α} (hL : Computable L) :
    IsUniformSigma01 (fun i ↦ ⋂ m ∈ L i, U (i, m)) := by
  obtain ⟨R, hR, hEq⟩ := hU
  have hfst : ComputablePred fun q : (ι × ℕ) × List (α × ℕ) ↦ q.2.map Prod.fst = L q.1.1 :=
    computablePred_encode_eq
      (computable_list_map Computable.snd (Computable.fst.comp Computable.snd).to₂)
      (hL.comp (Computable.fst.comp Computable.fst))
  have hmapR : Computable fun q : (ι × ℕ) × List (α × ℕ) ↦ q.2.map (fun p ↦ ((q.1.1, p.1), p.2)) :=
    computable_list_map Computable.snd
      (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd)).to₂
  have hall : REPred fun q : (ι × ℕ) × List (α × ℕ) ↦ ∀ p ∈ q.2, R ((q.1.1, p.1), p.2) :=
    (rePred_comp (rePred_forall_mem_list hR) hmapR).of_eq fun q ↦ by
      simp only [List.mem_map]
      exact ⟨fun h p hp ↦ h ((q.1.1, p.1), p.2) ⟨p, hp, rfl⟩,
        fun h _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ h p hp⟩
  have hcode : ComputablePred fun q : (ι × ℕ) × List (α × ℕ) ↦
      basisInterList X (q.2.map Prod.snd) = q.1.2 :=
    computablePred_encode_eq ((computable_basisInterList X).comp
      (computable_list_map Computable.snd (Computable.snd.comp Computable.snd).to₂))
      (Computable.snd.comp Computable.fst)
  refine ⟨_, rePred_exists (rePred_and (rePred_and hfst.to_re hall) hcode.to_re), fun i ↦ ?_⟩
  change (⋂ m ∈ L i, U (i, m)) = _
  rw [Set.iInter₂_congr fun m _ ↦ hEq (i, m),
    biInter_biUnion_eq_biUnion_pairs (X := X) (fun m k ↦ R ((i, m), k)) (L i)]
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨MKs, hMKs, hx⟩ ↦ ⟨basisInterList X (MKs.map Prod.snd), ⟨MKs, hMKs, rfl⟩, hx⟩,
    fun ⟨_, ⟨MKs, hMKs, rfl⟩, hx⟩ ↦ ⟨MKs, hMKs, hx⟩⟩

/-- Complements of finite unions of closed approximations `closedApprox p.1 p.2` (`p ∈ P`) form a
uniformly `\Sigma^0_1` family indexed by `P : List (ℕ × ℕ)`. -/
theorem isUniformSigma01_compl_biUnion_closedApprox :
    IsUniformSigma01 (fun P : List (ℕ × ℕ) ↦
      (⋃ p ∈ P, EffectiveRegularSpace.closedApprox (X := X) p.1 p.2)ᶜ) := by
  obtain ⟨R, hR, hcompl⟩ := EffectiveRegularSpace.exists_rePred_compl_closedApprox (X := X)
  have hsingle : IsUniformSigma01
      (fun q : List (ℕ × ℕ) × (ℕ × ℕ) ↦
        (EffectiveRegularSpace.closedApprox (X := X) q.2.1 q.2.2)ᶜ) :=
    ⟨fun x ↦ R (x.1.2, x.2),
      rePred_comp hR ((Computable.snd.comp Computable.fst).pair Computable.snd),
      fun q ↦ hcompl q.2.1 q.2.2⟩
  obtain ⟨R', hR', hEq⟩ := isUniformSigma01_finInter_list hsingle Computable.id
  refine ⟨R', hR', fun P ↦ ?_⟩
  change (⋃ p ∈ P, EffectiveRegularSpace.closedApprox (X := X) p.1 p.2)ᶜ = _
  rw [Set.compl_iUnion₂]
  exact hEq P

variable (X) in
/-- The collection of all `\Sigma^0_1` subsets of an effective regular space `X` is countable. -/
theorem countable_isSigma01 : {U : Set X | IsSigma01 U}.Countable := by
  refine (Set.countable_range (fun c : Nat.Partrec.Code ↦
    ⋃ (k : ℕ) (_ : (c.eval k).Dom), EffectiveRegularSpace.basisOpen (X := X) k)).mono ?_
  rintro U ⟨R, hR, rfl⟩
  obtain ⟨c, hdom⟩ := exists_code_rePred hR
  exact ⟨c, by ext x; simp [hdom]⟩

variable (X) in
/-- Non-vacuity witness: every effective regular space admits at least one `\Sigma^0_1` subset. -/
theorem exists_isSigma01 : ∃ U : Set X, IsSigma01 U := ⟨∅, isSigma01_empty⟩

end Sigma01

section BoolInstance

/-- Canonical `EffectiveRegularSpace` structure on `Bool` using its four clopen subsets
(`0 ↦ ∅`, `1 ↦ {false}`, `2 ↦ {true}`, `_ ↦ Set.univ`). -/
instance instEffectiveRegularSpaceBool : EffectiveRegularSpace Bool where
  basisOpen | 0 => ∅ | 1 => {false} | 2 => {true} | _ => Set.univ
  isTopologicalBasis_range_basisOpen := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ _ ↦ isOpen_discrete _) fun b u hbu _ ↦ ?_
    cases b
    · exact ⟨{false}, ⟨1, rfl⟩, rfl, Set.singleton_subset_iff.mpr hbu⟩
    · exact ⟨{true}, ⟨2, rfl⟩, rfl, Set.singleton_subset_iff.mpr hbu⟩
  basisEmpty := 0
  basisOpen_basisEmpty := rfl
  basisUniv := 3
  basisOpen_basisUniv := rfl
  basisInter i j :=
    if i = 0 ∨ j = 0 then 0
    else if i = 1 then (if j = 2 then 0 else 1)
    else if i = 2 then (if j = 1 then 0 else 2)
    else if j = 1 then 1 else if j = 2 then 2 else 3
  computable_basisInter := by
    have h0f : PrimrecPred fun p : ℕ × ℕ ↦ p.1 = 0 := Primrec.eq.comp Primrec.fst (Primrec.const 0)
    have h0s : PrimrecPred fun p : ℕ × ℕ ↦ p.2 = 0 := Primrec.eq.comp Primrec.snd (Primrec.const 0)
    have h1f : PrimrecPred fun p : ℕ × ℕ ↦ p.1 = 1 := Primrec.eq.comp Primrec.fst (Primrec.const 1)
    have h2f : PrimrecPred fun p : ℕ × ℕ ↦ p.1 = 2 := Primrec.eq.comp Primrec.fst (Primrec.const 2)
    have h1s : PrimrecPred fun p : ℕ × ℕ ↦ p.2 = 1 := Primrec.eq.comp Primrec.snd (Primrec.const 1)
    have h2s : PrimrecPred fun p : ℕ × ℕ ↦ p.2 = 2 := Primrec.eq.comp Primrec.snd (Primrec.const 2)
    exact (Primrec.ite (h0f.or h0s) (Primrec.const 0) <|
      Primrec.ite h1f (Primrec.ite h2s (Primrec.const 0) (Primrec.const 1)) <|
        Primrec.ite h2f (Primrec.ite h1s (Primrec.const 0) (Primrec.const 2)) <|
          Primrec.ite h1s (Primrec.const 1) <|
            Primrec.ite h2s (Primrec.const 2) (Primrec.const 3)).to_comp
  basisOpen_basisInter i j := by
    rcases i with _ | _ | _ | i <;> rcases j with _ | _ | _ | j <;> ext b <;> cases b <;> simp
  basisShrink k _ := k
  computable_basisShrink := Computable.fst.to₂
  monotone_basisOpen_basisShrink _ _ _ _ := le_rfl
  iUnion_basisOpen_basisShrink _ := Set.iUnion_const _
  closedApprox k _ := match k with | 0 => ∅ | 1 => {false} | 2 => {true} | _ => Set.univ
  isClosed_closedApprox _ _ := isClosed_discrete _
  basisOpen_basisShrink_subset_closedApprox _ _ := Set.Subset.rfl
  closedApprox_subset_basisOpen _ _ := Set.Subset.rfl
  exists_rePred_compl_closedApprox := by
    have hp : Primrec fun k : ℕ ↦ 3 - min k 3 :=
      Primrec.nat_sub.comp (Primrec.const 3) (Primrec.nat_min.comp Primrec.id (Primrec.const 3))
    have hcp : ComputablePred fun q : (ℕ × ℕ) × ℕ ↦ q.2 = 3 - min q.1.1 3 :=
      computablePred_encode_eq Computable.snd (hp.to_comp.comp (Computable.fst.comp Computable.fst))
    refine ⟨_, hcp.to_re, fun k _ ↦ ?_⟩
    rcases k with _ | _ | _ | k <;> ext b <;> cases b <;> simp

/-- `basisOpen 0` on `Bool` is `∅`. -/
theorem basisOpen_bool_zero : EffectiveRegularSpace.basisOpen (X := Bool) 0 = ∅ := by rfl

/-- `basisOpen 1` on `Bool` is `{false}`. -/
theorem basisOpen_bool_one : EffectiveRegularSpace.basisOpen (X := Bool) 1 = {false} := by rfl

/-- `basisOpen 2` on `Bool` is `{true}`. -/
theorem basisOpen_bool_two : EffectiveRegularSpace.basisOpen (X := Bool) 2 = {true} := by rfl

/-- `basisOpen 3` on `Bool` is `Set.univ`. -/
theorem basisOpen_bool_three :
    EffectiveRegularSpace.basisOpen (X := Bool) 3 = Set.univ := by rfl

/-- `basisOpen k` on `Bool` is `Set.univ` for every `k ≥ 3`. -/
theorem basisOpen_bool_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    EffectiveRegularSpace.basisOpen (X := Bool) k = Set.univ := by
  rcases k with _ | _ | _ | k <;> [omega; omega; omega; rfl]

/-- Every subset of `Bool` is `\Sigma^0_1`. -/
theorem isSigma01_bool (s : Set Bool) : IsSigma01 s := by
  by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · convert isSigma01_basisOpen (X := Bool) 3
    rw [basisOpen_bool_three]; ext b; cases b <;> simp [hf, ht]
  · convert isSigma01_basisOpen (X := Bool) 1
    rw [basisOpen_bool_one]; ext b; cases b <;> simp [hf, ht]
  · convert isSigma01_basisOpen (X := Bool) 2
    rw [basisOpen_bool_two]; ext b; cases b <;> simp [hf, ht]
  · convert isSigma01_basisOpen (X := Bool) 0
    rw [basisOpen_bool_zero]; ext b; cases b <;> simp [hf, ht]

end BoolInstance

section PiNatInstance

/-- Code in `EffectiveRegularSpace (ℕ → Y)` for the single-coordinate basic open preimage
`{y : ℕ → Y | y n ∈ EffectiveRegularSpace.basisOpen k}`. -/
def singleCoordBasisCode (n k : ℕ) : ℕ :=
  Encodable.encode (some [(n, k)] : Option (List (ℕ × ℕ)))

/-- Definitional unfolding of `Computability.singleCoordBasisCode`. -/
lemma singleCoordBasisCode_def (n k : ℕ) :
    singleCoordBasisCode n k =
      Encodable.encode (some [(n, k)] : Option (List (ℕ × ℕ))) := by rfl

/-- `Computability.singleCoordBasisCode` is computable in `(n, k)`. -/
theorem computable_singleCoordBasisCode : Computable₂ singleCoordBasisCode :=
  (Computable.encode.comp <| Computable.option_some.comp <|
    Computable.list_cons.comp (Computable.fst.pair Computable.snd)
      (Computable.const ([] : List (ℕ × ℕ)))).to₂

private lemma isOpen_piNat_constraints {Y : Type*} [TopologicalSpace Y] [EffectiveRegularSpace Y]
    (L : List (ℕ × ℕ)) :
    IsOpen (⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.mem_cons, Set.iInter_iInter_eq_or_left]
    exact ((isOpen_basisOpen p.2).preimage (continuous_apply p.1)).inter ih

private lemma isClosed_piNat_constraints {Y : Type*} [TopologicalSpace Y] [EffectiveRegularSpace Y]
    (L : List (ℕ × ℕ)) (t : ℕ) :
    IsClosed (⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.closedApprox p.2 t}) := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.mem_cons, Set.iInter_iInter_eq_or_left]
    exact ((isClosed_closedApprox p.2 t).preimage (continuous_apply p.1)).inter ih

private lemma mem_piNat_map_shrink {Y : Type*} [TopologicalSpace Y] [EffectiveRegularSpace Y]
    (L : List (ℕ × ℕ)) (t : ℕ) (y : ℕ → Y) :
    (y ∈ ⋂ q ∈ L.map (fun p : ℕ × ℕ ↦ (p.1, EffectiveRegularSpace.basisShrink Y p.2 t)),
        {z : ℕ → Y | z q.1 ∈ EffectiveRegularSpace.basisOpen q.2}) ↔
      ∀ p ∈ L,
        y p.1 ∈ EffectiveRegularSpace.basisOpen (EffectiveRegularSpace.basisShrink Y p.2 t) := by
  simp only [Set.mem_iInter, List.mem_map, Set.mem_ofPred_eq]
  exact ⟨fun h p hp ↦ h (p.1, EffectiveRegularSpace.basisShrink Y p.2 t) ⟨p, hp, rfl⟩,
    fun h _ ⟨p, hp, hpeq⟩ ↦ hpeq ▸ h p hp⟩

/-- Canonical `EffectiveRegularSpace` structure on countable products `ℕ → Y` of an effective
regular space `Y`, decoding basic open codes via `Option (List (ℕ × ℕ))`. -/
instance instEffectiveRegularSpacePiNat (Y : Type*) [TopologicalSpace Y]
    [EffectiveRegularSpace Y] : EffectiveRegularSpace (ℕ → Y) where
  basisOpen k :=
    match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none => ∅
    | some L => ⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}
  isTopologicalBasis_range_basisOpen := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨k, rfl⟩; dsimp only
      rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
      · exact isOpen_empty
      · exact isOpen_piNat_constraints L
    · intro y u hyu hu; classical
      obtain ⟨I, v, hv, hpi⟩ := isOpen_pi_iff.mp hu y hyu
      have hex : ∀ i ∈ I, ∃ k : ℕ,
          y i ∈ EffectiveRegularSpace.basisOpen k ∧ EffectiveRegularSpace.basisOpen k ⊆ v i := by
        intro i hi
        obtain ⟨b, ⟨k, rfl⟩, hyb, hbv⟩ :=
          EffectiveRegularSpace.isTopologicalBasis_range_basisOpen.mem_nhds_iff.mp
            ((hv i hi).1.mem_nhds (hv i hi).2)
        exact ⟨k, hyb, hbv⟩
      let kc : ℕ → ℕ := fun i ↦ if hi : i ∈ I then (hex i hi).choose else 0
      let L : List (ℕ × ℕ) := I.toList.map fun i ↦ (i, kc i)
      refine ⟨⋂ p ∈ L, {z : ℕ → Y | z p.1 ∈ EffectiveRegularSpace.basisOpen p.2},
        ⟨Encodable.encode (some L : Option (List (ℕ × ℕ))), by
          dsimp only; rw [Denumerable.ofNat_encode]⟩, ?_, ?_⟩
      · simp only [L, Set.mem_iInter, List.mem_map, Finset.mem_toList, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, Set.mem_ofPred_eq]
        intro i hi
        have hkc : kc i = (hex i hi).choose := by simp [kc, hi]
        rw [hkc]; exact (hex i hi).choose_spec.1
      · intro z hz; refine hpi fun i hi ↦ (hex i hi).choose_spec.2 ?_
        have hi' : i ∈ I := hi
        simp only [L, Set.mem_iInter, List.mem_map, Finset.mem_toList, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, Set.mem_ofPred_eq] at hz
        have hkc : kc i = (hex i hi').choose := by simp [kc, hi']
        simpa only [hkc] using hz i hi'
  basisEmpty := Encodable.encode (none : Option (List (ℕ × ℕ)))
  basisOpen_basisEmpty := by rw [Denumerable.ofNat_encode]
  basisUniv := Encodable.encode (some ([] : List (ℕ × ℕ)))
  basisOpen_basisUniv := by rw [Denumerable.ofNat_encode]; simp
  basisInter i j :=
    Encodable.encode <|
      match Denumerable.ofNat (Option (List (ℕ × ℕ))) i,
          Denumerable.ofNat (Option (List (ℕ × ℕ))) j with
      | some L₁, some L₂ => some (L₁ ++ L₂)
      | _, _ => (none : Option (List (ℕ × ℕ)))
  computable_basisInter := by
    have hbody : Computable fun p : ℕ × ℕ ↦
        Option.bind (Denumerable.ofNat (Option (List (ℕ × ℕ))) p.1) fun L₁ ↦
          Option.map (fun L₂ ↦ L₁ ++ L₂) (Denumerable.ofNat (Option (List (ℕ × ℕ))) p.2) :=
      Computable.option_bind ((Computable.ofNat (Option (List (ℕ × ℕ)))).comp Computable.fst)
        (Computable.option_map
          ((Computable.ofNat (Option (List (ℕ × ℕ)))).comp (Computable.snd.comp Computable.fst))
          (Computable.list_append.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂
    exact (Computable.encode.comp hbody).to₂.of_eq fun p ↦ by
      dsimp only
      rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) p.1 with _ | L₁ <;>
        rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) p.2 with _ | L₂ <;> rfl
  basisOpen_basisInter i j := by
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) i with _ | L₁ <;>
      rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) j with _ | L₂ <;>
      rw [Denumerable.ofNat_encode]
    · simp
    · simp
    · simp
    · ext y; simp [or_imp, forall_and]
  basisShrink k t :=
    Encodable.encode <|
      match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
      | none => (none : Option (List (ℕ × ℕ)))
      | some L => some (L.map fun p : ℕ × ℕ ↦ (p.1, EffectiveRegularSpace.basisShrink Y p.2 t))
  computable_basisShrink := by
    have hmap : Computable fun pl : (ℕ × ℕ) × List (ℕ × ℕ) ↦
        pl.2.map fun q : ℕ × ℕ ↦ (q.1, EffectiveRegularSpace.basisShrink Y q.2 pl.1.2) :=
      computable_list_map Computable.snd
        ((Computable.fst.comp Computable.snd).pair
          ((EffectiveRegularSpace.computable_basisShrink (X := Y)).comp
            (Computable.snd.comp Computable.snd)
            (Computable.snd.comp (Computable.fst.comp Computable.fst)))).to₂
    have hbody : Computable fun p : ℕ × ℕ ↦
        Option.map (fun L : List (ℕ × ℕ) ↦
          L.map fun q : ℕ × ℕ ↦ (q.1, EffectiveRegularSpace.basisShrink Y q.2 p.2))
          (Denumerable.ofNat (Option (List (ℕ × ℕ))) p.1) :=
      Computable.option_map ((Computable.ofNat (Option (List (ℕ × ℕ)))).comp Computable.fst)
        hmap.to₂
    exact (Computable.encode.comp hbody).to₂.of_eq fun p ↦ by
      dsimp only; rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) p.1 with _ | L <;> rfl
  monotone_basisOpen_basisShrink k t₁ t₂ hle := by
    dsimp only
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L <;>
      simp only [Denumerable.ofNat_encode]
    · exact Set.Subset.rfl
    · intro y hy
      rw [mem_piNat_map_shrink] at hy ⊢
      exact fun p hp ↦ EffectiveRegularSpace.monotone_basisOpen_basisShrink p.2 hle (hy p hp)
  iUnion_basisOpen_basisShrink k := by
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
    · simp_rw [Denumerable.ofNat_encode]; simp
    · simp_rw [Denumerable.ofNat_encode]
      ext y; simp only [Set.mem_iUnion, mem_piNat_map_shrink]
      refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hy ↦ ?_⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]; intro p hp
        rw [← EffectiveRegularSpace.iUnion_basisOpen_basisShrink (X := Y) p.2]
        exact Set.mem_iUnion.mpr ⟨t, ht p hp⟩
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy
        induction L with
        | nil => exact ⟨0, by simp⟩
        | cons p₀ L ih =>
          have hp : y p₀.1 ∈ ⋃ t : ℕ,
              EffectiveRegularSpace.basisOpen (EffectiveRegularSpace.basisShrink Y p₀.2 t) := by
            rw [EffectiveRegularSpace.iUnion_basisOpen_basisShrink]
            exact hy p₀ List.mem_cons_self
          obtain ⟨t₁, ht₁⟩ := Set.mem_iUnion.mp hp
          obtain ⟨t₂, ht₂⟩ := ih fun q hq ↦ hy q (List.mem_cons_of_mem _ hq)
          refine ⟨max t₁ t₂, fun q hq ↦ ?_⟩
          rcases List.mem_cons.mp hq with rfl | hqL
          · exact EffectiveRegularSpace.monotone_basisOpen_basisShrink q.2
              (le_max_left t₁ t₂) ht₁
          · exact EffectiveRegularSpace.monotone_basisOpen_basisShrink q.2 (le_max_right t₁ t₂)
              (ht₂ q hqL)
  closedApprox k t :=
    match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none => ∅
    | some L => ⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.closedApprox p.2 t}
  isClosed_closedApprox k t := by
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
    · exact isClosed_empty
    · exact isClosed_piNat_constraints L t
  basisOpen_basisShrink_subset_closedApprox k t := by
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L <;>
      simp only [Denumerable.ofNat_encode]
    · exact Set.Subset.rfl
    · intro y hy; rw [mem_piNat_map_shrink] at hy
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun p hp ↦ EffectiveRegularSpace.basisOpen_basisShrink_subset_closedApprox p.2 t
        (hy p hp)
  closedApprox_subset_basisOpen k t := by
    rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
    · exact Set.Subset.rfl
    · intro y hy; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hy ⊢
      exact fun p hp ↦ EffectiveRegularSpace.closedApprox_subset_basisOpen p.2 t (hy p hp)
  exists_rePred_compl_closedApprox := by
    obtain ⟨RY, hRY, hcomplY⟩ := EffectiveRegularSpace.exists_rePred_compl_closedApprox (X := Y)
    have hnone : REPred fun q : (ℕ × ℕ) × ℕ ↦
        q.1.1 = Encodable.encode (none : Option (List (ℕ × ℕ))) ∧
          q.2 = Encodable.encode (some ([] : List (ℕ × ℕ))) :=
      rePred_and
        (computablePred_encode_eq (Computable.fst.comp Computable.fst)
          (Computable.const (Encodable.encode (none : Option (List (ℕ × ℕ)))))).to_re
        (computablePred_encode_eq Computable.snd
          (Computable.const (Encodable.encode (some ([] : List (ℕ × ℕ)))))).to_re
    have hgetL : Computable fun x : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
        (Denumerable.ofNat (Option (List (ℕ × ℕ))) x.1.1.1).getD [] :=
      Computable.option_getD
        ((Computable.ofNat (Option (List (ℕ × ℕ)))).comp
          (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        (Computable.const [])
    have hmem_L : ComputablePred fun x : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
        x.2.1 ∈ (Denumerable.ofNat (Option (List (ℕ × ℕ))) x.1.1.1).getD [] :=
      computablePred_mem_list (Computable.fst.comp Computable.snd) hgetL
    have hRY_step : REPred fun x : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
        RY ((x.2.1.2, x.1.1.2), x.2.2) :=
      rePred_comp hRY
        (((Computable.snd.comp (Computable.fst.comp Computable.snd)).pair
          (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          (Computable.snd.comp Computable.snd))
    have hj_eq : ComputablePred fun x : ((ℕ × ℕ) × ℕ) × ((ℕ × ℕ) × ℕ) ↦
        x.1.2 = singleCoordBasisCode x.2.1.1 x.2.2 :=
      computablePred_encode_eq (Computable.snd.comp Computable.fst)
        (computable_singleCoordBasisCode.comp
          (Computable.fst.comp (Computable.fst.comp Computable.snd))
          (Computable.snd.comp Computable.snd))
    have hsome : REPred fun q : (ℕ × ℕ) × ℕ ↦
        ∃ w : (ℕ × ℕ) × ℕ, w.1 ∈ (Denumerable.ofNat (Option (List (ℕ × ℕ))) q.1.1).getD [] ∧
          RY ((w.1.2, q.1.2), w.2) ∧ q.2 = singleCoordBasisCode w.1.1 w.2 :=
      rePred_exists (rePred_and hmem_L.to_re (rePred_and hRY_step hj_eq.to_re))
    refine ⟨_, rePred_or hnone hsome, fun k t ↦ ?_⟩
    cases hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none =>
      have hkeq : k = Encodable.encode (none : Option (List (ℕ × ℕ))) := by
        simpa [hk] using (Denumerable.encode_ofNat (α := Option (List (ℕ × ℕ))) k).symm
      ext y; simp only [Set.compl_empty, Set.mem_univ, Set.mem_iUnion, exists_prop, true_iff]
      refine ⟨Encodable.encode (some ([] : List (ℕ × ℕ))), Or.inl ⟨hkeq, rfl⟩, ?_⟩
      change y ∈ (match Denumerable.ofNat (Option (List (ℕ × ℕ)))
          (Encodable.encode (some ([] : List (ℕ × ℕ)))) with
        | none => ∅
        | some L => ⋂ p ∈ L, {z : ℕ → Y | z p.1 ∈ EffectiveRegularSpace.basisOpen p.2})
      rw [Denumerable.ofNat_encode]; simp
    | some L =>
      have hkne : k ≠ Encodable.encode (none : Option (List (ℕ × ℕ))) := by
        intro h; subst h; rw [Denumerable.ofNat_encode] at hk; cases hk
      ext y
      simp only [Set.compl_iInter, Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, hkne,
        hk, false_and, Option.getD_some, false_or, exists_prop, Prod.exists]
      constructor
      · rintro ⟨n, c, hnc, hyn⟩
        have hyn' : y n ∈ (EffectiveRegularSpace.closedApprox (X := Y) c t)ᶜ := hyn
        rw [hcomplY c t, Set.mem_iUnion] at hyn'; obtain ⟨m, hm⟩ := hyn'
        rw [Set.mem_iUnion] at hm; obtain ⟨hRYm, hym⟩ := hm
        refine ⟨singleCoordBasisCode n m, ⟨n, c, m, hnc, hRYm, rfl⟩, ?_⟩
        change y ∈ (match Denumerable.ofNat (Option (List (ℕ × ℕ)))
            (singleCoordBasisCode n m) with
          | none => ∅
          | some M => ⋂ p ∈ M, {z : ℕ → Y | z p.1 ∈ EffectiveRegularSpace.basisOpen p.2})
        rw [singleCoordBasisCode_def, Denumerable.ofNat_encode]; simp [hym]
      · rintro ⟨_, ⟨n, c, m, hnc, hRYm, rfl⟩, hy⟩
        change y ∈ (match Denumerable.ofNat (Option (List (ℕ × ℕ)))
            (singleCoordBasisCode n m) with
          | none => ∅
          | some M => ⋂ p ∈ M, {z : ℕ → Y | z p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) at hy
        rw [singleCoordBasisCode_def, Denumerable.ofNat_encode] at hy
        simp only [List.mem_singleton, Set.iInter_iInter_eq_left, Set.mem_ofPred_eq] at hy
        refine ⟨n, c, hnc, ?_⟩
        change y n ∈ (EffectiveRegularSpace.closedApprox (X := Y) c t)ᶜ
        rw [hcomplY c t]; exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hRYm, hy⟩⟩

/-- `basisOpen (singleCoordBasisCode n k)` is the coordinate preimage
`{y : ℕ → Y | y n ∈ EffectiveRegularSpace.basisOpen k}`. -/
@[simp]
theorem basisOpen_singleCoordBasisCode (Y : Type*) [TopologicalSpace Y] [EffectiveRegularSpace Y]
    (n k : ℕ) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Y) (singleCoordBasisCode n k) =
      {y : ℕ → Y | y n ∈ EffectiveRegularSpace.basisOpen k} := by
  change (match Denumerable.ofNat (Option (List (ℕ × ℕ)))
      (Encodable.encode (some [(n, k)] : Option (List (ℕ × ℕ)))) with
    | none => ∅
    | some L => ⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) = _
  rw [Denumerable.ofNat_encode]; simp

/-- Unfolding of `EffectiveRegularSpace.basisOpen` on `ℕ → Y` for `none` codes. -/
theorem basisOpen_piNat_none (Y : Type*) [TopologicalSpace Y] [EffectiveRegularSpace Y] {k : ℕ}
    (hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k = none) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Y) k = ∅ := by
  change (match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none => ∅
    | some L => ⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) = ∅
  rw [hk]

/-- Unfolding of `EffectiveRegularSpace.basisOpen` on `ℕ → Y` for `some L` codes. -/
theorem basisOpen_piNat_some (Y : Type*) [TopologicalSpace Y] [EffectiveRegularSpace Y] {k : ℕ}
    {L : List (ℕ × ℕ)} (hk : Denumerable.ofNat (Option (List (ℕ × ℕ))) k = some L) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Y) k =
      ⋂ p ∈ L, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2} := by
  change (match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none => ∅
    | some M => ⋂ p ∈ M, {y : ℕ → Y | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) = _
  rw [hk]

end PiNatInstance

section CantorEquivalence

private def wordToBasisCode (σ : List Bool) : ℕ :=
  (σ.reverse.foldr
    (fun (b : Bool) (cl : ℕ × ℕ) ↦
      (EffectiveRegularSpace.basisInter (ℕ → Bool) cl.1
        (singleCoordBasisCode cl.2 (cond b 2 1)), cl.2 + 1))
    (EffectiveRegularSpace.basisUniv (ℕ → Bool), 0)).1

private lemma computable_wordToBasisCode : Computable wordToBasisCode := by
  have hbit : Computable fun b : Bool ↦ cond b (2 : ℕ) 1 :=
    Computable.cond Computable.id (Computable.const 2) (Computable.const 1)
  have hfold := computable_list_foldr (α := List Bool) (β := Bool) (σ := ℕ × ℕ)
    Computable.list_reverse (Computable.const (EffectiveRegularSpace.basisUniv (ℕ → Bool), 0))
    (((EffectiveRegularSpace.computable_basisInter (X := ℕ → Bool)).comp
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
        (computable_singleCoordBasisCode.comp
          (Computable.snd.comp (Computable.snd.comp Computable.snd))
          (hbit.comp (Computable.fst.comp Computable.snd)))).pair
      (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))).to₂
  exact (Computable.fst.comp hfold).of_eq fun _ ↦ rfl

private lemma basisOpen_wordToBasisCode (σ : List Bool) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Bool) (wordToBasisCode σ) =
      PiNat.wordCylinder σ := by
  suffices ∀ ρ : List Bool,
      let cl := ρ.foldr (fun (b : Bool) (cl : ℕ × ℕ) ↦
        (EffectiveRegularSpace.basisInter (ℕ → Bool) cl.1
          (singleCoordBasisCode cl.2 (cond b 2 1)), cl.2 + 1))
        (EffectiveRegularSpace.basisUniv (ℕ → Bool), 0)
      cl.2 = ρ.length ∧
        EffectiveRegularSpace.basisOpen (X := ℕ → Bool) cl.1 = PiNat.wordCylinder ρ.reverse by
    simpa [wordToBasisCode] using (this σ.reverse).2
  intro ρ; induction ρ with
  | nil => simp [PiNat.wordCylinder_nil]
  | cons b τ ih =>
    rcases ih with ⟨hlen, hset⟩
    refine ⟨by simp only [List.foldr_cons, hlen, List.length_cons], ?_⟩
    change EffectiveRegularSpace.basisOpen
        (EffectiveRegularSpace.basisInter (ℕ → Bool) _
          (singleCoordBasisCode _ (cond b 2 1))) = PiNat.wordCylinder (b :: τ).reverse
    rw [EffectiveRegularSpace.basisOpen_basisInter, hset, hlen, basisOpen_singleCoordBasisCode,
      List.reverse_cons, wordCylinder_append_singleton, List.length_reverse]
    cases b <;> simp [basisOpen_bool_one, basisOpen_bool_two]

private def boolMemBasisCode (b : Bool) (c : ℕ) : Bool :=
  if c = 0 then false else if c = 1 then !b else if c = 2 then b else true

private lemma boolMemBasisCode_eq_true_iff {b : Bool} {c : ℕ} :
    boolMemBasisCode b c = true ↔ b ∈ EffectiveRegularSpace.basisOpen (X := Bool) c := by
  rcases c with _ | _ | _ | c <;> cases b <;>
    simp [boolMemBasisCode, EffectiveRegularSpace.basisOpen]

private def basisCodeToWords (k : ℕ) : List (List Bool) :=
  match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
  | none => []
  | some L =>
    let N := L.foldr (fun p m ↦ max (p.1 + 1) m) 0
    (wordsOfLength N).filter fun σ ↦
      L.foldr (fun p acc ↦
        (match σ[p.1]? with | none => false | some b => boolMemBasisCode b p.2) && acc) true

private lemma computable_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable fun a ↦ (f a).filter (p a) := by
  have hstep : Computable₂ fun (a : α) (bs : β × List β) ↦
      cond (p a bs.1) (bs.1 :: bs.2) bs.2 :=
    (Computable.cond (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.list_cons.comp (Computable.fst.comp Computable.snd)
        (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).to₂
  refine (computable_list_foldr hf (Computable.const ([] : List β)) hstep).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons b M ih =>
    simp only [List.foldr_cons, List.filter_cons, ih]
    cases p a b <;> rfl

private lemma computable_basisCodeToWords : Computable basisCodeToWords := by
  have hmem : Primrec₂ boolMemBasisCode :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const false) <|
      Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) (Primrec.not.comp Primrec.fst) <|
        Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) Primrec.fst (Primrec.const true)
  have hmax : Computable fun L : List (ℕ × ℕ) ↦ L.foldr (fun p m ↦ max (p.1 + 1) m) 0 :=
    (Primrec.list_foldr Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd)).to₂).to_comp
  have hsat : Computable fun q : (List (ℕ × ℕ) × List Bool) × (ℕ × ℕ) × Bool ↦
      (Option.casesOn q.1.2[q.2.1.1]? false fun b ↦ boolMemBasisCode b q.2.1.2) && q.2.2 :=
    (Primrec.and.comp
      (Primrec.option_casesOn
        (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const false)
        (hmem.comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).to₂)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have hall : Computable₂ fun (L : List (ℕ × ℕ)) (σ : List Bool) ↦
      L.foldr (fun p acc ↦
        (Option.casesOn σ[p.1]? false fun b ↦ boolMemBasisCode b p.2) && acc) true :=
    (computable_list_foldr Computable.fst (Computable.const true) hsat.to₂).to₂
  have hsome : Computable fun L : List (ℕ × ℕ) ↦
      (wordsOfLength (L.foldr (fun p m ↦ max (p.1 + 1) m) 0)).filter fun σ ↦
        L.foldr (fun p acc ↦
          (Option.casesOn σ[p.1]? false fun b ↦ boolMemBasisCode b p.2) && acc) true :=
    computable_list_filter (primrec_wordsOfLength.to_comp.comp hmax) hall
  refine (Computable.option_casesOn (Computable.ofNat (Option (List (ℕ × ℕ))))
    (Computable.const ([] : List (List Bool))) (hsome.comp Computable.snd).to₂).of_eq fun k ↦ ?_
  dsimp only [basisCodeToWords]
  rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · rfl
  · dsimp only
    congr 1; funext σ; congr 1; funext p acc
    rcases σ[p.1]? with _ | b <;> rfl

private lemma basisOpen_eq_biUnion_basisCodeToWords (k : ℕ) :
    EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k =
      ⋃ σ ∈ basisCodeToWords k, PiNat.wordCylinder σ := by
  change (match Denumerable.ofNat (Option (List (ℕ × ℕ))) k with
    | none => ∅
    | some L => ⋂ p ∈ L, {y : ℕ → Bool | y p.1 ∈ EffectiveRegularSpace.basisOpen p.2}) = _
  dsimp only [basisCodeToWords]
  rcases Denumerable.ofNat (Option (List (ℕ × ℕ))) k with _ | L
  · simp
  · set N := L.foldr (fun p m ↦ max (p.1 + 1) m) 0 with hN_def
    have hltN : ∀ p ∈ L, p.1 < N := by
      rw [hN_def]; clear hN_def N; induction L with
      | nil => simp
      | cons p₀ L ih =>
        intro q hq; rcases List.mem_cons.mp hq with rfl | hqL
        · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self q.1) (le_max_left _ _)
        · exact (ih q hqL).trans_le (le_max_right _ _)
    have hfold_iff : ∀ (M : List (ℕ × ℕ)) (σ : List Bool),
        M.foldr (fun p acc ↦
          (match σ[p.1]? with | none => false | some b => boolMemBasisCode b p.2) && acc) true =
            true ↔
          ∀ p ∈ M, (match σ[p.1]? with | none => false | some b => boolMemBasisCode b p.2) =
            true := fun M σ ↦ by induction M with | nil => simp | cons p M ih => simp [ih]
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_filter,
      mem_wordsOfLength, hfold_iff, exists_prop]
    refine ⟨fun hx ↦ ⟨prefixWord x N, ⟨length_prefixWord x N, fun p hp ↦ ?_⟩,
        prefixWord_self_mem_wordCylinder x N⟩,
      fun ⟨σ, ⟨hlen, hsat⟩, hxσ⟩ p hp ↦ ?_⟩
    · have hpN : p.1 < (prefixWord x N).length := by rw [length_prefixWord]; exact hltN p hp
      rw [List.getElem?_eq_getElem hpN, getElem_prefixWord, boolMemBasisCode_eq_true_iff]
      exact hx p hp
    · have hpσ : p.1 < σ.length := hlen.symm ▸ hltN p hp
      have hxp : x p.1 = σ[p.1] := PiNat.mem_wordCylinder_iff.mp hxσ p.1 hpσ
      have hs := hsat p hp
      rw [List.getElem?_eq_getElem hpσ, boolMemBasisCode_eq_true_iff] at hs
      exact hxp ▸ hs

/-- On Cantor space `ℕ → Bool`, `IsUniformSigma01 V` is equivalent to `IsUniformCEOpenSeq V`. -/
theorem isUniformSigma01_iff_isUniformCEOpenSeq {V : ℕ → Set (ℕ → Bool)} :
    IsUniformSigma01 V ↔ IsUniformCEOpenSeq V := by
  constructor
  · rintro ⟨R, hR, hEq⟩
    have hmem : ComputablePred fun q : (ℕ × List Bool) × ℕ ↦ q.1.2 ∈ basisCodeToWords q.2 :=
      computablePred_mem_list (Computable.snd.comp Computable.fst)
        (computable_basisCodeToWords.comp Computable.snd)
    have hbody : REPred fun q : (ℕ × List Bool) × ℕ ↦
        R (q.1.1, q.2) ∧ q.1.2 ∈ basisCodeToWords q.2 :=
      rePred_and (rePred_comp hR ((Computable.fst.comp Computable.fst).pair Computable.snd))
        hmem.to_re
    refine ⟨_, rePred_exists hbody, fun m ↦ ?_⟩
    rw [hEq m]; ext x
    simp only [basisOpen_eq_biUnion_basisCodeToWords, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨k, hr, σ, hσ, hx⟩ ↦ ⟨σ, ⟨k, hr, hσ⟩, hx⟩,
      fun ⟨σ, ⟨k, hr, hσ⟩, hx⟩ ↦ ⟨k, hr, σ, hσ, hx⟩⟩
  · rintro ⟨R, hR, hEq⟩
    have hcode : ComputablePred fun q : (ℕ × ℕ) × List Bool ↦ q.1.2 = wordToBasisCode q.2 :=
      computablePred_encode_eq (Computable.snd.comp Computable.fst)
        (computable_wordToBasisCode.comp Computable.snd)
    have hbody : REPred fun q : (ℕ × ℕ) × List Bool ↦
        R (q.1.1, q.2) ∧ q.1.2 = wordToBasisCode q.2 :=
      rePred_and (rePred_comp hR ((Computable.fst.comp Computable.fst).pair Computable.snd))
        hcode.to_re
    refine ⟨_, rePred_exists hbody, fun m ↦ ?_⟩
    rw [hEq m]; ext x; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨σ, hr, hx⟩ ↦
        ⟨wordToBasisCode σ, ⟨σ, hr, rfl⟩, by rwa [basisOpen_wordToBasisCode]⟩,
      fun ⟨_, ⟨σ, hr, rfl⟩, hx⟩ ↦ ⟨σ, hr, by rwa [← basisOpen_wordToBasisCode]⟩⟩

/-- A subset `U : Set (ℕ → Bool)` of Cantor space is `\Sigma^0_1` iff it is the union of binary
word cylinders over a `REPred` predicate on `List Bool`. -/
theorem isSigma01_iff_exists_rePred_wordCylinder {U : Set (ℕ → Bool)} :
    IsSigma01 U ↔
      ∃ R : List Bool → Prop, REPred R ∧ U = ⋃ (σ : List Bool) (_ : R σ), PiNat.wordCylinder σ := by
  constructor
  · rintro ⟨R, hR, hEq⟩
    obtain ⟨R', hR', hEq'⟩ := isUniformSigma01_iff_isUniformCEOpenSeq.mp
      ⟨fun p : ℕ × ℕ ↦ R p.2, rePred_comp hR Computable.snd, fun _ ↦ hEq⟩
    exact ⟨fun σ ↦ R' (0, σ), rePred_comp hR' ((Computable.const 0).pair Computable.id), hEq' 0⟩
  · rintro ⟨R, hR, hEq⟩
    exact (isUniformSigma01_iff_isUniformCEOpenSeq.mpr
      ⟨fun p : ℕ × List Bool ↦ R p.2, rePred_comp hR Computable.snd, fun _ ↦ hEq⟩).isSigma01 0

/-- There exists an open subset `U : Set (ℕ → Bool)` of Cantor space that is not `\Sigma^0_1`. -/
theorem exists_not_isSigma01_cantor : ∃ U : Set (ℕ → Bool), IsOpen U ∧ ¬ IsSigma01 U := by
  let enumOpen : ℕ → Set (ℕ → Bool) := fun e ↦
    ⋃ (k : ℕ) (_ : ((Denumerable.ofNat Nat.Partrec.Code e).eval k).Dom),
      EffectiveRegularSpace.basisOpen (X := ℕ → Bool) k
  let pt : ℕ → (ℕ → Bool) := fun e i ↦ decide (i = e)
  let U₀ : Set (ℕ → Bool) :=
    ⋃ (e : ℕ) (_ : pt e ∉ enumOpen e), PiNat.wordCylinder (List.replicate e false ++ [true])
  have hmem_cyl : ∀ e m : ℕ,
      pt e ∈ PiNat.wordCylinder (List.replicate m false ++ [true]) ↔ m = e := by
    intro e m; rw [PiNat.mem_wordCylinder_iff]
    constructor
    · intro h
      have hget := h m (by simp)
      rw [List.getElem_append_right (by simp)] at hget
      simpa [pt] using hget
    · rintro rfl i hi
      simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
      by_cases hlt : i < m
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_replicate]
        simp [pt, ne_of_lt hlt]
      · obtain rfl : i = m := by omega
        rw [List.getElem_append_right (by simp)]
        simp [pt]
  refine ⟨U₀, isOpen_iUnion fun e ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder _,
    fun ⟨R, hR, hEq⟩ ↦ ?_⟩
  obtain ⟨c, hdom⟩ := exists_code_rePred hR
  have henum : U₀ = enumOpen (Encodable.encode c) := by
    rw [hEq]; ext x; simp [enumOpen, hdom]
  have hiff : pt (Encodable.encode c) ∈ U₀ ↔
      pt (Encodable.encode c) ∉ enumOpen (Encodable.encode c) := by
    simp [U₀, hmem_cyl]
  rw [henum] at hiff
  exact not_iff_self hiff.symm

/-- Non-tautology witness: some subset of Cantor space `ℕ → Bool` is not `\Sigma^0_1`. -/
theorem exists_not_isSigma01 : ∃ U : Set (ℕ → Bool), ¬ IsSigma01 U :=
  let ⟨U, _, hU⟩ := exists_not_isSigma01_cantor; ⟨U, hU⟩

end CantorEquivalence

end Computability

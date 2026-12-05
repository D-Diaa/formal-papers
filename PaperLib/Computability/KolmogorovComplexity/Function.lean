module

public import PaperLib.Computability.KolmogorovComplexity.Kraft
public import PaperLib.Computability.KolmogorovComplexity.UpperBound
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Data.List.GetD

/-!
# Prefix-Free Kolmogorov Complexity of Discrete Functions

This module develops prefix-free Kolmogorov complexity for discrete functions `g : α → β` relative
to universal prefix-free binary machines and effective encodings:

- Universal prefix-free machines (`Computability.IsUniversalPrefixMachine`), discrete function
  computation (`Computability.ComputesFunOn`), conditional-input prefix-free function complexity
  (`Computability.funPrefixComplexityWRT`, `Computability.funPrefixComplexity`),
  Solomonoff–Kolmogorov–Chaitin machine invariance
  (`Computability.funPrefixComplexityWRT_invariance`), and sublevel finiteness and
  cardinality bounds (`Computability.finite_funPrefixComplexity_le`,
  `Computability.natCard_funPrefixComplexity_le`,
  `Computability.natCard_funPrefixComplexity_le_two_pow_succ_sub_one`).
- Linear-length self-delimiting word-list coding (`Computability.encodeBitList`,
  `Computability.decodeBitList`) and parametric discrete evaluator upper bounds
  (`Computability.exists_const_funPrefixComplexity_le_of_parametric_list`,
  `Computability.exists_const_funPrefixComplexity_le_of_computable`,
  `Computability.exists_const_funPrefixComplexity_const_le`).

## Main declarations

- `Computability.IsUniversalPrefixMachine`, `Computability.ComputesFunOn`,
  `Computability.funPrefixComplexityWRT`, `Computability.funPrefixComplexity`,
  `Computability.funPrefixComplexityWRT_invariance`, `Computability.finite_funPrefixComplexity_le`,
  `Computability.natCard_funPrefixComplexity_le`,
  `Computability.natCard_funPrefixComplexity_le_two_pow_succ_sub_one`.
- `Computability.encodeBitList`, `Computability.decodeBitList`,
  `Computability.exists_const_funPrefixComplexity_le_of_parametric_list`,
  `Computability.exists_const_funPrefixComplexity_le_of_computable`,
  `Computability.exists_const_funPrefixComplexity_const_le`.
-/

@[expose] public section

namespace Computability

open Encodable Denumerable InformationTheory

section PrivateHelpers

private noncomputable def progComplexityOf (P : List Bool → Prop) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : P p), (p.length : ℕ∞)

private lemma progComplexityOf_le {P : List Bool → Prop} {p : List Bool} (hp : P p) :
    progComplexityOf P ≤ p.length := iInf_le_of_le p (iInf_le _ hp)

private lemma progComplexityOf_lt_top_iff {P : List Bool → Prop} :
    progComplexityOf P < ⊤ ↔ ∃ p : List Bool, P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (progComplexityOf_le hp).trans_lt (ENat.natCast_lt_top _)⟩
  by_contra hnp
  push Not at hnp
  have htop : progComplexityOf P = ⊤ := by
    simp only [progComplexityOf, iInf_eq_top]
    intro p hp
    exact (hnp p hp).elim
  exact (lt_irrefl ⊤ (htop ▸ h)).elim

private lemma exists_prog_of_progComplexityOf_lt_top {P : List Bool → Prop}
    (h : progComplexityOf P < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = progComplexityOf P ∧ P p := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ P p := by
    obtain ⟨p, hp⟩ := progComplexityOf_lt_top_iff.mp h
    exact ⟨p.length, p, rfl, hp⟩
  let m := Nat.find hex
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  refine ⟨p, le_antisymm ?_ (progComplexityOf_le hp), hp⟩
  rw [hlen]
  refine le_iInf fun q ↦ le_iInf fun hq ↦ Nat.cast_le.mpr ?_
  exact Nat.find_min' hex ⟨q, rfl, hq⟩

private lemma progComplexityOf_le_iff {P : List Bool → Prop} {k : ℕ} :
    progComplexityOf P ≤ k ↔ ∃ p : List Bool, p.length ≤ k ∧ P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦ (progComplexityOf_le hp).trans (Nat.cast_le.mpr hlen)⟩
  obtain ⟨p, hlen, hp⟩ :=
    exists_prog_of_progComplexityOf_lt_top (h.trans_lt (ENat.natCast_lt_top k))
  exact ⟨p, Nat.cast_le.mp (hlen.trans_le h), hp⟩

private lemma progComplexityOf_le_add_of_sim {P₁ P₂ : List Bool → Prop} {c : ℕ}
    (h : ∀ p : List Bool, P₂ p → ∃ q : List Bool, q.length ≤ p.length + c ∧ P₁ q) :
    progComplexityOf P₁ ≤ progComplexityOf P₂ + c := by
  by_cases htop : progComplexityOf P₂ = ⊤
  · simp [htop]
  · obtain ⟨p, hlen, hp⟩ := exists_prog_of_progComplexityOf_lt_top (lt_top_iff_ne_top.mpr htop)
    obtain ⟨q, hqlen, hq⟩ := h p hp
    calc progComplexityOf P₁ ≤ (q.length : ℕ∞) := progComplexityOf_le hq
      _ ≤ ((p.length + c : ℕ) : ℕ∞) := Nat.cast_le.mpr hqlen
      _ = (p.length : ℕ∞) + c := Nat.cast_add p.length c
      _ = progComplexityOf P₂ + c := by rw [hlen]

private lemma finite_and_natCard_sublevel {ι : Type*} (s : Set ι) (k : ℕ)
    {P : ι → List Bool → Prop} {S : Set (List Bool)} (hS : IsPrefixFree S)
    (hs : ∀ x ∈ s, ∃ p : List Bool, p.length ≤ k ∧ P x p)
    (hdom : ∀ x p, P x p → p ∈ S)
    (huniq : ∀ p x₁ x₂, P x₁ p → P x₂ p → x₁ = x₂) :
    s.Finite ∧ Nat.card s ≤ 2 ^ k := by
  classical
  have hfinT : Finite {p : List Bool | p ∈ S ∧ p.length ≤ k} :=
    (finite_mem_and_length_le S k).to_subtype
  let f : s → {p : List Bool | p ∈ S ∧ p.length ≤ k} := fun x ↦
    ⟨Classical.choose (hs x.1 x.2),
      ⟨hdom x.1 _ (Classical.choose_spec (hs x.1 x.2)).2,
       (Classical.choose_spec (hs x.1 x.2)).1⟩⟩
  have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
    have hp_eq : Classical.choose (hs x₁.1 x₁.2) = Classical.choose (hs x₂.1 x₂.2) :=
      Subtype.ext_iff.mp heq
    have h₁ := (Classical.choose_spec (hs x₁.1 x₁.2)).2
    have h₂ := (Classical.choose_spec (hs x₂.1 x₂.2)).2
    rw [hp_eq] at h₁; exact Subtype.ext (huniq _ x₁.1 x₂.1 h₁ h₂)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj),
    (Nat.card_le_card_of_injective f hinj).trans (hS.natCard_length_le k)⟩

private lemma two_pow_le_two_pow_succ_sub_one (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [Nat.pow_succ]; omega

private lemma nat_bits_step (n : ℕ) :
    n.bits = if n = 0 then [] else decide (n % 2 = 1) :: (n / 2).bits := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m h _ =>
    rw [Nat.bits_append_bit m b h]
    cases b
    · have hm0 : m ≠ 0 := fun hm ↦ by subst hm; exact absurd (h rfl) (by decide)
      simp [Nat.bit, hm0]
    · change true :: m.bits = if 2 * m + 1 = 0 then [] else
        decide ((2 * m + 1) % 2 = 1) :: ((2 * m + 1) / 2).bits
      rw [ite_eq_right_iff.mpr (by omega), decide_eq_true (by omega),
        show (2 * m + 1) / 2 = m by omega]

private lemma primrec_nat_bits : Primrec Nat.bits := by
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ n.bits)
    (g := fun _ L ↦
      some (if L.length = 0 then [] else decide (L.length % 2 = 1) :: L.getD (L.length / 2) []))
    (Primrec.option_some.comp (Primrec.ite
      (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.eq.decide.comp
          (Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))
          (Primrec.const 1))
        ((Primrec.list_getD ([] : List Bool)).comp Primrec.snd
          (Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 2))))))
    (fun _ n ↦ by
      simp only [List.length_map, List.length_range]
      by_cases hn : n = 0
      · simp [hn]
      · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) one_lt_two
        have hget : ((List.range n).map Nat.bits).getD (n / 2) [] = (n / 2).bits := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]; simp
        rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), hget, Option.some.injEq,
          nat_bits_step n, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)])
  exact hrec.comp (Primrec.const ()) Primrec.id

private lemma ofBits_bits_eq (n : ℕ) : ofBits n.bits = n := ofBits_bits n

private lemma length_bits_le (n : ℕ) : n.bits.length ≤ Nat.log 2 n + 1 := by
  rw [← Nat.log2_eq_log_two]; exact length_bits_le_log2_add_one n

end PrivateHelpers

/-! ### Section 1: Universal Prefix-Free Machines and Discrete Function Complexity -/

section DiscreteFunctionComplexity

/-- A conditional binary machine `U` is an optimal universal prefix-free machine if it is
prefix-free and uniformly simulates every prefix-free machine `M` up to an additive constant. -/
def IsUniversalPrefixMachine (U : List Bool → List Bool →. List Bool) : Prop :=
  IsPrefixFreeMachine U ∧
    ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
      ∃ c : ℕ, ∀ p : List Bool, ∃ q : List Bool,
        q.length ≤ p.length + c ∧ ∀ x y : List Bool, y ∈ M p x → y ∈ U q x

lemma isUniversalPrefixMachine_def (U : List Bool → List Bool →. List Bool) :
    IsUniversalPrefixMachine U =
      (IsPrefixFreeMachine U ∧
        ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
          ∃ c : ℕ, ∀ p : List Bool, ∃ q : List Bool,
            q.length ≤ p.length + c ∧ ∀ x y : List Bool, y ∈ M p x → y ∈ U q x) := rfl

@[simp, grind =] lemma isUniversalPrefixMachine_iff {U : List Bool → List Bool →. List Bool} :
    IsUniversalPrefixMachine U ↔
      IsPrefixFreeMachine U ∧
        ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
          ∃ c : ℕ, ∀ p : List Bool, ∃ q : List Bool,
            q.length ≤ p.length + c ∧ ∀ x y : List Bool, y ∈ M p x → y ∈ U q x := Iff.rfl

lemma IsUniversalPrefixMachine.isPrefixFreeMachine {U : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) : IsPrefixFreeMachine U := hU.1

/-- Any prefix-free machine that is universal by prefix adjunction is universal. -/
theorem IsUniversalPrefixMachine.of_prefix_adjunction {U : List Bool → List Bool →. List Bool}
    (hU : IsPrefixFreeMachine U)
    (hadj : ∀ M : List Bool → List Bool →. List Bool, IsPrefixFreeMachine M →
      ∃ π : List Bool, ∀ p x : List Bool, U (π ++ p) x = M p x) :
    IsUniversalPrefixMachine U := by
  refine ⟨hU, fun M hM ↦ ?_⟩; obtain ⟨π, hπ⟩ := hadj M hM
  exact ⟨π.length, fun p ↦ ⟨π ++ p, by simp [Nat.add_comm], fun x y hy ↦ by rwa [hπ p x]⟩⟩

lemma IsUniversalPrefixMachine.simulates_pointwise {U : List Bool → List Bool →. List Bool}
    (hU : IsUniversalPrefixMachine U) {M : List Bool → List Bool →. List Bool}
    (hM : IsPrefixFreeMachine M) :
    ∃ c : ℕ, ∀ p x y : List Bool, y ∈ M p x →
      ∃ q : List Bool, q.length ≤ p.length + c ∧ y ∈ U q x := by
  obtain ⟨c, hc⟩ := hU.2 M hM
  exact ⟨c, fun p x y hy ↦ let ⟨q, hqlen, hq⟩ := hc p; ⟨q, hqlen, hq x y hy⟩⟩

/-- `Computability.univPrefixMachine` is a universal prefix-free machine. -/
theorem isUniversalPrefixMachine_univPrefixMachine : IsUniversalPrefixMachine univPrefixMachine :=
  IsUniversalPrefixMachine.of_prefix_adjunction
    isPrefixFreeMachine_univPrefixMachine (fun _ hM ↦ universal_univPrefixMachine hM)

theorem exists_isUniversalPrefixMachine :
    ∃ U : List Bool → List Bool →. List Bool, IsUniversalPrefixMachine U :=
  ⟨univPrefixMachine, isUniversalPrefixMachine_univPrefixMachine⟩

theorem exists_not_isUniversalPrefixMachine :
    ∃ U : List Bool → List Bool →. List Bool, ¬ IsUniversalPrefixMachine U := by
  refine ⟨fun _ _ ↦ Part.none, fun hU ↦ ?_⟩
  obtain ⟨_, hc⟩ := hU.2 (constNilMachine []) (isPrefixFreeMachine_constNilMachine [])
  obtain ⟨_, -, hq⟩ := hc []; simpa using hq [] [] (by simp)

/-- Program `p` computes `g : α → β` on `U` under encoders `encα` and `encβ`. -/
def ComputesFunOn {α β : Type*} (U : List Bool → List Bool →. List Bool)
    (encα : α → List Bool) (encβ : β → List Bool) (p : List Bool) (g : α → β) : Prop :=
  ∀ x : α, encβ (g x) ∈ U p (encα x)

lemma computesFunOn_def {α β : Type*} (U : List Bool → List Bool →. List Bool)
    (encα : α → List Bool) (encβ : β → List Bool) (p : List Bool) (g : α → β) :
    ComputesFunOn U encα encβ p g = (∀ x : α, encβ (g x) ∈ U p (encα x)) := rfl

@[simp, grind =] lemma computesFunOn_iff {α β : Type*} {U : List Bool → List Bool →. List Bool}
    {encα : α → List Bool} {encβ : β → List Bool} {p : List Bool} {g : α → β} :
    ComputesFunOn U encα encβ p g ↔ ∀ x : α, encβ (g x) ∈ U p (encα x) := Iff.rfl

theorem computesFunOn_unique {α β : Type*} {U : List Bool → List Bool →. List Bool}
    {encα : α → List Bool} {encβ : β → List Bool} {p : List Bool} {g₁ g₂ : α → β}
    (henc : Function.Injective encβ)
    (h₁ : ComputesFunOn U encα encβ p g₁) (h₂ : ComputesFunOn U encα encβ p g₂) :
    g₁ = g₂ := funext fun x ↦ henc (Part.mem_unique (h₁ x) (h₂ x))

/-- Prefix-free Kolmogorov complexity of `g : α → β` relative to `U` and encoders `encα, encβ`. -/
noncomputable def funPrefixComplexityWRT {α β : Type*} (U : List Bool → List Bool →. List Bool)
    (encα : α → List Bool) (encβ : β → List Bool) (g : α → β) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : ComputesFunOn U encα encβ p g), (p.length : ℕ∞)

/-- Prefix-free Kolmogorov complexity of `g : α → β` on `Computability.univPrefixMachine`. -/
noncomputable def funPrefixComplexity {α β : Type*}
    (encα : α → List Bool) (encβ : β → List Bool) (g : α → β) : ℕ∞ :=
  funPrefixComplexityWRT univPrefixMachine encα encβ g

lemma funPrefixComplexityWRT_def {α β : Type*} (U : List Bool → List Bool →. List Bool)
    (encα : α → List Bool) (encβ : β → List Bool) (g : α → β) :
    funPrefixComplexityWRT U encα encβ g =
      ⨅ (p : List Bool) (_ : ComputesFunOn U encα encβ p g), (p.length : ℕ∞) := rfl

lemma funPrefixComplexity_def {α β : Type*} (encα : α → List Bool) (encβ : β → List Bool)
    (g : α → β) :
    funPrefixComplexity encα encβ g = funPrefixComplexityWRT univPrefixMachine encα encβ g := rfl

lemma funPrefixComplexityWRT_le_of_computesFunOn {α β : Type*}
    {U : List Bool → List Bool →. List Bool} {encα : α → List Bool} {encβ : β → List Bool}
    {p : List Bool} {g : α → β} (hp : ComputesFunOn U encα encβ p g) :
    funPrefixComplexityWRT U encα encβ g ≤ p.length := progComplexityOf_le hp

lemma funPrefixComplexity_le_of_computesFunOn {α β : Type*}
    {encα : α → List Bool} {encβ : β → List Bool} {p : List Bool} {g : α → β}
    (hp : ComputesFunOn univPrefixMachine encα encβ p g) :
    funPrefixComplexity encα encβ g ≤ p.length := progComplexityOf_le hp

lemma funPrefixComplexityWRT_le_iff {α β : Type*} {U : List Bool → List Bool →. List Bool}
    {encα : α → List Bool} {encβ : β → List Bool} {g : α → β} {k : ℕ} :
    funPrefixComplexityWRT U encα encβ g ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ ComputesFunOn U encα encβ p g := progComplexityOf_le_iff

lemma funPrefixComplexity_le_iff {α β : Type*} {encα : α → List Bool} {encβ : β → List Bool}
    {g : α → β} {k : ℕ} :
    funPrefixComplexity encα encβ g ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ ComputesFunOn univPrefixMachine encα encβ p g :=
  progComplexityOf_le_iff

lemma funPrefixComplexity_lt_top_iff {α β : Type*} {encα : α → List Bool} {encβ : β → List Bool}
    {g : α → β} :
    funPrefixComplexity encα encβ g < ⊤ ↔
      ∃ p : List Bool, ComputesFunOn univPrefixMachine encα encβ p g :=
  progComplexityOf_lt_top_iff

lemma exists_prog_funPrefixComplexityWRT_lt_top {α β : Type*}
    {U : List Bool → List Bool →. List Bool} {encα : α → List Bool} {encβ : β → List Bool}
    {g : α → β} (h : funPrefixComplexityWRT U encα encβ g < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = funPrefixComplexityWRT U encα encβ g ∧
      ComputesFunOn U encα encβ p g := exists_prog_of_progComplexityOf_lt_top h

lemma exists_prog_funPrefixComplexity_lt_top {α β : Type*}
    {encα : α → List Bool} {encβ : β → List Bool} {g : α → β}
    (h : funPrefixComplexity encα encβ g < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = funPrefixComplexity encα encβ g ∧
      ComputesFunOn univPrefixMachine encα encβ p g := exists_prog_of_progComplexityOf_lt_top h

theorem funPrefixComplexityWRT_invariance {α β : Type*}
    {U₁ U₂ : List Bool → List Bool →. List Bool}
    (hU₁ : IsUniversalPrefixMachine U₁) (hU₂ : IsUniversalPrefixMachine U₂)
    (encα : α → List Bool) (encβ : β → List Bool) :
    ∃ c : ℕ, ∀ g : α → β,
      funPrefixComplexityWRT U₁ encα encβ g ≤ funPrefixComplexityWRT U₂ encα encβ g + c := by
  obtain ⟨c, hc⟩ := hU₁.2 U₂ hU₂.1
  refine ⟨c, fun g ↦ progComplexityOf_le_add_of_sim fun p hp ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := hc p; exact ⟨q, hqlen, fun x ↦ hq (encα x) (encβ (g x)) (hp x)⟩

theorem finite_funPrefixComplexity_le {α β : Type*}
    (encα : α → List Bool) {encβ : β → List Bool} (hencβ : Function.Injective encβ) (k : ℕ) :
    {g : α → β | funPrefixComplexity encα encβ g ≤ k}.Finite := by
  rcases isEmpty_or_nonempty α with hemp | ⟨⟨x₀⟩⟩
  · exact Set.subsingleton_of_subsingleton.finite
  · exact (finite_and_natCard_sublevel {g : α → β | funPrefixComplexity encα encβ g ≤ k} k
      (P := fun g p ↦ ComputesFunOn univPrefixMachine encα encβ p g)
      (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom (encα x₀))
      (fun _ hg ↦ progComplexityOf_le_iff.mp hg)
      (fun _ _ hp ↦ Set.mem_ofPred_eq.mpr (hp x₀).fst)
      (fun _ _ _ h₁ h₂ ↦ computesFunOn_unique hencβ h₁ h₂)).1

theorem natCard_funPrefixComplexity_le {α β : Type*}
    (encα : α → List Bool) {encβ : β → List Bool} (hencβ : Function.Injective encβ) (k : ℕ) :
    Nat.card {g : α → β | funPrefixComplexity encα encβ g ≤ k} ≤ 2 ^ k := by
  rcases isEmpty_or_nonempty α with hemp | ⟨⟨x₀⟩⟩
  · rcases Set.eq_empty_or_nonempty {g : α → β | funPrefixComplexity encα encβ g ≤ k} with
      hempS | ⟨g₀, hg₀⟩
    · rw [hempS]; simp
    · have hsing : {g : α → β | funPrefixComplexity encα encβ g ≤ k} = {g₀} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hg₀, fun g _ ↦ funext fun x ↦ isEmptyElim x⟩
      rw [hsing, Nat.card_unique]; exact Nat.one_le_two_pow
  · exact (finite_and_natCard_sublevel {g : α → β | funPrefixComplexity encα encβ g ≤ k} k
      (P := fun g p ↦ ComputesFunOn univPrefixMachine encα encβ p g)
      (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom (encα x₀))
      (fun _ hg ↦ progComplexityOf_le_iff.mp hg)
      (fun _ _ hp ↦ Set.mem_ofPred_eq.mpr (hp x₀).fst)
      (fun _ _ _ h₁ h₂ ↦ computesFunOn_unique hencβ h₁ h₂)).2

theorem natCard_funPrefixComplexity_le_two_pow_succ_sub_one {α β : Type*}
    (encα : α → List Bool) {encβ : β → List Bool} (hencβ : Function.Injective encβ) (k : ℕ) :
    Nat.card {g : α → β | funPrefixComplexity encα encβ g ≤ k} ≤ 2 ^ (k + 1) - 1 :=
  (natCard_funPrefixComplexity_le encα hencβ k).trans (two_pow_le_two_pow_succ_sub_one k)

/-- Linear-length self-delimiting encoding of a list of binary words `ws : List (List Bool)`. -/
def encodeBitList (ws : List (List Bool)) : List Bool := ws.flatMap selfDelim

lemma encodeBitList_def (ws : List (List Bool)) : encodeBitList ws = ws.flatMap selfDelim := rfl

@[simp, grind =] lemma encodeBitList_nil : encodeBitList [] = [] := rfl

lemma encodeBitList_cons (w : List Bool) (ws : List (List Bool)) :
    encodeBitList (w :: ws) = selfDelim w ++ encodeBitList ws := rfl

lemma length_encodeBitList (ws : List (List Bool)) :
    (encodeBitList ws).length = (ws.map fun w ↦ 2 * w.length + 1).sum := by
  induction ws with | nil => rfl | cons w ws ih => simp [encodeBitList_cons, length_selfDelim, ih]

/-- Single-step prefix parser splitting `selfDelim w ++ rest` into `some (w, rest)`. -/
def decodeSelfDelimPrefix (u : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex u with
  | none => none
  | some (n, r) => if n ≤ r.length then some (r.take n, r.drop n) else none

@[grind =]
lemma decodeSelfDelimPrefix_selfDelim_append (w rest : List Bool) :
    decodeSelfDelimPrefix (selfDelim w ++ rest) = some (w, rest) := by
  have heq : selfDelim w ++ rest = encodeWithIndex w.length (w ++ rest) := by
    rw [selfDelim_def, encodeWithIndex_def, encodeWithIndex_def,
      List.append_assoc, List.cons_append]
  rw [decodeSelfDelimPrefix, heq, decodeWithIndex_encodeWithIndex]; simp

/-- Single-step state transition for `Computability.decodeBitList`. -/
def decodeBitListStep (p : List Bool × List (List Bool)) : List Bool × List (List Bool) :=
  match decodeSelfDelimPrefix p.1 with
  | none => ([], p.2)
  | some (w, rest) => (rest, w :: p.2)

private lemma iterate_decodeBitListStep_nil (k : ℕ) (acc : List (List Bool)) :
    Nat.iterate decodeBitListStep k ([], acc) = ([], acc) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp [decodeBitListStep, decodeSelfDelimPrefix, ih]

private lemma iterate_decodeBitListStep_encodeBitList
    (ws acc : List (List Bool)) {k : ℕ} (hk : (encodeBitList ws).length ≤ k) :
    (Nat.iterate decodeBitListStep k (encodeBitList ws, acc)).2 = ws.reverse ++ acc := by
  induction ws generalizing acc k with
  | nil => rw [encodeBitList_nil, iterate_decodeBitListStep_nil]; simp
  | cons w ws ih =>
    have hlen :
        (encodeBitList (w :: ws)).length = 2 * w.length + 1 + (encodeBitList ws).length := by
      simp [encodeBitList_cons, length_selfDelim]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [decodeBitListStep, encodeBitList_cons, decodeSelfDelimPrefix_selfDelim_append]
    rw [ih (w :: acc) (by omega), List.reverse_cons, List.append_assoc, List.singleton_append]

/-- Total primitive-recursive inverse decoder for `Computability.encodeBitList`. -/
def decodeBitList (u : List Bool) : List (List Bool) :=
  (Nat.iterate decodeBitListStep u.length (u, [])).2.reverse

@[simp, grind =]
lemma decodeBitList_encodeBitList (ws : List (List Bool)) :
    decodeBitList (encodeBitList ws) = ws := by
  rw [decodeBitList, iterate_decodeBitListStep_encodeBitList ws [] le_rfl]; simp

lemma primrec_encodeBitList : Primrec encodeBitList :=
  Primrec.list_flatMap Primrec.id (primrec_selfDelim.comp Primrec.snd).to₂

lemma primrec_decodeSelfDelimPrefix : Primrec decodeSelfDelimPrefix := by
  have hd : Primrec (fun u : List Bool ↦ (decodeWithIndex u).getD (0, [])) :=
    Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hn := Primrec.fst.comp hd; have hr := Primrec.snd.comp hd
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeWithIndex u).isSome = true ∧
        ((decodeWithIndex u).getD (0, [])).1 ≤ ((decodeWithIndex u).getD (0, [])).2.length) :=
    (Primrec.eq.comp (Primrec.option_isSome.comp primrec_decodeWithIndex) (Primrec.const true)).and
      (Primrec.nat_le.comp hn (Primrec.list_length.comp hr))
  refine (Primrec.ite hcond
    (Primrec.option_some.comp
      ((Primrec.list_take.comp hn hr).pair (Primrec.list_drop.comp hn hr)))
    (Primrec.const none)).of_eq fun u ↦ ?_
  simp only [decodeSelfDelimPrefix]; rcases decodeWithIndex u with _ | ⟨n, r⟩ <;> simp

lemma primrec_decodeBitList : Primrec decodeBitList := by
  have hstep : Primrec decodeBitListStep := by
    have hp : Primrec (fun p : List Bool × List (List Bool) ↦ decodeSelfDelimPrefix p.1) :=
      primrec_decodeSelfDelimPrefix.comp Primrec.fst
    have hg := Primrec.option_getD.comp hp (Primrec.const ([], []))
    refine (Primrec.ite (Primrec.eq.comp (Primrec.option_isSome.comp hp) (Primrec.const true))
      ((Primrec.snd.comp hg).pair (Primrec.list_cons.comp (Primrec.fst.comp hg) Primrec.snd))
      ((Primrec.const ([] : List Bool)).pair Primrec.snd)).of_eq fun p ↦ ?_
    simp only [decodeBitListStep]; rcases decodeSelfDelimPrefix p.1 with _ | ⟨w, rest⟩ <;> simp
  exact Primrec.list_reverse.comp (Primrec.snd.comp
    (Primrec.nat_iterate Primrec.list_length
      (Primrec.id.pair (Primrec.const ([] : List (List Bool)))) (hstep.comp Primrec.snd).to₂))

lemma computable_encodeBitList : Computable encodeBitList := primrec_encodeBitList.to_comp

lemma computable_decodeBitList : Computable decodeBitList := primrec_decodeBitList.to_comp

/-- Parametric discrete evaluator upper bound: `funPrefixComplexity encα encβ (eval w) ≤
w.length + 2 * Nat.log 2 w.length + c` uniformly in `w : List Bool`. -/
theorem exists_const_funPrefixComplexity_le_of_parametric_list
    {α β : Type*} [Primcodable α] [Primcodable β]
    {encα : α → List Bool} {decα : List Bool → Option α} {encβ : β → List Bool}
    {eval : List Bool → α → β}
    (hdecα : Computable decα)
    (hinvα : ∀ x : α, decα (encα x) = some x)
    (hencβ : Computable encβ)
    (heval : Computable (fun p : List Bool × α ↦ eval p.1 p.2)) :
    ∃ c : ℕ, ∀ w : List Bool,
      funPrefixComplexity encα encβ (eval w) ≤ w.length + 2 * Nat.log 2 w.length + c := by
  let M : List Bool → List Bool →. List Bool := fun q y ↦
    (univPrefixMachine q []).bind fun w ↦ (Part.ofOption (decα y)).map fun x ↦ encβ (eval w x)
  have hM_plain : IsPlainMachine M := by
    have h₁ : Partrec (fun qy : List Bool × List Bool ↦ univPrefixMachine qy.1 []) :=
      Partrec₂.comp (isPlainMachine_iff.mp isPlainMachine_univPrefixMachine)
        Computable.fst (Computable.const [])
    have h₂ : Partrec₂ (fun (qy : List Bool × List Bool) (w : List Bool) ↦
        (Part.ofOption (decα qy.2)).map fun x ↦ encβ (eval w x)) :=
      Partrec.map (Computable.ofOption (hdecα.comp (Computable.snd.comp Computable.fst)))
        (Computable₂.mk (hencβ.comp (heval.comp
          ((Computable.snd.comp Computable.fst).pair Computable.snd))))
    exact isPlainMachine_iff.mpr (Partrec.bind h₁ h₂)
  have hM_pf : IsPrefixFreeMachine M := ⟨hM_plain, fun _ q₁ hq₁ q₂ hq₂ hpref ↦ by
    have hq₁' : (M q₁ _).Dom := hq₁; have hq₂' : (M q₂ _).Dom := hq₂
    exact isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [] q₁
      (Part.bind_dom.mp hq₁').1 q₂ (Part.bind_dom.mp hq₂').1 hpref⟩
  obtain ⟨π, hπ⟩ := universal_univPrefixMachine hM_pf
  obtain ⟨c₀, hc₀⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨π.length + c₀, fun w ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := exists_prog_prefixComplexity w
  have hcomp : ComputesFunOn univPrefixMachine encα encβ (π ++ q) (eval w) := fun x ↦ by
    rw [hπ q (encα x)]; refine Part.mem_bind hq ?_; simp [hinvα x]
  have hlog : Nat.log2 w.length = Nat.log 2 w.length := Nat.log2_eq_log_two
  have hqbd := hc₀ w; rw [hlog] at hqbd
  calc funPrefixComplexity encα encβ (eval w)
      ≤ ((π ++ q).length : ℕ∞) := funPrefixComplexity_le_of_computesFunOn hcomp
    _ = ((π.length + q.length : ℕ) : ℕ∞) := by simp [List.length_append]
    _ ≤ ((w.length + 2 * Nat.log 2 w.length + (π.length + c₀) : ℕ) : ℕ∞) :=
      Nat.cast_le.mpr (by omega)

theorem exists_const_funPrefixComplexity_le_of_computable
    {α β : Type*} [Primcodable α] [Primcodable β]
    {encα : α → List Bool} {decα : List Bool → Option α} {encβ : β → List Bool}
    {g : α → β}
    (hdecα : Computable decα)
    (hinvα : ∀ x : α, decα (encα x) = some x)
    (hencβ : Computable encβ) (hg : Computable g) :
    funPrefixComplexity encα encβ g < ⊤ := by
  obtain ⟨c, hc⟩ := exists_const_funPrefixComplexity_le_of_parametric_list
    hdecα hinvα hencβ (eval := fun _ x ↦ g x) (hg.comp Computable.snd)
  exact (hc []).trans_lt (ENat.natCast_lt_top _)

/-- Constant functions have prefix-free complexity bounded by the encoding length of their output
plus logarithmic overhead. -/
theorem exists_const_funPrefixComplexity_const_le
    {α β : Type*} [Primcodable α] [Primcodable β]
    {encα : α → List Bool} {decα : List Bool → Option α}
    {encβ : β → List Bool} {decβ : List Bool → Option β}
    (hdecα : Computable decα)
    (hinvα : ∀ x : α, decα (encα x) = some x)
    (hencβ : Computable encβ) (hdecβ : Computable decβ)
    (hinvβ : ∀ y : β, decβ (encβ y) = some y) :
    ∃ c : ℕ, ∀ y₀ : β,
      funPrefixComplexity encα encβ (fun _ : α ↦ y₀) ≤
        (encβ y₀).length + 2 * Nat.log 2 (encβ y₀).length + c := by
  rcases isEmpty_or_nonempty β with hemp | ⟨⟨yDef⟩⟩
  · exact ⟨0, fun y₀ ↦ isEmptyElim y₀⟩
  · obtain ⟨c, hc⟩ := exists_const_funPrefixComplexity_le_of_parametric_list
      hdecα hinvα hencβ (eval := fun w _ ↦ (decβ w).getD yDef)
      (Computable.option_getD (hdecβ.comp Computable.fst) (Computable.const yDef))
    refine ⟨c, fun y₀ ↦ ?_⟩
    have heq : (fun _ : α ↦ (decβ (encβ y₀)).getD yDef) = fun _ : α ↦ y₀ :=
      funext fun _ ↦ by simp [hinvβ y₀]
    simpa only [heq] using hc (encβ y₀)

end DiscreteFunctionComplexity

end Computability

end

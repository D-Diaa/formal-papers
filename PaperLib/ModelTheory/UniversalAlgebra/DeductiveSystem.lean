/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.UniversalAlgebra.Quasivariety

/-!
# Ternary Deductive Systems, Difference Systems, and Subregular Varieties

Ivan Chajda's universal-algebraic theory of ternary `(g, z)`-`τ`-deductive systems, compatible
deductive systems, finitary `g`-difference systems, and subregular varieties over a first-order
language `L : FirstOrder.Language.{u, v}`, established unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `FirstOrder.Language.deductiveRel`, `FirstOrder.Language.deductiveClass`: binary deductive
  relation induced by `(τ, Δ, z)` and its right sections `{b | deductiveRel τ Δ z x b}`.
- `FirstOrder.Language.IsTernaryDeductiveSystem`,
  `FirstOrder.Language.IsCompatibleDeductiveSystem`: Chajda's ternary `(g, z)`-`τ`-deductive
  systems and compatibility of `deductiveRel τ Δ z` with all fundamental operations of `L`.
- `FirstOrder.Language.deductiveClosure`, `FirstOrder.Language.deductiveClosureOperator`: least
  ternary `(g, z)`-`τ`-deductive system containing a generating set `X` and its closure operator.
- `FirstOrder.Language.Congruence.baseClass`, `FirstOrder.Language.Variety.IsDifferenceSystem`,
  `FirstOrder.Language.Variety.IsSubregularFor`: `g`-base congruence classes, finitary
  `g`-difference systems, and congruence subregularity of equational varieties.
- `FirstOrder.Language.congruenceOfDeductiveSystem`,
  `FirstOrder.Language.congruenceEquivCompatibleDeductiveSystem`: induced congruence from a
  compatible ternary deductive system and Chajda's order isomorphism onto congruences.
- `FirstOrder.Language.ringIdTerm`, `FirstOrder.Language.ringDiffTerm`,
  `FirstOrder.Language.diagZMod2Prod`, `FirstOrder.Language.boolRingIdempotentEq`,
  `FirstOrder.Language.boolRingVariety`, `FirstOrder.Language.boolRingDiffTerm`,
  `FirstOrder.Language.zmod2BoolCongruenceEquivDeductiveSystem`,
  `FirstOrder.Language.sharpnessTermSet`: difference systems and concrete witness constructions over
  `Language.ring`.

## Main results

- `FirstOrder.Language.IsCompatibleDeductiveSystem.realize_term`,
  `FirstOrder.Language.IsCompatibleDeductiveSystem.realize_term_withConstants`,
  `FirstOrder.Language.IsTernaryDeductiveSystem.preimage`,
  `FirstOrder.Language.IsCompatibleDeductiveSystem.preimage`: preservation of `deductiveRel` under
  terms and polynomial terms, and pullback stability along `L`-homomorphisms.
- `FirstOrder.Language.IsTernaryDeductiveSystem.mem_of_deductiveRel_base`,
  `FirstOrder.Language.IsTernaryDeductiveSystem.mem_of_singleton_realize`,
  `FirstOrder.Language.IsTernaryDeductiveSystem.eq_deductiveClass`,
  `FirstOrder.Language.isTernaryDeductiveSystem_of_refl_trans`: base-class recovery and preorder
  recognition criterion for ternary deductive systems.
- `FirstOrder.Language.deductiveRel_congruenceClass_iff`,
  `FirstOrder.Language.isTernaryDeductiveSystem_congruenceClass`,
  `FirstOrder.Language.isCompatibleDeductiveSystem_congruenceClass`: congruence base classes
  induce `θ` and form compatible ternary deductive systems.
- `FirstOrder.Language.Variety.isSubregularFor_of_isDifferenceSystem`,
  `FirstOrder.Language.Variety.exists_isDifferenceSystem_of_isSubregularFor`,
  `FirstOrder.Language.Variety.exists_isDifferenceSystem_iff_isSubregularFor`: Chajda's
  characterization of subregular varieties via finitary difference systems.
- `FirstOrder.Language.IsTernaryDeductiveSystem.deductiveRel_refl`,
  `FirstOrder.Language.IsTernaryDeductiveSystem.deductiveRel_symm`,
  `FirstOrder.Language.IsTernaryDeductiveSystem.deductiveRel_trans`,
  `FirstOrder.Language.congruenceClass_congruenceOfDeductiveSystem`: converse equivalence theorem
  and base-class recovery for `congruenceOfDeductiveSystem`.
- `FirstOrder.Language.ringVariety_isDifferenceSystem`,
  `FirstOrder.Language.ringVariety_isSubregularFor`,
  `FirstOrder.Language.isTernaryDeductiveSystem_ringDiffTerm_zero_iff`,
  `FirstOrder.Language.boolRingVariety_isDifferenceSystem`,
  `FirstOrder.Language.boolRingVariety_isSubregularFor`: difference systems and subregularity for
  associative unital rings and Boolean rings.
- `FirstOrder.Language.isTernaryDeductiveSystem_diagZMod2Prod`,
  `FirstOrder.Language.not_isCompatibleDeductiveSystem_diagZMod2Prod`,
  `FirstOrder.Language.zmod2_models_boolRingVariety`,
  `FirstOrder.Language.isTernaryDeductiveSystem_sharpnessTermSet_zmod2`,
  `FirstOrder.Language.not_forall_term_detachment_sharpnessTermSet_zmod2`: concrete separation
  witnesses for operational compatibility and multi-term quantifier-scope detachment.

## References

- I. Chajda, *Ternary Deductive Systems*, Algebra i Teoria Modelej **3** (1998), 14–18.
- I. Chajda, *Generalized deductive systems in subregular varieties*, Mathematica Bohemica
  **128** (2003), no. 3, 319–324, `doi:10.21136/mb.2003.134184`.
- H. P. Gumm and A. Ursini, *Ideals in universal algebras*, Algebra Universalis **19** (1984),
  45–54, `doi:10.1007/bf01191491`.
- S. N. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Springer-Verlag, 1981,
  `doi:10.1007/978-1-4613-8130-3`, `ISBN 0-387-90578-2`.

## Tags

universal algebra, ternary deductive system, difference system, subregular variety, congruence
-/

public section

universe u v w w'

open FirstOrder

namespace FirstOrder.Language

/-! ### Ternary Deductive Systems, Induced Relations, and Compatibility -/

section Helpers

variable {L : Language.{u, v}}

private theorem hom_comp_fin1 {M N : Type*} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (z : M) : (φ ∘ ![z]) = ![φ z] := by
  funext i; fin_cases i; rfl

private theorem hom_comp_fin3 {M N : Type*} [L.Structure M] [L.Structure N]
    (φ : M →[L] N) (a b z : M) : (φ ∘ ![a, b, z]) = ![φ a, φ b, φ z] := by
  funext i; fin_cases i <;> rfl

end Helpers

section DeductiveSystems

variable {L : Language.{u, v}} {S : Type w} [L.Structure S]
  {g : L.Term (Fin 1)} {z : S} {τ : Set (L.Term (Fin 3))} {Δ : Set S}

/-- Binary deductive relation induced on an `L`-structure `S` by `(τ, Δ, z)`:
`deductiveRel τ Δ z a b` holds iff `t.realize ![a, b, z] ∈ Δ` for every `t ∈ τ`. -/
@[expose]
def deductiveRel (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z a b : S) : Prop :=
  ∀ t ∈ τ, t.realize ![a, b, z] ∈ Δ

/-- Definitional equality for `deductiveRel`. -/
theorem deductiveRel_def (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z a b : S) :
    deductiveRel τ Δ z a b = (∀ t ∈ τ, t.realize ![a, b, z] ∈ Δ) := rfl

/-- Membership characterization for `deductiveRel`. -/
@[grind =] theorem deductiveRel_iff {a b : S} :
    deductiveRel τ Δ z a b ↔ ∀ t ∈ τ, t.realize ![a, b, z] ∈ Δ := Iff.rfl

/-- `deductiveRel` is monotone in the target subset `Δ`. -/
theorem deductiveRel_mono_set {Δ₁ Δ₂ : Set S} (hΔ : Δ₁ ⊆ Δ₂) {a b : S}
    (h : deductiveRel τ Δ₁ z a b) : deductiveRel τ Δ₂ z a b :=
  fun t ht ↦ hΔ (h t ht)

/-- `deductiveRel` is antitone in the ternary term set `τ`. -/
theorem deductiveRel_anti_terms {τ₁ τ₂ : Set (L.Term (Fin 3))} (hτ : τ₁ ⊆ τ₂) {a b : S}
    (h : deductiveRel τ₂ Δ z a b) : deductiveRel τ₁ Δ z a b :=
  fun t ht ↦ h t (hτ ht)

/-- Deductive class `{b : S | deductiveRel τ Δ z x b}` of `x : S` with respect to `(τ, Δ, z)`. -/
@[expose]
def deductiveClass (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z x : S) : Set S :=
  {b : S | deductiveRel τ Δ z x b}

/-- Definitional equality for `deductiveClass`. -/
theorem deductiveClass_def (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z x : S) :
    deductiveClass τ Δ z x = {b : S | deductiveRel τ Δ z x b} := rfl

/-- Membership characterization for `deductiveClass`. -/
@[simp, grind =] theorem mem_deductiveClass_iff {x b : S} :
    b ∈ deductiveClass τ Δ z x ↔ deductiveRel τ Δ z x b := Iff.rfl

/-- `deductiveClass` is monotone in the subset `Δ`. -/
theorem deductiveClass_mono_set {Δ₁ Δ₂ : Set S} (hΔ : Δ₁ ⊆ Δ₂) (z x : S) :
    deductiveClass τ Δ₁ z x ⊆ deductiveClass τ Δ₂ z x :=
  fun _ hb ↦ deductiveRel_mono_set hΔ hb

/-- Chajda's ternary `(g, z)`-`τ`-deductive system on an `L`-structure `S`:
1. `g.realize ![z] ∈ Δ` (base membership);
2. if `a ∈ Δ` and `deductiveRel τ Δ z a b`, then `b ∈ Δ` (collective detachment);
3. for every `b ∈ Δ`, `deductiveRel τ Δ z (g.realize ![z]) b` (base compatibility). -/
@[expose]
def IsTernaryDeductiveSystem (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3)))
    (Δ : Set S) : Prop :=
  g.realize ![z] ∈ Δ ∧ (∀ a b : S, a ∈ Δ → deductiveRel τ Δ z a b → b ∈ Δ) ∧
    (∀ b ∈ Δ, deductiveRel τ Δ z (g.realize ![z]) b)

/-- Definitional equality for `IsTernaryDeductiveSystem`. -/
theorem isTernaryDeductiveSystem_def (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3)))
    (Δ : Set S) :
    IsTernaryDeductiveSystem g z τ Δ =
      (g.realize ![z] ∈ Δ ∧ (∀ a b : S, a ∈ Δ → deductiveRel τ Δ z a b → b ∈ Δ) ∧
        (∀ b ∈ Δ, deductiveRel τ Δ z (g.realize ![z]) b)) := rfl

/-- Unfolding equivalence for `IsTernaryDeductiveSystem`. -/
@[grind =] theorem isTernaryDeductiveSystem_iff :
    IsTernaryDeductiveSystem g z τ Δ ↔
      g.realize ![z] ∈ Δ ∧ (∀ a b : S, a ∈ Δ → (∀ t ∈ τ, t.realize ![a, b, z] ∈ Δ) → b ∈ Δ) ∧
        (∀ b ∈ Δ, ∀ t ∈ τ, t.realize ![g.realize ![z], b, z] ∈ Δ) := Iff.rfl

/-- Singleton-term specialization of `IsTernaryDeductiveSystem` for `τ = {t}`. -/
theorem isTernaryDeductiveSystem_singleton_iff {t : L.Term (Fin 3)} :
    IsTernaryDeductiveSystem g z {t} Δ ↔
      g.realize ![z] ∈ Δ ∧ (∀ a b : S, a ∈ Δ → t.realize ![a, b, z] ∈ Δ → b ∈ Δ) ∧
        (∀ b ∈ Δ, t.realize ![g.realize ![z], b, z] ∈ Δ) := by
  simp [isTernaryDeductiveSystem_iff]

/-- Base-element membership `g.realize ![z] ∈ Δ` of a ternary `(g, z)`-`τ`-deductive system. -/
theorem IsTernaryDeductiveSystem.base_mem (hΔ : IsTernaryDeductiveSystem g z τ Δ) :
    g.realize ![z] ∈ Δ := hΔ.1

/-- Collective detachment rule of a ternary `(g, z)`-`τ`-deductive system. -/
theorem IsTernaryDeductiveSystem.detachment (hΔ : IsTernaryDeductiveSystem g z τ Δ) {a b : S}
    (ha : a ∈ Δ) (hab : deductiveRel τ Δ z a b) : b ∈ Δ := hΔ.2.1 a b ha hab

/-- Base-compatibility rule `b ∈ Δ → deductiveRel τ Δ z (g.realize ![z]) b`. -/
theorem IsTernaryDeductiveSystem.deductiveRel_base (hΔ : IsTernaryDeductiveSystem g z τ Δ) {b : S}
    (hb : b ∈ Δ) : deductiveRel τ Δ z (g.realize ![z]) b := hΔ.2.2 b hb

/-- Compatibility of `(Δ, z)` with the fundamental operations of `S`: every `k`-ary function symbol
of `L` preserves `deductiveRel τ Δ z` coordinatewise. -/
@[expose]
def IsCompatibleDeductiveSystem (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z : S) : Prop :=
  ∀ ⦃k : ℕ⦄ (f : L.Functions k) (as bs : Fin k → S), (∀ i, deductiveRel τ Δ z (as i) (bs i)) →
    deductiveRel τ Δ z (Structure.funMap f as) (Structure.funMap f bs)

/-- Definitional equality for `IsCompatibleDeductiveSystem`. -/
theorem isCompatibleDeductiveSystem_def (τ : Set (L.Term (Fin 3))) (Δ : Set S) (z : S) :
    IsCompatibleDeductiveSystem τ Δ z =
      (∀ ⦃k : ℕ⦄ (f : L.Functions k) (as bs : Fin k → S),
        (∀ i, deductiveRel τ Δ z (as i) (bs i)) →
        deductiveRel τ Δ z (Structure.funMap f as) (Structure.funMap f bs)) := rfl

/-- Unfolding equivalence for `IsCompatibleDeductiveSystem`. -/
@[grind =] theorem isCompatibleDeductiveSystem_iff :
    IsCompatibleDeductiveSystem τ Δ z ↔
      ∀ ⦃k : ℕ⦄ (f : L.Functions k) (as bs : Fin k → S),
        (∀ i, ∀ t ∈ τ, t.realize ![as i, bs i, z] ∈ Δ) →
        ∀ t ∈ τ, t.realize ![Structure.funMap f as, Structure.funMap f bs, z] ∈ Δ := Iff.rfl

/-- Structural term compatibility: every `L`-term `q` preserves `deductiveRel τ Δ z`. -/
theorem IsCompatibleDeductiveSystem.realize_term {α : Type*}
    (hc : IsCompatibleDeductiveSystem τ Δ z) (q : L.Term α) {as bs : α → S}
    (h : ∀ i, deductiveRel τ Δ z (as i) (bs i)) :
    deductiveRel τ Δ z (q.realize as) (q.realize bs) := by
  induction q with
  | var i => exact h i
  | func f _ ih => exact hc f _ _ fun j ↦ ih j

/-- Mixed equality-and-relation term compatibility when `deductiveRel τ Δ z` is reflexive. -/
theorem IsCompatibleDeductiveSystem.realize_term_of_eq_or_rel {α : Type*}
    (hc : IsCompatibleDeductiveSystem τ Δ z) (hrefl : ∀ x : S, deductiveRel τ Δ z x x)
    (q : L.Term α) {as bs : α → S} (h : ∀ i, as i = bs i ∨ deductiveRel τ Δ z (as i) (bs i)) :
    deductiveRel τ Δ z (q.realize as) (q.realize bs) :=
  hc.realize_term q fun i ↦ (h i).elim (fun heq ↦ heq ▸ hrefl (as i)) id

/-- Polynomial (term with parameters in `S`) compatibility over `L[[S]]`. -/
theorem IsCompatibleDeductiveSystem.realize_term_withConstants {α : Type*}
    (hc : IsCompatibleDeductiveSystem τ Δ z) (hrefl : ∀ x : S, deductiveRel τ Δ z x x)
    (q : L[[S]].Term α) {as bs : α → S} (h : ∀ i, deductiveRel τ Δ z (as i) (bs i)) :
    deductiveRel τ Δ z (q.realize as) (q.realize bs) := by
  induction q with
  | var i => exact h i
  | @func k f _ ih =>
    cases k with
    | zero => rcases f with f₀ | s <;> [exact hc f₀ _ _ fun j ↦ ih j; exact hrefl s]
    | succ _ => rcases f with f₀ | e <;> [exact hc f₀ _ _ fun j ↦ ih j; exact isEmptyElim e]

/-! ### Basic Propositions, Homomorphism Pullbacks, and Closure Operator -/

/-- If `Δ` is a ternary `(g, z)`-`τ`-deductive system and `deductiveRel τ Δ z (g.realize ![z]) b`,
then `b ∈ Δ`. -/
theorem IsTernaryDeductiveSystem.mem_of_deductiveRel_base {b : S}
    (hΔ : IsTernaryDeductiveSystem g z τ Δ) (hb : deductiveRel τ Δ z (g.realize ![z]) b) :
    b ∈ Δ := hΔ.detachment hΔ.base_mem hb

/-- In a ternary `(g, z)`-`τ`-deductive system `Δ`,
`b ∈ Δ ↔ deductiveRel τ Δ z (g.realize ![z]) b`. -/
theorem IsTernaryDeductiveSystem.mem_iff_deductiveRel_base {b : S}
    (hΔ : IsTernaryDeductiveSystem g z τ Δ) :
    b ∈ Δ ↔ deductiveRel τ Δ z (g.realize ![z]) b :=
  ⟨hΔ.deductiveRel_base, hΔ.mem_of_deductiveRel_base⟩

/-- Singleton corollary: if `IsTernaryDeductiveSystem g z {t} Δ` and
`t.realize ![g.realize ![z], b, z] ∈ Δ`, then `b ∈ Δ`. -/
theorem IsTernaryDeductiveSystem.mem_of_singleton_realize {t : L.Term (Fin 3)} {b : S}
    (hΔ : IsTernaryDeductiveSystem g z {t} Δ) (hb : t.realize ![g.realize ![z], b, z] ∈ Δ) :
    b ∈ Δ :=
  hΔ.mem_of_deductiveRel_base fun _ hs ↦ (Set.mem_singleton_iff.mp hs) ▸ hb

/-- Every ternary `(g, z)`-`τ`-deductive system `Δ` coincides with `deductiveClass τ Δ z (g(z))`. -/
theorem IsTernaryDeductiveSystem.eq_deductiveClass (hΔ : IsTernaryDeductiveSystem g z τ Δ) :
    Δ = deductiveClass τ Δ z (g.realize ![z]) :=
  Set.ext fun _ ↦ hΔ.mem_iff_deductiveRel_base

/-- Preorder criterion: if `deductiveRel τ K e` is reflexive and transitive and
`K = deductiveClass τ K e (v.realize ![e])`, then `IsTernaryDeductiveSystem v e τ K`. -/
theorem isTernaryDeductiveSystem_of_refl_trans {v : L.Term (Fin 1)} {e : S} {K : Set S}
    (hrefl : ∀ x : S, deductiveRel τ K e x x)
    (htrans : ∀ a b c : S, deductiveRel τ K e a b → deductiveRel τ K e b c →
      deductiveRel τ K e a c)
    (hK : K = deductiveClass τ K e (v.realize ![e])) :
    IsTernaryDeductiveSystem v e τ K := by
  refine ⟨?_, fun a b ha hab ↦ ?_, fun b hb ↦ ?_⟩
  · rw [hK, mem_deductiveClass_iff]; exact hrefl (v.realize ![e])
  · rw [hK, mem_deductiveClass_iff] at ha ⊢; exact htrans (v.realize ![e]) a b ha hab
  · rw [hK, mem_deductiveClass_iff] at hb; exact hb

/-- The whole carrier `Set.univ` is a ternary `(g, z)`-`τ`-deductive system. -/
theorem isTernaryDeductiveSystem_univ (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3))) :
    IsTernaryDeductiveSystem g z τ (Set.univ : Set S) := by
  simp [isTernaryDeductiveSystem_iff]

/-- Binary intersection of ternary `(g, z)`-`τ`-deductive systems is a deductive system. -/
theorem IsTernaryDeductiveSystem.inter {Δ₁ Δ₂ : Set S} (h₁ : IsTernaryDeductiveSystem g z τ Δ₁)
    (h₂ : IsTernaryDeductiveSystem g z τ Δ₂) : IsTernaryDeductiveSystem g z τ (Δ₁ ∩ Δ₂) :=
  ⟨⟨h₁.base_mem, h₂.base_mem⟩,
    fun _ _ ha hab ↦ ⟨h₁.detachment ha.1 fun t ht ↦ (hab t ht).1,
      h₂.detachment ha.2 fun t ht ↦ (hab t ht).2⟩,
    fun _ hb t ht ↦ ⟨h₁.deductiveRel_base hb.1 t ht, h₂.deductiveRel_base hb.2 t ht⟩⟩

/-- Arbitrary indexed intersection of ternary `(g, z)`-`τ`-deductive systems is closed. -/
theorem isTernaryDeductiveSystem_iInter {ι : Sort*} {Δ : ι → Set S}
    (h : ∀ i, IsTernaryDeductiveSystem g z τ (Δ i)) : IsTernaryDeductiveSystem g z τ (⋂ i, Δ i) :=
  ⟨Set.mem_iInter.mpr fun i ↦ (h i).base_mem,
    fun _ _ ha hab ↦ Set.mem_iInter.mpr fun i ↦
      (h i).detachment (Set.mem_iInter.mp ha i) fun t ht ↦ Set.mem_iInter.mp (hab t ht) i,
    fun _ hb t ht ↦ Set.mem_iInter.mpr fun i ↦
      (h i).deductiveRel_base (Set.mem_iInter.mp hb i) t ht⟩

/-- Arbitrary set intersection of ternary `(g, z)`-`τ`-deductive systems is closed. -/
theorem isTernaryDeductiveSystem_sInter {𝒟 : Set (Set S)}
    (h : ∀ D ∈ 𝒟, IsTernaryDeductiveSystem g z τ D) : IsTernaryDeductiveSystem g z τ (⋂₀ 𝒟) :=
  ⟨Set.mem_sInter.mpr fun D hD ↦ (h D hD).base_mem,
    fun _ _ ha hab ↦ Set.mem_sInter.mpr fun D hD ↦
      (h D hD).detachment (Set.mem_sInter.mp ha D hD) fun t ht ↦ Set.mem_sInter.mp (hab t ht) D hD,
    fun _ hb t ht ↦ Set.mem_sInter.mpr fun D hD ↦
      (h D hD).deductiveRel_base (Set.mem_sInter.mp hb D hD) t ht⟩

/-- Least ternary `(g, z)`-`τ`-deductive system on `S` containing `X ⊆ S`. -/
@[expose]
def deductiveClosure (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3))) (X : Set S) :
    Set S := ⋂₀ {D : Set S | X ⊆ D ∧ IsTernaryDeductiveSystem g z τ D}

/-- Definitional equality for `deductiveClosure`. -/
theorem deductiveClosure_def (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3))) (X : Set S) :
    deductiveClosure g z τ X = ⋂₀ {D : Set S | X ⊆ D ∧ IsTernaryDeductiveSystem g z τ D} := rfl

/-- Every generating set `X` is contained in `deductiveClosure g z τ X`. -/
theorem subset_deductiveClosure (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3)))
    (X : Set S) : X ⊆ deductiveClosure g z τ X := Set.subset_sInter fun _ hD ↦ hD.1

/-- `deductiveClosure g z τ X` is a ternary `(g, z)`-`τ`-deductive system. -/
theorem isTernaryDeductiveSystem_deductiveClosure (g : L.Term (Fin 1)) (z : S)
    (τ : Set (L.Term (Fin 3))) (X : Set S) :
    IsTernaryDeductiveSystem g z τ (deductiveClosure g z τ X) :=
  isTernaryDeductiveSystem_sInter fun _ hD ↦ hD.2

/-- Minimality of `deductiveClosure g z τ X` among `(g, z)`-`τ`-deductive systems. -/
@[grind =] theorem deductiveClosure_subset_iff {X : Set S}
    (hΔ : IsTernaryDeductiveSystem g z τ Δ) : deductiveClosure g z τ X ⊆ Δ ↔ X ⊆ Δ :=
  ⟨(subset_deductiveClosure g z τ X).trans, fun hX ↦ Set.sInter_subset_of_mem ⟨hX, hΔ⟩⟩

/-- Bundled `ClosureOperator` generating ternary `(g, z)`-`τ`-deductive systems on `S`. -/
@[expose]
def deductiveClosureOperator (g : L.Term (Fin 1)) (z : S) (τ : Set (L.Term (Fin 3))) :
    ClosureOperator (Set S) :=
  ClosureOperator.mk' (deductiveClosure g z τ)
    (fun _ _ h ↦ (deductiveClosure_subset_iff (isTernaryDeductiveSystem_deductiveClosure g z τ _)).2
      (h.trans (subset_deductiveClosure g z τ _)))
    (subset_deductiveClosure g z τ)
    (fun _ ↦ (deductiveClosure_subset_iff (isTernaryDeductiveSystem_deductiveClosure g z τ _)).2
      Set.Subset.rfl)

/-- Underlying map of `deductiveClosureOperator` is `deductiveClosure`. -/
@[simp] theorem deductiveClosureOperator_apply (g : L.Term (Fin 1)) (z : S)
    (τ : Set (L.Term (Fin 3))) (X : Set S) :
    deductiveClosureOperator g z τ X = deductiveClosure g z τ X := rfl

/-- The whole carrier `Set.univ` is a compatible deductive system for every `(τ, z)`. -/
theorem isCompatibleDeductiveSystem_univ (τ : Set (L.Term (Fin 3))) (z : S) :
    IsCompatibleDeductiveSystem τ (Set.univ : Set S) z := by
  simp [isCompatibleDeductiveSystem_iff]

/-- Binary intersection preserves `IsCompatibleDeductiveSystem`. -/
theorem IsCompatibleDeductiveSystem.inter {Δ₁ Δ₂ : Set S}
    (h₁ : IsCompatibleDeductiveSystem τ Δ₁ z) (h₂ : IsCompatibleDeductiveSystem τ Δ₂ z) :
    IsCompatibleDeductiveSystem τ (Δ₁ ∩ Δ₂) z :=
  fun _ f as bs hab t ht ↦
    ⟨h₁ f as bs (fun i s hs ↦ (hab i s hs).1) t ht, h₂ f as bs (fun i s hs ↦ (hab i s hs).2) t ht⟩

/-- Arbitrary indexed intersection preserves `IsCompatibleDeductiveSystem`. -/
theorem isCompatibleDeductiveSystem_iInter {ι : Sort*} {Δ : ι → Set S}
    (h : ∀ i, IsCompatibleDeductiveSystem τ (Δ i) z) :
    IsCompatibleDeductiveSystem τ (⋂ i, Δ i) z :=
  fun _ f as bs hab t ht ↦ Set.mem_iInter.mpr fun i ↦
    h i f as bs (fun j s hs ↦ Set.mem_iInter.mp (hab j s hs) i) t ht

/-- Arbitrary set intersection preserves `IsCompatibleDeductiveSystem`. -/
theorem isCompatibleDeductiveSystem_sInter {𝒟 : Set (Set S)}
    (h : ∀ D ∈ 𝒟, IsCompatibleDeductiveSystem τ D z) :
    IsCompatibleDeductiveSystem τ (⋂₀ 𝒟) z :=
  fun _ f as bs hab t ht ↦ Set.mem_sInter.mpr fun D hD ↦
    h D hD f as bs (fun j s hs ↦ Set.mem_sInter.mp (hab j s hs) D hD) t ht

end DeductiveSystems

section Preimage

variable {L : Language.{u, v}} {S₁ : Type w} {S₂ : Type w'} [L.Structure S₁] [L.Structure S₂]

/-- Pulling back `Δ ⊆ S₂` along an `L`-homomorphism `φ : S₁ →[L] S₂` pulls back `deductiveRel`. -/
theorem deductiveRel_preimage_iff (φ : S₁ →[L] S₂) (τ : Set (L.Term (Fin 3))) (Δ : Set S₂)
    (z a b : S₁) :
    deductiveRel τ (φ ⁻¹' Δ) z a b ↔ deductiveRel τ Δ (φ z) (φ a) (φ b) := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [Set.mem_preimage, ← HomClass.realize_term φ, hom_comp_fin3]

/-- Preimage of a ternary `(g, φ z)`-`τ`-deductive system along `φ : S₁ →[L] S₂` is a ternary
`(g, z)`-`τ`-deductive system. -/
theorem IsTernaryDeductiveSystem.preimage {g : L.Term (Fin 1)} {z : S₁}
    {τ : Set (L.Term (Fin 3))} {Δ : Set S₂} (φ : S₁ →[L] S₂)
    (hΔ : IsTernaryDeductiveSystem g (φ z) τ Δ) :
    IsTernaryDeductiveSystem g z τ (φ ⁻¹' Δ) := by
  have hgz : φ (g.realize ![z]) = g.realize ![φ z] := by
    rw [← HomClass.realize_term φ, hom_comp_fin1]
  refine ⟨?_, fun a b ha hab ↦ ?_, fun b hb ↦ ?_⟩
  · change φ (g.realize ![z]) ∈ Δ; rw [hgz]; exact hΔ.base_mem
  · exact hΔ.detachment ha ((deductiveRel_preimage_iff φ τ Δ z a b).mp hab)
  · rw [deductiveRel_preimage_iff, hgz]; exact hΔ.deductiveRel_base hb

/-- Preimage of a compatible deductive system along `φ : S₁ →[L] S₂` is compatible. -/
theorem IsCompatibleDeductiveSystem.preimage {τ : Set (L.Term (Fin 3))} {Δ : Set S₂} {z : S₁}
    (φ : S₁ →[L] S₂) (hc : IsCompatibleDeductiveSystem τ Δ (φ z)) :
    IsCompatibleDeductiveSystem τ (φ ⁻¹' Δ) z := by
  intro k f as bs hab
  rw [deductiveRel_preimage_iff, φ.map_fun, φ.map_fun]
  exact hc f (φ ∘ as) (φ ∘ bs) fun i ↦ (deductiveRel_preimage_iff φ τ Δ z (as i) (bs i)).mp (hab i)

end Preimage

/-! ### Difference Systems, Subregular Varieties, and Chajda's Congruence Correspondence -/

section DifferenceAndCorrespondence

variable {L : Language.{u, v}}

/-- The congruence class `{x : S | θ (g.realize ![z]) x}` of `g.realize ![z]` modulo `θ`. -/
@[expose]
def Congruence.baseClass {S : Type w} [L.Structure S] (θ : L.Congruence S) (g : L.Term (Fin 1))
    (z : S) : Set S := {x : S | θ (g.realize ![z]) x}

/-- Definitional equality for `Congruence.baseClass`. -/
theorem Congruence.baseClass_def {S : Type w} [L.Structure S] (θ : L.Congruence S)
    (g : L.Term (Fin 1)) (z : S) : θ.baseClass g z = {x : S | θ (g.realize ![z]) x} := rfl

/-- Membership characterization for `Congruence.baseClass`. -/
@[simp, grind =] theorem Congruence.mem_baseClass_iff {S : Type w} [L.Structure S]
    {θ : L.Congruence S} {g : L.Term (Fin 1)} {z x : S} :
    x ∈ θ.baseClass g z ↔ θ (g.realize ![z]) x := Iff.rfl

/-- `Congruence.baseClass` is monotone in `θ`. -/
theorem Congruence.baseClass_mono {S : Type w} [L.Structure S] {θ₁ θ₂ : L.Congruence S}
    (h : θ₁ ≤ θ₂) (g : L.Term (Fin 1)) (z : S) : θ₁.baseClass g z ⊆ θ₂.baseClass g z :=
  fun _ hx ↦ h hx

/-- Base class of `⊥ : L.Congruence S` is `{g.realize ![z]}`. -/
@[simp] theorem Congruence.baseClass_bot {S : Type w} [L.Structure S] (g : L.Term (Fin 1))
    (z : S) : (⊥ : L.Congruence S).baseClass g z = {g.realize ![z]} := by
  ext x; simp [eq_comm]

/-- Base class of `⊤ : L.Congruence S` is `Set.univ`. -/
@[simp] theorem Congruence.baseClass_top {S : Type w} [L.Structure S] (g : L.Term (Fin 1))
    (z : S) : (⊤ : L.Congruence S).baseClass g z = Set.univ := by
  ext x; simp

namespace Variety

variable {V : L.Variety} {g : L.Term (Fin 1)} {τ : Set (L.Term (Fin 3))}

/-- A subset `τ ⊆ L.Term (Fin 3)` is a `g`-difference system for an equational variety `V` (in
carrier universe `w`) if `τ` is finite and, in every `V`-model `M : Type w`,
`(∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) ↔ a = b` for all `a, b, c : M`. -/
@[expose]
def IsDifferenceSystem (V : L.Variety) (g : L.Term (Fin 1)) (τ : Set (L.Term (Fin 3))) : Prop :=
  τ.Finite ∧ ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
    ∀ a b c : M, (∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) ↔ a = b

/-- Definitional equality for `Variety.IsDifferenceSystem`. -/
theorem isDifferenceSystem_def (V : L.Variety) (g : L.Term (Fin 1)) (τ : Set (L.Term (Fin 3))) :
    V.IsDifferenceSystem.{u, v, w} g τ =
      (τ.Finite ∧ ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
        ∀ a b c : M, (∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) ↔ a = b) := rfl

/-- Unfolding equivalence for `Variety.IsDifferenceSystem`. -/
@[grind =] theorem isDifferenceSystem_iff :
    V.IsDifferenceSystem.{u, v, w} g τ ↔
      τ.Finite ∧ ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
        ∀ a b c : M, (∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) ↔ a = b := Iff.rfl

/-- Finiteness of a `g`-difference system `τ`. -/
theorem IsDifferenceSystem.finite (hτ : V.IsDifferenceSystem.{u, v, w} g τ) : τ.Finite := hτ.1

/-- Equational separation equivalence `(∀ t ∈ τ, t(a, b, c) = g(c)) ↔ a = b` in any `V`-model. -/
theorem IsDifferenceSystem.forall_realize_eq_iff (hτ : V.IsDifferenceSystem.{u, v, w} g τ)
    {M : Type w} [L.Structure M] (hM : V.Models M) (a b c : M) :
    (∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) ↔ a = b := hτ.2 hM a b c

/-- Diagonal identity `t.realize ![a, a, c] = g.realize ![c]` for every `t ∈ τ` in any `V`-model.
-/
theorem IsDifferenceSystem.realize_diag (hτ : V.IsDifferenceSystem.{u, v, w} g τ)
    {M : Type w} [L.Structure M] (hM : V.Models M) {t : L.Term (Fin 3)} (ht : t ∈ τ) (a c : M) :
    t.realize ![a, a, c] = g.realize ![c] :=
  (hτ.forall_realize_eq_iff hM a a c).mpr rfl t ht

/-- Separation implication `(∀ t ∈ τ, t(a, b, c) = g(c)) → a = b` in any `V`-model. -/
theorem IsDifferenceSystem.eq_of_forall_realize_eq (hτ : V.IsDifferenceSystem.{u, v, w} g τ)
    {M : Type w} [L.Structure M] (hM : V.Models M) {a b : M} (c : M)
    (hab : ∀ t ∈ τ, t.realize ![a, b, c] = g.realize ![c]) : a = b :=
  (hτ.forall_realize_eq_iff hM a b c).mp hab

/-- Every `g`-difference system for a variety admitting a nontrivial model in `Type w` is
nonempty. -/
theorem IsDifferenceSystem.nonempty_of_nontrivial (hτ : V.IsDifferenceSystem.{u, v, w} g τ)
    (M : Type w) [L.Structure M] [Nontrivial M] (hM : V.Models M) : τ.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; rintro rfl
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  exact hab (hτ.eq_of_forall_realize_eq hM a fun _ ht ↦ False.elim ht)

/-- A `g`-difference system transfers to any subvariety. -/
theorem IsDifferenceSystem.mono {V₁ V₂ : L.Variety}
    (hsub : ∀ ⦃M : Type w⦄ [L.Structure M], V₁.Models M → V₂.Models M)
    (hτ : V₂.IsDifferenceSystem.{u, v, w} g τ) : V₁.IsDifferenceSystem.{u, v, w} g τ :=
  ⟨hτ.1, fun _ _ hM ↦ hτ.2 (hsub hM)⟩

/-- An equational variety `V` is subregular with respect to `g` (in carrier universe `w`) if in
every `V`-model `M : Type w` and at every `b : M`, congruences are uniquely determined by their
`g.realize ![b]`-congruence class. -/
@[expose]
def IsSubregularFor (V : L.Variety) (g : L.Term (Fin 1)) : Prop :=
  ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
    ∀ (b : M) (σ ρ : L.Congruence M),
      {x : M | σ (g.realize ![b]) x} = {x : M | ρ (g.realize ![b]) x} → σ = ρ

/-- Definitional equality for `Variety.IsSubregularFor`. -/
theorem isSubregularFor_def (V : L.Variety) (g : L.Term (Fin 1)) :
    V.IsSubregularFor.{u, v, w} g =
      (∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
        ∀ (b : M) (σ ρ : L.Congruence M),
          {x : M | σ (g.realize ![b]) x} = {x : M | ρ (g.realize ![b]) x} → σ = ρ) := rfl

/-- Unfolding equivalence for `Variety.IsSubregularFor`. -/
@[grind =] theorem isSubregularFor_iff :
    V.IsSubregularFor.{u, v, w} g ↔
      ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
        ∀ (b : M) (σ ρ : L.Congruence M),
          {x : M | σ (g.realize ![b]) x} = {x : M | ρ (g.realize ![b]) x} → σ = ρ := Iff.rfl

/-- For `Term.var i`, `IsSubregularFor` recovers classical congruence regularity. -/
theorem isSubregularFor_var_iff (i : Fin 1) :
    V.IsSubregularFor.{u, v, w} (Term.var i) ↔
      ∀ ⦃M : Type w⦄ [L.Structure M], V.Models M →
        ∀ (b : M) (σ ρ : L.Congruence M), {x : M | σ b x} = {x : M | ρ b x} → σ = ρ := by
  fin_cases i; rfl

end Variety

/-- **Chajda's Congruence-to-Deductive-System Theorem (induced relation)**: if `τ` is an
`h`-difference system for `V` and `S` models `V`, then for every `θ : L.Congruence S` and `z : S`,
`deductiveRel τ {x : S | θ (h.realize ![z]) x} z` coincides with `θ`. -/
theorem deductiveRel_congruenceClass_iff {V : L.Variety} {h : L.Term (Fin 1)}
    {τ : Set (L.Term (Fin 3))} (hτ : V.IsDifferenceSystem.{u, v, w} h τ)
    {S : Type w} [L.Structure S] (hS : V.Models S) (θ : L.Congruence S) (z a b : S) :
    deductiveRel τ {x : S | θ (h.realize ![z]) x} z a b ↔ θ a b := by
  have hiff := hτ.forall_realize_eq_iff (hS.quotient θ) (θ.quotMk a) (θ.quotMk b) (θ.quotMk z)
  rw [← θ.quotMk_eq_iff, ← hiff, deductiveRel_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [← hom_comp_fin3 θ.quotMk a b z, ← hom_comp_fin1 θ.quotMk z,
    θ.realize_term_quotMk t ![a, b, z], θ.realize_term_quotMk h ![z], θ.quotMk_eq_iff,
    Set.mem_ofPred_eq]
  exact ⟨θ.symm, θ.symm⟩

/-- **Chajda's Congruence-to-Deductive-System Theorem (ternary deductive system)**:
`{x : S | θ (h.realize ![z]) x}` is a ternary `(h, z)`-`τ`-deductive system on `S`. -/
theorem isTernaryDeductiveSystem_congruenceClass {V : L.Variety} {h : L.Term (Fin 1)}
    {τ : Set (L.Term (Fin 3))} (hτ : V.IsDifferenceSystem.{u, v, w} h τ)
    {S : Type w} [L.Structure S] (hS : V.Models S) (θ : L.Congruence S) (z : S) :
    IsTernaryDeductiveSystem h z τ {x : S | θ (h.realize ![z]) x} :=
  ⟨θ.refl _,
    fun a b ha hab ↦ θ.trans ha ((deductiveRel_congruenceClass_iff hτ hS θ z a b).mp hab),
    fun b hb ↦ (deductiveRel_congruenceClass_iff hτ hS θ z (h.realize ![z]) b).mpr hb⟩

/-- **Chajda's Congruence-to-Deductive-System Theorem (compatibility)**:
`{x : S | θ (h.realize ![z]) x}` is a compatible deductive system on `S`. -/
theorem isCompatibleDeductiveSystem_congruenceClass {V : L.Variety} {h : L.Term (Fin 1)}
    {τ : Set (L.Term (Fin 3))} (hτ : V.IsDifferenceSystem.{u, v, w} h τ)
    {S : Type w} [L.Structure S] (hS : V.Models S) (θ : L.Congruence S) (z : S) :
    IsCompatibleDeductiveSystem τ {x : S | θ (h.realize ![z]) x} z := fun _ f as bs hab ↦
  (deductiveRel_congruenceClass_iff hτ hS θ z _ _).mpr <|
    θ.fun_equiv f fun i ↦ (deductiveRel_congruenceClass_iff hτ hS θ z (as i) (bs i)).mp (hab i)

/-- **Subregularity from a Difference System** (Chajda): every variety `V` admitting an
`h`-difference system `τ` is subregular with respect to `h`. -/
theorem Variety.isSubregularFor_of_isDifferenceSystem {V : L.Variety} {h : L.Term (Fin 1)}
    {τ : Set (L.Term (Fin 3))} (hτ : V.IsDifferenceSystem.{u, v, w} h τ) :
    V.IsSubregularFor.{u, v, w} h := fun _ _ hM b σ ρ hEq ↦
  Congruence.ext fun x y ↦ by
    rw [← deductiveRel_congruenceClass_iff hτ hM σ b x y, hEq,
      deductiveRel_congruenceClass_iff hτ hM ρ b x y]

private noncomputable def freeTermRepFin3
    (K : Set (CategoryTheory.Bundled.{w} L.Structure))
    (q : FreeAlgebra K (ULift.{w} (Fin 3))) : L.Term (Fin 3) :=
  (Classical.choose (FreeAlgebra.quotMk_surjective K (ULift.{w} (Fin 3)) q)).relabel ULift.down

private theorem liftOfMem_freeTermRepFin3
    {K : Set (CategoryTheory.Bundled.{w} L.Structure)} {M : Type w} [L.Structure M]
    (hMK : CategoryTheory.Bundled.of (c := L.Structure) M ∈ K) (v : Fin 3 → M)
    (q : FreeAlgebra K (ULift.{w} (Fin 3))) :
    FreeAlgebra.liftOfMem hMK (v ∘ ULift.down) q = (freeTermRepFin3 K q).realize v := by
  let t' := Classical.choose (FreeAlgebra.quotMk_surjective K (ULift.{w} (Fin 3)) q)
  have ht' : FreeAlgebra.quotMk K (ULift.{w} (Fin 3)) t' = q :=
    Classical.choose_spec (FreeAlgebra.quotMk_surjective K (ULift.{w} (Fin 3)) q)
  calc
    FreeAlgebra.liftOfMem hMK (v ∘ ULift.down) q
        = FreeAlgebra.liftOfMem hMK (v ∘ ULift.down)
            (FreeAlgebra.quotMk K (ULift.{w} (Fin 3)) t') := by rw [ht']
    _ = t'.realize (v ∘ ULift.down) := FreeAlgebra.liftOfMem_quotMk hMK (v ∘ ULift.down) t'
    _ = (freeTermRepFin3 K q).realize v := by simp [freeTermRepFin3, t', Term.realize_relabel]

/-- **Existence of a Difference System from Subregularity** (Chajda): if a variety `V` is
subregular with respect to `h` in universe `max u w`, then `V` admits a finite `h`-difference
system `τ ⊆ L.Term (Fin 3)` in carrier universe `w`. -/
theorem Variety.exists_isDifferenceSystem_of_isSubregularFor {V : L.Variety}
    {h : L.Term (Fin 1)} (hsub : V.IsSubregularFor.{u, v, max u w} h) :
    ∃ τ : Set (L.Term (Fin 3)), V.IsDifferenceSystem.{u, v, w} h τ := by
  classical
  -- Step 1: Work in the 3-generated free `V`-algebra `F`, comparing `θ = Con(x₀, x₁)` with the
  -- congruence `ρ` generated by all pairs `(h(x₂), q)` in the `h(x₂)`-class of `θ`.
  let K : Set (CategoryTheory.Bundled.{w} L.Structure) :=
    modelsFinEquations.{u, v, w} V.equations
  let F := FreeAlgebra K (ULift.{w} (Fin 3))
  have hF : V.Models.{u, v, max u w} F := fun e he ↦
    FreeAlgebra.satisfiesEquation_of_equationalCongruence _
      (equationalCongruence_rel.mpr fun B hB ↦ hB e he)
  let x : Fin 3 → F := fun i ↦ FreeAlgebra.iot K (ULift.{w} (Fin 3)) ⟨i⟩
  let θ : L.Congruence F := Congruence.principal (x 0) (x 1)
  let R : Set (F × F) := {p : F × F | p.1 = h.realize ![x 2] ∧ θ (h.realize ![x 2]) p.2}
  let ρ : L.Congruence F := Congruence.conGenSet R
  have hρθ : ρ ≤ θ := Congruence.conGenSet_le_iff.mpr fun p hp ↦ hp.1.symm ▸ hp.2
  have hclass : {y : F | ρ (h.realize ![x 2]) y} = {y : F | θ (h.realize ![x 2]) y} :=
    Set.ext fun y ↦ ⟨fun hy ↦ hρθ hy, fun hy ↦ Congruence.le_conGenSet_of_mem ⟨rfl, hy⟩⟩
  -- Step 2: Subregularity forces `ρ = θ`, so compactness yields a finite `P ⊆ R` generating
  -- `(x₀, x₁)` and hence a finite ternary term set `τ` representing the second projections of `P`.
  have hEq : ρ = θ := hsub hF (x 2) ρ θ hclass
  have hρ01 : ρ (x 0) (x 1) := hEq ▸ Congruence.self_principal (x 0) (x 1)
  obtain ⟨P, hPR, hP⟩ := Congruence.mem_conGenSet_iff_exists_finset.mp hρ01
  refine ⟨↑(P.image fun p ↦ freeTermRepFin3 K p.2), Finset.finite_toSet _,
    fun M _ hM a b c ↦ ?_⟩
  -- Step 3: Lift `(a, b, c)` along `F →[L] M` to verify `(∀ t ∈ τ, t(a, b, c) = h(c)) ↔ a = b`.
  have hMK : CategoryTheory.Bundled.of (c := L.Structure) M ∈ K :=
    (V.models_iff_mem_modelsFinEquations M).mp hM
  let φ : F →[L] M := FreeAlgebra.liftOfMem hMK (![a, b, c] ∘ ULift.down)
  have hφ_x (i : Fin 3) : φ (x i) = ![a, b, c] i :=
    FreeAlgebra.liftOfMem_iot hMK (![a, b, c] ∘ ULift.down) ⟨i⟩
  have hφ_h : φ (h.realize ![x 2]) = h.realize ![c] := by
    rw [← HomClass.realize_term φ, show (φ ∘ ![x 2]) = ![c] from funext fun i ↦ by
      fin_cases i; exact hφ_x 2]
  have hφ_term (p : F × F) : φ p.2 = (freeTermRepFin3 K p.2).realize ![a, b, c] :=
    liftOfMem_freeTermRepFin3 hMK ![a, b, c] p.2
  refine ⟨fun hτ ↦ ?_, ?_⟩
  · have hle_ker : Congruence.conGenSet (↑P) ≤ Congruence.ker φ :=
      Congruence.conGenSet_le_iff.mpr fun p hp ↦ by
        rw [Congruence.ker_rel, (hPR hp).1, hφ_h, hφ_term p]
        exact (hτ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))).symm
    have h01 := hle_ker hP
    rw [Congruence.ker_rel, hφ_x 0, hφ_x 1] at h01
    exact h01
  · rintro rfl t ht
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    have hθ_le_ker : θ ≤ Congruence.ker φ := Congruence.principal_le_iff.mpr <| by
      rw [Congruence.ker_rel, hφ_x 0, hφ_x 1]; rfl
    have hpker := hθ_le_ker (hPR hpP).2
    rw [Congruence.ker_rel, hφ_h, hφ_term p] at hpker
    exact hpker.symm

/-- **Chajda's Characterization of Difference Systems**: in universe `max u w`, a variety `V`
admits a finite `h`-difference system if and only if `V` is subregular with respect to `h`. -/
theorem Variety.exists_isDifferenceSystem_iff_isSubregularFor {V : L.Variety}
    {h : L.Term (Fin 1)} :
    (∃ τ : Set (L.Term (Fin 3)), V.IsDifferenceSystem.{u, v, max u w} h τ) ↔
      V.IsSubregularFor.{u, v, max u w} h :=
  ⟨fun ⟨_, hτ⟩ ↦ Variety.isSubregularFor_of_isDifferenceSystem hτ,
    fun hsub ↦ Variety.exists_isDifferenceSystem_of_isSubregularFor.{u, v, max u w} hsub⟩

/-! ### Chajda's Deductive-System-to-Congruence Converse Theorem and Order Isomorphism -/

section Converse

variable {S : Type w} [L.Structure S] {h : L.Term (Fin 1)} {z : S}
  {τ : Set (L.Term (Fin 3))} {Δ : Set S}

/-- Under the diagonal law `∀ t ∈ τ, ∀ a, t.realize ![a, a, z] = h.realize ![z]`, any ternary
`(h, z)`-`τ`-deductive system `Δ` induces a reflexive relation `deductiveRel τ Δ z`. -/
theorem IsTernaryDeductiveSystem.deductiveRel_refl (hΔ : IsTernaryDeductiveSystem h z τ Δ)
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z]) (a : S) :
    deductiveRel τ Δ z a a := fun t ht ↦ (hdiag t ht a).symm ▸ hΔ.base_mem

/-- **Symmetry in Chajda's Converse Theorem**: under the diagonal law, if `Δ` is a compatible
ternary `(h, z)`-`τ`-deductive system, then `deductiveRel τ Δ z` is symmetric. -/
theorem IsTernaryDeductiveSystem.deductiveRel_symm (hΔ : IsTernaryDeductiveSystem h z τ Δ)
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hc : IsCompatibleDeductiveSystem τ Δ z) {a b : S} (hab : deductiveRel τ Δ z a b) :
    deductiveRel τ Δ z b a := fun s hs ↦ by
  have hrel : deductiveRel τ Δ z (s.realize ![a, a, z]) (s.realize ![b, a, z]) :=
    hc.realize_term s fun i ↦ by
      fin_cases i <;> [exact hab; exact hΔ.deductiveRel_refl hdiag a;
        exact hΔ.deductiveRel_refl hdiag z]
  rw [hdiag s hs a] at hrel; exact hΔ.mem_of_deductiveRel_base hrel

/-- **Transitivity in Chajda's Converse Theorem**: under the diagonal law, if `Δ` is a compatible
ternary `(h, z)`-`τ`-deductive system, then `deductiveRel τ Δ z` is transitive. -/
theorem IsTernaryDeductiveSystem.deductiveRel_trans (hΔ : IsTernaryDeductiveSystem h z τ Δ)
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hc : IsCompatibleDeductiveSystem τ Δ z) {a b c : S}
    (hab : deductiveRel τ Δ z a b) (hbc : deductiveRel τ Δ z b c) :
    deductiveRel τ Δ z a c := fun s hs ↦ by
  have hba := hΔ.deductiveRel_symm hdiag hc hab
  have hrel : deductiveRel τ Δ z (s.realize ![b, b, z]) (s.realize ![a, c, z]) :=
    hc.realize_term s fun i ↦ by
      fin_cases i <;> [exact hba; exact hbc; exact hΔ.deductiveRel_refl hdiag z]
  rw [hdiag s hs b] at hrel; exact hΔ.mem_of_deductiveRel_base hrel

/-- Equivalence-relation bundle for `deductiveRel τ Δ z` under Chajda's converse hypotheses. -/
theorem IsTernaryDeductiveSystem.equivalence_deductiveRel (hΔ : IsTernaryDeductiveSystem h z τ Δ)
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hc : IsCompatibleDeductiveSystem τ Δ z) : Equivalence (deductiveRel τ Δ z) :=
  ⟨hΔ.deductiveRel_refl hdiag, hΔ.deductiveRel_symm hdiag hc, hΔ.deductiveRel_trans hdiag hc⟩

/-- **Chajda's Deductive-System-to-Congruence Construction**: the `L`-congruence on `S` induced by
a compatible ternary `(h, z)`-`τ`-deductive system `Δ` satisfying the diagonal law. -/
@[expose]
def congruenceOfDeductiveSystem (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ : IsTernaryDeductiveSystem h z τ Δ) (hc : IsCompatibleDeductiveSystem τ Δ z) :
    L.Congruence S where
  r := deductiveRel τ Δ z
  iseqv := hΔ.equivalence_deductiveRel hdiag hc
  fun_equiv' {_} f {_ _} hxy := hc f _ _ hxy

/-- Definitional equality for `congruenceOfDeductiveSystem`. -/
theorem congruenceOfDeductiveSystem_def
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ : IsTernaryDeductiveSystem h z τ Δ) (hc : IsCompatibleDeductiveSystem τ Δ z) :
    (congruenceOfDeductiveSystem hdiag hΔ hc : S → S → Prop) = deductiveRel τ Δ z := rfl

/-- Relation characterization for `congruenceOfDeductiveSystem`. -/
@[simp, grind =] theorem congruenceOfDeductiveSystem_rel
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ : IsTernaryDeductiveSystem h z τ Δ) (hc : IsCompatibleDeductiveSystem τ Δ z) {a b : S} :
    congruenceOfDeductiveSystem hdiag hΔ hc a b ↔ deductiveRel τ Δ z a b := Iff.rfl

/-- Recovering `Δ` as the `h.realize ![z]`-congruence class of `congruenceOfDeductiveSystem`. -/
theorem congruenceClass_congruenceOfDeductiveSystem
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ : IsTernaryDeductiveSystem h z τ Δ) (hc : IsCompatibleDeductiveSystem τ Δ z) :
    {x : S | congruenceOfDeductiveSystem hdiag hΔ hc (h.realize ![z]) x} = Δ :=
  hΔ.eq_deductiveClass.symm

/-- `baseClass` form of `congruenceClass_congruenceOfDeductiveSystem`. -/
@[simp] theorem baseClass_congruenceOfDeductiveSystem
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ : IsTernaryDeductiveSystem h z τ Δ) (hc : IsCompatibleDeductiveSystem τ Δ z) :
    (congruenceOfDeductiveSystem hdiag hΔ hc).baseClass h z = Δ := hΔ.eq_deductiveClass.symm

/-- Monotonicity of `congruenceOfDeductiveSystem` with respect to subset inclusion `Δ₁ ⊆ Δ₂`. -/
theorem congruenceOfDeductiveSystem_mono {Δ₁ Δ₂ : Set S}
    (hdiag : ∀ t ∈ τ, ∀ a : S, t.realize ![a, a, z] = h.realize ![z])
    (hΔ₁ : IsTernaryDeductiveSystem h z τ Δ₁) (hc₁ : IsCompatibleDeductiveSystem τ Δ₁ z)
    (hΔ₂ : IsTernaryDeductiveSystem h z τ Δ₂) (hc₂ : IsCompatibleDeductiveSystem τ Δ₂ z)
    (hsub : Δ₁ ⊆ Δ₂) :
    congruenceOfDeductiveSystem hdiag hΔ₁ hc₁ ≤ congruenceOfDeductiveSystem hdiag hΔ₂ hc₂ :=
  fun _ _ hab ↦ deductiveRel_mono_set hsub hab

/-- **Chajda's Congruence–Deductive-System Order Isomorphism**: for an `h`-difference system `τ` of
`V`, a `V`-model `S`, and any `z : S`, sending `θ : L.Congruence S` to `{x : S | θ (h(z)) x}` is an
order isomorphism onto compatible ternary `(h, z)`-`τ`-deductive systems on `S`. -/
@[expose]
def congruenceEquivCompatibleDeductiveSystem {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S) :
    L.Congruence S ≃o
      {Δ : Set S // IsTernaryDeductiveSystem h z τ Δ ∧ IsCompatibleDeductiveSystem τ Δ z} where
  toFun θ := ⟨θ.baseClass h z, isTernaryDeductiveSystem_congruenceClass hτ hS θ z,
    isCompatibleDeductiveSystem_congruenceClass hτ hS θ z⟩
  invFun Δ := congruenceOfDeductiveSystem (fun _ ht a ↦ hτ.realize_diag hS ht a z) Δ.2.1 Δ.2.2
  left_inv θ := Congruence.ext fun a b ↦ deductiveRel_congruenceClass_iff hτ hS θ z a b
  right_inv Δ := Subtype.ext (baseClass_congruenceOfDeductiveSystem _ Δ.2.1 Δ.2.2)
  map_rel_iff' {θ₁ θ₂} := by
    refine ⟨fun hle a b hab ↦ ?_, fun hle ↦ θ₁.baseClass_mono hle h z⟩
    rw [← deductiveRel_congruenceClass_iff hτ hS θ₁ z a b] at hab
    exact (deductiveRel_congruenceClass_iff hτ hS θ₂ z a b).mp (deductiveRel_mono_set hle hab)

/-- Definitional unfolding of the underlying set of `congruenceEquivCompatibleDeductiveSystem`. -/
theorem congruenceEquivCompatibleDeductiveSystem_def {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S) (θ : L.Congruence S) :
    (congruenceEquivCompatibleDeductiveSystem hτ hS z θ : Set S) = θ.baseClass h z := rfl

/-- Forward coercion evaluation of `congruenceEquivCompatibleDeductiveSystem`. -/
@[simp, grind =] theorem congruenceEquivCompatibleDeductiveSystem_apply_coe {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S) (θ : L.Congruence S) :
    (congruenceEquivCompatibleDeductiveSystem hτ hS z θ : Set S) =
      {x : S | θ (h.realize ![z]) x} := rfl

/-- Inverse evaluation of `congruenceEquivCompatibleDeductiveSystem`. -/
@[simp, grind =] theorem congruenceEquivCompatibleDeductiveSystem_symm_apply {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S)
    (Δ : {Δ : Set S // IsTernaryDeductiveSystem h z τ Δ ∧ IsCompatibleDeductiveSystem τ Δ z}) :
    (congruenceEquivCompatibleDeductiveSystem hτ hS z).symm Δ =
      congruenceOfDeductiveSystem (fun _ ht a ↦ hτ.realize_diag hS ht a z) Δ.2.1 Δ.2.2 := rfl

/-- Image of `⊥ : L.Congruence S` under `congruenceEquivCompatibleDeductiveSystem`. -/
theorem congruenceEquivCompatibleDeductiveSystem_bot {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S) :
    (congruenceEquivCompatibleDeductiveSystem hτ hS z ⊥ : Set S) = {h.realize ![z]} :=
  Congruence.baseClass_bot h z

/-- Image of `⊤ : L.Congruence S` under `congruenceEquivCompatibleDeductiveSystem`. -/
theorem congruenceEquivCompatibleDeductiveSystem_top {V : L.Variety}
    (hτ : V.IsDifferenceSystem.{u, v, w} h τ) (hS : V.Models S) (z : S) :
    (congruenceEquivCompatibleDeductiveSystem hτ hS z ⊤ : Set S) = Set.univ :=
  Congruence.baseClass_top h z

end Converse

end DifferenceAndCorrespondence

/-! ### Concrete Difference Systems in Rings and Boolean Rings & Sharpness Counterexamples -/

section RingAndBooleanRingWitnesses

attribute [local instance] instRingStructInt instRingStructZMod2

private theorem exists_ring_of_models_ringVariety {M : Type w} [str : Language.ring.Structure M]
    (hM : ringVariety.Models M) :
    ∃ inst : Ring M,
      (@FirstOrder.Ring.compatibleRingOfRing M
        inst.toAdd inst.toMul inst.toNeg inst.toOne inst.toZero).toStructure = str :=
  (mem_ringClass_iff (A := CategoryTheory.Bundled.mk M str)).mp <| by
    rw [ringClass_def]
    have hmem := (ringVariety.models_iff_mem_modelsFinEquations M).mp hM
    rwa [ringVariety_def] at hmem

/-- Unary identity term `x₀ : Language.ring.Term (Fin 1)`. -/
@[expose]
def ringIdTerm : Language.ring.Term (Fin 1) := Term.var 0

/-- Definitional equality for `ringIdTerm`. -/
theorem ringIdTerm_def : ringIdTerm = Term.var 0 := rfl

/-- Evaluating `ringIdTerm` at `![z]` returns `z`. -/
@[simp, grind =] theorem realize_ringIdTerm {M : Type w} [Language.ring.Structure M] (z : M) :
    ringIdTerm.realize ![z] = z := rfl

/-- Ternary shifted-difference term `(x₀ + -x₁) + x₂ : Language.ring.Term (Fin 3)`. -/
@[expose]
def ringDiffTerm : Language.ring.Term (Fin 3) := (Term.var 0 + -Term.var 1) + Term.var 2

/-- Definitional equality for `ringDiffTerm`. -/
theorem ringDiffTerm_def : ringDiffTerm = (Term.var 0 + -Term.var 1) + Term.var 2 := rfl

/-- Evaluating `ringDiffTerm` in any `CompatibleRing` gives `(a + -b) + c`. -/
@[simp, grind =] theorem realize_ringDiffTerm (R : Type w) [Add R] [Mul R] [Neg R] [One R]
    [Zero R] [FirstOrder.Ring.CompatibleRing R] (a b c : R) :
    ringDiffTerm.realize ![a, b, c] = (a + -b) + c := by
  simp [ringDiffTerm_def]

private theorem compatibleRing_ringDiffTerm_eq_iff (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] (a b c : R) :
    ringDiffTerm.realize ![a, b, c] = ringIdTerm.realize ![c] ↔ a = b := by
  simp only [realize_ringDiffTerm, realize_ringIdTerm]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp only [add_neg_cancel, zero_add]⟩
  have h0 : a + -b = 0 := add_right_cancel (h.trans (zero_add c).symm)
  exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

/-- `{ringDiffTerm}` is a `ringIdTerm`-difference system for `ringVariety` in every universe `w`. -/
theorem ringVariety_isDifferenceSystem :
    ringVariety.IsDifferenceSystem.{0, 0, w} ringIdTerm {ringDiffTerm} := by
  refine ⟨Set.finite_singleton _, fun M str hM a b c ↦ ?_⟩
  obtain ⟨inst, hstr⟩ := exists_ring_of_models_ringVariety hM; subst hstr
  let _ : Ring M := inst; let _ := FirstOrder.Ring.compatibleRingOfRing M
  simpa only [Set.mem_singleton_iff, forall_eq] using
    compatibleRing_ringDiffTerm_eq_iff M a b c

/-- `ringVariety` is subregular with respect to `ringIdTerm` in every carrier universe `w`. -/
theorem ringVariety_isSubregularFor : ringVariety.IsSubregularFor.{0, 0, w} ringIdTerm :=
  ringVariety.isSubregularFor_of_isDifferenceSystem ringVariety_isDifferenceSystem

/-- On any compatible ring `R`, a subset `Δ ⊆ R` is a ternary
`(ringIdTerm, 0)`-`{ringDiffTerm}`-deductive system iff `Δ` is an additive subgroup. -/
theorem isTernaryDeductiveSystem_ringDiffTerm_zero_iff (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] {Δ : Set R} :
    IsTernaryDeductiveSystem ringIdTerm (0 : R) {ringDiffTerm} Δ ↔
      (0 : R) ∈ Δ ∧ (∀ x ∈ Δ, -x ∈ Δ) ∧ (∀ x ∈ Δ, ∀ y ∈ Δ, x + y ∈ Δ) := by
  rw [isTernaryDeductiveSystem_singleton_iff]
  simp only [realize_ringIdTerm, realize_ringDiffTerm, add_zero, zero_add]
  refine ⟨fun ⟨h0, hdet, hneg⟩ ↦ ⟨h0, hneg, fun x hx y hy ↦ ?_⟩,
    fun ⟨h0, hneg, hadd⟩ ↦ ⟨h0, fun a b ha hab ↦ ?_, hneg⟩⟩
  · refine hdet x (x + y) hx ?_
    have heq : x + -(x + y) = -y := by rw [neg_add_rev, add_comm (-y) (-x), add_neg_cancel_left]
    rw [heq]; exact hneg y hy
  · have hnb : -a + b ∈ Δ := by
      have heq : -(a + -b) = -a + b := by rw [neg_add_rev, neg_neg, add_comm]
      rw [← heq]; exact hneg _ hab
    simpa [add_assoc] using hadd a ha (-a + b) hnb

/-- Diagonal subset `{(0, 0), (1, 1)}` of `ZMod 2 × ZMod 2`. -/
@[expose]
def diagZMod2Prod : Set (ZMod 2 × ZMod 2) := {(0, 0), (1, 1)}

/-- Definitional equality for `diagZMod2Prod`. -/
theorem diagZMod2Prod_def : diagZMod2Prod = {(0, 0), (1, 1)} := rfl

private theorem mem_diagZMod2Prod_iff {x : ZMod 2 × ZMod 2} : x ∈ diagZMod2Prod ↔ x.1 = x.2 := by
  rcases x with ⟨a, b⟩
  rw [diagZMod2Prod_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases a <;> fin_cases b <;> decide

@[instance_reducible]
private def instCompatibleRingZMod2Prod : FirstOrder.Ring.CompatibleRing (ZMod 2 × ZMod 2) where
  toStructure := inferInstance
  funMap_add _ := rfl; funMap_mul _ := rfl; funMap_neg _ := rfl
  funMap_zero _ := rfl; funMap_one _ := rfl

/-- `diagZMod2Prod` is a ternary `(ringIdTerm, (0, 0))`-`{ringDiffTerm}`-deductive system on
`ZMod 2 × ZMod 2` (an additive subgroup). -/
theorem isTernaryDeductiveSystem_diagZMod2Prod :
    IsTernaryDeductiveSystem (L := Language.ring) ringIdTerm ((0, 0) : ZMod 2 × ZMod 2)
      {ringDiffTerm} diagZMod2Prod := by
  let _ := instCompatibleRingZMod2Prod
  change IsTernaryDeductiveSystem ringIdTerm (0 : ZMod 2 × ZMod 2) {ringDiffTerm} diagZMod2Prod
  rw [isTernaryDeductiveSystem_ringDiffTerm_zero_iff _]
  exact ⟨mem_diagZMod2Prod_iff.mpr rfl,
    fun x hx ↦ mem_diagZMod2Prod_iff.mpr (congrArg Neg.neg (mem_diagZMod2Prod_iff.mp hx)),
    fun x hx y hy ↦ mem_diagZMod2Prod_iff.mpr
      (congrArg₂ (· + ·) (mem_diagZMod2Prod_iff.mp hx) (mem_diagZMod2Prod_iff.mp hy))⟩

/-- Separation of compatibility from the deductive-system axioms: `diagZMod2Prod` on
`ZMod 2 × ZMod 2` is NOT compatible with `Language.ring` multiplication (not a ring ideal). -/
theorem not_isCompatibleDeductiveSystem_diagZMod2Prod :
    ¬ IsCompatibleDeductiveSystem (L := Language.ring) {ringDiffTerm} diagZMod2Prod
        ((0, 0) : ZMod 2 × ZMod 2) := by
  let _ := instCompatibleRingZMod2Prod; intro hc
  have hrel : deductiveRel {ringDiffTerm} diagZMod2Prod ((0, 0) : ZMod 2 × ZMod 2)
      (Structure.funMap (L := Language.ring) FirstOrder.Ring.mulFunc ![(1, 1), (1, 0)])
      (Structure.funMap (L := Language.ring) FirstOrder.Ring.mulFunc ![(0, 0), (1, 0)]) :=
    hc FirstOrder.Ring.mulFunc ![(1, 1), (1, 0)] ![(0, 0), (1, 0)] fun i ↦ by
      fin_cases i <;>
        simp only [deductiveRel_iff, Set.mem_singleton_iff, forall_eq, realize_ringDiffTerm] <;>
        exact mem_diagZMod2Prod_iff.mpr rfl
  have hmem := hrel ringDiffTerm (Set.mem_singleton _)
  rw [FirstOrder.Ring.CompatibleRing.funMap_mul, FirstOrder.Ring.CompatibleRing.funMap_mul,
    realize_ringDiffTerm _, mem_diagZMod2Prod_iff] at hmem
  exact (by decide : (1 : ZMod 2) ≠ 0) hmem

/-- Boolean-ring idempotence equation `x₀ * x₀ ≈ x₀` over `Language.ring`. -/
@[expose]
def boolRingIdempotentEq : Language.ring.FinEquation := ⟨1, Term.var 0 * Term.var 0, Term.var 0⟩

/-- Definitional equality for `boolRingIdempotentEq`. -/
theorem boolRingIdempotentEq_def :
    boolRingIdempotentEq = ⟨1, Term.var 0 * Term.var 0, Term.var 0⟩ := rfl

/-- The equational variety of Boolean rings over `Language.ring`, extending `ringVariety` by
`x₀ * x₀ ≈ x₀`. -/
@[expose]
def boolRingVariety : Language.ring.Variety :=
  ⟨insert boolRingIdempotentEq ringVariety.equations⟩

/-- Definitional equality for `boolRingVariety`. -/
theorem boolRingVariety_def :
    boolRingVariety = ⟨insert boolRingIdempotentEq ringVariety.equations⟩ := rfl

/-- Every model of `boolRingVariety` models `ringVariety`. -/
theorem boolRingVariety_models_ringVariety {M : Type w} [Language.ring.Structure M]
    (hM : boolRingVariety.Models M) : ringVariety.Models M :=
  fun e he ↦ hM e (by rw [boolRingVariety_def]; exact Set.mem_insert_of_mem _ he)

/-- In any compatible ring modeling `boolRingVariety`, every element satisfies `x * x = x`. -/
theorem mul_self_of_models_boolRingVariety (M : Type w) [Ring M]
    [FirstOrder.Ring.CompatibleRing M] (hM : boolRingVariety.Models M) (x : M) : x * x = x := by
  have hsat := hM boolRingIdempotentEq (by rw [boolRingVariety_def]; exact Set.mem_insert _ _)
  simpa [boolRingIdempotentEq_def] using satisfiesEquation_iff.mp hsat ![x]

/-- Characteristic-two identity `x + x = 0` in every compatible ring modeling `boolRingVariety`. -/
theorem add_self_eq_zero_of_models_boolRingVariety (M : Type w) [Ring M]
    [FirstOrder.Ring.CompatibleRing M] (hM : boolRingVariety.Models M) (x : M) : x + x = 0 := by
  have hid := mul_self_of_models_boolRingVariety M hM
  have hsq : (x + x) * (x + x) = x + x := hid (x + x)
  rw [left_distrib, right_distrib, hid x] at hsq
  exact add_left_cancel (hsq.trans (add_zero (x + x)).symm)

/-- Term-level characteristic-two identity `(x₀ + x₀) = 0` in every model of `boolRingVariety`. -/
theorem boolRingVariety_add_self_eq_zero {M : Type w} [str : Language.ring.Structure M]
    (hM : boolRingVariety.Models M) (x : M) :
    (Term.var 0 + Term.var 0 : Language.ring.Term (Fin 1)).realize ![x] =
      (0 : Language.ring.Term (Fin 1)).realize ![x] := by
  obtain ⟨inst, hstr⟩ := exists_ring_of_models_ringVariety (boolRingVariety_models_ringVariety hM)
  subst hstr
  let _ : Ring M := inst; let _ := FirstOrder.Ring.compatibleRingOfRing M
  simpa using add_self_eq_zero_of_models_boolRingVariety M hM x

/-- Ternary symmetric-difference term `(x₀ + x₁) + x₂ : Language.ring.Term (Fin 3)` for Boolean
rings. -/
@[expose]
def boolRingDiffTerm : Language.ring.Term (Fin 3) := (Term.var 0 + Term.var 1) + Term.var 2

/-- Definitional equality for `boolRingDiffTerm`. -/
theorem boolRingDiffTerm_def : boolRingDiffTerm = (Term.var 0 + Term.var 1) + Term.var 2 := rfl

/-- Evaluating `boolRingDiffTerm` in any `CompatibleRing` gives `(a + b) + c`. -/
@[simp, grind =] theorem realize_boolRingDiffTerm (R : Type w) [Add R] [Mul R] [Neg R] [One R]
    [Zero R] [FirstOrder.Ring.CompatibleRing R] (a b c : R) :
    boolRingDiffTerm.realize ![a, b, c] = (a + b) + c := by
  simp [boolRingDiffTerm_def]

private theorem compatibleRing_boolRingDiffTerm_eq_iff (R : Type w) [Ring R]
    [FirstOrder.Ring.CompatibleRing R] (hchar : ∀ x : R, x + x = 0) (a b c : R) :
    boolRingDiffTerm.realize ![a, b, c] = ringIdTerm.realize ![c] ↔ a = b := by
  simp only [realize_boolRingDiffTerm, realize_ringIdTerm]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [hchar a, zero_add]⟩
  have hab : a + b = 0 := add_right_cancel (h.trans (zero_add c).symm)
  calc
    a = a + 0 := (add_zero a).symm
    _ = a + (a + b) := by rw [hab]
    _ = (a + a) + b := (add_assoc a a b).symm
    _ = 0 + b := by rw [hchar a]
    _ = b := zero_add b

/-- `{boolRingDiffTerm}` (`x₀ + x₁ + x₂`) is a `ringIdTerm`-difference system for
`boolRingVariety` in every carrier universe `w`. -/
theorem boolRingVariety_isDifferenceSystem :
    boolRingVariety.IsDifferenceSystem.{0, 0, w} ringIdTerm {boolRingDiffTerm} := by
  refine ⟨Set.finite_singleton _, fun M str hM a b c ↦ ?_⟩
  obtain ⟨inst, hstr⟩ := exists_ring_of_models_ringVariety (boolRingVariety_models_ringVariety hM)
  subst hstr
  let _ : Ring M := inst; let _ := FirstOrder.Ring.compatibleRingOfRing M
  simpa only [Set.mem_singleton_iff, forall_eq] using
    compatibleRing_boolRingDiffTerm_eq_iff M (add_self_eq_zero_of_models_boolRingVariety M hM) a b c

/-- `boolRingVariety` is subregular with respect to `ringIdTerm` in every carrier universe `w`. -/
theorem boolRingVariety_isSubregularFor : boolRingVariety.IsSubregularFor.{0, 0, w} ringIdTerm :=
  boolRingVariety.isSubregularFor_of_isDifferenceSystem boolRingVariety_isDifferenceSystem

private theorem ring_models_boolRingVariety_of_mul_self {R : Type w} [Ring R]
    (hid : ∀ x : R, x * x = x) :
    @Variety.Models Language.ring boolRingVariety R (ringStructureOfRing R) := by
  let _ : Language.ring.Structure R := ringStructureOfRing R
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  rw [Variety.models_iff, boolRingVariety_def]
  rintro e (rfl | he)
  · rw [boolRingIdempotentEq_def, satisfiesEquation_iff]; intro v
    change (Term.var 0 * Term.var 0 : Language.ring.Term (Fin 1)).realize v =
      (Term.var 0 : Language.ring.Term (Fin 1)).realize v
    simp only [FirstOrder.Ring.realize_mul, Term.realize_var]; exact hid (v 0)
  · have hring : ringVariety.Models R :=
      (ringVariety.models_iff_mem_modelsFinEquations R).mpr
        (by rw [ringVariety_def, ← ringClass_def]; exact mem_ringClass_iff.mpr ⟨inferInstance, rfl⟩)
    exact hring e he

/-- `ZMod 2` models `boolRingVariety`. -/
theorem zmod2_models_boolRingVariety : boolRingVariety.Models (ZMod 2) :=
  ring_models_boolRingVariety_of_mul_self (by decide)

/-- Universe-lifted `ULift.{w} (ZMod 2)` models `boolRingVariety`. -/
theorem uliftZMod2_models_boolRingVariety :
    @Variety.Models Language.ring boolRingVariety (ULift.{w} (ZMod 2))
      (ringStructureOfRing (ULift.{w} (ZMod 2))) :=
  ring_models_boolRingVariety_of_mul_self fun x ↦
    ULift.ext ((by decide : ∀ a : ZMod 2, a * a = a) x.down)

/-- Chajda's congruence–deductive-system order isomorphism instantiated on `ZMod 2` via the
Boolean-ring symmetric-difference term `x₀ + x₁ + x₂`. -/
@[expose]
def zmod2BoolCongruenceEquivDeductiveSystem (z : ZMod 2) :
    Language.ring.Congruence (ZMod 2) ≃o
      {Δ : Set (ZMod 2) //
        IsTernaryDeductiveSystem ringIdTerm z {boolRingDiffTerm} Δ ∧
          IsCompatibleDeductiveSystem {boolRingDiffTerm} Δ z} :=
  congruenceEquivCompatibleDeductiveSystem boolRingVariety_isDifferenceSystem.{0}
    zmod2_models_boolRingVariety z

/-- Definitional unfolding of `zmod2BoolCongruenceEquivDeductiveSystem`. -/
theorem zmod2BoolCongruenceEquivDeductiveSystem_def (z : ZMod 2) :
    zmod2BoolCongruenceEquivDeductiveSystem z =
      congruenceEquivCompatibleDeductiveSystem boolRingVariety_isDifferenceSystem.{0}
        zmod2_models_boolRingVariety z := rfl

/-! ### Multi-Term Quantifier-Scope Sharpness Witness on `ZMod 2` -/

/-- Two-term difference system `{Term.var 2, ringDiffTerm}` over `Language.ring`, pairing the
projection onto the base parameter `x₂` with `(x₀ - x₁) + x₂`. -/
@[expose]
def sharpnessTermSet : Set (Language.ring.Term (Fin 3)) := {Term.var 2, ringDiffTerm}

/-- Definitional equality for `sharpnessTermSet`. -/
theorem sharpnessTermSet_def : sharpnessTermSet = {Term.var 2, ringDiffTerm} := rfl

/-- `sharpnessTermSet` is a genuine `ringIdTerm`-difference system for `ringVariety` in every
carrier universe `w`. -/
theorem ringVariety_isDifferenceSystem_sharpnessTermSet :
    ringVariety.IsDifferenceSystem.{0, 0, w} ringIdTerm sharpnessTermSet := by
  refine ⟨(Set.finite_singleton _).insert _, fun M str hM a b c ↦ ?_⟩
  rw [sharpnessTermSet_def, Set.forall_mem_insert, Set.forall_mem_singleton, Term.realize_var]
  refine ⟨fun ⟨_, hdiff⟩ ↦ ?_, fun hab ↦ ⟨rfl, ?_⟩⟩
  · exact ringVariety_isDifferenceSystem.eq_of_forall_realize_eq hM c fun _ hs ↦
      (Set.mem_singleton_iff.mp hs) ▸ hdiff
  · subst hab; exact ringVariety_isDifferenceSystem.realize_diag hM (Set.mem_singleton _) a c

/-- On `ZMod 2` with `K = {0}` and `e = 0`, `deductiveRel sharpnessTermSet {0} 0` is equality. -/
@[grind =] theorem deductiveRel_sharpnessTermSet_zmod2_iff (a b : ZMod 2) :
    deductiveRel sharpnessTermSet ({(0 : ZMod 2)} : Set (ZMod 2)) (0 : ZMod 2) a b ↔ a = b := by
  let _ : FirstOrder.Ring.CompatibleRing (ZMod 2) := FirstOrder.Ring.compatibleRingOfRing (ZMod 2)
  rw [deductiveRel_iff, sharpnessTermSet_def, Set.forall_mem_insert, Set.forall_mem_singleton,
    Term.realize_var, realize_ringDiffTerm]
  change (0 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) ∧
      (a + -b) + 0 ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) ↔ a = b
  simp only [Set.mem_singleton_iff, true_and, add_zero]
  exact ⟨fun h ↦ eq_of_sub_eq_zero (by rwa [sub_eq_add_neg]),
    fun h ↦ by subst h; exact add_neg_cancel a⟩

/-- On `ZMod 2`, `{0}` equals `deductiveClass sharpnessTermSet {0} 0 (ringIdTerm.realize ![0])`. -/
theorem deductiveClass_sharpnessTermSet_zmod2 :
    ({(0 : ZMod 2)} : Set (ZMod 2)) =
      deductiveClass sharpnessTermSet ({(0 : ZMod 2)} : Set (ZMod 2)) (0 : ZMod 2)
        (ringIdTerm.realize ![(0 : ZMod 2)]) := by
  ext b
  rw [Set.mem_singleton_iff, mem_deductiveClass_iff, realize_ringIdTerm,
    deductiveRel_sharpnessTermSet_zmod2_iff, eq_comm]

/-- By `isTernaryDeductiveSystem_of_refl_trans`, `{0}` is a ternary
`(ringIdTerm, 0)`-`sharpnessTermSet`-deductive system on `ZMod 2`. -/
theorem isTernaryDeductiveSystem_sharpnessTermSet_zmod2 :
    IsTernaryDeductiveSystem ringIdTerm (0 : ZMod 2) sharpnessTermSet
      ({(0 : ZMod 2)} : Set (ZMod 2)) :=
  isTernaryDeductiveSystem_of_refl_trans
    (fun x ↦ (deductiveRel_sharpnessTermSet_zmod2_iff x x).mpr rfl)
    (fun a b c hab hbc ↦ (deductiveRel_sharpnessTermSet_zmod2_iff a c).mpr
      (((deductiveRel_sharpnessTermSet_zmod2_iff a b).mp hab).trans
        ((deductiveRel_sharpnessTermSet_zmod2_iff b c).mp hbc)))
    deductiveClass_sharpnessTermSet_zmod2

/-- **Multi-term quantifier-scope sharpness witness**: although `{0}` is a compatible ternary
`(ringIdTerm, 0)`-`sharpnessTermSet`-deductive system on `ZMod 2` and `sharpnessTermSet` is a
`ringIdTerm`-difference system, swapping `∀ t ∈ τ` outside detachment fails (`t = Term.var 2`,
`a = 0`, `b = 1`). -/
theorem not_forall_term_detachment_sharpnessTermSet_zmod2 :
    ¬ (∀ t ∈ sharpnessTermSet, ∀ a b : ZMod 2,
      a ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) →
      t.realize ![a, b, (0 : ZMod 2)] ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) →
      b ∈ ({(0 : ZMod 2)} : Set (ZMod 2))) := by
  intro h
  have hmem : (Term.var 2 : Language.ring.Term (Fin 3)) ∈ sharpnessTermSet := by
    rw [sharpnessTermSet_def]; exact Set.mem_insert _ _
  have h1 : (1 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) :=
    h (Term.var 2) hmem 0 1 (Set.mem_singleton 0) (Set.mem_singleton 0)
  exact (by decide : (1 : ZMod 2) ≠ 0) (Set.mem_singleton_iff.mp h1)

end RingAndBooleanRingWitnesses

end FirstOrder.Language

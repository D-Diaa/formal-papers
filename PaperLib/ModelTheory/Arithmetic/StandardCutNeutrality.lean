/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.AbstractLogic.Regular.Defs
public import PaperLib.ModelTheory.Arithmetic.NonstandardModel
public import PaperLib.ModelTheory.BackAndForth.QuantifierRank
public import PaperLib.ModelTheory.Stability.DefinableClosure

import PaperLib.ModelTheory.Arithmetic.PartialTruth
import PaperLib.ModelTheory.Arithmetic.SyntaxDecoding
import PaperLib.ModelTheory.Decidability.EffectiveSyntax

/-!
# The Standard Cut and Kanovei's Neutrality Theorem in Models of Peano Arithmetic

This module formalizes the canonical standard cut (`FirstOrder.Arithmetic.standardCut`) of a model
of $\mathsf{PA}^-$, unconditional standard-model neutrality, bounded-cut sharpness, and Kanovei's
standard-cut neutrality theorem in arbitrary models `M ⊨ peanoTheory`, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Standard cut (`FirstOrder.Arithmetic.standardCut`)**: the range of the canonical
  initial-segment embedding `standardEmbedding M : ℕ ↪[Language.arithmetic] M` in any model
  `M ⊨ paMinusTheory`, together with membership, surjectivity, standard-model
  (`standardCut ℕ = Set.univ`), and downward-closure (`isLowerSet_standardCut`) lemmas.
- **Unconditional standard-model base case (`standardCut_dcl_eq_of_surjective_standardEmbedding`,
  `nat_standardCut_dcl_eq`)**: whenever `standardEmbedding M` is surjective (in particular for
  `M = ℕ`), replacing atomic occurrences of the adjoined unary predicate by `⊤` eliminates the
  predicate syntactically and yields $\mathrm{dcl}^{(M, \omega)}(A) = \mathrm{dcl}^M(A)$.
- **Bounded-cut sharpness counterexample (`exists_bounded_cut_dcl_ne_peanoTheory`)**: neutrality
  fails if the standard cut is replaced by an arbitrary nonempty proper downward-closed initial
  segment $I \subset M$: in a model `M ⊨ peanoTheory` of cardinality $\aleph_1$,
  $\mathrm{dcl}^M(\emptyset)$ is countable, so choosing $c \notin \mathrm{dcl}^M(\emptyset)$ and
  $I = \{x \in M \mid x \le c\}$ produces a nonempty proper downward-closed cut whose maximum $c$
  lies in $\mathrm{dcl}^{(M, I)}(\emptyset) \setminus \mathrm{dcl}^M(\emptyset)$.
- **Bounded-rank invariance and Kanovei's neutrality theorem
  (`lpaxRealize_iff_of_boundedRankEquiv`, `standardCut_dcl_eq`)**: in every model `M ⊨ peanoTheory`
  across any universe, tuples agreeing on `Language.arithmetic`-formulas of quantifier rank `≤ r`
  agree on `(Language.withUnaryPred Language.arithmetic)`-formulas of quantifier rank `≤ r` in
  `(M, standardCut M)` (via overspill over `satDepth`), and by underspill every singleton
  `A`-definable in `(M, standardCut M)` is already `A`-definable in `Language.arithmetic`, yielding
  $\mathrm{dcl}^{(M, \omega_M)}(A) = \mathrm{dcl}^M(A)$ for every `A : Set M`.

## Main definitions

* `FirstOrder.Arithmetic.standardCut`: canonical standard cut $\omega_M \subseteq M$ of a model
  `M ⊨ paMinusTheory`.

## Main results

* `FirstOrder.Arithmetic.standardCut_def`, `FirstOrder.Arithmetic.mem_standardCut_iff`,
  `FirstOrder.Arithmetic.standardEmbedding_mem_standardCut`,
  `FirstOrder.Arithmetic.standardCut_eq_univ_iff`, `FirstOrder.Arithmetic.standardCut_nat`,
  `FirstOrder.Arithmetic.isLowerSet_standardCut`: membership, standard-model exhaustion, and
  downward-closure properties of `standardCut`.
* `FirstOrder.Arithmetic.standardCut_dcl_eq_of_surjective_standardEmbedding`,
  `FirstOrder.Arithmetic.nat_standardCut_dcl_eq`: unconditional standard-model definable-closure
  neutrality.
* `FirstOrder.Arithmetic.exists_bounded_cut_dcl_ne_peanoTheory`: sharpness counterexample for
  bounded nonempty proper downward-closed cuts in uncountable models of `peanoTheory`.
* `FirstOrder.Arithmetic.lpaxRealize_iff_of_boundedRankEquiv`,
  `FirstOrder.Arithmetic.standardCut_dcl_eq`: bounded quantifier-rank invariance of
  `(M, standardCut M)` and Kanovei's standard-cut neutrality theorem for definable closure.

## References

* [R. Kaye, *Models of Peano Arithmetic*][kaye1991] (1991), Clarendon Press.
* W. Hodges, *Model Theory* (1993), Cambridge University Press, doi:10.1017/cbo9780511551574, ISBN
  978-0-521-30442-9.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, doi:10.1017/cbo9781139015417.

## Tags

model theory, Peano arithmetic, standard cut, definable closure, quantifier rank, overspill
-/

public section

open FirstOrder FirstOrder.Language

namespace FirstOrder.Arithmetic

universe u v w

/-! ### 1. The Canonical Standard Cut of a Model of $\mathsf{PA}^-$ -/

section StandardCut

/-- The canonical standard cut $\omega \subseteq M$ of a model `M ⊨ paMinusTheory`, defined as the
range of `standardEmbedding M : ℕ ↪[Language.arithmetic] M`. -/
noncomputable def standardCut (M : Type u) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] : Set M :=
  Set.range (standardEmbedding M)

/-- Definitional unfolding of `standardCut M` as `Set.range (standardEmbedding M)`. -/
theorem standardCut_def (M : Type u) [Language.arithmetic.Structure M] [M ⊨ paMinusTheory] :
    standardCut M = Set.range (standardEmbedding M) := by rfl

/-- An element `x : M` belongs to `standardCut M` if and only if `x = standardEmbedding M n` for
some standard natural number `n : ℕ`. -/
@[simp, grind =] theorem mem_standardCut_iff {M : Type u} [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] {x : M} :
    x ∈ standardCut M ↔ ∃ n : ℕ, standardEmbedding M n = x := Iff.rfl

/-- Every standard numeral `standardEmbedding M n` lies in `standardCut M`. -/
theorem standardEmbedding_mem_standardCut (M : Type u) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] (n : ℕ) :
    standardEmbedding M n ∈ standardCut M := ⟨n, rfl⟩

/-- The standard cut `standardCut M` exhausts `M` if and only if `standardEmbedding M` is
surjective. -/
@[simp] theorem standardCut_eq_univ_iff {M : Type u} [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] :
    standardCut M = Set.univ ↔ Function.Surjective (standardEmbedding M) :=
  Set.range_eq_univ

/-- In the standard model `ℕ`, the standard cut is `Set.univ`. -/
@[simp] theorem standardCut_nat : standardCut ℕ = Set.univ :=
  standardCut_eq_univ_iff.mpr fun n ↦ ⟨n, standardEmbedding_apply n⟩

/-- In any compatible linearly ordered model `M ⊨ paMinusTheory`, `standardCut M` is a
downward-closed initial segment (`IsLowerSet`). -/
theorem isLowerSet_standardCut (M : Type u) [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ paMinusTheory] :
    IsLowerSet (standardCut M) := by
  intro a b hba ⟨n, hn⟩
  subst hn
  exact (Embedding.isEndExtension_iff.mp (isEndExtension_standardEmbedding M)) hba

end StandardCut

/-! ### 2. Unconditional Standard-Model Base Case under Standard Lean Axioms -/

section StandardModelBaseCase

private def stripUnaryPredTerm {L : Language.{u, v}} {α : Type*} :
    (Language.withUnaryPred L).Term α → L.Term α
  | .var x => .var x
  | .func (Sum.inl f) ts => .func f fun i ↦ stripUnaryPredTerm (ts i)
  | .func (Sum.inr f) _ => f.elim

private lemma realize_stripUnaryPredTerm {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {α : Type*} (v : α → M) (t : (Language.withUnaryPred L).Term α) :
    (stripUnaryPredTerm t).realize v =
      @Term.realize (Language.withUnaryPred L) M (Language.withUnaryPredStructure M S) α v t := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    cases f with
    | inl f =>
      change Structure.funMap f (fun i ↦ (stripUnaryPredTerm (ts i)).realize v) =
        @Structure.funMap (Language.withUnaryPred L) M (Language.withUnaryPredStructure M S) _
          (Sum.inl f)
          (fun i ↦ @Term.realize (Language.withUnaryPred L) M
            (Language.withUnaryPredStructure M S) α v (ts i))
      rw [Language.withUnaryPredStructure_funMap_inl]
      exact congrArg (Structure.funMap f) (funext ih)
    | inr f => exact f.elim

private def replaceUnaryPredTop {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ}, (Language.withUnaryPred L).BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (stripUnaryPredTerm t₁) (stripUnaryPredTerm t₂)
  | _, .rel (Sum.inl R) ts => .rel R fun i ↦ stripUnaryPredTerm (ts i)
  | _, .rel (Sum.inr _) _ => ⊤
  | _, .imp φ₁ φ₂ => .imp (replaceUnaryPredTop φ₁) (replaceUnaryPredTop φ₂)
  | _, .all φ => .all (replaceUnaryPredTop φ)

private lemma realize_replaceUnaryPredTop_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {α : Type*} {k : ℕ}
    (φ : (Language.withUnaryPred L).BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (replaceUnaryPredTop φ).Realize v xs ↔
      @BoundedFormula.Realize (Language.withUnaryPred L) M
        (Language.withUnaryPredStructure M (Set.univ : Set M)) α k φ v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (stripUnaryPredTerm t₁).realize (Sum.elim v xs) =
        (stripUnaryPredTerm t₂).realize (Sum.elim v xs) ↔ _
    rw [realize_stripUnaryPredTerm (Set.univ : Set M),
      realize_stripUnaryPredTerm (Set.univ : Set M)]
    rfl
  | @rel n l R ts =>
    cases R with
    | inl R =>
      change Structure.RelMap R (fun i ↦ (stripUnaryPredTerm (ts i)).realize (Sum.elim v xs)) ↔
        @Structure.RelMap (Language.withUnaryPred L) M
          (Language.withUnaryPredStructure M (Set.univ : Set M)) l (Sum.inl R)
          (fun i ↦ @Term.realize (Language.withUnaryPred L) M
            (Language.withUnaryPredStructure M (Set.univ : Set M)) (α ⊕ Fin n) (Sum.elim v xs)
            (ts i))
      rw [Language.withUnaryPredStructure_relMap_inl]
      exact Eq.to_iff (congrArg (Structure.RelMap R)
        (funext fun i ↦ realize_stripUnaryPredTerm (Set.univ : Set M) (Sum.elim v xs) (ts i)))
    | inr r =>
      match l, r with
      | 0, r => exact r.elim
      | 1, PUnit.unit =>
        change (⊤ : L.BoundedFormula α n).Realize v xs ↔
          @Structure.RelMap (Language.withUnaryPred L) M
            (Language.withUnaryPredStructure M (Set.univ : Set M)) 1
            (Language.withUnaryPredSymbol L) _
        rw [Language.withUnaryPredStructure_relMap_inr]
        simp only [BoundedFormula.realize_top, Set.mem_univ]
      | _ + 2, r => exact r.elim
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all _ ih => exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

private lemma withUnaryPredStructure_univ_dcl_eq {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (A : Set M) :
    @Language.dcl (Language.withUnaryPred L) M
      (Language.withUnaryPredStructure M (Set.univ : Set M)) A =
    L.dcl M A := by
  apply Set.Subset.antisymm
  · intro x hx
    let instU : (Language.withUnaryPred L).Structure M :=
      Language.withUnaryPredStructure M (Set.univ : Set M)
    have hdef : @Set.Definable₁ M A (Language.withUnaryPred L) instU {x} := hx
    obtain ⟨φ, hφ⟩ := (@Set.definable_iff_exists_formula_sum M A (Language.withUnaryPred L) instU
      (Fin 1) ((fun v : Fin 1 → M ↦ v 0) ⁻¹' {x})).mp hdef
    rw [Language.mem_dcl_iff, Set.Definable₁, Set.definable_iff_exists_formula_sum]
    refine ⟨replaceUnaryPredTop φ, hφ.trans (Set.ext fun v ↦ ?_)⟩
    simp only [Set.mem_ofPred_eq, Formula.Realize]
    exact (realize_replaceUnaryPredTop_iff (M := M) φ (Sum.elim Subtype.val v) default).symm
  · exact @LHom.dcl_subset L (Language.withUnaryPred L) M _
      (Language.withUnaryPredStructure M (Set.univ : Set M))
      (Language.lhomWithUnaryPred L)
      (Language.instIsExpansionOnWithUnaryPredStructure M (Set.univ : Set M)) A

/-- Unconditional standard-model base case under standard Lean axioms: whenever
`standardEmbedding M` is surjective, `standardCut M = Set.univ`, so adjoining `standardCut M` as a
unary predicate leaves the definable closure of every `A : Set M` unchanged without appealing to
Kanovei's theorem. -/
theorem standardCut_dcl_eq_of_surjective_standardEmbedding {M : Type u}
    [Language.arithmetic.Structure M] [M ⊨ paMinusTheory]
    (hsurj : Function.Surjective (standardEmbedding M)) (A : Set M) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M (standardCut M)) A =
    Language.arithmetic.dcl M A := by
  rw [standardCut_eq_univ_iff.mpr hsurj]
  exact withUnaryPredStructure_univ_dcl_eq A

/-- In the standard model `ℕ`, adjoining `standardCut ℕ` leaves the definable closure of every
parameter set `A : Set ℕ` unchanged under standard Lean axioms. -/
theorem nat_standardCut_dcl_eq (A : Set ℕ) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) ℕ
      (Language.withUnaryPredStructure ℕ (standardCut ℕ)) A =
    Language.arithmetic.dcl ℕ A :=
  standardCut_dcl_eq_of_surjective_standardEmbedding
    (standardCut_eq_univ_iff.mp standardCut_nat) A

end StandardModelBaseCase

/-! ### 3. Hypothesis Sharpness: Bounded Proper Cuts Enlarge Definable Closure -/

section BoundedCutSharpness

private lemma countable_dcl_empty_of_computableLanguage {L : Language.{0, 0}}
    [ComputableLanguage L] (M : Type u) [L.Structure M] :
    (L.dcl M ∅).Countable := by
  classical
  have hdef : ∀ x : ↥(L.dcl M ∅),
      ∃ φ : L.Formula (Fin 1), ((fun v : Fin 1 → M ↦ v 0) ⁻¹' ({x.1} : Set M)) =
        {v : Fin 1 → M | φ.Realize v} :=
    fun x ↦ Set.empty_definable_iff.mp x.2
  let code : ↥(L.dcl M ∅) → ℕ := fun x ↦ Language.encodeFormula (Classical.choose (hdef x))
  have hinj : Function.Injective code := by
    intro x y hxy
    have hφ : Classical.choose (hdef x) = Classical.choose (hdef y) :=
      Language.encodeFormula_injective hxy
    have hset : ((fun v : Fin 1 → M ↦ v 0) ⁻¹' ({x.1} : Set M)) =
        ((fun v : Fin 1 → M ↦ v 0) ⁻¹' ({y.1} : Set M)) := by
      rw [Classical.choose_spec (hdef x), hφ, ← Classical.choose_spec (hdef y)]
    have hxmem : (![x.1] : Fin 1 → M) ∈ (fun v : Fin 1 → M ↦ v 0) ⁻¹' ({x.1} : Set M) := rfl
    rw [hset] at hxmem
    exact Subtype.ext hxmem
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

private lemma mem_withUnaryPred_dcl_empty_of_isGreatest_cut {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] (c : M) :
    c ∈ @Language.dcl (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M {x : M | x ≤ c}) ∅ := by
  let I : Set M := {x : M | x ≤ c}
  let L_U := Language.withUnaryPred Language.arithmetic
  let instU : L_U.Structure M := Language.withUnaryPredStructure M I
  change @Set.Definable₁ M ∅ L_U instU {c}
  refine (@Set.empty_definable_iff M L_U instU (Fin 1)
    ((fun v : Fin 1 → M ↦ v 0) ⁻¹' {c})).mpr ?_
  let tx₀ : L_U.Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
  let tx₁ : L_U.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inl 0)
  let ty : L_U.Term (Fin 1 ⊕ Fin 1) := Term.var (Sum.inr 0)
  let ψ : L_U.Formula (Fin 1) :=
    BoundedFormula.rel (Language.withUnaryPredSymbol Language.arithmetic) ![tx₀] ⊓
      ∀' (BoundedFormula.rel (Language.withUnaryPredSymbol Language.arithmetic) ![ty] ⟹
        BoundedFormula.rel (Sum.inl (leSymb : Language.arithmetic.Relations 2)) ![ty, tx₁])
  refine ⟨ψ, Set.ext fun v ↦ ?_⟩
  have hreal : @Formula.Realize L_U M instU (Fin 1) ψ v ↔
      v 0 ≤ c ∧ ∀ y : M, y ≤ c → y ≤ v 0 := by
    change @BoundedFormula.Realize L_U M instU (Fin 1) 0 ψ v default ↔ _
    simp only [ψ, BoundedFormula.realize_inf, BoundedFormula.realize_all,
      BoundedFormula.realize_imp]
    have h1 : @Structure.RelMap L_U M instU 1
        (Language.withUnaryPredSymbol Language.arithmetic)
        (fun i ↦ @Term.realize L_U M instU _ (Sum.elim v default) (![tx₀] i)) ↔ v 0 ≤ c := by
      rw [Language.withUnaryPredStructure_relMap_inr]
      rfl
    have h2 : ∀ y : M,
        (@Structure.RelMap L_U M instU 1
          (Language.withUnaryPredSymbol Language.arithmetic)
          (fun i ↦ @Term.realize L_U M instU _ (Sum.elim v (Fin.snoc default y)) (![ty] i)) →
        @Structure.RelMap L_U M instU 2
          (Sum.inl (leSymb : Language.arithmetic.Relations 2))
          (fun i ↦ @Term.realize L_U M instU _ (Sum.elim v (Fin.snoc default y))
            (![ty, tx₁] i))) ↔ (y ≤ c → y ≤ v 0) := by
      intro y
      rw [Language.withUnaryPredStructure_relMap_inr, Language.withUnaryPredStructure_relMap_inl]
      have hty : @Term.realize L_U M instU (Fin 1 ⊕ Fin 1) (Sum.elim v (Fin.snoc default y))
          ty = y := by
        simp [ty, Fin.snoc]
      have htx₁ : @Term.realize L_U M instU (Fin 1 ⊕ Fin 1) (Sum.elim v (Fin.snoc default y))
          tx₁ = v 0 := rfl
      have hvec : (fun i : Fin 2 ↦ @Term.realize L_U M instU (Fin 1 ⊕ Fin 1)
          (Sum.elim v (Fin.snoc default y)) (![ty, tx₁] i)) = ![y, v 0] := by
        ext i; fin_cases i <;> simp [hty, htx₁]
      rw [hvec, CompatibleArithmetic.relMap_le]
      simp [hty, I]
    exact and_congr h1 (forall_congr' h2)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred, hreal]
  exact ⟨fun h ↦ ⟨h ▸ le_rfl, fun _ hy ↦ h ▸ hy⟩,
    fun ⟨hle, hge⟩ ↦ le_antisymm hle (hge c le_rfl)⟩

/-- Sharpness of the standard-cut hypothesis in Kanovei's theorem under standard Lean axioms:
there exist a model `M ⊨ peanoTheory` and a nonempty proper downward-closed cut `I ⊂ M` such that
adjoining `I` as a unary predicate strictly enlarges the definable closure of `∅`. -/
theorem exists_bounded_cut_dcl_ne_peanoTheory :
    ∃ (M : Type) (_ : Language.arithmetic.Structure M) (_ : M ⊨ peanoTheory) (I : Set M),
      I.Nonempty ∧ I ≠ Set.univ ∧
      @IsLowerSet M (leOfStructure M) I ∧
      @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M I) ∅ ≠
        Language.arithmetic.dcl M ∅ := by
  obtain ⟨M, instStr, instPeano, _, hcard, _⟩ :=
    exists_nonstandard_model_peanoTheory_card_eq.{0}
      (Order.succ Cardinal.aleph0) (Order.le_succ Cardinal.aleph0)
  have hcnt : (Language.arithmetic.dcl M ∅).Countable :=
    countable_dcl_empty_of_computableLanguage M
  have hne_univ : Language.arithmetic.dcl M ∅ ≠ Set.univ := by
    intro huniv
    rw [huniv, Set.countable_univ_iff] at hcnt
    have hle : Cardinal.mk M ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [hcard] at hle
    exact not_lt_of_ge hle (Order.lt_succ Cardinal.aleph0)
  obtain ⟨c, hc⟩ : ∃ c : M, c ∉ Language.arithmetic.dcl M ∅ := by
    by_contra! hall
    exact hne_univ (Set.eq_univ_of_forall hall)
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  let _ : IsStrictOrderedRing M := isStrictOrderedRingOfPaMinus M
  let _ : CanonicallyOrderedAdd M := canonicallyOrderedAddOfPaMinus M
  let I : Set M := {x : M | x ≤ c}
  refine ⟨M, instStr, instPeano, I, ⟨(0 : M), (zero_le : (0 : M) ≤ c)⟩, ?_, ?_, ?_⟩
  · intro huniv
    have hmem : c + 1 ∈ I := huniv ▸ Set.mem_univ (c + 1)
    exact not_lt_of_ge hmem (lt_add_of_pos_right c zero_lt_one)
  · intro a b hba ha
    have hba' : b ≤ a := by
      rwa [leOfStructure_le_iff, CompatibleArithmetic.relMap_le] at hba
    exact hba'.trans ha
  · intro heq
    have hc_mem : c ∈ @Language.dcl (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M I) ∅ :=
      mem_withUnaryPred_dcl_empty_of_isGreatest_cut c
    rw [heq] at hc_mem
    exact hc hc_mem

end BoundedCutSharpness

/-! ### 4. Bounded-Rank Invariance of $(\mathbf{M}, \omega_M)$ and Kanovei's Neutrality Theorem -/

section KanoveiNeutrality

private lemma quantifierRank_replaceUnaryPredTop_le {L : Language.{u, v}} {α : Type*} :
    ∀ {k : ℕ} (φ : (Language.withUnaryPred L).BoundedFormula α k),
      (replaceUnaryPredTop φ).quantifierRank ≤ φ.quantifierRank
  | _, .falsum => le_rfl
  | _, .equal _ _ => le_rfl
  | _, .rel (.inl _) _ => le_rfl
  | _, .rel (.inr _) _ => Nat.zero_le _
  | _, .imp φ₁ φ₂ => by
    simp only [replaceUnaryPredTop, BoundedFormula.quantifierRank_imp, max_le_iff]
    exact ⟨(quantifierRank_replaceUnaryPredTop_le φ₁).trans (le_max_left _ _),
      (quantifierRank_replaceUnaryPredTop_le φ₂).trans (le_max_right _ _)⟩
  | _, .all ψ => Nat.add_le_add_right (quantifierRank_replaceUnaryPredTop_le ψ) 1

private lemma realize_bvar_sn {M : Type u} [Language.arithmetic.Structure M] {n : ℕ}
    (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

private lemma realize_subst1_sn {M : Type u} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k; rfl))

private lemma realize_subst3_sn {M : Type u} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private lemma realize_subst4_sn {M : Type u} [Language.arithmetic.Structure M] {n : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [BoundedFormula.realize_substBound]
  exact iff_of_eq (congrArg (φ.Realize Empty.elim) (by ext k; fin_cases k <;> rfl))

private noncomputable def betaExtFormula (m k : ℕ) (i_base i_val i_ext : Fin k) :
    Language.arithmetic.BoundedFormula Empty k :=
  extendsBetaFormula.substBound
    ![&i_base, (m : Language.arithmetic.Term (Empty ⊕ Fin k)), &i_val, &i_ext]

private lemma realize_betaExtFormula {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {m k : ℕ} (i_base i_val i_ext : Fin k) (xs : Fin k → M) :
    (betaExtFormula m k i_base i_val i_ext).Realize Empty.elim xs ↔
      extendsBetaFormula.Realize Empty.elim ![xs i_base, (m : M), xs i_val, xs i_ext] := by
  simp only [betaExtFormula, realize_subst4_sn, realize_bvar_sn, realize_natCast]

private noncomputable def satAgreeLtFormula (r m k : ℕ) (i_bd i_s1 i_s2 : Fin k) :
    Language.arithmetic.BoundedFormula Empty k :=
  BoundedFormula.bdAllLt (&i_bd)
    ((isRankLeFormula r (m + 1)).substBound ![&(Fin.last k)] ⟹
      ((satDepth r).substBound
          ![&(Fin.last k), ((m + 1 : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin (k + 1))),
            &(Fin.castSucc i_s1)] ⇔
       (satDepth r).substBound
          ![&(Fin.last k), ((m + 1 : ℕ) : Language.arithmetic.Term (Empty ⊕ Fin (k + 1))),
            &(Fin.castSucc i_s2)]))

private lemma realize_satAgreeLtFormula {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {r m k : ℕ} (i_bd i_s1 i_s2 : Fin k) (xs : Fin k → M) :
    (satAgreeLtFormula r m k i_bd i_s1 i_s2).Realize Empty.elim xs ↔
      ∀ e < xs i_bd, (isRankLeFormula r (m + 1)).Realize Empty.elim ![e] →
        ((satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), xs i_s1] ↔
         (satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), xs i_s2]) := by
  simp only [satAgreeLtFormula, BoundedFormula.realize_bdAllLt, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, realize_subst1_sn, realize_subst3_sn, realize_natCast,
    realize_bvar_sn, Fin.snoc_last, Fin.snoc_castSucc]

private lemma definable₁_of_boundedFormula_snoc {M : Type u} [Language.arithmetic.Structure M]
    {A : Set M} {k : ℕ} (χ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M)
    (hu : ∀ i : Fin k, u i ∈ A) :
    A.Definable₁ Language.arithmetic {d : M | χ.Realize Empty.elim (Fin.snoc u d)} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let σ : Fin (k + 1) → Language.arithmetic.Term ((A ⊕ Fin 1) ⊕ Fin 0) :=
    Fin.snoc (fun i : Fin k ↦ Term.var (.inl (.inl ⟨u i, hu i⟩))) (Term.var (.inl (.inr 0)))
  let g0 : Empty → (A ⊕ Fin 1) ⊕ Fin 0 := Empty.elim
  let ψ : Language.arithmetic.Formula (A ⊕ Fin 1) :=
    ((χ.relabel g0).castLE (Nat.zero_add (k + 1)).le).substBound σ
  refine ⟨ψ, Set.ext fun v ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, Formula.Realize, ψ, BoundedFormula.realize_substBound,
    BoundedFormula.realize_castLE_of_eq (Nat.zero_add (k + 1)), BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize χ) (Subsingleton.elim _ _) ?_)
  ext i
  have hi : Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i := Fin.ext (Nat.zero_add i.1)
  dsimp only [Function.comp_apply]
  rw [hi]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [σ, Fin.snoc_last, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  · simp only [σ, Fin.snoc_castSucc, Term.realize_var, Sum.elim_inl]

private lemma decodePseudo_of_isRankLeFormulaCode {r m e₀ : ℕ}
    (hcode : IsRankLeFormulaCode r m e₀) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty m,
      encodeBoundedFormula φ = e₀ ∧ decodePseudo e₀ m = φ ∧ φ.quantifierRank ≤ r := by
  rw [isRankLeFormulaCode_def] at hcode
  obtain ⟨φ, hφ_enc, hφ_rank⟩ := hcode
  exact ⟨φ, hφ_enc, by rw [← hφ_enc, decodePseudo_encodeBoundedFormula], hφ_rank⟩

private noncomputable def rankTruncConj {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (r m n : ℕ) (xs : Fin m → M) :
    Language.arithmetic.BoundedFormula Empty m := by
  classical
  exact BoundedFormula.iInf fun i : Fin n ↦
    if IsRankLeFormulaCode r m i.1 then
      let φ := decodePseudo i.1 m
      if φ.Realize Empty.elim xs then φ else ∼φ
    else ⊤

private lemma rankTruncConj_quantifierRank_le {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (r m n : ℕ) (xs : Fin m → M) :
    (rankTruncConj r m n xs).quantifierRank ≤ r := by
  classical
  dsimp only [rankTruncConj]
  refine BoundedFormula.quantifierRank_iInf_le fun i ↦ ?_
  split_ifs with hcode hreal
  · obtain ⟨_, _, hdec, hrank⟩ := decodePseudo_of_isRankLeFormulaCode hcode
    rwa [hdec]
  · obtain ⟨_, _, hdec, hrank⟩ := decodePseudo_of_isRankLeFormulaCode hcode
    rw [BoundedFormula.quantifierRank_not, hdec]
    exact hrank
  · exact Nat.zero_le r

private lemma realize_rankTruncConj_self {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (r m n : ℕ) (xs : Fin m → M) :
    (rankTruncConj r m n xs).Realize Empty.elim xs := by
  classical
  dsimp only [rankTruncConj]
  rw [BoundedFormula.realize_iInf]
  intro i
  split_ifs with hcode hreal
  · exact hreal
  · exact hreal
  · simp only [BoundedFormula.realize_top]

private lemma realize_rankTruncConj_imp_iff {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] {r m n : ℕ} {xs ys : Fin m → M}
    (hreal : (rankTruncConj r m n xs).Realize Empty.elim ys) :
    ∀ e₀ < n, IsRankLeFormulaCode r m e₀ →
      ((decodePseudo e₀ m).Realize Empty.elim ys ↔ (decodePseudo e₀ m).Realize Empty.elim xs) := by
  classical
  dsimp only [rankTruncConj] at hreal
  rw [BoundedFormula.realize_iInf] at hreal
  intro e₀ he₀ hcode
  have hi := hreal ⟨e₀, he₀⟩
  dsimp only at hi
  simp only [hcode, ↓reduceIte] at hi
  split_ifs at hi with hxs
  · exact iff_of_true hi hxs
  · exact iff_of_false hi hxs

private lemma satDepth_iff_of_realize_rankTruncConj {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {r m n : ℕ} {xs ys : Fin m → M} {s_x s_y : M}
    (hx : EncodesVec m s_x xs) (hy : EncodesVec m s_y ys)
    (hconj : (rankTruncConj r m n xs).Realize Empty.elim ys) :
    ∀ e < (n : M), (isRankLeFormula r m).Realize Empty.elim ![e] →
      ((satDepth r).Realize Empty.elim ![e, (m : M), s_y] ↔
       (satDepth r).Realize Empty.elim ![e, (m : M), s_x]) := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro e he hcodeM
  have he' : e ≤ standardEmbedding M n := by
    rw [standardEmbedding_apply]
    exact he.le
  obtain ⟨e₀, rfl⟩ := isEndExtension_standardEmbedding M he'
  rw [standardEmbedding_apply] at he hcodeM ⊢
  have he₀ : e₀ < n := Nat.cast_lt.mp he
  have hcode : IsRankLeFormulaCode r m e₀ := (isRankLeFormula_natCast_iff r m e₀).mp hcodeM
  have hiff := realize_rankTruncConj_imp_iff hconj e₀ he₀ hcode
  obtain ⟨φ, hφ_enc, hφ_dec, hφ_rank⟩ := decodePseudo_of_isRankLeFormulaCode hcode
  rw [hφ_dec] at hiff
  rw [← hφ_enc, satDepth_realize_iff r m φ hφ_rank hy, satDepth_realize_iff r m φ hφ_rank hx]
  exact hiff

private lemma boundedRankEquiv_of_satDepth_lt_nonstandard {M : Type u} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {r m : ℕ} {xs ys : Fin m → M} {s_x s_y c : M}
    (hc : c ∉ Set.range (standardEmbedding M))
    (hx : EncodesVec m s_x xs) (hy : EncodesVec m s_y ys)
    (hagree : ∀ e < c, (isRankLeFormula r m).Realize Empty.elim ![e] →
      ((satDepth r).Realize Empty.elim ![e, (m : M), s_y] ↔
       (satDepth r).Realize Empty.elim ![e, (m : M), s_x])) :
    Language.arithmetic.BoundedRankEquiv r xs ys := by
  intro φ hrank
  let e₀ : ℕ := encodeBoundedFormula φ
  have hlt : (e₀ : M) < c := by
    rw [← standardEmbedding_apply (M := M) e₀]
    exact standardEmbedding_lt_of_notMem_range hc e₀
  have hcodeM : (isRankLeFormula r m).Realize Empty.elim ![(e₀ : M)] :=
    (isRankLeFormula_natCast_iff r m e₀).mpr
      (by rw [isRankLeFormulaCode_def]; exact ⟨φ, rfl, hrank⟩)
  have hsat := hagree (e₀ : M) hlt hcodeM
  rwa [satDepth_realize_iff r m φ hrank hy, satDepth_realize_iff r m φ hrank hx, iff_comm] at hsat

private lemma exists_snoc_agree_quantifierRank {M : Type u}
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M))
    {r m : ℕ} {u v : Fin m → M} (hagree : Language.arithmetic.BoundedRankEquiv (r + 1) u v)
    (z : M) :
    ∃ z' : M, Language.arithmetic.BoundedRankEquiv r (Fin.snoc u z) (Fin.snoc v z') := by
  -- Step 1: Encode `v` and `(u, z)` and define the bounded-partial-truth agreement formula `χ`.
  obtain ⟨s_v, hs_v⟩ := exists_encodesVec v
  obtain ⟨s_uz, hs_uz⟩ := exists_encodesVec (Fin.snoc u z)
  let χ : Language.arithmetic.BoundedFormula Empty 3 :=
    ∃' ∃' (betaExtFormula m 5 0 3 4 ⊓ satAgreeLtFormula r m 5 2 4 1)
  have hχ : ∀ d : M, χ.Realize Empty.elim (Fin.snoc ![s_v, s_uz] d) ↔
      ∃ z' s' : M,
        extendsBetaFormula.Realize Empty.elim ![s_v, (m : M), z', s'] ∧
        ∀ e < d, (isRankLeFormula r (m + 1)).Realize Empty.elim ![e] →
          ((satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s'] ↔
           (satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s_uz]) := fun d ↦ by
    have hsn : Fin.snoc ![s_v, s_uz] d = ![s_v, s_uz, d] := by
      ext i; fin_cases i <;> rfl
    have hsn2 (z' s' : M) :
        Fin.snoc (Fin.snoc ![s_v, s_uz, d] z') s' = ![s_v, s_uz, d, z', s'] := by
      ext i; fin_cases i <;> rfl
    rw [hsn]
    simp only [χ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_betaExtFormula,
      realize_satAgreeLtFormula, hsn2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    rfl
  -- Step 2: Show every standard numeral lies in `{d | χ(s_v, s_uz, d)}` via finite conjunctions.
  let S : Set M := {d : M | χ.Realize Empty.elim (Fin.snoc ![s_v, s_uz] d)}
  have hS_def : ({s_v, s_uz} : Set M).Definable₁ Language.arithmetic S :=
    definable₁_of_boundedFormula_snoc χ ![s_v, s_uz] fun i ↦ by fin_cases i <;> simp
  have hnat : ∀ n : ℕ, standardEmbedding M n ∈ S := fun n ↦ by
    rw [Set.mem_ofPred_eq, hχ]
    let Θ := rankTruncConj r (m + 1) n (Fin.snoc u z)
    have hΘ_rank : Θ.ex.quantifierRank ≤ r + 1 := by
      rw [BoundedFormula.quantifierRank_ex]
      exact Nat.add_le_add_right (rankTruncConj_quantifierRank_le r (m + 1) n (Fin.snoc u z)) 1
    have hΘ_u : Θ.ex.Realize Empty.elim u :=
      BoundedFormula.realize_ex.mpr ⟨z, realize_rankTruncConj_self r (m + 1) n _⟩
    obtain ⟨z', hΘ_v⟩ := BoundedFormula.realize_ex.mp ((hagree Θ.ex hΘ_rank).mp hΘ_u)
    obtain ⟨s', hext⟩ := exists_extendsBetaFormula s_v (m : M) z'
    refine ⟨z', s', hext, ?_⟩
    rw [standardEmbedding_apply]
    exact satDepth_iff_of_realize_rankTruncConj hs_uz (hs_v.snoc_of_extendsBetaFormula hext) hΘ_v
  -- Step 3: Apply overspill to obtain a nonstandard bound `c ∈ S` and witness `z'`.
  obtain ⟨c, hc_S, hc_ns⟩ :=
    exists_nonstandard_of_definable₁_eventually hns hS_def ⟨0, fun n _ ↦ hnat n⟩
  obtain ⟨z', s', hext, hagree'⟩ := (hχ c).mp hc_S
  exact ⟨z', boundedRankEquiv_of_satDepth_lt_nonstandard hc_ns hs_uz
    (hs_v.snoc_of_extendsBetaFormula hext) hagree'⟩

private lemma lpaxRealize_iff_of_boundedRankEquiv_compat {M : Type u}
    [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {m r : ℕ} (φ : (Language.withUnaryPred Language.arithmetic).BoundedFormula Empty m)
    (hrank : φ.quantifierRank ≤ r) {u v : Fin m → M}
    (huv : Language.arithmetic.BoundedRankEquiv r u v) :
    @BoundedFormula.Realize (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M (standardCut M)) Empty m φ Empty.elim u ↔
      @BoundedFormula.Realize (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M (standardCut M)) Empty m φ Empty.elim v := by
  by_cases hsurj : Function.Surjective (standardEmbedding M)
  · -- Step 1: Standard-model case reduces syntactically via `replaceUnaryPredTop`.
    rw [standardCut_eq_univ_iff.mpr hsurj, ← realize_replaceUnaryPredTop_iff,
      ← realize_replaceUnaryPredTop_iff]
    exact huv (replaceUnaryPredTop φ) ((quantifierRank_replaceUnaryPredTop_le φ).trans hrank)
  · -- Step 2: Nonstandard induction on `φ`, using rank-`0` numeral tests for `U(t)` and
    -- `exists_snoc_agree_quantifierRank` for universal quantifiers.
    induction φ generalizing r with
    | falsum => rfl
    | equal t₁ t₂ =>
      let t₁' := stripUnaryPredTerm t₁
      let t₂' := stripUnaryPredTerm t₂
      have h0 : (t₁'.bdEqual t₂').quantifierRank ≤ r := by
        simp only [BoundedFormula.quantifierRank_bdEqual, Nat.zero_le]
      have h := huv (t₁'.bdEqual t₂') h0
      simp only [Term.bdEqual, BoundedFormula.Realize] at h ⊢
      rw [← realize_stripUnaryPredTerm (standardCut M),
        ← realize_stripUnaryPredTerm (standardCut M),
        ← realize_stripUnaryPredTerm (standardCut M),
        ← realize_stripUnaryPredTerm (standardCut M)]
      exact h
    | @rel n l R ts =>
      cases R with
      | inl R₀ =>
        let φ₀ : Language.arithmetic.BoundedFormula Empty n :=
          BoundedFormula.rel R₀ (fun i ↦ stripUnaryPredTerm (ts i))
        have h0 : φ₀.quantifierRank ≤ r := by
          simp only [φ₀, BoundedFormula.quantifierRank_rel, Nat.zero_le]
        have h := huv φ₀ h0
        change @Structure.RelMap _ M (Language.withUnaryPredStructure M (standardCut M)) l
            (Sum.inl R₀) _ ↔
          @Structure.RelMap _ M (Language.withUnaryPredStructure M (standardCut M)) l
            (Sum.inl R₀) _
        rw [Language.withUnaryPredStructure_relMap_inl, Language.withUnaryPredStructure_relMap_inl]
        have hu' : (fun i ↦ @Term.realize (Language.withUnaryPred Language.arithmetic) M
            (Language.withUnaryPredStructure M (standardCut M)) _ (Sum.elim Empty.elim u)
            (ts i)) = fun i ↦ (stripUnaryPredTerm (ts i)).realize (Sum.elim Empty.elim u) :=
          funext fun i ↦ (realize_stripUnaryPredTerm (standardCut M) _ (ts i)).symm
        have hv' : (fun i ↦ @Term.realize (Language.withUnaryPred Language.arithmetic) M
            (Language.withUnaryPredStructure M (standardCut M)) _ (Sum.elim Empty.elim v)
            (ts i)) = fun i ↦ (stripUnaryPredTerm (ts i)).realize (Sum.elim Empty.elim v) :=
          funext fun i ↦ (realize_stripUnaryPredTerm (standardCut M) _ (ts i)).symm
        rw [hu', hv']
        exact h
      | inr r₀ =>
        match l, r₀ with
        | 0, r₀ => exact r₀.elim
        | 1, PUnit.unit =>
          change @Structure.RelMap _ M (Language.withUnaryPredStructure M (standardCut M)) 1
              (Language.withUnaryPredSymbol Language.arithmetic) _ ↔
            @Structure.RelMap _ M (Language.withUnaryPredStructure M (standardCut M)) 1
              (Language.withUnaryPredSymbol Language.arithmetic) _
          rw [Language.withUnaryPredStructure_relMap_inr,
            Language.withUnaryPredStructure_relMap_inr,
            ← realize_stripUnaryPredTerm (standardCut M),
            ← realize_stripUnaryPredTerm (standardCut M),
            mem_standardCut_iff, mem_standardCut_iff]
          let t' := stripUnaryPredTerm (ts 0)
          constructor
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have heq := huv (t'.bdEqual (k : Language.arithmetic.Term (Empty ⊕ Fin n)))
              (by simp only [BoundedFormula.quantifierRank_bdEqual, Nat.zero_le])
            simp only [Term.bdEqual, BoundedFormula.Realize, realize_natCast,
              ← standardEmbedding_apply] at heq
            exact (heq.mp hk.symm).symm
          · rintro ⟨k, hk⟩
            refine ⟨k, ?_⟩
            have heq := huv (t'.bdEqual (k : Language.arithmetic.Term (Empty ⊕ Fin n)))
              (by simp only [BoundedFormula.quantifierRank_bdEqual, Nat.zero_le])
            simp only [Term.bdEqual, BoundedFormula.Realize, realize_natCast,
              ← standardEmbedding_apply] at heq
            exact (heq.mpr hk.symm).symm
        | _ + 2, r₀ => exact r₀.elim
    | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [BoundedFormula.quantifierRank_imp, max_le_iff] at hrank
      exact imp_congr (ih₁ hrank.1 huv) (ih₂ hrank.2 huv)
    | @all n ψ ih =>
      simp only [BoundedFormula.quantifierRank_all] at hrank
      obtain ⟨r', rfl⟩ :=
        Nat.exists_eq_add_of_le' (le_trans (Nat.le_add_left 1 ψ.quantifierRank) hrank)
      have hψ : ψ.quantifierRank ≤ r' := Nat.add_le_add_iff_right.mp hrank
      simp only [BoundedFormula.realize_all]
      constructor
      · intro hall z'
        obtain ⟨z, hsn⟩ := exists_snoc_agree_quantifierRank hsurj huv.symm z'
        exact (ih hψ hsn.symm).mp (hall z)
      · intro hall z
        obtain ⟨z', hsn⟩ := exists_snoc_agree_quantifierRank hsurj huv z
        exact (ih hψ hsn).mpr (hall z')

/-- **Bounded-Rank Invariance of $(\mathbf{M}, \omega_M)$**: in any model `M ⊨ peanoTheory`,
tuples agreeing on all `Language.arithmetic`-formulas of quantifier rank at most `r` agree on all
`(Language.withUnaryPred Language.arithmetic)`-formulas of quantifier rank at most `r` in the
standard-cut expansion `(M, standardCut M)`. -/
theorem lpaxRealize_iff_of_boundedRankEquiv {M : Type u} [Language.arithmetic.Structure M]
    [M ⊨ peanoTheory] {m r : ℕ}
    (φ : (Language.withUnaryPred Language.arithmetic).BoundedFormula Empty m)
    (hrank : φ.quantifierRank ≤ r) {u v : Fin m → M}
    (huv : Language.arithmetic.BoundedRankEquiv r u v) :
    @BoundedFormula.Realize (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M (standardCut M)) Empty m φ Empty.elim u ↔
      @BoundedFormula.Realize (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M (standardCut M)) Empty m φ Empty.elim v := by
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  exact lpaxRealize_iff_of_boundedRankEquiv_compat φ hrank huv

private lemma standardCut_dcl_eq_compat {M : Type u} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (hns : ¬ Function.Surjective (standardEmbedding M)) (A : Set M) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M (standardCut M)) A =
    Language.arithmetic.dcl M A := by
  apply Set.Subset.antisymm
  · -- Step 1: Reduce `y ∈ dcl^{(M, ω_M)}(A)` to a parameter-free bounded formula `φ(a, x)`
    -- uniquely satisfied at `x = y` over a finite tuple `a ∈ A^m`.
    intro y hy
    have hy_fin := (@Language.mem_dcl_iff_exists_finset
      (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M (standardCut M)) A y).mp hy
    obtain ⟨A₀, hA₀A, hyA₀⟩ := hy_fin
    rw [@Language.mem_dcl_iff _ M (Language.withUnaryPredStructure M (standardCut M)),
      Set.Definable₁, @Set.definable_iff_exists_formula_sum _ _ _
        (Language.withUnaryPredStructure M (standardCut M))] at hyA₀
    obtain ⟨ψ, hψ⟩ := hyA₀
    let m : ℕ := A₀.card
    let e : (A₀ : Set M) ≃ Fin m := A₀.equivFin
    let g : (A₀ : Set M) ⊕ Fin 1 → Empty ⊕ Fin (m + 1) := fun
      | .inl p => .inr (Fin.castSucc (e p))
      | .inr _ => .inr (Fin.last m)
    let φ : (Language.withUnaryPred Language.arithmetic).BoundedFormula Empty (m + 1) :=
      (BoundedFormula.relabel g ψ).castLE (Nat.add_zero (m + 1)).le
    let a : Fin m → M := fun i ↦ (e.symm i : M)
    have ha : ∀ i : Fin m, a i ∈ A := fun i ↦ hA₀A (e.symm i).2
    have hφ : ∀ x : M, @BoundedFormula.Realize (Language.withUnaryPred Language.arithmetic) M
        (Language.withUnaryPredStructure M (standardCut M)) Empty (m + 1) φ Empty.elim
        (Fin.snoc a x) ↔ x = y := fun x ↦ by
      have hx : (![x] ∈ ({v : Fin 1 → M | v 0 ∈ ({y} : Set M)} : Set (Fin 1 → M))) ↔ x = y := by
        simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Set.mem_singleton_iff]
      rw [← hx, hψ]
      let _ : (Language.withUnaryPred Language.arithmetic).Structure M :=
        Language.withUnaryPredStructure M (standardCut M)
      simp only [Set.mem_ofPred_eq, Formula.Realize, φ,
        BoundedFormula.realize_castLE_of_eq (Nat.add_zero (m + 1)), BoundedFormula.realize_relabel]
      refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize ψ) ?_ (Subsingleton.elim _ _))
      ext (p | j)
      · simp [g, a]
      · simp [g, Subsingleton.elim j 0]
    -- Step 2: Form the definable set `S` of partial-truth bounds forcing `x = y` and prove
    -- every nonstandard element lies in `S` by `lpaxRealize_iff_of_boundedRankEquiv_compat`.
    let r : ℕ := φ.quantifierRank
    obtain ⟨s_a, hs_a⟩ := exists_encodesVec a
    obtain ⟨s_ay, hs_ay⟩ := exists_encodesVec (Fin.snoc a y)
    let χ : Language.arithmetic.BoundedFormula Empty 4 :=
      ∀' ∀' (betaExtFormula m 6 0 4 5 ⟹ satAgreeLtFormula r m 6 3 5 1 ⟹ (&4 =' &2))
    have hχ : ∀ d : M, χ.Realize Empty.elim (Fin.snoc ![s_a, s_ay, y] d) ↔
        ∀ x s_ax : M,
          extendsBetaFormula.Realize Empty.elim ![s_a, (m : M), x, s_ax] →
          (∀ e < d, (isRankLeFormula r (m + 1)).Realize Empty.elim ![e] →
            ((satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s_ax] ↔
             (satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s_ay])) →
          x = y := fun d ↦ by
      have hsn : Fin.snoc ![s_a, s_ay, y] d = ![s_a, s_ay, y, d] := by
        ext i; fin_cases i <;> rfl
      have hsn2 (x s_ax : M) :
          Fin.snoc (Fin.snoc ![s_a, s_ay, y, d] x) s_ax = ![s_a, s_ay, y, d, x, s_ax] := by
        ext i; fin_cases i <;> rfl
      have h5 (v0 v1 v2 v3 v4 v5 : M) : ![v0, v1, v2, v3, v4, v5] 5 = v5 := rfl
      rw [hsn]
      simp only [χ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_bdEqual, realize_betaExtFormula, realize_satAgreeLtFormula,
        realize_bvar_sn, hsn2, h5, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
      rfl
    let S : Set M := {d : M | χ.Realize Empty.elim (Fin.snoc ![s_a, s_ay, y] d)}
    have hS_def : ({s_a, s_ay, y} : Set M).Definable₁ Language.arithmetic S :=
      definable₁_of_boundedFormula_snoc χ ![s_a, s_ay, y] fun i ↦ by fin_cases i <;> simp
    have hsub_compl : (Set.range (standardEmbedding M))ᶜ ⊆ S := by
      intro c hc_ns
      rw [Set.mem_ofPred_eq, hχ]
      intro x s_ax hext hagree_c
      have hrankeq : Language.arithmetic.BoundedRankEquiv r (Fin.snoc a y) (Fin.snoc a x) :=
        boundedRankEquiv_of_satDepth_lt_nonstandard hc_ns hs_ay
          (hs_a.snoc_of_extendsBetaFormula hext) hagree_c
      have hiff := lpaxRealize_iff_of_boundedRankEquiv_compat φ le_rfl hrankeq
      exact (hφ x).mp (hiff.mp ((hφ y).mpr rfl))
    -- Step 3: Apply underspill to obtain a standard code bound `N₀ ∈ S` and witness `{y}`
    -- as the solution set of the pure `Language.arithmetic`-formula `rankTruncConj r (m + 1) N₀`.
    obtain ⟨N₀, hN₀⟩ := underspill_of_definable₁_compl_subset hns hS_def hsub_compl
    have hN₀_mem : standardEmbedding M N₀ ∈ S := hN₀ N₀ le_rfl
    have hN₀S : ∀ x s_ax : M,
        extendsBetaFormula.Realize Empty.elim ![s_a, (m : M), x, s_ax] →
        (∀ e < (N₀ : M), (isRankLeFormula r (m + 1)).Realize Empty.elim ![e] →
          ((satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s_ax] ↔
           (satDepth r).Realize Empty.elim ![e, ((m + 1 : ℕ) : M), s_ay])) →
        x = y := by
      rw [Set.mem_ofPred_eq, standardEmbedding_apply, hχ] at hN₀_mem
      exact hN₀_mem
    let Ψ := rankTruncConj r (m + 1) N₀ (Fin.snoc a y)
    have hΨ : {x : M | Ψ.Realize Empty.elim (Fin.snoc a x)} = {y} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hΨx
        obtain ⟨s_ax, hext⟩ := exists_extendsBetaFormula s_a (m : M) x
        exact hN₀S x s_ax hext
          (satDepth_iff_of_realize_rankTruncConj hs_ay (hs_a.snoc_of_extendsBetaFormula hext) hΨx)
      · rintro rfl
        exact realize_rankTruncConj_self r (m + 1) N₀ (Fin.snoc a x)
    have hdef_y : A.Definable₁ Language.arithmetic {y} := by
      rw [← hΨ]
      exact definable₁_of_boundedFormula_snoc Ψ a ha
    exact Language.mem_dcl_iff.mpr hdef_y
  · exact @LHom.dcl_subset Language.arithmetic (Language.withUnaryPred Language.arithmetic) M _
      (Language.withUnaryPredStructure M (standardCut M))
      (Language.lhomWithUnaryPred Language.arithmetic)
      (Language.instIsExpansionOnWithUnaryPredStructure M (standardCut M)) A

/-- **Kanovei's Standard-Cut Neutrality Theorem**: in every model `M ⊨ peanoTheory` across any
universe, adjoining the standard cut `standardCut M` as a unary predicate leaves the definable
closure of every parameter set `A : Set M` unchanged:
$\mathrm{dcl}^{(\mathbf{M}, \omega_M)}(A) = \mathrm{dcl}^{\mathbf{M}}(A)$. -/
theorem standardCut_dcl_eq {M : Type u} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (A : Set M) :
    @Language.dcl (Language.withUnaryPred Language.arithmetic) M
      (Language.withUnaryPredStructure M (standardCut M)) A =
    Language.arithmetic.dcl M A := by
  by_cases hsurj : Function.Surjective (standardEmbedding M)
  · exact standardCut_dcl_eq_of_surjective_standardEmbedding hsurj A
  · let _ : CommSemiring M := commSemiringOfPaMinus M
    let _ : LinearOrder M := linearOrderOfPaMinus M
    let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
    exact standardCut_dcl_eq_compat hsurj A

end KanoveiNeutrality

end FirstOrder.Arithmetic

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.ModelTheory.BackAndForth.Fraisse
public import PaperLib.ModelTheory.Geometric.OMinimal.DenseLinearOrder
public import PaperLib.ModelTheory.LinearOrder.DenseOrder
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import PaperLib.ModelTheory.LinearOrder.StrictOrder
public import PaperLib.ModelTheory.Encoding.LogicAction.AlgebraicClosure
public import PaperLib.ModelTheory.Saturation.Defs
public import PaperLib.ModelTheory.Semantics.Lindenbaum.StoneDuality
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Infinitary.FirstOrderImage
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.ModelTheory.Geometric.OMinimal.Basic
import PaperLib.ModelTheory.Geometric.OMinimal.IntervalAlgebra
import PaperLib.ModelTheory.LinearOrder.AtomicDNF
import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
import PaperLib.ModelTheory.Saturation.Basic
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.Scott.DenseLinearOrder
import Mathlib.Data.Int.Interval
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.Order
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Substructures
import Mathlib.Order.CountableDenseLinearOrder

/-!
# Ryll–Nardzewski Orbits, Infinitary Equivalence, and Definability in Dense Linear Orders

This module establishes the automorphism-orbit, Stone-space, saturation, infinitary-logic, and
definability properties of dense linear orders without endpoints (`FirstOrder.Language.order.dlo`
and `FirstOrder.Language.strictDLO Language.strictOrder`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.FirstOrder.Language.realLexRat_models_dlo`,
  `PaperLib.FirstOrder.Language.card_realLexRat`,
  `PaperLib.FirstOrder.Language.not_nonempty_orderIso_real_realLexRat`,
  `PaperLib.FirstOrder.Language.not_continuum_categorical_dlo`,
  `PaperLib.FirstOrder.Language.not_forall_categorical_dlo`: failure of continuum categoricity and
  uncountable categoricity for `Language.order.dlo`, witnessed by `ℝ` and the lexicographic product
  `ℝ ×ₗ ℚ`.
- `PaperLib.FirstOrder.Language.exists_aut_comp_eq_iff_le_dlo`,
  `PaperLib.FirstOrder.Language.finite_tupleOrbitSetoid_of_dlo`,
  `PaperLib.FirstOrder.Language.finite_completeType_dlo`,
  `PaperLib.FirstOrder.Language.exists_typesWith_eq_singleton_dlo`,
  `PaperLib.FirstOrder.Language.exists_principal_formula_of_dlo`,
  `PaperLib.FirstOrder.Language.isLambdaSaturated_aleph0_of_dlo`,
  `PaperLib.FirstOrder.Language.finite_lindenbaum_dlo`,
  `PaperLib.FirstOrder.Language.isFraisse_finite_linearOrder`,
  `PaperLib.FirstOrder.Language.ryllNardzewski_tfae_dlo`: quantifier-free order-type
  characterization of `Aut(M)`-orbits, finiteness and isolation of complete `n`-types, atomic-model
  and `ℵ₀`-saturation properties, Lindenbaum–Tarski finiteness, Fraïssé class of finite linear
  orders, and the eight-way Ryll–Nardzewski equivalence for `Language.order.dlo`, contrasted with
  `PaperLib.FirstOrder.Language.infinite_tupleOrbitSetoid_int_two` and
  `PaperLib.FirstOrder.Language.not_aleph0_categorical_completeTheory_int` on `(ℤ, ≤)`.
- `PaperLib.FirstOrder.Language.realize_sentenceInf_iff_of_dlo`,
  `PaperLib.FirstOrder.Language.countable_dlo_infEquiv_tfae`: `L_{∞ω}` sentence agreement across
  arbitrary nonempty models of `Language.order.dlo` and five-way equivalence between `InfEquivAt ℕ`,
  `PotentialIso`, `InfEquivW`, structure isomorphism, and order isomorphism on countable nonempty
  models.
- `PaperLib.FirstOrder.Language.isFiniteUnionOfPointsAndIntervals_of_isQF`,
  `PaperLib.FirstOrder.Language.empty_definable_iff_isQFDefinable_of_dlo`,
  `PaperLib.FirstOrder.Language.models_strictDLO_iff_models_dlo`,
  `PaperLib.FirstOrder.Language.decideSentence_dlo_eq_strictDLO_orderToStrictOrder`,
  `PaperLib.FirstOrder.Language.models_dlo_iff_models_strictDLO_orderToStrictOrder`: interval
  decomposition of unary quantifier-free formulas, parameter-free quantifier-free definability, and
  syntactic decision/entailment agreement across `orderToStrictOrder` and `strictOrderToOrder`.

## References

- Georg Cantor (1895), *Beiträge zur Begründung der transfiniten Mengenlehre*, Mathematische
  Annalen 46, pp. 481–512, `doi:10.1007/BF02124929`.
- C. H. Langford (1927), *Some theorems on deducibility*, Annals of Mathematics 28, pp. 16–40,
  `doi:10.2307/1968390`.
- Roland Fraïssé (1954), *Sur l'extension aux relations de quelques propriétés des ordres*,
  Annales scientifiques de l'École Normale Supérieure 71, pp. 363–388, `doi:10.24033/asens.1027`.
- Czesław Ryll-Nardzewski (1959), *On the categoricity in power `≤ ℵ₀`*, Bulletin de l'Académie
  Polonaise des Sciences 7, pp. 545–548, Zbl `0117.01101`.
- David Marker (2002), *Model Theory: An Introduction*, Graduate Texts in Mathematics 217,
  Springer, `doi:10.1007/b98860`.
- Lou van den Dries (1998), *Tame Topology and O-Minimal Structures*, London Mathematical Society
  Lecture Note Series 248, Cambridge University Press, `doi:10.1017/CBO9780511525919`.
-/

public section

open Cardinal FirstOrder
open FirstOrder.Language hiding Equiv

namespace PaperLib.FirstOrder.Language

universe uκ w w₁ w₂

private lemma orderedStructure_of_orderStructure (α : Type*) [LE α] :
    @Language.OrderedStructure Language.order α _ _ (Language.orderStructure α) :=
  @Language.OrderedStructure.mk Language.order α _ _ (Language.orderStructure α) fun _ ↦ Iff.rfl

private lemma strictOrderedStructure_of_strictOrderStructure (α : Type*) [LT α] :
    @Language.StrictOrderedStructure Language.strictOrder α _ _
      (Language.strictOrderStructure α) :=
  @Language.StrictOrderedStructure.mk Language.strictOrder α _ _
    (Language.strictOrderStructure α) fun _ ↦ Iff.rfl

@[instance_reducible]
private noncomputable def linearOrderOfOrderModel (M : Type*) [Language.order.Structure M]
    [M ⊨ Language.order.linearOrderTheory] : LinearOrder M :=
  let : DecidableRel (fun x y : M ↦
      Structure.RelMap (leSymb : Language.order.Relations 2) ![x, y]) := Classical.decRel _
  Language.linearOrderOfModels Language.order M

private lemma orderedStructure_linearOrderOfOrderModel (M : Type*) [Language.order.Structure M]
    [M ⊨ Language.order.linearOrderTheory] :
    @Language.OrderedStructure Language.order M _ (linearOrderOfOrderModel M).toLE _ := by
  let : LE M := Language.order.leOfStructure M
  let : DecidableRel (fun x y : M ↦
      Structure.RelMap (leSymb : Language.order.Relations 2) ![x, y]) := Classical.decRel _
  let : LinearOrder M := Language.linearOrderOfModels Language.order M
  exact inferInstance

/-! ### 1. Continuum Non-Categoricity via `ℝ ×ₗ ℚ` -/

/-- The lexicographic product `ℝ ×ₗ ℚ` models `Language.order.dlo`. -/
theorem realLexRat_models_dlo :
    @Theory.Model Language.order (ℝ ×ₗ ℚ)
      (Language.orderStructure (ℝ ×ₗ ℚ)) Language.order.dlo := by
  let : Language.order.Structure (ℝ ×ₗ ℚ) := Language.orderStructure (ℝ ×ₗ ℚ)
  have : Language.order.OrderedStructure (ℝ ×ₗ ℚ) := orderedStructure_of_orderStructure (ℝ ×ₗ ℚ)
  exact Language.model_dlo (M := ℝ ×ₗ ℚ)

/-- `ℝ ×ₗ ℚ` has continuum cardinality `𝔠 = 2 ^ ℵ₀`. -/
theorem card_realLexRat : (#(ℝ ×ₗ ℚ) : Cardinal.{0}) = Cardinal.continuum := by
  rw [Cardinal.mk_congr toLex.symm, Cardinal.mk_prod, Cardinal.mk_real, Cardinal.mkRat,
    Cardinal.lift_id, Cardinal.lift_id, Cardinal.continuum_mul_aleph0]

/-- `ℝ` and `ℝ ×ₗ ℚ` are not order-isomorphic because Dedekind cuts over `ℝ` fail in the `ℚ`
fibers of `ℝ ×ₗ ℚ`. -/
theorem not_nonempty_orderIso_real_realLexRat : ¬ Nonempty (ℝ ≃o (ℝ ×ₗ ℚ)) := by
  rintro ⟨e⟩
  let S : Set ℝ := e ⁻¹' {x : ℝ ×ₗ ℚ | (ofLex x).1 < 0}
  have hSne : S.Nonempty := ⟨e.symm (toLex (-1, 0)), by simp [S]⟩
  have hSbdd : BddAbove S := by
    refine ⟨e.symm (toLex (0, 0)), fun y hy ↦ ?_⟩
    have hlt : e y < toLex (0, 0) := by
      rw [← toLex_ofLex (e y)]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by simpa [S] using hy))
    exact e.le_symm_apply.mpr hlt.le
  obtain ⟨s, hsLUB⟩ := Real.exists_isLUB hSne hSbdd
  rcases lt_or_ge (ofLex (e s)).1 0 with hlt | hge
  · let x' : ℝ ×ₗ ℚ := toLex ((ofLex (e s)).1, (ofLex (e s)).2 + 1)
    have hex' : e s < x' := by
      rw [← toLex_ofLex (e s)]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, lt_add_one _⟩)
    have hsx' : s < e.symm x' := e.lt_symm_apply.mpr hex'
    have hx'S : e.symm x' ∈ S := by
      simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, OrderIso.apply_symm_apply,
        ofLex_toLex, x']
      exact hlt
    exact not_le_of_gt hsx' (hsLUB.1 hx'S)
  · let x' : ℝ ×ₗ ℚ := toLex ((ofLex (e s)).1, (ofLex (e s)).2 - 1)
    have hx'e : x' < e s := by
      rw [← toLex_ofLex (e s)]
      exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, sub_one_lt _⟩)
    have hx's : e.symm x' < s := e.symm_apply_lt.mpr hx'e
    have hx'ub : e.symm x' ∈ upperBounds S := by
      intro y hy
      have hyx' : e y < x' := by
        rw [← toLex_ofLex (e y)]
        exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (lt_of_lt_of_le (by simpa [S] using hy) hge))
      exact (e.lt_symm_apply.mpr hyx').le
    exact not_le_of_gt hx's (hsLUB.2 hx'ub)

/-- `(ℝ, ≤)` and `(ℝ ×ₗ ℚ, ≤)` are not isomorphic as `Language.order`-structures. -/
theorem not_nonempty_equiv_real_realLexRat :
    ¬ Nonempty (@Language.Equiv Language.order ℝ (ℝ ×ₗ ℚ)
      (Language.orderStructure ℝ) (Language.orderStructure (ℝ ×ₗ ℚ))) := by
  let : Language.order.Structure ℝ := Language.orderStructure ℝ
  let : Language.order.Structure (ℝ ×ₗ ℚ) := Language.orderStructure (ℝ ×ₗ ℚ)
  have : Language.order.OrderedStructure ℝ := orderedStructure_of_orderStructure ℝ
  have : Language.order.OrderedStructure (ℝ ×ₗ ℚ) := orderedStructure_of_orderStructure (ℝ ×ₗ ℚ)
  let : OrderIsoClass (ℝ ≃[Language.order] (ℝ ×ₗ ℚ)) ℝ (ℝ ×ₗ ℚ) :=
    StrongHomClass.toOrderIsoClass Language.order ℝ (ℝ ×ₗ ℚ) (ℝ ≃[Language.order] (ℝ ×ₗ ℚ))
  rintro ⟨f⟩
  exact not_nonempty_orderIso_real_realLexRat ⟨(f : ℝ ≃o (ℝ ×ₗ ℚ))⟩

/-- `Language.order.dlo` is not categorical in continuum cardinality `2 ^ ℵ₀`. -/
theorem not_continuum_categorical_dlo :
    ¬ (2 ^ ℵ₀ : Cardinal.{0}).Categorical Language.order.dlo := by
  intro hcat
  let : Language.order.Structure ℝ := Language.orderStructure ℝ
  let : Language.order.Structure (ℝ ×ₗ ℚ) := Language.orderStructure (ℝ ×ₗ ℚ)
  have : ℝ ⊨ Language.order.dlo := Real.model_dlo_order
  have : (ℝ ×ₗ ℚ) ⊨ Language.order.dlo := realLexRat_models_dlo
  exact not_nonempty_equiv_real_realLexRat
    (hcat ⟨ℝ⟩ ⟨ℝ ×ₗ ℚ⟩ Cardinal.mk_real card_realLexRat)

/-- `Language.order.dlo` is not categorical across all infinite cardinals `κ ≥ ℵ₀`. -/
theorem not_forall_categorical_dlo :
    ¬ ∀ κ : Cardinal.{0},
        ℵ₀ ≤ κ → Language.order.card ≤ κ → κ.Categorical Language.order.dlo := by
  intro htot
  refine not_continuum_categorical_dlo (htot (2 ^ ℵ₀) Cardinal.aleph0_le_continuum ?_)
  rw [Language.order.card_eq_one]
  exact one_le_two.trans (Cardinal.nat_lt_continuum 2).le

/-! ### 2. Automorphism Orbits, Isolated Types, Saturation, and Ryll–Nardzewski Theory -/

/-- In a countable nonempty model `M` of `Language.order.dlo`, two `n`-tuples lie in the same
`Aut(M)`-orbit if and only if they have the same quantifier-free order type. -/
theorem exists_aut_comp_eq_iff_le_dlo
    (M : Type w₁) [Language.order.Structure M] [Countable M] [Nonempty M]
    [M ⊨ Language.order.dlo] {n : ℕ} (a b : Fin n → M) :
    (∃ σ : M ≃[Language.order] M, σ ∘ a = b) ↔
      ∀ i j : Fin n,
        @LE.le M (Language.order.leOfStructure M) (a i) (a j) ↔
          @LE.le M (Language.order.leOfStructure M) (b i) (b j) := by
  classical
  let : LinearOrder M := linearOrderOfOrderModel M
  have : Language.order.OrderedStructure M := orderedStructure_linearOrderOfOrderModel M
  constructor
  · rintro ⟨σ, hσ⟩ i j
    let : OrderIsoClass (M ≃[Language.order] M) M M :=
      StrongHomClass.toOrderIsoClass Language.order M M (M ≃[Language.order] M)
    have hi : σ (a i) = b i := congrFun hσ i
    have hj : σ (a j) = b j := congrFun hσ j
    change a i ≤ a j ↔ b i ≤ b j
    rw [← hi, ← hj]
    exact (map_le_map_iff σ).symm
  · intro hord
    have : DenselyOrdered M := Language.denselyOrdered_of_dlo Language.order M
    have : NoTopOrder M := Language.noTopOrder_of_dlo Language.order M
    have : NoBotOrder M := Language.noBotOrder_of_dlo Language.order M
    have : NoMaxOrder M := NoTopOrder.to_noMaxOrder M
    have : NoMinOrder M := NoBotOrder.to_noMinOrder M
    let S : Set (Language.order.FGEquiv M M) := Set.univ
    have hforth : ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.dom ∧ f ≤ g := fun f _ m ↦
      let ⟨g, hm, hfg⟩ := Language.dlo_isExtensionPair M M f m
      ⟨g, Set.mem_univ _, hm, hfg⟩
    have hback : ∀ f ∈ S, ∀ m : M, ∃ g ∈ S, m ∈ g.1.cod ∧ f ≤ g := fun f _ m ↦
      let ⟨g, hm, hfg⟩ := Language.isExtensionPair_iff_cod.mp (Language.dlo_isExtensionPair M M) f m
      ⟨g, Set.mem_univ _, hm, hfg⟩
    let A := Substructure.closure Language.order (Set.range a)
    let B := Substructure.closure Language.order (Set.range b)
    have hA_eq := Substructure.mem_closure_iff_of_isRelational (L := Language.order) (Set.range a)
    have hB_eq := Substructure.mem_closure_iff_of_isRelational (L := Language.order) (Set.range b)
    have hmap_wd : ∀ x : A, ∃ y : B, ∀ i : Fin n, a i = x.1 → b i = y.1 := fun ⟨x, hx⟩ ↦ by
      obtain ⟨i, hi⟩ := (hA_eq x).mp hx
      refine ⟨⟨b i, (hB_eq (b i)).mpr ⟨i, rfl⟩⟩, fun j hj ↦ ?_⟩
      exact le_antisymm ((hord j i).mp (by rw [hj, hi])) ((hord i j).mp (by rw [hj, hi]))
    have hinv_wd : ∀ y : B, ∃ x : A, ∀ i : Fin n, b i = y.1 → a i = x.1 := fun ⟨y, hy⟩ ↦ by
      obtain ⟨i, hi⟩ := (hB_eq y).mp hy
      refine ⟨⟨a i, (hA_eq (a i)).mpr ⟨i, rfl⟩⟩, fun j hj ↦ ?_⟩
      exact le_antisymm ((hord j i).mpr (by rw [hj, hi])) ((hord i j).mpr (by rw [hj, hi]))
    let eEquiv : A ≃ B :=
      { toFun := fun x ↦ (hmap_wd x).choose
        invFun := fun y ↦ (hinv_wd y).choose
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
          obtain ⟨i, hi⟩ := (hA_eq x).mp hx
          exact ((hinv_wd (hmap_wd ⟨x, hx⟩).choose).choose_spec i
            ((hmap_wd ⟨x, hx⟩).choose_spec i hi)).symm.trans hi
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
          obtain ⟨i, hi⟩ := (hB_eq y).mp hy
          exact ((hmap_wd (hinv_wd ⟨y, hy⟩).choose).choose_spec i
            ((hinv_wd ⟨y, hy⟩).choose_spec i hi)).symm.trans hi }
    have he_ai : ∀ i : Fin n, (eEquiv ⟨a i, (hA_eq (a i)).mpr ⟨i, rfl⟩⟩ : M) = b i := fun i ↦
      ((hmap_wd ⟨a i, (hA_eq (a i)).mpr ⟨i, rfl⟩⟩).choose_spec i rfl).symm
    let pe : A ≃[Language.order] B :=
      { toEquiv := eEquiv
        map_fun' := fun f _ ↦ Empty.elim f
        map_rel' := @fun k R x ↦ by
          rcases R with ⟨⟩
          obtain ⟨i, hi⟩ := (hA_eq (x 0)).mp (x 0).2
          obtain ⟨j, hj⟩ := (hA_eq (x 1)).mp (x 1).2
          have h0 : (eEquiv (x 0) : M) = b i := by
            rw [show x 0 = ⟨a i, (hA_eq (a i)).mpr ⟨i, rfl⟩⟩ from Subtype.ext hi.symm, he_ai]
          have h1 : (eEquiv (x 1) : M) = b j := by
            rw [show x 1 = ⟨a j, (hA_eq (a j)).mpr ⟨j, rfl⟩⟩ from Subtype.ext hj.symm, he_ai]
          change Structure.RelMap (leSymb : Language.order.Relations 2)
              (fun r ↦ (eEquiv (x r) : M)) ↔
            Structure.RelMap (leSymb : Language.order.Relations 2) (fun r ↦ (x r : M))
          rw [show (fun r : Fin 2 ↦ (eEquiv (x r) : M)) = ![b i, b j] by
                ext r; fin_cases r <;> simp [h0, h1],
              show (fun r : Fin 2 ↦ (x r : M)) = ![a i, a j] by
                ext r; fin_cases r <;> simp [hi, hj],
              relMap_leSymb, relMap_leSymb]
          exact (hord i j).symm }
    let g₀ : Language.order.FGEquiv M M :=
      ⟨⟨A, B, pe⟩, Substructure.fg_closure (Set.finite_range a)⟩
    obtain ⟨σ, hle⟩ := TauCeti.exists_le_equiv_of_cg hforth hback (Set.mem_univ g₀)
      (Structure.cg_of_countable : Structure.CG Language.order M)
      (Structure.cg_of_countable : Structure.CG Language.order M)
    exact ⟨σ, funext fun i ↦ (Language.PartialEquiv.toEquiv_apply_of_le hle
      ((hA_eq (a i)).mpr ⟨i, rfl⟩)).trans (he_ai i)⟩

/-- Every countable nonempty model `M` of `Language.order.dlo` has finitely many `Aut(M)`-orbits
on `M^n` for all `n : ℕ`. -/
theorem finite_tupleOrbitSetoid_of_dlo
    (M : Type w₁) [Language.order.Structure M] [Countable M] [Nonempty M]
    [M ⊨ Language.order.dlo] (n : ℕ) :
    Finite (Quotient (tupleOrbitSetoid Language.order M n)) := by
  classical
  let : LinearOrder M := linearOrderOfOrderModel M
  have : Language.order.OrderedStructure M := orderedStructure_linearOrderOfOrderModel M
  let desc : (Fin n → Fin n → Bool) → Quotient (tupleOrbitSetoid Language.order M n) :=
    fun mat ↦ if h : ∃ a : Fin n → M, ∀ i j : Fin n, decide (a i ≤ a j) = mat i j then
      Quotient.mk (tupleOrbitSetoid Language.order M n) h.choose
    else
      Quotient.mk (tupleOrbitSetoid Language.order M n) (fun _ ↦ Classical.arbitrary M)
  refine Finite.of_surjective desc fun q ↦ ?_
  refine Quotient.inductionOn q fun a ↦ ?_
  let mat : Fin n → Fin n → Bool := fun i j ↦ decide (a i ≤ a j)
  have hex : ∃ a' : Fin n → M, ∀ i j : Fin n, decide (a' i ≤ a' j) = mat i j :=
    ⟨a, fun _ _ ↦ rfl⟩
  refine ⟨mat, ?_⟩
  dsimp only [desc]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  apply Quotient.sound
  refine tupleOrbitSetoid_rel_iff.mpr
    ((exists_aut_comp_eq_iff_le_dlo M hex.choose a).mpr ?_)
  intro i j
  have hh := hex.choose_spec i j
  simp only [mat, decide_eq_decide] at hh
  exact hh

/-- `(ℚ, ≤)` has finitely many `n`-tuple automorphism orbits for every `n : ℕ`. -/
theorem finite_tupleOrbitSetoid_rat (n : ℕ) :
    Finite (Quotient (@tupleOrbitSetoid Language.order ℚ
      (Language.orderStructure ℚ) n)) := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := orderedStructure_of_orderStructure ℚ
  have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
  exact finite_tupleOrbitSetoid_of_dlo ℚ n

private def dloToFinSentence {n : ℕ} (φ : Language.order.BoundedFormula Empty n) :
    Language.order[[Fin n]].Sentence :=
  Formula.equivSentence (φ.toFormula.relabel (Sum.elim Empty.elim id))

private def dloToBoundedFormulaFin {n : ℕ} (σ : Language.order[[Fin n]].Sentence) :
    Language.order.BoundedFormula Empty n :=
  BoundedFormula.relabel Sum.inr (Formula.equivSentence.symm σ)

private lemma dlo_mem_typeOf_toFinSentence {M : Type w} [Language.order.Structure M]
    [Nonempty M] [M ⊨ Language.order.dlo] {n : ℕ}
    (φ : Language.order.BoundedFormula Empty n) (a : Fin n → M) :
    dloToFinSentence φ ∈ Language.order.dlo.typeOf a ↔ φ.Realize Empty.elim a := by
  rw [Theory.CompleteType.mem_typeOf, dloToFinSentence, Equiv.symm_apply_apply,
    Formula.realize_relabel, BoundedFormula.realize_toFormula]
  exact iff_of_eq (congrArg₂ φ.Realize (funext fun x ↦ x.elim) rfl)

private lemma dlo_realize_toBoundedFormulaFin {M : Type w} [Language.order.Structure M]
    [Nonempty M] [M ⊨ Language.order.dlo] {n : ℕ}
    (σ : Language.order[[Fin n]].Sentence) (a : Fin n → M) :
    (dloToBoundedFormulaFin σ).Realize Empty.elim a ↔ σ ∈ Language.order.dlo.typeOf a := by
  rw [Theory.CompleteType.mem_typeOf, dloToBoundedFormulaFin, BoundedFormula.realize_relabel]
  simp only [Formula.Realize]
  have h1 : Sum.elim Empty.elim (a ∘ Fin.castAdd 0) ∘ Sum.inr = a :=
    funext fun i ↦ congrArg a (Fin.ext rfl)
  have h2 : a ∘ Fin.natAdd n = default := funext fun i ↦ Fin.elim0 i
  rw [h1, h2]

private lemma dlo_foldr_inf_mem {α : Type*} (p : Language.order.dlo.CompleteType α)
    (l : List (Language.order[[α]].Sentence)) :
    l.foldr (· ⊓ ·) ⊤ ∈ p ↔ ∀ τ ∈ l, τ ∈ p := by
  obtain ⟨M, a, rfl⟩ := Language.order.dlo.exists_modelType_is_realized_in p
  let : (constantsOn α).Structure M := constantsOn.structure a
  have hmem : ∀ ξ : Language.order[[α]].Sentence,
      ξ ∈ Language.order.dlo.typeOf a ↔ M ⊨ ξ := fun ξ ↦ by
    rw [Theory.CompleteType.mem_typeOf]
    have h := Formula.realize_equivSentence (L := Language.order) M (Formula.equivSentence.symm ξ)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  induction l with
  | nil => simp [hmem, Sentence.Realize]
  | cons b t ih =>
      rw [List.foldr_cons, hmem]
      change BoundedFormula.Realize (b ⊓ t.foldr (· ⊓ ·) ⊤) default default ↔ _
      rw [BoundedFormula.realize_inf]
      change (M ⊨ b ∧ M ⊨ t.foldr (· ⊓ ·) ⊤) ↔ _
      simp only [← hmem, ih, List.mem_cons, forall_eq_or_imp]

private lemma dlo_completeType_sep {n : ℕ} {p q : Language.order.dlo.CompleteType (Fin n)}
    (hne : q ≠ p) :
    ∃ τ : Language.order[[Fin n]].Sentence,
      p ∈ Language.order.dlo.typesWith τ ∧ q ∉ Language.order.dlo.typesWith τ := by
  rw [ne_eq, SetLike.ext_iff, not_forall] at hne
  obtain ⟨τ, hτ⟩ := hne
  by_cases hp : τ ∈ p
  · exact ⟨τ, hp, fun hq ↦ hτ ⟨fun _ ↦ hp, fun _ ↦ hq⟩⟩
  · refine ⟨∼τ, (p.not_mem_iff τ).mpr hp, fun hq ↦ hτ ?_⟩
    have hq' := (q.not_mem_iff τ).mp hq
    exact ⟨fun hqt ↦ False.elim (hq' hqt), fun hpt ↦ False.elim (hp hpt)⟩

private lemma dlo_completeType_sep_finset {n : ℕ} (p : Language.order.dlo.CompleteType (Fin n))
    (S : Finset (Language.order.dlo.CompleteType (Fin n))) (hpS : p ∉ S) :
    ∃ φ : Language.order[[Fin n]].Sentence,
      p ∈ Language.order.dlo.typesWith φ ∧ ∀ q ∈ S, q ∉ Language.order.dlo.typesWith φ := by
  classical
  let sepSen : Language.order.dlo.CompleteType (Fin n) → Language.order[[Fin n]].Sentence :=
    fun q ↦ if h : q ≠ p then (dlo_completeType_sep h).choose else ⊤
  let φ : Language.order[[Fin n]].Sentence := (S.image sepSen).toList.foldr (· ⊓ ·) ⊤
  refine ⟨φ, ?_, fun q hqS hqφ ↦ ?_⟩
  · change φ ∈ p
    rw [dlo_foldr_inf_mem]
    intro τ hτ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp hτ)
    have hqp : q ≠ p := fun h ↦ hpS (h ▸ hq)
    dsimp only [sepSen]
    rw [dite_eq_left_of_eq_true (eq_true hqp)]
    exact (dlo_completeType_sep hqp).choose_spec.1
  · have hqp : q ≠ p := fun h ↦ hpS (h ▸ hqS)
    have hall := (dlo_foldr_inf_mem q _).mp hqφ
    have hq_sep : sepSen q ∈ q :=
      hall _ (Finset.mem_toList.mpr (Finset.mem_image_of_mem sepSen hqS))
    dsimp only [sepSen] at hq_sep
    rw [dite_eq_left_of_eq_true (eq_true hqp)] at hq_sep
    exact (dlo_completeType_sep hqp).choose_spec.2 hq_sep

/-- The Stone space `Language.order.dlo.CompleteType (Fin n)` of complete `n`-types over `DLO` is
finite for every `n : ℕ`. -/
theorem finite_completeType_dlo (n : ℕ) :
    Finite (Language.order.dlo.CompleteType (Fin n)) := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  have : Language.order.OrderedStructure ℚ := orderedStructure_of_orderStructure ℚ
  have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
  let desc : Quotient (tupleOrbitSetoid Language.order ℚ n) →
      Language.order.dlo.CompleteType (Fin n) :=
    Quotient.lift (fun a ↦ Language.order.dlo.typeOf a) fun a b h ↦ by
      obtain ⟨σ, hσ⟩ := tupleOrbitSetoid_rel_iff.mp h
      refine SetLike.ext fun τ ↦ ?_
      rw [Theory.CompleteType.mem_typeOf, Theory.CompleteType.mem_typeOf]
      simp [← hσ]
  have : Finite (Quotient (tupleOrbitSetoid Language.order ℚ n)) :=
    finite_tupleOrbitSetoid_of_dlo ℚ n
  refine Finite.of_surjective desc fun p ↦ ?_
  have hrange_fin : (Set.range (fun a : Fin n → ℚ ↦ Language.order.dlo.typeOf a)).Finite := by
    have hrange_eq : Set.range (fun a : Fin n → ℚ ↦ Language.order.dlo.typeOf a) =
        Set.range desc := by
      ext q
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨Quotient.mk _ a, ha⟩,
        fun ⟨x, hx⟩ ↦ Quotient.inductionOn x (fun a ha ↦ ⟨a, ha⟩) hx⟩
    rw [hrange_eq]
    exact Set.finite_range desc
  have hdense : Dense (Set.range (fun a : Fin n → ℚ ↦ Language.order.dlo.typeOf a)) := by
    rw [CompleteType.isTopologicalBasis_range_typesWith.dense_iff]
    rintro U ⟨σ, rfl⟩ ⟨r, hr⟩
    let φ : Language.order.BoundedFormula Empty n := dloToBoundedFormulaFin σ
    obtain ⟨P, b, rfl⟩ := Language.order.dlo.exists_modelType_is_realized_in r
    have hPb : φ.Realize Empty.elim b := (dlo_realize_toBoundedFormulaFin σ b).mpr hr
    have hPφ : P ⊨ φ.exs := by
      rw [Sentence.Realize, BoundedFormula.realize_exs]
      exact ⟨b, by convert hPb⟩
    have hQφ : ℚ ⊨ φ.exs :=
      (Language.dlo_isComplete.models_elementarily_equivalent P ℚ).realize_sentence φ.exs |>.mp hPφ
    obtain ⟨a, ha⟩ : ∃ a : Fin n → ℚ, φ.Realize Empty.elim a := by
      rw [Sentence.Realize, BoundedFormula.realize_exs] at hQφ
      obtain ⟨a, ha⟩ := hQφ
      exact ⟨a, by convert ha⟩
    exact ⟨Language.order.dlo.typeOf a, (dlo_realize_toBoundedFormulaFin σ a).mp ha, ⟨a, rfl⟩⟩
  by_contra hp_nmem
  have hp_nmem_range : p ∉ Set.range (fun a : Fin n → ℚ ↦ Language.order.dlo.typeOf a) :=
    fun ⟨a, ha⟩ ↦ hp_nmem ⟨Quotient.mk _ a, ha⟩
  obtain ⟨φ, hp_mem, hsep⟩ := dlo_completeType_sep_finset p hrange_fin.toFinset
    (by simpa [hrange_fin.mem_toFinset] using hp_nmem_range)
  obtain ⟨q, hq_mem, hq_range⟩ :=
    hdense.inter_open_nonempty _ (CompleteType.isOpen_typesWith φ) ⟨p, hp_mem⟩
  exact hsep q (hrange_fin.mem_toFinset.mpr hq_range) hq_mem

/-- Every complete `n`-type over `Language.order.dlo` is isolated in the Stone topology. -/
theorem exists_typesWith_eq_singleton_dlo
    {n : ℕ} (p : Language.order.dlo.CompleteType (Fin n)) :
    ∃ φ : Language.order[[Fin n]].Sentence, Language.order.dlo.typesWith φ = {p} := by
  have : Finite (Language.order.dlo.CompleteType (Fin n)) := finite_completeType_dlo n
  classical
  let : Fintype (Language.order.dlo.CompleteType (Fin n)) := Fintype.ofFinite _
  obtain ⟨φ, hp_mem, hsep⟩ := dlo_completeType_sep_finset p (Finset.univ.erase p)
    (Finset.notMem_erase p Finset.univ)
  exact ⟨φ, Set.Subset.antisymm (fun r hr ↦ by_contra fun hne ↦
      hsep r (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩) hr)
    (Set.singleton_subset_iff.mpr hp_mem)⟩

/-- Every nonempty model `M` of `Language.order.dlo` is an atomic model: every tuple `a : Fin n → M`
realizes a `DLO`-principal formula `θ`. -/
theorem exists_principal_formula_of_dlo
    (M : Type w₁) [Language.order.Structure M] [Nonempty M] [M ⊨ Language.order.dlo]
    (n : ℕ) (a : Fin n → M) :
    ∃ θ : Language.order.BoundedFormula Empty n,
      ((insert θ.exs Language.order.dlo).IsSatisfiable ∧
        ∀ ψ : Language.order.BoundedFormula Empty n,
          Language.order.dlo ⊨ᵇ (θ.imp ψ).alls ∨
            Language.order.dlo ⊨ᵇ (θ.imp ψ.not).alls) ∧
        θ.Realize Empty.elim a := by
  let p := Language.order.dlo.typeOf a
  obtain ⟨σ, hσ⟩ := exists_typesWith_eq_singleton_dlo p
  let θ := dloToBoundedFormulaFin σ
  have hpσ : σ ∈ p := show p ∈ Language.order.dlo.typesWith σ by
    rw [hσ]
    exact Set.mem_singleton p
  have haθ : θ.Realize Empty.elim a := (dlo_realize_toBoundedFormulaFin σ a).mpr hpσ
  refine ⟨θ, ⟨?_, fun ψ ↦ ?_⟩, haθ⟩
  · have hM_ex : M ⊨ θ.exs := BoundedFormula.realize_exs.mpr ⟨a, by convert haθ⟩
    have : M ⊨ insert θ.exs Language.order.dlo :=
      Theory.model_insert_iff.mpr ⟨hM_ex, inferInstance⟩
    exact Theory.Model.isSatisfiable M
  · have htype : ∀ (N : Language.order.dlo.ModelType) (b : Fin n → N),
        θ.Realize Empty.elim b → Language.order.dlo.typeOf b = p := fun N b hb ↦
      Set.mem_singleton_iff.mp (hσ ▸ (dlo_realize_toBoundedFormulaFin σ b).mp hb)
    by_cases hψ : dloToFinSentence ψ ∈ p
    · refine Or.inl (Theory.models_sentence_iff.mpr fun N ↦ ?_)
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
        BoundedFormula.realize_alls]
      intro b
      rw [BoundedFormula.realize_imp]
      exact fun hb ↦ (dlo_mem_typeOf_toFinSentence ψ b).mp (htype N b hb ▸ hψ)
    · refine Or.inr (Theory.models_sentence_iff.mpr fun N ↦ ?_)
      rw [Sentence.Realize, Subsingleton.elim (default : Empty → N) Empty.elim,
        BoundedFormula.realize_alls]
      intro b
      rw [BoundedFormula.realize_imp, BoundedFormula.realize_not]
      exact fun hb hψb ↦ hψ (htype N b hb ▸ (dlo_mem_typeOf_toFinSentence ψ b).mpr hψb)

/-- Every nonempty model `M` of `Language.order.dlo` is `ℵ₀`-saturated. -/
theorem isLambdaSaturated_aleph0_of_dlo
    (M : Type w₁) [Language.order.Structure M] [Nonempty M] [M ⊨ Language.order.dlo] :
    Language.order.IsLambdaSaturated M ℵ₀ := by
  classical
  let : LinearOrder M := linearOrderOfOrderModel M
  have : Language.order.OrderedStructure M := orderedStructure_linearOrderOfOrderModel M
  have : DenselyOrdered M := Language.denselyOrdered_of_dlo Language.order M
  have : NoTopOrder M := Language.noTopOrder_of_dlo Language.order M
  have : NoBotOrder M := Language.noBotOrder_of_dlo Language.order M
  have : NoMaxOrder M := NoTopOrder.to_noMaxOrder M
  have : NoMinOrder M := NoBotOrder.to_noMinOrder M
  rw [Language.isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples]
  intro N _ I hI a b hab d
  have : Nonempty N := ⟨d⟩
  have : Finite I := Cardinal.lt_aleph0_iff_finite.mp hI
  cases nonempty_fintype I
  have hMN : M ≅[Language.order] N := Language.elementarilyEquivalent_iff.mpr fun σ ↦ by
    have h := Language.elementarilyEquivalentOnTuples_iff.mp hab (σ.relabel Empty.elim)
    rw [Formula.realize_relabel, Formula.realize_relabel] at h
    simpa [Sentence.Realize, Subsingleton.elim (a ∘ Empty.elim) default,
      Subsingleton.elim (b ∘ Empty.elim) default] using h
  have : N ⊨ Language.order.dlo := hMN.theory_model
  let : LinearOrder N := linearOrderOfOrderModel N
  have : Language.order.OrderedStructure N := orderedStructure_linearOrderOfOrderModel N
  have hord_ab : ∀ i j : I, a i ≤ a j ↔ b i ≤ b j := fun i j ↦ by
    let φ : Language.order.Formula I :=
      (Term.var (Sum.inl i) : Language.order.Term (I ⊕ Fin 0)).le (Term.var (Sum.inl j))
    have hφ := Language.elementarilyEquivalentOnTuples_iff.mp hab φ
    simp only [Formula.Realize, φ, Term.realize_le, Term.realize_var, Sum.elim_inl] at hφ
    exact hφ
  -- Step 1: Realize the finite cut of `d` relative to `b` by some `c : M` relative to `a`.
  obtain ⟨c, hc_ord⟩ : ∃ c : M, ∀ i : I, (b i ≤ d ↔ a i ≤ c) ∧ (d ≤ b i ↔ c ≤ a i) := by
    let L : Finset M := Finset.univ.image a |>.filter fun x ↦ ∃ i : I, a i = x ∧ b i < d
    let U : Finset M := Finset.univ.image a |>.filter fun x ↦ ∃ i : I, a i = x ∧ d < b i
    by_cases hEq : ∃ i : I, b i = d
    · obtain ⟨i₀, hi₀⟩ := hEq
      exact ⟨a i₀, fun i ↦ ⟨by rw [← hi₀, hord_ab i i₀], by rw [← hi₀, hord_ab i₀ i]⟩⟩
    · have hLU : ∀ x ∈ L, ∀ y ∈ U, x < y := by
        intro x hx y hy
        simp only [L, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
        simp only [U, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hy
        obtain ⟨_, ⟨i, rfl, hbi⟩⟩ := hx
        obtain ⟨_, ⟨j, rfl, hbj⟩⟩ := hy
        exact lt_of_not_ge fun hji ↦ not_le_of_gt (hbi.trans hbj) ((hord_ab j i).mp hji)
      obtain ⟨c, hcL, hcU⟩ : ∃ c : M, (∀ x ∈ L, x < c) ∧ (∀ y ∈ U, c < y) := by
        by_cases hLne : L.Nonempty
        · by_cases hUne : U.Nonempty
          · obtain ⟨c, hc₁, hc₂⟩ := exists_between
              (hLU _ (Finset.max'_mem L hLne) _ (Finset.min'_mem U hUne))
            exact ⟨c, fun x hx ↦ lt_of_le_of_lt (Finset.le_max' L x hx) hc₁,
              fun y hy ↦ lt_of_lt_of_le hc₂ (Finset.min'_le U y hy)⟩
          · obtain ⟨c, hc⟩ := exists_gt (L.max' hLne)
            exact ⟨c, fun x hx ↦ lt_of_le_of_lt (Finset.le_max' L x hx) hc,
              fun y hy ↦ (hUne ⟨y, hy⟩).elim⟩
        · by_cases hUne : U.Nonempty
          · obtain ⟨c, hc⟩ := exists_lt (U.min' hUne)
            exact ⟨c, fun x hx ↦ (hLne ⟨x, hx⟩).elim,
              fun y hy ↦ lt_of_lt_of_le hc (Finset.min'_le U y hy)⟩
          · exact ⟨Classical.arbitrary M, fun x hx ↦ (hLne ⟨x, hx⟩).elim,
              fun y hy ↦ (hUne ⟨y, hy⟩).elim⟩
      refine ⟨c, fun i ↦ ?_⟩
      have hne : b i ≠ d := fun h ↦ hEq ⟨i, h⟩
      have hmemL : b i < d → a i ∈ L := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, i, rfl, h⟩
      have hmemU : d < b i → a i ∈ U := fun h ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, i, rfl, h⟩
      have hc_ne : a i ≠ c := fun h ↦ (lt_or_gt_of_ne hne).elim
        (fun hlt ↦ (hcL (a i) (hmemL hlt)).ne h)
        (fun hgt ↦ (hcU (a i) (hmemU hgt)).ne h.symm)
      exact ⟨⟨fun hle ↦ (hcL _ (hmemL (lt_of_le_of_ne hle hne))).le,
          fun hle ↦ (lt_or_gt_of_ne hne).elim le_of_lt
            (fun hdb ↦ absurd ((lt_of_le_of_ne hle hc_ne).trans (hcU _ (hmemU hdb)))
              (lt_irrefl _))⟩,
        ⟨fun hle ↦ (hcU _ (hmemU (lt_of_le_of_ne hle hne.symm))).le,
          fun hle ↦ (lt_or_gt_of_ne hne).elim
            (fun hbd ↦ absurd ((hcL _ (hmemL hbd)).trans (lt_of_le_of_ne hle hc_ne.symm))
              (lt_irrefl _)) le_of_lt⟩⟩
  -- Step 2: Transfer arbitrary formula satisfaction via quantifier elimination for `DLO`.
  refine ⟨c, Language.elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_⟩
  let m := Fintype.card I
  let e : Fin m ≃ I := (Fintype.equivFin I).symm
  let g : I ⊕ Unit → Fin (m + 1) := Sum.elim (fun i ↦ (e.symm i).castSucc) (fun _ ↦ Fin.last m)
  let a' : Fin (m + 1) → M := Fin.snoc (a ∘ e) c
  let b' : Fin (m + 1) → N := Fin.snoc (b ∘ e) d
  have ha' : a' ∘ g = Sum.elim a (fun _ : Unit ↦ c) := by
    ext (i | _) <;> simp [a', g]
  have hb' : b' ∘ g = Sum.elim b (fun _ : Unit ↦ d) := by
    ext (i | _) <;> simp [b', g]
  let ψ : Language.order.Formula (Fin (m + 1)) := φ.relabel g
  obtain ⟨χ, hχ_qf, hχ_iff⟩ := Language.dlo.hasQuantifierElimination.exists_isQF ψ
  have hχ_realize : Formula.Realize χ a' ↔ Formula.Realize χ b' := by
    have h_qf_agree : ∀ {k : ℕ} (θ : Language.order.BoundedFormula (Fin (m + 1)) k)
        (xs : Fin k → M) (ys : Fin k → N), θ.IsQF →
        (∀ i j : Fin k, xs i ≤ xs j ↔ ys i ≤ ys j) →
        (∀ i : Fin (m + 1), ∀ j : Fin k, (a' i ≤ xs j ↔ b' i ≤ ys j) ∧
          (xs j ≤ a' i ↔ ys j ≤ b' i)) →
        (θ.Realize a' xs ↔ θ.Realize b' ys) := by
      intro k θ xs ys hθ
      induction hθ with
      | falsum =>
          intro _ _
          exact Iff.rfl
      | of_isAtomic hAt =>
          intro hxy hax
          have hsum : ∀ p q : Fin (m + 1) ⊕ Fin k,
              Sum.elim a' xs p ≤ Sum.elim a' xs q ↔ Sum.elim b' ys p ≤ Sum.elim b' ys q := by
            intro p q
            rcases p with i | j <;> rcases q with i' | j'
            · exact Fin.lastCases
                (Fin.lastCases (by simp [a', b']) (fun j' ↦ by
                  simpa [a', b'] using (hc_ord (e j')).2.symm) i')
                (fun j ↦ Fin.lastCases (by simpa [a', b'] using (hc_ord (e j)).1.symm)
                  (fun j' ↦ by simpa [a', b'] using hord_ab (e j) (e j')) i') i
            · exact (hax i j').1
            · exact (hax i' j).2
            · exact hxy j j'
          cases hAt with
          | equal t₁ t₂ =>
              rcases t₁ with v₁ | f₁; swap; · exact Empty.elim f₁
              rcases t₂ with v₂ | f₂; swap; · exact Empty.elim f₂
              simp only [BoundedFormula.realize_bdEqual, Term.realize_var]
              exact ⟨fun heq ↦ le_antisymm
                  ((hsum v₁ v₂).mp (le_of_eq heq)) ((hsum v₂ v₁).mp (le_of_eq heq.symm)),
                fun heq ↦ le_antisymm
                  ((hsum v₁ v₂).mpr (le_of_eq heq)) ((hsum v₂ v₁).mpr (le_of_eq heq.symm))⟩
          | rel R ts =>
              rcases R with ⟨⟩
              change Structure.RelMap (leSymb : Language.order.Relations 2)
                  (fun r ↦ (ts r).realize (Sum.elim a' xs)) ↔
                Structure.RelMap (leSymb : Language.order.Relations 2)
                  (fun r ↦ (ts r).realize (Sum.elim b' ys))
              rw [relMap_leSymb, relMap_leSymb]
              rcases ts 0 with v₀ | f₀; swap; · exact Empty.elim f₀
              rcases ts 1 with v₁ | f₁; swap; · exact Empty.elim f₁
              exact hsum v₀ v₁
      | imp _ _ ih₁ ih₂ =>
          intro hxy hax
          simp only [BoundedFormula.realize_imp]
          exact imp_congr (ih₁ hxy hax) (ih₂ hxy hax)
    exact h_qf_agree χ Fin.elim0 Fin.elim0 hχ_qf (fun i ↦ Fin.elim0 i)
      (fun _ j ↦ Fin.elim0 j)
  have hM_iff : Formula.Realize ψ a' ↔ Formula.Realize χ a' :=
    BoundedFormula.realize_iff.mp (hχ_iff.realize_formula M (v := a'))
  have hN_iff : Formula.Realize χ b' ↔ Formula.Realize ψ b' :=
    (BoundedFormula.realize_iff.mp (hχ_iff.realize_formula N (v := b'))).symm
  have hψ : Formula.Realize ψ a' ↔ Formula.Realize ψ b' := hM_iff.trans (hχ_realize.trans hN_iff)
  simpa [ψ, Formula.realize_relabel, ha', hb'] using hψ

/-- The `n`-variable Lindenbaum–Tarski algebra `Language.order.dlo.Lindenbaum (Fin n)` is finite
for every `n : ℕ`. -/
theorem finite_lindenbaum_dlo (n : ℕ) :
    Finite (Language.order.dlo.Lindenbaum (Fin n)) := by
  have : Finite (Language.order.dlo.CompleteType (Fin n)) := finite_completeType_dlo n
  have : Finite (TopologicalSpace.Clopens (Language.order.dlo.CompleteType (Fin n))) :=
    Finite.of_injective (SetLike.coe : TopologicalSpace.Clopens _ → Set _) SetLike.coe_injective
  exact Finite.of_equiv _
    (Theory.Lindenbaum.clopensOrderIso Language.order.dlo (Fin n)).toEquiv.symm

/-- The class of finite linear orders is a Fraïssé class in any universe `w₁`. -/
theorem isFraisse_finite_linearOrder :
    Language.IsFraisse {M : CategoryTheory.Bundled.{w₁} Language.order.Structure |
      Finite M ∧ M ⊨ Language.order.linearOrderTheory} := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  let : Language.order.Structure (ULift.{w₁} ℚ) :=
    (@Equiv.ulift.{w₁} ℚ).symm.inducedStructure
  let e : ℚ ≃[Language.order] ULift.{w₁} ℚ :=
    (@Equiv.ulift.{w₁} ℚ).symm.inducedStructureEquiv
  have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
  have : (ULift.{w₁} ℚ) ⊨ Language.order.dlo :=
    (e.toElementaryEmbedding.theory_model_iff _).mp inferInstance
  exact (Language.isFraisseLimit_of_countable_nonempty_dlo (ULift.{w₁} ℚ)).isFraisse

/-- **Ryll–Nardzewski Equivalences for `DLO`**: eight-way equivalence between `ℵ₀`-categoricity,
finiteness of `CompleteType (Fin n)`, Stone isolation of all complete `n`-types, finiteness of
`Lindenbaum (Fin n)`, atomicity of countable nonempty models, `ℵ₀`-saturation of countable nonempty
models, and finiteness of `n`-tuple `Aut(M)`-orbit spaces. -/
theorem ryllNardzewski_tfae_dlo :
    List.TFAE [
      (ℵ₀ : Cardinal.{w₁}).Categorical Language.order.dlo,
      ∀ n : ℕ, Finite (Language.order.dlo.CompleteType (Fin n)),
      ∀ (n : ℕ) (p : Language.order.dlo.CompleteType (Fin n)),
        ∃ φ : Language.order[[Fin n]].Sentence, Language.order.dlo.typesWith φ = {p},
      ∀ n : ℕ, Finite (Language.order.dlo.Lindenbaum (Fin n)),
      ∀ (M : Type w₂) [Language.order.Structure M] [Countable M] [Nonempty M]
        [M ⊨ Language.order.dlo] (n : ℕ) (a : Fin n → M),
          ∃ θ : Language.order.BoundedFormula Empty n,
            ((insert θ.exs Language.order.dlo).IsSatisfiable ∧
              ∀ ψ : Language.order.BoundedFormula Empty n,
                Language.order.dlo ⊨ᵇ (θ.imp ψ).alls ∨
                  Language.order.dlo ⊨ᵇ (θ.imp ψ.not).alls) ∧
              θ.Realize Empty.elim a,
      ∀ (M : Type w₂) [Language.order.Structure M] [Countable M] [Nonempty M]
        [M ⊨ Language.order.dlo], Language.order.IsLambdaSaturated M ℵ₀,
      ∃ (M : Type w₂) (_ : Language.order.Structure M),
        Countable M ∧ Nonempty M ∧ M ⊨ Language.order.dlo ∧
          ∀ n : ℕ, Finite (Quotient (tupleOrbitSetoid Language.order M n)),
      ∀ (M : Type w₂) [Language.order.Structure M] [Countable M] [Nonempty M]
        [M ⊨ Language.order.dlo] (n : ℕ),
        Finite (Quotient (tupleOrbitSetoid Language.order M n))] := by
  tfae_have 1 → 2 := fun _ ↦ finite_completeType_dlo
  tfae_have 2 → 3 := fun _ _ p ↦ exists_typesWith_eq_singleton_dlo p
  tfae_have 3 → 4 := fun _ ↦ finite_lindenbaum_dlo
  tfae_have 4 → 5 := fun _ M _ _ _ _ ↦ exists_principal_formula_of_dlo M
  tfae_have 5 → 6 := fun _ M _ _ _ _ ↦ isLambdaSaturated_aleph0_of_dlo M
  tfae_have 6 → 8 := fun _ M _ _ _ _ ↦ finite_tupleOrbitSetoid_of_dlo M
  tfae_have 8 → 7 := by
    intro hOrb
    let : Language.order.Structure ℚ := Language.orderStructure ℚ
    let : Language.order.Structure (ULift.{w₂} ℚ) :=
      (@Equiv.ulift.{w₂} ℚ).symm.inducedStructure
    let e : ℚ ≃[Language.order] ULift.{w₂} ℚ :=
      (@Equiv.ulift.{w₂} ℚ).symm.inducedStructureEquiv
    have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
    have hMod : (ULift.{w₂} ℚ) ⊨ Language.order.dlo :=
      (e.toElementaryEmbedding.theory_model_iff _).mp inferInstance
    exact ⟨ULift.{w₂} ℚ, inferInstance, inferInstance, ⟨⟨0⟩⟩, hMod, hOrb (ULift.{w₂} ℚ)⟩
  tfae_have 7 → 1 := fun _ ↦ Language.aleph0_categorical_dlo
  tfae_finish

/-- In contrast to `(ℚ, ≤)`, `(ℤ, ≤)` has infinitely many `Aut(ℤ)`-orbits on `ℤ²`. -/
theorem infinite_tupleOrbitSetoid_int_two :
    Infinite (Quotient (@tupleOrbitSetoid Language.order ℤ
      (Language.orderStructure ℤ) 2)) := by
  let : Language.order.Structure ℤ := Language.orderStructure ℤ
  have : Language.order.OrderedStructure ℤ := orderedStructure_of_orderStructure ℤ
  let f : ℕ → Quotient (tupleOrbitSetoid Language.order ℤ 2) :=
    fun k ↦ Quotient.mk _ ![0, (k : ℤ)]
  refine Infinite.of_injective f fun j k hjk ↦ ?_
  have hex : (tupleOrbitSetoid Language.order ℤ 2).r ![0, (j : ℤ)] ![0, (k : ℤ)] :=
    Quotient.exact hjk
  obtain ⟨σ, hσ⟩ := tupleOrbitSetoid_rel_iff.mp hex
  have hσ0 : σ 0 = 0 := congr_fun hσ 0
  have hσj : σ (j : ℤ) = (k : ℤ) := congr_fun hσ 1
  let oiso : ℤ ≃o ℤ :=
    { toEquiv := σ.toEquiv
      map_rel_iff' := @fun x y ↦ σ.map_rel Language.orderRel.le ![x, y] }
  have himg : oiso '' Set.Icc (0 : ℤ) (j : ℤ) = Set.Icc (0 : ℤ) (k : ℤ) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx0, hxj⟩, rfl⟩
      exact ⟨hσ0 ▸ oiso.monotone hx0, hσj ▸ oiso.monotone hxj⟩
    · rintro ⟨hz0, hzk⟩
      refine ⟨oiso.symm z, ⟨?_, ?_⟩, oiso.apply_symm_apply z⟩
      · exact (oiso.symm_apply_eq.mpr hσ0.symm) ▸ oiso.symm.monotone hz0
      · exact (oiso.symm_apply_eq.mpr hσj.symm) ▸ oiso.symm.monotone hzk
  have hncard := congr_arg Set.ncard himg
  rw [Set.ncard_image_of_injective _ oiso.injective] at hncard
  have hcard_eq : ∀ m : ℕ, (Set.Icc (0 : ℤ) (m : ℤ)).ncard = m + 1 := fun m ↦ by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
    omega
  rw [hcard_eq j, hcard_eq k] at hncard
  omega

/-- The complete theory `Th(ℤ, ≤)` is not `ℵ₀`-categorical. -/
theorem not_aleph0_categorical_completeTheory_int :
    ¬ (ℵ₀ : Cardinal.{0}).Categorical
      (@Language.completeTheory Language.order ℤ (Language.orderStructure ℤ)) := by
  let : Language.order.Structure ℤ := Language.orderStructure ℤ
  have : Language.order.OrderedStructure ℤ := orderedStructure_of_orderStructure ℤ
  intro hcat
  let α := Fin 2 ⊕ ℕ
  let L₁ := Language.order[[α]]
  let ltPair (a b : α) : L₁.Sentence :=
    Formula.equivSentence
      ((Term.var (Sum.inl a) : Language.order.Term (α ⊕ Fin 0)).lt (Term.var (Sum.inl b)))
  have h_realize_ltPair_gen : ∀ (M : Type) [L₁.Structure M] [Language.order.Structure M]
      [(Language.order.lhomWithConstants α).IsExpansionOn M] [Preorder M]
      [Language.order.OrderedStructure M] (a b : α),
      @Sentence.Realize L₁ M _ (ltPair a b) ↔
        (@Language.con Language.order α a : M) < (@Language.con Language.order α b : M) :=
    fun M _ _ _ _ _ a b ↦ by
      dsimp only [ltPair]
      rw [Formula.realize_equivSentence (L := Language.order)]
      simp [Formula.Realize]
  let φA (n : ℕ) : L₁.Sentence := ltPair (Sum.inl 0) (Sum.inr n)
  let φB (n : ℕ) : L₁.Sentence := ltPair (Sum.inr n) (Sum.inl 1)
  let φStep (n : ℕ) : L₁.Sentence := ltPair (Sum.inr n) (Sum.inr (n + 1))
  let T := Language.order.completeTheory ℤ
  let Γ : L₁.Theory :=
    (Language.order.lhomWithConstants α).onTheory T ∪ Set.range φA ∪ Set.range φB ∪ Set.range φStep
  -- Step 1: Show by compactness that `Γ` is satisfiable using arbitrarily wide intervals in `ℤ`.
  have hΓ_sat : Γ.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    classical
    let S₂ : Finset ℕ := F.biUnion fun σ ↦ if h : ∃ n : ℕ, φB n = σ then {h.choose} else ∅
    let Nmax : ℕ := S₂.sup id + 2
    let : (constantsOn α).Structure ℤ :=
      constantsOn.structure (Sum.elim ![0, (Nmax : ℤ)] (fun n ↦ (n : ℤ) + 1))
    refine ⟨{ Carrier := ℤ, is_model := (Theory.model_iff (F : L₁.Theory)).mpr fun σ hσ ↦ ?_ }⟩
    have hσΓ : σ ∈ Γ := hF hσ
    simp only [Γ, Set.mem_union, Set.mem_range] at hσΓ
    rcases hσΓ with ((⟨τ, hτ, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
    · exact ((Language.order.lhomWithConstants α).realize_onSentence ℤ τ).mpr
        (Language.mem_completeTheory.mp hτ)
    · exact (h_realize_ltPair_gen ℤ (Sum.inl 0) (Sum.inr n)).mpr
        (by change (0 : ℤ) < (n : ℤ) + 1; omega)
    · have hinj : Function.Injective φB := fun a b hab ↦ by
        let g : α → ℤ := Sum.elim ![1, (1 : ℤ)] (fun k ↦ if k = a then 0 else 1)
        have hg : (if a = a then (0 : ℤ) else 1) < 1 ↔ (if b = a then (0 : ℤ) else 1) < 1 := by
          simpa [Formula.Realize, Term.realize_lt, g] using eq_iff_iff.mp (congrArg
            (fun (χ : Language.order.Formula α) ↦ @Formula.Realize Language.order ℤ _ α χ g)
            (Formula.equivSentence.injective hab))
        by_contra hne
        have hba : (if b = a then (0 : ℤ) else 1) < 1 := by simpa using hg.mp (by omega)
        split_ifs at hba with hEq <;> [exact hne hEq.symm; omega]
      have hex : ∃ m : ℕ, φB m = φB n := ⟨n, rfl⟩
      have hle : n ≤ S₂.sup id := Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨φB n, hσ, by
        rw [dite_eq_left_of_eq_true (eq_true hex), hinj hex.choose_spec]
        exact Finset.mem_singleton_self _⟩)
      exact (h_realize_ltPair_gen ℤ (Sum.inr n) (Sum.inl 1)).mpr
        (by change ((n : ℤ) + 1) < (Nmax : ℤ); dsimp only [Nmax]; omega)
    · exact (h_realize_ltPair_gen ℤ (Sum.inr n) (Sum.inr (n + 1))).mpr
        (by change ((n : ℤ) + 1) < (((n + 1 : ℕ) : ℤ) + 1); omega)
  -- Step 2: Extract a countable model `N` with an infinite bounded interval, refuting `ℤ ≃o N`.
  have h_strict : ∀ (K : Type) [L₁.Structure K] [K ⊨ Γ] [Language.order.Structure K]
      [(Language.order.lhomWithConstants α).IsExpansionOn K] [LinearOrder K]
      [Language.order.OrderedStructure K],
      StrictMono (fun n : ℕ ↦ (@Language.con Language.order α (Sum.inr n) : K)) := by
    intro K _ _ _ _ _ _ i j hij
    suffices h : ∀ k : ℕ, (@Language.con Language.order α (Sum.inr i) : K) <
        (@Language.con Language.order α (Sum.inr (i + k + 1)) : K) by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      exact h k
    intro k
    induction k with
    | zero =>
        exact (h_realize_ltPair_gen K (Sum.inr i) (Sum.inr (i + 1))).mp
          (Theory.realize_sentence_of_mem Γ (Set.mem_union_right _ ⟨i, rfl⟩))
    | succ k ih =>
        exact ih.trans ((h_realize_ltPair_gen K (Sum.inr (i + k + 1))
            (Sum.inr (i + k + 1 + 1))).mp
          (Theory.realize_sentence_of_mem Γ (Set.mem_union_right _ ⟨i + k + 1, rfl⟩)))
  have h_lin_of_mod : ∀ (K : Type) [L₁.Structure K] [K ⊨ Γ],
      @Theory.Model Language.order K ((Language.order.lhomWithConstants α).reduct K) T ∧
      @Theory.Model Language.order K ((Language.order.lhomWithConstants α).reduct K)
        Language.order.linearOrderTheory := fun K _ hK ↦ by
    let : Language.order.Structure K := (Language.order.lhomWithConstants α).reduct K
    have hKT : K ⊨ T := ((Language.order.lhomWithConstants α).onTheory_model T).mp
      (hK.mono (Set.subset_union_left.trans (Set.subset_union_left.trans
        Set.subset_union_left)))
    exact ⟨hKT, (Theory.model_iff Language.order.linearOrderTheory).mpr fun φ hφ ↦
      Theory.realize_sentence_of_mem T (Language.mem_completeTheory.mpr
        (Theory.realize_sentence_of_mem Language.order.linearOrderTheory hφ))⟩
  obtain ⟨M⟩ := hΓ_sat
  let : Language.order.Structure M := (Language.order.lhomWithConstants α).reduct M
  have ⟨_, _⟩ := h_lin_of_mod M
  let : LinearOrder M := linearOrderOfOrderModel M
  have : Language.order.OrderedStructure M := orderedStructure_linearOrderOfOrderModel M
  have hM_inf : Infinite M := Infinite.of_injective _ (h_strict M).injective
  have hL₁_card : L₁.card ≤ ℵ₀ := by
    have hα_card : (#α : Cardinal.{0}) = ℵ₀ := by simp [α]
    rw [Language.card_withConstants, Language.order.card_eq_one, Cardinal.lift_one,
      Cardinal.lift_id, hα_card]
    exact Cardinal.add_le_aleph0.mpr ⟨one_le_aleph0, le_rfl⟩
  obtain ⟨N, hNcard⟩ := Theory.exists_model_card_eq (T := Γ)
    ⟨M, hM_inf⟩ (ℵ₀ : Cardinal.{0}) le_rfl (by simpa using hL₁_card)
  let : Language.order.Structure N := (Language.order.lhomWithConstants α).reduct N
  have ⟨_, _⟩ := h_lin_of_mod N
  let : LinearOrder N := linearOrderOfOrderModel N
  have : Language.order.OrderedStructure N := orderedStructure_linearOrderOfOrderModel N
  obtain ⟨e⟩ := hcat ⟨ℤ⟩ ⟨N⟩ Cardinal.mk_int hNcard
  let : OrderIsoClass (ℤ ≃[Language.order] N) ℤ N :=
    StrongHomClass.toOrderIsoClass Language.order ℤ N (ℤ ≃[Language.order] N)
  let oiso : ℤ ≃o N := (e : ℤ ≃o N)
  let cvalN : α → N := fun c ↦ (@Language.con Language.order α c : N)
  have h_mem_Icc :
      ∀ n : ℕ, cvalN (Sum.inr n) ∈ Set.Icc (cvalN (Sum.inl 0)) (cvalN (Sum.inl 1)) := fun n ↦
    ⟨((h_realize_ltPair_gen N (Sum.inl 0) (Sum.inr n)).mp (Theory.realize_sentence_of_mem Γ
        (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨n, rfl⟩))))).le,
      ((h_realize_ltPair_gen N (Sum.inr n) (Sum.inl 1)).mp (Theory.realize_sentence_of_mem Γ
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨n, rfl⟩)))).le⟩
  have h_inf_Icc : (Set.Icc (cvalN (Sum.inl 0)) (cvalN (Sum.inl 1))).Infinite :=
    (Set.infinite_range_of_injective (h_strict N).injective).mono
      (Set.range_subset_iff.mpr h_mem_Icc)
  have h_fin_Z : (Set.Icc (oiso.symm (cvalN (Sum.inl 0)))
      (oiso.symm (cvalN (Sum.inl 1)))).Finite := Set.finite_Icc _ _
  have h_sub : oiso.symm '' Set.Icc (cvalN (Sum.inl 0)) (cvalN (Sum.inl 1)) ⊆
      Set.Icc (oiso.symm (cvalN (Sum.inl 0))) (oiso.symm (cvalN (Sum.inl 1))) := by
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨oiso.symm.monotone hy1, oiso.symm.monotone hy2⟩
  exact (h_inf_Icc.image oiso.symm.injective.injOn).not_finite (h_fin_Z.subset h_sub)

/-! ### 3. Infinitary Sentence Agreement and Countable `DLO` Equivalence -/

/-- Any two nonempty models `M` and `N` of `Language.order.dlo` (in arbitrary universes, such as
`(ℚ, ≤)` and `(ℝ, ≤)`) satisfy the exact same `L_{∞ω}` sentences at every branching carrier `κ`. -/
theorem realize_sentenceInf_iff_of_dlo
    (M : Type w₁) (N : Type w₂) [Language.order.Structure M] [Language.order.Structure N]
    [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] [Nonempty M] [Nonempty N]
    {κ : Type uκ} (ψ : Language.order.SentenceInf κ) :
    SentenceInf.Realize ψ M ↔ SentenceInf.Realize ψ N :=
  TauCeti.infEquivAt_iff.mp ((TauCeti.potentialIso_of_dlo M N).infEquivAt κ) ψ

/-- Five-way equivalence for countable nonempty models `M, N ⊨ Language.order.dlo` with compatible
linear orders: `InfEquivAt ℕ`, `PotentialIso`, `InfEquivW`, `Nonempty (M ≃[Language.order] N)`,
and `Nonempty (M ≃o N)`. -/
theorem countable_dlo_infEquiv_tfae
    (M : Type w₁) (N : Type w₂) [LinearOrder M] [LinearOrder N]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    [Language.order.Structure N] [Language.order.OrderedStructure N]
    [Countable M] [Countable N] [Nonempty M] [Nonempty N]
    [M ⊨ Language.order.dlo] [N ⊨ Language.order.dlo] :
    List.TFAE [
      TauCeti.InfEquivAt (L := Language.order) ℕ M N,
      TauCeti.PotentialIso (L := Language.order) M N,
      TauCeti.InfEquivW (L := Language.order) M N,
      Nonempty (M ≃[Language.order] N),
      Nonempty (M ≃o N)] := by
  have hPot := TauCeti.potentialIso_of_dlo M N
  have hNat := hPot.infEquivAt ℕ
  have hW := TauCeti.karp_theorem.mp hPot
  have hIso : Nonempty (M ≃[Language.order] N) := TauCeti.countable_potentialIso_iff_iso.mp hPot
  let : OrderIsoClass (M ≃[Language.order] N) M N :=
    StrongHomClass.toOrderIsoClass Language.order M N (M ≃[Language.order] N)
  have hOrd : Nonempty (M ≃o N) := ⟨(hIso.some : M ≃o N)⟩
  tfae_have 1 → 2 := fun _ ↦ hPot
  tfae_have 2 → 3 := fun _ ↦ hW
  tfae_have 3 → 4 := fun _ ↦ hIso
  tfae_have 4 → 5 := fun _ ↦ hOrd
  tfae_have 5 → 1 := fun _ ↦ hNat
  tfae_finish

/-! ### 4. Interval Decomposition and Weak/Strict Order Sentence Entailment -/

/-- Over any nonempty dense linear order without endpoints `M`, the unary locus defined by a
quantifier-free formula `φ : Language.order[[A]].Formula (Fin 1)` is a finite union of singletons
and open intervals/rays. -/
theorem isFiniteUnionOfPointsAndIntervals_of_isQF
    {M : Type w₁} [LinearOrder M] [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M] [Nonempty M]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    {A : Set M} {φ : Language.order[[A]].Formula (Fin 1)} (hφ : φ.IsQF) :
    ({x : M | φ.Realize (fun _ ↦ x)} : Set M).IsFiniteUnionOfPointsAndIntervals := by
  have hqf : A.IsQFDefinable Language.order (Set.ofPred φ.Realize) := ⟨φ, hφ, rfl⟩
  have hFin1 :
      {x : Fin 1 → M | x 0 ∈ {y : M | φ.Realize (fun _ ↦ y)}} = Set.ofPred φ.Realize := by
    ext x
    have hx : (fun _ : Fin 1 ↦ x 0) = x := by
      ext i
      fin_cases i
      rfl
    simp [hx]
  have hdef1 : A.Definable₁ Language.order {x : M | φ.Realize (fun _ ↦ x)} := by
    rw [Set.Definable₁, hFin1]
    exact hqf.definable
  exact hdef1.isFiniteUnionOfPointsAndIntervals

/-- Over any dense linear order without endpoints `M`, parameter-free definability of
`s : Set (α → M)` coincides with parameter-free quantifier-free definability. -/
theorem empty_definable_iff_isQFDefinable_of_dlo
    {M : Type w₁} [LinearOrder M] [DenselyOrdered M] [NoTopOrder M] [NoBotOrder M]
    [Language.order.Structure M] [Language.order.OrderedStructure M]
    {α : Type w₂} (s : Set (α → M)) :
    (∅ : Set M).Definable Language.order s ↔ (∅ : Set M).IsQFDefinable Language.order s := by
  have : NoMaxOrder M := NoTopOrder.to_noMaxOrder M
  have : NoMinOrder M := NoBotOrder.to_noMinOrder M
  exact Set.empty_definable_iff_isQFDefinable (Language.Structure.hasQuantifierElimination_of_dlo M)

/-- On any linear order `M`, the canonical `{<}`-structure models `strictDLO Language.strictOrder`
if and only if the canonical `{≤}`-structure models `Language.order.dlo`. -/
theorem models_strictDLO_iff_models_dlo (M : Type w₁) [LinearOrder M] :
    @Theory.Model Language.strictOrder M (Language.strictOrderStructure M)
      (Language.strictDLO Language.strictOrder) ↔
      @Theory.Model Language.order M (Language.orderStructure M) Language.order.dlo := by
  let : Language.order.Structure M := Language.orderStructure M
  let : Language.strictOrder.Structure M := Language.strictOrderStructure M
  have : Language.order.OrderedStructure M := orderedStructure_of_orderStructure M
  have : Language.strictOrder.StrictOrderedStructure M :=
    strictOrderedStructure_of_strictOrderStructure M
  rw [Language.model_dlo_order_iff_union_strictOrderToOrder M, Theory.model_union_iff]
  refine ⟨fun h ↦ ⟨inferInstance, ?_⟩, fun h ↦ ?_⟩
  · rw [Theory.model_iff]
    rintro _ ⟨ψ, hψ, rfl⟩
    exact (Sentence.realize_strictOrderToOrder (M := M) ψ).mpr
      (Theory.realize_sentence_of_mem (Language.strictDLO Language.strictOrder) hψ)
  · rw [Theory.model_iff]
    intro ψ hψ
    have h2 := h.2
    exact (Sentence.realize_strictOrderToOrder (M := M) ψ).mp
      (Theory.realize_sentence_of_mem
        (BoundedFormula.strictOrderToOrder '' Language.strictDLO Language.strictOrder)
        ⟨ψ, hψ, rfl⟩)

/-- The computable sentence decision procedures for `Language.order.dlo` and
`strictDLO Language.strictOrder` agree along `Sentence.orderToStrictOrder`. -/
theorem decideSentence_dlo_eq_strictDLO_orderToStrictOrder
    (φ : Language.order.Sentence) :
    Language.dlo.effectiveQE.decideSentence φ =
      Language.strictDLO.effectiveQE.decideSentence φ.orderToStrictOrder := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  let : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  have : Language.order.OrderedStructure ℚ := orderedStructure_of_orderStructure ℚ
  have : Language.strictOrder.StrictOrderedStructure ℚ :=
    strictOrderedStructure_of_strictOrderStructure ℚ
  have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
  have : ℚ ⊨ Language.strictDLO Language.strictOrder := Rat.model_strictDLO_strictOrder
  exact Bool.eq_iff_iff.mpr
    ((Language.dlo.effectiveQE.realize_sentence_iff_decideSentence
        Language.dlo.isSound_effectiveQE ℚ φ).symm.trans
      ((Sentence.realize_orderToStrictOrder (M := ℚ) φ).symm.trans
        (Language.strictDLO.effectiveQE.realize_sentence_iff_decideSentence
          Language.strictDLO.isSound_effectiveQE ℚ φ.orderToStrictOrder)))

/-- The computable sentence decision procedures for `strictDLO Language.strictOrder` and
`Language.order.dlo` agree along `Sentence.strictOrderToOrder`. -/
theorem decideSentence_strictDLO_eq_dlo_strictOrderToOrder
    (ψ : Language.strictOrder.Sentence) :
    Language.strictDLO.effectiveQE.decideSentence ψ =
      Language.dlo.effectiveQE.decideSentence ψ.strictOrderToOrder := by
  let : Language.order.Structure ℚ := Language.orderStructure ℚ
  let : Language.strictOrder.Structure ℚ := Language.strictOrderStructure ℚ
  have : Language.order.OrderedStructure ℚ := orderedStructure_of_orderStructure ℚ
  have : Language.strictOrder.StrictOrderedStructure ℚ :=
    strictOrderedStructure_of_strictOrderStructure ℚ
  have : ℚ ⊨ Language.order.dlo := Rat.model_dlo_order
  have : ℚ ⊨ Language.strictDLO Language.strictOrder := Rat.model_strictDLO_strictOrder
  exact Bool.eq_iff_iff.mpr
    ((Language.strictDLO.effectiveQE.realize_sentence_iff_decideSentence
        Language.strictDLO.isSound_effectiveQE ℚ ψ).symm.trans
      ((Sentence.realize_strictOrderToOrder (M := ℚ) ψ).symm.trans
        (Language.dlo.effectiveQE.realize_sentence_iff_decideSentence
          Language.dlo.isSound_effectiveQE ℚ ψ.strictOrderToOrder)))

/-- Semantic entailment from `Language.order.dlo` coincides with entailment from
`strictDLO Language.strictOrder` after translating via `Sentence.orderToStrictOrder`. -/
theorem models_dlo_iff_models_strictDLO_orderToStrictOrder
    (φ : Language.order.Sentence) :
    (Language.order.dlo ⊨ᵇ φ) ↔
      (Language.strictDLO Language.strictOrder ⊨ᵇ φ.orderToStrictOrder) := by
  rw [Language.dlo.effectiveQE.models_sentence_iff_decideSentence
      Language.dlo.isSound_effectiveQE Language.dlo.isSatisfiable φ,
    Language.strictDLO.effectiveQE.models_sentence_iff_decideSentence
      Language.strictDLO.isSound_effectiveQE Language.strictDLO.isSatisfiable φ.orderToStrictOrder,
    decideSentence_dlo_eq_strictDLO_orderToStrictOrder φ]

/-- Semantic entailment from `strictDLO Language.strictOrder` coincides with entailment from
`Language.order.dlo` after translating via `Sentence.strictOrderToOrder`. -/
theorem models_strictDLO_iff_models_dlo_strictOrderToOrder
    (ψ : Language.strictOrder.Sentence) :
    (Language.strictDLO Language.strictOrder ⊨ᵇ ψ) ↔
      (Language.order.dlo ⊨ᵇ ψ.strictOrderToOrder) := by
  rw [Language.strictDLO.effectiveQE.models_sentence_iff_decideSentence
      Language.strictDLO.isSound_effectiveQE Language.strictDLO.isSatisfiable ψ,
    Language.dlo.effectiveQE.models_sentence_iff_decideSentence
      Language.dlo.isSound_effectiveQE Language.dlo.isSatisfiable ψ.strictOrderToOrder,
    decideSentence_strictDLO_eq_dlo_strictOrderToOrder ψ]

end PaperLib.FirstOrder.Language

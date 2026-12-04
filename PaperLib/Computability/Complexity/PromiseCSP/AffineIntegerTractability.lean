module

public import PaperLib.Computability.Complexity.PromiseCSP.Basic
public import PaperLib.Computability.Complexity.PromiseCSP.ChainHardness
public import PaperLib.ModelTheory.UniversalAlgebra.PromiseCSP.StandardMinions

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
import PaperLib.Computability.Complexity.PolynomialTime.IntLinearSystem
import PaperLib.Computability.Complexity.PolynomialTime.SignedBinaryArithmetic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Affine Integer Minion Tractability for Promise Constraint Satisfaction Problems

Bridges finite single-relation structures `Computability.RelStruct` to relational first-order
structures over `Computability.relStructLanguage`, proves the Barto--Bulín--Krokhin--Opršal and
Brakensiek--Guruswami integer affine tractability theorem
`Computability.bartoBulinKrokhinOprsal_aip_promiseInP` unconditionally under standard Lean axioms
via the Basic Affine Integer Programming (AIP) relaxation and polynomial-time integer linear system
feasibility (`PaperLib.Computability.computableInPolyTime_intLinearSystemFeasible`), derives
polynomial-time tractability of 1-in-3-SAT vs. Not-All-Equal-3-SAT
(`Computability.promiseInP_pcsp_oneInThree_naeTwo`), and proves three sharp base and boundary cases
under standard Lean axioms (`K_2` tractability with an affine parity polymorphism homomorphism,
obstruction of integer affine minion homomorphisms for `K_3`, and necessity of the positive-arity
hypothesis `1 <= r`).

## Main definitions

- **Relational-structure bridge**: `Computability.RelStructRel`,
  `Computability.relStructLanguage`, `Computability.instIsRelationalRelStructLanguage`,
  `Computability.relStructStructure`, `Computability.relStructPolymorphismMinion`,
  `Computability.relStructMinionHomOfPolymorphismMap`, `Computability.relStructPolymorphismFun`.
- **Boolean 1-in-3 / NAE-3 and `K_2` templates and operations**:
  `Computability.oneInThreeRelStruct`, `Computability.naeTwoRelStruct`,
  `Computability.oneInThreeNaeThreshold`, `Computability.zaffMinionHomOneInThreeNaeTwo`,
  `Computability.k2ParityAffineOp`, `Computability.zaffMinionHomK2RelStruct`.

## Main results

- `Computability.bartoBulinKrokhinOprsal_aip_promiseInP`: any finite single-relation promise
  template `(𝒜, ℬ)` with `1 ≤ k`, `1 ≤ l`, `1 ≤ r` admitting a minion homomorphism
  `mathscr{Z}_{aff} → Pol(𝒜, ℬ)` has `PCSP(𝒜, ℬ) ∈ PromiseInP`, proved under standard Lean axioms.
- `Computability.promiseInP_pcsp_oneInThree_naeTwo`: `PCSP(1-in-3, NAE_2) ∈ PromiseInP`.
- `Computability.k2RelStruct_zaffMinionHom_and_promiseInP`,
  `Computability.isEmpty_zaffMinionHom_k3RelStruct`,
  `Computability.not_promiseInP_zero_arity`: sharp base and boundary cases.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68 (2021), no. 4, Art. 28, doi:10.1145/3457606, Theorem 7.9.
- J. Brakensiek and V. Guruswami, *Promise constraint satisfaction: Algebraic structure and a
  symmetric Boolean dichotomy*, SIAM J. Comput. 50 (2021), no. 6, 1663–1700,
  doi:10.1137/19M128212X, Theorem 3.1.
- P. D. Domich, R. Kannan, and L. E. Trotter Jr., *Hermite normal form computation using modulo
  determinant arithmetic*, Math. Oper. Res. 12 (1987), no. 1, 50–59, doi:10.1287/moor.12.1.50.
- C. S. Iliopoulos, *Worst-case complexity bounds on algorithms for computing the canonical
  structure of finite abelian groups and the Hermite and Smith normal forms of an integer matrix*,
  SIAM J. Comput. 18 (1989), no. 4, 658–669, doi:10.1137/0218045.
-/

public section

namespace Computability

/-! ### Section 1: Relational-Structure and First-Order Minion Bridge -/

/-- Single-relation first-order signature having one relation symbol `rel` at arity `r : ℕ`. -/
inductive RelStructRel (r : ℕ) : ℕ → Type
  /-- The unique `r`-ary relation symbol. -/
  | rel : RelStructRel r r

/-- Purely relational first-order language with a single `r`-ary relation symbol. -/
@[expose] def relStructLanguage (r : ℕ) : FirstOrder.Language.{0, 0} :=
  ⟨fun _ ↦ Empty, RelStructRel r⟩

/-- Definitional unfolding of `relStructLanguage`. -/
theorem relStructLanguage_def (r : ℕ) :
    relStructLanguage r = ⟨fun _ ↦ Empty, RelStructRel r⟩ := by rfl

/-- `relStructLanguage r` has no function symbols and is therefore relational. -/
instance instIsRelationalRelStructLanguage (r : ℕ) :
    (relStructLanguage r).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Interprets a single-relation structure `𝒜 : RelStruct A r` as a
`(relStructLanguage r)`-structure on `A`. Kept as an explicit `def` rather than a global instance
to avoid conflicting `Structure` synthesis on shared carrier types. -/
@[expose, instance_reducible]
def relStructStructure {A : Type*} {r : ℕ} (𝒜 : RelStruct A r) :
    (relStructLanguage r).Structure A where
  funMap {_} := isEmptyElim
  RelMap {n} R x :=
    match n, R with
    | _, RelStructRel.rel => x ∈ 𝒜.rel

/-- Characterization of `Structure.RelMap` on `relStructStructure 𝒜`. -/
theorem relStructStructure_relMap_iff {A : Type*} {r : ℕ} (𝒜 : RelStruct A r)
    (x : Fin r → A) :
    @FirstOrder.Language.Structure.RelMap (relStructLanguage r) A
      (relStructStructure 𝒜) r RelStructRel.rel x ↔ x ∈ 𝒜.rel :=
  Iff.rfl

/-- Any relational homomorphism `hAB : HasRelHom 𝒜 ℬ` makes `(𝒜, ℬ)` a first-order promise
template over `relStructLanguage r`. -/
theorem isPCSPTemplate_relStruct {A B : Type*} {r : ℕ} {𝒜 : RelStruct A r}
    {ℬ : RelStruct B r} (hAB : HasRelHom 𝒜 ℬ) :
    @PaperLib.FirstOrder.Language.IsPCSPTemplate (relStructLanguage r) A B
      (relStructStructure 𝒜) (relStructStructure ℬ) := by
  rcases hasRelHom_iff.mp hAB with ⟨h, hh⟩
  exact ⟨@FirstOrder.Language.Hom.mk (relStructLanguage r) A B
    (relStructStructure 𝒜) (relStructStructure ℬ) h (fun {_} ↦ isEmptyElim)
    fun {n} R x hx ↦ match n, R with
      | _, RelStructRel.rel => isRelHom_iff.mp hh x hx⟩

/-- The polymorphism minion $\mathrm{Pol}(\mathcal{A}, \mathcal{B})$ of a relational template
pair `hAB : HasRelHom 𝒜 ℬ`, realized over `relStructLanguage r`. -/
@[reducible, expose]
def relStructPolymorphismMinion {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r)
    (ℬ : RelStruct B r) (hAB : HasRelHom 𝒜 ℬ) : PaperLib.FirstOrder.Language.Minion :=
  @PaperLib.FirstOrder.Language.polymorphismMinion (relStructLanguage r) A B
    (relStructStructure 𝒜) (relStructStructure ℬ) (isPCSPTemplate_relStruct hAB)

/-- Definitional unfolding of `relStructPolymorphismMinion`. -/
theorem relStructPolymorphismMinion_def {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r)
    (ℬ : RelStruct B r) (hAB : HasRelHom 𝒜 ℬ) :
    relStructPolymorphismMinion 𝒜 ℬ hAB =
      @PaperLib.FirstOrder.Language.polymorphismMinion (relStructLanguage r) A B
        (relStructStructure 𝒜) (relStructStructure ℬ) (isPCSPTemplate_relStruct hAB) := by
  rfl

/-- Constructs a minion homomorphism from $\mathscr{Z}_{\mathrm{aff}}$ into
`relStructPolymorphismMinion 𝒜 ℬ hAB` from a family of polymorphisms `φ` that commute with
coordinate-pushforward minors. -/
def relStructMinionHomOfPolymorphismMap {A B : Type*} {r : ℕ} {𝒜 : RelStruct A r}
    {ℬ : RelStruct B r} (hAB : HasRelHom 𝒜 ℬ)
    (φ : ∀ {L : ℕ}, 0 < L → PaperLib.FirstOrder.Language.ZAffElem L → (Fin L → A) → B)
    (hpoly : ∀ {L : ℕ} (hL : 0 < L) (z : PaperLib.FirstOrder.Language.ZAffElem L),
      IsPolymorphism 𝒜 ℬ (φ hL z))
    (hminor : ∀ {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L') (π : Fin L → Fin L')
      (z : PaperLib.FirstOrder.Language.ZAffElem L) (x : Fin L' → A),
      φ hL' (PaperLib.FirstOrder.Language.zaffMinion.minor π z) x = φ hL z (x ∘ π)) :
    PaperLib.FirstOrder.Language.Minion.Hom PaperLib.FirstOrder.Language.zaffMinion
      (relStructPolymorphismMinion 𝒜 ℬ hAB) where
  toFun {L} hL z :=
    @FirstOrder.Language.Hom.mk (relStructLanguage r) (Fin L → A) B
      (@FirstOrder.Language.piStructure (relStructLanguage r) (Fin L) (fun _ ↦ A)
        (fun _ ↦ relStructStructure 𝒜))
      (relStructStructure ℬ)
      (φ hL z)
      (fun {_} ↦ isEmptyElim)
      (fun {n} R M hM ↦ match n, R with
        | _, RelStructRel.rel =>
          have hcols : ∀ j : Fin L, (fun i ↦ M i j) ∈ 𝒜.rel :=
            (@FirstOrder.Language.pi_relMap (relStructLanguage r) (Fin L) (fun _ ↦ A)
              (fun _ ↦ relStructStructure 𝒜) r RelStructRel.rel M).mp hM
          isPolymorphism_iff.mp (hpoly hL z) M hcols)
  map_minor {L L'} hL hL' π z := by
    refine @FirstOrder.Language.Hom.ext (relStructLanguage r) (Fin L' → A) B
      (@FirstOrder.Language.piStructure (relStructLanguage r) (Fin L') (fun _ ↦ A)
        (fun _ ↦ relStructStructure 𝒜))
      (relStructStructure ℬ) _ _ fun x ↦ ?_
    exact hminor hL hL' π z x

/-- Extracts the underlying function `(Fin L → A) → B` of an element in
`(relStructPolymorphismMinion 𝒜 ℬ hAB).carrier L` without requiring `Structure` typeclass
synthesis. -/
@[reducible, expose]
def relStructPolymorphismFun {A B : Type*} {r L : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {hAB : HasRelHom 𝒜 ℬ} (f : (relStructPolymorphismMinion 𝒜 ℬ hAB).carrier L) :
    (Fin L → A) → B :=
  @FirstOrder.Language.Hom.toFun (relStructLanguage r) (Fin L → A) B
    (@FirstOrder.Language.piStructure (relStructLanguage r) (Fin L) (fun _ ↦ A)
      (fun _ ↦ relStructStructure 𝒜))
    (relStructStructure ℬ) f

/-- Pointwise evaluation of `relStructMinionHomOfPolymorphismMap`. -/
@[simp]
theorem relStructMinionHomOfPolymorphismMap_apply {A B : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} (hAB : HasRelHom 𝒜 ℬ)
    (φ : ∀ {L : ℕ}, 0 < L → PaperLib.FirstOrder.Language.ZAffElem L → (Fin L → A) → B)
    (hpoly : ∀ {L : ℕ} (hL : 0 < L) (z : PaperLib.FirstOrder.Language.ZAffElem L),
      IsPolymorphism 𝒜 ℬ (φ hL z))
    (hminor : ∀ {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L') (π : Fin L → Fin L')
      (z : PaperLib.FirstOrder.Language.ZAffElem L) (x : Fin L' → A),
      φ hL' (PaperLib.FirstOrder.Language.zaffMinion.minor π z) x = φ hL z (x ∘ π))
    {L : ℕ} (hL : 0 < L) (z : PaperLib.FirstOrder.Language.ZAffElem L) (x : Fin L → A) :
    relStructPolymorphismFun
      ((relStructMinionHomOfPolymorphismMap hAB φ hpoly hminor).toFun hL z) x = φ hL z x := by
  rfl

/-- Every element `f` of `(relStructPolymorphismMinion 𝒜 ℬ hAB).carrier L` induces a
polymorphism `IsPolymorphism 𝒜 ℬ (relStructPolymorphismFun f)`. -/
theorem isPolymorphism_of_relStructPolymorphism {A B : Type*} {r L : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} {hAB : HasRelHom 𝒜 ℬ}
    (f : (relStructPolymorphismMinion 𝒜 ℬ hAB).carrier L) :
    IsPolymorphism 𝒜 ℬ (relStructPolymorphismFun f) := by
  rw [isPolymorphism_iff]
  intro M hM
  have hpi : @FirstOrder.Language.Structure.RelMap (relStructLanguage r) (Fin L → A)
      (@FirstOrder.Language.piStructure (relStructLanguage r) (Fin L) (fun _ ↦ A)
        (fun _ ↦ relStructStructure 𝒜)) r RelStructRel.rel M :=
    (@FirstOrder.Language.pi_relMap (relStructLanguage r) (Fin L) (fun _ ↦ A)
      (fun _ ↦ relStructStructure 𝒜) r RelStructRel.rel M).mpr hM
  exact @FirstOrder.Language.Hom.map_rel' (relStructLanguage r) (Fin L → A) B
    (@FirstOrder.Language.piStructure (relStructLanguage r) (Fin L) (fun _ ↦ A)
      (fun _ ↦ relStructStructure 𝒜))
    (relStructStructure ℬ) f r RelStructRel.rel M hpi

private lemma sum_vecPushforward_mul {L L' : ℕ} (π : Fin L → Fin L')
    (z : Fin L → ℤ) (g : Fin L' → ℤ) :
    ∑ i : Fin L', PaperLib.FirstOrder.Language.vecPushforward π z i * g i =
      ∑ j : Fin L, z j * g (π j) := by
  simp only [PaperLib.FirstOrder.Language.vecPushforward_apply, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (fun j _ ↦ Finset.mem_univ (π j))
    (fun j ↦ z j * g (π j))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(Finset.mem_filter.mp hj).2]

/-! ### Section 2: Basic AIP Linear-System Encoding and Affine Integer Tractability Theorem -/

private def aipTupleCoordVar (r : ℕ) (I : FinRelInstance r) (e i : ℕ) : ℕ :=
  if hi : i < r then (I.tuples[e]?.map fun t ↦ (t ⟨i, hi⟩).1).getD 0 else 0

private lemma computableInPolyTime_aipTupleCoordVar (r : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit) unaryUnit
      (fun q : (FinRelInstance r × ℕ) × ℕ ↦ aipTupleCoordVar r q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (encodeFinRelInstance r) unaryUnit
  let enc := encodeProdList enc0 unaryUnit
  have hrec : ∀ is : List (Fin r),
      ComputableInPolyTime enc unaryUnit
        (fun q : (FinRelInstance r × ℕ) × ℕ ↦
          if h : ∃ hi : q.2 < r, (⟨q.2, hi⟩ : Fin r) ∈ is then
            (q.1.1.tuples[q.1.2]?.map fun t ↦ (t ⟨q.2, h.1⟩).1).getD 0
          else 0) := by
    intro is
    induction is with
    | nil =>
      exact (computableInPolyTime_const enc unaryUnit 0).of_eq fun _ ↦ by simp
    | cons j rest ih =>
      have hcond : ComputableInPolyTime enc encodeBool
          (fun q : (FinRelInstance r × ℕ) × ℕ ↦ decide (q.2 = j.1)) :=
        ((computableInPolyTime_snd enc0 unaryUnit).prodMk
          (computableInPolyTime_const enc unaryUnit j.1)).comp computableInPolyTime_eq_unary
      have hval : ComputableInPolyTime enc unaryUnit
          (fun q : (FinRelInstance r × ℕ) × ℕ ↦
            (q.1.1.tuples[q.1.2]?.map fun t ↦ (t j).1).getD 0) :=
        (computableInPolyTime_fst enc0 unaryUnit).comp (computableInPolyTime_tupleCoord j)
      refine (ComputableInPolyTime.ite hcond hval ih).of_eq fun ⟨⟨I, e⟩, i⟩ ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hij : i = j.1
      · subst hij
        have hmem : ∃ hi : j.1 < r, (⟨j.1, hi⟩ : Fin r) ∈ j :: rest :=
          ⟨j.2, List.mem_cons_self ..⟩
        simp only [decide_true, ↓reduceIte, hmem, ↓reduceDIte]
      · have hne : ∀ hi : i < r, (⟨i, hi⟩ : Fin r) ≠ j := fun hi h ↦
          hij (congrArg Fin.val h)
        by_cases hex : ∃ hi : i < r, (⟨i, hi⟩ : Fin r) ∈ rest
        · have hex' : ∃ hi : i < r, (⟨i, hi⟩ : Fin r) ∈ j :: rest :=
            ⟨hex.1, List.mem_cons_of_mem j hex.2⟩
          simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, hex, hex', ↓reduceDIte]
        · have hnex' : ¬ ∃ hi : i < r, (⟨i, hi⟩ : Fin r) ∈ j :: rest := by
            rintro ⟨hi, hmem⟩
            rcases List.mem_cons.mp hmem with heq | hmem
            · exact hne hi heq
            · exact hex ⟨hi, hmem⟩
          simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte, hex, hnex', ↓reduceDIte]
  exact (hrec (List.finRange r)).of_eq fun ⟨⟨I, e⟩, i⟩ ↦ by
    by_cases hi : i < r
    · have hex : ∃ h : i < r, (⟨i, h⟩ : Fin r) ∈ List.finRange r := ⟨hi, List.mem_finRange _⟩
      dsimp only [aipTupleCoordVar]
      rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hi)]
    · have hnex : ¬ ∃ h : i < r, (⟨i, h⟩ : Fin r) ∈ List.finRange r := fun ⟨h, _⟩ ↦ hi h
      dsimp only [aipTupleCoordVar]
      rw [dite_eq_right_of_eq_false (eq_false hnex), dite_eq_right_of_eq_false (eq_false hi)]

private def aipMemTripleList (L : List (ℕ × ℕ × ℕ)) (p i a : ℕ) : Bool :=
  L.any fun t ↦ decide (p = t.1) && decide (i = t.2.1) && decide (a = t.2.2)

private lemma computableInPolyTime_aipMemTripleList (L : List (ℕ × ℕ × ℕ)) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ aipMemTripleList L q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList unaryUnit unaryUnit
  let enc := encodeProdList enc0 unaryUnit
  have hp : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst enc0 unaryUnit).comp (computableInPolyTime_fst unaryUnit unaryUnit)
  have hi : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc0 unaryUnit).comp (computableInPolyTime_snd unaryUnit unaryUnit)
  have ha : ComputableInPolyTime enc unaryUnit (fun q : (ℕ × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc0 unaryUnit
  induction L with
  | nil => exact (computableInPolyTime_const enc encodeBool false).of_eq fun _ ↦ rfl
  | cons t rest ih =>
    have h1 := (hp.prodMk (computableInPolyTime_const enc unaryUnit t.1)).comp
      computableInPolyTime_eq_unary
    have h2 := (hi.prodMk (computableInPolyTime_const enc unaryUnit t.2.1)).comp
      computableInPolyTime_eq_unary
    have h3 := (ha.prodMk (computableInPolyTime_const enc unaryUnit t.2.2)).comp
      computableInPolyTime_eq_unary
    exact ((h1.and h2).and h3).or ih |>.of_eq fun ⟨⟨_, _⟩, _⟩ ↦ by
      simp [aipMemTripleList]

private def aipTriples {k r s : ℕ} (eR : Fin s → Fin r → Fin k) : List (ℕ × ℕ × ℕ) :=
  (List.finRange s).flatMap fun p ↦ (List.finRange r).map fun i ↦ (p.1, i.1, (eR p i).1)

private lemma aipMemTripleList_aipTriples {k r s : ℕ} (eR : Fin s → Fin r → Fin k)
    (p : Fin s) (i : Fin r) (a : Fin k) :
    aipMemTripleList (aipTriples eR) p.1 i.1 a.1 = true ↔ eR p i = a := by
  simp only [aipMemTripleList, aipTriples, List.any_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨p', i', rfl⟩, ⟨hp, hi⟩, ha⟩
    have hp' : p = p' := Fin.ext hp
    have hi' : i = i' := Fin.ext hi
    subst hp'; subst hi'
    exact Fin.ext ha.symm
  · intro h
    exact ⟨(p.1, i.1, (eR p i).1), ⟨p, i, rfl⟩, ⟨rfl, rfl⟩, congrArg Fin.val h.symm⟩

private def aipRows (k r : ℕ) (I : FinRelInstance r) : ℕ :=
  I.numVerts + I.tuples.length + I.tuples.length * r * k

private def aipCols (k s : ℕ) {r : ℕ} (I : FinRelInstance r) : ℕ :=
  I.numVerts * k + I.tuples.length * s

private def aipEntry (k r s : ℕ) (triples : List (ℕ × ℕ × ℕ)) (I : FinRelInstance r)
    (row col : ℕ) : ℤ :=
  let V := I.numVerts
  let E := I.tuples.length
  let N := V * k + E * s
  if row < V then
    if (decide (col < V * k) && decide (col / k = row)) || decide (col = N) then 1 else 0
  else if row < V + E then
    if ((decide (V * k ≤ col) && decide (col < N)) &&
        decide ((col - V * k) / s = row - V)) || decide (col = N) then
      1
    else 0
  else
    let idx := row - (V + E)
    let e := idx / (r * k)
    let rem := idx % (r * k)
    let i := rem / k
    let a := rem % k
    if col < V * k then
      if col = aipTupleCoordVar r I e i * k + a then -1 else 0
    else if col < N then
      if decide ((col - V * k) / s = e) &&
          aipMemTripleList triples ((col - V * k) % s) i a then
        1
      else 0
    else 0

private def aipMat (k r s : ℕ) (triples : List (ℕ × ℕ × ℕ)) (I : FinRelInstance r) :
    Matrix (Fin (aipRows k r I)) (Fin (aipCols k s I)) ℤ :=
  Matrix.of fun row col ↦ aipEntry k r s triples I row.1 col.1

private def aipRhs (k r s : ℕ) (triples : List (ℕ × ℕ × ℕ)) (I : FinRelInstance r) :
    Fin (aipRows k r I) → ℤ :=
  fun row ↦ aipEntry k r s triples I row.1 (aipCols k s I)

private def aipAugList (k r s : ℕ) (triples : List (ℕ × ℕ × ℕ)) (I : FinRelInstance r) :
    List ℕ :=
  let M := aipRows k r I
  let N := aipCols k s I
  (List.range (M * (N + 1))).map fun idx ↦
    PaperLib.Computability.intToNatCode (aipEntry k r s triples I (idx / (N + 1)) (idx % (N + 1)))

private lemma aipAugList_eq_encodeAugMatrix (k r s : ℕ) (triples : List (ℕ × ℕ × ℕ))
    (I : FinRelInstance r) :
    aipAugList k r s triples I =
      PaperLib.Computability.encodeAugMatrix (aipMat k r s triples I)
        (aipRhs k r s triples I) := by
  refine List.ext_getElem (by
    rw [PaperLib.Computability.length_encodeAugMatrix]; simp [aipAugList]) fun idx h1 h2 ↦ ?_
  have hidx : idx < aipRows k r I * (aipCols k s I + 1) := by simpa [aipAugList] using h1
  let M := aipRows k r I
  let N := aipCols k s I
  have hq : idx / (N + 1) < M := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hr : idx % (N + 1) < N + 1 := Nat.mod_lt idx (Nat.succ_pos N)
  have hget := PaperLib.Computability.encodeAugMatrix_getD
    (aipMat k r s triples I) (aipRhs k r s triples I) ⟨idx / (N + 1), hq⟩ ⟨idx % (N + 1), hr⟩
  have hpos : idx / (N + 1) * (N + 1) + idx % (N + 1) = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx (N + 1)
  rw [hpos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at hget
  have haug_val : PaperLib.Matrix.augMatrix (aipMat k r s triples I) (aipRhs k r s triples I)
      ⟨idx / (N + 1), hq⟩ ⟨idx % (N + 1), hr⟩ =
      aipEntry k r s triples I (idx / (N + 1)) (idx % (N + 1)) := by
    by_cases hlt : idx % (N + 1) < N
    · have hcast : (⟨idx % (N + 1), hr⟩ : Fin (N + 1)) = (⟨idx % (N + 1), hlt⟩ : Fin N).castSucc :=
        Fin.ext rfl
      rw [hcast, PaperLib.Matrix.augMatrix_castSucc]
      rfl
    · have hlast : (⟨idx % (N + 1), hr⟩ : Fin (N + 1)) = Fin.last N :=
        Fin.ext (by simp [Fin.last]; omega)
      rw [hlast, PaperLib.Matrix.augMatrix_last]
      have hmodN : idx % (N + 1) = N := by omega
      simp [aipRhs, N, hmodN]
  simp only [aipAugList, List.getElem_map, List.getElem_range]
  rw [hget, haug_val]

private lemma computableInPolyTime_aipRows {k r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (encodeFinRelInstance r) unaryUnit (aipRows k r) := by
  have hV := computableInPolyTime_numVerts (r := r)
  have hE := computableInPolyTime_numTuples hr
  have hVE := (hV.prodMk hE).comp computableInPolyTime_add_unary
  have hEr := (hE.prodMk (computableInPolyTime_const _ unaryUnit r)).comp
    computableInPolyTime_mul_unary
  have hErk := (hEr.prodMk (computableInPolyTime_const _ unaryUnit k)).comp
    computableInPolyTime_mul_unary
  exact (hVE.prodMk hErk).comp computableInPolyTime_add_unary

private lemma computableInPolyTime_aipCols {k r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    ComputableInPolyTime (encodeFinRelInstance r) unaryUnit (aipCols k s (r := r)) := by
  have hV := computableInPolyTime_numVerts (r := r)
  have hE := computableInPolyTime_numTuples hr
  have hVk := (hV.prodMk (computableInPolyTime_const _ unaryUnit k)).comp
    computableInPolyTime_mul_unary
  have hEs := (hE.prodMk (computableInPolyTime_const _ unaryUnit s)).comp
    computableInPolyTime_mul_unary
  exact (hVk.prodMk hEs).comp computableInPolyTime_add_unary

private lemma computableInPolyTime_aipEntry {k r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (triples : List (ℕ × ℕ × ℕ)) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeFinRelInstance r) unaryUnit) unaryUnit)
      encodeSignedBinaryInt
      (fun q : (FinRelInstance r × ℕ) × ℕ ↦ aipEntry k r s triples q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList (encodeFinRelInstance r) unaryUnit
  let enc := encodeProdList enc0 unaryUnit
  let pconstU (c : ℕ) : ComputableInPolyTime enc unaryUnit (fun _ ↦ c) :=
    computableInPolyTime_const enc unaryUnit c
  let pconstZ (c : ℤ) : ComputableInPolyTime enc encodeSignedBinaryInt (fun _ ↦ c) :=
    computableInPolyTime_const enc encodeSignedBinaryInt c
  let padd {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_add_unary
  let psub {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_sub_unary
  let pmul {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_mul_unary
  let pdiv {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_div_unary
  let pmod {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_mod_unary
  let plt {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_lt_unary
  let ple {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_le_unary
  let peq {f g : (FinRelInstance r × ℕ) × ℕ → ℕ}
      (hf : ComputableInPolyTime enc unaryUnit f) (hg : ComputableInPolyTime enc unaryUnit g) :=
    (hf.prodMk hg).comp computableInPolyTime_eq_unary
  have hI : ComputableInPolyTime enc (encodeFinRelInstance r) (fun q ↦ q.1.1) :=
    (computableInPolyTime_fst enc0 unaryUnit).comp
      (computableInPolyTime_fst (encodeFinRelInstance r) unaryUnit)
  have hrow : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) :=
    (computableInPolyTime_fst enc0 unaryUnit).comp
      (computableInPolyTime_snd (encodeFinRelInstance r) unaryUnit)
  have hcol : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2) :=
    computableInPolyTime_snd enc0 unaryUnit
  have hV := hI.comp (computableInPolyTime_numVerts (r := r))
  have hE := hI.comp (computableInPolyTime_numTuples hr)
  have hVk := pmul hV (pconstU k)
  have hN := padd hVk (pmul hE (pconstU s))
  have hVE := padd hV hE
  -- Branch 1: row < V
  have hb1_cond := ((plt hcol hVk).and (peq (pdiv hcol (pconstU k)) hrow)).or (peq hcol hN)
  have hb1 := ComputableInPolyTime.ite hb1_cond (pconstZ 1) (pconstZ 0)
  -- Branch 2: V ≤ row < V + E
  have hcolSub := psub hcol hVk
  have hb2_cond := (((ple hVk hcol).and (plt hcol hN)).and
    (peq (pdiv hcolSub (pconstU s)) (psub hrow hV))).or (peq hcol hN)
  have hb2 := ComputableInPolyTime.ite hb2_cond (pconstZ 1) (pconstZ 0)
  -- Branch 3: V + E ≤ row
  have hidx := psub hrow hVE
  have he := pdiv hidx (pconstU (r * k))
  have hrem := pmod hidx (pconstU (r * k))
  have hi := pdiv hrem (pconstU k)
  have ha := pmod hrem (pconstU k)
  have hcoord := ((hI.prodMk he).prodMk hi).comp (computableInPolyTime_aipTupleCoordVar r)
  have hb3_var := ComputableInPolyTime.ite (peq hcol (padd (pmul hcoord (pconstU k)) ha))
    (pconstZ (-1)) (pconstZ 0)
  have hmemT := (((pmod hcolSub (pconstU s)).prodMk hi).prodMk ha).comp
    (computableInPolyTime_aipMemTripleList triples)
  have hb3_rel := ComputableInPolyTime.ite ((peq (pdiv hcolSub (pconstU s)) he).and hmemT)
    (pconstZ 1) (pconstZ 0)
  have hb3 := ComputableInPolyTime.ite (plt hcol hVk) hb3_var
    (ComputableInPolyTime.ite (plt hcol hN) hb3_rel (pconstZ 0))
  exact (ComputableInPolyTime.ite (plt hrow hV) hb1
    (ComputableInPolyTime.ite (plt hrow hVE) hb2 hb3)).of_eq fun ⟨⟨I, row⟩, col⟩ ↦ by
      dsimp only [aipEntry, Function.comp_apply]
      by_cases h1 : row < I.numVerts
      · simp [h1]
      · by_cases h2 : row < I.numVerts + I.tuples.length
        · simp [h1, h2]
        · by_cases h3 : col < I.numVerts * k
          · simp [h1, h2, h3]
          · by_cases h4 : col < I.numVerts * k + I.tuples.length * s
            · simp [h1, h2, h3, h4]
            · simp [h1, h2, h3, h4]

private lemma computableInPolyTime_aipAugList {k r : ℕ} (hr : 1 ≤ r) (s : ℕ)
    (triples : List (ℕ × ℕ × ℕ)) :
    ComputableInPolyTime (encodeFinRelInstance r) encodeBinaryNatList
      (aipAugList k r s triples) := by
  let enc := encodeProdList (encodeFinRelInstance r) unaryUnit
  have hM := computableInPolyTime_aipRows (k := k) hr
  have hN := computableInPolyTime_aipCols (k := k) hr s
  have hN1 := (hN.prodMk (computableInPolyTime_const _ unaryUnit 1)).comp
    computableInPolyTime_add_unary
  have hbound := (hM.prodMk hN1).comp computableInPolyTime_mul_unary
  have hI : ComputableInPolyTime enc (encodeFinRelInstance r) Prod.fst :=
    computableInPolyTime_fst (encodeFinRelInstance r) unaryUnit
  have hidx : ComputableInPolyTime enc unaryUnit Prod.snd :=
    computableInPolyTime_snd (encodeFinRelInstance r) unaryUnit
  have hN1' := hI.comp hN1
  have hrow := (hidx.prodMk hN1').comp computableInPolyTime_div_unary
  have hcol := (hidx.prodMk hN1').comp computableInPolyTime_mod_unary
  have hent := ((hI.prodMk hrow).prodMk hcol).comp
    (computableInPolyTime_aipEntry (k := k) hr s triples)
  have hcode := hent.comp PaperLib.Computability.computableInPolyTime_intToNatCode
  exact computableInPolyTime_build_binNatList hbound hcode

private lemma aipCol_lt_x {k s r : ℕ} (I : FinRelInstance r) (v : Fin I.numVerts) (a : Fin k) :
    v.1 * k + a.1 < aipCols k s I :=
  Nat.lt_of_lt_of_le (by nlinarith [v.2, a.2]) (Nat.le_add_right _ _)

private lemma aipCol_lt_y {k s r : ℕ} (I : FinRelInstance r)
    (e : Fin I.tuples.length) (p : Fin s) :
    I.numVerts * k + e.1 * s + p.1 < aipCols k s I := by
  have h1 : e.1 * s + p.1 < I.tuples.length * s := by nlinarith [e.2, p.2]
  dsimp only [aipCols]; omega

private lemma aipSum_split {k s r : ℕ} (I : FinRelInstance r) (f : Fin (aipCols k s I) → ℤ) :
    ∑ col : Fin (aipCols k s I), f col =
      (∑ v : Fin I.numVerts, ∑ a : Fin k, f ⟨v.1 * k + a.1, aipCol_lt_x I v a⟩) +
      (∑ e : Fin I.tuples.length, ∑ p : Fin s,
        f ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩) := by
  have hadd : ∑ col : Fin (aipCols k s I), f col =
      (∑ x : Fin (I.numVerts * k), f ⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right _ _)⟩) +
      (∑ y : Fin (I.tuples.length * s),
        f ⟨I.numVerts * k + y.1, Nat.add_lt_add_left y.2 _⟩) :=
    Fin.sum_univ_add (f := fun col : Fin (I.numVerts * k + I.tuples.length * s) ↦ f col)
  rw [hadd]
  congr 1
  · rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (finProdFinEquiv (m := I.numVerts) (n := k)) _ _
      fun ⟨v, a⟩ ↦ ?_).symm
    congr 1; exact Fin.ext (by simp [finProdFinEquiv]; ring)
  · rw [← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (finProdFinEquiv (m := I.tuples.length) (n := s)) _ _
      fun ⟨e, p⟩ ↦ ?_).symm
    congr 1; exact Fin.ext (by simp [finProdFinEquiv]; ring)

private lemma aipMat_mulVec_row1 {k r s : ℕ} (hk : 1 ≤ k) (triples : List (ℕ × ℕ × ℕ))
    (I : FinRelInstance r) (z : Fin (aipCols k s I) → ℤ) (v : Fin I.numVerts) :
    Matrix.mulVec (aipMat k r s triples I) z ⟨v.1, by dsimp only [aipRows]; omega⟩ =
      ∑ a : Fin k, z ⟨v.1 * k + a.1, aipCol_lt_x I v a⟩ := by
  have hk0 : 0 < k := hk
  simp only [Matrix.mulVec, dotProduct]
  rw [aipSum_split I]
  have hpart2 : (∑ e : Fin I.tuples.length, ∑ p : Fin s,
      aipMat k r s triples I ⟨v.1, by dsimp only [aipRows]; omega⟩
        ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩ *
        z ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : I.numVerts * k + e.1 * s + p.1 ≠ I.numVerts * k + I.tuples.length * s :=
      Nat.ne_of_lt (aipCol_lt_y I e p)
    have hge : ¬ I.numVerts * k + e.1 * s + p.1 < I.numVerts * k := by omega
    simp only [aipMat, Matrix.of_apply, aipEntry, v.2, ↓reduceIte, hge, decide_false,
      Bool.false_and, hne, Bool.or_self, Bool.false_eq_true, zero_mul]
  rw [hpart2, add_zero]
  rw [Finset.sum_eq_single v]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hlt_vk : v.1 * k + a.1 < I.numVerts * k := by nlinarith [v.2, a.2]
    have hdiv : (v.1 * k + a.1) / k = v.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a.2, add_zero]
    simp only [aipMat, Matrix.of_apply, aipEntry, v.2, ↓reduceIte, hlt_vk, decide_true,
      hdiv, Bool.and_self, Bool.true_or, one_mul]
  · intro v' _ hv'
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hlt_vk : v'.1 * k + a.1 < I.numVerts * k := by nlinarith [v'.2, a.2]
    have hdiv : (v'.1 * k + a.1) / k = v'.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a.2, add_zero]
    have hneV : v'.1 ≠ v.1 := fun h ↦ hv' (Fin.ext h)
    have hneN : v'.1 * k + a.1 ≠ I.numVerts * k + I.tuples.length * s :=
      Nat.ne_of_lt (aipCol_lt_x I v' a)
    simp only [aipMat, Matrix.of_apply, aipEntry, v.2, ↓reduceIte, hlt_vk, decide_true,
      hdiv, hneV, decide_false, Bool.and_false, hneN, Bool.or_self, Bool.false_eq_true, zero_mul]
  · intro h; exact absurd (Finset.mem_univ v) h

private lemma aipMat_mulVec_row2 {k r s : ℕ} (triples : List (ℕ × ℕ × ℕ))
    (I : FinRelInstance r) (z : Fin (aipCols k s I) → ℤ) (e : Fin I.tuples.length) :
    Matrix.mulVec (aipMat k r s triples I) z ⟨I.numVerts + e.1, by dsimp only [aipRows]; omega⟩ =
      ∑ p : Fin s, z ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [aipSum_split I]
  have h1 : ¬ I.numVerts + e.1 < I.numVerts := by omega
  have h2 : I.numVerts + e.1 < I.numVerts + I.tuples.length := by omega
  have hpart1 : (∑ v : Fin I.numVerts, ∑ a : Fin k,
      aipMat k r s triples I ⟨I.numVerts + e.1, by dsimp only [aipRows]; omega⟩
        ⟨v.1 * k + a.1, aipCol_lt_x I v a⟩ * z ⟨v.1 * k + a.1, aipCol_lt_x I v a⟩) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    have hlt_vk : v.1 * k + a.1 < I.numVerts * k := by nlinarith [v.2, a.2]
    have hlt : ¬ I.numVerts * k ≤ v.1 * k + a.1 := Nat.not_le.mpr hlt_vk
    have hneN : v.1 * k + a.1 ≠ I.numVerts * k + I.tuples.length * s :=
      Nat.ne_of_lt (aipCol_lt_x I v a)
    simp only [aipMat, Matrix.of_apply, aipEntry, h1, h2, ↓reduceIte, hlt, decide_false,
      Bool.false_and, hneN, Bool.or_self, Bool.false_eq_true, zero_mul]
  rw [hpart1, zero_add]
  rw [Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2
    have hle : I.numVerts * k ≤ I.numVerts * k + e.1 * s + p.1 := by omega
    have hltN : I.numVerts * k + e.1 * s + p.1 < I.numVerts * k + I.tuples.length * s :=
      aipCol_lt_y I e p
    have hsub : I.numVerts * k + e.1 * s + p.1 - I.numVerts * k = e.1 * s + p.1 := by omega
    have hdiv : (e.1 * s + p.1) / s = e.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt p.2, add_zero]
    have hsubR : I.numVerts + e.1 - I.numVerts = e.1 := by omega
    simp only [aipMat, Matrix.of_apply, aipEntry, h1, h2, ↓reduceIte, hle, hltN, hsub, hdiv,
      hsubR, decide_true, Bool.and_self, Bool.true_or, one_mul]
  · intro e' _ he'
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2
    have hle : I.numVerts * k ≤ I.numVerts * k + e'.1 * s + p.1 := by omega
    have hltN : I.numVerts * k + e'.1 * s + p.1 < I.numVerts * k + I.tuples.length * s :=
      aipCol_lt_y I e' p
    have hneN : I.numVerts * k + e'.1 * s + p.1 ≠ I.numVerts * k + I.tuples.length * s :=
      Nat.ne_of_lt hltN
    have hsub : I.numVerts * k + e'.1 * s + p.1 - I.numVerts * k = e'.1 * s + p.1 := by omega
    have hdiv : (e'.1 * s + p.1) / s = e'.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt p.2, add_zero]
    have hsubR : I.numVerts + e.1 - I.numVerts = e.1 := by omega
    have hneE : e'.1 ≠ e.1 := fun h ↦ he' (Fin.ext h)
    simp only [aipMat, Matrix.of_apply, aipEntry, h1, h2, ↓reduceIte, hle, hltN, hsub, hdiv,
      hsubR, hneE, hneN, decide_true, decide_false, Bool.and_self, Bool.and_false, Bool.or_self,
      Bool.false_eq_true, zero_mul]
  · intro h; exact absurd (Finset.mem_univ e) h

private lemma aipMat_mulVec_row3 {k r s : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (eR : Fin s → Fin r → Fin k) (I : FinRelInstance r) (z : Fin (aipCols k s I) → ℤ)
    (e : Fin I.tuples.length) (i : Fin r) (a : Fin k)
    (hrowLt : I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 < aipRows k r I) :
    Matrix.mulVec (aipMat k r s (aipTriples eR) I) z
      ⟨I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1, hrowLt⟩ =
      -z ⟨(I.tuples[e.1] i).1 * k + a.1, aipCol_lt_x I (I.tuples[e.1] i) a⟩ +
        ∑ p : Fin s, if eR p i = a then
          z ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩ else 0 := by
  have hk0 : 0 < k := hk
  have hrk0 : 0 < r * k := Nat.mul_pos hr hk
  have hnot1 : ¬ I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 < I.numVerts := by omega
  have hnot2 :
      ¬ I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 <
        I.numVerts + I.tuples.length := by
    omega
  have hidx_eq :
      I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 -
        (I.numVerts + I.tuples.length) = (e.1 * r + i.1) * k + a.1 := by
    omega
  have hidx_div : ((e.1 * r + i.1) * k + a.1) / (r * k) = e.1 := by
    have hrew : (e.1 * r + i.1) * k + a.1 = (r * k) * e.1 + (i.1 * k + a.1) := by ring
    have hlt : i.1 * k + a.1 < r * k := by nlinarith [i.2, a.2]
    rw [hrew, Nat.mul_add_div hrk0, Nat.div_eq_of_lt hlt, add_zero]
  have hidx_mod : ((e.1 * r + i.1) * k + a.1) % (r * k) = i.1 * k + a.1 := by
    have hrew : (e.1 * r + i.1) * k + a.1 = (r * k) * e.1 + (i.1 * k + a.1) := by ring
    have hlt : i.1 * k + a.1 < r * k := by nlinarith [i.2, a.2]
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hrem_div : (i.1 * k + a.1) / k = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a.2, add_zero]
  have hrem_mod : (i.1 * k + a.1) % k = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  have hcoord : aipTupleCoordVar r I e.1 i.1 = (I.tuples[e.1] i).1 := by
    simp [aipTupleCoordVar, i.2]
  simp only [Matrix.mulVec, dotProduct]
  rw [aipSum_split I]
  congr 1
  · rw [Finset.sum_eq_single (I.tuples[e.1] i)]
    · rw [Finset.sum_eq_single a]
      · have hlt_vk : (I.tuples[e.1] i).1 * k + a.1 < I.numVerts * k := by
          nlinarith [(I.tuples[e.1] i).2, a.2]
        simp only [aipMat, Matrix.of_apply, aipEntry, hnot1, hnot2, ↓reduceIte, hidx_eq,
          hidx_div, hidx_mod, hrem_div, hrem_mod, hcoord, hlt_vk, neg_one_mul]
      · intro a' _ ha'
        have hlt_vk : (I.tuples[e.1] i).1 * k + a'.1 < I.numVerts * k := by
          nlinarith [(I.tuples[e.1] i).2, a'.2]
        have hne : (I.tuples[e.1] i).1 * k + a'.1 ≠ (I.tuples[e.1] i).1 * k + a.1 := fun h ↦
          ha' (Fin.ext (by omega))
        simp only [aipMat, Matrix.of_apply, aipEntry, hnot1, hnot2, ↓reduceIte, hidx_eq,
          hidx_div, hidx_mod, hrem_div, hrem_mod, hcoord, hlt_vk, hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun a' _ ↦ ?_
      have hlt_vk : v'.1 * k + a'.1 < I.numVerts * k := by nlinarith [v'.2, a'.2]
      have hne : v'.1 * k + a'.1 ≠ (I.tuples[e.1] i).1 * k + a.1 := by
        intro h
        have hdiv1 : (v'.1 * k + a'.1) / k = v'.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a'.2, add_zero]
        have hdiv2 : ((I.tuples[e.1] i).1 * k + a.1) / k = (I.tuples[e.1] i).1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a.2, add_zero]
        exact hv' (Fin.ext (by rw [← hdiv1, h, hdiv2]))
      simp only [aipMat, Matrix.of_apply, aipEntry, hnot1, hnot2, ↓reduceIte, hidx_eq,
        hidx_div, hidx_mod, hrem_div, hrem_mod, hcoord, hlt_vk, hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single e]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2
      have hge : ¬ I.numVerts * k + e.1 * s + p.1 < I.numVerts * k := by omega
      have hltN : I.numVerts * k + e.1 * s + p.1 < I.numVerts * k + I.tuples.length * s :=
        aipCol_lt_y I e p
      have hsub : I.numVerts * k + e.1 * s + p.1 - I.numVerts * k = e.1 * s + p.1 := by omega
      have hdiv : (e.1 * s + p.1) / s = e.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt p.2, add_zero]
      have hmod : (e.1 * s + p.1) % s = p.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
      have hmem := aipMemTripleList_aipTriples eR p i a
      simp only [aipMat, Matrix.of_apply, aipEntry, hnot1, hnot2, ↓reduceIte, hidx_eq,
        hidx_div, hidx_mod, hrem_div, hrem_mod, hge, hltN, hsub, hdiv, hmod, decide_true,
        Bool.true_and]
      by_cases heq : eR p i = a
      · have ht : aipMemTripleList (aipTriples eR) p.1 i.1 a.1 = true := hmem.mpr heq
        simp only [heq, ht, ↓reduceIte, one_mul]
      · have hf : aipMemTripleList (aipTriples eR) p.1 i.1 a.1 = false := by
          cases hval : aipMemTripleList (aipTriples eR) p.1 i.1 a.1
          · rfl
          · exact absurd (hmem.mp hval) heq
        simp only [heq, hf, Bool.false_eq_true, ↓reduceIte, zero_mul]
    · intro e' _ he'
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2
      have hge : ¬ I.numVerts * k + e'.1 * s + p.1 < I.numVerts * k := by omega
      have hltN : I.numVerts * k + e'.1 * s + p.1 < I.numVerts * k + I.tuples.length * s :=
        aipCol_lt_y I e' p
      have hsub : I.numVerts * k + e'.1 * s + p.1 - I.numVerts * k = e'.1 * s + p.1 := by omega
      have hdiv : (e'.1 * s + p.1) / s = e'.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt p.2, add_zero]
      have hne : e'.1 ≠ e.1 := fun h ↦ he' (Fin.ext h)
      simp only [aipMat, Matrix.of_apply, aipEntry, hnot1, hnot2, ↓reduceIte, hidx_eq,
        hidx_div, hidx_mod, hrem_div, hrem_mod, hge, hltN, hsub, hdiv, hne, decide_false,
        Bool.false_and, Bool.false_eq_true, zero_mul]
    · intro h; exact absurd (Finset.mem_univ e) h

private lemma exists_aipMat_mulVec_iff_acceptsBasicAIP {k r s : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (𝒜 : RelStruct (Fin k) r)
    (eR : Fin s ≃ @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
      (relStructStructure 𝒜) r RelStructRel.rel)
    (I : FinRelInstance r) :
    let triples := aipTriples (fun p ↦ (eR p).1)
    (∃ z : Fin (aipCols k s I) → ℤ,
      Matrix.mulVec (aipMat k r s triples I) z = aipRhs k r s triples I) ↔
      @PaperLib.FirstOrder.Language.AcceptsBasicAIP (relStructLanguage r) (Fin I.numVerts) (Fin k)
        (relStructStructure I.toRelStruct) (relStructStructure 𝒜) _ := by
  classical
  intro triples
  let _ : (relStructLanguage r).Structure (Fin I.numVerts) := relStructStructure I.toRelStruct
  let _ : (relStructLanguage r).Structure (Fin k) := relStructStructure 𝒜
  have hk0 : 0 < k := hk
  have hrk0 : 0 < r * k := Nat.mul_pos hr hk
  let zToX (z : Fin (aipCols k s I) → ℤ) (v : Fin I.numVerts) (a : Fin k) : ℤ :=
    z ⟨v.1 * k + a.1, aipCol_lt_x I v a⟩
  let zToY (z : Fin (aipCols k s I) → ℤ) (e : Fin I.tuples.length) (p : Fin s) : ℤ :=
    z ⟨I.numVerts * k + e.1 * s + p.1, aipCol_lt_y I e p⟩
  have hrow1 : ∀ (z : Fin (aipCols k s I) → ℤ) (v : Fin I.numVerts),
      Matrix.mulVec (aipMat k r s triples I) z ⟨v.1, by dsimp only [aipRows]; omega⟩ =
        ∑ a : Fin k, zToX z v a :=
    fun z v ↦ aipMat_mulVec_row1 hk triples I z v
  have hrow2 : ∀ (z : Fin (aipCols k s I) → ℤ) (e : Fin I.tuples.length),
      Matrix.mulVec (aipMat k r s triples I) z
        ⟨I.numVerts + e.1, by dsimp only [aipRows]; omega⟩ =
        ∑ p : Fin s, zToY z e p :=
    fun z e ↦ aipMat_mulVec_row2 triples I z e
  have hrow3 : ∀ (z : Fin (aipCols k s I) → ℤ) (e : Fin I.tuples.length) (i : Fin r) (a : Fin k),
      have hrowLt : I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 < aipRows k r I := by
        have : e.1 * r + i.1 < I.tuples.length * r := by nlinarith [e.2, i.2]
        have : (e.1 * r + i.1) * k + a.1 < I.tuples.length * r * k := by nlinarith [a.2]
        dsimp only [aipRows]; omega
      Matrix.mulVec (aipMat k r s triples I) z
        ⟨I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1, hrowLt⟩ =
        -zToX z (I.tuples[e.1] i) a +
          ∑ p : Fin s, if (eR p).1 i = a then zToY z e p else 0 :=
    fun z e i a ↦ aipMat_mulVec_row3 hk hr (fun p ↦ (eR p).1) I z e i a _
  have hrhs1 : ∀ (v : Fin I.numVerts),
      aipRhs k r s triples I ⟨v.1, by dsimp only [aipRows]; omega⟩ = 1 := fun v ↦ by
    simp [aipRhs, aipCols, aipEntry, v.2]
  have hrhs2 : ∀ (e : Fin I.tuples.length),
      aipRhs k r s triples I ⟨I.numVerts + e.1, by dsimp only [aipRows]; omega⟩ = 1 := fun e ↦ by
    have h1 : ¬ I.numVerts + e.1 < I.numVerts := by omega
    have h2 : I.numVerts + e.1 < I.numVerts + I.tuples.length := by omega
    simp [aipRhs, aipCols, aipEntry, h1, h2]
  have hrhs3 : ∀ (e : Fin I.tuples.length) (i : Fin r) (a : Fin k),
      have hrowLt : I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 < aipRows k r I := by
        have : e.1 * r + i.1 < I.tuples.length * r := by nlinarith [e.2, i.2]
        have : (e.1 * r + i.1) * k + a.1 < I.tuples.length * r * k := by nlinarith [a.2]
        dsimp only [aipRows]; omega
      aipRhs k r s triples I
        ⟨I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1, hrowLt⟩ = 0 := fun e i a ↦ by
    have h1 : ¬ I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 < I.numVerts := by omega
    have h2 : ¬ I.numVerts + I.tuples.length + (e.1 * r + i.1) * k + a.1 <
        I.numVerts + I.tuples.length := by omega
    have h3 : ¬ I.numVerts * k + I.tuples.length * s < I.numVerts * k := by omega
    simp [aipRhs, aipCols, aipEntry, h1, h2, h3]
  let V := I.numVerts
  let E := I.tuples.length
  let M := aipRows k r I
  let N := aipCols k s I
  constructor
  · rintro ⟨z, hz⟩
    rw [PaperLib.FirstOrder.Language.acceptsBasicAIP_iff]
    let pickIdx :
        @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin V)
          (relStructStructure I.toRelStruct) r RelStructRel.rel → Fin E := fun tx ↦
      have hmem : tx.1 ∈ I.tuples := tx.2
      ⟨(List.mem_iff_getElem.mp hmem).choose, (List.mem_iff_getElem.mp hmem).choose_spec.choose⟩
    have hpick : ∀ tx, I.tuples[(pickIdx tx).1]'(pickIdx tx).2 = tx.1 := fun tx ↦
      (List.mem_iff_getElem.mp tx.2).choose_spec.choose_spec
    refine ⟨{
      varVal := fun v a ↦ zToX z v a
      relVal := fun {n} R tx b ↦ match n, R with
        | _, RelStructRel.rel => zToY z (pickIdx tx) (eR.symm b)
      var_sum_eq_one := fun v ↦ by
        have hv := congrFun hz ⟨v.1, by dsimp only [M, aipRows, V, E]; omega⟩
        rw [hrow1 z v, hrhs1 v] at hv
        exact hv
      rel_sum_eq_one := fun {n} R tx ↦ match n, R with
        | _, RelStructRel.rel => by
          have hfin : ∑ᶠ b : @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
                (relStructStructure 𝒜) r RelStructRel.rel,
                zToY z (pickIdx tx) (eR.symm b) =
              ∑ p : Fin s, zToY z (pickIdx tx) p := by
            let _ : Fintype (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
              (relStructStructure 𝒜) r RelStructRel.rel) := Fintype.ofEquiv (Fin s) eR
            rw [finsum_eq_sum_of_fintype]
            exact (Fintype.sum_equiv eR (fun p ↦ zToY z (pickIdx tx) p) _ fun p ↦ by simp).symm
          rw [hfin]
          have he := congrFun hz ⟨V + (pickIdx tx).1, by dsimp only [M, aipRows, V, E]; omega⟩
          rw [hrow2 z (pickIdx tx), hrhs2 (pickIdx tx)] at he
          exact he
      marginal := fun {n} R tx i a ↦ match n, R with
        | _, RelStructRel.rel => by
          have hfin : (∑ᶠ b : @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
                (relStructStructure 𝒜) r RelStructRel.rel,
                Set.indicator { b | b.1 i = a } (fun b ↦ zToY z (pickIdx tx) (eR.symm b)) b) =
              ∑ p : Fin s, if (eR p).1 i = a then zToY z (pickIdx tx) p else 0 := by
            let _ : Fintype (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
              (relStructStructure 𝒜) r RelStructRel.rel) := Fintype.ofEquiv (Fin s) eR
            rw [finsum_eq_sum_of_fintype]
            refine (Fintype.sum_equiv eR _ _ fun p ↦ ?_).symm
            by_cases h : (eR p).1 i = a <;> simp [Set.indicator, h]
          rw [hfin]
          set e := pickIdx tx
          have hrowLt : V + E + (e.1 * r + i.1) * k + a.1 < M := by
            have h1 : (e.1 * r + i.1) * k + a.1 < E * r * k := by
              have : e.1 * r + i.1 < E * r := by nlinarith [e.2, i.2]
              nlinarith [a.2]
            dsimp only [M, aipRows, V, E] at h1 ⊢; omega
          have hm := congrFun hz ⟨V + E + (e.1 * r + i.1) * k + a.1, hrowLt⟩
          rw [hrow3 z e i a, hrhs3 e i a] at hm
          have htu : I.tuples[e.1] i = tx.1 i := congrFun (hpick tx) i
          rw [htu] at hm
          linarith }⟩
  · intro hacc
    rcases PaperLib.FirstOrder.Language.acceptsBasicAIP_iff.mp hacc with ⟨sol⟩
    let z : Fin N → ℤ := fun col ↦
      if hlt : col.1 < V * k then
        sol.varVal ⟨col.1 / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩
          ⟨col.1 % k, Nat.mod_lt col.1 hk0⟩
      else
        if hs0 : 0 < s then
          have he : (col.1 - V * k) / s < E := by
            refine Nat.div_lt_of_lt_mul ?_
            have hcol := col.2
            dsimp only [N, aipCols, V, E] at hcol hlt ⊢
            rw [Nat.mul_comm s I.tuples.length]; omega
          sol.relVal RelStructRel.rel
            ⟨I.tuples[(col.1 - V * k) / s], List.getElem_mem he⟩
            (eR ⟨(col.1 - V * k) % s, Nat.mod_lt _ hs0⟩)
        else 0
    have hzX : ∀ (v : Fin V) (a : Fin k), zToX z v a = sol.varVal v a := fun v a ↦ by
      have hlt : v.1 * k + a.1 < V * k := by nlinarith [v.2, a.2]
      have hdiv : (v.1 * k + a.1) / k = v.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hk0, Nat.div_eq_of_lt a.2, add_zero]
      have hmod : (v.1 * k + a.1) % k = a.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
      simp [zToX, z, hlt, hdiv, hmod]
    have hzY : ∀ (e : Fin E) (p : Fin s),
        zToY z e p = sol.relVal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩ (eR p) :=
      fun e p ↦ by
        have hs0 : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le p.1) p.2
        have hge : ¬ I.numVerts * k + e.1 * s + p.1 < I.numVerts * k := by omega
        have hsub : I.numVerts * k + e.1 * s + p.1 - I.numVerts * k = e.1 * s + p.1 := by omega
        have hdiv : (e.1 * s + p.1) / s = e.1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hs0, Nat.div_eq_of_lt p.2, add_zero]
        have hmod : (e.1 * s + p.1) % s = p.1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
        dsimp only [zToY, z, V, E]
        simp only [hge, ↓reduceDIte, hs0, hsub, hdiv, hmod]
    refine ⟨z, ?_⟩
    ext row
    by_cases h1 : row.1 < V
    · have hrow_eq : row = ⟨row.1, by dsimp only [M, aipRows, V, E]; omega⟩ := Fin.ext rfl
      rw [hrow_eq, hrow1 z ⟨row.1, h1⟩, hrhs1 ⟨row.1, h1⟩]
      simp only [hzX]
      exact sol.var_sum_eq_one ⟨row.1, h1⟩
    · by_cases h2 : row.1 < V + E
      · set e : Fin E := ⟨row.1 - V, by omega⟩
        have hrow_eq : row = ⟨V + e.1, by dsimp only [M, aipRows, V, E]; omega⟩ :=
          Fin.ext (by dsimp [e]; omega)
        rw [hrow_eq, hrow2 z e, hrhs2 e]
        simp only [hzY]
        let _ : Fintype (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
          (relStructStructure 𝒜) r RelStructRel.rel) := Fintype.ofEquiv (Fin s) eR
        have hsum_eq : ∑ p : Fin s,
              sol.relVal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩ (eR p) =
            ∑ᶠ b : @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
              (relStructStructure 𝒜) r RelStructRel.rel,
              sol.relVal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩ b := by
          rw [finsum_eq_sum_of_fintype]
          exact Fintype.sum_equiv eR _ _ fun _ ↦ rfl
        rw [hsum_eq]
        exact sol.rel_sum_eq_one RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩
      · set idx := row.1 - (V + E)
        have hidx_lt : idx < E * r * k := by
          have hlt := row.2
          dsimp only [M, aipRows, V, E, idx] at hlt ⊢
          omega
        have he_lt : idx / (r * k) < E := by
          refine Nat.div_lt_of_lt_mul ?_; rw [Nat.mul_comm, ← Nat.mul_assoc]; exact hidx_lt
        have hi_lt : (idx % (r * k)) / k < r := by
          refine Nat.div_lt_of_lt_mul ?_; rw [Nat.mul_comm k r]; exact Nat.mod_lt idx hrk0
        set e : Fin E := ⟨idx / (r * k), he_lt⟩
        set i : Fin r := ⟨(idx % (r * k)) / k, hi_lt⟩
        set a : Fin k := ⟨(idx % (r * k)) % k, Nat.mod_lt _ hk0⟩
        have hdecomp : V + E + (e.1 * r + i.1) * k + a.1 = row.1 := by
          have hdm1 : (r * k) * (idx / (r * k)) + idx % (r * k) = idx :=
            Nat.div_add_mod idx (r * k)
          have hdm2 : k * ((idx % (r * k)) / k) + (idx % (r * k)) % k = idx % (r * k) :=
            Nat.div_add_mod (idx % (r * k)) k
          have hidx_eq : (e.1 * r + i.1) * k + a.1 = idx := by
            dsimp only [e, i, a]
            calc (idx / (r * k) * r + idx % (r * k) / k) * k + idx % (r * k) % k
                = (r * k) * (idx / (r * k)) + (k * (idx % (r * k) / k) + idx % (r * k) % k) := by
                  ring
              _ = (r * k) * (idx / (r * k)) + idx % (r * k) := by rw [hdm2]
              _ = idx := hdm1
          dsimp only [idx] at hidx_eq
          omega
        have hrowLt : V + E + (e.1 * r + i.1) * k + a.1 < M := hdecomp ▸ row.2
        have hrow_eq : row = ⟨V + E + (e.1 * r + i.1) * k + a.1, hrowLt⟩ :=
          Fin.ext hdecomp.symm
        rw [hrow_eq, hrow3 z e i a, hrhs3 e i a]
        simp only [hzX, hzY]
        let _ : Fintype (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
          (relStructStructure 𝒜) r RelStructRel.rel) := Fintype.ofEquiv (Fin s) eR
        have hmarg := sol.marginal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩ i a
        have hsum_eq : (∑ p : Fin s,
              if (eR p).1 i = a then
                sol.relVal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩ (eR p)
              else 0) =
            ∑ᶠ b : @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
              (relStructStructure 𝒜) r RelStructRel.rel,
              Set.indicator { b | b.1 i = a }
                (sol.relVal RelStructRel.rel ⟨I.tuples[e.1], List.getElem_mem e.2⟩) b := by
          rw [finsum_eq_sum_of_fintype]
          refine Fintype.sum_equiv eR _ _ fun p ↦ ?_
          by_cases h : (eR p).1 i = a <;> simp [Set.indicator, h]
        rw [hsum_eq, hmarg]
        ring

/-- Barto--Bulín--Krokhin--Opršal and Brakensiek--Guruswami affine integer tractability theorem:
for finite single-relation templates `𝒜 : RelStruct (Fin k) r` and `ℬ : RelStruct (Fin l) r` with
`1 ≤ k`, `1 ≤ l`, `1 ≤ r`, and `HasRelHom 𝒜 ℬ`, any minion homomorphism from
$\mathscr{Z}_{\mathrm{aff}}$ into `relStructPolymorphismMinion 𝒜 ℬ hAB` implies that
$\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$ is solvable in deterministic polynomial time
(`PromiseInP`), proved unconditionally under standard Lean axioms via the Basic AIP relaxation
and polynomial-time integer linear system feasibility.

Literature:
- Libor Barto, Jakub Bulín, Andrei Krokhin, and Jakub Opršal, "Algebraic approach to promise
  constraint satisfaction", *J. ACM* 68(4), Art. 28, 2021, Theorem 7.9;
- Joshua Brakensiek and Venkatesan Guruswami, "Promise constraint satisfaction: Algebraic structure
  and a symmetric Boolean dichotomy", *SIAM J. Comput.* 50(6), 2021, pp. 1663--1700, Theorem 3.1.
-/
theorem bartoBulinKrokhinOprsal_aip_promiseInP {k l r : ℕ} (hk : 1 ≤ k) (_hl : 1 ≤ l)
    (hr : 1 ≤ r) (𝒜 : RelStruct (Fin k) r) (ℬ : RelStruct (Fin l) r)
    (hAB : HasRelHom 𝒜 ℬ)
    (haff : Nonempty (PaperLib.FirstOrder.Language.Minion.Hom
      PaperLib.FirstOrder.Language.zaffMinion (relStructPolymorphismMinion 𝒜 ℬ hAB))) :
    PromiseInP (encodeFinRelInstance r) (pcspYes 𝒜) (pcspNo ℬ) := by
  classical
  let _ : (relStructLanguage r).Structure (Fin k) := relStructStructure 𝒜
  let _ : (relStructLanguage r).Structure (Fin l) := relStructStructure ℬ
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let _ : Fintype (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
      (relStructStructure 𝒜) r RelStructRel.rel) := Fintype.ofFinite _
  let s : ℕ := Fintype.card (@PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
      (relStructStructure 𝒜) r RelStructRel.rel)
  let eR : Fin s ≃ @PaperLib.FirstOrder.Language.RelTuple (relStructLanguage r) (Fin k)
      (relStructStructure 𝒜) r RelStructRel.rel := (Fintype.equivFin _).symm
  let triples := aipTriples (fun p ↦ (eR p).1)
  let decider : FinRelInstance r → Bool := fun I ↦
    PaperLib.Computability.intLinearSystemFeasible (aipRows k r I) (aipCols k s I)
      (aipAugList k r s triples I)
  have hpoly : ComputableInPolyTime (encodeFinRelInstance r) encodeBool decider :=
    (((computableInPolyTime_aipRows (k := k) hr).prodMk
      (computableInPolyTime_aipCols (k := k) hr s)).prodMk
      (computableInPolyTime_aipAugList (k := k) hr s triples)).comp
      PaperLib.Computability.computableInPolyTime_intLinearSystemFeasible
  have hdec_iff : ∀ I : FinRelInstance r,
      decider I = true ↔
        @PaperLib.FirstOrder.Language.AcceptsBasicAIP (relStructLanguage r) (Fin I.numVerts) (Fin k)
          (relStructStructure I.toRelStruct) (relStructStructure 𝒜) _ := fun I ↦ by
    dsimp only [decider]
    rw [aipAugList_eq_encodeAugMatrix,
      PaperLib.Computability.intLinearSystemFeasible_eq_true_iff]
    exact exists_aipMat_mulVec_iff_acceptsBasicAIP hk hr 𝒜 eR I
  have hsolves :
      @PaperLib.FirstOrder.Language.MinionTestSolves (relStructLanguage r) _
        PaperLib.FirstOrder.Language.zaffMinion (Fin k) (Fin l)
        (relStructStructure 𝒜) (relStructStructure ℬ) _ :=
    (@PaperLib.FirstOrder.Language.minionTestSolves_iff_nonempty_minionHom (relStructLanguage r) _
      PaperLib.FirstOrder.Language.zaffMinion (Fin k) (Fin l)
      (relStructStructure 𝒜) (relStructStructure ℬ) _ _ _
      (isPCSPTemplate_relStruct hAB)).mpr haff
  refine promiseInP_iff.mpr ⟨decider, hpoly, fun I hI ↦ ?_, fun I hI ↦ ?_⟩
  · -- Soundness on yes-instances: `I → 𝒜` implies `MinionTest` implies `AcceptsBasicAIP`.
    let _ : (relStructLanguage r).Structure (Fin I.numVerts) := relStructStructure I.toRelStruct
    rw [hdec_iff I, PaperLib.FirstOrder.Language.acceptsBasicAIP_iff_minionTest_zaffMinion]
    rcases hasRelHom_iff.mp (mem_pcspYes_iff.mp hI) with ⟨f, hf⟩
    have hhom : Nonempty (FirstOrder.Language.Hom (relStructLanguage r) (Fin I.numVerts) (Fin k)) :=
      ⟨{ toFun := f
         map_fun' := fun {_} ↦ isEmptyElim
         map_rel' := fun {n} R x hx ↦ match n, R with
           | _, RelStructRel.rel => isRelHom_iff.mp hf x hx }⟩
    exact PaperLib.FirstOrder.Language.minionTest_complete
      PaperLib.FirstOrder.Language.zaffMinion hhom
  · -- Soundness on no-instances: `decider I = true` would yield `I → ℬ`, contradicting `pcspNo`.
    cases hd : decider I with
    | false => rfl
    | true =>
      exfalso
      let _ : (relStructLanguage r).Structure (Fin I.numVerts) := relStructStructure I.toRelStruct
      have hmt : PaperLib.FirstOrder.Language.MinionTest (relStructLanguage r)
          PaperLib.FirstOrder.Language.zaffMinion (Fin I.numVerts) (Fin k) :=
        PaperLib.FirstOrder.Language.acceptsBasicAIP_iff_minionTest_zaffMinion.mp
          ((hdec_iff I).mp hd)
      obtain ⟨g⟩ := (PaperLib.FirstOrder.Language.minionTestSolves_iff.mp hsolves)
        (Fin I.numVerts) hmt
      have hhom : HasRelHom I.toRelStruct ℬ :=
        hasRelHom_iff.mpr ⟨g.toFun, isRelHom_iff.mpr fun t ht ↦
          g.map_rel' RelStructRel.rel t ht⟩
      exact (mem_pcspNo_iff.mp hI) hhom

/-! ### Section 3: Boolean 1-in-3 vs. Not-All-Equal-2 Tractability Corollary -/

/-- Canonical Boolean 1-in-3 relation on `Fin 2` of arity `3`: exactly one entry equals `1`. -/
@[expose] def oneInThreeRelStruct : RelStruct (Fin 2) 3 where
  rel := {t | ∃! i : Fin 3, t i = 1}

/-- Definitional unfolding of `oneInThreeRelStruct`. -/
theorem oneInThreeRelStruct_def :
    oneInThreeRelStruct = ⟨{t : Fin 3 → Fin 2 | ∃! i : Fin 3, t i = 1}⟩ := by rfl

/-- Membership characterization for `oneInThreeRelStruct`. -/
@[simp, grind =]
theorem mem_oneInThreeRelStruct_iff {t : Fin 3 → Fin 2} :
    t ∈ oneInThreeRelStruct.rel ↔ ∃! i : Fin 3, t i = 1 := Iff.rfl

/-- Canonical Boolean Not-All-Equal-3 relation on `Fin 2` of arity `3`: not all three entries
are equal. -/
@[expose] def naeTwoRelStruct : RelStruct (Fin 2) 3 where
  rel := {t | ¬ ∀ i j : Fin 3, t i = t j}

/-- Definitional unfolding of `naeTwoRelStruct`. -/
theorem naeTwoRelStruct_def :
    naeTwoRelStruct = ⟨{t : Fin 3 → Fin 2 | ¬ ∀ i j : Fin 3, t i = t j}⟩ := by rfl

/-- Membership characterization for `naeTwoRelStruct`. -/
@[simp, grind =]
theorem mem_naeTwoRelStruct_iff {t : Fin 3 → Fin 2} :
    t ∈ naeTwoRelStruct.rel ↔ ¬ ∀ i j : Fin 3, t i = t j := Iff.rfl

/-- The identity map witnesses a relational homomorphism `oneInThreeRelStruct → naeTwoRelStruct`. -/
theorem hasRelHom_oneInThree_naeTwo :
    HasRelHom oneInThreeRelStruct naeTwoRelStruct := by
  refine hasRelHom_iff.mpr ⟨id, isRelHom_iff.mpr fun t ht ↦ ?_⟩
  rw [mem_oneInThreeRelStruct_iff] at ht
  rw [mem_naeTwoRelStruct_iff]
  rcases ht with ⟨i, hi, huniq⟩
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by fin_cases i <;> decide
  intro hall
  have hj1 : t j = 1 := (hall j i).trans hi
  exact hji (huniq j hj1)

/-- Integer affine threshold operation `Fin L → Fin 2 → Fin 2` associated with
`z : ZAffElem L`, outputting `1` iff the weighted integer sum of coordinates is at least `1`. -/
def oneInThreeNaeThreshold (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) : Fin 2 :=
  if (1 : ℤ) ≤ ∑ i : Fin L, z.1 i * (x i).1 then 1 else 0

/-- Definitional unfolding of `oneInThreeNaeThreshold`. -/
theorem oneInThreeNaeThreshold_def (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) :
    oneInThreeNaeThreshold L z x =
      if (1 : ℤ) ≤ ∑ i : Fin L, z.1 i * (x i).1 then 1 else 0 := by rfl

/-- Evaluation of `oneInThreeNaeThreshold` at `x : Fin L → Fin 2`. -/
@[simp, grind =]
theorem oneInThreeNaeThreshold_apply (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) :
    oneInThreeNaeThreshold L z x =
      if (1 : ℤ) ≤ ∑ i : Fin L, z.1 i * (x i).1 then 1 else 0 := by rfl

/-- Every `oneInThreeNaeThreshold L z` is a polymorphism of
`(oneInThreeRelStruct, naeTwoRelStruct)`. -/
theorem isPolymorphism_oneInThreeNaeThreshold {L : ℕ}
    (z : PaperLib.FirstOrder.Language.ZAffElem L) :
    IsPolymorphism oneInThreeRelStruct naeTwoRelStruct (oneInThreeNaeThreshold L z) := by
  rw [isPolymorphism_iff]
  intro M hM
  rw [mem_naeTwoRelStruct_iff]
  have hrow_sum : ∀ j : Fin L,
      ((M 0 j).1 : ℤ) + ((M 1 j).1 : ℤ) + ((M 2 j).1 : ℤ) = 1 := fun j ↦ by
    rcases mem_oneInThreeRelStruct_iff.mp (hM j) with ⟨i₀, hi₀, huniq⟩
    have hval : ∀ i : Fin 3, ((M i j).1 : ℤ) = if i = i₀ then 1 else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · have hne1 : (M i j).1 ≠ 1 := fun h ↦ hi (huniq i (Fin.ext h))
        have hlt : (M i j).1 < 2 := (M i j).2
        simp [hi]; omega
    rw [hval 0, hval 1, hval 2]
    fin_cases i₀ <;> decide
  let S : Fin 3 → ℤ := fun i ↦ ∑ j : Fin L, z.1 j * ((M i j).1 : ℤ)
  have hS_sum : S 0 + S 1 + S 2 = 1 := by
    calc S 0 + S 1 + S 2
        = ∑ j : Fin L, z.1 j * (((M 0 j).1 : ℤ) + ((M 1 j).1 : ℤ) + ((M 2 j).1 : ℤ)) := by
          simp only [S, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin L, z.1 j := Finset.sum_congr rfl fun j _ ↦ by rw [hrow_sum j, mul_one]
      _ = 1 := z.2
  intro hall
  have h01 : (if (1 : ℤ) ≤ S 0 then (1 : Fin 2) else 0) = if 1 ≤ S 1 then 1 else 0 := hall 0 1
  have h02 : (if (1 : ℤ) ≤ S 0 then (1 : Fin 2) else 0) = if 1 ≤ S 2 then 1 else 0 := hall 0 2
  by_cases hs0 : (1 : ℤ) ≤ S 0
  · have hs1 : (1 : ℤ) ≤ S 1 := by
      by_contra hns1; simp only [hs0, hns1, ↓reduceIte] at h01; cases h01
    have hs2 : (1 : ℤ) ≤ S 2 := by
      by_contra hns2; simp only [hs0, hns2, ↓reduceIte] at h02; cases h02
    linarith
  · have hs1 : ¬ (1 : ℤ) ≤ S 1 := fun h1 ↦ by
      simp only [hs0, h1, ↓reduceIte] at h01; cases h01
    have hs2 : ¬ (1 : ℤ) ≤ S 2 := fun h2 ↦ by
      simp only [hs0, h2, ↓reduceIte] at h02; cases h02
    linarith

/-- Canonical minion homomorphism $\mathscr{Z}_{\mathrm{aff}} \to
\mathrm{Pol}(\mathbf{1\text{-}in\text{-}3}, \mathbf{NAE}_2)$ via
`oneInThreeNaeThreshold`. -/
def zaffMinionHomOneInThreeNaeTwo :
    PaperLib.FirstOrder.Language.Minion.Hom PaperLib.FirstOrder.Language.zaffMinion
      (relStructPolymorphismMinion oneInThreeRelStruct naeTwoRelStruct
        hasRelHom_oneInThree_naeTwo) :=
  relStructMinionHomOfPolymorphismMap hasRelHom_oneInThree_naeTwo
    (fun {_} _ z ↦ oneInThreeNaeThreshold _ z)
    (fun _ z ↦ isPolymorphism_oneInThreeNaeThreshold z)
    (fun {L L'} _ _ π z x ↦ by
      dsimp only [oneInThreeNaeThreshold]
      rw [PaperLib.FirstOrder.Language.zaffMinion_minor_coe,
        sum_vecPushforward_mul π z.1 (fun i ↦ ((x i).1 : ℤ))]
      rfl)

/-- Polynomial-time tractability of $\mathrm{PCSP}(\mathbf{1\text{-}in\text{-}3}, \mathbf{NAE}_2)$,
derived from `bartoBulinKrokhinOprsal_aip_promiseInP` and `zaffMinionHomOneInThreeNaeTwo`. -/
theorem promiseInP_pcsp_oneInThree_naeTwo :
    PromiseInP (encodeFinRelInstance 3) (pcspYes oneInThreeRelStruct)
      (pcspNo naeTwoRelStruct) :=
  bartoBulinKrokhinOprsal_aip_promiseInP (by decide) (by decide) (by decide)
    oneInThreeRelStruct naeTwoRelStruct hasRelHom_oneInThree_naeTwo
    ⟨zaffMinionHomOneInThreeNaeTwo⟩

/-! ### Section 4: Standard-Axiom Positive, Negative, and Sharpness Theorems -/

/-- Integer affine parity operation on `Fin 2` associated with `z : ZAffElem L`: outputs `1` iff
the `z`-weighted sum of coordinates is odd. -/
def k2ParityAffineOp (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) : Fin 2 :=
  if (∑ i : Fin L, z.1 i * (x i).1) % 2 = 1 then 1 else 0

/-- Definitional unfolding of `k2ParityAffineOp`. -/
theorem k2ParityAffineOp_def (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) :
    k2ParityAffineOp L z x =
      if (∑ i : Fin L, z.1 i * (x i).1) % 2 = 1 then 1 else 0 := by rfl

/-- Evaluation of `k2ParityAffineOp` at `x : Fin L → Fin 2`. -/
@[simp, grind =]
theorem k2ParityAffineOp_apply (L : ℕ) (z : PaperLib.FirstOrder.Language.ZAffElem L)
    (x : Fin L → Fin 2) :
    k2ParityAffineOp L z x =
      if (∑ i : Fin L, z.1 i * (x i).1) % 2 = 1 then 1 else 0 := by rfl

/-- Every `k2ParityAffineOp L z` is a polymorphism of `(k2RelStruct, k2RelStruct)`. -/
theorem isPolymorphism_k2RelStruct_k2ParityAffineOp {L : ℕ}
    (z : PaperLib.FirstOrder.Language.ZAffElem L) :
    IsPolymorphism k2RelStruct k2RelStruct (k2ParityAffineOp L z) := by
  rw [isPolymorphism_iff]
  intro M hM
  rw [mem_k2RelStruct_iff]
  have hcol : ∀ j : Fin L, ((M 0 j).1 : ℤ) + ((M 1 j).1 : ℤ) = 1 := fun j ↦ by
    have hne := mem_k2RelStruct_iff.mp (hM j)
    have h0 := (M 0 j).2
    have h1 := (M 1 j).2
    have hne' : (M 0 j).1 ≠ (M 1 j).1 := fun h ↦ hne (Fin.ext h)
    omega
  let S : Fin 2 → ℤ := fun i ↦ ∑ j : Fin L, z.1 j * ((M i j).1 : ℤ)
  have hS_sum : S 0 + S 1 = 1 := by
    calc S 0 + S 1
        = ∑ j : Fin L, (z.1 j * ((M 0 j).1 : ℤ) + z.1 j * ((M 1 j).1 : ℤ)) := by
          simp only [S, ← Finset.sum_add_distrib]
      _ = ∑ j : Fin L, z.1 j * (((M 0 j).1 : ℤ) + ((M 1 j).1 : ℤ)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = ∑ j : Fin L, z.1 j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hcol j, mul_one]
      _ = 1 := z.2
  dsimp only [k2ParityAffineOp]
  change (if S 0 % 2 = 1 then (1 : Fin 2) else 0) ≠ if S 1 % 2 = 1 then 1 else 0
  split_ifs with h0 h1
  · omega
  · decide
  · decide
  · omega

/-- Canonical minion homomorphism $\mathscr{Z}_{\mathrm{aff}} \to \mathrm{Pol}(K_2, K_2)$
witnessed by `k2ParityAffineOp`. -/
def zaffMinionHomK2RelStruct :
    PaperLib.FirstOrder.Language.Minion.Hom PaperLib.FirstOrder.Language.zaffMinion
      (relStructPolymorphismMinion k2RelStruct k2RelStruct (HasRelHom.refl k2RelStruct)) :=
  relStructMinionHomOfPolymorphismMap (HasRelHom.refl k2RelStruct)
    (fun {_} _ z ↦ k2ParityAffineOp _ z)
    (fun _ z ↦ isPolymorphism_k2RelStruct_k2ParityAffineOp z)
    (fun {L L'} _ _ π z x ↦ by
      dsimp only [k2ParityAffineOp]
      rw [PaperLib.FirstOrder.Language.zaffMinion_minor_coe,
        sum_vecPushforward_mul π z.1 (fun i ↦ ((x i).1 : ℤ))]
      rfl)

/-- Unconditional positive base case (standard Lean axioms only): `(K_2, K_2)` admits a minion
homomorphism from $\mathscr{Z}_{\mathrm{aff}}$ and $\mathrm{PCSP}(K_2, K_2)$ lies in `PromiseInP`.
-/
theorem k2RelStruct_zaffMinionHom_and_promiseInP :
    Nonempty (PaperLib.FirstOrder.Language.Minion.Hom PaperLib.FirstOrder.Language.zaffMinion
      (relStructPolymorphismMinion k2RelStruct k2RelStruct (HasRelHom.refl k2RelStruct))) ∧
      PromiseInP (encodeFinRelInstance 2) (pcspYes k2RelStruct) (pcspNo k2RelStruct) :=
  ⟨⟨zaffMinionHomK2RelStruct⟩, promiseInP_pcsp_k2RelStruct⟩

/-- Unconditional negative obstruction (standard Lean axioms only): there exists no minion
homomorphism from $\mathscr{Z}_{\mathrm{aff}}$ into `Pol(K_3, K_3)`. -/
theorem isEmpty_zaffMinionHom_k3RelStruct :
    IsEmpty (PaperLib.FirstOrder.Language.Minion.Hom PaperLib.FirstOrder.Language.zaffMinion
      (relStructPolymorphismMinion k3RelStruct k3RelStruct (HasRelHom.refl k3RelStruct))) := by
  refine ⟨fun ξ ↦ ?_⟩
  let z : PaperLib.FirstOrder.Language.ZAffElem 3 := ⟨![1, -1, 1], by decide⟩
  let f := ξ.toFun (by decide : 0 < 3) z
  have hf_poly : IsPolymorphism k3RelStruct k3RelStruct (relStructPolymorphismFun f) :=
    isPolymorphism_of_relStructPolymorphism f
  obtain ⟨j, σ, hσ⟩ :=
    (isPolymorphism_k3RelStruct_iff (by decide : 1 ≤ 3) (relStructPolymorphismFun f)).mp hf_poly
  let u₁ : PaperLib.FirstOrder.Language.ZAffElem 1 := ⟨fun _ ↦ 1, by simp⟩
  let g := ξ.toFun (by decide : 0 < 1) u₁
  let π₁ : Fin 3 → Fin 1 := fun _ ↦ 0
  let π₂ : Fin 3 → Fin 2 := ![0, 0, 1]
  let π₃ : Fin 3 → Fin 2 := ![0, 1, 1]
  have hzeq₁ : PaperLib.FirstOrder.Language.zaffMinion.minor π₁ z = u₁ := by
    refine Subtype.ext (funext fun i ↦ ?_); fin_cases i
    simp only [PaperLib.FirstOrder.Language.zaffMinion_minor_coe,
      PaperLib.FirstOrder.Language.vecPushforward_apply, π₁, z, u₁]
    decide
  have hσg : ∀ c : Fin 3, relStructPolymorphismFun g (fun _ ↦ c) = σ c := fun c ↦ by
    have hmin := congrArg (fun q ↦ relStructPolymorphismFun q (fun _ ↦ c))
      (ξ.map_minor (by decide : 0 < 3) (by decide : 0 < 1) π₁ z)
    rw [hzeq₁] at hmin
    have hrhs : relStructPolymorphismFun
        ((relStructPolymorphismMinion k3RelStruct k3RelStruct
          (HasRelHom.refl k3RelStruct)).minor π₁ f) (fun _ ↦ c) =
        relStructPolymorphismFun f (fun _ ↦ c) := rfl
    rw [hrhs, hσ (fun _ ↦ c)] at hmin
    exact hmin
  have hminor_eval : ∀ (π : Fin 3 → Fin 2) (k : Fin 2),
      PaperLib.FirstOrder.Language.zaffMinion.minor π z =
        PaperLib.FirstOrder.Language.zaffMinion.minor (fun _ : Fin 1 ↦ k) u₁ →
      ∀ y : Fin 2 → Fin 3, σ (y (π j)) = σ (y k) := fun π k hz y ↦ by
    have h1 := congrArg (fun q ↦ relStructPolymorphismFun q y)
      (ξ.map_minor (by decide : 0 < 3) (by decide : 0 < 2) π z)
    have h2 := congrArg (fun q ↦ relStructPolymorphismFun q y)
      (ξ.map_minor (by decide : 0 < 1) (by decide : 0 < 2) (fun _ : Fin 1 ↦ k) u₁)
    rw [hz] at h1
    have h12 := h1.symm.trans h2
    change relStructPolymorphismFun f (y ∘ π) = relStructPolymorphismFun g (fun _ ↦ y k) at h12
    rwa [hσ (y ∘ π), hσg (y k)] at h12
  have hz₂ : PaperLib.FirstOrder.Language.zaffMinion.minor π₂ z =
      PaperLib.FirstOrder.Language.zaffMinion.minor (fun _ : Fin 1 ↦ (1 : Fin 2)) u₁ := by
    refine Subtype.ext (funext fun i ↦ ?_); fin_cases i <;>
      (simp only [PaperLib.FirstOrder.Language.zaffMinion_minor_coe,
        PaperLib.FirstOrder.Language.vecPushforward_apply, π₂, z, u₁]; decide)
  have hz₃ : PaperLib.FirstOrder.Language.zaffMinion.minor π₃ z =
      PaperLib.FirstOrder.Language.zaffMinion.minor (fun _ : Fin 1 ↦ (0 : Fin 2)) u₁ := by
    refine Subtype.ext (funext fun i ↦ ?_); fin_cases i <;>
      (simp only [PaperLib.FirstOrder.Language.zaffMinion_minor_coe,
        PaperLib.FirstOrder.Language.vecPushforward_apply, π₃, z, u₁]; decide)
  have heq₂ : π₂ j = 1 := by
    have h := σ.injective (hminor_eval π₂ 1 hz₂ ![0, 1])
    fin_cases j <;> simp only [π₂, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢ <;>
      first | exact absurd h (by decide) | rfl
  have heq₃ : π₃ j = 0 := by
    have h := σ.injective (hminor_eval π₃ 0 hz₃ ![0, 1])
    fin_cases j <;> simp only [π₃, Matrix.cons_val_zero] at h ⊢ <;>
      first | exact absurd h (by decide) | rfl
  fin_cases j
  · exact absurd heq₂ (by decide)
  · exact absurd heq₂ (by decide)
  · exact absurd heq₃ (by decide)

private lemma evalsTo_unique {σ : Type*} {f : σ → Option σ} {a c₁ c₂ : σ}
    (h₁ : StateTransition.EvalsTo f a (some c₁)) (h₂ : StateTransition.EvalsTo f a (some c₂))
    (hfc₁ : f c₁ = none) (hfc₂ : f c₂ = none) : c₁ = c₂ := by
  rcases h₁ with ⟨s₁, hs₁⟩
  rcases h₂ with ⟨s₂, hs₂⟩
  have hnone : ∀ {c : σ}, f c = none → ∀ k, (flip bind f)^[k + 1] (some c) = none := by
    intro c hc k; rw [Function.iterate_succ_apply]; change (flip bind f)^[k] (f c) = none; rw [hc]
    induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply]; exact ih
  have hlt_absurd : ∀ {s₁ s₂ : ℕ} {c₁ c₂ : σ}, s₁ < s₂ → f c₁ = none →
      (flip bind f)^[s₁] (some a) = some c₁ → (flip bind f)^[s₂] (some a) = some c₂ →
      False := fun {s₁ s₂ c₁ c₂} hlt hfc h1 h2 ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hk, show s₁ + k + 1 = (k + 1) + s₁ by omega, Function.iterate_add_apply, h1,
      hnone hfc k] at h2
    cases h2
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd hlt (fun h ↦ hlt_absurd h hfc₁ hs₁ hs₂)
  · exact Option.some.inj (hs₁.symm.trans hs₂)
  · exact absurd hgt (fun h ↦ hlt_absurd h hfc₂ hs₂ hs₁)

/-- Sharpness guard for the arity hypothesis `hr : 1 ≤ r`: at arity `r = 0`, the encoding
`encodeFinRelInstance 0` discards the tuple list length, so two distinct `0`-ary instances
(empty vs. nonempty tuple list over `∅`) have identical encodings and cannot be separated by
any `PromiseInP` decider. -/
theorem not_promiseInP_zero_arity :
    ¬ PromiseInP (encodeFinRelInstance 0) (pcspYes (⟨∅⟩ : RelStruct (Fin 2) 0))
      (pcspNo (⟨∅⟩ : RelStruct (Fin 2) 0)) := by
  intro hp
  rcases promiseInP_iff.mp hp with ⟨d, hd_poly, hyes, hno⟩
  let I₀ : FinRelInstance 0 := ⟨0, []⟩
  let I₁ : FinRelInstance 0 := ⟨0, [Fin.elim0]⟩
  have hI₀ : I₀ ∈ pcspYes (⟨∅⟩ : RelStruct (Fin 2) 0) :=
    mem_pcspYes_iff.mpr (hasRelHom_iff.mpr
      ⟨Fin.elim0, isRelHom_iff.mpr fun _ ht ↦ by simp [I₀] at ht⟩)
  have hI₁ : I₁ ∈ pcspNo (⟨∅⟩ : RelStruct (Fin 2) 0) :=
    mem_pcspNo_iff.mpr fun hhom ↦ by
      rcases hasRelHom_iff.mp hhom with ⟨h, hh⟩
      exact isRelHom_iff.mp hh Fin.elim0 (by simp [I₁])
  have henc : encodeFinRelInstance 0 I₀ = encodeFinRelInstance 0 I₁ := by
    rw [encodeFinRelInstance_def, encodeFinRelInstance_def]
    simp [I₀, I₁]
  rcases computableInPolyTime_iff.mp hd_poly with ⟨M⟩
  have ho1 := (M.outputsFun I₁).toTM2Outputs
  rw [← henc] at ho1
  have hcfg := evalsTo_unique (M.outputsFun I₀).toTM2Outputs ho1 rfl rfl
  have hstk := congrArg (fun c : M.tm.Cfg ↦ c.stk M.tm.k₁) hcfg
  simp only [Turing.haltList, ↓reduceDIte] at hstk
  have hencBool : encodeBool (d I₀) = encodeBool (d I₁) :=
    List.map_injective_iff.mpr M.outputAlphabet.symm.injective hstk
  have hd_eq : d I₀ = d I₁ := by
    rw [← decode_encodeBool (d I₀), hencBool, decode_encodeBool]
  rw [hyes I₀ hI₀, hno I₁ hI₁] at hd_eq
  cases hd_eq

end Computability

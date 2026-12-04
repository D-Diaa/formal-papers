module

public import PaperLib.Computability.Complexity.TemporalCSPGadgets
public import PaperLib.Computability.Complexity.TemporalCSPComplexity
public import PaperLib.Logic.Temporal.EqualityDichotomy
public import PaperLib.Logic.Temporal.PpDichotomy
public import PaperLib.Logic.Temporal.BetwDichotomy
import PaperLib.Logic.Temporal.NormalForms
import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Complexity.Problems.EUThreeSAT
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction.Guard
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Completeness of Hard Temporal Constraint Satisfaction Problems

This module completes the unconditional NP-completeness half of the Bodirsky–Kára temporal CSP
dichotomy under standard Lean axioms (with no megatheorems):

1. **Equality CSP hardness gadgets** (`npHard_of_ppDef_eqT3`, `npHard_of_ppDef_eqT4`):
   polynomial-time reductions from `NAEEUThreeSAT` and `EUThreeSAT` for permutation-invariant
   structures on `ℚ` that pp-define `relNe` together with a ternary or quaternary equality
   disjunction relation.
2. **Temporal CSP NP-completeness** (`temporal_csp_npComplete_of_not_canonical_polymorphism`):
   combines `structureCSP_temporal_mem_NP`, `temporal_endomorphism_classification`,
   `equality_dichotomy_not_opLl`, `pp_preserved_temporal_dichotomy`,
   `lt_not_pp_not_ll_implies_ppDef_betw`, and all temporal/equality hardness gadgets.

## Main results

* `PaperLib.CSP.npHard_of_ppDef_eqT3`: NP-hardness from `(relNe, T_3eq)` in equality CSPs.
* `PaperLib.CSP.npHard_of_ppDef_eqT4`: NP-hardness from `(relNe, T_4eq)` in equality CSPs.
* `PaperLib.CSP.temporal_csp_npComplete_of_not_canonical_polymorphism`: unconditional
  NP-completeness of every finite-signature temporal CSP lacking a constant endomorphism and all
  eight canonical binary polymorphisms (`min`, `mi`, `mx`, `ll`, and their duals).

## References

* M. Bodirsky and J. Kára, "The complexity of temporal constraint satisfaction problems",
  *Journal of the ACM* 57(2), Article 9, 2010 (DOI: 10.1145/1667053.1667058), Theorem 50.
* M. Bodirsky and J. Kára, "The complexity of equality constraint languages",
  *Theory of Computing Systems* 43(2):136–158, 2008.
-/

public section

namespace PaperLib.CSP

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal

section EqualityHardnessGadgets

private def eqLitIdx (l : Literal ℕ) : ℕ :=
  if l.2 then 4 * l.1 + 4 else 4 * l.1 + 6

private theorem computableInPolyTime_eqLitIdx {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInPolyTime f encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => eqLitIdx (f x)) encIn encNat := by
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hf
  have hp := (ComputableInPolyTime.snd encNat encBool).comp hf
  have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
  exact ComputableInPolyTime.ite hp
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6))

private theorem computableInPolyTime_l2 {α : Type} {encIn : α ↪ List Bool}
    {a b : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha
    (ComputableInPolyTime.cons' hb (ComputableInPolyTime.const (encOut := encList encNat) []))

private theorem computableInPolyTime_l3 {α : Type} {encIn : α ↪ List Bool}
    {a b c : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha (computableInPolyTime_l2 hb hc)

private theorem computableInPolyTime_l4 {α : Type} {encIn : α ↪ List Bool}
    {a b c d : α → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) (hb : ComputableInPolyTime b encIn encNat)
    (hc : ComputableInPolyTime c encIn encNat) (hd : ComputableInPolyTime d encIn encNat) :
    ComputableInPolyTime (fun x => [a x, b x, c x, d x]) encIn (encList encNat) :=
  ComputableInPolyTime.cons' ha (computableInPolyTime_l3 hb hc hd)

private theorem computableInPolyTime_mkC' {α Rel : Type} {encIn : α ↪ List Bool}
    (encRel : Rel ↪ List Bool) (r : Rel) {sc : α → List ℕ}
    (hsc : ComputableInPolyTime sc encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (⟨r, sc x⟩ : Constraint Rel ℕ)) encIn
      (encConstraint encRel encNat) :=
  encConstraint_mk_polyTime (ComputableInPolyTime.const (encOut := encRel) r) hsc

private theorem mem_of_same_kernel_perm {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    (hperm : IsPreservedByAllPermutations L ℚ) {k : ℕ} {T : Set (Fin k → ℚ)}
    (hT_pp : IsPPDefinable L ℚ T) {x y : Fin k → ℚ}
    (hker : ∀ i j : Fin k, x i = x j ↔ y i = y j) (hx : x ∈ T) : y ∈ T := by
  classical
  let S : Finset ℚ := Finset.univ.image x
  let f : ℚ → ℚ := fun q => if h : ∃ i : Fin k, x i = q then y h.choose else 0
  have hf_eq : ∀ i : Fin k, f (x i) = y i := fun i => by
    have hex : ∃ j : Fin k, x j = x i := ⟨i, rfl⟩
    simp only [f, hex, ↓reduceDIte]
    exact (hker hex.choose i).mp hex.choose_spec
  have hinj : Set.InjOn f S := by
    intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    rw [hf_eq i, hf_eq j] at hab
    exact (hker i j).mpr hab
  let Tfin : Finset ℚ := S.image f
  have hcardST : Tfin.card = S.card := Finset.card_image_of_injOn hinj
  have hcard_diff : (Tfin \ S).card = (S \ Tfin).card := by
    have h1 := Finset.card_sdiff_add_card_inter Tfin S
    have h2 := Finset.card_sdiff_add_card_inter S Tfin
    rw [Finset.inter_comm] at h1
    omega
  let e1 : S ≃ Tfin := Equiv.ofBijective
    (fun a => ⟨f a.1, Finset.mem_image_of_mem f a.2⟩)
    ⟨fun a b h => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val h)),
     fun b => by
       obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp b.2
       exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  let e2 : {q // q ∈ Tfin \ S} ≃ {q // q ∈ S \ Tfin} :=
    Fintype.equivOfCardEq (by simp [hcard_diff])
  let π : Equiv.Perm ℚ :=
    { toFun := fun q =>
        if hq : q ∈ S then f q
        else if hqt : q ∈ Tfin then (e2 ⟨q, Finset.mem_sdiff.mpr ⟨hqt, hq⟩⟩).1
        else q
      invFun := fun q =>
        if hqt : q ∈ Tfin then (e1.symm ⟨q, hqt⟩).1
        else if hqs : q ∈ S then (e2.symm ⟨q, Finset.mem_sdiff.mpr ⟨hqs, hqt⟩⟩).1
        else q
      left_inv := fun q => by
        by_cases hq : q ∈ S
        · have hft : f q ∈ Tfin := Finset.mem_image_of_mem f hq
          have heq : (⟨f q, hft⟩ : Tfin) = e1 ⟨q, hq⟩ := rfl
          simp only [hq, ↓reduceDIte, hft, heq, Equiv.symm_apply_apply]
        · by_cases hqt : q ∈ Tfin
          · have hmem := (e2 ⟨q, Finset.mem_sdiff.mpr ⟨hqt, hq⟩⟩).2
            obtain ⟨hS, hnT⟩ := Finset.mem_sdiff.mp hmem
            simp only [hq, hqt, hnT, hS, ↓reduceDIte]
            exact congrArg Subtype.val (e2.symm_apply_apply ⟨q, Finset.mem_sdiff.mpr ⟨hqt, hq⟩⟩)
          · simp only [hq, hqt, ↓reduceDIte]
      right_inv := fun q => by
        by_cases hqt : q ∈ Tfin
        · have hS := (e1.symm ⟨q, hqt⟩).2
          simp only [hqt, hS, ↓reduceDIte]
          exact congrArg Subtype.val (e1.apply_symm_apply ⟨q, hqt⟩)
        · by_cases hqs : q ∈ S
          · have hmem := (e2.symm ⟨q, Finset.mem_sdiff.mpr ⟨hqs, hqt⟩⟩).2
            obtain ⟨hT, hnS⟩ := Finset.mem_sdiff.mp hmem
            simp only [hqt, hqs, hnS, hT, ↓reduceDIte]
            exact congrArg Subtype.val (e2.apply_symm_apply ⟨q, Finset.mem_sdiff.mpr ⟨hqs, hqt⟩⟩)
          · simp only [hqt, hqs, ↓reduceDIte] }
  have hπ : ∀ q ∈ S, π q = f q := fun q hq => by simp [π, hq]
  obtain ⟨g, hg⟩ := hperm π
  have hpol : IsStructurePolymorphism L (fun u : Fin 1 → ℚ => π (u 0)) := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro m r rows hrows
    have h := (g.map_rel r (rows 0)).mpr (hrows 0)
    have heq : (fun i : Fin m => (fun u : Fin 1 → ℚ => π (u 0)) (fun j => rows j i)) =
        g ∘ rows 0 := funext fun i => (hg (rows 0 i)).symm
    exact heq ▸ h
  have hpres := hT_pp.isPolymorphism le_rfl hpol (fun _ => x) (fun _ => hx)
  have heq : (fun i : Fin k => π (x i)) = y := by
    ext i
    rw [hπ (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i)), hf_eq i]
  exact heq ▸ hpres

private theorem evalNAE_exactThree_iff' (σ : ℕ → Bool) (φ : CNF ℕ)
    (hex : φ.IsExactThreeDistinct) :
    φ.evalNAE σ = true ↔
      ∀ c ∈ φ,
        let l0 := c.getD 0 (0, false)
        let l1 := c.getD 1 (0, false)
        let l2 := c.getD 2 (0, false)
        ¬(l0.eval σ = l1.eval σ ∧ l1.eval σ = l2.eval σ) := by
  simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩ c hc
    obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
    have ha := h1 _ hc; have hb := h2 _ hc
    simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Literal.eval_complement] at ha hb ⊢
    cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all
  · intro hall
    constructor <;> intro c hc
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all
    · obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex c hc)
      have h := hall _ hc
      simp only [List.getD, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
        Literal.eval_complement] at h ⊢
      cases h0 : a.eval σ <;> cases h1' : b.eval σ <;> cases h2' : d.eval σ <;> simp_all

private inductive EqT3Rel : ℕ → Type where
  | ne : EqT3Rel 2
  | t3 : EqT3Rel 3
  deriving DecidableEq

private abbrev EqT3Lang : Language.{0, 0} :=
  ⟨fun _ => Empty, EqT3Rel⟩

private instance : EqT3Lang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym EqT3Lang) := by
  let f : AtomSym EqT3Lang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .ne => 2 | .rel _ .t3 => 3
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl | eq => simp [f] at h | rel _ r => cases r <;> simp [f] at h
  | eq =>
    cases b with
    | falsum => simp [f] at h | eq => rfl | rel _ r => cases r <;> simp [f] at h
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at h
    | eq => simp [f] at h
    | rel _ r2 => cases r2 <;> first | rfl | simp [f] at h

private noncomputable def encEqT3Atom : AtomSym EqT3Lang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true]
    | .rel _ .ne => [false, false] | .rel _ .t3 => [false, true], fun a b h => by
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl | eq => simp at h | rel _ r => cases r <;> simp at h
    | eq =>
      cases b with
      | falsum => simp at h | eq => rfl | rel _ r => cases r <;> simp at h
    | rel _ r1 =>
      cases r1 <;> cases b with
      | falsum => simp at h
      | eq => simp at h
      | rel _ r2 => cases r2 <;> first | rfl | simp at h⟩

/-- Any permutation-invariant finite-signature structure on `ℚ` that pp-defines `relNe` and a
ternary equality disjunction `T` containing `![0, 0, 1]` and `![1, 0, 0]` has an `NPHard` CSP. -/
theorem npHard_of_ppDef_eqT3 {L : Language.{0, 0}} [L.IsRelational]
    [L.Structure ℚ] (enc : AtomSym L ↪ List Bool)
    (hperm : IsPreservedByAllPermutations L ℚ)
    (hne_pp : IsPPDefinable L ℚ relNe)
    {T : Set (Fin 3 → ℚ)} (hT_pp : IsPPDefinable L ℚ T)
    (h001 : ![(0 : ℚ), 0, 1] ∈ T) (h100 : ![(1 : ℚ), 0, 0] ∈ T)
    (hT_imp : ∀ x ∈ T, x 0 = x 1 ∨ x 1 = x 2) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  let _ : EqT3Lang.Structure ℚ :=
    { funMap := fun fn => isEmptyElim fn
      RelMap := fun
        | .ne, x => x ∈ relNe
        | .t3, x => x ∈ T }
  have hT_ab : ∀ {a b : ℚ}, a ≠ b → ![a, a, b] ∈ T := fun hab =>
    mem_of_same_kernel_perm hperm hT_pp (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]) h001
  have hT_ba : ∀ {a b : ℚ}, a ≠ b → ![a, b, b] ∈ T := fun hab =>
    mem_of_same_kernel_perm hperm hT_pp (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]) h100
  let compile (φ : CNF ℕ) : CSP (AtomSym EqT3Lang) ℕ :=
    [⟨.rel 2 .ne, [0, 1]⟩, ⟨.rel 2 .ne, [0, 2]⟩, ⟨.rel 2 .ne, [1, 2]⟩] ++
    (φ.vars.flatMap fun v =>
      [⟨.rel 3 .t3, [0, 4 * v + 4, 1]⟩, ⟨.rel 3 .t3, [0, 4 * v + 6, 1]⟩,
       ⟨.rel 2 .ne, [4 * v + 4, 4 * v + 6]⟩]) ++
    (φ.zipIdx.flatMap fun cj =>
      let w0 := 8 * cj.2 + 3
      let w1 := 8 * cj.2 + 5
      let w2 := 8 * cj.2 + 7
      [⟨.rel 2 .ne, [w0, w1]⟩, ⟨.rel 2 .ne, [w0, w2]⟩, ⟨.rel 2 .ne, [w1, w2]⟩,
       ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 0 (0, false)), w0, 2]⟩,
       ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 1 (0, false)), w1, 2]⟩,
       ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 2 (0, false)), w2, 2]⟩])
  have hcomp_poly : ComputableInPolyTime compile encCNF (encCSP encEqT3Atom encNat) := by
    unfold encCSP
    have hhead : ComputableInPolyTime
        (fun _ : CNF ℕ => ([⟨.rel 2 .ne, [0, 1]⟩, ⟨.rel 2 .ne, [0, 2]⟩,
          ⟨.rel 2 .ne, [1, 2]⟩] : CSP (AtomSym EqT3Lang) ℕ))
        encCNF (encList (encConstraint encEqT3Atom encNat)) :=
      ComputableInPolyTime.const _
    have hvars : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.flatMap fun v =>
          ([⟨.rel 3 .t3, [0, 4 * v + 4, 1]⟩, ⟨.rel 3 .t3, [0, 4 * v + 6, 1]⟩,
            ⟨.rel 2 .ne, [4 * v + 4, 4 * v + 6]⟩] : CSP (AtomSym EqT3Lang) ℕ))
        encCNF (encList (encConstraint encEqT3Atom encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_vars ?_
      have hv := ComputableInPolyTime.snd encCNF encNat
      have h4v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hv
      have hp := ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 4)
      have hn := ComputableInPolyTime.binary_add' h4v (ComputableInPolyTime.const 6)
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_mkC' encEqT3Atom (.rel 3 .t3)
          (computableInPolyTime_l3 (ComputableInPolyTime.const 0) hp
            (ComputableInPolyTime.const 1)))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkC' encEqT3Atom (.rel 3 .t3)
            (computableInPolyTime_l3 (ComputableInPolyTime.const 0) hn
              (ComputableInPolyTime.const 1)))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_mkC' encEqT3Atom (.rel 2 .ne) (computableInPolyTime_l2 hp hn))
            (ComputableInPolyTime.const (encOut := encList (encConstraint encEqT3Atom encNat)) [])))
    have hcls : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.zipIdx.flatMap fun cj =>
          ([⟨.rel 2 .ne, [8 * cj.2 + 3, 8 * cj.2 + 5]⟩,
            ⟨.rel 2 .ne, [8 * cj.2 + 3, 8 * cj.2 + 7]⟩,
            ⟨.rel 2 .ne, [8 * cj.2 + 5, 8 * cj.2 + 7]⟩,
            ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 0 (0, false)), 8 * cj.2 + 3, 2]⟩,
            ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 1 (0, false)), 8 * cj.2 + 5, 2]⟩,
            ⟨.rel 3 .t3, [eqLitIdx (cj.1.getD 2 (0, false)), 8 * cj.2 + 7, 2]⟩] :
            CSP (AtomSym EqT3Lang) ℕ))
        encCNF (encList (encConstraint encEqT3Atom encNat)) := by
      let encC := encList (encPair encNat encBool)
      let encZ := encPair encC encUnary
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.zipIdx encC) ?_
      have hcj := ComputableInPolyTime.snd encCNF encZ
      have hcl := (ComputableInPolyTime.fst encC encUnary).comp hcj
      have hj := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encC encUnary).comp hcj)
      have h8j := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hj
      have hw0 := ComputableInPolyTime.binary_add' h8j (ComputableInPolyTime.const 3)
      have hw1 := ComputableInPolyTime.binary_add' h8j (ComputableInPolyTime.const 5)
      have hw2 := ComputableInPolyTime.binary_add' h8j (ComputableInPolyTime.const 7)
      have hl (i : ℕ) := computableInPolyTime_eqLitIdx
        ((EUThreeSAT.computableInPolyTime_literalAt i).comp hcl)
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_mkC' encEqT3Atom (.rel 2 .ne) (computableInPolyTime_l2 hw0 hw1))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkC' encEqT3Atom (.rel 2 .ne) (computableInPolyTime_l2 hw0 hw2))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_mkC' encEqT3Atom (.rel 2 .ne) (computableInPolyTime_l2 hw1 hw2))
            (ComputableInPolyTime.cons'
              (computableInPolyTime_mkC' encEqT3Atom (.rel 3 .t3)
                (computableInPolyTime_l3 (hl 0) hw0 (ComputableInPolyTime.const 2)))
              (ComputableInPolyTime.cons'
                (computableInPolyTime_mkC' encEqT3Atom (.rel 3 .t3)
                  (computableInPolyTime_l3 (hl 1) hw1 (ComputableInPolyTime.const 2)))
                (ComputableInPolyTime.cons'
                  (computableInPolyTime_mkC' encEqT3Atom (.rel 3 .t3)
                    (computableInPolyTime_l3 (hl 2) hw2 (ComputableInPolyTime.const 2)))
                  (ComputableInPolyTime.const
                    (encOut := encList (encConstraint encEqT3Atom encNat)) []))))))
    exact ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hhead hvars) hcls
  let reject : CSP (AtomSym EqT3Lang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP EqT3Lang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hred : PolyTimeReducible encCNF (encCSP encEqT3Atom encNat)
      NAEEUThreeSAT (StructureCSP EqT3Lang ℚ) := by
    refine PolyTimeReducible.of_guard reject EUThreeSAT.computableInPolyTime_syntaxCheck
      hcomp_poly hrej fun φ => ?_
    rw [EUThreeSAT.syntaxCheck_iff]
    constructor
    · rintro ⟨hex, τ, hτ⟩
      refine ⟨hex, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · rfl
            · rcases List.mem_cons.mp h1' with rfl | h1''
              · rfl
              · rw [List.mem_singleton.mp h1'']; rfl
          · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
            rcases List.mem_cons.mp hm with rfl | hm'
            · rfl
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · rfl
              · rw [List.mem_singleton.mp hm'']; rfl
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h3
          rcases List.mem_cons.mp hm with rfl | hm1
          · rfl
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · rfl
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · rfl
              · rcases List.mem_cons.mp hm3 with rfl | hm4
                · rfl
                · rcases List.mem_cons.mp hm4 with rfl | hm5
                  · rfl
                  · rw [List.mem_singleton.mp hm5]; rfl
      · let wVal (j r : ℕ) : ℚ :=
          match φ[j]? with
          | none => (r : ℚ)
          | some cl =>
            let b0 := (cl.getD 0 (0, false)).eval τ
            let b1 := (cl.getD 1 (0, false)).eval τ
            let b2 := (cl.getD 2 (0, false)).eval τ
            if b0 != b1 then
              if r = 0 then (if b0 then 1 else 0) else if r = 1 then (if b1 then 1 else 0) else 2
            else
              if r = 0 then (if b0 then 1 else 0) else if r = 1 then 2 else (if b2 then 1 else 0)
        let σ : ℕ → ℚ := fun n =>
          if n = 0 then 0
          else if n = 1 then 1
          else if n = 2 then 2
          else if n % 2 = 1 then wVal ((n - 3) / 8) (((n - 3) % 8) / 2)
          else if n % 4 = 0 then (if τ ((n - 4) / 4) then 1 else 0)
          else (if τ ((n - 6) / 4) then 0 else 1)
        have hσ0 : σ 0 = 0 := rfl
        have hσ1 : σ 1 = 1 := rfl
        have hσ2 : σ 2 = 2 := rfl
        have hσpos : ∀ v, σ (4 * v + 4) = if τ v then 1 else 0 := fun v => by
          have h0 : 4 * v + 4 ≠ 0 := by omega
          have h1 : 4 * v + 4 ≠ 1 := by omega
          have h2 : 4 * v + 4 ≠ 2 := by omega
          have h3 : (4 * v + 4) % 2 ≠ 1 := by omega
          have h4 : (4 * v + 4) % 4 = 0 := by omega
          have h5 : (4 * v + 4 - 4) / 4 = v := by omega
          simp only [σ, h0, h1, h2, h3, h4, h5, ↓reduceIte]
        have hσneg : ∀ v, σ (4 * v + 6) = if τ v then 0 else 1 := fun v => by
          have h0 : 4 * v + 6 ≠ 0 := by omega
          have h1 : 4 * v + 6 ≠ 1 := by omega
          have h2 : 4 * v + 6 ≠ 2 := by omega
          have h3 : (4 * v + 6) % 2 ≠ 1 := by omega
          have h4 : (4 * v + 6) % 4 ≠ 0 := by omega
          have h5 : (4 * v + 6 - 6) / 4 = v := by omega
          simp only [σ, h0, h1, h2, h3, h4, h5, ↓reduceIte]
        have hσw0 : ∀ j, σ (8 * j + 3) = wVal j 0 := fun j => by
          have h0 : 8 * j + 3 ≠ 0 := by omega
          have h1 : 8 * j + 3 ≠ 1 := by omega
          have h2 : 8 * j + 3 ≠ 2 := by omega
          have h3 : (8 * j + 3) % 2 = 1 := by omega
          have h4 : (8 * j + 3 - 3) / 8 = j := by omega
          have h5 : ((8 * j + 3 - 3) % 8) / 2 = 0 := by omega
          simp only [σ, h0, h1, h2, h3, ↓reduceIte, h4, h5]
        have hσw1 : ∀ j, σ (8 * j + 5) = wVal j 1 := fun j => by
          have h0 : 8 * j + 5 ≠ 0 := by omega
          have h1 : 8 * j + 5 ≠ 1 := by omega
          have h2 : 8 * j + 5 ≠ 2 := by omega
          have h3 : (8 * j + 5) % 2 = 1 := by omega
          have h4 : (8 * j + 5 - 3) / 8 = j := by omega
          have h5 : ((8 * j + 5 - 3) % 8) / 2 = 1 := by omega
          simp only [σ, h0, h1, h2, h3, ↓reduceIte, h4, h5]
        have hσw2 : ∀ j, σ (8 * j + 7) = wVal j 2 := fun j => by
          have h0 : 8 * j + 7 ≠ 0 := by omega
          have h1 : 8 * j + 7 ≠ 1 := by omega
          have h2 : 8 * j + 7 ≠ 2 := by omega
          have h3 : (8 * j + 7) % 2 = 1 := by omega
          have h4 : (8 * j + 7 - 3) / 8 = j := by omega
          have h5 : ((8 * j + 7 - 3) % 8) / 2 = 2 := by omega
          simp only [σ, h0, h1, h2, h3, ↓reduceIte, h4, h5]
        have hσlit : ∀ l : Literal ℕ, σ (eqLitIdx l) = if l.eval τ then 1 else 0 := fun ⟨v, b⟩ => by
          cases b <;> cases htv : τ v <;> simp [eqLitIdx, Literal.eval, hσpos, hσneg, htv]
        refine ⟨σ, fun c hc => ?_⟩
        rcases List.mem_append.mp hc with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · refine ⟨rfl, ?_⟩; change σ 0 ≠ σ 1; norm_num [hσ0, hσ1]
            · rcases List.mem_cons.mp h1' with rfl | h1''
              · refine ⟨rfl, ?_⟩; change σ 0 ≠ σ 2; norm_num [hσ0, hσ2]
              · rw [List.mem_singleton.mp h1'']
                refine ⟨rfl, ?_⟩; change σ 1 ≠ σ 2; norm_num [hσ1, hσ2]
          · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h2
            rcases List.mem_cons.mp hm with rfl | hm'
            · refine ⟨rfl, ?_⟩
              have heq : (fun i : Fin 3 => σ ([0, 4 * v + 4, 1][i.1]'i.2)) =
                  ![0, if τ v then 1 else 0, 1] := by ext i; fin_cases i <;> simp [hσ0, hσ1, hσpos]
              rw [heq]; cases τ v <;> [exact hT_ab (by norm_num); exact hT_ba (by norm_num)]
            · rcases List.mem_cons.mp hm' with rfl | hm''
              · refine ⟨rfl, ?_⟩
                have heq : (fun i : Fin 3 => σ ([0, 4 * v + 6, 1][i.1]'i.2)) =
                    ![0, if τ v then 0 else 1, 1] := by
                  ext i; fin_cases i <;> simp [hσ0, hσ1, hσneg]
                rw [heq]; cases τ v <;> [exact hT_ba (by norm_num); exact hT_ab (by norm_num)]
              · rw [List.mem_singleton.mp hm'']
                refine ⟨rfl, ?_⟩; change σ (4 * v + 4) ≠ σ (4 * v + 6)
                rw [hσpos, hσneg]; cases τ v <;> norm_num
        · obtain ⟨⟨cl, j⟩, hcj, hm⟩ := List.mem_flatMap.mp h3
          have hget : φ[j]? = some cl := (List.mem_zipIdx_iff_getElem? (l := φ)).mp hcj
          have hcl : cl ∈ φ := List.mem_of_getElem? hget
          have hnae := (evalNAE_exactThree_iff' τ φ hex).mp hτ cl hcl
          let l0 := cl.getD 0 (0, false)
          let l1 := cl.getD 1 (0, false)
          let l2 := cl.getD 2 (0, false)
          rcases List.mem_cons.mp hm with rfl | hm1
          · refine ⟨rfl, ?_⟩; change σ (8 * j + 3) ≠ σ (8 * j + 5)
            rw [hσw0, hσw1]; dsimp only [wVal]; rw [hget]
            cases h0 : (cl.getD 0 (0, false)).eval τ <;>
              cases h1 : (cl.getD 1 (0, false)).eval τ <;>
              cases h2 : (cl.getD 2 (0, false)).eval τ <;>
              simp only [h0, h1, h2] at hnae ⊢ <;>
              first | (exfalso; apply hnae; decide) | simp
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · refine ⟨rfl, ?_⟩; change σ (8 * j + 3) ≠ σ (8 * j + 7)
              rw [hσw0, hσw2]; dsimp only [wVal]; rw [hget]
              cases h0 : (cl.getD 0 (0, false)).eval τ <;>
                cases h1 : (cl.getD 1 (0, false)).eval τ <;>
                cases h2 : (cl.getD 2 (0, false)).eval τ <;>
                simp only [h0, h1, h2] at hnae ⊢ <;>
                first | (exfalso; apply hnae; decide) | simp
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · refine ⟨rfl, ?_⟩; change σ (8 * j + 5) ≠ σ (8 * j + 7)
                rw [hσw1, hσw2]; dsimp only [wVal]; rw [hget]
                cases h0 : (cl.getD 0 (0, false)).eval τ <;>
                  cases h1 : (cl.getD 1 (0, false)).eval τ <;>
                  cases h2 : (cl.getD 2 (0, false)).eval τ <;>
                  simp only [h0, h1, h2] at hnae ⊢ <;>
                  first | (exfalso; apply hnae; decide) | simp
              · rcases List.mem_cons.mp hm3 with rfl | hm4
                · refine ⟨rfl, ?_⟩
                  have heq : (fun i : Fin 3 => σ ([eqLitIdx l0, 8 * j + 3, 2][i.1]'i.2)) =
                      ![if l0.eval τ then 1 else 0, wVal j 0, 2] := by
                    ext i; fin_cases i <;> simp [hσlit, hσw0, hσ2]
                  rw [heq]; dsimp only [wVal, l0]; rw [hget]
                  cases h0 : (cl.getD 0 (0, false)).eval τ <;>
                    cases h1 : (cl.getD 1 (0, false)).eval τ <;>
                    simp only [h0, h1, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne,
                      ne_eq, not_false_eq_true, ↓reduceIte] <;>
                    exact hT_ab (by norm_num)
                · rcases List.mem_cons.mp hm4 with rfl | hm5
                  · refine ⟨rfl, ?_⟩
                    have heq : (fun i : Fin 3 => σ ([eqLitIdx l1, 8 * j + 5, 2][i.1]'i.2)) =
                        ![if l1.eval τ then 1 else 0, wVal j 1, 2] := by
                      ext i; fin_cases i <;> simp [hσlit, hσw1, hσ2]
                    rw [heq]; dsimp only [wVal, l1]; rw [hget]
                    cases h0 : (cl.getD 0 (0, false)).eval τ <;>
                      cases h1 : (cl.getD 1 (0, false)).eval τ <;>
                      simp only [h0, h1, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne,
                        ne_eq, not_false_eq_true, one_ne_zero, ↓reduceIte] <;>
                      first | exact hT_ab (by norm_num) | exact hT_ba (by norm_num)
                  · rw [List.mem_singleton.mp hm5]
                    refine ⟨rfl, ?_⟩
                    have heq : (fun i : Fin 3 => σ ([eqLitIdx l2, 8 * j + 7, 2][i.1]'i.2)) =
                        ![if l2.eval τ then 1 else 0, wVal j 2, 2] := by
                      ext i; fin_cases i <;> simp [hσlit, hσw2, hσ2]
                    rw [heq]; dsimp only [wVal, l2]; rw [hget]
                    cases h0 : (cl.getD 0 (0, false)).eval τ <;>
                      cases h1 : (cl.getD 1 (0, false)).eval τ <;>
                      cases h2 : (cl.getD 2 (0, false)).eval τ <;>
                      simp only [h0, h1, h2, Bool.false_eq_true, bne_self_eq_false, bne_iff_ne,
                        ne_eq, not_false_eq_true, OfNat.ofNat_ne_zero,
                        OfNat.ofNat_ne_one, ↓reduceIte] <;>
                      first | exact hT_ab (by norm_num) | exact hT_ba (by norm_num)
    · rintro ⟨hex, _, σ, hσ⟩
      refine ⟨hex, ?_⟩
      have h01 : σ 0 ≠ σ 1 := (hσ ⟨.rel 2 .ne, [0, 1]⟩ (by simp [compile])).2
      let τ : ℕ → Bool := fun v => decide (σ (4 * v + 4) = σ 1)
      have hlit_val : ∀ l : Literal ℕ, l.1 ∈ φ.vars →
          σ (eqLitIdx l) = if l.eval τ then σ 1 else σ 0 := by
        intro ⟨v, pol⟩ hv
        have h1 := (hσ ⟨.rel 3 .t3, [0, 4 * v + 4, 1]⟩
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, hv, List.mem_cons_self⟩)))).2
        have h2 := (hσ ⟨.rel 3 .t3, [0, 4 * v + 6, 1]⟩
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, hv, by simp⟩)))).2
        have hne : σ (4 * v + 4) ≠ σ (4 * v + 6) :=
          (hσ ⟨.rel 2 .ne, [4 * v + 4, 4 * v + 6]⟩
            (List.mem_append_left _ (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨v, hv, by simp⟩)))).2
        have hp : σ 0 = σ (4 * v + 4) ∨ σ (4 * v + 4) = σ 1 := hT_imp _ h1
        have hn : σ 0 = σ (4 * v + 6) ∨ σ (4 * v + 6) = σ 1 := hT_imp _ h2
        rcases hp with hp0 | hp1 <;> rcases hn with hn0 | hn1
        · exact absurd (hp0.symm.trans hn0) hne
        · have htv : τ v = false := by simp [τ, hp0.symm, h01]
          cases pol <;> simp [eqLitIdx, Literal.eval, htv, hp0, hn1]
        · have htv : τ v = true := by simp [τ, hp1]
          cases pol <;> simp [eqLitIdx, Literal.eval, htv, hp1, hn0]
        · exact absurd (hp1.trans hn1.symm) hne
      refine ⟨τ, (evalNAE_exactThree_iff' τ φ hex).mpr fun cl hcl => ?_⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcl
      have hcj : (cl, j) ∈ φ.zipIdx :=
        (List.mem_zipIdx_iff_getElem? (l := φ)).mpr (by rw [List.getElem?_eq_getElem hj, hget])
      have hmem_cls : ∀ x ∈ ([⟨.rel 2 .ne, [8 * j + 3, 8 * j + 5]⟩,
          ⟨.rel 2 .ne, [8 * j + 3, 8 * j + 7]⟩,
          ⟨.rel 2 .ne, [8 * j + 5, 8 * j + 7]⟩,
          ⟨.rel 3 .t3, [eqLitIdx (cl.getD 0 (0, false)), 8 * j + 3, 2]⟩,
          ⟨.rel 3 .t3, [eqLitIdx (cl.getD 1 (0, false)), 8 * j + 5, 2]⟩,
          ⟨.rel 3 .t3, [eqLitIdx (cl.getD 2 (0, false)), 8 * j + 7, 2]⟩] :
          CSP (AtomSym EqT3Lang) ℕ), ConstraintHolds σ x :=
        fun x hx => hσ x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(cl, j), hcj, hx⟩))
      have hw01 : σ (8 * j + 3) ≠ σ (8 * j + 5) :=
        (hmem_cls ⟨.rel 2 .ne, [8 * j + 3, 8 * j + 5]⟩ (by simp)).2
      have hw02 : σ (8 * j + 3) ≠ σ (8 * j + 7) :=
        (hmem_cls ⟨.rel 2 .ne, [8 * j + 3, 8 * j + 7]⟩ (by simp)).2
      have hw12 : σ (8 * j + 5) ≠ σ (8 * j + 7) :=
        (hmem_cls ⟨.rel 2 .ne, [8 * j + 5, 8 * j + 7]⟩ (by simp)).2
      have ht0 := hT_imp _
        (hmem_cls ⟨.rel 3 .t3, [eqLitIdx (cl.getD 0 (0, false)), 8 * j + 3, 2]⟩ (by simp)).2
      have ht1 := hT_imp _
        (hmem_cls ⟨.rel 3 .t3, [eqLitIdx (cl.getD 1 (0, false)), 8 * j + 5, 2]⟩ (by simp)).2
      have ht2 := hT_imp _
        (hmem_cls ⟨.rel 3 .t3, [eqLitIdx (cl.getD 2 (0, false)), 8 * j + 7, 2]⟩ (by simp)).2
      obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
      have haV : a.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, a.2, by simp⟩
      have hbV : b.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, b.2, by simp⟩
      have hdV : d.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, d.2, by simp⟩
      change σ (eqLitIdx a) = σ (8 * j + 3) ∨ σ (8 * j + 3) = σ 2 at ht0
      change σ (eqLitIdx b) = σ (8 * j + 5) ∨ σ (8 * j + 5) = σ 2 at ht1
      change σ (eqLitIdx d) = σ (8 * j + 7) ∨ σ (8 * j + 7) = σ 2 at ht2
      change ¬(a.eval τ = b.eval τ ∧ b.eval τ = d.eval τ)
      rw [hlit_val a haV] at ht0
      rw [hlit_val b hbV] at ht1
      rw [hlit_val d hdV] at ht2
      rintro ⟨h01', h12'⟩
      rw [← h01'] at ht1; rw [← h12', ← h01'] at ht2
      rcases ht0 with h0 | h0 <;> rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
      · exact hw01 (h0.symm.trans h1)
      · exact hw01 (h0.symm.trans h1)
      · exact hw02 (h0.symm.trans h2)
      · exact hw12 (h1.trans h2.symm)
      · exact hw12 (h1.symm.trans h2)
      · exact hw02 (h0.trans h2.symm)
      · exact hw01 (h0.trans h1.symm)
      · exact hw01 (h0.trans h1.symm)
  exact NAEEUThreeSAT_npHard.trans
    (hred.trans (polyTimeReducible_of_ppDef encEqT3Atom enc fun k r => by
      cases r
      · obtain ⟨φ, hφ⟩ := hne_pp
        exact ⟨φ, fun x => by change x ∈ relNe ↔ _; rw [hφ]; rfl⟩
      · obtain ⟨φ, hφ⟩ := hT_pp
        exact ⟨φ, fun x => by change x ∈ T ↔ _; rw [hφ]; rfl⟩))

private inductive EqT4Rel : ℕ → Type where
  | ne : EqT4Rel 2
  | t4 : EqT4Rel 4
  deriving DecidableEq

private abbrev EqT4Lang : Language.{0, 0} :=
  ⟨fun _ => Empty, EqT4Rel⟩

private instance : EqT4Lang.IsRelational := fun _ => Empty.instIsEmpty

private instance : Finite (AtomSym EqT4Lang) := by
  let f : AtomSym EqT4Lang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .ne => 2 | .rel _ .t4 => 3
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl | eq => simp [f] at h | rel _ r => cases r <;> simp [f] at h
  | eq =>
    cases b with
    | falsum => simp [f] at h | eq => rfl | rel _ r => cases r <;> simp [f] at h
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at h
    | eq => simp [f] at h
    | rel _ r2 => cases r2 <;> first | rfl | simp [f] at h

private noncomputable def encEqT4Atom : AtomSym EqT4Lang ↪ List Bool :=
  ⟨fun
    | .falsum => [false] | .eq => [true]
    | .rel _ .ne => [false, false] | .rel _ .t4 => [false, true], fun a b h => by
    cases a with
    | falsum =>
      cases b with
      | falsum => rfl | eq => simp at h | rel _ r => cases r <;> simp at h
    | eq =>
      cases b with
      | falsum => simp at h | eq => rfl | rel _ r => cases r <;> simp at h
    | rel _ r1 =>
      cases r1 <;> cases b with
      | falsum => simp at h
      | eq => simp at h
      | rel _ r2 => cases r2 <;> first | rfl | simp at h⟩

/-- Variable encoding for `EqT4`: even indices `≥ 4`, leaving 5 even slots per variable
(`10 * v + 4` pos, `+ 6` neg, `+ 8, + 10, + 12` aux), disjoint from odd clause vars and anchor `1`.
-/
private def eq4LitIdx (l : Literal ℕ) : ℕ :=
  if l.2 then 10 * l.1 + 4 else 10 * l.1 + 6

private theorem computableInPolyTime_eq4LitIdx {α : Type} {encIn : α ↪ List Bool}
    {f : α → Literal ℕ} (hf : ComputableInPolyTime f encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun x => eq4LitIdx (f x)) encIn encNat := by
  have hv := (ComputableInPolyTime.fst encNat encBool).comp hf
  have hp := (ComputableInPolyTime.snd encNat encBool).comp hf
  have h10v := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 10) hv
  exact ComputableInPolyTime.ite hp
    (ComputableInPolyTime.binary_add' h10v (ComputableInPolyTime.const 4))
    (ComputableInPolyTime.binary_add' h10v (ComputableInPolyTime.const 6))

/-- Any permutation-invariant finite-signature structure on `ℚ` that pp-defines `relNe` and a
4-ary equality disjunction `T` containing `![0, 0, 1, 2]` and `![1, 2, 0, 0]` has an `NPHard` CSP.
-/
theorem npHard_of_ppDef_eqT4 {L : Language.{0, 0}} [L.IsRelational]
    [L.Structure ℚ] (enc : AtomSym L ↪ List Bool)
    (hperm : IsPreservedByAllPermutations L ℚ)
    (hne_pp : IsPPDefinable L ℚ relNe)
    {T : Set (Fin 4 → ℚ)} (hT_pp : IsPPDefinable L ℚ T)
    (h0012 : ![(0 : ℚ), 0, 1, 2] ∈ T) (h1200 : ![(1 : ℚ), 2, 0, 0] ∈ T)
    (hT_imp : ∀ x ∈ T, x 0 = x 1 ∨ x 2 = x 3) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  let _ : EqT4Lang.Structure ℚ :=
    { funMap := fun fn => isEmptyElim fn
      RelMap := fun
        | .ne, x => x ∈ relNe
        | .t4, x => x ∈ T }
  have hT_eq1 : ∀ {a b c : ℚ}, a ≠ b → a ≠ c → b ≠ c → ![a, a, b, c] ∈ T := fun hab hac hbc =>
    mem_of_same_kernel_perm hperm hT_pp (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) h0012
  have hT_eq2 : ∀ {a b c : ℚ}, a ≠ b → a ≠ c → b ≠ c → ![a, b, c, c] ∈ T := fun hab hac hbc =>
    mem_of_same_kernel_perm hperm hT_pp (fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hab, hab.symm, hac, hac.symm, hbc, hbc.symm]) h1200
  let compile (φ : CNF ℕ) : CSP (AtomSym EqT4Lang) ℕ :=
    (φ.vars.flatMap fun v =>
      let vp := 10 * v + 4; let vn := 10 * v + 6
      let a := 10 * v + 8; let b := 10 * v + 10; let d := 10 * v + 12
      [⟨.rel 2 .ne, [vp, vn]⟩, ⟨.rel 4 .t4, [vp, 1, a, b]⟩,
       ⟨.rel 4 .t4, [vn, 1, b, d]⟩, ⟨.rel 2 .ne, [a, d]⟩]) ++
    (φ.zipIdx.flatMap fun cj =>
      let w0 := 8 * cj.2 + 3; let w1 := 8 * cj.2 + 5
      let w2 := 8 * cj.2 + 7; let w3 := 8 * cj.2 + 9
      [⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 0 (0, false)), 1, w0, w1]⟩,
       ⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 1 (0, false)), 1, w1, w2]⟩,
       ⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 2 (0, false)), 1, w2, w3]⟩,
       ⟨.rel 2 .ne, [w0, w3]⟩])
  have hcomp_poly : ComputableInPolyTime compile encCNF (encCSP encEqT4Atom encNat) := by
    unfold encCSP
    have hvars : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.flatMap fun v =>
          ([⟨.rel 2 .ne, [10 * v + 4, 10 * v + 6]⟩,
            ⟨.rel 4 .t4, [10 * v + 4, 1, 10 * v + 8, 10 * v + 10]⟩,
            ⟨.rel 4 .t4, [10 * v + 6, 1, 10 * v + 10, 10 * v + 12]⟩,
            ⟨.rel 2 .ne, [10 * v + 8, 10 * v + 12]⟩] : CSP (AtomSym EqT4Lang) ℕ))
        encCNF (encList (encConstraint encEqT4Atom encNat)) := by
      refine ComputableInPolyTime.flatMapWithInput SAT.computableInPolyTime_vars ?_
      have hv := ComputableInPolyTime.snd encCNF encNat
      have h10 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 10) hv
      have vp := ComputableInPolyTime.binary_add' h10 (ComputableInPolyTime.const 4)
      have vn := ComputableInPolyTime.binary_add' h10 (ComputableInPolyTime.const 6)
      have va := ComputableInPolyTime.binary_add' h10 (ComputableInPolyTime.const 8)
      have vb := ComputableInPolyTime.binary_add' h10 (ComputableInPolyTime.const 10)
      have vd := ComputableInPolyTime.binary_add' h10 (ComputableInPolyTime.const 12)
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_mkC' encEqT4Atom (.rel 2 .ne) (computableInPolyTime_l2 vp vn))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkC' encEqT4Atom (.rel 4 .t4)
            (computableInPolyTime_l4 vp (ComputableInPolyTime.const 1) va vb))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_mkC' encEqT4Atom (.rel 4 .t4)
              (computableInPolyTime_l4 vn (ComputableInPolyTime.const 1) vb vd))
            (ComputableInPolyTime.cons'
              (computableInPolyTime_mkC' encEqT4Atom (.rel 2 .ne) (computableInPolyTime_l2 va vd))
              (ComputableInPolyTime.const
                (encOut := encList (encConstraint encEqT4Atom encNat)) []))))
    have hcls : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.zipIdx.flatMap fun cj =>
          ([⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 0 (0, false)), 1, 8 * cj.2 + 3, 8 * cj.2 + 5]⟩,
            ⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 1 (0, false)), 1, 8 * cj.2 + 5, 8 * cj.2 + 7]⟩,
            ⟨.rel 4 .t4, [eq4LitIdx (cj.1.getD 2 (0, false)), 1, 8 * cj.2 + 7, 8 * cj.2 + 9]⟩,
            ⟨.rel 2 .ne, [8 * cj.2 + 3, 8 * cj.2 + 9]⟩] : CSP (AtomSym EqT4Lang) ℕ))
        encCNF (encList (encConstraint encEqT4Atom encNat)) := by
      let encC := encList (encPair encNat encBool)
      let encZ := encPair encC encUnary
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.zipIdx encC) ?_
      have hcj := ComputableInPolyTime.snd encCNF encZ
      have hcl := (ComputableInPolyTime.fst encC encUnary).comp hcj
      have hj := ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encC encUnary).comp hcj)
      have h8 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) hj
      have w0 := ComputableInPolyTime.binary_add' h8 (ComputableInPolyTime.const 3)
      have w1 := ComputableInPolyTime.binary_add' h8 (ComputableInPolyTime.const 5)
      have w2 := ComputableInPolyTime.binary_add' h8 (ComputableInPolyTime.const 7)
      have w3 := ComputableInPolyTime.binary_add' h8 (ComputableInPolyTime.const 9)
      have hl (i : ℕ) := computableInPolyTime_eq4LitIdx
        ((EUThreeSAT.computableInPolyTime_literalAt i).comp hcl)
      exact ComputableInPolyTime.cons'
        (computableInPolyTime_mkC' encEqT4Atom (.rel 4 .t4)
          (computableInPolyTime_l4 (hl 0) (ComputableInPolyTime.const 1) w0 w1))
        (ComputableInPolyTime.cons'
          (computableInPolyTime_mkC' encEqT4Atom (.rel 4 .t4)
            (computableInPolyTime_l4 (hl 1) (ComputableInPolyTime.const 1) w1 w2))
          (ComputableInPolyTime.cons'
            (computableInPolyTime_mkC' encEqT4Atom (.rel 4 .t4)
              (computableInPolyTime_l4 (hl 2) (ComputableInPolyTime.const 1) w2 w3))
            (ComputableInPolyTime.cons'
              (computableInPolyTime_mkC' encEqT4Atom (.rel 2 .ne) (computableInPolyTime_l2 w0 w3))
              (ComputableInPolyTime.const
                (encOut := encList (encConstraint encEqT4Atom encNat)) []))))
    exact ComputableInPolyTime.listAppend' hvars hcls
  let reject : CSP (AtomSym EqT4Lang) ℕ := [⟨.falsum, []⟩]
  have hrej : reject ∉ StructureCSP EqT4Lang ℚ := fun ⟨_, _, hσ⟩ =>
    hσ ⟨.falsum, []⟩ List.mem_cons_self
  have hred : PolyTimeReducible encCNF (encCSP encEqT4Atom encNat)
      EUThreeSAT (StructureCSP EqT4Lang ℚ) := by
    refine PolyTimeReducible.of_guard reject EUThreeSAT.computableInPolyTime_syntaxCheck
      hcomp_poly hrej fun φ => ?_
    rw [EUThreeSAT.syntaxCheck_iff]
    constructor
    · rintro ⟨hex, τ, hτ⟩
      refine ⟨hex, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h1
          rcases List.mem_cons.mp hm with rfl | hm1
          · rfl
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · rfl
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · rfl
              · rw [List.mem_singleton.mp hm3]; rfl
        · obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp h2
          rcases List.mem_cons.mp hm with rfl | hm1
          · rfl
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · rfl
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · rfl
              · rw [List.mem_singleton.mp hm3]; rfl
      · let wVal (j r : ℕ) : ℚ :=
          match φ[j]? with
          | none => 2
          | some cl =>
            let d0 : ℚ := if (cl.getD 0 (0, false)).eval τ then 1 else 0
            let d1 : ℚ := if (cl.getD 1 (0, false)).eval τ then 1 else 0
            let d2 : ℚ := if (cl.getD 2 (0, false)).eval τ then 1 else 0
            if r = 0 then 2 else if r = 1 then 2 + d0
            else if r = 2 then 2 + d0 + d1 else 2 + d0 + d1 + d2
        let σ : ℕ → ℚ := fun n =>
          if n = 1 then 1
          else if n % 2 = 1 then wVal ((n - 3) / 8) (((n - 3) % 8) / 2)
          else if n < 4 then 0
          else
            let v := (n - 4) / 10
            let r := (n - 4) % 10
            if r = 0 then (if τ v then 1 else 0)
            else if r = 2 then (if τ v then 0 else 1)
            else if r = 4 then 2
            else if r = 6 then (if τ v then 3 else 2)
            else 3
        have hσ1 : σ 1 = 1 := rfl
        have hσvp : ∀ v, σ (10 * v + 4) = if τ v then 1 else 0 := fun v => by
          have h1 : 10 * v + 4 ≠ 1 := by omega
          have h2 : (10 * v + 4) % 2 ≠ 1 := by omega
          have h3 : ¬(10 * v + 4 < 4) := by omega
          have h4 : (10 * v + 4 - 4) / 10 = v := by omega
          have h5 : (10 * v + 4 - 4) % 10 = 0 := by omega
          simp only [σ, h1, h2, h3, h4, h5, ↓reduceIte]
        have hσvn : ∀ v, σ (10 * v + 6) = if τ v then 0 else 1 := fun v => by
          have h1 : 10 * v + 6 ≠ 1 := by omega
          have h2 : (10 * v + 6) % 2 ≠ 1 := by omega
          have h3 : ¬(10 * v + 6 < 4) := by omega
          have h4 : (10 * v + 6 - 4) / 10 = v := by omega
          have h5 : (10 * v + 6 - 4) % 10 = 2 := by omega
          simp only [σ, h1, h2, h3, h4, h5, OfNat.ofNat_ne_zero, ↓reduceIte]
        have hσva : ∀ v, σ (10 * v + 8) = 2 := fun v => by
          have h1 : 10 * v + 8 ≠ 1 := by omega
          have h2 : (10 * v + 8) % 2 ≠ 1 := by omega
          have h3 : ¬(10 * v + 8 < 4) := by omega
          have h5 : (10 * v + 8 - 4) % 10 = 4 := by omega
          simp only [σ, h1, h2, h3, h5, OfNat.ofNat_ne_zero, ↓reduceIte]
          norm_num
        have hσvb : ∀ v, σ (10 * v + 10) = if τ v then 3 else 2 := fun v => by
          have h1 : 10 * v + 10 ≠ 1 := by omega
          have h2 : (10 * v + 10) % 2 ≠ 1 := by omega
          have h3 : ¬(10 * v + 10 < 4) := by omega
          have h4 : (10 * v + 10 - 4) / 10 = v := by omega
          have h5 : (10 * v + 10 - 4) % 10 = 6 := by omega
          simp only [σ, h1, h2, h3, h4, h5, OfNat.ofNat_ne_zero, ↓reduceIte]
          norm_num
        have hσvd : ∀ v, σ (10 * v + 12) = 3 := fun v => by
          have h1 : 10 * v + 12 ≠ 1 := by omega
          have h2 : (10 * v + 12) % 2 ≠ 1 := by omega
          have h3 : ¬(10 * v + 12 < 4) := by omega
          have h5 : (10 * v + 12 - 4) % 10 = 8 := by omega
          simp only [σ, h1, h2, h3, h5, OfNat.ofNat_ne_zero, ↓reduceIte]
          norm_num
        have hσw : ∀ j r (hr : r < 4), σ (8 * j + 2 * r + 3) = wVal j r := fun j r hr => by
          have h1 : 8 * j + 2 * r + 3 ≠ 1 := by omega
          have h2 : (8 * j + 2 * r + 3) % 2 = 1 := by omega
          have h3 : (8 * j + 2 * r + 3 - 3) / 8 = j := by omega
          have h4 : ((8 * j + 2 * r + 3 - 3) % 8) / 2 = r := by omega
          simp only [σ, h1, h2, h3, h4, ↓reduceIte]
        have hσlit : ∀ l : Literal ℕ, σ (eq4LitIdx l) = if l.eval τ then 1 else 0 :=
          fun ⟨v, b⟩ => by
            cases b <;> cases htv : τ v <;> simp [eq4LitIdx, Literal.eval, hσvp, hσvn, htv]
        refine ⟨σ, fun c hc => ?_⟩
        rcases List.mem_append.mp hc with h1 | h2
        · obtain ⟨v, _, hm⟩ := List.mem_flatMap.mp h1
          rcases List.mem_cons.mp hm with rfl | hm1
          · refine ⟨rfl, ?_⟩; change σ (10 * v + 4) ≠ σ (10 * v + 6)
            rw [hσvp, hσvn]; cases τ v <;> norm_num
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · refine ⟨rfl, ?_⟩
              have heq :
                  (fun i : Fin 4 => σ ([10 * v + 4, 1, 10 * v + 8, 10 * v + 10][i.1]'i.2)) =
                    ![if τ v then 1 else 0, 1, 2, if τ v then 3 else 2] := by
                ext i; fin_cases i <;> simp [hσvp, hσ1, hσva, hσvb]
              rw [heq]; cases τ v
              · exact hT_eq2 (by norm_num) (by norm_num) (by norm_num)
              · exact hT_eq1 (by norm_num) (by norm_num) (by norm_num)
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · refine ⟨rfl, ?_⟩
                have heq :
                    (fun i : Fin 4 => σ ([10 * v + 6, 1, 10 * v + 10, 10 * v + 12][i.1]'i.2)) =
                      ![if τ v then 0 else 1, 1, if τ v then 3 else 2, 3] := by
                  ext i; fin_cases i <;> simp [hσvn, hσ1, hσvb, hσvd]
                rw [heq]; cases τ v
                · exact hT_eq1 (by norm_num) (by norm_num) (by norm_num)
                · exact hT_eq2 (by norm_num) (by norm_num) (by norm_num)
              · rw [List.mem_singleton.mp hm3]
                refine ⟨rfl, ?_⟩; change σ (10 * v + 8) ≠ σ (10 * v + 12)
                rw [hσva, hσvd]; norm_num
        · obtain ⟨⟨cl, j⟩, hcj, hm⟩ := List.mem_flatMap.mp h2
          have hget : φ[j]? = some cl := (List.mem_zipIdx_iff_getElem? (l := φ)).mp hcj
          have hcl : cl ∈ φ := List.mem_of_getElem? hget
          obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
          have hsat_cl := (CNF.eval_eq_true_iff τ φ).mp hτ _ hcl
          simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
            Bool.or_eq_true] at hsat_cl
          have hw0 : σ (8 * j + 3) = wVal j 0 := hσw j 0 (by omega)
          have hw1 : σ (8 * j + 5) = wVal j 1 := hσw j 1 (by omega)
          have hw2 : σ (8 * j + 7) = wVal j 2 := hσw j 2 (by omega)
          have hw3 : σ (8 * j + 9) = wVal j 3 := hσw j 3 (by omega)
          rcases List.mem_cons.mp hm with rfl | hm1
          · refine ⟨rfl, ?_⟩
            change (fun i : Fin 4 => σ ([eq4LitIdx a, 1, 8 * j + 3, 8 * j + 5][i.1]'i.2)) ∈ T
            have heq : (fun i : Fin 4 => σ ([eq4LitIdx a, 1, 8 * j + 3, 8 * j + 5][i.1]'i.2)) =
                ![if a.eval τ then 1 else 0, 1, wVal j 0, wVal j 1] := by
              ext i; fin_cases i <;> simp [hσlit, hσ1, hw0, hw1]
            rw [heq]; dsimp only [wVal]; rw [hget]
            dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some]
            rcases Bool.eq_false_or_eq_true (a.eval τ) with ha | ha <;>
              simp only [ha, Bool.false_eq_true, ↓reduceIte, one_ne_zero, add_zero] <;>
              (norm_num; first | exact hT_eq1 (by norm_num) (by norm_num) (by norm_num) |
                exact hT_eq2 (by norm_num) (by norm_num) (by norm_num))
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · refine ⟨rfl, ?_⟩
              change (fun i : Fin 4 => σ ([eq4LitIdx b, 1, 8 * j + 5, 8 * j + 7][i.1]'i.2)) ∈ T
              have heq : (fun i : Fin 4 => σ ([eq4LitIdx b, 1, 8 * j + 5, 8 * j + 7][i.1]'i.2)) =
                  ![if b.eval τ then 1 else 0, 1, wVal j 1, wVal j 2] := by
                ext i; fin_cases i <;> simp [hσlit, hσ1, hw1, hw2]
              rw [heq]; dsimp only [wVal]; rw [hget]
              dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                Option.getD_some]
              rcases Bool.eq_false_or_eq_true (a.eval τ) with ha | ha <;>
                rcases Bool.eq_false_or_eq_true (b.eval τ) with hb | hb <;>
                simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, one_ne_zero,
                  OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero] <;>
                (norm_num; first | exact hT_eq1 (by norm_num) (by norm_num) (by norm_num) |
                  exact hT_eq2 (by norm_num) (by norm_num) (by norm_num))
            · rcases List.mem_cons.mp hm2 with rfl | hm3
              · refine ⟨rfl, ?_⟩
                change (fun i : Fin 4 => σ ([eq4LitIdx d, 1, 8 * j + 7, 8 * j + 9][i.1]'i.2)) ∈ T
                have heq : (fun i : Fin 4 => σ ([eq4LitIdx d, 1, 8 * j + 7, 8 * j + 9][i.1]'i.2)) =
                    ![if d.eval τ then 1 else 0, 1, wVal j 2, wVal j 3] := by
                  ext i; fin_cases i <;> simp [hσlit, hσ1, hw2, hw3]
                rw [heq]; dsimp only [wVal]; rw [hget]
                dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some]
                rcases Bool.eq_false_or_eq_true (a.eval τ) with ha | ha <;>
                  rcases Bool.eq_false_or_eq_true (b.eval τ) with hb | hb <;>
                  rcases Bool.eq_false_or_eq_true (d.eval τ) with hd | hd <;>
                  simp only [ha, hb, hd, Bool.false_eq_true, ↓reduceIte,
                    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero] <;>
                  (norm_num; first | exact hT_eq1 (by norm_num) (by norm_num) (by norm_num) |
                    exact hT_eq2 (by norm_num) (by norm_num) (by norm_num))
              · rw [List.mem_singleton.mp hm3]
                refine ⟨rfl, ?_⟩; change σ (8 * j + 3) ≠ σ (8 * j + 9)
                rw [hw0, hw3]; dsimp only [wVal]; rw [hget]; dsimp only [List.getD]
                cases ha : a.eval τ <;> cases hb : b.eval τ <;> cases hd : d.eval τ <;>
                  simp_all <;> norm_num
    · rintro ⟨hex, _, σ, hσ⟩
      refine ⟨hex, ?_⟩
      let τ : ℕ → Bool := fun v => decide (σ (10 * v + 4) = σ 1)
      have hlit_iff : ∀ l : Literal ℕ, l.1 ∈ φ.vars →
          (l.eval τ = true ↔ σ (eq4LitIdx l) = σ 1) := by
        intro ⟨v, pol⟩ hv
        have hmem_v : ∀ x ∈ ([⟨.rel 2 .ne, [10 * v + 4, 10 * v + 6]⟩,
            ⟨.rel 4 .t4, [10 * v + 4, 1, 10 * v + 8, 10 * v + 10]⟩,
            ⟨.rel 4 .t4, [10 * v + 6, 1, 10 * v + 10, 10 * v + 12]⟩,
            ⟨.rel 2 .ne, [10 * v + 8, 10 * v + 12]⟩] : CSP (AtomSym EqT4Lang) ℕ),
            ConstraintHolds σ x :=
          fun x hx => hσ x (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, hv, hx⟩))
        have hne_pn : σ (10 * v + 4) ≠ σ (10 * v + 6) :=
          (hmem_v ⟨.rel 2 .ne, [10 * v + 4, 10 * v + 6]⟩ (by simp)).2
        have hne_ad : σ (10 * v + 8) ≠ σ (10 * v + 12) :=
          (hmem_v ⟨.rel 2 .ne, [10 * v + 8, 10 * v + 12]⟩ (by simp)).2
        have hp_or := hT_imp _
          (hmem_v ⟨.rel 4 .t4, [10 * v + 4, 1, 10 * v + 8, 10 * v + 10]⟩ (by simp)).2
        have hn_or := hT_imp _
          (hmem_v ⟨.rel 4 .t4, [10 * v + 6, 1, 10 * v + 10, 10 * v + 12]⟩ (by simp)).2
        have hor : σ (10 * v + 4) = σ 1 ∨ σ (10 * v + 6) = σ 1 := by
          rcases hp_or with h | h1
          · exact Or.inl h
          · rcases hn_or with h | h2
            · exact Or.inr h
            · exact absurd (h1.trans h2) hne_ad
        cases pol
        · simp only [eq4LitIdx, Literal.eval, Bool.false_eq_true, ↓reduceIte, beq_false,
            Bool.not_eq_true', τ, decide_eq_false_iff_not]
          exact ⟨fun h => hor.resolve_left h, fun h h' => hne_pn (h'.trans h.symm)⟩
        · simp only [eq4LitIdx, Literal.eval, ↓reduceIte, beq_true, τ, decide_eq_true_eq]
      refine ⟨τ, (CNF.eval_eq_true_iff τ φ).mpr fun cl hcl => ?_⟩
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hcl
      have hcj : (cl, j) ∈ φ.zipIdx :=
        (List.mem_zipIdx_iff_getElem? (l := φ)).mpr (by rw [List.getElem?_eq_getElem hj, hget])
      have hmem_c : ∀ x ∈ ([⟨.rel 4 .t4, [eq4LitIdx (cl.getD 0 (0, false)), 1, 8 * j + 3,
            8 * j + 5]⟩,
          ⟨.rel 4 .t4, [eq4LitIdx (cl.getD 1 (0, false)), 1, 8 * j + 5, 8 * j + 7]⟩,
          ⟨.rel 4 .t4, [eq4LitIdx (cl.getD 2 (0, false)), 1, 8 * j + 7, 8 * j + 9]⟩,
          ⟨.rel 2 .ne, [8 * j + 3, 8 * j + 9]⟩] : CSP (AtomSym EqT4Lang) ℕ),
          ConstraintHolds σ x :=
        fun x hx => hσ x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(cl, j), hcj, hx⟩))
      have h0 := hT_imp _
        (hmem_c ⟨.rel 4 .t4, [eq4LitIdx (cl.getD 0 (0, false)), 1, 8 * j + 3, 8 * j + 5]⟩
          (by simp)).2
      have h1 := hT_imp _
        (hmem_c ⟨.rel 4 .t4, [eq4LitIdx (cl.getD 1 (0, false)), 1, 8 * j + 5, 8 * j + 7]⟩
          (by simp)).2
      have h2 := hT_imp _
        (hmem_c ⟨.rel 4 .t4, [eq4LitIdx (cl.getD 2 (0, false)), 1, 8 * j + 7, 8 * j + 9]⟩
          (by simp)).2
      have hne : σ (8 * j + 3) ≠ σ (8 * j + 9) :=
        (hmem_c ⟨.rel 2 .ne, [8 * j + 3, 8 * j + 9]⟩ (by simp)).2
      obtain ⟨a, b, d, rfl, _⟩ := Clause.isExactThreeDistinct_iff.mp (hex cl hcl)
      have haV : a.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, a.2, by simp⟩
      have hbV : b.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, b.2, by simp⟩
      have hdV : d.1 ∈ φ.vars := CNF.mem_vars.mpr ⟨[a, b, d], hcl, d.2, by simp⟩
      simp only [List.getD] at h0 h1 h2
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        hlit_iff a haV, hlit_iff b hbV, hlit_iff d hdV]
      rcases h0 with ha | h01
      · exact Or.inl ha
      · rcases h1 with hb | h12
        · exact Or.inr (Or.inl hb)
        · rcases h2 with hd | h23
          · exact Or.inr (Or.inr hd)
          · exact absurd (h01.trans (h12.trans h23)) hne
  exact EUThreeSAT_npHard.trans
    (hred.trans (polyTimeReducible_of_ppDef encEqT4Atom enc fun k r => by
      cases r
      · obtain ⟨φ, hφ⟩ := hne_pp
        exact ⟨φ, fun x => by change x ∈ relNe ↔ _; rw [hφ]; rfl⟩
      · obtain ⟨φ, hφ⟩ := hT_pp
        exact ⟨φ, fun x => by change x ∈ T ↔ _; rw [hφ]; rfl⟩))

end EqualityHardnessGadgets

section TemporalNPCompleteness

/-- Helper: adding a strict order symbol `<` when `<` is already pp-definable preserves temporal
structure and all polymorphisms, allowing `pp_preserved_temporal_dichotomy` to apply. -/
private theorem lt_pp_opPp_implies_t3_or_canonical {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L]
    (hlt_pp : IsPPDefinable L ℚ relLt)
    (hpp : IsStructurePolymorphism L opPp) :
    IsPPDefinable L ℚ relT3 ∨ IsStructurePolymorphism L opMi ∨
      IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opMin := by
  let L' := L.sum RatLtLang
  let st' : L'.Structure ℚ := @PaperLib.ModelTheory.sumStructure L RatLtLang ℚ st ratLtStructure
  have htemp' : @IsTemporalStructure L' _ st' :=
    ⟨fun {k} r => by
      rcases r with r | r
      · have hset : {x : Fin k → ℚ | @Structure.RelMap L' ℚ st' k (Sum.inl r) x} =
            {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x} := by
          ext x; exact @sumStructure_relMap_inl L RatLtLang ℚ st ratLtStructure k r x
        rw [hset]; exact htemp.definable_rel r
      · cases r
        have hset : {x : Fin 2 → ℚ | @Structure.RelMap L' ℚ st' 2 (Sum.inr RatLtRel.lt) x} =
            relLt := by
          ext x; exact @sumStructure_relMap_inr L RatLtLang ℚ st ratLtStructure 2 RatLtRel.lt x
        rw [hset]; exact isTemporalRelation_relLt⟩
  have hexp' : @IsFOExpansionOfRatLt L' _ st' :=
    ⟨htemp', ⟨Sum.inr RatLtRel.lt, fun x =>
      @sumStructure_relMap_inr L RatLtLang ℚ st ratLtStructure 2 RatLtRel.lt x⟩⟩
  have hpol_iff : ∀ {m : ℕ} (hm : 1 ≤ m) (f : (Fin m → ℚ) → ℚ),
      @IsStructurePolymorphism L' ℚ st' m f ↔ @IsStructurePolymorphism L ℚ st m f := by
    intro m hm f
    rw [@isStructurePolymorphism_iff_forall_rel L' _ ℚ st',
      @isStructurePolymorphism_iff_forall_rel L _ ℚ st]
    constructor
    · intro h k r; exact h (Sum.inl r)
    · intro h k r
      rcases r with r | r
      · exact h r
      · cases r
        exact hlt_pp.isPolymorphism hm ((isStructurePolymorphism_iff_forall_rel.mpr h))
  have hpp' : @IsStructurePolymorphism L' ℚ st' 2 opPp := (hpol_iff (by omega) opPp).mpr hpp
  rcases @pp_preserved_temporal_dichotomy L' _ st' hexp' hpp' with ht3 | hmi | hmx | hmin
  · left
    rw [isPPDefinable_iff_forall_polymorphism_of_temporal]
    intro m hm f hf
    exact ht3.isPolymorphism hm ((hpol_iff hm f).mpr hf)
  · exact Or.inr (Or.inl ((hpol_iff (by omega) opMi).mp hmi))
  · exact Or.inr (Or.inr (Or.inl ((hpol_iff (by omega) opMx).mp hmx)))
  · exact Or.inr (Or.inr (Or.inr ((hpol_iff (by omega) opMin).mp hmin)))

@[instance_reducible]
private def dualRatStruct (L : Language.{0, 0}) [L.Structure ℚ] : L.Structure ℚ where
  funMap fn xs := -Structure.funMap fn (fun i => -xs i)
  RelMap r xs := Structure.RelMap r (fun i => -xs i)

private theorem dualRatStruct_isTemporal (L : Language.{0, 0}) [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L] :
    @IsTemporalStructure L _ (dualRatStruct L) := by
  let _ : L.Structure ℚ := dualRatStruct L
  refine ⟨fun {k} r => ?_⟩
  have h1 := (isTemporalRelation_iff_orderInvariant
    {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}).mp (htemp.definable_rel r)
  rw [isTemporalRelation_iff_orderInvariant]
  intro a b hab ha
  change @Structure.RelMap L ℚ st k r (fun i => -b i)
  refine h1 (fun i j => ?_) ha
  simp only [neg_le_neg_iff]; exact hab j i

private theorem dualRatStruct_poly_iff {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    @IsStructurePolymorphism L ℚ (dualRatStruct L) m f ↔
      @IsStructurePolymorphism L ℚ st m (dualOp f) := by
  rw [@isStructurePolymorphism_iff_forall_rel L _ ℚ (dualRatStruct L),
    @isStructurePolymorphism_iff_forall_rel L _ ℚ st]
  constructor <;> intro h k r
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mp (h r)
  · have h' := isPolymorphism_dualOp_dualRel_iff (dualOp f)
      {x : Fin k → ℚ | @Structure.RelMap L ℚ st k r x}
    rw [dualOp_dualOp] at h'; exact h'.mpr (h r)

private theorem dualRatStruct_ppDef_iff {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] [htemp : IsTemporalStructure L] {k : ℕ} (R : Set (Fin k → ℚ)) :
    @IsPPDefinable L ℚ (dualRatStruct L) (Fin k) R ↔
      @IsPPDefinable L ℚ st (Fin k) (dualRel R) := by
  have htempD := dualRatStruct_isTemporal L
  rw [@isPPDefinable_iff_forall_polymorphism_of_temporal L _ (dualRatStruct L) htempD,
    @isPPDefinable_iff_forall_polymorphism_of_temporal L _ st htemp]
  constructor <;> intro h m hm f hf
  · have h1 := h hm (dualOp f) ((@dualRatStruct_poly_iff L _ st m (dualOp f)).mpr
      (by rw [dualOp_dualOp]; exact hf))
    have h2 := isPolymorphism_dualOp_dualRel_iff (dualOp f) R
    rw [dualOp_dualOp] at h2
    exact h2.mpr h1
  · have h1 := h hm (dualOp f) ((@dualRatStruct_poly_iff L _ st m f).mp hf)
    exact (isPolymorphism_dualOp_dualRel_iff f R).mp h1

/-- **Bodirsky–Kára temporal CSP dichotomy (NP-complete cases, unconditional).**
If `(L, ℚ)` is a finite-signature temporal structure admitting neither a constant endomorphism nor
any of the eight canonical binary polymorphisms `min`, `mi`, `mx`, `ll` and their order-reversals,
then `StructureCSP L ℚ` is `NPComplete`, proved unconditionally under standard Lean axioms. -/
theorem temporal_csp_npComplete_of_not_canonical_polymorphism (L : Language.{0, 0})
    [L.IsRelational] [Finite (AtomSym L)] [st : L.Structure ℚ] [htemp : IsTemporalStructure L]
    (enc : AtomSym L ↪ List Bool)
    (hconst : ¬HasConstantEndomorphism L ℚ)
    (hmin : ¬IsStructurePolymorphism L opMin) (hmi : ¬IsStructurePolymorphism L opMi)
    (hmx : ¬IsStructurePolymorphism L opMx) (hll : ¬IsStructurePolymorphism L opLl)
    (hdmin : ¬IsStructurePolymorphism L (dualOp opMin))
    (hdmi : ¬IsStructurePolymorphism L (dualOp opMi))
    (hdmx : ¬IsStructurePolymorphism L (dualOp opMx))
    (hdll : ¬IsStructurePolymorphism L (dualOp opLl)) :
    NPComplete (encCSP enc encNat) (StructureCSP L ℚ) := by
  refine ⟨structureCSP_temporal_mem_NP L enc, ?_⟩
  rcases temporal_endomorphism_classification L with
    hc | hlt | hcycl | hbetw | hsep | hperm
  · exact absurd hc hconst
  · by_cases hpp : IsStructurePolymorphism L opPp
    · rcases lt_pp_opPp_implies_t3_or_canonical hlt hpp with ht3 | h1 | h2 | h3
      · exact npHard_of_ppDef_relT3 enc ht3
      · exact absurd h1 hmi
      · exact absurd h2 hmx
      · exact absurd h3 hmin
    · by_cases hdpp : IsStructurePolymorphism L (dualOp opPp)
      · have htempD := dualRatStruct_isTemporal L
        have hltD : @IsPPDefinable L ℚ (dualRatStruct L) (Fin 2) relLt := by
          rw [@isPPDefinable_iff_forall_polymorphism_of_temporal L _ (dualRatStruct L) htempD]
          intro m hm f hf
          have hlt' := hlt.isPolymorphism hm ((@dualRatStruct_poly_iff L _ st m f).mp hf)
          intro rows hrows
          have hneg : ∀ j : Fin m, (fun i : Fin 2 => -rows j (1 - i)) ∈ relLt := fun j => by
            have hrj : rows j 0 < rows j 1 := hrows j
            change -rows j (1 - 0) < -rows j (1 - 1)
            simpa [neg_lt_neg_iff] using hrj
          have hres := hlt' (fun j i => -rows j (1 - i)) hneg
          change dualOp f (fun j => -rows j (1 - 0)) < dualOp f (fun j => -rows j (1 - 1)) at hres
          simp only [dualOp_eq, neg_neg, neg_lt_neg_iff] at hres
          exact hres
        have hppD : @IsStructurePolymorphism L ℚ (dualRatStruct L) 2 opPp :=
          (@dualRatStruct_poly_iff L _ st 2 opPp).mpr hdpp
        rcases @lt_pp_opPp_implies_t3_or_canonical L _ (dualRatStruct L) htempD hltD hppD with
          ht3D | h1 | h2 | h3
        · exact npHard_of_ppDef_dualRel_relT3 enc ((dualRatStruct_ppDef_iff relT3).mp ht3D)
        · exact absurd ((@dualRatStruct_poly_iff L _ st 2 opMi).mp h1) hdmi
        · exact absurd ((@dualRatStruct_poly_iff L _ st 2 opMx).mp h2) hdmx
        · exact absurd ((@dualRatStruct_poly_iff L _ st 2 opMin).mp h3) hdmin
      · exact npHard_of_ppDef_relBetw enc
          (lt_not_pp_not_ll_implies_ppDef_betw L hlt hpp hdpp hll hdll)
  · exact npHard_of_ppDef_relCycl enc hcycl
  · exact npHard_of_ppDef_relBetw enc hbetw
  · exact npHard_of_ppDef_relSep enc hsep
  · obtain ⟨hne_pp, ⟨T, hT_pp, h001, h100, hT_imp⟩ | ⟨T, hT_pp, h0012, h1200, hT_imp⟩⟩ :=
      equality_dichotomy_not_opLl hperm hconst hll
    · exact npHard_of_ppDef_eqT3 enc hperm hne_pp hT_pp h001 h100 hT_imp
    · exact npHard_of_ppDef_eqT4 enc hperm hne_pp hT_pp h0012 h1200 hT_imp

end TemporalNPCompleteness

end PaperLib.CSP

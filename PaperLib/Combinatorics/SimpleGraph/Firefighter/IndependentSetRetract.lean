/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.DecisionProblems
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Section and Retraction Between Firefighter and Independent Set

Constructs a canonical polynomial-time section-retraction pair between `FirefighterInstance` and
`IndependentSetInstance`, enabling unconditional $\mathrm{NP}$-hardness transfers from
`Computability.independentSetLanguage_isNPHard` under `encodeFirefighter`.

## Main declarations

- `Computability.embedFFToIndep`: embeds a `FirefighterInstance` into `IndependentSetInstance` by
  adjoining an apex vertex connected to the initially burning vertices.
- `Computability.retractIndepToFF`: extracts a `FirefighterInstance` from an
  `IndependentSetInstance` by deleting the last vertex and reading its neighborhood as the initial
  fire mask.
- `Computability.retractIndepToFF_embedFFToIndep`: left-inverse property `retractIndepToFF ∘
  embedFFToIndep = id`.
- `Computability.computableInPolyTime_embedFFToIndep`,
  `Computability.computableInPolyTime_retractIndepToFF`: polynomial-time computability of the
  section and retraction maps under the canonical encodings.
-/

public section

namespace Computability

/-! ### 1. Local Polynomial-Time Combinators -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) : (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma poly_finGraphAdjBit {α αΓ : Type} {ea : α → List αΓ}
    {fG : α → SimpleGraph.FinGraph} {fu fv : α → ℕ}
    (hG : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fG)
    (hu : ComputableInPolyTime ea unaryUnit fu) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ finGraphAdjBit (fG x) (fu x) (fv x)) := by
  have hbits : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
      dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]
  exact (pgetD (hG.comp hbits) (padd (pmul hu (hG.comp hn)) hv)).of_eq fun _ ↦ rfl

end LocalCombinators

/-! ### 2. Polynomial-Time Section and Retraction -/

section Retract

/-- Canonical polynomial-time embedding of `J : FirefighterInstance` into
`IndependentSetInstance`: adjoins an apex vertex `n` whose neighborhood in `{0, ..., n - 1}` is
exactly `fireSet J.initFire`, preserving `J.target`. -/
def embedFFToIndep (J : FirefighterInstance) : IndependentSetInstance :=
  (⟨J.graph.1 + 1,
    { Adj := fun u v ↦
        if hu : u.1 < J.graph.1 then
          if hv : v.1 < J.graph.1 then J.graph.2.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
          else J.initFire ⟨u.1, hu⟩ = true
        else if hv : v.1 < J.graph.1 then J.initFire ⟨v.1, hv⟩ = true else False
      symm := ⟨fun u v h ↦ by
        by_cases hu : u.1 < J.graph.1 <;> by_cases hv : v.1 < J.graph.1
        · simp only [hu, hv, ↓reduceDIte] at h ⊢; exact J.graph.2.adj_symm h
        · simpa [hu, hv] using h
        · simpa [hu, hv] using h
        · simp [hu, hv] at h⟩
      loopless := ⟨fun u h ↦ by
        by_cases hu : u.1 < J.graph.1
        · simp only [hu, ↓reduceDIte] at h; exact J.graph.2.loopless.irrefl ⟨u.1, hu⟩ h
        · simp [hu] at h⟩ }⟩, J.target)

/-- Number of vertices in `embedFFToIndep J`. -/
@[simp, grind =] lemma embedFFToIndep_numVertices (J : FirefighterInstance) :
    (embedFFToIndep J).1.1 = J.graph.1 + 1 := by dsimp [embedFFToIndep]

/-- Target independent-set cardinality in `embedFFToIndep J`. -/
@[simp, grind =] lemma embedFFToIndep_target (J : FirefighterInstance) :
    (embedFFToIndep J).2 = J.target := by dsimp [embedFFToIndep]

/-- Canonical polynomial-time retraction from `I : IndependentSetInstance` to
`FirefighterInstance`: on graphs with `n + 1` vertices, extracts the induced subgraph on
`{0, ..., n - 1}` and sets `initFire v` to the adjacency indicator with vertex `n`. -/
noncomputable def retractIndepToFF (I : IndependentSetInstance) : FirefighterInstance :=
  if h : I.1.1 = 0 then ⟨⟨0, ⊥⟩, Fin.elim0, 0⟩
  else
    let G : SimpleGraph (Fin (I.1.1 - 1)) :=
      { Adj := fun u v ↦ I.1.2.Adj ⟨u.1, by omega⟩ ⟨v.1, by omega⟩
        symm := ⟨fun _ _ hadj ↦ I.1.2.adj_symm hadj⟩
        loopless := ⟨fun u hadj ↦ I.1.2.loopless.irrefl ⟨u.1, by omega⟩ hadj⟩ }
    let F : Fin (I.1.1 - 1) → Bool := fun u ↦
      let _ := Classical.decRel I.1.2.Adj
      decide (I.1.2.Adj ⟨u.1, by omega⟩ ⟨I.1.1 - 1, by omega⟩)
    ⟨⟨I.1.1 - 1, G⟩, F, I.2⟩

/-- `retractIndepToFF` is a left inverse to `embedFFToIndep` on all `FirefighterInstance`s. -/
theorem retractIndepToFF_embedFFToIndep (J : FirefighterInstance) :
    retractIndepToFF (embedFFToIndep J) = J := by
  rcases J with ⟨⟨n, G⟩, F, t⟩
  dsimp only [retractIndepToFF, embedFFToIndep]
  rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero n))]
  refine FirefighterInstance.ext (Sigma.ext rfl (heq_of_eq ?_)) ?_ rfl
  · ext u v; simp
  · simp only [heq_eq_eq]; funext u; simp

private lemma encodeFirefighter_eq_tokens (J : FirefighterInstance) :
    encodeFirefighter J = ([J.graph.1, J.target].flatMap encodeUnaryNat) ++
        (SimpleGraph.encodeFinGraph J.graph ++ (List.finRange J.graph.1).map J.initFire) := by
  simp only [encodeFirefighter_def, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

private lemma encodeFirefighter_getD_adj (J : FirefighterInstance) {u v : Fin J.graph.1} :
    (encodeFirefighter J).getD (J.graph.1 + J.target + 2 + (u.1 * J.graph.1 + v.1)) false =
      let _ := Classical.decRel J.graph.2.Adj; decide (J.graph.2.Adj u v) := by
  have hpfx : (encodeUnaryNat J.graph.1 ++ encodeUnaryNat J.target).length =
      J.graph.1 + J.target + 2 := by simp [length_encodeUnaryNat]; omega
  rw [encodeFirefighter_def,
    List.append_assoc (encodeUnaryNat J.graph.1 ++ encodeUnaryNat J.target),
    List.getD_eq_getElem?_getD, ← hpfx, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (by
      rw [SimpleGraph.length_encodeFinGraph]; nlinarith [u.isLt, v.isLt]),
    ← List.getD_eq_getElem?_getD, getD_encodeFinGraph_eq]

private lemma encodeFirefighter_getD_fire (J : FirefighterInstance) {u : Fin J.graph.1} :
    (encodeFirefighter J).getD (J.graph.1 + J.target + 2 + J.graph.1 * J.graph.1 + u.1) false =
      J.initFire u := by
  have hpfx : (encodeUnaryNat J.graph.1 ++ encodeUnaryNat J.target ++
      SimpleGraph.encodeFinGraph J.graph).length =
      J.graph.1 + J.target + 2 + J.graph.1 * J.graph.1 := by
    simp [length_encodeUnaryNat, SimpleGraph.length_encodeFinGraph]; omega
  rw [encodeFirefighter_def, List.getD_eq_getElem?_getD, ← hpfx,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [u.isLt]), List.getElem_finRange]
  simp

/-- `embedFFToIndep` is computable in polynomial time from `encodeFirefighter` to
`encodeIndependentSet`. -/
theorem computableInPolyTime_embedFFToIndep :
    ComputableInPolyTime encodeFirefighter encodeIndependentSet embedFFToIndep := by
  have hbits : ComputableInPolyTime encodeFirefighter (id : List Bool → List Bool)
      encodeFirefighter :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn : ComputableInPolyTime encodeFirefighter unaryUnit (fun J ↦ J.graph.1) :=
    ((hbits.prodMk (pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun J ↦ by
      dsimp only [Function.comp_apply]
      rw [encodeFirefighter_eq_tokens, nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp)]
      rfl
  have ht : ComputableInPolyTime encodeFirefighter unaryUnit (fun J ↦ J.target) :=
    ((hbits.prodMk (pconst 1)).comp computableInPolyTime_nthUnaryToken).of_eq fun J ↦ by
      dsimp only [Function.comp_apply]
      rw [encodeFirefighter_eq_tokens, nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp)]
      rfl
  let enc2 := encodeProdList (encodeProdList encodeFirefighter unaryUnit) unaryUnit
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (FirefighterInstance × ℕ) × ℕ ↦ encodeFirefighter q.1.1) :=
    (pfst.comp pfst).comp hbits
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (FirefighterInstance × ℕ) × ℕ ↦ q.1.1.graph.1) := (pfst.comp pfst).comp hn
  have ht2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (FirefighterInstance × ℕ) × ℕ ↦ q.1.1.target) := (pfst.comp pfst).comp ht
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q : (FirefighterInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit (fun q : (FirefighterInstance × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hhdr2 := padd (padd hn2 ht2) (pconst 2)
  have hE := pgetD hbits2 (padd hhdr2 (padd (pmul hu2 hn2) hv2))
  have hFu := pgetD hbits2 (padd (padd hhdr2 (pmul hn2 hn2)) hu2)
  have hFv := pgetD hbits2 (padd (padd hhdr2 (pmul hn2 hn2)) hv2)
  have hcond := ((plt hu2 hn2).and (plt hv2 hn2)).and hE
    |>.or (((plt hu2 hn2).and (peq hv2 hn2)).and hFu)
    |>.or (((peq hu2 hn2).and (plt hv2 hn2)).and hFv)
  have hmat := (padd hn (pconst 1)).build_flatMap_bool
    ((pfst.comp (padd hn (pconst 1))).build_bool_list hcond)
  have hg : ComputableInPolyTime encodeFirefighter (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun J ↦
        ((List.range (J.graph.1 + 1)).flatMap fun u ↦
          (List.range (J.graph.1 + 1)).map fun v ↦
            (decide (u < J.graph.1) && decide (v < J.graph.1) &&
              (encodeFirefighter J).getD
                (J.graph.1 + J.target + 2 + (u * J.graph.1 + v)) false) ||
            (decide (u < J.graph.1) && decide (v = J.graph.1) &&
              (encodeFirefighter J).getD
                (J.graph.1 + J.target + 2 + J.graph.1 * J.graph.1 + u) false) ||
            (decide (u = J.graph.1) && decide (v < J.graph.1) &&
              (encodeFirefighter J).getD
                (J.graph.1 + J.target + 2 + J.graph.1 * J.graph.1 + v) false)).map
            Sum.inl ++ (unaryUnit J.target).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hmat.prodMk ht) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ M with outputsFun := fun J ↦ by simpa [encodeProdList_apply] using M.outputsFun J }⟩
  refine hg.of_encode_eq fun J ↦ ?_
  rw [encodeIndependentSet_apply]; dsimp only [embedFFToIndep]; congr 2
  rw [SimpleGraph.encodeFinGraph_def]
  refine flatMap_finRange_eq_range (J.graph.1 + 1) _ _ fun u ↦
    map_finRange_eq_range (J.graph.1 + 1) _ _ fun v ↦ ?_
  classical
  by_cases hu : u.1 < J.graph.1 <;> by_cases hv : v.1 < J.graph.1
  · have hget := encodeFirefighter_getD_adj J (u := ⟨u.1, hu⟩) (v := ⟨v.1, hv⟩)
    simp only [hu, hv, ↓reduceDIte, Nat.ne_of_lt hu, Nat.ne_of_lt hv, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.or_false]; exact hget.symm
  · have hveq : v.1 = J.graph.1 := by omega
    have hget := encodeFirefighter_getD_fire J (u := ⟨u.1, hu⟩)
    simp only [hu, hveq, Nat.lt_irrefl, ↓reduceDIte, Nat.ne_of_lt hu, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]; exact hget.symm
  · have hueq : u.1 = J.graph.1 := by omega
    have hget := encodeFirefighter_getD_fire J (u := ⟨v.1, hv⟩)
    simp only [hueq, hv, Nat.lt_irrefl, ↓reduceDIte, Nat.ne_of_lt hv, decide_true,
      decide_false, Bool.true_and, Bool.false_and, Bool.false_or]; exact hget.symm
  · have hueq : u.1 = J.graph.1 := by omega
    have hveq : v.1 = J.graph.1 := by omega
    simp only [hueq, hveq, Nat.lt_irrefl, ↓reduceDIte, decide_false, decide_true, Bool.false_and,
      Bool.false_or]; rfl

/-- `retractIndepToFF` is computable in polynomial time from `encodeIndependentSet` to
`encodeFirefighter`. -/
theorem computableInPolyTime_retractIndepToFF :
    ComputableInPolyTime encodeIndependentSet encodeFirefighter retractIndepToFF := by
  have hm := computableInPolyTime_numVertices_independentSet
  have ht := computableInPolyTime_target_independentSet
  have hn := psub hm (pconst 1)
  have hmat := hn.build_flatMap_bool ((pfst.comp hn).build_bool_list
    (poly_finGraphAdjBit ((pfst.comp pfst).comp computableInPolyTime_graph_independentSet)
      (pfst.comp psnd) psnd))
  have hfire := hn.build_bool_list (poly_finGraphAdjBit
    (pfst.comp computableInPolyTime_graph_independentSet) psnd (pfst.comp hn))
  have hmain := papp (papp (hn.comp computableInPolyTime_encodeUnaryNat)
      (ht.comp computableInPolyTime_encodeUnaryNat)) (papp hmat hfire)
  refine (ComputableInPolyTime.ite (peq hm (pconst 0)) (pconst [false, false]) hmain).of_encode_eq
    fun I ↦ ?_
  dsimp only [retractIndepToFF]
  by_cases h0 : I.1.1 = 0
  · simp [h0, encodeFirefighter_def, encodeUnaryNat_def, SimpleGraph.encodeFinGraph_def]
  · simp only [h0, ↓reduceDIte, decide_false, Bool.false_eq_true, encodeFirefighter_def,
      List.append_assoc]
    congr 2; congr 1
    · rw [SimpleGraph.encodeFinGraph_def]
      refine flatMap_finRange_eq_range (I.1.1 - 1) _ _ fun u ↦
        map_finRange_eq_range (I.1.1 - 1) _ _ fun v ↦ ?_
      classical
      exact (getD_encodeFinGraph_eq I.1 (i := ⟨u.1, by omega⟩) (j := ⟨v.1, by omega⟩)).symm
    · refine map_finRange_eq_range (I.1.1 - 1) _ _ fun u ↦ ?_
      classical
      exact (getD_encodeFinGraph_eq I.1 (i := ⟨u.1, by omega⟩) (j := ⟨I.1.1 - 1, by omega⟩)).symm

end Retract

end Computability

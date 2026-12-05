/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.IndependentSetRetract
public import PaperLib.Combinatorics.SimpleGraph.Firefighter.BipartiteReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# Unconditional $\mathrm{NP}$-Hardness of Firefighter on Connected Bipartite Graphs

Proves polynomial-time computability of `Computability.independentSetToFirefighterBipartite` and
establishes unconditional $\mathrm{NP}$-hardness of classical $b$-Firefighter for every `1 ≤ b`,
even restricted to connected bipartite simple graphs with a single initially burning vertex
(`Computability.bFirefighterConnectedBipartiteSingletonLanguage`), together with concrete positive
and negative separating witnesses.

## Main declarations

- `Computability.computableInPolyTime_independentSetToFirefighterBipartite`: polynomial-time
  computability of the layered bipartite gadget reduction.
- `Computability.polyTimeManyOneReducible_independentSet_bFirefighterConnectedBipartiteSingleton`,
  `Computability.polyTimeManyOneReducible_independentSet_bFirefighterBipartite`,
  `Computability.polyTimeManyOneReducible_independentSet_bFirefighterConnected`,
  `Computability.polyTimeManyOneReducible_independentSet_bFirefighter`: polynomial-time many-one
  reductions from `independentSetLanguage`.
- `Computability.bFirefighterConnectedBipartiteSingletonLanguage_isNPHard`,
  `Computability.bFirefighterBipartiteLanguage_isNPHard`,
  `Computability.bFirefighterConnectedLanguage_isNPHard`,
  `Computability.bFirefighterLanguage_isNPHard`: unconditional $\mathrm{NP}$-hardness theorems
  for every `1 ≤ b`.
- `Computability.independentSetToFirefighterBipartite_yesWitness_mem`,
  `Computability.independentSetToFirefighterBipartite_noWitness_not_mem`: concrete affirmative and
  negative instances.
-/

public section

namespace Computability

open BipartiteGadget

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

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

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

/-! ### 2. Polynomial-Time Computability, $\mathrm{NP}$-Hardness Theorems, and Witnesses -/

section ComplexityAndWitnesses

private lemma poly_ffM {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fk : α → ℕ} (b : ℕ)
    (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ffM b (fk x)) :=
  (padd (pmul (pconst b) hk) (pconst 2)).of_eq fun x ↦ (ffM_def b (fk x)).symm

private lemma poly_ffWV {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn fk : α → ℕ} (b : ℕ)
    (hn : ComputableInPolyTime ea unaryUnit fn) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ffWV b (fn x) (fk x)) :=
  (padd (padd (padd (padd (pconst 2) (pmul hk (poly_ffM b hk))) hn) (pmul hn hn))
    (pmul (pconst b) (padd hk (pconst 1)))).of_eq fun x ↦ (ffWV_def b (fn x) (fk x)).symm

private lemma poly_ffWD {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn fk : α → ℕ} (b : ℕ)
    (hn : ComputableInPolyTime ea unaryUnit fn) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ffWD b (fn x) (fk x)) :=
  (padd (padd (padd (padd (pconst 2) (pmul hk (poly_ffM b hk)))
    (pmul hn (padd (pconst 1) (poly_ffWV b hn hk)))) (pmul hn hn))
    (pmul (pconst b) (padd hk (pconst 2)))).of_eq fun x ↦ (ffWD_def b (fn x) (fk x)).symm

private lemma poly_ffVerts {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fn fk : α → ℕ} (b : ℕ)
    (hn : ComputableInPolyTime ea unaryUnit fn) (hk : ComputableInPolyTime ea unaryUnit fk) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ffVerts b (fn x) (fk x)) :=
  let ho2 := (padd (pconst 1) (pmul hk (poly_ffM b hk))).of_eq fun x ↦ (off₂_def b (fk x)).symm
  let ho3 := (padd ho2 (pmul hk (pconst (b - 1)))).of_eq fun x ↦ (off₃_def b (fk x)).symm
  let ho4 := (padd ho3 (pmul (pmul hk (pconst (b - 1))) (poly_ffWD b hn hk))).of_eq fun x ↦
    (off₄_def b (fn x) (fk x)).symm
  let ho5 := (padd ho4 (pconst b)).of_eq fun x ↦ (off₅_def b (fn x) (fk x)).symm
  let ho6 := (padd ho5 (pmul (pconst b) (poly_ffWD b hn hk))).of_eq fun x ↦
    (off₆_def b (fn x) (fk x)).symm
  let ho7 := (padd ho6 hn).of_eq fun x ↦ (off₇_def b (fn x) (fk x)).symm
  let ho8 := (padd ho7 (pmul hn (poly_ffWV b hn hk))).of_eq fun x ↦
    (off₈_def b (fn x) (fk x)).symm
  (padd ho8 (pmul hn hn)).of_eq fun x ↦ (ffVerts_def b (fn x) (fk x)).symm

private lemma poly_dirAdjNat {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (b : ℕ)
    {fI : α → IndependentSetInstance} {fx fy : α → ℕ}
    (hI : ComputableInPolyTime ea encodeIndependentSet fI)
    (hx : ComputableInPolyTime ea unaryUnit fx) (hy : ComputableInPolyTime ea unaryUnit fy) :
    ComputableInPolyTime ea encodeBool
      (fun q ↦ dirAdjNat b (fI q).1.1 (fI q).2 (finGraphAdjBit (fI q).1) (fx q) (fy q)) := by
  have hG : ComputableInPolyTime ea SimpleGraph.encodeFinGraph (fun q ↦ (fI q).1) :=
    (hI.comp computableInPolyTime_graph_independentSet).of_eq fun _ ↦ rfl
  have hn : ComputableInPolyTime ea unaryUnit (fun q ↦ (fI q).1.1) :=
    (hI.comp computableInPolyTime_numVertices_independentSet).of_eq fun _ ↦ rfl
  have hk : ComputableInPolyTime ea unaryUnit (fun q ↦ (fI q).2) :=
    (hI.comp computableInPolyTime_target_independentSet).of_eq fun _ ↦ rfl
  have hM := poly_ffM b hk; have hWV := poly_ffWV b hn hk; have hWD := poly_ffWD b hn hk
  have ho2 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₂ b (fI q).2) :=
    (padd (pconst 1) (pmul hk hM)).of_eq fun q ↦ (off₂_def b (fI q).2).symm
  have ho3 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₃ b (fI q).2) :=
    (padd ho2 (pmul hk (pconst (b - 1)))).of_eq fun q ↦ (off₃_def b (fI q).2).symm
  have ho4 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₄ b (fI q).1.1 (fI q).2) :=
    (padd ho3 (pmul (pmul hk (pconst (b - 1))) hWD)).of_eq fun q ↦
      (off₄_def b (fI q).1.1 (fI q).2).symm
  have ho5 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₅ b (fI q).1.1 (fI q).2) :=
    (padd ho4 (pconst b)).of_eq fun q ↦ (off₅_def b (fI q).1.1 (fI q).2).symm
  have ho6 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₆ b (fI q).1.1 (fI q).2) :=
    (padd ho5 (pmul (pconst b) hWD)).of_eq fun q ↦ (off₆_def b (fI q).1.1 (fI q).2).symm
  have ho7 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₇ b (fI q).1.1 (fI q).2) :=
    (padd ho6 hn).of_eq fun q ↦ (off₇_def b (fI q).1.1 (fI q).2).symm
  have ho8 : ComputableInPolyTime ea unaryUnit (fun q ↦ off₈ b (fI q).1.1 (fI q).2) :=
    (padd ho7 (pmul hn hWV)).of_eq fun q ↦ (off₈_def b (fI q).1.1 (fI q).2).symm
  have hV := poly_ffVerts b hn hk
  have ha := pdiv (psub hy ho8) hn; have hc := pmod (psub hy ho8) hn
  have hadj := poly_finGraphAdjBit hG ha hc
  have hB0 := (((ple (pconst 1) hy).and (plt hy ho2)).and (plt (psub hy (pconst 1)) hM)).or
    (((ple ho2 hy).and (plt hy ho3)).and (plt (psub hy ho2) (pconst (b - 1))))
    |>.or (((peq hk (pconst 1)).and (ple ho6 hy)).and (plt hy ho7))
  have ht := pdiv (psub hx (pconst 1)) hM
  have hB1 := (((ple (pconst 1) hy).and (plt hy ho2)).and (peq hy (padd hx hM))).or
    (((ple ho2 hy).and (plt hy ho3)).and
      (peq (pdiv (psub hy ho2) (pconst (b - 1))) (padd ht (pconst 1))))
    |>.or ((((ple (pconst 2) hk).and (peq ht (psub hk (pconst 2)))).and (ple ho6 hy)).and
      (plt hy ho7))
    |>.or (((peq ht (psub hk (pconst 1))).and (ple ho4 hy)).and (plt hy ho5))
    |>.or ((((peq ht (psub hk (pconst 1))).and (ple ho8 hy)).and (plt hy hV)).and
      ((plt ha hc).and hadj.not).not)
  have hB2 := ((ple ho3 hy).and (plt hy ho4)).and (peq (pdiv (psub hy ho3) hWD) (psub hx ho2))
  have hB4 := ((ple ho5 hy).and (plt hy ho6)).and (peq (pdiv (psub hy ho5) hWD) (psub hx ho4))
  have hv := psub hx ho6
  have hB6 := (((ple ho7 hy).and (plt hy ho8)).and (peq (pdiv (psub hy ho7) hWV) hv)).or
    (((((ple ho8 hy).and (plt hy hV)).and (plt ha hc)).and hadj.not).and
      ((peq hv ha).or (peq hv hc)))
  refine (ComputableInPolyTime.ite (peq hx (pconst 0)) hB0
    (ComputableInPolyTime.ite (plt hx ho2) hB1
      (ComputableInPolyTime.ite (plt hx ho3) hB2
        (ComputableInPolyTime.ite (plt hx ho4) (pconst false)
          (ComputableInPolyTime.ite (plt hx ho5) hB4
            (ComputableInPolyTime.ite (plt hx ho6) (pconst false)
              (ComputableInPolyTime.ite (plt hx ho7) hB6 (pconst false)))))))).of_eq fun q ↦ ?_
  rw [dirAdjNat_def]
  simp only [decide_eq_true_eq, Bool.and_assoc, Bool.or_assoc]

/-- `independentSetToFirefighterBipartite b` is computable in polynomial time from
`encodeIndependentSet` to `encodeFirefighter` for every `b : ℕ`. -/
theorem computableInPolyTime_independentSetToFirefighterBipartite (b : ℕ) :
    ComputableInPolyTime encodeIndependentSet encodeFirefighter
      (independentSetToFirefighterBipartite b) := by
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  have hV := poly_ffVerts b hn hk
  have hT : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I ↦ ffTarget b I.1.1 I.2) :=
    (padd (padd (pmul (padd (pmul (pconst (b - 1)) hk) (pconst b))
      (padd (pconst 1) (poly_ffWD b hn hk))) (pmul hk (padd (pconst 1) (poly_ffWV b hn hk))))
      (pdiv (pmul hk (psub hk (pconst 1))) (pconst 2))).of_eq fun I ↦ by
        rw [ffTarget_def, Nat.choose_two_right]
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hI2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hadj := (poly_dirAdjNat b hI2 (pfst.comp psnd) psnd).or
    (poly_dirAdjNat b hI2 psnd (pfst.comp psnd))
  have hmat := hV.build_flatMap_bool ((pfst.comp hV).build_bool_list hadj)
  have hfire := hV.build_bool_list (peq psnd (pconst 0))
  have hgad := papp (papp (hV.comp computableInPolyTime_encodeUnaryNat)
    (hT.comp computableInPolyTime_encodeUnaryNat)) (papp hmat hfire)
  have hmain := ComputableInPolyTime.ite (peq hk (pconst 0))
    (pconst (eb := (id : List Bool → List Bool))
      (encodeFirefighter ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 1⟩))
    (ComputableInPolyTime.ite (plt hn hk)
      (pconst (eb := (id : List Bool → List Bool))
        (encodeFirefighter ⟨⟨2, SimpleGraph.pathGraph 2⟩, fun v ↦ decide (v.1 = 0), 2⟩)) hgad)
  refine hmain.of_encode_eq fun I ↦ ?_
  by_cases h0 : I.2 = 0
  · rw [independentSetToFirefighterBipartite_of_zero b h0]; simp [h0]
  · by_cases hlt : I.1.1 < I.2
    · rw [independentSetToFirefighterBipartite_of_lt b h0 hlt]; simp [h0, hlt]
    · rw [independentSetToFirefighterBipartite_eq_gadget b h0 hlt]
      simp only [h0, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, encodeFirefighter_def,
        List.append_assoc]
      congr 2; congr 1
      · rw [SimpleGraph.encodeFinGraph_def]
        refine flatMap_finRange_eq_range (ffVerts b I.1.1 I.2) _ _ fun u ↦
          map_finRange_eq_range (ffVerts b I.1.1 I.2) _ _ fun v ↦ ?_
        classical
        dsimp only [Function.comp_apply]
        rw [← adjBoolNat_def]
        by_cases hadj : (gadgetGraph b I (Nat.pos_of_ne_zero h0)).Adj u v
        · rw [decide_eq_true hadj]; exact Eq.symm (gadgetGraph_adj_iff.mp hadj)
        · rw [decide_eq_false hadj]
          have hfalse : adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) u.1 v.1 ≠ true :=
            fun ht ↦ hadj (gadgetGraph_adj_iff.mpr ht)
          cases hval : adjBoolNat b I.1.1 I.2 (finGraphAdjBit I.1) u.1 v.1
          · rfl
          · exact absurd hval hfalse
      · exact map_finRange_eq_range (ffVerts b I.1.1 I.2) _ _ fun _ ↦ rfl

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`bFirefighterConnectedBipartiteSingletonLanguage b` for every `1 ≤ b`. -/
theorem polyTimeManyOneReducible_independentSet_bFirefighterConnectedBipartiteSingleton
    {b : ℕ} (hb : 1 ≤ b) :
    PolyTimeManyOneReducible encodeIndependentSet encodeFirefighter
      independentSetLanguage (bFirefighterConnectedBipartiteSingletonLanguage b) :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToFirefighterBipartite b,
    computableInPolyTime_independentSetToFirefighterBipartite b,
    fun I ↦ (independentSetToFirefighterBipartite_mem_iff hb I).symm⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`bFirefighterBipartiteLanguage b` for every `1 ≤ b`. -/
theorem polyTimeManyOneReducible_independentSet_bFirefighterBipartite {b : ℕ} (hb : 1 ≤ b) :
    PolyTimeManyOneReducible encodeIndependentSet encodeFirefighter
      independentSetLanguage (bFirefighterBipartiteLanguage b) :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToFirefighterBipartite b,
    computableInPolyTime_independentSetToFirefighterBipartite b,
    fun I ↦ (independentSetToFirefighterBipartite_mem_bipartite_iff hb I).symm⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to
`bFirefighterConnectedLanguage b` for every `1 ≤ b`. -/
theorem polyTimeManyOneReducible_independentSet_bFirefighterConnected {b : ℕ} (hb : 1 ≤ b) :
    PolyTimeManyOneReducible encodeIndependentSet encodeFirefighter
      independentSetLanguage (bFirefighterConnectedLanguage b) :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToFirefighterBipartite b,
    computableInPolyTime_independentSetToFirefighterBipartite b,
    fun I ↦ (independentSetToFirefighterBipartite_mem_connected_iff hb I).symm⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `bFirefighterLanguage b`
for every `1 ≤ b`. -/
theorem polyTimeManyOneReducible_independentSet_bFirefighter {b : ℕ} (hb : 1 ≤ b) :
    PolyTimeManyOneReducible encodeIndependentSet encodeFirefighter
      independentSetLanguage (bFirefighterLanguage b) :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToFirefighterBipartite b,
    computableInPolyTime_independentSetToFirefighterBipartite b,
    fun I ↦ (independentSetToFirefighterBipartite_mem_general_iff hb I).symm⟩

/-- For every `1 ≤ b`, `bFirefighterConnectedBipartiteSingletonLanguage b` is unconditionally
$\mathrm{NP}$-hard under `encodeFirefighter`. -/
theorem bFirefighterConnectedBipartiteSingletonLanguage_isNPHard {b : ℕ} (hb : 1 ≤ b) :
    IsNPHard encodeFirefighter (bFirefighterConnectedBipartiteSingletonLanguage b) :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_independentSet_bFirefighterConnectedBipartiteSingleton hb)
    embedFFToIndep retractIndepToFF computableInPolyTime_embedFFToIndep
    computableInPolyTime_retractIndepToFF retractIndepToFF_embedFFToIndep

/-- For every `1 ≤ b`, `bFirefighterBipartiteLanguage b` is unconditionally $\mathrm{NP}$-hard under
`encodeFirefighter`. -/
theorem bFirefighterBipartiteLanguage_isNPHard {b : ℕ} (hb : 1 ≤ b) :
    IsNPHard encodeFirefighter (bFirefighterBipartiteLanguage b) :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_independentSet_bFirefighterBipartite hb)
    embedFFToIndep retractIndepToFF computableInPolyTime_embedFFToIndep
    computableInPolyTime_retractIndepToFF retractIndepToFF_embedFFToIndep

/-- For every `1 ≤ b`, `bFirefighterConnectedLanguage b` is unconditionally $\mathrm{NP}$-hard under
`encodeFirefighter`. -/
theorem bFirefighterConnectedLanguage_isNPHard {b : ℕ} (hb : 1 ≤ b) :
    IsNPHard encodeFirefighter (bFirefighterConnectedLanguage b) :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_independentSet_bFirefighterConnected hb)
    embedFFToIndep retractIndepToFF computableInPolyTime_embedFFToIndep
    computableInPolyTime_retractIndepToFF retractIndepToFF_embedFFToIndep

/-- For every `1 ≤ b`, `bFirefighterLanguage b` is unconditionally $\mathrm{NP}$-hard under
`encodeFirefighter`. -/
theorem bFirefighterLanguage_isNPHard {b : ℕ} (hb : 1 ≤ b) :
    IsNPHard encodeFirefighter (bFirefighterLanguage b) :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_independentSet_bFirefighter hb)
    embedFFToIndep retractIndepToFF computableInPolyTime_embedFFToIndep
    computableInPolyTime_retractIndepToFF retractIndepToFF_embedFFToIndep

/-- Concrete positive witness: `independentSetToFirefighterBipartite 1 yesWitnessIndependentSet`
belongs to `bFirefighterConnectedBipartiteSingletonLanguage 1`. -/
theorem independentSetToFirefighterBipartite_yesWitness_mem :
    independentSetToFirefighterBipartite 1 yesWitnessIndependentSet ∈
      bFirefighterConnectedBipartiteSingletonLanguage 1 :=
  (independentSetToFirefighterBipartite_mem_iff le_rfl yesWitnessIndependentSet).mpr
    yesWitnessIndependentSet_mem

/-- Concrete negative witness: `independentSetToFirefighterBipartite 1 noWitnessIndependentSet`
does not belong to `bFirefighterConnectedBipartiteSingletonLanguage 1`. -/
theorem independentSetToFirefighterBipartite_noWitness_not_mem :
    independentSetToFirefighterBipartite 1 noWitnessIndependentSet ∉
      bFirefighterConnectedBipartiteSingletonLanguage 1 :=
  fun h ↦ noWitnessIndependentSet_not_mem
    ((independentSetToFirefighterBipartite_mem_iff le_rfl noWitnessIndependentSet).mp h)

end ComplexityAndWitnesses

end Computability

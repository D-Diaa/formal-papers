/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Firefighter.Basic
public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime

import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Firefighting Decision Problems and Polynomial-Time Graph Primitives

Canonical `Fin`-indexed problem carriers, prefix-free unary bit-string encodings, and
$\mathrm{P}$-time graph adjacency, bounded BFS reachability, odd/even walk parity, bipartiteness,
connectivity, and diameter primitives for classical, distance-restricted, and
distance-path-restricted firefighting (`$b$-Firefighter`, `DR-$b$-FF`, `DPR-$b$-FF`,
`Weighted-DPR-$b$-FF`).

## Main declarations

- **Carriers & encodings**: `Computability.FirefighterInstance`,
  `Computability.DistFirefighterInstance`, `Computability.WeightedDistFirefighterInstance`,
  `Computability.StepMoveInstance`, `Computability.encodeFirefighter`,
  `Computability.encodeDistFirefighter`, `Computability.encodeWeightedDistFirefighter`,
  `Computability.encodeStepMove`, and injectivity/length APIs.
- **Decision languages**: `Computability.bFirefighterLanguage`,
  `Computability.bFirefighterBipartiteLanguage`, `Computability.bFirefighterConnectedLanguage`,
  `Computability.bFirefighterConnectedBipartiteSingletonLanguage`,
  `Computability.drFirefighterLanguage`, `Computability.dprFirefighterLanguage`,
  `Computability.dprFirefighterBipartiteLanguage`,
  `Computability.weightedDprFirefighterLanguage`, `Computability.stepMoveValidLanguage`.
- **$\mathrm{P}$-time graph and move primitives**: `Computability.bfsReachBool`,
  `Computability.computableInPolyTime_bfsReachBool`, `Computability.evenOddWalkBool`,
  `Computability.isBipartiteFinGraphLanguage_inP`, `Computability.isConnectedFinGraphLanguage_inP`,
  `Computability.bipTwoColorFinGraph`, `Computability.graphDiamBool`,
  `Computability.computableInPolyTime_graphDiamBool`.
-/

@[expose] public section

namespace Computability

/-! ### 1. Prefix-Free Token Helpers and Local `ArrayMachine` Combinators -/

section Helpers

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

lemma nthUnaryToken_flatMap_encodeUnaryNat_append (ts : List ℕ) (tail : List Bool) {r : ℕ}
    (hr : r < ts.length) :
    nthUnaryToken (ts.flatMap encodeUnaryNat ++ tail) r = ts[r]'hr := by
  induction ts generalizing r with
  | nil => simp at hr
  | cons k ts ih =>
    rw [List.flatMap_cons, List.append_assoc, nthUnaryToken_encodeUnaryNat_append]
    cases r with
    | zero => rfl
    | succ r' => exact ih (by simp at hr; omega)

lemma getD_encodeFinGraph_eq (G : SimpleGraph.FinGraph) {i j : Fin G.1} :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  classical
  have hf : ∀ a : Fin G.1, ((List.finRange G.1).map fun b ↦ decide (G.2.Adj a b)).length = G.1 :=
    fun _ ↦ by simp
  have haux : ∀ (L : List (Fin G.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap fun a ↦ (List.finRange G.1).map fun b ↦ decide (G.2.Adj a b))[k * G.1 + j.1]'(by
        rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hf a), List.map_const',
          List.sum_replicate, smul_eq_mul]
        nlinarith [j.2]) =
      decide (G.2.Adj (L[k]'hk) j) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by simp [j.2])]
        simp
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp; nlinarith)]
        have hsub : (k + 1) * G.1 + j.1 -
            ((List.finRange G.1).map fun b ↦ decide (G.2.Adj a b)).length = k * G.1 + j.1 := by
          simp only [List.length_map, List.length_finRange]
          rw [Nat.succ_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hlen : i.1 * G.1 + j.1 < (SimpleGraph.encodeFinGraph G).length := by
    rw [SimpleGraph.length_encodeFinGraph]
    nlinarith [i.2, j.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  simpa [SimpleGraph.encodeFinGraph_def] using haux (List.finRange G.1) i.1 (by simp)

private lemma getD_append_right_of_le {α : Type*} (L₁ L₂ : List α) (d : α) {k : ℕ}
    (hk : L₁.length ≤ k) :
    (L₁ ++ L₂).getD k d = L₂.getD (k - L₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma eq_finGraph_and_fire_of_encode_tail {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)}
    {F₁ F₂ : Fin n → Bool}
    (htail : SimpleGraph.encodeFinGraph ⟨n, G₁⟩ ++ (List.finRange n).map F₁ =
      SimpleGraph.encodeFinGraph ⟨n, G₂⟩ ++ (List.finRange n).map F₂) :
    G₁ = G₂ ∧ F₁ = F₂ := by
  have hG : G₁ = G₂ := by
    have htake := congrArg (List.take (n * n)) htail
    have hlen₁ : (SimpleGraph.encodeFinGraph ⟨n, G₁⟩).length = n * n := by simp
    have hlen₂ : (SimpleGraph.encodeFinGraph ⟨n, G₂⟩).length = n * n := by simp
    rw [List.take_left' hlen₁, List.take_left' hlen₂] at htake
    exact eq_of_heq (Sigma.ext_iff.mp (SimpleGraph.encodeFinGraph_injective htake)).2
  subst hG
  have hF : (List.finRange n).map F₁ = (List.finRange n).map F₂ := by
    have := congrArg (List.drop (n * n)) htail
    simpa using this
  have hF_fun : F₁ = F₂ := funext fun v ↦ by
    have hv := congrArg (fun L : List Bool ↦ L[v.1]?.getD false) hF
    simpa [v.2] using hv
  exact ⟨rfl, hF_fun⟩

end Helpers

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

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pmin {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

private lemma pmax {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by
    by_cases h : f x ≤ g x <;> simp [h, le_of_not_ge]

private lemma list_any_const [Finite αΓ] (xs : List β) {P : β → α → Bool}
    (hP : ∀ y ∈ xs, ComputableInPolyTime ea encodeBool (P y)) :
    ComputableInPolyTime ea encodeBool (fun a ↦ xs.any fun y ↦ P y a) := by
  induction xs with
  | nil => simpa using (pconst false : ComputableInPolyTime ea encodeBool fun _ ↦ false)
  | cons y ys ih =>
    exact ((hP y (by simp)).or (ih fun z hz ↦ hP z (by simp [hz]))).of_eq fun a ↦ by simp

private lemma list_all_const [Finite αΓ] (xs : List β) {P : β → α → Bool}
    (hP : ∀ y ∈ xs, ComputableInPolyTime ea encodeBool (P y)) :
    ComputableInPolyTime ea encodeBool (fun a ↦ xs.all fun y ↦ P y a) := by
  induction xs with
  | nil => simpa using (pconst true : ComputableInPolyTime ea encodeBool fun _ ↦ true)
  | cons y ys ih =>
    exact ((hP y (by simp)).and (ih fun z hz ↦ hP z (by simp [hz]))).of_eq fun a ↦ by simp

private lemma iterUnary_const_eq (step : α → List Bool → List Bool)
    (init : α → List Bool) (a : α) : ∀ k : ℕ,
    iterUnary (fun p : (α × ℕ) × List Bool ↦ step p.1.1 p.2) init a k =
      iterUnary (fun p : (Unit × ℕ) × List Bool ↦ step a p.2) (fun _ ↦ init a) () k
  | 0 => by simp only [iterUnary_zero]
  | k + 1 => by simp only [iterUnary_succ, iterUnary_const_eq step init a k]

end LocalCombinators

/-! ### 2. Canonical Decision Problem Carriers, Encodings, and Languages -/

section CarriersAndLanguages

/-- Canonical carrier for `$b$-Firefighter`: a finite simple graph `graph`, a boolean initial-fire
indicator `initFire : Fin graph.1 → Bool`, and a positive target count `target : ℕ`. -/
@[ext]
structure FirefighterInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Indicator of initially burning vertices `F ⊆ Fin n`. -/
  initFire : Fin graph.1 → Bool
  /-- Target number of saved vertices `k`. -/
  target : ℕ

/-- Initial fire vertex subset `F ⊆ Fin n` associated with `initFire : Fin n → Bool`. -/
def fireSet {n : ℕ} (F : Fin n → Bool) : Set (Fin n) := {v | F v = true}

lemma fireSet_def {n : ℕ} (F : Fin n → Bool) : fireSet F = {v | F v = true} := rfl

@[simp, grind =]
lemma mem_fireSet_iff {n : ℕ} {F : Fin n → Bool} {v : Fin n} :
    v ∈ fireSet F ↔ F v = true := Iff.rfl

/-- Canonical bit-string encoding of `FirefighterInstance`: unary `n`, unary `target`, row-major
adjacency bits, and `n` initial-fire bits. -/
noncomputable def encodeFirefighter (I : FirefighterInstance) : List Bool :=
  encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.target ++
    SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire

lemma encodeFirefighter_def (I : FirefighterInstance) :
    encodeFirefighter I =
      encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.target ++
        SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire := rfl

@[simp, grind =]
lemma length_encodeFirefighter (I : FirefighterInstance) :
    (encodeFirefighter I).length =
      I.graph.1 + 1 + (I.target + 1) + I.graph.1 * I.graph.1 + I.graph.1 := by
  simp only [encodeFirefighter_def, List.length_append, length_encodeUnaryNat,
    SimpleGraph.length_encodeFinGraph, List.length_map, List.length_finRange]

theorem encodeFirefighter_injective : Function.Injective encodeFirefighter := by
  rintro ⟨⟨n₁, G₁⟩, F₁, k₁⟩ ⟨⟨n₂, G₂⟩, F₂, k₂⟩ heq
  have hn : n₁ = n₂ := by
    have h0 := congrArg (fun L ↦ nthUnaryToken L 0) heq
    rw [encodeFirefighter_def, List.append_assoc, List.append_assoc,
      encodeFirefighter_def, List.append_assoc, List.append_assoc] at h0
    simpa [nthUnaryToken_encodeUnaryNat_append] using h0
  subst hn
  have hk : k₁ = k₂ := by
    have h1 := congrArg (fun L ↦ nthUnaryToken L 1) heq
    rw [encodeFirefighter_def, List.append_assoc, List.append_assoc,
      encodeFirefighter_def, List.append_assoc, List.append_assoc] at h1
    simpa [nthUnaryToken_encodeUnaryNat_append] using h1
  subst hk
  have htail :
      SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map F₁ =
        SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩ ++ (List.finRange n₁).map F₂ := by
    have := congrArg (List.drop ((encodeUnaryNat n₁ ++ encodeUnaryNat k₁).length)) heq
    rw [encodeFirefighter_def, encodeFirefighter_def,
      List.append_assoc _ _ ((List.finRange n₁).map F₁),
      List.append_assoc _ _ ((List.finRange n₁).map F₂),
      List.drop_left' rfl, List.drop_left' rfl] at this
    exact this
  obtain ⟨hG, hF⟩ := eq_finGraph_and_fire_of_encode_tail htail
  subst hG hF
  rfl

/-- Canonical carrier for `DR-$b$-FF` and `DPR-$b$-FF`: a finite simple graph `graph`, an
initial-fire indicator `initFire`, a movement distance bound `distBound`, and a target count
`target`. -/
@[ext]
structure DistFirefighterInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Indicator of initially burning vertices `F ⊆ Fin n`. -/
  initFire : Fin graph.1 → Bool
  /-- Distance bound `d ≥ 1` per move. -/
  distBound : ℕ
  /-- Target number of saved vertices `k`. -/
  target : ℕ

/-- Canonical bit-string encoding of `DistFirefighterInstance`: unary `n`, unary `distBound`,
unary `target`, row-major adjacency bits, and `n` initial-fire bits. -/
noncomputable def encodeDistFirefighter (I : DistFirefighterInstance) : List Bool :=
  encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.distBound ++ encodeUnaryNat I.target ++
    SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire

lemma encodeDistFirefighter_def (I : DistFirefighterInstance) :
    encodeDistFirefighter I =
      encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.distBound ++ encodeUnaryNat I.target ++
        SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire := rfl

@[simp, grind =]
lemma length_encodeDistFirefighter (I : DistFirefighterInstance) :
    (encodeDistFirefighter I).length =
      I.graph.1 + 1 + (I.distBound + 1) + (I.target + 1) + I.graph.1 * I.graph.1 + I.graph.1 := by
  simp only [encodeDistFirefighter_def, List.length_append, length_encodeUnaryNat,
    SimpleGraph.length_encodeFinGraph, List.length_map, List.length_finRange]

theorem encodeDistFirefighter_injective : Function.Injective encodeDistFirefighter := by
  rintro ⟨⟨n₁, G₁⟩, F₁, d₁, k₁⟩ ⟨⟨n₂, G₂⟩, F₂, d₂, k₂⟩ heq
  have htok : ∀ (r : ℕ) (hr : r < 3),
      ([n₁, d₁, k₁] : List ℕ)[r]'hr = ([n₂, d₂, k₂] : List ℕ)[r]'hr := fun r hr ↦ by
    have := congrArg (fun L ↦ nthUnaryToken L r) heq
    rw [encodeDistFirefighter_def,
      show encodeUnaryNat n₁ ++ encodeUnaryNat d₁ ++ encodeUnaryNat k₁ ++
          SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map F₁ =
        ([n₁, d₁, k₁].flatMap encodeUnaryNat) ++
          (SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map F₁) by
        simp [List.append_assoc],
      encodeDistFirefighter_def,
      show encodeUnaryNat n₂ ++ encodeUnaryNat d₂ ++ encodeUnaryNat k₂ ++
          SimpleGraph.encodeFinGraph ⟨n₂, G₂⟩ ++ (List.finRange n₂).map F₂ =
        ([n₂, d₂, k₂].flatMap encodeUnaryNat) ++
          (SimpleGraph.encodeFinGraph ⟨n₂, G₂⟩ ++ (List.finRange n₂).map F₂) by
        simp [List.append_assoc],
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega),
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega)] at this
    exact this
  have hn : n₁ = n₂ := htok 0 (by decide)
  have hd : d₁ = d₂ := htok 1 (by decide)
  have hk : k₁ = k₂ := htok 2 (by decide)
  subst hn hd hk
  have htail :
      SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map F₁ =
        SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩ ++ (List.finRange n₁).map F₂ := by
    have := congrArg (List.drop
      (encodeUnaryNat n₁ ++ encodeUnaryNat d₁ ++ encodeUnaryNat k₁).length) heq
    rw [encodeDistFirefighter_def, encodeDistFirefighter_def,
      List.append_assoc _ _ ((List.finRange n₁).map F₁),
      List.append_assoc _ _ ((List.finRange n₁).map F₂),
      List.drop_left' rfl, List.drop_left' rfl] at this
    exact this
  obtain ⟨hG, hF⟩ := eq_finGraph_and_fire_of_encode_tail htail
  subst hG hF
  rfl

/-- Canonical carrier for `Weighted-DPR-$b$-FF` with nonnegative integer vertex weights. -/
@[ext]
structure WeightedDistFirefighterInstance where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Indicator of initially burning vertices `F ⊆ Fin n`. -/
  initFire : Fin graph.1 → Bool
  /-- Distance bound `d ≥ 1` per move. -/
  distBound : ℕ
  /-- Nonnegative integer vertex weights `w : Fin n → ℕ`. -/
  weights : Fin graph.1 → ℕ
  /-- Target total saved weight `k`. -/
  target : ℕ

/-- Canonical bit-string encoding of `WeightedDistFirefighterInstance`: unary `n`, unary
`distBound`, unary `target`, unary vertex weights, row-major adjacency bits, and `n` fire bits. -/
noncomputable def encodeWeightedDistFirefighter (I : WeightedDistFirefighterInstance) : List Bool :=
  encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.distBound ++ encodeUnaryNat I.target ++
    ((List.finRange I.graph.1).flatMap fun v ↦ encodeUnaryNat (I.weights v)) ++
    SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire

lemma encodeWeightedDistFirefighter_def (I : WeightedDistFirefighterInstance) :
    encodeWeightedDistFirefighter I =
      encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.distBound ++ encodeUnaryNat I.target ++
        ((List.finRange I.graph.1).flatMap fun v ↦ encodeUnaryNat (I.weights v)) ++
        SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire := rfl

private lemma encodeWeightedDistFirefighter_eq_tokens (I : WeightedDistFirefighterInstance) :
    encodeWeightedDistFirefighter I =
      ([I.graph.1, I.distBound, I.target] ++ (List.finRange I.graph.1).map I.weights).flatMap
        encodeUnaryNat ++
      (SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.initFire) := by
  simp only [encodeWeightedDistFirefighter_def, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.flatMap_map, List.append_assoc]

theorem encodeWeightedDistFirefighter_injective :
    Function.Injective encodeWeightedDistFirefighter := by
  rintro ⟨⟨n₁, G₁⟩, F₁, d₁, w₁, k₁⟩ ⟨⟨n₂, G₂⟩, F₂, d₂, w₂, k₂⟩ heq
  have htok : ∀ (r : ℕ) (hr : r < 3),
      ([n₁, d₁, k₁] ++ (List.finRange n₁).map w₁)[r]'(by simp; omega) =
        ([n₂, d₂, k₂] ++ (List.finRange n₂).map w₂)[r]'(by simp; omega) := fun r hr ↦ by
    have h0 := congrArg (fun L ↦ nthUnaryToken L r) heq
    rw [encodeWeightedDistFirefighter_eq_tokens, encodeWeightedDistFirefighter_eq_tokens,
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega),
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega)] at h0
    exact h0
  have hn : n₁ = n₂ := htok 0 (by decide)
  have hd : d₁ = d₂ := htok 1 (by decide)
  have hk : k₁ = k₂ := htok 2 (by decide)
  subst hn hd hk
  have hw : w₁ = w₂ := funext fun v ↦ by
    have h0 := congrArg (fun L ↦ nthUnaryToken L (3 + v.1)) heq
    rw [encodeWeightedDistFirefighter_eq_tokens, encodeWeightedDistFirefighter_eq_tokens,
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega),
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega),
      List.getElem_append_right (by simp), List.getElem_append_right (by simp)] at h0
    simpa using h0
  subst hw
  have htail :
      SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map F₁ =
        SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩ ++ (List.finRange n₁).map F₂ := by
    let pfx := ([n₁, d₁, k₁] ++ (List.finRange n₁).map w₁).flatMap encodeUnaryNat
    have := congrArg (List.drop pfx.length) heq
    rw [encodeWeightedDistFirefighter_eq_tokens, encodeWeightedDistFirefighter_eq_tokens,
      List.drop_left' rfl, List.drop_left' rfl] at this
    exact this
  obtain ⟨hG, hF⟩ := eq_finGraph_and_fire_of_encode_tail htail
  subst hG hF
  rfl

/-- Canonical carrier for single-step firefighter move verification (`b` firefighters moving from
`prevPos` to `nextPos` under graph `graph`, burnt set `burnt`, distance bound `distBound`, and
boolean flag `pathRestricted`). -/
@[ext]
structure StepMoveInstance (b : ℕ) where
  /-- Underlying finite simple graph `⟨n, G⟩`. -/
  graph : SimpleGraph.FinGraph
  /-- Indicator of currently burnt vertices. -/
  burnt : Fin graph.1 → Bool
  /-- Movement distance bound `d`. -/
  distBound : ℕ
  /-- Whether movement must avoid burnt vertices (`DPR` vs `DR`). -/
  pathRestricted : Bool
  /-- Firefighter positions before the move. -/
  prevPos : Fin b → Fin graph.1
  /-- Firefighter positions after the move. -/
  nextPos : Fin b → Fin graph.1

/-- Canonical bit-string encoding of `StepMoveInstance b`. -/
noncomputable def encodeStepMove (b : ℕ) (I : StepMoveInstance b) : List Bool :=
  encodeUnaryNat I.graph.1 ++ encodeUnaryNat I.distBound ++
    ((List.finRange b).flatMap fun i ↦ encodeUnaryNat (I.prevPos i).1) ++
    ((List.finRange b).flatMap fun i ↦ encodeUnaryNat (I.nextPos i).1) ++
    [I.pathRestricted] ++
    SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.burnt

private lemma encodeStepMove_eq_tokens (b : ℕ) (I : StepMoveInstance b) :
    encodeStepMove b I =
      ([I.graph.1, I.distBound] ++
          (List.finRange b).map (fun i ↦ (I.prevPos i).1) ++
          (List.finRange b).map (fun i ↦ (I.nextPos i).1)).flatMap encodeUnaryNat ++
        ([I.pathRestricted] ++
          SimpleGraph.encodeFinGraph I.graph ++ (List.finRange I.graph.1).map I.burnt) := by
  simp only [encodeStepMove, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.flatMap_map, List.append_assoc]

theorem encodeStepMove_injective (b : ℕ) : Function.Injective (encodeStepMove b) := by
  rintro ⟨⟨n₁, G₁⟩, B₁, d₁, pr₁, p₁, q₁⟩ ⟨⟨n₂, G₂⟩, B₂, d₂, pr₂, p₂, q₂⟩ heq
  have htok : ∀ (r : ℕ) (hr : r < 2 + 2 * b),
      ([n₁, d₁] ++ (List.finRange b).map (fun i ↦ (p₁ i).1) ++
        (List.finRange b).map (fun i ↦ (q₁ i).1))[r]'(by simp; omega) =
      ([n₂, d₂] ++ (List.finRange b).map (fun i ↦ (p₂ i).1) ++
        (List.finRange b).map (fun i ↦ (q₂ i).1))[r]'(by simp; omega) := fun r hr ↦ by
    have h0 := congrArg (fun L ↦ nthUnaryToken L r) heq
    rw [encodeStepMove_eq_tokens, encodeStepMove_eq_tokens,
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega),
      nthUnaryToken_flatMap_encodeUnaryNat_append _ _ (by simp; omega)] at h0
    exact h0
  have hn : n₁ = n₂ := htok 0 (by omega)
  have hd : d₁ = d₂ := htok 1 (by omega)
  subst hn hd
  have hp : p₁ = p₂ := funext fun i ↦ Fin.ext <| by
    have hidx : ∀ (p q : Fin b → Fin n₁),
        ([n₁, d₁] ++ (List.finRange b).map (fun j ↦ (p j).1) ++
          (List.finRange b).map (fun j ↦ (q j).1))[2 + i.1]'(by simp; omega) = (p i).1 := by
      intro p q
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
      simp
    simpa only [hidx] using htok (2 + i.1) (by omega)
  have hq : q₁ = q₂ := funext fun i ↦ Fin.ext <| by
    have hidx : ∀ (p q : Fin b → Fin n₁),
        ([n₁, d₁] ++ (List.finRange b).map (fun j ↦ (p j).1) ++
          (List.finRange b).map (fun j ↦ (q j).1))[2 + b + i.1]'(by simp; omega) =
          (q i).1 := by
      intro p q
      rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange]
      congr 2
      ext
      simp
      omega
    simpa only [hidx] using htok (2 + b + i.1) (by omega)
  subst hp hq
  have htail :
      [pr₁] ++ SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map B₁ =
        [pr₂] ++ SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩ ++ (List.finRange n₁).map B₂ := by
    let pfx := ([n₁, d₁] ++ (List.finRange b).map (fun i ↦ (p₁ i).1) ++
      (List.finRange b).map (fun i ↦ (q₁ i).1)).flatMap encodeUnaryNat
    have := congrArg (List.drop pfx.length) heq
    rw [encodeStepMove_eq_tokens, encodeStepMove_eq_tokens,
      List.drop_left' rfl, List.drop_left' rfl] at this
    simpa [List.append_assoc] using this
  have hpr : pr₁ = pr₂ := by
    have := congrArg List.head? htail
    simpa using this
  subst hpr
  have htail₂ :
      SimpleGraph.encodeFinGraph ⟨n₁, G₁⟩ ++ (List.finRange n₁).map B₁ =
        SimpleGraph.encodeFinGraph ⟨n₁, G₂⟩ ++ (List.finRange n₁).map B₂ := by
    have := congrArg List.tail htail
    simpa using this
  obtain ⟨hG, hB⟩ := eq_finGraph_and_fire_of_encode_tail htail₂
  subst hG hB
  rfl

/-- Decision language for `$b$-Firefighter`. -/
def bFirefighterLanguage (b : ℕ) : Set FirefighterInstance :=
  {I | 1 ≤ I.target ∧
    I.target ≤ SimpleGraph.maxVerticesSaved I.graph.2 (fireSet I.initFire) b}

lemma bFirefighterLanguage_def (b : ℕ) :
    bFirefighterLanguage b =
      {I | 1 ≤ I.target ∧
        I.target ≤ SimpleGraph.maxVerticesSaved I.graph.2 (fireSet I.initFire) b} := rfl

@[simp, grind =]
lemma mem_bFirefighterLanguage_iff {b : ℕ} {I : FirefighterInstance} :
    I ∈ bFirefighterLanguage b ↔
      1 ≤ I.target ∧
        I.target ≤ SimpleGraph.maxVerticesSaved I.graph.2 (fireSet I.initFire) b := Iff.rfl

/-- Decision language for `$b$-Firefighter` restricted to bipartite graphs. -/
def bFirefighterBipartiteLanguage (b : ℕ) : Set FirefighterInstance :=
  {I | I ∈ bFirefighterLanguage b ∧ I.graph.2.IsBipartite}

@[simp, grind =]
lemma mem_bFirefighterBipartiteLanguage_iff {b : ℕ} {I : FirefighterInstance} :
    I ∈ bFirefighterBipartiteLanguage b ↔
      I ∈ bFirefighterLanguage b ∧ I.graph.2.IsBipartite := Iff.rfl

/-- Decision language for `$b$-Firefighter` restricted to connected graphs. -/
def bFirefighterConnectedLanguage (b : ℕ) : Set FirefighterInstance :=
  {I | I ∈ bFirefighterLanguage b ∧ I.graph.2.Connected}

@[simp, grind =]
lemma mem_bFirefighterConnectedLanguage_iff {b : ℕ} {I : FirefighterInstance} :
    I ∈ bFirefighterConnectedLanguage b ↔
      I ∈ bFirefighterLanguage b ∧ I.graph.2.Connected := Iff.rfl

/-- Decision language for `$b$-Firefighter` restricted to connected bipartite graphs with
singleton initial fire (`|F| = 1`). -/
def bFirefighterConnectedBipartiteSingletonLanguage (b : ℕ) : Set FirefighterInstance :=
  {I | I ∈ bFirefighterBipartiteLanguage b ∧
    I.graph.2.Connected ∧ (fireSet I.initFire).ncard = 1}

@[simp, grind =]
lemma mem_bFirefighterConnectedBipartiteSingletonLanguage_iff {b : ℕ}
    {I : FirefighterInstance} :
    I ∈ bFirefighterConnectedBipartiteSingletonLanguage b ↔
      I ∈ bFirefighterBipartiteLanguage b ∧
        I.graph.2.Connected ∧ (fireSet I.initFire).ncard = 1 := Iff.rfl

/-- Decision language for `DR-$b$-FF`. -/
def drFirefighterLanguage (b : ℕ) : Set DistFirefighterInstance :=
  {I | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
    I.target ≤ SimpleGraph.maxVerticesSavedDist I.graph.2 (fireSet I.initFire) b I.distBound}

lemma drFirefighterLanguage_def (b : ℕ) :
    drFirefighterLanguage b =
      {I | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        I.target ≤
          SimpleGraph.maxVerticesSavedDist I.graph.2 (fireSet I.initFire) b I.distBound} := rfl

@[simp, grind =]
lemma mem_drFirefighterLanguage_iff {b : ℕ} {I : DistFirefighterInstance} :
    I ∈ drFirefighterLanguage b ↔
      1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        I.target ≤
          SimpleGraph.maxVerticesSavedDist I.graph.2 (fireSet I.initFire) b I.distBound := Iff.rfl

/-- Decision language for `DPR-$b$-FF`. -/
def dprFirefighterLanguage (b : ℕ) : Set DistFirefighterInstance :=
  {I | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
    I.target ≤ SimpleGraph.maxVerticesSavedPath I.graph.2 (fireSet I.initFire) b I.distBound}

lemma dprFirefighterLanguage_def (b : ℕ) :
    dprFirefighterLanguage b =
      {I | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        I.target ≤
          SimpleGraph.maxVerticesSavedPath I.graph.2 (fireSet I.initFire) b I.distBound} := rfl

@[simp, grind =]
lemma mem_dprFirefighterLanguage_iff {b : ℕ} {I : DistFirefighterInstance} :
    I ∈ dprFirefighterLanguage b ↔
      1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        I.target ≤
          SimpleGraph.maxVerticesSavedPath I.graph.2 (fireSet I.initFire) b I.distBound := Iff.rfl

/-- Decision language for `DPR-$b$-FF` restricted to bipartite graphs. -/
def dprFirefighterBipartiteLanguage (b : ℕ) : Set DistFirefighterInstance :=
  {I | I ∈ dprFirefighterLanguage b ∧ I.graph.2.IsBipartite}

@[simp, grind =]
lemma mem_dprFirefighterBipartiteLanguage_iff {b : ℕ} {I : DistFirefighterInstance} :
    I ∈ dprFirefighterBipartiteLanguage b ↔
      I ∈ dprFirefighterLanguage b ∧ I.graph.2.IsBipartite := Iff.rfl

/-- Decision language for `Weighted-DPR-$b$-FF` on nonnegative integer vertex weights. -/
def weightedDprFirefighterLanguage (b : ℕ) : Set WeightedDistFirefighterInstance :=
  {I | 1 ≤ I.distBound ∧ 1 ≤ I.target ∧
    (I.target : ℝ) ≤
      SimpleGraph.weightedMaxSavedPath (fun v ↦ (I.weights v : ℝ))
        I.graph.2 (fireSet I.initFire) b I.distBound}

@[simp, grind =]
lemma mem_weightedDprFirefighterLanguage_iff {b : ℕ}
    {I : WeightedDistFirefighterInstance} :
    I ∈ weightedDprFirefighterLanguage b ↔
      1 ≤ I.distBound ∧ 1 ≤ I.target ∧
        (I.target : ℝ) ≤
          SimpleGraph.weightedMaxSavedPath (fun v ↦ (I.weights v : ℝ))
            I.graph.2 (fireSet I.initFire) b I.distBound := Iff.rfl

/-- Decision language of valid single-step firefighter moves via auxiliary bipartite perfect
matching (`SimpleGraph.stepMoveRel`). -/
def stepMoveValidLanguage (b : ℕ) : Set (StepMoveInstance b) :=
  {I | ∃ m : Fin b ≃ Fin b,
    BipartiteAssignment.IsPerfectMatching
      (SimpleGraph.stepMoveRel I.graph.2 (fireSet I.burnt)
        (if I.pathRestricted then .pathRestricted I.distBound else .dist I.distBound)
        I.prevPos I.nextPos) m}

@[simp, grind =]
lemma mem_stepMoveValidLanguage_iff {b : ℕ} {I : StepMoveInstance b} :
    I ∈ stepMoveValidLanguage b ↔
      ∃ m : Fin b ≃ Fin b,
        BipartiteAssignment.IsPerfectMatching
          (SimpleGraph.stepMoveRel I.graph.2 (fireSet I.burnt)
            (if I.pathRestricted then .pathRestricted I.distBound else .dist I.distBound)
            I.prevPos I.nextPos) m := Iff.rfl

end CarriersAndLanguages

/-! ### 3. Bounded Boolean BFS Reachability and Parity Walk Verification -/

section ReachabilityAndBipartite

/-- One step of Boolean frontier expansion on `Fin n` avoiding vertices in `avoid`. -/
def bfsReachStep (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (s : List Bool) : List Bool :=
  (List.range n).map fun y ↦
    !avoid y && (s.getD y false || (List.range n).any fun x ↦ s.getD x false && adj x y)

/-- Boolean reachability vector of length `n` from source `u` in at most `k` steps avoiding
`avoid`. -/
def bfsReachVec (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (u k : ℕ) : List Bool :=
  iterUnary (fun p ↦ bfsReachStep n adj avoid p.2)
    (fun _ ↦ (List.range n).map fun y ↦ decide (y = u) && !avoid u) () k

/-- Boolean test whether `v` is reachable from `u` in at most `k` steps avoiding `avoid`. -/
def bfsReachBool (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (u v k : ℕ) : Bool :=
  (bfsReachVec n adj avoid u k).getD v false

private lemma length_bfsReachVec (n : ℕ) (adj : ℕ → ℕ → Bool) (avoid : ℕ → Bool) (u k : ℕ) :
    (bfsReachVec n adj avoid u k).length = n := by
  cases k <;> simp [bfsReachVec, bfsReachStep]

private lemma bfsReachBool_iff_exists_walk {G : SimpleGraph.FinGraph} {avoid : Fin G.1 → Bool}
    {adj : ℕ → ℕ → Bool} {avoidN : ℕ → Bool}
    (havoid : ∀ x : Fin G.1, avoidN x.1 = avoid x)
    (hadj : ∀ x y : Fin G.1, adj x.1 y.1 = true ↔ G.2.Adj x y)
    {u : Fin G.1} :
    ∀ (k : ℕ) (v : Fin G.1),
      bfsReachBool G.1 adj avoidN u.1 v.1 k = true ↔
        ∃ (hu : avoid u = false) (hv : avoid v = false),
          ∃ w : (G.2.induce {z | avoid z = false}).Walk ⟨u, hu⟩ ⟨v, hv⟩, w.length ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v
    simp only [bfsReachBool, bfsReachVec, iterUnary_zero, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range v.2, Option.map_some, Option.getD_some,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', havoid u]
    constructor
    · rintro ⟨hvu, hu⟩
      obtain rfl : v = u := Fin.ext hvu
      exact ⟨hu, hu, .nil, by simp⟩
    · rintro ⟨hu, hv, w, hw⟩
      have hnil : w.length = 0 := Nat.eq_zero_of_le_zero hw
      have heq := w.eq_of_length_eq_zero hnil
      exact ⟨congrArg (fun z : ↥{z | avoid z = false} ↦ z.1.1) heq.symm, hu⟩
  | succ k ih =>
    intro v
    simp only [bfsReachBool, bfsReachVec, iterUnary_succ, bfsReachStep,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2, Option.map_some,
      Option.getD_some, Bool.and_eq_true, Bool.not_eq_true', havoid v, Bool.or_eq_true,
      List.any_eq_true, List.mem_range]
    change (avoid v = false ∧ (bfsReachBool G.1 adj avoidN u.1 v.1 k = true ∨
      ∃ x < G.1, bfsReachBool G.1 adj avoidN u.1 x k = true ∧ adj x v.1 = true)) ↔ _
    constructor
    · rintro ⟨hv, hprev | ⟨x, hx, hxk, haxv⟩⟩
      · obtain ⟨hu, _, w, hw⟩ := (ih v).mp hprev
        exact ⟨hu, hv, w, Nat.le_succ_of_le hw⟩
      · obtain ⟨hu, hx_av, w, hw⟩ := (ih ⟨x, hx⟩).mp hxk
        have hxv : (G.2.induce {z | avoid z = false}).Adj ⟨⟨x, hx⟩, hx_av⟩ ⟨v, hv⟩ :=
          (hadj ⟨x, hx⟩ v).mp haxv
        refine ⟨hu, hv, w.concat hxv, ?_⟩
        rw [SimpleGraph.Walk.length_concat]
        exact Nat.succ_le_succ hw
    · rintro ⟨hu, hv, w, hw⟩
      refine ⟨hv, ?_⟩
      rcases Nat.le_or_eq_of_le_succ hw with hle | heq
      · exact Or.inl ((ih v).mpr ⟨hu, hv, w, hle⟩)
      · cases hwr : w.reverse with
        | nil =>
          have hlen := congrArg SimpleGraph.Walk.length hwr
          simp [heq] at hlen
        | @cons _ y _ hvy w' =>
          have hlen : w'.length = k := by
            have := congrArg SimpleGraph.Walk.length hwr
            simp only [SimpleGraph.Walk.length_reverse, heq, SimpleGraph.Walk.length_cons] at this
            omega
          right
          refine ⟨y.1.1, y.1.2, (ih y.1).mpr ⟨hu, y.2, w'.reverse, by simpa using hlen.le⟩,
            (hadj y.1 v).mpr hvy.symm⟩

private lemma walk_length_le_card_pred {V : Type*} [Fintype V]
    {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    ∃ p : G.Walk u v, p.length ≤ w.length ∧ p.length < Fintype.card V := by
  classical
  exact ⟨w.bypass, w.length_bypass_le_length, w.bypass_isPath.length_lt⟩

lemma canStepMove_dist_iff_bfs {G : SimpleGraph.FinGraph} {B : Set (Fin G.1)}
    {adj : ℕ → ℕ → Bool} (hadj : ∀ x y : Fin G.1, adj x.1 y.1 = true ↔ G.2.Adj x y)
    (d : ℕ) (u v : Fin G.1) :
    SimpleGraph.CanStepMove G.2 B (.dist d) u v ↔
      bfsReachBool G.1 adj (fun _ ↦ false) u.1 v.1 (min d G.1) = true := by
  have hb := bfsReachBool_iff_exists_walk (G := G) (avoid := fun _ ↦ false)
    (avoidN := fun _ ↦ false) (fun _ ↦ rfl) hadj (u := u) (min d G.1) v
  rw [hb]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, hpw, hpc⟩ := walk_length_le_card_pred w
    rw [Fintype.card_fin] at hpc
    let φ : G.2 →g G.2.induce {z : Fin G.1 | (false : Bool) = false} :=
      { toFun := fun x ↦ ⟨x, rfl⟩, map_rel' := fun h ↦ h }
    refine ⟨rfl, rfl, p.map φ, ?_⟩
    rw [SimpleGraph.Walk.length_map]
    have hwd : w.length ≤ d := by simpa using hw
    exact le_min (hpw.trans hwd) hpc.le
  · rintro ⟨_, _, w, hw⟩
    let ψ : G.2.induce {z : Fin G.1 | (false : Bool) = false} →g G.2 :=
      { toFun := Subtype.val, map_rel' := fun h ↦ h }
    refine ⟨w.map ψ, ?_⟩
    rw [SimpleGraph.Walk.length_map]
    exact_mod_cast hw.trans (min_le_left d G.1)

lemma canStepMove_pathRestricted_iff_bfs {G : SimpleGraph.FinGraph} {avoid : Fin G.1 → Bool}
    {adj : ℕ → ℕ → Bool} {avoidN : ℕ → Bool}
    (havoid : ∀ x : Fin G.1, avoidN x.1 = avoid x)
    (hadj : ∀ x y : Fin G.1, adj x.1 y.1 = true ↔ G.2.Adj x y)
    (d : ℕ) (u v : Fin G.1) :
    SimpleGraph.CanStepMove G.2 {z | avoid z = true} (.pathRestricted d) u v ↔
      bfsReachBool G.1 adj avoidN u.1 v.1 (min d G.1) = true := by
  have hb := bfsReachBool_iff_exists_walk havoid hadj (u := u) (min d G.1) v
  rw [hb]
  have hset : ({z : Fin G.1 | avoid z = true}ᶜ : Set (Fin G.1)) = {z | avoid z = false} := by
    ext z; simp
  constructor
  · rintro ⟨hu, hv, w, hw⟩
    have hu' : avoid u = false := by simpa [hset] using hu
    have hv' : avoid v = false := by simpa [hset] using hv
    let φ : G.2.induce ({z : Fin G.1 | avoid z = true}ᶜ) →g G.2.induce {z | avoid z = false} :=
      { toFun := fun z ↦ ⟨z.1, by simpa [hset] using z.2⟩, map_rel' := fun h ↦ h }
    let w₀ : (G.2.induce {z | avoid z = false}).Walk ⟨u, hu'⟩ ⟨v, hv'⟩ := w.map φ
    obtain ⟨p, hpw, hpc⟩ := walk_length_le_card_pred w₀
    have hcard : Fintype.card {z : Fin G.1 | avoid z = false} ≤ G.1 :=
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin G.1)
    refine ⟨hu', hv', p, le_min (hpw.trans ?_) (hpc.trans_le hcard).le⟩
    rw [SimpleGraph.Walk.length_map]
    simpa using hw
  · rintro ⟨hu, hv, w, hw⟩
    have hu' : u ∉ {z : Fin G.1 | avoid z = true} := by simpa [hset] using hu
    have hv' : v ∉ {z : Fin G.1 | avoid z = true} := by simpa [hset] using hv
    let ψ : G.2.induce {z | avoid z = false} →g G.2.induce ({z : Fin G.1 | avoid z = true}ᶜ) :=
      { toFun := fun z ↦ ⟨z.1, by have hz := z.2; rw [hset]; exact hz⟩, map_rel' := fun h ↦ h }
    refine ⟨hu', hv', w.map ψ, ?_⟩
    rw [SimpleGraph.Walk.length_map]
    exact_mod_cast hw.trans (min_le_left d G.1)

theorem computableInPolyTime_bfsReachVec {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fk fu : α → ℕ} {adj : α → ℕ → ℕ → Bool} {avoid : α → ℕ → Bool}
    (N : Polynomial ℕ) (hN : ∀ a, fn a ≤ N.eval (ea a).length)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool fun q ↦ adj q.1.1 q.1.2 q.2)
    (havoid : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      fun q ↦ avoid q.1 q.2) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      fun a ↦ bfsReachVec (fn a) (adj a) (avoid a) (fu a) (fk a) := by
  let encInit := encodeProdList ea unaryUnit
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ (List.range (fn a)).map fun y ↦ decide (y = fu a) && !avoid a (fu a)) :=
    hn.build_bool_list
      ((peq (psnd : ComputableInPolyTime encInit unaryUnit Prod.snd) (pfst.comp hu)).and
        ((pfst.prodMk (pfst.comp hu)).comp havoid).not)
  let encStep := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let encY := encodeProdList encStep unaryUnit
  let encX := encodeProdList encY unaryUnit
  have haX : ComputableInPolyTime encX ea (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hsX : ComputableInPolyTime encX (id : List Bool → List Bool)
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2) := pfst.comp (pfst.comp psnd)
  have hyX : ComputableInPolyTime encX unaryUnit
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hxX : ComputableInPolyTime encX unaryUnit
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hexY : ComputableInPolyTime encY encodeBool
      (fun q : ((α × ℕ) × List Bool) × ℕ ↦
        (List.range (fn q.1.1.1)).any fun x ↦ q.1.2.getD x false && adj q.1.1.1 x q.2) :=
    ((pfst.comp (pfst.comp pfst)).comp hn).exists_lt
      ((pgetD hsX hxX).and (((haX.prodMk hxX).prodMk hyX).comp hadj))
  have haY : ComputableInPolyTime encY ea (fun q : ((α × ℕ) × List Bool) × ℕ ↦ q.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hsY : ComputableInPolyTime encY (id : List Bool → List Bool)
      (fun q : ((α × ℕ) × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ bfsReachStep (fn p.1.1) (adj p.1.1) (avoid p.1.1) p.2) :=
    ((pfst.comp pfst).comp hn).build_bool_list
      (((haY.prodMk psnd).comp havoid).not.and ((pgetD hsY psnd).or hexY))
  have hbound : ∀ a j, j ≤ fk a →
      (iterUnary (fun p : (α × ℕ) × List Bool ↦
          bfsReachStep (fn p.1.1) (adj p.1.1) (avoid p.1.1) p.2)
        (fun a ↦ (List.range (fn a)).map fun y ↦ decide (y = fu a) && !avoid a (fu a))
        a j).length ≤ N.eval (ea a).length := by
    intro a j _
    cases j <;> simp only [iterUnary_zero, iterUnary_succ, bfsReachStep,
      List.length_map, List.length_range] <;> exact hN a
  exact (hk.iterate_unary hinit hstep N hbound).of_eq fun a ↦
    (iterUnary_const_eq (fun x s ↦ bfsReachStep (fn x) (adj x) (avoid x) s)
      (fun x ↦ (List.range (fn x)).map fun y ↦ decide (y = fu x) && !avoid x (fu x)) a (fk a))

theorem computableInPolyTime_bfsReachBool {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fk fu fv : α → ℕ} {adj : α → ℕ → ℕ → Bool} {avoid : α → ℕ → Bool}
    (N : Polynomial ℕ) (hN : ∀ a, fn a ≤ N.eval (ea a).length)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hv : ComputableInPolyTime ea unaryUnit fv)
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool fun q ↦ adj q.1.1 q.1.2 q.2)
    (havoid : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      fun q ↦ avoid q.1 q.2) :
    ComputableInPolyTime ea encodeBool
      fun a ↦ bfsReachBool (fn a) (adj a) (avoid a) (fu a) (fv a) (fk a) :=
  pgetD (computableInPolyTime_bfsReachVec N hN hn hk hu hadj havoid) hv

/-- One step of even/odd walk parity expansion on `Fin n` (state length `2 * n`). -/
def evenOddWalkStep (n : ℕ) (adj : ℕ → ℕ → Bool) (s : List Bool) : List Bool :=
  (List.range (2 * n)).map fun idx ↦
    s.getD idx false ||
      (List.range n).any fun x ↦ s.getD (2 * x + (1 - idx % 2)) false && adj x (idx / 2)

/-- Parity-indexed walk reachability vector of length `2 * n` from `u` in at most `k` steps. -/
def evenOddWalkVec (n : ℕ) (adj : ℕ → ℕ → Bool) (u k : ℕ) : List Bool :=
  iterUnary (fun p ↦ evenOddWalkStep n adj p.2)
    (fun _ ↦ (List.range (2 * n)).map fun idx ↦ decide (idx = 2 * u)) () k

/-- Boolean test whether there exists a walk from `u` to `v` of length `≤ k` and parity
`oddFlag` (`true` for odd length, `false` for even length). -/
def evenOddWalkBool (n : ℕ) (adj : ℕ → ℕ → Bool) (u v : ℕ) (oddFlag : Bool) (k : ℕ) : Bool :=
  (evenOddWalkVec n adj u k).getD (2 * v + if oddFlag then 1 else 0) false

private lemma evenOddWalkBool_succ {n : ℕ} {adj : ℕ → ℕ → Bool} {u v : ℕ} (hv : v < n)
    (oddFlag : Bool) (k : ℕ) :
    evenOddWalkBool n adj u v oddFlag (k + 1) =
      (evenOddWalkBool n adj u v oddFlag k ||
        (List.range n).any fun x ↦
          evenOddWalkBool n adj u x (!oddFlag) k && adj x v) := by
  have hidx : 2 * v + (if oddFlag then 1 else 0) < 2 * n := by cases oddFlag <;> simp <;> omega
  have hdiv : (2 * v + (if oddFlag then 1 else 0)) / 2 = v := by
    cases oddFlag
    · simp
    · simp; omega
  have hmod : 1 - (2 * v + (if oddFlag then 1 else 0)) % 2 = if !oddFlag then 1 else 0 := by
    cases oddFlag <;> simp
  simp only [evenOddWalkBool, evenOddWalkVec, iterUnary_succ, evenOddWalkStep,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx, Option.map_some,
    Option.getD_some, hdiv, hmod]

private lemma evenOddWalkBool_iff_exists_walk {G : SimpleGraph.FinGraph} {adj : ℕ → ℕ → Bool}
    (hadj : ∀ x y : Fin G.1, adj x.1 y.1 = true ↔ G.2.Adj x y) {u : Fin G.1} :
    ∀ (k : ℕ) (v : Fin G.1) (oddFlag : Bool),
      evenOddWalkBool G.1 adj u.1 v.1 oddFlag k = true ↔
        ∃ w : G.2.Walk u v, w.length ≤ k ∧ decide (Odd w.length) = oddFlag := by
  intro k
  induction k with
  | zero =>
    intro v oddFlag
    have hidx : 2 * v.1 + (if oddFlag then 1 else 0) < 2 * G.1 := by
      cases oddFlag
      · simp
      · simp; omega
    simp only [evenOddWalkBool, evenOddWalkVec, iterUnary_zero, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some,
      decide_eq_true_eq]
    constructor
    · intro h
      have hvu : v = u := Fin.ext (by cases oddFlag <;> (simp at h; omega))
      have ho : oddFlag = false := by
        cases oddFlag
        · rfl
        · simp at h; omega
      subst hvu ho
      exact ⟨.nil, le_rfl, by simp⟩
    · rintro ⟨w, hw, hodd⟩
      have h0 : w.length = 0 := Nat.eq_zero_of_le_zero hw
      have hvu := w.eq_of_length_eq_zero h0
      have ho : oddFlag = false := by simpa [h0] using hodd.symm
      subst hvu ho
      simp
  | succ k ih =>
    intro v oddFlag
    rw [evenOddWalkBool_succ v.2, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true]
    constructor
    · rintro (hprev | ⟨x, hx, hxk, haxv⟩)
      · obtain ⟨w, hw, hodd⟩ := (ih v oddFlag).mp hprev
        exact ⟨w, Nat.le_succ_of_le hw, hodd⟩
      · obtain ⟨w, hw, hodd⟩ := (ih ⟨x, hx⟩ (!oddFlag)).mp hxk
        have hxv : G.2.Adj ⟨x, hx⟩ v := (hadj ⟨x, hx⟩ v).mp haxv
        refine ⟨w.concat hxv, ?_, ?_⟩
        · rw [SimpleGraph.Walk.length_concat]; exact Nat.succ_le_succ hw
        · rw [SimpleGraph.Walk.length_concat]
          cases oddFlag <;> simp_all [Nat.odd_add]
    · rintro ⟨w, hw, hodd⟩
      rcases Nat.le_or_eq_of_le_succ hw with hle | heq
      · exact Or.inl ((ih v oddFlag).mpr ⟨w, hle, hodd⟩)
      · cases hwr : w.reverse with
        | nil =>
          have hlen := congrArg SimpleGraph.Walk.length hwr
          simp [heq] at hlen
        | @cons _ y _ hvy w' =>
          have hlen : w'.length = k := by
            have := congrArg SimpleGraph.Walk.length hwr
            simp only [SimpleGraph.Walk.length_reverse, heq, SimpleGraph.Walk.length_cons] at this
            omega
          have hodd' : decide (Odd w'.reverse.length) = !oddFlag := by
            have h1 : w'.reverse.length = k := by simpa using hlen
            rw [h1]
            cases oddFlag
            · simp only [decide_eq_true_eq, Bool.not_false]
              simp only [decide_eq_false_iff_not, heq] at hodd
              rw [Nat.odd_iff] at hodd ⊢
              omega
            · simp only [decide_eq_false_iff_not, Bool.not_true]
              simp only [decide_eq_true_eq, heq] at hodd
              rw [Nat.odd_iff] at hodd ⊢
              omega
          exact Or.inr ⟨y.1, y.2, (ih y (!oddFlag)).mpr ⟨w'.reverse, by simpa using hlen.le, hodd'⟩,
            (hadj y v).mpr hvy.symm⟩

theorem computableInPolyTime_evenOddWalkVec {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fk fu : α → ℕ} {adj : α → ℕ → ℕ → Bool}
    (N : Polynomial ℕ) (hN : ∀ a, fn a ≤ N.eval (ea a).length)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool fun q ↦ adj q.1.1 q.1.2 q.2) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      fun a ↦ evenOddWalkVec (fn a) (adj a) (fu a) (fk a) := by
  let encInit := encodeProdList ea unaryUnit
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ (List.range (2 * fn a)).map fun idx ↦ decide (idx = 2 * fu a)) :=
    (pmul (pconst 2) hn).build_bool_list
      (peq (psnd : ComputableInPolyTime encInit unaryUnit Prod.snd)
        (pmul (pconst 2) (pfst.comp hu)))
  let encStep := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let encIdx := encodeProdList encStep unaryUnit
  let encX := encodeProdList encIdx unaryUnit
  have haX : ComputableInPolyTime encX ea (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hsX : ComputableInPolyTime encX (id : List Bool → List Bool)
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2) := pfst.comp (pfst.comp psnd)
  have hidxX : ComputableInPolyTime encX unaryUnit
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) := pfst.comp psnd
  have hxX : ComputableInPolyTime encX unaryUnit
      (fun r : (((α × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := psnd
  have hexIdx : ComputableInPolyTime encIdx encodeBool
      (fun q : ((α × ℕ) × List Bool) × ℕ ↦
        (List.range (fn q.1.1.1)).any fun x ↦
          q.1.2.getD (2 * x + (1 - q.2 % 2)) false && adj q.1.1.1 x (q.2 / 2)) :=
    ((pfst.comp (pfst.comp pfst)).comp hn).exists_lt
      ((pgetD hsX (padd (pmul (pconst 2) hxX) (psub (pconst 1) (pmod hidxX (pconst 2))))).and
        (((haX.prodMk hxX).prodMk (pdiv hidxX (pconst 2))).comp hadj))
  have hsIdx : ComputableInPolyTime encIdx (id : List Bool → List Bool)
      (fun q : ((α × ℕ) × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ evenOddWalkStep (fn p.1.1) (adj p.1.1) p.2) :=
    (pmul (pconst 2) ((pfst.comp pfst).comp hn)).build_bool_list ((pgetD hsIdx psnd).or hexIdx)
  have hbound : ∀ a j, j ≤ fk a →
      (iterUnary (fun p : (α × ℕ) × List Bool ↦ evenOddWalkStep (fn p.1.1) (adj p.1.1) p.2)
        (fun a ↦ (List.range (2 * fn a)).map fun idx ↦ decide (idx = 2 * fu a))
        a j).length ≤ (Polynomial.C 2 * N).eval (ea a).length := by
    intro a j _
    cases j <;> simp only [iterUnary_zero, iterUnary_succ, evenOddWalkStep,
      List.length_map, List.length_range, Polynomial.eval_mul, Polynomial.eval_C] <;>
      exact Nat.mul_le_mul_left 2 (hN a)
  exact (hk.iterate_unary hinit hstep (Polynomial.C 2 * N) hbound).of_eq fun a ↦
    iterUnary_const_eq (fun x s ↦ evenOddWalkStep (fn x) (adj x) s)
      (fun x ↦ (List.range (2 * fn x)).map fun idx ↦ decide (idx = 2 * fu x)) a (fk a)

theorem computableInPolyTime_evenOddWalkBool {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn fk fu fv : α → ℕ} {adj : α → ℕ → ℕ → Bool} (oddFlag : Bool)
    (N : Polynomial ℕ) (hN : ∀ a, fn a ≤ N.eval (ea a).length)
    (hn : ComputableInPolyTime ea unaryUnit fn)
    (hk : ComputableInPolyTime ea unaryUnit fk)
    (hu : ComputableInPolyTime ea unaryUnit fu)
    (fvPoly : ComputableInPolyTime ea unaryUnit fv)
    (hadj : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool fun q ↦ adj q.1.1 q.1.2 q.2) :
    ComputableInPolyTime ea encodeBool
      fun a ↦ evenOddWalkBool (fn a) (adj a) (fu a) (fv a) oddFlag (fk a) :=
  pgetD (computableInPolyTime_evenOddWalkVec N hN hn hk hu hadj)
    (padd (pmul (pconst 2) fvPoly) (pconst (if oddFlag then 1 else 0)))

/-- Adjacency bit `(x, y)` read from the canonical row-major encoding of `G`. -/
noncomputable def finGraphAdjBit (G : SimpleGraph.FinGraph) (x y : ℕ) : Bool :=
  (SimpleGraph.encodeFinGraph G).getD (x * G.1 + y) false

private lemma finGraphAdjBit_iff (G : SimpleGraph.FinGraph) (x y : Fin G.1) :
    finGraphAdjBit G x.1 y.1 = true ↔ G.2.Adj x y := by
  classical
  rw [finGraphAdjBit, getD_encodeFinGraph_eq]
  simp

private lemma computableInPolyTime_finGraphNumVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_finGraphAdjBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
      encodeBool fun q ↦ finGraphAdjBit q.1.1 q.1.2 q.2 :=
  pgetD
    ((pfst.comp pfst).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl))
    (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp computableInPolyTime_finGraphNumVertices))
      psnd)

/-- Decision language of bipartite finite simple graphs (`{G | G.2.IsBipartite}`). -/
def isBipartiteFinGraphLanguage : Set SimpleGraph.FinGraph := {G | G.2.IsBipartite}

/-- Decision language of connected finite simple graphs (`{G | G.2.Connected}`). -/
def isConnectedFinGraphLanguage : Set SimpleGraph.FinGraph := {G | G.2.Connected}

/-- Canonical polynomial-time 2-coloring candidate on `Fin G.1`: marks vertices reachable from `0`
via an odd walk of length at most `G.1`. -/
noncomputable def bipTwoColorFinGraph (G : SimpleGraph.FinGraph) (v : Fin G.1) : Bool :=
  evenOddWalkBool G.1 (finGraphAdjBit G) 0 v.1 true G.1

/-- When `G` is connected and bipartite, `bipTwoColorFinGraph G` is a proper Boolean 2-coloring of
`G`. -/
theorem bipTwoColorFinGraph_isColoring {G : SimpleGraph.FinGraph} (hconn : G.2.Connected)
    (hbip : G.2.IsBipartite) : ∀ {u v : Fin G.1}, G.2.Adj u v →
      bipTwoColorFinGraph G u ≠ bipTwoColorFinGraph G v := by
  intro u v huv heq
  have hn : 0 < G.1 := by simpa using Fintype.card_pos_iff.mpr hconn.nonempty
  let z : Fin G.1 := ⟨0, hn⟩
  cases hbu : bipTwoColorFinGraph G u with
  | true =>
    have hbv : bipTwoColorFinGraph G v = true := heq.symm.trans hbu
    dsimp only [bipTwoColorFinGraph] at hbu hbv
    change evenOddWalkBool G.1 (finGraphAdjBit G) z.1 u.1 true G.1 = true at hbu
    change evenOddWalkBool G.1 (finGraphAdjBit G) z.1 v.1 true G.1 = true at hbv
    rw [evenOddWalkBool_iff_exists_walk (finGraphAdjBit_iff G)] at hbu hbv
    obtain ⟨w₁, _, hw₁⟩ := hbu
    obtain ⟨w₂, _, hw₂⟩ := hbv
    have hclosed : ∃ w : G.2.Walk z z, Odd w.length := by
      refine ⟨(w₁.concat huv).append w₂.reverse, ?_⟩
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
        SimpleGraph.Walk.length_reverse]
      have ho1 : Odd w₁.length := by simpa using hw₁
      have ho2 : Odd w₂.length := by simpa using hw₂
      exact ho1.add_one.add_odd ho2
    obtain ⟨w, hw⟩ := hclosed
    exact (Nat.not_even_iff_odd.mpr hw) (SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip z w)
  | false =>
    have hbv : bipTwoColorFinGraph G v = false := heq.symm.trans hbu
    obtain ⟨p, -, hpc⟩ := walk_length_le_card_pred (hconn z u).some
    rw [Fintype.card_fin] at hpc
    have hpeven : ¬ Odd p.length := by
      intro hpodd
      have hbt : bipTwoColorFinGraph G u = true :=
        (evenOddWalkBool_iff_exists_walk (finGraphAdjBit_iff G) G.1 u true).mpr
          ⟨p, hpc.le, by simpa using hpodd⟩
      rw [hbu] at hbt
      cases hbt
    have hqodd : Odd (p.concat huv).length := by
      rw [SimpleGraph.Walk.length_concat]
      exact (Nat.not_odd_iff_even.mp hpeven).add_one
    have hbt : bipTwoColorFinGraph G v = true :=
      (evenOddWalkBool_iff_exists_walk (finGraphAdjBit_iff G) G.1 v true).mpr
        ⟨p.concat huv, by simpa using hpc, by simpa using hqodd⟩
    rw [hbv] at hbt
    cases hbt

theorem isBipartiteFinGraphLanguage_inP :
    InP SimpleGraph.encodeFinGraph isBipartiteFinGraphLanguage := by
  let dec (G : SimpleGraph.FinGraph) : Bool :=
    !((List.range G.1).any fun u ↦ evenOddWalkBool G.1 (finGraphAdjBit G) u u true G.1)
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encY := encodeProdList (encodeProdList encU unaryUnit) unaryUnit
  have hG : ComputableInPolyTime encY SimpleGraph.encodeFinGraph
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hx : ComputableInPolyTime encY unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hy : ComputableInPolyTime encY unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hadj : ComputableInPolyTime encY encodeBool
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ finGraphAdjBit q.1.1.1 q.1.2 q.2) :=
    ((hG.prodMk hx).prodMk hy).comp computableInPolyTime_finGraphAdjBit
  have hwalk := computableInPolyTime_evenOddWalkBool
    (ea := encU) (adj := fun q x y ↦ finGraphAdjBit q.1 x y) true Polynomial.X
    (fun ⟨G, k⟩ ↦ by
      simp only [Polynomial.eval_X]
      have h1 : G.1 ≤ G.1 * G.1 := Nat.le_mul_self G.1
      have h2 : G.1 * G.1 ≤ (encU (G, k)).length := by
        simp only [encU, length_encodeProdList, SimpleGraph.length_encodeFinGraph]
        omega
      exact h1.trans h2)
    (pfst.comp computableInPolyTime_finGraphNumVertices)
    (pfst.comp computableInPolyTime_finGraphNumVertices)
    psnd psnd hadj
  have hdec : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec :=
    (computableInPolyTime_finGraphNumVertices.exists_lt hwalk).not
  refine inP_iff.mpr ⟨dec, fun G ↦ ?_, hdec⟩
  simp only [isBipartiteFinGraphLanguage, Set.mem_ofPred_eq, dec, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range, not_exists, not_and]
  constructor
  · intro hbip u hu hodd
    obtain ⟨w, _, hwo⟩ :=
      (evenOddWalkBool_iff_exists_walk (finGraphAdjBit_iff G) (u := ⟨u, hu⟩) G.1
        ⟨u, hu⟩ true).mp hodd
    exact (Nat.not_even_iff_odd.mpr (by simpa using hwo))
      (SimpleGraph.isBipartite_iff_forall_walk_even.mp hbip ⟨u, hu⟩ w)
  · intro hno
    rw [SimpleGraph.isBipartite_iff_not_exists_odd_isCycle]
    rintro ⟨u, c, hc, hcodd⟩
    have hclen : c.length ≤ G.1 := by
      have hnd := hc.support_nodup.length_le_card
      rw [Fintype.card_fin, List.length_tail, SimpleGraph.Walk.length_support] at hnd
      omega
    exact hno u.1 u.2 ((evenOddWalkBool_iff_exists_walk (finGraphAdjBit_iff G) (u := u) G.1
      u true).mpr ⟨c, hclen, by simpa using hcodd⟩)

theorem isConnectedFinGraphLanguage_inP :
    InP SimpleGraph.encodeFinGraph isConnectedFinGraphLanguage := by
  let dec (G : SimpleGraph.FinGraph) : Bool :=
    decide (0 < G.1) &&
      (List.range G.1).all fun v ↦ bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) 0 v G.1
  let encU := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encX := encodeProdList encU unaryUnit
  let encY := encodeProdList encX unaryUnit
  have hG : ComputableInPolyTime encY SimpleGraph.encodeFinGraph
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hx : ComputableInPolyTime encY unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hy : ComputableInPolyTime encY unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hadj : ComputableInPolyTime encY encodeBool
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ finGraphAdjBit q.1.1.1 q.1.2 q.2) :=
    ((hG.prodMk hx).prodMk hy).comp computableInPolyTime_finGraphAdjBit
  have havoid : ComputableInPolyTime encX encodeBool
      (fun _ : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ false) :=
    pconst false
  have hbfs := computableInPolyTime_bfsReachBool
    (ea := encU) (adj := fun q x y ↦ finGraphAdjBit q.1 x y) (avoid := fun _ _ ↦ false)
    Polynomial.X
    (fun ⟨G, k⟩ ↦ by
      simp only [Polynomial.eval_X]
      have h1 : G.1 ≤ G.1 * G.1 := Nat.le_mul_self G.1
      have h2 : G.1 * G.1 ≤ (encU (G, k)).length := by
        simp only [encU, length_encodeProdList, SimpleGraph.length_encodeFinGraph]
        omega
      exact h1.trans h2)
    (pfst.comp computableInPolyTime_finGraphNumVertices)
    (pfst.comp computableInPolyTime_finGraphNumVertices)
    (pconst 0) psnd hadj havoid
  have hdec : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool dec :=
    (plt (pconst 0) computableInPolyTime_finGraphNumVertices).and
      (computableInPolyTime_finGraphNumVertices.forall_lt hbfs)
  refine inP_iff.mpr ⟨dec, fun G ↦ ?_, hdec⟩
  simp only [isConnectedFinGraphLanguage, Set.mem_ofPred_eq, dec, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · intro hconn
    have hpos : 0 < G.1 := by simpa using Fintype.card_pos_iff.mpr hconn.nonempty
    refine ⟨hpos, fun v hv ↦ ?_⟩
    obtain ⟨p, _, hpc⟩ := walk_length_le_card_pred (hconn ⟨0, hpos⟩ ⟨v, hv⟩).some
    rw [Fintype.card_fin] at hpc
    simpa only [min_self] using
      (canStepMove_dist_iff_bfs (G := G) (B := ∅) (finGraphAdjBit_iff G) G.1
        ⟨0, hpos⟩ ⟨v, hv⟩).mp ⟨p, by exact_mod_cast hpc.le⟩
  · rintro ⟨hpos, hall⟩
    have : Nonempty (Fin G.1) := ⟨⟨0, hpos⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have ha := (canStepMove_dist_iff_bfs (G := G) (B := ∅) (finGraphAdjBit_iff G) G.1
      ⟨0, hpos⟩ a).mpr (by simpa using hall a.1 a.2)
    have hb := (canStepMove_dist_iff_bfs (G := G) (B := ∅) (finGraphAdjBit_iff G) G.1
      ⟨0, hpos⟩ b).mpr (by simpa using hall b.1 b.2)
    rcases ha with ⟨wa, _⟩
    rcases hb with ⟨wb, _⟩
    exact ⟨wa.reverse.append wb⟩

/-- Exact graph diameter of a finite simple graph computed by polynomial-time BFS distance probes.
Matches `G.2.diam` whenever `G.2.Connected`. -/
noncomputable def graphDiamBool (G : SimpleGraph.FinGraph) : ℕ :=
  ((List.range G.1).filter fun k ↦
    (List.range G.1).any fun u ↦
      (List.range G.1).any fun v ↦
        !bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) u v k).length

theorem graphDiamBool_eq_diam {G : SimpleGraph.FinGraph} (hconn : G.2.Connected) :
    graphDiamBool G = G.2.diam := by
  have : Nonempty (Fin G.1) := hconn.nonempty
  have hfin : G.2.ediam ≠ ⊤ := G.2.connected_iff_ediam_ne_top.mp hconn
  have hdiam_lt : G.2.diam < G.1 := by
    obtain ⟨u, v, huv⟩ := G.2.exists_dist_eq_diam
    obtain ⟨p, _, hpc⟩ := walk_length_le_card_pred (hconn u v).some
    have hle : G.2.dist u v ≤ p.length := SimpleGraph.dist_le p
    rw [Fintype.card_fin] at hpc
    omega
  have hflt : (List.range G.1).filter (fun k ↦
      (List.range G.1).any fun u ↦
        (List.range G.1).any fun v ↦
          !bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) u v k) =
      List.range G.2.diam := by
    have hpred : ∀ k ∈ List.range G.1,
      ((List.range G.1).any fun u ↦
        (List.range G.1).any fun v ↦
          !bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) u v k) =
        decide (k < G.2.diam) := by
      intro k hk
      have hkn : k < G.1 := List.mem_range.mp hk
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨u, hu, v, hv, hbf⟩
        have hnot : ¬ SimpleGraph.CanStepMove G.2 (∅ : Set (Fin G.1)) (.dist k)
            ⟨u, hu⟩ ⟨v, hv⟩ := by
          intro hstep
          have hbt := (canStepMove_dist_iff_bfs (G := G) (B := ∅) (finGraphAdjBit_iff G) k
            ⟨u, hu⟩ ⟨v, hv⟩).mp hstep
          rw [min_eq_left hkn.le] at hbt
          rw [hbt] at hbf; cases hbf
        have hlt_dist : k < G.2.dist ⟨u, hu⟩ ⟨v, hv⟩ := by
          by_contra hle; push Not at hle
          obtain ⟨w, hw⟩ := (hconn ⟨u, hu⟩ ⟨v, hv⟩).exists_walk_length_eq_dist
          exact hnot ⟨w, by exact_mod_cast hw.symm ▸ hle⟩
        exact hlt_dist.trans_le (G.2.dist_le_diam hfin)
      · intro hlt
        obtain ⟨u, v, huv⟩ := G.2.exists_dist_eq_diam
        refine ⟨u.1, u.2, v.1, v.2, ?_⟩
        by_contra hbf
        have hbt :
            bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) u.1 v.1 (min k G.1) = true := by
          rw [min_eq_left hkn.le]
          cases h : bfsReachBool G.1 (finGraphAdjBit G) (fun _ ↦ false) u.1 v.1 k <;> simp_all
        obtain ⟨w, hw⟩ := (canStepMove_dist_iff_bfs (G := G) (B := ∅) (finGraphAdjBit_iff G) k
          u v).mpr hbt
        have hwd : G.2.dist u v ≤ w.length := SimpleGraph.dist_le w
        have hwk : w.length ≤ k := by simpa using hw
        omega
    rw [List.filter_congr hpred]
    have hsplit : List.range G.1 = List.range G.2.diam ++
        (List.range (G.1 - G.2.diam)).map (G.2.diam + ·) := by
      have : G.1 = G.2.diam + (G.1 - G.2.diam) := by omega
      conv_lhs => rw [this]
      clear hpred hdiam_lt
      induction (G.1 - G.2.diam) with
      | zero => simp
      | succ m ih =>
        rw [show G.2.diam + (m + 1) = G.2.diam + m + 1 by omega, List.range_succ, ih,
          List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [hsplit, List.filter_append]
    have h1 : (List.range G.2.diam).filter (fun k ↦ decide (k < G.2.diam)) = List.range G.2.diam :=
      List.filter_eq_self.mpr fun k hk ↦ decide_eq_true (List.mem_range.mp hk)
    have h2 : ((List.range (G.1 - G.2.diam)).map (G.2.diam + ·)).filter
        (fun k ↦ decide (k < G.2.diam)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro k hk
      rcases List.mem_map.mp hk with ⟨m, _, rfl⟩
      simp
    rw [h1, h2, List.append_nil]
  rw [graphDiamBool, hflt, List.length_range]

theorem computableInPolyTime_graphDiamBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit graphDiamBool := by
  let encK := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encU := encodeProdList encK unaryUnit
  let encV := encodeProdList encU unaryUnit
  let encVX := encodeProdList encV unaryUnit
  let encVXY := encodeProdList encVX unaryUnit
  have hfn : ComputableInPolyTime encV unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp computableInPolyTime_finGraphNumVertices
  have hfk : ComputableInPolyTime encV unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hfu : ComputableInPolyTime encV unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hfv : ComputableInPolyTime encV unaryUnit
      (fun q : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hG : ComputableInPolyTime encVXY SimpleGraph.encodeFinGraph
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pfst
  have hx : ComputableInPolyTime encVXY unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hy : ComputableInPolyTime encVXY unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦ r.2) :=
    psnd
  have hadj : ComputableInPolyTime encVXY encodeBool
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ) × ℕ ↦
        finGraphAdjBit r.1.1.1.1.1 r.1.2 r.2) :=
    ((hG.prodMk hx).prodMk hy).comp computableInPolyTime_finGraphAdjBit
  have havoid : ComputableInPolyTime encVX encodeBool
      (fun _ : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ false) :=
    pconst false
  have hbfsV := computableInPolyTime_bfsReachBool (ea := encV)
    (adj := fun q x y ↦ finGraphAdjBit q.1.1.1 x y) (avoid := fun _ _ ↦ false) Polynomial.X
    (fun q ↦ by
      simp only [Polynomial.eval_X]
      have h1 : q.1.1.1.1 ≤ q.1.1.1.1 * q.1.1.1.1 := Nat.le_mul_self _
      have h2 : q.1.1.1.1 * q.1.1.1.1 ≤ (encV q).length := by
        simp only [encV, encU, encK, length_encodeProdList, SimpleGraph.length_encodeFinGraph]
        omega
      exact h1.trans h2)
    hfn hfk hfu hfv hadj havoid
  have hV := ((pfst.comp pfst).comp computableInPolyTime_finGraphNumVertices).exists_lt hbfsV.not
  have hU := (pfst.comp computableInPolyTime_finGraphNumVertices).exists_lt hV
  exact (computableInPolyTime_finGraphNumVertices.count_lt hU).of_eq fun G ↦ by
    simp [graphDiamBool, Function.comp_apply]

end ReachabilityAndBipartite

end Computability


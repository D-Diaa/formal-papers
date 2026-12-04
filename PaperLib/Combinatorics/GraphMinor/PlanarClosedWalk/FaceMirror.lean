module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BufferEmbed

/-!
# Infinite-Face Mirror Double

Given a locally finite 3-connected graph `G` with locally planar rotation scheme `R`, this module
constructs the universal face-mirror graph `mirrorGraph G R` obtained by gluing copies of
`bufGraph G R` indexed by reduced words `RedWord (InfFace G R)` along their infinite-face rims.

## Main declarations

* `SimpleGraph.RedWord`, `SimpleGraph.EvenWord`, `SimpleGraph.stepLeft`, `SimpleGraph.stepRight`:
  reduced words over an alphabet with left/right Coxeter involutions and parity tracking.
* `SimpleGraph.MirrorV`, `SimpleGraph.mirrorGraph`, `SimpleGraph.sheetMk`: the face-mirror graph
  and canonical sheet embeddings.
* `SimpleGraph.mirrorRetract`, `SimpleGraph.mirrorRetract_walkStep`: walk-step-preserving
  retraction back to `G`.
* `SimpleGraph.mirrorGraphLocallyFinite`, `SimpleGraph.mirrorGraph_isVertexConnected_three`,
  `SimpleGraph.mirrorGraph_isQuasiTransitive`: structural properties of `mirrorGraph G R`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Reduced Words and Coxeter Involutions -/

section ReducedWords

variable {α β : Type u}

/-- Reduced words over `α`: lists with no adjacent equal letters. -/
def RedWord (α : Type u) : Type u :=
  {w : List α // w.IsChain (· ≠ ·)}

/-- Even-length reduced words over `α`. -/
def EvenWord (α : Type u) : Type u :=
  {w : RedWord α // Even w.1.length}

/-- The empty reduced word. -/
def RedWord.nil : RedWord α := ⟨[], List.isChain_nil⟩

@[simp] lemma RedWord.nil_val : (RedWord.nil : RedWord α).1 = [] := rfl

/-- Left multiplication by the involutive generator `a` on raw lists. -/
noncomputable def stepLeftList (a : α) : List α → List α
  | [] => [a]
  | b :: t => @ite _ (a = b) (Classical.propDecidable _) t (a :: b :: t)

lemma stepLeftList_isChain (a : α) {w : List α} (hw : w.IsChain (· ≠ ·)) :
    (stepLeftList a w).IsChain (· ≠ ·) := by
  cases w with
  | nil => exact List.isChain_singleton a
  | cons b t =>
    simp only [stepLeftList]
    by_cases h : a = b
    · rw [ite_eq_left h]; exact hw.tail
    · rw [ite_eq_right h]; exact List.IsChain.cons_cons h hw

/-- Left Coxeter involution on `RedWord α`. -/
noncomputable def stepLeft (a : α) (w : RedWord α) : RedWord α :=
  ⟨stepLeftList a w.1, stepLeftList_isChain a w.2⟩

lemma stepLeftList_involutive (a : α) {w : List α} (hw : w.IsChain (· ≠ ·)) :
    stepLeftList a (stepLeftList a w) = w := by
  cases w with
  | nil => simp only [stepLeftList, ↓reduceIte]
  | cons b t =>
    simp only [stepLeftList]
    by_cases h : a = b
    · rw [ite_eq_left h]
      cases t with
      | nil => simp only [h]
      | cons c u =>
        have hbc : b ≠ c := (List.isChain_cons_cons.mp hw).1
        have hac : a ≠ c := h ▸ hbc
        simp only [ite_eq_right hac, h]
    · rw [ite_eq_right h]; simp only [↓reduceIte]

@[simp] lemma stepLeft_involutive (a : α) (w : RedWord α) :
    stepLeft a (stepLeft a w) = w :=
  Subtype.ext (stepLeftList_involutive a w.2)

lemma stepLeftList_length_parity (a : α) (w : List α) :
    Even (stepLeftList a w).length ↔ ¬ Even w.length := by
  cases w with
  | nil => simp [stepLeftList]
  | cons b t =>
    simp only [stepLeftList]
    by_cases h : a = b
    · rw [ite_eq_left h]; simp [Nat.even_add_one]
    · rw [ite_eq_right h]; simp [Nat.even_add_one]

lemma even_stepLeft_iff (a : α) (w : RedWord α) :
    Even (stepLeft a w).1.length ↔ ¬ Even w.1.length :=
  stepLeftList_length_parity a w.1

lemma stepLeft_ne_self (a : α) (w : RedWord α) : stepLeft a w ≠ w := by
  intro h
  have hp := even_stepLeft_iff a w
  rw [h] at hp
  exact (not_iff_self (a := Even w.1.length)) hp.symm

/-- Canonical even-length word in the pair `{w, stepLeft a w}`. -/
noncomputable def evenWord (w : RedWord α) (a : α) : EvenWord α :=
  @dite _ (Even w.1.length) (Classical.propDecidable _)
    (fun h ↦ ⟨w, h⟩)
    (fun h ↦ ⟨stepLeft a w, (even_stepLeft_iff a w).mpr h⟩)

lemma evenWord_of_even {w : RedWord α} (h : Even w.1.length) (a : α) :
    (evenWord w a).1 = w := by
  simp only [evenWord, eq_true h, ↓reduceDIte]

lemma evenWord_of_not_even {w : RedWord α} (h : ¬ Even w.1.length) (a : α) :
    (evenWord w a).1 = stepLeft a w := by
  simp only [evenWord, eq_false h, ↓reduceDIte]

@[simp] lemma evenWord_stepLeft (w : RedWord α) (a : α) :
    evenWord (stepLeft a w) a = evenWord w a := by
  apply Subtype.ext
  by_cases h : Even w.1.length
  · have h' : ¬ Even (stepLeft a w).1.length := (even_stepLeft_iff a w).not.mpr (not_not.mpr h)
    rw [evenWord_of_not_even h', evenWord_of_even h, stepLeft_involutive]
  · have h' : Even (stepLeft a w).1.length := (even_stepLeft_iff a w).mpr h
    rw [evenWord_of_even h', evenWord_of_not_even h]

lemma eq_evenWord_or_stepLeft (w : RedWord α) (a : α) :
    w = (evenWord w a).1 ∨ w = stepLeft a (evenWord w a).1 := by
  by_cases h : Even w.1.length
  · exact Or.inl (evenWord_of_even h a).symm
  · rw [evenWord_of_not_even h a, stepLeft_involutive]; exact Or.inr rfl

lemma evenWord_eq_of_eq_or_stepLeft {w : RedWord α} {w_e : EvenWord α} {a : α}
    (h : w = w_e.1 ∨ w = stepLeft a w_e.1) : evenWord w a = w_e := by
  rcases h with rfl | rfl
  · exact Subtype.ext (evenWord_of_even w_e.2 a)
  · rw [evenWord_stepLeft]; exact Subtype.ext (evenWord_of_even w_e.2 a)

/-- Right multiplication by the involutive generator `a` on raw lists. -/
noncomputable def stepRightList : List α → α → List α
  | [], a => [a]
  | [b], a => @ite _ (b = a) (Classical.propDecidable _) [] [b, a]
  | b :: c :: t, a => b :: stepRightList (c :: t) a

private lemma stepRightList_head_eq :
    ∀ (c : α) (t : List α) (a : α),
      stepRightList (c :: t) a = [] ∨ ∃ u, stepRightList (c :: t) a = c :: u
  | c, [], a => by
    simp only [stepRightList]
    by_cases h : c = a
    · rw [ite_eq_left h]; exact Or.inl rfl
    · rw [ite_eq_right h]; exact Or.inr ⟨[a], rfl⟩
  | c, d :: t, a => Or.inr ⟨stepRightList (d :: t) a, rfl⟩

lemma stepRightList_isChain : ∀ {w : List α} (_ : w.IsChain (· ≠ ·)) (a : α),
    (stepRightList w a).IsChain (· ≠ ·)
  | [], _, a => List.isChain_singleton a
  | [b], _, a => by
    simp only [stepRightList]
    by_cases h : b = a
    · rw [ite_eq_left h]; exact List.isChain_nil
    · rw [ite_eq_right h]; exact List.IsChain.cons_cons h (List.isChain_singleton a)
  | b :: c :: t, hw, a => by
    have hbc : b ≠ c := (List.isChain_cons_cons.mp hw).1
    have hw' : (c :: t).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hw).2
    have hih := stepRightList_isChain hw' a
    simp only [stepRightList]
    rcases stepRightList_head_eq c t a with he | ⟨u, hu⟩
    · rw [he]; exact List.isChain_singleton b
    · rw [hu] at hih ⊢; exact List.IsChain.cons_cons hbc hih

/-- Right Coxeter involution on `RedWord α`. -/
noncomputable def stepRight (w : RedWord α) (a : α) : RedWord α :=
  ⟨stepRightList w.1 a, stepRightList_isChain w.2 a⟩

lemma stepRightList_involutive : ∀ {w : List α} (_ : w.IsChain (· ≠ ·)) (a : α),
    stepRightList (stepRightList w a) a = w
  | [], _, a => by simp [stepRightList]
  | [b], _, a => by
    simp only [stepRightList]
    by_cases h : b = a
    · rw [ite_eq_left h]; simp [stepRightList, h]
    · rw [ite_eq_right h]; simp [stepRightList]
  | b :: c :: t, hw, a => by
    have hbc : b ≠ c := (List.isChain_cons_cons.mp hw).1
    have hw' : (c :: t).IsChain (· ≠ ·) := (List.isChain_cons_cons.mp hw).2
    have hih := stepRightList_involutive hw' a
    simp only [stepRightList]
    rcases stepRightList_head_eq c t a with he | ⟨u, hu⟩
    · rw [he]; simp only [stepRightList]
      cases t with
      | nil =>
        simp only [stepRightList] at he
        by_cases hca : c = a
        · rw [ite_eq_right (hca ▸ hbc), hca]
        · rw [ite_eq_right hca] at he; cases he
      | cons d u' => simp only [stepRightList] at he; cases he
    · rw [hu] at hih ⊢
      simp only [stepRightList]
      rw [hih]

@[simp] lemma stepRight_involutive (w : RedWord α) (a : α) :
    stepRight (stepRight w a) a = w :=
  Subtype.ext (stepRightList_involutive w.2 a)

lemma stepRightList_length_parity : ∀ (w : List α) (a : α),
    Even (stepRightList w a).length ↔ ¬ Even w.length
  | [], a => by simp [stepRightList]
  | [b], a => by
    simp only [stepRightList]
    by_cases h : b = a
    · rw [ite_eq_left h]; simp
    · rw [ite_eq_right h]; simp
  | b :: c :: t, a => by
    have hih := stepRightList_length_parity (c :: t) a
    simp only [stepRightList, List.length_cons, Nat.even_add_one] at hih ⊢
    tauto

lemma even_stepRight_iff (w : RedWord α) (a : α) :
    Even (stepRight w a).1.length ↔ ¬ Even w.1.length :=
  stepRightList_length_parity w.1 a

lemma stepLeftList_stepRightList_comm (a b : α) :
    ∀ {w : List α} (_ : w.IsChain (· ≠ ·)),
      stepLeftList a (stepRightList w b) = stepRightList (stepLeftList a w) b
  | [], _ => rfl
  | [c], _ => by
    simp only [stepRightList, stepLeftList]
    by_cases hcb : c = b
    · rw [ite_eq_left hcb]
      by_cases hac : a = c
      · rw [ite_eq_left hac]; simp [stepRightList, hac, hcb]
      · rw [ite_eq_right hac]; simp [stepRightList, hcb]
    · rw [ite_eq_right hcb]
      by_cases hac : a = c
      · rw [ite_eq_left hac]; simp [stepRightList, hac]
      · rw [ite_eq_right hac]; simp [stepRightList, hac, hcb]
  | c :: d :: t, hw => by
    simp only [stepRightList, stepLeftList]
    by_cases hac : a = c
    · rw [ite_eq_left hac, ite_eq_left hac]
    · rw [ite_eq_right hac, ite_eq_right hac]; rfl

lemma stepLeft_stepRight_comm (a b : α) (w : RedWord α) :
    stepLeft a (stepRight w b) = stepRight (stepLeft a w) b :=
  Subtype.ext (stepLeftList_stepRightList_comm a b w.2)

lemma stepRightList_getLast_length :
    ∀ (w : List α) (hne : w ≠ []),
      (stepRightList w (w.getLast hne)).length + 1 = w.length
  | [], hne => (hne rfl).elim
  | [b], _ => by simp [stepRightList]
  | b :: c :: t, _ => by
    have hne' : c :: t ≠ [] := List.cons_ne_nil c t
    have hih := stepRightList_getLast_length (c :: t) hne'
    simp only [stepRightList, List.getLast_cons hne', List.length_cons] at hih ⊢
    omega

/-- Map a reduced word along a bijection `e : α ≃ β`. -/
def RedWord.map (e : α ≃ β) (w : RedWord α) : RedWord β :=
  ⟨w.1.map e, (List.isChain_map e).mpr (w.2.imp fun _ _ h h' ↦ h (e.injective h'))⟩

lemma RedWord.map_stepLeft (e : α ≃ β) (a : α) (w : RedWord α) :
    (stepLeft a w).map e = stepLeft (e a) (w.map e) := by
  apply Subtype.ext
  rcases w with ⟨w, hw⟩
  cases w with
  | nil => rfl
  | cons b t =>
    simp only [RedWord.map, stepLeft, stepLeftList, List.map_cons]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left (congrArg e h)]
    · rw [ite_eq_right h, ite_eq_right (fun he ↦ h (e.injective he))]; rfl

lemma RedWord.map_length (e : α ≃ β) (w : RedWord α) :
    (w.map e).1.length = w.1.length :=
  List.length_map e

/-- Action of right-multiplication by `b` on canonical even words along face `a`. -/
noncomputable def evenStepRight (w_e : EvenWord α) (a b : α) : EvenWord α :=
  ⟨stepRight (stepLeft a w_e.1) b,
    (even_stepRight_iff _ b).mpr ((even_stepLeft_iff a w_e.1).not.mpr (not_not.mpr w_e.2))⟩

@[simp] lemma evenStepRight_involutive (w_e : EvenWord α) (a b : α) :
    evenStepRight (evenStepRight w_e a b) a b = w_e := by
  apply Subtype.ext
  change stepRight (stepLeft a (stepRight (stepLeft a w_e.1) b)) b = w_e.1
  rw [stepLeft_stepRight_comm, stepLeft_involutive, stepRight_involutive]

lemma evenStepRight_eq_evenWord (w : RedWord α) (a b : α) :
    evenStepRight (evenWord w a) a b = evenWord (stepRight w b) a := by
  apply Subtype.ext
  by_cases h : Even w.1.length
  · have h' : ¬ Even (stepRight w b).1.length :=
      (even_stepRight_iff w b).not.mpr (not_not.mpr h)
    rw [evenWord_of_not_even h' a]
    change stepRight (stepLeft a (evenWord w a).1) b = stepLeft a (stepRight w b)
    rw [evenWord_of_even h a, stepLeft_stepRight_comm]
  · have h' : Even (stepRight w b).1.length := (even_stepRight_iff w b).mpr h
    rw [evenWord_of_even h' a]
    change stepRight (stepLeft a (evenWord w a).1) b = stepRight w b
    rw [evenWord_of_not_even h a, stepLeft_involutive]

end ReducedWords

/-! ### 2. The Face-Mirror Graph, Retraction, and 3-Connectivity -/

section MirrorGraph

variable {V : Type u} (G : SimpleGraph V) (R : G.RotationScheme)

/-- Vertex type of the face-mirror graph: interior vertices `(w, v)` for every reduced word `w`,
plus rim vertices `(w_e, d)` indexed by canonical even words `w_e` and infinite-face darts `d`. -/
abbrev MirrorV : Type u :=
  (RedWord (InfFace G R) × V) ⊕ (EvenWord (InfFace G R) × InfDart R)

/-- Canonical inclusion of sheet `w` (`BufV G R`) into `MirrorV G R`. -/
noncomputable def sheetMk (w : RedWord (InfFace G R)) : BufV G R → MirrorV G R
  | .inl v => .inl (w, v)
  | .inr d => .inr (evenWord w ⟦d⟧, d)

@[simp] lemma sheetMk_inl (w : RedWord (InfFace G R)) (v : V) :
    sheetMk G R w (.inl v) = .inl (w, v) := rfl

@[simp] lemma sheetMk_inr (w : RedWord (InfFace G R)) (d : InfDart R) :
    sheetMk G R w (.inr d) = .inr (evenWord w ⟦d⟧, d) := rfl

lemma sheetMk_injective (w : RedWord (InfFace G R)) : Function.Injective (sheetMk G R w) := by
  rintro (u | d₁) (v | d₂) h
  · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj h))
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  · exact congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj h))

lemma infFace_mk_infFacePerm {G : SimpleGraph V} {R : G.RotationScheme} (d : InfDart R) :
    (⟦infFacePerm R d⟧ : InfFace G R) = ⟦d⟧ :=
  Quotient.sound (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)

lemma infFace_mk_infFacePerm_inv {G : SimpleGraph V} {R : G.RotationScheme} (d : InfDart R) :
    (⟦(infFacePerm R)⁻¹ d⟧ : InfFace G R) = ⟦d⟧ :=
  Quotient.sound ⟨1, by simp⟩

lemma sheetMk_inr_stepLeft (w : RedWord (InfFace G R)) (d : InfDart R) :
    sheetMk G R (stepLeft ⟦d⟧ w) (.inr d) = sheetMk G R w (.inr d) := by
  simp only [sheetMk, evenWord_stepLeft]

/-- Adjacency relation on `MirrorV G R`. -/
def mirrorAdj : MirrorV G R → MirrorV G R → Prop
  | .inl (w₁, u), .inl (w₂, v) => w₁ = w₂ ∧ G.Adj u v
  | .inl (w, u), .inr (w_e, d) =>
      (w = w_e.1 ∨ w = stepLeft ⟦d⟧ w_e.1) ∧ (d.1.fst = u ∨ d.1.snd = u)
  | .inr (w_e, d), .inl (w, u) =>
      (w = w_e.1 ∨ w = stepLeft ⟦d⟧ w_e.1) ∧ (d.1.fst = u ∨ d.1.snd = u)
  | .inr (w₁, d₁), .inr (w₂, d₂) =>
      w₁ = w₂ ∧ (infFacePerm R d₁ = d₂ ∨ infFacePerm R d₂ = d₁)

/-- The universal infinite-face mirror graph `mirrorGraph G R`. -/
def mirrorGraph : SimpleGraph (MirrorV G R) where
  Adj := mirrorAdj G R
  symm := ⟨by
    rintro (⟨w₁, u⟩ | ⟨w₁, d₁⟩) (⟨w₂, v⟩ | ⟨w₂, d₂⟩) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (⟨w, u⟩ | ⟨w_e, d⟩) h
    · exact h.2.ne rfl
    · rcases h.2 with h1 | h1
      · exact (infFacePerm_ne_self R d) h1
      · exact (infFacePerm_ne_self R d) h1⟩

@[simp] lemma mirrorGraph_adj_inl_inl (w₁ w₂ : RedWord (InfFace G R)) (u v : V) :
    (mirrorGraph G R).Adj (.inl (w₁, u)) (.inl (w₂, v)) ↔ w₁ = w₂ ∧ G.Adj u v := Iff.rfl

@[simp] lemma mirrorGraph_adj_inl_inr (w : RedWord (InfFace G R)) (u : V)
    (w_e : EvenWord (InfFace G R)) (d : InfDart R) :
    (mirrorGraph G R).Adj (.inl (w, u)) (.inr (w_e, d)) ↔
      (w = w_e.1 ∨ w = stepLeft ⟦d⟧ w_e.1) ∧ (d.1.fst = u ∨ d.1.snd = u) := Iff.rfl

@[simp] lemma mirrorGraph_adj_inr_inl (w_e : EvenWord (InfFace G R)) (d : InfDart R)
    (w : RedWord (InfFace G R)) (u : V) :
    (mirrorGraph G R).Adj (.inr (w_e, d)) (.inl (w, u)) ↔
      (w = w_e.1 ∨ w = stepLeft ⟦d⟧ w_e.1) ∧ (d.1.fst = u ∨ d.1.snd = u) := Iff.rfl

@[simp] lemma mirrorGraph_adj_inr_inr (w₁ w₂ : EvenWord (InfFace G R)) (d₁ d₂ : InfDart R) :
    (mirrorGraph G R).Adj (.inr (w₁, d₁)) (.inr (w₂, d₂)) ↔
      w₁ = w₂ ∧ (infFacePerm R d₁ = d₂ ∨ infFacePerm R d₂ = d₁) := Iff.rfl

lemma mirrorGraph_adj_sheetMk (w : RedWord (InfFace G R)) (a b : BufV G R) :
    (mirrorGraph G R).Adj (sheetMk G R w a) (sheetMk G R w b) ↔ (bufGraph G R).Adj a b := by
  rcases a with u | d₁ <;> rcases b with v | d₂
  · simp only [sheetMk_inl, mirrorGraph_adj_inl_inl, bufGraph_adj_inl_inl, true_and]
  · simp only [sheetMk_inl, sheetMk_inr, mirrorGraph_adj_inl_inr, bufGraph_adj_inl_inr,
      eq_evenWord_or_stepLeft, true_and]
  · simp only [sheetMk_inl, sheetMk_inr, mirrorGraph_adj_inr_inl, bufGraph_adj_inr_inl,
      eq_evenWord_or_stepLeft, true_and]
  · simp only [sheetMk_inr, mirrorGraph_adj_inr_inr, bufGraph_adj_inr_inr]
    constructor
    · exact fun h ↦ h.2
    · rintro (h | h)
      · refine ⟨?_, Or.inl h⟩
        rw [← h, infFace_mk_infFacePerm]
      · refine ⟨?_, Or.inr h⟩
        rw [← h, infFace_mk_infFacePerm]

/-- Retraction `MirrorV G R → V` forgetting the sheet word and projecting rim darts to `fst`. -/
def mirrorRetract : MirrorV G R → V
  | .inl (_, v) => v
  | .inr (_, d) => d.1.fst

@[simp] lemma mirrorRetract_sheetMk (w : RedWord (InfFace G R)) (x : BufV G R) :
    mirrorRetract G R (sheetMk G R w x) = bufRetract G R x := by
  cases x <;> rfl

lemma mirrorRetract_walkStep {x y : MirrorV G R} (h : (mirrorGraph G R).WalkStep x y) :
    G.WalkStep (mirrorRetract G R x) (mirrorRetract G R y) := by
  rcases h with rfl | hadj
  · exact Or.inl rfl
  · rcases x with ⟨w₁, u⟩ | ⟨w₁, d₁⟩ <;>
      rcases y with ⟨w₂, v⟩ | ⟨w₂, d₂⟩
    · exact Or.inr hadj.2
    · exact bufRetract_walkStep G R (x := .inl u) (y := .inr d₂) (Or.inr hadj.2)
    · exact bufRetract_walkStep G R (x := .inr d₁) (y := .inl v) (Or.inr hadj.2)
    · exact bufRetract_walkStep G R (x := .inr d₁) (y := .inr d₂) (Or.inr hadj.2)

/-- Local finiteness of `mirrorGraph G R` whenever `G` is locally finite. -/
@[instance_reducible]
noncomputable def mirrorGraphLocallyFinite [G.LocallyFinite] :
    (mirrorGraph G R).LocallyFinite := by
  classical
  let _ := bufGraphLocallyFinite G R
  intro x
  refine @Fintype.ofFinite _ ?_
  rcases x with ⟨w, u⟩ | ⟨w_e, d⟩
  · let f : (bufGraph G R).neighborSet (.inl u) → (mirrorGraph G R).neighborSet (.inl (w, u)) :=
      fun ⟨y, hy⟩ ↦ ⟨sheetMk G R w y, (mirrorGraph_adj_sheetMk G R w (.inl u) y).mpr hy⟩
    refine Finite.of_surjective f fun ⟨z, hz⟩ ↦ ?_
    rcases z with ⟨w', v⟩ | ⟨w_e', d'⟩
    · obtain ⟨rfl, huv⟩ := hz
      exact ⟨⟨.inl v, huv⟩, Subtype.ext rfl⟩
    · obtain ⟨hw, hdu⟩ := hz
      refine ⟨⟨.inr d', hdu⟩, Subtype.ext ?_⟩
      change sheetMk G R w (.inr d') = .inr (w_e', d')
      exact congrArg Sum.inr (Prod.ext (evenWord_eq_of_eq_or_stepLeft hw) rfl)
  · let w_o := stepLeft ⟦d⟧ w_e.1
    let S : Set (MirrorV G R) :=
      {.inr (w_e, infFacePerm R d), .inr (w_e, (infFacePerm R)⁻¹ d),
       .inl (w_e.1, d.1.fst), .inl (w_e.1, d.1.snd),
       .inl (w_o, d.1.fst), .inl (w_o, d.1.snd)}
    have hSfin : S.Finite := Set.toFinite S
    have hsub : (mirrorGraph G R).neighborSet (.inr (w_e, d)) ⊆ S := by
      rintro (⟨w', u⟩ | ⟨w_e', d'⟩) hz
      · rcases hz with ⟨rfl | rfl, rfl | rfl⟩
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · rcases hz with ⟨rfl, rfl | hd'⟩
        · exact Or.inl rfl
        · have hinv : d' = (infFacePerm R)⁻¹ d := by
            rw [← hd', Equiv.Perm.inv_def, (infFacePerm R).symm_apply_apply]
          rw [hinv]; exact Or.inr (Or.inl rfl)
    exact (hSfin.subset hsub).to_subtype

/-- `mirrorGraph G R` is 3-vertex-connected whenever `G` is 3-vertex-connected with locally planar
rotation scheme `R`. -/
theorem mirrorGraph_isVertexConnected_three {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R) :
    (mirrorGraph G R).IsVertexConnected 3 := by
  have hbuf3 : (bufGraph G R).IsVertexConnected 3 := bufGraph_isVertexConnected_three h3 hL
  have hcard4 : (4 : ENat) ≤ ENat.card (BufV G R) := (isVertexConnected_iff.mp hbuf3).1
  rw [isVertexConnected_iff]
  refine ⟨le_trans hcard4 (ENat.card_le_card_of_injective (sheetMk_injective G R RedWord.nil)),
    ?_⟩
  intro S hS
  -- Helper: any two vertices on the same sheet `w` outside `S` are reachable in `induce Sᶜ`.
  have hsheet_reach : ∀ (w : RedWord (InfFace G R)) (a b : BufV G R)
      (ha : sheetMk G R w a ∈ Sᶜ) (hb : sheetMk G R w b ∈ Sᶜ),
      ((mirrorGraph G R).induce Sᶜ).Reachable
        ⟨sheetMk G R w a, ha⟩ ⟨sheetMk G R w b, hb⟩ := by
    intro w a b ha hb
    let Sw : Set (BufV G R) := sheetMk G R w ⁻¹' S
    have hSw : Sw.encard < 3 := by
      have hle : Sw.encard ≤ S.encard := by
        rw [← Function.Injective.encard_image (sheetMk_injective G R w) Sw]
        exact Set.encard_le_encard (Set.image_preimage_subset _ _)
      exact lt_of_le_of_lt hle hS
    have hconn_w := (isVertexConnected_iff.mp hbuf3).2 hSw
    obtain ⟨p⟩ := hconn_w ⟨a, ha⟩ ⟨b, hb⟩
    let f : (bufGraph G R).induce Swᶜ →g (mirrorGraph G R).induce Sᶜ :=
      { toFun := fun x ↦ ⟨sheetMk G R w x.1, x.2⟩
        map_rel' := fun h ↦ (mirrorGraph_adj_sheetMk G R w _ _).mpr h }
    exact ⟨p.map f⟩
  -- Pick a base vertex `z₀` in sheet `RedWord.nil` outside `S`.
  have hSfin : S.Finite := Set.encard_lt_top_iff.mp (hS.trans (ENat.natCast_lt_top 3))
  have hnil_ex : ∃ a₀ : BufV G R, sheetMk G R RedWord.nil a₀ ∈ Sᶜ := by
    by_contra h
    push Not at h
    have hsub : sheetMk G R RedWord.nil '' (Set.univ : Set (BufV G R)) ⊆ S := by
      rintro _ ⟨a, _, rfl⟩; exact not_not.mp (h a)
    have h4 : (4 : ENat) ≤ S.encard :=
      calc (4 : ENat) ≤ ENat.card (BufV G R) := hcard4
        _ = (Set.univ : Set (BufV G R)).encard := (Set.encard_univ (BufV G R)).symm
        _ = (sheetMk G R RedWord.nil '' (Set.univ : Set (BufV G R))).encard :=
          (Function.Injective.encard_image (sheetMk_injective G R RedWord.nil) _).symm
        _ ≤ S.encard := Set.encard_le_encard hsub
    have h34 : (4 : ENat) < 3 := lt_of_le_of_lt h4 hS
    exact (by decide : ¬ (4 : ENat) < 3) h34
  obtain ⟨a₀, ha₀⟩ := hnil_ex
  let z₀ : (Sᶜ : Set (MirrorV G R)) := ⟨sheetMk G R RedWord.nil a₀, ha₀⟩
  -- Every vertex on sheet `w` outside `S` reaches `z₀`, by induction on `w.1`.
  have hreach_nil : ∀ (l : List (InfFace G R)) (hl : l.IsChain (· ≠ ·)) (a : BufV G R)
      (ha : sheetMk G R ⟨l, hl⟩ a ∈ Sᶜ),
      ((mirrorGraph G R).induce Sᶜ).Reachable ⟨sheetMk G R ⟨l, hl⟩ a, ha⟩ z₀ := by
    intro l
    induction l with
    | nil =>
      intro hl a ha
      exact hsheet_reach RedWord.nil a a₀ ha ha₀
    | cons f t ih =>
      intro hl a ha
      let w : RedWord (InfFace G R) := ⟨f :: t, hl⟩
      let wt : RedWord (InfFace G R) := ⟨t, hl.tail⟩
      have hstep_w : stepLeft f w = wt := by
        apply Subtype.ext; simp [stepLeft, stepLeftList, w, wt]
      -- Find a surviving rim vertex on face `f` shared between `w` and `wt`.
      let d₀ : InfDart R := Quotient.out f
      have hd₀ : (⟦d₀⟧ : InfFace G R) = f := Quotient.out_eq f
      let rim : ℤ → MirrorV G R := fun k ↦ sheetMk G R w (.inr ((infFacePerm R ^ k) d₀))
      have hrim_inj : Function.Injective rim := fun k₁ k₂ h ↦
        infFacePerm_zpow_injective h3 hL d₀ (Sum.inr.inj (sheetMk_injective G R w h))
      have hrim_ex : ∃ k : ℤ, rim k ∈ Sᶜ := by
        by_contra hall
        push Not at hall
        have hsub : Set.range rim ⊆ S := by
          rintro _ ⟨k, rfl⟩; exact not_not.mp (hall k)
        have hinf : (Set.range rim).Infinite := Set.infinite_range_of_injective hrim_inj
        exact hinf (hSfin.subset hsub)
      obtain ⟨k, hk⟩ := hrim_ex
      let dk : InfDart R := (infFacePerm R ^ k) d₀
      have hdk_face : (⟦dk⟧ : InfFace G R) = f :=
        (Quotient.sound (Equiv.Perm.SameCycle.symm ⟨k, rfl⟩)).trans hd₀
      have hbridge : sheetMk G R w (.inr dk) = sheetMk G R wt (.inr dk) := by
        rw [← hstep_w, ← hdk_face, sheetMk_inr_stepLeft]
      have h1 := hsheet_reach w a (.inr dk) ha hk
      have hk' : sheetMk G R wt (.inr dk) ∈ Sᶜ := hbridge ▸ hk
      have h2 := ih hl.tail (.inr dk) hk'
      have heq : (⟨sheetMk G R w (.inr dk), hk⟩ : (Sᶜ : Set (MirrorV G R))) =
          ⟨sheetMk G R wt (.inr dk), hk'⟩ := Subtype.ext hbridge
      exact h1.trans (heq ▸ h2)
  intro x y
  have hrx : ((mirrorGraph G R).induce Sᶜ).Reachable x z₀ := by
    rcases x with ⟨⟨w, v⟩ | ⟨w_e, d⟩, hx⟩
    · exact hreach_nil w.1 w.2 (.inl v) hx
    · have hmk : sheetMk G R w_e.1 (.inr d) = .inr (w_e, d) :=
        congrArg Sum.inr (Prod.ext (Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)) rfl)
      have hx' : sheetMk G R w_e.1 (.inr d) ∈ Sᶜ := hmk.symm ▸ hx
      have hr := hreach_nil w_e.1.1 w_e.1.2 (.inr d) hx'
      have heq : (⟨.inr (w_e, d), hx⟩ : (Sᶜ : Set (MirrorV G R))) =
          ⟨sheetMk G R w_e.1 (.inr d), hx'⟩ := Subtype.ext hmk.symm
      exact heq ▸ hr
  have hry : ((mirrorGraph G R).induce Sᶜ).Reachable y z₀ := by
    rcases y with ⟨⟨w, v⟩ | ⟨w_e, d⟩, hy⟩
    · exact hreach_nil w.1 w.2 (.inl v) hy
    · have hmk : sheetMk G R w_e.1 (.inr d) = .inr (w_e, d) :=
        congrArg Sum.inr (Prod.ext (Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)) rfl)
      have hy' : sheetMk G R w_e.1 (.inr d) ∈ Sᶜ := hmk.symm ▸ hy
      have hr := hreach_nil w_e.1.1 w_e.1.2 (.inr d) hy'
      have heq : (⟨.inr (w_e, d), hy⟩ : (Sᶜ : Set (MirrorV G R))) =
          ⟨sheetMk G R w_e.1 (.inr d), hy'⟩ := Subtype.ext hmk.symm
      exact heq ▸ hr
  exact hrx.trans hry.symm

/-! ### 3. Automorphisms and Quasi-Transitivity of `mirrorGraph G R` -/

/-- Sheet-reflection automorphism `mirrorRefl f` acting by right multiplication by `f`. -/
noncomputable def mirrorRefl (f : InfFace G R) : mirrorGraph G R ≃g mirrorGraph G R where
  toFun
    | .inl (w, v) => .inl (stepRight w f, v)
    | .inr (w_e, d) => .inr (evenStepRight w_e ⟦d⟧ f, d)
  invFun
    | .inl (w, v) => .inl (stepRight w f, v)
    | .inr (w_e, d) => .inr (evenStepRight w_e ⟦d⟧ f, d)
  left_inv := by
    rintro (⟨w, v⟩ | ⟨w_e, d⟩) <;> simp
  right_inv := by
    rintro (⟨w, v⟩ | ⟨w_e, d⟩) <;> simp
  map_rel_iff' := by
    rintro (⟨w₁, u⟩ | ⟨w₁, d₁⟩) (⟨w₂, v⟩ | ⟨w₂, d₂⟩)
    · simp only [mirrorGraph, mirrorAdj]
      exact and_congr_left' ⟨fun h ↦ by
        have := congrArg (fun w ↦ stepRight w f) h
        simpa using this, fun h ↦ congrArg (fun w ↦ stepRight w f) h⟩
    · simp only [mirrorGraph, mirrorAdj]
      refine and_congr_left' ?_
      change (stepRight w₁ f = stepRight (stepLeft ⟦d₂⟧ w₂.1) f ∨
        stepRight w₁ f = stepLeft ⟦d₂⟧ (stepRight (stepLeft ⟦d₂⟧ w₂.1) f)) ↔ _
      rw [stepLeft_stepRight_comm, stepLeft_involutive]
      have hinj : Function.Injective (fun w ↦ stepRight w f) :=
        fun a b h ↦ by simpa using congrArg (fun w ↦ stepRight w f) h
      rw [hinj.eq_iff, hinj.eq_iff, or_comm]
    · simp only [mirrorGraph, mirrorAdj]
      refine and_congr_left' ?_
      change (stepRight w₂ f = stepRight (stepLeft ⟦d₁⟧ w₁.1) f ∨
        stepRight w₂ f = stepLeft ⟦d₁⟧ (stepRight (stepLeft ⟦d₁⟧ w₁.1) f)) ↔ _
      rw [stepLeft_stepRight_comm, stepLeft_involutive]
      have hinj : Function.Injective (fun w ↦ stepRight w f) :=
        fun a b h ↦ by simpa using congrArg (fun w ↦ stepRight w f) h
      rw [hinj.eq_iff, hinj.eq_iff, or_comm]
    · simp only [mirrorGraph, mirrorAdj]
      constructor
      · rintro ⟨hw, hd⟩
        have hface : (⟦d₁⟧ : InfFace G R) = ⟦d₂⟧ := by
          rcases hd with rfl | rfl
          · exact (infFace_mk_infFacePerm d₁).symm
          · exact infFace_mk_infFacePerm d₂
        rw [← hface] at hw
        have hw' := congrArg (fun w_e ↦ evenStepRight w_e ⟦d₁⟧ f) hw
        simp only [evenStepRight_involutive] at hw'
        exact ⟨hw', hd⟩
      · rintro ⟨rfl, hd⟩
        refine ⟨?_, hd⟩
        have hface : (⟦d₁⟧ : InfFace G R) = ⟦d₂⟧ := by
          rcases hd with rfl | rfl
          · exact (infFace_mk_infFacePerm d₁).symm
          · exact infFace_mk_infFacePerm d₂
        rw [hface]

lemma mirrorRefl_sheetMk (f : InfFace G R) (w : RedWord (InfFace G R)) (x : BufV G R) :
    mirrorRefl G R f (sheetMk G R w x) = sheetMk G R (stepRight w f) x := by
  cases x with
  | inl v => rfl
  | inr d =>
    change Sum.inr (evenStepRight (evenWord w ⟦d⟧) ⟦d⟧ f, d) = _
    rw [evenStepRight_eq_evenWord]
    rfl

/-- Lifting an orientation-preserving automorphism of `(G, R)` to `mirrorGraph G R`. -/
def mirrorIsoOfOrientPres {G : SimpleGraph V} {R : G.RotationScheme}
    (g : orientPresSubgroup R) : mirrorGraph G R ≃g mirrorGraph G R where
  toFun
    | .inl (w, v) => .inl (w.map (infFaceEquivOfOrientPres g), g.1 v)
    | .inr (w_e, d) =>
        .inr (⟨w_e.1.map (infFaceEquivOfOrientPres g), by
          rw [RedWord.map_length]; exact w_e.2⟩, infDartEquivOfOrientPres g d)
  invFun
    | .inl (w, v) => .inl (w.map (infFaceEquivOfOrientPres g).symm, g.1.symm v)
    | .inr (w_e, d) =>
        .inr (⟨w_e.1.map (infFaceEquivOfOrientPres g).symm, by
          rw [RedWord.map_length]; exact w_e.2⟩, (infDartEquivOfOrientPres g).symm d)
  left_inv := by
    rintro (⟨w, v⟩ | ⟨w_e, d⟩)
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (by simp [RedWord.map]))
        (g.1.symm_apply_apply v))
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (by simp [RedWord.map])))
        ((infDartEquivOfOrientPres g).symm_apply_apply d))
  right_inv := by
    rintro (⟨w, v⟩ | ⟨w_e, d⟩)
    · exact congrArg Sum.inl (Prod.ext (Subtype.ext (by simp [RedWord.map]))
        (g.1.apply_symm_apply v))
    · exact congrArg Sum.inr (Prod.ext (Subtype.ext (Subtype.ext (by simp [RedWord.map])))
        ((infDartEquivOfOrientPres g).apply_symm_apply d))
  map_rel_iff' := by
    let eF := infFaceEquivOfOrientPres g
    let eD := infDartEquivOfOrientPres g
    have hmap_inj : Function.Injective (RedWord.map eF) := fun a b h ↦ by
      apply Subtype.ext
      exact List.map_injective_iff.mpr eF.injective (congrArg Subtype.val h)
    have hface_g : ∀ d : InfDart R, (⟦eD d⟧ : InfFace G R) = eF ⟦d⟧ := fun _ ↦ rfl
    rintro (⟨w₁, u⟩ | ⟨w₁, d₁⟩) (⟨w₂, v⟩ | ⟨w₂, d₂⟩)
    · simp only [mirrorGraph, mirrorAdj]
      exact and_congr hmap_inj.eq_iff g.1.map_rel_iff
    · simp only [mirrorGraph, mirrorAdj]
      refine and_congr ?_ ?_
      · rw [hface_g, ← RedWord.map_stepLeft, hmap_inj.eq_iff, hmap_inj.eq_iff]
      · change g.1 d₂.1.fst = g.1 u ∨ g.1 d₂.1.snd = g.1 u ↔ _
        rw [g.1.injective.eq_iff, g.1.injective.eq_iff]
    · simp only [mirrorGraph, mirrorAdj]
      refine and_congr ?_ ?_
      · rw [hface_g, ← RedWord.map_stepLeft, hmap_inj.eq_iff, hmap_inj.eq_iff]
      · change g.1 d₁.1.fst = g.1 v ∨ g.1 d₁.1.snd = g.1 v ↔ _
        rw [g.1.injective.eq_iff, g.1.injective.eq_iff]
    · simp only [mirrorGraph, mirrorAdj]
      refine and_congr ?_ ?_
      · constructor
        · intro h; exact Subtype.ext (hmap_inj (congrArg Subtype.val h))
        · intro h; rw [h]
      · rw [← infDartEquivOfOrientPres_comm g d₁, ← infDartEquivOfOrientPres_comm g d₂,
          eD.injective.eq_iff, eD.injective.eq_iff]

/-- Every vertex of `mirrorGraph G R` can be moved to the root sheet `RedWord.nil` by a composition
of `mirrorRefl` automorphisms. -/
private lemma exists_iso_to_nil (x : MirrorV G R) :
    ∃ φ : mirrorGraph G R ≃g mirrorGraph G R,
      ∃ a : BufV G R, φ x = sheetMk G R RedWord.nil a := by
  have hword : ∀ (n : ℕ) (w : RedWord (InfFace G R)), w.1.length = n →
      ∃ φ : mirrorGraph G R ≃g mirrorGraph G R,
        ∀ a : BufV G R, φ (sheetMk G R w a) = sheetMk G R RedWord.nil a := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have hwnil : w = RedWord.nil := Subtype.ext (List.eq_nil_of_length_eq_zero hw)
      subst hwnil
      exact ⟨Iso.refl, fun _ ↦ rfl⟩
    | succ n ih =>
      intro w hw
      have hne : w.1 ≠ [] := fun h ↦ by simp [h] at hw
      let f : InfFace G R := w.1.getLast hne
      let w' : RedWord (InfFace G R) := stepRight w f
      have hlen : w'.1.length = n := by
        have h := stepRightList_getLast_length w.1 hne
        change (stepRightList w.1 (w.1.getLast hne)).length = n
        omega
      obtain ⟨ψ, hψ⟩ := ih w' hlen
      refine ⟨(mirrorRefl G R f).trans ψ, fun a ↦ ?_⟩
      change ψ (mirrorRefl G R f (sheetMk G R w a)) = _
      rw [mirrorRefl_sheetMk, hψ a]
  rcases x with ⟨w, v⟩ | ⟨w_e, d⟩
  · obtain ⟨φ, hφ⟩ := hword w.1.length w rfl
    exact ⟨φ, .inl v, hφ (.inl v)⟩
  · obtain ⟨φ, hφ⟩ := hword w_e.1.1.length w_e.1 rfl
    have hmk : sheetMk G R w_e.1 (.inr d) = .inr (w_e, d) :=
      congrArg Sum.inr (Prod.ext (Subtype.ext (evenWord_of_even w_e.2 ⟦d⟧)) rfl)
    exact ⟨φ, .inr d, hmk ▸ hφ (.inr d)⟩

/-- `mirrorGraph G R` is quasi-transitive whenever `G` is 3-connected, locally finite,
quasi-transitive, and `R` is locally planar. -/
theorem mirrorGraph_isQuasiTransitive {G : SimpleGraph V} [G.LocallyFinite]
    (h3 : G.IsVertexConnected 3) {R : G.RotationScheme} (hL : G.IsLocalPlanarScheme R)
    (hqt : G.IsQuasiTransitive) :
    (mirrorGraph G R).IsQuasiTransitive := by
  classical
  have hqtP := hL.isQuasiTransitiveAction_orientPres h3 hqt
  have _ : Finite (MulAction.orbitRel.Quotient (orientPresSubgroup R) V) := hqtP.1
  let _ : Fintype (MulAction.orbitRel.Quotient (orientPresSubgroup R) V) := Fintype.ofFinite _
  obtain ⟨FD, hFD⟩ := hL.finite_dart_orbits_orientPres h3 hqt
  let FV : Set V := Set.range (fun q : MulAction.orbitRel.Quotient (orientPresSubgroup R) V ↦
    Quotient.out q)
  have hFV_fin : FV.Finite := Set.finite_range _
  let FD_inf : Set (InfDart R) := {d : InfDart R | d.1 ∈ FD}
  have hFD_inf_fin : FD_inf.Finite :=
    (FD.finite_toSet).preimage (Subtype.val_injective.injOn)
  let repSet : Set (MirrorV G R) :=
    (fun v ↦ sheetMk G R RedWord.nil (.inl v)) '' FV ∪
    (fun d ↦ sheetMk G R RedWord.nil (.inr d)) '' FD_inf
  have hrep_fin : repSet.Finite := (hFV_fin.image _).union (hFD_inf_fin.image _)
  have _ : Finite repSet := hrep_fin.to_subtype
  let qmap : repSet →
      MulAction.orbitRel.Quotient (mirrorGraph G R ≃g mirrorGraph G R) (MirrorV G R) :=
    fun r ↦ ⟦r.1⟧
  refine Finite.of_surjective qmap fun q ↦ ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨φ, a, hφ⟩ := exists_iso_to_nil G R x
  rcases a with v | d
  · let qv : MulAction.orbitRel.Quotient (orientPresSubgroup R) V := ⟦v⟧
    have hrel : MulAction.orbitRel (orientPresSubgroup R) V (Quotient.out qv) v :=
      Quotient.exact (Quotient.out_eq qv)
    obtain ⟨g, hg⟩ := hrel
    let ψ : mirrorGraph G R ≃g mirrorGraph G R := φ.trans (mirrorIsoOfOrientPres g)
    have hmem : sheetMk G R RedWord.nil (.inl (Quotient.out qv)) ∈ repSet :=
      Or.inl ⟨Quotient.out qv, ⟨qv, rfl⟩, rfl⟩
    refine ⟨⟨sheetMk G R RedWord.nil (.inl (Quotient.out qv)), hmem⟩, ?_⟩
    apply Quotient.sound
    refine ⟨ψ, ?_⟩
    change (mirrorIsoOfOrientPres g) (φ x) = _
    rw [hφ]
    change Sum.inl _ = Sum.inl _
    have hnil : RedWord.nil.map (infFaceEquivOfOrientPres g) = RedWord.nil := rfl
    have hgv : g.1 v = Quotient.out qv := hg
    simp only [hnil, hgv]
  · obtain ⟨g, hg⟩ := hFD d.1
    let ψ : mirrorGraph G R ≃g mirrorGraph G R := φ.trans (mirrorIsoOfOrientPres g)
    let d' : InfDart R := infDartEquivOfOrientPres g d
    have hd'_mem : d' ∈ FD_inf := hg
    have hmem : sheetMk G R RedWord.nil (.inr d') ∈ repSet :=
      Or.inr ⟨d', hd'_mem, rfl⟩
    refine ⟨⟨sheetMk G R RedWord.nil (.inr d'), hmem⟩, ?_⟩
    apply Quotient.sound
    refine ⟨ψ, ?_⟩
    change (mirrorIsoOfOrientPres g) (φ x) = _
    rw [hφ]
    have hev_nil : (evenWord RedWord.nil (⟦d⟧ : InfFace G R)).1 = RedWord.nil :=
      evenWord_of_even (by simp) _
    have hev_nil' : (evenWord RedWord.nil (⟦d'⟧ : InfFace G R)).1 = RedWord.nil :=
      evenWord_of_even (by simp) _
    change Sum.inr _ = Sum.inr _
    refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) rfl)
    change (evenWord RedWord.nil (⟦d⟧ : InfFace G R)).1.map (infFaceEquivOfOrientPres g) =
      (evenWord RedWord.nil (⟦d'⟧ : InfFace G R)).1
    rw [hev_nil, hev_nil']; rfl

end MirrorGraph

end SimpleGraph

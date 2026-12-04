module

public import PaperLib.Probability.Percolation.PlanarIICCut

/-!
# Boundary-Wiring Formalism for Planar Critical Site Percolation

This module develops the finite boundary-wiring decomposition and shell composition laws on
`SimpleGraph.triangularLatticeGraph` used to build the inward boundary-wiring Markov chain for
Kesten's planar critical incipient infinite cluster (IIC):

- `PaperLib.innerBdry`, `PaperLib.WiringState`, `PaperLib.reachWithWiring`,
  `PaperLib.originReachOutside`, `PaperLib.extWiring`, `PaperLib.composeWiring`.
- `PaperLib.mem_originReachOutside_iff_reachWithWiring`: exact decomposition of `{0 ↔ Targetᶜ}`
  across any finite inner domain `B ⊆ Target` containing `(0, 0)`.
- `PaperLib.composeWiring_extWiring`: exact shell composition law across `B₁ ⊆ B₂ ⊆ Target`.
- `PaperLib.mem_reachWithWiring_iff_composeWiring`: exact reachability equivalence across
  `B₁ ⊆ B₂` (built using `PaperLib.reflTransGen_mono` and explicit chain decompositions).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace PaperLib

/-! ### Section 1: Measure Helpers and Reflexive-Transitive Chain Lemmas -/

section ChainAndMeasureHelpers

/-- Probability under `critMeasure` that every site in a finite set `S` is open equals
`(1 / 2) ^ S.card`. -/
lemma critProb_all_true (S : Finset (ℤ × ℤ)) :
    critProb {σ : (ℤ × ℤ) → Bool | ∀ p ∈ S, σ p = true} = (1 / 2 : ℝ) ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [critProb_univ]
  | @insert a s ha ih =>
    have heq : {σ : (ℤ × ℤ) → Bool | ∀ p ∈ insert a s, σ p = true} =
        {σ | σ a = true} ∩ {σ | ∀ p ∈ s, σ p = true} := by
      ext σ
      simp [Finset.mem_insert]
    rw [heq, Finset.card_insert_of_notMem ha, pow_succ']
    have hdisj : Disjoint ({a} : Finset (ℤ × ℤ)) s := Finset.disjoint_singleton_left.mpr ha
    have hdep1 : DependsOnlyOn ({a} : Finset (ℤ × ℤ)) {σ | σ a = true} := by
      intro σ₁ σ₂ h
      simp [h a (Finset.mem_singleton_self a)]
    have hdep2 : DependsOnlyOn s {σ | ∀ p ∈ s, σ p = true} := by
      intro σ₁ σ₂ h
      constructor <;> intro hσ p hp
      · rw [← h p hp]; exact hσ p hp
      · rw [h p hp]; exact hσ p hp
    rw [critProb_inter_eq_mul_of_disjoint hdisj hdep1 hdep2, ih]
    have hsingle : critProb {σ : (ℤ × ℤ) → Bool | σ a = true} = 1 / 2 := by
      change (bernoulliHomMeasure (ℤ × ℤ) criticalTriangularSiteProb).real
        {σ : (ℤ × ℤ) → Bool | σ a = true} = 1 / 2
      rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true,
        criticalTriangularSiteProb_coe]
    rw [hsingle]

/-- Finite-index `iUnion` additivity for `critProb` over a `Fintype`. -/
lemma critProb_iUnion_fintype {α : Type*} [Fintype α] {f : α → Set ((ℤ × ℤ) → Bool)}
    (hdisj : Pairwise (Function.onFun Disjoint f)) (hmeas : ∀ a, MeasurableSet (f a)) :
    critProb (⋃ a : α, f a) = ∑ a : α, critProb (f a) := by
  have hunion : (⋃ a : α, f a) = ⋃ a ∈ (Finset.univ : Finset α), f a := by simp
  rw [hunion]
  exact critProb_biUnion_finset Finset.univ f
    (fun a _ b _ hne ↦ hdisj hne) (fun a _ ↦ hmeas a)

lemma reflTransGen_mono {α : Type*} {R S : α → α → Prop}
    (hRS : ∀ a b, R a b → S a b) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen S x y :=
  Relation.ReflTransGen.mono hRS _ _ h

lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) {x y : α} (h : Relation.ReflTransGen R x y) :
    Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hstep ih =>
    exact (Relation.ReflTransGen.single (hsym a b hstep)).trans ih

lemma walk_support_zero_gen {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v) :
    w.support[0]'(List.length_pos_iff.mpr w.support_ne_nil) = u := by
  cases w <;> rfl

lemma walk_support_adj_gen {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    (i : ℕ) (hi : i + 1 < w.support.length) :
    G.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | @cons a b c hadj w ih =>
    cases i with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      simpa [walk_support_zero_gen w] using hadj
    | succ i =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

lemma siteOpenGraph_walk_all_true {σ : (ℤ × ℤ) → Bool} {u v : ℤ × ℤ}
    (w : (triangularLatticeGraph.siteOpenGraph σ).Walk u v) (hu : σ u = true) :
    ∀ p ∈ w.support, σ p = true := by
  induction w with
  | nil =>
    intro p hp
    rwa [List.mem_singleton.mp hp]
  | @cons a b c hadj w ih =>
    intro p hp
    rw [Walk.support_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hu
    · exact ih hadj.2.2 p hp

/-- A finite list `L` is an `R`-chain from `x` to `y`. -/
def IsChain {α : Type*} (R : α → α → Prop) (x y : α) (L : List α) : Prop :=
  ∃ hne : L ≠ [],
    L[0]'(List.length_pos_iff.mpr hne) = x ∧
    L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) = y ∧
    ∀ i (hi : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'hi)

lemma isChain_def {α : Type*} (R : α → α → Prop) (x y : α) (L : List α) :
    IsChain R x y L ↔
      ∃ hne : L ≠ [],
        L[0]'(List.length_pos_iff.mpr hne) = x ∧
        L[L.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.zero_lt_one) = y ∧
        ∀ i (hi : i + 1 < L.length), R (L[i]'(by omega)) (L[i + 1]'hi) := Iff.rfl

lemma reflTransGen_of_chain_slice {α : Type*} {S : α → α → Prop} {L : List α}
    {a b : ℕ} (hab : a ≤ b) (hb : b < L.length)
    (hsub : ∀ i, a ≤ i → ∀ hi : i + 1 ≤ b,
      S (L[i]'(by omega)) (L[i + 1]'(by omega))) :
    Relation.ReflTransGen S (L[a]'(by omega)) (L[b]'hb) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact .refl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact .refl
    · have ih' := ih (by omega) (by omega) (fun i hi1 hi2 ↦ hsub i hi1 (by omega))
      exact ih'.tail (hsub b (by omega) le_rfl)

lemma reflTransGen_iff_exists_isChain {α : Type*} {R : α → α → Prop} {x y : α} :
    Relation.ReflTransGen R x y ↔ ∃ L : List α, IsChain R x y L := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨[x], List.cons_ne_nil _ _, rfl, rfl, fun i hi ↦ by simp at hi⟩
    | @tail b c _ hbc ih =>
      obtain ⟨L, hne, h0, hlast, hstep⟩ := ih
      have hlen : 0 < L.length := List.length_pos_iff.mpr hne
      refine ⟨L ++ [c], by simp, ?_, ?_, ?_⟩
      · rw [List.getElem_append_left hlen]; exact h0
      · have hidx : (L ++ [c]).length - 1 = L.length := by simp
        simp only [hidx, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      · intro i hi
        have hlen' : (L ++ [c]).length = L.length + 1 := by simp
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hstep i hlt
        · have hi_eq : i = L.length - 1 := by omega
          have hi1_eq : i + 1 = L.length := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have h1 : L[i]'(by omega) = b := by simp [hi_eq, hlast]
          have h2 : ([c])[i + 1 - L.length]'(by simp; omega) = c := by simp [hi1_eq]
          rw [h1, h2]; exact hbc
  · rintro ⟨L, hne, h0, hlast, hstep⟩
    have hlen : 0 < L.length := List.length_pos_iff.mpr hne
    have h := reflTransGen_of_chain_slice (S := R) (L := L) (a := 0) (b := L.length - 1)
      (Nat.zero_le _) (by omega) (fun i _ hi ↦ hstep i (by omega))
    rwa [h0, hlast] at h

end ChainAndMeasureHelpers

/-! ### Section 2: Boundary Wiring, Decomposition, and Shell Composition -/

section BoundaryWiring

/-- Inner vertex boundary `∂_in B = {u ∈ B | ∃ y ∉ B, Adj u y}` of a finite set `B`. -/
def innerBdry (B : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  B.filter fun u ↦ ∃ y ∈ triangularNeighbors u, y ∉ B

@[simp]
lemma mem_innerBdry {B : Finset (ℤ × ℤ)} {u : ℤ × ℤ} :
    u ∈ innerBdry B ↔ u ∈ B ∧ ∃ y : ℤ × ℤ, triangularLatticeGraph.Adj u y ∧ y ∉ B := by
  simp only [innerBdry, Finset.mem_filter, mem_triangularNeighbors]

/-- For `R ≥ 1`, `innerBdry (hexBall 0 R) = hexSphere 0 R`. -/
lemma innerBdry_hexBall_eq_hexSphere {R : ℕ} (hR : 1 ≤ R) :
    innerBdry (hexBall 0 R) = hexSphere 0 R := by
  ext ⟨a, b⟩
  simp only [mem_innerBdry, mem_hexBall_iff, mem_hexSphere_iff, sub_zero]
  constructor
  · rintro ⟨hle, y, hadj, hy⟩
    have hstep := hexNorm_sub_le_succ_of_adj 0 hadj
    simp only [sub_zero] at hstep
    omega
  · intro heq
    refine ⟨heq.le, ?_⟩
    have hcases : a = (R : ℤ) ∨ a = -(R : ℤ) ∨ b = (R : ℤ) ∨ b = -(R : ℤ) ∨
        a - b = (R : ℤ) ∨ b - a = (R : ℤ) := by
      simp only [hexNorm_eq_max] at heq; omega
    rcases hcases with h | h | h | h | h | h
    · exact ⟨(a + 1, b), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩
    · exact ⟨(a - 1, b), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩
    · exact ⟨(a, b + 1), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩
    · exact ⟨(a, b - 1), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩
    · exact ⟨(a + 1, b), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩
    · exact ⟨(a, b + 1), by simp [triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def], by simp only [hexNorm_eq_max]; omega⟩

/-- Finite boundary wiring state on `B`: a Boolean adjacency matrix on `innerBdry B` encoding
external open connections plus a target subset `T ⊆ innerBdry B` connected externally to the
outer target boundary. -/
abbrev WiringState (B : Finset (ℤ × ℤ)) : Type :=
  (↥(innerBdry B) → ↥(innerBdry B) → Bool) × Finset ↥(innerBdry B)

/-- Open adjacency inside a finite set `S`. -/
def openAdjIn (S : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) (a b : ℤ × ℤ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ σ a = true ∧ σ b = true ∧ triangularLatticeGraph.Adj a b

lemma openAdjIn_def (S : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) (a b : ℤ × ℤ) :
    openAdjIn S σ a b ↔ a ∈ S ∧ b ∈ S ∧ σ a = true ∧ σ b = true ∧ triangularLatticeGraph.Adj a b :=
  Iff.rfl

/-- Open reachability inside a finite set `S`. -/
def openReachIn (S : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) (x y : ℤ × ℤ) : Prop :=
  x ∈ S ∧ σ x = true ∧ Relation.ReflTransGen (openAdjIn S σ) x y

lemma openReachIn_def (S : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) (x y : ℤ × ℤ) :
    openReachIn S σ x y ↔ x ∈ S ∧ σ x = true ∧ Relation.ReflTransGen (openAdjIn S σ) x y :=
  Iff.rfl

lemma openAdjIn_symm {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {a b : ℤ × ℤ}
    (h : openAdjIn S σ a b) : openAdjIn S σ b a :=
  ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.symm⟩

lemma openReachIn_mono {S₁ S₂ : Finset (ℤ × ℤ)} (hsub : S₁ ⊆ S₂) {σ : (ℤ × ℤ) → Bool}
    {x y : ℤ × ℤ} (h : openReachIn S₁ σ x y) : openReachIn S₂ σ x y :=
  ⟨hsub h.1, h.2.1, reflTransGen_mono (fun _ _ h' ↦ ⟨hsub h'.1, hsub h'.2.1, h'.2.2⟩) h.2.2⟩

lemma openReachIn_end_mem {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {x y : ℤ × ℤ}
    (h : openReachIn S σ x y) : y ∈ S ∧ σ y = true := by
  rcases Relation.ReflTransGen.cases_tail h.2.2 with rfl | ⟨_, _, hstep⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨hstep.2.1, hstep.2.2.2.1⟩

lemma openReachIn_symm {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {x y : ℤ × ℤ}
    (h : openReachIn S σ x y) : openReachIn S σ y x :=
  let hy := openReachIn_end_mem h
  ⟨hy.1, hy.2, reflTransGen_symm (fun _ _ ↦ openAdjIn_symm) h.2.2⟩

lemma openReachIn_trans {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {x y z : ℤ × ℤ}
    (h₁ : openReachIn S σ x y) (h₂ : openReachIn S σ y z) : openReachIn S σ x z :=
  ⟨h₁.1, h₁.2.1, h₁.2.2.trans h₂.2.2⟩

lemma openReachIn_of_eqOn {S : Finset (ℤ × ℤ)} {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (heq : ∀ p ∈ S, σ₁ p = σ₂ p) {x y : ℤ × ℤ} :
    openReachIn S σ₁ x y ↔ openReachIn S σ₂ x y := by
  have hadj : ∀ a b, openAdjIn S σ₁ a b ↔ openAdjIn S σ₂ a b := fun a b ↦ by
    constructor <;> rintro ⟨ha, hb, h1, h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).symm.trans h1, (heq b hb).symm.trans h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).trans h1, (heq b hb).trans h2, h3⟩
  constructor <;> rintro ⟨hx, hσ, hr⟩
  · exact ⟨hx, (heq x hx).symm.trans hσ, reflTransGen_mono (fun a b h ↦ (hadj a b).mp h) hr⟩
  · exact ⟨hx, (heq x hx).trans hσ, reflTransGen_mono (fun a b h ↦ (hadj a b).mpr h) hr⟩

lemma openReachIn_of_walk {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool} {x y : ℤ × ℤ}
    (w : triangularLatticeGraph.Walk x y)
    (hw : ∀ p ∈ w.support, p ∈ S ∧ σ p = true) :
    openReachIn S σ x y := by
  induction w with
  | nil =>
    have hx := hw _ Walk.nil.start_mem_support
    exact ⟨hx.1, hx.2, .refl⟩
  | @cons u v z hadj w ih =>
    have hu := hw u (by simp)
    have hv := hw v (by simp)
    have htail := ih fun p hp ↦ hw p (by simp [hp])
    exact ⟨hu.1, hu.2, Relation.ReflTransGen.head ⟨hu.1, hv.1, hu.2, hv.2, hadj⟩ htail.2.2⟩

lemma siteOpenGraph_reachable_of_openReachIn {S : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {x y : ℤ × ℤ} (h : openReachIn S σ x y) :
    (triangularLatticeGraph.siteOpenGraph σ).Reachable x y := by
  rcases h with ⟨_, _, hr⟩
  induction hr with
  | refl => exact Reachable.refl x
  | @tail a b _ hstep ih =>
    exact ih.trans (SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
      ⟨hstep.2.2.2.2, hstep.2.2.1, hstep.2.2.2.1⟩)

/-- Augmented open adjacency on `B` using boundary wiring matrix `G`. -/
def wiringAdj (B : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G : ↥(innerBdry B) → ↥(innerBdry B) → Bool) (a b : ℤ × ℤ) : Prop :=
  a ∈ B ∧ b ∈ B ∧ σ a = true ∧ σ b = true ∧
    (triangularLatticeGraph.Adj a b ∨
      ∃ (ha : a ∈ innerBdry B) (hb : b ∈ innerBdry B),
        G ⟨a, ha⟩ ⟨b, hb⟩ = true ∨ G ⟨b, hb⟩ ⟨a, ha⟩ = true)

lemma wiringAdj_def (B : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G : ↥(innerBdry B) → ↥(innerBdry B) → Bool) (a b : ℤ × ℤ) :
    wiringAdj B σ G a b ↔
      a ∈ B ∧ b ∈ B ∧ σ a = true ∧ σ b = true ∧
        (triangularLatticeGraph.Adj a b ∨
          ∃ (ha : a ∈ innerBdry B) (hb : b ∈ innerBdry B),
            G ⟨a, ha⟩ ⟨b, hb⟩ = true ∨ G ⟨b, hb⟩ ⟨a, ha⟩ = true) := Iff.rfl

/-- Event that `(0, 0)` reaches some target `t ∈ M.2` in `(B, σ|_B, M.1)`. -/
def reachWithWiring (B : Finset (ℤ × ℤ)) (M : WiringState B) : Set ((ℤ × ℤ) → Bool) :=
  {σ | (0, 0) ∈ B ∧ σ (0, 0) = true ∧
    ∃ t ∈ M.2, Relation.ReflTransGen (wiringAdj B σ M.1) (0, 0) t.1}

lemma reachWithWiring_def (B : Finset (ℤ × ℤ)) (M : WiringState B) :
    reachWithWiring B M =
      {σ | (0, 0) ∈ B ∧ σ (0, 0) = true ∧
        ∃ t ∈ M.2, Relation.ReflTransGen (wiringAdj B σ M.1) (0, 0) t.1} := by rfl

lemma dependsOnlyOn_reachWithWiring (B : Finset (ℤ × ℤ)) (M : WiringState B) :
    DependsOnlyOn B (reachWithWiring B M) := by
  intro σ₁ σ₂ heq
  have hadj : ∀ a b, wiringAdj B σ₁ M.1 a b ↔ wiringAdj B σ₂ M.1 a b := fun a b ↦ by
    constructor <;> rintro ⟨ha, hb, h1, h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).symm.trans h1, (heq b hb).symm.trans h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).trans h1, (heq b hb).trans h2, h3⟩
  constructor <;> rintro ⟨h0B, h0, t, ht, hr⟩
  · exact ⟨h0B, (heq _ h0B).symm.trans h0, t, ht,
      reflTransGen_mono (fun a b h ↦ (hadj a b).mp h) hr⟩
  · exact ⟨h0B, (heq _ h0B).trans h0, t, ht,
      reflTransGen_mono (fun a b h ↦ (hadj a b).mpr h) hr⟩

lemma measurableSet_reachWithWiring (B : Finset (ℤ × ℤ)) (M : WiringState B) :
    MeasurableSet (reachWithWiring B M) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_reachWithWiring B M)

/-- Event `{0 ↔ Targetᶜ}` that the open cluster of `(0, 0)` escapes a finite set `Target`. -/
def originReachOutside (Target : Finset (ℤ × ℤ)) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ y ∉ Target, y ∈ triangularLatticeGraph.siteCluster σ (0, 0)}

lemma originReachOutside_def (Target : Finset (ℤ × ℤ)) :
    originReachOutside Target =
      {σ | ∃ y ∉ Target, y ∈ triangularLatticeGraph.siteCluster σ (0, 0)} := by rfl

/-- Finite exterior zone `(Target ∪ triExtBdry Target) \ B`. -/
def extZone (B Target : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (Target ∪ triExtBdry Target) \ B

lemma extZone_def (B Target : Finset (ℤ × ℤ)) :
    extZone B Target = (Target ∪ triExtBdry Target) \ B := by rfl

/-- Boundary wiring state induced on `B` by the exterior configuration inside `extZone B Target`. -/
def extWiring (B Target : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool) : WiringState B := by
  classical
  exact
    (fun u v ↦ decide (∃ y₁ ∈ extZone B Target, ∃ y₂ ∈ extZone B Target,
      triangularLatticeGraph.Adj u.1 y₁ ∧ triangularLatticeGraph.Adj y₂ v.1 ∧
      openReachIn (extZone B Target) σ y₁ y₂),
     Finset.univ.filter fun u ↦
      ∃ y₁ ∈ extZone B Target, triangularLatticeGraph.Adj u.1 y₁ ∧
        ∃ y₂ ∈ triExtBdry Target, openReachIn (extZone B Target) σ y₁ y₂)

lemma extWiring_eq_of_eqOn {B Target : Finset (ℤ × ℤ)} {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (heq : ∀ p ∈ extZone B Target, σ₁ p = σ₂ p) :
    extWiring B Target σ₁ = extWiring B Target σ₂ := by
  classical
  have hreach : ∀ y₁ y₂, openReachIn (extZone B Target) σ₁ y₁ y₂ ↔
      openReachIn (extZone B Target) σ₂ y₁ y₂ :=
    fun y₁ y₂ ↦ openReachIn_of_eqOn heq
  ext u v
  · simp [extWiring, hreach]
  · simp [extWiring, hreach]

lemma dependsOnlyOn_extWiring_eq (B Target : Finset (ℤ × ℤ)) (M : WiringState B) :
    DependsOnlyOn (extZone B Target) {σ | extWiring B Target σ = M} := by
  intro σ₁ σ₂ heq
  simp only [Set.mem_ofPred_eq, extWiring_eq_of_eqOn heq]

lemma measurableSet_extWiring_eq (B Target : Finset (ℤ × ℤ)) (M : WiringState B) :
    MeasurableSet {σ | extWiring B Target σ = M} :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_extWiring_eq B Target M)

/-- **Exact boundary-wiring decomposition**: for `(0, 0) ∈ B ⊆ Target`,
`σ ∈ originReachOutside Target ↔ σ ∈ reachWithWiring B (extWiring B Target σ)`. -/
theorem mem_originReachOutside_iff_reachWithWiring {B Target : Finset (ℤ × ℤ)}
    (h0B : (0, 0) ∈ B) (hBT : B ⊆ Target) (σ : (ℤ × ℤ) → Bool) :
    σ ∈ originReachOutside Target ↔ σ ∈ reachWithWiring B (extWiring B Target σ) := by
  classical
  constructor
  · rintro ⟨y, hyNot, hyCl⟩
    obtain ⟨h0, ⟨w⟩⟩ := (triangularLatticeGraph.mem_siteCluster σ (0, 0) y).mp hyCl
    have hw_open : ∀ p ∈ w.support, σ p = true := siteOpenGraph_walk_all_true w h0
    have hw_len : 0 < w.support.length := List.length_pos_iff.mpr w.support_ne_nil
    -- Truncate at the first vertex outside `Target`
    have hexOut : ∃ i : ℕ, ∃ hi : i < w.support.length, w.support[i]'hi ∉ Target := by
      refine ⟨w.support.length - 1, by omega, ?_⟩
      have hlast : w.support[w.support.length - 1]'(by omega) = y := by
        rw [← List.getLast_eq_getElem w.support_ne_nil]; exact Walk.getLast_support w
      rwa [hlast]
    let kOut := Nat.find hexOut
    have hkOut_lt : kOut < w.support.length := (Nat.find_spec hexOut).1
    have hkOut_not : w.support[kOut]'hkOut_lt ∉ Target := (Nat.find_spec hexOut).2
    have hkOut_pos : 0 < kOut := by
      by_contra h0k
      have h0k' : kOut = 0 := by omega
      have : w.support[kOut]'hkOut_lt = (0, 0) := by simp [h0k', walk_support_zero_gen w]
      exact hkOut_not (this.symm ▸ hBT h0B)
    have hbefore_T : ∀ i < kOut, ∀ hi : i < w.support.length, w.support[i]'hi ∈ Target :=
      fun i hi hil ↦ by by_contra hnot; exact Nat.find_min hexOut hi ⟨hil, hnot⟩
    have hstep_adj : ∀ i (hi : i + 1 < w.support.length),
        triangularLatticeGraph.Adj (w.support[i]'(by omega)) (w.support[i + 1]'hi) :=
      fun i hi ↦ (walk_support_adj_gen w i hi).1
    have hkOut_ext : w.support[kOut]'hkOut_lt ∈ triExtBdry Target :=
      mem_triExtBdry.mpr ⟨hkOut_not, w.support[kOut - 1]'(by omega),
        hbefore_T (kOut - 1) (by omega) (by omega),
        by simpa [Nat.sub_add_cancel hkOut_pos] using hstep_adj (kOut - 1) (by omega)⟩
    have hle_kOut_zone : ∀ i ≤ kOut, ∀ hi : i < w.support.length,
        w.support[i]'hi ∈ Target ∪ triExtBdry Target := fun i hi hil ↦ by
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Finset.mem_union_right _ hkOut_ext
      · exact Finset.mem_union_left _ (hbefore_T i hlt hil)
    -- Find the last index `iLast ≤ kOut` lying in `B`
    let S : Finset ℕ := (Finset.range (kOut + 1)).filter fun i ↦
      ∃ hi : i < w.support.length, w.support[i]'hi ∈ B
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hw_len, by simpa [walk_support_zero_gen w] using h0B⟩
    let iLast := S.max' ⟨0, h0S⟩
    have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hiLast_le : iLast ≤ kOut := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hiLast_S).1; omega
    have hiLast_lt : iLast < w.support.length := (Finset.mem_filter.mp hiLast_S).2.1
    have hiLast_B : w.support[iLast]'hiLast_lt ∈ B := (Finset.mem_filter.mp hiLast_S).2.2
    have hiLast_lt_kOut : iLast < kOut := by
      by_contra hge
      have heq : iLast = kOut := by omega
      exact hkOut_not (hBT (by simpa [heq] using hiLast_B))
    have hafter_notB : ∀ i, iLast < i → i ≤ kOut → ∀ hi : i < w.support.length,
        w.support[i]'hi ∉ B := fun i hi1 hi2 hil hmem ↦ by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hil, hmem⟩
      have := Finset.le_max' S i hiS; omega
    have hiLast_bdry : w.support[iLast]'hiLast_lt ∈ innerBdry B :=
      mem_innerBdry.mpr ⟨hiLast_B, w.support[iLast + 1]'(by omega),
        hstep_adj iLast (by omega), hafter_notB (iLast + 1) (by omega) (by omega) (by omega)⟩
    have htail_reach : openReachIn (extZone B Target) σ
        (w.support[iLast + 1]'(by omega)) (w.support[kOut]'hkOut_lt) := by
      have hmem_z : ∀ i, iLast + 1 ≤ i → i ≤ kOut → ∀ hi : i < w.support.length,
          w.support[i]'hi ∈ extZone B Target := fun i hi1 hi2 hil ↦
        Finset.mem_sdiff.mpr ⟨hle_kOut_zone i hi2 hil, hafter_notB i (by omega) hi2 hil⟩
      refine ⟨hmem_z (iLast + 1) le_rfl (by omega) (by omega),
        hw_open _ (List.getElem_mem (by omega)), ?_⟩
      exact reflTransGen_of_chain_slice (S := openAdjIn (extZone B Target) σ)
        (a := iLast + 1) (b := kOut) (by omega) hkOut_lt
        fun i hi1 hi2 ↦ ⟨hmem_z i hi1 (by omega) (by omega),
          hmem_z (i + 1) (by omega) hi2 (by omega),
          hw_open _ (List.getElem_mem (by omega)), hw_open _ (List.getElem_mem (by omega)),
          hstep_adj i (by omega)⟩
    have ht_mem : (⟨w.support[iLast]'hiLast_lt, hiLast_bdry⟩ : ↥(innerBdry B)) ∈
        (extWiring B Target σ).2 := by
      simp only [extWiring, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w.support[iLast + 1]'(by omega),
        Finset.mem_sdiff.mpr ⟨hle_kOut_zone (iLast + 1) (by omega) (by omega),
          hafter_notB (iLast + 1) (by omega) (by omega) (by omega)⟩,
        hstep_adj iLast (by omega), w.support[kOut]'hkOut_lt, hkOut_ext, htail_reach⟩
    have hreach_B : ∀ i : ℕ, i ≤ kOut → ∀ hi : i < w.support.length,
        w.support[i]'hi ∈ B →
        Relation.ReflTransGen (wiringAdj B σ (extWiring B Target σ).1)
          (0, 0) (w.support[i]'hi) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hik hi hiB
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [walk_support_zero_gen w]
        · let S' : Finset ℕ := (Finset.range i).filter fun j ↦
            ∃ hj : j < w.support.length, w.support[j]'hj ∈ B
          have h0S' : 0 ∈ S' := by
            simp only [S', Finset.mem_filter, Finset.mem_range]
            exact ⟨hipos, hw_len, by simpa [walk_support_zero_gen w] using h0B⟩
          let j := S'.max' ⟨0, h0S'⟩
          have hjS' : j ∈ S' := Finset.max'_mem S' ⟨0, h0S'⟩
          have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjS').1
          have hj_lt : j < w.support.length := (Finset.mem_filter.mp hjS').2.1
          have hjB : w.support[j]'hj_lt ∈ B := (Finset.mem_filter.mp hjS').2.2
          have hj_reach := ih j hji (by omega) hj_lt hjB
          refine hj_reach.tail ⟨hjB, hiB, hw_open _ (List.getElem_mem hj_lt),
            hw_open _ (List.getElem_mem hi), ?_⟩
          by_cases hadj_direct : j + 1 = i
          · left
            have := hstep_adj j (by omega)
            simpa [hadj_direct] using this
          · right
            have hmid_notB : ∀ t, j < t → t < i → ∀ ht : t < w.support.length,
                w.support[t]'ht ∉ B := fun t ht1 ht2 htl hmem ↦ by
              have htS' : t ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, htl, hmem⟩
              have := Finset.le_max' S' t htS'; omega
            have hj_bdry : w.support[j]'hj_lt ∈ innerBdry B :=
              mem_innerBdry.mpr ⟨hjB, w.support[j + 1]'(by omega),
                hstep_adj j (by omega), hmid_notB (j + 1) (by omega) (by omega) (by omega)⟩
            have hadj_prev : triangularLatticeGraph.Adj (w.support[i - 1]'(by omega))
                (w.support[i]'hi) := by
              simpa [Nat.sub_add_cancel hipos] using hstep_adj (i - 1) (by omega)
            have hi_bdry : w.support[i]'hi ∈ innerBdry B :=
              mem_innerBdry.mpr ⟨hiB, w.support[i - 1]'(by omega), hadj_prev.symm,
                hmid_notB (i - 1) (by omega) (by omega) (by omega)⟩
            refine ⟨hj_bdry, hi_bdry, Or.inl ?_⟩
            simp only [extWiring, decide_eq_true_eq]
            have hmem_z : ∀ t, j + 1 ≤ t → t ≤ i - 1 → ∀ ht : t < w.support.length,
                w.support[t]'ht ∈ extZone B Target := fun t ht1 ht2 htl ↦
              Finset.mem_sdiff.mpr ⟨hle_kOut_zone t (by omega) htl,
                hmid_notB t (by omega) (by omega) htl⟩
            refine ⟨w.support[j + 1]'(by omega), hmem_z (j + 1) le_rfl (by omega) (by omega),
              w.support[i - 1]'(by omega), hmem_z (i - 1) (by omega) le_rfl (by omega),
              hstep_adj j (by omega), hadj_prev,
              hmem_z (j + 1) le_rfl (by omega) (by omega),
              hw_open _ (List.getElem_mem (by omega)), ?_⟩
            exact reflTransGen_of_chain_slice (S := openAdjIn (extZone B Target) σ)
              (a := j + 1) (b := i - 1) (by omega) (by omega) fun t ht1 ht2 ↦
                ⟨hmem_z t ht1 (by omega) (by omega), hmem_z (t + 1) (by omega) ht2 (by omega),
                  hw_open _ (List.getElem_mem (by omega)), hw_open _ (List.getElem_mem (by omega)),
                  hstep_adj t (by omega)⟩
    exact ⟨h0B, h0, ⟨w.support[iLast]'hiLast_lt, hiLast_bdry⟩, ht_mem,
      hreach_B iLast hiLast_le hiLast_lt hiLast_B⟩
  · rintro ⟨_, h0, t, ht, hr⟩
    have hreach_gen : ∀ z, Relation.ReflTransGen (wiringAdj B σ (extWiring B Target σ).1) (0, 0) z →
        (triangularLatticeGraph.siteOpenGraph σ).Reachable (0, 0) z := by
      intro z hrz
      induction hrz with
      | refl => exact Reachable.refl _
      | @tail a b _ hstep ih =>
        refine ih.trans ?_
        rcases hstep.2.2.2.2 with hadj | ⟨ha, hb, hG | hG⟩
        · exact SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
            ⟨hadj, hstep.2.2.1, hstep.2.2.2.1⟩
        · simp only [extWiring, decide_eq_true_eq] at hG
          obtain ⟨y₁, _, y₂, _, hadj1, hadj2, hopen⟩ := hG
          have hy2 := openReachIn_end_mem hopen
          exact (SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
            ⟨hadj1, hstep.2.2.1, hopen.2.1⟩).trans
            ((siteOpenGraph_reachable_of_openReachIn hopen).trans
              (SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
                ⟨hadj2, hy2.2, hstep.2.2.2.1⟩))
        · simp only [extWiring, decide_eq_true_eq] at hG
          obtain ⟨y₁, _, y₂, _, hadj1, hadj2, hopen⟩ := hG
          have hy2 := openReachIn_end_mem hopen
          exact ((SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
            ⟨hadj1, hstep.2.2.2.1, hopen.2.1⟩).trans
            ((siteOpenGraph_reachable_of_openReachIn hopen).trans
              (SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
                ⟨hadj2, hy2.2, hstep.2.2.1⟩))).symm
    have hreach_t := hreach_gen t.1 hr
    simp only [extWiring, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨y₁, _, hadj1, y₂, hy₂_ext, hopen⟩ := ht
    have ht_open : σ t.1 = true := by
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨_, _, hstep⟩
      · exact heq ▸ h0
      · exact hstep.2.2.2.1
    have hreach_y₂ : (triangularLatticeGraph.siteOpenGraph σ).Reachable (0, 0) y₂ :=
      hreach_t.trans ((SimpleGraph.Adj.reachable (G := triangularLatticeGraph.siteOpenGraph σ)
        ⟨hadj1, ht_open, hopen.2.1⟩).trans
        (siteOpenGraph_reachable_of_openReachIn hopen))
    exact ⟨y₂, (mem_triExtBdry.mp hy₂_ext).1,
      (triangularLatticeGraph.mem_siteCluster σ (0, 0) y₂).mpr ⟨h0, hreach_y₂⟩⟩

lemma dependsOnlyOn_originReachOutside (Target : Finset (ℤ × ℤ)) (h0 : (0, 0) ∈ Target) :
    DependsOnlyOn (Target ∪ triExtBdry Target) (originReachOutside Target) := by
  intro σ₁ σ₂ heq
  rw [mem_originReachOutside_iff_reachWithWiring h0 Subset.rfl,
      mem_originReachOutside_iff_reachWithWiring h0 Subset.rfl]
  have hext : extWiring Target Target σ₁ = extWiring Target Target σ₂ :=
    extWiring_eq_of_eqOn fun p hp ↦ heq p (Finset.mem_sdiff.mp hp).1
  rw [hext]
  exact dependsOnlyOn_reachWithWiring Target (extWiring Target Target σ₂) σ₁ σ₂
    fun p hp ↦ heq p (Finset.mem_union_left _ hp)

lemma measurableSet_originReachOutside (Target : Finset (ℤ × ℤ)) (h0 : (0, 0) ∈ Target) :
    MeasurableSet (originReachOutside Target) :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_originReachOutside Target h0)

/-- Augmented open adjacency inside a shell `B₂ \ B₁` using outer wiring matrix `G₂`. -/
def shellAdj (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool) (a b : ℤ × ℤ) : Prop :=
  a ∈ B₂ \ B₁ ∧ b ∈ B₂ \ B₁ ∧ σ a = true ∧ σ b = true ∧
    (triangularLatticeGraph.Adj a b ∨
      ∃ (ha : a ∈ innerBdry B₂) (hb : b ∈ innerBdry B₂),
        G₂ ⟨a, ha⟩ ⟨b, hb⟩ = true ∨ G₂ ⟨b, hb⟩ ⟨a, ha⟩ = true)

lemma shellAdj_def (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool) (a b : ℤ × ℤ) :
    shellAdj B₁ B₂ σ G₂ a b ↔
      a ∈ B₂ \ B₁ ∧ b ∈ B₂ \ B₁ ∧ σ a = true ∧ σ b = true ∧
        (triangularLatticeGraph.Adj a b ∨
          ∃ (ha : a ∈ innerBdry B₂) (hb : b ∈ innerBdry B₂),
            G₂ ⟨a, ha⟩ ⟨b, hb⟩ = true ∨ G₂ ⟨b, hb⟩ ⟨a, ha⟩ = true) := Iff.rfl

/-- Augmented open reachability inside a shell `B₂ \ B₁` using outer wiring matrix `G₂`. -/
def shellReach (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool) (x y : ℤ × ℤ) : Prop :=
  x ∈ B₂ \ B₁ ∧ σ x = true ∧ Relation.ReflTransGen (shellAdj B₁ B₂ σ G₂) x y

lemma shellReach_def (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool) (x y : ℤ × ℤ) :
    shellReach B₁ B₂ σ G₂ x y ↔
      x ∈ B₂ \ B₁ ∧ σ x = true ∧ Relation.ReflTransGen (shellAdj B₁ B₂ σ G₂) x y := Iff.rfl

lemma shellAdj_symm {B₁ B₂ : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {a b : ℤ × ℤ}
    (h : shellAdj B₁ B₂ σ G₂ a b) : shellAdj B₁ B₂ σ G₂ b a := by
  refine ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, ?_⟩
  rcases h.2.2.2.2 with hadj | ⟨ha, hb, hG⟩
  · exact Or.inl hadj.symm
  · exact Or.inr ⟨hb, ha, hG.symm⟩

lemma shellReach_end_mem {B₁ B₂ : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {x y : ℤ × ℤ}
    (h : shellReach B₁ B₂ σ G₂ x y) : y ∈ B₂ \ B₁ ∧ σ y = true := by
  rcases Relation.ReflTransGen.cases_tail h.2.2 with rfl | ⟨_, _, hstep⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨hstep.2.1, hstep.2.2.2.1⟩

lemma shellReach_symm {B₁ B₂ : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {x y : ℤ × ℤ}
    (h : shellReach B₁ B₂ σ G₂ x y) : shellReach B₁ B₂ σ G₂ y x :=
  let hy := shellReach_end_mem h
  ⟨hy.1, hy.2, reflTransGen_symm (fun _ _ ↦ shellAdj_symm) h.2.2⟩

lemma shellReach_trans {B₁ B₂ : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {x y z : ℤ × ℤ}
    (h₁ : shellReach B₁ B₂ σ G₂ x y) (h₂ : shellReach B₁ B₂ σ G₂ y z) :
    shellReach B₁ B₂ σ G₂ x z :=
  ⟨h₁.1, h₁.2.1, h₁.2.2.trans h₂.2.2⟩

lemma shellReach_of_openReachIn {B₁ B₂ : Finset (ℤ × ℤ)} {σ : (ℤ × ℤ) → Bool}
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {S : Finset (ℤ × ℤ)}
    (hsub : S ⊆ B₂ \ B₁) {x y : ℤ × ℤ} (h : openReachIn S σ x y) :
    shellReach B₁ B₂ σ G₂ x y :=
  ⟨hsub h.1, h.2.1, reflTransGen_mono
    (fun _ _ hs ↦ ⟨hsub hs.1, hsub hs.2.1, hs.2.2.1, hs.2.2.2.1, Or.inl hs.2.2.2.2⟩) h.2.2⟩

lemma shellReach_of_eqOn {B₁ B₂ : Finset (ℤ × ℤ)} {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (heq : ∀ p ∈ B₂ \ B₁, σ₁ p = σ₂ p)
    {G₂ : ↥(innerBdry B₂) → ↥(innerBdry B₂) → Bool} {x y : ℤ × ℤ} :
    shellReach B₁ B₂ σ₁ G₂ x y ↔ shellReach B₁ B₂ σ₂ G₂ x y := by
  have hadj : ∀ a b, shellAdj B₁ B₂ σ₁ G₂ a b ↔ shellAdj B₁ B₂ σ₂ G₂ a b := fun a b ↦ by
    constructor <;> rintro ⟨ha, hb, h1, h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).symm.trans h1, (heq b hb).symm.trans h2, h3⟩
    · exact ⟨ha, hb, (heq a ha).trans h1, (heq b hb).trans h2, h3⟩
  constructor <;> rintro ⟨hx, hσ, hr⟩
  · exact ⟨hx, (heq x hx).symm.trans hσ, reflTransGen_mono (fun a b h ↦ (hadj a b).mp h) hr⟩
  · exact ⟨hx, (heq x hx).trans hσ, reflTransGen_mono (fun a b h ↦ (hadj a b).mpr h) hr⟩

/-- Inward composition of a wiring state `M₂` on `B₂` across the shell `B₂ \ B₁` to produce a
wiring state on `B₁`. -/
def composeWiring (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (M₂ : WiringState B₂) : WiringState B₁ := by
  classical
  exact
    (fun u v ↦ decide (∃ y₁ ∈ B₂ \ B₁, ∃ y₂ ∈ B₂ \ B₁,
      triangularLatticeGraph.Adj u.1 y₁ ∧ triangularLatticeGraph.Adj y₂ v.1 ∧
      shellReach B₁ B₂ σ M₂.1 y₁ y₂),
     Finset.univ.filter fun u ↦
      ∃ y₁ ∈ B₂ \ B₁, triangularLatticeGraph.Adj u.1 y₁ ∧
        ∃ t ∈ M₂.2, shellReach B₁ B₂ σ M₂.1 y₁ t.1)

lemma composeWiring_fst_eq_true (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (M₂ : WiringState B₂) (u v : ↥(innerBdry B₁)) :
    (composeWiring B₁ B₂ σ M₂).1 u v = true ↔
      ∃ y₁ ∈ B₂ \ B₁, ∃ y₂ ∈ B₂ \ B₁,
        triangularLatticeGraph.Adj u.1 y₁ ∧ triangularLatticeGraph.Adj y₂ v.1 ∧
        shellReach B₁ B₂ σ M₂.1 y₁ y₂ := by
  classical simp [composeWiring]

lemma mem_composeWiring_snd (B₁ B₂ : Finset (ℤ × ℤ)) (σ : (ℤ × ℤ) → Bool)
    (M₂ : WiringState B₂) (u : ↥(innerBdry B₁)) :
    u ∈ (composeWiring B₁ B₂ σ M₂).2 ↔
      ∃ y₁ ∈ B₂ \ B₁, triangularLatticeGraph.Adj u.1 y₁ ∧
        ∃ t ∈ M₂.2, shellReach B₁ B₂ σ M₂.1 y₁ t.1 := by
  classical simp [composeWiring]

lemma composeWiring_eq_of_eqOn {B₁ B₂ : Finset (ℤ × ℤ)} {σ₁ σ₂ : (ℤ × ℤ) → Bool}
    (heq : ∀ p ∈ B₂ \ B₁, σ₁ p = σ₂ p) (M₂ : WiringState B₂) :
    composeWiring B₁ B₂ σ₁ M₂ = composeWiring B₁ B₂ σ₂ M₂ := by
  classical
  have hr : ∀ y₁ y₂, shellReach B₁ B₂ σ₁ M₂.1 y₁ y₂ ↔ shellReach B₁ B₂ σ₂ M₂.1 y₁ y₂ :=
    fun y₁ y₂ ↦ shellReach_of_eqOn heq
  ext u v
  · simp [composeWiring, hr]
  · simp [composeWiring, hr]

lemma dependsOnlyOn_composeWiring_eq (B₁ B₂ : Finset (ℤ × ℤ))
    (M₂ : WiringState B₂) (M₁ : WiringState B₁) :
    DependsOnlyOn (B₂ \ B₁) {σ | composeWiring B₁ B₂ σ M₂ = M₁} := by
  intro σ₁ σ₂ heq
  simp only [Set.mem_ofPred_eq, composeWiring_eq_of_eqOn heq M₂]

lemma measurableSet_composeWiring_eq (B₁ B₂ : Finset (ℤ × ℤ))
    (M₂ : WiringState B₂) (M₁ : WiringState B₁) :
    MeasurableSet {σ | composeWiring B₁ B₂ σ M₂ = M₁} :=
  measurableSet_of_dependsOnlyOn (dependsOnlyOn_composeWiring_eq B₁ B₂ M₂ M₁)

/-- **Exact composition law**: for `B₁ ⊆ B₂ ⊆ Target` with `triExtBdry B₁ ⊆ B₂`,
`composeWiring B₁ B₂ σ (extWiring B₂ Target σ) = extWiring B₁ Target σ`. -/
theorem composeWiring_extWiring {B₁ B₂ Target : Finset (ℤ × ℤ)}
    (h12 : B₁ ⊆ B₂) (h2T : B₂ ⊆ Target) (hsep : triExtBdry B₁ ⊆ B₂) (σ : (ℤ × ℤ) → Bool) :
    composeWiring B₁ B₂ σ (extWiring B₂ Target σ) = extWiring B₁ Target σ := by
  classical
  have hshell_iff : ∀ {y₁ y₂ : ℤ × ℤ}, y₁ ∈ B₂ \ B₁ → y₂ ∈ B₂ \ B₁ →
      (shellReach B₁ B₂ σ (extWiring B₂ Target σ).1 y₁ y₂ ↔
        openReachIn (extZone B₁ Target) σ y₁ y₂) := by
    intro y₁ y₂ hy₁ hy₂
    constructor
    · rintro ⟨_, hσ1, hr⟩
      have hy₁Z : y₁ ∈ extZone B₁ Target :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hy₁).1),
          (Finset.mem_sdiff.mp hy₁).2⟩
      refine ⟨hy₁Z, hσ1, ?_⟩
      clear hy₂
      induction hr with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        have haZ : a ∈ extZone B₁ Target :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hstep.1).1),
            (Finset.mem_sdiff.mp hstep.1).2⟩
        have hbZ : b ∈ extZone B₁ Target :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hstep.2.1).1),
            (Finset.mem_sdiff.mp hstep.2.1).2⟩
        have hZ21 : extZone B₂ Target ⊆ extZone B₁ Target :=
          Finset.sdiff_subset_sdiff Subset.rfl h12
        rcases hstep.2.2.2.2 with hadj | ⟨ha, hb, hG | hG⟩
        · exact ih.tail ⟨haZ, hbZ, hstep.2.2.1, hstep.2.2.2.1, hadj⟩
        · simp only [extWiring, decide_eq_true_eq] at hG
          obtain ⟨z₁, hz₁, z₂, hz₂, hadj1, hadj2, hopen⟩ := hG
          have hz₂_end := openReachIn_end_mem hopen
          exact ((ih.tail ⟨haZ, hZ21 hz₁, hstep.2.2.1, hopen.2.1, hadj1⟩).trans
            (openReachIn_mono hZ21 hopen).2.2).tail
            ⟨hZ21 hz₂, hbZ, hz₂_end.2, hstep.2.2.2.1, hadj2⟩
        · simp only [extWiring, decide_eq_true_eq] at hG
          obtain ⟨z₁, hz₁, z₂, hz₂, hadj1, hadj2, hopen⟩ := hG
          have hopen' := openReachIn_symm hopen
          have hz₁_end := openReachIn_end_mem hopen'
          exact ((ih.tail ⟨haZ, hZ21 hz₂, hstep.2.2.1, hopen'.2.1, hadj2.symm⟩).trans
            (openReachIn_mono hZ21 hopen').2.2).tail
            ⟨hZ21 hz₁, hbZ, hz₁_end.2, hstep.2.2.2.1, hadj1.symm⟩
    · rintro ⟨_, hσ1, hr⟩
      obtain ⟨L, hne, h0, hlast, hstep⟩ := reflTransGen_iff_exists_isChain.mp hr
      have hlen : 0 < L.length := List.length_pos_iff.mpr hne
      have hL_open : ∀ i (hi : i < L.length), L[i]'hi ∈ extZone B₁ Target ∧ σ (L[i]'hi) = true := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [h0]
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hy₁).1),
            (Finset.mem_sdiff.mp hy₁).2⟩, hσ1⟩
        · have hs := hstep (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          exact ⟨by simpa [hidx] using hs.2.1, by simpa [hidx] using hs.2.2.2.1⟩
      have hreach_i : ∀ i : ℕ, ∀ hi : i < L.length, L[i]'hi ∈ B₂ \ B₁ →
          Relation.ReflTransGen (shellAdj B₁ B₂ σ (extWiring B₂ Target σ).1) y₁ (L[i]'hi) := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hi hiA
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [h0]
          · let S' : Finset ℕ := (Finset.range i).filter fun j ↦
              ∃ hj : j < L.length, L[j]'hj ∈ B₂ \ B₁
            have h0S' : 0 ∈ S' := by
              simp only [S', Finset.mem_filter, Finset.mem_range]
              exact ⟨hipos, hlen, by rwa [h0]⟩
            let j := S'.max' ⟨0, h0S'⟩
            have hjS' : j ∈ S' := Finset.max'_mem S' ⟨0, h0S'⟩
            have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjS').1
            have hj_lt : j < L.length := (Finset.mem_filter.mp hjS').2.1
            have hjA : L[j]'hj_lt ∈ B₂ \ B₁ := (Finset.mem_filter.mp hjS').2.2
            refine (ih j hji hj_lt hjA).tail ⟨hjA, hiA, (hL_open j hj_lt).2, (hL_open i hi).2, ?_⟩
            by_cases hnext : j + 1 = i
            · left
              simpa [hnext] using (hstep j (by omega)).2.2.2.2
            · right
              have hmid_notB2 : ∀ t, j < t → t < i → ∀ ht : t < L.length, L[t]'ht ∉ B₂ := by
                intro t ht1 ht2 htl hB2
                have htA : L[t]'htl ∈ B₂ \ B₁ :=
                  Finset.mem_sdiff.mpr ⟨hB2, (Finset.mem_sdiff.mp (hL_open t htl).1).2⟩
                have htS' : t ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, htl, htA⟩
                have := Finset.le_max' S' t htS'; omega
              have hj_bdry : L[j]'hj_lt ∈ innerBdry B₂ :=
                mem_innerBdry.mpr ⟨(Finset.mem_sdiff.mp hjA).1, L[j + 1]'(by omega),
                  (hstep j (by omega)).2.2.2.2, hmid_notB2 (j + 1) (by omega) (by omega) (by omega)⟩
              have hadj_prev : triangularLatticeGraph.Adj (L[i - 1]'(by omega)) (L[i]'hi) := by
                simpa [Nat.sub_add_cancel hipos] using (hstep (i - 1) (by omega)).2.2.2.2
              have hi_bdry : L[i]'hi ∈ innerBdry B₂ :=
                mem_innerBdry.mpr ⟨(Finset.mem_sdiff.mp hiA).1, L[i - 1]'(by omega),
                  hadj_prev.symm, hmid_notB2 (i - 1) (by omega) (by omega) (by omega)⟩
              refine ⟨hj_bdry, hi_bdry, Or.inl ?_⟩
              simp only [extWiring, decide_eq_true_eq]
              have hmid_Z2 : ∀ t, j + 1 ≤ t → t ≤ i - 1 → ∀ ht : t < L.length,
                  L[t]'ht ∈ extZone B₂ Target := fun t ht1 ht2 htl ↦
                Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hL_open t htl).1).1,
                  hmid_notB2 t (by omega) (by omega) htl⟩
              refine ⟨L[j + 1]'(by omega), hmid_Z2 (j + 1) le_rfl (by omega) (by omega),
                L[i - 1]'(by omega), hmid_Z2 (i - 1) (by omega) le_rfl (by omega),
                (hstep j (by omega)).2.2.2.2, hadj_prev,
                hmid_Z2 (j + 1) le_rfl (by omega) (by omega), (hL_open (j + 1) (by omega)).2, ?_⟩
              exact reflTransGen_of_chain_slice (S := openAdjIn (extZone B₂ Target) σ)
                (a := j + 1) (b := i - 1) (by omega) (by omega) fun t ht1 ht2 ↦
                  ⟨hmid_Z2 t ht1 (by omega) (by omega), hmid_Z2 (t + 1) (by omega) ht2 (by omega),
                    (hL_open t (by omega)).2, (hL_open (t + 1) (by omega)).2,
                    (hstep t (by omega)).2.2.2.2⟩
      exact ⟨hy₁, hσ1,
        by simpa [hlast] using hreach_i (L.length - 1) (by omega) (by simpa [hlast] using hy₂)⟩
  have hadj_in_shell : ∀ (u : ↥(innerBdry B₁)) (y : ℤ × ℤ),
      triangularLatticeGraph.Adj u.1 y → y ∉ B₁ → y ∈ B₂ \ B₁ := fun u y hadj hy ↦
    Finset.mem_sdiff.mpr ⟨hsep (mem_triExtBdry.mpr ⟨hy, u.1, (mem_innerBdry.mp u.2).1, hadj⟩), hy⟩
  ext u v
  · conv_lhs => unfold composeWiring
    conv_rhs => unfold extWiring
    dsimp only
    rw [decide_eq_decide]
    constructor
    · rintro ⟨y₁, hy₁, y₂, hy₂, hadj1, hadj2, hr⟩
      refine ⟨y₁, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hy₁).1),
          (Finset.mem_sdiff.mp hy₁).2⟩,
        y₂, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (h2T (Finset.mem_sdiff.mp hy₂).1),
          (Finset.mem_sdiff.mp hy₂).2⟩, hadj1, hadj2, (hshell_iff hy₁ hy₂).mp hr⟩
    · rintro ⟨y₁, hy₁, y₂, hy₂, hadj1, hadj2, hr⟩
      have hy₁A : y₁ ∈ B₂ \ B₁ := hadj_in_shell u y₁ hadj1 (Finset.mem_sdiff.mp hy₁).2
      have hy₂A : y₂ ∈ B₂ \ B₁ := hadj_in_shell v y₂ hadj2.symm (Finset.mem_sdiff.mp hy₂).2
      exact ⟨y₁, hy₁A, y₂, hy₂A, hadj1, hadj2, (hshell_iff hy₁A hy₂A).mpr hr⟩
  · simp only [composeWiring, extWiring, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y₁, hy₁, hadj1, t, ht, hr⟩
      obtain ⟨z₁, hz₁, hadj_t, y₂, hy₂_ext, hopen2⟩ := ht
      have htA : t.1 ∈ B₂ \ B₁ :=
        Finset.mem_sdiff.mpr ⟨(mem_innerBdry.mp t.2).1, fun htB₁ ↦ by
          obtain ⟨_, w, hadjw, hwNot⟩ := mem_innerBdry.mp t.2
          by_cases hwB₁ : w ∈ B₁
          · exact hwNot (h12 hwB₁)
          · exact hwNot (hsep (mem_triExtBdry.mpr ⟨hwB₁, t.1, htB₁, hadjw⟩))⟩
      have hopen1 := (hshell_iff hy₁ htA).mp hr
      have ht_end := openReachIn_end_mem hopen1
      have hZ21 : extZone B₂ Target ⊆ extZone B₁ Target :=
        Finset.sdiff_subset_sdiff Subset.rfl h12
      refine ⟨y₁, hopen1.1, hadj1, y₂, hy₂_ext,
        ⟨hopen1.1, hopen1.2.1, (hopen1.2.2.tail
          ⟨ht_end.1, hZ21 hz₁, ht_end.2, hopen2.2.1, hadj_t⟩).trans
          (openReachIn_mono hZ21 hopen2).2.2⟩⟩
    · rintro ⟨y₁, hy₁, hadj1, y₂, hy₂_ext, hopen⟩
      have hy₁A : y₁ ∈ B₂ \ B₁ := hadj_in_shell u y₁ hadj1 (Finset.mem_sdiff.mp hy₁).2
      obtain ⟨L, hne, h0, hlast, hstep⟩ := reflTransGen_iff_exists_isChain.mp hopen.2.2
      have hlen : 0 < L.length := List.length_pos_iff.mpr hne
      have hL_open : ∀ i (hi : i < L.length), L[i]'hi ∈ extZone B₁ Target ∧ σ (L[i]'hi) = true := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · exact ⟨by rwa [h0], by simpa [h0] using hopen.2.1⟩
        · have hs := hstep (i - 1) (by omega)
          have hidx : i - 1 + 1 = i := by omega
          exact ⟨by simpa [hidx] using hs.2.1, by simpa [hidx] using hs.2.2.2.1⟩
      let S : Finset ℕ := (Finset.range L.length).filter fun i ↦
        ∃ hi : i < L.length, L[i]'hi ∈ B₂ \ B₁
      have h0S : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨hlen, hlen, by rwa [h0]⟩
      let iLast := S.max' ⟨0, h0S⟩
      have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hiLast_lt : iLast < L.length := (Finset.mem_filter.mp hiLast_S).2.1
      have hiLast_A : L[iLast]'hiLast_lt ∈ B₂ \ B₁ := (Finset.mem_filter.mp hiLast_S).2.2
      have hiLast_lt_end : iLast + 1 < L.length := by
        by_contra hge
        have heq : iLast = L.length - 1 := by omega
        have : L[iLast]'hiLast_lt = y₂ := by simp [heq, hlast]
        rw [this] at hiLast_A
        exact (mem_triExtBdry.mp hy₂_ext).1 (h2T (Finset.mem_sdiff.mp hiLast_A).1)
      have hafter_notB2 : ∀ i, iLast < i → ∀ hi : i < L.length, L[i]'hi ∉ B₂ := by
        intro i hi1 hil hB2
        have hiA : L[i]'hil ∈ B₂ \ B₁ :=
          Finset.mem_sdiff.mpr ⟨hB2, (Finset.mem_sdiff.mp (hL_open i hil).1).2⟩
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hil, hiA⟩
        have := Finset.le_max' S i hiS; omega
      have hiLast_bdry : L[iLast]'hiLast_lt ∈ innerBdry B₂ :=
        mem_innerBdry.mpr ⟨(Finset.mem_sdiff.mp hiLast_A).1, L[iLast + 1]'hiLast_lt_end,
          (hstep iLast hiLast_lt_end).2.2.2.2, hafter_notB2 (iLast + 1) (by omega) hiLast_lt_end⟩
      have hpre : openReachIn (extZone B₁ Target) σ y₁ (L[iLast]'hiLast_lt) := by
        refine ⟨hy₁, hopen.2.1, ?_⟩
        have h := reflTransGen_of_chain_slice (S := openAdjIn (extZone B₁ Target) σ)
          (a := 0) (b := iLast) (Nat.zero_le _) hiLast_lt fun i _ hi ↦ hstep i (by omega)
        rwa [h0] at h
      have htail : openReachIn (extZone B₂ Target) σ (L[iLast + 1]'hiLast_lt_end) y₂ := by
        have hmem2 : ∀ i, iLast + 1 ≤ i → ∀ hi : i < L.length, L[i]'hi ∈ extZone B₂ Target :=
          fun i hi1 hil ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hL_open i hil).1).1,
            hafter_notB2 i (by omega) hil⟩
        refine ⟨hmem2 (iLast + 1) le_rfl hiLast_lt_end, (hL_open (iLast + 1) hiLast_lt_end).2, ?_⟩
        have h := reflTransGen_of_chain_slice (S := openAdjIn (extZone B₂ Target) σ)
          (a := iLast + 1) (b := L.length - 1) (by omega) (by omega) fun i hi1 hi2 ↦
            ⟨hmem2 i hi1 (by omega), hmem2 (i + 1) (by omega) (by omega),
              (hL_open i (by omega)).2, (hL_open (i + 1) (by omega)).2,
              (hstep i (by omega)).2.2.2.2⟩
        rwa [hlast] at h
      refine ⟨y₁, hy₁A, hadj1, ⟨L[iLast]'hiLast_lt, hiLast_bdry⟩, ?_,
        (hshell_iff hy₁A hiLast_A).mpr hpre⟩
      exact ⟨L[iLast + 1]'hiLast_lt_end, htail.1, (hstep iLast hiLast_lt_end).2.2.2.2,
        y₂, hy₂_ext, htail⟩

/-- **Exact reachability equivalence across shells**: for `(0, 0) ∈ B₁ ⊆ B₂` with
`triExtBdry B₁ ⊆ B₂` and any `M₂ : WiringState B₂`,
`σ ∈ reachWithWiring B₂ M₂ ↔ σ ∈ reachWithWiring B₁ (composeWiring B₁ B₂ σ M₂)`. -/
theorem mem_reachWithWiring_iff_composeWiring {B₁ B₂ : Finset (ℤ × ℤ)}
    (h0B₁ : (0, 0) ∈ B₁) (h12 : B₁ ⊆ B₂) (hsep : triExtBdry B₁ ⊆ B₂)
    (σ : (ℤ × ℤ) → Bool) (M₂ : WiringState B₂) :
    σ ∈ reachWithWiring B₂ M₂ ↔ σ ∈ reachWithWiring B₁ (composeWiring B₁ B₂ σ M₂) := by
  classical
  have hinner2_not1 : ∀ u ∈ innerBdry B₂, u ∉ B₁ := fun u hu huB₁ ↦ by
    obtain ⟨_, y, hadj, hyNot⟩ := mem_innerBdry.mp hu
    by_cases hyB₁ : y ∈ B₁
    · exact hyNot (h12 hyB₁)
    · exact hyNot (hsep (mem_triExtBdry.mpr ⟨hyB₁, u, huB₁, hadj⟩))
  have hshell_to_wiring : ∀ {x y : ℤ × ℤ}, shellReach B₁ B₂ σ M₂.1 x y →
      Relation.ReflTransGen (wiringAdj B₂ σ M₂.1) x y := fun h ↦
    reflTransGen_mono
      (fun _ _ hs ↦ ⟨(Finset.mem_sdiff.mp hs.1).1, (Finset.mem_sdiff.mp hs.2.1).1, hs.2.2⟩) h.2.2
  constructor
  · rintro ⟨_, h0, t, ht, hr⟩
    obtain ⟨L, hne, h0L, hlastL, hstep⟩ := reflTransGen_iff_exists_isChain.mp hr
    have hlen : 0 < L.length := List.length_pos_iff.mpr hne
    have hL_open : ∀ i (hi : i < L.length), L[i]'hi ∈ B₂ ∧ σ (L[i]'hi) = true := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact ⟨h12 (by rwa [h0L]), by rwa [h0L]⟩
      · have hs := hstep (i - 1) (by omega)
        have hidx : i - 1 + 1 = i := by omega
        exact ⟨by simpa [hidx] using hs.2.1, by simpa [hidx] using hs.2.2.2.1⟩
    let S : Finset ℕ := (Finset.range L.length).filter fun i ↦
      ∃ hi : i < L.length, L[i]'hi ∈ B₁
    have h0S : 0 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlen, hlen, by rwa [h0L]⟩
    let iLast := S.max' ⟨0, h0S⟩
    have hiLast_S : iLast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hiLast_lt : iLast < L.length := (Finset.mem_filter.mp hiLast_S).2.1
    have hiLast_B1 : L[iLast]'hiLast_lt ∈ B₁ := (Finset.mem_filter.mp hiLast_S).2.2
    have hiLast_lt_end : iLast + 1 < L.length := by
      by_contra hge
      have heq : iLast = L.length - 1 := by omega
      have : L[iLast]'hiLast_lt = t.1 := by simp [heq, hlastL]
      rw [this] at hiLast_B1
      exact hinner2_not1 t.1 t.2 hiLast_B1
    have hafter_notB1 : ∀ i, iLast < i → ∀ hi : i < L.length, L[i]'hi ∉ B₁ := fun i hi1 hil hB1 ↦ by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hil, hil, hB1⟩
      have := Finset.le_max' S i hiS; omega
    have hstep_adj_of_B1 : ∀ i (hi : i + 1 < L.length),
        (L[i]'(by omega) ∈ B₁ ∨ L[i + 1]'hi ∈ B₁) →
        triangularLatticeGraph.Adj (L[i]'(by omega)) (L[i + 1]'hi) := fun i hi h1 ↦ by
      rcases (hstep i hi).2.2.2.2 with hadj | ⟨ha, hb, _⟩
      · exact hadj
      · rcases h1 with ha1 | hb1
        · exact (hinner2_not1 _ ha ha1).elim
        · exact (hinner2_not1 _ hb hb1).elim
    have hiLast_bdry : L[iLast]'hiLast_lt ∈ innerBdry B₁ :=
      mem_innerBdry.mpr ⟨hiLast_B1, L[iLast + 1]'hiLast_lt_end,
        hstep_adj_of_B1 iLast hiLast_lt_end (Or.inl hiLast_B1),
        hafter_notB1 (iLast + 1) (by omega) hiLast_lt_end⟩
    have htail_shell : shellReach B₁ B₂ σ M₂.1 (L[iLast + 1]'hiLast_lt_end) t.1 := by
      have hmemA : ∀ i, iLast + 1 ≤ i → ∀ hi : i < L.length, L[i]'hi ∈ B₂ \ B₁ := fun i hi1 hil ↦
        Finset.mem_sdiff.mpr ⟨(hL_open i hil).1, hafter_notB1 i (by omega) hil⟩
      refine ⟨hmemA (iLast + 1) le_rfl hiLast_lt_end, (hL_open (iLast + 1) hiLast_lt_end).2, ?_⟩
      have h := reflTransGen_of_chain_slice (S := shellAdj B₁ B₂ σ M₂.1)
        (a := iLast + 1) (b := L.length - 1) (by omega) (by omega) fun i hi1 hi2 ↦
          ⟨hmemA i hi1 (by omega), hmemA (i + 1) (by omega) (by omega), (hstep i (by omega)).2.2⟩
      rwa [hlastL] at h
    have ht1_mem : (⟨L[iLast]'hiLast_lt, hiLast_bdry⟩ : ↥(innerBdry B₁)) ∈
        (composeWiring B₁ B₂ σ M₂).2 := by
      simp only [composeWiring, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨L[iLast + 1]'hiLast_lt_end, htail_shell.1,
        hstep_adj_of_B1 iLast hiLast_lt_end (Or.inl hiLast_B1), t, ht, htail_shell⟩
    have hreach_i : ∀ i : ℕ, ∀ hi : i < L.length, L[i]'hi ∈ B₁ →
        Relation.ReflTransGen (wiringAdj B₁ σ (composeWiring B₁ B₂ σ M₂).1) (0, 0) (L[i]'hi) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi hiB1
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [h0L]
        · let S' : Finset ℕ := (Finset.range i).filter fun j ↦
            ∃ hj : j < L.length, L[j]'hj ∈ B₁
          have h0S' : 0 ∈ S' := by
            simp only [S', Finset.mem_filter, Finset.mem_range]
            exact ⟨hipos, hlen, by rwa [h0L]⟩
          let j := S'.max' ⟨0, h0S'⟩
          have hjS' : j ∈ S' := Finset.max'_mem S' ⟨0, h0S'⟩
          have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hjS').1
          have hj_lt : j < L.length := (Finset.mem_filter.mp hjS').2.1
          have hjB1 : L[j]'hj_lt ∈ B₁ := (Finset.mem_filter.mp hjS').2.2
          refine (ih j hji hj_lt hjB1).tail ⟨hjB1, hiB1, (hL_open j hj_lt).2, (hL_open i hi).2, ?_⟩
          by_cases hnext : j + 1 = i
          · left
            simpa [hnext] using hstep_adj_of_B1 j (by omega) (Or.inl hjB1)
          · right
            have hmid_notB1 : ∀ k, j < k → k < i → ∀ hk : k < L.length, L[k]'hk ∉ B₁ :=
              fun k hk1 hk2 hkl hB1 ↦ by
                have hkS' : k ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2, hkl, hB1⟩
                have := Finset.le_max' S' k hkS'; omega
            have hj_bdry : L[j]'hj_lt ∈ innerBdry B₁ :=
              mem_innerBdry.mpr ⟨hjB1, L[j + 1]'(by omega),
                hstep_adj_of_B1 j (by omega) (Or.inl hjB1),
                hmid_notB1 (j + 1) (by omega) (by omega) (by omega)⟩
            have hadj_prev : triangularLatticeGraph.Adj (L[i - 1]'(by omega)) (L[i]'hi) := by
              simpa [Nat.sub_add_cancel hipos] using hstep_adj_of_B1 (i - 1) (by omega)
                (Or.inr (by simpa [Nat.sub_add_cancel hipos] using hiB1))
            have hi_bdry : L[i]'hi ∈ innerBdry B₁ :=
              mem_innerBdry.mpr ⟨hiB1, L[i - 1]'(by omega), hadj_prev.symm,
                hmid_notB1 (i - 1) (by omega) (by omega) (by omega)⟩
            refine ⟨hj_bdry, hi_bdry, Or.inl ?_⟩
            simp only [composeWiring, decide_eq_true_eq]
            have hmemA : ∀ k, j + 1 ≤ k → k ≤ i - 1 → ∀ hk : k < L.length, L[k]'hk ∈ B₂ \ B₁ :=
              fun k hk1 hk2 hkl ↦ Finset.mem_sdiff.mpr
                ⟨(hL_open k hkl).1, hmid_notB1 k (by omega) (by omega) hkl⟩
            refine ⟨L[j + 1]'(by omega), hmemA (j + 1) le_rfl (by omega) (by omega),
              L[i - 1]'(by omega), hmemA (i - 1) (by omega) le_rfl (by omega),
              hstep_adj_of_B1 j (by omega) (Or.inl hjB1), hadj_prev,
              hmemA (j + 1) le_rfl (by omega) (by omega), (hL_open (j + 1) (by omega)).2, ?_⟩
            exact reflTransGen_of_chain_slice (S := shellAdj B₁ B₂ σ M₂.1)
              (a := j + 1) (b := i - 1) (by omega) (by omega) fun k hk1 hk2 ↦
                ⟨hmemA k hk1 (by omega) (by omega), hmemA (k + 1) (by omega) hk2 (by omega),
                  (hstep k (by omega)).2.2⟩
    exact ⟨h0B₁, h0, ⟨L[iLast]'hiLast_lt, hiLast_bdry⟩, ht1_mem,
      hreach_i iLast hiLast_lt hiLast_B1⟩
  · rintro ⟨_, h0, t₁, ht₁, hr⟩
    have hreach_gen : ∀ z,
        Relation.ReflTransGen (wiringAdj B₁ σ (composeWiring B₁ B₂ σ M₂).1) (0, 0) z →
        Relation.ReflTransGen (wiringAdj B₂ σ M₂.1) (0, 0) z := by
      intro z hrz
      induction hrz with
      | refl => exact .refl
      | @tail a b _ hstep ih =>
        rcases hstep.2.2.2.2 with hadj | ⟨ha, hb, hG | hG⟩
        · exact ih.tail ⟨h12 hstep.1, h12 hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, Or.inl hadj⟩
        · simp only [composeWiring, decide_eq_true_eq] at hG
          obtain ⟨y₁, hy₁, y₂, hy₂, hadj1, hadj2, hsh⟩ := hG
          have hy₂_end := shellReach_end_mem hsh
          exact ((ih.tail ⟨h12 hstep.1, (Finset.mem_sdiff.mp hy₁).1,
            hstep.2.2.1, hsh.2.1, Or.inl hadj1⟩).trans (hshell_to_wiring hsh)).tail
            ⟨(Finset.mem_sdiff.mp hy₂).1, h12 hstep.2.1, hy₂_end.2, hstep.2.2.2.1, Or.inl hadj2⟩
        · simp only [composeWiring, decide_eq_true_eq] at hG
          obtain ⟨y₁, hy₁, y₂, hy₂, hadj1, hadj2, hsh⟩ := hG
          have hy₂_end := shellReach_end_mem hsh
          have hsh_symm := shellReach_symm hsh
          exact ((ih.tail ⟨h12 hstep.1, (Finset.mem_sdiff.mp hy₂).1,
            hstep.2.2.1, hy₂_end.2, Or.inl hadj2.symm⟩).trans (hshell_to_wiring hsh_symm)).tail
            ⟨(Finset.mem_sdiff.mp hy₁).1, h12 hstep.2.1, hsh.2.1, hstep.2.2.2.1, Or.inl hadj1.symm⟩
    have hreach_t1 := hreach_gen t₁.1 hr
    simp only [composeWiring, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁
    obtain ⟨y₁, hy₁, hadj1, t₂, ht₂, hsh⟩ := ht₁
    have ht1_open : σ t₁.1 = true := by
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨_, _, hstep⟩
      · exact heq ▸ h0
      · exact hstep.2.2.2.1
    exact ⟨h12 h0B₁, h0, t₂, ht₂,
      (hreach_t1.tail ⟨h12 (mem_innerBdry.mp t₁.2).1, (Finset.mem_sdiff.mp hy₁).1,
        ht1_open, hsh.2.1, Or.inl hadj1⟩).trans (hshell_to_wiring hsh)⟩

end BoundaryWiring

end PaperLib

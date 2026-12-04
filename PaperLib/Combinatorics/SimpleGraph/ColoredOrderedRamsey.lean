module

public import PaperLib.Combinatorics.SimpleGraph.ColoredOrderedGraph

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Sort

/-!
# Structural Ramsey Theorems Forbidding Colored Cliques in Ordered Graphs

This module proves forbidden-clique structural Ramsey theorems for `c`-colored linearly ordered
graphs under standard Lean axioms, building on `PaperLib.SimpleGraph.ColoredOrderedGraph`:

- `PaperLib.SimpleGraph.exists_orderedColoredCliqueFree_ramsey_of_isIrreducible` and
  `PaperLib.SimpleGraph.exists_cliqueFree_coloredOrderedGraph_ramsey_of_isIrreducible`:
  Nešetřil–Rödl theorem for arbitrary irreducible patterns `A` forbidding arbitrary colored
  cliques `Forb` (or `K_n`-free graphs), via a categorical-product Partite Lemma and Hales–Jewett.
- `PaperLib.SimpleGraph.exists_orderedColoredCliqueFree_ramsey_of_card_le_two` and
  `PaperLib.SimpleGraph.exists_cliqueFree_coloredOrderedGraph_ramsey_of_card_le_two`:
  Nešetřil–Rödl theorem for patterns `A` with `Fintype.card A ≤ 2` forbidding arbitrary colored
  cliques `Forb` (or `K_n`-free graphs), via filtering the relational Partite Lemma.
- `PaperLib.SimpleGraph.exists_adjoinEdgeCliqueFree_ramsey_of_card_le_two`:
  corollary for `4`-colored linearly ordered graphs whose edge-adjoined extension
  `adjoinEdgeGraph` is `K_n`-free (`n ≥ 3`).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph _root_.FirstOrder _root_.FirstOrder.Language
  _root_.FirstOrder.Language.Structure PaperLib.FirstOrder.Language

/-! ### 1. Partite Construction Infrastructure -/

section PartiteConstruction

private lemma fun_fin1_eq {α : Type*} (x : Fin 1 → α) : x = ![x 0] :=
  funext fun i ↦ by fin_cases i; rfl

private lemma fun_fin2_eq {α : Type*} (x : Fin 2 → α) : x = ![x 0, x 1] :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma map_rel_unary {c : ℕ} {M N : Type*}
    [(coloredOrderedGraphLang c).Structure M] [(coloredOrderedGraphLang c).Structure N]
    (f : M ↪[coloredOrderedGraphLang c] N) (k : Fin c) (x : M) :
    RelMap (coloredOrderedGraphCol c k) ![f x] ↔ RelMap (coloredOrderedGraphCol c k) ![x] := by
  have hc : f ∘ ![x] = ![f x] := funext fun i ↦ by fin_cases i; rfl
  rw [← hc]; exact f.map_rel (coloredOrderedGraphCol c k) ![x]

private lemma map_rel_pair {c : ℕ} {M N : Type*}
    [(coloredOrderedGraphLang c).Structure M] [(coloredOrderedGraphLang c).Structure N]
    (f : M ↪[coloredOrderedGraphLang c] N) (R : (coloredOrderedGraphLang c).Relations 2)
    (x y : M) : RelMap R ![f x, f y] ↔ RelMap R ![x, y] := by
  have hc : f ∘ ![x, y] = ![f x, f y] := funext fun i ↦ by fin_cases i <;> rfl
  rw [← hc]; exact f.map_rel R ![x, y]

private structure PartiteInv {c : ℕ} (Forb : (k : ℕ) → (Fin k → Fin c) → Prop)
    {T : Type*} (ltT : T → T → Prop) {P : Type} [(coloredOrderedGraphLang c).Structure P]
    (π : P → T) : Prop where
  hlt : ∀ u v : P, RelMap (coloredOrderedGraphLt c) ![u, v] → ltT (π u) (π v)
  hirrefl : ∀ u : P, ¬ RelMap (coloredOrderedGraphAdj c) ![u, u]
  hsymm : ∀ u v : P, RelMap (coloredOrderedGraphAdj c) ![u, v] →
    RelMap (coloredOrderedGraphAdj c) ![v, u]
  hadj_lt : ∀ u v : P, RelMap (coloredOrderedGraphAdj c) ![u, v] →
    RelMap (coloredOrderedGraphLt c) ![u, v] ∨ RelMap (coloredOrderedGraphLt c) ![v, u]
  hcol : ∀ u : P, ∃! k : Fin c, RelMap (coloredOrderedGraphCol c k) ![u]
  hforb : ∀ (k : ℕ) (f : Fin k → P),
    (∀ i j : Fin k, i < j → RelMap (coloredOrderedGraphLt c) ![f i, f j]) →
    (∀ i j : Fin k, i ≠ j → RelMap (coloredOrderedGraphAdj c) ![f i, f j]) →
    ¬ Forb k (fun i ↦ (hcol (f i)).exists.choose)

private noncomputable def PartiteInv.col {c : ℕ} {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    {T : Type*} {ltT : T → T → Prop} {P : Type} [(coloredOrderedGraphLang c).Structure P]
    {π : P → T} (h : PartiteInv Forb ltT π) (u : P) : Fin c := (h.hcol u).exists.choose

private lemma PartiteInv.relMap_col_iff {c : ℕ} {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    {T : Type*} {ltT : T → T → Prop} {P : Type} [(coloredOrderedGraphLang c).Structure P]
    {π : P → T} (h : PartiteInv Forb ltT π) (u : P) (k : Fin c) :
    RelMap (coloredOrderedGraphCol c k) ![u] ↔ k = h.col u :=
  ⟨fun hk ↦ (h.hcol u).unique hk (h.hcol u).exists.choose_spec,
    fun hk ↦ hk ▸ (h.hcol u).exists.choose_spec⟩

private lemma PartiteInv.no_zero {c : ℕ} {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    {T : Type*} {ltT : T → T → Prop} {P : Type} [(coloredOrderedGraphLang c).Structure P]
    {π : P → T} (h : PartiteInv Forb ltT π) : ¬ Forb 0 Fin.elim0 := by
  have hz := h.hforb 0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  rwa [show (fun i : Fin 0 ↦ (h.hcol (Fin.elim0 i)).exists.choose) = Fin.elim0 from
    funext fun i ↦ Fin.elim0 i] at hz

private lemma strictMono_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hg : StrictMono g) : g = id := by
  rcases k with _ | k
  · ext i; exact i.elim0
  · have hle : ∀ i : Fin (k + 1), i ≤ g i := fun i ↦ by
      induction i using Fin.induction with
      | zero => exact Fin.zero_le _
      | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hg Fin.castSucc_lt_succ))
    ext i
    refine le_antisymm ?_ (hle i)
    by_contra! hgt
    have hlt : (Finset.univ.filter (i < ·)).card < (Finset.univ.filter (i ≤ ·)).card :=
      Finset.card_lt_card ⟨fun _ hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩,
        fun h ↦ lt_irrefl i (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_rfl⟩))).2⟩
    have hle := Finset.card_le_card (show (Finset.univ.filter (i ≤ ·)).image g ⊆
      Finset.univ.filter (i < ·) from Finset.image_subset_iff.mpr fun _ hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        lt_of_lt_of_le hgt (hg.monotone (Finset.mem_filter.mp hj).2)⟩)
    rw [Finset.card_image_of_injective _ hg.injective] at hle; omega

private lemma image_card_and_eq_orderIso {c : ℕ} {A P : Type} [Fintype A]
    [(coloredOrderedGraphLang c).Structure A] [(coloredOrderedGraphLang c).Structure P]
    (hA : IsLinearlyOrderedRel (coloredOrderedGraphLt c) A) {N : ℕ}
    (π : P → Fin N) (hπ : ∀ u v : P, RelMap (coloredOrderedGraphLt c) ![u, v] → π u < π v)
    (f : A ↪[coloredOrderedGraphLang c] P) :
    let _ : LinearOrder A :=
      @linearOrderOfSTO A (fun x y ↦ RelMap (coloredOrderedGraphLt c) ![x, y])
        hA (Classical.decRel _)
    (Finset.univ.image (π ∘ f)).card = Fintype.card A ∧
    ∀ (S : Finset (Fin N)) (hS : S.card = Fintype.card A), Finset.univ.image (π ∘ f) = S →
      ∀ a : A, π (f a) =
        (S.orderIsoOfFin hS ((Fintype.orderIsoFinOfCardEq A rfl).symm a)).1 := by
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ RelMap (coloredOrderedGraphLt c) ![x, y])
      hA (Classical.decRel _)
  have hstrict : StrictMono (π ∘ f) := fun a₁ a₂ ha ↦
    hπ (f a₁) (f a₂) ((map_rel_pair f (coloredOrderedGraphLt c) a₁ a₂).mpr ha)
  refine ⟨by rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_univ], ?_⟩
  intro S hS hEq a
  let eA : Fin (Fintype.card A) ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let eS : Fin (Fintype.card A) ≃o S := S.orderIsoOfFin hS
  let φ : Fin (Fintype.card A) → S := fun i ↦
    ⟨π (f (eA i)), hEq ▸ Finset.mem_image_of_mem (π ∘ f) (Finset.mem_univ (eA i))⟩
  have hφ_strict : StrictMono φ := fun i j hij ↦ hstrict (eA.strictMono hij)
  let g : Fin (Fintype.card A) → Fin (Fintype.card A) := eS.symm ∘ φ
  have hg_eq : g = id := strictMono_fin_eq_id (eS.symm.strictMono.comp hφ_strict)
  have hg_app := congrArg (fun x ↦ (eS x).1) (congrFun hg_eq (eA.symm a))
  simpa [g, φ, eS, eA] using hg_app

private lemma glue_rel_iff {c : ℕ} {P D Λ : Type}
    [(coloredOrderedGraphLang c).Structure P] [(coloredOrderedGraphLang c).Structure D]
    {N : ℕ} (π : P → Fin N) (S : Finset (Fin N))
    (instBS : (coloredOrderedGraphLang c).Structure {x : P // π x ∈ S})
    (hBS : ∀ {k} (R : (coloredOrderedGraphLang c).Relations k)
        (y : Fin k → {x : P // π x ∈ S}),
      instBS.RelMap R y ↔ RelMap R (Subtype.val ∘ y))
    (φ : Λ → @Language.Embedding (coloredOrderedGraphLang c) {x : P // π x ∈ S} D instBS _) :
    let P' := D ⊕ (Λ × {x : P // π x ∉ S})
    let γFun (l : Λ) (x : P) : P' :=
      if h : π x ∈ S then Sum.inl (φ l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
    let relP' : ∀ {k : ℕ}, (coloredOrderedGraphLang c).Relations k → (Fin k → P') → Prop :=
      fun {_} R u ↦
        (∃ d, RelMap R d ∧ u = Sum.inl ∘ d) ∨ (∃ l y, RelMap R y ∧ u = γFun l ∘ y)
    (∀ l, Function.Injective (γFun l)) ∧
    (∀ {k} (R : (coloredOrderedGraphLang c).Relations k) (d : Fin k → D),
      relP' R (Sum.inl ∘ d) ↔ RelMap R d) ∧
    (∀ (l : Λ) {k} (R : (coloredOrderedGraphLang c).Relations k) (y : Fin k → P),
      relP' R (γFun l ∘ y) ↔ RelMap R y) := by
  intro P' γFun relP'
  have hγ_inj : ∀ l, Function.Injective (γFun l) := fun l x₁ x₂ h ↦ by
    by_cases h₁ : π x₁ ∈ S <;> by_cases h₂ : π x₂ ∈ S
    · simp only [γFun, h₁, h₂, dite_true] at h
      exact congrArg Subtype.val ((φ l).injective (Sum.inl.inj h))
    · simp [γFun, h₁, h₂] at h
    · simp [γFun, h₁, h₂] at h
    · simp only [γFun, h₁, h₂, dite_false] at h
      exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
  refine ⟨hγ_inj, fun {k} R d ↦ ⟨?_, fun hd ↦ Or.inl ⟨d, hd, rfl⟩⟩,
    fun l {k} R y ↦ ⟨?_, fun hy ↦ Or.inr ⟨l, y, hy, rfl⟩⟩⟩
  · rintro (⟨d', hd', hEq⟩ | ⟨l, y, hy, hEq⟩)
    · exact (funext fun i ↦ Sum.inl.inj (congrFun hEq i)) ▸ hd'
    · have hymem : ∀ i, π (y i) ∈ S := fun i ↦ by
        by_contra hi; have h0 := congrFun hEq i; simp [γFun, hi] at h0
      let y' : Fin k → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hymem i⟩
      have hd_eq : d = φ l ∘ y' := funext fun i ↦ by
        have h0 := congrFun hEq i; simp only [γFun, hymem i, dite_true, Function.comp_apply] at h0
        exact Sum.inl.inj h0
      rw [hd_eq, (φ l).map_rel R y', hBS R y']; exact hy
  · rintro (⟨d, hd, hEq⟩ | ⟨l', y', hy', hEq⟩)
    · have hymem : ∀ i, π (y i) ∈ S := fun i ↦ by
        by_contra hi; have h0 := congrFun hEq i; simp [γFun, hi] at h0
      let y' : Fin k → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hymem i⟩
      have hd_eq : d = φ l ∘ y' := funext fun i ↦ by
        have h0 := congrFun hEq i; simp only [γFun, hymem i, dite_true, Function.comp_apply] at h0
        exact (Sum.inl.inj h0).symm
      rw [hd_eq, (φ l).map_rel R y', hBS R y'] at hd; exact hd
    · by_cases hmem : ∃ i : Fin k, π (y i) ∉ S
      · obtain ⟨i₀, hi₀⟩ := hmem
        have h0 := congrFun hEq i₀; simp only [γFun, hi₀, dite_false, Function.comp_apply] at h0
        by_cases hi₀' : π (y' i₀) ∈ S
        · simp [hi₀'] at h0
        · simp only [hi₀', dite_false] at h0
          obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj h0)).1
          exact (funext fun i ↦ hγ_inj l (congrFun hEq i)) ▸ hy'
      · push Not at hmem
        have hmem' : ∀ i, π (y' i) ∈ S := fun i ↦ by
          by_contra hi; have h0 := congrFun hEq i; simp [γFun, hmem i, hi] at h0
        let yS : Fin k → {x : P // π x ∈ S} := fun i ↦ ⟨y i, hmem i⟩
        let yS' : Fin k → {x : P // π x ∈ S} := fun i ↦ ⟨y' i, hmem' i⟩
        have hφl : φ l ∘ yS = φ l' ∘ yS' := funext fun i ↦ by
          have h0 := congrFun hEq i
          simp only [γFun, hmem i, hmem' i, dite_true, Function.comp_apply] at h0
          exact Sum.inl.inj h0
        have hyS : instBS.RelMap R yS' ↔ RelMap R y' := hBS R yS'
        have hyS0 : instBS.RelMap R yS ↔ RelMap R y := hBS R yS
        rw [← hyS0, ← (φ l).map_rel R yS, hφl, (φ l').map_rel R yS', hyS]; exact hy'

/-- Amalgamates a partite step `(D, πD, Λ, φ)` for `B_S` back into `P`, preserving `PartiteInv`. -/
private lemma exists_partite_glue_of_step {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A P : Type) [Fintype A] [Finite P]
    [(coloredOrderedGraphLang c).Structure A] [(coloredOrderedGraphLang c).Structure P]
    (hA : IsColoredOrderedGraph c A) {N : ℕ} (π : P → Fin N)
    (hP : PartiteInv Forb (· < ·) π)
    (S : Finset (Fin N)) (hS : S.card = Fintype.card A) (r : ℕ)
    (hStep : ∀ (BS : Type) [Finite BS] [instBS : (coloredOrderedGraphLang c).Structure BS]
        (πB : BS → A),
        @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) BS instBS πB →
        ∃ (D : Type) (_ : Fintype D) (instD : (coloredOrderedGraphLang c).Structure D)
          (πD : D → A) (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
          (φ : Λ → @Language.Embedding (coloredOrderedGraphLang c) BS D instBS instD),
          @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) D instD πD ∧
          (∀ l b, πD (φ l b) = πB b) ∧
          ∀ χ : (@Language.Embedding (coloredOrderedGraphLang c) A D _ instD) → Fin r,
            ∃ l : Λ, ∀ t₁ t₂ : @Language.Embedding (coloredOrderedGraphLang c) A BS _ instBS,
              (∀ a, πB (t₁ a) = a) → (∀ a, πB (t₂ a) = a) →
              χ ((φ l).comp t₁) = χ ((φ l).comp t₂)) :
    ∃ (P' : Type) (_ : Fintype P') (_ : (coloredOrderedGraphLang c).Structure P')
      (π' : P' → Fin N), PartiteInv Forb (· < ·) π' ∧
      ∀ χ : (A ↪[coloredOrderedGraphLang c] P') → Fin r,
        ∃ γ : P ↪[coloredOrderedGraphLang c] P',
          (∀ x : P, π' (γ x) = π x) ∧
          ∀ f₁ f₂ : A ↪[coloredOrderedGraphLang c] P,
            Finset.univ.image (π ∘ f₁) = S → Finset.univ.image (π ∘ f₂) = S →
            χ (γ.comp f₁) = χ (γ.comp f₂) := by
  classical
  let L := coloredOrderedGraphLang c
  let ltR := coloredOrderedGraphLt c
  let adjR := coloredOrderedGraphAdj c
  let colR := coloredOrderedGraphCol c
  have : Fintype P := Fintype.ofFinite P
  let _ : LinearOrder A :=
    @linearOrderOfSTO A (fun x y ↦ RelMap ltR ![x, y]) hA.1 (Classical.decRel _)
  let αS : A ≃o S := (Fintype.orderIsoFinOfCardEq A rfl).symm.trans (S.orderIsoOfFin hS)
  let BS : Type := {x : P // π x ∈ S}
  let instBS : L.Structure BS :=
    { funMap := fun {_} ↦ isEmptyElim, RelMap := fun {_} R y ↦ RelMap R (Subtype.val ∘ y) }
  let πB : BS → A := fun x ↦ αS.symm ⟨π x.1, x.2⟩
  have hval1 : ∀ u : BS, Subtype.val ∘ ![u] = ![u.1] := fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  have hval2 : ∀ u v : BS, Subtype.val ∘ ![u, v] = ![u.1, v.1] := fun _ _ ↦
    funext fun i ↦ by fin_cases i <;> rfl
  have hBS_col : ∀ u : BS, ∃! k : Fin c, instBS.RelMap (colR k) ![u] := fun u ↦ by
    obtain ⟨k, hk, huniq⟩ := hP.hcol u.1
    refine ⟨k, by change RelMap (colR k) (Subtype.val ∘ ![u]); rwa [hval1], fun k' hk' ↦ ?_⟩
    change RelMap (colR k') (Subtype.val ∘ ![u]) at hk'; rw [hval1] at hk'; exact huniq k' hk'
  have hBS_valid :
      @PartiteInv c Forb A (fun a b ↦ RelMap ltR ![a, b]) BS instBS πB :=
    { hlt := fun b₁ b₂ hrel ↦ αS.symm.strictMono (hP.hlt b₁.1 b₂.1 (hval2 b₁ b₂ ▸ hrel))
      hirrefl := fun u h ↦ hP.hirrefl u.1 (hval2 u u ▸ h)
      hsymm := fun u v h ↦ by
        change RelMap adjR (Subtype.val ∘ ![v, u])
        rw [hval2]; exact hP.hsymm u.1 v.1 (hval2 u v ▸ h)
      hadj_lt := fun u v h ↦ by
        rcases hP.hadj_lt u.1 v.1 (hval2 u v ▸ h) with hlt | hgt
        · exact Or.inl (by change RelMap ltR (Subtype.val ∘ ![u, v]); rwa [hval2])
        · exact Or.inr (by change RelMap ltR (Subtype.val ∘ ![v, u]); rwa [hval2])
      hcol := hBS_col
      hforb := fun k f hflt hfadj ↦ by
        have hcol_eq : ∀ u : BS, (hBS_col u).exists.choose = hP.col u.1 := fun u ↦ by
          have h1 := (hBS_col u).exists.choose_spec
          change RelMap (colR _) (Subtype.val ∘ ![u]) at h1
          rw [hval1] at h1; exact (hP.relMap_col_iff u.1 _).mp h1
        have hforb' := hP.hforb k (fun i ↦ (f i).1)
          (fun i j hij ↦ hval2 (f i) (f j) ▸ hflt i j hij)
          (fun i j hij ↦ hval2 (f i) (f j) ▸ hfadj i j hij)
        rwa [show (fun i ↦ (hBS_col (f i)).exists.choose) =
            (fun i ↦ (hP.hcol (f i).1).exists.choose) from funext fun i ↦ hcol_eq (f i)] }
  obtain ⟨D, hDfin, instD, πD, Λ, hΛfin, hΛne, φ, hD_valid, hφπ, hmono⟩ :=
    hStep BS πB hBS_valid
  let P' : Type := D ⊕ (Λ × {x : P // π x ∉ S})
  let π' : P' → Fin N := Sum.elim (fun d ↦ (αS (πD d)).1) (fun p ↦ π p.2.1)
  let γFun (l : Λ) (x : P) : P' :=
    if h : π x ∈ S then Sum.inl (φ l ⟨x, h⟩) else Sum.inr (l, ⟨x, h⟩)
  have hπ'_γ : ∀ l x, π' (γFun l x) = π x := fun l x ↦ by
    by_cases hx : π x ∈ S
    · simp only [γFun, π', hx, dite_true, Sum.elim_inl, hφπ, πB, OrderIso.apply_symm_apply]
    · simp [γFun, π', hx]
  obtain ⟨hγ_inj, hinl_rel, hγ_rel⟩ := glue_rel_iff π S instBS (fun _ _ ↦ Iff.rfl) φ
  let instP' : L.Structure P' :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {_} R u ↦ (∃ d : Fin _ → D, instD.RelMap R d ∧ u = Sum.inl ∘ d) ∨
        (∃ (l : Λ) (y : Fin _ → P), RelMap R y ∧ u = γFun l ∘ y) }
  let ιD : @Language.Embedding L D P' instD instP' :=
    { toFun := Sum.inl, inj' := Sum.inl_injective
      map_fun' := fun {_} f ↦ isEmptyElim f, map_rel' := fun {_} R d ↦ hinl_rel R d }
  let γEmb (l : Λ) : @Language.Embedding L P P' _ instP' :=
    { toFun := γFun l, inj' := hγ_inj l
      map_fun' := fun {_} f ↦ isEmptyElim f, map_rel' := fun {_} R y ↦ hγ_rel l R y }
  have hP'_lt : ∀ u v : P', instP'.RelMap ltR ![u, v] → π' u < π' v := by
    rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
    · rw [show π' u = (αS (πD (d 0))).1 by simpa [π'] using congrArg π' (congrFun hEq 0),
        show π' v = (αS (πD (d 1))).1 by simpa [π'] using congrArg π' (congrFun hEq 1)]
      exact αS.strictMono (hD_valid.hlt (d 0) (d 1) (fun_fin2_eq d ▸ hd))
    · rw [show π' u = π (y 0) by simpa [hπ'_γ] using congrArg π' (congrFun hEq 0),
        show π' v = π (y 1) by simpa [hπ'_γ] using congrArg π' (congrFun hEq 1)]
      exact hP.hlt (y 0) (y 1) (fun_fin2_eq y ▸ hy)
  have hP'_irrefl : ∀ u : P', ¬ instP'.RelMap adjR ![u, u] := by
    rintro u (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
    · have hd' : instD.RelMap adjR ![d 0, d 1] := fun_fin2_eq d ▸ hd
      rw [Sum.inl.inj ((congrFun hEq 0).symm.trans (congrFun hEq 1))] at hd'
      exact hD_valid.hirrefl (d 1) hd'
    · have hy' : RelMap adjR ![y 0, y 1] := fun_fin2_eq y ▸ hy
      rw [hγ_inj l ((congrFun hEq 0).symm.trans (congrFun hEq 1))] at hy'
      exact hP.hirrefl (y 1) hy'
  have hP'_symm : ∀ u v : P', instP'.RelMap adjR ![u, v] → instP'.RelMap adjR ![v, u] := by
    rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
    · exact Or.inl ⟨![d 1, d 0], hD_valid.hsymm (d 0) (d 1) (fun_fin2_eq d ▸ hd),
        funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩
    · exact Or.inr ⟨l, ![y 1, y 0], hP.hsymm (y 0) (y 1) (fun_fin2_eq y ▸ hy),
        funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩
  have hP'_adj_lt : ∀ u v : P', instP'.RelMap adjR ![u, v] →
      instP'.RelMap ltR ![u, v] ∨ instP'.RelMap ltR ![v, u] := by
    rintro u v (⟨d, hd, hEq⟩ | ⟨l, y, hy, hEq⟩)
    · rcases hD_valid.hadj_lt (d 0) (d 1) (fun_fin2_eq d ▸ hd) with hlt | hgt
      · exact Or.inl (Or.inl ⟨d, (fun_fin2_eq d).symm ▸ hlt, hEq⟩)
      · exact Or.inr (Or.inl ⟨![d 1, d 0], hgt,
          funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩)
    · rcases hP.hadj_lt (y 0) (y 1) (fun_fin2_eq y ▸ hy) with hlt | hgt
      · exact Or.inl (Or.inr ⟨l, y, (fun_fin2_eq y).symm ▸ hlt, hEq⟩)
      · exact Or.inr (Or.inr ⟨l, ![y 1, y 0], hgt,
          funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩)
  have hP'_col : ∀ u : P', ∃! k : Fin c, instP'.RelMap (colR k) ![u] := fun u ↦ by
    cases u with
    | inl d =>
      have hiff : ∀ k, instP'.RelMap (colR k) ![Sum.inl d] ↔ instD.RelMap (colR k) ![d] :=
        fun k ↦ @map_rel_unary c D P' instD instP' ιD k d
      obtain ⟨k, hk, huniq⟩ := hD_valid.hcol d
      exact ⟨k, (hiff k).mpr hk, fun k' hk' ↦ huniq k' ((hiff k').mp hk')⟩
    | inr p =>
      rcases p with ⟨l, x⟩
      have hγx : γEmb l x.1 = Sum.inr (l, x) := by change γFun l x.1 = _; simp [γFun, x.2]
      have hiff : ∀ k, instP'.RelMap (colR k) ![Sum.inr (l, x)] ↔ RelMap (colR k) ![x.1] :=
        fun k ↦ hγx ▸ @map_rel_unary c P P' _ instP' (γEmb l) k x.1
      obtain ⟨k, hk, huniq⟩ := hP.hcol x.1
      exact ⟨k, (hiff k).mpr hk, fun k' hk' ↦ huniq k' ((hiff k').mp hk')⟩
  have hP'_forb : ∀ (k : ℕ) (f : Fin k → P'),
      (∀ i j : Fin k, i < j → instP'.RelMap ltR ![f i, f j]) →
      (∀ i j : Fin k, i ≠ j → instP'.RelMap adjR ![f i, f j]) →
      ¬ Forb k (fun i ↦ (hP'_col (f i)).exists.choose) := by
    intro k f hflt hfadj
    rcases k with _ | k
    · rw [show (fun i : Fin 0 ↦ (hP'_col (f i)).exists.choose) = Fin.elim0 from
        funext fun i ↦ Fin.elim0 i]
      exact hP.no_zero
    · by_cases hR : ∃ (i₀ : Fin (k + 1)) (l : Λ) (x : {x : P // π x ∉ S}),
          f i₀ = Sum.inr (l, x)
      · obtain ⟨i₀, l, x, hi₀⟩ := hR
        have hfac : ∀ j : Fin (k + 1), ∃ y : P, f j = γFun l y := fun j ↦ by
          by_cases hj : j = i₀
          · subst hj; exact ⟨x.1, by simp [γFun, x.2, hi₀]⟩
          · rcases (hfadj i₀ j (Ne.symm hj) : instP'.RelMap adjR ![f i₀, f j]) with
                ⟨_, _, hEq⟩ | ⟨l', y, _, hEq⟩
            · have h0 := congrFun hEq 0
              rw [hi₀] at h0; exact (Sum.inl_ne_inr h0.symm).elim
            · have h0 := congrFun hEq 0
              simp only [Function.comp_apply, Matrix.cons_val_zero] at h0
              rw [hi₀] at h0
              by_cases hy0 : π (y 0) ∈ S
              · simp [γFun, hy0] at h0
              · simp only [γFun, hy0, dite_false] at h0
                obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj h0)).1
                exact ⟨y 1, (congrFun hEq 1)⟩
        choose y hy using hfac
        have hforb := hP.hforb (k + 1) y
          (fun i j hij ↦ by
            have := hflt i j hij; rw [hy i, hy j] at this
            exact (@map_rel_pair c P P' _ instP' (γEmb l) ltR (y i) (y j)).mp this)
          (fun i j hij ↦ by
            have := hfadj i j hij; rw [hy i, hy j] at this
            exact (@map_rel_pair c P P' _ instP' (γEmb l) adjR (y i) (y j)).mp this)
        have hcol_eq : (fun i ↦ (hP'_col (f i)).exists.choose) =
            fun i ↦ (hP.hcol (y i)).exists.choose := funext fun i ↦ by
          have hk := (@map_rel_unary c P P' _ instP' (γEmb l) (hP.col (y i)) (y i)).mpr
            ((hP.relMap_col_iff (y i) (hP.col (y i))).mpr rfl)
          change instP'.RelMap (colR (hP.col (y i))) ![γFun l (y i)] at hk
          rw [← hy i] at hk
          exact ((hP'_col (f i)).unique hk (hP'_col (f i)).exists.choose_spec).symm
        rwa [hcol_eq]
      · push Not at hR
        have hfac : ∀ j : Fin (k + 1), ∃ d : D, f j = Sum.inl d := fun j ↦ by
          cases hfj : f j with
          | inl d => exact ⟨d, rfl⟩
          | inr p => exact (hR j p.1 p.2 hfj).elim
        choose d hd using hfac
        have hforb := hD_valid.hforb (k + 1) d
          (fun i j hij ↦ by
            have := hflt i j hij; rw [hd i, hd j] at this
            exact (@map_rel_pair c D P' instD instP' ιD ltR (d i) (d j)).mp this)
          (fun i j hij ↦ by
            have := hfadj i j hij; rw [hd i, hd j] at this
            exact (@map_rel_pair c D P' instD instP' ιD adjR (d i) (d j)).mp this)
        have hcol_eq : (fun i ↦ (hP'_col (f i)).exists.choose) =
            fun i ↦ (hD_valid.hcol (d i)).exists.choose := funext fun i ↦ by
          have hk := (@map_rel_unary c D P' instD instP' ιD
            (hD_valid.hcol (d i)).exists.choose (d i)).mpr
            (hD_valid.hcol (d i)).exists.choose_spec
          change instP'.RelMap (colR _) ![Sum.inl (d i)] at hk
          rw [← hd i] at hk
          exact ((hP'_col (f i)).unique hk (hP'_col (f i)).exists.choose_spec).symm
        rwa [hcol_eq]
  refine ⟨P', inferInstance, instP', π',
    ⟨hP'_lt, hP'_irrefl, hP'_symm, hP'_adj_lt, hP'_col, hP'_forb⟩, fun χ ↦ ?_⟩
  let χD : (@Language.Embedding L A D _ instD) → Fin r := fun f ↦ χ (ιD.comp f)
  obtain ⟨l, hl⟩ := hmono χD
  refine ⟨γEmb l, hπ'_γ l, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
  have hmk : ∀ (f : A ↪[L] P), Finset.univ.image (π ∘ f) = S →
      ∃ t : @Language.Embedding L A BS _ instBS, (∀ a, πB (t a) = a) ∧
        (γEmb l).comp f = ιD.comp ((φ l).comp t) := fun f hf ↦ by
    have hfeq := (image_card_and_eq_orderIso hA.1 π hP.hlt f).2 S hS hf
    have hmem : ∀ a : A, π (f a) ∈ S := fun a ↦ by rw [hfeq a]; exact (αS a).2
    let t : @Language.Embedding L A BS _ instBS :=
      { toFun := fun a ↦ ⟨f a, hmem a⟩, inj' := fun _ _ h ↦ f.injective (congrArg Subtype.val h)
        map_fun' := fun {_} fn ↦ isEmptyElim fn, map_rel' := fun {_} R a ↦ f.map_rel R a }
    refine ⟨t, fun a ↦ ?_, Language.Embedding.ext fun a ↦ by
      change γFun l (f a) = Sum.inl (φ l ⟨f a, hmem a⟩); simp [γFun, hmem a]⟩
    change αS.symm ⟨π (f a), hmem a⟩ = a
    rw [show (⟨π (f a), hmem a⟩ : S) = αS a from Subtype.ext (hfeq a), αS.symm_apply_apply]
  obtain ⟨t₁, ht₁, hcomp₁⟩ := hmk f₁ hf₁; obtain ⟨t₂, ht₂, hcomp₂⟩ := hmk f₂ hf₂
  rw [hcomp₁, hcomp₂]
  exact hl t₁ t₂ ht₁ ht₂

private lemma exists_filtered_partite_list {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A P₀ : Type) [Fintype A] [Finite P₀]
    [(coloredOrderedGraphLang c).Structure A] [(coloredOrderedGraphLang c).Structure P₀]
    {N : ℕ} (π₀ : P₀ → Fin N) (hP₀ : PartiteInv Forb (· < ·) π₀) {r : ℕ}
    (hStep : ∀ (P : Type) [Finite P] [(coloredOrderedGraphLang c).Structure P]
        (π : P → Fin N), PartiteInv Forb (· < ·) π →
        ∀ (S : Finset (Fin N)), S.card = Fintype.card A →
          ∃ (P' : Type) (_ : Fintype P') (_ : (coloredOrderedGraphLang c).Structure P')
            (π' : P' → Fin N), PartiteInv Forb (· < ·) π' ∧
            ∀ χ : (A ↪[coloredOrderedGraphLang c] P') → Fin r,
              ∃ γ : P ↪[coloredOrderedGraphLang c] P',
                (∀ x : P, π' (γ x) = π x) ∧
                ∀ f₁ f₂ : A ↪[coloredOrderedGraphLang c] P,
                  Finset.univ.image (π ∘ f₁) = S → Finset.univ.image (π ∘ f₂) = S →
                  χ (γ.comp f₁) = χ (γ.comp f₂)) :
    ∀ sets : List {S : Finset (Fin N) // S.card = Fintype.card A},
      ∃ (P : Type) (_ : Fintype P) (_ : (coloredOrderedGraphLang c).Structure P) (π : P → Fin N),
        PartiteInv Forb (· < ·) π ∧
        ∀ χ : (A ↪[coloredOrderedGraphLang c] P) → Fin r,
          ∃ γ : P₀ ↪[coloredOrderedGraphLang c] P,
            (∀ x : P₀, π (γ x) = π₀ x) ∧
            ∀ S ∈ sets, ∀ f₁ f₂ : A ↪[coloredOrderedGraphLang c] P₀,
              Finset.univ.image (π₀ ∘ f₁) = S.1 → Finset.univ.image (π₀ ∘ f₂) = S.1 →
              χ (γ.comp f₁) = χ (γ.comp f₂)
  | [] => ⟨P₀, Fintype.ofFinite P₀, inferInstance, π₀, hP₀,
      fun _ ↦ ⟨Language.Embedding.refl _ P₀, fun _ ↦ rfl, fun _ h ↦ nomatch h⟩⟩
  | S :: rest => by
    obtain ⟨P, hPfin, instP, π, hP, hrest⟩ :=
      exists_filtered_partite_list A P₀ π₀ hP₀ hStep rest
    obtain ⟨P', hP'fin, instP', π', hP', hstep⟩ := hStep P π hP S.1 S.2
    refine ⟨P', hP'fin, instP', π', hP', fun χ ↦ ?_⟩
    obtain ⟨γ₁, hγ₁π, hγ₁mono⟩ := hstep χ
    obtain ⟨γ₀, hγ₀π, hγ₀mono⟩ := hrest (fun g ↦ χ (γ₁.comp g))
    refine ⟨γ₁.comp γ₀, fun x ↦ by simp [hγ₁π, hγ₀π], fun T hT f₁ f₂ hf₁ hf₂ ↦ ?_⟩
    rcases List.mem_cons.mp hT with rfl | hTrest
    · have hπ_f : ∀ f : A ↪[coloredOrderedGraphLang c] P₀,
          Finset.univ.image (π₀ ∘ f) = T.1 →
          Finset.univ.image (π ∘ (γ₀.comp f)) = T.1 := fun f hf ↦ by
        rw [show π ∘ (γ₀.comp f) = π₀ ∘ f from funext fun a ↦ hγ₀π (f a), hf]
      simpa [Language.Embedding.comp_assoc] using
        hγ₁mono (γ₀.comp f₁) (γ₀.comp f₂) (hπ_f f₁ hf₁) (hπ_f f₂ hf₂)
    · simpa [Language.Embedding.comp_assoc] using hγ₀mono T hTrest f₁ f₂ hf₁ hf₂

private lemma exists_linear_extension_partite {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop} (A B P : Type) [Finite P]
    [instA : (coloredOrderedGraphLang c).Structure A]
    [instB : (coloredOrderedGraphLang c).Structure B]
    [instP : (coloredOrderedGraphLang c).Structure P]
    (hA : IsColoredOrderedGraph c A) (hB : IsColoredOrderedGraph c B)
    {N : ℕ} (π : P → Fin N) (hP : PartiteInv Forb (· < ·) π) {r : ℕ}
    (harrow : RelPartitionArrow (coloredOrderedGraphLang c) A B P r) :
    ∃ (instC : (coloredOrderedGraphLang c).Structure P) (hC : @IsColoredOrderedGraph c P instC),
      @IsColoredCliqueFree c Forb P instC hC ∧
      @RelPartitionArrow (coloredOrderedGraphLang c) A B P instA instB instC r := by
  classical
  let L := coloredOrderedGraphLang c
  let ltR := coloredOrderedGraphLt c
  let adjR := coloredOrderedGraphAdj c
  let colR := coloredOrderedGraphCol c
  have : Fintype P := Fintype.ofFinite P
  let idx : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let ltExt (u v : P) : Prop := π u < π v ∨ (π u = π v ∧ idx u < idx v)
  have hlt_irrefl : ∀ u : P, ¬ ltExt u u := fun u hu ↦ by
    rcases hu with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlt_trans : ∀ u v w : P, ltExt u v → ltExt v w → ltExt u w := fun u v w huv hvw ↦ by
    rcases huv with h1 | ⟨h1, h2⟩ <;> rcases hvw with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  have hlt_tot : ∀ u v : P, u ≠ v → ltExt u v ∨ ltExt v u := fun u v huv ↦ by
    rcases lt_trichotomy (π u) (π v) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases lt_trichotomy (idx u) (idx v) with hlt' | heq' | hgt'
      · exact Or.inl (Or.inr ⟨heq, hlt'⟩)
      · exact (huv (idx.injective heq')).elim
      · exact Or.inr (Or.inr ⟨heq.symm, hgt'⟩)
    · exact Or.inr (Or.inl hgt)
  have hPhlt := hP.hlt; have hPirr := hP.hirrefl; have hPsymm := hP.hsymm
  have hPadj := hP.hadj_lt; have hPcol := hP.hcol; have hPforb := hP.hforb
  let instC : L.Structure P :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {k} R x ↦
        match k, R, x with
        | 0, r, _ => Empty.elim r
        | 1, k', x => instP.RelMap (colR k') x
        | 2, .lt, x => ltExt (x 0) (x 1)
        | 2, .adj, x => instP.RelMap adjR x
        | _ + 3, r, _ => Empty.elim r }
  have hC : @IsColoredOrderedGraph c P instC :=
    (@isColoredOrderedGraph_iff c P instC).mpr
      ⟨(@isLinearlyOrderedRel_iff L ltR P instC).mpr ⟨hlt_irrefl, hlt_trans, hlt_tot⟩,
        fun u hu ↦ hPirr u hu, fun u v huv ↦ hPsymm u v huv, fun u ↦ hPcol u⟩
  have hC_cf : @IsColoredCliqueFree c Forb P instC hC := by
    rw [@isColoredCliqueFree_iff c Forb P instC hC]
    intro k f hflt hfadj
    have hflt' : ∀ i j : Fin k, i < j → instP.RelMap ltR ![f i, f j] := fun i j hij ↦ by
      have hadj : instP.RelMap adjR ![f i, f j] :=
        (@IsColoredOrderedGraph.toSimpleGraph_adj c P instC hC (f i) (f j)).mp
          (hfadj i j hij.ne)
      rcases hPadj (f i) (f j) hadj with hlt' | hgt'
      · exact hlt'
      · have hpi : π (f j) < π (f i) := hPhlt (f j) (f i) hgt'
        have hlt_ij : ltExt (f i) (f j) := hflt i j hij
        rcases hlt_ij with h | ⟨h, _⟩
        · exact absurd (lt_trans h hpi) (lt_irrefl _)
        · exact absurd (h ▸ hpi) (lt_irrefl _)
    have hfadj' : ∀ i j : Fin k, i ≠ j → instP.RelMap adjR ![f i, f j] := fun i j hij ↦
      (@IsColoredOrderedGraph.toSimpleGraph_adj c P instC hC (f i) (f j)).mp (hfadj i j hij)
    have hforb := hPforb k f hflt' hfadj'
    have hcol_eq : (fun i ↦ @IsColoredOrderedGraph.vertexColor c P instC hC (f i)) =
        fun i ↦ (hPcol (f i)).exists.choose := funext fun i ↦ by
      have hk := @IsColoredOrderedGraph.relMap_col_vertexColor c P instC hC (f i)
      exact (hPcol (f i)).unique hk (hPcol (f i)).exists.choose_spec
    rwa [hcol_eq]
  let hlift : ∀ {M : Type} [instM : L.Structure M] (_ : IsLinearlyOrderedRel ltR M),
      (@Language.Embedding L M P instM instP) → @Language.Embedding L M P instM instC :=
    fun {M} instM hM f ↦
      { toFun := f, inj' := @Language.Embedding.injective L M P instM instP f
        map_fun' := fun {_} fn ↦ isEmptyElim fn
        map_rel' := fun {k} R x ↦ by
          match k, R with
          | 0, r => exact Empty.elim r
          | 1, k' => exact @Language.Embedding.map_rel L M P instM instP f 1 k' x
          | 2, .lt =>
            have hx : x = ![x 0, x 1] := fun_fin2_eq x
            have hdir : ∀ a b : M, instM.RelMap ltR ![a, b] → ltExt (f a) (f b) := fun a b hab ↦
              Or.inl (hPhlt (f a) (f b)
                ((@map_rel_pair c M P instM instP f ltR a b).mpr hab))
            change ltExt (f (x 0)) (f (x 1)) ↔ instM.RelMap ltR x
            refine ⟨fun hlt ↦ ?_, fun hrel ↦ hdir (x 0) (x 1) (hx ▸ hrel)⟩
            rw [hx]
            rcases hM.trichotomous (x 0) (x 1) with h01 | heq | h10
            · exact h01
            · rw [heq] at hlt; exact (hlt_irrefl (f (x 1)) hlt).elim
            · exact (hlt_irrefl (f (x 0)) (hlt_trans _ _ _ hlt (hdir (x 1) (x 0) h10))).elim
          | 2, .adj => exact @Language.Embedding.map_rel L M P instM instP f 2 adjR x
          | _ + 3, r => exact Empty.elim r }
  refine ⟨instC, hC, hC_cf, ?_⟩
  rw [@relPartitionArrow_iff L A B P instA instB instC r]
  rw [@relPartitionArrow_iff L A B P instA instB instP r] at harrow
  intro χ
  obtain ⟨g, hg⟩ := harrow (fun f ↦ χ (hlift hA.1 f))
  refine ⟨hlift hB.1 g, fun f₁ f₂ ↦ ?_⟩
  have hcomp : ∀ f : A ↪[L] B, (hlift hB.1 g).comp f =
      hlift hA.1 (@Language.Embedding.comp L A B instA instB P instP g f) :=
    fun _ ↦ Language.Embedding.ext fun _ ↦ rfl
  rw [hcomp f₁, hcomp f₂]; exact hg f₁ f₂

/-- Outer hypergraph-Ramsey loop parameterized by a `PartiteInv`-preserving partite step. -/
private theorem exists_orderedColoredCliqueFree_ramsey_core {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A B : Type) [Fintype A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A] [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A) (hB : IsColoredOrderedGraph c B)
    (hB_cf : IsColoredCliqueFree Forb hB) (r : ℕ)
    (hStep : ∀ (N : ℕ) (P : Type) [Finite P] [(coloredOrderedGraphLang c).Structure P]
        (π : P → Fin N), PartiteInv Forb (· < ·) π →
        ∀ (S : Finset (Fin N)), S.card = Fintype.card A → 0 < r →
          ∃ (P' : Type) (_ : Fintype P') (_ : (coloredOrderedGraphLang c).Structure P')
            (π' : P' → Fin N), PartiteInv Forb (· < ·) π' ∧
            ∀ χ : (A ↪[coloredOrderedGraphLang c] P') → Fin r,
              ∃ γ : P ↪[coloredOrderedGraphLang c] P',
                (∀ x : P, π' (γ x) = π x) ∧
                ∀ f₁ f₂ : A ↪[coloredOrderedGraphLang c] P,
                  Finset.univ.image (π ∘ f₁) = S → Finset.univ.image (π ∘ f₂) = S →
                  χ (γ.comp f₁) = χ (γ.comp f₂)) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      IsColoredCliqueFree Forb hC ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  classical
  let L := coloredOrderedGraphLang c
  let ltR := coloredOrderedGraphLt c
  let adjR := coloredOrderedGraphAdj c
  let colR := coloredOrderedGraphCol c
  have : Fintype B := Fintype.ofFinite B
  by_cases hr : r = 0
  · subst hr
    exact ⟨B, inferInstance, inferInstance, hB, hB_cf,
      relPartitionArrow_zero ⟨Language.Embedding.refl L B⟩⟩
  have hrpos : 0 < r := Nat.pos_of_ne_zero hr
  let k : ℕ := Fintype.card A; let m : ℕ := Fintype.card B
  obtain ⟨N, hN⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin r ↦ m)
  let _ : LinearOrder B :=
    @linearOrderOfSTO B (fun x y ↦ RelMap ltR ![x, y]) hB.1 (Classical.decRel _)
  let eB : Fin m ≃o B := Fintype.orderIsoFinOfCardEq B rfl
  let P₀ : Type := {M : Finset (Fin N) // M.card = m} × B
  let instP₀ : L.Structure P₀ :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {_} R x ↦ ∃ (M : {M : Finset (Fin N) // M.card = m}) (y : Fin _ → B),
        RelMap R y ∧ x = fun i ↦ (M, y i) }
  let π₀ : P₀ → Fin N := fun p ↦ (p.1.1.orderIsoOfFin p.1.2 (eB.symm p.2)).1
  have hπ₀ : ∀ u v : P₀, instP₀.RelMap ltR ![u, v] → π₀ u < π₀ v := by
    rintro u v ⟨M, y, hy, hEq⟩
    have hu : u = (M, y 0) := congrFun hEq 0; have hv : v = (M, y 1) := congrFun hEq 1
    rw [hu, hv]; exact (M.1.orderIsoOfFin M.2).strictMono (eB.symm.strictMono (fun_fin2_eq y ▸ hy))
  let ιM (M : {M : Finset (Fin N) // M.card = m}) : @Language.Embedding L B P₀ _ instP₀ :=
    { toFun := fun b ↦ (M, b), inj' := fun _ _ h ↦ (Prod.mk.inj h).2
      map_fun' := fun {_} f ↦ isEmptyElim f
      map_rel' := fun {_} R y ↦
        ⟨fun ⟨_, y', hy', hEq⟩ ↦ (funext fun i ↦ (Prod.mk.inj (congrFun hEq i)).2) ▸ hy',
          fun hy ↦ ⟨M, y, hy, rfl⟩⟩ }
  have hP₀_col : ∀ u : P₀, ∃! k : Fin c, instP₀.RelMap (colR k) ![u] := by
    rintro ⟨M, b⟩
    have hiff : ∀ k, instP₀.RelMap (colR k) ![(M, b)] ↔ RelMap (colR k) ![b] := fun k ↦
      @map_rel_unary c B P₀ _ instP₀ (ιM M) k b
    obtain ⟨k, hk, huniq⟩ := hB.unique_color b
    exact ⟨k, (hiff k).mpr hk, fun k' hk' ↦ huniq k' ((hiff k').mp hk')⟩
  have hP₀ : @PartiteInv c Forb (Fin N) (· < ·) P₀ instP₀ π₀ :=
    { hlt := hπ₀
      hirrefl := by
        rintro u ⟨M, y, hy, hEq⟩
        have hy' : RelMap adjR ![y 0, y 1] := fun_fin2_eq y ▸ hy
        rw [(Prod.mk.inj ((congrFun hEq 0).symm.trans (congrFun hEq 1))).2] at hy'
        exact hB.adj_irrefl (y 1) hy'
      hsymm := by
        rintro u v ⟨M, y, hy, hEq⟩
        exact ⟨M, ![y 1, y 0], hB.adj_symm (y 0) (y 1) (fun_fin2_eq y ▸ hy),
          funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩
      hadj_lt := by
        rintro u v ⟨M, y, hy, hEq⟩
        rcases hB.1.trichotomous (y 0) (y 1) with hlt | heq | hgt
        · exact Or.inl ⟨M, y, (fun_fin2_eq y).symm ▸ hlt, hEq⟩
        · have hy' : RelMap adjR ![y 0, y 1] := fun_fin2_eq y ▸ hy
          rw [heq] at hy'; exact (hB.adj_irrefl (y 1) hy').elim
        · exact Or.inr ⟨M, ![y 1, y 0], hgt,
            funext fun i ↦ by fin_cases i <;> [exact congrFun hEq 1; exact congrFun hEq 0]⟩
      hcol := hP₀_col
      hforb := by
        intro k' f hflt hfadj
        rcases k' with _ | k'
        · exact (show ¬ Forb 0 (fun i ↦ (hP₀_col (f i)).exists.choose) from by
            convert (isColoredCliqueFree_iff Forb hB).mp hB_cf 0 Fin.elim0
              (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
        · let M := (f 0).1
          have hM_eq : ∀ i : Fin (k' + 1), (f i).1 = M := fun i ↦ by
            by_cases hi : i = 0
            · subst hi; rfl
            · obtain ⟨M', y, _, hEq⟩ := hfadj 0 i (Ne.symm hi)
              exact (congrArg Prod.fst (congrFun hEq 1)).trans
                (congrArg Prod.fst (congrFun hEq 0)).symm
          let b : Fin (k' + 1) → B := fun i ↦ (f i).2
          have hfb : ∀ i : Fin (k' + 1), f i = (M, b i) := fun i ↦ Prod.ext (hM_eq i) rfl
          have hforb := (isColoredCliqueFree_iff Forb hB).mp hB_cf (k' + 1) b
            (fun i j hij ↦ by
              have := hflt i j hij; rw [hfb i, hfb j] at this
              exact (@map_rel_pair c B P₀ _ instP₀ (ιM M) ltR (b i) (b j)).mp this)
            (fun i j hij ↦ (hB.toSimpleGraph_adj _ _).mpr
              ((@map_rel_pair c B P₀ _ instP₀ (ιM M) adjR (b i) (b j)).mp
                (by have h := hfadj i j hij; rw [hfb i, hfb j] at h; exact h)))
          have hcol_eq : (fun i ↦ (hP₀_col (f i)).exists.choose) =
              fun i ↦ hB.vertexColor (b i) := funext fun i ↦ by
            have hk := (@map_rel_unary c B P₀ _ instP₀ (ιM M) (hB.vertexColor (b i)) (b i)).mpr
              (hB.relMap_col_vertexColor (b i))
            change instP₀.RelMap (colR (hB.vertexColor (b i))) ![(M, b i)] at hk
            rw [← hfb i] at hk
            exact ((hP₀_col (f i)).unique hk (hP₀_col (f i)).exists.choose_spec).symm
          rwa [hcol_eq] }
  obtain ⟨P, hPfin, instP, π, hP, hPmono⟩ := exists_filtered_partite_list A P₀ π₀ hP₀
    (fun Q _ instQ πQ hQ S hS ↦ hStep N Q πQ hQ S hS hrpos)
    (Finset.univ : Finset {S : Finset (Fin N) // S.card = k}).toList
  have hP_arrow : @RelPartitionArrow L A B P _ _ instP r := by
    rw [relPartitionArrow_iff]; intro χ
    obtain ⟨γ, _, hγmono⟩ := hPmono χ
    let colR : {S : Finset (Fin N) // S.card = k} → Fin r := fun S ↦
      if h : ∃ f : @Language.Embedding L A P₀ _ instP₀, Finset.univ.image (π₀ ∘ f) = S.1 then
        χ (γ.comp h.choose) else ⟨0, hrpos⟩
    obtain ⟨c₀, M, hMcard, hMmono⟩ := Finset.isHypergraphRamsey_iff.mp hN colR
    refine ⟨γ.comp (ιM ⟨M, hMcard⟩), fun f₁ f₂ ↦ ?_⟩
    have hval : ∀ f : A ↪[L] B, χ ((γ.comp (ιM ⟨M, hMcard⟩)).comp f) = c₀ := fun f ↦ by
      let g : @Language.Embedding L A P₀ _ instP₀ := (ιM ⟨M, hMcard⟩).comp f
      let S : Finset (Fin N) := Finset.univ.image (π₀ ∘ g)
      have hScard : S.card = k := (image_card_and_eq_orderIso hA.1 π₀ hπ₀ g).1
      have hSsub : S ⊆ M := fun x hx ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact (M.orderIsoOfFin hMcard (eB.symm (f a))).2
      have hex : ∃ h : @Language.Embedding L A P₀ _ instP₀, Finset.univ.image (π₀ ∘ h) = S :=
        ⟨g, rfl⟩
      have hmono_eq := hγmono ⟨S, hScard⟩ (Finset.mem_toList.mpr (Finset.mem_univ _)) g hex.choose
        rfl hex.choose_spec
      have hcol_eq : colR ⟨S, hScard⟩ = χ (γ.comp hex.choose) := by simp [colR, hex]
      have hMc : colR ⟨S, hScard⟩ = c₀ := Finset.isUniformMono_iff.mp hMmono S hScard hSsub
      simpa [Language.Embedding.comp_assoc, g] using hmono_eq.trans (hcol_eq.symm.trans hMc)
    rw [hval f₁, hval f₂]
  obtain ⟨instC, hC, hCcf, hCarrow⟩ :=
    exists_linear_extension_partite A B P hA hB π hP hP_arrow
  exact ⟨P, hPfin, instC, hC, hCcf, hCarrow⟩

/-- Categorical-product Partite Lemma for irreducible pattern `A`, preserving `Forb`. -/
private lemma exists_coloredOrderedPartite_of_isIrreducible {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A BS : Type) [Finite A] [Finite BS]
    [(coloredOrderedGraphLang c).Structure A] [instBS : (coloredOrderedGraphLang c).Structure BS]
    (hA : IsColoredOrderedGraph c A) (hA_irr : hA.IsIrreducible)
    (πB : BS → A)
    (hBS : @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) BS instBS πB)
    (r : ℕ) :
    ∃ (D : Type) (_ : Fintype D) (instD : (coloredOrderedGraphLang c).Structure D)
      (πD : D → A) (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
      (φ : Λ → @Language.Embedding (coloredOrderedGraphLang c) BS D instBS instD),
      @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) D instD πD ∧
      (∀ l b, πD (φ l b) = πB b) ∧
      ∀ χ : (@Language.Embedding (coloredOrderedGraphLang c) A D _ instD) → Fin r,
        ∃ l : Λ, ∀ t₁ t₂ : @Language.Embedding (coloredOrderedGraphLang c) A BS _ instBS,
          (∀ a, πB (t₁ a) = a) → (∀ a, πB (t₂ a) = a) →
          χ ((φ l).comp t₁) = χ ((φ l).comp t₂) := by
  classical
  let L := coloredOrderedGraphLang c
  let ltR := coloredOrderedGraphLt c
  let adjR := coloredOrderedGraphAdj c
  let colR := coloredOrderedGraphCol c
  have : Fintype A := Fintype.ofFinite A
  have : Fintype BS := Fintype.ofFinite BS
  let colBS : BS → Fin c := fun b ↦ (hBS.hcol b).exists.choose
  have hcolBS_iff : ∀ b k, instBS.RelMap (colR k) ![b] ↔ k = colBS b := fun b k ↦
    ⟨fun hk ↦ (hBS.hcol b).unique hk (hBS.hcol b).exists.choose_spec,
      fun hk ↦ hk ▸ (hBS.hcol b).exists.choose_spec⟩
  let T : Type := {t : @Language.Embedding L A BS _ instBS // ∀ a, πB (t a) = a}
  by_cases hT : Nonempty T
  · have hTfin : Finite T :=
      Finite.of_injective (fun t : T ↦ (t.1 : A → BS))
        (fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h))
    obtain ⟨ι, hιfin, hι⟩ :=
      Combinatorics.Line.exists_mono_in_high_dimension T (Option (Fin r))
    obtain ⟨l₀, -⟩ := hι (fun _ ↦ none)
    obtain ⟨i₀_ι, -⟩ := l₀.proper
    have hLne : Nonempty (Combinatorics.Line T ι) := ⟨l₀⟩
    have hLfin : Finite (Combinatorics.Line T ι) := by
      have : Fintype T := Fintype.ofFinite T
      exact Finite.of_injective (fun l : Combinatorics.Line T ι ↦ l.idxFun)
        (fun _ _ h ↦ Combinatorics.Line.ext h)
    have hLfintype : Fintype (Combinatorics.Line T ι) := Fintype.ofFinite _
    let InImg (b : BS) : Prop := ∃ t : T, t.1 (πB b) = b
    let Fiber (a : A) : Type := {b : BS // πB b = a ∧ InImg b}
    let D : Type := (Σ a : A, ι → Fiber a) ⊕ (Combinatorics.Line T ι × {b : BS // ¬ InImg b})
    let πD : D → A := Sum.elim Sigma.fst (fun p ↦ πB p.2.1)
    let colD : D → Fin c := Sum.elim (fun p ↦ hA.vertexColor p.1) (fun p ↦ colBS p.2.1)
    let eFun (w : ι → T) (a : A) : D :=
      Sum.inl ⟨a, fun i ↦ ⟨(w i).1 a, (w i).2 a, w i, by rw [(w i).2 a]⟩⟩
    let φFun (l : Combinatorics.Line T ι) (b : BS) : D :=
      if h : InImg b then
        Sum.inl ⟨πB b, fun i ↦ match l.idxFun i with
          | none => ⟨b, rfl, h⟩
          | some s => ⟨s.1 (πB b), s.2 (πB b), s, by rw [s.2 (πB b)]⟩⟩
      else Sum.inr (l, ⟨b, h⟩)
    have hπD_φ : ∀ l b, πD (φFun l b) = πB b := fun l b ↦ by
      by_cases hb : InImg b <;> simp [φFun, πD, hb]
    have hφ_comp_t : ∀ (l : Combinatorics.Line T ι) (t : T) (a : A),
        φFun l (t.1 a) = eFun (l t) a := fun l t a ↦ by
      have hin : InImg (t.1 a) := ⟨t, by rw [t.2 a]⟩
      have hπ : πB (t.1 a) = a := t.2 a
      simp only [φFun, eFun, hin, dite_true]
      refine congrArg Sum.inl (Sigma.ext hπ (Function.hfunext rfl fun i _ hij ↦ ?_))
      subst hij
      have hfib_heq : ∀ {a₁ a₂ : A}, a₁ = a₂ → ∀ (u : Fiber a₁) (v : Fiber a₂),
          u.1 = v.1 → HEq u v := by rintro a₁ _ rfl ⟨u, hu⟩ ⟨v, hv⟩ rfl; rfl
      refine hfib_heq hπ _ _ ?_
      cases hi : l.idxFun i <;> simp [Combinatorics.Line.coe_apply, hi, hπ]
    have hφ_inj : ∀ l : Combinatorics.Line T ι, Function.Injective (φFun l) := fun l b₁ b₂ h ↦ by
      by_cases h₁ : InImg b₁ <;> by_cases h₂ : InImg b₂
      · simp only [φFun, h₁, h₂, dite_true] at h
        obtain ⟨i₀, hi₀⟩ := l.proper
        have hval := congrArg (fun p : (a : A) × (ι → Fiber a) ↦ (p.2 i₀).1) (Sum.inl.inj h)
        simpa [hi₀] using hval
      · simp [φFun, h₁, h₂] at h
      · simp [φFun, h₁, h₂] at h
      · simp only [φFun, h₁, h₂, dite_false] at h
        exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj h)).2
    have hcol_inImg : ∀ b : BS, InImg b → colBS b = hA.vertexColor (πB b) := by
      rintro b ⟨t, ht⟩
      have h1 : instBS.RelMap (colR (hA.vertexColor (πB b))) ![t.1 (πB b)] :=
        (@map_rel_unary c A BS _ instBS t.1 (hA.vertexColor (πB b)) (πB b)).mpr
          (hA.relMap_col_vertexColor (πB b))
      rw [ht] at h1
      exact ((hcolBS_iff b _).mp h1).symm
    have hφ_col : ∀ l b, colD (φFun l b) = colBS b := fun l b ↦ by
      by_cases hb : InImg b
      · simp [φFun, colD, hb, hcol_inImg b hb]
      · simp [φFun, colD, hb]
    let adjD : D → D → Prop
      | Sum.inl p₁, Sum.inl p₂ =>
          p₁.1 ≠ p₂.1 ∧ ∀ i : ι, instBS.RelMap adjR ![(p₁.2 i).1, (p₂.2 i).1]
      | Sum.inl p₁, Sum.inr (l₂, b₂) =>
          ∃ b₁ : BS, InImg b₁ ∧ πB b₁ = p₁.1 ∧ instBS.RelMap adjR ![b₁, b₂.1] ∧
            ∀ i : ι, (p₁.2 i).1 = match l₂.idxFun i with | none => b₁ | some s => s.1 p₁.1
      | Sum.inr (l₁, b₁), Sum.inl p₂ =>
          ∃ b₂ : BS, InImg b₂ ∧ πB b₂ = p₂.1 ∧ instBS.RelMap adjR ![b₁.1, b₂] ∧
            ∀ i : ι, (p₂.2 i).1 = match l₁.idxFun i with | none => b₂ | some s => s.1 p₂.1
      | Sum.inr (l₁, b₁), Sum.inr (l₂, b₂) =>
          l₁ = l₂ ∧ instBS.RelMap adjR ![b₁.1, b₂.1]
    have hadjD_irrefl : ∀ u : D, ¬ adjD u u := fun u h ↦ by
      cases u with | inl _ => exact h.1 rfl | inr p => exact hBS.hirrefl p.2.1 h.2
    have hadjD_symm : ∀ u v : D, adjD u v → adjD v u := fun u v h ↦ by
      cases u with
      | inl _ => cases v with
        | inl _ => exact ⟨h.1.symm, fun i ↦ hBS.hsymm _ _ (h.2 i)⟩
        | inr p₂ => exact let ⟨b₁, hb₁, hπ₁, hadj12, hfib⟩ := h
          ⟨b₁, hb₁, hπ₁, hBS.hsymm _ _ hadj12, hfib⟩
      | inr p₁ => cases v with
        | inl _ => exact let ⟨b₂, hb₂, hπ₂, hadj12, hfib⟩ := h
          ⟨b₂, hb₂, hπ₂, hBS.hsymm _ _ hadj12, hfib⟩
        | inr _ => exact ⟨h.1.symm, hBS.hsymm _ _ h.2⟩
    have hadjD_π : ∀ u v : D, adjD u v → πD u ≠ πD v := fun u v h hEq ↦ by
      have hBS_π_ne : ∀ x y : BS, instBS.RelMap adjR ![x, y] → πB x ≠ πB y :=
        fun x y hxy hπxy ↦ (hBS.hadj_lt x y hxy).elim
          (fun hlt ↦ hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt x y hlt))
          (fun hgt ↦ hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt y x hgt))
      cases u with
      | inl _ => cases v with
        | inl _ => exact h.1 hEq
        | inr p₂ =>
          rcases h with ⟨b₁, _, hπ₁, hadj12, _⟩
          exact hBS_π_ne b₁ p₂.2.1 hadj12 (hπ₁.trans hEq)
      | inr p₁ => cases v with
        | inl _ =>
          rcases h with ⟨b₂, _, hπ₂, hadj12, _⟩
          exact hBS_π_ne p₁.2.1 b₂ hadj12 (hEq.trans hπ₂.symm)
        | inr p₂ => exact hBS_π_ne p₁.2.1 p₂.2.1 h.2 hEq
    have hφ_adj : ∀ l x y, adjD (φFun l x) (φFun l y) ↔ instBS.RelMap adjR ![x, y] := by
      intro l x y
      by_cases hx : InImg x <;> by_cases hy : InImg y
      · simp only [φFun, hx, hy, dite_true, adjD]
        refine ⟨fun ⟨_, hfor⟩ ↦ ?_, fun hxy ↦ ⟨fun hπxy ↦ ?_, fun i ↦ ?_⟩⟩
        · obtain ⟨i, hi⟩ := l.proper; simpa [hi] using hfor i
        · rcases hBS.hadj_lt x y hxy with hlt | hgt
          · exact hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt x y hlt)
          · exact hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt y x hgt)
        · cases hi : l.idxFun i with
          | none => exact hxy
          | some s =>
            have hπne : πB x ≠ πB y := fun hπxy ↦ (hBS.hadj_lt x y hxy).elim
              (fun hlt ↦ hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt x y hlt))
              (fun hgt ↦ hA.1.irrefl (πB y) (hπxy ▸ hBS.hlt y x hgt))
            exact (@map_rel_pair c A BS _ instBS s.1 adjR (πB x) (πB y)).mpr
              ((hA.toSimpleGraph_adj _ _).mp ((hA.isIrreducible_iff.mp hA_irr) _ _ hπne))
      · simp only [φFun, hx, hy, dite_true, dite_false, adjD]
        refine ⟨?_, fun hxy ↦ ⟨x, hx, rfl, hxy, fun i ↦ by cases l.idxFun i <;> rfl⟩⟩
        rintro ⟨b₁, _, _, hadj12, hfib⟩
        obtain ⟨i, hi⟩ := l.proper; have hxi := hfib i; simp only [hi] at hxi; exact hxi ▸ hadj12
      · simp only [φFun, hx, hy, dite_false, dite_true, adjD]
        refine ⟨?_, fun hxy ↦ ⟨y, hy, rfl, hxy, fun i ↦ by cases l.idxFun i <;> rfl⟩⟩
        rintro ⟨b₂, _, _, hadj12, hfib⟩
        obtain ⟨i, hi⟩ := l.proper; have hyi := hfib i; simp only [hi] at hyi; exact hyi ▸ hadj12
      · simp [φFun, hx, hy, adjD]
    have he_adj : ∀ w a₁ a₂, adjD (eFun w a₁) (eFun w a₂) ↔ RelMap adjR ![a₁, a₂] := by
      intro w a₁ a₂; simp only [eFun, adjD]
      refine ⟨fun ⟨hne, _⟩ ↦
          (hA.toSimpleGraph_adj _ _).mp ((hA.isIrreducible_iff.mp hA_irr) a₁ a₂ hne),
        fun ha ↦ ⟨fun heq ↦ hA.adj_irrefl a₂ (heq ▸ ha), ?_⟩⟩
      exact fun i ↦ (@map_rel_pair c A BS _ instBS (w i).1 adjR a₁ a₂).mpr ha
    let ltBase (u v : D) : Prop :=
      (∃ (l : Combinatorics.Line T ι) (x y : BS), instBS.RelMap ltR ![x, y] ∧
        u = φFun l x ∧ v = φFun l y) ∨
      (∃ (w : ι → T) (a₁ a₂ : A), RelMap ltR ![a₁, a₂] ∧ u = eFun w a₁ ∧ v = eFun w a₂)
    let ltD (u v : D) : Prop := ltBase u v ∨ (adjD u v ∧ RelMap ltR ![πD u, πD v])
    have hltD_π : ∀ u v : D, ltD u v → RelMap ltR ![πD u, πD v] := by
      rintro u v ((⟨l, x, y, hlt, rfl, rfl⟩ | ⟨w, a₁, a₂, hlt, rfl, rfl⟩) | ⟨_, hlt⟩)
      · rw [hπD_φ, hπD_φ]; exact hBS.hlt x y hlt
      · exact hlt
      · exact hlt
    have hltD_adj_lt : ∀ u v : D, adjD u v → ltD u v ∨ ltD v u := fun u v hadj ↦ by
      rcases hA.1.trichotomous (πD u) (πD v) with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hadj, hlt⟩)
      · exact (hadjD_π u v hadj heq).elim
      · exact Or.inr (Or.inr ⟨hadjD_symm u v hadj, hgt⟩)
    have hφ_lt : ∀ l x y, ltD (φFun l x) (φFun l y) ↔ instBS.RelMap ltR ![x, y] := by
      intro l x y
      refine ⟨?_, fun hlt ↦ Or.inl (Or.inl ⟨l, x, y, hlt, rfl, rfl⟩)⟩
      rintro ((⟨l', x', y', hxy', hx, hy⟩ | ⟨w, a₁, a₂, ha, hx, hy⟩) | ⟨hadj, hltπ⟩)
      · by_cases hxin : InImg x
        · by_cases hyin : InImg y
          · have hx'in : InImg x' := by by_contra hn; simp [φFun, hxin, hn] at hx
            have hy'in : InImg y' := by by_contra hn; simp [φFun, hyin, hn] at hy
            simp only [φFun, hxin, hx'in, hyin, hy'in, dite_true] at hx hy
            obtain ⟨i₀, hi₀⟩ := l.proper
            have hfx := congrArg (fun p : (a : A) × (ι → Fiber a) ↦ (p.2 i₀).1) (Sum.inl.inj hx)
            have hfy := congrArg (fun p : (a : A) × (ι → Fiber a) ↦ (p.2 i₀).1) (Sum.inl.inj hy)
            simp only [hi₀] at hfx hfy
            cases hl' : l'.idxFun i₀ with
            | none => simp only [hl'] at hfx hfy; exact hfx ▸ hfy ▸ hxy'
            | some s =>
              simp only [hl'] at hfx hfy; rw [hfx, hfy]
              exact (@map_rel_pair c A BS _ instBS s.1 ltR (πB x') (πB y')).mpr (hBS.hlt x' y' hxy')
          · have hy'in : ¬ InImg y' := fun hin ↦ by simp [φFun, hyin, hin] at hy
            have hy_inr := hy; simp only [φFun, hyin, hy'in, dite_false] at hy_inr
            obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj hy_inr)).1
            rw [hφ_inj l hx, hφ_inj l hy]; exact hxy'
        · have hx'in : ¬ InImg x' := fun hin ↦ by simp [φFun, hxin, hin] at hx
          have hx_inr := hx; simp only [φFun, hxin, hx'in, dite_false] at hx_inr
          obtain rfl : l = l' := (Prod.mk.inj (Sum.inr.inj hx_inr)).1
          rw [hφ_inj l hx, hφ_inj l hy]; exact hxy'
      · have hxin : InImg x := by by_contra hn; simp [φFun, hn, eFun] at hx
        have hyin : InImg y := by by_contra hn; simp [φFun, hn, eFun] at hy
        simp only [φFun, hxin, hyin, dite_true, eFun] at hx hy
        obtain ⟨i₀, hi₀⟩ := l.proper
        have hfx := congrArg (fun p : (a : A) × (ι → Fiber a) ↦ (p.2 i₀).1) (Sum.inl.inj hx)
        have hfy := congrArg (fun p : (a : A) × (ι → Fiber a) ↦ (p.2 i₀).1) (Sum.inl.inj hy)
        simp only [hi₀] at hfx hfy; rw [hfx, hfy]
        exact (@map_rel_pair c A BS _ instBS (w i₀).1 ltR a₁ a₂).mpr ha
      · have hadjBS : instBS.RelMap adjR ![x, y] := (hφ_adj l x y).mp hadj
        rcases hBS.hadj_lt x y hadjBS with hlt | hgt
        · exact hlt
        · rw [hπD_φ, hπD_φ] at hltπ
          exact (hA.1.asymm hltπ (hBS.hlt y x hgt)).elim
    have he_lt : ∀ w a₁ a₂, ltD (eFun w a₁) (eFun w a₂) ↔ RelMap ltR ![a₁, a₂] := fun w a₁ a₂ ↦
      ⟨fun h ↦ hltD_π (eFun w a₁) (eFun w a₂) h,
        fun h ↦ Or.inl (Or.inr ⟨w, a₁, a₂, h, rfl, rfl⟩)⟩
    let instD : L.Structure D :=
      { funMap := fun {_} ↦ isEmptyElim
        RelMap := fun {k} R x ↦
          match k, R, x with
          | 0, r, _ => Empty.elim r
          | 1, k', x => colD (x 0) = k'
          | 2, .lt, x => ltD (x 0) (x 1)
          | 2, .adj, x => adjD (x 0) (x 1)
          | _ + 3, r, _ => Empty.elim r }
    have hD_col : ∀ u : D, ∃! k : Fin c, instD.RelMap (colR k) ![u] := fun u ↦
      ⟨colD u, rfl, fun _ hk ↦ hk.symm⟩
    have hD_forb : ∀ (k : ℕ) (f : Fin k → D),
        (∀ i j : Fin k, i < j → instD.RelMap ltR ![f i, f j]) →
        (∀ i j : Fin k, i ≠ j → instD.RelMap adjR ![f i, f j]) →
        ¬ Forb k (fun i ↦ (hD_col (f i)).exists.choose) := by
      intro k f hflt hfadj
      have hcol_eq : (fun i ↦ (hD_col (f i)).exists.choose) = fun i ↦ colD (f i) :=
        funext fun i ↦ ((hD_col (f i)).unique rfl (hD_col (f i)).exists.choose_spec).symm
      rw [hcol_eq]
      rcases k with _ | k
      · exact (show ¬ Forb 0 (fun i ↦ colD (f i)) from by
          convert hBS.hforb 0 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i))
      · by_cases hR : ∃ (j₀ : Fin (k + 1)) (l : Combinatorics.Line T ι)
            (b₀ : {b : BS // ¬ InImg b}), f j₀ = Sum.inr (l, b₀)
        · obtain ⟨j₀, l, b₀, hj₀⟩ := hR
          have hfac : ∀ j : Fin (k + 1), ∃ b : BS, f j = φFun l b := fun j ↦ by
            by_cases hj : j = j₀
            · subst hj; exact ⟨b₀.1, by simp [φFun, b₀.2, hj₀]⟩
            · have hadj := hfadj j j₀ hj
              cases hfj : f j with
              | inl p =>
                rw [hfj, hj₀] at hadj
                rcases hadj with ⟨b, hb_in, hπb, _, hfib⟩
                refine ⟨b, ?_⟩
                simp only [φFun, hb_in, dite_true]
                rcases p with ⟨a, fp⟩; dsimp only at hπb hfib ⊢; subst hπb
                exact congrArg Sum.inl (congrArg (Sigma.mk _) (funext fun i ↦
                  Subtype.ext ((hfib i).trans (by cases l.idxFun i <;> rfl))))
              | inr p =>
                rcases p with ⟨l', b'⟩
                rw [hfj, hj₀] at hadj
                obtain rfl : l' = l := hadj.1
                exact ⟨b'.1, by simp [φFun, b'.2]⟩
          choose b hb using hfac
          have hforb := hBS.hforb (k + 1) b
            (fun i j hij ↦ by
              have := hflt i j hij; rw [hb i, hb j] at this
              exact (hφ_lt l (b i) (b j)).mp this)
            (fun i j hij ↦ by
              have := hfadj i j hij; rw [hb i, hb j] at this
              exact (hφ_adj l (b i) (b j)).mp this)
          rwa [show (fun i ↦ colD (f i)) = fun i ↦ (hBS.hcol (b i)).exists.choose from
            funext fun i ↦ (by rw [hb i, hφ_col])]
        · push Not at hR
          have hfac : ∀ j : Fin (k + 1), ∃ p : (Σ a : A, ι → Fiber a), f j = Sum.inl p :=
            fun j ↦ by
            cases hfj : f j with
            | inl p => exact ⟨p, rfl⟩
            | inr p => exact (hR j p.1 p.2 hfj).elim
          choose p hp using hfac
          let b : Fin (k + 1) → BS := fun j ↦ ((p j).2 i₀_ι).1
          have hforb := hBS.hforb (k + 1) b
            (fun i j hij ↦ by
              have hadj_ij : adjD (f i) (f j) := hfadj i j hij.ne
              rw [hp i, hp j] at hadj_ij
              have hadjBS : instBS.RelMap adjR ![b i, b j] := hadj_ij.2 i₀_ι
              have hltπ : RelMap ltR ![(p i).1, (p j).1] := by
                have := hltD_π (f i) (f j) (hflt i j hij)
                simpa [hp i, hp j, πD] using this
              rcases hBS.hadj_lt (b i) (b j) hadjBS with hlt | hgt
              · exact hlt
              · have hπi : πB (b i) = (p i).1 := ((p i).2 i₀_ι).2.1
                have hπj : πB (b j) = (p j).1 := ((p j).2 i₀_ι).2.1
                exact (hA.1.asymm hltπ (hπi ▸ hπj ▸ hBS.hlt (b j) (b i) hgt)).elim)
            (fun i j hij ↦ by
              have hadj_ij : adjD (f i) (f j) := hfadj i j hij
              rw [hp i, hp j] at hadj_ij
              exact hadj_ij.2 i₀_ι)
          have hcol_eq : (fun j ↦ colD (f j)) =
              fun j ↦ (hBS.hcol (b j)).exists.choose := funext fun j ↦ by
            have hin : InImg (b j) := ((p j).2 i₀_ι).2.2
            have hπb : πB (b j) = (p j).1 := ((p j).2 i₀_ι).2.1
            rw [hp j]; simp only [colD, Sum.elim_inl]
            exact (congrArg hA.vertexColor hπb.symm).trans (hcol_inImg (b j) hin).symm
          rwa [hcol_eq]
    let φEmb (l : Combinatorics.Line T ι) : @Language.Embedding L BS D instBS instD :=
      { toFun := φFun l, inj' := hφ_inj l, map_fun' := fun {_} fn ↦ isEmptyElim fn
        map_rel' := fun {k} R x ↦ by
          match k, R with
          | 0, r => exact Empty.elim r
          | 1, c' =>
            rw [fun_fin1_eq x]
            change colD (φFun l (x 0)) = c' ↔ instBS.RelMap (colR c') ![x 0]
            rw [hφ_col, hcolBS_iff (x 0) c']; exact eq_comm
          | 2, .lt => rw [fun_fin2_eq x]; exact hφ_lt l (x 0) (x 1)
          | 2, .adj => rw [fun_fin2_eq x]; exact hφ_adj l (x 0) (x 1)
          | _ + 3, r => exact Empty.elim r }
    let eEmb (w : ι → T) : @Language.Embedding L A D _ instD :=
      { toFun := eFun w, inj' := fun a₁ a₂ h ↦ by simpa [πD, eFun] using congrArg πD h
        map_fun' := fun {_} fn ↦ isEmptyElim fn
        map_rel' := fun {k} R x ↦ by
          match k, R with
          | 0, r => exact Empty.elim r
          | 1, c' =>
            rw [fun_fin1_eq x]
            change hA.vertexColor (x 0) = c' ↔ RelMap (colR c') ![x 0]
            rw [hA.relMap_col_iff (x 0) c']; exact eq_comm
          | 2, .lt => rw [fun_fin2_eq x]; exact he_lt w (x 0) (x 1)
          | 2, .adj => rw [fun_fin2_eq x]; exact he_adj w (x 0) (x 1)
          | _ + 3, r => exact Empty.elim r }
    refine ⟨D, inferInstance, instD, πD, Combinatorics.Line T ι, hLfintype, hLne, φEmb,
      ⟨hltD_π, hadjD_irrefl, hadjD_symm, hltD_adj_lt, hD_col, hD_forb⟩, hπD_φ, ?_⟩
    intro χ
    obtain ⟨l, c₀, hl⟩ := hι (fun w ↦ some (χ (eEmb w)))
    refine ⟨l, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
    let t₁ : T := ⟨f₁, hf₁⟩; let t₂ : T := ⟨f₂, hf₂⟩
    have h1 : (φEmb l).comp f₁ = eEmb (l t₁) := Language.Embedding.ext fun a ↦ hφ_comp_t l t₁ a
    have h2 : (φEmb l).comp f₂ = eEmb (l t₂) := Language.Embedding.ext fun a ↦ hφ_comp_t l t₂ a
    rw [h1, h2]
    exact Option.some_injective _ ((hl t₁).trans (hl t₂).symm)
  · refine ⟨BS, inferInstance, instBS, πB, Unit, inferInstance, ⟨()⟩,
      fun _ ↦ Language.Embedding.refl L BS, hBS, fun _ _ ↦ rfl,
      fun _ ↦ ⟨(), fun f₁ _ hf₁ _ ↦ (hT ⟨⟨f₁, hf₁⟩⟩).elim⟩⟩

/-- Filtered relational Partite Lemma for patterns of size `≤ 2`, preserving `Forb`. -/
private lemma exists_coloredOrderedPartite_of_card_le_two {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A BS : Type) [Fintype A] [Finite BS]
    [(coloredOrderedGraphLang c).Structure A] [instBS : (coloredOrderedGraphLang c).Structure BS]
    (hA : IsColoredOrderedGraph c A) (hcard : Fintype.card A ≤ 2)
    (hno0 : ¬ Forb 0 Fin.elim0)
    (πB : BS → A)
    (hBS : @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) BS instBS πB)
    {r : ℕ} (hr : 0 < r) :
    ∃ (D' : Type) (_ : Fintype D') (instD' : (coloredOrderedGraphLang c).Structure D')
      (πD' : D' → A) (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
      (φ' : Λ → @Language.Embedding (coloredOrderedGraphLang c) BS D' instBS instD'),
      @PartiteInv c Forb A (fun a b ↦ RelMap (coloredOrderedGraphLt c) ![a, b]) D' instD' πD' ∧
      (∀ l b, πD' (φ' l b) = πB b) ∧
      ∀ χ : (@Language.Embedding (coloredOrderedGraphLang c) A D' _ instD') → Fin r,
        ∃ l : Λ, ∀ t₁ t₂ : @Language.Embedding (coloredOrderedGraphLang c) A BS _ instBS,
          (∀ a, πB (t₁ a) = a) → (∀ a, πB (t₂ a) = a) →
          χ ((φ' l).comp t₁) = χ ((φ' l).comp t₂) := by
  classical
  let L := coloredOrderedGraphLang c
  let ltR := coloredOrderedGraphLt c
  let adjR := coloredOrderedGraphAdj c
  let colR := coloredOrderedGraphCol c
  have : Fintype BS := Fintype.ofFinite BS
  obtain ⟨D, hDfin, instD, πD, Λ, hΛfin, hΛne, φ, hπD, hφπ, hmono⟩ :=
    exists_relational_partite_lemma ltR A BS πB hBS.hlt r
  let D' : Type :=
    {d : D // ∃ k : Fin c, instD.RelMap (colR k) ![d] ∧
      (∀ k', instD.RelMap (colR k') ![d] → k' = k) ∧ ¬ Forb 1 ![k]}
  let colD' : D' → Fin c := fun u ↦ u.2.choose
  have hcolD'_iff : ∀ (u : D') (k : Fin c), instD.RelMap (colR k) ![u.1] ↔ k = colD' u :=
    fun u k ↦ ⟨fun hk ↦ u.2.choose_spec.2.1 k hk, fun hk ↦ hk ▸ u.2.choose_spec.1⟩
  let adjD' (u v : D') : Prop :=
    (instD.RelMap adjR ![u.1, v.1] ∨ instD.RelMap adjR ![v.1, u.1]) ∧
    (instD.RelMap ltR ![u.1, v.1] ∨ instD.RelMap ltR ![v.1, u.1]) ∧
    (instD.RelMap ltR ![u.1, v.1] → ¬ Forb 2 ![colD' u, colD' v]) ∧
    (instD.RelMap ltR ![v.1, u.1] → ¬ Forb 2 ![colD' v, colD' u])
  have hadjD'_symm : ∀ u v : D', adjD' u v → adjD' v u := fun _ _ ⟨h1, h2, h3, h4⟩ ↦
    ⟨h1.symm, h2.symm, h4, h3⟩
  have hadjD'_π : ∀ u v : D', adjD' u v → πD u.1 ≠ πD v.1 := fun u v ⟨_, hlt, _, _⟩ hEq ↦ by
    rcases hlt with h | h
    · exact hA.1.irrefl (πD v.1) (hEq ▸ hπD u.1 v.1 h)
    · exact hA.1.irrefl (πD v.1) (hEq ▸ hπD v.1 u.1 h)
  have hadjD'_irrefl : ∀ u : D', ¬ adjD' u u := fun u hu ↦ hadjD'_π u u hu rfl
  let instD' : L.Structure D' :=
    { funMap := fun {_} ↦ isEmptyElim
      RelMap := fun {k} R x ↦
        match k, R, x with
        | 0, r, _ => Empty.elim r
        | 1, k', x => instD.RelMap (colR k') ![(x 0).1]
        | 2, .lt, x => instD.RelMap ltR ![(x 0).1, (x 1).1]
        | 2, .adj, x => adjD' (x 0) (x 1)
        | _ + 3, r, _ => Empty.elim r }
  have hD'_col : ∀ u : D', ∃! k : Fin c, instD'.RelMap (colR k) ![u] := fun u ↦
    ⟨colD' u, u.2.choose_spec.1, fun k' hk' ↦ u.2.choose_spec.2.1 k' hk'⟩
  have hD'_forb : ∀ (k : ℕ) (f : Fin k → D'),
      (∀ i j : Fin k, i < j → instD'.RelMap ltR ![f i, f j]) →
      (∀ i j : Fin k, i ≠ j → instD'.RelMap adjR ![f i, f j]) →
      ¬ Forb k (fun i ↦ (hD'_col (f i)).exists.choose) := by
    intro k f hflt hfadj
    have hcol_eq : (fun i ↦ (hD'_col (f i)).exists.choose) = fun i ↦ colD' (f i) :=
      funext fun i ↦ ((hD'_col (f i)).unique ((f i).2.choose_spec.1)
        ((hD'_col (f i)).exists.choose_spec)).symm
    rw [hcol_eq]
    have hpinj : Function.Injective (fun i ↦ πD (f i).1) := fun i j hij ↦ by
      dsimp only at hij
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hA.1.irrefl (πD (f j).1) (hij ▸ hπD (f i).1 (f j).1 (hflt i j h))).elim
      · rfl
      · exact (hA.1.irrefl (πD (f i).1) (hij ▸ hπD (f j).1 (f i).1 (hflt j i h))).elim
    have hkle : k ≤ 2 :=
      (by simpa using Fintype.card_le_of_injective _ hpinj : k ≤ Fintype.card A).trans hcard
    rcases k with _ | _ | _ | k
    · rw [show (fun i : Fin 0 ↦ colD' (f i)) = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
      exact hno0
    · rw [show (fun i : Fin 1 ↦ colD' (f i)) = ![colD' (f 0)] from fun_fin1_eq _]
      exact (f 0).2.choose_spec.2.2
    · rw [show (fun i : Fin 2 ↦ colD' (f i)) = ![colD' (f 0), colD' (f 1)] from fun_fin2_eq _]
      exact (hfadj 0 1 (by decide)).2.2.1 (hflt 0 1 (by decide))
    · omega
  let colBS : BS → Fin c := fun b ↦ (hBS.hcol b).exists.choose
  have hcolBS_iff : ∀ b k, instBS.RelMap (colR k) ![b] ↔ k = colBS b := fun b k ↦
    ⟨fun hk ↦ (hBS.hcol b).unique hk (hBS.hcol b).exists.choose_spec,
      fun hk ↦ hk ▸ (hBS.hcol b).exists.choose_spec⟩
  have hφ_col_iff : ∀ (l : Λ) (b : BS) (k : Fin c),
      instD.RelMap (colR k) ![φ l b] ↔ instBS.RelMap (colR k) ![b] := fun l b k ↦
    @map_rel_unary c BS D instBS instD (φ l) k b
  have hφ_mem : ∀ (l : Λ) (b : BS),
      ∃ k : Fin c, instD.RelMap (colR k) ![φ l b] ∧
        (∀ k', instD.RelMap (colR k') ![φ l b] → k' = k) ∧ ¬ Forb 1 ![k] := fun l b ↦ by
    refine ⟨colBS b, (hφ_col_iff l b _).mpr ((hcolBS_iff b _).mpr rfl),
      fun k' hk' ↦ (hcolBS_iff b k').mp ((hφ_col_iff l b k').mp hk'), ?_⟩
    have h1 := hBS.hforb 1 ![b]
      (fun i j hij ↦ by fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim)
      (fun i j hij ↦ by fin_cases i; fin_cases j; exact (hij rfl).elim)
    rwa [show (fun i : Fin 1 ↦ (hBS.hcol (![b] i)).exists.choose) = ![colBS b] from
      fun_fin1_eq _] at h1
  let φ' (l : Λ) : @Language.Embedding L BS D' instBS instD' :=
    { toFun := fun b ↦ ⟨φ l b, hφ_mem l b⟩
      inj' := fun _ _ h ↦ (φ l).injective (congrArg Subtype.val h)
      map_fun' := fun {_} f ↦ isEmptyElim f
      map_rel' := fun {k} R x ↦ by
        match k, R with
        | 0, r => exact Empty.elim r
        | 1, k' => rw [fun_fin1_eq x]; exact @map_rel_unary c BS D instBS instD (φ l) k' (x 0)
        | 2, .lt =>
          rw [fun_fin2_eq x]; exact @map_rel_pair c BS D instBS instD (φ l) ltR (x 0) (x 1)
        | 2, .adj =>
          have hcol_φ : ∀ b : BS, colD' ⟨φ l b, hφ_mem l b⟩ = colBS b := fun b ↦
            ((hcolD'_iff ⟨φ l b, hφ_mem l b⟩ (colBS b)).mp
              ((hφ_col_iff l b (colBS b)).mpr ((hcolBS_iff b _).mpr rfl))).symm
          rw [fun_fin2_eq x]
          change adjD' ⟨φ l (x 0), hφ_mem l (x 0)⟩ ⟨φ l (x 1), hφ_mem l (x 1)⟩ ↔
            instBS.RelMap adjR ![x 0, x 1]
          refine ⟨fun ⟨h12, _, _, _⟩ ↦ h12.elim
            ((@map_rel_pair c BS D instBS instD (φ l) adjR (x 0) (x 1)).mp)
            (fun h2 ↦ hBS.hsymm _ _
              ((@map_rel_pair c BS D instBS instD (φ l) adjR (x 1) (x 0)).mp h2)),
            fun huv ↦ ?_⟩
          have hforb2 : ∀ (b₀ b₁ : BS), instBS.RelMap adjR ![b₀, b₁] →
              instBS.RelMap ltR ![b₀, b₁] → ¬ Forb 2 ![colBS b₀, colBS b₁] :=
            fun b₀ b₁ hA' hL' ↦ by
            have h2 := hBS.hforb 2 ![b₀, b₁]
              (fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;>
                  first | exact absurd rfl (ne_of_lt hij)
                        | exact absurd hij (by decide) | exact hL')
              (fun i j hij ↦ by
                fin_cases i <;> fin_cases j <;>
                  first | exact absurd rfl hij | exact hA' | exact hBS.hsymm _ _ hA')
            rwa [show (fun i : Fin 2 ↦ (hBS.hcol (![b₀, b₁] i)).exists.choose) =
                ![colBS b₀, colBS b₁] from fun_fin2_eq _] at h2
          refine ⟨Or.inl ((@map_rel_pair c BS D instBS instD (φ l) adjR (x 0) (x 1)).mpr huv),
            (hBS.hadj_lt _ _ huv).elim
              (fun h ↦ Or.inl ((@map_rel_pair c BS D instBS instD (φ l) ltR (x 0) (x 1)).mpr h))
              (fun h ↦ Or.inr ((@map_rel_pair c BS D instBS instD (φ l) ltR (x 1) (x 0)).mpr h)),
            fun hlt ↦ ?_, fun hlt ↦ ?_⟩
          · rw [hcol_φ (x 0), hcol_φ (x 1)]
            exact hforb2 _ _ huv ((@map_rel_pair c BS D instBS instD (φ l) ltR (x 0) (x 1)).mp hlt)
          · rw [hcol_φ (x 1), hcol_φ (x 0)]
            exact hforb2 _ _ (hBS.hsymm _ _ huv)
              ((@map_rel_pair c BS D instBS instD (φ l) ltR (x 1) (x 0)).mp hlt)
        | _ + 3, r => exact Empty.elim r }
  refine ⟨D', inferInstance, instD', fun u ↦ πD u.1, Λ, hΛfin, hΛne, φ',
    ⟨fun u v h ↦ hπD u.1 v.1 h, hadjD'_irrefl, hadjD'_symm,
      fun _ _ h ↦ h.2.1, hD'_col, hD'_forb⟩, hφπ, fun χ ↦ ?_⟩
  let χD : (@Language.Embedding L A D _ instD) → Fin r := fun f ↦
    if h : ∃ f' : @Language.Embedding L A D' _ instD', ∀ a : A, (f' a).1 = f a then
      χ h.choose else ⟨0, hr⟩
  obtain ⟨l, hl⟩ := hmono χD
  refine ⟨l, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  have hχD_eq : ∀ (t : @Language.Embedding L A BS _ instBS),
      χD ((φ l).comp t) = χ ((φ' l).comp t) := fun t ↦ by
    have hex : ∃ f' : @Language.Embedding L A D' _ instD',
        ∀ a : A, (f' a).1 = ((φ l).comp t) a := ⟨(φ' l).comp t, fun _ ↦ rfl⟩
    have huniq : hex.choose = (φ' l).comp t :=
      Language.Embedding.ext fun a ↦ Subtype.ext (hex.choose_spec a)
    simp only [χD, hex, dite_true, huniq]
  rw [← hχD_eq t₁, ← hχD_eq t₂]; exact hl t₁ t₂ ht₁ ht₂

@[instance_reducible]
private def transportStruct {c : ℕ} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M]
    (e : M ≃ N) : (coloredOrderedGraphLang c).Structure N where
  funMap := fun {_} ↦ isEmptyElim
  RelMap R x := instM.RelMap R (e.symm ∘ x)

private def transportEquiv {c : ℕ} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M] (e : M ≃ N) :
    @Language.Equiv (coloredOrderedGraphLang c) M N instM (transportStruct e) :=
  @Language.Equiv.mk (coloredOrderedGraphLang c) M N instM (transportStruct e) e
    (fun {_} ↦ isEmptyElim)
    (fun {k} R x ↦ by
      change instM.RelMap R (e.symm ∘ (e ∘ x)) ↔ instM.RelMap R x
      rw [show e.symm ∘ (e ∘ x) = x from funext fun i ↦ e.symm_apply_apply (x i)])

private lemma transport_isColoredOrderedGraph {c : ℕ} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M)
    (e : M ≃ N) : @IsColoredOrderedGraph c N (transportStruct e) := by
  let instN := @transportStruct c M N instM e
  refine ⟨(@IsLinearlyOrderedRel.equiv_iff (coloredOrderedGraphLang c)
      (coloredOrderedGraphLt c) M N instM instN (transportEquiv e)).mp hM.1,
    fun y h ↦ ?_, fun y₁ y₂ h ↦ ?_, fun y ↦ ?_⟩
  · change instM.RelMap (coloredOrderedGraphAdj c) (e.symm ∘ ![y, y]) at h
    rw [fun_fin2_eq (e.symm ∘ ![y, y])] at h; exact hM.adj_irrefl (e.symm y) h
  · change instM.RelMap (coloredOrderedGraphAdj c) (e.symm ∘ ![y₁, y₂]) at h
    rw [fun_fin2_eq (e.symm ∘ ![y₁, y₂])] at h
    change instM.RelMap (coloredOrderedGraphAdj c) (e.symm ∘ ![y₂, y₁])
    rw [fun_fin2_eq (e.symm ∘ ![y₂, y₁])]; exact hM.adj_symm _ _ h
  · obtain ⟨k, hk, huniq⟩ := hM.unique_color (e.symm y)
    refine ⟨k, ?_, fun k' hk' ↦ ?_⟩
    · change instM.RelMap (coloredOrderedGraphCol c k) (e.symm ∘ ![y])
      rwa [fun_fin1_eq (e.symm ∘ ![y])]
    · change instM.RelMap (coloredOrderedGraphCol c k') (e.symm ∘ ![y]) at hk'
      rw [fun_fin1_eq (e.symm ∘ ![y])] at hk'; exact huniq k' hk'

private lemma transport_vertexColor {c : ℕ} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M)
    (e : M ≃ N) (y : N) :
    @IsColoredOrderedGraph.vertexColor c N (transportStruct e)
      (transport_isColoredOrderedGraph hM e) y = hM.vertexColor (e.symm y) := by
  have hk := (@IsColoredOrderedGraph.relMap_col_vertexColor c N (transportStruct e)
    (transport_isColoredOrderedGraph hM e) y)
  change instM.RelMap (coloredOrderedGraphCol c _) (e.symm ∘ ![y]) at hk
  rw [fun_fin1_eq (e.symm ∘ ![y])] at hk; exact (hM.relMap_col_iff (e.symm y) _).mp hk

private lemma transport_isIrreducible {c : ℕ} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M)
    (hMirr : hM.IsIrreducible) (e : M ≃ N) :
    @IsColoredOrderedGraph.IsIrreducible c N (transportStruct e)
      (transport_isColoredOrderedGraph hM e) := by
  rw [@IsColoredOrderedGraph.isIrreducible_iff c N (transportStruct e)
    (transport_isColoredOrderedGraph hM e)]
  intro y₁ y₂ hy
  rw [@IsColoredOrderedGraph.toSimpleGraph_adj c N (transportStruct e)
    (transport_isColoredOrderedGraph hM e)]
  change instM.RelMap (coloredOrderedGraphAdj c) (e.symm ∘ ![y₁, y₂])
  rw [fun_fin2_eq (e.symm ∘ ![y₁, y₂])]
  exact (hM.toSimpleGraph_adj _ _).mp
    (hMirr (e.symm y₁) (e.symm y₂) (fun h ↦ hy (e.symm.injective h)))

private lemma transport_isColoredCliqueFree {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop} {M N : Type*}
    [instM : (coloredOrderedGraphLang c).Structure M] (hM : IsColoredOrderedGraph c M)
    (hMcf : IsColoredCliqueFree Forb hM) (e : M ≃ N) :
    @IsColoredCliqueFree c Forb N (transportStruct e)
      (transport_isColoredOrderedGraph hM e) := by
  rw [@isColoredCliqueFree_iff c Forb N (transportStruct e)
    (transport_isColoredOrderedGraph hM e)]
  intro k f hflt hfadj
  have hflt' : ∀ i j : Fin k, i < j →
      instM.RelMap (coloredOrderedGraphLt c) ![e.symm (f i), e.symm (f j)] := fun i j hij ↦ by
    have := hflt i j hij
    change instM.RelMap (coloredOrderedGraphLt c) (e.symm ∘ ![f i, f j]) at this
    rwa [fun_fin2_eq (e.symm ∘ ![f i, f j])] at this
  have hfadj' : ∀ i j : Fin k, i ≠ j → hM.toSimpleGraph.Adj (e.symm (f i)) (e.symm (f j)) :=
    fun i j hij ↦ (hM.toSimpleGraph_adj _ _).mpr <| by
    have := (@IsColoredOrderedGraph.toSimpleGraph_adj c N (transportStruct e)
      (transport_isColoredOrderedGraph hM e) (f i) (f j)).mp (hfadj i j hij)
    change instM.RelMap (coloredOrderedGraphAdj c) (e.symm ∘ ![f i, f j]) at this
    rwa [fun_fin2_eq (e.symm ∘ ![f i, f j])] at this
  have hforb := hMcf k (fun i ↦ e.symm (f i)) hflt' hfadj'
  rwa [show (fun i ↦ @IsColoredOrderedGraph.vertexColor c N (transportStruct e)
      (transport_isColoredOrderedGraph hM e) (f i)) =
      fun i ↦ hM.vertexColor (e.symm (f i)) from
    funext fun i ↦ transport_vertexColor hM e (f i)]

end PartiteConstruction

/-! ### 2. Main Structural Ramsey Theorems -/

section MainTheorems

private theorem exists_orderedColoredCliqueFree_ramsey_of_step {c : ℕ}
    {Forb : (k : ℕ) → (Fin k → Fin c) → Prop}
    (A B : Type*) [Fintype A] [Finite B]
    [instA : (coloredOrderedGraphLang c).Structure A]
    [instB : (coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A) (hB : IsColoredOrderedGraph c B)
    (hB_cf : IsColoredCliqueFree Forb hB) (r : ℕ)
    (hStep : 0 < r →
      let eA := Fintype.equivFin A
      let instA' := transportStruct eA
      ∀ (BS : Type) [Finite BS] [instBS : (coloredOrderedGraphLang c).Structure BS]
        (πB : BS → Fin (Fintype.card A)),
        @PartiteInv c Forb (Fin (Fintype.card A))
          (fun a b ↦ instA'.RelMap (coloredOrderedGraphLt c) ![a, b]) BS instBS πB →
        ∃ (D : Type) (_ : Fintype D) (instD : (coloredOrderedGraphLang c).Structure D)
          (πD : D → Fin (Fintype.card A)) (Λ : Type) (_ : Fintype Λ) (_ : Nonempty Λ)
          (φ : Λ → @Language.Embedding (coloredOrderedGraphLang c) BS D instBS instD),
          @PartiteInv c Forb (Fin (Fintype.card A))
            (fun a b ↦ instA'.RelMap (coloredOrderedGraphLt c) ![a, b]) D instD πD ∧
          (∀ l b, πD (φ l b) = πB b) ∧
          ∀ χ : (@Language.Embedding (coloredOrderedGraphLang c)
              (Fin (Fintype.card A)) D instA' instD) → Fin r,
            ∃ l : Λ, ∀ t₁ t₂ : @Language.Embedding (coloredOrderedGraphLang c)
              (Fin (Fintype.card A)) BS instA' instBS,
              (∀ a, πB (t₁ a) = a) → (∀ a, πB (t₂ a) = a) →
              χ ((φ l).comp t₁) = χ ((φ l).comp t₂)) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      IsColoredCliqueFree Forb hC ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  classical
  have : Fintype B := Fintype.ofFinite B
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let instA' := @transportStruct c _ _ _ eA; let instB' := @transportStruct c _ _ _ eB
  have hA' := transport_isColoredOrderedGraph hA eA
  have hB' := transport_isColoredOrderedGraph hB eB
  have hB'_cf := transport_isColoredCliqueFree hB hB_cf eB
  obtain ⟨C, hCfin, instC, hC, hCcf, hCarrow⟩ :=
    @exists_orderedColoredCliqueFree_ramsey_core c Forb
      (Fin (Fintype.card A)) (Fin (Fintype.card B)) inferInstance inferInstance
      instA' instB' hA' hB' hB'_cf r (fun N P _ _ π hP S hS hrpos ↦
        exists_partite_glue_of_step (Fin (Fintype.card A)) P hA' π hP S hS r
          (fun BS _ _ πB hBS ↦ hStep hrpos BS πB hBS))
  refine ⟨C, hCfin, instC, hC, hCcf, ?_⟩
  exact @RelPartitionArrow.of_equiv (coloredOrderedGraphLang c) _ _ _ _ _ _
    instA' instB' instC _ _ instC r
    (transportEquiv eA).symm (transportEquiv eB).symm
    (Language.Equiv.refl (coloredOrderedGraphLang c) C) hCarrow

/-- Nešetřil–Rödl structural Ramsey theorem for `c`-colored linearly ordered graphs forbidding
arbitrary colored cliques `Forb`, whenever the pattern `A` is irreducible (`hA.IsIrreducible`). -/
theorem exists_orderedColoredCliqueFree_ramsey_of_isIrreducible {c : ℕ}
    (Forb : (k : ℕ) → (Fin k → Fin c) → Prop)
    (A B : Type*) [Finite A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A]
    [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A)
    (hB : IsColoredOrderedGraph c B)
    (hA_irr : hA.IsIrreducible)
    (hB_cf : IsColoredCliqueFree Forb hB)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      IsColoredCliqueFree Forb hC ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  classical
  have : Fintype A := Fintype.ofFinite A
  let eA := Fintype.equivFin A
  let instA' := @transportStruct c _ _ _ eA
  exact exists_orderedColoredCliqueFree_ramsey_of_step A B hA hB hB_cf r
    (fun _ BS _ _ πB hBS ↦ @exists_coloredOrderedPartite_of_isIrreducible c Forb
      (Fin (Fintype.card A)) BS inferInstance _ instA' _
      (transport_isColoredOrderedGraph hA eA)
      (transport_isIrreducible hA hA_irr eA) πB hBS r)

/-- Specialization of `exists_orderedColoredCliqueFree_ramsey_of_isIrreducible` to `K_n`-free
`c`-colored linearly ordered graphs (`hB.toSimpleGraph.CliqueFree n`). -/
theorem exists_cliqueFree_coloredOrderedGraph_ramsey_of_isIrreducible {c n : ℕ}
    (A B : Type*) [Finite A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A]
    [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A)
    (hB : IsColoredOrderedGraph c B)
    (hA_irr : hA.IsIrreducible)
    (hBcf : hB.toSimpleGraph.CliqueFree n)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      hC.toSimpleGraph.CliqueFree n ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  obtain ⟨C, hCfin, instC, hC, hCcf, hCarrow⟩ :=
    exists_orderedColoredCliqueFree_ramsey_of_isIrreducible (fun k _ ↦ k = n) A B hA hB hA_irr
      ((isColoredCliqueFree_const_iff hB).mpr hBcf) r
  exact ⟨C, hCfin, instC, hC, (isColoredCliqueFree_const_iff hC).mp hCcf, hCarrow⟩

/-- Nešetřil–Rödl structural Ramsey theorem for `c`-colored linearly ordered graphs forbidding
arbitrary colored cliques `Forb`, whenever `Fintype.card A ≤ 2`. -/
theorem exists_orderedColoredCliqueFree_ramsey_of_card_le_two {c : ℕ}
    (Forb : (k : ℕ) → (Fin k → Fin c) → Prop)
    (A B : Type*) [Fintype A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A]
    [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A)
    (hB : IsColoredOrderedGraph c B)
    (hcard : Fintype.card A ≤ 2)
    (hB_cf : IsColoredCliqueFree Forb hB)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      IsColoredCliqueFree Forb hC ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  have hno0 : ¬ Forb 0 Fin.elim0 := by
    convert (isColoredCliqueFree_iff Forb hB).mp hB_cf 0 Fin.elim0
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  let eA := Fintype.equivFin A
  let instA' := @transportStruct c _ _ _ eA
  exact exists_orderedColoredCliqueFree_ramsey_of_step A B hA hB hB_cf r
    (fun hrpos BS _ _ πB hBS ↦ @exists_coloredOrderedPartite_of_card_le_two c Forb
      (Fin (Fintype.card A)) BS inferInstance _ instA' _
      (transport_isColoredOrderedGraph hA eA)
      (by simpa using hcard) hno0 πB hBS r hrpos)

/-- Specialization of `exists_orderedColoredCliqueFree_ramsey_of_card_le_two` to `K_n`-free
`c`-colored linearly ordered graphs (`hB.toSimpleGraph.CliqueFree n`). -/
theorem exists_cliqueFree_coloredOrderedGraph_ramsey_of_card_le_two {c n : ℕ}
    (A B : Type*) [Fintype A] [Finite B]
    [(coloredOrderedGraphLang c).Structure A]
    [(coloredOrderedGraphLang c).Structure B]
    (hA : IsColoredOrderedGraph c A)
    (hB : IsColoredOrderedGraph c B)
    (hcard : Fintype.card A ≤ 2)
    (hBcf : hB.toSimpleGraph.CliqueFree n)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang c).Structure C)
      (hC : IsColoredOrderedGraph c C),
      hC.toSimpleGraph.CliqueFree n ∧
      RelPartitionArrow (coloredOrderedGraphLang c) A B C r := by
  obtain ⟨C, hCfin, instC, hC, hCcf, hCarrow⟩ :=
    exists_orderedColoredCliqueFree_ramsey_of_card_le_two (fun k _ ↦ k = n) A B hA hB hcard
      ((isColoredCliqueFree_const_iff hB).mpr hBcf) r
  exact ⟨C, hCfin, instC, hC, (isColoredCliqueFree_const_iff hC).mp hCcf, hCarrow⟩

/-- Finite structural Ramsey theorem for `4`-colored linearly ordered graphs whose edge-adjoined
extension `{a, b} ∪ C` is `K_n`-free (`n ≥ 3`), whenever `Fintype.card A ≤ 2`. -/
theorem exists_adjoinEdgeCliqueFree_ramsey_of_card_le_two
    {n : ℕ} (hn : 3 ≤ n)
    (A : Type*) (B : Type*) [Fintype A] [Finite B]
    [(coloredOrderedGraphLang 4).Structure A]
    [(coloredOrderedGraphLang 4).Structure B]
    (hA : IsColoredOrderedGraph 4 A)
    (hB : IsColoredOrderedGraph 4 B)
    (hcard : Fintype.card A ≤ 2)
    (hBcf : (adjoinEdgeGraph hB.toSimpleGraph hB.vertexColor).CliqueFree n)
    (r : ℕ) :
    ∃ (C : Type) (_ : Fintype C) (_ : (coloredOrderedGraphLang 4).Structure C)
      (hC : IsColoredOrderedGraph 4 C),
      (adjoinEdgeGraph hC.toSimpleGraph hC.vertexColor).CliqueFree n ∧
      RelPartitionArrow (coloredOrderedGraphLang 4) A B C r := by
  obtain ⟨C, hCfin, instC, hC, hCcf, hCarrow⟩ :=
    exists_orderedColoredCliqueFree_ramsey_of_card_le_two (adjoinEdgeForb n) A B hA hB hcard
      ((isColoredCliqueFree_adjoinEdgeForb_iff hn hB).mpr hBcf) r
  exact ⟨C, hCfin, instC, hC, (isColoredCliqueFree_adjoinEdgeForb_iff hn hC).mp hCcf, hCarrow⟩

end MainTheorems

end PaperLib.SimpleGraph

module

public import PaperLib.Combinatorics.StructuralDecomposition.FOTransductionTww
import PaperLib.Combinatorics.Ramsey.HypergraphSunflower
import PaperLib.Combinatorics.StructuralDecomposition.FOFormulaSubst
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bipartite Grid-Witness Exclusion for Graphs of Bounded Twin-Width

This module proves that finite colored graphs with equivalence-homogeneous bounded twin-width
(and in particular bounded twin-width) forbid arbitrarily large bipartite grid witnesses
`(a_u, b_v, z_{i, j})` where a fixed ternary tuple first-order formula `ψ(a_u, b_v, z_{i, j})`
over `coloredEqvGraphStructure G eqv col` holds if and only if `(u, v) = (i, j)`.

The proof proceeds by strong induction on the total tuple arity `k + ℓ`:

1. Applying the Erdős–Rado sunflower lemma to the left and right vertex blocks either fixes a
   shared coordinate (absorbed via singleton unary color substitution `substSubsetLeft` and
   `exists_appendColors_substSubsetLeft_eqv`, strictly reducing `k + ℓ`) or yields pairwise
   disjoint vertex blocks.
2. Along an `eqv`-homogeneous width-`d` contraction sequence, the first partition `P` containing a
   heavy part `X₀` splits the grid into blocks hitting `X₀` and blocks lying outside a large red
   ball around `X₀`.
3. Selecting two concentric empty red-graph annuli around `X₀`, the multi-tuple red-ball
   Ehrenfeucht–Fraïssé theorem (`exists_redBall_tuple_formula_iff_eqv`) bounds the number of
   witnesses `z_{i, j}` entering the inner ball and replaces the coordinates inside the inner ball
   by a fixed reference tuple, producing a smaller-arity grid witness.

## Main definitions

* `PaperLib.SimpleGraph.HasEqvBipGridWitness`: existence of a `K × K` bipartite grid witness for
  a ternary tuple formula `ψ` over `coloredEqvGraphStructure G eqv col`.
* `PaperLib.SimpleGraph.HasBipGridWitness`: specialization of `HasEqvBipGridWitness` to vertex
  equality (`coloredGraphStructure G col`).

## Main results

* `PaperLib.SimpleGraph.exists_bipGridBound_of_hasEqvTwinWidthLe`: uniform upper bound on
  bipartite grid witnesses over finite colored graphs with `HasEqvTwinWidthLe G eqv d`.
* `PaperLib.SimpleGraph.exists_bipGridBound_of_hasTwinWidthLe`: specialization to finite colored
  graphs of twin-width at most `d`.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Section 8, `doi:10.1145/3486655`.
* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width", in *Proc.
  37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29, 2022,
  pp. 1–12.
-/

public section

namespace PaperLib.SimpleGraph

open FirstOrder Language Cslib.Logic.FO

/-! ### 3. Bipartite Grid Witness Exclusion for Bounded Twin-Width -/

section GridExclusion

/-- A bipartite grid witness of size `K` for a ternary tuple formula `ψ(a, b, z)` over
`coloredEqvGraphStructure G eqv col`: tuples `a : Fin K → Fin k → V`, `b : Fin K → Fin ℓ → V`,
and singletons `z : Fin K → Fin K → V` such that `ψ(a u, b v, z i j)` holds if and only if
`u = i ∧ v = j`. -/
@[expose]
def HasEqvBipGridWitness {V : Type*} {t k ℓ : ℕ} (G : SimpleGraph V) (eqv : V → V → Prop)
    (col : Fin t → Set V) (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1))
    (K : ℕ) : Prop :=
  ∃ (a : Fin K → Fin k → V) (b : Fin K → Fin ℓ → V) (z : Fin K → Fin K → V),
    ∀ u v i j : Fin K,
      @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ ψ
        (Sum.elim (a u) (Sum.elim (b v) (fun _ ↦ z i j))) ↔ (u = i ∧ v = j)

/-- Specialization of `HasEqvBipGridWitness` to `coloredGraphStructure G col` (where `eqv` is
vertex equality). -/
@[expose]
def HasBipGridWitness {V : Type*} {t k ℓ : ℕ} (G : SimpleGraph V) (col : Fin t → Set V)
    (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)) (K : ℕ) : Prop :=
  HasEqvBipGridWitness G (· = ·) col ψ K

/-- Relabeling `ψ` by swapping its left `Fin k` and right `Fin ℓ` variable blocks. -/
private def swapFormula {t k ℓ : ℕ}
    (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)) :
    (graphWithColors t).Formula (Fin ℓ ⊕ Fin k ⊕ Fin 1) :=
  ψ.relabel fun
    | Sum.inl r => Sum.inr (Sum.inl r)
    | Sum.inr (Sum.inl s) => Sum.inl s
    | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)

private lemma hasEqvBipGridWitness_swap {V : Type*} {t k ℓ K : ℕ} {G : SimpleGraph V}
    {eqv : V → V → Prop} {col : Fin t → Set V}
    {ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)}
    (h : HasEqvBipGridWitness G eqv col ψ K) :
    HasEqvBipGridWitness G eqv col (swapFormula ψ) K := by
  obtain ⟨a, b, z, hz⟩ := h
  refine ⟨b, a, fun i j ↦ z j i, fun u v i j ↦ ?_⟩
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  simp only [swapFormula, Formula.realize_relabel]
  have heq : (Sum.elim (b u) (Sum.elim (a v) (fun _ ↦ z j i)) ∘
      fun (x : Fin k ⊕ Fin ℓ ⊕ Fin 1) ↦
        match x with
        | Sum.inl r => Sum.inr (Sum.inl r)
        | Sum.inr (Sum.inl s) => Sum.inl s
        | Sum.inr (Sum.inr w) => Sum.inr (Sum.inr w)) =
      Sum.elim (a v) (Sum.elim (b u) (fun _ ↦ z j i)) := by
    funext x; rcases x with r | (s | w) <;> rfl
  rw [heq, hz v u j i, and_comm]

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬p x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (em (p x)).imp (fun hp ↦ ⟨hx, hp⟩)
      (fun hnp ↦ ⟨hx, hnp⟩)⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- First-heavy-part extraction along a contraction sequence: if a subadditive part weight `w`
satisfies `w {v} ≤ 1` on singletons and `M ≤ w Finset.univ` (`2 ≤ M`), then some partition `P` in
the contraction sequence contains a part `X₀ ∈ P` with `M ≤ w X₀ ≤ 2 * M` while every other part
`W ∈ P \ {X₀}` has `w W < M`. -/
private lemma exists_first_heavy_part {V : Type*} [Fintype V] [DecidableEq V]
    {seq : List (Finset (Finset V))} (hseq : _root_.SimpleGraph.IsContractionSeq seq)
    (w : Finset V → ℕ) (hw_union : ∀ X₁ X₂, w (X₁ ∪ X₂) ≤ w X₁ + w X₂)
    (hw_empty : w ∅ = 0) (hw_sing : ∀ v : V, w {v} ≤ 1) {M : ℕ} (hM2 : 2 ≤ M)
    (hM_univ : M ≤ w Finset.univ) :
    ∃ P ∈ seq, ∃ X₀ ∈ P, M ≤ w X₀ ∧ w X₀ ≤ 2 * M ∧ ∀ W ∈ P, W ≠ X₀ → w W < M := by
  obtain ⟨h0, hhd, hparts, hchain, hlast⟩ := hseq
  -- General walk along a suffix `l` starting at a light partition and ending at a heavy one.
  have hwalk : ∀ (l : List (Finset (Finset V))) (hl0 : l ≠ []),
      _root_.SimpleGraph.IsContractionChain l →
      (∀ W ∈ l.head hl0, w W < M) →
      (∀ Pl, l.getLast? = some Pl → ∃ X ∈ Pl, M ≤ w X) →
      ∃ P ∈ l, ∃ X₀ ∈ P, M ≤ w X₀ ∧ w X₀ ≤ 2 * M ∧ ∀ W ∈ P, W ≠ X₀ → w W < M := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons P rest ih =>
      intro _ hch hlight hheavy
      cases rest with
      | nil =>
        obtain ⟨X, hXP, hMX⟩ := hheavy P (by simp)
        exact absurd hMX (not_le.mpr (hlight X hXP))
      | cons P' tl =>
        by_cases hP' : ∃ X₀ ∈ P', M ≤ w X₀
        · obtain ⟨X₀, hX₀P', hMX₀⟩ := hP'
          obtain ⟨X₁, hX₁, X₂, hX₂, _, hstep⟩ := hch.1
          have hmemP' : ∀ W, W ∈ P' ↔ W = X₁ ∪ X₂ ∨ (W ∈ P ∧ W ≠ X₁ ∧ W ≠ X₂) := fun W ↦ by
            rw [hstep]
          have hX₀_eq : X₀ = X₁ ∪ X₂ := by
            rcases (hmemP' X₀).mp hX₀P' with rfl | ⟨hX₀P, _, _⟩
            · rfl
            · exact absurd hMX₀ (not_le.mpr (hlight X₀ hX₀P))
          refine ⟨P', List.mem_cons_of_mem _ List.mem_cons_self, X₀, hX₀P', hMX₀, ?_, ?_⟩
          · rw [hX₀_eq]
            have h1 := hlight X₁ hX₁
            have h2 := hlight X₂ hX₂
            have hu := hw_union X₁ X₂
            omega
          · intro W hWP' hWne
            rcases (hmemP' W).mp hWP' with rfl | ⟨hWP, _, _⟩
            · exact absurd hX₀_eq.symm hWne
            · exact hlight W hWP
        · push Not at hP'
          obtain ⟨Q, hQmem, X₀, hX₀, h1, h2, h3⟩ :=
            ih (List.cons_ne_nil _ _) hch.2 hP' fun Pl hPl ↦
              hheavy Pl (by rwa [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)])
          exact ⟨Q, List.mem_cons_of_mem _ hQmem, X₀, hX₀, h1, h2, h3⟩
  refine hwalk seq h0 hchain ?_ ?_
  · intro W hW
    rw [hhd, Finset.mem_image] at hW
    obtain ⟨v, _, rfl⟩ := hW
    have := hw_sing v
    omega
  · intro Pl hPl
    have hPl_mem : Pl ∈ seq := List.mem_of_getLast? hPl
    have hPl_part : _root_.SimpleGraph.IsFinsetPartition Pl := hparts Pl hPl_mem
    have hPl_card : Pl.card ≤ 1 := hlast Pl hPl
    have huniv_ne : (Finset.univ : Finset V).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, hw_empty] at hM_univ
      omega
    obtain ⟨v₀, _⟩ := huniv_ne
    have hmem_bi : v₀ ∈ Pl.biUnion id := hPl_part.2.2 ▸ Finset.mem_univ v₀
    obtain ⟨X, hXPl, _⟩ := Finset.mem_biUnion.mp hmem_bi
    have hPl_eq : Pl = {X} := by
      have hcard1 : Pl.card = 1 :=
        le_antisymm hPl_card (Finset.card_pos.mpr ⟨X, hXPl⟩)
      obtain ⟨Y, hY⟩ := Finset.card_eq_one.mp hcard1
      rw [hY] at hXPl ⊢
      rw [Finset.mem_singleton.mp hXPl]
    have hX_univ : X = Finset.univ := by
      have := hPl_part.2.2
      rw [hPl_eq, Finset.singleton_biUnion, id_eq] at this
      exact this
    exact ⟨X, hXPl, hX_univ ▸ hM_univ⟩

/-- Double empty-annulus pigeonhole: given a finite set `S : Finset V` of size at most `k` and a
step size `g ≥ 1`, there exist `p₁, p₂ : Fin (k + 1)` (yielding radii `A = p₁ * g`,
`B = (p₁ + 1) * g`, `A' = (p₁ + 1 + p₂) * g`, `B' = (p₁ + 2 + p₂) * g`) such that no element of
`S` has red-distance from `X₀` in `(A, B]` or `(A', B']`. -/
private lemma exists_double_empty_annulus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (X₀ : P) (k g : ℕ) (S : Finset V) (hS : S.card ≤ k) :
    ∃ p₁ p₂ : Fin (k + 1),
      (∀ x ∈ S, (redGraph G P).edist X₀ (partOf hP x) ≤ (p₁.1 * g : ℕ) ∨
        (((p₁.1 + 1) * g : ℕ) : ℕ∞) < (redGraph G P).edist X₀ (partOf hP x)) ∧
      (∀ x ∈ S, (redGraph G P).edist X₀ (partOf hP x) ≤ ((p₁.1 + 1 + p₂.1) * g : ℕ) ∨
        (((p₁.1 + 2 + p₂.1) * g : ℕ) : ℕ∞) < (redGraph G P).edist X₀ (partOf hP x)) := by
  classical
  have hex_one : ∀ (base : ℕ), ∃ p : Fin (k + 1),
      ∀ x ∈ S, (redGraph G P).edist X₀ (partOf hP x) ≤ ((base + p.1) * g : ℕ) ∨
        (((base + p.1 + 1) * g : ℕ) : ℕ∞) < (redGraph G P).edist X₀ (partOf hP x) := by
    intro base
    by_contra hall
    push Not at hall
    -- Each `p : Fin (k + 1)` chooses `f p ∈ S` in the disjoint annulus `((base+p)g, (base+p+1)g]`.
    choose f hfS hf1 hf2 using hall
    have hinj : Function.Injective f := by
      intro p q hpq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : ((base + p.1 + 1) * g : ℕ) ≤ (base + q.1) * g :=
          Nat.mul_le_mul_right g (by omega)
        have h1 : (redGraph G P).edist X₀ (partOf hP (f p)) ≤ ((base + q.1) * g : ℕ) :=
          (hf2 p).trans (by exact_mod_cast hle)
        exact not_lt_of_ge (hpq ▸ h1) (hf1 q)
      · have hle : ((base + q.1 + 1) * g : ℕ) ≤ (base + p.1) * g :=
          Nat.mul_le_mul_right g (by omega)
        have h1 : (redGraph G P).edist X₀ (partOf hP (f q)) ≤ ((base + p.1) * g : ℕ) :=
          (hf2 q).trans (by exact_mod_cast hle)
        exact not_lt_of_ge (hpq.symm ▸ h1) (hf1 p)
    have hcard : k + 1 ≤ S.card := by
      calc k + 1 = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        _ ≤ S.card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
            exact hfS p
    omega
  obtain ⟨p₁, hp₁⟩ := hex_one 0
  obtain ⟨p₂, hp₂⟩ := hex_one (p₁.1 + 1)
  refine ⟨p₁, p₂, ?_, ?_⟩
  · simpa using hp₁
  · intro x hx
    rcases hp₂ x hx with h | h
    · exact Or.inl h
    · have hadd : p₁.1 + 1 + p₂.1 + 1 = p₁.1 + 2 + p₂.1 := by omega
      exact Or.inr (by simpa [hadd] using h)

/-- One-sided elimination step for bipartite grid witnesses: given a `K₃ × K₃` witness over
`coloredEqvGraphStructure G eqv col` with pairwise disjoint vertex blocks `A_u, B_v` and an
`eqv`-homogeneous contraction partition `P` whose heavy part `X₀` is hit by at least `M_half` left
blocks `A_u` while at least `J_need` right blocks `B_v` lie completely outside
`redBall G P X₀ R_max`, there exists a nonempty `S₀ ⊆ Fin k` and a smaller `K_prev × K_prev`
witness for `substSubsetLeft S₀ ψ`. -/
private lemma exists_reduced_bipGrid_of_heavy_left {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (eqv : V → V → Prop) {d t k ℓ K₃ K_prev : ℕ} (hKprev_pos : 0 < K_prev)
    {col : Fin t → Set V} {ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)}
    (a : Fin K₃ → Fin k → V) (b : Fin K₃ → Fin ℓ → V) (z : Fin K₃ → Fin K₃ → V)
    (hz : ∀ u v i j : Fin K₃,
      @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ ψ
        (Sum.elim (a u) (Sum.elim (b v) (fun _ ↦ z i j))) ↔ (u = i ∧ v = j))
    {P : Finset (Finset V)} (hP : _root_.SimpleGraph.IsFinsetPartition P)
    (heqvP : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
      (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y))
    (hwP : G.partitionWidth P ≤ d) (X₀ : P)
    (R_max : ℕ) (hR_max : (2 * k + 2) * 2 ^ (quantifierRank ψ + 1) ≤ R_max)
    (I_hit : Finset (Fin K₃))
    (hI_hit : ∀ u ∈ I_hit, ∃ r : Fin k, a u r ∈ X₀.1)
    (hI_card :
      ((k + 1) * (k + 1) * 2 ^ k *
        (Finset.univ.sup fun m : Fin (k + 1) ↦
          redBallTypeBound t d R_max (quantifierRank ψ) m.1)) * K_prev + 1 ≤ I_hit.card)
    (J_out : Finset (Fin K₃))
    (hJ_out : ∀ v ∈ J_out, ∀ s : Fin ℓ, (R_max : ℕ∞) < (redGraph G P).edist X₀ (partOf hP (b v s)))
    (hJ_card :
      (K_prev + 1) *
        (Finset.univ.sup fun m : Fin (k + 2) ↦
          redBallTypeBound t d R_max (quantifierRank ψ) m.1) + K_prev ≤ J_out.card) :
    ∃ (S₀ : Finset (Fin k)) (_ : S₀.Nonempty) (col' : Fin (t + S₀.card) → Set V),
      HasEqvBipGridWitness G eqv col' (substSubsetLeft S₀ ψ) K_prev := by
  classical
  set q := quantifierRank ψ
  set g := 2 ^ (q + 1)
  set C_type := Finset.univ.sup fun m : Fin (k + 1) ↦ redBallTypeBound t d R_max q m.1
  set C_cap := Finset.univ.sup fun m : Fin (k + 2) ↦ redBallTypeBound t d R_max q m.1
  -- For each `u ∈ I_hit`, pick a double empty annulus `(p₁, p₂)` for `Finset.univ.image (a u)`.
  have hann : ∀ u ∈ I_hit, ∃ p : Fin (k + 1) × Fin (k + 1),
      (∀ r : Fin k, (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (p.1.1 * g : ℕ) ∨
        (((p.1.1 + 1) * g : ℕ) : ℕ∞) < (redGraph G P).edist X₀ (partOf hP (a u r))) ∧
      (∀ r : Fin k, (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ ((p.1.1 + 1 + p.2.1) * g : ℕ) ∨
        (((p.1.1 + 2 + p.2.1) * g : ℕ) : ℕ∞) < (redGraph G P).edist X₀ (partOf hP (a u r))) := by
    intro u _
    obtain ⟨p₁, p₂, h1, h2⟩ := exists_double_empty_annulus hP X₀ k g (Finset.univ.image (a u))
      (Finset.card_image_le.trans (by simp))
    exact ⟨(p₁, p₂), fun r ↦ h1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)),
      fun r ↦ h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩
  choose fP hfP using hann
  -- Pigeonhole over `(p₁, p₂)` and `S₀ := {r | edist X₀ (a u r) ≤ p₁ * g}`.
  let tag1 (u : Fin K₃) : (Fin (k + 1) × Fin (k + 1)) × Finset (Fin k) :=
    if hu : u ∈ I_hit then
      let p := fP u hu
      (p, Finset.univ.filter fun r : Fin k ↦
        (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (p.1.1 * g : ℕ))
    else ((⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩), ∅)
  have htag1_card : Fintype.card ((Fin (k + 1) × Fin (k + 1)) × Finset (Fin k)) =
      (k + 1) * (k + 1) * 2 ^ k := by
    simp [Fintype.card_prod, Fintype.card_finset, mul_assoc]
  have hI_ge1 : Fintype.card ((Fin (k + 1) × Fin (k + 1)) × Finset (Fin k)) *
      (C_type * K_prev + 1 - 1) + 1 ≤ I_hit.card := by
    rw [htag1_card, Nat.add_sub_cancel]
    have hassoc : (k + 1) * (k + 1) * 2 ^ k * (C_type * K_prev) =
        ((k + 1) * (k + 1) * 2 ^ k * C_type) * K_prev := by ring
    omega
  obtain ⟨⟨⟨p₁, p₂⟩, S₀⟩, hI1_card⟩ :=
    PaperLib.Combinatorics.exists_finset_fiber_card_ge hI_ge1 tag1
  let I₁ := I_hit.filter fun u ↦ tag1 u = ((p₁, p₂), S₀)
  have hI₁_ne : I₁.Nonempty := Finset.card_pos.mp (by dsimp only [I₁]; omega)
  -- Verify `S₀.Nonempty` from any `u ∈ I₁`.
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨u, hu⟩ := hI₁_ne
    obtain ⟨huHit, htag⟩ := Finset.mem_filter.mp hu
    obtain ⟨r₀, hr₀⟩ := hI_hit u huHit
    refine ⟨r₀, ?_⟩
    have hS₀_eq : S₀ = Finset.univ.filter fun r : Fin k ↦
        (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ ((fP u huHit).1.1 * g : ℕ) := by
      have := congrArg Prod.snd htag
      simpa [tag1, huHit] using this.symm
    rw [hS₀_eq, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [partOf_eq_of_mem hP hr₀, SimpleGraph.edist_self]
    exact bot_le
  set A_rad := p₁.1 * g
  set B_rad := (p₁.1 + 1) * g
  set A'_rad := (p₁.1 + 1 + p₂.1) * g
  set B'_rad := (p₁.1 + 2 + p₂.1) * g
  have hAB : A_rad + 2 ^ (q + 1) ≤ B_rad := by dsimp [A_rad, B_rad, g]; rw [Nat.add_mul, one_mul]
  have hBR : B_rad ≤ R_max := by
    have h1 : p₁.1 + 1 ≤ 2 * k + 2 := by omega
    exact (Nat.mul_le_mul_right g h1).trans hR_max
  have hAB' : A'_rad + 2 ^ (q + 1) ≤ B'_rad := by
    dsimp [A'_rad, B'_rad, g]
    exact le_of_eq (by ring)
  have hB'R : B'_rad ≤ R_max := by
    have h1 : p₁.1 + 2 + p₂.1 ≤ 2 * k + 2 := by omega
    exact (Nat.mul_le_mul_right g h1).trans hR_max
  have hBA' : B_rad ≤ A'_rad := Nat.mul_le_mul_right g (by omega)
  -- Obtain the Red-Ball tuple coloring `κ` at `(A_rad, B_rad)` for arity `S₀.card`.
  obtain ⟨κ, hκ⟩ := exists_redBall_tuple_formula_iff_eqv eqv col hP heqvP hwP q R_max
    A_rad B_rad S₀.card hAB hBR X₀
  have hS₀_le : S₀.card ≤ k := by
    calc S₀.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ S₀
      _ = k := by simp
  have hκ_bound : redBallTypeBound t d R_max q S₀.card ≤ C_type := by
    have : ⟨S₀.card, by omega⟩ ∈ (Finset.univ : Finset (Fin (k + 1))) := Finset.mem_univ _
    exact Finset.le_sup (f := fun m : Fin (k + 1) ↦ redBallTypeBound t d R_max q m.1) this
  -- Every `u ∈ I₁` has `a u r` inside `A_rad` iff `r ∈ S₀`, and outside `B_rad` iff `r ∉ S₀`.
  have hu_in : ∀ u ∈ I₁, ∀ i : Fin S₀.card,
      (redGraph G P).edist X₀ (partOf hP (a u (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) i)))) ≤
        (A_rad : ℕ∞) := by
    intro u hu i
    obtain ⟨huHit, htag⟩ := Finset.mem_filter.mp hu
    have hp_eq : fP u huHit = (p₁, p₂) := by
      have := congrArg Prod.fst htag; simpa [tag1, huHit] using this
    have hS₀_eq : S₀ = Finset.univ.filter fun r : Fin k ↦
        (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (A_rad : ℕ∞) := by
      have := congrArg Prod.snd htag
      simpa [tag1, huHit, hp_eq, A_rad] using this.symm
    have hmem := finSubsetEquiv_castAdd_mem S₀ i
    exact (Finset.mem_filter.mp (hS₀_eq.subset hmem)).2
  have hu_out : ∀ u ∈ I₁, ∀ r : Fin k, r ∉ S₀ →
      (B_rad : ℕ∞) < (redGraph G P).edist X₀ (partOf hP (a u r)) := by
    intro u hu r hr
    obtain ⟨huHit, htag⟩ := Finset.mem_filter.mp hu
    have hp_eq : fP u huHit = (p₁, p₂) := by
      have := congrArg Prod.fst htag; simpa [tag1, huHit] using this
    have hS₀_eq : S₀ = Finset.univ.filter fun r : Fin k ↦
        (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (A_rad : ℕ∞) := by
      have := congrArg Prod.snd htag
      simpa [tag1, huHit, hp_eq, A_rad] using this.symm
    have hnot_le : ¬(redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (A_rad : ℕ∞) := by
      intro hle; exact hr (by rw [hS₀_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hle⟩)
    rcases (hfP u huHit).1 r with hle | hgt
    · rw [hp_eq] at hle; exact False.elim (hnot_le hle)
    · rw [hp_eq] at hgt; exact hgt
  have hu_ann2 : ∀ u ∈ I₁, ∀ r : Fin k,
      (redGraph G P).edist X₀ (partOf hP (a u r)) ≤ (A'_rad : ℕ∞) ∨
        (B'_rad : ℕ∞) < (redGraph G P).edist X₀ (partOf hP (a u r)) := by
    intro u hu r
    obtain ⟨huHit, htag⟩ := Finset.mem_filter.mp hu
    have hp_eq : fP u huHit = (p₁, p₂) := by
      have := congrArg Prod.fst htag; simpa [tag1, huHit] using this
    have := (hfP u huHit).2 r
    rwa [hp_eq] at this
  -- Pigeonhole `u ∈ I₁` by `κ` into a fiber `I_in` of size `K_prev + 1`.
  have hI₁_ge : Fintype.card (Fin (redBallTypeBound t d R_max q S₀.card)) *
      ((K_prev + 1) - 1) + 1 ≤ I₁.card := by
    rw [Fintype.card_fin, Nat.add_sub_cancel]
    have hmul : redBallTypeBound t d R_max q S₀.card * K_prev ≤ C_type * K_prev :=
      Nat.mul_le_mul_right K_prev hκ_bound
    have hI1' : C_type * K_prev + 1 ≤ I₁.card := hI1_card
    omega
  let hκ_tag : Fin K₃ → Fin (redBallTypeBound t d R_max q S₀.card) := fun u ↦
    if hu : u ∈ I₁ then
      κ (fun i ↦ ⟨a u (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) i)), hu_in u hu i⟩)
    else
      -- `I₁` is nonempty so `redBallTypeBound > 0`.
      κ (fun i ↦ ⟨a hI₁_ne.choose (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) i)),
        hu_in _ hI₁_ne.choose_spec i⟩)
  obtain ⟨cκ, hI_in_ge⟩ :=
    PaperLib.Combinatorics.exists_finset_fiber_card_ge hI₁_ge hκ_tag
  obtain ⟨I_in, hI_in_sub, hI_in_card⟩ := Finset.exists_subset_card_eq hI_in_ge
  -- Case A: for each `i ∈ I_in`, at most `C_cap` indices `j ∈ J_out` have `edist (z i j) ≤ B_rad`.
  have hbad_le : ∀ i ∈ I_in,
      (J_out.filter fun j ↦ (redGraph G P).edist X₀ (partOf hP (z i j)) ≤ (B_rad : ℕ∞)).card ≤
        C_cap := by
    intro i hi
    have hi1 : i ∈ I₁ := (Finset.mem_filter.mp (hI_in_sub hi)).1
    let S₁ : Finset (Fin k) := Finset.univ.filter fun r : Fin k ↦
      (redGraph G P).edist X₀ (partOf hP (a i r)) ≤ (A'_rad : ℕ∞)
    have hS₁_le : S₁.card ≤ k :=
      (Finset.card_le_univ S₁).trans (by simp)
    obtain ⟨κ', hκ'⟩ := exists_redBall_tuple_formula_iff_eqv eqv col hP heqvP hwP q R_max
      A'_rad B'_rad (S₁.card + 1) hAB' hB'R X₀
    let badJ := J_out.filter fun j ↦ (redGraph G P).edist X₀ (partOf hP (z i j)) ≤ (B_rad : ℕ∞)
    have hbound' : redBallTypeBound t d R_max q (S₁.card + 1) ≤ C_cap := by
      have : ⟨S₁.card + 1, by omega⟩ ∈ (Finset.univ : Finset (Fin (k + 2))) := Finset.mem_univ _
      exact Finset.le_sup (f := fun m : Fin (k + 2) ↦ redBallTypeBound t d R_max q m.1) this
    -- Map each `j ∈ badJ` injectively into `Fin (redBallTypeBound t d R_max q (S₁.card + 1))`.
    let eAll : Fin k ⊕ Fin ℓ ⊕ Fin 1 ≃ Fin ((k + ℓ) + 1) :=
      (Equiv.sumAssoc (Fin k) (Fin ℓ) (Fin 1)).symm.trans
        ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv)
    let ψFin : (graphWithColors t).Formula (Fin ((k + ℓ) + 1)) := ψ.relabel eAll
    have hqFin : quantifierRank ψFin ≤ q := by simp [ψFin, q]
    let eS₁ : Fin S₁.card ≃ S₁ := S₁.equivFin.symm
    let idxFun : Fin (S₁.card + 1) → Fin ((k + ℓ) + 1) :=
      Fin.snoc (fun m ↦ eAll (Sum.inl (eS₁ m).1)) (eAll (Sum.inr (Sum.inr 0)))
    have hidx_last : idxFun (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) :=
      @Fin.snoc_last S₁.card (fun _ ↦ Fin ((k + ℓ) + 1)) _ _
    have hidx_cast : ∀ m' : Fin S₁.card, idxFun m'.castSucc = eAll (Sum.inl (eS₁ m').1) :=
      fun m' ↦ @Fin.snoc_castSucc S₁.card (fun _ ↦ Fin ((k + ℓ) + 1)) _ _ m'
    let idx' : Fin (S₁.card + 1) ↪ Fin ((k + ℓ) + 1) :=
      { toFun := idxFun
        inj' := by
          intro x y hxy
          revert hxy
          refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y
          · intro _; rfl
          · intro hxy
            rw [hidx_last, hidx_cast] at hxy
            have := eAll.injective hxy; cases this
          · intro hxy
            rw [hidx_cast, hidx_last] at hxy
            have := eAll.injective hxy; cases this
          · intro hxy
            rw [hidx_cast, hidx_cast] at hxy
            have := eAll.injective hxy
            exact congrArg Fin.castSucc (eS₁.injective (Subtype.ext (Sum.inl.inj this))) }
    -- Prove injectivity of the tuple color on `badJ`.
    by_contra hgt
    rw [not_le] at hgt
    have hgt' : redBallTypeBound t d R_max q (S₁.card + 1) < badJ.card :=
      lt_of_le_of_lt hbound' hgt
    let mkTup (j : Fin K₃) (hj : j ∈ badJ) :
        Fin (S₁.card + 1) → {w : V // (redGraph G P).edist X₀ (partOf hP w) ≤ (A'_rad : ℕ∞)} :=
      Fin.snoc
        (fun m ↦ ⟨a i (eS₁ m).1, (Finset.mem_filter.mp (eS₁ m).2).2⟩)
        ⟨z i j, ((Finset.mem_filter.mp hj).2).trans (by exact_mod_cast hBA')⟩
    have hne_bad : badJ.Nonempty := Finset.card_pos.mp (by omega)
    let colJ (j : Fin K₃) : Fin (redBallTypeBound t d R_max q (S₁.card + 1)) :=
      if hj : j ∈ badJ then κ' (mkTup j hj) else κ' (mkTup hne_bad.choose hne_bad.choose_spec)
    have hcol_card : (badJ.image colJ).card < badJ.card :=
      (Finset.card_le_univ _).trans_lt (by simpa using hgt')
    obtain ⟨j₁, hj₁, j₂, hj₂, hne12, heq12⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := badJ) (t := badJ.image colJ) hcol_card (fun j hj ↦ Finset.mem_image_of_mem colJ hj)
    have hκ'_eq : κ' (mkTup j₁ hj₁) = κ' (mkTup j₂ hj₂) := by
      simpa [colJ, hj₁, hj₂] using heq12
    -- Apply `hκ'` to compare `ψ(a i, b j₁, z i j₁)` and `ψ(a i, b j₁, z i j₂)`.
    let t₁ : Fin ((k + ℓ) + 1) → V :=
      Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₁)) ∘ eAll.symm
    let t₂ : Fin ((k + ℓ) + 1) → V :=
      Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₂)) ∘ eAll.symm
    have hiff := hκ' ψFin hqFin idx' t₁ t₂
      (fun m ↦ by
        refine Fin.lastCases ?_ (fun m' ↦ ?_) m
        · have hidx_l : idx' (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) := hidx_last
          simp only [t₁, Function.comp_apply, hidx_l, Equiv.symm_apply_apply, Sum.elim_inr]
          exact ((Finset.mem_filter.mp hj₁).2).trans (by exact_mod_cast hBA')
        · have hidx_c : idx' m'.castSucc = eAll (Sum.inl (eS₁ m').1) := hidx_cast m'
          simp only [t₁, Function.comp_apply, hidx_c, Equiv.symm_apply_apply, Sum.elim_inl]
          exact (Finset.mem_filter.mp (eS₁ m').2).2)
      (fun m ↦ by
        refine Fin.lastCases ?_ (fun m' ↦ ?_) m
        · have hidx_l : idx' (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) := hidx_last
          simp only [t₂, Function.comp_apply, hidx_l, Equiv.symm_apply_apply, Sum.elim_inr]
          exact ((Finset.mem_filter.mp hj₂).2).trans (by exact_mod_cast hBA')
        · have hidx_c : idx' m'.castSucc = eAll (Sum.inl (eS₁ m').1) := hidx_cast m'
          simp only [t₂, Function.comp_apply, hidx_c, Equiv.symm_apply_apply, Sum.elim_inl]
          exact (Finset.mem_filter.mp (eS₁ m').2).2)
      (by
        convert hκ'_eq using 1
        · congr 1; funext m; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
          · apply Subtype.ext
            have hidx_l : idx' (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) := hidx_last
            simp [t₁, mkTup, hidx_l]
          · apply Subtype.ext
            have hidx_c : idx' m'.castSucc = eAll (Sum.inl (eS₁ m').1) := hidx_cast m'
            simp [t₁, mkTup, hidx_c]
        · congr 1; funext m; refine Fin.lastCases ?_ (fun m' ↦ ?_) m
          · apply Subtype.ext
            have hidx_l : idx' (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) := hidx_last
            simp [t₂, mkTup, hidx_l]
          · apply Subtype.ext
            have hidx_c : idx' m'.castSucc = eAll (Sum.inl (eS₁ m').1) := hidx_cast m'
            simp [t₂, mkTup, hidx_c])
      (fun x hx ↦ by
        rcases h : eAll.symm x with r | (s | w)
        · have hrnS₁ : r ∉ S₁ := by
            intro hrS₁
            apply hx
            refine ⟨(eS₁.symm ⟨r, hrS₁⟩).castSucc, ?_⟩
            have hidx_c : idx' (eS₁.symm ⟨r, hrS₁⟩).castSucc = eAll (Sum.inl r) := by
              rw [show idx' _ = idxFun _ from rfl, hidx_cast, Equiv.apply_symm_apply]
            rw [hidx_c, ← h, eAll.apply_symm_apply]
          refine ⟨by simp [t₁, t₂, h], ?_⟩
          simp only [t₁, Function.comp_apply, h, Sum.elim_inl]
          rcases hu_ann2 i hi1 r with hle | hgt
          · exact False.elim (hrnS₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
          · exact hgt
        · refine ⟨by simp [t₁, t₂, h], ?_⟩
          simp only [t₁, Function.comp_apply, h, Sum.elim_inr, Sum.elim_inl]
          have hgtR := hJ_out j₁ (Finset.mem_filter.mp hj₁).1 s
          exact lt_of_le_of_lt (by exact_mod_cast hB'R) hgtR
        · have hw0 : w = 0 := Subsingleton.elim w 0
          subst hw0
          exfalso; apply hx
          refine ⟨Fin.last S₁.card, ?_⟩
          have hidx_l : idx' (Fin.last S₁.card) = eAll (Sum.inr (Sum.inr 0)) := hidx_last
          rw [hidx_l, ← h, eAll.apply_symm_apply])
    let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
    simp only [ψFin, Formula.realize_relabel, t₁, t₂] at hiff
    have heq1 : (Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₁)) ∘ eAll.symm) ∘ eAll =
        Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₁)) := by funext x; simp
    have heq2 : (Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₂)) ∘ eAll.symm) ∘ eAll =
        Sum.elim (a i) (Sum.elim (b j₁) (fun _ ↦ z i j₂)) := by funext x; simp
    rw [heq1, heq2, hz i j₁ i j₁, hz i j₁ i j₂] at hiff
    exact hne12 (hiff.mp ⟨rfl, rfl⟩).2
  -- Remove all `j ∈ J_out` with `∃ i ∈ I_in, edist (z i j) ≤ B_rad`.
  let badAll := I_in.biUnion fun i ↦
    J_out.filter fun j ↦ (redGraph G P).edist X₀ (partOf hP (z i j)) ≤ (B_rad : ℕ∞)
  have hbadAll_card : badAll.card ≤ (K_prev + 1) * C_cap := by
    calc badAll.card
        ≤ ∑ i ∈ I_in, (J_out.filter fun j ↦
            (redGraph G P).edist X₀ (partOf hP (z i j)) ≤ (B_rad : ℕ∞)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ I_in, C_cap := Finset.sum_le_sum fun i hi ↦ hbad_le i hi
      _ = I_in.card * C_cap := by simp
      _ = (K_prev + 1) * C_cap := by rw [hI_in_card]
  let J'_pool := J_out \ badAll
  have hJ'_pool_card : K_prev ≤ J'_pool.card := by
    have hsub : J_out.card ≤ J'_pool.card + badAll.card := by
      have := Finset.card_sdiff_add_card_inter J_out badAll
      have hle : (J_out ∩ badAll).card ≤ badAll.card :=
        Finset.card_le_card Finset.inter_subset_right
      dsimp only [J'_pool]; omega
    omega
  obtain ⟨J'_out, hJ'_sub, hJ'_card⟩ := Finset.exists_subset_card_eq hJ'_pool_card
  -- Pick `u₀ ∈ I_in`, set `I'_in := I_in.erase u₀` (size `K_prev`), and patch `S₀` with `a u₀`.
  have hI_in_ne : I_in.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hI_in_ne
  let I'_in := I_in.erase u₀
  have hI'_card : I'_in.card = K_prev := by
    rw [Finset.card_erase_of_mem hu₀, hI_in_card]; omega
  obtain ⟨col', hcol'⟩ := exists_appendColors_substSubsetLeft_eqv G eqv col S₀ ψ (a u₀)
  refine ⟨S₀, hS₀_ne, col', ?_⟩
  let eI : Fin K_prev ≃ I'_in := (I'_in.equivFinOfCardEq hI'_card).symm
  let eJ : Fin K_prev ≃ J'_out := (J'_out.equivFinOfCardEq hJ'_card).symm
  refine ⟨fun u j ↦ a (eI u).1 (finSubsetEquiv S₀ (Fin.natAdd S₀.card j)),
    fun v s ↦ b (eJ v).1 s, fun i j ↦ z (eI i).1 (eJ j).1, fun u v i j ↦ ?_⟩
  rw [hcol' (a (eI u).1) (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)]
  -- Show `ψ(aPatched, b (eJ v), z (eI i) (eJ j)) ↔ ψ(a (eI u), b (eJ v), z (eI i) (eJ j))`.
  let eAll : Fin k ⊕ Fin ℓ ⊕ Fin 1 ≃ Fin ((k + ℓ) + 1) :=
    (Equiv.sumAssoc (Fin k) (Fin ℓ) (Fin 1)).symm.trans
      ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv)
  let ψFin : (graphWithColors t).Formula (Fin ((k + ℓ) + 1)) := ψ.relabel eAll
  have hqFin : quantifierRank ψFin ≤ q := by simp [ψFin, q]
  let idx : Fin S₀.card ↪ Fin ((k + ℓ) + 1) :=
    { toFun := fun m ↦ eAll (Sum.inl (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) m)))
      inj' := fun m₁ m₂ h ↦ by
        have h1 := (finSubsetEquiv S₀).injective (Sum.inl.inj (eAll.injective h))
        exact Fin.ext (by simpa [Fin.ext_iff] using h1) }
  have hidx : ∀ m : Fin S₀.card,
      idx m = eAll (Sum.inl (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) m))) := fun _ ↦ rfl
  let aPatched : Fin k → V := fun r ↦ if r ∈ S₀ then a u₀ r else a (eI u).1 r
  let t₁ : Fin ((k + ℓ) + 1) → V :=
    Sum.elim aPatched (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) ∘ eAll.symm
  let t₂ : Fin ((k + ℓ) + 1) → V :=
    Sum.elim (a (eI u).1) (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) ∘ eAll.symm
  have hu_in_Iin : (eI u).1 ∈ I_in := Finset.mem_of_mem_erase (eI u).2
  have hu_in_I1 : (eI u).1 ∈ I₁ := (Finset.mem_filter.mp (hI_in_sub hu_in_Iin)).1
  have hu₀_in_I1 : u₀ ∈ I₁ := (Finset.mem_filter.mp (hI_in_sub hu₀)).1
  have hκ_eq :
      κ (fun m ↦ ⟨a u₀ (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) m)), hu_in u₀ hu₀_in_I1 m⟩) =
      κ (fun m ↦ ⟨a (eI u).1 (finSubsetEquiv S₀ (Fin.castAdd (k - S₀.card) m)),
        hu_in (eI u).1 hu_in_I1 m⟩) := by
    have h1 := (Finset.mem_filter.mp (hI_in_sub hu₀)).2
    have h2 := (Finset.mem_filter.mp (hI_in_sub hu_in_Iin)).2
    have h3 : hκ_tag u₀ = hκ_tag (eI u).1 := h1.trans h2.symm
    simpa [hκ_tag, hu₀_in_I1, hu_in_I1] using h3
  have hiff := hκ ψFin hqFin idx t₁ t₂
    (fun m ↦ by
      have hmem := finSubsetEquiv_castAdd_mem S₀ m
      simp only [t₁, Function.comp_apply, hidx, Equiv.symm_apply_apply,
        Sum.elim_inl, aPatched, hmem, ↓reduceIte]
      exact hu_in u₀ hu₀_in_I1 m)
    (fun m ↦ by
      simp only [t₂, Function.comp_apply, hidx, Equiv.symm_apply_apply, Sum.elim_inl]
      exact hu_in (eI u).1 hu_in_I1 m)
    (by
      convert hκ_eq using 1
      · congr 1; funext m; apply Subtype.ext
        have hmem := finSubsetEquiv_castAdd_mem S₀ m
        simp [t₁, hidx, aPatched, hmem]
      · congr 1; funext m; apply Subtype.ext
        simp [t₂, hidx])
    (fun x hx ↦ by
      rcases h : eAll.symm x with r | (s | w)
      · have hrnS₀ : r ∉ S₀ := by
          intro hrS₀
          apply hx
          refine ⟨S₀.equivFin ⟨r, hrS₀⟩, ?_⟩
          have h1 := finSubsetEquiv_castAdd_equivFin S₀ hrS₀
          rw [hidx, h1, ← h, eAll.apply_symm_apply]
        refine ⟨by simp [t₁, t₂, h, aPatched, hrnS₀], ?_⟩
        simp only [t₁, Function.comp_apply, h, Sum.elim_inl, aPatched, hrnS₀, ↓reduceIte]
        exact hu_out (eI u).1 hu_in_I1 r hrnS₀
      · refine ⟨by simp [t₁, t₂, h], ?_⟩
        simp only [t₁, Function.comp_apply, h, Sum.elim_inr, Sum.elim_inl]
        have hvJ : (eJ v).1 ∈ J_out := (Finset.mem_sdiff.mp (hJ'_sub (eJ v).2)).1
        exact lt_of_le_of_lt (by exact_mod_cast hBR) (hJ_out (eJ v).1 hvJ s)
      · refine ⟨by simp [t₁, t₂, h], ?_⟩
        simp only [t₁, Function.comp_apply, h, Sum.elim_inr]
        have hjJ := Finset.mem_sdiff.mp (hJ'_sub (eJ j).2)
        have hiI : (eI i).1 ∈ I_in := Finset.mem_of_mem_erase (eI i).2
        by_contra hle
        rw [not_lt] at hle
        exact hjJ.2 (Finset.mem_biUnion.mpr ⟨(eI i).1, hiI,
          Finset.mem_filter.mpr ⟨hjJ.1, hle⟩⟩))
  let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
  simp only [ψFin, Formula.realize_relabel, t₁, t₂] at hiff
  have heq1 : (Sum.elim aPatched (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) ∘
      eAll.symm) ∘ eAll =
      Sum.elim aPatched (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) := by
    funext x; simp
  have heq2 : (Sum.elim (a (eI u).1) (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) ∘
      eAll.symm) ∘ eAll =
      Sum.elim (a (eI u).1) (Sum.elim (b (eJ v).1) (fun _ ↦ z (eI i).1 (eJ j).1)) := by
    funext x; simp
  rw [heq1, heq2] at hiff
  rw [hiff, hz (eI u).1 (eJ v).1 (eI i).1 (eJ j).1]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eI.injective (Subtype.ext h1), eJ.injective (Subtype.ext h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun x ↦ (eI x).1) h1, congrArg (fun x ↦ (eJ x).1) h2⟩⟩

/-- **Bipartite grid-witness exclusion for equivalence-homogeneous bounded twin-width**: for every
`d, k, ℓ, t : ℕ` and formula `ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)`, there
exists `K : ℕ` such that no finite `t`-colored graph `(G, eqv, col)` with
`HasEqvTwinWidthLe G eqv d` admits a `K × K` bipartite grid witness for `ψ`. -/
theorem exists_bipGridBound_of_hasEqvTwinWidthLe.{u} (d : ℕ) :
    ∀ (n : ℕ) (k ℓ : ℕ), k + ℓ = n →
      ∀ (t : ℕ) (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)),
        ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
          (col : Fin t → Set V), HasEqvTwinWidthLe G eqv d →
          ¬HasEqvBipGridWitness G eqv col ψ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k ℓ hkl t ψ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hk0 : k = 0 := by omega
      have hℓ0 : ℓ = 0 := by omega
      subst hk0; subst hℓ0
      refine ⟨2, fun {V} _ G eqv col _ ⟨a, b, z, hz⟩ ↦ ?_⟩
      have ha : a 0 = a 1 := Subsingleton.elim _ _
      have h1 := (hz 0 0 0 0).mpr ⟨rfl, rfl⟩
      rw [ha] at h1
      have h2 := (hz 1 0 0 0).mp h1
      exact absurd h2.1 (by decide)
    · -- Precompute uniform IH bound `K_prev` over all nonempty subset substitutions on `k` or `ℓ`.
      classical
      have hex_L : ∀ S : {S : Finset (Fin k) // S.Nonempty},
          ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
            (col' : Fin (t + S.1.card) → Set V),
            HasEqvTwinWidthLe G eqv d →
            ¬HasEqvBipGridWitness G eqv col' (substSubsetLeft S.1 ψ) K := by
        intro S
        have hpos : 0 < S.1.card := S.2.card_pos
        have hle : S.1.card ≤ k := (Finset.card_le_univ S.1).trans (by simp)
        exact ih ((k - S.1.card) + ℓ) (by omega) (k - S.1.card) ℓ rfl (t + S.1.card)
          (substSubsetLeft S.1 ψ)
      have hex_R : ∀ S : {S : Finset (Fin ℓ) // S.Nonempty},
          ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
            (col' : Fin (t + S.1.card) → Set V),
            HasEqvTwinWidthLe G eqv d →
            ¬HasEqvBipGridWitness G eqv col' (substSubsetLeft S.1 (swapFormula ψ)) K := by
        intro S
        have hpos : 0 < S.1.card := S.2.card_pos
        have hle : S.1.card ≤ ℓ := (Finset.card_le_univ S.1).trans (by simp)
        exact ih ((ℓ - S.1.card) + k) (by omega) (ℓ - S.1.card) k rfl (t + S.1.card)
          (substSubsetLeft S.1 (swapFormula ψ))
      choose KL hKL using hex_L
      choose KR hKR using hex_R
      let K_prev := max (Finset.univ.sup KL) (Finset.univ.sup KR) + 1
      have hKprev_pos : 0 < K_prev := Nat.succ_pos _
      -- Parameters for the contraction-step pigeonhole & double empty annulus.
      set q := quantifierRank ψ
      have hq_swap : quantifierRank (swapFormula ψ) = q := by simp [swapFormula, q]
      let m_max := max k ℓ
      let R_max := (2 * m_max + 2) * 2 ^ (q + 1)
      let D := (d + 1) ^ R_max
      let C_type := Finset.univ.sup fun m : Fin (m_max + 1) ↦ redBallTypeBound t d R_max q m.1
      let C_cap := Finset.univ.sup fun m : Fin (m_max + 2) ↦ redBallTypeBound t d R_max q m.1
      let M_half := (m_max + 1) * (m_max + 1) * 2 ^ m_max * C_type * K_prev + 1
      let M := 2 * M_half + 2
      let J_need := (K_prev + 1) * C_cap + K_prev
      let K₃ := 2 * D * M + J_need + M + 2
      -- Account for greedy bipartite disjointness + two sunflower steps.
      let K₂ := (k + ℓ + 1) * K₃ + 2
      let K_patB := (ℓ + 1) ^ ℓ * K_prev + K₂
      obtain ⟨N_B, hN_B⟩ := PaperLib.Combinatorics.exists_sunflower.{u} ℓ K_patB
      let K_patA := (k + 1) ^ k * K_prev + N_B
      obtain ⟨N_A, hN_A⟩ := PaperLib.Combinatorics.exists_sunflower.{u} k K_patA
      refine ⟨N_A, fun {V} _ G eqv col hG ⟨a₀, b₀, z₀, hz₀⟩ ↦ ?_⟩
      -- Step 1A: Sunflower on `A_u := Finset.univ.image (a₀ u)`.
      obtain ⟨IA, coreA, hIA_card, hIA_sf⟩ := hN_A (fun u ↦ Finset.univ.image (a₀ u))
        fun u ↦ Finset.card_image_le.trans (by simp)
      by_cases hcoreA : coreA.Nonempty
      · -- Some `x₀ ∈ coreA` appears in every `a₀ u` (`u ∈ IA`); pigeonhole on its coordinate `r₀`.
        obtain ⟨x₀, hx₀⟩ := hcoreA
        have hNB2 : 2 ≤ N_B := by
          obtain ⟨I', _, hI', _⟩ :=
            hN_B (fun _ : Fin N_B ↦ (∅ : Finset PUnit.{u + 1})) (fun _ ↦ by simp)
          have hle := Finset.card_le_univ I'
          rw [hI', Fintype.card_fin] at hle
          have : 2 ≤ K_patB := by dsimp [K_patB, K₂]; omega
          omega
        have hex_r : ∀ u ∈ IA, ∃ r : Fin k, a₀ u r = x₀ := by
          intro u hu
          have hcard2 : 2 ≤ IA.card := by
            rw [hIA_card]; dsimp [K_patA]; omega
          obtain ⟨v, hv, hne⟩ := Finset.exists_mem_ne (show 1 < IA.card by omega) u
          have hx_inter : x₀ ∈ Finset.univ.image (a₀ u) ∩ Finset.univ.image (a₀ v) :=
            (hIA_sf u hu v hv hne.symm).symm ▸ hx₀
          obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx_inter).1
          exact ⟨r, hr⟩
        choose fr hfr using hex_r
        have hk_pos : 0 < k := by
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hIA_card]; dsimp [K_patA]; omega :
            0 < IA.card)
          exact Fin.pos (fr u hu)
        let tagR (u : Fin N_A) : Fin k :=
          if hu : u ∈ IA then fr u hu else ⟨0, hk_pos⟩
        have hIA_pigeon : Fintype.card (Fin k) * (K_prev - 1) + 1 ≤ IA.card := by
          rw [Fintype.card_fin, hIA_card]
          have hpow : k ≤ (k + 1) ^ k := by
            calc k ≤ k + 1 := Nat.le_succ k
              _ = (k + 1) ^ 1 := (pow_one _).symm
              _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos k) hk_pos
          have hmul : k * (K_prev - 1) ≤ (k + 1) ^ k * K_prev :=
            Nat.mul_le_mul hpow (Nat.sub_le _ _)
          dsimp [K_patA]; omega
        obtain ⟨r₀, hr₀_card⟩ :=
          PaperLib.Combinatorics.exists_finset_fiber_card_ge hIA_pigeon tagR
        obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hr₀_card
        let S₀ : Finset (Fin k) := {r₀}
        have hS₀_ne : S₀.Nonempty := Finset.singleton_nonempty r₀
        obtain ⟨col', hcol'⟩ := exists_appendColors_substSubsetLeft_eqv G eqv col S₀ ψ (fun _ ↦ x₀)
        let eI : Fin K_prev ≃ I' := (I'.equivFinOfCardEq hI'_card).symm
        have hwit : HasEqvBipGridWitness G eqv col' (substSubsetLeft S₀ ψ) K_prev := by
          refine ⟨fun u j ↦ a₀ (eI u).1 (finSubsetEquiv S₀ (Fin.natAdd S₀.card j)),
            fun v s ↦ b₀ (eI v).1 s, fun i j ↦ z₀ (eI i).1 (eI j).1, fun u v i j ↦ ?_⟩
          rw [hcol' (a₀ (eI u).1) (b₀ (eI v).1) (fun _ ↦ z₀ (eI i).1 (eI j).1)]
          have hpatch : (fun r ↦ if r ∈ S₀ then x₀ else a₀ (eI u).1 r) = a₀ (eI u).1 := by
            funext r
            by_cases hr : r = r₀
            · rw [hr]
              have huF := Finset.mem_filter.mp (hI'_sub (eI u).2)
              have hfr_eq : fr (eI u).1 huF.1 = r₀ := by simpa [tagR, huF.1] using huF.2
              simp only [S₀, Finset.mem_singleton, ↓reduceIte]
              rw [← hfr_eq, hfr (eI u).1 huF.1]
            · simp [S₀, hr]
          rw [hpatch, hz₀ (eI u).1 (eI v).1 (eI i).1 (eI j).1]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eI.injective (Subtype.ext h1), eI.injective (Subtype.ext h2)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun x ↦ (eI x).1) h1, congrArg (fun x ↦ (eI x).1) h2⟩⟩
        have hK_le : KL ⟨S₀, hS₀_ne⟩ ≤ K_prev :=
          (Finset.le_sup (f := KL) (Finset.mem_univ ⟨S₀, hS₀_ne⟩)).trans
            ((le_max_left _ _).trans (Nat.le_succ _))
        -- Restrict `hwit` from `K_prev` to `KL ⟨S₀, hS₀_ne⟩`.
        obtain ⟨a', b', z', hz'⟩ := hwit
        let emb : Fin (KL ⟨S₀, hS₀_ne⟩) ↪ Fin K_prev := Fin.castLEEmb hK_le
        exact hKL ⟨S₀, hS₀_ne⟩ G eqv col' hG
          ⟨fun u ↦ a' (emb u), fun v ↦ b' (emb v), fun i j ↦ z' (emb i) (emb j),
            fun u v i j ↦ by rw [hz']; simp [emb.injective.eq_iff]⟩
      · -- `coreA = ∅`: take `N_B` indices from `IA`, where `A_u` are pairwise disjoint!
        rw [Finset.not_nonempty_iff_eq_empty] at hcoreA
        obtain ⟨IA', hIA'_sub, hIA'_card⟩ := Finset.exists_subset_card_eq
          (show N_B ≤ IA.card by rw [hIA_card]; omega)
        let eA : Fin N_B ≃ IA' := (IA'.equivFinOfCardEq hIA'_card).symm
        let a₁ : Fin N_B → Fin k → V := fun u ↦ a₀ (eA u).1
        let b₁ : Fin N_B → Fin ℓ → V := fun v ↦ b₀ (eA v).1
        let z₁ : Fin N_B → Fin N_B → V := fun i j ↦ z₀ (eA i).1 (eA j).1
        have hz₁ : ∀ u v i j : Fin N_B,
            @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ ψ
              (Sum.elim (a₁ u) (Sum.elim (b₁ v) (fun _ ↦ z₁ i j))) ↔ (u = i ∧ v = j) := by
          intro u v i j
          rw [hz₀]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eA.injective (Subtype.ext h1), eA.injective (Subtype.ext h2)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun x ↦ (eA x).1) h1, congrArg (fun x ↦ (eA x).1) h2⟩⟩
        have hdisjA₁ : ∀ u v : Fin N_B, u ≠ v →
            Disjoint (Finset.univ.image (a₁ u)) (Finset.univ.image (a₁ v)) := by
          intro u v huv
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact (hIA_sf _ (hIA'_sub (eA u).2) _ (hIA'_sub (eA v).2)
            (fun h ↦ huv (eA.injective (Subtype.ext h)))).trans hcoreA
        -- Step 1B: Sunflower on `B_v := Finset.univ.image (b₁ v)`.
        obtain ⟨IB, coreB, hIB_card, hIB_sf⟩ := hN_B (fun v ↦ Finset.univ.image (b₁ v))
          fun v ↦ Finset.card_image_le.trans (by simp)
        by_cases hcoreB : coreB.Nonempty
        · obtain ⟨y₀, hy₀⟩ := hcoreB
          have hex_s : ∀ v ∈ IB, ∃ s : Fin ℓ, b₁ v s = y₀ := by
            intro v hv
            have hcard2 : 2 ≤ IB.card := by rw [hIB_card]; dsimp [K_patB, K₂]; omega
            obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (show 1 < IB.card by omega) v
            have hy_inter : y₀ ∈ Finset.univ.image (b₁ v) ∩ Finset.univ.image (b₁ w) :=
              (hIB_sf v hv w hw hne.symm).symm ▸ hy₀
            obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy_inter).1
            exact ⟨s, hs⟩
          choose fs hfs using hex_s
          have hℓ_pos : 0 < ℓ := by
            obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [hIB_card]; dsimp [K_patB, K₂]; omega :
              0 < IB.card)
            exact Fin.pos (fs v hv)
          let tagS (v : Fin N_B) : Fin ℓ :=
            if hv : v ∈ IB then fs v hv else ⟨0, hℓ_pos⟩
          have hIB_pigeon : Fintype.card (Fin ℓ) * (K_prev - 1) + 1 ≤ IB.card := by
            rw [Fintype.card_fin, hIB_card]
            have hpow : ℓ ≤ (ℓ + 1) ^ ℓ := by
              calc ℓ ≤ ℓ + 1 := Nat.le_succ ℓ
                _ = (ℓ + 1) ^ 1 := (pow_one _).symm
                _ ≤ (ℓ + 1) ^ ℓ := Nat.pow_le_pow_right (Nat.succ_pos ℓ) hℓ_pos
            have hmul : ℓ * (K_prev - 1) ≤ (ℓ + 1) ^ ℓ * K_prev :=
              Nat.mul_le_mul hpow (Nat.sub_le _ _)
            have : 1 ≤ K₂ := by dsimp [K₂]; omega
            omega
          obtain ⟨s₀, hs₀_card⟩ :=
            PaperLib.Combinatorics.exists_finset_fiber_card_ge hIB_pigeon tagS
          obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hs₀_card
          let S₀ : Finset (Fin ℓ) := {s₀}
          have hS₀_ne : S₀.Nonempty := Finset.singleton_nonempty s₀
          obtain ⟨col', hcol'⟩ := exists_appendColors_substSubsetLeft_eqv G eqv col S₀
            (swapFormula ψ) (fun _ ↦ y₀)
          let eI : Fin K_prev ≃ I' := (I'.equivFinOfCardEq hI'_card).symm
          have hwit : HasEqvBipGridWitness G eqv col'
              (substSubsetLeft S₀ (swapFormula ψ)) K_prev := by
            refine ⟨fun u j ↦ b₁ (eI u).1 (finSubsetEquiv S₀ (Fin.natAdd S₀.card j)),
              fun v r ↦ a₁ (eI v).1 r, fun i j ↦ z₁ (eI j).1 (eI i).1, fun u v i j ↦ ?_⟩
            rw [hcol' (b₁ (eI u).1) (a₁ (eI v).1) (fun _ ↦ z₁ (eI j).1 (eI i).1)]
            have hpatch : (fun s ↦ if s ∈ S₀ then y₀ else b₁ (eI u).1 s) = b₁ (eI u).1 := by
              funext s
              by_cases hs : s = s₀
              · rw [hs]
                have huF := Finset.mem_filter.mp (hI'_sub (eI u).2)
                have hfs_eq : fs (eI u).1 huF.1 = s₀ := by simpa [tagS, huF.1] using huF.2
                simp only [S₀, Finset.mem_singleton, ↓reduceIte]
                rw [← hfs_eq, hfs (eI u).1 huF.1]
              · simp [S₀, hs]
            rw [hpatch]
            let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
            simp only [swapFormula, Formula.realize_relabel]
            have heq : (Sum.elim (b₁ (eI u).1) (Sum.elim (a₁ (eI v).1)
                (fun _ ↦ z₁ (eI j).1 (eI i).1)) ∘ fun (x : Fin k ⊕ Fin ℓ ⊕ Fin 1) ↦
                match x with
                | Sum.inl r => Sum.inr (Sum.inl r)
                | Sum.inr (Sum.inl s) => Sum.inl s
                | Sum.inr (Sum.inr w) => Sum.inr (Sum.inr w)) =
                Sum.elim (a₁ (eI v).1) (Sum.elim (b₁ (eI u).1) (fun _ ↦ z₁ (eI j).1 (eI i).1)) := by
              funext x; rcases x with r | (s | w) <;> rfl
            rw [heq, hz₁ (eI v).1 (eI u).1 (eI j).1 (eI i).1, and_comm]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eI.injective (Subtype.ext h1), eI.injective (Subtype.ext h2)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun x ↦ (eI x).1) h1, congrArg (fun x ↦ (eI x).1) h2⟩⟩
          have hK_le : KR ⟨S₀, hS₀_ne⟩ ≤ K_prev :=
            (Finset.le_sup (f := KR) (Finset.mem_univ ⟨S₀, hS₀_ne⟩)).trans
              ((le_max_right _ _).trans (Nat.le_succ _))
          obtain ⟨a', b', z', hz'⟩ := hwit
          let emb : Fin (KR ⟨S₀, hS₀_ne⟩) ↪ Fin K_prev := Fin.castLEEmb hK_le
          exact hKR ⟨S₀, hS₀_ne⟩ G eqv col' hG
            ⟨fun u ↦ a' (emb u), fun v ↦ b' (emb v), fun i j ↦ z' (emb i) (emb j),
              fun u v i j ↦ by rw [hz']; simp [emb.injective.eq_iff]⟩
        · -- Both `coreA = ∅` and `coreB = ∅`: extract `K₃ × K₃` with all `2 * K₃` blocks disjoint!
          rw [Finset.not_nonempty_iff_eq_empty] at hcoreB
          obtain ⟨IB', hIB'_sub, hIB'_card⟩ := Finset.exists_subset_card_eq
            (show K₂ ≤ IB.card by rw [hIB_card]; dsimp [K_patB]; omega)
          let eB : Fin K₂ ≃ IB' := (IB'.equivFinOfCardEq hIB'_card).symm
          let a₂ : Fin K₂ → Fin k → V := fun u ↦ a₁ (eB u).1
          let b₂ : Fin K₂ → Fin ℓ → V := fun v ↦ b₁ (eB v).1
          let z₂ : Fin K₂ → Fin K₂ → V := fun i j ↦ z₁ (eB i).1 (eB j).1
          have hz₂ : ∀ u v i j : Fin K₂,
              @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ ψ
                (Sum.elim (a₂ u) (Sum.elim (b₂ v) (fun _ ↦ z₂ i j))) ↔ (u = i ∧ v = j) := by
            intro u v i j
            rw [hz₁]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eB.injective (Subtype.ext h1), eB.injective (Subtype.ext h2)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun x ↦ (eB x).1) h1, congrArg (fun x ↦ (eB x).1) h2⟩⟩
          have hdisjA₂ : ∀ u₁ u₂ : Fin K₂, u₁ ≠ u₂ →
              Disjoint (Finset.univ.image (a₂ u₁)) (Finset.univ.image (a₂ u₂)) := fun u₁ u₂ hne ↦
            hdisjA₁ _ _ (fun h ↦ hne (eB.injective (Subtype.ext h)))
          have hdisjB₂ : ∀ v₁ v₂ : Fin K₂, v₁ ≠ v₂ →
              Disjoint (Finset.univ.image (b₂ v₁)) (Finset.univ.image (b₂ v₂)) := by
            intro v₁ v₂ hne
            rw [Finset.disjoint_iff_inter_eq_empty]
            exact (hIB_sf _ (hIB'_sub (eB v₁).2) _ (hIB'_sub (eB v₂).2)
              (fun h ↦ hne (eB.injective (Subtype.ext h)))).trans hcoreB
          -- Pick first `K₃` indices for `A`; their union hits at most `k * K₃` sets `B_v`!
          have hK₃_le : K₃ ≤ K₂ := by
            calc K₃ = 1 * K₃ := (one_mul _).symm
              _ ≤ (k + ℓ + 1) * K₃ := Nat.mul_le_mul_right _ (by omega)
              _ ≤ K₂ := by dsimp [K₂]; omega
          let eLA : Fin K₃ ↪ Fin K₂ := Fin.castLEEmb hK₃_le
          let unionA : Finset V :=
            Finset.univ.biUnion fun u : Fin K₃ ↦ Finset.univ.image (a₂ (eLA u))
          have hunionA_card : unionA.card ≤ k * K₃ := by
            calc unionA.card ≤ ∑ u : Fin K₃, (Finset.univ.image (a₂ (eLA u))).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _u : Fin K₃, k :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
              _ = K₃ * k := by simp
              _ = k * K₃ := Nat.mul_comm _ _
          let goodB : Finset (Fin K₂) := Finset.univ.filter fun v : Fin K₂ ↦
            Disjoint (Finset.univ.image (b₂ v)) unionA
          have hbadB_le : (Finset.univ.filter fun v : Fin K₂ ↦
              ¬Disjoint (Finset.univ.image (b₂ v)) unionA).card ≤ unionA.card := by
            -- Each `v` in `badB` picks an element `x ∈ B_v ∩ unionA`; since `B_v` are disjoint,
            -- `v ↦ x` is injective!
            have hex_x : ∀ v ∈ Finset.univ.filter (fun v : Fin K₂ ↦
                ¬Disjoint (Finset.univ.image (b₂ v)) unionA),
                ∃ x ∈ unionA, x ∈ Finset.univ.image (b₂ v) := by
              intro v hv
              have hnd := (Finset.mem_filter.mp hv).2
              rw [Finset.not_disjoint_iff] at hnd
              obtain ⟨x, h1, h2⟩ := hnd
              exact ⟨x, h2, h1⟩
            choose fx hfxU hfxB using hex_x
            refine Finset.card_le_card_of_injOn (fun v ↦
                if hv : v ∈ Finset.univ.filter (fun v : Fin K₂ ↦
                  ¬Disjoint (Finset.univ.image (b₂ v)) unionA) then fx v hv
                else
                  z₂ ⟨0, by dsimp [K₂]; omega⟩ ⟨0, by dsimp [K₂]; omega⟩) ?_ ?_
            · intro v hv
              have hv' := Finset.mem_coe.mp hv
              rw [Finset.mem_coe]; simp only [hv', ↓reduceDIte]
              exact hfxU v hv'
            · intro v₁ hv₁ v₂ hv₂ heq
              have hv₁' := Finset.mem_coe.mp hv₁
              have hv₂' := Finset.mem_coe.mp hv₂
              simp only [hv₁', hv₂', ↓reduceDIte] at heq
              by_contra hne
              exact Finset.disjoint_left.mp (hdisjB₂ v₁ v₂ hne) (hfxB v₁ hv₁')
                (heq ▸ hfxB v₂ hv₂')
          have hgoodB_card : K₃ ≤ goodB.card := by
            have hsum := card_filter_add_not (Finset.univ : Finset (Fin K₂))
              (fun v ↦ Disjoint (Finset.univ.image (b₂ v)) unionA)
            rw [Finset.card_univ, Fintype.card_fin] at hsum
            have : K₂ = (k + ℓ + 1) * K₃ + 2 := rfl
            have hle : k * K₃ ≤ (k + ℓ) * K₃ := Nat.mul_le_mul_right K₃ (by omega)
            have : (k + ℓ + 1) * K₃ = (k + ℓ) * K₃ + K₃ := by ring
            dsimp only [goodB]; omega
          obtain ⟨JB, hJB_sub, hJB_card⟩ := Finset.exists_subset_card_eq hgoodB_card
          let eLB : Fin K₃ ≃ JB := (JB.equivFinOfCardEq hJB_card).symm
          let a : Fin K₃ → Fin k → V := fun u ↦ a₂ (eLA u)
          let b : Fin K₃ → Fin ℓ → V := fun v ↦ b₂ (eLB v).1
          let z : Fin K₃ → Fin K₃ → V := fun i j ↦ z₂ (eLA i) (eLB j).1
          have hz : ∀ u v i j : Fin K₃,
              @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ ψ
                (Sum.elim (a u) (Sum.elim (b v) (fun _ ↦ z i j))) ↔ (u = i ∧ v = j) := by
            intro u v i j
            rw [hz₂]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨eLA.injective h1, eLB.injective (Subtype.ext h2)⟩,
              fun ⟨h1, h2⟩ ↦ ⟨congrArg eLA h1, congrArg (fun x ↦ (eLB x).1) h2⟩⟩
          -- All `2 * K₃` sets `A_u` and `B_v` are pairwise disjoint!
          have hdisjAA : ∀ u₁ u₂ : Fin K₃, u₁ ≠ u₂ →
              Disjoint (Finset.univ.image (a u₁)) (Finset.univ.image (a u₂)) := fun u₁ u₂ hne ↦
            hdisjA₂ _ _ (fun h ↦ hne (eLA.injective h))
          have hdisjBB : ∀ v₁ v₂ : Fin K₃, v₁ ≠ v₂ →
              Disjoint (Finset.univ.image (b v₁)) (Finset.univ.image (b v₂)) := fun v₁ v₂ hne ↦
            hdisjB₂ _ _ (fun h ↦ hne (eLB.injective (Subtype.ext h)))
          have hdisjAB : ∀ u v : Fin K₃,
              Disjoint (Finset.univ.image (a u)) (Finset.univ.image (b v)) := by
            intro u v
            have hgood := (Finset.mem_filter.mp (hJB_sub (eLB v).2)).2
            exact hgood.symm.mono_left (Finset.subset_biUnion_of_mem
              (fun u' : Fin K₃ ↦ Finset.univ.image (a₂ (eLA u'))) (Finset.mem_univ u))
          -- Step 2: Apply `exists_first_heavy_part` to the contraction sequence of `G`!
          have ⟨seq, hseq', hlw, heqv_seq⟩ : ∃ seq : List (Finset (Finset V)),
              _root_.SimpleGraph.IsContractionSeq seq ∧ (∀ P ∈ seq, G.partitionWidth P ≤ d) ∧
              (∀ P ∈ seq, ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
                (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y)) := by
            obtain ⟨_, _, seq, hseq, hwseq, heqv_s⟩ := hG
            refine ⟨seq, by convert hseq, (fun P hP ↦ ?_), heqv_s⟩
            have := (_root_.SimpleGraph.contractionSeqWidth_le_iff).mp hwseq P hP
            convert this
          let hitsA (X : Finset V) : ℕ :=
            (Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ X).card
          let hitsB (X : Finset V) : ℕ :=
            (Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ X).card
          let hits (X : Finset V) : ℕ := hitsA X + hitsB X
          have hhits_union : ∀ X₁ X₂, hits (X₁ ∪ X₂) ≤ hits X₁ + hits X₂ := by
            intro X₁ X₂
            have hA : hitsA (X₁ ∪ X₂) ≤ hitsA X₁ + hitsA X₂ := by
              have hsub : (Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ X₁ ∪ X₂) ⊆
                  (Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ X₁) ∪
                  (Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ X₂) := by
                intro u hu
                obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hu
                rcases Finset.mem_union.mp hr with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h1⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, h2⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hB : hitsB (X₁ ∪ X₂) ≤ hitsB X₁ + hitsB X₂ := by
              have hsub : (Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ X₁ ∪ X₂) ⊆
                  (Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ X₁) ∪
                  (Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ X₂) := by
                intro v hv
                obtain ⟨_, s, hs⟩ := Finset.mem_filter.mp hv
                rcases Finset.mem_union.mp hs with h1 | h2
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, h1⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, h2⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            dsimp [hits]; omega
          have hhits_sing : ∀ x : V, hits {x} ≤ 1 := by
            intro x
            by_cases hA : hitsA {x} = 0
            · have hB : hitsB {x} ≤ 1 := Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
                obtain ⟨_, s₁, hs₁⟩ := Finset.mem_filter.mp hv₁
                obtain ⟨_, s₂, hs₂⟩ := Finset.mem_filter.mp hv₂
                by_contra hne
                exact Finset.disjoint_left.mp (hdisjBB v₁ v₂ hne)
                  (Finset.mem_image.mpr ⟨s₁, Finset.mem_univ _, Finset.mem_singleton.mp hs₁⟩)
                  (Finset.mem_image.mpr ⟨s₂, Finset.mem_univ _, Finset.mem_singleton.mp hs₂⟩)
              dsimp [hits]; omega
            · have hA1 : hitsA {x} ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
                obtain ⟨_, r₁, hr₁⟩ := Finset.mem_filter.mp hu₁
                obtain ⟨_, r₂, hr₂⟩ := Finset.mem_filter.mp hu₂
                by_contra hne
                exact Finset.disjoint_left.mp (hdisjAA u₁ u₂ hne)
                  (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, Finset.mem_singleton.mp hr₁⟩)
                  (Finset.mem_image.mpr ⟨r₂, Finset.mem_univ _, Finset.mem_singleton.mp hr₂⟩)
              have hB0 : hitsB {x} = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro v _ ⟨s, hs⟩
                obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hA)
                obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hu
                exact Finset.disjoint_left.mp (hdisjAB u v)
                  (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, Finset.mem_singleton.mp hr⟩)
                  (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, Finset.mem_singleton.mp hs⟩)
              dsimp [hits]; omega
          have hhits_univ : M ≤ hits Finset.univ := by
            have hkℓ : 0 < k ∨ 0 < ℓ := by omega
            rcases hkℓ with hkpos | hℓpos
            · have hA : hitsA Finset.univ = K₃ := by
                have hfilt : (Finset.univ.filter fun u : Fin K₃ ↦
                    ∃ r : Fin k, a u r ∈ (Finset.univ : Finset V)) = Finset.univ := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                  exact ⟨⟨0, hkpos⟩, trivial⟩
                dsimp only [hitsA]; rw [hfilt]; simp
              dsimp [hits, K₃]; omega
            · have hB : hitsB Finset.univ = K₃ := by
                have hfilt : (Finset.univ.filter fun v : Fin K₃ ↦
                    ∃ s : Fin ℓ, b v s ∈ (Finset.univ : Finset V)) = Finset.univ := by
                  ext v
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                  exact ⟨⟨0, hℓpos⟩, trivial⟩
                dsimp only [hitsB]; rw [hfilt]; simp
              dsimp [hits, K₃]; omega
          obtain ⟨P, hPmem, X₀, hX₀P, hMX₀, hX₀2M, hotherM⟩ :=
            exists_first_heavy_part hseq' hits hhits_union (by simp [hits, hitsA, hitsB]) hhits_sing
              (by dsimp [M]; omega) hhits_univ
          have hP : _root_.SimpleGraph.IsFinsetPartition P := hseq'.2.2.1 P hPmem
          have hwP : G.partitionWidth P ≤ d := hlw P hPmem
          have heqvP : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y →
              (∀ x ∈ X, ∀ y ∈ Y, eqv x y) ∨ (∀ x ∈ X, ∀ y ∈ Y, ¬eqv x y) :=
            heqv_seq P hPmem
          -- Bound the number of `A_u` and `B_v` touching `redBall G P ⟨X₀, hX₀P⟩ R_max`.
          have hnearA_le : (Finset.univ.filter fun u : Fin K₃ ↦
              ∃ r : Fin k, ¬((R_max : ℕ∞) <
                (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r)))).card ≤ 2 * D * M := by
            have hsub : (Finset.univ.filter fun u : Fin K₃ ↦
                ∃ r : Fin k, ¬((R_max : ℕ∞) <
                  (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r)))) ⊆
                (redBall G P ⟨X₀, hX₀P⟩ R_max).biUnion fun W ↦
                  Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ W.1 := by
              intro u hu
              obtain ⟨_, r, hr⟩ := Finset.mem_filter.mp hu
              rw [not_lt] at hr
              exact Finset.mem_biUnion.mpr ⟨partOf hP (a u r), mem_redBall.mpr hr,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, mem_partOf hP _⟩⟩
            calc _ ≤ ∑ W ∈ redBall G P ⟨X₀, hX₀P⟩ R_max, hitsA W.1 :=
                  (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              _ ≤ ∑ _W ∈ redBall G P ⟨X₀, hX₀P⟩ R_max, 2 * M :=
                  Finset.sum_le_sum fun W _ ↦ by
                    by_cases hWX : W.1 = X₀
                    · rw [hWX]; dsimp [hits] at hX₀2M; omega
                    · have := hotherM W.1 W.2 hWX; dsimp [hits] at this; omega
              _ = (redBall G P ⟨X₀, hX₀P⟩ R_max).card * (2 * M) := by simp
              _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (card_redBall_le hwP ⟨X₀, hX₀P⟩ R_max)
              _ = 2 * D * M := by ring
          have hnearB_le : (Finset.univ.filter fun v : Fin K₃ ↦
              ∃ s : Fin ℓ, ¬((R_max : ℕ∞) <
                (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s)))).card ≤ 2 * D * M := by
            have hsub : (Finset.univ.filter fun v : Fin K₃ ↦
                ∃ s : Fin ℓ, ¬((R_max : ℕ∞) <
                  (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s)))) ⊆
                (redBall G P ⟨X₀, hX₀P⟩ R_max).biUnion fun W ↦
                  Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ W.1 := by
              intro v hv
              obtain ⟨_, s, hs⟩ := Finset.mem_filter.mp hv
              rw [not_lt] at hs
              exact Finset.mem_biUnion.mpr ⟨partOf hP (b v s), mem_redBall.mpr hs,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, mem_partOf hP _⟩⟩
            calc _ ≤ ∑ W ∈ redBall G P ⟨X₀, hX₀P⟩ R_max, hitsB W.1 :=
                  (Finset.card_le_card hsub).trans Finset.card_biUnion_le
              _ ≤ ∑ _W ∈ redBall G P ⟨X₀, hX₀P⟩ R_max, 2 * M :=
                  Finset.sum_le_sum fun W _ ↦ by
                    by_cases hWX : W.1 = X₀
                    · rw [hWX]; dsimp [hits] at hX₀2M; omega
                    · have := hotherM W.1 W.2 hWX; dsimp [hits] at this; omega
              _ = (redBall G P ⟨X₀, hX₀P⟩ R_max).card * (2 * M) := by simp
              _ ≤ D * (2 * M) := Nat.mul_le_mul_right _ (card_redBall_le hwP ⟨X₀, hX₀P⟩ R_max)
              _ = 2 * D * M := by ring
          -- Either `hitsA X₀ ≥ M_half` or `hitsB X₀ ≥ M_half`!
          have hsplit : M_half ≤ hitsA X₀ ∨ M_half ≤ hitsB X₀ := by
            dsimp [hits, M] at hMX₀; omega
          rcases hsplit with hA_heavy | hB_heavy
          · let I_hit := Finset.univ.filter fun u : Fin K₃ ↦ ∃ r : Fin k, a u r ∈ X₀
            let J_out := Finset.univ.filter fun v : Fin K₃ ↦
              ∀ s : Fin ℓ, (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s))
            have hJ_card : J_need ≤ J_out.card := by
              have hsum := card_filter_add_not (Finset.univ : Finset (Fin K₃))
                (fun v ↦ ∀ s : Fin ℓ,
                  (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s)))
              rw [Finset.card_univ, Fintype.card_fin] at hsum
              have hneg_eq : (Finset.univ.filter fun v : Fin K₃ ↦
                  ¬∀ s : Fin ℓ,
                    (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s))) =
                  (Finset.univ.filter fun v : Fin K₃ ↦
                    ∃ s : Fin ℓ, ¬((R_max : ℕ∞) <
                      (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s)))) := by
                ext v; simp
              rw [hneg_eq] at hsum
              have hJeq : J_out.card = (Finset.univ.filter fun v : Fin K₃ ↦
                  ∀ s : Fin ℓ,
                    (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (b v s))).card :=
                rfl
              have hK3 : K₃ = 2 * D * M + J_need + M + 2 := rfl
              omega
            have hC_le1 : (Finset.univ.sup fun m : Fin (k + 1) ↦
                redBallTypeBound t d R_max q m.1) ≤ C_type :=
              Finset.sup_le fun m _ ↦ Finset.le_sup (f := fun m : Fin (m_max + 1) ↦
                redBallTypeBound t d R_max q m.1)
                (Finset.mem_univ ⟨m.1, by dsimp [m_max]; omega⟩)
            have hC_le2 : (Finset.univ.sup fun m : Fin (k + 2) ↦
                redBallTypeBound t d R_max q m.1) ≤ C_cap :=
              Finset.sup_le fun m _ ↦ Finset.le_sup (f := fun m : Fin (m_max + 2) ↦
                redBallTypeBound t d R_max q m.1)
                (Finset.mem_univ ⟨m.1, by dsimp [m_max]; omega⟩)
            have hI_ok :
                ((k + 1) * (k + 1) * 2 ^ k *
                  (Finset.univ.sup fun m : Fin (k + 1) ↦
                    redBallTypeBound t d R_max q m.1)) * K_prev + 1 ≤ I_hit.card := by
              have h1 : (k + 1) * (k + 1) ≤ (m_max + 1) * (m_max + 1) :=
                Nat.mul_le_mul (by dsimp [m_max]; omega) (by dsimp [m_max]; omega)
              have h2 : 2 ^ k ≤ 2 ^ m_max := Nat.pow_le_pow_right (by omega) (le_max_left k ℓ)
              have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hC_le1
              have h4 := Nat.mul_le_mul_right K_prev h3
              exact (Nat.add_le_add_right h4 1).trans hA_heavy
            have hJ_ok :
                (K_prev + 1) *
                  (Finset.univ.sup fun m : Fin (k + 2) ↦
                    redBallTypeBound t d R_max q m.1) + K_prev ≤ J_out.card := by
              have h1 := Nat.mul_le_mul_left (K_prev + 1) hC_le2
              exact (Nat.add_le_add_right h1 K_prev).trans hJ_card
            obtain ⟨S₀, hS₀_ne, col', hwit⟩ := exists_reduced_bipGrid_of_heavy_left eqv hKprev_pos
              a b z hz hP heqvP hwP ⟨X₀, hX₀P⟩ R_max
              (Nat.mul_le_mul_right _ (by dsimp [m_max]; omega))
              I_hit (fun u hu ↦ (Finset.mem_filter.mp hu).2) hI_ok
              J_out (fun v hv ↦ (Finset.mem_filter.mp hv).2) hJ_ok
            have hK_le : KL ⟨S₀, hS₀_ne⟩ ≤ K_prev :=
              (Finset.le_sup (f := KL) (Finset.mem_univ ⟨S₀, hS₀_ne⟩)).trans
                ((le_max_left _ _).trans (Nat.le_succ _))
            obtain ⟨a', b', z', hz'⟩ := hwit
            let emb : Fin (KL ⟨S₀, hS₀_ne⟩) ↪ Fin K_prev := Fin.castLEEmb hK_le
            exact hKL ⟨S₀, hS₀_ne⟩ G eqv col' hG
              ⟨fun u ↦ a' (emb u), fun v ↦ b' (emb v), fun i j ↦ z' (emb i) (emb j),
                fun u v i j ↦ by rw [hz']; simp [emb.injective.eq_iff]⟩
          · -- Symmetric right-heavy case: invoke `exists_reduced_bipGrid_of_heavy_left` on swap!
            let I_hit := Finset.univ.filter fun v : Fin K₃ ↦ ∃ s : Fin ℓ, b v s ∈ X₀
            let J_out := Finset.univ.filter fun u : Fin K₃ ↦
              ∀ r : Fin k, (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r))
            have hJ_card : J_need ≤ J_out.card := by
              have hsum := card_filter_add_not (Finset.univ : Finset (Fin K₃))
                (fun u ↦ ∀ r : Fin k,
                  (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r)))
              rw [Finset.card_univ, Fintype.card_fin] at hsum
              have hneg_eq : (Finset.univ.filter fun u : Fin K₃ ↦
                  ¬∀ r : Fin k,
                    (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r))) =
                  (Finset.univ.filter fun u : Fin K₃ ↦
                    ∃ r : Fin k, ¬((R_max : ℕ∞) <
                      (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r)))) := by
                ext u; simp
              rw [hneg_eq] at hsum
              have hJeq : J_out.card = (Finset.univ.filter fun u : Fin K₃ ↦
                  ∀ r : Fin k,
                    (R_max : ℕ∞) < (redGraph G P).edist ⟨X₀, hX₀P⟩ (partOf hP (a u r))).card :=
                rfl
              have hK3 : K₃ = 2 * D * M + J_need + M + 2 := rfl
              omega
            have hC_le1 : (Finset.univ.sup fun m : Fin (ℓ + 1) ↦
                redBallTypeBound t d R_max (quantifierRank (swapFormula ψ)) m.1) ≤ C_type := by
              rw [hq_swap]
              exact Finset.sup_le fun m _ ↦ Finset.le_sup (f := fun m : Fin (m_max + 1) ↦
                redBallTypeBound t d R_max q m.1)
                (Finset.mem_univ ⟨m.1, by dsimp [m_max]; omega⟩)
            have hC_le2 : (Finset.univ.sup fun m : Fin (ℓ + 2) ↦
                redBallTypeBound t d R_max (quantifierRank (swapFormula ψ)) m.1) ≤ C_cap := by
              rw [hq_swap]
              exact Finset.sup_le fun m _ ↦ Finset.le_sup (f := fun m : Fin (m_max + 2) ↦
                redBallTypeBound t d R_max q m.1)
                (Finset.mem_univ ⟨m.1, by dsimp [m_max]; omega⟩)
            have hI_ok :
                ((ℓ + 1) * (ℓ + 1) * 2 ^ ℓ *
                  (Finset.univ.sup fun m : Fin (ℓ + 1) ↦
                    redBallTypeBound t d R_max
                      (quantifierRank (swapFormula ψ)) m.1)) * K_prev + 1 ≤
                I_hit.card := by
              have h1 : (ℓ + 1) * (ℓ + 1) ≤ (m_max + 1) * (m_max + 1) :=
                Nat.mul_le_mul (by dsimp [m_max]; omega) (by dsimp [m_max]; omega)
              have h2 : 2 ^ ℓ ≤ 2 ^ m_max := Nat.pow_le_pow_right (by omega) (le_max_right k ℓ)
              have h3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hC_le1
              have h4 := Nat.mul_le_mul_right K_prev h3
              exact (Nat.add_le_add_right h4 1).trans hB_heavy
            have hJ_ok :
                (K_prev + 1) *
                  (Finset.univ.sup fun m : Fin (ℓ + 2) ↦
                    redBallTypeBound t d R_max (quantifierRank (swapFormula ψ)) m.1) + K_prev ≤
                J_out.card := by
              have h1 := Nat.mul_le_mul_left (K_prev + 1) hC_le2
              exact (Nat.add_le_add_right h1 K_prev).trans hJ_card
            have hz_sw : ∀ u v i j : Fin K₃,
                @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ (swapFormula ψ)
                  (Sum.elim (b u) (Sum.elim (a v) (fun _ ↦ z j i))) ↔ (u = i ∧ v = j) := by
              intro u v i j
              let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
              simp only [swapFormula, Formula.realize_relabel]
              have heq : (Sum.elim (b u) (Sum.elim (a v) (fun _ ↦ z j i)) ∘
                  fun (x : Fin k ⊕ Fin ℓ ⊕ Fin 1) ↦
                    match x with
                    | Sum.inl r => Sum.inr (Sum.inl r)
                    | Sum.inr (Sum.inl s) => Sum.inl s
                    | Sum.inr (Sum.inr w) => Sum.inr (Sum.inr w)) =
                  Sum.elim (a v) (Sum.elim (b u) (fun _ ↦ z j i)) := by
                funext x; rcases x with r | (s | w) <;> rfl
              rw [heq, hz v u j i, and_comm]
            obtain ⟨S₀, hS₀_ne, col', hwit⟩ := exists_reduced_bipGrid_of_heavy_left eqv hKprev_pos
              b a (fun i j ↦ z j i) hz_sw hP heqvP hwP ⟨X₀, hX₀P⟩ R_max
              (by rw [hq_swap]; exact Nat.mul_le_mul_right _ (by dsimp [m_max]; omega))
              I_hit (fun v hv ↦ (Finset.mem_filter.mp hv).2) hI_ok
              J_out (fun u hu ↦ (Finset.mem_filter.mp hu).2) hJ_ok
            have hK_le : KR ⟨S₀, hS₀_ne⟩ ≤ K_prev :=
              (Finset.le_sup (f := KR) (Finset.mem_univ ⟨S₀, hS₀_ne⟩)).trans
                ((le_max_right _ _).trans (Nat.le_succ _))
            obtain ⟨a', b', z', hz'⟩ := hwit
            let emb : Fin (KR ⟨S₀, hS₀_ne⟩) ↪ Fin K_prev := Fin.castLEEmb hK_le
            exact hKR ⟨S₀, hS₀_ne⟩ G eqv col' hG
              ⟨fun u ↦ a' (emb u), fun v ↦ b' (emb v), fun i j ↦ z' (emb i) (emb j),
                fun u v i j ↦ by rw [hz']; simp [emb.injective.eq_iff]⟩

/-- **Bipartite grid-witness exclusion for bounded twin-width**: for every `d, k, ℓ, t : ℕ` and
formula `ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)`, there exists `K : ℕ` such that
no finite `t`-colored graph `(G, col)` with `G.HasTwinWidthLe d` admits a `K × K` bipartite grid
witness for `ψ`. -/
theorem exists_bipGridBound_of_hasTwinWidthLe.{u} (d : ℕ) :
    ∀ (n : ℕ) (k ℓ : ℕ), k + ℓ = n →
      ∀ (t : ℕ) (ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)),
        ∃ K : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (col : Fin t → Set V),
          _root_.SimpleGraph.HasTwinWidthLe G d → ¬HasBipGridWitness G col ψ K := by
  intro n k ℓ hkl t ψ
  obtain ⟨K, hK⟩ := exists_bipGridBound_of_hasEqvTwinWidthLe.{u} d n k ℓ hkl t ψ
  exact ⟨K, fun {V} _ G col hG hwit ↦
    hK G (· = ·) col (hasEqvTwinWidthLe_of_hasTwinWidthLe hG) hwit⟩

end GridExclusion

end PaperLib.SimpleGraph

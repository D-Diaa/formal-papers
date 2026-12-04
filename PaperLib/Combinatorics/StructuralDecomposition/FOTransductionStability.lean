module

public import PaperLib.Combinatorics.StructuralDecomposition.FOTransductionTww
public import PaperLib.Combinatorics.SimpleGraph.ChainNumber
import PaperLib.Combinatorics.Ramsey.HypergraphSunflower
import PaperLib.Combinatorics.StructuralDecomposition.FOTransductionGrid
import Mathlib.Tactic.FinCases

/-!
# Preservation of Stability Under First-Order Transductions of Bounded Twin-Width

This module proves that first-order graph transductions preserve stability (bounded chain number)
on graph families of bounded twin-width, unconditionally under standard Lean axioms.

The proof proceeds by outer induction on quantifier rank and inner structural induction on
`FirstOrder.Language.BoundedFormula` (`exists_tupleChainBound_of_hasTwinWidthLe_chainNumber`),
handling Boolean implications via `2`-tuple Ramsey extraction and universal quantifiers via
`4`-tuple Ramsey homogenization of all ten order types followed by bipartite grid-witness
exclusion (`exists_bipGridBound_of_hasEqvTwinWidthLe`) over clone-equivalence structures
`coloredEqvGraphStructure`. Combining this with `chainNumber_blowupGraph_le` and
`hasEqvTwinWidthLe_blowupGraph` establishes `foTransduction_preserves_stable_of_bounded_twinWidth`.

## Main results

* `PaperLib.SimpleGraph.chainNumber_blowupGraph_le`: an `m`-copy blowup increases the chain number
  of a finite simple graph by at most a factor of `3`.
* `PaperLib.SimpleGraph.foTransduction_preserves_stable_of_bounded_twinWidth`: if `𝒞` is a graph
  family of bounded chain number and bounded twin-width and `𝒟` is a first-order transduction of
  `𝒞`, then `𝒟` also has bounded chain number.

## References

* É. Bonnet, E. J. Kim, S. Thomassé, and R. Watrigant, "Twin-Width I: Tractable FO Model Checking",
  *J. ACM* **69**:1 (2022), Article 3, Theorem 8.1, `doi:10.1145/3486655`.
* J. Nešetřil, P. Ossona de Mendez, M. Pilipczuk, R. Rabinovich, and S. Siebertz, "Rankwidth Meets
  Stability", in *Proc. 32nd Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2021)*, SIAM,
  2021, pp. 2014–2033, `doi:10.1137/1.9781611976465.120`.
* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width", in *Proc.
  37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29, 2022,
  pp. 1–12.
-/

public section

namespace PaperLib.SimpleGraph

open FirstOrder Language Cslib.Logic.FO

/-! ### 4. Quantifier-Rank Induction for Tuple Stability -/

section TupleStability

/-- A strict half-graph (chain) of length `N` for a tuple formula `φ(x̄, ȳ)` on `(G, eqv, col)`:
`φ(a i, b j)` holds for all `i < j` and fails for all `j < i`. -/
private def HasStrictTupleChain {V : Type*} {t k ℓ : ℕ} (G : SimpleGraph V) (eqv : V → V → Prop)
    (col : Fin t → Set V) (φ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ)) (N : ℕ) : Prop :=
  ∃ (a : Fin N → Fin k → V) (b : Fin N → Fin ℓ → V),
    (∀ i j : Fin N, i < j →
      @Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ φ (Sum.elim (a i) (b j))) ∧
    (∀ i j : Fin N, j < i →
      ¬@Formula.Realize _ V (coloredEqvGraphStructure G eqv col) _ φ (Sum.elim (a i) (b j)))

/-- Extracting a `SimpleGraph.HasChainOfLength G (c + 1)` from a strict edge-chain of length
`6 * c + 8` on `G`. -/
private lemma hasChainOfLength_of_strict_adj {V : Type*} (G : SimpleGraph V) (c : ℕ)
    (a b : Fin (6 * c + 8) → V)
    (hlt : ∀ i j : Fin (6 * c + 8), i < j → G.Adj (a i) (b j))
    (hgt : ∀ i j : Fin (6 * c + 8), j < i → ¬G.Adj (a i) (b j)) :
    HasChainOfLength G (c + 1) := by
  classical
  -- Step 1: pair `(a (2i), b (2i + 1))` to get a weak `≤`-chain of length `3 * c + 4`.
  let M := 3 * c + 4
  let a₁ : Fin M → V := fun i ↦ a ⟨2 * i.1, by omega⟩
  let b₁ : Fin M → V := fun j ↦ b ⟨2 * j.1 + 1, by omega⟩
  have hadj₁ : ∀ i j : Fin M, G.Adj (a₁ i) (b₁ j) ↔ i ≤ j := by
    intro i j
    constructor
    · intro h
      by_contra hnot
      exact hgt ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩ (by simp [Fin.lt_def]; omega) h
    · intro hle
      exact hlt ⟨2 * i.1, by omega⟩ ⟨2 * j.1 + 1, by omega⟩
        (by simp [Fin.lt_def]; have := Fin.le_def.mp hle; omega)
  have ha₁_inj : Function.Injective a₁ := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have h1 := (hadj₁ i₁ i₁).mpr le_rfl
      rw [heq] at h1
      have h2 := (hadj₁ i₂ i₁).mp h1
      have := Fin.le_def.mp h2; omega
    · have h1 := (hadj₁ i₂ i₂).mpr le_rfl
      rw [← heq] at h1
      have h2 := (hadj₁ i₁ i₂).mp h1
      have := Fin.le_def.mp h2; omega
  have hb₁_inj : Function.Injective b₁ := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have h1 := (hadj₁ j₂ j₂).mpr le_rfl
      rw [← heq] at h1
      have h2 := (hadj₁ j₂ j₁).mp h1
      have := Fin.le_def.mp h2; omega
    · have h1 := (hadj₁ j₁ j₁).mpr le_rfl
      rw [heq] at h1
      have h2 := (hadj₁ j₁ j₂).mp h1
      have := Fin.le_def.mp h2; omega
  -- Step 2: eliminate range overlap `a₁ i = b₁ j` via `exists_indep_of_partialFun`.
  let fConf (i : Fin M) : Option (Fin M) :=
    if h : ∃ j : Fin M, a₁ i = b₁ j then some (Classical.choose h) else none
  obtain ⟨I, hI_card, hI_ind⟩ := PaperLib.Combinatorics.exists_indep_of_partialFun fConf
  have hI_ge : c + 1 ≤ I.card := by dsimp [M] at hI_card; omega
  obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hI_ge
  let e : Fin (c + 1) ↪o Fin M := I'.orderEmbOfFin hI'_card
  refine ⟨⟨fun i ↦ a₁ (e i), fun _ _ h ↦ e.injective (ha₁_inj h)⟩,
    ⟨fun j ↦ b₁ (e j), fun _ _ h ↦ e.injective (hb₁_inj h)⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x ⟨i, rfl⟩ ⟨j, hj⟩
    have hmem_i : e i ∈ I := hI'_sub (I'.orderEmbOfFin_mem hI'_card i)
    have hmem_j : e j ∈ I := hI'_sub (I'.orderEmbOfFin_mem hI'_card j)
    by_cases hij : i = j
    · subst hij
      change b₁ (e i) = a₁ (e i) at hj
      exact G.loopless.irrefl _ (hj ▸ (hadj₁ (e i) (e i)).mpr le_rfl)
    · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
      have hex : ∃ j' : Fin M, a₁ (e i) = b₁ j' := ⟨e j, hj.symm⟩
      have hch : Classical.choose hex = e j :=
        hb₁_inj ((Classical.choose_spec hex).symm.trans hj.symm)
      have hfeq : fConf (e i) = some (e j) := by simp [fConf, hex, hch]
      exact hI_ind (e i) hmem_i (e j) hmem_j hne hfeq
  · intro i j
    exact (hadj₁ (e i) (e j)).trans e.le_iff_le

/-- **Quantifier-rank induction for monadic tuple stability**: for every `q, d, c, t, k, ℓ : ℕ` and
formula `φ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ)` of quantifier rank at most `q`, there
exists `N : ℕ` such that no finite `t`-colored graph `(G, eqv, col)` with `Equivalence eqv`,
`HasEqvTwinWidthLe G eqv d`, and `chainNumber G ≤ c` admits a strict half-graph of length `N` for
`φ`. -/
private theorem exists_tupleChainBound_of_hasTwinWidthLe_chainNumber.{u} (d c : ℕ) :
    ∀ (q : ℕ) (t k ℓ : ℕ) (φ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ)),
      quantifierRank φ ≤ q →
      ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
        (col : Fin t → Set V), Equivalence eqv → HasEqvTwinWidthLe G eqv d →
        chainNumber G ≤ c → ¬HasStrictTupleChain G eqv col φ N := by
  intro q
  induction q with
  | zero =>
    intro t k ℓ φ hq
    -- Structural induction on quantifier-free formulas (`quantifierRank φ ≤ 0`).
    have hqf : ∀ (m : ℕ) (φ : (graphWithColors t).BoundedFormula (Fin k ⊕ Fin ℓ) m) (hm : m = 0),
        quantifierRank φ = 0 →
        ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
          (col : Fin t → Set V), Equivalence eqv → HasEqvTwinWidthLe G eqv d →
          chainNumber G ≤ c → ¬HasStrictTupleChain G eqv col (hm ▸ φ) N := by
      intro m φ
      induction φ with
      | falsum =>
        intro hm _; subst hm
        exact ⟨2, fun _ _ _ _ _ _ ⟨_, _, hlt, _⟩ ↦ hlt 0 1 (by decide)⟩
      | equal t₁ t₂ =>
        intro hm _; subst hm
        -- Both terms are variables since `graphWithColors t` has empty function symbols.
        cases t₁ with
        | func f _ => exact Empty.elim f
        | var x₁ =>
          cases t₂ with
          | func f _ => exact Empty.elim f
          | var x₂ =>
            rcases x₁ with (r₁ | s₁) | i₁ <;> rcases x₂ with (r₂ | s₂) | i₂
            · -- `a i r₁ = a i r₂`: independent of `j`.
              refine ⟨3, fun _ _ _ _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              exact hgt 1 0 (by decide) (hlt 1 2 (by decide))
            · -- `a i r₁ = b j s₂`: `0 < 1, 0 < 3, 2 < 3` forces `a 2 r₁ = b 1 s₂` (contradiction).
              refine ⟨4, fun _ _ _ _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              have h01 : a 0 r₁ = b 1 s₂ := hlt 0 1 (by decide)
              have h03 : a 0 r₁ = b 3 s₂ := hlt 0 3 (by decide)
              have h23 : a 2 r₁ = b 3 s₂ := hlt 2 3 (by decide)
              exact hgt 2 1 (by decide) (h23.trans (h03.symm.trans h01))
            · exact i₂.elim0
            · -- `b j s₁ = a i r₂`: symmetric `4`-element contradiction.
              refine ⟨4, fun _ _ _ _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              have h01 : b 1 s₁ = a 0 r₂ := hlt 0 1 (by decide)
              have h03 : b 3 s₁ = a 0 r₂ := hlt 0 3 (by decide)
              have h23 : b 3 s₁ = a 2 r₂ := hlt 2 3 (by decide)
              exact hgt 2 1 (by decide) (h01.trans (h03.symm.trans h23))
            · -- `b j s₁ = b j s₂`: independent of `i`.
              refine ⟨3, fun _ _ _ _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              exact hgt 2 1 (by decide) (hlt 0 1 (by decide))
            · exact i₂.elim0
            · exact i₁.elim0
            · exact i₁.elim0
            · exact i₁.elim0
      | rel R ts =>
        intro hm _; subst hm
        cases R with
        | color idx =>
          cases ht : ts 0 with
          | func f _ => exact Empty.elim f
          | var x =>
            rcases x with (r | s) | i₀
            · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              have h1 := hlt 1 2 (by decide)
              have h2 := hgt 1 0 (by decide)
              let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
              change Term.realize (Sum.elim (Sum.elim (a 1) (b 2)) default) (ts 0) ∈ col idx at h1
              change ¬(Term.realize (Sum.elim (Sum.elim (a 1) (b 0)) default) (ts 0) ∈
                col idx) at h2
              simp only [ht, Term.realize_var, Sum.elim_inl] at h1 h2
              exact h2 h1
            · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
              have h1 := hlt 0 1 (by decide)
              have h2 := hgt 2 1 (by decide)
              let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
              change Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 0) ∈ col idx at h1
              change ¬(Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 0) ∈
                col idx) at h2
              simp only [ht, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h1 h2
              exact h2 h1
            · exact i₀.elim0
        | adj =>
          cases ht0 : ts 0 with
          | func f _ => exact Empty.elim f
          | var x₀ =>
            cases ht1 : ts 1 with
            | func f _ => exact Empty.elim f
            | var x₁ =>
              rcases x₀ with (r₀ | s₀) | i₀ <;> rcases x₁ with (r₁ | s₁) | i₁
              · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h1 := hlt 1 2 (by decide)
                have h2 := hgt 1 0 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change G.Adj (Term.realize (Sum.elim (Sum.elim (a 1) (b 2)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 1) (b 2)) default) (ts 1)) at h1
                change ¬G.Adj (Term.realize (Sum.elim (Sum.elim (a 1) (b 0)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 1) (b 0)) default) (ts 1)) at h2
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl] at h1 h2
                exact h2 h1
              · refine ⟨6 * c + 8, fun G eqv col _ _ hch ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have hc1 : HasChainOfLength G (c + 1) :=
                  hasChainOfLength_of_strict_adj G c (fun i ↦ a i r₀) (fun j ↦ b j s₁)
                    (fun i j hij ↦ by
                      have h := hlt i j hij
                      simp only [Formula.Realize] at h
                      change G.Adj _ _ at h
                      simpa [ht0, ht1] using h)
                    (fun i j hji ↦ by
                      have h := hgt i j hji
                      simp only [Formula.Realize] at h
                      change ¬G.Adj _ _ at h
                      simpa [ht0, ht1] using h)
                have := le_chainNumber_iff.mpr hc1
                omega
              · exact i₁.elim0
              · refine ⟨6 * c + 8, fun G eqv col _ _ hch ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have hc1 : HasChainOfLength G (c + 1) :=
                  hasChainOfLength_of_strict_adj G c (fun i ↦ a i r₁) (fun j ↦ b j s₀)
                    (fun i j hij ↦ by
                      have h := hlt i j hij
                      simp only [Formula.Realize] at h
                      change G.Adj _ _ at h
                      exact (by simpa [ht0, ht1] using h : G.Adj (b j s₀) (a i r₁)).symm)
                    (fun i j hji ↦ by
                      have h := hgt i j hji
                      simp only [Formula.Realize] at h
                      change ¬G.Adj _ _ at h
                      exact fun hadj ↦ (by simpa [ht0, ht1] using h : ¬G.Adj (b j s₀) (a i r₁))
                        hadj.symm)
                have := le_chainNumber_iff.mpr hc1
                omega
              · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h1 := hlt 0 1 (by decide)
                have h2 := hgt 2 1 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change G.Adj (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 1)) at h1
                change ¬G.Adj (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 1)) at h2
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h1 h2
                exact h2 h1
              · exact i₁.elim0
              · exact i₀.elim0
              · exact i₀.elim0
              · exact i₀.elim0
        | sameOrigin =>
          cases ht0 : ts 0 with
          | func f _ => exact Empty.elim f
          | var x₀ =>
            cases ht1 : ts 1 with
            | func f _ => exact Empty.elim f
            | var x₁ =>
              rcases x₀ with (r₀ | s₀) | i₀ <;> rcases x₁ with (r₁ | s₁) | i₁
              · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h1 := hlt 1 2 (by decide)
                have h2 := hgt 1 0 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change eqv (Term.realize (Sum.elim (Sum.elim (a 1) (b 2)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 1) (b 2)) default) (ts 1)) at h1
                change ¬eqv (Term.realize (Sum.elim (Sum.elim (a 1) (b 0)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 1) (b 0)) default) (ts 1)) at h2
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl] at h1 h2
                exact h2 h1
              · refine ⟨4, fun G eqv col heqv _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h01 := hlt 0 1 (by decide)
                have h03 := hlt 0 3 (by decide)
                have h23 := hlt 2 3 (by decide)
                have h21 := hgt 2 1 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change eqv (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 1)) at h01
                change eqv (Term.realize (Sum.elim (Sum.elim (a 0) (b 3)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 3)) default) (ts 1)) at h03
                change eqv (Term.realize (Sum.elim (Sum.elim (a 2) (b 3)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 3)) default) (ts 1)) at h23
                change ¬eqv (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 1)) at h21
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
                  at h01 h03 h23 h21
                exact h21 (heqv.trans h23 (heqv.trans (heqv.symm h03) h01))
              · exact i₁.elim0
              · refine ⟨4, fun G eqv col heqv _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h01 := hlt 0 1 (by decide)
                have h03 := hlt 0 3 (by decide)
                have h23 := hlt 2 3 (by decide)
                have h21 := hgt 2 1 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change eqv (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 1)) at h01
                change eqv (Term.realize (Sum.elim (Sum.elim (a 0) (b 3)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 3)) default) (ts 1)) at h03
                change eqv (Term.realize (Sum.elim (Sum.elim (a 2) (b 3)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 3)) default) (ts 1)) at h23
                change ¬eqv (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 1)) at h21
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
                  at h01 h03 h23 h21
                exact h21 (heqv.trans h01 (heqv.trans (heqv.symm h03) h23))
              · refine ⟨3, fun G eqv col _ _ _ ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
                have h1 := hlt 0 1 (by decide)
                have h2 := hgt 2 1 (by decide)
                let _ : (graphWithColors t).Structure _ := coloredEqvGraphStructure G eqv col
                change eqv (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 0) (b 1)) default) (ts 1)) at h1
                change ¬eqv (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 0))
                  (Term.realize (Sum.elim (Sum.elim (a 2) (b 1)) default) (ts 1)) at h2
                simp only [ht0, ht1, Term.realize_var, Sum.elim_inl, Sum.elim_inr] at h1 h2
                exact h2 h1
              · exact i₁.elim0
              · exact i₀.elim0
              · exact i₀.elim0
              · exact i₀.elim0
      | imp f₁ f₂ ih₁ ih₂ =>
        intro hm hq_imp; subst hm
        rw [quantifierRank_imp] at hq_imp
        have hq1 : quantifierRank f₁ = 0 := by omega
        have hq2 : quantifierRank f₂ = 0 := by omega
        obtain ⟨N₁, hN₁⟩ := ih₁ rfl hq1
        obtain ⟨N₂, hN₂⟩ := ih₂ rfl hq2
        obtain ⟨N, hN⟩ := PaperLib.Combinatorics.exists_strictMono_ramsey2 2 (max N₁ N₂)
        refine ⟨N, fun {V} _ G eqv col heqv hG hch ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
        classical
        let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
        let c2 (i j : Fin N) (_ : i < j) : Fin 2 :=
          if Formula.Realize f₁ (Sum.elim (a i) (b j)) then 1 else 0
        obtain ⟨e, col2, he⟩ := hN c2
        fin_cases col2
        · -- `f₁` is FALSE for `i < j` and TRUE for `i > j`: reverse gives strict chain for `f₁`!
          have h1 : HasStrictTupleChain G eqv col f₁ N₁ := by
            let emb : Fin N₁ ↪o Fin (max N₁ N₂) :=
              OrderEmbedding.ofStrictMono (Fin.castLE (le_max_left N₁ N₂))
                (fun _ _ h ↦ h)
            refine ⟨fun i ↦ a (e (emb i.rev)), fun j ↦ b (e (emb j.rev)), ?_, ?_⟩
            · intro i j hij
              have hgt' : e (emb j.rev) < e (emb i.rev) :=
                e.strictMono (emb.strictMono (Fin.rev_lt_rev.mpr hij))
              have himp := hgt _ _ hgt'
              rw [Formula.Realize, BoundedFormula.realize_imp, not_imp] at himp
              exact himp.1
            · intro i j hji
              have hlt' : e (emb i.rev) < e (emb j.rev) :=
                e.strictMono (emb.strictMono (Fin.rev_lt_rev.mpr hji))
              have hc := he (emb i.rev) (emb j.rev) (emb.strictMono (Fin.rev_lt_rev.mpr hji))
              simp only [c2] at hc
              split_ifs at hc with h
              · exact absurd hc (by decide)
              · exact h
          exact hN₁ G eqv col heqv hG hch h1
        · -- `f₁` is TRUE for `i < j`, hence `f₂` is TRUE for `i < j` and FALSE for `i > j`!
          have h2 : HasStrictTupleChain G eqv col f₂ N₂ := by
            let emb : Fin N₂ ↪o Fin (max N₁ N₂) :=
              OrderEmbedding.ofStrictMono (Fin.castLE (le_max_right N₁ N₂))
                (fun _ _ h ↦ h)
            refine ⟨fun i ↦ a (e (emb i)), fun j ↦ b (e (emb j)), ?_, ?_⟩
            · intro i j hij
              have hlt' : e (emb i) < e (emb j) := e.strictMono (emb.strictMono hij)
              have hc := he (emb i) (emb j) (emb.strictMono hij)
              simp only [c2] at hc
              have hf1 : Formula.Realize f₁ (Sum.elim (a (e (emb i))) (b (e (emb j)))) := by
                split_ifs at hc with h
                · exact h
                · exact absurd hc (by decide)
              have himp := hlt _ _ hlt'
              rw [Formula.Realize, BoundedFormula.realize_imp] at himp
              exact himp hf1
            · intro i j hji
              have hgt' : e (emb j) < e (emb i) := e.strictMono (emb.strictMono hji)
              have himp := hgt _ _ hgt'
              rw [Formula.Realize, BoundedFormula.realize_imp, not_imp] at himp
              exact himp.2
          exact hN₂ G eqv col heqv hG hch h2
      | all f _ =>
        intro hm hq_all; subst hm
        rw [quantifierRank_all] at hq_all
        omega
    exact hqf 0 φ rfl (Nat.eq_zero_of_le_zero hq)
  | succ q ih_q =>
    intro t k ℓ φ hq
    -- Inner structural induction on `φ` (at rank `≤ q + 1`): atomic & `imp` match `q = 0`, while
    -- `all f` uses `4`-tuple Ramsey + `ih_q` + `exists_bipGridBound_of_hasEqvTwinWidthLe`!
    suffices hstep :
        ∀ (m : ℕ) (φ : (graphWithColors t).BoundedFormula (Fin k ⊕ Fin ℓ) m) (hm : m = 0),
          quantifierRank φ ≤ q + 1 →
          ∃ N : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (eqv : V → V → Prop)
            (col : Fin t → Set V), Equivalence eqv → HasEqvTwinWidthLe G eqv d →
            chainNumber G ≤ c → ¬HasStrictTupleChain G eqv col (hm ▸ φ) N by
      exact hstep 0 φ rfl hq
    intro m φ
    induction φ with
    | falsum =>
      intro hm _; subst hm
      exact ⟨2, fun _ _ _ _ _ _ ⟨_, _, hlt, _⟩ ↦ hlt 0 1 (by decide)⟩
    | equal t₁ t₂ =>
      intro hm _; subst hm
      exact ih_q t k ℓ (.equal t₁ t₂) (by simp)
    | rel R ts =>
      intro hm _; subst hm
      exact ih_q t k ℓ (.rel R ts) (by simp)
    | imp f₁ f₂ ih₁ ih₂ =>
      intro hm hq; subst hm
      rw [quantifierRank_imp, max_le_iff] at hq
      obtain ⟨N₁, hN₁⟩ := ih₁ rfl hq.1
      obtain ⟨N₂, hN₂⟩ := ih₂ rfl hq.2
      obtain ⟨N, hN⟩ := PaperLib.Combinatorics.exists_strictMono_ramsey2 2 (max N₁ N₂)
      refine ⟨N, fun {V} _ G eqv col heqv hG hch ⟨a, b, hlt, hgt⟩ ↦ ?_⟩
      classical
      let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
      let c2 (i j : Fin N) (_ : i < j) : Fin 2 :=
        if Formula.Realize f₁ (Sum.elim (a i) (b j)) then 1 else 0
      obtain ⟨e, col2, he⟩ := hN c2
      fin_cases col2
      · have h1 : HasStrictTupleChain G eqv col f₁ N₁ := by
          let emb : Fin N₁ ↪o Fin (max N₁ N₂) :=
            OrderEmbedding.ofStrictMono (Fin.castLE (le_max_left N₁ N₂)) (fun _ _ h ↦ h)
          refine ⟨fun i ↦ a (e (emb i.rev)), fun j ↦ b (e (emb j.rev)), ?_, ?_⟩
          · intro i j hij
            have himp := hgt _ _ (e.strictMono (emb.strictMono (Fin.rev_lt_rev.mpr hij)))
            rw [Formula.Realize, BoundedFormula.realize_imp, not_imp] at himp
            exact himp.1
          · intro i j hji
            have hc := he (emb i.rev) (emb j.rev) (emb.strictMono (Fin.rev_lt_rev.mpr hji))
            simp only [c2] at hc
            split_ifs at hc with h
            · exact absurd hc (by decide)
            · exact h
        exact hN₁ G eqv col heqv hG hch h1
      · have h2 : HasStrictTupleChain G eqv col f₂ N₂ := by
          let emb : Fin N₂ ↪o Fin (max N₁ N₂) :=
            OrderEmbedding.ofStrictMono (Fin.castLE (le_max_right N₁ N₂)) (fun _ _ h ↦ h)
          refine ⟨fun i ↦ a (e (emb i)), fun j ↦ b (e (emb j)), ?_, ?_⟩
          · intro i j hij
            have hc := he (emb i) (emb j) (emb.strictMono hij)
            simp only [c2] at hc
            have hf1 : Formula.Realize f₁ (Sum.elim (a (e (emb i))) (b (e (emb j)))) := by
              split_ifs at hc with h
              · exact h
              · exact absurd hc (by decide)
            have himp := hlt _ _ (e.strictMono (emb.strictMono hij))
            rw [Formula.Realize, BoundedFormula.realize_imp] at himp
            exact himp hf1
          · intro i j hji
            have himp := hgt _ _ (e.strictMono (emb.strictMono hji))
            rw [Formula.Realize, BoundedFormula.realize_imp, not_imp] at himp
            exact himp.2
        exact hN₂ G eqv col heqv hG hch h2
    | all f _ =>
      intro hm hq; subst hm
      rw [quantifierRank_all] at hq
      have hqf : quantifierRank f ≤ q := Nat.le_of_succ_le_succ hq
      -- Convert `f.not.toFormula : Formula ((Fin k ⊕ Fin ℓ) ⊕ Fin 1)` to
      -- `ψ : Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1)` of quantifier rank `≤ q`.
      let ψ : (graphWithColors t).Formula (Fin k ⊕ Fin ℓ ⊕ Fin 1) :=
        f.not.toFormula.relabel (Equiv.sumAssoc (Fin k) (Fin ℓ) (Fin 1))
      -- Also build the two regroupings `ψL : Formula (Fin (k + 1) ⊕ Fin ℓ)` and
      -- `ψR : Formula (Fin k ⊕ Fin (ℓ + 1))` of quantifier rank `≤ q`.
      let eL : Fin k ⊕ Fin ℓ ⊕ Fin 1 ≃ Fin (k + 1) ⊕ Fin ℓ :=
        { toFun := fun
            | Sum.inl r => Sum.inl r.castSucc
            | Sum.inr (Sum.inl s) => Sum.inr s
            | Sum.inr (Sum.inr _) => Sum.inl (Fin.last k)
          invFun := fun
            | Sum.inl r => Fin.lastCases (Sum.inr (Sum.inr 0)) Sum.inl r
            | Sum.inr s => Sum.inr (Sum.inl s)
          left_inv := by
            rintro (r | (s | w))
            · simp
            · rfl
            · fin_cases w; simp
          right_inv := by
            rintro (r | s)
            · refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> simp
            · rfl }
      let eR : Fin k ⊕ Fin ℓ ⊕ Fin 1 ≃ Fin k ⊕ Fin (ℓ + 1) :=
        { toFun := fun
            | Sum.inl r => Sum.inl r
            | Sum.inr (Sum.inl s) => Sum.inr s.castSucc
            | Sum.inr (Sum.inr _) => Sum.inr (Fin.last ℓ)
          invFun := fun
            | Sum.inl r => Sum.inl r
            | Sum.inr s => Fin.lastCases (Sum.inr (Sum.inr 0)) (fun s' ↦ Sum.inr (Sum.inl s')) s
          left_inv := by
            rintro (r | (s | w))
            · rfl
            · simp
            · fin_cases w; simp
          right_inv := by
            rintro (r | s)
            · rfl
            · refine Fin.lastCases ?_ (fun s' ↦ ?_) s <;> simp }
      let ψL : (graphWithColors t).Formula (Fin (k + 1) ⊕ Fin ℓ) := ψ.relabel eL
      let ψR : (graphWithColors t).Formula (Fin k ⊕ Fin (ℓ + 1)) := ψ.relabel eR
      have hqψ : quantifierRank ψ ≤ q := by
        simpa [ψ, quantifierRank_formula_relabel, quantifierRank_toFormula, quantifierRank_not]
          using hqf
      have hqψL : quantifierRank ψL ≤ q := by simpa [ψL] using hqψ
      have hqψR : quantifierRank ψR ≤ q := by simpa [ψR] using hqψ
      obtain ⟨NL, hNL⟩ := ih_q t (k + 1) ℓ ψL hqψL
      obtain ⟨NR, hNR⟩ := ih_q t k (ℓ + 1) ψR hqψR
      obtain ⟨Kgrid, hKgrid⟩ :=
        exists_bipGridBound_of_hasEqvTwinWidthLe.{u} d (k + ℓ) k ℓ rfl t ψ
      let M := max (max NL NR) (2 * Kgrid) + 4
      obtain ⟨N, hN⟩ :=
        PaperLib.Combinatorics.exists_strictMono_ramsey4 (Fintype.card (Fin 10 → Bool)) M
      refine ⟨N, fun {V} _ G eqv col heqv hG hch ⟨a₀, b₀, hlt₀, hgt₀⟩ ↦ ?_⟩
      classical
      let _ : (graphWithColors t).Structure V := coloredEqvGraphStructure G eqv col
      -- Reverse indices so `i < j → ∃ z, ψ(a i, b j, z)` and `j < i → ∀ z, ¬ψ(a i, b j, z)`.
      let a : Fin N → Fin k → V := fun i ↦ a₀ i.rev
      let b : Fin N → Fin ℓ → V := fun j ↦ b₀ j.rev
      have hex_z : ∀ i j : Fin N, i < j →
          ∃ w : V, Formula.Realize ψ (Sum.elim (a i) (Sum.elim (b j) (fun _ ↦ w))) := by
        intro i j hij
        have hnot := hgt₀ i.rev j.rev (Fin.rev_lt_rev.mpr hij)
        rw [Formula.Realize, BoundedFormula.realize_all, not_forall] at hnot
        obtain ⟨w, hw⟩ := hnot
        refine ⟨w, ?_⟩
        simp only [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula,
          BoundedFormula.realize_not]
        convert hw using 2
        · funext x; rcases x with r | s <;> rfl
        · funext u; fin_cases u; exact (@Fin.snoc_last 0 (fun _ ↦ V) w default).symm
      have hno_z : ∀ i j : Fin N, j < i → ∀ w : V,
          ¬Formula.Realize ψ (Sum.elim (a i) (Sum.elim (b j) (fun _ ↦ w))) := by
        intro i j hji w hψw
        have hall := hlt₀ i.rev j.rev (Fin.rev_lt_rev.mpr hji)
        rw [Formula.Realize, BoundedFormula.realize_all] at hall
        simp only [ψ, Formula.realize_relabel, BoundedFormula.realize_toFormula,
          BoundedFormula.realize_not] at hψw
        apply hψw
        convert hall w using 1
        · funext x; rcases x with r | s <;> rfl
        · funext u; fin_cases u; exact (@Fin.snoc_last 0 (fun _ ↦ V) w default).symm
      choose z hz_wit using hex_z
      -- Helper to evaluate `ψ` via `ψL` or `ψR`.
      have hψL_iff : ∀ (av : Fin k → V) (bv : Fin ℓ → V) (w : V),
          Formula.Realize ψL (Sum.elim (Fin.snoc av w) bv) ↔
            Formula.Realize ψ (Sum.elim av (Sum.elim bv (fun _ ↦ w))) := by
        intro av bv w
        simp only [ψL, Formula.realize_relabel]
        refine iff_of_eq (congrArg (fun fn ↦ Formula.Realize ψ fn) ?_)
        funext x; rcases x with r | (s | u)
        · simp [eL]
        · simp [eL]
        · fin_cases u; simp [eL]
      have hψR_iff : ∀ (av : Fin k → V) (bv : Fin ℓ → V) (w : V),
          Formula.Realize ψR (Sum.elim av (Fin.snoc bv w)) ↔
            Formula.Realize ψ (Sum.elim av (Sum.elim bv (fun _ ↦ w))) := by
        intro av bv w
        simp only [ψR, Formula.realize_relabel]
        refine iff_of_eq (congrArg (fun fn ↦ Formula.Realize ψ fn) ?_)
        funext x; rcases x with r | (s | u)
        · simp [eR]
        · simp [eR]
        · fin_cases u; simp [eR]
      -- Color every ordered `4`-tuple `(i₁ < i₂ < i₃ < i₄)` by the 10-bit order-type vector.
      let ev (u v i j : Fin N) (hij : i < j) : Bool :=
        decide (Formula.Realize ψ (Sum.elim (a u) (Sum.elim (b v) (fun _ ↦ z i j hij))))
      let eBits : (Fin 10 → Bool) ≃ Fin (Fintype.card (Fin 10 → Bool)) := Fintype.equivFin _
      let c4 (i₁ i₂ i₃ i₄ : Fin N) (h₁ : i₁ < i₂) (h₂ : i₂ < i₃) (h₃ : i₃ < i₄) :
          Fin (Fintype.card (Fin 10 → Bool)) :=
        eBits ![
          ev i₂ i₃ i₁ i₄ (lt_trans h₁ (lt_trans h₂ h₃)),   -- 0: ε (i < u < v < j)
          ev i₁ i₂ i₃ i₄ h₃,                                -- 1: ζ (u < v < i < j)
          ev i₃ i₄ i₁ i₂ h₁,                                -- 2: γ (i < j < u < v)
          ev i₁ i₃ i₂ i₄ (lt_trans h₂ h₃),                  -- 3: δ (u < i < v < j)
          ev i₂ i₄ i₁ i₃ (lt_trans h₁ h₂),                  -- 4: α (i < u < j < v)
          ev i₁ i₄ i₂ i₃ h₂,                                -- 5: β (u < i < j < v)
          ev i₁ i₂ i₁ i₃ (lt_trans h₁ h₂),                  -- 6: b7 (u = i < v < j)
          ev i₁ i₃ i₁ i₂ h₁,                                -- 7: b8 (u = i < j < v)
          ev i₁ i₃ i₂ i₃ h₂,                                -- 8: b9 (u < i < v = j)
          ev i₂ i₃ i₁ i₃ (lt_trans h₁ h₂)                   -- 9: b10 (i < u < v = j)
        ]
      obtain ⟨e, col4, he⟩ := hN c4
      let bits : Fin 10 → Bool := eBits.symm col4
      -- Shorthand on the homogeneous subsequence `Fin M`.
      let a' : Fin M → Fin k → V := fun i ↦ a (e i)
      let b' : Fin M → Fin ℓ → V := fun j ↦ b (e j)
      let z' (i j : Fin M) (hij : i < j) : V := z (e i) (e j) (e.strictMono hij)
      have hbits : ∀ (i₁ i₂ i₃ i₄ : Fin M) (h₁ : i₁ < i₂) (h₂ : i₂ < i₃) (h₃ : i₃ < i₄),
          ![ev (e i₂) (e i₃) (e i₁) (e i₄) (e.strictMono (lt_trans h₁ (lt_trans h₂ h₃))),
            ev (e i₁) (e i₂) (e i₃) (e i₄) (e.strictMono h₃),
            ev (e i₃) (e i₄) (e i₁) (e i₂) (e.strictMono h₁),
            ev (e i₁) (e i₃) (e i₂) (e i₄) (e.strictMono (lt_trans h₂ h₃)),
            ev (e i₂) (e i₄) (e i₁) (e i₃) (e.strictMono (lt_trans h₁ h₂)),
            ev (e i₁) (e i₄) (e i₂) (e i₃) (e.strictMono h₂),
            ev (e i₁) (e i₂) (e i₁) (e i₃) (e.strictMono (lt_trans h₁ h₂)),
            ev (e i₁) (e i₃) (e i₁) (e i₂) (e.strictMono h₁),
            ev (e i₁) (e i₃) (e i₂) (e i₃) (e.strictMono h₂),
            ev (e i₂) (e i₃) (e i₁) (e i₃) (e.strictMono (lt_trans h₁ h₂))] = bits := by
        intro i₁ i₂ i₃ i₄ h₁ h₂ h₃
        have h := he i₁ i₂ i₃ i₄ h₁ h₂ h₃
        exact eBits.injective (h.trans (eBits.apply_symm_apply col4).symm)
      have hreal (u v i j : Fin M) (hij : i < j) (idxB : Fin 10) :
          (ev (e u) (e v) (e i) (e j) (e.strictMono hij) = bits idxB) →
          (Formula.Realize ψ (Sum.elim (a' u) (Sum.elim (b' v) (fun _ ↦ z' i j hij))) ↔
            bits idxB = true) := by
        intro h; rw [← h]; simp [ev, a', b', z']
      -- Extract individual bit characterizations.
      have hε : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₂) (Sum.elim (b' i₃)
            (fun _ ↦ z' i₁ i₄ (lt_trans h₁ (lt_trans h₂ h₃))))) ↔ bits 0 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₂ i₃ i₁ i₄ (lt_trans h₁ (lt_trans h₂ h₃)) 0
            (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 0)
      have hζ : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₂)
            (fun _ ↦ z' i₃ i₄ h₃))) ↔ bits 1 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₁ i₂ i₃ i₄ h₃ 1 (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 1)
      have hγ : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₃) (Sum.elim (b' i₄)
            (fun _ ↦ z' i₁ i₂ h₁))) ↔ bits 2 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₃ i₄ i₁ i₂ h₁ 2 (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 2)
      have hδ : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₃)
            (fun _ ↦ z' i₂ i₄ (lt_trans h₂ h₃)))) ↔ bits 3 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₁ i₃ i₂ i₄ (lt_trans h₂ h₃) 3 (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 3)
      have hα : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₂) (Sum.elim (b' i₄)
            (fun _ ↦ z' i₁ i₃ (lt_trans h₁ h₂)))) ↔ bits 4 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₂ i₄ i₁ i₃ (lt_trans h₁ h₂) 4 (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 4)
      have hβ : ∀ i₁ i₂ i₃ i₄ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → (h₃ : i₃ < i₄) →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₄)
            (fun _ ↦ z' i₂ i₃ h₂))) ↔ bits 5 = true) :=
        fun i₁ i₂ i₃ i₄ h₁ h₂ h₃ ↦
          hreal i₁ i₄ i₂ i₃ h₂ 5 (congrFun (hbits i₁ i₂ i₃ i₄ h₁ h₂ h₃) 5)
      -- For 3-tuple bits (6..9), require `i₃.1 < M - 1` so `Fin.last (M - 1)` gives a fourth index!
      have hb7 : ∀ i₁ i₂ i₃ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → i₃.1 + 1 < M →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₂)
            (fun _ ↦ z' i₁ i₃ (lt_trans h₁ h₂)))) ↔ bits 6 = true) :=
        fun i₁ i₂ i₃ h₁ h₂ hlt ↦
          hreal i₁ i₂ i₁ i₃ (lt_trans h₁ h₂) 6
            (congrFun (hbits i₁ i₂ i₃ ⟨M - 1, by dsimp [M]; omega⟩ h₁ h₂
              (Fin.lt_def.mpr (by dsimp; omega))) 6)
      have hb8 : ∀ i₁ i₂ i₃ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → i₃.1 + 1 < M →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₃)
            (fun _ ↦ z' i₁ i₂ h₁))) ↔ bits 7 = true) :=
        fun i₁ i₂ i₃ h₁ h₂ hlt ↦
          hreal i₁ i₃ i₁ i₂ h₁ 7
            (congrFun (hbits i₁ i₂ i₃ ⟨M - 1, by dsimp [M]; omega⟩ h₁ h₂
              (Fin.lt_def.mpr (by dsimp; omega))) 7)
      have hb9 : ∀ i₁ i₂ i₃ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → i₃.1 + 1 < M →
          (Formula.Realize ψ (Sum.elim (a' i₁) (Sum.elim (b' i₃)
            (fun _ ↦ z' i₂ i₃ h₂))) ↔ bits 8 = true) :=
        fun i₁ i₂ i₃ h₁ h₂ hlt ↦
          hreal i₁ i₃ i₂ i₃ h₂ 8
            (congrFun (hbits i₁ i₂ i₃ ⟨M - 1, by dsimp [M]; omega⟩ h₁ h₂
              (Fin.lt_def.mpr (by dsimp; omega))) 8)
      have hb10 : ∀ i₁ i₂ i₃ : Fin M, (h₁ : i₁ < i₂) → (h₂ : i₂ < i₃) → i₃.1 + 1 < M →
          (Formula.Realize ψ (Sum.elim (a' i₂) (Sum.elim (b' i₃)
            (fun _ ↦ z' i₁ i₃ (lt_trans h₁ h₂)))) ↔ bits 9 = true) :=
        fun i₁ i₂ i₃ h₁ h₂ hlt ↦
          hreal i₂ i₃ i₁ i₃ (lt_trans h₁ h₂) 9
            (congrFun (hbits i₁ i₂ i₃ ⟨M - 1, by dsimp [M]; omega⟩ h₁ h₂
              (Fin.lt_def.mpr (by dsimp; omega))) 9)
      -- Kill all 10 bits sequentially via `hNL` and `hNR`!
      have hM_NL : NL + 4 ≤ M := by dsimp [M]; omega
      have hM_NR : NR + 4 ≤ M := by dsimp [M]; omega
      have hb0_f : bits 0 = false := by
        cases hb : bits 0
        · rfl
        · exfalso; apply hNL G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          let j₀ : Fin M := ⟨M - 1, by omega⟩
          refine ⟨fun u ↦ Fin.snoc (a' ⟨u.1 + 1, by omega⟩)
              (z' i₀ j₀ (Fin.lt_def.mpr (by dsimp [i₀, j₀]; omega))),
            fun v ↦ b' ⟨v.1 + 1, by omega⟩, fun u v huv ↦ ?_, fun u v hvu ↦ ?_⟩
          · rw [hψL_iff]
            exact (hε i₀ ⟨u.1 + 1, by omega⟩ ⟨v.1 + 1, by omega⟩ j₀
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp huv; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega))).mpr hb
          · rw [hψL_iff]
            exact hno_z _ _
              (e.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvu; dsimp; omega))) _
      have hb1_f : bits 1 = false := by
        cases hb : bits 1
        · rfl
        · exfalso; apply hNL G eqv col heqv hG hch
          let i₀ : Fin M := ⟨M - 2, by omega⟩
          let j₀ : Fin M := ⟨M - 1, by omega⟩
          refine ⟨fun u ↦ Fin.snoc (a' ⟨u.1, by omega⟩)
              (z' i₀ j₀ (Fin.lt_def.mpr (by dsimp [i₀, j₀]; omega))),
            fun v ↦ b' ⟨v.1, by omega⟩, fun u v huv ↦ ?_, fun u v hvu ↦ ?_⟩
          · rw [hψL_iff]
            exact (hζ ⟨u.1, by omega⟩ ⟨v.1, by omega⟩ i₀ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp huv; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by dsimp [i₀, j₀]; omega))).mpr hb
          · rw [hψL_iff]
            exact hno_z _ _
              (e.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvu; dsimp; omega))) _
      have hb2_f : bits 2 = false := by
        cases hb : bits 2
        · rfl
        · exfalso; apply hNL G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          let j₀ : Fin M := ⟨1, by omega⟩
          refine ⟨fun u ↦ Fin.snoc (a' ⟨u.1 + 2, by omega⟩)
              (z' i₀ j₀ (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))),
            fun v ↦ b' ⟨v.1 + 2, by omega⟩, fun u v huv ↦ ?_, fun u v hvu ↦ ?_⟩
          · rw [hψL_iff]
            exact (hγ i₀ j₀ ⟨u.1 + 2, by omega⟩ ⟨v.1 + 2, by omega⟩
              (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))
              (Fin.lt_def.mpr (by change (1 : ℕ) < u.1 + 2; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp huv; dsimp; omega))).mpr hb
          · rw [hψL_iff]
            exact hno_z _ _
              (e.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvu; dsimp; omega))) _
      have hb3_f : bits 3 = false := by
        cases hb : bits 3
        · rfl
        · exfalso; apply hNL G eqv col heqv hG hch
          let u₀ : Fin M := ⟨0, by omega⟩
          let j₀ : Fin M := ⟨M - 1, by omega⟩
          refine ⟨fun i ↦ Fin.snoc (a' u₀) (z' ⟨i.1 + 1, by omega⟩ j₀
              (Fin.lt_def.mpr (by dsimp [j₀]; omega))),
            fun v ↦ b' ⟨v.1 + 1, by omega⟩, fun i v hiv ↦ ?_, fun i v hvi ↦ ?_⟩
          · rw [hψL_iff]
            exact (hδ u₀ ⟨i.1 + 1, by omega⟩ ⟨v.1 + 1, by omega⟩ j₀
              (Fin.lt_def.mpr (by dsimp [u₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiv; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega))).mpr hb
          · rw [hψL_iff]
            intro h
            have := (hζ u₀ ⟨v.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ j₀
              (Fin.lt_def.mpr (by dsimp [u₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvi; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega))).mp h
            rw [hb1_f] at this; exact absurd this (by decide)
      have hb4_f : bits 4 = false := by
        cases hb : bits 4
        · rfl
        · exfalso; apply hNR G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          let v₀ : Fin M := ⟨M - 1, by omega⟩
          refine ⟨fun u ↦ a' ⟨u.1 + 1, by omega⟩,
            fun j ↦ Fin.snoc (b' v₀)
              (z' i₀ ⟨j.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp [i₀]; omega))),
            fun u j huj ↦ ?_, fun u j hju ↦ ?_⟩
          · rw [hψR_iff]
            exact (hα i₀ ⟨u.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩ v₀
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp huj; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [v₀]; omega))).mpr hb
          · rw [hψR_iff]
            intro h
            have := (hγ i₀ ⟨j.1 + 1, by omega⟩ ⟨u.1 + 1, by omega⟩ v₀
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hju; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [v₀]; omega))).mp h
            rw [hb2_f] at this; exact absurd this (by decide)
      have hb5_f : bits 5 = false := by
        cases hb : bits 5
        · rfl
        · exfalso; apply hNL G eqv col heqv hG hch
          let u₀ : Fin M := ⟨0, by omega⟩
          let i₀ : Fin M := ⟨1, by omega⟩
          refine ⟨fun j ↦ Fin.snoc (a' u₀)
              (z' i₀ ⟨j.1 + 2, by omega⟩ (Fin.lt_def.mpr (by change (1 : ℕ) < j.1 + 2; omega))),
            fun v ↦ b' ⟨v.1 + 2, by omega⟩, fun j v hjv ↦ ?_, fun j v hvj ↦ ?_⟩
          · rw [hψL_iff]
            exact (hβ u₀ i₀ ⟨j.1 + 2, by omega⟩ ⟨v.1 + 2, by omega⟩
              (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))
              (Fin.lt_def.mpr (by change (1 : ℕ) < j.1 + 2; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hjv; dsimp; omega))).mpr hb
          · rw [hψL_iff]
            intro h
            have := (hδ u₀ i₀ ⟨v.1 + 2, by omega⟩ ⟨j.1 + 2, by omega⟩
              (Fin.lt_def.mpr (by change (0 : ℕ) < 1; omega))
              (Fin.lt_def.mpr (by change (1 : ℕ) < v.1 + 2; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvj; dsimp; omega))).mp h
            rw [hb3_f] at this; exact absurd this (by decide)
      have hb67_f : bits 6 = false ∧ bits 7 = false := by
        cases h6 : bits 6 <;> cases h7 : bits 7
        · exact ⟨rfl, rfl⟩
        · exfalso; apply hNL G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          refine ⟨fun j ↦ Fin.snoc (a' i₀)
              (z' i₀ ⟨j.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp [i₀]; omega))),
            fun v ↦ b' ⟨v.1 + 1, by omega⟩, fun j v hjv ↦ ?_, fun j v hvj ↦ ?_⟩
          · rw [hψL_iff]
            exact (hb8 i₀ ⟨j.1 + 1, by omega⟩ ⟨v.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hjv; dsimp; omega))
              (by dsimp; omega)).mpr h7
          · rw [hψL_iff]
            intro h
            have := (hb7 i₀ ⟨v.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvj; dsimp; omega))
              (by dsimp; omega)).mp h
            rw [h6] at this; exact absurd this (by decide)
        · exfalso; apply hNL G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          refine ⟨fun j ↦ Fin.snoc (a' i₀)
              (z' i₀ ⟨j.rev.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp [i₀]; omega))),
            fun v ↦ b' ⟨v.rev.1 + 1, by omega⟩, fun j v hjv ↦ ?_, fun j v hvj ↦ ?_⟩
          · rw [hψL_iff]
            exact (hb7 i₀ ⟨v.rev.1 + 1, by omega⟩ ⟨j.rev.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hjv); dsimp; omega))
              (by dsimp; omega)).mpr h6
          · rw [hψL_iff]
            intro h
            have := (hb8 i₀ ⟨j.rev.1 + 1, by omega⟩ ⟨v.rev.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hvj); dsimp; omega))
              (by dsimp; omega)).mp h
            rw [h7] at this; exact absurd this (by decide)
        · exfalso; apply hNL G eqv col heqv hG hch
          let j₀ : Fin M := ⟨M - 2, by omega⟩
          refine ⟨fun i ↦ Fin.snoc (a' ⟨i.1, by omega⟩) (z' ⟨i.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by dsimp [j₀]; omega))),
            fun v ↦ b' ⟨v.1, by omega⟩, fun i v hiv ↦ ?_, fun i v hvi ↦ ?_⟩
          · rw [hψL_iff]
            exact (hb7 ⟨i.1, by omega⟩ ⟨v.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiv; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega)) (by dsimp [j₀]; omega)).mpr h6
          · rw [hψL_iff]
            exact hno_z _ _
              (e.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvi; dsimp; omega))) _
      have hb89_f : bits 8 = false ∧ bits 9 = false := by
        cases h8 : bits 8 <;> cases h9 : bits 9
        · exact ⟨rfl, rfl⟩
        · exfalso; apply hNR G eqv col heqv hG hch
          let j₀ : Fin M := ⟨M - 2, by omega⟩
          refine ⟨fun u ↦ a' ⟨u.rev.1, by omega⟩,
            fun i ↦ Fin.snoc (b' j₀)
              (z' ⟨i.rev.1, by omega⟩ j₀ (Fin.lt_def.mpr (by dsimp [j₀]; omega))),
            fun u i hui ↦ ?_, fun u i hiu ↦ ?_⟩
          · rw [hψR_iff]
            exact (hb10 ⟨i.rev.1, by omega⟩ ⟨u.rev.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hui); dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega)) (by dsimp [j₀]; omega)).mpr h9
          · rw [hψR_iff]
            intro h
            have := (hb9 ⟨u.rev.1, by omega⟩ ⟨i.rev.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp (Fin.rev_lt_rev.mpr hiu); dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega)) (by dsimp [j₀]; omega)).mp h
            rw [h8] at this; exact absurd this (by decide)
        · exfalso; apply hNR G eqv col heqv hG hch
          let j₀ : Fin M := ⟨M - 2, by omega⟩
          refine ⟨fun u ↦ a' ⟨u.1, by omega⟩,
            fun i ↦ Fin.snoc (b' j₀)
              (z' ⟨i.1, by omega⟩ j₀ (Fin.lt_def.mpr (by dsimp [j₀]; omega))),
            fun u i hui ↦ ?_, fun u i hiu ↦ ?_⟩
          · rw [hψR_iff]
            exact (hb9 ⟨u.1, by omega⟩ ⟨i.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hui; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega)) (by dsimp [j₀]; omega)).mpr h8
          · rw [hψR_iff]
            intro h
            have := (hb10 ⟨i.1, by omega⟩ ⟨u.1, by omega⟩ j₀
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiu; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp [j₀]; omega)) (by dsimp [j₀]; omega)).mp h
            rw [h9] at this; exact absurd this (by decide)
        · exfalso; apply hNR G eqv col heqv hG hch
          let i₀ : Fin M := ⟨0, by omega⟩
          refine ⟨fun u ↦ a' ⟨u.1 + 1, by omega⟩,
            fun j ↦ Fin.snoc (b' ⟨j.1 + 1, by omega⟩) (z' i₀ ⟨j.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))),
            fun u j huj ↦ ?_, fun u j hju ↦ ?_⟩
          · rw [hψR_iff]
            exact (hb10 i₀ ⟨u.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp [i₀]; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp huj; dsimp; omega))
              (by dsimp; omega)).mpr h9
          · rw [hψR_iff]
            exact hno_z _ _
              (e.strictMono (Fin.lt_def.mpr (by have := Fin.lt_def.mp hju; dsimp; omega))) _
      -- Extract a `Kgrid × Kgrid` bipartite grid witness for `ψ`, contradicting `hKgrid`!
      apply hKgrid G eqv col hG
      have hM_K : 2 * Kgrid + 2 ≤ M := by dsimp [M]; omega
      refine ⟨fun u ↦ a' ⟨u.1, by omega⟩, fun v ↦ b' ⟨Kgrid + v.1, by omega⟩,
        fun i j ↦ z' ⟨i.1, by omega⟩ ⟨Kgrid + j.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)),
        fun u v i j ↦ ?_⟩
      constructor
      · intro hreal_uv
        by_contra hne
        rcases lt_trichotomy u i with hui | rfl | hiu
        · rcases lt_trichotomy v j with hvj | rfl | hjv
          · have := (hδ ⟨u.1, by omega⟩ ⟨i.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩
              ⟨Kgrid + j.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hui; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvj; dsimp; omega))).mp hreal_uv
            rw [hb3_f] at this; exact absurd this (by decide)
          · have := (hb9 ⟨u.1, by omega⟩ ⟨i.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hui; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)).mp hreal_uv
            rw [hb89_f.1] at this; exact absurd this (by decide)
          · have := (hβ ⟨u.1, by omega⟩ ⟨i.1, by omega⟩ ⟨Kgrid + j.1, by omega⟩
              ⟨Kgrid + v.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hui; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hjv; dsimp; omega))).mp hreal_uv
            rw [hb5_f] at this; exact absurd this (by decide)
        · rcases lt_trichotomy v j with hvj | rfl | hjv
          · have := (hb7 ⟨u.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩ ⟨Kgrid + j.1, by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvj; dsimp; omega))
              (by dsimp; omega)).mp hreal_uv
            rw [hb67_f.1] at this; exact absurd this (by decide)
          · exact hne ⟨rfl, rfl⟩
          · have := (hb8 ⟨u.1, by omega⟩ ⟨Kgrid + j.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hjv; dsimp; omega))
              (by dsimp; omega)).mp hreal_uv
            rw [hb67_f.2] at this; exact absurd this (by decide)
        · rcases lt_trichotomy v j with hvj | rfl | hjv
          · have := (hε ⟨i.1, by omega⟩ ⟨u.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩
              ⟨Kgrid + j.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiu; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hvj; dsimp; omega))).mp hreal_uv
            rw [hb0_f] at this; exact absurd this (by decide)
          · have := (hb10 ⟨i.1, by omega⟩ ⟨u.1, by omega⟩ ⟨Kgrid + v.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiu; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega)) (by dsimp; omega)).mp hreal_uv
            rw [hb89_f.2] at this; exact absurd this (by decide)
          · have := (hα ⟨i.1, by omega⟩ ⟨u.1, by omega⟩ ⟨Kgrid + j.1, by omega⟩
              ⟨Kgrid + v.1, by omega⟩
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hiu; dsimp; omega))
              (Fin.lt_def.mpr (by dsimp; omega))
              (Fin.lt_def.mpr (by have := Fin.lt_def.mp hjv; dsimp; omega))).mp hreal_uv
            rw [hb4_f] at this; exact absurd this (by decide)
      · rintro ⟨rfl, rfl⟩
        exact hz_wit _ _ _

end TupleStability

/-! ### 5. Blowup Stability and Preservation of Stability Under FO Transductions -/

/-- An `m`-copy blowup multiplies the chain number of a finite simple graph by at most `3`
(in fact `6 * chainNumber G + 8`, or `3 * chainNumber G` directly): here we establish the tight
bound `chainNumber (blowupGraph G m) ≤ 3 * chainNumber G`. -/
theorem chainNumber_blowupGraph_le {V : Type*} [Finite V] (G : SimpleGraph V) (m : ℕ) :
    chainNumber (blowupGraph G m) ≤ 3 * chainNumber G := by
  classical
  by_contra hgt
  rw [not_le] at hgt
  set c := chainNumber G
  have hch : HasChainOfLength (blowupGraph G m) (3 * c + 1) :=
    (hasChainOfLength_chainNumber (blowupGraph G m)).anti (by omega)
  obtain ⟨a, b, _, hadj⟩ := hch
  let a₁ : Fin (3 * c + 1) → V := fun i ↦ (a i).1
  let b₁ : Fin (3 * c + 1) → V := fun j ↦ (b j).1
  have hadj₁ : ∀ i j : Fin (3 * c + 1), G.Adj (a₁ i) (b₁ j) ↔ i ≤ j := fun i j ↦ hadj i j
  have ha₁_inj : Function.Injective a₁ := by
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · have h1 := (hadj₁ i₁ i₁).mpr le_rfl
      rw [heq] at h1
      have := Fin.le_def.mp ((hadj₁ i₂ i₁).mp h1); omega
    · have h1 := (hadj₁ i₂ i₂).mpr le_rfl
      rw [← heq] at h1
      have := Fin.le_def.mp ((hadj₁ i₁ i₂).mp h1); omega
  have hb₁_inj : Function.Injective b₁ := by
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
    · have h1 := (hadj₁ j₂ j₂).mpr le_rfl
      rw [← heq] at h1
      have := Fin.le_def.mp ((hadj₁ j₂ j₁).mp h1); omega
    · have h1 := (hadj₁ j₁ j₁).mpr le_rfl
      rw [heq] at h1
      have := Fin.le_def.mp ((hadj₁ j₁ j₂).mp h1); omega
  let fConf (i : Fin (3 * c + 1)) : Option (Fin (3 * c + 1)) :=
    if h : ∃ j, a₁ i = b₁ j then some (Classical.choose h) else none
  obtain ⟨I, hI_card, hI_ind⟩ := PaperLib.Combinatorics.exists_indep_of_partialFun fConf
  have hI_ge : c + 1 ≤ I.card := by omega
  obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hI_ge
  let e : Fin (c + 1) ↪o Fin (3 * c + 1) := I'.orderEmbOfFin hI'_card
  have hc1 : HasChainOfLength G (c + 1) := by
    refine ⟨⟨fun i ↦ a₁ (e i), fun _ _ h ↦ e.injective (ha₁_inj h)⟩,
      ⟨fun j ↦ b₁ (e j), fun _ _ h ↦ e.injective (hb₁_inj h)⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨i, rfl⟩ ⟨j, hj⟩
      have hmi := hI'_sub (I'.orderEmbOfFin_mem hI'_card i)
      have hmj := hI'_sub (I'.orderEmbOfFin_mem hI'_card j)
      by_cases hij : i = j
      · subst hij
        change b₁ (e i) = a₁ (e i) at hj
        exact G.loopless.irrefl _ (hj ▸ (hadj₁ (e i) (e i)).mpr le_rfl)
      · have hne : e i ≠ e j := fun h ↦ hij (e.injective h)
        have hex : ∃ j', a₁ (e i) = b₁ j' := ⟨e j, hj.symm⟩
        have hch' : Classical.choose hex = e j :=
          hb₁_inj ((Classical.choose_spec hex).symm.trans hj.symm)
        exact hI_ind (e i) hmi (e j) hmj hne (by simp [fConf, hex, hch'])
    · intro i j
      exact (hadj₁ (e i) (e j)).trans e.le_iff_le
  have := le_chainNumber_iff.mpr hc1
  omega

/-- **Preservation of stability under first-order transductions of bounded twin-width**: if a graph
family `𝒞` has bounded chain number and bounded twin-width and `𝒟` is a first-order transduction of
`𝒞`, then `𝒟` also has bounded chain number. -/
theorem foTransduction_preserves_stable_of_bounded_twinWidth
    {𝒞 𝒟 : GraphFamily} (htrans : IsFOTransductionOf 𝒟 𝒞)
    (hstable : ∃ c : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ 𝒞.slice n → chainNumber G ≤ c)
    (htww : ∃ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G ∈ 𝒞.slice n → _root_.SimpleGraph.HasTwinWidthLe G d) :
    ∃ c' : ℕ, ∀ (n : ℕ) (H : SimpleGraph (Fin n)),
      H ∈ 𝒟.slice n → chainNumber H ≤ c' := by
  obtain ⟨T, hT, hsub⟩ := htrans
  obtain ⟨c, hc⟩ := hstable
  obtain ⟨d, hd⟩ := htww
  -- Relabel `T.formula : Formula (Fin 2)` to `Formula (Fin 1 ⊕ Fin 1)`.
  let e2 : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  let φ : (graphWithColors T.numColors).Formula (Fin 1 ⊕ Fin 1) := T.formula.relabel e2
  obtain ⟨N, hN⟩ := exists_tupleChainBound_of_hasTwinWidthLe_chainNumber d (3 * c)
    (quantifierRank φ) T.numColors 1 1 φ le_rfl
  refine ⟨N, fun n H hH ↦ ?_⟩
  obtain ⟨m, G, hG, col, S, ⟨eIso⟩⟩ := hsub n hH
  let eqv : Fin m × Fin T.blowup → Fin m × Fin T.blowup → Prop := fun p q ↦ p.1 = q.1
  have heqv : Equivalence eqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  have hG_tww : HasEqvTwinWidthLe (blowupGraph G T.blowup) eqv d :=
    hasEqvTwinWidthLe_blowupGraph (hd m G hG) T.blowup
  have hG_ch : chainNumber (blowupGraph G T.blowup) ≤ 3 * c :=
    (chainNumber_blowupGraph_le G T.blowup).trans (Nat.mul_le_mul_left 3 (hc m G hG))
  by_contra hgt
  rw [not_le] at hgt
  have hchH : HasChainOfLength H N := (hasChainOfLength_chainNumber H).anti (by omega)
  obtain ⟨aH, bH, _, hadjH⟩ := hchH
  apply hN (blowupGraph G T.blowup) eqv col heqv hG_tww hG_ch
  refine ⟨fun i _ ↦ (eIso (aH i)).1, fun j _ ↦ (eIso (bH j)).1,
    fun i j hij ↦ ?_, fun i j hji ↦ ?_⟩
  · have h1 : (T.interpret hT G col).Adj (eIso (aH i)).1 (eIso (bH j)).1 :=
      (eIso.map_rel_iff).mpr ((hadjH i j).mpr (le_of_lt hij))
    let _ : (graphWithColors T.numColors).Structure (Fin m × Fin T.blowup) :=
      copiedGraphStructure G T.blowup col
    change T.formula.Realize ![(eIso (aH i)).1, (eIso (bH j)).1] at h1
    simp only [φ, Formula.realize_relabel]
    convert h1 using 1
    funext x; fin_cases x <;> rfl
  · intro hreal
    let _ : (graphWithColors T.numColors).Structure (Fin m × Fin T.blowup) :=
      copiedGraphStructure G T.blowup col
    simp only [φ, Formula.realize_relabel] at hreal
    have h1 : (T.interpret hT G col).Adj (eIso (aH i)).1 (eIso (bH j)).1 := by
      change T.formula.Realize ![(eIso (aH i)).1, (eIso (bH j)).1]
      convert hreal using 1
      funext x; fin_cases x <;> rfl
    have hle : i ≤ j := (hadjH i j).mp ((eIso.map_rel_iff).mp h1)
    exact not_lt_of_ge hle hji

end PaperLib.SimpleGraph


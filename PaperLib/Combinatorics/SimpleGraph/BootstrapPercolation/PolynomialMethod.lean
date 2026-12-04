module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Polynomial Method for Edge Bootstrap Percolation

This module formalizes the polynomial-method lower bound of Hambardzumyan, Hatami, and Qian (2020)
for the `r`-edge bootstrap percolation number `m_r(G)` of a finite simple graph `G`.

Given a proper real-valued edge coloring `C : G.EdgeLabeling ℝ` and an activation threshold
`r : ℕ`, an edge weight function `φ : G.edgeSet → ℝ` is *recognized* by a vertex assignment of
univariate polynomials `P : V → ℝ[X]` of degree strictly less than `r` if `(P u).eval (C e) = φ e`
for every edge `e = {u, v}` of `G`. The space `W_C(G, r)` of recognized edge functions forms an
`ℝ`-submodule of `G.edgeSet → ℝ` whose dimension is bounded above by `m_r(G)`, and this bound is
sharp on `K_3` at threshold `r = 2`.

## Main declarations

- `SimpleGraph.IsRecognizedBy`: predicate that a polynomial assignment `P : V → ℝ[X]` of degree
  `< r` recognizes `φ : G.edgeSet → ℝ` along an edge labeling `C : G.EdgeLabeling ℝ`, with
  `isRecognizedBy_def`, `isRecognizedBy_iff`, `IsRecognizedBy.zero`, `IsRecognizedBy.add`,
  `IsRecognizedBy.smul`, and `IsRecognizedBy.eval_eq_of_mem`.
- `SimpleGraph.edgePolySpace`: the `ℝ`-submodule `W_C(G, r) ≤ (G.edgeSet → ℝ)` of edge functions
  recognized by polynomials of degree `< r`, with `mem_edgePolySpace_iff` and `edgePolySpace_zero`.
- `SimpleGraph.finrank_edgePolySpace_le_edgePercolationNum`: the polynomial-method lower bound
  `Module.finrank ℝ (G.edgePolySpace C r) ≤ G.edgePercolationNum r` for every proper real-valued
  edge coloring `C`.
- `SimpleGraph.topFinThreeRealColoring`,
  `SimpleGraph.isProperEdgeColoring_topFinThreeRealColoring`,
  `SimpleGraph.edgePolySpace_top_fin_three_eq_top`,
  `SimpleGraph.finrank_edgePolySpace_top_fin_three`,
  `SimpleGraph.finrank_edgePolySpace_top_fin_three_eq_edgePercolationNum`: sharpness witness on
  `K_3` at threshold `r = 2`, showing `dim W_C(K_3, 2) = 3 = m_2(K_3)`.
-/

public section

open Finset Polynomial

namespace SimpleGraph

section PolynomialRecognition

variable {V : Type*}

/-- A vertex assignment `P : V → ℝ[X]` of polynomials *recognizes* an edge function
`φ : G.edgeSet → ℝ` at threshold `r` with respect to an edge labeling `C : G.EdgeLabeling ℝ` if
every `P v` has degree strictly less than `r` (with `deg 0 = ⊥ < 0` when `r = 0`) and
`(P u).eval (C {u, v}) = φ {u, v}` for every edge `{u, v}` of `G`. -/
@[expose]
def IsRecognizedBy (G : SimpleGraph V) (C : G.EdgeLabeling ℝ) (r : ℕ)
    (P : V → ℝ[X]) (φ : G.edgeSet → ℝ) : Prop :=
  (∀ v : V, (P v).degree < (r : WithBot ℕ)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), (P u).eval (C ⟨s(u, v), h⟩) = φ ⟨s(u, v), h⟩)

/-- Definitional expansion of `SimpleGraph.IsRecognizedBy`. -/
theorem isRecognizedBy_def (G : SimpleGraph V) (C : G.EdgeLabeling ℝ) (r : ℕ)
    (P : V → ℝ[X]) (φ : G.edgeSet → ℝ) :
    G.IsRecognizedBy C r P φ ↔
      (∀ v : V, (P v).degree < (r : WithBot ℕ)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), (P u).eval (C ⟨s(u, v), h⟩) = φ ⟨s(u, v), h⟩) :=
  Iff.rfl

/-- Logical characterization of `SimpleGraph.IsRecognizedBy`. -/
theorem isRecognizedBy_iff {G : SimpleGraph V} {C : G.EdgeLabeling ℝ} {r : ℕ}
    {P : V → ℝ[X]} {φ : G.edgeSet → ℝ} :
    G.IsRecognizedBy C r P φ ↔
      (∀ v : V, (P v).degree < (r : WithBot ℕ)) ∧
        (∀ ⦃u v : V⦄ (h : G.Adj u v), (P u).eval (C ⟨s(u, v), h⟩) = φ ⟨s(u, v), h⟩) :=
  Iff.rfl

/-- The zero polynomial assignment recognizes the zero edge function at every threshold `r`. -/
theorem IsRecognizedBy.zero (G : SimpleGraph V) (C : G.EdgeLabeling ℝ) (r : ℕ) :
    G.IsRecognizedBy C r 0 0 :=
  ⟨fun _ ↦ WithBot.bot_lt_coe r, fun _ _ _ ↦ by simp⟩

/-- Pointwise addition of recognizing polynomial assignments recognizes the sum of the
corresponding edge functions. -/
theorem IsRecognizedBy.add {G : SimpleGraph V} {C : G.EdgeLabeling ℝ} {r : ℕ}
    {P Q : V → ℝ[X]} {φ ψ : G.edgeSet → ℝ}
    (hP : G.IsRecognizedBy C r P φ) (hQ : G.IsRecognizedBy C r Q ψ) :
    G.IsRecognizedBy C r (P + Q) (φ + ψ) := by
  refine ⟨fun v ↦ ?_, fun u v h ↦ ?_⟩
  · exact (Polynomial.degree_add_le (P v) (Q v)).trans_lt (max_lt (hP.1 v) (hQ.1 v))
  · simp [Polynomial.eval_add, hP.2 h, hQ.2 h]

/-- Scalar multiplication of a recognizing polynomial assignment recognizes the scaled edge
function. -/
theorem IsRecognizedBy.smul {G : SimpleGraph V} {C : G.EdgeLabeling ℝ} {r : ℕ}
    (c : ℝ) {P : V → ℝ[X]} {φ : G.edgeSet → ℝ} (hP : G.IsRecognizedBy C r P φ) :
    G.IsRecognizedBy C r (c • P) (c • φ) := by
  refine ⟨fun v ↦ ?_, fun u v h ↦ ?_⟩
  · exact (Polynomial.degree_smul_le c (P v)).trans_lt (hP.1 v)
  · simp [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C, hP.2 h]

/-- If `P` recognizes `φ` at threshold `r` and `v` is an endpoint of an edge `e : G.edgeSet`,
then evaluating `P v` at the color `C e` recovers `φ e`. -/
theorem IsRecognizedBy.eval_eq_of_mem {G : SimpleGraph V} {C : G.EdgeLabeling ℝ} {r : ℕ}
    {P : V → ℝ[X]} {φ : G.edgeSet → ℝ} (hP : G.IsRecognizedBy C r P φ)
    {e : G.edgeSet} {v : V} (hv : v ∈ e.1) :
    (P v).eval (C e) = φ e := by
  rcases e with ⟨s, hs⟩
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
  subst hw
  exact hP.2 hs

/-- The `ℝ`-submodule `W_C(G, r)` of edge functions `φ : G.edgeSet → ℝ` recognized by some vertex
assignment of polynomials of degree strictly less than `r`. -/
@[expose]
def edgePolySpace (G : SimpleGraph V) (C : G.EdgeLabeling ℝ) (r : ℕ) :
    Submodule ℝ (G.edgeSet → ℝ) where
  carrier := {φ : G.edgeSet → ℝ | ∃ P : V → ℝ[X], G.IsRecognizedBy C r P φ}
  zero_mem' := ⟨0, IsRecognizedBy.zero G C r⟩
  add_mem' := by
    rintro φ ψ ⟨P, hP⟩ ⟨Q, hQ⟩
    exact ⟨P + Q, hP.add hQ⟩
  smul_mem' := by
    rintro c φ ⟨P, hP⟩
    exact ⟨c • P, hP.smul c⟩

/-- Membership criterion for the polynomial recognition space `SimpleGraph.edgePolySpace`. -/
theorem mem_edgePolySpace_iff {G : SimpleGraph V} {C : G.EdgeLabeling ℝ}
    {r : ℕ} {φ : G.edgeSet → ℝ} :
    φ ∈ G.edgePolySpace C r ↔ ∃ P : V → ℝ[X], G.IsRecognizedBy C r P φ :=
  Iff.rfl

/-- At threshold `r = 0`, no nonzero polynomial has degree `< 0`, so `W_C(G, 0) = ⊥`. -/
@[simp]
theorem edgePolySpace_zero (G : SimpleGraph V) (C : G.EdgeLabeling ℝ) :
    G.edgePolySpace C 0 = ⊥ := by
  ext φ
  simp only [mem_edgePolySpace_iff, Submodule.mem_bot]
  refine ⟨?_, fun h ↦ h ▸ ⟨0, IsRecognizedBy.zero G C 0⟩⟩
  rintro ⟨P, hP⟩
  ext ⟨s, hs⟩
  induction s with
  | h u v =>
    have hP0 : P u = 0 := by
      by_contra hne
      exact not_le_of_gt (hP.1 u) (Polynomial.zero_le_degree_iff.mpr hne)
    rw [← hP.2 hs, hP0, Polynomial.eval_zero, Pi.zero_apply]

end PolynomialRecognition

section LowerBound

variable {V : Type*} {G : SimpleGraph V}

private theorem eq_zero_of_isRecognizedBy_of_card_le [DecidableEq V] {C : G.EdgeLabeling ℝ}
    (hC : G.IsProperEdgeColoring C) {r : ℕ} {P : V → ℝ[X]} {φ : G.edgeSet → ℝ}
    (hP : G.IsRecognizedBy C r P φ) (E : Finset G.edgeSet) (v : V)
    (hr : r ≤ #{e' ∈ E | v ∈ e'.1}) (hE : ∀ e' ∈ E, φ e' = 0) :
    P v = 0 := by
  by_contra hPv0
  have hdeg : (P v).natDegree < r :=
    (Polynomial.natDegree_lt_iff_degree_lt hPv0).mpr (hP.1 v)
  let I : Finset G.edgeSet := E.filter fun e' : G.edgeSet ↦ v ∈ e'.1
  have hinj : Set.InjOn (fun e' : G.edgeSet ↦ C e') ↑I := by
    intro e₁ he₁ e₂ he₂ hcol
    by_contra hne
    have hv₁ : v ∈ e₁.1 := (mem_filter.mp he₁).2
    have hv₂ : v ∈ e₂.1 := (mem_filter.mp he₂).2
    exact hC (lineGraph_adj_iff_exists.2 ⟨hne, v, hv₁, hv₂⟩) hcol
  have hcard_img : #(I.image fun e' : G.edgeSet ↦ C e') = #I :=
    Finset.card_image_of_injOn hinj
  have heval : ∀ x ∈ I.image (fun e' : G.edgeSet ↦ C e'), (P v).eval x = 0 := by
    intro x hx
    rcases mem_image.mp hx with ⟨e', he', rfl⟩
    have he'I := mem_filter.mp he'
    rw [hP.eval_eq_of_mem he'I.2, hE e' he'I.1]
  have hlt : (P v).natDegree < #(I.image fun e' : G.edgeSet ↦ C e') := by
    rw [hcard_img]
    exact lt_of_lt_of_le hdeg hr
  exact hPv0 (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (P v) _ heval hlt)

private theorem eq_zero_on_edgeBootstrapSet_of_isRecognizedBy [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C : G.EdgeLabeling ℝ} (hC : G.IsProperEdgeColoring C)
    {r : ℕ} {P : V → ℝ[X]} {φ : G.edgeSet → ℝ} (hP : G.IsRecognizedBy C r P φ)
    {E₀ : Finset G.edgeSet} (hφ₀ : ∀ e ∈ E₀, φ e = 0) (t : ℕ) :
    ∀ e ∈ G.edgeBootstrapSet r E₀ t, φ e = 0 := by
  induction t with
  | zero =>
    intro e he
    exact hφ₀ e he
  | succ t ih =>
    intro e he
    rw [edgeBootstrapSet_succ, mem_edgeBootstrapStep] at he
    rcases he with het | ⟨v, hv, hr⟩
    · exact ih e het
    · have hPv0 : P v = 0 :=
        eq_zero_of_isRecognizedBy_of_card_le hC hP (G.edgeBootstrapSet r E₀ t) v hr ih
      rw [← hP.eval_eq_of_mem hv, hPv0, Polynomial.eval_zero]

private theorem eq_zero_of_isEdgePercolating_of_mem_edgePolySpace [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C : G.EdgeLabeling ℝ} (hC : G.IsProperEdgeColoring C)
    {r : ℕ} {E₀ : Finset G.edgeSet} (hE₀ : G.IsEdgePercolating r E₀)
    {φ : G.edgeSet → ℝ} (hφ : φ ∈ G.edgePolySpace C r) (hφ₀ : ∀ e ∈ E₀, φ e = 0) :
    φ = 0 := by
  obtain ⟨P, hP⟩ := mem_edgePolySpace_iff.mp hφ
  obtain ⟨t, ht⟩ := hE₀
  ext e
  have he : e ∈ G.edgeBootstrapSet r E₀ t := ht ▸ mem_univ e
  exact eq_zero_on_edgeBootstrapSet_of_isRecognizedBy hC hP hφ₀ t e he

private theorem finrank_edgePolySpace_le_card_of_isEdgePercolating [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C : G.EdgeLabeling ℝ} (hC : G.IsProperEdgeColoring C)
    {r : ℕ} {E₀ : Finset G.edgeSet} (hE₀ : G.IsEdgePercolating r E₀) :
    Module.finrank ℝ (G.edgePolySpace C r) ≤ E₀.card := by
  let res : G.edgePolySpace C r →ₗ[ℝ] (E₀ → ℝ) :=
    { toFun := fun φ e ↦ φ.1 e.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro φ hres
    ext1
    refine eq_zero_of_isEdgePercolating_of_mem_edgePolySpace hC hE₀ φ.2 fun e he ↦ ?_
    exact congr_fun hres ⟨e, he⟩
  calc
    Module.finrank ℝ (G.edgePolySpace C r) ≤ Module.finrank ℝ (E₀ → ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card E₀ := Module.finrank_pi ℝ
    _ = E₀.card := Fintype.card_coe E₀

/-- **Polynomial-method lower bound for edge bootstrap percolation** (Hambardzumyan–Hatami–Qian):
for every proper real-valued edge coloring `C` of a finite simple graph `G` and every activation
threshold `r`, the dimension of the recognized polynomial space `W_C(G, r)` is at most the
`r`-edge bootstrap percolation number `m_r(G)`. -/
theorem finrank_edgePolySpace_le_edgePercolationNum [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {C : G.EdgeLabeling ℝ} (hC : G.IsProperEdgeColoring C) (r : ℕ) :
    Module.finrank ℝ (G.edgePolySpace C r) ≤ G.edgePercolationNum r := by
  obtain ⟨E₀, hcard, hE₀⟩ := exists_eq_edgePercolationNum (G := G) r
  rw [← hcard]
  exact finrank_edgePolySpace_le_card_of_isEdgePercolating hC hE₀

end LowerBound

section SharpnessWitness

/-- Explicit proper real-valued `3`-edge-coloring of the complete graph `K_3` obtained by embedding
`topFinThreeEdgeColoring : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling (Fin 3)` into `ℝ`. -/
@[expose]
def topFinThreeRealColoring : (⊤ : SimpleGraph (Fin 3)).EdgeLabeling ℝ :=
  topFinThreeEdgeColoring.compRight fun c : Fin 3 ↦ (c.val : ℝ)

/-- `topFinThreeRealColoring` is a proper real-valued edge coloring of `K_3`. -/
theorem isProperEdgeColoring_topFinThreeRealColoring :
    (⊤ : SimpleGraph (Fin 3)).IsProperEdgeColoring topFinThreeRealColoring :=
  isProperEdgeColoring_topFinThree.compRight_of_injective
    (Nat.cast_injective.comp Fin.val_injective)

/-- Every real edge function on `K_3` is recognized at threshold `r = 2` with respect to
`topFinThreeRealColoring`, so `W_C(K_3, 2) = ⊤`. -/
theorem edgePolySpace_top_fin_three_eq_top :
    (⊤ : SimpleGraph (Fin 3)).edgePolySpace topFinThreeRealColoring 2 = ⊤ := by
  ext φ
  simp only [mem_edgePolySpace_iff, Submodule.mem_top, iff_true]
  let e₀ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  let e₁ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  let e₂ : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let P : Fin 3 → ℝ[X]
    | 0 => C (2 * φ e₁ - φ e₂) + C (φ e₂ - φ e₁) * X
    | 1 => C (φ e₀) + C ((φ e₂ - φ e₀) / 2) * X
    | 2 => C (φ e₀) + C (φ e₁ - φ e₀) * X
  refine ⟨P, fun u ↦ ?_, fun u v h ↦ ?_⟩
  · fin_cases u
    · calc
        (P 0).degree ≤ max (C (2 * φ e₁ - φ e₂)).degree (C (φ e₂ - φ e₁) * X).degree :=
          Polynomial.degree_add_le _ _
        _ < (2 : WithBot ℕ) := by
          refine max_lt (lt_of_le_of_lt Polynomial.degree_C_le (by decide)) ?_
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
    · calc
        (P 1).degree ≤ max (C (φ e₀)).degree (C ((φ e₂ - φ e₀) / 2) * X).degree :=
          Polynomial.degree_add_le _ _
        _ < (2 : WithBot ℕ) := by
          refine max_lt (lt_of_le_of_lt Polynomial.degree_C_le (by decide)) ?_
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
    · calc
        (P 2).degree ≤ max (C (φ e₀)).degree (C (φ e₁ - φ e₀) * X).degree :=
          Polynomial.degree_add_le _ _
        _ < (2 : WithBot ℕ) := by
          refine max_lt (lt_of_le_of_lt Polynomial.degree_C_le (by decide)) ?_
          exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le _) (by decide)
  · have hcol_val : ∀ (a b : Fin 3) (hab : (⊤ : SimpleGraph (Fin 3)).Adj a b),
        topFinThreeRealColoring ⟨s(a, b), hab⟩ = (((-(a + b)).val : ℕ) : ℝ) :=
      fun _ _ _ ↦ rfl
    fin_cases u <;> fin_cases v
    · exact False.elim (by simp at h)
    · rw [hcol_val, show (-(⟨0, by decide⟩ + ⟨1, by decide⟩ : Fin 3)).val = 2 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₂ from Subtype.ext rfl]
      simp only [P, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · rw [hcol_val, show (-(⟨0, by decide⟩ + ⟨2, by decide⟩ : Fin 3)).val = 1 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₁ from Subtype.ext rfl]
      simp only [P, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · rw [hcol_val, show (-(⟨1, by decide⟩ + ⟨0, by decide⟩ : Fin 3)).val = 2 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₂ from
          Subtype.ext Sym2.eq_swap]
      simp only [P, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · exact False.elim (by simp at h)
    · rw [hcol_val, show (-(⟨1, by decide⟩ + ⟨2, by decide⟩ : Fin 3)).val = 0 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₀ from Subtype.ext rfl]
      simp only [P, Nat.cast_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · rw [hcol_val, show (-(⟨2, by decide⟩ + ⟨0, by decide⟩ : Fin 3)).val = 1 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₁ from
          Subtype.ext Sym2.eq_swap]
      simp only [P, Nat.cast_one, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · rw [hcol_val, show (-(⟨2, by decide⟩ + ⟨1, by decide⟩ : Fin 3)).val = 0 by decide,
        show (⟨s(_, _), h⟩ : (⊤ : SimpleGraph (Fin 3)).edgeSet) = e₀ from
          Subtype.ext Sym2.eq_swap]
      simp only [P, Nat.cast_zero, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; ring
    · exact False.elim (by simp at h)

/-- The polynomial recognition space `W_C(K_3, 2)` with respect to `topFinThreeRealColoring` has
dimension `3`. -/
theorem finrank_edgePolySpace_top_fin_three :
    Module.finrank ℝ ((⊤ : SimpleGraph (Fin 3)).edgePolySpace topFinThreeRealColoring 2) = 3 := by
  rw [edgePolySpace_top_fin_three_eq_top, finrank_top, Module.finrank_pi ℝ]
  decide

/-- Sharpness of `finrank_edgePolySpace_le_edgePercolationNum` on `K_3` at threshold `r = 2`:
`dim_ℝ W_C(K_3, 2) = m_2(K_3)`. -/
theorem finrank_edgePolySpace_top_fin_three_eq_edgePercolationNum :
    Module.finrank ℝ ((⊤ : SimpleGraph (Fin 3)).edgePolySpace topFinThreeRealColoring 2) =
      (⊤ : SimpleGraph (Fin 3)).edgePercolationNum 2 := by
  refine le_antisymm ?_ ?_
  · exact finrank_edgePolySpace_le_edgePercolationNum
      isProperEdgeColoring_topFinThreeRealColoring 2
  · rw [finrank_edgePolySpace_top_fin_three]
    obtain ⟨E₀, hcard, _⟩ := exists_eq_edgePercolationNum (G := (⊤ : SimpleGraph (Fin 3))) 2
    rw [← hcard]
    calc
      E₀.card ≤ Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet := Finset.card_le_univ E₀
      _ = 3 := by decide

end SharpnessWitness

end SimpleGraph

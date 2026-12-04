module

public import PaperLib.Computability.Circuit.AffineBranchingProgram

import Mathlib.Algebra.MvPolynomial.Monad
import TauCeti.Algebra.MvPolynomial.Monad

/-!
# Simultaneous Substitution, Polynomial Synthesis, and Complexity Classes for ABPs

This module develops simultaneous multivariate polynomial substitution (`subst`), univariate Horner,
monomial, sparse, and multivariate Horner synthesis (`horner`, `monomial`, `sparse`, `mvHorner`),
and the bounded-degree, bounded-edge-size complexity class `PaperLib.InABPClass` for commutative
algebraic branching programs (`PaperLib.AlgebraicBranchingProgram`) under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicBranchingProgram.subst`: simultaneous substitution of `m` ABPs for the `m`
  variables of an `m`-variate ABP.
- `PaperLib.AlgebraicBranchingProgram.horner`, `PaperLib.AlgebraicBranchingProgram.monomial`,
  `PaperLib.AlgebraicBranchingProgram.sparse`, `PaperLib.AlgebraicBranchingProgram.mvHorner`:
  univariate Horner, monomial, sparse, and multivariate Horner ABP synthesis.
- `PaperLib.InABPClass`: class of `n`-variate polynomials of total degree at most `d` computed by
  algebraic branching programs of edge size at most `s`.

## Main results

- `PaperLib.AlgebraicBranchingProgram.edgeSize_subst_le`,
  `PaperLib.AlgebraicBranchingProgram.toMvPolynomial_subst`: edge-size blowup bound
  `B.edgeSize * ((m + 1) * M)` and semantic correctness for simultaneous ABP substitution.
- `PaperLib.AlgebraicBranchingProgram.edgeSize_horner_le`,
  `PaperLib.AlgebraicBranchingProgram.edgeSize_sparse_le`,
  `PaperLib.AlgebraicBranchingProgram.edgeSize_mvHorner_le`: edge-size upper bounds for Horner and
  sparse ABP synthesis.
- `PaperLib.InABPClass.of_inFormulaClass`, `PaperLib.InABPClass.sumFin`,
  `PaperLib.InABPClass.partialEval`, `PaperLib.InABPClass.subst`: simulation of algebraic formulas
  and closure properties of `InABPClass`.

## References

* N. Nisan, *Lower bounds for non-commutative computation*, in Proc. 23rd Annual ACM Symposium on
  Theory of Computing (STOC), pp. 410–418, 1991, `doi:10.1145/103418.103462`.
* P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity Theory*, Grundlehren der
  mathematischen Wissenschaften 315, Springer, 1997, ISBN `978-3-540-60582-9`,
  `doi:10.1007/978-3-662-03338-8`.
* A. Shpilka, A. Yehudayoff, *Arithmetic circuits: A survey of recent results and open questions*,
  Found. Trends Theor. Comput. Sci. 5(3–4):207–388, 2010, `doi:10.1561/0400000039`.
-/

public section

namespace PaperLib

namespace AlgebraicBranchingProgram

section SubstitutionAndSynthesis

variable {F σ τ : Type*}

/-! ### 1. Helper Gadgets for Simultaneous Substitution -/

private def pushEmptySink [Zero F] (C : AlgebraicBranchingProgram F τ) :
    AlgebraicBranchingProgram F τ where
  internalVerts := C.internalVerts + 1
  edges := C.edges.map (Fin.castSuccEmb.prodMap Fin.castSuccEmb)
  isForward e he := by
    rcases Finset.mem_map.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    exact C.isForward (u, v) huv
  label e :=
    if h : e.1.val < C.internalVerts + 2 ∧ e.2.val < C.internalVerts + 2 then
      C.label (⟨e.1.val, h.1⟩, ⟨e.2.val, h.2⟩)
    else 0
  label_zero_of_notMem e he := by
    split_ifs with h
    · refine C.label_zero_of_notMem _ fun hm ↦ he ?_
      exact Finset.mem_map.mpr ⟨(⟨e.1.val, h.1⟩, ⟨e.2.val, h.2⟩), hm, by ext <;> rfl⟩
    · rfl

private lemma edgeSize_pushEmptySink [Zero F] (C : AlgebraicBranchingProgram F τ) :
    (pushEmptySink C).edgeSize = C.edgeSize := by
  change (C.edges.map (Fin.castSuccEmb.prodMap Fin.castSuccEmb)).card = C.edges.card
  exact Finset.card_map _

private lemma notMem_edges_pushEmptySink_sink [Zero F] (C : AlgebraicBranchingProgram F τ)
    (u : Fin (C.internalVerts + 2)) :
    (u.castSucc, (pushEmptySink C).sink) ∉ (pushEmptySink C).edges := by
  intro hm
  rcases Finset.mem_map.mp hm with ⟨⟨x, y⟩, _, heq⟩
  have hy : y.val = C.internalVerts + 2 := congrArg (fun p ↦ p.2.val) heq
  exact absurd y.isLt (by omega)

private lemma nodePoly_pushEmptySink_castSucc [CommSemiring F] (C : AlgebraicBranchingProgram F τ)
    (k : Fin (C.internalVerts + 2)) :
    (pushEmptySink C).nodePoly k.castSucc = C.nodePoly k := by
  have hp_lt {x : ℕ} (hx : x < C.internalVerts + 3) :
      x < (pushEmptySink C).internalVerts + 2 := by dsimp [pushEmptySink]; omega
  suffices ∀ (n : ℕ) (hn : n < C.internalVerts + 2),
      (pushEmptySink C).nodePoly ⟨n, hp_lt (by omega)⟩ = C.nodePoly ⟨n, hn⟩ from
    this k.val k.isLt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [(pushEmptySink C).nodePoly_eq, C.nodePoly_eq]
    dsimp only []
    split_ifs with h0
    · rfl
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ih u.val u.isLt (Nat.lt_trans u.isLt hn)]
      congr 1
      have hlt : u.val < C.internalVerts + 2 ∧ n < C.internalVerts + 2 :=
        ⟨Nat.lt_trans u.isLt hn, hn⟩
      dsimp [pushEmptySink]; rw [dite_eq_left hlt]

private lemma toMvPolynomial_pushEmptySink [CommSemiring F] (C : AlgebraicBranchingProgram F τ) :
    (pushEmptySink C).toMvPolynomial = 0 := by
  change (pushEmptySink C).nodePoly (pushEmptySink C).sink = 0
  rw [(pushEmptySink C).nodePoly_eq,
    ite_eq_right (by rw [val_sink]; dsimp [pushEmptySink]; omega)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hl : (pushEmptySink C).label
      (⟨u.val, Nat.lt_trans u.isLt (pushEmptySink C).sink.isLt⟩, (pushEmptySink C).sink) = 0 := by
    dsimp only [pushEmptySink]; split_ifs with h
    · exfalso; have h2 := h.2; rw [val_sink] at h2; dsimp only [] at h2; omega
    · rfl
  rw [hl, AffineForm.toMvPolynomial_zero, mul_zero]

private def mkEmb {α β : Type*} (f : α → β) (hf : ∀ x y, f x = f y → x = y) : α ↪ β :=
  ⟨f, hf⟩

private lemma mkEmb_prodMap_apply {α β γ δ : Type*} (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (g : γ → δ) (hg : ∀ x y, g x = g y → x = y) (p : α × γ) :
    ((mkEmb f hf).prodMap (mkEmb g hg)) p = (f p.1, g p.2) := rfl

/-- Splices gadget `G` from an existing non-sink vertex `u` of `C` to `C.sink` when `(u, C.sink)`
is not already in `C.edges`. -/
private def addGadgetToSink [Zero F] (C : AlgebraicBranchingProgram F τ)
    (u : Fin (C.internalVerts + 1)) (_hno : (u.castSucc, C.sink) ∉ C.edges)
    (G : AlgebraicBranchingProgram F τ) : AlgebraicBranchingProgram F τ :=
  let embC : Fin (C.internalVerts + 2) ↪ Fin (C.internalVerts + G.internalVerts + 2) :=
    mkEmb (fun x ↦ if x.val < C.internalVerts + 1 then ⟨x.val, by omega⟩
        else ⟨C.internalVerts + G.internalVerts + 1, by omega⟩)
      (fun x y h ↦ by
        have := x.isLt; have := y.isLt
        have hv := congrArg Fin.val h
        split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega))
  let embG : Fin (G.internalVerts + 2) ↪ Fin (C.internalVerts + G.internalVerts + 2) :=
    mkEmb (fun w ↦ if w.val = 0 then ⟨u.val, by have := u.isLt; omega⟩
      else if w.val < G.internalVerts + 1 then ⟨C.internalVerts + w.val, by omega⟩
      else ⟨C.internalVerts + G.internalVerts + 1, by omega⟩)
      (fun w₁ w₂ h ↦ by
        have := w₁.isLt; have := w₂.isLt; have := u.isLt
        have hv := congrArg Fin.val h
        split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega))
  { internalVerts := C.internalVerts + G.internalVerts
    edges := C.edges.map (embC.prodMap embC) ∪ G.edges.map (embG.prodMap embG)
    isForward := fun e he ↦ by
      have := u.isLt
      rcases Finset.mem_union.mp he with heC | heG
      · rcases Finset.mem_map.mp heC with ⟨⟨x, y⟩, hxy, rfl⟩
        have := x.isLt; have := y.isLt; have hlt := C.isForward (x, y) hxy
        rw [Fin.lt_def] at hlt ⊢; dsimp at hlt; dsimp only [embC]; rw [mkEmb_prodMap_apply]
        dsimp only []; split_ifs <;> dsimp <;> omega
      · rcases Finset.mem_map.mp heG with ⟨⟨w₁, w₂⟩, hw, rfl⟩
        have := w₁.isLt; have := w₂.isLt; have hlt := G.isForward (w₁, w₂) hw
        rw [Fin.lt_def] at hlt ⊢; dsimp at hlt; dsimp only [embG]; rw [mkEmb_prodMap_apply]
        dsimp only []; split_ifs <;> dsimp <;> omega
    label := fun e ↦
      if ha : e.1.val < C.internalVerts + 1 then
        if hb : e.2.val < C.internalVerts + 1 then
          C.label (⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩)
        else if hb2 : e.2.val < C.internalVerts + G.internalVerts + 1 then
          if e.1.val = u.val then G.label (0, ⟨e.2.val - C.internalVerts, by omega⟩) else 0
        else
          if e.1.val = u.val then G.label (0, G.sink)
          else C.label (⟨e.1.val, by omega⟩, C.sink)
      else if ha2 : e.1.val < C.internalVerts + G.internalVerts + 1 then
        if hb : e.2.val < C.internalVerts + 1 then 0
        else if hb2 : e.2.val < C.internalVerts + G.internalVerts + 1 then
          G.label (⟨e.1.val - C.internalVerts, by omega⟩,
            ⟨e.2.val - C.internalVerts, by omega⟩)
        else
          G.label (⟨e.1.val - C.internalVerts, by omega⟩, G.sink)
      else 0
    label_zero_of_notMem := fun e he ↦ by
      have := e.1.isLt; have := e.2.isLt; have := u.isLt
      simp only [Finset.mem_union, not_or] at he
      split_ifs with ha hb hb2 heu heu2 ha2 hb3 hb4
      · refine C.label_zero_of_notMem _ fun hm ↦ he.1 (Finset.mem_map.mpr
          ⟨(⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩), hm, by
            dsimp only [embC]; rw [mkEmb_prodMap_apply]; ext <;>
              (dsimp only []; split_ifs; dsimp)⟩)
      · refine G.label_zero_of_notMem _ fun hm ↦ he.2 (Finset.mem_map.mpr
          ⟨(0, ⟨e.2.val - C.internalVerts, by omega⟩), hm, by
            dsimp only [embG]; rw [mkEmb_prodMap_apply]; ext <;>
              (dsimp only []; split_ifs <;> dsimp at * <;> omega)⟩)
      · rfl
      · refine G.label_zero_of_notMem _ fun hm ↦ he.2 (Finset.mem_map.mpr
          ⟨(0, G.sink), hm, by
            dsimp only [embG]; rw [mkEmb_prodMap_apply]; dsimp only []
            refine Prod.ext (Fin.ext (by simp [heu2])) ?_
            dsimp only []
            rw [ite_eq_right (by rw [val_sink]; omega), ite_eq_right (by rw [val_sink]; omega)]
            exact Fin.ext (by dsimp; omega)⟩)
      · refine C.label_zero_of_notMem _ fun hm ↦ he.1 (Finset.mem_map.mpr
          ⟨(⟨e.1.val, by omega⟩, C.sink), hm, by
            dsimp only [embC]; rw [mkEmb_prodMap_apply]; ext <;>
              (dsimp only []; split_ifs <;> simp only [val_sink] at * <;> omega)⟩)
      · rfl
      · refine G.label_zero_of_notMem _ fun hm ↦ he.2 (Finset.mem_map.mpr
          ⟨(⟨e.1.val - C.internalVerts, by omega⟩, ⟨e.2.val - C.internalVerts, by omega⟩), hm, by
            dsimp only [embG]; rw [mkEmb_prodMap_apply]; ext <;>
              (dsimp only []; split_ifs <;> dsimp <;> omega)⟩)
      · refine G.label_zero_of_notMem _ fun hm ↦ he.2 (Finset.mem_map.mpr
          ⟨(⟨e.1.val - C.internalVerts, by omega⟩, G.sink), hm, by
            dsimp only [embG]; rw [mkEmb_prodMap_apply]; ext <;>
              (dsimp only []; split_ifs <;> simp only [val_sink] at * <;> omega)⟩)
      · rfl }

private lemma label_addGadgetToSink [Zero F] (C : AlgebraicBranchingProgram F τ)
    (u : Fin (C.internalVerts + 1)) (hno : (u.castSucc, C.sink) ∉ C.edges)
    (G : AlgebraicBranchingProgram F τ) {a b : ℕ}
    (ha' : a < (addGadgetToSink C u hno G).internalVerts + 2)
    (hb' : b < (addGadgetToSink C u hno G).internalVerts + 2) :
    (addGadgetToSink C u hno G).label (⟨a, ha'⟩, ⟨b, hb'⟩) =
      if ha : a < C.internalVerts + 1 then
        if hb : b < C.internalVerts + 1 then
          C.label (⟨a, by omega⟩, ⟨b, by omega⟩)
        else if hb2 : b < C.internalVerts + G.internalVerts + 1 then
          if a = u.val then G.label (0, ⟨b - C.internalVerts, by omega⟩) else 0
        else
          if a = u.val then G.label (0, G.sink)
          else C.label (⟨a, by omega⟩, C.sink)
      else if ha2 : a < C.internalVerts + G.internalVerts + 1 then
        if hb : b < C.internalVerts + 1 then 0
        else if hb2 : b < C.internalVerts + G.internalVerts + 1 then
          G.label (⟨a - C.internalVerts, by omega⟩, ⟨b - C.internalVerts, by omega⟩)
        else
          G.label (⟨a - C.internalVerts, by omega⟩, G.sink)
      else 0 := rfl

private lemma edgeSize_addGadgetToSink_le [Zero F] (C : AlgebraicBranchingProgram F τ)
    (u : Fin (C.internalVerts + 1)) (hno : (u.castSucc, C.sink) ∉ C.edges)
    (G : AlgebraicBranchingProgram F τ) :
    (addGadgetToSink C u hno G).edgeSize ≤ C.edgeSize + G.edgeSize := by
  change ((addGadgetToSink C u hno G).edges).card ≤ C.edges.card + G.edges.card
  dsimp [addGadgetToSink]
  exact (Finset.card_union_le _ _).trans (by simp)

private lemma notMem_addGadgetToSink_sink_of_ne [Zero F] (C : AlgebraicBranchingProgram F τ)
    (u v : Fin (C.internalVerts + 1)) (huv : v ≠ u)
    (hno : (u.castSucc, C.sink) ∉ C.edges) (hvno : (v.castSucc, C.sink) ∉ C.edges)
    (G : AlgebraicBranchingProgram F τ) :
    (⟨v.val, by change v.val < C.internalVerts + G.internalVerts + 2; omega⟩,
      (addGadgetToSink C u hno G).sink) ∉ (addGadgetToSink C u hno G).edges := by
  intro hm
  have := u.isLt; have := v.isLt
  dsimp [addGadgetToSink] at hm
  rcases Finset.mem_union.mp hm with hmC | hmG
  · rcases Finset.mem_map.mp hmC with ⟨⟨x, y⟩, hxy, heq⟩
    have := x.isLt; have := y.isLt
    rw [mkEmb_prodMap_apply] at heq
    have hx := congrArg (fun p ↦ p.1.val) heq
    have hy := congrArg (fun p ↦ p.2.val) heq
    rw [val_sink] at hy
    dsimp at hx hy
    split_ifs at hx hy <;> dsimp at hx hy
    · omega
    · have hxeq : x = v.castSucc := Fin.ext hx
      have hyeq : y = C.sink := Fin.ext (by rw [val_sink]; omega)
      exact hvno (hxeq ▸ hyeq ▸ hxy)
    · omega
    · omega
  · rcases Finset.mem_map.mp hmG with ⟨⟨w₁, w₂⟩, _, heq⟩
    have := w₁.isLt; have := w₂.isLt
    rw [mkEmb_prodMap_apply] at heq
    have hx := congrArg (fun p ↦ p.1.val) heq
    dsimp at hx
    split_ifs at hx <;> dsimp at hx
    · exact huv (Fin.ext hx.symm)
    · omega
    · omega

private lemma nodePoly_addGadgetToSink_prefix [CommSemiring F]
    (C : AlgebraicBranchingProgram F τ) (u : Fin (C.internalVerts + 1))
    (hno : (u.castSucc, C.sink) ∉ C.edges) (G : AlgebraicBranchingProgram F τ)
    (k : Fin (C.internalVerts + 1)) :
    (addGadgetToSink C u hno G).nodePoly
        ⟨k.val, by dsimp [addGadgetToSink]; omega⟩ =
      C.nodePoly k.castSucc := by
  have hd_lt {a : ℕ} (ha : a < C.internalVerts + G.internalVerts + 2) :
      a < (addGadgetToSink C u hno G).internalVerts + 2 := by dsimp [addGadgetToSink]; omega
  suffices ∀ (n : ℕ) (hn : n < C.internalVerts + 1),
      (addGadgetToSink C u hno G).nodePoly ⟨n, hd_lt (by omega)⟩ =
        C.nodePoly ⟨n, by omega⟩ from this k.val k.isLt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn; rw [(addGadgetToSink C u hno G).nodePoly_eq, C.nodePoly_eq]
    dsimp only []
    split_ifs with h0
    · rfl
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxlt : x.val < C.internalVerts + 1 := Nat.lt_trans x.isLt hn
      rw [ih x.val x.isLt hxlt, label_addGadgetToSink, dite_eq_left hxlt, dite_eq_left hn]

private lemma nodePoly_addGadgetToSink_internal [CommSemiring F]
    (C : AlgebraicBranchingProgram F τ) (u : Fin (C.internalVerts + 1))
    (hno : (u.castSucc, C.sink) ∉ C.edges) (G : AlgebraicBranchingProgram F τ)
    (w : Fin G.internalVerts) :
    (addGadgetToSink C u hno G).nodePoly
        ⟨C.internalVerts + (w.val + 1), by dsimp [addGadgetToSink]; omega⟩ =
      C.nodePoly u.castSucc * G.nodePoly ⟨w.val + 1, by omega⟩ := by
  have hd_lt {a : ℕ} (ha : a < C.internalVerts + G.internalVerts + 2) :
      a < (addGadgetToSink C u hno G).internalVerts + 2 := by dsimp [addGadgetToSink]; omega
  suffices ∀ (n : ℕ) (hn : n < G.internalVerts),
      (addGadgetToSink C u hno G).nodePoly ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩ =
        C.nodePoly u.castSucc * G.nodePoly ⟨n + 1, by omega⟩ from this w.val w.isLt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    rw [(addGadgetToSink C u hno G).nodePoly_eq, ite_eq_right (by dsimp; omega)]
    have hrhs : G.nodePoly ⟨n + 1, by omega⟩ =
        ∑ x : Fin (n + 1), G.nodePoly ⟨x.val, by omega⟩ *
          (G.label (⟨x.val, by omega⟩, ⟨n + 1, by omega⟩)).toMvPolynomial := by
      rw [G.nodePoly_eq, ite_eq_right (by dsimp; omega)]
    rw [hrhs, Finset.mul_sum]
    have hsplit : C.internalVerts + (n + 1) = (C.internalVerts + 1) + n := by omega
    have hsum : (∑ x : Fin (C.internalVerts + (n + 1)),
        (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
          ((addGadgetToSink C u hno G).label
            (⟨x.val, hd_lt (by omega)⟩,
              ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩)).toMvPolynomial) =
        (∑ x : Fin (C.internalVerts + 1),
          (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
            ((addGadgetToSink C u hno G).label
              (⟨x.val, hd_lt (by omega)⟩,
                ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩)).toMvPolynomial) +
        (∑ z : Fin n,
          (addGadgetToSink C u hno G).nodePoly ⟨C.internalVerts + 1 + z.val, hd_lt (by omega)⟩ *
            ((addGadgetToSink C u hno G).label
              (⟨C.internalVerts + 1 + z.val, hd_lt (by omega)⟩,
                ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩)).toMvPolynomial) := by
      rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
      congr 1
    rw [hsum]
    have h1 : (∑ x : Fin (C.internalVerts + 1),
        (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
          ((addGadgetToSink C u hno G).label
            (⟨x.val, hd_lt (by omega)⟩,
              ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩)).toMvPolynomial) =
        C.nodePoly u.castSucc *
          G.nodePoly ⟨0, by omega⟩ * (G.label (0, ⟨n + 1, by omega⟩)).toMvPolynomial := by
      rw [Finset.sum_eq_single u]
      · have hg0 : G.nodePoly ⟨0, by omega⟩ = 1 := by rw [G.nodePoly_eq]; simp
        rw [hg0, mul_one, nodePoly_addGadgetToSink_prefix C u hno G u, label_addGadgetToSink,
          dite_eq_left u.isLt, dite_eq_right (by omega), dite_eq_left (by omega), ite_eq_left rfl]
        exact congrArg _ (congrArg _ (congrArg G.label (Prod.ext rfl (Fin.ext (by dsimp; omega)))))
      · intro x _ hxu
        have hne : x.val ≠ u.val := fun h ↦ hxu (Fin.ext h)
        rw [label_addGadgetToSink, dite_eq_left x.isLt, dite_eq_right (by omega),
          dite_eq_left (by omega), ite_eq_right hne, AffineForm.toMvPolynomial_zero, mul_zero]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have h2 : (∑ z : Fin n,
        (addGadgetToSink C u hno G).nodePoly ⟨C.internalVerts + 1 + z.val, hd_lt (by omega)⟩ *
          ((addGadgetToSink C u hno G).label
            (⟨C.internalVerts + 1 + z.val, hd_lt (by omega)⟩,
              ⟨C.internalVerts + (n + 1), hd_lt (by omega)⟩)).toMvPolynomial) =
        ∑ z : Fin n,
          C.nodePoly u.castSucc *
            (G.nodePoly ⟨z.val + 1, by omega⟩ *
              (G.label (⟨z.val + 1, by omega⟩, ⟨n + 1, by omega⟩)).toMvPolynomial) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have heq_idx : (⟨C.internalVerts + 1 + z.val, hd_lt (by omega)⟩ :
          Fin ((addGadgetToSink C u hno G).internalVerts + 2)) =
          ⟨C.internalVerts + (z.val + 1), hd_lt (by omega)⟩ := Fin.ext (by dsimp; omega)
      rw [heq_idx, ih z.val z.isLt (Nat.lt_trans z.isLt hn), mul_assoc, label_addGadgetToSink,
        dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      exact congrArg _ (congrArg _ (congrArg _ (congrArg G.label
        (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))))))
    rw [h1, h2]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [mul_assoc]

private lemma toMvPolynomial_addGadgetToSink [CommSemiring F]
    (C : AlgebraicBranchingProgram F τ) (u : Fin (C.internalVerts + 1))
    (hno : (u.castSucc, C.sink) ∉ C.edges) (G : AlgebraicBranchingProgram F τ) :
    (addGadgetToSink C u hno G).toMvPolynomial =
      C.toMvPolynomial + C.nodePoly u.castSucc * G.toMvPolynomial := by
  have hd_lt {a : ℕ} (ha : a < C.internalVerts + G.internalVerts + 2) :
      a < (addGadgetToSink C u hno G).internalVerts + 2 := by dsimp [addGadgetToSink]; omega
  change (addGadgetToSink C u hno G).nodePoly (addGadgetToSink C u hno G).sink = _
  rw [(addGadgetToSink C u hno G).nodePoly_eq]
  have hsnk_ne : (addGadgetToSink C u hno G).sink.val ≠ 0 := by
    rw [val_sink]; dsimp [addGadgetToSink]; omega
  rw [ite_eq_right hsnk_ne]
  change (∑ x : Fin (C.internalVerts + G.internalVerts + 1),
      (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
        ((addGadgetToSink C u hno G).label
          (⟨x.val, hd_lt (by omega)⟩,
            ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) = _
  have hsplit : C.internalVerts + G.internalVerts + 1 =
      (C.internalVerts + 1) + G.internalVerts := by omega
  have hsum : (∑ x : Fin (C.internalVerts + G.internalVerts + 1),
      (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
        ((addGadgetToSink C u hno G).label
          (⟨x.val, hd_lt (by omega)⟩,
            ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) =
      (∑ x : Fin (C.internalVerts + 1),
        (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
          ((addGadgetToSink C u hno G).label
            (⟨x.val, hd_lt (by omega)⟩,
              ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) +
      (∑ w : Fin G.internalVerts,
        (addGadgetToSink C u hno G).nodePoly ⟨C.internalVerts + 1 + w.val, hd_lt (by omega)⟩ *
          ((addGadgetToSink C u hno G).label
            (⟨C.internalVerts + 1 + w.val, hd_lt (by omega)⟩,
              ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) := by
    rw [← Fin.sum_congr' _ hsplit.symm, Fin.sum_univ_add]
    congr 1
  rw [hsum]
  have hCu_zero : C.label (u.castSucc, C.sink) = 0 := C.label_zero_of_notMem _ hno
  have h1 : (∑ x : Fin (C.internalVerts + 1),
      (addGadgetToSink C u hno G).nodePoly ⟨x.val, hd_lt (by omega)⟩ *
        ((addGadgetToSink C u hno G).label
          (⟨x.val, hd_lt (by omega)⟩,
            ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) =
      C.toMvPolynomial +
        C.nodePoly u.castSucc *
          (G.nodePoly ⟨0, by omega⟩ * (G.label (0, G.sink)).toMvPolynomial) := by
    have hC_expand : C.toMvPolynomial = ∑ x : Fin (C.internalVerts + 1),
        C.nodePoly x.castSucc * (C.label (x.castSucc, C.sink)).toMvPolynomial := by
      change C.nodePoly ⟨C.internalVerts + 1, by omega⟩ = _
      rw [C.nodePoly_eq, ite_eq_right (by dsimp; omega)]; rfl
    have hg0 : G.nodePoly ⟨0, by omega⟩ = 1 := by rw [G.nodePoly_eq]; simp
    rw [hC_expand, hg0, one_mul, ← Finset.sum_erase_add _ _ (Finset.mem_univ u),
      ← Finset.sum_erase_add (s := Finset.univ)
        (f := fun x : Fin (C.internalVerts + 1) ↦ C.nodePoly x.castSucc *
          (C.label (x.castSucc, C.sink)).toMvPolynomial) (Finset.mem_univ u)]
    rw [hCu_zero, AffineForm.toMvPolynomial_zero, mul_zero, add_zero]
    congr 1
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hne : x.val ≠ u.val := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
      rw [nodePoly_addGadgetToSink_prefix C u hno G x, label_addGadgetToSink, dite_eq_left x.isLt,
        dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right hne]; rfl
    · rw [nodePoly_addGadgetToSink_prefix C u hno G u, label_addGadgetToSink, dite_eq_left u.isLt,
        dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]
  have h2 : (∑ w : Fin G.internalVerts,
      (addGadgetToSink C u hno G).nodePoly ⟨C.internalVerts + 1 + w.val, hd_lt (by omega)⟩ *
        ((addGadgetToSink C u hno G).label
          (⟨C.internalVerts + 1 + w.val, hd_lt (by omega)⟩,
            ⟨C.internalVerts + G.internalVerts + 1, hd_lt (by omega)⟩)).toMvPolynomial) =
      ∑ w : Fin G.internalVerts,
        C.nodePoly u.castSucc *
          (G.nodePoly ⟨w.val + 1, by omega⟩ *
            (G.label (⟨w.val + 1, by omega⟩, G.sink)).toMvPolynomial) := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have heq_idx : (⟨C.internalVerts + 1 + w.val, hd_lt (by omega)⟩ :
        Fin ((addGadgetToSink C u hno G).internalVerts + 2)) =
        ⟨C.internalVerts + (w.val + 1), hd_lt (by omega)⟩ := Fin.ext (by dsimp; omega)
    rw [heq_idx, nodePoly_addGadgetToSink_internal C u hno G w, mul_assoc, label_addGadgetToSink,
      dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]
    exact congrArg _ (congrArg _ (congrArg _ (congrArg G.label
      (Prod.ext (Fin.ext (by dsimp; omega)) rfl))))
  rw [h1, h2, add_assoc]
  congr 1
  have hg_tot : G.toMvPolynomial =
      G.nodePoly ⟨0, by omega⟩ * (G.label (0, G.sink)).toMvPolynomial +
        ∑ w : Fin G.internalVerts, G.nodePoly ⟨w.val + 1, by omega⟩ *
          (G.label (⟨w.val + 1, by omega⟩, G.sink)).toMvPolynomial := by
    change G.nodePoly ⟨G.internalVerts + 1, by omega⟩ = _
    rw [G.nodePoly_eq, ite_eq_right (by dsimp; omega), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]; rfl
  rw [hg_tot, mul_add, Finset.mul_sum]

/-! ### 2. Simultaneous Substitution into an `m`-Variate ABP -/

private noncomputable def affineSubstABP [Semiring F] {m : ℕ} (L : AffineForm F (Fin m))
    (Q : Fin m → AlgebraicBranchingProgram F τ) : AlgebraicBranchingProgram F τ :=
  (ofConst L.const).add (sumFin fun i : Fin m ↦ (Q i).smul (L.linear i))

private lemma edgeSize_affineSubstABP_le [Semiring F] {m M : ℕ} (hM1 : 1 ≤ M)
    (L : AffineForm F (Fin m)) {Q : Fin m → AlgebraicBranchingProgram F τ}
    (hQ : ∀ i, (Q i).edgeSize ≤ M) :
    (affineSubstABP L Q).edgeSize ≤ (m + 1) * M := by
  refine (edgeSize_add_le _ _).trans ?_
  have hc := (edgeSize_ofConst_le (σ := τ) L.const).trans hM1
  have hs := edgeSize_sumFin_le (fun i : Fin m ↦ (Q i).smul (L.linear i))
    (fun i ↦ (edgeSize_smul_le _ _).trans (hQ i))
  nlinarith

private lemma toMvPolynomial_affineSubstABP [CommSemiring F] {m : ℕ} (L : AffineForm F (Fin m))
    (Q : Fin m → AlgebraicBranchingProgram F τ) :
    (affineSubstABP L Q).toMvPolynomial =
      MvPolynomial.aeval (fun i ↦ (Q i).toMvPolynomial) L.toMvPolynomial := by
  simp only [affineSubstABP, toMvPolynomial_add, toMvPolynomial_ofConst, toMvPolynomial_sumFin,
    toMvPolynomial_smul]
  rw [L.aeval_toMvPolynomial, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

private structure SubstStage (F τ : Type*) [Zero F] (k : ℕ) where
  abp : AlgebraicBranchingProgram F τ
  vertIdx : Fin (k + 1) → Fin (abp.internalVerts + 2)
  injective_vertIdx : Function.Injective vertIdx

private structure RowResult (F τ : Type*) [Zero F] {k : ℕ}
    (C₀ : AlgebraicBranchingProgram F τ)
    (vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1)) (r : ℕ) where
  abp : AlgebraicBranchingProgram F τ
  hle : C₀.internalVerts ≤ abp.internalVerts
  hno : ∀ j : Fin (k + 1), r ≤ j.val →
    (⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt
      (Nat.le_succ_of_le (Nat.add_le_add_right hle 1))⟩, abp.sink) ∉ abp.edges

private noncomputable def attachRowSuccPos [Semiring F] {m k : ℕ}
    (B : AlgebraicBranchingProgram F (Fin m)) (hk : k + 1 < B.internalVerts + 2)
    (Q : Fin m → AlgebraicBranchingProgram F τ)
    (C₀ : AlgebraicBranchingProgram F τ)
    (vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1)) (hv_inj : Function.Injective vIdx)
    (r : ℕ) (hr : r + 1 ≤ k + 1) (prev : RowResult F τ C₀ vIdx r) :
    RowResult F τ C₀ vIdx (r + 1) :=
  let jr : Fin (k + 1) := ⟨r, hr⟩
  let u : Fin (prev.abp.internalVerts + 1) :=
    ⟨(vIdx jr).val, Nat.lt_of_lt_of_le (vIdx jr).isLt (Nat.add_le_add_right prev.hle 1)⟩
  let G := affineSubstABP (B.label (⟨r, Nat.lt_trans hr hk⟩, ⟨k + 1, hk⟩)) Q
  { abp := addGadgetToSink prev.abp u (prev.hno jr le_rfl) G
    hle := le_trans prev.hle (Nat.le_add_right _ _)
    hno := fun j hj ↦ by
      let vj : Fin (prev.abp.internalVerts + 1) :=
        ⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt (Nat.add_le_add_right prev.hle 1)⟩
      have hjne : vj ≠ u := fun heq ↦ by
        have hv_val : vj.val = u.val := congrArg Fin.val heq
        have hv_eq : vIdx j = vIdx jr := Fin.ext hv_val
        have : j.val = r := congrArg Fin.val (hv_inj hv_eq)
        omega
      exact notMem_addGadgetToSink_sink_of_ne prev.abp u vj hjne (prev.hno jr le_rfl)
        (prev.hno j (Nat.le_of_succ_le hj)) G }

private noncomputable def attachRow [Semiring F] {m k : ℕ}
    (B : AlgebraicBranchingProgram F (Fin m)) (hk : k + 1 < B.internalVerts + 2)
    (Q : Fin m → AlgebraicBranchingProgram F τ)
    (C₀ : AlgebraicBranchingProgram F τ)
    (vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1)) (hv_inj : Function.Injective vIdx)
    (hno₀ : ∀ j : Fin (k + 1), ((vIdx j).castSucc, C₀.sink) ∉ C₀.edges) :
    (r : ℕ) → (hr : r ≤ k + 1) → RowResult F τ C₀ vIdx r
  | 0, _ => ⟨C₀, le_rfl, fun j _ ↦ hno₀ j⟩
  | r + 1, hr =>
    let prev := attachRow B hk Q C₀ vIdx hv_inj hno₀ r (Nat.le_of_succ_le hr)
    if (⟨r, Nat.lt_trans hr hk⟩, ⟨k + 1, hk⟩) ∈ B.edges then
      attachRowSuccPos B hk Q C₀ vIdx hv_inj r hr prev
    else
      ⟨prev.abp, prev.hle, fun j hj ↦ prev.hno j (Nat.le_of_succ_le hj)⟩

private lemma attachRow_spec [CommSemiring F] {m k M : ℕ} (hM1 : 1 ≤ M)
    (B : AlgebraicBranchingProgram F (Fin m)) (hk : k + 1 < B.internalVerts + 2)
    (Q : Fin m → AlgebraicBranchingProgram F τ) (hQ : ∀ i, (Q i).edgeSize ≤ M)
    (C₀ : AlgebraicBranchingProgram F τ)
    (vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1)) (hv_inj : Function.Injective vIdx)
    (hno₀ : ∀ j : Fin (k + 1), ((vIdx j).castSucc, C₀.sink) ∉ C₀.edges) :
    ∀ (r : ℕ) (hr : r ≤ k + 1),
      let res := attachRow B hk Q C₀ vIdx hv_inj hno₀ r hr
      res.abp.edgeSize ≤ C₀.edgeSize +
        ((Finset.range r).filter fun u ↦
          ∃ hu : u < B.internalVerts + 2, (⟨u, hu⟩, ⟨k + 1, hk⟩) ∈ B.edges).card *
          ((m + 1) * M) ∧
      (∀ j : Fin (k + 1),
        res.abp.nodePoly ⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt
          (Nat.le_succ_of_le (Nat.add_le_add_right res.hle 1))⟩ =
          C₀.nodePoly (vIdx j).castSucc) ∧
      res.abp.toMvPolynomial = C₀.toMvPolynomial +
        ∑ u ∈ Finset.univ.filter (fun u : Fin (k + 1) ↦ u.val < r),
          C₀.nodePoly (vIdx u).castSucc *
            MvPolynomial.aeval (fun i ↦ (Q i).toMvPolynomial)
              (B.label (⟨u.val, Nat.lt_trans u.isLt hk⟩, ⟨k + 1, hk⟩)).toMvPolynomial
  | 0, _ => by
    refine ⟨by simp [attachRow], fun _ ↦ rfl, ?_⟩
    simp [attachRow]
  | r + 1, hr => by
    classical
    have ih := attachRow_spec hM1 B hk Q hQ C₀ vIdx hv_inj hno₀ r (Nat.le_of_succ_le hr)
    dsimp only [] at ih ⊢
    set prev := attachRow B hk Q C₀ vIdx hv_inj hno₀ r (Nat.le_of_succ_le hr)
    let jr : Fin (k + 1) := ⟨r, hr⟩
    have hfilt_split :
        (Finset.univ.filter fun u : Fin (k + 1) ↦ u.val < r + 1) =
          insert jr (Finset.univ.filter fun u : Fin (k + 1) ↦ u.val < r) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hu; by_cases hur : u.val = r
        · left; exact Fin.ext hur
        · right; omega
      · rintro (rfl | hu) <;> [exact Nat.lt_succ_self r; exact Nat.lt_succ_of_lt hu]
    have hjr_notMem : jr ∉ (Finset.univ.filter fun u : Fin (k + 1) ↦ u.val < r) := by
      simp [jr]
    by_cases hmem : (⟨r, Nat.lt_trans hr hk⟩, ⟨k + 1, hk⟩) ∈ B.edges
    · have hres : attachRow B hk Q C₀ vIdx hv_inj hno₀ (r + 1) hr =
          attachRowSuccPos B hk Q C₀ vIdx hv_inj r hr prev := by
        rw [attachRow]; exact ite_eq_left hmem
      rw [hres]; dsimp only [attachRowSuccPos]
      let u : Fin (prev.abp.internalVerts + 1) :=
        ⟨(vIdx jr).val, Nat.lt_of_lt_of_le (vIdx jr).isLt (Nat.add_le_add_right prev.hle 1)⟩
      let G := affineSubstABP (B.label (⟨r, Nat.lt_trans hr hk⟩, ⟨k + 1, hk⟩)) Q
      refine ⟨?_, fun j ↦ ?_, ?_⟩
      · have hedgeG : G.edgeSize ≤ (m + 1) * M := edgeSize_affineSubstABP_le hM1 _ hQ
        have hcard_succ :
            ((Finset.range (r + 1)).filter fun w ↦
              ∃ hw : w < B.internalVerts + 2, (⟨w, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges).card =
            ((Finset.range r).filter fun w ↦
              ∃ hw : w < B.internalVerts + 2, (⟨w, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          have hex : ∃ hw : r < B.internalVerts + 2, (⟨r, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges :=
            ⟨Nat.lt_trans hr hk, hmem⟩
          simp only [hex, ↓reduceIte]
          exact Finset.card_insert_of_notMem (by simp)
        rw [hcard_succ, Nat.succ_mul]
        have hih1 : prev.abp.edgeSize ≤ _ := ih.1
        exact (edgeSize_addGadgetToSink_le prev.abp u _ G).trans (by omega)
      · let kj : Fin (prev.abp.internalVerts + 1) :=
          ⟨(vIdx j).val, Nat.lt_of_lt_of_le (vIdx j).isLt (Nat.add_le_add_right prev.hle 1)⟩
        exact (nodePoly_addGadgetToSink_prefix prev.abp u _ G kj).trans (ih.2.1 j)
      · rw [toMvPolynomial_addGadgetToSink, ih.2.2, hfilt_split,
          Finset.sum_insert hjr_notMem, ← add_assoc, add_right_comm C₀.toMvPolynomial]
        congr 2
        have hu_eq : prev.abp.nodePoly u.castSucc = C₀.nodePoly (vIdx jr).castSucc := ih.2.1 jr
        rw [hu_eq, toMvPolynomial_affineSubstABP]
    · have hres : attachRow B hk Q C₀ vIdx hv_inj hno₀ (r + 1) hr =
          ⟨prev.abp, prev.hle, fun j hj ↦ prev.hno j (Nat.le_of_succ_le hj)⟩ := by
        rw [attachRow]; exact ite_eq_right hmem
      rw [hres]; dsimp only []
      refine ⟨?_, ih.2.1, ?_⟩
      · have hcard_eq :
            ((Finset.range (r + 1)).filter fun w ↦
              ∃ hw : w < B.internalVerts + 2, (⟨w, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges).card =
            ((Finset.range r).filter fun w ↦
              ∃ hw : w < B.internalVerts + 2, (⟨w, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges).card := by
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnex : ¬ ∃ hw : r < B.internalVerts + 2, (⟨r, hw⟩, ⟨k + 1, hk⟩) ∈ B.edges := by
            rintro ⟨_, hm⟩; exact hmem hm
          simp [hnex]
        rw [hcard_eq]; exact ih.1
      · rw [ih.2.2, hfilt_split, Finset.sum_insert hjr_notMem]
        have hzero : (B.label (⟨r, Nat.lt_trans hr hk⟩, ⟨k + 1, hk⟩)) = 0 :=
          B.label_zero_of_notMem _ hmem
        simp [jr, hzero]

private def mkSubstStageSucc [Zero F] {k : ℕ}
    (C₀ : AlgebraicBranchingProgram F τ)
    (vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1)) (hv_inj : Function.Injective vIdx)
    (res : RowResult F τ C₀ vIdx (k + 1)) : SubstStage F τ (k + 1) where
  abp := res.abp
  vertIdx := Fin.lastCases res.abp.sink fun j ↦
    ⟨(vIdx j).val, by have := (vIdx j).isLt; have := res.hle; omega⟩
  injective_vertIdx i₁ i₂ := by
    refine Fin.lastCases ?_ (fun j₁ ↦ ?_) i₁ <;> refine Fin.lastCases ?_ (fun j₂ ↦ ?_) i₂ <;>
      intro heq
    · rfl
    · dsimp only [] at heq; rw [Fin.lastCases_last, Fin.lastCases_castSucc] at heq
      have hv := congrArg Fin.val heq
      rw [val_sink] at hv; dsimp only [] at hv
      have hjlt : (vIdx j₂).val < C₀.internalVerts + 1 := (vIdx j₂).isLt
      have := res.hle; omega
    · dsimp only [] at heq; rw [Fin.lastCases_castSucc, Fin.lastCases_last] at heq
      have hv := congrArg Fin.val heq
      rw [val_sink] at hv; dsimp only [] at hv
      have hjlt : (vIdx j₁).val < C₀.internalVerts + 1 := (vIdx j₁).isLt
      have := res.hle; omega
    · dsimp only [] at heq; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at heq
      have hv := congrArg Fin.val heq
      exact congrArg Fin.castSucc (hv_inj (Fin.ext hv))

private noncomputable def substStage [Semiring F] {m : ℕ}
    (B : AlgebraicBranchingProgram F (Fin m)) (Q : Fin m → AlgebraicBranchingProgram F τ) :
    (k : ℕ) → k ≤ B.internalVerts + 1 → SubstStage F τ k
  | 0, _ =>
    { abp := zero
      vertIdx := fun _ ↦ 0
      injective_vertIdx := fun _ _ _ ↦ Fin.ext (by omega) }
  | k + 1, hk =>
    let prev := substStage B Q k (Nat.le_of_succ_le hk)
    let C₀ := pushEmptySink prev.abp
    have hle_v : ∀ j : Fin (k + 1), (prev.vertIdx j).val < C₀.internalVerts + 1 := fun j ↦ by
      dsimp [C₀, pushEmptySink]
      have hj := (prev.vertIdx j).isLt; omega
    let vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1) := fun j ↦ ⟨(prev.vertIdx j).val, hle_v j⟩
    have hv_inj : Function.Injective vIdx := fun j₁ j₂ h ↦
      prev.injective_vertIdx (Fin.ext (congrArg Fin.val h))
    mkSubstStageSucc C₀ vIdx hv_inj (attachRow B (Nat.lt_succ_of_le hk) Q C₀ vIdx hv_inj
      (fun j ↦ notMem_edges_pushEmptySink_sink prev.abp (prev.vertIdx j)) (k + 1) le_rfl)

/-- Substitutes `Q : Fin m → AlgebraicBranchingProgram F τ` simultaneously for the `m` variables of
`B`. -/
noncomputable def subst [Semiring F] {m : ℕ} (B : AlgebraicBranchingProgram F (Fin m))
    (Q : Fin m → AlgebraicBranchingProgram F τ) : AlgebraicBranchingProgram F τ :=
  (substStage B Q (B.internalVerts + 1) le_rfl).abp

private lemma substStage_spec [CommSemiring F] {m M : ℕ} (hM1 : 1 ≤ M)
    (B : AlgebraicBranchingProgram F (Fin m))
    (Q : Fin m → AlgebraicBranchingProgram F τ) (hQ : ∀ i, (Q i).edgeSize ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ B.internalVerts + 1),
      let st := substStage B Q k hk
      st.abp.edgeSize ≤
        (B.edges.filter fun e ↦ e.2.val ≤ k).card * ((m + 1) * M) ∧
      ∀ j : Fin (k + 1),
        st.abp.nodePoly (st.vertIdx j) =
          MvPolynomial.aeval (fun i ↦ (Q i).toMvPolynomial)
            (B.nodePoly ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.succ_le_succ hk)⟩)
  | 0, _ => by
    refine ⟨by simp [substStage], fun j ↦ ?_⟩
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    dsimp [substStage]
    rw [(zero : AlgebraicBranchingProgram F τ).nodePoly_eq, B.nodePoly_eq]; simp
  | k + 1, hk => by
    classical
    have ih := substStage_spec hM1 B Q hQ k (Nat.le_of_succ_le hk)
    dsimp only [substStage, mkSubstStageSucc]
    set prev := substStage B Q k (Nat.le_of_succ_le hk)
    let C₀ := pushEmptySink prev.abp
    let vIdx : Fin (k + 1) → Fin (C₀.internalVerts + 1) :=
      fun j ↦ ⟨(prev.vertIdx j).val, by
        dsimp [C₀, pushEmptySink]; have hj := (prev.vertIdx j).isLt; omega⟩
    have hv_inj : Function.Injective vIdx := fun j₁ j₂ h ↦
      prev.injective_vertIdx (Fin.ext (congrArg Fin.val h))
    have hk' : k + 1 < B.internalVerts + 2 := Nat.lt_succ_of_le hk
    have hrow := attachRow_spec hM1 B hk' Q hQ C₀ vIdx hv_inj
      (fun j ↦ notMem_edges_pushEmptySink_sink prev.abp (prev.vertIdx j)) (k + 1) le_rfl
    set res := attachRow B hk' Q C₀ vIdx hv_inj
      (fun j ↦ notMem_edges_pushEmptySink_sink prev.abp (prev.vertIdx j)) (k + 1) le_rfl
    constructor
    · have hC₀_size : C₀.edgeSize = prev.abp.edgeSize := edgeSize_pushEmptySink prev.abp
      have hcard_bij :
          ((Finset.range (k + 1)).filter fun u ↦
            ∃ hu : u < B.internalVerts + 2, (⟨u, hu⟩, ⟨k + 1, hk'⟩) ∈ B.edges).card =
          (B.edges.filter fun e ↦ e.2.val = k + 1).card := by
        refine Finset.card_bij
          (fun u hu ↦ (⟨u, Nat.lt_trans (Finset.mem_range.mp (Finset.mem_filter.mp hu).1) hk'⟩,
            ⟨k + 1, hk'⟩))
          (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun e he ↦ ?_)
        · rcases (Finset.mem_filter.mp hu).2 with ⟨_, hm⟩
          exact Finset.mem_filter.mpr ⟨hm, rfl⟩
        · exact congrArg (fun p ↦ p.1.val) h
        · rcases Finset.mem_filter.mp he with ⟨hm, he2⟩
          have hlt : e.1.val < k + 1 := he2 ▸ (B.isForward e hm)
          have he_eq : (⟨e.1.val, Nat.lt_trans hlt hk'⟩, ⟨k + 1, hk'⟩) = e :=
            Prod.ext (Fin.ext rfl) (Fin.ext he2.symm)
          exact ⟨e.1.val, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr hlt, e.1.isLt, he_eq.symm ▸ hm⟩, he_eq⟩
      have hpart :
          (B.edges.filter fun e ↦ e.2.val ≤ k).card +
            (B.edges.filter fun e ↦ e.2.val = k + 1).card =
          (B.edges.filter fun e ↦ e.2.val ≤ k + 1).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext e; by_cases hm : e ∈ B.edges <;> simp [hm]; omega
        · rw [Finset.disjoint_left]; intro e h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
      calc
        res.abp.edgeSize
          ≤ prev.abp.edgeSize + (B.edges.filter fun e ↦ e.2.val = k + 1).card * ((m + 1) * M) := by
              rw [← hC₀_size, ← hcard_bij]; exact hrow.1
        _ ≤ (B.edges.filter fun e ↦ e.2.val ≤ k).card * ((m + 1) * M) +
              (B.edges.filter fun e ↦ e.2.val = k + 1).card * ((m + 1) * M) :=
              Nat.add_le_add_right ih.1 _
        _ = (B.edges.filter fun e ↦ e.2.val ≤ k + 1).card * ((m + 1) * M) := by
              rw [← add_mul, hpart]
    · intro j
      refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · rw [Fin.lastCases_last]; simp only [Fin.val_last]
        change res.abp.toMvPolynomial = _
        rw [hrow.2.2, toMvPolynomial_pushEmptySink, zero_add]
        have hfilt_univ :
            (Finset.univ.filter fun u : Fin (k + 1) ↦ u.val < k + 1) = Finset.univ :=
          Finset.filter_true_of_mem fun u _ ↦ u.isLt
        rw [hfilt_univ]
        have hrhs : B.nodePoly ⟨k + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
            (Nat.succ_le_succ hk)⟩ =
            ∑ u : Fin (k + 1), B.nodePoly ⟨u.val, Nat.lt_trans u.isLt hk'⟩ *
              (B.label (⟨u.val, Nat.lt_trans u.isLt hk'⟩, ⟨k + 1, hk'⟩)).toMvPolynomial := by
          rw [B.nodePoly_eq, ite_eq_right (by dsimp; omega)]
        rw [hrhs, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hcast : (vIdx u).castSucc = (prev.vertIdx u).castSucc := rfl
        rw [map_mul, hcast, nodePoly_pushEmptySink_castSucc prev.abp (prev.vertIdx u), ih.2 u]
      · rw [Fin.lastCases_castSucc]; simp only [Fin.val_castSucc]
        have hcast : (vIdx j₀).castSucc = (prev.vertIdx j₀).castSucc := rfl
        rw [hrow.2.1 j₀, hcast, nodePoly_pushEmptySink_castSucc prev.abp (prev.vertIdx j₀)]
        exact ih.2 j₀

/-- Substituting `m` ABPs `Q i` of edge size `≤ M` (`1 ≤ M`) into `B` uses at most
`B.edgeSize * ((m + 1) * M)` edges. -/
theorem edgeSize_subst_le [CommSemiring F] {m M : ℕ} (hM1 : 1 ≤ M)
    (B : AlgebraicBranchingProgram F (Fin m))
    {Q : Fin m → AlgebraicBranchingProgram F τ} (hQ : ∀ i, (Q i).edgeSize ≤ M) :
    (B.subst Q).edgeSize ≤ B.edgeSize * ((m + 1) * M) := by
  have h := (substStage_spec hM1 B Q hQ (B.internalVerts + 1) le_rfl).1
  have hall : (B.edges.filter fun e ↦ e.2.val ≤ B.internalVerts + 1) = B.edges :=
    Finset.filter_true_of_mem fun e _ ↦ Nat.le_of_lt_succ e.2.isLt
  rw [hall] at h
  exact h

/-- Polynomial semantics of `B.subst Q` equals `MvPolynomial.aeval` along `Q`. -/
@[simp, grind =] theorem toMvPolynomial_subst [CommSemiring F] {m : ℕ}
    (B : AlgebraicBranchingProgram F (Fin m))
    (Q : Fin m → AlgebraicBranchingProgram F τ) :
    (B.subst Q).toMvPolynomial =
      MvPolynomial.aeval (fun i ↦ (Q i).toMvPolynomial) B.toMvPolynomial := by
  let st := substStage B Q (B.internalVerts + 1) le_rfl
  have h := (substStage_spec (M := Finset.univ.sup (fun i ↦ (Q i).edgeSize) + 1) (by omega)
    B Q (fun i ↦ (Finset.le_sup (f := fun i ↦ (Q i).edgeSize) (Finset.mem_univ i)).trans
      (Nat.le_succ _)) (B.internalVerts + 1) le_rfl).2 (Fin.last (B.internalVerts + 1))
  have hsink : st.vertIdx (Fin.last (B.internalVerts + 1)) = st.abp.sink := by
    dsimp only [st, substStage, mkSubstStageSucc]; exact Fin.lastCases_last
  change st.abp.nodePoly st.abp.sink = _
  rw [← hsink]; exact h

/-! ### 3. Horner, Monomial, Sparse, and Multivariate Horner ABP Synthesis -/

/-- Univariate Horner ABP synthesized via `AlgebraicFormula.horner`. -/
noncomputable def horner [CommSemiring F] (p : Polynomial F) (x : σ) :
    AlgebraicBranchingProgram F σ :=
  ofFormula (AlgebraicFormula.horner p x)

/-- `horner p x` uses at most `2 * p.natDegree + 1` edges. -/
theorem edgeSize_horner_le [CommSemiring F] (p : Polynomial F) (x : σ) :
    (horner p x).edgeSize ≤ 2 * p.natDegree + 1 :=
  (edgeSize_ofFormula_le _).trans (AlgebraicFormula.leafSize_horner_le p x)

@[simp, grind =] theorem toMvPolynomial_horner [CommSemiring F] (p : Polynomial F) (x : σ) :
    (horner p x).toMvPolynomial = Polynomial.aeval (MvPolynomial.X x) p := by
  simp [horner]

/-- Single-monomial ABP synthesized via `AlgebraicFormula.monomial`. -/
noncomputable def monomial [CommSemiring F] {k : ℕ} (c : F) (e : Fin k → ℕ) :
    AlgebraicBranchingProgram F (Fin k) :=
  ofFormula (AlgebraicFormula.monomial c e)

/-- `monomial c e` uses at most `(∑ j, e j) + 1` edges. -/
theorem edgeSize_monomial_le [CommSemiring F] {k : ℕ} (c : F) (e : Fin k → ℕ) :
    (monomial c e).edgeSize ≤ (∑ j : Fin k, e j) + 1 :=
  (edgeSize_ofFormula_le _).trans (AlgebraicFormula.leafSize_monomial_le c e)

@[simp, grind =] theorem toMvPolynomial_monomial [CommSemiring F] {k : ℕ} (c : F)
    (e : Fin k → ℕ) :
    (monomial c e).toMvPolynomial = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) c := by
  simp [monomial]

/-- Sparse sum-of-monomials ABP synthesized via `AlgebraicFormula.sparse`. -/
noncomputable def sparse [CommSemiring F] {k : ℕ} (S : Finset (Fin k → ℕ))
    (P : MvPolynomial (Fin k) F) : AlgebraicBranchingProgram F (Fin k) :=
  ofFormula (AlgebraicFormula.sparse S P)

/-- `sparse S P` uses at most `max 1 S.card * (d + 1)` edges when every `e ∈ S` has sum `≤ d`. -/
theorem edgeSize_sparse_le [CommSemiring F] {k d : ℕ} (S : Finset (Fin k → ℕ))
    (P : MvPolynomial (Fin k) F) (hd : ∀ e ∈ S, (∑ j, e j) ≤ d) :
    (sparse S P).edgeSize ≤ max 1 S.card * (d + 1) :=
  (edgeSize_ofFormula_le _).trans (AlgebraicFormula.leafSize_sparse_le S P hd)

/-- Correctness of `sparse S P` whenever `S` covers `P.support`. -/
theorem toMvPolynomial_sparse [CommSemiring F] {k : ℕ} (S : Finset (Fin k → ℕ))
    (P : MvPolynomial (Fin k) F) (hS : ∀ m ∈ P.support, (m : Fin k → ℕ) ∈ S) :
    (sparse S P).toMvPolynomial = P := by
  rw [sparse, toMvPolynomial_ofFormula, AlgebraicFormula.toMvPolynomial_sparse S P hS]

/-- Multivariate Horner ABP synthesized via `AlgebraicFormula.mvHorner`. -/
noncomputable def mvHorner [CommSemiring F] (m d : ℕ) (P : MvPolynomial (Fin m) F) :
    AlgebraicBranchingProgram F (Fin m) :=
  ofFormula (AlgebraicFormula.mvHorner m d P)

/-- `mvHorner m d P` uses at most `1` edge if `m = 0` and `2 * d ^ m - 1` edges otherwise. -/
theorem edgeSize_mvHorner_le [CommSemiring F] {m d : ℕ} (hd : 1 ≤ d)
    (P : MvPolynomial (Fin m) F) :
    (mvHorner m d P).edgeSize ≤ if m = 0 then 1 else 2 * d ^ m - 1 :=
  (edgeSize_ofFormula_le _).trans (AlgebraicFormula.leafSize_mvHorner_le m d hd P)

/-- Correctness of `mvHorner m d P` whenever `1 ≤ d` and `∀ j, P.degreeOf j < d`. -/
theorem toMvPolynomial_mvHorner [CommSemiring F] {m d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin m) F} (hdeg : ∀ j : Fin m, P.degreeOf j < d) :
    (mvHorner m d P).toMvPolynomial = P := by
  rw [mvHorner, toMvPolynomial_ofFormula, AlgebraicFormula.toMvPolynomial_mvHorner m d hd P hdeg]

end SubstitutionAndSynthesis

end AlgebraicBranchingProgram

/-! ### 4. Bounded-Degree, Bounded-Size ABP Complexity Class -/

/-- Predicate asserting that `P : MvPolynomial (Fin n) F` has total degree at most `d` and is
computed by an algebraic branching program of edge size at most `s`. -/
@[expose]
def InABPClass (F : Type*) [CommSemiring F] (n d s : ℕ) (P : MvPolynomial (Fin n) F) : Prop :=
  P.totalDegree ≤ d ∧
    ∃ B : AlgebraicBranchingProgram F (Fin n), B.edgeSize ≤ s ∧ B.toMvPolynomial = P

/-- Characterization of membership in `InABPClass`. -/
@[grind =]
theorem inABPClass_iff {F : Type*} [CommSemiring F] {n d s : ℕ} {P : MvPolynomial (Fin n) F} :
    InABPClass F n d s P ↔
      P.totalDegree ≤ d ∧
        ∃ B : AlgebraicBranchingProgram F (Fin n), B.edgeSize ≤ s ∧ B.toMvPolynomial = P :=
  Iff.rfl

namespace InABPClass

variable {F : Type*} [CommSemiring F]

/-- Every polynomial in `InFormulaClass F n d s` also lies in `InABPClass F n d s`. -/
theorem of_inFormulaClass {n d s : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InFormulaClass F n d s P) : InABPClass F n d s P := by
  rcases h with ⟨hd, φ, hs, rfl⟩
  exact ⟨hd, AlgebraicBranchingProgram.ofFormula φ,
    (AlgebraicBranchingProgram.edgeSize_ofFormula_le φ).trans hs,
    AlgebraicBranchingProgram.toMvPolynomial_ofFormula φ⟩

/-- Upward monotonicity of `InABPClass` in degree and edge-size bounds. -/
theorem mono {n d₁ d₂ s₁ s₂ : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InABPClass F n d₁ s₁ P) (hd : d₁ ≤ d₂) (hs : s₁ ≤ s₂) :
    InABPClass F n d₂ s₂ P :=
  ⟨h.1.trans hd, let ⟨B, hBs, hBP⟩ := h.2; ⟨B, hBs.trans hs, hBP⟩⟩

/-- Closure of `InABPClass` under variable renaming `f : Fin m → Fin n`. -/
theorem rename {m n d s : ℕ} (f : Fin m → Fin n) {P : MvPolynomial (Fin m) F}
    (h : InABPClass F m d s P) : InABPClass F n d s (MvPolynomial.rename f P) := by
  rcases h with ⟨hd, B, hs, rfl⟩
  exact ⟨(MvPolynomial.totalDegree_rename_le f _).trans hd, B.rename f,
    (B.edgeSize_rename_le f).trans hs, B.toMvPolynomial_rename f⟩

/-- Closure of `InABPClass` under scalar multiplication without increasing `edgeSize`. -/
theorem smul {n d s : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InABPClass F n d s P) (c : F) : InABPClass F n d s (c • P) := by
  rcases h with ⟨hd, B, hs, rfl⟩
  exact ⟨(MvPolynomial.totalDegree_smul_le c _).trans hd, B.smul c,
    (B.edgeSize_smul_le c).trans hs, by simp [MvPolynomial.smul_eq_C_mul]⟩

/-- Closure of `InABPClass` under arbitrary `k`-fold sums. -/
theorem sumFin {n k d s : ℕ} {P : Fin k → MvPolynomial (Fin n) F}
    (hP : ∀ i, InABPClass F n d s (P i)) :
    InABPClass F n d (k * s) (∑ i : Fin k, P i) := by
  classical
  choose B hB using fun i ↦ (hP i).2
  refine ⟨MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ (hP i).1,
    AlgebraicBranchingProgram.sumFin B,
    AlgebraicBranchingProgram.edgeSize_sumFin_le B (fun i ↦ (hB i).1), ?_⟩
  simp [AlgebraicBranchingProgram.toMvPolynomial_sumFin, fun i ↦ (hB i).2]

/-- Closure of `InABPClass` under partial constant evaluation `a : Fin n → Option F`. -/
theorem partialEval {n d s : ℕ} {P : MvPolynomial (Fin n) F}
    (h : InABPClass F n d s P) (a : Fin n → Option F) :
    InABPClass F n d s
      (MvPolynomial.aeval
        (fun x ↦ match a x with | none => MvPolynomial.X x | some c => MvPolynomial.C c) P) := by
  rcases h with ⟨hd, B, hs, rfl⟩
  have hbind : (MvPolynomial.aeval
      (fun x ↦ match a x with | none => MvPolynomial.X x | some c => MvPolynomial.C c)
      B.toMvPolynomial).totalDegree ≤ d := by
    rw [MvPolynomial.aeval_eq_bind₁]
    refine (MvPolynomial.totalDegree_bind₁_le (D := 1) (fun x ↦ ?_) _).trans (by simpa using hd)
    cases a x with
    | none => rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    | some _ => simp
  exact ⟨hbind, B.partialEval a, (B.edgeSize_partialEval_le a).trans hs,
    B.toMvPolynomial_partialEval a⟩

/-- Closure of `InABPClass` under simultaneous substitution `MvPolynomial.aeval g P`. -/
theorem subst {m n d₁ d₂ s₁ s₂ : ℕ} {P : MvPolynomial (Fin m) F}
    {g : Fin m → MvPolynomial (Fin n) F} (hP : InABPClass F m d₁ s₁ P) (hs₂ : 1 ≤ s₂)
    (hg : ∀ i, InABPClass F n d₂ s₂ (g i)) :
    InABPClass F n (d₁ * d₂) (s₁ * ((m + 1) * s₂)) (MvPolynomial.aeval g P) := by
  classical
  rcases hP with ⟨hd, B, hs, rfl⟩
  choose Q hQ using fun i ↦ (hg i).2
  have hbind : (MvPolynomial.aeval g B.toMvPolynomial).totalDegree ≤ d₁ * d₂ := by
    rw [MvPolynomial.aeval_eq_bind₁]
    exact (MvPolynomial.totalDegree_bind₁_le (fun i ↦ (hg i).1) _).trans
      (Nat.mul_le_mul_right d₂ hd)
  refine ⟨hbind, B.subst Q,
    (B.edgeSize_subst_le hs₂ (fun i ↦ (hQ i).1)).trans (Nat.mul_le_mul_right _ hs), ?_⟩
  rw [B.toMvPolynomial_subst Q]; congr 2; funext i; exact (hQ i).2

end InABPClass

/-- Every constant polynomial `MvPolynomial.C c` belongs to `InABPClass F n 0 1`. -/
theorem inABPClass_C {F : Type*} [CommSemiring F] (n : ℕ) (c : F) :
    InABPClass F n 0 1 (MvPolynomial.C c) :=
  InABPClass.of_inFormulaClass (inFormulaClass_C n c)

/-- The zero polynomial belongs to `InABPClass F n 0 0`. -/
theorem inABPClass_zero {F : Type*} [CommSemiring F] (n : ℕ) :
    InABPClass F n 0 0 (0 : MvPolynomial (Fin n) F) :=
  ⟨by simp, .zero, le_rfl, AlgebraicBranchingProgram.toMvPolynomial_zero⟩

/-- The constant polynomial `1` belongs to `InABPClass F n 0 1`. -/
theorem inABPClass_one {F : Type*} [CommSemiring F] (n : ℕ) :
    InABPClass F n 0 1 (1 : MvPolynomial (Fin n) F) :=
  InABPClass.of_inFormulaClass (inFormulaClass_one n)

/-- Every variable `MvPolynomial.X i` belongs to `InABPClass F n 1 1`. -/
theorem inABPClass_X {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) :
    InABPClass F n 1 1 (MvPolynomial.X i) :=
  InABPClass.of_inFormulaClass (inFormulaClass_X i)

end PaperLib

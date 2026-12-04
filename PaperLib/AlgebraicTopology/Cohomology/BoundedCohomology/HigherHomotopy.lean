module

public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.SimplicialGroup.Fibration

import Mathlib.Algebra.BigOperators.Fin

/-!
# Higher Homotopy Groups of Kan Complexes and Simplicial Eilenberg–MacLane Fibrations

This file develops the simplicial homotopy-theoretic prerequisites needed for Whitehead tower
arguments in bounded cohomology:

1. **Abelianness and direction independence of `π_d(X, x)` for `d ≥ 2`**:
   For a Kan complex `X`, a vertex `x : X _⦋0⦌`, and `m : ℕ`, the higher homotopy group
   `SSet.KanComplex.π (m + 2) X x` is commutative (`pi_mul_comm`), with additive wrapper
   `HigherPi m X x` carrying a canonical `AddCommGroup` instance, and for every direction
   `i : Fin (m + 2)` the relation `Nonempty (SSet.PtSimplex.MulStruct p q pq i)` holds if and
   only if `π.mk p * π.mk q = π.mk pq` (`mul_mk_eq_iff_of_fin`).
2. **Alternating face-sum identity**:
   If `w : Δ[m + 3] ⟶ X` is a simplex whose every face `stdSimplex.δ j ≫ w` is a pointed
   `(m + 2)`-simplex `p j`, then
   `∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) • (HigherPi.mk (π.mk (p j)) : HigherPi m X x) = 0`
   (`alternatingFaceSum_pi_eq_zero`).
3. **Simplicial Eilenberg–MacLane path fibration**:
   For an additive abelian group `A` and `k : ℕ`, we construct the normalized simplicial abelian
   groups `pathEM A k` (normalized `k`-cochains on `Δ[•]`) and `emSpace A k` (normalized
   `(k + 1)`-cocycles on `Δ[•]`, a model of `K(A, k + 1)`), together with the coboundary
   morphism `emCoboundary A k : pathEM A k ⟶ emSpace A k`, which is degreewise surjective via the
   cone homotopy at vertex `0` and therefore a Kan fibration.

## References

* J. P. May, *Simplicial Objects in Algebraic Topology*, University of Chicago Press, 1967,
  Chapter I, §3–§4, and Chapter V, §23.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter I, §7, and Chapter III, §2.
-/

public section
noncomputable section

open CategoryTheory Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace PaperLib.BoundedCohomology

/-! ### Four-Face Pointed Configurations (`Quad`) and Commutativity of `π_{m+2}` -/

section HigherPi

variable {X : SSet.{u}} {m : ℕ} {x : X _⦋0⦌}

/-- A `(m + 3)`-simplex whose four consecutive faces at positions `i, i + 1, i + 2, i + 3` are
given pointed `(m + 2)`-simplices `a₀, a₁, a₂, a₃`, and whose remaining faces are constant at
`x`. -/
private structure Quad (a₀ a₁ a₂ a₃ : X.PtSimplex (m + 2) x) (i : Fin (m + 1)) where
  map : (Δ[m + 3] : SSet.{u}) ⟶ X
  δ₀ : SSet.stdSimplex.δ i.castSucc.castSucc.castSucc ≫ map = a₀.map
  δ₁ : SSet.stdSimplex.δ i.castSucc.castSucc.succ ≫ map = a₁.map
  δ₂ : SSet.stdSimplex.δ i.castSucc.succ.succ ≫ map = a₂.map
  δ₃ : SSet.stdSimplex.δ i.succ.succ.succ ≫ map = a₃.map
  δ_lt (j : Fin (m + 4)) (hj : j < i.castSucc.castSucc.castSucc) :
    SSet.stdSimplex.δ j ≫ map = SSet.const x
  δ_gt (j : Fin (m + 4)) (hj : i.succ.succ.succ < j) :
    SSet.stdSimplex.δ j ≫ map = SSet.const x

namespace Quad

private def ofMulStructCastSucc {p q pq : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : SSet.PtSimplex.MulStruct p q pq i.castSucc) :
    Quad q pq p .const i where
  map := h.map
  δ₀ := h.δ_castSucc_castSucc_map
  δ₁ := h.δ_succ_castSucc_map
  δ₂ := h.δ_succ_succ_map
  δ₃ := h.δ_map_of_gt _ (by grind)
  δ_lt j hj := h.δ_map_of_lt j hj
  δ_gt j hj := h.δ_map_of_gt j (lt_trans (by grind) hj)

private def toMulStructCastSucc {p q pq : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : Quad q pq p .const i) :
    SSet.PtSimplex.MulStruct p q pq i.castSucc where
  map := h.map
  δ_castSucc_castSucc_map := h.δ₀
  δ_succ_castSucc_map := h.δ₁
  δ_succ_succ_map := h.δ₂
  δ_map_of_lt j hj := h.δ_lt j hj
  δ_map_of_gt j hj := by
    rcases (show i.succ.succ.succ ≤ j by grind).eq_or_lt with rfl | hgt
    · exact h.δ₃
    · exact h.δ_gt j hgt

private def ofMulStructSucc {p q pq : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : SSet.PtSimplex.MulStruct p q pq i.succ) :
    Quad .const q pq p i where
  map := h.map
  δ₀ := h.δ_map_of_lt _ (by grind)
  δ₁ := by simpa [Fin.castSucc_succ] using h.δ_castSucc_castSucc_map
  δ₂ := by simpa [Fin.castSucc_succ] using h.δ_succ_castSucc_map
  δ₃ := h.δ_succ_succ_map
  δ_lt j hj := h.δ_map_of_lt j (lt_trans hj (by grind))
  δ_gt j hj := h.δ_map_of_gt j hj

private def ofRelStruct01 {a b : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : SSet.PtSimplex.RelStruct a b i.castSucc.castSucc) :
    Quad a b .const .const i :=
  ofMulStructCastSucc (SSet.PtSimplex.relStructCastSuccEquivMulStruct h)

private def toRelStruct01 {a b : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : Quad a b .const .const i) :
    SSet.PtSimplex.RelStruct a b i.castSucc.castSucc :=
  SSet.PtSimplex.relStructCastSuccEquivMulStruct.symm (toMulStructCastSucc h)

private def ofRelStruct12 {a b : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : SSet.PtSimplex.RelStruct a b i.castSucc.succ) :
    Quad .const a b .const i where
  map := h.map
  δ₀ := h.δ_map_of_lt _ (by grind)
  δ₁ := h.δ_castSucc_map
  δ₂ := h.δ_succ_map
  δ₃ := h.δ_map_of_gt _ (by grind)
  δ_lt j hj := h.δ_map_of_lt j (lt_trans hj (by grind))
  δ_gt j hj := h.δ_map_of_gt j (lt_trans (by grind) hj)

private def ofRelStruct23 {a b : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (h : SSet.PtSimplex.RelStruct a b i.succ.succ) :
    Quad .const .const a b i where
  map := h.map
  δ₀ := h.δ_map_of_lt _ (by grind)
  δ₁ := h.δ_map_of_lt _ (by grind)
  δ₂ := by simpa [Fin.castSucc_succ] using h.δ_castSucc_map
  δ₃ := h.δ_succ_map
  δ_lt j hj := h.δ_map_of_lt j (lt_trans hj (by grind))
  δ_gt j hj := h.δ_map_of_gt j hj

/-- Uniform accessor for the faces of a `Quad`. -/
private lemma δ_eq_of_val {a₀ a₁ a₂ a₃ : X.PtSimplex (m + 2) x} {i : Fin (m + 1)}
    (Q : Quad a₀ a₁ a₂ a₃ i) (j : Fin (m + 4)) :
    SSet.stdSimplex.δ j ≫ Q.map =
      if j.val = i.val then a₀.map
      else if j.val = i.val + 1 then a₁.map
      else if j.val = i.val + 2 then a₂.map
      else if j.val = i.val + 3 then a₃.map
      else SSet.const x := by
  by_cases h0 : j.val = i.val
  · rw [ite_eq_left h0]
    have hj : j = i.castSucc.castSucc.castSucc := Fin.ext h0
    subst hj; exact Q.δ₀
  · rw [ite_eq_right h0]
    by_cases h1 : j.val = i.val + 1
    · rw [ite_eq_left h1]
      have hj : j = i.castSucc.castSucc.succ := Fin.ext h1
      subst hj; exact Q.δ₁
    · rw [ite_eq_right h1]
      by_cases h2 : j.val = i.val + 2
      · rw [ite_eq_left h2]
        have hj : j = i.castSucc.succ.succ := Fin.ext h2
        subst hj; exact Q.δ₂
      · rw [ite_eq_right h2]
        by_cases h3 : j.val = i.val + 3
        · rw [ite_eq_left h3]
          have hj : j = i.succ.succ.succ := Fin.ext h3
          subst hj; exact Q.δ₃
        · rw [ite_eq_right h3]
          by_cases hlt : j < i.castSucc.castSucc.castSucc
          · exact Q.δ_lt j hlt
          · exact Q.δ_gt j (by grind)

/-- Horn filler at face `i + 3` on `Δ[m + 4]` producing `Quad c f h k i` from four compatible
`Quad` faces at positions `i, i + 1, i + 2, i + 4`. -/
private def fill3 [SSet.KanComplex X] {i : Fin (m + 1)}
    {a b c d e f g h j k : X.PtSimplex (m + 2) x}
    (F₀ : Quad a b c d i) (F₁ : Quad a e f g i)
    (F₂ : Quad b e h j i) (F₄ : Quad d g j k i) :
    Quad c f h k i := by
  let idx3 : Fin (m + 5) := i.castSucc.succ.succ.succ
  let α : ∀ t : Fin (m + 5), t ≠ idx3 → ((Δ[m + 3] : SSet.{u}) ⟶ X) := fun t _ ↦
    if t.val = i.val then F₀.map
    else if t.val = i.val + 1 then F₁.map
    else if t.val = i.val + 2 then F₂.map
    else if t.val = i.val + 4 then F₄.map
    else SSet.const x
  have hα_eval : ∀ (t : Fin (m + 5)) (ht : t ≠ idx3),
      (t.val = i.val → α t ht = F₀.map) ∧
      (t.val = i.val + 1 → α t ht = F₁.map) ∧
      (t.val = i.val + 2 → α t ht = F₂.map) ∧
      (t.val = i.val + 4 → α t ht = F₄.map) ∧
      (t.val ≠ i.val → t.val ≠ i.val + 1 → t.val ≠ i.val + 2 → t.val ≠ i.val + 4 →
        α t ht = SSet.const x) := by
    intro t ht
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h4 ↦ ?_, fun h0 h1 h2 h4 ↦ ?_⟩
    · dsimp only [α]; rw [ite_eq_left h0]
    · dsimp only [α]; rw [ite_eq_right (by omega), ite_eq_left h1]
    · dsimp only [α]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    · dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h4]
    · dsimp only [α]
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h4]
  have hα : SSet.horn.IsCompatible α := by
    rw [SSet.horn.isCompatible_iff]
    intro r s hr hs hrs
    have hpred : (s.pred (Fin.ne_zero_of_lt hrs)).val = s.val - 1 := Fin.val_pred s _
    have hcast : (r.castPred (Fin.ne_last_of_lt hrs)).val = r.val := rfl
    have hr3 : r.val ≠ i.val + 3 := fun h0 ↦ hr (Fin.ext (by simpa [idx3] using h0))
    have hs3 : s.val ≠ i.val + 3 := fun h0 ↦ hs (Fin.ext (by simpa [idx3] using h0))
    have hrlt : r.val < s.val := hrs
    have hQ : ∀ {u₀ u₁ u₂ u₃ : X.PtSimplex (m + 2) x} (Q : Quad u₀ u₁ u₂ u₃ i)
        (u : Fin (m + 4)),
        (u.val = i.val → SSet.stdSimplex.δ u ≫ Q.map = u₀.map) ∧
        (u.val = i.val + 1 → SSet.stdSimplex.δ u ≫ Q.map = u₁.map) ∧
        (u.val = i.val + 2 → SSet.stdSimplex.δ u ≫ Q.map = u₂.map) ∧
        (u.val = i.val + 3 → SSet.stdSimplex.δ u ≫ Q.map = u₃.map) ∧
        (u.val ≠ i.val → u.val ≠ i.val + 1 → u.val ≠ i.val + 2 → u.val ≠ i.val + 3 →
          SSet.stdSimplex.δ u ≫ Q.map = SSet.const x) := by
      intro u₀ u₁ u₂ u₃ Q u
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h0 h1 h2 h3 ↦ ?_⟩
      · rw [Q.δ_eq_of_val, ite_eq_left h0]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_left h1]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left h3]
      · rw [Q.δ_eq_of_val, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    by_cases hr0 : r.val = i.val
    · rw [(hα_eval r hr).1 hr0]
      by_cases hs1 : s.val = i.val + 1
      · rw [(hα_eval s hs).2.1 hs1, (hQ F₀ _).1 (by omega), (hQ F₁ _).1 (by omega)]
      · by_cases hs2 : s.val = i.val + 2
        · rw [(hα_eval s hs).2.2.1 hs2, (hQ F₀ _).2.1 (by omega), (hQ F₂ _).1 (by omega)]
        · by_cases hs4 : s.val = i.val + 4
          · rw [(hα_eval s hs).2.2.2.1 hs4, (hQ F₀ _).2.2.2.1 (by omega), (hQ F₄ _).1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) hs1 hs2 hs4, SSet.comp_const,
              (hQ F₀ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
    · by_cases hr1 : r.val = i.val + 1
      · rw [(hα_eval r hr).2.1 hr1]
        by_cases hs2 : s.val = i.val + 2
        · rw [(hα_eval s hs).2.2.1 hs2, (hQ F₁ _).2.1 (by omega), (hQ F₂ _).2.1 (by omega)]
        · by_cases hs4 : s.val = i.val + 4
          · rw [(hα_eval s hs).2.2.2.1 hs4, (hQ F₁ _).2.2.2.1 (by omega),
              (hQ F₄ _).2.1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) (by omega) hs2 hs4, SSet.comp_const,
              (hQ F₁ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
      · by_cases hr2 : r.val = i.val + 2
        · rw [(hα_eval r hr).2.2.1 hr2]
          by_cases hs4 : s.val = i.val + 4
          · rw [(hα_eval s hs).2.2.2.1 hs4, (hQ F₂ _).2.2.2.1 (by omega),
              (hQ F₄ _).2.2.1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) (by omega) (by omega) hs4, SSet.comp_const,
              (hQ F₂ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
        · by_cases hr4 : r.val = i.val + 4
          · rw [(hα_eval r hr).2.2.2.1 hr4,
              (hα_eval s hs).2.2.2.2 (by omega) (by omega) (by omega) (by omega), SSet.comp_const,
              (hQ F₄ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
          · rw [(hα_eval r hr).2.2.2.2 hr0 hr1 hr2 hr4, SSet.comp_const]
            by_cases hs0 : s.val = i.val
            · rw [(hα_eval s hs).1 hs0,
                (hQ F₀ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
            · by_cases hs1 : s.val = i.val + 1
              · rw [(hα_eval s hs).2.1 hs1,
                  (hQ F₁ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
              · by_cases hs2 : s.val = i.val + 2
                · rw [(hα_eval s hs).2.2.1 hs2,
                    (hQ F₂ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
                · by_cases hs4 : s.val = i.val + 4
                  · rw [(hα_eval s hs).2.2.2.1 hs4,
                      (hQ F₄ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
                  · rw [(hα_eval s hs).2.2.2.2 hs0 hs1 hs2 hs4, SSet.comp_const]
  let U : (Δ[m + 4] : SSet.{u}) ⟶ X := hα.liftOfKanComplex
  have hU := fun t ht ↦ hα.δ_liftOfKanComplex t ht
  refine
    { map := SSet.stdSimplex.δ idx3 ≫ U
      δ₀ := ?_
      δ₁ := ?_
      δ₂ := ?_
      δ₃ := ?_
      δ_lt := fun t ht ↦ ?_
      δ_gt := fun t ht ↦ ?_ }
  · have hne : i.castSucc.castSucc.castSucc.castSucc ≠ idx3 := by
      intro h; have := congrArg Fin.val h; simp [idx3] at this; omega
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).1 (by simp)]
    exact F₀.δ₂
  · have hne : i.castSucc.castSucc.succ.castSucc ≠ idx3 := by
      intro h; have := congrArg Fin.val h; simp [idx3] at this
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).2.1 (by simp)]
    exact F₁.δ₂
  · have hne : i.castSucc.succ.succ.castSucc ≠ idx3 := by
      intro h; have := congrArg Fin.val h; simp [idx3] at this
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).2.2.1 (by simp)]
    exact F₂.δ₂
  · have hne : i.succ.succ.succ.succ ≠ idx3 := by
      intro h; have := congrArg Fin.val h; simp [idx3] at this
    have hδ : SSet.stdSimplex.δ i.succ.succ.succ ≫ SSet.stdSimplex.δ idx3 =
        SSet.stdSimplex.δ i.succ.succ.succ ≫ SSet.stdSimplex.δ i.succ.succ.succ.succ := by
      have hcast : i.succ.succ.succ.castSucc = idx3 := Fin.ext (by simp [idx3])
      simpa [hcast] using (SSet.stdSimplex.δ_comp_δ (i := i.succ.succ.succ)
        (j := i.succ.succ.succ) le_rfl).symm
    rw [reassoc_of% hδ, hU _ hne, (hα_eval _ hne).2.2.2.1 (by simp)]
    exact F₄.δ₃
  · have hne : t.castSucc ≠ idx3 := by
      intro h; have h1 := congrArg Fin.val h; have h2 : t.val < i.val := ht
      simp [idx3] at h1; omega
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne,
      (hα_eval _ hne).2.2.2.2 (by grind) (by grind) (by grind) (by grind), SSet.comp_const]
  · have hne : t.succ ≠ idx3 := by
      intro h; have h1 := congrArg Fin.val h; have h2 : i.val + 3 < t.val := ht
      simp [idx3] at h1; omega
    have hδ : SSet.stdSimplex.δ t ≫ SSet.stdSimplex.δ idx3 =
        SSet.stdSimplex.δ i.succ.succ.succ ≫ SSet.stdSimplex.δ t.succ := by
      have hcast : i.succ.succ.succ.castSucc = idx3 := Fin.ext (by simp [idx3])
      simpa [hcast] using (SSet.stdSimplex.δ_comp_δ (i := i.succ.succ.succ)
        (j := t) (le_of_lt ht)).symm
    rw [reassoc_of% hδ, hU _ hne,
      (hα_eval _ hne).2.2.2.2 (by grind) (by grind) (by grind) (by grind), SSet.comp_const]

/-- Horn filler at face `i + 4` on `Δ[m + 4]` producing `Quad d g j k i` from four compatible
`Quad` faces at positions `i, i + 1, i + 2, i + 3`. -/
private def fill4 [SSet.KanComplex X] {i : Fin (m + 1)}
    {a b c d e f g h j k : X.PtSimplex (m + 2) x}
    (F₀ : Quad a b c d i) (F₁ : Quad a e f g i)
    (F₂ : Quad b e h j i) (F₃ : Quad c f h k i) :
    Quad d g j k i := by
  let idx4 : Fin (m + 5) := i.succ.succ.succ.succ
  let α : ∀ t : Fin (m + 5), t ≠ idx4 → ((Δ[m + 3] : SSet.{u}) ⟶ X) := fun t _ ↦
    if t.val = i.val then F₀.map
    else if t.val = i.val + 1 then F₁.map
    else if t.val = i.val + 2 then F₂.map
    else if t.val = i.val + 3 then F₃.map
    else SSet.const x
  have hα_eval : ∀ (t : Fin (m + 5)) (ht : t ≠ idx4),
      (t.val = i.val → α t ht = F₀.map) ∧
      (t.val = i.val + 1 → α t ht = F₁.map) ∧
      (t.val = i.val + 2 → α t ht = F₂.map) ∧
      (t.val = i.val + 3 → α t ht = F₃.map) ∧
      (t.val ≠ i.val → t.val ≠ i.val + 1 → t.val ≠ i.val + 2 → t.val ≠ i.val + 3 →
        α t ht = SSet.const x) := by
    intro t ht
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h0 h1 h2 h3 ↦ ?_⟩
    · dsimp only [α]; rw [ite_eq_left h0]
    · dsimp only [α]; rw [ite_eq_right (by omega), ite_eq_left h1]
    · dsimp only [α]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
    · dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h3]
    · dsimp only [α]
      rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have hα : SSet.horn.IsCompatible α := by
    rw [SSet.horn.isCompatible_iff]
    intro r s hr hs hrs
    have hpred : (s.pred (Fin.ne_zero_of_lt hrs)).val = s.val - 1 := Fin.val_pred s _
    have hcast : (r.castPred (Fin.ne_last_of_lt hrs)).val = r.val := rfl
    have hr4 : r.val ≠ i.val + 4 := fun h0 ↦ hr (Fin.ext (by simpa [idx4] using h0))
    have hs4 : s.val ≠ i.val + 4 := fun h0 ↦ hs (Fin.ext (by simpa [idx4] using h0))
    have hrlt : r.val < s.val := hrs
    have hQ : ∀ {u₀ u₁ u₂ u₃ : X.PtSimplex (m + 2) x} (Q : Quad u₀ u₁ u₂ u₃ i)
        (u : Fin (m + 4)),
        (u.val = i.val → SSet.stdSimplex.δ u ≫ Q.map = u₀.map) ∧
        (u.val = i.val + 1 → SSet.stdSimplex.δ u ≫ Q.map = u₁.map) ∧
        (u.val = i.val + 2 → SSet.stdSimplex.δ u ≫ Q.map = u₂.map) ∧
        (u.val = i.val + 3 → SSet.stdSimplex.δ u ≫ Q.map = u₃.map) ∧
        (u.val ≠ i.val → u.val ≠ i.val + 1 → u.val ≠ i.val + 2 → u.val ≠ i.val + 3 →
          SSet.stdSimplex.δ u ≫ Q.map = SSet.const x) := by
      intro u₀ u₁ u₂ u₃ Q u
      refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_, fun h3 ↦ ?_, fun h0 h1 h2 h3 ↦ ?_⟩
      · rw [Q.δ_eq_of_val, ite_eq_left h0]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_left h1]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]
      · rw [Q.δ_eq_of_val, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left h3]
      · rw [Q.δ_eq_of_val, ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    by_cases hr0 : r.val = i.val
    · rw [(hα_eval r hr).1 hr0]
      by_cases hs1 : s.val = i.val + 1
      · rw [(hα_eval s hs).2.1 hs1, (hQ F₀ _).1 (by omega), (hQ F₁ _).1 (by omega)]
      · by_cases hs2 : s.val = i.val + 2
        · rw [(hα_eval s hs).2.2.1 hs2, (hQ F₀ _).2.1 (by omega), (hQ F₂ _).1 (by omega)]
        · by_cases hs3 : s.val = i.val + 3
          · rw [(hα_eval s hs).2.2.2.1 hs3, (hQ F₀ _).2.2.1 (by omega), (hQ F₃ _).1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) hs1 hs2 hs3, SSet.comp_const,
              (hQ F₀ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
    · by_cases hr1 : r.val = i.val + 1
      · rw [(hα_eval r hr).2.1 hr1]
        by_cases hs2 : s.val = i.val + 2
        · rw [(hα_eval s hs).2.2.1 hs2, (hQ F₁ _).2.1 (by omega), (hQ F₂ _).2.1 (by omega)]
        · by_cases hs3 : s.val = i.val + 3
          · rw [(hα_eval s hs).2.2.2.1 hs3, (hQ F₁ _).2.2.1 (by omega), (hQ F₃ _).2.1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) (by omega) hs2 hs3, SSet.comp_const,
              (hQ F₁ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
      · by_cases hr2 : r.val = i.val + 2
        · rw [(hα_eval r hr).2.2.1 hr2]
          by_cases hs3 : s.val = i.val + 3
          · rw [(hα_eval s hs).2.2.2.1 hs3, (hQ F₂ _).2.2.1 (by omega), (hQ F₃ _).2.2.1 (by omega)]
          · rw [(hα_eval s hs).2.2.2.2 (by omega) (by omega) (by omega) hs3, SSet.comp_const,
              (hQ F₂ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
        · by_cases hr3 : r.val = i.val + 3
          · rw [(hα_eval r hr).2.2.2.1 hr3,
              (hα_eval s hs).2.2.2.2 (by omega) (by omega) (by omega) (by omega), SSet.comp_const,
              (hQ F₃ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
          · rw [(hα_eval r hr).2.2.2.2 hr0 hr1 hr2 hr3, SSet.comp_const]
            by_cases hs0 : s.val = i.val
            · rw [(hα_eval s hs).1 hs0,
                (hQ F₀ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
            · by_cases hs1 : s.val = i.val + 1
              · rw [(hα_eval s hs).2.1 hs1,
                  (hQ F₁ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
              · by_cases hs2 : s.val = i.val + 2
                · rw [(hα_eval s hs).2.2.1 hs2,
                    (hQ F₂ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
                · by_cases hs3 : s.val = i.val + 3
                  · rw [(hα_eval s hs).2.2.2.1 hs3,
                      (hQ F₃ _).2.2.2.2 (by omega) (by omega) (by omega) (by omega)]
                  · rw [(hα_eval s hs).2.2.2.2 hs0 hs1 hs2 hs3, SSet.comp_const]
  let U : (Δ[m + 4] : SSet.{u}) ⟶ X := hα.liftOfKanComplex
  have hU := fun t ht ↦ hα.δ_liftOfKanComplex t ht
  refine
    { map := SSet.stdSimplex.δ idx4 ≫ U
      δ₀ := ?_
      δ₁ := ?_
      δ₂ := ?_
      δ₃ := ?_
      δ_lt := fun t ht ↦ ?_
      δ_gt := fun t ht ↦ ?_ }
  · have hne : i.castSucc.castSucc.castSucc.castSucc ≠ idx4 := by
      intro h; have := congrArg Fin.val h; simp [idx4] at this; omega
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).1 (by simp)]
    exact F₀.δ₃
  · have hne : i.castSucc.castSucc.succ.castSucc ≠ idx4 := by
      intro h; have := congrArg Fin.val h; simp [idx4] at this
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).2.1 (by simp)]
    exact F₁.δ₃
  · have hne : i.castSucc.succ.succ.castSucc ≠ idx4 := by
      intro h; have := congrArg Fin.val h; simp [idx4] at this
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).2.2.1 (by simp)]
    exact F₂.δ₃
  · have hne : i.succ.succ.succ.castSucc ≠ idx4 := by
      intro h; have := congrArg Fin.val h; simp [idx4] at this
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne, (hα_eval _ hne).2.2.2.1 (by simp)]
    exact F₃.δ₃
  · have hne : t.castSucc ≠ idx4 := by
      intro h; have h1 := congrArg Fin.val h; have h2 : t.val < i.val := ht
      simp [idx4] at h1; omega
    rw [SSet.stdSimplex.δ_comp_δ_assoc (by grind), hU _ hne,
      (hα_eval _ hne).2.2.2.2 (by grind) (by grind) (by grind) (by grind), SSet.comp_const]
  · have hlt : i.val + 3 < t.val := ht
    have hi4 : i.val + 4 < m + 4 := by have := t.isLt; omega
    let k4 : Fin (m + 4) := ⟨i.val + 4, hi4⟩
    have hk4_cast : k4.castSucc = idx4 := Fin.ext (by simp [k4, idx4])
    have hne : t.succ ≠ idx4 := by
      intro h; have h1 := congrArg Fin.val h; simp [idx4] at h1; omega
    have hδ : SSet.stdSimplex.δ t ≫ SSet.stdSimplex.δ idx4 =
        SSet.stdSimplex.δ k4 ≫ SSet.stdSimplex.δ t.succ := by
      rw [← hk4_cast]
      exact (SSet.stdSimplex.δ_comp_δ (i := k4) (j := t) (by change i.val + 4 ≤ t.val; omega)).symm
    rw [reassoc_of% hδ, hU _ hne,
      (hα_eval _ hne).2.2.2.2 (by grind) (by grind) (by grind) (by grind), SSet.comp_const]

/-- For any pointed simplex `b`, there exists a pointed simplex `q` fitting into
`Quad b .const .const q i`. -/
private lemma exists_quad_b_const_const [SSet.KanComplex X] (b : X.PtSimplex (m + 2) x)
    (i : Fin (m + 1)) : ∃ q : X.PtSimplex (m + 2) x, Nonempty (Quad b .const .const q i) := by
  let α : ∀ t : Fin (m + 4), t ≠ i.succ.succ.succ → ((Δ[m + 2] : SSet.{u}) ⟶ X) := fun t _ ↦
    if t = i.castSucc.castSucc.castSucc then b.map else SSet.const x
  have hδ : ∀ t ht (u : Fin (m + 3)), SSet.stdSimplex.δ u ≫ α t ht = SSet.const x := by
    intro t ht u; dsimp [α]; split_ifs <;> simp
  have hα : SSet.horn.IsCompatible α := fun _ _ _ _ _ ↦ by simp [hδ]
  let q : X.PtSimplex (m + 2) x :=
    { map := SSet.stdSimplex.δ i.succ.succ.succ ≫ hα.liftOfKanComplex
      comm := by
        ext u : 1
        simp only [SSet.boundary.ι_ι_assoc, SSet.Subcomplex.ofSimplex_ι, SSet.comp_const]
        by_cases hu : u ≤ i.succ.succ
        · have hne : u.castSucc ≠ i.succ.succ.succ := by
            intro heq
            have : u.val = i.val + 3 := by simpa using congrArg Fin.val heq
            have : u.val ≤ i.val + 2 := hu
            omega
          rw [SSet.stdSimplex.δ_comp_δ_assoc hu, hα.δ_liftOfKanComplex u.castSucc hne, hδ _ hne]
        · have hlt : i.val + 2 < u.val := by
            change ¬ u.val ≤ i.val + 2 at hu; omega
          have hi3 : i.val + 3 < m + 3 := by
            have : u.val < m + 3 := u.isLt; omega
          let k3 : Fin (m + 3) := ⟨i.val + 3, hi3⟩
          have hk3_cast : k3.castSucc = i.succ.succ.succ := Fin.ext (by simp [k3])
          have hne : u.succ ≠ i.succ.succ.succ := by
            intro heq
            have : u.val + 1 = i.val + 3 := by simpa using congrArg Fin.val heq
            omega
          have hδ' : SSet.stdSimplex.δ u ≫ SSet.stdSimplex.δ i.succ.succ.succ =
              SSet.stdSimplex.δ k3 ≫ SSet.stdSimplex.δ u.succ := by
            rw [← hk3_cast]
            exact (SSet.stdSimplex.δ_comp_δ (i := k3) (j := u) (by
              change i.val + 3 ≤ u.val; omega)).symm
          rw [reassoc_of% hδ', hα.δ_liftOfKanComplex u.succ hne, hδ _ hne] }
  refine ⟨q, ⟨{
    map := hα.liftOfKanComplex
    δ₀ := by rw [hα.δ_liftOfKanComplex _ (by grind)]; dsimp [α]; simp
    δ₁ := by rw [hα.δ_liftOfKanComplex _ (by grind)]; dsimp [α]; rw [ite_eq_right (by grind)]; rfl
    δ₂ := by rw [hα.δ_liftOfKanComplex _ (by grind)]; dsimp [α]; rw [ite_eq_right (by grind)]; rfl
    δ₃ := rfl
    δ_lt := fun t ht ↦ by
      rw [hα.δ_liftOfKanComplex _ (by grind)]; dsimp [α]; rw [ite_eq_right (by grind)]
    δ_gt := fun t ht ↦ by
      rw [hα.δ_liftOfKanComplex _ (by grind)]; dsimp [α]; rw [ite_eq_right (by grind)] }⟩⟩

end Quad

/-- Moving a `MulStruct` down by one face index reverses the order of multiplication. -/
private lemma mulStruct_castSucc_of_succ [SSet.KanComplex X] {p q pq : X.PtSimplex (m + 2) x}
    {i : Fin (m + 1)} (h : SSet.PtSimplex.MulStruct p q pq i.succ) :
    Nonempty (SSet.PtSimplex.MulStruct q p pq i.castSucc) := by
  obtain ⟨q', ⟨hq'⟩⟩ := SSet.PtSimplex.MulStruct.exists_left_inverse q i.castSucc
  have hF3 : Quad pq p q' .const i :=
    Quad.fill3 (Quad.ofMulStructSucc h)
      (Quad.ofRelStruct23 (.refl p i.succ.succ))
      (Quad.ofMulStructCastSucc hq')
      (Quad.ofRelStruct01 (.refl p i.castSucc.castSucc))
  have hq'pq : SSet.PtSimplex.MulStruct q' pq p i.castSucc := hF3.toMulStructCastSucc
  obtain ⟨qp, ⟨hqp⟩⟩ := SSet.PtSimplex.MulStruct.nonempty q p i.castSucc
  have hq'qp : SSet.PtSimplex.MulStruct q' qp p i.castSucc :=
    SSet.PtSimplex.MulStruct.assoc' hq' hqp (SSet.PtSimplex.MulStruct.oneMul p i.castSucc)
  obtain ⟨q'', ⟨hq''⟩⟩ := SSet.PtSimplex.MulStruct.exists_left_inverse q' i.castSucc
  obtain ⟨r, ⟨hr⟩⟩ := SSet.PtSimplex.MulStruct.nonempty q'' p i.castSucc
  have h1pq : SSet.PtSimplex.MulStruct .const pq r i.castSucc :=
    SSet.PtSimplex.MulStruct.assoc hq'' hq'pq hr
  have h1qp : SSet.PtSimplex.MulStruct .const qp r i.castSucc :=
    SSet.PtSimplex.MulStruct.assoc hq'' hq'qp hr
  have hrel : SSet.PtSimplex.RelStruct₀ qp pq :=
    (SSet.PtSimplex.RelStruct.relStruct₀
      (SSet.PtSimplex.relStructCastSuccEquivMulStruct.symm h1qp)).trans
    (SSet.PtSimplex.RelStruct.relStruct₀
      (SSet.PtSimplex.relStructCastSuccEquivMulStruct.symm h1pq)).symm
  exact ⟨hqp.unique' hrel⟩

/-- Moving a `MulStruct` up by one face index reverses the order of multiplication. -/
private lemma mulStruct_succ_iff_castSucc [SSet.KanComplex X] {p q pq : X.PtSimplex (m + 2) x}
    {i : Fin (m + 1)} :
    Nonempty (SSet.PtSimplex.MulStruct p q pq i.succ) ↔
      Nonempty (SSet.PtSimplex.MulStruct q p pq i.castSucc) := by
  constructor
  · rintro ⟨h⟩; exact mulStruct_castSucc_of_succ h
  · rintro ⟨h⟩
    obtain ⟨pq', ⟨h'⟩⟩ := SSet.PtSimplex.MulStruct.nonempty p q i.succ
    obtain ⟨h'c⟩ := mulStruct_castSucc_of_succ h'
    have hrel : SSet.PtSimplex.RelStruct₀ pq' pq :=
      h'c.unique h (.refl _ _) (.refl _ _)
    exact ⟨h'.unique' hrel⟩

/-- In a Kan complex, higher homotopy groups `π (m + 2) X x` (`m : ℕ`) are abelian. -/
theorem pi_mul_comm [SSet.KanComplex X] (a b : SSet.KanComplex.π (m + 2) X x) :
    a * b = b * a := by
  induction a with | mk pa
  induction b with | mk pb
  let i : Fin (m + 1) := Fin.last m
  have hi : i.succ = Fin.last (m + 1) := Fin.succ_last m
  obtain ⟨pba, ⟨hba⟩⟩ := SSet.PtSimplex.MulStruct.nonempty pb pa (Fin.last (m + 1))
  have hba' : SSet.PtSimplex.MulStruct pb pa pba i.succ := hi ▸ hba
  obtain ⟨q, ⟨hF4⟩⟩ := Quad.exists_quad_b_const_const pb i
  have hF3 : Quad pba pa .const q i :=
    Quad.fill3 (Quad.ofMulStructSucc hba')
      (Quad.ofRelStruct12 (.refl pa i.castSucc.succ))
      (Quad.ofRelStruct01 (.refl pa i.castSucc.castSucc))
      hF4
  have hc_ex : ∃ pc : SSet.PtSimplex X (m + 2) x,
      SSet.KanComplex.π.mk pba * SSet.KanComplex.π.mk pc = SSet.KanComplex.π.mk pa := by
    obtain ⟨pc, hpc⟩ := SSet.KanComplex.π.mk_surjective
      ((SSet.KanComplex.π.mk pba)⁻¹ * SSet.KanComplex.π.mk pa)
    exact ⟨pc, by rw [hpc, mul_inv_cancel_left]⟩
  obtain ⟨pc, hpc⟩ := hc_ex
  obtain ⟨hH1_succ⟩ := SSet.KanComplex.π.mul_mk_eq_iff.1 hpc
  obtain ⟨hH1_cast⟩ := mulStruct_castSucc_of_succ (hi ▸ hH1_succ)
  obtain ⟨pc', ⟨hpc'_mul⟩⟩ := SSet.PtSimplex.MulStruct.exists_left_inverse pc (Fin.last (m + 1))
  have hH4 : Quad q .const .const pc' i :=
    Quad.fill4 hF3
      (Quad.ofMulStructCastSucc hH1_cast)
      (Quad.ofRelStruct01 (.refl pa i.castSucc.castSucc))
      (Quad.ofMulStructSucc (hi ▸ hpc'_mul))
  -- Repeat with `pa = .const` and the same `hF4`
  have hF3_one : Quad pb .const .const q i :=
    Quad.fill3 (Quad.ofMulStructSucc (SSet.PtSimplex.MulStruct.mulOne pb i.succ))
      (Quad.ofRelStruct12 (.refl .const i.castSucc.succ))
      (Quad.ofRelStruct01 (.refl .const i.castSucc.castSucc))
      hF4
  obtain ⟨pc₁, hpc₁_eq⟩ := SSet.KanComplex.π.mk_surjective (SSet.KanComplex.π.mk pb)⁻¹
  obtain ⟨hpc₁_inv⟩ := SSet.KanComplex.π.inv_mk_eq_iff.1 hpc₁_eq.symm
  obtain ⟨hH1'_cast⟩ := mulStruct_castSucc_of_succ (hi ▸ hpc₁_inv)
  obtain ⟨pc₁', ⟨hpc₁'_mul⟩⟩ := SSet.PtSimplex.MulStruct.exists_left_inverse pc₁ (Fin.last (m + 1))
  have hH4' : Quad q .const .const pc₁' i :=
    Quad.fill4 hF3_one
      (Quad.ofMulStructCastSucc hH1'_cast)
      (Quad.ofRelStruct01 (.refl .const i.castSucc.castSucc))
      (Quad.ofMulStructSucc (hi ▸ hpc₁'_mul))
  have hG4 : Quad pc' pc₁' .const .const i :=
    Quad.fill4 hH4 hH4'
      (Quad.ofRelStruct01 (.refl .const i.castSucc.castSucc))
      (Quad.ofRelStruct01 (.refl .const i.castSucc.castSucc))
  have hEq' : SSet.KanComplex.π.mk pc' = SSet.KanComplex.π.mk pc₁' :=
    SSet.KanComplex.π.mk_eq_mk_iff.2 ⟨SSet.PtSimplex.RelStruct.relStruct₀ hG4.toRelStruct01⟩
  have hmul_c' : SSet.KanComplex.π.mk pc' * SSet.KanComplex.π.mk pc = 1 := by
    rw [SSet.KanComplex.π.one_def]; exact SSet.KanComplex.π.mul_mk_eq_iff.2 ⟨hpc'_mul⟩
  have hmul_c₁' : SSet.KanComplex.π.mk pc₁' * SSet.KanComplex.π.mk pc₁ = 1 := by
    rw [SSet.KanComplex.π.one_def]; exact SSet.KanComplex.π.mul_mk_eq_iff.2 ⟨hpc₁'_mul⟩
  have hEq : SSet.KanComplex.π.mk pc = SSet.KanComplex.π.mk pc₁ := by
    have h1 : SSet.KanComplex.π.mk pc' * SSet.KanComplex.π.mk pc =
        SSet.KanComplex.π.mk pc' * SSet.KanComplex.π.mk pc₁ := by
      rw [hmul_c', hEq', hmul_c₁']
    exact mul_left_cancel h1
  have hpb_ba : SSet.KanComplex.π.mk pb * SSet.KanComplex.π.mk pa = SSet.KanComplex.π.mk pba :=
    SSet.KanComplex.π.mul_mk_eq_iff.2 ⟨hba⟩
  have hstep : SSet.KanComplex.π.mk pb * SSet.KanComplex.π.mk pa * SSet.KanComplex.π.mk pc₁ =
      SSet.KanComplex.π.mk pa := by
    rw [hpb_ba, ← hEq, hpc]
  rw [hpc₁_eq] at hstep
  exact (eq_mul_of_mul_inv_eq hstep).symm

/-- For `d = m + 2 ≥ 2`, `MulStruct p q pq i` characterizes `π.mk p * π.mk q = π.mk pq` in every
direction `i : Fin (m + 2)`. -/
theorem mul_mk_eq_iff_of_fin [SSet.KanComplex X] {p q pq : X.PtSimplex (m + 2) x}
    (i : Fin (m + 2)) :
    SSet.KanComplex.π.mk p * SSet.KanComplex.π.mk q = SSet.KanComplex.π.mk pq ↔
      Nonempty (SSet.PtSimplex.MulStruct p q pq i) := by
  induction i using Fin.reverseInduction generalizing p q with
  | last => exact SSet.KanComplex.π.mul_mk_eq_iff
  | cast j ih =>
    rw [← mulStruct_succ_iff_castSucc, ← ih, pi_mul_comm (SSet.KanComplex.π.mk q)]

/-- Additive wrapper around the abelian higher homotopy group `π (m + 2) X x` carrying a single
canonical `AddCommGroup` instance. -/
structure HigherPi (m : ℕ) (X : SSet.{u}) (x : X _⦋0⦌) where
  /-- Underlying homotopy class in `SSet.KanComplex.π (m + 2) X x`. -/
  toPi : SSet.KanComplex.π (m + 2) X x

private lemma pi_mul_const [SSet.KanComplex X] (a : SSet.KanComplex.π (m + 2) X x) :
    a * SSet.KanComplex.π.mk .const = a := by
  induction a with | mk p
  exact SSet.KanComplex.π.mul_mk_eq_iff.2 ⟨SSet.PtSimplex.MulStruct.mulOne p _⟩

private lemma pi_const_mul [SSet.KanComplex X] (a : SSet.KanComplex.π (m + 2) X x) :
    SSet.KanComplex.π.mk .const * a = a := by
  rw [pi_mul_comm, pi_mul_const]

private lemma pi_inv_mul_eq_const [SSet.KanComplex X] (a : SSet.KanComplex.π (m + 2) X x) :
    a⁻¹ * a = SSet.KanComplex.π.mk .const := by
  have h1 : (a⁻¹ * a) * a = SSet.KanComplex.π.mk .const * a := by
    rw [mul_assoc, inv_mul_cancel_left, pi_const_mul]
  exact mul_right_cancel h1

/-- Canonical abelian group structure on `HigherPi m X x`. -/
@[no_expose]
instance [SSet.KanComplex X] : AddCommGroup (HigherPi m X x) :=
  let instZero : Zero (HigherPi m X x) := ⟨⟨SSet.KanComplex.π.mk .const⟩⟩
  let instAdd : Add (HigherPi m X x) := ⟨fun a b ↦ ⟨a.toPi * b.toPi⟩⟩
  let instNeg : Neg (HigherPi m X x) := ⟨fun a ↦ ⟨a.toPi⁻¹⟩⟩
  { add := instAdd.add
    zero := instZero.zero
    neg := instNeg.neg
    nsmul := @nsmulRec _ instZero instAdd
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul := @zsmulRec _ instZero instAdd instNeg (@nsmulRec _ instZero instAdd)
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_assoc := fun a b c ↦ congrArg HigherPi.mk (mul_assoc a.toPi b.toPi c.toPi)
    zero_add := fun a ↦ congrArg HigherPi.mk (pi_const_mul a.toPi)
    add_zero := fun a ↦ congrArg HigherPi.mk (pi_mul_const a.toPi)
    neg_add_cancel := fun a ↦ congrArg HigherPi.mk (pi_inv_mul_eq_const a.toPi)
    add_comm := fun a b ↦ congrArg HigherPi.mk (pi_mul_comm a.toPi b.toPi) }

/-- The class of the constant pointed `(m + 2)`-simplex is `0` in `HigherPi m X x`. -/
@[simp]
theorem higherPi_mk_const [SSet.KanComplex X] :
    (HigherPi.mk (SSet.KanComplex.π.mk (.const : X.PtSimplex (m + 2) x)) : HigherPi m X x) = 0 := by
  rfl

/-- Addition in `HigherPi m X x` corresponds to multiplication in `π (m + 2) X x`. -/
@[simp]
theorem higherPi_mk_mul [SSet.KanComplex X] (a b : SSet.KanComplex.π (m + 2) X x) :
    (HigherPi.mk (a * b) : HigherPi m X x) = HigherPi.mk a + HigherPi.mk b := by
  rfl

/-! ### Alternating Face-Sum Identity in `HigherPi m X x` -/

private lemma alternatingFaceSum_pi_eq_zero_aux [SSet.KanComplex X] :
    ∀ (d : ℕ) (r : ℕ), r + d = m + 1 →
      ∀ (w : (Δ[m + 3] : SSet.{u}) ⟶ X) (p : Fin (m + 4) → X.PtSimplex (m + 2) x),
        (∀ j : Fin (m + 4), SSet.stdSimplex.δ j ≫ w = (p j).map) →
        (∀ j : Fin (m + 4), j.val < r → p j = .const) →
        ∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) •
          (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) = 0 := by
  intro d
  induction d with
  | zero =>
    intro r hr w p hpw hzero
    have hr_eq : r = m + 1 := by omega
    let i0 : Fin (m + 4) := (Fin.last (m + 1)).castSucc.castSucc
    let i1 : Fin (m + 4) := (Fin.last (m + 1)).castSucc.succ
    let i2 : Fin (m + 4) := (Fin.last (m + 1)).succ.succ
    have hi0_val : i0.val = m + 1 := by simp [i0]
    have hi1_val : i1.val = m + 2 := by simp [i1]
    have hi2_val : i2.val = m + 3 := by simp [i2]
    let hmul : SSet.PtSimplex.MulStruct (p i2) (p i0) (p i1) (Fin.last (m + 1)) :=
      { map := w
        δ_castSucc_castSucc_map := hpw i0
        δ_succ_castSucc_map := hpw i1
        δ_succ_succ_map := hpw i2
        δ_map_of_lt := fun j hj ↦ by
          have hlt : j.val < r := by
            have hj' : j.val < i0.val := hj
            omega
          rw [hpw j, hzero j hlt]; rfl
        δ_map_of_gt := fun j hj ↦ by
          exfalso
          have h1 : j.val < m + 4 := j.isLt
          have h2 : i2.val < j.val := hj
          omega }
    have hprod : SSet.KanComplex.π.mk (p i2) * SSet.KanComplex.π.mk (p i0) =
        SSet.KanComplex.π.mk (p i1) :=
      SSet.KanComplex.π.mul_mk_eq_iff.2 ⟨hmul⟩
    have hadd : (HigherPi.mk (SSet.KanComplex.π.mk (p i2)) : HigherPi m X x) +
        HigherPi.mk (SSet.KanComplex.π.mk (p i0)) =
        HigherPi.mk (SSet.KanComplex.π.mk (p i1)) :=
      congrArg HigherPi.mk hprod
    have hsum : ∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) •
        (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) =
        ∑ j ∈ ({i0, i1, i2} : Finset (Fin (m + 4))), (-1 : ℤ) ^ (j : ℕ) •
          (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hjlt : j.val < r := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h1 : j.val ≠ m + 1 := fun h ↦ hj.1 (Fin.ext (by omega))
        have h2 : j.val ≠ m + 2 := fun h ↦ hj.2.1 (Fin.ext (by omega))
        have h3 : j.val ≠ m + 3 := fun h ↦ hj.2.2 (Fin.ext (by omega))
        have hlt4 : j.val < m + 4 := j.isLt
        omega
      rw [hzero j hjlt, higherPi_mk_const, smul_zero]
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; omega
    have hi02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; omega
    have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; omega
    rw [hsum, Finset.sum_insert (by simp [hi01, hi02]),
      Finset.sum_insert (by simp [hi12]), Finset.sum_singleton]
    have hs1 : (-1 : ℤ) ^ (i1 : ℕ) = -((-1 : ℤ) ^ (i0 : ℕ)) := by
      rw [hi1_val, hi0_val, pow_succ]; ring
    have hs2 : (-1 : ℤ) ^ (i2 : ℕ) = (-1 : ℤ) ^ (i0 : ℕ) := by
      rw [hi2_val, hi0_val, pow_succ, pow_succ]; ring
    rw [hs1, hs2, neg_zsmul, ← hadd, smul_add]
    abel
  | succ d ih =>
    intro r hr w p hpw hzero
    have hrlt : r < m + 1 := by omega
    let r' : Fin (m + 2) := ⟨r, by omega⟩
    let j_r : Fin (m + 4) := ⟨r, by omega⟩
    let j_r2 : Fin (m + 4) := ⟨r + 2, by omega⟩
    have hjr_val : j_r.val = r := rfl
    have hjr2_val : j_r2.val = r + 2 := rfl
    obtain ⟨q, ⟨hq⟩⟩ := SSet.PtSimplex.MulStruct.exists_left_inverse (p j_r) r'
    obtain ⟨s, hs_eq⟩ := SSet.KanComplex.π.mk_surjective
      (SSet.KanComplex.π.mk (p j_r2) * SSet.KanComplex.π.mk (p j_r))
    have hq_inv : SSet.KanComplex.π.mk q * SSet.KanComplex.π.mk (p j_r) =
        SSet.KanComplex.π.mk .const :=
      (mul_mk_eq_iff_of_fin r').2 ⟨hq⟩
    have hsq : SSet.KanComplex.π.mk s * SSet.KanComplex.π.mk q = SSet.KanComplex.π.mk (p j_r2) := by
      rw [hs_eq, mul_assoc, pi_mul_comm (SSet.KanComplex.π.mk (p j_r)), hq_inv, pi_mul_const]
    obtain ⟨hs⟩ := (mul_mk_eq_iff_of_fin r').1 hsq
    let miss : Fin (m + 5) := ⟨r + 2, by omega⟩
    let α : ∀ t : Fin (m + 5), t ≠ miss → ((Δ[m + 3] : SSet.{u}) ⟶ X) := fun t _ ↦
      if t.val < r then SSet.const x
      else if t.val = r then hq.map
      else if t.val = r + 1 then w
      else if t.val = r + 3 then hs.map
      else if ht : t.val - 1 < m + 4 then
        (SSet.PtSimplex.RelStruct.refl (p ⟨t.val - 1, ht⟩) ⟨r + 1, by omega⟩).map
      else SSet.const x
    have hδ_α_lt : ∀ (t : Fin (m + 5)) (ht : t ≠ miss) (u : Fin (m + 4)),
        t.val < r → SSet.stdSimplex.δ u ≫ α t ht = SSet.const x := by
      intro t ht u h1; dsimp only [α]; rw [ite_eq_left h1]; exact SSet.comp_const _ _
    have hδ_α_r : ∀ (t : Fin (m + 5)) (ht : t ≠ miss) (u : Fin (m + 4)),
        t.val = r → SSet.stdSimplex.δ u ≫ α t ht =
          if u.val = r then (p j_r).map
          else if u.val = r + 2 then q.map
          else SSet.const x := by
      intro t ht u h2
      dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_left h2]
      by_cases hu0 : u.val = r
      · have hu_eq : u = r'.castSucc.castSucc := Fin.ext hu0
        rw [ite_eq_left hu0, hu_eq]; exact hq.δ_castSucc_castSucc_map
      · by_cases hu2 : u.val = r + 2
        · have hu_eq : u = r'.succ.succ := Fin.ext hu2
          rw [ite_eq_right hu0, ite_eq_left hu2, hu_eq]; exact hq.δ_succ_succ_map
        · rw [ite_eq_right hu0, ite_eq_right hu2]
          by_cases hu1 : u.val = r + 1
          · have hu_eq : u = r'.castSucc.succ := Fin.ext hu1
            rw [hu_eq]; exact hq.δ_succ_castSucc_map
          · by_cases hlt : u < r'.castSucc.castSucc
            · exact hq.δ_map_of_lt u hlt
            · exact hq.δ_map_of_gt u (by grind)
    have hδ_α_r1 : ∀ (t : Fin (m + 5)) (ht : t ≠ miss) (u : Fin (m + 4)),
        t.val = r + 1 → SSet.stdSimplex.δ u ≫ α t ht = (p u).map := by
      intro t ht u h3
      dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h3]
      exact hpw u
    have hδ_α_r3 : ∀ (t : Fin (m + 5)) (ht : t ≠ miss) (u : Fin (m + 4)),
        t.val = r + 3 → SSet.stdSimplex.δ u ≫ α t ht =
          if u.val = r then q.map
          else if u.val = r + 1 then (p j_r2).map
          else if u.val = r + 2 then s.map
          else SSet.const x := by
      intro t ht u h4
      dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h4]
      by_cases hu0 : u.val = r
      · have hu_eq : u = r'.castSucc.castSucc := Fin.ext hu0
        rw [ite_eq_left hu0, hu_eq]; exact hs.δ_castSucc_castSucc_map
      · by_cases hu1 : u.val = r + 1
        · have hu_eq : u = r'.castSucc.succ := Fin.ext hu1
          rw [ite_eq_right hu0, ite_eq_left hu1, hu_eq]; exact hs.δ_succ_castSucc_map
        · by_cases hu2 : u.val = r + 2
          · have hu_eq : u = r'.succ.succ := Fin.ext hu2
            rw [ite_eq_right hu0, ite_eq_right hu1, ite_eq_left hu2, hu_eq]
            exact hs.δ_succ_succ_map
          · rw [ite_eq_right hu0, ite_eq_right hu1, ite_eq_right hu2]
            by_cases hlt : u < r'.castSucc.castSucc
            · exact hs.δ_map_of_lt u hlt
            · exact hs.δ_map_of_gt u (by grind)
    have hδ_α_gt : ∀ (t : Fin (m + 5)) (ht : t ≠ miss) (u : Fin (m + 4))
        (hgt : r + 4 ≤ t.val) (ht' : t.val - 1 < m + 4),
        SSet.stdSimplex.δ u ≫ α t ht =
          if u.val = r + 1 ∨ u.val = r + 2 then (p ⟨t.val - 1, ht'⟩).map else SSet.const x := by
      intro t ht u hgt ht'
      dsimp only [α]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), dite_eq_left ht']
      let R := SSet.PtSimplex.RelStruct.refl (p ⟨t.val - 1, ht'⟩) ⟨r + 1, by omega⟩
      by_cases hu1 : u.val = r + 1
      · have hu_eq : u = (⟨r + 1, by omega⟩ : Fin (m + 3)).castSucc := Fin.ext hu1
        rw [ite_eq_left (Or.inl hu1), hu_eq]; exact R.δ_castSucc_map
      · by_cases hu2 : u.val = r + 2
        · have hu_eq : u = (⟨r + 1, by omega⟩ : Fin (m + 3)).succ := Fin.ext hu2
          rw [ite_eq_left (Or.inr hu2), hu_eq]; exact R.δ_succ_map
        · rw [ite_eq_right (not_or.2 ⟨hu1, hu2⟩)]
          by_cases hlt : u < (⟨r + 1, by omega⟩ : Fin (m + 3)).castSucc
          · exact R.δ_map_of_lt u hlt
          · exact R.δ_map_of_gt u (by grind)
    have hα : SSet.horn.IsCompatible α := by
      rw [SSet.horn.isCompatible_iff]
      intro a b ha hb hab
      have hpred : (b.pred (Fin.ne_zero_of_lt hab)).val = b.val - 1 := Fin.val_pred b _
      have hcast : (a.castPred (Fin.ne_last_of_lt hab)).val = a.val := rfl
      have ha2 : a.val ≠ r + 2 := fun h ↦ ha (Fin.ext h)
      have hb2 : b.val ≠ r + 2 := fun h ↦ hb (Fin.ext h)
      have halt : a.val < b.val := hab
      have hblt : b.val < m + 5 := b.isLt
      by_cases ha_lt : a.val < r
      · rw [hδ_α_lt a ha _ ha_lt]
        by_cases hb_lt : b.val < r
        · rw [hδ_α_lt b hb _ hb_lt]
        · by_cases hb_r : b.val = r
          · rw [hδ_α_r b hb _ hb_r, ite_eq_right (by omega), ite_eq_right (by omega)]
          · by_cases hb_r1 : b.val = r + 1
            · rw [hδ_α_r1 b hb _ hb_r1, hzero _ (by omega)]; rfl
            · by_cases hb_r3 : b.val = r + 3
              · rw [hδ_α_r3 b hb _ hb_r3, ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega)]
              · rw [hδ_α_gt b hb _ (by omega) (by omega), ite_eq_right (by omega)]
      · by_cases ha_r : a.val = r
        · rw [hδ_α_r a ha _ ha_r]
          by_cases hb_r1 : b.val = r + 1
          · rw [hδ_α_r1 b hb _ hb_r1, ite_eq_left (by omega)]
            exact congrArg (fun k ↦ (p k).map) (Fin.ext (by omega))
          · by_cases hb_r3 : b.val = r + 3
            · rw [hδ_α_r3 b hb _ hb_r3, ite_eq_right (by omega), ite_eq_left (by omega),
                ite_eq_left (by omega)]
            · rw [hδ_α_gt b hb _ (by omega) (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
        · by_cases ha_r1 : a.val = r + 1
          · rw [hδ_α_r1 a ha _ ha_r1]
            by_cases hb_r3 : b.val = r + 3
            · rw [hδ_α_r3 b hb _ hb_r3, ite_eq_right (by omega), ite_eq_left (by omega)]
              exact congrArg (fun k ↦ (p k).map) (Fin.ext (by omega))
            · rw [hδ_α_gt b hb _ (by omega) (by omega), ite_eq_left (Or.inl (by omega))]
              exact congrArg (fun k ↦ (p k).map) (Fin.ext (by omega))
          · by_cases ha_r3 : a.val = r + 3
            · rw [hδ_α_r3 a ha _ ha_r3, hδ_α_gt b hb _ (by omega) (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
                ite_eq_right (by omega)]
            · rw [hδ_α_gt a ha _ (by omega) (by omega), hδ_α_gt b hb _ (by omega) (by omega),
                ite_eq_right (by omega), ite_eq_right (by omega)]
    let U : (Δ[m + 4] : SSet.{u}) ⟶ X := hα.liftOfKanComplex
    let w' : (Δ[m + 3] : SSet.{u}) ⟶ X := SSet.stdSimplex.δ miss ≫ U
    let p' : Fin (m + 4) → X.PtSimplex (m + 2) x := fun j ↦
      if j.val = r then .const
      else if j.val = r + 2 then s
      else p j
    have hpw' : ∀ j : Fin (m + 4), SSet.stdSimplex.δ j ≫ w' = (p' j).map := by
      intro j
      dsimp only [w', p']
      by_cases hj : j.val < r + 2
      · let missPred : Fin (m + 4) := ⟨r + 1, by omega⟩
        have hmiss_eq : miss = missPred.succ := Fin.ext (by simp [miss, missPred])
        have hle : j ≤ missPred := by change j.val ≤ r + 1; omega
        have hne : j.castSucc ≠ miss := by
          intro h; have := congrArg Fin.val h; simp [miss] at this; omega
        rw [hmiss_eq, SSet.stdSimplex.δ_comp_δ_assoc hle, hα.δ_liftOfKanComplex j.castSucc hne]
        have hjcast_val : j.castSucc.val = j.val := rfl
        have hmp_val : missPred.val = r + 1 := rfl
        by_cases hjr : j.val < r
        · rw [hδ_α_lt _ hne _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            hzero j hjr]; rfl
        · by_cases hjeq : j.val = r
          · rw [hδ_α_r _ hne _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_left hjeq]; rfl
          · have hj1 : j.val = r + 1 := by omega
            rw [hδ_α_r1 _ hne _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            exact congrArg (fun k ↦ (p k).map) (Fin.ext (by omega))
      · let miss4 : Fin (m + 4) := ⟨r + 2, by omega⟩
        have hmiss_cast : miss4.castSucc = miss := Fin.ext rfl
        have hle : miss4 ≤ j := by change r + 2 ≤ j.val; omega
        have hne : j.succ ≠ miss := by
          intro h; have := congrArg Fin.val h; simp [miss] at this; omega
        have hδ' : SSet.stdSimplex.δ j ≫ SSet.stdSimplex.δ miss =
            SSet.stdSimplex.δ miss4 ≫ SSet.stdSimplex.δ j.succ := by
          rw [← hmiss_cast]
          exact (SSet.stdSimplex.δ_comp_δ (i := miss4) (j := j) hle).symm
        rw [reassoc_of% hδ', hα.δ_liftOfKanComplex j.succ hne]
        have hjsucc_val : j.succ.val = j.val + 1 := Fin.val_succ j
        have hm4_val : miss4.val = r + 2 := rfl
        by_cases hj2 : j.val = r + 2
        · rw [hδ_α_r3 _ hne _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hj2]
        · have hj3 : r + 3 ≤ j.val := by omega
          have hlt' : j.succ.val - 1 < m + 4 := by simp
          rw [hδ_α_gt _ hne _ (by omega) hlt', ite_eq_left (Or.inr hm4_val),
            ite_eq_right (by omega), ite_eq_right (by omega)]
          exact congrArg (fun k ↦ (p k).map) (Fin.ext (by simp))
    have hzero' : ∀ j : Fin (m + 4), j.val < r + 1 → p' j = .const := by
      intro j hj
      dsimp only [p']
      by_cases hjeq : j.val = r
      · rw [ite_eq_left hjeq]
      · rw [ite_eq_right hjeq, ite_eq_right (by omega)]
        exact hzero j (by omega)
    have hih := ih (r + 1) (by omega) w' p' hpw' hzero'
    have hdiff : ∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) •
        (HigherPi.mk (SSet.KanComplex.π.mk (p' j)) : HigherPi m X x) =
        ∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) •
        (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) := by
      have hpair : ∀ f : Fin (m + 4) → HigherPi m X x,
          ∑ j : Fin (m + 4), f j = f j_r + f j_r2 +
            ∑ j ∈ (Finset.univ.erase j_r).erase j_r2, f j := by
        intro f
        have h1 : j_r2 ∈ Finset.univ.erase j_r := Finset.mem_erase.2 ⟨by simp [j_r, j_r2], by simp⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_r),
          ← Finset.add_sum_erase _ _ h1, add_assoc]
      rw [hpair, hpair]
      have hrest : ∑ j ∈ (Finset.univ.erase j_r).erase j_r2,
          (-1 : ℤ) ^ (j : ℕ) • (HigherPi.mk (SSet.KanComplex.π.mk (p' j)) : HigherPi m X x) =
          ∑ j ∈ (Finset.univ.erase j_r).erase j_r2,
          (-1 : ℤ) ^ (j : ℕ) • (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        have hne1 : j.val ≠ r := fun h ↦ hj.2 (Fin.ext h)
        have hne2 : j.val ≠ r + 2 := fun h ↦ hj.1 (Fin.ext h)
        simp [p', hne1, hne2]
      rw [hrest]
      congr 1
      have hp'r : p' j_r = .const := by simp [p', j_r]
      have hp'r2 : p' j_r2 = s := by simp [p', j_r2]
      have hsgn : (-1 : ℤ) ^ (j_r2 : ℕ) = (-1 : ℤ) ^ (j_r : ℕ) := by
        change (-1 : ℤ) ^ (r + 2) = (-1 : ℤ) ^ r
        rw [pow_succ, pow_succ]; ring
      have hadd_s : (HigherPi.mk (SSet.KanComplex.π.mk s) : HigherPi m X x) =
          HigherPi.mk (SSet.KanComplex.π.mk (p j_r2)) +
          HigherPi.mk (SSet.KanComplex.π.mk (p j_r)) :=
        congrArg HigherPi.mk hs_eq
      rw [hp'r, hp'r2, higherPi_mk_const, smul_zero, zero_add, hadd_s, smul_add, hsgn, add_comm]
    rw [← hdiff]
    exact hih

/-- **Alternating face-sum identity in `π_{m + 2}(X, x)`**: for any Kan complex `X` and any
`(m + 3)`-simplex `w` whose faces are pointed `(m + 2)`-simplices `p j`, the alternating sum of
their homotopy classes vanishes in `HigherPi m X x`. -/
theorem alternatingFaceSum_pi_eq_zero [SSet.KanComplex X]
    (w : (Δ[m + 3] : SSet.{u}) ⟶ X) (p : Fin (m + 4) → X.PtSimplex (m + 2) x)
    (hpw : ∀ j : Fin (m + 4), SSet.stdSimplex.δ j ≫ w = (p j).map) :
    ∑ j : Fin (m + 4), (-1 : ℤ) ^ (j : ℕ) •
      (HigherPi.mk (SSet.KanComplex.π.mk (p j)) : HigherPi m X x) = 0 :=
  alternatingFaceSum_pi_eq_zero_aux (m + 1) 0 (by omega) w p hpw (fun _ h ↦ by omega)

end HigherPi

/-! ### Normalized Simplicial Eilenberg–MacLane Path Fibration `PK(A, k + 1) ⟶ K(A, k + 1)` -/

section EilenbergMacLane

variable (A : Type u) [AddCommGroup A]

/-- Cone at vertex `0` of a simplicial operator `u : ⦋r⦌ ⟶ ⦋n⦌`: sends `0 ↦ 0` and
`t.succ ↦ u t`. -/
private def cone0 {r n : ℕ} (u : (⦋r⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (⦋r + 1⦌ : SimplexCategory) ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun t ↦ t.cases 0 (fun s ↦ u.toOrderHom s)
      monotone' := by
        intro a b hab
        cases a using Fin.cases with
        | zero => exact Fin.zero_le _
        | succ a' =>
          cases b using Fin.cases with
          | zero => exact absurd hab (by simp)
          | succ b' => exact u.toOrderHom.monotone (by simpa using hab) }

private lemma δ_zero_comp_cone0 {r n : ℕ} (u : (⦋r⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    SimplexCategory.δ 0 ≫ cone0 u = u := by
  apply SimplexCategory.Hom.ext
  exact OrderHom.ext _ _ (funext fun _ ↦ rfl)

private lemma δ_succ_comp_cone0 {r n : ℕ} (u : (⦋r + 1⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (i : Fin (r + 2)) :
    SimplexCategory.δ i.succ ≫ cone0 u = cone0 (SimplexCategory.δ i ≫ u) := by
  apply SimplexCategory.Hom.ext
  refine OrderHom.ext _ _ (funext fun t ↦ ?_)
  cases t using Fin.cases with
  | zero => rfl
  | succ t' =>
    change (cone0 u).toOrderHom (i.succ.succAbove t'.succ) = u.toOrderHom (i.succAbove t')
    rw [Fin.succ_succAbove_succ]
    rfl

private lemma not_injective_cone0 {r n : ℕ} {u : (⦋r⦌ : SimplexCategory) ⟶ ⦋n⦌}
    (hu : ¬ Function.Injective u.toOrderHom) :
    ¬ Function.Injective (cone0 u).toOrderHom := by
  intro hinj
  apply hu
  intro a b hab
  have h := hinj (show (cone0 u).toOrderHom a.succ = (cone0 u).toOrderHom b.succ from hab)
  exact Fin.succ_inj.1 h

/-- Additive subgroup of normalized `k`-cochains in `((⦋k⦌ ⟶ n) → A)`. -/
@[expose]
def pathEMSubgroup (k : ℕ) (n : SimplexCategory) :
    AddSubgroup (((⦋k⦌ : SimplexCategory) ⟶ n) → A) where
  carrier := { α | ∀ u, ¬ Function.Injective u.toOrderHom → α u = 0 }
  add_mem' {a b} ha hb u hu := by change a u + b u = 0; rw [ha u hu, hb u hu, add_zero]
  zero_mem' _ _ := rfl
  neg_mem' {a} ha u hu := by change -(a u) = 0; rw [ha u hu, neg_zero]

/-- Additive subgroup of normalized `(k + 1)`-cocycles in `((⦋k + 1⦌ ⟶ n) → A)`. -/
@[expose]
def emSpaceSubgroup (k : ℕ) (n : SimplexCategory) :
    AddSubgroup (((⦋k + 1⦌ : SimplexCategory) ⟶ n) → A) where
  carrier :=
    { β | (∀ u, ¬ Function.Injective u.toOrderHom → β u = 0) ∧
          (∀ v : (⦋k + 2⦌ : SimplexCategory) ⟶ n,
            ∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • β (SimplexCategory.δ i ≫ v) = 0) }
  add_mem' {a b} ha hb :=
    ⟨fun u hu ↦ by change a u + b u = 0; rw [ha.1 u hu, hb.1 u hu, add_zero],
     fun v ↦ by
       change ∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) •
         (a (SimplexCategory.δ i ≫ v) + b (SimplexCategory.δ i ≫ v)) = 0
       simp only [smul_add, Finset.sum_add_distrib, ha.2 v, hb.2 v, add_zero]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ ↦ by simp⟩
  neg_mem' {a} ha :=
    ⟨fun u hu ↦ by change -(a u) = 0; rw [ha.1 u hu, neg_zero],
     fun v ↦ by
       change ∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) • -(a (SimplexCategory.δ i ≫ v)) = 0
       simp only [smul_neg, Finset.sum_neg_distrib, ha.2 v, neg_zero]⟩

/-- Underlying carrier of `pathEM A k` in degree `n`. -/
abbrev PathEMObj (k : ℕ) (n : SimplexCategory) : Type u :=
  pathEMSubgroup A k n

/-- Underlying carrier of `emSpace A k` in degree `n`. -/
abbrev EMSpaceObj (k : ℕ) (n : SimplexCategory) : Type u :=
  emSpaceSubgroup A k n

/-- Normalized `k`-cochain simplicial abelian group `PK(A, k + 1)` whose `n`-simplices are
functions `(⦋k⦌ ⟶ ⦋n⦌) → A` vanishing on non-injective operators. -/
@[expose]
def pathEM (k : ℕ) : SSet.{u} where
  obj n := PathEMObj A k n.unop
  map f := TypeCat.ofHom fun α ↦
    ⟨fun u ↦ α.1 (u ≫ f.unop), fun u hu ↦ α.2 (u ≫ f.unop) fun hinj ↦ hu fun a b hab ↦
      hinj (by change f.unop.toOrderHom (u.toOrderHom a) = f.unop.toOrderHom (u.toOrderHom b)
               rw [hab])⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro α
    apply Subtype.ext
    funext u
    change α.1 (u ≫ 𝟙 _) = α.1 u
    rw [Category.comp_id]
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro α
    apply Subtype.ext
    funext u
    change α.1 (u ≫ (_ ≫ _)) = α.1 ((u ≫ _) ≫ _)
    rw [Category.assoc]

/-- Normalized `(k + 1)`-cocycle simplicial abelian group `K(A, k + 1)` whose `n`-simplices are
functions `(⦋k + 1⦌ ⟶ ⦋n⦌) → A` vanishing on non-injective operators and satisfying the cocycle
condition on all `⦋k + 2⦌ ⟶ ⦋n⦌`. -/
@[expose]
def emSpace (k : ℕ) : SSet.{u} where
  obj n := EMSpaceObj A k n.unop
  map f := TypeCat.ofHom fun β ↦
    ⟨fun u ↦ β.1 (u ≫ f.unop),
      ⟨fun u hu ↦ β.2.1 (u ≫ f.unop) fun hinj ↦ hu fun a b hab ↦
        hinj (by change f.unop.toOrderHom (u.toOrderHom a) = f.unop.toOrderHom (u.toOrderHom b)
                 rw [hab]),
       fun v ↦ by
         simpa [Category.assoc] using β.2.2 (v ≫ f.unop)⟩⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro β
    apply Subtype.ext
    funext u
    change β.1 (u ≫ 𝟙 _) = β.1 u
    rw [Category.comp_id]
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro β
    apply Subtype.ext
    funext u
    change β.1 (u ≫ (_ ≫ _)) = β.1 ((u ≫ _) ≫ _)
    rw [Category.assoc]

instance (k : ℕ) (n : SimplexCategoryᵒᵖ) : AddCommGroup ((pathEM A k).obj n) :=
  inferInstanceAs (AddCommGroup (pathEMSubgroup A k n.unop))

instance (k : ℕ) (n : SimplexCategoryᵒᵖ) : AddCommGroup ((emSpace A k).obj n) :=
  inferInstanceAs (AddCommGroup (emSpaceSubgroup A k n.unop))

/-- A non-injective monotone map `Fin (k + 2) →o Fin (n + 1)` has two adjacent equal values. -/
private lemma exists_adjacent_eq_of_not_injective {k n : ℕ}
    (u : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋n⦌) (hu : ¬ Function.Injective u.toOrderHom) :
    ∃ j : Fin (k + 1), u.toOrderHom j.castSucc = u.toOrderHom j.succ := by
  by_contra h
  push Not at h
  have hlt : ∀ j : Fin (k + 1), u.toOrderHom j.castSucc < u.toOrderHom j.succ := fun j ↦
    lt_of_le_of_ne (u.toOrderHom.monotone (Fin.castSucc_le_succ j)) (h j)
  have hstrict : StrictMono u.toOrderHom := by
    intro a b hab
    induction b using Fin.induction with
    | zero => exact absurd hab (Fin.not_lt_zero _)
    | succ b' ih =>
      have hle : a.val ≤ b'.val := Nat.lt_succ_iff.1 hab
      rcases hle.eq_or_lt with h1 | h1
      · have ha : a = b'.castSucc := Fin.ext h1
        rw [ha]; exact hlt b'
      · exact lt_trans (ih h1) (hlt b')
  exact hu hstrict.injective

/-- The simplicial coboundary of a normalized `k`-cochain vanishes on non-injective operators. -/
private lemma coboundary_eq_zero_of_not_injective {k n : ℕ}
    (α : PathEMObj A k ⦋n⦌) (u : (⦋k + 1⦌ : SimplexCategory) ⟶ ⦋n⦌)
    (hu : ¬ Function.Injective u.toOrderHom) :
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u) = 0 := by
  obtain ⟨j, hj⟩ := exists_adjacent_eq_of_not_injective u hu
  have hδeq : SimplexCategory.δ j.castSucc ≫ u = SimplexCategory.δ j.succ ≫ u := by
    apply SimplexCategory.Hom.ext
    refine OrderHom.ext _ _ (funext fun t ↦ ?_)
    change u.toOrderHom (j.castSucc.succAbove t) = u.toOrderHom (j.succ.succAbove t)
    by_cases ht : t.castSucc < j.castSucc
    · rw [Fin.succAbove_of_castSucc_lt _ _ ht,
        Fin.succAbove_of_castSucc_lt _ _ (lt_trans ht (Fin.castSucc_lt_succ (i := j)))]
    · by_cases hteq : t = j
      · subst hteq
        rw [Fin.succAbove_of_le_castSucc _ _ le_rfl,
          Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ (i := t)), hj]
      · have hgt : j.succ ≤ t.castSucc := by grind
        rw [Fin.succAbove_of_le_castSucc _ _ (le_trans (Fin.castSucc_le_succ j) hgt),
          Fin.succAbove_of_le_castSucc _ _ hgt]
  have hother : ∀ i : Fin (k + 2), i ≠ j.castSucc → i ≠ j.succ →
      α.1 (SimplexCategory.δ i ≫ u) = 0 := by
    intro i hi1 hi2
    apply α.2
    intro hinj
    by_cases hlt : i < j.castSucc
    · have hjpos : 0 < j.val := by
        have : i.val < j.val := hlt
        omega
      let a : Fin (k + 1) := ⟨j.val - 1, by omega⟩
      have h1 : i.succAbove a = j.castSucc := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by
          change i.val ≤ j.val - 1; have : i.val < j.val := hlt; omega)]
        exact Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have h2 : i.succAbove j = j.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt hlt)]
      have hval : (SimplexCategory.δ i ≫ u).toOrderHom a =
          (SimplexCategory.δ i ≫ u).toOrderHom j := by
        change u.toOrderHom (i.succAbove a) = u.toOrderHom (i.succAbove j)
        rw [h1, h2, hj]
      have haj : a.val = j.val := congrArg Fin.val (hinj hval)
      change j.val - 1 = j.val at haj
      omega
    · have hgt : j.succ < i := by grind
      have hj1 : j.val + 1 < k + 1 := by
        have hi_lt : i.val < k + 2 := i.isLt
        have hgt' : j.val + 1 < i.val := hgt
        omega
      let b : Fin (k + 1) := ⟨j.val + 1, hj1⟩
      have h1 : i.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_succ (i := j)) hgt)
      have h2 : i.succAbove b = j.succ :=
        Fin.succAbove_of_castSucc_lt _ _ hgt
      have hval : (SimplexCategory.δ i ≫ u).toOrderHom j =
          (SimplexCategory.δ i ≫ u).toOrderHom b := by
        change u.toOrderHom (i.succAbove j) = u.toOrderHom (i.succAbove b)
        rw [h1, h2, hj]
      have hjb : j.val = b.val := congrArg Fin.val (hinj hval)
      change j.val = j.val + 1 at hjb
      omega
  have hsub : ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u) =
      ∑ i ∈ ({j.castSucc, j.succ} : Finset (Fin (k + 2))),
        (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hother i hi.1 hi.2, smul_zero]
  rw [hsub, Finset.sum_pair (Fin.castSucc_lt_succ (i := j)).ne, hδeq]
  have hsgn : (-1 : ℤ) ^ (j.succ : ℕ) = -((-1 : ℤ) ^ (j.castSucc : ℕ)) := by
    simp [pow_succ]
  rw [hsgn, neg_zsmul, add_neg_cancel]

/-- Standard `d² = 0` identity for alternating face sums of any function on `(⦋k⦌ ⟶ ⦋n⦌)`. -/
private lemma coboundary_coboundary_eq_zero {k n : ℕ}
    (f : ((⦋k⦌ : SimplexCategory) ⟶ ⦋n⦌) → A) (v : (⦋k + 2⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    ∑ i : Fin (k + 3), (-1 : ℤ) ^ (i : ℕ) •
      (∑ j : Fin (k + 2), (-1 : ℤ) ^ (j : ℕ) •
        f (SimplexCategory.δ j ≫ SimplexCategory.δ i ≫ v)) = 0 := by
  simp_rw [Finset.smul_sum, ← mul_zsmul]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ
  let S_lt := S.filter fun p ↦ p.1.val ≤ p.2.val
  let S_gt := S.filter fun p ↦ ¬ (p.1.val ≤ p.2.val)
  have hsplit : ∑ p ∈ S, ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      f (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 ≫ v) =
      (∑ p ∈ S_lt, ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
        f (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 ≫ v)) +
      (∑ p ∈ S_gt, ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
        f (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 ≫ v)) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1.val ≤ p.2.val)]
  change ∑ p ∈ S, _ = 0
  rw [hsplit]
  have hbij : ∑ p ∈ S_gt, ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
      f (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 ≫ v) =
      -(∑ p ∈ S_lt, ((-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ)) •
        f (SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 ≫ v)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp ↦ (p.2.castSucc, p.1.pred (by
        simp only [S_gt, Finset.mem_filter] at hp; grind))) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_lt, S_gt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have h1 : (p.1.pred (by grind)).val = p.1.val - 1 := Fin.val_pred p.1 _
      have h2 : p.2.castSucc.val = p.2.val := rfl
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Prod.mk.injEq] at heq
      ext
      · have h1 := congrArg Fin.val heq.2
        simp only [S_gt, Finset.mem_filter] at hp₁ hp₂
        rw [Fin.val_pred, Fin.val_pred] at h1; omega
      · exact congrArg Fin.val (Fin.castSucc_injective _ heq.1)
    · intro q hq
      simp only [S_lt, S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hq2lt : q.2.val < k + 2 := q.2.isLt
      refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [S_gt, S, Finset.mem_filter, Finset.mem_univ, true_and]
        have : q.2.succ.val = q.2.val + 1 := Fin.val_succ q.2
        omega
      · ext <;> simp
    · intro p hp
      simp only [S_gt, Finset.mem_filter] at hp
      have hδ : SimplexCategory.δ (p.1.pred (by grind)) ≫ SimplexCategory.δ p.2.castSucc =
          SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1 := by
        have h := SimplexCategory.δ_comp_δ (n := k) (i := p.2)
          (j := p.1.pred (by grind)) (by
            rw [Fin.le_def, Fin.val_pred]; omega)
        simpa [Fin.succ_pred] using h.symm
      rw [← Category.assoc, ← Category.assoc, hδ]
      have hsgn : (-1 : ℤ) ^ (p.1 : ℕ) * (-1 : ℤ) ^ (p.2 : ℕ) =
          -((-1 : ℤ) ^ (p.2.castSucc : ℕ) * (-1 : ℤ) ^ ((p.1.pred (by grind)) : ℕ)) := by
        have hp1 : p.1.val = (p.1.pred (by grind)).val + 1 := by
          rw [Fin.val_pred]; omega
        rw [hp1, pow_succ, Fin.val_castSucc]; ring
      rw [hsgn, neg_zsmul]
  rw [hbij, add_neg_cancel]

/-- The coboundary morphism `emCoboundary A k : pathEM A k ⟶ emSpace A k` of normalized
simplicial abelian groups. -/
def emCoboundary (k : ℕ) : pathEM A k ⟶ emSpace A k where
  app n := TypeCat.ofHom fun α ↦
    ⟨fun u ↦ ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u),
      ⟨fun u hu ↦ by
         cases n with | op n =>
         induction n using SimplexCategory.rec with | _ m
         exact coboundary_eq_zero_of_not_injective A α u hu,
       fun v ↦ by
         cases n with | op n =>
         induction n using SimplexCategory.rec with | _ m
         exact coboundary_coboundary_eq_zero A α.1 v⟩⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro α
    apply Subtype.ext
    funext u
    change ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 ((SimplexCategory.δ i ≫ u) ≫ f.unop) =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u ≫ f.unop)
    simp_rw [Category.assoc]

/-- Pointwise formula for the simplicial coboundary `emCoboundary A k`. -/
@[simp]
theorem emCoboundary_app_apply (k : ℕ) (n : SimplexCategoryᵒᵖ) (α : (pathEM A k).obj n)
    (u : (⦋k + 1⦌ : SimplexCategory) ⟶ n.unop) :
    ((emCoboundary A k).app n α).1 u =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u) := by
  rfl

/-- The simplicial coboundary `emCoboundary A k : pathEM A k ⟶ emSpace A k` is degreewise
surjective (via the cone homotopy at vertex `0`). -/
theorem emCoboundary_surjective (k : ℕ) (n : ℕ) :
    Function.Surjective ((emCoboundary A k).app (op ⦋n⦌)) := by
  intro β
  let α : (pathEM A k).obj (op ⦋n⦌) :=
    ⟨fun u ↦ β.1 (cone0 u), fun u hu ↦ β.2.1 (cone0 u) (not_injective_cone0 hu)⟩
  refine ⟨α, Subtype.ext (funext fun u ↦ ?_)⟩
  change ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u) = β.1 u
  have hcoc := β.2.2 (cone0 u)
  rw [Fin.sum_univ_succ] at hcoc
  simp only [Fin.val_zero, pow_zero, one_zsmul, δ_zero_comp_cone0, Fin.val_succ,
    δ_succ_comp_cone0] at hcoc
  have hneg : ∑ i : Fin (k + 2), (-1 : ℤ) ^ ((i : ℕ) + 1) • β.1 (cone0 (SimplexCategory.δ i ≫ u)) =
      -(∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 (SimplexCategory.δ i ≫ u)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ, mul_neg, mul_one, neg_zsmul]
  rw [hneg] at hcoc
  exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hcoc)).symm

/-- The coboundary `emCoboundary A k : pathEM A k ⟶ emSpace A k` is a Kan fibration. -/
instance fibration_emCoboundary (k : ℕ) : Fibration (emCoboundary A k) :=
  CategoryTheory.NatTrans.fibration_of_addGroup_of_surjective (emCoboundary A k)
    (fun _ _ _ _ _ ↦ Subtype.ext (funext fun _ ↦ rfl))
    (fun _ α β ↦ Subtype.ext (funext fun u ↦ by
      change ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • (α.1 _ + β.1 _) =
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • α.1 _) +
        (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • β.1 _)
      simp_rw [smul_add, Finset.sum_add_distrib]))
    (fun n ↦ emCoboundary_surjective A k (n + 1))

end EilenbergMacLane

end PaperLib.BoundedCohomology

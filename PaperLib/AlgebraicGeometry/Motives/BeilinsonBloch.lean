/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.LSeries.Continuation

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The Beilinson–Bloch Conjecture for Chow Motives

Canonical `Prop` formulation of the Beilinson–Bloch conjecture for a Chow-motive direct summand
cut out by a correspondence projector, following the `Mathlib` `RiemannHypothesis` and `TauCeti`
`WeierstrassCurve.BirchSwinnertonDyer` pattern. All projection lemmas, conditional consequences,
`ℚ`-tensor rank transport results, and internal sharpness checks in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.BeilinsonBlochConjectureForMotive`: canonical `Prop` asserting finite
  generation of `CH_hom` over `ℤ`, analytic continuation of the Dirichlet series `a_L` to a
  connected open neighborhood of `s = i`, and the `ℕ∞`-valued vanishing-order identity
  `analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)`.
* `PaperLib.CategoryTheory.BeilinsonBlochFullConjectureForMotive`: strengthened form asserting
  entire analytic continuation on `Set.univ` together with a completed functional equation
  `s ↔ 2i - s`.

## Main results

Inside `PaperLib.CategoryTheory`:

* `BeilinsonBlochFullConjectureForMotive.toBeilinsonBlochConjectureForMotive`: implication from
  the full conjecture to the local vanishing-order form, together with projections `finite`,
  `isContinuationOn`, `functional_eq`, and `analyticOrderAt_eq`.
* `finrank_eq_of_ratTensor_linearEquiv`,
  `BeilinsonBlochConjectureForMotive.congr_of_ratTensor_linearEquiv`: invariance of
  `Module.finrank ℤ` and of the Beilinson–Bloch predicate under `ℚ`-linear equivalences after
  rationalization.
* `BeilinsonBlochConjectureForMotive.finite`,
  `BeilinsonBlochConjectureForMotive.exists_isContinuationOn`,
  `BeilinsonBlochConjectureForMotive.analyticOrderAt_eq`,
  `BeilinsonBlochConjectureForMotive.analyticOrderNatAt_eq_finrank`,
  `BeilinsonBlochConjectureForMotive.apply_ne_zero_iff`,
  `BeilinsonBlochConjectureForMotive.finite_of_apply_ne_zero`: structural projections,
  natural-number vanishing order, nonvanishing criterion, and finiteness of `CH_hom` when
  `L i ≠ 0`.

## References

* S. Bloch, *Algebraic cycles and values of L-functions*, Journal für die reine und angewandte
  Mathematik **350** (1984), 94–108, doi:10.1515/crll.1984.350.94.
* A. A. Beilinson, *Height pairing between algebraic cycles*, in *K-Theory, Arithmetic and
  Geometry* (Moscow, 1984–1986), Lecture Notes in Mathematics, vol. 1289, Springer, Berlin, 1987,
  pp. 1–25, doi:10.1007/BFb0078365, ISBN 978-3-540-18571-0.
* U. Jannsen, *Mixed Motives and Algebraic K-Theory*, Lecture Notes in Mathematics, vol. 1400,
  Springer, Berlin, 1990, doi:10.1007/bfb0085080.
* Y. André, *Une introduction aux motifs (motifs purs, motifs mixtes, périodes)*, Panoramas et
  Synthèses **17**, Société Mathématique de France, Paris, 2004, ISBN 978-2-85629-164-1.
* J. Murre, J. Nagel, and C. Peters, *Lectures on the Theory of Pure Motives*, University Lecture
  Series, vol. 61, American Mathematical Society, 2013, doi:10.1090/ulect/061.

## Tags

Beilinson–Bloch conjecture, Chow motives, L-series, analytic continuation, vanishing order
-/

public section

namespace PaperLib.CategoryTheory

open scoped TensorProduct

section Definitions

/-- **The Beilinson–Bloch conjecture for a Chow motive summand**:
the homologically trivial Chow group `CH_hom` is finitely generated over `ℤ`, the `L`-series `a_L`
admits an analytic continuation `L` to a connected open neighborhood of `s = i`, and the order of
vanishing of `L` at `s = i` in `ℕ∞` equals the rank `Module.finrank ℤ CH_hom`.

Working in `ℕ∞` (`analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)`) rather than `ℕ` ensures
that a continuation identically zero on a connected neighborhood (`analyticOrderAt = ⊤`) cannot
falsely match a finite rank. -/
@[expose] def BeilinsonBlochConjectureForMotive (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) : Prop :=
  Module.Finite ℤ CH_hom ∧
  (∃ U : Set ℂ, LSeries.IsContinuationOn a_L L U ∧ (i : ℂ) ∈ U) ∧
  analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)

/-- Definitional unfolding of `PaperLib.CategoryTheory.BeilinsonBlochConjectureForMotive`. -/
theorem beilinsonBlochConjectureForMotive_def (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) :
    BeilinsonBlochConjectureForMotive CH_hom a_L L i =
      (Module.Finite ℤ CH_hom ∧
      (∃ U : Set ℂ, LSeries.IsContinuationOn a_L L U ∧ (i : ℂ) ∈ U) ∧
      analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)) := rfl

/-- Logical equivalence unfolding `PaperLib.CategoryTheory.BeilinsonBlochConjectureForMotive`. -/
theorem beilinsonBlochConjectureForMotive_iff (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) :
    BeilinsonBlochConjectureForMotive CH_hom a_L L i ↔
      Module.Finite ℤ CH_hom ∧
      (∃ U : Set ℂ, LSeries.IsContinuationOn a_L L U ∧ (i : ℂ) ∈ U) ∧
      analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞) := Iff.rfl

/-- **Full Beilinson–Bloch conjecture with entire continuation and functional equation**:
in addition to `BeilinsonBlochConjectureForMotive`, `L` continues analytically to all of `ℂ` and
satisfies a functional equation `L(s) γ(s) = ε L*(2i - s) γ*(2i - s)` relating `s` and `2i - s`. -/
@[expose] def BeilinsonBlochFullConjectureForMotive (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) (γ γDual LDual : ℂ → ℂ) (ε : ℂ) : Prop :=
  Module.Finite ℤ CH_hom ∧
  LSeries.IsContinuationOn a_L L Set.univ ∧
  (∀ s : ℂ, L s * γ s = ε * (LDual (2 * (i : ℂ) - s) * γDual (2 * (i : ℂ) - s))) ∧
  analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)

/-- Definitional unfolding of `PaperLib.CategoryTheory.BeilinsonBlochFullConjectureForMotive`. -/
theorem beilinsonBlochFullConjectureForMotive_def (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) (γ γDual LDual : ℂ → ℂ) (ε : ℂ) :
    BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε =
      (Module.Finite ℤ CH_hom ∧
      LSeries.IsContinuationOn a_L L Set.univ ∧
      (∀ s : ℂ, L s * γ s = ε * (LDual (2 * (i : ℂ) - s) * γDual (2 * (i : ℂ) - s))) ∧
      analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞)) := rfl

/-- Logical equivalence unfolding
`PaperLib.CategoryTheory.BeilinsonBlochFullConjectureForMotive`. -/
theorem beilinsonBlochFullConjectureForMotive_iff (CH_hom : Type*) [AddCommGroup CH_hom]
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) (γ γDual LDual : ℂ → ℂ) (ε : ℂ) :
    BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε ↔
      Module.Finite ℤ CH_hom ∧
      LSeries.IsContinuationOn a_L L Set.univ ∧
      (∀ s : ℂ, L s * γ s = ε * (LDual (2 * (i : ℂ) - s) * γDual (2 * (i : ℂ) - s))) ∧
      analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞) := Iff.rfl

namespace BeilinsonBlochFullConjectureForMotive

/-- Under the full Beilinson–Bloch conjecture, `CH_hom` is finitely generated over `ℤ`. -/
theorem finite {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    {γ γDual LDual : ℂ → ℂ} {ε : ℂ}
    (h : BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε) :
    Module.Finite ℤ CH_hom := h.1

/-- Under the full Beilinson–Bloch conjecture, `L` continues analytically to all of `ℂ`. -/
theorem isContinuationOn {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ}
    {i : ℤ} {γ γDual LDual : ℂ → ℂ} {ε : ℂ}
    (h : BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε) :
    LSeries.IsContinuationOn a_L L Set.univ := h.2.1

/-- Under the full Beilinson–Bloch conjecture, `L` satisfies the completed functional equation
relating `s` and `2i - s`. -/
theorem functional_eq {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    {γ γDual LDual : ℂ → ℂ} {ε : ℂ}
    (h : BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε) :
    ∀ s : ℂ, L s * γ s = ε * (LDual (2 * (i : ℂ) - s) * γDual (2 * (i : ℂ) - s)) := h.2.2.1

/-- Under the full Beilinson–Bloch conjecture, the `ℕ∞`-valued vanishing order of `L` at `s = i`
equals `Module.finrank ℤ CH_hom`. -/
theorem analyticOrderAt_eq {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ}
    {i : ℤ} {γ γDual LDual : ℂ → ℂ} {ε : ℂ}
    (h : BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε) :
    analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞) := h.2.2.2

/-- The full Beilinson–Bloch conjecture (entire continuation with functional equation) implies
the local rank–vanishing-order form `PaperLib.CategoryTheory.BeilinsonBlochConjectureForMotive`. -/
theorem toBeilinsonBlochConjectureForMotive
    {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    {γ γDual LDual : ℂ → ℂ} {ε : ℂ}
    (h : BeilinsonBlochFullConjectureForMotive CH_hom a_L L i γ γDual LDual ε) :
    BeilinsonBlochConjectureForMotive CH_hom a_L L i :=
  ⟨h.finite, ⟨Set.univ, h.isContinuationOn, Set.mem_univ _⟩, h.analyticOrderAt_eq⟩

end BeilinsonBlochFullConjectureForMotive

end Definitions

section ConditionalProperties

/-- Any `ℚ`-linear equivalence `(ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B)` between rationalizations of
additive commutative groups preserves `Module.finrank ℤ`. -/
theorem finrank_eq_of_ratTensor_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B)) :
    Module.finrank ℤ A = Module.finrank ℤ B := by
  have hA : Module.finrank ℚ (ℚ ⊗[ℤ] A) = Module.finrank ℤ A :=
    (TensorProduct.isBaseChange ℤ A ℚ).finrank_eq
  have hB : Module.finrank ℚ (ℚ ⊗[ℤ] B) = Module.finrank ℤ B :=
    (TensorProduct.isBaseChange ℤ B ℚ).finrank_eq
  rw [← hA, ← hB, e.finrank_eq]

namespace BeilinsonBlochConjectureForMotive

/-- Under the Beilinson–Bloch predicate, `CH_hom` is finitely generated over `ℤ`. -/
theorem finite {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) :
    Module.Finite ℤ CH_hom := h.1

/-- Under the Beilinson–Bloch predicate, `a_L` admits an analytic continuation `L` to a
connected open neighborhood of `s = i`. -/
theorem exists_isContinuationOn {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ}
    {L : ℂ → ℂ} {i : ℤ} (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) :
    ∃ U : Set ℂ, LSeries.IsContinuationOn a_L L U ∧ (i : ℂ) ∈ U := h.2.1

/-- Under the Beilinson–Bloch predicate, the `ℕ∞`-valued vanishing order of `L` at `s = i`
equals `Module.finrank ℤ CH_hom`. -/
theorem analyticOrderAt_eq {CH_hom : Type*} [AddCommGroup CH_hom] {a_L : ℕ → ℂ} {L : ℂ → ℂ}
    {i : ℤ} (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) :
    analyticOrderAt L i = (Module.finrank ℤ CH_hom : ℕ∞) := h.2.2

/-- Under the Beilinson–Bloch predicate, the natural-number order of vanishing of `L` at `s = i`
equals `Module.finrank ℤ CH_hom`. -/
theorem analyticOrderNatAt_eq_finrank {CH_hom : Type*} [AddCommGroup CH_hom]
    {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) :
    analyticOrderNatAt L i = Module.finrank ℤ CH_hom := by
  rw [analyticOrderNatAt, h.analyticOrderAt_eq, ENat.toNat_natCast]

/-- Under the Beilinson–Bloch predicate, `L i ≠ 0` holds if and only if `CH_hom` has `ℤ`-rank
zero. -/
theorem apply_ne_zero_iff {CH_hom : Type*} [AddCommGroup CH_hom]
    {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) :
    L i ≠ 0 ↔ Module.finrank ℤ CH_hom = 0 := by
  obtain ⟨U, hU, hiU⟩ := h.exists_isContinuationOn
  rw [← Nat.cast_eq_zero (R := ℕ∞), ← h.analyticOrderAt_eq,
    (hU.analyticOnNhd (i : ℂ) hiU).analyticOrderAt_eq_zero]

/-- Under the Beilinson–Bloch predicate, nonvanishing `L i ≠ 0` implies finiteness of `CH_hom`. -/
theorem finite_of_apply_ne_zero {CH_hom : Type*} [AddCommGroup CH_hom]
    {a_L : ℕ → ℂ} {L : ℂ → ℂ} {i : ℤ}
    (h : BeilinsonBlochConjectureForMotive CH_hom a_L L i) (hne : L i ≠ 0) :
    Finite CH_hom := by
  have hfin : Module.Finite ℤ CH_hom := h.finite
  have hrk : Module.finrank ℤ CH_hom = 0 := h.apply_ne_zero_iff.mp hne
  exact Module.finite_of_fg_torsion CH_hom (Module.finrank_eq_zero_iff_isTorsion.mp hrk)

/-- Any `ℚ`-linear equivalence `(ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B)` between rationalizations of
finitely generated abelian groups preserves the Beilinson–Bloch predicate. -/
theorem congr_of_ratTensor_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : (ℚ ⊗[ℤ] A) ≃ₗ[ℚ] (ℚ ⊗[ℤ] B))
    (hA : Module.Finite ℤ A) (hB : Module.Finite ℤ B)
    (a_L : ℕ → ℂ) (L : ℂ → ℂ) (i : ℤ) :
    BeilinsonBlochConjectureForMotive A a_L L i ↔
      BeilinsonBlochConjectureForMotive B a_L L i := by
  simp only [beilinsonBlochConjectureForMotive_iff, finrank_eq_of_ratTensor_linearEquiv e,
    hA, hB, true_and]

end BeilinsonBlochConjectureForMotive

end ConditionalProperties

section Witnesses

private lemma not_finite_int_rat : ¬ Module.Finite ℤ ℚ := by
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  let D : ℤ := ∏ q ∈ s, (q.den : ℤ)
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ Int.natCast_pos.mpr q.pos
  have h_den : ∀ x ∈ Submodule.span ℤ (s : Set ℚ), ∃ k : ℤ, (D : ℚ) * x = k := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c, hc⟩ : (y.den : ℤ) ∣ D := Finset.dvd_prod_of_mem _ hy
      refine ⟨c * y.num, ?_⟩
      have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
      calc (D : ℚ) * y
          = (c : ℚ) * ((y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ))) := by
              rw [hc, Int.cast_mul, Int.cast_natCast, Rat.num_div_den]
              ring
        _ = ((c * y.num : ℤ) : ℚ) := by
              rw [mul_div_cancel₀ _ hy0, Int.cast_mul]
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨k₁, hk₁⟩ := ha
      obtain ⟨k₂, hk₂⟩ := hb
      exact ⟨k₁ + k₂, by rw [mul_add, hk₁, hk₂, Int.cast_add]⟩
    | smul n _ _ hx =>
      obtain ⟨k, hk⟩ := hx
      exact ⟨n * k, by rw [zsmul_eq_mul, mul_left_comm, hk, ← Int.cast_mul]⟩
  obtain ⟨k, hk⟩ := h_den (1 / (2 * (D : ℚ))) (hs.symm ▸ Submodule.mem_top)
  have hhalf : (1 : ℚ) / 2 = (k : ℚ) := by
    have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
    calc (1 : ℚ) / 2 = (D : ℚ) * (1 / (2 * (D : ℚ))) := by field_simp
      _ = k := hk
  have hk0 : (k : ℚ) < 1 := by linarith
  have hk1 : (0 : ℚ) < k := by linarith
  have hk0' : k < 1 := Int.cast_lt.mp hk0
  have hk1' : 0 < k := Int.cast_lt.mp hk1
  omega

/-- Internal positive witness (`ZMod 2` with constant continuation `L(s) = 1`) and negative
sharpness witnesses (`ℚ` non-finitely-generated over `ℤ`, `ℤ` positive rank, and `L = 0`
order-`⊤`). -/
private theorem beilinsonBloch_witnesses :
    let aUnit : ℕ → ℂ := fun n ↦ if n = 1 then 1 else 0
    BeilinsonBlochConjectureForMotive (ZMod 2) aUnit (fun _ ↦ 1) 1 ∧
    ¬ BeilinsonBlochConjectureForMotive ℚ aUnit (fun _ ↦ 1) 1 ∧
    ¬ BeilinsonBlochConjectureForMotive ℤ aUnit (fun _ ↦ 1) 1 ∧
    ¬ BeilinsonBlochConjectureForMotive (ZMod 2) aUnit (fun _ ↦ 0) 1 := by
  intro aUnit
  have hCont : LSeries.IsContinuationOn aUnit (fun _ : ℂ ↦ (1 : ℂ)) Set.univ := by
    refine ⟨isOpen_univ, isPreconnected_univ, analyticOnNhd_const, ⟨1, Set.mem_univ _, ?_⟩,
      fun s _ _ ↦ ?_⟩
    · have hSum0 : LSeriesSummable aUnit 0 := by
        refine summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_
        simp only [Finset.mem_singleton] at hn
        simp [LSeries.term, aUnit, hn]
      exact lt_of_le_of_lt hSum0.abscissaOfAbsConv_le (by norm_num)
    · simp only [LSeries, LSeries.term]
      symm
      exact (tsum_eq_single (1 : ℕ) fun n hn ↦ by
        split_ifs with h0
        · rfl
        · simp [aUnit, hn]).trans (by simp [aUnit])
  have hord1 : analyticOrderAt (fun _ : ℂ ↦ (1 : ℂ)) ((1 : ℤ) : ℂ) = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero
  have hZ2_tor : Module.IsTorsion ℤ (ZMod 2) := fun x ↦
    ⟨⟨2, by norm_num⟩,
      by change (2 : ℤ) • x = 0; rw [zsmul_eq_mul]; exact mul_eq_zero_of_left (by decide) x⟩
  have hZ2_rank : Module.finrank ℤ (ZMod 2) = 0 := hZ2_tor.finrank_eq_zero
  refine ⟨⟨inferInstance, ⟨Set.univ, hCont, Set.mem_univ _⟩, ?_⟩,
    fun hQ ↦ not_finite_int_rat hQ.1,
    fun hZ ↦ ?_,
    fun h0 ↦ ?_⟩
  · rw [hZ2_rank, Nat.cast_zero]; exact hord1
  · have h := hZ.2.2
    rw [Module.finrank_self, Nat.cast_one, hord1] at h
    exact absurd h (by decide)
  · have h := h0.2.2
    rw [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl, analyticOrderAt_zero, hZ2_rank] at h
    exact ENat.top_ne_natCast 0 h

end Witnesses

end PaperLib.CategoryTheory

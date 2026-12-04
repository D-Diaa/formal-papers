/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualJBW

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Monotone Completeness, Range Projections, and Exposed Minimal Projections in `Bidual A`

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), Chapters 4–5,
this module establishes:

1. **Order, monotone completeness, and strong convergence** in `Bidual A`:
   `IsPos φ ↔ ∀ ρ, IsJBState ρ → 0 ≤ φ.toDual ρ`, and bounded directed families in `Bidual A`
   admit least upper bounds approximated strongly in every state Hilbert space.
2. **Range projections and exposed pure states**: iterated square roots in `A` converge
   monotonically in `Bidual A` to a range projection `r`; any pure state `ω` uniquely exposed by
   `0 ≤ u ≤ 1` produces a minimal projection `e = 1 - r` satisfying `U_e φ = (φ.toDual ω) • e`.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §4.4–4.5 and §5.1.
-/

public section

noncomputable section

open Filter Topology CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone PaperLib.JBAlgebra.BidualJBW
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.BidualExposedFactor

/-! ### 1. Order, Monotone Completeness, and Strong Convergence in `Bidual A` -/

section MonotoneCompleteness

variable {A : Type*} [JBAlgebra A]

/-- Evaluating the identity element of `Bidual A` at a JB state gives `1`. -/
theorem bidual_one_apply_state {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) :
    (1 : Bidual A).toDual ρ = 1 := by
  change (Bidual.ofElem (1 : A)).toDual ρ = 1
  rw [Bidual.ofElem_apply, hρ.map_one]

/-- An element of `Bidual A` is positive if and only if it is nonnegative on all JB states of `A`.
-/
theorem isPos_bidual_iff (φ : Bidual A) :
    IsPos φ ↔ ∀ ρ : StrongDual ℝ A, IsJBState ρ → 0 ≤ φ.toDual ρ := by
  refine ⟨fun hφ ρ hρ ↦ ?_, fun hpos ↦ ?_⟩
  · rcases hφ with ⟨ψ, rfl⟩
    rw [bidual_mul_self_eq_sq, bidualSq_apply_state ψ hρ]
    exact sq_nonneg _
  · rw [isPos_iff_norm_smul_sub_le]
    refine Bidual.norm_le_of_forall_state (norm_nonneg φ) fun ρ hρ ↦ ?_
    rw [Bidual.toDual_sub, Bidual.toDual_smul, sub_apply, smul_apply, smul_eq_mul,
      bidual_one_apply_state hρ, mul_one]
    have h0 : 0 ≤ φ.toDual ρ := hpos ρ hρ
    have hle : φ.toDual ρ ≤ ‖φ‖ := by
      calc
        φ.toDual ρ ≤ |φ.toDual ρ| := le_abs_self _
        _ = ‖φ.toDual ρ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖φ.toDual‖ * ‖ρ‖ := φ.toDual.le_opNorm ρ
        _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg φ)
        _ = ‖φ‖ := mul_one _
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In any unital JB-algebra, `0 ≤ x ≤ 1` implies `x - x * x ≥ 0`. -/
theorem isPos_sub_mul_self_of_le_one {B : Type*} [JBAlgebra B] {x : B}
    (hx0 : IsPos x) (hx1 : IsPos (1 - x)) : IsPos (x - x * x) := by
  have hnorm : ‖(2 : ℝ) • x - 1‖ ≤ 1 := by
    refine norm_le_of_isPos_sub_of_isPos_add zero_le_one ?_ ?_
    · have h1 : (1 : ℝ) • (1 : B) - ((2 : ℝ) • x - 1) = (2 : ℝ) • (1 - x) := by module
      rw [h1]
      exact isPos_smul (by norm_num) hx1
    · have h2 : (1 : ℝ) • (1 : B) + ((2 : ℝ) • x - 1) = (2 : ℝ) • x := by module
      rw [h2]
      exact isPos_smul (by norm_num) hx0
  have hsq : ‖((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)‖ ≤ 1 := by
    rw [JBAlgebra.norm_mul_self]
    nlinarith [norm_nonneg ((2 : ℝ) • x - 1)]
  have hpos1 : IsPos (1 - ((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)) := by
    have h := isPos_norm_smul_one_sub (((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1))
    have hrem : IsPos ((1 - ‖((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)‖) • (1 : B)) :=
      isPos_smul (sub_nonneg.mpr hsq) (isPos_one B)
    have hsum := isPos_add h hrem
    have heq : ‖((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)‖ • (1 : B) -
        ((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1) +
        (1 - ‖((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)‖) • (1 : B) =
        1 - ((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1) := by module
    rwa [heq] at hsum
  have hid : (1 / 4 : ℝ) • (1 - ((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1)) = x - x * x := by
    have hexp : ((2 : ℝ) • x - 1) * ((2 : ℝ) • x - 1) = (4 : ℝ) • (x * x) - (4 : ℝ) • x + 1 := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul,
        one_mul]
      module
    rw [hexp]
    module
  rw [← hid]
  exact isPos_smul (by norm_num) hpos1

/-- In any unital JB-algebra, `0 ≤ x ≤ C • 1` (with `C > 0`) implies `x * x ≤ C • x`. -/
theorem isPos_smul_sub_mul_self_of_le {B : Type*} [JBAlgebra B] {x : B} {C : ℝ}
    (hC : 0 < C) (hx0 : IsPos x) (hxC : IsPos (C • (1 : B) - x)) : IsPos (C • x - x * x) := by
  have hy0 : IsPos (C⁻¹ • x) := isPos_smul (inv_nonneg.mpr hC.le) hx0
  have hy1 : IsPos ((1 : B) - C⁻¹ • x) := by
    have h := isPos_smul (inv_nonneg.mpr hC.le) hxC
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hC.ne', one_smul] at h
    exact h
  have hsub := isPos_sub_mul_self_of_le_one hy0 hy1
  have hmul := isPos_smul (show 0 ≤ C ^ 2 by positivity) hsub
  have heq : C ^ 2 • (C⁻¹ • x - (C⁻¹ • x) * (C⁻¹ • x)) = C • x - x * x := by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, smul_smul, smul_smul]
    have h1 : C ^ 2 * C⁻¹ = C := by field_simp [hC.ne']
    have h2 : C ^ 2 * (C⁻¹ * C⁻¹) = 1 := by field_simp [hC.ne']
    rw [h1, h2, one_smul]
  rwa [heq] at hmul

/-- **Monotone completeness and strong convergence in `Bidual A`**: every nonempty bounded
upward-directed set `S ⊆ Bidual A` admits a least upper bound `s : Bidual A` whose state values
are pointwise suprema and which is strongly approximated from `S` in every state Hilbert space. -/
theorem exists_monotone_sup {S : Set (Bidual A)} (hne : S.Nonempty)
    (hdir : DirectedOn (fun x y : Bidual A ↦ IsPos (y - x)) S)
    {M : ℝ} (hbdd : ∀ x ∈ S, ‖x‖ ≤ M) :
    ∃ s : Bidual A,
      (∀ x ∈ S, IsPos (s - x)) ∧
      (∀ u : Bidual A, (∀ x ∈ S, IsPos (u - x)) → IsPos (u - s)) ∧
      ‖s‖ ≤ M ∧
      (∀ ρ : StrongDual ℝ A, IsJBState ρ →
        s.toDual ρ = sSup ((fun x : Bidual A ↦ x.toDual ρ) '' S)) ∧
      (∀ {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) {ε : ℝ}, 0 < ε →
        ∃ x ∈ S, ‖bidualEta hρ (s - x)‖ < ε) := by
  have hM : 0 ≤ M := by
    rcases hne with ⟨x₀, hx₀⟩
    exact (norm_nonneg x₀).trans (hbdd x₀ hx₀)
  let f : StrongDual ℝ A → ℝ := fun ρ ↦ sSup ((fun x : Bidual A ↦ x.toDual ρ) '' S)
  have hval_le : ∀ ρ : StrongDual ℝ A, IsJBState ρ → ∀ x ∈ S, |x.toDual ρ| ≤ M := by
    intro ρ hρ x hx
    calc
      |x.toDual ρ| = ‖x.toDual ρ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x.toDual‖ * ‖ρ‖ := x.toDual.le_opNorm ρ
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg x)
      _ = ‖x‖ := mul_one _
      _ ≤ M := hbdd x hx
  have hbddAbove : ∀ ρ : StrongDual ℝ A, IsJBState ρ →
      BddAbove ((fun x : Bidual A ↦ x.toDual ρ) '' S) := fun ρ hρ ↦
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hval_le ρ hρ x hx)).2⟩
  have hf_abs : ∀ ρ : StrongDual ℝ A, IsJBState ρ → |f ρ| ≤ M := by
    intro ρ hρ
    refine abs_le.mpr ⟨?_, ?_⟩
    · rcases hne with ⟨x₀, hx₀⟩
      have h1 : -M ≤ x₀.toDual ρ := (abs_le.mp (hval_le ρ hρ x₀ hx₀)).1
      exact h1.trans (le_csSup (hbddAbove ρ hρ) ⟨x₀, hx₀, rfl⟩)
    · exact csSup_le (hne.image _) (by
        rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (hval_le ρ hρ x hx)).2)
  have hf_affine : ∀ ρ₁ ρ₂ : StrongDual ℝ A, IsJBState ρ₁ → IsJBState ρ₂ →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        f (t • ρ₁ + (1 - t) • ρ₂) = t * f ρ₁ + (1 - t) * f ρ₂ := by
    intro ρ₁ ρ₂ hρ₁ hρ₂ t ht0 ht1
    have hcomb : IsJBState (t • ρ₁ + (1 - t) • ρ₂) := by
      rw [isJBState_iff]
      refine ⟨?_, fun a ha ↦ ?_⟩
      · simp [hρ₁.map_one, hρ₂.map_one]
      · simp only [add_apply, smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ht0 (hρ₁.nonneg_of_isPos ha))
          (mul_nonneg (sub_nonneg.mpr ht1) (hρ₂.nonneg_of_isPos ha))
    apply le_antisymm
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_csSup (hbddAbove ρ₁ hρ₁) ⟨x, hx, rfl⟩) ht0)
        (mul_le_mul_of_nonneg_left (le_csSup (hbddAbove ρ₂ hρ₂) ⟨x, hx, rfl⟩) (sub_nonneg.mpr ht1))
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt1 : f ρ₁ - ε / 2 < sSup ((fun x : Bidual A ↦ x.toDual ρ₁) '' S) := by linarith
      have hlt2 : f ρ₂ - ε / 2 < sSup ((fun x : Bidual A ↦ x.toDual ρ₂) '' S) := by linarith
      obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h1⟩ := exists_lt_of_lt_csSup (hne.image _) hlt1
      obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h2⟩ := exists_lt_of_lt_csSup (hne.image _) hlt2
      obtain ⟨z, hzS, hz1, hz2⟩ := hdir x₁ hx₁ x₂ hx₂
      have hle1 : x₁.toDual ρ₁ ≤ z.toDual ρ₁ := by
        have := (isPos_bidual_iff (z - x₁)).mp hz1 ρ₁ hρ₁
        rw [Bidual.toDual_sub, sub_apply] at this; linarith
      have hle2 : x₂.toDual ρ₂ ≤ z.toDual ρ₂ := by
        have := (isPos_bidual_iff (z - x₂)).mp hz2 ρ₂ hρ₂
        rw [Bidual.toDual_sub, sub_apply] at this; linarith
      have hz_le : z.toDual (t • ρ₁ + (1 - t) • ρ₂) ≤ f (t • ρ₁ + (1 - t) • ρ₂) :=
        le_csSup (hbddAbove _ hcomb) ⟨z, hzS, rfl⟩
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hz_le
      nlinarith
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · refine ⟨0, fun x _ ↦ ?_, fun u _ ↦ ?_, by simp [hM], fun ρ hρ ↦ ?_, fun {ρ} hρ {ε} hε ↦ ?_⟩
    · have hx0 : x = 0 := by
        ext ψ; have : ψ = 0 := by ext a; exact (Subsingleton.elim a 0) ▸ map_zero ψ
        simp [this]
      rw [hx0, sub_self]; exact ⟨0, by simp⟩
    · have hu0 : u = 0 := by
        ext ψ; have : ψ = 0 := by ext a; exact (Subsingleton.elim a 0) ▸ map_zero ψ
        simp [this]
      rw [hu0, sub_self]; exact ⟨0, by simp⟩
    · exfalso
      have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
      have := hρ.map_one; rw [h10, map_zero] at this; exact zero_ne_one this
    · exfalso
      have h10 : (1 : A) = 0 := Subsingleton.elim 1 0
      have := hρ.map_one; rw [h10, map_zero] at this; exact zero_ne_one this
  obtain ⟨s, hs_norm, hs_eq⟩ := Bidual.exists_bidual_of_affine_state f M hM hf_abs hf_affine
  refine ⟨s, fun x hx ↦ ?_, fun u hu ↦ ?_, hs_norm, hs_eq, fun {ρ} hρ {ε} hε ↦ ?_⟩
  · rw [isPos_bidual_iff]
    intro ρ hρ
    rw [Bidual.toDual_sub, sub_apply, hs_eq ρ hρ]
    exact sub_nonneg.mpr (le_csSup (hbddAbove ρ hρ) ⟨x, hx, rfl⟩)
  · rw [isPos_bidual_iff]
    intro ρ hρ
    rw [Bidual.toDual_sub, sub_apply, hs_eq ρ hρ]
    refine sub_nonneg.mpr (csSup_le (hne.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    have := (isPos_bidual_iff (u - x)).mp (hu x hx) ρ hρ
    rw [Bidual.toDual_sub, sub_apply] at this; linarith
  · let C : ℝ := 2 * M + 1
    have hC : 0 < C := by positivity
    have hlt : f ρ - ε ^ 2 / C < sSup ((fun x : Bidual A ↦ x.toDual ρ) '' S) := by
      have : 0 < ε ^ 2 / C := by positivity
      linarith
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
    refine ⟨x, hx, ?_⟩
    have h0 : IsPos (s - x) := by
      rw [isPos_bidual_iff]
      intro σ hσ
      rw [Bidual.toDual_sub, sub_apply, hs_eq σ hσ]
      exact sub_nonneg.mpr (le_csSup (hbddAbove σ hσ) ⟨x, hx, rfl⟩)
    have hleC : IsPos (C • (1 : Bidual A) - (s - x)) := by
      rw [isPos_bidual_iff]
      intro σ hσ
      rw [Bidual.toDual_sub, Bidual.toDual_smul, Bidual.toDual_sub, sub_apply, smul_apply,
        smul_eq_mul, bidual_one_apply_state hσ, mul_one, sub_apply, hs_eq σ hσ]
      have h1 := (abs_le.mp (hf_abs σ hσ)).2
      have h2 := (abs_le.mp (hval_le σ hσ x hx)).1
      dsimp only [C]; linarith
    have hquad := isPos_smul_sub_mul_self_of_le hC h0 hleC
    have hρ_ineq := (isPos_bidual_iff _).mp hquad ρ hρ
    rw [Bidual.toDual_sub, Bidual.toDual_smul, sub_apply, smul_apply, smul_eq_mul,
      bidual_mul_self_eq_sq, bidualSq_apply_state _ hρ] at hρ_ineq
    have hdiff : (s - x).toDual ρ < ε ^ 2 / C := by
      rw [Bidual.toDual_sub, sub_apply, hs_eq ρ hρ]; linarith
    have hsq_lt : ‖bidualEta hρ (s - x)‖ ^ 2 < ε ^ 2 := by
      calc
        ‖bidualEta hρ (s - x)‖ ^ 2 ≤ C * (s - x).toDual ρ := by linarith
        _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left hdiff hC
        _ = ε ^ 2 := mul_div_cancel₀ _ hC.ne'
    nlinarith [norm_nonneg (bidualEta hρ (s - x))]

/-- Dual version of `exists_monotone_sup` for bounded downward-directed sets in `Bidual A`. -/
theorem exists_monotone_inf {S : Set (Bidual A)} (hne : S.Nonempty)
    (hdir : DirectedOn (fun x y : Bidual A ↦ IsPos (x - y)) S)
    {M : ℝ} (hbdd : ∀ x ∈ S, ‖x‖ ≤ M) :
    ∃ z : Bidual A,
      (∀ x ∈ S, IsPos (x - z)) ∧
      (∀ l : Bidual A, (∀ x ∈ S, IsPos (x - l)) → IsPos (z - l)) ∧
      ‖z‖ ≤ M ∧
      (∀ {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) {ε : ℝ}, 0 < ε →
        ∃ x ∈ S, ‖bidualEta hρ (x - z)‖ < ε) := by
  let S' : Set (Bidual A) := Neg.neg '' S
  have hne' : S'.Nonempty := hne.image _
  have hdir' : DirectedOn (fun x y : Bidual A ↦ IsPos (y - x)) S' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hwx, hwy⟩ := hdir x hx y hy
    refine ⟨-w, ⟨w, hw, rfl⟩, ?_, ?_⟩
    · simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hwx
    · simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hwy
  have hbdd' : ∀ x ∈ S', ‖x‖ ≤ M := by
    rintro _ ⟨x, hx, rfl⟩; rw [norm_neg]; exact hbdd x hx
  obtain ⟨s, hub, hlub, hsn, _, hstr⟩ := exists_monotone_sup hne' hdir' hbdd'
  refine ⟨-s, fun x hx ↦ ?_, fun l hl ↦ ?_, by rwa [norm_neg], fun {ρ} hρ {ε} hε ↦ ?_⟩
  · have h := hub (-x) ⟨x, hx, rfl⟩
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h
  · have h := hlub (-l) (by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := hl x hx
      simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hx')
    simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using h
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxε⟩ := hstr hρ hε
    refine ⟨x, hx, ?_⟩
    have heq : x - (-s) = s - (-x) := by abel
    rwa [heq]

/-- Strong approximation of `s` from `S` transfers product annihilation: if `x * φ = 0` for all
`x ∈ S`, then `s * φ = 0`. -/
theorem mul_eq_zero_of_strong_approx {S : Set (Bidual A)} {s φ : Bidual A}
    (hstr : ∀ {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) {ε : ℝ}, 0 < ε →
      ∃ x ∈ S, ‖bidualEta hρ (s - x)‖ < ε)
    (hzero : ∀ x ∈ S, x * φ = 0) : s * φ = 0 := by
  apply Bidual.ext_of_state
  intro ρ hρ
  rw [Bidual.toDual_zero, zero_apply]
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq, sub_zero]
  obtain ⟨x, hx, hxε⟩ := hstr hρ (show 0 < ε / (‖φ‖ + 1) by positivity)
  have h1 : (s * φ).toDual ρ = ⟪bidualEta hρ (s - x), bidualEta hρ φ⟫_ℝ := by
    have h0 : (x * φ).toDual ρ = 0 := by rw [hzero x hx, Bidual.toDual_zero, zero_apply]
    rw [map_sub, inner_sub_left, ← bidual_mul_apply_state s φ hρ, ← bidual_mul_apply_state x φ hρ,
      h0, sub_zero]
  rw [h1]
  calc
    |⟪bidualEta hρ (s - x), bidualEta hρ φ⟫_ℝ|
        ≤ ‖bidualEta hρ (s - x)‖ * ‖bidualEta hρ φ‖ := abs_real_inner_le_norm _ _
    _ ≤ (ε / (‖φ‖ + 1)) * ‖φ‖ :=
        mul_le_mul hxε.le (norm_bidualEta_le hρ φ) (norm_nonneg _) (by positivity)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg φ]

/-- Strong approximation transfers idempotency: if `x * x = x` for all `x ∈ S`, then `s * s = s`.
-/
theorem mul_self_eq_self_of_strong_approx {S : Set (Bidual A)} {s : Bidual A}
    (hstr : ∀ {ρ : StrongDual ℝ A} (hρ : IsJBState ρ) {ε : ℝ}, 0 < ε →
      ∃ x ∈ S, ‖bidualEta hρ (s - x)‖ < ε)
    (hidem : ∀ x ∈ S, x * x = x) : s * s = s := by
  apply Bidual.ext_of_state
  intro ρ hρ
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  let δ : ℝ := min 1 (ε / (2 * ‖s‖ + 3))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨x, hx, hxδ⟩ := hstr hρ hδ
  have hnorm_x : ‖bidualEta hρ x‖ ≤ ‖s‖ + 1 := by
    have h1 := norm_sub_norm_le (bidualEta hρ x) (bidualEta hρ s)
    have h2 : ‖bidualEta hρ x - bidualEta hρ s‖ < 1 := by
      rw [norm_sub_rev, ← map_sub]; exact hxδ.trans_le (min_le_left _ _)
    have h3 : ‖bidualEta hρ s‖ ≤ ‖s‖ := norm_bidualEta_le hρ s
    linarith
  have h1 : |(s * s).toDual ρ - (x * x).toDual ρ| ≤ (2 * ‖s‖ + 1) * δ := by
    rw [bidual_mul_self_eq_sq, bidualSq_apply_state s hρ,
      bidual_mul_self_eq_sq, bidualSq_apply_state x hρ]
    have hfac : ‖bidualEta hρ s‖ ^ 2 - ‖bidualEta hρ x‖ ^ 2 =
        (‖bidualEta hρ s‖ - ‖bidualEta hρ x‖) * (‖bidualEta hρ s‖ + ‖bidualEta hρ x‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · linarith [norm_bidualEta_le hρ s]
    · exact (abs_norm_sub_norm_le _ _).trans (by rw [← map_sub]; exact hxδ.le)
  have h2 : |s.toDual ρ - x.toDual ρ| ≤ δ := by
    have hinner : s.toDual ρ - x.toDual ρ = ⟪bidualEta hρ (s - x), stateEta hρ 1⟫_ℝ := by
      rw [bidualEta_apply_one, Bidual.toDual_sub, sub_apply]
    rw [hinner]
    calc
      |⟪bidualEta hρ (s - x), stateEta hρ 1⟫_ℝ|
          ≤ ‖bidualEta hρ (s - x)‖ * ‖stateEta hρ 1‖ := abs_real_inner_le_norm _ _
      _ ≤ δ * 1 := mul_le_mul hxδ.le ((norm_stateEta_le hρ 1).trans JBAlgebra.norm_one_le)
            (norm_nonneg _) hδ.le
      _ = δ := mul_one _
  have htri : |(s * s).toDual ρ - s.toDual ρ| ≤
      |(s * s).toDual ρ - (x * x).toDual ρ| + |s.toDual ρ - x.toDual ρ| := by
    have hid : (s * s).toDual ρ - s.toDual ρ =
        ((s * s).toDual ρ - (x * x).toDual ρ) - (s.toDual ρ - x.toDual ρ) := by
      rw [hidem x hx]; ring
    rw [hid]
    exact abs_sub _ _
  calc
    |(s * s).toDual ρ - s.toDual ρ| ≤ (2 * ‖s‖ + 1) * δ + δ := htri.trans (add_le_add h1 h2)
    _ ≤ (2 * ‖s‖ + 3) * δ := by nlinarith [hδ.le]
    _ ≤ (2 * ‖s‖ + 3) * (ε / (2 * ‖s‖ + 3)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := mul_div_cancel₀ _ (by positivity)

end MonotoneCompleteness

/-! ### 2. Range Projections and Exposed Pure States -/

section RangeAndExposed

/-- Iterated square roots `u_0 = u`, `u_{k+1} = √(u_k)` in a unital JB-algebra `A`. -/
def iterSqrt {A : Type*} [JBAlgebra A] [Nontrivial A] (u : A) : ℕ → A
  | 0 => u
  | k + 1 => jbCfc (iterSqrt u k) Real.sqrt

theorem iterSqrt_props {A : Type*} [JBAlgebra A] [Nontrivial A] {u : A}
    (hu0 : IsPos u) (hu1 : IsPos (1 - u)) :
    ∀ k : ℕ, IsPos (iterSqrt u k) ∧ IsPos (1 - iterSqrt u k) ∧
      iterSqrt u (k + 1) * iterSqrt u (k + 1) = iterSqrt u k ∧
      IsPos (iterSqrt u (k + 1) - iterSqrt u k) := by
  have hstep : ∀ x : A, IsPos x → IsPos (1 - x) →
      IsPos (jbCfc x Real.sqrt) ∧ IsPos (1 - jbCfc x Real.sqrt) ∧
        jbCfc x Real.sqrt * jbCfc x Real.sqrt = x := by
    intro x hx0 hx1
    have hsp0 : jbSpectrum x ⊆ Set.Ici (0 : ℝ) := (isPos_iff_jbSpectrum_subset_Ici x).mp hx0
    have hsp1 : ∀ t ∈ jbSpectrum x, t ≤ 1 := by
      intro t ht
      have hsub := (isPos_iff_jbSpectrum_subset_Ici (1 - x)).mp hx1
      have h1 : 1 - t ∈ jbSpectrum (1 - x) := by
        have hcont : ContinuousOn (fun s : ℝ ↦ 1 - s) (jbSpectrum x) :=
          (continuous_const.sub continuous_id).continuousOn
        have hcfc : jbCfc x (fun s : ℝ ↦ 1 - s) = 1 - x := by
          have hneg : ContinuousOn (fun s : ℝ ↦ (-1 : ℝ) * id s) (jbSpectrum x) :=
            continuousOn_const.mul continuousOn_id
          have h1' : (fun s : ℝ ↦ 1 - s) = fun s ↦ (1 : ℝ) + (-1 : ℝ) * id s := by
            ext s; simp [sub_eq_add_neg]
          rw [h1', jbCfc_add x continuousOn_const hneg,
            jbCfc_smul x (-1 : ℝ) continuousOn_id, jbCfc_one, jbCfc_id, neg_one_smul,
            ← sub_eq_add_neg]
        rw [← hcfc, jbSpectrum_jbCfc x hcont]
        exact ⟨t, ht, rfl⟩
      have : 0 ≤ 1 - t := hsub h1
      linarith
    have hsqrt_cont : ContinuousOn Real.sqrt (jbSpectrum x) :=
      Real.continuous_sqrt.continuousOn
    have hsq : jbCfc x Real.sqrt * jbCfc x Real.sqrt = x := by
      have hmul_cont : ContinuousOn (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) (jbSpectrum x) :=
        hsqrt_cont.mul hsqrt_cont
      calc
        jbCfc x Real.sqrt * jbCfc x Real.sqrt
            = jbCfc x (fun t : ℝ ↦ Real.sqrt t * Real.sqrt t) :=
              (jbCfc_mul x hsqrt_cont hsqrt_cont).symm
        _ = jbCfcHom x ⟨_, hmul_cont.domRestrict⟩ := jbCfc_apply_of_continuousOn x hmul_cont
        _ = jbCfcHom x ⟨_, continuousOn_id.domRestrict⟩ := by
              congr 1; ext ⟨t, ht⟩; exact Real.mul_self_sqrt (hsp0 ht)
        _ = jbCfc x id := (jbCfc_apply_of_continuousOn x continuousOn_id).symm
        _ = x := jbCfc_id x
    have hpos_sqrt : IsPos (jbCfc x Real.sqrt) := by
      rw [isPos_iff_jbSpectrum_subset_Ici, jbSpectrum_jbCfc x hsqrt_cont]
      rintro _ ⟨t, _, rfl⟩
      exact Real.sqrt_nonneg t
    have hle1_sqrt : IsPos (1 - jbCfc x Real.sqrt) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ 1 - Real.sqrt t) (jbSpectrum x) :=
        continuousOn_const.sub hsqrt_cont
      have hcfc : jbCfc x (fun t : ℝ ↦ 1 - Real.sqrt t) = 1 - jbCfc x Real.sqrt := by
        have hneg : ContinuousOn (fun t : ℝ ↦ (-1 : ℝ) * Real.sqrt t) (jbSpectrum x) :=
          continuousOn_const.mul hsqrt_cont
        have h1' : (fun t : ℝ ↦ 1 - Real.sqrt t) = fun t ↦ (1 : ℝ) + (-1 : ℝ) * Real.sqrt t := by
          ext t; ring
        rw [h1', jbCfc_add x continuousOn_const hneg,
          jbCfc_smul x (-1 : ℝ) hsqrt_cont, jbCfc_one, neg_one_smul, ← sub_eq_add_neg]
      rw [← hcfc, isPos_iff_jbSpectrum_subset_Ici, jbSpectrum_jbCfc x hcont]
      rintro _ ⟨t, ht, rfl⟩
      have h1 : Real.sqrt t ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hsp1 t ht)
      exact sub_nonneg.mpr h1
    exact ⟨hpos_sqrt, hle1_sqrt, hsq⟩
  have hind : ∀ k : ℕ, IsPos (iterSqrt u k) ∧ IsPos (1 - iterSqrt u k) := by
    intro k
    induction k with
    | zero => exact ⟨hu0, hu1⟩
    | succ k ih =>
      obtain ⟨h1, h2, _⟩ := hstep (iterSqrt u k) ih.1 ih.2
      exact ⟨h1, h2⟩
  intro k
  obtain ⟨h0, h1⟩ := hind k
  obtain ⟨h0', h1', hsq⟩ := hstep (iterSqrt u k) h0 h1
  refine ⟨h0, h1, hsq, ?_⟩
  rw [← hsq]
  exact isPos_sub_mul_self_of_le_one h0' h1'

/-- **Range projection of `0 ≤ u ≤ 1` in `Bidual A`**: the monotone limit `r` of iterated square
roots `u^{1/2^k}` is a projection in `Bidual A` above `toBidual A u` with the same state null-set
as `u`. -/
theorem exists_rangeProj {A : Type*} [JBAlgebra A] [Nontrivial A] {u : A}
    (hu0 : IsPos u) (hu1 : IsPos (1 - u)) :
    ∃ r : Bidual A,
      r * r = r ∧ IsPos r ∧ IsPos (1 - r) ∧ IsPos (r - toBidual A u) ∧
      ∀ ρ : StrongDual ℝ A, IsJBState ρ → (r.toDual ρ = 0 ↔ ρ u = 0) := by
  have hprops := iterSqrt_props hu0 hu1
  have hmono : ∀ m n : ℕ, m ≤ n → IsPos (iterSqrt u n - iterSqrt u m) := by
    intro m n hmn
    induction hmn with
    | refl => simpa using isPos_zero A
    | @step k _ ih =>
      have hadd := isPos_add ih (hprops k).2.2.2
      have heq : iterSqrt u k - iterSqrt u m + (iterSqrt u (k + 1) - iterSqrt u k) =
          iterSqrt u (k + 1) - iterSqrt u m := by abel
      rwa [heq] at hadd
  let S : Set (Bidual A) := Set.range fun k : ℕ ↦ toBidual A (iterSqrt u k)
  have hne : S.Nonempty := ⟨toBidual A u, 0, rfl⟩
  have hdir : DirectedOn (fun x y : Bidual A ↦ IsPos (y - x)) S := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨toBidual A (iterSqrt u (max m n)), ⟨max m n, rfl⟩, ?_, ?_⟩
    · dsimp only; rw [← map_sub]; exact (hmono m (max m n) (le_max_left m n)).map (toBidual A)
    · dsimp only; rw [← map_sub]; exact (hmono n (max m n) (le_max_right m n)).map (toBidual A)
  have hbdd : ∀ x ∈ S, ‖x‖ ≤ 1 := by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [toBidual_apply, Bidual.norm_ofElem]
    exact norm_le_of_isPos_of_isPos_smul_one_sub zero_le_one (hprops k).1
      (by simpa using (hprops k).2.1)
  obtain ⟨r, hub, hlub, hr_norm, hr_sup, _⟩ := exists_monotone_sup hne hdir hbdd
  have hr0 : IsPos r := by
    have h1 := hub (toBidual A u) ⟨0, rfl⟩
    have h2 := hu0.map (toBidual A)
    have hsum := isPos_add h1 h2
    have heq : r - toBidual A u + toBidual A u = r := by abel
    rwa [heq] at hsum
  have hr1 : IsPos (1 - r) := by
    refine hlub 1 ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← map_one (toBidual A), ← map_sub]
    exact (hprops k).2.1.map (toBidual A)
  have hridem : r * r = r := by
    apply Bidual.ext_of_state
    intro ρ hρ
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq]
    let η : ℝ := min (ε / 2) ((ε / (2 * (‖r‖ + 2))) ^ 2 / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hlt : r.toDual ρ - η < sSup ((fun x : Bidual A ↦ x.toDual ρ) '' S) := by
      rw [← hr_sup ρ hρ]; linarith
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, hk_gt⟩ := exists_lt_of_lt_csSup (hne.image _) hlt
    dsimp only at hk_gt
    have hk_le : r.toDual ρ - ρ (iterSqrt u k) ≤ η := by
      have h1 : (toBidual A (iterSqrt u k)).toDual ρ = ρ (iterSqrt u k) := by
        rw [toBidual_apply, Bidual.ofElem_apply]
      linarith
    have hk_nonneg : 0 ≤ r.toDual ρ - ρ (iterSqrt u k) := by
      have h1 := (isPos_bidual_iff _).mp (hub _ ⟨k, rfl⟩) ρ hρ
      dsimp only at h1
      rw [Bidual.toDual_sub, sub_apply, toBidual_apply, Bidual.ofElem_apply] at h1; linarith
    have hk1_le : (r - toBidual A (iterSqrt u (k + 1))).toDual ρ ≤ η := by
      have hstep_pos := (isPos_bidual_iff _).mp ((hprops k).2.2.2.map (toBidual A)) ρ hρ
      rw [map_sub, Bidual.toDual_sub, sub_apply, toBidual_apply, toBidual_apply,
        Bidual.ofElem_apply, Bidual.ofElem_apply] at hstep_pos
      rw [Bidual.toDual_sub, sub_apply, toBidual_apply, Bidual.ofElem_apply]; linarith
    have hnorm_diff : ‖bidualEta hρ (r - toBidual A (iterSqrt u (k + 1)))‖ ≤ Real.sqrt (2 * η) := by
      have hpos_d : IsPos (r - toBidual A (iterSqrt u (k + 1))) := hub _ ⟨k + 1, rfl⟩
      have hle2 : IsPos ((2 : ℝ) • (1 : Bidual A) - (r - toBidual A (iterSqrt u (k + 1)))) := by
        rw [isPos_bidual_iff]
        intro σ hσ
        rw [Bidual.toDual_sub, Bidual.toDual_smul, Bidual.toDual_sub, sub_apply, smul_apply,
          smul_eq_mul, bidual_one_apply_state hσ, mul_one, sub_apply]
        have hr_le : r.toDual σ ≤ 1 := by
          have := (isPos_bidual_iff (1 - r)).mp hr1 σ hσ
          rw [Bidual.toDual_sub, sub_apply, bidual_one_apply_state hσ] at this; linarith
        have hu_nonneg : 0 ≤ (toBidual A (iterSqrt u (k + 1))).toDual σ :=
          (isPos_bidual_iff _).mp ((hprops (k + 1)).1.map (toBidual A)) σ hσ
        linarith
      have hq := isPos_smul_sub_mul_self_of_le (by norm_num : (0 : ℝ) < 2) hpos_d hle2
      have hqρ := (isPos_bidual_iff _).mp hq ρ hρ
      rw [Bidual.toDual_sub, Bidual.toDual_smul, sub_apply, smul_apply, smul_eq_mul,
        bidual_mul_self_eq_sq, bidualSq_apply_state _ hρ] at hqρ
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hsqrt_le : Real.sqrt (2 * η) ≤ ε / (2 * (‖r‖ + 2)) := by
      have h2η : 2 * η ≤ (ε / (2 * (‖r‖ + 2))) ^ 2 := by
        have := min_le_right (ε / 2) ((ε / (2 * (‖r‖ + 2))) ^ 2 / 2)
        dsimp only [η]; linarith
      calc
        Real.sqrt (2 * η) ≤ Real.sqrt ((ε / (2 * (‖r‖ + 2))) ^ 2) := Real.sqrt_le_sqrt h2η
        _ = ε / (2 * (‖r‖ + 2)) := Real.sqrt_sq (by positivity)
    have hsq_k : ρ (iterSqrt u k) = ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖ ^ 2 := by
      rw [toBidual_apply, bidualEta_ofElem, norm_stateEta_sq hρ, (hprops k).2.2.1]
    have hpart1 : |(r * r).toDual ρ - ρ (iterSqrt u k)| ≤ ε / 2 := by
      rw [bidual_mul_self_eq_sq, bidualSq_apply_state r hρ, hsq_k]
      have hfac : ‖bidualEta hρ r‖ ^ 2 - ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖ ^ 2 =
          (‖bidualEta hρ r‖ - ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖) *
            (‖bidualEta hρ r‖ + ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), mul_comm]
      have hsum_le : ‖bidualEta hρ r‖ + ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖ ≤
          ‖r‖ + 2 := by
        have h1 : ‖bidualEta hρ r‖ ≤ ‖r‖ := norm_bidualEta_le hρ r
        have h2 : ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖ ≤ 1 :=
          (norm_bidualEta_le hρ _).trans (hbdd _ ⟨k + 1, rfl⟩)
        linarith
      have hsub_le : |‖bidualEta hρ r‖ - ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖| ≤
          ε / (2 * (‖r‖ + 2)) :=
        (abs_norm_sub_norm_le _ _).trans
          (by rw [← map_sub]; exact hnorm_diff.trans hsqrt_le)
      calc
        (‖bidualEta hρ r‖ + ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖) *
            |‖bidualEta hρ r‖ - ‖bidualEta hρ (toBidual A (iterSqrt u (k + 1)))‖|
            ≤ (‖r‖ + 2) * (ε / (2 * (‖r‖ + 2))) :=
              mul_le_mul hsum_le hsub_le (abs_nonneg _) (by positivity)
        _ = ε / 2 := by field_simp [show ‖r‖ + 2 ≠ 0 by positivity]
    have hpart2 : |r.toDual ρ - ρ (iterSqrt u k)| ≤ ε / 2 := by
      rw [abs_of_nonneg hk_nonneg]
      exact hk_le.trans (min_le_left _ _)
    have hid : (r * r).toDual ρ - r.toDual ρ =
        ((r * r).toDual ρ - ρ (iterSqrt u k)) - (r.toDual ρ - ρ (iterSqrt u k)) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith)
  exact ⟨r, hridem, hr0, hr1, hub (toBidual A u) ⟨0, rfl⟩, fun ρ hρ ↦ by
    refine ⟨fun hr0' ↦ ?_, fun hu0' ↦ ?_⟩
    · have hle : ρ u ≤ r.toDual ρ := by
        have := (isPos_bidual_iff (r - toBidual A u)).mp (hub _ ⟨0, rfl⟩) ρ hρ
        rw [Bidual.toDual_sub, sub_apply, toBidual_apply, Bidual.ofElem_apply] at this; linarith
      have hge : 0 ≤ ρ u := hρ.nonneg_of_isPos hu0
      linarith
    · rw [hr_sup ρ hρ]
      have hall : ∀ k : ℕ, ρ (iterSqrt u k) = 0 := by
        intro k
        induction k with
        | zero => exact hu0'
        | succ k ih =>
          have hcs := hρ.sq_apply_le_apply_mul_self (iterSqrt u (k + 1))
          rw [(hprops k).2.2.1, ih] at hcs
          nlinarith [sq_nonneg (ρ (iterSqrt u (k + 1)))]
      have hset : (fun x : Bidual A ↦ x.toDual ρ) '' S = {0} := by
        ext t
        simp only [S, Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          rw [toBidual_apply, Bidual.ofElem_apply]; exact hall k
        · rintro rfl
          refine ⟨toBidual A u, ⟨0, rfl⟩, ?_⟩
          rw [toBidual_apply, Bidual.ofElem_apply]; exact hu0'
      rw [hset, csSup_singleton]⟩

/-- **Exposed pure state yields a minimal projection in `Bidual A`**: if a JB state `ω` is the
unique state annihilating `u` (`0 ≤ u ≤ 1`), then `e = 1 - r` is a minimal projection in `Bidual A`
satisfying `U_e φ = (φ.toDual ω) • e` for every `φ : Bidual A`. -/
theorem exists_minimal_proj_of_exposed {A : Type*} [JBAlgebra A] [Nontrivial A]
    {ω : StrongDual ℝ A} (hω : IsJBState ω) {u : A} (hu0 : IsPos u) (hu1 : IsPos (1 - u))
    (hωu : ω u = 0) (huniq : ∀ ρ : StrongDual ℝ A, IsJBState ρ → ρ u = 0 → ρ = ω) :
    ∃ e : Bidual A,
      e * e = e ∧ e.toDual ω = 1 ∧
      ∀ φ : Bidual A, CommJordan.quadOp ℝ e φ = (φ.toDual ω) • e := by
  obtain ⟨r, hr_idem, _, _, hr_ge, hr_null⟩ := exists_rangeProj hu0 hu1
  let e : Bidual A := 1 - r
  have he_idem : e * e = e := by
    dsimp only [e]
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hr_idem]
    abel
  have he_ω : e.toDual ω = 1 := by
    have hrω : r.toDual ω = 0 := (hr_null ω hω).mpr hωu
    dsimp only [e]
    rw [Bidual.toDual_sub, sub_apply, bidual_one_apply_state hω, hrω, sub_zero]
  have he_pos : IsPos e := ⟨e, he_idem.symm⟩
  have hquad_elem : ∀ a : A, CommJordan.quadOp ℝ e (toBidual A a) = (ω a) • e := by
    intro a
    apply Bidual.ext_of_state
    intro ρ hρ
    rw [Bidual.toDual_smul, smul_apply, smul_eq_mul]
    by_cases heρ : e.toDual ρ = 0
    · rw [heρ, mul_zero]
      have hη0 : bidualEta hρ e = 0 := by
        have hsq : ‖bidualEta hρ e‖ ^ 2 = 0 := by
          rw [← bidualSq_apply_state e hρ, ← bidual_mul_self_eq_sq e, he_idem, heρ]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [CommJordan.quadOp_apply, he_idem, Bidual.toDual_sub, Bidual.toDual_smul, sub_apply,
        smul_apply, smul_eq_mul, bidual_mul_apply_state e _ hρ, bidual_mul_apply_state e _ hρ,
        hη0, inner_zero_left, inner_zero_left, mul_zero, sub_zero]
    · have heρ_pos : 0 < e.toDual ρ :=
        lt_of_le_of_ne ((isPos_bidual_iff e).mp he_pos ρ hρ) (Ne.symm heρ)
      let σLM : A →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ (e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ
          map_add' := fun x y ↦ by
            rw [map_add, map_add, Bidual.toDual_add, add_apply, mul_add]
          map_smul' := fun c x ↦ by
            rw [map_smul, map_smul, Bidual.toDual_smul, smul_apply, smul_eq_mul,
              RingHom.id_apply, smul_eq_mul]; ring }
      let σ : StrongDual ℝ A := σLM.mkContinuous ((e.toDual ρ)⁻¹ * (3 * ‖e‖ ^ 2)) fun x ↦ by
        rw [Real.norm_eq_abs]
        change |(e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ| ≤ _
        rw [abs_mul, abs_of_pos (inv_pos.mpr heρ_pos)]
        have h1 : |(CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ| ≤ 3 * ‖e‖ ^ 2 * ‖x‖ := by
          calc
            |(CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ|
                = ‖(CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖(CommJordan.quadOp ℝ e (toBidual A x)).toDual‖ * ‖ρ‖ :=
                (CommJordan.quadOp ℝ e (toBidual A x)).toDual.le_opNorm ρ
            _ ≤ ‖CommJordan.quadOp ℝ e (toBidual A x)‖ * 1 :=
                mul_le_mul_of_nonneg_left hρ.norm_le_one (norm_nonneg _)
            _ = ‖CommJordan.quadOp ℝ e (toBidual A x)‖ := mul_one _
            _ ≤ 3 * ‖e‖ ^ 2 * ‖toBidual A x‖ := JBAlgebra.norm_quadOp_le_three e _
            _ = 3 * ‖e‖ ^ 2 * ‖x‖ := by rw [toBidual_apply, Bidual.norm_ofElem]
        calc
          (e.toDual ρ)⁻¹ * |(CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ|
              ≤ (e.toDual ρ)⁻¹ * (3 * ‖e‖ ^ 2 * ‖x‖) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr heρ_pos.le)
          _ = (e.toDual ρ)⁻¹ * (3 * ‖e‖ ^ 2) * ‖x‖ := by ring
      have hσ_state : IsJBState σ := by
        rw [isJBState_iff]
        refine ⟨?_, fun x hx ↦ ?_⟩
        · change (e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A 1)).toDual ρ = 1
          have hq1 : CommJordan.quadOp ℝ e (toBidual A 1) = e := by
            rw [map_one, CommJordan.quadOp_apply, mul_one, he_idem, mul_one]
            module
          rw [hq1, inv_mul_cancel₀ heρ]
        · change 0 ≤ (e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A x)).toDual ρ
          exact mul_nonneg (inv_nonneg.mpr heρ_pos.le)
            ((isPos_bidual_iff _).mp (isPos_quadOp e (hx.map (toBidual A))) ρ hρ)
      have hσu : σ u = 0 := by
        have h1 : 0 ≤ σ u := hσ_state.nonneg_of_isPos hu0
        have hq_r : CommJordan.quadOp ℝ e r = 0 := by
          have her : e * r = 0 := by
            dsimp only [e]; rw [sub_mul, one_mul, hr_idem, sub_self]
          rw [CommJordan.quadOp_apply, her, mul_zero, smul_zero, he_idem, her, sub_self]
        have hpos_diff : IsPos (CommJordan.quadOp ℝ e (r - toBidual A u)) :=
          isPos_quadOp e hr_ge
        rw [map_sub, hq_r, zero_sub] at hpos_diff
        have hle0 : (CommJordan.quadOp ℝ e (toBidual A u)).toDual ρ ≤ 0 := by
          have := (isPos_bidual_iff _).mp hpos_diff ρ hρ
          rw [Bidual.toDual_neg, neg_apply] at this; linarith
        have h2 : σ u ≤ 0 := by
          change (e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A u)).toDual ρ ≤ 0
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr heρ_pos.le) hle0
        linarith
      have hσω : σ = ω := huniq σ hσ_state hσu
      have hval : (e.toDual ρ)⁻¹ * (CommJordan.quadOp ℝ e (toBidual A a)).toDual ρ = ω a := by
        simpa [σ, σLM] using congrArg (fun f : StrongDual ℝ A ↦ f a) hσω
      have hmul := congrArg (fun t : ℝ ↦ e.toDual ρ * t) hval
      rw [← mul_assoc, mul_inv_cancel₀ heρ, one_mul, mul_comm] at hmul
      exact hmul
  refine ⟨e, he_idem, he_ω, fun φ ↦ ?_⟩
  apply Bidual.ext_of_state
  intro ρ hρ
  obtain ⟨ω₁, hω₁⟩ := exists_mul_dual_functional e ρ
  obtain ⟨ω₂, hω₂⟩ := exists_mul_dual_functional e ω₁
  let ψ : StrongDual ℝ A := (2 : ℝ) • ω₂ - ω₁
  have hquad_eval : ∀ χ : Bidual A, (CommJordan.quadOp ℝ e χ).toDual ρ = χ.toDual ψ := fun χ ↦ by
    rw [CommJordan.quadOp_apply, he_idem, Bidual.toDual_sub, Bidual.toDual_smul, sub_apply,
      smul_apply, smul_eq_mul, hω₁, hω₂, hω₁]
    simp only [ψ, map_sub, map_smul, smul_eq_mul]
  have hψ_eq : ψ = (e.toDual ρ) • ω := by
    ext a
    have h1 := congrArg (fun x : Bidual A ↦ x.toDual ρ) (hquad_elem a)
    rw [hquad_eval (toBidual A a), toBidual_apply, Bidual.ofElem_apply, Bidual.toDual_smul,
      smul_apply, smul_eq_mul] at h1
    simpa [mul_comm] using h1
  rw [hquad_eval φ, hψ_eq, map_smul, smul_eq_mul, Bidual.toDual_smul, smul_apply, smul_eq_mul,
    mul_comm]

end RangeAndExposed

end PaperLib.JBAlgebra.BidualExposedFactor

end

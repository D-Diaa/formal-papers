module

public import PaperLib.Computability.Complexity.PolynomialTime.TruncatedSeries
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.Genus
public import PaperLib.RingTheory.PowerSeries.TruncatedList
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.LinearAlgebra.Dimension.RankNullity
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Divisor.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Algebraic-Geometry Multiplication Codes and Constructive Laurent Expansions on the GS Tower

This module establishes the two core analytic/coding interfaces needed to construct linear-size
algebraic-geometry (AG) multiplication codes on the second Garcia–Stichtenoth tower:

1. **Riemann–Roch AG multiplication code properties:** for any subset `H ⊆ gsPoints E Q m` and
   degree parameter `d : ℕ` satisfying `2 * TauCeti.genus E K - 1 ≤ d - |H|` (and in particular
   whenever `|H| + 2 * Q ^ (m + 1) ≤ d`), the evaluation map `gsEvalMap : ℒ(d · P_∞) →ₗ[E] (H → E)`
   is surjective, multiplication maps `ℒ(d₁ · P_∞) × ℒ(d₂ · P_∞) → ℒ((d₁ + d₂) · P_∞)`, and
   every nonzero function in `ℒ(d · P_∞)` vanishes at most `d` times on `gsPoints E Q m`.
2. **Constructive polynomial-time Laurent expansions at `P_∞`:** using self-duality
   `y_j = x_{m - j}⁻¹` (`ord_{P_∞}(y_j) = Q ^ j`) in the uniformizer `t = x_m⁻¹`, we constructively
   compute the truncated power series of `y_j` (`gsInvSeriesList`) and the shifted power series of
   `t ^ (Q ^ (m - i)) * x_i` (`gsShiftedCoordSeries`), prove exact coefficient agreement with
   `TauCeti.Place.laurentCoeff`, and certify polynomial-time computability in unary `(N, M, m)` and
   a unary shift list (yielding `gsShiftedCoordSeries` when the shifts are `[Q ^ m, ..., Q ^ 0]`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.FieldTheory.IsGSTower.gsEvalMap`: `E`-linear evaluation of `ℒ(d · P_∞)` on `H`.
* `PaperLib.FieldTheory.GarciaStichtenoth.gsInvSeriesStep` and
  `PaperLib.FieldTheory.GarciaStichtenoth.gsInvSeriesList`: constructive truncated power series of
  `y_j = x_{m - j}⁻¹` at `P_∞`.
* `PaperLib.FieldTheory.GarciaStichtenoth.gsShiftInvSeries` and
  `PaperLib.FieldTheory.GarciaStichtenoth.gsShiftedCoordSeries`: constructive truncated power
  series of `t ^ (Q ^ (m - i)) * x_i` at `P_∞`.

## Main results

* `PaperLib.FieldTheory.IsGSTower.mul_mem_riemannRochSpace`: multiplication maps
  `ℒ(d₁ · P_∞) × ℒ(d₂ · P_∞) → ℒ((d₁ + d₂) · P_∞)`.
* `PaperLib.FieldTheory.IsGSTower.gsEvalMap_surjective`: surjectivity of evaluation on `H` under
  the Riemann–Roch degree bound `2 * TauCeti.genus E K - 1 ≤ (d : ℤ) - (H.card : ℤ)`.
* `PaperLib.FieldTheory.IsGSTower.gsEvalMap_surjective_of_card_add_two_mul_pow_le`: surjectivity
  corollary on `H` when `|H| + 2 * Q ^ (m + 1) ≤ d`.
* `PaperLib.FieldTheory.IsGSTower.card_zeros_le_of_mem_riemannRochSpace`: every nonzero function in
  `ℒ(d · P_∞)` has at most `d` zeros in `gsPoints E Q m`.
* `PaperLib.FieldTheory.IsGSTower.gsShiftedCoordSeries_spec`: exact agreement with
  `TauCeti.Place.laurentCoeff` at `P_∞`.
* `PaperLib.FieldTheory.GarciaStichtenoth.computableInPolyTime_gsShiftedCoordSeries_of_shifts`:
  polynomial-time computability of the shifted coordinate series in unary
  `((N, M), (m, shifts))`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections 2.2 and 7.4.
-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry Turing.MultiTapeTM
open PaperLib.Computability.TruncatedSeries PaperLib.PowerSeries
open scoped BigOperators

namespace PaperLib.FieldTheory

/-! ### 1. AG Multiplication Code Properties on `ℒ(d · P_∞)` -/

namespace IsGSTower

variable {E K : Type*} [Field E] [Fintype E] [DecidableEq E] [Field K] [Algebra E K]
variable {Q m : ℕ} {x : Fin (m + 1) → K}

/-- Every function in `ℒ(d · P_∞)` is integral at every splitting place `gsPlace h α`. -/
theorem mem_integers_gsPlace_of_mem_riemannRochSpace (hQ : 1 < Q)
    (hcard : Fintype.card E = Q ^ 2) (h : IsGSTower E Q m x) (d : ℕ)
    {f : K} (hf : f ∈ TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint
      (h.inftyPlace hQ hcard)))
    {α : Fin (m + 1) → E} (hα : α ∈ gsPoints E Q m) :
    f ∈ (h.gsPlace hQ hcard hα).integers := by
  have hmem := (TauCeti.mem_riemannRochSpace_iff.mp hf) (h.gsPlace hQ hcard hα)
  have hne : h.gsPlace hQ hcard hα ≠ h.inftyPlace hQ hcard := h.gsPlace_ne_inftyPlace hQ hcard hα
  have hcoeff : ((d : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)).coeff
      (h.gsPlace hQ hcard hα) = 0 := by
    simp [hne]
  rw [hcoeff, WithZero.exp_zero] at hmem
  exact (h.gsPlace hQ hcard hα).mem_integers_iff.mpr hmem

omit [DecidableEq E] in
/-- Multiplication maps `ℒ(d₁ · P_∞) × ℒ(d₂ · P_∞)` into `ℒ((d₁ + d₂) · P_∞)`. -/
theorem mul_mem_riemannRochSpace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) (d₁ d₂ : ℕ) {f₁ f₂ : K}
    (hf₁ : f₁ ∈ TauCeti.riemannRochSpace ((d₁ : ℤ) • WeilDivisor.ofPoint
      (h.inftyPlace hQ hcard)))
    (hf₂ : f₂ ∈ TauCeti.riemannRochSpace ((d₂ : ℤ) • WeilDivisor.ofPoint
      (h.inftyPlace hQ hcard))) :
    f₁ * f₂ ∈ TauCeti.riemannRochSpace (((d₁ + d₂ : ℕ) : ℤ) • WeilDivisor.ofPoint
      (h.inftyPlace hQ hcard)) := by
  rw [TauCeti.mem_riemannRochSpace_iff]
  intro P
  have h1 := (TauCeti.mem_riemannRochSpace_iff.mp hf₁) P
  have h2 := (TauCeti.mem_riemannRochSpace_iff.mp hf₂) P
  have hcoeff : (((d₁ + d₂ : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)).coeff P =
      ((d₁ : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)).coeff P +
        ((d₂ : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)).coeff P := by
    by_cases hP : P = h.inftyPlace hQ hcard
    · subst hP; simp
    · simp [hP]
  rw [hcoeff, WithZero.exp_add, map_mul]
  exact mul_le_mul' h1 h2

/-- The `E`-linear evaluation map `ℒ(d · P_∞) →ₗ[E] (H → E)` at a subset `H ⊆ gsPoints E Q m`. -/
noncomputable def gsEvalMap (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) (d : ℕ) {H : Finset (Fin (m + 1) → E)}
    (hH : H ⊆ gsPoints E Q m) :
    TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)) →ₗ[E]
      (H → E) where
  toFun f p := h.gsEval hQ hcard (hH p.property)
    ⟨f.val, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d f.property (hH p.property)⟩
  map_add' f₁ f₂ := by
    ext p
    exact map_add (h.gsEval hQ hcard (hH p.property))
      ⟨f₁.val,
        h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d f₁.property (hH p.property)⟩
      ⟨f₂.val,
        h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d f₂.property (hH p.property)⟩
  map_smul' c f := by
    ext p
    have h1 : (⟨(c • f).val, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d
        (c • f).property (hH p.property)⟩ : (h.gsPlace hQ hcard (hH p.property)).integers) =
        algebraMap E _ c *
          ⟨f.val, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d
            f.property (hH p.property)⟩ := by
      apply Subtype.ext
      exact Algebra.smul_def c f.val
    change h.gsEval hQ hcard (hH p.property) _ = c * h.gsEval hQ hcard (hH p.property) _
    rw [h1, map_mul, AlgHom.commutes]
    rfl

theorem gsEvalMap_apply (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) (d : ℕ) {H : Finset (Fin (m + 1) → E)}
    (hH : H ⊆ gsPoints E Q m)
    (f : TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hQ hcard)))
    (p : H) :
    h.gsEvalMap hQ hcard d hH f p =
      h.gsEval hQ hcard (hH p.property)
        ⟨f.val, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d f.property
          (hH p.property)⟩ := by rfl

/-- **Surjectivity of AG evaluation:** whenever `H ⊆ gsPoints E Q m` satisfies the Riemann–Roch
bound `2 * genus E K - 1 ≤ d - |H|`, the evaluation map `gsEvalMap : ℒ(d · P_∞) → (H → E)` is
surjective. -/
theorem gsEvalMap_surjective (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {d : ℕ} {H : Finset (Fin (m + 1) → E)}
    (hH : H ⊆ gsPoints E Q m) (hd : 2 * (TauCeti.genus E K : ℤ) - 1 ≤ (d : ℤ) - (H.card : ℤ)) :
    Function.Surjective (h.gsEvalMap hQ hcard d hH) := by
  classical
  have hFF : IsFunctionField E K := h.isFunctionField hQ hcard
  have hex : IsIntegrallyClosedIn E K := h.isIntegrallyClosedIn hQ hcard
  let Pinf := h.inftyPlace hQ hcard
  let D₁ : Divisor E K := (d : ℤ) • WeilDivisor.ofPoint Pinf
  let DH : Divisor E K :=
    ∑ α ∈ H.attach, WeilDivisor.ofPoint (h.gsPlace hQ hcard (hH α.property))
  let D₂ : Divisor E K := D₁ - DH
  have hdeg_D₁ : Divisor.degree D₁ = (d : ℤ) := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hQ hcard]
    simp
  have hdeg_DH : Divisor.degree DH = (H.card : ℤ) := by
    rw [map_sum]
    calc ∑ α ∈ H.attach,
          Divisor.degree (WeilDivisor.ofPoint (h.gsPlace hQ hcard (hH α.property)))
        = ∑ _α ∈ H.attach, (1 : ℤ) := Finset.sum_congr rfl fun α _ => by
            rw [Divisor.degree_ofPoint, h.degree_gsPlace hQ hcard (hH α.property)]; rfl
      _ = (H.card : ℤ) := by simp
  have hdeg_D₂ : Divisor.degree D₂ = (d : ℤ) - (H.card : ℤ) := by
    rw [map_sub, hdeg_D₁, hdeg_DH]
  have hdim_D₁ : (Divisor.dim D₁ : ℤ) = (d : ℤ) + 1 - TauCeti.genus E K := by
    rw [Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hFF hex
      (by rw [hdeg_D₁]; omega), hdeg_D₁]
  have hdim_D₂ : (Divisor.dim D₂ : ℤ) = (d : ℤ) - (H.card : ℤ) + 1 - TauCeti.genus E K := by
    rw [Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hFF hex
      (by rw [hdeg_D₂]; omega), hdeg_D₂]
  -- Compute coefficients of `DH` using injectivity of `gsPlace`.
  have hDH_coeff : ∀ P : Place E K, DH.coeff P =
      if ∃ α : H, h.gsPlace hQ hcard (hH α.property) = P then 1 else 0 := by
    intro P
    have hsum_coeff : ∀ s : Finset H,
        (∑ α ∈ s, WeilDivisor.ofPoint (h.gsPlace hQ hcard (hH α.property))).coeff P =
          ∑ α ∈ s, (WeilDivisor.ofPoint (h.gsPlace hQ hcard (hH α.property))).coeff P := by
      intro s
      induction s using Finset.induction with
      | empty => simp [WeilDivisor.coeff_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]
    change
      (∑ α ∈ H.attach, WeilDivisor.ofPoint (h.gsPlace hQ hcard (hH α.property))).coeff P = _
    rw [hsum_coeff H.attach]
    by_cases hexP : ∃ α : H, h.gsPlace hQ hcard (hH α.property) = P
    · obtain ⟨α₀, hα₀⟩ := hexP
      rw [ite_eq_left ⟨α₀, hα₀⟩, Finset.sum_eq_single α₀]
      · rw [hα₀, WeilDivisor.coeff_ofPoint_self]
      · intro α _ hne
        have hneP : P ≠ h.gsPlace hQ hcard (hH α.property) := fun hEq =>
          hne (Subtype.ext (h.gsPlace_injective hQ hcard (hH α.property) (hH α₀.property)
            (hEq.symm.trans hα₀.symm)))
        exact WeilDivisor.coeff_ofPoint_of_ne hneP
      · intro hnot; exact absurd (Finset.mem_attach _ α₀) hnot
    · rw [ite_eq_right hexP]
      refine Finset.sum_eq_zero fun α _ => ?_
      have hneP : P ≠ h.gsPlace hQ hcard (hH α.property) := fun hEq => hexP ⟨α, hEq.symm⟩
      exact WeilDivisor.coeff_ofPoint_of_ne hneP
  -- Identify `ker (gsEvalMap)` with `riemannRochSpace D₂` via `Submodule.comap`.
  have hD₂_le : D₂ ≤ D₁ := by
    intro P
    change D₁.coeff P - DH.coeff P ≤ D₁.coeff P
    rw [hDH_coeff P]
    split_ifs <;> omega
  have hRR_le : TauCeti.riemannRochSpace D₂ ≤ TauCeti.riemannRochSpace D₁ :=
    TauCeti.riemannRochSpace_mono hD₂_le
  let incl : TauCeti.riemannRochSpace D₂ →ₗ[E] TauCeti.riemannRochSpace D₁ :=
    Submodule.inclusion hRR_le
  have hker_eq : LinearMap.ker (h.gsEvalMap hQ hcard d hH) = LinearMap.range incl := by
    ext ⟨f, hf₁⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, incl, Submodule.inclusion_apply,
      Subtype.ext_iff, funext_iff]
    constructor
    · intro hzero
      have hf₂ : f ∈ TauCeti.riemannRochSpace D₂ := by
        rw [TauCeti.mem_riemannRochSpace_iff]
        intro P
        by_cases hexP : ∃ α : H, h.gsPlace hQ hcard (hH α.property) = P
        · obtain ⟨α, rfl⟩ := hexP
          have hne : h.gsPlace hQ hcard (hH α.property) ≠ Pinf :=
            h.gsPlace_ne_inftyPlace hQ hcard (hH α.property)
          have hD₂P : D₂.coeff (h.gsPlace hQ hcard (hH α.property)) = -1 := by
            change D₁.coeff _ - DH.coeff _ = -1
            rw [hDH_coeff, ite_eq_left ⟨α, rfl⟩]
            simp [D₁, hne]
          rw [hD₂P]
          by_cases hf0 : f = 0
          · subst hf0; simp
          · have hpos : 0 < (h.gsPlace hQ hcard (hH α.property)).ord f :=
              (h.gsEval_eq_zero_iff_ord_pos hQ hcard (hH α.property) _ hf0).mp (hzero α)
            rw [← (h.gsPlace hQ hcard (hH α.property)).mem_filtration_iff,
              (h.gsPlace hQ hcard (hH α.property)).mem_filtration_iff_le_ord hf0]
            omega
        · have hD₂P : D₂.coeff P = D₁.coeff P := by
            change D₁.coeff P - DH.coeff P = D₁.coeff P
            rw [hDH_coeff P, ite_eq_right hexP, sub_zero]
          rw [hD₂P]
          exact (TauCeti.mem_riemannRochSpace_iff.mp hf₁) P
      exact ⟨⟨f, hf₂⟩, rfl⟩
    · rintro ⟨⟨g, hg₂⟩, rfl⟩ α
      by_cases hg0 : g = 0
      · subst hg0
        change h.gsEval hQ hcard (hH α.property) 0 = 0
        exact map_zero _
      · change h.gsEval hQ hcard (hH α.property) ⟨g, _⟩ = 0
        rw [h.gsEval_eq_zero_iff_ord_pos hQ hcard (hH α.property) _ hg0]
        have hmem :=
          (TauCeti.mem_riemannRochSpace_iff.mp hg₂) (h.gsPlace hQ hcard (hH α.property))
        have hne : h.gsPlace hQ hcard (hH α.property) ≠ Pinf :=
          h.gsPlace_ne_inftyPlace hQ hcard (hH α.property)
        have hD₂P : D₂.coeff (h.gsPlace hQ hcard (hH α.property)) = -1 := by
          change D₁.coeff _ - DH.coeff _ = -1
          rw [hDH_coeff, ite_eq_left ⟨α, rfl⟩]
          simp [D₁, hne]
        rw [hD₂P, ← (h.gsPlace hQ hcard (hH α.property)).mem_filtration_iff,
          (h.gsPlace hQ hcard (hH α.property)).mem_filtration_iff_le_ord hg0] at hmem
        dsimp only
        omega
  have : FiniteDimensional E (TauCeti.riemannRochSpace D₁) :=
    TauCeti.finiteDimensional_riemannRochSpace hFF D₁
  have hker_fin : Module.finrank E (LinearMap.ker (h.gsEvalMap hQ hcard d hH)) =
      Divisor.dim D₂ := by
    rw [hker_eq, LinearMap.finrank_range_of_inj (Submodule.inclusion_injective hRR_le),
      Divisor.dim_def]
  have hrk := LinearMap.finrank_range_add_finrank_ker (h.gsEvalMap hQ hcard d hH)
  rw [hker_fin] at hrk
  have hrk' : Module.finrank E (LinearMap.range (h.gsEvalMap hQ hcard d hH)) + Divisor.dim D₂ =
      Divisor.dim D₁ := by
    rw [Divisor.dim_def D₁]
    exact hrk
  have hrange_fin : Module.finrank E (LinearMap.range (h.gsEvalMap hQ hcard d hH)) = H.card := by
    omega
  rw [← LinearMap.range_eq_top]
  exact Submodule.eq_top_of_finrank_eq (by rw [hrange_fin, Module.finrank_pi, Fintype.card_coe])

/-- **Surjectivity of AG evaluation (tower degree bound):** whenever `H ⊆ gsPoints E Q m` and
`|H| + 2 * Q ^ (m + 1) ≤ d`, the evaluation map `gsEvalMap : ℒ(d · P_∞) → (H → E)` is
surjective. -/
theorem gsEvalMap_surjective_of_card_add_two_mul_pow_le (hQ : 1 < Q)
    (hcard : Fintype.card E = Q ^ 2) (h : IsGSTower E Q m x) {d : ℕ}
    {H : Finset (Fin (m + 1) → E)} (hH : H ⊆ gsPoints E Q m)
    (hd : H.card + 2 * Q ^ (m + 1) ≤ d) :
    Function.Surjective (h.gsEvalMap hQ hcard d hH) :=
  have hg : TauCeti.genus E K < Q ^ (m + 1) := h.genus_lt hQ hcard
  h.gsEvalMap_surjective hQ hcard hH (by omega)

/-- **Zero-count bound for AG codes:** every nonzero function in `ℒ(d · P_∞)` vanishes at most `d`
points of `gsPoints E Q m`. -/
theorem card_zeros_le_of_mem_riemannRochSpace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) (d : ℕ) {f : K} (hf0 : f ≠ 0)
    (hf : f ∈ TauCeti.riemannRochSpace ((d : ℤ) • WeilDivisor.ofPoint
      (h.inftyPlace hQ hcard)))
    (Z : Finset (Fin (m + 1) → E)) (hZ : Z ⊆ gsPoints E Q m)
    (hzero : ∀ α : Z, h.gsEval hQ hcard (hZ α.property)
      ⟨f, h.mem_integers_gsPlace_of_mem_riemannRochSpace hQ hcard d hf (hZ α.property)⟩ = 0) :
    Z.card ≤ d := by
  classical
  have hFF : IsFunctionField E K := h.isFunctionField hQ hcard
  let Pinf := h.inftyPlace hQ hcard
  let divf : Divisor E K := Divisor.principal hFF (Units.mk0 f hf0)
  have hdeg0 : Divisor.degree divf = 0 := Divisor.degree_principal hFF (Units.mk0 f hf0)
  rw [Divisor.degree_eq_sum_support] at hdeg0
  have hcoeff_eq : ∀ P : Place E K, divf P = P.ord f := fun P =>
    Divisor.coeff_principal hFF (Units.mk0 f hf0) P
  let PZ : Finset (Place E K) := Z.attach.image fun α => h.gsPlace hQ hcard (hZ α.property)
  have hPZ_card : PZ.card = Z.card := by
    rw [Finset.card_image_of_injective _ (fun a b hab =>
      Subtype.ext (h.gsPlace_injective hQ hcard (hZ a.property) (hZ b.property) hab)),
      Finset.card_attach]
  have hPZ_sub : PZ ⊆ divf.support := by
    intro P hP
    obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hP
    rw [Finsupp.mem_support_iff, hcoeff_eq]
    have hpos : 0 < (h.gsPlace hQ hcard (hZ α.property)).ord f :=
      (h.gsEval_eq_zero_iff_ord_pos hQ hcard (hZ α.property) _ hf0).mp (hzero α)
    omega
  have hinf_ord : -(d : ℤ) ≤ Pinf.ord f := by
    have hmem := (TauCeti.mem_riemannRochSpace_iff.mp hf) Pinf
    have hcoeff : ((d : ℤ) • WeilDivisor.ofPoint Pinf).coeff Pinf = (d : ℤ) := by simp
    rw [hcoeff, ← neg_neg (d : ℤ), ← Pinf.mem_filtration_iff,
      Pinf.mem_filtration_iff_le_ord hf0] at hmem
    exact hmem
  have hother_nonneg : ∀ P : Place E K, P ≠ Pinf → 0 ≤ divf P * (P.degree : ℤ) := by
    intro P hne
    rw [hcoeff_eq]
    have hmem := (TauCeti.mem_riemannRochSpace_iff.mp hf) P
    have hcoeff : ((d : ℤ) • WeilDivisor.ofPoint Pinf).coeff P = 0 := by simp [hne]
    rw [hcoeff, WithZero.exp_zero, ← P.mem_integers_iff, P.mem_integers_iff_ord_nonneg] at hmem
    exact mul_nonneg hmem (Int.natCast_nonneg _)
  have hPZ_ge : (Z.card : ℤ) ≤ ∑ P ∈ PZ, divf P * (P.degree : ℤ) := by
    rw [← hPZ_card]
    calc (PZ.card : ℤ) = ∑ _P ∈ PZ, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ PZ, divf P * (P.degree : ℤ) := Finset.sum_le_sum fun P hP => by
          obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hP
          rw [hcoeff_eq, h.degree_gsPlace hQ hcard (hZ α.property)]
          have hpos : 0 < (h.gsPlace hQ hcard (hZ α.property)).ord f :=
            (h.gsEval_eq_zero_iff_ord_pos hQ hcard (hZ α.property) _ hf0).mp (hzero α)
          omega
  have hrest_ge : -(d : ℤ) ≤ ∑ P ∈ divf.support \ PZ, divf P * (P.degree : ℤ) := by
    by_cases hinf_mem : Pinf ∈ divf.support \ PZ
    · rw [← Finset.add_sum_erase _ _ hinf_mem]
      have h1 : -(d : ℤ) ≤ divf Pinf * (Pinf.degree : ℤ) := by
        rw [hcoeff_eq, h.degree_inftyPlace hQ hcard]
        simp only [Nat.cast_one, mul_one]
        exact hinf_ord
      have h2 : 0 ≤ ∑ P ∈ (divf.support \ PZ).erase Pinf, divf P * (P.degree : ℤ) :=
        Finset.sum_nonneg fun P hP => hother_nonneg P (Finset.ne_of_mem_erase hP)
      linarith
    · have h2 : 0 ≤ ∑ P ∈ divf.support \ PZ, divf P * (P.degree : ℤ) :=
        Finset.sum_nonneg fun P hP => hother_nonneg P fun hEq => hinf_mem (hEq ▸ hP)
      linarith
  have hsplit : ∑ P ∈ divf.support, divf P * (P.degree : ℤ) =
      (∑ P ∈ PZ, divf P * (P.degree : ℤ)) + ∑ P ∈ divf.support \ PZ, divf P * (P.degree : ℤ) :=
    (Finset.sum_sdiff hPZ_sub).symm.trans (add_comm _ _)
  omega

end IsGSTower

/-! ### 2. Constructive Truncated Laurent Series at `P_∞` -/

namespace GarciaStichtenoth

section LaurentSeriesConstruction

/-- One step of the constructive power series recurrence for `y_{j+1} ^ Q + y_{j+1} =
y_j ^ Q / (y_j ^ (Q - 1) + 1)` modulo `T ^ N`. -/
@[expose]
def gsInvSeriesStep {E : Type*} [Ring E] (N Q : ℕ) (y : List E) : List E :=
  let yPowQm1 := psPowTrunc N y (Q - 1)
  let invDenom := psInvOnePlus N yPowQm1
  let yPowQ := psPowQTrunc N Q y
  let rhs := polyMulTrunc N yPowQ invDenom
  psSolveAS N Q rhs

@[simp]
theorem length_gsInvSeriesStep {E : Type*} [Ring E] (N Q : ℕ) (y : List E) :
    (gsInvSeriesStep N Q y).length = N :=
  length_psSolveAS N Q _

/-- Constructive list `[y_0, y_1, ..., y_m]` of truncated power series modulo `T ^ M` for the
reversed-inverted coordinates `y_j = x_{m - j}⁻¹` at `P_∞`. -/
@[expose]
def gsInvSeriesList {E : Type*} [Ring E] (M Q : ℕ) : ℕ → List (List E)
  | 0 => [psVarT E M]
  | m + 1 =>
    let prev := gsInvSeriesList M Q m
    let yLast := prev.getD m (psVarT E M)
    prev ++ [gsInvSeriesStep M Q yLast]

@[simp]
theorem length_gsInvSeriesList {E : Type*} [Ring E] (M Q : ℕ) :
    ∀ m : ℕ, (gsInvSeriesList (E := E) M Q m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [gsInvSeriesList, length_gsInvSeriesList M Q m]

/-- Convert the power series `y_j` (with `ord(y_j) = s` and leading coeff `1`) into the truncated
power series of `t ^ s * y_j⁻¹ = (y_j / T ^ s)⁻¹` of length `N`. -/
@[expose]
def gsShiftInvSeries {E : Type*} [Ring E] (N s : ℕ) (y : List E) : List E :=
  let g := padTrunc N (y.drop s)
  let g0 := (List.range N).map fun k => if k = 0 then 0 else g.getD k 0
  psInvOnePlus N g0

@[simp]
theorem length_gsShiftInvSeries {E : Type*} [Ring E] (N s : ℕ) (y : List E) :
    (gsShiftInvSeries N s y).length = N :=
  length_psInvOnePlus N _

/-- The constant term of `gsShiftInvSeries N s y` is `1` whenever `0 < N`. -/
theorem getD_gsShiftInvSeries_zero {E : Type*} [CommRing E] {N s : ℕ} (hN : 0 < N)
    (y : List E) : (gsShiftInvSeries N s y).getD 0 0 = 1 := by
  dsimp only [gsShiftInvSeries]
  let g := padTrunc N (y.drop s)
  let g0 := (List.range N).map fun k => if k = 0 then (0 : E) else g.getD k 0
  have hg0 : g0.getD 0 0 = 0 := by simp [g0, List.getD_eq_getElem?_getD, hN]
  have hspec := psInvOnePlus_spec N hg0 0 hN
  rw [getD_polyMulTrunc N _ _ 0, ite_eq_left hN, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (listToPoly (polyAdd N (psOne N) g0)).coeff i *
        (listToPoly (psInvOnePlus N g0)).coeff j) 0,
    Finset.sum_range_one] at hspec
  simp only [Nat.sub_zero, ↓reduceIte, coeff_listToPoly, getD_polyAdd, hN, getD_psOne, hg0,
    add_zero, one_mul] at hspec
  exact hspec

/-- Constructive list `[s_0, ..., s_m]` of length-`N` truncated power series for the shifted
coordinates `t ^ (Q ^ (m - i)) * x_i` at `P_∞` (using working precision `M` with `N + Q ^ m ≤
  M`). -/
@[expose]
def gsShiftedCoordSeries {E : Type*} [Ring E] (N M Q m : ℕ) : List (List E) :=
  let ys := gsInvSeriesList (E := E) M Q m
  (List.range (m + 1)).map fun i =>
    gsShiftInvSeries N (Q ^ (m - i)) (ys.getD (m - i) [])

@[simp]
theorem length_gsShiftedCoordSeries {E : Type*} [Ring E] (N M Q m : ℕ) :
    (gsShiftedCoordSeries (E := E) N M Q m).length = m + 1 := by
  simp [gsShiftedCoordSeries]

theorem gsShiftedCoordSeries_eq_map {E : Type*} [Ring E] (N M Q m : ℕ) :
    gsShiftedCoordSeries (E := E) N M Q m =
      (List.range (m + 1)).map fun i =>
        gsShiftInvSeries N (Q ^ (m - i)) ((gsInvSeriesList (E := E) M Q m).getD (m - i) []) := rfl

end LaurentSeriesConstruction

end GarciaStichtenoth

open GarciaStichtenoth

/-! ### 3. Exactness Against `TauCeti.Place.laurentCoeff` -/

private lemma laurentCoeff_eq_powerSeriesCoeff {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1)
    {z : K} (hz : z ∈ P.integers) (k : ℕ) :
    P.laurentCoeff hP ht (k : ℤ) z =
      PowerSeries.coeff k (P.powerSeriesExpansion hP ht ⟨z, hz⟩) := by
  rw [Place.laurentCoeff_apply]
  have h1 := P.laurentSeriesExpansion_coe hP ht ⟨z, hz⟩
  exact (congrArg (fun s => HahnSeries.coeff s (k : ℤ)) h1).trans
    (HahnSeries.ofPowerSeries_apply_coeff _ k)

private lemma laurentCoeff_mul_of_mem_integers {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1)
    {a b : K} (ha : a ∈ P.integers) (hb : b ∈ P.integers) (k : ℕ) :
    P.laurentCoeff hP ht (k : ℤ) (a * b) =
      ∑ i ∈ Finset.range (k + 1),
        P.laurentCoeff hP ht (i : ℤ) a * P.laurentCoeff hP ht ((k - i : ℕ) : ℤ) b := by
  have hab : a * b ∈ P.integers := mul_mem ha hb
  rw [laurentCoeff_eq_powerSeriesCoeff P hP ht hab k]
  have hmul : (⟨a * b, hab⟩ : P.integers) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [hmul, map_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (P.powerSeriesExpansion hP ht ⟨a, ha⟩) *
      PowerSeries.coeff j (P.powerSeriesExpansion hP ht ⟨b, hb⟩)) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [laurentCoeff_eq_powerSeriesCoeff P hP ht ha i,
    laurentCoeff_eq_powerSeriesCoeff P hP ht hb (k - i)]

private lemma powerSeries_coeff_pow_Q {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (A : PowerSeries E) (k : ℕ) :
    PowerSeries.coeff k (A ^ Q) =
      if k % Q = 0 then (PowerSeries.coeff (k / Q) A) ^ Q else 0 := by
  let p : E[X] := A.trunc (k + 1)
  have htrunc : PowerSeries.coeff k (A ^ Q) = (p ^ Q).coeff k := by
    have hrem : ∃ B : PowerSeries E, A = (p : PowerSeries E) + PowerSeries.X ^ (k + 1) * B := by
      let B : PowerSeries E := PowerSeries.mk fun n => PowerSeries.coeff (n + (k + 1)) A
      refine ⟨B, ?_⟩
      ext n
      rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      by_cases hn : n < k + 1
      · simp only [hn, ↓reduceIte, PowerSeries.coeff_X_pow_mul', Nat.not_le.mpr hn, add_zero]
      · simp only [hn, ↓reduceIte, zero_add, PowerSeries.coeff_X_pow_mul',
          Nat.le_of_not_lt hn, PowerSeries.coeff_mk, B]
        rw [Nat.sub_add_cancel (Nat.le_of_not_lt hn)]
    obtain ⟨B, hB⟩ := hrem
    have hpow_add : ∀ (X₁ X₂ : PowerSeries E), (X₁ + X₂) ^ Q = X₁ ^ Q + X₂ ^ Q :=
      add_pow_of_card_eq_sq hQ hcard
    rw [hB, hpow_add, map_add, mul_pow, ← pow_mul, ← Polynomial.coe_pow, Polynomial.coeff_coe,
      PowerSeries.coeff_X_pow_mul']
    have hlt : ¬((k + 1) * Q ≤ k) := by nlinarith
    simp [hlt]
  rw [htrunc]
  have hp_pow : p ^ Q = ∑ i ∈ Finset.range (k + 1), C (p.coeff i ^ Q) * X ^ (i * Q) := by
    have hsum_p : p = ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * X ^ i := by
      have h1 := Polynomial.as_sum_range' p (k + 1) (PowerSeries.natDegree_trunc_lt A k)
      simpa only [← Polynomial.C_mul_X_pow_eq_monomial] using h1
    have hpow_sum : ∀ (s : Finset ℕ) (g : ℕ → E[X]),
        (∑ i ∈ s, g i) ^ Q = ∑ i ∈ s, (g i) ^ Q := by
      intro s g
      induction s using Finset.induction with
      | empty => simp [zero_pow (by omega : Q ≠ 0)]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_of_card_eq_sq hQ hcard, ih]
    conv_lhs => rw [hsum_p]
    rw [hpow_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hp_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (C (p.coeff i ^ Q) * X ^ (i * Q)).coeff k =
        if i * Q = k then (PowerSeries.coeff i A) ^ Q else 0 := by
    intro i hi
    rw [Polynomial.coeff_C_mul_X_pow]
    have hci : p.coeff i = PowerSeries.coeff i A := by
      simp [p, PowerSeries.coeff_trunc, Finset.mem_range.mp hi]
    rw [hci]
    simp [eq_comm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmod : k % Q = 0
  · rw [ite_eq_left hmod]
    have hdiv_lt : k / Q ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self k Q))
    rw [Finset.sum_eq_single (k / Q)]
    · rw [ite_eq_left (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod))]
    · intro i _ hne
      rw [ite_eq_right fun hEq => hne (by rw [← hEq, Nat.mul_div_cancel i (by omega : 0 < Q)])]
    · intro hnot; exact absurd hdiv_lt hnot
  · rw [ite_eq_right hmod]
    refine Finset.sum_eq_zero fun i _ => ite_eq_right fun hEq => hmod ?_
    rw [← hEq, Nat.mul_mod_left]

private lemma laurentCoeff_pow_Q_of_mem_integers {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1)
    {a : K} (ha : a ∈ P.integers) (k : ℕ) :
    P.laurentCoeff hP ht (k : ℤ) (a ^ Q) =
      if k % Q = 0 then (P.laurentCoeff hP ht ((k / Q : ℕ) : ℤ) a) ^ Q else 0 := by
  have haQ : a ^ Q ∈ P.integers := pow_mem ha Q
  rw [laurentCoeff_eq_powerSeriesCoeff P hP ht haQ k,
    show (⟨a ^ Q, haQ⟩ : P.integers) = ⟨a, ha⟩ ^ Q from rfl, map_pow,
    powerSeries_coeff_pow_Q hQ hcard]
  split_ifs with hmod
  · rw [laurentCoeff_eq_powerSeriesCoeff P hP ht ha (k / Q)]
  · rfl

/-- Truncated Cauchy multiplication `polyMulTrunc` preserves agreement with `Place.laurentCoeff`
on integral elements. -/
theorem list_agree_mul {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1) {N : ℕ}
    {a b : K} (ha : a ∈ P.integers) (hb : b ∈ P.integers) {fa fb : List E}
    (hfa : ∀ k < N, fa.getD k 0 = P.laurentCoeff hP ht (k : ℤ) a)
    (hfb : ∀ k < N, fb.getD k 0 = P.laurentCoeff hP ht (k : ℤ) b) :
    ∀ k < N, (polyMulTrunc N fa fb).getD k 0 = P.laurentCoeff hP ht (k : ℤ) (a * b) := by
  intro k hk
  rw [getD_polyMulTrunc, ite_eq_left hk, laurentCoeff_mul_of_mem_integers P hP ht ha hb k,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (listToPoly fa).coeff i * (listToPoly fb).coeff j) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_lt : i < N := by rw [Finset.mem_range] at hi; omega
  have hki_lt : k - i < N := by omega
  rw [coeff_listToPoly, coeff_listToPoly, hfa i hi_lt, hfb (k - i) hki_lt]

/-- Truncated powering `psPowTrunc` preserves agreement with `Place.laurentCoeff` on integral
elements. -/
theorem list_agree_pow {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1) {N : ℕ}
    {a : K} (ha : a ∈ P.integers) {fa : List E}
    (hfa : ∀ k < N, fa.getD k 0 = P.laurentCoeff hP ht (k : ℤ) a) :
    ∀ (r : ℕ) (k : ℕ), k < N →
      (psPowTrunc N fa r).getD k 0 = P.laurentCoeff hP ht (k : ℤ) (a ^ r)
  | 0, k, hk => by
    have h1 : (1 : K) = algebraMap E K 1 := (map_one _).symm
    rw [pow_zero, h1, P.laurentCoeff_algebraMap hP ht (k : ℤ) 1, psPowTrunc_zero, getD_psOne]
    simp [hk]
  | r + 1, k, hk => by
    rw [pow_succ']
    exact list_agree_mul P hP ht ha (pow_mem ha r) hfa
      (fun j hj => list_agree_pow P hP ht ha hfa r j hj) k hk

/-- Truncated series inversion `psInvOnePlus` computes `Place.laurentCoeff` of `(1 + g)⁻¹`
whenever `0 < P.ord g`. -/
theorem list_agree_invOnePlus {E K : Type*} [Field E] [Field K] [Algebra E K]
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1) {N : ℕ}
    {g : K} (hg_pos : 0 < P.ord g) {fg : List E}
    (hfg : ∀ k < N, fg.getD k 0 = P.laurentCoeff hP ht (k : ℤ) g) :
    ∀ k < N, (psInvOnePlus N fg).getD k 0 = P.laurentCoeff hP ht (k : ℤ) ((1 + g)⁻¹) := by
  have hg_int : g ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hg_pos.le
  have h1g_ord : P.ord (1 + g) = 0 := by
    by_cases hg0 : g = 0
    · subst hg0; simp
    · rw [P.ord_add_eq_min_of_ord_ne one_ne_zero hg0 (by rw [P.ord_one]; omega),
        P.ord_one, min_eq_left hg_pos.le]
  have h1g_ne : (1 : K) + g ≠ 0 := fun h => by
    have : g = -1 := eq_neg_of_add_eq_zero_right h
    rw [this, P.ord_neg, P.ord_one] at hg_pos; omega
  have hinv_int : (1 + g)⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, h1g_ord, neg_zero]
  have h1g_int : (1 : K) + g ∈ P.integers := add_mem (one_mem _) hg_int
  intro k hk
  have hN0 : 0 < N := by omega
  have hfg0' : fg.getD 0 0 = 0 := by
    rw [hfg 0 hN0]; exact P.laurentCoeff_eq_zero_of_lt_ord hP ht (by simpa using hg_pos)
  have hspec := psInvOnePlus_spec N hfg0'
  have h1g_coeff : ∀ j < N, (polyAdd N (psOne N) fg).getD j 0 =
      P.laurentCoeff hP ht (j : ℤ) (1 + g) := by
    intro j hj
    rw [getD_polyAdd, ite_eq_left hj, getD_psOne, ite_eq_left hj, map_add,
      show (1 : K) = algebraMap E K 1 from (map_one _).symm,
      P.laurentCoeff_algebraMap hP ht (j : ℤ) 1, hfg j hj]
    simp
  have h1g0 : P.laurentCoeff hP ht ((0 : ℕ) : ℤ) (1 + g) = 1 := by
    rw [← h1g_coeff 0 hN0, getD_polyAdd, ite_eq_left hN0, getD_psOne, ite_eq_left hN0, hfg0']
    simp
  -- Strong induction on `k < N` comparing `(1 + g) * h = 1`!
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hprod_alg := hspec k hk
    rw [getD_polyMulTrunc, ite_eq_left hk, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => (listToPoly (polyAdd N (psOne N) fg)).coeff i *
          (listToPoly (psInvOnePlus N fg)).coeff j) k] at hprod_alg
    have hprod_laur : P.laurentCoeff hP ht (k : ℤ) ((1 + g) * (1 + g)⁻¹) =
        if k = 0 then 1 else 0 := by
      rw [mul_inv_cancel₀ h1g_ne, show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        P.laurentCoeff_algebraMap hP ht (k : ℤ) 1]
      simp
    rw [laurentCoeff_mul_of_mem_integers P hP ht h1g_int hinv_int k] at hprod_laur
    have heq_sum := hprod_alg.trans hprod_laur.symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at heq_sum
    have htail : ∑ i ∈ Finset.range k,
        (listToPoly (polyAdd N (psOne N) fg)).coeff (i + 1) *
          (listToPoly (psInvOnePlus N fg)).coeff (k - (i + 1)) =
        ∑ i ∈ Finset.range k,
          P.laurentCoeff hP ht ((i + 1 : ℕ) : ℤ) (1 + g) *
            P.laurentCoeff hP ht ((k - (i + 1) : ℕ) : ℤ) (1 + g)⁻¹ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [coeff_listToPoly, coeff_listToPoly, h1g_coeff (i + 1) (by omega),
        ih (k - (i + 1)) (by omega) (by omega)]
    rw [htail, coeff_listToPoly, coeff_listToPoly, h1g_coeff 0 hN0, h1g0, one_mul, one_mul,
      Nat.sub_zero] at heq_sum
    exact add_left_cancel heq_sum

private lemma gsInvSeriesStep_spec {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (P : Place E K) {t : K} (hP : P.degree = 1) (ht : P.ord t = 1) {N : ℕ}
    {y₁ y₂ : K} (hy₁ : 0 < P.ord y₁) (hy₂ : 0 < P.ord y₂)
    (heq : y₂ ^ Q + y₂ = y₁ ^ Q / (y₁ ^ (Q - 1) + 1))
    {fy₁ : List E} (hfy₁ : ∀ k < N, fy₁.getD k 0 = P.laurentCoeff hP ht (k : ℤ) y₁) :
    ∀ k < N, (gsInvSeriesStep N Q fy₁).getD k 0 = P.laurentCoeff hP ht (k : ℤ) y₂ := by
  have hy₁_int : y₁ ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hy₁.le
  have hy₂_int : y₂ ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr hy₂.le
  have hpow_pos : 0 < P.ord (y₁ ^ (Q - 1)) := by
    rw [P.ord_pow]; exact mul_pos (Int.natCast_pos.mpr (by omega)) hy₁
  have hpow_agree := list_agree_pow P hP ht hy₁_int hfy₁ (Q - 1)
  have hinv_agree := list_agree_invOnePlus P hP ht hpow_pos hpow_agree
  have hpowQ_agree : ∀ k < N, (psPowQTrunc N Q fy₁).getD k 0 =
      P.laurentCoeff hP ht (k : ℤ) (y₁ ^ Q) := by
    intro k hk
    rw [getD_psPowQTrunc, ite_eq_left hk,
      laurentCoeff_pow_Q_of_mem_integers hQ hcard P hP ht hy₁_int k]
    split_ifs with hmod
    · rw [hfy₁ (k / Q) (lt_of_le_of_lt (Nat.div_le_self k Q) hk)]
    · rfl
  have h1y_ord : P.ord (1 + y₁ ^ (Q - 1)) = 0 := by
    have hpow0 : y₁ ^ (Q - 1) ≠ 0 := fun h0 => by rw [h0, P.ord_zero] at hpow_pos; omega
    rw [P.ord_add_eq_min_of_ord_ne one_ne_zero hpow0 (by rw [P.ord_one]; omega),
      P.ord_one, min_eq_left hpow_pos.le]
  have hinv_int : (1 + y₁ ^ (Q - 1))⁻¹ ∈ P.integers := by
    rw [P.mem_integers_iff_ord_nonneg, P.ord_inv, h1y_ord, neg_zero]
  let rhsList := polyMulTrunc N (psPowQTrunc N Q fy₁)
    (psInvOnePlus N (psPowTrunc N fy₁ (Q - 1)))
  have hrhs_agree : ∀ k < N, rhsList.getD k 0 = P.laurentCoeff hP ht (k : ℤ) (y₂ ^ Q + y₂) := by
    intro k hk
    have hrhs_eq : y₂ ^ Q + y₂ = y₁ ^ Q * (1 + y₁ ^ (Q - 1))⁻¹ := by
      rw [heq, div_eq_mul_inv, add_comm]
    rw [hrhs_eq]
    exact list_agree_mul P hP ht (pow_mem hy₁_int Q) hinv_int hpowQ_agree hinv_agree k hk
  by_cases hN0 : N = 0
  · subst hN0; intro k hk; omega
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  have hrhs0 : rhsList.getD 0 0 = 0 := by
    rw [hrhs_agree 0 hNpos, map_add,
      P.laurentCoeff_eq_zero_of_lt_ord hP ht (by
        rw [P.ord_pow]; exact mul_pos (Int.natCast_pos.mpr (by omega)) hy₂),
      P.laurentCoeff_eq_zero_of_lt_ord hP ht (by simpa using hy₂), add_zero]
  obtain ⟨hLHS0, hspec⟩ := psSolveAS_spec hQ hrhs0
  -- Strong induction on `k < N` using uniqueness of solution to `c_k + c_{k/Q}^Q = rhs_k`!
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    have h1 := hspec k hk
    have h2 : P.laurentCoeff hP ht (k : ℤ) (y₂ ^ Q + y₂) =
        (if k % Q = 0 then (P.laurentCoeff hP ht ((k / Q : ℕ) : ℤ) y₂) ^ Q else 0) +
          P.laurentCoeff hP ht (k : ℤ) y₂ := by
      rw [map_add, laurentCoeff_pow_Q_of_mem_integers hQ hcard P hP ht hy₂_int k]
    rw [← hrhs_agree k hk, ← h1] at h2
    by_cases hk0 : k = 0
    · subst hk0
      rw [show gsInvSeriesStep N Q fy₁ = psSolveAS N Q rhsList from rfl, hLHS0]
      exact (P.laurentCoeff_eq_zero_of_lt_ord hP ht (by simpa using hy₂)).symm
    · have hdiv_lt : k / Q < k := Nat.div_lt_self (by omega) hQ
      have hterm : (if k % Q = 0 then ((psSolveAS N Q rhsList).getD (k / Q) 0) ^ Q else 0) =
          (if k % Q = 0 then (P.laurentCoeff hP ht ((k / Q : ℕ) : ℤ) y₂) ^ Q else 0) := by
        split_ifs
        · change (gsInvSeriesStep N Q fy₁).getD (k / Q) 0 ^ Q = _
          rw [ih (k / Q) hdiv_lt (hdiv_lt.trans hk)]
        · rfl
      rw [show gsInvSeriesStep N Q fy₁ = psSolveAS N Q rhsList from rfl]
      rw [hterm] at h2
      exact add_right_cancel (h2.trans (add_comm _ _))

/-- **Exactness of `gsShiftedCoordSeries`:** for every coordinate `i : Fin (m + 1)` and every
`k < N` (with `N + Q ^ m ≤ M`), the `k`-th coefficient of `(gsShiftedCoordSeries N M Q m)[i]`
equals `P_∞.laurentCoeff k (t ^ (Q ^ (m - i)) * x_i)` where `t = x_m⁻¹`. -/
theorem IsGSTower.gsShiftedCoordSeries_spec {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q m N M : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (hM : N + Q ^ m ≤ M) :
    let Pinf := h.inftyPlace hQ hcard
    let hdeg : Pinf.degree = 1 := h.degree_inftyPlace hQ hcard
    let t : K := (x (Fin.last m))⁻¹
    let ht : Pinf.ord t = 1 := by
      rw [Pinf.ord_inv]
      have h1 := h.ord_inftyPlace hQ hcard (Fin.last m)
      have h2 : Pinf.ord (x (Fin.last m)) = -1 := by
        simpa [Pinf, Fin.val_last] using h1
      rw [h2]; norm_num
    ∀ (i : Fin (m + 1)) (k : ℕ), k < N →
      ((gsShiftedCoordSeries (E := E) N M Q m).getD i.val []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (t ^ (Q ^ (m - i.val)) * x i) := by
  intro Pinf hdeg t ht
  let y : Fin (m + 1) → K := fun j => (x ⟨m - j.val, by omega⟩)⁻¹
  have hy_ord : ∀ j : Fin (m + 1), Pinf.ord (y j) = (Q : ℤ) ^ j.val := by
    intro j
    have h1 := h.ord_inftyPlace hQ hcard ⟨m - j.val, by omega⟩
    rw [Pinf.ord_inv, h1]
    simp [show m - (m - j.val) = j.val by omega]
  have hy_rev : IsGSTower E Q m y := by
    have hrev := h.reverse hQ
    have hy_eq : (fun j : Fin (m + 1) => (x j.rev)⁻¹) = y := by
      ext j; simp [y, Fin.rev]
    rwa [hy_eq] at hrev
  -- Step 1: prove `gsInvSeriesList M Q m` agrees with `y_j` for all `j ≤ m` and `k < M`!
  have hys_agree : ∀ (j : ℕ) (hj : j ≤ m) (k : ℕ), k < M →
      ((gsInvSeriesList (E := E) M Q m).getD j []).getD k 0 =
        Pinf.laurentCoeff hdeg ht (k : ℤ) (y ⟨j, by omega⟩) := by
    have hprefix : ∀ (n : ℕ) (hn : n ≤ m) (j : ℕ) (hj : j ≤ n) (k : ℕ), k < M →
        ((gsInvSeriesList (E := E) M Q n).getD j []).getD k 0 =
          Pinf.laurentCoeff hdeg ht (k : ℤ) (y ⟨j, by omega⟩) := by
      intro n
      induction n with
      | zero =>
        intro _ j hj k hk
        have hj0 : j = 0 := by omega
        subst hj0
        have hy0 : y ⟨0, by omega⟩ = t := by simp [y, t, Fin.last]
        rw [hy0, Place.laurentCoeff_apply, Place.laurentSeriesExpansion_uniformizer,
          HahnSeries.coeff_single]
        simp only [gsInvSeriesList, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
          Option.getD_some]
        rw [← List.getD_eq_getElem?_getD, getD_psVarT]
        simp [hk]
      | succ n ihn =>
        intro hn j hj k hk
        have hlen := length_gsInvSeriesList (E := E) M Q n
        by_cases hjn : j ≤ n
        · have hget : (gsInvSeriesList (E := E) M Q (n + 1)).getD j [] =
              (gsInvSeriesList (E := E) M Q n).getD j [] := by
            simp only [gsInvSeriesList, List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : j < (gsInvSeriesList (E := E) M Q n).length)]
          rw [hget]
          exact ihn (by omega) j hjn k hk
        · have hjeq : j = n + 1 := by omega
          subst hjeq
          have hget : (gsInvSeriesList (E := E) M Q (n + 1)).getD (n + 1) [] =
              gsInvSeriesStep M Q ((gsInvSeriesList (E := E) M Q n).getD n (psVarT E M)) := by
            simp only [gsInvSeriesList, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by omega : (gsInvSeriesList (E :=
                E) M Q n).length ≤ n + 1),
              hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          have hlast_eq : (gsInvSeriesList (E := E) M Q n).getD n (psVarT E M) =
              (gsInvSeriesList (E := E) M Q n).getD n [] := by
            simp [List.getD_eq_getElem?_getD]
          rw [hget, hlast_eq]
          have hpos1 : 0 < Pinf.ord (y ⟨n, by omega⟩) := by
            rw [hy_ord]; exact pow_pos (by omega) _
          have hpos2 : 0 < Pinf.ord (y ⟨n + 1, by omega⟩) := by
            rw [hy_ord]; exact pow_pos (by omega) _
          have heq_y : y ⟨n + 1, by omega⟩ ^ Q + y ⟨n + 1, by omega⟩ =
              y ⟨n, by omega⟩ ^ Q / (y ⟨n, by omega⟩ ^ (Q - 1) + 1) := by
            have h1 := hy_rev.equation ⟨n, by omega⟩
            have hcast : (⟨n, by omega⟩ : Fin m).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
            have hsucc : (⟨n, by omega⟩ : Fin m).succ = ⟨n + 1, by omega⟩ := Fin.ext rfl
            simpa [hcast, hsucc] using h1
          exact gsInvSeriesStep_spec hQ hcard Pinf hdeg ht hpos1 hpos2 heq_y
            (fun r hr => ihn (by omega) n le_rfl r hr) k hk
    exact hprefix m le_rfl
  -- Step 2: check leading coefficient of `y_j` is `1` (`t ^ (-Q^j) * y_j ≡ 1 mod T`)!
  have hy_lead : ∀ j : Fin (m + 1),
      Pinf.laurentCoeff hdeg ht ((Q ^ j.val : ℕ) : ℤ) (y j) = 1 := by
    intro j
    have hind : ∀ (n : ℕ) (hn : n ≤ m),
        Pinf.laurentCoeff hdeg ht ((Q ^ n : ℕ) : ℤ) (y ⟨n, by omega⟩) = 1 := by
      intro n
      induction n with
      | zero =>
        intro _
        have hy0 : y ⟨0, by omega⟩ = t := by simp [y, t, Fin.last]
        rw [pow_zero, hy0, Place.laurentCoeff_apply, Place.laurentSeriesExpansion_uniformizer,
          HahnSeries.coeff_single]
        simp
      | succ n ihn =>
        intro hn
        have heq_y : y ⟨n + 1, by omega⟩ ^ Q + y ⟨n + 1, by omega⟩ =
            y ⟨n, by omega⟩ ^ Q * (1 + y ⟨n, by omega⟩ ^ (Q - 1))⁻¹ := by
          have h1 := hy_rev.equation ⟨n, by omega⟩
          have hcast : (⟨n, by omega⟩ : Fin m).castSucc = ⟨n, by omega⟩ := Fin.ext rfl
          have hsucc : (⟨n, by omega⟩ : Fin m).succ = ⟨n + 1, by omega⟩ := Fin.ext rfl
          simpa [hcast, hsucc, div_eq_mul_inv, add_comm] using h1
        have hord_n : Pinf.ord (y ⟨n, by omega⟩) = (Q : ℤ) ^ n := hy_ord ⟨n, by omega⟩
        have hord_s : Pinf.ord (y ⟨n + 1, by omega⟩) = (Q : ℤ) ^ (n + 1) := hy_ord ⟨n + 1, by omega⟩
        have hQn1_lt : ((Q ^ (n + 1) : ℕ) : ℤ) < Pinf.ord (y ⟨n + 1, by omega⟩ ^ Q) := by
          rw [Pinf.ord_pow, hord_s]
          push_cast
          have : (0 : ℤ) < (Q : ℤ) ^ (n + 1) := pow_pos (by omega) _
          nlinarith
        have hLHS := congrArg (Pinf.laurentCoeff hdeg ht ((Q ^ (n + 1) : ℕ) : ℤ)) heq_y
        rw [map_add, Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht hQn1_lt, zero_add] at hLHS
        rw [hLHS]
        have hy_n_int : y ⟨n, by omega⟩ ∈ Pinf.integers :=
          Pinf.mem_integers_iff_ord_nonneg.mpr (by rw [hord_n]; positivity)
        have hpow_pos : 0 < Pinf.ord (y ⟨n, by omega⟩ ^ (Q - 1)) := by
          rw [Pinf.ord_pow, hord_n]
          exact mul_pos (Int.natCast_pos.mpr (by omega)) (pow_pos (by omega) _)
        have h1y_ord : Pinf.ord (1 + y ⟨n, by omega⟩ ^ (Q - 1)) = 0 := by
          have hpow0 : y ⟨n, by omega⟩ ^ (Q - 1) ≠ 0 := fun h0 => by
            rw [h0, Pinf.ord_zero] at hpow_pos; omega
          rw [Pinf.ord_add_eq_min_of_ord_ne one_ne_zero hpow0 (by rw [Pinf.ord_one]; omega),
            Pinf.ord_one, min_eq_left hpow_pos.le]
        have hinv_int : (1 + y ⟨n, by omega⟩ ^ (Q - 1))⁻¹ ∈ Pinf.integers := by
          rw [Pinf.mem_integers_iff_ord_nonneg, Pinf.ord_inv, h1y_ord, neg_zero]
        rw [laurentCoeff_mul_of_mem_integers Pinf hdeg ht (pow_mem hy_n_int Q) hinv_int]
        rw [Finset.sum_eq_single (Q ^ (n + 1))]
        · rw [Nat.sub_self, laurentCoeff_pow_Q_of_mem_integers hQ hcard Pinf hdeg ht hy_n_int,
            ite_eq_left (by rw [pow_succ]; exact Nat.mul_mod_left _ _),
            show Q ^ (n + 1) / Q = Q ^ n by rw [pow_succ, Nat.mul_div_cancel _ (by omega)],
            ihn (by omega), one_pow, one_mul]
          -- Constant term of `(1 + y_n^(Q-1))⁻¹` is `1`!
          have h10 : Pinf.laurentCoeff hdeg ht 0 (1 + y ⟨n, by omega⟩ ^ (Q - 1)) = 1 := by
            rw [map_add, show (1 : K) = algebraMap E K 1 from (map_one _).symm,
              Pinf.laurentCoeff_algebraMap hdeg ht 0 1,
              Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht (by simpa using hpow_pos)]
            simp
          have hmul0 := laurentCoeff_mul_of_mem_integers Pinf hdeg ht
            (add_mem (one_mem _) (pow_mem hy_n_int (Q - 1))) hinv_int 0
          have h1ne : (1 : K) + y ⟨n, by omega⟩ ^ (Q - 1) ≠ 0 := fun h0 => by
            rw [add_comm] at h0; exact hy_rev.s_ne_zero hQ ⟨n, by omega⟩ h0
          rw [mul_inv_cancel₀ h1ne, Int.natCast_zero,
            show (1 : K) = algebraMap E K 1 from (map_one _).symm,
            Pinf.laurentCoeff_algebraMap hdeg ht 0 1, Nat.zero_add, Finset.sum_range_one] at hmul0
          simp only [Int.natCast_zero, Nat.sub_zero, ↓reduceIte, map_one, h10, one_mul] at hmul0
          exact hmul0.symm
        · intro r hr hne
          rw [Finset.mem_range] at hr
          have hr_lt : (r : ℤ) < Pinf.ord (y ⟨n, by omega⟩ ^ Q) := by
            rw [Pinf.ord_pow, hord_n, ← pow_succ']
            exact_mod_cast (by omega : r < Q ^ (n + 1))
          rw [Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht hr_lt, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
    exact hind j.val (by omega)
  -- Step 3: prove `gsShiftInvSeries` computes `t ^ (Q ^ (m - i)) * x_i`!
  intro i k hk
  have hget_sh : (gsShiftedCoordSeries (E := E) N M Q m).getD i.val [] =
      gsShiftInvSeries N (Q ^ (m - i.val)) ((gsInvSeriesList (E := E) M Q m).getD (m - i.val) []) :=
    by
    simp only [gsShiftedCoordSeries, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  rw [hget_sh]
  let j : Fin (m + 1) := ⟨m - i.val, by omega⟩
  let s : ℕ := Q ^ (m - i.val)
  have hs_le : s ≤ Q ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  let z : K := t ^ (-(s : ℤ)) * y j
  have hz_ord : Pinf.ord z = 0 := by
    rw [Pinf.ord_mul (zpow_ne_zero _ (inv_ne_zero (h.coord_ne_zero hQ (Fin.last m))))
        (inv_ne_zero (h.coord_ne_zero hQ ⟨m - j.val, by omega⟩)),
      Pinf.ord_zpow, ht, hy_ord j]
    simp [s, j]
  have hz_coeff : ∀ r : ℕ, Pinf.laurentCoeff hdeg ht (r : ℤ) z =
      Pinf.laurentCoeff hdeg ht ((r + s : ℕ) : ℤ) (y j) := by
    intro r
    rw [Place.laurentCoeff_apply, Place.laurentCoeff_apply, map_mul,
      Place.laurentSeriesExpansion_zpow_uniformizer, HahnSeries.coeff_single_mul, one_mul]
    congr 1; push_cast; ring
  have htarget : t ^ s * x i = (1 + (z - 1))⁻¹ := by
    have hxi : x i = (y j)⁻¹ := by
      simp only [y, j, inv_inv]; congr 1; exact Fin.ext (by dsimp; omega)
    rw [add_sub_cancel, show z = t ^ (-(s : ℤ)) * y j from rfl, mul_inv, zpow_neg, inv_inv,
      zpow_natCast, hxi]
  rw [htarget]
  let g := padTrunc N (((gsInvSeriesList (E := E) M Q m).getD (m - i.val) []).drop s)
  let g0 := (List.range N).map fun r => if r = 0 then (0 : E) else g.getD r 0
  have hg0_agree : ∀ r < N, g0.getD r 0 = Pinf.laurentCoeff hdeg ht (r : ℤ) (z - 1) := by
    intro r hr
    have hget_g0 : g0.getD r 0 = if r = 0 then (0 : E) else g.getD r 0 := by
      simp only [g0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
        Option.map_some, Option.getD_some]
    rw [hget_g0]
    by_cases hr0 : r = 0
    · subst hr0
      rw [ite_eq_left rfl, map_sub, hz_coeff 0, zero_add, hy_lead j,
        show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        Int.natCast_zero, Pinf.laurentCoeff_algebraMap hdeg ht 0 1]
      simp
    · rw [ite_eq_right hr0, map_sub, hz_coeff r,
        show (1 : K) = algebraMap E K 1 from (map_one _).symm,
        Pinf.laurentCoeff_algebraMap hdeg ht (r : ℤ) 1,
        ite_eq_right (by exact_mod_cast hr0), sub_zero]
      dsimp only [g]
      rw [getD_padTrunc, ite_eq_left hr]
      have hdrop : (((gsInvSeriesList (E := E) M Q m).getD (m - i.val) []).drop s).getD r 0 =
          ((gsInvSeriesList (E := E) M Q m).getD (m - i.val) []).getD (s + r) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [hdrop, add_comm s r]
      exact hys_agree (m - i.val) (by omega) (r + s) (by omega)
  by_cases hz1 : z - 1 = 0
  · have hg0_zero : ∀ r < N, g0.getD r 0 = 0 := fun r hr => by
      rw [hg0_agree r hr, hz1, map_zero]
    have hspec := psInvOnePlus_spec N (hg0_zero 0 (by omega))
    have hinv_eq : ∀ r < N, (psInvOnePlus N g0).getD r 0 = if r = 0 then 1 else 0 := by
      intro r hr
      have h1 := hspec r hr
      rw [getD_polyMulTrunc, ite_eq_left hr, Polynomial.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (listToPoly (polyAdd N (psOne N) g0)).coeff a *
            (listToPoly (psInvOnePlus N g0)).coeff b) r,
        Finset.sum_range_succ'] at h1
      have hrest : ∑ a ∈ Finset.range r,
          (listToPoly (polyAdd N (psOne N) g0)).coeff (a + 1) *
            (listToPoly (psInvOnePlus N g0)).coeff (r - (a + 1)) = 0 := by
        refine Finset.sum_eq_zero fun a ha => ?_
        rw [Finset.mem_range] at ha
        rw [coeff_listToPoly]
        have hpa : (polyAdd N (psOne N) g0).getD (a + 1) 0 = 0 := by
          rw [getD_polyAdd, ite_eq_left (by omega), getD_psOne, ite_eq_left (by omega),
            hg0_zero (a + 1) (by omega)]
          simp
        rw [hpa, zero_mul]
      have h0coeff : (listToPoly (polyAdd N (psOne N) g0)).coeff 0 = 1 := by
        rw [coeff_listToPoly, getD_polyAdd, ite_eq_left (by omega), getD_psOne,
          ite_eq_left (by omega), hg0_zero 0 (by omega)]
        simp
      rw [hrest, zero_add, h0coeff, one_mul, Nat.sub_zero, coeff_listToPoly] at h1
      exact h1
    change (psInvOnePlus N g0).getD k 0 = _
    rw [hinv_eq k hk, hz1, add_zero, inv_one,
      show (1 : K) = algebraMap E K 1 from (map_one _).symm,
      Pinf.laurentCoeff_algebraMap hdeg ht (k : ℤ) 1]
    simp
  · have hz_int : z ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr hz_ord.ge
    have hsub_int : z - 1 ∈ Pinf.integers := sub_mem hz_int (one_mem _)
    have hpos : 0 < Pinf.ord (z - 1) := by
      have h0 : Pinf.laurentCoeff hdeg ht 0 (z - 1) = 0 := by
        rw [map_sub, ← Int.natCast_zero, hz_coeff 0, zero_add, hy_lead j,
          show (1 : K) = algebraMap E K 1 from (map_one _).symm,
          Int.natCast_zero, Pinf.laurentCoeff_algebraMap hdeg ht 0 1]
        simp
      have hfilt : z - 1 ∈ Pinf.filtration 1 := by
        rw [Pinf.mem_filtration_iff_forall_laurentCoeff_eq_zero hdeg ht]
        intro n hn
        rcases lt_or_eq_of_le (Int.le_of_lt_add_one (show n < (0 : ℤ) + 1 by omega)) with
          hneg | rfl
        · exact Pinf.laurentCoeff_eq_zero_of_lt_ord hdeg ht
            (lt_of_lt_of_le hneg (Pinf.mem_integers_iff_ord_nonneg.mp hsub_int))
        · exact h0
      exact (Pinf.mem_filtration_iff_le_ord hz1).mp hfilt
    exact list_agree_invOnePlus Pinf hdeg ht hpos hg0_agree k hk

/-! ### 4. Polynomial-Time Computability of Constructive Laurent Expansions -/

namespace GarciaStichtenoth

section LaurentPolyTime

variable (E : Type) [Field E] [Fintype E] [DecidableEq E]

/-- Polynomial-time computability of one step `gsInvSeriesStep` of the GS inverse series
recurrence. -/
theorem computableInPolyTime_gsInvSeriesStep (Q : ℕ) :
    ComputableInPolyTime (fun (N, y) => gsInvSeriesStep N Q y)
      (encPair encUnary (encVec E)) (encVec E) := by
  let eIn := encPair encUnary (encVec E)
  have hN : ComputableInPolyTime (fun (N, _) => N) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hpowQm1 : ComputableInPolyTime (fun (N, y) => psPowTrunc N y (Q - 1))
      eIn (encVec E) :=
    computableInPolyTime_psPowTrunc E (Q - 1)
  have hinvDen : ComputableInPolyTime
      (fun (N, y) => psInvOnePlus N (psPowTrunc N y (Q - 1))) eIn (encVec E) :=
    (computableInPolyTime_psInvOnePlus E).comp (hN.prod hpowQm1)
  have hpowQ : ComputableInPolyTime (fun (N, y) => psPowQTrunc N Q y) eIn (encVec E) :=
    computableInPolyTime_psPowQTrunc E Q
  have hrhs : ComputableInPolyTime
      (fun (N, y) => polyMulTrunc N (psPowQTrunc N Q y)
        (psInvOnePlus N (psPowTrunc N y (Q - 1)))) eIn (encVec E) :=
    (computableInPolyTime_polyMulTrunc E).comp ((hN.prod hpowQ).prod hinvDen)
  exact (computableInPolyTime_psSolveAS E Q).comp (hN.prod hrhs)

/-- Polynomial-time computability of `gsInvSeriesList`. -/
theorem computableInPolyTime_gsInvSeriesList (Q : ℕ) :
    ComputableInPolyTime (fun (M, m) => gsInvSeriesList (E := E) M Q m)
      (encPair encUnary encUnary) (encMat E) := by
  let eIn := encPair encUnary encUnary
  have hM : ComputableInPolyTime (fun (M, _) => M) eIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hm : ComputableInPolyTime (fun (_, m) => m) eIn encUnary :=
    ComputableInPolyTime.snd _ _
  -- Iterate `(curY, accList)` for `m` steps!
  let eSt := encPair (encVec E) (encMat E)
  let stepFn (M : ℕ) (st : List E × List (List E)) : List E × List (List E) :=
    let (curY, accList) := st
    let yNext := gsInvSeriesStep M Q curY
    (yNext, accList ++ [yNext])
  have hinit : ComputableInPolyTime (fun (M, _) => (psVarT E M, [psVarT E M])) eIn eSt :=
    ((computableInPolyTime_psVarT E).comp' hM).prod
      ((ComputableInPolyTime.cons (encVec E)).comp'
        (((computableInPolyTime_psVarT E).comp' hM).prod (.const [])))
  have hstep : ComputableInPolyTime
      (fun ((M, _), st) => stepFn M st) (encPair eIn eSt) eSt := by
    have hqM : ComputableInPolyTime (fun ((M, _), _) => M) (encPair eIn eSt) encUnary :=
      hM.comp' (ComputableInPolyTime.fst _ _)
    have hqY : ComputableInPolyTime (fun (_, (curY, _)) => curY) (encPair eIn eSt) (encVec E) :=
      (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
    have hqAcc : ComputableInPolyTime
        (fun (_, (_, accList)) => accList) (encPair eIn eSt) (encMat E) :=
      (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
    have hyNext := (computableInPolyTime_gsInvSeriesStep E Q).comp' (hqM.prod hqY)
    exact hyNext.prod ((ComputableInPolyTime.listAppend (encVec E)).comp'
      (hqAcc.prod ((ComputableInPolyTime.cons (encVec E)).comp' (hyNext.prod (.const [])))))
  have hmat_len : ∀ (M : ℕ) (l : List (List E)), (∀ v ∈ l, v.length = M) →
      (encMat E l).length = l.length * (2 * (M * (2 * Fintype.card E + 1)) + 1) :=
    fun _ _ hl => length_encMat_of_all E hl
  have hit := (ComputableInPolyTime.iterateWith_spec
    (step := fun (M, _) (st : List E × List (List E)) => stepFn M st)
    .id' hm hinit hstep
    (fun (M, _) t (curY, accList) =>
      curY.length = M ∧ accList.length = t + 1 ∧ ∀ v ∈ accList, v.length = M)
    (fun (M, _) => ⟨length_psVarT E M, rfl, fun v hv => by
      simp only [List.mem_singleton] at hv; rw [hv]; exact length_psVarT E M⟩)
    (fun (M, _) t (curY, accList) _ ⟨_, hlen, hall⟩ =>
      ⟨length_gsInvSeriesStep M Q curY,
        by simp [hlen], fun v hv => by
          rcases List.mem_append.mp hv with h1 | h2
          · exact hall v h1
          · simp only [List.mem_singleton] at h2
            rw [h2]; exact length_gsInvSeriesStep M Q curY⟩)
    (size := fun (M, m) => 2 * (M * (2 * Fintype.card E + 1)) + 1 +
      (m + 1) * (2 * (M * (2 * Fintype.card E + 1)) + 1))
    ((((PolyBounded.const 2).mul (hM.polyBounded.mul (.const _))).add (.const 1)).add
      ((hm.polyBounded.add (.const 1)).mul
        (((PolyBounded.const 2).mul (hM.polyBounded.mul (.const _))).add (.const 1))))
    (fun (M, m) t (curY, accList) ht ⟨h1, h2, hall⟩ => by
      dsimp only at ht
      simp only [eSt, length_encPair, length_encVec, h1, hmat_len M accList hall, h2]
      have hle : (t + 1) * (2 * (M * (2 * Fintype.card E + 1)) + 1) ≤
          (m + 1) * (2 * (M * (2 * Fintype.card E + 1)) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)).left
  have hsnd := (ComputableInPolyTime.snd (encVec E) (encMat E)).comp' hit
  convert hsnd using 1
  refine funext ?_
  rintro ⟨M, m⟩
  have hrec : ∀ n : ℕ,
      ((stepFn M)^[n] (psVarT E M, [psVarT E M])).snd = gsInvSeriesList (E := E) M Q n ∧
      ((stepFn M)^[n] (psVarT E M, [psVarT E M])).fst =
        (gsInvSeriesList (E := E) M Q n).getD n (psVarT E M) := by
    intro n
    induction n with
    | zero => simp [gsInvSeriesList]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h2, h1⟩ := ih
      rcases hst : (stepFn M)^[n] (psVarT E M, [psVarT E M]) with ⟨curY, accList⟩
      simp only [hst] at h1 h2
      dsimp only [stepFn]
      simp only [h1, h2, gsInvSeriesList]
      refine ⟨trivial, ?_⟩
      have hlen := length_gsInvSeriesList (E := E) M Q n
      simp [List.getD_eq_getElem?_getD, hlen]
  exact (hrec m).left.symm

/-- Polynomial-time computability of `gsShiftInvSeries`. -/
theorem computableInPolyTime_gsShiftInvSeries :
    ComputableInPolyTime (fun ((N, s), y) => gsShiftInvSeries N s y)
      (encPair (encPair encUnary encUnary) (encVec E)) (encVec E) := by
  let eIn := encPair (encPair encUnary encUnary) (encVec E)
  have hN : ComputableInPolyTime (fun ((N, _), _) => N) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hs : ComputableInPolyTime (fun ((_, s), _) => s) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hy : ComputableInPolyTime (fun (_, y) => y) eIn (encVec E) :=
    ComputableInPolyTime.snd _ _
  have hg : ComputableInPolyTime (fun ((N, s), y) => padTrunc N (y.drop s)) eIn (encVec E) :=
    (computableInPolyTime_padTrunc E).comp'
      (hN.prod (ComputableInPolyTime.listDropWithInput hy hs))
  have hg0 : ComputableInPolyTime
      (fun ((N, s), y) => (List.range N).map fun k =>
        if k = 0 then (0 : E) else (padTrunc N (y.drop s)).getD k 0)
      eIn (encVec E) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp' hN)
      (ComputableInPolyTime.ite_decide
        (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (.const 0))
        (.const 0)
        (ComputableInPolyTime.listGetDWithInput (hg.comp' (ComputableInPolyTime.fst _ _))
          (ComputableInPolyTime.snd _ _) 0))
  exact (computableInPolyTime_psInvOnePlus E).comp' (hN.prod hg0)

/-- Polynomial-time computability of `gsShiftedCoordSeries N M Q m` when the shifts
`[Q ^ m, Q ^ (m - 1), ..., Q ^ 0]` (or equivalently a unary bound `D = Q ^ m`) are polynomial in
the input size, i.e., taking `((N, M), (m, shifts))` where `shifts` is the list of `Q ^ (m - i)`. -/
theorem computableInPolyTime_gsShiftedCoordSeries_of_shifts (Q : ℕ) :
    ComputableInPolyTime
      (fun ((N, M), (m, shifts)) =>
        let ys := gsInvSeriesList (E := E) M Q m
        (List.range (m + 1)).map fun i =>
          gsShiftInvSeries N (shifts.getD i 0) (ys.getD (m - i) []))
      (encPair (encPair encUnary encUnary) (encPair encUnary (encList encUnary))) (encMat E) := by
  let eIn := encPair (encPair encUnary encUnary) (encPair encUnary (encList encUnary))
  have hN : ComputableInPolyTime (fun ((N, _), _) => N) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun ((_, M), _) => M) eIn encUnary :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)
  have hm : ComputableInPolyTime (fun (_, (m, _)) => m) eIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp' (ComputableInPolyTime.snd _ _)
  have hsh : ComputableInPolyTime (fun (_, (_, shifts)) => shifts) eIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.snd _ _)
  have hys : ComputableInPolyTime
      (fun ((_, M), (m, _)) => gsInvSeriesList (E := E) M Q m) eIn (encMat E) :=
    (computableInPolyTime_gsInvSeriesList E Q).comp' (hM.prod hm)
  let eCtx := encPair eIn (encMat E)
  have hctx : ComputableInPolyTime
      (fun ((N, M), (m, shifts)) =>
        (((N, M), (m, shifts)), gsInvSeriesList (E := E) M Q m))
      eIn eCtx := ComputableInPolyTime.id'.prod hys
  let eBody := encPair eCtx encUnary
  have hrange : ComputableInPolyTime
      (fun ((_, (m, _)), _) => List.range (m + 1)) eCtx (encList encUnary) :=
    ComputableInPolyTime.range.comp'
      (ComputableInPolyTime.unary_add' (hm.comp' (ComputableInPolyTime.fst _ _)) (.const 1))
  have hbody : ComputableInPolyTime
      (fun ((((N, _), (m, shifts)), ys), i) =>
        gsShiftInvSeries N (shifts.getD i 0) (ys.getD (m - i) []))
      eBody (encVec E) := by
    have hqN : ComputableInPolyTime (fun ((((N, _), _), _), _) => N) eBody encUnary :=
      (hN.comp' (ComputableInPolyTime.fst _ _)).comp' (ComputableInPolyTime.fst _ _)
    have hqsh : ComputableInPolyTime
        (fun ((((_, _), (_, shifts)), _), i) => shifts.getD i 0) eBody encUnary :=
      ComputableInPolyTime.listGetDWithInput
        ((hsh.comp' (ComputableInPolyTime.fst _ _)).comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) 0
    have hqidx : ComputableInPolyTime
        (fun ((((_, _), (m, _)), _), i) => m - i) eBody encUnary :=
      ComputableInPolyTime.unary_sub'
        ((hm.comp' (ComputableInPolyTime.fst _ _)).comp' (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    have hqy : ComputableInPolyTime
        (fun ((((_, _), (m, _)), ys), i) => ys.getD (m - i) []) eBody (encVec E) :=
      ComputableInPolyTime.listGetDWithInput
        ((ComputableInPolyTime.snd _ _).comp' (ComputableInPolyTime.fst _ _)) hqidx []
    have harg : ComputableInPolyTime
        (fun ((((N, _), (m, shifts)), ys), i) =>
          ((N, shifts.getD i 0), ys.getD (m - i) []))
        eBody (encPair (encPair encUnary encUnary) (encVec E)) :=
      (hqN.prod hqsh).prod hqy
    convert (computableInPolyTime_gsShiftInvSeries E).comp' harg
  convert (ComputableInPolyTime.mapWithInput
    (f := fun ((((N, _), (m, shifts)), ys) : ((ℕ × ℕ) × (ℕ × List ℕ)) × List (List E))
        (i : ℕ) =>
      gsShiftInvSeries N (shifts.getD i 0) (ys.getD (m - i) []))
    hrange hbody).comp' hctx

end LaurentPolyTime

end GarciaStichtenoth

end PaperLib.FieldTheory

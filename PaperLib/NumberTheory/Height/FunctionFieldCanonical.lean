/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import PaperLib.NumberTheory.Height.FunctionField

import PaperLib.NumberTheory.Height.PolyEval
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre

/-!
# Dynamical Canonical Heights on Algebraic Function Fields

Call–Silverman dynamical canonical heights for polynomials of degree `d ≥ 2` over an algebraic
function field of one variable `F / k` (`TauCeti.IsFunctionField k F`), together with:

1. Exact degree scaling, uniform proximity to `Height.logHeight₁`, and (when `k` is finite)
   the Northcott characterization of preperiodicity via `Dynamics.singlePreperiodicSet`.
2. Rationality `ĥ_{F/k, f}(x) ∈ ℚ` over an arbitrary constant field `k` via the local
   ultrametric escape radius at each place `P : TauCeti.Place k F`.
3. A minimal-polynomial coefficient height bound across finite extensions `F / L` of algebraic
   function fields over `k`.
4. A concrete `[Nontrivial]` witness on `RatFunc (ZMod 2)` for `f = X ^ 2 + X` at `RatFunc.X`.

## Main declarations

* `TauCeti.IsFunctionField.canonicalHeight`, `TauCeti.IsFunctionField.canonicalHeight_def`,
  `TauCeti.IsFunctionField.isQuasiScalingHeight_logHeight₁`,
  `TauCeti.IsFunctionField.canonicalHeight_eval`,
  `TauCeti.IsFunctionField.canonicalHeight_iterate`,
  `TauCeti.IsFunctionField.exists_pos_abs_canonicalHeight_sub_logHeight₁_le`,
  `TauCeti.IsFunctionField.canonicalHeight_nonneg`,
  `TauCeti.IsFunctionField.tendsto_canonicalHeight`,
  `TauCeti.IsFunctionField.tendstoUniformly_canonicalHeight`,
  `TauCeti.IsFunctionField.eq_canonicalHeight_iff`,
  `TauCeti.IsFunctionField.northcott_canonicalHeight`,
  `TauCeti.IsFunctionField.canonicalHeight_eq_zero_of_mem_singlePreperiodicSet`,
  `TauCeti.IsFunctionField.canonicalHeight_eq_zero_iff_mem_singlePreperiodicSet`,
  `TauCeti.IsFunctionField.canonicalHeight_pos_of_notMem_singlePreperiodicSet`:
  Call–Silverman dynamical canonical height API on algebraic function fields.
* `TauCeti.IsFunctionField.exists_rat_canonicalHeight_eq`,
  `TauCeti.IsFunctionField.exists_nonneg_rat_canonicalHeight_eq`:
  rationality of `canonicalHeight` over any constant field `k`.
* `TauCeti.IsFunctionField.logHeight1_minpoly_coeff_le`:
  height bound for coefficients of `minpoly L x` in a finite extension `F / L` of function fields.
* `TauCeti.IsFunctionField.canonicalHeight_ratFunc_zmod_two_witness`:
  concrete witness `ĥ(RatFunc.X) = 1` for `f = X ^ 2 + X` over `RatFunc (ZMod 2)`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial Topology

namespace TauCeti.IsFunctionField

/-! ### Call–Silverman dynamical canonical height on `F / k` -/

section CanonicalHeight

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The Call–Silverman dynamical canonical height `ĥ_{F/k, f}(x)` of `x : F` for a polynomial
`f : F[X]` over an algebraic function field `F / k`. -/
def canonicalHeight (hF : IsFunctionField k F) (f : F[X]) (x : F) : ℝ :=
  let _ := hF.admissibleAbsValues
  Height.dynamicalHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ x

/-- Unfolding formula for `TauCeti.IsFunctionField.canonicalHeight`. -/
theorem canonicalHeight_def (hF : IsFunctionField k F) (f : F[X]) (x : F) :
    hF.canonicalHeight f x =
      let _ := hF.admissibleAbsValues
      Height.dynamicalHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ x := by
  rfl

/-- For any polynomial `f : F[X]` with `2 ≤ f.natDegree`, the logarithmic Weil height on `F / k`
is `(f.eval, f.natDegree)`-quasi-scaling. -/
theorem isQuasiScalingHeight_logHeight₁ (hF : IsFunctionField k F) {f : F[X]}
    (hf : 2 ≤ f.natDegree) :
    let _ := hF.admissibleAbsValues
    Height.IsQuasiScalingHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ := by
  intro _
  rw [Height.isQuasiScalingHeight_iff]
  obtain ⟨C, -, hC⟩ := Height.exists_pos_abs_logHeight₁_eval_sub_le f
  exact ⟨by exact_mod_cast (by omega : 1 < f.natDegree), C, hC⟩

/-- Exact degree scaling of `canonicalHeight` under one step `x ↦ f.eval x` when
`2 ≤ f.natDegree`. -/
theorem canonicalHeight_eval (hF : IsFunctionField k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    (x : F) :
    hF.canonicalHeight f (f.eval x) = f.natDegree * hF.canonicalHeight f x := by
  rw [canonicalHeight_def, canonicalHeight_def]
  exact Height.dynamicalHeight_apply_map (hF.isQuasiScalingHeight_logHeight₁ hf) x

/-- Exact iterate scaling `ĥ_{F/k, f}(f^[n](x)) = (f.natDegree : ℝ) ^ n * ĥ_{F/k, f}(x)` when
`2 ≤ f.natDegree`. -/
theorem canonicalHeight_iterate (hF : IsFunctionField k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    (n : ℕ) (x : F) :
    hF.canonicalHeight f ((f.eval)^[n] x) =
      (f.natDegree : ℝ) ^ n * hF.canonicalHeight f x := by
  rw [canonicalHeight_def, canonicalHeight_def]
  exact Height.dynamicalHeight_iterate (hF.isQuasiScalingHeight_logHeight₁ hf) n x

/-- For `2 ≤ f.natDegree`, `hF.canonicalHeight f` stays within a uniform positive distance of
`Height.logHeight₁` on `F`. -/
theorem exists_pos_abs_canonicalHeight_sub_logHeight₁_le (hF : IsFunctionField k F)
    {f : F[X]} (hf : 2 ≤ f.natDegree) :
    ∃ C > 0, ∀ x : F,
      |hF.canonicalHeight f x - (let _ := hF.admissibleAbsValues; Height.logHeight₁ x)| ≤ C := by
  obtain ⟨M, hM0, hM⟩ :=
    Height.exists_abs_dynamicalHeight_sub_le (hF.isQuasiScalingHeight_logHeight₁ hf)
  refine ⟨M + 1, by linarith, fun x ↦ ?_⟩
  rw [canonicalHeight_def]
  exact (hM x).trans (by linarith)

/-- `hF.canonicalHeight f x` is nonnegative whenever `2 ≤ f.natDegree`. -/
theorem canonicalHeight_nonneg (hF : IsFunctionField k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    (x : F) :
    0 ≤ hF.canonicalHeight f x := by
  let _ := hF.admissibleAbsValues
  rw [canonicalHeight_def]
  refine Height.dynamicalHeight_nonneg_of_bddBelow (hF.isQuasiScalingHeight_logHeight₁ hf)
    ⟨0, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact Height.zero_le_logHeight₁ y

/-- Uniform convergence of `x ↦ h_{F/k}(f^[n](x)) / deg(f)^n` to `hF.canonicalHeight f` when
`2 ≤ f.natDegree`. -/
theorem tendstoUniformly_canonicalHeight (hF : IsFunctionField k F) {f : F[X]}
    (hf : 2 ≤ f.natDegree) :
    let _ := hF.admissibleAbsValues
    TendstoUniformly (fun (n : ℕ) (x : F) ↦ Height.logHeight₁ ((f.eval)^[n] x) /
      (f.natDegree : ℝ) ^ n) (hF.canonicalHeight f) atTop := by
  intro _
  have hfun : hF.canonicalHeight f =
      Height.dynamicalHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ := by
    funext x
    exact hF.canonicalHeight_def f x
  rw [hfun]
  exact Height.tendstoUniformly_dynamicalHeight (hF.isQuasiScalingHeight_logHeight₁ hf)

/-- Pointwise Call–Silverman convergence `h_{F/k}(f^[n](x)) / deg(f)^n → ĥ_{F/k, f}(x)` as
`n → ∞`. -/
theorem tendsto_canonicalHeight (hF : IsFunctionField k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    (x : F) :
    let _ := hF.admissibleAbsValues
    Tendsto (fun n ↦ Height.logHeight₁ ((f.eval)^[n] x) / (f.natDegree : ℝ) ^ n) atTop
      (𝓝 (hF.canonicalHeight f x)) := by
  intro _
  rw [canonicalHeight_def]
  exact Height.tendsto_dynamicalHeight (hF.isQuasiScalingHeight_logHeight₁ hf) x

/-- Uniqueness characterization of `hF.canonicalHeight f` as the unique `f.natDegree`-scaling
real function on `F` within bounded distance of `Height.logHeight₁`. -/
theorem eq_canonicalHeight_iff (hF : IsFunctionField k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    {H : F → ℝ} :
    H = hF.canonicalHeight f ↔
      (∀ x : F, H (f.eval x) = f.natDegree * H x) ∧
        ∃ M : ℝ, ∀ x : F,
          |H x - (let _ := hF.admissibleAbsValues; Height.logHeight₁ x)| ≤ M := by
  let _ := hF.admissibleAbsValues
  have hfun : hF.canonicalHeight f =
      Height.dynamicalHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ := by
    funext x
    exact hF.canonicalHeight_def f x
  rw [hfun]
  exact Height.eq_dynamicalHeight_iff (hF.isQuasiScalingHeight_logHeight₁ hf)

/-- Every `f.eval`-preperiodic element `x : F` has canonical height zero when `2 ≤ f.natDegree`. -/
theorem canonicalHeight_eq_zero_of_mem_singlePreperiodicSet (hF : IsFunctionField k F)
    {f : F[X]} (hf : 2 ≤ f.natDegree) {x : F}
    (hx : x ∈ Dynamics.singlePreperiodicSet (fun y ↦ f.eval y)) :
    hF.canonicalHeight f x = 0 := by
  obtain ⟨m, n, hmn, heq⟩ := (Dynamics.mem_singlePreperiodicSet_iff _ x).mp hx
  rw [canonicalHeight_def]
  exact Height.dynamicalHeight_eq_zero_of_iterate_eq
    (hF.isQuasiScalingHeight_logHeight₁ hf) hmn heq

/-- Over a finite constant field `k`, `hF.canonicalHeight f` satisfies the Northcott finiteness
property when `2 ≤ f.natDegree`. -/
theorem northcott_canonicalHeight (hF : IsFunctionField k F) [Finite k]
    {f : F[X]} (hf : 2 ≤ f.natDegree) :
    Northcott (hF.canonicalHeight f) := by
  let _ := hF.admissibleAbsValues
  have _ : Northcott (Height.logHeight₁ (K := F)) :=
    hF.northcott_logHeight₁_iff_finite.mpr inferInstance
  have hfun : hF.canonicalHeight f =
      Height.dynamicalHeight (fun y ↦ f.eval y) (f.natDegree : ℝ) Height.logHeight₁ := by
    funext x
    exact hF.canonicalHeight_def f x
  rw [hfun]
  exact (Height.northcott_dynamicalHeight_iff (hF.isQuasiScalingHeight_logHeight₁ hf)).mpr
    inferInstance

/-- Over a finite constant field `k`, `hF.canonicalHeight f x = 0` holds if and only if `x` is
preperiodic under `f.eval` (for `2 ≤ f.natDegree`). -/
theorem canonicalHeight_eq_zero_iff_mem_singlePreperiodicSet (hF : IsFunctionField k F)
    [Finite k] {f : F[X]} (hf : 2 ≤ f.natDegree) (x : F) :
    hF.canonicalHeight f x = 0 ↔ x ∈ Dynamics.singlePreperiodicSet (fun y ↦ f.eval y) := by
  let _ := hF.admissibleAbsValues
  have _ : Northcott (Height.logHeight₁ (K := F)) :=
    hF.northcott_logHeight₁_iff_finite.mpr inferInstance
  rw [canonicalHeight_def, Height.dynamicalHeight_eq_zero_iff_exists_iterate_eq
    (hF.isQuasiScalingHeight_logHeight₁ hf) x, Dynamics.mem_singlePreperiodicSet_iff]

/-- Over a finite constant field `k`, every non-preperiodic point `x : F` has strictly positive
canonical height when `2 ≤ f.natDegree`. -/
theorem canonicalHeight_pos_of_notMem_singlePreperiodicSet (hF : IsFunctionField k F)
    [Finite k] {f : F[X]} (hf : 2 ≤ f.natDegree) {x : F}
    (hx : x ∉ Dynamics.singlePreperiodicSet (fun y ↦ f.eval y)) :
    0 < hF.canonicalHeight f x :=
  lt_of_le_of_ne (hF.canonicalHeight_nonneg hf x)
    (Ne.symm ((hF.canonicalHeight_eq_zero_iff_mem_singlePreperiodicSet hf x).not.mpr hx))

end CanonicalHeight

/-! ### Rationality of `canonicalHeight` over arbitrary constant fields -/

section Rationality

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private def localEscapeRadius (P : Place k F) (f : F[X]) : ℕ :=
  (P.ord f.leadingCoeff).toNat +
    (Finset.range f.natDegree).sup (fun i ↦ (P.ord f.leadingCoeff - P.ord (f.coeff i)).toNat) + 1

private lemma one_le_localEscapeRadius (P : Place k F) (f : F[X]) :
    1 ≤ localEscapeRadius P f := by
  rw [localEscapeRadius]
  omega

private lemma ord_leadingCoeff_lt_localEscapeRadius (P : Place k F) (f : F[X]) :
    P.ord f.leadingCoeff < (localEscapeRadius P f : ℤ) := by
  rw [localEscapeRadius]
  have hle : P.ord f.leadingCoeff ≤ ((P.ord f.leadingCoeff).toNat : ℤ) := Int.self_le_toNat _
  omega

private lemma ord_leadingCoeff_sub_ord_coeff_lt_localEscapeRadius (P : Place k F) (f : F[X])
    {i : ℕ} (hi : i < f.natDegree) :
    P.ord f.leadingCoeff - P.ord (f.coeff i) < (localEscapeRadius P f : ℤ) := by
  have hsup : (P.ord f.leadingCoeff - P.ord (f.coeff i)).toNat ≤
      (Finset.range f.natDegree).sup (fun j ↦
        (P.ord f.leadingCoeff - P.ord (f.coeff j)).toNat) :=
    Finset.le_sup (f := fun j ↦ (P.ord f.leadingCoeff - P.ord (f.coeff j)).toNat)
      (Finset.mem_range.mpr hi)
  have hle : P.ord f.leadingCoeff - P.ord (f.coeff i) ≤
      ((P.ord f.leadingCoeff - P.ord (f.coeff i)).toNat : ℤ) := Int.self_le_toNat _
  rw [localEscapeRadius]
  omega

private lemma ord_eval_eq_of_ord_le_neg_localEscapeRadius {P : Place k F} {f : F[X]}
    (hf : 2 ≤ f.natDegree) {y : F} (hy : P.ord y ≤ -(localEscapeRadius P f : ℤ)) :
    f.eval y ≠ 0 ∧
      P.ord (f.eval y) = P.ord f.leadingCoeff + (f.natDegree : ℤ) * P.ord y ∧
      P.ord (f.eval y) ≤ -(localEscapeRadius P f : ℤ) := by
  set B : ℕ := localEscapeRadius P f
  have hB : 1 ≤ B := one_le_localEscapeRadius P f
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [P.ord_zero] at hy
    omega
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hlc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hlead0 : f.leadingCoeff * y ^ f.natDegree ≠ 0 := mul_ne_zero hlc0 (pow_ne_zero _ hy0)
  have hord_lead :
      P.ord (f.leadingCoeff * y ^ f.natDegree) =
        P.ord f.leadingCoeff + (f.natDegree : ℤ) * P.ord y := by
    rw [P.ord_mul hlc0 (pow_ne_zero _ hy0), P.ord_pow]
  have hlc_lt : P.ord f.leadingCoeff < (B : ℤ) := ord_leadingCoeff_lt_localEscapeRadius P f
  have hord_le : P.ord (f.leadingCoeff * y ^ f.natDegree) ≤ -(B : ℤ) - 1 := by
    rw [hord_lead]
    have hd : (2 : ℤ) ≤ (f.natDegree : ℤ) := by exact_mod_cast hf
    nlinarith
  have hord_lt_zero : P.ord (f.leadingCoeff * y ^ f.natDegree) < 0 := by omega
  have hlt : ∀ i ∈ Finset.range (f.natDegree + 1), i ≠ f.natDegree →
      P.ord (f.coeff f.natDegree * y ^ f.natDegree) < P.ord (f.coeff i * y ^ i) := by
    intro i hi hne
    have hid : i < f.natDegree := by
      have hi' := Finset.mem_range.mp hi
      omega
    rw [← Polynomial.leadingCoeff]
    by_cases hci : f.coeff i = 0
    · rw [hci, zero_mul, P.ord_zero]
      exact hord_lt_zero
    · rw [hord_lead, P.ord_mul hci (pow_ne_zero _ hy0), P.ord_pow]
      have hdiff := ord_leadingCoeff_sub_ord_coeff_lt_localEscapeRadius P f hid
      have hd_sub : (1 : ℤ) ≤ (f.natDegree : ℤ) - (i : ℤ) := by
        have : (i : ℤ) < (f.natDegree : ℤ) := by exact_mod_cast hid
        omega
      have hmul : (B : ℤ) ≤ ((f.natDegree : ℤ) - (i : ℤ)) * (-P.ord y) := by nlinarith
      linarith
  have hj : f.natDegree ∈ Finset.range (f.natDegree + 1) := Finset.self_mem_range_succ _
  have hfj : f.coeff f.natDegree * y ^ f.natDegree ≠ 0 := by
    rw [← Polynomial.leadingCoeff]
    exact hlead0
  rw [Polynomial.eval_eq_sum_range]
  refine ⟨P.sum_ne_zero_of_forall_ord_lt hj hfj hlt, ?_, ?_⟩
  · rw [P.ord_sum_eq_of_forall_lt hj hfj hlt, ← Polynomial.leadingCoeff, hord_lead]
  · rw [P.ord_sum_eq_of_forall_lt hj hfj hlt, ← Polynomial.leadingCoeff]
    omega

private lemma ord_iterate_eq_of_ord_le_neg_localEscapeRadius {P : Place k F} {f : F[X]}
    (hf : 2 ≤ f.natDegree) {y : F} (hy : P.ord y ≤ -(localEscapeRadius P f : ℤ)) (m : ℕ) :
    P.ord ((f.eval)^[m] y) ≤ -(localEscapeRadius P f : ℤ) ∧
      ((f.natDegree : ℤ) - 1) * P.ord ((f.eval)^[m] y) =
        (f.natDegree : ℤ) ^ m *
          (((f.natDegree : ℤ) - 1) * P.ord y + P.ord f.leadingCoeff) - P.ord f.leadingCoeff := by
  induction m with
  | zero =>
    refine ⟨hy, ?_⟩
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    ring
  | succ m ih =>
    obtain ⟨_, hord_eq, hord_le⟩ := ord_eval_eq_of_ord_le_neg_localEscapeRadius hf ih.1
    rw [Function.iterate_succ_apply']
    refine ⟨hord_le, ?_⟩
    rw [hord_eq]
    calc
      ((f.natDegree : ℤ) - 1) * (P.ord f.leadingCoeff + (f.natDegree : ℤ) * P.ord ((f.eval)^[m] y))
          = (f.natDegree : ℤ) * (((f.natDegree : ℤ) - 1) * P.ord ((f.eval)^[m] y)) +
              ((f.natDegree : ℤ) - 1) * P.ord f.leadingCoeff := by ring
      _ = (f.natDegree : ℤ) * ((f.natDegree : ℤ) ^ m *
              (((f.natDegree : ℤ) - 1) * P.ord y + P.ord f.leadingCoeff) - P.ord f.leadingCoeff) +
              ((f.natDegree : ℤ) - 1) * P.ord f.leadingCoeff := by rw [ih.2]
      _ = (f.natDegree : ℤ) ^ (m + 1) *
              (((f.natDegree : ℤ) - 1) * P.ord y + P.ord f.leadingCoeff) -
              P.ord f.leadingCoeff := by
            rw [pow_succ']
            ring

private lemma exists_rat_tendsto_local_term (P : Place k F) {f : F[X]} (hf : 2 ≤ f.natDegree)
    (x : F) :
    ∃ q : ℚ, Tendsto
      (fun n ↦ (P.degree : ℝ) * ((max (-P.ord ((f.eval)^[n] x)) 0 : ℤ) : ℝ) /
        (f.natDegree : ℝ) ^ n) atTop (𝓝 (q : ℝ)) := by
  set B : ℕ := localEscapeRadius P f
  have hd_gt : (1 : ℝ) < (f.natDegree : ℝ) := by exact_mod_cast (by omega : 1 < f.natDegree)
  have hd_ne : (f.natDegree : ℝ) ≠ 0 := (zero_lt_one.trans hd_gt).ne'
  have hd_sub_ne : (f.natDegree : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hd_gt.ne'
  by_cases h : ∃ n₀ : ℕ, P.ord ((f.eval)^[n₀] x) ≤ -(B : ℤ)
  · obtain ⟨n₀, hn₀⟩ := h
    set y₀ : F := (f.eval)^[n₀] x
    let dQ : ℚ := (f.natDegree : ℚ)
    let q₀ : ℚ := (-(P.ord y₀ : ℚ) - (P.ord f.leadingCoeff : ℚ) / (dQ - 1)) / dQ ^ n₀
    refine ⟨(P.degree : ℚ) * q₀, (tendsto_add_atTop_iff_nat n₀).mp ?_⟩
    have hrew (m : ℕ) :
        (P.degree : ℝ) * ((max (-P.ord ((f.eval)^[m + n₀] x)) 0 : ℤ) : ℝ) /
            (f.natDegree : ℝ) ^ (m + n₀) =
          (((P.degree : ℚ) * q₀ : ℚ) : ℝ) +
            ((P.degree : ℝ) * (P.ord f.leadingCoeff : ℝ) / ((f.natDegree : ℝ) - 1)) /
              (f.natDegree : ℝ) ^ (m + n₀) := by
      rw [Function.iterate_add_apply]
      obtain ⟨hle, hid⟩ := ord_iterate_eq_of_ord_le_neg_localEscapeRadius hf hn₀ m
      have hB : 1 ≤ B := one_le_localEscapeRadius P f
      have hneg : P.ord ((f.eval)^[m] y₀) ≤ 0 := by omega
      rw [max_eq_left (neg_nonneg.mpr hneg), Int.cast_neg]
      have hidR : ((f.natDegree : ℝ) - 1) * (P.ord ((f.eval)^[m] y₀) : ℝ) =
          (f.natDegree : ℝ) ^ m *
            (((f.natDegree : ℝ) - 1) * (P.ord y₀ : ℝ) + (P.ord f.leadingCoeff : ℝ)) -
            (P.ord f.leadingCoeff : ℝ) := by
        exact_mod_cast hid
      have hqR : (((P.degree : ℚ) * q₀ : ℚ) : ℝ) =
          (P.degree : ℝ) *
            ((-(P.ord y₀ : ℝ) - (P.ord f.leadingCoeff : ℝ) / ((f.natDegree : ℝ) - 1)) /
              (f.natDegree : ℝ) ^ n₀) := by
        simp only [q₀, dQ]
        push_cast
        rfl
      rw [hqR, pow_add]
      have hdm : (f.natDegree : ℝ) ^ m ≠ 0 := pow_ne_zero m hd_ne
      have hdn₀ : (f.natDegree : ℝ) ^ n₀ ≠ 0 := pow_ne_zero n₀ hd_ne
      have hord_eq : (P.ord ((f.eval)^[m] y₀) : ℝ) =
          ((f.natDegree : ℝ) ^ m *
            (((f.natDegree : ℝ) - 1) * (P.ord y₀ : ℝ) + (P.ord f.leadingCoeff : ℝ)) -
            (P.ord f.leadingCoeff : ℝ)) / ((f.natDegree : ℝ) - 1) :=
        (eq_div_iff hd_sub_ne).mpr (by linarith)
      rw [hord_eq]
      field_simp
      ring
    simp_rw [hrew]
    have hlim :
        Tendsto (fun n : ℕ ↦ ((P.degree : ℝ) * (P.ord f.leadingCoeff : ℝ) /
          ((f.natDegree : ℝ) - 1)) / (f.natDegree : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hd_gt)
    simpa only [Function.comp_def, add_zero] using
      tendsto_const_nhds.add (hlim.comp (tendsto_add_atTop_nat n₀))
  · push Not at h
    refine ⟨0, ?_⟩
    rw [Rat.cast_zero]
    have hlim : Tendsto (fun n : ℕ ↦ ((P.degree : ℝ) * (B : ℝ)) / (f.natDegree : ℝ) ^ n)
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hd_gt)
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hlim
    have hmax : ((max (-P.ord ((f.eval)^[n] x)) 0 : ℤ) : ℝ) ≤ (B : ℝ) := by
      have hlt := h n
      have hle : max (-P.ord ((f.eval)^[n] x)) 0 ≤ (B : ℤ) := by omega
      exact_mod_cast hle
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)) (pow_nonneg (by positivity) n)

private lemma eval_mem_integers_of_forall_coeff {P : Place k F} {f : F[X]}
    (hc : ∀ i ∈ Finset.range (f.natDegree + 1), f.coeff i ∈ P.integers)
    {y : F} (hy : y ∈ P.integers) :
    f.eval y ∈ P.integers := by
  rw [Polynomial.eval_eq_sum_range]
  exact P.integers.toSubring.sum_mem fun i hi ↦
    P.integers.toSubring.mul_mem (hc i hi) (P.integers.toSubring.pow_mem hy i)

private lemma iterate_eval_mem_integers {P : Place k F} {f : F[X]}
    (hc : ∀ i ∈ Finset.range (f.natDegree + 1), f.coeff i ∈ P.integers)
    {x : F} (hx : x ∈ P.integers) (n : ℕ) :
    (f.eval)^[n] x ∈ P.integers := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact eval_mem_integers_of_forall_coeff hc ih

/-- **Rationality of the dynamical canonical height**: for any polynomial `f : F[X]` with
`2 ≤ f.natDegree` over an algebraic function field `F / k` (with arbitrary constant field `k`),
`hF.canonicalHeight f x` is a rational number for every `x : F`. -/
theorem exists_rat_canonicalHeight_eq (hF : IsFunctionField k F) {f : F[X]}
    (hf : 2 ≤ f.natDegree) (x : F) :
    ∃ q : ℚ, hF.canonicalHeight f x = (q : ℝ) := by
  classical
  let _ := hF.admissibleAbsValues
  let S : Finset (Place k F) :=
    (Place.finite_setOf_ord_ne_zero hF x).toFinset ∪
      (Finset.range (f.natDegree + 1)).biUnion fun i ↦
        (Place.finite_setOf_ord_ne_zero hF (f.coeff i)).toFinset
  have houtside : ∀ P : Place k F, P ∉ S → ∀ n : ℕ, max (-P.ord ((f.eval)^[n] x)) 0 = 0 := by
    intro P hPS n
    have hPx : x ∈ P.integers := by
      refine P.mem_integers_iff_ord_nonneg.mpr (le_of_eq ?_)
      by_contra hne
      exact hPS (Finset.mem_union_left _
        ((Place.finite_setOf_ord_ne_zero hF x).mem_toFinset.mpr (Ne.symm hne)))
    have hPc : ∀ i ∈ Finset.range (f.natDegree + 1), f.coeff i ∈ P.integers := by
      intro i hi
      refine P.mem_integers_iff_ord_nonneg.mpr (le_of_eq ?_)
      by_contra hne
      refine hPS (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩))
      exact (Place.finite_setOf_ord_ne_zero hF (f.coeff i)).mem_toFinset.mpr (Ne.symm hne)
    have hmem : (f.eval)^[n] x ∈ P.integers := iterate_eval_mem_integers hPc hPx n
    have hnn : 0 ≤ P.ord ((f.eval)^[n] x) := P.mem_integers_iff_ord_nonneg.mp hmem
    omega
  have hsum (n : ℕ) :
      Height.logHeight₁ ((f.eval)^[n] x) / (f.natDegree : ℝ) ^ n =
        ∑ P ∈ S, (P.degree : ℝ) * ((max (-P.ord ((f.eval)^[n] x)) 0 : ℤ) : ℝ) /
          (f.natDegree : ℝ) ^ n := by
    have hfin := hF.logHeight₁_eq_finsum ((f.eval)^[n] x)
    dsimp only at hfin
    rw [hfin, finsum_eq_sum_of_support_subset _ (s := S), Finset.sum_div]
    intro P hP
    rw [Function.mem_support] at hP
    by_contra hPS
    exact hP (by simp [houtside P hPS n])
  choose q hq using fun P : Place k F ↦ exists_rat_tendsto_local_term P hf x
  have hlim_sum :
      Tendsto (fun n ↦ Height.logHeight₁ ((f.eval)^[n] x) / (f.natDegree : ℝ) ^ n) atTop
        (𝓝 (((∑ P ∈ S, q P : ℚ) : ℝ))) := by
    simp_rw [hsum]
    rw [Rat.cast_sum]
    exact tendsto_finsetSum S fun P _ ↦ hq P
  exact ⟨∑ P ∈ S, q P, tendsto_nhds_unique (hF.tendsto_canonicalHeight hf x) hlim_sum⟩

/-- Nonnegative rational witness for `hF.canonicalHeight f x` when `2 ≤ f.natDegree`. -/
theorem exists_nonneg_rat_canonicalHeight_eq (hF : IsFunctionField k F) {f : F[X]}
    (hf : 2 ≤ f.natDegree) (x : F) :
    ∃ q : ℚ, 0 ≤ q ∧ hF.canonicalHeight f x = (q : ℝ) := by
  obtain ⟨q, hq⟩ := hF.exists_rat_canonicalHeight_eq hf x
  have hnn : (0 : ℝ) ≤ (q : ℝ) := hq ▸ hF.canonicalHeight_nonneg hf x
  exact ⟨q, by exact_mod_cast hnn, hq⟩

end Rationality

/-! ### Finite-extension minimal-polynomial height bound -/

section MinpolyHeight

variable {k L F : Type*} [Field k] [Field L] [Field F]
variable [Algebra k L] [Algebra k F] [Algebra L F] [IsScalarTower k L F] [FiniteDimensional L F]

/-- **Minimal-polynomial coefficient height bound in a finite extension of function fields**:
if `F / L` is a finite extension over an algebraic function field `L / k`, then every coefficient
of `minpoly L x` (`x : F`) has logarithmic height bounded by `deg(minpoly L x) · h_{F/k}(x)`. -/
theorem logHeight1_minpoly_coeff_le (hL : IsFunctionField k L) (x : F) (j : ℕ) :
    (let _ := hL.admissibleAbsValues; Height.logHeight₁ ((minpoly L x).coeff j)) ≤
      (minpoly L x).natDegree *
        (let _ := (hL.finite_extension (E := F)).admissibleAbsValues; Height.logHeight₁ x) := by
  classical
  let hF : IsFunctionField k F := hL.finite_extension
  let _ := hL.admissibleAbsValues
  let _ := hF.admissibleAbsValues
  let p : L[X] := minpoly L x
  let r : ℕ := p.natDegree
  have hx_int : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  let fL : Place k L → ℝ := fun P ↦ (P.degree : ℝ) * ((max (-P.ord (p.coeff j)) 0 : ℤ) : ℝ)
  let fF : Place k F → ℝ := fun Q ↦ (Q.degree : ℝ) * ((max (-Q.ord x) 0 : ℤ) : ℝ)
  have hlocal (P : Place k L) :
      fL P ≤ (r : ℝ) * ∑ Q ∈ (Place.finite_setOf_restrict_eq k L P).toFinset, fF Q := by
    let sP : Finset (Place k F) := (Place.finite_setOf_restrict_eq k L P).toFinset
    let MP : ℕ := ∑ Q ∈ sP, (-Q.ord x).toNat
    obtain ⟨π, hπ⟩ := P.exists_isUniformizer
    have hπ_ord : P.ord π = 1 := P.isUniformizer_iff_ord_eq_one.mp hπ
    have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ_ord
    have hπ_mem : π ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    let c : L := π ^ MP
    have hc0 : c ≠ 0 := pow_ne_zero MP hπ0
    let y : F := c • x
    have hy_mem : ∀ Q : Place k F, Q.restrict k L = P → y ∈ Q.integers := by
      intro Q hQP
      rcases eq_or_ne x 0 with rfl | hx0
      · simp [y]
      have hQs : Q ∈ sP := (Place.finite_setOf_restrict_eq k L P).mem_toFinset.mpr hQP
      have hQx_le : (-Q.ord x).toNat ≤ MP :=
        Finset.single_le_sum (f := fun Q' : Place k F ↦ (-Q'.ord x).toNat)
          (fun _ _ ↦ Nat.zero_le _) hQs
      have hQord_c : Q.ord (algebraMap L F c) = (Place.ramificationIdx L Q : ℤ) * (MP : ℤ) := by
        rw [Place.ord_algebraMap_restrict k L Q c, hQP]
        simp [c, P.ord_pow, hπ_ord]
      have hy_ord : Q.ord y = (Place.ramificationIdx L Q : ℤ) * (MP : ℤ) + Q.ord x := by
        rw [show y = algebraMap L F c * x from Algebra.smul_def c x,
          Q.ord_mul ((map_ne_zero (algebraMap L F)).mpr hc0) hx0, hQord_c]
      have he_pos : (1 : ℤ) ≤ (Place.ramificationIdx L Q : ℤ) := by
        exact_mod_cast Place.ramificationIdx_pos L Q
      have hMP_ge : -Q.ord x ≤ (MP : ℤ) := by
        have h1 : -Q.ord x ≤ ((-Q.ord x).toNat : ℤ) := Int.self_le_toNat _
        have h2 : ((-Q.ord x).toNat : ℤ) ≤ (MP : ℤ) := by exact_mod_cast hQx_le
        omega
      have hmul : (MP : ℤ) ≤ (Place.ramificationIdx L Q : ℤ) * (MP : ℤ) := by nlinarith
      exact Q.mem_integers_iff_ord_nonneg.mpr (by linarith)
    have instIntLF : Algebra.IsIntegral L F := Algebra.IsIntegral.of_finite L F
    have hy_int : IsIntegral P.integers y :=
      (Place.isIntegral_iff_forall_restrict_eq_mem_integers hF P).mpr hy_mem
    have hmin_eq : p.scaleRoots c = (minpoly P.integers y).map (algebraMap P.integers L) := by
      rw [← IsIntegrallyClosed.minpoly_smul hc0 hx_int,
        ← minpoly.isIntegrallyClosed_eq_field_fractions' L hy_int]
    have hcoeff_eq : p.coeff j * c ^ (r - j) =
        algebraMap P.integers L ((minpoly P.integers y).coeff j) := by
      have hcj := congrArg (fun q : L[X] ↦ q.coeff j) hmin_eq
      simpa [p, r, Polynomial.coeff_scaleRoots, Polynomial.coeff_map] using hcj
    have hcoeff_mem : p.coeff j * π ^ ((r - j) * MP) ∈ P.integers := by
      have hpow : π ^ ((r - j) * MP) = c ^ (r - j) := by
        dsimp only [c]
        rw [← pow_mul, mul_comm]
      rw [hpow, hcoeff_eq, ValuationSubring.algebraMap_apply]
      exact Subtype.prop _
    have hord_bound : max (-P.ord (p.coeff j)) 0 ≤ (r : ℤ) * (MP : ℤ) := by
      by_cases hcj : p.coeff j = 0
      · rw [hcj, P.ord_zero]
        positivity
      · have hnn : 0 ≤ P.ord (p.coeff j * π ^ ((r - j) * MP)) :=
          P.mem_integers_iff_ord_nonneg.mp hcoeff_mem
        rw [P.ord_mul hcj (pow_ne_zero _ hπ0), P.ord_pow, hπ_ord, mul_one] at hnn
        have hr_le : (((r - j) * MP : ℕ) : ℤ) ≤ (r : ℤ) * (MP : ℤ) := by
          rw [← Nat.cast_mul]
          exact Int.ofNat_le.mpr (Nat.mul_le_mul_right MP (Nat.sub_le r j))
        have hr_nn : (0 : ℤ) ≤ (r : ℤ) * (MP : ℤ) := by positivity
        omega
    have hMP_real : (MP : ℝ) = ∑ Q ∈ sP, ((max (-Q.ord x) 0 : ℤ) : ℝ) := by
      simp only [MP, Nat.cast_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      have htoNat : (((-Q.ord x).toNat : ℕ) : ℤ) = max (-Q.ord x) 0 := by omega
      exact_mod_cast htoNat
    calc
      fL P = (P.degree : ℝ) * ((max (-P.ord (p.coeff j)) 0 : ℤ) : ℝ) := rfl
      _ ≤ (P.degree : ℝ) * ((r : ℝ) * (MP : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact_mod_cast hord_bound
      _ = (r : ℝ) * ∑ Q ∈ sP, (P.degree : ℝ) * ((max (-Q.ord x) 0 : ℤ) : ℝ) := by
            rw [hMP_real, mul_left_comm, Finset.mul_sum]
      _ ≤ (r : ℝ) * ∑ Q ∈ sP, fF Q := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Q hQ ↦ ?_) (Nat.cast_nonneg _)
            have hQP : Q.restrict k L = P :=
              (Place.finite_setOf_restrict_eq k L P).mem_toFinset.mp hQ
            have hdeg : P.degree ≤ Q.degree := by
              rw [← hQP]
              exact Place.degree_restrict_le k L Q
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) (by positivity)
  let UL : Finset (Place k L) := (Place.finite_setOf_ord_ne_zero hL (p.coeff j)).toFinset
  let TF : Finset (Place k F) := (Place.finite_setOf_ord_ne_zero hF x).toFinset
  let W : Finset (Place k F) := UL.biUnion fun P ↦ (Place.finite_setOf_restrict_eq k L P).toFinset
  have hdisj : (UL : Set (Place k L)).PairwiseDisjoint
      fun P ↦ (Place.finite_setOf_restrict_eq (k' := k) (F' := F) k L P).toFinset := by
    intro P₁ _ P₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro Q hQ₁ hQ₂
    have h1 : Q.restrict k L = P₁ :=
      (Place.finite_setOf_restrict_eq k L P₁).mem_toFinset.mp hQ₁
    have h2 : Q.restrict k L = P₂ :=
      (Place.finite_setOf_restrict_eq k L P₂).mem_toFinset.mp hQ₂
    exact hne (h1.symm.trans h2)
  have hL_eq : (let _ := hL.admissibleAbsValues; Height.logHeight₁ (p.coeff j)) =
      ∑ P ∈ UL, fL P := by
    have h := hL.logHeight₁_eq_finsum (p.coeff j)
    dsimp only at h
    rw [h]
    refine finsum_eq_sum_of_support_subset _ fun P hP ↦ ?_
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, (Place.finite_setOf_ord_ne_zero hL (p.coeff j)).mem_toFinset]
    by_contra h0
    simp only [Set.mem_ofPred_eq, not_not] at h0
    exact hP (by simp [h0])
  have hF_eq : (let _ := (hL.finite_extension (E := F)).admissibleAbsValues; Height.logHeight₁ x) =
      ∑ Q ∈ W ∪ TF, fF Q := by
    have h := hF.logHeight₁_eq_finsum x
    dsimp only at h
    rw [h]
    refine finsum_eq_sum_of_support_subset _ fun Q hQ ↦ ?_
    rw [Function.mem_support] at hQ
    refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
    rw [(Place.finite_setOf_ord_ne_zero hF x).mem_toFinset]
    by_contra h0
    simp only [Set.mem_ofPred_eq, not_not] at h0
    exact hQ (by simp [h0])
  have hres :
      (let _ := hL.admissibleAbsValues; Height.logHeight₁ (p.coeff j)) ≤
        (r : ℝ) * (let _ := (hL.finite_extension (E := F)).admissibleAbsValues;
          Height.logHeight₁ x) := by
    calc
      (let _ := hL.admissibleAbsValues; Height.logHeight₁ (p.coeff j))
          = ∑ P ∈ UL, fL P := hL_eq
      _ ≤ ∑ P ∈ UL, (r : ℝ) * ∑ Q ∈ (Place.finite_setOf_restrict_eq k L P).toFinset, fF Q :=
            Finset.sum_le_sum fun P _ ↦ hlocal P
      _ = (r : ℝ) * ∑ Q ∈ W, fF Q := by
            rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
      _ ≤ (r : ℝ) * ∑ Q ∈ W ∪ TF, fF Q := by
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun Q _ _ ↦ by positivity
      _ = (r : ℝ) * (let _ := (hL.finite_extension (E := F)).admissibleAbsValues;
            Height.logHeight₁ x) := by rw [← hF_eq]
  exact hres

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `TauCeti.IsFunctionField.logHeight1_minpoly_coeff_le`. -/
theorem logHeight₁_minpoly_coeff_le (hL : IsFunctionField k L) (x : F) (j : ℕ) :
    (let _ := hL.admissibleAbsValues; Height.logHeight₁ ((minpoly L x).coeff j)) ≤
      (minpoly L x).natDegree *
        (let _ := (hL.finite_extension (E := F)).admissibleAbsValues; Height.logHeight₁ x) :=
  hL.logHeight1_minpoly_coeff_le x j

end MinpolyHeight

/-! ### Concrete `[Nontrivial]` witness over `RatFunc (ZMod 2)` -/

section Witnesses

private lemma iterate_add_sq_ratFunc {k : Type*} [Field k] (p : k[X]) (hp : 1 ≤ p.natDegree)
    (n : ℕ) :
    ∃ q : k[X], q.natDegree = 2 ^ n * p.natDegree ∧
      ((fun y : RatFunc k ↦ (Polynomial.X ^ 2 + Polynomial.X : (RatFunc k)[X]).eval y)^[n]
        (algebraMap k[X] (RatFunc k) p)) = algebraMap k[X] (RatFunc k) q := by
  induction n with
  | zero =>
    exact ⟨p, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨q, hdeg, heq⟩ := ih
    have hq0 : q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by
      rw [hdeg]
      exact Nat.mul_pos (pow_pos Nat.zero_lt_two n) hp)
    have hsq_deg : (q ^ 2).natDegree = 2 * q.natDegree := by
      rw [Polynomial.natDegree_pow' (by simp [hq0]), mul_comm]
    have hlt : q.natDegree < (q ^ 2).natDegree := by
      have hqpos : 0 < q.natDegree := by
        rw [hdeg]
        exact Nat.mul_pos (pow_pos Nat.zero_lt_two n) hp
      omega
    refine ⟨q ^ 2 + q, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hsq_deg, hdeg, pow_succ']
      ring
    · rw [Function.iterate_succ_apply', heq]
      simp [map_add, map_pow]

/-- Concrete `[Nontrivial]` witness over `RatFunc (ZMod 2)`: for `f = X ^ 2 + X` and
`x = RatFunc.X`, the dynamical canonical height equals `1` (both rational and strictly positive),
certifying that `RatFunc.X` is not preperiodic. -/
theorem canonicalHeight_ratFunc_zmod_two_witness :
    let hF := IsFunctionField.ratFunc (ZMod 2)
    let f : (RatFunc (ZMod 2))[X] := Polynomial.X ^ 2 + Polynomial.X
    hF.canonicalHeight f RatFunc.X = ((1 : ℚ) : ℝ) ∧
      0 < hF.canonicalHeight f RatFunc.X ∧
      RatFunc.X ∉ Dynamics.singlePreperiodicSet (fun y ↦ f.eval y) := by
  intro hF f
  have hdeg : f.natDegree = 2 := by
    dsimp [f]
    compute_degree!
  have hdeg2 : 2 ≤ f.natDegree := by omega
  have hterm (n : ℕ) :
      Height.logHeight₁ ((f.eval)^[n] (RatFunc.X : RatFunc (ZMod 2))) / (f.natDegree : ℝ) ^ n =
        1 := by
    obtain ⟨q, hqdeg, heq⟩ :=
      iterate_add_sq_ratFunc (k := ZMod 2) Polynomial.X (by simp) n
    have heq' : (f.eval)^[n] (RatFunc.X : RatFunc (ZMod 2)) =
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q := by
      simpa only [f, RatFunc.algebraMap_X] using heq
    rw [heq', RatFunc.logHeight₁_algebraMap_polynomial, hqdeg, Polynomial.natDegree_X, mul_one,
      hdeg]
    push_cast
    exact div_self (pow_ne_zero n (by norm_num))
  have hlim1 :
      Tendsto (fun n ↦ Height.logHeight₁ ((f.eval)^[n] (RatFunc.X : RatFunc (ZMod 2))) /
        (f.natDegree : ℝ) ^ n) atTop (𝓝 1) := by
    simp_rw [hterm]
    exact tendsto_const_nhds
  have hcan : hF.canonicalHeight f RatFunc.X = 1 :=
    tendsto_nhds_unique (hF.tendsto_canonicalHeight hdeg2 RatFunc.X) hlim1
  refine ⟨by simpa using hcan, by linarith, ?_⟩
  rw [← hF.canonicalHeight_eq_zero_iff_mem_singlePreperiodicSet hdeg2 RatFunc.X, hcan]
  exact one_ne_zero

end Witnesses

end TauCeti.IsFunctionField

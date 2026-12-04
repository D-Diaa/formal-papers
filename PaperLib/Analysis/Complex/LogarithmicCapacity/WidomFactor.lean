module

public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import PaperLib.Analysis.Approximation.WeightedChebyshev.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Topology.Algebra.Polynomial

/-!
# Widom Factors of Planar Sets

This module defines the `n`-th Widom factor `Complex.widomFactor n E` of a subset `E ⊆ ℂ` as the
ratio of the unweighted `n`-th complex Chebyshev constant to the `n`-th power of the logarithmic
capacity `Complex.logCapacity E`, and establishes its fundamental properties under standard Lean
axioms:

* Equivalence with `Complex.chebyshevNumber n E` on compact nonempty sets
  (`Complex.complexWeightedChebyshevNorm_one_eq_chebyshevNumber`,
  `Complex.widomFactor_eq_chebyshevNumber_div`).
* Szegő's universal lower bound `1 ≤ Complex.widomFactor n E` on compact sets of positive
  capacity (`Complex.widomFactor_zero`, `Complex.one_le_widomFactor`).
* Affine invariance `Complex.widomFactor_image_affine` under nondegenerate complex affine maps
  `z ↦ α * z + β` (`α ≠ 0`).
* Exact extremal polynomials (`Complex.complexWeightedChebyshev_lemniscate_mul`) and unit Widom
  factors (`Complex.widomFactor_lemniscate_mul`) at multiples of `P.natDegree` on polynomial
  lemniscates `{z : ℂ | ‖P.eval z‖ ≤ r}`.

## Main declarations

* `Complex.widomFactor`, `Complex.widomFactor_def`, `Complex.widomFactor_empty`,
  `Complex.widomFactor_nonneg`.
* `Complex.complexWeightedSupNorm_one_eq_sSup`,
  `Complex.complexWeightedChebyshevNorm_one_eq_chebyshevNumber`,
  `Complex.widomFactor_eq_chebyshevNumber_div`.
* `Complex.widomFactor_zero`, `Complex.one_le_widomFactor`.
* `Complex.complexWeightedChebyshevNorm_one_image_affine`, `Complex.widomFactor_image_affine`.
* `Complex.complexWeightedChebyshev_lemniscate_mul`, `Complex.widomFactor_lemniscate_mul`.
-/

public section

open Bornology Filter Metric Set Topology
open scoped Polynomial

namespace Complex

section Definition

/-- The `n`-th Widom factor of a planar set `E ⊆ ℂ`, defined as the ratio of the unweighted
`n`-th complex Chebyshev constant to `(logCapacity E) ^ n`. -/
@[expose]
noncomputable def widomFactor (n : ℕ) (E : Set ℂ) : ℝ :=
  Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n / (logCapacity E) ^ n

/-- Unfolding lemma for `Complex.widomFactor`. -/
theorem widomFactor_def (n : ℕ) (E : Set ℂ) :
    widomFactor n E =
      Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n / (logCapacity E) ^ n :=
  rfl

private lemma complexWeightedChebyshevNorm_empty (w : ℂ → ℝ) (n : ℕ) :
    Polynomial.complexWeightedChebyshevNorm w (∅ : Set ℂ) n = 0 := by
  refine le_antisymm ?_ (Polynomial.complexWeightedChebyshevNorm_nonneg w ∅ n)
  calc
    Polynomial.complexWeightedChebyshevNorm w (∅ : Set ℂ) n
      ≤ Polynomial.complexWeightedSupNorm w (∅ : Set ℂ) (Polynomial.X ^ n) :=
          Polynomial.complexWeightedChebyshevNorm_le
            (Polynomial.monic_X_pow n) (Polynomial.natDegree_X_pow n)
    _ = 0 := Polynomial.complexWeightedSupNorm_empty w (Polynomial.X ^ n)

/-- The Widom factor of the empty set is `0`. -/
@[simp]
theorem widomFactor_empty (n : ℕ) : widomFactor n (∅ : Set ℂ) = 0 := by
  rw [widomFactor_def, complexWeightedChebyshevNorm_empty, zero_div]

/-- Every Widom factor is nonnegative. -/
theorem widomFactor_nonneg (n : ℕ) (E : Set ℂ) : 0 ≤ widomFactor n E := by
  rw [widomFactor_def]
  exact div_nonneg (Polynomial.complexWeightedChebyshevNorm_nonneg _ _ _)
    (pow_nonneg (logCapacity_nonneg E) n)

end Definition

section ChebyshevBridge

/-- For the unit weight `fun _ ↦ 1`, `Polynomial.complexWeightedSupNorm` equals the supremum of
`‖P.eval z‖` over `z ∈ E`. -/
theorem complexWeightedSupNorm_one_eq_sSup (E : Set ℂ) (P : ℂ[X]) :
    Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E P = sSup ((fun z ↦ ‖P.eval z‖) '' E) := by
  rw [Polynomial.complexWeightedSupNorm_def]
  simp

private lemma bddAbove_norm_eval_image {E : Set ℂ} (hbdd : IsBounded E) (P : ℂ[X]) :
    BddAbove ((fun z ↦ ‖P.eval z‖) '' E) := by
  have hcomp : IsCompact (closure E) := hbdd.isCompact_closure
  have hcont : ContinuousOn (fun z ↦ ‖P.eval z‖) (closure E) :=
    P.continuous.norm.continuousOn
  exact (hcomp.bddAbove_image hcont).mono (image_mono subset_closure)

private lemma complexWeightedChebyshevNorm_one_eq_chebyshevNumber_of_isBounded
    {E : Set ℂ} (hne : E.Nonempty) (hbdd : IsBounded E) (n : ℕ) :
    Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n = chebyshevNumber n E := by
  classical
  refine le_antisymm ?_ ?_
  · rw [chebyshevNumber_def]
    split_ifs with hcond
    · refine le_csInf ?_ ?_
      · refine ⟨Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (Polynomial.X ^ n),
          Polynomial.complexWeightedSupNorm_nonneg _ _ _, Polynomial.X ^ n,
          Polynomial.monic_X_pow n, Polynomial.natDegree_X_pow n, fun z hz ↦ ?_⟩
        have hb : BddAbove ((fun w ↦ |(1 : ℝ)| * ‖(Polynomial.X ^ n : ℂ[X]).eval w‖) '' E) := by
          simpa using bddAbove_norm_eval_image hbdd (Polynomial.X ^ n)
        simpa using Polynomial.le_complexWeightedSupNorm hb hz
      · rintro r ⟨hr, P, hP, hdeg, hbound⟩
        exact (Polynomial.complexWeightedChebyshevNorm_le hP hdeg).trans
          (Polynomial.complexWeightedSupNorm_le hr fun z hz ↦ by simpa using hbound z hz)
    · exact (hcond ⟨hne, hbdd⟩).elim
  · refine Polynomial.le_complexWeightedChebyshevNorm fun P hP hdeg ↦ ?_
    have hb : BddAbove ((fun z ↦ |(1 : ℝ)| * ‖P.eval z‖) '' E) := by
      simpa using bddAbove_norm_eval_image hbdd P
    refine chebyshevNumber_le_of_monic hbdd hP hdeg
      (Polynomial.complexWeightedSupNorm_nonneg _ _ _) fun z hz ↦ ?_
    simpa using Polynomial.le_complexWeightedSupNorm hb hz

/-- On any nonempty compact set `E ⊆ ℂ`, the unweighted complex weighted Chebyshev constant
coincides with `Complex.chebyshevNumber n E`. -/
theorem complexWeightedChebyshevNorm_one_eq_chebyshevNumber
    {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n = chebyshevNumber n E :=
  complexWeightedChebyshevNorm_one_eq_chebyshevNumber_of_isBounded hne hE.isBounded n

/-- On any nonempty compact set `E ⊆ ℂ`, `widomFactor n E` equals
`chebyshevNumber n E / (logCapacity E) ^ n`. -/
theorem widomFactor_eq_chebyshevNumber_div
    {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    widomFactor n E = chebyshevNumber n E / (logCapacity E) ^ n := by
  rw [widomFactor_def, complexWeightedChebyshevNorm_one_eq_chebyshevNumber hE hne n]

end ChebyshevBridge

section SzegoBound

/-- The `0`-th Widom factor of a nonempty bounded set of positive capacity equals `1`. -/
theorem widomFactor_zero {E : Set ℂ} (hne : E.Nonempty) (hbdd : IsBounded E)
    (hcap : 0 < logCapacity E) : widomFactor 0 E = 1 := by
  rw [widomFactor_def, complexWeightedChebyshevNorm_one_eq_chebyshevNumber_of_isBounded hne hbdd 0,
    chebyshevNumber_zero hne hbdd]
  exact div_self (pow_ne_zero 0 hcap.ne')

/-- Szegő's lower bound: for any nonempty compact set `E ⊆ ℂ` of positive logarithmic capacity and
any degree `n : ℕ`, `1 ≤ widomFactor n E`. -/
theorem one_le_widomFactor {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty)
    (hcap : 0 < logCapacity E) (n : ℕ) : 1 ≤ widomFactor n E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (widomFactor_zero hne hE.isBounded hcap).ge
  · set P := Polynomial.complexWeightedChebyshev (fun _ ↦ 1) E n
    set r := Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n
    have hP : P.Monic := Polynomial.complexWeightedChebyshev_monic (fun _ ↦ 1) E n
    have hdeg : P.natDegree = n := Polynomial.complexWeightedChebyshev_natDegree (fun _ ↦ 1) E n
    have hr : 0 ≤ r := Polynomial.complexWeightedChebyshevNorm_nonneg (fun _ ↦ 1) E n
    have hsup : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E P = r :=
      Polynomial.complexWeightedSupNorm_complexWeightedChebyshev hE continuousOn_const n
    have hbound : ∀ z ∈ E, ‖P.eval z‖ ≤ r := by
      intro z hz
      have h1 := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
        (fun _ ↦ (1 : ℝ)) E hE continuousOn_const P z hz
      simpa [hsup] using h1
    have hcap_le : logCapacity E ≤ r ^ ((P.natDegree : ℝ)⁻¹) :=
      logCapacity_le_of_monic hE.isBounded hP (by omega) hr hbound
    rw [hdeg] at hcap_le
    have hpow_le : (logCapacity E) ^ n ≤ (r ^ ((n : ℝ)⁻¹)) ^ n :=
      pow_le_pow_left₀ hcap.le hcap_le n
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrpow : (r ^ ((n : ℝ)⁻¹)) ^ n = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr, inv_mul_cancel₀ hn_ne, Real.rpow_one]
    rw [hrpow] at hpow_le
    rw [widomFactor_def]
    exact (one_le_div (pow_pos hcap n)).mpr hpow_le

end SzegoBound

section AffineInvariance

private noncomputable def affineRescalePoly (c a b : ℂ) (P : ℂ[X]) : ℂ[X] :=
  Polynomial.C c * P.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)

private lemma natDegree_linear_poly {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  rw [Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X a ha]

private lemma leadingCoeff_linear_poly {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).leadingCoeff = a := by
  have hdeg : (Polynomial.C a * Polynomial.X).degree = 1 := by
    have hne : Polynomial.C a * Polynomial.X ≠ 0 := by simp [ha]
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_C_mul_X a ha]
    rfl
  have hlt : (Polynomial.C b).degree < (Polynomial.C a * Polynomial.X).degree := by
    rw [hdeg]
    exact Polynomial.degree_C_le.trans_lt (by decide)
  rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt, Polynomial.leadingCoeff_C_mul_X]

private lemma monic_affineRescalePoly {α β : ℂ} (hα : α ≠ 0) {n : ℕ} {P : ℂ[X]}
    (hP : P.Monic) (hdeg : P.natDegree = n) :
    (affineRescalePoly (α ^ n) (α⁻¹) (- α⁻¹ * β) P).Monic := by
  let L : ℂ[X] := Polynomial.C (α⁻¹) * Polynomial.X + Polynomial.C (- α⁻¹ * β)
  have hα_inv : α⁻¹ ≠ 0 := inv_ne_zero hα
  have hL_deg : L.natDegree = 1 := natDegree_linear_poly hα_inv (- α⁻¹ * β)
  have hL_lc : L.leadingCoeff = α⁻¹ := leadingCoeff_linear_poly hα_inv (- α⁻¹ * β)
  have hcomp_lc : (P.comp L).leadingCoeff = (α⁻¹) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by omega), hP.leadingCoeff, hL_lc, hdeg, one_mul]
  rw [Polynomial.Monic.def, affineRescalePoly, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, hcomp_lc, ← mul_pow, mul_inv_cancel₀ hα, one_pow]

private lemma natDegree_affineRescalePoly {α β : ℂ} (hα : α ≠ 0) {n : ℕ} {P : ℂ[X]}
    (hdeg : P.natDegree = n) :
    (affineRescalePoly (α ^ n) (α⁻¹) (- α⁻¹ * β) P).natDegree = n := by
  let L : ℂ[X] := Polynomial.C (α⁻¹) * Polynomial.X + Polynomial.C (- α⁻¹ * β)
  have hα_inv : α⁻¹ ≠ 0 := inv_ne_zero hα
  have hL_deg : L.natDegree = 1 := natDegree_linear_poly hα_inv (- α⁻¹ * β)
  rw [affineRescalePoly, Polynomial.natDegree_C_mul (pow_ne_zero n hα),
    Polynomial.natDegree_comp, hdeg, hL_deg, mul_one]

private lemma eval_affineRescalePoly {α β : ℂ} (hα : α ≠ 0) (n : ℕ) (P : ℂ[X]) (z : ℂ) :
    (affineRescalePoly (α ^ n) (α⁻¹) (- α⁻¹ * β) P).eval (α * z + β) = α ^ n * P.eval z := by
  simp only [affineRescalePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X]
  congr 2
  calc
    α⁻¹ * (α * z + β) + -α⁻¹ * β = (α⁻¹ * α) * z + (α⁻¹ * β + -(α⁻¹ * β)) := by ring
    _ = z := by rw [inv_mul_cancel₀ hα, one_mul, add_neg_cancel, add_zero]

private lemma complexWeightedSupNorm_affineRescalePoly {α β : ℂ} (hα : α ≠ 0)
    {E : Set ℂ} (hbdd : IsBounded E) {n : ℕ} (P : ℂ[X]) :
    Polynomial.complexWeightedSupNorm (fun _ ↦ 1) ((fun z ↦ α * z + β) '' E)
      (affineRescalePoly (α ^ n) (α⁻¹) (- α⁻¹ * β) P) =
      ‖α‖ ^ n * Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E P := by
  rw [complexWeightedSupNorm_one_eq_sSup, complexWeightedSupNorm_one_eq_sSup, Set.image_image]
  have himg : ((fun z ↦ ‖(affineRescalePoly (α ^ n) (α⁻¹) (- α⁻¹ * β) P).eval (α * z + β)‖) '' E) =
      (fun x ↦ ‖α‖ ^ n * x) '' ((fun z ↦ ‖P.eval z‖) '' E) := by
    ext x
    simp only [mem_image, eval_affineRescalePoly hα n P, norm_mul, norm_pow]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨‖P.eval z‖, ⟨z, hz, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [himg]
  rcases E.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hb : BddAbove ((fun z ↦ ‖P.eval z‖) '' E) := bddAbove_norm_eval_image hbdd P
    have hne' : ((fun z ↦ ‖P.eval z‖) '' E).Nonempty := hne.image _
    have hc : 0 ≤ ‖α‖ ^ n := pow_nonneg (norm_nonneg α) n
    have hb' : BddAbove ((fun x ↦ ‖α‖ ^ n * x) '' ((fun z ↦ ‖P.eval z‖) '' E)) :=
      ⟨‖α‖ ^ n * sSup ((fun z ↦ ‖P.eval z‖) '' E), by
        rintro _ ⟨y, hy, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hb hy) hc⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne'.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hb hy) hc
    · have hpos : 0 < ‖α‖ ^ n := pow_pos (norm_pos_iff.mpr hα) n
      rw [← le_div_iff₀' hpos]
      refine csSup_le hne' fun y hy ↦ (le_div_iff₀' hpos).mpr ?_
      exact le_csSup hb' ⟨y, hy, rfl⟩

/-- Under a nondegenerate complex affine map `z ↦ α * z + β` (`α ≠ 0`), the unweighted `n`-th
complex Chebyshev constant scales by `‖α‖ ^ n`. -/
theorem complexWeightedChebyshevNorm_one_image_affine {α β : ℂ} (hα : α ≠ 0)
    {E : Set ℂ} (hbdd : IsBounded E) (n : ℕ) :
    Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) ((fun z ↦ α * z + β) '' E) n =
      ‖α‖ ^ n * Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n := by
  have hα_pos : 0 < ‖α‖ ^ n := pow_pos (norm_pos_iff.mpr hα) n
  have h_le : ∀ {a b : ℂ} (ha : a ≠ 0) {S : Set ℂ} (hS : IsBounded S),
      Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) ((fun z ↦ a * z + b) '' S) n ≤
        ‖a‖ ^ n * Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) S n := by
    intro a b ha S hS
    have ha_pos : 0 < ‖a‖ ^ n := pow_pos (norm_pos_iff.mpr ha) n
    rw [← div_le_iff₀' ha_pos]
    refine Polynomial.le_complexWeightedChebyshevNorm fun P hP hdeg ↦ ?_
    rw [div_le_iff₀' ha_pos]
    let Q := affineRescalePoly (a ^ n) (a⁻¹) (- a⁻¹ * b) P
    calc
      Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) ((fun z ↦ a * z + b) '' S) n
        ≤ Polynomial.complexWeightedSupNorm (fun _ ↦ 1) ((fun z ↦ a * z + b) '' S) Q :=
            Polynomial.complexWeightedChebyshevNorm_le
              (monic_affineRescalePoly ha hP hdeg) (natDegree_affineRescalePoly ha hdeg)
      _ = ‖a‖ ^ n * Polynomial.complexWeightedSupNorm (fun _ ↦ 1) S P :=
            complexWeightedSupNorm_affineRescalePoly ha hS P
  refine le_antisymm (h_le hα hbdd) ?_
  have hE_inv : (fun w ↦ α⁻¹ * w + (- α⁻¹ * β)) '' ((fun z ↦ α * z + β) '' E) = E := by
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      convert hw using 1
      calc
        α⁻¹ * (α * w + β) + -α⁻¹ * β = (α⁻¹ * α) * w + (α⁻¹ * β + -(α⁻¹ * β)) := by ring
        _ = w := by rw [inv_mul_cancel₀ hα, one_mul, add_neg_cancel, add_zero]
    · intro hz
      refine ⟨α * z + β, ⟨z, hz, rfl⟩, ?_⟩
      calc
        α⁻¹ * (α * z + β) + -α⁻¹ * β = (α⁻¹ * α) * z + (α⁻¹ * β + -(α⁻¹ * β)) := by ring
        _ = z := by rw [inv_mul_cancel₀ hα, one_mul, add_neg_cancel, add_zero]
  have hbdd_img : IsBounded ((fun z ↦ α * z + β) '' E) := by
    have hlip : LipschitzWith ‖α‖₊ (fun z ↦ α * z + β) := by
      refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, coe_nnNorm]
      have heq : α * z + β - (α * w + β) = α * (z - w) := by ring
      rw [heq, norm_mul]
    exact hlip.isBounded_image hbdd
  have h_back := @h_le α⁻¹ (- α⁻¹ * β) (inv_ne_zero hα) _ hbdd_img
  rw [hE_inv, norm_inv, inv_pow] at h_back
  calc
    ‖α‖ ^ n * Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E n
      ≤ ‖α‖ ^ n * ((‖α‖ ^ n)⁻¹ *
          Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) ((fun z ↦ α * z + β) '' E) n) :=
          mul_le_mul_of_nonneg_left h_back hα_pos.le
    _ = Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) ((fun z ↦ α * z + β) '' E) n := by
          rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul]

/-- Affine invariance of Widom factors: for any `α ≠ 0` and `β : ℂ`,
`widomFactor n ((fun z ↦ α * z + β) '' E) = widomFactor n E`. -/
theorem widomFactor_image_affine {α β : ℂ} (hα : α ≠ 0) {E : Set ℂ} (hbdd : IsBounded E)
    (hcap : 0 < logCapacity E) (n : ℕ) :
    widomFactor n ((fun z ↦ α * z + β) '' E) = widomFactor n E := by
  have hcap_pow : (logCapacity E) ^ n ≠ 0 := pow_ne_zero n hcap.ne'
  have hα_pow : ‖α‖ ^ n ≠ 0 := pow_ne_zero n (norm_ne_zero_iff.mpr hα)
  rw [widomFactor_def, widomFactor_def,
    complexWeightedChebyshevNorm_one_image_affine hα hbdd n,
    logCapacity_image_affine α β hbdd, mul_pow]
  exact mul_div_mul_left _ _ hα_pow

end AffineInvariance

section Lemniscate

private lemma complexWeightedChebyshevNorm_lemniscate_mul {P : ℂ[X]} (hP : P.Monic)
    (hm : 1 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) {z : ℂ | ‖P.eval z‖ ≤ r}
      (n * P.natDegree) = r ^ n := by
  let m := P.natDegree
  let E : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ r}
  let δ : ℝ := r ^ ((m : ℝ)⁻¹)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hr _
  have hδ_pow : δ ^ m = r := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  have hE_eq : E = {z : ℂ | ‖P.eval z‖ ≤ δ ^ m} := by
    ext z
    simp [E, hδ_pow]
  have hE_compact : IsCompact E := hE_eq ▸ isCompact_lemniscate hP hm δ
  have hE_ne : E.Nonempty := hE_eq ▸ nonempty_lemniscate hP hm hδ_pos.le
  have hcap_E : logCapacity E = δ := hE_eq ▸ logCapacity_lemniscate hP hm hδ_pos.le
  refine le_antisymm ?_ ?_
  · refine (Polynomial.complexWeightedChebyshevNorm_le (hP.pow n) (hP.natDegree_pow n)).trans ?_
    refine Polynomial.complexWeightedSupNorm_le (pow_nonneg hr.le n) fun z hz ↦ ?_
    rw [abs_one, one_mul, Polynomial.eval_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz n
  · refine Polynomial.le_complexWeightedChebyshevNorm fun Q hQ hQdeg ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨z₀, hz₀⟩ := hE_ne
      have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ (by simpa using hQdeg)
      have h1 := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
        (fun _ ↦ (1 : ℝ)) E hE_compact continuousOn_const Q z₀ hz₀
      simpa [hQ1] using h1
    · have hQ_pos : 1 ≤ Q.natDegree := by
        rw [hQdeg]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      set M := Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Q
      have hM_nonneg : 0 ≤ M := Polynomial.complexWeightedSupNorm_nonneg (fun _ ↦ 1) E Q
      have hbound : ∀ z ∈ E, ‖Q.eval z‖ ≤ M := by
        intro z hz
        have h1 := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
          (fun _ ↦ (1 : ℝ)) E hE_compact continuousOn_const Q z hz
        simpa [M] using h1
      have hle := logCapacity_le_of_monic hE_compact.isBounded hQ hQ_pos hM_nonneg hbound
      rw [hcap_E, hQdeg] at hle
      have hpow := pow_le_pow_left₀ hδ_pos.le hle (n * m)
      have hnm_ne : ((n * m : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hMrpow : (M ^ (((n * m : ℕ) : ℝ)⁻¹)) ^ (n * m) = M := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nonneg, inv_mul_cancel₀ hnm_ne, Real.rpow_one]
      rw [hMrpow, pow_mul', hδ_pow] at hpow
      exact hpow

/-- On an infinite polynomial lemniscate `{z : ℂ | ‖P.eval z‖ ≤ r}` for a monic polynomial `P` of
degree `≥ 1` and `r > 0`, the unique unweighted complex Chebyshev polynomial of degree
`n * P.natDegree` is `P ^ n`. -/
theorem complexWeightedChebyshev_lemniscate_mul {P : ℂ[X]} (hP : P.Monic)
    (hm : 1 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hinf : {z : ℂ | ‖P.eval z‖ ≤ r}.Infinite) :
    Polynomial.complexWeightedChebyshev (fun _ ↦ 1) {z : ℂ | ‖P.eval z‖ ≤ r}
      (n * P.natDegree) = P ^ n := by
  let m := P.natDegree
  let E : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ r}
  let δ : ℝ := r ^ ((m : ℝ)⁻¹)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_pow : δ ^ m = r := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  have hE_eq : E = {z : ℂ | ‖P.eval z‖ ≤ δ ^ m} := by
    ext z
    simp [E, hδ_pow]
  have hE_compact : IsCompact E := hE_eq ▸ isCompact_lemniscate hP hm δ
  have h1 : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) E (n * m)
      (Polynomial.complexWeightedChebyshev (fun _ ↦ 1) E (n * m)) :=
    Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev
      hE_compact continuousOn_const (n * m)
  have hsup_Pn : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E (P ^ n) =
      Polynomial.complexWeightedChebyshevNorm (fun _ ↦ 1) E (n * m) := by
    rw [complexWeightedChebyshevNorm_lemniscate_mul hP hm hr n]
    refine le_antisymm ?_ ?_
    · refine Polynomial.complexWeightedSupNorm_le (pow_nonneg hr.le n) fun z hz ↦ ?_
      rw [abs_one, one_mul, Polynomial.eval_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hz n
    · rw [← complexWeightedChebyshevNorm_lemniscate_mul hP hm hr n]
      exact Polynomial.complexWeightedChebyshevNorm_le (hP.pow n) (hP.natDegree_pow n)
  have h2 : Polynomial.IsComplexWeightedChebyshev (fun _ ↦ 1) E (n * m) (P ^ n) :=
    Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hP.pow n, hP.natDegree_pow n, hsup_Pn⟩
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq (n * m)
  let e : Fin (n * m) ↪ ℂ :=
    (s.equivFinOfCardEq hs_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsupp : ∃ z : Fin (n * m) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E ∧ (1 : ℝ) ≠ 0 :=
    ⟨e, e.injective, fun j ↦ ⟨hs_sub ((s.equivFinOfCardEq hs_card).symm j).2, one_ne_zero⟩⟩
  exact Polynomial.eq_of_isComplexWeightedChebyshev hE_compact continuousOn_const hsupp h1 h2

/-- At every multiple `n * P.natDegree` of the degree of a monic polynomial `P` (`1 ≤ P.natDegree`),
the Widom factor of the lemniscate `{z : ℂ | ‖P.eval z‖ ≤ r}` (`0 < r`) equals `1`. -/
theorem widomFactor_lemniscate_mul {P : ℂ[X]} (hP : P.Monic) (hm : 1 ≤ P.natDegree)
    {r : ℝ} (hr : 0 < r) (n : ℕ) :
    widomFactor (n * P.natDegree) {z : ℂ | ‖P.eval z‖ ≤ r} = 1 := by
  let m := P.natDegree
  let E : Set ℂ := {z : ℂ | ‖P.eval z‖ ≤ r}
  let δ : ℝ := r ^ ((m : ℝ)⁻¹)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hr _
  have hδ_pow : δ ^ m = r := by
    dsimp [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, inv_mul_cancel₀ hm_ne, Real.rpow_one]
  have hE_eq : E = {z : ℂ | ‖P.eval z‖ ≤ δ ^ m} := by
    ext z
    simp [E, hδ_pow]
  have hcap_E : logCapacity E = δ := hE_eq ▸ logCapacity_lemniscate hP hm hδ_pos.le
  rw [widomFactor_def, complexWeightedChebyshevNorm_lemniscate_mul hP hm hr n, hcap_E,
    pow_mul', hδ_pow]
  exact div_self (pow_ne_zero n hr.ne')

end Lemniscate

end Complex

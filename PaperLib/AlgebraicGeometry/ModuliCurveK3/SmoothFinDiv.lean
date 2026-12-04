/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainSpecialization
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.KrullDivisibility

/-!
# Local Formal Charts and Krull Divisibility at Smooth Finite Chain Points

This module constructs local formal power-series charts `smoothFinLocHom` at every smooth finite
point `(i, P)` (`P ≠ O`, avoiding the nodes on component `i`) of a twisted elliptic chain
`D : TwistedChainSpec K E`, and instantiates `AlgebraicGeometry.bivar_krull_div` at every smooth
finite point.

## Main declarations

* `AlgebraicGeometry.exists_elliptic_func_with_orders` and
  `AlgebraicGeometry.exists_elliptic_inf_func_with_orders`: Riemann--Roch existence of elliptic
  functions with prescribed order at a point and lower bounds on a finite set of places.
* `AlgebraicGeometry.placeIntToPowerSeries`: formal power-series expansion on `P.integers`.
* `AlgebraicGeometry.TwistedChainSpec.smoothFinLocHom`,
  `AlgebraicGeometry.TwistedChainSpec.smoothFinEv`, and
  `AlgebraicGeometry.TwistedChainSpec.smooth_fin_krull_div`: local chart, residue map, and
  Krull-intersection divisibility at smooth finite points `(i, P)`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section DivisorHelpers

variable {K E : Type u} [Field K] [Field E] [Algebra K E]

/-- Pointwise formula for `(WeilDivisor.ofPoint P).coeff Q`. -/
theorem coeff_ofPoint_ite (P Q : Place K E) [Decidable (Q = P)] :
    (WeilDivisor.ofPoint P).coeff Q = if Q = P then 1 else 0 := by
  by_cases h : Q = P
  · subst h; simp only [↓reduceIte, WeilDivisor.coeff_ofPoint_self]
  · simp only [h, ↓reduceIte, WeilDivisor.coeff_ofPoint_of_ne h]

/-- Pointwise formula for `(n • D).coeff Q`. -/
theorem coeff_zsmul_divisor (n : ℤ) (D : Divisor K E) (Q : Place K E) :
    (n • D).coeff Q = n * D.coeff Q := rfl

/-- Pointwise formula for `(∑ R ∈ S, f R).coeff Q`. -/
theorem coeff_sum_divisor {ι : Type*} (S : Finset ι) (f : ι → Divisor K E) (Q : Place K E) :
    (∑ R ∈ S, f R).coeff Q = ∑ R ∈ S, (f R).coeff Q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [WeilDivisor.coeff_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, WeilDivisor.coeff_add, ih]

end DivisorHelpers

section EllipticCoords

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]

/-- On an elliptic function field `E / K` (`K` algebraically closed), given `P ≠ O`, a finite set
`S` of places avoiding `O` and `P`, a target order `k : ℕ` at `P`, and lower bounds `r : Place → ℕ`
on `S`, there exist `m ≥ 1` and a nonzero `f ∈ L_E((d₀ m) O)` with `P.ord f = k` and
`r R ≤ R.ord f` for all `R ∈ S`. -/
theorem exists_elliptic_func_with_orders (hE : IsFunctionField K E) (hgE : genus K E = 1)
    (O P : Place K E) (hPO : P ≠ O) (S : Finset (Place K E)) (hOS : O ∉ S) (hPS : P ∉ S)
    (k : ℕ) (r : Place K E → ℕ) :
    ∃ (m : ℕ) (f : E), 1 ≤ m ∧
      f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O) ∧
      f ≠ 0 ∧ P.ord f = (k : ℤ) ∧ ∀ R ∈ S, (r R : ℤ) ≤ R.ord f := by
  classical
  let N : ℕ := k + 2 + ∑ R ∈ S, r R
  let m : ℕ := N + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
  let D_hi : Divisor K E :=
    (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O) -
      (k : ℤ) • WeilDivisor.ofPoint P -
      ∑ R ∈ S, (r R : ℤ) • WeilDivisor.ofPoint R
  let D_lo : Divisor K E := D_hi - WeilDivisor.ofPoint P
  have hdeg_pt : ∀ Q : Place K E, Divisor.degree (WeilDivisor.ofPoint Q) = 1 := fun Q ↦ by
    rw [Divisor.degree_ofPoint, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE, Nat.cast_one]
  have hdeg_hi : Divisor.degree D_hi =
      ((ellipticPoleDegree K * m : ℕ) : ℤ) - (k : ℤ) - ∑ R ∈ S, (r R : ℤ) := by
    simp only [D_hi, map_sub, map_zsmul, map_sum, hdeg_pt, smul_eq_mul, mul_one]
  have hdeg_lo : Divisor.degree D_lo = Divisor.degree D_hi - 1 := by
    simp only [D_lo, map_sub, hdeg_pt]
  have hhi_gt1 : 1 < Divisor.degree D_hi := by
    rw [hdeg_hi]
    have hsum : (∑ R ∈ S, (r R : ℤ)) = ((∑ R ∈ S, r R : ℕ) : ℤ) := by push_cast; rfl
    rw [hsum]
    have hmul : 4 * (N + 1) ≤ ellipticPoleDegree K * m := Nat.mul_le_mul_right m hd0
    dsimp only [N] at hmul; omega
  have hlo_pos : 0 < Divisor.degree D_lo := by omega
  have hhi_pos : 0 < Divisor.degree D_hi := by omega
  have hdim_hi := Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed
    hgE hhi_pos
  have hdim_lo := Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed
    hgE hlo_pos
  have hD_le : D_lo ≤ D_hi := fun Q ↦ by
    change (D_hi - WeilDivisor.ofPoint P).coeff Q ≤ D_hi.coeff Q
    rw [WeilDivisor.coeff_sub, coeff_ofPoint_ite]
    split_ifs <;> omega
  have hsub_le : riemannRochSpace D_lo ≤ riemannRochSpace D_hi := riemannRochSpace_mono hD_le
  have hlt : Module.finrank K ↥(riemannRochSpace D_lo) <
      Module.finrank K ↥(riemannRochSpace D_hi) := by
    have h1 : (Module.finrank K ↥(riemannRochSpace D_hi) : ℤ) = Divisor.degree D_hi := by
      simpa [Divisor.dim_def] using hdim_hi
    have h2 : (Module.finrank K ↥(riemannRochSpace D_lo) : ℤ) = Divisor.degree D_lo := by
      simpa [Divisor.dim_def] using hdim_lo
    omega
  have hne_sub : riemannRochSpace D_lo ≠ riemannRochSpace D_hi := fun heq ↦ by
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hex : ∃ f : E, f ∈ riemannRochSpace D_hi ∧ f ∉ riemannRochSpace D_lo := by
    by_contra hnot; push Not at hnot; exact hne_sub (le_antisymm hsub_le hnot)
  obtain ⟨f, hf_hi, hf_nlo⟩ := hex
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_nlo (h0 ▸ (riemannRochSpace D_lo).zero_mem)
  have hord_hi : ∀ Q : Place K E, -D_hi.coeff Q ≤ Q.ord f := fun Q ↦
    (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hf_hi Q
  have hcoeff_hi : ∀ Q : Place K E, D_hi.coeff Q =
      (if Q = O then ((ellipticPoleDegree K * m : ℕ) : ℤ) else 0) -
      (if Q = P then (k : ℤ) else 0) -
      (if Q ∈ S then (r Q : ℤ) else 0) := fun Q ↦ by
    simp only [D_hi, WeilDivisor.coeff_sub, coeff_zsmul_divisor, coeff_ofPoint_ite,
      coeff_sum_divisor, mul_ite, mul_one, mul_zero]
    congr 1
    simp only [Finset.sum_ite_eq]
  have hf_memO : f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) •
      WeilDivisor.ofPoint O) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
    intro Q
    have h1 := hord_hi Q
    rw [hcoeff_hi Q] at h1
    rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
    split_ifs at h1 ⊢ <;> omega
  have hP_ge : (k : ℤ) ≤ P.ord f := by
    have h1 := hord_hi P
    simp only [hcoeff_hi P, hPO, hPS, ↓reduceIte] at h1
    omega
  have hP_lt : P.ord f < (k : ℤ) + 1 := by
    by_contra hge
    apply hf_nlo
    rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
    intro Q
    change -(D_hi - WeilDivisor.ofPoint P).coeff Q ≤ Q.ord f
    rw [WeilDivisor.coeff_sub, coeff_ofPoint_ite]
    split_ifs with hQP
    · subst hQP
      simp only [hcoeff_hi Q, hPO, hPS, ↓reduceIte]
      omega
    · rw [sub_zero]; exact hord_hi Q
  have hS_ge : ∀ R ∈ S, (r R : ℤ) ≤ R.ord f := fun R hRS ↦ by
    have h1 := hord_hi R
    have hRO : R ≠ O := fun h ↦ hOS (h ▸ hRS)
    have hRP : R ≠ P := fun h ↦ hPS (h ▸ hRS)
    simp only [hcoeff_hi R, hRO, hRP, hRS, ↓reduceIte] at h1
    omega
  exact ⟨m, f, hm1, hf_memO, hf_ne, by omega, hS_ge⟩

/-- On an elliptic function field `E / K` (`K` algebraically closed), given `O`, a finite set `S`
of places avoiding `O`, a target offset `k : ℕ`, and lower bounds `r : Place → ℕ` on `S`, there
exist `m ≥ 1` and a nonzero `f ∈ L_E((d₀ m) O)` with `O.ord f = -(d₀ m) + k` and `r R ≤ R.ord f`
for all `R ∈ S`. -/
theorem exists_elliptic_inf_func_with_orders (hE : IsFunctionField K E) (hgE : genus K E = 1)
    (O : Place K E) (S : Finset (Place K E)) (hOS : O ∉ S) (k : ℕ) (r : Place K E → ℕ) :
    ∃ (m : ℕ) (f : E), 1 ≤ m ∧
      f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint O) ∧
      f ≠ 0 ∧ O.ord f = -((ellipticPoleDegree K * m : ℕ) : ℤ) + (k : ℤ) ∧
      ∀ R ∈ S, (r R : ℤ) ≤ R.ord f := by
  classical
  let N : ℕ := k + 2 + ∑ R ∈ S, r R
  let m : ℕ := N + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
  let D_hi : Divisor K E :=
    (((ellipticPoleDegree K * m : ℕ) : ℤ) - (k : ℤ)) • WeilDivisor.ofPoint O -
      ∑ R ∈ S, (r R : ℤ) • WeilDivisor.ofPoint R
  let D_lo : Divisor K E := D_hi - WeilDivisor.ofPoint O
  have hdeg_pt : ∀ Q : Place K E, Divisor.degree (WeilDivisor.ofPoint Q) = 1 := fun Q ↦ by
    rw [Divisor.degree_ofPoint, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hE, Nat.cast_one]
  have hdeg_hi : Divisor.degree D_hi =
      ((ellipticPoleDegree K * m : ℕ) : ℤ) - (k : ℤ) - ∑ R ∈ S, (r R : ℤ) := by
    simp only [D_hi, map_sub, map_zsmul, map_sum, hdeg_pt, smul_eq_mul, mul_one]
  have hdeg_lo : Divisor.degree D_lo = Divisor.degree D_hi - 1 := by
    simp only [D_lo, map_sub, hdeg_pt]
  have hhi_gt1 : 1 < Divisor.degree D_hi := by
    rw [hdeg_hi]
    have hsum : (∑ R ∈ S, (r R : ℤ)) = ((∑ R ∈ S, r R : ℕ) : ℤ) := by push_cast; rfl
    rw [hsum]
    have hmul : 4 * (N + 1) ≤ ellipticPoleDegree K * m := Nat.mul_le_mul_right m hd0
    dsimp only [N] at hmul; omega
  have hlo_pos : 0 < Divisor.degree D_lo := by omega
  have hhi_pos : 0 < Divisor.degree D_hi := by omega
  have hdim_hi := Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed
    hgE hhi_pos
  have hdim_lo := Divisor.dim_eq_degree_of_genus_eq_one hE isIntegrallyClosedIn_of_isAlgClosed
    hgE hlo_pos
  have hD_le : D_lo ≤ D_hi := fun Q ↦ by
    change (D_hi - WeilDivisor.ofPoint O).coeff Q ≤ D_hi.coeff Q
    rw [WeilDivisor.coeff_sub, coeff_ofPoint_ite]
    split_ifs <;> omega
  have hsub_le : riemannRochSpace D_lo ≤ riemannRochSpace D_hi := riemannRochSpace_mono hD_le
  have hlt : Module.finrank K ↥(riemannRochSpace D_lo) <
      Module.finrank K ↥(riemannRochSpace D_hi) := by
    have h1 : (Module.finrank K ↥(riemannRochSpace D_hi) : ℤ) = Divisor.degree D_hi := by
      simpa [Divisor.dim_def] using hdim_hi
    have h2 : (Module.finrank K ↥(riemannRochSpace D_lo) : ℤ) = Divisor.degree D_lo := by
      simpa [Divisor.dim_def] using hdim_lo
    omega
  have hne_sub : riemannRochSpace D_lo ≠ riemannRochSpace D_hi := fun heq ↦ by
    rw [heq] at hlt; exact lt_irrefl _ hlt
  have hex : ∃ f : E, f ∈ riemannRochSpace D_hi ∧ f ∉ riemannRochSpace D_lo := by
    by_contra hnot; push Not at hnot; exact hne_sub (le_antisymm hsub_le hnot)
  obtain ⟨f, hf_hi, hf_nlo⟩ := hex
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_nlo (h0 ▸ (riemannRochSpace D_lo).zero_mem)
  have hord_hi : ∀ Q : Place K E, -D_hi.coeff Q ≤ Q.ord f := fun Q ↦
    (mem_riemannRochSpace_iff_neg_le_ord hf_ne).mp hf_hi Q
  have hcoeff_hi : ∀ Q : Place K E, D_hi.coeff Q =
      (if Q = O then ((ellipticPoleDegree K * m : ℕ) : ℤ) - (k : ℤ) else 0) -
      (if Q ∈ S then (r Q : ℤ) else 0) := fun Q ↦ by
    simp only [D_hi, WeilDivisor.coeff_sub, coeff_zsmul_divisor, coeff_ofPoint_ite,
      coeff_sum_divisor, mul_ite, mul_one, mul_zero]
    congr 1
    simp only [Finset.sum_ite_eq]
  have hf_memO : f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) •
      WeilDivisor.ofPoint O) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
    intro Q
    have h1 := hord_hi Q
    rw [hcoeff_hi Q] at h1
    rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
    split_ifs at h1 ⊢ <;> omega
  have hO_ge : -((ellipticPoleDegree K * m : ℕ) : ℤ) + (k : ℤ) ≤ O.ord f := by
    have h1 := hord_hi O
    simp only [hcoeff_hi O, hOS, ↓reduceIte] at h1
    omega
  have hO_lt : O.ord f < -((ellipticPoleDegree K * m : ℕ) : ℤ) + (k : ℤ) + 1 := by
    by_contra hge
    apply hf_nlo
    rw [mem_riemannRochSpace_iff_neg_le_ord hf_ne]
    intro Q
    change -(D_hi - WeilDivisor.ofPoint O).coeff Q ≤ Q.ord f
    rw [WeilDivisor.coeff_sub, coeff_ofPoint_ite]
    split_ifs with hQO
    · subst hQO
      simp only [hcoeff_hi Q, hOS, ↓reduceIte]
      omega
    · rw [sub_zero]; exact hord_hi Q
  have hS_ge : ∀ R ∈ S, (r R : ℤ) ≤ R.ord f := fun R hRS ↦ by
    have h1 := hord_hi R
    have hRO : R ≠ O := fun h ↦ hOS (h ▸ hRS)
    simp only [hcoeff_hi R, hRO, hRS, ↓reduceIte] at h1
    omega
  exact ⟨m, f, hm1, hf_memO, hf_ne, by omega, hS_ge⟩

/-- Power-series expansion homomorphism `P.integers →+* PowerSeries K` at a place `P` with
uniformizer `u`. -/
noncomputable def placeIntToPowerSeries (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) : P.integers →+* PowerSeries K where
  toFun a := PowerSeries.mk fun n ↦ (placeLaurentHom hE P hu a.1).coeff (n : ℤ)
  map_one' := by
    ext n; simp only [PowerSeries.coeff_mk, OneMemClass.coe_one, map_one, PowerSeries.coeff_one]
    change (HahnSeries.single (0 : ℤ) (1 : K)).coeff (n : ℤ) = _
    rw [HahnSeries.coeff_single]; split_ifs <;> simp_all
  map_zero' := by ext n; simp
  map_add' a b := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    change (placeLaurentHom hE P hu (a.1 + b.1)).coeff (n : ℤ) = _
    rw [map_add, HahnSeries.coeff_add]
  map_mul' a b := by
    have ha_nn : ∀ t : ℤ, t < 0 → (placeLaurentHom hE P hu a.1).coeff t = 0 := fun t ht ↦ by
      by_cases ha0 : a.1 = 0
      · simp [ha0]
      · exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE P hu ha0
          (lt_of_lt_of_le ht (P.mem_integers_iff_ord_nonneg.mp a.2))
    have hb_nn : ∀ t : ℤ, t < 0 → (placeLaurentHom hE P hu b.1).coeff t = 0 := fun t ht ↦ by
      by_cases hb0 : b.1 = 0
      · simp [hb0]
      · exact coeff_placeLaurentHom_eq_zero_of_lt_ord hE P hu hb0
          (lt_of_lt_of_le ht (P.mem_integers_iff_ord_nonneg.mp b.2))
    have ha_eq : HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun n ↦ (placeLaurentHom hE P hu a.1).coeff (n : ℤ)) =
        placeLaurentHom hE P hu a.1 := by
      ext t; cases t with
      | ofNat n => simp
      | negSucc n =>
        rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n),
          ha_nn _ (Int.negSucc_lt_zero n)]
    have hb_eq : HahnSeries.ofPowerSeries ℤ K
        (PowerSeries.mk fun n ↦ (placeLaurentHom hE P hu b.1).coeff (n : ℤ)) =
        placeLaurentHom hE P hu b.1 := by
      ext t; cases t with
      | ofNat n => simp
      | negSucc n =>
        rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n),
          hb_nn _ (Int.negSucc_lt_zero n)]
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, ha_eq, hb_eq, ← map_mul]
    ext t; cases t with
    | ofNat n => simp
    | negSucc n =>
      rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
      by_cases hab0 : (a * b).1 = 0
      · change (0 : K) = (placeLaurentHom hE P hu (a * b).1).coeff (Int.negSucc n)
        rw [hab0, map_zero, HahnSeries.coeff_zero]
      · exact (coeff_placeLaurentHom_eq_zero_of_lt_ord hE P hu hab0
          (lt_of_lt_of_le (Int.negSucc_lt_zero n)
            (P.mem_integers_iff_ord_nonneg.mp (a * b).2))).symm

@[simp]
theorem coeff_placeIntToPowerSeries (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) (a : P.integers) (n : ℕ) :
    PowerSeries.coeff n (placeIntToPowerSeries hE P hu a) =
      (placeLaurentHom hE P hu a.1).coeff (n : ℤ) := by
  simp [placeIntToPowerSeries]

theorem placeIntToPowerSeries_algebraMap (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) (c : K) :
    placeIntToPowerSeries hE P hu ⟨algebraMap K E c, P.algebraMap_mem_integers c⟩ =
      PowerSeries.C c := by
  ext n
  rw [coeff_placeIntToPowerSeries, AlgHom.commutes, PowerSeries.coeff_C,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (n : ℤ) ≠ 0 := by omega
    simp only [hn, hne, ↓reduceIte]

theorem ofPowerSeries_placeIntToPowerSeries (hE : IsFunctionField K E) (P : Place K E)
    {u : E} (hu : P.ord u = 1) (a : P.integers) :
    HahnSeries.ofPowerSeries ℤ K (placeIntToPowerSeries hE P hu a) =
      placeLaurentHom hE P hu a.1 := by
  ext t; cases t with
  | ofNat n => simp
  | negSucc n =>
    rw [ofPowerSeries_coeff_of_neg _ (Int.negSucc_lt_zero n)]
    by_cases ha0 : a.1 = 0
    · simp [ha0]
    · exact (coeff_placeLaurentHom_eq_zero_of_lt_ord hE P hu ha0
        (lt_of_lt_of_le (Int.negSucc_lt_zero n) (P.mem_integers_iff_ord_nonneg.mp a.2))).symm

end EllipticCoords

namespace TwistedChainSpec

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (D : TwistedChainSpec K E)

section SmoothFinDiv

/-- Chosen preimage in `twistedChainRing` of an element of `D.finChart`. -/
noncomputable def finPre (z : D.finChart) :
    twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g :=
  Classical.choose z.2

theorem toF_finPre (z : D.finChart) : D.toF (D.finPre z) = z.1 :=
  Classical.choose_spec z.2

@[simp]
theorem finPre_toF (s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) :
    D.finPre ⟨D.toF s, ⟨s, rfl⟩⟩ = s :=
  injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀
    (D.toF_finPre ⟨D.toF s, ⟨s, rfl⟩⟩)

theorem finPre_one : D.finPre 1 = 1 :=
  injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀
    ((D.toF_finPre 1).trans (map_one D.toF).symm)

theorem finPre_zero : D.finPre 0 = 0 :=
  injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀
    ((D.toF_finPre 0).trans (map_zero D.toF).symm)

theorem finPre_add (a b : D.finChart) : D.finPre (a + b) = D.finPre a + D.finPre b :=
  injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀ (by
    rw [D.toF_finPre (a + b), RingHom.map_add D.toF, D.toF_finPre a, D.toF_finPre b]; rfl)

theorem finPre_mul (a b : D.finChart) : D.finPre (a * b) = D.finPre a * D.finPre b :=
  injective_twistedChainRingToField D.hE D.O D.hup D.huq D.he D.u₀ (by
    rw [D.toF_finPre (a * b), RingHom.map_mul D.toF, D.toF_finPre a, D.toF_finPre b]; rfl)

/-- Every `T^n`-coefficient of `s ∈ twistedChainRing` on component `i` is regular at every
smooth finite point `(i, P)` (`P ≠ O` and avoiding the nodes on component `i`). -/
theorem coeff_finPre_mem_integers (z : D.finChart) (i : Fin D.g) {P : Place K E} (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q) (n : ℕ) :
    PowerSeries.coeff n ((D.finPre z).1 i) ∈ P.integers := by
  by_cases h0 : PowerSeries.coeff n ((D.finPre z).1 i) = 0
  · exact h0 ▸ P.integers.zero_mem
  · obtain ⟨m, hm⟩ := (D.finPre z).2
    exact P.mem_integers_iff_ord_nonneg.mpr ((hm.1 i n P h0).2 hPO hPp hPq)

/-- The `T = 0` coefficient of `s ∈ twistedChainRing` on component `i` is regular at every
`P ≠ O` (including `p` and `q`). -/
theorem constantCoeff_finPre_mem_integers (z : D.finChart) (i : Fin D.g) {P : Place K E}
    (hPO : P ≠ D.O) : PowerSeries.constantCoeff ((D.finPre z).1 i) ∈ P.integers := by
  obtain ⟨m, hm⟩ := (D.finPre z).2
  exact mem_ellipticAffRing_of_mem_riemannRochSpace D.O
    ((constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq D.he D.u₀ hm).1 i) P hPO

/-- The local formal power-series chart `D.finChart →+* PowerSeries (PowerSeries K)` at a smooth
finite point `(i, P)` (`P ≠ O`, avoiding nodes) with uniformizer `uP`. -/
noncomputable def smoothFinLocHom (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1) : D.finChart →+* PowerSeries (PowerSeries K) where
  toFun z := PowerSeries.mk fun n ↦
    placeIntToPowerSeries D.hE P huP ⟨PowerSeries.coeff n ((D.finPre z).1 i),
      D.coeff_finPre_mem_integers z i hPO hPp hPq n⟩
  map_one' := by
    ext n k
    simp only [PowerSeries.coeff_mk, coeff_placeIntToPowerSeries, D.finPre_one]
    change (placeLaurentHom D.hE P huP (PowerSeries.coeff n (1 : PowerSeries E))).coeff (k : ℤ) =
      PowerSeries.coeff k (PowerSeries.coeff n (1 : PowerSeries (PowerSeries K)))
    rw [PowerSeries.coeff_one, PowerSeries.coeff_one]
    split_ifs with hn
    · subst hn; rw [map_one, PowerSeries.coeff_one]
      change (HahnSeries.single (0 : ℤ) (1 : K)).coeff (k : ℤ) = _
      rw [HahnSeries.coeff_single]; split_ifs <;> simp_all
    · simp
  map_zero' := by ext n k; simp [D.finPre_zero]
  map_add' a b := by
    ext n k
    simp only [PowerSeries.coeff_mk, coeff_placeIntToPowerSeries, D.finPre_add, map_add]
    change (placeLaurentHom D.hE P huP
      (PowerSeries.coeff n ((D.finPre a).1 i + (D.finPre b).1 i))).coeff (k : ℤ) = _
    rw [map_add, map_add, HahnSeries.coeff_add]
  map_mul' a b := by
    apply PowerSeries.ext; intro n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hsum : (⟨PowerSeries.coeff n ((D.finPre (a * b)).1 i),
        D.coeff_finPre_mem_integers (a * b) i hPO hPp hPq n⟩ : P.integers) =
        ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
          (⟨PowerSeries.coeff pq.1 ((D.finPre a).1 i),
              D.coeff_finPre_mem_integers a i hPO hPp hPq pq.1⟩ : P.integers) *
          ⟨PowerSeries.coeff pq.2 ((D.finPre b).1 i),
              D.coeff_finPre_mem_integers b i hPO hPp hPq pq.2⟩ := by
      apply Subtype.ext
      change PowerSeries.coeff n ((D.finPre (a * b)).1 i) =
        (P.integers.subtype) (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n, _)
      rw [D.finPre_mul, map_sum]
      change PowerSeries.coeff n ((D.finPre a).1 i * (D.finPre b).1 i) = _
      rw [PowerSeries.coeff_mul]; rfl
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun pq _ ↦ map_mul _ _ _

@[simp]
theorem coeff_smoothFinLocHom (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1) (z : D.finChart) (n : ℕ) :
    PowerSeries.coeff n (D.smoothFinLocHom i P hPO hPp hPq huP z) =
      placeIntToPowerSeries D.hE P huP ⟨PowerSeries.coeff n ((D.finPre z).1 i),
        D.coeff_finPre_mem_integers z i hPO hPp hPq n⟩ := by
  simp [smoothFinLocHom]

/-- The residue homomorphism `D.finChart →+* K` at any finite point `(i, P)` (`P ≠ O`), including
the gluing points `p` and `q`. -/
noncomputable def smoothFinEv (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O) : D.finChart →+* K where
  toFun z := placeEval D.hE P (PowerSeries.constantCoeff ((D.finPre z).1 i))
  map_one' := by
    have huP := P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
    rw [D.finPre_one]
    change placeEval D.hE P 1 = 1
    rw [placeEval_eq_coeff_zero D.hE P huP P.integers.one_mem, map_one]
    simp [HahnSeries.coeff_one]
  map_zero' := by
    have huP := P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
    rw [D.finPre_zero]
    change placeEval D.hE P 0 = 0
    rw [placeEval_eq_coeff_zero D.hE P huP P.integers.zero_mem, map_zero, HahnSeries.coeff_zero]
  map_add' a b := by
    have huP := P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
    have ha := D.constantCoeff_finPre_mem_integers a i hPO
    have hb := D.constantCoeff_finPre_mem_integers b i hPO
    have hadd : PowerSeries.constantCoeff ((D.finPre (a + b)).1 i) =
        PowerSeries.constantCoeff ((D.finPre a).1 i) +
          PowerSeries.constantCoeff ((D.finPre b).1 i) := by
      rw [D.finPre_add]; exact map_add _ _ _
    rw [hadd, placeEval_eq_coeff_zero D.hE P huP (add_mem ha hb),
      placeEval_eq_coeff_zero D.hE P huP ha, placeEval_eq_coeff_zero D.hE P huP hb,
      map_add, HahnSeries.coeff_add]
  map_mul' a b := by
    have huP := P.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec P.exists_isUniformizer)
    have ha := D.constantCoeff_finPre_mem_integers a i hPO
    have hb := D.constantCoeff_finPre_mem_integers b i hPO
    have hmul : PowerSeries.constantCoeff ((D.finPre (a * b)).1 i) =
        PowerSeries.constantCoeff ((D.finPre a).1 i) *
          PowerSeries.constantCoeff ((D.finPre b).1 i) := by
      rw [D.finPre_mul]; exact map_mul _ _ _
    have h1 := congrArg PowerSeries.constantCoeff
      (map_mul (placeIntToPowerSeries D.hE P huP) ⟨_, ha⟩ ⟨_, hb⟩)
    rw [map_mul PowerSeries.constantCoeff] at h1
    have h0 : ∀ x : P.integers, PowerSeries.constantCoeff (placeIntToPowerSeries D.hE P huP x) =
        (placeLaurentHom D.hE P huP x.1).coeff 0 := fun x ↦ by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_placeIntToPowerSeries]; rfl
    rw [h0, h0, h0] at h1
    rw [hmul, placeEval_eq_coeff_zero D.hE P huP (mul_mem ha hb),
      placeEval_eq_coeff_zero D.hE P huP ha, placeEval_eq_coeff_zero D.hE P huP hb]
    exact h1

@[simp]
theorem smoothFinEv_toF (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) :
    D.smoothFinEv i P hPO ⟨D.toF s, ⟨s, rfl⟩⟩ =
      placeEval D.hE P (PowerSeries.constantCoeff (s.1 i)) := by
  dsimp [smoothFinEv]
  rw [D.finPre_toF]

theorem constantCoeff_smoothFinLocHom (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1) (z : D.finChart) :
    PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (D.smoothFinLocHom i P hPO hPp hPq huP z)) = D.smoothFinEv i P hPO z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
    D.coeff_smoothFinLocHom, coeff_placeIntToPowerSeries]
  dsimp [smoothFinEv]
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact (placeEval_eq_coeff_zero D.hE P huP (D.constantCoeff_finPre_mem_integers z i hPO)).symm

theorem smoothFinLocHom_powerSeries (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1) (c : PowerSeries K) :
    D.smoothFinLocHom i P hPO hPp hPq huP
      ⟨D.toF (algebraMap (PowerSeries K) _ c), ⟨algebraMap (PowerSeries K) _ c, rfl⟩⟩ =
      PowerSeries.map PowerSeries.C c := by
  ext n k
  rw [D.coeff_smoothFinLocHom, coeff_placeIntToPowerSeries, PowerSeries.coeff_map,
    PowerSeries.coeff_C]
  have hpre := D.finPre_toF (algebraMap (PowerSeries K)
    (twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) c)
  change (placeLaurentHom D.hE P huP
    (PowerSeries.coeff n ((D.finPre _).1 i))).coeff (k : ℤ) = _
  rw [hpre]
  change (placeLaurentHom D.hE P huP
    (PowerSeries.coeff n (PowerSeries.map (algebraMap K E) c))).coeff (k : ℤ) = _
  rw [PowerSeries.coeff_map, AlgHom.commutes, HahnSeries.algebraMap_apply',
    PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk]

/-- Compatibility of `smoothFinLocHom` with `twistedChainEval`: applying `ofPowerSeries` to each
coefficient recovers `PowerSeries.map (placeLaurentHom hE P huP)` of the `i`-th component. -/
theorem smoothFinLocHom_map_ofPowerSeries (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1) (s : twistedChainRing D.hE D.O D.hup D.huq D.he D.u₀ D.g) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
        (D.smoothFinLocHom i P hPO hPp hPq huP ⟨D.toF s, ⟨s, rfl⟩⟩) =
      PowerSeries.map (placeLaurentHom D.hE P huP) (s.1 i) := by
  ext n t
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, D.coeff_smoothFinLocHom,
    ofPowerSeries_placeIntToPowerSeries]
  have hpre := D.finPre_toF s
  change (placeLaurentHom D.hE P huP (PowerSeries.coeff n ((D.finPre _).1 i))).coeff t = _
  rw [hpre]; rfl

/-- Lifting a single-component elliptic function vanishing at the nodes of component `i` to a
twisted chain section. -/
private theorem lift_single_component (i : Fin D.g) {m : ℕ} (hm : 1 ≤ m) {f : E}
    (hf : f ∈ riemannRochSpace (((ellipticPoleDegree K * m : ℕ) : ℤ) • WeilDivisor.ofPoint D.O))
    (hfp : i.1 = 0 ∨ (f = 0 ∨ 1 ≤ D.p.ord f))
    (hfq : i.1 + 1 = D.g ∨ (f = 0 ∨ 1 ≤ D.q.ord f)) :
    ∃ sec : Fin D.g → PowerSeries E,
      sec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m ∧
      ∀ k : Fin D.g, PowerSeries.constantCoeff (sec k) = if k = i then f else 0 := by
  have hval0 : ∀ (Q : Place K E) {uQ : E} (huQ : Q.ord uQ = 1),
      (f = 0 ∨ 1 ≤ Q.ord f) → (placeLaurentHom D.hE Q huQ f).coeff 0 = 0 := by
    intro Q uQ huQ h1
    rcases h1 with rfl | hpos
    · simp
    · exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE Q huQ
        (fun h0 ↦ by rw [h0, Place.ord_zero] at hpos; omega) (by omega)
  have hspec : (fun k : Fin D.g ↦ if k = i then f else 0) ∈
      chainSpecialSpace D.hE D.O D.hup D.huq D.g m := by
    refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only
      split_ifs
      · exact hf
      · exact (riemannRochSpace _).zero_mem
    · by_cases hji : (⟨j, by omega⟩ : Fin D.g) = i
      · have hj1 : (⟨j + 1, hj⟩ : Fin D.g) ≠ i := fun h ↦ by
          have := congrArg Fin.val (hji.trans h.symm); dsimp at this; omega
        simp only [hji, hj1, ↓reduceIte, map_zero, HahnSeries.coeff_zero]
        have hq1 : f = 0 ∨ 1 ≤ D.q.ord f := hfq.resolve_left (by
          have := congrArg Fin.val hji; dsimp at this; omega)
        exact hval0 D.q D.huq hq1
      · by_cases hj1 : (⟨j + 1, hj⟩ : Fin D.g) = i
        · simp only [hji, hj1, ↓reduceIte, map_zero, HahnSeries.coeff_zero]
          have hp1 : f = 0 ∨ 1 ≤ D.p.ord f := hfp.resolve_left (by
            have := congrArg Fin.val hj1; dsimp at this; omega)
          exact (hval0 D.p D.hup hp1).symm
        · simp [hji, hj1]
  exact exists_twistedChainSection_lift D.hE D.O D.hup D.huq D.hgE D.hOp D.hOq D.hpq D.he D.u₀
    hm hspec

/-- Local ideal generation at a smooth finite point `(i, P)` (`P ≠ O`, avoiding nodes). -/
private theorem smooth_fin_local_gen (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1)
    {m_u : ℕ} {uE : E} {uSec : Fin D.g → PowerSeries E}
    (huE_mem : uE ∈ riemannRochSpace
      (((ellipticPoleDegree K * m_u : ℕ) : ℤ) • WeilDivisor.ofPoint D.O))
    (huE_ne : uE ≠ 0) (huE_ord : P.ord uE = 1)
    (huSec_mem : uSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g m_u)
    (huSec_const : ∀ k : Fin D.g, PowerSeries.constantCoeff (uSec k) = if k = i then uE else 0)
    (x : D.finChart) (hx0 : D.smoothFinEv i P hPO x = 0) :
    let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
      ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
    let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
    ∃ c b1 b2 : D.finChart, D.smoothFinEv i P hPO c ≠ 0 ∧ c * x = b1 * tA + b2 * uA := by
  classical
  dsimp only
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
  obtain ⟨mx, hmx⟩ := (D.finPre x).2
  let sx0 : Fin D.g → E := fun k ↦ PowerSeries.constantCoeff ((D.finPre x).1 k)
  have hsx0_mem := (constantCoeff_mem_chainSpecialSpace_of_twisted D.hE D.O D.hup D.huq
    D.he D.u₀ hmx).1 i
  have hx_ev : placeEval D.hE P (sx0 i) = 0 := by
    have hx_eq : x = ⟨D.toF (D.finPre x), ⟨D.finPre x, rfl⟩⟩ :=
      Subtype.ext (D.toF_finPre x).symm
    rw [hx_eq, D.smoothFinEv_toF] at hx0; exact hx0
  have hsx_reg : sx0 i ∈ P.integers := D.constantCoeff_finPre_mem_integers x i hPO
  have hsx_ordP : sx0 i = 0 ∨ 1 ≤ P.ord (sx0 i) := by
    by_cases h0 : sx0 i = 0
    · exact Or.inl h0
    · right
      have hnn : 0 ≤ P.ord (sx0 i) := P.mem_integers_iff_ord_nonneg.mp hsx_reg
      by_contra hlt
      have hord0 : P.ord (sx0 i) = 0 := by omega
      have h1 := order_placeLaurentHom D.hE P huP h0
      rw [hord0] at h1
      have hne : placeLaurentHom D.hE P huP (sx0 i) ≠ 0 :=
        fun hz ↦ h0 ((placeLaurentHom D.hE P huP).injective (hz.trans (map_zero _).symm))
      have hlead : (placeLaurentHom D.hE P huP (sx0 i)).coeff 0 ≠ 0 := by
        rw [← h1]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
      rw [placeEval_eq_coeff_zero D.hE P huP hsx_reg] at hx_ev
      exact hlead hx_ev
  let Z_u : Finset (Place K E) := (Place.finite_setOf_ord_neg D.hE uE⁻¹).toFinset
  let S_c : Finset (Place K E) := ((Z_u ∪ {D.p, D.q}).erase D.O).erase P
  have hOSc : D.O ∉ S_c := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hPSc : P ∉ S_c := Finset.notMem_erase P _
  let r_c : Place K E → ℕ := fun R ↦ (R.ord uE).toNat + 1
  obtain ⟨m_c, cE, hmc1, hcE_mem, hcE_ne, hcE_ord, hcE_Sc⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O P hPO S_c hOSc hPSc 0 r_c
  have hcE_p : i.1 = 0 ∨ (cE = 0 ∨ 1 ≤ D.p.ord cE) := by
    rcases hPp with h0 | hne
    · exact Or.inl h0
    · right; right
      have hmem : D.p ∈ S_c := Finset.mem_erase.mpr
        ⟨hne.symm, Finset.mem_erase.mpr ⟨D.hOp.symm, by simp⟩⟩
      have h1 := hcE_Sc D.p hmem; dsimp only [r_c] at h1; omega
  have hcE_q : i.1 + 1 = D.g ∨ (cE = 0 ∨ 1 ≤ D.q.ord cE) := by
    rcases hPq with hg | hne
    · exact Or.inl hg
    · right; right
      have hmem : D.q ∈ S_c := Finset.mem_erase.mpr
        ⟨hne.symm, Finset.mem_erase.mpr ⟨D.hOq.symm, by simp⟩⟩
      have h1 := hcE_Sc D.q hmem; dsimp only [r_c] at h1; omega
  obtain ⟨cSec, hcSec_mem, hcSec_const⟩ :=
    D.lift_single_component i hmc1 hcE_mem hcE_p hcE_q
  let b2E : E := cE * sx0 i * uE⁻¹
  have hb2E_mem : b2E ∈ riemannRochSpace
      (((ellipticPoleDegree K * (m_c + mx + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint D.O) := by
    by_cases hb0 : b2E = 0
    · exact hb0 ▸ (riemannRochSpace _).zero_mem
    · have hsx_ne : sx0 i ≠ 0 := fun h0 ↦ hb0 (by simp [b2E, h0])
      rw [mem_riemannRochSpace_iff_neg_le_ord hb0]
      intro Q
      rw [coeff_zsmul_divisor, coeff_ofPoint_ite]
      have hord_b2 : Q.ord b2E = Q.ord cE + Q.ord (sx0 i) - Q.ord uE := by
        simp only [b2E]
        rw [Q.ord_mul (mul_ne_zero hcE_ne hsx_ne) (inv_ne_zero huE_ne),
          Q.ord_mul hcE_ne hsx_ne, Q.ord_inv]; ring
      rw [hord_b2]
      by_cases hQO : Q = D.O
      · subst hQO
        simp only [↓reduceIte, mul_one]
        have h1 := (mem_riemannRochSpace_iff_neg_le_ord hcE_ne).mp hcE_mem D.O
        have h2 := (mem_riemannRochSpace_iff_neg_le_ord hsx_ne).mp hsx0_mem D.O
        simp only [coeff_zsmul_divisor, coeff_ofPoint_ite, ↓reduceIte, mul_one] at h1 h2
        have hO_uE_le : D.O.ord uE ≤ 0 := by
          by_contra hpos
          have hmem : uE ∈ riemannRochSpace (-WeilDivisor.ofPoint P) := by
            rw [mem_riemannRochSpace_iff_neg_le_ord huE_ne]
            intro R
            rw [WeilDivisor.coeff_neg, neg_neg, coeff_ofPoint_ite]
            by_cases hRP : R = P
            · subst hRP; simp [huE_ord]
            · simp only [hRP, ↓reduceIte]
              by_cases hRO : R = D.O
              · subst hRO; omega
              · have h1 := (mem_riemannRochSpace_iff_neg_le_ord huE_ne).mp huE_mem R
                rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at h1
                simp only [hRO, ↓reduceIte, mul_zero, neg_zero] at h1; exact h1
          have hdeg : Divisor.degree (-WeilDivisor.ofPoint P) < 0 := by
            rw [map_neg, Divisor.degree_ofPoint]
            have h1 : (P.degree : ℤ) = 1 := by
              exact_mod_cast P.degree_eq_one_of_isAlgClosed_of_isFunctionField D.hE
            omega
          have hbot := riemannRochSpace_eq_bot_of_degree_neg D.hE hdeg
          rw [hbot] at hmem
          exact huE_ne ((Submodule.mem_bot K).mp hmem)
        have hd0_pos : 0 ≤ (ellipticPoleDegree K : ℤ) := by
          have := four_le_ellipticPoleDegree K; omega
        push_cast at h1 h2 ⊢; nlinarith
      · simp only [hQO, ↓reduceIte, mul_zero, neg_zero]
        have hc_nn : 0 ≤ Q.ord cE := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hcE_ne).mp hcE_mem Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hsx_nn : 0 ≤ Q.ord (sx0 i) := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hsx_ne).mp hsx0_mem Q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [hQO, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        by_cases hQP : Q = P
        · subst hQP
          have h1 : 1 ≤ Q.ord (sx0 i) := hsx_ordP.resolve_left hsx_ne
          omega
        · by_cases hu_pos : 0 < Q.ord uE
          · have hQ_Zu : Q ∈ Z_u := by
              rw [Set.Finite.mem_toFinset]; change Q.ord uE⁻¹ < 0; rw [Q.ord_inv]; omega
            have hQ_Sc : Q ∈ S_c := Finset.mem_erase.mpr
              ⟨hQP, Finset.mem_erase.mpr ⟨hQO, Finset.mem_union_left _ hQ_Zu⟩⟩
            have h1 := hcE_Sc Q hQ_Sc; dsimp only [r_c] at h1; omega
          · omega
  have hb2E_p : i.1 = 0 ∨ (b2E = 0 ∨ 1 ≤ D.p.ord b2E) := by
    rcases hPp with h0 | hne
    · exact Or.inl h0
    · right
      by_cases hb0 : b2E = 0
      · exact Or.inl hb0
      · right
        have hsx_ne : sx0 i ≠ 0 := fun h0 ↦ hb0 (by simp [b2E, h0])
        have hord_b2 : D.p.ord b2E = D.p.ord cE + D.p.ord (sx0 i) - D.p.ord uE := by
          simp only [b2E]
          rw [D.p.ord_mul (mul_ne_zero hcE_ne hsx_ne) (inv_ne_zero huE_ne),
            D.p.ord_mul hcE_ne hsx_ne, D.p.ord_inv]; ring
        have hsx_nn : 0 ≤ D.p.ord (sx0 i) := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hsx_ne).mp hsx0_mem D.p
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOp.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hmem : D.p ∈ S_c := Finset.mem_erase.mpr
          ⟨hne.symm, Finset.mem_erase.mpr ⟨D.hOp.symm, by simp⟩⟩
        have h1 := hcE_Sc D.p hmem; dsimp only [r_c] at h1; omega
  have hb2E_q : i.1 + 1 = D.g ∨ (b2E = 0 ∨ 1 ≤ D.q.ord b2E) := by
    rcases hPq with hg | hne
    · exact Or.inl hg
    · right
      by_cases hb0 : b2E = 0
      · exact Or.inl hb0
      · right
        have hsx_ne : sx0 i ≠ 0 := fun h0 ↦ hb0 (by simp [b2E, h0])
        have hord_b2 : D.q.ord b2E = D.q.ord cE + D.q.ord (sx0 i) - D.q.ord uE := by
          simp only [b2E]
          rw [D.q.ord_mul (mul_ne_zero hcE_ne hsx_ne) (inv_ne_zero huE_ne),
            D.q.ord_mul hcE_ne hsx_ne, D.q.ord_inv]; ring
        have hsx_nn : 0 ≤ D.q.ord (sx0 i) := by
          have := (mem_riemannRochSpace_iff_neg_le_ord hsx_ne).mp hsx0_mem D.q
          rw [coeff_zsmul_divisor, coeff_ofPoint_ite] at this
          simp only [D.hOq.symm, ↓reduceIte, mul_zero, neg_zero] at this; exact this
        have hmem : D.q ∈ S_c := Finset.mem_erase.mpr
          ⟨hne.symm, Finset.mem_erase.mpr ⟨D.hOq.symm, by simp⟩⟩
        have h1 := hcE_Sc D.q hmem; dsimp only [r_c] at h1; omega
  obtain ⟨b2Sec, hb2Sec_mem, hb2Sec_const⟩ :=
    D.lift_single_component i (by omega) hb2E_mem hb2E_p hb2E_q
  let M : ℕ := m_c + mx + 1 + m_u
  let diffSec : Fin D.g → PowerSeries E :=
    fun k ↦ cSec k * (D.finPre x).1 k - b2Sec k * uSec k
  have hdiff_mem : diffSec ∈ twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M := by
    have h1 := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hcSec_mem hmx
    have h2 := mul_mem_twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ hb2Sec_mem
      huSec_mem
    have h1' := twistedChainSectionSpace_mono D.hE D.O D.hup D.huq D.he D.u₀
      (show m_c + mx ≤ M by omega) h1
    exact (twistedChainSectionSpace D.hE D.O D.hup D.huq D.he D.u₀ D.g M).sub_mem h1' h2
  have hdiff_const0 : ∀ k : Fin D.g, PowerSeries.constantCoeff (diffSec k) = 0 := fun k ↦ by
    simp only [diffSec, map_sub, map_mul, hcSec_const k, hb2Sec_const k, huSec_const k]
    split_ifs with hki
    · subst hki; simp only [b2E, sx0]
      rw [mul_assoc (cE * PowerSeries.constantCoeff ((D.finPre x).1 k)),
        inv_mul_cancel₀ huE_ne, mul_one, sub_self]
    · simp
  obtain ⟨b1Sec, hb1Sec_mem, hb1Sec_eq⟩ :=
    exists_shift_of_constantCoeff_eq_zero_twisted D.hE D.O D.hup D.huq D.he D.u₀ hdiff_mem
      hdiff_const0
  let cA : D.finChart := ⟨D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩, ⟨⟨cSec, ⟨m_c, hcSec_mem⟩⟩, rfl⟩⟩
  let b1A : D.finChart := ⟨D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩, ⟨⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩, rfl⟩⟩
  let b2A : D.finChart := ⟨D.toF ⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩,
    ⟨⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩, rfl⟩⟩
  refine ⟨cA, b1A, b2A, ?_, ?_⟩
  · have hcA_ev : D.smoothFinEv i P hPO cA = placeEval D.hE P cE := by
      have h1 := D.smoothFinEv_toF i P hPO ⟨cSec, ⟨m_c, hcSec_mem⟩⟩
      simp only [hcSec_const i, ↓reduceIte] at h1; exact h1
    rw [hcA_ev]
    have hcE_reg : cE ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    rw [placeEval_eq_coeff_zero D.hE P huP hcE_reg]
    have hord := order_placeLaurentHom D.hE P huP hcE_ne
    rw [hcE_ord, Nat.cast_zero] at hord
    have hne : placeLaurentHom D.hE P huP cE ≠ 0 :=
      fun h0 ↦ hcE_ne ((placeLaurentHom D.hE P huP).injective (h0.trans (map_zero _).symm))
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  · apply Subtype.ext
    have hx_eq : x.1 = D.toF (D.finPre x) := (D.toF_finPre x).symm
    change cA.1 * x.1 = b1A.1 * tA.1 + b2A.1 * uA.1
    rw [hx_eq]
    change D.toF ⟨cSec, ⟨m_c, hcSec_mem⟩⟩ * D.toF (D.finPre x) =
      D.toF ⟨b1Sec, ⟨M, hb1Sec_mem⟩⟩ * D.toF (algebraMap (PowerSeries K) _ PowerSeries.X) +
      D.toF ⟨b2Sec, ⟨m_c + mx + 1, hb2Sec_mem⟩⟩ * D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩
    rw [← RingHom.map_mul D.toF, ← RingHom.map_mul D.toF, ← RingHom.map_mul D.toF,
      ← RingHom.map_add D.toF]
    congr 1; apply Subtype.ext; funext k
    have hk := congrFun hb1Sec_eq k
    change cSec k * (D.finPre x).1 k - b2Sec k * uSec k =
      PowerSeries.map (algebraMap K E) PowerSeries.X * b1Sec k at hk
    change cSec k * (D.finPre x).1 k =
      b1Sec k * PowerSeries.map (algebraMap K E) PowerSeries.X + b2Sec k * uSec k
    rw [mul_comm (b1Sec k), ← hk]; ring

/-- **Smooth finite Krull divisibility**: at every smooth finite point `(i, P)` (`P ≠ O`,
avoiding the nodes on component `i`), formal divisibility in `PowerSeries (PowerSeries K)`
descends to the local ring of `D.finChart` at `ker (D.smoothFinEv i P hPO)`. -/
theorem smooth_fin_krull_div (i : Fin D.g) (P : Place K E) (hPO : P ≠ D.O)
    (hPp : i.1 = 0 ∨ P ≠ D.p) (hPq : i.1 + 1 = D.g ∨ P ≠ D.q)
    {uP : E} (huP : P.ord uP = 1)
    {a s : D.finChart} {qhat : PowerSeries (PowerSeries K)}
    (hdiv : D.smoothFinLocHom i P hPO hPp hPq huP a =
      qhat * D.smoothFinLocHom i P hPO hPp hPq huP s) :
    ∃ b c : D.finChart, D.smoothFinEv i P hPO c ≠ 0 ∧ c * a = b * s := by
  classical
  have : IsNoetherianRing D.finChart := D.isNoetherianRing_finChart
  let tA : D.finChart := ⟨D.toF (algebraMap (PowerSeries K) _ PowerSeries.X),
    ⟨algebraMap (PowerSeries K) _ PowerSeries.X, rfl⟩⟩
  have htA : D.smoothFinLocHom i P hPO hPp hPq huP tA = PowerSeries.X := by
    rw [D.smoothFinLocHom_powerSeries i P hPO hPp hPq huP PowerSeries.X, PowerSeries.map_X]
  let S0 : Finset (Place K E) := ({D.p, D.q} : Finset (Place K E)).erase P
  have hOS0 : D.O ∉ S0 := by
    intro h; simp only [S0, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h.2 with h1 | h2
    · exact D.hOp h1
    · exact D.hOq h2
  have hPS0 : P ∉ S0 := Finset.notMem_erase P _
  obtain ⟨m_u, uE, hmu1, huE_mem, huE_ne, huE_ord, huE_S0⟩ :=
    exists_elliptic_func_with_orders D.hE D.hgE D.O P hPO S0 hOS0 hPS0 1 (fun _ ↦ 1)
  have huE_p : i.1 = 0 ∨ (uE = 0 ∨ 1 ≤ D.p.ord uE) :=
    hPp.imp_right fun hne ↦ Or.inr (huE_S0 D.p (Finset.mem_erase.mpr ⟨hne.symm, by simp⟩))
  have huE_q : i.1 + 1 = D.g ∨ (uE = 0 ∨ 1 ≤ D.q.ord uE) :=
    hPq.imp_right fun hne ↦ Or.inr (huE_S0 D.q (Finset.mem_erase.mpr ⟨hne.symm, by simp⟩))
  obtain ⟨uSec, huSec_mem, huSec_const⟩ :=
    D.lift_single_component i hmu1 huE_mem huE_p huE_q
  let uA : D.finChart := ⟨D.toF ⟨uSec, ⟨m_u, huSec_mem⟩⟩, ⟨⟨uSec, ⟨m_u, huSec_mem⟩⟩, rfl⟩⟩
  have huA0 : PowerSeries.constantCoeff (PowerSeries.constantCoeff
      (D.smoothFinLocHom i P hPO hPp hPq huP uA)) = 0 := by
    rw [D.constantCoeff_smoothFinLocHom]
    dsimp only [uA]
    rw [D.smoothFinEv_toF, huSec_const i]
    simp only [↓reduceIte]
    have huE_reg : uE ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
    rw [placeEval_eq_coeff_zero D.hE P huP huE_reg]
    exact coeff_placeLaurentHom_eq_zero_of_lt_ord D.hE P huP huE_ne (by omega)
  let α : K := PowerSeries.coeff 1
    (PowerSeries.constantCoeff (D.smoothFinLocHom i P hPO hPp hPq huP uA))
  have hα : α ≠ 0 := by
    dsimp only [α, uA]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, D.coeff_smoothFinLocHom,
      coeff_placeIntToPowerSeries]
    dsimp only
    rw [D.finPre_toF, PowerSeries.coeff_zero_eq_constantCoeff, huSec_const i]
    simp only [↓reduceIte, Nat.cast_one]
    have hord := order_placeLaurentHom D.hE P huP huE_ne
    rw [huE_ord, Nat.cast_one] at hord
    have hne : placeLaurentHom D.hE P huP uE ≠ 0 :=
      fun h0 ↦ huE_ne ((placeLaurentHom D.hE P huP).injective (h0.trans (map_zero _).symm))
    rw [← hord]; exact HahnSeries.coeff_order_eq_zero.not.mpr hne
  have hconst : ∀ c : K, ∃ a : D.finChart,
      D.smoothFinLocHom i P hPO hPp hPq huP a = PowerSeries.C (PowerSeries.C c) := fun c ↦
    ⟨⟨D.toF (algebraMap (PowerSeries K) _ (PowerSeries.C c)),
      ⟨algebraMap (PowerSeries K) _ (PowerSeries.C c), rfl⟩⟩, by
      rw [D.smoothFinLocHom_powerSeries, PowerSeries.map_C]⟩
  exact bivar_krull_div (D.smoothFinEv i P hPO) (D.smoothFinLocHom i P hPO hPp hPq huP)
    (D.constantCoeff_smoothFinLocHom i P hPO hPp hPq huP) hconst hα htA huA0 rfl
    (D.smooth_fin_local_gen i P hPO hPp hPq huP huE_mem huE_ne (by simpa using huE_ord)
      huSec_mem huSec_const) hdiv

end SmoothFinDiv

end TwistedChainSpec

end AlgebraicGeometry

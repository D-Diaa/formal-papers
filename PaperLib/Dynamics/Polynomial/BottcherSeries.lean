/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Polynomial.Disintegrated
public import Mathlib.RingTheory.LaurentSeries

/-!
# Formal Laurent Series at Infinity and Local Böttcher Conjugacies

This module develops formal Laurent series at infinity in $1/t$ over commutative rings and fields
(modeled via `LaurentSeries R` with indeterminate $t = \mathrm{single}\,(-1)\,1$), monomial
substitutions $t \mapsto c t^m$, existence and uniqueness of monic local Böttcher conjugacies
$\psi_f(t^d) = f(\psi_f(t))$ over fields of characteristic zero, the Böttcher characterization and
right-divisibility theorem for polynomials commuting with iterates, and transfer of
disintegratedness across shared local conjugacies.

## Main declarations
- `PaperLib.Polynomial.Bottcher.laurentVar`, `PaperLib.Polynomial.Bottcher.coeffAtInf`,
  `PaperLib.Polynomial.Bottcher.degAtInf`, `PaperLib.Polynomial.Bottcher.evalAtInf`: the
  indeterminate $t$, $t^n$-coefficients, degree at infinity, and polynomial evaluation in
  `LaurentSeries R`.
- `PaperLib.Polynomial.Bottcher.expandAtInf`, `PaperLib.Polynomial.Bottcher.rescaleAtInf`,
  `PaperLib.Polynomial.Bottcher.substPow`: monomial expansion $L(t^d)$, rescaling $L(c t)$, and
  combined monomial substitution $L(c t^d)$.
- `PaperLib.Polynomial.Bottcher.IsLocalConj`, `PaperLib.Polynomial.Bottcher.monicConj`,
  `PaperLib.Polynomial.Bottcher.isLocalConj_monicConj`,
  `PaperLib.Polynomial.Bottcher.eq_of_expandAtInf_eq_evalAtInf`: local conjugacies, recursive
  construction of the canonical monic local conjugacy, and uniqueness of formal Laurent solutions
  to $L(t^d) = f(L(t))$ with prescribed degree and leading coefficient at infinity.
- `PaperLib.Polynomial.Bottcher.evalAtInf_eq_substPow_of_comm`,
  `PaperLib.Polynomial.Bottcher.comm_polyIterate_of_evalAtInf_eq_substPow`,
  `PaperLib.Polynomial.Bottcher.exists_comp_of_dvd_natDegree`: Böttcher characterization and
  right-divisibility for polynomials commuting with positive iterates.
- `PaperLib.Polynomial.Bottcher.evalAtInf_chebyshev_C`,
  `PaperLib.Polynomial.Bottcher.isDisintegrated_of_evalAtInf_eq_substPow`: Joukowsky identity for
  monic Chebyshev polynomials and transfer of `PaperLib.Polynomial.IsDisintegrated` from a monic
  centered polynomial $f$ to any nonlinear $Q$ with $Q(\psi_f(t)) = \psi_f(\zeta t^{\deg Q})$.
-/

public section

open HahnSeries LaurentSeries _root_.Polynomial PaperLib.Polynomial

namespace PaperLib.Polynomial.Bottcher

section LaurentAtInfinity

variable {R K : Type*}

/-- The indeterminate $t = (1/t)^{-1}$ at infinity in `LaurentSeries R`, defined as
`HahnSeries.single (-1) 1`. -/
noncomputable def laurentVar [Zero R] [One R] : LaurentSeries R :=
  single (-1) 1

private lemma laurentVar_def [Zero R] [One R] : (laurentVar : LaurentSeries R) = single (-1) 1 :=
  rfl

/-- The $t^n$-coefficient `L.coeff (-n)` of a formal Laurent series $L \in R((1/t))$. -/
def coeffAtInf [Zero R] (L : LaurentSeries R) (n : ℤ) : R :=
  L.coeff (-n)

lemma coeffAtInf_def [Zero R] (L : LaurentSeries R) (n : ℤ) :
    coeffAtInf L n = L.coeff (-n) := by rfl
private lemma ext_coeffAtInf [Zero R] {L₁ L₂ : LaurentSeries R}
    (h : ∀ n : ℤ, coeffAtInf L₁ n = coeffAtInf L₂ n) : L₁ = L₂ := by
  ext k; simpa [coeffAtInf_def] using h (-k)
@[simp] private lemma coeffAtInf_zero [Zero R] (n : ℤ) :
    coeffAtInf (0 : LaurentSeries R) n = 0 := rfl
@[simp] private lemma coeffAtInf_single [Zero R] (k : ℤ) (r : R) (n : ℤ) :
    coeffAtInf (single k r : LaurentSeries R) n = if n = -k then r else 0 := by
  classical simp only [coeffAtInf_def, coeff_single, neg_eq_iff_eq_neg]
private lemma coeffAtInf_C [NonAssocSemiring R] (c : R) (n : ℤ) :
    coeffAtInf (HahnSeries.C c : LaurentSeries R) n = if n = 0 then c else 0 := by
  classical simp [coeffAtInf_def, HahnSeries.C_apply, coeff_single]
@[simp] lemma coeffAtInf_add [AddCommMonoid R] (L₁ L₂ : LaurentSeries R) (n : ℤ) :
    coeffAtInf (L₁ + L₂) n = coeffAtInf L₁ n + coeffAtInf L₂ n := by rfl
@[simp] lemma coeffAtInf_sub [AddCommGroup R] (L₁ L₂ : LaurentSeries R) (n : ℤ) :
    coeffAtInf (L₁ - L₂) n = coeffAtInf L₁ n - coeffAtInf L₂ n := by rfl
@[simp] lemma coeffAtInf_smul {S : Type*} [Zero S] [Zero R] [SMulWithZero S R] (c : S)
    (L : LaurentSeries R) (n : ℤ) : coeffAtInf (c • L) n = c • coeffAtInf L n := by rfl
@[simp] private lemma coeffAtInf_sum {ι : Type*} [AddCommMonoid R] (s : Finset ι)
    (f : ι → LaurentSeries R) (n : ℤ) :
    coeffAtInf (∑ i ∈ s, f i) n = ∑ i ∈ s, coeffAtInf (f i) n := by
  simp [coeffAtInf_def]
private lemma coeffAtInf_C_mul [NonAssocSemiring R] (c : R) (L : LaurentSeries R) (n : ℤ) :
    coeffAtInf (HahnSeries.C c * L) n = c * coeffAtInf L n := by
  simp [coeffAtInf_def, HahnSeries.C_apply, coeff_single_zero_mul]
private lemma laurentVar_pow [Semiring R] (d : ℕ) :
    (laurentVar : LaurentSeries R) ^ d = single (-(d : ℤ)) 1 := by
  rw [laurentVar_def, single_pow, one_pow, nsmul_eq_mul, mul_neg, mul_one]
private lemma laurentVar_inv_eq [Field K] : (laurentVar : LaurentSeries K)⁻¹ = single 1 1 := by
  rw [laurentVar_def, inv_single, neg_neg, inv_one]
private lemma laurentVar_inv_pow [Field K] (d : ℕ) :
    ((laurentVar : LaurentSeries K)⁻¹) ^ d = single (d : ℤ) 1 := by
  rw [laurentVar_inv_eq, single_pow, one_pow, nsmul_eq_mul, mul_one]
@[simp] private lemma laurentVar_ne_zero [Field K] : (laurentVar : LaurentSeries K) ≠ 0 :=
  single_ne_zero one_ne_zero
@[simp] private lemma coeffAtInf_laurentVar [Zero R] [One R] (n : ℤ) :
    coeffAtInf (laurentVar : LaurentSeries R) n = if n = 1 then 1 else 0 := by
  rw [laurentVar_def, coeffAtInf_single, neg_neg]
@[simp] private lemma coeffAtInf_laurentVar_inv [Field K] (n : ℤ) :
    coeffAtInf ((laurentVar : LaurentSeries K)⁻¹) n = if n = -1 then 1 else 0 := by
  rw [laurentVar_inv_eq, coeffAtInf_single]
@[simp] private lemma coeffAtInf_laurentVar_pow [Semiring R] (d : ℕ) (n : ℤ) :
    coeffAtInf ((laurentVar : LaurentSeries R) ^ d) n = if n = d then 1 else 0 := by
  rw [laurentVar_pow, coeffAtInf_single, neg_neg]
private lemma coeffAtInf_laurentVar_inv_pow [Field K] (d : ℕ) (n : ℤ) :
    coeffAtInf (((laurentVar : LaurentSeries K)⁻¹) ^ d) n = if n = -(d : ℤ) then 1 else 0 := by
  rw [laurentVar_inv_pow, coeffAtInf_single]

/-- The degree in $t$ at infinity `-L.order` of a formal Laurent series $L \in R((1/t))$. -/
noncomputable def degAtInf [Zero R] (L : LaurentSeries R) : ℤ :=
  -L.order

private lemma degAtInf_def [Zero R] (L : LaurentSeries R) : degAtInf L = -L.order := rfl
@[simp] private lemma degAtInf_zero [Zero R] : degAtInf (0 : LaurentSeries R) = 0 := by
  simp [degAtInf_def]
@[simp] private lemma degAtInf_single [Zero R] {k : ℤ} {r : R} (hr : r ≠ 0) :
    degAtInf (single k r : LaurentSeries R) = -k := by
  simp [degAtInf_def, order_single hr]
private lemma degAtInf_C [NonAssocSemiring R] (c : R) :
    degAtInf (HahnSeries.C c : LaurentSeries R) = 0 := by
  rw [degAtInf_def, order_C, neg_zero]
@[simp] private lemma degAtInf_laurentVar [Zero R] [One R] [NeZero (1 : R)] :
    degAtInf (laurentVar : LaurentSeries R) = 1 := by
  simp [laurentVar_def, one_ne_zero (α := R)]
private lemma coeffAtInf_degAtInf_eq_leadingCoeff [Zero R] (L : LaurentSeries R) :
    coeffAtInf L (degAtInf L) = L.leadingCoeff := by
  rw [coeffAtInf_def, degAtInf_def, neg_neg, leadingCoeff_eq]
@[simp] private lemma coeffAtInf_degAtInf_eq_zero_iff [Zero R] (L : LaurentSeries R) :
    coeffAtInf L (degAtInf L) = 0 ↔ L = 0 := by
  rw [coeffAtInf_degAtInf_eq_leadingCoeff, HahnSeries.leadingCoeff_eq_zero]
private lemma coeffAtInf_degAtInf_ne_zero [Zero R] {L : LaurentSeries R} (hL : L ≠ 0) :
    coeffAtInf L (degAtInf L) ≠ 0 :=
  (coeffAtInf_degAtInf_eq_zero_iff L).not.mpr hL
private lemma ne_zero_of_degAtInf_ne_zero [Zero R] {L : LaurentSeries R} (h : degAtInf L ≠ 0) :
    L ≠ 0 := by
  rintro rfl; exact h degAtInf_zero

lemma coeffAtInf_eq_zero_of_degAtInf_lt [Zero R] {L : LaurentSeries R} {n : ℤ}
    (hn : degAtInf L < n) : coeffAtInf L n = 0 := by
  apply coeff_eq_zero_of_lt_order; rw [degAtInf_def] at hn; lia
private lemma le_degAtInf_of_coeffAtInf_ne_zero [Zero R] {L : LaurentSeries R} {n : ℤ}
    (h : coeffAtInf L n ≠ 0) : n ≤ degAtInf L := by
  have hord := order_le_of_coeff_ne_zero h; rw [degAtInf_def]; lia
private lemma degAtInf_eq_of_coeffAtInf_ne_zero [Zero R] {L : LaurentSeries R} {D : ℤ}
    (hD : coeffAtInf L D ≠ 0) (hgt : ∀ n : ℤ, D < n → coeffAtInf L n = 0) : degAtInf L = D := by
  have hL : L ≠ 0 := ne_zero_of_coeff_ne_zero hD
  refine le_antisymm ?_ (le_degAtInf_of_coeffAtInf_ne_zero hD)
  by_contra! hlt
  exact coeffAtInf_degAtInf_ne_zero hL (hgt (degAtInf L) hlt)
private lemma degAtInf_eq_of_ne_zero_iff [Zero R] {L : LaurentSeries R} {D : ℤ} (hD : D ≠ 0) :
    degAtInf L = D ↔ coeffAtInf L D ≠ 0 ∧ ∀ n : ℤ, D < n → coeffAtInf L n = 0 := by
  constructor
  · intro h
    have hL : L ≠ 0 := ne_zero_of_degAtInf_ne_zero (h ▸ hD)
    exact h ▸ ⟨coeffAtInf_degAtInf_ne_zero hL, fun _ hn ↦ coeffAtInf_eq_zero_of_degAtInf_lt hn⟩
  · exact fun ⟨hc, hgt⟩ ↦ degAtInf_eq_of_coeffAtInf_ne_zero hc hgt

@[simp] lemma degAtInf_mul [Semiring R] [NoZeroDivisors R] {L₁ L₂ : LaurentSeries R}
    (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) : degAtInf (L₁ * L₂) = degAtInf L₁ + degAtInf L₂ := by
  simp [degAtInf_def, order_mul h₁ h₂, add_comm]
@[simp] lemma degAtInf_pow [Semiring R] [NoZeroDivisors R] (L : LaurentSeries R) (n : ℕ) :
    degAtInf (L ^ n) = n * degAtInf L := by
  simp [degAtInf_def, order_pow]
private lemma coeffAtInf_pow_degAtInf [Semiring R] [NoZeroDivisors R] (L : LaurentSeries R)
    (n : ℕ) : coeffAtInf (L ^ n) (n * degAtInf L) = (coeffAtInf L (degAtInf L)) ^ n := by
  rw [← degAtInf_pow, coeffAtInf_degAtInf_eq_leadingCoeff, coeffAtInf_degAtInf_eq_leadingCoeff]
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, HahnSeries.leadingCoeff_mul, ih]
@[simp] private lemma degAtInf_smul [Semiring R] [NoZeroDivisors R] {c : R} (hc : c ≠ 0)
    (L : LaurentSeries R) : degAtInf (c • L) = degAtInf L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · rw [← HahnSeries.C_mul_eq_smul, degAtInf_mul (by simp [hc]) hL, degAtInf_C, zero_add]
private lemma degAtInf_add_eq_left [AddCommMonoid R] {L₁ L₂ : LaurentSeries R}
    (h₁ : L₁ ≠ 0) (hlt : degAtInf L₂ < degAtInf L₁) : degAtInf (L₁ + L₂) = degAtInf L₁ := by
  refine degAtInf_eq_of_coeffAtInf_ne_zero ?_ fun n hn ↦ ?_
  · rw [coeffAtInf_add, coeffAtInf_eq_zero_of_degAtInf_lt hlt, add_zero]
    exact coeffAtInf_degAtInf_ne_zero h₁
  · rw [coeffAtInf_add, coeffAtInf_eq_zero_of_degAtInf_lt hn,
      coeffAtInf_eq_zero_of_degAtInf_lt (hlt.trans hn), add_zero]
private lemma algebraMap_laurentSeries_apply [CommSemiring R] (c : R) :
    algebraMap R (LaurentSeries R) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]; rfl

/-- Evaluation `f(L(t))` of a polynomial $f \in R[X]$ at $L \in R((1/t))$. -/
noncomputable def evalAtInf [CommSemiring R] (f : R[X]) (L : LaurentSeries R) : LaurentSeries R :=
  Polynomial.aeval L f

lemma evalAtInf_def [CommSemiring R] (f : R[X]) (L : LaurentSeries R) :
    evalAtInf f L = Polynomial.aeval L f := by rfl
@[simp] private lemma evalAtInf_zero [CommSemiring R] (L : LaurentSeries R) :
    evalAtInf (0 : R[X]) L = 0 := map_zero _
@[simp] private lemma evalAtInf_one [CommSemiring R] (L : LaurentSeries R) :
    evalAtInf (1 : R[X]) L = 1 := map_one _
@[simp] lemma evalAtInf_C [CommSemiring R] (c : R) (L : LaurentSeries R) :
    evalAtInf (Polynomial.C c) L = HahnSeries.C c := by
  rw [evalAtInf_def, Polynomial.aeval_C, algebraMap_laurentSeries_apply]
@[simp] lemma evalAtInf_X [CommSemiring R] (L : LaurentSeries R) :
    evalAtInf Polynomial.X L = L := Polynomial.aeval_X L
@[simp] lemma evalAtInf_add [CommSemiring R] (f g : R[X]) (L : LaurentSeries R) :
    evalAtInf (f + g) L = evalAtInf f L + evalAtInf g L := map_add _ f g
@[simp] private lemma evalAtInf_neg [CommRing R] (f : R[X]) (L : LaurentSeries R) :
    evalAtInf (-f) L = -evalAtInf f L := map_neg _ f
@[simp] lemma evalAtInf_sub [CommRing R] (f g : R[X]) (L : LaurentSeries R) :
    evalAtInf (f - g) L = evalAtInf f L - evalAtInf g L := map_sub _ f g
@[simp] lemma evalAtInf_mul [CommSemiring R] (f g : R[X]) (L : LaurentSeries R) :
    evalAtInf (f * g) L = evalAtInf f L * evalAtInf g L := map_mul _ f g
@[simp] lemma evalAtInf_pow [CommSemiring R] (f : R[X]) (n : ℕ) (L : LaurentSeries R) :
    evalAtInf (f ^ n) L = (evalAtInf f L) ^ n := map_pow _ f n
@[simp] lemma evalAtInf_comp [CommSemiring R] (f g : R[X]) (L : LaurentSeries R) :
    evalAtInf (f.comp g) L = evalAtInf f (evalAtInf g L) := by
  simp only [evalAtInf_def, Polynomial.aeval_def, Polynomial.eval₂_comp]

private lemma evalAtInf_eq_sum_range [CommSemiring R] (f : R[X]) (L : LaurentSeries R) :
    evalAtInf f L = ∑ i ∈ Finset.range (f.natDegree + 1), HahnSeries.C (f.coeff i) * L ^ i := by
  rw [evalAtInf_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  simp only [algebraMap_laurentSeries_apply]

private lemma coeffAtInf_evalAtInf_eq_zero_of_lt [CommRing R] [IsDomain R] (f : R[X])
    {L : LaurentSeries R} (hL : 0 < degAtInf L) {n : ℤ}
    (hn : f.natDegree * degAtInf L < n) : coeffAtInf (evalAtInf f L) n = 0 := by
  rw [evalAtInf_eq_sum_range, coeffAtInf_sum]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [coeffAtInf_C_mul]
  have hi' : (i : ℤ) ≤ f.natDegree := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hlt : degAtInf (L ^ i) < n := by
    rw [degAtInf_pow]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hi' hL.le) hn
  rw [coeffAtInf_eq_zero_of_degAtInf_lt hlt, mul_zero]

lemma coeffAtInf_evalAtInf_top [CommRing R] [IsDomain R] (f : R[X])
    {L : LaurentSeries R} (hL : 0 < degAtInf L) :
    coeffAtInf (evalAtInf f L) (f.natDegree * degAtInf L) =
      f.leadingCoeff * (coeffAtInf L (degAtInf L)) ^ f.natDegree := by
  rw [evalAtInf_eq_sum_range, coeffAtInf_sum, Finset.sum_range_succ, add_comm,
    coeffAtInf_C_mul, Polynomial.coeff_natDegree, coeffAtInf_pow_degAtInf]
  suffices h0 : ∑ i ∈ Finset.range f.natDegree, coeffAtInf (HahnSeries.C (f.coeff i) * L ^ i)
      (f.natDegree * degAtInf L) = 0 by rw [h0, add_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [coeffAtInf_C_mul]
  have hi' : (i : ℤ) < f.natDegree := by exact_mod_cast Finset.mem_range.mp hi
  have hlt : degAtInf (L ^ i) < f.natDegree * degAtInf L := by
    rw [degAtInf_pow]; exact mul_lt_mul_of_pos_right hi' hL
  rw [coeffAtInf_eq_zero_of_degAtInf_lt hlt, mul_zero]
private lemma evalAtInf_ne_zero_of_degAtInf_pos [CommRing R] [IsDomain R] {f : R[X]} (hf : f ≠ 0)
    {L : LaurentSeries R} (hL : 0 < degAtInf L) : evalAtInf f L ≠ 0 := by
  have hL0 : L ≠ 0 := ne_zero_of_degAtInf_ne_zero hL.ne'
  refine ne_zero_of_coeff_ne_zero (g := -(f.natDegree * degAtInf L)) ?_
  change coeffAtInf (evalAtInf f L) (f.natDegree * degAtInf L) ≠ 0
  rw [coeffAtInf_evalAtInf_top f hL]
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
    (pow_ne_zero _ (coeffAtInf_degAtInf_ne_zero hL0))
@[simp] lemma degAtInf_evalAtInf [CommRing R] [IsDomain R] (f : R[X])
    {L : LaurentSeries R} (hL : 0 < degAtInf L) :
    degAtInf (evalAtInf f L) = f.natDegree * degAtInf L := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hL0 : L ≠ 0 := ne_zero_of_degAtInf_ne_zero hL.ne'
    refine degAtInf_eq_of_coeffAtInf_ne_zero ?_
      fun _ hn ↦ coeffAtInf_evalAtInf_eq_zero_of_lt f hL hn
    rw [coeffAtInf_evalAtInf_top f hL]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
      (pow_ne_zero _ (coeffAtInf_degAtInf_ne_zero hL0))
lemma evalAtInf_injective [CommRing R] [IsDomain R] {L : LaurentSeries R}
    (hL : 0 < degAtInf L) : Function.Injective (fun f : R[X] ↦ evalAtInf f L) := by
  intro f g hfg
  dsimp only at hfg
  by_contra hne
  have hsub : evalAtInf (f - g) L = 0 := by rw [evalAtInf_sub, hfg, sub_self]
  exact evalAtInf_ne_zero_of_degAtInf_pos (sub_ne_zero.mpr hne) hL hsub

private lemma eq_zero_of_coeffAtInf_evalAtInf_nonneg_eq_zero [CommRing R] [IsDomain R] {f : R[X]}
    {L : LaurentSeries R} (hL : degAtInf L = 1)
    (hzero : ∀ k : ℤ, 0 ≤ k → coeffAtInf (evalAtInf f L) k = 0) : f = 0 := by
  by_contra hf
  have hpos : 0 < degAtInf L := by rw [hL]; exact zero_lt_one
  have hL0 : L ≠ 0 := ne_zero_of_degAtInf_ne_zero hpos.ne'
  have htop := coeffAtInf_evalAtInf_top f hpos
  rw [hL, mul_one, hzero f.natDegree (Nat.cast_nonneg _)] at htop
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)
    (pow_ne_zero _ (hL ▸ coeffAtInf_degAtInf_ne_zero hL0)) htop.symm

end LaurentAtInfinity

section MonomialSubstitution

variable {R K : Type*}

private def mulOrderEmb {d : ℕ} (hd : d ≠ 0) : ℤ ↪o ℤ where
  toFun k := (d : ℤ) * k
  inj' := mul_right_injective₀ (by positivity)
  map_rel_iff' := mul_le_mul_iff_right₀ (by positivity)

private noncomputable def expandAtInfAlgHom [CommSemiring R] {d : ℕ} (hd : d ≠ 0) :
    LaurentSeries R →ₐ[R] LaurentSeries R :=
  let f : ℤ →+ ℤ := AddMonoidHom.mulLeft (d : ℤ)
  have hfi : Function.Injective f := mul_right_injective₀ (by positivity)
  have hf : ∀ g g' : ℤ, f g ≤ f g' ↔ g ≤ g' := fun _ _ ↦ mul_le_mul_iff_right₀ (by positivity)
  { HahnSeries.embDomainRingHom f hfi hf with
    commutes' := fun r ↦ by
      change HahnSeries.embDomainRingHom f hfi hf (algebraMap R (LaurentSeries R) r) = _
      rw [algebraMap_laurentSeries_apply]
      exact HahnSeries.embDomainRingHom_C }

/-- Monomial expansion $L(t^d)$ in `LaurentSeries R` (returning $0$ when $d = 0$). -/
noncomputable def expandAtInf [CommSemiring R] (d : ℕ) (L : LaurentSeries R) : LaurentSeries R :=
  if hd : d ≠ 0 then expandAtInfAlgHom hd L else 0

private lemma expandAtInf_def [CommSemiring R] (d : ℕ) (L : LaurentSeries R) :
    expandAtInf d L = if hd : d ≠ 0 then expandAtInfAlgHom hd L else 0 := rfl
@[simp] private lemma expandAtInf_zero_left [CommSemiring R] (L : LaurentSeries R) :
    expandAtInf 0 L = 0 := by
  simp only [expandAtInf_def, ne_eq, not_true_eq_false, ↓reduceDIte]
@[simp] private lemma expandAtInfAlgHom_apply [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) : expandAtInfAlgHom hd L = expandAtInf d L := by
  simp [expandAtInf_def, hd]
private lemma expandAtInf_eq_embDomain [CommSemiring R] {d : ℕ} (hd : d ≠ 0) (L : LaurentSeries R) :
    expandAtInf d L = embDomain (mulOrderEmb hd) L := by
  rw [← expandAtInfAlgHom_apply hd]; rfl
@[simp] private lemma coeff_expandAtInf_mul [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) (k : ℤ) : (expandAtInf d L).coeff ((d : ℤ) * k) = L.coeff k := by
  rw [expandAtInf_eq_embDomain hd]
  exact embDomain_coeff (f := mulOrderEmb hd) (x := L) (a := k)
private lemma coeff_expandAtInf_of_not_dvd [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) {m : ℤ} (hm : ¬ (d : ℤ) ∣ m) : (expandAtInf d L).coeff m = 0 := by
  rw [expandAtInf_eq_embDomain hd]
  exact embDomain_of_notMem_range fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩
@[simp] private lemma coeffAtInf_expandAtInf_mul [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) (n : ℤ) :
    coeffAtInf (expandAtInf d L) ((d : ℤ) * n) = coeffAtInf L n := by
  rw [coeffAtInf_def, ← mul_neg, coeff_expandAtInf_mul hd, coeffAtInf_def]
private lemma coeffAtInf_expandAtInf_of_not_dvd [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) {m : ℤ} (hm : ¬ (d : ℤ) ∣ m) :
    coeffAtInf (expandAtInf d L) m = 0 := by
  rw [coeffAtInf_def]; exact coeff_expandAtInf_of_not_dvd hd L (by rwa [dvd_neg])
@[simp] lemma expandAtInf_one [CommSemiring R] (L : LaurentSeries R) :
    expandAtInf 1 L = L := by
  ext k; simpa using coeff_expandAtInf_mul one_ne_zero L k
@[simp] private lemma expandAtInf_zero [CommSemiring R] (d : ℕ) :
    expandAtInf d (0 : LaurentSeries R) = 0 := by
  by_cases hd : d ≠ 0
  · rw [← expandAtInfAlgHom_apply hd, map_zero]
  · simp only [expandAtInf_def, hd, ↓reduceDIte]
@[simp] private lemma expandAtInf_single [CommSemiring R] {d : ℕ} (hd : d ≠ 0) (k : ℤ) (r : R) :
    expandAtInf d (single k r : LaurentSeries R) = single ((d : ℤ) * k) r := by
  rw [expandAtInf_eq_embDomain hd]; exact embDomain_single
@[simp] private lemma expandAtInf_laurentVar [CommSemiring R] {d : ℕ} (hd : d ≠ 0) :
    expandAtInf d (laurentVar : LaurentSeries R) = laurentVar ^ d := by
  rw [laurentVar_pow, laurentVar_def, expandAtInf_single hd, mul_neg_one]
@[simp] private lemma expandAtInf_laurentVar_inv [Field K] {d : ℕ} (hd : d ≠ 0) :
    expandAtInf d ((laurentVar : LaurentSeries K)⁻¹) = (laurentVar⁻¹) ^ d := by
  rw [laurentVar_inv_pow, laurentVar_inv_eq, expandAtInf_single hd, mul_one]
@[simp] private lemma expandAtInf_add [CommSemiring R] (d : ℕ) (L₁ L₂ : LaurentSeries R) :
    expandAtInf d (L₁ + L₂) = expandAtInf d L₁ + expandAtInf d L₂ := by
  by_cases hd : d ≠ 0
  · simp only [← expandAtInfAlgHom_apply hd, map_add]
  · simp only [expandAtInf_def, hd, ↓reduceDIte, add_zero]
@[simp] private lemma expandAtInf_sub [CommRing R] (d : ℕ) (L₁ L₂ : LaurentSeries R) :
    expandAtInf d (L₁ - L₂) = expandAtInf d L₁ - expandAtInf d L₂ := by
  by_cases hd : d ≠ 0
  · simp only [← expandAtInfAlgHom_apply hd, map_sub]
  · simp only [expandAtInf_def, hd, ↓reduceDIte, sub_self]
@[simp] private lemma expandAtInf_mul [CommSemiring R] (d : ℕ) (L₁ L₂ : LaurentSeries R) :
    expandAtInf d (L₁ * L₂) = expandAtInf d L₁ * expandAtInf d L₂ := by
  by_cases hd : d ≠ 0
  · simp only [← expandAtInfAlgHom_apply hd, map_mul]
  · simp only [expandAtInf_def, hd, ↓reduceDIte, mul_zero]
@[simp] private lemma expandAtInf_smul [CommSemiring R] (d : ℕ) (c : R) (L : LaurentSeries R) :
    expandAtInf d (c • L) = c • expandAtInf d L := by
  by_cases hd : d ≠ 0
  · rw [← HahnSeries.C_mul_eq_smul, expandAtInf_mul, HahnSeries.C_apply,
      expandAtInf_single hd, mul_zero, ← HahnSeries.C_apply, HahnSeries.C_mul_eq_smul]
  · simp only [expandAtInf_def, hd, ↓reduceDIte, smul_zero]

private lemma expandAtInf_comp [CommSemiring R] (d₁ d₂ : ℕ) (L : LaurentSeries R) :
    expandAtInf d₂ (expandAtInf d₁ L) = expandAtInf (d₁ * d₂) L := by
  by_cases hd₁ : d₁ = 0
  · subst hd₁; simp
  by_cases hd₂ : d₂ = 0
  · subst hd₂; simp
  have hd : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  ext n
  by_cases hdvd : ((d₁ * d₂ : ℕ) : ℤ) ∣ n
  · rcases hdvd with ⟨k, rfl⟩
    have h1 : (d₂ : ℤ) * ((d₁ : ℤ) * k) = ((d₁ * d₂ : ℕ) : ℤ) * k := by push_cast; ring
    rw [coeff_expandAtInf_mul hd L k, ← h1, coeff_expandAtInf_mul hd₂, coeff_expandAtInf_mul hd₁]
  · rw [coeff_expandAtInf_of_not_dvd hd L hdvd]
    by_cases hdvd₂ : (d₂ : ℤ) ∣ n
    · rcases hdvd₂ with ⟨q, rfl⟩
      rw [coeff_expandAtInf_mul hd₂]
      exact coeff_expandAtInf_of_not_dvd hd₁ _ fun ⟨k, hk⟩ ↦
        hdvd ⟨k, by rw [hk]; push_cast; ring⟩
    · exact coeff_expandAtInf_of_not_dvd hd₂ _ hdvd₂

private lemma expandAtInf_evalAtInf [CommSemiring R] {d : ℕ} (hd : d ≠ 0) (f : R[X])
    (L : LaurentSeries R) :
    expandAtInf d (evalAtInf f L) = evalAtInf f (expandAtInf d L) := by
  simpa [evalAtInf_def] using (Polynomial.aeval_algHom_apply (expandAtInfAlgHom hd) L f).symm

private lemma expandAtInf_injective [CommSemiring R] {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (expandAtInf (R := R) d) := fun _ _ h ↦
  ext_coeffAtInf fun n ↦ by
    simpa [coeffAtInf_expandAtInf_mul hd] using congr_arg (fun L ↦ coeffAtInf L ((d : ℤ) * n)) h

@[simp] private lemma degAtInf_expandAtInf [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries R) : degAtInf (expandAtInf d L) = d * degAtInf L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · refine degAtInf_eq_of_coeffAtInf_ne_zero ?_ fun n hn ↦ ?_
    · rw [coeffAtInf_expandAtInf_mul hd]; exact coeffAtInf_degAtInf_ne_zero hL
    · by_cases hdvd : (d : ℤ) ∣ n
      · rcases hdvd with ⟨k, rfl⟩
        rw [coeffAtInf_expandAtInf_mul hd]
        exact coeffAtInf_eq_zero_of_degAtInf_lt (lt_of_mul_lt_mul_left hn (by positivity))
      · exact coeffAtInf_expandAtInf_of_not_dvd hd L hdvd

/-- Rescaling $L(c t)$ of a formal Laurent series $L \in K((1/t))$ over a field $K$. -/
noncomputable def rescaleAtInf [Field K] (c : K) (L : LaurentSeries K) : LaurentSeries K where
  coeff k := c ^ (-k) * L.coeff k
  isPWO_support' := L.isPWO_support.mono fun _ hk ↦ right_ne_zero_of_mul hk

@[simp] private lemma coeff_rescaleAtInf [Field K] (c : K) (L : LaurentSeries K) (k : ℤ) :
    (rescaleAtInf c L).coeff k = c ^ (-k) * L.coeff k := rfl
@[simp] lemma coeffAtInf_rescaleAtInf [Field K] (c : K) (L : LaurentSeries K) (n : ℤ) :
    coeffAtInf (rescaleAtInf c L) n = c ^ n * coeffAtInf L n := by simp [coeffAtInf_def]
@[simp] lemma rescaleAtInf_one [Field K] (L : LaurentSeries K) :
    rescaleAtInf 1 L = L := by ext k; simp
@[simp] private lemma rescaleAtInf_zero [Field K] (c : K) :
    rescaleAtInf c (0 : LaurentSeries K) = 0 := by ext k; simp
@[simp] private lemma rescaleAtInf_one_series [Field K] (c : K) :
    rescaleAtInf c (1 : LaurentSeries K) = 1 := by
  ext k; classical simp only [coeff_rescaleAtInf, HahnSeries.coeff_one]
  split_ifs with hk <;> simp [hk]
@[simp] private lemma rescaleAtInf_single [Field K] (c : K) (k : ℤ) (r : K) :
    rescaleAtInf c (single k r) = single k (c ^ (-k) * r) := by
  ext n; classical simp only [coeff_rescaleAtInf, coeff_single]
  split_ifs with hn <;> simp [hn]
private lemma rescaleAtInf_C [Field K] (c a : K) :
    rescaleAtInf c (HahnSeries.C a) = HahnSeries.C a := by simp [HahnSeries.C_apply]
@[simp] private lemma rescaleAtInf_laurentVar [Field K] (c : K) :
    rescaleAtInf c (laurentVar : LaurentSeries K) = c • laurentVar := by
  ext n; classical simp only [coeff_rescaleAtInf, laurentVar_def, coeff_single,
    HahnSeries.coeff_smul, smul_eq_mul]
  split_ifs with hn <;> simp [hn]
@[simp] private lemma rescaleAtInf_laurentVar_inv [Field K] (c : K) :
    rescaleAtInf c ((laurentVar : LaurentSeries K)⁻¹) = c⁻¹ • laurentVar⁻¹ := by
  ext n; classical simp only [coeff_rescaleAtInf, laurentVar_inv_eq, coeff_single,
    HahnSeries.coeff_smul, smul_eq_mul]
  split_ifs with hn <;> simp [hn]
@[simp] private lemma rescaleAtInf_add [Field K] (c : K) (L₁ L₂ : LaurentSeries K) :
    rescaleAtInf c (L₁ + L₂) = rescaleAtInf c L₁ + rescaleAtInf c L₂ := by ext k; simp [mul_add]
@[simp] private lemma rescaleAtInf_sub [Field K] (c : K) (L₁ L₂ : LaurentSeries K) :
    rescaleAtInf c (L₁ - L₂) = rescaleAtInf c L₁ - rescaleAtInf c L₂ := by ext k; simp [mul_sub]
@[simp] private lemma rescaleAtInf_smul [Field K] (c a : K) (L : LaurentSeries K) :
    rescaleAtInf c (a • L) = a • rescaleAtInf c L := by ext k; simp [mul_left_comm]
@[simp] lemma rescaleAtInf_comp [Field K] (c₁ c₂ : K) (L : LaurentSeries K) :
    rescaleAtInf c₂ (rescaleAtInf c₁ L) = rescaleAtInf (c₁ * c₂) L := by
  ext k; simp [mul_zpow, mul_assoc]
private lemma rescaleAtInf_mul [Field K] {c : K} (hc : c ≠ 0) (L₁ L₂ : LaurentSeries K) :
    rescaleAtInf c (L₁ * L₂) = rescaleAtInf c L₁ * rescaleAtInf c L₂ := by
  ext k
  rw [coeff_rescaleAtInf, HahnSeries.coeff_mul, HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun ij hij ↦ ?_
  · ext ij; simp [Finset.mem_antidiagonal, HahnSeries.mem_support, zpow_ne_zero _ hc]
  · have hsum : ij.1 + ij.2 = k := (Finset.mem_antidiagonal.mp hij).2.2
    rw [coeff_rescaleAtInf, coeff_rescaleAtInf, ← hsum, neg_add, zpow_add₀ hc]; ring
/-- $K$-algebra endomorphism $L(t) \mapsto L(c t)$ on `LaurentSeries K` for $c \ne 0$. -/
noncomputable def rescaleAtInfAlgHom [Field K] {c : K} (hc : c ≠ 0) :
    LaurentSeries K →ₐ[K] LaurentSeries K where
  toFun := rescaleAtInf c
  map_one' := rescaleAtInf_one_series c
  map_mul' := rescaleAtInf_mul hc
  map_zero' := rescaleAtInf_zero c
  map_add' := rescaleAtInf_add c
  commutes' _ := by rw [algebraMap_laurentSeries_apply, rescaleAtInf_C]
@[simp] lemma rescaleAtInfAlgHom_apply [Field K] {c : K} (hc : c ≠ 0)
    (L : LaurentSeries K) : rescaleAtInfAlgHom hc L = rescaleAtInf c L := by rfl
@[simp] private lemma rescaleAtInf_pow [Field K] {c : K} (hc : c ≠ 0) (L : LaurentSeries K)
    (n : ℕ) : rescaleAtInf c (L ^ n) = (rescaleAtInf c L) ^ n :=
  map_pow (rescaleAtInfAlgHom hc) L n
lemma rescaleAtInf_evalAtInf [Field K] {c : K} (hc : c ≠ 0) (f : K[X])
    (L : LaurentSeries K) :
    rescaleAtInf c (evalAtInf f L) = evalAtInf f (rescaleAtInf c L) := by
  simpa [evalAtInf_def] using (Polynomial.aeval_algHom_apply (rescaleAtInfAlgHom hc) L f).symm
private lemma rescaleAtInf_expandAtInf [Field K] (c : K) (d : ℕ) (L : LaurentSeries K) :
    rescaleAtInf c (expandAtInf d L) = expandAtInf d (rescaleAtInf (c ^ d) L) := by
  by_cases hd : d = 0
  · subst hd; simp
  ext n
  by_cases hdvd : (d : ℤ) ∣ n
  · rcases hdvd with ⟨k, rfl⟩
    rw [coeff_rescaleAtInf, coeff_expandAtInf_mul hd, coeff_expandAtInf_mul hd,
      coeff_rescaleAtInf, ← zpow_natCast, ← zpow_mul, ← mul_neg]
  · rw [coeff_rescaleAtInf, coeff_expandAtInf_of_not_dvd hd L hdvd, mul_zero,
      coeff_expandAtInf_of_not_dvd hd _ hdvd]
private lemma rescaleAtInf_injective [Field K] {c : K} (hc : c ≠ 0) :
    Function.Injective (rescaleAtInf c) := fun _ _ h ↦ by
  have hinv := congr_arg (rescaleAtInf c⁻¹) h
  simpa [rescaleAtInf_comp, mul_inv_cancel₀ hc] using hinv
@[simp] lemma degAtInf_rescaleAtInf [Field K] {c : K} (hc : c ≠ 0) (L : LaurentSeries K) :
    degAtInf (rescaleAtInf c L) = degAtInf L := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · refine degAtInf_eq_of_coeffAtInf_ne_zero ?_ fun n hn ↦ ?_
    · rw [coeffAtInf_rescaleAtInf]
      exact mul_ne_zero (zpow_ne_zero _ hc) (coeffAtInf_degAtInf_ne_zero hL)
    · rw [coeffAtInf_rescaleAtInf, coeffAtInf_eq_zero_of_degAtInf_lt hn, mul_zero]

/-- Monomial substitution $L(c t^d) = \mathrm{expandAtInf}\,d\,(\mathrm{rescaleAtInf}\,c\,L)$ in
`LaurentSeries K`. -/
noncomputable def substPow [Field K] (c : K) (d : ℕ) (L : LaurentSeries K) : LaurentSeries K :=
  expandAtInf d (rescaleAtInf c L)

lemma substPow_def [Field K] (c : K) (d : ℕ) (L : LaurentSeries K) :
    substPow c d L = expandAtInf d (rescaleAtInf c L) := by rfl
@[simp] lemma substPow_one_left [Field K] (d : ℕ) (L : LaurentSeries K) :
    substPow 1 d L = expandAtInf d L := by simp [substPow_def]
private lemma coeffAtInf_substPow_mul [Field K] {d : ℕ} (hd : d ≠ 0) (c : K) (L : LaurentSeries K)
    (n : ℤ) : coeffAtInf (substPow c d L) ((d : ℤ) * n) = c ^ n * coeffAtInf L n := by
  rw [substPow_def, coeffAtInf_expandAtInf_mul hd, coeffAtInf_rescaleAtInf]
private lemma coeffAtInf_substPow_of_not_dvd [Field K] {d : ℕ} (hd : d ≠ 0) (c : K)
    (L : LaurentSeries K) {m : ℤ} (hm : ¬ (d : ℤ) ∣ m) : coeffAtInf (substPow c d L) m = 0 :=
  coeffAtInf_expandAtInf_of_not_dvd hd _ hm
private lemma substPow_sub [Field K] (c : K) (d : ℕ) (L₁ L₂ : LaurentSeries K) :
    substPow c d (L₁ - L₂) = substPow c d L₁ - substPow c d L₂ := by
  rw [substPow_def, rescaleAtInf_sub, expandAtInf_sub, substPow_def, substPow_def]
lemma substPow_evalAtInf [Field K] {c : K} (hc : c ≠ 0) {d : ℕ} (hd : d ≠ 0) (f : K[X])
    (L : LaurentSeries K) :
    substPow c d (evalAtInf f L) = evalAtInf f (substPow c d L) := by
  rw [substPow_def, rescaleAtInf_evalAtInf hc, expandAtInf_evalAtInf hd, substPow_def]
lemma substPow_comp [Field K] (c₁ c₂ : K) (d₁ d₂ : ℕ) (L : LaurentSeries K) :
    substPow c₂ d₂ (substPow c₁ d₁ L) = substPow (c₁ * c₂ ^ d₁) (d₁ * d₂) L := by
  rw [substPow_def, substPow_def, rescaleAtInf_expandAtInf, rescaleAtInf_comp, expandAtInf_comp,
    substPow_def]
private lemma substPow_injective [Field K] {c : K} (hc : c ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    Function.Injective (substPow c d) :=
  (expandAtInf_injective hd).comp (rescaleAtInf_injective hc)
@[simp] lemma degAtInf_substPow [Field K] {c : K} (hc : c ≠ 0) {d : ℕ} (hd : d ≠ 0)
    (L : LaurentSeries K) : degAtInf (substPow c d L) = d * degAtInf L := by
  rw [substPow_def, degAtInf_expandAtInf hd, degAtInf_rescaleAtInf hc]

end MonomialSubstitution

section MonicLocalConjugacyAndUniqueness

variable {R K : Type*}

/-- A formal Laurent series $\psi \in R((1/t))$ is a local conjugacy of $f \in R[X]$ if
$\deg f \ge 2$, $\psi \ne 0$, $\mathrm{degAtInf}(\psi) = 1$, and $\psi(t^{\deg f}) = f(\psi(t))$. -/
def IsLocalConj [CommSemiring R] (f : R[X]) (ψ : LaurentSeries R) : Prop :=
  2 ≤ f.natDegree ∧ ψ ≠ 0 ∧ degAtInf ψ = 1 ∧ expandAtInf f.natDegree ψ = evalAtInf f ψ

private lemma IsLocalConj.two_le_natDegree [CommSemiring R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) : 2 ≤ f.natDegree := h.1
private lemma IsLocalConj.ne_zero [CommSemiring R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) : ψ ≠ 0 := h.2.1
lemma IsLocalConj.degAtInf_eq_one [CommSemiring R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) : degAtInf ψ = 1 := h.2.2.1
lemma IsLocalConj.expandAtInf_eq [CommSemiring R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) : expandAtInf f.natDegree ψ = evalAtInf f ψ := h.2.2.2
private lemma IsLocalConj.coeffAtInf_one_ne_zero [CommSemiring R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) : coeffAtInf ψ 1 ≠ 0 :=
  ((degAtInf_eq_of_ne_zero_iff one_ne_zero).mp h.degAtInf_eq_one).1
private lemma IsLocalConj.leadingCoeff_mul_pow [CommRing R] [IsDomain R] {f : R[X]}
    {ψ : LaurentSeries R} (h : IsLocalConj f ψ) :
    f.leadingCoeff * (coeffAtInf ψ 1) ^ (f.natDegree - 1) = 1 := by
  have hd := h.two_le_natDegree
  have hpos : 0 < degAtInf ψ := by rw [h.degAtInf_eq_one]; exact zero_lt_one
  have heq := congr_arg (fun L ↦ coeffAtInf L (f.natDegree * degAtInf ψ)) h.expandAtInf_eq
  rw [coeffAtInf_evalAtInf_top f hpos, h.degAtInf_eq_one,
    coeffAtInf_expandAtInf_mul (by omega) ψ 1] at heq
  have hpow : f.leadingCoeff * (coeffAtInf ψ 1) ^ (f.natDegree - 1) * coeffAtInf ψ 1 =
      1 * coeffAtInf ψ 1 := by
    rw [one_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    exact heq.symm
  exact mul_right_cancel₀ h.coeffAtInf_one_ne_zero hpow
lemma IsLocalConj.polyIterate [CommRing R] [IsDomain R] {f : R[X]} {ψ : LaurentSeries R}
    (h : IsLocalConj f ψ) {n : ℕ} (hn : 1 ≤ n) : IsLocalConj (f.polyIterate n) ψ := by
  have hd := h.two_le_natDegree
  have hdeg : 2 ≤ (f.polyIterate n).natDegree := by
    rw [natDegree_polyIterate]; exact le_trans hd (Nat.le_self_pow (by omega) _)
  refine ⟨hdeg, h.ne_zero, h.degAtInf_eq_one, ?_⟩
  rw [natDegree_polyIterate]
  clear hdeg hn
  induction n with
  | zero => simp [polyIterate_zero]
  | succ n ih =>
    rw [pow_succ, ← expandAtInf_comp, ih, expandAtInf_evalAtInf (by omega),
      h.expandAtInf_eq, ← evalAtInf_comp, ← polyIterate_succ_right, polyIterate_succ]

private lemma IsLocalConj.rescaleAtInf [Field K] {f : K[X]} {ψ : LaurentSeries K}
    (h : IsLocalConj f ψ) {ζ : K} (hζ : ζ ^ (f.natDegree - 1) = 1) :
    IsLocalConj f (Bottcher.rescaleAtInf ζ ψ) := by
  have hd := h.two_le_natDegree
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have hζd : ζ ^ f.natDegree = ζ := by
    rw [show f.natDegree = f.natDegree - 1 + 1 by omega, pow_succ, hζ, one_mul]
  have hval : degAtInf (Bottcher.rescaleAtInf ζ ψ) = 1 := by
    rw [degAtInf_rescaleAtInf hζ0, h.degAtInf_eq_one]
  refine ⟨hd, ne_zero_of_degAtInf_ne_zero (hval ▸ one_ne_zero), hval, ?_⟩
  rw [← rescaleAtInf_evalAtInf hζ0, ← h.expandAtInf_eq, rescaleAtInf_expandAtInf, hζd]

private lemma IsLocalConj.linear_conj [Field K] {f g : K[X]} {ψ : LaurentSeries K}
    (hψ : IsLocalConj f ψ) {a b : K} (ha : a ≠ 0)
    (hfg : (Polynomial.C a * X + Polynomial.C b).comp f =
      g.comp (Polynomial.C a * X + Polynomial.C b)) :
    IsLocalConj g (a • ψ + HahnSeries.C b) := by
  have hdeg : f.natDegree = g.natDegree :=
    IsLinearlyConjugate.natDegree_eq (isLinearlyConjugate_iff_exists.mpr ⟨a, b, ha.isUnit, hfg⟩)
  have hd : 2 ≤ g.natDegree := hdeg ▸ hψ.two_le_natDegree
  have haψ : a • ψ ≠ 0 := smul_ne_zero ha hψ.ne_zero
  have hval : degAtInf (a • ψ + HahnSeries.C b) = 1 := by
    have h1 : degAtInf (a • ψ) = 1 := by rw [degAtInf_smul ha, hψ.degAtInf_eq_one]
    rw [degAtInf_add_eq_left haψ (by rw [degAtInf_C, h1]; exact zero_lt_one), h1]
  have hlin : evalAtInf (Polynomial.C a * X + Polynomial.C b) ψ = a • ψ + HahnSeries.C b := by
    rw [evalAtInf_add, evalAtInf_mul, evalAtInf_C, evalAtInf_X, evalAtInf_C,
      HahnSeries.C_mul_eq_smul]
  refine ⟨hd, ne_zero_of_degAtInf_ne_zero (hval ▸ one_ne_zero), hval, ?_⟩
  rw [← hlin, ← evalAtInf_comp, ← hfg, evalAtInf_comp, ← hψ.expandAtInf_eq, ← hdeg,
    ← expandAtInf_evalAtInf (by omega)]

private noncomputable def seriesOfPS [Semiring R] (P : PowerSeries R) : LaurentSeries R :=
  laurentVar * ofPowerSeries ℤ R P

private noncomputable def evalShifted [CommSemiring R] (g : R[X]) (P : PowerSeries R) :
    PowerSeries R :=
  ∑ i ∈ Finset.range (g.natDegree + 1),
    PowerSeries.C (g.coeff i) * PowerSeries.X ^ (g.natDegree - i) * P ^ i

private lemma coeff_seriesOfPS_sub_one [Semiring R] (P : PowerSeries R) (n : ℕ) :
    (seriesOfPS P).coeff ((n : ℤ) - 1) = P.coeff n := by
  rw [seriesOfPS, laurentVar_def, sub_eq_add_neg, coeff_single_mul_add, one_mul,
    coeff_coe_powerSeries]

private lemma coeff_seriesOfPS_of_lt [Semiring R] (P : PowerSeries R) {k : ℤ} (hk : k < -1) :
    (seriesOfPS P).coeff k = 0 := by
  have hlt : k + 1 < 0 := by lia
  rw [seriesOfPS, laurentVar_def, show k = (k + 1) + (-1) by ring, coeff_single_mul_add, one_mul,
    PowerSeries.coeff_coe]
  simp only [hlt, ↓reduceIte]

private lemma coeff_expandAtInf_ofPS_natCast [CommSemiring R] {d : ℕ} (hd : d ≠ 0)
    (P : PowerSeries R) (n : ℕ) :
    (expandAtInf d (ofPowerSeries ℤ R P)).coeff (n : ℤ) =
      if d ∣ n then P.coeff (n / d) else 0 := by
  by_cases h : d ∣ n
  · simp only [h, ↓reduceIte]
    rw [show (n : ℤ) = (d : ℤ) * ((n / d : ℕ) : ℤ) by exact_mod_cast (Nat.mul_div_cancel' h).symm,
      coeff_expandAtInf_mul hd, coeff_coe_powerSeries]
  · simp only [h, ↓reduceIte]
    exact coeff_expandAtInf_of_not_dvd hd _ (Int.ofNat_dvd.not.mpr h)

private lemma expandAtInf_seriesOfPS_eq_iff [CommSemiring R] {g : R[X]}
    (hg : g.natDegree ≠ 0) (P : PowerSeries R) :
    expandAtInf g.natDegree (seriesOfPS P) = evalAtInf g (seriesOfPS P) ↔
      ∀ n : ℕ, (evalShifted g P).coeff n =
        if g.natDegree ∣ n then P.coeff (n / g.natDegree) else 0 := by
  have hL : single (g.natDegree : ℤ) 1 * expandAtInf g.natDegree (seriesOfPS P) =
      expandAtInf g.natDegree (ofPowerSeries ℤ R P) := by
    rw [seriesOfPS, expandAtInf_mul, expandAtInf_laurentVar hg, laurentVar_pow, ← mul_assoc,
      single_mul_single, add_neg_cancel, mul_one, single_zero_one, one_mul]
  have hR : single (g.natDegree : ℤ) 1 * evalAtInf g (seriesOfPS P) =
      ofPowerSeries ℤ R (evalShifted g P) := by
    rw [evalAtInf_eq_sum_range, Finset.mul_sum, evalShifted, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : (g.natDegree : ℤ) + -(i : ℤ) = ((g.natDegree - i : ℕ) : ℤ) := by lia
    rw [seriesOfPS, mul_pow, laurentVar_pow, ← map_pow, map_mul, map_mul, ofPowerSeries_C,
      ofPowerSeries_X_pow]
    calc single (g.natDegree : ℤ) 1 *
          (HahnSeries.C (g.coeff i) * (single (-(i : ℤ)) 1 * ofPowerSeries ℤ R (P ^ i)))
        = HahnSeries.C (g.coeff i) * (single (g.natDegree : ℤ) 1 * single (-(i : ℤ)) 1) *
            ofPowerSeries ℤ R (P ^ i) := by ring
      _ = HahnSeries.C (g.coeff i) * single ((g.natDegree - i : ℕ) : ℤ) 1 *
            ofPowerSeries ℤ R (P ^ i) := by rw [single_mul_single, hsub, mul_one]
  constructor
  · intro heq n
    have hc := congr_arg (fun L : LaurentSeries R ↦ L.coeff (n : ℤ))
      (by rw [← hL, ← hR, heq] : expandAtInf g.natDegree (ofPowerSeries ℤ R P) =
        ofPowerSeries ℤ R (evalShifted g P))
    rwa [coeff_expandAtInf_ofPS_natCast hg, coeff_coe_powerSeries, eq_comm] at hc
  · intro hcoeff
    have hmul : single (g.natDegree : ℤ) 1 * expandAtInf g.natDegree (seriesOfPS P) =
        single (g.natDegree : ℤ) 1 * evalAtInf g (seriesOfPS P) := by
      rw [hL, hR]; ext k
      by_cases hk : 0 ≤ k
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rw [coeff_expandAtInf_ofPS_natCast hg, coeff_coe_powerSeries, hcoeff]
      · have hlt : k < 0 := not_le.mp hk
        rw [PowerSeries.coeff_coe]; simp only [hlt, ↓reduceIte]
        by_cases hdvd : (g.natDegree : ℤ) ∣ k
        · rcases hdvd with ⟨m, rfl⟩
          have hm : m < 0 := by by_contra! hm0; exact hk (by positivity)
          rw [coeff_expandAtInf_mul hg, PowerSeries.coeff_coe]; simp only [hm, ↓reduceIte]
        · exact coeff_expandAtInf_of_not_dvd hg _ hdvd
    have hinv := congr_arg (single (-(g.natDegree : ℤ)) 1 * ·) hmul
    simpa [← mul_assoc, single_mul_single] using hinv

private lemma coeff_pow_eq_of_lt [Semiring R] {P₁ P₂ : PowerSeries R} {m : ℕ}
    (heq : ∀ k < m, P₁.coeff k = P₂.coeff k) (i : ℕ) {k : ℕ} (hk : k < m) :
    (P₁ ^ i).coeff k = (P₂ ^ i).coeff k := by
  induction i generalizing k with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    rw [ih (by omega), heq _ (by omega)]

private lemma coeff_mul_of_eq_zero_of_lt [Semiring R] {A B : PowerSeries R} {m : ℕ}
    (hA : ∀ k < m, A.coeff k = 0) : (A * B).coeff m = A.coeff m * B.coeff 0 := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (m, 0)]
  · rintro ⟨a, b⟩ hab hne
    have hab' : a + b = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha : a < m := by by_contra! hle; exact hne (Prod.ext (by omega) (by omega))
    rw [hA a ha, zero_mul]
  · simp

private lemma coeff_pow_sub_pow_of_eq_of_lt [CommRing R] {P₁ P₂ : PowerSeries R}
    (hP₁ : P₁.coeff 0 = 1) (hP₂ : P₂.coeff 0 = 1) {m : ℕ}
    (heq : ∀ k < m, P₁.coeff k = P₂.coeff k) (d : ℕ) :
    (P₁ ^ d).coeff m - (P₂ ^ d).coeff m = (P₁.coeff m - P₂.coeff m) * (d : R) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : P₁ ^ (d + 1) - P₂ ^ (d + 1) = (P₁ ^ d - P₂ ^ d) * P₁ + (P₁ - P₂) * P₂ ^ d := by
      ring
    have hP₂d : (P₂ ^ d).coeff 0 = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff, hP₂, one_pow]
    have hm := congr_arg (PowerSeries.coeff m) hsplit
    rw [map_sub, map_add, coeff_mul_of_eq_zero_of_lt, coeff_mul_of_eq_zero_of_lt] at hm
    · rw [hm, map_sub, map_sub, hP₁, hP₂d, mul_one, mul_one, ih,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    · intro k hk; rw [map_sub, sub_eq_zero]; exact heq k hk
    · intro k hk; rw [map_sub, sub_eq_zero]; exact coeff_pow_eq_of_lt heq d hk

private lemma coeff_evalShifted_zero [CommSemiring R] {g : R[X]} (hg : g.Monic)
    {P : PowerSeries R} (hP : P.coeff 0 = 1) : (evalShifted g P).coeff 0 = 1 := by
  rw [evalShifted, Finset.sum_range_succ, map_add, Nat.sub_self, pow_zero, mul_one,
    Polynomial.coeff_natDegree, hg.leadingCoeff, map_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
    hP, one_pow]
  suffices h0 : (∑ i ∈ Finset.range g.natDegree,
      PowerSeries.C (g.coeff i) * PowerSeries.X ^ (g.natDegree - i) * P ^ i).coeff 0 = 0 by
    rw [h0, zero_add]
  simp only [map_sum, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hnot : ¬ g.natDegree - i ≤ 0 := by have := Finset.mem_range.mp hi; omega
  simp only [hnot, ↓reduceIte, mul_zero]

private lemma coeff_evalShifted_sub_of_eq_of_lt [CommRing R] {g : R[X]} (hg : g.Monic)
    {P₁ P₂ : PowerSeries R} (hP₁ : P₁.coeff 0 = 1) (hP₂ : P₂.coeff 0 = 1) {m : ℕ}
    (heq : ∀ k < m, P₁.coeff k = P₂.coeff k) :
    (evalShifted g P₁).coeff m - (evalShifted g P₂).coeff m =
      (P₁.coeff m - P₂.coeff m) * (g.natDegree : R) := by
  have hsplit : ∀ P : PowerSeries R, evalShifted g P = P ^ g.natDegree +
      ∑ i ∈ Finset.range g.natDegree,
        PowerSeries.C (g.coeff i) * PowerSeries.X ^ (g.natDegree - i) * P ^ i := fun P ↦ by
    rw [evalShifted, Finset.sum_range_succ, add_comm, Nat.sub_self, pow_zero, mul_one,
      Polynomial.coeff_natDegree, hg.leadingCoeff, map_one, one_mul]
  have hlow : (∑ i ∈ Finset.range g.natDegree,
        PowerSeries.C (g.coeff i) * PowerSeries.X ^ (g.natDegree - i) * P₁ ^ i).coeff m =
      (∑ i ∈ Finset.range g.natDegree,
        PowerSeries.C (g.coeff i) * PowerSeries.X ^ (g.natDegree - i) * P₂ ^ i).coeff m := by
    simp only [map_sum, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hi
    split_ifs with hle
    · rw [coeff_pow_eq_of_lt heq i (by omega)]
    · rfl
  rw [hsplit P₁, hsplit P₂, map_add, map_add, hlow, add_sub_add_right_eq_sub,
    coeff_pow_sub_pow_of_eq_of_lt hP₁ hP₂ heq]

private noncomputable def monicConjCoeff [Field K] (f : K[X]) (hf : 2 ≤ f.natDegree) : ℕ → K :=
  fun n ↦ Nat.strongRecOn n fun m ih ↦
    match m with
    | 0 => 1
    | k + 1 =>
      let P : PowerSeries K := PowerSeries.mk fun j ↦ if hj : j < k + 1 then ih j hj else 0
      let rhs : K :=
        if f.natDegree ∣ (k + 1) then
          ih ((k + 1) / f.natDegree) (Nat.div_lt_self (Nat.succ_pos k) hf)
        else 0
      (rhs - (evalShifted f P).coeff (k + 1)) / (f.natDegree : K)

private lemma monicConjCoeff_zero [Field K] {f : K[X]} (hf : 2 ≤ f.natDegree) :
    monicConjCoeff f hf 0 = 1 := by
  change WellFounded.fix Nat.lt_wfRel.wf _ 0 = 1; rw [WellFounded.fix_eq]

private lemma monicConjCoeff_succ [Field K] {f : K[X]} (hf : 2 ≤ f.natDegree) (k : ℕ) :
    monicConjCoeff f hf (k + 1) =
      ((if f.natDegree ∣ (k + 1) then monicConjCoeff f hf ((k + 1) / f.natDegree) else 0) -
        (evalShifted f (PowerSeries.mk fun j ↦
          if j < k + 1 then monicConjCoeff f hf j else 0)).coeff (k + 1)) /
      (f.natDegree : K) := by
  change WellFounded.fix Nat.lt_wfRel.wf _ (k + 1) = _; rw [WellFounded.fix_eq]; rfl

private lemma isLocalConj_monicConjSeries [Field K] [CharZero K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) (hm : f.Monic) :
    IsLocalConj f (seriesOfPS (PowerSeries.mk (monicConjCoeff f hf))) := by
  set P : PowerSeries K := PowerSeries.mk (monicConjCoeff f hf)
  have hP0 : P.coeff 0 = 1 := by rw [PowerSeries.coeff_mk, monicConjCoeff_zero hf]
  have hval : degAtInf (seriesOfPS P) = 1 := by
    rw [degAtInf_eq_of_ne_zero_iff one_ne_zero]
    refine ⟨?_, fun _ hn ↦ coeff_seriesOfPS_of_lt P (by lia)⟩
    rw [coeffAtInf_def, show (-1 : ℤ) = ((0 : ℕ) : ℤ) - 1 by rfl, coeff_seriesOfPS_sub_one, hP0]
    exact one_ne_zero
  refine ⟨hf, ne_zero_of_degAtInf_ne_zero (hval ▸ one_ne_zero), hval, ?_⟩
  rw [expandAtInf_seriesOfPS_eq_iff (by omega)]
  rintro (_ | k)
  · simp only [dvd_zero, ↓reduceIte, Nat.zero_div, hP0]; exact coeff_evalShifted_zero hm hP0
  · set Pk : PowerSeries K :=
      PowerSeries.mk fun j ↦ if j < k + 1 then monicConjCoeff f hf j else 0
    have hPk0 : Pk.coeff 0 = 1 := by simp [Pk, monicConjCoeff_zero hf]
    have heq : ∀ j < k + 1, P.coeff j = Pk.coeff j := fun j hj ↦ by
      simp only [P, Pk, PowerSeries.coeff_mk, hj, ↓reduceIte]
    have hsub := coeff_evalShifted_sub_of_eq_of_lt hm hP0 hPk0 heq
    have hPk_succ : Pk.coeff (k + 1) = 0 := by simp [Pk]
    have hd0 : (f.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hPk_succ, sub_zero, show P.coeff (k + 1) = monicConjCoeff f hf (k + 1) from
      PowerSeries.coeff_mk _ _, monicConjCoeff_succ hf k, div_mul_cancel₀ _ hd0] at hsub
    rw [sub_eq_iff_eq_add] at hsub
    rw [hsub, sub_add_cancel]; split_ifs <;> simp [P]

private noncomputable def monicConjSpec [Field K] (f : K[X]) (hf : 2 ≤ f.natDegree) :
    { ψ : LaurentSeries K // coeffAtInf ψ 1 = 1 ∧
      (∀ [CharZero K], f.coeff (f.natDegree - 1) = 0 → coeffAtInf ψ 0 = 0) ∧
      (∀ [CharZero K], f.Monic → IsLocalConj f ψ) } :=
  ⟨seriesOfPS (PowerSeries.mk (monicConjCoeff f hf)),
    by simpa [coeffAtInf_def, monicConjCoeff_zero hf] using
        coeff_seriesOfPS_sub_one (PowerSeries.mk (monicConjCoeff f hf)) 0,
    fun hcent ↦ by
      have hc0 : coeffAtInf (seriesOfPS (PowerSeries.mk (monicConjCoeff f hf))) 0 =
          monicConjCoeff f hf 1 := by
        simpa [coeffAtInf_def] using
          coeff_seriesOfPS_sub_one (PowerSeries.mk (monicConjCoeff f hf)) 1
      rw [hc0, monicConjCoeff_succ hf 0]
      have hndvd : ¬ f.natDegree ∣ 1 := fun hdvd ↦ by
        have := Nat.le_of_dvd one_pos hdvd; omega
      set P0 : PowerSeries K := PowerSeries.mk fun j ↦ if j < 1 then monicConjCoeff f hf j else 0
      have hP0_eq : P0 = 1 := by
        ext j
        rcases eq_or_ne j 0 with rfl | hj
        · simp [P0, monicConjCoeff_zero hf]
        · simp [P0, hj]
      have hev : (evalShifted f 1).coeff 1 = 0 := by
        simp only [evalShifted, one_pow, mul_one, map_sum, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X_pow]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        split_ifs with hsub
        · have hi_eq : i = f.natDegree - 1 := by
            have := Finset.mem_range.mp hi; omega
          rw [hi_eq, hcent, zero_mul]
        · simp
      simp [hndvd, hP0_eq, hev],
    fun hm ↦ isLocalConj_monicConjSeries hf hm⟩

/-- The canonical monic local conjugacy $\psi_f \in t K[[1/t]]$ (normalized by
`coeffAtInf ψ_f 1 = 1`) of a monic polynomial $f \in K[X]$ of degree $\ge 2$ over a field of
characteristic zero. -/
noncomputable def monicConj [Field K] (f : K[X]) (hf : 2 ≤ f.natDegree) : LaurentSeries K :=
  (monicConjSpec f hf).1

/-- For any monic polynomial $f \in K[X]$ of degree $\ge 2$ over a field of characteristic zero,
`monicConj f hf` is a local conjugacy of $f$. -/
theorem isLocalConj_monicConj [Field K] [CharZero K] {f : K[X]} (hf : 2 ≤ f.natDegree)
    (hm : f.Monic) : IsLocalConj f (monicConj f hf) :=
  (monicConjSpec f hf).2.2.2 hm

/-- The $t^1$-coefficient of `monicConj f hf` equals $1$. -/
@[simp] theorem coeffAtInf_monicConj_one [Field K] {f : K[X]} (hf : 2 ≤ f.natDegree) :
    coeffAtInf (monicConj f hf) 1 = 1 :=
  (monicConjSpec f hf).2.1

/-- For a centered monic polynomial (`f.coeff (f.natDegree - 1) = 0`), the constant term
`coeffAtInf (monicConj f hf) 0` vanishes. -/
theorem coeffAtInf_monicConj_zero_of_centered [Field K] [CharZero K] {f : K[X]}
    (hf : 2 ≤ f.natDegree) (_hm : f.Monic) (hcent : f.coeff (f.natDegree - 1) = 0) :
    coeffAtInf (monicConj f hf) 0 = 0 :=
  (monicConjSpec f hf).2.2.1 hcent

private lemma coeffAtInf_mul_degAtInf [Semiring R] [NoZeroDivisors R] {L₁ L₂ : LaurentSeries R}
    (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0) :
    coeffAtInf (L₁ * L₂) (degAtInf L₁ + degAtInf L₂) =
      coeffAtInf L₁ (degAtInf L₁) * coeffAtInf L₂ (degAtInf L₂) := by
  rw [← degAtInf_mul h₁ h₂, coeffAtInf_degAtInf_eq_leadingCoeff,
    coeffAtInf_degAtInf_eq_leadingCoeff, coeffAtInf_degAtInf_eq_leadingCoeff,
    HahnSeries.leadingCoeff_mul]

private lemma degAtInf_sub_lt_of_eq [AddCommGroup R] {L₁ L₂ : LaurentSeries R} {D : ℤ}
    (h₁ : degAtInf L₁ = D) (h₂ : degAtInf L₂ = D) (hc : coeffAtInf L₁ D = coeffAtInf L₂ D)
    (hne : L₁ ≠ L₂) : degAtInf (L₁ - L₂) < D := by
  have hsub : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr hne
  have hle : degAtInf (L₁ - L₂) ≤ D := by
    by_contra! hgt
    exact hsub ((coeffAtInf_degAtInf_eq_zero_iff _).mp (by
      rw [coeffAtInf_sub, coeffAtInf_eq_zero_of_degAtInf_lt (h₁ ▸ hgt),
        coeffAtInf_eq_zero_of_degAtInf_lt (h₂ ▸ hgt), sub_self]))
  refine lt_of_le_of_ne hle fun heq ↦ hsub ((coeffAtInf_degAtInf_eq_zero_iff _).mp ?_)
  rw [heq, coeffAtInf_sub, hc, sub_self]

private lemma coeffAtInf_pow_sub_pow_eq [CommRing R] [IsDomain R] {L₁ L₂ : LaurentSeries R}
    {D : ℤ} (hL₁0 : L₁ ≠ 0) (hL₂0 : L₂ ≠ 0) (h₁ : degAtInf L₁ = D) (h₂ : degAtInf L₂ = D)
    (hc : coeffAtInf L₁ D = coeffAtInf L₂ D) (hne : L₁ ≠ L₂) (i : ℕ) :
    coeffAtInf (L₁ ^ i - L₂ ^ i) (((i - 1 : ℕ) : ℤ) * D + degAtInf (L₁ - L₂)) =
      (i : R) * (coeffAtInf L₁ D) ^ (i - 1) * coeffAtInf (L₁ - L₂) (degAtInf (L₁ - L₂)) := by
  rw [← geom_sum₂_mul, Finset.sum_mul, coeffAtInf_sum]
  have hterm : ∀ j ∈ Finset.range i,
      coeffAtInf (L₁ ^ j * L₂ ^ (i - 1 - j) * (L₁ - L₂))
          (((i - 1 : ℕ) : ℤ) * D + degAtInf (L₁ - L₂)) =
        (coeffAtInf L₁ D) ^ (i - 1) * coeffAtInf (L₁ - L₂) (degAtInf (L₁ - L₂)) := fun j hj ↦ by
    have hj' : j < i := Finset.mem_range.mp hj
    have hp₁ : L₁ ^ j ≠ 0 := pow_ne_zero _ hL₁0
    have hp₂ : L₂ ^ (i - 1 - j) ≠ 0 := pow_ne_zero _ hL₂0
    have hvalA : degAtInf (L₁ ^ j * L₂ ^ (i - 1 - j)) = ((i - 1 : ℕ) : ℤ) * D := by
      rw [degAtInf_mul hp₁ hp₂, degAtInf_pow, degAtInf_pow, h₁, h₂, ← add_mul,
        show (j : ℤ) + ((i - 1 - j : ℕ) : ℤ) = ((i - 1 : ℕ) : ℤ) by lia]
    rw [← hvalA, coeffAtInf_mul_degAtInf (mul_ne_zero hp₁ hp₂) (sub_ne_zero.mpr hne),
      degAtInf_mul hp₁ hp₂, coeffAtInf_mul_degAtInf hp₁ hp₂, degAtInf_pow, degAtInf_pow,
      coeffAtInf_pow_degAtInf, coeffAtInf_pow_degAtInf, h₁, h₂, ← hc, ← pow_add,
      Nat.add_sub_of_le (by omega)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private lemma coeffAtInf_pow_sub_pow_eq_zero_of_lt [CommRing R] [IsDomain R]
    {L₁ L₂ : LaurentSeries R} {D : ℤ} (hL₁0 : L₁ ≠ 0) (hL₂0 : L₂ ≠ 0)
    (h₁ : degAtInf L₁ = D) (h₂ : degAtInf L₂ = D) (hne : L₁ ≠ L₂) (i : ℕ) {n : ℤ}
    (hn : ((i - 1 : ℕ) : ℤ) * D + degAtInf (L₁ - L₂) < n) :
    coeffAtInf (L₁ ^ i - L₂ ^ i) n = 0 := by
  rw [← geom_sum₂_mul, Finset.sum_mul, coeffAtInf_sum]
  refine Finset.sum_eq_zero fun j hj ↦ coeffAtInf_eq_zero_of_degAtInf_lt ?_
  have hj' : j < i := Finset.mem_range.mp hj
  have hp₁ : L₁ ^ j ≠ 0 := pow_ne_zero _ hL₁0
  have hp₂ : L₂ ^ (i - 1 - j) ≠ 0 := pow_ne_zero _ hL₂0
  rwa [degAtInf_mul (mul_ne_zero hp₁ hp₂) (sub_ne_zero.mpr hne), degAtInf_mul hp₁ hp₂,
    degAtInf_pow, degAtInf_pow, h₁, h₂, ← add_mul,
    show (j : ℤ) + ((i - 1 - j : ℕ) : ℤ) = ((i - 1 : ℕ) : ℤ) by lia]

/-- Over a field $K$ of characteristic zero, for any $f \in K[X]$ of degree $d \ge 2$ and any
$e \ge 1$, a formal Laurent solution $L \in K((1/t))$ to $L(t^d) = f(L(t))$ with
`degAtInf L = e` is uniquely determined by its leading $t^e$-coefficient. -/
theorem eq_of_expandAtInf_eq_evalAtInf [Field K] [CharZero K] {f : K[X]} (hf : 2 ≤ f.natDegree)
    {e : ℕ} (he : 1 ≤ e) {L₁ L₂ : LaurentSeries K}
    (h₁ : degAtInf L₁ = e) (h₂ : degAtInf L₂ = e)
    (hc : coeffAtInf L₁ e = coeffAtInf L₂ e)
    (heq₁ : expandAtInf f.natDegree L₁ = evalAtInf f L₁)
    (heq₂ : expandAtInf f.natDegree L₂ = evalAtInf f L₂) : L₁ = L₂ := by
  by_contra hne
  set d := f.natDegree
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hL₁0 : L₁ ≠ 0 := ne_zero_of_degAtInf_ne_zero (h₁ ▸ by positivity)
  have hL₂0 : L₂ ≠ 0 := ne_zero_of_degAtInf_ne_zero (h₂ ▸ by positivity)
  have hsub0 : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr hne
  set k := degAtInf (L₁ - L₂)
  have hk_lt : k < (e : ℤ) := degAtInf_sub_lt_of_eq h₁ h₂ hc hne
  have hlhs_deg : degAtInf (expandAtInf d (L₁ - L₂)) = (d : ℤ) * k :=
    degAtInf_expandAtInf (by omega) (L₁ - L₂)
  set topIdx : ℤ := ((d - 1 : ℕ) : ℤ) * (e : ℤ) + k
  have hrhs_top : coeffAtInf (evalAtInf f L₁ - evalAtInf f L₂) topIdx ≠ 0 := by
    rw [evalAtInf_eq_sum_range, evalAtInf_eq_sum_range, ← Finset.sum_sub_distrib, coeffAtInf_sum,
      Finset.sum_range_succ, add_comm]
    have hlow : ∑ i ∈ Finset.range d,
        coeffAtInf (HahnSeries.C (f.coeff i) * L₁ ^ i - HahnSeries.C (f.coeff i) * L₂ ^ i)
          topIdx = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [← mul_sub, coeffAtInf_C_mul]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hi' : i < d := Finset.mem_range.mp hi
        have hlt : ((i - 1 : ℕ) : ℤ) * (e : ℤ) + k < topIdx := by
          dsimp [topIdx]
          have : ((i - 1 : ℕ) : ℤ) < ((d - 1 : ℕ) : ℤ) := by omega
          nlinarith
        rw [coeffAtInf_pow_sub_pow_eq_zero_of_lt hL₁0 hL₂0 h₁ h₂ hne i hlt, mul_zero]
    rw [hlow, add_zero, ← mul_sub, coeffAtInf_C_mul, Polynomial.coeff_natDegree,
      coeffAtInf_pow_sub_pow_eq hL₁0 hL₂0 h₁ h₂ hc hne d]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0)
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (pow_ne_zero _ (h₁ ▸ coeffAtInf_degAtInf_ne_zero hL₁0)))
        (coeffAtInf_degAtInf_ne_zero hsub0))
  have hrhs_gt : ∀ n : ℤ, topIdx < n →
      coeffAtInf (evalAtInf f L₁ - evalAtInf f L₂) n = 0 := fun n hn ↦ by
    rw [evalAtInf_eq_sum_range, evalAtInf_eq_sum_range, ← Finset.sum_sub_distrib, coeffAtInf_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [← mul_sub, coeffAtInf_C_mul]
    rcases eq_or_ne i 0 with rfl | hi0
    · simp
    · have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hle : ((i - 1 : ℕ) : ℤ) * (e : ℤ) + k ≤ topIdx := by
        dsimp [topIdx]
        have : ((i - 1 : ℕ) : ℤ) ≤ ((d - 1 : ℕ) : ℤ) := by omega
        nlinarith
      rw [coeffAtInf_pow_sub_pow_eq_zero_of_lt hL₁0 hL₂0 h₁ h₂ hne i (lt_of_le_of_lt hle hn),
        mul_zero]
  have hrhs_deg : degAtInf (evalAtInf f L₁ - evalAtInf f L₂) = topIdx :=
    degAtInf_eq_of_coeffAtInf_ne_zero hrhs_top hrhs_gt
  have hmatch : (d : ℤ) * k = topIdx := by
    rw [← hlhs_deg, expandAtInf_sub, heq₁, heq₂, hrhs_deg]
  have hke : k = (e : ℤ) := by
    dsimp [topIdx] at hmatch
    have hd1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    rw [hd1] at hmatch
    have : ((d : ℤ) - 1) * (k - (e : ℤ)) = 0 := by linear_combination hmatch
    have hd_ne : (d : ℤ) - 1 ≠ 0 := by omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hd_ne)
  exact hk_lt.ne hke

/-- **Böttcher Characterization of Commuting Polynomials**: if $f \in K[X]$ is monic of degree
$d \ge 2$ with monic local conjugacy $\psi = \mathrm{monicConj}\,f\,hf$, and $Q \in K[X]$ of degree
$e \ge 1$ commutes with $f^{[N]}$ ($N \ge 1$), then
$Q.\mathrm{leadingCoeff}^{d^N - 1} = 1$ and $Q(\psi(t)) = \psi(Q.\mathrm{leadingCoeff} \cdot t^e)$.
-/
theorem evalAtInf_eq_substPow_of_comm [Field K] [CharZero K] {f Q : K[X]}
    (hf : 2 ≤ f.natDegree) (hm : f.Monic) (hQ : 1 ≤ Q.natDegree) {N : ℕ} (hN : 1 ≤ N)
    (hcomm : (f.polyIterate N).comp Q = Q.comp (f.polyIterate N)) :
    Q.leadingCoeff ^ (f.natDegree ^ N - 1) = 1 ∧
      evalAtInf Q (monicConj f hf) = substPow Q.leadingCoeff Q.natDegree (monicConj f hf) := by
  set ψ := monicConj f hf
  set d := f.natDegree
  set e := Q.natDegree
  set F := f.polyIterate N
  have hψF : IsLocalConj F ψ := (isLocalConj_monicConj hf hm).polyIterate hN
  have hF_monic : F.Monic := by
    rw [Monic, leadingCoeff_polyIterate, hm.leadingCoeff]; simp
  have hF_deg : F.natDegree = d ^ N := natDegree_polyIterate f N
  have hD2 : 2 ≤ F.natDegree := hψF.two_le_natDegree
  have hψ_pos : 0 < degAtInf ψ := by rw [hψF.degAtInf_eq_one]; exact zero_lt_one
  set L := evalAtInf Q ψ
  have hL_deg : degAtInf L = e := by
    rw [degAtInf_evalAtInf Q hψ_pos, hψF.degAtInf_eq_one, mul_one]
  have hL_lc : coeffAtInf L e = Q.leadingCoeff := by
    have htop := coeffAtInf_evalAtInf_top Q hψ_pos
    rwa [hψF.degAtInf_eq_one, mul_one, coeffAtInf_monicConj_one hf, one_pow, mul_one] at htop
  have hL_eq : expandAtInf F.natDegree L = evalAtInf F L := by
    dsimp [L]
    rw [expandAtInf_evalAtInf (by omega), hψF.expandAtInf_eq, ← evalAtInf_comp, ← hcomm,
      evalAtInf_comp]
  have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hζ0 : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ0
  have hL_pos : 0 < degAtInf L := by rw [hL_deg]; positivity
  have hpow_eq : Q.leadingCoeff ^ (d ^ N - 1) = 1 := by
    have htop := congr_arg (fun M ↦ coeffAtInf M (F.natDegree * degAtInf L)) hL_eq
    rw [coeffAtInf_evalAtInf_top F hL_pos, hF_monic.leadingCoeff, one_mul, hL_deg,
      coeffAtInf_expandAtInf_mul (by omega) L e, hL_lc, hF_deg] at htop
    have hmul : Q.leadingCoeff ^ (d ^ N - 1) * Q.leadingCoeff = 1 * Q.leadingCoeff := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact htop.symm
    exact mul_right_cancel₀ hζ0 hmul
  refine ⟨hpow_eq, ?_⟩
  set L₂ := substPow Q.leadingCoeff e ψ
  have hL₂_deg : degAtInf L₂ = e := by
    rw [degAtInf_substPow hζ0 (by omega), hψF.degAtInf_eq_one, mul_one]
  have hL₂_lc : coeffAtInf L₂ e = Q.leadingCoeff := by
    have h1 := coeffAtInf_substPow_mul (by omega : e ≠ 0) Q.leadingCoeff ψ 1
    simpa [L₂, ψ, coeffAtInf_monicConj_one hf] using h1
  have hζD : Q.leadingCoeff ^ F.natDegree = Q.leadingCoeff := by
    rw [hF_deg, show d ^ N = (d ^ N - 1) + 1 by omega, pow_succ, hpow_eq, one_mul]
  have hL₂_eq : expandAtInf F.natDegree L₂ = evalAtInf F L₂ := by
    calc expandAtInf F.natDegree L₂
        = substPow 1 F.natDegree (substPow Q.leadingCoeff e ψ) := by simp [L₂]
      _ = substPow Q.leadingCoeff (e * F.natDegree) ψ := by rw [substPow_comp, one_pow, mul_one]
      _ = substPow (1 * Q.leadingCoeff ^ F.natDegree) (F.natDegree * e) ψ := by
            rw [one_mul, hζD, mul_comm]
      _ = substPow Q.leadingCoeff e (expandAtInf F.natDegree ψ) := by
            rw [← substPow_comp, substPow_one_left]
      _ = substPow Q.leadingCoeff e (evalAtInf F ψ) := by rw [hψF.expandAtInf_eq]
      _ = evalAtInf F L₂ := substPow_evalAtInf hζ0 (by omega) F ψ
  exact eq_of_expandAtInf_eq_evalAtInf hD2 hQ hL_deg hL₂_deg (hL_lc.trans hL₂_lc.symm)
    hL_eq hL₂_eq

/-- Converse Böttcher Criterion: if $Q(\psi(t)) = \psi(\zeta t^e)$ with $e \ge 1$ and
$\zeta^{d^M - 1} = 1$ ($M \ge 1$), then $Q$ commutes with $f^{[M]}$. -/
theorem comm_polyIterate_of_evalAtInf_eq_substPow [Field K] [CharZero K] {f Q : K[X]}
    (hf : 2 ≤ f.natDegree) (hm : f.Monic) {ζ : K} {e M : ℕ} (he : 1 ≤ e) (hM : 1 ≤ M)
    (hζ : ζ ^ (f.natDegree ^ M - 1) = 1)
    (hQ : evalAtInf Q (monicConj f hf) = substPow ζ e (monicConj f hf)) :
    (f.polyIterate M).comp Q = Q.comp (f.polyIterate M) := by
  set ψ := monicConj f hf
  set F := f.polyIterate M
  have hψF : IsLocalConj F ψ := (isLocalConj_monicConj hf hm).polyIterate hM
  have hF_deg : F.natDegree = f.natDegree ^ M := natDegree_polyIterate f M
  have hpos : 0 < f.natDegree ^ M - 1 := by
    have : 2 ≤ f.natDegree ^ M := le_trans hf (Nat.le_self_pow (by omega) _); omega
  have hζ0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  have hζD : ζ ^ F.natDegree = ζ := by
    rw [hF_deg, show f.natDegree ^ M = (f.natDegree ^ M - 1) + 1 by omega, pow_succ, hζ, one_mul]
  have hψ_pos : 0 < degAtInf ψ := by rw [hψF.degAtInf_eq_one]; exact zero_lt_one
  apply evalAtInf_injective hψ_pos
  dsimp only
  rw [evalAtInf_comp, evalAtInf_comp, hQ, ← hψF.expandAtInf_eq,
    ← expandAtInf_evalAtInf (by omega), hQ]
  calc evalAtInf F (substPow ζ e ψ)
      = substPow ζ e (evalAtInf F ψ) := (substPow_evalAtInf hζ0 (by omega) F ψ).symm
    _ = substPow ζ e (substPow 1 F.natDegree ψ) := by rw [← hψF.expandAtInf_eq, substPow_one_left]
    _ = substPow (1 * ζ ^ F.natDegree) (F.natDegree * e) ψ := substPow_comp 1 ζ F.natDegree e ψ
    _ = substPow (ζ * 1 ^ e) (e * F.natDegree) ψ := by rw [one_mul, hζD, one_pow, mul_one, mul_comm]
    _ = substPow 1 F.natDegree (substPow ζ e ψ) := (substPow_comp ζ 1 e F.natDegree ψ).symm
    _ = expandAtInf F.natDegree (substPow ζ e ψ) := substPow_one_left _ _

end MonicLocalConjugacyAndUniqueness

section RightDivisibilityAndDisintegrated

variable {K : Type*}

private lemma exists_poly_nonneg_part [Field K] {ψ : LaurentSeries K}
    (hdeg : degAtInf ψ = 1) (hc1 : coeffAtInf ψ 1 = 1) (n : ℕ) :
    ∀ S : LaurentSeries K, (∀ k : ℤ, (n : ℤ) < k → coeffAtInf S k = 0) →
      ∃ R : K[X], R.natDegree ≤ n ∧ ∀ k : ℤ, 0 ≤ k → coeffAtInf (S - evalAtInf R ψ) k = 0 := by
  induction n with
  | zero =>
    intro S hS
    refine ⟨Polynomial.C (coeffAtInf S 0), by simp, fun k hk ↦ ?_⟩
    rw [evalAtInf_C, coeffAtInf_sub, coeffAtInf_C]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp
    · simp [hgt.ne', hS k hgt]
  | succ n ih =>
    intro S hS
    let c : K := coeffAtInf S ((n + 1 : ℕ) : ℤ)
    let P_top : K[X] := Polynomial.C c * X ^ (n + 1)
    let S' : LaurentSeries K := S - evalAtInf P_top ψ
    have hpow_deg : degAtInf (ψ ^ (n + 1)) = ((n + 1 : ℕ) : ℤ) := by
      rw [degAtInf_pow, hdeg, mul_one]
    have hpow_top : coeffAtInf (ψ ^ (n + 1)) ((n + 1 : ℕ) : ℤ) = 1 := by
      have h := coeffAtInf_pow_degAtInf ψ (n + 1); rwa [hdeg, mul_one, hc1, one_pow] at h
    have hS' : ∀ k : ℤ, (n : ℤ) < k → coeffAtInf S' k = 0 := fun k hk ↦ by
      change coeffAtInf (S - evalAtInf P_top ψ) k = 0
      rw [coeffAtInf_sub]
      dsimp [P_top]
      rw [evalAtInf_mul, evalAtInf_C, evalAtInf_pow, evalAtInf_X, coeffAtInf_C_mul]
      rcases eq_or_lt_of_le (show ((n + 1 : ℕ) : ℤ) ≤ k by lia) with rfl | hgt
      · rw [hpow_top, mul_one, sub_self]
      · rw [hS k (by lia), coeffAtInf_eq_zero_of_degAtInf_lt (hpow_deg ▸ hgt), mul_zero, sub_self]
    obtain ⟨R₀, hR₀_deg, hR₀_zero⟩ := ih S' hS'
    refine ⟨P_top + R₀, ?_, fun k hk ↦ ?_⟩
    · refine (natDegree_add_le P_top R₀).trans (max_le ?_ (hR₀_deg.trans (Nat.le_succ n)))
      exact natDegree_C_mul_X_pow_le c (n + 1)
    · rw [evalAtInf_add, show S - (evalAtInf P_top ψ + evalAtInf R₀ ψ) = S' - evalAtInf R₀ ψ by
        dsimp [S']; ring]
      exact hR₀_zero k hk

/-- **Right-Divisibility in the Böttcher Centralizer**: if $\psi \in K((1/t))$ has
`degAtInf ψ = 1` and `coeffAtInf ψ 1 = 1`, and $A, B \in K[X]$ satisfy
$A(\psi(t)) = \psi(\zeta_A t^{q m})$ and $B(\psi(t)) = \psi(\zeta_B t^m)$ with $q, m \ge 1$ and
$\zeta_A, \zeta_B \ne 0$, then $A = R \circ B$ for a polynomial $R \in K[X]$ of degree $q$
satisfying $R(\psi(t)) = \psi(\zeta_A (\zeta_B^q)^{-1} t^q)$. -/
theorem exists_comp_of_dvd_natDegree [Field K] {ψ : LaurentSeries K}
    (hdeg : degAtInf ψ = 1) (hc1 : coeffAtInf ψ 1 = 1) {A B : K[X]} {ζ_A ζ_B : K} {q m : ℕ}
    (hq : 1 ≤ q) (hm : 1 ≤ m) (hζA : ζ_A ≠ 0) (hζB : ζ_B ≠ 0)
    (hA : evalAtInf A ψ = substPow ζ_A (q * m) ψ)
    (hB : evalAtInf B ψ = substPow ζ_B m ψ) :
    ∃ R : K[X], R.natDegree = q ∧ A = R.comp B ∧
      evalAtInf R ψ = substPow (ζ_A * (ζ_B ^ q)⁻¹) q ψ := by
  let α : K := ζ_A * (ζ_B ^ q)⁻¹
  have hα0 : α ≠ 0 := mul_ne_zero hζA (inv_ne_zero (pow_ne_zero q hζB))
  set S : LaurentSeries K := substPow α q ψ
  have hS_deg : degAtInf S = q := by rw [degAtInf_substPow hα0 (by omega), hdeg, mul_one]
  obtain ⟨R, _, hR_zero⟩ := exists_poly_nonneg_part hdeg hc1 q S fun k hk ↦
    coeffAtInf_eq_zero_of_degAtInf_lt (hS_deg ▸ hk)
  have hdiff_sub : substPow ζ_B m (S - evalAtInf R ψ) = evalAtInf (A - R.comp B) ψ := by
    rw [substPow_sub, substPow_comp, show α * ζ_B ^ q = ζ_A by
      dsimp [α]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero q hζB), mul_one],
      ← hA, substPow_evalAtInf hζB (by omega), ← hB, ← evalAtInf_comp, evalAtInf_sub]
  have hAB_eq : A = R.comp B := by
    rw [← sub_eq_zero]
    refine eq_zero_of_coeffAtInf_evalAtInf_nonneg_eq_zero hdeg fun k hk ↦ ?_
    rw [← hdiff_sub]
    by_cases hdvd : (m : ℤ) ∣ k
    · rcases hdvd with ⟨j, rfl⟩
      have hj : 0 ≤ j := by
        by_contra! hlt
        have : (m : ℤ) * j < 0 := mul_neg_of_pos_of_neg (by positivity) hlt
        lia
      rw [coeffAtInf_substPow_mul (by omega), hR_zero j hj, mul_zero]
    · exact coeffAtInf_substPow_of_not_dvd (by omega) _ _ hdvd
  have hR_eval : evalAtInf R ψ = S := by
    apply substPow_injective hζB (by omega : m ≠ 0)
    have h0 : substPow ζ_B m (S - evalAtInf R ψ) = 0 := by
      rw [hdiff_sub, sub_eq_zero.mpr hAB_eq, evalAtInf_zero]
    rw [substPow_sub, sub_eq_zero] at h0
    exact h0.symm
  have hψ_pos : 0 < degAtInf ψ := by rw [hdeg]; exact zero_lt_one
  have hR_deg : R.natDegree = q := by
    have h := congr_arg degAtInf hR_eval
    rw [degAtInf_evalAtInf R hψ_pos, hdeg, mul_one, hS_deg] at h
    exact_mod_cast h
  exact ⟨R, hR_deg, hAB_eq, hR_eval⟩

/-- Joukowsky Laurent identity for monic Chebyshev polynomials:
$C_n(t + t^{-1}) = t^n + t^{-n}$ for every $n \in \mathbb{N}$ over any field $K$. -/
theorem evalAtInf_chebyshev_C [Field K] (n : ℕ) :
    evalAtInf (Chebyshev.C K n) (laurentVar + laurentVar⁻¹) =
      laurentVar ^ n + (laurentVar⁻¹) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · simp only [Nat.cast_zero, Chebyshev.C_zero, pow_zero]
      rw [show (2 : K[X]) = 1 + 1 by norm_num, evalAtInf_add, evalAtInf_one]
    · simp [Chebyshev.C_one]
    · have hrec : Chebyshev.C K ((k + 2 : ℕ) : ℤ) =
          X * Chebyshev.C K ((k + 1 : ℕ) : ℤ) - Chebyshev.C K (k : ℤ) := by
        simp [Chebyshev.C_add_two]
      rw [hrec, evalAtInf_sub, evalAtInf_mul, evalAtInf_X, ih (k + 1) (by omega), ih k (by omega)]
      have ht0 : (laurentVar : LaurentSeries K) ≠ 0 := laurentVar_ne_zero
      have h1 : (laurentVar : LaurentSeries K) * (laurentVar⁻¹) ^ (k + 1) =
          (laurentVar⁻¹) ^ k := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht0, one_mul]
      have h2 : (laurentVar : LaurentSeries K)⁻¹ * laurentVar ^ (k + 1) = laurentVar ^ k := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
      calc (laurentVar + laurentVar⁻¹) * (laurentVar ^ (k + 1) + (laurentVar⁻¹) ^ (k + 1)) -
            (laurentVar ^ k + (laurentVar⁻¹) ^ k)
          = laurentVar * laurentVar ^ (k + 1) + laurentVar * (laurentVar⁻¹) ^ (k + 1) +
              laurentVar⁻¹ * laurentVar ^ (k + 1) + laurentVar⁻¹ * (laurentVar⁻¹) ^ (k + 1) -
              (laurentVar ^ k + (laurentVar⁻¹) ^ k) := by ring
        _ = laurentVar ^ (k + 2) + (laurentVar⁻¹) ^ (k + 2) := by
              rw [h1, h2, ← pow_succ', ← pow_succ']; ring

private lemma smul_pow_laurent [Field K] (a : K) (L : LaurentSeries K) (n : ℕ) :
    (a • L) ^ n = (a ^ n) • L ^ n := by
  rw [← HahnSeries.C_mul_eq_smul, mul_pow, ← map_pow, HahnSeries.C_mul_eq_smul]

private lemma exists_localConj_trinomial_of_not_isDisintegrated [Field K] [IsAlgClosed K]
    {Q : K[X]} (hQ2 : 2 ≤ Q.natDegree) (hnot : ¬ IsDisintegrated Q) :
    ∃ ψ_Q : LaurentSeries K, IsLocalConj Q ψ_Q ∧ ∀ k : ℤ, k ≤ -2 → coeffAtInf ψ_Q k = 0 := by
  set e := Q.natDegree
  have he1 : 1 ≤ e := by omega
  have hcases : Q.IsLinearlyConjugate (X ^ e) ∨
      Q.IsLinearlyConjugate (Chebyshev.C K e) ∨
      Q.IsLinearlyConjugate (-Chebyshev.C K e) := by
    by_contra hnone
    exact hnot (isDisintegrated_iff.mpr
      ⟨hQ2, fun h ↦ hnone (Or.inl h), fun h ↦ hnone (Or.inr (Or.inl h)),
        fun h ↦ hnone (Or.inr (Or.inr h))⟩)
  have hdeg_u0 : degAtInf (laurentVar + (laurentVar : LaurentSeries K)⁻¹) = 1 := by
    have hinv_deg : degAtInf ((laurentVar : LaurentSeries K)⁻¹) = -1 := by
      rw [laurentVar_inv_eq, degAtInf_single one_ne_zero]
    rw [degAtInf_add_eq_left laurentVar_ne_zero (by rw [hinv_deg, degAtInf_laurentVar]; lia),
      degAtInf_laurentVar]
  have hbase : ∃ G : K[X], Q.IsLinearlyConjugate G ∧
      ∃ ψ_G : LaurentSeries K, IsLocalConj G ψ_G ∧ ∀ k : ℤ, k ≤ -2 → coeffAtInf ψ_G k = 0 := by
    rcases hcases with hmon | hcheb | hneg
    · refine ⟨X ^ e, hmon, laurentVar, ?_, fun k hk ↦ ?_⟩
      · refine ⟨by rw [natDegree_X_pow]; exact hQ2, laurentVar_ne_zero, degAtInf_laurentVar, ?_⟩
        rw [natDegree_X_pow, expandAtInf_laurentVar (by omega), evalAtInf_pow, evalAtInf_X]
      · simp [show k ≠ 1 by lia]
    · refine ⟨Chebyshev.C K e, hcheb, laurentVar + laurentVar⁻¹, ?_, fun k hk ↦ ?_⟩
      · have hdegC : (Chebyshev.C K e).natDegree = e := natDegree_chebyshev_C he1
        refine ⟨by rw [hdegC]; exact hQ2,
          ne_zero_of_degAtInf_ne_zero (hdeg_u0 ▸ one_ne_zero), hdeg_u0, ?_⟩
        rw [hdegC, expandAtInf_add, expandAtInf_laurentVar (by omega),
          expandAtInf_laurentVar_inv (by omega), evalAtInf_chebyshev_C]
      · simp [show k ≠ 1 by lia, show k ≠ -1 by lia]
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by omega : 0 < e - 1)
      have hα0 : α ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega)] at hα
        exact one_ne_zero (neg_eq_zero.mp hα.symm)
      let ψ_G : LaurentSeries K := rescaleAtInf α (laurentVar + laurentVar⁻¹)
      refine ⟨-Chebyshev.C K e, hneg, ψ_G, ?_, fun k hk ↦ ?_⟩
      · have hdegC : (-Chebyshev.C K e).natDegree = e := by
          rw [natDegree_neg, natDegree_chebyshev_C he1]
        have hdeg_u : degAtInf ψ_G = 1 := by rw [degAtInf_rescaleAtInf hα0, hdeg_u0]
        refine ⟨by rw [hdegC]; exact hQ2,
          ne_zero_of_degAtInf_ne_zero (hdeg_u ▸ one_ne_zero), hdeg_u, ?_⟩
        have hαe : α ^ e = -α := by
          rw [show e = (e - 1) + 1 by omega, pow_succ, hα, neg_one_mul]
        have hαinv_e : (α⁻¹) ^ e = -α⁻¹ := by rw [inv_pow, hαe, inv_neg]
        rw [hdegC, evalAtInf_neg, ← rescaleAtInf_evalAtInf hα0, evalAtInf_chebyshev_C]
        dsimp [ψ_G]
        rw [rescaleAtInf_add, rescaleAtInf_laurentVar, rescaleAtInf_laurentVar_inv,
          expandAtInf_add, expandAtInf_smul, expandAtInf_smul,
          expandAtInf_laurentVar (by omega), expandAtInf_laurentVar_inv (by omega),
          rescaleAtInf_add, rescaleAtInf_pow hα0, rescaleAtInf_pow hα0,
          rescaleAtInf_laurentVar, rescaleAtInf_laurentVar_inv,
          smul_pow_laurent, smul_pow_laurent, hαe, hαinv_e,
          neg_add, neg_smul, neg_smul, neg_neg, neg_neg]
      · dsimp [ψ_G]
        simp [show k ≠ 1 by lia, show k ≠ -1 by lia]
  obtain ⟨G, hconj, ψ_G, hψG, hzeroG⟩ := hbase
  rcases isLinearlyConjugate_iff_exists.mp hconj.symm with ⟨a, b, ha, hGQ⟩
  refine ⟨a • ψ_G + HahnSeries.C b, hψG.linear_conj ha.ne_zero hGQ, fun k hk ↦ ?_⟩
  rw [coeffAtInf_add, coeffAtInf_smul, hzeroG k hk, smul_zero, coeffAtInf_C]
  simp [show k ≠ 0 by lia]

/-- **Disintegratedness Transfer**: over an algebraically closed field $K$ of characteristic zero,
if $f \in K[X]$ is monic, centered, and disintegrated with monic local conjugacy
$\psi = \mathrm{monicConj}\,f\,hf$, then any polynomial $Q \in K[X]$ of degree $\ge 2$ satisfying
$Q(\psi(t)) = \psi(\zeta t^{\deg Q})$ ($\zeta \ne 0$) is also disintegrated. -/
theorem isDisintegrated_of_evalAtInf_eq_substPow [Field K] [CharZero K] [IsAlgClosed K]
    {f Q : K[X]} (hf_dis : IsDisintegrated f) (hm : f.Monic)
    (hcent : f.coeff (f.natDegree - 1) = 0) (hQ2 : 2 ≤ Q.natDegree) {ζ : K} (hζ0 : ζ ≠ 0)
    (hQ : evalAtInf Q (monicConj f hf_dis.two_le_natDegree) =
      substPow ζ Q.natDegree (monicConj f hf_dis.two_le_natDegree)) :
    IsDisintegrated Q := by
  by_contra hnotQ
  set d := f.natDegree
  have hd2 : 2 ≤ d := hf_dis.two_le_natDegree
  set ψ := monicConj f hd2
  have hψ : IsLocalConj f ψ := isLocalConj_monicConj hd2 hm
  set e := Q.natDegree
  obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_pow_nat_eq ζ⁻¹ (by omega : 0 < e - 1)
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega)] at hξ; exact inv_ne_zero hζ0 hξ.symm
  have hζξ : ζ * ξ ^ e = ξ := by
    rw [show e = (e - 1) + 1 by omega, pow_succ, hξ, ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
  let ψ_Q : LaurentSeries K := rescaleAtInf ξ ψ
  have hψQ : IsLocalConj Q ψ_Q := by
    have hdegQ : degAtInf ψ_Q = 1 := by rw [degAtInf_rescaleAtInf hξ0, hψ.degAtInf_eq_one]
    refine ⟨hQ2, ne_zero_of_degAtInf_ne_zero (hdegQ ▸ one_ne_zero), hdegQ, ?_⟩
    dsimp [ψ_Q]
    rw [← rescaleAtInf_evalAtInf hξ0, hQ, substPow_def, rescaleAtInf_expandAtInf,
      rescaleAtInf_comp, hζξ]
  obtain ⟨ψ'_Q, hψ'Q, hzero'⟩ := exists_localConj_trinomial_of_not_isDisintegrated hQ2 hnotQ
  let ω : K := coeffAtInf ψ_Q 1 / coeffAtInf ψ'_Q 1
  have hω_pow : ω ^ (e - 1) = 1 := by
    have h1 := hψQ.leadingCoeff_mul_pow
    have h2 := hψ'Q.leadingCoeff_mul_pow
    have hc'0 : coeffAtInf ψ'_Q 1 ≠ 0 := hψ'Q.coeffAtInf_one_ne_zero
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hc'0)]
    have hQ0 : Q ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
    exact mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ0) (h1.trans h2.symm)
  have hψ'' : IsLocalConj Q (rescaleAtInf ω ψ'_Q) := hψ'Q.rescaleAtInf hω_pow
  have hc_eq : coeffAtInf ψ_Q 1 = coeffAtInf (rescaleAtInf ω ψ'_Q) 1 := by
    rw [coeffAtInf_rescaleAtInf ω ψ'_Q 1, zpow_one, div_mul_cancel₀ _ hψ'Q.coeffAtInf_one_ne_zero]
  have hψQ_eq : ψ_Q = rescaleAtInf ω ψ'_Q :=
    eq_of_expandAtInf_eq_evalAtInf hQ2 (le_refl 1)
      (by simpa using hψQ.degAtInf_eq_one) (by simpa using hψ''.degAtInf_eq_one)
      (by simpa using hc_eq) hψQ.expandAtInf_eq hψ''.expandAtInf_eq
  have hψ_low : ∀ k : ℤ, k ≤ -2 → coeffAtInf ψ k = 0 := fun k hk ↦ by
    have h1 := congr_arg (fun L ↦ coeffAtInf L k) hψQ_eq
    dsimp [ψ_Q] at h1
    rw [coeffAtInf_rescaleAtInf, coeffAtInf_rescaleAtInf, hzero' k hk, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (zpow_ne_zero k hξ0)
  let c : K := coeffAtInf ψ (-1)
  have hψ_form : ψ = laurentVar + c • laurentVar⁻¹ := by
    apply ext_coeffAtInf
    intro n
    have h1 : degAtInf ψ = 1 := hψ.degAtInf_eq_one
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · rcases eq_or_lt_of_le (show n ≤ -1 by lia) with rfl | hlt
      · simp [c]
      · rw [hψ_low n (by lia)]; simp [show n ≠ 1 by lia, show n ≠ -1 by lia]
    · rw [coeffAtInf_monicConj_zero_of_centered hd2 hm hcent]; simp
    · rcases eq_or_lt_of_le (show 1 ≤ n by lia) with rfl | hgt
      · simp [ψ, coeffAtInf_monicConj_one hd2]
      · rw [coeffAtInf_eq_zero_of_degAtInf_lt (h1 ▸ hgt)]
        simp [show n ≠ 1 by lia, show n ≠ -1 by lia]
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [hc0, zero_smul, add_zero] at hψ_form
    have hfeq : evalAtInf f laurentVar = evalAtInf (X ^ d) laurentVar := by
      rw [← hψ_form, ← hψ.expandAtInf_eq, hψ_form, expandAtInf_laurentVar (by omega),
        evalAtInf_pow, evalAtInf_X]
    have hf_pow : f = X ^ d := evalAtInf_injective (by simp) hfeq
    exact (isDisintegrated_iff.mp hf_dis).2.1 (hf_pow ▸ IsLinearlyConjugate.refl f)
  · obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
    have hβ0 : β ≠ 0 := by rintro rfl; rw [zero_pow (by decide)] at hβ; exact hc0 hβ.symm
    let u : LaurentSeries K := laurentVar + laurentVar⁻¹
    have hu_deg : degAtInf u = 1 := by
      have hinv_deg : degAtInf ((laurentVar : LaurentSeries K)⁻¹) = -1 := by
        rw [laurentVar_inv_eq, degAtInf_single one_ne_zero]
      rw [degAtInf_add_eq_left laurentVar_ne_zero (by rw [hinv_deg, degAtInf_laurentVar]; lia),
        degAtInf_laurentVar]
    have hresc_ψ : rescaleAtInf β ψ = β • u := by
      rw [hψ_form, rescaleAtInf_add, rescaleAtInf_laurentVar, rescaleAtInf_smul,
        rescaleAtInf_laurentVar_inv, ← hβ, smul_smul, sq, mul_assoc, mul_inv_cancel₀ hβ0, mul_one,
        ← smul_add]
    set P : K[X] := Polynomial.C β⁻¹ * f.comp (Polynomial.C β * X)
    have hconj_fP : f.IsLinearlyConjugate P :=
      isLinearlyConjugate_iff_exists.mpr ⟨β⁻¹, 0, (inv_ne_zero hβ0).isUnit, by
        rw [map_zero, add_zero, mul_comp, C_comp, X_comp, mul_comp, C_comp, comp_assoc,
          mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hβ0, map_one, one_mul,
          comp_X]⟩
    have hPu : evalAtInf P u =
        (β ^ (d - 1)) • laurentVar ^ d + ((β ^ (d - 1))⁻¹) • (laurentVar⁻¹) ^ d := by
      have hlin : evalAtInf (Polynomial.C β * X) u = rescaleAtInf β ψ := by
        rw [hresc_ψ, evalAtInf_mul, evalAtInf_C, evalAtInf_X, HahnSeries.C_mul_eq_smul]
      have hstep : evalAtInf P u = β⁻¹ • rescaleAtInf β (expandAtInf d ψ) := by
        rw [show P = Polynomial.C β⁻¹ * f.comp (Polynomial.C β * X) from rfl,
          evalAtInf_mul, evalAtInf_C, HahnSeries.C_mul_eq_smul, evalAtInf_comp, hlin,
          ← rescaleAtInf_evalAtInf hβ0, hψ.expandAtInf_eq]
      rw [hstep, hψ_form, expandAtInf_add, expandAtInf_laurentVar (by omega), expandAtInf_smul,
        expandAtInf_laurentVar_inv (by omega), rescaleAtInf_add, rescaleAtInf_pow hβ0,
        rescaleAtInf_smul, rescaleAtInf_pow hβ0, rescaleAtInf_laurentVar,
        rescaleAtInf_laurentVar_inv, smul_pow_laurent, smul_pow_laurent,
        smul_add, smul_smul, smul_smul, ← hβ]
      have hcoeff1 : β⁻¹ * β ^ d = β ^ (d - 1) := by
        conv_lhs => rw [show d = 1 + (d - 1) by omega]
        rw [pow_add, pow_one, inv_mul_cancel_left₀ hβ0]
      have hcoeff2 : β⁻¹ * (β ^ 2 * (β⁻¹) ^ d) = (β ^ (d - 1))⁻¹ := by
        have hbd : (β⁻¹) ^ d = β⁻¹ * (β⁻¹) ^ (d - 1) := by
          rw [← pow_succ', show d - 1 + 1 = d by omega]
        rw [hbd, inv_pow, sq]
        field_simp [hβ0]
      rw [smul_smul, mul_assoc, hcoeff1, hcoeff2]
    let γ : K := β ^ (d - 1)
    have hγ0 : γ ≠ 0 := pow_ne_zero _ hβ0
    have hdiff : evalAtInf (P - Polynomial.C γ * Chebyshev.C K d) u =
        (γ⁻¹ - γ) • (laurentVar⁻¹) ^ d := by
      rw [evalAtInf_sub, hPu, evalAtInf_mul, evalAtInf_C, HahnSeries.C_mul_eq_smul,
        evalAtInf_chebyshev_C, smul_add]
      change (γ • laurentVar ^ d + γ⁻¹ • (laurentVar⁻¹) ^ d) -
          (γ • laurentVar ^ d + γ • (laurentVar⁻¹) ^ d) = _
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    have hP_eq : P = Polynomial.C γ * Chebyshev.C K d := by
      rw [← sub_eq_zero]
      refine eq_zero_of_coeffAtInf_evalAtInf_nonneg_eq_zero hu_deg fun k hk ↦ ?_
      rw [hdiff, coeffAtInf_smul, coeffAtInf_laurentVar_inv_pow]
      simp [show k ≠ -(d : ℤ) by lia]
    have hγ_inv : γ⁻¹ - γ = 0 := by
      have h0 : ((γ⁻¹ - γ) • ((laurentVar : LaurentSeries K)⁻¹) ^ d) = 0 := by
        rw [← hdiff, sub_eq_zero.mpr hP_eq, evalAtInf_zero]
      have hc := congr_arg (fun L ↦ coeffAtInf L (-(d : ℤ))) h0
      rw [coeffAtInf_smul, coeffAtInf_laurentVar_inv_pow, smul_eq_mul, coeffAtInf_zero] at hc
      simpa using hc
    have hγ_sq : γ ^ 2 = 1 := by
      have h1 : γ⁻¹ = γ := sub_eq_zero.mp hγ_inv
      calc γ ^ 2 = γ * γ := sq γ
        _ = γ * γ⁻¹ := by rw [h1]
        _ = 1 := mul_inv_cancel₀ hγ0
    rcases sq_eq_one_iff.mp hγ_sq with hγ1 | hγm1
    · rw [hγ1, map_one, one_mul] at hP_eq
      exact (isDisintegrated_iff.mp hf_dis).2.2.1 (hP_eq ▸ hconj_fP)
    · rw [hγm1, map_neg, map_one, neg_one_mul] at hP_eq
      exact (isDisintegrated_iff.mp hf_dis).2.2.2 (hP_eq ▸ hconj_fP)

end RightDivisibilityAndDisintegrated

end PaperLib.Polynomial.Bottcher

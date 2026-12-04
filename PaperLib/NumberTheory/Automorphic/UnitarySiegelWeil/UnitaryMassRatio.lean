/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.UnitarySiegelWeil.SiegelWeilFormula
public import PaperLib.RepresentationTheory.Continuous.WeylDimension
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.AdelicLatticeClass
public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.CompactWeylCharacter

/-! # Unitary Genus Mass Ratios, Signature Fibrations, and Harish-Chandra Formal Degree Ratios
Unimodular Hermitian spaces & `U(p, q)` discrete series: (1) unramified CM Euler products, mass
models & Stirling asymptotics; (2) signature `(P, Q)` Witt fibrations, adelic matching, Weil
convergence & `quotMeasure`/Rallis; (3) Weyl formal-degree ratios & chamber bounds; (4) `ℚ(i)`,
`ℚ(ζ₈₄)`, `U(2, 1)`, sharpness. Refs: Braun 1941; Shimura 1964, 1997; GHY 2001; Robbins 1955;
Rallis 1984; Li 1992; KR 1994; Ichino 2004, 2007; GQT 2014; Harish-Chandra 1965/66; Knapp 1986. -/
public noncomputable section
namespace PaperLib
open scoped BigOperators Nat Real NumberField RealInnerProductSpace
/-! ## Section 1: CM Twisted Euler Product, Mass-Ratio Model, and Genuine `mass` Asymptotics -/
section UnramifiedTwistedEuler
variable (K : Type*) [Field K] [NumberField K] [NumberField.IsCMField K]
/-- Archimedean unit-sphere volume `Vol(S^{2M - 1}) = 2 π^M / (M - 1)!` (meaningful for `1 ≤ M`). -/
@[expose] def unitarySphereVol (M : ℕ) : ℝ := 2 * Real.pi ^ M / ((M - 1).factorial : ℝ)
/-- Positivity and reciprocal identity `2 / Vol(S^{2M - 1}) = (M - 1)! / π^M` for `1 ≤ M`. -/
theorem unitarySphereVol_pos_and_two_div {M : ℕ} (hM : 1 ≤ M) :
    0 < unitarySphereVol M ∧ 2 / unitarySphereVol M = ((M - 1).factorial : ℝ) / Real.pi ^ M := by
  rcases Nat.exists_eq_add_of_le' hM with ⟨m, rfl⟩; unfold unitarySphereVol
  refine ⟨by positivity, ?_⟩
  field_simp [pow_ne_zero (m + 1) Real.pi_ne_zero, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
private lemma rpow_neg_le_pow_half {q : ℕ} (hq : 1 < q) {a : ℝ} {b : ℕ} (hab : (b : ℝ) ≤ a) :
    (q : ℝ) ^ (-a) ≤ (1 / 2 : ℝ) ^ b := by
  have h2q : (2 : ℝ) ≤ q := by exact_mod_cast (by omega : 2 ≤ q)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h2q (by linarith)).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : -a ≤ -(b : ℝ))).trans_eq
      (by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]))
private lemma abs_neg_one_pow_mul (M : ℕ) {x : ℝ} (hx : 0 ≤ x) : |(-1 : ℝ) ^ M * x| = x := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hx]
private lemma abs_log_one_sub_le_inv_mul {x c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hx : |x| ≤ c) :
    |Real.log (1 - x)| ≤ (1 - c)⁻¹ * |x| := by
  have hx1 : 0 < 1 - x := by linarith [(abs_le.mp hx).2]
  have hmul : |x| ≤ (1 - c)⁻¹ * |x| :=
    le_mul_of_one_le_left (abs_nonneg x) ((one_le_inv₀ (by linarith)).mpr (by linarith))
  have hup := Real.log_le_sub_one_of_pos (inv_pos.mpr hx1)
  rw [Real.log_inv, show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [hx1.ne']; ring] at hup
  have h2 : x / (1 - x) ≤ (1 - c)⁻¹ * |x| := by
    rw [← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right (le_abs_self x) hx1.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg x) (by linarith) (by linarith [(abs_le.mp hx).2]))
  rw [abs_le]; exact ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hx1, neg_le_abs x]⟩
private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos); rw [Real.log_inv] at h1
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [show 1 - (1 + x)⁻¹ = x / (1 + x) by field_simp [hpos.ne']; ring]
    exact div_le_div_of_nonneg_left hx0 hpos (by linarith)
  linarith
end UnramifiedTwistedEuler
/-- Explicit Stirling logarithmic term `n log n - n + (1 / 2) log (2π n)` for `log n!`. -/
@[expose] def stirlingFactorialLog (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log n - n + (1 / 2 : ℝ) * Real.log (2 * Real.pi * n)
private lemma sum_Icc_one_add_real (k m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, ((k : ℝ) + j) = (m : ℝ) * ((k : ℝ) + ((m : ℝ) + 1) / 2) := by
  induction m with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring
/-- Logarithmic rank-shift remainder `log ((k + m - 1)! / ((k - 1)! * k^m))`. -/
@[expose] def rankShiftLogRemainder (k m : ℕ) : ℝ :=
  Real.log (((k + m - 1).factorial : ℝ) / (((k - 1).factorial : ℝ) * (k : ℝ) ^ m))
/-- Zero-shift normalization `rankShiftLogRemainder k 0 = 0`. -/
@[simp] theorem rankShiftLogRemainder_zero (k : ℕ) : rankShiftLogRemainder k 0 = 0 := by
  unfold rankShiftLogRemainder; simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))]
/-- Two-sided quadratic bounds on `rankShiftLogRemainder k m` for `1 ≤ k` (and `m ≤ k`). -/
theorem rankShiftLogRemainder_bounds {k m : ℕ} (hk : 1 ≤ k) :
    0 ≤ rankShiftLogRemainder k m ∧
      rankShiftLogRemainder k m ≤ (m : ℝ) * ((m : ℝ) - 1) / (2 * (k : ℝ)) ∧
      (m ≤ k → (m : ℝ) * ((m : ℝ) - 1) / (4 * (k : ℝ)) ≤ rankShiftLogRemainder k m) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hprod : ((k + m - 1).factorial : ℝ) / (((k - 1).factorial : ℝ) * (k : ℝ) ^ m) =
      ∏ r ∈ Finset.range m, (1 + (r : ℝ) / (k : ℝ)) := by induction m with
    | zero => simp [Nat.factorial_ne_zero]
    | succ m ih =>
      rw [Finset.prod_range_succ, ← ih, show k + (m + 1) - 1 = (k + m - 1) + 1 by omega,
        Nat.factorial_succ, Nat.cast_mul, pow_succ, show ((k + m - 1 + 1 : ℕ) : ℝ) = (k : ℝ) + m
          by exact_mod_cast (by omega : k + m - 1 + 1 = k + m)]
      field_simp [hk_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))]
  have hsum_r : ∀ t : ℕ, ∑ r ∈ Finset.range t, (r : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := fun t ↦ by
    induction t with | zero => simp | succ t ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [rankShiftLogRemainder, hprod, Real.log_prod fun r _ ↦ by positivity]
  have hlow0 : 0 ≤ ∑ r ∈ Finset.range m, Real.log (1 + (r : ℝ) / k) := Finset.sum_nonneg fun r _ ↦
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hup : ∑ r ∈ Finset.range m, Real.log (1 + (r : ℝ) / k) ≤
      ∑ r ∈ Finset.range m, (r : ℝ) / k := Finset.sum_le_sum fun r _ ↦ by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (r : ℝ) / k)]
  refine ⟨hlow0, hup.trans_eq (by rw [← Finset.sum_div, hsum_r]; ring), fun hmk ↦ (show (m : ℝ) *
      ((m : ℝ) - 1) / (4 * (k : ℝ)) = ∑ r ∈ Finset.range m, ((r : ℝ) / k) / 2 by
    rw [← Finset.sum_div, ← Finset.sum_div, hsum_r]; ring).trans_le (Finset.sum_le_sum fun r hr ↦
      half_le_log_one_add (by positivity)
        ((div_le_one hk_pos).mpr (by exact_mod_cast (Finset.mem_range.mp hr).le.trans hmk)))⟩
/-! ## Section 2: Signature-`(P, Q)` Fibrations, Adelic Matching, and Quotient Identities -/
/-- Uniform archimedean signature vector on `Fin P ⊕ Fin Q`: `+1` on `Fin P`, `-1` on `Fin Q`. -/
@[expose] def signatureSigns (P Q : ℕ) : Fin P ⊕ Fin Q → ℤˣ := Sum.elim 1 (-1)
/-- Positive-block evaluation of `signatureSigns`. -/
@[simp] theorem signatureSigns_inl (P Q : ℕ) (i : Fin P) : signatureSigns P Q (Sum.inl i) = 1 := rfl
/-- Negative-block evaluation of `signatureSigns`. -/
@[simp] theorem signatureSigns_inr (P Q : ℕ) (j : Fin Q) :
    signatureSigns P Q (Sum.inr j) = -1 := rfl
/-- Standard diagonal Hermitian sesquilinear form of signature `(P, Q)` on `Fin P ⊕ Fin Q → K`. -/
@[expose] def diagHermitianSesqForm (K : Type*) [Field K] [NumberField K] [NumberField.IsCMField K]
    (P Q : ℕ) : (Fin P ⊕ Fin Q → K) →ₛₗ[starRingEnd K] (Fin P ⊕ Fin Q → K) →ₗ[K] K where
  toFun x :=
    { toFun := fun y ↦ ∑ i : Fin P ⊕ Fin Q, star (x i) * ((signatureSigns P Q i : ℤ) : K) * y i
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        change ∑ i, star (x i) * ((signatureSigns P Q i : ℤ) : K) * (c * y i) =
          c * ∑ i, star (x i) * ((signatureSigns P Q i : ℤ) : K) * y i
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun y ↦ by
    change ∑ i, star (c * x i) * ((signatureSigns P Q i : ℤ) : K) * y i =
      star c * ∑ i, star (x i) * ((signatureSigns P Q i : ℤ) : K) * y i
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul]; ring
/-- Every signature `(P, Q)` with `P ≥ 2` lies in the Weil-convergent rank-1 Siegel--Weil regime. -/
theorem signature_siegelWeil_convergent {P Q : ℕ} (hP : 2 ≤ P) :
    UnitarySiegelWeil.classifySiegelWeilRegime (P + Q) (min P Q) 1 = .convergent := by
  rw [UnitarySiegelWeil.classifySiegelWeilRegime_eq_convergent_iff,
    UnitarySiegelWeil.isWeilConvergent_iff]; right; have := min_le_right P Q; omega
/-! ## Section 3: Harish-Chandra Formal Degree vs Compact `U(p) × U(q)` Weyl Dimension Ratio -/
section HarishChandraFormalDegreeRatio
open PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
/-- Block signature `ε : Fin (p + q) → ℤˣ`: `+1` on the first `p`, `-1` on the last `q`. -/
@[expose] def blockSignature (p q : ℕ) : Fin (p + q) → ℤˣ := fun i ↦ if i.1 < p then 1 else -1
/-- Positive-block evaluation of `blockSignature`. -/
@[simp] theorem blockSignature_castAdd (p q : ℕ) (a : Fin p) :
    blockSignature p q (Fin.castAdd q a) = 1 := by unfold blockSignature; simp [a.isLt]
/-- Negative-block evaluation of `blockSignature`. -/
@[simp] theorem blockSignature_natAdd (p q : ℕ) (b : Fin q) :
    blockSignature p q (Fin.natAdd p b) = -1 := by unfold blockSignature; simp
/-- Signed Weyl dimension polynomial `∏_{i < j} (lam i - lam j) / ∏_{r < p + q} r!`. -/
@[expose] def hcFormalDegreePoly (p q : ℕ) (lam : Fin (p + q) → ℤ) : ℝ :=
  (∏ i : Fin (p + q), ∏ j ∈ Finset.Ioi i, (lam i - lam j : ℝ)) /
    ∏ r ∈ Finset.range (p + q), (r.factorial : ℝ)
/-- Compact `U(p) × U(q)` Weyl dimension product `dim V_p(lam|_p) * dim V_q(lam|_q)`. -/
@[expose] def compactBlockWeylDim (p q : ℕ) (lam : Fin (p + q) → ℤ) : ℝ :=
  ((∏ a : Fin p, ∏ a' ∈ Finset.Ioi a, (lam (Fin.castAdd q a) - lam (Fin.castAdd q a') : ℝ)) /
    ∏ r ∈ Finset.range p, (r.factorial : ℝ)) *
  ((∏ b : Fin q, ∏ b' ∈ Finset.Ioi b, (lam (Fin.natAdd p b) - lam (Fin.natAdd p b') : ℝ)) /
    ∏ r ∈ Finset.range q, (r.factorial : ℝ))
/-- Positive roots `Δ⁺(A_{n-1}) = {e_i - e_j | i < j}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def typeAPosRoots (n : ℕ) : Finset (EuclideanSpace ℝ (Fin n)) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image fun p ↦
    EuclideanSpace.single p.1 (1 : ℝ) - EuclideanSpace.single p.2 (1 : ℝ)
private lemma fac_prod_pos (m : ℕ) : (0 : ℝ) < ∏ r ∈ Finset.range m, (r.factorial : ℝ) :=
  Finset.prod_pos fun r _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos r)
private lemma fac_range_add_split (k t : ℕ) :
    (∏ r ∈ Finset.range (k + t), (r.factorial : ℝ)) =
      (∏ r ∈ Finset.range k, (r.factorial : ℝ)) *
        ∏ j ∈ Finset.Icc 1 t, ((k + j - 1).factorial : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih => rw [← Nat.add_assoc, Finset.prod_range_succ, ih, Finset.prod_Icc_succ_top (by
      omega), show k + (t + 1) - 1 = k + t by omega]; ring
private lemma delta_le_half_and_cross_bound {k m : ℕ} (hk : max 3 (2 * m) ≤ k)
    {gap Δ : ℝ} (hgap : 0 < gap) (hΔ0 : 0 ≤ Δ) (hΔ_rate : Δ / gap ≤ (m : ℝ) ^ 2 / ((k : ℝ) ^ 3)) :
    Δ ≤ gap / 2 ∧ (((k + m : ℕ) : ℝ) ^ 2 / 2) * (Δ / gap) ≤ 2 * (m : ℝ) ^ 2 / (k : ℝ) := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_left _ _) hk
  have h2m : 2 * (m : ℝ) ≤ k := by exact_mod_cast le_trans (le_max_right _ _) hk
  have hk2 : 4 * (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
  have hm2k3 : 2 * (m : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
  have hhalf : Δ / gap ≤ 1 / 2 := hΔ_rate.trans ((div_le_div_iff₀ (by positivity)
    (by norm_num)).mpr (by linarith))
  exact ⟨by linarith [(div_le_iff₀ hgap).mp hhalf], (mul_le_mul (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by push_cast; linarith : ((k + m : ℕ) : ℝ) ≤ 2 * k) 2)
    (by norm_num)) hΔ_rate (div_nonneg hΔ0 hgap.le) (by positivity)).trans_eq (by
    field_simp [show (k : ℝ) ≠ 0 by positivity])⟩
/-! ## Section 4: Concrete Ground Realizations and Sharpness Counterexamples -/
/-- Sharpness (c): `rankShiftLogRemainder (2 * m) m` diverges along the linear regime `k = 2m`. -/
theorem rankShiftLogRemainder_unbounded_of_linear_regime (B : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ B < rankShiftLogRemainder (2 * m) m := by
  let m : ℕ := max 2 (Nat.ceil (8 * max B 0) + 2); have hm_ge : 8 * max B 0 + 2 ≤ (m : ℝ) := by
    have hceil : ((Nat.ceil (8 * max B 0) + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast le_max_right 2 _
    push_cast at hceil; linarith [Nat.le_ceil (8 * max B 0)]
  have hlow := (rankShiftLogRemainder_bounds (k := 2 * m) (m := m) (by omega)).2.2 (by omega)
  rw [show (m : ℝ) * ((m : ℝ) - 1) / (4 * ((2 * m : ℕ) : ℝ)) = ((m : ℝ) - 1) / 8 by
    push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]; ring] at hlow
  exact ⟨m, le_max_left _ _, by linarith [le_max_left B 0]⟩
end HarishChandraFormalDegreeRatio
end PaperLib
end

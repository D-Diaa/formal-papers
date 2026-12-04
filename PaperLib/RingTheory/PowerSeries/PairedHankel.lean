module

public import PaperLib.RingTheory.PowerSeries.StieltjesHankel

/-!
# Paired Hankel Reconstruction and Formal Power Series Uniqueness

This module establishes explicit reconstruction of nondegenerate Stieltjes continued-fraction
coefficients from paired nonvanishing ordinary and `1`-shifted Hankel determinant sequences over a
field, together with uniqueness of formal power series from paired nonvanishing Hankel determinants
over an integral domain, under standard Lean axioms.

## Main declarations

* `PowerSeries.pairedStieltjesCoeff`, `PowerSeries.pairedStieltjesCoeff_ne_zero`: explicit
  telescoping Stieltjes coefficient reconstruction from paired Hankel determinant sequences.
* `PowerSeries.shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_zero`,
  `PowerSeries.shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_one`,
  `PowerSeries.eq_pairedStieltjesCoeff_of_shiftedHankelDet_eq`: existence and uniqueness of
  nondegenerate Stieltjes coefficients realizing prescribed paired Hankel determinants.
* `PowerSeries.eq_of_shiftedHankelDet_eq`,
  `PowerSeries.eq_stieltjesFraction_pairedStieltjesCoeff`: uniqueness of formal power series from
  paired nonvanishing Hankel determinants over any integral domain and canonical S-fraction
  realization over any field.
* `PowerSeries.pairedStieltjesCoeff_const_one_rat`,
  `PowerSeries.exists_ne_stieltjesFraction_same_zero_hankel`: concrete Catalan reconstruction and
  ordinary-Hankel nonuniqueness sharpness witnesses.
-/

public section

open scoped PowerSeries Matrix

namespace PowerSeries

section PairedReconstruction

/-- Explicit Stieltjes coefficient sequence reconstructed from paired Hankel determinant sequences
`H` and `K`: `c 0 = H 1`, `c (2*n + 1) = (H n * K (n + 1)) / (H (n + 1) * K n)`, and
`c (2*n + 2) = (H (n + 2) * K n) / (H (n + 1) * K (n + 1))`. -/
def pairedStieltjesCoeff {F : Type*} [Field F] (H K : ℕ → F) (k : ℕ) : F :=
  if k = 0 then H 1
  else if k % 2 = 1 then (H (k / 2) * K (k / 2 + 1)) / (H (k / 2 + 1) * K (k / 2))
  else (H (k / 2 + 1) * K (k / 2 - 1)) / (H (k / 2) * K (k / 2))

section FieldRecon

variable {F : Type*} [Field F]

/-- Definitional expansion of `PowerSeries.pairedStieltjesCoeff`. -/
theorem pairedStieltjesCoeff_def (H K : ℕ → F) (k : ℕ) :
    pairedStieltjesCoeff H K k =
      if k = 0 then H 1
      else if k % 2 = 1 then (H (k / 2) * K (k / 2 + 1)) / (H (k / 2 + 1) * K (k / 2))
      else (H (k / 2 + 1) * K (k / 2 - 1)) / (H (k / 2) * K (k / 2)) := by rfl

/-- Constant term `c_0 = H_1` of `PowerSeries.pairedStieltjesCoeff`. -/
@[simp, grind =]
theorem pairedStieltjesCoeff_zero (H K : ℕ → F) : pairedStieltjesCoeff H K 0 = H 1 := by rfl

/-- Odd index `c_{2n+1} = H_n K_{n+1} / (H_{n+1} K_n)` of `PowerSeries.pairedStieltjesCoeff`. -/
@[simp, grind =]
theorem pairedStieltjesCoeff_two_mul_add_one (H K : ℕ → F) (n : ℕ) :
    pairedStieltjesCoeff H K (2 * n + 1) = (H n * K (n + 1)) / (H (n + 1) * K n) := by
  rw [pairedStieltjesCoeff_def, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp [show (2 * n + 1) / 2 = n by omega]

/-- Even index `c_{2n+2} = H_{n+2} K_n / (H_{n+1} K_{n+1})` of `pairedStieltjesCoeff`. -/
@[simp, grind =]
theorem pairedStieltjesCoeff_two_mul_add_two (H K : ℕ → F) (n : ℕ) :
    pairedStieltjesCoeff H K (2 * n + 2) = (H (n + 2) * K n) / (H (n + 1) * K (n + 1)) := by
  rw [pairedStieltjesCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp [show (2 * n + 2) / 2 = n + 1 by omega]

/-- 1-based odd-index formula `c_{2n-1} = H_{n-1} K_n / (H_n K_{n-1})` (`1 ≤ n`). -/
theorem pairedStieltjesCoeff_two_mul_sub_one (H K : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    pairedStieltjesCoeff H K (2 * n - 1) = (H (n - 1) * K n) / (H n * K (n - 1)) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [show 2 * (1 + m) - 1 = 2 * m + 1 by omega, show 1 + m - 1 = m by omega,
    show 1 + m = m + 1 by omega, pairedStieltjesCoeff_two_mul_add_one]

/-- 1-based even-index formula `c_{2n} = H_{n+1} K_{n-1} / (H_n K_n)` (`1 ≤ n`). -/
theorem pairedStieltjesCoeff_two_mul (H K : ℕ → F) {n : ℕ} (hn : 1 ≤ n) :
    pairedStieltjesCoeff H K (2 * n) = (H (n + 1) * K (n - 1)) / (H n * K n) := by
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  rw [show 2 * (1 + m) = 2 * m + 2 by omega, show 1 + m - 1 = m by omega,
    show 1 + m = m + 1 by omega, pairedStieltjesCoeff_two_mul_add_two]

private lemma all_ne_zero_of_one_le {H K : ℕ → F} (hH0 : H 0 = 1) (hK0 : K 0 = 1)
    (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (n : ℕ) : H n ≠ 0 ∧ K n ≠ 0 := by
  cases n with
  | zero => simp [hH0, hK0]
  | succ m => exact mul_ne_zero_iff.mp (hHK (m + 1) (Nat.succ_pos m))

/-- Every reconstructed coefficient `pairedStieltjesCoeff H K k` is nonzero when `H 0 = K 0 = 1`
and `H n * K n ≠ 0` for all `n ≥ 1`. -/
theorem pairedStieltjesCoeff_ne_zero {H K : ℕ → F} (hH0 : H 0 = 1) (hK0 : K 0 = 1)
    (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (k : ℕ) :
    pairedStieltjesCoeff H K k ≠ 0 := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · cases m with
    | zero =>
      rw [show k = 0 by omega, pairedStieltjesCoeff_zero]
      exact (hall 1).1
    | succ t =>
      rw [show k = 2 * t + 2 by omega, pairedStieltjesCoeff_two_mul_add_two]
      exact div_ne_zero (mul_ne_zero (hall (t + 2)).1 (hall t).2)
        (mul_ne_zero (hall (t + 1)).1 (hall (t + 1)).2)
  · rw [hm, pairedStieltjesCoeff_two_mul_add_one]
    exact div_ne_zero (mul_ne_zero (hall m).1 (hall (m + 1)).2)
      (mul_ne_zero (hall (m + 1)).1 (hall m).2)

private lemma prod_pairedStieltjesCoeff_even {H K : ℕ → F} (hH0 : H 0 = 1) (hK0 : K 0 = 1)
    (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (r : ℕ) :
    ∏ k ∈ Finset.range (2 * r + 1), pairedStieltjesCoeff H K k = H (r + 1) / H r := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  induction r with
  | zero => simp [hH0]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, pairedStieltjesCoeff_two_mul_add_one,
      pairedStieltjesCoeff_two_mul_add_two]
    have hHm : H m ≠ 0 := (hall m).1
    have hKm : K m ≠ 0 := (hall m).2
    have hHm1 : H (m + 1) ≠ 0 := (hall (m + 1)).1
    have hKm1 : K (m + 1) ≠ 0 := (hall (m + 1)).2
    field_simp

private lemma prod_pairedStieltjesCoeff_odd {H K : ℕ → F} (hH0 : H 0 = 1) (hK0 : K 0 = 1)
    (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (r : ℕ) :
    ∏ k ∈ Finset.range (2 * r + 2), pairedStieltjesCoeff H K k = K (r + 1) / K r := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  rw [Finset.prod_range_succ, prod_pairedStieltjesCoeff_even hH0 hK0 hHK r,
    pairedStieltjesCoeff_two_mul_add_one]
  have hHr : H r ≠ 0 := (hall r).1
  have hKr : K r ≠ 0 := (hall r).2
  have hHr1 : H (r + 1) ≠ 0 := (hall (r + 1)).1
  field_simp

/-- Realization of ordinary Hankel determinants by
`stieltjesFraction (pairedStieltjesCoeff H K)`. -/
theorem shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_zero {H K : ℕ → F}
    (hH0 : H 0 = 1) (hK0 : K 0 = 1) (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction (pairedStieltjesCoeff H K)) 0 n = H n := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  rw [shiftedHankelDet_stieltjesFraction_zero_prod]
  induction n with
  | zero => simp [hH0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, prod_pairedStieltjesCoeff_even hH0 hK0 hHK m]
    have hm := (hall m).1
    field_simp

/-- Realization of 1-shifted Hankel determinants by
`stieltjesFraction (pairedStieltjesCoeff H K)`. -/
theorem shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_one {H K : ℕ → F}
    (hH0 : H 0 = 1) (hK0 : K 0 = 1) (hHK : ∀ n ≥ 1, H n * K n ≠ 0) (n : ℕ) :
    shiftedHankelDet (stieltjesFraction (pairedStieltjesCoeff H K)) 1 n = K n := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  rw [shiftedHankelDet_stieltjesFraction_one_prod]
  induction n with
  | zero => simp [hK0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, prod_pairedStieltjesCoeff_odd hH0 hK0 hHK m]
    have hm := (hall m).2
    field_simp

/-- Uniqueness of Stieltjes coefficients from paired nonvanishing Hankel determinants over a
field `F`. -/
theorem eq_pairedStieltjesCoeff_of_shiftedHankelDet_eq {H K c' : ℕ → F}
    (hH0 : H 0 = 1) (hK0 : K 0 = 1) (hHK : ∀ n ≥ 1, H n * K n ≠ 0)
    (hH : ∀ n, shiftedHankelDet (stieltjesFraction c') 0 n = H n)
    (hK : ∀ n, shiftedHankelDet (stieltjesFraction c') 1 n = K n) (k : ℕ) :
    c' k = pairedStieltjesCoeff H K k := by
  have hall := all_ne_zero_of_one_le hH0 hK0 hHK
  have hprod_even : ∀ r : ℕ, ∏ j ∈ Finset.range (2 * r + 1), c' j = H (r + 1) / H r := by
    intro r
    have h0 := hH r
    have h1 := hH (r + 1)
    rw [shiftedHankelDet_stieltjesFraction_zero_prod] at h0 h1
    rw [Finset.prod_range_succ, h0] at h1
    exact eq_div_of_mul_eq (hall r).1 (by rw [mul_comm]; exact h1)
  have hprod_odd : ∀ r : ℕ, ∏ j ∈ Finset.range (2 * r + 2), c' j = K (r + 1) / K r := by
    intro r
    have h0 := hK r
    have h1 := hK (r + 1)
    rw [shiftedHankelDet_stieltjesFraction_one_prod] at h0 h1
    rw [Finset.prod_range_succ, h0] at h1
    exact eq_div_of_mul_eq (hall r).2 (by rw [mul_comm]; exact h1)
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · cases m with
    | zero => simpa [show k = 0 by omega, hH0] using hprod_even 0
    | succ t =>
      have hk2 : k = 2 * t + 2 := by omega
      have h1 := hprod_odd t
      have h2 := hprod_even (t + 1)
      rw [show 2 * (t + 1) + 1 = (2 * t + 2) + 1 by omega, Finset.prod_range_succ, h1] at h2
      have htK : K t ≠ 0 := (hall t).2
      have ht1H : H (t + 1) ≠ 0 := (hall (t + 1)).1
      have ht1K : K (t + 1) ≠ 0 := (hall (t + 1)).2
      have hne : K (t + 1) / K t ≠ 0 := div_ne_zero ht1K htK
      have hc' : c' (2 * t + 2) = (H (t + 2) / H (t + 1)) / (K (t + 1) / K t) :=
        eq_div_of_mul_eq hne (by rw [mul_comm]; exact h2)
      rw [hk2, pairedStieltjesCoeff_two_mul_add_two, hc']
      field_simp
  · have h0 := hprod_even m
    have h1 := hprod_odd m
    rw [Finset.prod_range_succ, h0] at h1
    have hmH : H m ≠ 0 := (hall m).1
    have hmK : K m ≠ 0 := (hall m).2
    have hm1H : H (m + 1) ≠ 0 := (hall (m + 1)).1
    have hne : H (m + 1) / H m ≠ 0 := div_ne_zero hm1H hmH
    have hc' : c' (2 * m + 1) = (K (m + 1) / K m) / (H (m + 1) / H m) :=
      eq_div_of_mul_eq hne (by rw [mul_comm]; exact h1)
    rw [hm, pairedStieltjesCoeff_two_mul_add_one, hc']
    field_simp

end FieldRecon

section DomainSeriesUniqueness

private lemma det_updateRow_last_eq_add_mul {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (δ : R) :
    (M.updateRow (Fin.last n) (M (Fin.last n) + δ • Pi.single (Fin.last n) 1)).det =
      M.det + δ * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_right_inj, Matrix.det_updateRow_smul,
    Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hup : (M.updateRow (Fin.last n) (Pi.single (Fin.last n) (1 : R))).submatrix
        Fin.castSucc Fin.castSucc = M.submatrix Fin.castSucc Fin.castSucc := by
      ext i j
      simp
    simp [hup, ← two_mul, pow_mul]
  · intro j _ hj
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · simp

private lemma shiftedHankelDet_sub_eq_of_coeff_lt {R : Type*} [CommRing R]
    {G₁ G₂ : R⟦X⟧} (s m : ℕ)
    (hprev : ∀ k < s + 2 * m, coeff k G₁ = coeff k G₂) :
    shiftedHankelDet G₂ s (m + 1) - shiftedHankelDet G₁ s (m + 1) =
      (coeff (s + 2 * m) G₂ - coeff (s + 2 * m) G₁) * shiftedHankelDet G₁ s m := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := shiftedHankelMatrix G₁ s (m + 1)
  have hM2 : shiftedHankelMatrix G₂ s (m + 1) =
      M.updateRow (Fin.last m)
        (M (Fin.last m) + (coeff (s + 2 * m) G₂ - coeff (s + 2 * m) G₁) •
          Pi.single (Fin.last m) 1) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      by_cases hj : j = Fin.last m
      · subst hj
        simp [M, two_mul, add_assoc]
      · have hjlt : (j : ℕ) < m := Fin.val_lt_last hj
        simp [M, hj, hprev _ (by omega : s + m + (j : ℕ) < s + 2 * m)]
    · have hilt : (i : ℕ) < m := Fin.val_lt_last hi
      have hjle : (j : ℕ) ≤ m := Fin.is_le j
      simp [M, hi, hprev _ (by omega : s + (i : ℕ) + (j : ℕ) < s + 2 * m)]
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = shiftedHankelMatrix G₁ s m := by
    ext i j; simp [M]
  rw [shiftedHankelDet_def, shiftedHankelDet_def, hM2, det_updateRow_last_eq_add_mul, hsub,
    shiftedHankelDet_def]
  dsimp only [M]
  rw [← shiftedHankelDet_def]
  ring

/-- **Uniqueness of formal power series from paired nonvanishing Hankel determinants**:
over an integral domain `R`, if `G₁, G₂ : R⟦X⟧` have identical and nonvanishing ordinary and
`1`-shifted Hankel determinants at all positive orders `n ≥ 1`, then `G₁ = G₂`. -/
theorem eq_of_shiftedHankelDet_eq {R : Type*} [CommRing R] [IsDomain R]
    {G₁ G₂ : R⟦X⟧}
    (h0 : ∀ n ≥ 1, shiftedHankelDet G₁ 0 n = shiftedHankelDet G₂ 0 n)
    (h1 : ∀ n ≥ 1, shiftedHankelDet G₁ 1 n = shiftedHankelDet G₂ 1 n)
    (hn0 : ∀ n ≥ 1, shiftedHankelDet G₁ 0 n ≠ 0)
    (hn1 : ∀ n ≥ 1, shiftedHankelDet G₁ 1 n ≠ 0) :
    G₁ = G₂ := by
  ext k
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hkm : m + m = 2 * m := by omega
    rw [hkm]
    have hdiff := shiftedHankelDet_sub_eq_of_coeff_lt (G₁ := G₁) (G₂ := G₂) 0 m fun j hj ↦
      ih j (by omega)
    rw [h0 (m + 1) (Nat.succ_pos m), sub_self, zero_add] at hdiff
    have hne : shiftedHankelDet G₁ 0 m ≠ 0 := by
      cases m with | zero => simp | succ t => exact hn0 (t + 1) (Nat.succ_pos t)
    rcases mul_eq_zero.mp hdiff.symm with hsub | hz
    · exact (sub_eq_zero.mp hsub).symm
    · exact absurd hz hne
  · subst hm
    have hdiff := shiftedHankelDet_sub_eq_of_coeff_lt (G₁ := G₁) (G₂ := G₂) 1 m fun j hj ↦
      ih j (by omega)
    rw [h1 (m + 1) (Nat.succ_pos m), sub_self, add_comm 1 (2 * m)] at hdiff
    have hne : shiftedHankelDet G₁ 1 m ≠ 0 := by
      cases m with | zero => simp | succ t => exact hn1 (t + 1) (Nat.succ_pos t)
    rcases mul_eq_zero.mp hdiff.symm with hsub | hz
    · exact (sub_eq_zero.mp hsub).symm
    · exact absurd hz hne

/-- Over any field `F`, every formal power series `G` whose ordinary and `1`-shifted Hankel
determinants never vanish equals `stieltjesFraction (pairedStieltjesCoeff ...)`. -/
theorem eq_stieltjesFraction_pairedStieltjesCoeff {F : Type*} [Field F] {G : F⟦X⟧}
    (hn0 : ∀ n ≥ 1, shiftedHankelDet G 0 n ≠ 0)
    (hn1 : ∀ n ≥ 1, shiftedHankelDet G 1 n ≠ 0) :
    G = stieltjesFraction
      (pairedStieltjesCoeff (shiftedHankelDet G 0) (shiftedHankelDet G 1)) := by
  have hHK : ∀ n ≥ 1, shiftedHankelDet G 0 n * shiftedHankelDet G 1 n ≠ 0 := fun n hn ↦
    mul_ne_zero (hn0 n hn) (hn1 n hn)
  refine eq_of_shiftedHankelDet_eq (fun n _ ↦ ?_) (fun n _ ↦ ?_) hn0 hn1
  · exact (shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_zero
      (shiftedHankelDet_zero G 0) (shiftedHankelDet_zero G 1) hHK n).symm
  · exact (shiftedHankelDet_stieltjesFraction_pairedStieltjesCoeff_one
      (shiftedHankelDet_zero G 0) (shiftedHankelDet_zero G 1) hHK n).symm

end DomainSeriesUniqueness

section Witnesses

/-- Concrete Catalan witness over `ℚ`: paired reconstruction from constant unit sequences
`H_n = K_n = 1` recovers `c_k = 1` for all `k`. -/
theorem pairedStieltjesCoeff_const_one_rat (k : ℕ) :
    pairedStieltjesCoeff (fun _ : ℕ ↦ (1 : ℚ)) (fun _ : ℕ ↦ (1 : ℚ)) k = 1 := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · cases m with
    | zero => simp [show k = 0 by omega]
    | succ t => simp [show k = 2 * t + 2 by omega]
  · simp [hm]

/-- Sharpness of the `1`-shifted hypothesis in `eq_of_shiftedHankelDet_eq`: over `ℚ`, the two
distinct S-fractions with `c = (1, 1, 1, ...)` and `c' = (1, 2, 1/2, 1, 1, ...)` share all
nonvanishing ordinary Hankel determinants `h_{n, 0} = 1` yet differ at degree `1`. -/
theorem exists_ne_stieltjesFraction_same_zero_hankel :
    let c₁ : ℕ → ℚ := fun _ ↦ 1
    let c₂ : ℕ → ℚ := fun k ↦ if k = 1 then 2 else if k = 2 then 1 / 2 else 1
    stieltjesFraction c₁ ≠ stieltjesFraction c₂ ∧
      (∀ n, shiftedHankelDet (stieltjesFraction c₁) 0 n = 1) ∧
      (∀ n, shiftedHankelDet (stieltjesFraction c₂) 0 n = 1) := by
  intro c₁ c₂
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h1 := congrArg (coeff 1) heq
    rw [coeff_one_stieltjesFraction, coeff_one_stieltjesFraction] at h1
    norm_num [c₁, c₂] at h1
  · intro n
    rw [shiftedHankelDet_stieltjesFraction_zero]
    simp [c₁]
  · intro n
    rw [shiftedHankelDet_stieltjesFraction_zero]
    have h0 : c₂ 0 = 1 := by simp [c₂]
    rw [h0, one_pow, one_mul]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    by_cases hjeq : j = 1
    · subst hjeq
      norm_num [c₂]
    · have h1 : c₂ (2 * j - 1) = 1 := by simp [c₂, show 2 * j - 1 ≠ 1 by omega,
        show 2 * j - 1 ≠ 2 by omega]
      have h2 : c₂ (2 * j) = 1 := by simp [c₂, show 2 * j ≠ 1 by omega, show 2 * j ≠ 2 by omega]
      rw [h1, h2, mul_one, one_pow]

end Witnesses

end PairedReconstruction

end PowerSeries

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SmoothDivision

/-!
# `T`-adic Annulus Division and Companion Relations for `A_{e-1}` Node Rings

Building on the weighted `T`-adic submodule `nodeWeightedMem` and boundary coefficient lemmas in
`SmoothDivision`, this file proves the full `T`-adic division algorithm and companion-matrix
relations for `nodeSubring K e`:

* `AlgebraicGeometry.nodeWeighted_div_span`: exact `T`-adic annulus division in `R_Δ`.
* `AlgebraicGeometry.nodeSubring_boundary_data`: boundary orders `(vL, mL, vR, mR)`
  and strict slope inequalities for any nonzero `h ∈ nodeSubring K e`.
* `AlgebraicGeometry.nodeSubring_exists_dep`: `K⟦T⟧`-linear dependence modulo `h` for any
  `N > (mL + mR).toNat` elements of `nodeSubring K e`.
* `AlgebraicGeometry.nodeSubring_companion_relation`: companion relations for multiplication by
  `U = X^e` modulo `h` in `nodeSubring K e`.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

section NodeAnnulusDivision

variable {K : Type u} [Field K]

/-- Single-step boundary division in `R_Δ`: for `h ∈ R_Δ` with nonzero `nodeLeadCoeff` at `mL`
and `-mR` and vanishing on `-mR < s < mL`, every `w ∈ R_Δ` can be reduced modulo `R_0 * h` to
a `K`-linear combination of `{ nodeWeightedBasisElem K e Δ (-mR + j) | j < (mL + mR).toNat }`
plus `X * w'` with `w' ∈ R_Δ`. -/
private theorem nodeWeighted_one_step {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hstrict : (mL + mR = 0 ∧ Δ = (e : ℤ) * mL) ∨
      (0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL))
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (hLne : nodeLeadCoeff e Δ h mL ≠ 0)
    (hRne : nodeLeadCoeff e Δ h (-mR) ≠ 0)
    (w : PowerSeries (LaurentSeries K)) (hw : nodeWeightedMem e Δ w) :
    ∃ (q₀ : PowerSeries (LaurentSeries K)) (c₀ : Fin (mL + mR).toNat → K)
      (w' : PowerSeries (LaurentSeries K)),
      nodeWeightedMem e 0 q₀ ∧ nodeWeightedMem e Δ w' ∧
      w = (∑ j : Fin (mL + mR).toNat,
            PowerSeries.C (HahnSeries.C (c₀ j)) *
              nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) +
          q₀ * h + PowerSeries.X * w' ∧
      (∀ hpos : 0 < (mL + mR).toNat,
        c₀ ⟨0, hpos⟩ = nodeLeadCoeff e Δ w (-mR) -
          (nodeLeadCoeff e Δ w mL / nodeLeadCoeff e Δ h mL) * nodeLeadCoeff e Δ h (-mR)) := by
  let aPlus : PowerSeries K := PowerSeries.mk fun r ↦ nodeLeadCoeff e Δ h (mL + (r : ℤ))
  have haPlus_unit : IsUnit aPlus := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [aPlus] using hLne
  let bPlus : PowerSeries K := PowerSeries.mk fun r ↦ nodeLeadCoeff e Δ w (mL + (r : ℤ))
  let pPlus : PowerSeries K := bPlus * (IsUnit.unit haPlus_unit)⁻¹.val
  have hpPlus_mul : pPlus * aPlus = bPlus := by
    dsimp only [pPlus]; rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hpPlus_const : PowerSeries.constantCoeff pPlus =
      nodeLeadCoeff e Δ w mL / nodeLeadCoeff e Δ h mL := by
    have h0 := congrArg PowerSeries.constantCoeff hpPlus_mul
    rw [map_mul] at h0
    have ha0 : PowerSeries.constantCoeff aPlus = nodeLeadCoeff e Δ h mL := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [aPlus]
    have hb0 : PowerSeries.constantCoeff bPlus = nodeLeadCoeff e Δ w mL := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [bPlus]
    rw [ha0, hb0] at h0
    exact eq_div_of_mul_eq hLne h0
  let w₁ : PowerSeries (LaurentSeries K) := w - liftLeftR0 pPlus * h
  have hw₁ : nodeWeightedMem e Δ w₁ :=
    nodeWeightedMem_sub hw (nodeWeightedMem_mul_left (liftLeftR0_mem e pPlus) hh)
  have hw₁_L0 : ∀ n : ℤ, mL ≤ n → nodeLeadCoeff e Δ w₁ n = 0 := by
    intro n hn
    change (PowerSeries.coeff (nodeWeight e Δ n) (w - liftLeftR0 pPlus * h)).coeff n = 0
    rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
    change nodeLeadCoeff e Δ w n = nodeLeadCoeff e Δ (liftLeftR0 pPlus * h) n
    rw [nodeLeadCoeff_liftLeftR0_mul he hh hstrict hmid pPlus n hn]
    have hcoeff := congrArg (PowerSeries.coeff (n - mL).toNat) hpPlus_mul
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun r s ↦ PowerSeries.coeff r pPlus * PowerSeries.coeff s aPlus)] at hcoeff
    have hb_val : PowerSeries.coeff (n - mL).toNat bPlus = nodeLeadCoeff e Δ w n := by
      simp only [bPlus, PowerSeries.coeff_mk]
      have : mL + ((n - mL).toNat : ℤ) = n := by omega
      rw [this]
    rw [hb_val] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ (n - mL).toNat := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [aPlus, PowerSeries.coeff_mk]
    have : mL + (((n - mL).toNat - r : ℕ) : ℤ) = n - (r : ℤ) := by omega
    rw [this]
  -- Next eliminate all `n ≤ -mR - 1` using `liftRightR0 e pMinus`.
  let aMinus : PowerSeries K := PowerSeries.mk fun l ↦ nodeLeadCoeff e Δ h (-mR - (l : ℤ))
  have haMinus_unit : IsUnit aMinus := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simpa [aMinus] using hRne
  let bMinus : PowerSeries K :=
    PowerSeries.mk fun l ↦ if l = 0 then 0 else nodeLeadCoeff e Δ w₁ (-mR - (l : ℤ))
  let pMinus : PowerSeries K := bMinus * (IsUnit.unit haMinus_unit)⁻¹.val
  have hpMinus_mul : pMinus * aMinus = bMinus := by
    dsimp only [pMinus]; rw [mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hpMinus_const : PowerSeries.constantCoeff pMinus = 0 := by
    have h0 := congrArg PowerSeries.constantCoeff hpMinus_mul
    rw [map_mul] at h0
    have ha0 : PowerSeries.constantCoeff aMinus = nodeLeadCoeff e Δ h (-mR) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [aMinus]
    have hb0 : PowerSeries.constantCoeff bMinus = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [bMinus]
    rw [ha0, hb0] at h0
    exact (mul_eq_zero.mp h0).resolve_right hRne
  let q₀ : PowerSeries (LaurentSeries K) := liftLeftR0 pPlus + liftRightR0 e pMinus
  have hq₀ : nodeWeightedMem e 0 q₀ :=
    nodeWeightedMem_add (liftLeftR0_mem e pPlus) (liftRightR0_mem he pMinus)
  let w₂ : PowerSeries (LaurentSeries K) := w₁ - liftRightR0 e pMinus * h
  have hw₂ : nodeWeightedMem e Δ w₂ :=
    nodeWeightedMem_sub hw₁ (nodeWeightedMem_mul_left (liftRightR0_mem he pMinus) hh)
  have hw₂_eq : w₂ = w - q₀ * h := by dsimp only [w₂, w₁, q₀]; ring
  let c₀ : Fin (mL + mR).toNat → K := fun j ↦ nodeLeadCoeff e Δ w₂ (-mR + (j.1 : ℤ))
  let remSum : PowerSeries (LaurentSeries K) :=
    ∑ j : Fin (mL + mR).toNat,
      PowerSeries.C (HahnSeries.C (c₀ j)) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))
  have hremSum_mem : nodeWeightedMem e Δ remSum := by
    have hterm_mem : ∀ j : Fin (mL + mR).toNat,
        nodeWeightedMem e Δ (PowerSeries.C (HahnSeries.C (c₀ j)) *
          nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) := fun j ↦ by
      have hC0 : nodeWeightedMem e 0 (PowerSeries.C (HahnSeries.C (c₀ j))) := by
        intro t m hne
        rw [PowerSeries.coeff_C] at hne
        split_ifs at hne with ht
        · subst ht; rw [HahnSeries.C_apply, HahnSeries.coeff_single] at hne
          have hm : m = 0 := by
            split_ifs at hne with h0
            · exact h0
            · exact absurd rfl hne
          subst hm; simp
        · simp at hne
      exact nodeWeightedMem_mul_left hC0 (nodeWeightedBasisElem_mem K e Δ _)
    have hfold : ∀ s : Finset (Fin (mL + mR).toNat),
        nodeWeightedMem e Δ (∑ j ∈ s, PowerSeries.C (HahnSeries.C (c₀ j)) *
          nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using nodeWeightedMem_zero K e Δ
      | cons a s ha ih =>
        rw [Finset.sum_cons]; exact nodeWeightedMem_add (hterm_mem a) ih
    exact hfold Finset.univ
  have hlead_remSum : ∀ n : ℤ, nodeLeadCoeff e Δ remSum n =
      if -mR ≤ n ∧ n < mL then nodeLeadCoeff e Δ w₂ n else 0 := by
    intro n
    simp only [nodeLeadCoeff_def, remSum, map_sum, HahnSeries.coeff_sum]
    have hterm_c : ∀ j : Fin (mL + mR).toNat,
        (PowerSeries.coeff (nodeWeight e Δ n)
          (PowerSeries.C (HahnSeries.C (c₀ j)) *
            nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)))).coeff n =
        if -mR + (j.1 : ℤ) = n then c₀ j else 0 := by
      intro j
      rw [PowerSeries.coeff_C_mul, HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
      change c₀ j * nodeLeadCoeff e Δ (nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) n = _
      rw [nodeLeadCoeff_basisElem]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    rw [Finset.sum_congr rfl fun j _ ↦ hterm_c j]
    by_cases hband : -mR ≤ n ∧ n < mL
    · simp only [hband.1, hband.2, and_self, ↓reduceIte]
      have hidx : (n + mR).toNat < (mL + mR).toNat := by omega
      rw [Finset.sum_eq_single ⟨(n + mR).toNat, hidx⟩]
      · have heq : -mR + ((n + mR).toNat : ℤ) = n := by omega
        simp only [heq, ↓reduceIte, c₀]; rfl
      · intro j _ hne
        have hneZ : -mR + (j.1 : ℤ) ≠ n := fun h ↦ by
          apply hne; apply Fin.ext
          have hjZ : (j.1 : ℤ) = n + mR := by linarith
          have hnn : 0 ≤ n + mR := by omega
          have hnat : ((j.1 : ℕ) : ℤ) = ((n + mR).toNat : ℤ) := by
            rw [Int.toNat_of_nonneg hnn]; exact hjZ
          exact_mod_cast hnat
        simp [hneZ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hband, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have : -mR + (j.1 : ℤ) ≠ n := by omega
      simp [this]
  have hlead_zero : ∀ n : ℤ, nodeLeadCoeff e Δ (w₂ - remSum) n = 0 := by
    intro n
    change (PowerSeries.coeff (nodeWeight e Δ n) (w₂ - remSum)).coeff n = 0
    rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
    change nodeLeadCoeff e Δ w₂ n = nodeLeadCoeff e Δ remSum n
    rw [hlead_remSum n]
    by_cases hband : -mR ≤ n ∧ n < mL
    · simp only [hband.1, hband.2, and_self, ↓reduceIte]
    · simp only [hband, ↓reduceIte]
      rcases hstrict with ⟨hm0, hΔeq⟩ | ⟨hmpos, hΔR, hΔL⟩
      · by_cases hnL : mL ≤ n
        · have hw_n : nodeWeight e Δ n = 0 := by
            have : (nodeWeight e Δ n : ℤ) = 0 := by
              rw [nodeWeight_cast]; exact max_eq_left (by nlinarith)
            exact_mod_cast this
          have hR0 : nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n = 0 := by
            simp only [nodeLeadCoeff_def, hw_n, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
            have : PowerSeries.constantCoeff (liftRightR0 e pMinus) = 0 := by
              rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [liftRightR0_def]
            rw [this, zero_mul, HahnSeries.coeff_zero]
          change (PowerSeries.coeff (nodeWeight e Δ n) (w₁ - liftRightR0 e pMinus * h)).coeff n = 0
          rw [map_sub, HahnSeries.coeff_sub]
          change nodeLeadCoeff e Δ w₁ n - nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n = 0
          rw [hw₁_L0 n hnL, hR0, sub_zero]
        · have hnR : n ≤ -mR - 1 := by omega
          have hwn_cast : (nodeWeight e Δ n : ℤ) = Δ - (e : ℤ) * n := by
            rw [nodeWeight_cast]; exact max_eq_right (by nlinarith)
          have hRconv : nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n =
              ∑ l ∈ Finset.Icc 1 (-mR - n).toNat,
                PowerSeries.coeff l pMinus * nodeLeadCoeff e Δ h (n + (l : ℤ)) := by
            simp only [nodeLeadCoeff_def, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
            have hterm : ∀ jj ∈ Finset.HasAntidiagonal.antidiagonal (nodeWeight e Δ n),
                (PowerSeries.coeff jj.1 (liftRightR0 e pMinus) *
                  PowerSeries.coeff jj.2 h).coeff n =
                if e ∣ jj.1 ∧ jj.1 ≠ 0 ∧ 1 ≤ jj.1 / e ∧ jj.1 / e ≤ (-mR - n).toNat then
                  PowerSeries.coeff (jj.1 / e) pMinus *
                    nodeLeadCoeff e Δ h (n + ((jj.1 / e : ℕ) : ℤ))
                else 0 := by
              intro ⟨j₁, j₂⟩ hjj
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
              rw [liftRightR0_def]; rw [PowerSeries.coeff_mk]
              split_ifs with hdiv hfull hfull
              · rw [HahnSeries.coeff_single_mul]
                set l : ℕ := j₁ / e
                have hlj : e * l = j₁ := Nat.mul_div_cancel' hdiv.1
                have hsub_eq : n - -(l : ℤ) = n + (l : ℤ) := by ring
                rw [hsub_eq]
                have hj₂_eq : (j₂ : ℤ) = Δ - (e : ℤ) * (n + (l : ℤ)) := by
                  have h1 : (j₁ : ℤ) + (j₂ : ℤ) = Δ - (e : ℤ) * n := by
                    have h2 : ((j₁ + j₂ : ℕ) : ℤ) = (nodeWeight e Δ n : ℤ) := by
                      exact_mod_cast hjj
                    rw [Nat.cast_add, hwn_cast] at h2; exact h2
                  have h3 : (e : ℤ) * (l : ℤ) = (j₁ : ℤ) := by exact_mod_cast hlj
                  linarith
                have hnl_le : n + (l : ℤ) ≤ -mR := by have := hfull.2.2.2; omega
                have hw_nl : (nodeWeight e Δ (n + (l : ℤ)) : ℤ) = (j₂ : ℤ) := by
                  rw [nodeWeight_cast, hj₂_eq]; exact max_eq_right (by nlinarith)
                have hw_nat : nodeWeight e Δ (n + (l : ℤ)) = j₂ := by exact_mod_cast hw_nl
                rw [nodeLeadCoeff_def, hw_nat]
              · rw [HahnSeries.coeff_single_mul]
                set l : ℕ := j₁ / e
                have hlj : e * l = j₁ := Nat.mul_div_cancel' hdiv.1
                have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦
                  hdiv.2 (by rw [← hlj, h0, mul_zero])
                have hnotle : ¬ l ≤ (-mR - n).toNat := fun hle ↦
                  hfull ⟨hdiv.1, hdiv.2, hl1, hle⟩
                have hj₂_eq : (j₂ : ℤ) = Δ - (e : ℤ) * (n + (l : ℤ)) := by
                  have h1 : (j₁ : ℤ) + (j₂ : ℤ) = Δ - (e : ℤ) * n := by
                    have h2 : ((j₁ + j₂ : ℕ) : ℤ) = (nodeWeight e Δ n : ℤ) := by
                      exact_mod_cast hjj
                    rw [Nat.cast_add, hwn_cast] at h2; exact h2
                  have h3 : (e : ℤ) * (l : ℤ) = (j₁ : ℤ) := by exact_mod_cast hlj
                  linarith
                have hgt : mL < n + (l : ℤ) := by omega
                have hneg : Δ - (e : ℤ) * (n + (l : ℤ)) < 0 := by nlinarith
                omega
              · exfalso; exact hdiv ⟨hfull.1, hfull.2.1⟩
              · simp
            rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
            refine Finset.sum_bij' (fun jj _ ↦ jj.1 / e)
              (fun l _ ↦ (e * l, nodeWeight e Δ n - e * l)) ?_ ?_ ?_ ?_ ?_
            · intro jj hjj; simp only [Finset.mem_filter] at hjj
              exact Finset.mem_Icc.mpr ⟨hjj.2.2.2.1, hjj.2.2.2.2⟩
            · intro l hl; rw [Finset.mem_Icc] at hl
              have hel_le : e * l ≤ nodeWeight e Δ n := by
                have h1 : ((e * l : ℕ) : ℤ) ≤ (nodeWeight e Δ n : ℤ) := by
                  rw [hwn_cast]; push_cast
                  have hlZ : (l : ℤ) ≤ -mR - n := by omega
                  nlinarith
                exact_mod_cast h1
              simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
              have hel_ne : e * l ≠ 0 := mul_ne_zero (by omega) (by omega)
              refine ⟨Nat.add_sub_of_le hel_le, dvd_mul_right e l, hel_ne, ?_, ?_⟩
              · rw [Nat.mul_div_cancel_left l (by omega)]; exact hl.1
              · rw [Nat.mul_div_cancel_left l (by omega)]; exact hl.2
            · intro ⟨j₁, j₂⟩ hjj
              simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hjj
              have hmul : e * (j₁ / e) = j₁ := Nat.mul_div_cancel' hjj.2.1
              ext <;> dsimp <;> omega
            · intro l _; exact Nat.mul_div_cancel_left l (by omega)
            · intro _ _; rfl
          change (PowerSeries.coeff (nodeWeight e Δ n) (w₁ - liftRightR0 e pMinus * h)).coeff n = 0
          rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
          change nodeLeadCoeff e Δ w₁ n = nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n
          rw [hRconv]
          set L0 : ℕ := (-mR - n).toNat
          have hL0pos : 1 ≤ L0 := by omega
          have hcoeff := congrArg (PowerSeries.coeff L0) hpMinus_mul
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun l s ↦ PowerSeries.coeff l pMinus * PowerSeries.coeff s aMinus)] at hcoeff
          have hb_val : PowerSeries.coeff L0 bMinus = nodeLeadCoeff e Δ w₁ n := by
            simp only [bMinus, PowerSeries.coeff_mk, show L0 ≠ 0 by omega, ↓reduceIte]
            have : -mR - (L0 : ℤ) = n := by omega
            rw [this]
          rw [hb_val] at hcoeff
          rw [← hcoeff, Finset.sum_range_succ']
          have hp0' : PowerSeries.coeff 0 pMinus = 0 := by
            rwa [PowerSeries.coeff_zero_eq_constantCoeff]
          rw [hp0', zero_mul, add_zero]
          refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
          · intro k _; omega
          · intro l hl; rw [Finset.mem_Icc] at hl; omega
          · intro k hk; rw [Finset.mem_range] at hk
            simp only [aMinus, PowerSeries.coeff_mk]
            have : -mR - ((L0 - (k + 1) : ℕ) : ℤ) = n + ((k + 1 : ℕ) : ℤ) := by omega
            rw [this]
      · -- Case `0 < mL + mR`, `-e * mR < Δ < e * mL`.
        by_cases hnL : mL ≤ n
        · change (PowerSeries.coeff (nodeWeight e Δ n) (w₁ - liftRightR0 e pMinus * h)).coeff n = 0
          rw [map_sub, HahnSeries.coeff_sub]
          change nodeLeadCoeff e Δ w₁ n - nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n = 0
          rw [hw₁_L0 n hnL, nodeLeadCoeff_liftRightR0_mul_left_zero he hh hΔL pMinus n hnL,
            sub_zero]
        · have hnR : n ≤ -mR - 1 := by omega
          change (PowerSeries.coeff (nodeWeight e Δ n) (w₁ - liftRightR0 e pMinus * h)).coeff n = 0
          rw [map_sub, HahnSeries.coeff_sub, sub_eq_zero]
          change nodeLeadCoeff e Δ w₁ n = nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n
          rw [nodeLeadCoeff_liftRightR0_mul_right he hh hΔR hΔL hmid pMinus hpMinus_const n hnR]
          set L0 : ℕ := (-mR - n).toNat
          have hL0pos : 1 ≤ L0 := by omega
          have hcoeff := congrArg (PowerSeries.coeff L0) hpMinus_mul
          rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun l s ↦ PowerSeries.coeff l pMinus * PowerSeries.coeff s aMinus)] at hcoeff
          have hb_val : PowerSeries.coeff L0 bMinus = nodeLeadCoeff e Δ w₁ n := by
            simp only [bMinus, PowerSeries.coeff_mk, show L0 ≠ 0 by omega, ↓reduceIte]
            have : -mR - (L0 : ℤ) = n := by omega
            rw [this]
          rw [hb_val] at hcoeff
          rw [← hcoeff, Finset.sum_range_succ']
          have hp0' : PowerSeries.coeff 0 pMinus = 0 := by
            rwa [PowerSeries.coeff_zero_eq_constantCoeff]
          rw [hp0', zero_mul, add_zero]
          refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun l _ ↦ l - 1) ?_ ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
          · intro k _; omega
          · intro l hl; rw [Finset.mem_Icc] at hl; omega
          · intro k hk; rw [Finset.mem_range] at hk
            simp only [aMinus, PowerSeries.coeff_mk]
            have : -mR - ((L0 - (k + 1) : ℕ) : ℤ) = n + ((k + 1 : ℕ) : ℤ) := by omega
            rw [this]
  obtain ⟨w', hw', hXw'⟩ :=
    exists_X_mul_of_nodeLeadCoeff_eq_zero (nodeWeightedMem_sub hw₂ hremSum_mem) hlead_zero
  refine ⟨q₀, c₀, w', hq₀, hw', ?_, ?_⟩
  · have h1 : w₂ = remSum + PowerSeries.X * w' := by linear_combination hXw'
    rw [hw₂_eq] at h1
    linear_combination h1
  · intro hpos
    rcases hstrict with ⟨hm0, _⟩ | ⟨_, hΔR, hΔL⟩
    · omega
    · simp only [c₀, Nat.cast_zero, add_zero]
      have hR_mR0 : nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) (-mR) = 0 := by
        have hwn_cast : (nodeWeight e Δ (-mR) : ℤ) = Δ + (e : ℤ) * mR := by
          rw [nodeWeight_cast, max_eq_right (by nlinarith)]; ring
        simp only [nodeLeadCoeff_def, PowerSeries.coeff_mul, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun ⟨j₁, j₂⟩ hjj ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjj
        rw [liftRightR0_def]; rw [PowerSeries.coeff_mk]
        split_ifs with hdiv
        · rw [HahnSeries.coeff_single_mul]
          set l : ℕ := j₁ / e
          have hlj : e * l = j₁ := Nat.mul_div_cancel' hdiv.1
          have hl1 : 1 ≤ l := Nat.pos_of_ne_zero fun h0 ↦ hdiv.2 (by rw [← hlj, h0, mul_zero])
          have hsub_eq : -mR - -(l : ℤ) = -mR + (l : ℤ) := by ring
          rw [hsub_eq]
          have hj₂_eq : (j₂ : ℤ) = Δ - (e : ℤ) * (-mR + (l : ℤ)) := by
            have h1 : (j₁ : ℤ) + (j₂ : ℤ) = Δ + (e : ℤ) * mR := by
              have h2 : ((j₁ + j₂ : ℕ) : ℤ) = (nodeWeight e Δ (-mR) : ℤ) := by exact_mod_cast hjj
              rw [Nat.cast_add, hwn_cast] at h2; exact h2
            have h3 : (e : ℤ) * (l : ℤ) = (j₁ : ℤ) := by exact_mod_cast hlj
            linarith
          have hc0 : (PowerSeries.coeff j₂ h).coeff (-mR + (l : ℤ)) = 0 := by
            by_contra hne
            have hle_w := (nodeWeightedMem_iff_weight e Δ h).mp hh j₂ (-mR + (l : ℤ)) hne
            have hle_wZ : (nodeWeight e Δ (-mR + (l : ℤ)) : ℤ) ≤ (j₂ : ℤ) := by
              exact_mod_cast hle_w
            rw [nodeWeight_cast] at hle_wZ
            by_cases hlt : -mR + (l : ℤ) < mL
            · have heq_w : (nodeWeight e Δ (-mR + (l : ℤ)) : ℤ) = (j₂ : ℤ) := by
                rw [nodeWeight_cast]
                exact le_antisymm hle_wZ (by rw [hj₂_eq]; exact le_max_right _ _)
              have heq_nat : nodeWeight e Δ (-mR + (l : ℤ)) = j₂ := by exact_mod_cast heq_w
              exact hne (by
                simpa [nodeLeadCoeff_def, heq_nat] using hmid (-mR + (l : ℤ)) (by omega) hlt)
            · have hge : mL ≤ -mR + (l : ℤ) := by omega
              have : Δ - (e : ℤ) * (-mR + (l : ℤ)) < 0 := by nlinarith
              omega
          rw [hc0, mul_zero]
        · simp
      change (PowerSeries.coeff (nodeWeight e Δ (-mR))
        (w₁ - liftRightR0 e pMinus * h)).coeff (-mR) = _
      rw [map_sub, HahnSeries.coeff_sub]
      change nodeLeadCoeff e Δ w₁ (-mR) -
        nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) (-mR) = _
      rw [hR_mR0, sub_zero]
      change (PowerSeries.coeff (nodeWeight e Δ (-mR)) (w - liftLeftR0 pPlus * h)).coeff (-mR) = _
      rw [map_sub, HahnSeries.coeff_sub]
      change nodeLeadCoeff e Δ w (-mR) - nodeLeadCoeff e Δ (liftLeftR0 pPlus * h) (-mR) = _
      rw [nodeLeadCoeff_liftLeftR0_mul_neg_mR he hh hΔR hΔL hmid pPlus (-mR) le_rfl, hpPlus_const]

/-- **Full `T`-adic annulus division in `R_Δ`**: iterating `nodeWeighted_one_step` produces
exact `K⟦T⟧`-coordinates `c : Fin (mL + mR).toNat → K⟦T⟧` and quotient `q ∈ R_0` such that
`w = (∑ j, map C (c j) * b_j) + q * h` in `(K⸨u⸩)⟦T⟧`, with explicit constant term of `c 0`. -/
theorem nodeWeighted_div_span {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hstrict : (mL + mR = 0 ∧ Δ = (e : ℤ) * mL) ∨
      (0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL))
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (hLne : nodeLeadCoeff e Δ h mL ≠ 0)
    (hRne : nodeLeadCoeff e Δ h (-mR) ≠ 0)
    (w : PowerSeries (LaurentSeries K)) (hw : nodeWeightedMem e Δ w) :
    ∃ (c : Fin (mL + mR).toNat → PowerSeries K) (q : PowerSeries (LaurentSeries K)),
      nodeWeightedMem e 0 q ∧
      w = (∑ j : Fin (mL + mR).toNat,
            PowerSeries.map HahnSeries.C (c j) *
              nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) + q * h ∧
      (∀ hpos : 0 < (mL + mR).toNat,
        PowerSeries.constantCoeff (c ⟨0, hpos⟩) =
          nodeLeadCoeff e Δ w (-mR) -
            (nodeLeadCoeff e Δ w mL / nodeLeadCoeff e Δ h mL) *
              nodeLeadCoeff e Δ h (-mR)) := by
  let S := { x : PowerSeries (LaurentSeries K) // nodeWeightedMem e Δ x }
  let step : S → PowerSeries (LaurentSeries K) × (Fin (mL + mR).toNat → K) × S := fun s ↦
    let hex := nodeWeighted_one_step he hh hstrict hmid hLne hRne s.1 s.2
    let q₀ := Classical.choose hex
    let hex1 := Classical.choose_spec hex
    let c₀ := Classical.choose hex1
    let hex2 := Classical.choose_spec hex1
    let w' := Classical.choose hex2
    let hspec := Classical.choose_spec hex2
    (q₀, c₀, ⟨w', hspec.2.1⟩)
  let state : ℕ → S := Nat.rec ⟨w, hw⟩ fun _ s ↦ (step s).2.2
  have hstep_q0 : ∀ n : ℕ, nodeWeightedMem e 0 (step (state n)).1 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (nodeWeighted_one_step he hh hstrict hmid hLne hRne
        (state n).1 (state n).2)))).1
  have hstep_eq : ∀ n : ℕ,
      (state n).1 = (∑ j : Fin (mL + mR).toNat,
          PowerSeries.C (HahnSeries.C ((step (state n)).2.1 j)) *
            nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) +
        (step (state n)).1 * h + PowerSeries.X * (state (n + 1)).1 := fun n ↦
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (nodeWeighted_one_step he hh hstrict hmid hLne hRne
        (state n).1 (state n).2)))).2.2.1
  have hstep_c0 : ∀ (n : ℕ) (hpos : 0 < (mL + mR).toNat),
      (step (state n)).2.1 ⟨0, hpos⟩ = nodeLeadCoeff e Δ (state n).1 (-mR) -
        (nodeLeadCoeff e Δ (state n).1 mL / nodeLeadCoeff e Δ h mL) *
          nodeLeadCoeff e Δ h (-mR) := fun n hpos ↦
    (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (nodeWeighted_one_step he hh hstrict hmid hLne hRne
        (state n).1 (state n).2)))).2.2.2 hpos
  let c : Fin (mL + mR).toNat → PowerSeries K := fun j ↦
    PowerSeries.mk fun n ↦ (step (state n)).2.1 j
  let q : PowerSeries (LaurentSeries K) :=
    PowerSeries.mk fun N ↦ ∑ k ∈ Finset.range (N + 1),
      PowerSeries.coeff (N - k) (step (state k)).1
  have hq_mem : nodeWeightedMem e 0 q := by
    intro N n hne
    simp only [q, PowerSeries.coeff_mk, HahnSeries.coeff_sum] at hne
    obtain ⟨k, hk, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := hstep_q0 k (N - k) n hterm
    have : ((N - k : ℕ) : ℤ) ≤ (N : ℤ) := by omega
    linarith
  have hpart : ∀ N : ℕ,
      w = (∑ k ∈ Finset.range N, PowerSeries.X ^ k *
            ((∑ j : Fin (mL + mR).toNat, PowerSeries.C (HahnSeries.C (PowerSeries.coeff k (c j))) *
                nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) +
              (step (state k)).1 * h)) +
          PowerSeries.X ^ N * (state N).1 := by
    intro N; induction N with
    | zero => simp [state]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have h1 := congrArg (fun t ↦ PowerSeries.X ^ N * t) (hstep_eq N)
      have hcq : PowerSeries.X ^ N *
          ((∑ j : Fin (mL + mR).toNat, PowerSeries.C (HahnSeries.C (PowerSeries.coeff N (c j))) *
              nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) +
            (step (state N)).1 * h) +
          PowerSeries.X ^ (N + 1) * (state (N + 1)).1 =
          PowerSeries.X ^ N * (state N).1 := by
        simp only [c, PowerSeries.coeff_mk]
        rw [h1, pow_succ]; ring
      rw [hcq]; exact ih
  refine ⟨c, q, hq_mem, ?_, fun hpos ↦ ?_⟩
  · refine PowerSeries.ext fun N ↦ ?_
    have h1 := congrArg (PowerSeries.coeff N) (hpart (N + 1))
    have htail : PowerSeries.coeff N (PowerSeries.X ^ (N + 1) * (state (N + 1)).1) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [Nat.not_le.mpr (Nat.lt_succ_self N)]
    rw [map_add, htail, add_zero] at h1
    rw [h1, map_sum, map_add, map_sum]
    have hsplit : ∀ k ∈ Finset.range (N + 1),
        PowerSeries.coeff N (PowerSeries.X ^ k *
          ((∑ j : Fin (mL + mR).toNat,
              PowerSeries.C (HahnSeries.C (PowerSeries.coeff k (c j))) *
                nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) +
            (step (state k)).1 * h)) =
        (∑ j : Fin (mL + mR).toNat,
            HahnSeries.C (PowerSeries.coeff k (c j)) *
              PowerSeries.coeff (N - k) (nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)))) +
          ∑ r ∈ Finset.range (N - k + 1),
            PowerSeries.coeff r (step (state k)).1 * PowerSeries.coeff (N - k - r) h := by
      intro k hk
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_add, map_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
        map_sum, PowerSeries.coeff_mul]
      simp only [hkle, ↓reduceIte]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ PowerSeries.coeff r (step (state k)).1 * PowerSeries.coeff s h)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ PowerSeries.coeff_C_mul _ _ _
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun k l ↦ PowerSeries.coeff k (PowerSeries.map HahnSeries.C (c j)) *
          PowerSeries.coeff l (nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))))]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [PowerSeries.coeff_map]
    · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun t s ↦ PowerSeries.coeff t q * PowerSeries.coeff s h)]
      simp only [q, PowerSeries.coeff_mk, Finset.sum_mul]
      -- Both double sums equal `∑_{k + r ≤ N} coeff r (step k) * coeff (N - k - r) h`.
      let idx := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 + p.2 ≤ N
      calc ∑ k ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - k + 1),
              PowerSeries.coeff r (step (state k)).1 * PowerSeries.coeff (N - k - r) h
          = ∑ p ∈ idx, PowerSeries.coeff p.2 (step (state p.1)).1 *
              PowerSeries.coeff (N - p.1 - p.2) h := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij' (fun p _ ↦ (p.1, p.2)) (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_ ?_ ?_
            · intro ⟨k, r⟩ hkr
              simp only [Finset.mem_sigma, Finset.mem_range] at hkr
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨k, r⟩ hkr
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
              simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · intro _ _; rfl
            · intro _ _; rfl
            · intro _ _; rfl
        _ = ∑ t ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (t + 1),
              PowerSeries.coeff (t - k) (step (state k)).1 * PowerSeries.coeff (N - t) h := by
            rw [Finset.sum_sigma']
            refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) (fun p _ ↦ (p.2, p.1 - p.2))
              ?_ ?_ ?_ ?_ ?_
            · intro ⟨k, r⟩ hkr
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
              simp only [Finset.mem_sigma, Finset.mem_range]; omega
            · intro ⟨t, k⟩ htk
              simp only [Finset.mem_sigma, Finset.mem_range] at htk
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
            · intro ⟨k, r⟩ hkr
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
              exact Prod.ext rfl (by dsimp; omega)
            · intro ⟨t, k⟩ htk
              simp only [Finset.mem_sigma, Finset.mem_range] at htk
              exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
            · intro ⟨k, r⟩ hkr
              simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hkr
              have h1 : k + r - k = r := by omega
              have h2 : N - (k + r) = N - k - r := by omega
              rw [h1, h2]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [c, PowerSeries.coeff_mk]
    exact hstep_c0 0 hpos

/-- Extract the boundary invariants `(vL, mL, vR, mR)` of any nonzero `h : nodeSubring K e` and
verify that `h̃ = T^{-vL} nodeToLeft h ∈ R_Δ` (`Δ = vR - vL`) satisfies the exact boundary
hypotheses of `nodeWeighted_div_span`. -/
theorem nodeSubring_boundary_data {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e} (hh : h ≠ 0) :
    ∃ (vL vR : ℕ) (mL mR : ℤ) (hTilde : PowerSeries (LaurentSeries K)),
      nodeToLeft K he h = PowerSeries.X ^ vL * hTilde ∧
      (PowerSeries.coeff vL (nodeToLeft K he h) ≠ 0 ∧
        ∀ j < vL, PowerSeries.coeff j (nodeToLeft K he h) = 0) ∧
      (PowerSeries.coeff vR (nodeToRight K he h) ≠ 0 ∧
        ∀ i < vR, PowerSeries.coeff i (nodeToRight K he h) = 0) ∧
      mL = (PowerSeries.coeff vL (nodeToLeft K he h)).order ∧
      mR = (PowerSeries.coeff vR (nodeToRight K he h)).order ∧
      0 ≤ mL + mR ∧
      nodeWeightedMem e ((vR : ℤ) - (vL : ℤ)) hTilde ∧
      ((mL + mR = 0 ∧ (vR : ℤ) - (vL : ℤ) = (e : ℤ) * mL) ∨
        (0 < mL + mR ∧ -(e : ℤ) * mR < (vR : ℤ) - (vL : ℤ) ∧
          (vR : ℤ) - (vL : ℤ) < (e : ℤ) * mL)) ∧
      (∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde s = 0) ∧
      nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde mL ≠ 0 ∧
      nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde (-mR) ≠ 0 := by
  classical
  have hLne : nodeToLeft K he h ≠ 0 := fun h0 ↦
    hh (injective_nodeToLeft K he (h0.trans (map_zero _).symm))
  have hRne : nodeToRight K he h ≠ 0 := fun h0 ↦
    hh (injective_nodeToRight K he (h0.trans (map_zero _).symm))
  have hexL : ∃ j : ℕ, PowerSeries.coeff j (nodeToLeft K he h) ≠ 0 := by
    by_contra hall; push Not at hall; exact hLne (PowerSeries.ext fun j ↦ by simp [hall j])
  have hexR : ∃ i : ℕ, PowerSeries.coeff i (nodeToRight K he h) ≠ 0 := by
    by_contra hall; push Not at hall; exact hRne (PowerSeries.ext fun i ↦ by simp [hall i])
  let vL : ℕ := Nat.find hexL
  let vR : ℕ := Nat.find hexR
  have hvL_ne : PowerSeries.coeff vL (nodeToLeft K he h) ≠ 0 := Nat.find_spec hexL
  have hvL_min : ∀ j < vL, PowerSeries.coeff j (nodeToLeft K he h) = 0 := fun j hj ↦
    by_contra fun hne ↦ Nat.find_min hexL hj hne
  have hvR_ne : PowerSeries.coeff vR (nodeToRight K he h) ≠ 0 := Nat.find_spec hexR
  have hvR_min : ∀ i < vR, PowerSeries.coeff i (nodeToRight K he h) = 0 := fun i hi ↦
    by_contra fun hne ↦ Nat.find_min hexR hi hne
  let mL : ℤ := (PowerSeries.coeff vL (nodeToLeft K he h)).order
  let mR : ℤ := (PowerSeries.coeff vR (nodeToRight K he h)).order
  let Δ : ℤ := (vR : ℤ) - (vL : ℤ)
  let hTilde : PowerSeries (LaurentSeries K) :=
    PowerSeries.mk fun j ↦ PowerSeries.coeff (j + vL) (nodeToLeft K he h)
  have hh_eq : nodeToLeft K he h = PowerSeries.X ^ vL * hTilde := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hj : vL ≤ j
    · simp only [hj, ↓reduceIte, hTilde, PowerSeries.coeff_mk, Nat.sub_add_cancel hj]
    · simp only [hj, ↓reduceIte]; exact hvL_min j (by omega)
  have hhTilde_raw : ∀ (j : ℕ) (n : ℤ), (PowerSeries.coeff j hTilde).coeff n ≠ 0 →
      0 ≤ (e : ℤ) * n + ((j + vL : ℕ) : ℤ) ∧
      PowerSeries.coeff ((e : ℤ) * n + ((j + vL : ℕ) : ℤ)).toNat (PowerSeries.coeff (j + vL) h.1) =
        (PowerSeries.coeff j hTilde).coeff n := by
    intro j n hne
    simp only [hTilde, PowerSeries.coeff_mk] at hne ⊢
    rw [coeff_coeff_nodeToLeft] at hne ⊢
    split_ifs at hne with hnn
    · exact ⟨hnn, by simp only [hnn, ↓reduceIte]⟩
    · exact absurd rfl hne
  have hhTilde_mem : nodeWeightedMem e Δ hTilde := by
    intro j n hne
    obtain ⟨hnn, hraw⟩ := hhTilde_raw j n hne
    set i : ℕ := ((e : ℤ) * n + ((j + vL : ℕ) : ℤ)).toNat
    have hiZ : (i : ℤ) = (e : ℤ) * n + (j : ℤ) + (vL : ℤ) := by
      dsimp only [i]; rw [Int.toNat_of_nonneg hnn, Nat.cast_add]; ring
    have hi_ge : vR ≤ i := by
      by_contra hlt; push Not at hlt
      have hR0 := hvR_min i hlt
      have hRc := congrArg (fun f : LaurentSeries K ↦ f.coeff (-n)) hR0
      rw [coeff_coeff_nodeToRight, HahnSeries.coeff_zero] at hRc
      have hsumR : (e : ℤ) * (-n) + (i : ℤ) = ((j + vL : ℕ) : ℤ) := by
        rw [hiZ, Nat.cast_add]; ring
      have hnnR : 0 ≤ (e : ℤ) * (-n) + (i : ℤ) := by rw [hsumR]; exact Nat.cast_nonneg _
      simp only [hnnR, ↓reduceIte] at hRc
      have hto : ((e : ℤ) * (-n) + (i : ℤ)).toNat = j + vL := by
        rw [hsumR]; exact Int.toNat_natCast _
      rw [hto, hraw] at hRc
      exact hne hRc
    dsimp only [Δ]; omega
  have hmL_ne_raw : (PowerSeries.coeff 0 hTilde).coeff mL ≠ 0 := by
    simp only [hTilde, PowerSeries.coeff_mk, zero_add]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hvL_ne
  have hΔ_le_L : Δ ≤ (e : ℤ) * mL := by
    have := hhTilde_mem 0 mL hmL_ne_raw; simpa using this
  have hmR_ne_R : (PowerSeries.coeff vR (nodeToRight K he h)).coeff mR ≠ 0 :=
    HahnSeries.coeff_order_eq_zero.not.mpr hvR_ne
  have hmR_j_ge : vL ≤ ((e : ℤ) * mR + (vR : ℤ)).toNat ∧
      0 ≤ (e : ℤ) * mR + (vR : ℤ) ∧
      (PowerSeries.coeff (((e : ℤ) * mR + (vR : ℤ)).toNat - vL) hTilde).coeff (-mR) =
        (PowerSeries.coeff vR (nodeToRight K he h)).coeff mR := by
    have hRdef : (PowerSeries.coeff vR (nodeToRight K he h)).coeff mR =
        if 0 ≤ (e : ℤ) * mR + (vR : ℤ) then
          PowerSeries.coeff vR (PowerSeries.coeff ((e : ℤ) * mR + (vR : ℤ)).toNat h.1)
        else 0 := coeff_coeff_nodeToRight K he h vR mR
    have hnnR : 0 ≤ (e : ℤ) * mR + (vR : ℤ) := by
      by_contra hlt; simp only [hlt, ↓reduceIte] at hRdef; exact hmR_ne_R hRdef
    simp only [hnnR, ↓reduceIte] at hRdef
    set jR : ℕ := ((e : ℤ) * mR + (vR : ℤ)).toNat
    have hjRZ : (jR : ℤ) = (e : ℤ) * mR + (vR : ℤ) := Int.toNat_of_nonneg hnnR
    have hjR_ge : vL ≤ jR := by
      by_contra hlt; push Not at hlt
      have hL0 := hvL_min jR hlt
      have hLc := congrArg (fun f : LaurentSeries K ↦ f.coeff (-mR)) hL0
      rw [coeff_coeff_nodeToLeft, HahnSeries.coeff_zero] at hLc
      have hsumL : (e : ℤ) * (-mR) + (jR : ℤ) = (vR : ℤ) := by rw [hjRZ]; ring
      have hnnL : 0 ≤ (e : ℤ) * (-mR) + (jR : ℤ) := by rw [hsumL]; exact Nat.cast_nonneg _
      simp only [hnnL, ↓reduceIte] at hLc
      have hto : ((e : ℤ) * (-mR) + (jR : ℤ)).toNat = vR := by
        rw [hsumL]; exact Int.toNat_natCast _
      rw [hto, ← hRdef] at hLc
      exact hmR_ne_R hLc
    refine ⟨hjR_ge, hnnR, ?_⟩
    simp only [hTilde, PowerSeries.coeff_mk, Nat.sub_add_cancel hjR_ge]
    rw [coeff_coeff_nodeToLeft]
    have hsumL : (e : ℤ) * (-mR) + (jR : ℤ) = (vR : ℤ) := by rw [hjRZ]; ring
    have hnnL : 0 ≤ (e : ℤ) * (-mR) + (jR : ℤ) := by rw [hsumL]; exact Nat.cast_nonneg _
    simp only [hnnL, ↓reduceIte]
    have hto : ((e : ℤ) * (-mR) + (jR : ℤ)).toNat = vR := by
      rw [hsumL]; exact Int.toNat_natCast _
    rw [hto, hRdef]
  have hR_le_Δ : -(e : ℤ) * mR ≤ Δ := by
    have h1 : (vL : ℤ) ≤ (e : ℤ) * mR + (vR : ℤ) := by
      have : (vL : ℤ) ≤ (((e : ℤ) * mR + (vR : ℤ)).toNat : ℤ) := by exact_mod_cast hmR_j_ge.1
      rw [Int.toNat_of_nonneg hmR_j_ge.2.1] at this; exact this
    dsimp only [Δ]; linarith
  have hm_nonneg : 0 ≤ mL + mR := by nlinarith
  have hwL0 : nodeWeight e Δ mL = 0 := by
    have : (nodeWeight e Δ mL : ℤ) = 0 := by rw [nodeWeight_cast]; exact max_eq_left (by linarith)
    exact_mod_cast this
  have hwR_eq : nodeWeight e Δ (-mR) = ((e : ℤ) * mR + (vR : ℤ)).toNat - vL := by
    have h1 : (nodeWeight e Δ (-mR) : ℤ) = ((((e : ℤ) * mR + (vR : ℤ)).toNat - vL : ℕ) : ℤ) := by
      rw [nodeWeight_cast, Nat.cast_sub hmR_j_ge.1, Int.toNat_of_nonneg hmR_j_ge.2.1]
      dsimp only [Δ]; rw [max_eq_right (by nlinarith)]; ring
    exact_mod_cast h1
  have hlead_Lne : nodeLeadCoeff e Δ hTilde mL ≠ 0 := by
    simpa [nodeLeadCoeff_def, hwL0] using hmL_ne_raw
  have hlead_Rne : nodeLeadCoeff e Δ hTilde (-mR) ≠ 0 := by
    rw [nodeLeadCoeff_def, hwR_eq, hmR_j_ge.2.2]; exact hmR_ne_R
  have hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ hTilde s = 0 := by
    intro s hsR hsL
    by_contra hne
    by_cases hΔs : Δ ≤ (e : ℤ) * s
    · have hws0 : nodeWeight e Δ s = 0 := by
        have : (nodeWeight e Δ s : ℤ) = 0 := by
          rw [nodeWeight_cast]; exact max_eq_left (by linarith)
        exact_mod_cast this
      rw [nodeLeadCoeff_def, hws0] at hne
      simp only [hTilde, PowerSeries.coeff_mk, zero_add] at hne
      exact hne (HahnSeries.coeff_eq_zero_of_lt_order hsL)
    · have hws : (nodeWeight e Δ s : ℤ) = Δ - (e : ℤ) * s := by
        rw [nodeWeight_cast]; exact max_eq_right (by linarith)
      obtain ⟨hnn, hraw⟩ := hhTilde_raw (nodeWeight e Δ s) s hne
      have hi_eq : ((e : ℤ) * s + ((nodeWeight e Δ s + vL : ℕ) : ℤ)).toNat = vR := by
        have : (e : ℤ) * s + ((nodeWeight e Δ s + vL : ℕ) : ℤ) = (vR : ℤ) := by
          push_cast; rw [hws]; dsimp only [Δ]; ring
        omega
      rw [hi_eq] at hraw
      have hRval : (PowerSeries.coeff vR (nodeToRight K he h)).coeff (-s) =
          (PowerSeries.coeff (nodeWeight e Δ s) hTilde).coeff s := by
        rw [coeff_coeff_nodeToRight]
        have hnnR : 0 ≤ (e : ℤ) * (-s) + (vR : ℤ) := by
          have : (e : ℤ) * (-s) + (vR : ℤ) = (nodeWeight e Δ s : ℤ) + (vL : ℤ) := by
            rw [hws]; dsimp only [Δ]; ring
          omega
        simp only [hnnR, ↓reduceIte]
        have hto : ((e : ℤ) * (-s) + (vR : ℤ)).toNat = nodeWeight e Δ s + vL := by
          have : (e : ℤ) * (-s) + (vR : ℤ) = ((nodeWeight e Δ s + vL : ℕ) : ℤ) := by
            push_cast; rw [hws]; dsimp only [Δ]; ring
          omega
        rw [hto, hraw]
      have hzero : (PowerSeries.coeff vR (nodeToRight K he h)).coeff (-s) = 0 :=
        HahnSeries.coeff_eq_zero_of_lt_order (by omega : -s < mR)
      rw [hRval] at hzero
      exact hne hzero
  have hstrict : (mL + mR = 0 ∧ Δ = (e : ℤ) * mL) ∨
      (0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL) := by
    rcases lt_or_eq_of_le hm_nonneg with hpos | hm0
    · right
      refine ⟨hpos, lt_of_le_of_ne hR_le_Δ ?_, lt_of_le_of_ne hΔ_le_L ?_⟩
      · intro heq
        have hw0 : nodeWeight e Δ (-mR) = 0 := by
          have : (nodeWeight e Δ (-mR) : ℤ) = 0 := by
            rw [nodeWeight_cast]; exact max_eq_left (by nlinarith)
          exact_mod_cast this
        rw [nodeLeadCoeff_def, hw0] at hlead_Rne
        simp only [hTilde, PowerSeries.coeff_mk, zero_add] at hlead_Rne
        exact hlead_Rne (HahnSeries.coeff_eq_zero_of_lt_order (by omega : -mR < mL))
      · intro heq
        obtain ⟨hnn, hraw⟩ := hhTilde_raw 0 mL hmL_ne_raw
        have hi_eq : ((e : ℤ) * mL + ((0 + vL : ℕ) : ℤ)).toNat = vR := by
          dsimp only [Δ] at heq; omega
        rw [hi_eq, zero_add] at hraw
        have hRval : (PowerSeries.coeff vR (nodeToRight K he h)).coeff (-mL) =
            (PowerSeries.coeff 0 hTilde).coeff mL := by
          rw [coeff_coeff_nodeToRight]
          have hnnR : 0 ≤ (e : ℤ) * (-mL) + (vR : ℤ) := by dsimp only [Δ] at heq; nlinarith
          simp only [hnnR, ↓reduceIte]
          have hto : ((e : ℤ) * (-mL) + (vR : ℤ)).toNat = vL := by
            have h1 : (e : ℤ) * (-mL) + (vR : ℤ) = (vL : ℤ) := by dsimp only [Δ] at heq; nlinarith
            omega
          rw [hto, hraw]
        have hzero : (PowerSeries.coeff vR (nodeToRight K he h)).coeff (-mL) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (by omega : -mL < mR)
        rw [hRval] at hzero; exact hmL_ne_raw hzero
    · left; exact ⟨hm0.symm, by nlinarith⟩
  exact ⟨vL, vR, mL, mR, hTilde, hh_eq, ⟨hvL_ne, hvL_min⟩, ⟨hvR_ne, hvR_min⟩, rfl, rfl,
    hm_nonneg, hhTilde_mem, hstrict, hmid, hlead_Lne, hlead_Rne⟩

private theorem comm_mul_left_comm {R : Type*} [CommRing R] (a b c : R) :
    a * (b * c) = b * (a * c) := by ring

private theorem comm_reassoc_5 {R : Type*} [CommRing R] (a b c d e : R) :
    a * b * c * (d * e) = a * c * (d * (b * e)) := by ring

private theorem comm_reassoc_6 {R : Type*} [CommRing R] (a b c d e : R) :
    a * b * c * (d * e) = b * (c * d) * (a * e) := by ring

private theorem comm_reassoc_7 {R : Type*} [CommRing R] (a b c d : R) :
    a * b * (c * d) = b * (c * (a * d)) := by ring

private theorem comm_reassoc_8 {R : Type*} [CommRing R] (a b c d : R) :
    a * b * (c * d) = a * c * (b * d) := by ring

private theorem comm_reassoc_9 {R : Type*} [CommRing R] (a b c d : R) :
    a * b * c * d = a * (c * (b * d)) := by ring

private theorem nodeSubring_exists_dep_aux {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e}
    {vL vR : ℕ} {mL mR : ℤ} {hTilde : PowerSeries (LaurentSeries K)}
    (hh_eq : nodeToLeft K he h = PowerSeries.X ^ vL * hTilde)
    (hhTilde_mem : nodeWeightedMem e ((vR : ℤ) - (vL : ℤ)) hTilde)
    (hstrict : (mL + mR = 0 ∧ (vR : ℤ) - (vL : ℤ) = (e : ℤ) * mL) ∨
      (0 < mL + mR ∧ -(e : ℤ) * mR < (vR : ℤ) - (vL : ℤ) ∧
        (vR : ℤ) - (vL : ℤ) < (e : ℤ) * mL))
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde s = 0)
    (hLne : nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde mL ≠ 0)
    (hRne : nodeLeadCoeff e ((vR : ℤ) - (vL : ℤ)) hTilde (-mR) ≠ 0)
    {N : ℕ} (hNM : (mL + mR).toNat < N) (g : Fin N → nodeSubring K e) :
    ∃ (c : Fin N → PowerSeries K) (q : nodeSubring K e),
      (∃ r : Fin N, c r ≠ 0) ∧
      ∑ r : Fin N, PowerSeries.map HahnSeries.C (c r) * nodeToLeft K he (g r) =
        nodeToLeft K he q * nodeToLeft K he h := by
  have hg_shift : ∀ r : Fin N,
      nodeWeightedMem e ((vR : ℤ) - (vL : ℤ))
        (PowerSeries.X ^ vR * nodeToLeft K he (g r)) := fun r j n hne ↦ by
    rw [PowerSeries.coeff_X_pow_mul'] at hne
    split_ifs at hne with hle
    · have h0 := nodeToLeft_mem_weighted_zero he (g r) (j - vR) n hne; omega
    · simp at hne
  have hdiv : ∀ r : Fin N, ∃ (α : Fin (mL + mR).toNat → PowerSeries K)
      (qg : PowerSeries (LaurentSeries K)),
      nodeWeightedMem e 0 qg ∧
      PowerSeries.X ^ vR * nodeToLeft K he (g r) =
        (∑ j : Fin (mL + mR).toNat, PowerSeries.map HahnSeries.C (α j) *
            nodeWeightedBasisElem K e ((vR : ℤ) - (vL : ℤ)) (-mR + (j.1 : ℤ))) +
          qg * hTilde := fun r ↦ by
    obtain ⟨α, qg, hqm, heq, _⟩ :=
      nodeWeighted_div_span he hhTilde_mem hstrict hmid hLne hRne _ (hg_shift r)
    exact ⟨α, qg, hqm, heq⟩
  choose α qg hqg_mem hg_eq using hdiv
  obtain ⟨c₀, ⟨r₀, hc₀_ne⟩, hsum_α⟩ := exists_powerSeries_ker_of_lt hNM α
  have hqRaw_mem : nodeWeightedMem e 0
      (∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r) * qg r) := by
    have hterm : ∀ r : Fin N,
        nodeWeightedMem e 0 (PowerSeries.map HahnSeries.C (c₀ r) * qg r) := fun r ↦ by
      refine nodeWeightedMem_mul_left ?_ (hqg_mem r)
      intro j n hne
      rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single] at hne
      have hn : n = 0 := by
        split_ifs at hne with h0
        · exact h0
        · exact absurd rfl hne
      subst hn; simp
    have hfold : ∀ s : Finset (Fin N),
        nodeWeightedMem e 0 (∑ r ∈ s, PowerSeries.map HahnSeries.C (c₀ r) * qg r) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using nodeWeightedMem_zero K e 0
      | cons a s _ ih => rw [Finset.sum_cons]; exact nodeWeightedMem_add (hterm a) ih
    exact hfold Finset.univ
  obtain ⟨q, hq_eq⟩ := exists_nodeSubring_of_weighted_zero he hqRaw_mem
  refine ⟨fun r ↦ PowerSeries.X ^ (vL + vR) * c₀ r, q,
    ⟨r₀, mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) hc₀_ne⟩, ?_⟩
  rw [hq_eq, hh_eq]
  have hrel : ∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r) *
      (PowerSeries.X ^ vR * nodeToLeft K he (g r)) =
      (∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r) * qg r) * hTilde := by
    have h1 : ∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r) *
        (PowerSeries.X ^ vR * nodeToLeft K he (g r)) =
        ∑ r : Fin N,
          ((∑ j : Fin (mL + mR).toNat, PowerSeries.map HahnSeries.C (c₀ r * α r j) *
              nodeWeightedBasisElem K e ((vR : ℤ) - (vL : ℤ)) (-mR + (j.1 : ℤ))) +
            PowerSeries.map HahnSeries.C (c₀ r) * qg r * hTilde) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hg_eq r, mul_add, Finset.mul_sum, mul_assoc]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, mul_assoc]
    rw [h1, Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_mul]
    have h0 : ∑ j : Fin (mL + mR).toNat,
        ∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r * α r j) *
          nodeWeightedBasisElem K e ((vR : ℤ) - (vL : ℤ)) (-mR + (j.1 : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum, hsum_α j, map_zero, zero_mul]
    rw [h0, zero_add]
  have hmulL := congrArg (fun t ↦ PowerSeries.X ^ vL * t) hrel
  have hlhs : ∑ r : Fin N, PowerSeries.map HahnSeries.C (PowerSeries.X ^ (vL + vR) * c₀ r) *
      nodeToLeft K he (g r) =
      PowerSeries.X ^ vL * ∑ r : Fin N, PowerSeries.map HahnSeries.C (c₀ r) *
        (PowerSeries.X ^ vR * nodeToLeft K he (g r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_pow, PowerSeries.map_X, pow_add]
    exact comm_reassoc_9 _ _ _ _
  rw [hlhs, hmulL]
  exact comm_mul_left_comm _ _ _

/-- **Node-ring `T`-adic dependence theorem**: if `h ∈ nodeSubring K e` (`h ≠ 0`) has left/right
leading orders `(mL, mR)` and `N > (mL + mR).toNat`, then for any `g : Fin N → nodeSubring K e`
there exist `c : Fin N → PowerSeries K` (not all zero) and `q : nodeSubring K e` such that
`∑ r, nodeToLeft (c r) * nodeToLeft (g r) = nodeToLeft q * nodeToLeft h`
(equivalently, inside `nodeSubring K e` with `PowerSeries K` scalars via `nodeGenT`). -/
theorem nodeSubring_exists_dep {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e} (hh : h ≠ 0)
    {vL vR : ℕ} {mL mR : ℤ}
    (hvL : PowerSeries.coeff vL (nodeToLeft K he h) ≠ 0 ∧
      ∀ j < vL, PowerSeries.coeff j (nodeToLeft K he h) = 0)
    (hvR : PowerSeries.coeff vR (nodeToRight K he h) ≠ 0 ∧
      ∀ i < vR, PowerSeries.coeff i (nodeToRight K he h) = 0)
    (hmL : mL = (PowerSeries.coeff vL (nodeToLeft K he h)).order)
    (hmR : mR = (PowerSeries.coeff vR (nodeToRight K he h)).order)
    {N : ℕ} (hNM : (mL + mR).toNat < N) (g : Fin N → nodeSubring K e) :
    ∃ (c : Fin N → PowerSeries K) (q : nodeSubring K e),
      (∃ r : Fin N, c r ≠ 0) ∧
      ∑ r : Fin N, PowerSeries.map HahnSeries.C (c r) * nodeToLeft K he (g r) =
        nodeToLeft K he q * nodeToLeft K he h := by
  obtain ⟨vL', vR', mL', mR', hTilde, hh_eq, hvL', hvR', hmL', hmR', _, hhTilde_mem, hstrict,
    hmid, hLne, hRne⟩ := nodeSubring_boundary_data he hh
  have hvLeq : vL' = vL := le_antisymm
    (not_lt.mp fun hlt ↦ hvL.1 (hvL'.2 vL hlt)) (not_lt.mp fun hlt ↦ hvL'.1 (hvL.2 vL' hlt))
  have hvReq : vR' = vR := le_antisymm
    (not_lt.mp fun hlt ↦ hvR.1 (hvR'.2 vR hlt)) (not_lt.mp fun hlt ↦ hvR'.1 (hvR.2 vR' hlt))
  subst vL' vR'
  rw [← hmL] at hmL'; rw [← hmR] at hmR'
  subst mL' mR'
  exact nodeSubring_exists_dep_aux he hh_eq hhTilde_mem hstrict hmid hLne hRne hNM g

/-- **Companion relations for multiplication by `U = X^e` modulo `h` in `nodeSubring K e`**:
for nonzero `h ∈ nodeSubring K e` with `M = (mL + mR).toNat > 0`, there exist a shift `K0 : ℕ`,
elements `B : Fin M → nodeSubring K e`, non-increasing weights `w : Fin M → ℕ` with
`w 0 = (vR - vL + e * mR).toNat`, a series `γ : Fin M → PowerSeries K` with nonzero constant term
at `0`, and `qU : nodeSubring K e` such that:
1. Every `g : nodeSubring K e` reduces modulo `h` (after multiplying by `T^vR`) to a `K⟦T⟧`-linear
   combination of `B` (times `T^{-K0}`),
2. For `r + 1 < M`: `U * B r = T^{w r - w (r + 1)} * B (r + 1)` in `nodeSubring K e`,
3. For `r = M - 1`: `T^{vL} U B(M-1) = T^{vL + w(M-1)} ∑ s, γ s • B s + T^{K0} qU h`. -/
theorem nodeSubring_companion_relation {e : ℕ} (he : 1 ≤ e) {h : nodeSubring K e} (hh : h ≠ 0)
    {vL vR : ℕ} {mL mR : ℤ}
    (hvL : PowerSeries.coeff vL (nodeToLeft K he h) ≠ 0 ∧
      ∀ j < vL, PowerSeries.coeff j (nodeToLeft K he h) = 0)
    (hvR : PowerSeries.coeff vR (nodeToRight K he h) ≠ 0 ∧
      ∀ i < vR, PowerSeries.coeff i (nodeToRight K he h) = 0)
    (hmL : mL = (PowerSeries.coeff vL (nodeToLeft K he h)).order)
    (hmR : mR = (PowerSeries.coeff vR (nodeToRight K he h)).order)
    (hMpos : 0 < (mL + mR).toNat) :
    let M : ℕ := (mL + mR).toNat
    let Δ : ℤ := (vR : ℤ) - (vL : ℤ)
    let w : Fin M → ℕ := fun r ↦ nodeWeight e Δ (-mR + (r.1 : ℤ))
    ∃ (K0 : ℕ) (B : Fin M → nodeSubring K e) (γ : Fin M → PowerSeries K) (qU : nodeSubring K e),
      (w ⟨0, hMpos⟩ : ℤ) = Δ + (e : ℤ) * mR ∧
      (∀ (r : Fin M) (hr : r.1 + 1 < M), w ⟨r.1 + 1, hr⟩ ≤ w r) ∧
      (∀ (r : Fin M) (hr : r.1 + 1 < M),
        nodeGenU K he * B r = nodeGenT K e ^ (w r - w ⟨r.1 + 1, hr⟩) * B ⟨r.1 + 1, hr⟩) ∧
      PowerSeries.constantCoeff (γ ⟨0, hMpos⟩) ≠ 0 ∧
      nodeToLeft K he (nodeGenT K e ^ vL * nodeGenU K he * B ⟨M - 1, by omega⟩) =
        PowerSeries.X ^ (vL + w ⟨M - 1, by omega⟩) *
          (∑ s : Fin M, PowerSeries.map HahnSeries.C (γ s) * nodeToLeft K he (B s)) +
        PowerSeries.X ^ K0 * nodeToLeft K he qU * nodeToLeft K he h ∧
      (∀ g : nodeSubring K e, ∃ (c : Fin M → PowerSeries K) (qg : nodeSubring K e),
        PowerSeries.X ^ (K0 + vL + vR) * nodeToLeft K he g =
          PowerSeries.X ^ vL *
            (∑ s : Fin M, PowerSeries.map HahnSeries.C (c s) * nodeToLeft K he (B s)) +
          PowerSeries.X ^ K0 * nodeToLeft K he qg * nodeToLeft K he h) := by
  obtain ⟨vL', vR', mL', mR', hTilde, hh_eq, hvL', hvR', hmL', hmR', _, hhTilde_mem, hstrict,
    hmid, hLne, hRne⟩ := nodeSubring_boundary_data he hh
  have hvLeq : vL' = vL := le_antisymm
    (not_lt.mp fun hlt ↦ hvL.1 (hvL'.2 vL hlt)) (not_lt.mp fun hlt ↦ hvL'.1 (hvL.2 vL' hlt))
  have hvReq : vR' = vR := le_antisymm
    (not_lt.mp fun hlt ↦ hvR.1 (hvR'.2 vR hlt)) (not_lt.mp fun hlt ↦ hvR'.1 (hvR.2 vR' hlt))
  subst vL' vR'
  rw [← hmL] at hmL'; rw [← hmR] at hmR'
  subst mL' mR'
  dsimp only
  let M : ℕ := (mL + mR).toNat
  let Δ : ℤ := (vR : ℤ) - (vL : ℤ)
  let w : Fin M → ℕ := fun r ↦ nodeWeight e Δ (-mR + (r.1 : ℤ))
  have hstrict' : 0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL :=
    hstrict.resolve_left (fun h0 ↦ by omega)
  have hw0 : (w ⟨0, hMpos⟩ : ℤ) = Δ + (e : ℤ) * mR := by
    simp only [w, Nat.cast_zero, add_zero, nodeWeight_cast]
    rw [max_eq_right (by nlinarith)]; ring
  have hw_anti : ∀ (r : Fin M) (hr : r.1 + 1 < M), w ⟨r.1 + 1, hr⟩ ≤ w r := by
    intro r hr
    have hZ : (w ⟨r.1 + 1, hr⟩ : ℤ) ≤ (w r : ℤ) := by
      simp only [w, nodeWeight_cast]; exact max_le_max_left 0 (by push_cast; nlinarith)
    exact_mod_cast hZ
  let K0 : ℕ := vL
  have hB_mem : ∀ r : Fin M,
      nodeWeightedMem e 0 (PowerSeries.X ^ K0 * nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ))) := by
    intro r j n hne
    rw [PowerSeries.coeff_X_pow_mul'] at hne
    split_ifs at hne with hle
    · have hΔ := nodeWeightedBasisElem_mem K e Δ (-mR + (r.1 : ℤ)) (j - K0) n hne
      dsimp only [Δ, K0] at hΔ ⊢; omega
    · simp at hne
  choose B hB_eq using fun r : Fin M ↦ exists_nodeSubring_of_weighted_zero he (hB_mem r)
  let uML : PowerSeries (LaurentSeries K) := PowerSeries.C (HahnSeries.single mL (1 : K))
  have huML_mem : nodeWeightedMem e Δ uML := by
    intro j n hne
    simp only [uML, PowerSeries.coeff_C] at hne
    split_ifs at hne with hj
    · subst hj; rw [HahnSeries.coeff_single] at hne
      have hn : n = mL := by
        split_ifs at hne with h0
        · exact h0
        · exact absurd rfl hne
      subst hn; linarith [hstrict'.2.2]
    · simp at hne
  obtain ⟨γ, qUraw, hqUraw_mem, huML_div, hγ0_eq⟩ :=
    nodeWeighted_div_span he hhTilde_mem hstrict hmid hLne hRne uML huML_mem
  obtain ⟨qU, hqU_eq⟩ := exists_nodeSubring_of_weighted_zero he hqUraw_mem
  have hγ0_ne : PowerSeries.constantCoeff (γ ⟨0, hMpos⟩) ≠ 0 := by
    rw [hγ0_eq hMpos]
    have huL : nodeLeadCoeff e Δ uML mL = 1 := by
      have hwL0 : nodeWeight e Δ mL = 0 := by
        have : (nodeWeight e Δ mL : ℤ) = 0 := by
          rw [nodeWeight_cast]; exact max_eq_left (by linarith [hstrict'.2.2])
        exact_mod_cast this
      simp [nodeLeadCoeff_def, hwL0, uML]
    have huR : nodeLeadCoeff e Δ uML (-mR) = 0 := by
      have hwRpos : 0 < nodeWeight e Δ (-mR) := by
        have h1 : (0 : ℤ) < (nodeWeight e Δ (-mR) : ℤ) := by
          rw [nodeWeight_cast]; exact lt_of_lt_of_le (by linarith [hstrict'.2.1]) (le_max_right _ _)
        exact_mod_cast h1
      simp [nodeLeadCoeff_def, uML, PowerSeries.coeff_C, Nat.ne_of_gt hwRpos]
    rw [huR, huL, zero_sub, neg_ne_zero]
    exact mul_ne_zero (div_ne_zero one_ne_zero hLne) hRne
  refine ⟨K0, B, γ, nodeGenT K e ^ w ⟨M - 1, by omega⟩ * qU, hw0, hw_anti, ?_, hγ0_ne, ?_, ?_⟩
  · -- Step 2: `U * B r = T^{w r - w (r + 1)} * B (r + 1)`
    intro r hr
    apply injective_nodeToLeft K he
    rw [map_mul, map_mul, map_pow, nodeToLeft_nodeGenU, nodeToLeft_nodeGenT, hB_eq r,
      hB_eq ⟨r.1 + 1, hr⟩]
    simp only [nodeWeightedBasisElem_def]
    have hpow : PowerSeries.X ^ (nodeWeight e Δ (-mR + (r.1 : ℤ)) -
        nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) *
        (PowerSeries.X ^ K0 * (PowerSeries.X ^ nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) *
          PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K)))) =
        PowerSeries.X ^ K0 * (PowerSeries.X ^ nodeWeight e Δ (-mR + (r.1 : ℤ)) *
          PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K))) := by
      have hle := hw_anti r hr
      dsimp only [w] at hle
      have hadd : (nodeWeight e Δ (-mR + (r.1 : ℤ)) -
          nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) +
          nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ)) =
          nodeWeight e Δ (-mR + (r.1 : ℤ)) := Nat.sub_add_cancel hle
      calc _ = PowerSeries.X ^ K0 * ((PowerSeries.X ^ (nodeWeight e Δ (-mR + (r.1 : ℤ)) -
                  nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) *
                PowerSeries.X ^ nodeWeight e Δ (-mR + ((r.1 + 1 : ℕ) : ℤ))) *
              PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K))) := by ring
        _ = _ := by rw [← pow_add, hadd]
    rw [hpow]
    have hsing : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
        PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K)) =
        PowerSeries.C (HahnSeries.single (-mR + ((r.1 + 1 : ℕ) : ℤ)) (1 : K)) := by
      have hexp : (1 : ℤ) + (-mR + (r.1 : ℤ)) = -mR + ((r.1 + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [← map_mul, HahnSeries.single_mul_single, one_mul, hexp]
    calc PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
          (PowerSeries.X ^ K0 * (PowerSeries.X ^ nodeWeight e Δ (-mR + (r.1 : ℤ)) *
            PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K))))
        = PowerSeries.X ^ K0 * (PowerSeries.X ^ nodeWeight e Δ (-mR + (r.1 : ℤ)) *
            (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
              PowerSeries.C (HahnSeries.single (-mR + (r.1 : ℤ)) (1 : K)))) := by ring
      _ = _ := by rw [hsing]
  · rw [map_mul, map_mul, map_mul, map_pow, map_pow, nodeToLeft_nodeGenT, nodeToLeft_nodeGenU,
      hB_eq ⟨M - 1, by omega⟩, hqU_eq, hh_eq]
    have hlast : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
        nodeWeightedBasisElem K e Δ (-mR + ((M - 1 : ℕ) : ℤ)) =
        PowerSeries.X ^ w ⟨M - 1, by omega⟩ * uML := by
      simp only [nodeWeightedBasisElem_def, uML, w]
      have hsing : PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
          PowerSeries.C (HahnSeries.single (-mR + ((M - 1 : ℕ) : ℤ)) (1 : K)) =
          PowerSeries.C (HahnSeries.single mL (1 : K)) := by
        have hMZ : (M : ℤ) = mL + mR := Int.toNat_of_nonneg (by omega)
        have hM1 : 1 ≤ M := hMpos
        have hexp : (1 : ℤ) + (-mR + ((M - 1 : ℕ) : ℤ)) = mL := by omega
        rw [← map_mul, HahnSeries.single_mul_single, one_mul, hexp]
      calc _ = PowerSeries.X ^ nodeWeight e Δ (-mR + ((M - 1 : ℕ) : ℤ)) *
            (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
              PowerSeries.C (HahnSeries.single (-mR + ((M - 1 : ℕ) : ℤ)) (1 : K))) :=
              mul_left_comm _ _ _
        _ = _ := by rw [hsing]
    have hLHS : PowerSeries.X ^ vL * PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
        (PowerSeries.X ^ K0 * nodeWeightedBasisElem K e Δ (-mR + ((M - 1 : ℕ) : ℤ))) =
        PowerSeries.X ^ (vL + K0 + w ⟨M - 1, by omega⟩) * uML := by
      calc _ = PowerSeries.X ^ vL * PowerSeries.X ^ K0 *
            (PowerSeries.C (HahnSeries.single (1 : ℤ) (1 : K)) *
              nodeWeightedBasisElem K e Δ (-mR + ((M - 1 : ℕ) : ℤ))) := by
              rw [mul_assoc, mul_left_comm (PowerSeries.C _), ← mul_assoc]
        _ = PowerSeries.X ^ vL * PowerSeries.X ^ K0 *
            (PowerSeries.X ^ w ⟨M - 1, by omega⟩ * uML) := by rw [hlast]
        _ = _ := by rw [pow_add, pow_add]; exact (mul_assoc _ _ _).symm
    rw [hLHS, huML_div, mul_add]
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hB_eq s, pow_add, pow_add, pow_add]
      exact comm_reassoc_5 _ _ _ _ _
    · rw [pow_add, pow_add]
      exact comm_reassoc_6 _ _ _ _ _
  · intro g
    have hg_shift : nodeWeightedMem e Δ (PowerSeries.X ^ vR * nodeToLeft K he g) := by
      intro j n hne
      rw [PowerSeries.coeff_X_pow_mul'] at hne
      split_ifs at hne with hle
      · have h0 := nodeToLeft_mem_weighted_zero he g (j - vR) n hne
        dsimp only [Δ]; omega
      · simp at hne
    obtain ⟨cg, qgRaw, hqg_mem, hg_div, _⟩ :=
      nodeWeighted_div_span he hhTilde_mem hstrict hmid hLne hRne _ hg_shift
    obtain ⟨qg, hqg_eq⟩ := exists_nodeSubring_of_weighted_zero he hqg_mem
    refine ⟨cg, qg, ?_⟩
    rw [hqg_eq, hh_eq]
    have hmul : PowerSeries.X ^ (K0 + vL) * (PowerSeries.X ^ vR * nodeToLeft K he g) =
        PowerSeries.X ^ (K0 + vL) *
          ((∑ s : Fin (mL + mR).toNat, PowerSeries.map HahnSeries.C (cg s) *
              nodeWeightedBasisElem K e Δ (-mR + (s.1 : ℤ))) + qgRaw * hTilde) :=
      congrArg (fun t ↦ PowerSeries.X ^ (K0 + vL) * t) hg_div
    rw [pow_add (PowerSeries.X : PowerSeries (LaurentSeries K)) (K0 + vL) vR, mul_assoc, hmul,
      mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hB_eq s, pow_add]
      exact comm_reassoc_7 _ _ _ _
    · rw [pow_add]
      exact comm_reassoc_8 _ _ _ _

end NodeAnnulusDivision

end AlgebraicGeometry

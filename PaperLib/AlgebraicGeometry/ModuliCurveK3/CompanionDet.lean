/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainOrderSpec
public import Mathlib.LinearAlgebra.Determinant

/-!
# Companion Determinants and Local Place Quotient Algebras

This module collects the linear-algebraic and local-ring determinant lemmas used to prove the
nodal slope-jump identity `EllipticChainSpec.order_sub_order`:

* `AlgebraicGeometry.companion_matrix_det_order`: Leibniz determinant and `T`-adic order of the
  weighted companion matrix over `LaurentSeries K`.
* `AlgebraicGeometry.nodeWeighted_div_span_unique` and `AlgebraicGeometry.nodeWeighted_unit_matrix`:
  uniqueness of coordinates in `nodeWeighted_div_span` and unit-determinant action of a unit
  `u ∈ (nodeSubring K e)ˣ` on the weighted basis.
* `AlgebraicGeometry.placePowIdeal`, `AlgebraicGeometry.placeQuot_finrank_and_det`, and
  `AlgebraicGeometry.det_pi_dep`: finite dimension and multiplication-determinant formulas on
  `Q.integers ⧸ (π_Q ^ k)` and their finite products.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

universe u

section CompanionLinearAlgebra

variable {K : Type u} [Field K]

/-- Cyclic shift permutation `r ↦ (r + 1) mod M` on `Fin M` for `0 < M`. -/
private def cyclicShiftFin {M : ℕ} (hM : 0 < M) : Equiv.Perm (Fin M) where
  toFun r := if h : r.1 + 1 < M then ⟨r.1 + 1, h⟩ else ⟨0, hM⟩
  invFun r := if h : 0 < r.1 then ⟨r.1 - 1, by omega⟩ else ⟨M - 1, by omega⟩
  left_inv r := by
    by_cases h : r.1 + 1 < M
    · simp [h]
    · have hr : r.1 = M - 1 := by omega
      simp only [h, ↓reduceDIte, lt_self_iff_false]
      exact Fin.ext hr.symm
  right_inv r := by
    by_cases h : 0 < r.1
    · have h1 : r.1 - 1 + 1 < M := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext (by dsimp; omega)
    · have hr : r.1 = 0 := by omega
      have h1 : ¬ (M - 1 + 1 < M) := by omega
      simp only [h, ↓reduceDIte, h1]
      exact Fin.ext hr.symm

/-- Determinant and `T`-adic order of the weighted companion matrix over `LaurentSeries K`. -/
theorem companion_matrix_det_order {M : ℕ} (hM : 0 < M)
    (w : Fin M → ℕ) (hw : ∀ (r : Fin M) (hr : r.1 + 1 < M), w ⟨r.1 + 1, hr⟩ ≤ w r)
    (γ : Fin M → PowerSeries K) (hγ0 : PowerSeries.constantCoeff (γ ⟨0, hM⟩) ≠ 0) :
    let mat : Matrix (Fin M) (Fin M) (LaurentSeries K) := fun r s ↦
      if hr : r.1 + 1 < M then
        if s.1 = r.1 + 1 then
          HahnSeries.single ((w r - w ⟨r.1 + 1, hr⟩ : ℕ) : ℤ) (1 : K)
        else 0
      else
        HahnSeries.single (w r : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K (γ s)
    mat.det ≠ 0 ∧ (mat.det).order = (w ⟨0, hM⟩ : ℤ) := by
  classical
  intro mat
  let σ₀ : Equiv.Perm (Fin M) := cyclicShiftFin hM
  have hdet_eq : mat.det =
      ((Equiv.Perm.sign σ₀ : ℤ) : LaurentSeries K) * ∏ r : Fin M, mat r (σ₀ r) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine (Finset.sum_eq_single σ₀ (fun σ _ hne ↦ ?_) (by simp)).trans ?_
    · suffices hprod0 : ∏ r : Fin M, mat r (σ r) = 0 by
        change ((Equiv.Perm.sign σ : ℤ) : LaurentSeries K) * (∏ r : Fin M, mat r (σ r)) = 0
        rw [hprod0, mul_zero]
      by_contra hprod_ne
      apply hne
      have hlt_eq : ∀ (r : Fin M) (hr : r.1 + 1 < M), σ r = σ₀ r := by
        intro r hr
        have hfac : mat r (σ r) ≠ 0 := Finset.prod_ne_zero_iff.mp hprod_ne r (Finset.mem_univ r)
        simp only [mat, hr, ↓reduceDIte] at hfac
        have hval : (σ r).1 = r.1 + 1 := by
          by_contra hneq; simp [hneq] at hfac
        exact Fin.ext (by simp [σ₀, cyclicShiftFin, hr, hval])
      ext r
      by_cases hr : r.1 + 1 < M
      · exact congrArg Fin.val (hlt_eq r hr)
      · have hr_last : r = ⟨M - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr_last]
        have hσ0_last : σ₀ ⟨M - 1, by omega⟩ = ⟨0, hM⟩ := by
          simp [σ₀, cyclicShiftFin, show ¬(M - 1 + 1 < M) by omega]
        rw [hσ0_last]
        by_contra hne0
        have hpos : 0 < (σ ⟨M - 1, by omega⟩).1 := Nat.pos_of_ne_zero hne0
        let r' : Fin M := ⟨(σ ⟨M - 1, by omega⟩).1 - 1, by omega⟩
        have hr'lt : r'.1 + 1 < M := by dsimp [r']; omega
        have heq_r' : σ r' = σ ⟨M - 1, by omega⟩ := by
          rw [hlt_eq r' hr'lt]
          exact Fin.ext (by simp [σ₀, cyclicShiftFin, hr'lt, r']; omega)
        have := σ.injective heq_r'
        have hval := congrArg Fin.val this
        dsimp [r'] at hval
        omega
    · rfl
  have hprod_eval : ∏ r : Fin M, mat r (σ₀ r) =
      HahnSeries.single (w ⟨0, hM⟩ : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) := by
    let last : Fin M := ⟨M - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun r : Fin M ↦ mat r (σ₀ r)) (Finset.mem_univ last)]
    have hlast_val : mat last (σ₀ last) =
        HahnSeries.single (w last : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) := by
      have hnot : ¬ (last.1 + 1 < M) := by dsimp [last]; omega
      have hσlast : σ₀ last = ⟨0, hM⟩ := by simp [σ₀, cyclicShiftFin, hnot]
      simp [mat, hnot, hσlast]
    have htel : ∀ (k : ℕ) (hk : k < M),
        ∏ r ∈ Finset.univ.filter (fun r : Fin M ↦ r.1 < k), mat r (σ₀ r) =
          HahnSeries.single ((w ⟨0, hM⟩ - w ⟨k, hk⟩ : ℕ) : ℤ) (1 : K) ∧
        w ⟨k, hk⟩ ≤ w ⟨0, hM⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hemp : Finset.univ.filter (fun r : Fin M ↦ r.1 < 0) = ∅ := by
          ext r; simp
        rw [hemp, Finset.prod_empty, Nat.sub_self, Nat.cast_zero]
        exact ⟨rfl, le_rfl⟩
      | succ j ih =>
        intro hjk
        have hj : j < M := by omega
        obtain ⟨hprod_j, hw_j⟩ := ih hj
        let rj : Fin M := ⟨j, hj⟩
        have hfilt : Finset.univ.filter (fun r : Fin M ↦ r.1 < j + 1) =
            insert rj (Finset.univ.filter (fun r : Fin M ↦ r.1 < j)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, rj]
          omega
        have hnotmem : rj ∉ Finset.univ.filter (fun r : Fin M ↦ r.1 < j) := by
          simp [rj]
        rw [hfilt, Finset.prod_insert hnotmem, hprod_j]
        have hrj_mat : mat rj (σ₀ rj) =
            HahnSeries.single ((w rj - w ⟨j + 1, hjk⟩ : ℕ) : ℤ) (1 : K) := by
          simp [mat, σ₀, cyclicShiftFin, rj, hjk]
        have hw_step : w ⟨j + 1, hjk⟩ ≤ w rj := hw rj hjk
        rw [hrj_mat, HahnSeries.single_mul_single, one_mul]
        have hadd : ((w rj - w ⟨j + 1, hjk⟩ : ℕ) : ℤ) + ((w ⟨0, hM⟩ - w rj : ℕ) : ℤ) =
            ((w ⟨0, hM⟩ - w ⟨j + 1, hjk⟩ : ℕ) : ℤ) := by
          have : (w rj - w ⟨j + 1, hjk⟩) + (w ⟨0, hM⟩ - w rj) = w ⟨0, hM⟩ - w ⟨j + 1, hjk⟩ := by
            dsimp only [rj] at hw_step ⊢; omega
          exact_mod_cast this
        rw [hadd]
        exact ⟨rfl, le_trans hw_step hw_j⟩
    have herase : Finset.univ.erase last = Finset.univ.filter (fun r : Fin M ↦ r.1 < M - 1) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_filter]
      exact ⟨fun h ↦ lt_of_le_of_ne (Nat.le_sub_one_of_lt r.2) (fun heq ↦ h (Fin.ext heq)),
        fun h heq ↦ Nat.ne_of_lt h (congrArg Fin.val heq)⟩
    obtain ⟨hprod_rest, hw_last⟩ := htel (M - 1) (by omega)
    rw [hlast_val, herase, hprod_rest]
    calc HahnSeries.single (w last : ℤ) (1 : K) * HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) *
            HahnSeries.single ((w ⟨0, hM⟩ - w last : ℕ) : ℤ) (1 : K)
        = (HahnSeries.single (w last : ℤ) (1 : K) *
            HahnSeries.single ((w ⟨0, hM⟩ - w last : ℕ) : ℤ) (1 : K)) *
            HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) := by ring
      _ = HahnSeries.single (w ⟨0, hM⟩ : ℤ) (1 : K) *
            HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) := by
          rw [HahnSeries.single_mul_single, one_mul]
          have : (w last : ℤ) + ((w ⟨0, hM⟩ - w last : ℕ) : ℤ) = (w ⟨0, hM⟩ : ℤ) := by
            exact_mod_cast Nat.add_sub_cancel' hw_last
          rw [this]
  rw [hdet_eq, hprod_eval]
  have hsgn_ne : ((Equiv.Perm.sign σ₀ : ℤ) : LaurentSeries K) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1 <;> simp [h1]
  have hsgn_ord : (((Equiv.Perm.sign σ₀ : ℤ) : LaurentSeries K)).order = 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h1 | h1
    · simp [h1]
    · simp [h1]
  have hsing_ne : HahnSeries.single (w ⟨0, hM⟩ : ℤ) (1 : K) ≠ 0 :=
    HahnSeries.single_ne_zero one_ne_zero
  have hγ_coeff0 : (HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩)).coeff 0 =
      PowerSeries.constantCoeff (γ ⟨0, hM⟩) := by
    have h0 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (γ ⟨0, hM⟩) 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  have hγ_ne : HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun x : LaurentSeries K ↦ x.coeff 0) h0
    rw [hγ_coeff0, HahnSeries.coeff_zero] at h1
    exact hγ0 h1
  have hγ_ord : (HahnSeries.ofPowerSeries ℤ K (γ ⟨0, hM⟩)).order = 0 := by
    apply le_antisymm
    · refine HahnSeries.order_le_of_coeff_ne_zero ?_
      rw [hγ_coeff0]; exact hγ0
    · exact TwistedChainSpec.order_ofPowerSeries_nonneg _
  refine ⟨mul_ne_zero hsgn_ne (mul_ne_zero hsing_ne hγ_ne), ?_⟩
  rw [HahnSeries.order_mul hsgn_ne (mul_ne_zero hsing_ne hγ_ne),
    HahnSeries.order_mul hsing_ne hγ_ne, hsgn_ord, HahnSeries.order_single one_ne_zero, hγ_ord]
  ring

/-- `nodeLeadCoeff` of `X * f` is `0` whenever `f ∈ R_Δ`. -/
private theorem nodeLeadCoeff_X_mul_eq_zero {e : ℕ} {Δ : ℤ} {f : PowerSeries (LaurentSeries K)}
    (hf : nodeWeightedMem e Δ f) (n : ℤ) :
    nodeLeadCoeff e Δ (PowerSeries.X * f) n = 0 := by
  simp only [nodeLeadCoeff_def]
  cases h : nodeWeight e Δ n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      HahnSeries.coeff_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_contra hne
    have hle := (nodeWeightedMem_iff_weight e Δ f).mp hf k n hne
    omega

/-- `nodeLeadCoeff` of `∑ j, map C (c j) * basisElem (-mR + j)` at `n` picks out `constantCoeff`. -/
private theorem nodeLeadCoeff_sum_basisElem {e : ℕ} {Δ mL mR : ℤ} {M : ℕ}
    (hMZ : (M : ℤ) = mL + mR) (c : Fin M → PowerSeries K) (n : ℤ) :
    nodeLeadCoeff e Δ (∑ j : Fin M,
      PowerSeries.map HahnSeries.C (c j) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) n =
      if h : -mR ≤ n ∧ n < mL then
        PowerSeries.constantCoeff (c ⟨(n + mR).toNat, by omega⟩)
      else 0 := by
  have hterm : ∀ j : Fin M,
      nodeLeadCoeff e Δ
        (PowerSeries.map HahnSeries.C (c j) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) n =
        if n = -mR + (j.1 : ℤ) then PowerSeries.constantCoeff (c j) else 0 := by
    intro j
    simp only [nodeLeadCoeff_def, nodeWeightedBasisElem_def]
    rw [PowerSeries.coeff_mul, HahnSeries.coeff_sum]
    have h1 : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal (nodeWeight e Δ n),
        (PowerSeries.coeff pq.1 (PowerSeries.map HahnSeries.C (c j)) *
          PowerSeries.coeff pq.2 (PowerSeries.X ^ nodeWeight e Δ (-mR + (j.1 : ℤ)) *
            PowerSeries.C (HahnSeries.single (-mR + (j.1 : ℤ)) (1 : K)))).coeff n =
        if pq = (0, nodeWeight e Δ n) ∧ n = -mR + (j.1 : ℤ) then
          PowerSeries.constantCoeff (c j)
        else 0 := by
      intro ⟨a, b⟩ hab
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      rw [PowerSeries.coeff_map, PowerSeries.coeff_X_pow_mul']
      by_cases hcond : (a, b) = (0, nodeWeight e Δ n) ∧ n = -mR + (j.1 : ℤ)
      · rcases hcond with ⟨hpq, hn⟩
        have ha0 : a = 0 := congrArg Prod.fst hpq
        have hb_eq : b = nodeWeight e Δ n := congrArg Prod.snd hpq
        have hweq : nodeWeight e Δ (-mR + (j.1 : ℤ)) = b := by rw [← hn, hb_eq]
        simp [hn, ha0, hweq, PowerSeries.coeff_zero_eq_constantCoeff]
      · simp only [hcond, ↓reduceIte]
        by_cases hle : nodeWeight e Δ (-mR + (j.1 : ℤ)) ≤ b
        · simp only [hle, ↓reduceIte, PowerSeries.coeff_C]
          by_cases hb0 : b - nodeWeight e Δ (-mR + (j.1 : ℤ)) = 0
          · simp only [hb0, ↓reduceIte, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
              smul_eq_mul, HahnSeries.coeff_single]
            by_cases hn : n = -mR + (j.1 : ℤ)
            · exfalso
              have hweq : nodeWeight e Δ n = nodeWeight e Δ (-mR + (j.1 : ℤ)) := by rw [hn]
              have hb_eq : b = nodeWeight e Δ n := by omega
              have ha0 : a = 0 := by omega
              exact hcond ⟨Prod.ext ha0 hb_eq, hn⟩
            · simp [hn]
          · simp [hb0]
        · simp [hle]
    rw [Finset.sum_congr rfl h1]
    by_cases hn : n = -mR + (j.1 : ℤ)
    · simp only [hn, and_true, ↓reduceIte, Finset.sum_ite_eq',
        Finset.HasAntidiagonal.mem_antidiagonal, zero_add]
    · simp [hn]
  have hsum_lead : nodeLeadCoeff e Δ (∑ j : Fin M,
      PowerSeries.map HahnSeries.C (c j) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) n =
      ∑ j : Fin M, nodeLeadCoeff e Δ
        (PowerSeries.map HahnSeries.C (c j) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) n := by
    simp only [nodeLeadCoeff_def, map_sum, HahnSeries.coeff_sum]
  rw [hsum_lead, Finset.sum_congr rfl fun j _ ↦ hterm j]
  by_cases h : -mR ≤ n ∧ n < mL
  · simp only [h, and_self, ↓reduceDIte]
    let j₀ : Fin M := ⟨(n + mR).toNat, by omega⟩
    refine (Finset.sum_eq_single j₀ (fun j _ hne ↦ ?_) (by simp)).trans ?_
    · have hneq : n ≠ -mR + (j.1 : ℤ) := by
        intro heq; apply hne; exact Fin.ext (by dsimp [j₀]; omega)
      simp [hneq]
    · have heq0 : n = -mR + (j₀.1 : ℤ) := by dsimp [j₀]; omega
      simp only [heq0, ↓reduceIte]
      congr 2; exact Fin.ext (by dsimp [j₀]; omega)
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hneq : n ≠ -mR + (j.1 : ℤ) := by intro heq; apply h; omega
    simp [hneq]

/-- Uniqueness of coordinates in `nodeWeighted_div_span` when `0 < mL + mR`. -/
theorem nodeWeighted_div_span_unique {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hstrict : 0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (hLne : nodeLeadCoeff e Δ h mL ≠ 0)
    (hRne : nodeLeadCoeff e Δ h (-mR) ≠ 0)
    {c : Fin (mL + mR).toNat → PowerSeries K} {q : PowerSeries (LaurentSeries K)}
    (hq : nodeWeightedMem e 0 q)
    (heq : ∑ j : Fin (mL + mR).toNat,
        PowerSeries.map HahnSeries.C (c j) * nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)) =
      q * h) :
    ∀ j : Fin (mL + mR).toNat, c j = 0 := by
  let M : ℕ := (mL + mR).toNat
  have hMZ : (M : ℤ) = mL + mR := Int.toNat_of_nonneg (by omega)
  have hstep : ∀ (c' : Fin M → PowerSeries K) (q' : PowerSeries (LaurentSeries K)),
      nodeWeightedMem e 0 q' →
      (∑ j : Fin M, PowerSeries.map HahnSeries.C (c' j) *
        nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)) = q' * h) →
      ∃ (c'' : Fin M → PowerSeries K) (q'' : PowerSeries (LaurentSeries K)),
        nodeWeightedMem e 0 q'' ∧
        (∀ j, c' j = PowerSeries.X * c'' j) ∧
        (∑ j : Fin M, PowerSeries.map HahnSeries.C (c'' j) *
          nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)) = q'' * h) := by
    intro c' q' hq' heq'
    let pPlus : PowerSeries K := PowerSeries.mk fun r ↦ nodeLeadCoeff e 0 q' (r : ℤ)
    let pMinus : PowerSeries K := PowerSeries.mk fun r ↦
      if r = 0 then 0 else nodeLeadCoeff e 0 q' (-(r : ℤ))
    have hpMinus0 : PowerSeries.constantCoeff pMinus = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]; simp [pMinus]
    have hq_rem_mem : nodeWeightedMem e 0 (q' - liftLeftR0 pPlus - liftRightR0 e pMinus) :=
      nodeWeightedMem_sub (nodeWeightedMem_sub hq' (liftLeftR0_mem e pPlus))
        (liftRightR0_mem he pMinus)
    have hq_rem_lead : ∀ n : ℤ,
        nodeLeadCoeff e 0 (q' - liftLeftR0 pPlus - liftRightR0 e pMinus) n = 0 := by
      intro n
      have hlin : nodeLeadCoeff e 0 (q' - liftLeftR0 pPlus - liftRightR0 e pMinus) n =
          nodeLeadCoeff e 0 q' n - nodeLeadCoeff e 0 (liftLeftR0 pPlus) n -
            nodeLeadCoeff e 0 (liftRightR0 e pMinus) n := by
        simp [nodeLeadCoeff_def]
      rw [hlin]
      by_cases hn : 0 ≤ n
      · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hn
        have hw0 : nodeWeight e 0 (r : ℤ) = 0 := by
          have : (nodeWeight e 0 (r : ℤ) : ℤ) = 0 := by
            rw [nodeWeight_cast]; exact max_eq_left (by nlinarith)
          exact_mod_cast this
        have hL : nodeLeadCoeff e 0 (liftLeftR0 pPlus) (r : ℤ) = nodeLeadCoeff e 0 q' (r : ℤ) := by
          simp [nodeLeadCoeff_def, hw0, liftLeftR0_def, pPlus]
        have hR : nodeLeadCoeff e 0 (liftRightR0 e pMinus) (r : ℤ) = 0 := by
          simp [nodeLeadCoeff_def, hw0, liftRightR0_def]
        rw [hL, hR, sub_self, sub_zero]
      · push Not at hn
        let r : ℕ := (-n).toNat
        have hr_pos : 1 ≤ r := by omega
        have hn_eq : n = -(r : ℤ) := by omega
        have hwr : nodeWeight e 0 n = e * r := by
          have : (nodeWeight e 0 n : ℤ) = (e * r : ℕ) := by
            rw [nodeWeight_cast, hn_eq]; push_cast
            have : 0 ≤ (e : ℤ) * (r : ℤ) := by positivity
            rw [show (0 : ℤ) - (e : ℤ) * -(r : ℤ) = (e : ℤ) * (r : ℤ) by ring, max_eq_right this]
          exact_mod_cast this
        have hL : nodeLeadCoeff e 0 (liftLeftR0 pPlus) n = 0 := by
          simp only [nodeLeadCoeff_def, hwr, liftLeftR0_def, PowerSeries.coeff_C]
          have hne0 : e * r ≠ 0 := by positivity
          simp [hne0]
        have hR : nodeLeadCoeff e 0 (liftRightR0 e pMinus) n = nodeLeadCoeff e 0 q' n := by
          simp only [nodeLeadCoeff_def, hwr, liftRightR0_def, PowerSeries.coeff_mk]
          have hne0 : e * r ≠ 0 := by positivity
          have hdvd : e ∣ e * r := dvd_mul_right e r
          have hdiv : e * r / e = r := Nat.mul_div_cancel_left r (by omega)
          split_ifs with hcond
          · rw [hdiv, hn_eq, HahnSeries.coeff_single_same]
            simp only [pMinus, PowerSeries.coeff_mk, show r ≠ 0 by omega, ↓reduceIte,
              nodeLeadCoeff_def]
            rw [← hn_eq, hwr, hn_eq]
          · exact absurd ⟨hdvd, hne0⟩ hcond
        rw [hL, hR, sub_zero, sub_self]
    obtain ⟨qRest, hqRest_mem, hqRest_eq⟩ :=
      exists_X_mul_of_nodeLeadCoeff_eq_zero hq_rem_mem hq_rem_lead
    have hq'_decomp : q' = liftLeftR0 pPlus + liftRightR0 e pMinus + PowerSeries.X * qRest := by
      linear_combination hqRest_eq
    have hlead_decomp : ∀ n : ℤ,
        nodeLeadCoeff e Δ (q' * h) n =
          nodeLeadCoeff e Δ (liftLeftR0 pPlus * h) n +
          nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n := by
      intro n
      have hmul : q' * h = liftLeftR0 pPlus * h + liftRightR0 e pMinus * h +
          PowerSeries.X * (qRest * h) := by
        rw [hq'_decomp]; ring
      rw [hmul]
      have hlin : nodeLeadCoeff e Δ (liftLeftR0 pPlus * h + liftRightR0 e pMinus * h +
          PowerSeries.X * (qRest * h)) n =
        nodeLeadCoeff e Δ (liftLeftR0 pPlus * h) n +
        nodeLeadCoeff e Δ (liftRightR0 e pMinus * h) n +
        nodeLeadCoeff e Δ (PowerSeries.X * (qRest * h)) n := by
        simp [nodeLeadCoeff_def]
      rw [hlin, nodeLeadCoeff_X_mul_eq_zero (nodeWeightedMem_mul_left hqRest_mem hh) n, add_zero]
    have hpPlus0 : pPlus = 0 := by
      ext r
      rw [map_zero]
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        have h0 := congrArg (fun f ↦ nodeLeadCoeff e Δ f (mL + (r : ℤ))) heq'
        have hnot : ¬ (-mR ≤ mL + (r : ℤ) ∧ mL + (r : ℤ) < mL) := by omega
        rw [nodeLeadCoeff_sum_basisElem hMZ] at h0
        simp only [hnot, ↓reduceDIte] at h0
        rw [hlead_decomp,
          nodeLeadCoeff_liftRightR0_mul_left_zero he hh hstrict.2.2 pMinus
            (mL + (r : ℤ)) (by omega),
          add_zero,
          nodeLeadCoeff_liftLeftR0_mul he hh (Or.inr hstrict) hmid pPlus (mL + (r : ℤ))
            (by omega)] at h0
        have htoNat : (mL + (r : ℤ) - mL).toNat = r := by omega
        rw [htoNat, Finset.sum_range_succ] at h0
        have hprev : ∑ k ∈ Finset.range r,
            PowerSeries.coeff k pPlus * nodeLeadCoeff e Δ h (mL + (r : ℤ) - (k : ℤ)) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk), zero_mul]
        rw [hprev, zero_add, show mL + (r : ℤ) - (r : ℤ) = mL by ring] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right hLne
    have hpMinus_zero : pMinus = 0 := by
      ext r
      rw [map_zero]
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        cases r with
        | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hpMinus0
        | succ k =>
          have h0 := congrArg (fun f ↦ nodeLeadCoeff e Δ f (-mR - ((k + 1 : ℕ) : ℤ))) heq'
          have hnot : ¬ (-mR ≤ -mR - ((k + 1 : ℕ) : ℤ) ∧ -mR - ((k + 1 : ℕ) : ℤ) < mL) := by omega
          rw [nodeLeadCoeff_sum_basisElem hMZ] at h0
          simp only [hnot, ↓reduceDIte] at h0
          rw [hlead_decomp, hpPlus0] at h0
          have hL0 : liftLeftR0 (0 : PowerSeries K) = 0 := by
            ext j n; simp [liftLeftR0_def]
          have hlead0 : nodeLeadCoeff e Δ (0 : PowerSeries (LaurentSeries K))
              (-mR - ((k + 1 : ℕ) : ℤ)) = 0 := by simp [nodeLeadCoeff_def]
          rw [hL0, zero_mul, hlead0, zero_add,
            nodeLeadCoeff_liftRightR0_mul_right he hh hstrict.2.1 hstrict.2.2 hmid pMinus hpMinus0
              (-mR - ((k + 1 : ℕ) : ℤ)) (by omega)] at h0
          have htoNat : (-mR - (-mR - ((k + 1 : ℕ) : ℤ))).toNat = k + 1 := by omega
          rw [htoNat] at h0
          have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)] at h0
          have hprev : ∑ l ∈ Finset.Icc 1 k, PowerSeries.coeff l pMinus *
              nodeLeadCoeff e Δ h (-mR - ((k + 1 : ℕ) : ℤ) + (l : ℤ)) = 0 :=
            Finset.sum_eq_zero fun l hl ↦ by
              rw [ih l (by have := (Finset.mem_Icc.mp hl).2; omega), zero_mul]
          rw [hprev, add_zero, show -mR - ((k + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = -mR by ring]
            at h0
          exact (mul_eq_zero.mp h0.symm).resolve_right hRne
    have hq'_X : q' = PowerSeries.X * qRest := by
      have hL0 : liftLeftR0 (0 : PowerSeries K) = 0 := by ext j n; simp [liftLeftR0_def]
      have hR0 : liftRightR0 e (0 : PowerSeries K) = 0 := by ext j n; simp [liftRightR0_def]
      rw [hq'_decomp, hpPlus0, hpMinus_zero, hL0, hR0, add_zero, zero_add]
    have hc'_const0 : ∀ j : Fin M, PowerSeries.constantCoeff (c' j) = 0 := by
      intro j
      have h0 := congrArg (fun f ↦ nodeLeadCoeff e Δ f (-mR + (j.1 : ℤ))) heq'
      have hcond : -mR ≤ -mR + (j.1 : ℤ) ∧ -mR + (j.1 : ℤ) < mL := by omega
      rw [nodeLeadCoeff_sum_basisElem hMZ] at h0
      simp only [hcond, and_self, ↓reduceDIte] at h0
      have hj_eq : (⟨(-mR + (j.1 : ℤ) + mR).toNat, by omega⟩ : Fin M) = j :=
        Fin.ext (by dsimp; omega)
      rw [hj_eq, hq'_X, mul_assoc,
        nodeLeadCoeff_X_mul_eq_zero (nodeWeightedMem_mul_left hqRest_mem hh)] at h0
      exact h0
    let c'' : Fin M → PowerSeries K := fun j ↦
      PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (c' j)
    have hc'_eq : ∀ j : Fin M, c' j = PowerSeries.X * c'' j := fun j ↦ by
      ext n
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
        exact hc'_const0 j
      | succ k => rw [PowerSeries.coeff_succ_X_mul]; simp [c'']
    refine ⟨c'', qRest, hqRest_mem, hc'_eq, ?_⟩
    have hX_mul : PowerSeries.X * (∑ j : Fin M, PowerSeries.map HahnSeries.C (c'' j) *
        nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ))) = PowerSeries.X * (qRest * h) := by
      rw [← mul_assoc, ← hq'_X, ← heq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hc'_eq j, map_mul, PowerSeries.map_X, mul_assoc]
    refine PowerSeries.ext fun n ↦ ?_
    have hn := congrArg (PowerSeries.coeff (n + 1)) hX_mul
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at hn
  have hcoeff0 : ∀ (N : ℕ) (c' : Fin M → PowerSeries K) (q' : PowerSeries (LaurentSeries K)),
      nodeWeightedMem e 0 q' →
      (∑ j : Fin M, PowerSeries.map HahnSeries.C (c' j) *
        nodeWeightedBasisElem K e Δ (-mR + (j.1 : ℤ)) = q' * h) →
      ∀ j : Fin M, PowerSeries.coeff N (c' j) = 0 := by
    intro N
    induction N with
    | zero =>
      intro c' q' hq' heq' j
      obtain ⟨c'', _, _, hc'eq, _⟩ := hstep c' q' hq' heq'
      rw [hc'eq j, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    | succ k ih =>
      intro c' q' hq' heq' j
      obtain ⟨c'', q'', hq'', hc'eq, heq''⟩ := hstep c' q' hq' heq'
      rw [hc'eq j, PowerSeries.coeff_succ_X_mul]
      exact ih c'' q'' hq'' heq'' j
  intro j; ext N; rw [map_zero]; exact hcoeff0 N c q hq heq j

/-- Matrix action of a unit `u ∈ (nodeSubring K e)ˣ` on the weighted basis modulo `hTilde`:
the resulting `M × M` matrix over `PowerSeries K` has unit determinant. -/
theorem nodeWeighted_unit_matrix {e : ℕ} (he : 1 ≤ e) {Δ mL mR : ℤ}
    {h : PowerSeries (LaurentSeries K)} (hh : nodeWeightedMem e Δ h)
    (hstrict : 0 < mL + mR ∧ -(e : ℤ) * mR < Δ ∧ Δ < (e : ℤ) * mL)
    (hmid : ∀ s : ℤ, -mR < s → s < mL → nodeLeadCoeff e Δ h s = 0)
    (hLne : nodeLeadCoeff e Δ h mL ≠ 0)
    (hRne : nodeLeadCoeff e Δ h (-mR) ≠ 0)
    {u : nodeSubring K e} (hu : IsUnit u) :
    let M : ℕ := (mL + mR).toNat
    ∃ (Mu : Matrix (Fin M) (Fin M) (PowerSeries K))
      (qu : Fin M → PowerSeries (LaurentSeries K)),
      IsUnit Mu.det ∧
      (∀ r : Fin M, nodeWeightedMem e 0 (qu r)) ∧
      (∀ r : Fin M,
        nodeToLeft K he u * nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) =
          (∑ s : Fin M, PowerSeries.map HahnSeries.C (Mu r s) *
            nodeWeightedBasisElem K e Δ (-mR + (s.1 : ℤ))) + qu r * h) := by
  dsimp only
  let M : ℕ := (mL + mR).toNat
  obtain ⟨uU, rfl⟩ := hu
  let build : ∀ (v : nodeSubring K e),
      ∃ (Mv : Matrix (Fin M) (Fin M) (PowerSeries K))
        (qv : Fin M → PowerSeries (LaurentSeries K)),
        (∀ r : Fin M, nodeWeightedMem e 0 (qv r)) ∧
        (∀ r : Fin M,
          nodeToLeft K he v * nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) =
            (∑ s : Fin M, PowerSeries.map HahnSeries.C (Mv r s) *
              nodeWeightedBasisElem K e Δ (-mR + (s.1 : ℤ))) + qv r * h) := fun v ↦ by
    have hex : ∀ r : Fin M, ∃ (c : Fin M → PowerSeries K) (q : PowerSeries (LaurentSeries K)),
        nodeWeightedMem e 0 q ∧
        nodeToLeft K he v * nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) =
          (∑ s : Fin M, PowerSeries.map HahnSeries.C (c s) *
            nodeWeightedBasisElem K e Δ (-mR + (s.1 : ℤ))) + q * h := fun r ↦ by
      obtain ⟨c, q, hq, heq, _⟩ := nodeWeighted_div_span he hh (Or.inr hstrict) hmid hLne hRne _
        (nodeWeightedMem_mul_left (nodeToLeft_mem_weighted_zero he v)
          (nodeWeightedBasisElem_mem K e Δ (-mR + (r.1 : ℤ))))
      exact ⟨c, q, hq, heq⟩
    choose Mv qv hqv hveq using hex
    exact ⟨Mv, qv, hqv, hveq⟩
  obtain ⟨Mu, qu, hqu, hueq⟩ := build uU.1
  obtain ⟨Mv, qv, hqv, hveq⟩ := build (↑uU⁻¹ : nodeSubring K e)
  have hmul_id : Mv * Mu = 1 := by
    refine Matrix.ext fun r s ↦ ?_
    have hcomp : nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) =
        (∑ t : Fin M, PowerSeries.map HahnSeries.C ((Mv * Mu) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ))) +
        (nodeToLeft K he uU.1 * qv r + ∑ k : Fin M, PowerSeries.map HahnSeries.C (Mv r k) * qu k) *
          h := by
      have h1 : nodeToLeft K he uU.1 * (nodeToLeft K he (↑uU⁻¹ : nodeSubring K e) *
          nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ))) =
          nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) := by
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      rw [← h1, hveq r, mul_add, Finset.mul_sum]
      have hterm : ∀ k : Fin M,
          nodeToLeft K he uU.1 * (PowerSeries.map HahnSeries.C (Mv r k) *
            nodeWeightedBasisElem K e Δ (-mR + (k.1 : ℤ))) =
          (∑ t : Fin M, PowerSeries.map HahnSeries.C (Mv r k * Mu k t) *
            nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ))) +
          (PowerSeries.map HahnSeries.C (Mv r k) * qu k) * h := fun k ↦ by
        rw [mul_left_comm, hueq k, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun t _ ↦ by rw [map_mul, mul_assoc]
        · ring
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib, Finset.sum_comm]
      have hsum_mat : ∑ t : Fin M, ∑ k : Fin M, PowerSeries.map HahnSeries.C (Mv r k * Mu k t) *
            nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ)) =
          ∑ t : Fin M, PowerSeries.map HahnSeries.C ((Mv * Mu) r t) *
            nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_mul, ← map_sum]; rfl
      rw [hsum_mat, ← Finset.sum_mul, add_assoc]
      congr 1; ring
    have hdiff : ∑ t : Fin M, PowerSeries.map HahnSeries.C (((Mv * Mu) - 1) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ)) =
        (-(nodeToLeft K he uU.1 * qv r +
          ∑ k : Fin M, PowerSeries.map HahnSeries.C (Mv r k) * qu k)) * h := by
      have h1 : ∑ t : Fin M, PowerSeries.map HahnSeries.C ((1 : Matrix (Fin M) (Fin M) _) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ)) =
          nodeWeightedBasisElem K e Δ (-mR + (r.1 : ℤ)) := by
        refine (Finset.sum_eq_single r (fun t _ hne ↦ by simp [hne.symm])
          (by simp)).trans ?_
        simp
      have hsub : ∑ t : Fin M, PowerSeries.map HahnSeries.C (((Mv * Mu) - 1) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ)) =
        (∑ t : Fin M, PowerSeries.map HahnSeries.C ((Mv * Mu) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ))) -
        (∑ t : Fin M, PowerSeries.map HahnSeries.C ((1 : Matrix (Fin M) (Fin M) _) r t) *
          nodeWeightedBasisElem K e Δ (-mR + (t.1 : ℤ))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ ↦ by
          simp only [Matrix.sub_apply, map_sub, sub_mul]
      rw [hsub, h1]; linear_combination -hcomp
    have hqtot_mem : nodeWeightedMem e 0 (-(nodeToLeft K he uU.1 * qv r +
        ∑ k : Fin M, PowerSeries.map HahnSeries.C (Mv r k) * qu k)) := by
      have hmap_mem : ∀ p : PowerSeries K, nodeWeightedMem e 0 (PowerSeries.map HahnSeries.C p) :=
        fun p j n hne ↦ by
          rw [PowerSeries.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single] at hne
          split_ifs at hne with hn
          · subst hn; simp
          · exact absurd rfl hne
      have hsum_mem : ∀ s : Finset (Fin M), nodeWeightedMem e 0
          (∑ k ∈ s, PowerSeries.map HahnSeries.C (Mv r k) * qu k) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using nodeWeightedMem_zero K e 0
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          exact nodeWeightedMem_add (nodeWeightedMem_mul_left (hmap_mem _) (hqu a)) ih
      have hpos := nodeWeightedMem_add
        (nodeWeightedMem_mul_left (nodeToLeft_mem_weighted_zero he uU.1) (hqv r))
        (hsum_mem Finset.univ)
      simpa using nodeWeightedMem_sub (nodeWeightedMem_zero K e 0) hpos
    have hzero := nodeWeighted_div_span_unique he hh hstrict hmid hLne hRne hqtot_mem hdiff s
    exact sub_eq_zero.mp hzero
  have hdet_unit : IsUnit Mu.det := isUnit_iff_exists_inv.mpr ⟨Mv.det, by
    rw [mul_comm, ← Matrix.det_mul, hmul_id, Matrix.det_one]⟩
  exact ⟨Mu, qu, hdet_unit, hqu, hueq⟩

end CompanionLinearAlgebra

section PlaceQuotientAlgebra

variable {K F : Type u} [Field K]
variable [Field F] [Algebra (LaurentSeries K) F]

/-- The `k`-th power of the maximal ideal of `Q.integers`, generated by `π_Q ^ k`. -/
noncomputable def placePowIdeal (Q : Place (LaurentSeries K) F) (k : ℕ) :
    Ideal Q.integers :=
  Ideal.span {⟨Classical.choose Q.exists_isUniformizer,
    Q.mem_integers_iff_ord_nonneg.mpr (by
      rw [Q.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec Q.exists_isUniformizer)]
      exact zero_le_one)⟩ ^ k}

/-- Membership in `placePowIdeal Q k` is characterized by `x = 0 ∨ k ≤ Q.ord x`. -/
@[simp]
theorem mem_placePowIdeal_iff (Q : Place (LaurentSeries K) F) (k : ℕ) (x : Q.integers) :
    x ∈ placePowIdeal Q k ↔ x.1 = 0 ∨ (k : ℤ) ≤ Q.ord x.1 := by
  let π : Q.integers := ⟨Classical.choose Q.exists_isUniformizer,
    Q.mem_integers_iff_ord_nonneg.mpr (by
      rw [Q.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec Q.exists_isUniformizer)]
      exact zero_le_one)⟩
  have hπ_ord : Q.ord π.1 = 1 :=
    Q.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec Q.exists_isUniformizer)
  have hπ_ne : π.1 ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at hπ_ord; omega
  change x ∈ Ideal.span {π ^ k} ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r.1 = 0
    · left; simp [hr]
    · right
      have hr_nn : 0 ≤ Q.ord r.1 := Q.mem_integers_iff_ord_nonneg.mp r.2
      change (k : ℤ) ≤ Q.ord (π.1 ^ k * r.1)
      rw [Q.ord_mul (pow_ne_zero k hπ_ne) hr, Q.ord_pow, hπ_ord, mul_one]
      omega
  · rintro (hx0 | hord)
    · exact ⟨0, Subtype.ext (by simp [hx0])⟩
    · by_cases hx : x.1 = 0
      · exact ⟨0, Subtype.ext (by simp [hx])⟩
      · have hr_mem : x.1 / π.1 ^ k ∈ Q.integers := by
          rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div hx (pow_ne_zero k hπ_ne), Q.ord_pow, hπ_ord,
            mul_one]
          omega
        refine ⟨⟨x.1 / π.1 ^ k, hr_mem⟩, Subtype.ext ?_⟩
        change x.1 = π.1 ^ k * (x.1 / π.1 ^ k)
        rw [mul_div_cancel₀ _ (pow_ne_zero k hπ_ne)]

/-- Dimension and multiplication-by-`u` determinant on `Q.integers ⧸ placePowIdeal Q k`. -/
theorem placeQuot_finrank_and_det (hF : IsFunctionField (LaurentSeries K) F)
    (Q : Place (LaurentSeries K) F) (k : ℕ) (u : Q.integers) :
    let _ : Algebra (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q k) :=
      Ideal.Quotient.algebra (LaurentSeries K)
    FiniteDimensional (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q k) ∧
    Module.finrank (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q k) = k * Q.degree ∧
    LinearMap.det (LinearMap.mulLeft (LaurentSeries K)
      (Ideal.Quotient.mk (placePowIdeal Q k) u)) =
      (Algebra.norm (LaurentSeries K) (placeResidue Q u.2)) ^ k := by
  have _ : FiniteDimensional (LaurentSeries K) Q.ResidueField :=
    Q.finiteDimensional_residueField hF
  let π : Q.integers := ⟨Classical.choose Q.exists_isUniformizer,
    Q.mem_integers_iff_ord_nonneg.mpr (by
      rw [Q.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec Q.exists_isUniformizer)]
      exact zero_le_one)⟩
  have hπ_ord : Q.ord π.1 = 1 :=
    Q.isUniformizer_iff_ord_eq_one.mp (Classical.choose_spec Q.exists_isUniformizer)
  have hπ_ne : π.1 ≠ 0 := fun h0 ↦ by rw [h0, Q.ord_zero] at hπ_ord; omega
  induction k with
  | zero =>
    let _ : Algebra (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q 0) :=
      Ideal.Quotient.algebra (LaurentSeries K)
    have htop : placePowIdeal Q 0 = ⊤ := by
      rw [Ideal.eq_top_iff_one, mem_placePowIdeal_iff]
      right; simp
    have hsub : Subsingleton (Q.integers ⧸ placePowIdeal Q 0) :=
      ⟨fun a b ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
        rw [Ideal.Quotient.eq, htop]; trivial⟩
    have hfin : Module.finrank (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q 0) = 0 :=
      Module.finrank_zero_of_subsingleton
    have hfd0 : FiniteDimensional (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q 0) :=
      Module.finite_def.mpr ⟨∅, by
        rw [Finset.coe_empty, Submodule.span_empty, eq_top_iff]
        intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
    refine ⟨hfd0, by simp [hfin], ?_⟩
    rw [pow_zero]
    let b : Module.Basis (Fin 0) (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q 0) :=
      Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type (fun x _ ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    rw [← LinearMap.det_toMatrix b, Matrix.det_isEmpty]
  | succ k ih =>
    let _ : Algebra (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q k) :=
      Ideal.Quotient.algebra (LaurentSeries K)
    let _ : Algebra (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (k + 1)) :=
      Ideal.Quotient.algebra (LaurentSeries K)
    obtain ⟨hfd_k, hfr_k, hdet_k⟩ := ih
    have hle : placePowIdeal Q (k + 1) ≤ placePowIdeal Q k := fun x hx ↦ by
      rw [mem_placePowIdeal_iff] at hx ⊢
      exact hx.imp_right fun h ↦ by omega
    let qRing : (Q.integers ⧸ placePowIdeal Q (k + 1)) →+* (Q.integers ⧸ placePowIdeal Q k) :=
      Ideal.Quotient.factor hle
    let qLin : (Q.integers ⧸ placePowIdeal Q (k + 1)) →ₗ[LaurentSeries K]
        (Q.integers ⧸ placePowIdeal Q k) :=
      { toFun := qRing
        map_add' := qRing.map_add
        map_smul' := fun c x ↦ by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl }
    have hq_surj : Function.Surjective qLin := Ideal.Quotient.factor_surjective hle
    let W : Submodule (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (k + 1)) := LinearMap.ker qLin
    let eQuot : ((Q.integers ⧸ placePowIdeal Q (k + 1)) ⧸ W) ≃ₗ[LaurentSeries K]
        (Q.integers ⧸ placePowIdeal Q k) :=
      qLin.quotKerEquivOfSurjective hq_surj
    -- Build `Q.ResidueField ≃ₗ[LaurentSeries K] W` via `residue r ↦ mk (r * π ^ k)`.
    let liftFun : Q.integers →ₗ[LaurentSeries K] W :=
      { toFun := fun r ↦ ⟨Ideal.Quotient.mk (placePowIdeal Q (k + 1)) (r * π ^ k), by
          change Ideal.Quotient.mk (placePowIdeal Q k) (r * π ^ k) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, mem_placePowIdeal_iff]
          by_cases hr : r.1 = 0
          · left; simp [hr]
          · right
            have hr_nn : 0 ≤ Q.ord r.1 := Q.mem_integers_iff_ord_nonneg.mp r.2
            change (k : ℤ) ≤ Q.ord (r.1 * π.1 ^ k)
            rw [Q.ord_mul hr (pow_ne_zero k hπ_ne), Q.ord_pow, hπ_ord, mul_one]
            omega⟩
        map_add' := fun r₁ r₂ ↦ Subtype.ext (by
          change Ideal.Quotient.mk _ ((r₁ + r₂) * π ^ k) =
            Ideal.Quotient.mk _ (r₁ * π ^ k) + Ideal.Quotient.mk _ (r₂ * π ^ k)
          rw [add_mul, map_add])
        map_smul' := fun c r ↦ Subtype.ext (by
          change Ideal.Quotient.mk _ ((algebraMap (LaurentSeries K) Q.integers c * r) * π ^ k) =
            c • Ideal.Quotient.mk _ (r * π ^ k)
          rw [mul_assoc]; rfl) }
    have hker_lift : LinearMap.ker liftFun =
        (IsLocalRing.maximalIdeal Q.integers).restrictScalars (LaurentSeries K) := by
      ext r
      simp only [LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero,
        Submodule.restrictScalars_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      change Ideal.Quotient.mk (placePowIdeal Q (k + 1)) (r * π ^ k) = 0 ↔ ¬ IsUnit r
      rw [Ideal.Quotient.eq_zero_iff_mem, mem_placePowIdeal_iff]
      change (r.1 * π.1 ^ k = 0 ∨ ((k + 1 : ℕ) : ℤ) ≤ Q.ord (r.1 * π.1 ^ k)) ↔ ¬ IsUnit r
      have hunit_iff : IsUnit r ↔ r.1 ≠ 0 ∧ Q.ord r.1 = 0 := by
        constructor
        · intro hu
          obtain ⟨v, hv⟩ := hu.exists_right_inv
          have hv1 : r.1 * v.1 = 1 := congrArg Subtype.val hv
          have hr_ne : r.1 ≠ 0 :=
            fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [h0] using hv1.symm)
          have hv_ne : v.1 ≠ 0 :=
            fun h0 ↦ (one_ne_zero : (1 : F) ≠ 0) (by simpa [h0] using hv1.symm)
          have hord := congrArg Q.ord hv1
          rw [Q.ord_mul hr_ne hv_ne, Q.ord_one] at hord
          have hr_nn : 0 ≤ Q.ord r.1 := Q.mem_integers_iff_ord_nonneg.mp r.2
          have hv_nn : 0 ≤ Q.ord v.1 := Q.mem_integers_iff_ord_nonneg.mp v.2
          exact ⟨hr_ne, by omega⟩
        · rintro ⟨hr_ne, hr_ord⟩
          have hinv : r.1⁻¹ ∈ Q.integers := by
            rw [Q.mem_integers_iff_ord_nonneg, Q.ord_inv]; omega
          exact isUnit_iff_exists_inv.mpr ⟨⟨r.1⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hr_ne)⟩
      rw [hunit_iff]
      by_cases hr : r.1 = 0
      · simp [hr]
      · have hr_nn : 0 ≤ Q.ord r.1 := Q.mem_integers_iff_ord_nonneg.mp r.2
        rw [Q.ord_mul hr (pow_ne_zero k hπ_ne), Q.ord_pow, hπ_ord, mul_one]
        constructor
        · rintro (h0 | hge) ⟨_, hord0⟩
          · exact mul_ne_zero hr (pow_ne_zero k hπ_ne) h0
          · omega
        · intro hnot
          right
          have hord_ne : Q.ord r.1 ≠ 0 := fun h0 ↦ hnot ⟨hr, h0⟩
          omega
    have hlift_surj : Function.Surjective liftFun := by
      rintro ⟨x, hx⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hy : y ∈ placePowIdeal Q k := by
        have h0 : Ideal.Quotient.mk (placePowIdeal Q k) y = 0 := hx
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [mem_placePowIdeal_iff] at hy
      rcases hy with hy0 | hord
      · refine ⟨0, Subtype.ext ?_⟩
        have : y = 0 := Subtype.ext hy0
        simp [liftFun, this]
      · by_cases hy0 : y.1 = 0
        · refine ⟨0, Subtype.ext ?_⟩
          have : y = 0 := Subtype.ext hy0
          simp [liftFun, this]
        · have hr_mem : y.1 / π.1 ^ k ∈ Q.integers := by
            rw [Q.mem_integers_iff_ord_nonneg, Q.ord_div hy0 (pow_ne_zero k hπ_ne), Q.ord_pow,
              hπ_ord, mul_one]
            omega
          refine ⟨⟨y.1 / π.1 ^ k, hr_mem⟩, Subtype.ext ?_⟩
          change Ideal.Quotient.mk _ (⟨y.1 / π.1 ^ k, hr_mem⟩ * π ^ k) = Ideal.Quotient.mk _ y
          congr 1; apply Subtype.ext
          change (y.1 / π.1 ^ k) * π.1 ^ k = y.1
          exact div_mul_cancel₀ _ (pow_ne_zero k hπ_ne)
    let resLin : Q.integers →ₗ[LaurentSeries K] Q.ResidueField :=
      { toFun := IsLocalRing.residue Q.integers
        map_add' := map_add _
        map_smul' := fun c r ↦ by
          change IsLocalRing.residue Q.integers (algebraMap (LaurentSeries K) Q.integers c * r) =
            c • IsLocalRing.residue Q.integers r
          rw [map_mul]; rfl }
    have hres_surj : Function.Surjective resLin := Ideal.Quotient.mk_surjective
    have hker_res : LinearMap.ker resLin =
        (IsLocalRing.maximalIdeal Q.integers).restrictScalars (LaurentSeries K) := by
      ext r
      exact Ideal.Quotient.eq_zero_iff_mem
    let eW : Q.ResidueField ≃ₗ[LaurentSeries K] W :=
      (resLin.quotKerEquivOfSurjective hres_surj).symm.trans
        ((Submodule.quotEquivOfEq _ _ (hker_res.trans hker_lift.symm)).trans
          (liftFun.quotKerEquivOfSurjective hlift_surj))
    have heW_apply : ∀ r : Q.integers, eW (IsLocalRing.residue Q.integers r) = liftFun r := by
      intro r
      have h1 : (resLin.quotKerEquivOfSurjective hres_surj).symm
          (IsLocalRing.residue Q.integers r) = Submodule.Quotient.mk r := by
        apply (resLin.quotKerEquivOfSurjective hres_surj).injective
        rw [LinearEquiv.apply_symm_apply]; rfl
      simp only [eW, LinearEquiv.trans_apply, h1]
      rfl
    have hfd_W : FiniteDimensional (LaurentSeries K) W :=
      Module.Finite.equiv eW
    have hfd_Q : FiniteDimensional (LaurentSeries K) ((Q.integers ⧸ placePowIdeal Q (k + 1)) ⧸ W) :=
      Module.Finite.equiv eQuot.symm
    have hfd_succ : FiniteDimensional (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (k + 1)) :=
      Module.Finite.of_submodule_quotient W
    have hfr_W : Module.finrank (LaurentSeries K) W = Q.degree := by
      rw [← eW.finrank_eq, Q.degree_eq_finrank]
    have hfr_Q : Module.finrank (LaurentSeries K) ((Q.integers ⧸ placePowIdeal Q (k + 1)) ⧸ W) =
        k * Q.degree := by
      rw [eQuot.finrank_eq, hfr_k]
    have hfr_succ : Module.finrank (LaurentSeries K) (Q.integers ⧸ placePowIdeal Q (k + 1)) =
        (k + 1) * Q.degree := by
      have hadd := Submodule.finrank_quotient_add_finrank W
      rw [hfr_Q, hfr_W] at hadd
      rw [← hadd]; ring
    let f : (Q.integers ⧸ placePowIdeal Q (k + 1)) →ₗ[LaurentSeries K]
        (Q.integers ⧸ placePowIdeal Q (k + 1)) :=
      LinearMap.mulLeft (LaurentSeries K) (Ideal.Quotient.mk (placePowIdeal Q (k + 1)) u)
    have hfW : W ≤ W.comap f := by
      intro x hx
      change qRing (Ideal.Quotient.mk (placePowIdeal Q (k + 1)) u * x) = 0
      rw [map_mul, show qRing x = 0 from hx, mul_zero]
    have hdet_split := LinearMap.det_eq_det_mul_det W f hfW
    have hconj_W : (eW : Q.ResidueField →ₗ[LaurentSeries K] W) ∘ₗ
        LinearMap.mulLeft (LaurentSeries K) (placeResidue Q u.2) ∘ₗ
        (eW.symm : W →ₗ[LaurentSeries K] Q.ResidueField) = f.restrict hfW := by
      refine LinearMap.ext fun w ↦ ?_
      obtain ⟨r, rfl⟩ := hlift_surj w
      have hpre : eW.symm (liftFun r) = IsLocalRing.residue Q.integers r := by
        rw [← heW_apply r, LinearEquiv.symm_apply_apply]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hpre]
      change eW (IsLocalRing.residue Q.integers u * IsLocalRing.residue Q.integers r) =
        f.restrict hfW (liftFun r)
      rw [← map_mul, heW_apply]
      apply Subtype.ext
      change Ideal.Quotient.mk _ ((u * r) * π ^ k) =
        Ideal.Quotient.mk _ u * Ideal.Quotient.mk _ (r * π ^ k)
      rw [← map_mul, mul_assoc]
    have hconj_Q : (eQuot.symm : (Q.integers ⧸ placePowIdeal Q k) →ₗ[LaurentSeries K]
          ((Q.integers ⧸ placePowIdeal Q (k + 1)) ⧸ W)) ∘ₗ
        LinearMap.mulLeft (LaurentSeries K) (Ideal.Quotient.mk (placePowIdeal Q k) u) ∘ₗ
        (eQuot.symm.symm : ((Q.integers ⧸ placePowIdeal Q (k + 1)) ⧸ W) →ₗ[LaurentSeries K]
          (Q.integers ⧸ placePowIdeal Q k)) = W.mapQ W f hfW := by
      refine LinearMap.ext fun x ↦ ?_
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      apply eQuot.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Submodule.mapQ_apply]
      change Ideal.Quotient.mk (placePowIdeal Q k) u * Ideal.Quotient.mk (placePowIdeal Q k) r =
        qRing (Ideal.Quotient.mk (placePowIdeal Q (k + 1)) u *
          Ideal.Quotient.mk (placePowIdeal Q (k + 1)) r)
      rw [map_mul]; rfl
    have hdet_W : (f.restrict hfW).det = Algebra.norm (LaurentSeries K) (placeResidue Q u.2) := by
      rw [← hconj_W, LinearMap.det_conj]; rfl
    have hdet_Q : (W.mapQ W f hfW).det =
        (Algebra.norm (LaurentSeries K) (placeResidue Q u.2)) ^ k := by
      rw [← hconj_Q, LinearMap.det_conj, hdet_k]
    refine ⟨hfd_succ, hfr_succ, ?_⟩
    rw [hdet_split, hdet_W, hdet_Q, pow_succ']

/-- Determinant of a componentwise endomorphism on a dependent finite product of finite-dimensional
vector spaces over a field. -/
theorem det_pi_dep {L : Type*} [Field L] {ι : Type*}
    (s : Finset ι) (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module L (V i)]
    [∀ i, FiniteDimensional L (V i)] (f : ∀ i, V i →ₗ[L] V i) :
    LinearMap.det (LinearMap.pi fun i : s ↦ (f i.1).comp (LinearMap.proj i)) =
      ∏ i ∈ s, (f i).det := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hsub : Subsingleton (∀ i : ↥(∅ : Finset ι), V i.1) :=
      ⟨fun a b ↦ funext fun i ↦ absurd i.2 (Finset.notMem_empty _)⟩
    let b : Module.Basis (Fin 0) L (∀ i : ↥(∅ : Finset ι), V i.1) :=
      Module.Basis.mk (v := Fin.elim0) linearIndependent_empty_type (fun x _ ↦ by
        rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
    rw [Finset.prod_empty, ← LinearMap.det_toMatrix b, Matrix.det_isEmpty]
  | @insert a s ha ih =>
    let eSplit : (∀ i : ↥(insert a s), V i.1) ≃ₗ[L] V a × (∀ i : ↥s, V i.1) :=
      { toFun := fun v ↦ (v ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i ↦
          if h : i.1 = a then cast (congrArg V h.symm) p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun v ↦ by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨va, vs⟩ ↦ by
          refine Prod.ext (by simp) (funext fun i ↦ ?_)
          have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
          simp [hne]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hconj : (eSplit.symm : (V a × (∀ i : ↥s, V i.1)) →ₗ[L] (∀ i : ↥(insert a s), V i.1)) ∘ₗ
        LinearMap.prodMap (f a) (LinearMap.pi fun i : ↥s ↦ (f i.1).comp (LinearMap.proj i)) ∘ₗ
        (eSplit.symm.symm : (∀ i : ↥(insert a s), V i.1) →ₗ[L] (V a × (∀ i : ↥s, V i.1))) =
        LinearMap.pi fun i : ↥(insert a s) ↦ (f i.1).comp (LinearMap.proj i) := by
      refine LinearMap.ext fun v ↦ funext fun ⟨x, hx⟩ ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
        LinearMap.pi_apply, LinearMap.proj_apply]
      by_cases h : x = a
      · subst h
        change (if h' : x = x then cast (congrArg V h'.symm) (f x (v ⟨x, _⟩)) else _) =
          f x (v ⟨x, _⟩)
        simp
      · change (if h' : x = a then _ else f x (v ⟨x, _⟩)) = f x (v ⟨x, _⟩)
        simp [h]
    rw [← hconj, LinearMap.det_conj, LinearMap.det_prodMap, ih, Finset.prod_insert ha]

end PlaceQuotientAlgebra

end AlgebraicGeometry

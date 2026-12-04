/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.EssHeightRegimes
public import TauCeti.NumberTheory.Height.Twisted.Basic
public import TauCeti.NumberTheory.Height.Twisted.Determinant

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.Algebra.Order.BigOperators.GroupWithZero.Finset
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-height linear-form cell reduction for unit equations

This module reduces the large-height regime of a rank-`r` unit equation `∑ yᵢ = 1` over a number
field `K` to at most `(1 + 32 n²) ^ r` twisted-height cells, each defined by a rational-entry
linear-form system with determinant `±1` at every place (`Δ_L = 1`), zero total weight sum,
`ℓ¹`-weight norm at most `2 n + 1`, and twisted height at most `affMulH y ^ (-7 / (8 n))`.
-/

public noncomputable section

open Finset Function Matrix Module NumberField
open TauCeti TauCeti.GlobalNumberFields

namespace TauCeti

section LargeHeightCells

variable {K : Type*} [Field K]

/-- The `{0, 1}`-entry unit-equation form system for `n ≥ 1` and pivot coordinate `idx : Fin n`:
row `0` is the all-ones vector `(1, …, 1)`, and row `i ≠ 0` is the coordinate form at
`swap 0 idx i`. -/
def essFormMatrix {n : ℕ} (hn : 0 < n) (idx : Fin n) : Fin n → Fin n → K :=
  fun i j ↦ if i = ⟨0, hn⟩ then 1 else if j = Equiv.swap ⟨0, hn⟩ idx i then 1 else 0

theorem essFormMatrix_def {n : ℕ} (hn : 0 < n) (idx : Fin n) (i j : Fin n) :
    essFormMatrix (K := K) hn idx i j =
      if i = ⟨0, hn⟩ then 1 else if j = Equiv.swap ⟨0, hn⟩ idx i then 1 else 0 := by
  rfl

theorem essFormMatrix_row_zero {n : ℕ} (hn : 0 < n) (idx : Fin n) :
    essFormMatrix (K := K) hn idx ⟨0, hn⟩ = fun _ ↦ 1 := by
  ext j
  simp [essFormMatrix_def]

theorem essFormMatrix_row_of_ne_zero {n : ℕ} (hn : 0 < n) (idx : Fin n) {i : Fin n}
    (hi : i ≠ ⟨0, hn⟩) :
    essFormMatrix (K := K) hn idx i =
      Pi.single (M := fun _ : Fin n ↦ K) (Equiv.swap ⟨0, hn⟩ idx i) (1 : K) := by
  ext j
  simp [essFormMatrix_def, hi, Pi.single_apply]

theorem essFormMatrix_dotProduct_zero {n : ℕ} (hn : 0 < n) (idx : Fin n) (x : Fin n → K) :
    essFormMatrix hn idx ⟨0, hn⟩ ⬝ᵥ x = ∑ j : Fin n, x j := by
  simp [essFormMatrix_row_zero, dotProduct]

theorem essFormMatrix_dotProduct_of_ne_zero {n : ℕ} (hn : 0 < n) (idx : Fin n) {i : Fin n}
    (hi : i ≠ ⟨0, hn⟩) (x : Fin n → K) :
    essFormMatrix hn idx i ⬝ᵥ x = x (Equiv.swap ⟨0, hn⟩ idx i) := by
  simp [essFormMatrix_row_of_ne_zero hn idx hi]

/-- The determinant of `essFormMatrix hn idx` is `±1` (specifically the sign of `swap 0 idx`). -/
theorem det_essFormMatrix {n : ℕ} (hn : 0 < n) (idx : Fin n) :
    (Matrix.of (essFormMatrix (K := K) hn idx)).det =
      (Equiv.Perm.sign (Equiv.swap ⟨0, hn⟩ idx) : K) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, hn⟩ idx
  let M' : Matrix (Fin n) (Fin n) K := (Matrix.of (essFormMatrix hn idx)).submatrix id σ
  have htri : M'.IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ ⟨0, hn⟩ := by
      intro h0
      have : j.val < i.val := hij
      simp [h0] at this
    have hne : σ j ≠ σ i := fun h ↦ hij.ne (σ.injective h)
    simp [M', Matrix.submatrix_apply, essFormMatrix_def, hi, σ, hne]
  have hdiag : ∀ i : Fin n, M' i i = 1 := by
    intro i
    simp only [M', Matrix.submatrix_apply, id_eq, Matrix.of_apply, essFormMatrix_def, σ]
    split_ifs <;> simp
  have hdetM' : M'.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  have hperm : M'.det =
      (Equiv.Perm.sign σ : K) * (Matrix.of (essFormMatrix (K := K) hn idx)).det := by
    simpa [M'] using Matrix.det_permute' σ (Matrix.of (essFormMatrix (K := K) hn idx))
  rw [hdetM'] at hperm
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs] at hperm ⊢
    simpa using hperm.symm
  · rw [hs] at hperm ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hperm ⊢
    have hneg := congrArg Neg.neg hperm
    simpa using hneg.symm

theorem isUnit_essFormMatrix {n : ℕ} (hn : 0 < n) (idx : Fin n) :
    IsUnit (Matrix.of (essFormMatrix (K := K) hn idx)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_essFormMatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap ⟨0, hn⟩ idx)) with hs | hs <;>
    simp [hs]

theorem linearIndependent_essFormMatrix {n : ℕ} (hn : 0 < n) (idx : Fin n) :
    LinearIndependent K (essFormMatrix (K := K) hn idx) :=
  Matrix.linearIndependent_row_iff_isUnit.mpr (isUnit_essFormMatrix hn idx)

variable [NumberField K]

theorem normAbs_det_essFormMatrix {n : ℕ} (hn : 0 < n) (idx : Fin n) (v : Place K) :
    normAbs v (Matrix.of (essFormMatrix (K := K) hn idx)).det = 1 := by
  rw [det_essFormMatrix]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap ⟨0, hn⟩ idx)) with hs | hs <;>
    simp [hs]

/-- Projective height vs affine height on unit-equation solutions `∑ yᵢ = 1`:
`H_proj(y) ≤ affMulH y ≤ n * H_proj(y)`. -/
theorem projMulH_le_affMulH_and_affMulH_le_mul_projMulH {n : ℕ} (hn : 0 < n)
    {y : Fin n → Kˣ} (hysum : ∑ i : Fin n, (y i : K) = 1) :
    twistedHeight (coordForms K n) 0 1 (fun i ↦ (y i : K)) ≤ affMulH y ∧
      affMulH y ≤ (n : ℝ) * twistedHeight (coordForms K n) 0 1 (fun i ↦ (y i : K)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hDpos : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have hy_ne : (fun i : Fin n ↦ (y i : K)) ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    exact (y ⟨0, hn⟩).ne_zero this
  have hsupp_aff : Function.HasFiniteMulSupport
      fun v : Place K ↦ max 1 (⨆ i : Fin n, normAbs v (y i : K)) := by
    refine (hasFiniteMulSupport_iSup_normAbs hy_ne).subset fun v hv ↦ ?_
    intro h1
    exact hv (by simp [h1])
  have haff_prod : affMulH y = ∏ᶠ v : Place K, max 1 (⨆ i : Fin n, normAbs v (y i : K)) := by
    let s : Finset (Place K) := (hasFiniteSupport_max_iSup_log_normAbs y).toFinset
    have hlog_eq : ∀ v : Place K,
        Real.exp (max 0 (⨆ i : Fin n, Real.log (normAbs v (y i : K)))) =
          max 1 (⨆ i : Fin n, normAbs v (y i : K)) := fun v ↦ by
      rw [← log_max_one_iSup_normAbs y v,
        Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    rw [affMulH_def, affLogH_def,
      finsum_eq_sum_of_support_subset _ (s := s) (fun v hv ↦
        (Set.Finite.mem_toFinset (hasFiniteSupport_max_iSup_log_normAbs y)).mpr hv),
      Real.exp_sum, finprod_eq_prod_of_mulSupport_subset _ (s := s)]
    · exact Finset.prod_congr rfl fun v _ ↦ hlog_eq v
    · intro v hv
      refine (Set.Finite.mem_toFinset (hasFiniteSupport_max_iSup_log_normAbs y)).mpr ?_
      intro h0
      dsimp only at h0 ⊢
      exact hv (by dsimp only; rw [← hlog_eq v, h0, Real.exp_zero])
  have hproj_eq : twistedHeight (coordForms K n) 0 1 (fun i ↦ (y i : K)) =
      ∏ᶠ v : Place K, ⨆ i : Fin n, normAbs v (y i : K) := by
    rw [twistedHeight_of_ne_zero hy_ne]
    exact finprod_congr fun v ↦ twistedLocalHeight_coordForms_zero v _
  constructor
  · rw [hproj_eq, haff_prod]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_iSup_normAbs hy_ne)
      (fun v ↦ Real.iSup_nonneg fun i ↦ normAbs_nonneg v (y i : K))
      hsupp_aff fun v ↦ le_max_right _ _
  · let fac : Place K → ℝ := fun v ↦ match v with
      | Sum.inl _ => 1
      | Sum.inr w => (n : ℝ) ^ ((w.mult : ℝ) / finrank ℚ K)
    have hsupp_fac : Function.HasFiniteMulSupport fac := by
      refine (Set.finite_range (Sum.inr : InfinitePlace K → Place K)).subset fun v hv ↦ ?_
      cases v with
      | inl _ => exact (hv rfl).elim
      | inr w => exact ⟨w, rfl⟩
    have hprod_fac : ∏ᶠ v : Place K, fac v = (n : ℝ) := by
      let sInf : Finset (Place K) := Finset.univ.image Sum.inr
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := sInf)]
      · rw [Finset.prod_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
        simp only [fac]
        rw [← Real.rpow_sum_of_pos (Nat.cast_pos.mpr hn), ← Finset.sum_div]
        have hmult : (∑ w : InfinitePlace K, (w.mult : ℝ)) = finrank ℚ K := by
          exact_mod_cast InfinitePlace.sum_mult_eq (K := K)
        rw [hmult, div_self (Nat.cast_ne_zero.mpr finrank_pos.ne'), Real.rpow_one]
      · intro v hv
        cases v with
        | inl _ => exact (hv rfl).elim
        | inr w => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ w)
    have hloc : ∀ v : Place K,
        max 1 (⨆ i : Fin n, normAbs v (y i : K)) ≤
          fac v * ⨆ i : Fin n, normAbs v (y i : K) := by
      intro v
      cases v with
      | inl p =>
        simp only [fac, one_mul, normAbs_inl]
        let abv := NumberField.HeightOneSpectrum.adicAbv K p
        have hna : IsNonarchimedean abv :=
          NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv K p
        have h1 : (1 : ℝ) ≤ ⨆ i : Fin n, abv (y i : K) := by
          have hsum := hna.apply_sum_le_sup (s := Finset.univ)
            (g := fun i : Fin n ↦ (y i : K)) Finset.univ_nonempty
          rw [hysum, map_one] at hsum
          refine hsum.trans ?_
          rw [Finset.sup'_le_iff]
          intro i _
          exact le_ciSup (f := fun i ↦ abv (y i : K)) (Set.finite_range _).bddAbove i
        have h1' : (1 : ℝ) ≤ ⨆ i : Fin n, abv (y i : K) ^ ((1 : ℝ) / finrank ℚ K) := by
          obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin n ↦ abv (y i : K)
          have hge : 1 ≤ abv (y i₀ : K) := h1.trans (ciSup_le hi₀)
          exact (Real.one_le_rpow hge (by positivity)).trans
            (le_ciSup (f := fun i ↦ abv (y i : K) ^ ((1 : ℝ) / finrank ℚ K))
              (Set.finite_range _).bddAbove i₀)
        rw [max_eq_right h1']
      | inr w =>
        simp only [fac, normAbs_inr]
        have hαpos : (0 : ℝ) < (w.mult : ℝ) / finrank ℚ K := by
          have hm : (0 : ℝ) < w.mult :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero InfinitePlace.mult_ne_zero)
          exact div_pos hm hDpos
        obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i : Fin n ↦ w (y i : K)
        have hsum : (1 : ℝ) ≤ (n : ℝ) * w (y i₀ : K) := by
          calc (1 : ℝ) = w (∑ i : Fin n, (y i : K)) := by rw [hysum, map_one]
            _ ≤ ∑ i : Fin n, w (y i : K) := w.val.sum_le _ _
            _ ≤ ∑ _i : Fin n, w (y i₀ : K) := Finset.sum_le_sum fun i _ ↦ hi₀ i
            _ = (n : ℝ) * w (y i₀ : K) := by simp
        have hsup_eq : (⨆ i : Fin n, w (y i : K) ^ ((w.mult : ℝ) / finrank ℚ K)) =
            w (y i₀ : K) ^ ((w.mult : ℝ) / finrank ℚ K) :=
          le_antisymm
            (ciSup_le fun i ↦ Real.rpow_le_rpow (apply_nonneg w _) (hi₀ i) hαpos.le)
            (le_ciSup (f := fun i ↦ w (y i : K) ^ ((w.mult : ℝ) / finrank ℚ K))
              (Set.finite_range _).bddAbove i₀)
        rw [hsup_eq]
        refine max_le ?_ ?_
        · have hpow := Real.rpow_le_rpow zero_le_one hsum hαpos.le
          rw [Real.one_rpow, Real.mul_rpow (Nat.cast_nonneg n) (apply_nonneg w _)] at hpow
          exact hpow
        · exact le_mul_of_one_le_left (Real.rpow_nonneg (apply_nonneg w _) _)
            (Real.one_le_rpow (by exact_mod_cast hn) hαpos.le)
    rw [haff_prod, hproj_eq, ← hprod_fac,
      ← finprod_mul_distrib hsupp_fac (hasFiniteMulSupport_iSup_normAbs hy_ne)]
    exact finprod_le_finprod₀ hsupp_aff
      (fun _ ↦ le_trans zero_le_one (le_max_left _ _))
      (hsupp_fac.mul (hasFiniteMulSupport_iSup_normAbs hy_ne)) hloc

/-- Changing the parameter `Q` of `twistedHeight` across `[Q₁, Q₁ ^ (1 + γ)]` increases the twisted
height by at most `Q₁ ^ (γ * ∑ᶠ v, ∑ i, |c v i|)`. -/
theorem twistedHeight_le_of_rpow_le {n : ℕ} (hn : 0 < n) {L : Place K → Fin n → Fin n → K}
    (hL : ∀ v, LinearIndependent K (L v)) (hLfin : (Set.range L).Finite)
    {c : Place K → Fin n → ℝ} (hc : Function.HasFiniteSupport c)
    {Q₁ Q γ : ℝ} (hQ₁ : 1 ≤ Q₁) (hγ : 0 ≤ γ)
    (hQlo : Q₁ ≤ Q) (hQhi : Q ≤ Q₁ ^ (1 + γ)) (x : Fin n → K) :
    twistedHeight L c Q₁ x ≤
      Q₁ ^ (γ * ∑ᶠ v : Place K, ∑ i : Fin n, |c v i|) * twistedHeight L c Q x := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hQ₁pos : 0 < Q₁ := lt_of_lt_of_le zero_lt_one hQ₁
  have hQpos : 0 < Q := lt_of_lt_of_le hQ₁pos hQlo
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let Wv : Place K → ℝ := fun v ↦ ∑ i : Fin n, |c v i|
  have hsupp_W : Function.HasFiniteSupport Wv := hc.subset fun v hv hc0 ↦ hv (by simp [Wv, hc0])
  have hloc : ∀ v : Place K,
      twistedLocalHeight L c Q₁ v x ≤ Q₁ ^ (γ * Wv v) * twistedLocalHeight L c Q v x := by
    intro v
    rw [twistedLocalHeight_def, twistedLocalHeight_def,
      Real.mul_iSup_of_nonneg (Real.rpow_nonneg hQ₁pos.le _)]
    refine ciSup_le fun i ↦ ?_
    refine le_trans ?_ (le_ciSup (f := fun j ↦ Q₁ ^ (γ * Wv v) *
      (normAbs v (L v j ⬝ᵥ x) * Q ^ (-c v j))) (Set.finite_range _).bddAbove i)
    have hratio : Q₁ ^ (-c v i) ≤ Q₁ ^ (γ * Wv v) * Q ^ (-c v i) := by
      have hdiv : Q / Q₁ ≤ Q₁ ^ γ := by
        rw [div_le_iff₀ hQ₁pos]
        simpa [Real.rpow_add hQ₁pos, Real.rpow_one, mul_comm] using hQhi
      have hdiv_ge : 1 ≤ Q / Q₁ := (one_le_div hQ₁pos).mpr hQlo
      have h1 : (Q / Q₁) ^ (c v i) ≤ (Q / Q₁) ^ |c v i| :=
        Real.rpow_le_rpow_of_exponent_le hdiv_ge (le_abs_self _)
      have h2 : (Q / Q₁) ^ |c v i| ≤ (Q₁ ^ γ) ^ |c v i| :=
        Real.rpow_le_rpow (by positivity) hdiv (abs_nonneg _)
      have h3 : (Q₁ ^ γ) ^ |c v i| ≤ Q₁ ^ (γ * Wv v) := by
        rw [← Real.rpow_mul hQ₁pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hQ₁
          (mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ |c v j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
            hγ)
      have hcomb : (Q / Q₁) ^ (c v i) ≤ Q₁ ^ (γ * Wv v) := h1.trans (h2.trans h3)
      have hrew : Q₁ ^ (-c v i) = (Q / Q₁) ^ (c v i) * Q ^ (-c v i) := by
        rw [Real.div_rpow hQpos.le hQ₁pos.le, div_mul_eq_mul_div,
          ← Real.rpow_add hQpos, add_neg_cancel, Real.rpow_zero, one_div, Real.rpow_neg hQ₁pos.le]
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcomb (Real.rpow_nonneg hQpos.le _)
    calc normAbs v (L v i ⬝ᵥ x) * Q₁ ^ (-c v i)
        ≤ normAbs v (L v i ⬝ᵥ x) * (Q₁ ^ (γ * Wv v) * Q ^ (-c v i)) :=
          mul_le_mul_of_nonneg_left hratio (normAbs_nonneg _ _)
      _ = Q₁ ^ (γ * Wv v) * (normAbs v (L v i ⬝ᵥ x) * Q ^ (-c v i)) := by ring
  rw [twistedHeight_of_ne_zero hx, twistedHeight_of_ne_zero hx]
  have hsupp_fac : Function.HasFiniteMulSupport fun v : Place K ↦ Q₁ ^ (γ * Wv v) := by
    refine hsupp_W.subset fun v hv h0 ↦ hv (by simp [h0])
  have hsupp_γW : Function.HasFiniteSupport fun v : Place K ↦ γ * Wv v :=
    hsupp_W.subset fun v hv h0 ↦ hv (by simp [h0])
  have hprod_eq : Q₁ ^ (γ * ∑ᶠ v : Place K, Wv v) = ∏ᶠ v : Place K, Q₁ ^ (γ * Wv v) := by
    rw [mul_finsum, Real.rpow_finsum_of_pos hQ₁pos hsupp_γW]
  rw [hprod_eq, ← finprod_mul_distrib hsupp_fac
    (hasFiniteMulSupport_twistedLocalHeight hL hLfin hc hx)]
  exact finprod_le_finprod₀ (hasFiniteMulSupport_twistedLocalHeight hL hLfin hc hx)
    (fun v ↦ twistedLocalHeight_nonneg hQ₁pos.le v x)
    (hsupp_fac.mul (hasFiniteMulSupport_twistedLocalHeight hL hLfin hc hx)) hloc

/-- **Large-height cell reduction.** For `n ≥ 1`, any finite set `T` of solutions of `∑ yᵢ = 1` in
a rank-`r` division-group with `affLogH y > 0` can be partitioned into at most `(1 + 32 n²) ^ r`
cells, each with a rational-entry form system `L` (values in `{coordForms, essFormMatrix}`) and
weights `w` satisfying `Δ_L = 1`, `∑ w = 0`, `∑ |w| ≤ 2 n + 1`, and
`twistedHeight L w (affMulH y) y ≤ affMulH y ^ (-7 / (8 n))`. -/
theorem exists_large_height_cells {n r : ℕ} (hn : 0 < n)
    {S : Finset (Fin n → Kˣ)} (hS : S.card ≤ r)
    {T : Finset (Fin n → Kˣ)}
    (hTrank : ∀ x ∈ T, ∃ k : ℕ, 0 < k ∧ x ^ k ∈ Subgroup.closure (S : Set (Fin n → Kˣ)))
    (hTsum : ∀ x ∈ T, ∑ i : Fin n, (x i : K) = 1)
    (hTpos : ∀ x ∈ T, 0 < affLogH x) :
    ∃ (I : Finset (Fin n → Kˣ)),
      (I.card : ℝ) ≤ (1 + 32 * (n : ℝ) ^ 2) ^ r ∧
      ∃ (L : (Fin n → Kˣ) → Place K → Fin n → Fin n → K)
        (w : (Fin n → Kˣ) → Place K → Fin n → ℝ),
        (∀ c ∈ I, ∀ v, LinearIndependent K (L c v)) ∧
        (∀ c ∈ I, (Set.range (L c)).Finite) ∧
        (∀ c ∈ I, ∀ v, L c v = coordForms K n v ∨
          ∃ idx : Fin n, L c v = essFormMatrix hn idx) ∧
        (∀ c ∈ I, deltaL (fun v ↦ Matrix.of (L c v)) = 1) ∧
        (∀ c ∈ I, Function.HasFiniteSupport (w c)) ∧
        (∀ c ∈ I, ∑ᶠ v : Place K, ∑ i : Fin n, w c v i = 0) ∧
        (∀ c ∈ I, ∑ᶠ v : Place K, ∑ i : Fin n, |w c v i| ≤ 2 * (n : ℝ) + 1) ∧
        ∀ y ∈ T, ∃ c ∈ I,
          twistedHeight (L c) (w c) (affMulH y) (fun i ↦ (y i : K)) ≤
            (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ))) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let P : Finset (Place K) :=
    S.biUnion fun s ↦ Finset.univ.biUnion fun i : Fin n ↦
      (hasFiniteMulSupport_normAbs (s i).ne_zero).toFinset
  have hP : ∀ s ∈ S, ∀ i : Fin n, ∀ v : Place K, normAbs v (s i : K) ≠ 1 → v ∈ P := by
    intro s hs i v hv
    simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨s, hs, i, (Set.Finite.mem_toFinset (hasFiniteMulSupport_normAbs (s i).ne_zero)).mpr hv⟩
  have hsuppT : ∀ x ∈ T, ∀ i : Fin n, ∀ v : Place K, normAbs v (x i : K) ≠ 1 → v ∈ P := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hTrank x hx
    exact (logPlaceVec_mem_span_and_support hP hk hxk).1
  let Ggen : Finset (Fin n × P → ℝ) := S.image (logPlaceVec P)
  have hG : Ggen.card ≤ r := Finset.card_image_le.trans hS
  let uVec : (Fin n → Kˣ) → Fin n × P → ℝ := fun x ↦ (affLogH x)⁻¹ • logPlaceVec P x
  have hu_mem : ∀ x ∈ T, uVec x ∈ Submodule.span ℝ (Ggen : Set (Fin n × P → ℝ)) := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := hTrank x hx
    have h := (logPlaceVec_mem_span_and_support hP hk hxk).2
    have h' : logPlaceVec P x ∈ Submodule.span ℝ (Ggen : Set (Fin n × P → ℝ)) := by
      simpa [Ggen, Finset.coe_image] using h
    exact Submodule.smul_mem _ _ h'
  have hu_bdd : ∀ x ∈ T, ∑ p : Fin n × P, |uVec x p| ≤ 2 * (n : ℝ) := by
    intro x hx
    have hax : 0 < affLogH x := hTpos x hx
    have hsum_abs : ∑ p : Fin n × P, |logPlaceVec P x p| = 2 * symLogH x := by
      rw [Fintype.sum_prod_type, symLogH_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [two_mul_absLogH_eq_finsum_abs_log_normAbs,
        finsum_eq_sum_of_support_subset _ (s := P)]
      · simp_rw [logPlaceVec_def]
        exact Finset.sum_coe_sort P fun v ↦ |Real.log (normAbs v (x i : K))|
      · intro v hv
        simp only [Function.mem_support, ne_eq, abs_eq_zero] at hv
        exact hsuppT x hx i v fun h1 ↦ hv (by simp [h1])
    have hl1 : ∑ p : Fin n × P, |uVec x p| = (affLogH x)⁻¹ * (2 * symLogH x) := by
      simp only [uVec, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hax), ← Finset.mul_sum, hsum_abs]
    rw [hl1, inv_mul_le_iff₀ hax]
    linarith [symLogH_le_mul_affLogH x]
  obtain ⟨C, hCT, hCcard, hCcov⟩ :=
    exists_finset_l1_cover_of_span hG (by positivity : 0 ≤ 2 * (n : ℝ))
      (by positivity : 0 < (1 : ℝ) / (8 * (n : ℝ))) T uVec hu_mem hu_bdd
  have hrad : 1 + 2 * (2 * (n : ℝ)) / ((1 : ℝ) / (8 * (n : ℝ))) = 1 + 32 * (n : ℝ) ^ 2 := by
    field_simp [hnR.ne']
    ring
  rw [hrad] at hCcard
  let idx : (Fin n → Kˣ) → Place K → Fin n := fun c v ↦
    (Finite.exists_max fun i : Fin n ↦ Real.log (normAbs v (c i : K))).choose
  have hidx_max : ∀ (c : Fin n → Kˣ) (v : Place K) (i : Fin n),
      Real.log (normAbs v (c i : K)) ≤ Real.log (normAbs v (c (idx c v) : K)) := fun c v ↦
    (Finite.exists_max fun i : Fin n ↦ Real.log (normAbs v (c i : K))).choose_spec
  let Mv : (Fin n → Kˣ) → Place K → ℝ := fun c v ↦
    max 0 (Real.log (normAbs v (c (idx c v) : K)) / affLogH c)
  let L : (Fin n → Kˣ) → Place K → Fin n → Fin n → K := fun c v ↦
    if v ∈ P ∧ 0 ≤ Real.log (normAbs v (c (idx c v) : K)) then
      essFormMatrix hn (idx c v)
    else coordForms K n v
  let w0 : (Fin n → Kˣ) → Place K → Fin n → ℝ := fun c v i ↦
    if v ∈ P then
      if 0 ≤ Real.log (normAbs v (c (idx c v) : K)) then
        if i = ⟨0, hn⟩ then 0
        else Real.log (normAbs v (c (Equiv.swap ⟨0, hn⟩ (idx c v) i) : K)) / affLogH c
      else Real.log (normAbs v (c i : K)) / affLogH c
    else 0
  let w : (Fin n → Kˣ) → Place K → Fin n → ℝ := fun c v i ↦
    if v ∈ P then w0 c v i + Mv c v / (n : ℝ) else 0
  have hL_li_all : ∀ (c : Fin n → Kˣ) (v : Place K), LinearIndependent K (L c v) := fun c v ↦ by
    dsimp only [L]
    split_ifs
    · exact linearIndependent_essFormMatrix hn (idx c v)
    · have hcf : coordForms K n v = Pi.basisFun K (Fin n) := by
        ext i j
        simp [coordForms_apply, Pi.basisFun_apply]
      rw [hcf]
      exact (Pi.basisFun K (Fin n)).linearIndependent
  have hL_fin_all : ∀ (c : Fin n → Kˣ), (Set.range (L c)).Finite := fun c ↦ by
    have hsub : Set.range (L c) ⊆
        insert (coordForms K n (Sum.inr (Classical.arbitrary (InfinitePlace K))))
          (Set.range fun j : Fin n ↦ (essFormMatrix (K := K) hn j : Fin n → Fin n → K)) := by
      rintro _ ⟨v, rfl⟩
      dsimp only [L]
      split_ifs
      · exact Or.inr ⟨idx c v, rfl⟩
      · exact Or.inl (by ext i; simp [coordForms_apply])
    exact ((Set.finite_range _).insert _).subset hsub
  have hMv_sum : ∀ c ∈ C, ∑ v ∈ P, Mv c v = 1 := by
    intro c hc
    have hac : 0 < affLogH c := hTpos c (hCT hc)
    have hsup : ∀ v : Place K,
        max 0 (⨆ i : Fin n, Real.log (normAbs v (c i : K))) =
          max 0 (Real.log (normAbs v (c (idx c v) : K))) := fun v ↦ by
      congr 1
      exact le_antisymm (ciSup_le (hidx_max c v))
        (le_ciSup (f := fun i ↦ Real.log (normAbs v (c i : K)))
          (Set.finite_range _).bddAbove (idx c v))
    have haff : affLogH c = ∑ v ∈ P, max 0 (Real.log (normAbs v (c (idx c v) : K))) := by
      rw [affLogH_def, finsum_eq_sum_of_support_subset _ (s := P)]
      · exact Finset.sum_congr rfl fun v _ ↦ hsup v
      · intro v hv
        by_contra hvP
        have hall : ∀ i : Fin n, Real.log (normAbs v (c i : K)) = 0 := fun i ↦ by
          by_contra hne
          exact hvP (hsuppT c (hCT hc) i v fun h1 ↦ hne (by simp [h1]))
        exact hv (by simp [hall])
    calc ∑ v ∈ P, Mv c v
        = ∑ v ∈ P, max 0 (Real.log (normAbs v (c (idx c v) : K))) / affLogH c := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp only [Mv]
            rcases le_total 0 (Real.log (normAbs v (c (idx c v) : K))) with h | h
            · rw [max_eq_right h, max_eq_right (div_nonneg h hac.le)]
            · rw [max_eq_left h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h hac.le)]
      _ = (∑ v ∈ P, max 0 (Real.log (normAbs v (c (idx c v) : K)))) / affLogH c :=
            (Finset.sum_div _ _ _).symm
      _ = 1 := by rw [← haff, div_self hac.ne']
  have hu_sum_zero : ∀ c ∈ C,
      ∑ v ∈ P, ∑ i : Fin n, Real.log (normAbs v (c i : K)) / affLogH c = 0 := by
    intro c hc
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_div]
    have h0 : ∑ v ∈ P, Real.log (normAbs v (c i : K)) = 0 := by
      rw [← finsum_eq_sum_of_support_subset _ (s := P)]
      · exact finsum_log_normAbs (c i : K)
      · intro v hv
        exact hsuppT c (hCT hc) i v fun h1 ↦ hv (by simp [h1])
    rw [h0, zero_div]
  have hw0_row_sum : ∀ c ∈ C, ∀ v ∈ P,
      (∑ i : Fin n, w0 c v i) =
        (∑ j : Fin n, Real.log (normAbs v (c j : K)) / affLogH c) - Mv c v := by
    intro c hc v hv
    have hac : 0 < affLogH c := hTpos c (hCT hc)
    simp only [w0, hv, ↓reduceIte]
    split_ifs with hpos
    · let σ := Equiv.swap (⟨0, hn⟩ : Fin n) (idx c v)
      have hperm : (∑ j : Fin n, Real.log (normAbs v (c j : K)) / affLogH c) =
          ∑ i : Fin n, Real.log (normAbs v (c (σ i) : K)) / affLogH c :=
        (Fintype.sum_equiv σ (fun i ↦ Real.log (normAbs v (c (σ i) : K)) / affLogH c)
          (fun j ↦ Real.log (normAbs v (c j : K)) / affLogH c) fun _ ↦ rfl).symm
      rw [hperm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
      simp only [↓reduceIte, zero_add, σ, Equiv.swap_apply_left, Mv,
        max_eq_right (div_nonneg hpos hac.le)]
      have herase : (∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          if i = ⟨0, hn⟩ then (0 : ℝ)
          else Real.log (normAbs v (c (Equiv.swap ⟨0, hn⟩ (idx c v) i) : K)) / affLogH c) =
          ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            Real.log (normAbs v (c (Equiv.swap ⟨0, hn⟩ (idx c v) i) : K)) / affLogH c :=
        Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [herase]
      ring
    · have hneg : Real.log (normAbs v (c (idx c v) : K)) ≤ 0 := le_of_not_ge hpos
      have hMv0 : Mv c v = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hneg hac.le)
      rw [hMv0, sub_zero]
  refine ⟨C, hCcard, L, w, fun c _ ↦ hL_li_all c, fun c _ ↦ hL_fin_all c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c _ v
    dsimp only [L]
    split_ifs
    · exact Or.inr ⟨idx c v, rfl⟩
    · exact Or.inl rfl
  · intro c _
    rw [deltaL_def]
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    dsimp only [L]
    split_ifs
    · exact normAbs_det_essFormMatrix hn (idx c v) v
    · rw [coordForms_eq_one, Matrix.det_one, map_one]
  · intro c _
    refine P.finite_toSet.subset fun v hv ↦ ?_
    by_contra hvP
    rw [Finset.mem_coe] at hvP
    exact hv (funext fun i ↦ by simp [w, hvP])
  · intro c hc
    rw [finsum_eq_sum_of_support_subset _ (s := P)]
    · calc ∑ v ∈ P, ∑ i : Fin n, w c v i
          = ∑ v ∈ P, ((∑ i : Fin n, w0 c v i) + Mv c v) := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              simp only [w, hv, ↓reduceIte, Finset.sum_add_distrib, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              congr 1
              field_simp [hnR.ne']
        _ = ∑ v ∈ P, ∑ j : Fin n, Real.log (normAbs v (c j : K)) / affLogH c := by
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              rw [hw0_row_sum c hc v hv]
              ring
        _ = 0 := hu_sum_zero c hc
    · intro v hv
      by_contra hvP
      rw [Finset.mem_coe] at hvP
      exact hv (by simp [w, hvP])
  · intro c hc
    rw [finsum_eq_sum_of_support_subset _ (s := P)]
    · have h1 : (∑ v ∈ P, ∑ i : Fin n, |w c v i|) ≤
          (∑ v ∈ P, ∑ i : Fin n, |w0 c v i|) + ∑ v ∈ P, Mv c v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hMv_nn : 0 ≤ Mv c v := le_max_left _ _
        calc ∑ i : Fin n, |w c v i|
            ≤ ∑ i : Fin n, (|w0 c v i| + Mv c v / (n : ℝ)) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                simp only [w, hv, ↓reduceIte]
                exact (abs_add_le _ _).trans_eq
                  (by rw [abs_of_nonneg (div_nonneg hMv_nn hnR.le)])
          _ = (∑ i : Fin n, |w0 c v i|) + Mv c v := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
                congr 1
                field_simp [hnR.ne']
      have h2 : (∑ v ∈ P, ∑ i : Fin n, |w0 c v i|) ≤
          ∑ v ∈ P, ∑ j : Fin n, |Real.log (normAbs v (c j : K)) / affLogH c| := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        simp only [w0, hv, ↓reduceIte]
        split_ifs with hpos
        · let σ := Equiv.swap (⟨0, hn⟩ : Fin n) (idx c v)
          have hperm : (∑ j : Fin n, |Real.log (normAbs v (c j : K)) / affLogH c|) =
              ∑ i : Fin n, |Real.log (normAbs v (c (σ i) : K)) / affLogH c| :=
            (Fintype.sum_equiv σ
              (fun i ↦ |Real.log (normAbs v (c (σ i) : K)) / affLogH c|)
              (fun j ↦ |Real.log (normAbs v (c j : K)) / affLogH c|) fun _ ↦ rfl).symm
          rw [hperm]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · simp
          · exact le_rfl
        · exact le_rfl
      have h3 : (∑ v ∈ P, ∑ j : Fin n, |Real.log (normAbs v (c j : K)) / affLogH c|) =
          ∑ p : Fin n × P, |uVec c p| := by
        rw [Fintype.sum_prod_type,
          ← Finset.sum_coe_sort P fun v ↦ ∑ j : Fin n,
            |Real.log (normAbs v (c j : K)) / affLogH c|,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp [uVec, logPlaceVec_def, div_eq_inv_mul]
      have h4 := hu_bdd c (hCT hc)
      linarith [hMv_sum c hc]
    · intro v hv
      by_contra hvP
      rw [Finset.mem_coe] at hvP
      exact hv (by simp [w, hvP])
  · intro y hyT
    obtain ⟨c, hcC, hdist⟩ := hCcov y hyT
    refine ⟨c, hcC, ?_⟩
    have hay : 0 < affLogH y := hTpos y hyT
    have hQpos : 0 < affMulH y := affMulH_pos y
    have hy_ne : (fun i : Fin n ↦ (y i : K)) ≠ 0 := by
      intro h0
      exact (y ⟨0, hn⟩).ne_zero (congrFun h0 ⟨0, hn⟩)
    let θ : Place K → ℝ := fun v ↦ if v ∈ P then -(Mv c v / (n : ℝ)) else 0
    have hsupp_θ : Function.HasFiniteSupport θ := by
      refine P.finite_toSet.subset fun v hv ↦ ?_
      by_contra hvP
      rw [Finset.mem_coe] at hvP
      exact hv (by simp [θ, hvP])
    have hw_eq : w c = fun v i ↦ w0 c v i - θ v := by
      ext v i
      by_cases hv : v ∈ P <;> simp [w, w0, θ, hv]
    have hsupp_w0 : Function.HasFiniteSupport (w0 c) := by
      refine P.finite_toSet.subset fun v hv ↦ ?_
      by_contra hvP
      rw [Finset.mem_coe] at hvP
      exact hv (funext fun i ↦ by simp [w0, hvP])
    have hθ_sum : ∑ᶠ v : Place K, θ v = -(1 : ℝ) / (n : ℝ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := P)]
      · calc ∑ v ∈ P, θ v
            = ∑ v ∈ P, -(Mv c v / (n : ℝ)) :=
                Finset.sum_congr rfl fun v hv ↦ by simp [θ, hv]
          _ = -(∑ v ∈ P, Mv c v) / (n : ℝ) := by
                simp only [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
          _ = -(1 : ℝ) / (n : ℝ) := by rw [hMv_sum c hcC]
      · intro v hv
        by_contra hvP
        rw [Finset.mem_coe] at hvP
        exact hv (by simp [θ, hvP])
    rw [hw_eq, twistedHeight_shift hQpos (hL_li_all c) (hL_fin_all c) hsupp_w0 hsupp_θ, hθ_sum]
    have hw0_le : twistedHeight (L c) (w0 c) (affMulH y) (fun i ↦ (y i : K)) ≤
        (affMulH y) ^ ((1 : ℝ) / (8 * (n : ℝ))) := by
      rw [twistedHeight_of_ne_zero hy_ne]
      have hloc_out : ∀ v : Place K, v ∉ P →
          twistedLocalHeight (L c) (w0 c) (affMulH y) v (fun i ↦ (y i : K)) = 1 := by
        intro v hvP
        rw [twistedLocalHeight_def]
        have hLw : L c v = coordForms K n v := by simp [L, hvP]
        have hw0v : w0 c v = 0 := funext fun i ↦ by simp [w0, hvP]
        rw [hLw, hw0v]
        have h1 : ∀ i : Fin n, normAbs v (y i : K) = 1 := fun i ↦ by
          by_contra hne
          exact hvP (hsuppT y hyT i v hne)
        simp [h1]
      rw [finprod_eq_prod_of_mulSupport_subset _ (s := P) (fun v hv ↦ by
        by_contra hvP
        exact hv (hloc_out v hvP))]
      have hloc_coord : ∀ (v : Place K) (j : Fin n),
          normAbs v (y j : K) *
              (affMulH y) ^ (-(Real.log (normAbs v (c j : K)) / affLogH c)) ≤
            (affMulH y) ^ (∑ l : Fin n,
              |Real.log (normAbs v (y l : K)) / affLogH y -
                Real.log (normAbs v (c l : K)) / affLogH c|) := by
        intro v j
        have hval : normAbs v (y j : K) *
            (affMulH y) ^ (-(Real.log (normAbs v (c j : K)) / affLogH c)) =
            Real.exp (affLogH y *
              (Real.log (normAbs v (y j : K)) / affLogH y -
                Real.log (normAbs v (c j : K)) / affLogH c)) := by
          conv_lhs => rw [← Real.exp_log (normAbs_pos v (y j).ne_zero)]
          rw [affMulH_def, ← Real.exp_mul, ← Real.exp_add]
          congr 1
          field_simp [hay.ne']
          ring
        rw [hval, affMulH_def, ← Real.exp_mul]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hay.le)
        exact (le_abs_self _).trans
          (Finset.single_le_sum (f := fun l : Fin n ↦
              |Real.log (normAbs v (y l : K)) / affLogH y -
                Real.log (normAbs v (c l : K)) / affLogH c|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      have hloc_in : ∀ v ∈ P,
          twistedLocalHeight (L c) (w0 c) (affMulH y) v (fun i ↦ (y i : K)) ≤
            (affMulH y) ^ (∑ j : Fin n,
              |Real.log (normAbs v (y j : K)) / affLogH y -
                Real.log (normAbs v (c j : K)) / affLogH c|) := by
        intro v hvP
        rw [twistedLocalHeight_def]
        refine ciSup_le fun i ↦ ?_
        have hsum_nn : 0 ≤ ∑ j : Fin n,
            |Real.log (normAbs v (y j : K)) / affLogH y -
              Real.log (normAbs v (c j : K)) / affLogH c| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        dsimp only [L, w0]
        simp only [hvP, true_and, ↓reduceIte]
        by_cases hpos : 0 ≤ Real.log (normAbs v (c (idx c v) : K))
        · simp only [hpos, ↓reduceIte]
          by_cases hi0 : i = ⟨0, hn⟩
          · subst hi0
            simp only [↓reduceIte, essFormMatrix_dotProduct_zero, hTsum y hyT, map_one, neg_zero,
              Real.rpow_zero, mul_one]
            exact Real.one_le_rpow (one_le_affMulH y) hsum_nn
          · simp only [hi0, ↓reduceIte, essFormMatrix_dotProduct_of_ne_zero hn (idx c v) hi0]
            exact hloc_coord v (Equiv.swap ⟨0, hn⟩ (idx c v) i)
        · simp only [hpos, ↓reduceIte, coordForms_dotProduct]
          exact hloc_coord v i
      have hsum_dist : (∑ v ∈ P, ∑ j : Fin n,
          |Real.log (normAbs v (y j : K)) / affLogH y -
            Real.log (normAbs v (c j : K)) / affLogH c|) =
          ∑ p : Fin n × P, |uVec y p - uVec c p| := by
        rw [Fintype.sum_prod_type,
          ← Finset.sum_coe_sort P fun v ↦ ∑ j : Fin n,
            |Real.log (normAbs v (y j : K)) / affLogH y -
              Real.log (normAbs v (c j : K)) / affLogH c|,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        simp [uVec, logPlaceVec_def, div_eq_inv_mul]
      calc ∏ v ∈ P, twistedLocalHeight (L c) (w0 c) (affMulH y) v (fun i ↦ (y i : K))
          ≤ ∏ v ∈ P, (affMulH y) ^ (∑ j : Fin n,
              |Real.log (normAbs v (y j : K)) / affLogH y -
                Real.log (normAbs v (c j : K)) / affLogH c|) :=
            Finset.prod_le_prod_of_nonneg_of_le (fun v _ ↦ twistedLocalHeight_nonneg hQpos.le v _)
              hloc_in
        _ = (affMulH y) ^ (∑ v ∈ P, ∑ j : Fin n,
              |Real.log (normAbs v (y j : K)) / affLogH y -
                Real.log (normAbs v (c j : K)) / affLogH c|) :=
            (Real.rpow_sum_of_pos hQpos _ _).symm
        _ = (affMulH y) ^ (∑ p : Fin n × P, |uVec y p - uVec c p|) := by rw [hsum_dist]
        _ ≤ (affMulH y) ^ ((1 : ℝ) / (8 * (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_affMulH y) hdist
    calc (affMulH y) ^ (-(1 : ℝ) / (n : ℝ)) *
          twistedHeight (L c) (w0 c) (affMulH y) (fun i ↦ (y i : K))
        ≤ (affMulH y) ^ (-(1 : ℝ) / (n : ℝ)) * (affMulH y) ^ ((1 : ℝ) / (8 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hw0_le (Real.rpow_nonneg hQpos.le _)
      _ = (affMulH y) ^ (-(1 : ℝ) / (n : ℝ) + (1 : ℝ) / (8 * (n : ℝ))) :=
          (Real.rpow_add hQpos _ _).symm
      _ = (affMulH y) ^ (-(7 : ℝ) / (8 * (n : ℝ))) := by
          congr 1
          field_simp [hnR.ne']
          ring

end LargeHeightCells

end TauCeti

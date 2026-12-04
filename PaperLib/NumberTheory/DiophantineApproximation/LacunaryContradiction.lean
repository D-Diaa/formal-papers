/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.AuxiliaryPoly

import TauCeti.RingTheory.MvPolynomial.HasseDeriv.BlockSubst
import TauCeti.RingTheory.MvPolynomial.HasseDeriv.Subspace

/-!
# Lacunary Hyperplane Contradiction via Auxiliary Polynomials

Combines `NumberField.exists_aux_poly`, `NumberField.exists_hasseDeriv_blockLinearForm_ne_zero`,
`MvPolynomial.IsMultiHomogeneous.exists_int_eval_hasseDeriv_ne_zero_of_codim_one`, radical scaling,
and the product formula to prove `NumberField.not_exists_lacunary_hyperplanes_small_twistedHeight`.
-/

public noncomputable section

open Finset Function Matrix Module MvPolynomial Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators NumberField

namespace NumberField

private theorem not_exists_lacunary_hyperplanes_radical_pf
    {E : Type*} [Field E] [NumberField E]
    {n s s' m : ℕ} (hn : 2 ≤ n) (hs' : s' ≤ s) (hm : 1 ≤ m)
    {C_c δ₀ δ_s ε_g η_D D : ℝ} (hCc : 1 ≤ C_c) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδs : 0 < δ_s) (hεg : 0 < ε_g) (hεg_le : ε_g ≤ 1 / 8)
    (hβ_small : (n : ℝ) * (δ_s + 2 * ε_g) * C_c ≤ δ₀ / 8)
    (hηD_pos : 0 < η_D) (hηD_Cc : η_D * C_c ≤ δ₀ / 16) (hD_pos : 0 < D)
    (hD_ge3 : 16 * Real.log (siegelConst E) / ((m : ℝ) * δ₀) + 1 ≤ D)
    (S : Finset (Place E)) (A : Fin s' → Fin n → Fin n → E)
    (L : Place E → Fin n → Fin n → E) (c : Place E → Fin n → ℝ)
    (M : ℝ) (hM : 1 ≤ M)
    (hA_li : ∀ u, LinearIndependent E (A u)) (hA_one : ∀ u i, ∃ j, A u i j = 1)
    (hA_ht : ∀ u i, Height.mulHeight (A u i) ^ ((1 : ℝ) / Module.finrank ℚ E) ≤ M)
    (hL_in : ∀ w ∈ S, ∃ u : Fin s', L w = A u)
    (hL_out : ∀ w ∉ S, L w = coordForms E n w) (hc_out : ∀ w ∉ S, c w = 0)
    (hc_sum : ∑ w ∈ S, ∑ i : Fin n, c w i = 0)
    (hc_abs : ∑ w ∈ S, ∑ i : Fin n, |c w i| ≤ C_c)
    (Q : Fin m → ℝ) (hQ_pos : ∀ h, 0 < Q h) (hQ_log_pos : ∀ h, 0 < Real.log (Q h))
    (hQ0_pf :
      (16 / δ₀) *
        (((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
          ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s + 1 : ℕ) : ℝ) * n * Real.log M) ≤ Real.log (Q ⟨0, hm⟩))
    (d : Fin m → ℕ) (hd_pos : ∀ h, 0 < d h)
    (hd_log_upper : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D)
    (hd_log_lower : ∀ h, (1 - η_D) * D ≤ (d h : ℝ) * Real.log (Q h))
    (hSd_le : ((∑ h : Fin m, d h : ℕ) : ℝ) ≤ (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)))
    (P : MvPolynomial (Fin m × Fin n) E) (hP_ne : P ≠ 0) (hP_hom : P.IsMultiHomogeneous d)
    (hP_van : ∀ (i : Fin n) (N : Fin m × Fin n →₀ ℕ),
      (∑ h : Fin m, (N (h, i) : ℝ) / d h) < (m : ℝ) * (1 / (n : ℝ) - δ_s) →
      P.coeff N = 0 ∧ ∀ u : Fin s', (blockSubst (Matrix.of (A u))⁻¹ P).coeff N = 0)
    (hP_ht : P.logHeight / Module.finrank ℚ E ≤
      Real.log (siegelConst E) +
        (∑ h : Fin m, (d h : ℝ)) *
          ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
            (n : ℝ) * Real.log M))
    (b : Fin m → Fin (n - 1) → Fin n → E)
    (ε : Place E → ℝ) (hε_fin : HasFiniteMulSupport ε)
    (hε_one : ∀ w, 1 ≤ ε w) (hε_prod : ∏ᶠ w : Place E, ε w ≤ 2)
    (hb_loc : ∀ h a w,
      twistedLocalHeight L c (Q h) w (b h a) ≤ ε w * placeArchFactor ((Q h) ^ (-δ₀)) w)
    (z : Fin m → Fin (n - 1) → ℤ) (J : Fin m × Fin n →₀ ℕ)
    (hz_le : ∀ h a, ((z h a).natAbs : ℝ) ≤ (Fintype.card (Fin n) : ℝ) / ε_g)
    (hJ_ord : ∑ h : Fin m, (∑ l : Fin n, (J (h, l) : ℝ)) / d h <
      (2 - 1 / (Fintype.card (Fin n) : ℝ)) * (Fintype.card (Fin m) : ℝ) * ε_g)
    (hγ_ne : eval (fun p : Fin m × Fin n ↦
      ∑ a : Fin (n - 1), (z p.1 a : E) * b p.1 a p.2) (hasseDeriv J P) ≠ 0) : False := by
  classical
  set S_d : ℕ := ∑ h : Fin m, d h
  have hSd_cast : (S_d : ℝ) = ∑ h : Fin m, (d h : ℝ) := by simp [S_d]
  let x : Fin m → Fin n → E := fun h l ↦ ∑ a : Fin (n - 1), (z h a : E) * b h a l
  let R : MvPolynomial (Fin m × Fin n) E := hasseDeriv J P
  let γ : E := eval (fun p : Fin m × Fin n ↦ x p.1 p.2) R
  have hγ0 : γ ≠ 0 := hγ_ne
  have hR_ne : R ≠ 0 := fun h0 ↦ hγ0 (by simp [γ, h0])
  let d' : Fin m → ℕ := fun h ↦ d h - ∑ l : Fin n, J (h, l)
  have hR_hom : R.IsMultiHomogeneous d' := hP_hom.hasseDeriv J
  have hJ_le_d (h : Fin m) : ∑ l : Fin n, J (h, l) ≤ d h :=
    hP_hom.sum_le_of_hasseDeriv_ne_zero hR_ne h
  set S_d' : ℕ := ∑ h : Fin m, d' h
  have hSd'_le : S_d' ≤ S_d := Finset.sum_le_sum fun h _ ↦ Nat.sub_le _ _
  have hJ_ord_2 : ∑ h : Fin m, ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h < 2 * (m : ℝ) * ε_g := by
    have h1 : ∑ h : Fin m, (∑ l : Fin n, (J (h, l) : ℝ)) / d h <
        (2 - 1 / (n : ℝ)) * (m : ℝ) * ε_g := by
      simpa [Fintype.card_fin] using hJ_ord
    have h2 : (2 - 1 / (n : ℝ)) * (m : ℝ) * ε_g < 2 * (m : ℝ) * ε_g := by
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hlt : 2 - 1 / (n : ℝ) < 2 := by linarith [div_pos zero_lt_one hn_pos]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hm_pos) hεg
    simpa only [Nat.cast_sum] using h1.trans h2
  -- Local bound on `normAbs w (L w i ⬝ᵥ x h)`.
  have hLx_bound (w : Place E) (h : Fin m) (i : Fin n) :
      normAbs w (L w i ⬝ᵥ x h) ≤
        placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q h) ^ (-δ₀)) w * ε w * (Q h) ^ (c w i) := by
    have hdot : L w i ⬝ᵥ x h = ∑ a : Fin (n - 1), (z h a : E) * (L w i ⬝ᵥ b h a) := by
      simp only [x, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdot]
    have hB_nn : 0 ≤ placeArchFactor ((n : ℝ) / ε_g) w *
        (ε w * placeArchFactor ((Q h) ^ (-δ₀)) w * (Q h) ^ (c w i)) :=
      mul_nonneg (placeArchFactor_nonneg (by positivity) w)
        (mul_nonneg (mul_nonneg (zero_le_one.trans (hε_one w))
          (placeArchFactor_nonneg (Real.rpow_nonneg (hQ_pos h).le _) w))
          (Real.rpow_nonneg (hQ_pos h).le _))
    have hsum := normAbs_sum_le_of_le w (Finset.univ : Finset (Fin (n - 1))) _ hB_nn fun a _ ↦ by
      rw [map_mul]
      have hz_norm : normAbs w (z h a : E) ≤ placeArchFactor ((n : ℝ) / ε_g) w := by
        refine (normAbs_intCast_le w (z h a)).trans (placeArchFactor_mono (by positivity) ?_ w)
        have h1 : (1 : ℝ) ≤ (n : ℝ) / ε_g := (one_le_div hεg).mpr (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith [hεg_le])
        have h2 : ((z h a).natAbs : ℝ) ≤ (n : ℝ) / ε_g := by
          simpa [Fintype.card_fin] using hz_le h a
        exact max_le h1 h2
      have hb_norm : normAbs w (L w i ⬝ᵥ b h a) ≤
          ε w * placeArchFactor ((Q h) ^ (-δ₀)) w * (Q h) ^ (c w i) := by
        have hloc := hb_loc h a w
        have hle_sup : normAbs w (L w i ⬝ᵥ b h a) * (Q h) ^ (-c w i) ≤
            twistedLocalHeight L c (Q h) w (b h a) := by
          rw [twistedLocalHeight_def]
          exact le_ciSup (f := fun j ↦ normAbs w (L w j ⬝ᵥ b h a) * (Q h) ^ (-c w j))
            (Set.finite_range _).bddAbove i
        have h1 := hle_sup.trans hloc
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (hQ_pos h).le (c w i))
        rw [mul_assoc, ← Real.rpow_add (hQ_pos h), neg_add_cancel, Real.rpow_zero, mul_one] at hmul
        exact hmul
      exact mul_le_mul hz_norm hb_norm (normAbs_nonneg _ _)
        (placeArchFactor_nonneg (by positivity) w)
    have hcard_le : placeArchFactor (max 1 ((Finset.univ : Finset (Fin (n - 1))).card : ℝ)) w ≤
        placeArchFactor (n : ℝ) w := by
      refine placeArchFactor_mono (by positivity) ?_ w
      rw [Finset.card_univ, Fintype.card_fin]
      exact max_le (by exact_mod_cast (by omega : 1 ≤ n)) (by exact_mod_cast Nat.sub_le n 1)
    calc normAbs w (∑ a : Fin (n - 1), (z h a : E) * (L w i ⬝ᵥ b h a))
        ≤ placeArchFactor (max 1 ((Finset.univ : Finset (Fin (n - 1))).card : ℝ)) w *
            (placeArchFactor ((n : ℝ) / ε_g) w *
              (ε w * placeArchFactor ((Q h) ^ (-δ₀)) w * (Q h) ^ (c w i))) := hsum
      _ ≤ placeArchFactor (n : ℝ) w *
            (placeArchFactor ((n : ℝ) / ε_g) w *
              (ε w * placeArchFactor ((Q h) ^ (-δ₀)) w * (Q h) ^ (c w i))) :=
          mul_le_mul_of_nonneg_right hcard_le hB_nn
      _ = (placeArchFactor (n : ℝ) w * placeArchFactor ((n : ℝ) / ε_g) w *
            placeArchFactor ((Q h) ^ (-δ₀)) w) * ε w * (Q h) ^ (c w i) := by ring
      _ = placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q h) ^ (-δ₀)) w * ε w * (Q h) ^ (c w i) := by
          rw [← placeArchFactor_mul (by positivity) (by positivity),
            ← placeArchFactor_mul (by positivity) (Real.rpow_nonneg (hQ_pos h).le _)]
          have heq : (n : ℝ) * ((n : ℝ) / ε_g) * (Q h) ^ (-δ₀) =
              ((n : ℝ) ^ 2 / ε_g) * (Q h) ^ (-δ₀) := by ring
          rw [heq]
  -- Local bound on `normAbs w γ` at every `w : Place E`.
  let β : ℝ := δ_s + 2 * ε_g
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hL_li (w : Place E) : LinearIndependent E (L w) := by
    by_cases hw : w ∈ S
    · obtain ⟨u, hu⟩ := hL_in w hw
      rw [hu]; exact hA_li u
    · rw [hL_out w hw]
      have h1 : coordForms E n w = ⇑(Pi.basisFun E (Fin n)) := by
        ext i j; simp [coordForms_apply]
      rw [h1]; exact (Pi.basisFun E (Fin n)).linearIndependent
  have hγ_loc (w : Place E) :
      normAbs w γ ≤
        placeArchFactor
          (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
            ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w *
          (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
          (ε w) ^ S_d *
          (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d' *
          Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
            ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
    let Bw : Matrix (Fin n) (Fin n) E := Matrix.of (L w)
    have hBw_unit : IsUnit Bw.det :=
      isUnit_iff_ne_zero.mpr (det_ne_zero_of_linearIndependent_rows (hL_li w))
    let Qw : MvPolynomial (Fin m × Fin n) E := blockSubst Bw⁻¹ R
    have hQw_hom : Qw.IsMultiHomogeneous d' := hR_hom.blockSubst Bw⁻¹
    have hQw_supp : Qw.support ⊆ multiMons (Fin n) d' :=
      isMultiHomogeneous_iff_support_subset.mp hQw_hom
    have hγ_eq : γ = ∑ N ∈ Qw.support,
        Qw.coeff N * ∏ p : Fin m × Fin n, (L w p.2 ⬝ᵥ x p.1) ^ N p := by
      have h1 : R = blockSubst Bw Qw := (blockSubst_blockSubst_inv hBw_unit R).symm
      change eval (fun p : Fin m × Fin n ↦ x p.1 p.2) R = _
      rw [h1, eval_blockSubst]
      have heval_eq : (fun p : Fin m × Fin n ↦ ∑ j : Fin n, Bw p.2 j * x p.1 j) =
          (fun p : Fin m × Fin n ↦ L w p.2 ⬝ᵥ x p.1) := by
        ext ⟨h, i⟩; rfl
      rw [heval_eq, eval_eq']
    -- Vanishing threshold on every `N ∈ Qw.support`.
    have hN_ge (N : Fin m × Fin n →₀ ℕ) (hN : N ∈ Qw.support) (i : Fin n) :
        (m : ℝ) * (1 / (n : ℝ) - β) ≤ ∑ h : Fin m, (N (h, i) : ℝ) / d h := by
      by_contra hlt
      push Not at hlt
      have hvan_P : ∀ M : Fin m × Fin n →₀ ℕ,
          ∑ h : Fin m, (M (h, i) : ℝ) / d h < (m : ℝ) * (1 / (n : ℝ) - δ_s) →
            (blockSubst Bw⁻¹ P).coeff M = 0 := by
        intro M hM_lt
        by_cases hw : w ∈ S
        · obtain ⟨u, hu⟩ := hL_in w hw
          have hBw_eq : Bw = Matrix.of (A u) := by simp [Bw, hu]
          rw [hBw_eq]
          exact (hP_van i M hM_lt).2 u
        · have hBw_eq : Bw = 1 := by
            ext i j; simp [Bw, hL_out w hw, Matrix.one_apply]
          have hinv1 : (1 : Matrix (Fin n) (Fin n) E)⁻¹ = 1 :=
            Matrix.inv_eq_right_inv (one_mul 1)
          rw [hBw_eq, hinv1, blockSubst_one, AlgHom.id_apply]
          exact (hP_van i M hM_lt).1
      have hlt' : ∑ h : Fin m, (N (h, i) : ℝ) / d h <
          (m : ℝ) * (1 / (n : ℝ) - δ_s) -
            ∑ h : Fin m, ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h := by
        dsimp [β] at hlt; linarith [hJ_ord_2]
      have hzero : Qw.coeff N = 0 :=
        coeff_blockSubst_hasseDeriv_eq_zero hBw_unit hvan_P hlt'
      exact (mem_support_iff.mp hN) hzero
    -- Exponent bound for `∏ (Q h) ^ (N (h, i) * c w i)` for every `N ∈ Qw.support`.
    have hexp_bound (N : Fin m × Fin n →₀ ℕ) (hN : N ∈ Qw.support) :
        ∏ p : Fin m × Fin n, ((Q p.1) ^ (c w p.2)) ^ N p ≤
          Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
            ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
      have hN_mem : N ∈ multiMons (Fin n) d' := hQw_supp hN
      have hprod_eq : ∏ p : Fin m × Fin n, ((Q p.1) ^ (c w p.2)) ^ N p =
          Real.exp (∑ i : Fin n, c w i * ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)) := by
        rw [Fintype.prod_prod_type, Finset.prod_comm, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun h _ ↦ ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le, Real.rpow_def_of_pos (hQ_pos h)]
        congr 1; ring
      rw [hprod_eq]
      refine Real.exp_le_exp.mpr ?_
      -- For each `i`, `|∑ h, N (h, i) * log (Q h) - (m * D / n)| ≤ (n * m * β + m * η_D) * D`.
      have hdev (i : Fin n) :
          |∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n| ≤
            ((n : ℝ) * m * β + m * η_D) * D := by
        have hsum_all : ∑ j : Fin n, ∑ h : Fin m, (N (h, j) : ℝ) / d h ≤ m := by
          rw [Finset.sum_comm]
          calc ∑ h : Fin m, ∑ j : Fin n, (N (h, j) : ℝ) / d h
              = ∑ h : Fin m, (d' h : ℝ) / d h := by
                  refine Finset.sum_congr rfl fun h _ ↦ ?_
                  rw [← Finset.sum_div]
                  congr 1
                  exact_mod_cast (mem_multiMons.mp hN_mem) h
            _ ≤ ∑ _h : Fin m, (1 : ℝ) := by
                  refine Finset.sum_le_sum fun h _ ↦
                    (div_le_one (by exact_mod_cast hd_pos h)).mpr ?_
                  exact_mod_cast Nat.sub_le (d h) _
            _ = m := by simp
        have hupper_i : ∑ h : Fin m, (N (h, i) : ℝ) / d h ≤ (m : ℝ) / n + (n : ℝ) * m * β := by
          have hother : ∑ j ∈ Finset.univ.erase i, ∑ h : Fin m, (N (h, j) : ℝ) / d h ≥
              ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * (1 / (n : ℝ) - β)) := by
            calc ((n - 1 : ℕ) : ℝ) * ((m : ℝ) * (1 / (n : ℝ) - β))
                = ∑ _j ∈ Finset.univ.erase i, (m : ℝ) * (1 / (n : ℝ) - β) := by
                    simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
              _ ≤ ∑ j ∈ Finset.univ.erase i, ∑ h : Fin m, (N (h, j) : ℝ) / d h :=
                    Finset.sum_le_sum fun j _ ↦ hN_ge N hN j
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j : Fin n ↦ ∑ h : Fin m, (N (h, j) : ℝ) / d h) (Finset.mem_univ i)
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hcalc : ((n : ℝ) - 1) * ((m : ℝ) * (1 / (n : ℝ) - β)) =
              (m : ℝ) - (m : ℝ) / n - ((n : ℝ) - 1) * (m : ℝ) * β := by field_simp
          rw [hn1, hcalc] at hother
          have hmβ_nn : 0 ≤ (m : ℝ) * β := mul_nonneg (Nat.cast_nonneg m) hβ_pos.le
          have hβ_le : ((n : ℝ) - 1) * (m : ℝ) * β ≤ (n : ℝ) * m * β := by
            simpa [mul_assoc] using
              mul_le_mul_of_nonneg_right (sub_le_self (n : ℝ) zero_le_one) hmβ_nn
          linarith
        have hlower_i : (m : ℝ) / n - (n : ℝ) * m * β ≤ ∑ h : Fin m, (N (h, i) : ℝ) / d h := by
          have h1 := hN_ge N hN i
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
          have hmul : (m : ℝ) * (1 / (n : ℝ) - β) = (m : ℝ) / n - (m : ℝ) * β := by ring
          have hβ_le : (m : ℝ) * β ≤ (n : ℝ) * m * β := by
            simpa [one_mul, mul_assoc] using
              mul_le_mul_of_nonneg_right hn1 (mul_nonneg (Nat.cast_nonneg m) hβ_pos.le)
          linarith
        -- Compare `N (h, i) * log (Q h)` with `(N (h, i) / d h) * D`.
        have hdiff_h (h : Fin m) :
            |(N (h, i) : ℝ) * Real.log (Q h) - ((N (h, i) : ℝ) / d h) * D| ≤ η_D * D := by
          have hNle : (N (h, i) : ℝ) ≤ d h := by
            have h1 : N (h, i) ≤ d' h := by
              rw [← (mem_multiMons.mp hN_mem) h]
              exact Finset.single_le_sum (f := fun j : Fin n ↦ N (h, j))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            exact_mod_cast h1.trans (Nat.sub_le _ _)
          have hdh_pos : (0 : ℝ) < d h := by exact_mod_cast hd_pos h
          have hfac_le : (N (h, i) : ℝ) / d h ≤ 1 := (div_le_one hdh_pos).mpr hNle
          have hfac_nn : 0 ≤ (N (h, i) : ℝ) / d h := div_nonneg (Nat.cast_nonneg _) hdh_pos.le
          have heq : (N (h, i) : ℝ) * Real.log (Q h) - ((N (h, i) : ℝ) / d h) * D =
              ((N (h, i) : ℝ) / d h) * ((d h : ℝ) * Real.log (Q h) - D) := by
            field_simp [hdh_pos.ne']
          rw [heq, abs_mul, abs_of_nonneg hfac_nn]
          have habs_D : |(d h : ℝ) * Real.log (Q h) - D| ≤ η_D * D := by
            have hηD_D : 0 ≤ η_D * D := mul_nonneg hηD_pos.le hD_pos.le
            exact abs_le.mpr ⟨by linarith [hd_log_lower h], by linarith [hd_log_upper h]⟩
          calc ((N (h, i) : ℝ) / d h) * |(d h : ℝ) * Real.log (Q h) - D|
              ≤ 1 * (η_D * D) := mul_le_mul hfac_le habs_D (abs_nonneg _) zero_le_one
            _ = η_D * D := one_mul _
        have hdiff_sum :
            |∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) -
              (∑ h : Fin m, (N (h, i) : ℝ) / d h) * D| ≤ (m : ℝ) * η_D * D := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          calc |∑ h : Fin m, ((N (h, i) : ℝ) * Real.log (Q h) - ((N (h, i) : ℝ) / d h) * D)|
              ≤ ∑ h : Fin m, |(N (h, i) : ℝ) * Real.log (Q h) - ((N (h, i) : ℝ) / d h) * D| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _h : Fin m, η_D * D := Finset.sum_le_sum fun h _ ↦ hdiff_h h
            _ = (m : ℝ) * η_D * D := by simp [mul_assoc]
        have htri :
            |∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n| ≤
              |∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) -
                (∑ h : Fin m, (N (h, i) : ℝ) / d h) * D| +
              |(∑ h : Fin m, (N (h, i) : ℝ) / d h) * D - (m : ℝ) * D / n| :=
          abs_sub_le _ _ _
        have hmain : |(∑ h : Fin m, (N (h, i) : ℝ) / d h) * D - (m : ℝ) * D / n| ≤
            (n : ℝ) * m * β * D := by
          have heq : (∑ h : Fin m, (N (h, i) : ℝ) / d h) * D - (m : ℝ) * D / n =
              (∑ h : Fin m, (N (h, i) : ℝ) / d h - (m : ℝ) / n) * D := by ring
          rw [heq, abs_mul, abs_of_pos hD_pos]
          refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hD_pos.le
        linarith
      calc ∑ i : Fin n, c w i * ∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h)
          = ∑ i : Fin n, (c w i * ((m : ℝ) * D / n) +
              c w i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n)) := by
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (m : ℝ) * D / n * (∑ i : Fin n, c w i) +
              ∑ i : Fin n, c w i *
                (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm _ ((m : ℝ) * D / n)]
        _ ≤ (m : ℝ) * D / n * (∑ i : Fin n, c w i) +
              ∑ i : Fin n, |c w i| * (((n : ℝ) * m * β + m * η_D) * D) := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
              calc c w i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n)
                  ≤ |c w i * (∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n)| :=
                      le_abs_self _
                _ = |c w i| * |∑ h : Fin m, (N (h, i) : ℝ) * Real.log (Q h) - (m : ℝ) * D / n| :=
                      abs_mul _ _
                _ ≤ |c w i| * (((n : ℝ) * m * β + m * η_D) * D) :=
                      mul_le_mul_of_nonneg_left (hdev i) (abs_nonneg _)
        _ = (m : ℝ) * D / n * (∑ i : Fin n, c w i) +
              ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|) := by
              rw [← Finset.sum_mul, mul_comm _ (((n : ℝ) * m * β + m * η_D) * D)]
    -- Local bound on `normAbs w (Qw.coeff N)`.
    have hQw_coeff (N : Fin m × Fin n →₀ ℕ) :
        normAbs w (Qw.coeff N) ≤
          placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d) w *
            (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
            (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' := by
      have hR_sum : R = ∑ μ ∈ multiMons (Fin n) d', monomial μ (R.coeff μ) := by
        rw [← Finset.sum_subset (isMultiHomogeneous_iff_support_subset.mp hR_hom) (fun μ _ hμ ↦ by
          simp [notMem_support_iff.mp hμ])]
        exact R.as_sum
      have hQw_eq : Qw.coeff N = ∑ μ ∈ multiMons (Fin n) d',
          R.coeff μ * (blockSubst Bw⁻¹ (monomial μ (1 : E))).coeff N := by
        dsimp [Qw]
        conv_lhs => rw [hR_sum]
        rw [map_sum, coeff_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [show monomial μ (R.coeff μ) = R.coeff μ • monomial μ (1 : E) by
            rw [smul_monomial, smul_eq_mul, mul_one],
          map_smul, coeff_smul, smul_eq_mul]
      rw [hQw_eq]
      have hB0 : 0 ≤ placeArchFactor ((2 : ℝ) ^ S_d) w *
          (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
          (placeArchFactor ((n : ℝ) ^ S_d) w *
            (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d') :=
        mul_nonneg (mul_nonneg (placeArchFactor_nonneg (by positivity) w)
          (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
          (mul_nonneg (placeArchFactor_nonneg (by positivity) w)
            (pow_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) _))
      have hsum := normAbs_sum_le_of_le w (multiMons (Fin n) d') _ hB0 fun μ hμ ↦ by
        rw [map_mul]
        have hdeg_μ : μ.degree = S_d' := by
          rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp hμ) h
        have h1 := normAbs_coeff_hasseDeriv_le hP_hom J μ w
        have h2 := normAbs_coeff_blockSubst_monomial_le (by omega : 1 ≤ n) w Bw⁻¹ μ N
        rw [hdeg_μ] at h2
        have h2' : placeArchFactor ((n : ℝ) ^ S_d') w ≤ placeArchFactor ((n : ℝ) ^ S_d) w :=
          placeArchFactor_mono (by positivity)
            (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hSd'_le) w
        have h2'' : normAbs w ((blockSubst Bw⁻¹ (monomial μ (1 : E))).coeff N) ≤
            placeArchFactor ((n : ℝ) ^ S_d) w *
              (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' :=
          h2.trans (mul_le_mul_of_nonneg_right h2'
            (pow_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) _))
        exact mul_le_mul h1 h2'' (normAbs_nonneg _ _)
          (mul_nonneg (placeArchFactor_nonneg (by positivity) w)
            (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
      have hcard_le : placeArchFactor (max 1 (#(multiMons (Fin n) d') : ℝ)) w ≤
          placeArchFactor ((2 : ℝ) ^ (n * S_d)) w := by
        refine placeArchFactor_mono (by positivity) ?_ w
        have hle1 : (#(multiMons (Fin n) d') : ℝ) ≤ (2 : ℝ) ^ (n * S_d) :=
          (card_multiMons_le_two_pow (by omega) d').trans
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n hSd'_le))
        exact max_le (one_le_pow₀ (by norm_num)) hle1
      calc normAbs w (∑ μ ∈ multiMons (Fin n) d',
              R.coeff μ * (blockSubst Bw⁻¹ (monomial μ (1 : E))).coeff N)
          ≤ placeArchFactor (max 1 (#(multiMons (Fin n) d') : ℝ)) w *
              (placeArchFactor ((2 : ℝ) ^ S_d) w *
                (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
                (placeArchFactor ((n : ℝ) ^ S_d) w *
                  (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d')) := hsum
        _ ≤ placeArchFactor ((2 : ℝ) ^ (n * S_d)) w *
              (placeArchFactor ((2 : ℝ) ^ S_d) w *
                (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
                (placeArchFactor ((n : ℝ) ^ S_d) w *
                  (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d')) :=
            mul_le_mul_of_nonneg_right hcard_le hB0
        _ = (placeArchFactor ((2 : ℝ) ^ (n * S_d)) w * placeArchFactor ((2 : ℝ) ^ S_d) w *
              placeArchFactor ((n : ℝ) ^ S_d) w) *
              (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
              (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' := by ring
        _ = placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d) w *
              (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
              (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' := by
            rw [← placeArchFactor_mul (by positivity) (by positivity),
              ← placeArchFactor_mul (by positivity) (by positivity)]
    -- Combine `hQw_coeff`, `hLx_bound`, and `hexp_bound` over `N ∈ Qw.support`.
    rw [hγ_eq]
    set Bterm : ℝ :=
      placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d *
        ((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w *
        (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
        (ε w) ^ S_d *
        (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' *
        Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
          ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|))
    have hBterm0 : 0 ≤ Bterm := by
      have h1 : 0 ≤ ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h) :=
        Finset.prod_nonneg fun h _ ↦ Real.rpow_nonneg (hQ_pos h).le _
      have h2 : 0 ≤ placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d *
          ((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w :=
        placeArchFactor_nonneg (by positivity) w
      have h3 : 0 ≤ ⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1) :=
        Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _
      have h4 : 0 ≤ (ε w) ^ S_d := pow_nonneg (zero_le_one.trans (hε_one w)) _
      have h5 : 0 ≤ (⨆ p : Fin n × Fin n, normAbs w (Bw⁻¹ p.1 p.2)) ^ S_d' :=
        pow_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) _
      dsimp [Bterm]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h4) h5) (Real.exp_pos _).le
    have hsum_N := normAbs_sum_le_of_le w Qw.support
      (fun N ↦ Qw.coeff N * ∏ p : Fin m × Fin n, (L w p.2 ⬝ᵥ x p.1) ^ N p) hBterm0 fun N hN ↦ by
      have hN_mem : N ∈ multiMons (Fin n) d' := hQw_supp hN
      rw [map_mul, map_prod]
      have hprod_Lx :
          ∏ p : Fin m × Fin n, normAbs w ((L w p.2 ⬝ᵥ x p.1) ^ N p) ≤
            placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w *
              (ε w) ^ S_d *
              Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
                ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
        calc ∏ p : Fin m × Fin n, normAbs w ((L w p.2 ⬝ᵥ x p.1) ^ N p)
            = ∏ p : Fin m × Fin n, normAbs w (L w p.2 ⬝ᵥ x p.1) ^ N p :=
                Finset.prod_congr rfl fun p _ ↦ map_pow _ _ _
          _ ≤ ∏ p : Fin m × Fin n,
                (placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q p.1) ^ (-δ₀)) w *
                  ε w * (Q p.1) ^ (c w p.2)) ^ N p :=
                Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (normAbs_nonneg _ _) _) fun p _ ↦
                  pow_le_pow_left₀ (normAbs_nonneg _ _) (hLx_bound w p.1 p.2) _
          _ = (∏ p : Fin m × Fin n,
                placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q p.1) ^ (-δ₀)) w ^ N p) *
              (∏ p : Fin m × Fin n, (ε w) ^ N p) *
              (∏ p : Fin m × Fin n, ((Q p.1) ^ (c w p.2)) ^ N p) := by
                simp_rw [mul_pow, Finset.prod_mul_distrib]
          _ ≤ placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d *
                ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w * (ε w) ^ S_d *
              Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
                ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
                have hpf_eq :
                    ∏ p : Fin m × Fin n,
                      placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q p.1) ^ (-δ₀)) w ^ N p =
                    placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d' *
                      ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w := by
                  have hstep (p : Fin m × Fin n) :
                      placeArchFactor (((n : ℝ) ^ 2 / ε_g) * (Q p.1) ^ (-δ₀)) w ^ N p =
                      placeArchFactor ((((n : ℝ) ^ 2 / ε_g) * (Q p.1) ^ (-δ₀)) ^ N p) w :=
                    (placeArchFactor_pow
                      (mul_nonneg (by positivity) (Real.rpow_nonneg (hQ_pos p.1).le _))
                      (N p) w).symm
                  simp_rw [hstep]
                  rw [← placeArchFactor_prod _ (fun p _ ↦ pow_nonneg
                    (mul_nonneg (by positivity) (Real.rpow_nonneg (hQ_pos p.1).le _)) _)]
                  congr 1
                  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
                  congr 1
                  · congr 1
                    rw [Fintype.sum_prod_type]
                    exact Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp hN_mem) h
                  · rw [Fintype.prod_prod_type]
                    refine Finset.prod_congr rfl fun h _ ↦ ?_
                    dsimp only
                    rw [Finset.prod_pow_eq_pow_sum, (mem_multiMons.mp hN_mem) h,
                      ← Real.rpow_natCast, ← Real.rpow_mul (hQ_pos h).le]
                have hpf_le :
                    placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d' *
                      ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w ≤
                    placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d *
                      ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w := by
                  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 / ε_g := (one_le_div hεg).mpr (by
                    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
                    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ h1
                    linarith [hεg_le])
                  refine placeArchFactor_mono
                    (mul_nonneg (by positivity) (Finset.prod_nonneg fun h _ ↦
                      Real.rpow_nonneg (hQ_pos h).le _))
                    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hge1 hSd'_le)
                      (Finset.prod_nonneg fun h _ ↦ Real.rpow_nonneg (hQ_pos h).le _)) w
                have hε_le : ∏ p : Fin m × Fin n, (ε w) ^ N p ≤ (ε w) ^ S_d := by
                  rw [Finset.prod_pow_eq_pow_sum]
                  have hsumN : ∑ p : Fin m × Fin n, N p = S_d' := by
                    rw [Fintype.sum_prod_type]
                    exact Finset.sum_congr rfl fun h _ ↦ (mem_multiMons.mp hN_mem) h
                  rw [hsumN]
                  exact pow_le_pow_right₀ (hε_one w) hSd'_le
                rw [hpf_eq]
                exact mul_le_mul (mul_le_mul hpf_le hε_le
                  (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (zero_le_one.trans (hε_one w)) _)
                  (placeArchFactor_nonneg (mul_nonneg (by positivity)
                    (Finset.prod_nonneg fun h _ ↦ Real.rpow_nonneg (hQ_pos h).le _)) w))
                  (hexp_bound N hN)
                  (Finset.prod_nonneg fun p _ ↦ pow_nonneg (Real.rpow_nonneg (hQ_pos p.1).le _) _)
                  (mul_nonneg (placeArchFactor_nonneg (mul_nonneg (by positivity)
                    (Finset.prod_nonneg fun h _ ↦ Real.rpow_nonneg (hQ_pos h).le _)) w)
                    (pow_nonneg (zero_le_one.trans (hε_one w)) _))
      have hmul := mul_le_mul (hQw_coeff N) hprod_Lx
        (Finset.prod_nonneg fun _ _ ↦ normAbs_nonneg _ _)
        (mul_nonneg (mul_nonneg (placeArchFactor_nonneg (by positivity) w)
          (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _))
          (pow_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) _))
      refine hmul.trans_eq ?_
      dsimp [Bterm]
      have hpf_comb :
          placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d) w *
            placeArchFactor (((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w =
          placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d *
            ((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w := by
        rw [← placeArchFactor_mul (by positivity)
          (mul_nonneg (by positivity) (Finset.prod_nonneg fun h _ ↦
            Real.rpow_nonneg (hQ_pos h).le _))]
        congr 1; ring
      rw [← hpf_comb]
      ring
    have hcard_Qw : placeArchFactor (max 1 (Qw.support.card : ℝ)) w ≤
        placeArchFactor ((2 : ℝ) ^ (n * S_d)) w := by
      refine placeArchFactor_mono (by positivity) ?_ w
      have h1 : (Qw.support.card : ℝ) ≤ (#(multiMons (Fin n) d') : ℝ) := by
        exact_mod_cast Finset.card_le_card hQw_supp
      have h2 : (#(multiMons (Fin n) d') : ℝ) ≤ (2 : ℝ) ^ (n * S_d) :=
        (card_multiMons_le_two_pow (by omega) d').trans
          (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left n hSd'_le))
      exact max_le (one_le_pow₀ (by norm_num)) (h1.trans h2)
    have hpf_all :
        placeArchFactor ((2 : ℝ) ^ (n * S_d)) w *
          placeArchFactor ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d * (n : ℝ) ^ S_d *
            ((n : ℝ) ^ 2 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w =
        placeArchFactor (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
          ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w := by
      rw [← placeArchFactor_mul (by positivity)
        (mul_nonneg (by positivity) (Finset.prod_nonneg fun h _ ↦
          Real.rpow_nonneg (hQ_pos h).le _))]
      congr 1
      have hpow : (2 : ℝ) ^ (n * S_d) * ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d *
          (n : ℝ) ^ S_d * ((n : ℝ) ^ 2 / ε_g) ^ S_d) =
          ((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have h2exp : (2 : ℝ) ^ ((2 * n + 1) * S_d) =
            (2 : ℝ) ^ (n * S_d) * ((2 : ℝ) ^ (n * S_d) * (2 : ℝ) ^ S_d) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
        have hnexp : (n : ℝ) ^ (3 * S_d) = (n : ℝ) ^ S_d * (n : ℝ) ^ (2 * S_d) := by
          rw [← pow_add]; congr 1; ring
        rw [h2exp, hnexp]
        ring
      linarith [congrArg (· * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) hpow]
    calc normAbs w (∑ N ∈ Qw.support,
            Qw.coeff N * ∏ p : Fin m × Fin n, (L w p.2 ⬝ᵥ x p.1) ^ N p)
        ≤ placeArchFactor (max 1 (Qw.support.card : ℝ)) w * Bterm := hsum_N
      _ ≤ placeArchFactor ((2 : ℝ) ^ (n * S_d)) w * Bterm :=
          mul_le_mul_of_nonneg_right hcard_Qw hBterm0
      _ = placeArchFactor (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
            ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w *
            (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) *
            (ε w) ^ S_d *
            (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d' *
            Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
              ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
          dsimp [Bterm, Bw]
          rw [← hpf_all]
          ring
  -- Multiply `hγ_loc` over a single finite set `T : Finset (Place E)` capturing all supports.
  have hP_coeff_ne : (fun ν : multiMons (Fin n) d ↦ P.coeff ν.1) ≠ 0 := by
    intro h0
    apply hP_ne
    ext μ
    change P.coeff μ = 0
    by_cases hmem : μ ∈ multiMons (Fin n) d
    · exact congrFun h0 ⟨μ, hmem⟩
    · by_contra hc
      exact hmem (isMultiHomogeneous_iff_support_subset.mp hP_hom (mem_support_iff.mpr hc))
  have hfin_γ := hasFiniteMulSupport_normAbs hγ0
  have hfin_pf := hasFiniteMulSupport_placeArchFactor (K := E)
    (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d * ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h))
  have hfin_P := hasFiniteMulSupport_iSup_normAbs hP_coeff_ne
  let T : Finset (Place E) :=
    S ∪ hfin_γ.toFinset ∪ hfin_pf.toFinset ∪ hfin_P.toFinset ∪ hε_fin.toFinset
  have hS_sub : S ⊆ T := fun w hw ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ hw)))
  have hprod_lhs : ∏ w ∈ T, normAbs w γ = 1 := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ (hfin_γ.mem_toFinset.mpr hw))))]
    exact finprod_normAbs_eq_one hγ0
  have hprod_le :=
    Finset.prod_le_prod₀ (s := T) (fun w _ ↦ normAbs_nonneg w γ) (fun w _ ↦ hγ_loc w)
  rw [hprod_lhs] at hprod_le
  simp only [Finset.prod_mul_distrib] at hprod_le
  -- Evaluate/bound each of the 5 products over `T`.
  have hfac_pf :
      ∏ w ∈ T, placeArchFactor
        (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
          ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) w =
      ((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
        ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h) := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (hfin_pf.mem_toFinset.mpr hw)))]
    exact finprod_placeArchFactor_eq (mul_pos (by positivity)
      (Finset.prod_pos fun h _ ↦ Real.rpow_pos_of_pos (hQ_pos h) _))
  have hfac_P :
      ∏ w ∈ T, (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) =
        P.mulHeight ^ ((1 : ℝ) / Module.finrank ℚ E) := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦
      Finset.mem_union_left _ (Finset.mem_union_right _ (hfin_P.mem_toFinset.mpr hw)),
      finprod_iSup_normAbs_eq_absMulHeight hP_coeff_ne,
      MvPolynomial.mulHeight_eq_coeff P (multiMons (Fin n) d)
        (isMultiHomogeneous_iff_support_subset.mp hP_hom)]
  have hfac_ε : ∏ w ∈ T, (ε w) ^ S_d ≤ (2 : ℝ) ^ S_d := by
    have hprod_ε : ∏ w ∈ T, ε w = ∏ᶠ w : Place E, ε w :=
      (finprod_eq_prod_of_mulSupport_subset _ (s := T) fun w hw ↦
        Finset.mem_union_right _ (hε_fin.mem_toFinset.mpr hw)).symm
    rw [Finset.prod_pow, hprod_ε]
    exact pow_le_pow_left₀ (finprod_nonneg fun w ↦ zero_le_one.trans (hε_one w)) hε_prod S_d
  have hfac_Binv :
      ∏ w ∈ T, (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d' ≤
        (((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d := by
    have hout : ∀ w ∈ T \ S,
        (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d' = 1 := by
      intro w hw
      have hwS : w ∉ S := (Finset.mem_sdiff.mp hw).2
      have hB1 : (Matrix.of (L w))⁻¹ = 1 := by
        have h1 : Matrix.of (L w) = 1 := by
          ext i j; simp [hL_out w hwS, Matrix.one_apply, Pi.single_apply, eq_comm]
        rw [h1]; exact Matrix.inv_eq_right_inv (one_mul 1)
      rw [hB1]
      have hsup1 :
          (⨆ p : Fin n × Fin n, normAbs w ((1 : Matrix (Fin n) (Fin n) E) p.1 p.2)) = 1 := by
        have : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
        refine le_antisymm (ciSup_le fun p ↦ ?_) ?_
        · by_cases hp : p.1 = p.2
          · rw [hp, Matrix.one_apply_eq, map_one]
          · rw [Matrix.one_apply_ne hp, map_zero]; exact zero_le_one
        · exact (by simp : (1 : ℝ) ≤
              normAbs w ((1 : Matrix (Fin n) (Fin n) E) ⟨0, by omega⟩ ⟨0, by omega⟩))
            |>.trans (le_ciSup (f := fun p : Fin n × Fin n ↦
              normAbs w ((1 : Matrix (Fin n) (Fin n) E) p.1 p.2))
              (Set.finite_range _).bddAbove (⟨0, by omega⟩, ⟨0, by omega⟩))
      rw [hsup1, one_pow]
    rw [← Finset.prod_sdiff hS_sub, Finset.prod_eq_one hout, one_mul, Finset.prod_pow]
    -- Partition `S` by which matrix `A u` appears at `w`.
    have hidx_ex (w : Place E) :
        ∃ u : Option (Fin s'), w ∈ S → ∃ u' : Fin s', u = some u' ∧ L w = A u' := by
      by_cases hw : w ∈ S
      · obtain ⟨u', hu'⟩ := hL_in w hw
        exact ⟨some u', fun _ ↦ ⟨u', rfl, hu'⟩⟩
      · exact ⟨none, fun h ↦ absurd h hw⟩
    choose idx hidx using hidx_ex
    have hpart :
        ∏ w ∈ S, (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) =
        ∏ u : Fin s', ∏ w ∈ S.filter (fun w ↦ idx w = some u),
          (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (A u))⁻¹ p.1 p.2)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (s := S) (t := Finset.univ.image some)
        (g := idx) fun w hw ↦ by
          obtain ⟨u', hu', _⟩ := hidx w hw
          exact Finset.mem_image.mpr ⟨u', Finset.mem_univ u', hu'.symm⟩]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Option.some_injective _ h)]
      refine Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun w hw ↦ ?_
      obtain ⟨hwS, hwu⟩ := Finset.mem_filter.mp hw
      obtain ⟨u', hu', hLw⟩ := hidx w hwS
      have heq : u' = u := Option.some_injective _ (hu'.symm.trans hwu)
      subst heq
      rw [hLw]
    have hbase_le :
        ∏ w ∈ S, (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ≤
          ((n.factorial : ℝ) * M ^ n) ^ (2 * s) := by
      rw [hpart]
      have hge1 : (1 : ℝ) ≤ ((n.factorial : ℝ) * M ^ n) ^ 2 :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ hM))
      calc ∏ u : Fin s', ∏ w ∈ S.filter (fun w ↦ idx w = some u),
              (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (A u))⁻¹ p.1 p.2))
          ≤ ∏ _u : Fin s', ((n.factorial : ℝ) * M ^ n) ^ 2 :=
              Finset.prod_le_prod₀
                (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
                  Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
                fun u _ ↦ prod_iSup_normAbs_inv_le (by omega) _ (hA_li u) (hA_one u) (hA_ht u)
        _ = (((n.factorial : ℝ) * M ^ n) ^ 2) ^ s' := by simp
        _ ≤ (((n.factorial : ℝ) * M ^ n) ^ 2) ^ s := pow_le_pow_right₀ hge1 hs'
        _ = ((n.factorial : ℝ) * M ^ n) ^ (2 * s) := by rw [← pow_mul]
    have hge1_all : (1 : ℝ) ≤ ((n.factorial : ℝ) * M ^ n) ^ (2 * s) :=
      one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ hM))
    calc (∏ w ∈ S, ⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d'
        ≤ (((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d' :=
            pow_le_pow_left₀
              (Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _)
              hbase_le S_d'
      _ ≤ (((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d := pow_le_pow_right₀ hge1_all hSd'_le
  have hfac_exp :
      ∏ w ∈ T, Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
          ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) ≤
        Real.exp (((n : ℝ) * m * β + m * η_D) * D * C_c) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_eq :
        ∑ w ∈ T, ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
            ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) =
          ∑ w ∈ S, ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
            ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) := by
      refine (Finset.sum_subset hS_sub fun w _ hwS ↦ ?_).symm
      simp [hc_out w hwS]
    rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc_sum, mul_zero,
      zero_add]
    exact mul_le_mul_of_nonneg_left hc_abs (by positivity)
  -- Combine all 5 factors and take `Real.log` to reach `0 < 0`.
  have hfinal_mul :
      (1 : ℝ) ≤
        (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
          ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) *
          P.mulHeight ^ ((1 : ℝ) / Module.finrank ℚ E) *
          (2 : ℝ) ^ S_d *
          (((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d *
          Real.exp (((n : ℝ) * m * β + m * η_D) * D * C_c) := by
    have hnn1 : 0 ≤ ∏ w ∈ T, (⨆ ν : multiMons (Fin n) d, normAbs w (P.coeff ν.1)) :=
      Finset.prod_nonneg fun _ _ ↦ Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _
    have hnn2 : 0 ≤ ∏ w ∈ T, (ε w) ^ S_d :=
      Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (hε_one w)) _
    have hnn3 :
        0 ≤ ∏ w ∈ T, (⨆ p : Fin n × Fin n, normAbs w ((Matrix.of (L w))⁻¹ p.1 p.2)) ^ S_d' :=
      Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Real.iSup_nonneg fun _ ↦ normAbs_nonneg _ _) _
    have hnn4 : 0 ≤ ∏ w ∈ T, Real.exp ((m : ℝ) * D / n * (∑ i : Fin n, c w i) +
        ((n : ℝ) * m * β + m * η_D) * D * (∑ i : Fin n, |c w i|)) :=
      Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hpos_pf : 0 ≤ ((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d *
        ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun h _ ↦ Real.rpow_nonneg (hQ_pos h).le _)
    have hpos_P : 0 ≤ P.mulHeight ^ ((1 : ℝ) / Module.finrank ℚ E) :=
      Real.rpow_nonneg (MvPolynomial.mulHeight_pos P).le _
    rw [hfac_pf, hfac_P] at hprod_le
    refine hprod_le.trans ?_
    refine mul_le_mul (mul_le_mul (mul_le_mul le_rfl hfac_ε hnn2 (mul_nonneg hpos_pf hpos_P))
      hfac_Binv hnn3 (mul_nonneg (mul_nonneg hpos_pf hpos_P) (by positivity)))
      hfac_exp hnn4 (by positivity)
  have hlog_ineq := Real.log_le_log zero_lt_one hfinal_mul
  rw [Real.log_one] at hlog_ineq
  have hp1 : 0 < ((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d := by positivity
  have hp2 : 0 < ∏ h : Fin m, (Q h) ^ (-δ₀ * d' h) :=
    Finset.prod_pos fun h _ ↦ Real.rpow_pos_of_pos (hQ_pos h) _
  have hp3 : 0 < P.mulHeight ^ ((1 : ℝ) / Module.finrank ℚ E) :=
    Real.rpow_pos_of_pos (MvPolynomial.mulHeight_pos P) _
  have hp4 : 0 < (2 : ℝ) ^ S_d := by positivity
  have hp5 : 0 < (((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have : 0 < M := zero_lt_one.trans_le hM
    positivity
  have hp6 : 0 < Real.exp (((n : ℝ) * m * β + m * η_D) * D * C_c) := Real.exp_pos _
  rw [Real.log_mul (mul_pos (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4) hp5).ne' hp6.ne',
    Real.log_mul (mul_pos (mul_pos (mul_pos hp1 hp2) hp3) hp4).ne' hp5.ne',
    Real.log_mul (mul_pos (mul_pos hp1 hp2) hp3).ne' hp4.ne',
    Real.log_mul (mul_pos hp1 hp2).ne' hp3.ne',
    Real.log_mul hp1.ne' hp2.ne', Real.log_exp] at hlog_ineq
  -- Bound each of the 6 log pieces!
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hfac_pos : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hL1 : Real.log (((2 : ℝ) ^ (2 * n + 1) * (n : ℝ) ^ 3 / ε_g) ^ S_d) =
      (S_d : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * Real.log 2 + 3 * Real.log n + Real.log (1 / ε_g)) := by
    rw [Real.log_pow, div_eq_mul_one_div,
      Real.log_mul (mul_pos (by positivity) (by positivity)).ne' (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hL2 : Real.log (∏ h : Fin m, (Q h) ^ (-δ₀ * d' h)) ≤ -(1 / 2) * δ₀ * (m : ℝ) * D := by
    rw [Real.log_prod fun h _ ↦ (Real.rpow_pos_of_pos (hQ_pos h) _).ne']
    have hsum_d' : ∑ h : Fin m, (d' h : ℝ) * Real.log (Q h) ≥ (1 / 2) * (m : ℝ) * D := by
      have hterm (h : Fin m) :
          (d' h : ℝ) * Real.log (Q h) =
            (d h : ℝ) * Real.log (Q h) - ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * Real.log (Q h) := by
        rw [Nat.cast_sub (hJ_le_d h), sub_mul]
      simp_rw [hterm, Finset.sum_sub_distrib]
      have hfirst : (m : ℝ) * (1 - η_D) * D ≤ ∑ h : Fin m, (d h : ℝ) * Real.log (Q h) := by
        calc (m : ℝ) * (1 - η_D) * D
            = ∑ _h : Fin m, (1 - η_D) * D := by simp [mul_assoc]
          _ ≤ ∑ h : Fin m, (d h : ℝ) * Real.log (Q h) :=
                Finset.sum_le_sum fun h _ ↦ hd_log_lower h
      have hsecond : ∑ h : Fin m, ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * Real.log (Q h) ≤
          2 * (m : ℝ) * ε_g * D := by
        have hstep (h : Fin m) :
            ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * Real.log (Q h) ≤
              (((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h) * D := by
          have hdh_pos : (0 : ℝ) < d h := by exact_mod_cast hd_pos h
          have hlog_le : Real.log (Q h) ≤ D / d h :=
            (le_div_iff₀ hdh_pos).mpr (by linarith [hd_log_upper h])
          calc ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * Real.log (Q h)
              ≤ ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * (D / d h) :=
                mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
            _ = (((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h) * D := by ring
        calc ∑ h : Fin m, ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) * Real.log (Q h)
            ≤ ∑ h : Fin m, (((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h) * D :=
                Finset.sum_le_sum fun h _ ↦ hstep h
          _ = (∑ h : Fin m, ((∑ l : Fin n, J (h, l) : ℕ) : ℝ) / d h) * D :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (m : ℝ) * ε_g) * D := mul_le_mul_of_nonneg_right hJ_ord_2.le hD_pos.le
      have hηD_le : η_D ≤ 1 / 16 := by
        have h1 : η_D ≤ η_D * C_c := le_mul_of_one_le_right hηD_pos.le hCc
        linarith
      have hcoef : (1 / 2 : ℝ) ≤ 1 - η_D - 2 * ε_g := by linarith
      have hmD := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Nat.cast_nonneg m) hD_pos.le)
      have heq_md : (1 - η_D - 2 * ε_g) * ((m : ℝ) * D) =
          (m : ℝ) * (1 - η_D) * D - 2 * (m : ℝ) * ε_g * D := by ring
      linarith
    have heq : ∑ h : Fin m, Real.log ((Q h) ^ (-δ₀ * d' h)) =
        -δ₀ * ∑ h : Fin m, (d' h : ℝ) * Real.log (Q h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [Real.log_rpow (hQ_pos h)]; ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left hsum_d' hδ₀.le
    linarith
  have hL3 : Real.log (P.mulHeight ^ ((1 : ℝ) / Module.finrank ℚ E)) =
      P.logHeight / Module.finrank ℚ E := by
    rw [Real.log_rpow (MvPolynomial.mulHeight_pos P), ← MvPolynomial.logHeight_eq_log_mulHeight,
      one_div_mul_eq_div]
  have hL4 : Real.log ((2 : ℝ) ^ S_d) = (S_d : ℝ) * Real.log 2 := Real.log_pow 2 S_d
  have hL5 : Real.log ((((n.factorial : ℝ) * M ^ n) ^ (2 * s)) ^ S_d) =
      (S_d : ℝ) * (((2 * s : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
        ((2 * s : ℕ) : ℝ) * n * Real.log M) := by
    rw [Real.log_pow, Real.log_pow, Real.log_mul hfac_pos.ne' (pow_pos hM_pos n).ne',
      Real.log_pow]
    ring
  rw [hL1, hL3, hL4, hL5] at hlog_ineq
  -- Group all `S_d` terms and compare with `hQ0_pf`!
  set K_pf : ℝ := ((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
    ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
    ((2 * s + 1 : ℕ) : ℝ) * n * Real.log M
  have hKpf_nn : 0 ≤ K_pf := by
    have h1 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h3 : (0 : ℝ) ≤ Real.log (1 / ε_g) :=
      Real.log_nonneg ((one_le_div hεg).mpr (by linarith))
    have h4 : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
    have h5 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM
    dsimp [K_pf]; positivity
  have hSd_coeff_le :
      (((2 * n + 1 : ℕ) : ℝ) * Real.log 2 + 3 * Real.log n + Real.log (1 / ε_g)) +
        ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) +
        Real.log 2 +
        (((2 * s : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s : ℕ) : ℝ) * n * Real.log M) ≤
      K_pf := by
    have hlog2_nn : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hhalf_nn : (0 : ℝ) ≤ (n : ℝ) * Real.log 2 / 2 := by positivity
    dsimp [K_pf]
    push_cast
    linarith
  have hSd_bound : (S_d : ℝ) * K_pf ≤ (δ₀ / 16) * (m : ℝ) * D := by
    have h1 : (S_d : ℝ) * K_pf ≤ ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩))) * K_pf :=
      mul_le_mul_of_nonneg_right hSd_le hKpf_nn
    have h2 : K_pf / Real.log (Q ⟨0, hm⟩) ≤ δ₀ / 16 := by
      have hQ0' : (16 / δ₀) * K_pf ≤ Real.log (Q ⟨0, hm⟩) := hQ0_pf
      rw [div_le_div_iff₀ (hQ_log_pos ⟨0, hm⟩) (by norm_num : (0 : ℝ) < 16)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ₀] at hQ0'
      linarith
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    calc (S_d : ℝ) * K_pf ≤ ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩))) * K_pf := h1
      _ = (K_pf / Real.log (Q ⟨0, hm⟩)) * ((m : ℝ) * D) := by ring
      _ ≤ (δ₀ / 16) * ((m : ℝ) * D) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (δ₀ / 16) * (m : ℝ) * D := by ring
  have hsiegel_small : Real.log (siegelConst E) ≤ (δ₀ / 16) * (m : ℝ) * D := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 : 16 * Real.log (siegelConst E) / ((m : ℝ) * δ₀) ≤ D := by linarith only [hD_ge3]
    rw [div_le_iff₀ (mul_pos hm_pos hδ₀)] at h1
    linarith only [h1]
  have hexp_small : ((n : ℝ) * m * β + m * η_D) * D * C_c ≤ (3 * δ₀ / 16) * (m : ℝ) * D := by
    have h1 : (n : ℝ) * β * C_c ≤ δ₀ / 8 := hβ_small
    have hsum : ((n : ℝ) * β + η_D) * C_c ≤ 3 * δ₀ / 16 := by linarith only [h1, hηD_Cc]
    have heq : ((n : ℝ) * m * β + m * η_D) * D * C_c =
        (((n : ℝ) * β + η_D) * C_c) * ((m : ℝ) * D) := by ring
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_right hsum (mul_nonneg (Nat.cast_nonneg m) hD_pos.le)
    linarith only [hmul]
  have hP_ht' : P.logHeight / Module.finrank ℚ E ≤
      Real.log (siegelConst E) +
        (S_d : ℝ) * ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) := by
    rwa [← hSd_cast] at hP_ht
  have htot_S_d :
      (S_d : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * Real.log 2 + 3 * Real.log n + Real.log (1 / ε_g)) +
        (S_d : ℝ) * ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) +
        (S_d : ℝ) * Real.log 2 +
        (S_d : ℝ) * (((2 * s : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s : ℕ) : ℝ) * n * Real.log M) ≤
      (S_d : ℝ) * K_pf := by
    have hmul := mul_le_mul_of_nonneg_left hSd_coeff_le (Nat.cast_nonneg S_d)
    linarith only [hmul]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmD_pos : 0 < δ₀ * (m : ℝ) * D := by positivity
  linarith only [hlog_ineq, hL2, hP_ht', htot_S_d, hSd_bound, hsiegel_small, hexp_small, hmD_pos]

private theorem not_exists_lacunary_hyperplanes_radical
    {E : Type*} [Field E] [NumberField E]
    {n s s' m : ℕ} (hn : 2 ≤ n) (hs' : s' ≤ s) (hm : 1 ≤ m)
    {C_c δ₀ δ_s ε_g σ : ℝ} (hCc : 1 ≤ C_c) (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (hδs : 0 < δ_s) (hεg : 0 < ε_g) (hεg_le : ε_g ≤ 1 / 8)
    (hβ_small : (n : ℝ) * (δ_s + 2 * ε_g) * C_c ≤ δ₀ / 8)
    (hm_large : 2 * ((s : ℝ) + 1) * n < (m : ℝ) * δ_s ^ 2)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2) (hσ_roth : 2 * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) < ε_g)
    (S : Finset (Place E)) (A : Fin s' → Fin n → Fin n → E)
    (L : Place E → Fin n → Fin n → E) (c : Place E → Fin n → ℝ)
    (M : ℝ) (hM : 1 ≤ M)
    (hA_li : ∀ u, LinearIndependent E (A u)) (hA_one : ∀ u i, ∃ j, A u i j = 1)
    (hA_ht : ∀ u i, Height.mulHeight (A u i) ^ ((1 : ℝ) / Module.finrank ℚ E) ≤ M)
    (hL_in : ∀ w ∈ S, ∃ u : Fin s', L w = A u)
    (hL_out : ∀ w ∉ S, L w = coordForms E n w) (hc_out : ∀ w ∉ S, c w = 0)
    (hc_sum : ∑ w ∈ S, ∑ i : Fin n, c w i = 0)
    (hc_abs : ∑ w ∈ S, ∑ i : Fin n, |c w i| ≤ C_c)
    (Q : Fin m → ℝ) (hQ_pos : ∀ h, 0 < Q h) (hQ0_log1 : 1 ≤ Real.log (Q ⟨0, hm⟩))
    (hQ0_roth :
      (4 * ((n - 1 : ℕ) : ℝ) * m / (σ * δ₀)) *
        (4 + (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) ≤ Real.log (Q ⟨0, hm⟩))
    (hQ0_pf :
      (16 / δ₀) *
        (((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
          ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s + 1 : ℕ) : ℝ) * n * Real.log M) ≤ Real.log (Q ⟨0, hm⟩))
    (hQ_lac : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (2 / σ) * Real.log (Q h) ≤ Real.log (Q h'))
    (M_hyp : Fin m → Fin n → E) (hM_ne : ∀ h, M_hyp h ≠ 0)
    (b : Fin m → Fin (n - 1) → Fin n → E)
    (hM_span : ∀ h (x : Fin n → E), (∑ l, M_hyp h l * x l = 0) →
      ∃ a : Fin (n - 1) → E, ∀ l, x l = ∑ j, a j * b h j l)
    (hb_ne : ∀ h, ∃ a, b h a ≠ 0)
    (hM_ht : ∀ h, δ₀ * Real.log (Q h) ≤ Height.logHeight (M_hyp h) / Module.finrank ℚ E)
    (ε : Place E → ℝ) (hε_fin : HasFiniteMulSupport ε)
    (hε_one : ∀ w, 1 ≤ ε w) (hε_prod : ∏ᶠ w : Place E, ε w ≤ 2)
    (hb_loc : ∀ h a w,
      twistedLocalHeight L c (Q h) w (b h a) ≤ ε w * placeArchFactor ((Q h) ^ (-δ₀)) w) :
    False := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hQ_log_pos_nat : ∀ k (hk : k < m), 0 < Real.log (Q ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact lt_of_lt_of_le zero_lt_one hQ0_log1
    | succ k ih =>
      intro hk
      have hstep' := hQ_lac ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      have h2 : 0 < 2 / σ := div_pos (by norm_num) hσ0
      linarith [mul_pos h2 (ih (by omega))]
  have hQ_log_mono : ∀ h h' : Fin m, h ≤ h' → Real.log (Q h) ≤ Real.log (Q h') := by
    have hstep (k : ℕ) (hk : k + 1 < m) :
        Real.log (Q ⟨k, by omega⟩) ≤ Real.log (Q ⟨k + 1, hk⟩) := by
      have h1 : 4 ≤ 2 / σ := by rw [le_div_iff₀ hσ0]; linarith
      have hlac := hQ_lac ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      have hk_pos := hQ_log_pos_nat k (by omega)
      nlinarith
    have hnat : ∀ a b : ℕ, (ha : a < m) → (hb : b < m) → a ≤ b →
        Real.log (Q ⟨a, ha⟩) ≤ Real.log (Q ⟨b, hb⟩) := by
      intro a b ha hb hab
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hstep b hb)
    intro h h' hle
    exact hnat h.1 h'.1 h.2 h'.2 hle
  have hQ_log_ge1 (h : Fin m) : 1 ≤ Real.log (Q h) :=
    hQ0_log1.trans (hQ_log_mono ⟨0, hm⟩ h (Fin.zero_le h))
  have hQ_log_pos (h : Fin m) : 0 < Real.log (Q h) := lt_of_lt_of_le zero_lt_one (hQ_log_ge1 h)
  -- Step 1: Choose `D` sufficiently large so `d h = ⌊D / log (Q h)⌋₊` has tiny rounding error.
  let η_D : ℝ := min (1 / 4) (δ₀ / (16 * C_c))
  have hηD_pos : 0 < η_D := lt_min (by norm_num) (by positivity)
  have hηD_le : η_D ≤ 1 / 4 := min_le_left _ _
  have hηD_Cc : η_D * C_c ≤ δ₀ / 16 := by
    have h1 : η_D ≤ δ₀ / (16 * C_c) := min_le_right _ _
    have hCc0 : 0 < C_c := lt_of_lt_of_le zero_lt_one hCc
    calc η_D * C_c ≤ (δ₀ / (16 * C_c)) * C_c := mul_le_mul_of_nonneg_right h1 hCc0.le
      _ = δ₀ / 16 := by field_simp
  let hmax : Fin m := ⟨m - 1, by omega⟩
  let Lmax : ℝ := Real.log (Q hmax)
  have hlog_le_Lmax (h : Fin m) : Real.log (Q h) ≤ Lmax :=
    hQ_log_mono h hmax (Fin.le_def.mpr (by dsimp [hmax]; omega))
  have hLmax_pos : 0 < Lmax := hQ_log_pos hmax
  let D : ℝ := max (max (2 * Lmax / η_D)
      (4 * ((n - 1 : ℕ) : ℝ) * Real.log (siegelConst E) / (σ * δ₀) + 1))
      (16 * Real.log (siegelConst E) / ((m : ℝ) * δ₀) + 1)
  have hD_ge1 : 2 * Lmax / η_D ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD_ge2 : 4 * ((n - 1 : ℕ) : ℝ) * Real.log (siegelConst E) / (σ * δ₀) + 1 ≤ D :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hD_ge3 : 16 * Real.log (siegelConst E) / ((m : ℝ) * δ₀) + 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge1
  let d : Fin m → ℕ := fun h ↦ ⌊D / Real.log (Q h)⌋₊
  have hd_upper (h : Fin m) : (d h : ℝ) ≤ D / Real.log (Q h) :=
    Nat.floor_le (div_nonneg hD_pos.le (hQ_log_pos h).le)
  have hd_lower (h : Fin m) : D / Real.log (Q h) - 1 < (d h : ℝ) := by
    have := Nat.lt_floor_add_one (D / Real.log (Q h))
    linarith
  have hd_log_upper (h : Fin m) : (d h : ℝ) * Real.log (Q h) ≤ D :=
    (le_div_iff₀ (hQ_log_pos h)).mp (hd_upper h)
  have hd_log_lower (h : Fin m) : (1 - η_D) * D ≤ (d h : ℝ) * Real.log (Q h) := by
    have hlog_small : Real.log (Q h) ≤ η_D * D / 2 := by
      have h1 : 2 * Real.log (Q h) / η_D ≤ D := by
        calc 2 * Real.log (Q h) / η_D ≤ 2 * Lmax / η_D :=
              div_le_div_of_nonneg_right (by linarith [hlog_le_Lmax h]) hηD_pos.le
          _ ≤ D := hD_ge1
      rw [div_le_iff₀ hηD_pos] at h1
      linarith
    have hlt := mul_lt_mul_of_pos_right (hd_lower h) (hQ_log_pos h)
    rw [sub_mul, div_mul_cancel₀ _ (hQ_log_pos h).ne', one_mul] at hlt
    have hhalf : η_D * D / 2 ≤ η_D * D := by linarith [mul_pos hηD_pos hD_pos]
    linarith
  have hd_pos (h : Fin m) : 0 < d h := by
    have h1 : (0 : ℝ) < (d h : ℝ) * Real.log (Q h) := by
      have h0 : (0 : ℝ) < (1 - η_D) * D := mul_pos (by linarith) hD_pos
      exact lt_of_lt_of_le h0 (hd_log_lower h)
    have h2 : (0 : ℝ) < d h := pos_of_mul_pos_left h1 (hQ_log_pos h).le
    exact_mod_cast h2
  have hd_ratio (h h' : Fin m) (hh' : (h' : ℕ) = h + 1) : (d h' : ℝ) ≤ σ * d h := by
    have hhalf : D / Real.log (Q h) ≤ 2 * (d h : ℝ) := by
      have h1 : D / 2 ≤ (d h : ℝ) * Real.log (Q h) := by
        have h0 : D / 2 ≤ (1 - η_D) * D := by
          have : (1 / 2 : ℝ) ≤ 1 - η_D := by linarith
          calc D / 2 = (1 / 2) * D := by ring
            _ ≤ (1 - η_D) * D := mul_le_mul_of_nonneg_right this hD_pos.le
        exact h0.trans (hd_log_lower h)
      rw [div_le_iff₀ (hQ_log_pos h)]
      linarith
    have hlac := hQ_lac h h' hh'
    have hdiv : D / Real.log (Q h') ≤ (σ / 2) * (D / Real.log (Q h)) := by
      rw [div_le_iff₀ (hQ_log_pos h')]
      have hmul : (σ / 2) * (D / Real.log (Q h)) * Real.log (Q h') =
          (D / Real.log (Q h)) * ((σ / 2) * Real.log (Q h')) := by ring
      rw [hmul]
      have hge : Real.log (Q h) ≤ (σ / 2) * Real.log (Q h') := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_left hlac hσ0.le
        rw [← mul_assoc, mul_div_cancel₀ _ hσ0.ne'] at this
        linarith
      calc D = (D / Real.log (Q h)) * Real.log (Q h) := (div_mul_cancel₀ D (hQ_log_pos h).ne').symm
        _ ≤ (D / Real.log (Q h)) * ((σ / 2) * Real.log (Q h')) :=
            mul_le_mul_of_nonneg_left hge (div_nonneg hD_pos.le (hQ_log_pos h).le)
    calc (d h' : ℝ) ≤ D / Real.log (Q h') := hd_upper h'
      _ ≤ (σ / 2) * (D / Real.log (Q h)) := hdiv
      _ ≤ (σ / 2) * (2 * d h) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = σ * d h := by ring
  -- Step 2: Construct the auxiliary polynomial `P` via Siegel's lemma.
  obtain ⟨P, hP_ne, hP_hom, hP_van, hP_ht⟩ :=
    exists_aux_poly hm hn hs' hd_pos hA_li hA_one hM hA_ht hδs hm_large
  -- Step 3: Apply multihomogeneous hyperplane Roth's lemma to `P`.
  set S_d : ℕ := ∑ h : Fin m, d h
  have hSd_cast : (S_d : ℝ) = ∑ h : Fin m, (d h : ℝ) := by simp [S_d]
  have hSd_le : (S_d : ℝ) ≤ (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) := by
    rw [hSd_cast]
    calc ∑ h : Fin m, (d h : ℝ)
        ≤ ∑ _h : Fin m, D / Real.log (Q ⟨0, hm⟩) := by
            refine Finset.sum_le_sum fun h _ ↦ (hd_upper h).trans ?_
            exact div_le_div_of_nonneg_left hD_pos.le (hQ_log_pos ⟨0, hm⟩)
              (hQ_log_mono ⟨0, hm⟩ h (Fin.zero_le h))
      _ = (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) := by simp
  have hd0_le : (d ⟨0, hm⟩ : ℝ) ≤ D / Real.log (Q ⟨0, hm⟩) := hd_upper ⟨0, hm⟩
  have hroth_ht (h : Fin m) :
      σ⁻¹ * (P.logHeight + 4 * m * d 0 * Module.finrank ℚ E) ≤
        d h * (Height.logHeight (M_hyp h) / ((n - 1 : ℕ) : ℝ)) := by
    have hdegE_pos : (0 : ℝ) < Module.finrank ℚ E := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := E)
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    suffices habs :
        σ⁻¹ * (P.logHeight / Module.finrank ℚ E + 4 * m * d 0) ≤
          d h * ((Height.logHeight (M_hyp h) / Module.finrank ℚ E) / ((n - 1 : ℕ) : ℝ)) by
      have hmul := mul_le_mul_of_nonneg_right habs hdegE_pos.le
      have hL : σ⁻¹ * (P.logHeight / Module.finrank ℚ E + 4 * m * d 0) * Module.finrank ℚ E =
          σ⁻¹ * (P.logHeight + 4 * m * d 0 * Module.finrank ℚ E) := by field_simp
      have hR : d h * ((Height.logHeight (M_hyp h) / Module.finrank ℚ E) / ((n - 1 : ℕ) : ℝ)) *
          Module.finrank ℚ E = d h * (Height.logHeight (M_hyp h) / ((n - 1 : ℕ) : ℝ)) := by
        field_simp
      linarith
    have hterm_siegel : σ⁻¹ * Real.log (siegelConst E) ≤ δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) * D := by
      have h1 : 4 * ((n - 1 : ℕ) : ℝ) * Real.log (siegelConst E) ≤ D * (σ * δ₀) :=
        (div_le_iff₀ (mul_pos hσ0 hδ₀)).mp (by linarith [hD_ge2])
      rw [inv_mul_eq_div, div_le_iff₀ hσ0, div_mul_eq_mul_div, div_mul_eq_mul_div,
        le_div_iff₀ (by positivity)]
      have hL : Real.log (siegelConst E) * (4 * ((n - 1 : ℕ) : ℝ)) =
          4 * ((n - 1 : ℕ) : ℝ) * Real.log (siegelConst E) := by ring
      have hR : δ₀ * D * σ = D * (σ * δ₀) := by ring
      linarith
    set C_r : ℝ := 4 + (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
      (n : ℝ) * Real.log M
    have hP_plus : P.logHeight / Module.finrank ℚ E + 4 * m * d 0 ≤
        Real.log (siegelConst E) + (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r := by
      have hd0_eq : (d 0 : ℝ) ≤ D / Real.log (Q ⟨0, hm⟩) := by simpa [Fin.zero_eta] using hd0_le
      have hCr4_nn : 0 ≤ (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M := by
        have h1 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h2 : (0 : ℝ) ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        have h3 : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.factorial_pos n)
        have h4 : (0 : ℝ) ≤ Real.log M := Real.log_nonneg hM
        positivity
      have h1 := mul_le_mul_of_nonneg_right (hSd_cast ▸ hSd_le) hCr4_nn
      have h2 : 4 * (m : ℝ) * d 0 ≤ 4 * (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) :=
        mul_le_mul_of_nonneg_left hd0_eq (by positivity)
      calc P.logHeight / Module.finrank ℚ E + 4 * m * d 0
          ≤ (Real.log (siegelConst E) +
              (∑ j : Fin m, (d j : ℝ)) *
                ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
                  (n : ℝ) * Real.log M)) + 4 * m * d 0 := add_le_add hP_ht le_rfl
        _ ≤ (Real.log (siegelConst E) +
              ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩))) *
                ((n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
                  (n : ℝ) * Real.log M)) + 4 * m * (D / Real.log (Q ⟨0, hm⟩)) :=
              add_le_add (add_le_add le_rfl h1) h2
        _ = Real.log (siegelConst E) + (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r := by
              dsimp [C_r]; ring
    have hterm_main : σ⁻¹ * ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r) ≤
        δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) * D := by
      have hQ0_r : 4 * ((n - 1 : ℕ) : ℝ) * m * C_r / (σ * δ₀) ≤ Real.log (Q ⟨0, hm⟩) := by
        simpa [C_r, div_mul_eq_mul_div] using hQ0_roth
      rw [div_le_iff₀ (mul_pos hσ0 hδ₀)] at hQ0_r
      have h1 : σ⁻¹ * ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r) =
          D * ((m : ℝ) * C_r / (σ * Real.log (Q ⟨0, hm⟩))) := by field_simp
      rw [h1]
      have h2 : (m : ℝ) * C_r / (σ * Real.log (Q ⟨0, hm⟩)) ≤ δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hσ0 (hQ_log_pos ⟨0, hm⟩)) (by positivity)]
        have hL : (m : ℝ) * C_r * (4 * ((n - 1 : ℕ) : ℝ)) =
            4 * ((n - 1 : ℕ) : ℝ) * m * C_r := by ring
        have hR : δ₀ * (σ * Real.log (Q ⟨0, hm⟩)) = Real.log (Q ⟨0, hm⟩) * (σ * δ₀) := by ring
        linarith
      calc D * ((m : ℝ) * C_r / (σ * Real.log (Q ⟨0, hm⟩)))
          ≤ D * (δ₀ / (4 * ((n - 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h2 hD_pos.le
        _ = δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) * D := by ring
    have hLHS : σ⁻¹ * (P.logHeight / Module.finrank ℚ E + 4 * m * d 0) ≤
        δ₀ / (2 * ((n - 1 : ℕ) : ℝ)) * D := by
      calc σ⁻¹ * (P.logHeight / Module.finrank ℚ E + 4 * m * d 0)
          ≤ σ⁻¹ * (Real.log (siegelConst E) + (m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r) :=
              mul_le_mul_of_nonneg_left hP_plus (inv_nonneg.mpr hσ0.le)
        _ = σ⁻¹ * Real.log (siegelConst E) +
              σ⁻¹ * ((m : ℝ) * (D / Real.log (Q ⟨0, hm⟩)) * C_r) := mul_add _ _ _
        _ ≤ δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) * D + δ₀ / (4 * ((n - 1 : ℕ) : ℝ)) * D :=
              add_le_add hterm_siegel hterm_main
        _ = δ₀ / (2 * ((n - 1 : ℕ) : ℝ)) * D := by ring
    have hRHS : δ₀ / (2 * ((n - 1 : ℕ) : ℝ)) * D ≤
        d h * ((Height.logHeight (M_hyp h) / Module.finrank ℚ E) / ((n - 1 : ℕ) : ℝ)) := by
      have hdh_half : D / 2 ≤ (d h : ℝ) * Real.log (Q h) := by
        have h0 : D / 2 ≤ (1 - η_D) * D := by
          have : (1 / 2 : ℝ) ≤ 1 - η_D := by linarith
          calc D / 2 = (1 / 2) * D := by ring
            _ ≤ (1 - η_D) * D := mul_le_mul_of_nonneg_right this hD_pos.le
        exact h0.trans (hd_log_lower h)
      calc δ₀ / (2 * ((n - 1 : ℕ) : ℝ)) * D
          = (δ₀ / ((n - 1 : ℕ) : ℝ)) * (D / 2) := by ring
        _ ≤ (δ₀ / ((n - 1 : ℕ) : ℝ)) * ((d h : ℝ) * Real.log (Q h)) :=
            mul_le_mul_of_nonneg_left hdh_half (by positivity)
        _ = (d h : ℝ) * ((δ₀ * Real.log (Q h)) / ((n - 1 : ℕ) : ℝ)) := by ring
        _ ≤ (d h : ℝ) * ((Height.logHeight (M_hyp h) / Module.finrank ℚ E) / ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hM_ht h) hn1_pos.le) (Nat.cast_nonneg _)
    exact hLHS.trans hRHS
  have hθ_gt : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) < (m : ℝ) * ε_g := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have := mul_lt_mul_of_pos_left hσ_roth hm_pos
    linarith
  obtain ⟨I, hI_ord, hI_ne⟩ := exists_hasseDeriv_blockLinearForm_ne_zero hn hd_pos hP_ne hP_hom
    hσ0 hσ1 hd_ratio hM_ne hM_span hroth_ht hθ_gt
  -- Step 4: Codimension-one grid nonvanishing yields integer point `z` and jet `J`.
  have hcard_codim : Fintype.card (Fin (n - 1)) + 1 = Fintype.card (Fin n) := by simp; omega
  have hεg_le_n : ε_g ≤ (Fintype.card (Fin n) : ℝ) := by
    rw [Fintype.card_fin]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hI_ord' : ∑ h : Fin m, (∑ l : Fin n, (I (h, l) : ℝ)) / d h <
      (Fintype.card (Fin m) : ℝ) * ε_g := by simpa [Fintype.card_fin] using hI_ord
  obtain ⟨z, J, hz_le, _, hJ_ord, hγ_ne⟩ :=
    hP_hom.exists_int_eval_hasseDeriv_ne_zero_of_codim_one hcard_codim hd_pos hεg hεg_le_n
      hb_ne hI_ord' hI_ne
  exact not_exists_lacunary_hyperplanes_radical_pf hn hs' hm hCc hδ₀ hδ₀1 hδs hεg hεg_le hβ_small
    hηD_pos hηD_Cc hD_pos hD_ge3 S A L c M hM hA_li hA_one hA_ht hL_in hL_out hc_out hc_sum hc_abs Q
    hQ_pos hQ_log_pos hQ0_pf d hd_pos hd_log_upper hd_log_lower hSd_le P hP_ne hP_hom hP_van hP_ht
    b ε hε_fin hε_one hε_prod hb_loc z J hz_le hJ_ord hγ_ne

/-- **No `m` lacunary high-height hyperplanes with small twisted-height generators**
(Evertse 1996, §7–8 / Bombieri–Gubler §7.5).
Given `n ≥ 2`, `s : ℕ`, `C_c ≥ 1`, and `δ₀ > 0`, there exist constants `m ≥ 1`, `0 < σ ≤ 1 / 2`,
`C_Q ≥ 1`, and `E_M ≥ 0` depending ONLY on `(n, s, C_c, δ₀)` — completely independent of the
number field `K` and of the place-set cardinality `S.card` — such that for any number field `K`,
any finite set `S : Finset (Place K)` where `L v` takes values in at most `s` normalized invertible
matrices `A u` of absolute row height `≤ M` (and `L v = coordForms` outside `S`), and any zero-sum
weights `c` supported on `S` with `∑ |c| ≤ C_c`, there do NOT exist `m` lacunary scales `Q h`
(`Q 0 ≥ C_Q * M ^ E_M`, `log (Q (h + 1)) ≥ (2 / σ) * log (Q h)`) with hyperplanes `ker (M_hyp h)`
of absolute logarithmic height `≥ δ₀ * log (Q h)` each spanned by vectors `b h a` of twisted height
`≤ (Q h) ^ (-δ₀)`. -/
theorem not_exists_lacunary_hyperplanes_small_twistedHeight.{u}
    {n s : ℕ} (hn : 2 ≤ n) {C_c δ₀ : ℝ} (hCc : 1 ≤ C_c) (hδ₀ : 0 < δ₀) :
    ∃ (m : ℕ) (σ C_Q E_M : ℝ) (hm : 1 ≤ m), 0 < σ ∧ σ ≤ 1 / 2 ∧ 1 ≤ C_Q ∧ 0 ≤ E_M ∧
      ∀ (K : Type u) [Field K] [NumberField K]
        (S : Finset (Place K)) {s' : ℕ} (_ : s' ≤ s)
        (A : Fin s' → Fin n → Fin n → K)
        (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
        (M : ℝ), 1 ≤ M →
        (∀ u, LinearIndependent K (A u)) →
        (∀ u i, ∃ j, A u i j = 1) →
        (∀ u i, Height.mulHeight (A u i) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤ M) →
        (∀ v ∈ S, ∃ u : Fin s', L v = A u) →
        (∀ v ∉ S, L v = coordForms K n v) →
        (∀ v ∉ S, c v = 0) →
        (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
        (∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c) →
        ∀ (Q : Fin m → ℝ),
          (∀ h, 0 < Q h) →
          C_Q * M ^ E_M ≤ Q ⟨0, hm⟩ →
          (∀ h h' : Fin m, (h' : ℕ) = h + 1 → (2 / σ) * Real.log (Q h) ≤ Real.log (Q h')) →
          ∀ (M_hyp : Fin m → Fin n → K), (∀ h, M_hyp h ≠ 0) →
          ∀ (b : Fin m → Fin (n - 1) → Fin n → K),
            (∀ h a, ∑ l, M_hyp h l * b h a l = 0) →
            (∀ h (x : Fin n → K), (∑ l, M_hyp h l * x l = 0) →
              ∃ a : Fin (n - 1) → K, ∀ l, x l = ∑ j, a j * b h j l) →
            (∀ h, δ₀ * Real.log (Q h) ≤ Height.logHeight (M_hyp h) / Module.finrank ℚ K) →
            (∀ h a, b h a ≠ 0 ∧ twistedHeight L c (Q h) (b h a) ≤ (Q h) ^ (-δ₀)) →
            False := by
  classical
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀ zero_lt_one
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  let δ_s : ℝ := δ / (16 * C_c * n)
  let ε_g : ℝ := δ / (32 * C_c * n)
  have hδs_pos : 0 < δ_s := by dsimp [δ_s]; positivity
  have hεg_pos : 0 < ε_g := by dsimp [ε_g]; positivity
  have hεg_le : ε_g ≤ 1 / 8 := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [ε_g]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hβ_small : (n : ℝ) * (δ_s + 2 * ε_g) * C_c ≤ δ / 8 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hCc0 : C_c ≠ 0 := by linarith
    have heq : (n : ℝ) * (δ_s + 2 * ε_g) * C_c = δ / 8 := by
      dsimp [δ_s, ε_g]; field_simp; ring
    exact le_of_eq heq
  let m : ℕ := ⌈2 * ((s : ℝ) + 1) * n / δ_s ^ 2⌉₊ + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_large : 2 * ((s : ℝ) + 1) * n < (m : ℝ) * δ_s ^ 2 := by
    have h1 : 2 * ((s : ℝ) + 1) * n / δ_s ^ 2 < (m : ℝ) := by
      dsimp [m]; push_cast; linarith [Nat.le_ceil (2 * ((s : ℝ) + 1) * n / δ_s ^ 2)]
    exact (div_lt_iff₀ (sq_pos_of_pos hδs_pos)).mp h1
  let σ : ℝ := min (1 / 2) ((ε_g / 4) ^ (2 ^ (m - 1)))
  have hσ0 : 0 < σ := lt_min (by norm_num) (pow_pos (by positivity) _)
  have hσ1 : σ ≤ 1 / 2 := min_le_left _ _
  have hσ_roth : 2 * σ ^ ((1 : ℝ) / 2 ^ (m - 1)) < ε_g := by
    have h1 : σ ^ ((1 : ℝ) / 2 ^ (m - 1)) ≤
        ((ε_g / 4) ^ (2 ^ (m - 1))) ^ ((1 : ℝ) / 2 ^ (m - 1)) :=
      Real.rpow_le_rpow hσ0.le (min_le_right _ _) (by positivity)
    have h2 : ((ε_g / 4) ^ (2 ^ (m - 1))) ^ ((1 : ℝ) / 2 ^ (m - 1)) = ε_g / 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / 2 ^ (m - 1)) = 1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_one]
    linarith
  let A_roth : ℝ := (4 * ((n - 1 : ℕ) : ℝ) * m / (σ * δ)) *
    (4 + (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ))
  let E_roth : ℝ := (4 * ((n - 1 : ℕ) : ℝ) * m / (σ * δ)) * n
  let A_pf : ℝ := (16 / δ) *
    (((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
      ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ))
  let E_pf : ℝ := (16 / δ) * (((2 * s + 1 : ℕ) : ℝ) * n)
  let C_Q : ℝ := Real.exp (max 1 (max A_roth A_pf))
  let E_M : ℝ := max E_roth E_pf
  have hCQ1 : 1 ≤ C_Q := Real.one_le_exp (le_trans zero_le_one (le_max_left _ _))
  have hEM0 : 0 ≤ E_M := le_trans (by dsimp [E_pf]; positivity) (le_max_right _ _)
  refine ⟨m, σ, C_Q, E_M, hm, hσ0, hσ1, hCQ1, hEM0, ?_⟩
  intro K _ _ S s' hs' A L c M hM hA_li hA_one hA_ht hL_in hL_out hc_out hc_sum hc_abs
    Q hQ_pos hQ0_min hQ_lac M_hyp hM_ne b hb_ker hM_span hM_ht hb_small
  have hlog_Q0_ge : max 1 (max A_roth A_pf) + E_M * Real.log M ≤ Real.log (Q ⟨0, hm⟩) := by
    have hCQ_pos : 0 < C_Q := lt_of_lt_of_le zero_lt_one hCQ1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have h1 := Real.log_le_log (mul_pos hCQ_pos (Real.rpow_pos_of_pos hM_pos E_M)) hQ0_min
    rw [Real.log_mul hCQ_pos.ne' (Real.rpow_pos_of_pos hM_pos E_M).ne',
      Real.log_exp, Real.log_rpow hM_pos] at h1
    exact h1
  have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM
  have hQ0_log1 : 1 ≤ Real.log (Q ⟨0, hm⟩) := by
    have : 1 ≤ max 1 (max A_roth A_pf) := le_max_left _ _
    have : 0 ≤ E_M * Real.log M := mul_nonneg hEM0 hlogM_nn
    linarith
  have hQ0_roth :
      (4 * ((n - 1 : ℕ) : ℝ) * m / (σ * δ)) *
        (4 + (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) ≤ Real.log (Q ⟨0, hm⟩) := by
    have h1 : A_roth ≤ max 1 (max A_roth A_pf) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right (le_max_left E_roth E_pf) hlogM_nn
    have heq : (4 * ((n - 1 : ℕ) : ℝ) * m / (σ * δ)) *
        (4 + (n : ℝ) * Real.log 2 / 2 + Real.log n + Real.log (n.factorial : ℝ) +
          (n : ℝ) * Real.log M) = A_roth + E_roth * Real.log M := by
      dsimp [A_roth, E_roth]; ring
    linarith
  have hQ0_pf :
      (16 / δ) *
        (((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
          ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s + 1 : ℕ) : ℝ) * n * Real.log M) ≤ Real.log (Q ⟨0, hm⟩) := by
    have h1 : A_pf ≤ max 1 (max A_roth A_pf) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 := mul_le_mul_of_nonneg_right (le_max_right E_roth E_pf) hlogM_nn
    have heq : (16 / δ) *
        (((3 * n + 2 : ℕ) : ℝ) * Real.log 2 + 4 * Real.log n + Real.log (1 / ε_g) +
          ((2 * s + 1 : ℕ) : ℝ) * Real.log (n.factorial : ℝ) +
          ((2 * s + 1 : ℕ) : ℝ) * n * Real.log M) = A_pf + E_pf * Real.log M := by
      dsimp [A_pf, E_pf]; ring
    linarith
  have hcf_li (v : Place K) : LinearIndependent K (coordForms K n v) := by
    have heq : coordForms K n v = ⇑(Pi.basisFun K (Fin n)) := by
      ext i j; simp [coordForms_apply]
    rw [heq]; exact (Pi.basisFun K (Fin n)).linearIndependent
  have hL_li (v : Place K) : LinearIndependent K (L v) := by
    by_cases hv : v ∈ S
    · obtain ⟨u, hu⟩ := hL_in v hv; rw [hu]; exact hA_li u
    · rw [hL_out v hv]; exact hcf_li v
  obtain ⟨E, _, _, _, α, ε, hα_ne, hε_fin, hε_one, hε_prod, hrad⟩ :=
    exists_radical_scaling_vecs (K := K) (ι := Fin m × Fin (n - 1)) S
      (fun _ ↦ L) (fun _ ↦ c) (fun p ↦ Q p.1) (fun p ↦ b p.1 p.2)
      (fun _ v ↦ hL_li v) (fun _ v hv ↦ hL_out v hv) (fun _ v hv ↦ hc_out v hv)
      (fun p ↦ hQ_pos p.1) (fun p ↦ (hb_small p.1 p.2).1) zero_lt_one
  have hε_prod2 : ∏ᶠ w : Place E, ε w ≤ 2 := by linarith
  let S_E : Finset (Place E) := liftPlaces K S
  let A_E : Fin s' → Fin n → Fin n → E := fun u i ↦ liftVec K E (A u i)
  let L_E : Place E → Fin n → Fin n → E := liftForms K E L
  let c_E : Place E → Fin n → ℝ := liftWeights K E c
  let M_E : Fin m → Fin n → E := fun h ↦ liftVec K E (M_hyp h)
  let b_E : Fin m → Fin (n - 1) → Fin n → E := fun h a ↦ α (h, a) • liftVec K E (b h a)
  have hlift_absH (x : Fin n → K) (hx : x ≠ 0) :
      Height.mulHeight (liftVec K E x) ^ ((1 : ℝ) / Module.finrank ℚ E) =
        Height.mulHeight x ^ ((1 : ℝ) / Module.finrank ℚ K) := by
    rw [← twistedHeight_coordForms_zero (Q := 1)
        (liftVec_eq_zero_iff (K := K) (E := E) x |>.not.mpr hx),
      ← twistedHeight_coordForms_zero (Q := 1) hx]
    have hcf : liftForms K E (coordForms K n) = coordForms E n := by
      ext w i j; simp [liftForms_apply, coordForms_apply, Pi.single_apply, apply_ite]
    have hc0 : liftWeights K E (0 : Place K → Fin n → ℝ) = 0 := by
      ext w i; simp [liftWeights_apply]
    rw [← hcf, ← hc0]
    exact twistedHeight_lift (K := K) (E := E) (S := ∅) (L := coordForms K n) (c := 0) (Q := 1)
      hcf_li (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) zero_lt_one x
  have hlift_absLogH (x : Fin n → K) (hx : x ≠ 0) :
      Height.logHeight (liftVec K E x) / Module.finrank ℚ E =
        Height.logHeight x / Module.finrank ℚ K := by
    have h := congrArg Real.log (hlift_absH x hx)
    simpa [Real.log_rpow (Height.mulHeight_pos _), ← Height.logHeight_eq_log_mulHeight,
      inv_mul_eq_div] using h
  have hAE_li (u : Fin s') : LinearIndependent E (A_E u) := by
    have hli := liftForms_linearIndependent (K := K) (E := E) (L := fun _ ↦ A u) (fun _ ↦ hA_li u)
    have hv : Place E := Sum.inr (Classical.arbitrary (InfinitePlace E))
    have heq : A_E u = liftForms K E (fun _ ↦ A u) hv := by
      ext i j; simp [A_E, liftForms_apply, liftVec_apply]
    rw [heq]; exact hli hv
  have hAE_one (u : Fin s') (i : Fin n) : ∃ j, A_E u i j = 1 :=
    let ⟨j, hj⟩ := hA_one u i; ⟨j, by simp [A_E, liftVec_apply, hj]⟩
  have hAE_ht (u : Fin s') (i : Fin n) :
      Height.mulHeight (A_E u i) ^ ((1 : ℝ) / Module.finrank ℚ E) ≤ M := by
    have hne : A u i ≠ 0 := fun h0 ↦
      let ⟨j, hj⟩ := hA_one u i; one_ne_zero (hj.symm.trans (congrFun h0 j))
    rw [hlift_absH (A u i) hne]; exact hA_ht u i
  have hLE_in (w : Place E) (hw : w ∈ S_E) : ∃ u : Fin s', L_E w = A_E u :=
    let ⟨u, hu⟩ := hL_in (placeDown K w) (mem_liftPlaces.mp hw)
    ⟨u, by ext i j; simp [L_E, A_E, liftForms_apply, liftVec_apply, hu]⟩
  have hLE_out (w : Place E) (hw : w ∉ S_E) : L_E w = coordForms E n w := liftForms_out hL_out hw
  have hcE_out (w : Place E) (hw : w ∉ S_E) : c_E w = 0 := liftWeights_out hc_out hw
  have hcE_sum : ∑ w ∈ S_E, ∑ i : Fin n, c_E w i = 0 := by rw [sum_liftWeights_eq S c, hc_sum]
  have hcE_abs : ∑ w ∈ S_E, ∑ i : Fin n, |c_E w i| ≤ C_c := by
    have habs_eq (w : Place E) (i : Fin n) :
        |c_E w i| = liftWeights K E (fun v j ↦ |c v j|) w i := by
      simp [c_E, liftWeights_apply, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (localDeg K w : ℝ) / Module.finrank K E by positivity)]
    simpa [S_E, habs_eq, sum_liftWeights_eq S (fun v j ↦ |c v j|)] using hc_abs
  have hME_ne (h : Fin m) : M_E h ≠ 0 :=
    (liftVec_eq_zero_iff (K := K) (E := E) (M_hyp h)).not.mpr (hM_ne h)
  have hME_span (h : Fin m) (x : Fin n → E) (hx : ∑ l, M_E h l * x l = 0) :
      ∃ a : Fin (n - 1) → E, ∀ l, x l = ∑ j, a j * b_E h j l := by
    let WK : Submodule K (Fin n → K) := LinearMap.ker (dotForm (M_hyp h))
    let WE : Submodule E (Fin n → E) := LinearMap.ker (dotForm (M_E h))
    have hker_rank : ∀ {F : Type u} [Field F] (v : Fin n → F), v ≠ 0 →
        Module.finrank F (LinearMap.ker (dotForm v)) = n - 1 := fun {F} _ v hv ↦ by
      have hsurj : LinearMap.range (dotForm v) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro r; obtain ⟨l₀, hl₀⟩ := Function.ne_iff.mp hv
        exact ⟨(r * (v l₀)⁻¹) • Pi.single l₀ 1, by
          simp [dotForm_apply, dotProduct_single, inv_mul_cancel_right₀ hl₀]⟩
      have hrt := LinearMap.finrank_range_add_finrank_ker (dotForm v)
      rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt; omega
    let bW : Fin (n - 1) → WK := fun j ↦
      ⟨b h j, LinearMap.mem_ker.mpr (by rw [dotForm_apply]; exact hb_ker h j)⟩
    have hbW_span : Submodule.span K (Set.range bW) = ⊤ := by
      rw [Submodule.eq_top_iff']; intro ⟨y, hy⟩
      obtain ⟨cK, hcK⟩ :=
        hM_span h y (by simpa [WK, LinearMap.mem_ker, dotForm_apply, dotProduct] using hy)
      have hy_eq : (⟨y, hy⟩ : WK) = ∑ j : Fin (n - 1), cK j • bW j := by
        ext l; simpa [bW] using hcK l
      rw [hy_eq]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hbW_li : LinearIndependent K bW := linearIndependent_of_top_le_span_of_card_eq_finrank
      hbW_span.ge (by rw [Fintype.card_fin, hker_rank (M_hyp h) (hM_ne h)])
    let basK : Module.Basis (Fin (n - 1)) K WK := Module.Basis.mk hbW_li hbW_span.ge
    let basE := liftBasis (K := K) (E := E) basK
    have hbj (j : Fin (n - 1)) : (basE j : Fin n → E) = liftVec K E (b h j) := by
      rw [liftBasis_coe]; simp [basK, bW]
    have hlift_le_WE : liftSubmodule K E WK ≤ WE := fun y hy ↦ by
      have h1 := congrArg (fun v : liftSubmodule K E WK ↦ (v : Fin n → E))
        (basE.sum_repr ⟨y, hy⟩).symm
      rw [Submodule.coe_sum] at h1; dsimp only at h1; rw [h1]
      refine Submodule.sum_mem _ fun j _ ↦ by
        rw [Submodule.coe_smul_of_tower]
        refine Submodule.smul_mem _ _ (LinearMap.mem_ker.mpr ?_)
        rw [hbj j, dotForm_apply, show M_E h = liftVec K E (M_hyp h) from rfl, liftVec_dotProduct]
        exact (map_eq_zero (algebraMap K E)).mpr (hb_ker h j)
    have hlift_eq_WE : liftSubmodule K E WK = WE := Submodule.eq_of_le_of_finrank_eq hlift_le_WE
      (by rw [finrank_liftSubmodule, hker_rank (M_hyp h) (hM_ne h), hker_rank (M_E h) (hME_ne h)])
    have hx_mem : x ∈ liftSubmodule K E WK :=
      hlift_eq_WE.symm ▸ LinearMap.mem_ker.mpr (by rw [dotForm_apply]; exact hx)
    refine ⟨fun j ↦ basE.repr ⟨x, hx_mem⟩ j * (α (h, j))⁻¹, fun l ↦ ?_⟩
    have hx_eq := congrArg (fun v : liftSubmodule K E WK ↦ (v : Fin n → E) l)
      (basE.sum_repr ⟨x, hx_mem⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hx_eq
    rw [hx_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbj j]; simp only [b_E, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← mul_assoc ((α (h, j))⁻¹), inv_mul_cancel₀ (hα_ne (h, j)), one_mul]
  have hbE_ne (h : Fin m) : ∃ a, b_E h a ≠ 0 :=
    ⟨⟨0, by omega⟩, smul_ne_zero (hα_ne (h, ⟨0, by omega⟩))
      ((liftVec_eq_zero_iff (K := K) (E := E) _).not.mpr (hb_small h ⟨0, by omega⟩).1)⟩
  have hQ_log_pos_K : ∀ k (hk : k < m), 0 < Real.log (Q ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => exact fun _ ↦ lt_of_lt_of_le zero_lt_one hQ0_log1
    | succ k ih =>
      intro hk
      have := hQ_lac ⟨k, by omega⟩ ⟨k + 1, hk⟩ rfl
      linarith [mul_pos (div_pos (by norm_num : (0 : ℝ) < 2) hσ0) (ih (by omega))]
  have hME_ht (h : Fin m) : δ * Real.log (Q h) ≤ Height.logHeight (M_E h) / Module.finrank ℚ E :=
    hlift_absLogH (M_hyp h) (hM_ne h) ▸
      (mul_le_mul_of_nonneg_right hδ_le0 (hQ_log_pos_K h.1 h.2).le).trans (hM_ht h)
  have hbE_loc (h : Fin m) (a : Fin (n - 1)) (w : Place E) :
      twistedLocalHeight L_E c_E (Q h) w (b_E h a) ≤
        ε w * placeArchFactor ((Q h) ^ (-δ)) w := by
    refine (hrad (h, a) w).2.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (hε_one w))
    have hQge1 : 1 ≤ Q h := le_of_lt ((Real.log_pos_iff (hQ_pos h).le).mp (hQ_log_pos_K h.1 h.2))
    refine placeArchFactor_mono (twistedHeight_nonneg (hQ_pos h).le _) ?_ w
    exact (hb_small h a).2.trans (Real.rpow_le_rpow_of_exponent_le hQge1 (by linarith))
  exact not_exists_lacunary_hyperplanes_radical hn hs' hm hCc hδ_pos hδ_le1 hδs_pos hεg_pos
    hεg_le hβ_small hm_large hσ0 hσ1 hσ_roth S_E A_E L_E c_E M hM hAE_li hAE_one hAE_ht hLE_in
    hLE_out hcE_out hcE_sum hcE_abs Q hQ_pos hQ0_log1 hQ0_roth hQ0_pf hQ_lac M_E hME_ne b_E
    hME_span hbE_ne hME_ht ε hε_fin hε_one hε_prod2 hbE_loc

end NumberField

end

module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BroadNarrowStep
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidInterp

/-!
# Bourgain–Guth Bootstrap, Dimension Induction, and Bourgain–Demeter Decoupling

This module completes the proof of the Bourgain–Demeter `ℓ²` paraboloid decoupling theorem under
standard Lean axioms by closing the single-step broad–narrow recursion
(`optParaboloidDec_topScale_le`) via:

1. **Dyadic exponent evaluation** (`sum_inv_two_pow_add_last`, `broad_dyadic_product_eq`).
2. **Quantitative bootstrap** (`optParaboloidDec_poly_bound_of_narrow`): choosing `K₀ ≥ 3` and
   `s ≥ 1` explicitly so that the broad, narrow, and insignificant factors are each `≤ 1 / 3`,
   then closing by strong induction on `N ≥ 1`.
3. **Dimension induction** (`bourgainDemeter_critical_all_dim`): base case `d = 1` from
   `narrowSlabDecoupling_one`, inductive step `d' + 1 → d' + 2` from complex interpolation
   (`hasLpDecoupling_paraboloidCap_interp`) and `narrowSlabDecoupling_succ`.
4. **Full range `2 ≤ p ≤ 2(d + 2) / d`** (`bourgainDemeter_paraboloid_decoupling_proved`) via
   complex interpolation down from `paraboloidCritENNReal d`.

## Main declarations

* `MeasureTheory.optParaboloidDec_poly_bound_of_narrow`.
* `MeasureTheory.bourgainDemeter_critical_all_dim`.
* `MeasureTheory.bourgainDemeter_paraboloid_decoupling_proved`.
-/

open scoped BigOperators ENNReal NNReal FourierTransform InnerProductSpace
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

section BootstrapAndInduction

/-- Dyadic weight identity `∑_{k < s} 1 / 2^{k+1} + 1 / 2^s = 1`. -/
lemma sum_inv_two_pow_add_last (s : ℕ) :
    (∑ k : Fin s, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) + 1 / (2 : ℝ) ^ s = 1 := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlast : (1 : ℝ) / (2 : ℝ) ^ (s + 1) + 1 / (2 : ℝ) ^ (s + 1) = 1 / (2 : ℝ) ^ s := by
      rw [pow_succ]; ring
    linarith

/-- Product evaluation for the Bourgain–Demeter dyadic scale exponents:
`∏_{k < s} (C * (N' / K^{2^k})^β)^{1/2^{k+1}} * (C * m^β)^{1/2^s}
  = C * N'^β * K^{-(s * β / 2 + β)}` when `N' = K^{2^s} * m`. -/
lemma broad_dyadic_product_eq {K s m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) {C : ℝ≥0∞} {β : ℝ} :
    let N' := topScale K s m
    (∏ k : Fin s,
        (C * ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β)) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
      (C * ENNReal.ofReal ((m : ℝ) ^ β)) ^ (1 / (2 : ℝ) ^ s) =
      C * ENNReal.ofReal ((N' : ℝ) ^ β) *
        ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β))) := by
  dsimp only
  let N' : ℕ := topScale K s m
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hN'pos : (0 : ℝ) < N' := Nat.cast_pos.2 (topScale_pos hK s hm)
  have hrem_eq : ∀ k : Fin s,
      (remScale K s m k.1 : ℝ) = (N' : ℝ) * ((K : ℝ) ^ (2 ^ k.1))⁻¹ := fun k ↦ by
    have hmul : scaleL K k.1 * remScale K s m k.1 = N' :=
      scaleL_mul_remScale (Nat.le_of_lt k.2)
    have hcast : ((scaleL K k.1 : ℕ) : ℝ) * (remScale K s m k.1 : ℝ) = (N' : ℝ) := by
      exact_mod_cast hmul
    have hL : ((scaleL K k.1 : ℕ) : ℝ) = (K : ℝ) ^ (2 ^ k.1) := by
      simp [scaleL_eq]
    rw [hL] at hcast
    have hpow_ne : (K : ℝ) ^ (2 ^ k.1) ≠ 0 := pow_ne_zero _ hKpos.ne'
    field_simp [hpow_ne]
    linarith
  have hm_eq : (m : ℝ) = (N' : ℝ) * ((K : ℝ) ^ (2 ^ s))⁻¹ := by
    have hcast : (N' : ℝ) = (K : ℝ) ^ (2 ^ s) * (m : ℝ) := by
      have hnat : N' = K ^ (2 ^ s) * m := rfl
      exact_mod_cast hnat
    have hpow_ne : (K : ℝ) ^ (2 ^ s) ≠ 0 := pow_ne_zero _ hKpos.ne'
    field_simp [hpow_ne]
    linarith
  have hsplit_C :
      (∏ k : Fin s,
          (C * ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β)) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        (C * ENNReal.ofReal ((m : ℝ) ^ β)) ^ (1 / (2 : ℝ) ^ s) =
      C * ((∏ k : Fin s,
          ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
        ENNReal.ofReal ((m : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ s)) := by
    have h1 : ∀ k : Fin s,
        (C * ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β)) ^ (1 / (2 : ℝ) ^ (k.1 + 1)) =
        C ^ (1 / (2 : ℝ) ^ (k.1 + 1)) *
          ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ (k.1 + 1)) :=
      fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    simp_rw [h1]
    rw [Finset.prod_mul_distrib, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hCprod : (∏ k : Fin s, C ^ (1 / (2 : ℝ) ^ (k.1 + 1))) * C ^ (1 / (2 : ℝ) ^ s) = C := by
      have hprod_rpow : ∀ t : Finset (Fin s),
          ∏ k ∈ t, C ^ (1 / (2 : ℝ) ^ (k.1 + 1)) =
            C ^ (∑ k ∈ t, (1 : ℝ) / (2 : ℝ) ^ (k.1 + 1)) := fun t ↦ by
        induction t using Finset.induction with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            ENNReal.rpow_add_of_nonneg _ _ (by positivity)
              (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      rw [hprod_rpow Finset.univ,
        ← ENNReal.rpow_add_of_nonneg _ _ (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity),
        sum_inv_two_pow_add_last s, ENNReal.rpow_one]
    calc (∏ k : Fin s, C ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
            (∏ k : Fin s,
              ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
            (C ^ (1 / (2 : ℝ) ^ s) * ENNReal.ofReal ((m : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ s))
        = ((∏ k : Fin s, C ^ (1 / (2 : ℝ) ^ (k.1 + 1))) * C ^ (1 / (2 : ℝ) ^ s)) *
            ((∏ k : Fin s,
              ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
              ENNReal.ofReal ((m : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ s)) := by ring
      _ = C * _ := by rw [hCprod]
  rw [hsplit_C, mul_assoc]
  congr 1
  have hterm_k : ∀ k : Fin s,
      ENNReal.ofReal ((remScale K s m k.1 : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ (k.1 + 1)) =
        ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ (k.1 + 1)))) *
          ENNReal.ofReal ((K : ℝ) ^ (-(β / 2))) := fun k ↦ by
    have hrpos : (0 : ℝ) < remScale K s m k.1 := Nat.cast_pos.2 (remScale_pos hK s hm k.1)
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hrpos β),
      ← Real.rpow_mul hrpos.le, hrem_eq k,
      Real.mul_rpow hN'pos.le (inv_nonneg.2 (pow_pos hKpos _).le),
      ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _)]
    congr 2
    rw [Real.inv_rpow (pow_pos hKpos _).le, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le,
      ← Real.rpow_neg hKpos.le]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
  have hterm_m :
      ENNReal.ofReal ((m : ℝ) ^ β) ^ (1 / (2 : ℝ) ^ s) =
        ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ s))) *
          ENNReal.ofReal ((K : ℝ) ^ (-β)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hmpos β),
      ← Real.rpow_mul hmpos.le, hm_eq,
      Real.mul_rpow hN'pos.le (inv_nonneg.2 (pow_pos hKpos _).le),
      ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _)]
    congr 2
    rw [Real.inv_rpow (pow_pos hKpos _).le, ← Real.rpow_natCast, ← Real.rpow_mul hKpos.le,
      ← Real.rpow_neg hKpos.le]
    congr 1
    push_cast
    field_simp
  simp_rw [hterm_k]
  rw [Finset.prod_mul_distrib, hterm_m]
  have hNprod : (∏ k : Fin s, ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ (k.1 + 1))))) *
      ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ s))) = ENNReal.ofReal ((N' : ℝ) ^ β) := by
    have hprod_ofReal : ∀ t : Finset (Fin s),
        ∏ k ∈ t, ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ (k.1 + 1)))) =
          ENNReal.ofReal ((N' : ℝ) ^ (∑ k ∈ t, β * (1 / (2 : ℝ) ^ (k.1 + 1)))) := fun t ↦ by
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _), ← Real.rpow_add hN'pos]
    rw [hprod_ofReal Finset.univ, ← ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _),
      ← Real.rpow_add hN'pos, ← Finset.mul_sum, ← mul_add, sum_inv_two_pow_add_last s, mul_one]
  have hKprod : (∏ _k : Fin s, ENNReal.ofReal ((K : ℝ) ^ (-(β / 2)))) *
      ENNReal.ofReal ((K : ℝ) ^ (-β)) = ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (Real.rpow_nonneg hKpos.le _), ← Real.rpow_natCast,
      ← Real.rpow_mul hKpos.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hKpos.le _),
      ← Real.rpow_add hKpos]
    congr 2; ring
  calc (∏ k : Fin s, ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ (k.1 + 1))))) *
          (∏ _k : Fin s, ENNReal.ofReal ((K : ℝ) ^ (-(β / 2)))) *
          (ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ s))) *
            ENNReal.ofReal ((K : ℝ) ^ (-β)))
      = ((∏ k : Fin s, ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ (k.1 + 1))))) *
            ENNReal.ofReal ((N' : ℝ) ^ (β * (1 / (2 : ℝ) ^ s)))) *
          ((∏ _k : Fin s, ENNReal.ofReal ((K : ℝ) ^ (-(β / 2)))) *
            ENNReal.ofReal ((K : ℝ) ^ (-β))) := by ring
    _ = ENNReal.ofReal ((N' : ℝ) ^ β) * ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β))) := by
        rw [hNprod, hKprod]

/-- **Quantitative Bourgain–Guth bootstrap**: given a narrow-slab decoupling bound with growth
`C_nar * K₀^{β / 2}` for all `K₀ ≥ 3` (at weight exponent `E = d + 2`), the critical paraboloid
decoupling constant satisfies `optParaboloidDec d N ≤ C * N^β` for all `N ≥ 1`. -/
theorem optParaboloidDec_poly_bound_of_narrow {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β)
    {C_nar : ℝ≥0}
    (hnar_all : ∀ K₀ : ℕ, 3 ≤ K₀ →
      ∃ D_nar : ℝ≥0∞,
        D_nar ≤ (C_nar : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) ∧
        ∀ (x₀ n : EuclideanSpace ℝ (Fin d)),
          (∀ i, 0 ≤ x₀ i ∧ x₀ i ≤ 1) → ‖n‖ = 1 →
          ∀ (T : Finset (Fin d → Fin K₀)),
            (∀ τ ∈ T, |⟪WithLp.toLp 2 (gridCapCenter τ) - x₀, n⟫_ℝ| ≤
              (1 + Real.sqrt (d : ℝ)) * (K₀ : ℝ)⁻¹) →
          ∀ (c : EuclideanSpace ℝ (Fin (d + 1))),
            HasLpDecoupling T (fun τ ↦ fourierSupportedIn (paraboloidCap d K₀ τ))
              2 (paraboloidCritENNReal d) D_nar
              (polyMeasure ((d : ℝ) + 2) c (broadScale d K₀ : ℝ))) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      optParaboloidDec d N ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β) := by
  let E : ℝ := (d : ℝ) + 2
  have hE : ((d + 1 : ℕ) : ℝ) < E := by simp only [E]; push_cast; linarith
  let pc : ℝ := paraboloidCritReal d
  have hpc2 : 2 < pc := paraboloidCritReal_gt_two hd
  have hpc0 : 0 < pc := zero_lt_two.trans hpc2
  let B2 : ℝ := (2 : ℝ) ^ β
  have hB2_pos : 0 < B2 := Real.rpow_pos_of_pos zero_lt_two β
  -- Step 1: Choose `K₀ ≥ 3` large enough to make both narrow and insignificant factors `≤ 1 / 3`
  have hW_ne : narrowWeightConst d E ≠ ∞ := narrowWeightConst_ne_top hd hE
  let W_r : ℝ := (narrowWeightConst d E).toReal
  have hW_nn : 0 ≤ W_r := ENNReal.toReal_nonneg
  let M_K0 : ℝ := 2 * W_r * (C_nar : ℝ) * B2 + 2 * B2 + 1
  have hM_K0_pos : 0 < M_K0 := by positivity
  obtain ⟨K₀, hK₀_ge3, hK₀_small⟩ :
      ∃ K₀ : ℕ, 3 ≤ K₀ ∧ M_K0 * (K₀ : ℝ) ^ (-(β / 2)) ≤ 1 / 3 := by
    refine ⟨max 3 (Nat.ceil ((3 * M_K0) ^ (1 / (β / 2))) + 1), le_max_left 3 _, ?_⟩
    set K₀' : ℕ := max 3 (Nat.ceil ((3 * M_K0) ^ (1 / (β / 2))) + 1)
    have hK₀'pos : (0 : ℝ) < K₀' := Nat.cast_pos.2 (by omega)
    have hceil : (3 * M_K0) ^ (1 / (β / 2)) ≤ (K₀' : ℝ) := by
      have h1 : (3 * M_K0) ^ (1 / (β / 2)) ≤ (Nat.ceil ((3 * M_K0) ^ (1 / (β / 2))) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil ((3 * M_K0) ^ (1 / (β / 2))) ≤ K₀' :=
        le_trans (Nat.le_succ _) (le_max_right 3 _)
      exact h1.trans (by exact_mod_cast h2)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hceil
      (by positivity : 0 ≤ β / 2)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : β / 2 ≠ 0),
      Real.rpow_one] at hr
    rw [Real.rpow_neg hK₀'pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hK₀'pos _)]
    linarith
  have hK₀ : 1 ≤ K₀ := by omega
  have hK₀pos : (0 : ℝ) < K₀ := Nat.cast_pos.2 hK₀
  obtain ⟨D_nar, hD_nar_le, hnar⟩ := hnar_all K₀ hK₀_ge3
  -- Step 2: With `K₀` and `K = broadScale d K₀` fixed, choose `s ≥ 1` so broad factor `≤ 1 / 3`
  let K : ℕ := broadScale d K₀
  have hK_ge_sq : K₀ ^ 2 ≤ K := sq_le_broadScale d K₀
  have hK_ge_K₀ : K₀ ≤ K := by nlinarith [hK₀_ge3]
  have hK : 1 ≤ K := broadScale_pos hK₀
  have hK_gt1 : (1 : ℝ) < K := by
    have : 2 ≤ K := by omega
    exact_mod_cast (by omega : 1 < K)
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans hK_gt1
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos hK_gt1
  let ε₁ : ℝ := β * pc / 4
  have hε₁ : 0 < ε₁ := by positivity
  have hBr_ne : broadRecConst d K₀ E ε₁ ≠ ∞ := broadRecConst_ne_top hd hE
  let M_s : ℝ := (broadRecConst d K₀ E ε₁).toReal * B2 + 1
  have hM_s_pos : 0 < M_s := by positivity
  obtain ⟨s, hs, hs_small⟩ :
      ∃ s : ℕ, 1 ≤ s ∧ M_s * (K : ℝ) ^ (-((s : ℝ) * β / 4)) ≤ 1 / 3 := by
    refine ⟨max 1 (Nat.ceil (Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4))) + 1),
      le_max_left 1 _, ?_⟩
    set s' : ℕ := max 1 (Nat.ceil (Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4))) + 1)
    have hs_ge : Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4)) ≤ (s' : ℝ) := by
      have h1 : Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4)) ≤
          (Nat.ceil (Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4))) : ℝ) := Nat.le_ceil _
      have h2 : Nat.ceil (Real.log (3 * M_s) / (Real.log (K : ℝ) * (β / 4))) ≤ s' :=
        le_trans (Nat.le_succ _) (le_max_right 1 _)
      exact h1.trans (by exact_mod_cast h2)
    have hlog_le : Real.log (3 * M_s) ≤ ((s' : ℝ) * β / 4) * Real.log (K : ℝ) := by
      have hmul := (div_le_iff₀ (mul_pos hlogK_pos (by positivity : (0 : ℝ) < β / 4))).1 hs_ge
      linarith
    have hexp_le : 3 * M_s ≤ (K : ℝ) ^ ((s' : ℝ) * β / 4) := by
      rw [Real.rpow_def_of_pos hKpos, mul_comm (Real.log (K : ℝ))]
      calc 3 * M_s = Real.exp (Real.log (3 * M_s)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (((s' : ℝ) * β / 4) * Real.log (K : ℝ)) := Real.exp_le_exp.2 hlog_le
    rw [Real.rpow_neg hKpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hKpos _)]
    linarith
  -- Step 3: Strong induction on `N ≥ 1` with `C = N₀^{d/2} + 1` where `N₀ = K ^ (2 ^ s)`
  let N₀ : ℕ := K ^ (2 ^ s)
  have hN₀_pos : 1 ≤ N₀ := Nat.one_le_pow (2 ^ s) K hK
  obtain ⟨C, hC_ge⟩ : ∃ C : ℝ≥0, ENNReal.ofReal ((N₀ : ℝ) ^ ((d : ℝ) / 2)) ≤ (C : ℝ≥0∞) :=
    ⟨(ENNReal.ofReal ((N₀ : ℝ) ^ ((d : ℝ) / 2))).toNNReal,
      (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).ge⟩
  refine ⟨C, fun N ↦ ?_⟩
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    by_cases hlt : N < N₀
    · have h1 : optParaboloidDec d N ≤ (N : ℝ≥0∞) ^ ((d : ℝ) / 2) := optParaboloidDec_le_trivial hd
      have h2 : (N : ℝ≥0∞) ^ ((d : ℝ) / 2) ≤ (C : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_rpow_of_pos hNpos]
        exact (ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hNpos.le (by exact_mod_cast hlt.le) (by positivity))).trans hC_ge
      have hNβ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) ^ β) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by exact_mod_cast hN) hβ.le)
      calc optParaboloidDec d N ≤ (C : ℝ≥0∞) := h1.trans h2
        _ = (C : ℝ≥0∞) * 1 := (mul_one _).symm
        _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β) := mul_le_mul_right hNβ _
    · push Not at hlt
      let m : ℕ := (N - 1) / N₀ + 1
      have hm1 : 1 ≤ m := Nat.succ_pos _
      let N' : ℕ := topScale K s m
      have hN'_eq : N' = N₀ * m := rfl
      have hN_le_N' : N ≤ N' := by
        have hdm := Nat.div_add_mod (N - 1) N₀
        have hmod := Nat.mod_lt (N - 1) hN₀_pos
        have hlt1 : N - 1 < N₀ * m := by
          dsimp only [m]
          nlinarith
        rw [hN'_eq]; omega
      have hN'_lt_2N : N' < 2 * N := by
        have hle := Nat.mul_div_le (N - 1) N₀
        rw [hN'_eq]
        dsimp only [m]
        rw [mul_add, mul_one]
        omega
      have hN'pos : (0 : ℝ) < N' := Nat.cast_pos.2 (topScale_pos hK s hm1)
      have hN'β_le : ENNReal.ofReal ((N' : ℝ) ^ β) ≤
          ENNReal.ofReal B2 * ENNReal.ofReal ((N : ℝ) ^ β) := by
        rw [← ENNReal.ofReal_mul hB2_pos.le, ← Real.mul_rpow zero_le_two hNpos.le]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow hN'pos.le (by exact_mod_cast hN'_lt_2N.le) hβ.le)
      have hK_mul_rem0 : K * remScale K s m 0 = N' := by
        have h0 := scaleL_mul_remScale (K := K) (s := s) (m := m) (k := 0) (Nat.zero_le s)
        rwa [scaleL_zero] at h0
      have hK_dvd_N' : K ∣ N' := ⟨remScale K s m 0, hK_mul_rem0.symm⟩
      have hK₀_dvd_N' : K₀ ∣ N' := dvd_trans (dvd_broadScale d K₀) hK_dvd_N'
      have hN'_div_K0_lt : N' / K₀ < N := by
        have hmul := Nat.mul_div_cancel' hK₀_dvd_N'
        nlinarith
      have hN'_div_K0_pos : 1 ≤ N' / K₀ :=
        Nat.div_pos (Nat.le_of_dvd (topScale_pos hK s hm1) hK₀_dvd_N') hK₀
      have hN'_div_K_lt : N' / K < N :=
        (Nat.div_le_div_left hK_ge_K₀ hK₀).trans_lt hN'_div_K0_lt
      have hN'_div_K_pos : 1 ≤ N' / K :=
        Nat.div_pos (Nat.le_of_dvd (topScale_pos hK s hm1) hK_dvd_N') hK
      have hrem_lt : ∀ k : Fin s, remScale K s m k.1 < N := fun k ↦ by
        have hmul := scaleL_mul_remScale (K := K) (s := s) (m := m) (k := k.1) (Nat.le_of_lt k.2)
        have hK_le_L : K ≤ scaleL K k.1 := by
          rw [scaleL_eq]
          exact Nat.le_self_pow (Nat.one_le_pow k.1 2 (by omega) |> Nat.ne_of_gt) K
        have hmul_K : K * remScale K s m k.1 ≤ N' := (Nat.mul_le_mul_right _ hK_le_L).trans hmul.le
        have hdivK := Nat.mul_div_cancel' hK_dvd_N'
        have hle : remScale K s m k.1 ≤ N' / K := by nlinarith
        exact hle.trans_lt hN'_div_K_lt
      have hm_lt : m < N := by
        have hK_le_N0 : K ≤ N₀ :=
          Nat.le_self_pow (Nat.one_le_pow s 2 (by omega) |> Nat.ne_of_gt) K
        have hmul_K : K * m ≤ N' := (Nat.mul_le_mul_right m hK_le_N0).trans hN'_eq.symm.le
        have hdivK := Nat.mul_div_cancel' hK_dvd_N'
        have hle : m ≤ N' / K := by nlinarith
        exact hle.trans_lt hN'_div_K_lt
      have hrec := optParaboloidDec_topScale_le hd hK₀ hs hm1 hE hε₁ hnar
      -- (1) Broad term
      have hT1 : broadRecConst d K₀ E ε₁ *
            ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
            (∏ k : Fin s,
              optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
            optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) ≤
          ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by
        have hprod_ih :
            (∏ k : Fin s,
                optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
              optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s) ≤
            (C : ℝ≥0∞) * ENNReal.ofReal ((N' : ℝ) ^ β) *
              ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β))) := by
          rw [← broad_dyadic_product_eq hK hm1 (C := (C : ℝ≥0∞)) (β := β)]
          refine mul_le_mul' (Finset.prod_le_prod fun k _ ↦ ?_) ?_
          · exact ENNReal.rpow_le_rpow
              (ih (remScale K s m k.1) (hrem_lt k) (remScale_pos hK s hm1 k.1)) (by positivity)
          · exact ENNReal.rpow_le_rpow (ih m hm_lt hm1) (by positivity)
        have hKcomb : ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
            ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β))) ≤
            ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 4))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hKpos.le _), ← Real.rpow_add hKpos]
          refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hK_gt1.le ?_)
          have h1 : (s : ℝ) * ε₁ / pc = (s : ℝ) * β / 4 := by
            simp only [ε₁]; field_simp [hpc0.ne']
          linarith
        have hcoef1 : broadRecConst d K₀ E ε₁ * ENNReal.ofReal B2 *
            ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 4))) ≤ ENNReal.ofReal (1 / 3) := by
          rw [← ENNReal.ofReal_toReal hBr_ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (broadRecConst d K₀ E ε₁).toReal * B2 * (K : ℝ) ^ (-((s : ℝ) * β / 4))
              ≤ M_s * (K : ℝ) ^ (-((s : ℝ) * β / 4)) := by
                gcongr; simp only [M_s]; linarith
            _ ≤ 1 / 3 := hs_small
        calc broadRecConst d K₀ E ε₁ *
              ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
              (∏ k : Fin s,
                optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
              optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s)
            = broadRecConst d K₀ E ε₁ * ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
                ((∏ k : Fin s,
                  optParaboloidDec d (remScale K s m k.1) ^ (1 / (2 : ℝ) ^ (k.1 + 1))) *
                  optParaboloidDec d m ^ (1 / (2 : ℝ) ^ s)) := by ring
          _ ≤ broadRecConst d K₀ E ε₁ * ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N' : ℝ) ^ β) *
                  ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β)))) :=
              mul_le_mul_right hprod_ih _
          _ = broadRecConst d K₀ E ε₁ *
                (ENNReal.ofReal ((K : ℝ) ^ ((s : ℝ) * ε₁ / pc)) *
                  ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 2 + β)))) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N' : ℝ) ^ β)) := by ring
          _ ≤ broadRecConst d K₀ E ε₁ * ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 4))) *
                ((C : ℝ≥0∞) * (ENNReal.ofReal B2 * ENNReal.ofReal ((N : ℝ) ^ β))) := by
              gcongr
          _ = (broadRecConst d K₀ E ε₁ * ENNReal.ofReal B2 *
                ENNReal.ofReal ((K : ℝ) ^ (-((s : ℝ) * β / 4)))) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by ring
          _ ≤ ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) :=
              mul_le_mul_left hcoef1 _
      -- (2) Narrow term
      have hT2 : 2 * narrowWeightConst d E * D_nar * optParaboloidDec d (N' / K₀) ≤
          ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by
        have hih2 := ih (N' / K₀) hN'_div_K0_lt hN'_div_K0_pos
        have hdiv_pow : ENNReal.ofReal (((N' / K₀ : ℕ) : ℝ) ^ β) =
            ENNReal.ofReal ((N' : ℝ) ^ β) * ENNReal.ofReal ((K₀ : ℝ) ^ (-β)) := by
          have hcast : ((N' / K₀ : ℕ) : ℝ) = (N' : ℝ) * (K₀ : ℝ)⁻¹ := by
            have hm : (K₀ : ℝ) * ((N' / K₀ : ℕ) : ℝ) = (N' : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hK₀_dvd_N'
            field_simp [hK₀pos.ne']; linarith
          rw [hcast, Real.mul_rpow hN'pos.le (inv_nonneg.2 hK₀pos.le),
            Real.inv_rpow hK₀pos.le, ← Real.rpow_neg hK₀pos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _)]
        have hK0_comb : ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) * ENNReal.ofReal ((K₀ : ℝ) ^ (-β)) =
            ENNReal.ofReal ((K₀ : ℝ) ^ (-(β / 2))) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hK₀pos.le _), ← Real.rpow_add hK₀pos]
          congr 2; ring
        have hcoef2 : 2 * narrowWeightConst d E * (C_nar : ℝ≥0∞) * ENNReal.ofReal B2 *
            ENNReal.ofReal ((K₀ : ℝ) ^ (-(β / 2))) ≤ ENNReal.ofReal (1 / 3) := by
          rw [← ENNReal.ofReal_toReal hW_ne, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            show (C_nar : ℝ≥0∞) = ENNReal.ofReal (C_nar : ℝ) by simp,
            ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * W_r * (C_nar : ℝ) * B2 * (K₀ : ℝ) ^ (-(β / 2))
              ≤ M_K0 * (K₀ : ℝ) ^ (-(β / 2)) := by
                gcongr; simp only [M_K0]; linarith
            _ ≤ 1 / 3 := hK₀_small
        calc 2 * narrowWeightConst d E * D_nar * optParaboloidDec d (N' / K₀)
            ≤ 2 * narrowWeightConst d E *
                ((C_nar : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2))) *
                ((C : ℝ≥0∞) * (ENNReal.ofReal ((N' : ℝ) ^ β) *
                  ENNReal.ofReal ((K₀ : ℝ) ^ (-β)))) := by
              rw [← hdiv_pow]; gcongr
          _ ≤ 2 * narrowWeightConst d E * ((C_nar : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2))) *
                ((C : ℝ≥0∞) * ((ENNReal.ofReal B2 * ENNReal.ofReal ((N : ℝ) ^ β)) *
                  ENNReal.ofReal ((K₀ : ℝ) ^ (-β)))) := by gcongr
          _ = (2 * narrowWeightConst d E * (C_nar : ℝ≥0∞) * ENNReal.ofReal B2 *
                (ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) * ENNReal.ofReal ((K₀ : ℝ) ^ (-β)))) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by ring
          _ = (2 * narrowWeightConst d E * (C_nar : ℝ≥0∞) * ENNReal.ofReal B2 *
                ENNReal.ofReal ((K₀ : ℝ) ^ (-(β / 2)))) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by rw [hK0_comb]
          _ ≤ ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) :=
              mul_le_mul_left hcoef2 _
      -- (3) Insignificant term
      have hT3 : 2 * optParaboloidDec d (N' / K) ≤
          ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by
        have hih3 := ih (N' / K) hN'_div_K_lt hN'_div_K_pos
        have hdiv_pow : ENNReal.ofReal (((N' / K : ℕ) : ℝ) ^ β) =
            ENNReal.ofReal ((N' : ℝ) ^ β) * ENNReal.ofReal ((K : ℝ) ^ (-β)) := by
          have hcast : ((N' / K : ℕ) : ℝ) = (N' : ℝ) * (K : ℝ)⁻¹ := by
            have hm : (K : ℝ) * ((N' / K : ℕ) : ℝ) = (N' : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' hK_dvd_N'
            field_simp [hKpos.ne']; linarith
          rw [hcast, Real.mul_rpow hN'pos.le (inv_nonneg.2 hKpos.le),
            Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le,
            ENNReal.ofReal_mul (Real.rpow_nonneg hN'pos.le _)]
        have hK_le_K0 : (K : ℝ) ^ (-β) ≤ (K₀ : ℝ) ^ (-(β / 2)) := by
          have h1 : (K : ℝ) ^ (-β) ≤ (K₀ : ℝ) ^ (-β) :=
            Real.rpow_le_rpow_of_nonpos hK₀pos (by exact_mod_cast hK_ge_K₀) (by linarith)
          have h2 : (K₀ : ℝ) ^ (-β) ≤ (K₀ : ℝ) ^ (-(β / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hK₀) (by linarith)
          exact h1.trans h2
        have hcoef3 : 2 * ENNReal.ofReal B2 * ENNReal.ofReal ((K : ℝ) ^ (-β)) ≤
            ENNReal.ofReal (1 / 3) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
            ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * B2 * (K : ℝ) ^ (-β) ≤ M_K0 * (K₀ : ℝ) ^ (-(β / 2)) :=
                mul_le_mul (by simp only [M_K0]; linarith [mul_nonneg (mul_nonneg (mul_nonneg
                  zero_le_two hW_nn) (NNReal.coe_nonneg C_nar)) hB2_pos.le])
                  hK_le_K0 (Real.rpow_nonneg hKpos.le _) hM_K0_pos.le
            _ ≤ 1 / 3 := hK₀_small
        calc 2 * optParaboloidDec d (N' / K)
            ≤ 2 * ((C : ℝ≥0∞) * (ENNReal.ofReal ((N' : ℝ) ^ β) *
                ENNReal.ofReal ((K : ℝ) ^ (-β)))) := by rw [← hdiv_pow]; gcongr
          _ ≤ 2 * ((C : ℝ≥0∞) * ((ENNReal.ofReal B2 * ENNReal.ofReal ((N : ℝ) ^ β)) *
                ENNReal.ofReal ((K : ℝ) ^ (-β)))) := by gcongr
          _ = (2 * ENNReal.ofReal B2 * ENNReal.ofReal ((K : ℝ) ^ (-β))) *
                ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by ring
          _ ≤ ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) :=
              mul_le_mul_left hcoef3 _
      have hthirds : ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) =
          (1 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      calc optParaboloidDec d N
          ≤ optParaboloidDec d N' := optParaboloidDec_mono hN hN_le_N'
        _ ≤ ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) +
              ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) +
              ENNReal.ofReal (1 / 3) * ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) :=
            hrec.trans (add_le_add (add_le_add hT1 hT2) hT3)
        _ = (ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3) + ENNReal.ofReal (1 / 3)) *
              ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β)) := by ring
        _ = (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β) := by rw [hthirds, one_mul]

/-- **Critical Bourgain–Demeter paraboloid decoupling in every dimension `d ≥ 1`**:
for every `d' : ℕ` and every `β > 0`, `optParaboloidDec (d' + 1) N ≤ C * N^β` for all `N ≥ 1`. -/
theorem bourgainDemeter_critical_all_dim (d' : ℕ) :
    ∀ {β : ℝ}, 0 < β →
      ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
        optParaboloidDec (d' + 1) N ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ β) := by
  induction d' with
  | zero =>
    intro β hβ
    refine optParaboloidDec_poly_bound_of_narrow (d := 1) le_rfl hβ (C_nar := 3) ?_
    intro K₀ hK₀_ge3
    have hK₀ : 1 ≤ K₀ := by omega
    refine ⟨3, ?_, fun x₀ n _ hn T hT c ↦
      narrowSlabDecoupling_one hK₀ (one_le_two.trans (two_le_paraboloidCritENNReal le_rfl))
        hn T hT c⟩
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by exact_mod_cast hK₀) (by positivity))
    calc (3 : ℝ≥0∞) = (3 : ℝ≥0) * 1 := by simp
      _ ≤ (3 : ℝ≥0) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) := mul_le_mul_right h1 _
  | succ k ih =>
    intro β hβ
    obtain ⟨C_prev, hC_prev⟩ := ih (by positivity : 0 < β / 2)
    let E : ℝ := ((k + 2 : ℕ) : ℝ) + 2
    have hE : (((k + 1) + 2 : ℕ) : ℝ) < E := by simp only [E]; push_cast; linarith
    have hns_ne : narrowSlabConst (k + 1) E ≠ ∞ := narrowSlabConst_ne_top hE
    have hint_ne : interpDecouplingConst (k + 1) ≠ ∞ := interpDecouplingConst_ne_top (k + 1)
    let C_base : ℝ≥0∞ := narrowSlabConst (k + 1) E * interpDecouplingConst (k + 1) *
      max (1 : ℝ≥0∞) (C_prev : ℝ≥0∞)
    have hC_base_ne : C_base ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hns_ne hint_ne)
        (max_lt ENNReal.one_lt_top ENNReal.coe_lt_top).ne
    let C_nar : ℝ≥0 := C_base.toNNReal
    have hC_nar_eq : (C_nar : ℝ≥0∞) = C_base := ENNReal.coe_toNNReal hC_base_ne
    refine optParaboloidDec_poly_bound_of_narrow (d := k + 2) (by omega) hβ (C_nar := C_nar) ?_
    intro K₀ hK₀_ge3
    have hK₀ : 1 ≤ K₀ := by omega
    have hK₀_pow1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by exact_mod_cast hK₀) (by positivity))
    have hp_ge2 : (2 : ℝ≥0∞) ≤ paraboloidCritENNReal (k + 2) :=
      two_le_paraboloidCritENNReal (by omega)
    have hp_le_prev : paraboloidCritENNReal (k + 2) ≤ paraboloidCritENNReal (k + 1) := by
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [paraboloidCritReal_def]
      have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos k)
      have hk2 : (0 : ℝ) < (k + 2 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos (k + 1))
      rw [div_le_div_iff₀ hk2 hk1]
      push_cast
      nlinarith
    have hdec_interp := hasLpDecoupling_paraboloidCap_interp hK₀ hp_ge2 hp_le_prev
      ENNReal.ofReal_ne_top (optParaboloidDec_ne_top (Nat.succ_pos k))
      (hasLpDecoupling_optParaboloidDec (k + 1) K₀)
    let D_nar : ℝ≥0∞ := narrowSlabConst (k + 1) E *
      (interpDecouplingConst (k + 1) * max 1 (optParaboloidDec (k + 1) K₀))
    refine ⟨D_nar, ?_, fun x₀ n hx₀ hn T hT c ↦ ?_⟩
    · have hmax_le : max 1 (optParaboloidDec (k + 1) K₀) ≤
          max (1 : ℝ≥0∞) (C_prev : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) := by
        refine max_le ?_ ?_
        · exact (one_mul (1 : ℝ≥0∞)).symm.le.trans
            (mul_le_mul' (le_max_left 1 _) hK₀_pow1)
        · exact (hC_prev K₀ hK₀).trans (mul_le_mul_left (le_max_right 1 _) _)
      calc D_nar
          ≤ narrowSlabConst (k + 1) E *
              (interpDecouplingConst (k + 1) *
                (max (1 : ℝ≥0∞) (C_prev : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)))) :=
            mul_le_mul_right (mul_le_mul_right hmax_le _) _
        _ = (C_nar : ℝ≥0∞) * ENNReal.ofReal ((K₀ : ℝ) ^ (β / 2)) := by
            rw [hC_nar_eq]; simp only [C_base]; ring
    · have hR : (K₀ : ℝ) ^ 2 ≤ (broadScale (k + 2) K₀ : ℝ) := by
        exact_mod_cast sq_le_broadScale (k + 2) K₀
      exact narrowSlabDecoupling_succ hK₀ hE hR hp_ge2 ENNReal.ofReal_ne_top
        hdec_interp hx₀ hn T hT c

/-- Equivalence of `paraboloidCriticalExponent d` and `paraboloidCritENNReal d` for `1 ≤ d`. -/
lemma paraboloidCriticalExponent_eq_paraboloidCritENNReal {d : ℕ} (hd : 1 ≤ d) :
    paraboloidCriticalExponent d = paraboloidCritENNReal d := by
  rw [← ENNReal.toReal_eq_toReal_iff' (paraboloidCriticalExponent_ne_top hd)
    (paraboloidCritENNReal_ne_top d),
    paraboloidCriticalExponent_toReal, paraboloidCritENNReal_toReal hd, paraboloidCritReal_def]

/-- **Bourgain–Demeter `ℓ²` paraboloid decoupling theorem** (proved under standard Lean axioms):
for every `d ≥ 1`, every exponent `2 ≤ p ≤ paraboloidCriticalExponent d`, and every `ε > 0`,
there exists `C : ℝ≥0` such that scale-`N⁻¹` paraboloid caps in `ℝ^{d + 1}` satisfy `(ℓ², L^p)`
decoupling with constant `C * N^{2ε}` for all `N ≥ 1`. -/
theorem bourgainDemeter_paraboloid_decoupling_proved {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞}
    (hp₂ : 2 ≤ p) (hpp : p ≤ paraboloidCriticalExponent d) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ N : ℕ, 1 ≤ N →
      HasLpDecoupling Finset.univ
        (fun k : Fin d → Fin N ↦ fourierSupportedIn (paraboloidCap d N k))
        2 p ((C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) volume := by
  rw [paraboloidCriticalExponent_eq_paraboloidCritENNReal hd] at hpp
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C₀, hC₀⟩ := bourgainDemeter_critical_all_dim d' (by positivity : 0 < 2 * ε)
  have hint_ne : interpDecouplingConst (d' + 1) ≠ ∞ := interpDecouplingConst_ne_top (d' + 1)
  let C_inf : ℝ≥0∞ := interpDecouplingConst (d' + 1) * max (1 : ℝ≥0∞) (C₀ : ℝ≥0∞)
  have hC_inf_ne : C_inf ≠ ∞ :=
    ENNReal.mul_ne_top hint_ne (max_lt ENNReal.one_lt_top ENNReal.coe_lt_top).ne
  let C : ℝ≥0 := C_inf.toNNReal
  have hC_eq : (C : ℝ≥0∞) = C_inf := ENNReal.coe_toNNReal hC_inf_ne
  refine ⟨C, fun N hN ↦ ?_⟩
  have hinterp := hasLpDecoupling_paraboloidCap_interp hN hp₂ hpp ENNReal.ofReal_ne_top
    (optParaboloidDec_ne_top (Nat.succ_pos d')) (hasLpDecoupling_optParaboloidDec (d' + 1) N)
  refine hinterp.mono_const ?_
  have hNε : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow (by exact_mod_cast hN) (by positivity))
  have hmax : max 1 (optParaboloidDec (d' + 1) N) ≤
      max (1 : ℝ≥0∞) (C₀ : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) := by
    refine max_le ?_ ?_
    · exact (one_mul (1 : ℝ≥0∞)).symm.le.trans (mul_le_mul' (le_max_left 1 _) hNε)
    · exact (hC₀ N hN).trans (mul_le_mul_left (le_max_right 1 _) _)
  calc interpDecouplingConst (d' + 1) * max 1 (optParaboloidDec (d' + 1) N)
      ≤ interpDecouplingConst (d' + 1) *
          (max (1 : ℝ≥0∞) (C₀ : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε))) :=
        mul_le_mul_right hmax _
    _ = (C : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ) ^ (2 * ε)) := by
        rw [hC_eq]; simp only [C_inf, mul_assoc]

end BootstrapAndInduction

end

end MeasureTheory

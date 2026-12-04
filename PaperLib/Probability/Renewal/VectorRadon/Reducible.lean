module

public import PaperLib.Probability.Renewal.VectorRadon.NonLattice
public import PaperLib.Probability.Renewal.VectorRadon.Subcritical

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Reducible Matrix Renewal Theory

Unconditional reducible discrete-shift matrix renewal asymptotics for $U = \delta_T A$,
polynomial growth bounds under uniformly bounded forcing, and concrete `Fin 2` reducible
witnesses. Re-exports `PaperLib.Probability.Renewal.VectorRadon.NonLattice` and
`PaperLib.Probability.Renewal.VectorRadon.Subcritical` (non-lattice Blackwell reduction,
subcritical stability, and Case (2) non-accessing vanishing).

## Main declarations

* `ProbabilityTheory.tendsto_discreteRenewalSol_reducible_of_hasBasicClassAccess`,
  `ProbabilityTheory.isLittleO_discreteRenewalSol_sub_pow_mul_periodic`.
* `ProbabilityTheory.exists_bound_discreteRenewalSol_of_height_zero_bounded`,
  `ProbabilityTheory.isBigO_discreteRenewalSol_of_height_zero_bounded`,
  `ProbabilityTheory.exists_bound_discreteRenewalSol_of_bounded`,
  `ProbabilityTheory.isBigO_discreteRenewalSol_of_bounded`.
* Witnesses: `ProbabilityTheory.tendsto_discreteRenewalSol_fin_two_jordan`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_fin_two_nilpotent`,
  `ProbabilityTheory.tendsto_discreteRenewalSol_fin_two_subcritical_block`.
-/

@[expose] public section

open MeasureTheory Filter Set Asymptotics
open scoped Matrix NNReal ENNReal Topology MeasureTheory

namespace ProbabilityTheory

/-! ### 1. Unconditional reducible discrete-shift renewal theorem — Case (1) -/

section Case1Accessing

variable {ι : Type*}

/-- **Case (1) of the reducible discrete-shift renewal theorem**: if `A ≥ 0`, `perronRoot A = 1`,
`T > 0`, `z` satisfies `SummableUnitIntervalSup` and vanishes on `(-∞, 0)`, and state `j` accesses
some basic class of `A`, then there exists a bounded `(statePeriodLcm A j : ℝ) * T`-periodic
function `p : ℝ → ℝ` such that
`x ^ (-(stateHeight A j : ℝ)) * discreteRenewalSol A T z j x - p x → 0` as `x → +∞`. -/
theorem tendsto_discreteRenewalSol_reducible_of_hasBasicClassAccess
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A = 1) {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ}
    (hz : ∀ k, SummableUnitIntervalSup (z k)) (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    {j : ι} (hj : Matrix.HasBasicClassAccess A j) :
    ∃ p : ℝ → ℝ, (∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M) ∧
      Function.Periodic p ((Matrix.statePeriodLcm A j : ℝ) * T) ∧
      Tendsto (fun x : ℝ ↦
        x ^ (-(Matrix.stateHeight A j : ℝ)) * discreteRenewalSol A T z j x - p x) atTop (𝓝 0) := by
  classical
  have hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z := by
    choose Z hZ0 hZ using fun k ↦ (hz k).exists_bound
    refine ⟨∑ k : ι, Z k, Finset.sum_nonneg fun k _ ↦ hZ0 k, fun k y ↦
      (hZ k y).trans (Finset.single_le_sum (fun l _ ↦ hZ0 l) (Finset.mem_univ k))⟩
  have hf_loc (k : ι) (X : ℝ) : ∃ C ≥ 0, ∀ y ≤ X, |discreteRenewalSol A T z k y| ≤ C := by
    obtain ⟨C, hC0, hC⟩ := exists_bound_discreteRenewalSol_on_Iic A hT hvan hz_bdd X
    exact ⟨C, hC0, fun y hy ↦ hC k y hy⟩
  let reach (k : ι) : Finset ι := Finset.univ.filter fun l ↦ l = k ∨ Matrix.HasAccess A k l
  have hmem_reach (k l : ι) : l ∈ reach k ↔ l = k ∨ Matrix.HasAccess A k l := by simp [reach]
  have hcard_lt {a b : ι} (hab : Matrix.HasAccess A a b) (hnc : ¬ Matrix.Communicates A a b) :
      (reach b).card < (reach a).card := by
    refine Finset.card_lt_card ⟨fun c hc ↦ (hmem_reach a c).mpr <| by
        rcases (hmem_reach b c).mp hc with rfl | hbc
        · exact Or.inr hab
        · exact Or.inr (hab.trans hA hbc), fun hsub ↦ ?_⟩
    have ha_in : a ∈ reach b := hsub ((hmem_reach a a).mpr (Or.inl rfl))
    rcases (hmem_reach b a).mp ha_in with rfl | hba
    · exact hnc ⟨hab, hab⟩
    · exact hnc ⟨hab, hba⟩
  suffices hmain : ∀ n : ℕ, ∀ j : ι, (reach j).card = n → Matrix.HasBasicClassAccess A j →
      ∃ p : ℝ → ℝ, (∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M) ∧
        Function.Periodic p ((Matrix.statePeriodLcm A j : ℝ) * T) ∧
        Tendsto (fun x : ℝ ↦
          x ^ (-(Matrix.stateHeight A j : ℝ)) * discreteRenewalSol A T z j x - p x) atTop (𝓝 0) by
    exact hmain (reach j).card j rfl hj
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hcard hj
    set m := Matrix.stateHeight A j
    set L := Matrix.statePeriodLcm A j
    have hL_pos : 0 < L := Matrix.one_le_statePeriodLcm hA j
    -- Helper: given `k` with `(reach k).card < n` and `HasAccess A j k`, produce `q_k` at scale
    -- `M_sc` (for `M_sc ≥ stateHeight A k` whenever `k` accesses a basic class)
    have hterm_ext : ∀ (M_sc : ℕ) (k : ι), Matrix.HasAccess A j k →
        ¬ Matrix.Communicates A j k →
        (Matrix.HasBasicClassAccess A k → Matrix.stateHeight A k ≤ M_sc) →
        ∃ q : ℝ → ℝ, (∃ B ≥ 0, ∀ x, |q x| ≤ B) ∧ Function.Periodic q ((L : ℝ) * T) ∧
          (∃ K ≥ 0, ∀ y, |discreteRenewalSol A T z k (y - T)| ≤ K * (max y 1) ^ M_sc) ∧
          Tendsto (fun x : ℝ ↦
            x ^ (-(M_sc : ℝ)) * discreteRenewalSol A T z k (x - T) - q x) atTop (𝓝 0) := by
      intro M_sc k hjk hnc hle_m
      by_cases hk_acc : Matrix.HasBasicClassAccess A k
      · obtain ⟨pk, hpk_bdd, hpk_per, hpk_lim⟩ :=
          ih (reach k).card (hcard ▸ hcard_lt hjk hnc) k rfl hk_acc
        have hdvd : Matrix.statePeriodLcm A k ∣ L := statePeriodLcm_dvd_of_hasAccess hA hjk
        have hpk_perL : Function.Periodic pk ((L : ℝ) * T) := periodic_of_dvd_mul hpk_per hdvd
        rcases lt_or_eq_of_le (hle_m hk_acc) with hlt | heq
        · have h0 := tendsto_rpow_neg_of_lt hlt hpk_bdd hpk_lim
          have h0_sub : Tendsto (fun x : ℝ ↦
              x ^ (-(M_sc : ℝ)) * discreteRenewalSol A T z k x - (0 : ℝ → ℝ) x) atTop (𝓝 0) := by
            simpa using h0
          have h0_shift : Tendsto (fun x : ℝ ↦
              x ^ (-(M_sc : ℝ)) * discreteRenewalSol A T z k (x - T) - (0 : ℝ → ℝ) x)
              atTop (𝓝 0) :=
            tendsto_rpow_neg_shift (p := (0 : ℝ → ℝ)) ⟨0, le_rfl, fun _ ↦ by simp⟩ h0_sub T
          obtain ⟨K, hK0, hK⟩ := exists_poly_bound_of_tendsto_rpow
            (fun X ↦ by obtain ⟨C, hC0, hC⟩ := hf_loc k (X - T)
                        exact ⟨C, hC0, fun y hy ↦ hC (y - T) (by linarith)⟩)
            ⟨0, le_rfl, fun _ ↦ by simp⟩ h0_shift
          exact ⟨0, ⟨0, le_rfl, fun _ ↦ by simp⟩, fun _ ↦ rfl, ⟨K, hK0, hK⟩, h0_shift⟩
        · rw [heq] at hpk_lim
          have hsh := tendsto_rpow_neg_shift hpk_bdd hpk_lim T
          obtain ⟨Mpk, hMpk0, hMpk⟩ := hpk_bdd
          obtain ⟨K, hK0, hK⟩ := exists_poly_bound_of_tendsto_rpow
            (fun X ↦ by obtain ⟨C, hC0, hC⟩ := hf_loc k (X - T)
                        exact ⟨C, hC0, fun y hy ↦ hC (y - T) (by linarith)⟩)
            ⟨Mpk, hMpk0, fun x ↦ hMpk (x - T)⟩ hsh
          refine ⟨fun x ↦ pk (x - T), ⟨Mpk, hMpk0, fun x ↦ hMpk (x - T)⟩, fun x ↦ ?_,
            ⟨K, hK0, hK⟩, hsh⟩
          dsimp only; rw [show x + (L : ℝ) * T - T = (x - T) + (L : ℝ) * T by ring, hpk_perL]
      · have h0 : Tendsto (discreteRenewalSol A T z k) atTop (𝓝 0) :=
          tendsto_discreteRenewalSol_of_not_hasBasicClassAccess hA hρ T hz hk_acc
        have h0_rpow : Tendsto (fun x : ℝ ↦
            x ^ (-(M_sc : ℝ)) * discreteRenewalSol A T z k x - (0 : ℝ → ℝ) x) atTop (𝓝 0) := by
          simp only [Pi.zero_apply, sub_zero]
          cases M_sc with
          | zero => simpa using h0
          | succ r =>
            have hinv : Tendsto (fun x : ℝ ↦ x ^ (-((r + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
              have h1 := tendsto_inv_atTop_zero.comp
                (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero r))
              refine h1.congr' ?_
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
              rw [Function.comp_apply, Real.rpow_neg hx.le, Real.rpow_natCast]
            simpa using hinv.mul h0
        have hsh := tendsto_rpow_neg_shift (p := (0 : ℝ → ℝ))
          ⟨0, le_rfl, fun _ ↦ by simp⟩ h0_rpow T
        obtain ⟨K, hK0, hK⟩ := exists_poly_bound_of_tendsto_rpow
          (fun X ↦ by obtain ⟨C, hC0, hC⟩ := hf_loc k (X - T)
                      exact ⟨C, hC0, fun y hy ↦ hC (y - T) (by linarith)⟩)
          ⟨0, le_rfl, fun _ ↦ by simp⟩ hsh
        exact ⟨0, ⟨0, le_rfl, fun _ ↦ by simp⟩, fun _ ↦ rfl, ⟨K, hK0, hK⟩, hsh⟩
    -- Helper: `x ^ (-M_sc) * z k x → 0` for any `k` and `M_sc`
    have hz_rpow (M_sc : ℕ) (k : ι) :
        Tendsto (fun x : ℝ ↦ x ^ (-(M_sc : ℝ)) * z k x) atTop (𝓝 0) := by
      have h0 := (hz k).tendsto_atTop_zero
      cases M_sc with
      | zero => simpa using h0
      | succ r =>
        have hinv : Tendsto (fun x : ℝ ↦ x ^ (-((r + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          have h1 := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (Nat.succ_ne_zero r))
          refine h1.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
          rw [Function.comp_apply, Real.rpow_neg hx.le, Real.rpow_natCast]
        simpa using hinv.mul h0
    by_cases hjj : Matrix.HasAccess A j j
    · -- State `j` belongs to communicating class `J = communicatingClass A j`
      let J : Set ι := Matrix.communicatingClass A j
      have hJ : Matrix.IsCommunicatingClass A J :=
        Matrix.isCommunicatingClass_communicatingClass hA hjj
      have hjJ : j ∈ J := ⟨hjj, hjj⟩
      let _ : Fintype J := Fintype.ofFinite J
      have _ : Nonempty J := ⟨⟨j, hjJ⟩⟩
      set zJ : J → ℝ → ℝ := fun a x ↦ z a.1 x +
        ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J), A a.1 k * discreteRenewalSol A T z k (x - T)
      obtain ⟨hvanJ, hsolJ⟩ := discreteRenewalSol_submatrixClass_eq A hT hvan J
      -- For any `M_sc` bounding external heights, assemble `q` for `zJ`
      have hassemble (M_sc : ℕ)
          (hM_sc : ∀ k : ι, k ∉ J → Matrix.HasAccess A j k →
            Matrix.HasBasicClassAccess A k → Matrix.stateHeight A k ≤ M_sc) :
          ∃ q : J → ℝ → ℝ, (∃ Mq ≥ 0, ∀ b x, |q b x| ≤ Mq) ∧
            (∀ b, Function.Periodic (q b) ((L : ℝ) * T)) ∧
            (∃ K ≥ 0, ∀ b y, |zJ b y| ≤ K * (max y 1) ^ M_sc) ∧
            (∀ b, Tendsto (fun x : ℝ ↦ x ^ (-(M_sc : ℝ)) * zJ b x - q b x) atTop (𝓝 0)) := by
        have hpick' (b : J) (k : ι) :
            ∃ q : ℝ → ℝ, (∃ B ≥ 0, ∀ x, |q x| ≤ B) ∧ Function.Periodic q ((L : ℝ) * T) ∧
              (∃ K ≥ 0, ∀ y, |(if k ∉ J then A b.1 k * discreteRenewalSol A T z k (y - T) else 0)| ≤
                K * (max y 1) ^ M_sc) ∧
              Tendsto (fun x : ℝ ↦
                x ^ (-(M_sc : ℝ)) *
                  (if k ∉ J then A b.1 k * discreteRenewalSol A T z k (x - T) else 0) - q x)
                atTop (𝓝 0) := by
          by_cases hcond : k ∉ J ∧ 0 < A b.1 k
          · have hjk : Matrix.HasAccess A j k := b.2.1.trans hA (Matrix.hasAccess_of_pos hcond.2)
            obtain ⟨qk, ⟨Bq, hBq0, hBq⟩, hq_per, ⟨Kq, hKq0, hKq⟩, hq_lim⟩ :=
              hterm_ext M_sc k hjk hcond.1 (hM_sc k hcond.1 hjk)
            refine ⟨fun x ↦ A b.1 k * qk x,
              ⟨A b.1 k * Bq, mul_nonneg (hA b.1 k) hBq0, fun x ↦ by
                rw [abs_mul, abs_of_nonneg (hA b.1 k)]
                exact mul_le_mul_of_nonneg_left (hBq x) (hA b.1 k)⟩,
              fun x ↦ by dsimp only; rw [hq_per x],
              ⟨A b.1 k * Kq, mul_nonneg (hA b.1 k) hKq0, fun y ↦ by
                rw [ite_eq_left hcond.1, abs_mul, abs_of_nonneg (hA b.1 k), mul_assoc]
                exact mul_le_mul_of_nonneg_left (hKq y) (hA b.1 k)⟩, ?_⟩
            have h1 := hq_lim.const_mul (A b.1 k)
            rw [mul_zero] at h1
            exact h1.congr fun x ↦ by rw [ite_eq_left hcond.1]; ring
          · have hzero (y : ℝ) :
                (if k ∉ J then A b.1 k * discreteRenewalSol A T z k (y - T) else 0) = 0 := by
              by_cases hkJ : k ∉ J
              · have hAbk : A b.1 k = 0 :=
                  le_antisymm (not_lt.mp fun hpos ↦ hcond ⟨hkJ, hpos⟩) (hA b.1 k)
                simp [hkJ, hAbk]
              · simp [hkJ]
            exact ⟨0, ⟨0, le_rfl, fun _ ↦ by simp⟩, fun _ ↦ rfl,
              ⟨0, le_rfl, fun y ↦ by simp [hzero y]⟩, by simp [hzero]⟩
        choose qbk hqbk_bdd hqbk_per hqbk_poly hqbk_lim using hpick'
        choose Bbk hBbk0 hBbk using fun b k ↦ hqbk_bdd b k
        choose Kbk hKbk0 hKbk using fun b k ↦ hqbk_poly b k
        obtain ⟨Z, hZ0, hZ⟩ := hz_bdd
        refine ⟨fun b x ↦ ∑ k : ι, qbk b k x,
          ⟨∑ b : J, ∑ k : ι, Bbk b k,
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hBbk0 _ _,
            fun b x ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
              (Finset.sum_le_sum fun k _ ↦ hBbk b k x).trans
                (Finset.single_le_sum (f := fun c : J ↦ ∑ k : ι, Bbk c k)
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hBbk0 _ _) (Finset.mem_univ b))⟩,
          fun b x ↦ Finset.sum_congr rfl fun k _ ↦ hqbk_per b k x,
          ⟨Z + ∑ b : J, ∑ k : ι, Kbk b k,
            add_nonneg hZ0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hKbk0 _ _),
            fun b y ↦ by
              have hge1 : 1 ≤ (max y 1) ^ M_sc := one_le_pow₀ (le_max_right y 1)
              have hz_le : |z b.1 y| ≤ Z * (max y 1) ^ M_sc :=
                (hZ b.1 y).trans (le_mul_of_one_le_right hZ0 hge1)
              have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J),
                    A b.1 k * discreteRenewalSol A T z k (y - T) =
                  ∑ k : ι, if k ∉ J then A b.1 k * discreteRenewalSol A T z k (y - T) else 0 := by
                rw [Finset.sum_filter]
              dsimp only [zJ]; rw [hsum_eq]
              calc |z b.1 y + ∑ k : ι, _|
                  ≤ |z b.1 y| + |∑ k : ι, _| := abs_add_le _ _
                _ ≤ Z * (max y 1) ^ M_sc + ∑ k : ι, Kbk b k * (max y 1) ^ M_sc :=
                    add_le_add hz_le ((Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum fun k _ ↦ hKbk b k y))
                _ = (Z + ∑ k : ι, Kbk b k) * (max y 1) ^ M_sc := by
                    rw [← Finset.sum_mul, add_mul]
                _ ≤ (Z + ∑ c : J, ∑ k : ι, Kbk c k) * (max y 1) ^ M_sc :=
                    mul_le_mul_of_nonneg_right
                      (add_le_add le_rfl (Finset.single_le_sum (f := fun c : J ↦ ∑ k : ι, Kbk c k)
                        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hKbk0 _ _) (Finset.mem_univ b)))
                      (by positivity)⟩,
          fun b ↦ ?_⟩
        have hs := (hz_rpow M_sc b.1).add
          (tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦ hqbk_lim b k)
        simp only [Finset.sum_const_zero, add_zero] at hs
        refine hs.congr fun x ↦ ?_
        dsimp only [zJ]
        rw [Finset.sum_filter, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
      by_cases hbasic : Matrix.IsBasicClass A J
      · -- `J` is a basic communicating class
        have hm_eq : m = Matrix.basicClassHeight A J :=
          Matrix.stateHeight_eq_basicClassHeight_of_mem hA hbasic hjJ
        cases hm_val : Matrix.basicClassHeight A J with
        | zero =>
          -- Height 0 basic class: all external targets fail `HasBasicClassAccess`, so `zJ` has
          -- `SummableUnitIntervalSup` and `tendsto_discreteRenewalSol_irreducible` applies!
          have hzm : m = 0 := hm_eq.trans hm_val
          have hzJ_sup (b : J) : SummableUnitIntervalSup (zJ b) := by
            refine (hz b.1).add ?_
            have hterm (k : ι) (hk : k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J)) :
                SummableUnitIntervalSup (fun x ↦ A b.1 k * discreteRenewalSol A T z k (x - T)) := by
              by_cases hAbk : 0 < A b.1 k
              · have hkJ : k ∉ J := (Finset.mem_filter.mp hk).2
                have hno : ¬ Matrix.HasBasicClassAccess A k := fun hk_acc ↦ by
                  have hlt := stateHeight_lt_of_isBasicClass_not_mem hA hbasic hjJ hkJ
                    (b.2.1.trans hA (Matrix.hasAccess_of_pos hAbk)) hk_acc
                  omega
                have hsup_k := summableUnitIntervalSup_discreteRenewalSol_of_not_hasBasicClassAccess
                  hA hρ T hz hno
                simpa only [sub_eq_add_neg] using (hsup_k.comp_add_right (-T)).smul (A b.1 k)
              · have h0 : A b.1 k = 0 := le_antisymm (not_lt.mp hAbk) (hA b.1 k)
                have hfn : (fun x : ℝ ↦ A b.1 k * discreteRenewalSol A T z k (x - T)) = 0 := by
                  ext x; simp [h0]
                rw [hfn]; exact summableUnitIntervalSup_zero
            -- Induction over finite sum of `SummableUnitIntervalSup`
            suffices ∀ (S : Finset ι), (∀ k ∈ S, SummableUnitIntervalSup
                (fun x ↦ A b.1 k * discreteRenewalSol A T z k (x - T))) →
                SummableUnitIntervalSup
                  (fun x ↦ ∑ k ∈ S, A b.1 k * discreteRenewalSol A T z k (x - T)) from
              this _ hterm
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro _
              have hfn : (fun x : ℝ ↦ ∑ k ∈ (∅ : Finset ι),
                  A b.1 k * discreteRenewalSol A T z k (x - T)) = 0 := by ext x; simp
              rw [hfn]; exact summableUnitIntervalSup_zero
            | insert c S hc ihS =>
              intro hS
              have h1 := hS c (Finset.mem_insert_self c S)
              have h2 := ihS fun k hk ↦ hS k (Finset.mem_insert_of_mem hk)
              simpa [Finset.sum_insert hc] using h1.add h2
          have hirr := Matrix.isIrreducible_submatrixClass hA hJ
          obtain ⟨r₀, u, v, hr₀, hu, hv, hBu, hvB, hvu⟩ :=
            Matrix.exists_left_right_perron_eigenvectors hirr
          have hr1 : r₀ = 1 := by
            have h1 := Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hr₀.le hu hBu
            have h2 := hbasic.2
            linarith
          subst hr1; rw [one_smul] at hBu hvB
          set d := Matrix.matrixPeriod (Matrix.submatrixClass A J)
          set a₀ : J := ⟨j, hjJ⟩
          have hd_pos : 0 < d := Matrix.one_le_matrixPeriod_of_isIrreducible hirr
          have hdT : 0 < (d : ℝ) * T := mul_pos (Nat.cast_pos.mpr hd_pos) hT
          have hdvd : d ∣ L := Matrix.matrixPeriod_dvd_statePeriodLcm hA hbasic hjJ hjj
          set shift : ℝ := (Matrix.firstPassageTime (Matrix.submatrixClass A J) a₀ a₀ : ℝ) * T
          let p : ℝ → ℝ := fun x ↦
            (d : ℝ) * u a₀ * ∑ b : J, v b *
              periodicLatticeSum (zJ b) ((d : ℝ) * T)
                (x - shift + (Matrix.firstPassageTime (Matrix.submatrixClass A J) b a₀ : ℝ) * T)
          have hlim_irr := (tendsto_discreteRenewalSol_irreducible hirr hu hv hBu hvB hvu hT
            hzJ_sup a₀ a₀).comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -shift)))
          refine ⟨p, ?_, ?_, ?_⟩
          · choose Mb hMb0 hMb using fun b ↦ (hzJ_sup b).exists_bound_periodicLatticeSum hdT
            refine ⟨(d : ℝ) * u a₀ * ∑ b : J, v b * Mb b,
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu a₀).le)
                (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hv b).le (hMb0 b)), fun x ↦ ?_⟩
            dsimp only [p]
            rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hu a₀).le)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun b _ ↦ ?_) (mul_nonneg (Nat.cast_nonneg _) (hu a₀).le)
            rw [abs_mul, abs_of_nonneg (hv b).le]
            exact mul_le_mul_of_nonneg_left (hMb b _) (hv b).le
          · refine periodic_of_dvd_mul (fun x ↦ ?_) hdvd
            dsimp only [p]; congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
            congr 1
            rw [show x + (d : ℝ) * T - shift + _ =
              (x - shift + (Matrix.firstPassageTime (Matrix.submatrixClass A J) b a₀ : ℝ) * T) +
                (d : ℝ) * T by ring, periodicLatticeSum_periodic]
          · refine hlim_irr.congr fun x ↦ ?_
            dsimp only [Function.comp_apply, id_eq, p]
            rw [hzm, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul, ← sub_eq_add_neg,
              show x - shift + (Matrix.firstPassageTime (Matrix.submatrixClass A J) a₀ a₀ : ℝ) * T =
                x by dsimp only [shift]; ring, ← hsolJ a₀ x]
        | succ m' =>
          -- Height `m' + 1` basic class
          have hm_eq' : m = m' + 1 := hm_eq.trans hm_val
          obtain ⟨q, hq_bdd, hq_per, hw_poly, hw_lim⟩ := hassemble m' fun k hkJ hjk hk_acc ↦ by
            have hlt := stateHeight_lt_of_isBasicClass_not_mem hA hbasic hjJ hkJ hjk hk_acc
            omega
          have hirr := Matrix.isIrreducible_submatrixClass hA hJ
          have hρJ : Matrix.perronRoot (Matrix.submatrixClass A J) = 1 := hbasic.2.trans hρ
          have hdvd : Matrix.matrixPeriod (Matrix.submatrixClass A J) ∣ L :=
            Matrix.matrixPeriod_dvd_statePeriodLcm hA hbasic hjJ hjj
          obtain ⟨p, hp_bdd, hp_per, hp_lim⟩ := tendsto_discreteRenewalSol_basic_succ_transfer
            hirr hρJ hT hL_pos hdvd m' hvanJ hq_bdd hq_per hw_poly hw_lim ⟨j, hjJ⟩
          refine ⟨p, hp_bdd, hp_per, ?_⟩
          exact hp_lim.congr fun x ↦ by rw [hm_eq', hsolJ ⟨j, hjJ⟩ x]
      · -- Non-basic communicating class: `perronRoot (submatrixClass A J) < 1`
        have hρJ : Matrix.perronRoot (Matrix.submatrixClass A J) < 1 := by
          refine lt_of_le_of_ne ((Matrix.perronRoot_submatrixClass_le hA J).trans_eq hρ) fun heq ↦
            hbasic ((Matrix.isBasicClass_iff_of_fintype A J).mpr ⟨hJ, heq.trans hρ.symm⟩)
        obtain ⟨q, hq_bdd, hq_per, hw_poly, hw_lim⟩ := hassemble m fun k _ hjk _ ↦
          stateHeight_le_of_hasAccess hA hjk
        obtain ⟨hp_bdd, hp_per, hp_lim⟩ := tendsto_discreteRenewalSol_subcritical_transfer
          hρJ hT m hq_bdd hq_per hw_poly hw_lim ⟨j, hjJ⟩
        exact ⟨_, hp_bdd, hp_per, hp_lim.congr fun x ↦ by rw [hsolJ ⟨j, hjJ⟩ x]⟩
    · -- Singleton state `j` with `¬ HasAccess A j j`: direct finite linear combination
      have hpick (k : ι) :
          ∃ q : ℝ → ℝ, (∃ B ≥ 0, ∀ x, |q x| ≤ B) ∧ Function.Periodic q ((L : ℝ) * T) ∧
            Tendsto (fun x : ℝ ↦
              x ^ (-(m : ℝ)) * (A j k * discreteRenewalSol A T z k (x - T)) - q x) atTop (𝓝 0) := by
        by_cases hAjk : 0 < A j k
        · have hjk : Matrix.HasAccess A j k := Matrix.hasAccess_of_pos hAjk
          have hnc : ¬ Matrix.Communicates A j k := fun hc ↦ hjj (hc.1.trans hA hc.2)
          obtain ⟨qk, ⟨Bq, hBq0, hBq⟩, hq_per, _, hq_lim⟩ :=
            hterm_ext m k hjk hnc (fun _ ↦ stateHeight_le_of_hasAccess hA hjk)
          refine ⟨fun x ↦ A j k * qk x,
            ⟨A j k * Bq, mul_nonneg (hA j k) hBq0, fun x ↦ by
              rw [abs_mul, abs_of_nonneg (hA j k)]
              exact mul_le_mul_of_nonneg_left (hBq x) (hA j k)⟩,
            fun x ↦ by dsimp only; rw [hq_per x], ?_⟩
          have h1 := hq_lim.const_mul (A j k)
          rw [mul_zero] at h1
          exact h1.congr fun x ↦ by ring
        · have h0 : A j k = 0 := le_antisymm (not_lt.mp hAjk) (hA j k)
          exact ⟨0, ⟨0, le_rfl, fun _ ↦ by simp⟩, fun _ ↦ rfl, by simp [h0]⟩
      choose qk hqk_bdd hqk_per hqk_lim using hpick
      choose Bk hBk0 hBk using fun k ↦ hqk_bdd k
      refine ⟨fun x ↦ ∑ k : ι, qk k x,
        ⟨∑ k : ι, Bk k, Finset.sum_nonneg fun k _ ↦ hBk0 k, fun x ↦
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hBk k x)⟩,
        fun x ↦ Finset.sum_congr rfl fun k _ ↦ hqk_per k x, ?_⟩
      have hsum := (tendsto_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦ hqk_lim k).add
        (hz_rpow m j)
      simp only [Finset.sum_const_zero, add_zero] at hsum
      refine hsum.congr fun x ↦ ?_
      dsimp only
      rw [satisfiesDiscreteRenewalEq_discreteRenewalSol A hT hvan j x, Matrix.mulVec, dotProduct,
        mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-- Equivalent little-$o$ form of Case (1) of the reducible discrete-shift renewal theorem:
`discreteRenewalSol A T z j x - x ^ (stateHeight A j) * p x = o(x ^ (stateHeight A j))` as
`x → +∞`. -/
theorem isLittleO_discreteRenewalSol_sub_pow_mul_periodic
    [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot A = 1) {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ}
    (hz : ∀ k, SummableUnitIntervalSup (z k)) (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    {j : ι} (hj : Matrix.HasBasicClassAccess A j) :
    ∃ p : ℝ → ℝ, (∃ M ≥ 0, ∀ x : ℝ, |p x| ≤ M) ∧
      Function.Periodic p ((Matrix.statePeriodLcm A j : ℝ) * T) ∧
      (fun x : ℝ ↦ discreteRenewalSol A T z j x - x ^ (Matrix.stateHeight A j) * p x) =o[atTop]
        (fun x : ℝ ↦ x ^ (Matrix.stateHeight A j)) := by
  obtain ⟨p, hp_bdd, hp_per, hp_lim⟩ :=
    tendsto_discreteRenewalSol_reducible_of_hasBasicClassAccess hA hρ hT hz hvan hj
  refine ⟨p, hp_bdd, hp_per, isLittleO_iff.mpr fun c hc ↦ ?_⟩
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hp_lim c hc
  filter_upwards [eventually_ge_atTop (max X 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one ((le_max_right X 1).trans hx)
  have hd := hX x ((le_max_left X 1).trans hx)
  rw [Real.dist_eq, sub_zero, Real.rpow_neg hx0.le, Real.rpow_natCast] at hd
  have hpow : 0 < x ^ Matrix.stateHeight A j := pow_pos hx0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpow]
  have hrew : discreteRenewalSol A T z j x - x ^ Matrix.stateHeight A j * p x =
      x ^ Matrix.stateHeight A j *
        ((x ^ Matrix.stateHeight A j)⁻¹ * discreteRenewalSol A T z j x - p x) := by
    field_simp [hpow.ne']
  rw [hrew, abs_mul, abs_of_pos hpow, mul_comm]
  exact mul_le_mul_of_nonneg_right hd.le hpow.le

end Case1Accessing

/-! ### 2. Polynomial growth bounds under uniformly bounded forcing — Case (3) -/

section Case3Bounded

variable {ι : Type*}

private lemma exists_poly_bound_discreteRenewalSol_of_perronRoot_lt {J : Type*} [Fintype J]
    [DecidableEq J] {B : Matrix J J ℝ} (hρ : Matrix.perronRoot B < 1) {T : ℝ} (hT : 0 < T)
    (d : ℕ) {w : J → ℝ → ℝ} (hw : ∃ K ≥ 0, ∀ b y, |w b y| ≤ K * (max y 1) ^ d) :
    ∃ C ≥ 0, ∀ a x, |discreteRenewalSol B T w a x| ≤ C * (max x 1) ^ d := by
  obtain ⟨C₀, hC₀, r, ⟨hr0, hr1⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  obtain ⟨K, hK0, hK⟩ := hw
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0.le hr1
  refine ⟨∑' n : ℕ, (Fintype.card J : ℝ) * C₀ * K * r ^ n,
    tsum_nonneg fun n ↦ by positivity, fun a x ↦ ?_⟩
  have hterm (n : ℕ) : |((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a| ≤
      (Fintype.card J : ℝ) * C₀ * K * r ^ n * (max x 1) ^ d := by
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ b : J, (B ^ n) a b * w b (x - (n : ℝ) * T)|
        ≤ ∑ b : J, |(B ^ n) a b * w b (x - (n : ℝ) * T)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : J, C₀ * r ^ n * (K * (max x 1) ^ d) :=
          Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul]
            refine mul_le_mul (hpow n a b) ?_ (abs_nonneg _) (by positivity)
            have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
            exact (hK b _).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
                (max_le_max_right 1 (by linarith)) d) hK0)
      _ = (Fintype.card J : ℝ) * C₀ * K * r ^ n * (max x 1) ^ d := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hmaj : Summable (fun n : ℕ ↦ (Fintype.card J : ℝ) * C₀ * K * r ^ n * (max x 1) ^ d) :=
    (hgeom.mul_left ((Fintype.card J : ℝ) * C₀ * K)).mul_right _
  have habs : Summable (fun n : ℕ ↦ |((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm hmaj
  have hns : Summable (fun n : ℕ ↦ ‖((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a‖) := by
    simpa only [Real.norm_eq_abs] using habs
  calc |discreteRenewalSol B T w a x|
      ≤ ∑' n : ℕ, |((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a| := by
        rw [discreteRenewalSol_def]
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
    _ ≤ ∑' n : ℕ, (Fintype.card J : ℝ) * C₀ * K * r ^ n * (max x 1) ^ d :=
        habs.tsum_le_tsum hterm hmaj
    _ = (∑' n : ℕ, (Fintype.card J : ℝ) * C₀ * K * r ^ n) * (max x 1) ^ d := tsum_mul_right

private lemma exists_poly_bound_discreteRenewalSol_of_irreducible {J : Type*} [Fintype J]
    [DecidableEq J] [Nonempty J] {B : Matrix J J ℝ} (hB : B.IsIrreducible)
    (hρ : Matrix.perronRoot B = 1) {T : ℝ} (hT : 0 < T) (d : ℕ) {w : J → ℝ → ℝ}
    (hvan : ∀ b (y : ℝ), y < 0 → w b y = 0)
    (hw : ∃ K ≥ 0, ∀ b y, |w b y| ≤ K * (max y 1) ^ d) :
    ∃ C ≥ 0, ∀ a x, |discreteRenewalSol B T w a x| ≤ C * (max x 1) ^ (d + 1) := by
  obtain ⟨r₀, u, _, hr₀, hu, _, hBu, _, _⟩ := Matrix.exists_left_right_perron_eigenvectors hB
  have hr1 : r₀ = 1 := by
    linarith [Matrix.perronRoot_eq_of_isIrreducible_mulVec hB hr₀.le hu hBu]
  subst hr1; rw [one_smul] at hBu
  obtain ⟨Mpow, hMpow0, hMpow⟩ := exists_bound_pow_of_isIrreducible_mulVec hB.nonneg hu hBu
  obtain ⟨K, hK0, hK⟩ := hw
  refine ⟨(Fintype.card J : ℝ) * Mpow * K * (T⁻¹ + 1), by positivity, fun a x ↦ ?_⟩
  by_cases hx : x < 0
  · rw [discreteRenewalSol_eq_zero_of_neg B hT hvan a hx, abs_zero]
    exact mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (le_max_right x 1)) _)
  · push Not at hx
    set N : ℕ := Nat.floor (x / T)
    have hxN : x < ((N : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (x / T))
    have hN_le : ((N : ℝ) + 1) ≤ (T⁻¹ + 1) * max x 1 := by
      have hfl : (N : ℝ) ≤ x / T := Nat.floor_le (div_nonneg hx hT.le)
      rw [div_eq_mul_inv] at hfl
      have h1 : x * T⁻¹ ≤ max x 1 * T⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left x 1) (inv_nonneg.mpr hT.le)
      have h2 : (1 : ℝ) ≤ max x 1 := le_max_right x 1
      linarith
    rw [discreteRenewalSol_eq_finset_sum B hT hvan a (N := N) hxN]
    have hterm (n : ℕ) : |((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a| ≤
        (Fintype.card J : ℝ) * Mpow * K * (max x 1) ^ d := by
      simp only [Matrix.mulVec, dotProduct]
      calc |∑ b : J, (B ^ n) a b * w b (x - (n : ℝ) * T)|
          ≤ ∑ b : J, |(B ^ n) a b * w b (x - (n : ℝ) * T)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b : J, Mpow * (K * (max x 1) ^ d) :=
            Finset.sum_le_sum fun b _ ↦ by
              rw [abs_mul, abs_of_nonneg (Matrix.pow_apply_nonneg hB.nonneg n a b)]
              have hnT : 0 ≤ (n : ℝ) * T := mul_nonneg (Nat.cast_nonneg n) hT.le
              exact mul_le_mul (hMpow n a b)
                ((hK b _).trans (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
                    (max_le_max_right 1 (by linarith)) d) hK0))
                (abs_nonneg _) hMpow0
        _ = (Fintype.card J : ℝ) * Mpow * K * (max x 1) ^ d := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc |∑ n ∈ Finset.range (N + 1), ((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a|
        ≤ ∑ n ∈ Finset.range (N + 1), |((B ^ n) *ᵥ (fun b ↦ w b (x - (n : ℝ) * T))) a| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range (N + 1), (Fintype.card J : ℝ) * Mpow * K * (max x 1) ^ d :=
          Finset.sum_le_sum fun n _ ↦ hterm n
      _ = ((N : ℝ) + 1) * ((Fintype.card J : ℝ) * Mpow * K * (max x 1) ^ d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
      _ ≤ ((T⁻¹ + 1) * max x 1) * ((Fintype.card J : ℝ) * Mpow * K * (max x 1) ^ d) :=
          mul_le_mul_of_nonneg_right hN_le
            (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans (le_max_right x 1)) d))
      _ = (Fintype.card J : ℝ) * Mpow * K * (T⁻¹ + 1) * (max x 1) ^ (d + 1) := by
          rw [pow_succ]; ring

private lemma exists_poly_bound_discreteRenewalSol_aux [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z) (offset : ℕ)
    (h0 : offset = 0 → ∀ (J : Set ι), Matrix.IsBasicClass A J → Matrix.basicClassHeight A J = 0 →
      ∀ a ∈ J, ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z a x| ≤ C) (j : ι) :
    ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z j x| ≤
      C * (max x 1) ^ (Matrix.stateHeight A j + offset) := by
  classical
  obtain ⟨Z, hZ0, hZ⟩ := hz_bdd
  -- Non-accessing states always have uniformly bounded solutions
  have hno_acc (k : ι) (hk : ¬ Matrix.HasBasicClassAccess A k) :
      ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z k x| ≤ C := by
    let S : Set ι := {l : ι | l = k ∨ Matrix.HasAccess A k l}
    let _ : Fintype S := Fintype.ofFinite S
    have hS_closed : ∀ a ∈ S, ∀ b : ι, 0 < A a b → b ∈ S := fun a ha b hab ↦ by
      rcases ha with rfl | hka
      · exact Or.inr (Matrix.hasAccess_of_pos hab)
      · exact Or.inr (hka.trans hA (Matrix.hasAccess_of_pos hab))
    have hS_no : ∀ J : Set ι, Matrix.IsBasicClass A J → Disjoint J S := fun J hJ ↦
      Set.disjoint_left.mpr fun a haJ haS ↦ hk <| by
        rcases haS with rfl | hka
        · exact ⟨J, hJ, a, haJ, (hJ.1.2.1 a haJ a haJ).1⟩
        · exact ⟨J, hJ, a, haJ, hka⟩
    have hρS : Matrix.perronRoot (Matrix.submatrixClass A S) < 1 :=
      hρ ▸ Matrix.perronRoot_submatrixClass_lt_of_closed_no_basicClass
        hA (by linarith) S hS_closed hS_no
    have hpow := Matrix.pow_submatrixClass_eq_of_closed hA hS_closed
    obtain ⟨C, hC0, hC⟩ := exists_poly_bound_discreteRenewalSol_of_perronRoot_lt hρS hT 0
      (w := fun b : S ↦ z b.1) ⟨Z, hZ0, fun b y ↦ by simpa using hZ b.1 y⟩
    refine ⟨C, hC0, fun x ↦ ?_⟩
    have heq : discreteRenewalSol A T z k x =
        discreteRenewalSol (Matrix.submatrixClass A S) T (fun b : S ↦ z b.1) ⟨k, Or.inl rfl⟩ x := by
      rw [discreteRenewalSol_def, discreteRenewalSol_def]
      refine tsum_congr fun n ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      have hmap : ∑ b : S, ((Matrix.submatrixClass A S) ^ n) ⟨k, Or.inl rfl⟩ b *
            z b.1 (x - (n : ℝ) * T) =
          ∑ b ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.coe_injective⟩,
            (A ^ n) k b * z b (x - (n : ℝ) * T) := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [(hpow n).2 ⟨k, Or.inl rfl⟩ b]; rfl
      rw [hmap]
      exact (Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦ by
        have hbS : b ∉ S := fun hm ↦ hb (Finset.mem_map.mpr ⟨⟨b, hm⟩, Finset.mem_univ _, rfl⟩)
        rw [(hpow n).1 k (Or.inl rfl) b hbS, zero_mul]).symm
    rw [heq]; simpa using hC ⟨k, Or.inl rfl⟩ x
  let reach (k : ι) : Finset ι := Finset.univ.filter fun l ↦ l = k ∨ Matrix.HasAccess A k l
  have hmem_reach (k l : ι) : l ∈ reach k ↔ l = k ∨ Matrix.HasAccess A k l := by simp [reach]
  have hcard_lt {a b : ι} (hab : Matrix.HasAccess A a b) (hnc : ¬ Matrix.Communicates A a b) :
      (reach b).card < (reach a).card := by
    refine Finset.card_lt_card ⟨fun l hl ↦ (hmem_reach a l).mpr ?_, fun hsub ↦ ?_⟩
    · rcases (hmem_reach b l).mp hl with rfl | hbl
      · exact Or.inr hab
      · exact Or.inr (hab.trans hA hbl)
    · have ha : a ∈ reach b := hsub ((hmem_reach a a).mpr (Or.inl rfl))
      rcases (hmem_reach b a).mp ha with rfl | hba
      · exact hnc ⟨hab, hab⟩
      · exact hnc ⟨hab, hba⟩
  suffices hmain : ∀ (n : ℕ) (j : ι), (reach j).card = n →
      ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z j x| ≤
        C * (max x 1) ^ (Matrix.stateHeight A j + offset) from
    hmain (reach j).card j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hcard
    by_cases hj_acc : Matrix.HasBasicClassAccess A j
    · set m := Matrix.stateHeight A j
      -- Helper: bound `|f k (y - T)| ≤ K * (max y 1) ^ D` for external `k` with `card < n`
      have hterm_ext (D : ℕ) (k : ι) (hjk : Matrix.HasAccess A j k)
          (hnc : ¬ Matrix.Communicates A j k)
          (hD : Matrix.HasBasicClassAccess A k → Matrix.stateHeight A k + offset ≤ D) :
          ∃ K ≥ 0, ∀ y : ℝ, |discreteRenewalSol A T z k (y - T)| ≤ K * (max y 1) ^ D := by
        have hmon (y : ℝ) (d₁ d₂ : ℕ) (hd : d₁ ≤ d₂) :
            (max (y - T) 1) ^ d₁ ≤ (max y 1) ^ d₂ :=
          (pow_le_pow_left₀ (zero_le_one.trans (le_max_right _ _))
            (max_le_max_right 1 (by linarith)) d₁).trans
            (pow_le_pow_right₀ (le_max_right y 1) hd)
        by_cases hk_acc : Matrix.HasBasicClassAccess A k
        · obtain ⟨C, hC0, hC⟩ := ih (reach k).card (hcard ▸ hcard_lt hjk hnc) k rfl
          exact ⟨C, hC0, fun y ↦ (hC (y - T)).trans
            (mul_le_mul_of_nonneg_left (hmon y _ D (hD hk_acc)) hC0)⟩
        · obtain ⟨C, hC0, hC⟩ := hno_acc k hk_acc
          exact ⟨C, hC0, fun y ↦ (hC (y - T)).trans
            (le_mul_of_one_le_right hC0 (one_le_pow₀ (le_max_right y 1)))⟩
      by_cases hjj : Matrix.HasAccess A j j
      · let J : Set ι := Matrix.communicatingClass A j
        have hJ : Matrix.IsCommunicatingClass A J :=
          Matrix.isCommunicatingClass_communicatingClass hA hjj
        have hjJ : j ∈ J := ⟨hjj, hjj⟩
        let _ : Fintype J := Fintype.ofFinite J
        have _ : Nonempty J := ⟨⟨j, hjJ⟩⟩
        set zJ : J → ℝ → ℝ := fun a x ↦ z a.1 x +
          ∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ J), A a.1 k * discreteRenewalSol A T z k (x - T)
        obtain ⟨hvanJ, hsolJ⟩ := discreteRenewalSol_submatrixClass_eq A hT hvan J
        -- Assemble polynomial envelope for `zJ` of degree `D`
        have hzJ_poly (D : ℕ)
            (hD : ∀ k : ι, k ∉ J → Matrix.HasAccess A j k →
              Matrix.HasBasicClassAccess A k → Matrix.stateHeight A k + offset ≤ D) :
            ∃ K ≥ 0, ∀ (b : J) (y : ℝ), |zJ b y| ≤ K * (max y 1) ^ D := by
          have hpick (b : J) (k : ι) :
              ∃ K ≥ 0, ∀ y, |(if k ∉ J then A b.1 k * discreteRenewalSol A T z k (y - T) else 0)| ≤
                K * (max y 1) ^ D := by
            by_cases hcond : k ∉ J ∧ 0 < A b.1 k
            · have hjk : Matrix.HasAccess A j k :=
                b.2.1.trans hA (Matrix.hasAccess_of_pos hcond.2)
              obtain ⟨K, hK0, hK⟩ := hterm_ext D k hjk hcond.1 (hD k hcond.1 hjk)
              refine ⟨A b.1 k * K, mul_nonneg (hA b.1 k) hK0, fun y ↦ ?_⟩
              rw [ite_eq_left hcond.1, abs_mul, abs_of_nonneg (hA b.1 k), mul_assoc]
              exact mul_le_mul_of_nonneg_left (hK y) (hA b.1 k)
            · refine ⟨0, le_rfl, fun y ↦ ?_⟩
              by_cases hkJ : k ∉ J
              · have h0 : A b.1 k = 0 :=
                  le_antisymm (not_lt.mp fun hp ↦ hcond ⟨hkJ, hp⟩) (hA b.1 k)
                simp [hkJ, h0]
              · simp [hkJ]
          choose Kbk hKbk0 hKbk using hpick
          refine ⟨Z + ∑ c : J, ∑ k : ι, Kbk c k,
            add_nonneg hZ0 (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hKbk0 _ _),
            fun b y ↦ ?_⟩
          dsimp only [zJ]; rw [Finset.sum_filter]
          have hz_le : |z b.1 y| ≤ Z * (max y 1) ^ D :=
            (hZ b.1 y).trans (le_mul_of_one_le_right hZ0 (one_le_pow₀ (le_max_right y 1)))
          calc |z b.1 y + ∑ k : ι, _|
              ≤ |z b.1 y| + |∑ k : ι, _| := abs_add_le _ _
            _ ≤ Z * (max y 1) ^ D + ∑ k : ι, Kbk b k * (max y 1) ^ D :=
                add_le_add hz_le ((Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun k _ ↦ hKbk b k y))
            _ = (Z + ∑ k : ι, Kbk b k) * (max y 1) ^ D := by rw [← Finset.sum_mul, add_mul]
            _ ≤ (Z + ∑ c : J, ∑ k : ι, Kbk c k) * (max y 1) ^ D :=
                mul_le_mul_of_nonneg_right
                  (add_le_add le_rfl (Finset.single_le_sum (f := fun c : J ↦ ∑ k : ι, Kbk c k)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hKbk0 _ _) (Finset.mem_univ b)))
                  (pow_nonneg (zero_le_one.trans (le_max_right y 1)) D)
        by_cases hbasic : Matrix.IsBasicClass A J
        · have hm_eq : m = Matrix.basicClassHeight A J :=
            Matrix.stateHeight_eq_basicClassHeight_of_mem hA hbasic hjJ
          by_cases hbase : m + offset = 0
          · have hm0 : Matrix.basicClassHeight A J = 0 := by omega
            have hoff0 : offset = 0 := by omega
            obtain ⟨C, hC0, hC⟩ := h0 hoff0 J hbasic hm0 j hjJ
            exact ⟨C, hC0, fun x ↦ by rw [hbase, pow_zero, mul_one]; exact hC x⟩
          · set D : ℕ := m + offset - 1
            have hDsucc : D + 1 = m + offset := by omega
            have hzJ_b := hzJ_poly D fun k hkJ hjk hk_acc ↦ by
              have hlt := stateHeight_lt_of_isBasicClass_not_mem hA hbasic hjJ hkJ hjk hk_acc
              omega
            obtain ⟨C, hC0, hC⟩ := exists_poly_bound_discreteRenewalSol_of_irreducible
              (Matrix.isIrreducible_submatrixClass hA hJ) (hbasic.2.trans hρ) hT D hvanJ hzJ_b
            exact ⟨C, hC0, fun x ↦ by rw [hsolJ ⟨j, hjJ⟩ x, ← hDsucc]; exact hC ⟨j, hjJ⟩ x⟩
        · have hρJ : Matrix.perronRoot (Matrix.submatrixClass A J) < 1 :=
            lt_of_le_of_ne ((Matrix.perronRoot_submatrixClass_le hA J).trans_eq hρ) fun heq ↦
              hbasic ((Matrix.isBasicClass_iff_of_fintype A J).mpr ⟨hJ, heq.trans hρ.symm⟩)
          have hzJ_b := hzJ_poly (m + offset) fun k _ hjk _ ↦
            Nat.add_le_add_right (stateHeight_le_of_hasAccess hA hjk) offset
          obtain ⟨C, hC0, hC⟩ :=
            exists_poly_bound_discreteRenewalSol_of_perronRoot_lt hρJ hT (m + offset) hzJ_b
          exact ⟨C, hC0, fun x ↦ by rw [hsolJ ⟨j, hjJ⟩ x]; exact hC ⟨j, hjJ⟩ x⟩
      · -- Singleton state `j` with `¬ HasAccess A j j`
        have hpick (k : ι) :
            ∃ K ≥ 0, ∀ x : ℝ, |A j k * discreteRenewalSol A T z k (x - T)| ≤
              K * (max x 1) ^ (m + offset) := by
          by_cases hAjk : 0 < A j k
          · have hjk : Matrix.HasAccess A j k := Matrix.hasAccess_of_pos hAjk
            have hnc : ¬ Matrix.Communicates A j k := fun hc ↦ hjj (hc.1.trans hA hc.2)
            obtain ⟨K, hK0, hK⟩ := hterm_ext (m + offset) k hjk hnc fun _ ↦
              Nat.add_le_add_right (stateHeight_le_of_hasAccess hA hjk) offset
            refine ⟨A j k * K, mul_nonneg (hA j k) hK0, fun x ↦ ?_⟩
            rw [abs_mul, abs_of_nonneg (hA j k), mul_assoc]
            exact mul_le_mul_of_nonneg_left (hK x) (hA j k)
          · have h0 : A j k = 0 := le_antisymm (not_lt.mp hAjk) (hA j k)
            exact ⟨0, le_rfl, fun x ↦ by simp [h0]⟩
        choose Kk hKk0 hKk using hpick
        refine ⟨Z + ∑ k : ι, Kk k, add_nonneg hZ0 (Finset.sum_nonneg fun k _ ↦ hKk0 k), fun x ↦ ?_⟩
        rw [satisfiesDiscreteRenewalEq_discreteRenewalSol A hT hvan j x, Matrix.mulVec, dotProduct]
        have hz_le : |z j x| ≤ Z * (max x 1) ^ (m + offset) :=
          (hZ j x).trans (le_mul_of_one_le_right hZ0 (one_le_pow₀ (le_max_right x 1)))
        calc |(∑ k : ι, A j k * discreteRenewalSol A T z k (x - T)) + z j x|
            ≤ |∑ k : ι, A j k * discreteRenewalSol A T z k (x - T)| + |z j x| := abs_add_le _ _
          _ ≤ (∑ k : ι, Kk k * (max x 1) ^ (m + offset)) + Z * (max x 1) ^ (m + offset) :=
              add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun k _ ↦ hKk k x)) hz_le
          _ = (Z + ∑ k : ι, Kk k) * (max x 1) ^ (m + offset) := by rw [← Finset.sum_mul]; ring
    · obtain ⟨C, hC0, hC⟩ := hno_acc j hj_acc
      exact ⟨C, hC0, fun x ↦ (hC x).trans
        (le_mul_of_one_le_right hC0 (one_le_pow₀ (le_max_right x 1)))⟩

/-- **Case (3a) of the reducible renewal growth bound**: if `A ≥ 0`, `perronRoot A = 1`, `T > 0`,
`z` vanishes on `(-∞, 0)` and is uniformly bounded, and the renewal solution is bounded on every
height-`0` basic class, then `|f_j(x)| ≤ C * (max x 1) ^ (stateHeight A j)` for all `x : ℝ`. -/
theorem exists_bound_discreteRenewalSol_of_height_zero_bounded [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z)
    (h0 : ∀ (J : Set ι), Matrix.IsBasicClass A J → Matrix.basicClassHeight A J = 0 →
      ∀ a ∈ J, ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z a x| ≤ C) (j : ι) :
    ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z j x| ≤ C * (max x 1) ^ (Matrix.stateHeight A j) :=
  by simpa only [add_zero] using
    exists_poly_bound_discreteRenewalSol_aux hA hρ hT hvan hz_bdd 0 (fun _ ↦ h0) j

/-- Big-$O$ form of Case (3a): under the height-`0` boundedness hypothesis,
`discreteRenewalSol A T z j = O(x ^ (stateHeight A j))` as `x → +∞`. -/
theorem isBigO_discreteRenewalSol_of_height_zero_bounded [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z)
    (h0 : ∀ (J : Set ι), Matrix.IsBasicClass A J → Matrix.basicClassHeight A J = 0 →
      ∀ a ∈ J, ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z a x| ≤ C) (j : ι) :
    discreteRenewalSol A T z j =O[atTop] (fun x : ℝ ↦ x ^ (Matrix.stateHeight A j)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_bound_discreteRenewalSol_of_height_zero_bounded hA hρ hT hvan hz_bdd h0 j
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) _)]
  simpa [max_eq_left hx] using hC x

/-- **Case (3b) (Unconditional polynomial growth bound under bounded forcing)**: without any
height-`0` boundedness hypothesis, if `A ≥ 0`, `perronRoot A = 1`, `T > 0`, and `z` vanishes on
`(-∞, 0)` and is uniformly bounded, then `|f_j(x)| ≤ C * (max x 1) ^ (stateHeight A j + 1)` for
all `x : ℝ`. -/
theorem exists_bound_discreteRenewalSol_of_bounded [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z) (j : ι) :
    ∃ C ≥ 0, ∀ x : ℝ, |discreteRenewalSol A T z j x| ≤
      C * (max x 1) ^ (Matrix.stateHeight A j + 1) :=
  exists_poly_bound_discreteRenewalSol_aux hA hρ hT hvan hz_bdd 1 (fun h ↦ by cases h) j

/-- Unconditional big-$O$ form of Case (3b):
`discreteRenewalSol A T z j = O(x ^ (stateHeight A j + 1))` as `x → +∞`. -/
theorem isBigO_discreteRenewalSol_of_bounded [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hρ : Matrix.perronRoot A = 1)
    {T : ℝ} (hT : 0 < T) {z : ι → ℝ → ℝ} (hvan : ∀ k (y : ℝ), y < 0 → z k y = 0)
    (hz_bdd : ∃ Z ≥ 0, ∀ k (y : ℝ), |z k y| ≤ Z) (j : ι) :
    discreteRenewalSol A T z j =O[atTop] (fun x : ℝ ↦ x ^ (Matrix.stateHeight A j + 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_discreteRenewalSol_of_bounded hA hρ hT hvan hz_bdd j
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (zero_le_one.trans hx) _)]
  simpa [max_eq_left hx] using hC x

end Case3Bounded

/-! ### 3. Concrete reducible `Fin 2` witnesses -/

section ReducibleWitnesses

/-- Concrete height-`1` reducible Jordan block witness: for the upper-triangular `2 × 2` Jordan
block `[[1, 1], [0, 1]]`, `T = 1`, and `z = fun _ ↦ 1_{[0, 1)}`,
`discreteRenewalSol A 1 z 0 x = ⌊x⌋₊ + 1` for all `x ≥ 0`, hence
`x⁻¹ * discreteRenewalSol A 1 z 0 x → 1` as `x → +∞`. -/
theorem tendsto_discreteRenewalSol_fin_two_jordan :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let z : Fin 2 → ℝ → ℝ := fun _ ↦ Set.indicator (Set.Ico (0 : ℝ) 1) 1
    (∀ x : ℝ, 0 ≤ x → discreteRenewalSol A 1 z 0 x = (Nat.floor x : ℝ) + 1) ∧
      Tendsto (fun x : ℝ ↦ x ^ (-(1 : ℝ)) * discreteRenewalSol A 1 z 0 x) atTop (𝓝 1) := by
  intro A z
  have hpow (n : ℕ) : A ^ n = Matrix.of ![![(1 : ℝ), (n : ℝ)], ![0, 1]] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      ext i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
      fin_cases i <;> fin_cases j <;> simp [A]
      ring
  have hformula (x : ℝ) (hx : 0 ≤ x) :
      discreteRenewalSol A 1 z 0 x = (Nat.floor x : ℝ) + 1 := by
    rw [discreteRenewalSol_def]
    have hsingle (n : ℕ) (hn : n ≠ Nat.floor x) :
        ((A ^ n) *ᵥ (fun l ↦ z l (x - (n : ℝ) * 1))) 0 = 0 := by
      have hnot : x - (n : ℝ) * 1 ∉ Set.Ico (0 : ℝ) 1 := by
        rw [mul_one, Set.mem_Ico]; rintro ⟨h1, h2⟩
        have hfl : Nat.floor x = n :=
          (Nat.floor_eq_iff hx).mpr ⟨by linarith, by linarith⟩
        exact hn hfl.symm
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, z, Set.indicator_of_notMem hnot,
        mul_zero, add_zero]
    rw [tsum_eq_single (Nat.floor x) hsingle]
    have hmem : x - (Nat.floor x : ℝ) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one x]⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hpow, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, z, mul_one, Set.indicator_of_mem hmem,
      Pi.one_apply]
    ring
  refine ⟨hformula, ?_⟩
  have hlo : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hhi : Tendsto (fun x : ℝ ↦ 1 + x⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hformula x hx.le, Real.rpow_neg_one]
    have hlt := Nat.lt_floor_add_one x
    have := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hx.le)
    rwa [inv_mul_cancel₀ hx.ne'] at this
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hformula x hx.le, Real.rpow_neg_one]
    have hle : (Nat.floor x : ℝ) + 1 ≤ x + 1 := by linarith [Nat.floor_le hx.le]
    calc x⁻¹ * ((Nat.floor x : ℝ) + 1) ≤ x⁻¹ * (x + 1) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hx.le)
      _ = 1 + x⁻¹ := by field_simp [hx.ne']

/-- Concrete nilpotent witness: for the strictly upper-triangular nilpotent matrix
`[[0, 1], [0, 0]]`, `T = 1`, and `z = fun _ ↦ 1_{[0, 1)}`, no state accesses a basic class and
`discreteRenewalSol A 1 z j x → 0` as `x → +∞` for every `j : Fin 2`. -/
theorem tendsto_discreteRenewalSol_fin_two_nilpotent :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let z : Fin 2 → ℝ → ℝ := fun _ ↦ Set.indicator (Set.Ico (0 : ℝ) 1) 1
    (∀ j : Fin 2, ¬ Matrix.HasBasicClassAccess A j) ∧
      ∀ j : Fin 2, Tendsto (discreteRenewalSol A 1 z j) atTop (𝓝 0) := by
  intro A z
  have hpow2 : A ^ 2 = 0 := by
    ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [A]
  have hpow_ge2 (k : ℕ) (hk : 2 ≤ k) : A ^ k = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hpow2, zero_mul]
  have hno_self (i : Fin 2) : ¬ Matrix.HasAccess A i i := by
    rintro ⟨n, hn, hpos⟩
    rcases n with _ | _ | k
    · omega
    · rw [pow_one] at hpos; fin_cases i <;> simp [A] at hpos
    · rw [hpow_ge2 (k + 2) (by omega)] at hpos; simp at hpos
  refine ⟨fun j ⟨J, hJ, i, hi, _⟩ ↦ hno_self i (hJ.1.2.1 i hi i hi).1, fun j ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  symm
  rw [discreteRenewalSol_def]
  have hzero (k : ℕ) : ((A ^ k) *ᵥ (fun l ↦ z l (x - (k : ℝ) * 1))) j = 0 := by
    by_cases hk : 2 ≤ k
    · simp [hpow_ge2 k hk]
    · have hnot : x - (k : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
        have hk1 : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
        rw [Set.mem_Ico]; rintro ⟨_, h2⟩; linarith
      simp [Matrix.mulVec, dotProduct, z, Set.indicator_of_notMem hnot]
  simp only [hzero, tsum_zero]

/-- Concrete reducible block witness with `perronRoot A = 1`: for the diagonal `2 × 2` matrix
`[[1 / 2, 0], [0, 1]]`, `T = 1`, and `z = fun _ ↦ 1_{[0, 1)}`, state `0` accesses no basic class
while state `1` accesses the basic class `{1}`, and `discreteRenewalSol A 1 z 0 x → 0` as
`x → +∞` by Case (2). -/
theorem tendsto_discreteRenewalSol_fin_two_subcritical_block :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![0, 1]]
    let z : Fin 2 → ℝ → ℝ := fun _ ↦ Set.indicator (Set.Ico (0 : ℝ) 1) 1
    Matrix.perronRoot A = 1 ∧ ¬ Matrix.HasBasicClassAccess A 0 ∧
      Matrix.HasBasicClassAccess A 1 ∧
      Tendsto (discreteRenewalSol A 1 z 0) atTop (𝓝 0) := by
  classical
  intro A z
  have hA : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hpow (n : ℕ) : A ^ n = Matrix.of ![![(1 / 2 : ℝ) ^ n, 0], ![0, 1]] := by
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      ext i j
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih]
      fin_cases i <;> fin_cases j <;> simp [A, pow_succ]
  have hacc_iff (i j : Fin 2) : Matrix.HasAccess A i j ↔ i = j := by
    constructor
    · rintro ⟨n, _, hpos⟩
      fin_cases i <;> fin_cases j <;> simp [hpow] at hpos ⊢
    · rintro rfl; refine ⟨1, le_rfl, ?_⟩
      rw [pow_one]; fin_cases i <;> norm_num [A]
  have hcls (i : Fin 2) : Matrix.IsCommunicatingClass A ({i} : Set (Fin 2)) := by
    refine ⟨⟨i, rfl⟩, fun a ha b hb ↦ ?_, fun a ha b hb hc ↦ ?_⟩
    · rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
      exact ⟨(hacc_iff _ _).mpr rfl, (hacc_iff _ _).mpr rfl⟩
    · exact hb (Set.mem_singleton_iff.mpr (((hacc_iff a b).mp hc.1).symm.trans
        (Set.mem_singleton_iff.mp ha)))
  have hρ_sub (i : Fin 2) (inst : Fintype ({i} : Set (Fin 2))) :
      @Matrix.perronRoot ({i} : Set (Fin 2)) inst (Matrix.submatrixClass A ({i} : Set (Fin 2))) =
        A i i := by
    let _ : Fintype ({i} : Set (Fin 2)) := inst
    have _ : Nonempty ({i} : Set (Fin 2)) := ⟨⟨i, rfl⟩⟩
    have hirr := Matrix.isIrreducible_submatrixClass hA (hcls i)
    have hpos : 0 < A i i := by fin_cases i <;> norm_num [A]
    refine Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr hpos.le (fun _ ↦ zero_lt_one) ?_
    ext ⟨a, ha⟩
    have hai : a = i := Set.mem_singleton_iff.mp ha
    subst hai
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one]
    have huniv : (@Finset.univ ({a} : Set (Fin 2)) inst) = {⟨a, rfl⟩} := by
      ext ⟨b, hb⟩
      have hba : b = a := Set.mem_singleton_iff.mp hb
      subst hba; simp
    rw [huniv, Finset.sum_singleton]; rfl
  have hge1 : 1 ≤ Matrix.perronRoot A := by
    have h1 := Matrix.perronRoot_submatrixClass_le hA ({1} : Set (Fin 2))
    rw [hρ_sub 1 _] at h1; simpa [A] using h1
  have hρA : Matrix.perronRoot A = 1 := by
    obtain ⟨J, hJ⟩ := Matrix.exists_isBasicClass_of_perronRoot_pos hA (by linarith)
    obtain ⟨a, haJ⟩ := hJ.1.1
    have hJeq : J = {a} := by
      ext b; constructor
      · intro hb; exact Set.mem_singleton_iff.mpr ((hacc_iff a b).mp (hJ.1.2.1 a haJ b hb).1).symm
      · rintro rfl; exact haJ
    have heq : Matrix.perronRoot A = A a a := by
      have h1 := hJ.2.symm
      subst hJeq
      exact h1.trans (hρ_sub a _)
    fin_cases a
    · change Matrix.perronRoot A = A 0 0 at heq
      have h00 : A 0 0 = 1 / 2 := by simp [A]
      linarith
    · change Matrix.perronRoot A = A 1 1 at heq
      simpa [A] using heq
  have hbasic1 : Matrix.IsBasicClass A ({1} : Set (Fin 2)) :=
    (Matrix.isBasicClass_iff_of_fintype A _).mpr ⟨hcls 1, by rw [hρ_sub 1 _, hρA]; simp [A]⟩
  have hno0 : ¬ Matrix.HasBasicClassAccess A 0 := by
    rintro ⟨J, hJ, b, hbJ, h0b⟩
    have hb0 : b = 0 := ((hacc_iff 0 b).mp h0b).symm
    subst hb0
    have hJeq : J = {0} := by
      ext c; constructor
      · intro hc; exact Set.mem_singleton_iff.mpr ((hacc_iff 0 c).mp (hJ.1.2.1 0 hbJ c hc).1).symm
      · rintro rfl; exact hbJ
    have h1 := hJ.2
    subst hJeq
    have h2 := (hρ_sub 0 _).symm.trans h1
    rw [hρA] at h2
    norm_num [A] at h2
  have hz_sup (k : Fin 2) : SummableUnitIntervalSup (z k) :=
    (isDirectlyRiemannIntegrable_indicator_Ico (0 : ℝ) 1).summableUnitIntervalSup
  exact ⟨hρA, hno0, ⟨{1}, hbasic1, 1, rfl, (hacc_iff 1 1).mpr rfl⟩,
    tendsto_discreteRenewalSol_of_not_hasBasicClassAccess hA hρA 1 hz_sup hno0⟩

end ReducibleWitnesses

end ProbabilityTheory

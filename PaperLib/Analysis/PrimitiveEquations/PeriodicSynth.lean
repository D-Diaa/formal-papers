module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicBridge

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Fourier Synthesis and `H²` Convergence

Establishes mode-cube summation (`modeBox`), `ℓ¹` summability from `H²` Fourier weights
(`summable_inv_modeWeight_two`, `summable_norm_of_summable_modeWeight_two`), extended-box covering
bounds (`setIntegral_extPeriodicBox_le_mul_periodicBox`, `domainHkNormSq_ext_le_mul_fourierHkSq`),
and Fourier synthesis into `MemPeriodicDomainHk`
(`exists_memPeriodicDomainHk_of_summable_modeWeight`, `fourierEval_props`) with uniform
convergence and exact parity/periodicity preservation.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Mode cubes and `H²` Fourier summability -/

section ModeCubesAndSummability

/-- Symmetric integer frequency cube `{-N, ..., N}³`. -/
def modeBox (N : ℕ) : Finset Mode3 :=
  Fintype.piFinset fun _ : Fin 3 ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem mem_modeBox_iff {N : ℕ} {k : Mode3} :
    k ∈ modeBox N ↔ ∀ j : Fin 3, -(N : ℤ) ≤ k j ∧ k j ≤ (N : ℤ) := by
  simp [modeBox]

theorem neg_mem_modeBox {N : ℕ} {k : Mode3} (hk : k ∈ modeBox N) : -k ∈ modeBox N := by
  rw [mem_modeBox_iff] at hk ⊢
  intro j
  simp only [Pi.neg_apply]
  have h := hk j
  exact ⟨by omega, by omega⟩

theorem vertReflect_mem_modeBox {N : ℕ} {k : Mode3} (hk : k ∈ modeBox N) :
    modeVertReflect k ∈ modeBox N := by
  rw [mem_modeBox_iff] at hk ⊢
  intro j
  fin_cases j
  · simpa using hk 0
  · simpa using hk 1
  · have h := hk 2; simpa using And.intro (by omega) (by omega)

theorem modeBox_mono {M N : ℕ} (hMN : M ≤ N) : modeBox M ⊆ modeBox N := by
  intro k hk
  rw [mem_modeBox_iff] at hk ⊢
  intro j
  have h := hk j
  exact ⟨by omega, by omega⟩

theorem exists_mem_modeBox (k : Mode3) : ∃ N : ℕ, k ∈ modeBox N := by
  refine ⟨(k 0).natAbs + (k 1).natAbs + (k 2).natAbs, ?_⟩
  rw [mem_modeBox_iff]
  intro j
  fin_cases j <;> dsimp <;> constructor <;> omega

theorem tendsto_modeBox_atTop : Tendsto modeBox atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup fun k ↦ (k 0).natAbs + (k 1).natAbs + (k 2).natAbs, fun N hN k hk ↦ ?_⟩
  have hle : (k 0).natAbs + (k 1).natAbs + (k 2).natAbs ≤ N :=
    (Finset.le_sup (f := fun k : Mode3 ↦ (k 0).natAbs + (k 1).natAbs + (k 2).natAbs) hk).trans hN
  rw [mem_modeBox_iff]
  intro j
  fin_cases j <;> dsimp <;> constructor <;> omega

theorem tendsto_sum_modeBox {E : Type*} [NormedAddCommGroup E] {f : Mode3 → E} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ modeBox N, f k) atTop (𝓝 (∑' k : Mode3, f k)) :=
  hf.hasSum.comp tendsto_modeBox_atTop

private lemma summable_int_inv_one_add_sq_rpow :
    Summable (fun n : ℤ ↦ ((1 + (n : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 + (n : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (4 / 3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
      (fun n ↦ ?_)
      (hp.add (summable_of_ne_finset_zero (s := {0}) (f := fun m : ℕ ↦ if m = 0 then (1 : ℝ) else 0)
        (fun m hm ↦ by simp [Finset.mem_singleton.not.mp hm])))
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have hn1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hpow : (n : ℝ) ^ (4 / 3 : ℝ) ≤ (1 + (n : ℝ) ^ 2) ^ (2 / 3 : ℝ) := by
        have h1 : (n : ℝ) ^ (4 / 3 : ℝ) = ((n : ℝ) ^ 2) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn1.le]; norm_num
        rw [h1]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by norm_num)
      exact inv_anti₀ (Real.rpow_pos_of_pos hn1 _) hpow
  have hsum_prod : Summable (fun p : Bool × ℕ ↦
      ((1 + ((if p.1 then (p.2 : ℤ) else -(p.2 : ℤ)) : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹) := by
    rw [summable_prod_of_nonneg (fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))]
    refine ⟨fun b ↦ ?_, hasSum_fintype _ |>.summable⟩
    cases b <;> simpa using hnat
  let g : ℤ → Bool × ℕ := fun n ↦ if 0 ≤ n then (true, n.toNat) else (false, (-n).toNat)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> simp [g, ha, hb] at hab
    · omega
    · omega
  refine (hsum_prod.comp_injective hg_inj).congr fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · have hc : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    simp only [Function.comp_apply, g, hn, ↓reduceIte, Int.cast_natCast, hc]
  · have hn' : 0 ≤ -n := by omega
    have hc : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn'
    simp only [Function.comp_apply, g, hn, ↓reduceIte, Bool.false_eq_true, Int.cast_natCast, hc,
      neg_neg]

private lemma summable_mode3_prod {f : ℤ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf : Summable f) :
    Summable (fun k : Mode3 ↦ f (k 0) * (f (k 1) * f (k 2))) := by
  refine summable_of_sum_le (c := (∑' n : ℤ, f n) ^ 3)
    (fun k ↦ mul_nonneg (hf_nn (k 0)) (mul_nonneg (hf_nn (k 1)) (hf_nn (k 2)))) fun s ↦ ?_
  let N : ℕ := s.sup fun k ↦ (k 0).natAbs + (k 1).natAbs + (k 2).natAbs
  have hs_sub : s ⊆ modeBox N := fun k hk ↦ by
    have hle : (k 0).natAbs + (k 1).natAbs + (k 2).natAbs ≤ N :=
      Finset.le_sup (f := fun k : Mode3 ↦ (k 0).natAbs + (k 1).natAbs + (k 2).natAbs) hk
    rw [mem_modeBox_iff]
    intro j
    fin_cases j <;> dsimp <;> constructor <;> omega
  have h1 : ∑ k ∈ s, f (k 0) * (f (k 1) * f (k 2)) ≤
      ∑ k ∈ modeBox N, f (k 0) * (f (k 1) * f (k 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun k _ _ ↦
      mul_nonneg (hf_nn (k 0)) (mul_nonneg (hf_nn (k 1)) (hf_nn (k 2)))
  have h2 : ∑ k ∈ modeBox N, f (k 0) * (f (k 1) * f (k 2)) =
      (∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n) ^ 3 := by
    have hprod : ∀ k : Mode3, f (k 0) * (f (k 1) * f (k 2)) = ∏ j : Fin 3, f (k j) := fun k ↦ by
      rw [Fin.prod_univ_three, mul_assoc]
    simp_rw [hprod]
    rw [modeBox, ← Finset.sum_pow']
  have h3 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n ≤ ∑' n : ℤ, f n :=
    hf.sum_le_tsum _ (fun n _ ↦ hf_nn n)
  have h3_nn : 0 ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n :=
    Finset.sum_nonneg fun n _ ↦ hf_nn n
  exact h1.trans (h2.le.trans (pow_le_pow_left₀ h3_nn h3 3))

private lemma rpow_two_thirds_prod_le {a0 a1 a2 : ℝ}
    (h0 : 1 ≤ a0) (h1 : 1 ≤ a1) (h2 : 1 ≤ a2) :
    a0 ^ (2 / 3 : ℝ) * (a1 ^ (2 / 3 : ℝ) * a2 ^ (2 / 3 : ℝ)) ≤
      (a0 + a1 + a2 - 2) ^ 2 := by
  have h0p : 0 ≤ a0 := by linarith
  have h1p : 0 ≤ a1 := by linarith
  have h2p : 0 ≤ a2 := by linarith
  have ham : a0 ^ (1 / 3 : ℝ) * a1 ^ (1 / 3 : ℝ) * a2 ^ (1 / 3 : ℝ) ≤
      a0 + a1 + a2 - 2 := by
    have hg := Real.geom_mean_le_arith_mean3_weighted (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
      (p₁ := a0) (p₂ := a1) (p₃ := a2)
      (by norm_num) (by norm_num) (by norm_num) h0p h1p h2p (by norm_num)
    linarith
  have hnn : 0 ≤ a0 ^ (1 / 3 : ℝ) * a1 ^ (1 / 3 : ℝ) * a2 ^ (1 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg h0p _) (Real.rpow_nonneg h1p _))
      (Real.rpow_nonneg h2p _)
  have hsq := pow_le_pow_left₀ hnn ham 2
  have hpow2 : ∀ x : ℝ, 0 ≤ x → (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := fun x hx ↦ by
    rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hx]; norm_num
  rw [mul_pow, mul_pow, hpow2 a0 h0p, hpow2 a1 h1p, hpow2 a2 h2p, mul_assoc] at hsq
  exact hsq

private lemma modeWeight_two_inv_le {L₁ L₂ h c0 c1 : ℝ}
    (hc0_pos : 0 < c0) (hc1_pos : 0 < c1) (hc1_le1 : c1 ≤ 1) (hc1_lec : c1 ≤ c0 ^ 2)
    (hc0_le : ∀ j : Fin 3, c0 ≤ 2 * Real.pi / boxPeriod L₁ L₂ h j) (k : Mode3) :
    (modeWeight L₁ L₂ h 2 k)⁻¹ ≤
      (c1 ^ 2)⁻¹ *
        (((1 + (k 0 : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹ *
          (((1 + (k 1 : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹ *
            ((1 + (k 2 : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹)) := by
  have hmf : ∀ j : Fin 3, c0 ^ 2 * (k j : ℝ) ^ 2 ≤ (modeFreq L₁ L₂ h k j) ^ 2 := fun j ↦ by
    rw [modeFreq_def]
    have hsq : c0 ^ 2 ≤ (2 * Real.pi / boxPeriod L₁ L₂ h j) ^ 2 :=
      pow_le_pow_left₀ hc0_pos.le (hc0_le j) 2
    have hrew : (2 * Real.pi * (k j : ℝ) / boxPeriod L₁ L₂ h j) ^ 2 =
        (2 * Real.pi / boxPeriod L₁ L₂ h j) ^ 2 * (k j : ℝ) ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  set s : ℝ := 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2
  have hs_nn : 0 ≤ s := by
    have h0 := sq_nonneg (k 0 : ℝ); have h1 := sq_nonneg (k 1 : ℝ); have h2 := sq_nonneg (k 2 : ℝ)
    linarith
  have hlow1 : c1 * s ≤ 1 + modeFreqSq L₁ L₂ h k := by
    rw [modeFreqSq_def, Fin.sum_univ_three]
    have h0 := hmf 0; have h1 := hmf 1; have h2 := hmf 2
    have hk0 := sq_nonneg (k 0 : ℝ)
    have hk1 := sq_nonneg (k 1 : ℝ)
    have hk2 := sq_nonneg (k 2 : ℝ)
    nlinarith
  set p0 : ℝ := (1 + (k 0 : ℝ) ^ 2) ^ (2 / 3 : ℝ)
  set p1 : ℝ := (1 + (k 1 : ℝ) ^ 2) ^ (2 / 3 : ℝ)
  set p2 : ℝ := (1 + (k 2 : ℝ) ^ 2) ^ (2 / 3 : ℝ)
  have hp0 : 0 < p0 := Real.rpow_pos_of_pos (by linarith [sq_nonneg (k 0 : ℝ)]) _
  have hp1 : 0 < p1 := Real.rpow_pos_of_pos (by linarith [sq_nonneg (k 1 : ℝ)]) _
  have hp2 : 0 < p2 := Real.rpow_pos_of_pos (by linarith [sq_nonneg (k 2 : ℝ)]) _
  have hsq_amgm : p0 * (p1 * p2) ≤ s ^ 2 := by
    have hle := rpow_two_thirds_prod_le
      (a0 := 1 + (k 0 : ℝ) ^ 2) (a1 := 1 + (k 1 : ℝ) ^ 2) (a2 := 1 + (k 2 : ℝ) ^ 2)
      (by linarith [sq_nonneg (k 0 : ℝ)]) (by linarith [sq_nonneg (k 1 : ℝ)])
      (by linarith [sq_nonneg (k 2 : ℝ)])
    have hseq : 1 + (k 0 : ℝ) ^ 2 + (1 + (k 1 : ℝ) ^ 2) + (1 + (k 2 : ℝ) ^ 2) - 2 = s := by
      simp only [s]; ring
    rwa [hseq] at hle
  have hprod_pos : 0 < c1 ^ 2 * (p0 * (p1 * p2)) :=
    mul_pos (sq_pos_of_pos hc1_pos) (mul_pos hp0 (mul_pos hp1 hp2))
  have hden_le : c1 ^ 2 * (p0 * (p1 * p2)) ≤ modeWeight L₁ L₂ h 2 k := by
    rw [modeWeight_def]
    calc c1 ^ 2 * (p0 * (p1 * p2))
        ≤ c1 ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hsq_amgm (sq_nonneg _)
      _ = (c1 * s) ^ 2 := by rw [mul_pow]
      _ ≤ (1 + modeFreqSq L₁ L₂ h k) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc1_pos.le hs_nn) hlow1 2
  calc (modeWeight L₁ L₂ h 2 k)⁻¹
      ≤ (c1 ^ 2 * (p0 * (p1 * p2)))⁻¹ := inv_anti₀ hprod_pos hden_le
    _ = (c1 ^ 2)⁻¹ * (p0⁻¹ * (p1⁻¹ * p2⁻¹)) := by simp only [mul_inv]

theorem summable_inv_modeWeight_two {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    Summable (fun k : Mode3 ↦ (modeWeight L₁ L₂ h 2 k)⁻¹) := by
  have hf1_nn : ∀ n : ℤ, 0 ≤ ((1 + (n : ℝ) ^ 2) ^ (2 / 3 : ℝ))⁻¹ :=
    fun n ↦ inv_nonneg.mpr (Real.rpow_nonneg (by linarith [sq_nonneg (n : ℝ)]) _)
  have hsum_mode := summable_mode3_prod hf1_nn summable_int_inv_one_add_sq_rpow
  set c0 : ℝ := min (2 * Real.pi / boxPeriod L₁ L₂ h 0)
    (min (2 * Real.pi / boxPeriod L₁ L₂ h 1) (2 * Real.pi / boxPeriod L₁ L₂ h 2))
  have hc0_pos : 0 < c0 :=
    lt_min (div_pos Real.two_pi_pos (boxPeriod_pos hL₁ hL₂ hh 0))
      (lt_min (div_pos Real.two_pi_pos (boxPeriod_pos hL₁ hL₂ hh 1))
        (div_pos Real.two_pi_pos (boxPeriod_pos hL₁ hL₂ hh 2)))
  have hc0_le : ∀ j : Fin 3, c0 ≤ 2 * Real.pi / boxPeriod L₁ L₂ h j := fun j ↦ by
    fin_cases j
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set c1 : ℝ := min 1 (c0 ^ 2)
  have hc1_pos : 0 < c1 := lt_min zero_lt_one (sq_pos_of_pos hc0_pos)
  refine Summable.of_nonneg_of_le (fun k ↦ inv_nonneg.mpr (modeWeight_pos 2 k).le)
    (modeWeight_two_inv_le hc0_pos hc1_pos (min_le_left _ _) (min_le_right _ _) hc0_le)
    (hsum_mode.mul_left (c1 ^ 2)⁻¹)

theorem summable_norm_of_summable_modeWeight_two {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {a : Mode3 → ℂ}
    (ha : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2)) :
    Summable (fun k : Mode3 ↦ ‖a k‖) := by
  have hinv := summable_inv_modeWeight_two hL₁ hL₂ hh
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((ha.add hinv).mul_left (1 / 2 : ℝ))
  have hw_pos : 0 < modeWeight L₁ L₂ h 2 k := modeWeight_pos 2 k
  have hsq : 0 ≤ (Real.sqrt (modeWeight L₁ L₂ h 2 k) * ‖a k‖ -
      (Real.sqrt (modeWeight L₁ L₂ h 2 k))⁻¹) ^ 2 := sq_nonneg _
  have h1 : (Real.sqrt (modeWeight L₁ L₂ h 2 k) * ‖a k‖) ^ 2 =
      modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw_pos.le]
  have h2 : ((Real.sqrt (modeWeight L₁ L₂ h 2 k))⁻¹) ^ 2 = (modeWeight L₁ L₂ h 2 k)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hw_pos.le]
  have h3 : Real.sqrt (modeWeight L₁ L₂ h 2 k) * (Real.sqrt (modeWeight L₁ L₂ h 2 k))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hw_pos).ne'
  nlinarith

end ModeCubesAndSummability

/-! ### 2. Extended-box covering and periodic `Hˢ` norm bound -/

section ExtendedBoxBounds

private lemma integrableOn_and_setIntegral_biUnion_finset_le {ι : Type*}
    (s : Finset ι) {t : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (ht : ∀ i ∈ s, MeasurableSet (t i))
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg_int : ∀ i ∈ s, IntegrableOn g (t i) volume) :
    IntegrableOn g (⋃ i ∈ s, t i) volume ∧
      ∫ x in ⋃ i ∈ s, t i, g x ≤ ∑ i ∈ s, ∫ x in t i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have ht_s : ∀ i ∈ s, MeasurableSet (t i) := fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    have hg_s : ∀ i ∈ s, IntegrableOn g (t i) volume :=
      fun i hi ↦ hg_int i (Finset.mem_insert_of_mem hi)
    obtain ⟨hU_int, hU_le⟩ := ih ht_s hg_s
    have ha_int : IntegrableOn g (t a) volume := hg_int a (Finset.mem_insert_self a s)
    have ha_meas : MeasurableSet (t a) := ht a (Finset.mem_insert_self a s)
    have hU_meas : MeasurableSet (⋃ i ∈ s, t i) := Finset.measurableSet_biUnion s ht_s
    have hbi : (⋃ i ∈ insert a s, t i) = t a ∪ (⋃ i ∈ s, t i) := by
      ext x; simp
    rw [hbi, Finset.sum_insert ha]
    refine ⟨ha_int.union hU_int, ?_⟩
    have hsplit : t a ∪ (⋃ i ∈ s, t i) = t a ∪ ((⋃ i ∈ s, t i) \ t a) := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [hsplit, setIntegral_union disjoint_sdiff_self_right (hU_meas.diff ha_meas) ha_int
      (hU_int.mono_set Set.sdiff_subset)]
    have hdiff_le : ∫ x in (⋃ i ∈ s, t i) \ t a, g x ≤ ∫ x in ⋃ i ∈ s, t i, g x :=
      setIntegral_mono_set hU_int (ae_of_all _ hg_nn) Set.sdiff_subset.eventuallySubset
    linarith

private lemma volume_closure_periodicBox_sdiff (L₁ L₂ h : ℝ) :
    (closure (periodicBox L₁ L₂ h) : Set (EuclideanSpace ℝ (Fin 3)))
      =ᵐ[volume] periodicBox L₁ L₂ h := by
  let Bcl : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 ∈ Icc 0 L₁ ∧ x 1 ∈ Icc 0 L₂ ∧ x 2 ∈ Icc (-h) h}
  have hBcl_closed : IsClosed Bcl :=
    (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))
  have hcl : closure (periodicBox L₁ L₂ h) ⊆ Bcl := by
    refine closure_minimal (fun x hx ↦ ?_) hBcl_closed
    rw [mem_periodicBox] at hx
    exact ⟨Ioo_subset_Icc_self hx.1.1, Ioo_subset_Icc_self hx.1.2, Ioo_subset_Icc_self hx.2⟩
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hpre_open : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        periodicBox L₁ L₂ h = Set.univ.pi ![Ioo 0 L₁, Ioo 0 L₂, Ioo (-h) h] := by
    ext v
    simp only [mem_preimage, mem_periodicBox, mem_univ_pi]
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩ j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · intro hv
      exact ⟨⟨hv 0, hv 1⟩, hv 2⟩
  have hpre_cl : (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        Bcl = Set.univ.pi ![Icc 0 L₁, Icc 0 L₂, Icc (-h) h] := by
    ext v
    simp only [Bcl, mem_preimage, mem_ofPred_eq, mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · intro hv
      exact ⟨hv 0, hv 1, hv 2⟩
  have hvol_eq : volume Bcl = volume (periodicBox L₁ L₂ h) := by
    rw [← hmp.measure_preimage hBcl_closed.measurableSet.nullMeasurableSet,
      ← hmp.measure_preimage (isOpen_periodicBox L₁ L₂ h).measurableSet.nullMeasurableSet,
      hpre_cl, hpre_open, volume_pi_pi, volume_pi_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    fin_cases j <;> simp [Real.volume_Ioo, Real.volume_Icc]
  have hfin : volume (periodicBox L₁ L₂ h) ≠ ⊤ := (volume_periodicBox_lt_top L₁ L₂ h).ne
  have hsub : periodicBox L₁ L₂ h ⊆ closure (periodicBox L₁ L₂ h) := subset_closure
  have hvol_cl : volume (closure (periodicBox L₁ L₂ h)) = volume (periodicBox L₁ L₂ h) :=
    le_antisymm ((measure_mono hcl).trans_eq hvol_eq) (measure_mono hsub)
  have hdiff0 : volume (closure (periodicBox L₁ L₂ h) \ periodicBox L₁ L₂ h) = 0 := by
    rw [measure_sdiff hsub (isOpen_periodicBox L₁ L₂ h).measurableSet.nullMeasurableSet hfin,
      hvol_cl, tsub_self]
  exact (ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub]; simp, hdiff0⟩).symm

private lemma extPeriodicBox_subset_biUnion_modeBox_one {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) :
    extPeriodicBox L₁ L₂ h ⊆
      ⋃ m ∈ modeBox 1, (fun x ↦ x + boxShift L₁ L₂ h m) ''
        closure (periodicBox L₁ L₂ h) := by
  intro x hx
  rw [mem_extPeriodicBox] at hx
  rcases hx with ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, ⟨h2a, h2b⟩⟩
  let m0 : ℤ := if x 0 ≤ 0 then -1 else if x 0 ≤ L₁ then 0 else 1
  let m1 : ℤ := if x 1 ≤ 0 then -1 else if x 1 ≤ L₂ then 0 else 1
  let m2 : ℤ := if x 2 < -h then -1 else if x 2 ≤ h then 0 else 1
  let m : Mode3 := ![m0, m1, m2]
  have hm : m ∈ modeBox 1 := by
    rw [mem_modeBox_iff]
    intro j
    fin_cases j
    · dsimp [m, m0]; split_ifs <;> omega
    · dsimp [m, m1]; split_ifs <;> omega
    · dsimp [m, m2]; split_ifs <;> omega
  refine Set.mem_iUnion₂.mpr ⟨m, hm, x - boxShift L₁ L₂ h m, ?_, sub_add_cancel x _⟩
  let y : EuclideanSpace ℝ (Fin 3) := x - boxShift L₁ L₂ h m
  have hy0 : 0 ≤ y 0 ∧ y 0 ≤ L₁ := by
    change 0 ≤ x 0 - (m0 : ℝ) * L₁ ∧ x 0 - (m0 : ℝ) * L₁ ≤ L₁
    dsimp [m0]; split_ifs <;> constructor <;> push_cast <;> linarith
  have hy1 : 0 ≤ y 1 ∧ y 1 ≤ L₂ := by
    change 0 ≤ x 1 - (m1 : ℝ) * L₂ ∧ x 1 - (m1 : ℝ) * L₂ ≤ L₂
    dsimp [m1]; split_ifs <;> constructor <;> push_cast <;> linarith
  have hy2 : -h ≤ y 2 ∧ y 2 ≤ h := by
    change -h ≤ x 2 - (m2 : ℝ) * (2 * h) ∧ x 2 - (m2 : ℝ) * (2 * h) ≤ h
    dsimp [m2]; split_ifs <;> constructor <;> push_cast <;> linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (ε / 4) (min (L₁ / 4) (min (L₂ / 4) (h / 4)))
  have hδ_pos : 0 < δ := by positivity
  let z0 : ℝ := if y 0 < L₁ / 2 then y 0 + δ else y 0 - δ
  let z1 : ℝ := if y 1 < L₂ / 2 then y 1 + δ else y 1 - δ
  let z2 : ℝ := if y 2 < 0 then y 2 + δ else y 2 - δ
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![z0, z1, z2]
  have hz0 : z 0 = z0 := rfl
  have hz1 : z 1 = z1 := rfl
  have hz2 : z 2 = z2 := rfl
  have hδ_e : δ ≤ ε / 4 := min_le_left _ _
  have hδ_0 : δ ≤ L₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_1 : δ ≤ L₂ / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_2 : δ ≤ h / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨z, ?_, ?_⟩
  · rw [mem_periodicBox]
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
    · rw [hz0]; dsimp [z0]; split_ifs <;> linarith
    · rw [hz0]; dsimp [z0]; split_ifs <;> linarith
    · rw [hz1]; dsimp [z1]; split_ifs <;> linarith
    · rw [hz1]; dsimp [z1]; split_ifs <;> linarith
    · rw [hz2]; dsimp [z2]; split_ifs <;> linarith
    · rw [hz2]; dsimp [z2]; split_ifs <;> linarith
  · rw [dist_eq_norm]
    have hnorm_sq : ‖y - z‖ ^ 2 ≤ 3 * δ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      have hd0 : ‖(y - z) 0‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.sub_apply, hz0, Real.norm_eq_abs, sq_abs]
        dsimp [z0]; split_ifs <;> ring
      have hd1 : ‖(y - z) 1‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.sub_apply, hz1, Real.norm_eq_abs, sq_abs]
        dsimp [z1]; split_ifs <;> ring
      have hd2 : ‖(y - z) 2‖ ^ 2 = δ ^ 2 := by
        rw [PiLp.sub_apply, hz2, Real.norm_eq_abs, sq_abs]
        dsimp [z2]; split_ifs <;> ring
      linarith
    have hlt_sq : ‖y - z‖ ^ 2 < ε ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt_sq

theorem setIntegral_extPeriodicBox_le_mul_periodicBox {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_per : IsBoxPeriodic L₁ L₂ h g) :
    ∫ x in extPeriodicBox L₁ L₂ h, g x ≤
      27 * ∫ x in periodicBox L₁ L₂ h, g x := by
  let t : Mode3 → Set (EuclideanSpace ℝ (Fin 3)) :=
    fun m ↦ (fun x ↦ x + boxShift L₁ L₂ h m) '' closure (periodicBox L₁ L₂ h)
  have ht_comp : ∀ m, IsCompact (t m) := fun m ↦
    (isBounded_periodicBox L₁ L₂ h).isCompact_closure.image (continuous_id.add continuous_const)
  have ht_meas : ∀ m ∈ modeBox 1, MeasurableSet (t m) := fun m _ ↦
    (ht_comp m).isClosed.measurableSet
  have ht_int : ∀ m ∈ modeBox 1, IntegrableOn g (t m) volume := fun m _ ↦
    hg_cont.continuousOn.integrableOn_compact (ht_comp m)
  have hsub := extPeriodicBox_subset_biUnion_modeBox_one hL₁ hL₂ hh
  obtain ⟨hu_int, hsum⟩ :=
    integrableOn_and_setIntegral_biUnion_finset_le (modeBox 1) ht_meas hg_nn ht_int
  have hmono : ∫ x in extPeriodicBox L₁ L₂ h, g x ≤ ∫ x in ⋃ m ∈ modeBox 1, t m, g x :=
    setIntegral_mono_set hu_int (ae_of_all _ hg_nn) hsub.eventuallySubset
  have hterm : ∀ m ∈ modeBox 1, ∫ x in t m, g x = ∫ x in periodicBox L₁ L₂ h, g x := by
    intro m _
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + boxShift L₁ L₂ h m)
        volume volume := measurePreserving_add_right volume (boxShift L₁ L₂ h m)
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + boxShift L₁ L₂ h m) :=
      (Homeomorph.addRight (boxShift L₁ L₂ h m)).measurableEmbedding
    have hpre : (fun x ↦ x + boxShift L₁ L₂ h m) ⁻¹' (t m) = closure (periodicBox L₁ L₂ h) := by
      ext x
      simp [t]
    rw [← hmp.setIntegral_preimage_emb hemb g (t m), hpre]
    simp_rw [hg_per.add_boxShift m]
    exact setIntegral_congr_set (volume_closure_periodicBox_sdiff L₁ L₂ h)
  have hcard : ((modeBox 1).card : ℝ) = 27 := by
    simp [modeBox, Fintype.card_piFinset]
  calc ∫ x in extPeriodicBox L₁ L₂ h, g x
      ≤ ∫ x in ⋃ m ∈ modeBox 1, t m, g x := hmono
    _ ≤ ∑ m ∈ modeBox 1, ∫ x in t m, g x := hsum
    _ = ∑ _m ∈ modeBox 1, ∫ x in periodicBox L₁ L₂ h, g x := Finset.sum_congr rfl hterm
    _ = 27 * ∫ x in periodicBox L₁ L₂ h, g x := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]

private def classicalIterDeriv :
    (m : ℕ) → (Fin m → Fin 3) → (EuclideanSpace ℝ (Fin 3) → ℝ) →
      (EuclideanSpace ℝ (Fin 3) → ℝ)
  | 0, _, f => f
  | m + 1, α, f => fun x ↦
      fderiv ℝ (classicalIterDeriv m (α ∘ Fin.succ) f) x (EuclideanSpace.single (α 0) (1 : ℝ))

private lemma classicalIterDeriv_contDiff {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (m : ℕ) (α : Fin m → Fin 3), ContDiff ℝ ∞ (classicalIterDeriv m α f)
  | 0, _ => hf
  | m + 1, α =>
    ((classicalIterDeriv_contDiff hf m (α ∘ Fin.succ)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const

private lemma classicalIterDeriv_isBoxPeriodic {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsBoxPeriodic L₁ L₂ h f) :
    ∀ (m : ℕ) (α : Fin m → Fin 3), IsBoxPeriodic L₁ L₂ h (classicalIterDeriv m α f)
  | 0, _ => hper
  | m + 1, α => by
    have hcd := classicalIterDeriv_contDiff hf m (α ∘ Fin.succ)
    have hih := classicalIterDeriv_isBoxPeriodic hf hper m (α ∘ Fin.succ)
    have hshift : ∀ (v : EuclideanSpace ℝ (Fin 3)),
        (∀ x, classicalIterDeriv m (α ∘ Fin.succ) f (x + v) =
          classicalIterDeriv m (α ∘ Fin.succ) f x) →
        ∀ x, classicalIterDeriv (m + 1) α f (x + v) = classicalIterDeriv (m + 1) α f x := by
      intro v hv x
      have hfd := ((hcd.differentiable (by simp)).differentiableAt (x := x + v)).hasFDerivAt
      have hcomp := hfd.comp x ((hasFDerivAt_id x).add_const v)
      have heq : (classicalIterDeriv m (α ∘ Fin.succ) f ∘ fun y ↦ id y + v) =
          classicalIterDeriv m (α ∘ Fin.succ) f := funext hv
      rw [heq] at hcomp
      have hfdeq := hcomp.fderiv
      simp only [ContinuousLinearMap.comp_id] at hfdeq
      change fderiv ℝ (classicalIterDeriv m (α ∘ Fin.succ) f) (x + v) _ =
        fderiv ℝ (classicalIterDeriv m (α ∘ Fin.succ) f) x _
      rw [hfdeq]
    refine ⟨hshift _ hih.1, hshift _ hih.2.1, hshift _ hih.2.2⟩

private lemma weakIterDeriv_ae_eq_classicalIterDeriv {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (m : ℕ) (α : Fin m → Fin 3),
      weakIterDeriv Ω m α f =ᵐ[volume.restrict Ω] classicalIterDeriv m α f
  | 0, _ => Filter.EventuallyEq.rfl
  | m + 1, α => by
    have hih := weakIterDeriv_ae_eq_classicalIterDeriv hΩ hbdd hf m (α ∘ Fin.succ)
    rw [weakIterDeriv_succ, weakPartialDeriv_congr_ae (α 0) hih]
    exact weakPartialDeriv_eq_fderiv_ae_of_contDiff hΩ hbdd (α 0)
      (classicalIterDeriv_contDiff hf m (α ∘ Fin.succ))

theorem domainHkNormSq_ext_le_mul_fourierHkSq {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (s : ℕ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) (hper : IsBoxPeriodic L₁ L₂ h f) :
    domainHkNormSq (extPeriodicBox L₁ L₂ h) s f ≤
      27 * fourierHkSq L₁ L₂ h s (perFourierCoeff L₁ L₂ h f) := by
  have hu : MemPeriodicDomainHk L₁ L₂ h s f := memPeriodicDomainHk_of_contDiff L₁ L₂ h s hf
  refine (domainHkNormSq_le_sum_weakIterDeriv s hu.2).trans ?_
  have hstep : ∀ m ∈ Finset.range (s + 1),
      ∑ α : Fin m → Fin 3,
          ∫ x in extPeriodicBox L₁ L₂ h, weakIterDeriv (extPeriodicBox L₁ L₂ h) m α f x ^ 2 ≤
        27 * ∑ α : Fin m → Fin 3,
          ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α f x ^ 2 := by
    intro m _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ ↦ ?_
    have hae_ext := weakIterDeriv_ae_eq_classicalIterDeriv (isOpen_extPeriodicBox L₁ L₂ h)
      (isBounded_extPeriodicBox L₁ L₂ h) hf m α
    have hae_box := weakIterDeriv_ae_eq_classicalIterDeriv (isOpen_periodicBox L₁ L₂ h)
      (isBounded_periodicBox L₁ L₂ h) hf m α
    have h1 : ∫ x in extPeriodicBox L₁ L₂ h, weakIterDeriv (extPeriodicBox L₁ L₂ h) m α f x ^ 2 =
        ∫ x in extPeriodicBox L₁ L₂ h, classicalIterDeriv m α f x ^ 2 :=
      integral_congr_ae (hae_ext.mono fun _ hx ↦ by dsimp only; rw [hx])
    have h2 : ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α f x ^ 2 =
        ∫ x in periodicBox L₁ L₂ h, classicalIterDeriv m α f x ^ 2 :=
      integral_congr_ae (hae_box.mono fun _ hx ↦ by dsimp only; rw [hx])
    rw [h1, h2]
    have hcd := classicalIterDeriv_contDiff hf m α
    have hgp := classicalIterDeriv_isBoxPeriodic hf hper m α
    have hsq_per : IsBoxPeriodic L₁ L₂ h (fun x ↦ classicalIterDeriv m α f x ^ 2) :=
      ⟨fun x ↦ by dsimp only; rw [hgp.1 x],
       fun x ↦ by dsimp only; rw [hgp.2.1 x],
       fun x ↦ by dsimp only; rw [hgp.2.2 x]⟩
    exact setIntegral_extPeriodicBox_le_mul_periodicBox hL₁ hL₂ hh
      (hcd.continuous.pow 2) (fun _ ↦ sq_nonneg _) hsq_per
  calc ∑ m ∈ Finset.range (s + 1),
          ∑ α : Fin m → Fin 3,
            ∫ x in extPeriodicBox L₁ L₂ h, weakIterDeriv (extPeriodicBox L₁ L₂ h) m α f x ^ 2
      ≤ ∑ m ∈ Finset.range (s + 1),
          27 * ∑ α : Fin m → Fin 3,
            ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α f x ^ 2 :=
        Finset.sum_le_sum hstep
    _ = 27 * ∑ m ∈ Finset.range (s + 1),
          ∑ α : Fin m → Fin 3,
            ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α f x ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ 27 * fourierHkSq L₁ L₂ h s (perFourierCoeff L₁ L₂ h f) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hterm : ∀ m ∈ Finset.range (s + 1),
            ∑ α : Fin m → Fin 3,
                ∫ x in periodicBox L₁ L₂ h, weakIterDeriv (periodicBox L₁ L₂ h) m α f x ^ 2 =
              boxVolume L₁ L₂ h *
                ∑' ξ : Mode3, (modeFreqSq L₁ L₂ h ξ) ^ m * ‖perFourierCoeff L₁ L₂ h f ξ‖ ^ 2 :=
          fun m hm ↦ sum_setIntegral_sq_weakIterDeriv_eq hL₁ hL₂ hh
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper.isBoxPeriodicAE
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, fourierHkSq_def]
        refine mul_le_mul_of_nonneg_left ?_ (boxVolume_pos hL₁ hL₂ hh).le
        rw [← Summable.tsum_finsetSum fun m hm ↦
          (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper.isBoxPeriodicAE).summable]
        refine Summable.tsum_le_tsum (fun ξ ↦ ?_) ?_
          (summable_modeWeight_perFourierCoeff hL₁ hL₂ hh hu hper.isBoxPeriodicAE)
        · rw [← Finset.sum_mul, modeWeight_def]
          exact mul_le_mul_of_nonneg_right
            (sum_pow_le_one_add_pow s (modeFreqSq_nonneg ξ)) (sq_nonneg _)
        · exact summable_sum fun m hm ↦
            (hasSum_modeFreqSq_pow_perFourierCoeff hL₁ hL₂ hh
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hu hper.isBoxPeriodicAE).summable

end ExtendedBoxBounds

/-! ### 3. General `Wkp` Fourier synthesis and uniform `H²` evaluation -/

section FourierSynthesis

private lemma fourierPoly_sub_sdiff {L₁ L₂ h : ℝ} {s t : Finset Mode3} (hst : s ⊆ t)
    (a : Mode3 → ℂ) :
    fourierPoly L₁ L₂ h t a - fourierPoly L₁ L₂ h s a = fourierPoly L₁ L₂ h (t \ s) a := by
  ext x
  simp only [Pi.sub_apply, fourierPoly_def, ← Complex.sub_re]
  congr 1
  rw [Finset.sum_sdiff_eq_sub hst]

private lemma cauchySeq_of_norm_sq_le_sum_sdiff {E : Type*} [SeminormedAddCommGroup E]
    {u : ℕ → E} {w : Mode3 → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw_sum : Summable w)
    (hdiff : ∀ {M N : ℕ}, M ≤ N → ‖u N - u M‖ ^ 2 ≤ C * ∑ k ∈ modeBox N \ modeBox M, w k) :
    CauchySeq u := by
  have hS_cauchy : CauchySeq (fun N : ℕ ↦ ∑ k ∈ modeBox N, w k) :=
    (tendsto_sum_modeBox hw_sum).cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ : ℝ := ε ^ 2 / (C + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hS_cauchy δ hδ
  refine ⟨N₀, fun m hm n hn ↦ ?_⟩
  have hbound : ∀ {i j : ℕ}, N₀ ≤ i → N₀ ≤ j → i ≤ j → dist (u j) (u i) < ε := by
    intro i j hi hj hij
    rw [dist_eq_norm]
    have h1 := hdiff hij
    rw [Finset.sum_sdiff_eq_sub (modeBox_mono hij)] at h1
    have h2 := hN₀ j hj i hi
    rw [Real.dist_eq] at h2
    have hsum_le : ∑ k ∈ modeBox j, w k - ∑ k ∈ modeBox i, w k < δ :=
      (le_abs_self _).trans_lt h2
    have hmul : C * δ < ε ^ 2 := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hε]
    have hsq : ‖u j - u i‖ ^ 2 < ε ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  rcases le_total m n with hmn | hnm
  · rw [dist_comm]; exact hbound hm hn hmn
  · exact hbound hn hm hnm

private lemma ae_eq_of_tendsto_setIntegral_sq {S : Set (EuclideanSpace ℝ (Fin 3))}
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {p : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) (hg : MemLp g 2 (volume.restrict S))
    (hp : ∀ N, MemLp (p N) 2 (volume.restrict S))
    (hlim_f : Tendsto (fun N ↦ ∫ x in S, (p N x - f x) ^ 2) atTop (𝓝 0))
    (hlim_g : Tendsto (fun N ↦ ∫ x in S, (p N x - g x) ^ 2) atTop (𝓝 0)) :
    f =ᵐ[volume.restrict S] g := by
  have hint_le : ∀ N : ℕ,
      ∫ x in S, (f x - g x) ^ 2 ≤
        2 * (∫ x in S, (p N x - f x) ^ 2) + 2 * (∫ x in S, (p N x - g x) ^ 2) := fun N ↦ by
    have h1 : Integrable (fun x ↦ 2 * (p N x - f x) ^ 2) (volume.restrict S) := by
      simpa only [Pi.sub_apply] using (hp N |>.sub hf).integrable_sq.const_mul 2
    have h2 : Integrable (fun x ↦ 2 * (p N x - g x) ^ 2) (volume.restrict S) := by
      simpa only [Pi.sub_apply] using (hp N |>.sub hg).integrable_sq.const_mul 2
    have hfg : Integrable (fun x ↦ (f x - g x) ^ 2) (volume.restrict S) := by
      simpa only [Pi.sub_apply] using (hf.sub hg).integrable_sq
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add h1 h2]
    refine integral_mono_ae hfg (h1.add h2) (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((p N x - f x) + (p N x - g x))]
  have hle0 : ∫ x in S, (f x - g x) ^ 2 ≤ 0 :=
    ge_of_tendsto (by simpa using (hlim_f.const_mul 2).add (hlim_g.const_mul 2))
      (Filter.Eventually.of_forall hint_le)
  have hge0 : 0 ≤ ∫ x in S, (f x - g x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hfg_int : Integrable (fun x ↦ (f x - g x) ^ 2) (volume.restrict S) := by
    simpa only [Pi.sub_apply] using (hf.sub hg).integrable_sq
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hfg_int).mp (le_antisymm hle0 hge0)
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- General Fourier synthesis into `MemPeriodicDomainHk L₁ L₂ h s` for any Sobolev order `s : ℕ`. -/
theorem exists_memPeriodicDomainHk_of_summable_modeWeight {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (s : ℕ) {a : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_sum : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2)) :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ,
      MemPeriodicDomainHk L₁ L₂ h s u ∧
      IsBoxPeriodicAE L₁ L₂ h u ∧
      (∀ k : Mode3, perFourierCoeff L₁ L₂ h u k = a k) ∧
      Tendsto (fun N : ℕ ↦
          ∫ x in extPeriodicBox L₁ L₂ h, (fourierPoly L₁ L₂ h (modeBox N) a x - u x) ^ 2)
        atTop (𝓝 0) := by
  let p : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ := fun N ↦ fourierPoly L₁ L₂ h (modeBox N) a
  have hp_cd : ∀ N, ContDiff ℝ ∞ (p N) := fun N ↦ contDiff_fourierPoly (modeBox N) a
  have hp_per : ∀ N, IsBoxPeriodic L₁ L₂ h (p N) := fun N ↦
    isBoxPeriodic_fourierPoly hL₁.ne' hL₂.ne' hh.ne' (modeBox N) a
  let Ωext : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨extPeriodicBox L₁ L₂ h, isOpen_extPeriodicBox L₁ L₂ h⟩
  let Ωbox : Opens (EuclideanSpace ℝ (Fin 3)) :=
    ⟨periodicBox L₁ L₂ h, isOpen_periodicBox L₁ L₂ h⟩
  have hW_ex : ∀ N, ∃ W : Wkp volume Ωext 2 s,
      (Wkp.value s W : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)]
        p N := fun N ↦
    (memDomainHk_iff_of_isOpen (isOpen_extPeriodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_of_contDiff L₁ L₂ h s (hp_cd N)).2
  let W : ℕ → Wkp volume Ωext 2 s := fun N ↦ (hW_ex N).choose
  have hW_val : ∀ N, (Wkp.value s (W N) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] p N := fun N ↦ (hW_ex N).choose_spec
  have hV_ex : ∀ N, ∃ V : Wkp volume Ωbox 2 s,
      (Wkp.value s V : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict (periodicBox L₁ L₂ h)]
        p N := fun N ↦
    (memDomainHk_iff_of_isOpen (isOpen_periodicBox L₁ L₂ h)).mp
      (memPeriodicDomainHk_of_contDiff L₁ L₂ h s (hp_cd N)).1
  let V : ℕ → Wkp volume Ωbox 2 s := fun N ↦ (hV_ex N).choose
  have hV_val : ∀ N, (Wkp.value s (V N) : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] p N := fun N ↦ (hV_ex N).choose_spec
  have hdiff_bound : ∀ {M N : ℕ}, M ≤ N →
      ‖W N - W M‖ ^ 2 ≤ (27 * boxVolume L₁ L₂ h) *
          ∑ k ∈ modeBox N \ modeBox M, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 ∧
      ‖V N - V M‖ ^ 2 ≤ boxVolume L₁ L₂ h *
          ∑ k ∈ modeBox N \ modeBox M, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := by
    intro M N hMN
    have hsub_eq : p N - p M = fourierPoly L₁ L₂ h (modeBox N \ modeBox M) a :=
      fourierPoly_sub_sdiff (modeBox_mono hMN) a
    have hsym : ∀ k ∈ modeBox N \ modeBox M, -k ∈ modeBox N \ modeBox M := by
      intro k hk
      rw [Finset.mem_sdiff] at hk ⊢
      exact ⟨neg_mem_modeBox hk.1, fun hneg ↦ hk.2 (by simpa using neg_mem_modeBox hneg)⟩
    have hfc : ∀ k : Mode3, perFourierCoeff L₁ L₂ h (p N - p M) k =
        if k ∈ modeBox N \ modeBox M then a k else 0 := fun k ↦ by
      rw [hsub_eq]
      exact perFourierCoeff_fourierPoly hL₁ hL₂ hh hsym ha_herm k
    have hfhk : fourierHkSq L₁ L₂ h s (perFourierCoeff L₁ L₂ h (p N - p M)) =
        boxVolume L₁ L₂ h *
          ∑ k ∈ modeBox N \ modeBox M, modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 := by
      rw [fourierHkSq_def]
      congr 1
      have hfn : (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k *
            ‖perFourierCoeff L₁ L₂ h (p N - p M) k‖ ^ 2) =
          fun k ↦ if k ∈ modeBox N \ modeBox M then modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2 else 0 := by
        ext k; rw [hfc k]; split_ifs <;> simp
      rw [hfn, tsum_eq_sum (s := modeBox N \ modeBox M) (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hWsub : (Wkp.value s (W N - W M) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] p N - p M := by
      rw [show W N - W M = W N + (-1 : ℝ) • W M by rw [sub_eq_add_neg, neg_one_smul],
        Wkp.value_add, Wkp.value_smul]
      filter_upwards [Lp.coeFn_add (Wkp.value s (W N)) _,
        Lp.coeFn_smul (-1 : ℝ) (Wkp.value s (W M)), hW_val N, hW_val M] with x hadd hsm hN hM
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hadd hsm ⊢
      rw [hadd, hsm, hN, hM]; ring
    have hVsub : (Wkp.value s (V N - V M) : EuclideanSpace ℝ (Fin 3) → ℝ)
        =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] p N - p M := by
      rw [show V N - V M = V N + (-1 : ℝ) • V M by rw [sub_eq_add_neg, neg_one_smul],
        Wkp.value_add, Wkp.value_smul]
      filter_upwards [Lp.coeFn_add (Wkp.value s (V N)) _,
        Lp.coeFn_smul (-1 : ℝ) (Wkp.value s (V M)), hV_val N, hV_val M] with x hadd hsm hN hM
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hadd hsm ⊢
      rw [hadd, hsm, hN, hM]; ring
    have hcd_sub : ContDiff ℝ ∞ (p N - p M) := by
      rw [hsub_eq]; exact contDiff_fourierPoly _ a
    have hper_sub : IsBoxPeriodic L₁ L₂ h (p N - p M) := by
      rw [hsub_eq]; exact isBoxPeriodic_fourierPoly hL₁.ne' hL₂.ne' hh.ne' _ a
    constructor
    · rw [← domainHkNormSq_eq_norm_sq (hΩ := isOpen_extPeriodicBox L₁ L₂ h) (W N - W M) hWsub,
        mul_assoc, ← hfhk]
      exact domainHkNormSq_ext_le_mul_fourierHkSq hL₁ hL₂ hh s hcd_sub hper_sub
    · rw [← domainHkNormSq_eq_norm_sq (hΩ := isOpen_periodicBox L₁ L₂ h) (V N - V M) hVsub, ← hfhk]
      exact domainHkNormSq_le_fourierHkSq hL₁ hL₂ hh
        (memPeriodicDomainHk_of_contDiff L₁ L₂ h s hcd_sub) hper_sub.isBoxPeriodicAE
  have hW_cauchy : CauchySeq W :=
    cauchySeq_of_norm_sq_le_sum_sdiff (mul_nonneg (by norm_num) (boxVolume_pos hL₁ hL₂ hh).le)
      ha_sum (fun hMN ↦ (hdiff_bound hMN).1)
  have hV_cauchy : CauchySeq V :=
    cauchySeq_of_norm_sq_le_sum_sdiff (boxVolume_pos hL₁ hL₂ hh).le
      ha_sum (fun hMN ↦ (hdiff_bound hMN).2)
  obtain ⟨Wlim, hWlim⟩ := cauchySeq_tendsto_of_complete hW_cauchy
  obtain ⟨Vlim, hVlim⟩ := cauchySeq_tendsto_of_complete hV_cauchy
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := Wkp.value s Wlim
  have hvalW_lim : Tendsto (fun N ↦ Wkp.value s (W N)) atTop (𝓝 (Wkp.value s Wlim)) := by
    simpa only [Function.comp_def, Wkp.valueL_apply] using
      (Wkp.valueL s).continuous.continuousAt.tendsto.comp hWlim
  have hvalV_lim : Tendsto (fun N ↦ Wkp.value s (V N)) atTop (𝓝 (Wkp.value s Vlim)) := by
    simpa only [Function.comp_def, Wkp.valueL_apply] using
      (Wkp.valueL s).continuous.continuousAt.tendsto.comp hVlim
  have hL2_ext : Tendsto (fun N ↦ ∫ x in extPeriodicBox L₁ L₂ h, (p N x - u x) ^ 2)
      atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N ↦ ‖Wkp.value s (W N) - Wkp.value s Wlim‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hvalW_lim).pow 2
    refine hnorm.congr fun N ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value s (W N) - Wkp.value s Wlim)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Wkp.value s (W N)) (Wkp.value s Wlim), hW_val N] with x hsub hN
    rw [hsub, Pi.sub_apply, hN, Real.norm_eq_abs, sq_abs]
  have hL2_box_V : Tendsto (fun N ↦ ∫ x in periodicBox L₁ L₂ h,
        (p N x - (Wkp.value s Vlim : EuclideanSpace ℝ (Fin 3) → ℝ) x) ^ 2) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun N ↦ ‖Wkp.value s (V N) - Wkp.value s Vlim‖ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hvalV_lim).pow 2
    refine hnorm.congr fun N ↦ ?_
    rw [← Lp.integral_norm_sq_eq_norm_sq (Wkp.value s (V N) - Wkp.value s Vlim)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Wkp.value s (V N)) (Wkp.value s Vlim), hV_val N] with x hsub hN
    rw [hsub, Pi.sub_apply, hN, Real.norm_eq_abs, sq_abs]
  have hL2_box_u : Tendsto (fun N ↦ ∫ x in periodicBox L₁ L₂ h, (p N x - u x) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hL2_ext
    have hlp_p : MemLp (p N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
      (Lp.memLp (Wkp.value s (W N))).ae_eq (hW_val N)
    have hlp_u : MemLp u 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) := Lp.memLp (Wkp.value s Wlim)
    exact setIntegral_mono_set (hlp_p.sub hlp_u).integrable_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _) (periodicBox_subset_extPeriodicBox L₁ L₂ h).eventuallySubset
  have hV_eq_u : (Wkp.value s Vlim : EuclideanSpace ℝ (Fin 3) → ℝ)
      =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] u :=
    ae_eq_of_tendsto_setIntegral_sq (Lp.memLp (Wkp.value s Vlim))
      ((Lp.memLp (Wkp.value s Wlim)).mono_measure
        (Measure.restrict_mono (periodicBox_subset_extPeriodicBox L₁ L₂ h) le_rfl))
      (fun N ↦ (Lp.memLp (Wkp.value s (V N))).ae_eq (hV_val N)) hL2_box_V hL2_box_u
  have hu_per : IsBoxPeriodicAE L₁ L₂ h u := by
    intro m
    let S := extPeriodicBox L₁ L₂ h ∩ (· + boxShift L₁ L₂ h m) ⁻¹' extPeriodicBox L₁ L₂ h
    have hS_sub : S ⊆ extPeriodicBox L₁ L₂ h := Set.inter_subset_left
    have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + boxShift L₁ L₂ h m)
        volume volume := measurePreserving_add_right volume (boxShift L₁ L₂ h m)
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + boxShift L₁ L₂ h m) :=
      (Homeomorph.addRight (boxShift L₁ L₂ h m)).measurableEmbedding
    have himg : (fun x ↦ x + boxShift L₁ L₂ h m) '' S ⊆ extPeriodicBox L₁ L₂ h := by
      rintro y ⟨x, hx, rfl⟩; exact hx.2
    have hpre : (fun x ↦ x + boxShift L₁ L₂ h m) ⁻¹'
        ((fun x ↦ x + boxShift L₁ L₂ h m) '' S) = S := by ext x; simp
    have hlp_u_ext : MemLp u 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
      Lp.memLp (Wkp.value s Wlim)
    have hlp_u_S : MemLp u 2 (volume.restrict S) :=
      hlp_u_ext.mono_measure (Measure.restrict_mono hS_sub le_rfl)
    have hlp_ushift_S : MemLp (fun x ↦ u (x + boxShift L₁ L₂ h m)) 2 (volume.restrict S) := by
      have h1 : MemLp u 2 (volume.restrict ((fun x ↦ x + boxShift L₁ L₂ h m) '' S)) :=
        hlp_u_ext.mono_measure (Measure.restrict_mono himg le_rfl)
      have hmp_S : MeasurePreserving (fun x ↦ x + boxShift L₁ L₂ h m)
          (volume.restrict S) (volume.restrict ((fun x ↦ x + boxShift L₁ L₂ h m) '' S)) := by
        have h2 := hmp.restrict_preimage_emb hemb ((fun x ↦ x + boxShift L₁ L₂ h m) '' S)
        rwa [hpre] at h2
      exact h1.comp_measurePreserving hmp_S
    have hlim_S1 : Tendsto (fun N ↦ ∫ x in S, (p N x - u x) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hL2_ext
      have hlp_p : MemLp (p N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
        (Lp.memLp (Wkp.value s (W N))).ae_eq (hW_val N)
      exact setIntegral_mono_set (hlp_p.sub hlp_u_ext).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) hS_sub.eventuallySubset
    have hlim_S2 : Tendsto (fun N ↦ ∫ x in S, (p N x - u (x + boxShift L₁ L₂ h m)) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ ?_) hL2_ext
      have hlp_p : MemLp (p N) 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
        (Lp.memLp (Wkp.value s (W N))).ae_eq (hW_val N)
      have hch : ∫ x in S, (p N x - u (x + boxShift L₁ L₂ h m)) ^ 2 =
          ∫ y in (fun x ↦ x + boxShift L₁ L₂ h m) '' S, (p N y - u y) ^ 2 := by
        rw [← hmp.setIntegral_preimage_emb hemb (fun y ↦ (p N y - u y) ^ 2)
          ((fun x ↦ x + boxShift L₁ L₂ h m) '' S), hpre]
        have hS_meas : MeasurableSet S :=
          ((isOpen_extPeriodicBox L₁ L₂ h).inter
            ((isOpen_extPeriodicBox L₁ L₂ h).preimage
              (continuous_id.add continuous_const))).measurableSet
        exact setIntegral_congr_fun hS_meas fun x _ ↦ by rw [(hp_per N).add_boxShift m x]
      rw [hch]
      exact setIntegral_mono_set (hlp_p.sub hlp_u_ext).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) himg.eventuallySubset
    exact ae_eq_of_tendsto_setIntegral_sq hlp_ushift_S hlp_u_S
      (fun N ↦ ((Lp.memLp (Wkp.value s (W N))).ae_eq (hW_val N)).mono_measure
        (Measure.restrict_mono hS_sub le_rfl)) hlim_S2 hlim_S1
  have hu_coeff : ∀ k : Mode3, perFourierCoeff L₁ L₂ h u k = a k := by
    intro k
    have hlp_u : MemLp u 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      (Lp.memLp (Wkp.value s Vlim)).ae_eq hV_eq_u
    have hlim_fc : Tendsto (fun N ↦ perFourierCoeff L₁ L₂ h (p N) k) atTop
        (𝓝 (perFourierCoeff L₁ L₂ h u k)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hle : ∀ N : ℕ, ‖perFourierCoeff L₁ L₂ h (p N) k - perFourierCoeff L₁ L₂ h u k‖ ^ 2 ≤
          (boxVolume L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, (p N x - u x) ^ 2 := fun N ↦ by
        have hlp_p : MemLp (p N) 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
          (Lp.memLp (Wkp.value s (V N))).ae_eq (hV_val N)
        rw [← perFourierCoeff_sub hlp_p hlp_u k]
        have hs := hasSum_sq_perFourierCoeff hL₁ hL₂ hh (hlp_p.sub hlp_u)
        exact (hs.summable.le_tsum k (fun _ _ ↦ sq_nonneg _)).trans_eq hs.tsum_eq
      have hsq_lim : Tendsto (fun N ↦
            ‖perFourierCoeff L₁ L₂ h (p N) k - perFourierCoeff L₁ L₂ h u k‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _) hle (by simpa using hL2_box_u.const_mul _)
      have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim)
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    have hev : ∀ᶠ N in atTop, perFourierCoeff L₁ L₂ h (p N) k = a k := by
      obtain ⟨N₀, hN₀⟩ := exists_mem_modeBox k
      filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
      have hkN : k ∈ modeBox N := modeBox_mono hN hN₀
      rw [perFourierCoeff_fourierPoly hL₁ hL₂ hh (fun _ hm ↦ neg_mem_modeBox hm) ha_herm k]
      simp [hkN]
    exact tendsto_nhds_unique hlim_fc (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨u, ⟨⟨isOpen_periodicBox L₁ L₂ h, Vlim, hV_eq_u⟩,
    ⟨isOpen_extPeriodicBox L₁ L₂ h, Wlim, Filter.EventuallyEq.rfl⟩⟩, hu_per, hu_coeff, hL2_ext⟩

theorem tendstoUniformly_fourierPoly_fourierEval {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (ha_norm : Summable (fun k : Mode3 ↦ ‖a k‖)) :
    TendstoUniformly (fun N : ℕ ↦ fourierPoly L₁ L₂ h (modeBox N) a)
      (fourierEval L₁ L₂ h a) atTop := by
  have hsum_x : ∀ x : EuclideanSpace ℝ (Fin 3),
      Summable (fun k : Mode3 ↦ a k * perMode L₁ L₂ h k x) := fun x ↦
    Summable.of_norm (by simpa [norm_mul, norm_perMode] using ha_norm)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htail : Tendsto (fun N ↦ (∑' k : Mode3, ‖a k‖) - ∑ k ∈ modeBox N, ‖a k‖) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ∑' k : Mode3, ‖a k‖)).sub (tendsto_sum_modeBox ha_norm)
    rwa [sub_self] at h0
  filter_upwards [(tendsto_order.mp htail).2 ε hε] with N hN x
  rw [Real.dist_eq, fourierEval_def, fourierPoly_def, ← Complex.sub_re]
  have hsub_tsum : (∑' k : Mode3, a k * perMode L₁ L₂ h k x) -
        ∑ k ∈ modeBox N, a k * perMode L₁ L₂ h k x =
      ∑' k : {k : Mode3 // k ∉ modeBox N}, a k.1 * perMode L₁ L₂ h k.1 x := by
    have hsplit := (hsum_x x).sum_add_tsum_compl (s := modeBox N)
    exact sub_eq_of_eq_add' hsplit.symm
  have hnorm_compl : ∑' k : {k : Mode3 // k ∉ modeBox N}, ‖a k.1‖ =
      (∑' k : Mode3, ‖a k‖) - ∑ k ∈ modeBox N, ‖a k‖ :=
    sub_eq_of_eq_add' (ha_norm.sum_add_tsum_compl (s := modeBox N)).symm |>.symm
  calc |(∑' k : Mode3, a k * perMode L₁ L₂ h k x -
          ∑ k ∈ modeBox N, a k * perMode L₁ L₂ h k x).re|
      ≤ ‖∑' k : Mode3, a k * perMode L₁ L₂ h k x -
          ∑ k ∈ modeBox N, a k * perMode L₁ L₂ h k x‖ := Complex.abs_re_le_norm _
    _ = ‖∑' k : {k : Mode3 // k ∉ modeBox N}, a k.1 * perMode L₁ L₂ h k.1 x‖ := by
        rw [hsub_tsum]
    _ ≤ ∑' k : {k : Mode3 // k ∉ modeBox N}, ‖a k.1 * perMode L₁ L₂ h k.1 x‖ :=
        norm_tsum_le_tsum_norm ((hsum_x x).subtype _).norm
    _ = ∑' k : {k : Mode3 // k ∉ modeBox N}, ‖a k.1‖ := by
        refine tsum_congr fun k ↦ by rw [norm_mul, norm_perMode, mul_one]
    _ = (∑' k : Mode3, ‖a k‖) - ∑ k ∈ modeBox N, ‖a k‖ := hnorm_compl
    _ < ε := hN

theorem continuous_fourierEval {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (ha_norm : Summable (fun k : Mode3 ↦ ‖a k‖)) :
    Continuous (fourierEval L₁ L₂ h a) :=
  (tendstoUniformly_fourierPoly_fourierEval (L₁ := L₁) (L₂ := L₂) (h := h) ha_norm).continuous
    (Filter.Eventually.of_forall fun N ↦ (contDiff_fourierPoly (modeBox N) a).continuous).frequently

theorem isBoxPeriodic_fourierEval {L₁ L₂ h : ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hh : h ≠ 0)
    (a : Mode3 → ℂ) : IsBoxPeriodic L₁ L₂ h (fourierEval L₁ L₂ h a) := by
  have hmode : ∀ k, IsBoxPeriodic L₁ L₂ h (perMode L₁ L₂ h k) := isBoxPeriodic_perMode hL₁ hL₂ hh
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp only [fourierEval_def] <;> congr 1 <;> refine tsum_congr fun k ↦ ?_
  · rw [(hmode k).1 x]
  · rw [(hmode k).2.1 x]
  · rw [(hmode k).2.2 x]

theorem isEvenInZ_fourierEval {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (heven : ∀ k : Mode3, a (modeVertReflect k) = a k) :
    IsEvenInZ (fourierEval L₁ L₂ h a) := by
  intro x
  simp only [fourierEval_def]
  congr 1
  let e : Mode3 ≃ Mode3 :=
    { toFun := modeVertReflect
      invFun := modeVertReflect
      left_inv := modeVertReflect_invol
      right_inv := modeVertReflect_invol }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun k ↦ ?_
  simp only [e, Equiv.coe_fn_mk, heven k, perMode_vertReflect, modeVertReflect_invol k]

theorem isOddInZ_fourierEval {L₁ L₂ h : ℝ} {a : Mode3 → ℂ}
    (hodd : ∀ k : Mode3, a (modeVertReflect k) = -a k) :
    IsOddInZ (fourierEval L₁ L₂ h a) := by
  intro x
  simp only [fourierEval_def, ← Complex.neg_re, ← tsum_neg]
  congr 1
  let e : Mode3 ≃ Mode3 :=
    { toFun := modeVertReflect
      invFun := modeVertReflect
      left_inv := modeVertReflect_invol
      right_inv := modeVertReflect_invol }
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun k ↦ ?_
  simp only [e, Equiv.coe_fn_mk, hodd k, perMode_vertReflect, modeVertReflect_invol k, neg_mul]

private lemma memLp_two_extPeriodicBox_of_continuous {L₁ L₂ h : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    ((hf.pow 2).continuousOn.integrableOn_compact
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure |>.mono_set subset_closure)

theorem fourierEval_props {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {s : ℕ} (hs : 2 ≤ s) {a : Mode3 → ℂ}
    (ha_herm : ∀ k, a (-k) = starRingEnd ℂ (a k))
    (ha_sum : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h s k * ‖a k‖ ^ 2)) :
    MemPeriodicDomainHk L₁ L₂ h s (fourierEval L₁ L₂ h a) ∧
    Continuous (fourierEval L₁ L₂ h a) ∧
    IsBoxPeriodic L₁ L₂ h (fourierEval L₁ L₂ h a) ∧
    ∀ k : Mode3, perFourierCoeff L₁ L₂ h (fourierEval L₁ L₂ h a) k = a k := by
  have ha_sum2 : Summable (fun k : Mode3 ↦ modeWeight L₁ L₂ h 2 k * ‖a k‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (modeWeight_pos 2 k).le (sq_nonneg _))
      (fun k ↦ ?_) ha_sum
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [modeWeight_def, modeWeight_def]
    exact pow_le_pow_right₀ (by linarith [modeFreqSq_nonneg (L₁ := L₁) (L₂ := L₂) (h := h) k]) hs
  have ha_norm := summable_norm_of_summable_modeWeight_two hL₁ hL₂ hh ha_sum2
  obtain ⟨u, hu_mem, _, hu_fc, hL2_ext⟩ :=
    exists_memPeriodicDomainHk_of_summable_modeWeight hL₁ hL₂ hh s ha_herm ha_sum
  have hunif := tendstoUniformly_fourierPoly_fourierEval (L₁ := L₁) (L₂ := L₂) (h := h) ha_norm
  have hcont := continuous_fourierEval (L₁ := L₁) (L₂ := L₂) (h := h) ha_norm
  have hL2_eval : Tendsto (fun N ↦ ∫ x in extPeriodicBox L₁ L₂ h,
        (fourierPoly L₁ L₂ h (modeBox N) a x - fourierEval L₁ L₂ h a x) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Vext : ℝ := (volume (extPeriodicBox L₁ L₂ h)).toReal
    have hVext_nn : 0 ≤ Vext := ENNReal.toReal_nonneg
    let δ : ℝ := Real.sqrt (ε / (Vext + 1))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendstoUniformly_iff.mp hunif δ hδ_pos).exists_forall_of_atTop
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hle : ∀ x, (fourierPoly L₁ L₂ h (modeBox N) a x - fourierEval L₁ L₂ h a x) ^ 2 ≤ δ ^ 2 :=
      fun x ↦ by
        have hd := (hN₀ N hN x).le
        rw [Real.dist_eq, abs_sub_comm] at hd
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
    have hcont_diff : Continuous (fun x ↦
        (fourierPoly L₁ L₂ h (modeBox N) a x - fourierEval L₁ L₂ h a x) ^ 2) :=
      ((contDiff_fourierPoly (modeBox N) a).continuous.sub hcont).pow 2
    have hint_f : IntegrableOn (fun x ↦
          (fourierPoly L₁ L₂ h (modeBox N) a x - fourierEval L₁ L₂ h a x) ^ 2)
        (extPeriodicBox L₁ L₂ h) volume :=
      hcont_diff.continuousOn.integrableOn_compact
        (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure |>.mono_set subset_closure
    have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ δ ^ 2)
        (extPeriodicBox L₁ L₂ h) volume :=
      integrableOn_const (hs := (volume_extPeriodicBox_lt_top L₁ L₂ h).ne)
    calc ∫ x in extPeriodicBox L₁ L₂ h,
            (fourierPoly L₁ L₂ h (modeBox N) a x - fourierEval L₁ L₂ h a x) ^ 2
        ≤ ∫ _ in extPeriodicBox L₁ L₂ h, δ ^ 2 :=
          integral_mono_ae hint_f hint_c (ae_of_all _ hle)
      _ = Vext * δ ^ 2 := by rw [setIntegral_const, smul_eq_mul]; rfl
      _ < ε := by
          rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hu_lp : MemLp u 2 (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    (memDomainHk_zero_iff_memLp (isOpen_extPeriodicBox L₁ L₂ h)).mp (hu_mem.2.mono (Nat.zero_le _))
  have hp_lp : ∀ N, MemLp (fourierPoly L₁ L₂ h (modeBox N) a) 2
      (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    fun N ↦ memLp_two_extPeriodicBox_of_continuous (contDiff_fourierPoly (modeBox N) a).continuous
  have hae_ext : u =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] fourierEval L₁ L₂ h a :=
    ae_eq_of_tendsto_setIntegral_sq hu_lp (memLp_two_extPeriodicBox_of_continuous hcont) hp_lp
      hL2_ext hL2_eval
  have hae_box : u =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] fourierEval L₁ L₂ h a :=
    ae_mono (Measure.restrict_mono (periodicBox_subset_extPeriodicBox L₁ L₂ h) le_rfl) hae_ext
  refine ⟨⟨hu_mem.1.congr_ae hae_box, hu_mem.2.congr_ae hae_ext⟩, hcont,
    isBoxPeriodic_fourierEval hL₁.ne' hL₂.ne' hh.ne' a, fun k ↦ ?_⟩
  rw [← perFourierCoeff_congr_ae hae_box k, hu_fc k]

end FourierSynthesis

end TauCeti.PDE

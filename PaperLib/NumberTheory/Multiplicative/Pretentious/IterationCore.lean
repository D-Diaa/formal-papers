module

public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwill
public import PaperLib.NumberTheory.Pretentious.MaynardTaoCore.MatomakiRadziwillBilinear
public import PaperLib.NumberTheory.Sieve.ContinuousLargeSieve

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factors
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Helpers for the Matomäki–Radziwiłł Multi-Scale Prime-Factorization Iteration

This file provides arithmetic, combinatorial, analytic, and $L^2$ Ramaré decoupling helpers
used by `PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillIteration`.
-/

namespace PaperLib.Pretentious

public section

open scoped BigOperators
open MeasureTheory
open PaperLib

/-! ### Section 1: Arithmetic and Combinatorial Helpers -/

lemma gcd_mul_le_mul_gcd {D : ℕ} (hD : 0 < D) (a b : ℕ) :
    Nat.gcd D (a * b) ≤ Nat.gcd D a * Nat.gcd D b := by
  set g : ℕ := Nat.gcd D a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left a hD
  have hcop : Nat.Coprime (D / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hD_eq : D = g * (D / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left D a)).symm
  have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right D a)).symm
  have h1 : Nat.gcd D (a * b) = g * Nat.gcd (D / g) ((a / g) * b) := by
    conv_lhs => rw [hD_eq, ha_eq, mul_assoc]
    exact Nat.gcd_mul_left g (D / g) ((a / g) * b)
  have hcancel : Nat.gcd (D / g) ((a / g) * b) = Nat.gcd (D / g) b := by
    rw [Nat.gcd_comm (D / g), hcop.symm.gcd_mul_left_cancel b, Nat.gcd_comm]
  rw [h1, hcancel]
  have hdvd : Nat.gcd (D / g) b ∣ Nat.gcd D b :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left D a)))
      (Nat.gcd_dvd_right _ _)
  exact Nat.mul_le_mul_left g (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b hD) hdvd)

lemma gcd_prod_le_prod_gcd {ι : Type*} (s : Finset ι) {D : ℕ} (hD : 0 < D)
    (v : ι → ℕ) : Nat.gcd D (∏ i ∈ s, v i) ≤ ∏ i ∈ s, Nat.gcd D (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact le_trans (gcd_mul_le_mul_gcd hD (v a) (∏ i ∈ s, v i)) (Nat.mul_le_mul_left _ ih)

lemma sum_inv_sq_Ioc_le_inv_of_pos {K : ℕ} (hK : 1 ≤ K) (B : ℕ) :
    ∑ k ∈ Finset.Ioc K B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases hKB : K ≤ B
  · have htele : ∀ n : ℕ, K ≤ n →
        ∑ k ∈ Finset.Ioc K n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le hn with rfl | hlt
        · simp
        · have hIoc' : Finset.Ioc K (m + 1) = insert (m + 1) (Finset.Ioc K m) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          rw [hIoc', Finset.sum_insert (by simp)]
          have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            rw [show 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) =
                1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) by
              field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring]
            exact one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos) (by rw [sq]; gcongr; linarith)
          linarith [ihm (Nat.lt_succ_iff.mp hlt)]
    linarith [htele B hKB, show (0 : ℝ) ≤ 1 / (B : ℝ) by positivity]
  · have hemp : Finset.Ioc K B = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty]; positivity

lemma sum_inv_sq_Ioc_le (K B : ℕ) :
    ∑ k ∈ Finset.Ioc K B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / ((K + 1 : ℕ) : ℝ) := by
  by_cases hK : K = 0
  · subst hK
    rcases B with _ | B
    · simp
    · rw [show Finset.Ioc 0 (B + 1) = insert 1 (Finset.Ioc 1 (B + 1)) by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have h1 := sum_inv_sq_Ioc_le_inv_of_pos (K := 1) le_rfl (B + 1)
      norm_num at h1 ⊢; linarith
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK
    calc ∑ k ∈ Finset.Ioc K B, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ 1 / (K : ℝ) := sum_inv_sq_Ioc_le_inv_of_pos hK1 B
      _ ≤ 2 / ((K + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hK1) (by positivity)]
          have : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK1; push_cast; linarith

lemma sum_inv_sq_filter_dvd_gt_le {L N₀ : ℕ} (hL : 1 ≤ L) (hN₀ : 1 ≤ N₀) (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ L ∣ n ∧ N₀ < n), (1 : ℝ) / (n : ℝ) ^ 2 ≤
      2 / ((L : ℝ) * (N₀ : ℝ)) := by
  classical
  set F := (Finset.Icc 1 N).filter (fun n ↦ L ∣ n ∧ N₀ < n)
  set K : ℕ := N₀ / L
  have hmap : ∀ n ∈ F, n / L ∈ Finset.Ioc K (N / L) := fun n hn ↦ by
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hn
    have hmul : L * (n / L) = n := Nat.mul_div_cancel' hn.2.1
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right hn.1.2⟩
    have hlt : N₀ < L * (n / L) := hmul.symm ▸ hn.2.2
    exact (Nat.div_lt_iff_lt_mul hL).mpr (by rw [mul_comm]; exact hlt)
  have hinj : Set.InjOn (fun n ↦ n / L) (F : Set ℕ) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2.1
    dsimp only at heq
    rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hrew : ∑ n ∈ F, (1 : ℝ) / (n : ℝ) ^ 2 =
      ∑ n ∈ F, (1 / (L : ℝ) ^ 2) * (1 / ((n / L : ℕ) : ℝ) ^ 2) :=
    Finset.sum_congr rfl fun n hn ↦ by
      have hdvd := (Finset.mem_filter.mp hn).2.1
      have hcast : (n : ℝ) = (L : ℝ) * ((n / L : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
      rw [hcast, mul_pow]; ring
  rw [hrew, ← Finset.mul_sum]
  have hle_img : ∑ n ∈ F, (1 : ℝ) / ((n / L : ℕ) : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Ioc K (N / L), (1 : ℝ) / (k : ℝ) ^ 2 := by
    rw [← Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ) ^ 2) (g := fun n ↦ n / L) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr hmap) (fun _ _ _ ↦ by positivity)
  have hKL : (N₀ : ℝ) ≤ (L : ℝ) * ((K + 1 : ℕ) : ℝ) := by
    have hdiv := Nat.div_add_mod N₀ L
    have hmod := Nat.mod_lt N₀ hL
    have hnat : N₀ ≤ L * (K + 1) := by dsimp only [K]; nlinarith
    exact_mod_cast hnat
  calc (1 / (L : ℝ) ^ 2) * ∑ n ∈ F, (1 : ℝ) / ((n / L : ℕ) : ℝ) ^ 2
      ≤ (1 / (L : ℝ) ^ 2) * (2 / ((K + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hle_img (sum_inv_sq_Ioc_le K (N / L))) (by positivity)
    _ = 2 / ((L : ℝ) * ((L : ℝ) * ((K + 1 : ℕ) : ℝ))) := by ring
    _ ≤ 2 / ((L : ℝ) * (N₀ : ℝ)) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        have hN0pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
        gcongr

lemma cpow_prod_neg_I_mul {ι : Type*} (s : Finset ι) (v : ι → ℕ) (t : ℝ) :
    ((∏ i ∈ s, v i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) =
      ∏ i ∈ s, (v i : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, ← ih]
    simpa [Complex.ofReal_natCast] using Complex.mul_cpow_ofReal_nonneg
      (Nat.cast_nonneg (v a)) (Nat.cast_nonneg (∏ i ∈ s, v i)) (-Complex.I * (t : ℂ))

lemma primeDirichletPoly_pow_eq_dirichletPoly
    (S : Finset ℕ) (f : ℕ → ℂ) (r N : ℕ)
    (hS_pos : ∀ p ∈ S, 1 ≤ p)
    (hprod_le : ∀ v ∈ Fintype.piFinset (fun _ : Fin r ↦ S), ∏ i : Fin r, v i ≤ N) (t : ℝ) :
    Pretentious.primeDirichletPoly S f t ^ r =
      LargeSieve.dirichletPoly (Finset.Icc 1 N)
        (fun n ↦ ∑ v ∈ Fintype.piFinset (fun _ : Fin r ↦ S) with ∏ i : Fin r, v i = n,
          ∏ i : Fin r, (f (v i) / (v i : ℂ))) t := by
  classical
  set U := Fintype.piFinset (fun _ : Fin r ↦ S)
  rw [Pretentious.primeDirichletPoly_def, Finset.sum_pow']
  have hterm : ∀ v ∈ U,
      (∏ i : Fin r, f (v i) * (v i : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        (∏ i : Fin r, (f (v i) / (v i : ℂ))) *
          ((∏ i : Fin r, v i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) := fun v hv ↦ by
    rw [cpow_prod_neg_I_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp : 1 ≤ v i := hS_pos (v i) (Fintype.mem_piFinset.mp hv i)
    have hne : (v i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-Complex.I * (t : ℂ)) by ring,
      Complex.cpow_add _ _ hne, Complex.cpow_neg_one, div_eq_mul_inv]; ring
  rw [Finset.sum_congr rfl hterm,
    LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
  symm
  calc ∑ n ∈ Finset.Icc 1 N,
        (∑ v ∈ U with ∏ i : Fin r, v i = n, ∏ i : Fin r, (f (v i) / (v i : ℂ))) *
          (n : ℂ) ^ (-Complex.I * (t : ℂ))
      = ∑ n ∈ Finset.Icc 1 N, ∑ v ∈ U with ∏ i : Fin r, v i = n,
          (∏ i : Fin r, (f (v i) / (v i : ℂ))) *
            ((∏ i : Fin r, v i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    _ = ∑ v ∈ U, (∏ i : Fin r, (f (v i) / (v i : ℂ))) *
          ((∏ i : Fin r, v i : ℕ) : ℂ) ^ (-Complex.I * (t : ℂ)) :=
        Finset.sum_fiberwise_of_maps_to (fun v hv ↦ Finset.mem_Icc.mpr
          ⟨Finset.one_le_prod fun i _ ↦ hS_pos (v i) (Fintype.mem_piFinset.mp hv i),
            hprod_le v hv⟩) _

private lemma exists_perm_comp_eq_of_map_eq :
    ∀ (r : ℕ) (v w : Fin r → ℕ),
      (Finset.univ : Finset (Fin r)).val.map v = (Finset.univ : Finset (Fin r)).val.map w →
      ∃ σ : Equiv.Perm (Fin r), v ∘ σ = w := by
  intro r
  induction r with
  | zero => intro v w _; exact ⟨Equiv.refl _, funext fun i ↦ i.elim0⟩
  | succ r ih =>
    intro v w hmap
    have hmem : w 0 ∈ (Finset.univ : Finset (Fin (r + 1))).val.map v := by
      rw [hmap]
      exact Multiset.mem_map.mpr
        ⟨(0 : Fin (r + 1)), Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    obtain ⟨j, _, hvj⟩ := Multiset.mem_map.mp hmem
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 j
    let v' : Fin (r + 1) → ℕ := v ∘ τ
    have hv'0 : v' 0 = w 0 := by simp [v', τ, hvj]
    have hmap' : (Finset.univ : Finset (Fin (r + 1))).val.map v' =
        (Finset.univ : Finset (Fin (r + 1))).val.map w := by
      have hperm : (Finset.univ : Finset (Fin (r + 1))).val.map τ =
          (Finset.univ : Finset (Fin (r + 1))).val := by
        simp
      have hcomp : (Finset.univ : Finset (Fin (r + 1))).val.map v' =
          ((Finset.univ : Finset (Fin (r + 1))).val.map τ).map v := by
        rw [Multiset.map_map]
      rw [hcomp, hperm, hmap]
    have huniv : (Finset.univ : Finset (Fin (r + 1))).val =
        0 ::ₘ (Finset.univ : Finset (Fin r)).val.map Fin.succ := by
      have h : (Finset.univ : Finset (Fin (r + 1))) =
          insert 0 ((Finset.univ : Finset (Fin r)).map ⟨Fin.succ, Fin.succ_injective r⟩) := by
        ext x; cases x using Fin.cases <;> simp
      have hnot : (0 : Fin (r + 1)) ∉
          (Finset.univ : Finset (Fin r)).map ⟨Fin.succ, Fin.succ_injective r⟩ := by simp
      have hval := congrArg Finset.val h
      rwa [Finset.insert_val_of_notMem hnot, Finset.map_val] at hval
    rw [huniv, Multiset.map_cons, Multiset.map_cons, hv'0, Multiset.map_map, Multiset.map_map]
      at hmap'
    obtain ⟨σ', hσ'⟩ := ih (v' ∘ Fin.succ) (w ∘ Fin.succ) (Multiset.cons_inj_right _ |>.mp hmap')
    let σ_lift : Equiv.Perm (Fin (r + 1)) :=
      { toFun := fun i ↦ Fin.cases 0 (fun k ↦ (σ' k).succ) i
        invFun := fun i ↦ Fin.cases 0 (fun k ↦ (σ'.symm k).succ) i
        left_inv := fun i ↦ by cases i using Fin.cases <;> simp
        right_inv := fun i ↦ by cases i using Fin.cases <;> simp }
    refine ⟨σ_lift.trans τ, funext fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simpa [σ_lift, v'] using hv'0
    | succ k =>
      have hk := congrFun hσ' k
      simpa [σ_lift, v'] using hk

lemma card_prime_tuple_prod_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r n : ℕ) :
    ((Fintype.piFinset (fun _ : Fin r ↦ S)).filter (fun v ↦ ∏ i : Fin r, v i = n)).card ≤
      r.factorial := by
  classical
  set F := (Fintype.piFinset (fun _ : Fin r ↦ S)).filter (fun v ↦ ∏ i : Fin r, v i = n)
  by_cases hne : F.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hsub : F ⊆ Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ v₀ ∘ σ) := fun w hw ↦ by
      have hv₀S : ∀ i : Fin r, (v₀ i).Prime :=
        fun i ↦ hS _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv₀).1 i)
      have hwS : ∀ i : Fin r, (w i).Prime :=
        fun i ↦ hS _ (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 i)
      have hprod_eq : ∏ i : Fin r, v₀ i = ∏ i : Fin r, w i :=
        (Finset.mem_filter.mp hv₀).2.trans (Finset.mem_filter.mp hw).2.symm
      have hfac_eq : ((Finset.univ : Finset (Fin r)).val.map v₀) =
          ((Finset.univ : Finset (Fin r)).val.map w) := by
        have h1 : (((Finset.univ : Finset (Fin r)).val.map v₀).toList).Perm
            (∏ i : Fin r, w i).primeFactorsList :=
          Nat.primeFactorsList_unique (by rw [Multiset.prod_toList]; exact hprod_eq)
            (fun p hp ↦ by
              obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hp)
              exact hv₀S i)
        have h2 : (((Finset.univ : Finset (Fin r)).val.map w).toList).Perm
            (∏ i : Fin r, w i).primeFactorsList :=
          Nat.primeFactorsList_unique (by rw [Multiset.prod_toList]; rfl)
            (fun p hp ↦ by
              obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hp)
              exact hwS i)
        simpa [Multiset.coe_toList] using Multiset.coe_eq_coe.mpr (h1.trans h2.symm)
      obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_map_eq r v₀ w hfac_eq
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, hσ⟩
    calc F.card ≤ (Finset.univ.image (fun σ : Equiv.Perm (Fin r) ↦ v₀ ∘ σ)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin r))).card := Finset.card_image_le
      _ = r.factorial := by simp [Fintype.card_perm]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {q : ℕ} (hq : q.Prime)
    {v : ι → ℕ} (hdvd : q ∣ ∏ i ∈ s, v i) : ∃ i ∈ s, q ∣ v i := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd (Nat.dvd_one.mp (by simpa using hdvd)) hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hqa | hqs
    · exact ⟨a, Finset.mem_insert_self a s, hqa⟩
    · obtain ⟨i, hi, hqi⟩ := ih hqs
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

/-! ### Section 2: Analytic and Continuity Helpers -/

lemma exp_le_one_add_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    nlinarith [sq_nonneg x]
  exact le_trans h2 h3

lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
  le_trans (Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    (Real.sum_le_exp_of_nonneg hx (n + 1))

lemma sum_inv_primes_Ioc_two_mul_le {R : ℕ} (hR : 2 ≤ R) {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_sub : S ⊆ Finset.Ioc R (2 * R)) :
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ 31 / Real.log (R : ℝ) := by
  have hsub : S ⊆ Pretentious.primesInRange (R : ℝ) ((2 * R : ℕ) : ℝ) := fun p hp ↦ by
    have hmem := Finset.mem_Ioc.mp (hS_sub hp)
    exact Pretentious.mem_primesInRange.mpr
      ⟨hS_prime p hp, by exact_mod_cast hmem.1, by exact_mod_cast hmem.2⟩
  have hR_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h2R_ge : (R : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by push_cast; linarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith)
  have hlog2_lt : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp zero_lt_two]; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmm := Pretentious.abs_sum_inv_primesInRange_sub_log_log_le hR_real h2R_ge
  have hlog_diff : Real.log (Real.log ((2 * R : ℕ) : ℝ)) - Real.log (Real.log (R : ℝ)) ≤
      1 / Real.log (R : ℝ) := by
    have h2R_eq : Real.log ((2 * R : ℕ) : ℝ) = Real.log 2 + Real.log (R : ℝ) := by
      push_cast; exact Real.log_mul two_ne_zero (by linarith)
    have hpos2 : 0 < Real.log ((2 * R : ℕ) : ℝ) := by
      rw [h2R_eq]; linarith [Real.log_pos one_lt_two]
    rw [← Real.log_div hpos2.ne' hlogR_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hlogR_pos)
    rw [h2R_eq, add_div, div_self hlogR_pos.ne'] at h1 ⊢
    calc Real.log (Real.log 2 / Real.log (R : ℝ) + 1)
        ≤ Real.log 2 / Real.log (R : ℝ) := by linarith
      _ ≤ 1 / Real.log (R : ℝ) := div_le_div_of_nonneg_right hlog2_lt hlogR_pos.le
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ Pretentious.primesInRange (R : ℝ) ((2 * R : ℕ) : ℝ), (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ (Real.log (Real.log ((2 * R : ℕ) : ℝ)) - Real.log (Real.log (R : ℝ))) +
          30 / Real.log (R : ℝ) := by linarith [(abs_le.mp hmm).2]
    _ ≤ 1 / Real.log (R : ℝ) + 30 / Real.log (R : ℝ) := by linarith
    _ = 31 / Real.log (R : ℝ) := by ring

lemma sum_inv_sq_gt_le_two_div {Pset : Finset ℕ} {P : ℝ} (hP : 1 ≤ P)
    (hgt : ∀ p ∈ Pset, P < (p : ℝ)) :
    ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / P := by
  have hsub : Pset ⊆ Finset.Ioc ⌊P⌋₊ (Pset.sup id) := fun p hp ↦
    Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr (hgt p hp), Finset.le_sup (f := id) hp⟩
  calc ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Ioc ⌊P⌋₊ (Pset.sup id), (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    _ ≤ 2 / ((⌊P⌋₊ + 1 : ℕ) : ℝ) := sum_inv_sq_Ioc_le ⌊P⌋₊ (Pset.sup id)
    _ ≤ 2 / P := by gcongr; push_cast; exact (Nat.lt_floor_add_one P).le

lemma cpow_neg_one_sub_I_mul {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
      (1 / (n : ℂ)) * (n : ℂ) ^ (-Complex.I * (t : ℂ)) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show -(1 : ℂ) - Complex.I * (t : ℂ) = -(1 : ℂ) + (-Complex.I * (t : ℂ)) by ring,
    Complex.cpow_add _ _ hne, Complex.cpow_neg_one, one_div]

lemma norm_add_four_sq_le (z₁ z₂ z₃ z₄ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄‖ ^ 2 ≤ 4 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2) := by
  have htri : ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := by
    calc ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁ + z₂ + z₃‖ + ‖z₄‖ := norm_add_le _ _
      _ ≤ ‖z₁ + z₂‖ + ‖z₃‖ + ‖z₄‖ := by linarith [norm_add_le (z₁ + z₂) z₃]
      _ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := by linarith [norm_add_le z₁ z₂]
  have hsq : (‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖) ^ 2 ≤
      4 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2) := by
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
      sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₄‖)]
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hsq

lemma geom_three_fourths_sum_le (n : ℕ) :
    ∑ j ∈ Finset.range n, ((3 / 4 : ℝ) ^ j) ≤ 4 := by
  rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1),
    show ((3 / 4 : ℝ) ^ n - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ n) by ring]
  have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ n := by positivity
  linarith

lemma continuous_dyadicDirichletPoly (f : ℕ → ℂ) (X : ℝ) :
    Continuous (Pretentious.dyadicDirichletPoly f X) := by
  rw [show Pretentious.dyadicDirichletPoly f X = fun t : ℝ ↦
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊4 * X⌋₊, f n * (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) from
    funext (Pretentious.dyadicDirichletPoly_def f X)]
  refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : (fun t : ℝ ↦ ((0 : ℕ) : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) = fun _ ↦ 0 :=
      funext fun t ↦ by
        rw [Nat.cast_zero, Complex.zero_cpow]
        intro h; have := congrArg Complex.re h; simp at this
    rw [h0]; exact continuous_const
  · rw [show (fun t : ℝ ↦ (n : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (n : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))) from
      funext fun t ↦ Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn) _]
    fun_prop

lemma continuous_primeDirichletPoly (S : Finset ℕ) (f : ℕ → ℂ)
    (hS : ∀ p ∈ S, 1 ≤ p) : Continuous (Pretentious.primeDirichletPoly S f) := by
  rw [show Pretentious.primeDirichletPoly S f = fun t : ℝ ↦
      ∑ p ∈ S, f p * Complex.exp (Complex.log (p : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))) from
    funext fun t ↦ by
      rw [Pretentious.primeDirichletPoly_def]
      exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by have := hS p hp; omega))]]
  exact continuous_finsetSum S fun _ _ ↦ by fun_prop

lemma sum_Ioc_sub_sum_Ioc {A₁ A₂ B₁ B₂ : ℕ} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂)
    (h1 : A₁ ≤ B₁) (h2 : A₂ ≤ B₂) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc A₁ B₁, g m) - (∑ m ∈ Finset.Ioc A₂ B₂, g m) =
      (∑ m ∈ Finset.Ioc A₁ A₂, g m) - (∑ m ∈ Finset.Ioc B₁ B₂, g m) := by
  have hsplit : ∀ {u v : ℕ}, u ≤ v →
      ∑ m ∈ Finset.Ioc u v, g m = (∑ m ∈ Finset.Ioc 0 v, g m) - ∑ m ∈ Finset.Ioc 0 u, g m :=
    fun {u v} huv ↦ by
      have hunion : Finset.Ioc 0 v = Finset.Ioc 0 u ∪ Finset.Ioc u v := by
        ext m; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc 0 u) (Finset.Ioc u v) :=
        Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
          simp only [Finset.mem_Ioc] at hm1 hm2; omega
      rw [hunion, Finset.sum_union hdisj]; ring
  rw [hsplit h1, hsplit h2, hsplit hA, hsplit hB]; ring

/-! ### Section 3: $L^2$ Ramaré Decoupling and Decomposition Bounds -/

lemma integral_ramare_decouple_error_sq_le
    (f : ArithmeticFunction ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (Pset : Finset ℕ) (hPset : ∀ p ∈ Pset, p.Prime) {X P T : ℝ}
    (hX : 1 ≤ X) (hP : 1 ≤ P) (hT : 0 ≤ T) (hPset_gt : ∀ p ∈ Pset, P < (p : ℝ)) :
    (∫ t in Set.Icc (-T) T,
        ‖(∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
              (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) -
          (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
              (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)))‖ ^ 2) ≤
      128 * (2 * T / X + 4) / P := by
  classical
  set N : ℕ := ⌊4 * X⌋₊
  set I_X := Finset.Ioc ⌊X⌋₊ N
  set c : ℕ → ℂ := fun n ↦
    if n ∈ I_X then
      ∑ p ∈ Pset with p ^ 2 ∣ n,
        (f p * f (n / p) / (n : ℂ)) *
          (1 / ((Pset.filter (· ∣ n)).card : ℂ) - 1 / (((Pset.filter (· ∣ n)).card + 1 : ℕ) : ℂ))
    else 0
  have hX1 : 1 ≤ ⌊X⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hX)
  have hpoly : ∀ t : ℝ,
      (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (N / p),
            (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
              (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) -
        (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (N / p),
            (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
              (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        LargeSieve.dirichletPoly (Finset.Icc 1 N) c t := fun t ↦ by
    have hstep1 :
        (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (N / p),
              (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) -
          (∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (N / p),
              (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
          ∑ p ∈ Pset, ∑ n ∈ I_X with p ^ 2 ∣ n,
            ((f p * f (n / p) / (n : ℂ)) *
              (1 / ((Pset.filter (· ∣ n)).card : ℂ) -
                1 / (((Pset.filter (· ∣ n)).card + 1 : ℕ) : ℂ))) *
              (n : ℂ) ^ (-Complex.I * (t : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := hPset p hp
      have hp_pos : 0 < p := hp_pr.pos
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have hfilt : ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (N / p),
            (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
              ((f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) -
               (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
          ∑ m ∈ (Finset.Ioc (⌊X⌋₊ / p) (N / p)).filter (p ∣ ·),
            (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
              ((f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) -
               (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs with hdvd
        · rfl
        · have hins : Pset.filter (· ∣ p * m) = insert p (Pset.filter (· ∣ m)) := by
            ext q; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨hq, hqpm⟩ ↦ ((hPset q hq).dvd_mul.mp hqpm).elim
              (fun hqp ↦ Or.inl ((Nat.prime_dvd_prime_iff_eq (hPset q hq) hp_pr).mp hqp))
              (fun hqm ↦ Or.inr ⟨hq, hqm⟩),
              fun hq ↦ hq.elim (fun hqp ↦ by rw [hqp]; exact ⟨hp, dvd_mul_right p m⟩)
                (fun ⟨hq, hqm⟩ ↦ ⟨hq, dvd_mul_of_dvd_right hqm p⟩)⟩
          rw [hins, Finset.card_insert_of_notMem (by simp [hdvd]), sub_self, mul_zero]
      rw [hfilt]
      refine Finset.sum_bij (fun m _ ↦ p * m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ioc, I_X] at hm ⊢
        refine ⟨⟨(Nat.div_lt_iff_lt_mul hp_pos).mp hm.1.1 |> fun h ↦ by linarith,
          (Nat.le_div_iff_mul_le hp_pos).mp hm.1.2 |> fun h ↦ by linarith⟩, ?_⟩
        rw [sq]; exact mul_dvd_mul_left p hm.2
      · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pos h
      · intro n hn; simp only [Finset.mem_filter, Finset.mem_Ioc, I_X] at hn
        have hp_dvd : p ∣ n := dvd_trans (dvd_pow_self p two_ne_zero) hn.2
        have hp_dvd_q : p ∣ n / p := by
          obtain ⟨k, hk⟩ := hn.2
          exact ⟨k, by rw [hk, sq, mul_assoc, Nat.mul_div_cancel_left _ hp_pos]⟩
        refine ⟨n / p, ?_, Nat.mul_div_cancel' hp_dvd⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        have hmul := Nat.mul_div_cancel' hp_dvd
        exact ⟨⟨(Nat.div_lt_iff_lt_mul hp_pos).mpr (by linarith [hn.1.1]),
          (Nat.le_div_iff_mul_le hp_pos).mpr (by linarith [hn.1.2])⟩, hp_dvd_q⟩
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hm
        have hm1 : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hm.1.1)
        have hω : (Pset.filter (· ∣ p * m)).card = (Pset.filter (· ∣ m)).card := by
          congr 1; ext q; simp only [Finset.mem_filter]
          refine and_congr_right fun hq ↦ ⟨fun hd ↦ ?_, fun hd ↦ dvd_mul_of_dvd_right hd p⟩
          rcases (hPset q hq).dvd_mul.mp hd with hqp | hqm
          · rw [(Nat.prime_dvd_prime_iff_eq (hPset q hq) hp_pr).mp hqp]; exact hm.2
          · exact hqm
        rw [Nat.mul_div_cancel_left m hp_pos, hω,
          cpow_neg_one_sub_I_mul hp_pr.one_lt.le t, cpow_neg_one_sub_I_mul hm1 t, Nat.cast_mul]
        have hcmul := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m)
          (-Complex.I * (t : ℂ))
        simp only [Complex.ofReal_natCast] at hcmul
        rw [hcmul]; ring
    rw [hstep1, LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
    have hsub : I_X ⊆ Finset.Icc 1 N := fun n hn ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    rw [show ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-Complex.I * (t : ℂ)) =
        ∑ n ∈ I_X, ∑ p ∈ Pset with p ^ 2 ∣ n,
          ((f p * f (n / p) / (n : ℂ)) *
            (1 / ((Pset.filter (· ∣ n)).card : ℂ) -
              1 / (((Pset.filter (· ∣ n)).card + 1 : ℕ) : ℂ))) *
            (n : ℂ) ^ (-Complex.I * (t : ℂ)) by
      rw [← Finset.sum_subset hsub (fun n _ hn ↦ by simp [c, hn])]
      refine Finset.sum_congr rfl fun n hn ↦ by
        simp only [c, hn, ↓reduceIte, Finset.sum_mul]]
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  set E_sq := I_X.filter (fun n ↦ ∃ p ∈ Pset, p ^ 2 ∣ n)
  have hc_norm : ∀ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤
      if n ∈ E_sq then (1 : ℝ) / (n : ℝ) ^ 2 else 0 := fun n _ ↦ by
    by_cases hmem : n ∈ E_sq
    · simp only [hmem, ↓reduceIte]
      have hnI : n ∈ I_X := (Finset.mem_filter.mp hmem).1
      obtain ⟨p₀, hp₀, hdvd₀⟩ := (Finset.mem_filter.mp hmem).2
      have hω_pos : 1 ≤ (Pset.filter (· ∣ n)).card :=
        Finset.one_le_card.mpr ⟨p₀, Finset.mem_filter.mpr
          ⟨hp₀, dvd_trans (dvd_pow_self p₀ two_ne_zero) hdvd₀⟩⟩
      set k : ℕ := (Pset.filter (· ∣ n)).card
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hω_pos
      have hsub_sq : Pset.filter (fun p ↦ p ^ 2 ∣ n) ⊆ Pset.filter (· ∣ n) := fun p hp ↦ by
        have h := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨h.1, dvd_trans (dvd_pow_self p two_ne_zero) h.2⟩
      have hdiff_le : ‖(1 : ℂ) / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ)‖ ≤ 1 / (k : ℝ) := by
        have hnn : 0 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hk_pos (by push_cast; linarith))
        rw [show (1 : ℂ) / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ) =
            ((1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hnn]
        linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
      have hle : ‖c n‖ ≤ 1 / (n : ℝ) := by
        simp only [c, hnI, ↓reduceIte]
        calc ‖∑ p ∈ Pset with p ^ 2 ∣ n, _‖
            ≤ ∑ p ∈ Pset with p ^ 2 ∣ n,
                ‖(f p * f (n / p) / (n : ℂ)) *
                  (1 / (k : ℂ) - 1 / ((k + 1 : ℕ) : ℂ))‖ := norm_sum_le _ _
          _ ≤ ∑ _p ∈ Pset.filter (fun p ↦ p ^ 2 ∣ n), ((1 / (n : ℝ)) * (1 / (k : ℝ))) :=
              Finset.sum_le_sum fun p _ ↦ by
                rw [norm_mul, norm_div, norm_mul, Complex.norm_natCast]
                have hfp : ‖f p‖ * ‖f (n / p)‖ / (n : ℝ) ≤ 1 / (n : ℝ) :=
                  div_le_div_of_nonneg_right
                    (by nlinarith [hf p, hf (n / p), norm_nonneg (f p), norm_nonneg (f (n / p))])
                    (Nat.cast_nonneg n)
                exact mul_le_mul hfp hdiff_le (norm_nonneg _) (by positivity)
          _ = ((Pset.filter (fun p ↦ p ^ 2 ∣ n)).card : ℝ) * ((1 / (n : ℝ)) * (1 / (k : ℝ))) := by
              simp
          _ ≤ (k : ℝ) * ((1 / (n : ℝ)) * (1 / (k : ℝ))) := by
              gcongr; exact_mod_cast Finset.card_le_card hsub_sq
          _ = 1 / (n : ℝ) := by field_simp [hk_pos.ne']
      calc ‖c n‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 1 / (n : ℝ) ^ 2 := by ring
    · simp only [hmem, ↓reduceIte]
      have hc0 : c n = 0 := by
        by_cases hnI : n ∈ I_X
        · simp only [c, hnI, ↓reduceIte]
          have hemp : Pset.filter (fun p ↦ p ^ 2 ∣ n) = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun p hp hdvd ↦
              hmem (Finset.mem_filter.mpr ⟨hnI, p, hp, hdvd⟩)
          rw [hemp, Finset.sum_empty]
        · simp [c, hnI]
      rw [hc0, norm_zero, sq, mul_zero]
  have hE_card : (E_sq.card : ℝ) ≤ 8 * X / P := by
    have hsub_u : E_sq ⊆
        Pset.biUnion (fun p ↦ (Finset.Icc 1 (N / p ^ 2)).image (fun m ↦ p ^ 2 * m)) :=
      fun n hn ↦ by
        obtain ⟨hnI, p, hp, hdvd⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨n / p ^ 2, ?_,
          Nat.mul_div_cancel' hdvd⟩⟩
        have hp2_pos : 0 < p ^ 2 := pow_pos (hPset p hp).pos 2
        have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hnI).1; omega
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hp2_pos,
          Nat.div_le_div_right (Finset.mem_Ioc.mp hnI).2⟩
    have hcard_nat : E_sq.card ≤ ∑ p ∈ Pset, (N / p ^ 2) :=
      calc E_sq.card ≤ (Pset.biUnion fun p ↦ (Finset.Icc 1 (N / p ^ 2)).image (p ^ 2 * ·)).card :=
            Finset.card_le_card hsub_u
        _ ≤ ∑ p ∈ Pset, ((Finset.Icc 1 (N / p ^ 2)).image (p ^ 2 * ·)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Pset, (N / p ^ 2) := Finset.sum_le_sum fun p _ ↦
            le_trans Finset.card_image_le (by simp)
    calc (E_sq.card : ℝ) ≤ ∑ p ∈ Pset, ((N / p ^ 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ ∑ p ∈ Pset, (4 * X) * (1 / (p : ℝ) ^ 2) := Finset.sum_le_sum fun p _ ↦ by
          have h1 : ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
            have := Nat.cast_div_le (m := N) (n := p ^ 2) (α := ℝ); push_cast at this; exact this
          have hN : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
          calc ((N / p ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := h1
            _ ≤ (4 * X) / (p : ℝ) ^ 2 := div_le_div_of_nonneg_right hN (sq_nonneg _)
            _ = (4 * X) * (1 / (p : ℝ) ^ 2) := by ring
      _ = (4 * X) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (4 * X) * (2 / P) := mul_le_mul_of_nonneg_left (sum_inv_sq_gt_le_two_div hP hPset_gt)
          (by linarith)
      _ = 8 * X / P := by ring
  have hsum_c : ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ 8 / (X * P) := by
    have hE_sub : E_sq ⊆ Finset.Icc 1 N := fun n hn ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1; omega,
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2⟩
    calc ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, if n ∈ E_sq then (1 : ℝ) / (n : ℝ) ^ 2 else 0 :=
          Finset.sum_le_sum hc_norm
      _ = ∑ n ∈ E_sq, (1 : ℝ) / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hE_sub]
      _ ≤ ∑ _n ∈ E_sq, (1 / X ^ 2) := Finset.sum_le_sum fun n hn ↦ by
          have hgt : X < (n : ℝ) :=
            (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          exact one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
            (pow_le_pow_left₀ (by linarith) hgt.le 2)
      _ = (E_sq.card : ℝ) / X ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ (8 * X / P) / X ^ 2 := div_le_div_of_nonneg_right hE_card (sq_nonneg X)
      _ = 8 / (X * P) := by field_simp [(show X ≠ 0 by linarith), (show P ≠ 0 by linarith)]
  simp_rw [hpoly]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hmv := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N c (by linarith : -T ≤ T)
  rw [show T - -T = 2 * T by ring] at hmv
  have hN : (N : ℝ) ≤ 4 * X := Nat.floor_le (by linarith)
  calc (∫ t in (-T)..T, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2)
      ≤ 16 * (2 * T + 4 * X) * (8 / (X * P)) :=
        le_trans hmv (mul_le_mul (by linarith) hsum_c (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))
    _ = 128 * (2 * T / X + 4) / P := by
        field_simp [(show X ≠ 0 by linarith), (show P ≠ 0 by linarith)]; ring

lemma integral_endpoint_shift_sq_le
    (f : ArithmeticFunction ℂ) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (I : Finset ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (Pset : Finset ℕ)
    (hPset_eq : Pset = I.biUnion S) (hdisj : (I : Set ℕ).PairwiseDisjoint S)
    (hS_prime : ∀ k ∈ I, ∀ p ∈ S k, p.Prime)
    (hS_range : ∀ k ∈ I, ∀ p ∈ S k, a k < p ∧ p ≤ a (k + 1))
    (ha_pos : ∀ k ∈ I, 1 ≤ a k)
    {Y δ T : ℝ} (hY : 1 ≤ Y) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 ≤ T)
    (hwidth : ∀ k ∈ I, (a (k + 1) : ℝ) ≤ (1 + δ) * (a k : ℝ)) :
    let b_ram : ℕ → ℂ := fun m ↦
      if 1 ≤ m then (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) / (m : ℂ) else 0
    (∫ t in Set.Icc (-T) T,
        ‖∑ k ∈ I, ∑ p ∈ S k,
          (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            LargeSieve.dirichletPoly (Finset.Ioc (⌊Y⌋₊ / p) (⌊Y⌋₊ / a k)) b_ram t‖ ^ 2) ≤
      16 * (2 * T / Y + 2) * (δ + 1 / Y) := by
  classical
  intro b_ram
  set N : ℕ := ⌊(1 + δ) * Y⌋₊
  set I_Y := Finset.Ioc ⌊Y⌋₊ N
  set c : ℕ → ℂ := fun n ↦
    if n ∈ I_Y then
      ∑ k ∈ I, ∑ p ∈ S k with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
        (f p / (p : ℂ)) * b_ram (n / p)
    else 0
  have hY1 : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by simpa using hY)
  have hpoly : ∀ t : ℝ,
      (∑ k ∈ I, ∑ p ∈ S k,
        (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊Y⌋₊ / p) (⌊Y⌋₊ / a k)) b_ram t) =
        LargeSieve.dirichletPoly (Finset.Icc 1 N) c t := fun t ↦ by
    have hstep1 :
        (∑ k ∈ I, ∑ p ∈ S k,
          (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            LargeSieve.dirichletPoly (Finset.Ioc (⌊Y⌋₊ / p) (⌊Y⌋₊ / a k)) b_ram t) =
          ∑ k ∈ I, ∑ p ∈ S k, ∑ n ∈ I_Y with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
            ((f p / (p : ℂ)) * b_ram (n / p)) * (n : ℂ) ^ (-Complex.I * (t : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr := hS_prime k hk p hp
      have hp_pos : 0 < p := hp_pr.pos
      rw [LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1)),
        Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ p * m) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ioc] at hm
        have hpm_gt : ⌊Y⌋₊ < p * m := by
          have := (Nat.div_lt_iff_lt_mul hp_pos).mp hm.1; linarith
        have hpm_le : p * m ≤ N := by
          refine (Nat.le_floor_iff (by positivity)).mpr ?_
          have h1 : (p : ℝ) ≤ (1 + δ) * (a k : ℝ) :=
            le_trans (by exact_mod_cast (hS_range k hk p hp).2) (hwidth k hk)
          have h2 : (m : ℝ) ≤ Y / (a k : ℝ) := by
            have hd := Nat.cast_div_le (m := ⌊Y⌋₊) (n := a k) (α := ℝ)
            calc (m : ℝ) ≤ ((⌊Y⌋₊ / a k : ℕ) : ℝ) := by exact_mod_cast hm.2
              _ ≤ (⌊Y⌋₊ : ℝ) / (a k : ℝ) := hd
              _ ≤ Y / (a k : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le (by linarith))
                  (Nat.cast_nonneg _)
          have hak_pos : (0 : ℝ) < (a k : ℝ) := Nat.cast_pos.mpr (ha_pos k hk)
          calc ((p * m : ℕ) : ℝ) = (p : ℝ) * (m : ℝ) := by push_cast; rfl
            _ ≤ ((1 + δ) * (a k : ℝ)) * (Y / (a k : ℝ)) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg m) (by positivity)
            _ = (1 + δ) * Y := by field_simp [hak_pos.ne']
        simp only [Finset.mem_filter, I_Y, Finset.mem_Ioc, Nat.mul_div_cancel_left m hp_pos]
        exact ⟨⟨hpm_gt, hpm_le⟩, dvd_mul_right p m, hm.1, hm.2⟩
      · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp_pos h
      · intro n hn; simp only [Finset.mem_filter, I_Y, Finset.mem_Ioc] at hn
        exact ⟨n / p, Finset.mem_Ioc.mpr ⟨hn.2.2.1, hn.2.2.2⟩, Nat.mul_div_cancel' hn.2.1⟩
      · intro m _
        rw [Nat.mul_div_cancel_left m hp_pos, cpow_neg_one_sub_I_mul hp_pr.one_lt.le t,
          Nat.cast_mul]
        have hcmul := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m)
          (-Complex.I * (t : ℂ))
        simp only [Complex.ofReal_natCast] at hcmul
        rw [hcmul]; ring
    rw [hstep1, LargeSieve.dirichletPoly_eq_sum_cpow (fun n hn ↦ (Finset.mem_Icc.mp hn).1)]
    have hsub : I_Y ⊆ Finset.Icc 1 N := fun n hn ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    rw [← Finset.sum_subset hsub (fun n _ hn ↦ by simp [c, hn])]
    have hrew : ∑ n ∈ I_Y, c n * (n : ℂ) ^ (-Complex.I * (t : ℂ)) =
        ∑ n ∈ I_Y, ∑ k ∈ I, ∑ p ∈ S k,
          if p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k then
            ((f p / (p : ℂ)) * b_ram (n / p)) * (n : ℂ) ^ (-Complex.I * (t : ℂ))
          else 0 := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [c, hn, ↓reduceIte, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> simp
    rw [hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_filter]
  have hc_norm : ∀ n ∈ I_Y, ‖c n‖ ≤ 1 / (n : ℝ) := fun n hn ↦ by
    simp only [c, hn, ↓reduceIte]
    have hle1 : ‖∑ k ∈ I, ∑ p ∈ S k with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
          (f p / (p : ℂ)) * b_ram (n / p)‖ ≤
        ∑ k ∈ I, ∑ p ∈ S k with p ∣ n,
          (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) := by
      calc ‖_‖ ≤ ∑ k ∈ I, ‖∑ p ∈ S k with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
            (f p / (p : ℂ)) * b_ram (n / p)‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ I, ∑ p ∈ S k with p ∣ n,
              (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            calc ‖∑ p ∈ S k with _, _‖
                ≤ ∑ p ∈ S k with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
                    ‖(f p / (p : ℂ)) * b_ram (n / p)‖ := norm_sum_le _ _
              _ ≤ ∑ p ∈ S k with p ∣ n, ‖(f p / (p : ℂ)) * b_ram (n / p)‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun p hp ↦ by
                      have h := Finset.mem_filter.mp hp
                      exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩)
                    (fun _ _ _ ↦ norm_nonneg _)
              _ ≤ ∑ p ∈ S k with p ∣ n,
                    (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) := by
                  refine Finset.sum_le_sum fun p hp ↦ ?_
                  obtain ⟨hpS, hdvd⟩ := Finset.mem_filter.mp hp
                  have hp_pr := hS_prime k hk p hpS
                  have hp_mem : p ∈ Pset := hPset_eq ▸ Finset.mem_biUnion.mpr ⟨k, hk, hpS⟩
                  have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
                  have hq1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hp_pr.pos
                  have hω_le : (Pset.filter (· ∣ n)).card ≤ (Pset.filter (· ∣ n / p)).card + 1 := by
                    have hsub_ω : Pset.filter (· ∣ n) ⊆ insert p (Pset.filter (· ∣ n / p)) := by
                      intro q hq
                      obtain ⟨hqP, hqn⟩ := Finset.mem_filter.mp hq
                      obtain ⟨k', hk', hqS'⟩ := Finset.mem_biUnion.mp (hPset_eq ▸ hqP)
                      have hq_pr := hS_prime k' hk' q hqS'
                      rw [← Nat.mul_div_cancel' hdvd] at hqn
                      rcases hq_pr.dvd_mul.mp hqn with hqp | hqq
                      · exact Finset.mem_insert.mpr (Or.inl
                          ((Nat.prime_dvd_prime_iff_eq hq_pr hp_pr).mp hqp))
                      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hqP, hqq⟩))
                    exact le_trans (Finset.card_le_card hsub_ω) (Finset.card_insert_le _ _)
                  have hω_pos : 1 ≤ (Pset.filter (· ∣ n)).card :=
                    Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hdvd⟩⟩
                  have hcast_n : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
                    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
                  simp only [b_ram, hq1, ↓reduceIte, norm_mul, norm_div, Complex.norm_natCast]
                  have h1 : ‖f p‖ / (p : ℝ) ≤ 1 / (p : ℝ) :=
                    div_le_div_of_nonneg_right (hf p) (Nat.cast_nonneg p)
                  have h2 : ‖f (n / p)‖ / (((Pset.filter (· ∣ n / p)).card + 1 : ℕ) : ℝ) ≤
                      1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ) :=
                    div_le_div₀ zero_le_one (hf (n / p)) (Nat.cast_pos.mpr hω_pos)
                      (by exact_mod_cast hω_le)
                  calc (‖f p‖ / (p : ℝ)) *
                        (‖f (n / p)‖ / (((Pset.filter (· ∣ n / p)).card + 1 : ℕ) : ℝ) /
                          ((n / p : ℕ) : ℝ))
                      ≤ (1 / (p : ℝ)) *
                          ((1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) / ((n / p : ℕ) : ℝ)) :=
                        mul_le_mul h1 (div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _))
                          (by positivity) (by positivity)
                    _ = (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) := by
                        rw [hcast_n]; ring
    have hbiu : ∑ k ∈ I, ∑ p ∈ S k with p ∣ n,
          (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) =
        ∑ _p ∈ Pset.filter (· ∣ n),
          (1 / (n : ℝ)) * (1 / (((Pset.filter (· ∣ n)).card : ℕ) : ℝ)) := by
      have hfilt_eq : Pset.filter (· ∣ n) = I.biUnion (fun k ↦ (S k).filter (· ∣ n)) := by
        rw [hPset_eq, Finset.filter_biUnion]
      rw [hfilt_eq, Finset.sum_biUnion]
      intro k₁ hk₁ k₂ hk₂ hne
      exact Finset.disjoint_filter_filter (hdisj hk₁ hk₂ hne)
    rw [hbiu, Finset.sum_const, nsmul_eq_mul] at hle1
    by_cases h0 : (Pset.filter (· ∣ n)).card = 0
    · rw [h0] at hle1
      have hle0 : ‖∑ k ∈ I, ∑ p ∈ S k with p ∣ n ∧ ⌊Y⌋₊ / p < n / p ∧ n / p ≤ ⌊Y⌋₊ / a k,
          (f p / (p : ℂ)) * b_ram (n / p)‖ ≤ 0 := by simpa using hle1
      linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    · have hne : (((Pset.filter (· ∣ n)).card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
      calc ‖_‖ ≤ _ := hle1
        _ = 1 / (n : ℝ) := by field_simp [hne]
  have hsum_c : ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 ≤ (δ + 1 / Y) / Y := by
    have hsub : I_Y ⊆ Finset.Icc 1 N := fun n hn ↦
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega, (Finset.mem_Ioc.mp hn).2⟩
    rw [← Finset.sum_subset hsub (fun n _ hn ↦ by simp [c, hn])]
    calc ∑ n ∈ I_Y, ‖c n‖ ^ 2
        ≤ ∑ _n ∈ I_Y, (1 / Y ^ 2) := Finset.sum_le_sum fun n hn ↦ by
          have hgt : Y < (n : ℝ) := (Nat.floor_lt (by linarith)).mp (Finset.mem_Ioc.mp hn).1
          calc ‖c n‖ ^ 2 ≤ (1 / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hc_norm n hn) 2
            _ = 1 / (n : ℝ) ^ 2 := by ring
            _ ≤ 1 / Y ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos (by linarith))
                (pow_le_pow_left₀ (by linarith) hgt.le 2)
      _ = (I_Y.card : ℝ) / Y ^ 2 := by simp [div_eq_mul_inv]
      _ ≤ (δ * Y + 1) / Y ^ 2 := by
          gcongr
          have hle : ⌊Y⌋₊ ≤ N := Nat.floor_mono (by nlinarith)
          rw [Nat.card_Ioc, Nat.cast_sub hle]
          linarith [Nat.floor_le (show 0 ≤ (1 + δ) * Y by positivity), Nat.lt_floor_add_one Y]
      _ = (δ + 1 / Y) / Y := by field_simp [(show Y ≠ 0 by linarith)]
  simp_rw [hpoly]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hmv := Pretentious.integral_dirichletPoly_Icc_norm_sq_le N c (by linarith : -T ≤ T)
  rw [show T - -T = 2 * T by ring] at hmv
  have hN : (N : ℝ) ≤ 2 * Y := le_trans (Nat.floor_le (by positivity)) (by nlinarith)
  calc (∫ t in (-T)..T, ‖LargeSieve.dirichletPoly (Finset.Icc 1 N) c t‖ ^ 2)
      ≤ 16 * (2 * T + 2 * Y) * ((δ + 1 / Y) / Y) :=
        le_trans hmv (mul_le_mul (by linarith) hsum_c (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity))
    _ = 16 * (2 * T / Y + 2) * (δ + 1 / Y) := by field_simp [(show Y ≠ 0 by linarith)]

lemma integral_ramare_full_decomp_le
    (f : ArithmeticFunction ℂ) (hf_cm : f.IsCompletelyMultiplicative)
    (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (I : Finset ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (P Q : ℕ) (Pset : Finset ℕ)
    (hPset_eq : Pset = I.biUnion S)
    (hPset_range : Pset = Pretentious.primesInRange (P : ℝ) (Q : ℝ))
    (hdisj : (I : Set ℕ).PairwiseDisjoint S)
    (hS_prime : ∀ k ∈ I, ∀ p ∈ S k, p.Prime)
    (hS_range : ∀ k ∈ I, ∀ p ∈ S k, a k < p ∧ p ≤ a (k + 1))
    (ha_pos : ∀ k ∈ I, 1 ≤ a k)
    (hP_ge : 1 ≤ P) {X δ T : ℝ}
    (hX : 1 ≤ X) (hT0 : 0 ≤ T) (hTX : T ≤ X) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hwidth : ∀ k ∈ I, (a (k + 1) : ℝ) ≤ (1 + δ) * (a k : ℝ))
    (hA_pos : 0 < ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ))
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ Set.Icc (-T) T) :
    let b_ram : ℕ → ℂ := fun m ↦
      if 1 ≤ m then (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) / (m : ℂ) else 0
    let R_bilin : ℝ → ℂ := fun t ↦
      ∑ k ∈ I, Pretentious.primeDirichletPoly (S k) f t *
        LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / a k) (⌊4 * X⌋₊ / a k)) b_ram t
    (∫ t in E, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
      384 * (4 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) +
        2 * (Q : ℝ) ^ 2 / (X * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2)) +
      3072 / (P : ℝ) +
      1024 * (δ + 1 / X) +
      4 * (∫ t in E, ‖R_bilin t‖ ^ 2) := by
  classical
  intro b_ram R_bilin
  have hPset_pr : ∀ p ∈ Pset, p.Prime := fun p hp ↦ by
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp (hPset_eq ▸ hp)
    exact hS_prime k hk p hpk
  have hPset_gt : ∀ p ∈ Pset, (P : ℝ) < (p : ℝ) := fun p hp ↦
    (Pretentious.mem_primesInRange.mp (hPset_range ▸ hp)).2.1
  set D_no : ℝ → ℂ := fun t ↦ Pretentious.dyadicDirichletPoly
    (fun n ↦ if Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n then 0 else f n) X t
  set R_exact : ℝ → ℂ := fun t ↦
    ∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
      ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
        (f m / ((Pset.filter (· ∣ p * m)).card : ℂ)) *
          (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
  set R_decoup : ℝ → ℂ := fun t ↦
    ∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
      ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
        (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
          (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))
  set E_lo : ℝ → ℂ := fun t ↦ ∑ k ∈ I, ∑ p ∈ S k,
    (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
      LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / p) (⌊X⌋₊ / a k)) b_ram t
  set E_hi : ℝ → ℂ := fun t ↦ ∑ k ∈ I, ∑ p ∈ S k,
    (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
      LargeSieve.dirichletPoly (Finset.Ioc (⌊4 * X⌋₊ / p) (⌊4 * X⌋₊ / a k)) b_ram t
  have hdecomp : ∀ t : ℝ,
      Pretentious.dyadicDirichletPoly f X t =
        D_no t + (R_exact t - R_decoup t) + (R_decoup t - R_bilin t) + R_bilin t := fun t ↦ by
    have hsplit_no : Pretentious.dyadicDirichletPoly f X t - D_no t = R_exact t := by
      dsimp only [D_no, R_exact]
      rw [Pretentious.dyadicDirichletPoly_def, Pretentious.dyadicDirichletPoly_def,
        ← Finset.sum_sub_distrib, ← Pretentious.dyadicDirichletPoly_ramare_eq f hf_cm Pset hPset_pr,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hiff : Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n ↔ ∃ p ∈ Pset, p ∣ n := by
        rw [Pretentious.hasPrimeFactorInRange_iff, hPset_range]
      by_cases h : ∃ p ∈ Pset, p ∣ n
      · have h' : Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n := hiff.mpr h
        simp only [h, h', ↓reduceIte, zero_mul, sub_zero]
      · have h' : ¬ Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n := fun hh ↦ h (hiff.mp hh)
        simp only [h, h', ↓reduceIte, sub_self]
    linear_combination hsplit_no
  have hshift_eq : ∀ t : ℝ, R_decoup t - R_bilin t = E_lo t - E_hi t := fun t ↦ by
    have hdec_eq : R_decoup t = ∑ k ∈ I, ∑ p ∈ S k,
        (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p)) b_ram t := by
      dsimp only [R_decoup]
      have hbi : ∑ p ∈ Pset, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
            (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
              (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) =
          ∑ k ∈ I, ∑ p ∈ S k, (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
            ∑ m ∈ Finset.Ioc (⌊X⌋₊ / p) (⌊4 * X⌋₊ / p),
              (f m / (((Pset.filter (· ∣ m)).card + 1 : ℕ) : ℂ)) *
                (m : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) := by
        rw [Finset.sum_congr hPset_eq (fun _ _ ↦ rfl), Finset.sum_biUnion hdisj]
      rw [hbi]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      rw [LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1))]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m :=
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1)
      simp only [b_ram, hm1, ↓reduceIte, cpow_neg_one_sub_I_mul hm1 t]; ring
    have hbil_eq : R_bilin t = ∑ k ∈ I, ∑ p ∈ S k,
        (f p * (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) *
          LargeSieve.dirichletPoly (Finset.Ioc (⌊X⌋₊ / a k) (⌊4 * X⌋₊ / a k)) b_ram t := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Pretentious.primeDirichletPoly_def, Finset.sum_mul]
    rw [hdec_eq, hbil_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← mul_sub, ← mul_sub]; congr 1
    have hle_p : a k ≤ p := (hS_range k hk p hp).1.le
    have hX4 : ⌊X⌋₊ ≤ ⌊4 * X⌋₊ := Nat.floor_mono (by linarith)
    have hsub_dp : ∀ {A B : ℕ}, LargeSieve.dirichletPoly (Finset.Ioc A B) b_ram t =
        ∑ m ∈ Finset.Ioc A B, b_ram m * (m : ℂ) ^ (-Complex.I * (t : ℂ)) := fun {A B} ↦
      LargeSieve.dirichletPoly_eq_sum_cpow (fun m hm ↦
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1)) b_ram t
    rw [hsub_dp, hsub_dp, hsub_dp, hsub_dp]
    exact sum_Ioc_sub_sum_Ioc
      (Nat.div_le_div_left hle_p (ha_pos k hk))
      (Nat.div_le_div_left hle_p (ha_pos k hk))
      (Nat.div_le_div_right hX4) (Nat.div_le_div_right hX4) _
  have hcont_fn : ∀ (g : ℝ → ℂ), Continuous g →
      IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc (-T) T) volume := fun _ hg ↦
    (hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hcont_dyad := continuous_dyadicDirichletPoly f X
  have hcont_no := continuous_dyadicDirichletPoly
    (fun n ↦ if Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n then 0 else f n) X
  have hcont_bilin : Continuous R_bilin := continuous_finsetSum I fun k hk ↦
    (continuous_primeDirichletPoly (S k) f (fun p hp ↦ (hS_prime k hk p hp).one_lt.le)).mul
      (LargeSieve.continuous_dirichletPoly _ _)
  have hcont_cpow : ∀ (p : ℕ), 1 ≤ p →
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) := fun p hp ↦ by
    rw [show (fun t : ℝ ↦ (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))) from
      funext fun t ↦ Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)) _]
    fun_prop
  have hcont_Elo : Continuous E_lo := continuous_finsetSum I fun k hk ↦
    continuous_finsetSum (S k) fun p hp ↦
      (continuous_const.mul (hcont_cpow p (hS_prime k hk p hp).one_lt.le)).mul
        (LargeSieve.continuous_dirichletPoly _ _)
  have hcont_Ehi : Continuous E_hi := continuous_finsetSum I fun k hk ↦
    continuous_finsetSum (S k) fun p hp ↦
      (continuous_const.mul (hcont_cpow p (hS_prime k hk p hp).one_lt.le)).mul
        (LargeSieve.continuous_dirichletPoly _ _)
  have hcont_diff1 : Continuous (fun t ↦ R_exact t - R_decoup t) := by
    have : (fun t ↦ R_exact t - R_decoup t) = fun t ↦
        Pretentious.dyadicDirichletPoly f X t - D_no t - (E_lo t - E_hi t) - R_bilin t :=
      funext fun t ↦ by rw [← hshift_eq t]; linear_combination -hdecomp t
    rw [this]; exact ((hcont_dyad.sub hcont_no).sub (hcont_Elo.sub hcont_Ehi)).sub hcont_bilin
  have hcont_diff2 : Continuous (fun t ↦ R_decoup t - R_bilin t) := by
    rw [show (fun t ↦ R_decoup t - R_bilin t) = fun t ↦ E_lo t - E_hi t from funext hshift_eq]
    exact hcont_Elo.sub hcont_Ehi
  have hmono_E : ∀ (g : ℝ → ℂ), Continuous g →
      (∫ t in E, ‖g t‖ ^ 2) ≤ ∫ t in Set.Icc (-T) T, ‖g t‖ ^ 2 := fun g hg ↦
    setIntegral_mono_set (hcont_fn g hg) (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall hE_sub)
  have hstep_int : (∫ t in E, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2) ≤
      4 * (∫ t in Set.Icc (-T) T, ‖D_no t‖ ^ 2) +
      4 * (∫ t in Set.Icc (-T) T, ‖R_exact t - R_decoup t‖ ^ 2) +
      4 * (∫ t in Set.Icc (-T) T, ‖R_decoup t - R_bilin t‖ ^ 2) +
      4 * (∫ t in E, ‖R_bilin t‖ ^ 2) := by
    have hpw : ∀ t ∈ E, ‖Pretentious.dyadicDirichletPoly f X t‖ ^ 2 ≤
        4 * (‖D_no t‖ ^ 2 + ‖R_exact t - R_decoup t‖ ^ 2 +
          ‖R_decoup t - R_bilin t‖ ^ 2 + ‖R_bilin t‖ ^ 2) := fun t _ ↦ by
      rw [hdecomp t]; exact norm_add_four_sq_le _ _ _ _
    have hi1 : IntegrableOn (fun t ↦ ‖D_no t‖ ^ 2) E volume :=
      (hcont_fn _ hcont_no).mono_set hE_sub
    have hi2 : IntegrableOn (fun t ↦ ‖R_exact t - R_decoup t‖ ^ 2) E volume :=
      (hcont_fn _ hcont_diff1).mono_set hE_sub
    have hi3 : IntegrableOn (fun t ↦ ‖R_decoup t - R_bilin t‖ ^ 2) E volume :=
      (hcont_fn _ hcont_diff2).mono_set hE_sub
    have hi4 : IntegrableOn (fun t ↦ ‖R_bilin t‖ ^ 2) E volume :=
      (hcont_fn _ hcont_bilin).mono_set hE_sub
    have hi12 : IntegrableOn (fun t ↦ ‖D_no t‖ ^ 2 + ‖R_exact t - R_decoup t‖ ^ 2) E volume :=
      hi1.add hi2
    have hi123 : IntegrableOn (fun t ↦ ‖D_no t‖ ^ 2 + ‖R_exact t - R_decoup t‖ ^ 2 +
        ‖R_decoup t - R_bilin t‖ ^ 2) E volume := hi12.add hi3
    have hint_rhs : IntegrableOn (fun t ↦ 4 * (‖D_no t‖ ^ 2 + ‖R_exact t - R_decoup t‖ ^ 2 +
        ‖R_decoup t - R_bilin t‖ ^ 2 + ‖R_bilin t‖ ^ 2)) E volume :=
      (hi123.add hi4).const_mul 4
    have h1 := setIntegral_mono_on ((hcont_fn _ hcont_dyad).mono_set hE_sub) hint_rhs hE_meas hpw
    rw [integral_const_mul, integral_add hi123 hi4, integral_add hi12 hi3,
      integral_add hi1 hi2] at h1
    linarith [hmono_E D_no hcont_no, hmono_E _ hcont_diff1, hmono_E _ hcont_diff2]
  have hTX_div : 2 * T / X + 4 ≤ 6 := by
    rw [mul_div_assoc]; have : T / X ≤ 1 := (div_le_one (by linarith)).mpr hTX; linarith
  have hB1 : 4 * (∫ t in Set.Icc (-T) T, ‖D_no t‖ ^ 2) ≤
      384 * (4 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) +
        2 * (Q : ℝ) ^ 2 / (X * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hno := Pretentious.integral_dyadicDirichletPoly_noPrimeFactor_le hf hX (Nat.cast_nonneg Q)
      hT0 (by rwa [← hPset_range])
    rw [← hPset_range] at hno
    have hDno_eq : ∀ t : ℝ, D_no t = Pretentious.dyadicDirichletPoly
        (fun n ↦ @ite ℂ (Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n)
          (Pretentious.instDecidableHasPrimeFactorInRange (P : ℝ) (Q : ℝ) n) 0 (f n)) X t :=
      fun t ↦ by
        dsimp only [D_no]
        rw [Pretentious.dyadicDirichletPoly_def, Pretentious.dyadicDirichletPoly_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        by_cases h : Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n
        · simp only [h, ↓reduceIte]
        · simp only [h, ↓reduceIte]
    simp_rw [hDno_eq]
    calc 4 * (∫ t in (-T)..T, ‖Pretentious.dyadicDirichletPoly
            (fun n ↦ @ite ℂ (Pretentious.hasPrimeFactorInRange (P : ℝ) (Q : ℝ) n)
              (Pretentious.instDecidableHasPrimeFactorInRange (P : ℝ) (Q : ℝ) n) 0 (f n)) X t‖ ^ 2)
        ≤ 4 * (16 * (2 * T / X + 4) * (4 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) +
            2 * (Q : ℝ) ^ 2 / (X * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2))) :=
          mul_le_mul_of_nonneg_left hno (by norm_num)
      _ ≤ 4 * (16 * 6 * (4 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) +
            2 * (Q : ℝ) ^ 2 / (X * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2))) := by gcongr
      _ = 384 * (4 / (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) +
            2 * (Q : ℝ) ^ 2 / (X * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) ^ 2)) := by ring
  have hB2 : 4 * (∫ t in Set.Icc (-T) T, ‖R_exact t - R_decoup t‖ ^ 2) ≤ 3072 / (P : ℝ) := by
    have hdec := integral_ramare_decouple_error_sq_le f hf Pset hPset_pr hX
      (Nat.one_le_cast.mpr hP_ge) hT0 hPset_gt
    have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_ge
    calc 4 * (∫ t in Set.Icc (-T) T, ‖R_exact t - R_decoup t‖ ^ 2)
        ≤ 4 * (128 * (2 * T / X + 4) / (P : ℝ)) := by linarith
      _ ≤ 4 * (128 * 6 / (P : ℝ)) := by gcongr
      _ = 3072 / (P : ℝ) := by ring
  have hB3 : 4 * (∫ t in Set.Icc (-T) T, ‖R_decoup t - R_bilin t‖ ^ 2) ≤
      1024 * (δ + 1 / X) := by
    have hlo : (∫ t in Set.Icc (-T) T, ‖E_lo t‖ ^ 2) ≤ 16 * (2 * T / X + 2) * (δ + 1 / X) :=
      integral_endpoint_shift_sq_le f hf I a S Pset hPset_eq hdisj hS_prime hS_range
        ha_pos hX hδ0 hδ1 hT0 hwidth
    have hhi : (∫ t in Set.Icc (-T) T, ‖E_hi t‖ ^ 2) ≤
        16 * (2 * T / (4 * X) + 2) * (δ + 1 / (4 * X)) :=
      integral_endpoint_shift_sq_le f hf I a S Pset hPset_eq hdisj hS_prime hS_range
        ha_pos (by linarith : 1 ≤ 4 * X) hδ0 hδ1 hT0 hwidth
    have hpw : ∀ t ∈ Set.Icc (-T) T,
        ‖R_decoup t - R_bilin t‖ ^ 2 ≤ 2 * ‖E_lo t‖ ^ 2 + 2 * ‖E_hi t‖ ^ 2 := fun t _ ↦ by
      rw [hshift_eq t]
      have htri : ‖E_lo t - E_hi t‖ ≤ ‖E_lo t‖ + ‖E_hi t‖ := norm_sub_le _ _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖E_lo t‖ - ‖E_hi t‖)]
    have hint_rhs : IntegrableOn (fun t ↦ 2 * ‖E_lo t‖ ^ 2 + 2 * ‖E_hi t‖ ^ 2)
        (Set.Icc (-T) T) volume :=
      ((hcont_fn _ hcont_Elo).const_mul 2).add ((hcont_fn _ hcont_Ehi).const_mul 2)
    have hint2 := setIntegral_mono_on (hcont_fn _ hcont_diff2) hint_rhs measurableSet_Icc hpw
    rw [integral_add ((hcont_fn _ hcont_Elo).const_mul 2) ((hcont_fn _ hcont_Ehi).const_mul 2),
      integral_const_mul, integral_const_mul] at hint2
    have h1 : 2 * T / X + 2 ≤ 4 := by linarith
    have h2 : 2 * T / (4 * X) + 2 ≤ 4 := by
      rw [show 2 * T / (4 * X) = (1 / 2 : ℝ) * (T / X) by ring]
      have : T / X ≤ 1 := (div_le_one (by linarith)).mpr hTX; linarith
    have h3 : δ + 1 / (4 * X) ≤ δ + 1 / X := by gcongr; linarith
    have hlo' : (∫ t in Set.Icc (-T) T, ‖E_lo t‖ ^ 2) ≤ 64 * (δ + 1 / X) := by
      calc (∫ t in Set.Icc (-T) T, ‖E_lo t‖ ^ 2) ≤ 16 * (2 * T / X + 2) * (δ + 1 / X) := hlo
        _ ≤ 16 * 4 * (δ + 1 / X) := by gcongr
        _ = 64 * (δ + 1 / X) := by ring
    have hhi' : (∫ t in Set.Icc (-T) T, ‖E_hi t‖ ^ 2) ≤ 64 * (δ + 1 / X) := by
      calc (∫ t in Set.Icc (-T) T, ‖E_hi t‖ ^ 2)
          ≤ 16 * (2 * T / (4 * X) + 2) * (δ + 1 / (4 * X)) := hhi
        _ ≤ 16 * 4 * (δ + 1 / X) := by gcongr
        _ = 64 * (δ + 1 / X) := by ring
    linarith
  linarith


end

end PaperLib.Pretentious

module

public import PaperLib.Combinatorics.Additive.CyclicThreeAP
public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Quantitative Fourier-Analytic Roth Theorem for Three-Term Progressions

This module develops arithmetic-progression partitioning of `{1, ..., N}` via Dirichlet
approximation, proves the single-step quantitative Fourier density-increment bound on
`rothNumberNat`, and iterates it along an odd power tower to establish **Roth's 1953 quantitative
upper bound** `rothNumberNat n ≤ C * n / log (log n)` under standard Lean axioms:

1. **Arithmetic progression intersection and interval partitioning
   (`Finset.card_inter_arithProg_le`, `Finset.exists_arithProg_partition_Icc`)**: Freiman
   intersection bound `#(A ∩ Finset.arithProg a q L) ≤ rothNumberNat L` for `3`-AP-free sets along
   finite progressions `Finset.arithProg a q L`, and residue-class block partitioning of
   `Finset.Icc 1 N` with remainder strictly below `q * L`.
2. **Single-step quantitative Fourier Roth bound (`Nat.rothNumberNat_le_of_fourier_step`,
   `Nat.rothNumberNat_three_le_two`, `Nat.rothNumberNat_le_of_fourier_step_two_thirds`)**: combining
   `ZMod.exists_ne_zero_norm_fourierCoeff_ge` on `ZMod (2 * N + 1)` with Dirichlet's theorem and
   arc-variation bounds along progressions of length `2 * m + 1`, plus the explicit `c = 2 / 3` step
   for `N ≥ 200000`.
3. **Roth's 1953 Quantitative Theorem (`Nat.roth_rothNumberNat_upper`)**: iterating the single-step
   density increment along the odd tower `L_k = 3 ^ (100 * 4 ^ k)` yields `C > 0` and `N₀ ≥ 16`
   such that `(rothNumberNat n : ℝ) ≤ C * n / Real.log (Real.log n)` for all `n ≥ N₀`.

## Main declarations

* `Finset.card_inter_arithProg_le`, `Finset.exists_arithProg_partition_Icc`
* `Nat.rothNumberNat_le_of_fourier_step`, `Nat.rothNumberNat_three_le_two`,
  `Nat.rothNumberNat_le_of_fourier_step_two_thirds`
* `Nat.roth_rothNumberNat_upper`
-/

public section

open Finset
open scoped BigOperators

/-! ### 1. Arithmetic progression blocks and interval partitioning -/

section ProgressionPartition

namespace Finset

/-- Any `3`-AP-free subset intersects a length-`L` arithmetic progression of positive step in at
most `rothNumberNat L` elements. -/
theorem card_inter_arithProg_le {A : Finset ℕ} (hA : ThreeAPFree (A : Set ℕ))
    {a q L : ℕ} (hq : 0 < q) : #(A ∩ arithProg a q L) ≤ rothNumberNat L := by
  let T := A ∩ arithProg a q L
  let T' := (Finset.range L).filter fun j ↦ a + j * q ∈ T
  have hinj : Function.Injective (fun j ↦ a + j * q) :=
    fun _ _ hj ↦ Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hj)
  have himg : T'.image (fun j ↦ a + j * q) = T := by
    ext x
    simp only [T', mem_image, mem_filter, mem_range]
    refine ⟨by rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj, fun hx ↦ ?_⟩
    obtain ⟨j, hjL, rfl⟩ := mem_arithProg.mp (mem_inter.mp hx).2
    exact ⟨j, ⟨hjL, hx⟩, rfl⟩
  have hT'_free : ThreeAPFree (T' : Set ℕ) := fun j₁ hj₁ j₂ hj₂ j₃ hj₃ heq ↦
    hinj (hA (mem_inter.mp (mem_filter.mp hj₁).2).1 (mem_inter.mp (mem_filter.mp hj₂).2).1
      (mem_inter.mp (mem_filter.mp hj₃).2).1 (by linear_combination q * heq))
  rw [show #T = #T' by rw [← himg, Finset.card_image_of_injOn hinj.injOn]]
  exact hT'_free.le_rothNumberNat T' (fun j hj ↦ mem_range.mp (mem_filter.mp hj).1) rfl

private def classCount (N q s : ℕ) : ℕ :=
  if s < N then (N - 1 - s) / q + 1 else 0

private lemma mul_add_lt_iff_lt_classCount {N q s t : ℕ} (hq : 1 ≤ q) :
    t * q + s < N ↔ t < classCount N q s := by
  by_cases hs : s < N
  · simp only [classCount, hs, ↓reduceIte, Nat.lt_add_one_iff, Nat.le_div_iff_mul_le hq]; omega
  · simp only [classCount, hs, ↓reduceIte, Nat.not_lt_zero, iff_false]; omega

private lemma sum_classCount (N q : ℕ) (hq : 1 ≤ q) :
    ∑ s ∈ Finset.range q, classCount N q s = N := by
  let f : ℕ → Σ _ : ℕ, ℕ := fun n ↦ ⟨n % q, n / q⟩
  have hbij : Finset.card (Finset.range N) =
      Finset.card ((Finset.range q).sigma fun s ↦ Finset.range (classCount N q s)) := by
    refine Finset.card_bij (fun n _ ↦ f n) ?_ ?_ ?_
    · intro n hn
      have hnN := mem_range.mp hn
      have hdiv : n / q * q + n % q = n := by rw [mul_comm, Nat.div_add_mod]
      exact mem_sigma.mpr ⟨mem_range.mpr (Nat.mod_lt n hq),
        mem_range.mpr ((mul_add_lt_iff_lt_classCount hq).mp (by dsimp [f]; omega))⟩
    · intro n₁ _ n₂ _ h
      have hm := congrArg Sigma.fst h
      have hd := congrArg Sigma.snd h
      dsimp [f] at hm hd
      rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, hd, hm]
    · rintro ⟨s, t⟩ hst
      simp only [mem_sigma, mem_range] at hst
      refine ⟨t * q + s, mem_range.mpr ((mul_add_lt_iff_lt_classCount hq).mpr hst.2),
        Sigma.ext (by simp [f, Nat.mod_eq_of_lt hst.1]) (heq_of_eq ?_)⟩
      dsimp [f]
      rw [add_comm (t * q) s, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hst.1, zero_add]
  simpa [Finset.card_range, Finset.card_sigma] using hbij.symm

/-- Partition of `Finset.Icc 1 N` into pairwise disjoint arithmetic progressions of length `L` and
step `q`, leaving a remainder of cardinality strictly less than `q * L`. -/
theorem exists_arithProg_partition_Icc (N L q : ℕ) (hL : 1 ≤ L) (hq : 1 ≤ q) :
    ∃ S : Finset ℕ,
      (∀ a ∈ S, arithProg a q L ⊆ Finset.Icc 1 N) ∧
      (S : Set ℕ).PairwiseDisjoint (fun a ↦ arithProg a q L) ∧
      #(Finset.Icc 1 N \ S.biUnion (fun a ↦ arithProg a q L)) < q * L := by
  let blocks := (Finset.range q).sigma fun s ↦ Finset.range (classCount N q s / L)
  let base : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ 1 + p.1 + p.2 * L * q
  let S : Finset ℕ := blocks.image base
  have hbase_inj : Set.InjOn base (blocks : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨s₁, b₁⟩ h₁ ⟨s₂, b₂⟩ h₂ heq
    simp only [blocks, mem_coe, mem_sigma, mem_range] at h₁ h₂
    dsimp [base] at heq
    have hs_eq : s₁ + b₁ * L * q = s₂ + b₂ * L * q := by omega
    have hmod : s₁ = s₂ := by
      have h1 := congrArg (· % q) hs_eq
      rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1] at h1
    subst hmod
    simp [Nat.eq_of_mul_eq_mul_right hL (Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hs_eq))]
  have hsub : ∀ p ∈ blocks, arithProg (base p) q L ⊆ Finset.Icc 1 N := by
    rintro ⟨s, b⟩ hp x hx
    simp only [blocks, mem_sigma, mem_range] at hp
    obtain ⟨j, hjL, rfl⟩ := mem_arithProg.mp hx
    have hlt_count : b * L + j < classCount N q s := lt_of_lt_of_le (by rw [Nat.succ_mul]; omega)
      ((Nat.mul_le_mul_right L hp.2).trans (Nat.div_mul_le_self (classCount N q s) L))
    have hltN := (mul_add_lt_iff_lt_classCount hq).mpr hlt_count
    rw [mem_Icc]; dsimp [base]; exact ⟨by omega, by nlinarith⟩
  have hdisj_blocks : (blocks : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint
      (fun p ↦ arithProg (base p) q L) := by
    rintro ⟨s₁, b₁⟩ h₁ ⟨s₂, b₂⟩ h₂ hne
    simp only [blocks, mem_coe, mem_sigma, mem_range] at h₁ h₂
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    obtain ⟨j₁, hj₁, rfl⟩ := mem_arithProg.mp hx₁
    obtain ⟨j₂, hj₂, heq⟩ := mem_arithProg.mp hx₂
    dsimp [base] at heq
    have hs_eq : s₁ + (b₁ * L + j₁) * q = s₂ + (b₂ * L + j₂) * q := by linarith
    have hs : s₁ = s₂ := by
      have h1 := congrArg (· % q) hs_eq
      rwa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₁.1,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h₂.1] at h1
    subst hs
    have hdiv : j₁ + b₁ * L = j₂ + b₂ * L := by
      have := Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel hs_eq); omega
    have hb : b₁ = b₂ := by
      have h1 := congrArg (· / L) hdiv
      rwa [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj₁, zero_add,
        Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj₂, zero_add] at h1
    exact hne (by simp [hb])
  have hS_sub : ∀ a ∈ S, arithProg a q L ⊆ Finset.Icc 1 N := fun a ha ↦ by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha; exact hsub p hp
  have hS_disj : (S : Set ℕ).PairwiseDisjoint (fun a ↦ arithProg a q L) := by
    intro a₁ ha₁ a₂ ha₂ hne
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp ha₁
    obtain ⟨p₂, hp₂, rfl⟩ := mem_image.mp ha₂
    exact hdisj_blocks hp₁ hp₂ fun heq ↦ hne (by rw [heq])
  have hU_sub := Finset.biUnion_subset.mpr hS_sub
  have hU_card : #(S.biUnion (fun a ↦ arithProg a q L)) =
      ∑ s ∈ Finset.range q, (classCount N q s / L) * L := by
    rw [Finset.card_biUnion hS_disj, sum_congr rfl fun _ _ ↦ card_arithProg hq, sum_const,
      nsmul_eq_mul, Finset.card_image_of_injOn hbase_inj]
    simp [blocks, Finset.card_sigma, sum_mul]
  have hrem_card : #(Finset.Icc 1 N \ S.biUnion (fun a ↦ arithProg a q L)) =
      ∑ s ∈ Finset.range q, classCount N q s % L := by
    have hsplit : N = (∑ s ∈ Finset.range q, (classCount N q s / L) * L) +
        ∑ s ∈ Finset.range q, classCount N q s % L := by
      rw [← Finset.sum_add_distrib]
      conv_lhs => rw [← sum_classCount N q hq]
      exact sum_congr rfl fun s _ ↦ (Nat.div_add_mod' (classCount N q s) L).symm
    rw [Finset.card_sdiff_of_subset hU_sub, show #(Finset.Icc 1 N) = N by simp, hU_card]
    omega
  refine ⟨S, hS_sub, hS_disj, ?_⟩
  rw [hrem_card]
  have hlt_L : ∑ s ∈ Finset.range q, classCount N q s % L ≤ q * (L - 1) :=
    (sum_le_sum fun s _ ↦ Nat.le_pred_of_lt (Nat.mod_lt _ hL)).trans_eq (by simp)
  exact lt_of_le_of_lt hlt_L (by
    rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_lt (Nat.mul_pos hq hL) hq)

end Finset

end ProgressionPartition

/-! ### 2. Single-step Fourier Roth bound and quantitative iteration -/

section RothBounds

namespace Nat

private lemma norm_stdAddChar_unit {P : ℕ} [NeZero P] (a : ZMod P) :
    ‖(ZMod.stdAddChar (N := P) a : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma real_abs_eq_two_max_zero_sub (u : ℝ) : |u| = 2 * max u 0 - u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu, max_eq_left hu]; ring
  · rw [abs_of_nonpos hu, max_eq_right hu]; ring

private lemma norm_stdAddChar_sub_center {P m M q j : ℕ} [NeZero P]
    (r : ZMod P) (k : ℤ) (hM : 1 ≤ M) (hj : j < 2 * m + 1)
    (happrox : |↑q * ((r.val : ℝ) / P) - k| ≤ 1 / (M + 1)) (a : ℕ) :
    ‖(ZMod.stdAddChar (N := P) (r * ((a + j * q : ℕ) : ZMod P)) : ℂ) -
        (ZMod.stdAddChar (N := P) (r * ((a + m * q : ℕ) : ZMod P)) : ℂ)‖ ≤
      2 * Real.pi * m / M := by
  let e : ℕ → ℂ := fun x ↦ (ZMod.stdAddChar (N := P) (r * (x : ZMod P)) : ℂ)
  have hfactor : e (a + j * q) =
      e (a + m * q) * (ZMod.stdAddChar (N := P) (r * ((((j : ℤ) - m) * q : ℤ) : ZMod P)) : ℂ) := by
    dsimp [e]; rw [← AddChar.map_add_eq_mul]; congr 1; push_cast; ring
  have hdiff : ‖e (a + j * q) - e (a + m * q)‖ =
      ‖(ZMod.stdAddChar (N := P) (r * ((((j : ℤ) - m) * q : ℤ) : ZMod P)) : ℂ) - 1‖ := by
    rw [hfactor, show e (a + m * q) *
        ZMod.stdAddChar (r * ((((j : ℤ) - m) * q : ℤ) : ZMod P)) - e (a + m * q) =
        e (a + m * q) * (ZMod.stdAddChar (r * ((((j : ℤ) - m) * q : ℤ) : ZMod P)) - 1) by ring,
      norm_mul, norm_stdAddChar_unit, one_mul]
  rw [hdiff, show r * ((((j : ℤ) - m) * q : ℤ) : ZMod P) =
      ((((j : ℤ) - m) * (r.val : ℤ) * (q : ℤ) : ℤ) : ZMod P) from by
        push_cast; rw [ZMod.natCast_zmod_val]; ring, ZMod.stdAddChar_coe]
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  let t : ℝ := (j : ℝ) - m
  let err : ℝ := (q : ℝ) * ((r.val : ℝ) / P) - k
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I *
        ((((j : ℤ) - m) * (r.val : ℤ) * (q : ℤ) : ℤ) : ℂ) / P) =
      Complex.exp (Complex.I * ((2 * Real.pi * t * err : ℝ) : ℂ)) := by
    rw [show 2 * Real.pi * Complex.I * ((((j : ℤ) - m) * (r.val : ℤ) * (q : ℤ) : ℤ) : ℂ) / P =
        Complex.I * ((2 * Real.pi * t * err : ℝ) : ℂ) +
          (((j : ℤ) - m) * k : ℤ) * (2 * Real.pi * Complex.I) by
      dsimp [t, err]; push_cast; field_simp [hP_pos.ne']; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have ht_abs : |t| ≤ m := by
    rw [abs_le]
    have hjR : (j : ℝ) ≤ 2 * m := by exact_mod_cast Nat.lt_succ_iff.mp hj
    dsimp [t]; constructor <;> linarith
  have herr_abs : |err| ≤ 1 / (M : ℝ) :=
    happrox.trans (one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (by linarith))
  have hpi_nonneg : 0 ≤ 2 * Real.pi := by positivity
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hpi_nonneg])).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left ht_abs hpi_nonneg) herr_abs (abs_nonneg _)
      (by positivity)).trans_eq (by ring))

private lemma fourier_arithProg_bound {P m M q : ℕ} [NeZero P]
    (r : ZMod P) (k : ℤ) (hq : 0 < q) (hM : 1 ≤ M)
    (happrox : |↑q * ((r.val : ℝ) / P) - k| ≤ 1 / (M + 1))
    (ψ : ℕ → ℝ) (hψ_abs : ∀ x : ℕ, |ψ x| ≤ 1) (a : ℕ) :
    ‖∑ x ∈ Finset.arithProg a q (2 * m + 1),
        (ψ x : ℂ) * (ZMod.stdAddChar (N := P) (r * (x : ZMod P)) : ℂ)‖ ≤
      |∑ x ∈ Finset.arithProg a q (2 * m + 1), ψ x| + (2 * m + 1 : ℝ) * (2 * Real.pi * m / M) := by
  let Pset := Finset.arithProg a q (2 * m + 1)
  let e : ℕ → ℂ := fun x ↦ (ZMod.stdAddChar (N := P) (r * (x : ZMod P)) : ℂ)
  let c₀ := a + m * q
  let s : ℝ := ∑ x ∈ Pset, ψ x
  have hrewrite : ∑ x ∈ Pset, (ψ x : ℂ) * e x =
      (s : ℂ) * e c₀ + ∑ x ∈ Pset, (ψ x : ℂ) * (e x - e c₀) := by
    have hsC : (s : ℂ) = ∑ x ∈ Pset, (ψ x : ℂ) := by dsimp [s]; push_cast; rfl
    rw [hsC, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [show (∑ x ∈ Pset, (ψ x : ℂ) * e x) = (s : ℂ) * e c₀ +
      ∑ x ∈ Pset, (ψ x : ℂ) * (e x - e c₀) from hrewrite]
  have hnorm1 : ‖(s : ℂ) * e c₀‖ = |s| := by
    rw [norm_mul, norm_stdAddChar_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hnorm2 : ‖∑ x ∈ Pset, (ψ x : ℂ) * (e x - e c₀)‖ ≤
      (2 * m + 1 : ℝ) * (2 * Real.pi * m / M) := by
    have h1 : ∑ x ∈ Pset, ‖(ψ x : ℂ) * (e x - e c₀)‖ ≤ ∑ _x ∈ Pset, (2 * Real.pi * m / M) :=
      sum_le_sum fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_arithProg.mp hx
        have h1 : ‖(ψ (a + j * q) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hψ_abs _
        rw [norm_mul]
        exact (mul_le_mul h1 (norm_stdAddChar_sub_center r k hM hj happrox a)
          (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
    exact (norm_sum_le _ _).trans (h1.trans_eq (by
      rw [Finset.sum_const, Finset.card_arithProg hq, nsmul_eq_mul]; push_cast; rfl))
  exact (norm_add_le _ _).trans (_root_.add_le_add hnorm1.le hnorm2)

private lemma norm_fourierCoeff_balancedInd_lt {N m M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N) (hA_ap : ThreeAPFree (A : Set ℕ))
    {c ε : ℝ} (hε0 : 0 < ε) (hα_lb : c - ε ≤ (#A : ℝ) / N) (hα_nonneg : 0 ≤ (#A : ℝ) / N)
    (hα_le_one : (#A : ℝ) / N ≤ 1)
    (hbase : (rothNumberNat (2 * m + 1) : ℝ) ≤ c * (2 * m + 1)) (r : ZMod (2 * N + 1)) :
    ‖ZMod.fourierCoeff (2 * N + 1) (ZMod.balancedInd N A) r‖ <
      2 * ε * N + 2 * (M : ℝ) * (2 * m + 1) + 2 * Real.pi * m * N / M := by
  let α : ℝ := (#A : ℝ) / N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  obtain ⟨q, hq_pos, hq_le_M, hq_approx⟩ :=
    Real.exists_nat_abs_mul_sub_round_le ((r.val : ℝ) / ((2 * N + 1 : ℕ) : ℝ)) hM
  obtain ⟨S, hS_sub, hS_disj, hrem_lt⟩ :=
    Finset.exists_arithProg_partition_Icc N (2 * m + 1) q (by omega) hq_pos
  set U : Finset ℕ := S.biUnion fun a ↦ Finset.arithProg a q (2 * m + 1)
  set R : Finset ℕ := Finset.Icc 1 N \ U
  have hU_sub : U ⊆ Finset.Icc 1 N := Finset.biUnion_subset.mpr hS_sub
  have hI_range : Finset.Icc 1 N ⊆ Finset.range (2 * N + 1) := fun a ha ↦
    mem_range.mpr (by have := mem_Icc.mp ha; omega)
  let ψ : ℕ → ℝ := fun x ↦ (if x ∈ A then 1 else 0) - α
  have hψ_sum_I : ∑ x ∈ Finset.Icc 1 N, ψ x = 0 := by
    have h1 : ∑ x ∈ Finset.Icc 1 N, (if x ∈ A then (1 : ℝ) else 0) = (#A : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hA_sub]; simp
    simp only [ψ, sum_sub_distrib, h1, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    dsimp [α]; rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]
  have hψ_abs_le : ∀ x : ℕ, |ψ x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ A <;> simp only [ψ, hx, ↓reduceIte, zero_sub, abs_neg]
    · rw [abs_of_nonneg (sub_nonneg.mpr hα_le_one)]; linarith
    · rw [abs_of_nonneg hα_nonneg]; exact hα_le_one
  have hg_eq : ZMod.fourierCoeff (2 * N + 1) (ZMod.balancedInd N A) r = ∑ x ∈ Finset.Icc 1 N,
      (ψ x : ℂ) * (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ) := by
    rw [ZMod.balancedInd_def, ZMod.fourierCoeff_sub, ZMod.fourierCoeff_real_smul,
      ZMod.fourierCoeff_finsetInd (hA_sub.trans hI_range), ZMod.fourierCoeff_finsetInd hI_range]
    have hsplit : ∑ a ∈ A, (ZMod.stdAddChar (N := 2 * N + 1) (r * (a : ZMod (2 * N + 1))) : ℂ) =
        ∑ x ∈ Finset.Icc 1 N, (if x ∈ A then (1 : ℂ) else 0) *
          (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ) := by
      simp_rw [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hA_sub]
    rw [hsplit, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [ψ, α, hx, sub_mul]
  let s : ℕ → ℝ := fun a ↦ ∑ x ∈ Finset.arithProg a q (2 * m + 1), ψ x
  have hs_le : ∀ a ∈ S, s a ≤ ε * (2 * m + 1) := fun a _ ↦ by
    have hcard_P := Finset.card_arithProg (a := a) (k := 2 * m + 1) hq_pos
    have hAP_le : (#(A ∩ Finset.arithProg a q (2 * m + 1)) : ℝ) ≤ c * (2 * m + 1) :=
      (Nat.cast_le.mpr (Finset.card_inter_arithProg_le hA_ap hq_pos)).trans hbase
    have hs_eq : s a = (#(A ∩ Finset.arithProg a q (2 * m + 1)) : ℝ) - α * (2 * m + 1) := by
      dsimp [s]
      have h1 : ∑ x ∈ Finset.arithProg a q (2 * m + 1), (if x ∈ A then (1 : ℝ) else 0) =
          (#(A ∩ Finset.arithProg a q (2 * m + 1)) : ℝ) := by
        rw [← Finset.sum_filter, show (Finset.arithProg a q (2 * m + 1)).filter (· ∈ A) =
          A ∩ Finset.arithProg a q (2 * m + 1) by ext x; simp [and_comm]]; simp
      simp only [ψ, sum_sub_distrib, h1, sum_const, hcard_P, nsmul_eq_mul]; push_cast; ring
    rw [hs_eq]; nlinarith [show (0 : ℝ) ≤ 2 * m + 1 by positivity, show c - ε ≤ α from hα_lb]
  have hS_card_mul : (#S : ℝ) * (2 * m + 1) ≤ N := by
    have hU_card : #U = #S * (2 * m + 1) := by
      rw [Finset.card_biUnion hS_disj, sum_congr rfl fun _ _ ↦ Finset.card_arithProg hq_pos]; simp
    exact_mod_cast (hU_card ▸ (by simpa using Finset.card_le_card hU_sub : #U ≤ N))
  have hsum_abs_s : ∑ a ∈ S, |s a| ≤ 2 * ε * N + (#R : ℝ) := by
    have hs_sum : ∑ a ∈ S, s a = -∑ x ∈ R, ψ x := by
      have hU_sum : ∑ a ∈ S, s a = ∑ x ∈ U, ψ x := (Finset.sum_biUnion hS_disj).symm
      have hIU : ∑ x ∈ R, ψ x + ∑ x ∈ U, ψ x = 0 := by rw [Finset.sum_sdiff hU_sub, hψ_sum_I]
      linarith only [hU_sum, hIU]
    have hmax_le : ∑ a ∈ S, max (s a) 0 ≤ (#S : ℝ) * (ε * (2 * m + 1)) :=
      (sum_le_sum fun a ha ↦ max_le (hs_le a ha) (mul_nonneg hε0.le (by positivity))).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hR_le : -∑ a ∈ S, s a ≤ (#R : ℝ) := by
      rw [hs_sum, neg_neg]
      exact (sum_le_sum fun x _ ↦ (le_abs_self _).trans (hψ_abs_le x)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])
    have hrew : ∑ a ∈ S, |s a| = 2 * (∑ a ∈ S, max (s a) 0) - ∑ a ∈ S, s a := by
      simp_rw [real_abs_eq_two_max_zero_sub, sum_sub_distrib, ← mul_sum]
    have h2 : 2 * ((#S : ℝ) * (ε * (2 * m + 1))) = 2 * ε * ((#S : ℝ) * (2 * m + 1)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hS_card_mul (show 0 ≤ 2 * ε by positivity)
    linarith only [hrew, hmax_le, hR_le, h2, h3]
  have hrem_norm : ‖∑ x ∈ R, (ψ x : ℂ) *
      (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖ ≤ (#R : ℝ) := by
    have h1 : ∑ x ∈ R, ‖(ψ x : ℂ) *
        (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖ ≤
        ∑ _x ∈ R, (1 : ℝ) := sum_le_sum fun x _ ↦ by
      rw [norm_mul, norm_stdAddChar_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hψ_abs_le x
    exact (norm_sum_le _ _).trans (h1.trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
  have hsplit_sum : ZMod.fourierCoeff (2 * N + 1) (ZMod.balancedInd N A) r =
      (∑ a ∈ S, ∑ x ∈ Finset.arithProg a q (2 * m + 1),
        (ψ x : ℂ) * (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)) +
        ∑ x ∈ R, (ψ x : ℂ) *
          (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ) := by
    rw [hg_eq, ← Finset.sum_sdiff hU_sub, Finset.sum_biUnion hS_disj, add_comm]
  have hprog_sum : ∑ a ∈ S, ‖∑ x ∈ Finset.arithProg a q (2 * m + 1), (ψ x : ℂ) *
        (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖ ≤
      (∑ a ∈ S, |s a|) + 2 * Real.pi * m * N / M := by
    have h1 : ∑ a ∈ S, ‖∑ x ∈ Finset.arithProg a q (2 * m + 1), (ψ x : ℂ) *
          (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖ ≤
        ∑ a ∈ S, (|s a| + (2 * m + 1 : ℝ) * (2 * Real.pi * m / M)) := sum_le_sum fun a _ ↦
      fourier_arithProg_bound (P := 2 * N + 1) (m := m) r _ hq_pos hM hq_approx ψ hψ_abs_le a
    have h2 : ∑ a ∈ S, (|s a| + (2 * m + 1 : ℝ) * (2 * Real.pi * m / M)) =
        (∑ a ∈ S, |s a|) + (#S : ℝ) * ((2 * m + 1 : ℝ) * (2 * Real.pi * m / M)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hosc := mul_le_mul_of_nonneg_right hS_card_mul (show 0 ≤ 2 * Real.pi * m / M by positivity)
    linarith only [h1, h2, hosc,
      show (#S : ℝ) * ((2 * m + 1 : ℝ) * (2 * Real.pi * m / M)) =
        (#S : ℝ) * (2 * m + 1) * (2 * Real.pi * m / M) by ring,
      show (N : ℝ) * (2 * Real.pi * m / M) = 2 * Real.pi * m * N / M by ring]
  have hnorm_sum : ‖ZMod.fourierCoeff (2 * N + 1) (ZMod.balancedInd N A) r‖ ≤
      (∑ a ∈ S, ‖∑ x ∈ Finset.arithProg a q (2 * m + 1),
        (ψ x : ℂ) * (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖) +
      ‖∑ x ∈ R, (ψ x : ℂ) *
        (ZMod.stdAddChar (N := 2 * N + 1) (r * (x : ZMod (2 * N + 1))) : ℂ)‖ := by
    rw [hsplit_sum]; exact (norm_add_le _ _).trans (_root_.add_le_add (norm_sum_le _ _) le_rfl)
  have hR_lt : (#R : ℝ) < (M : ℝ) * (2 * m + 1) := by
    exact_mod_cast hrem_lt.trans_le (Nat.mul_le_mul_right _ hq_le_M)
  linarith only [hnorm_sum, hprog_sum, hsum_abs_s, hrem_norm, hR_lt]

/-- **Single-step quantitative Fourier Roth theorem**: if
`rothNumberNat (2 * m + 1) ≤ c * (2 * m + 1)` and the parameters `c, ε, m, M, N` satisfy the
Fourier density-increment inequality, then `rothNumberNat N ≤ (c - ε) * N`. -/
theorem rothNumberNat_le_of_fourier_step {c ε : ℝ} {m M N : ℕ}
    (hε0 : 0 < ε) (hεc : ε < c) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hbase : (rothNumberNat (2 * m + 1) : ℝ) ≤ c * (2 * m + 1))
    (hstep : 2 * ε * N + 2 * (M : ℝ) * (2 * m + 1) + 2 * Real.pi * m * N / M <
      ((c - ε) ^ 2 * N - 2) / 6) : (rothNumberNat N : ℝ) ≤ (c - ε) * N := by
  by_contra! hgt
  obtain ⟨A₀, hA₀_sub, hA₀_card, hA₀_ap⟩ := rothNumberNat_spec N
  let A : Finset ℕ := A₀.image (· + 1)
  have hA_sub : A ⊆ Finset.Icc 1 N := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    have hyN := mem_range.mp (hA₀_sub hy)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hA_card : #A = rothNumberNat N := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), hA₀_card]
  have hA_ap : ThreeAPFree (A : Set ℕ) := fun a ha b hb c hc hap ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hb)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp (mem_coe.mp hc)
    have hxy := hA₀_ap hx hy hz (by omega); omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcε_pos : 0 < c - ε := sub_pos.mpr hεc
  have hA_ne : A.Nonempty := by
    rw [← Finset.card_pos, ← Nat.cast_pos (α := ℝ), hA_card]; linarith [mul_pos hcε_pos hN_pos]
  have hα_gt : c - ε < (#A : ℝ) / N := (lt_div_iff₀ hN_pos).mpr (hA_card ▸ hgt)
  have hα_le_one : (#A : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr
    (by simpa using Finset.card_le_card hA_sub : #A ≤ N))
  obtain ⟨r, _hr_ne, hr_lb⟩ := ZMod.exists_ne_zero_norm_fourierCoeff_ge hN hA_sub hA_ne hA_ap
  have hr_strict : ((c - ε) ^ 2 * N - 2) / 6 <
      ‖ZMod.fourierCoeff (2 * N + 1) (ZMod.balancedInd N A) r‖ :=
    (by gcongr : ((c - ε) ^ 2 * N - 2) / 6 < (((#A : ℝ) / N) ^ 2 * N - 2) / 6).trans_le hr_lb
  have hr_ub := norm_fourierCoeff_balancedInd_lt hN hM hA_sub hA_ap hε0 hα_gt.le
    (hcε_pos.trans hα_gt).le hα_le_one hbase r
  linarith only [hr_strict, hr_ub, hstep]

/-- Base bound `rothNumberNat 3 ≤ 2` since `{0, 1, 2}` forms a three-term arithmetic progression. -/
theorem rothNumberNat_three_le_two : rothNumberNat 3 ≤ 2 := by
  by_contra! hgt
  obtain ⟨t, ht_sub, ht_card, ht_ap⟩ := rothNumberNat_spec 3
  have ht_eq : t = Finset.range 3 :=
    Finset.eq_of_subset_of_card_le ht_sub (by rw [ht_card, Finset.card_range]; exact hgt)
  have h0 : 0 ∈ t := ht_eq ▸ by decide
  have h1 : 1 ∈ t := ht_eq ▸ by decide
  have h2 : 2 ∈ t := ht_eq ▸ by decide
  exact absurd (ht_ap h0 h1 h2 rfl) (by decide)

/-- Explicit instantiation of `Nat.rothNumberNat_le_of_fourier_step` at `c = 2 / 3`, `m = 1`,
`ε = 1 / 100`, and `M = 200`, giving `rothNumberNat N ≤ (2 / 3 - 1 / 100) * N` for `N ≥ 200000`. -/
theorem rothNumberNat_le_of_fourier_step_two_thirds {N : ℕ} (hN : 200000 ≤ N) :
    (rothNumberNat N : ℝ) ≤ ((2 : ℝ) / 3 - 1 / 100) * N := by
  refine rothNumberNat_le_of_fourier_step (c := (2 : ℝ) / 3) (ε := 1 / 100) (m := 1)
    (M := 200) (N := N) (by norm_num) (by norm_num) (by omega) (by omega) ?_ ?_
  · have h3 : (rothNumberNat (2 * 1 + 1) : ℝ) ≤ 2 := by exact_mod_cast rothNumberNat_three_le_two
    linarith
  · have hpi := Real.pi_lt_four
    have hN_real : (200000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N := by linarith
    have hpi_term : 2 * Real.pi * ((1 : ℕ) : ℝ) * N / ((200 : ℕ) : ℝ) < 2 * 4 * N / 200 := by
      push_cast; nlinarith [hpi]
    linarith

/-! ### 3. Roth's 1953 quantitative upper bound `O(n / log log n)` -/

private def rothTower (k : ℕ) : ℕ :=
  3 ^ (100 * 4 ^ k)

private noncomputable def rothDens : ℕ → ℝ
  | 0 => 1
  | k + 1 => rothDens k - (rothDens k) ^ 2 / 60

private lemma rothTower_succ (k : ℕ) : rothTower (k + 1) = (rothTower k) ^ 4 := by
  simp only [rothTower, pow_succ, ← mul_assoc, pow_mul]

private lemma rothTower_mod_two (k : ℕ) : rothTower k % 2 = 1 := by
  simp [rothTower, Nat.pow_mod]

private lemma two_mul_div_two_add_one_rothTower (k : ℕ) :
    2 * (rothTower k / 2) + 1 = rothTower k := by
  have hmod := rothTower_mod_two k
  have hdiv := Nat.div_add_mod (rothTower k) 2
  omega

private lemma thousand_mul_four_pow_le_rothTower : ∀ k : ℕ, 1000 * 4 ^ k ≤ rothTower k
  | 0 => by
    have h7 : 1000 ≤ 3 ^ 7 := by decide
    exact h7.trans (Nat.pow_le_pow_right (by decide) (by decide : 7 ≤ 100 * 4 ^ 0))
  | k + 1 => by
    have ih := thousand_mul_four_pow_le_rothTower k
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have h4 : 4 ≤ rothTower k := by omega
    rw [rothTower_succ, pow_succ, ← Nat.mul_assoc]
    calc
      1000 * 4 ^ k * 4 ≤ rothTower k * rothTower k := Nat.mul_le_mul ih h4
      _ ≤ (rothTower k) ^ 4 := by
        have hsq : 1 ≤ (rothTower k) ^ 2 := by nlinarith
        nlinarith

private lemma rothDens_bounds :
    ∀ k : ℕ, ((1 : ℝ) / 2) ^ k ≤ rothDens k ∧ rothDens k ≤ 1
  | 0 => by simp [rothDens]
  | k + 1 => by
    obtain ⟨hlb, hub⟩ := rothDens_bounds k
    have hc_pos : 0 < rothDens k := lt_of_lt_of_le (by positivity) hlb
    simp only [rothDens, pow_succ]
    refine ⟨?_, by nlinarith [sq_nonneg (rothDens k)]⟩
    have hhalf : ((1 : ℝ) / 2) * rothDens k ≤ rothDens k - (rothDens k) ^ 2 / 60 := by
      nlinarith
    exact (mul_le_mul_of_nonneg_right hlb (by norm_num)).trans (by linarith)

private lemma inv_rothDens_ge : ∀ k : ℕ, 1 + (k : ℝ) / 60 ≤ 1 / rothDens k
  | 0 => by simp [rothDens]
  | k + 1 => by
    have ih := inv_rothDens_ge k
    obtain ⟨hlb, hub⟩ := rothDens_bounds k
    have hc_pos : 0 < rothDens k := lt_of_lt_of_le (by positivity) hlb
    have hnext_pos : 0 < rothDens (k + 1) :=
      lt_of_lt_of_le (by positivity) (rothDens_bounds (k + 1)).1
    have hstep : 1 / rothDens k + 1 / 60 ≤ 1 / rothDens (k + 1) := by
      rw [show 1 / rothDens k + 1 / 60 = (60 + rothDens k) / (60 * rothDens k) by
        field_simp, div_le_div_iff₀ (by positivity) hnext_pos]
      simp only [rothDens]
      nlinarith [sq_nonneg (rothDens k)]
    push_cast
    linarith

private lemma rothDens_le_div (k : ℕ) : rothDens k ≤ 60 / ((k : ℝ) + 1) := by
  have hc_pos : 0 < rothDens k := lt_of_lt_of_le (by positivity) (rothDens_bounds k).1
  have hinv := inv_rothDens_ge k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hle : ((k : ℝ) + 1) / 60 ≤ 1 / rothDens k := by linarith
  rw [div_le_div_iff₀ (by norm_num) hc_pos] at hle
  rw [le_div_iff₀ hk_pos]
  linarith

private lemma rothNumberNat_rothTower_le :
    ∀ k : ℕ, (rothNumberNat (rothTower k) : ℝ) ≤ rothDens k * (rothTower k : ℝ)
  | 0 => by
    simp only [rothDens, one_mul]
    exact_mod_cast rothNumberNat_le (rothTower 0)
  | k + 1 => by
    have ih := rothNumberNat_rothTower_le k
    set L : ℕ := rothTower k
    obtain ⟨hlb, hub⟩ := rothDens_bounds k
    set c : ℝ := rothDens k
    have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hlb
    have hL_ge : 1000 * 4 ^ k ≤ L := thousand_mul_four_pow_le_rothTower k
    have hL_1000 : 1000 ≤ L :=
      (Nat.le_mul_of_pos_right 1000 (Nat.one_le_pow k 4 (by decide))).trans hL_ge
    have hc2L : 1000 ≤ c ^ 2 * (L : ℝ) := by
      have hLR : (1000 : ℝ) * (4 : ℝ) ^ k ≤ (L : ℝ) := by exact_mod_cast hL_ge
      have hc2 : ((1 : ℝ) / 4) ^ k ≤ c ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hlb 2
        rwa [← pow_mul, mul_comm k 2, pow_mul, show ((1 : ℝ) / 2) ^ 2 = (1 : ℝ) / 4 by norm_num]
          at hsq
      calc
        (1000 : ℝ) = ((1 : ℝ) / 4) ^ k * (1000 * (4 : ℝ) ^ k) := by
          rw [mul_left_comm, ← mul_pow]; norm_num
        _ ≤ c ^ 2 * (L : ℝ) := mul_le_mul hc2 hLR (by positivity) (by positivity)
    have hm : 2 * (L / 2) + 1 = L := two_mul_div_two_add_one_rothTower k
    have hmR : 2 * ((L / 2 : ℕ) : ℝ) + 1 = (L : ℝ) := by exact_mod_cast hm
    rw [rothTower_succ]
    change (rothNumberNat (L ^ 4) : ℝ) ≤ (c - c ^ 2 / 60) * ((L ^ 4 : ℕ) : ℝ)
    refine rothNumberNat_le_of_fourier_step (c := c) (ε := c ^ 2 / 60) (m := L / 2)
      (M := L ^ 2) (N := L ^ 4) (by positivity) (by nlinarith) (by nlinarith)
      (Nat.one_le_pow 4 L (by omega)) ?_ ?_
    · rwa [hm, hmR]
    · have hm_le : 2 * ((L / 2 : ℕ) : ℝ) ≤ (L : ℝ) := by linarith
      have hLR_1000 : (1000 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_1000
      have hpi := Real.pi_lt_four
      push_cast
      rw [hmR]
      have hmid_term : 2 * Real.pi * ((L / 2 : ℕ) : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ 2 ≤
          4 * (L : ℝ) ^ 3 := by
        have hdiv : 2 * Real.pi * ((L / 2 : ℕ) : ℝ) * (L : ℝ) ^ 4 / (L : ℝ) ^ 2 =
            (Real.pi * (2 * ((L / 2 : ℕ) : ℝ))) * (L : ℝ) ^ 2 := by
          field_simp [show (L : ℝ) ≠ 0 by linarith]
        rw [hdiv]
        calc
          (Real.pi * (2 * ((L / 2 : ℕ) : ℝ))) * (L : ℝ) ^ 2
            ≤ (4 * (L : ℝ)) * (L : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hpi.le hm_le (by positivity) (by norm_num)) (sq_nonneg _)
          _ = 4 * (L : ℝ) ^ 3 := by ring
      have h59_lin : 59 / 60 * c ≤ c - c ^ 2 / 60 := by nlinarith
      have h59 : (59 / 60 * c) ^ 2 ≤ (c - c ^ 2 / 60) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h59_lin 2
      have h215_aux : (2 / 15 : ℝ) * c ^ 2 ≤ (59 / 60 * c) ^ 2 / 6 := by
        nlinarith [sq_nonneg c]
      have h215 : (2 / 15 : ℝ) * c ^ 2 ≤ (c - c ^ 2 / 60) ^ 2 / 6 := by linarith
      have hrhs_lb : (2 / 15 : ℝ) * c ^ 2 * (L : ℝ) ^ 4 - 1 / 3 ≤
          ((c - c ^ 2 / 60) ^ 2 * (L : ℝ) ^ 4 - 2) / 6 := by
        have hmul := mul_le_mul_of_nonneg_right h215 (pow_nonneg (by linarith : (0 : ℝ) ≤ L) 4)
        linarith
      have hgap : 6 * (L : ℝ) ^ 3 + 1 ≤ (1 / 10 : ℝ) * c ^ 2 * (L : ℝ) ^ 4 := by
        have h1 : (100 : ℝ) * (L : ℝ) ^ 3 ≤ (1 / 10 : ℝ) * c ^ 2 * (L : ℝ) ^ 4 := by
          have hmul := mul_le_mul_of_nonneg_right hc2L (pow_nonneg (by linarith : (0 : ℝ) ≤ L) 3)
          linarith [show (c ^ 2 * (L : ℝ)) * (L : ℝ) ^ 3 = c ^ 2 * (L : ℝ) ^ 4 by ring]
        nlinarith
      linarith [show 2 * (L : ℝ) ^ 2 * (L : ℝ) = 2 * (L : ℝ) ^ 3 by ring]

private lemma rothNumberNat_mul_le (q L : ℕ) :
    rothNumberNat (q * L) ≤ q * rothNumberNat L := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact (rothNumberNat_add_le (q * L) L).trans (Nat.add_le_add_right ih _)

/-- **Roth's Quantitative Theorem** (Roth, 1953): there exist a constant `C > 0` and a threshold
`N₀ ≥ 16` such that `(rothNumberNat n : ℝ) ≤ C * n / Real.log (Real.log n)` for all `n ≥ N₀`. -/
theorem roth_rothNumberNat_upper :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (rothNumberNat n : ℝ) ≤ C * (n : ℝ) / Real.log (Real.log (n : ℝ)) := by
  refine ⟨1200, by norm_num, rothTower 0, ?_, fun n hn ↦ ?_⟩
  · exact (by decide : 16 ≤ 1000 * 4 ^ 0).trans (thousand_mul_four_pow_le_rothTower 0)
  · classical
    have hex : ∃ k : ℕ, n < rothTower (k + 1) := by
      refine ⟨n, lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 4)) ?_⟩
      exact (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)).trans
        ((Nat.le_mul_of_pos_left (4 ^ (n + 1)) (by decide : 0 < 1000)).trans
          (thousand_mul_four_pow_le_rothTower (n + 1)))
    let k : ℕ := Nat.find hex
    have hlt_next : n < rothTower (k + 1) := Nat.find_spec hex
    have hle_curr : rothTower k ≤ n := by
      rcases eq_or_ne k 0 with hk0 | hkne
      · rwa [hk0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkne
        have hmin := Nat.find_min hex (hm ▸ Nat.lt_succ_self m : m < k)
        rw [hm]
        exact not_lt.mp hmin
    set L : ℕ := rothTower k
    have hL_pos : 0 < L :=
      lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.one_le_pow k 4 (by decide)))
        (thousand_mul_four_pow_le_rothTower k)
    have hdiv_pos : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL_pos).mpr (by simpa using hle_curr)
    have hn_le_mul : n ≤ (n / L + 1) * L := by
      have hmod : n % L < L := Nat.mod_lt n hL_pos
      have hdm := Nat.div_add_mod n L
      nlinarith
    have hroth_n : (rothNumberNat n : ℝ) ≤ 120 / ((k : ℝ) + 1) * (n : ℝ) := by
      have h1 : rothNumberNat n ≤ (n / L + 1) * rothNumberNat L :=
        (rothNumberNat.mono hn_le_mul).trans (rothNumberNat_mul_le (n / L + 1) L)
      have h2 : n / L + 1 ≤ 2 * (n / L) := by omega
      have h3 : (rothNumberNat n : ℝ) ≤ 2 * ((n / L : ℕ) : ℝ) * (rothNumberNat L : ℝ) := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_right _ h2)
      have h4 := rothNumberNat_rothTower_le k
      have hdivL : ((n / L : ℕ) : ℝ) * (L : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n L
      have hc_pos : 0 ≤ rothDens k := (le_of_lt (by positivity)).trans (rothDens_bounds k).1
      have h5 : (rothNumberNat n : ℝ) ≤ 2 * rothDens k * (n : ℝ) := by
        calc
          (rothNumberNat n : ℝ) ≤ 2 * ((n / L : ℕ) : ℝ) * (rothDens k * (L : ℝ)) :=
            h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
          _ = 2 * rothDens k * (((n / L : ℕ) : ℝ) * (L : ℝ)) := by ring
          _ ≤ 2 * rothDens k * (n : ℝ) := mul_le_mul_of_nonneg_left hdivL (by positivity)
      exact h5.trans (by
        have hd := rothDens_le_div k
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have h2d : 2 * rothDens k ≤ 120 / ((k : ℝ) + 1) := by
          rw [show (120 : ℝ) / ((k : ℝ) + 1) = 2 * (60 / ((k : ℝ) + 1)) by ring]
          exact mul_le_mul_of_nonneg_left hd (by norm_num)
        exact mul_le_mul_of_nonneg_right h2d hn0)
    have hn_1000 : (1000 : ℝ) ≤ (n : ℝ) := by
      have h0 : 1000 ≤ rothTower 0 := thousand_mul_four_pow_le_rothTower 0
      exact_mod_cast h0.trans hn
    have hexp1_lt3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp2_lt_n : Real.exp 2 < (n : ℝ) := by
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hlog_gt2 : 2 < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp2_lt_n
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
    have hlog3_lt2 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      linarith
    have hlog4_lt2 : Real.log 4 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have hloglog_le : Real.log (Real.log (n : ℝ)) ≤ 10 * ((k : ℝ) + 1) := by
      have hn_le_tower : (n : ℝ) ≤ ((3 : ℝ) ^ (100 * 4 ^ (k + 1))) := by
        exact_mod_cast hlt_next.le
      have hlog_n : Real.log (n : ℝ) ≤ (100 * 4 ^ (k + 1) : ℕ) * Real.log 3 := by
        exact (Real.log_le_log (by positivity) hn_le_tower).trans_eq (Real.log_pow 3 _)
      have hpow_le : ((100 * 4 ^ (k + 1) : ℕ) : ℝ) * Real.log 3 ≤ (4 : ℝ) ^ (5 * (k + 1)) := by
        have hk5 : k + 5 ≤ 5 * (k + 1) := by omega
        have h4pow : (4 : ℝ) ^ (k + 5) ≤ (4 : ℝ) ^ (5 * (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) hk5
        have h200 : ((100 * 4 ^ (k + 1) : ℕ) : ℝ) * Real.log 3 ≤ (4 : ℝ) ^ (k + 5) := by
          have hcast : ((100 * 4 ^ (k + 1) : ℕ) : ℝ) = 100 * (4 : ℝ) ^ (k + 1) := by
            rw [Nat.cast_mul, Nat.cast_pow]; norm_num
          have hsplit4 : (4 : ℝ) ^ (k + 5) = 256 * (4 : ℝ) ^ (k + 1) := by
            rw [show k + 5 = 4 + (k + 1) by omega, pow_add]; norm_num
          rw [hcast, hsplit4]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)]
        exact h200.trans h4pow
      have hloglog1 : Real.log (Real.log (n : ℝ)) ≤ Real.log ((4 : ℝ) ^ (5 * (k + 1))) :=
        Real.log_le_log (by linarith) (hlog_n.trans hpow_le)
      rw [Real.log_pow] at hloglog1
      push_cast at hloglog1
      nlinarith
    rw [le_div_iff₀ hloglog_pos]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc
      (rothNumberNat n : ℝ) * Real.log (Real.log (n : ℝ))
        ≤ (120 / ((k : ℝ) + 1) * (n : ℝ)) * (10 * ((k : ℝ) + 1)) :=
          mul_le_mul hroth_n hloglog_le hloglog_pos.le (by positivity)
      _ = 1200 * (n : ℝ) := by field_simp [hk_pos.ne']; ring

end Nat

end RothBounds

end

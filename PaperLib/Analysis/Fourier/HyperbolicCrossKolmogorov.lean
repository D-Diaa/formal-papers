module

public import PaperLib.Analysis.Fourier.HyperbolicCrossLower

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank
import PaperLib.Analysis.Fourier.FejerDyadicAtoms

/-!
# Kolmogorov $L_2$ Width Lower Bounds for Periodic Nikol'skii–Besov Spaces

This module proves the $2 \le p < \infty$ and $1 < p < 2$ regimes of the sharp Kolmogorov
$L_2(\mathbb{T}^d)$ width lower bound on periodic Nikol'skii–Besov spaces
$\mathbf{H}^r_p(\mathbb{T}^d)$ under standard Lean axioms using shifted Fejér kernel dyadic
atoms and Rademacher averaging.

## Main results

* `PaperLib.Fourier.nikolskiiBesovBall_kolmogorov_l2_lower_of_two_le`: sharp Kolmogorov $L_2$
  width lower bound on $\mathbf{H}^r_p(\mathbb{T}^d)$ for $2 \le p < \infty$ and $r > 1 / 2$.
* `PaperLib.Fourier.nikolskiiBesovBall_kolmogorov_l2_lower_of_lt_two`: sharp Kolmogorov $L_2$
  width lower bound on $\mathbf{H}^r_p(\mathbb{T}^d)$ for $1 < p < 2$ and $r > 1 / p$.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018, Theorem 4.3.1,
  `doi:10.1007/978-3-319-92240-9`.
-/

public section

noncomputable section

open MeasureTheory Filter Set PaperLib.Approximation
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.Fourier

private lemma lp_coeFn_finset_sum {D ι : Type*} [MeasurableSpace D] {p : ℝ≥0∞} {μ : Measure D}
    (s : Finset ι) (f : ι → Lp ℂ p μ) :
    ((∑ i ∈ s, f i : Lp ℂ p μ) : D → ℂ) =ᵐ[μ] fun t ↦ ∑ i ∈ s, (f i : D → ℂ) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p μ] with t ht
    simpa using ht
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma rademacher_sum_norm_sq {α : Type*} [Fintype α] [DecidableEq α] (a : α → ℂ) :
    (∑ σ : α → Bool, ‖∑ x : α, (if σ x then (1 : ℂ) else -1) * a x‖ ^ 2) =
      (Fintype.card (α → Bool) : ℝ) * ∑ x : α, ‖a x‖ ^ 2 := by
  let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  have hpair : ∀ x₁ x₂ : α,
      (∑ σ : α → Bool, conj (sgn (σ x₁)) * sgn (σ x₂)) =
        if x₁ = x₂ then (Fintype.card (α → Bool) : ℂ) else 0 := by
    intro x₁ x₂
    by_cases hxx : x₁ = x₂
    · subst hxx
      have h1 : ∀ σ : α → Bool, conj (sgn (σ x₁)) * sgn (σ x₁) = 1 := fun σ ↦ by
        cases σ x₁ <;> simp [sgn]
      simp [h1]
    · let flip : (α → Bool) ≃ (α → Bool) :=
        { toFun := fun σ x ↦ if x = x₂ then !(σ x) else σ x
          invFun := fun σ x ↦ if x = x₂ then !(σ x) else σ x
          left_inv := fun σ ↦ by ext x; by_cases h : x = x₂ <;> simp [h]
          right_inv := fun σ ↦ by ext x; by_cases h : x = x₂ <;> simp [h] }
      have hneg_sum : (∑ σ : α → Bool, conj (sgn (σ x₁)) * sgn (σ x₂)) =
          -(∑ σ : α → Bool, conj (sgn (σ x₁)) * sgn (σ x₂)) := by
        conv_lhs => rw [← Equiv.sum_comp flip]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hx₁_flip : flip σ x₁ = σ x₁ := by
          change (if x₁ = x₂ then !(σ x₁) else σ x₁) = σ x₁; simp [hxx]
        have hx₂_flip : sgn (flip σ x₂) = -sgn (σ x₂) := by
          change sgn (if x₂ = x₂ then !(σ x₂) else σ x₂) = -sgn (σ x₂)
          simp only [↓reduceIte]; cases σ x₂ <;> simp [sgn]
        rw [hx₁_flip, hx₂_flip, mul_neg]
      simp only [hxx, ↓reduceIte]
      linear_combination (1 / 2 : ℂ) * hneg_sum
  have hcomplex : ((∑ σ : α → Bool, ‖∑ x : α, sgn (σ x) * a x‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card (α → Bool) : ℝ) * ∑ x : α, ‖a x‖ ^ 2 : ℝ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
    have hnorm_c : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = conj z * z := fun z ↦ (RCLike.conj_mul z).symm
    simp_rw [hnorm_c, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x₁; rw [Finset.sum_comm]
    have hreord : (∑ x₁ : α, ∑ x₂ : α, ∑ σ : α → Bool,
        conj (sgn (σ x₁) * a x₁) * (sgn (σ x₂) * a x₂)) =
        ∑ x₁ : α, ∑ x₂ : α,
          (∑ σ : α → Bool, conj (sgn (σ x₁)) * sgn (σ x₂)) * (conj (a x₁) * a x₂) := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ ↦ by simp only [map_mul]; ring
    rw [hreord]
    simp_rw [hpair, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Complex.ofReal_injective hcomplex

private lemma pyth_subspace_dist_sq {d : ℕ}
    (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V]
    (u g : Lp ℂ 2 (torusHaarMeasure d)) (hgV : g ∈ V) :
    ‖u‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪((stdOrthonormalBasis ℂ V) i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ‖ ^ 2 ≤
      ‖u - g‖ ^ 2 := by
  let bV := stdOrthonormalBasis ℂ V
  have horth_bV : Orthonormal ℂ fun i : Fin (Module.finrank ℂ V) ↦
      (bV i : Lp ℂ 2 (torusHaarMeasure d)) :=
    bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let P_u := ∑ i : Fin (Module.finrank ℂ V),
    ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ • (bV i : Lp ℂ 2 (torusHaarMeasure d))
  have hnorm_P : ‖P_u‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ‖ ^ 2 := by
    have h := congrArg RCLike.re (horth_bV.inner_sum
      (fun i ↦ ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ)
      (fun i ↦ ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ) Finset.univ)
    rw [inner_self_eq_norm_sq, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.conj_mul]; simp [sq])
  have horth_rem : ∀ w ∈ V, ⟪u - P_u, w⟫_ℂ = 0 := by
    intro w hwV
    have hw_exp : w = ∑ i : Fin (Module.finrank ℂ V),
        ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), w⟫_ℂ • (bV i : Lp ℂ 2 (torusHaarMeasure d)) := by
      have hval := congrArg V.subtype (bV.sum_repr ⟨w, hwV⟩).symm
      rw [map_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Submodule.subtype_apply, Submodule.coe_smul_of_tower, bV.repr_apply_apply,
        Submodule.coe_inner]
    rw [hw_exp, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right, inner_sub_left, sum_inner]
    have hsum_i : ∑ j : Fin (Module.finrank ℂ V),
        ⟪⟪(bV j : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ • (bV j : Lp ℂ 2 (torusHaarMeasure d)),
          (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ =
        ⟪u, (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ := by
      have hterm : ∀ j : Fin (Module.finrank ℂ V),
          ⟪⟪(bV j : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ • (bV j : Lp ℂ 2 (torusHaarMeasure d)),
            (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ =
            if j = i then ⟪u, (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ else 0 := fun j ↦ by
        rw [inner_smul_left, orthonormal_iff_ite.mp horth_bV j i]
        split_ifs with hji
        · subst hji; simp [inner_conj_symm]
        · simp
      simp_rw [hterm]; simp
    rw [hsum_i, sub_self, mul_zero]
  have hP_mem : P_u ∈ V := Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (bV i).2
  have hp1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (u - P_u) P_u (horth_rem P_u hP_mem)
  rw [sub_add_cancel] at hp1
  have hp2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (u - P_u) (P_u - g) (horth_rem (P_u - g) (V.sub_mem hP_mem hgV))
  rw [sub_add_sub_cancel] at hp2
  linarith [sq_nonneg ‖P_u - g‖, hnorm_P]

private lemma norm_sq_sum_orthogonal {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (F : Finset ι) (u : ι → H) (horth : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ⟪u i, u j⟫_ℂ = 0) :
    ‖∑ i ∈ F, u i‖ ^ 2 = ∑ i ∈ F, ‖u i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, map_sum, Finset.sum_eq_single i]
  · exact inner_self_eq_norm_sq (𝕜 := ℂ) (u i)
  · intro j hj hji; rw [horth i hi j hj hji.symm, map_zero]
  · intro hnot; exact absurd hi hnot

private lemma sum_pi_eval_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (i₀ : ι) (f : α i₀ → ℝ) :
    (Fintype.card (α i₀) : ℝ) * (∑ x : ∀ i, α i, f (x i₀)) =
      (Fintype.card (∀ i, α i) : ℝ) * ∑ a : α i₀, f a := by
  let e : (∀ i, α i) ≃ α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1) := Equiv.piSplitAt i₀ α
  have hsum : ∑ x : ∀ i, α i, f (x i₀) =
      (Fintype.card (∀ j : {j : ι // j ≠ i₀}, α j.1) : ℝ) * ∑ a : α i₀, f a := by
    rw [← Equiv.sum_comp e.symm]
    have hev : ∀ p : α i₀ × (∀ j : {j : ι // j ≠ i₀}, α j.1), e.symm p i₀ = p.1 := fun p ↦ by
      simp [e]
    simp_rw [hev, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hcard : Fintype.card (∀ i, α i) =
      Fintype.card (α i₀) * Fintype.card (∀ j : {j : ι // j ≠ i₀}, α j.1) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [hsum, hcard, Nat.cast_mul]; ring

/-- Shell parameter scaling helper: given `K ≥ 1`, `β > 0`, `m ≥ 2`, and the minimal shell `L` with
`K * m ≤ (freqShell d L).card`, converts `(2 ^ (-2 * β * L)) * (profileShell d L).card` into the
asymptotic lower bound `m ^ (-2 * β) * (log_2 m) ^ ((2 * β + 1) * (d - 1))`. -/
private lemma freqShell_scaling_lower {d K m L : ℕ} (hd : 0 < d) (hK : 2 ≤ K) (hm : 2 ≤ m)
    (hL_pos : 1 ≤ L) (hL_ge : K * m ≤ (freqShell d L).card)
    (hL_prev : (freqShell d (L - 1)).card < K * m) {β : ℝ} (hβ : 0 < β) :
    (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
        ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
        (((d : ℝ)⁻¹) ^ ((2 * β + 1) * (d - 1 : ℕ))) *
        ((m : ℝ) ^ (-β) * (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))) ^ 2 ≤
      (2 : ℝ) ^ (-2 * β * (L : ℝ)) * ((profileShell d L).card : ℝ) := by
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  have hL1_ge_log : Real.logb 2 (m : ℝ) / (d : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    have hcard_le : (freqShell d L).card ≤ 2 ^ (d * (L + 1)) := by
      rw [card_freqShell]
      have h1 : L + 1 ≤ 2 ^ (L + 1) := Nat.lt_two_pow_self.le
      have h2 := (card_profileShell_le hd L).trans (Nat.pow_le_pow_left h1 _)
      calc
        (profileShell d L).card * 2 ^ L ≤ (2 ^ (L + 1)) ^ (d - 1) * 2 ^ (L + 1) :=
          Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 2 ^ (d * (L + 1)) := by
          rw [← pow_mul, ← pow_add]; congr 1
          have : (L + 1) * (d - 1) + (L + 1) = (L + 1) * ((d - 1) + 1) := by ring
          rw [this, Nat.sub_add_cancel hd, mul_comm]
    have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ (d * (L + 1)) := by
      have : m ≤ K * m := Nat.le_mul_of_pos_left m (by omega)
      exact_mod_cast (this.trans (hL_ge.trans hcard_le))
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hm_le_pow
    rw [← Real.rpow_natCast 2, Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; push_cast at hlog ⊢; linarith
  let q_div : ℕ := (L - 1) / d + 1
  have hL1_le_q : L + 1 ≤ (d + 1) * q_div := by
    have h1 : L ≤ d * q_div := by
      have := Nat.lt_mul_div_succ (L - 1) hd
      dsimp only [q_div]; omega
    calc
      L + 1 ≤ d * q_div + q_div := Nat.add_le_add h1 (Nat.le_add_left 1 _)
      _ = (d + 1) * q_div := by ring
  have hbox_le_m : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L ≤
      2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) := by
    have hprev_lo : q_div ^ (d - 1) * 2 ^ (L - 1) ≤ (freqShell d (L - 1)).card := by
      rw [card_freqShell]; exact Nat.mul_le_mul_right _ (le_card_profileShell hd (L - 1))
    have hnat : (L + 1) ^ (d - 1) * 2 ^ L ≤ 2 * K * (d + 1) ^ (d - 1) * m := by
      have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * q_div ^ (d - 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL1_le_q _
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      calc
        (L + 1) ^ (d - 1) * 2 ^ L
            ≤ ((d + 1) ^ (d - 1) * q_div ^ (d - 1)) * (2 * 2 ^ (L - 1)) := by
          rw [h2L]; exact Nat.mul_le_mul hpow_le le_rfl
        _ = 2 * (d + 1) ^ (d - 1) * (q_div ^ (d - 1) * 2 ^ (L - 1)) := by ring
        _ ≤ 2 * (d + 1) ^ (d - 1) * (K * m) := Nat.mul_le_mul_left _ (hprev_lo.trans hL_prev.le)
        _ = 2 * K * (d + 1) ^ (d - 1) * m := by ring
    exact_mod_cast hnat
  have hprof_ge : (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤
      ((profileShell d L).card : ℝ) := by
    have hnat : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * (profileShell d L).card := by
      have hq_le : (L - 1) / d ≤ L / d := Nat.div_le_div_right (by omega)
      have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * (L / d + 1) ^ (d - 1) := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (hL1_le_q.trans (Nat.mul_le_mul_left _ (by omega))) _
      exact hpow_le.trans (Nat.mul_le_mul_left _ (le_card_profileShell hd L))
    rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  have h2negL : (2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ *
      ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have hinv := inv_anti₀ (mul_pos (by positivity) (by positivity)) hbox_le_m
    calc
      (2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)
          = (2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ))⁻¹ *
              ((L + 1 : ℕ) : ℝ) ^ (d - 1) := by field_simp
      _ ≤ (((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = ((2 : ℝ) ^ L)⁻¹ := by field_simp
  have hr1 := Real.rpow_le_rpow (by positivity) h2negL (by positivity : 0 ≤ 2 * β)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul (by positivity),
    ← Real.rpow_natCast ((L + 1 : ℕ) : ℝ), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul two_pos.le] at hr1
  have hr2 := Real.rpow_le_rpow (by positivity) hL1_ge_log
    (by positivity : 0 ≤ (2 * β + 1) * (d - 1 : ℕ))
  rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity)] at hr2
  have hcomb_L : ((L + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) * (2 * β)) *
      ((L + 1 : ℕ) : ℝ) ^ (d - 1) =
      ((L + 1 : ℕ) : ℝ) ^ ((2 * β + 1) * (d - 1 : ℕ)) := by
    rw [← Real.rpow_natCast ((L + 1 : ℕ) : ℝ) (d - 1), ← Real.rpow_add (by positivity)]
    congr 1; ring
  have hpow_m : ((m : ℝ) ^ (-β) * (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))) ^ 2 =
      (m : ℝ) ^ (-1 * (2 * β)) * (Real.logb 2 (m : ℝ)) ^ ((2 * β + 1) * (d - 1 : ℕ)) := by
    rw [mul_pow, ← Real.rpow_two ((m : ℝ) ^ (-β)), ← Real.rpow_mul (by positivity),
      ← Real.rpow_two ((Real.logb 2 (m : ℝ)) ^ _), ← Real.rpow_mul hlog_pos.le]
    congr 2 <;> ring
  rw [hpow_m]
  calc
    (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
        ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
        (((d : ℝ)⁻¹) ^ ((2 * β + 1) * (d - 1 : ℕ))) *
        ((m : ℝ) ^ (-1 * (2 * β)) * (Real.logb 2 (m : ℝ)) ^ ((2 * β + 1) * (d - 1 : ℕ)))
        = (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
            (((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
              (m : ℝ) ^ (-1 * (2 * β)) *
              ((((d : ℝ)⁻¹) ^ ((2 * β + 1) * (d - 1 : ℕ))) *
                (Real.logb 2 (m : ℝ)) ^ ((2 * β + 1) * (d - 1 : ℕ)))) := by ring
    _ ≤ (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
          (((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
            (m : ℝ) ^ (-1 * (2 * β)) *
            ((L + 1 : ℕ) : ℝ) ^ ((2 * β + 1) * (d - 1 : ℕ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 (by positivity)) (by positivity)
    _ = (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
          ((((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
            (m : ℝ) ^ (-1 * (2 * β)) * ((L + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) * (2 * β))) *
            ((L + 1 : ℕ) : ℝ) ^ (d - 1)) := by rw [← hcomb_L]; ring
    _ ≤ (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
          ((2 : ℝ) ^ (-(L : ℝ) * (2 * β)) * ((L + 1 : ℕ) : ℝ) ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr1 (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-2 * β * (L : ℝ)) *
          ((((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)) := by
      rw [show -(L : ℝ) * (2 * β) = -2 * β * (L : ℝ) by ring]; ring
    _ ≤ (2 : ℝ) ^ (-2 * β * (L : ℝ)) * ((profileShell d L).card : ℝ) :=
      mul_le_mul_of_nonneg_left hprof_ge (by positivity)


/-- Sharp Kolmogorov $L_2(\mathbb{T}^d)$ width lower bound for $\mathbf{H}^r_p(\mathbb{T}^d)$
in the regime $2 \le p < \infty$, $r > 1 / 2$. -/
theorem nikolskiiBesovBall_kolmogorov_l2_lower_of_two_le
    {d : ℕ} (hd : 0 < d) {r p : ℝ} (hp2 : 2 ≤ p) (hr : max (1 / 2) (1 / p) < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ), 2 ≤ m →
        ∀ (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V],
          Module.finrank ℂ V ≤ m →
          ∃ (f : UnitAddTorus (Fin d) → ℂ), f ∈ nikolskiiBesovBall d r p ∧
            ∀ g ∈ V,
              ENNReal.ofReal
                (c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
                  (Real.logb 2 (m : ℝ)) ^
                    ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ)))) ≤
                eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2
                  (torusHaarMeasure d) := by
  classical
  set μ := torusHaarMeasure d
  set sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  -- Regime `2 ≤ p`: Rademacher average of full shifted Fejér sums across `profileShell d L`
  have hmax0 : max (0 : ℝ) (1 / p - 1 / 2) = 0 := by
    refine max_eq_left ?_
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp2
    linarith
  simp only [hmax0, sub_zero]
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hr.le)
  let K : ℕ := 2 * 8 ^ d
  have hK2 : 2 ≤ K := by
    have : 1 ≤ 8 ^ d := Nat.one_le_pow _ _ (by decide)
    dsimp only [K]; omega
  let Csq : ℝ := ((2 : ℝ) ^ (d + 1))⁻¹ *
    (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
    ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * r)) *
    (((d : ℝ)⁻¹) ^ ((2 * r + 1) * (d - 1 : ℕ)))
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun m hm V _instFD hV_dim ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  have hex_sh : ∃ L : ℕ, K * m ≤ (freqShell d L).card := by
    refine ⟨K * m, ?_⟩
    rw [card_freqShell]
    have hp1 : 1 ≤ (profileShell d (K * m)).card :=
      (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (le_card_profileShell hd (K * m))
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hp1)
  let L := Nat.find hex_sh
  have hL_ge : K * m ≤ (freqShell d L).card := Nat.find_spec hex_sh
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, card_freqShell] at hL_ge
    have hp0 : (profileShell d 0).card ≤ 1 := by simpa using card_profileShell_le hd 0
    simp only [pow_zero, mul_one] at hL_ge
    have h4 : 4 ≤ K * m := by nlinarith
    omega
  have hL_prev : (freqShell d (L - 1)).card < K * m :=
    not_le.mp (Nat.find_min hex_sh (Nat.sub_lt hL_pos zero_lt_one))
  let P := {s : Fin d → ℕ // s ∈ profileShell d L}
  let ι := Σ s : P, FejerGrid s.1
  let bV := stdOrthonormalBasis ℂ V
  have horth_bV : Orthonormal ℂ fun i : Fin (Module.finrank ℂ V) ↦ (bV i : Lp ℂ 2 μ) :=
    bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let u_of (σ : ι → Bool) : Lp ℂ 2 μ :=
    ∑ x : ι, sgn (σ x) • fejerDyadicAtomLp x.1.1 x.2
  -- Every `σ` has `‖u_of σ‖ ^ 2 ≥ (profileShell d L).card / 2 ^ d`
  have hnorm_u : ∀ σ : ι → Bool,
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d) ≤ ‖u_of σ‖ ^ 2 := fun σ ↦ by
    have hdecomp : u_of σ =
        ∑ s : P, ∑ ν : FejerGrid s.1, sgn (σ ⟨s, ν⟩) • fejerDyadicAtomLp s.1 ν := by
      simpa only [u_of] using
        Fintype.sum_sigma (fun x : ι ↦ sgn (σ x) • fejerDyadicAtomLp x.1.1 x.2)
    rw [hdecomp, norm_sq_sum_orthogonal]
    · have hterm : ∀ s : P, ((2 : ℝ) ^ d)⁻¹ ≤
          ‖∑ ν : FejerGrid s.1, sgn (σ ⟨s, ν⟩) • fejerDyadicAtomLp s.1 ν‖ ^ 2 := fun s ↦ by
        have h := (norm_sq_sum_fejerDyadicAtomLp_bounds s.1 (fun ν ↦ sgn (σ ⟨s, ν⟩))).1
        have hsum1 : ∑ ν : FejerGrid s.1, ‖sgn (σ ⟨s, ν⟩)‖ ^ 2 =
            (Fintype.card (FejerGrid s.1) : ℝ) := by
          have h1 : ∀ ν : FejerGrid s.1, ‖sgn (σ ⟨s, ν⟩)‖ ^ 2 = 1 := fun ν ↦ by
            cases σ ⟨s, ν⟩ <;> simp [sgn]
          simp [h1]
        rw [hsum1] at h
        have hcp : (0 : ℝ) < (Fintype.card (FejerGrid s.1) : ℝ) :=
          Nat.cast_pos.mpr (card_fejerGrid_pos s.1)
        refine le_trans ?_ h
        field_simp [hcp.ne']
        exact le_rfl
      calc
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d)
            = ∑ _ : P, ((2 : ℝ) ^ d)⁻¹ := by
              simp [P, div_eq_mul_inv]
        _ ≤ ∑ s : P, ‖∑ ν : FejerGrid s.1, sgn (σ ⟨s, ν⟩) • fejerDyadicAtomLp s.1 ν‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hterm s
    · intro s₁ _ s₂ _ hne
      rw [sum_inner]
      refine Finset.sum_eq_zero fun ν₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun ν₂ _ ↦ ?_
      rw [inner_smul_left, inner_smul_right,
        inner_fejerDyadicAtomLp_eq_zero_of_ne (Subtype.coe_ne_coe.mpr hne) ν₁ ν₂,
        mul_zero, mul_zero]
  -- Average projection energy over `σ : ι → Bool`
  have havg_proj : ∑ σ : ι → Bool, ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪(bV i : Lp ℂ 2 μ), u_of σ⟫_ℂ‖ ^ 2 ≤
      (Fintype.card (ι → Bool) : ℝ) * (((4 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L)) := by
    rw [Finset.sum_comm]
    have hi_le : ∀ i : Fin (Module.finrank ℂ V),
        ∑ σ : ι → Bool, ‖⟪(bV i : Lp ℂ 2 μ), u_of σ⟫_ℂ‖ ^ 2 ≤
          (Fintype.card (ι → Bool) : ℝ) * ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) := fun i ↦ by
      have hexp : ∀ σ : ι → Bool,
          ⟪(bV i : Lp ℂ 2 μ), u_of σ⟫_ℂ =
            ∑ x : ι, sgn (σ x) * ⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp x.1.1 x.2⟫_ℂ := fun σ ↦ by
        simp [u_of, inner_sum, inner_smul_right]
      simp_rw [hexp]
      rw [rademacher_sum_norm_sq]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [Fintype.sum_sigma]
      have hblock : ∀ s : P,
          ∑ ν : FejerGrid s.1, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 ν⟫_ℂ‖ ^ 2 ≤
            ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) *
              ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := fun s ↦ by
        refine (sum_norm_inner_fejerDyadicAtomLp_sq_le s.1 (bV i : Lp ℂ 2 μ)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hcard_ge : (2 : ℝ) ^ L ≤ (4 : ℝ) ^ d * (Fintype.card (FejerGrid s.1) : ℝ) := by
          have hsL := (mem_profileShell_iff s.1).mp s.2
          have := two_pow_le_four_pow_mul_card_fejerGrid s.1
          rw [hsL] at this
          exact_mod_cast this
        have hcp : (0 : ℝ) < (Fintype.card (FejerGrid s.1) : ℝ) :=
          Nat.cast_pos.mpr (card_fejerGrid_pos s.1)
        rw [inv_eq_one_div, div_le_div_iff₀ hcp (by positivity)]
        linarith
      calc
        ∑ s : P, ∑ ν : FejerGrid s.1, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 ν⟫_ℂ‖ ^ 2
            ≤ ∑ s : P, ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) *
                ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                  (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ hblock s
        _ = ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) *
              ∑ k ∈ freqShell d L, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := by
          rw [← Finset.mul_sum, sum_freqShell]
          congr 1
          exact (Finset.sum_attach (profileShell d L) fun s ↦
            ∑ k ∈ dyadicFreqBlock s, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
              (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2)
        _ ≤ ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hb := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).sum_inner_products_le
            (s := freqShell d L) (bV i : Lp ℂ 2 μ)
          rwa [horth_bV.1 i, one_pow] at hb
        _ = (4 : ℝ) ^ d / ((2 : ℝ) ^ L) := mul_one _
    calc
      ∑ i : Fin (Module.finrank ℂ V), ∑ σ : ι → Bool, ‖⟪(bV i : Lp ℂ 2 μ), u_of σ⟫_ℂ‖ ^ 2
          ≤ ∑ _ : Fin (Module.finrank ℂ V),
              (Fintype.card (ι → Bool) : ℝ) * ((4 : ℝ) ^ d / ((2 : ℝ) ^ L)) :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (Module.finrank ℂ V : ℝ) *
            ((Fintype.card (ι → Bool) : ℝ) * ((4 : ℝ) ^ d / ((2 : ℝ) ^ L))) := by simp
      _ ≤ (m : ℝ) * ((Fintype.card (ι → Bool) : ℝ) * ((4 : ℝ) ^ d / ((2 : ℝ) ^ L))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hV_dim) (by positivity)
      _ = (Fintype.card (ι → Bool) : ℝ) * (((4 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L)) := by ring
  -- Pick `σ₀` with `‖u_of σ₀‖^2 - ∑ i, |⟪bV i, u_of σ₀⟫|^2 ≥ |profileShell d L| / 2^(d + 1)`
  have hhalf_gap : ((4 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L) ≤
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1)) := by
    have hKm : (2 : ℝ) * ((8 : ℝ) ^ d) * (m : ℝ) ≤
        ((profileShell d L).card : ℝ) * ((2 : ℝ) ^ L) := by
      rw [card_freqShell] at hL_ge
      exact_mod_cast hL_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (4 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) = 2 * (8 : ℝ) ^ d := by
      rw [pow_succ, show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]; ring
    nlinarith
  have hex_σ : ∃ σ₀ : ι → Bool,
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1)) ≤
        ‖u_of σ₀‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V), ‖⟪(bV i : Lp ℂ 2 μ), u_of σ₀⟫_ℂ‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hcard_pos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by positivity
    have hsum_lt : ∑ σ : ι → Bool,
        (‖u_of σ‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V), ‖⟪(bV i : Lp ℂ 2 μ), u_of σ⟫_ℂ‖ ^ 2) <
        (Fintype.card (ι → Bool) : ℝ) * (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1))) := by
      have h1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι → Bool))
        (fun σ _ ↦ hall σ)
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    rw [Finset.sum_sub_distrib] at hsum_lt
    have hsum_norm : (Fintype.card (ι → Bool) : ℝ) *
        (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d)) ≤ ∑ σ : ι → Bool, ‖u_of σ‖ ^ 2 := by
      calc
        (Fintype.card (ι → Bool) : ℝ) * (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d))
            = ∑ _ : ι → Bool, ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d) := by simp
        _ ≤ ∑ σ : ι → Bool, ‖u_of σ‖ ^ 2 := Finset.sum_le_sum fun σ _ ↦ hnorm_u σ
    have hdiff_eq : ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d) -
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1)) =
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1)) := by
      rw [pow_succ]; ring
    nlinarith
  obtain ⟨σ₀, hσ₀⟩ := hex_σ
  let α : ℝ := (2 : ℝ) ^ (-r * (L : ℝ))
  have hα_pos : 0 < α := by positivity
  let f : UnitAddTorus (Fin d) → ℂ := fun x ↦
    (α : ℂ) * ∑ s : P, ∑ ν : FejerGrid s.1, sgn (σ₀ ⟨s, ν⟩) * fejerDyadicAtom s.1 ν x
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_mem : f ∈ nikolskiiBesovBall d r p := by
    refine ⟨hf_cont, fun s ↦ ?_⟩
    -- Identify `dyadicBlockProj s f`
    have hproj_eq : ∀ x, dyadicBlockProj s f x =
        if hs : s ∈ profileShell d L then
          (α : ℂ) * ∑ ν : FejerGrid s, sgn (σ₀ ⟨⟨s, hs⟩, ν⟩) * fejerDyadicAtom s ν x
        else 0 := by
      have hcoeff_f : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k =
          ∑ s' : P, ∑ ν : FejerGrid s'.1,
            (α : ℂ) * sgn (σ₀ ⟨s', ν⟩) * UnitAddTorus.mFourierCoeff (fejerDyadicAtom s'.1 ν) k := by
        intro k
        have hf_eq : f = fun x ↦ ∑ s' : P, ∑ ν : FejerGrid s'.1,
            ((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) * fejerDyadicAtom s'.1 ν x := by
          ext x; dsimp only [f]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ ↦ by ring
        rw [hf_eq]
        change (∫ t, UnitAddTorus.mFourier (-k) t • (∑ s' : P, ∑ ν : FejerGrid s'.1,
            ((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) * fejerDyadicAtom s'.1 ν t) ∂μ) = _
        have hint_pair : ∀ (s' : P) (ν : FejerGrid s'.1),
            Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t •
              (((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) * fejerDyadicAtom s'.1 ν t)) μ := fun s' ν ↦ by
          have hc : Continuous (fun t ↦ UnitAddTorus.mFourier (-k) t •
              (((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) * fejerDyadicAtom s'.1 ν t)) := by fun_prop
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp_rw [Finset.smul_sum]
        rw [integral_finsetSum _ fun s' _ ↦
          integrable_finsetSum _ fun ν _ ↦ hint_pair s' ν]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [integral_finsetSum _ fun ν _ ↦ hint_pair s' ν]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hsm : (fun t ↦ UnitAddTorus.mFourier (-k) t •
            (((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) * fejerDyadicAtom s'.1 ν t)) =
            fun t ↦ ((α : ℂ) * sgn (σ₀ ⟨s', ν⟩)) •
              (UnitAddTorus.mFourier (-k) t • fejerDyadicAtom s'.1 ν t) := by
          ext t; simp only [smul_eq_mul]; ring
        rw [hsm, integral_smul, smul_eq_mul]; rfl
      intro x
      rw [dyadicBlockProj_eq_sum_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hs
      · have hterm : ∀ k ∈ dyadicFreqBlock s,
            UnitAddTorus.mFourierCoeff f k =
              (α : ℂ) * ∑ ν : FejerGrid s, sgn (σ₀ ⟨⟨s, hs⟩, ν⟩) *
                ∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ν j) (k j) := fun k hk ↦ by
          rw [hcoeff_f k, Finset.sum_eq_single ⟨s, hs⟩]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [mFourierCoeff_fejerDyadicAtom, ite_eq_left hk, mul_assoc]
          · intro s' _ hs'_ne
            refine Finset.sum_eq_zero fun ν _ ↦ ?_
            have hk_not : k ∉ dyadicFreqBlock s'.1 := by
              rw [mem_dyadicFreqBlock_iff] at hk ⊢
              intro h'; exact hs'_ne (Subtype.ext (h'.symm.trans hk))
            rw [mFourierCoeff_fejerDyadicAtom, ite_eq_right hk_not, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ (⟨s, hs⟩ : P)) hnot
        rw [Finset.sum_congr rfl fun k hk ↦ congrArg (· * UnitAddTorus.mFourier k x) (hterm k hk)]
        simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [fejerDyadicAtom_eq_sum_mFourier, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have h0 : UnitAddTorus.mFourierCoeff f k = 0 := by
          rw [hcoeff_f k]
          refine Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun ν _ ↦ ?_
          have hk_not : k ∉ dyadicFreqBlock s'.1 := by
            rw [mem_dyadicFreqBlock_iff] at hk ⊢
            intro h'; exact hs (by rw [← hk, h']; exact s'.2)
          rw [mFourierCoeff_fejerDyadicAtom, ite_eq_right hk_not, mul_zero]
        rw [h0, zero_mul]
    by_cases hs : s ∈ profileShell d L
    · have hpt_bd : ∀ x, ‖dyadicBlockProj s f x‖ ≤ α := fun x ↦ by
        rw [hproj_eq x, dite_eq_left hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        calc
          α * ‖∑ ν : FejerGrid s, sgn (σ₀ ⟨⟨s, hs⟩, ν⟩) * fejerDyadicAtom s ν x‖
              ≤ α * ∑ ν : FejerGrid s, ‖sgn (σ₀ ⟨⟨s, hs⟩, ν⟩) * fejerDyadicAtom s ν x‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα_pos.le
          _ = α * ∑ ν : FejerGrid s, ‖fejerDyadicAtom s ν x‖ := by
            congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
            rw [norm_mul]; cases σ₀ ⟨⟨s, hs⟩, ν⟩ <;> simp [sgn]
          _ = α := by rw [sum_norm_fejerDyadicAtom, mul_one]
      have hlp_le : eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal α := by
        have hc_s : Continuous (dyadicBlockProj s f) := by fun_prop
        have h := eLpNorm_le_of_ae_bound (μ := μ) (p := ENNReal.ofReal p)
          hc_s.aestronglyMeasurable (Eventually.of_forall hpt_bd)
        simpa [measure_univ] using h
      have hsL : (∑ j : Fin d, s j : ℝ) = (L : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast (mem_profileShell_iff s).mp hs
      rw [hsL]
      refine (by gcongr : _ * eLpNorm (dyadicBlockProj s f) (ENNReal.ofReal p) μ ≤
        _ * ENNReal.ofReal α).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
      have : r * (L : ℝ) + -r * (L : ℝ) = 0 := by ring
      rw [this, Real.rpow_zero, ENNReal.ofReal_one]
    · have hzero : dyadicBlockProj s f = 0 :=
      funext fun x ↦ by rw [hproj_eq x, dite_eq_right hs]; rfl
      rw [hzero, eLpNorm_zero, mul_zero]; exact zero_le_one
  refine ⟨f, hf_mem, fun g hgV ↦ ?_⟩
  -- Relate `eLpNorm (f - g) 2 μ` to `‖α • u_of σ₀ - g‖`
  have hae_u : ((u_of σ₀ : Lp ℂ 2 μ) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ]
      fun t ↦ ∑ s : P, ∑ ν : FejerGrid s.1, sgn (σ₀ ⟨s, ν⟩) * fejerDyadicAtom s.1 ν t := by
    have h1 := lp_coeFn_finset_sum Finset.univ fun x : ι ↦
      sgn (σ₀ x) • fejerDyadicAtomLp x.1.1 x.2
    have h2 : ∀ᵐ t ∂μ, ∀ x : ι,
        ((sgn (σ₀ x) • fejerDyadicAtomLp x.1.1 x.2 : Lp ℂ 2 μ) :
          UnitAddTorus (Fin d) → ℂ) t =
          sgn (σ₀ x) * fejerDyadicAtom x.1.1 x.2 t :=
      eventually_all.mpr fun x ↦ by
        filter_upwards [Lp.coeFn_smul (sgn (σ₀ x)) (fejerDyadicAtomLp x.1.1 x.2),
          coeFn_fejerDyadicAtomLp x.1.1 x.2] with t hsm hfa
        rw [hsm, Pi.smul_apply, hfa, smul_eq_mul]
    filter_upwards [h1, h2] with t ht1 ht2
    rw [ht1, Finset.sum_congr rfl fun x _ ↦ ht2 x]
    exact Fintype.sum_sigma fun x : ι ↦ sgn (σ₀ x) * fejerDyadicAtom x.1.1 x.2 t
  have hae_err : (((α : ℂ) • u_of σ₀ - g : Lp ℂ 2 μ) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ]
      fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t := by
    filter_upwards [Lp.coeFn_sub ((α : ℂ) • u_of σ₀) g, Lp.coeFn_smul (α : ℂ) (u_of σ₀),
      hae_u] with t hsb hsm hu_t
    rw [hsb, Pi.sub_apply, hsm, Pi.smul_apply, hu_t, smul_eq_mul]
  have hdist_sq : ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1)) ≤
      ‖u_of σ₀ - (α : ℂ)⁻¹ • g‖ ^ 2 :=
    hσ₀.trans (pyth_subspace_dist_sq V (u_of σ₀) ((α : ℂ)⁻¹ • g) (V.smul_mem _ hgV))
  have hnorm_scaled : ‖(α : ℂ) • u_of σ₀ - g‖ ^ 2 = α ^ 2 * ‖u_of σ₀ - (α : ℂ)⁻¹ • g‖ ^ 2 := by
    have heq : (α : ℂ) • u_of σ₀ - g = (α : ℂ) • (u_of σ₀ - (α : ℂ)⁻¹ • g) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'), one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, mul_pow]
  have hsq_le : (Real.sqrt Csq * ((m : ℝ) ^ (-r) *
      (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ)))) ^ 2 ≤
      ‖(α : ℂ) • u_of σ₀ - g‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCsq_pos.le, hnorm_scaled]
    have hsc := freqShell_scaling_lower hd hK2 hm hL_pos hL_ge hL_prev hr_pos
    have hα_sq : α ^ 2 = (2 : ℝ) ^ (-2 * r * (L : ℝ)) := by
      dsimp only [α]; rw [← Real.rpow_two, ← Real.rpow_mul two_pos.le]; congr 1; ring
    calc
      Csq * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ))) ^ 2
          = ((2 : ℝ) ^ (d + 1))⁻¹ *
              ((((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
              ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * r)) *
              (((d : ℝ)⁻¹) ^ ((2 * r + 1) * (d - 1 : ℕ))) *
              ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ))) ^ 2) := by
            dsimp only [Csq]; ring
      _ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ * ((2 : ℝ) ^ (-2 * r * (L : ℝ)) * ((profileShell d L).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = α ^ 2 * (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1))) := by
        rw [hα_sq]; ring
      _ ≤ α ^ 2 * ‖u_of σ₀ - (α : ℂ)⁻¹ • g‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _)
  have hnorm_le : Real.sqrt Csq * ((m : ℝ) ^ (-r) *
      (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ))) ≤
      ‖(α : ℂ) • u_of σ₀ - g‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_le
  calc
    ENNReal.ofReal (Real.sqrt Csq * ((m : ℝ) ^ (-r) *
        (Real.logb 2 (m : ℝ)) ^ ((r + 1 / 2) * (d - 1 : ℕ))))
        ≤ ENNReal.ofReal ‖(α : ℂ) • u_of σ₀ - g‖ := ENNReal.ofReal_le_ofReal hnorm_le
    _ = eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2 μ := by
      rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hae_err]

/-- Sharp Kolmogorov $L_2(\mathbb{T}^d)$ width lower bound for $\mathbf{H}^r_p(\mathbb{T}^d)$
in the regime $1 < p < 2$, $r > 1 / p$. -/
theorem nikolskiiBesovBall_kolmogorov_l2_lower_of_lt_two
    {d : ℕ} (hd : 0 < d) {r p : ℝ} (hp : 1 < p) (hp_lt2 : p < 2)
    (hr : max (1 / 2) (1 / p) < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (m : ℕ), 2 ≤ m →
        ∀ (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V],
          Module.finrank ℂ V ≤ m →
          ∃ (f : UnitAddTorus (Fin d) → ℂ), f ∈ nikolskiiBesovBall d r p ∧
            ∀ g ∈ V,
              ENNReal.ofReal
                (c * ((m : ℝ) ^ (-(r - max 0 (1 / p - 1 / 2))) *
                  (Real.logb 2 (m : ℝ)) ^
                    ((r + 1 / 2 - max 0 (1 / p - 1 / 2)) * (d - 1 : ℕ)))) ≤
                eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2
                  (torusHaarMeasure d) := by
  classical
  have hp_pos : 0 < p := by linarith
  set μ := torusHaarMeasure d
  set sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  have hmax_val : max (0 : ℝ) (1 / p - 1 / 2) = 1 / p - 1 / 2 := by
    refine max_eq_right ?_
    have : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp_pos hp_lt2
    linarith
  rw [hmax_val]
  set β : ℝ := r - (1 / p - 1 / 2)
  have hβ_pos : 0 < β := by
    have : 1 / p < r := lt_of_le_of_lt (le_max_right _ _) hr
    dsimp only [β]; linarith
  have hβ_half : r + 1 / 2 - (1 / p - 1 / 2) = β + 1 / 2 := by dsimp only [β]; ring
  rw [hβ_half]
  let K : ℕ := 2 * 32 ^ d
  have hK2 : 2 ≤ K := by
    have : 1 ≤ 32 ^ d := Nat.one_le_pow _ _ (by decide)
    dsimp only [K]; omega
  let Csq : ℝ := ((4 : ℝ) ^ d) ^ (-(2 / p)) * ((2 : ℝ) ^ (d + 1))⁻¹ *
    (((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
    ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
    (((d : ℝ)⁻¹) ^ ((2 * β + 1) * (d - 1 : ℕ)))
  have hCsq_pos : 0 < Csq := by positivity
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq_pos, fun m hm V _instFD hV_dim ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  have hex_sh : ∃ L : ℕ, K * m ≤ (freqShell d L).card := by
    refine ⟨K * m, ?_⟩
    rw [card_freqShell]
    have hp1 : 1 ≤ (profileShell d (K * m)).card :=
      (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (le_card_profileShell hd (K * m))
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hp1)
  let L := Nat.find hex_sh
  have hL_ge : K * m ≤ (freqShell d L).card := Nat.find_spec hex_sh
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, card_freqShell] at hL_ge
    have hp0 : (profileShell d 0).card ≤ 1 := by simpa using card_profileShell_le hd 0
    simp only [pow_zero, mul_one] at hL_ge
    have h4 : 4 ≤ K * m := by nlinarith
    omega
  have hL_prev : (freqShell d (L - 1)).card < K * m :=
    not_le.mp (Nat.find_min hex_sh (Nat.sub_lt hL_pos zero_lt_one))
  let P := {s : Fin d → ℕ // s ∈ profileShell d L}
  let Grids := ∀ s : P, FejerGrid s.1
  have hGrids_nonempty : Nonempty Grids :=
    ⟨fun s j ↦ ⟨0, fejerBlockSize_pos (s.1 j)⟩⟩
  let Ω := Grids × (P → Bool)
  have hΩ_nonempty : Nonempty Ω := ⟨⟨Classical.arbitrary Grids, fun _ ↦ true⟩⟩
  let bV := stdOrthonormalBasis ℂ V
  have horth_bV : Orthonormal ℂ fun i : Fin (Module.finrank ℂ V) ↦ (bV i : Lp ℂ 2 μ) :=
    bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  let u_of (ω : Ω) : Lp ℂ 2 μ :=
    ∑ s : P, sgn (ω.2 s) • fejerDyadicAtomLp s.1 (ω.1 s)
  -- Every `ω` has `‖u_of ω‖^2 ≥ |profileShell d L| / (2^d * 2^L)`
  have hnorm_u : ∀ ω : Ω,
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L) ≤ ‖u_of ω‖ ^ 2 := fun ω ↦ by
    rw [show u_of ω = ∑ s : P, sgn (ω.2 s) • fejerDyadicAtomLp s.1 (ω.1 s) from rfl,
      norm_sq_sum_orthogonal]
    · have hterm : ∀ s : P, ((2 : ℝ) ^ d * (2 : ℝ) ^ L)⁻¹ ≤
          ‖sgn (ω.2 s) • fejerDyadicAtomLp s.1 (ω.1 s)‖ ^ 2 := fun s ↦ by
        rw [norm_smul, mul_pow]
        have h1 : ‖sgn (ω.2 s)‖ ^ 2 = 1 := by cases ω.2 s <;> simp [sgn]
        rw [h1, one_mul]
        refine le_trans ?_ (norm_sq_fejerDyadicAtomLp_ge s.1 (ω.1 s))
        refine inv_anti₀ (mul_pos (by positivity) (Nat.cast_pos.mpr (card_fejerGrid_pos s.1))) ?_
        have hle : (Fintype.card (FejerGrid s.1) : ℝ) ≤ (2 : ℝ) ^ L := by
          have hsL := (mem_profileShell_iff s.1).mp s.2
          have := card_fejerGrid_le s.1
          rw [hsL] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_left hle (by positivity)
      calc
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L)
            = ∑ _ : P, ((2 : ℝ) ^ d * (2 : ℝ) ^ L)⁻¹ := by
              simp [P, div_eq_mul_inv]
        _ ≤ ∑ s : P, ‖sgn (ω.2 s) • fejerDyadicAtomLp s.1 (ω.1 s)‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hterm s
    · intro s₁ _ s₂ _ hne
      rw [inner_smul_left, inner_smul_right,
        inner_fejerDyadicAtomLp_eq_zero_of_ne (Subtype.coe_ne_coe.mpr hne), mul_zero, mul_zero]
  -- Average projection energy over `ω = (ν, ε) : Ω`
  have havg_proj : ∑ ω : Ω, ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪(bV i : Lp ℂ 2 μ), u_of ω⟫_ℂ‖ ^ 2 ≤
      (Fintype.card Ω : ℝ) * (((16 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L) ^ 2) := by
    rw [Finset.sum_comm]
    have hi_le : ∀ i : Fin (Module.finrank ℂ V),
        ∑ ω : Ω, ‖⟪(bV i : Lp ℂ 2 μ), u_of ω⟫_ℂ‖ ^ 2 ≤
          (Fintype.card Ω : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) := fun i ↦ by
      rw [Fintype.sum_prod_type]
      have hinner_ε : ∀ ν : Grids,
          ∑ ε : P → Bool, ‖⟪(bV i : Lp ℂ 2 μ), u_of (ν, ε)⟫_ℂ‖ ^ 2 =
            (Fintype.card (P → Bool) : ℝ) *
              ∑ s : P, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2 := fun ν ↦ by
        have hexp : ∀ ε : P → Bool,
            ⟪(bV i : Lp ℂ 2 μ), u_of (ν, ε)⟫_ℂ =
              ∑ s : P, sgn (ε s) * ⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ := fun ε ↦ by
          simp [u_of, inner_sum, inner_smul_right]
        simp_rw [hexp]
        exact rademacher_sum_norm_sq _
      simp_rw [hinner_ε, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hblock : ∀ s : P,
          ∑ ν : Grids, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2 ≤
            (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) *
              ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := fun s ↦ by
        have hcp : (0 : ℝ) < (Fintype.card (FejerGrid s.1) : ℝ) :=
          Nat.cast_pos.mpr (card_fejerGrid_pos s.1)
        have hpi := sum_pi_eval_eq (α := fun s' : P ↦ FejerGrid s'.1) s
          (fun μ' ↦ ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 μ'⟫_ℂ‖ ^ 2)
        have hsum_eq : ∑ ν : Grids, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2 =
            (Fintype.card Grids : ℝ) * (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ *
              ∑ μ' : FejerGrid s.1, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 μ'⟫_ℂ‖ ^ 2 := by
          have := congrArg (fun x ↦ (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ * x) hpi
          rw [inv_mul_cancel_left₀ hcp.ne'] at this
          linarith
        rw [hsum_eq]
        have hbes := sum_norm_inner_fejerDyadicAtomLp_sq_le s.1 (bV i : Lp ℂ 2 μ)
        have hcard_ge : (2 : ℝ) ^ L ≤ (4 : ℝ) ^ d * (Fintype.card (FejerGrid s.1) : ℝ) := by
          have hsL := (mem_profileShell_iff s.1).mp s.2
          have := two_pow_le_four_pow_mul_card_fejerGrid s.1
          rw [hsL] at this
          exact_mod_cast this
        have hinv_le : (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ ≤ (4 : ℝ) ^ d / (2 : ℝ) ^ L := by
          rw [inv_eq_one_div, div_le_div_iff₀ hcp (by positivity)]; linarith
        have hinv_sq : (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ *
            (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ ≤ (16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2 := by
          have h1 := mul_le_mul hinv_le hinv_le (by positivity) (by positivity)
          refine h1.trans_eq ?_
          rw [div_mul_div_comm, ← mul_pow, show (4 : ℝ) * 4 = 16 by norm_num, ← pow_two]
        calc
          (Fintype.card Grids : ℝ) * (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ *
              ∑ μ' : FejerGrid s.1, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 μ'⟫_ℂ‖ ^ 2
              ≤ (Fintype.card Grids : ℝ) * (Fintype.card (FejerGrid s.1) : ℝ)⁻¹ *
                  ((Fintype.card (FejerGrid s.1) : ℝ)⁻¹ *
                    ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                      (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbes (by positivity)
          _ = (Fintype.card Grids : ℝ) *
                ((Fintype.card (FejerGrid s.1) : ℝ)⁻¹ * (Fintype.card (FejerGrid s.1) : ℝ)⁻¹) *
                ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                  (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := by ring
          _ ≤ (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) *
                ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                  (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_sq (Nat.cast_nonneg _))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hsum_s : ∑ s : P, ∑ ν : Grids,
          ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2 ≤
          (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) := by
        calc
          ∑ s : P, ∑ ν : Grids, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2
              ≤ ∑ s : P, (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) *
                  ∑ k ∈ dyadicFreqBlock s.1, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                    (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ hblock s
          _ = (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) *
                ∑ k ∈ freqShell d L, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                  (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2 := by
            rw [← Finset.mul_sum, sum_freqShell]
            congr 1
            exact (Finset.sum_attach (profileShell d L) fun s ↦
              ∑ k ∈ dyadicFreqBlock s, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                (bV i : Lp ℂ 2 μ)⟫_ℂ‖ ^ 2)
          _ ≤ (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hb := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).sum_inner_products_le
              (s := freqShell d L) (bV i : Lp ℂ 2 μ)
            rwa [horth_bV.1 i, one_pow] at hb
          _ = (Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) := mul_one _
      calc
        (Fintype.card (P → Bool) : ℝ) *
            ∑ s : P, ∑ ν : Grids, ‖⟪(bV i : Lp ℂ 2 μ), fejerDyadicAtomLp s.1 (ν s)⟫_ℂ‖ ^ 2
            ≤ (Fintype.card (P → Bool) : ℝ) *
                ((Fintype.card Grids : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_s (Nat.cast_nonneg _)
        _ = (Fintype.card Ω : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) := by
          rw [Fintype.card_prod, Nat.cast_mul]; ring
    calc
      ∑ i : Fin (Module.finrank ℂ V), ∑ ω : Ω, ‖⟪(bV i : Lp ℂ 2 μ), u_of ω⟫_ℂ‖ ^ 2
          ≤ ∑ _ : Fin (Module.finrank ℂ V),
              (Fintype.card Ω : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (Module.finrank ℂ V : ℝ) *
            ((Fintype.card Ω : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2)) := by simp
      _ ≤ (m : ℝ) * ((Fintype.card Ω : ℝ) * ((16 : ℝ) ^ d / ((2 : ℝ) ^ L) ^ 2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hV_dim) (by positivity)
      _ = (Fintype.card Ω : ℝ) * (((16 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L) ^ 2) := by ring
  -- Pick `ω₀ = (ν₀, ε₀)` achieving the average lower bound
  have hhalf_gap : ((16 : ℝ) ^ d * (m : ℝ)) / ((2 : ℝ) ^ L) ^ 2 ≤
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) := by
    have hKm : (2 : ℝ) * ((32 : ℝ) ^ d) * (m : ℝ) ≤
        ((profileShell d L).card : ℝ) * ((2 : ℝ) ^ L) := by
      rw [card_freqShell] at hL_ge
      exact_mod_cast hL_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (16 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) = 2 * (32 : ℝ) ^ d := by
      rw [pow_succ, show (32 : ℝ) = 16 * 2 by norm_num, mul_pow]; ring
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    calc
      (16 : ℝ) ^ d * (m : ℝ) * ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L)
          = (2 * (32 : ℝ) ^ d * (m : ℝ)) * (2 : ℝ) ^ L := by rw [← hpow]; ring
      _ ≤ (((profileShell d L).card : ℝ) * (2 : ℝ) ^ L) * (2 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_right hKm h2L_pos.le
      _ = ((profileShell d L).card : ℝ) * ((2 : ℝ) ^ L) ^ 2 := by ring
  have hex_ω : ∃ ω₀ : Ω,
      ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) ≤
        ‖u_of ω₀‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V), ‖⟪(bV i : Lp ℂ 2 μ), u_of ω₀⟫_ℂ‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ ω : Ω,
        (‖u_of ω‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V), ‖⟪(bV i : Lp ℂ 2 μ), u_of ω⟫_ℂ‖ ^ 2) <
        (Fintype.card Ω : ℝ) *
          (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L)) := by
      have h1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun ω _ ↦ hall ω)
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    rw [Finset.sum_sub_distrib] at hsum_lt
    have hsum_norm : (Fintype.card Ω : ℝ) *
        (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L)) ≤ ∑ ω : Ω, ‖u_of ω‖ ^ 2 := by
      calc
        (Fintype.card Ω : ℝ) * (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L))
            = ∑ _ : Ω, ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L) := by simp
        _ ≤ ∑ ω : Ω, ‖u_of ω‖ ^ 2 := Finset.sum_le_sum fun ω _ ↦ hnorm_u ω
    have hdiff_eq : ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ d * (2 : ℝ) ^ L) -
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) =
        ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) := by
      rw [pow_succ]; ring
    have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      exact Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  obtain ⟨ω₀, hω₀⟩ := hex_ω
  let α : ℝ := ((4 : ℝ) ^ d) ^ (-(1 / p)) * (2 : ℝ) ^ (-(r - 1 / p) * (L : ℝ))
  have hα_pos : 0 < α := by positivity
  let f : UnitAddTorus (Fin d) → ℂ := fun x ↦
    (α : ℂ) * ∑ s : P, sgn (ω₀.2 s) * fejerDyadicAtom s.1 (ω₀.1 s) x
  have hf_cont : Continuous f := by unfold f; fun_prop
  have hf_mem : f ∈ nikolskiiBesovBall d r p := by
    refine ⟨hf_cont, fun s ↦ ?_⟩
    have hproj_eq : ∀ x, dyadicBlockProj s f x =
        if hs : s ∈ profileShell d L then
          ((α : ℂ) * sgn (ω₀.2 ⟨s, hs⟩)) * fejerDyadicAtom s (ω₀.1 ⟨s, hs⟩) x
        else 0 := by
      have hcoeff_f : ∀ k : Fin d → ℤ, UnitAddTorus.mFourierCoeff f k =
          ∑ s' : P, (α : ℂ) * sgn (ω₀.2 s') *
            UnitAddTorus.mFourierCoeff (fejerDyadicAtom s'.1 (ω₀.1 s')) k := by
        intro k
        have hf_eq : f = fun x ↦ ∑ s' : P,
            ((α : ℂ) * sgn (ω₀.2 s')) * fejerDyadicAtom s'.1 (ω₀.1 s') x := by
          ext x; dsimp only [f]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
        rw [hf_eq]
        change (∫ t, UnitAddTorus.mFourier (-k) t • (∑ s' : P,
            ((α : ℂ) * sgn (ω₀.2 s')) * fejerDyadicAtom s'.1 (ω₀.1 s') t) ∂μ) = _
        have hint_s : ∀ s' : P,
            Integrable (fun t ↦ UnitAddTorus.mFourier (-k) t •
              (((α : ℂ) * sgn (ω₀.2 s')) * fejerDyadicAtom s'.1 (ω₀.1 s') t)) μ := fun s' ↦ by
          have hc : Continuous (fun t ↦ UnitAddTorus.mFourier (-k) t •
              (((α : ℂ) * sgn (ω₀.2 s')) * fejerDyadicAtom s'.1 (ω₀.1 s') t)) := by fun_prop
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp_rw [Finset.smul_sum]
        rw [integral_finsetSum _ fun s' _ ↦ hint_s s']
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        have hsm : (fun t ↦ UnitAddTorus.mFourier (-k) t •
            (((α : ℂ) * sgn (ω₀.2 s')) * fejerDyadicAtom s'.1 (ω₀.1 s') t)) =
            fun t ↦ ((α : ℂ) * sgn (ω₀.2 s')) •
              (UnitAddTorus.mFourier (-k) t • fejerDyadicAtom s'.1 (ω₀.1 s') t) := by
          ext t; simp only [smul_eq_mul]; ring
        rw [hsm, integral_smul, smul_eq_mul]; rfl
      intro x
      rw [dyadicBlockProj_eq_sum_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hs
      · have hterm : ∀ k ∈ dyadicFreqBlock s,
            UnitAddTorus.mFourierCoeff f k =
              ((α : ℂ) * sgn (ω₀.2 ⟨s, hs⟩)) *
                ∏ j : Fin d, fejerDyadicAtom1DCoeff (s j) (ω₀.1 ⟨s, hs⟩ j) (k j) := fun k hk ↦ by
          rw [hcoeff_f k, Finset.sum_eq_single ⟨s, hs⟩]
          · rw [mFourierCoeff_fejerDyadicAtom, ite_eq_left hk]
          · intro s' _ hs'_ne
            have hk_not : k ∉ dyadicFreqBlock s'.1 := by
              rw [mem_dyadicFreqBlock_iff] at hk ⊢
              intro h'; exact hs'_ne (Subtype.ext (h'.symm.trans hk))
            rw [mFourierCoeff_fejerDyadicAtom, ite_eq_right hk_not, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ (⟨s, hs⟩ : P)) hnot
        rw [Finset.sum_congr rfl fun k hk ↦ congrArg (· * UnitAddTorus.mFourier k x) (hterm k hk)]
        rw [fejerDyadicAtom_eq_sum_mFourier, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_eq_zero fun k hk ↦ ?_
        have h0 : UnitAddTorus.mFourierCoeff f k = 0 := by
          rw [hcoeff_f k]
          refine Finset.sum_eq_zero fun s' _ ↦ ?_
          have hk_not : k ∉ dyadicFreqBlock s'.1 := by
            rw [mem_dyadicFreqBlock_iff] at hk ⊢
            intro h'; exact hs (by rw [← hk, h']; exact s'.2)
          rw [mFourierCoeff_fejerDyadicAtom, ite_eq_right hk_not, mul_zero]
        rw [h0, zero_mul]
    by_cases hs : s ∈ profileShell d L
    · have hfn : dyadicBlockProj s f =
          ((α : ℂ) * sgn (ω₀.2 ⟨s, hs⟩)) • fejerDyadicAtom s (ω₀.1 ⟨s, hs⟩) :=
        funext fun x ↦ by rw [hproj_eq x, dite_eq_left hs]; rfl
      rw [hfn, eLpNorm_const_smul]
      have hnorm_c : ‖(α : ℂ) * sgn (ω₀.2 ⟨s, hs⟩)‖ₑ = ENNReal.ofReal α := by
        rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        cases ω₀.2 ⟨s, hs⟩ <;> simp [sgn]
      rw [hnorm_c]
      have hcard_ge : ((2 : ℝ) ^ L) / ((4 : ℝ) ^ d) ≤ (Fintype.card (FejerGrid s) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hsL := (mem_profileShell_iff s).mp hs
        have := two_pow_le_four_pow_mul_card_fejerGrid s
        rw [hsL] at this
        have hcast : ((2 : ℝ) ^ L) ≤ ((4 : ℝ) ^ d) * (Fintype.card (FejerGrid s) : ℝ) := by
          exact_mod_cast this
        linarith
      have hrpow_card : (Fintype.card (FejerGrid s) : ℝ) ^ (-(1 / p)) ≤
          ((4 : ℝ) ^ d) ^ (1 / p) * (2 : ℝ) ^ (-(1 / p) * (L : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hcard_ge
          (show -(1 / p) ≤ 0 by linarith [one_div_pos.mpr hp_pos])
        refine h1.trans_eq ?_
        rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
          ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast 2 L,
          ← Real.rpow_mul two_pos.le]
        ring_nf
      have hsL : (∑ j : Fin d, s j : ℝ) = (L : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast (mem_profileShell_iff s).mp hs
      rw [hsL]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ (r * (L : ℝ))) *
            (ENNReal.ofReal α *
              eLpNorm (fejerDyadicAtom s (ω₀.1 ⟨s, hs⟩)) (ENNReal.ofReal p) μ)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * (L : ℝ))) *
                (ENNReal.ofReal α *
                  ENNReal.ofReal ((Fintype.card (FejerGrid s) : ℝ) ^ (-(1 / p)))) :=
          by gcongr; exact eLpNorm_fejerDyadicAtom_le s _ hp.le
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (r * (L : ℝ))) *
              (ENNReal.ofReal α *
                ENNReal.ofReal (((4 : ℝ) ^ d) ^ (1 / p) * (2 : ℝ) ^ (-(1 / p) * (L : ℝ)))) :=
          by gcongr
        _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [α]
          have h4 : ((4 : ℝ) ^ d) ^ (-(1 / p)) * ((4 : ℝ) ^ d) ^ (1 / p) = 1 := by
            rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
          have h2 : (2 : ℝ) ^ (r * (L : ℝ)) *
              ((2 : ℝ) ^ (-(r - 1 / p) * (L : ℝ)) * (2 : ℝ) ^ (-(1 / p) * (L : ℝ))) = 1 := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            have : r * (L : ℝ) + (-(r - 1 / p) * (L : ℝ) + -(1 / p) * (L : ℝ)) = 0 := by ring
            rw [this, Real.rpow_zero]
          calc
            (2 : ℝ) ^ (r * (L : ℝ)) *
                (((4 : ℝ) ^ d) ^ (-(1 / p)) * (2 : ℝ) ^ (-(r - 1 / p) * (L : ℝ)) *
                  (((4 : ℝ) ^ d) ^ (1 / p) * (2 : ℝ) ^ (-(1 / p) * (L : ℝ))))
                = (((4 : ℝ) ^ d) ^ (-(1 / p)) * ((4 : ℝ) ^ d) ^ (1 / p)) *
                    ((2 : ℝ) ^ (r * (L : ℝ)) *
                      ((2 : ℝ) ^ (-(r - 1 / p) * (L : ℝ)) * (2 : ℝ) ^ (-(1 / p) * (L : ℝ)))) := by
                  ring
            _ = 1 := by rw [h4, h2, mul_one]
        _ = 1 := ENNReal.ofReal_one
    · have hzero : dyadicBlockProj s f = 0 :=
      funext fun x ↦ by rw [hproj_eq x, dite_eq_right hs]; rfl
      rw [hzero, eLpNorm_zero, mul_zero]; exact zero_le_one
  refine ⟨f, hf_mem, fun g hgV ↦ ?_⟩
  have hae_u : ((u_of ω₀ : Lp ℂ 2 μ) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ]
      fun t ↦ ∑ s : P, sgn (ω₀.2 s) * fejerDyadicAtom s.1 (ω₀.1 s) t := by
    have h1 := lp_coeFn_finset_sum Finset.univ fun s : P ↦
      sgn (ω₀.2 s) • fejerDyadicAtomLp s.1 (ω₀.1 s)
    have h2 : ∀ᵐ t ∂μ, ∀ s : P,
        ((sgn (ω₀.2 s) • fejerDyadicAtomLp s.1 (ω₀.1 s) : Lp ℂ 2 μ) :
          UnitAddTorus (Fin d) → ℂ) t =
          sgn (ω₀.2 s) * fejerDyadicAtom s.1 (ω₀.1 s) t :=
      eventually_all.mpr fun s ↦ by
        filter_upwards [Lp.coeFn_smul (sgn (ω₀.2 s)) (fejerDyadicAtomLp s.1 (ω₀.1 s)),
          coeFn_fejerDyadicAtomLp s.1 (ω₀.1 s)] with t hsm hfa
        rw [hsm, Pi.smul_apply, hfa, smul_eq_mul]
    filter_upwards [h1, h2] with t ht1 ht2
    exact ht1.trans (Finset.sum_congr rfl fun s _ ↦ ht2 s)
  have hae_err : (((α : ℂ) • u_of ω₀ - g : Lp ℂ 2 μ) : UnitAddTorus (Fin d) → ℂ) =ᵐ[μ]
      fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t := by
    filter_upwards [Lp.coeFn_sub ((α : ℂ) • u_of ω₀) g, Lp.coeFn_smul (α : ℂ) (u_of ω₀),
      hae_u] with t hsb hsm hu_t
    rw [hsb, Pi.sub_apply, hsm, Pi.smul_apply, hu_t, smul_eq_mul]
  have hdist_sq : ((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L) ≤
      ‖u_of ω₀ - (α : ℂ)⁻¹ • g‖ ^ 2 :=
    hω₀.trans (pyth_subspace_dist_sq V (u_of ω₀) ((α : ℂ)⁻¹ • g) (V.smul_mem _ hgV))
  have hnorm_scaled : ‖(α : ℂ) • u_of ω₀ - g‖ ^ 2 = α ^ 2 * ‖u_of ω₀ - (α : ℂ)⁻¹ • g‖ ^ 2 := by
    have heq : (α : ℂ) • u_of ω₀ - g = (α : ℂ) • (u_of ω₀ - (α : ℂ)⁻¹ • g) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hα_pos.ne'), one_smul]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, mul_pow]
  have hsq_le : (Real.sqrt Csq * ((m : ℝ) ^ (-β) *
      (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ)))) ^ 2 ≤
      ‖(α : ℂ) • u_of ω₀ - g‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCsq_pos.le, hnorm_scaled]
    have hsc := freqShell_scaling_lower hd hK2 hm hL_pos hL_ge hL_prev hβ_pos
    have hα_sq_div : α ^ 2 / ((2 : ℝ) ^ L) =
        ((4 : ℝ) ^ d) ^ (-(2 / p)) * (2 : ℝ) ^ (-2 * β * (L : ℝ)) := by
      dsimp only [α]
      rw [mul_pow, ← Real.rpow_two (((4 : ℝ) ^ d) ^ _), ← Real.rpow_mul (by positivity),
        ← Real.rpow_two ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
        div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast 2 L, ← Real.rpow_neg two_pos.le,
        ← Real.rpow_add two_pos]
      congr 2
      · ring
      · dsimp only [β]; ring
    calc
      Csq * ((m : ℝ) ^ (-β) * (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))) ^ 2
          = ((4 : ℝ) ^ d) ^ (-(2 / p)) * ((2 : ℝ) ^ (d + 1))⁻¹ *
              ((((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ *
              ((2 * (K : ℝ) * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ (2 * β)) *
              (((d : ℝ)⁻¹) ^ ((2 * β + 1) * (d - 1 : ℕ))) *
              ((m : ℝ) ^ (-β) * (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))) ^ 2) := by
            dsimp only [Csq]; ring
      _ ≤ ((4 : ℝ) ^ d) ^ (-(2 / p)) * ((2 : ℝ) ^ (d + 1))⁻¹ *
            ((2 : ℝ) ^ (-2 * β * (L : ℝ)) * ((profileShell d L).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = α ^ 2 * (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ L)) := by
        have : ((4 : ℝ) ^ d) ^ (-(2 / p)) * ((2 : ℝ) ^ (d + 1))⁻¹ *
            ((2 : ℝ) ^ (-2 * β * (L : ℝ)) * ((profileShell d L).card : ℝ)) =
            (((4 : ℝ) ^ d) ^ (-(2 / p)) * (2 : ℝ) ^ (-2 * β * (L : ℝ))) *
              (((profileShell d L).card : ℝ) / ((2 : ℝ) ^ (d + 1))) := by ring
        rw [this, ← hα_sq_div]; ring
      _ ≤ α ^ 2 * ‖u_of ω₀ - (α : ℂ)⁻¹ • g‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdist_sq (sq_nonneg _)
  have hnorm_le : Real.sqrt Csq * ((m : ℝ) ^ (-β) *
      (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))) ≤
      ‖(α : ℂ) • u_of ω₀ - g‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_le
  calc
    ENNReal.ofReal (Real.sqrt Csq * ((m : ℝ) ^ (-β) *
        (Real.logb 2 (m : ℝ)) ^ ((β + 1 / 2) * (d - 1 : ℕ))))
        ≤ ENNReal.ofReal ‖(α : ℂ) • u_of ω₀ - g‖ := ENNReal.ofReal_le_ofReal hnorm_le
    _ = eLpNorm (fun t ↦ f t - (g : UnitAddTorus (Fin d) → ℂ) t) 2 μ := by
      rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hae_err]


end PaperLib.Fourier

module

public import PaperLib.Analysis.Approximation.SamplingWidths
public import PaperLib.Analysis.Fourier.HyperbolicCrossSpaces

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Subspace $L_2$ Lower Bounds and Sampling Lower Bounds for Wiener and Korobov Spaces

This module proves unconditional Bessel-trace and Rademacher-averaging $L_2(\mathbb{T}^d)$ distance
lower bounds against arbitrary finite-dimensional subspaces and derives sharp $L_2$ linear sampling
lower bounds for the periodic mixed Wiener algebra $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$ and
Korobov class $\mathbf{E}^r_d(\mathbb{T}^d)$ under standard Lean axioms.

## Main results

* `PaperLib.Fourier.exists_subspace_monomial_l2_lower`: Bessel-trace monomial $L_2$ lower bound.
* `PaperLib.Fourier.exists_subspace_rademacher_l2_lower`: Rademacher-averaging trigonometric $L_2$
  lower bound.
* `PaperLib.Fourier.mixedWienerBall_sampling_l2_lower`: sharp $L_2$ linear sampling lower bound for
  $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$.
* `PaperLib.Fourier.korobovBall_sampling_l2_lower`: sharp $L_2$ linear sampling lower bound for
  $\mathbf{E}^r_d(\mathbb{T}^d)$.

## References

* D. Dũng, V. Temlyakov, and T. Ullrich, *Hyperbolic Cross Approximation*, Advanced Courses in
  Mathematics — CRM Barcelona, Birkhäuser/Springer, Cham, 2018,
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

/-- **Bessel-trace subspace distance lower bound** (under standard Lean axioms): for any finite
frequency set `S : Finset (Fin d → ℤ)` and any finite-dimensional subspace
`V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))` with `finrank ℂ V ≤ m` and `m ≤ S.card`,
there exists `k₀ ∈ S` such that `((S.card - m : ℕ) : ℝ) / S.card ≤ ‖mFourierLp 2 k₀ - g‖^2` for all
`g ∈ V` (when `0 < S.card`). -/
theorem exists_subspace_monomial_l2_lower {d m : ℕ} (S : Finset (Fin d → ℤ))
    (hmS : m ≤ S.card) (hS_pos : 0 < S.card)
    (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V]
    (hV_dim : Module.finrank ℂ V ≤ m) :
    ∃ k₀ ∈ S, ∀ g ∈ V,
      ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ≤
        ‖UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g‖ ^ 2 := by
  classical
  have _instComplete : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let bV := stdOrthonormalBasis ℂ V
  -- Orthogonal projection `P_V u = ∑ i, ⟪bV i, u⟫ • bV i` minimizes distance to `V`
  let P_V : Lp ℂ 2 (torusHaarMeasure d) → Lp ℂ 2 (torusHaarMeasure d) :=
    fun u ↦ ∑ i : Fin (Module.finrank ℂ V), ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ •
      (bV i : Lp ℂ 2 (torusHaarMeasure d))
  have hpyth_g : ∀ (u : Lp ℂ 2 (torusHaarMeasure d)) (g : Lp ℂ 2 (torusHaarMeasure d)),
      g ∈ V → ‖u‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ‖ ^ 2 ≤ ‖u - g‖ ^ 2 := by
    intro u g hgV
    -- `u - P_V u` is orthogonal to every `bV i`, hence to `P_V u - g ∈ V`
    have horth_bV : Orthonormal ℂ fun i : Fin (Module.finrank ℂ V) ↦
        (bV i : Lp ℂ 2 (torusHaarMeasure d)) :=
      bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ
    have hnorm_PV : ‖P_V u‖ ^ 2 = ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ‖ ^ 2 := by
      have h := congrArg RCLike.re (horth_bV.inner_sum
        (fun i ↦ ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ)
        (fun i ↦ ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ) Finset.univ)
      rw [inner_self_eq_norm_sq, map_sum] at h
      exact h.trans (Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.conj_mul]; simp [sq])
    have horth_rem : ∀ w ∈ V, ⟪u - P_V u, w⟫_ℂ = 0 := by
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
        simp_rw [hterm]
        simp
      rw [hsum_i, sub_self, mul_zero]
    have hPV_mem : P_V u ∈ V :=
      Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (bV i).2
    have hpyth1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u - P_V u) (P_V u) (horth_rem (P_V u) hPV_mem)
    rw [sub_add_cancel] at hpyth1
    have hpyth2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (u - P_V u) (P_V u - g) (horth_rem (P_V u - g) (V.sub_mem hPV_mem hgV))
    rw [sub_add_sub_cancel] at hpyth2
    linarith [sq_nonneg ‖P_V u - g‖, hnorm_PV]
  -- Sum over `k ∈ S`: `∑ k ∈ S, (1 - ∑ i, ‖⟪bV i, e_k⟫‖^2) ≥ S.card - finrank V ≥ S.card - m`
  have htrace_le : ∑ k ∈ S, ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
        UnitAddTorus.mFourierLp (d := Fin d) 2 k⟫_ℂ‖ ^ 2 ≤ (m : ℝ) := by
    rw [Finset.sum_comm]
    have hunit : ∀ i : Fin (Module.finrank ℂ V),
        ∑ k ∈ S, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
          (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ‖ ^ 2 ≤ 1 := fun i ↦ by
      have hb := (UnitAddTorus.orthonormal_mFourier (d := Fin d)).sum_inner_products_le
        (s := S) (bV i : Lp ℂ 2 (torusHaarMeasure d))
      have hn1 : ‖(bV i : Lp ℂ 2 (torusHaarMeasure d))‖ = 1 :=
        (bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ).1 i
      rwa [hn1, one_pow] at hb
    calc
      ∑ i : Fin (Module.finrank ℂ V), ∑ k ∈ S,
          ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
            UnitAddTorus.mFourierLp (d := Fin d) 2 k⟫_ℂ‖ ^ 2
          = ∑ i : Fin (Module.finrank ℂ V), ∑ k ∈ S,
              ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k,
                (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_inner_symm]
      _ ≤ ∑ _ : Fin (Module.finrank ℂ V), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hunit i
      _ = (Module.finrank ℂ V : ℝ) := by simp
      _ ≤ (m : ℝ) := by exact_mod_cast hV_dim
  -- By averaging over `S`, pick `k₀ ∈ S` maximizing `1 - ∑ i, ‖⟪bV i, e_k⟫‖^2`
  have hex_k₀ : ∃ k₀ ∈ S,
      ((S.card - m : ℕ) : ℝ) / (S.card : ℝ) ≤
        1 - ∑ i : Fin (Module.finrank ℂ V),
          ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
            UnitAddTorus.mFourierLp (d := Fin d) 2 k₀⟫_ℂ‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ k ∈ S, (1 - ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
          UnitAddTorus.mFourierLp (d := Fin d) 2 k⟫_ℂ‖ ^ 2) <
        ((S.card - m : ℕ) : ℝ) := by
      have h1 := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hS_pos) hall
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hS_pos.ne')] at h1
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
    have hcast_sub : ((S.card - m : ℕ) : ℝ) = (S.card : ℝ) - (m : ℝ) :=
      Nat.cast_sub hmS
    linarith
  obtain ⟨k₀, hk₀S, hk₀_ge⟩ := hex_k₀
  refine ⟨k₀, hk₀S, fun g hgV ↦ hk₀_ge.trans ?_⟩
  have hn1 : ‖UnitAddTorus.mFourierLp (d := Fin d) 2 k₀‖ ^ 2 = 1 := by
    rw [(UnitAddTorus.orthonormal_mFourier (d := Fin d)).1 k₀, one_pow]
  have h := hpyth_g (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀) g hgV
  rwa [hn1] at h

/-- **Rademacher-averaging subspace distance lower bound** (under standard Lean axioms): for any
finite frequency set `S : Finset (Fin d → ℤ)` and any finite-dimensional subspace
`V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))` with `finrank ℂ V ≤ m` and `m ≤ S.card`,
there exists a sign choice `ε : (Fin d → ℤ) → Bool` such that for all `g ∈ V`,
`((S.card - m : ℕ) : ℝ) ≤ ‖(∑ k ∈ S, (if ε k then 1 else -1) • mFourierLp 2 k) - g‖^2`. -/
theorem exists_subspace_rademacher_l2_lower {d m : ℕ} (S : Finset (Fin d → ℤ))
    (hmS : m ≤ S.card)
    (V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d))) [FiniteDimensional ℂ V]
    (hV_dim : Module.finrank ℂ V ≤ m) :
    ∃ ε : (Fin d → ℤ) → Bool, ∀ g ∈ V,
      ((S.card - m : ℕ) : ℝ) ≤
        ‖(∑ k ∈ S, (if ε k then (1 : ℂ) else -1) •
          UnitAddTorus.mFourierLp (d := Fin d) 2 k) - g‖ ^ 2 := by
  classical
  have _instComplete : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  let bV := stdOrthonormalBasis ℂ V
  have horth_bV : Orthonormal ℂ fun i : Fin (Module.finrank ℂ V) ↦
      (bV i : Lp ℂ 2 (torusHaarMeasure d)) :=
    bV.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  -- Work with `σ : S → Bool` (finite cube of card `2 ^ S.card`)
  let sgn : Bool → ℂ := fun b ↦ if b then 1 else -1
  let u_of : (S → Bool) → Lp ℂ 2 (torusHaarMeasure d) :=
    fun σ ↦ ∑ k : S, sgn (σ k) • UnitAddTorus.mFourierLp (d := Fin d) 2 k.1
  -- For any `u`, `∀ g ∈ V, ‖u‖^2 - ∑ i, ‖⟪bV i, u⟫‖^2 ≤ ‖u - g‖^2`
  have hpyth_g : ∀ (u g : Lp ℂ 2 (torusHaarMeasure d)), g ∈ V →
      ‖u‖ ^ 2 - ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u⟫_ℂ‖ ^ 2 ≤ ‖u - g‖ ^ 2 := by
    intro u g hgV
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
  -- Every `σ : S → Bool` has `‖u_of σ‖ ^ 2 = S.card`
  have horth_S : Orthonormal ℂ fun k : S ↦ UnitAddTorus.mFourierLp (d := Fin d) 2 k.1 :=
    (UnitAddTorus.orthonormal_mFourier (d := Fin d)).comp Subtype.val Subtype.val_injective
  have hnorm_u : ∀ σ : S → Bool, ‖u_of σ‖ ^ 2 = (S.card : ℝ) := fun σ ↦ by
    have h := congrArg RCLike.re (horth_S.inner_sum (fun k ↦ sgn (σ k)) (fun k ↦ sgn (σ k))
      Finset.univ)
    rw [inner_self_eq_norm_sq, map_sum] at h
    refine h.trans ?_
    have h1 : ∀ k : S, RCLike.re (conj (sgn (σ k)) * sgn (σ k)) = 1 := fun k ↦ by
      cases σ k <;> simp [sgn]
    simp [h1]
  -- Rademacher orthogonality: for any `a : S → ℂ`,
  -- `∑ σ : S → Bool, ‖∑ k : S, sgn (σ k) * a k‖ ^ 2 = 2 ^ S.card * ∑ k : S, ‖a k‖ ^ 2`
  have hrad : ∀ a : S → ℂ,
      (∑ σ : S → Bool, ‖∑ k : S, sgn (σ k) * a k‖ ^ 2) =
        (Fintype.card (S → Bool) : ℝ) * ∑ k : S, ‖a k‖ ^ 2 := by
    intro a
    have hpair : ∀ k₁ k₂ : S,
        (∑ σ : S → Bool, conj (sgn (σ k₁)) * sgn (σ k₂)) =
          if k₁ = k₂ then (Fintype.card (S → Bool) : ℂ) else 0 := by
      intro k₁ k₂
      by_cases hkk : k₁ = k₂
      · subst hkk
        have h1 : ∀ σ : S → Bool, conj (sgn (σ k₁)) * sgn (σ k₁) = 1 := fun σ ↦ by
          cases σ k₁ <;> simp [sgn]
        simp [h1]
      · -- Involution flipping coordinate `k₂` negates `conj (sgn (σ k₁)) * sgn (σ k₂)`!
        let flip : (S → Bool) ≃ (S → Bool) :=
          { toFun := fun σ k ↦ if k = k₂ then !(σ k) else σ k
            invFun := fun σ k ↦ if k = k₂ then !(σ k) else σ k
            left_inv := fun σ ↦ by ext k; by_cases h : k = k₂ <;> simp [h]
            right_inv := fun σ ↦ by ext k; by_cases h : k = k₂ <;> simp [h] }
        have hneg_sum : (∑ σ : S → Bool, conj (sgn (σ k₁)) * sgn (σ k₂)) =
            -(∑ σ : S → Bool, conj (sgn (σ k₁)) * sgn (σ k₂)) := by
          conv_lhs => rw [← Equiv.sum_comp flip]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have hk₁_flip : flip σ k₁ = σ k₁ := by
            change (if k₁ = k₂ then !(σ k₁) else σ k₁) = σ k₁
            simp [hkk]
          have hk₂_flip : sgn (flip σ k₂) = -sgn (σ k₂) := by
            change sgn (if k₂ = k₂ then !(σ k₂) else σ k₂) = -sgn (σ k₂)
            simp only [↓reduceIte]
            cases σ k₂ <;> simp [sgn]
          rw [hk₁_flip, hk₂_flip, mul_neg]
        simp only [hkk, ↓reduceIte]
        linear_combination (1 / 2 : ℂ) * hneg_sum
    -- Expand `‖∑ k, sgn (σ k) * a k‖ ^ 2 = RCLike.re (conj (...) * (...))`
    have hcomplex : ((∑ σ : S → Bool, ‖∑ k : S, sgn (σ k) * a k‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card (S → Bool) : ℝ) * ∑ k : S, ‖a k‖ ^ 2 : ℝ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_pow]
      have hnorm_c : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = conj z * z := fun z ↦
        (RCLike.conj_mul z).symm
      simp_rw [hnorm_c, map_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        ext k₁
        rw [Finset.sum_comm]
      have hreord : (∑ k₁ : S, ∑ k₂ : S, ∑ σ : S → Bool,
          conj (sgn (σ k₁) * a k₁) * (sgn (σ k₂) * a k₂)) =
          ∑ k₁ : S, ∑ k₂ : S,
            (∑ σ : S → Bool, conj (sgn (σ k₁)) * sgn (σ k₂)) * (conj (a k₁) * a k₂) := by
        refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun σ _ ↦ by simp only [map_mul]; ring
      rw [hreord]
      simp_rw [hpair, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Complex.ofReal_injective hcomplex
  -- Average `∑ i, ‖⟪bV i, u_of σ⟫‖ ^ 2` over `σ : S → Bool`
  have havg_le : (∑ σ : S → Bool, ∑ i : Fin (Module.finrank ℂ V),
      ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u_of σ⟫_ℂ‖ ^ 2) ≤
      (Fintype.card (S → Bool) : ℝ) * (m : ℝ) := by
    rw [Finset.sum_comm]
    have hi_le : ∀ i : Fin (Module.finrank ℂ V),
        (∑ σ : S → Bool, ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u_of σ⟫_ℂ‖ ^ 2) ≤
          (Fintype.card (S → Bool) : ℝ) := fun i ↦ by
      have hexp : ∀ σ : S → Bool,
          ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u_of σ⟫_ℂ =
            ∑ k : S, sgn (σ k) * ⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
              UnitAddTorus.mFourierLp (d := Fin d) 2 k.1⟫_ℂ := fun σ ↦ by
        simp [u_of, inner_sum, inner_smul_right]
      simp_rw [hexp]
      rw [hrad]
      have hbessel : ∑ k : S,
          ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
            UnitAddTorus.mFourierLp (d := Fin d) 2 k.1⟫_ℂ‖ ^ 2 ≤ 1 := by
        have hsymm : (∑ k : S, ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)),
            UnitAddTorus.mFourierLp (d := Fin d) 2 k.1⟫_ℂ‖ ^ 2) =
            ∑ k : S, ‖⟪UnitAddTorus.mFourierLp (d := Fin d) 2 k.1,
              (bV i : Lp ℂ 2 (torusHaarMeasure d))⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [norm_inner_symm]
        rw [hsymm]
        have hb := horth_S.sum_inner_products_le (s := Finset.univ)
          (bV i : Lp ℂ 2 (torusHaarMeasure d))
        rwa [horth_bV.1 i, one_pow] at hb
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hbessel
    calc
      ∑ i : Fin (Module.finrank ℂ V), ∑ σ : S → Bool,
          ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u_of σ⟫_ℂ‖ ^ 2
          ≤ ∑ _ : Fin (Module.finrank ℂ V), (Fintype.card (S → Bool) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hi_le i
      _ = (Fintype.card (S → Bool) : ℝ) * (Module.finrank ℂ V : ℝ) := by simp [mul_comm]
      _ ≤ (Fintype.card (S → Bool) : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hV_dim) (Nat.cast_nonneg _)
  -- Pick `σ₀ : S → Bool` with `∑ i, ‖⟪bV i, u_of σ₀⟫‖ ^ 2 ≤ m`
  have hex_σ₀ : ∃ σ₀ : S → Bool,
      ∑ i : Fin (Module.finrank ℂ V),
        ‖⟪(bV i : Lp ℂ 2 (torusHaarMeasure d)), u_of σ₀⟫_ℂ‖ ^ 2 ≤ (m : ℝ) := by
    by_contra hall
    push Not at hall
    have hgt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun σ _ ↦ hall σ)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hgt
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hex_σ₀
  let ε : (Fin d → ℤ) → Bool := fun k ↦ if hk : k ∈ S then σ₀ ⟨k, hk⟩ else true
  refine ⟨ε, fun g hgV ↦ ?_⟩
  have hu_eq : (∑ k ∈ S, (if ε k then (1 : ℂ) else -1) •
      UnitAddTorus.mFourierLp (d := Fin d) 2 k) = u_of σ₀ := by
    rw [← Finset.sum_attach (s := S)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [ε, k.2, sgn]
  rw [hu_eq]
  have h1 := hpyth_g (u_of σ₀) g hgV
  rw [hnorm_u σ₀] at h1
  have hcast_sub : ((S.card - m : ℕ) : ℝ) = (S.card : ℝ) - (m : ℝ) := Nat.cast_sub hmS
  linarith

/-- **Sharp $L_2$ linear sampling lower bound for $\mathcal{A}^r_{\mathrm{mix}}(\mathbb{T}^d)$**:
for `d ≥ 1` and `r > 0`, there exists `c > 0` such that for all `m ≥ 2`,
`c * m ^ (-r) * (log_2 m) ^ ((d - 1) * r) ≤ linearSamplingNumber m (mixedWienerBall d r) 2 μ`. -/
theorem mixedWienerBall_sampling_l2_lower {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℕ, 2 ≤ m →
        c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))) ≤
          linearSamplingNumber m (mixedWienerBall d r) 2 (torusHaarMeasure d) := by
  classical
  set c : ℝ := (Real.sqrt 2)⁻¹ * ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) *
    (((d : ℝ)⁻¹) ^ (r * (d - 1 : ℕ)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun m hm ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  -- Pick minimal shell `L ≥ 1` with `2 * m ≤ (freqShell d L).card`
  have hex_sh : ∃ L : ℕ, 2 * m ≤ (freqShell d L).card := by
    refine ⟨2 * m, ?_⟩
    rw [card_freqShell]
    have hp1 : 1 ≤ (profileShell d (2 * m)).card :=
      (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (le_card_profileShell hd (2 * m))
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hp1)
  let L := Nat.find hex_sh
  have hL_ge : 2 * m ≤ (freqShell d L).card := Nat.find_spec hex_sh
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, card_freqShell] at hL_ge
    have hp0 : (profileShell d 0).card ≤ 1 := by simpa using card_profileShell_le hd 0
    omega
  have hL_prev : (freqShell d (L - 1)).card < 2 * m :=
    not_le.mp (Nat.find_min hex_sh (Nat.sub_lt hL_pos zero_lt_one))
  -- `logb 2 m / d ≤ L + 1` and `(L + 1)^(d - 1) * 2^L ≤ 4 * (d + 1)^(d - 1) * m`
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
      exact_mod_cast (show m ≤ 2 ^ (d * (L + 1)) by omega)
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hm_le_pow
    rw [← Real.rpow_natCast 2, Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; push_cast at hlog ⊢; linarith
  have hbox_le_m : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L ≤
      4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) := by
    let q_div : ℕ := (L - 1) / d + 1
    have hL1_le_q : L + 1 ≤ (d + 1) * q_div := by
      have h1 : L ≤ d * q_div := by
        have := Nat.lt_mul_div_succ (L - 1) hd
        dsimp only [q_div]
        omega
      calc
        L + 1 ≤ d * q_div + q_div := Nat.add_le_add h1 (Nat.le_add_left 1 _)
        _ = (d + 1) * q_div := by ring
    have hprev_lo : q_div ^ (d - 1) * 2 ^ (L - 1) ≤ (freqShell d (L - 1)).card := by
      rw [card_freqShell]; exact Nat.mul_le_mul_right _ (le_card_profileShell hd (L - 1))
    have hnat : (L + 1) ^ (d - 1) * 2 ^ L ≤ 4 * (d + 1) ^ (d - 1) * m := by
      have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * q_div ^ (d - 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL1_le_q _
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      calc
        (L + 1) ^ (d - 1) * 2 ^ L
            ≤ ((d + 1) ^ (d - 1) * q_div ^ (d - 1)) * (2 * 2 ^ (L - 1)) := by
          rw [h2L]; exact Nat.mul_le_mul hpow_le le_rfl
        _ = 2 * (d + 1) ^ (d - 1) * (q_div ^ (d - 1) * 2 ^ (L - 1)) := by ring
        _ ≤ 2 * (d + 1) ^ (d - 1) * (2 * m) := Nat.mul_le_mul_left _ (hprev_lo.trans hL_prev.le)
        _ = 4 * (d + 1) ^ (d - 1) * m := by ring
    exact_mod_cast hnat
  -- Show `ENNReal.ofReal (target) ≤ eLinearSamplingNumber m (mixedWienerBall d r) 2 μ`
  have hen_le : ENNReal.ofReal
      (c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))) ≤
      eLinearSamplingNumber m (mixedWienerBall d r) 2 (torusHaarMeasure d) := by
    refine le_iInf₂ fun x φ ↦ ?_
    let V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d)) := Submodule.span ℂ (Set.range φ)
    let _instFD : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
    have hV_eq : V = Submodule.span ℂ ((Finset.univ.image φ : Finset _) : Set _) := by
      simp [V]
    have hV_dim : Module.finrank ℂ V ≤ m := by
      rw [hV_eq]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    obtain ⟨k₀, hk₀S, hk₀_dist⟩ := exists_subspace_monomial_l2_lower (freqShell d L)
      (by omega) (by omega) V hV_dim
    -- Scale `e_{k₀}` by `2 ^ (-r * L)` so it belongs to `mixedWienerBall d r`!
    let α_L : ℝ := (2 : ℝ) ^ (-r * (L : ℝ))
    have hα_L_pos : 0 < α_L := by positivity
    let f₀ : UnitAddTorus (Fin d) → ℂ :=
      fun y ↦ (α_L : ℂ) * UnitAddTorus.mFourier k₀ y
    have hf₀_mem : f₀ ∈ mixedWienerBall d r := by
      refine ⟨by unfold f₀; fun_prop, ?_, ?_⟩
      · have hcoeff : ∀ k : Fin d → ℤ,
            UnitAddTorus.mFourierCoeff f₀ k =
              if k = k₀ then (α_L : ℂ) else 0 := by
          intro k
          have heq : f₀ = fun y ↦ ∑ j ∈ ({k₀} : Finset (Fin d → ℤ)),
              (α_L : ℂ) * UnitAddTorus.mFourier j y := by
            ext y; simp [f₀]
          rw [heq, mFourierCoeff_finset_sum]
          simp
        simp_rw [hcoeff]
        exact summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦ by simp at hk; simp [hk]
      · have hcoeff : ∀ k : Fin d → ℤ,
            UnitAddTorus.mFourierCoeff f₀ k =
              if k = k₀ then (α_L : ℂ) else 0 := by
          intro k
          have heq : f₀ = fun y ↦ ∑ j ∈ ({k₀} : Finset (Fin d → ℤ)),
              (α_L : ℂ) * UnitAddTorus.mFourier j y := by
            ext y; simp [f₀]
          rw [heq, mFourierCoeff_finset_sum]; simp
        simp_rw [hcoeff]
        rw [tsum_eq_single k₀ (fun k hk ↦ by simp [hk])]
        simp only [↓reduceIte]
        rw [Complex.norm_real, Real.norm_of_nonneg hα_L_pos.le]
        -- On `freqShell d L`, `maxFreqWeight r k₀ ≤ 2^(r * L)`!
        have hw_le : maxFreqWeight r k₀ ≤ (2 : ℝ) ^ (r * (L : ℝ)) := by
          rw [mem_freqShell_iff] at hk₀S
          have hprod_le : ∏ j : Fin d, (max 1 (k₀ j).natAbs : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := by
            have hj : ∀ j : Fin d, (max 1 (k₀ j).natAbs : ℝ) ≤ (2 : ℝ) ^ (freqProfile k₀ j : ℝ) :=
              fun j ↦ by
                have hb := int_bounds_of_mem_dyadicIntBlock
                  ((mem_dyadicIntBlock_iff _ _).mpr rfl : k₀ j ∈ dyadicIntBlock (freqProfile k₀ j))
                rw [Real.rpow_natCast]; exact hb.2.1.trans hb.2.2
            have hp : ∏ j : Fin d, (max 1 (k₀ j).natAbs : ℝ) ≤
                ∏ j : Fin d, (2 : ℝ) ^ (freqProfile k₀ j : ℝ) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hj j
            rwa [← Real.rpow_sum_of_pos two_pos, ← Nat.cast_sum, hk₀S] at hp
          rw [maxFreqWeight_eq_prod_rpow]
          exact (Real.rpow_le_rpow (by positivity) hprod_le hr.le).trans_eq
            (by rw [← Real.rpow_mul two_pos.le, mul_comm])
        calc
          α_L * maxFreqWeight r k₀
              ≤ (2 : ℝ) ^ (-r * (L : ℝ)) * (2 : ℝ) ^ (r * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hw_le hα_L_pos.le
          _ = 1 := by rw [← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero 2
    -- Apply `hk₀_dist` to `g := ∑ i : Fin m, mFourier k₀ (x i) • φ i ∈ V`
    let g_unscaled : Lp ℂ 2 (torusHaarMeasure d) :=
      ∑ i : Fin m, UnitAddTorus.mFourier k₀ (x i) • φ i
    have hg_mem : g_unscaled ∈ V :=
      Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdist_sq := hk₀_dist g_unscaled hg_mem
    have hhalf_ge : (1 : ℝ) / 2 ≤
        (((freqShell d L).card - m : ℕ) : ℝ) / ((freqShell d L).card : ℝ) := by
      have hcard_pos : (0 : ℝ) < (freqShell d L).card := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ zero_lt_two hcard_pos]
      have hnat : (freqShell d L).card ≤ 2 * ((freqShell d L).card - m) := by omega
      have hcast : ((freqShell d L).card : ℝ) ≤
          2 * (((freqShell d L).card - m : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdist_ge : (Real.sqrt 2)⁻¹ ≤
        ‖UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled‖ := by
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 ≤
          ‖UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled‖ ^ 2 := by
        rw [inv_pow, Real.sq_sqrt zero_le_two]
        simpa [one_div] using hhalf_ge.trans hdist_sq
      nlinarith [norm_nonneg (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled),
        inv_nonneg.mpr (Real.sqrt_nonneg 2)]
    -- Relate `‖((α_L : ℂ) • (mFourierLp 2 k₀ - g_unscaled))‖ₑ` to the sampling error of `f₀`
    have hae_f₀ : ((((α_L : ℂ) •
        (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled) :
        Lp ℂ 2 (torusHaarMeasure d))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d]
        fun t ↦ f₀ t - ∑ i : Fin m, f₀ (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t := by
      have hsum_ae : ((g_unscaled : Lp ℂ 2 (torusHaarMeasure d)) :
          UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d]
          fun t ↦ ∑ i : Fin m, UnitAddTorus.mFourier k₀ (x i) *
            (φ i : UnitAddTorus (Fin d) → ℂ) t := by
        have h1 := lp_coeFn_finset_sum Finset.univ
          (fun i : Fin m ↦ UnitAddTorus.mFourier k₀ (x i) • φ i)
        have h2 : ∀ᵐ t ∂torusHaarMeasure d, ∀ i : Fin m,
            ((UnitAddTorus.mFourier k₀ (x i) • φ i : Lp ℂ 2 (torusHaarMeasure d)) :
              UnitAddTorus (Fin d) → ℂ) t =
              UnitAddTorus.mFourier k₀ (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t :=
          eventually_all.mpr fun i ↦ by
            filter_upwards [Lp.coeFn_smul (UnitAddTorus.mFourier k₀ (x i)) (φ i)] with t ht
            rw [ht, Pi.smul_apply, smul_eq_mul]
        filter_upwards [h1, h2] with t ht1 ht2
        exact ht1.trans (Finset.sum_congr rfl fun i _ ↦ ht2 i)
      filter_upwards [Lp.coeFn_smul (α_L : ℂ)
        (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled),
        Lp.coeFn_sub (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀) g_unscaled,
        UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k₀, hsum_ae] with t hsm hsb hmF hg_t
      rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, hmF, hg_t, smul_eq_mul, mul_sub, Finset.mul_sum]
      simp [f₀, mul_assoc]
    have h2negL : (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ *
        ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
      have hinv := inv_anti₀ (mul_pos (by positivity) (by positivity)) hbox_le_m
      calc
        (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)
            = (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) := by
          field_simp
        _ ≤ (((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = ((2 : ℝ) ^ L)⁻¹ := by
          field_simp
    have hrate_le : c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))) ≤
        α_L * (Real.sqrt 2)⁻¹ := by
      have hr1 := Real.rpow_le_rpow (by positivity) h2negL hr.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((L + 1 : ℕ) : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul two_pos.le] at hr1
      have hr2 := Real.rpow_le_rpow (by positivity) hL1_ge_log
        (by positivity : 0 ≤ r * (d - 1 : ℕ))
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity)] at hr2
      calc
        c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))
            = (Real.sqrt 2)⁻¹ *
                (((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) * (m : ℝ) ^ (-1 * r) *
                  ((((d : ℝ)⁻¹) ^ (r * (d - 1 : ℕ))) *
                    (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))) := by
          dsimp only [c]; rw [show -1 * r = -r by ring]; ring
        _ ≤ (Real.sqrt 2)⁻¹ *
              (((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) * (m : ℝ) ^ (-1 * r) *
                ((L + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) * r)) := by
          rw [show (d - 1 : ℕ) * r = r * (d - 1 : ℕ) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 (by positivity))
            (by positivity)
        _ ≤ (Real.sqrt 2)⁻¹ * (2 : ℝ) ^ (-(L : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = α_L * (Real.sqrt 2)⁻¹ := by
          dsimp only [α_L]; rw [show -(L : ℝ) * r = -r * (L : ℝ) by ring, mul_comm]
    have hnorm_scaled : α_L * (Real.sqrt 2)⁻¹ ≤
        ‖((α_L : ℂ) •
          (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled))‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_L_pos.le]
      exact mul_le_mul_of_nonneg_left hdist_ge hα_L_pos.le
    calc
      ENNReal.ofReal (c * ((m : ℝ) ^ (-r) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))))
          ≤ ENNReal.ofReal ‖((α_L : ℂ) •
              (UnitAddTorus.mFourierLp (d := Fin d) 2 k₀ - g_unscaled))‖ :=
        ENNReal.ofReal_le_ofReal (hrate_le.trans hnorm_scaled)
      _ = eLpNorm (fun t ↦ f₀ t - ∑ i : Fin m, f₀ (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t)
            2 (torusHaarMeasure d) := by
        rw [ofReal_norm, Lp.eNorm_def]
        change eLpNorm _ 2 (torusHaarMeasure d) = _
        exact eLpNorm_congr_ae hae_f₀
      _ ≤ samplingOperatorError (mixedWienerBall d r) 2 (torusHaarMeasure d) x φ :=
        le_biSup (fun f : UnitAddTorus (Fin d) → ℂ ↦
          eLpNorm (fun t ↦ f t - ∑ i : Fin m, f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t) 2
            (torusHaarMeasure d)) hf₀_mem
  -- Convert `ENNReal.ofReal (...) ≤ eLinearSamplingNumber` to `linearSamplingNumber` via finiteness
  have hfin_samp : eLinearSamplingNumber m (mixedWienerBall d r) 2 (torusHaarMeasure d) ≠ ⊤ := by
    refine (lt_of_le_of_lt (eLinearSamplingNumber_le_iSup_eLpNorm m (mixedWienerBall d r) 2
      (torusHaarMeasure d)) ?_).ne
    refine lt_of_le_of_lt (iSup₂_le fun f hf ↦ ?_) (by norm_num : (1 : ℝ≥0∞) < ⊤)
    -- Bound `‖f‖_2 ≤ ‖f - P_0 f‖_2 + ‖P_0 f‖_2`? Even simpler: `∑ ‖f_k‖^2 ≤ (∑ ‖f_k‖)^2 ≤ 1`!
    rcases hf with ⟨hf_cont, hf_sum, hf_le1⟩
    have hl1_le1 : ∀ F : Finset (Fin d → ℤ), ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k‖ ≤ 1 :=
      fun F ↦ (Finset.sum_le_sum fun k _ ↦ by
        have h1 : 1 ≤ maxFreqWeight r k := one_le_maxFreqWeight hr.le k
        nlinarith [norm_nonneg (UnitAddTorus.mFourierCoeff f k)]).trans
        ((hf_sum.sum_le_tsum F (fun _ _ ↦
          mul_nonneg (norm_nonneg _) (maxFreqWeight_pos r _).le)).trans hf_le1)
    let fC : C(UnitAddTorus (Fin d), ℂ) := ⟨f, hf_cont⟩
    let fL2 := fC.toLp 2 (torusHaarMeasure d) ℂ
    have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff (d := Fin d) fL2
    have hsq_le1 : ∫ t, ‖fL2 t‖ ^ 2 ∂torusHaarMeasure d ≤ 1 := by
      have htsum_eq : (∫ t, ‖fL2 t‖ ^ 2 ∂torusHaarMeasure d) =
          ∑' k, ‖UnitAddTorus.mFourierCoeff fL2 k‖ ^ 2 := hparseval.tsum_eq.symm
      rw [htsum_eq]
      refine hparseval.summable.tsum_le_of_sum_le fun F ↦ ?_
      have h1 : ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff fL2 k‖ ^ 2 =
          ∑ k ∈ F, ‖UnitAddTorus.mFourierCoeff f k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦
          congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (UnitAddTorus.mFourierCoeff_toLp fC k)
      rw [h1]
      exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _).trans
        (by nlinarith [hl1_le1 F, Finset.sum_nonneg fun k (_ : k ∈ F) ↦
          norm_nonneg (UnitAddTorus.mFourierCoeff f k)])
    have hnorm_fL2 : ‖fL2‖ ^ 2 ≤ 1 := by
      have hinner := congrArg RCLike.re
        (L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := torusHaarMeasure d) fL2 fL2)
      rw [inner_self_eq_norm_sq, ← integral_re (L2.integrable_inner _ _)] at hinner
      have heq_int : ∫ t, RCLike.re ⟪fL2 t, fL2 t⟫_ℂ ∂torusHaarMeasure d =
          ∫ t, ‖fL2 t‖ ^ 2 ∂torusHaarMeasure d :=
        integral_congr_ae (Eventually.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (fL2 t))
      linarith
    have heq_eLp : eLpNorm f 2 (torusHaarMeasure d) = ‖fL2‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_congr_ae (fC.coeFn_toLp (torusHaarMeasure d)).symm
    rw [heq_eLp, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_nonneg fL2])
  have htr := ENNReal.toReal_mono hfin_samp hen_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

/-- **Sharp $L_2$ linear sampling lower bound for $\mathbf{E}^r_d(\mathbb{T}^d)$**:
for `d ≥ 1` and `r > 1 / 2`, there exists `c > 0` such that for all `m ≥ 2`,
`c * m ^ (-(r - 1 / 2)) * (log_2 m) ^ ((d - 1) * r) ≤
  linearSamplingNumber m (korobovBall d r) 2 μ`. -/
theorem korobovBall_sampling_l2_lower {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 1 / 2 < r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ m : ℕ, 2 ≤ m →
        c * ((m : ℝ) ^ (-(r - 1 / 2)) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))) ≤
          linearSamplingNumber m (korobovBall d r) 2 (torusHaarMeasure d) := by
  classical
  have hr0 : 0 < r := by linarith
  set c : ℝ := ((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) *
    (((d : ℝ)⁻¹) ^ (r * (d - 1 : ℕ)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun m hm ↦ ?_⟩
  have hlog_pos : 0 < Real.logb 2 (m : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (lt_of_lt_of_le one_lt_two hm))
  have hex_sh : ∃ L : ℕ, 2 * m ≤ (freqShell d L).card := by
    refine ⟨2 * m, ?_⟩
    rw [card_freqShell]
    have hp1 : 1 ≤ (profileShell d (2 * m)).card :=
      (Nat.one_le_pow _ _ (Nat.succ_pos _)).trans (le_card_profileShell hd (2 * m))
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ hp1)
  let L := Nat.find hex_sh
  have hL_ge : 2 * m ≤ (freqShell d L).card := Nat.find_spec hex_sh
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    rw [hL0, card_freqShell] at hL_ge
    have hp0 : (profileShell d 0).card ≤ 1 := by simpa using card_profileShell_le hd 0
    omega
  have hL_prev : (freqShell d (L - 1)).card < 2 * m :=
    not_le.mp (Nat.find_min hex_sh (Nat.sub_lt hL_pos zero_lt_one))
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
      exact_mod_cast (show m ≤ 2 ^ (d * (L + 1)) by omega)
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hm_le_pow
    rw [← Real.rpow_natCast 2, Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    rw [div_le_iff₀ (Nat.cast_pos.mpr hd)]; push_cast at hlog ⊢; linarith
  have hbox_le_m : ((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L ≤
      4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ) := by
    let q_div : ℕ := (L - 1) / d + 1
    have hL1_le_q : L + 1 ≤ (d + 1) * q_div := by
      have h1 : L ≤ d * q_div := by
        have := Nat.lt_mul_div_succ (L - 1) hd
        dsimp only [q_div]
        omega
      calc
        L + 1 ≤ d * q_div + q_div := Nat.add_le_add h1 (Nat.le_add_left 1 _)
        _ = (d + 1) * q_div := by ring
    have hprev_lo : q_div ^ (d - 1) * 2 ^ (L - 1) ≤ (freqShell d (L - 1)).card := by
      rw [card_freqShell]; exact Nat.mul_le_mul_right _ (le_card_profileShell hd (L - 1))
    have hnat : (L + 1) ^ (d - 1) * 2 ^ L ≤ 4 * (d + 1) ^ (d - 1) * m := by
      have hpow_le : (L + 1) ^ (d - 1) ≤ (d + 1) ^ (d - 1) * q_div ^ (d - 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hL1_le_q _
      have h2L : 2 ^ L = 2 * 2 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      calc
        (L + 1) ^ (d - 1) * 2 ^ L
            ≤ ((d + 1) ^ (d - 1) * q_div ^ (d - 1)) * (2 * 2 ^ (L - 1)) := by
          rw [h2L]; exact Nat.mul_le_mul hpow_le le_rfl
        _ = 2 * (d + 1) ^ (d - 1) * (q_div ^ (d - 1) * 2 ^ (L - 1)) := by ring
        _ ≤ 2 * (d + 1) ^ (d - 1) * (2 * m) := Nat.mul_le_mul_left _ (hprev_lo.trans hL_prev.le)
        _ = 4 * (d + 1) ^ (d - 1) * m := by ring
    exact_mod_cast hnat
  have hen_le : ENNReal.ofReal
      (c * ((m : ℝ) ^ (-(r - 1 / 2)) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))) ≤
      eLinearSamplingNumber m (korobovBall d r) 2 (torusHaarMeasure d) := by
    refine le_iInf₂ fun x φ ↦ ?_
    let V : Submodule ℂ (Lp ℂ 2 (torusHaarMeasure d)) := Submodule.span ℂ (Set.range φ)
    let _instFD : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range φ)
    have hV_eq : V = Submodule.span ℂ ((Finset.univ.image φ : Finset _) : Set _) := by
      simp [V]
    have hV_dim : Module.finrank ℂ V ≤ m := by
      rw [hV_eq]
      exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))
    obtain ⟨ε, hε_dist⟩ := exists_subspace_rademacher_l2_lower (freqShell d L)
      (by omega) V hV_dim
    let α_L : ℝ := (2 : ℝ) ^ (-r * (L : ℝ))
    have hα_L_pos : 0 < α_L := by positivity
    let f_ε : UnitAddTorus (Fin d) → ℂ := fun y ↦
      ∑ k ∈ freqShell d L,
        ((α_L : ℂ) * (if ε k then (1 : ℂ) else -1)) *
          UnitAddTorus.mFourier k y
    have hf_ε_mem : f_ε ∈ korobovBall d r := by
      refine ⟨by unfold f_ε; fun_prop, fun k ↦ ?_⟩
      rw [mFourierCoeff_finset_sum]
      by_cases hkS : k ∈ freqShell d L
      · simp only [hkS, ↓reduceIte]
        have hnorm_sgn : ‖(α_L : ℂ) * (if ε k then (1 : ℂ) else -1)‖ = α_L := by
          cases ε k <;> simp [Complex.norm_real, abs_of_pos hα_L_pos]
        rw [hnorm_sgn]
        rw [mem_freqShell_iff] at hkS
        have hprod_le : ∏ j : Fin d, (max 1 (k j).natAbs : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := by
          have hj : ∀ j : Fin d, (max 1 (k j).natAbs : ℝ) ≤ (2 : ℝ) ^ (freqProfile k j : ℝ) :=
            fun j ↦ by
              have hb := int_bounds_of_mem_dyadicIntBlock
                ((mem_dyadicIntBlock_iff _ _).mpr rfl : k j ∈ dyadicIntBlock (freqProfile k j))
              rw [Real.rpow_natCast]; exact hb.2.1.trans hb.2.2
          have hp : ∏ j : Fin d, (max 1 (k j).natAbs : ℝ) ≤
              ∏ j : Fin d, (2 : ℝ) ^ (freqProfile k j : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hj j
          rwa [← Real.rpow_sum_of_pos two_pos, ← Nat.cast_sum, hkS] at hp
        have hw_le : maxFreqWeight r k ≤ (2 : ℝ) ^ (r * (L : ℝ)) := by
          rw [maxFreqWeight_eq_prod_rpow]
          exact (Real.rpow_le_rpow (by positivity) hprod_le hr0.le).trans_eq
            (by rw [← Real.rpow_mul two_pos.le, mul_comm])
        calc
          α_L * maxFreqWeight r k
              ≤ (2 : ℝ) ^ (-r * (L : ℝ)) * (2 : ℝ) ^ (r * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hw_le hα_L_pos.le
          _ = 1 := by rw [← Real.rpow_add two_pos]; ring_nf; exact Real.rpow_zero 2
      · simp only [hkS, ↓reduceIte, norm_zero, zero_mul]
        exact zero_le_one
    let g_unscaled : Lp ℂ 2 (torusHaarMeasure d) :=
      ∑ i : Fin m,
        (∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) * UnitAddTorus.mFourier k (x i)) • φ i
    have hg_mem : g_unscaled ∈ V :=
      Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
    have hdist_sq := hε_dist g_unscaled hg_mem
    have hm_le_sub : (m : ℝ) ≤ (((freqShell d L).card - m : ℕ) : ℝ) := by
      exact_mod_cast (show m ≤ (freqShell d L).card - m by omega)
    have hdist_ge : Real.sqrt m ≤
        ‖(∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) •
          UnitAddTorus.mFourierLp (d := Fin d) 2 k) - g_unscaled‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hm_le_sub.trans hdist_sq⟩
    -- Relate scaled Lp element to pointwise error of `f_ε`
    let u_unscaled : Lp ℂ 2 (torusHaarMeasure d) :=
      ∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) •
        UnitAddTorus.mFourierLp (d := Fin d) 2 k
    have hae_u : ((u_unscaled : Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) →
      ℂ) =ᵐ[torusHaarMeasure d]
        fun t ↦ ∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) *
          UnitAddTorus.mFourier k t := by
      have h1 := lp_coeFn_finset_sum (freqShell d L) fun k ↦
        (if ε k then (1 : ℂ) else -1) • UnitAddTorus.mFourierLp (d := Fin d) 2 k
      have h2 : ∀ᵐ t ∂torusHaarMeasure d, ∀ k ∈ freqShell d L,
          (((if ε k then (1 : ℂ) else -1) • UnitAddTorus.mFourierLp (d := Fin d) 2 k :
            Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) → ℂ) t =
            (if ε k then (1 : ℂ) else -1) * UnitAddTorus.mFourier k t := by
        rw [eventually_all_finset]
        intro k _
        filter_upwards [Lp.coeFn_smul (if ε k then (1 : ℂ) else -1)
          (UnitAddTorus.mFourierLp (d := Fin d) 2 k),
          UnitAddTorus.coeFn_mFourierLp (d := Fin d) 2 k] with t hsm hmF
        rw [hsm, Pi.smul_apply, hmF, smul_eq_mul]
      filter_upwards [h1, h2] with t ht1 ht2
      exact ht1.trans (Finset.sum_congr rfl ht2)
    have hae_g : ((g_unscaled : Lp ℂ 2 (torusHaarMeasure d)) : UnitAddTorus (Fin d) →
      ℂ) =ᵐ[torusHaarMeasure d]
        fun t ↦ ∑ i : Fin m,
          (∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) * UnitAddTorus.mFourier k (x i)) *
            (φ i : UnitAddTorus (Fin d) → ℂ) t := by
      have h1 := lp_coeFn_finset_sum Finset.univ fun i : Fin m ↦
        (∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) * UnitAddTorus.mFourier k (x i)) • φ i
      have h2 : ∀ᵐ t ∂torusHaarMeasure d, ∀ i : Fin m,
          (((∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) *
            UnitAddTorus.mFourier k (x i)) • φ i : Lp ℂ 2 (torusHaarMeasure d)) :
              UnitAddTorus (Fin d) → ℂ) t =
            (∑ k ∈ freqShell d L, (if ε k then (1 : ℂ) else -1) *
              UnitAddTorus.mFourier k (x i)) * (φ i : UnitAddTorus (Fin d) → ℂ) t :=
        eventually_all.mpr fun i ↦ by
          filter_upwards [Lp.coeFn_smul (∑ k ∈ freqShell d L,
            (if ε k then (1 : ℂ) else -1) * UnitAddTorus.mFourier k (x i)) (φ i)] with t hsm
          rw [hsm, Pi.smul_apply, smul_eq_mul]
      filter_upwards [h1, h2] with t ht1 ht2
      exact ht1.trans (Finset.sum_congr rfl fun i _ ↦ ht2 i)
    have hae_err : ((((α_L : ℂ) • (u_unscaled - g_unscaled) :
        Lp ℂ 2 (torusHaarMeasure d))) : UnitAddTorus (Fin d) → ℂ) =ᵐ[torusHaarMeasure d]
        fun t ↦ f_ε t - ∑ i : Fin m, f_ε (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t := by
      filter_upwards [Lp.coeFn_smul (α_L : ℂ) (u_unscaled - g_unscaled),
        Lp.coeFn_sub u_unscaled g_unscaled, hae_u, hae_g] with t hsm hsb hu_t hg_t
      rw [hsm, Pi.smul_apply, hsb, Pi.sub_apply, hu_t, hg_t, smul_eq_mul, mul_sub]
      congr 1
      · dsimp only [f_ε]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [f_ε]
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2negL : (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ *
        ((L + 1 : ℕ) : ℝ) ^ (d - 1) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]
      have hinv := inv_anti₀ (mul_pos (by positivity) (by positivity)) hbox_le_m
      calc
        (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ * (m : ℝ)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1)
            = (4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1) * (m : ℝ))⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) := by
          field_simp
        _ ≤ (((L + 1 : ℕ) : ℝ) ^ (d - 1) * (2 : ℝ) ^ L)⁻¹ * ((L + 1 : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = ((2 : ℝ) ^ L)⁻¹ := by
          field_simp
    have hrate_le : c * ((m : ℝ) ^ (-(r - 1 / 2)) *
        (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))) ≤
        α_L * Real.sqrt m := by
      have hr1 := Real.rpow_le_rpow (by positivity) h2negL hr0.le
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one (m : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((L + 1 : ℕ) : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul two_pos.le] at hr1
      have hr2 := Real.rpow_le_rpow (by positivity) hL1_ge_log
        (by positivity : 0 ≤ r * (d - 1 : ℕ))
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) (by positivity)] at hr2
      have hm_rpow : (m : ℝ) ^ (-(r - 1 / 2)) = (m : ℝ) ^ (-1 * r) * Real.sqrt m := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0 : ℝ) < m)]
        congr 1; ring
      rw [hm_rpow]
      calc
        c * (((m : ℝ) ^ (-1 * r) * Real.sqrt m) * (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))
            = Real.sqrt m *
                (((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) * (m : ℝ) ^ (-1 * r) *
                  ((((d : ℝ)⁻¹) ^ (r * (d - 1 : ℕ))) *
                    (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ)))) := by
          dsimp only [c]; ring
        _ ≤ Real.sqrt m *
              (((4 * ((d + 1 : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ r) * (m : ℝ) ^ (-1 * r) *
                ((L + 1 : ℕ) : ℝ) ^ ((d - 1 : ℕ) * r)) := by
          rw [show (d - 1 : ℕ) * r = r * (d - 1 : ℕ) by ring]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr2 (by positivity))
            (by positivity)
        _ ≤ Real.sqrt m * (2 : ℝ) ^ (-(L : ℝ) * r) :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = α_L * Real.sqrt m := by
          dsimp only [α_L]; rw [show -(L : ℝ) * r = -r * (L : ℝ) by ring, mul_comm]
    have hnorm_scaled : α_L * Real.sqrt m ≤
        ‖((α_L : ℂ) • (u_unscaled - g_unscaled))‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_L_pos.le]
      exact mul_le_mul_of_nonneg_left hdist_ge hα_L_pos.le
    calc
      ENNReal.ofReal (c * ((m : ℝ) ^ (-(r - 1 / 2)) *
          (Real.logb 2 (m : ℝ)) ^ (r * (d - 1 : ℕ))))
          ≤ ENNReal.ofReal ‖((α_L : ℂ) • (u_unscaled - g_unscaled))‖ :=
        ENNReal.ofReal_le_ofReal (hrate_le.trans hnorm_scaled)
      _ = eLpNorm (fun t ↦ f_ε t - ∑ i : Fin m, f_ε (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t)
            2 (torusHaarMeasure d) := by
        rw [ofReal_norm, Lp.eNorm_def, eLpNorm_congr_ae hae_err]
      _ ≤ samplingOperatorError (korobovBall d r) 2 (torusHaarMeasure d) x φ :=
        le_biSup (fun f : UnitAddTorus (Fin d) → ℂ ↦
          eLpNorm (fun t ↦ f t - ∑ i : Fin m, f (x i) * (φ i : UnitAddTorus (Fin d) → ℂ) t) 2
            (torusHaarMeasure d)) hf_ε_mem
  -- Finiteness of `eLinearSamplingNumber m (korobovBall d r) 2 μ` for `r > 1 / 2`
  have hfin_samp : eLinearSamplingNumber m (korobovBall d r) 2 (torusHaarMeasure d) ≠ ⊤ := by
    obtain ⟨C_k, _, hC_k⟩ := korobovBall_hyperbolicCross_l2_le hd hr
    refine (lt_of_le_of_lt (eLinearSamplingNumber_le_iSup_eLpNorm m (korobovBall d r) 2
      (torusHaarMeasure d)) ?_).ne
    have hbd : ∀ f ∈ korobovBall d r,
        eLpNorm f 2 (torusHaarMeasure d) ≤
          ENNReal.ofReal (C_k * ((0 + 2 : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (-(r - 1 / 2) * ((0 + 1 : ℕ) : ℝ))) + 1 := by
      intro f hf
      have hsplit : f = (fun x ↦ f x - hyperbolicCrossProj 0 f x) + hyperbolicCrossProj 0 f := by
        ext x; simp
      rw [hsplit]
      refine (eLpNorm_add_le one_le_two).trans ?_
      refine add_le_add (hC_k 0 hf) ?_
      rw [hyperbolicCrossProj_zero_eq_const, eLpNorm_const _ (by norm_num)
        (IsProbabilityMeasure.ne_zero _)]
      simp only [measure_univ, ENNReal.one_rpow, mul_one]
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      have h0_le1 : ‖UnitAddTorus.mFourierCoeff f 0‖ ≤ 1 := by
        have := hf.2 0
        rwa [maxFreqWeight_zero, mul_one] at this
      exact ENNReal.ofReal_le_ofReal h0_le1
    exact lt_of_le_of_lt (iSup₂_le hbd) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      by norm_num⟩)
  have htr := ENNReal.toReal_mono hfin_samp hen_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at htr

end PaperLib.Fourier
